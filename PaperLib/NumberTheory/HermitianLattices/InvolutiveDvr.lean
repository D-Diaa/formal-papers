module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# Involutive Discrete Valuation Rings, Scaled Trace Ideals, and Local Ramification

This module develops the valuative and ideal-theoretic foundations of discrete valuation rings
equipped with a ring involution (`[CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
[StarRing R]`), following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441--465, §§1--2) and
G. Shimura (*Arithmetic of Quadratic Forms*, Springer, 2010, Chapters 2 and 5). It establishes
`star`-invariance of ideals and discrete valuations, fixed subrings and principal scaled trace
ideals, the local ramification predicates `HasUnitStarTrace`, `IsTamelyRamifiedDvr`, and
`IsDyadicRamifiedDvr`, and unconditional concrete DVR models inhabiting all three regimes.

## Main declarations

* `star_mem_maximalIdeal_iff`, `irreducible_star_iff`, `addVal_star`, `addVal_starNorm`,
  `star_mem_maximalIdeal_pow_iff`, `star_mem_ideal_iff`,
  `maximalIdeal_even_pow_eq_span_starNorm_pow`.
* `fixedSubring`, `scaledTraceIdeal`, `scaledTraceIdeal_le_of_star_image_subset`,
  `scaledTraceIdeal_span_singleton`, `scaledTraceIdeal_span_singleton_of_isSelfAdjoint`,
  `scaledTraceIdeal_span_singleton_of_mem_skewAdjoint`.
* `HasUnitStarTrace`, `hasUnitStarTrace_iff_exists_eq_one`, `hasUnitStarTrace_of_isUnit_two`,
  `scaledTraceIdeal_eq_of_selfAdjoint_gen`.
* `IsTamelyRamifiedDvr`, `even_addVal_of_isSelfAdjoint`,
  `scaledTraceIdeal_even_pow_of_tamelyRamified`, `scaledTraceIdeal_odd_pow_of_tamelyRamified`.
* `IsDyadicRamifiedDvr`, `scaledTraceIdeal_top_le_maximalIdeal_iff_sub_star_mem`,
  `IsDyadicRamifiedDvr.exists_unique_trace_exponent`.
* `StarAtPrime`, `PowerSeriesNegDvr`, `gaussianInertThreeIdeal`, `gaussianDyadicIdeal`,
  `zsqrtdRamifiedIdeal`.
-/

public section

namespace PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr

open scoped nonZeroDivisors

private lemma dvr_mem_maximalIdeal_pow_iff_le_addVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {n : ℕ} {x : R} :
    x ∈ IsLocalRing.maximalIdeal R ^ n ↔ (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow]

private lemma dvr_nonzeroIdeal_eq_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = IsLocalRing.maximalIdeal R ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  exact ⟨n, by rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩

private lemma dvr_maximalIdeal_pow_injective (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    Function.Injective (fun n : ℕ ↦ IsLocalRing.maximalIdeal R ^ n) := by
  intro m n h
  have hle {a b : ℕ} (hab : IsLocalRing.maximalIdeal R ^ a = IsLocalRing.maximalIdeal R ^ b) :
      b ≤ a := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : ϖ ^ a ∈ IsLocalRing.maximalIdeal R ^ b :=
      hab ▸ Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) a
    have hval := dvr_mem_maximalIdeal_pow_iff_le_addVal.mp hmem
    rw [hϖ.addVal_pow] at hval
    exact Nat.cast_le.mp hval
  exact le_antisymm (hle h.symm) (hle h)

/-! ### 1. Involution Invariance of Ideals, Uniformizers, and Discrete Valuation -/

section ValuationAndIdeals

/-- In any commutative local star ring `R`, `star x ∈ maximalIdeal R ↔ x ∈ maximalIdeal R`. -/
theorem star_mem_maximalIdeal_iff {R : Type*} [CommRing R] [IsLocalRing R] [StarRing R] {x : R} :
    star x ∈ IsLocalRing.maximalIdeal R ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_star]

/-- Preimage invariance of `IsLocalRing.maximalIdeal R` under `starRingEnd R`. -/
theorem comap_starRingEnd_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] [StarRing R] :
    (IsLocalRing.maximalIdeal R).comap (starRingEnd R) = IsLocalRing.maximalIdeal R := by
  ext x
  exact star_mem_maximalIdeal_iff

/-- Setwise `star`-invariance of `IsLocalRing.maximalIdeal R`. -/
theorem star_image_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] [StarRing R] :
    star '' (IsLocalRing.maximalIdeal R : Set R) = (IsLocalRing.maximalIdeal R : Set R) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ star_mem_maximalIdeal_iff.mpr hy,
    fun hx ↦ ⟨star x, star_mem_maximalIdeal_iff.mpr hx, star_star x⟩⟩

variable {R : Type*} [CommRing R] [StarRing R]

private lemma irreducible_star_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) :
    Irreducible (star ϖ) := by
  refine ⟨isUnit_star.not.mpr hϖ.not_isUnit, fun a b hab ↦ ?_⟩
  have hmul : ϖ = star b * star a :=
    ((star_star ϖ).symm.trans (congrArg star hab)).trans (star_mul a b)
  exact (hϖ.isUnit_or_isUnit hmul).elim (fun h ↦ Or.inr (isUnit_star.mp h))
    (fun h ↦ Or.inl (isUnit_star.mp h))

/-- In any commutative star ring `R`, `Irreducible (star ϖ) ↔ Irreducible ϖ`. -/
@[scoped simp]
theorem irreducible_star_iff {ϖ : R} : Irreducible (star ϖ) ↔ Irreducible ϖ :=
  ⟨fun h ↦ star_star ϖ ▸ irreducible_star_of_irreducible h, irreducible_star_of_irreducible⟩

/-- `StarAlgebra.starNorm x` is a unit if and only if `x` is a unit. -/
theorem isUnit_starNorm_iff {x : R} : IsUnit (StarAlgebra.starNorm x) ↔ IsUnit x := by
  rw [StarAlgebra.starNorm_apply]
  exact ⟨fun h ↦ isUnit_of_mul_isUnit_left h, fun h ↦ h.mul (isUnit_star.mpr h)⟩

section DvrValuation

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- In an involutive DVR `R`, `star` preserves `IsDiscreteValuationRing.addVal R`. -/
@[scoped simp]
theorem addVal_star (x : R) :
    IsDiscreteValuationRing.addVal R (star x) = IsDiscreteValuationRing.addVal R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [star_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    let v : Rˣ := Units.map (starRingEnd R).toMonoidHom u
    have hstar : star ((u : R) * ϖ ^ n) = (v : R) * (star ϖ) ^ n := by
      rw [star_mul, star_pow, mul_comm]
      rfl
    rw [hstar, IsDiscreteValuationRing.addVal_def' v (irreducible_star_iff.mpr hϖ) n,
      IsDiscreteValuationRing.addVal_def' u hϖ n]

/-- In an involutive DVR `R`, `addVal R (StarAlgebra.starNorm x) = 2 * addVal R x`. -/
theorem addVal_starNorm (x : R) :
    IsDiscreteValuationRing.addVal R (StarAlgebra.starNorm x) =
      2 * IsDiscreteValuationRing.addVal R x := by
  rw [StarAlgebra.starNorm_apply, IsDiscreteValuationRing.addVal_mul, addVal_star, two_mul]

/-- Ultrametric trace bound `addVal R x ≤ addVal R (StarAlgebra.starTrace x)`. -/
theorem addVal_le_addVal_starTrace (x : R) :
    IsDiscreteValuationRing.addVal R x ≤
      IsDiscreteValuationRing.addVal R (StarAlgebra.starTrace x) := by
  have hmin := IsDiscreteValuationRing.addVal_add (R := R) (a := x) (b := star x)
  rwa [addVal_star, min_self] at hmin

/-- Elementwise `star`-invariance of `IsLocalRing.maximalIdeal R ^ n`. -/
theorem star_mem_maximalIdeal_pow_iff (n : ℕ) {x : R} :
    star x ∈ IsLocalRing.maximalIdeal R ^ n ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  rw [dvr_mem_maximalIdeal_pow_iff_le_addVal, dvr_mem_maximalIdeal_pow_iff_le_addVal, addVal_star]

/-- Every ideal `I` of an involutive DVR `R` satisfies `star x ∈ I ↔ x ∈ I`. -/
theorem star_mem_ideal_iff (I : Ideal R) {x : R} : star x ∈ I ↔ x ∈ I := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · simp only [Submodule.mem_bot, star_eq_zero]
  · obtain ⟨n, rfl⟩ := dvr_nonzeroIdeal_eq_maximalIdeal_pow hI
    exact star_mem_maximalIdeal_pow_iff n

/-- Every ideal `I` of an involutive DVR `R` satisfies `star '' (I : Set R) = (I : Set R)`. -/
theorem star_image_ideal (I : Ideal R) : star '' (I : Set R) = (I : Set R) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (star_mem_ideal_iff I).mpr hy,
    fun hx ↦ ⟨star x, (star_mem_ideal_iff I).mpr hx, star_star x⟩⟩

/-- For any uniformizer `ϖ` and `k : ℕ`, `maximalIdeal R ^ (2 * k)` is generated by
`StarAlgebra.starNorm ϖ ^ k`. -/
theorem maximalIdeal_even_pow_eq_span_starNorm_pow {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) :
    IsLocalRing.maximalIdeal R ^ (2 * k) = Ideal.span {StarAlgebra.starNorm ϖ ^ k} := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
    ← IsDiscreteValuationRing.addVal_eq_iff_associated, hϖ.addVal_pow,
    IsDiscreteValuationRing.addVal_pow, addVal_starNorm,
    IsDiscreteValuationRing.addVal_uniformizer hϖ, mul_one, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rfl

end DvrValuation

end ValuationAndIdeals

/-! ### 2. Fixed Subring and Principal Scaled Trace Ideals -/

section FixedSubringAndScaledTraceIdeal

/-- The *fixed subring* `{x : R | IsSelfAdjoint x}` of self-adjoint elements in `R`. -/
def fixedSubring (R : Type*) [CommRing R] [StarRing R] : Subring R where
  carrier := {x | IsSelfAdjoint x}
  mul_mem' {a b} ha hb := by
    change IsSelfAdjoint (a * b)
    rw [isSelfAdjoint_iff, star_mul, ha.star_eq, hb.star_eq, mul_comm]
  one_mem' := IsSelfAdjoint.one R
  add_mem' {a b} ha hb := ha.add hb
  zero_mem' := IsSelfAdjoint.zero R
  neg_mem' {a} ha := ha.neg

/-- Explicit carrier description of `fixedSubring R`. -/
theorem fixedSubring_def (R : Type*) [CommRing R] [StarRing R] :
    (fixedSubring R : Set R) = {x | IsSelfAdjoint x} := by rfl

/-- The *scaled trace ideal* `Ideal.span (StarAlgebra.starTrace '' (I : Set R))` of `I`. -/
def scaledTraceIdeal (R : Type*) [CommRing R] [StarRing R] (I : Ideal R) : Ideal R :=
  Ideal.span (StarAlgebra.starTrace '' (I : Set R))

/-- Explicit definitional formula for `scaledTraceIdeal`. -/
theorem scaledTraceIdeal_def (R : Type*) [CommRing R] [StarRing R] (I : Ideal R) :
    scaledTraceIdeal R I = Ideal.span (StarAlgebra.starTrace '' (I : Set R)) := by rfl

/-- The scaled trace ideal of `⊥` is `⊥`. -/
@[simp]
theorem scaledTraceIdeal_bot (R : Type*) [CommRing R] [StarRing R] :
    scaledTraceIdeal R (⊥ : Ideal R) = ⊥ := by
  rw [scaledTraceIdeal_def, eq_bot_iff, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

/-- Generator formula for `scaledTraceIdeal R (Ideal.span {c})`. -/
theorem scaledTraceIdeal_span_singleton (R : Type*) [CommRing R] [StarRing R] (c : R) :
    scaledTraceIdeal R (Ideal.span {c}) =
      Ideal.span (Set.range fun r : R ↦ StarAlgebra.starTrace (r * c)) := by
  rw [scaledTraceIdeal_def]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton', Set.mem_range]
  exact ⟨fun ⟨_, ⟨r, hr⟩, hy⟩ ↦ ⟨r, hr ▸ hy⟩, fun ⟨r, hr⟩ ↦ ⟨r * c, ⟨r, rfl⟩, hr⟩⟩

section FixedAndTraceLemmas

variable {R : Type*} [CommRing R] [StarRing R]

/-- Membership in `fixedSubring R` is equivalent to `IsSelfAdjoint x`. -/
@[scoped simp]
theorem mem_fixedSubring_iff {x : R} : x ∈ fixedSubring R ↔ IsSelfAdjoint x := by rfl

/-- Every involutive trace `StarAlgebra.starTrace x` belongs to `fixedSubring R`. -/
theorem starTrace_mem_fixedSubring (x : R) : StarAlgebra.starTrace x ∈ fixedSubring R :=
  StarAlgebra.isSelfAdjoint_starTrace x

/-- Every involutive norm `StarAlgebra.starNorm x` belongs to `fixedSubring R`. -/
theorem starNorm_mem_fixedSubring (x : R) : StarAlgebra.starNorm x ∈ fixedSubring R :=
  StarAlgebra.isSelfAdjoint_starNorm x

/-- For `x ∈ skewAdjoint R`, `x ^ 2` belongs to `fixedSubring R`. -/
theorem sq_mem_fixedSubring_of_mem_skewAdjoint {x : R} (hx : x ∈ skewAdjoint R) :
    x ^ 2 ∈ fixedSubring R :=
  skewAdjoint.isSelfAdjoint_sq hx

/-- For every `x ∈ I`, `StarAlgebra.starTrace x` lies in `scaledTraceIdeal R I`. -/
theorem starTrace_mem_scaledTraceIdeal {I : Ideal R} {x : R} (hx : x ∈ I) :
    StarAlgebra.starTrace x ∈ scaledTraceIdeal R I :=
  Ideal.subset_span ⟨x, hx, rfl⟩

/-- Monotonicity of `scaledTraceIdeal`. -/
theorem scaledTraceIdeal_mono {I J : Ideal R} (hIJ : I ≤ J) :
    scaledTraceIdeal R I ≤ scaledTraceIdeal R J :=
  Ideal.span_mono (Set.image_mono hIJ)

/-- Binary suprema preservation for `scaledTraceIdeal`. -/
theorem scaledTraceIdeal_sup (I J : Ideal R) :
    scaledTraceIdeal R (I ⊔ J) = scaledTraceIdeal R I ⊔ scaledTraceIdeal R J := by
  refine le_antisymm ?_ (sup_le (scaledTraceIdeal_mono le_sup_left)
    (scaledTraceIdeal_mono le_sup_right))
  rw [scaledTraceIdeal_def, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (starTrace_mem_scaledTraceIdeal ha)
    (starTrace_mem_scaledTraceIdeal hb)

/-- Whenever `star '' (I : Set R) ⊆ (I : Set R)`, one has `scaledTraceIdeal R I ≤ I`. -/
theorem scaledTraceIdeal_le_of_star_image_subset {I : Ideal R}
    (hI : star '' (I : Set R) ⊆ (I : Set R)) : scaledTraceIdeal R I ≤ I := by
  rw [scaledTraceIdeal_def, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [StarAlgebra.starTrace_apply]
  exact I.add_mem hx (hI ⟨x, hx, rfl⟩)

/-- In any involutive DVR `R`, `scaledTraceIdeal R I ≤ I` holds for every `I : Ideal R`. -/
theorem scaledTraceIdeal_le_self [IsDomain R] [IsDiscreteValuationRing R] (I : Ideal R) :
    scaledTraceIdeal R I ≤ I :=
  scaledTraceIdeal_le_of_star_image_subset (star_image_ideal I).subset

omit [StarRing R] in
private lemma span_range_mul_eq (c : R) (f : R → R) :
    Ideal.span (Set.range fun r : R ↦ c * f r) = Ideal.span {c} * Ideal.span (Set.range f) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
  · rintro _ ⟨r, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span ⟨r, rfl⟩)
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc]
    refine Ideal.mul_mem_left _ r ?_
    have hle : Ideal.span (Set.range f) ≤
        Submodule.comap (LinearMap.mulLeft R c) (Ideal.span (Set.range fun s ↦ c * f s)) :=
      Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ Ideal.subset_span ⟨s, rfl⟩
    exact hle hb

/-- Self-adjoint principal trace ideal formula. -/
theorem scaledTraceIdeal_span_singleton_of_isSelfAdjoint {c : R} (hc : IsSelfAdjoint c) :
    scaledTraceIdeal R (Ideal.span {c}) = Ideal.span {c} * scaledTraceIdeal R ⊤ := by
  have htr : (fun r : R ↦ StarAlgebra.starTrace (r * c)) = fun r ↦ c * StarAlgebra.starTrace r := by
    ext r
    rw [StarAlgebra.starTrace_apply, StarAlgebra.starTrace_apply, star_mul, hc.star_eq]
    ring
  have htop : (StarAlgebra.starTrace '' ((⊤ : Ideal R) : Set R)) =
      Set.range (StarAlgebra.starTrace : R → R) := by
    ext y
    simp
  rw [scaledTraceIdeal_span_singleton, htr, span_range_mul_eq, scaledTraceIdeal_def, htop]

/-- Skew-adjoint principal trace ideal formula. -/
theorem scaledTraceIdeal_span_singleton_of_mem_skewAdjoint {c : R} (hc : c ∈ skewAdjoint R) :
    scaledTraceIdeal R (Ideal.span {c}) =
      Ideal.span {c} * Ideal.span (Set.range fun r : R ↦ r - star r) := by
  have htr : (fun r : R ↦ StarAlgebra.starTrace (r * c)) = fun r ↦ c * (r - star r) := by
    ext r
    rw [StarAlgebra.starTrace_apply, star_mul, skewAdjoint.mem_iff.mp hc]
    ring
  rw [scaledTraceIdeal_span_singleton, htr, span_range_mul_eq]

/-- In any involutive DVR `R`, `scaledTraceIdeal R (maximalIdeal R ^ (2 * k)) =
maximalIdeal R ^ (2 * k) * scaledTraceIdeal R ⊤`. -/
theorem scaledTraceIdeal_maximalIdeal_even_pow [IsDomain R] [IsDiscreteValuationRing R] (k : ℕ) :
    scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k)) =
      IsLocalRing.maximalIdeal R ^ (2 * k) * scaledTraceIdeal R ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [maximalIdeal_even_pow_eq_span_starNorm_pow hϖ k,
    scaledTraceIdeal_span_singleton_of_isSelfAdjoint ((StarAlgebra.isSelfAdjoint_starNorm ϖ).pow k)]

end FixedAndTraceLemmas

end FixedSubringAndScaledTraceIdeal

/-! ### 3. Local Ramification Predicates -/

section RamificationPredicates

/-- A commutative star ring `R` *has a unit star-trace* if `IsUnit (StarAlgebra.starTrace u)` for
some `u : R`. -/
def HasUnitStarTrace (R : Type*) [CommRing R] [StarRing R] : Prop :=
  ∃ u : R, IsUnit (StarAlgebra.starTrace u)

/-- Explicit definitional formula for `HasUnitStarTrace`. -/
theorem hasUnitStarTrace_def (R : Type*) [CommRing R] [StarRing R] :
    HasUnitStarTrace R = ∃ u : R, IsUnit (StarAlgebra.starTrace u) := by rfl

/-- Tame ramification condition on an involutive DVR `R`: `IsUnit (2 : R)`, an irreducible
skew-adjoint `ϖ`, and `∀ x, x - star x ∈ IsLocalRing.maximalIdeal R`. -/
def IsTamelyRamifiedDvr (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [StarRing R] : Prop :=
  IsUnit (2 : R) ∧ ∃ ϖ : R, Irreducible ϖ ∧ star ϖ = -ϖ ∧
    ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R

/-- Explicit definitional formula for `IsTamelyRamifiedDvr`. -/
theorem isTamelyRamifiedDvr_def (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [StarRing R] :
    IsTamelyRamifiedDvr R =
      (IsUnit (2 : R) ∧ ∃ ϖ : R, Irreducible ϖ ∧ star ϖ = -ϖ ∧
        ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R) := by rfl

/-- Dyadic ramification condition on an involutive DVR `R`: `¬ IsUnit (2 : R)`, `(2 : R) ≠ 0`,
and an irreducible `ϖ` with `ϖ ≠ star ϖ` and `∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R`
(trivial action of `star` on the residue field). -/
def IsDyadicRamifiedDvr (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [StarRing R] : Prop :=
  ¬ IsUnit (2 : R) ∧ (2 : R) ≠ 0 ∧ ∃ ϖ : R, Irreducible ϖ ∧ ϖ ≠ star ϖ ∧
    ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R

/-- Explicit definitional formula for `IsDyadicRamifiedDvr`. -/
theorem isDyadicRamifiedDvr_def (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [StarRing R] :
    IsDyadicRamifiedDvr R =
      (¬ IsUnit (2 : R) ∧ (2 : R) ≠ 0 ∧ ∃ ϖ : R, Irreducible ϖ ∧ ϖ ≠ star ϖ ∧
        ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R) := by rfl

end RamificationPredicates

/-! ### 4. Unit-Trace Regime, Tame Parity/Alternation, and Dyadic Defect Exponent -/

section UnitStarTraceTheory

variable {R : Type*} [CommRing R] [StarRing R]

/-- `HasUnitStarTrace R` holds iff there exists `u : R` with `StarAlgebra.starTrace u = 1`. -/
theorem hasUnitStarTrace_iff_exists_eq_one :
    HasUnitStarTrace R ↔ ∃ u : R, StarAlgebra.starTrace u = 1 := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm ▸ isUnit_one⟩⟩
  rintro ⟨v, hv⟩
  let t : Rˣ := hv.unit
  have ht_val : (t : R) = StarAlgebra.starTrace v := IsUnit.unit_spec hv
  have ht_sa : star (t : R) = (t : R) := ht_val ▸ (StarAlgebra.isSelfAdjoint_starTrace v).star_eq
  have hinv_sa : star (↑t⁻¹ : R) = (↑t⁻¹ : R) := by
    have hmul : star (↑t⁻¹ : R) * (t : R) = 1 := by
      rw [← ht_sa, ← star_mul, t.mul_inv, star_one]
    calc
      star (↑t⁻¹ : R) = (star (↑t⁻¹ : R) * (t : R)) * ↑t⁻¹ := by rw [mul_assoc, t.mul_inv, mul_one]
      _ = ↑t⁻¹ := by rw [hmul, one_mul]
  refine ⟨(↑t⁻¹ : R) * v, ?_⟩
  have hlin : (↑t⁻¹ : R) * v + star ((↑t⁻¹ : R) * v) = (↑t⁻¹ : R) * (v + star v) := by
    rw [star_mul, hinv_sa]
    ring
  rw [StarAlgebra.starTrace_apply, hlin, ← StarAlgebra.starTrace_apply, ← ht_val, t.inv_mul]

/-- `HasUnitStarTrace R` implies `scaledTraceIdeal R ⊤ = ⊤`. -/
theorem scaledTraceIdeal_top_eq_top_of_hasUnitStarTrace (hR : HasUnitStarTrace R) :
    scaledTraceIdeal R ⊤ = ⊤ := by
  obtain ⟨u, hu⟩ := hasUnitStarTrace_iff_exists_eq_one.mp hR
  rw [Ideal.eq_top_iff_one, ← hu]
  exact starTrace_mem_scaledTraceIdeal trivial

/-- Over a local ring `R`, `HasUnitStarTrace R ↔ scaledTraceIdeal R ⊤ = ⊤`. -/
theorem hasUnitStarTrace_iff_scaledTraceIdeal_top_eq_top [IsLocalRing R] :
    HasUnitStarTrace R ↔ scaledTraceIdeal R ⊤ = ⊤ := by
  refine ⟨scaledTraceIdeal_top_eq_top_of_hasUnitStarTrace, fun htop ↦ ?_⟩
  by_contra hno
  have hle : scaledTraceIdeal R ⊤ ≤ IsLocalRing.maximalIdeal R := by
    rw [scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨x, -, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦ hno ⟨x, hu⟩
  rw [htop] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)

/-- `IsUnit (2 : R)` implies `HasUnitStarTrace R`. -/
theorem hasUnitStarTrace_of_isUnit_two (h2 : IsUnit (2 : R)) : HasUnitStarTrace R := by
  refine ⟨1, ?_⟩
  rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two]
  exact h2

/-- Under `HasUnitStarTrace R`, `scaledTraceIdeal R (Ideal.span {c}) = Ideal.span {c}` for any
self-adjoint `c : R`. -/
theorem scaledTraceIdeal_eq_of_selfAdjoint_gen (hR : HasUnitStarTrace R) {c : R}
    (hc : IsSelfAdjoint c) : scaledTraceIdeal R (Ideal.span {c}) = Ideal.span {c} := by
  rw [scaledTraceIdeal_span_singleton_of_isSelfAdjoint hc,
    scaledTraceIdeal_top_eq_top_of_hasUnitStarTrace hR, Ideal.mul_top]

/-- Under `HasUnitStarTrace R`, every even maximal-ideal power equals its own scaled trace ideal. -/
theorem scaledTraceIdeal_maximalIdeal_even_pow_of_hasUnitStarTrace [IsDomain R]
    [IsDiscreteValuationRing R] (hR : HasUnitStarTrace R) (k : ℕ) :
    scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k)) =
      IsLocalRing.maximalIdeal R ^ (2 * k) := by
  rw [scaledTraceIdeal_maximalIdeal_even_pow, scaledTraceIdeal_top_eq_top_of_hasUnitStarTrace hR,
    Ideal.mul_top]

/-- Under `HasUnitStarTrace R` and a self-adjoint uniformizer `ϖ`, `scaledTraceIdeal R I = I` for
every ideal `I : Ideal R`. -/
theorem scaledTraceIdeal_eq_self_of_selfAdjoint_irreducible [IsDomain R] [IsDiscreteValuationRing R]
    (hR : HasUnitStarTrace R) {ϖ : R} (hϖ : Irreducible ϖ) (hsa : IsSelfAdjoint ϖ) (I : Ideal R) :
    scaledTraceIdeal R I = I := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact scaledTraceIdeal_bot R
  · obtain ⟨n, rfl⟩ := dvr_nonzeroIdeal_eq_maximalIdeal_pow hI
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact scaledTraceIdeal_eq_of_selfAdjoint_gen hR (hsa.pow n)

end UnitStarTraceTheory

section TamelyRamifiedTheory

variable {R : Type*} [CommRing R] [StarRing R]

/-- Every tamely ramified involutive DVR satisfies `HasUnitStarTrace`. -/
theorem IsTamelyRamifiedDvr.hasUnitStarTrace [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsTamelyRamifiedDvr R) : HasUnitStarTrace R :=
  hasUnitStarTrace_of_isUnit_two hR.1

/-- Self-adjoint unit-times-even-power factorization `s = u * ϖ ^ (2 * k)` in a tamely ramified
involutive DVR. -/
theorem exists_selfAdjoint_unit_mul_even_pow_of_isSelfAdjoint [IsDomain R]
    [IsDiscreteValuationRing R] (h2 : IsUnit (2 : R)) {ϖ : R} (hϖ : Irreducible ϖ)
    (hstarϖ : star ϖ = -ϖ) (hdiff : ∀ x : R, x - star x ∈ Ideal.span {ϖ}) {s : R} (hs0 : s ≠ 0)
    (hs : IsSelfAdjoint s) :
    ∃ (k : ℕ) (u : Rˣ), IsSelfAdjoint (u : R) ∧ s = (u : R) * ϖ ^ (2 * k) := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  have hstar_pow : star ((u : R) * ϖ ^ n) = ((-1 : R) ^ n * star (u : R)) * ϖ ^ n := by
    rw [star_mul, star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow]
    ring
  have hu_eq : (u : R) = (-1 : R) ^ n * star (u : R) :=
    mul_right_cancel₀ (pow_ne_zero n hϖ.ne_zero) (hs.star_eq.symm.trans hstar_pow)
  have heven : Even n := by
    by_contra hnot_even
    have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_even
    have hskew : (u : R) = -star (u : R) := by
      rw [hodd.neg_one_pow, neg_one_mul] at hu_eq
      exact hu_eq
    have htwo_u : (2 : R) * (u : R) = (u : R) - star (u : R) := by linear_combination hskew
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htwo_u ▸ hdiff (u : R))
    exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨q, hq⟩ (h2.mul u.isUnit))
  obtain ⟨k, hk⟩ := heven
  have hk2 : n = 2 * k := by omega
  subst hk2
  rw [(even_two_mul k).neg_one_pow, one_mul] at hu_eq
  exact ⟨k, u, isSelfAdjoint_iff.mpr hu_eq.symm, rfl⟩

/-- Parity of self-adjoint valuations: in a tamely ramified involutive DVR `R`, every nonzero
self-adjoint element `s : R` has `Even` discrete valuation. -/
theorem even_addVal_of_isSelfAdjoint [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsTamelyRamifiedDvr R) {s : R} (hs0 : s ≠ 0) (hs : IsSelfAdjoint s) :
    Even (IsDiscreteValuationRing.addVal R s) := by
  obtain ⟨h2, ϖ, hϖ, hstarϖ, hdiff⟩ := hR
  obtain ⟨k, u, -, rfl⟩ :=
    exists_selfAdjoint_unit_mul_even_pow_of_isSelfAdjoint h2 hϖ hstarϖ
      (fun x ↦ hϖ.maximalIdeal_eq ▸ hdiff x) hs0 hs
  rw [IsDiscreteValuationRing.addVal_def' u hϖ (2 * k)]
  refine ⟨(k : ℕ∞), ?_⟩
  rw [← Nat.cast_add, two_mul]

/-- In a tamely ramified involutive DVR `R`, no irreducible element is self-adjoint. -/
theorem not_isSelfAdjoint_of_irreducible_of_isTamelyRamifiedDvr [IsDomain R]
    [IsDiscreteValuationRing R] (hR : IsTamelyRamifiedDvr R) {π : R} (hπ : Irreducible π) :
    ¬ IsSelfAdjoint π := by
  intro hsa
  obtain ⟨z, hz⟩ := even_addVal_of_isSelfAdjoint hR hπ.ne_zero hsa
  rw [IsDiscreteValuationRing.addVal_uniformizer hπ] at hz
  cases z with
  | top => simp at hz
  | coe m =>
    norm_cast at hz
    omega

/-- Even-power trace ideal identity `scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k)}) =
Ideal.span {ϖ ^ (2 * k)}` in the tamely ramified setting. -/
theorem scaledTraceIdeal_even_pow_of_tamelyRamified (h2 : IsUnit (2 : R)) {ϖ : R}
    (hstarϖ : star ϖ = -ϖ) (k : ℕ) :
    scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k)}) = Ideal.span {ϖ ^ (2 * k)} := by
  have hsa : IsSelfAdjoint (ϖ ^ (2 * k)) := by
    rw [isSelfAdjoint_iff, star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow,
      (even_two_mul k).neg_one_pow, one_mul]
  exact scaledTraceIdeal_eq_of_selfAdjoint_gen (hasUnitStarTrace_of_isUnit_two h2) hsa

/-- Maximal-ideal even-power trace ideal identity under `IsTamelyRamifiedDvr R`. -/
theorem scaledTraceIdeal_maximalIdeal_even_pow_of_isTamelyRamifiedDvr [IsDomain R]
    [IsDiscreteValuationRing R] (hR : IsTamelyRamifiedDvr R) (k : ℕ) :
    scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k)) =
      IsLocalRing.maximalIdeal R ^ (2 * k) :=
  scaledTraceIdeal_maximalIdeal_even_pow_of_hasUnitStarTrace hR.hasUnitStarTrace k

/-- Odd-power trace ideal identity `scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k + 1)}) =
Ideal.span {ϖ ^ (2 * k + 2)}` in the tamely ramified setting. -/
theorem scaledTraceIdeal_odd_pow_of_tamelyRamified (h2 : IsUnit (2 : R)) {ϖ : R}
    (hstarϖ : star ϖ = -ϖ) (hdiff : ∀ x : R, x - star x ∈ Ideal.span {ϖ}) (k : ℕ) :
    scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k + 1)}) = Ideal.span {ϖ ^ (2 * k + 2)} := by
  have hskew : ϖ ^ (2 * k + 1) ∈ skewAdjoint R := by
    rw [skewAdjoint.mem_iff, star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow,
      (odd_two_mul_add_one k).neg_one_pow, neg_one_mul]
  refine le_antisymm ?_ ?_
  · rw [scaledTraceIdeal_span_singleton_of_mem_skewAdjoint hskew, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hsub : Ideal.span (Set.range fun r : R ↦ r - star r) ≤ Ideal.span {ϖ} :=
      Ideal.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ hdiff r
    obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton'.mp (hsub hb)
    exact Ideal.mem_span_singleton'.mpr ⟨r₁ * r₂, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : ϖ ^ (2 * k + 2) ∈ Ideal.span {ϖ ^ (2 * k + 1)} :=
      Ideal.mem_span_singleton'.mpr ⟨ϖ, by ring⟩
    have hsa : IsSelfAdjoint (ϖ ^ (2 * k + 2)) := by
      have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
      rw [isSelfAdjoint_iff, star_pow, hstarϖ, neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow,
        one_mul]
    have htr : StarAlgebra.starTrace (ϖ ^ (2 * k + 2)) = (2 : R) * ϖ ^ (2 * k + 2) := by
      rw [StarAlgebra.starTrace_apply, hsa.star_eq]
      ring
    have htr_mem := htr ▸ starTrace_mem_scaledTraceIdeal hmem
    let u2 : Rˣ := h2.unit
    have hmul := Ideal.mul_mem_left _ (↑u2⁻¹ : R) htr_mem
    have hu2 : (u2 : R) = 2 := IsUnit.unit_spec h2
    rwa [← mul_assoc, ← hu2, u2.inv_mul, one_mul] at hmul

/-- Strict containment `scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k + 1)}) <
Ideal.span {ϖ ^ (2 * k + 1)}` in a tamely ramified involutive DVR. -/
theorem scaledTraceIdeal_odd_pow_lt_of_tamelyRamified [IsDomain R] [IsDiscreteValuationRing R]
    (h2 : IsUnit (2 : R)) {ϖ : R} (hϖ : Irreducible ϖ) (hstarϖ : star ϖ = -ϖ)
    (hdiff : ∀ x : R, x - star x ∈ Ideal.span {ϖ}) (k : ℕ) :
    scaledTraceIdeal R (Ideal.span {ϖ ^ (2 * k + 1)}) < Ideal.span {ϖ ^ (2 * k + 1)} := by
  rw [scaledTraceIdeal_odd_pow_of_tamelyRamified h2 hstarϖ hdiff k]
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.mpr ⟨ϖ, by ring⟩
  · rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] at heq
    have hinj := dvr_maximalIdeal_pow_injective R heq
    omega

/-- Maximal-ideal odd-power trace-ideal alternation and strict containment under
`IsTamelyRamifiedDvr R`. -/
theorem scaledTraceIdeal_maximalIdeal_odd_pow_of_isTamelyRamifiedDvr [IsDomain R]
    [IsDiscreteValuationRing R] (hR : IsTamelyRamifiedDvr R) (k : ℕ) :
    scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k + 1)) =
        IsLocalRing.maximalIdeal R ^ (2 * k + 2) ∧
      scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k + 1)) <
        IsLocalRing.maximalIdeal R ^ (2 * k + 1) := by
  obtain ⟨h2, ϖ, hϖ, hstarϖ, hdiff⟩ := hR
  have hdiff' : ∀ x : R, x - star x ∈ Ideal.span {ϖ} := fun x ↦ hϖ.maximalIdeal_eq ▸ hdiff x
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  exact ⟨scaledTraceIdeal_odd_pow_of_tamelyRamified h2 hstarϖ hdiff' k,
    scaledTraceIdeal_odd_pow_lt_of_tamelyRamified h2 hϖ hstarϖ hdiff' k⟩

end TamelyRamifiedTheory

section DyadicRamifiedTheory

variable {R : Type*} [CommRing R] [StarRing R]

/-- Under `IsDyadicRamifiedDvr R`, `(2 : R) ∈ IsLocalRing.maximalIdeal R`. -/
theorem IsDyadicRamifiedDvr.two_mem_maximalIdeal [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) :
    (2 : R) ∈ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.mem_maximalIdeal (2 : R)).mpr hR.1

/-- Under `IsDyadicRamifiedDvr R`, `StarAlgebra.starTrace 1 = 2 ∈ maximalIdeal R`. -/
theorem IsDyadicRamifiedDvr.starTrace_one_mem_maximalIdeal [IsDomain R]
    [IsDiscreteValuationRing R] (hR : IsDyadicRamifiedDvr R) :
    StarAlgebra.starTrace (1 : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two]
  exact hR.two_mem_maximalIdeal

/-- Under `IsDyadicRamifiedDvr R`, `1 ≤ addVal R (2 : R)`. -/
theorem IsDyadicRamifiedDvr.one_le_addVal_two [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) : 1 ≤ IsDiscreteValuationRing.addVal R (2 : R) := by
  have hmem : (2 : R) ∈ IsLocalRing.maximalIdeal R ^ 1 := by
    rw [pow_one]
    exact hR.two_mem_maximalIdeal
  simpa using dvr_mem_maximalIdeal_pow_iff_le_addVal.mp hmem

/-- Under `IsDyadicRamifiedDvr R`, `addVal R (2 : R) ≠ ⊤`. -/
theorem IsDyadicRamifiedDvr.addVal_two_ne_top [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) : IsDiscreteValuationRing.addVal R (2 : R) ≠ ⊤ :=
  IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hR.2.1

/-- `IsDyadicRamifiedDvr R` and `IsTamelyRamifiedDvr R` are mutually exclusive. -/
theorem IsDyadicRamifiedDvr.not_isTamelyRamifiedDvr [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) : ¬ IsTamelyRamifiedDvr R :=
  fun ht ↦ hR.1 ht.1

/-- Under `IsDyadicRamifiedDvr R`, `star` acts trivially on the residue field:
`x - star x ∈ maximalIdeal R` for every `x : R`. -/
theorem IsDyadicRamifiedDvr.sub_star_mem_maximalIdeal [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) (x : R) : x - star x ∈ IsLocalRing.maximalIdeal R :=
  hR.2.2.choose_spec.2.2 x

/-- In a local star ring with `¬ IsUnit (2 : R)`, `scaledTraceIdeal R ⊤ ≤ maximalIdeal R` holds iff
`∀ x : R, x - star x ∈ maximalIdeal R`. -/
theorem scaledTraceIdeal_top_le_maximalIdeal_iff_sub_star_mem [IsLocalRing R]
    (h2 : ¬ IsUnit (2 : R)) :
    scaledTraceIdeal R ⊤ ≤ IsLocalRing.maximalIdeal R ↔
      ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R := by
  have h2m : (2 : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal (2 : R)).mpr h2
  refine ⟨fun hle x ↦ ?_, fun hsub ↦ ?_⟩
  · have htr := hle (starTrace_mem_scaledTraceIdeal (x := x) trivial)
    have heq : x - star x = (2 : R) * x - StarAlgebra.starTrace x := by
      rw [StarAlgebra.starTrace_apply]
      ring
    exact heq ▸ Ideal.sub_mem _ (Ideal.mul_mem_right x _ h2m) htr
  · rw [scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨x, -, rfl⟩
    have heq : StarAlgebra.starTrace x = (2 : R) * x - (x - star x) := by
      rw [StarAlgebra.starTrace_apply]
      ring
    exact heq ▸ Ideal.sub_mem _ (Ideal.mul_mem_right x _ h2m) (hsub x)

/-- In a local star ring with `¬ IsUnit (2 : R)` and `∀ x, x - star x ∈ maximalIdeal R`,
`¬ HasUnitStarTrace R` holds. -/
theorem not_hasUnitStarTrace_of_sub_star_mem_maximalIdeal [IsLocalRing R] (h2 : ¬ IsUnit (2 : R))
    (hsub : ∀ x : R, x - star x ∈ IsLocalRing.maximalIdeal R) : ¬ HasUnitStarTrace R := by
  rw [hasUnitStarTrace_iff_scaledTraceIdeal_top_eq_top]
  intro htop
  have hle := (scaledTraceIdeal_top_le_maximalIdeal_iff_sub_star_mem h2).mpr hsub
  rw [htop] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)

/-- Under `IsDyadicRamifiedDvr R`, `scaledTraceIdeal R ⊤ ≤ maximalIdeal R`. -/
theorem IsDyadicRamifiedDvr.scaledTraceIdeal_top_le_maximalIdeal [IsDomain R]
    [IsDiscreteValuationRing R] (hR : IsDyadicRamifiedDvr R) :
    scaledTraceIdeal R ⊤ ≤ IsLocalRing.maximalIdeal R :=
  (scaledTraceIdeal_top_le_maximalIdeal_iff_sub_star_mem hR.1).mpr hR.sub_star_mem_maximalIdeal

/-- Under `IsDyadicRamifiedDvr R`, `¬ HasUnitStarTrace R`. -/
theorem IsDyadicRamifiedDvr.not_hasUnitStarTrace [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) : ¬ HasUnitStarTrace R :=
  not_hasUnitStarTrace_of_sub_star_mem_maximalIdeal hR.1 hR.sub_star_mem_maximalIdeal

/-- Every involutive DVR satisfying `HasUnitStarTrace R` fails `IsDyadicRamifiedDvr R`. -/
theorem not_isDyadicRamifiedDvr_of_hasUnitStarTrace [IsDomain R] [IsDiscreteValuationRing R]
    (hR : HasUnitStarTrace R) : ¬ IsDyadicRamifiedDvr R :=
  fun hd ↦ hd.not_hasUnitStarTrace hR

/-- Under `IsDyadicRamifiedDvr R`, `scaledTraceIdeal R ⊤ ≠ ⊥` since
`2 = StarAlgebra.starTrace 1`. -/
theorem IsDyadicRamifiedDvr.scaledTraceIdeal_top_ne_bot [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) : scaledTraceIdeal R ⊤ ≠ ⊥ := by
  intro hbot
  have hmem : StarAlgebra.starTrace (1 : R) ∈ scaledTraceIdeal R ⊤ :=
    starTrace_mem_scaledTraceIdeal trivial
  rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two, hbot, Submodule.mem_bot] at hmem
  exact hR.2.1 hmem

/-- Existence and uniqueness of the positive trace-ideal exponent `e ≥ 1` in a dyadically ramified
involutive DVR. -/
theorem IsDyadicRamifiedDvr.exists_unique_trace_exponent [IsDomain R] [IsDiscreteValuationRing R]
    (hR : IsDyadicRamifiedDvr R) :
    ∃! e : ℕ, 1 ≤ e ∧ scaledTraceIdeal R ⊤ = IsLocalRing.maximalIdeal R ^ e ∧
      ∀ k : ℕ, scaledTraceIdeal R (IsLocalRing.maximalIdeal R ^ (2 * k)) =
        IsLocalRing.maximalIdeal R ^ (2 * k + e) := by
  obtain ⟨e, he⟩ := dvr_nonzeroIdeal_eq_maximalIdeal_pow hR.scaledTraceIdeal_top_ne_bot
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · have hle := hR.scaledTraceIdeal_top_le_maximalIdeal
      rw [he, pow_zero, Ideal.one_eq_top] at hle
      exact False.elim ((IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle))
    · exact hpos
  refine ⟨e, ⟨he_pos, he, fun k ↦ ?_⟩, fun e' ⟨_, he', _⟩ ↦ ?_⟩
  · rw [scaledTraceIdeal_maximalIdeal_even_pow, he, ← pow_add]
  · exact dvr_maximalIdeal_pow_injective R (he'.symm.trans he)

end DyadicRamifiedTheory

/-! ### 5. Concrete Involutive DVR Models and Unconditional Separation Witnesses -/

section StarAtPrimeModel
/-- Prime localization `Localization.AtPrime P` of a commutative star ring `A` at a `star`-invariant
prime ideal `P`, carrying its canonically induced `StarRing` structure. -/
@[expose]
def StarAtPrime {A : Type*} [CommRing A] [StarRing A] (P : Ideal A) [P.IsPrime]
    (_hP : P = P.comap (starRingEnd A)) : Type _ :=
  Localization.AtPrime P
variable {A : Type*} [CommRing A] [StarRing A] (P : Ideal A) [P.IsPrime]
  (hP : P = P.comap (starRingEnd A))
/-- Commutative ring structure on `StarAtPrime P hP` inherited from `Localization.AtPrime P`. -/
noncomputable scoped instance instCommRingStarAtPrime : CommRing (StarAtPrime P hP) :=
  inferInstanceAs (CommRing (Localization.AtPrime P))

/-- Canonical `A`-algebra structure on `StarAtPrime P hP`. -/
noncomputable scoped instance instAlgebraStarAtPrime : Algebra A (StarAtPrime P hP) :=
  inferInstanceAs (Algebra A (Localization.AtPrime P))

scoped instance instIsLocalizationAtPrimeStarAtPrime :
    IsLocalization.AtPrime (StarAtPrime P hP) P :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime P) P)

scoped instance instIsLocalRingStarAtPrime : IsLocalRing (StarAtPrime P hP) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime P))

scoped instance instIsDomainStarAtPrime [IsDomain A] : IsDomain (StarAtPrime P hP) :=
  inferInstanceAs (IsDomain (Localization.AtPrime P))

/-- Induced involutive `StarRing` structure on `StarAtPrime P hP`. -/
noncomputable scoped instance instStarRingStarAtPrime : StarRing (StarAtPrime P hP) where
  star := Localization.localRingHom P P (starRingEnd A) hP
  star_involutive x := by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    change Localization.localRingHom P P (starRingEnd A) hP
      (Localization.localRingHom P P (starRingEnd A) hP
        (IsLocalization.mk' (Localization.AtPrime P) a s)) =
      IsLocalization.mk' (Localization.AtPrime P) a s
    rw [Localization.localRingHom_mk', Localization.localRingHom_mk']
    congr 1
    · exact star_star a
    · exact Subtype.ext (star_star s.1)
  star_mul x y :=
    ((Localization.localRingHom P P (starRingEnd A) hP).map_mul x y).trans (mul_comm _ _)
  star_add x y := (Localization.localRingHom P P (starRingEnd A) hP).map_add x y

/-- `algebraMap A (StarAtPrime P hP)` intertwines `star`. -/
@[scoped simp]
theorem star_algebraMap_starAtPrime (a : A) :
    star (algebraMap A (StarAtPrime P hP) a) = algebraMap A (StarAtPrime P hP) (star a) :=
  Localization.localRingHom_to_map P P (starRingEnd A) hP a

/-- Action of `star` on fractions `IsLocalization.mk'` in `StarAtPrime P hP`. -/
theorem star_mk'_starAtPrime (a : A) (s : P.primeCompl) :
    star (IsLocalization.mk' (StarAtPrime P hP) a s) =
      IsLocalization.mk' (StarAtPrime P hP) (star a) (⟨star s.1, fun hm ↦ s.2
        ((congrArg (· ∈ P) (star_star s.1)).mp ((SetLike.ext_iff.mp hP (star s.1)).mp hm))⟩ :
        P.primeCompl) :=
  Localization.localRingHom_mk' P P (starRingEnd A) hP a s

/-- Localizing a Dedekind star domain `A` at a nonzero `star`-invariant prime ideal yields an
`IsDiscreteValuationRing`. -/
theorem isDiscreteValuationRing_starAtPrime_of_dedekindDomain [IsDedekindDomain A] (hP0 : P ≠ ⊥) :
    IsDiscreteValuationRing (StarAtPrime P hP) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP0 (StarAtPrime P hP)

/-- If `StarAlgebra.starTrace a ∉ P` for some `a : A`, then `StarAtPrime P hP` satisfies
`HasUnitStarTrace`. -/
theorem hasUnitStarTrace_starAtPrime_of_notMem {a : A} (ha : StarAlgebra.starTrace a ∉ P) :
    HasUnitStarTrace (StarAtPrime P hP) := by
  refine ⟨algebraMap A (StarAtPrime P hP) a, ?_⟩
  have htr : StarAlgebra.starTrace (algebraMap A (StarAtPrime P hP) a) =
      algebraMap A (StarAtPrime P hP) (StarAlgebra.starTrace a) := by
    rw [StarAlgebra.starTrace_apply, star_algebraMap_starAtPrime, ← map_add,
      ← StarAlgebra.starTrace_apply]
  exact htr ▸ IsLocalization.map_units (StarAtPrime P hP)
    (⟨StarAlgebra.starTrace a, ha⟩ : P.primeCompl)

private lemma maximalIdeal_starAtPrime_eq_span {π : A} (hspan : P = Ideal.span {π}) :
    IsLocalRing.maximalIdeal (StarAtPrime P hP) =
      Ideal.span {algebraMap A (StarAtPrime P hP) π} := by
  refine (IsLocalization.AtPrime.map_eq_maximalIdeal P (StarAtPrime P hP)).symm.trans ?_
  refine (congrArg (Ideal.map (algebraMap A (StarAtPrime P hP))) hspan).trans ?_
  rw [Ideal.map_span, Set.image_singleton]

private lemma irreducible_algebraMap_starAtPrime [IsDomain (StarAtPrime P hP)] {π : A}
    (hspan : P = Ideal.span {π}) (hle : P.primeCompl ≤ A⁰) (hπ0 : π ≠ 0) :
    Irreducible (algebraMap A (StarAtPrime P hP) π) := by
  have hinj := IsLocalization.injective (StarAtPrime P hP) hle
  have hne : algebraMap A (StarAtPrime P hP) π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ0
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hne
    (maximalIdeal_starAtPrime_eq_span P hP hspan)

private lemma sub_star_mem_span_algebraMap_of_dvd {g : A}
    (hdvd : ∀ a b : A, g ∣ a * star b - star a * b) (x : StarAtPrime P hP) :
    x - star x ∈ Ideal.span {algebraMap A (StarAtPrime P hP) g} := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
  rw [star_mk'_starAtPrime]
  let s' : P.primeCompl := ⟨star s.1, fun hm ↦
    s.2 ((congrArg (· ∈ P) (star_star s.1)).mp ((SetLike.ext_iff.mp hP (star s.1)).mp hm))⟩
  rw [← IsLocalization.mk'_sub (M := P.primeCompl) (S := StarAtPrime P hP) a (star a) s s',
    Ideal.mem_span_singleton]
  obtain ⟨q, hq⟩ := hdvd a s.1
  refine ⟨IsLocalization.mk' (StarAtPrime P hP) q (s * s'), ?_⟩
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, IsLocalization.mk'_spec, ← map_mul]
  exact congrArg (algebraMap A (StarAtPrime P hP)) hq

private lemma isDyadicRamifiedDvr_starAtPrime [IsDomain (StarAtPrime P hP)]
    [IsDiscreteValuationRing (StarAtPrime P hP)] {π : A}
    (hspan : P = Ideal.span {π}) (hle : P.primeCompl ≤ A⁰) (hπ0 : π ≠ 0) (h2P : (2 : A) ∈ P)
    (h20 : (2 : A) ≠ 0) (hπstar : π ≠ star π)
    (hsub : ∀ x : StarAtPrime P hP, x - star x ∈ IsLocalRing.maximalIdeal (StarAtPrime P hP)) :
    IsDyadicRamifiedDvr (StarAtPrime P hP) := by
  let Rₚ := StarAtPrime P hP
  have hinj := IsLocalization.injective Rₚ hle
  have h2_nu : ¬ IsUnit (2 : Rₚ) := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← map_ofNat (algebraMap A Rₚ) 2]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ P 2).mpr h2P
  have h2_ne : (2 : Rₚ) ≠ 0 := by
    rw [← map_ofNat (algebraMap A Rₚ) 2]
    exact (map_ne_zero_iff (algebraMap A Rₚ) hinj).mpr h20
  let ϖ : Rₚ := algebraMap A Rₚ π
  have hϖ_ne : ϖ ≠ star ϖ := by
    rw [star_algebraMap_starAtPrime]
    exact fun heq ↦ hπstar (hinj heq)
  exact ⟨h2_nu, h2_ne, ϖ, irreducible_algebraMap_starAtPrime P hP hspan hle hπ0, hϖ_ne, hsub⟩

end StarAtPrimeModel
section PowerSeriesModel
/-- Formal power series `k⟦X⟧` equipped with the coefficient-alternating involution `X ↦ -X`. -/
@[expose]
def PowerSeriesNegDvr (k : Type*) : Type _ := PowerSeries k

/-- Commutative ring structure on `PowerSeriesNegDvr k` inherited from `PowerSeries k`. -/
noncomputable scoped instance instCommRingPowerSeriesNegDvr (k : Type*) [CommRing k] :
    CommRing (PowerSeriesNegDvr k) := inferInstanceAs (CommRing (PowerSeries k))

scoped instance instIsDomainPowerSeriesNegDvr (k : Type*) [CommRing k] [IsDomain k] :
    IsDomain (PowerSeriesNegDvr k) := inferInstanceAs (IsDomain (PowerSeries k))

noncomputable scoped instance instIsDiscreteValuationRingPowerSeriesNegDvr (k : Type*) [Field k] :
    IsDiscreteValuationRing (PowerSeriesNegDvr k) :=
  inferInstanceAs (IsDiscreteValuationRing (PowerSeries k))

/-- Alternating-sign `StarRing` structure `X ↦ -X` on `PowerSeriesNegDvr k`. -/
noncomputable scoped instance instStarRingPowerSeriesNegDvr (k : Type*) [CommRing k] :
    StarRing (PowerSeriesNegDvr k) where
  star f := PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n f
  star_involutive f := by
    let f' : PowerSeries k := f
    change (PowerSeries.mk fun n ↦ (-1 : k) ^ n *
      PowerSeries.coeff n (PowerSeries.mk fun m ↦ (-1 : k) ^ m * PowerSeries.coeff m f')) = f'
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  star_mul f g := by
    let f' : PowerSeries k := f
    let g' : PowerSeries k := g
    change (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n (f' * g')) =
      (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n g') *
        (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n f')
    rw [mul_comm (PowerSeries.mk _) (PowerSeries.mk _)]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  star_add f g := by
    let f' : PowerSeries k := f
    let g' : PowerSeries k := g
    change (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n (f' + g')) =
      (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n f') +
        (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n g')
    ext n
    simp only [map_add, PowerSeries.coeff_mk, mul_add]

/-- Over any field `k` with `(2 : k) ≠ 0`, `PowerSeriesNegDvr k` satisfies `IsTamelyRamifiedDvr`. -/
theorem isTamelyRamifiedDvr_powerSeriesNegDvr {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    IsTamelyRamifiedDvr (PowerSeriesNegDvr k) := by
  have h2u : IsUnit (2 : PowerSeriesNegDvr k) := by
    change IsUnit (2 : PowerSeries k)
    rw [← map_ofNat PowerSeries.C 2]
    exact (IsUnit.mk0 (2 : k) h2).map PowerSeries.C
  refine ⟨h2u, (PowerSeries.X : PowerSeries k), PowerSeries.irreducible_X, ?_, ?_⟩
  · change (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n PowerSeries.X) =
      -(PowerSeries.X : PowerSeries k)
    ext n
    rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X]
    split_ifs with hn
    · subst hn
      ring
    · ring
  · intro f
    let f' : PowerSeries k := f
    have hmax : IsLocalRing.maximalIdeal (PowerSeriesNegDvr k) =
        Ideal.span {(PowerSeries.X : PowerSeriesNegDvr k)} :=
      Irreducible.maximalIdeal_eq
        (PowerSeries.irreducible_X : Irreducible (PowerSeries.X : PowerSeriesNegDvr k))
    rw [hmax]
    change f' - (PowerSeries.mk fun n ↦ (-1 : k) ^ n * PowerSeries.coeff n f') ∈
      Ideal.span {(PowerSeries.X : PowerSeries k)}
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, pow_zero, one_mul,
      sub_self]

/-- Concrete equicharacteristic rational power-series witness for `IsTamelyRamifiedDvr`. -/
theorem isTamelyRamifiedDvr_powerSeriesNegDvr_rat :
    IsTamelyRamifiedDvr (PowerSeriesNegDvr ℚ) :=
  isTamelyRamifiedDvr_powerSeriesNegDvr (by norm_num)

end PowerSeriesModel

section GaussianWitnesses

private lemma span_comap_star_of_star_eq_mul {g u : GaussianInt} (hu : star g = g * u) :
    Ideal.span {g} = (Ideal.span {g}).comap (starRingEnd GaussianInt) := by
  have hdvd {z : GaussianInt} (hz : g ∣ z) : g ∣ star z := by
    obtain ⟨w, rfl⟩ := hz
    refine ⟨u * star w, ?_⟩
    rw [star_mul, hu]
    ring
  ext z
  simp only [Ideal.mem_comap, starRingEnd_apply, Ideal.mem_span_singleton]
  exact ⟨hdvd, fun h ↦ star_star z ▸ hdvd h⟩

/-- The inert prime ideal `(3) ≤ GaussianInt`. -/
def gaussianInertThreeIdeal : Ideal GaussianInt := Ideal.span {(3 : GaussianInt)}

/-- Explicit definitional formula for `gaussianInertThreeIdeal`. -/
theorem gaussianInertThreeIdeal_def :
    gaussianInertThreeIdeal = Ideal.span {(3 : GaussianInt)} := by rfl

/-- `gaussianInertThreeIdeal` is nonzero. -/
theorem gaussianInertThreeIdeal_ne_bot : gaussianInertThreeIdeal ≠ ⊥ := by
  rw [gaussianInertThreeIdeal_def, ne_eq, Ideal.span_singleton_eq_bot]
  decide

scoped instance isPrime_gaussianInertThreeIdeal : gaussianInertThreeIdeal.IsPrime := by
  rw [gaussianInertThreeIdeal_def, Ideal.span_singleton_prime (by decide : (3 : GaussianInt) ≠ 0)]
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 rfl

/-- `gaussianInertThreeIdeal` is `star`-invariant. -/
theorem gaussianInertThreeIdeal_comap_star :
    gaussianInertThreeIdeal = gaussianInertThreeIdeal.comap (starRingEnd GaussianInt) :=
  span_comap_star_of_star_eq_mul (u := 1) (by decide)

/-- `ℤ[i]_{(3)}` is a discrete valuation ring. -/
scoped instance isDiscreteValuationRing_gaussianInertThree :
    IsDiscreteValuationRing
      (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) :=
  isDiscreteValuationRing_starAtPrime_of_dedekindDomain gaussianInertThreeIdeal
    gaussianInertThreeIdeal_comap_star gaussianInertThreeIdeal_ne_bot

/-- `ℤ[i]_{(3)}` satisfies `HasUnitStarTrace`. -/
theorem hasUnitStarTrace_gaussianInertThree :
    HasUnitStarTrace (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) := by
  refine hasUnitStarTrace_starAtPrime_of_notMem gaussianInertThreeIdeal
    gaussianInertThreeIdeal_comap_star (a := 1) ?_
  rw [gaussianInertThreeIdeal_def, Ideal.mem_span_singleton, StarAlgebra.starTrace_apply, star_one,
    one_add_one_eq_two]
  change ¬ (((3 : ℤ) : GaussianInt) ∣ ((2 : ℤ) : GaussianInt))
  rw [Zsqrtd.intCast_dvd_intCast]
  decide

/-- The involution on `ℤ[i]_{(3)}` is nontrivial. -/
theorem exists_not_isSelfAdjoint_gaussianInertThree :
    ∃ x : StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star,
      ¬ IsSelfAdjoint x := by
  refine ⟨algebraMap GaussianInt _ ⟨0, 1⟩, ?_⟩
  rw [isSelfAdjoint_iff, star_algebraMap_starAtPrime]
  intro heq
  have hinj := IsLocalization.injective
    (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star)
    gaussianInertThreeIdeal.primeCompl_le_nonZeroDivisors
  have hgi := hinj heq.symm
  revert hgi
  decide

/-- `ℤ[i]_{(3)}` fails `IsTamelyRamifiedDvr` because `3` is a self-adjoint uniformizer. -/
theorem not_isTamelyRamifiedDvr_gaussianInertThree :
    ¬ IsTamelyRamifiedDvr
      (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) := by
  have hϖ₃ := irreducible_algebraMap_starAtPrime gaussianInertThreeIdeal
    gaussianInertThreeIdeal_comap_star gaussianInertThreeIdeal_def
    gaussianInertThreeIdeal.primeCompl_le_nonZeroDivisors (by decide)
  have hsa : IsSelfAdjoint (algebraMap GaussianInt
      (StarAtPrime gaussianInertThreeIdeal gaussianInertThreeIdeal_comap_star) 3) := by
    rw [isSelfAdjoint_iff, star_algebraMap_starAtPrime]
    exact congrArg _ (by decide)
  exact fun ht ↦ not_isSelfAdjoint_of_irreducible_of_isTamelyRamifiedDvr ht hϖ₃ hsa

/-- The dyadic ramified prime ideal `(1 + i) ≤ GaussianInt`. -/
def gaussianDyadicIdeal : Ideal GaussianInt := Ideal.span {(⟨1, 1⟩ : GaussianInt)}

/-- Explicit definitional formula for `gaussianDyadicIdeal`. -/
theorem gaussianDyadicIdeal_def :
    gaussianDyadicIdeal = Ideal.span {(⟨1, 1⟩ : GaussianInt)} := by rfl

/-- `gaussianDyadicIdeal` is nonzero. -/
theorem gaussianDyadicIdeal_ne_bot : gaussianDyadicIdeal ≠ ⊥ := by
  rw [gaussianDyadicIdeal_def, ne_eq, Ideal.span_singleton_eq_bot]
  decide

private lemma irreducible_one_add_I : Irreducible (⟨1, 1⟩ : GaussianInt) := by
  have hnu : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_one_iff]
    decide
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have hnorm : a.norm.natAbs * b.norm.natAbs = 2 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
    decide
  rcases (Nat.dvd_prime Nat.prime_two).mp ⟨b.norm.natAbs, hnorm.symm⟩ with ha1 | ha2
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
  · rw [ha2] at hnorm
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by omega))

scoped instance isPrime_gaussianDyadicIdeal : gaussianDyadicIdeal.IsPrime := by
  rw [gaussianDyadicIdeal_def,
    Ideal.span_singleton_prime (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0)]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_one_add_I

/-- `gaussianDyadicIdeal` is `star`-invariant. -/
theorem gaussianDyadicIdeal_comap_star :
    gaussianDyadicIdeal = gaussianDyadicIdeal.comap (starRingEnd GaussianInt) :=
  span_comap_star_of_star_eq_mul (u := ⟨0, -1⟩) (by decide)

/-- `ℤ[i]_{(1+i)}` is a discrete valuation ring. -/
scoped instance isDiscreteValuationRing_gaussianDyadic :
    IsDiscreteValuationRing (StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star) :=
  isDiscreteValuationRing_starAtPrime_of_dedekindDomain gaussianDyadicIdeal
    gaussianDyadicIdeal_comap_star gaussianDyadicIdeal_ne_bot

private lemma sub_star_mem_maximalIdeal_sq_gaussianDyadic
    (x : StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star) :
    x - star x ∈
      IsLocalRing.maximalIdeal (StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star) ^
        2 := by
  rw [maximalIdeal_starAtPrime_eq_span gaussianDyadicIdeal gaussianDyadicIdeal_comap_star
    gaussianDyadicIdeal_def, Ideal.span_singleton_pow, ← map_pow]
  refine sub_star_mem_span_algebraMap_of_dvd gaussianDyadicIdeal gaussianDyadicIdeal_comap_star
    (fun a b ↦ ⟨⟨a.im * b.re - a.re * b.im, 0⟩, ?_⟩) x
  ext
  · change (a * star b - star a * b).re =
      (((⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩) * ⟨a.im * b.re - a.re * b.im, 0⟩).re
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    ring
  · change (a * star b - star a * b).im =
      (((⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩) * ⟨a.im * b.re - a.re * b.im, 0⟩).im
    simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    ring

/-- `ℤ[i]_{(1+i)}` satisfies `IsDyadicRamifiedDvr`. -/
theorem isDyadicRamifiedDvr_gaussianDyadic :
    IsDyadicRamifiedDvr (StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star) :=
  isDyadicRamifiedDvr_starAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star
    gaussianDyadicIdeal_def gaussianDyadicIdeal.primeCompl_le_nonZeroDivisors (by decide)
    (Ideal.mem_span_singleton.mpr ⟨⟨1, -1⟩, by decide⟩) (by decide) (by decide) fun x ↦
      Ideal.pow_le_self (by decide : 2 ≠ 0) (sub_star_mem_maximalIdeal_sq_gaussianDyadic x)

/-- `ℤ[i]_{(1+i)}` fails `HasUnitStarTrace`. -/
theorem not_hasUnitStarTrace_gaussianDyadic :
    ¬ HasUnitStarTrace (StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star) :=
  isDyadicRamifiedDvr_gaussianDyadic.not_hasUnitStarTrace

/-- In `ℤ[i]_{(1+i)}`, both `scaledTraceIdeal R (maximalIdeal R)` and `scaledTraceIdeal R ⊤` equal
`maximalIdeal R ^ 2`. -/
theorem scaledTraceIdeal_maximalIdeal_gaussianDyadic :
    let R₁ := StarAtPrime gaussianDyadicIdeal gaussianDyadicIdeal_comap_star
    scaledTraceIdeal R₁ (IsLocalRing.maximalIdeal R₁) = IsLocalRing.maximalIdeal R₁ ^ 2 ∧
      scaledTraceIdeal R₁ ⊤ = IsLocalRing.maximalIdeal R₁ ^ 2 := by
  intro R₁
  let ϖ : R₁ := algebraMap GaussianInt R₁ ⟨1, 1⟩
  have hmax := maximalIdeal_starAtPrime_eq_span gaussianDyadicIdeal gaussianDyadicIdeal_comap_star
    gaussianDyadicIdeal_def
  have h2_sq : (2 : R₁) ∈ IsLocalRing.maximalIdeal R₁ ^ 2 := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      ← map_ofNat (algebraMap GaussianInt R₁) 2]
    refine ⟨algebraMap GaussianInt R₁ ⟨0, -1⟩, ?_⟩
    rw [← map_pow, ← map_mul]
    exact congrArg (algebraMap GaussianInt R₁) (by decide)
  have htop_le : scaledTraceIdeal R₁ ⊤ ≤ IsLocalRing.maximalIdeal R₁ ^ 2 := by
    rw [scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨x, -, rfl⟩
    have heq : StarAlgebra.starTrace x = (2 : R₁) * x - (x - star x) := by
      rw [StarAlgebra.starTrace_apply]
      ring
    exact heq ▸ Ideal.sub_mem _ (Ideal.mul_mem_right x _ h2_sq)
      (sub_star_mem_maximalIdeal_sq_gaussianDyadic x)
  have hsq_le_max : IsLocalRing.maximalIdeal R₁ ^ 2 ≤
      scaledTraceIdeal R₁ (IsLocalRing.maximalIdeal R₁) := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have htr_mem := starTrace_mem_scaledTraceIdeal (I := IsLocalRing.maximalIdeal R₁)
      (hmax ▸ Ideal.subset_span rfl : ϖ ∈ IsLocalRing.maximalIdeal R₁)
    have htr_eq : StarAlgebra.starTrace ϖ = algebraMap GaussianInt R₁ ⟨0, -1⟩ * ϖ ^ 2 := by
      rw [StarAlgebra.starTrace_apply, star_algebraMap_starAtPrime, ← map_add, ← map_pow,
        ← map_mul]
      exact congrArg (algebraMap GaussianInt R₁) (by decide)
    rw [htr_eq] at htr_mem
    have hmul := Ideal.mul_mem_left _ (algebraMap GaussianInt R₁ ⟨0, 1⟩) htr_mem
    have hi_one : algebraMap GaussianInt R₁ ⟨0, 1⟩ * algebraMap GaussianInt R₁ ⟨0, -1⟩ = 1 := by
      rw [← map_mul, ← map_one (algebraMap GaussianInt R₁)]
      exact congrArg (algebraMap GaussianInt R₁) (by decide)
    rw [← mul_assoc, hi_one, one_mul, hmax] at hmul
    exact hmul
  have hmax_le_top : scaledTraceIdeal R₁ (IsLocalRing.maximalIdeal R₁) ≤ scaledTraceIdeal R₁ ⊤ :=
    scaledTraceIdeal_mono le_top
  exact ⟨le_antisymm (hmax_le_top.trans htop_le) hsq_le_max,
    le_antisymm htop_le (hsq_le_max.trans hmax_le_top)⟩

end GaussianWitnesses

section ZsqrtdRamifiedFamily

/-- The ramified prime ideal `(√-p) ≤ Zsqrtd (-(p : ℤ))` above `p : ℕ`. -/
def zsqrtdRamifiedIdeal (p : ℕ) : Ideal (Zsqrtd (-(p : ℤ))) := Ideal.span {Zsqrtd.sqrtd}

/-- Explicit definitional formula for `zsqrtdRamifiedIdeal`. -/
theorem zsqrtdRamifiedIdeal_def (p : ℕ) :
    zsqrtdRamifiedIdeal p = Ideal.span {Zsqrtd.sqrtd} := by rfl

/-- For every `p : ℕ`, `zsqrtdRamifiedIdeal p` is nonzero. -/
theorem zsqrtdRamifiedIdeal_ne_bot (p : ℕ) : zsqrtdRamifiedIdeal p ≠ ⊥ := by
  rw [zsqrtdRamifiedIdeal_def, ne_eq, Ideal.span_singleton_eq_bot]
  intro h
  have him : (Zsqrtd.sqrtd : Zsqrtd (-(p : ℤ))).im = 0 := congrArg Zsqrtd.im h
  simp at him

/-- Membership in `zsqrtdRamifiedIdeal p` holds iff `(p : ℤ) ∣ z.re`. -/
theorem mem_zsqrtdRamifiedIdeal_iff (p : ℕ) (z : Zsqrtd (-(p : ℤ))) :
    z ∈ zsqrtdRamifiedIdeal p ↔ (p : ℤ) ∣ z.re := by
  rw [zsqrtdRamifiedIdeal_def, Ideal.mem_span_singleton]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨-w.im, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨⟨z.im, -q⟩, ?_⟩⟩
  · rw [hw]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
    ring
  · ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, hq]
      ring
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
      ring

private def zsqrtdModReHom (p : ℕ) : Zsqrtd (-(p : ℤ)) →+* ZMod p := Zsqrtd.lift ⟨0, by simp⟩

private lemma ker_zsqrtdModReHom (p : ℕ) :
    RingHom.ker (zsqrtdModReHom p) = zsqrtdRamifiedIdeal p := by
  ext z
  rw [RingHom.mem_ker, mem_zsqrtdRamifiedIdeal_iff]
  change ((z.re : ZMod p) + (z.im : ZMod p) * 0 = 0) ↔ (p : ℤ) ∣ z.re
  rw [mul_zero, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For every prime `p : ℕ`, `zsqrtdRamifiedIdeal p` is maximal in `Zsqrtd (-(p : ℤ))`. -/
theorem isMaximal_zsqrtdRamifiedIdeal (p : ℕ) [Fact p.Prime] :
    (zsqrtdRamifiedIdeal p).IsMaximal := by
  rw [← ker_zsqrtdModReHom p]
  refine RingHom.ker_isMaximal_of_surjective (zsqrtdModReHom p) fun c ↦ ⟨(c.val : ℕ), ?_⟩
  change (((c.val : ℕ) : Zsqrtd (-(p : ℤ))).re : ZMod p) +
    (((c.val : ℕ) : Zsqrtd (-(p : ℤ))).im : ZMod p) * 0 = c
  simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.cast_natCast, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

scoped instance isPrime_zsqrtdRamifiedIdeal (p : ℕ) [Fact p.Prime] :
    (zsqrtdRamifiedIdeal p).IsPrime :=
  (isMaximal_zsqrtdRamifiedIdeal p).isPrime

scoped instance isPrime_zsqrtdRamifiedIdeal_two : (zsqrtdRamifiedIdeal 2).IsPrime :=
  @isPrime_zsqrtdRamifiedIdeal 2 ⟨Nat.prime_two⟩

scoped instance isPrime_zsqrtdRamifiedIdeal_three : (zsqrtdRamifiedIdeal 3).IsPrime :=
  @isPrime_zsqrtdRamifiedIdeal 3 ⟨by decide⟩

/-- `zsqrtdRamifiedIdeal p` is `star`-invariant for every `p : ℕ`. -/
theorem zsqrtdRamifiedIdeal_comap_star (p : ℕ) :
    zsqrtdRamifiedIdeal p = (zsqrtdRamifiedIdeal p).comap (starRingEnd (Zsqrtd (-(p : ℤ)))) := by
  ext z
  simp only [Ideal.mem_comap, starRingEnd_apply, mem_zsqrtdRamifiedIdeal_iff, Zsqrtd.re_star]

private theorem isDomain_zsqrtdNegPrime (p : ℕ) [hp : Fact p.Prime] :
    IsDomain (Zsqrtd (-(p : ℤ))) := by
  have hd : (-(p : ℤ)) < 0 := by linarith [Nat.cast_pos (α := ℤ).mpr hp.1.pos]
  have hno : NoZeroDivisors (Zsqrtd (-(p : ℤ))) := ⟨fun {a b} h ↦ by
    have hn : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, (Zsqrtd.norm_eq_zero_iff hd _).mpr h]
    exact (mul_eq_zero.mp hn).imp (Zsqrtd.norm_eq_zero_iff hd a).mp
      (Zsqrtd.norm_eq_zero_iff hd b).mp⟩
  exact NoZeroDivisors.to_isDomain _

private lemma primeCompl_le_nonZeroDivisors_zsqrtd (p : ℕ) [Fact p.Prime] :
    (zsqrtdRamifiedIdeal p).primeCompl ≤ nonZeroDivisors (Zsqrtd (-(p : ℤ))) := by
  let _ := isDomain_zsqrtdNegPrime p
  exact (zsqrtdRamifiedIdeal p).primeCompl_le_nonZeroDivisors

scoped instance instIsDomainZsqrtdStarAtPrime (p : ℕ) [Fact p.Prime] :
    IsDomain (StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)) := by
  let inst := isDomain_zsqrtdNegPrime p
  exact IsLocalization.isDomain_localization (primeCompl_le_nonZeroDivisors_zsqrtd p)

scoped instance instIsDomainZsqrtdNegTwo :
    IsDomain (StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) :=
  @instIsDomainZsqrtdStarAtPrime 2 ⟨Nat.prime_two⟩

scoped instance instIsDomainZsqrtdNegThree :
    IsDomain (StarAtPrime (zsqrtdRamifiedIdeal 3) (zsqrtdRamifiedIdeal_comap_star 3)) :=
  @instIsDomainZsqrtdStarAtPrime 3 ⟨by decide⟩

private lemma exists_sqrtd_pow_mul_notMem (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    ∀ z : Zsqrtd (-(p : ℤ)), z ≠ 0 → z.norm.natAbs ≤ k →
      ∃ (n : ℕ) (w : Zsqrtd (-(p : ℤ))), w ∉ zsqrtdRamifiedIdeal p ∧
        z = Zsqrtd.sqrtd ^ n * w := by
  have hd : (-(p : ℤ)) < 0 := by linarith [Nat.cast_pos (α := ℤ).mpr hp.1.pos]
  induction k with
  | zero =>
    intro z hz0 hk
    by_cases hz : z ∈ zsqrtdRamifiedIdeal p
    · exact False.elim (((Zsqrtd.norm_eq_zero_iff hd z).not.mpr hz0)
        (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)))
    · exact ⟨0, z, hz, (one_mul z).symm⟩
  | succ k' ih =>
    intro z hz0 hk
    by_cases hz : z ∈ zsqrtdRamifiedIdeal p
    · obtain ⟨q, hq⟩ := (mem_zsqrtdRamifiedIdeal_iff p z).mp hz
      let z₁ : Zsqrtd (-(p : ℤ)) := ⟨z.im, -q⟩
      have hz_eq : z = Zsqrtd.sqrtd * z₁ := by
        ext
        · simp only [z₁, Zsqrtd.re_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, hq]
          ring
        · simp only [z₁, Zsqrtd.im_mul, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
          ring
      have hz₁0 : z₁ ≠ 0 := fun h0 ↦ hz0 (by rw [hz_eq, h0, mul_zero])
      have hz₁_pos : 0 < z₁.norm.natAbs :=
        Int.natAbs_pos.mpr ((Zsqrtd.norm_eq_zero_iff hd z₁).not.mpr hz₁0)
      have hnorm_mul : z.norm.natAbs = p * z₁.norm.natAbs := by
        have hsq : (Zsqrtd.sqrtd : Zsqrtd (-(p : ℤ))).norm = (p : ℤ) := by simp [Zsqrtd.norm]
        rw [hz_eq, Zsqrtd.norm_mul, hsq, Int.natAbs_mul, Int.natAbs_natCast]
      have hp2 : 2 ≤ p := hp.1.two_le
      obtain ⟨m, w, hw, hzw⟩ := ih z₁ hz₁0 (by nlinarith)
      exact ⟨m + 1, w, hw, by rw [hz_eq, hzw, pow_succ', mul_assoc]⟩
    · exact ⟨0, z, hz, (one_mul z).symm⟩

private lemma sqrtd_ne_zero (p : ℕ) : (Zsqrtd.sqrtd : Zsqrtd (-(p : ℤ))) ≠ 0 := by
  intro h
  have him := congrArg Zsqrtd.im h
  simp at him

/-- For every prime `p : ℕ`, `ℤ[√-p]_{(√-p)}` is a discrete valuation ring. -/
scoped instance isDiscreteValuationRing_zsqrtdNegPrime (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing
      (StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)) := by
  let Rₚ := StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)
  let ϖ : Rₚ := algebraMap (Zsqrtd (-(p : ℤ))) Rₚ Zsqrtd.sqrtd
  have hϖ := irreducible_algebraMap_starAtPrime (zsqrtdRamifiedIdeal p)
    (zsqrtdRamifiedIdeal_comap_star p) (zsqrtdRamifiedIdeal_def p)
    (primeCompl_le_nonZeroDivisors_zsqrtd p) (sqrtd_ne_zero p)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, hϖ, fun {x} hx0 ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (zsqrtdRamifiedIdeal p).primeCompl x
  have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by rw [h0, IsLocalization.mk'_zero])
  obtain ⟨n, w, hw, haw⟩ := exists_sqrtd_pow_mul_notMem p a.norm.natAbs a ha0 le_rfl
  have huw : IsUnit (algebraMap (Zsqrtd (-(p : ℤ))) Rₚ w) :=
    IsLocalization.map_units Rₚ (⟨w, hw⟩ : (zsqrtdRamifiedIdeal p).primeCompl)
  have hus : IsUnit (algebraMap (Zsqrtd (-(p : ℤ))) Rₚ s.1) := IsLocalization.map_units Rₚ s
  let uw : Rₚˣ := huw.unit
  let us : Rₚˣ := hus.unit
  refine ⟨n, uw * us⁻¹, ?_⟩
  change ϖ ^ n * ((uw : Rₚ) * ↑us⁻¹) = IsLocalization.mk' Rₚ a s
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  have hus_val : algebraMap (Zsqrtd (-(p : ℤ))) Rₚ s.1 = (us : Rₚ) := (IsUnit.unit_spec hus).symm
  have huw_val : (uw : Rₚ) = algebraMap (Zsqrtd (-(p : ℤ))) Rₚ w := IsUnit.unit_spec huw
  rw [hus_val, mul_assoc, mul_assoc, us.inv_mul, mul_one, huw_val, haw, map_mul, map_pow]

scoped instance isDiscreteValuationRing_zsqrtdNegTwo :
    IsDiscreteValuationRing
      (StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) :=
  @isDiscreteValuationRing_zsqrtdNegPrime 2 ⟨Nat.prime_two⟩

scoped instance isDiscreteValuationRing_zsqrtdNegThree :
    IsDiscreteValuationRing
      (StarAtPrime (zsqrtdRamifiedIdeal 3) (zsqrtdRamifiedIdeal_comap_star 3)) :=
  @isDiscreteValuationRing_zsqrtdNegPrime 3 ⟨by decide⟩

private lemma sub_star_mem_two_mul_sqrtd_zsqrtdNegPrime (p : ℕ) [Fact p.Prime]
    (x : StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)) :
    x - star x ∈
      Ideal.span {(2 : StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)) *
        algebraMap (Zsqrtd (-(p : ℤ))) _ Zsqrtd.sqrtd} := by
  let Rₚ := StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)
  rw [← map_ofNat (algebraMap (Zsqrtd (-(p : ℤ))) Rₚ) 2, ← map_mul]
  refine sub_star_mem_span_algebraMap_of_dvd (zsqrtdRamifiedIdeal p)
    (zsqrtdRamifiedIdeal_comap_star p) (fun a b ↦ ⟨⟨a.im * b.re - a.re * b.im, 0⟩, ?_⟩) x
  ext
  · simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
    ring
  · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd]
    ring

/-- For every odd prime `p ≠ 2`, `ℤ[√-p]_{(√-p)}` satisfies `IsTamelyRamifiedDvr`. -/
theorem isTamelyRamifiedDvr_zsqrtdNegPrime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    IsTamelyRamifiedDvr
      (StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)) := by
  let Rₚ := StarAtPrime (zsqrtdRamifiedIdeal p) (zsqrtdRamifiedIdeal_comap_star p)
  have h2_notMem : (2 : Zsqrtd (-(p : ℤ))) ∉ zsqrtdRamifiedIdeal p := by
    rw [mem_zsqrtdRamifiedIdeal_iff, Zsqrtd.re_ofNat]
    intro hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hdvd) with rfl | rfl
    · exact Nat.not_prime_one hp.1
    · exact hp2 rfl
  have h2u : IsUnit (2 : Rₚ) := by
    rw [← map_ofNat (algebraMap (Zsqrtd (-(p : ℤ))) Rₚ) 2]
    exact IsLocalization.map_units Rₚ (⟨2, h2_notMem⟩ : (zsqrtdRamifiedIdeal p).primeCompl)
  let ϖ : Rₚ := algebraMap (Zsqrtd (-(p : ℤ))) Rₚ Zsqrtd.sqrtd
  have hϖ := irreducible_algebraMap_starAtPrime (zsqrtdRamifiedIdeal p)
    (zsqrtdRamifiedIdeal_comap_star p) (zsqrtdRamifiedIdeal_def p)
    (primeCompl_le_nonZeroDivisors_zsqrtd p) (sqrtd_ne_zero p)
  have hstarϖ : star ϖ = -ϖ := by
    rw [star_algebraMap_starAtPrime, ← map_neg]
    refine congrArg (algebraMap (Zsqrtd (-(p : ℤ))) Rₚ) ?_
    ext
    · simp
    · simp
  refine ⟨h2u, ϖ, hϖ, hstarϖ, fun x ↦ ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (sub_star_mem_two_mul_sqrtd_zsqrtdNegPrime p x)
  rw [hϖ.maximalIdeal_eq]
  refine Ideal.mem_span_singleton.mpr ⟨(2 : Rₚ) * q, ?_⟩
  rw [hq]
  ring

/-- Concrete unconditional mixed-characteristic (`p = 3`) witness `ℤ[√-3]_{(√-3)}` for
`IsTamelyRamifiedDvr`. -/
theorem isTamelyRamifiedDvr_zsqrtdNegThree :
    IsTamelyRamifiedDvr
      (StarAtPrime (zsqrtdRamifiedIdeal 3) (zsqrtdRamifiedIdeal_comap_star 3)) :=
  @isTamelyRamifiedDvr_zsqrtdNegPrime 3 ⟨by decide⟩ (by decide)

private lemma sub_star_mem_maximalIdeal_cube_zsqrtdNegTwo
    (x : StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) :
    x - star x ∈
      IsLocalRing.maximalIdeal
        (StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) ^ 3 := by
  let hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A₂ := Zsqrtd (-((2 : ℕ) : ℤ))
  let R₂ := StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)
  let ϖ : R₂ := algebraMap A₂ R₂ Zsqrtd.sqrtd
  have hmax : IsLocalRing.maximalIdeal R₂ = Ideal.span {ϖ} :=
    maximalIdeal_starAtPrime_eq_span (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)
      (zsqrtdRamifiedIdeal_def 2)
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hmem : x - star x ∈ Ideal.span {(2 : R₂) * ϖ} :=
    @sub_star_mem_two_mul_sqrtd_zsqrtdNegPrime 2 hp2 x
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have h2_eq : (2 : R₂) = -(ϖ ^ 2) := by
    rw [← map_ofNat (algebraMap A₂ R₂) 2, ← map_pow, ← map_neg]
    exact congrArg (algebraMap A₂ R₂) (by decide)
  refine ⟨-q, ?_⟩
  rw [hq, h2_eq]
  ring

/-- Concrete ramified-prime dyadic witness `ℤ[√-2]_{(√-2)}` for `IsDyadicRamifiedDvr`. -/
theorem isDyadicRamifiedDvr_zsqrtdNegTwo :
    IsDyadicRamifiedDvr
      (StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) :=
  isDyadicRamifiedDvr_starAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)
    (zsqrtdRamifiedIdeal_def 2) (@primeCompl_le_nonZeroDivisors_zsqrtd 2 ⟨Nat.prime_two⟩)
    (sqrtd_ne_zero 2) ((mem_zsqrtdRamifiedIdeal_iff 2 _).mpr (dvd_refl 2)) (by decide)
    (by decide) fun x ↦
      Ideal.pow_le_self (by decide : 3 ≠ 0) (sub_star_mem_maximalIdeal_cube_zsqrtdNegTwo x)

/-- `ℤ[√-2]_{(√-2)}` fails `HasUnitStarTrace`. -/
theorem not_hasUnitStarTrace_zsqrtdNegTwo :
    ¬ HasUnitStarTrace
      (StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)) :=
  isDyadicRamifiedDvr_zsqrtdNegTwo.not_hasUnitStarTrace

/-- In the ramified-prime dyadic DVR `ℤ[√-2]_{(√-2)}`, `scaledTraceIdeal R (maximalIdeal R) =
maximalIdeal R ^ 4` whereas `scaledTraceIdeal R ⊤ = maximalIdeal R ^ 2`. -/
theorem scaledTraceIdeal_maximalIdeal_zsqrtdNegTwo :
    let R₂ := StarAtPrime (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)
    scaledTraceIdeal R₂ (IsLocalRing.maximalIdeal R₂) = IsLocalRing.maximalIdeal R₂ ^ 4 ∧
      scaledTraceIdeal R₂ ⊤ = IsLocalRing.maximalIdeal R₂ ^ 2 ∧
      scaledTraceIdeal R₂ (IsLocalRing.maximalIdeal R₂) < scaledTraceIdeal R₂ ⊤ := by
  intro R₂
  let A₂ := Zsqrtd (-((2 : ℕ) : ℤ))
  let ϖ : R₂ := algebraMap A₂ R₂ Zsqrtd.sqrtd
  have hmax : IsLocalRing.maximalIdeal R₂ = Ideal.span {ϖ} :=
    maximalIdeal_starAtPrime_eq_span (zsqrtdRamifiedIdeal 2) (zsqrtdRamifiedIdeal_comap_star 2)
      (zsqrtdRamifiedIdeal_def 2)
  have h2_eq : (2 : R₂) = -(ϖ ^ 2) := by
    rw [← map_ofNat (algebraMap A₂ R₂) 2, ← map_pow, ← map_neg]
    exact congrArg (algebraMap A₂ R₂) (by decide)
  have h2_sq : (2 : R₂) ∈ IsLocalRing.maximalIdeal R₂ ^ 2 := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton, h2_eq]
    exact ⟨-1, by ring⟩
  have htop_eq : scaledTraceIdeal R₂ ⊤ = IsLocalRing.maximalIdeal R₂ ^ 2 := by
    refine le_antisymm ?_ ?_
    · rw [scaledTraceIdeal_def, Ideal.span_le]
      rintro _ ⟨x, -, rfl⟩
      have heq : StarAlgebra.starTrace x = (2 : R₂) * x - (x - star x) := by
        rw [StarAlgebra.starTrace_apply]
        ring
      exact heq ▸ Ideal.sub_mem _ (Ideal.mul_mem_right x _ h2_sq)
        (Ideal.pow_le_pow_right (by omega) (sub_star_mem_maximalIdeal_cube_zsqrtdNegTwo x))
    · rw [hmax, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      have htr1 : StarAlgebra.starTrace (1 : R₂) = -(ϖ ^ 2) := by
        rw [StarAlgebra.starTrace_apply, star_one, one_add_one_eq_two, h2_eq]
      exact (scaledTraceIdeal R₂ ⊤).neg_mem_iff.mp (htr1 ▸ starTrace_mem_scaledTraceIdeal trivial)
  have hmax_eq : scaledTraceIdeal R₂ (IsLocalRing.maximalIdeal R₂) =
      IsLocalRing.maximalIdeal R₂ ^ 4 := by
    have hskew : ϖ ∈ skewAdjoint R₂ := by
      rw [skewAdjoint.mem_iff, star_algebraMap_starAtPrime, ← map_neg]
      exact congrArg (algebraMap A₂ R₂) (by decide)
    refine le_antisymm ?_ ?_
    · rw [hmax, scaledTraceIdeal_span_singleton_of_mem_skewAdjoint hskew, Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have hsub3 : Ideal.span (Set.range fun r : R₂ ↦ r - star r) ≤
          IsLocalRing.maximalIdeal R₂ ^ 3 :=
        Ideal.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ sub_star_mem_maximalIdeal_cube_zsqrtdNegTwo r
      have hb3 := hsub3 hb
      rw [hmax, Ideal.span_singleton_pow] at hb3
      obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton'.mp hb3
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
      exact ⟨r₁ * r₂, by ring⟩
    · rw [hmax, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      have htr_mem := starTrace_mem_scaledTraceIdeal (I := Ideal.span {ϖ})
        (Ideal.mem_span_singleton'.mpr ⟨ϖ, by ring⟩ : ϖ ^ 2 ∈ Ideal.span {ϖ})
      have htr_eq : StarAlgebra.starTrace (ϖ ^ 2) = -(ϖ ^ 4) := by
        have hsq_neg2 : ϖ ^ 2 = -(2 : R₂) := by linear_combination h2_eq
        have h4 : (4 : R₂) = ϖ ^ 4 := by
          calc
            (4 : R₂) = (-(2 : R₂)) ^ 2 := by ring
            _ = (ϖ ^ 2) ^ 2 := by rw [hsq_neg2]
            _ = ϖ ^ 4 := by ring
        rw [hsq_neg2, StarAlgebra.starTrace_apply, star_neg, star_ofNat]
        linear_combination -h4
      exact (scaledTraceIdeal R₂ (Ideal.span {ϖ})).neg_mem_iff.mp (htr_eq ▸ htr_mem)
  refine ⟨hmax_eq, htop_eq, ?_⟩
  rw [hmax_eq, htop_eq]
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega)) fun heq ↦ ?_
  have hinj := dvr_maximalIdeal_pow_injective R₂ heq
  omega

end ZsqrtdRamifiedFamily

end PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
