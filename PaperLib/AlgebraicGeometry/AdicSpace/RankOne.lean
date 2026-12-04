module

public import PaperLib.AlgebraicGeometry.AdicSpace.Specialization
public import PaperLib.AlgebraicGeometry.Berkovich.Spectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Embedding
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RankLeOne
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Maximal-Point Hausdorff Quotients, Rank-One Loci, and Calibrated Berkovich Embeddings

This module develops the topological and seminorm-theoretic structure of the rank-at-most-one
locus and the maximal-point Hausdorff quotient of an adic spectrum `spa Aplus` (`Spa(A, A⁺)`),
culminating in its closed Gel'fand embedding into `BerkovichSeminorm A` and its universal
Hausdorff reflection property:

1. **Rank-at-most-one locus, maximal-point retraction, and co-generization quotient
   (`spaRankLeOne`, `spaMaximalGen`, `spaSepSetoid`, `SpaSep`, `toSpaSep`,
   `spaRankLeOneToSpaSep`, `spaSepToRankLeOne`)**: `spaRankLeOne Aplus` consists of points of
   `spa Aplus` with archimedean value group (`ValuativeRel.IsRankLeOne`), forming a Hausdorff
   subspace whenever `A` admits a pseudouniformizer (in particular over any Tate ring). Over a
   Tate ring `A` with `Aplus ≤ Huber.powerBoundedSubring A`, `spaMaximalGen hAplus` maps each
   `x : spa Aplus` to its unique rank-at-most-one generization in `spa Aplus`, inducing the
   co-generization equivalence relation `spaSepSetoid hAplus` (`x ≈ y ↔ gen x = gen y`) and the
   compact topological quotient `SpaSep hAplus`.
2. **Calibrated Berkovich seminorms, Gel'fand closed embedding, and universal Hausdorff reflection
   (`spaNormalizedSeminorm`, `spaSepToBerkovichSeminorm`, `spaSepLift`,
   `spaSepContinuousMapEquiv`, `spaMaximalGen_eq_tfae`)**: for any pseudouniformizer `ϖ` and
   `r ∈ (0, 1)`, Hölder exponentiation constructs the unique `BerkovichSeminorm A` representing
   `spaMaximalGen hAplus x` with `|ϖ| = r` (matching the rational-power infimum formula), proving
   continuity of `spaNormalizedSeminorm` into the Gel'fand space `BerkovichSeminorm A` and
   descending to a closed topological embedding `spaSepToBerkovichSeminorm`. Consequently
   `SpaSep hAplus` is compact and Hausdorff (`T2Space`) and realizes the universal Hausdorff
   reflection of `spa Aplus`.

Strictness of the subspace topology on the closed unit disc and the canonical homeomorphism
`Spa(A, A°)ₛₑₚ ≃ₜ BerkovichSpectrum A` are established in
`PaperLib.AlgebraicGeometry.AdicSpace.Berkovich`.

## Main declarations

- `TauCeti.ValuationSpectrum.spaRankLeOne`: the rank-at-most-one locus of `spa Aplus`.
- `TauCeti.ValuationSpectrum.spaMaximalGen`: the maximal-point map `spa Aplus → spaRankLeOne Aplus`
  over a Tate ring `A` with `Aplus ≤ Huber.powerBoundedSubring A`.
- `TauCeti.ValuationSpectrum.spaSepSetoid`, `TauCeti.ValuationSpectrum.SpaSep`,
  `TauCeti.ValuationSpectrum.toSpaSep`, `TauCeti.ValuationSpectrum.spaRankLeOneToSpaSep`,
  `TauCeti.ValuationSpectrum.spaSepToRankLeOne`: the co-generization `Setoid`, maximal-point
  Hausdorff quotient space, quotient projection, and canonical continuous bijection from
  `spaRankLeOne Aplus`.
- `TauCeti.ValuationSpectrum.spaNormalizedSeminorm`,
  `TauCeti.ValuationSpectrum.spaNormalizedSeminorm_apply_units_zpow`,
  `TauCeti.ValuationSpectrum.spaSepToBerkovichSeminorm`: the `(ϖ, r)`-normalized Berkovich
  seminorm on `spa Aplus`, its integer-power rule on units, and its closed topological embedding
  from `SpaSep hAplus` into `BerkovichSeminorm A`.
- `TauCeti.ValuationSpectrum.spaSepLift`, `TauCeti.ValuationSpectrum.spaSepContinuousMapEquiv`,
  `TauCeti.ValuationSpectrum.spaMaximalGen_eq_tfae`: universal Hausdorff reflection and 3-way
  point-separation TFAE on `spa Aplus`.
-/

public section

universe u

namespace TauCeti.ValuationSpectrum

open TauCeti TauCeti.Huber Filter
open scoped NNReal Topology

/-! ### Rank-At-Most-One Locus of `Spa(A, A⁺)` -/

section RankLeOneLocus

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The rank-at-most-one locus `Spa(A, A⁺)^{rk ≤ 1}` of `spa Aplus`, consisting of all points
`x : spa Aplus` whose valuative relation has archimedean value group (`ValuativeRel.IsRankLeOne`).
As a `Set ↥(spa Aplus)`, its coercion carries the subspace topology from `spa Aplus`. -/
def spaRankLeOne (Aplus : Subring A) : Set ↥(spa Aplus) :=
  {x : spa Aplus | @ValuativeRel.IsRankLeOne A _ x.1.toValuativeRel}

/-- Explicit set-builder formula for `spaRankLeOne Aplus`. -/
theorem spaRankLeOne_def (Aplus : Subring A) :
    spaRankLeOne Aplus = {x : spa Aplus | @ValuativeRel.IsRankLeOne A _ x.1.toValuativeRel} :=
  (rfl)

/-- Membership in `spaRankLeOne Aplus` holds iff the point's valuative relation has rank at most
one. -/
@[simp, grind =]
theorem mem_spaRankLeOne_iff {Aplus : Subring A} {x : spa Aplus} :
    x ∈ spaRankLeOne Aplus ↔ @ValuativeRel.IsRankLeOne A _ x.1.toValuativeRel :=
  Iff.rfl

/-- Whenever `A` admits a pseudouniformizer `ϖ`, the rank-at-most-one locus `spaRankLeOne Aplus`
is a Hausdorff (`T2Space`) topological subspace of `spa Aplus`. -/
theorem t2Space_spaRankLeOne {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) (Aplus : Subring A) :
    T2Space ↥(spaRankLeOne Aplus) :=
  t2Space_spa_isRankLeOne hϖ Aplus

/-- Over a Tate ring `A`, `spaRankLeOne Aplus` is Hausdorff (`T2Space`) for every subring
`Aplus : Subring A`. -/
instance instT2SpaceSpaRankLeOne [IsTopologicalRing A] [IsTateRing A] (Aplus : Subring A) :
    T2Space ↥(spaRankLeOne Aplus) :=
  let ⟨_, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  t2Space_spaRankLeOne hϖ Aplus

end RankLeOneLocus

/-! ### Maximal-Point Map and Co-Generization Quotient over Tate Rings -/

section MaximalQuotientDefs

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {Aplus : Subring A}

private theorem mem_spaAnalytic_of_spa (x : spa Aplus) : x.1 ∈ spaAnalytic Aplus :=
  (mem_spaAnalytic_iff Aplus x.1).mpr ⟨x.2, isAnalyticPoint_of_isTateRing x.1⟩

/-- Over a Tate ring `A` with `Aplus ≤ powerBoundedSubring A`, the maximal-point map
`spaMaximalGen hAplus : spa Aplus → spaRankLeOne Aplus` sends each point `x : spa Aplus` to its
unique rank-at-most-one generization in `spa Aplus`. -/
noncomputable def spaMaximalGen (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    spaRankLeOne Aplus :=
  ⟨⟨rankLeOneGenerization hAplus (mem_spaAnalytic_of_spa x),
      rankLeOneGenerization_mem_spa hAplus (mem_spaAnalytic_of_spa x)⟩,
    isRankLeOne_rankLeOneGenerization hAplus (mem_spaAnalytic_of_spa x)⟩

/-- Underlying `Spv A` point of `spaMaximalGen hAplus x` in terms of `rankLeOneGenerization`. -/
theorem spaMaximalGen_def (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    ((spaMaximalGen hAplus x : spa Aplus) : Spv A) =
      rankLeOneGenerization hAplus
        ((mem_spaAnalytic_iff Aplus x.1).mpr ⟨x.2, isAnalyticPoint_of_isTateRing x.1⟩) :=
  (rfl)

/-- For every `x : spa Aplus`, `(spaMaximalGen hAplus x : spa Aplus)` specializes to `x`. -/
theorem coe_spaMaximalGen_specializes (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    (spaMaximalGen hAplus x : spa Aplus) ⤳ x :=
  Topology.IsInducing.subtypeVal.specializes_iff.mp <| by
    rw [spaMaximalGen_def]
    exact rankLeOneGenerization_specializes hAplus (mem_spaAnalytic_of_spa x)

/-- `spaMaximalGen hAplus x` has the same prime support ideal as `x`. -/
@[simp, grind =]
theorem supp_spaMaximalGen (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    ((spaMaximalGen hAplus x : spa Aplus) : Spv A).supp = x.1.supp := by
  rw [spaMaximalGen_def]
  exact supp_rankLeOneGenerization hAplus (mem_spaAnalytic_of_spa x)

/-- `spaMaximalGen hAplus x` is a nontrivial valuation (`ValuativeRel.IsNontrivial`), hence of
rank exactly one. -/
theorem isNontrivial_spaMaximalGen (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    @ValuativeRel.IsNontrivial A _
      ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel := by
  rw [spaMaximalGen_def]
  exact isNontrivial_rankLeOneGenerization hAplus (mem_spaAnalytic_of_spa x)

/-- Every rank-at-most-one point `y : spaRankLeOne Aplus` is fixed by `spaMaximalGen hAplus`. -/
@[simp, grind =]
theorem spaMaximalGen_coe (hAplus : Aplus ≤ powerBoundedSubring A) (y : spaRankLeOne Aplus) :
    spaMaximalGen hAplus (y : spa Aplus) = y := by
  apply Subtype.ext
  apply Subtype.ext
  rw [spaMaximalGen_def]
  exact rankLeOneGenerization_eq_self_of_isRankLeOne hAplus (mem_spaAnalytic_of_spa y.1) y.2

/-- `spaMaximalGen hAplus` is idempotent on `spa Aplus`. -/
@[grind =]
theorem spaMaximalGen_idem (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    spaMaximalGen hAplus (spaMaximalGen hAplus x : spa Aplus) = spaMaximalGen hAplus x :=
  spaMaximalGen_coe hAplus (spaMaximalGen hAplus x)

/-- `spaMaximalGen hAplus` is constant along specializations `x ⤳ y` in `spa Aplus`. -/
theorem spaMaximalGen_eq_of_specializes (hAplus : Aplus ≤ powerBoundedSubring A)
    {x y : spa Aplus} (hxy : x ⤳ y) :
    spaMaximalGen hAplus x = spaMaximalGen hAplus y := by
  apply Subtype.ext
  apply Subtype.ext
  rw [spaMaximalGen_def, spaMaximalGen_def]
  exact rankLeOneGenerization_eq_of_specializes hAplus
    (mem_spaAnalytic_of_spa x) (mem_spaAnalytic_of_spa y)
    (Topology.IsInducing.subtypeVal.specializes_iff.mpr hxy)

/-- For every `z : spa Aplus` specializing to `x`, `(spaMaximalGen hAplus x : spa Aplus)`
specializes to `z`. -/
theorem coe_spaMaximalGen_specializes_of_specializes (hAplus : Aplus ≤ powerBoundedSubring A)
    {z x : spa Aplus} (hzx : z ⤳ x) :
    (spaMaximalGen hAplus x : spa Aplus) ⤳ z := by
  rw [← spaMaximalGen_eq_of_specializes hAplus hzx]
  exact coe_spaMaximalGen_specializes hAplus z

/-- Over a Tate ring `A` with `Aplus ≤ powerBoundedSubring A`, a point `y : spa Aplus` has rank at
most one (`y ∈ spaRankLeOne Aplus`) if and only if `y` is maximal with respect to specialization
in `spa Aplus` (`∀ z : spa Aplus, z ⤳ y → z = y`). -/
theorem mem_spaRankLeOne_iff_forall_specializes_eq (hAplus : Aplus ≤ powerBoundedSubring A)
    (y : spa Aplus) :
    y ∈ spaRankLeOne Aplus ↔ ∀ z : spa Aplus, z ⤳ y → z = y := by
  refine ⟨fun hy z hzy ↦ ?_, fun hmax ↦ ?_⟩
  · have hgen_eq : (spaMaximalGen hAplus z : spa Aplus) = y := by
      rw [spaMaximalGen_eq_of_specializes hAplus hzy]
      exact congrArg Subtype.val (spaMaximalGen_coe hAplus ⟨y, hy⟩)
    have hyz : y ⤳ z := hgen_eq ▸ coe_spaMaximalGen_specializes hAplus z
    exact (hzy.antisymm hyz).eq
  · have heq : (spaMaximalGen hAplus y : spa Aplus) = y :=
      hmax (spaMaximalGen hAplus y : spa Aplus) (coe_spaMaximalGen_specializes hAplus y)
    rw [← heq]
    exact (spaMaximalGen hAplus y).2

/-- The co-generization `Setoid` on `spa Aplus`, identifying `x` and `y` precisely when
`spaMaximalGen hAplus x = spaMaximalGen hAplus y`. -/
noncomputable def spaSepSetoid (hAplus : Aplus ≤ powerBoundedSubring A) : Setoid ↥(spa Aplus) :=
  Setoid.ker (spaMaximalGen hAplus)

/-- Unfolding formula for `spaSepSetoid hAplus`. -/
theorem spaSepSetoid_def (hAplus : Aplus ≤ powerBoundedSubring A) :
    spaSepSetoid hAplus = Setoid.ker (spaMaximalGen hAplus) :=
  (rfl)

@[simp, grind =]
theorem spaSepSetoid_rel_iff (hAplus : Aplus ≤ powerBoundedSubring A) {x y : spa Aplus} :
    (spaSepSetoid hAplus).r x y ↔ spaMaximalGen hAplus x = spaMaximalGen hAplus y :=
  (Iff.rfl)

/-- The maximal-point Hausdorff quotient `Spa(A, A⁺)ₛₑₚ = Spa(A, A⁺) / ~_gen` of an adic spectrum
over a Tate ring `A` with `Aplus ≤ powerBoundedSubring A`. -/
def SpaSep (hAplus : Aplus ≤ powerBoundedSubring A) : Type u :=
  Quotient (spaSepSetoid hAplus)

/-- Quotient topology on `SpaSep hAplus` inherited from `spa Aplus`. -/
instance instTopologicalSpaceSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    TopologicalSpace (SpaSep hAplus) :=
  inferInstanceAs (TopologicalSpace (Quotient (spaSepSetoid hAplus)))

/-- `SpaSep hAplus` is compact, being a topological quotient of the spectral (hence quasi-compact)
space `spa Aplus`. -/
instance instCompactSpaceSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    CompactSpace (SpaSep hAplus) :=
  Quotient.compactSpace

/-- The canonical quotient projection `q : spa Aplus → SpaSep hAplus`. -/
noncomputable def toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A)
    (x : spa Aplus) : SpaSep hAplus :=
  Quotient.mk (spaSepSetoid hAplus) x

/-- The quotient projection `toSpaSep hAplus` is a quotient map. -/
theorem isQuotientMap_toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    Topology.IsQuotientMap (toSpaSep hAplus) :=
  isQuotientMap_quotient_mk'

/-- The quotient projection `toSpaSep hAplus` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    Continuous (toSpaSep hAplus) :=
  continuous_quotient_mk'

/-- The quotient projection `toSpaSep hAplus` is surjective. -/
theorem surjective_toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    Function.Surjective (toSpaSep hAplus) :=
  Quotient.mk_surjective

@[simp, grind =]
theorem toSpaSep_eq_iff (hAplus : Aplus ≤ powerBoundedSubring A) {x y : spa Aplus} :
    toSpaSep hAplus x = toSpaSep hAplus y ↔ spaMaximalGen hAplus x = spaMaximalGen hAplus y := by
  exact Quotient.eq

/-- Prove a proposition on `SpaSep hAplus` by proving it on `toSpaSep hAplus x` for all `x`. -/
@[elab_as_elim]
theorem SpaSep.inductionOn {hAplus : Aplus ≤ powerBoundedSubring A}
    {motive : SpaSep hAplus → Prop} (q : SpaSep hAplus)
    (h : ∀ x : spa Aplus, motive (toSpaSep hAplus x)) : motive q :=
  Quotient.inductionOn q h

/-- Every point `x : spa Aplus` and its maximal generization `(spaMaximalGen hAplus x : spa Aplus)`
have the same image in `SpaSep hAplus`. -/
@[simp, grind =]
theorem toSpaSep_coe_spaMaximalGen (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    toSpaSep hAplus (spaMaximalGen hAplus x : spa Aplus) = toSpaSep hAplus x := by
  rw [toSpaSep_eq_iff, spaMaximalGen_idem]

/-- The canonical continuous comparison `β : spaRankLeOne Aplus → SpaSep hAplus` sending a maximal
point `y` to `toSpaSep hAplus y.1`. -/
noncomputable def spaRankLeOneToSpaSep (hAplus : Aplus ≤ powerBoundedSubring A)
    (y : spaRankLeOne Aplus) : SpaSep hAplus :=
  toSpaSep hAplus (y : spa Aplus)

/-- Unfolding formula for `spaRankLeOneToSpaSep hAplus`. -/
theorem spaRankLeOneToSpaSep_def (hAplus : Aplus ≤ powerBoundedSubring A) :
    spaRankLeOneToSpaSep hAplus = fun y : spaRankLeOne Aplus ↦ toSpaSep hAplus (y : spa Aplus) :=
  (rfl)

@[simp, grind =]
theorem spaRankLeOneToSpaSep_apply (hAplus : Aplus ≤ powerBoundedSubring A)
    (y : spaRankLeOne Aplus) :
    spaRankLeOneToSpaSep hAplus y = toSpaSep hAplus (y : spa Aplus) :=
  (rfl)

/-- `spaRankLeOneToSpaSep hAplus` is continuous from the subspace topology on `spaRankLeOne Aplus`
to the quotient topology on `SpaSep hAplus`. -/
@[continuity, fun_prop]
theorem continuous_spaRankLeOneToSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    Continuous (spaRankLeOneToSpaSep hAplus) :=
  (continuous_toSpaSep hAplus).comp continuous_subtype_val

/-- The set-theoretic inverse `SpaSep hAplus → spaRankLeOne Aplus` induced by `spaMaximalGen`. -/
noncomputable def spaSepToRankLeOne (hAplus : Aplus ≤ powerBoundedSubring A) :
    SpaSep hAplus → spaRankLeOne Aplus :=
  Quotient.lift (spaMaximalGen hAplus) fun _ _ h ↦ h

@[simp, grind =]
theorem spaSepToRankLeOne_toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) (x : spa Aplus) :
    spaSepToRankLeOne hAplus (toSpaSep hAplus x) = spaMaximalGen hAplus x :=
  (rfl)

@[simp, grind =]
theorem toSpaSep_coe_spaSepToRankLeOne (hAplus : Aplus ≤ powerBoundedSubring A)
    (q : SpaSep hAplus) :
    toSpaSep hAplus (spaSepToRankLeOne hAplus q : spa Aplus) = q :=
  Quotient.inductionOn q fun x ↦ toSpaSep_coe_spaMaximalGen hAplus x

/-- `spaSepToRankLeOne hAplus` is a left inverse of `spaRankLeOneToSpaSep hAplus`. -/
@[grind =]
theorem spaSepToRankLeOne_spaRankLeOneToSpaSep (hAplus : Aplus ≤ powerBoundedSubring A)
    (y : spaRankLeOne Aplus) :
    spaSepToRankLeOne hAplus (spaRankLeOneToSpaSep hAplus y) = y :=
  spaMaximalGen_coe hAplus y

/-- `spaSepToRankLeOne hAplus` is a right inverse of `spaRankLeOneToSpaSep hAplus`. -/
@[grind =]
theorem spaRankLeOneToSpaSep_spaSepToRankLeOne (hAplus : Aplus ≤ powerBoundedSubring A)
    (q : SpaSep hAplus) :
    spaRankLeOneToSpaSep hAplus (spaSepToRankLeOne hAplus q) = q :=
  toSpaSep_coe_spaSepToRankLeOne hAplus q

/-- The comparison map `spaRankLeOneToSpaSep hAplus : spaRankLeOne Aplus → SpaSep hAplus` is a
bijection (with inverse `spaSepToRankLeOne hAplus`). -/
theorem bijective_spaRankLeOneToSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    Function.Bijective (spaRankLeOneToSpaSep hAplus) :=
  ⟨Function.LeftInverse.injective (spaSepToRankLeOne_spaRankLeOneToSpaSep hAplus),
    Function.RightInverse.surjective (spaRankLeOneToSpaSep_spaSepToRankLeOne hAplus)⟩

end MaximalQuotientDefs

/-! ### Calibrated Berkovich Seminorms and Closed Gel'fand Embedding -/

section NormalizedBerkovichSeminorm

private theorem exists_int_nat_rpow_btwn {r α β : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hα : 0 < α) (hαβ : α < β) :
    ∃ (k : ℤ) (m : ℕ), 0 < m ∧ α < r ^ ((k : ℝ) / (m : ℝ)) ∧ r ^ ((k : ℝ) / (m : ℝ)) < β := by
  let c : ℝ := (α + β) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hαc : α < c := by dsimp [c]; linarith
  have hcβ : c < β := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc_pos hr₁
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hc_pos) hr₁
  let g : ℝ → ℝ := fun t ↦ r ^ t
  have hg : Continuous g := Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hr₀.ne'
  have hMN : -(M : ℝ) ≤ (N : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) N]
  have hgN : g (N : ℝ) ≤ c := by
    change r ^ (N : ℝ) ≤ c
    rw [Real.rpow_natCast]
    exact hN.le
  have hgM : c ≤ g (-(M : ℝ)) := by
    change c ≤ r ^ (-(M : ℝ))
    rw [Real.rpow_neg hr₀.le, Real.rpow_natCast]
    exact ((lt_inv_comm₀ (pow_pos hr₀ M) hc_pos).mp hM).le
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc' hMN hg.continuousOn ⟨hgN, hgM⟩
  have hopen : IsOpen (g ⁻¹' Set.Ioo α β) := isOpen_Ioo.preimage hg
  have ht₀_mem : t₀ ∈ g ⁻¹' Set.Ioo α β := by
    rw [Set.mem_preimage, ht₀]
    exact ⟨hαc, hcβ⟩
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀_mem
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (by linarith : t₀ < t₀ + ε)
  have hq_ball : (q : ℝ) ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hq_in : g (q : ℝ) ∈ Set.Ioo α β := hball hq_ball
  refine ⟨q.num, q.den, q.pos, ?_⟩
  rw [Rat.cast_def] at hq_in
  exact hq_in

private theorem berkovichSeminorm_zpow {R : Type*} [CommRing R]
    (v : BerkovichSeminorm R) (u : Rˣ) (k : ℤ) :
    v ((u ^ k : Rˣ) : R) = v (u : R) ^ k := by
  cases k with
  | ofNat n =>
    simp [Units.val_pow_eq_pow_val]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have h1 : v ((u ^ (n + 1) : Rˣ) : R) * v (((u ^ (n + 1))⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [Units.val_pow_eq_pow_val, map_pow] at h1
    exact eq_inv_of_mul_eq_one_right h1

private theorem berkovichSeminorm_le_rpow_iff_of_apply_eq {R : Type*} [CommRing R]
    (v : BerkovichSeminorm R) {ϖ : R} (hϖ_unit : IsUnit ϖ)
    {r : ℝ} (hr₀ : 0 < r) (hvϖ : v ϖ = r) (a : R) (k : ℤ) {m : ℕ} (hm : 0 < m) :
    v a ≤ r ^ ((k : ℝ) / (m : ℝ)) ↔
      v.toValuationSpectrum.toValuativeRel.vle (a ^ m) ((hϖ_unit.unit ^ k : Rˣ) : R) := by
  have hϖ_val : v (hϖ_unit.unit : R) = r := by simpa only [IsUnit.unit_spec] using hvϖ
  rw [BerkovichSeminorm.vle_toValuationSpectrum_iff, map_pow,
    berkovichSeminorm_zpow v hϖ_unit.unit k, hϖ_val]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← Real.rpow_le_rpow_iff (v.apply_nonneg a) (Real.rpow_nonneg hr₀.le _) hm_pos,
    Real.rpow_natCast, ← Real.rpow_mul hr₀.le, div_mul_cancel₀ _ hm_pos.ne', Real.rpow_intCast]

private theorem berkovichSeminorm_eq_sInf_of_apply_eq {R : Type*} [CommRing R]
    (v : BerkovichSeminorm R) {ϖ : R} (hϖ_unit : IsUnit ϖ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hvϖ : v ϖ = r) (a : R) :
    v a = sInf {t : ℝ | ∃ (k : ℤ) (m : ℕ), 0 < m ∧
      v.toValuationSpectrum.toValuativeRel.vle (a ^ m) ((hϖ_unit.unit ^ k : Rˣ) : R) ∧
      t = r ^ ((k : ℝ) / (m : ℝ))} := by
  let S : Set ℝ := {t : ℝ | ∃ (k : ℤ) (m : ℕ), 0 < m ∧
    v.toValuationSpectrum.toValuativeRel.vle (a ^ m) ((hϖ_unit.unit ^ k : Rˣ) : R) ∧
    t = r ^ ((k : ℝ) / (m : ℝ))}
  have hlb : ∀ t ∈ S, v a ≤ t := by
    rintro t ⟨k, m, hm, hvle, rfl⟩
    exact (berkovichSeminorm_le_rpow_iff_of_apply_eq v hϖ_unit hr₀ hvϖ a k hm).mpr hvle
  have hne : S.Nonempty := by
    obtain ⟨k, m, hm, h1, _⟩ :=
      exists_int_nat_rpow_btwn hr₀ hr₁ (add_pos_of_nonneg_of_pos (v.apply_nonneg a) one_pos)
        (lt_add_one (v a + 1))
    have hle : v a ≤ r ^ ((k : ℝ) / (m : ℝ)) := by linarith
    exact ⟨r ^ ((k : ℝ) / (m : ℝ)), k, m, hm,
      (berkovichSeminorm_le_rpow_iff_of_apply_eq v hϖ_unit hr₀ hvϖ a k hm).mp hle, rfl⟩
  refine le_antisymm (le_csInf hne hlb) ?_
  by_contra! hlt
  have hpos_mid : 0 < (v a + sInf S) / 2 := by
    linarith [v.apply_nonneg a]
  obtain ⟨k, m, hm, h1, h2⟩ :=
    exists_int_nat_rpow_btwn hr₀ hr₁ hpos_mid (by linarith : (v a + sInf S) / 2 < sInf S)
  have hle : v a ≤ r ^ ((k : ℝ) / (m : ℝ)) := by linarith
  have hmem : r ^ ((k : ℝ) / (m : ℝ)) ∈ S :=
    ⟨k, m, hm, (berkovichSeminorm_le_rpow_iff_of_apply_eq v hϖ_unit hr₀ hvϖ a k hm).mp hle, rfl⟩
  exact (csInf_le ⟨v a, hlb⟩ hmem).not_gt h2

private theorem mulArchimedean_valueGroup₀ {R : Type*} [CommRing R]
    {u : Spv R} (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel) :
    MulArchimedean u.valuation.ValueGroup₀ :=
  let _ : ValuativeRel R := u.toValuativeRel
  let _ : MulArchimedean (@ValuativeRel.ValueGroupWithZero R _ u.toValuativeRel) :=
    (ValuativeRel.isRankLeOne_iff_mulArchimedean (R := R)).mp hu_rk
  MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

private noncomputable def rankOneRealEmbedding {R : Type*} [CommRing R]
    {u : Spv R} (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel) :
    Additive (u.valuation.ValueGroup₀)ˣ →+o ℝ :=
  let _ : MulArchimedean u.valuation.ValueGroup₀ := mulArchimedean_valueGroup₀ hu_rk
  (Archimedean.exists_orderAddMonoidHom_real_injective
    (Additive (u.valuation.ValueGroup₀)ˣ)).choose

private theorem rankOneRealEmbedding_strictMono {R : Type*} [CommRing R]
    {u : Spv R} (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel) :
    StrictMono (rankOneRealEmbedding hu_rk) :=
  let _ : MulArchimedean u.valuation.ValueGroup₀ := mulArchimedean_valueGroup₀ hu_rk
  (rankOneRealEmbedding hu_rk).monotone'.strictMono_of_injective
    (Archimedean.exists_orderAddMonoidHom_real_injective
      (Additive (u.valuation.ValueGroup₀)ˣ)).choose_spec

private noncomputable def pseudoUniformizerUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    (u : Spv R) {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) : (u.valuation.ValueGroup₀)ˣ :=
  Units.mk0 (u.valuation.restrict ϖ) <| by
    rw [ne_eq, Valuation.restrict_eq_zero_iff]
    exact (hϖ.isUnit.map u.valuation).ne_zero

private theorem rankOneRealEmbedding_pseudoUniformizerUnit_neg {R : Type*} [CommRing R]
    [TopologicalSpace R] {u : Spv R} (hu_cont : u.IsContinuous)
    (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel)
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) :
    rankOneRealEmbedding hu_rk (Additive.ofMul (pseudoUniformizerUnit u hϖ)) < 0 := by
  have hϖ_lt1 : u.valuation.restrict ϖ < 1 := by
    rw [Valuation.restrict_lt_one_iff]
    exact ((isContinuous_def u).mp hu_cont).lt_one_of_isTopologicallyNilpotent
      hϖ.isTopologicallyNilpotent
  have hγϖ_lt1 : Additive.ofMul (pseudoUniformizerUnit u hϖ) < 0 := by
    change pseudoUniformizerUnit u hϖ < 1
    rwa [← Units.val_lt_val, pseudoUniformizerUnit, Units.val_mk0, Units.val_one]
  simpa only [map_zero] using rankOneRealEmbedding_strictMono hu_rk hγϖ_lt1

private noncomputable def rankOneCalibratedHom {R : Type*} [CommRing R] [TopologicalSpace R]
    {u : Spv R} (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel)
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ)
    {r : ℝ} (hr₀ : 0 < r) : u.valuation.ValueGroup₀ →*₀ ℝ≥0 :=
  let φ := rankOneRealEmbedding hu_rk
  let γϖ := pseudoUniformizerUnit u hϖ
  let ψ : (u.valuation.ValueGroup₀)ˣ →* ℝ≥0ˣ :=
    { toFun := fun γ ↦
        Units.mk0 (NNReal.mk (r ^ (φ (Additive.ofMul γ) / φ (Additive.ofMul γϖ)))
          (Real.rpow_nonneg hr₀.le _))
          (fun h ↦ (Real.rpow_pos_of_pos hr₀ _).ne' (congrArg NNReal.toReal h))
      map_one' := by ext; simp
      map_mul' := fun γ₁ γ₂ ↦ by
        ext
        change r ^ (φ (Additive.ofMul (γ₁ * γ₂)) / φ (Additive.ofMul γϖ)) =
          r ^ (φ (Additive.ofMul γ₁) / φ (Additive.ofMul γϖ)) *
            r ^ (φ (Additive.ofMul γ₂) / φ (Additive.ofMul γϖ))
        rw [ofMul_mul, map_add, add_div, Real.rpow_add hr₀] }
  WithZero.withZeroUnitsEquiv.toMonoidWithZeroHom.comp
    ((WithZero.map' ψ).comp WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom)

private theorem rankOneCalibratedHom_strictMono {R : Type*} [CommRing R] [TopologicalSpace R]
    {u : Spv R} (hu_cont : u.IsContinuous)
    (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel)
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    StrictMono (rankOneCalibratedHom hu_rk hϖ hr₀) := by
  have hφ_strict := rankOneRealEmbedding_strictMono hu_rk
  have hφϖ_neg := rankOneRealEmbedding_pseudoUniformizerUnit_neg hu_cont hu_rk hϖ
  refine WithZero.withZeroUnitsEquiv_strictMono.comp
    ((WithZero.map'_strictMono ?_).comp WithZero.withZeroUnitsEquiv_symm_strictMono)
  intro γ₁ γ₂ hlt
  rw [← Units.val_lt_val, ← NNReal.coe_lt_coe]
  change r ^ (rankOneRealEmbedding hu_rk (Additive.ofMul γ₁) /
      rankOneRealEmbedding hu_rk (Additive.ofMul (pseudoUniformizerUnit u hϖ))) <
    r ^ (rankOneRealEmbedding hu_rk (Additive.ofMul γ₂) /
      rankOneRealEmbedding hu_rk (Additive.ofMul (pseudoUniformizerUnit u hϖ)))
  have hlt_add : Additive.ofMul γ₁ < Additive.ofMul γ₂ := hlt
  exact Real.rpow_lt_rpow_of_exponent_gt hr₀ hr₁
    (div_lt_div_of_neg_of_lt hφϖ_neg (hφ_strict hlt_add))

private theorem rankOneCalibratedHom_apply_pseudoUniformizer {R : Type*} [CommRing R]
    [TopologicalSpace R] {u : Spv R} (hu_cont : u.IsContinuous)
    (hu_rk : @ValuativeRel.IsRankLeOne R _ u.toValuativeRel)
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ)
    {r : ℝ} (hr₀ : 0 < r) :
    (rankOneCalibratedHom hu_rk hϖ hr₀ (u.valuation.restrict ϖ) : ℝ) = r := by
  have hφϖ_neg := rankOneRealEmbedding_pseudoUniformizerUnit_neg hu_cont hu_rk hϖ
  have hsymm :
      WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom (u.valuation.restrict ϖ) =
        (pseudoUniformizerUnit u hϖ : WithZero _) :=
    WithZero.withZeroUnitsEquiv_symm_apply_coe (pseudoUniformizerUnit u hϖ)
  dsimp only [rankOneCalibratedHom, MonoidWithZeroHom.comp_apply]
  rw [hsymm, WithZero.map'_coe]
  change ((WithZero.withZeroUnitsEquiv (_ : WithZero ℝ≥0ˣ) : ℝ≥0) : ℝ) = r
  rw [WithZero.withZeroUnitsEquiv_apply, WithZero.recZeroCoe_coe]
  change r ^ (rankOneRealEmbedding hu_rk (Additive.ofMul (pseudoUniformizerUnit u hϖ)) /
    rankOneRealEmbedding hu_rk (Additive.ofMul (pseudoUniformizerUnit u hϖ))) = r
  rw [div_self hφϖ_neg.ne, Real.rpow_one]

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {Aplus : Subring A}

/-- Over a Tate ring `A` with `Aplus ≤ powerBoundedSubring A`, given a pseudouniformizer `ϖ : A`
and a calibration parameter `r ∈ (0, 1)`, `spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x` is the
unique `BerkovichSeminorm A` inducing the maximal generization `u = spaMaximalGen hAplus x` and
evaluating to `r` at `ϖ`. -/
noncomputable def spaNormalizedSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) : BerkovichSeminorm A :=
  let u := spaMaximalGen hAplus x
  have hu_rk : @ValuativeRel.IsRankLeOne A _ u.1.1.toValuativeRel :=
    (mem_spaRankLeOne_iff (x := u.1)).mp u.2
  let ψ₀ := rankOneCalibratedHom hu_rk hϖ hr₀
  have hψ₀_mono :=
    (rankOneCalibratedHom_strictMono ((mem_spa_iff Aplus u.1.1).mp u.1.2).1 hu_rk
      hϖ hr₀ hr₁).monotone
  BerkovichSeminorm.ofIsBerkovichSeminorm (fun a ↦ (ψ₀ (u.1.1.valuation.restrict a) : ℝ))
    ⟨by simp, by simp, fun a ↦ (ψ₀ (u.1.1.valuation.restrict a)).2, fun a ↦ by simp,
      fun a b ↦ by
        exact_mod_cast (hψ₀_mono (u.1.1.valuation.restrict.map_add a b)).trans_eq
          hψ₀_mono.map_max,
      fun a b ↦ by simp [map_mul]⟩

private theorem spaNormalizedSeminorm_apply_aux (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) (a : A) :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x a =
      (rankOneCalibratedHom ((mem_spaRankLeOne_iff (x := (spaMaximalGen hAplus x).1)).mp
          (spaMaximalGen hAplus x).2) hϖ hr₀
        ((spaMaximalGen hAplus x).1.1.valuation.restrict a) : ℝ) := rfl

/-- Evaluating `spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x` at the calibrating pseudouniformizer
`ϖ` yields `r`. -/
@[simp, grind =]
theorem spaNormalizedSeminorm_apply_pseudoUniformizer (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x ϖ = r := by
  rw [spaNormalizedSeminorm_apply_aux]
  exact rankOneCalibratedHom_apply_pseudoUniformizer
    ((mem_spa_iff Aplus _).mp (spaMaximalGen hAplus x).1.2).1 _ hϖ hr₀

/-- Integer-power multiplicativity of `spaNormalizedSeminorm` on units `u : Aˣ`. -/
@[simp, grind =]
theorem spaNormalizedSeminorm_apply_units_zpow (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) (u : Aˣ) (k : ℤ) :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x ((u ^ k : Aˣ) : A) =
      spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x (u : A) ^ k :=
  berkovichSeminorm_zpow (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x) u k

/-- The valuation class in `Spv A` induced by `spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x` is
`((spaMaximalGen hAplus x : spa Aplus) : Spv A)`. -/
@[simp, grind =]
theorem toValuationSpectrum_spaNormalizedSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) :
    (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x).toValuationSpectrum =
      ((spaMaximalGen hAplus x : spa Aplus) : Spv A) := by
  refine ext' fun a b ↦ ?_
  rw [BerkovichSeminorm.vle_toValuationSpectrum_iff, spaNormalizedSeminorm_apply_aux,
    spaNormalizedSeminorm_apply_aux, NNReal.coe_le_coe,
    (rankOneCalibratedHom_strictMono ((mem_spa_iff Aplus _).mp
      (spaMaximalGen hAplus x).1.2).1
      ((mem_spaRankLeOne_iff (x := (spaMaximalGen hAplus x).1)).mp (spaMaximalGen hAplus x).2)
      hϖ hr₀ hr₁).le_iff_le,
    Valuation.restrict_le_iff, valuation_le_iff]

/-- Rational-power comparison rule for `spaNormalizedSeminorm`: for `k : ℤ` and `m > 0`,
`|a|_x^{(ϖ, r)} ≤ r ^ (k / m)` iff `u(a^m) ≤ u(ϖ^k)` for `u = spaMaximalGen hAplus x`. -/
theorem spaNormalizedSeminorm_le_rpow_iff (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) (a : A) {k : ℤ} {m : ℕ} (hm : 0 < m) :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x a ≤ r ^ ((k : ℝ) / (m : ℝ)) ↔
      ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel.vle
        (a ^ m) ((hϖ.isUnit.unit ^ k : Aˣ) : A) := by
  have h := berkovichSeminorm_le_rpow_iff_of_apply_eq
    (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x) hϖ.isUnit hr₀
    (spaNormalizedSeminorm_apply_pseudoUniformizer hAplus hϖ hr₀ hr₁ x) a k hm
  rwa [toValuationSpectrum_spaNormalizedSeminorm] at h

/-- Explicit infimum formula for `spaNormalizedSeminorm`:
`|a|_x^{(ϖ, r)} = inf { r^(k / m) | k ∈ ℤ, m > 0, u(a^m) ≤ u(ϖ^k) }`. -/
theorem spaNormalizedSeminorm_eq_sInf (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) (a : A) :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x a =
      sInf {t : ℝ | ∃ (k : ℤ) (m : ℕ), 0 < m ∧
        ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel.vle
          (a ^ m) ((hϖ.isUnit.unit ^ k : Aˣ) : A) ∧
        t = r ^ ((k : ℝ) / (m : ℝ))} := by
  have h := berkovichSeminorm_eq_sInf_of_apply_eq
    (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x) hϖ.isUnit hr₀ hr₁
    (spaNormalizedSeminorm_apply_pseudoUniformizer hAplus hϖ hr₀ hr₁ x) a
  rwa [toValuationSpectrum_spaNormalizedSeminorm] at h

/-- Uniqueness of `(ϖ, r)`-normalized Berkovich seminorms: any `v : BerkovichSeminorm A` with
`v.toValuationSpectrum = spaMaximalGen hAplus x` and `v ϖ = r` equals
`spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x`. -/
theorem eq_spaNormalizedSeminorm_of_toValuationSpectrum_eq
    (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {v : BerkovichSeminorm A} {x : spa Aplus}
    (hspv : v.toValuationSpectrum = ((spaMaximalGen hAplus x : spa Aplus) : Spv A))
    (hvϖ : v ϖ = r) :
    v = spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x := by
  ext a
  rw [berkovichSeminorm_eq_sInf_of_apply_eq v hϖ.isUnit hr₀ hr₁ hvϖ a, hspv,
    spaNormalizedSeminorm_eq_sInf]

/-- Two points `x, y : spa Aplus` have equal `(ϖ, r)`-normalized Berkovich seminorms iff they have
the same maximal generization (`spaMaximalGen hAplus x = spaMaximalGen hAplus y`). -/
@[simp, grind =]
theorem spaNormalizedSeminorm_eq_iff (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {x y : spa Aplus} :
    spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x = spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ y ↔
      spaMaximalGen hAplus x = spaMaximalGen hAplus y := by
  refine ⟨fun h ↦ Subtype.ext (Subtype.ext ?_), fun h ↦ ?_⟩
  · have hspv := congrArg BerkovichSeminorm.toValuationSpectrum h
    simpa only [toValuationSpectrum_spaNormalizedSeminorm] using hspv
  · exact eq_spaNormalizedSeminorm_of_toValuationSpectrum_eq hAplus hϖ hr₀ hr₁
      (by rw [toValuationSpectrum_spaNormalizedSeminorm, h])
      (spaNormalizedSeminorm_apply_pseudoUniformizer hAplus hϖ hr₀ hr₁ x)

private theorem int_eq_nat_sub_nat (k : ℤ) : ∃ k_pos k_neg : ℕ, k = (k_pos : ℤ) - (k_neg : ℤ) := by
  cases k with
  | ofNat n => exact ⟨n, 0, by simp⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

private theorem valuation_units_zpow_eq_div {R : Type*} [CommRing R] (v : Spv R) (u : Rˣ)
    {k : ℤ} {k_pos k_neg : ℕ} (hk : k = (k_pos : ℤ) - (k_neg : ℤ)) :
    v.valuation ((u ^ k : Rˣ) : R) =
      v.valuation (u : R) ^ k_pos / v.valuation (u : R) ^ k_neg := by
  have hu0 : v.valuation (u : R) ≠ 0 := (u.isUnit.map v.valuation).ne_zero
  have hmul : v.valuation ((u ^ k : Rˣ) : R) * v.valuation (u : R) ^ k_neg =
      v.valuation (u : R) ^ k_pos := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add, hk, sub_add_cancel, zpow_natCast,
      Units.val_pow_eq_pow_val, map_pow]
  exact (eq_div_iff (pow_ne_zero _ hu0)).mpr hmul

private theorem vle_zpow_iff_pow_mul {R : Type*} [CommRing R] (v : Spv R) (u : Rˣ)
    (b : R) {k : ℤ} {k_pos k_neg : ℕ} (hk : k = (k_pos : ℤ) - (k_neg : ℤ)) :
    v.toValuativeRel.vle b ((u ^ k : Rˣ) : R) ↔
      v.toValuativeRel.vle ((u : R) ^ k_neg * b) ((u : R) ^ k_pos) := by
  rw [← valuation_le_iff, ← valuation_le_iff, map_mul, map_pow, map_pow,
    valuation_units_zpow_eq_div v u hk,
    le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ (u.isUnit.map v.valuation).ne_zero)), mul_comm]

private theorem zpow_vle_iff_pow_mul {R : Type*} [CommRing R] (v : Spv R) (u : Rˣ)
    (b : R) {k : ℤ} {k_pos k_neg : ℕ} (hk : k = (k_pos : ℤ) - (k_neg : ℤ)) :
    v.toValuativeRel.vle ((u ^ k : Rˣ) : R) b ↔
      v.toValuativeRel.vle ((u : R) ^ k_pos) ((u : R) ^ k_neg * b) := by
  rw [← valuation_le_iff, ← valuation_le_iff, map_mul, map_pow, map_pow,
    valuation_units_zpow_eq_div v u hk,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ (u.isUnit.map v.valuation).ne_zero)), mul_comm]

/-- For every fixed `a : A`, the coordinate evaluation `x ↦ |a|_x^{(ϖ, r)}` is continuous on
`spa Aplus`. -/
theorem continuous_spaNormalizedSeminorm_apply (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (a : A) :
    Continuous (fun x : spa Aplus ↦ spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x a) := by
  let Φ : spa Aplus → ℝ := fun x ↦ spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x a
  let u_unit := hϖ.isUnit.unit
  have hrpow_vle (x : spa Aplus) {k : ℤ} {m : ℕ} (hm : 0 < m) :
      r ^ ((k : ℝ) / (m : ℝ)) ≤ Φ x ↔
        ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel.vle
          ((u_unit ^ k : Aˣ) : A) (a ^ m) := by
    have hϖ_val : spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x (u_unit : A) = r := by
      simpa only [IsUnit.unit_spec, u_unit] using
        spaNormalizedSeminorm_apply_pseudoUniformizer hAplus hϖ hr₀ hr₁ x
    rw [← toValuationSpectrum_spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x,
      BerkovichSeminorm.vle_toValuationSpectrum_iff, map_pow,
      berkovichSeminorm_zpow _ u_unit k, hϖ_val]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hr₀.le _)
      ((spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x).apply_nonneg a) hm_pos,
      ← Real.rpow_mul hr₀.le, div_mul_cancel₀ _ hm_pos.ne', Real.rpow_intCast, Real.rpow_natCast]
  refine continuous_iff_lower_upperSemicontinuous.mpr
    ⟨lowerSemicontinuous_iff_isOpen_preimage.mpr fun γ ↦ ?_,
     upperSemicontinuous_iff_isOpen_preimage.mpr fun α ↦ ?_⟩
  · rcases lt_or_ge γ 0 with hγ0 | hγ0
    · convert isOpen_univ
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact hγ0.trans_le ((spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x).apply_nonneg a)
    · rw [isOpen_iff_forall_mem_open]
      intro x₀ hx₀
      have hx₀_lt : γ < Φ x₀ := hx₀
      obtain ⟨k, m, hm, hγ_lt, hr_lt⟩ :=
        exists_int_nat_rpow_btwn hr₀ hr₁ (by linarith : 0 < (γ + Φ x₀) / 2)
          (by linarith : (γ + Φ x₀) / 2 < Φ x₀)
      have hγ_lt' : γ < r ^ ((k : ℝ) / (m : ℝ)) := by linarith
      obtain ⟨k_pos, k_neg, hk⟩ := int_eq_nat_sub_nat k
      have hu₀_vlt :
          ((spaMaximalGen hAplus x₀ : spa Aplus) : Spv A).toValuativeRel.vlt
            ((u_unit : A) ^ k_pos) ((u_unit : A) ^ k_neg * a ^ m) :=
        fun hle ↦
          ((spaNormalizedSeminorm_le_rpow_iff hAplus hϖ hr₀ hr₁ x₀ a hm).mpr
            ((vle_zpow_iff_pow_mul _ u_unit (a ^ m) hk).mpr hle)).not_gt hr_lt
      have hx₀_u_ne0 : ¬ x₀.1.toValuativeRel.vle ((u_unit : A) ^ k_pos) 0 := by
        rw [← valuation_le_iff, map_zero, le_zero_iff, map_pow]
        exact pow_ne_zero _ (u_unit.isUnit.map x₀.1.valuation).ne_zero
      have hx₀_vlt :
          x₀.1.toValuativeRel.vlt ((u_unit : A) ^ k_pos) ((u_unit : A) ^ k_neg * a ^ m) :=
        vlt_of_specializes
          (Topology.IsInducing.subtypeVal.specializes_iff.mpr
            (coe_spaMaximalGen_specializes hAplus x₀))
          hu₀_vlt (Or.inl hx₀_u_ne0)
      let V : Set ↥(spa Aplus) :=
        Subtype.val ⁻¹' basicOpen ((u_unit : A) ^ k_pos) ((u_unit : A) ^ k_neg * a ^ m)
      refine ⟨V, ?_, (isOpen_basicOpen _ _).preimage continuous_subtype_val, ?_⟩
      · intro x hxV
        rw [Set.mem_preimage, mem_basicOpen_iff] at hxV
        have hu_le : ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel.vle
            ((u_unit : A) ^ k_pos) ((u_unit : A) ^ k_neg * a ^ m) :=
          vle_of_specializes
            (Topology.IsInducing.subtypeVal.specializes_iff.mpr
              (coe_spaMaximalGen_specializes hAplus x))
            hxV.1 hxV.2
        exact hγ_lt'.trans_le
          ((hrpow_vle x hm).mpr ((zpow_vle_iff_pow_mul _ u_unit _ hk).mpr hu_le))
      · rw [Set.mem_preimage, mem_basicOpen_iff]
        refine ⟨(let _ := x₀.1.toValuativeRel; (ValuativeRel.vle_total _ _).resolve_left hx₀_vlt),
          fun h0 ↦ hx₀_vlt (x₀.1.toValuativeRel.vle_trans h0 (x₀.1.toValuativeRel.zero_vle _))⟩
  · rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    have hx₀_lt_α : Φ x₀ < α := hx₀
    have hΦ_nonneg : 0 ≤ Φ x₀ := (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x₀).apply_nonneg a
    obtain ⟨k, m, hm, hx₀_lt, hr_lt⟩ :=
      exists_int_nat_rpow_btwn hr₀ hr₁
        (by linarith : 0 < (Φ x₀ + α) / 2)
        (by linarith : (Φ x₀ + α) / 2 < α)
    have hx₀_lt' : Φ x₀ < r ^ ((k : ℝ) / (m : ℝ)) := by linarith
    obtain ⟨k_pos, k_neg, hk⟩ := int_eq_nat_sub_nat k
    have hu₀_vlt :
        ((spaMaximalGen hAplus x₀ : spa Aplus) : Spv A).toValuativeRel.vlt
          ((u_unit : A) ^ k_neg * a ^ m) ((u_unit : A) ^ k_pos) :=
      fun hle ↦
        ((hrpow_vle x₀ hm).mpr ((zpow_vle_iff_pow_mul _ u_unit _ hk).mpr hle)).not_gt hx₀_lt'
    have hx₀_u_ne0 : ¬ x₀.1.toValuativeRel.vle ((u_unit : A) ^ k_pos) 0 := by
      rw [← valuation_le_iff, map_zero, le_zero_iff, map_pow]
      exact pow_ne_zero _ (u_unit.isUnit.map x₀.1.valuation).ne_zero
    have hx₀_vlt :
        x₀.1.toValuativeRel.vlt ((u_unit : A) ^ k_neg * a ^ m) ((u_unit : A) ^ k_pos) :=
      vlt_of_specializes
        (Topology.IsInducing.subtypeVal.specializes_iff.mpr
          (coe_spaMaximalGen_specializes hAplus x₀))
        hu₀_vlt (Or.inr hx₀_u_ne0)
    let U : Set ↥(spa Aplus) :=
      Subtype.val ⁻¹' basicOpen ((u_unit : A) ^ k_neg * a ^ m) ((u_unit : A) ^ k_pos)
    refine ⟨U, ?_, (isOpen_basicOpen _ _).preimage continuous_subtype_val, ?_⟩
    · intro x hxU
      rw [Set.mem_preimage, mem_basicOpen_iff] at hxU
      have hu_le : ((spaMaximalGen hAplus x : spa Aplus) : Spv A).toValuativeRel.vle
          ((u_unit : A) ^ k_neg * a ^ m) ((u_unit : A) ^ k_pos) :=
        vle_of_specializes
          (Topology.IsInducing.subtypeVal.specializes_iff.mpr
            (coe_spaMaximalGen_specializes hAplus x))
          hxU.1 hxU.2
      exact ((spaNormalizedSeminorm_le_rpow_iff hAplus hϖ hr₀ hr₁ x a hm).mpr
        ((vle_zpow_iff_pow_mul _ u_unit _ hk).mpr hu_le)).trans_lt hr_lt
    · rw [Set.mem_preimage, mem_basicOpen_iff]
      exact ⟨(let _ := x₀.1.toValuativeRel; (ValuativeRel.vle_total _ _).resolve_right hx₀_vlt),
        hx₀_u_ne0⟩

/-- The `(ϖ, r)`-normalized Berkovich seminorm map
`spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ : spa Aplus → BerkovichSeminorm A` is continuous into the
Gel'fand topology. -/
@[continuity, fun_prop]
theorem continuous_spaNormalizedSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Continuous (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁) :=
  BerkovichSeminorm.isInducing_coe.continuous_iff.mpr <|
    continuous_pi fun a ↦ continuous_spaNormalizedSeminorm_apply hAplus hϖ hr₀ hr₁ a

/-- The descended `(ϖ, r)`-normalized Berkovich seminorm map
`spaSepToBerkovichSeminorm : SpaSep hAplus → BerkovichSeminorm A`. -/
noncomputable def spaSepToBerkovichSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    SpaSep hAplus → BerkovichSeminorm A :=
  Quotient.lift (spaNormalizedSeminorm hAplus hϖ hr₀ hr₁) fun _ _ h ↦
    (spaNormalizedSeminorm_eq_iff hAplus hϖ hr₀ hr₁).mpr h

@[simp, grind =]
theorem spaSepToBerkovichSeminorm_toSpaSep (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x : spa Aplus) :
    spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁ (toSpaSep hAplus x) =
      spaNormalizedSeminorm hAplus hϖ hr₀ hr₁ x :=
  (rfl)

/-- `spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁` is continuous. -/
@[continuity, fun_prop]
theorem continuous_spaSepToBerkovichSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Continuous (spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁) :=
  (continuous_spaNormalizedSeminorm hAplus hϖ hr₀ hr₁).quotient_lift _

/-- `spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁` is injective. -/
theorem injective_spaSepToBerkovichSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Function.Injective (spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with | h x =>
  induction q₂ using Quotient.inductionOn with | h y =>
  exact Quotient.sound ((spaNormalizedSeminorm_eq_iff hAplus hϖ hr₀ hr₁).mp h)

/-- Over any Tate ring `A` with `Aplus ≤ powerBoundedSubring A`, the maximal-point quotient
`SpaSep hAplus` is Hausdorff (`T2Space`). -/
instance instT2SpaceSpaSep (hAplus : Aplus ≤ powerBoundedSubring A) :
    T2Space (SpaSep hAplus) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hr₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hr₁ : (1 / 2 : ℝ) < 1 := by norm_num
  exact T2Space.of_injective_continuous
    (injective_spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁)
    (continuous_spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁)

/-- For every pseudouniformizer `ϖ` and `r ∈ (0, 1)`, `spaSepToBerkovichSeminorm` is a closed
topological embedding of `SpaSep hAplus` into `BerkovichSeminorm A`. -/
theorem isClosedEmbedding_spaSepToBerkovichSeminorm (hAplus : Aplus ≤ powerBoundedSubring A)
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Topology.IsClosedEmbedding (spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁) :=
  (continuous_spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁).isClosedEmbedding
    (injective_spaSepToBerkovichSeminorm hAplus hϖ hr₀ hr₁)

end NormalizedBerkovichSeminorm

/-! ### Universal Hausdorff Reflection and Point-Separation TFAE -/

section UniversalHausdorffReflection

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {Aplus : Subring A}

/-- Any continuous map `f : spa Aplus → Z` into a `T1Space` (in particular any `T2Space`) takes
equal values on every point and its maximal generization. -/
theorem apply_coe_spaMaximalGen_eq_of_t1Space {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) {f : ↥(spa Aplus) → Z} (hf : Continuous f)
    (x : spa Aplus) :
    f (spaMaximalGen hAplus x : spa Aplus) = f x :=
  ((coe_spaMaximalGen_specializes hAplus x).map hf).eq

/-- Any continuous map `f : spa Aplus → Z` into a `T1Space` is constant on co-generization classes
(`spaMaximalGen hAplus x = spaMaximalGen hAplus y → f x = f y`). -/
theorem apply_eq_of_spaMaximalGen_eq_of_t1Space {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) {f : ↥(spa Aplus) → Z} (hf : Continuous f)
    {x y : spa Aplus} (hxy : spaMaximalGen hAplus x = spaMaximalGen hAplus y) :
    f x = f y := by
  rw [← apply_coe_spaMaximalGen_eq_of_t1Space hAplus hf x,
    ← apply_coe_spaMaximalGen_eq_of_t1Space hAplus hf y, hxy]

/-- The canonical continuous lift `f̄ : C(SpaSep hAplus, Z)` of a bundled continuous map
`f : C(↥(spa Aplus), Z)` into a Hausdorff (`T2Space`) space `Z`. -/
noncomputable def spaSepLift {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) (f : C(↥(spa Aplus), Z)) :
    C(SpaSep hAplus, Z) where
  toFun := Quotient.lift f fun _ _ h ↦ apply_eq_of_spaMaximalGen_eq_of_t1Space hAplus f.continuous h
  continuous_toFun := f.continuous.quotient_lift _

@[simp, grind =]
theorem spaSepLift_toSpaSep {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) (f : C(↥(spa Aplus), Z)) (x : spa Aplus) :
    spaSepLift hAplus f (toSpaSep hAplus x) = f x :=
  (rfl)

/-- Universal Hausdorff reflection property of `SpaSep hAplus`: for every Hausdorff (`T2Space`)
topological space `Z` and every continuous map `f : spa Aplus → Z`, there exists a unique
continuous map `g : SpaSep hAplus → Z` such that `g ∘ toSpaSep hAplus = f`. -/
theorem existsUnique_continuous_spaSep_lift {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) {f : ↥(spa Aplus) → Z} (hf : Continuous f) :
    ∃! g : SpaSep hAplus → Z, Continuous g ∧ g ∘ toSpaSep hAplus = f := by
  refine ⟨spaSepLift hAplus ⟨f, hf⟩,
    ⟨(spaSepLift hAplus ⟨f, hf⟩).continuous, funext fun x ↦ spaSepLift_toSpaSep hAplus ⟨f, hf⟩ x⟩,
    ?_⟩
  rintro g ⟨-, hgf⟩
  funext q
  induction q using SpaSep.inductionOn with | h x =>
  exact (congrFun hgf x).trans (spaSepLift_toSpaSep hAplus ⟨f, hf⟩ x).symm

/-- Precomposition with `toSpaSep hAplus` establishes a bijection `C(SpaSep hAplus, Z) ≃
C(↥(spa Aplus), Z)` for every Hausdorff (`T2Space`) space `Z`. -/
noncomputable def spaSepContinuousMapEquiv (Z : Type*) [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) :
    C(SpaSep hAplus, Z) ≃ C(↥(spa Aplus), Z) where
  toFun g := g.comp ⟨toSpaSep hAplus, continuous_toSpaSep hAplus⟩
  invFun f := spaSepLift hAplus f
  left_inv g := by
    ext q
    induction q using SpaSep.inductionOn with | h x =>
    exact spaSepLift_toSpaSep hAplus _ x
  right_inv f := by
    ext x
    exact spaSepLift_toSpaSep hAplus f x

@[simp, grind =]
theorem spaSepContinuousMapEquiv_apply {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) (g : C(SpaSep hAplus, Z)) (x : spa Aplus) :
    spaSepContinuousMapEquiv Z hAplus g x = g (toSpaSep hAplus x) :=
  (rfl)

@[simp, grind =]
theorem spaSepContinuousMapEquiv_symm_apply {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hAplus : Aplus ≤ powerBoundedSubring A) (f : C(↥(spa Aplus), Z)) :
    (spaSepContinuousMapEquiv Z hAplus).symm f = spaSepLift hAplus f :=
  (rfl)

/-- Three-way characterization of co-generization in `spa Aplus` over a Tate ring `A` with
`Aplus ≤ powerBoundedSubring A`:
1. `spaMaximalGen hAplus x = spaMaximalGen hAplus y`;
2. `x` and `y` admit a common generization `z : spa Aplus` (`z ⤳ x ∧ z ⤳ y`);
3. every continuous map into a Hausdorff (`T2Space`) space in `Type u` identifies `x` and `y`. -/
theorem spaMaximalGen_eq_tfae (hAplus : Aplus ≤ powerBoundedSubring A) (x y : spa Aplus) :
    List.TFAE [
      spaMaximalGen hAplus x = spaMaximalGen hAplus y,
      ∃ z : spa Aplus, z ⤳ x ∧ z ⤳ y,
      ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] (f : C(↥(spa Aplus), Z)), f x = f y] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨(spaMaximalGen hAplus x : spa Aplus), coe_spaMaximalGen_specializes hAplus x,
      h ▸ coe_spaMaximalGen_specializes hAplus y⟩
  tfae_have 2 → 3 := fun ⟨z, hzx, hzy⟩ Z _ _ f ↦
    ((hzx.map f.continuous).eq).symm.trans ((hzy.map f.continuous).eq)
  tfae_have 3 → 1 := fun h ↦
    (toSpaSep_eq_iff hAplus).mp
      (h (SpaSep hAplus) ⟨toSpaSep hAplus, continuous_toSpaSep hAplus⟩)
  tfae_finish

end UniversalHausdorffReflection

end TauCeti.ValuationSpectrum
