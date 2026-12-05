module

public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.LFunctions.PrimeIdealBoundary
import TauCeti.NumberTheory.LSeries.Continuity
import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Equidistribution in Compact Groups and the Weyl--Serre Criterion

Haar equidistribution of prime-indexed families of elements and conjugacy classes in a compact
topological group `G` over a number field `K`: Weyl's character criterion via Peter--Weyl uniform
character approximation, Serre's Tauberian equidistribution criterion via Wiener--Ikehara and Abel
summation, Chebotarev equidistribution for finite Galois extensions, and `[Nontrivial]` witnesses.

## Main definitions

* `PaperLib.IsClassFunction.conjLift`: descent of a class function `G → E` to `ConjClasses G → E`.
* `PaperLib.SatoTate.primeAvg`: normalized average of a function over primes outside a bad set `S`.
* `PaperLib.SatoTate.IsPrimeEquidistributed`, `PaperLib.SatoTate.IsConjEquidistributed`: Haar
  equidistribution for prime-indexed families in `G` and in `ConjClasses G`.
* `PaperLib.SatoTate.primeLogCoeff`, `PaperLib.SatoTate.primePowerTail`: prime-logarithmic
  Dirichlet coefficients and higher prime-power tail series.
* `PaperLib.SatoTate.artinClass`: Artin conjugacy class `Frob_𝔭 ∈ ConjClasses Gal(L/K)`.

## Main results

* `PaperLib.SatoTate.isConjEquidistributed_mk_iff`,
  `PaperLib.SatoTate.isPrimeEquidistributed_congr_of_isConj`,
  `PaperLib.SatoTate.isPrimeEquidistributed_iff_of_finite_symmDiff`: basic invariance properties of
  Haar equidistribution.
* `PaperLib.SatoTate.integral_character_eq_zero_iff_isEmpty_equiv_trivial`,
  `PaperLib.SatoTate.integral_character_eq_zero_iff_not_forall_eq_one`,
  `PaperLib.SatoTate.isPrimeEquidistributed_iff_forall_irrep`,
  `PaperLib.SatoTate.isPrimeEquidistributed_iff_forall_irrepModel`: Weyl's equidistribution
  criterion.
* `PaperLib.SatoTate.tendsto_primeAvg_zero_of_continuousOn_primeLogLSeries`,
  `PaperLib.SatoTate.continuousOn_primePowerTail`,
  `PaperLib.SatoTate.isPrimeEquidistributed_of_forall_irrep_primeLogLSeries_continuousOn`,
  `PaperLib.SatoTate.isPrimeEquidistributed_of_forall_irrep_logDeriv_continuousOn`: Tauberian
  bridge and Serre's equidistribution criterion.
* `PaperLib.SatoTate.isConjEquidistributed_artinClass`,
  `PaperLib.SatoTate.exists_isPrimeEquidistributed_nontrivial`,
  `PaperLib.SatoTate.not_isPrimeEquidistributed_const_zmodTwo`: Chebotarev equidistribution and
  domain-authentic nontrivial witnesses.

## References

* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. 77 (1916), 313–352,
  DOI:10.1007/bf01475864.
* J.-P. Serre, *Abelian l-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* N. M. Katz and P. Sarnak, *Random Matrices, Frobenius Eigenvalues, and Monodromy*, AMS Colloq.
  Publ. 45, 1998, DOI:10.1090/coll/045.
* R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois representations II*,
  Publ. Math. IHÉS 108 (2008), 183–239, DOI:10.1007/s10240-008-0015-2.
* F. Fité, K. S. Kedlaya, V. Rotger, and A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compos. Math. 148 (2012), 1390–1442,
  DOI:10.1112/s0010437x12000279.
-/

public section

open Filter MeasureTheory IsDedekindDomain
open scoped Asymptotics nonZeroDivisors NumberField Topology

namespace PaperLib

open TauCeti

section ConjLift

variable {G E : Type*} [Group G]

/-- Descend a class function `f : G → E` to the set of conjugacy classes `ConjClasses G`. -/
def IsClassFunction.conjLift {f : G → E} (hf : IsClassFunction f) : ConjClasses G → E :=
  Quotient.lift f fun _ _ hab ↦ hf.apply_eq_of_isConj hab

/-- Definitional unfolding of `PaperLib.IsClassFunction.conjLift`. -/
theorem IsClassFunction.conjLift_def {f : G → E} (hf : IsClassFunction f) :
    IsClassFunction.conjLift hf = Quotient.lift f fun _ _ hab ↦ hf.apply_eq_of_isConj hab := (rfl)

/-- Evaluating `conjLift` on the conjugacy class of `g` recovers `f g`. -/
@[simp, grind =]
theorem IsClassFunction.conjLift_mk {f : G → E} (hf : IsClassFunction f) (g : G) :
    IsClassFunction.conjLift hf (ConjClasses.mk g) = f g := (rfl)

end ConjLift

end PaperLib

/-! ### Prime averages and Haar equidistribution -/

namespace PaperLib.SatoTate

open TauCeti

section PrimeAvg

variable (K : Type*) [Field K] [NumberField K]

/-- Normalized average of `φ` over primes outside `S` of absolute norm at most `t`. -/
noncomputable def primeAvg (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) : ℂ :=
  ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * ∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator φ 𝔭

/-- Definitional unfolding of `PaperLib.SatoTate.primeAvg`. -/
theorem primeAvg_def (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) :
    primeAvg K S φ t =
      ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * ∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator φ 𝔭 := (rfl)

variable {K}

@[simp, grind =]
theorem primeAvg_zero (S : Set (HeightOneSpectrum (𝓞 K))) (t : ℝ) :
    primeAvg K S (0 : HeightOneSpectrum (𝓞 K) → ℂ) t = 0 := by simp [primeAvg_def]

@[simp, grind =]
theorem primeAvg_add (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ ψ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) :
    primeAvg K S (φ + ψ) t = primeAvg K S φ t + primeAvg K S ψ t := by
  rw [primeAvg_def, primeAvg_def, primeAvg_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ <| Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

@[simp, grind =]
theorem primeAvg_neg (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) :
    primeAvg K S (-φ) t = -primeAvg K S φ t := by
  rw [primeAvg_def, primeAvg_def, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ <| Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

@[simp, grind =]
theorem primeAvg_sub (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ ψ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) :
    primeAvg K S (φ - ψ) t = primeAvg K S φ t - primeAvg K S ψ t := by
  rw [sub_eq_add_neg, primeAvg_add, primeAvg_neg, sub_eq_add_neg]

@[simp, grind =]
theorem primeAvg_smul (S : Set (HeightOneSpectrum (𝓞 K))) (c : ℂ)
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (t : ℝ) :
    primeAvg K S (c • φ) t = c * primeAvg K S φ t := by
  rw [primeAvg_def, primeAvg_def]; conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  exact congrArg _ <| Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

/-- Two prime weights agreeing outside `S` have the same prime average. -/
theorem primeAvg_congr {S : Set (HeightOneSpectrum (𝓞 K))}
    {φ ψ : HeightOneSpectrum (𝓞 K) → ℂ} (h : ∀ 𝔭 ∉ S, φ 𝔭 = ψ 𝔭) (t : ℝ) :
    primeAvg K S φ t = primeAvg K S ψ t :=
  congrArg _ <| Finset.sum_congr rfl fun 𝔭 _ ↦ by
    by_cases h𝔭 : 𝔭 ∈ Sᶜ
    · simp [h𝔭, h 𝔭 h𝔭]
    · simp [h𝔭]

/-- The prime average of a constant `c` equals `c` whenever `primeCount K Sᶜ t ≠ 0`. -/
theorem primeAvg_const_apply {S : Set (HeightOneSpectrum (𝓞 K))} (c : ℂ) {t : ℝ}
    (ht : primeCount K Sᶜ t ≠ 0) : primeAvg K S (fun _ ↦ c) t = c := by
  have hsum : ∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator (fun _ ↦ c) 𝔭 =
      ((primeCount K Sᶜ t : ℝ) : ℂ) * c := by
    rw [primeCount_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]
  rw [primeAvg_def, hsum, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]

/-- Removing a finite set of primes leaves a prime-counting function diverging to `∞`. -/
theorem tendsto_primeCount_compl_atTop {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Tendsto (primeCount K Sᶜ) atTop atTop := by
  refine ((tendsto_primeCount_univ_atTop K).atTop_add
    (tendsto_const_nhds (x := -(S.ncard : ℝ)))).congr' ?_
  filter_upwards [eventually_primeCount_eq_card (K := K) hS] with t ht
  have hu := primeCount_union (K := K) (S := S) (T := Sᶜ) disjoint_compl_right t
  rw [Set.union_compl_self] at hu; linarith

/-- For a finite bad set `S`, the prime average of a constant `c` converges to `c`. -/
theorem primeAvg_const {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (c : ℂ) :
    Tendsto (fun t : ℝ ↦ primeAvg K S (fun _ ↦ c) t) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' <|
    (tendsto_primeCount_compl_atTop hS).eventually_gt_atTop 0 |>.mono fun _ ht ↦
      (primeAvg_const_apply c ht.ne').symm

/-- **Uniform bound on prime averages.** If `‖φ 𝔭‖ ≤ M` (`0 ≤ M`) for all good primes `𝔭 ∉ S`,
then `‖primeAvg K S φ t‖ ≤ M` for every cutoff `t`. -/
theorem norm_primeAvg_le {S : Set (HeightOneSpectrum (𝓞 K))}
    {φ : HeightOneSpectrum (𝓞 K) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ 𝔭 ∉ S, ‖φ 𝔭‖ ≤ M) (t : ℝ) : ‖primeAvg K S φ t‖ ≤ M := by
  rw [primeAvg_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (primeCount_nonneg Sᶜ t)]
  rcases eq_or_lt_of_le (primeCount_nonneg (K := K) Sᶜ t) with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]; exact hM
  · have hsum : ‖∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator φ 𝔭‖ ≤ M * primeCount K Sᶜ t := by
      refine (norm_sum_le _ _).trans ?_
      rw [primeCount_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun 𝔭 _ ↦ ?_
      by_cases h𝔭 : 𝔭 ∈ Sᶜ
      · simpa [Set.indicator_of_mem h𝔭] using hφ 𝔭 h𝔭
      · simp [h𝔭]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

private theorem tendsto_primeAvg_sub_zero_of_finite {S S' : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) (hS' : S'.Finite) {φ : HeightOneSpectrum (𝓞 K) → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ 𝔭, ‖φ 𝔭‖ ≤ M) :
    Tendsto (fun t : ℝ ↦ primeAvg K S φ t - primeAvg K S' φ t) atTop (𝓝 0) := by
  have hsymm : (symmDiff Sᶜ S'ᶜ).Finite :=
    (hS.union hS').subset fun 𝔭 h ↦ by
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_union] at h ⊢; tauto
  have hN := tendsto_primeCount_compl_atTop (K := K) hS
  have hN' := tendsto_primeCount_compl_atTop (K := K) hS'
  have hinv : Tendsto (fun t : ℝ ↦ ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹) atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hN)).congr fun _ ↦
      by simp
  set cA : ℂ := ∑ 𝔭 ∈ hsymm.toFinset, (Sᶜ.indicator φ 𝔭 - S'ᶜ.indicator φ 𝔭)
  set cN : ℝ := ∑ 𝔭 ∈ hsymm.toFinset,
    (S'ᶜ.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) 𝔭 -
      Sᶜ.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) 𝔭)
  have hdiffA : ∀ᶠ t : ℝ in atTop,
      (∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator φ 𝔭) - (∑ 𝔭 ∈ primesLE K t, S'ᶜ.indicator φ 𝔭) = cA := by
    simpa only [summatory_apply] using eventually_summatory_sub_eq
      (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
      (Sᶜ.indicator φ) (S'ᶜ.indicator φ) hsymm.toFinset fun 𝔭 h𝔭 ↦ by
        have hnot : 𝔭 ∉ symmDiff Sᶜ S'ᶜ := by simpa using h𝔭
        by_cases h1 : 𝔭 ∈ Sᶜ
        · have h2 : 𝔭 ∈ S'ᶜ := by_contra fun hc ↦ hnot (Set.mem_symmDiff.mpr (Or.inl ⟨h1, hc⟩))
          simp [h1, h2]
        · have h2 : 𝔭 ∉ S'ᶜ := fun hc ↦ hnot (Set.mem_symmDiff.mpr (Or.inr ⟨hc, h1⟩))
          simp [h1, h2]
  have hdiffN : ∀ᶠ t : ℝ in atTop, primeCount K S'ᶜ t - primeCount K Sᶜ t = cN := by
    have hsymm' : (symmDiff S'ᶜ Sᶜ).Finite := by rwa [symmDiff_comm]
    filter_upwards [eventually_primeCount_sub_eq (K := K) hsymm'] with t ht
    exact ht.trans (Finset.sum_congr (by ext 𝔭; simp [symmDiff_comm]) fun _ _ ↦ rfl)
  have h1 : Tendsto (fun t : ℝ ↦ ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * cA) atTop (𝓝 0) := by
    simpa using hinv.mul_const cA
  have h2 : Tendsto (fun t : ℝ ↦
      primeAvg K S' φ t * (((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * (cN : ℂ))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (g := fun t : ℝ ↦ M * ‖((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * (cN : ℂ)‖)
        (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_primeAvg_le (S := S') hM (fun 𝔭 _ ↦ hφ 𝔭) t)
            (norm_nonneg _))
        (by simpa only [zero_mul, norm_zero, mul_zero] using
          ((hinv.mul_const (cN : ℂ)).norm).const_mul M)
  have h0 : Tendsto (fun t : ℝ ↦ ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * cA +
      primeAvg K S' φ t * (((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ * (cN : ℂ))) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine h0.congr' ?_
  filter_upwards [hdiffA, hdiffN, hN.eventually_gt_atTop 0, hN'.eventually_gt_atTop 0]
    with t htA htN hNt hN't
  have hNtC : ((primeCount K Sᶜ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNt.ne'
  have hN'tC : ((primeCount K S'ᶜ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN't.ne'
  have hNsub : ((primeCount K S'ᶜ t : ℝ) : ℂ) - ((primeCount K Sᶜ t : ℝ) : ℂ) = (cN : ℂ) := by
    exact_mod_cast htN
  rw [primeAvg_def, primeAvg_def]
  set A := ∑ 𝔭 ∈ primesLE K t, Sᶜ.indicator φ 𝔭
  set A' := ∑ 𝔭 ∈ primesLE K t, S'ᶜ.indicator φ 𝔭
  set N := ((primeCount K Sᶜ t : ℝ) : ℂ); set N' := ((primeCount K S'ᶜ t : ℝ) : ℂ)
  field_simp [hNtC, hN'tC]; linear_combination N' * htA.symm + A' * hNsub.symm

end PrimeAvg

section Equidistribution

variable (K : Type*) [Field K] [NumberField K]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A prime-indexed family `x` is **Haar equidistributed** outside `S` if for every continuous
class function `f : C(G, ℂ)`, `primeAvg K S (f ∘ x) → ∫ g, f g ∂haarProb G`. -/
def IsPrimeEquidistributed (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : HeightOneSpectrum (𝓞 K) → G) : Prop :=
  ∀ f : C(G, ℂ), IsClassFunction f →
    Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t) atTop (𝓝 (∫ g : G, f g ∂haarProb G))

/-- A prime-indexed family of conjugacy classes `c` is **Haar equidistributed** outside `S` if for
every continuous class function `f`,
`primeAvg K S (IsClassFunction.conjLift hf ∘ c) → ∫ g, f g ∂haarProb G`. -/
def IsConjEquidistributed (S : Set (HeightOneSpectrum (𝓞 K)))
    (c : HeightOneSpectrum (𝓞 K) → ConjClasses G) : Prop :=
  ∀ (f : C(G, ℂ)) (hf : IsClassFunction f),
    Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ IsClassFunction.conjLift hf (c 𝔭)) t) atTop
      (𝓝 (∫ g : G, f g ∂haarProb G))

variable {K}

/-- Characterization of `PaperLib.SatoTate.IsPrimeEquidistributed`. -/
@[grind =]
theorem isPrimeEquidistributed_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : HeightOneSpectrum (𝓞 K) → G} :
    IsPrimeEquidistributed K S x ↔
      ∀ f : C(G, ℂ), IsClassFunction f →
        Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t) atTop
          (𝓝 (∫ g : G, f g ∂haarProb G)) := (Iff.rfl)

/-- Characterization of `PaperLib.SatoTate.IsConjEquidistributed`. -/
@[grind =]
theorem isConjEquidistributed_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {c : HeightOneSpectrum (𝓞 K) → ConjClasses G} :
    IsConjEquidistributed K S c ↔
      ∀ (f : C(G, ℂ)) (hf : IsClassFunction f),
        Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ IsClassFunction.conjLift hf (c 𝔭)) t) atTop
          (𝓝 (∫ g : G, f g ∂haarProb G)) := (Iff.rfl)

/-- Equidistribution of `𝔭 ↦ ConjClasses.mk (x 𝔭)` is equivalent to equidistribution of `x`. -/
theorem isConjEquidistributed_mk_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : HeightOneSpectrum (𝓞 K) → G} :
    IsConjEquidistributed K S (fun 𝔭 ↦ ConjClasses.mk (x 𝔭)) ↔
      IsPrimeEquidistributed K S x := (Iff.rfl)

/-- Equidistribution depends only on the conjugacy class of `x 𝔭` at good primes `𝔭 ∉ S`. -/
theorem isPrimeEquidistributed_congr_of_isConj {S : Set (HeightOneSpectrum (𝓞 K))}
    {x y : HeightOneSpectrum (𝓞 K) → G} (h : ∀ 𝔭 ∉ S, IsConj (x 𝔭) (y 𝔭)) :
    IsPrimeEquidistributed K S x ↔ IsPrimeEquidistributed K S y :=
  forall₂_congr fun f hf ↦ by
    have heq : (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t) =
        fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ f (y 𝔭)) t :=
      funext fun t ↦ primeAvg_congr (fun 𝔭 h𝔭 ↦ hf.apply_eq_of_isConj (h 𝔭 h𝔭)) t
    rw [heq]

/-- Replacing a finite bad set `S` by another finite bad set `S'` preserves equidistribution. -/
theorem isPrimeEquidistributed_iff_of_finite_symmDiff
    {S S' : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) (hS' : S'.Finite)
    {x : HeightOneSpectrum (𝓞 K) → G} :
    IsPrimeEquidistributed K S x ↔ IsPrimeEquidistributed K S' x :=
  forall₂_congr fun f _ ↦
    ⟨fun h ↦ by
      simpa using (tendsto_primeAvg_sub_zero_of_finite hS' hS (norm_nonneg f)
        fun 𝔭 ↦ f.norm_coe_le_norm (x 𝔭)).add h,
     fun h ↦ by
      simpa using (tendsto_primeAvg_sub_zero_of_finite hS hS' (norm_nonneg f)
        fun 𝔭 ↦ f.norm_coe_le_norm (x 𝔭)).add h⟩

end Equidistribution

/-! ### Weyl equidistribution criterion for compact groups -/

section WeylCriterion

private theorem exists_equiv_trivial_and_character_eq_one_of_invariants_ne_bot
    {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hirr : π.toRepresentation.IsIrreducible)
    (hinv : π.invariants ≠ ⊥) :
    Nonempty (π.toRepresentation.Equiv (Representation.trivial ℂ G ℂ)) ∧
      ∀ g : G, ContRepresentation.character π hπ g = 1 := by
  have _ : π.toRepresentation.IsIrreducible := hirr
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinv
  let τ : Subrepresentation π.toRepresentation :=
    { toSubmodule := Submodule.span ℂ {v}
      apply_mem_toSubmodule := fun g w hw ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [ContRepresentation.toRepresentation_apply, map_smul, hv_mem g]
        exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ }
  have hτ_ne : τ ≠ ⊥ := fun hbot ↦ hv_ne <| by
    have hvτ : v ∈ τ.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Subrepresentation.toSubmodule_bot] at hvτ; exact (Submodule.mem_bot ℂ).mp hvτ
  have hspan : Submodule.span ℂ {v} = ⊤ := by
    simpa [τ] using congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top τ).resolve_left hτ_ne)
  let φ : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  let e : ℂ ≃ₗ[ℂ] V := LinearEquiv.ofBijective φ
    ⟨fun a b hab ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by simpa [φ, sub_smul, sub_eq_zero] using hab)).resolve_right hv_ne),
     fun w ↦ Submodule.mem_span_singleton.mp (by rw [hspan]; trivial)⟩
  have he_inter (g : G) (c : ℂ) :
      (π.toRepresentation) g (e c) = e (Representation.trivial ℂ G ℂ g c) := by
    change (π.toRepresentation) g (c • v) = Representation.trivial ℂ G ℂ g c • v
    rw [Representation.trivial_apply, ContRepresentation.toRepresentation_apply, map_smul, hv_mem g]
  have hrep_eq_one (g : G) : (π g : V →ₗ[ℂ] V) = LinearMap.id :=
    LinearMap.ext fun w ↦ by
      obtain ⟨c, rfl⟩ := e.surjective w
      simpa only [ContRepresentation.toRepresentation_apply, Representation.trivial_apply,
        LinearMap.id_apply, ContinuousLinearMap.coe_coe] using he_inter g c
  let eqv : (Representation.trivial ℂ G ℂ).Equiv π.toRepresentation :=
    Representation.Equiv.mk (ρ := Representation.trivial ℂ G ℂ) (σ := π.toRepresentation) e
      fun g ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]; exact (he_inter g c).symm
  refine ⟨⟨eqv.symm⟩, fun g ↦ ?_⟩
  rw [ContRepresentation.character_apply, hrep_eq_one g, LinearMap.trace_id,
    ← e.finrank_eq, Module.finrank_self, Nat.cast_one]

variable {K G : Type*} [Field K] [NumberField K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Character-integral characterization of nontriviality (equivalence form).** The Haar integral
of an irreducible character vanishes iff it is not equivalent to the trivial representation. -/
theorem integral_character_eq_zero_iff_isEmpty_equiv_trivial (m : IrrepModel ℂ G) :
    (∫ g : G, ContRepresentation.character m.rep m.continuous_rep g ∂haarProb G) = 0 ↔
      IsEmpty (m.rep.toRepresentation.Equiv (Representation.trivial ℂ G ℂ)) := by
  rw [ContRepresentation.integral_character_eq_zero_iff, ← not_nonempty_iff]
  refine ⟨fun hbot ⟨e⟩ ↦ ?_, fun hne ↦ by_contra fun hbot ↦
    hne (exists_equiv_trivial_and_character_eq_one_of_invariants_ne_bot
      m.rep m.continuous_rep m.isIrreducible hbot).1⟩
  have hv_ne : e.symm (1 : ℂ) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [h0] using e.apply_symm_apply (1 : ℂ))
  have hv_inv : e.symm (1 : ℂ) ∈ m.rep.invariants := fun g ↦ by
    have h := LinearMap.congr_fun (e.symm.isIntertwining' g) (1 : ℂ)
    simpa only [LinearMap.comp_apply, Representation.trivial_apply,
      Representation.Equiv.coe_toLinearMap, ContRepresentation.toRepresentation_apply] using h.symm
  rw [hbot] at hv_inv; exact hv_ne ((Submodule.mem_bot ℂ).mp hv_inv)

/-- **Character-integral characterization of nontriviality (character form).** The Haar integral
of an irreducible character vanishes iff the character is not identically `1`. -/
theorem integral_character_eq_zero_iff_not_forall_eq_one (m : IrrepModel ℂ G) :
    (∫ g : G, ContRepresentation.character m.rep m.continuous_rep g ∂haarProb G) = 0 ↔
      ¬ ∀ g : G, ContRepresentation.character m.rep m.continuous_rep g = 1 := by
  rw [ContRepresentation.integral_character_eq_zero_iff]
  refine ⟨fun hbot hall ↦ ?_, fun hnot ↦ by_contra fun hbot ↦
    hnot (exists_equiv_trivial_and_character_eq_one_of_invariants_ne_bot
      m.rep m.continuous_rep m.isIrreducible hbot).2⟩
  have h0 := (ContRepresentation.integral_character_eq_zero_iff m.rep m.continuous_rep).mpr hbot
  simp only [hall, integral_const, probReal_univ, one_smul] at h0; exact one_ne_zero h0

/-- **Weyl equidistribution criterion for a skeleton of irreducible representations.** For compact
`G`, finite `S`, and any skeleton `models`, `x` is Haar equidistributed iff `primeAvg K S (χ_i ∘ x)`
converges to `0` for every nontrivial irreducible character `χ_i`. -/
theorem isPrimeEquidistributed_iff_forall_irrep {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : HeightOneSpectrum (𝓞 K) → G} :
    IsPrimeEquidistributed K S x ↔
      ∀ i : ι,
        (∫ g : G, ContRepresentation.character (models i).rep (models i).continuous_rep g
          ∂haarProb G) = 0 →
        Tendsto (fun t : ℝ ↦
            primeAvg K S (fun 𝔭 ↦
              ContRepresentation.character (models i).rep (models i).continuous_rep (x 𝔭)) t)
          atTop (𝓝 0) := by
  let χ : ι → C(G, ℂ) := fun i ↦
    ContRepresentation.character (models i).rep (models i).continuous_rep
  refine ⟨fun heq i hi ↦ by
    simpa only [hi] using
      heq _ (ContRepresentation.isClassFunction_character (models i).rep (models i).continuous_rep),
    fun hirrep f hf ↦ ?_⟩
  have hmodel (i : ι) :
      Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ χ i (x 𝔭)) t) atTop
        (𝓝 (∫ g : G, χ i g ∂haarProb G)) := by
    by_cases h0 : (∫ g : G, χ i g ∂haarProb G) = 0
    · simpa only [h0] using hirrep i h0
    · have hall : ∀ g : G, χ i g = 1 :=
        by_contra fun hnot ↦ h0 ((integral_character_eq_zero_iff_not_forall_eq_one _).mpr hnot)
      simp only [hall, integral_const, probReal_univ, one_smul]; exact primeAvg_const hS 1
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range χ),
      Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t) atTop
        (𝓝 (∫ g : G, P g ∂haarProb G)) := fun P hP ↦ by
    induction hP using Submodule.span_induction with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact hmodel i
    | zero =>
        simp only [ContinuousMap.zero_apply, integral_zero]
        exact tendsto_const_nhds.congr fun t ↦ (primeAvg_zero S t).symm
    | add Q₁ Q₂ _ _ h₁ h₂ =>
        rw [show (∫ g : G, (Q₁ + Q₂) g ∂haarProb G) =
            (∫ g : G, Q₁ g ∂haarProb G) + ∫ g : G, Q₂ g ∂haarProb G from
          integral_add (integrable_continuousMap G Q₁) (integrable_continuousMap G Q₂)]
        exact (h₁.add h₂).congr fun t ↦ (primeAvg_add S _ _ t).symm
    | smul c Q _ hQ =>
        rw [show (∫ g : G, (c • Q) g ∂haarProb G) = c * ∫ g : G, Q g ∂haarProb G from
          integral_const_mul c Q]
        exact (hQ.const_mul c).congr fun t ↦ (primeAvg_smul S c _ t).symm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hP, hPf⟩ := h.exists_mem_span_character_norm_sub_lt f hf (by linarith : 0 < ε / 3)
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (hspan P hP)) (ε / 3) (by linarith)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : ‖primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t - primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t‖ < ε / 3 := by
    rw [← primeAvg_sub]
    refine (norm_primeAvg_le (norm_nonneg (P - f)) (fun 𝔭 _ ↦ ?_) t).trans_lt hPf
    simpa [ContinuousMap.sub_apply, norm_sub_rev] using (P - f).norm_coe_le_norm (x 𝔭)
  have h2 : ‖primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t - ∫ g : G, P g ∂haarProb G‖ < ε / 3 := by
    simpa [dist_eq_norm] using hT t ht
  have h3 : ‖(∫ g : G, P g ∂haarProb G) - ∫ g : G, f g ∂haarProb G‖ < ε / 3 := by
    rw [← integral_sub (integrable_continuousMap G P) (integrable_continuousMap G f),
      show ∫ g : G, (P g - f g) ∂haarProb G = haarAverage G (𝕜 := ℂ) (P - f) by
        rw [haarAverage_apply]; rfl]
    exact (norm_haarAverage_apply_le G (P - f)).trans_lt hPf
  rw [dist_eq_norm]
  calc ‖primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t - ∫ g : G, f g ∂haarProb G‖
      = ‖(primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t - primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t) +
          ((primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t - ∫ g : G, P g ∂haarProb G) +
            ((∫ g : G, P g ∂haarProb G) - ∫ g : G, f g ∂haarProb G))‖ := by ring_nf
    _ ≤ ‖primeAvg K S (fun 𝔭 ↦ f (x 𝔭)) t - primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t‖ +
          (‖primeAvg K S (fun 𝔭 ↦ P (x 𝔭)) t - ∫ g : G, P g ∂haarProb G‖ +
            ‖(∫ g : G, P g ∂haarProb G) - ∫ g : G, f g ∂haarProb G‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε := by linarith

/-- **Weyl equidistribution criterion (skeleton-free form).** -/
theorem isPrimeEquidistributed_iff_forall_irrepModel
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : HeightOneSpectrum (𝓞 K) → G} :
    IsPrimeEquidistributed K S x ↔
      ∀ m : IrrepModel ℂ G,
        (∫ g : G, ContRepresentation.character m.rep m.continuous_rep g ∂haarProb G) = 0 →
        Tendsto (fun t : ℝ ↦
            primeAvg K S (fun 𝔭 ↦ ContRepresentation.character m.rep m.continuous_rep (x 𝔭)) t)
          atTop (𝓝 0) :=
  ⟨fun heq m hm ↦ by
    simpa only [hm] using
      heq _ (ContRepresentation.isClassFunction_character m.rep m.continuous_rep),
   fun hm ↦ (isPrimeEquidistributed_iff_forall_irrep (isIrrepSkeleton_model ℂ G) hS).mpr
    fun i hi ↦ hm (IrrepClass.model i) hi⟩

end WeylCriterion

/-! ### Tauberian bridge and Serre's equidistribution criterion -/

section TauberianBridge

variable (K : Type*) [Field K] [NumberField K]

/-- The `n`-th Dirichlet coefficient of the prime-logarithmic series attached to `φ` outside `S`:
the sum of `φ(𝔭) log N(𝔭)` over all good primes `𝔭 ∉ S` of absolute norm `n`. -/
noncomputable def primeLogCoeff (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (n : ℕ) : ℂ :=
  ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
    Sᶜ.indicator (fun 𝔭 ↦ φ 𝔭 * (Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) : ℂ)) 𝔭

/-- Definitional unfolding of `PaperLib.SatoTate.primeLogCoeff`. -/
theorem primeLogCoeff_def (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (n : ℕ) :
    primeLogCoeff K S φ n =
      ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
        Sᶜ.indicator (fun 𝔭 ↦ φ 𝔭 * (Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) : ℂ)) 𝔭 := (rfl)

private noncomputable def primeLogCoeffReal (S : Set (HeightOneSpectrum (𝓞 K)))
    (ψ : HeightOneSpectrum (𝓞 K) → ℝ) (n : ℕ) : ℝ :=
  ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
    Sᶜ.indicator (fun 𝔭 ↦ ψ 𝔭 * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) 𝔭

variable {K}

@[simp, grind =]
theorem primeLogCoeff_zero (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) : primeLogCoeff K S φ 0 = 0 := by
  rw [primeLogCoeff_def, Nat.cast_zero, primesLE_eq_empty_of_lt_two (by norm_num)]; simp

@[simp, grind =]
theorem primeLogCoeff_one (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) : primeLogCoeff K S φ 1 = 0 := by
  rw [primeLogCoeff_def, Nat.cast_one, primesLE_eq_empty_of_lt_two (by norm_num)]; simp

@[simp, grind =]
theorem primeLogCoeff_add (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ ψ : HeightOneSpectrum (𝓞 K) → ℂ) (n : ℕ) :
    primeLogCoeff K S (φ + ψ) n = primeLogCoeff K S φ n + primeLogCoeff K S ψ n := by
  simp only [primeLogCoeff_def, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

@[simp, grind =]
theorem primeLogCoeff_smul (S : Set (HeightOneSpectrum (𝓞 K))) (c : ℂ)
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (n : ℕ) :
    primeLogCoeff K S (c • φ) n = c * primeLogCoeff K S φ n := by
  simp only [primeLogCoeff_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭, mul_assoc]

private lemma ofReal_primeLogCoeffReal (S : Set (HeightOneSpectrum (𝓞 K)))
    (ψ : HeightOneSpectrum (𝓞 K) → ℝ) (n : ℕ) :
    ((primeLogCoeffReal K S ψ n : ℝ) : ℂ) = primeLogCoeff K S (fun 𝔭 ↦ (ψ 𝔭 : ℂ)) n := by
  rw [primeLogCoeffReal, primeLogCoeff_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

private lemma star_primeLogCoeff (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (n : ℕ) :
    star (primeLogCoeff K S φ n) = primeLogCoeff K S (fun 𝔭 ↦ star (φ 𝔭)) n := by
  rw [primeLogCoeff_def, primeLogCoeff_def, star_sum]
  exact Finset.sum_congr rfl fun 𝔭 _ ↦ by
    by_cases h𝔭 : 𝔭 ∈ Sᶜ
    · simp only [Set.indicator_of_mem h𝔭, star_mul', RCLike.star_def, Complex.conj_ofReal]
    · simp [h𝔭]

private lemma sum_Icc_primeFiber {M : Type*} [AddCommMonoid M]
    (w : HeightOneSpectrum (𝓞 K) → M) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n), w 𝔭 =
      ∑ 𝔭 ∈ primesLE K x, w 𝔭 := by
  classical
  rcases lt_or_ge x 2 with hx | hx
  · rw [primesLE_eq_empty_of_lt_two hx, Finset.sum_empty]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn2 : (n : ℝ) < 2 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [Nat.floor_of_nonpos hx0.le] at hn; simp at hn
      · have hfl : ⌊x⌋₊ ≤ 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt hx0).mpr hx)
        exact_mod_cast (Finset.mem_Icc.mp hn).2.trans_lt (Nat.lt_succ_of_le hfl)
    rw [primesLE_eq_empty_of_lt_two hn2]; simp
  · have hmaps : ∀ 𝔭 ∈ primesLE K x, Ideal.absNorm 𝔭.asIdeal ∈ Finset.Icc 1 ⌊x⌋₊ :=
      fun 𝔭 h𝔭 ↦ Finset.mem_Icc.mpr ⟨(NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭).le,
        Nat.le_floor ((mem_normLE (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)).mp
          h𝔭)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext 𝔭; simp only [Finset.mem_filter, mem_normLE, and_congr_left_iff]; rintro rfl
    have hnx : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    simp [hnx]

/-- Partial sum identity for `primeLogCoeff`. -/
theorem sum_Icc_primeLogCoeff (S : Set (HeightOneSpectrum (𝓞 K)))
    (φ : HeightOneSpectrum (𝓞 K) → ℂ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primeLogCoeff K S φ n =
      ∑ 𝔭 ∈ primesLE K x,
        Sᶜ.indicator (fun 𝔭 ↦ φ 𝔭 * (Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) : ℂ)) 𝔭 :=
  sum_Icc_primeFiber _ x

private lemma sum_Icc_primeLogCoeffReal (S : Set (HeightOneSpectrum (𝓞 K)))
    (ψ : HeightOneSpectrum (𝓞 K) → ℝ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primeLogCoeffReal K S ψ n =
      primeSummatory K
        (Sᶜ.indicator fun 𝔭 ↦ ψ 𝔭 * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) x := by
  rw [primeSummatory_apply]; exact sum_Icc_primeFiber _ x

private lemma primeLogCoeffReal_one_le_primeVonMangoldtCoeff
    (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    primeLogCoeffReal K S (fun _ ↦ 1) n ≤ primeVonMangoldtCoeff K Set.univ n := by
  classical
  let ι : HeightOneSpectrum (𝓞 K) → (Ideal (𝓞 K))⁰ :=
    fun 𝔭 ↦ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  rw [primeLogCoeffReal, primeVonMangoldtCoeff_apply]
  have hsub : ((primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)).image ι ⊆
      normFiber K n := fun I hI ↦ by
    obtain ⟨𝔭, h𝔭, rfl⟩ := Finset.mem_image.mp hI
    rw [mem_normFiber]; exact (Finset.mem_filter.mp h𝔭).2
  calc ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
          Sᶜ.indicator (fun 𝔭 ↦ (1 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) 𝔭
      ≤ ∑ 𝔭 ∈ (primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
          primeVonMangoldtWeight K Set.univ (ι 𝔭) :=
        Finset.sum_le_sum fun 𝔭 _ ↦ by
          rw [primeVonMangoldtWeight_of_pow_of_mem (Set.mem_univ 𝔭) one_pos (pow_one _)]
          by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭, log_absNorm_asIdeal_nonneg 𝔭]
    _ = ∑ I ∈ ((primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)).image ι,
          primeVonMangoldtWeight K Set.univ I := (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ I ∈ normFiber K n, primeVonMangoldtWeight K Set.univ I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ ↦ primeVonMangoldtWeight_nonneg _ I

private lemma lSeriesSummable_vonMangoldt_sub_primeLogCoeff_one
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    LSeriesSummable (fun n ↦
      ((primeVonMangoldtCoeff K Set.univ n - primeLogCoeffReal K S (fun _ ↦ 1) n : ℝ) : ℂ)) 1 := by
  classical
  let d : ℕ → ℝ := fun n ↦ primeVonMangoldtCoeff K Set.univ n - primeLogCoeffReal K S (fun _ ↦ 1) n
  have hsum_d (n : ℕ) :
      ∑ k ∈ Finset.Icc 1 n, ‖(d k : ℂ)‖ = higherPrimePowerTheta K n + primeTheta K S n := by
    have hnorm : ∑ k ∈ Finset.Icc 1 n, ‖(d k : ℂ)‖ = ∑ k ∈ Finset.Icc 1 n, d k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (sub_nonneg.mpr (primeLogCoeffReal_one_le_primeVonMangoldtCoeff S k))]
    have hψ : ∑ k ∈ Finset.Icc 1 n, primeVonMangoldtCoeff K Set.univ k = primePsi K Set.univ n := by
      rw [primePsi_natCast_eq_sum_range, Nat.range_succ_eq_Icc_zero,
        ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le n), Finset.sum_insert (by simp)]; simp
    have hθ : ∑ k ∈ Finset.Icc 1 n, primeLogCoeffReal K S (fun _ ↦ 1) k = primeTheta K Sᶜ n := by
      have h0 := sum_Icc_primeLogCoeffReal S (fun _ ↦ 1) n; rw [Nat.floor_natCast] at h0
      rw [h0, primeTheta_apply, primeSummatory_apply]
      exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]
    have hsplit : primeTheta K Set.univ n = primeTheta K S n + primeTheta K Sᶜ n := by
      rw [← primeTheta_union disjoint_compl_right, Set.union_compl_self]
    have hdiff : primePsi K Set.univ n - primeTheta K Set.univ n = higherPrimePowerTheta K n := by
      rw [primePsi_sub_primeTheta, higherPrimePowerTheta_apply]; congr 1; ext A; simp
    rw [hnorm, Finset.sum_sub_distrib, hψ, hθ]; linarith
  have hlog : (fun x : ℝ ↦ Real.sqrt x * Real.log x ^ 2) =O[atTop]
      fun x : ℝ ↦ x ^ (3 / 4 : ℝ) := by
    have h1 : (fun x : ℝ ↦ Real.log x ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (1 / 4 : ℝ) :=
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).congr'
        (Eventually.of_forall fun x ↦ by dsimp only; exact Real.rpow_two (Real.log x))
        EventuallyEq.rfl
    refine ((Asymptotics.isBigO_refl (fun x : ℝ ↦ Real.sqrt x) atTop).mul_isLittleO
      h1).isBigO.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  have hbig1 : (fun n : ℕ ↦ higherPrimePowerTheta K n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) :=
    ((higherPrimePowerTheta_isBigO K).trans hlog).comp_tendsto tendsto_natCast_atTop_atTop
  have hbig2 : (fun n : ℕ ↦ primeTheta K S n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound
      (∑ 𝔭 ∈ hS.toFinset, Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hθle : primeTheta K S n ≤ ∑ 𝔭 ∈ hS.toFinset, Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
      rw [primeTheta_apply]
      calc ∑ 𝔭 ∈ primesLE K n, S.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) 𝔭
          = ∑ 𝔭 ∈ (primesLE K n).filter (· ∈ hS.toFinset),
              Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ S <;> simp [h𝔭]
        _ ≤ ∑ 𝔭 ∈ hS.toFinset, Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun 𝔭 h𝔭 ↦ (Finset.mem_filter.mp h𝔭).2)
              fun 𝔭 _ _ ↦ log_absNorm_asIdeal_nonneg 𝔭
    rw [Real.norm_of_nonneg (primeTheta_nonneg S _), Real.norm_of_nonneg (by positivity)]
    exact hθle.trans (le_mul_of_one_le_right
      (Finset.sum_nonneg fun 𝔭 _ ↦ log_absNorm_asIdeal_nonneg 𝔭)
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)))
  exact LSeriesSummable_of_sum_norm_bigO
    ((hbig1.add hbig2).congr' (Eventually.of_forall fun n ↦ (hsum_d n).symm) EventuallyEq.rfl)
    (by norm_num) (by norm_num)

/-- Boundedness of `φ` on good primes gives absolute convergence of `LSeries (primeLogCoeff K S φ)`
throughout `Re s > 1`. -/
theorem lSeriesSummable_primeLogCoeff_of_bounded {S : Set (HeightOneSpectrum (𝓞 K))}
    {φ : HeightOneSpectrum (𝓞 K) → ℂ} {C : ℝ} (hφ : ∀ 𝔭 ∉ S, ‖φ 𝔭‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (primeLogCoeff K S φ) s := by
  have hvm := (LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hs).LSeriesSummable
  refine ((summable_norm_iff.mpr hvm).mul_left (max C 0)).of_norm_bounded fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (primeVonMangoldtCoeff_nonneg Set.univ n),
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖primeLogCoeff K S φ n‖
        ≤ max C 0 * primeLogCoeffReal K S (fun _ ↦ 1) n := by
          refine (norm_sum_le _ _).trans ?_
          rw [primeLogCoeffReal, Finset.mul_sum]
          refine Finset.sum_le_sum fun 𝔭 _ ↦ ?_
          by_cases h𝔭 : 𝔭 ∈ Sᶜ
          · rw [Set.indicator_of_mem h𝔭, Set.indicator_of_mem h𝔭, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (log_absNorm_asIdeal_nonneg 𝔭), one_mul]
            exact mul_le_mul_of_nonneg_right ((hφ 𝔭 h𝔭).trans (le_max_left C 0))
              (log_absNorm_asIdeal_nonneg 𝔭)
          · simp [h𝔭]
      _ ≤ max C 0 * primeVonMangoldtCoeff K Set.univ n :=
          mul_le_mul_of_nonneg_left (primeLogCoeffReal_one_le_primeVonMangoldtCoeff S n)
            (le_max_right C 0)

private lemma lSeriesHasSum_star {a : ℕ → ℂ} {s w : ℂ} (h : LSeriesHasSum a (star s) w) :
    LSeriesHasSum (fun n ↦ star (a n)) s (star w) := by
  have hstar : HasSum (fun n ↦ star (LSeries.term a (star s) n)) (star w) :=
    h.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  refine hstar.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, star_div₀]
    congr 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
      RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    simp

private lemma tendsto_primeAvg_zero_of_continuousOn_primeLogLSeries_real
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {ψ : HeightOneSpectrum (𝓞 K) → ℝ} {C : ℝ} (hψ : ∀ 𝔭 ∉ S, |ψ 𝔭| ≤ C)
    {G : ℂ → ℂ} (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (hsum : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (primeLogCoeff K S (fun 𝔭 ↦ (ψ 𝔭 : ℂ))) s (G s)) :
    Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ (ψ 𝔭 : ℂ)) t) atTop (𝓝 0) := by
  let d : ℕ → ℂ := fun n ↦
    ((primeVonMangoldtCoeff K Set.univ n - primeLogCoeffReal K S (fun _ ↦ 1) n : ℝ) : ℂ)
  have hd : LSeriesSummable d 1 := lSeriesSummable_vonMangoldt_sub_primeLogCoeff_one hS
  let B := LFunctions.primeIdealVonMangoldtBoundary K
  let F_B : ℂ → ℂ := fun s ↦ if hs : 1 < s.re then B.series ⟨s, hs⟩ else 0
  let R_B : ℂ → ℂ := fun s ↦ if hs : 1 ≤ s.re then B.remainder ⟨s, hs⟩ else 0
  have hR_B : ContinuousOn R_B {s : ℂ | 1 ≤ s.re} :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      B.continuous_remainder.congr fun s ↦ by simp [R_B, s.property]
  let a : ℕ → ℝ := fun n ↦ C * primeLogCoeffReal K S (fun _ ↦ 1) n + primeLogCoeffReal K S ψ n
  have ha_nonneg : ∀ᶠ n in atTop, 0 ≤ a n := Eventually.of_forall fun n ↦ by
    dsimp [a, primeLogCoeffReal]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun 𝔭 _ ↦ ?_
    by_cases h𝔭 : 𝔭 ∈ Sᶜ
    · rw [Set.indicator_of_mem h𝔭, Set.indicator_of_mem h𝔭, one_mul]
      have hle : -C ≤ ψ 𝔭 := (abs_le.mp (hψ 𝔭 h𝔭)).1
      nlinarith [log_absNorm_asIdeal_nonneg 𝔭]
    · simp [h𝔭]
  let F : ℂ → ℂ := fun s ↦ (C : ℂ) * (F_B s - LSeries d s) + G s
  let H : ℂ → ℂ := fun s ↦ (C : ℂ) * (R_B s - LSeries d s) + G s
  have hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s) := fun s hs ↦ by
    have hvm : LSeriesHasSum (fun n ↦ (primeVonMangoldtCoeff K Set.univ n : ℂ)) s (F_B s) := by
      simpa [F_B, hs] using B.hasSum ⟨s, hs⟩
    have hds : LSeriesHasSum d s (LSeries d s) :=
      (hd.of_re_le_re (by simpa using hs.le)).LSeriesHasSum
    have h1 : HasSum (LSeries.term (fun n ↦ (primeLogCoeffReal K S (fun _ ↦ 1) n : ℂ)) s)
        (F_B s - LSeries d s) := (HasSum.sub hvm hds).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, d, Complex.ofReal_sub, sub_div, sub_sub_cancel]
    have h2 : HasSum (LSeries.term (fun n ↦ (primeLogCoeffReal K S ψ n : ℂ)) s) (G s) :=
      (hsum s hs).congr_fun fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [LSeries.term_of_ne_zero hn, ofReal_primeLogCoeffReal]
    exact (HasSum.add (h1.mul_left (C : ℂ)) h2).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, a, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hH : ContinuousOn H {s : ℂ | 1 ≤ s.re} :=
    (continuousOn_const.mul
      (hR_B.sub (hd.continuousOn_LSeries.mono fun s hs ↦ by simpa using hs))).add hG
  have hHF : ∀ s : ℂ, 1 < s.re → H s = F s - (C : ℂ) / (s - 1) := fun s hs ↦ by
    have hrem : R_B s = F_B s - 1 / (s - 1) := by
      simpa [R_B, F_B, hs, hs.le] using B.remainder_eq ⟨s, hs⟩
    dsimp [H, F]; rw [hrem]; ring
  have hWI := LSeries.wienerIkehara_of_eventually_nonneg ha_nonneg hF hH hHF
  let A : ℝ → ℝ := fun x ↦
    primeSummatory K (Sᶜ.indicator fun 𝔭 ↦ ψ 𝔭 * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) x
  have hθ_compl : Tendsto (fun x : ℝ ↦ x⁻¹ * primeTheta K Sᶜ x) atTop (𝓝 1) := by
    have hsub : (fun x : ℝ ↦ primeTheta K Sᶜ x - 1 * x) =o[atTop] id := by
      refine (((primeIdealTheorem K).2.1.isLittleO.congr_left fun _ ↦ rfl).sub
        (primeTheta_isLittleO_of_finite hS)).congr_left fun x ↦ ?_
      have hsplit : primeTheta K Set.univ x = primeTheta K S x + primeTheta K Sᶜ x := by
        rw [← primeTheta_union disjoint_compl_right, Set.union_compl_self]
      simp only [Pi.sub_apply]; linarith
    exact ((Asymptotics.isLittleO_sub_mul_iff_tendsto_div (eventually_ne_atTop 0)).mp hsub).congr
      fun x ↦ div_eq_inv_mul _ _
  have hA_tendsto : Tendsto (fun x : ℝ ↦ x⁻¹ * A x) atTop (𝓝 0) := by
    have hsum_eq (x : ℝ) : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n = C * primeTheta K Sᶜ x + A x := by
      simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_primeLogCoeffReal]
      congr 2; rw [primeTheta_apply, primeSummatory_apply]
      exact Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]
    have hWI' : Tendsto (fun x : ℝ ↦ C * (x⁻¹ * primeTheta K Sᶜ x) + x⁻¹ * A x) atTop (𝓝 C) :=
      hWI.congr fun x ↦ by rw [hsum_eq x]; ring
    simpa using hWI'.sub (hθ_compl.const_mul C)
  have hA_o : A =o[atTop] id :=
    (Asymptotics.isLittleO_iff_tendsto'
      ((eventually_ne_atTop (0 : ℝ)).mono fun _ hx h0 ↦ (hx h0).elim)).mpr
      (hA_tendsto.congr fun x ↦ (div_eq_inv_mul _ _).symm)
  have hA_int (x : ℝ) (hx : 2 ≤ x) : IntervalIntegrable A volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      ((integrableOn_mul_summatory (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) _
        (integrableOn_const (by simp))).congr_fun (fun _ _ ↦ one_mul _) measurableSet_Icc)
  have hsumψ_o : primeSummatory K (Sᶜ.indicator ψ) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
    have hbdry : (fun x : ℝ ↦ A x / Real.log x) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
      simpa [div_eq_mul_inv] using
        hA_o.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)
    refine (hbdry.add (Real.isLittleO_integral_div_mul_log_sq hA_int hA_o.isBigO)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have habel := primeSummatory_div_log_eq_div_log_add_integral K
      (Sᶜ.indicator fun 𝔭 ↦ ψ 𝔭 * Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ)) x
    rw [← intervalIntegral.integral_of_le hx] at habel
    rw [← habel]; congr 1; funext 𝔭
    by_cases h𝔭 : 𝔭 ∈ Sᶜ
    · rw [Set.indicator_of_mem h𝔭, Set.indicator_of_mem h𝔭,
        mul_div_cancel_right₀ _ (log_absNorm_asIdeal_pos 𝔭).ne']
    · simp [h𝔭]
  have hcnt_equiv : primeCount K Sᶜ ~[atTop] fun x : ℝ ↦ x / Real.log x := by
    have hS_o : primeCount K S =o[atTop] fun x : ℝ ↦ x / Real.log x :=
      (Real.isLittleO_const_div_log (S.ncard : ℝ)).congr'
        ((eventually_primeCount_eq_card (K := K) hS).mono fun _ h ↦ h.symm) EventuallyEq.rfl
    refine ((primeCount_univ_isEquivalent_div_log K).isLittleO.sub hS_o).congr_left fun x ↦ ?_
    have hsplit : primeCount K Set.univ x = primeCount K S x + primeCount K Sᶜ x := by
      rw [← primeCount_union disjoint_compl_right, Set.union_compl_self]
    simp only [Pi.sub_apply]; linarith
  have hreal_tendsto : Tendsto (fun t : ℝ ↦
      (primeCount K Sᶜ t)⁻¹ * primeSummatory K (Sᶜ.indicator ψ) t) atTop (𝓝 0) := by
    have h2 := (Asymptotics.isEquivalent_iff_tendsto_one
      ((tendsto_primeCount_compl_atTop hS).eventually_ne_atTop 0)).mp hcnt_equiv.symm
    have hmul : Tendsto (fun t : ℝ ↦ primeSummatory K (Sᶜ.indicator ψ) t / (t / Real.log t) *
        ((t / Real.log t) / primeCount K Sᶜ t)) atTop (𝓝 0) := by
      simpa only [Pi.div_apply, zero_mul] using hsumψ_o.tendsto_div_nhds_zero.mul h2
    exact hmul.congr' <| Real.tendsto_div_log_atTop.eventually_ne_atTop 0 |>.mono fun t ht ↦ by
      rw [div_mul_div_cancel₀ ht, div_eq_inv_mul]
  refine ((Complex.continuous_ofReal.tendsto 0).comp hreal_tendsto).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [primeAvg_def, Complex.ofReal_mul, Complex.ofReal_inv, primeSummatory_apply,
    Complex.ofReal_sum]
  exact congrArg _ <| Finset.sum_congr rfl fun 𝔭 _ ↦ by by_cases h𝔭 : 𝔭 ∈ Sᶜ <;> simp [h𝔭]

/-- **Tauberian Prime Average Theorem.** If `S` is finite, `φ` is bounded on good primes, and the
prime logarithmic Dirichlet series `LSeries (primeLogCoeff K S φ)` extends continuously to
`{s : ℂ | 1 ≤ s.re}`, then `primeAvg K S φ t → 0` as `t → ∞`. -/
theorem tendsto_primeAvg_zero_of_continuousOn_primeLogLSeries
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {φ : HeightOneSpectrum (𝓞 K) → ℂ} (hφ : ∃ C : ℝ, ∀ 𝔭 ∉ S, ‖φ 𝔭‖ ≤ C)
    {G : ℂ → ℂ} (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (primeLogCoeff K S φ) s (G s)) :
    Tendsto (fun t : ℝ ↦ primeAvg K S φ t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hφ
  have hconj_cont : ContinuousOn (fun s : ℂ ↦ star (G (star s))) {s : ℂ | 1 ≤ s.re} :=
    continuous_star.comp_continuousOn
      (hG.comp continuous_star.continuousOn fun s hs ↦ by simpa [Set.mem_ofPred_eq] using hs)
  have hconj_sum : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (primeLogCoeff K S (fun 𝔭 ↦ star (φ 𝔭))) s (star (G (star s))) :=
    fun s hs ↦ (lSeriesHasSum_star (hsum (star s) (by simpa using hs))).congr_fun fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, star_primeLogCoeff]
  have hlin (c₁ c₂ : ℂ) (ψ : HeightOneSpectrum (𝓞 K) → ℝ)
      (hψb : ∀ 𝔭 ∉ S, |ψ 𝔭| ≤ max C 0)
      (hψeq : ∀ 𝔭, c₁ * φ 𝔭 + c₂ * star (φ 𝔭) = (ψ 𝔭 : ℂ)) :
      Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ (ψ 𝔭 : ℂ)) t) atTop (𝓝 0) := by
    refine tendsto_primeAvg_zero_of_continuousOn_primeLogLSeries_real hS hψb
      (G := fun s ↦ c₁ * G s + c₂ * star (G (star s)))
      ((continuousOn_const.mul hG).add (continuousOn_const.mul hconj_cont)) fun s hs ↦ ?_
    refine (HasSum.add ((hsum s hs).mul_left c₁) ((hconj_sum s hs).mul_left c₂)).congr_fun
      fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]
      have hcoeff : c₁ * primeLogCoeff K S φ n + c₂ * primeLogCoeff K S (fun 𝔭 ↦ star (φ 𝔭)) n =
          primeLogCoeff K S (fun 𝔭 ↦ (ψ 𝔭 : ℂ)) n := by
        rw [← primeLogCoeff_smul, ← primeLogCoeff_smul, ← primeLogCoeff_add]
        congr 1; funext 𝔭; exact hψeq 𝔭
      rw [← hcoeff]; ring
  have hre := hlin (2 : ℂ)⁻¹ (2 : ℂ)⁻¹ (fun 𝔭 ↦ (φ 𝔭).re)
    (fun 𝔭 h𝔭 ↦ (Complex.abs_re_le_norm (φ 𝔭)).trans ((hC 𝔭 h𝔭).trans (le_max_left C 0)))
    fun 𝔭 ↦ by
      rw [← mul_add, RCLike.star_def, Complex.add_conj]; push_cast; ring
  have him := hlin (-(Complex.I / 2)) (Complex.I / 2) (fun 𝔭 ↦ (φ 𝔭).im)
    (fun 𝔭 h𝔭 ↦ (Complex.abs_im_le_norm (φ 𝔭)).trans ((hC 𝔭 h𝔭).trans (le_max_left C 0)))
    fun 𝔭 ↦ by
      have hsub : -(Complex.I / 2) * φ 𝔭 + Complex.I / 2 * star (φ 𝔭) =
          -(Complex.I / 2) * (φ 𝔭 - (starRingEnd ℂ) (φ 𝔭)) := by rw [RCLike.star_def]; ring
      rw [hsub, Complex.sub_conj]; push_cast
      linear_combination -((φ 𝔭).im : ℂ) * Complex.I_mul_I
  have hcomb : Tendsto (fun t : ℝ ↦ primeAvg K S (fun 𝔭 ↦ ((φ 𝔭).re : ℂ)) t +
      Complex.I * primeAvg K S (fun 𝔭 ↦ ((φ 𝔭).im : ℂ)) t) atTop (𝓝 0) := by
    simpa using hre.add (him.const_mul Complex.I)
  refine hcomb.congr fun t ↦ ?_
  rw [← primeAvg_smul, ← primeAvg_add]; congr 1; funext 𝔭
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]

/-! ### Higher prime-power tail convergence (`k ≥ 2`) -/

variable (K)

/-- The `k ≥ 2` higher prime-power tail `∑_{𝔭, k ≥ 2} a_k(𝔭) log N(𝔭) / N(𝔭)^{k s}`. -/
noncomputable def primePowerTail (a : ℕ → HeightOneSpectrum (𝓞 K) → ℂ) (s : ℂ) : ℂ :=
  ∑' p : HeightOneSpectrum (𝓞 K) × ℕ,
    a (p.2 + 2) p.1 * (Real.log (Ideal.absNorm p.1.asIdeal : ℝ) : ℂ) /
      (Ideal.absNorm p.1.asIdeal : ℂ) ^ (((p.2 + 2 : ℕ) : ℂ) * s)

/-- Definitional unfolding of `PaperLib.SatoTate.primePowerTail`. -/
theorem primePowerTail_def (a : ℕ → HeightOneSpectrum (𝓞 K) → ℂ) (s : ℂ) :
    primePowerTail K a s =
      ∑' p : HeightOneSpectrum (𝓞 K) × ℕ,
        a (p.2 + 2) p.1 * (Real.log (Ideal.absNorm p.1.asIdeal : ℝ) : ℂ) /
          (Ideal.absNorm p.1.asIdeal : ℂ) ^ (((p.2 + 2 : ℕ) : ℂ) * s) := (rfl)

variable {K}

private lemma summable_primePowerTail_majorant :
    Summable fun p : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm p.1.asIdeal : ℝ) / (Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 2) := by
  refine (summable_prod_of_nonneg fun p ↦
    div_nonneg (log_absNorm_asIdeal_nonneg p.1) (by positivity)).mpr ⟨fun 𝔭 ↦ ?_, ?_⟩
  · have hq : (2 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := two_le_absNorm_asIdeal_real 𝔭
    refine ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal))).mul_left
      (Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) * ((Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹) ^ 2)).congr
      fun k ↦ by rw [div_eq_mul_inv, pow_add, mul_inv, ← inv_pow, ← inv_pow]; ring
  · refine ((summable_absNorm_rpow_primes_of_one_lt (K := K) (s := 3 / 2)
      (by norm_num)).mul_left 4).of_nonneg_of_le (fun 𝔭 ↦ tsum_nonneg fun k ↦
        div_nonneg (log_absNorm_asIdeal_nonneg 𝔭) (by positivity)) fun 𝔭 ↦ ?_
    set q : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ)
    have hq2 : 2 ≤ q := two_le_absNorm_asIdeal_real 𝔭
    have hq0 : 0 < q := by linarith
    have htsum : ∑' k : ℕ, Real.log q / q ^ (k + 2) = Real.log q * (q⁻¹) ^ 2 * (1 - q⁻¹)⁻¹ := by
      have heq : (fun k : ℕ ↦ Real.log q / q ^ (k + 2)) =
          fun k : ℕ ↦ (Real.log q * (q⁻¹) ^ 2) * (q⁻¹) ^ k := funext fun k ↦ by
        rw [div_eq_mul_inv, pow_add, mul_inv, ← inv_pow, ← inv_pow]; ring
      rw [heq, tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))]
    have hlog_le : Real.log q ≤ 2 * Real.sqrt q := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)
      rw [Real.log_sqrt hq0.le] at h1; linarith
    have hqinv : q⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hq2
    have h1sub : (1 - q⁻¹)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    have hrpow : Real.sqrt q * (q⁻¹) ^ 2 = q ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le,
        ← Real.rpow_add hq0]; norm_num
    rw [htsum]
    calc Real.log q * (q⁻¹) ^ 2 * (1 - q⁻¹)⁻¹
        ≤ (2 * Real.sqrt q * (q⁻¹) ^ 2) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlog_le (by positivity)) h1sub
            (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = 4 * q ^ (-(3 / 2 : ℝ)) := by rw [← hrpow]; ring

/-- **Absolute convergence and continuity of the higher prime-power tail on `Re s ≥ 1`.** For any
uniformly bounded family of prime-power coefficients `a`, the `k ≥ 2` tail converges absolutely and
uniformly on `{s : ℂ | 1 ≤ s.re}` and defines a continuous function there. -/
theorem continuousOn_primePowerTail {a : ℕ → HeightOneSpectrum (𝓞 K) → ℂ} {C : ℝ}
    (ha : ∀ k 𝔭, ‖a k 𝔭‖ ≤ C) : ContinuousOn (primePowerTail K a) {s : ℂ | 1 ≤ s.re} := by
  refine continuousOn_tsum (u := fun p : HeightOneSpectrum (𝓞 K) × ℕ ↦
      max C 0 * (Real.log (Ideal.absNorm p.1.asIdeal : ℝ) /
        (Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 2)))
    (fun p ↦ ?_) (summable_primePowerTail_majorant.mul_left (max C 0)) fun p s hs ↦ ?_
  · have hq0 : (Ideal.absNorm p.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by linarith [NumberField.HeightOneSpectrum.one_lt_absNorm p.1])
    exact continuousOn_const.div
      ((continuous_const.mul continuous_id).const_cpow (Or.inl hq0)).continuousOn
      fun _ _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  · have hq2 : (2 : ℝ) ≤ Ideal.absNorm p.1.asIdeal := two_le_absNorm_asIdeal_real p.1
    have hden : (Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 2) ≤
        ‖(Ideal.absNorm p.1.asIdeal : ℂ) ^ (((p.2 + 2 : ℕ) : ℂ) * s)‖ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) <| by
        have hs1 : 1 ≤ s.re := hs
        have hre : (((p.2 + 2 : ℕ) : ℂ) * s).re = (p.2 + 2 : ℕ) * s.re := by simp
        rw [hre]; nlinarith [show (0 : ℝ) ≤ (p.2 + 2 : ℕ) by positivity]
    rw [norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (log_absNorm_asIdeal_nonneg p.1), mul_div_assoc']
    exact div_le_div₀ (mul_nonneg (le_max_right C 0) (log_absNorm_asIdeal_nonneg p.1))
      (mul_le_mul_of_nonneg_right ((ha (p.2 + 2) p.1).trans (le_max_left C 0))
        (log_absNorm_asIdeal_nonneg p.1))
      (by positivity) hden

/-- The `1 / k`-weighted variant of `continuousOn_primePowerTail`. -/
theorem continuousOn_primePowerTail_div {a : ℕ → HeightOneSpectrum (𝓞 K) → ℂ} {C : ℝ}
    (ha : ∀ k 𝔭, ‖a k 𝔭‖ ≤ C) :
    ContinuousOn (fun s : ℂ ↦
      ∑' p : HeightOneSpectrum (𝓞 K) × ℕ,
        a (p.2 + 2) p.1 * (Real.log (Ideal.absNorm p.1.asIdeal : ℝ) : ℂ) /
          (((p.2 + 2 : ℕ) : ℂ) *
            (Ideal.absNorm p.1.asIdeal : ℂ) ^ (((p.2 + 2 : ℕ) : ℂ) * s)))
      {s : ℂ | 1 ≤ s.re} := by
  have hcont := continuousOn_primePowerTail (K := K) (C := max C 0)
    (a := fun k 𝔭 ↦ if k = 0 then 0 else a k 𝔭 / (k : ℂ)) fun k 𝔭 ↦ by
      split_ifs with hk
      · simp
      · rw [norm_div, Complex.norm_natCast]
        exact (div_le_self (norm_nonneg _)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)).trans
          ((ha k 𝔭).trans (le_max_left C 0))
  refine hcont.congr fun s _ ↦ ?_
  rw [primePowerTail_def]
  exact tsum_congr fun p ↦ by
    have hp : p.2 + 2 ≠ 0 := Nat.succ_ne_zero _
    simp only [hp, ↓reduceIte]; ring

/-! ### Serre's equidistribution criterion -/

section SerreCriterion

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Serre's Equidistribution Criterion (prime logarithmic series form).** If `S` is finite and
for every nontrivial irreducible model `m` the prime logarithmic Dirichlet series
`LSeries (primeLogCoeff K S (χ_m ∘ x))` extends continuously to `{s : ℂ | 1 ≤ s.re}`, then `x` is
Haar equidistributed in `G`. -/
theorem isPrimeEquidistributed_of_forall_irrep_primeLogLSeries_continuousOn
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : HeightOneSpectrum (𝓞 K) → G}
    (hcont : ∀ m : IrrepModel ℂ G,
      (∫ g : G, ContRepresentation.character m.rep m.continuous_rep g ∂haarProb G) = 0 →
      ∃ G_m : ℂ → ℂ, ContinuousOn G_m {s : ℂ | 1 ≤ s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          LSeriesHasSum
            (primeLogCoeff K S (fun 𝔭 ↦ ContRepresentation.character m.rep m.continuous_rep (x 𝔭)))
            s (G_m s)) :
    IsPrimeEquidistributed K S x :=
  (isPrimeEquidistributed_iff_forall_irrepModel hS).mpr fun m hm ↦ by
    obtain ⟨G_m, hG_m, hsum_m⟩ := hcont m hm
    exact tendsto_primeAvg_zero_of_continuousOn_primeLogLSeries hS
      ⟨‖ContRepresentation.character m.rep m.continuous_rep‖,
        fun 𝔭 _ ↦ (ContRepresentation.character m.rep m.continuous_rep).norm_coe_le_norm (x 𝔭)⟩
      hG_m hsum_m

/-- **Serre's Equidistribution Criterion (logarithmic derivative form).** If for every nontrivial
irreducible model `m`, the sum of the prime logarithmic Dirichlet series and a bounded `k ≥ 2`
prime-power tail extends continuously to `{s : ℂ | 1 ≤ s.re}`, then `x` is Haar equidistributed
in `G`. -/
theorem isPrimeEquidistributed_of_forall_irrep_logDeriv_continuousOn
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {x : HeightOneSpectrum (𝓞 K) → G}
    (hcont : ∀ m : IrrepModel ℂ G,
      (∫ g : G, ContRepresentation.character m.rep m.continuous_rep g ∂haarProb G) = 0 →
      ∃ (a : ℕ → HeightOneSpectrum (𝓞 K) → ℂ) (C : ℝ) (F : ℂ → ℂ),
        (∀ k 𝔭, ‖a k 𝔭‖ ≤ C) ∧ ContinuousOn F {s : ℂ | 1 ≤ s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          F s = LSeries (primeLogCoeff K S
              (fun 𝔭 ↦ ContRepresentation.character m.rep m.continuous_rep (x 𝔭))) s +
            primePowerTail K a s) :
    IsPrimeEquidistributed K S x :=
  isPrimeEquidistributed_of_forall_irrep_primeLogLSeries_continuousOn hS fun m hm ↦ by
    obtain ⟨a, C, F, ha, hF, hFeq⟩ := hcont m hm
    refine ⟨fun s ↦ F s - primePowerTail K a s, hF.sub (continuousOn_primePowerTail ha),
      fun s hs ↦ ?_⟩
    have hL := lSeriesSummable_primeLogCoeff_of_bounded
      (S := S) (φ := fun 𝔭 ↦ ContRepresentation.character m.rep m.continuous_rep (x 𝔭))
      (C := ‖ContRepresentation.character m.rep m.continuous_rep‖)
      (fun 𝔭 _ ↦ (ContRepresentation.character m.rep m.continuous_rep).norm_coe_le_norm (x 𝔭)) hs
    dsimp only; rw [hFeq s hs, add_sub_cancel_right]; exact hL.LSeriesHasSum

end SerreCriterion

end TauberianBridge

/-! ### Chebotarev equidistribution and domain-authentic `[Nontrivial]` witnesses -/

section ChebotarevWitness

open NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The Artin conjugacy class `Frob_𝔭 ∈ ConjClasses Gal(L/K)` for unramified primes `𝔭`, extended
by `1` on the finitely many ramified primes. -/
noncomputable def artinClass (𝔭 : HeightOneSpectrum (𝓞 K)) : ConjClasses (L ≃ₐ[K] L) := by
  classical
  exact if h : 𝔭 ∉ ramifiedPrimes K L then
    NumberField.artinSymbol 𝔭.asIdeal fun Q _ _ ↦
      (not_not.mp ((mem_ramifiedPrimes_iff 𝔭).not.mp h)) Q
  else 1

/-- An unramified prime has Artin class `C` iff it belongs to `frobeniusPrimeSet K L C`. -/
theorem artinClass_eq_iff_mem_frobeniusPrimeSet {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : 𝔭 ∉ ramifiedPrimes K L) (C : ConjClasses (L ≃ₐ[K] L)) :
    artinClass K L 𝔭 = C ↔ 𝔭 ∈ frobeniusPrimeSet K L C := by
  classical
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    (not_not.mp ((mem_ramifiedPrimes_iff 𝔭).not.mp h𝔭)) Q
  rw [artinClass, dite_eq_left h𝔭, mem_frobeniusPrimeSet_iff_artinSymbol_eq hur C]

/-- **Chebotarev Equidistribution.** For any finite Galois extension `L / K` of number fields, the
Artin conjugacy classes `𝔭 ↦ Frob_𝔭` are Haar equidistributed in `Gal(L/K)` outside the finite set
of ramified primes. -/
theorem isConjEquidistributed_artinClass
    [TopologicalSpace (L ≃ₐ[K] L)] [DiscreteTopology (L ≃ₐ[K] L)]
    [MeasurableSpace (L ≃ₐ[K] L)] [BorelSpace (L ≃ₐ[K] L)] :
    IsConjEquidistributed K (↑(ramifiedPrimes K L)) (artinClass K L) := by
  classical
  have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have : Fintype (ConjClasses (L ≃ₐ[K] L)) := Fintype.ofFinite _
  set S : Set (HeightOneSpectrum (𝓞 K)) := ↑(ramifiedPrimes K L)
  have hS : S.Finite := (ramifiedPrimes K L).finite_toSet
  intro f hf
  have hsum_t (t : ℝ) :
      ∑ 𝔭 ∈ primesLE K t,
          Sᶜ.indicator (fun 𝔭 ↦ IsClassFunction.conjLift hf (artinClass K L 𝔭)) 𝔭 =
        ∑ C : ConjClasses (L ≃ₐ[K] L),
          IsClassFunction.conjLift hf C *
            ((primeCount K (frobeniusPrimeSet K L C) t : ℝ) : ℂ) := by
    have hpt (𝔭 : HeightOneSpectrum (𝓞 K)) :
        Sᶜ.indicator (fun 𝔭 ↦ IsClassFunction.conjLift hf (artinClass K L 𝔭)) 𝔭 =
          ∑ C : ConjClasses (L ≃ₐ[K] L), IsClassFunction.conjLift hf C *
            (((frobeniusPrimeSet K L C).indicator
              (1 : HeightOneSpectrum (𝓞 K) → ℝ) 𝔭 : ℝ) : ℂ) := by
      by_cases h𝔭 : 𝔭 ∈ ramifiedPrimes K L
      · have hnotS : 𝔭 ∉ Sᶜ := by simp [S, h𝔭]
        rw [Set.indicator_of_notMem hnotS]
        exact (Finset.sum_eq_zero fun C _ ↦ by
          simp [Set.indicator_of_notMem fun hm ↦
            hnotS (frobeniusPrimeSet_subset_compl_ramifiedPrimes C hm)]).symm
      · rw [Set.indicator_of_mem (by simp [S, h𝔭] : 𝔭 ∈ Sᶜ),
          Finset.sum_eq_single (artinClass K L 𝔭)]
        · simp [Set.indicator_of_mem ((artinClass_eq_iff_mem_frobeniusPrimeSet K L h𝔭 _).mp rfl)]
        · intro C _ hne
          simp [Set.indicator_of_notMem fun hm ↦
            hne ((artinClass_eq_iff_mem_frobeniusPrimeSet K L h𝔭 C).mpr hm).symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    calc ∑ 𝔭 ∈ primesLE K t,
            Sᶜ.indicator (fun 𝔭 ↦ IsClassFunction.conjLift hf (artinClass K L 𝔭)) 𝔭
        = ∑ 𝔭 ∈ primesLE K t, ∑ C : ConjClasses (L ≃ₐ[K] L), IsClassFunction.conjLift hf C *
            (((frobeniusPrimeSet K L C).indicator
              (1 : HeightOneSpectrum (𝓞 K) → ℝ) 𝔭 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun 𝔭 _ ↦ hpt 𝔭
      _ = ∑ C : ConjClasses (L ≃ₐ[K] L), ∑ 𝔭 ∈ primesLE K t, IsClassFunction.conjLift hf C *
            (((frobeniusPrimeSet K L C).indicator
              (1 : HeightOneSpectrum (𝓞 K) → ℝ) 𝔭 : ℝ) : ℂ) := Finset.sum_comm
      _ = ∑ C : ConjClasses (L ≃ₐ[K] L),
            IsClassFunction.conjLift hf C *
              ((primeCount K (frobeniusPrimeSet K L C) t : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun C _ ↦ by
            rw [← Finset.mul_sum, primeCount_apply, Complex.ofReal_sum]
  have hS_ratio :
      Tendsto (fun t : ℝ ↦ primeCount K Set.univ t / primeCount K Sᶜ t) atTop (𝓝 1) := by
    have hcompl := (NumberField.Set.hasNaturalDensity_of_finite (K := K) hS).compl
    rw [sub_zero, NumberField.Set.hasNaturalDensity_def] at hcompl
    have hinv := hcompl.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun t ↦ inv_div _ _
  have hterm (C : ConjClasses (L ≃ₐ[K] L)) :
      Tendsto (fun t : ℝ ↦ ((primeCount K Sᶜ t : ℝ) : ℂ)⁻¹ *
          (IsClassFunction.conjLift hf C *
            ((primeCount K (frobeniusPrimeSet K L C) t : ℝ) : ℂ))) atTop
        (𝓝 (IsClassFunction.conjLift hf C *
          (((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) : ℝ) : ℂ))) := by
    have hnat :=
      NumberField.Set.hasNaturalDensity_def.mp (hasNaturalDensity_frobeniusPrimeSet K L C)
    have hreal : Tendsto (fun t : ℝ ↦ primeCount K (frobeniusPrimeSet K L C) t / primeCount K Sᶜ t)
        atTop (𝓝 ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ))) :=
      (by simpa using hnat.mul hS_ratio : Tendsto _ atTop (𝓝 _)).congr' <|
        (tendsto_primeCount_univ_atTop K).eventually_ne_atTop 0 |>.mono fun t ht ↦ by
          field_simp [ht]
    exact (((Complex.continuous_ofReal.tendsto _).comp hreal).const_mul
      (IsClassFunction.conjLift hf C)).congr fun t ↦ by
        simp only [Function.comp_apply, Complex.ofReal_div]; ring
  have hlim_eq :
      ∑ C : ConjClasses (L ≃ₐ[K] L),
        IsClassFunction.conjLift hf C *
          (((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) : ℝ) : ℂ) =
      ∫ g : L ≃ₐ[K] L, f g ∂haarProb (L ≃ₐ[K] L) := by
    rw [integral_haarProb_eq_inv_mul_sum]
    have hfib : ∑ g : L ≃ₐ[K] L, f g =
        ∑ C : ConjClasses (L ≃ₐ[K] L),
          (Nat.card C.carrier : ℂ) * IsClassFunction.conjLift hf C := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      have hcard : ((Finset.univ.filter fun g : L ≃ₐ[K] L ↦ ConjClasses.mk g = C).card : ℂ) =
          (Nat.card C.carrier : ℂ) := by
        congr 1; rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        congr 1; ext g; simp [ConjClasses.mem_carrier_iff_mk_eq]
      calc ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ConjClasses.mk g = C), f g
          = ∑ _ ∈ Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ConjClasses.mk g = C),
              IsClassFunction.conjLift hf C :=
            Finset.sum_congr rfl fun g hg ↦ by
              rw [← (Finset.mem_filter.mp hg).2, IsClassFunction.conjLift_mk]
        _ = (Nat.card C.carrier : ℂ) * IsClassFunction.conjLift hf C := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hfib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ by
      simp only [Complex.ofReal_div, Complex.ofReal_natCast]; ring
  rw [← hlim_eq]
  exact (tendsto_finsetSum Finset.univ fun C _ ↦ hterm C).congr fun t ↦ by
    rw [primeAvg_def, hsum_t t, Finset.mul_sum]

end ChebotarevWitness

section Witnesses

/-- Discrete topology on `Multiplicative (ZMod 2)` for equidistribution witnesses. -/
local instance instTopologicalSpaceMulZModTwo : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

local instance instDiscreteTopologyMulZModTwo : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- Borel measurable space on `Multiplicative (ZMod 2)` for equidistribution witnesses. -/
local instance instMeasurableSpaceMulZModTwo : MeasurableSpace (Multiplicative (ZMod 2)) :=
  borel (Multiplicative (ZMod 2))

local instance instBorelSpaceMulZModTwo : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- Discrete topology on `Gal(ℚ(ζ₃)/ℚ)` for Chebotarev equidistribution witnesses. -/
local instance instTopologicalSpaceGalCycloThree :
    TopologicalSpace (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) := ⊥

local instance instDiscreteTopologyGalCycloThree :
    DiscreteTopology (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) := ⟨rfl⟩

/-- Borel measurable space on `Gal(ℚ(ζ₃)/ℚ)` for Chebotarev equidistribution witnesses. -/
local instance instMeasurableSpaceGalCycloThree :
    MeasurableSpace (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) :=
  borel (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ)

local instance instBorelSpaceGalCycloThree :
    BorelSpace (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) := ⟨rfl⟩

/-- **Domain-authentic `[Nontrivial]` positive witness:** the Artin elements in the order-2 Galois
group `Gal(ℚ(ζ₃)/ℚ)` are Haar equidistributed outside the finite set of ramified primes. -/
theorem exists_isPrimeEquidistributed_nontrivial :
    Nontrivial (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) ∧
      ∃ (S : Set (HeightOneSpectrum (𝓞 ℚ)))
        (x : HeightOneSpectrum (𝓞 ℚ) → (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ)),
        S.Finite ∧ IsPrimeEquidistributed ℚ S x := by
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsGalois ℚ (CyclotomicField 3 ℚ) := IsCyclotomicExtension.isGalois {3} ℚ _
  have hcard : Nat.card (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
        (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 3))]
    decide
  let x : HeightOneSpectrum (𝓞 ℚ) → (CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ) :=
    fun 𝔭 ↦ (artinClass ℚ (CyclotomicField 3 ℚ) 𝔭).exists_rep.choose
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num),
    ↑(NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 3 ℚ)), x,
    (NumberField.Chebotarev.ramifiedPrimes ℚ (CyclotomicField 3 ℚ)).finite_toSet, ?_⟩
  rw [← isConjEquidistributed_mk_iff,
    show (fun 𝔭 ↦ ConjClasses.mk (x 𝔭)) = artinClass ℚ (CyclotomicField 3 ℚ) from
      funext fun 𝔭 ↦ (artinClass ℚ (CyclotomicField 3 ℚ) 𝔭).exists_rep.choose_spec]
  exact isConjEquidistributed_artinClass ℚ (CyclotomicField 3 ℚ)

/-- **Domain-authentic `[Nontrivial]` negative witness:** the constant family `fun _ ↦ 1` in
`Multiplicative (ZMod 2)` is not Haar equidistributed over `ℚ`. -/
theorem not_isPrimeEquidistributed_const_zmodTwo :
    ¬ IsPrimeEquidistributed ℚ (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))
      (fun _ ↦ (1 : Multiplicative (ZMod 2))) := by
  intro heq
  let f : C(Multiplicative (ZMod 2), ℂ) :=
    ⟨fun g ↦ if g = 1 then 1 else 0, continuous_of_discreteTopology⟩
  have h1 : (∫ g : Multiplicative (ZMod 2), f g ∂haarProb (Multiplicative (ZMod 2))) = 1 :=
    tendsto_nhds_unique (heq f (isClassFunction_of_commGroup f))
      (by simpa [f] using primeAvg_const (K := ℚ) Set.finite_empty (1 : ℂ))
  have h2 : (∫ g : Multiplicative (ZMod 2), f g ∂haarProb (Multiplicative (ZMod 2))) =
      (2 : ℂ)⁻¹ := by
    rw [integral_haarProb_eq_inv_mul_sum]
    have hsum : ∑ g : Multiplicative (ZMod 2), f g = 1 := by
      rw [Finset.sum_eq_single (1 : Multiplicative (ZMod 2))]
      · simp [f]
      · intro g _ hg; simp [f, hg]
      · simp
    have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hsum, hcard, mul_one]; norm_num
  rw [h2] at h1; norm_num at h1

end Witnesses

end PaperLib.SatoTate
