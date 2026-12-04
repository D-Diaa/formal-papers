module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SiegelLowerBound
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Orthogonality
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Character-Averaged Explicit Formula and Quadratic Zero Identification on Abelian Extensions

For a finite abelian Galois extension `L / E` of number fields, following J. C. Lagarias and
A. M. Odlyzko (1977), *Effective versions of the Chebotarev density theorem*, in *Algebraic Number
Fields* (Durham Symposium), Academic Press, pp. 409–464, §§6–7, and H. M. Stark (1974), *Some
effective cases of the Brauer–Siegel theorem*, Invent. Math. 23, pp. 135–152, this module
constructs:

1. **Smoothed and Chebyshev Frobenius prime sums** (`\label{def:cfh-lo-abelian-prime-sums}`,
   `\label{lem:cfh-lo-abelian-smoothed-bridge}`):
   `loAbelian_conjClasses_mk_eq_iff`, `loAbelian_norm_monoidHom_eq_one`,
   `loAbelian_norm_inv_monoidHom_eq_one`, `loAbelianDegOnePrimeFinset`,
   `loAbelianFrobeniusPrimeFinset`, `loAbelianFrobeniusSmoothedSum`,
   `loAbelianFrobeniusChebyshevSum`, the bridges `loAbelian_frobeniusSmoothedSum_le_chebyshevSum`
   and `loAbelian_chebyshevSum_le_card_mul_log`, and the concrete rational prime `(2)` witness
   `loAbelian_frobeniusChebyshevSum_rat_two_pos`.
2. **Character-averaged explicit formula and Dedekind zeta zero-sum dominance**
   (`\label{def:cfh-lo-abelian-remainder}`, `\label{prop:cfh-lo-abelian-char-avg}`):
   `loAbelianConductorBound`, `loAbelianCharAvgZeroSum`, `loAbelianExplicitRemainder`,
   `loAbelian_charAvg_pole_eq` (exact main term `1 / [L : E]`),
   `loAbelian_norm_charAvgZeroSum_le`, and `loAbelian_smoothedSum_sub_charAvg_le`.
3. **Unique quadratic character identification of a simple real zero**
   (`\label{thm:cfh-lo-abelian-quadratic-char}`):
   `loAbelian_existsUnique_artinChar_of_simple_real_zero`,
   `loAbelian_quadratic_of_unique_artinChar_real_zero` (`χ₀² = 1` and `χ₀(σ) ∈ {1, -1}`),
   `loAbelian_heckeZeroMult_rat_ofReal_eq_zero`, and
   `loAbelian_nontrivial_quadratic_over_rat_of_simple_real_zero`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField Set Topology
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate ComplexOrder IsMulCommutative NumberField nonZeroDivisors

namespace NumberField.StarkLagarias

/-! ### 1. Algebraic and Ramification Helpers -/

section Helpers

theorem loAbelian_conjClasses_mk_eq_iff {E L : Type}
    [Field E] [Field L] [Algebra E L] [IsAbelianGalois E L]
    (σ τ : L ≃ₐ[E] L) :
    (ConjClasses.mk σ : ConjClasses (L ≃ₐ[E] L)) = ConjClasses.mk τ ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg ConjClasses.mk h⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [← hc, IsMulCommutative.is_comm.comm c σ, mul_inv_cancel_right]

theorem loAbelian_norm_monoidHom_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have h1 : (χ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hn1 : ‖(χ g : ℂ)‖ ^ orderOf g = 1 := by
    rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hn1

theorem loAbelian_norm_inv_monoidHom_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  simpa [map_inv] using loAbelian_norm_monoidHom_eq_one χ g⁻¹

private theorem loAbelian_sum_one_monoidHom_eq_finrank {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L] :
    (∑ _χ : (L ≃ₐ[E] L) →* ℂˣ, (1 : ℝ)) = (Module.finrank E L : ℝ) := by
  classical
  have hexp : Monoid.exponent (L ≃ₐ[E] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have _ : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  have h : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ 1)⁻¹ : ℂˣ) : ℂ) * ((χ 1 : ℂˣ) : ℂ)) =
      if (1 : L ≃ₐ[E] L) = 1 then (Nat.card (L ≃ₐ[E] L) : ℂ) else 0 :=
    CommGroup.sum_inv_mul_monoidHom_apply_eq_ite _ _
  simp only [map_one, inv_one, Units.val_one, mul_one, ↓reduceIte] at h
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.one_re, Complex.natCast_re] at hre
  rw [hre, IsGalois.card_aut_eq_finrank E L]

private theorem loAbelian_rationalPrimeBelow_eq_of_prime_absNorm
    {E : Type} [Field E] [NumberField E] {𝔓 : HeightOneSpectrum (𝓞 E)}
    (hp : (Ideal.absNorm 𝔓.asIdeal).Prime) :
    TauCeti.rationalPrimeBelow 𝔓 = Ideal.absNorm 𝔓.asIdeal := by
  have hnot_hi : 𝔓 ∉ TauCeti.higherDegreePrimes E :=
    mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp (not_not.mpr hp)
  have hf1 : Ideal.inertiaDeg 𝔓.asIdeal ℤ = 1 := by
    have hpos := Ideal.inertiaDeg_pos 𝔓.asIdeal ℤ
    rw [TauCeti.mem_higherDegreePrimes] at hnot_hi
    omega
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hf1, pow_one]

private theorem loAbelian_isUnramifiedAt_of_prime_absNorm_ndvd_discr
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    {𝔓 : HeightOneSpectrum (𝓞 E)}
    (hp : (Ideal.absNorm 𝔓.asIdeal).Prime)
    (hndvd : ¬ (Ideal.absNorm 𝔓.asIdeal ∣ (NumberField.discr L).natAbs))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 E) Q := by
  have hq_eq : TauCeti.rationalPrimeBelow 𝔓 = Ideal.absNorm 𝔓.asIdeal :=
    loAbelian_rationalPrimeBelow_eq_of_prime_absNorm hp
  have hndvdZ : ¬ ((TauCeti.rationalPrimeBelow 𝔓 : ℤ) ∣ NumberField.discr L) := by
    intro hdvd
    have hnat : TauCeti.rationalPrimeBelow 𝔓 ∣ (NumberField.discr L).natAbs :=
      Int.natCast_dvd.mp hdvd
    rw [hq_eq] at hnat
    exact hndvd hnat
  have hur_in : Algebra.IsUnramifiedIn (𝓞 L)
      (Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp (TauCeti.prime_rationalPrimeBelow 𝔓))).mp hndvdZ
  have hQ_under : Q.under ℤ = Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)} := by
    rw [← TauCeti.under_eq_span_rationalPrimeBelow 𝔓, ← Ideal.under_under (B := 𝓞 E) Q,
      Ideal.LiesOver.over (p := 𝔓.asIdeal) (P := Q)]
  have _ : Q.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)}) := ⟨hQ_under.symm⟩
  have _ : Algebra.IsUnramifiedAt ℤ Q :=
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 L) hur_in Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q

private theorem loAbelian_prod_primes_dvd (T : Finset ℕ) {D : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ D) :
    (∏ p ∈ T, p) ∣ D := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact one_dvd D
  | @insert q s hnot ih =>
    have hq : q.Prime ∧ q ∣ D := hT q (Finset.mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime ∧ p ∣ D := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
    have hdvd_s : (∏ p ∈ s, p) ∣ D := ih hs
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hne : q ≠ p := fun heq ↦ hnot (heq ▸ hp)
      exact (Nat.coprime_primes hq.1 (hs p hp).1).mpr hne
    rw [Finset.prod_insert hnot]
    exact hcop.mul_dvd_of_dvd_of_dvd hq.2 hdvd_s

private theorem loAbelian_sum_log_ramified_degOne_le {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ 𝔓 ∈ S, (Ideal.absNorm 𝔓.asIdeal).Prime ∧
      ¬ (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) Q)) :
    ∑ 𝔓 ∈ S, Real.log (Ideal.absNorm 𝔓.asIdeal) ≤
      (Module.finrank ℚ E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  classical
  set D : ℕ := (NumberField.discr L).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  set P_div : Finset ℕ := S.image TauCeti.rationalPrimeBelow
  have hP_prop : ∀ p ∈ P_div, p.Prime ∧ p ∣ D := by
    intro p hp
    obtain ⟨𝔓, h𝔓, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp_norm, hram⟩ := hS 𝔓 h𝔓
    refine ⟨TauCeti.prime_rationalPrimeBelow 𝔓, ?_⟩
    rw [loAbelian_rationalPrimeBelow_eq_of_prime_absNorm hp_norm]
    by_contra hndvd
    exact hram fun Q _ _ ↦ loAbelian_isUnramifiedAt_of_prime_absNorm_ndvd_discr hp_norm hndvd Q
  have hprod_le : ∏ p ∈ P_div, p ≤ D :=
    Nat.le_of_dvd hD_pos (loAbelian_prod_primes_dvd P_div hP_prop)
  have hprod_pos : 0 < ∏ p ∈ P_div, p := Finset.prod_pos fun p hp ↦ (hP_prop p hp).1.pos
  have hsum_log_P : ∑ p ∈ P_div, Real.log (p : ℝ) ≤ Real.log (D : ℝ) := by
    have hne : ∀ p ∈ P_div, (p : ℝ) ≠ 0 :=
      fun p hp ↦ Nat.cast_ne_zero.mpr (hP_prop p hp).1.ne_zero
    rw [← Real.log_prod hne, show (∏ p ∈ P_div, (p : ℝ)) = ((∏ p ∈ P_div, p : ℕ) : ℝ) from
      (Nat.cast_prod _ _).symm]
    exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)
  have hmaps : ∀ 𝔓 ∈ S, TauCeti.rationalPrimeBelow 𝔓 ∈ P_div :=
    fun 𝔓 h𝔓 ↦ Finset.mem_image_of_mem _ h𝔓
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ P_div,
      ∑ 𝔓 ∈ S.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = p),
        Real.log (Ideal.absNorm 𝔓.asIdeal) ≤
      (Module.finrank ℚ E : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hcongr : ∑ 𝔓 ∈ S.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = p),
          Real.log (Ideal.absNorm 𝔓.asIdeal) =
        ∑ _𝔓 ∈ S.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = p), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun 𝔓 h𝔓 ↦ ?_
      obtain ⟨h𝔓S, h𝔓p⟩ := Finset.mem_filter.mp h𝔓
      rw [← loAbelian_rationalPrimeBelow_eq_of_prime_absNorm (hS 𝔓 h𝔓S).1, h𝔓p]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard := TauCeti.card_filter_rationalPrimeBelow_le_finrank S p
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (Real.log_nonneg (Nat.one_le_cast.mpr (hP_prop p hp).1.pos))
  calc ∑ p ∈ P_div, ∑ 𝔓 ∈ S.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = p),
          Real.log (Ideal.absNorm 𝔓.asIdeal)
      ≤ ∑ p ∈ P_div, (Module.finrank ℚ E : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hfib
    _ = (Module.finrank ℚ E : ℝ) * ∑ p ∈ P_div, Real.log (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Module.finrank ℚ E : ℝ) * Real.log (D : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_log_P (Nat.cast_nonneg _)

end Helpers

/-! ### 2. Smoothed and Unsmoothed Frobenius Prime Sums on Abelian Extensions -/

section FrobeniusPrimeSums

/-- Finite set of height-one prime ideals `𝔓` of `𝓞 E` of absolute norm `≤ M` whose absolute norm
`Ideal.absNorm 𝔓.asIdeal` is a rational prime (degree-1 primes over `ℚ`). -/
def loAbelianDegOnePrimeFinset (E : Type) [Field E] [NumberField E] (M : ℕ) :
    Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  exact (degOneBox E M).attach.image fun A ↦
    ⟨(A.1 : Ideal (𝓞 E)), (mem_degOneBox.mp A.2).2.1, nonZeroDivisors.coe_ne_zero A.1⟩

@[scoped simp]
theorem loAbelian_mem_degOnePrimeFinset {E : Type} [Field E] [NumberField E] {M : ℕ}
    {𝔓 : HeightOneSpectrum (𝓞 E)} :
    𝔓 ∈ loAbelianDegOnePrimeFinset E M ↔
      Ideal.absNorm 𝔓.asIdeal ≤ M ∧ (Ideal.absNorm 𝔓.asIdeal).Prime := by
  classical
  unfold loAbelianDegOnePrimeFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨A, hA⟩, rfl⟩
    exact ⟨(mem_degOneBox.mp hA).1, (mem_degOneBox.mp hA).2.2⟩
  · rintro ⟨hle, hp⟩
    let A : (Ideal (𝓞 E))⁰ := ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩
    exact ⟨⟨A, mem_degOneBox.mpr ⟨hle, 𝔓.isPrime, hp⟩⟩, HeightOneSpectrum.ext rfl⟩

@[simp]
theorem loAbelian_degOnePrimeFinset_zero (E : Type) [Field E] [NumberField E] :
    loAbelianDegOnePrimeFinset E 0 = ∅ := by
  ext 𝔓
  simp only [loAbelian_mem_degOnePrimeFinset, Finset.notMem_empty, iff_false, not_and]
  intro hle hp
  have h2 := hp.two_le
  omega

@[simp]
theorem loAbelian_degOnePrimeFinset_one (E : Type) [Field E] [NumberField E] :
    loAbelianDegOnePrimeFinset E 1 = ∅ := by
  ext 𝔓
  simp only [loAbelian_mem_degOnePrimeFinset, Finset.notMem_empty, iff_false, not_and]
  intro hle hp
  have h2 := hp.two_le
  omega

theorem loAbelian_degOnePrimeFinset_mono {E : Type} [Field E] [NumberField E]
    {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    loAbelianDegOnePrimeFinset E M₁ ⊆ loAbelianDegOnePrimeFinset E M₂ := by
  intro 𝔓 h𝔓
  rw [loAbelian_mem_degOnePrimeFinset] at h𝔓 ⊢
  exact ⟨h𝔓.1.trans h, h𝔓.2⟩

/-- Finite set of unramified degree-1 prime ideals `𝔓` of `𝓞 E` of absolute norm `≤ M` whose
Artin symbol in the abelian Galois extension `L / E` equals `ConjClasses.mk σ`. -/
def loAbelianFrobeniusPrimeFinset (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (M : ℕ) : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  exact (loAbelianDegOnePrimeFinset E M).filter
    (fun 𝔓 ↦ 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ))

@[scoped simp]
theorem loAbelian_mem_frobeniusPrimeFinset {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    {σ : L ≃ₐ[E] L} {M : ℕ} {𝔓 : HeightOneSpectrum (𝓞 E)} :
    𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ M ↔
      Ideal.absNorm 𝔓.asIdeal ≤ M ∧
        (Ideal.absNorm 𝔓.asIdeal).Prime ∧
        𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) := by
  classical
  simp only [loAbelianFrobeniusPrimeFinset, Finset.mem_filter, loAbelian_mem_degOnePrimeFinset,
    and_assoc]

@[simp]
theorem loAbelian_frobeniusPrimeFinset_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    loAbelianFrobeniusPrimeFinset E L σ 0 = ∅ := by
  ext 𝔓
  simp only [loAbelian_mem_frobeniusPrimeFinset, Finset.notMem_empty, iff_false, not_and]
  intro hle hp _
  have h2 := hp.two_le
  omega

@[simp]
theorem loAbelian_frobeniusPrimeFinset_one (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    loAbelianFrobeniusPrimeFinset E L σ 1 = ∅ := by
  ext 𝔓
  simp only [loAbelian_mem_frobeniusPrimeFinset, Finset.notMem_empty, iff_false, not_and]
  intro hle hp _
  have h2 := hp.two_le
  omega

theorem loAbelian_frobeniusPrimeFinset_mono {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    loAbelianFrobeniusPrimeFinset E L σ M₁ ⊆ loAbelianFrobeniusPrimeFinset E L σ M₂ := by
  intro 𝔓 h𝔓
  rw [loAbelian_mem_frobeniusPrimeFinset] at h𝔓 ⊢
  exact ⟨h𝔓.1.trans h, h𝔓.2.1, h𝔓.2.2⟩

/-- Smoothed degree-1 unramified Frobenius prime sum on `L / E` at Frobenius element `σ`,
weighted by `log N(𝔓) * pairWeight ω₁ 4 4 m₂ (log N(𝔓))` over `degOneBox E ⌊exp(2X)⌋` with
`X = 4 * ω₁ + 4 * m₂`. -/
def loAbelianFrobeniusSmoothedSum (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ) : ℝ :=
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ (Nat.floor (Real.exp (2 * X))),
    Real.log (Ideal.absNorm 𝔓.asIdeal) *
      pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal))

theorem loAbelian_frobeniusSmoothedSum_def (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ) :
    loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ =
      ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ
          (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))),
        Real.log (Ideal.absNorm 𝔓.asIdeal) *
          pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal)) :=
  rfl

/-- Unsmoothed Chebyshev Frobenius prime sum summing `log N(𝔓)` over all unramified degree-1
primes `𝔓` of `𝓞 E` of norm `≤ M` with Frobenius `σ`. -/
def loAbelianFrobeniusChebyshevSum (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (M : ℕ) : ℝ :=
  ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ M,
    Real.log (Ideal.absNorm 𝔓.asIdeal)

theorem loAbelian_frobeniusChebyshevSum_def (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (M : ℕ) :
    loAbelianFrobeniusChebyshevSum E L σ M =
      ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ M,
        Real.log (Ideal.absNorm 𝔓.asIdeal) :=
  rfl

@[simp]
theorem loAbelian_frobeniusChebyshevSum_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    loAbelianFrobeniusChebyshevSum E L σ 0 = 0 := by
  simp [loAbelianFrobeniusChebyshevSum]

@[simp]
theorem loAbelian_frobeniusChebyshevSum_one (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    loAbelianFrobeniusChebyshevSum E L σ 1 = 0 := by
  simp [loAbelianFrobeniusChebyshevSum]

theorem loAbelian_frobeniusChebyshevSum_nonneg (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (M : ℕ) :
    0 ≤ loAbelianFrobeniusChebyshevSum E L σ M := by
  rw [loAbelian_frobeniusChebyshevSum_def]
  refine Finset.sum_nonneg fun 𝔓 h𝔓 ↦ ?_
  have hp := (loAbelian_mem_frobeniusPrimeFinset.mp h𝔓).2.1
  exact Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)

theorem loAbelian_frobeniusChebyshevSum_mono {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    loAbelianFrobeniusChebyshevSum E L σ M₁ ≤ loAbelianFrobeniusChebyshevSum E L σ M₂ := by
  rw [loAbelian_frobeniusChebyshevSum_def, loAbelian_frobeniusChebyshevSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (loAbelian_frobeniusPrimeFinset_mono σ h) ?_
  intro 𝔓 h𝔓 _
  have hp := (loAbelian_mem_frobeniusPrimeFinset.mp h𝔓).2.1
  exact Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)

theorem loAbelian_frobeniusSmoothedSum_nonneg (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    0 ≤ loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ := by
  rw [loAbelian_frobeniusSmoothedSum_def]
  refine Finset.sum_nonneg fun 𝔓 h𝔓 ↦ ?_
  have hp := (loAbelian_mem_frobeniusPrimeFinset.mp h𝔓).2.1
  exact mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))
    (pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ _)

/-- **Smoothed-to-Chebyshev bridge**: for `ω₁ > 0` and `m₂ ≥ 1`, multiplying
`loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂` by `ω₁ * exp X` bounds `loAbelianFrobeniusChebyshevSum`
from below at `⌊exp(2X)⌋`. -/
theorem loAbelian_frobeniusSmoothedSum_le_chebyshevSum (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ω₁ * Real.exp X * loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ ≤
      loAbelianFrobeniusChebyshevSum E L σ (Nat.floor (Real.exp (2 * X))) := by
  intro X
  rw [loAbelian_frobeniusSmoothedSum_def, loAbelian_frobeniusChebyshevSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝔓 h𝔓 ↦ ?_
  set u : ℝ := Real.log (Ideal.absNorm 𝔓.asIdeal)
  have hp := (loAbelian_mem_frobeniusPrimeFinset.mp h𝔓).2.1
  have hu_nn : 0 ≤ u := Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)
  by_cases hX : X ≤ u
  · have hpw : pairWeight ω₁ 4 4 m₂ u ≤ ω₁⁻¹ * Real.exp (-X) := by
      have h1 := pairWeight_le hω₁ (by norm_num : (0 : ℝ) < 4) (m₁ := 4) (m₂ := m₂)
        (by decide) hm₂ u
      have h2 : Real.exp (-u) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc ω₁ * Real.exp X * (u * pairWeight ω₁ 4 4 m₂ u)
        ≤ ω₁ * Real.exp X * (u * (ω₁⁻¹ * Real.exp (-X))) := by
          gcongr
      _ = u * ((ω₁ * ω₁⁻¹) * (Real.exp X * Real.exp (-X))) := by ring
      _ = u := by
          rw [mul_inv_cancel₀ hω₁.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one, mul_one]
  · have hnot : u ∉ Icc ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) (2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
      intro hm
      have hXeq : (4 : ℕ) * ω₁ + (m₂ : ℝ) * 4 = X := by
        dsimp only [X]
        push_cast
        ring
      rw [hXeq] at hm
      exact hX hm.1
    rw [pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot, mul_zero, mul_zero]
    exact hu_nn

/-- **Chebyshev-to-prime-count bridge**: for every `x ≥ 1`, the Chebyshev Frobenius prime sum at
`⌊x⌋₊` is bounded above by `card * log x`. -/
theorem loAbelian_chebyshevSum_le_card_mul_log (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {x : ℝ} (hx : 1 ≤ x) :
    loAbelianFrobeniusChebyshevSum E L σ (Nat.floor x) ≤
      ((loAbelianFrobeniusPrimeFinset E L σ (Nat.floor x)).card : ℝ) * Real.log x := by
  rw [loAbelian_frobeniusChebyshevSum_def]
  calc ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ (Nat.floor x),
          Real.log (Ideal.absNorm 𝔓.asIdeal)
      ≤ ∑ _𝔓 ∈ loAbelianFrobeniusPrimeFinset E L σ (Nat.floor x), Real.log x := by
        refine Finset.sum_le_sum fun 𝔓 h𝔓 ↦ ?_
        obtain ⟨hle, hp, _⟩ := loAbelian_mem_frobeniusPrimeFinset.mp h𝔓
        have hpos : (0 : ℝ) < (Ideal.absNorm 𝔓.asIdeal : ℝ) := Nat.cast_pos.mpr hp.pos
        have hx_le : (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ x :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
        exact Real.log_le_log hpos hx_le
    _ = ((loAbelianFrobeniusPrimeFinset E L σ (Nat.floor x)).card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Concrete rational base-field witness (`E = L = ℚ` at `M = 2`)**: the prime `(2)` inhabits
`loAbelianFrobeniusPrimeFinset ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2` and makes
`loAbelianFrobeniusChebyshevSum ℚ ℚ AlgEquiv.refl 2 ≥ log 2 > 0`. -/
theorem loAbelian_frobeniusChebyshevSum_rat_two_pos :
    (loAbelianFrobeniusPrimeFinset ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2).Nonempty ∧
      Real.log 2 ≤ loAbelianFrobeniusChebyshevSum ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2 ∧
      0 < loAbelianFrobeniusChebyshevSum ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2 := by
  obtain ⟨v₂, hv₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have hmem : v₂ ∈ loAbelianFrobeniusPrimeFinset ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2 := by
    rw [loAbelian_mem_frobeniusPrimeFinset]
    exact ⟨hv₂.le, hv₂ ▸ Nat.prime_two,
      NumberField.Chebotarev.mem_frobeniusPrimeSet_self v₂ _⟩
  have hle : Real.log 2 ≤ loAbelianFrobeniusChebyshevSum ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2 := by
    rw [loAbelian_frobeniusChebyshevSum_def]
    have hsingle : Real.log (Ideal.absNorm v₂.asIdeal) ≤
        ∑ 𝔓 ∈ loAbelianFrobeniusPrimeFinset ℚ ℚ (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) 2,
          Real.log (Ideal.absNorm 𝔓.asIdeal) := by
      refine Finset.single_le_sum
        (f := fun 𝔓 : HeightOneSpectrum (𝓞 ℚ) ↦ Real.log (Ideal.absNorm 𝔓.asIdeal))
        (fun 𝔓 h𝔓 ↦ ?_) hmem
      have hp := (loAbelian_mem_frobeniusPrimeFinset.mp h𝔓).2.1
      exact Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)
    rwa [hv₂] at hsingle
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨⟨v₂, hmem⟩, hle, lt_of_lt_of_le hlog2_pos hle⟩

end FrobeniusPrimeSums

/-! ### 3. Character-Averaged Explicit Formula & Dedekind Zeta Zero-Sum Dominance -/

section CharacterAveraging

/-- Explicit `(d_L, [L : ℚ])` upper bound `log |d_L| + 2 * [L : ℚ]` on the conductor height
`logConductorHeight (1 : PrimitiveRayClassCharacter L) 0`. -/
def loAbelianConductorBound (L : Type) [Field L] [NumberField L] : ℝ :=
  Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)

theorem loAbelian_conductorBound_def (L : Type) [Field L] [NumberField L] :
    loAbelianConductorBound L =
      Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ) :=
  rfl

@[simp]
theorem loAbelian_conductorBound_rat : loAbelianConductorBound ℚ = 2 := by
  rw [loAbelian_conductorBound_def, NumberField.discr_rat, Module.finrank_self]
  norm_num

theorem loAbelian_two_le_conductorBound (L : Type) [Field L] [NumberField L] :
    2 ≤ loAbelianConductorBound L := by
  rw [loAbelian_conductorBound_def]
  have hD : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  linarith

/-- Explicit conductor-height bound `logConductorHeight 1 0 ≤ log |d_L| + 2 * [L : ℚ]`. -/
theorem loAbelian_logConductorHeight_le_conductorBound (L : Type) [Field L] [NumberField L] :
    logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤ loAbelianConductorBound L := by
  rw [logConductorHeight_def, analyticConductor_one, abs_zero, zero_add,
    loAbelian_conductorBound_def]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Character-averaged Hecke zero sum `(1 / [L : E]) * ∑ χ, (χ σ)⁻¹ * ∑' ρ, m(ψ_χ, ρ) K(ρ)`. -/
def loAbelianCharAvgZeroSum (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ) : ℂ :=
  (1 / (Module.finrank E L : ℂ)) *
    ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
        pairKernel ω₁ 4 4 m₂ ρ

theorem loAbelian_charAvgZeroSum_def (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (ω₁ : ℝ) (m₂ : ℕ) :
    loAbelianCharAvgZeroSum E L σ ω₁ m₂ =
      (1 / (Module.finrank E L : ℂ)) *
        ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ :=
  rfl

/-- Explicit Lagarias–Odlyzko remainder depending only on `[L : ℚ]`, `log |d_L|`, `ω₁`, and `m₂`. -/
def loAbelianExplicitRemainder (L : Type) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ) : ℝ :=
  let B : ℝ := loAbelianConductorBound L
  let n : ℝ := (Module.finrank ℚ L : ℝ)
  let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  12 * Real.exp (-ω₁ / (10000 * B)) +
    (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ +
    4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) +
    30 * n * (X / ω₁) * Real.exp (-X / 4) +
    n * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * Real.exp (-X)

theorem loAbelian_explicitRemainder_def (L : Type) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ) :
    loAbelianExplicitRemainder L ω₁ m₂ =
      let B : ℝ := loAbelianConductorBound L
      let n : ℝ := (Module.finrank ℚ L : ℝ)
      let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
      12 * Real.exp (-ω₁ / (10000 * B)) +
        (1200 * B / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ +
        4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) +
        30 * n * (X / ω₁) * Real.exp (-X / 4) +
        n * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * Real.exp (-X) :=
  rfl

theorem loAbelian_explicitRemainder_pos (L : Type) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    0 < loAbelianExplicitRemainder L ω₁ m₂ := by
  rw [loAbelian_explicitRemainder_def]
  have hB : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hD : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have h1 : 0 < 12 * Real.exp (-ω₁ / (10000 * loAbelianConductorBound L)) := by positivity
  have h2 : 0 ≤ (1200 * loAbelianConductorBound L / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by positivity
  have h3 : 0 ≤ 4402 * loAbelianConductorBound L * (1 + (2 / ω₁) ^ 4) *
      Real.exp (-(4 * ω₁ + 4 * (m₂ : ℝ))) := by positivity
  have h4 : 0 ≤ 30 * (Module.finrank ℚ L : ℝ) * ((4 * ω₁ + 4 * (m₂ : ℝ)) / ω₁) *
      Real.exp (-(4 * ω₁ + 4 * (m₂ : ℝ)) / 4) := by positivity
  have h5 : 0 ≤ (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) *
      ω₁⁻¹ * Real.exp (-(4 * ω₁ + 4 * (m₂ : ℝ))) := by positivity
  linarith

/-- **Main-term density identity**: character averaging the `s = 1` pole indicator `1_{ψ_χ = 1}`
weighted by `(1 / [L : E]) * (χ σ)⁻¹` yields exact Chebotarev density `1 / [L : E]`. -/
theorem loAbelian_charAvg_pole_eq (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    (1 / (Module.finrank E L : ℂ)) *
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        @ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) =
      1 / (Module.finrank E L : ℂ) := by
  classical
  have hsum : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        @ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) =
      ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, if χ = 1 then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    by_cases hχ : χ = 1
    · subst hχ
      simp [primitiveArtinCharacter_one]
    · have hne : primitiveArtinCharacter E L χ ≠ 1 :=
        mt (primitiveArtinCharacter_eq_one_iff (K := E) (L := L)).mp hχ
      simp [hχ, hne]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (1 : (L ≃ₐ[E] L) →* ℂˣ)]
  simp

/-- Interchanging the character sum and zero sum in `loAbelianCharAvgZeroSum`. -/
theorem loAbelian_charAvgZeroSum_eq_tsum (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    loAbelianCharAvgZeroSum E L σ ω₁ m₂ =
      (1 / (Module.finrank E L : ℂ)) *
        ∑' ρ : ℂ,
          (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
            pairKernel ω₁ 4 4 m₂ ρ := by
  classical
  rw [loAbelian_charAvgZeroSum_def]
  congr 1
  have hsum_χ : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
      Summable (fun ρ : ℂ ↦ (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)) :=
    fun χ ↦ ((summable_norm_heckeZeroMult_mul_pairKernel (primitiveArtinCharacter E L χ)
      hω₁ (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂).of_norm).mul_left _
  calc ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ
      = ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, ∑' ρ : ℂ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ) :=
        Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left.symm
    _ = ∑' ρ : ℂ, ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ) :=
        (Summable.tsum_finsetSum fun χ _ ↦ hsum_χ χ).symm
    _ = ∑' ρ : ℂ,
          (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
            pairKernel ω₁ 4 4 m₂ ρ := by
        refine tsum_congr fun ρ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ ↦ by ring

/-- Summability and pointwise Dedekind-zeta dominance for the inner character-weighted zero term. -/
theorem loAbelian_summable_and_norm_charZeroTerm (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    Summable (fun ρ : ℂ ↦
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
        pairKernel ω₁ 4 4 m₂ ρ) ∧
    Summable (fun ρ : ℂ ↦
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ‖pairKernel ω₁ 4 4 m₂ ρ‖) ∧
    ∀ ρ : ℂ,
      ‖(∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
          pairKernel ω₁ 4 4 m₂ ρ‖ ≤
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
          ‖pairKernel ω₁ 4 4 m₂ ρ‖ := by
  have hsum_χ : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
      Summable (fun ρ : ℂ ↦ (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)) :=
    fun χ ↦ ((summable_norm_heckeZeroMult_mul_pairKernel (primitiveArtinCharacter E L χ)
      hω₁ (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂).of_norm).mul_left _
  have hsum_all : Summable (fun ρ : ℂ ↦ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
      (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)) :=
    summable_sum fun χ _ ↦ hsum_χ χ
  have hZ_sum : Summable (fun ρ : ℂ ↦
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
        pairKernel ω₁ 4 4 m₂ ρ) := by
    refine hsum_all.congr fun ρ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by ring
  have hdom_sum : Summable (fun ρ : ℂ ↦
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ‖pairKernel ω₁ 4 4 m₂ ρ‖) := by
    have h := summable_norm_heckeZeroMult_mul_pairKernel (1 : PrimitiveRayClassCharacter L)
      hω₁ (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂
    exact h.congr fun ρ ↦ by rw [norm_mul, Complex.norm_natCast]
  refine ⟨hZ_sum, hdom_sum, fun ρ ↦ ?_⟩
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)‖
      ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℝ) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun χ _ ↦ ?_)
        rw [norm_mul, loAbelian_norm_inv_monoidHom_eq_one, one_mul, Complex.norm_natCast]
    _ = (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) := by
        rw [heckeZeroMult_one_eq_sum_primitiveArtinCharacter (E := E) (L := L) ρ, Nat.cast_sum]

/-- **Dedekind zeta zero-sum dominance**: via Takagi–Artin zero-multiplicity additivity
`∑ χ, m(ψ_χ, ρ) = m(ζ_L, ρ)`, the character-averaged zero sum is bounded directly by the zero sum
of `ζ_L = heckeL (1 : PrimitiveRayClassCharacter L)`. -/
theorem loAbelian_norm_charAvgZeroSum_le (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    ‖loAbelianCharAvgZeroSum E L σ ω₁ m₂‖ ≤
      (1 / (Module.finrank E L : ℝ)) *
        ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
          ‖pairKernel ω₁ 4 4 m₂ ρ‖ := by
  rw [loAbelian_charAvgZeroSum_eq_tsum E L σ hω₁ m₂, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨_, hdom_sum, hZ_norm⟩ := loAbelian_summable_and_norm_charZeroTerm E L σ hω₁ m₂
  have hZ_sum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hZ_norm hdom_sum
  exact (norm_tsum_le_tsum_norm hZ_sum_norm).trans (hZ_sum_norm.tsum_le_tsum hZ_norm hdom_sum)

/-- **Character-averaged explicit formula before zero-sum splitting**: relates
`loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂` to `1 / [L : E] - loAbelianCharAvgZeroSum` up to
explicit contour, non-degree-1, and ramified degree-1 error terms depending only on `[L : ℚ]`,
`log |d_L|`, `ω₁`, and `m₂`. -/
theorem loAbelian_smoothedSum_sub_charAvg_le (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let B : ℝ := loAbelianConductorBound L
    let n : ℝ := (Module.finrank ℚ L : ℝ)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ‖(loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) -
        (1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂)‖ ≤
      4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) +
        30 * n * (X / ω₁) * Real.exp (-X / 4) +
        n * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * Real.exp (-X) := by
  classical
  intro B n X
  set d_rel : ℝ := (Module.finrank E L : ℝ)
  have hd_pos : 0 < d_rel := Nat.cast_pos.mpr (Module.finrank_pos (R := E) (M := L))
  have hd_neC : (Module.finrank E L : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := L)).ne'
  have hnorm_inv : ‖(1 / (Module.finrank E L : ℂ))‖ = 1 / d_rel := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hdeg_E_le : (Module.finrank ℚ E : ℝ) ≤ n := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    have hpos : 1 ≤ Module.finrank E L := Module.finrank_pos
    have hle : Module.finrank ℚ E ≤ Module.finrank ℚ L := by nlinarith
    exact Nat.cast_le.mpr hle
  set M : ℕ := Nat.floor (Real.exp (2 * X))
  let wC : (Ideal (𝓞 E))⁰ → ℂ := fun A ↦
    (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)
  let P_χ : ((L ≃ₐ[E] L) →* ℂˣ) → ℂ := fun χ ↦
    ∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A
  let M_χ : ((L ≃ₐ[E] L) →* ℂˣ) → ℂ := fun χ ↦
    (@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
      ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ
  set S_deg1 : ℂ := (1 / (Module.finrank E L : ℂ)) * ∑ A ∈ degOneBox E M,
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      heckeVonMangoldt (primitiveArtinCharacter E L χ) A) * wC A
  set S_rest : ℂ := (1 / (Module.finrank E L : ℂ)) *
    ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      ∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A
  set S_main : ℂ := 1 / (Module.finrank E L : ℂ) - loAbelianCharAvgZeroSum E L σ ω₁ m₂
  have hmain_eq : (1 / (Module.finrank E L : ℂ)) *
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * M_χ χ) = S_main := by
    dsimp only [M_χ, S_main]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    rw [loAbelian_charAvg_pole_eq E L σ, loAbelian_charAvgZeroSum_def]
  have hprime_eq : (1 / (Module.finrank E L : ℂ)) *
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * P_χ χ) = S_deg1 + S_rest := by
    have h1 : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ, P_χ χ =
        (∑ A ∈ degOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A) +
        (∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A) := by
      intro χ
      dsimp only [P_χ, wC]
      rw [tsum_heckeVonMangoldt_mul_pairWeight_eq_sum_normBox _ hω₁ m₂]
      exact sum_normBox_eq_degOne_add_nonDegOne _
    simp_rw [h1, mul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    dsimp only [S_deg1]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by ring
  have herr_exp : ‖(S_deg1 + S_rest) - S_main‖ ≤
      4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) := by
    rw [← hprime_eq, ← hmain_eq, ← mul_sub, norm_mul, hnorm_inv, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          ((((χ σ)⁻¹ : ℂˣ) : ℂ) * P_χ χ - (((χ σ)⁻¹ : ℂˣ) : ℂ) * M_χ χ)‖ ≤
        d_rel * (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
      calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
              ((((χ σ)⁻¹ : ℂˣ) : ℂ) * P_χ χ - (((χ σ)⁻¹ : ℂˣ) : ℂ) * M_χ χ)‖
          ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, ‖P_χ χ - M_χ χ‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
            rw [← mul_sub, norm_mul, loAbelian_norm_inv_monoidHom_eq_one, one_mul]
        _ ≤ ∑ _χ : (L ≃ₐ[E] L) →* ℂˣ, (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            have hsf := smoothedExplicitFormula (primitiveArtinCharacter E L χ)
              hω₁ (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) hm₂
            have hXeq : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by
              dsimp only [X]
              push_cast
              ring
            rw [hXeq] at hsf
            have hLχ : logConductorHeight (primitiveArtinCharacter E L χ) 0 ≤ B :=
              (logConductorHeight_primitiveArtinCharacter_le χ 0).trans
                (loAbelian_logConductorHeight_le_conductorBound L)
            exact hsf.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLχ (by norm_num))
                (by positivity)) (Real.exp_pos _).le)
        _ = d_rel * (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            simpa [d_rel] using loAbelian_sum_one_monoidHom_eq_finrank (E := E) (L := L)
    calc (1 / d_rel) * ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            ((((χ σ)⁻¹ : ℂˣ) : ℂ) * P_χ χ - (((χ σ)⁻¹ : ℂˣ) : ℂ) * M_χ χ)‖
        ≤ (1 / d_rel) * (d_rel * (4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4402 * B * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) := by field_simp [hd_pos.ne']
  have herr_rest : ‖S_rest‖ ≤ 30 * n * (X / ω₁) * Real.exp (-X / 4) := by
    dsimp only [S_rest]
    rw [norm_mul, hnorm_inv]
    have hsum_le : ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A‖ ≤
        d_rel * (30 * n * (X / ω₁) * Real.exp (-X / 4)) := by
      calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
              ∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A‖
          ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
              ‖∑ A ∈ nonDegOneBox E M,
                heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
            rw [norm_mul, loAbelian_norm_inv_monoidHom_eq_one, one_mul]
        _ ≤ ∑ _χ : (L ≃ₐ[E] L) →* ℂˣ, (30 * n * (X / ω₁) * Real.exp (-X / 4)) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            have h1 : ‖∑ A ∈ nonDegOneBox E M,
                  heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A‖ ≤
                ∑ A ∈ nonDegOneBox E M,
                  ‖heckeVonMangoldt (primitiveArtinCharacter E L χ) A‖ *
                    pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) := by
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun A _ ↦ ?_)
              dsimp only [wC]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (pairWeight_nonneg hω₁ (by norm_num) 4 m₂ _)]
            have h2 := sum_nonDegOne_norm_heckeVonMangoldt_mul_pairWeight_le
              (primitiveArtinCharacter E L χ) hω₁ hm₂
            dsimp only at h2
            have hX_nn : 0 ≤ X / ω₁ := by
              dsimp only [X]
              positivity
            exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_E_le (by norm_num))
                hX_nn) (Real.exp_pos _).le))
        _ = d_rel * (30 * n * (X / ω₁) * Real.exp (-X / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            simpa [d_rel] using loAbelian_sum_one_monoidHom_eq_finrank (E := E) (L := L)
    calc (1 / d_rel) * ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * wC A‖
        ≤ (1 / d_rel) * (d_rel * (30 * n * (X / ω₁) * Real.exp (-X / 4))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 30 * n * (X / ω₁) * Real.exp (-X / 4) := by field_simp [hd_pos.ne']
  let termP : HeightOneSpectrum (𝓞 E) → ℂ := fun 𝔓 ↦
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      heckeVonMangoldt (primitiveArtinCharacter E L χ)
        ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩) *
      (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal)) : ℂ)
  have hbij_deg1 : S_deg1 = (1 / (Module.finrank E L : ℂ)) *
      ∑ 𝔓 ∈ loAbelianDegOnePrimeFinset E M, termP 𝔓 := by
    dsimp only [S_deg1]
    congr 1
    symm
    refine Finset.sum_bij (fun 𝔓 _ ↦ ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro 𝔓 h𝔓
      obtain ⟨hle, hp⟩ := loAbelian_mem_degOnePrimeFinset.mp h𝔓
      exact mem_degOneBox.mpr ⟨hle, 𝔓.isPrime, hp⟩
    · intro 𝔓₁ _ 𝔓₂ _ heq
      exact HeightOneSpectrum.ext (congrArg Subtype.val heq)
    · intro A hA
      obtain ⟨hle, hisP, hp⟩ := mem_degOneBox.mp hA
      let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨(A : Ideal (𝓞 E)), hisP, nonZeroDivisors.coe_ne_zero A⟩
      exact ⟨𝔓, loAbelian_mem_degOnePrimeFinset.mpr ⟨hle, hp⟩, Subtype.ext rfl⟩
  set P_ur : Finset (HeightOneSpectrum (𝓞 E)) :=
    (loAbelianDegOnePrimeFinset E M).filter
      (fun 𝔓 ↦ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) Q)
  set P_ram : Finset (HeightOneSpectrum (𝓞 E)) :=
    (loAbelianDegOnePrimeFinset E M).filter
      (fun 𝔓 ↦ ¬ (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) Q))
  have hsplit_ur : S_deg1 =
      (loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) +
        (1 / (Module.finrank E L : ℂ)) * ∑ 𝔓 ∈ P_ram, termP 𝔓 := by
    rw [hbij_deg1]
    have hpart := (Finset.sum_filter_add_sum_filter_not (loAbelianDegOnePrimeFinset E M)
      (fun 𝔓 : HeightOneSpectrum (𝓞 E) ↦ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) Q) termP).symm
    rw [hpart, mul_add]
    congr 1
    have hexp : Monoid.exponent (L ≃ₐ[E] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
    have _ : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
    have hur_eval : ∀ 𝔓 ∈ P_ur,
        (1 / (Module.finrank E L : ℂ)) * termP 𝔓 =
        if 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) then
          ((Real.log (Ideal.absNorm 𝔓.asIdeal) *
            pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal)) : ℝ) : ℂ)
        else 0 := by
      intro 𝔓 h𝔓
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 E) Q := (Finset.mem_filter.mp h𝔓).2
      have hchar_sum : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            heckeVonMangoldt (primitiveArtinCharacter E L χ)
              ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩) =
          (if (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ then
            (Module.finrank E L : ℂ) else 0) *
            (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
        calc ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
                heckeVonMangoldt (primitiveArtinCharacter E L χ)
                  ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩
            = (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
                (χ (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out : ℂ)) *
                (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun χ _ ↦ ?_
              rw [heckeVonMangoldt_primitiveArtinCharacter_of_unramified χ 𝔓 hur]
              ring
          _ = (if (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ then
                (Module.finrank E L : ℂ) else 0) *
                (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
              rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite,
                IsGalois.card_aut_eq_finrank E L]
      have hout_mk : ConjClasses.mk (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out =
          NumberField.artinSymbol (L := L) 𝔓.asIdeal hur := Quotient.out_eq _
      have hiff : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ ↔
          𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) := by
        rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq hur (ConjClasses.mk σ),
          ← loAbelian_conjClasses_mk_eq_iff, hout_mk]
      dsimp only [termP]
      rw [hchar_sum]
      by_cases hmem : 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ)
      · have hout : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ := hiff.mpr hmem
        simp only [hout, hmem, ↓reduceIte, Complex.ofReal_mul]
        field_simp [hd_neC]
      · have hout : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out ≠ σ :=
          mt hiff.mp hmem
        simp [hout, hmem]
    rw [Finset.mul_sum, Finset.sum_congr rfl hur_eval, ← Finset.sum_filter]
    have hfilt_eq : P_ur.filter
          (fun 𝔓 ↦ 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ)) =
        loAbelianFrobeniusPrimeFinset E L σ M := by
      ext 𝔓
      simp only [P_ur, Finset.mem_filter, loAbelian_mem_degOnePrimeFinset,
        loAbelian_mem_frobeniusPrimeFinset]
      refine ⟨fun ⟨⟨⟨hle, hp⟩, _⟩, hfrob⟩ ↦ ⟨hle, hp, hfrob⟩, fun ⟨hle, hp, hfrob⟩ ↦ ?_⟩
      exact ⟨⟨⟨hle, hp⟩, fun Q _ _ ↦
        NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hfrob Q⟩, hfrob⟩
    rw [hfilt_eq, loAbelian_frobeniusSmoothedSum_def]
    push_cast
    rfl
  have herr_ram : ‖(1 / (Module.finrank E L : ℂ)) * ∑ 𝔓 ∈ P_ram, termP 𝔓‖ ≤
      n * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * Real.exp (-X) := by
    rw [norm_mul, hnorm_inv]
    have hpt : ∀ 𝔓 ∈ P_ram, ‖termP 𝔓‖ ≤
        d_rel * (ω₁⁻¹ * Real.exp (-X)) * Real.log (Ideal.absNorm 𝔓.asIdeal) := by
      intro 𝔓 h𝔓
      have hp : (Ideal.absNorm 𝔓.asIdeal).Prime :=
        (loAbelian_mem_degOnePrimeFinset.mp (Finset.mem_filter.mp h𝔓).1).2
      have hpw_nn := pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂
        (Real.log (Ideal.absNorm 𝔓.asIdeal))
      dsimp only [termP]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpw_nn]
      have hsum_vM : ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            heckeVonMangoldt (primitiveArtinCharacter E L χ)
              ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩‖ ≤
          d_rel * Real.log (Ideal.absNorm 𝔓.asIdeal) := by
        calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
                heckeVonMangoldt (primitiveArtinCharacter E L χ)
                  ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩‖
            ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
                ‖heckeVonMangoldt (primitiveArtinCharacter E L χ)
                  ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
              rw [norm_mul, loAbelian_norm_inv_monoidHom_eq_one, one_mul]
          _ ≤ ∑ _χ : (L ≃ₐ[E] L) →* ℂˣ, Real.log (Ideal.absNorm 𝔓.asIdeal) :=
              Finset.sum_le_sum fun χ _ ↦
                norm_heckeVonMangoldt_le (primitiveArtinCharacter E L χ) _
          _ = d_rel * Real.log (Ideal.absNorm 𝔓.asIdeal) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              simpa [d_rel] using loAbelian_sum_one_monoidHom_eq_finrank (E := E) (L := L)
      have hpw_le : pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal)) ≤
          ω₁⁻¹ * Real.exp (-X) := by
        by_cases hX_le : X ≤ Real.log (Ideal.absNorm 𝔓.asIdeal)
        · have h1 := pairWeight_le hω₁ (by norm_num : (0 : ℝ) < 4) (m₁ := 4) (m₂ := m₂)
            (by decide) hm₂ (Real.log (Ideal.absNorm 𝔓.asIdeal))
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (by positivity))
        · have hnot : Real.log (Ideal.absNorm 𝔓.asIdeal) ∉
              Icc ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) (2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
            intro hm
            have hXeq : (4 : ℕ) * ω₁ + (m₂ : ℝ) * 4 = X := by
              dsimp only [X]
              push_cast
              ring
            rw [hXeq] at hm
            exact hX_le hm.1
          rw [pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot]
          positivity
      calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
              heckeVonMangoldt (primitiveArtinCharacter E L χ)
                ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩‖ *
            pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔓.asIdeal))
          ≤ (d_rel * Real.log (Ideal.absNorm 𝔓.asIdeal)) * (ω₁⁻¹ * Real.exp (-X)) :=
            mul_le_mul hsum_vM hpw_le hpw_nn (by positivity)
        _ = d_rel * (ω₁⁻¹ * Real.exp (-X)) * Real.log (Ideal.absNorm 𝔓.asIdeal) := by ring
    have hP_ram_log : ∑ 𝔓 ∈ P_ram, Real.log (Ideal.absNorm 𝔓.asIdeal) ≤
        n * Real.log ((NumberField.discr L).natAbs : ℝ) := by
      have h1 := loAbelian_sum_log_ramified_degOne_le (L := L) P_ram fun 𝔓 h𝔓 ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h𝔓
        exact ⟨(loAbelian_mem_degOnePrimeFinset.mp h1).2, h2⟩
      have hD_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
      exact h1.trans (mul_le_mul_of_nonneg_right hdeg_E_le hD_nn)
    have hsum_ram : ‖∑ 𝔓 ∈ P_ram, termP 𝔓‖ ≤
        d_rel * (ω₁⁻¹ * Real.exp (-X)) * (n * Real.log ((NumberField.discr L).natAbs : ℝ)) := by
      calc ‖∑ 𝔓 ∈ P_ram, termP 𝔓‖
          ≤ ∑ 𝔓 ∈ P_ram, d_rel * (ω₁⁻¹ * Real.exp (-X)) *
              Real.log (Ideal.absNorm 𝔓.asIdeal) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
        _ = d_rel * (ω₁⁻¹ * Real.exp (-X)) * ∑ 𝔓 ∈ P_ram, Real.log (Ideal.absNorm 𝔓.asIdeal) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ d_rel * (ω₁⁻¹ * Real.exp (-X)) *
              (n * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_left hP_ram_log (by positivity)
    calc (1 / d_rel) * ‖∑ 𝔓 ∈ P_ram, termP 𝔓‖
        ≤ (1 / d_rel) * (d_rel * (ω₁⁻¹ * Real.exp (-X)) *
            (n * Real.log ((NumberField.discr L).natAbs : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_ram (by positivity)
      _ = n * Real.log ((NumberField.discr L).natAbs : ℝ) * ω₁⁻¹ * Real.exp (-X) := by
          field_simp [hd_pos.ne']
  set E_ram : ℂ := (1 / (Module.finrank E L : ℂ)) * ∑ 𝔓 ∈ P_ram, termP 𝔓
  have hlin : (loAbelianFrobeniusSmoothedSum E L σ ω₁ m₂ : ℂ) - S_main =
      ((S_deg1 + S_rest) - S_main) - S_rest - E_ram := by
    rw [hsplit_ur]
    ring
  rw [hlin]
  have htri1 := norm_sub_le (((S_deg1 + S_rest) - S_main) - S_rest) E_ram
  have htri2 := norm_sub_le ((S_deg1 + S_rest) - S_main) S_rest
  linarith

end CharacterAveraging

/-! ### 4. Unique Quadratic Character Identification of a Simple Real Zero -/

section QuadraticCharacterIdentification

/-- **Unique Artin character of a simple real zero**: if `ζ_L` has zero multiplicity `1` at `β₀`,
there exists a character `χ₀ : Gal(L / E) →* ℂˣ` with multiplicity `1` at `β₀` while all other
characters have multiplicity `0` at `β₀`. -/
theorem loAbelian_existsUnique_artinChar_of_simple_real_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (β₀ : ℝ) (hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1) :
    ∃ χ₀ : (L ≃ₐ[E] L) →* ℂˣ,
      heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) = 1 ∧
      ∀ χ : (L ≃ₐ[E] L) →* ℂˣ, χ ≠ χ₀ →
        heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ) = 0 := by
  classical
  have hsum : ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
      heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ) = 1 := by
    rw [← heckeZeroMult_one_eq_sum_primitiveArtinCharacter (E := E) (L := L) (β₀ : ℂ), hmult]
  obtain ⟨χ₀, _, hχ₀_ne⟩ : ∃ χ₀ ∈ (Finset.univ : Finset ((L ≃ₐ[E] L) →* ℂˣ)),
      heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hsum
    omega
  have herase := Finset.add_sum_erase Finset.univ
    (fun χ : (L ≃ₐ[E] L) →* ℂˣ ↦ heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ))
    (Finset.mem_univ χ₀)
  rw [hsum] at herase
  have hχ₀_pos : 1 ≤ heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) :=
    Nat.pos_of_ne_zero hχ₀_ne
  have hχ₀_eq1 : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) = 1 := by omega
  have hrest_zero : ∑ χ ∈ Finset.univ.erase χ₀,
      heckeZeroMult (primitiveArtinCharacter E L χ) (β₀ : ℂ) = 0 := by omega
  refine ⟨χ₀, hχ₀_eq1, fun χ hne ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff.mp hrest_zero) χ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ χ⟩)

/-- **Conjugate symmetry forces quadraticity (`χ₀² = 1` and `χ₀(σ) ∈ {1, -1}`)**: if `ζ_L` has a
simple real zero at `β₀` carried by `χ₀ : Gal(L / E) →* ℂˣ`, then `χ₀⁻¹ = χ₀`, `χ₀ ^ 2 = 1`,
`(χ₀ σ : ℂ) = 1 ∨ (χ₀ σ : ℂ) = -1` for all `σ`, and `χ₀ ≠ 1` whenever `m(ζ_E, β₀) = 0`. -/
theorem loAbelian_quadratic_of_unique_artinChar_real_zero (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (β₀ : ℝ) (hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1)
    {χ₀ : (L ≃ₐ[E] L) →* ℂˣ}
    (hχ₀ : heckeZeroMult (primitiveArtinCharacter E L χ₀) (β₀ : ℂ) ≠ 0) :
    χ₀⁻¹ = χ₀ ∧
      χ₀ ^ 2 = 1 ∧
      (∀ σ : L ≃ₐ[E] L, (χ₀ σ : ℂ) = 1 ∨ (χ₀ σ : ℂ) = -1) ∧
      (heckeZeroMult (1 : PrimitiveRayClassCharacter E) (β₀ : ℂ) = 0 → χ₀ ≠ 1) := by
  obtain ⟨χ₁, hχ₁_mult, hχ₁_uniq⟩ :=
    loAbelian_existsUnique_artinChar_of_simple_real_zero E L β₀ hmult
  have hχ₀_eq_χ₁ : χ₀ = χ₁ := by
    by_contra hne
    exact hχ₀ (hχ₁_uniq χ₀ hne)
  subst hχ₀_eq_χ₁
  have hconj_mult : heckeZeroMult (primitiveArtinCharacter E L χ₀⁻¹) (β₀ : ℂ) ≠ 0 := by
    rw [primitiveArtinCharacter_inv, ← heckeZeroMult_conj, Complex.conj_ofReal]
    exact hχ₀
  have hinv_eq : χ₀⁻¹ = χ₀ := by
    by_contra hne
    exact hconj_mult (hχ₁_uniq χ₀⁻¹ hne)
  have hsq : χ₀ ^ 2 = 1 := by
    rw [sq, ← mul_inv_cancel χ₀]
    nth_rw 2 [← hinv_eq]
  have hval : ∀ σ : L ≃ₐ[E] L, (χ₀ σ : ℂ) = 1 ∨ (χ₀ σ : ℂ) = -1 := by
    intro σ
    have hsq_val : (χ₀ σ : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hsq, MonoidHom.one_apply,
        Units.val_one]
    exact sq_eq_one_iff.mp hsq_val
  have hne1 : heckeZeroMult (1 : PrimitiveRayClassCharacter E) (β₀ : ℂ) = 0 → χ₀ ≠ 1 := by
    intro hE0 h1
    subst h1
    rw [primitiveArtinCharacter_one] at hχ₁_mult
    omega
  exact ⟨hinv_eq, hsq, hval, hne1⟩

/-- Over `ℚ`, `heckeL (1 : PrimitiveRayClassCharacter ℚ)` agrees with `riemannZeta` on `ℂ \ {0, 1}`
and therefore has zero multiplicity `0` at every real argument `β : ℝ`. -/
theorem loAbelian_heckeZeroMult_rat_ofReal_eq_zero (β : ℝ) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter ℚ) (β : ℂ) = 0 := by
  by_cases hstrip : 0 < β ∧ β < 1
  · let U : Set ℂ := ({(0 : ℂ), (1 : ℂ)} : Set ℂ)ᶜ
    have hU_open : IsOpen U := (Set.Finite.isClosed (Set.toFinite _)).isOpen_compl
    have hU_conn : IsPreconnected U := by
      have hrank : 1 < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Nat.one_lt_ofNat
      exact (Set.Countable.isConnected_compl_of_one_lt_rank hrank
        (Set.to_countable {(0 : ℂ), (1 : ℂ)})).isPreconnected
    have hF_an : AnalyticOnNhd ℂ (heckeL (1 : PrimitiveRayClassCharacter ℚ)) U := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
      have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
      have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
      exact (differentiableAt_heckeL_one hz0 hz1).differentiableWithinAt
    have hG_an : AnalyticOnNhd ℂ riemannZeta U := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
      have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
      exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
    have h2U : (2 : ℂ) ∈ U := by
      intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · norm_num at h
      · norm_num at h
    have hev : heckeL (1 : PrimitiveRayClassCharacter ℚ) =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
      rw [heckeL_eq_heckeLSeries _ hz, heckeLSeries_one,
        TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      simp only [TauCeti.dedekindZetaCoeff_rat, Nat.cast_one]
      exact LSeries_one_eq_riemannZeta hz
    have hβU : (β : ℂ) ∈ U := by
      intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h0 | h1
      · have h0' : β = 0 := Complex.ofReal_eq_zero.mp h0
        linarith [hstrip.1]
      · have h1' : β = 1 := Complex.ofReal_inj.mp h1
        linarith [hstrip.2]
    have heq_β : heckeL (1 : PrimitiveRayClassCharacter ℚ) (β : ℂ) = riemannZeta (β : ℂ) :=
      hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn h2U hev hβU
    have hlt0 : riemannZeta (β : ℂ) < 0 := TauCeti.riemannZeta_lt_zero hstrip.1 hstrip.2
    have hne0 : heckeL (1 : PrimitiveRayClassCharacter ℚ) (β : ℂ) ≠ 0 := by
      rw [heq_β]
      exact hlt0.ne
    have hL_an : AnalyticAt ℂ (heckeL (1 : PrimitiveRayClassCharacter ℚ)) (β : ℂ) :=
      hF_an (β : ℂ) hβU
    have hord0 : analyticOrderAt (heckeL (1 : PrimitiveRayClassCharacter ℚ)) (β : ℂ) = 0 :=
      hL_an.analyticOrderAt_eq_zero.mpr hne0
    have hord_eq := analyticOrderAt_heckeL_eq_heckeZeroMult
      (1 : PrimitiveRayClassCharacter ℚ) (ρ := (β : ℂ))
      (by simpa using hstrip.1) (by simpa using hstrip.2)
    rw [hord0] at hord_eq
    exact Nat.cast_eq_zero.mp hord_eq.symm
  · by_contra hne
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hne
    simp only [Complex.ofReal_re] at hre
    exact hstrip hre

/-- Over `E = ℚ`, any simple real zero `β₀` of `ζ_L` for `L / ℚ` abelian corresponds to a unique
**nontrivial** quadratic character `χ₀ ≠ 1`, `χ₀ ^ 2 = 1`. -/
theorem loAbelian_nontrivial_quadratic_over_rat_of_simple_real_zero (L : Type)
    [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (β₀ : ℝ) (hmult : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) = 1) :
    ∃ χ₀ : (L ≃ₐ[ℚ] L) →* ℂˣ,
      heckeZeroMult (primitiveArtinCharacter ℚ L χ₀) (β₀ : ℂ) = 1 ∧
      χ₀ ≠ 1 ∧
      χ₀ ^ 2 = 1 ∧
      (∀ χ : (L ≃ₐ[ℚ] L) →* ℂˣ, χ ≠ χ₀ →
        heckeZeroMult (primitiveArtinCharacter ℚ L χ) (β₀ : ℂ) = 0) := by
  obtain ⟨χ₀, hχ₀_mult, hχ₀_uniq⟩ :=
    loAbelian_existsUnique_artinChar_of_simple_real_zero ℚ L β₀ hmult
  have hquad := loAbelian_quadratic_of_unique_artinChar_real_zero ℚ L β₀ hmult
    (by omega : heckeZeroMult (primitiveArtinCharacter ℚ L χ₀) (β₀ : ℂ) ≠ 0)
  have hne1 : χ₀ ≠ 1 := hquad.2.2.2 (loAbelian_heckeZeroMult_rat_ofReal_eq_zero β₀)
  exact ⟨χ₀, hχ₀_mult, hne1, hquad.2.1, hχ₀_uniq⟩

end QuadraticCharacterIdentification

end NumberField.StarkLagarias

end
