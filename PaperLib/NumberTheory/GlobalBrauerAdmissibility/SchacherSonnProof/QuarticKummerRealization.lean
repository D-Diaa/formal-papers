module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.QuarticKummerHelpers

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicQuarticKummer
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm

/-!
# Quartic Kummer Realizations ($C_3 \to A_4$ and $S_3 \to S_4$) for Sonn's Theorem

This module constructs totally real Galois biquadratic Kummer extensions lifting a cyclic cubic
extension $K_3 / \mathbb{Q}$ to an $A_4$-extension $K_4 / \mathbb{Q}$ and lifting an
$S_3$-extension $K_6 / \mathbb{Q}$ (over a real quadratic base $E_2 = \mathbb{Q}(\sqrt{\ell_1
\ell_2})$) to an $S_4$-extension $K_4 / \mathbb{Q}$, with complete local ramification and
splitting control for J. Sonn's rational admissibility theorem (*$\mathbb{Q}$-admissibility of
solvable groups*, Journal of Algebra **84** (1983), 411–419).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.ker_alternatingGroupFourZModThreeHom_eq_subgroupOf`
- `TauCeti.Algebra.SchacherSonnProof.exists_quartic_kummer_over_c3`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
  Polynomial
open scoped NumberField AdicCompletionExtension Pointwise ValuativeRel nonZeroDivisors

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Public Kernel Identity and Local Valuation Helpers -/

/-- Public lemma verifying the kernel identity of `TauCeti.alternatingGroupFourZModThreeHom`. -/
theorem ker_alternatingGroupFourZModThreeHom_eq_subgroupOf :
    TauCeti.alternatingGroupFourZModThreeHom.ker =
      TauCeti.symmetricGroupFourMatchingHom.ker.subgroupOf (alternatingGroup (Fin 4)) := by
  rw [TauCeti.ker_alternatingGroupFourZModThreeHom, TauCeti.ker_symmetricGroupFourMatchingHom]
  ext x
  simp [Subgroup.mem_subgroupOf]

/-! ### 2. Quartic Kummer Realization over `C₃` (`C₃ → A₄`) -/

private lemma intValuation_eq_exp_neg_one_of_dvd_not_sq
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0)
    (hdvd : v.asIdeal ∣ Ideal.span {x}) (hnotsq : ¬ v.asIdeal ^ 2 ∣ Ideal.span {x}) :
    v.intValuation x = WithZero.exp (-1 : ℤ) := by
  have hlt1 : v.intValuation x < 1 := (v.intValuation_lt_one_iff_dvd x).mpr hdvd
  have hnot_le2 : ¬ v.intValuation x ≤ WithZero.exp (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, v.intValuation_le_pow_iff_dvd]
    exact hnotsq
  have hv_ne : v.intValuation x ≠ 0 := v.intValuation_ne_zero x hx
  let m : ℤ := Multiplicative.toAdd (WithZero.unzero hv_ne)
  have hm : v.intValuation x = WithZero.exp m := (WithZero.coe_unzero hv_ne).symm
  rw [hm] at hlt1 hnot_le2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt1
  rw [WithZero.exp_le_exp, not_le] at hnot_le2
  exact congrArg WithZero.exp (by omega)

private lemma intValuation_prod_primes_single
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {x : R} (hx : x ≠ 0) (v₁ v₂ v₃ : HeightOneSpectrum R)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (hspan : Ideal.span {x} = v₁.asIdeal * v₂.asIdeal * v₃.asIdeal) :
    v₁.intValuation x = WithZero.exp (-1 : ℤ) := by
  refine intValuation_eq_exp_neg_one_of_dvd_not_sq v₁ hx
    ⟨v₂.asIdeal * v₃.asIdeal, by rw [hspan, mul_assoc]⟩ fun hsq ↦ ?_
  obtain ⟨I, hI⟩ := hsq
  have hne1 : v₁.asIdeal ≠ ⊥ := v₁.ne_bot
  have heq : v₁.asIdeal * (v₂.asIdeal * v₃.asIdeal) = v₁.asIdeal * (v₁.asIdeal * I) := by
    calc v₁.asIdeal * (v₂.asIdeal * v₃.asIdeal) = Ideal.span {x} := by rw [hspan, mul_assoc]
      _ = v₁.asIdeal ^ 2 * I := hI
      _ = v₁.asIdeal * (v₁.asIdeal * I) := by ring
  have hmul_eq : v₂.asIdeal * v₃.asIdeal = v₁.asIdeal * I :=
    mul_left_cancel₀ hne1 heq
  have hle : v₂.asIdeal * v₃.asIdeal ≤ v₁.asIdeal := by
    rw [hmul_eq]; exact Ideal.mul_le_left (I := v₁.asIdeal) (J := I)
  rcases v₁.isPrime.mul_le.mp hle with h2 | h3
  · exact h12 (HeightOneSpectrum.ext (v₂.isMaximal.eq_of_le v₁.isPrime.ne_top h2).symm)
  · exact h13 (HeightOneSpectrum.ext (v₃.isMaximal.eq_of_le v₁.isPrime.ne_top h3).symm)

private lemma nonsquare_neg_one_quotient_of_inertiaDeg_eq_one
    {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (𝔭 : HeightOneSpectrum (𝓞 K))
    [h_over : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hf1 : 𝔭.asIdeal.inertiaDeg ℤ = 1) :
    ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal (-1 : 𝓞 K)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let Fp := ℤ ⧸ Ideal.span {(p : ℤ)}
  let kP := 𝓞 K ⧸ 𝔭.asIdeal
  let _ : Field Fp := Ideal.Quotient.field _
  let _ : Field kP := Ideal.Quotient.field _
  have hf_inj : Function.Injective (algebraMap Fp kP) := RingHom.injective _
  have hfin : Module.finrank Fp kP = 1 := by
    have heq := Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) 𝔭.asIdeal
    rw [hf1] at heq; exact heq.symm
  have htop : LinearMap.range (_root_.Algebra.linearMap Fp kP) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [LinearMap.finrank_range_of_inj hf_inj, hfin, Module.finrank_self])
  intro ⟨y, hy⟩
  obtain ⟨c, hc⟩ := htop ▸ (Submodule.mem_top : y ∈ ⊤)
  have hc' : algebraMap Fp kP c = y := hc
  have hneg1 : algebraMap Fp kP (-1) = Ideal.Quotient.mk 𝔭.asIdeal (-1 : 𝓞 K) := by
    rw [map_neg, map_one, map_neg, map_one]
  have hsq_Fp : c * c = -1 := hf_inj (by rw [map_mul, hc', ← hy, hneg1])
  let eZ : Fp ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  have hsq_ZMod : IsSquare (-1 : ZMod p) :=
    ⟨eZ c, by rw [← map_mul, hsq_Fp, map_neg, map_one]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq_ZMod) hp4

private lemma ramificationIdx_mul_inertiaDeg_le_finrank_field
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (W : Ideal (𝓞 M)) [W.IsPrime] :
    W.ramificationIdx (𝓞 F) * W.inertiaDeg (𝓞 F) ≤ Module.finrank F M := by
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M)]
  exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 F) W

private lemma biquadratic_local_v4_deg_le_four
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    (α₁ : 𝓞 K) {r₀ r₁ : SeparableClosure ℚ}
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ))
    (M₀ L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ M₀]
    (hM₀ : M₀ = quarticQuadExt K r₀)
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁)
    (hKM₀ : K ≤ M₀) (hM₀L : M₀ ≤ L) (hKL : K ≤ L)
    (hdegM₀_eq2 : let _ : _root_.Algebra K M₀ := (IntermediateField.inclusion hKM₀).toAlgebra
      Module.finrank K M₀ = 2) :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K L ≤ 4 := by
  intro _
  let _ : _root_.Algebra K M₀ := (IntermediateField.inclusion hKM₀).toAlgebra
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  have _ : IsScalarTower K M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hL_eq : L = quarticQuadExt M₀ r₁ := by
    rw [hL_eq_sup, hM₀]
    exact sup_quarticQuadExt_eq_second K r₀ r₁
  let α₁_M₀ : M₀ := algebraMap K M₀ (α₁ : K)
  have hr₁_M₀ : r₁ ^ 2 = (α₁_M₀ : SeparableClosure ℚ) := hr₁
  obtain ⟨_, hdeg_step, _, _⟩ := quarticQuadStepProps M₀ hr₁_M₀
  let L' := quarticQuadExt M₀ r₁
  let _ : _root_.Algebra M₀ L' :=
    (IntermediateField.inclusion (le_quarticQuadExt M₀ r₁)).toAlgebra
  let eLL' : L' ≃ₐ[M₀] L :=
    { toFun := fun x ↦ ⟨x.1, hL_eq.symm.le x.2⟩
      invFun := fun x ↦ ⟨x.1, hL_eq.le x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hdegM₀L : Module.finrank M₀ L ≤ 2 :=
    (LinearEquiv.finrank_eq eLL'.toLinearEquiv).symm ▸ hdeg_step
  have _ : Module.Free K M₀ := Module.Free.of_divisionRing K M₀
  have _ : Module.Free M₀ L := Module.Free.of_divisionRing M₀ L
  rw [← @Module.finrank_mul_finrank K M₀ L _ _ _ _ _ _ _ _ _, hdegM₀_eq2]
  exact Nat.mul_le_mul_left 2 hdegM₀L

private lemma biquadratic_local_v4_at_split_prime
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    [NumberField K]
    (α₀ α₁ : 𝓞 K) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [NumberField L]
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁)
    {p : ℕ} (hp : p.Prime)
    (𝔭 : HeightOneSpectrum (𝓞 K))
    [h𝔭_over : 𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal]
    (he_K : 𝔭.asIdeal.ramificationIdx ℤ = 1) (hf_K : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hnsq₀ : ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal α₀))
    (hval₁ : 𝔭.intValuation α₁ = WithZero.exp (-1 : ℤ)) :
    let hKL : K ≤ L := hL_eq_sup ▸
      (le_quarticQuadExt K r₀).trans (le_sup_left : quarticQuadExt K r₀ ≤ _)
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K L = 4 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧
        w.asIdeal.inertiaDeg ℤ = 2 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion L) = 4 := by
  intro hKL _
  let M₀ := quarticQuadExt K r₀
  let M₁ := quarticQuadExt K r₁
  have hM₀L : M₀ ≤ L := hL_eq_sup ▸ le_sup_left
  have hM₁L : M₁ ≤ L := hL_eq_sup ▸ le_sup_right
  have _ : FiniteDimensional ℚ M₀ := (quarticQuadStepProps K hr₀).1
  have _ : FiniteDimensional ℚ M₁ := (quarticQuadStepProps K hr₁).1
  have _ : NumberField M₀ := NumberField.of_module_finite ℚ M₀
  have _ : NumberField M₁ := NumberField.of_module_finite ℚ M₁
  let _ : _root_.Algebra K M₀ := (IntermediateField.inclusion (le_quarticQuadExt K r₀)).toAlgebra
  let _ : _root_.Algebra K M₁ := (IntermediateField.inclusion (le_quarticQuadExt K r₁)).toAlgebra
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  let _ : _root_.Algebra M₁ L := (IntermediateField.inclusion hM₁L).toAlgebra
  have _ : IsScalarTower K M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K M₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 M₀) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 M₁) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  obtain ⟨W₀, hW₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) 𝔭
  have _ : W₀.asIdeal.LiesOver 𝔭.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hW₀.symm⟩
  let Q₀ : HeightOneSpectrum (𝓞 M₀) := W₀.under (𝓞 M₀)
  let Q₁ : HeightOneSpectrum (𝓞 M₁) := W₀.under (𝓞 M₁)
  have _ : W₀.asIdeal.LiesOver Q₀.asIdeal := ⟨rfl⟩
  have _ : W₀.asIdeal.LiesOver Q₁.asIdeal := ⟨rfl⟩
  have _ : Q₀.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    change 𝔭.asIdeal = (W₀.asIdeal.under (𝓞 M₀)).under (𝓞 K)
    rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := W₀.asIdeal) (p := 𝔭.asIdeal)⟩
  have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    change 𝔭.asIdeal = (W₀.asIdeal.under (𝓞 M₁)).under (𝓞 K)
    rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := W₀.asIdeal) (p := 𝔭.asIdeal)⟩
  obtain ⟨_, hdeg₀, hr₀M₀, _⟩ := quarticQuadStepProps K hr₀
  obtain ⟨_, hdeg₁, hr₁M₁, _⟩ := quarticQuadStepProps K hr₁
  let r₀_int : 𝓞 M₀ := ⟨⟨r₀, IntermediateField.mem_adjoin_simple_self K r₀⟩,
    IsIntegral.of_pow two_pos (by
      rw [hr₀M₀]
      exact (NumberField.RingOfIntegers.isIntegral_coe α₀).map (IsScalarTower.toAlgHom ℤ K M₀))⟩
  have hr₀_sq_int : r₀_int ^ 2 = algebraMap (𝓞 K) (𝓞 M₀) α₀ := by
    apply NumberField.RingOfIntegers.ext
    change ((⟨r₀, IntermediateField.mem_adjoin_simple_self K r₀⟩ : M₀) ^ 2) =
      (algebraMap (𝓞 K) (𝓞 M₀) α₀ : M₀)
    exact hr₀M₀
  obtain ⟨hdegM₀_eq2, _, hfQ₀⟩ :=
    inertiaDeg_eq_two_of_sqrt_nonsquare_residue hdeg₀ hr₀_sq_int hnsq₀ Q₀.asIdeal
  obtain ⟨_, heQ₁, _⟩ :=
    ramificationIdx_eq_two_of_sqrt_odd_valuation hdeg₁ hr₁M₁ 𝔭 0 (by simpa using hval₁) Q₁
  have heW₀_K : 2 ∣ W₀.asIdeal.ramificationIdx (𝓞 K) := by
    rw [Ideal.ramificationIdx_tower (R := 𝓞 K) Q₁.asIdeal W₀.asIdeal, heQ₁]
    exact dvd_mul_right 2 _
  have hfW₀_K : 2 ∣ W₀.asIdeal.inertiaDeg (𝓞 K) := by
    rw [Ideal.inertiaDeg_tower (R := 𝓞 K) Q₀.asIdeal W₀.asIdeal, hfQ₀]
    exact dvd_mul_right 2 _
  have hKL_le4 : Module.finrank K L ≤ 4 :=
    biquadratic_local_v4_deg_le_four K α₁ hr₁ M₀ L rfl hL_eq_sup (le_quarticQuadExt K r₀)
      hM₀L hKL hdegM₀_eq2
  have he_ge : 2 ≤ W₀.asIdeal.ramificationIdx (𝓞 K) :=
    Nat.le_of_dvd (W₀.asIdeal.ramificationIdx_pos (𝓞 K)) heW₀_K
  have hf_ge : 2 ≤ W₀.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.le_of_dvd (W₀.asIdeal.inertiaDeg_pos (𝓞 K)) hfW₀_K
  have hef_le : W₀.asIdeal.ramificationIdx (𝓞 K) * W₀.asIdeal.inertiaDeg (𝓞 K) ≤
      Module.finrank K L :=
    ramificationIdx_mul_inertiaDeg_le_finrank_field W₀.asIdeal
  have hmul4 : 4 ≤ W₀.asIdeal.ramificationIdx (𝓞 K) * W₀.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_le_mul he_ge hf_ge
  have hKL_eq4 : Module.finrank K L = 4 :=
    le_antisymm hKL_le4 (hmul4.trans hef_le)
  have hef_le4 : W₀.asIdeal.ramificationIdx (𝓞 K) * W₀.asIdeal.inertiaDeg (𝓞 K) ≤ 4 :=
    hKL_eq4 ▸ hef_le
  have heW₀_eq2 : W₀.asIdeal.ramificationIdx (𝓞 K) = 2 := by
    rcases Nat.lt_or_eq_of_le he_ge with hlt | heq
    · have : 3 * 2 ≤ W₀.asIdeal.ramificationIdx (𝓞 K) * W₀.asIdeal.inertiaDeg (𝓞 K) :=
        Nat.mul_le_mul hlt hf_ge
      omega
    · exact heq.symm
  have hfW₀_eq2 : W₀.asIdeal.inertiaDeg (𝓞 K) = 2 := by
    have h2f : 2 * W₀.asIdeal.inertiaDeg (𝓞 K) ≤ 4 := by
      calc 2 * W₀.asIdeal.inertiaDeg (𝓞 K)
          = W₀.asIdeal.ramificationIdx (𝓞 K) * W₀.asIdeal.inertiaDeg (𝓞 K) := by rw [heW₀_eq2]
        _ ≤ 4 := hef_le4
    omega
  have _ : W₀.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal :=
    Ideal.LiesOver.trans W₀.asIdeal 𝔭.asIdeal (ratPrimePlace p hp).asIdeal
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp 𝔭.asIdeal).mpr h𝔭_over
  have _ : W₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans W₀.asIdeal 𝔭.asIdeal (Ideal.span {(p : ℤ)})
  have heW₀_Z : W₀.asIdeal.ramificationIdx ℤ = 2 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) 𝔭.asIdeal W₀.asIdeal, he_K, heW₀_eq2, one_mul]
  have hfW₀_Z : W₀.asIdeal.inertiaDeg ℤ = 2 := by
    rw [Ideal.inertiaDeg_tower (R := ℤ) 𝔭.asIdeal W₀.asIdeal, hf_K, hfW₀_eq2, one_mul]
  refine ⟨hKL_eq4, fun w hw_over ↦ ?_⟩
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp w.asIdeal).mpr hw_over
  obtain ⟨τ, hτ_eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
    W₀.asIdeal w.asIdeal (L ≃ₐ[ℚ] L)
  have he_w : w.asIdeal.ramificationIdx ℤ = 2 := by
    rw [← hτ_eq, Ideal.ramificationIdx_smul, heW₀_Z]
  have hf_w : w.asIdeal.inertiaDeg ℤ = 2 := by
    rw [← hτ_eq, Ideal.inertiaDeg_smul, hfW₀_Z]
  have hfin_w :
      Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion L) = 4 := by
    rw [← (ratPrimePlace p hp).card_stabilizer_eq_finrank_adicCompletion w,
      Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, he_w, hf_w]
  exact ⟨he_w, hf_w, hfin_w⟩

private lemma biquadratic_noncentral_action
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (α₀ α₁ : K) (hα₀ : α₀ ≠ 0) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (α₀ : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = (α₁ : SeparableClosure ℚ))
    (σ : K ≃ₐ[ℚ] K) (hσα₀ : σ α₀ = α₁)
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁)
    (hKL : K ≤ L)
    (hKL_deg : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      Module.finrank K L = 4) :
    let res := (IntermediateField.inclusion hKL).restrictNormalHom
    ∃ g : L ≃ₐ[ℚ] L, ∃ n ∈ res.ker, g * n * g⁻¹ ≠ n := by
  intro res
  let r₀_L : L := ⟨r₀, (hL_eq_sup ▸ (le_sup_left : quarticQuadExt K r₀ ≤ _))
    (IntermediateField.mem_adjoin_simple_self K r₀)⟩
  let r₁_L : L := ⟨r₁, (hL_eq_sup ▸ (le_sup_right : quarticQuadExt K r₁ ≤ _))
    (IntermediateField.mem_adjoin_simple_self K r₁)⟩
  obtain ⟨n₀, hn₀_res, hn₀_r₀, hn₀_r₁⟩ :=
    quarticBiquadraticKerInvolution K α₀ α₁ hr₀ hr₁ L hL_eq_sup hKL hKL_deg r₀_L r₁_L rfl rfl
  have hres_surj : Function.Surjective res :=
    AlgHom.restrictNormalHom_surjective (IntermediateField.inclusion hKL)
  obtain ⟨g₀, hg₀⟩ := hres_surj σ
  have hg₀_r₀ : g₀ r₀_L = r₁_L ∨ g₀ r₀_L = -r₁_L := by
    have hsq : (g₀ r₀_L) ^ 2 = r₁_L ^ 2 := by
      rw [← map_pow, show r₀_L ^ 2 = IntermediateField.inclusion hKL α₀ from Subtype.ext hr₀,
        show r₁_L ^ 2 = IntermediateField.inclusion hKL α₁ from Subtype.ext hr₁]
      have hcomm : res g₀ α₀ = σ α₀ := congrArg (fun φ : K ≃ₐ[ℚ] K ↦ φ α₀) hg₀
      have hcomm2 : IntermediateField.inclusion hKL (res g₀ α₀) =
          g₀ (IntermediateField.inclusion hKL α₀) :=
        AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hKL) g₀ α₀
      rw [← hcomm2, hcomm, hσα₀]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  refine ⟨g₀⁻¹, n₀, MonoidHom.mem_ker.mpr hn₀_res, fun hcomm ↦ ?_⟩
  have hval := AlgEquiv.ext_iff.mp hcomm r₀_L
  change g₀⁻¹ (n₀ (g₀ r₀_L)) = n₀ r₀_L at hval
  rw [hn₀_r₀] at hval
  have hneg_r₀ : g₀⁻¹ (n₀ (g₀ r₀_L)) = -r₀_L := by
    rcases hg₀_r₀ with h | h
    · rw [h, hn₀_r₁, map_neg, ← h]; exact neg_inj.mpr (g₀.symm_apply_apply r₀_L)
    · rw [h, map_neg, hn₀_r₁, neg_neg, ← neg_eq_iff_eq_neg.mpr h, map_neg]
      exact neg_inj.mpr (g₀.symm_apply_apply r₀_L)
  rw [hneg_r₀] at hval
  have hr₀_zero : r₀_L = 0 :=
    (mul_eq_zero.mp (show (2 : L) * r₀_L = 0 by linear_combination -hval)).resolve_left
      (by norm_num)
  exact hα₀ (Subtype.ext (by
    rw [← hr₀, show r₀ = 0 from congrArg Subtype.val hr₀_zero, zero_pow (by decide)]; rfl))

private lemma c3_ramified_prime_finrank_eq_three
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    [NumberField K₃]
    (hK₃_card : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 3)
    {p : ℕ} (hp : p.Prime) (hnot : ¬ IsUnramifiedAtPrime K₃ p)
    (u₃ : HeightOneSpectrum (𝓞 K₃)) (hu₃ : u₃.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal) :
    Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (u₃.adicCompletion K₃) = 3 := by
  have hu₃_span : u₃.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp u₃.asIdeal).mpr hu₃
  rw [← (ratPrimePlace p hp).card_stabilizer_eq_finrank_adicCompletion u₃]
  have hdvd3 : Nat.card (MulAction.stabilizer (K₃ ≃ₐ[ℚ] K₃) u₃.asIdeal) ∣ 3 :=
    hK₃_card ▸ Subgroup.card_subgroup_dvd_card _
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
  · exfalso
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) u₃.asIdeal,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int] at h1
    have he1 : u₃.asIdeal.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right h1
    apply hnot
    rw [isUnramifiedAtPrime_iff]
    dsimp only
    intro P hP hP_over
    have _ : P.IsPrime := hP
    have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_over
    have hP_rat : P.LiesOver (ratPrimePlace p hp).asIdeal :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp P).mp hP_over
    obtain ⟨τ, hτ_eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
      u₃.asIdeal P (K₃ ≃ₐ[ℚ] K₃)
    have heP : P.ramificationIdx ℤ = 1 := by rw [← hτ_eq, Ideal.ramificationIdx_smul, he1]
    exact Ideal.ramificationIdx_eq_one_iff.mp heP
  · exact h3

private lemma exists_c3_split_primes_pair
    (B : Finset ℕ) (K₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃] [NumberField K₃]
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2) :
    let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
    let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
    ∃ (ℓ₁ ℓ₂ : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
      (𝔭₁ 𝔭₂ : HeightOneSpectrum (𝓞 K₃)),
      ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3 ∧
      ℓ₁ ∉ S_ram ∧ ℓ₂ ∉ S_ram ∧
      𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
      𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
      𝔭₁.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₁.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₂.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₂.asIdeal.inertiaDeg ℤ = 1 ∧
      quarticSmulSpec σ 𝔭₁ ≠ 𝔭₁ ∧ quarticSmulSpec (σ ^ 2) 𝔭₁ ≠ 𝔭₁ ∧
      quarticSmulSpec σ 𝔭₁ ≠ quarticSmulSpec (σ ^ 2) 𝔭₁ ∧
      quarticSmulSpec σ 𝔭₂ ≠ 𝔭₂ ∧ quarticSmulSpec (σ ^ 2) 𝔭₂ ≠ 𝔭₂ ∧
      quarticSmulSpec σ 𝔭₂ ≠ quarticSmulSpec (σ ^ 2) 𝔭₂ := by
  classical
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  have hσ_cube : σ ^ 3 = 1 := by
    apply e₃.injective; rw [map_pow, map_one, e₃.apply_symm_apply]; decide
  have hσ_ne1 : σ ≠ 1 := fun h ↦ by
    have h1 : (e₃ σ : Multiplicative (ZMod 3)) = (e₃ (1 : K₃ ≃ₐ[ℚ] K₃) : Multiplicative (ZMod 3)) :=
      congrArg (fun φ : K₃ ≃ₐ[ℚ] K₃ ↦ e₃ φ) h
    rw [e₃.apply_symm_apply, MulEquiv.map_one] at h1
    exact absurd h1 (by decide)
  let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
  have hunr4 : ∀ p : ℕ, p.Prime → p ∣ 4 → IsUnramifiedAtPrime K₃ p := fun p hp hdvd ↦ by
    have hp2 : p = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd p
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd))).resolve_left hp.ne_one
    exact hp2 ▸ hK₃_2
  obtain ⟨q_seq, hq_prime, hq_mono, hq_notB, -, hq_mod4, hq_unr, hq_frob⟩ :=
    exists_chebotarev_prime_seq_of_unramified K₃ 1 (M := 4) (by decide) hunr4 (-1 : (ZMod 4)ˣ)
      (B ∪ {2, 3} ∪ S_ram) ∅
  let ℓ₁ := q_seq 0; let ℓ₂ := q_seq 1
  have hℓ₁ : ℓ₁.Prime := hq_prime 0; have hℓ₂ : ℓ₂.Prime := hq_prime 1
  have hℓ_ne : ℓ₁ ≠ ℓ₂ := (hq_mono (by decide : 0 < 1)).ne
  have hℓ_avoid : ∀ i ∈ ({0, 1} : Finset ℕ),
      q_seq i ∉ B ∧ q_seq i ≠ 2 ∧ q_seq i ≠ 3 ∧ q_seq i ∉ S_ram ∧
      3 < q_seq i ∧ (q_seq i) % 4 = 3 := by
    intro i _
    have hnot := hq_notB i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨⟨hB_i, h2_i, h3_i⟩, hram_i⟩ := hnot
    have hge2 := (hq_prime i).two_le
    have hz : ((q_seq i : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by rw [hq_mod4 i]; decide
    have hval := congrArg ZMod.val hz
    have h1 : ((q_seq i : ℕ) : ZMod 4).val = q_seq i % 4 := ZMod.val_natCast (n := 4) (q_seq i)
    have h2 : ((3 : ℕ) : ZMod 4).val = 3 := by decide
    have hmod3 : q_seq i % 4 = 3 := by rw [← h1, hval, h2]
    exact ⟨hB_i, h2_i, h3_i, hram_i, by omega, hmod3⟩
  obtain ⟨hℓ₁_B, hℓ₁_ne2, -, hℓ₁_ram, hℓ₁_gt3, hℓ₁_mod4⟩ := hℓ_avoid 0 (by simp)
  obtain ⟨hℓ₂_B, hℓ₂_ne2, -, hℓ₂_ram, hℓ₂_gt3, hℓ₂_mod4⟩ := hℓ_avoid 1 (by simp)
  have hsplit_prime : ∀ i : ℕ,
      ∃ 𝔭 : HeightOneSpectrum (𝓞 K₃),
        𝔭.asIdeal.LiesOver (ratPrimePlace (q_seq i) (hq_prime i)).asIdeal ∧
        𝔭.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1 ∧
        quarticSmulSpec σ 𝔭 ≠ 𝔭 ∧ quarticSmulSpec (σ ^ 2) 𝔭 ≠ 𝔭 ∧
          quarticSmulSpec σ 𝔭 ≠ quarticSmulSpec (σ ^ 2) 𝔭 := by
    intro i
    obtain ⟨𝔭, h𝔭_over, h𝔭_frob⟩ := hq_frob i
    have _ : 𝔭.asIdeal.LiesOver (ratPrimePlace (q_seq i) (hq_prime i)).asIdeal := h𝔭_over
    have _ : 𝔭.asIdeal.LiesOver (Ideal.span {((q_seq i) : ℤ)}) :=
      (liesOver_span_iff_liesOver_ratPrimePlace (hq_prime i) 𝔭.asIdeal).mpr h𝔭_over
    have hunr_i : _root_.Algebra.IsUnramifiedAt ℤ 𝔭.asIdeal :=
      (isUnramifiedAtPrime_iff K₃ (q_seq i)).mp (hq_unr i) 𝔭.asIdeal inferInstance inferInstance
    have he1 : 𝔭.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_iff.mpr hunr_i
    have _ : _root_.Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal := by
      rw [← Ideal.ramificationIdx_eq_one_iff, Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
      exact he1
    have hf1 : 𝔭.asIdeal.inertiaDeg ℤ = 1 := by
      rw [Ideal.inertiaDeg_eq_orderOf 𝔭.asIdeal
        ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff (1 : K₃ ≃ₐ[ℚ] K₃) 𝔭.asIdeal).mp h𝔭_frob),
        orderOf_one]
    have hstab_bot : MulAction.stabilizer (K₃ ≃ₐ[ℚ] K₃) 𝔭.asIdeal = ⊥ := Subgroup.card_eq_one.mp (by
      rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) 𝔭.asIdeal,
        Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
        Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, he1, hf1, mul_one])
    have hne_σ : quarticSmulSpec σ 𝔭 ≠ 𝔭 := fun h ↦ hσ_ne1 (by
      have hm := MulAction.mem_stabilizer_iff.mpr (congrArg HeightOneSpectrum.asIdeal h)
      rwa [hstab_bot, Subgroup.mem_bot] at hm)
    have hne_σ2 : quarticSmulSpec (σ ^ 2) 𝔭 ≠ 𝔭 := fun h ↦ hσ_ne1 (by
      have hm := MulAction.mem_stabilizer_iff.mpr (congrArg HeightOneSpectrum.asIdeal h)
      rw [hstab_bot, Subgroup.mem_bot] at hm
      calc σ = (σ ^ 2) ^ 2 * (σ ^ 3)⁻¹ := by group
        _ = 1 := by rw [hm, hσ_cube]; simp)
    have hne_12 : quarticSmulSpec σ 𝔭 ≠ quarticSmulSpec (σ ^ 2) 𝔭 := fun h ↦ hne_σ (by
      have h' := congrArg (quarticSmulSpec σ⁻¹) h
      rw [← quarticSmulSpec_mul, ← quarticSmulSpec_mul, inv_mul_cancel, quarticSmulSpec_one,
        show σ⁻¹ * σ ^ 2 = σ by group] at h'
      exact h'.symm)
    exact ⟨𝔭, h𝔭_over, he1, hf1, hne_σ, hne_σ2, hne_12⟩
  obtain ⟨𝔭₁, h𝔭₁_over, he_𝔭₁, hf_𝔭₁, h𝔭₁_σ, h𝔭₁_σ2, h𝔭₁_12⟩ := hsplit_prime 0
  obtain ⟨𝔭₂, h𝔭₂_over, he_𝔭₂, hf_𝔭₂, h𝔭₂_σ, h𝔭₂_σ2, h𝔭₂_12⟩ := hsplit_prime 1
  exact ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, 𝔭₁, 𝔭₂, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4,
    hℓ₁_ram, hℓ₂_ram, h𝔭₁_over, h𝔭₂_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    h𝔭₁_σ, h𝔭₁_σ2, h𝔭₁_12, h𝔭₂_σ, h𝔭₂_σ2, h𝔭₂_12⟩

private lemma c3_split_primes_crt_setup
    (B : Finset ℕ) (K₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃] [NumberField K₃]
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2) :
    let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
    let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
    let P_ram : ℕ := ∏ p ∈ S_ram, p
    let J_mod : Ideal (𝓞 K₃) := Ideal.span {((8 * P_ram : ℕ) : 𝓞 K₃)}
    ∃ (ℓ₁ ℓ₂ : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
      (𝔭₁ 𝔭₂ : HeightOneSpectrum (𝓞 K₃)) (c₀ : 𝓞 K₃),
      ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3 ∧
      𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
      𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
      𝔭₁.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₁.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₂.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₂.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₁ ≠ 𝔭₂ ∧ c₀ ≠ 0 ∧ NumberField.IsTotallyPositive (c₀ : K₃) ∧
      c₀ ∈ 𝔭₁.asIdeal ∧ c₀ ∈ 𝔭₂.asIdeal ∧
      c₀ - 1 ∈ (quarticSmulSpec σ 𝔭₁).asIdeal ∧
      c₀ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal ∧
      c₀ - 1 ∈ (quarticSmulSpec σ 𝔭₂).asIdeal ∧
      c₀ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal ∧
      c₀ - 1 ∈ J_mod := by
  classical
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
  have hS_ram_mem : ∀ p : ℕ, p ∈ S_ram ↔ p.Prime ∧ ¬ IsUnramifiedAtPrime K₃ p := fun p ↦ by
    rw [Set.Finite.mem_toFinset, NumberField.mem_ramifiedPrimes_iff, isUnramifiedAtPrime_iff]
  obtain ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, 𝔭₁, 𝔭₂, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B,
    hℓ₁_mod4, hℓ₂_mod4, hℓ₁_ram, hℓ₂_ram, h𝔭₁_over, h𝔭₂_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    h𝔭₁_σ, h𝔭₁_σ2, h𝔭₁_12, h𝔭₂_σ, h𝔭₂_σ2, h𝔭₂_12⟩ :=
    exists_c3_split_primes_pair B K₃ e₃ hK₃_2
  let P_ram : ℕ := ∏ p ∈ S_ram, p
  have hP_ram_pos : 0 < P_ram := Finset.prod_pos fun p hp ↦ ((hS_ram_mem p).mp hp).1.pos
  let m_mod : ℕ := 8 * P_ram
  let J_mod : Ideal (𝓞 K₃) := Ideal.span {(m_mod : 𝓞 K₃)}
  have hJ_mod_ne : J_mod ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega))
  let v6 : Fin 6 → HeightOneSpectrum (𝓞 K₃)
    | 0 => 𝔭₁ | 1 => 𝔭₂ | 2 => quarticSmulSpec σ 𝔭₁
    | 3 => quarticSmulSpec (σ ^ 2) 𝔭₁ | 4 => quarticSmulSpec σ 𝔭₂
    | 5 => quarticSmulSpec (σ ^ 2) 𝔭₂
  have h_disj : ∀ (u v : HeightOneSpectrum (𝓞 K₃)),
      u.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal →
      v.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal → u ≠ v := fun u v hu hv heq ↦ by
    have h1 := hu.over; rw [heq, ← hv.over] at h1
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator (HeightOneSpectrum.ext h1)
    rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    exact hℓ_ne hgen
  have hv6_over : ∀ idx : Fin 6,
      ((v6 idx).asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
        (idx = 0 ∨ idx = 2 ∨ idx = 3)) ∨
      ((v6 idx).asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
        (idx = 1 ∨ idx = 4 ∨ idx = 5)) := by
    intro idx
    fin_cases idx
    · exact Or.inl ⟨h𝔭₁_over, Or.inl rfl⟩
    · exact Or.inr ⟨h𝔭₂_over, Or.inl rfl⟩
    · exact Or.inl ⟨quarticSmulSpec_liesOver σ 𝔭₁ hℓ₁ h𝔭₁_over, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨quarticSmulSpec_liesOver (σ ^ 2) 𝔭₁ hℓ₁ h𝔭₁_over, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨quarticSmulSpec_liesOver σ 𝔭₂ hℓ₂ h𝔭₂_over, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨quarticSmulSpec_liesOver (σ ^ 2) 𝔭₂ hℓ₂ h𝔭₂_over, Or.inr (Or.inr rfl)⟩
  have hv6_inj : Function.Injective v6 := by
    have h_l1_inj : ∀ i j : Fin 6,
        (i = 0 ∨ i = 2 ∨ i = 3) → (j = 0 ∨ j = 2 ∨ j = 3) → v6 i = v6 j → i = j := by
      rintro i j (rfl | rfl | rfl) (rfl | rfl | rfl) hij
      · rfl
      · exact False.elim (h𝔭₁_σ hij.symm)
      · exact False.elim (h𝔭₁_σ2 hij.symm)
      · exact False.elim (h𝔭₁_σ hij)
      · rfl
      · exact False.elim (h𝔭₁_12 hij)
      · exact False.elim (h𝔭₁_σ2 hij)
      · exact False.elim (h𝔭₁_12 hij.symm)
      · rfl
    have h_l2_inj : ∀ i j : Fin 6,
        (i = 1 ∨ i = 4 ∨ i = 5) → (j = 1 ∨ j = 4 ∨ j = 5) → v6 i = v6 j → i = j := by
      rintro i j (rfl | rfl | rfl) (rfl | rfl | rfl) hij
      · rfl
      · exact False.elim (h𝔭₂_σ hij.symm)
      · exact False.elim (h𝔭₂_σ2 hij.symm)
      · exact False.elim (h𝔭₂_σ hij)
      · rfl
      · exact False.elim (h𝔭₂_12 hij)
      · exact False.elim (h𝔭₂_σ2 hij)
      · exact False.elim (h𝔭₂_12 hij.symm)
      · rfl
    intro i j hij
    rcases hv6_over i with ⟨hi1, hiS⟩ | ⟨hi2, hiS⟩ <;>
      rcases hv6_over j with ⟨hj1, hjS⟩ | ⟨hj2, hjS⟩
    · exact h_l1_inj i j hiS hjS hij
    · exact absurd hij (h_disj _ _ hi1 hj2)
    · exact absurd hij.symm (h_disj _ _ hj1 hi2)
    · exact h_l2_inj i j hiS hjS hij
  have h_not_dvd_m : ∀ idx : Fin 6, (m_mod : 𝓞 K₃) ∉ (v6 idx).asIdeal := by
    intro idx hmem
    have hchk : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hgt : 3 < ℓ) (hram : ℓ ∉ S_ram)
        (u : HeightOneSpectrum (𝓞 K₃)), u.asIdeal.LiesOver (ratPrimePlace ℓ hℓ).asIdeal →
        (m_mod : 𝓞 K₃) ∈ u.asIdeal → False := by
      intro ℓ hℓ hgt hram u hu hm
      have _ : u.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
        (liesOver_span_iff_liesOver_ratPrimePlace hℓ u.asIdeal).mpr hu
      have hmz : (m_mod : ℤ) ∈ Ideal.span {(ℓ : ℤ)} :=
        (Ideal.mem_of_liesOver u.asIdeal (Ideal.span {(ℓ : ℤ)}) (m_mod : ℤ)).mpr (by simpa using hm)
      have hdvd : ℓ ∣ 8 * P_ram :=
        Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hmz)
      rcases hℓ.dvd_mul.mp hdvd with h8 | hP
      · have h2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 from h8)
        have : ℓ = 2 := (Nat.prime_two.eq_one_or_self_of_dvd _ h2).resolve_left hℓ.ne_one
        omega
      · obtain ⟨r, hr_mem, hr_dvd⟩ := Prime.exists_mem_finset_dvd hℓ.prime hP
        have hr_prime := ((hS_ram_mem r).mp hr_mem).1
        exact hram (((hr_prime.eq_one_or_self_of_dvd _ hr_dvd).resolve_left hℓ.ne_one) ▸ hr_mem)
    rcases hv6_over idx with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact hchk ℓ₁ hℓ₁ hℓ₁_gt3 hℓ₁_ram (v6 idx) hu hmem
    · exact hchk ℓ₂ hℓ₂ hℓ₂_gt3 hℓ₂_ram (v6 idx) hu hmem
  let J_crt : Fin 7 → Ideal (𝓞 K₃)
    | 0 => (v6 0).asIdeal | 1 => (v6 1).asIdeal | 2 => (v6 2).asIdeal
    | 3 => (v6 3).asIdeal | 4 => (v6 4).asIdeal | 5 => (v6 5).asIdeal | 6 => J_mod
  have hJ_crt_eq : ∀ i : Fin 6, J_crt i.castSucc = (v6 i).asIdeal := fun i ↦ by
    rcases i with ⟨i, hi⟩
    interval_cases i <;> rfl
  have hJ_ne : ∀ idx : Fin 7, J_crt idx ≠ ⊥ := by
    intro idx
    rcases Fin.eq_castSucc_or_eq_last idx with ⟨i, rfl⟩ | rfl
    · rw [hJ_crt_eq i]; exact (v6 i).ne_bot
    · exact hJ_mod_ne
  have hJ_cop : Pairwise (Function.onFun IsCoprime J_crt) := by
    have hsnoc := quarticPairwiseIsCoprimeSnocSpan v6 hv6_inj h_not_dvd_m
    have heq : ∀ idx : Fin 7,
        J_crt idx = Fin.snoc (α := fun _ ↦ Ideal (𝓞 K₃)) (fun k ↦ (v6 k).asIdeal) J_mod idx :=
      fun idx ↦ by
        refine Fin.lastCases ?_ (fun k ↦ ?_) idx
        · exact (Fin.snoc_last (α := fun _ ↦ Ideal (𝓞 K₃)) J_mod (fun k ↦ (v6 k).asIdeal)).symm
        · rw [hJ_crt_eq k]
          exact (Fin.snoc_castSucc (α := fun _ ↦ Ideal (𝓞 K₃))
            J_mod (fun k ↦ (v6 k).asIdeal) k).symm
    intro i j hij
    change IsCoprime (J_crt i) (J_crt j)
    rw [heq i, heq j]
    exact hsnoc hij
  let r_crt : Fin 7 → 𝓞 K₃
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1
  obtain ⟨c₀, hc₀_ne, hc₀_pos, hc₀_crt⟩ := exists_isTotallyPositive_crt J_crt hJ_ne hJ_cop r_crt
  have hc₀_0 : c₀ ∈ 𝔭₁.asIdeal := by simpa [J_crt, r_crt, v6] using hc₀_crt 0
  have hc₀_1 : c₀ ∈ 𝔭₂.asIdeal := by simpa [J_crt, r_crt, v6] using hc₀_crt 1
  have hc₀_2 : c₀ - 1 ∈ (quarticSmulSpec σ 𝔭₁).asIdeal := by
    simpa [J_crt, r_crt, v6] using hc₀_crt 2
  have hc₀_3 : c₀ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal := by
    simpa [J_crt, r_crt, v6] using hc₀_crt 3
  have hc₀_4 : c₀ - 1 ∈ (quarticSmulSpec σ 𝔭₂).asIdeal := by
    simpa [J_crt, r_crt, v6] using hc₀_crt 4
  have hc₀_5 : c₀ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal := by
    simpa [J_crt, r_crt, v6] using hc₀_crt 5
  have hc₀_6 : c₀ - 1 ∈ J_mod := hc₀_crt 6
  exact ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, 𝔭₁, 𝔭₂, c₀, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B,
    hℓ₁_mod4, hℓ₂_mod4, h𝔭₁_over, h𝔭₂_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    h_disj _ _ h𝔭₁_over h𝔭₂_over, hc₀_ne, hc₀_pos,
    hc₀_0, hc₀_1, hc₀_2, hc₀_3, hc₀_4, hc₀_5, hc₀_6⟩

private lemma exists_c3_split_primes_and_generator
    (B : Finset ℕ) (K₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃] [NumberField K₃]
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2) :
    let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
    let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
    let P_ram : ℕ := ∏ p ∈ S_ram, p
    let J_mod : Ideal (𝓞 K₃) := Ideal.span {((8 * P_ram : ℕ) : 𝓞 K₃)}
    ∃ (ℓ₁ ℓ₂ q_aux : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux : q_aux.Prime)
      (𝔭₁ 𝔭₂ 𝔮 : HeightOneSpectrum (𝓞 K₃)) (γ : 𝓞 K₃),
      ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3 ∧
      q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∧
      𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
      𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
      𝔮.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal ∧
      𝔭₁.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₁.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₂.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₂.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₁ ≠ 𝔮 ∧ 𝔭₂ ≠ 𝔮 ∧ 𝔭₁ ≠ 𝔭₂ ∧
      γ ≠ 0 ∧ NumberField.IsTotallyPositive (γ : K₃) ∧
      Ideal.span {γ} = 𝔭₁.asIdeal * 𝔭₂.asIdeal * 𝔮.asIdeal ∧
      γ - 1 ∈ (quarticSmulSpec σ 𝔭₁).asIdeal ∧ γ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal ∧
      γ - 1 ∈ (quarticSmulSpec σ 𝔭₂).asIdeal ∧ γ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal ∧
      γ - 1 ∈ J_mod := by
  classical
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
  let P_ram : ℕ := ∏ p ∈ S_ram, p
  let m_mod : ℕ := 8 * P_ram
  let J_mod : Ideal (𝓞 K₃) := Ideal.span {(m_mod : 𝓞 K₃)}
  have hS_ram_mem : ∀ p : ℕ, p ∈ S_ram ↔ p.Prime ∧ ¬ IsUnramifiedAtPrime K₃ p := fun p ↦ by
    rw [Set.Finite.mem_toFinset, NumberField.mem_ramifiedPrimes_iff, isUnramifiedAtPrime_iff]
  have hP_ram_pos : 0 < P_ram := Finset.prod_pos fun p hp ↦ ((hS_ram_mem p).mp hp).1.pos
  have hJ_mod_ne : J_mod ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨ℓ₁, ℓ₂, hℓ₁, hℓ₂, 𝔭₁, 𝔭₂, c₀, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B,
    hℓ₁_mod4, hℓ₂_mod4, h𝔭₁_over, h𝔭₂_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂, h𝔭_ne,
    hc₀_ne, hc₀_pos, hc₀_0, hc₀_1, hc₀_2, hc₀_3, hc₀_4, hc₀_5, hc₀_6⟩ :=
    c3_split_primes_crt_setup B K₃ e₃ hK₃_2
  let I₀ : Ideal (𝓞 K₃) := 𝔭₁.asIdeal * 𝔭₂.asIdeal
  let M₀_ideal : Ideal (𝓞 K₃) :=
    (quarticSmulSpec σ 𝔭₁).asIdeal * (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal *
      (quarticSmulSpec σ 𝔭₂).asIdeal * (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal * J_mod
  have hI₀_ne : I₀ ≠ ⊥ := mul_ne_zero 𝔭₁.ne_bot 𝔭₂.ne_bot
  have hM₀_ne : M₀_ideal ≠ ⊥ := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (quarticSmulSpec σ 𝔭₁).ne_bot (quarticSmulSpec (σ ^ 2) 𝔭₁).ne_bot)
    (quarticSmulSpec σ 𝔭₂).ne_bot)
    (quarticSmulSpec (σ ^ 2) 𝔭₂).ne_bot) hJ_mod_ne
  have hcop_12 : IsCoprime 𝔭₁.asIdeal 𝔭₂.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hnt
      exact h𝔭_ne (HeightOneSpectrum.ext
        ((𝔭₁.isMaximal.eq_of_le hnt le_sup_left).trans
          (𝔭₂.isMaximal.eq_of_le hnt le_sup_right).symm)))
  have hI₀_dvd : I₀ ∣ Ideal.span {c₀} := IsCoprime.mul_dvd hcop_12
    (Ideal.dvd_span_singleton.mpr hc₀_0) (Ideal.dvd_span_singleton.mpr hc₀_1)
  have hcop_sub1 : ∀ {J : Ideal (𝓞 K₃)}, c₀ - 1 ∈ J → IsCoprime (Ideal.span {c₀}) J := by
    intro J hJ; rw [Ideal.isCoprime_iff_exists]
    refine ⟨c₀, Ideal.mem_span_singleton_self c₀, 1 - c₀, ?_, by ring⟩
    simpa [neg_sub] using J.neg_mem hJ
  have hcop_add1 : ∀ {J : Ideal (𝓞 K₃)}, c₀ - (-1) ∈ J → IsCoprime (Ideal.span {c₀}) J := by
    intro J hJ; rw [Ideal.isCoprime_iff_exists]
    refine ⟨-c₀, (Ideal.span {c₀}).neg_mem (Ideal.mem_span_singleton_self c₀), c₀ + 1, ?_, by ring⟩
    simpa [sub_neg_eq_add] using hJ
  have hcop_M₀ : Ideal.span {c₀} ⊔ M₀_ideal = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (((((hcop_sub1 hc₀_2).mul_right
      (hcop_add1 hc₀_3)).mul_right (hcop_sub1 hc₀_4)).mul_right
      (hcop_add1 hc₀_5)).mul_right (hcop_sub1 hc₀_6))
  let S_bad : Finset ℕ := ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∪ S_ram
  obtain ⟨γ, 𝔮, hγ_ne, hγ_pos, hγ_congr, h𝔮_not_I₀, -, h𝔮_not_bad, hγ_span⟩ :=
    exists_totallyPositive_generator_mul_prime hc₀_ne hc₀_pos hM₀_ne hI₀_ne hI₀_dvd hcop_M₀ S_bad
  let v_q : HeightOneSpectrum (𝓞 ℚ) := 𝔮.under (𝓞 ℚ)
  let q_aux : ℕ := Rat.HeightOneSpectrum.natGenerator v_q
  have hq_aux_prime : q_aux.Prime := Rat.HeightOneSpectrum.prime_natGenerator v_q
  have h𝔮_over_vq : 𝔮.asIdeal.LiesOver v_q.asIdeal := ⟨rfl⟩
  have hvp_eq_vq : ratPrimePlace q_aux hq_aux_prime = v_q := by
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    rw [primesEquiv_ratPrimePlace]; rfl
  have h𝔮_over_qaux : 𝔮.asIdeal.LiesOver (Ideal.span {(q_aux : ℤ)}) := by
    rw [liesOver_span_iff_liesOver_ratPrimePlace hq_aux_prime, hvp_eq_vq]; exact h𝔮_over_vq
  have hq_aux_avoid : q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B := fun hmem ↦
    h𝔮_not_bad q_aux (Finset.mem_union_left _ hmem) h𝔮_over_qaux
  have hγ_sub_add : ∀ {J : Ideal (𝓞 K₃)} {r : 𝓞 K₃},
      M₀_ideal ≤ J → c₀ - r ∈ J → γ - r ∈ J := fun {J r} hle hc ↦ by
    rw [show γ - r = (γ - c₀) + (c₀ - r) by ring]
    exact J.add_mem (hle hγ_congr) hc
  have hM₀_2 : M₀_ideal ≤ (quarticSmulSpec σ 𝔭₁).asIdeal :=
    le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left
      Ideal.mul_le_left))
  have hM₀_3 : M₀_ideal ≤ (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal :=
    le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left
      Ideal.mul_le_right))
  have hM₀_4 : M₀_ideal ≤ (quarticSmulSpec σ 𝔭₂).asIdeal :=
    le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left Ideal.mul_le_right)
  have hM₀_5 : M₀_ideal ≤ (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal :=
    le_trans Ideal.mul_le_left Ideal.mul_le_right
  have hM₀_6 : M₀_ideal ≤ J_mod := Ideal.mul_le_right
  refine ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3,
    hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4, hq_aux_avoid, h𝔭₁_over, h𝔭₂_over,
    hvp_eq_vq ▸ h𝔮_over_vq, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    fun h ↦ h𝔮_not_I₀ ⟨𝔭₂.asIdeal, by rw [← h]⟩,
    fun h ↦ h𝔮_not_I₀ ⟨𝔭₁.asIdeal, by rw [← h, mul_comm]⟩,
    h𝔭_ne, hγ_ne, hγ_pos, hγ_span,
    hγ_sub_add hM₀_2 hc₀_2, hγ_sub_add hM₀_3 hc₀_3, hγ_sub_add hM₀_4 hc₀_4,
    hγ_sub_add hM₀_5 hc₀_5, hγ_sub_add hM₀_6 hc₀_6⟩

private lemma c3_kummer_unramified_and_splitting
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    [NumberField K₃]
    (hGalK₃_card : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 3)
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2)
    (hK₃_3 : IsUnramifiedAtPrime K₃ 3)
    (hK₃_B : ∀ p ∈ B, IsUnramifiedAtPrime K₃ p)
    (σ : K₃ ≃ₐ[ℚ] K₃)
    {ℓ₁ ℓ₂ q_aux : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux_prime : q_aux.Prime)
    (hℓ₁_gt3 : 3 < ℓ₁) (hℓ₂_gt3 : 3 < ℓ₂) (hℓ₁_B : ℓ₁ ∉ B) (hℓ₂_B : ℓ₂ ∉ B)
    (hq_aux_avoid : q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B)
    (𝔭₁ 𝔭₂ 𝔮 : HeightOneSpectrum (𝓞 K₃))
    (h𝔭₁_over : 𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal)
    (h𝔭₂_over : 𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal)
    (h𝔮_over : 𝔮.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux_prime).asIdeal)
    (γ α₀ α₁ : 𝓞 K₃)
    (hα₀_def : α₀ = (σ • γ) * ((σ ^ 2) • γ))
    (hα₁_def : α₁ = ((σ ^ 2) • γ) * γ)
    (hγ_span : Ideal.span {γ} = 𝔭₁.asIdeal * 𝔭₂.asIdeal * 𝔮.asIdeal)
    (hγ_mod : γ - 1 ∈ Ideal.span
      {((8 * ∏ p ∈ (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset, p : ℕ) : 𝓞 K₃)})
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K₃) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K₃) : SeparableClosure ℚ))
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    [NumberField K₄]
    (hK₄_eq : K₄ = quarticQuadExt K₃ r₀ ⊔ quarticQuadExt K₃ r₁)
    (hK₃K₄ : K₃ ≤ K₄) :
    (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
      (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
    (∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
      IsUnramifiedAtPrime K₄ p ∨
      (p ≠ 2 ∧ p ≠ 3 ∧
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 3)) := by
  classical
  let _ : _root_.Algebra K₃ K₄ := (IntermediateField.inclusion hK₃K₄).toAlgebra
  let S_ram : Finset ℕ := (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset
  have hS_ram_mem : ∀ p : ℕ, p ∈ S_ram ↔ p.Prime ∧ ¬ IsUnramifiedAtPrime K₃ p := fun p ↦ by
    rw [Set.Finite.mem_toFinset, NumberField.mem_ramifiedPrimes_iff, isUnramifiedAtPrime_iff]
  let P_ram : ℕ := ∏ p ∈ S_ram, p
  let J_mod : Ideal (𝓞 K₃) := Ideal.span {((8 * P_ram : ℕ) : 𝓞 K₃)}
  have hJ_mod_inv : ∀ g : K₃ ≃ₐ[ℚ] K₃, g • J_mod = J_mod := fun g ↦ by
    have hP_fix : ∀ τ : K₃ ≃ₐ[ℚ] K₃,
        τ • (((8 * P_ram : ℕ) : 𝓞 K₃)) = (((8 * P_ram : ℕ) : 𝓞 K₃)) := fun τ ↦ by
      apply NumberField.RingOfIntegers.ext
      change τ (((8 * P_ram : ℕ) : K₃)) = (((8 * P_ram : ℕ) : K₃))
      rw [map_natCast]
    ext z; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [J_mod, Ideal.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨g • a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨g⁻¹ • a, ?_⟩⟩
    · have h1 := congrArg (g • ·) ha
      rw [smul_inv_smul, smul_mul', hP_fix g] at h1
      exact h1
    · have h1 := congrArg (g⁻¹ • ·) ha
      rw [smul_mul', hP_fix g⁻¹] at h1
      exact h1
  have hα₀_mod : α₀ - 1 ∈ J_mod := by
    have h1 : σ • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ).mpr hγ_mod
      rwa [hJ_mod_inv σ, smul_sub, smul_one] at hm
    have h2 : (σ ^ 2) • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ ^ 2).mpr hγ_mod
      rwa [hJ_mod_inv (σ ^ 2), smul_sub, smul_one] at hm
    rw [hα₀_def, show (σ • γ) * ((σ ^ 2) • γ) - 1 =
      (σ • γ - 1) * ((σ ^ 2) • γ) + ((σ ^ 2) • γ - 1) by ring]
    exact J_mod.add_mem (J_mod.mul_mem_right _ h1) h2
  have hα₁_mod : α₁ - 1 ∈ J_mod := by
    have h2 : (σ ^ 2) • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ ^ 2).mpr hγ_mod
      rwa [hJ_mod_inv (σ ^ 2), smul_sub, smul_one] at hm
    rw [hα₁_def, show ((σ ^ 2) • γ) * γ - 1 =
      ((σ ^ 2) • γ - 1) * γ + (γ - 1) by ring]
    exact J_mod.add_mem (J_mod.mul_mem_right _ h2) hγ_mod
  have h8_le_Jmod : J_mod ≤ Ideal.span {(8 : 𝓞 K₃)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨(P_ram : 𝓞 K₃), by simp [Nat.cast_mul]⟩
  have hK₄_unr2 : IsUnramifiedAtPrime K₄ 2 :=
    hK₄_eq ▸ quarticBiquadraticUnramifiedAtTwo K₃ hK₃_2 α₀ α₁
      (h8_le_Jmod hα₀_mod) (h8_le_Jmod hα₁_mod) hr₀ hr₁
  have hγ_unit_outside : ∀ {p : ℕ} (hp : p.Prime), p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
      ∀ (𝔭 : Ideal (𝓞 K₃)), 𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ g : K₃ ≃ₐ[ℚ] K₃, g • γ ∉ 𝔭 := by
    intro p hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 h𝔭_over g hmem
    have _ : 𝔭.IsPrime := h𝔭
    have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := h𝔭_over
    have hg_mem : γ ∈ g⁻¹ • 𝔭 := by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; exact hmem
    have hspan_le : 𝔭₁.asIdeal * 𝔭₂.asIdeal * 𝔮.asIdeal ≤ g⁻¹ • 𝔭 := by
      rw [← hγ_span, Ideal.span_singleton_le_iff_mem]; exact hg_mem
    have hg_prime : (g⁻¹ • 𝔭).IsPrime := inferInstance
    have hg_over : (g⁻¹ • 𝔭).LiesOver (Ideal.span {(p : ℤ)}) := inferInstance
    have hg_over_vp : (g⁻¹ • 𝔭).LiesOver (ratPrimePlace p hp).asIdeal :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp (g⁻¹ • 𝔭)).mp hg_over
    have hnot_over : ∀ {r : ℕ} (hr : r.Prime) (u : HeightOneSpectrum (𝓞 K₃)),
        u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal → u.asIdeal ≤ g⁻¹ • 𝔭 → p = r := by
      intro r hr u hu hle
      have heq_u := u.isMaximal.eq_of_le hg_prime.ne_top hle
      have hover_eq : (ratPrimePlace p hp).asIdeal = (ratPrimePlace r hr).asIdeal := by
        rw [hg_over_vp.over, ← heq_u, ← hu.over]
      have hgen := congrArg Rat.HeightOneSpectrum.natGenerator (HeightOneSpectrum.ext hover_eq)
      rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    rcases hg_prime.mul_le.mp hspan_le with h12 | hq
    · rcases hg_prime.mul_le.mp h12 with h1 | h2
      · exact hpℓ₁ (hnot_over hℓ₁ 𝔭₁ h𝔭₁_over h1)
      · exact hpℓ₂ (hnot_over hℓ₂ 𝔭₂ h𝔭₂_over h2)
    · exact hpq (hnot_over hq_aux_prime 𝔮 h𝔮_over hq)
  have hK₄_unr_odd_outside : ∀ {p : ℕ} (hp : p.Prime),
      p ≠ 2 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux → IsUnramifiedAtPrime K₃ p →
      IsUnramifiedAtPrime K₄ p := fun hp hp2 hpℓ₁ hpℓ₂ hpq hK₃p ↦
    hK₄_eq ▸ quarticBiquadraticUnramifiedAtOddUnit K₃ hp hp2 hK₃p α₀ α₁
      (fun 𝔭 h𝔭 hover ↦ by
        rw [hα₀_def]; exact h𝔭.mul_notMem
          (hγ_unit_outside hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover σ)
          (hγ_unit_outside hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover (σ ^ 2)))
      (fun 𝔭 h𝔭 hover ↦ by
        rw [hα₁_def]; exact h𝔭.mul_notMem
          (hγ_unit_outside hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover (σ ^ 2))
          (by simpa using hγ_unit_outside hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover 1))
      hr₀ hr₁
  have hK₄_unr3 : IsUnramifiedAtPrime K₄ 3 :=
    hK₄_unr_odd_outside Nat.prime_three (by decide) (by omega) (by omega)
      (fun h ↦ hq_aux_avoid (by simp [h])) hK₃_3
  have hK₄_unrB : ∀ p ∈ B, IsUnramifiedAtPrime K₄ p := fun p hpB ↦
    hK₄_unr_odd_outside (hB_prime p hpB) (hB_odd p hpB)
      (fun h ↦ hℓ₁_B (h ▸ hpB)) (fun h ↦ hℓ₂_B (h ▸ hpB))
      (fun h ↦ hq_aux_avoid (Finset.mem_union_right _ (h ▸ hpB))) (hK₃_B p hpB)
  have hK₄_other : ∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
      IsUnramifiedAtPrime K₄ p ∨
      (p ≠ 2 ∧ p ≠ 3 ∧
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 3) := by
    intro p hp hpℓ₁ hpℓ₂ hpq
    by_cases hp2 : p = 2
    · exact Or.inl (hp2 ▸ hK₄_unr2)
    · by_cases hK₃p : IsUnramifiedAtPrime K₃ p
      · exact Or.inl (hK₄_unr_odd_outside hp hp2 hpℓ₁ hpℓ₂ hpq hK₃p)
      · right
        have hp3 : p ≠ 3 := fun h ↦ hK₃p (h ▸ hK₃_3)
        have hp_ram : p ∈ S_ram := (hS_ram_mem p).mpr ⟨hp, hK₃p⟩
        refine ⟨hp2, hp3, ?_⟩
        intro w hw_over
        have hJmod_le : ∀ u₃ : HeightOneSpectrum (𝓞 K₃),
            u₃.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal →
            α₀ - 1 ∈ u₃.asIdeal ∧ α₁ - 1 ∈ u₃.asIdeal := by
          intro u₃ hu₃
          have _ : u₃.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
            (liesOver_span_iff_liesOver_ratPrimePlace hp u₃.asIdeal).mpr hu₃
          have hle : J_mod ≤ u₃.asIdeal := by
            rw [Ideal.span_singleton_le_iff_mem]
            obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem id hp_ram
            have hp_mem : (p : 𝓞 K₃) ∈ u₃.asIdeal := by
              simpa using (Ideal.mem_of_liesOver u₃.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
                (Ideal.subset_span (Set.mem_singleton _))
            have hdecomp : ((8 * P_ram : ℕ) : 𝓞 K₃) = (p : 𝓞 K₃) * (8 * (k : 𝓞 K₃)) := by
              have hk' : P_ram = p * k := hk
              rw [hk']
              simp [Nat.cast_mul, mul_left_comm]
            change ((8 * P_ram : ℕ) : 𝓞 K₃) ∈ u₃.asIdeal
            rw [hdecomp]
            exact u₃.asIdeal.mul_mem_right _ hp_mem
          exact ⟨hle hα₀_mod, hle hα₁_mod⟩
        obtain ⟨hu₃, -, -, heq_fin⟩ :=
          quarticBiquadraticSplitsAbovePrime K₃ α₀ α₁ hr₀ hr₁ K₄ hK₃K₄ hK₄_eq hp hp2 hJmod_le w
        rw [heq_fin]
        rw [(ratPrimePlace p hp).card_stabilizer_eq_finrank_adicCompletion (w.under (𝓞 K₃))]
        exact c3_ramified_prime_finrank_eq_three K₃ hGalK₃_card hp hK₃p (w.under (𝓞 K₃)) hu₃
  exact ⟨⟨hK₄_unr2, hK₄_unr3, hK₄_unrB⟩, hK₄_other⟩

private lemma c3_kummer_align_a4
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hGalK₃_card : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 3)
    (hK₃_deg : Module.finrank ℚ K₃ = 3)
    (a₀ a₁ : K₃) (ha₀ : a₀ ≠ 0) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (a₀ : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = (a₁ : SeparableClosure ℚ))
    (σ : K₃ ≃ₐ[ℚ] K₃) (hσ_0 : σ a₀ = a₁)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hK₃K₄ : K₃ ≤ K₄) (hK₄_eq : K₄ = quarticQuadExt K₃ r₀ ⊔ quarticQuadExt K₃ r₁)
    (hK₃K₄_deg : let _ : _root_.Algebra K₃ K₄ := (IntermediateField.inclusion hK₃K₄).toAlgebra
      Module.finrank K₃ K₄ = 4) :
    ∃ e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4),
      ∀ τ : K₄ ≃ₐ[ℚ] K₄,
        TauCeti.alternatingGroupFourZModThreeHom (e₄ τ) =
          e₃ ((IntermediateField.inclusion hK₃K₄).restrictNormalHom τ) := by
  let _ : _root_.Algebra K₃ K₄ := (IntermediateField.inclusion hK₃K₄).toAlgebra
  have hK₄_deg : Module.finrank ℚ K₄ = 12 := by
    have _ : IsScalarTower ℚ K₃ K₄ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Module.Free K₃ K₄ := Module.Free.of_divisionRing K₃ K₄
    have _ : Module.Finite K₃ K₄ := FiniteDimensional.right ℚ K₃ K₄
    rw [← @Module.finrank_mul_finrank ℚ K₃ K₄ _ _ _ _ _ _ _ _ _, hK₃_deg, hK₃K₄_deg]
  have hK₄_card : Nat.card (K₄ ≃ₐ[ℚ] K₄) = 12 := (IsGalois.card_aut_eq_finrank ℚ K₄).trans hK₄_deg
  let res₃ : (K₄ ≃ₐ[ℚ] K₄) →* (K₃ ≃ₐ[ℚ] K₃) := (IntermediateField.inclusion hK₃K₄).restrictNormalHom
  have hres₃_surj : Function.Surjective res₃ :=
    AlgHom.restrictNormalHom_surjective (IntermediateField.inclusion hK₃K₄)
  let N₄ : Subgroup (K₄ ≃ₐ[ℚ] K₄) := res₃.ker
  have _ : N₄.Normal := res₃.normal_ker
  have hN₄_card : Nat.card N₄ = 4 := by
    have hidx : N₄.index = 3 := by
      have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res₃ hres₃_surj).toEquiv
      rw [← Subgroup.index_eq_card] at h1; exact h1.trans hGalK₃_card
    have hm := N₄.card_mul_index; rw [hidx, hK₄_card] at hm; omega
  have hnoncent : ∃ g : K₄ ≃ₐ[ℚ] K₄, ∃ n ∈ N₄, g * n * g⁻¹ ≠ n :=
    biquadratic_noncentral_action K₃ a₀ a₁ ha₀ hr₀ hr₁ σ hσ_0 K₄ hK₄_eq hK₃K₄ hK₃K₄_deg
  obtain ⟨e₄₀⟩ := mulEquiv_alternatingGroup_finFour_of_card_twelve hK₄_card N₄ hN₄_card hnoncent
  have hker_map : N₄.map e₄₀.toMonoidHom = alternatingGroup.kleinFour (Fin 4) :=
    quarticAlternatingFourUniqueSubgroupCardFour _
      (by rw [Subgroup.card_map_of_injective e₄₀.injective, hN₄_card])
  exact quarticAlignAlternatingGroupFourEquiv e₄₀ res₃ hres₃_surj e₃ hker_map

private lemma c3_kummer_build_field
    (B : Finset ℕ)
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    (hK₃_real : IsTotallyReal K₃)
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2) :
    let _ : NumberField K₃ := NumberField.of_module_finite ℚ K₃
    let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
    ∃ (ℓ₁ ℓ₂ q_aux : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux : q_aux.Prime)
      (𝔭₁ 𝔭₂ 𝔮 : HeightOneSpectrum (𝓞 K₃)) (γ α₀ α₁ : 𝓞 K₃)
      (r₀ r₁ : SeparableClosure ℚ)
      (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (_ : K₃ ≤ K₄)
      (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄),
      K₄ = quarticQuadExt K₃ r₀ ⊔ quarticQuadExt K₃ r₁ ∧
      α₀ = (σ • γ) * ((σ ^ 2) • γ) ∧
      α₁ = ((σ ^ 2) • γ) * γ ∧
      (α₀ : K₃) ≠ 0 ∧
      σ (α₀ : K₃) = (α₁ : K₃) ∧
      r₀ ^ 2 = ((α₀ : K₃) : SeparableClosure ℚ) ∧
      r₁ ^ 2 = ((α₁ : K₃) : SeparableClosure ℚ) ∧
      γ ≠ 0 ∧
      Ideal.span {γ} = 𝔭₁.asIdeal * 𝔭₂.asIdeal * 𝔮.asIdeal ∧
      γ - 1 ∈ Ideal.span
        {((8 * ∏ p ∈ (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset, p : ℕ) : 𝓞 K₃)} ∧
      𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
      𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
      𝔮.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal ∧
      𝔭₁.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₁.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₂.asIdeal.ramificationIdx ℤ = 1 ∧ 𝔭₂.asIdeal.inertiaDeg ℤ = 1 ∧
      𝔭₁ ≠ 𝔮 ∧ 𝔭₂ ≠ 𝔮 ∧ 𝔭₁ ≠ 𝔭₂ ∧
      γ - 1 ∈ (quarticSmulSpec σ 𝔭₁).asIdeal ∧
      γ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₁).asIdeal ∧
      γ - 1 ∈ (quarticSmulSpec σ 𝔭₂).asIdeal ∧
      γ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭₂).asIdeal ∧
      (ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3) ∧
      (q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B) ∧
      IsTotallyReal K₄ := by
  classical
  let _ : NumberField K₃ := NumberField.of_module_finite ℚ K₃
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  have hσ_cube : σ ^ 3 = 1 := by
    apply e₃.injective; rw [map_pow, map_one, e₃.apply_symm_apply]; decide
  have hσ_gen : ∀ g : K₃ ≃ₐ[ℚ] K₃, g = 1 ∨ g = σ ∨ g = σ ^ 2 := fun g ↦ by
    have hall : ∀ x : Multiplicative (ZMod 3),
        x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = (Multiplicative.ofAdd 1) ^ 2 := by decide
    rcases hall (e₃ g) with h0 | h1 | h2
    · exact Or.inl (e₃.injective (h0.trans (map_one e₃).symm))
    · exact Or.inr (Or.inl (e₃.injective (h1.trans (e₃.apply_symm_apply _).symm)))
    · exact Or.inr (Or.inr (e₃.injective (h2.trans (by rw [map_pow, e₃.apply_symm_apply]))))
  obtain ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3,
    hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4, hq_aux_avoid, h𝔭₁_over, h𝔭₂_over, h𝔮_over,
    he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂, h𝔭₁_ne_𝔮, h𝔭₂_ne_𝔮, h𝔭₁_ne_𝔭₂,
    hγ_ne, hγ_pos, hγ_span, hγ_σ1, hγ_σ2_1, hγ_σ2, hγ_σ2_2, hγ_mod⟩ :=
    exists_c3_split_primes_and_generator B K₃ e₃ hK₃_2
  let α₀ : 𝓞 K₃ := (σ • γ) * ((σ ^ 2) • γ)
  let α₁ : 𝓞 K₃ := ((σ ^ 2) • γ) * γ
  let α₂ : 𝓞 K₃ := γ * (σ • γ)
  have hσ_pos : ∀ g : K₃ ≃ₐ[ℚ] K₃, NumberField.IsTotallyPositive ((g • γ : 𝓞 K₃) : K₃) :=
    fun g ↦ by
      rw [NumberField.isTotallyPositive_iff]
      intro w hw
      let φ : K₃ →+* ℂ := w.embedding.comp g.toRingHom
      let w' : NumberField.InfinitePlace K₃ := NumberField.InfinitePlace.mk φ
      have h_real_φ : NumberField.ComplexEmbedding.IsReal φ := by
        rw [NumberField.ComplexEmbedding.isReal_iff]; ext y
        exact RingHom.congr_fun
          (NumberField.ComplexEmbedding.isReal_iff.mp (NumberField.InfinitePlace.isReal_iff.mp hw))
          (g y)
      have hw'_real : w'.IsReal := NumberField.InfinitePlace.isReal_mk_iff.mpr h_real_φ
      have heq : NumberField.InfinitePlace.embedding_of_isReal hw ((g • γ : 𝓞 K₃) : K₃) =
          NumberField.InfinitePlace.embedding_of_isReal hw'_real (γ : K₃) := by
        apply Complex.ofReal_injective
        rw [NumberField.InfinitePlace.embedding_of_isReal_apply,
          NumberField.InfinitePlace.embedding_of_isReal_apply]
        have h1 : w'.embedding = φ := NumberField.InfinitePlace.embedding_mk_eq_of_isReal h_real_φ
        change w.embedding (g (γ : K₃)) = w'.embedding (γ : K₃)
        rw [h1]; rfl
      rw [heq]; exact NumberField.isTotallyPositive_iff.mp hγ_pos w' hw'_real
  have hα₀_pos : NumberField.IsTotallyPositive (α₀ : K₃) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hc : (α₀ : K₃) = ((σ • γ : 𝓞 K₃) : K₃) * (((σ ^ 2) • γ : 𝓞 K₃) : K₃) := rfl
    rw [hc, map_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (hσ_pos σ) w hw)
      (NumberField.isTotallyPositive_iff.mp (hσ_pos (σ ^ 2)) w hw)
  have hα₁_pos : NumberField.IsTotallyPositive (α₁ : K₃) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hc : (α₁ : K₃) = (((σ ^ 2) • γ : 𝓞 K₃) : K₃) * (γ : K₃) := rfl
    rw [hc, map_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (hσ_pos (σ ^ 2)) w hw)
      (NumberField.isTotallyPositive_iff.mp hγ_pos w hw)
  have hpos_nz : ∀ {z : K₃}, NumberField.IsTotallyPositive z → z ≠ 0 := fun hz h0 ↦ by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K₃))
    have hlt := NumberField.isTotallyPositive_iff.mp hz w ((isTotallyReal_iff K₃).mp hK₃_real w)
    rw [h0, map_zero] at hlt; exact lt_irrefl 0 hlt
  have hα₀_ne : (α₀ : K₃) ≠ 0 := hpos_nz hα₀_pos
  have hα₁_ne : (α₁ : K₃) ≠ 0 := hpos_nz hα₁_pos
  obtain ⟨r₀, hr₀⟩ := quarticExistsSqrtSepClosure K₃ hα₀_ne
  obtain ⟨r₁, hr₁⟩ := quarticExistsSqrtSepClosure K₃ hα₁_ne
  have _ : FiniteDimensional ℚ (quarticQuadExt K₃ r₀) := (quarticQuadStepProps K₃ hr₀).1
  have _ : FiniteDimensional ℚ (quarticQuadExt K₃ r₁) := (quarticQuadStepProps K₃ hr₁).1
  let K₄ : IntermediateField ℚ (SeparableClosure ℚ) :=
    quarticQuadExt K₃ r₀ ⊔ quarticQuadExt K₃ r₁
  have _ : FiniteDimensional ℚ K₄ :=
    finiteDimensional_sup (quarticQuadExt K₃ r₀) (quarticQuadExt K₃ r₁)
  have hK₃K₄ : K₃ ≤ K₄ :=
    (le_quarticQuadExt K₃ r₀).trans (le_sup_left : quarticQuadExt K₃ r₀ ≤ K₄)
  have hK₄_real : IsTotallyReal K₄ :=
    isTotallyReal_sup (isTotallyReal_adjoin_sqrt K₃ hK₃_real hα₀_pos hr₀)
      (isTotallyReal_adjoin_sqrt K₃ hK₃_real hα₁_pos hr₁)
  let s_norm : K₃ := (γ : K₃) * σ (γ : K₃) * (σ ^ 2) (γ : K₃)
  have hα₀_coe : (α₀ : K₃) = σ (γ : K₃) * (σ ^ 2) (γ : K₃) := rfl
  have hα₁_coe : (α₁ : K₃) = (σ ^ 2) (γ : K₃) * (γ : K₃) := rfl
  have hα₂_coe : (α₂ : K₃) = (γ : K₃) * σ (γ : K₃) := rfl
  have hprod_sq : (α₀ : K₃) * (α₁ : K₃) * (α₂ : K₃) = s_norm ^ 2 := by
    rw [hα₀_coe, hα₁_coe, hα₂_coe]; dsimp [s_norm]; ring
  have hσ_0 : σ (α₀ : K₃) = (α₁ : K₃) := by
    rw [hα₀_coe, hα₁_coe, map_mul]
    have h3 : σ ((σ ^ 2) (γ : K₃)) = (γ : K₃) := by
      change (σ * σ ^ 2) (γ : K₃) = _; rw [← pow_succ', hσ_cube, AlgEquiv.one_apply]
    rw [h3]; rfl
  have hσ_1 : σ (α₁ : K₃) = (α₂ : K₃) := by
    rw [hα₁_coe, hα₂_coe, map_mul]
    have h3 : σ ((σ ^ 2) (γ : K₃)) = (γ : K₃) := by
      change (σ * σ ^ 2) (γ : K₃) = _; rw [← pow_succ', hσ_cube, AlgEquiv.one_apply]
    rw [h3]
  have hσ_2 : σ (α₂ : K₃) = (α₀ : K₃) := by
    rw [hα₂_coe, hα₀_coe, map_mul]; rfl
  have horb_K₃ : ∀ (g : K₃ ≃ₐ[ℚ] K₃) (a : K₃),
      (a = (α₀ : K₃) ∨ a = (α₁ : K₃) ∨ a = (α₂ : K₃)) →
      (g a = (α₀ : K₃) ∨ g a = (α₁ : K₃) ∨ g a = (α₂ : K₃)) := by
    intro g a ha
    rcases hσ_gen g with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl hσ_0)
    · exact Or.inr (Or.inr hσ_1)
    · exact Or.inl hσ_2
    · exact Or.inr (Or.inr (by change σ (σ (α₀ : K₃)) = _; rw [hσ_0, hσ_1]))
    · exact Or.inl (by change σ (σ (α₁ : K₃)) = _; rw [hσ_1, hσ_2])
    · exact Or.inr (Or.inl (by change σ (σ (α₂ : K₃)) = _; rw [hσ_2, hσ_0]))
  have hK₄_gal : IsGalois ℚ K₄ :=
    quarticBiquadraticIsGalois K₃ (α₀ : K₃) (α₁ : K₃) (α₂ : K₃) s_norm
      hα₀_ne hα₁_ne hprod_sq horb_K₃ hr₀ hr₁
  refine ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, α₀, α₁, r₀, r₁,
    K₄, hK₃K₄, inferInstance, hK₄_gal, rfl, rfl, rfl, hα₀_ne, hσ_0, hr₀, hr₁, hγ_ne,
    ?_, ?_, h𝔭₁_over, h𝔭₂_over, h𝔮_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    h𝔭₁_ne_𝔮, h𝔭₂_ne_𝔮, h𝔭₁_ne_𝔭₂, hγ_σ1, hγ_σ2_1, hγ_σ2, hγ_σ2_2,
    ⟨hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4⟩, hq_aux_avoid, hK₄_real⟩
  · convert hγ_span
  · convert hγ_mod

private lemma c3_kummer_galois_and_local_ell
    (B : Finset ℕ)
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    (hK₃_real : IsTotallyReal K₃)
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2) :
    let _ : NumberField K₃ := NumberField.of_module_finite ℚ K₃
    let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
    ∃ (ℓ₁ ℓ₂ q_aux : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux : q_aux.Prime)
      (𝔭₁ 𝔭₂ 𝔮 : HeightOneSpectrum (𝓞 K₃)) (γ α₀ α₁ : 𝓞 K₃)
      (r₀ r₁ : SeparableClosure ℚ)
      (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (hK₃K₄ : K₃ ≤ K₄)
      (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄)
      (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4)),
      K₄ = quarticQuadExt K₃ r₀ ⊔ quarticQuadExt K₃ r₁ ∧
      α₀ = (σ • γ) * ((σ ^ 2) • γ) ∧
      α₁ = ((σ ^ 2) • γ) * γ ∧
      r₀ ^ 2 = ((α₀ : K₃) : SeparableClosure ℚ) ∧
      r₁ ^ 2 = ((α₁ : K₃) : SeparableClosure ℚ) ∧
      Ideal.span {γ} = 𝔭₁.asIdeal * 𝔭₂.asIdeal * 𝔮.asIdeal ∧
      γ - 1 ∈ Ideal.span
        {((8 * ∏ p ∈ (NumberField.finite_ramifiedPrimes (K := K₃)).toFinset, p : ℕ) : 𝓞 K₃)} ∧
      𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal ∧
      𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal ∧
      𝔮.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal ∧
      (ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧ ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3) ∧
      (q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B) ∧
      IsTotallyReal K₄ ∧
      (∀ τ : K₄ ≃ₐ[ℚ] K₄,
        TauCeti.alternatingGroupFourZModThreeHom (e₄ τ) =
          e₃ ((IntermediateField.inclusion hK₃K₄).restrictNormalHom τ)) ∧
      (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
        let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 2 ∧
          w.asIdeal.inertiaDeg ℤ = 2 ∧
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4) := by
  classical
  let _ : NumberField K₃ := NumberField.of_module_finite ℚ K₃
  have hGalK₃_card : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 3 := by
    rw [Nat.card_congr e₃.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hK₃_deg : Module.finrank ℚ K₃ = 3 :=
    (IsGalois.card_aut_eq_finrank ℚ K₃).symm.trans hGalK₃_card
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  have hσ_cube : σ ^ 3 = 1 := by
    apply e₃.injective; rw [map_pow, map_one, e₃.apply_symm_apply]; decide
  obtain ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, α₀, α₁, r₀, r₁,
    K₄, hK₃K₄, hfdK₄, hgalK₄, hK₄_eq, hα₀_def, hα₁_def, hα₀_ne, hσ_0, hr₀, hr₁, hγ_ne,
    hγ_span, hγ_mod, h𝔭₁_over, h𝔭₂_over, h𝔮_over, he_𝔭₁, hf_𝔭₁, he_𝔭₂, hf_𝔭₂,
    h𝔭₁_ne_𝔮, h𝔭₂_ne_𝔮, h𝔭₁_ne_𝔭₂, hγ_σ1, hγ_σ2_1, hγ_σ2, hγ_σ2_2,
    h_ell_props, hq_aux_avoid, hK₄_real⟩ :=
    c3_kummer_build_field B K₃ hK₃_real e₃ hK₃_2
  let _ : FiniteDimensional ℚ K₄ := hfdK₄
  let _ : IsGalois ℚ K₄ := hgalK₄
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  have h_local_check : ∀ (𝔭 : HeightOneSpectrum (𝓞 K₃)) {p : ℕ} (hp : p.Prime),
      𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal → p % 4 = 3 →
      𝔭.asIdeal.inertiaDeg ℤ = 1 →
      γ - 1 ∈ (quarticSmulSpec σ 𝔭).asIdeal → γ - (-1) ∈ (quarticSmulSpec (σ ^ 2) 𝔭).asIdeal →
      𝔭.intValuation γ = WithZero.exp (-1 : ℤ) →
      ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal α₀) ∧
        𝔭.intValuation α₁ = WithZero.exp (-1 : ℤ) := by
    intro 𝔭 p hp h_over hp4 hf1 h1 h2 hvγ
    have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_iff_liesOver_ratPrimePlace hp 𝔭.asIdeal).mpr h_over
    have h1' : (σ ^ 2) • γ - 1 ∈ 𝔭.asIdeal := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ ^ 2).mpr h1
      change (σ ^ 2) • (γ - 1) ∈ (σ ^ 2) • (σ • 𝔭.asIdeal) at hm
      rwa [smul_sub, smul_one, ← mul_smul, ← pow_succ, hσ_cube, one_smul] at hm
    have h2' : σ • γ + 1 ∈ 𝔭.asIdeal := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ).mpr h2
      change σ • (γ - (-1)) ∈ σ • ((σ ^ 2) • 𝔭.asIdeal) at hm
      rwa [sub_neg_eq_add, smul_add, smul_one, ← mul_smul, ← pow_succ', hσ_cube, one_smul] at hm
    have hα₀_neg1 : α₀ - (-1) ∈ 𝔭.asIdeal := by
      rw [hα₀_def]
      rw [show (σ • γ) * ((σ ^ 2) • γ) - (-1) =
        (σ • γ + 1) * ((σ ^ 2) • γ) - ((σ ^ 2) • γ - 1) by ring]
      exact 𝔭.asIdeal.sub_mem (𝔭.asIdeal.mul_mem_right _ h2') h1'
    have hnsq : ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal α₀) := by
      rw [Ideal.Quotient.eq.mpr hα₀_neg1]
      exact nonsquare_neg_one_quotient_of_inertiaDeg_eq_one hp hp4 𝔭 hf1
    have hunit : 𝔭.intValuation ((σ ^ 2) • γ) = 1 := by
      rw [intValuation_eq_one_iff]
      intro hmem
      exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        ((show (1 : 𝓞 K₃) = (σ ^ 2) • γ - ((σ ^ 2) • γ - 1) by ring) ▸
          𝔭.asIdeal.sub_mem hmem h1'))
    refine ⟨hnsq, ?_⟩
    rw [hα₁_def, map_mul, hunit, hvγ, one_mul]
  have hval_γ_p1 : 𝔭₁.intValuation γ = WithZero.exp (-1 : ℤ) :=
    intValuation_prod_primes_single hγ_ne 𝔭₁ 𝔭₂ 𝔮 h𝔭₁_ne_𝔭₂ h𝔭₁_ne_𝔮 hγ_span
  have hval_γ_p2 : 𝔭₂.intValuation γ = WithZero.exp (-1 : ℤ) :=
    intValuation_prod_primes_single hγ_ne 𝔭₂ 𝔭₁ 𝔮 h𝔭₁_ne_𝔭₂.symm h𝔭₂_ne_𝔮
      (by rw [hγ_span, mul_comm 𝔭₁.asIdeal 𝔭₂.asIdeal])
  obtain ⟨hnsq_α₀_1, hval_α₁_p1⟩ :=
    h_local_check 𝔭₁ hℓ₁ h𝔭₁_over h_ell_props.2.2.2.2.2.1 hf_𝔭₁ hγ_σ1 hγ_σ2_1 hval_γ_p1
  obtain ⟨hnsq_α₀_2, hval_α₁_p2⟩ :=
    h_local_check 𝔭₂ hℓ₂ h𝔭₂_over h_ell_props.2.2.2.2.2.2 hf_𝔭₂ hγ_σ2 hγ_σ2_2 hval_γ_p2
  have _ : 𝔭₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal := h𝔭₁_over
  have _ : 𝔭₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal := h𝔭₂_over
  obtain ⟨hK₃K₄_deg, hloc_ℓ₁⟩ := biquadratic_local_v4_at_split_prime K₃ α₀ α₁ hr₀ hr₁ K₄ hK₄_eq
    hℓ₁ 𝔭₁ he_𝔭₁ hf_𝔭₁ hnsq_α₀_1 hval_α₁_p1
  obtain ⟨-, hloc_ℓ₂⟩ := biquadratic_local_v4_at_split_prime K₃ α₀ α₁ hr₀ hr₁ K₄ hK₄_eq
    hℓ₂ 𝔭₂ he_𝔭₂ hf_𝔭₂ hnsq_α₀_2 hval_α₁_p2
  obtain ⟨e₄, he₄_compat⟩ := c3_kummer_align_a4 K₃ e₃ hGalK₃_card hK₃_deg
    (α₀ : K₃) (α₁ : K₃) hα₀_ne hr₀ hr₁ σ hσ_0 K₄ hK₃K₄ hK₄_eq hK₃K₄_deg
  have hK₄_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧
        w.asIdeal.inertiaDeg ℤ = 2 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4 := by
    intro p hp_mem hp
    rcases Finset.mem_insert.mp hp_mem with rfl | hp_mem2
    · exact fun w _ ↦ hloc_ℓ₁ w
    · obtain rfl := Finset.mem_singleton.mp hp_mem2
      exact fun w _ ↦ hloc_ℓ₂ w
  exact ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, α₀, α₁, r₀, r₁,
    K₄, hK₃K₄, hfdK₄, hgalK₄, e₄, hK₄_eq, hα₀_def, hα₁_def, hr₀, hr₁, hγ_span, hγ_mod,
    h𝔭₁_over, h𝔭₂_over, h𝔮_over, h_ell_props, hq_aux_avoid, hK₄_real, he₄_compat, hK₄_ell⟩

/-- **Quartic Kummer realization over `C₃`** (`C₃ → A₄` over `ℚ`): given a finite set `B` of odd
primes and a totally real `C₃`-extension `K₃ / ℚ` unramified at `2`, `3`, and `B`, there exist two
distinct primes `ℓ₁, ℓ₂ > 3` outside `B` with `ℓᵢ % 4 = 3`, an auxiliary prime `q_aux` outside
`{2, 3, ℓ₁, ℓ₂} ∪ B`, and a totally real Galois `A₄`-extension `K₄ / ℚ` containing `K₃` (compatible
with the canonical surjection `π₄₃ = TauCeti.alternatingGroupFourZModThreeHom`), unramified at `2`,
`3`, and `B`, having complete splitting over `K₃` at any ramified prime outside `{ℓ₁, ℓ₂, q_aux}`,
and having local biquadratic invariants `(e, f) = (2, 2)` above both `ℓ₁` and `ℓ₂`. -/
theorem exists_quartic_kummer_over_c3
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (K₃ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₃] [IsGalois ℚ K₃]
    (hK₃_real : IsTotallyReal K₃)
    (e₃ : (K₃ ≃ₐ[ℚ] K₃) ≃* Multiplicative (ZMod 3))
    (hK₃_2 : IsUnramifiedAtPrime K₃ 2)
    (hK₃_3 : IsUnramifiedAtPrime K₃ 3)
    (hK₃_B : ∀ p ∈ B, IsUnramifiedAtPrime K₃ p) :
    ∃ (ℓ₁ ℓ₂ q_aux : ℕ)
      (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (hK₃K₄ : K₃ ≤ K₄)
      (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄)
      (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4))
      (π₄₃ : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3)),
      Function.Surjective π₄₃ ∧
      π₄₃.ker = TauCeti.symmetricGroupFourMatchingHom.ker.subgroupOf (alternatingGroup (Fin 4)) ∧
      (ℓ₁.Prime ∧ ℓ₂.Prime ∧ ℓ₁ ≠ ℓ₂ ∧ 3 < ℓ₁ ∧ 3 < ℓ₂ ∧
        ℓ₁ ∉ B ∧ ℓ₂ ∉ B ∧ ℓ₁ % 4 = 3 ∧ ℓ₂ % 4 = 3) ∧
      (q_aux.Prime ∧ q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B) ∧
      IsTotallyReal K₄ ∧
      (∀ σ : K₄ ≃ₐ[ℚ] K₄,
        π₄₃ (e₄ σ) = e₃ ((IntermediateField.inclusion hK₃K₄).restrictNormalHom σ)) ∧
      (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
        (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
      (∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
        IsUnramifiedAtPrime K₄ p ∨
        (p ≠ 2 ∧ p ≠ 3 ∧
          let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
          ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
            Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 3)) ∧
      (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
        let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 2 ∧
          w.asIdeal.inertiaDeg ℤ = 2 ∧
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4) := by
  classical
  let _ : NumberField K₃ := NumberField.of_module_finite ℚ K₃
  have hGalK₃_card : Nat.card (K₃ ≃ₐ[ℚ] K₃) = 3 := by
    rw [Nat.card_congr e₃.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let σ : K₃ ≃ₐ[ℚ] K₃ := e₃.symm (Multiplicative.ofAdd 1)
  obtain ⟨ℓ₁, ℓ₂, q_aux, hℓ₁, hℓ₂, hq_aux_prime, 𝔭₁, 𝔭₂, 𝔮, γ, α₀, α₁, r₀, r₁,
    K₄, hK₃K₄, hfdK₄, hgalK₄, e₄, hK₄_eq, hα₀_def, hα₁_def, hr₀, hr₁, hγ_span, hγ_mod,
    h𝔭₁_over, h𝔭₂_over, h𝔮_over, ⟨hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4⟩,
    hq_aux_avoid, hK₄_real, he₄_compat, hK₄_ell⟩ :=
    c3_kummer_galois_and_local_ell B K₃ hK₃_real e₃ hK₃_2
  let _ : FiniteDimensional ℚ K₄ := hfdK₄
  let _ : IsGalois ℚ K₄ := hgalK₄
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  obtain ⟨hK₄_unr_set, hK₄_other⟩ := c3_kummer_unramified_and_splitting B hB_prime hB_odd
    K₃ hGalK₃_card hK₃_2 hK₃_3 hK₃_B σ hℓ₁ hℓ₂ hq_aux_prime hℓ₁_gt3 hℓ₂_gt3 hℓ₁_B hℓ₂_B
    hq_aux_avoid 𝔭₁ 𝔭₂ 𝔮 h𝔭₁_over h𝔭₂_over h𝔮_over γ α₀ α₁ hα₀_def hα₁_def hγ_span hγ_mod
    hr₀ hr₁ K₄ hK₄_eq hK₃K₄
  exact ⟨ℓ₁, ℓ₂, q_aux, K₄, hK₃K₄, hfdK₄, hgalK₄, e₄,
    TauCeti.alternatingGroupFourZModThreeHom,
    TauCeti.alternatingGroupFourZModThreeHom_surjective,
    ker_alternatingGroupFourZModThreeHom_eq_subgroupOf,
    ⟨hℓ₁, hℓ₂, hℓ_ne, hℓ₁_gt3, hℓ₂_gt3, hℓ₁_B, hℓ₂_B, hℓ₁_mod4, hℓ₂_mod4⟩,
    ⟨hq_aux_prime, hq_aux_avoid⟩,
    hK₄_real,
    he₄_compat,
    hK₄_unr_set,
    hK₄_other,
    hK₄_ell⟩

end TauCeti.Algebra.SchacherSonnProof
