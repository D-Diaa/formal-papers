module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicQuarticKummer
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Conjugation
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.Different.Derivative

/-!
# Quartic Kummer Helpers for $A_4$ and $S_4$ Realizations

This module provides shared local Kummer ramification, splitting, tame inertia, and finite-group
identification/alignment helpers for `QuarticKummerRealization.lean` in J. Sonn's proof of rational
Brauer admissibility (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84**
(1983), 411–419).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.quarticSplitsCompletelySqrtModEight`
- `TauCeti.Algebra.SchacherSonnProof.quarticIsUnramifiedAtPrimeTower`
- `TauCeti.Algebra.SchacherSonnProof.quarticTameInertiaConjugation`
- `TauCeti.Algebra.SchacherSonnProof.quarticPermFinThreeMulAutConj`
- `TauCeti.Algebra.SchacherSonnProof.quarticAlternatingFourUniqueSubgroupCardFour`
- `TauCeti.Algebra.SchacherSonnProof.quarticPermFinFourCardNormalizerFourCycle`
- `TauCeti.Algebra.SchacherSonnProof.quarticPermFinFourUniqueNormalCardFour`
- `TauCeti.Algebra.SchacherSonnProof.quarticAlignAlternatingGroupFourEquiv`
- `TauCeti.Algebra.SchacherSonnProof.quarticAlignPermFinFourEquiv`
- `TauCeti.Algebra.SchacherSonnProof.quarticSmulSpec`
- `TauCeti.Algebra.SchacherSonnProof.quarticQuadExt`
- `TauCeti.Algebra.SchacherSonnProof.quarticBiquadraticIsGalois`
- `TauCeti.Algebra.SchacherSonnProof.quarticBiquadraticUnramifiedAtTwo`
- `TauCeti.Algebra.SchacherSonnProof.quarticBiquadraticUnramifiedAtOddUnit`
- `TauCeti.Algebra.SchacherSonnProof.quarticBiquadraticSplitsAbovePrime`
- `TauCeti.Algebra.SchacherSonnProof.quarticBiquadraticKerInvolution`
- `TauCeti.Algebra.SchacherSonnProof.quarticPairwiseIsCoprimeSnocSpan`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
  Polynomial
open scoped NumberField AdicCompletionExtension Pointwise ValuativeRel nonZeroDivisors

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Dyadic Splitting and Tower Unramifiedness Helpers -/

private lemma integralSqrt_sq_mem
    {F M : Type*} [Field F] [Field M] [NumberField M] [_root_.Algebra F M]
    {α : 𝓞 F} {r_int : 𝓞 M} (hr : (r_int : M) ^ 2 = algebraMap F M (α : F)) :
    r_int ^ 2 = algebraMap (𝓞 F) (𝓞 M) α := by
  apply FaithfulSMul.algebraMap_injective (𝓞 M) M
  rw [map_pow, show algebraMap (𝓞 M) M r_int = (r_int : M) from rfl, hr,
    ← IsScalarTower.algebraMap_apply (𝓞 F) F M,
    IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M]

private lemma algEquiv_sqrt_eq_neg
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [_root_.Algebra.IsAlgebraic F M]
    {a : F} {r : M} (hr : r ^ 2 = algebraMap F M a)
    (hgen : IntermediateField.adjoin F {r} = ⊤)
    {σ : M ≃ₐ[F] M} (hσ1 : σ ≠ 1) : σ r = -r := by
  have hsq : (σ r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exfalso
    have hadjF : _root_.Algebra.adjoin F {r} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (_root_.Algebra.IsAlgebraic.isAlgebraic _)]
      exact congrArg IntermediateField.toSubalgebra hgen
    have hEqAlg : σ.toAlgHom = AlgHom.id F M :=
      AlgHom.ext_of_adjoin_eq_top hadjF fun y hy ↦ by obtain rfl := hy; exact heq
    exact hσ1 (AlgEquiv.ext fun x ↦ AlgHom.congr_fun hEqAlg x)
  · exact hneg

private lemma isGalois_of_finrank_eq_two_sqrt
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg2 : Module.finrank F M = 2) {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤) :
    IsGalois F M ∧
      ∃ σ : M ≃ₐ[F] M, σ ≠ 1 ∧ σ r = -r ∧ ∀ τ : M ≃ₐ[F] M, τ = 1 ∨ τ = σ := by
  classical
  have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
  have hsplit : ((X ^ 2 - C (α : F)).map (algebraMap F M)).Splits := by
    have heq : (X ^ 2 - C (α : F)).map (algebraMap F M) = (X - C r) * (X - C (-r)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hr,
        map_pow, map_neg]
      ring
    rw [heq]
    exact (Polynomial.Splits.X_sub_C r).mul (Polynomial.Splits.X_sub_C (-r))
  have hnorm : Normal F M := by
    have hsf : Polynomial.IsSplittingField F M (X ^ 2 - C (α : F)) := by
      refine ⟨hsplit, ?_⟩
      have hr_mem : r ∈ Polynomial.rootSet (X ^ 2 - C (α : F)) M := by
        rw [Polynomial.mem_rootSet]
        refine ⟨Polynomial.X_pow_sub_C_ne_zero (by decide) _, ?_⟩
        simp [hr]
      rw [eq_top_iff]; intro x _
      have hx : x ∈ (IntermediateField.adjoin F {r}).toSubalgebra := by rw [hgen]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (_root_.Algebra.IsAlgebraic.isAlgebraic _)] at hx
      exact _root_.Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hr_mem) hx
    exact Normal.of_isSplittingField (X ^ 2 - C (α : F))
  have hgal : IsGalois F M := { to_isSeparable := inferInstance, to_normal := hnorm }
  have hcard : Nat.card (M ≃ₐ[F] M) = 2 := (IsGalois.card_aut_eq_finrank F M).trans hdeg2
  have _ : Finite (M ≃ₐ[F] M) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (M ≃ₐ[F] M) := Fintype.ofFinite _
  obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : M ≃ₐ[F] M)), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard])
  have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp (hσ_eq ▸ Finset.mem_singleton_self σ)).1
  have hall : ∀ τ : M ≃ₐ[F] M, τ = 1 ∨ τ = σ := fun τ ↦ by
    by_cases hτ : τ = 1
    · exact Or.inl hτ
    · right
      have hmem : τ ∈ Finset.univ.erase (1 : M ≃ₐ[F] M) :=
        Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩
      rwa [hσ_eq, Finset.mem_singleton] at hmem
  exact ⟨hgal, σ, hσ1, algEquiv_sqrt_eq_neg hr hgen hσ1, hall⟩

private lemma ramification_inertia_eq_one_of_deg_le_two
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg : Module.finrank F M ≤ 2)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (he1 : Q.ramificationIdx (𝓞 F) = 1)
    (hsplit : IsGalois F M → ∀ σ : M ≃ₐ[F] M, σ ≠ 1 →
      (∀ τ : M ≃ₐ[F] M, τ = 1 ∨ τ = σ) → σ ∉ MulAction.stabilizer (M ≃ₐ[F] M) Q)
    {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤) :
    Q.ramificationIdx (𝓞 F) = 1 ∧ Q.inertiaDeg (𝓞 F) = 1 := by
  classical
  rcases Nat.lt_or_eq_of_le hdeg with hlt | hdeg2
  · have hpos : 0 < Module.finrank F M := Module.finrank_pos
    have h1 : Module.finrank F M = 1 := by omega
    have hle : Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) ≤ Module.finrank F M := by
      rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M)]
      exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 F) Q
    have hf_pos : 0 < Q.inertiaDeg (𝓞 F) := Q.inertiaDeg_pos (𝓞 F)
    exact ⟨he1, by nlinarith⟩
  · obtain ⟨hgal, σ, hσ1, -, hall⟩ := isGalois_of_finrank_eq_two_sqrt hdeg2 hr hgen
    have hstab_ne := hsplit hgal σ hσ1 hall
    have hstab_bot : MulAction.stabilizer (M ≃ₐ[F] M) Q = ⊥ := by
      rw [eq_bot_iff]; intro τ hτ
      rcases hall τ with rfl | rfl
      · exact Subgroup.mem_bot.mpr rfl
      · exact absurd hτ hstab_ne
    have hcard_stab : Nat.card (MulAction.stabilizer (M ≃ₐ[F] M) Q) = 1 := by
      rw [hstab_bot, Subgroup.card_bot]
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 F) Q, he1, one_mul]
      at hcard_stab
    exact ⟨he1, hcard_stab⟩

/-- Complete splitting above `2` when `α ≡ 1 (mod 8)` for `M = F(r)` (`r^2 = α`). -/
theorem quarticSplitsCompletelySqrtModEight
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg : Module.finrank F M ≤ 2) {α : 𝓞 F} (h8 : α - 1 ∈ Ideal.span {(8 : 𝓞 F)})
    {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤)
    {𝔭 : Ideal (𝓞 F)} [𝔭.IsPrime] (h2 : (2 : 𝓞 F) ∈ 𝔭)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    Q.ramificationIdx (𝓞 F) = 1 ∧ Q.inertiaDeg (𝓞 F) = 1 := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h8
  have h4 : α - 1 ∈ Ideal.span {(4 : 𝓞 F)} :=
    Ideal.mem_span_singleton.mpr ⟨2 * k, by linear_combination hk⟩
  have hα_not : α ∉ 𝔭 := fun h ↦ by
    have h8_mem : (8 : 𝓞 F) * k ∈ 𝔭 :=
      (show (8 : 𝓞 F) * k = (2 : 𝓞 F) * (4 * k) by ring) ▸ Ideal.mul_mem_right _ _ h2
    exact ‹𝔭.IsPrime›.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr
      ((show (1 : 𝓞 F) = α - 8 * k by linear_combination -hk) ▸ 𝔭.sub_mem h h8_mem))
  have hunr : _root_.Algebra.IsUnramifiedIn (𝓞 M) 𝔭 :=
    isUnramifiedIn_adjoin_sqrt_of_sub_one_mem_four h4 hr hgen hα_not
  have he1 : Q.ramificationIdx (𝓞 F) = 1 :=
    _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := 𝓞 F) hunr ‹Q.LiesOver 𝔭›
  refine ramification_inertia_eq_one_of_deg_le_two hdeg Q he1 (fun _ σ hσ1 _ hmem ↦ ?_)
    hr hgen
  have hσ_r : σ r = -r := algEquiv_sqrt_eq_neg hr hgen hσ1
  let y : M := (1 + r) / 2
  have hy_eq : y ^ 2 - y = algebraMap (𝓞 F) M (2 * k) := by
    have h8k : algebraMap F M (α : F) = 1 + 8 * algebraMap (𝓞 F) M k := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F M,
        show α = 1 + 8 * k by linear_combination hk]
      simp [map_add, map_mul, map_ofNat]
    calc y ^ 2 - y = (r ^ 2 - 1) / 4 := by dsimp [y]; ring
      _ = ((1 + 8 * algebraMap (𝓞 F) M k) - 1) / 4 := by rw [hr, h8k]
      _ = algebraMap (𝓞 F) M (2 * k) := by rw [map_mul, map_ofNat]; ring
  let y_int : 𝓞 M := ⟨y, isIntegral_trans (R := ℤ) y
    ⟨X ^ 2 - X - C (2 * k), by monicity!, by
      simpa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 F) M] using hy_eq⟩⟩
  have hσ_yint : σ • y_int = 1 - y_int := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_sub, map_one, NumberField.algebraMap_smul_eq_apply,
      show algebraMap (𝓞 M) M y_int = y from rfl]
    change σ ((1 + r) / 2) = 1 - (1 + r) / 2
    rw [map_div₀, map_add, map_one, map_ofNat, hσ_r]; ring
  have hprod_mem : y_int * (y_int - 1) ∈ Q := by
    have heq' : y_int * (y_int - 1) = algebraMap (𝓞 F) (𝓞 M) (2 * k) :=
      FaithfulSMul.algebraMap_injective (𝓞 M) M (by
        rw [map_mul, map_sub, map_one, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M]
        change y * (y - 1) = algebraMap (𝓞 F) M (2 * k)
        calc y * (y - 1) = y ^ 2 - y := by ring
          _ = algebraMap (𝓞 F) M (2 * k) := hy_eq)
    rw [heq']
    exact ((Ideal.mem_of_liesOver Q 𝔭 (2 * k)).mp (Ideal.mul_mem_right k 𝔭 h2) :
      algebraMap (𝓞 F) (𝓞 M) (2 * k) ∈ Q)
  have hnot_both : ¬ (y_int ∈ Q ∧ y_int - 1 ∈ Q) := by
    rintro ⟨h1, h2'⟩
    exact ‹Q.IsPrime›.ne_top ((Ideal.eq_top_iff_one Q).mpr
      ((show (1 : 𝓞 M) = y_int - (y_int - 1) by ring) ▸ Q.sub_mem h1 h2'))
  have hQeq : σ • Q = Q := MulAction.mem_stabilizer_iff.mp hmem
  rcases ‹Q.IsPrime›.mul_mem_iff_mem_or_mem.mp hprod_mem with h1 | h2'
  · have hsmul : σ • y_int ∈ Q := hQeq ▸ Ideal.smul_mem_pointwise_smul_iff.mpr h1
    exact hnot_both
      ⟨h1, (show y_int - 1 = -(σ • y_int) by rw [hσ_yint]; ring) ▸ Q.neg_mem hsmul⟩
  · have hsmul : σ • (y_int - 1) ∈ Q := hQeq ▸ Ideal.smul_mem_pointwise_smul_iff.mpr h2'
    exact hnot_both
      ⟨(show y_int = -(σ • (y_int - 1)) by rw [smul_sub, hσ_yint, smul_one]; ring) ▸
        Q.neg_mem hsmul, h2'⟩

/-- If `K ≤ L` are finite subextensions of `SeparableClosure ℚ / ℚ`, `K` is unramified at a
rational prime `p`, and every prime of `𝓞 L` above every prime `𝔭` of `𝓞 K` over `(p)` is
unramified over `𝔭`, then `L` is unramified at `p`. -/
theorem quarticIsUnramifiedAtPrimeTower
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L] (hle : K ≤ L) {p : ℕ}
    (hK : IsUnramifiedAtPrime K p)
    (hKL : let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
      ∀ (𝔭 : Ideal (𝓞 K)), 𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) →
        _root_.Algebra.IsUnramifiedIn (𝓞 L) 𝔭) :
    IsUnramifiedAtPrime L p := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun n ↦ by simp
  rw [isUnramifiedAtPrime_iff]
  dsimp only
  intro Q hQp hQover
  let 𝔭 : Ideal (𝓞 K) := Q.under (𝓞 K)
  have _ : 𝔭.IsPrime := Ideal.IsPrime.under (𝓞 K) Q
  have _ : Q.LiesOver 𝔭 := ⟨rfl⟩
  have h𝔭_over : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    change Ideal.span {(p : ℤ)} = (Q.under (𝓞 K)).under ℤ
    rw [Ideal.under_under]
    exact hQover.over
  have hK_unr : _root_.Algebra.IsUnramifiedAt ℤ 𝔭 :=
    (isUnramifiedAtPrime_iff K p).mp hK 𝔭 inferInstance h𝔭_over
  have hKL_unr : _root_.Algebra.IsUnramifiedAt (𝓞 K) Q :=
    hKL 𝔭 inferInstance h𝔭_over Q hQp inferInstance
  rw [← Ideal.ramificationIdx_eq_one_iff]
  rw [Ideal.ramificationIdx_tower (R := ℤ) 𝔭 Q,
    Ideal.ramificationIdx_eq_one_iff.mpr hK_unr,
    Ideal.ramificationIdx_eq_one_iff.mpr hKL_unr, mul_one]

/-! ### 2. Tame Cyclic Inertia & Finite-Group Identifications (`A₄`, `S₄`, `S₃`) -/

/-- If `M / ℚ` is a Galois number field and `w` is a height-one prime of `𝓞 M` above a rational
prime `p` with `p ∤ w.asIdeal.ramificationIdx ℤ`, then the inertia subgroup
`w.asIdeal.inertia (M ≃ₐ[ℚ] M)` is cyclic, and any Frobenius `φ ∈ stabilizer w.asIdeal`
conjugates inertia elements by `t ↦ t ^ p`. -/
theorem quarticTameInertiaConjugation
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 M))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal]
    (htame : ¬ p ∣ w.asIdeal.ramificationIdx ℤ) :
    IsCyclic (w.asIdeal.inertia (M ≃ₐ[ℚ] M)) ∧
      ∀ (φ : M ≃ₐ[ℚ] M), IsArithFrobAt (𝓞 ℚ) φ w.asIdeal →
        ∀ t ∈ w.asIdeal.inertia (M ≃ₐ[ℚ] M),
          φ * t * φ⁻¹ = t ^ p := by
  let vp := ratPrimePlace p hp
  have _ : Finite (𝓞 ℚ ⧸ vp.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient vp.ne_bot
  have _ : Finite (𝓞 M ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : IsGalois (vp.adicCompletion ℚ) (w.adicCompletion M) :=
    HeightOneSpectrum.isGalois_adicCompletion vp w
  have htame_loc : TauCeti.IsTamelyRamified (vp.adicCompletion ℚ) (w.adicCompletion M) := by
    rw [HeightOneSpectrum.isTamelyRamified_adicCompletion_iff vp w]
    intro hzero
    have hmem : (w.asIdeal.ramificationIdx (𝓞 ℚ) : 𝓞 ℚ) ∈ vp.asIdeal := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem]
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd vp,
      absNorm_ratPrimePlace p hp, Ideal.ramificationIdx_ringOfIntegers_rat_eq_int] at hmem
    exact htame hmem
  set K_vp := vp.adicCompletion ℚ
  set L_w := w.adicCompletion M
  have hG1_bot : TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 1 = ⊥ :=
    (TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified
      K_vp L_w).mpr htame_loc
  let qHom : TauCeti.IsLocalRing.ramificationGroup (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 →*
      TauCeti.IsLocalRing.RamificationGroupGraded (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 :=
    QuotientGroup.mk' _
  have hqHom_inj : Function.Injective qHom := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', eq_bot_iff]; intro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    have hx1 : x.1 ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 1 := by
      rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]; exact hx
    rw [hG1_bot, Subgroup.mem_bot] at hx1; exact Subtype.ext hx1
  have _ := TauCeti.isCyclic_ramificationGroupGraded_zero L_w (L_w ≃ₐ[K_vp] L_w)
  have hcyc_comp : IsCyclic
      (TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 0) := by
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
    exact isCyclic_of_injective qHom hqHom_inj
  have hmap_ram := HeightOneSpectrum.map_ramificationGroup_decompositionHom vp w 0
  have hinj_dec := HeightOneSpectrum.decompositionHom_injective vp w
  let eqv2 := (Subgroup.equivMapOfInjective _ _ hinj_dec).trans (MulEquiv.subgroupCongr hmap_ram)
  have hcyc_stab : IsCyclic (w.asIdeal.ramificationGroup
      (MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal) 0) :=
    isCyclic_of_surjective eqv2.symm.toMonoidHom eqv2.symm.surjective
  have hram0_inertia :
      w.asIdeal.ramificationGroup (M ≃ₐ[ℚ] M) 0 = w.asIdeal.inertia (M ≃ₐ[ℚ] M) := by
    ext γ; rw [Ideal.mem_ramificationGroup_iff, Ideal.mem_inertia]; simp only [zero_add, pow_one]
  let eqv3 := Subgroup.subgroupOfEquivOfLe
    (w.asIdeal.ramificationGroup_le_stabilizer (G := (M ≃ₐ[ℚ] M)) 0)
  have hsub_eq : w.asIdeal.ramificationGroup
      (MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal) 0 =
      (w.asIdeal.ramificationGroup (M ≃ₐ[ℚ] M) 0).subgroupOf
        (MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal) :=
    (Ideal.ramificationGroup_subgroupOf (Q := w.asIdeal)
      (H := MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal) (i := 0)).symm
  let eqv4 := (MulEquiv.subgroupCongr hsub_eq).trans eqv3
  have hcyc_inertia : IsCyclic (w.asIdeal.inertia (M ≃ₐ[ℚ] M)) := by
    rw [← hram0_inertia]; exact isCyclic_of_surjective eqv4.toMonoidHom eqv4.surjective
  refine ⟨hcyc_inertia, fun φ hφ t ht ↦ ?_⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L_w]
  let t_stab : MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal :=
    ⟨t, w.asIdeal.inertia_le_stabilizer ht⟩
  have hloc_mem : ∀ (u : MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal),
      (u : M ≃ₐ[ℚ] M) ∈ w.asIdeal.inertia (M ≃ₐ[ℚ] M) →
      decompositionHom vp w u ∈
        TauCeti.IsLocalRing.ramificationGroup (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 := fun u hu ↦ by
    have h0 : decompositionHom vp w u ∈
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 0 := by
      dsimp only [K_vp, L_w]
      change _ ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup
        (vp.adicCompletion ℚ) (w.adicCompletion M) (0 : ℕ)
      rw [← mem_ramificationGroup_iff_decompositionHom_mem vp 0 u]
      exact hram0_inertia.symm ▸ hu
    rwa [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def] at h0
  let t_loc : TauCeti.IsLocalRing.ramificationGroup (L_w ≃ₐ[K_vp] L_w) 𝒪[L_w] 0 :=
    ⟨decompositionHom vp w t_stab, hloc_mem t_stab ht⟩
  let φ_stab : MulAction.stabilizer (M ≃ₐ[ℚ] M) w.asIdeal := ⟨φ, hφ.mem_stabilizer⟩
  let φ_loc : L_w ≃ₐ[K_vp] L_w := decompositionHom vp w φ_stab
  have hφ_res : ∀ x : 𝓀[L_w], φ_loc • x = x ^ p := by
    intro x
    obtain ⟨y, rfl⟩ := w.residueFieldEquivAdicCompletion (K := M).surjective x
    change (MulSemiringAction.toAlgAut (L_w ≃ₐ[K_vp] L_w) 𝓀[K_vp] 𝓀[L_w] φ_loc)
        (w.residueFieldEquivAdicCompletion (K := M) y) = _
    have _ : Finite (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) :=
      Ring.HasFiniteQuotients.finiteQuotient (by rw [← hw_over.over]; exact vp.ne_bot)
    let _ : Fintype (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) := Fintype.ofFinite _
    rw [← residueFieldEquivAdicCompletion_stabilizerHom vp w φ_stab y,
      Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic w.asIdeal hφ,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]
    have hcard_res : Fintype.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) = p := by
      rw [Fintype.card_eq_nat_card, ← hw_over.over, ← Submodule.cardQuot_apply,
        ← Ideal.absNorm_apply, absNorm_ratPrimePlace p hp]
    rw [hcard_res]
  have hconj_tame := TauCeti.tameCharacter_conj_of_smul_eq_pow hπ hφ_res t_loc
  have hconj_stab : (φ * t * φ⁻¹) • w.asIdeal = w.asIdeal := by
    rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp (inv_mem hφ.mem_stabilizer),
      MulAction.mem_stabilizer_iff.mp (w.asIdeal.inertia_le_stabilizer ht),
      MulAction.mem_stabilizer_iff.mp hφ.mem_stabilizer]
  have hconj_inertia : φ * t * φ⁻¹ ∈ w.asIdeal.inertia (M ≃ₐ[ℚ] M) := by
    rw [← MulAction.mem_stabilizer_iff.mp hφ.mem_stabilizer, Ideal.inertia_smul]
    exact Subgroup.mem_map_of_mem (MulAut.conj φ).toMonoidHom ht
  have hconj_eq : MulAut.conjNormal φ_loc t_loc =
      ⟨decompositionHom vp w ⟨φ * t * φ⁻¹, MulAction.mem_stabilizer_iff.mpr hconj_stab⟩,
        hloc_mem _ hconj_inertia⟩ := by
    apply Subtype.ext; change φ_loc * t_loc.1 * φ_loc⁻¹ = _
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  have hpow_eq : t_loc ^ p =
      ⟨decompositionHom vp w ⟨t ^ p, pow_mem (w.asIdeal.inertia_le_stabilizer ht) p⟩,
        hloc_mem _ (pow_mem ht p)⟩ := by
    apply Subtype.ext; change (decompositionHom vp w t_stab) ^ p = _; rw [← map_pow]; rfl
  have hinj_tame : Function.Injective (TauCeti.tameCharacter (G := L_w ≃ₐ[K_vp] L_w) hπ) := by
    intro a b hab
    have hab' : TauCeti.tameCharacterGraded hπ (QuotientGroup.mk a) =
        TauCeti.tameCharacterGraded hπ (QuotientGroup.mk b) :=
      (TauCeti.tameCharacterGraded_mk hπ a).trans
        (hab.trans (TauCeti.tameCharacterGraded_mk hπ b).symm)
    have hq := TauCeti.tameCharacterGraded_injective hπ hab'
    rw [QuotientGroup.eq] at hq
    have ha1 : a⁻¹ * b = 1 := by
      let u0 := a⁻¹ * b
      have hx : (u0 : L_w ≃ₐ[K_vp] L_w) ∈
          TauCeti.LocalFieldsRamification.lowerRamificationGroup K_vp L_w 1 := by
        rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]; exact hq
      rw [hG1_bot, Subgroup.mem_bot] at hx; exact Subtype.ext hx
    exact inv_mul_eq_one.mp ha1
  have hloc_eq : MulAut.conjNormal φ_loc t_loc = t_loc ^ p :=
    hinj_tame (hconj_tame.trans (map_pow _ _ _).symm)
  rw [hconj_eq, hpow_eq, Subtype.mk.injEq] at hloc_eq
  exact congrArg Subtype.val (hinj_dec hloc_eq)

private lemma permFinThree_exists_conj_pair (x y : Equiv.Perm (Fin 3))
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) (hy2 : y ^ 2 = 1) (hy1 : y ≠ 1) (hxy : x * y ≠ 1) :
    ∃ τ : Equiv.Perm (Fin 3),
      x = τ * Equiv.swap 0 1 * τ⁻¹ ∧ y = τ * Equiv.swap 1 2 * τ⁻¹ := by
  have hfin : ∀ (x y : Equiv.Perm (Fin 3)),
      x ^ 2 = 1 → x ≠ 1 → y ^ 2 = 1 → y ≠ 1 → x * y ≠ 1 →
      ∃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
        x = τ * Equiv.swap 0 1 * τ⁻¹ ∧ y = τ * Equiv.swap 1 2 * τ⁻¹ := by decide
  obtain ⟨τ, -, hτ⟩ := hfin x y hx2 hx1 hy2 hy1 hxy
  exact ⟨τ, hτ⟩

private lemma permFinThree_mem_six_elts (x : Equiv.Perm (Fin 3)) :
    x ∈ ({1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by
  revert x; decide

/-- Every automorphism of `Equiv.Perm (Fin 3)` is inner. -/
theorem quarticPermFinThreeMulAutConj (φ : MulAut (Equiv.Perm (Fin 3))) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ σ : Equiv.Perm (Fin 3), φ σ = τ * σ * τ⁻¹ := by
  classical
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha_sq : (φ a) ^ 2 = 1 := by rw [← map_pow, show a ^ 2 = 1 by decide, map_one]
  have ha_ne1 : φ a ≠ 1 := fun h ↦ by
    have ha1 : a = 1 := φ.injective (h.trans (map_one φ).symm); revert ha1; decide
  have hb_sq : (φ b) ^ 2 = 1 := by rw [← map_pow, show b ^ 2 = 1 by decide, map_one]
  have hb_ne1 : φ b ≠ 1 := fun h ↦ by
    have hb1 : b = 1 := φ.injective (h.trans (map_one φ).symm); revert hb1; decide
  have hab_ne1 : φ a * φ b ≠ 1 := fun h ↦ by
    rw [← map_mul] at h
    have hab1 : a * b = 1 := φ.injective (h.trans (map_one φ).symm); revert hab1; decide
  obtain ⟨τ, hτa, hτb⟩ := permFinThree_exists_conj_pair (φ a) (φ b)
    ha_sq ha_ne1 hb_sq hb_ne1 hab_ne1
  refine ⟨τ, fun σ ↦ ?_⟩
  have hgen : Submonoid.closure ({a, b} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_mem := permFinThree_mem_six_elts x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    have ha_mem : a ∈ Submonoid.closure ({a, b} : Set (Equiv.Perm (Fin 3))) :=
      Submonoid.subset_closure (by simp)
    have hb_mem : b ∈ Submonoid.closure ({a, b} : Set (Equiv.Perm (Fin 3))) :=
      Submonoid.subset_closure (by simp)
    rcases hx_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Submonoid.one_mem _
    · exact ha_mem
    · exact hb_mem
    · exact Submonoid.mul_mem _ ha_mem hb_mem
    · exact Submonoid.mul_mem _ hb_mem ha_mem
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ ha_mem hb_mem) ha_mem
  have heq : φ.toMonoidHom = (MulAut.conj τ).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_denseM hgen; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hτa
    · exact hτb
  exact DFunLike.congr_fun heq σ

/-- Any subgroup of order `4` in `alternatingGroup (Fin 4)` is `kleinFour (Fin 4)`. -/
theorem quarticAlternatingFourUniqueSubgroupCardFour
    (N : Subgroup (alternatingGroup (Fin 4))) (hN : Nat.card N = 4) :
    N = alternatingGroup.kleinFour (Fin 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 N := IsPGroup.iff_card.mpr ⟨2, by rw [hN]; decide⟩
  obtain ⟨S, hNS⟩ := hP2.exists_le_sylow
  have hcard4 : Nat.card (Fin 4) = 4 := by simp
  have hS_eq : (S : Subgroup (alternatingGroup (Fin 4))) = alternatingGroup.kleinFour (Fin 4) :=
    alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four hcard4 S
  exact Subgroup.eq_of_le_of_card_ge (hS_eq ▸ hNS)
    (by rw [hN, alternatingGroup.kleinFour_card_of_card_eq_four hcard4])

/-- Normalizer of a `4`-cycle subgroup in `Equiv.Perm (Fin 4)` has cardinality `8`. -/
theorem quarticPermFinFourCardNormalizerFourCycle
    {t : Equiv.Perm (Fin 4)} (ht : orderOf t = 4) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers t : Set (Equiv.Perm (Fin 4)))) = 8 := by
  classical
  have ht4 : t ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ht])
  have ht2 : t ^ 2 ≠ 1 := fun h ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one h; rw [ht] at hdvd; omega
  have hcard_norm : ∀ x : Equiv.Perm (Fin 4), x ^ 4 = 1 → x ^ 2 ≠ 1 →
      (Finset.univ.filter fun g : Equiv.Perm (Fin 4) ↦
        g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x ^ 3).card = 8 := by decide
  let S := Subgroup.normalizer (Subgroup.zpowers t : Set (Equiv.Perm (Fin 4)))
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert hcard_norm t ht4 ht2 using 2
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg
    have hmem : g * t * g⁻¹ ∈ Subgroup.zpowers t :=
      ((Subgroup.mem_normalizer_iff.mp hg) t).mp (Subgroup.mem_zpowers t)
    have hord : orderOf (g * t * g⁻¹) = 4 :=
      (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t).trans ht
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk_mod : t ^ k = t ^ (k % 4).toNat := by
      have hk_eq : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
      have hnn : (0 : ℤ) ≤ k % 4 := Int.emod_nonneg k (by decide)
      calc t ^ k = t ^ (4 * (k / 4) + k % 4) := by rw [← hk_eq]
        _ = (t ^ (4 : ℕ)) ^ (k / 4) * t ^ (k % 4) := by rw [zpow_add, zpow_mul]; rfl
        _ = t ^ (k % 4) := by rw [ht4, one_zpow, one_mul]
        _ = t ^ (k % 4).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [← hk, hk_mod] at hord ⊢
    have hcases : (k % 4).toNat = 0 ∨ (k % 4).toNat = 1 ∨
        (k % 4).toNat = 2 ∨ (k % 4).toNat = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0, pow_zero, orderOf_one] at hord; omega
    · left; rw [h1, pow_one]
    · exfalso
      have hsq2 : (t ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact ht4
      have hdvd := orderOf_dvd_of_pow_eq_one hsq2
      rw [h2] at hord; rw [hord] at hdvd; omega
    · right; rw [h3]
  · intro hconj; rw [Subgroup.mem_normalizer_iff]; intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hgk : g * t ^ k * g⁻¹ = (g * t * g⁻¹) ^ k := map_zpow (MulAut.conj g) t k
      rw [hgk]
      rcases hconj with h1 | h3
      · rw [h1]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) k
      · rw [h3]; exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) 3) k
    · intro hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hgk : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rw [← hk] at hgk
      have hg_inv : g⁻¹ * t * g = t ^ 3 ∨ g⁻¹ * t * g = t := by
        rcases hconj with h1 | h3
        · right; calc g⁻¹ * t * g = g⁻¹ * (g * t * g⁻¹) * g := by rw [h1]
            _ = t := by group
        · left
          have ht3_3 : (t ^ 3) ^ 3 = t := by
            calc (t ^ 3) ^ 3 = (t ^ 4) ^ 2 * t := by group
              _ = t := by rw [ht4, one_pow, one_mul]
          calc g⁻¹ * t * g = g⁻¹ * ((g * t * g⁻¹) ^ 3) * g := by rw [h3, ht3_3]
            _ = (g⁻¹ * (g * t * g⁻¹) * g) ^ 3 :=
              map_pow (MulAut.conj g⁻¹) (g * t * g⁻¹) 3
            _ = t ^ 3 := by congr 1; group
      have hmap : g⁻¹ * t ^ k * g = (g⁻¹ * t * g) ^ k := map_zpow (MulAut.conj g⁻¹) t k
      rw [← hgk, hmap]
      rcases hg_inv with h3 | h1
      · rw [h3]; exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) 3) k
      · rw [h1]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) k

private lemma permFinFour_odd_involution_conj_order_three
    {g : Equiv.Perm (Fin 4)} (hg2 : g ^ 2 = 1) (hg_odd : Equiv.Perm.sign g ≠ 1) :
    ∃ h : Equiv.Perm (Fin 4), (g * (h * g * h⁻¹)) ^ 3 = 1 ∧ g * (h * g * h⁻¹) ≠ 1 := by
  have hall : ∀ x : Equiv.Perm (Fin 4), x ^ 2 = 1 → Equiv.Perm.sign x ≠ 1 →
      x ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
        Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3} : Finset (Equiv.Perm (Fin 4))) := by
    decide
  have hmem := hall g hg2 hg_odd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 2 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 3 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 2 0, by decide, by decide⟩
  · exact ⟨Equiv.swap 3 0, by decide, by decide⟩
  · exact ⟨Equiv.swap 3 0, by decide, by decide⟩

/-- The unique normal subgroup of order `4` in `Equiv.Perm (Fin 4)` is
`TauCeti.symmetricGroupFourMatchingHom.ker`. -/
theorem quarticPermFinFourUniqueNormalCardFour
    (N : Subgroup (Equiv.Perm (Fin 4))) [N.Normal] (hN : Nat.card N = 4) :
    N = TauCeti.symmetricGroupFourMatchingHom.ker := by
  have hle_alt : N ≤ alternatingGroup (Fin 4) := by
    intro g hg
    have hord_dvd : orderOf g ∣ 4 := by
      rw [← Subgroup.orderOf_mk g hg]
      have hd := orderOf_dvd_natCard (⟨g, hg⟩ : N); rwa [hN] at hd
    have hord_ne4 : orderOf g ≠ 4 := fun hord4 ↦ by
      have hle : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≤
          Subgroup.normalizer (N : Set (Equiv.Perm (Fin 4))) := by
        intro x _; rw [Subgroup.mem_normalizer_iff]; intro y
        refine ⟨fun hy ↦ ‹N.Normal›.conj_mem y hy x, fun hy ↦ ?_⟩
        have hc := ‹N.Normal›.conj_mem (x * y * x⁻¹) hy x⁻¹
        rwa [show x⁻¹ * (x * y * x⁻¹) * x⁻¹⁻¹ = y by group] at hc
      have hN_eq : N = Subgroup.zpowers g :=
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
          (by rw [Nat.card_zpowers, hord4, hN])).symm
      rw [hN_eq] at hle
      have hdvd := Subgroup.card_dvd_of_le hle
      rw [quarticPermFinFourCardNormalizerFourCycle hord4, Subgroup.card_top, Nat.card_perm] at hdvd
      norm_num at hdvd
    have hg2 : g ^ 2 = 1 := by
      have hmem_div : orderOf g ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hord_dvd, by decide⟩
      have hdiv4 : Nat.divisors 4 = {1, 2, 4} := by decide
      rw [hdiv4] at hmem_div; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_div
      rcases hmem_div with h1 | h2 | h4
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h2])
      · exact absurd h4 hord_ne4
    by_cases hg_even : Equiv.Perm.sign g = 1
    · exact Equiv.Perm.mem_alternatingGroup.mpr hg_even
    · exfalso
      obtain ⟨h, hcube, hne1⟩ := permFinFour_odd_involution_conj_order_three hg2 hg_even
      let z := g * (h * g * h⁻¹)
      have hzN : z ∈ N := N.mul_mem hg (‹N.Normal›.conj_mem g hg h)
      have hord3 : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
      have hord4' : orderOf z ∣ 4 := by
        rw [← Subgroup.orderOf_mk z hzN]
        have hd := orderOf_dvd_natCard (⟨z, hzN⟩ : N); rwa [hN] at hd
      exact hne1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hord3 hord4')))
  let N_alt : Subgroup (alternatingGroup (Fin 4)) := N.subgroupOf (alternatingGroup (Fin 4))
  have hmap_eq : N_alt.map (alternatingGroup (Fin 4)).subtype = N := by
    ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, N_alt]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hg ↦ ⟨⟨g, hle_alt hg⟩, hg, rfl⟩⟩
  have hN_alt_card : Nat.card N_alt = 4 := by
    rw [← Subgroup.card_map_of_injective (alternatingGroup (Fin 4)).subtype_injective,
      hmap_eq, hN]
  rw [← hmap_eq, quarticAlternatingFourUniqueSubgroupCardFour N_alt hN_alt_card,
    TauCeti.ker_symmetricGroupFourMatchingHom]

private lemma alternatingGroupFour_conj_swap_zero_one :
    ∃ ψ : MulAut (alternatingGroup (Fin 4)),
      ∀ g : alternatingGroup (Fin 4),
        TauCeti.alternatingGroupFourZModThreeHom (ψ g) =
          (TauCeti.alternatingGroupFourZModThreeHom g)⁻¹ := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let ψ : MulAut (alternatingGroup (Fin 4)) :=
    { toFun := fun g ↦ ⟨s * g.1 * s⁻¹,
        (alternatingGroup (Fin 4)).normal_of_characteristic.conj_mem g.1 g.2 s⟩
      invFun := fun g ↦ ⟨s⁻¹ * g.1 * s, by
        have hc := (alternatingGroup (Fin 4)).normal_of_characteristic.conj_mem g.1 g.2 s⁻¹
        simpa using hc⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group)
      map_mul' := fun g h ↦ Subtype.ext (by simp [mul_assoc]) }
  refine ⟨ψ, fun g ↦ ?_⟩
  rw [TauCeti.alternatingGroupFourZModThreeHom_eq_iff]
  have hψg : (ψ g : Equiv.Perm (Fin 4)) = s * (g : Equiv.Perm (Fin 4)) * s⁻¹ := rfl
  rw [hψg, map_mul, map_mul, map_inv, show s = Equiv.swap 0 1 from rfl,
    TauCeti.symmetricGroupFourMatchingHom_swap_zero_one,
    TauCeti.symmetricGroupFourMatchingHom_coe_eq_pow g]
  have hconj_pow : ∀ r : Multiplicative (ZMod 3),
      Equiv.swap (1 : Fin 3) 2 * [0, 1, 2].formPerm ^ (Multiplicative.toAdd r).val *
        (Equiv.swap (1 : Fin 3) 2)⁻¹ =
        [0, 1, 2].formPerm ^ (Multiplicative.toAdd r⁻¹).val := by decide
  exact hconj_pow (TauCeti.alternatingGroupFourZModThreeHom g)

private lemma mulAut_zmod_three_eq_id_or_inv
    (φ : MulAut (Multiplicative (ZMod 3))) :
    (∀ x, φ x = x) ∨ (∀ x, φ x = x⁻¹) := by
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have hne1 : φ g₁ ≠ 1 := fun h ↦ by
    have h0 : g₁ = 1 := φ.injective (h.trans (map_one φ).symm); revert h0; decide
  have hcases : ∀ y : Multiplicative (ZMod 3), y ≠ 1 → y = g₁ ∨ y = g₁⁻¹ := by decide
  have hall_pow : ∀ x : Multiplicative (ZMod 3), x = 1 ∨ x = g₁ ∨ x = g₁ ^ 2 := by decide
  have hg₁_sq : g₁ ^ 2 = g₁⁻¹ := by decide
  rcases hcases (φ g₁) hne1 with h_id | h_inv
  · left; intro x
    rcases hall_pow x with rfl | rfl | rfl
    · exact map_one φ
    · exact h_id
    · rw [map_pow, h_id]
  · right; intro x
    rcases hall_pow x with rfl | rfl | rfl
    · rw [map_one, inv_one]
    · exact h_inv
    · rw [map_pow, h_inv, inv_pow, hg₁_sq, inv_inv]

private lemma align_surjective_hom_equiv
    {G Q₁ Q₂ : Type*} [Group G] [Group Q₁] [Group Q₂]
    (f₁ : G →* Q₁) (hf₁ : Function.Surjective f₁)
    (f₂ : G →* Q₂) (hf₂ : Function.Surjective f₂)
    (hker : f₁.ker = f₂.ker) :
    ∃ φ : Q₂ ≃* Q₁, ∀ g : G, f₁ g = φ (f₂ g) := by
  let q₁ := QuotientGroup.quotientKerEquivOfSurjective f₁ hf₁
  let q₂ := QuotientGroup.quotientKerEquivOfSurjective f₂ hf₂
  let qCongr : (G ⧸ f₂.ker) ≃* (G ⧸ f₁.ker) :=
    QuotientGroup.congr f₂.ker f₁.ker (MulEquiv.refl G) (by simpa using hker.symm)
  refine ⟨(q₂.symm.trans qCongr).trans q₁, fun g ↦ ?_⟩
  have hmk : q₂.symm (f₂ g) = QuotientGroup.mk g :=
    q₂.injective (by rw [q₂.apply_symm_apply]; rfl)
  change f₁ g = q₁ (qCongr (q₂.symm (f₂ g)))
  rw [hmk]; rfl

/-- Aligns an `A₄`-isomorphism `G ≃* alternatingGroup (Fin 4)` with a surjection `res` and
an isomorphism `e₃ : Q ≃* Multiplicative (ZMod 3)`. -/
theorem quarticAlignAlternatingGroupFourEquiv
    {G : Type*} [Group G] (e₄₀ : G ≃* alternatingGroup (Fin 4))
    {Q : Type*} [Group Q] (res : G →* Q) (hres_surj : Function.Surjective res)
    (e₃ : Q ≃* Multiplicative (ZMod 3))
    (hker : res.ker.map e₄₀.toMonoidHom = alternatingGroup.kleinFour (Fin 4)) :
    ∃ e₄ : G ≃* alternatingGroup (Fin 4),
      ∀ g : G, TauCeti.alternatingGroupFourZModThreeHom (e₄ g) = e₃ (res g) := by
  let π := TauCeti.alternatingGroupFourZModThreeHom
  let f₁ : G →* Multiplicative (ZMod 3) := π.comp e₄₀.toMonoidHom
  let f₂ : G →* Multiplicative (ZMod 3) := e₃.toMonoidHom.comp res
  have hk₁ : f₁.ker = res.ker := by
    apply Subgroup.map_injective (f := e₄₀.toMonoidHom) e₄₀.injective
    rw [hker]; ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rwa [← TauCeti.ker_alternatingGroupFourZModThreeHom, MonoidHom.mem_ker]
    · intro hx
      rw [← TauCeti.ker_alternatingGroupFourZModThreeHom, MonoidHom.mem_ker] at hx
      refine ⟨e₄₀.symm x, ?_, e₄₀.apply_symm_apply x⟩
      change π (e₄₀ (e₄₀.symm x)) = 1; rwa [e₄₀.apply_symm_apply]
  obtain ⟨φ, hφ⟩ := align_surjective_hom_equiv f₁
    (TauCeti.alternatingGroupFourZModThreeHom_surjective.comp e₄₀.surjective)
    f₂ (e₃.surjective.comp hres_surj)
    (hk₁.trans (MonoidHom.ker_comp_of_injective res e₃.toMonoidHom e₃.injective).symm)
  rcases mulAut_zmod_three_eq_id_or_inv φ with hid | hinv
  · exact ⟨e₄₀, fun g ↦ (hφ g).trans (hid (f₂ g))⟩
  · obtain ⟨ψ, hψ⟩ := alternatingGroupFour_conj_swap_zero_one
    refine ⟨e₄₀.trans ψ, fun g ↦ ?_⟩
    change π (ψ (e₄₀ g)) = f₂ g
    rw [hψ, show π (e₄₀ g) = f₁ g from rfl, hφ g, hinv (f₂ g), inv_inv]

/-- Aligns an `S₄`-isomorphism `G ≃* Equiv.Perm (Fin 4)` with a surjection `res` and an
isomorphism `e₆ : Q ≃* Equiv.Perm (Fin 3)`. -/
theorem quarticAlignPermFinFourEquiv
    {G : Type*} [Group G] (e₄₀ : G ≃* Equiv.Perm (Fin 4))
    {Q : Type*} [Group Q] (res : G →* Q) (hres_surj : Function.Surjective res)
    (e₆ : Q ≃* Equiv.Perm (Fin 3))
    (hker : res.ker.map e₄₀.toMonoidHom = TauCeti.symmetricGroupFourMatchingHom.ker) :
    ∃ e₄ : G ≃* Equiv.Perm (Fin 4),
      ∀ g : G, TauCeti.symmetricGroupFourMatchingHom (e₄ g) = e₆ (res g) := by
  let π := TauCeti.symmetricGroupFourMatchingHom
  let f₁ : G →* Equiv.Perm (Fin 3) := π.comp e₄₀.toMonoidHom
  let f₂ : G →* Equiv.Perm (Fin 3) := e₆.toMonoidHom.comp res
  have hk₁ : f₁.ker = res.ker := by
    apply Subgroup.map_injective (f := e₄₀.toMonoidHom) e₄₀.injective
    rw [hker]; ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨fun ⟨_, hg, h⟩ ↦ h ▸ hg, fun hx ↦ ⟨e₄₀.symm x, ?_, e₄₀.apply_symm_apply x⟩⟩
    change π (e₄₀ (e₄₀.symm x)) = 1; rwa [e₄₀.apply_symm_apply]
  obtain ⟨φ, hφ⟩ := align_surjective_hom_equiv f₁
    (TauCeti.symmetricGroupFourMatchingHom_surjective.comp e₄₀.surjective)
    f₂ (e₆.surjective.comp hres_surj)
    (hk₁.trans (MonoidHom.ker_comp_of_injective res e₆.toMonoidHom e₆.injective).symm)
  obtain ⟨τ, hτ⟩ := quarticPermFinThreeMulAutConj φ
  obtain ⟨u, hu⟩ := TauCeti.symmetricGroupFourMatchingHom_surjective τ⁻¹
  refine ⟨e₄₀.trans (MulAut.conj u), fun g ↦ ?_⟩
  change π (u * e₄₀ g * u⁻¹) = f₂ g
  rw [map_mul, map_mul, map_inv, hu, show π (e₄₀ g) = f₁ g from rfl, hφ g, hτ (f₂ g)]
  group

/-! ### 3. Galois Action on Height-One Primes and Biquadratic Subextension Helpers -/

/-- Galois action of `K ≃ₐ[ℚ] K` on `HeightOneSpectrum (𝓞 K)` via pointwise action. -/
@[expose] def quarticSmulSpec {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := σ • w.asIdeal
  isPrime := inferInstance
  ne_bot := fun h ↦ w.ne_bot (by
    have h1 := congrArg (σ⁻¹ • ·) h
    simpa [inv_smul_smul] using h1)

@[simp]
lemma quarticSmulSpec_asIdeal {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) :
    (quarticSmulSpec σ w).asIdeal = σ • w.asIdeal := rfl

@[simp]
lemma quarticSmulSpec_one {K : Type*} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) : quarticSmulSpec (1 : K ≃ₐ[ℚ] K) w = w :=
  HeightOneSpectrum.ext (one_smul _ _)

lemma quarticSmulSpec_mul {K : Type*} [Field K] [NumberField K]
    (σ τ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) :
    quarticSmulSpec (σ * τ) w = quarticSmulSpec σ (quarticSmulSpec τ w) :=
  HeightOneSpectrum.ext (mul_smul σ τ w.asIdeal)

/-- `quarticSmulSpec` preserves lying over a rational prime place. -/
lemma quarticSmulSpec_liesOver {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hw : w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal) :
    (quarticSmulSpec σ w).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := by
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp w.asIdeal).mpr hw
  rw [← liesOver_span_iff_liesOver_ratPrimePlace hp, quarticSmulSpec_asIdeal]
  exact inferInstance

/-- Equivariance of `HeightOneSpectrum.intValuation` under `quarticSmulSpec`. -/
lemma quarticSmulSpec_intValuation {K : Type*} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    (quarticSmulSpec σ w).intValuation (σ • x) = w.intValuation x := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [smul_zero]
  have hσx : σ • x ≠ 0 := fun h ↦ hx (by
    have h1 := congrArg (σ⁻¹ • ·) h
    simpa [inv_smul_smul, smul_zero] using h1)
  let eσ : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv (K ≃ₐ[ℚ] K) (𝓞 K) σ
  have hsmul_ideal : ∀ I : Ideal (𝓞 K), σ • I = I.map eσ.toRingHom := fun I ↦ by
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_map_iff_of_surjective eσ.toRingHom eσ.surjective]
    refine ⟨fun hy ↦ ⟨σ⁻¹ • y, hy, ?_⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
    · change σ • (σ⁻¹ • y) = y
      simp [smul_inv_smul]
    · rw [← hzy]
      change σ⁻¹ • (σ • z) ∈ I
      simpa [inv_smul_smul] using hz
  have hle_iff : ∀ n : ℕ, (quarticSmulSpec σ w).asIdeal ^ n ∣ Ideal.span {σ • x} ↔
      w.asIdeal ^ n ∣ Ideal.span {x} := fun n ↦ by
    rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, quarticSmulSpec_asIdeal,
      hsmul_ideal w.asIdeal, ← Ideal.map_pow, ← hsmul_ideal (w.asIdeal ^ n)]
    exact Ideal.smul_mem_pointwise_smul_iff
  have hlt_iff : ∀ k : ℤ, (quarticSmulSpec σ w).intValuation (σ • x) ≤ WithZero.exp k ↔
      w.intValuation x ≤ WithZero.exp k := fun k ↦ by
    by_cases hk : k ≤ 0
    · lift (-k) to ℕ using (by omega) with n hn
      have hkeq : k = -(n : ℤ) := by omega
      rw [hkeq, intValuation_le_pow_iff_dvd, intValuation_le_pow_iff_dvd]
      exact hle_iff n
    · have hkpos : (0 : ℤ) ≤ k := by omega
      have h1 : (quarticSmulSpec σ w).intValuation (σ • x) ≤ WithZero.exp k :=
        ((quarticSmulSpec σ w).intValuation_le_one (σ • x)).trans
          (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hkpos)
      have h2 : w.intValuation x ≤ WithZero.exp k :=
        (w.intValuation_le_one x).trans
          (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hkpos)
      exact iff_of_true h1 h2
  let a : ℤ :=
    Multiplicative.toAdd (WithZero.unzero ((quarticSmulSpec σ w).intValuation_ne_zero _ hσx))
  let b : ℤ := Multiplicative.toAdd (WithZero.unzero (w.intValuation_ne_zero x hx))
  have ha : (quarticSmulSpec σ w).intValuation (σ • x) = WithZero.exp a :=
    (WithZero.coe_unzero _).symm
  have hb : w.intValuation x = WithZero.exp b := (WithZero.coe_unzero _).symm
  have hab : a ≤ b := by
    have h := (hlt_iff b).mpr (hb ▸ le_rfl)
    rw [ha, WithZero.exp_le_exp] at h; exact h
  have hba : b ≤ a := by
    have h := (hlt_iff a).mp (ha ▸ le_rfl)
    rw [hb, WithZero.exp_le_exp] at h; exact h
  rw [ha, hb, le_antisymm hab hba]

/-- Existence of a square root in `SeparableClosure ℚ` for any nonzero element of `K`. -/
lemma quarticExistsSqrtSepClosure
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {a : K} (ha : a ≠ 0) :
    ∃ r : SeparableClosure ℚ, r ^ 2 = (a : SeparableClosure ℚ) := by
  have ha' : (a : SeparableClosure ℚ) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hsep : (X ^ 2 - C (a : SeparableClosure ℚ)).Separable :=
    Polynomial.separable_X_pow_sub_C (a : SeparableClosure ℚ) (by norm_num) ha'
  have hdeg : (X ^ 2 - C (a : SeparableClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; decide
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root (X ^ 2 - C (a : SeparableClosure ℚ)) hdeg hsep
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact hr

/-- Simple radical extension `(IntermediateField.adjoin F {r}).restrictScalars ℚ`. -/
abbrev quarticQuadExt (F : IntermediateField ℚ (SeparableClosure ℚ))
    (r : SeparableClosure ℚ) : IntermediateField ℚ (SeparableClosure ℚ) :=
  (IntermediateField.adjoin F {r}).restrictScalars ℚ

/-- Inclusion `F ≤ quarticQuadExt F r`. -/
lemma le_quarticQuadExt (F : IntermediateField ℚ (SeparableClosure ℚ))
    (r : SeparableClosure ℚ) : F ≤ quarticQuadExt F r := fun x hx ↦
  IntermediateField.algebraMap_mem (IntermediateField.adjoin F {r}) (⟨x, hx⟩ : F)

private def restrictScalarsEquiv
    {F : IntermediateField ℚ (SeparableClosure ℚ)}
    (A : IntermediateField F (SeparableClosure ℚ))
    (B : IntermediateField ℚ (SeparableClosure ℚ)) [_root_.Algebra F B]
    (h_alg : ∀ x : F, (algebraMap F B x : SeparableClosure ℚ) = (x : SeparableClosure ℚ))
    (hAB : ∀ x, x ∈ A ↔ x ∈ B) :
    A ≃ₐ[F] B where
  toFun x := ⟨x.1, (hAB x.1).mp x.2⟩
  invFun x := ⟨x.1, (hAB x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' x := Subtype.ext (h_alg x).symm

private def intermediateFieldAlgEquivOfEq
    {F : IntermediateField ℚ (SeparableClosure ℚ)}
    (A B : IntermediateField ℚ (SeparableClosure ℚ)) [_root_.Algebra F A] [_root_.Algebra F B]
    (h_alg : ∀ x : F,
      (algebraMap F A x : SeparableClosure ℚ) = (algebraMap F B x : SeparableClosure ℚ))
    (hAB : A = B) :
    A ≃ₐ[F] B where
  toFun x := ⟨x.1, hAB ▸ x.2⟩
  invFun x := ⟨x.1, hAB.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' x := Subtype.ext (h_alg x)

/-- Degree and generation properties of `quarticQuadExt F r` when `r ^ 2 = a`. -/
lemma quarticQuadStepProps
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F]
    {a : F} {r : SeparableClosure ℚ} (hr : r ^ 2 = (a : SeparableClosure ℚ)) :
    let _ : _root_.Algebra F (quarticQuadExt F r) :=
      (IntermediateField.inclusion (le_quarticQuadExt F r)).toAlgebra
    let rM : quarticQuadExt F r := ⟨r, IntermediateField.mem_adjoin_simple_self F r⟩
    FiniteDimensional ℚ (quarticQuadExt F r) ∧
      Module.finrank F (quarticQuadExt F r) ≤ 2 ∧
      rM ^ 2 = algebraMap F (quarticQuadExt F r) a ∧
      IntermediateField.adjoin F {rM} = ⊤ := by
  intro _ rM
  let M0 : IntermediateField F (SeparableClosure ℚ) := IntermediateField.adjoin F {r}
  have hr_int : IsIntegral F r :=
    ⟨X ^ 2 - C a, by monicity!, by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr]; exact sub_self _⟩
  have hdeg0 : Module.finrank F M0 ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hr_int]
    have hdvd : minpoly F r ∣ X ^ 2 - C a := minpoly.dvd F r (by
      rw [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr]; exact sub_self _)
    exact (Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.X_pow_sub_C_ne_zero (by decide) a)).trans (by simp)
  have _ : FiniteDimensional F M0 := IntermediateField.adjoin.finiteDimensional hr_int
  have _ : IsScalarTower ℚ F M0 := inferInstance
  have hfinQ : FiniteDimensional ℚ (quarticQuadExt F r) := by
    have h1 : FiniteDimensional ℚ M0 := Module.Finite.trans F M0
    exact h1
  let e : M0 ≃ₐ[F] quarticQuadExt F r :=
    restrictScalarsEquiv M0 (quarticQuadExt F r) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl)
  have hdegM : Module.finrank F (quarticQuadExt F r) ≤ 2 :=
    LinearEquiv.finrank_eq e.toLinearEquiv ▸ hdeg0
  have hrM_sq : rM ^ 2 = algebraMap F (quarticQuadExt F r) a := Subtype.ext hr
  let r0 : M0 := ⟨r, IntermediateField.mem_adjoin_simple_self F r⟩
  have htop0 : IntermediateField.adjoin F {r0} = (⊤ : IntermediateField F M0) := by
    apply IntermediateField.map_injective M0.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have hgenM : IntermediateField.adjoin F {rM} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem0 : (⟨x.1, x.2⟩ : M0) ∈ IntermediateField.adjoin F {r0} := by
      rw [htop0]; trivial
    have hrM_eq : e.toAlgHom r0 = rM := Subtype.ext rfl
    rw [← hrM_eq, ← Set.image_singleton, ← IntermediateField.adjoin_map]
    exact ⟨⟨x.1, x.2⟩, hmem0, rfl⟩
  exact ⟨hfinQ, hdegM, hrM_sq, hgenM⟩

lemma sup_quarticQuadExt_eq_second
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    (r₀ r₁ : SeparableClosure ℚ) :
    (quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁ :
      IntermediateField ℚ (SeparableClosure ℚ)) =
      quarticQuadExt (quarticQuadExt K r₀) r₁ := by
  let M₀ := quarticQuadExt K r₀
  let M₁ := quarticQuadExt K r₁
  let _ : _root_.Algebra K M₀ :=
    (IntermediateField.inclusion (le_quarticQuadExt K r₀)).toAlgebra
  have _ : IsScalarTower K M₀ (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply le_antisymm
  · refine sup_le (le_quarticQuadExt M₀ r₁) ?_
    intro x hx
    have hle_adj : IntermediateField.adjoin K {r₁} ≤
        (IntermediateField.adjoin M₀ {r₁}).restrictScalars K := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.mem_adjoin_simple_self M₀ r₁
    exact hle_adj hx
  · intro x hx
    have hM₀_le : M₀ ≤ (M₀ ⊔ M₁ : IntermediateField ℚ (SeparableClosure ℚ)) :=
      le_sup_left
    have hM₁_le : M₁ ≤ (M₀ ⊔ M₁ : IntermediateField ℚ (SeparableClosure ℚ)) :=
      le_sup_right
    have hle_adj :
        IntermediateField.adjoin M₀ {r₁} ≤ IntermediateField.extendScalars hM₀_le := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact hM₁_le (IntermediateField.mem_adjoin_simple_self K r₁)
    exact hle_adj hx

/-- Normality over `ℚ` of `K(√α₀, √α₁)` when `α₀ * α₁ * α₂ = s^2` and `{α₀, α₁, α₂}` is
stable under `Gal(K/ℚ)`. -/
theorem quarticBiquadraticIsGalois
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ K]
    (α₀ α₁ α₂ s : K) (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0)
    (hprod : α₀ * α₁ * α₂ = s ^ 2)
    (horb : ∀ (g : K ≃ₐ[ℚ] K) (a : K),
      (a = α₀ ∨ a = α₁ ∨ a = α₂) → (g a = α₀ ∨ g a = α₁ ∨ g a = α₂))
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (α₀ : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = (α₁ : SeparableClosure ℚ)) :
    IsGalois ℚ
      (quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁ :
        IntermediateField ℚ (SeparableClosure ℚ)) := by
  let M₀ := quarticQuadExt K r₀
  let M₁ := quarticQuadExt K r₁
  set L : IntermediateField ℚ (SeparableClosure ℚ) := M₀ ⊔ M₁
  have hM₀L : M₀ ≤ L := le_sup_left
  have hM₁L : M₁ ≤ L := le_sup_right
  have hKL : K ≤ L := (le_quarticQuadExt K r₀).trans hM₀L
  let r₂ : SeparableClosure ℚ := (s : SeparableClosure ℚ) / (r₀ * r₁)
  have hr₂_sq : r₂ ^ 2 = (α₂ : SeparableClosure ℚ) := by
    have h1 : (α₀ : SeparableClosure ℚ) * (α₁ : SeparableClosure ℚ) *
        (α₂ : SeparableClosure ℚ) = (s : SeparableClosure ℚ) ^ 2 := by
      exact_mod_cast congrArg (fun x : K ↦ (x : SeparableClosure ℚ)) hprod
    dsimp only [r₂]
    rw [div_pow, mul_pow, hr₀, hr₁, ← h1]
    have hmul_ne : (α₀ : SeparableClosure ℚ) * (α₁ : SeparableClosure ℚ) ≠ 0 :=
      mul_ne_zero (fun h ↦ hα₀ (Subtype.ext h)) (fun h ↦ hα₁ (Subtype.ext h))
    exact mul_div_cancel_left₀ (α₂ : SeparableClosure ℚ) hmul_ne
  have hr₂_mem : r₂ ∈ L :=
    L.div_mem (hKL s.2)
      (L.mul_mem (hM₀L (IntermediateField.mem_adjoin_simple_self K r₀))
        (hM₁L (IntermediateField.mem_adjoin_simple_self K r₁)))
  have hmap_le : ∀ τ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
      L.map τ.toAlgHom ≤ L := by
    intro τ
    let τK : K ≃ₐ[ℚ] K := τ.restrictNormal K
    have hτK_val : ∀ x : K, (τK x : SeparableClosure ℚ) = τ (x : SeparableClosure ℚ) :=
      fun x ↦ AlgEquiv.restrictNormal_commutes τ K x
    have hτ_K : ∀ x : K, τ (x : SeparableClosure ℚ) ∈ K := fun x ↦ by
      rw [← hτK_val x]; exact (τK x).2
    have hmem_of_sq : ∀ {y : SeparableClosure ℚ} {a : K}, y ^ 2 = (a : SeparableClosure ℚ) →
        (a = α₀ ∨ a = α₁ ∨ a = α₂) → y ∈ L := by
      intro y a hy ha
      have hmem₀ : r₀ ∈ L := hM₀L (IntermediateField.mem_adjoin_simple_self K r₀)
      have hmem₁ : r₁ ∈ L := hM₁L (IntermediateField.mem_adjoin_simple_self K r₁)
      rcases ha with h0 | h1 | h2
      · have hy0 : y ^ 2 = r₀ ^ 2 := by rw [hy, h0, hr₀]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy0 with heq | hneg
        · exact heq ▸ hmem₀
        · exact hneg ▸ L.neg_mem hmem₀
      · have hy1 : y ^ 2 = r₁ ^ 2 := by rw [hy, h1, hr₁]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1 with heq | hneg
        · exact heq ▸ hmem₁
        · exact hneg ▸ L.neg_mem hmem₁
      · have hy2 : y ^ 2 = r₂ ^ 2 := by rw [hy, h2, hr₂_sq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with heq | hneg
        · exact heq ▸ hr₂_mem
        · exact hneg ▸ L.neg_mem hr₂_mem
    have hτr₀ : τ r₀ ∈ L := hmem_of_sq (a := τK α₀)
      (by rw [← map_pow, hr₀, hτK_val]) (horb τK α₀ (Or.inl rfl))
    have hτr₁ : τ r₁ ∈ L := hmem_of_sq (a := τK α₁)
      (by rw [← map_pow, hr₁, hτK_val]) (horb τK α₁ (Or.inr (Or.inl rfl)))
    have hK_comap : K ≤ L.comap τ.toAlgHom := fun y hy ↦ hKL (hτ_K ⟨y, hy⟩)
    have hM₀_map : M₀.map τ.toAlgHom ≤ L := by
      rintro _ ⟨x, hx, rfl⟩
      have hle_L : IntermediateField.adjoin K {r₀} ≤
          IntermediateField.extendScalars hK_comap := by
        rw [IntermediateField.adjoin_simple_le_iff]; exact hτr₀
      exact hle_L hx
    have hM₁_map : M₁.map τ.toAlgHom ≤ L := by
      rintro _ ⟨x, hx, rfl⟩
      have hle_L : IntermediateField.adjoin K {r₁} ≤
          IntermediateField.extendScalars hK_comap := by
        rw [IntermediateField.adjoin_simple_le_iff]; exact hτr₁
      exact hle_L hx
    rw [show L = M₀ ⊔ M₁ from rfl, IntermediateField.map_sup]
    exact sup_le hM₀_map hM₁_map
  have _ : IsGalois ℚ (SeparableClosure ℚ) := inferInstance
  have hfix : L.fixingSubgroup.Normal := by
    refine ⟨fun g hg h ↦ ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro x hx
    have h1 : h⁻¹ x ∈ L := hmap_le h⁻¹ ⟨x, hx, rfl⟩
    change h (g (h⁻¹ x)) = x
    rw [hg (h⁻¹ x) h1]
    exact h.apply_symm_apply x
  have hnorm : Normal ℚ L := by
    have hgal_L : IsGalois ℚ L := (InfiniteGalois.normal_iff_isGalois L).mp hfix
    exact hgal_L.to_normal
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

private lemma biquadratic_splits_at_odd_prime
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (α₀ α₁ : 𝓞 K) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L]
    [_root_.Algebra K L]
    (hKL_alg : ∀ x : K, (algebraMap K L x : SeparableClosure ℚ) = (x : SeparableClosure ℚ))
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    ∀ (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime],
      (2 : 𝓞 K) ∉ 𝔭 → α₀ - 1 ∈ 𝔭 → α₁ - 1 ∈ 𝔭 →
      ∀ (W : Ideal (𝓞 L)) [W.IsPrime] [W.LiesOver 𝔭],
        W.ramificationIdx (𝓞 K) = 1 ∧ W.inertiaDeg (𝓞 K) = 1 := by
  intro _ _ 𝔭 _ h2 hα₀ hα₁ W _ hW_over
  let M₀ := quarticQuadExt K r₀
  let M₁ := quarticQuadExt K r₁
  let _ : FiniteDimensional ℚ M₀ := (quarticQuadStepProps K hr₀).1
  let _ : NumberField M₀ := NumberField.of_module_finite ℚ M₀
  let _ : _root_.Algebra K M₀ :=
    (IntermediateField.inclusion (le_quarticQuadExt K r₀)).toAlgebra
  have hM₀L : M₀ ≤ L := hL_eq_sup ▸ le_sup_left
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  have _ : IsScalarTower K M₀ L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (hKL_alg x)
  have _ : IsScalarTower (𝓞 K) (𝓞 M₀) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ NumberField.RingOfIntegers.ext (Subtype.ext (by
      change (algebraMap K L (x : K) : SeparableClosure ℚ) = (x : SeparableClosure ℚ)
      exact hKL_alg (x : K)))
  obtain ⟨_, hdeg₀, hr₀M₀, hgen₀⟩ := quarticQuadStepProps K hr₀
  have hL_eq : L = quarticQuadExt M₀ r₁ :=
    hL_eq_sup.trans (sup_quarticQuadExt_eq_second K r₀ r₁)
  let α₁_M₀ : 𝓞 M₀ := algebraMap (𝓞 K) (𝓞 M₀) α₁
  have hr₁_M₀ : r₁ ^ 2 = ((α₁_M₀ : M₀) : SeparableClosure ℚ) := by rw [hr₁]; rfl
  let Q₀ : Ideal (𝓞 M₀) := W.under (𝓞 M₀)
  have _ : Q₀.IsPrime := Ideal.IsPrime.under (𝓞 M₀) W
  have _ : W.LiesOver Q₀ := ⟨rfl⟩
  have _ : Q₀.LiesOver 𝔭 := ⟨by
    change 𝔭 = (W.under (𝓞 M₀)).under (𝓞 K)
    rw [Ideal.under_under]; exact hW_over.over⟩
  obtain ⟨he₀, hf₀⟩ :=
    splitsCompletely_of_sqrt_congr_one hdeg₀ hr₀M₀ hgen₀ h2 hα₀ Q₀
  have h2_Q₀ : (2 : 𝓞 M₀) ∉ Q₀ := fun hmem ↦ by
    have hmem' : algebraMap (𝓞 K) (𝓞 M₀) 2 ∈ Q₀ := by rw [map_ofNat]; exact hmem
    exact h2 ((Ideal.mem_of_liesOver Q₀ 𝔭 2).mpr hmem')
  have hα₁_Q₀ : α₁_M₀ - 1 ∈ Q₀ := by
    have hmap : algebraMap (𝓞 K) (𝓞 M₀) (α₁ - 1) ∈ Q₀ :=
      (Ideal.mem_of_liesOver Q₀ 𝔭 (α₁ - 1)).mp hα₁
    simpa [α₁_M₀, map_sub, map_one] using hmap
  have hM₁L : M₁ ≤ L := hL_eq_sup ▸ le_sup_right
  let r₁L : L := ⟨r₁, hM₁L (IntermediateField.mem_adjoin_simple_self K r₁)⟩
  have hr₁L_sq : r₁L ^ 2 = algebraMap M₀ L (α₁_M₀ : M₀) := Subtype.ext hr₁_M₀
  obtain ⟨_, hdeg₁, _, hgen₁'⟩ := quarticQuadStepProps M₀ hr₁_M₀
  let L' := quarticQuadExt M₀ r₁
  let _ : _root_.Algebra M₀ L' :=
    (IntermediateField.inclusion (le_quarticQuadExt M₀ r₁)).toAlgebra
  let eLL' : L' ≃ₐ[M₀] L :=
    intermediateFieldAlgEquivOfEq L' L (fun _ ↦ rfl) hL_eq.symm
  have hdeg₁L : Module.finrank M₀ L ≤ 2 :=
    LinearEquiv.finrank_eq eLL'.toLinearEquiv ▸ hdeg₁
  let r1_L' : L' := ⟨r₁, IntermediateField.mem_adjoin_simple_self M₀ r₁⟩
  have hgen₁L : IntermediateField.adjoin M₀ {r₁L} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem0 : (⟨x.1, hL_eq.le x.2⟩ : L') ∈ IntermediateField.adjoin M₀ {r1_L'} := by
      rw [hgen₁']; trivial
    have hr1_eq : eLL'.toAlgHom r1_L' = r₁L := Subtype.ext rfl
    rw [← hr1_eq, ← Set.image_singleton, ← IntermediateField.adjoin_map]
    exact ⟨⟨x.1, hL_eq.le x.2⟩, hmem0, rfl⟩
  obtain ⟨he₁, hf₁⟩ :=
    splitsCompletely_of_sqrt_congr_one hdeg₁L hr₁L_sq hgen₁L h2_Q₀ hα₁_Q₀ W
  exact ⟨by rw [Ideal.ramificationIdx_tower (R := 𝓞 K) Q₀ W, he₀, he₁, mul_one],
    by rw [Ideal.inertiaDeg_tower (R := 𝓞 K) Q₀ W, hf₀, hf₁, mul_one]⟩

/-- Unramifiedness at `2` of `K(√α₀, √α₁)` when `K` is unramified at `2` and `αᵢ ≡ 1 (mod 8)`.
-/
theorem quarticBiquadraticUnramifiedAtTwo
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (hK2 : IsUnramifiedAtPrime K 2)
    (α₀ α₁ : 𝓞 K) (h8₀ : α₀ - 1 ∈ Ideal.span {(8 : 𝓞 K)})
    (h8₁ : α₁ - 1 ∈ Ideal.span {(8 : 𝓞 K)})
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ)) :
    let _ : FiniteDimensional ℚ (quarticQuadExt K r₀) := (quarticQuadStepProps K hr₀).1
    let _ : FiniteDimensional ℚ (quarticQuadExt K r₁) := (quarticQuadStepProps K hr₁).1
    let L : IntermediateField ℚ (SeparableClosure ℚ) :=
      quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁
    let _ : FiniteDimensional ℚ L :=
      finiteDimensional_sup (quarticQuadExt K r₀) (quarticQuadExt K r₁)
    IsUnramifiedAtPrime L 2 := by
  intro _ _ L _
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hUnr_single : ∀ (a : 𝓞 K) {r : SeparableClosure ℚ}
      (hr : r ^ 2 = ((a : K) : SeparableClosure ℚ)),
      a - 1 ∈ Ideal.span {(8 : 𝓞 K)} →
      let _ : FiniteDimensional ℚ (quarticQuadExt K r) := (quarticQuadStepProps K hr).1
      IsUnramifiedAtPrime (quarticQuadExt K r) 2 := by
    intro a r hr ha8 _
    let M := quarticQuadExt K r
    let _ : NumberField M := NumberField.of_module_finite ℚ M
    let _ : _root_.Algebra K M :=
      (IntermediateField.inclusion (le_quarticQuadExt K r)).toAlgebra
    obtain ⟨_, hdeg, hrM, hgen⟩ := quarticQuadStepProps K hr
    refine quarticIsUnramifiedAtPrimeTower (le_quarticQuadExt K r) hK2
      fun 𝔭 h𝔭 h𝔭_over ↦ ?_
    have _ : 𝔭.IsPrime := h𝔭
    have _ : 𝔭.LiesOver (Ideal.span {(2 : ℤ)}) := h𝔭_over
    have h2_mem : (2 : 𝓞 K) ∈ 𝔭 := by
      simpa using (Ideal.mem_of_liesOver 𝔭 (Ideal.span {(2 : ℤ)}) (2 : ℤ)).mp
        (Ideal.subset_span (Set.mem_singleton _))
    intro Q hQp hQ_over
    have _ : Q.IsPrime := hQp
    have _ : Q.LiesOver 𝔭 := hQ_over
    have he1 := (quarticSplitsCompletelySqrtModEight hdeg ha8 hrM hgen h2_mem Q).1
    exact Ideal.ramificationIdx_eq_one_iff.mp he1
  exact isUnramifiedAtPrime_sup (hUnr_single α₀ hr₀ h8₀) (hUnr_single α₁ hr₁ h8₁)

/-- Unramifiedness at an odd prime `p` of `K(√α₀, √α₁)` when `K` is unramified at `p` and
`αᵢ` are units at all primes of `𝓞 K` above `p`. -/
theorem quarticBiquadraticUnramifiedAtOddUnit
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hKp : IsUnramifiedAtPrime K p)
    (α₀ α₁ : 𝓞 K)
    (hunit₀ : ∀ (𝔭 : Ideal (𝓞 K)),
      𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) → α₀ ∉ 𝔭)
    (hunit₁ : ∀ (𝔭 : Ideal (𝓞 K)),
      𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) → α₁ ∉ 𝔭)
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ)) :
    let _ : FiniteDimensional ℚ (quarticQuadExt K r₀) := (quarticQuadStepProps K hr₀).1
    let _ : FiniteDimensional ℚ (quarticQuadExt K r₁) := (quarticQuadStepProps K hr₁).1
    let L : IntermediateField ℚ (SeparableClosure ℚ) :=
      quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁
    let _ : FiniteDimensional ℚ L :=
      finiteDimensional_sup (quarticQuadExt K r₀) (quarticQuadExt K r₁)
    IsUnramifiedAtPrime L p := by
  intro _ _ L _
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hUnr_single : ∀ (a : 𝓞 K) {r : SeparableClosure ℚ}
      (hr : r ^ 2 = ((a : K) : SeparableClosure ℚ)),
      (∀ (𝔭 : Ideal (𝓞 K)),
        𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) → a ∉ 𝔭) →
      let _ : FiniteDimensional ℚ (quarticQuadExt K r) := (quarticQuadStepProps K hr).1
      IsUnramifiedAtPrime (quarticQuadExt K r) p := by
    intro a r hr ha _
    let M := quarticQuadExt K r
    let _ : NumberField M := NumberField.of_module_finite ℚ M
    let _ : _root_.Algebra K M :=
      (IntermediateField.inclusion (le_quarticQuadExt K r)).toAlgebra
    obtain ⟨_, _, hrM, hgen⟩ := quarticQuadStepProps K hr
    refine quarticIsUnramifiedAtPrimeTower (le_quarticQuadExt K r) hKp
      fun 𝔭 h𝔭 h𝔭_over ↦ ?_
    have _ : 𝔭.IsPrime := h𝔭
    have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := h𝔭_over
    have h2_not : (2 : 𝓞 K) ∉ 𝔭 := fun h2mem ↦ by
      have h2z : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} :=
        (Ideal.mem_of_liesOver 𝔭 (Ideal.span {(p : ℤ)}) (2 : ℤ)).mpr (by simpa using h2mem)
      have hdvd : p ∣ 2 := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h2z)
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
    exact isUnramifiedIn_adjoin_sqrt_of_notMem hrM hgen
      (h𝔭.mul_notMem h2_not (ha 𝔭 h𝔭 h𝔭_over))
  exact isUnramifiedAtPrime_sup
    (hUnr_single α₀ hr₀ hunit₀) (hUnr_single α₁ hr₁ hunit₁)

/-- Complete splitting of `L / K` above an odd prime `p` when `α₀ ≡ α₁ ≡ 1` modulo every
prime of `𝓞 K` above `p`. -/
theorem quarticBiquadraticSplitsAbovePrime
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [NumberField K]
    (α₀ α₁ : 𝓞 K) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K) : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [NumberField L] (hKL : K ≤ L)
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : ∀ u : HeightOneSpectrum (𝓞 K),
      u.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal →
        α₀ - 1 ∈ u.asIdeal ∧ α₁ - 1 ∈ u.asIdeal)
    (w : HeightOneSpectrum (𝓞 L)) [hw_over : w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal] :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    (w.under (𝓞 K)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal ∧
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
      Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion L) =
        Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) (w.under (𝓞 K)).asIdeal) := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℤ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  let u := w.under (𝓞 K)
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hu_vp : u.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := ⟨by
    change (ratPrimePlace p hp).asIdeal = (w.asIdeal.under (𝓞 K)).under (𝓞 ℚ)
    rw [Ideal.under_under]; exact hw_over.over⟩
  have _ : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp u.asIdeal).mpr hu_vp
  have h2_not_u : (2 : 𝓞 K) ∉ u.asIdeal := fun h2mem ↦ by
    have h2z : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver u.asIdeal (Ideal.span {(p : ℤ)}) (2 : ℤ)).mpr
        (by simpa using h2mem)
    have hdvd : p ∣ 2 := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h2z)
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
  obtain ⟨h0, h1⟩ := hmod u hu_vp
  obtain ⟨hew, hfw⟩ := biquadratic_splits_at_odd_prime K α₀ α₁ hr₀ hr₁ L
    (fun _ ↦ rfl) hL_eq_sup u.asIdeal h2_not_u h0 h1 w.asIdeal
  refine ⟨hu_vp, hew, hfw, ?_⟩
  rw [← (ratPrimePlace p hp).card_stabilizer_eq_finrank_adicCompletion w,
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal,
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) u.asIdeal,
    Ideal.ramificationIdx_tower (R := 𝓞 ℚ) (S := 𝓞 K) (T := 𝓞 L) u.asIdeal w.asIdeal,
    Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (S := 𝓞 K) (T := 𝓞 L) u.asIdeal w.asIdeal,
    hew, hfw, mul_one, mul_one]

private lemma biquadratic_ker_involution_core
    (K M₀ L : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ L]
    [IsGalois ℚ K] [IsGalois ℚ L]
    (hKL : K ≤ L)
    [_root_.Algebra K M₀] [_root_.Algebra M₀ L]
    [IsScalarTower ℚ M₀ L]
    (hKM₀_alg : ∀ x : K, (algebraMap K M₀ x : SeparableClosure ℚ) = (x : SeparableClosure ℚ))
    (hM₀L_alg : ∀ x : M₀, (algebraMap M₀ L x : SeparableClosure ℚ) = (x : SeparableClosure ℚ))
    (hM₀L_deg : Module.finrank M₀ L = 2)
    {α₁_M₀ : M₀} {r₀_L r₁_L : L}
    (hr₀_M₀ : ∃ r₀_M : M₀, algebraMap M₀ L r₀_M = r₀_L)
    (hr₁_sq : r₁_L ^ 2 = algebraMap M₀ L α₁_M₀)
    (hgen_L : IntermediateField.adjoin M₀ {r₁_L} = ⊤) :
    ∃ n : L ≃ₐ[ℚ] L, (IntermediateField.inclusion hKL).restrictNormalHom n = 1 ∧
      n r₀_L = r₀_L ∧ n r₁_L = -r₁_L := by
  classical
  have _ : FiniteDimensional M₀ L := FiniteDimensional.right ℚ M₀ L
  have _ : IsGalois M₀ L := IsGalois.tower_top_of_isGalois ℚ M₀ L
  have hcard2 : Nat.card (L ≃ₐ[M₀] L) = 2 :=
    (IsGalois.card_aut_eq_finrank M₀ L).trans hM₀L_deg
  have _ : Finite (L ≃ₐ[M₀] L) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (L ≃ₐ[M₀] L) := Fintype.ofFinite _
  obtain ⟨τ₀, hτ₀_ne⟩ : ∃ τ₀ : L ≃ₐ[M₀] L, τ₀ ≠ 1 := by
    have hpos : 0 < (Finset.univ.erase (1 : L ≃ₐ[M₀] L)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard2]; decide
    obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hpos
    exact ⟨τ₀, (Finset.mem_erase.mp hτ₀).1⟩
  let n₀ : L ≃ₐ[ℚ] L := τ₀.restrictScalars ℚ
  have hn₀_res : (IntermediateField.inclusion hKL).restrictNormalHom n₀ = 1 := by
    rw [AlgHom.restrictNormalHom_eq_iff]
    intro x
    have hK_eq : algebraMap M₀ L (algebraMap K M₀ x) = IntermediateField.inclusion hKL x :=
      Subtype.ext (by rw [hM₀L_alg, hKM₀_alg]; rfl)
    have h2 : n₀ (IntermediateField.inclusion hKL x) = IntermediateField.inclusion hKL x := by
      rw [← hK_eq]
      exact τ₀.commutes (algebraMap K M₀ x)
    exact h2.trans rfl
  obtain ⟨r₀_M, hr₀_eq⟩ := hr₀_M₀
  have hn₀_r₀ : n₀ r₀_L = r₀_L := by
    rw [← hr₀_eq]; exact τ₀.commutes r₀_M
  have hn₀_r₁ : n₀ r₁_L = -r₁_L := algEquiv_sqrt_eq_neg hr₁_sq hgen_L hτ₀_ne
  exact ⟨n₀, hn₀_res, hn₀_r₀, hn₀_r₁⟩

/-- Existence of an involution in `Gal(L/ℚ)` fixing `K` and `r₀` while negating `r₁` when
`L = K(r₀, r₁)` has `[L : K] = 4`. -/
theorem quarticBiquadraticKerInvolution
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (α₀ α₁ : K) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (α₀ : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = (α₁ : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hL_eq_sup : L = quarticQuadExt K r₀ ⊔ quarticQuadExt K r₁)
    (hKL : K ≤ L)
    (hKL_deg : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      Module.finrank K L = 4)
    (r₀_L r₁_L : L) (hr₀_val : (r₀_L : SeparableClosure ℚ) = r₀)
    (hr₁_val : (r₁_L : SeparableClosure ℚ) = r₁) :
    ∃ n : L ≃ₐ[ℚ] L, (IntermediateField.inclusion hKL).restrictNormalHom n = 1 ∧
      n r₀_L = r₀_L ∧ n r₁_L = -r₁_L := by
  let M₀ := quarticQuadExt K r₀
  have hM₀L : M₀ ≤ L := hL_eq_sup ▸ le_sup_left
  have _ : FiniteDimensional ℚ M₀ := (quarticQuadStepProps K hr₀).1
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  let _ : _root_.Algebra K M₀ :=
    (IntermediateField.inclusion (le_quarticQuadExt K r₀)).toAlgebra
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free M₀ L := Module.Free.of_divisionRing M₀ L
  have _ : Module.Finite M₀ L := FiniteDimensional.right ℚ M₀ L
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have hL_eq : L = quarticQuadExt M₀ r₁ :=
    hL_eq_sup.trans (sup_quarticQuadExt_eq_second K r₀ r₁)
  let α₁_M₀ : M₀ := algebraMap K M₀ α₁
  have hr₁_M₀ : r₁ ^ 2 = (α₁_M₀ : SeparableClosure ℚ) := hr₁
  obtain ⟨hfinL', hdeg_step, _, hgen_step⟩ := quarticQuadStepProps M₀ hr₁_M₀
  let L' := quarticQuadExt M₀ r₁
  have _ : FiniteDimensional ℚ L' := hfinL'
  let _ : _root_.Algebra M₀ L' :=
    (IntermediateField.inclusion (le_quarticQuadExt M₀ r₁)).toAlgebra
  have _ : IsScalarTower ℚ M₀ L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional M₀ L' := FiniteDimensional.right ℚ M₀ L'
  let eLL' : L' ≃ₐ[M₀] L :=
    intermediateFieldAlgEquivOfEq L' L (fun _ ↦ rfl) hL_eq.symm
  have hM₀L_le : Module.finrank M₀ L ≤ 2 :=
    LinearEquiv.finrank_eq eLL'.toLinearEquiv ▸ hdeg_step
  have hM₀_le : Module.finrank K M₀ ≤ 2 := (quarticQuadStepProps K hr₀).2.1
  have hM₀L_deg : Module.finrank M₀ L = 2 := by
    have hm := @Module.finrank_mul_finrank K M₀ L _ _ _ _ _ _ _ _ _
    rw [hKL_deg] at hm
    rcases Nat.lt_or_eq_of_le hM₀L_le with hlt | heq
    · have hle2 : Module.finrank K M₀ * Module.finrank M₀ L ≤ 2 * 1 :=
        Nat.mul_le_mul hM₀_le (Nat.lt_succ_iff.mp hlt)
      exact absurd (hm.symm.trans_le hle2) (by decide)
    · exact heq
  let r1_L' : L' := ⟨r₁, IntermediateField.mem_adjoin_simple_self M₀ r₁⟩
  have hgen_L : IntermediateField.adjoin M₀ {r₁_L} = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmem0 : (⟨x.1, hL_eq.le x.2⟩ : L') ∈ IntermediateField.adjoin M₀ {r1_L'} := by
      rw [hgen_step]; trivial
    have hr1_eq : eLL'.toAlgHom r1_L' = r₁_L := Subtype.ext hr₁_val.symm
    rw [← hr1_eq, ← Set.image_singleton, ← IntermediateField.adjoin_map]
    exact ⟨⟨x.1, hL_eq.le x.2⟩, hmem0, rfl⟩
  have hr₁_sq_M₀ : r₁_L ^ 2 = algebraMap M₀ L α₁_M₀ := Subtype.ext (by
    change (r₁_L : SeparableClosure ℚ) ^ 2 = (algebraMap M₀ L α₁_M₀ : SeparableClosure ℚ)
    rw [hr₁_val, hr₁_M₀]; rfl)
  exact biquadratic_ker_involution_core K M₀ L hKL
    (fun _ ↦ rfl) (fun _ ↦ rfl) hM₀L_deg
    ⟨⟨r₀, IntermediateField.mem_adjoin_simple_self K r₀⟩, Subtype.ext hr₀_val.symm⟩
    hr₁_sq_M₀ hgen_L

/-- Pairwise coprimality of distinct height-one primes appended with a coprime principal ideal. -/
lemma quarticPairwiseIsCoprimeSnocSpan
    {R : Type*} [CommRing R] [IsDedekindDomain R] {n : ℕ}
    (v : Fin n → HeightOneSpectrum R) (hv : Function.Injective v)
    {m : R} (hm : ∀ i, m ∉ (v i).asIdeal) :
    Pairwise (Function.onFun IsCoprime (Fin.snoc (fun i ↦ (v i).asIdeal) (Ideal.span {m}))) := by
  have hcop_ne : ∀ (u w : HeightOneSpectrum R), u ≠ w → IsCoprime u.asIdeal w.asIdeal :=
    fun u w huv ↦ Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hlt
      have heq := u.isMaximal.eq_of_le hlt le_sup_left
      have hw_le : w.asIdeal ≤ u.asIdeal := heq ▸ le_sup_right
      exact huv (HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top hw_le).symm))
  have hcop_mod : ∀ (u : HeightOneSpectrum R), m ∉ u.asIdeal →
      IsCoprime u.asIdeal (Ideal.span {m}) := fun u hnot ↦
    Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hlt
      have heq := u.isMaximal.eq_of_le hlt le_sup_left
      have hle : Ideal.span {m} ≤ u.asIdeal := heq ▸ le_sup_right
      exact hnot (hle (Ideal.subset_span (Set.mem_singleton _))))
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j' =>
      simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hcop_mod (v j') (hm j')).symm
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
      exact hcop_mod (v i') (hm i')
    | cast j' =>
      simp only [Function.onFun, Fin.snoc_castSucc]
      exact hcop_ne (v i') (v j') (hv.ne fun h ↦ hij (congrArg Fin.castSucc h))

end TauCeti.Algebra.SchacherSonnProof
