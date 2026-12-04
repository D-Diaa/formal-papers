module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicQuarticKummer
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.LocalField.Herbrand.PPrimary
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.Different.Derivative

/-!
# Cubic and Alternating-Quartic Kummer Extensions for Sonn's Theorem

This module builds the shared quadratic Kummer local-behavior helpers, finite-group
identifications for `S₃`, `A₄`, and `S₄`, and Chebotarev/odd-degree base lemmas
over `ℚ` required by J. Sonn's rational admissibility theorem
(*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983), 411–419).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_isTotallyPositive_crt`
- `TauCeti.Algebra.SchacherSonnProof.isTotallyReal_adjoin_sqrt`
- `TauCeti.Algebra.SchacherSonnProof.isUnramifiedIn_adjoin_sqrt_of_notMem`
- `TauCeti.Algebra.SchacherSonnProof.isUnramifiedIn_adjoin_sqrt_of_sub_one_mem_four`
- `TauCeti.Algebra.SchacherSonnProof.ramificationIdx_eq_two_of_sqrt_odd_valuation`
- `TauCeti.Algebra.SchacherSonnProof.inertiaDeg_eq_two_of_sqrt_nonsquare_residue`
- `TauCeti.Algebra.SchacherSonnProof.splitsCompletely_of_sqrt_congr_one`
- `TauCeti.Algebra.SchacherSonnProof.mulEquiv_alternatingGroup_finFour_of_card_twelve`
- `TauCeti.Algebra.SchacherSonnProof.mulEquiv_perm_finThree_of_card_six_nonabelian`
- `TauCeti.Algebra.SchacherSonnProof.mulEquiv_perm_finFour_of_card_twentyFour`
- `TauCeti.Algebra.SchacherSonnProof.isTotallyReal_of_isGalois_of_odd_finrank`
- `TauCeti.Algebra.SchacherSonnProof.hasDoubleSylowPlace_of_factorization_eq_one_of_exists_orderOf`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
  Polynomial
open scoped NumberField AdicCompletionExtension Pointwise nonZeroDivisors

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. CRT + Totally Positive Generator and Quadratic Kummer Helpers -/

/-- **Simultaneous CRT with total positivity**: given finitely many pairwise coprime ideals
`J : Fin k → Ideal (𝓞 E)` (`J i ≠ ⊥`) and target residues `r : Fin k → 𝓞 E`, there exists a
nonzero totally positive `c₀ : 𝓞 E` with `c₀ - r i ∈ J i` for all `i`. -/
theorem exists_isTotallyPositive_crt
    {E : Type*} [Field E] [NumberField E] {k : ℕ}
    (J : Fin k → Ideal (𝓞 E)) (hJ_ne : ∀ i, J i ≠ ⊥)
    (hJ_cop : Pairwise (Function.onFun IsCoprime J)) (r : Fin k → 𝓞 E) :
    ∃ c₀ : 𝓞 E, c₀ ≠ 0 ∧ NumberField.IsTotallyPositive (c₀ : E) ∧
      ∀ i, c₀ - r i ∈ J i := by
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal hJ_cop r
  let H : Ideal (𝓞 E) := ∏ i : Fin k, J i
  have hH_ne : H ≠ ⊥ := by
    change (∏ i : Fin k, J i) ≠ ⊥
    exact Finset.prod_induction J (· ≠ ⊥) (fun a b ha hb ↦ mul_ne_zero ha hb)
      (by simp) (fun i _ ↦ hJ_ne i)
  obtain ⟨c₀, hc₀_ne, hc₀_H, hc₀_pos⟩ :=
    NumberField.exists_isTotallyPositive_sub_mem hH_ne y
  refine ⟨c₀, hc₀_ne, hc₀_pos, fun i ↦ ?_⟩
  have hH_le : H ≤ J i := by
    calc H = (∏ j ∈ Finset.univ.erase i, J j) * J i :=
          (Finset.prod_erase_mul Finset.univ J (Finset.mem_univ i)).symm
      _ ≤ J i := Ideal.mul_le_right
  have hc₀y : c₀ - y ∈ J i := hH_le hc₀_H
  have hsum : c₀ - r i = (c₀ - y) + (y - r i) := by ring
  rw [hsum]
  exact (J i).add_mem hc₀y (hy i)

/-- **Total reality of a quadratic radical extension**: if `F` is totally real, `α ∈ F` is
totally positive, and `M = (adjoin F {r}).restrictScalars ℚ` with
`r ^ 2 = (α : SeparableClosure ℚ)`, then `M` is totally real. -/
theorem isTotallyReal_adjoin_sqrt
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F]
    (hF : IsTotallyReal F) {α : F} (hα : NumberField.IsTotallyPositive (α : F))
    {r : SeparableClosure ℚ} (hr : r ^ 2 = (α : SeparableClosure ℚ)) :
    let M : IntermediateField ℚ (SeparableClosure ℚ) :=
      (IntermediateField.adjoin F {r}).restrictScalars ℚ
    IsTotallyReal M := by
  intro M
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let M0 : IntermediateField F (SeparableClosure ℚ) := IntermediateField.adjoin F {r}
  let rM0 : M0 := ⟨r, IntermediateField.mem_adjoin_simple_self F r⟩
  have hrM0 : rM0 ^ 2 = algebraMap F M0 α := Subtype.ext hr
  have hadjM0 : IntermediateField.adjoin F {rM0} = (⊤ : IntermediateField F M0) := by
    apply IntermediateField.map_injective M0.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  rw [isTotallyReal_iff]
  intro w
  let _ : _root_.Algebra M M0 := (RingEquiv.refl _ : M ≃+* M0).toRingHom.toAlgebra
  let φ : M0 →+* ℂ := w.embedding
  let φF : F →+* ℂ := φ.comp (algebraMap F M0)
  let wF : NumberField.InfinitePlace F := NumberField.InfinitePlace.mk φF
  have hwF : wF.IsReal := (isTotallyReal_iff F).mp hF wF
  have hφF_real : NumberField.ComplexEmbedding.IsReal φF :=
    NumberField.InfinitePlace.isReal_mk_iff.mp hwF
  have hwF_emb : wF.embedding = φF := NumberField.InfinitePlace.embedding_mk_eq_of_isReal hφF_real
  have hpos : 0 < NumberField.InfinitePlace.embedding_of_isReal hwF α :=
    NumberField.isTotallyPositive_iff.mp hα wF hwF
  have hα_real : φ (algebraMap F M0 α) =
      ((NumberField.InfinitePlace.embedding_of_isReal hwF α : ℝ) : ℂ) := by
    change φF α = _
    rw [← hwF_emb, NumberField.InfinitePlace.embedding_of_isReal_apply hwF α]
  have hr_im : (φ rM0).im = 0 := by
    apply Complex.sq_nonneg_iff.mp
    rw [← map_pow, hrM0, hα_real]
    exact Complex.zero_le_real.mpr hpos.le
  have hr_conj : NumberField.ComplexEmbedding.conjugate φ rM0 = φ rM0 :=
    Complex.conj_eq_iff_im.mpr hr_im
  let eqF : IntermediateField F M0 :=
    { carrier := {x : M0 | NumberField.ComplexEmbedding.conjugate φ x = φ x}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha]
      algebraMap_mem' := fun x ↦ by
        change (NumberField.ComplexEmbedding.conjugate φ) (algebraMap F M0 x) =
          φ (algebraMap F M0 x)
        exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hφF_real) x }
  have htop : eqF = ⊤ := by
    rw [eq_top_iff, ← hadjM0, IntermediateField.adjoin_simple_le_iff]
    exact hr_conj
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext z
  have hz : (⟨z.1, z.2⟩ : M0) ∈ eqF := htop ▸ IntermediateField.mem_top
  exact hz

private lemma ringOfIntegers_sqrt_of_sq_eq
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M]
    {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F)) :
    ∃ r_int : 𝓞 M, (r_int : M) = r ∧ r_int ^ 2 = algebraMap (𝓞 F) (𝓞 M) α := by
  have hr_int : IsIntegral ℤ r := IsIntegral.of_pow two_pos (by
    rw [hr]
    exact (NumberField.RingOfIntegers.isIntegral_coe α).map (IsScalarTower.toAlgHom ℤ F M))
  let r_int : 𝓞 M := ⟨r, hr_int⟩
  refine ⟨r_int, rfl, ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 M) M
  rw [map_pow, show algebraMap (𝓞 M) M r_int = r from rfl, hr,
    ← IsScalarTower.algebraMap_apply (𝓞 F) F M,
    IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M]

/-- **Unramifiedness away from `2 * α`** for a quadratic radical extension `F(r)` (`r^2 = α`). -/
theorem isUnramifiedIn_adjoin_sqrt_of_notMem
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤)
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : (2 : 𝓞 F) * α ∉ 𝔭) :
    _root_.Algebra.IsUnramifiedIn (𝓞 M) 𝔭 := by
  obtain ⟨r_int, hr_coe, hr_sq⟩ := ringOfIntegers_sqrt_of_sq_eq hr
  exact TauCeti.NumberField.isUnramifiedIn_of_pow_eq (hr_coe.symm ▸ hgen) hr_sq h𝔭

/-- **Unramifiedness at primes dividing `2` when `α ≡ 1 (mod 4)`** for `M = F(r)` (`r^2 = α`). -/
theorem isUnramifiedIn_adjoin_sqrt_of_sub_one_mem_four
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    {α : 𝓞 F} (h4 : α - 1 ∈ Ideal.span {(4 : 𝓞 F)})
    {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤)
    {𝔭 : Ideal (𝓞 F)} (hα : α ∉ 𝔭) :
    _root_.Algebra.IsUnramifiedIn (𝓞 M) 𝔭 := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h4
  have hα_eq : α = 1 + 4 * k := by linear_combination hk
  let y : M := (1 + r) / 2
  have hy_eq : y ^ 2 - y = algebraMap (𝓞 F) M k := by
    have h4k : algebraMap F M (α : F) = 1 + 4 * algebraMap (𝓞 F) M k := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F M, hα_eq]
      simp [map_add, map_mul, map_ofNat]
    calc y ^ 2 - y = ((1 + r) ^ 2 - 2 * (1 + r)) / 4 := by dsimp [y]; ring
      _ = (r ^ 2 - 1) / 4 := by ring
      _ = ((1 + 4 * algebraMap (𝓞 F) M k) - 1) / 4 := by rw [hr, h4k]
      _ = algebraMap (𝓞 F) M k := by ring
  have hy_int : IsIntegral ℤ y := by
    have hbase : IsIntegral (𝓞 F) y := by
      refine ⟨X ^ 2 - X - C k, by monicity!, ?_⟩
      simpa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 F) M] using hy_eq
    exact isIntegral_trans (R := ℤ) y hbase
  let y_int : 𝓞 M := ⟨y, hy_int⟩
  have hy_poly : aeval y_int (X ^ 2 - X - C k) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_zero]
    simp only [map_sub, map_pow, aeval_X, aeval_C,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M]
    change y ^ 2 - y - algebraMap (𝓞 F) M k = 0
    exact sub_eq_zero.mpr hy_eq
  have hy_gen : _root_.Algebra.adjoin F {algebraMap (𝓞 M) M y_int} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (_root_.Algebra.IsAlgebraic.isAlgebraic _)]
    have hIF : IntermediateField.adjoin F {algebraMap (𝓞 M) M y_int} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
      have hr_expr : r = 2 * algebraMap (𝓞 M) M y_int - 1 := by
        change r = 2 * ((1 + r) / 2) - 1
        ring
      rw [hr_expr]
      exact sub_mem (mul_mem (ofNat_mem _ 2) (IntermediateField.mem_adjoin_simple_self F _))
        (one_mem _)
    rw [hIF]
    rfl
  have hdiff : (2 : 𝓞 M) * y_int - 1 ∈ differentIdeal (𝓞 F) (𝓞 M) := by
    have h := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero
      (A := 𝓞 F) (K := F) (L := M) (B := 𝓞 M) hy_gen hy_poly
    rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero,
      map_sub, map_mul, map_one, aeval_C, aeval_X_pow, pow_one, map_natCast] at h
    simpa using h
  have hsq : ((2 : 𝓞 M) * y_int - 1) ^ 2 = algebraMap (𝓞 F) (𝓞 M) α := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_pow, map_sub, map_mul, map_ofNat, map_one,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M,
      IsScalarTower.algebraMap_apply (𝓞 F) F M, ← hr]
    change (2 * ((1 + r) / 2) - 1) ^ 2 = r ^ 2
    ring
  intro Q _ _
  by_contra hQ
  have hmem := Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ) hdiff
  have hsq_mem : algebraMap (𝓞 F) (𝓞 M) α ∈ Q := by
    rw [← hsq, sq]
    exact Ideal.mul_mem_left Q _ hmem
  exact hα ((Ideal.mem_of_liesOver Q 𝔭 α).mpr hsq_mem)

/-- **Odd valuation gives ramification index `2`**: if `[M : F] ≤ 2`, `r^2 = α`, and `v_𝔭(α)`
is odd (`v.intValuation α = exp (-(2 * k + 1 : ℤ))`), then `[M : F] = 2` and every prime `Q` of
`𝓞 M` above `𝔭` has `Q.ramificationIdx (𝓞 F) = 2` and `Q.inertiaDeg (𝓞 F) = 1`. -/
theorem ramificationIdx_eq_two_of_sqrt_odd_valuation
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg : Module.finrank F M ≤ 2) {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (hv : v.intValuation α = WithZero.exp (-((2 * k + 1 : ℕ) : ℤ)))
    (Q : HeightOneSpectrum (𝓞 M)) [Q.asIdeal.LiesOver v.asIdeal] :
    Module.finrank F M = 2 ∧
      Q.asIdeal.ramificationIdx (𝓞 F) = 2 ∧ Q.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  obtain ⟨r_int, _, hr_sq⟩ := ringOfIntegers_sqrt_of_sq_eq hr
  have hval := intValuation_liesOver v Q α
  rw [hv, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul] at hval
  have hr_ne : r_int ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hr_sq
    have hα0 : α = 0 := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)
      (hr_sq.symm.trans (map_zero _).symm)
    rw [hα0, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  have hval_ne : Q.intValuation r_int ≠ 0 := Q.intValuation_ne_zero r_int hr_ne
  let m : ℤ := Multiplicative.toAdd (WithZero.unzero hval_ne)
  have hm : Q.intValuation r_int = WithZero.exp m := (WithZero.coe_unzero hval_ne).symm
  have hval_r2 : Q.intValuation (r_int ^ 2) = WithZero.exp (2 * m) := by
    rw [map_pow, hm, ← WithZero.exp_nsmul, nsmul_eq_mul]
    rfl
  rw [hr_sq] at hval_r2
  have heq_exp : (2 * m : ℤ) = -(Q.asIdeal.ramificationIdx (𝓞 F) * (2 * k + 1 : ℕ) : ℤ) := by
    have h' : WithZero.exp (2 * m) =
        WithZero.exp (-(Q.asIdeal.ramificationIdx (𝓞 F) * (2 * k + 1 : ℕ) : ℤ)) :=
      hval_r2.symm.trans hval.symm
    exact WithZero.exp_injective h'
  have he_even : 2 ∣ Q.asIdeal.ramificationIdx (𝓞 F) * (2 * k + 1) := by
    refine ⟨(-m).toNat, ?_⟩
    omega
  have he_dvd : 2 ∣ Q.asIdeal.ramificationIdx (𝓞 F) :=
    (Nat.coprime_two_left.mpr ⟨k, rfl⟩).dvd_of_dvd_mul_right he_even
  have he_pos : 0 < Q.asIdeal.ramificationIdx (𝓞 F) := Q.asIdeal.ramificationIdx_pos (𝓞 F)
  have hf_pos : 0 < Q.asIdeal.inertiaDeg (𝓞 F) := Q.asIdeal.inertiaDeg_pos (𝓞 F)
  have hle : Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F) ≤
      Module.finrank F M := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M)]
    exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 F) Q.asIdeal
  have he_ge : 2 ≤ Q.asIdeal.ramificationIdx (𝓞 F) := Nat.le_of_dvd he_pos he_dvd
  have hprod : Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F) = 2 := by nlinarith
  have he2 : Q.asIdeal.ramificationIdx (𝓞 F) = 2 := by nlinarith
  have hf1 : Q.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
  exact ⟨by omega, he2, hf1⟩

/-- **Nonsquare unit residue gives inertia degree `2`**: if `[M : F] ≤ 2`, `y ∈ 𝓞 M` satisfies
`y^2 = u ∈ 𝓞 F` with `u ∉ 𝔭`, and `u mod 𝔭` is not a square in `𝓞 F ⧸ 𝔭`, then `[M : F] = 2`
and every prime `Q` of `𝓞 M` above `𝔭` has `Q.ramificationIdx (𝓞 F) = 1` and
`Q.inertiaDeg (𝓞 F) = 2`. -/
theorem inertiaDeg_eq_two_of_sqrt_nonsquare_residue
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg : Module.finrank F M ≤ 2) {u : 𝓞 F} {y : 𝓞 M}
    (hy : y ^ 2 = algebraMap (𝓞 F) (𝓞 M) u)
    {𝔭 : Ideal (𝓞 F)} [𝔭.IsMaximal]
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk 𝔭 u))
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    Module.finrank F M = 2 ∧ Q.ramificationIdx (𝓞 F) = 1 ∧ Q.inertiaDeg (𝓞 F) = 2 := by
  have _ : (Q.under (𝓞 F)).IsMaximal := (Ideal.over_def Q 𝔭) ▸ ‹𝔭.IsMaximal›
  have _ : Q.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := 𝓞 F) Q inferInstance
  let _ : Field (𝓞 F ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hf_inj : Function.Injective (algebraMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q)) :=
    RingHom.injective _
  have hf_gt : 1 < Q.inertiaDeg (𝓞 F) := by
    by_contra hle
    have hpos : 0 < Q.inertiaDeg (𝓞 F) := Q.inertiaDeg_pos (𝓞 F)
    have hf1 : Q.inertiaDeg (𝓞 F) = 1 := by omega
    have hfin : Module.finrank (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q) = 1 := by
      have h_eq := Ideal.inertiaDeg_eq_of_isMaximal 𝔭 Q
      rw [hf1] at h_eq
      exact h_eq.symm
    have htop : LinearMap.range (_root_.Algebra.linearMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj hf_inj, hfin, Module.finrank_self])
    have hz : Ideal.Quotient.mk Q y ∈
        LinearMap.range (_root_.Algebra.linearMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q)) :=
      htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := hz
    have hy_bar : (Ideal.Quotient.mk Q y) ^ 2 =
        algebraMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q) (Ideal.Quotient.mk 𝔭 u) := by
      rw [← map_pow, hy]
      rfl
    have hfc : algebraMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q) c = Ideal.Quotient.mk Q y := hc
    have hsq : algebraMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q) (c ^ 2) =
        algebraMap (𝓞 F ⧸ 𝔭) (𝓞 M ⧸ Q) (Ideal.Quotient.mk 𝔭 u) := by
      rw [map_pow, hfc, hy_bar]
    have hceq : c ^ 2 = Ideal.Quotient.mk 𝔭 u := hf_inj hsq
    exact hnsq ⟨c, by simpa [sq] using hceq.symm⟩
  have he_pos : 0 < Q.ramificationIdx (𝓞 F) := Q.ramificationIdx_pos (𝓞 F)
  have hle : Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) ≤ Module.finrank F M := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M)]
    exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 F) Q
  have hprod : Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) = 2 := by nlinarith
  exact ⟨by omega, by nlinarith, by nlinarith⟩

/-- **Congruence `α ≡ 1 (mod 𝔭)` gives complete splitting**: if `[M : F] ≤ 2`, `r^2 = α`,
`2 ∉ 𝔭`, and `α - 1 ∈ 𝔭`, then every prime `Q` of `𝓞 M` above `𝔭` has
`Q.ramificationIdx (𝓞 F) = 1` and `Q.inertiaDeg (𝓞 F) = 1`. -/
theorem splitsCompletely_of_sqrt_congr_one
    {F M : Type*} [Field F] [NumberField F] [Field M] [NumberField M] [_root_.Algebra F M]
    (hdeg : Module.finrank F M ≤ 2) {α : 𝓞 F} {r : M} (hr : r ^ 2 = algebraMap F M (α : F))
    (hgen : IntermediateField.adjoin F {r} = ⊤)
    {𝔭 : Ideal (𝓞 F)} [𝔭.IsPrime] (h2 : (2 : 𝓞 F) ∉ 𝔭) (hα : α - 1 ∈ 𝔭)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    Q.ramificationIdx (𝓞 F) = 1 ∧ Q.inertiaDeg (𝓞 F) = 1 := by
  classical
  have hα_not : α ∉ 𝔭 := fun h ↦ by
    have h1 : (1 : 𝓞 F) ∈ 𝔭 := by
      have : (1 : 𝓞 F) = α - (α - 1) := by ring
      rw [this]
      exact 𝔭.sub_mem h hα
    exact ‹𝔭.IsPrime›.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1)
  have hunr : _root_.Algebra.IsUnramifiedIn (𝓞 M) 𝔭 :=
    isUnramifiedIn_adjoin_sqrt_of_notMem hr hgen (‹𝔭.IsPrime›.mul_notMem h2 hα_not)
  have he1 : Q.ramificationIdx (𝓞 F) = 1 :=
    _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := 𝓞 F) hunr ‹_›
  rcases Nat.lt_or_eq_of_le hdeg with hlt | hdeg2
  · have hpos : 0 < Module.finrank F M := Module.finrank_pos
    have h1 : Module.finrank F M = 1 := by omega
    have hle : Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) ≤ Module.finrank F M := by
      rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M)]
      exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 F) Q
    have hf_pos : 0 < Q.inertiaDeg (𝓞 F) := Q.inertiaDeg_pos (𝓞 F)
    exact ⟨he1, by nlinarith⟩
  · have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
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
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ (IntermediateField.adjoin F {r}).toSubalgebra := by
          rw [hgen]
          trivial
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (_root_.Algebra.IsAlgebraic.isAlgebraic _)] at hx
        exact _root_.Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hr_mem) hx
      exact Normal.of_isSplittingField (X ^ 2 - C (α : F))
    have hgal : IsGalois F M := { to_isSeparable := inferInstance, to_normal := hnorm }
    obtain ⟨r_int, hr_coe, hr_sq⟩ := ringOfIntegers_sqrt_of_sq_eq hr
    have hcard : Nat.card (M ≃ₐ[F] M) = 2 := (IsGalois.card_aut_eq_finrank F M).trans hdeg2
    have _ : Finite (M ≃ₐ[F] M) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (M ≃ₐ[F] M) := Fintype.ofFinite _
    have hcard_erase : (Finset.univ.erase (1 : M ≃ₐ[F] M)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard]
    obtain ⟨σ, hσ_eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp (hσ_eq ▸ Finset.mem_singleton_self σ)).1
    have hall : ∀ τ : M ≃ₐ[F] M, τ = 1 ∨ τ = σ := fun τ ↦ by
      by_cases hτ : τ = 1
      · exact Or.inl hτ
      · right
        have hmem : τ ∈ Finset.univ.erase (1 : M ≃ₐ[F] M) :=
          Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩
        rw [hσ_eq, Finset.mem_singleton] at hmem
        exact hmem
    have hσ_r : σ r = -r := by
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
    have hσ_rint : σ • r_int = -r_int := by
      apply FaithfulSMul.algebraMap_injective (𝓞 M) M
      rw [map_neg, NumberField.algebraMap_smul_eq_apply,
        show algebraMap (𝓞 M) M r_int = r from hr_coe, hσ_r]
    have hprod_mem : (r_int - 1) * (r_int + 1) ∈ Q := by
      have heq : (r_int - 1) * (r_int + 1) = algebraMap (𝓞 F) (𝓞 M) (α - 1) := by
        rw [map_sub, map_one, ← hr_sq]
        ring
      rw [heq]
      exact (Ideal.mem_of_liesOver Q 𝔭 (α - 1)).mp hα
    have hnot_both : ¬ (r_int - 1 ∈ Q ∧ r_int + 1 ∈ Q) := by
      rintro ⟨h1, h2'⟩
      have hdiff : (r_int + 1) - (r_int - 1) ∈ Q := Q.sub_mem h2' h1
      have h2Q : algebraMap (𝓞 F) (𝓞 M) 2 ∈ Q := by
        rw [map_ofNat]
        simpa [show (r_int + 1) - (r_int - 1) = (2 : 𝓞 M) by ring] using hdiff
      exact h2 ((Ideal.mem_of_liesOver Q 𝔭 2).mpr h2Q)
    have hstab_ne : σ ∉ MulAction.stabilizer (M ≃ₐ[F] M) Q := by
      intro hmem
      have hQeq : σ • Q = Q := MulAction.mem_stabilizer_iff.mp hmem
      rcases ‹Q.IsPrime›.mul_mem_iff_mem_or_mem.mp hprod_mem with h1 | h2'
      · have hsmul : σ • (r_int - 1) ∈ Q := by
          rw [← hQeq]
          exact Ideal.smul_mem_pointwise_smul_iff.mpr h1
        have hneg : r_int + 1 ∈ Q := by
          have : r_int + 1 = -(σ • (r_int - 1)) := by rw [smul_sub, hσ_rint, smul_one]; ring
          rw [this]
          exact Q.neg_mem hsmul
        exact hnot_both ⟨h1, hneg⟩
      · have hsmul : σ • (r_int + 1) ∈ Q := by
          rw [← hQeq]
          exact Ideal.smul_mem_pointwise_smul_iff.mpr h2'
        have hneg : r_int - 1 ∈ Q := by
          have : r_int - 1 = -(σ • (r_int + 1)) := by rw [smul_add, hσ_rint, smul_one]; ring
          rw [this]
          exact Q.neg_mem hsmul
        exact hnot_both ⟨hneg, h2'⟩
    have hstab_bot : MulAction.stabilizer (M ≃ₐ[F] M) Q = ⊥ := by
      rw [eq_bot_iff]
      intro τ hτ
      rcases hall τ with rfl | rfl
      · exact Subgroup.mem_bot.mpr rfl
      · exact absurd hτ hstab_ne
    have hcard_stab : Nat.card (MulAction.stabilizer (M ≃ₐ[F] M) Q) = 1 := by
      rw [hstab_bot, Subgroup.card_bot]
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 F) Q, he1, one_mul]
      at hcard_stab
    exact ⟨he1, hcard_stab⟩

/-! ### 2. Group-Theoretic Identification Lemmas (`S₃`, `A₄`, `S₄`) -/

private lemma card_sylow_three_eq_four_and_normalizer_faithful
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hN_card : Nat.card N = 4)
    (hcent : Subgroup.centralizer (N : Set G) = N)
    (hG_card : Nat.card G = 12 ∨ Nat.card G = 24) :
    ∃ (P3 : Sylow 3 G) (H : Subgroup G),
      H = Subgroup.normalizer (P3 : Subgroup G) ∧
      Nat.card (P3 : Subgroup G) = 3 ∧
      ¬ (P3 : Subgroup G).Normal ∧
      H.index = 4 ∧
      (MulAction.toPermHom G (G ⧸ H)).ker ≤ H := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
  let H : Subgroup G := Subgroup.normalizer (P3 : Set G)
  have hP3_card : Nat.card (P3 : Subgroup G) = 3 := by
    rw [P3.card_eq_multiplicity]
    rcases hG_card with h12 | h24
    · rw [h12, show (12 : ℕ) = 3 * 4 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4)]
      decide
    · rw [h24, show (24 : ℕ) = 3 * 8 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8)]
      decide
  have hP3_not_norm : ¬ (P3 : Subgroup G).Normal := by
    intro hnorm
    have hdisj : Disjoint (P3 : Subgroup G) N :=
      Subgroup.disjoint_of_coprime_natCard (by rw [hP3_card, hN_card]; decide)
    have hinf : (P3 : Subgroup G) ⊓ N = ⊥ := disjoint_iff.mp hdisj
    have hsub : (P3 : Subgroup G) ≤ Subgroup.centralizer (N : Set G) := by
      intro g hg n hn
      have hcomm : g * n * g⁻¹ * n⁻¹ ∈ (P3 : Subgroup G) ⊓ N := by
        rw [Subgroup.mem_inf]
        refine ⟨?_, ?_⟩
        · have h1 : g * (n * g⁻¹ * n⁻¹) ∈ (P3 : Subgroup G) :=
            P3.mul_mem hg (hnorm.conj_mem _ (P3.inv_mem hg) n)
          simpa [mul_assoc] using h1
        · exact N.mul_mem (‹N.Normal›.conj_mem _ hn g) (N.inv_mem hn)
      rw [hinf, Subgroup.mem_bot] at hcomm
      calc n * g = (g * n * g⁻¹ * n⁻¹)⁻¹ * (g * n) := by group
        _ = g * n := by rw [hcomm, inv_one, one_mul]
    rw [hcent] at hsub
    have hdvd := Subgroup.card_dvd_of_le hsub
    rw [hP3_card, hN_card] at hdvd
    omega
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 8 := by
    have h := P3.card_dvd_index
    have hm := P3.card_mul_index
    rw [hP3_card] at hm
    rcases hG_card with h12 | h24
    · rw [h12] at hm
      exact h.trans ⟨2, by omega⟩
    · rw [h24] at hm
      rwa [show P3.index = 8 by omega] at h
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_ne_one : Nat.card (Sylow 3 G) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hP3_not_norm (Sylow.normal_of_subsingleton P3)
  have hn3_eq4 : Nat.card (Sylow 3 G) = 4 := by
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have hmem : Nat.card (Sylow 3 G) ∈ Nat.divisors 8 := Nat.mem_divisors.mpr ⟨hn3_dvd, by decide⟩
    change Nat.card (Sylow 3 G) % 3 = 1 % 3 at hn3_mod
    have hcases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 2 ∨
        Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 8 := by
      have : Nat.divisors 8 = {1, 2, 4, 8} := by decide
      rw [this] at hmem
      simpa using hmem
    rcases hcases with h | h | h | h <;> omega
  have hH_idx : H.index = 4 := by
    change (Subgroup.normalizer (P3 : Set G)).index = 4
    rw [← Sylow.card_eq_index_normalizer P3, hn3_eq4]
  have hker_le : (MulAction.toPermHom G (G ⧸ H)).ker ≤ H := by
    intro g hg
    have hg' : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) :=
      Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) (QuotientGroup.mk (1 : G))
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
      Subgroup.inv_mem_iff] at hg'
    exact hg'
  exact ⟨P3, H, rfl, hP3_card, hP3_not_norm, hH_idx, hker_le⟩

/-- **Order-`6` non-abelian group is `S₃`**: any non-abelian group `G` of cardinality `6` is
isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem mulEquiv_perm_finThree_of_card_six_nonabelian
    {G : Type*} [Group G] (hcard : Nat.card G = 6)
    (hnonab : ∃ a b : G, a * b ≠ b * a) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hcard]; decide)
  let H : Subgroup G := Subgroup.zpowers x
  have hH_card : Nat.card H = 2 := by rw [Nat.card_zpowers, hx_ord]
  have hH_idx : H.index = 3 := by
    have hm := H.card_mul_index
    rw [hH_card, hcard] at hm
    omega
  have hH_not_norm : ¬ H.Normal := by
    intro hHn
    obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hcard]; decide)
    let N : Subgroup G := Subgroup.zpowers y
    have hN_card : Nat.card N = 3 := by rw [Nat.card_zpowers, hy_ord]
    have hN_idx : N.index = 2 := by
      have hm := N.card_mul_index
      rw [hN_card, hcard] at hm
      omega
    have _ : N.Normal := Subgroup.normal_of_index_eq_two hN_idx
    have hcomm : Commute x y := by
      have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ H ⊓ N := by
        rw [Subgroup.mem_inf]
        refine ⟨?_, ?_⟩
        · have h1 : x * (y * x⁻¹ * y⁻¹) ∈ H :=
            H.mul_mem (Subgroup.mem_zpowers x)
              (hHn.conj_mem _ (H.inv_mem (Subgroup.mem_zpowers x)) y)
          simpa [mul_assoc] using h1
        · exact N.mul_mem (‹N.Normal›.conj_mem _ (Subgroup.mem_zpowers y) x)
            (N.inv_mem (Subgroup.mem_zpowers y))
      have hinf_bot : H ⊓ N = ⊥ :=
        disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by rw [hH_card, hN_card]; decide))
      rw [hinf_bot, Subgroup.mem_bot] at hcomm_mem
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [hcomm_mem, one_mul]
    have hcyc_xy : IsCyclic G := by
      have hord_xy : orderOf (x * y) = 6 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx_ord, hy_ord]; decide),
          hx_ord, hy_ord]
      exact isCyclic_of_orderOf_eq_card (x * y) (hord_xy.trans hcard.symm)
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (IsCyclic.commGroup.mul_comm a b)
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have hg' : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) :=
      Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) (QuotientGroup.mk (1 : G))
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
      Subgroup.inv_mem_iff] at hg'
    exact hg'
  have hker_card_dvd : Nat.card φ.ker ∣ 2 := hH_card ▸ Subgroup.card_dvd_of_le hker_le
  have hker_bot : φ.ker = ⊥ := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hker_card_dvd with h1 | h2
    · exact Subgroup.card_eq_one.mp h1
    · exfalso
      have hker_eq : φ.ker = H := Subgroup.eq_of_le_of_card_ge hker_le (by rw [h2, hH_card])
      exact hH_not_norm (hker_eq ▸ φ.normal_ker)
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e3 : (G ⧸ H) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx])
  let ePerm3 : Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin 3) :=
    MulEquiv.mk (Equiv.permCongr e3) (fun x y ↦ by ext i; simp)
  let ψ : G →* Equiv.Perm (Fin 3) := ePerm3.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := ePerm3.injective.comp hinj
  have hψ_bij : Function.Bijective ψ := by
    let _ := Fintype.ofFinite G
    have hcard_eq : Fintype.card G = Fintype.card (Equiv.Perm (Fin 3)) := by
      rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_perm, Fintype.card_fin]
      decide
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

private lemma card_range_conjNormal_le_two_of_normal_card_two
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hN_card : Nat.card N = 4)
    (K : Subgroup G) [K.Normal] (hK_le : K ≤ N) (hK_card : Nat.card K = 2) :
    Nat.card (MulAut.conjNormal (G := G) (H := N)).range ≤ 2 := by
  classical
  let conjHom : G →* MulAut N := MulAut.conjNormal
  have _ : Finite N := Subtype.finite
  have _ : Finite K := Subtype.finite
  let _ : Fintype K := Fintype.ofFinite _
  have hcard_erase : (Finset.univ.erase (1 : K)).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hK_card]
  obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hcard_erase
  have hk₀_ne : k₀ ≠ 1 := (Finset.mem_erase.mp (hk₀_eq ▸ Finset.mem_singleton_self k₀)).1
  have hk₀_all : ∀ x : K, x = 1 ∨ x = k₀ := fun x ↦ by
    by_cases hx : x = 1
    · exact Or.inl hx
    · right
      have hmem : x ∈ Finset.univ.erase (1 : K) := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
      rw [hk₀_eq, Finset.mem_singleton] at hmem
      exact hmem
  let kN : N := ⟨(k₀ : G), hK_le k₀.2⟩
  have hfix : ∀ g : G, conjHom g kN = kN := by
    intro g
    have hmem : g * (k₀ : G) * g⁻¹ ∈ K := ‹K.Normal›.conj_mem _ k₀.2 g
    rcases hk₀_all ⟨g * (k₀ : G) * g⁻¹, hmem⟩ with h1 | h2
    · exfalso
      have h0 : g * (k₀ : G) * g⁻¹ = 1 := congrArg (fun x : K ↦ (x : G)) h1
      have h0' : (k₀ : G) = 1 := by
        calc (k₀ : G) = g⁻¹ * (g * (k₀ : G) * g⁻¹) * g := by group
          _ = 1 := by rw [h0]; group
      exact hk₀_ne (Subtype.ext h0')
    · exact Subtype.ext (congrArg (fun x : K ↦ (x : G)) h2)
  let toPerm2 : conjHom.range →* Equiv.Perm {n : N // n ≠ 1 ∧ n ≠ kN} :=
    { toFun := fun ψ ↦
        { toFun := fun n ↦ ⟨ψ.1 n.1,
            ⟨fun h ↦ n.2.1 (ψ.1.injective (h.trans (map_one ψ.1).symm)),
             fun h ↦ n.2.2 (ψ.1.injective (h.trans (by
               obtain ⟨g, hg⟩ := ψ.2
               have hfx := hfix g
               rw [hg] at hfx
               exact hfx.symm)))⟩⟩
          invFun := fun n ↦ ⟨ψ.1.symm n.1,
            ⟨fun h ↦ n.2.1 (ψ.1.symm.injective (h.trans (map_one ψ.1.symm).symm)),
             fun h ↦ n.2.2 (ψ.1.symm.injective (h.trans (by
               obtain ⟨g, hg⟩ := ψ.2
               have hfx := hfix g
               rw [hg] at hfx
               exact ((MulEquiv.symm_apply_eq ψ.1).mpr hfx.symm).symm)))⟩⟩
          left_inv := fun n ↦ Subtype.ext (ψ.1.symm_apply_apply n.1)
          right_inv := fun n ↦ Subtype.ext (ψ.1.apply_symm_apply n.1) }
      map_one' := by ext n; rfl
      map_mul' := fun _ _ ↦ by ext n; rfl }
  have hinj2 : Function.Injective toPerm2 := by
    intro ψ₁ ψ₂ h
    ext n
    by_cases hn1 : n = 1
    · subst hn1; rw [map_one, map_one]
    · by_cases hn2 : n = kN
      · subst hn2
        obtain ⟨g₁, hg₁⟩ := ψ₁.2
        obtain ⟨g₂, hg₂⟩ := ψ₂.2
        rw [← hg₁, ← hg₂, hfix g₁, hfix g₂]
      · exact congrArg (fun x : N ↦ (x : G))
          (congrArg Subtype.val (Equiv.Perm.ext_iff.mp h ⟨n, hn1, hn2⟩))
  have hle := Nat.card_le_card_of_injective toPerm2 hinj2
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype {n : N // n ≠ 1 ∧ n ≠ kN} := Fintype.ofFinite _
  have hcard2 : Fintype.card {n : N // n ≠ 1 ∧ n ≠ kN} = 2 := by
    have hne : (1 : N) ≠ kN := fun h ↦
      hk₀_ne (Subtype.ext (congrArg (fun x : N ↦ (x : G)) h.symm))
    have hcompl : Fintype.card {n : N // n = 1 ∨ n = kN} = 2 := by
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter fun n : N ↦ n = 1 ∨ n = kN) = {1, kN} := by
        ext n; simp
      rw [hset, Finset.card_pair hne]
    have htot := Fintype.card_subtype_compl (fun n : N ↦ n = 1 ∨ n = kN)
    have hN4 : Fintype.card N = 4 := by rw [← Nat.card_eq_fintype_card, hN_card]
    have h_eq : {n : N // ¬ (n = 1 ∨ n = kN)} ≃ {n : N // n ≠ 1 ∧ n ≠ kN} :=
      Equiv.subtypeEquivRight fun _ ↦ not_or
    rw [← Fintype.card_congr h_eq]
    omega
  refine hle.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcard2]
  decide

/-- **Order-`24` group with self-centralizing normal `C₂ × C₂` is `S₄`**: if `Nat.card G = 24`,
`N ◸ G` has `Nat.card N = 4`, and `Subgroup.centralizer (N : Set G) = N`, then
`G ≃* Equiv.Perm (Fin 4)`. -/
theorem mulEquiv_perm_finFour_of_card_twentyFour
    {G : Type*} [Group G] (hcard : Nat.card G = 24)
    (N : Subgroup G) [N.Normal] (hN_card : Nat.card N = 4)
    (hcent : Subgroup.centralizer (N : Set G) = N) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  classical
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite N := Subtype.finite
  let conjHom : G →* MulAut N := MulAut.conjNormal
  have hker_conj : conjHom.ker = N := by
    have hker : conjHom.ker = Subgroup.centralizer (N : Set G) := by
      ext g
      rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro hg n hn
        have h2 := congrArg Subtype.val (by rw [hg, MulAut.one_apply] : conjHom g ⟨n, hn⟩ = ⟨n, hn⟩)
        change g * n * g⁻¹ = n at h2
        calc n * g = (g * n * g⁻¹) * g := by rw [h2]
          _ = g * n := by group
      · intro hg
        ext ⟨n, hn⟩
        change g * n * g⁻¹ = n
        calc g * n * g⁻¹ = n * g * g⁻¹ := by rw [hg n hn]
          _ = n := by group
    exact hker.trans hcent
  obtain ⟨P3, H, hH_eq, hP3_card, hP3_not_norm, hH_idx, hker_le_H⟩ :=
    card_sylow_three_eq_four_and_normalizer_faithful N hN_card hcent (Or.inr hcard)
  have hH_card : Nat.card H = 6 := by
    have hm := H.card_mul_index
    rw [hH_idx, hcard] at hm
    omega
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_dvd6 : Nat.card φ.ker ∣ 6 := hH_card ▸ Subgroup.card_dvd_of_le hker_le_H
  have hnot3 : ¬ 3 ∣ Nat.card φ.ker := by
    intro h3
    have _ : Finite φ.ker := Subtype.finite
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hzH : (z : G) ∈ H := hker_le_H z.2
    have hP3_le_H : (P3 : Subgroup G) ≤ H := hH_eq ▸ Subgroup.le_normalizer
    have hP3H_idx : ((P3 : Subgroup G).subgroupOf H).index = 2 := by
      have hm := ((P3 : Subgroup G).subgroupOf H).card_mul_index
      have hcard_sub : Nat.card ((P3 : Subgroup G).subgroupOf H) = 3 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP3_le_H).toEquiv, hP3_card]
      rw [hcard_sub, show Nat.card H = 6 from hH_card] at hm
      omega
    have _ : ((P3 : Subgroup G).subgroupOf H).Normal :=
      Subgroup.normal_of_index_eq_two hP3H_idx
    have hcomm_z : (z : G) ∈ (P3 : Subgroup G) := by
      let zH : H := ⟨(z : G), hzH⟩
      have hz3 : zH ^ 3 = 1 := by
        ext
        have hz_pow : (z : G) ^ 3 = 1 := by
          have := congrArg (Subtype.val : φ.ker → G) (hz_ord ▸ pow_orderOf_eq_one z)
          simpa using this
        simpa [zH] using hz_pow
      let q : H ⧸ (P3 : Subgroup G).subgroupOf H := QuotientGroup.mk zH
      have hq3 : q ^ 3 = 1 := by
        change (QuotientGroup.mk zH : H ⧸ (P3 : Subgroup G).subgroupOf H) ^ 3 = 1
        rw [← QuotientGroup.mk_pow, hz3, QuotientGroup.mk_one]
      have hq2 : q ^ 2 = 1 := by
        rw [← hP3H_idx, Subgroup.index_eq_card]
        exact pow_card_eq_one'
      have hq1 : q = 1 := by
        calc q = q ^ 3 * (q ^ 2)⁻¹ := by group
          _ = 1 := by rw [hq3, hq2, inv_one, mul_one]
      exact (QuotientGroup.eq_one_iff zH).mp hq1
    have hcz : Subgroup.zpowers (z : G) = (P3 : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hcomm_z)
        (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord, hP3_card])
    have hP3_le_ker : (P3 : Subgroup G) ≤ φ.ker := hcz ▸ Subgroup.zpowers_le.mpr z.2
    obtain ⟨k, hk⟩ := hker_dvd6
    obtain ⟨m, hm⟩ := h3
    have h36 : Nat.card φ.ker = 3 ∨ Nat.card φ.ker = 6 := by
      have hkm : 2 = m * k := by
        have hkm' : 3 * 2 = 3 * (m * k) := by
          calc 3 * 2 = 6 := by decide
            _ = Nat.card φ.ker * k := hk
            _ = (3 * m) * k := by rw [hm]
            _ = 3 * (m * k) := by ring
        exact Nat.mul_left_cancel (by decide) hkm'
      have hm_dvd : m ∣ 2 := ⟨k, hkm⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp hm_dvd with h1 | h2
      · left; omega
      · right; omega
    rcases h36 with hker3 | hker6
    · have hP3_eq : (P3 : Subgroup G) = φ.ker :=
        Subgroup.eq_of_le_of_card_ge hP3_le_ker (by rw [hker3, hP3_card])
      exact hP3_not_norm (hP3_eq ▸ φ.normal_ker)
    · have hker_eq_H : φ.ker = H :=
        Subgroup.eq_of_le_of_card_ge hker_le_H (by rw [hker6, hH_card])
      have _ : H.Normal := hker_eq_H ▸ φ.normal_ker
      have hP3_char : ((P3 : Subgroup G).subgroupOf H).Characteristic := by
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hP3_pg : IsPGroup 3 ((P3 : Subgroup G).subgroupOf H) := IsPGroup.of_card (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP3_le_H).toEquiv, hP3_card, pow_one])
        obtain ⟨P3H, hle_P3H⟩ := hP3_pg.exists_le_sylow
        have hP3H_card : Nat.card (P3H : Subgroup H) = 3 := by
          rw [P3H.card_eq_multiplicity, hH_card, show (6 : ℕ) = 3 * 2 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_self (by decide),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
          decide
        have hEq_P3H : (P3 : Subgroup G).subgroupOf H = (P3H : Subgroup H) :=
          Subgroup.eq_of_le_of_card_ge hle_P3H (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP3_le_H).toEquiv,
              hP3_card, hP3H_card])
        rw [hEq_P3H]
        exact Sylow.characteristic_of_normal P3H (hEq_P3H ▸ ‹_›)
      have hP3_norm : (P3 : Subgroup G).Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        let e : H ≃* H :=
          { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, ‹H.Normal›.conj_mem x.1 x.2 g⟩
            invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by simpa using ‹H.Normal›.conj_mem x.1 x.2 g⁻¹⟩
            left_inv := fun x ↦ Subtype.ext (by group)
            right_inv := fun x ↦ Subtype.ext (by group)
            map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
        have hfx : Subgroup.comap e.toMonoidHom ((P3 : Subgroup G).subgroupOf H) =
            (P3 : Subgroup G).subgroupOf H := hP3_char.fixed e
        have hmem : ⟨n, hP3_le_H hn⟩ ∈
            Subgroup.comap e.toMonoidHom ((P3 : Subgroup G).subgroupOf H) := by
          rw [hfx]
          exact hn
        exact hmem
      exact hP3_not_norm hP3_norm
  have hker_dvd2 : Nat.card φ.ker ∣ 2 := by
    have hcop : Nat.Coprime 3 (Nat.card φ.ker) := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3
    have h6' : Nat.card φ.ker ∣ 3 * 2 := hker_dvd6
    exact hcop.symm.dvd_of_dvd_mul_left h6'
  have hker_bot : φ.ker = ⊥ := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hker_dvd2 with h1 | h2
    · exact Subgroup.card_eq_one.mp h1
    · exfalso
      have hker_inf_N : φ.ker ⊓ N = ⊥ ∨ φ.ker ≤ N := by
        have hdvd : Nat.card (φ.ker ⊓ N : Subgroup G) ∣ 2 :=
          h2 ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
        · exact Or.inl (Subgroup.card_eq_one.mp h1)
        · have heq : φ.ker ⊓ N = φ.ker :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h2', h2])
          exact Or.inr (heq ▸ inf_le_right)
      rcases hker_inf_N with hinf | hleN
      · have hsub : φ.ker ≤ Subgroup.centralizer (N : Set G) := by
          intro g hg n hn
          have hcomm : g * n * g⁻¹ * n⁻¹ ∈ φ.ker ⊓ N := by
            rw [Subgroup.mem_inf]
            refine ⟨?_, ?_⟩
            · have h1 : g * (n * g⁻¹ * n⁻¹) ∈ φ.ker :=
                φ.ker.mul_mem hg (φ.normal_ker.conj_mem _ (φ.ker.inv_mem hg) n)
              simpa [mul_assoc] using h1
            · exact N.mul_mem (‹N.Normal›.conj_mem _ hn g) (N.inv_mem hn)
          rw [hinf, Subgroup.mem_bot] at hcomm
          calc n * g = (g * n * g⁻¹ * n⁻¹)⁻¹ * (g * n) := by group
            _ = g * n := by rw [hcomm, inv_one, one_mul]
        rw [hcent] at hsub
        have hker_inf_bot : φ.ker = ⊥ := by rw [← hinf, inf_of_le_left hsub]
        rw [hker_inf_bot, Subgroup.card_bot] at h2
        omega
      · have hle2 : Nat.card conjHom.range ≤ 2 :=
          card_range_conjNormal_le_two_of_normal_card_two N hN_card φ.ker hleN h2
        have hrange6 : Nat.card conjHom.range = 6 := by
          rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange conjHom).toEquiv,
            ← Subgroup.index_eq_card, hker_conj]
          have hm := N.card_mul_index
          rw [hN_card, hcard] at hm
          omega
        omega
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e4 : (G ⧸ H) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx])
  let ePerm4 : Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin 4) :=
    MulEquiv.mk (Equiv.permCongr e4) (fun x y ↦ by ext i; simp)
  let ψ : G →* Equiv.Perm (Fin 4) := ePerm4.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := ePerm4.injective.comp hinj
  have hψ_bij : Function.Bijective ψ := by
    let _ := Fintype.ofFinite G
    have hcard_eq : Fintype.card G = Fintype.card (Equiv.Perm (Fin 4)) := by
      rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_perm, Fintype.card_fin]
      decide
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

/-- **Order-`12` group with normal `C₂ × C₂` and nontrivial conjugation action is `A₄`**: if
`Nat.card G = 12`, `N ◸ G` has `Nat.card N = 4`, and conjugation on `N` is nontrivial, then
`G ≃* alternatingGroup (Fin 4)`. -/
theorem mulEquiv_alternatingGroup_finFour_of_card_twelve
    {G : Type*} [Group G] (hcard : Nat.card G = 12)
    (N : Subgroup G) [N.Normal] (hN_card : Nat.card N = 4)
    (hnoncent : ∃ g : G, ∃ n ∈ N, g * n * g⁻¹ ≠ n) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite N := Subtype.finite
  have hN_ab : IsMulCommutative N :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hN_card]; decide)
  have hcent : Subgroup.centralizer (N : Set G) = N := by
    have hN_le : N ≤ Subgroup.centralizer (N : Set G) := by
      intro a ha b hb
      exact (congrArg Subtype.val (hN_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)).symm
    have hcent_lt : Subgroup.centralizer (N : Set G) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      obtain ⟨g, n, hn, hgn⟩ := hnoncent
      have hg : g ∈ Subgroup.centralizer (N : Set G) := htop ▸ Subgroup.mem_top g
      have hcomm := hg n hn
      exact hgn (by calc g * n * g⁻¹ = n * g * g⁻¹ := by rw [hcomm]
        _ = n := by group)
    have hN_idx : N.index = 3 := by
      have hm := N.card_mul_index
      rw [hN_card, hcard] at hm
      omega
    have hmul := Subgroup.relIndex_mul_index hN_le
    rw [hN_idx] at hmul
    have hidx_ne1 : (Subgroup.centralizer (N : Set G)).index ≠ 1 := fun h1 ↦
      hcent_lt.ne (Subgroup.index_eq_one.mp h1)
    have hrel1 : N.relIndex (Subgroup.centralizer (N : Set G)) = 1 := by
      have hdvd : N.relIndex (Subgroup.centralizer (N : Set G)) ∣ 3 := ⟨_, hmul.symm⟩
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
      · exact h1
      · exfalso
        rw [h3] at hmul
        exact hidx_ne1 (by omega)
    exact ((Subgroup.relIndex_eq_one).mp hrel1).antisymm hN_le
  obtain ⟨P3, H, hH_eq, hP3_card, hP3_not_norm, hH_idx, hker_le_H⟩ :=
    card_sylow_three_eq_four_and_normalizer_faithful N hN_card hcent (Or.inl hcard)
  have hH_card : Nat.card H = 3 := by
    have hm := H.card_mul_index
    rw [hH_idx, hcard] at hm
    omega
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_dvd3 : Nat.card φ.ker ∣ 3 := hH_card ▸ Subgroup.card_dvd_of_le hker_le_H
  have hker_bot : φ.ker = ⊥ := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hker_dvd3 with h1 | h3
    · exact Subgroup.card_eq_one.mp h1
    · exfalso
      have hker_eq_H : φ.ker = H := Subgroup.eq_of_le_of_card_ge hker_le_H (by rw [h3, hH_card])
      have hP3_eq_H : (P3 : Subgroup G) = H :=
        Subgroup.eq_of_le_of_card_ge (hH_eq ▸ Subgroup.le_normalizer) (by rw [hP3_card, hH_card])
      exact hP3_not_norm ((hP3_eq_H.trans hker_eq_H.symm) ▸ φ.normal_ker)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e4 : (G ⧸ H) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx])
  let ePerm4 : Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin 4) :=
    MulEquiv.mk (Equiv.permCongr e4) (fun x y ↦ by ext i; simp)
  let ψ : G →* Equiv.Perm (Fin 4) := ePerm4.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ :=
    ePerm4.injective.comp ((MonoidHom.ker_eq_bot_iff φ).mp hker_bot)
  have hsign : ∀ g : G, Equiv.Perm.sign (ψ g) = 1 := by
    let s : G →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hP3_even : ∀ g ∈ (P3 : Subgroup G), s g = 1 := by
      intro g hg
      have hord : orderOf g ∣ 3 := by
        have h : orderOf (⟨g, hg⟩ : P3) ∣ Nat.card P3 := orderOf_dvd_natCard _
        rwa [Subgroup.orderOf_mk, hP3_card] at h
      have hs3 : (s g) ^ 3 = 1 := by
        rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hord, map_one]
      have hs2 : (s g) ^ 2 = 1 := Int.units_sq (s g)
      calc s g = (s g) ^ 3 * ((s g) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hs3, hs2]; simp
    have hN_even : ∀ n ∈ N, s n = 1 := by
      intro n hn
      by_contra hsn
      have hsn_neg : s n = -1 := (Int.units_eq_one_or (s n)).resolve_left hsn
      let K2 : Subgroup N := (s.comp N.subtype).ker
      have hK2_idx : K2.index = 2 := by
        have hsurj : Function.Surjective (s.comp N.subtype) := by
          intro u
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact ⟨1, map_one _⟩
          · exact ⟨⟨n, hn⟩, hsn_neg⟩
        have hcard_eq : Nat.card (N ⧸ K2) = Nat.card ℤˣ :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
        rw [← Subgroup.index_eq_card] at hcard_eq
        exact hcard_eq.trans (by rw [Nat.card_eq_fintype_card]; decide)
      have hK2_card : Nat.card K2 = 2 := by
        have hm := K2.card_mul_index
        rw [hK2_idx, show Nat.card N = 4 from hN_card] at hm
        omega
      let K : Subgroup G := s.ker ⊓ N
      have _ : K.Normal := Subgroup.normal_inf_normal s.ker N
      have hK_card : Nat.card K = 2 := by
        have hK_eq : K = K2.map N.subtype := by
          ext x
          simp only [K, K2, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_map,
            Subgroup.coe_subtype, MonoidHom.comp_apply]
          exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx2⟩, hx1, rfl⟩,
            fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ hy, hyx ▸ y.2⟩⟩
        rw [hK_eq, Subgroup.card_map_of_injective N.subtype_injective, hK2_card]
      let conjHom : G →* MulAut N := MulAut.conjNormal
      have hle2 : Nat.card conjHom.range ≤ 2 :=
        card_range_conjNormal_le_two_of_normal_card_two N hN_card K inf_le_right hK_card
      have hker_conj : conjHom.ker = N := by
        have hker : conjHom.ker = Subgroup.centralizer (N : Set G) := by
          ext g
          rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
          constructor
          · intro hg m hm
            have h2 := congrArg Subtype.val
              (by rw [hg, MulAut.one_apply] : conjHom g ⟨m, hm⟩ = ⟨m, hm⟩)
            change g * m * g⁻¹ = m at h2
            calc m * g = (g * m * g⁻¹) * g := by rw [h2]
              _ = g * m := by group
          · intro hg
            ext ⟨m, hm⟩
            change g * m * g⁻¹ = m
            calc g * m * g⁻¹ = m * g * g⁻¹ := by rw [hg m hm]
              _ = m := by group
        exact hker.trans hcent
      have hrange3 : Nat.card conjHom.range = 3 := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange conjHom).toEquiv,
          ← Subgroup.index_eq_card, hker_conj]
        have hm := N.card_mul_index
        rw [hN_card, hcard] at hm
        omega
      omega
    have hsup_top : N ⊔ (P3 : Subgroup G) = ⊤ := by
      have hdvd4 : 4 ∣ Nat.card (N ⊔ (P3 : Subgroup G) : Subgroup G) :=
        hN_card ▸ Subgroup.card_dvd_of_le le_sup_left
      have hdvd3 : 3 ∣ Nat.card (N ⊔ (P3 : Subgroup G) : Subgroup G) :=
        calc 3 = Nat.card (P3 : Subgroup G) := hP3_card.symm
          _ ∣ Nat.card (N ⊔ (P3 : Subgroup G) : Subgroup G) :=
            Subgroup.card_dvd_of_le le_sup_right
      have hdvd12 : 12 ∣ Nat.card (N ⊔ (P3 : Subgroup G) : Subgroup G) :=
        (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hdvd4 hdvd3
      have hdvd_top : Nat.card (N ⊔ (P3 : Subgroup G) : Subgroup G) ∣ 12 := by
        rw [← hcard]
        exact Subgroup.card_subgroup_dvd_card _
      exact Subgroup.eq_top_of_card_eq _ ((Nat.dvd_antisymm hdvd_top hdvd12).trans hcard.symm)
    intro g
    have hcls : N ⊔ (P3 : Subgroup G) = Subgroup.closure ((N : Set G) ∪ (P3 : Set G)) :=
      le_antisymm
        (sup_le (fun x hx ↦ Subgroup.subset_closure (Or.inl hx))
          (fun x hx ↦ Subgroup.subset_closure (Or.inr hx)))
        ((Subgroup.closure_le _).2 (Set.union_subset
          (SetLike.coe_subset_coe.mpr (le_sup_left : N ≤ N ⊔ (P3 : Subgroup G)))
          (SetLike.coe_subset_coe.mpr (le_sup_right : (P3 : Subgroup G) ≤ N ⊔ (P3 : Subgroup G)))))
    have hg : g ∈ Subgroup.closure ((N : Set G) ∪ (P3 : Set G)) := by
      rw [← hcls, hsup_top]
      exact Subgroup.mem_top g
    change s g = 1
    refine Subgroup.closure_induction (p := fun x _ ↦ s x = 1)
      (fun x hx ↦ by
        rcases hx with hx | hx
        · exact hN_even x hx
        · exact hP3_even x hx)
      (map_one s)
      (fun x y _ _ hx hy ↦ by rw [map_mul, hx, hy, mul_one])
      (fun x _ hx ↦ by rw [map_inv, hx, inv_one]) hg
  let ψA : G →* alternatingGroup (Fin 4) := ψ.codRestrict (alternatingGroup (Fin 4))
    (fun g ↦ Equiv.Perm.mem_alternatingGroup.mpr (hsign g))
  have hψA_inj : Function.Injective ψA := fun g₁ g₂ h ↦ hψ_inj (congrArg Subtype.val h)
  have hψA_bij : Function.Bijective ψA := by
    let _ := Fintype.ofFinite G
    have hcard_eq : Fintype.card G = Fintype.card (alternatingGroup (Fin 4)) := by
      have h2 :
          2 * Fintype.card (alternatingGroup (Fin 4)) = Fintype.card (Equiv.Perm (Fin 4)) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← alternatingGroup.index_eq_two (α := Fin 4), Subgroup.index_mul_card]
      have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
        rw [Fintype.card_perm, Fintype.card_fin]; decide
      rw [← Nat.card_eq_fintype_card, hcard]
      omega
    exact (Fintype.bijective_iff_injective_and_card ψA).mpr ⟨hψA_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective ψA hψA_bij⟩

/-! ### 3. Total Reality of Odd-Degree Galois Fields and Chebotarev Sylow Places -/

/-- **Odd-degree Galois extensions of `ℚ` are totally real**: if `E / ℚ` is finite Galois of
odd degree, then `IsTotallyReal E`. -/
theorem isTotallyReal_of_isGalois_of_odd_finrank
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (hodd : Odd (Module.finrank ℚ E)) :
    IsTotallyReal E := by
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  have hunr : IsUnramifiedAtInfinitePlaces ℚ E := IsUnramifiedAtInfinitePlaces_of_odd_finrank hodd
  rw [isTotallyReal_iff]
  intro w
  have hw : w.IsUnramified ℚ := hunr.isUnramified w
  have hmult : NumberField.InfinitePlace.mult w = 1 := by
    rw [← hw.eq]
    have hrat : (w.comap (algebraMap ℚ E)).IsReal :=
      (_root_.NumberField.isTotallyReal_iff (K := ℚ)).mp inferInstance
        (w.comap (algebraMap ℚ E))
    simp [NumberField.InfinitePlace.mult, hrat]
  by_contra hnr
  have : NumberField.InfinitePlace.mult w = 2 := by simp [NumberField.InfinitePlace.mult, hnr]
  omega

/-- **Chebotarev double Sylow place criterion when `v_p([L : ℚ]) = 1`**: if `L / ℚ` is finite
Galois, `(Module.finrank ℚ L).factorization p = 1`, and there exists `σ ∈ Gal(L/ℚ)` with
`p ∣ orderOf σ`, then `HasDoubleSylowPlace L p`. -/
theorem hasDoubleSylowPlace_of_factorization_eq_one_of_exists_orderOf
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {p : ℕ} (hfac : (Module.finrank ℚ L).factorization p = 1)
    {σ : L ≃ₐ[ℚ] L} (hord : p ∣ orderOf σ) :
    HasDoubleSylowPlace L p := by
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk σ)
  obtain ⟨v₁, hv₁⟩ := hinf.nonempty
  obtain ⟨v₂, hv₂, hne21⟩ := (hinf.sdiff (Set.finite_singleton v₁)).nonempty
  have hne : v₁ ≠ v₂ := fun h ↦ hne21 (Set.mem_singleton_iff.mpr h.symm)
  have hdvd : ∀ (v : HeightOneSpectrum (𝓞 ℚ)),
      v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk σ) →
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        p ^ (Module.finrank ℚ L).factorization p ∣
          Module.finrank (v.adicCompletion ℚ) (w.adicCompletion L) := by
    intro v hv w _
    rw [hfac, pow_one]
    obtain ⟨hur, hartin⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hv
    obtain ⟨σ_w, hσ_w⟩ := NumberField.exists_isArithFrobAt ℚ w.asIdeal w.ne_bot
    have hmk : ConjClasses.mk σ_w = ConjClasses.mk σ :=
      (NumberField.artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur w.asIdeal
        σ_w hσ_w).symm.trans hartin
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    have hord_eq : orderOf σ_w = orderOf σ := by
      have hc' : MulAut.conj (c : L ≃ₐ[ℚ] L) σ_w = σ := by
        change (c : L ≃ₐ[ℚ] L) * σ_w * (c : L ≃ₐ[ℚ] L)⁻¹ = σ
        calc (c : L ≃ₐ[ℚ] L) * σ_w * (c : L ≃ₐ[ℚ] L)⁻¹
            = σ * (c : L ≃ₐ[ℚ] L) * (c : L ≃ₐ[ℚ] L)⁻¹ := by rw [hc.eq]
          _ = σ := by group
      rw [← hc', MulEquiv.orderOf_eq]
    have hinert : w.asIdeal.inertiaDeg (𝓞 ℚ) = orderOf σ_w :=
      (Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt w.asIdeal hσ_w).symm
    have hstab : Module.finrank (v.adicCompletion ℚ) (w.adicCompletion L) =
        w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← v.card_stabilizer_eq_finrank_adicCompletion w]
      exact Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal
    rw [hstab]
    exact dvd_mul_of_dvd_right (hinert ▸ hord_eq ▸ hord) _
  rw [hasDoubleSylowPlace_iff]
  exact ⟨v₁, v₂, hne, fun w₁ _ ↦ hdvd v₁ hv₁ w₁, fun w₂ _ ↦ hdvd v₂ hv₂ w₂⟩

end TauCeti.Algebra.SchacherSonnProof
