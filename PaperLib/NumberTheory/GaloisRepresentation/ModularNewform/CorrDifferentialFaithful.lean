module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GaussDivisorReduction
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GraphPlaceSpecialization
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDifferentialAction
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.Dimension
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Differential.Pullback
public import TauCeti.FieldTheory.FunctionField.Differential.Regular
public import TauCeti.FieldTheory.FunctionField.Differential.Residue
public import TauCeti.FieldTheory.FunctionField.Differential.TraceResidue
public import TauCeti.FieldTheory.FunctionField.Differential.Weil

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Characteristic-Zero Correspondence Faithfulness on Regular Differentials and DVR Reduction

This module establishes the two foundational bridges relating the Weil–Deuring divisorial
correspondence ring `CorrZero hF hex` to regular differentials in characteristic zero and to
reduction modulo a discrete valuation:

1. **Characteristic-Zero Correspondence Action and Faithfulness (`spanDiffPullback`,
   `corrDiffPullback`, `corrDiffPullback_injective`, `corrDiffPullbackOfIsAlgClosed`,
   `corrDiffPullbackOfIsAlgClosed_injective`)**:
   - Over an algebraically closed field `k` of characteristic zero and an algebraic function field
     `F / k`, formal `ℤ`-polynomial expressions `FreeSpanExpr hF` in finite spans `(E, ι₁, ι₂)`
     act both on `Pic⁰(F / k)` (`evalPicEnd`) and contravariantly on the `g`-dimensional space
     `RegularDiff k F = Ω¹_reg(F / k)` (`evalDiffEnd`).
   - Using horizontal `dlog` residue vanishing (`horizPairing_principal_eq_zero`), adjointness
     (`horizPairing_spanDivEnd`), cofinite specialization (`exists_finset_cofinite_spec_principal`,
     `exists_finset_cofinite_spec_spanDivEnd`), and minimal-degree effective divisors combined with
     Riemann–Roch rank-nullity surjectivity of graph-place evaluation
     (`exists_regularDiff_graphPlaceEval_eq_indicator`), we prove exact equivalence:
     `evalPicEnd e = 0 ↔ evalDiffEnd e = 0`.
   - Lifting via `Subring.closure_induction` produces the canonical injective anti-representation
     `corrDiffPullback : CorrZero hF hex →+* (Module.End k̄ (RegularDiff k̄ F̄))ᵐᵒᵖ` for any
     characteristic-zero field `k`, together with the direct `k`-linear version
     `corrDiffPullbackOfIsAlgClosed` when `k` is algebraically closed.
2. **Gauss-Valuation Reduction of Principal Divisors and Correspondences** (re-exported from
   `GaussDivisorReduction`): `gaussVal`, `gaussValInt`, `gaussRing`, `gaussNormalize`,
   `gaussReduce`, `reduction_principal_of_dvr_principal`, `redPicZero`,
   `redCorr_eq_zero_of_charZero_eq_zero`, `redCorrRingHom`, and
   `ringHom_fullHeckeAlgebraInt_of_dvr_reduction`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I, III, and IV.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
* R. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
-/

public section

universe u v w

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceSpecialization
open PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction
open PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.CorrDifferentialFaithful

export PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction (
  RegularDiff finiteDimensional_regularDiff finrank_regularDiff
  regularDiffTrace regularDiffCotrace spanDiffPullback spanDiffPullback_coord_eq
)

export PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction (
  gaussVal gaussValInt gaussRing gaussNormalize gaussReduce
  reduction_principal_of_dvr_principal redPicZero redPicZero_surjective_of_place_lift
  redCorr_eq_zero_of_charZero_eq_zero compatibleCorrSubring redCorrRingHom
  ringHom_fullHeckeAlgebraInt_of_dvr_reduction
)

/-! ### 1. Characteristic-Zero Derivations and Constant-Extension Domain Helper -/

section DerivationAndDomain

/-- Over an algebraically closed field `k` of characteristic zero, the tensor product `K ⊗[k] E`
of any field extension `K / k` with a function field `E / k` is an integral domain. -/
theorem isDomain_tensorProduct_left {k : Type u} {E : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field E] [Algebra k E] (hE : IsFunctionField k E) (K : Type w) [Field K]
    [Algebra k K] : IsDomain (K ⊗[k] E) := by
  have _ : PerfectField k := PerfectField.ofCharZero
  have _ : Algebra.IsGeometricallyReduced k E := isGeometricallyReduced_of_perfectField hE
  have _ : IsDomain (E ⊗[k] K) :=
    isDomain_tensorProduct_of_isGeometricallyReduced isIntegrallyClosedIn_of_isAlgClosed K
  let e : (K ⊗[k] E) ≃ₐ[k] (E ⊗[k] K) := Algebra.TensorProduct.comm k K E
  exact e.injective.isDomain e.toRingHom

/-- **Characteristic-zero derivation existence**: if `F / k` is an algebraic function field over a
characteristic-zero field `k` and `K / F` is an algebraic field extension (e.g.
`K = AlgebraicClosure F`), then every element `z ∈ K` transcendental over `k` admits a
`k`-derivation `derK : Derivation k K K` satisfying `derK z = 1`. -/
theorem exists_derivation_ne_zero_of_transcendental {k F K : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) [Field K] [Algebra k K] [Algebra F K]
    [IsScalarTower k F K] [Algebra.IsAlgebraic F K] {z : K} (hz : Transcendental k z) :
    ∃ derK : Derivation k K K, derK z = 1 := by
  classical
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : CharZero k⟮z⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  let x : F := hF.exists_transcendental.choose
  have hx : Transcendental k x := hF.exists_transcendental.choose_spec
  let xK : K := algebraMap F K x
  have hxK : Transcendental k xK :=
    transcendental_map_algHom (IsScalarTower.toAlgHom k F K) hx
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have halg_xF : Algebra.IsAlgebraic k⟮x⟯ F := Algebra.IsAlgebraic.of_finite k⟮x⟯ F
  have _ : IsScalarTower k⟮x⟯ F K :=
    { smul_assoc := fun a f w ↦ by
        simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply k⟮x⟯ F K, map_mul, mul_assoc] }
  have halg_xK : Algebra.IsAlgebraic k⟮x⟯ K := Algebra.IsAlgebraic.trans k⟮x⟯ F K
  have halg_z : IsAlgebraic k⟮xK⟯ z := by
    let φ : k⟮x⟯ →ₐ[k] k⟮xK⟯ :=
      { toFun := fun a ↦ ⟨algebraMap F K a.1, by
          let L : IntermediateField k F := (k⟮xK⟯).comap (IsScalarTower.toAlgHom k F K)
          have hle : k⟮x⟯ ≤ L := IntermediateField.adjoin_le_iff.mpr
            (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self k xK))
          exact hle a.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k F K c).symm }
    obtain ⟨p, hp0, hpz⟩ := halg_xK.isAlgebraic z
    refine ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap k⟮xK⟯ K).comp φ.toRingHom = algebraMap k⟮x⟯ K := by
      ext a; exact (IsScalarTower.algebraMap_apply k⟮x⟯ F K a).symm
    rw [hcomp]; exact hpz
  obtain ⟨p, hp0, hpz⟩ := halg_z
  have hsurj_rf : ∀ a : k⟮xK⟯, ∃ u v : Polynomial k, v ≠ 0 ∧
      a.1 * Polynomial.aeval xK v = Polynomial.aeval xK u := fun a ↦ by
    let R : IntermediateField k K :=
      { carrier := {w : K | ∃ u v : Polynomial k, v ≠ 0 ∧
          w * Polynomial.aeval xK v = Polynomial.aeval xK u}
        add_mem' := fun {w₁ w₂} ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩ ↦
          ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
            rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := fun {w₁ w₂} ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩ ↦
          ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
            rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := fun {w} ⟨u, v, hv, h⟩ ↦ by
          by_cases hw : w = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hw]⟩
          · have hu : u ≠ 0 := fun hu0 ↦ by
              rw [hu0, map_zero] at h
              rcases mul_eq_zero.mp h with rfl | hv0
              · exact hw rfl
              · exact hxK ⟨v, hv, hv0⟩
            refine ⟨v, u, hu, ?_⟩
            rw [← h]; field_simp
        algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hle : k⟮xK⟯ ≤ R := IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨Polynomial.X, 1, one_ne_zero, by simp⟩)
    exact hle a.2
  choose u v hv_ne huv using fun i : p.support ↦ hsurj_rf (p.coeff i.1)
  let V : Polynomial k := ∏ i : p.support, v i
  have hV_ne : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv_ne i
  let q : p.support → Polynomial k := fun i ↦ u i * ∏ j ∈ Finset.univ.erase i, v j
  have hq_eval : ∀ i : p.support,
      Polynomial.aeval xK (q i) = (p.coeff i.1 : K) * Polynomial.aeval xK V := fun i ↦ by
    dsimp only [q, V]
    rw [map_mul, ← huv i, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i), map_mul]
    ring
  have hq_sum : ∑ i : p.support, Polynomial.aeval xK (q i) * z ^ i.1 = 0 := by
    simp_rw [hq_eval]
    calc ∑ i : p.support, (p.coeff i.1 : K) * Polynomial.aeval xK V * z ^ i.1
        = Polynomial.aeval xK V * ∑ i ∈ p.support, (p.coeff i : K) * z ^ i := by
          rw [Finset.mul_sum, ← Finset.sum_attach p.support]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Polynomial.aeval xK V * Polynomial.aeval z p := by
          have hsum : ∑ i ∈ p.support, (p.coeff i : K) * z ^ i = Polynomial.aeval z p := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            exact Finset.sum_congr rfl fun i _ ↦ rfl
          rw [hsum]
      _ = 0 := by rw [hpz, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : p.support, q i₀ ≠ 0 := by
    obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hp0
    refine ⟨⟨n₀, hn₀⟩, fun h0 ↦ ?_⟩
    have hval := hq_eval ⟨n₀, hn₀⟩
    rw [h0, map_zero] at hval
    rcases mul_eq_zero.mp hval.symm with hc0 | hV0
    · exact Polynomial.mem_support_iff.mp hn₀ (Subtype.ext hc0)
    · exact hxK ⟨V, hV_ne, hV0⟩
  let M : ℕ := Finset.univ.sup fun i : p.support ↦ (q i).natDegree
  let Q : Polynomial k⟮z⟯ := ∑ j ∈ Finset.range (M + 1), Polynomial.monomial j
    (∑ i : p.support, algebraMap k k⟮z⟯ ((q i).coeff j) *
      (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : k⟮z⟯) ^ i.1)
  have hQ_eval : Polynomial.aeval xK Q = 0 := by
    dsimp only [Q]; rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (M + 1),
        Polynomial.aeval xK (Polynomial.monomial j (∑ i : p.support,
          algebraMap k k⟮z⟯ ((q i).coeff j) *
            (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : k⟮z⟯) ^ i.1)) =
        ∑ i : p.support, algebraMap k K ((q i).coeff j) * z ^ i.1 * xK ^ j := fun j _ ↦ by
      rw [Polynomial.aeval_monomial, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hq_sum
    have hdeg_le : (q i).natDegree ≤ M :=
      Finset.le_sup (f := fun j : p.support ↦ (q j).natDegree) (Finset.mem_univ i)
    calc ∑ j ∈ Finset.range (M + 1), algebraMap k K ((q i).coeff j) * z ^ i.1 * xK ^ j
        = (∑ j ∈ Finset.range (M + 1), algebraMap k K ((q i).coeff j) * xK ^ j) * z ^ i.1 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = Polynomial.aeval xK (q i) * z ^ i.1 := by
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
          simp [Algebra.smul_def]
  have hQ_ne : Q ≠ 0 := by
    set j₀ := (q i₀).natDegree
    have hj₀ : j₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun j : p.support ↦ (q j).natDegree)
        (Finset.mem_univ i₀)))
    intro hQ0
    have hc0 : (Q.coeff j₀ : K) = 0 := by rw [hQ0, Polynomial.coeff_zero]; rfl
    dsimp only [Q] at hc0
    rw [← Polynomial.lcoeff_apply, map_sum] at hc0
    have hcoeff_val : (∑ j ∈ Finset.range (M + 1),
        Polynomial.lcoeff k⟮z⟯ j₀ (Polynomial.monomial j (∑ i : p.support,
          algebraMap k k⟮z⟯ ((q i).coeff j) *
            (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : k⟮z⟯) ^ i.1))) =
        ∑ i : p.support, algebraMap k k⟮z⟯ ((q i).coeff j₀) *
          (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : k⟮z⟯) ^ i.1 := by
      rw [Finset.sum_eq_single j₀
          (fun j _ hj ↦ by
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ (Ne.symm hj)])
          (fun h ↦ absurd hj₀ h),
        Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]
    rw [hcoeff_val] at hc0
    have hc0' : (∑ i : p.support, algebraMap k K ((q i).coeff j₀) * z ^ i.1) = 0 := by
      rw [← hc0]
      change (∑ i : p.support, algebraMap k K ((q i).coeff j₀) * z ^ i.1) =
        k⟮z⟯.val (∑ i : p.support, algebraMap k k⟮z⟯ ((q i).coeff j₀) *
          (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : k⟮z⟯) ^ i.1)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, AlgHom.commutes]; rfl
    let r : Polynomial k := ∑ i : p.support, Polynomial.monomial i.1 ((q i).coeff j₀)
    have hr_eval : Polynomial.aeval z r = 0 := by
      dsimp only [r]; rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc0'
      rw [Polynomial.aeval_monomial]
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      have hrc := congrArg (fun f : Polynomial k ↦ f.coeff i₀.1) hr0
      dsimp only [r] at hrc
      rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero,
        Finset.sum_eq_single i₀
          (fun i _ hi ↦ by
            rw [Polynomial.lcoeff_apply]
            exact Polynomial.coeff_monomial_of_ne _ (fun h ↦ hi (Subtype.ext h.symm)))
          (fun h ↦ absurd (Finset.mem_univ i₀) h),
        Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same] at hrc
      exact Polynomial.leadingCoeff_ne_zero.mpr hi₀ hrc
    exact hz ⟨r, hr_ne, hr_eval⟩
  have hxK_alg_z : IsAlgebraic k⟮z⟯ xK := ⟨Q, hQ_ne, hQ_eval⟩
  let E_zx : IntermediateField k⟮z⟯ K := k⟮z⟯⟮xK⟯
  have _ : Algebra.IsAlgebraic k⟮z⟯ E_zx :=
    IntermediateField.isAlgebraic_adjoin_simple hxK_alg_z.isIntegral
  have _ : Algebra.IsAlgebraic E_zx K := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨f, hf0, hfw⟩ := halg_xK.isAlgebraic w
    let ψ : k⟮x⟯ →ₐ[k] E_zx :=
      { toFun := fun a ↦ ⟨algebraMap F K a.1, by
          let L : IntermediateField k F :=
            (E_zx.restrictScalars k).comap (IsScalarTower.toAlgHom k F K)
          have hle : k⟮x⟯ ≤ L := IntermediateField.adjoin_le_iff.mpr
            (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self k⟮z⟯ xK))
          exact hle a.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k F K c).symm }
    refine ⟨f.map ψ.toRingHom, (Polynomial.map_ne_zero_iff ψ.injective).mpr hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E_zx K).comp ψ.toRingHom = algebraMap k⟮x⟯ K := by
      ext a; exact (IsScalarTower.algebraMap_apply k⟮x⟯ F K a).symm
    rw [hcomp]; exact hfw
  have _ : Algebra.IsAlgebraic k⟮z⟯ K := Algebra.IsAlgebraic.trans k⟮z⟯ E_zx K
  have _ : Algebra.IsSeparable k⟮z⟯ K := inferInstance
  exact ⟨derivativeOfSeparating hz, derivativeOfSeparating_self hz⟩

end DerivationAndDomain

/-! ### 2. Formal Span Expressions, Evaluators, and Cofinite Specialization -/

section FreeSpanExpressions

/-- Formal `ℤ`-ring expressions in finite correspondence spans `(E, ι₁, ι₂)` over `F / k`. -/
inductive FreeSpanExpr {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : Type (max u (v + 1)) where
  | gen (E : Type v) [Field E] [Algebra k E] (hE : IsFunctionField k E)
      (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E]
      [FiniteDimensional ι₂.fieldRange E] : FreeSpanExpr hF
  | zero : FreeSpanExpr hF
  | one : FreeSpanExpr hF
  | add : FreeSpanExpr hF → FreeSpanExpr hF → FreeSpanExpr hF
  | neg : FreeSpanExpr hF → FreeSpanExpr hF
  | mul : FreeSpanExpr hF → FreeSpanExpr hF → FreeSpanExpr hF

/-- Action of a formal span expression on `Pic⁰(F / k)`. -/
noncomputable def evalPicEnd {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} (e : FreeSpanExpr hF) :
    AddMonoid.End ↥(Divisor.degreeClass hF).ker :=
  @FreeSpanExpr.rec k F _ _ _ hF (fun _ ↦ AddMonoid.End ↥(Divisor.degreeClass hF).ker)
    (fun _ iF iA hE ι₁ ι₂ i1 i2 ↦
      let _ := iF; let _ := iA; let _ := i1; let _ := i2
      spanPicZeroEnd hF hE ι₁ ι₂)
    0 1 (fun _ _ r₁ r₂ ↦ r₁ + r₂) (fun _ r ↦ -r) (fun _ _ r₁ r₂ ↦ r₁ * r₂) e

/-- Action of a formal span expression on `Divisor k F`. -/
noncomputable def evalDivF {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} (e : FreeSpanExpr hF) : Divisor k F →+ Divisor k F :=
  @FreeSpanExpr.rec k F _ _ _ hF (fun _ ↦ Divisor k F →+ Divisor k F)
    (fun _ iF iA _ ι₁ ι₂ i1 i2 ↦
      let _ := iF; let _ := iA; let _ := i1; let _ := i2
      spanDivEnd ι₁ ι₂)
    0 (AddMonoidHom.id _) (fun _ _ r₁ r₂ ↦ r₁ + r₂) (fun _ r ↦ -r)
    (fun _ _ r₁ r₂ ↦ r₁.comp r₂) e

/-- Base-changed divisor action of a formal span expression on `Divisor K (FractionRing (K ⊗[k] F))`
for a constant extension `K : Type v` over an algebraically closed characteristic-zero `k`. -/
noncomputable def evalDivK {k : Type u} {F : Type v} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] {hF : IsFunctionField k F} (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (e : FreeSpanExpr hF) :
    Divisor K (FractionRing (K ⊗[k] F)) →+ Divisor K (FractionRing (K ⊗[k] F)) :=
  @FreeSpanExpr.rec k F _ _ _ hF
    (fun _ ↦ Divisor K (FractionRing (K ⊗[k] F)) →+ Divisor K (FractionRing (K ⊗[k] F)))
    (fun E iF iA hE ι₁ ι₂ i1 i2 ↦
      let _ := iF; let _ := iA; let _ := i1; let _ := i2
      let _ : IsDomain (K ⊗[k] E) := isDomain_tensorProduct_left hE K
      let _ : FiniteDimensional (fracBaseChange K ι₁).fieldRange (FractionRing (K ⊗[k] E)) :=
        (finiteDimensional_and_finrank_le_fracBaseChange K ι₁).1
      let _ : FiniteDimensional (fracBaseChange K ι₂).fieldRange (FractionRing (K ⊗[k] E)) :=
        (finiteDimensional_and_finrank_le_fracBaseChange K ι₂).1
      spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂))
    0 (AddMonoidHom.id _) (fun _ _ r₁ r₂ ↦ r₁ + r₂) (fun _ r ↦ -r)
    (fun _ _ r₁ r₂ ↦ r₁.comp r₂) e

/-- Contravariant action of a formal span expression on `RegularDiff k F` in `(End_k Ω¹_reg)ᵐᵒᵖ`. -/
noncomputable def evalDiffEnd {k : Type u} {F : Type v} [Field k] [CharZero k] [Field F]
    [Algebra k F] {hF : IsFunctionField k F} (e : FreeSpanExpr hF) :
    (Module.End k (RegularDiff k F))ᵐᵒᵖ :=
  let _ : AddCommGroup (RegularDiff k F) := Submodule.addCommGroup _
  let _ : AddCommGroup (Module.End k (RegularDiff k F)) := inferInstance
  @FreeSpanExpr.rec k F _ _ _ hF (fun _ ↦ (Module.End k (RegularDiff k F))ᵐᵒᵖ)
    (fun _ iF iA hE ι₁ ι₂ i1 i2 ↦
      let _ := iF; let _ := iA; let _ := i1; let _ := i2
      MulOpposite.op (spanDiffPullback hF hE ι₁ ι₂))
    0 1 (fun _ _ r₁ r₂ ↦ r₁ + r₂) (fun _ r ↦ -r) (fun _ _ r₁ r₂ ↦ r₁ * r₂) e

theorem degree_evalDivF_eq_zero {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} (e : FreeSpanExpr hF) {D : Divisor k F}
    (hD : Divisor.degree D = 0) : Divisor.degree (evalDivF e D) = 0 := by
  induction e generalizing D with
  | gen E hE ι₁ ι₂ => exact degree_spanDivEnd_eq_zero hE ι₁ ι₂ hD
  | zero => simp [evalDivF]
  | one => simpa [evalDivF] using hD
  | add e₁ e₂ ih₁ ih₂ =>
    change Divisor.degree (evalDivF e₁ D + evalDivF e₂ D) = 0
    rw [Divisor.degree_add, ih₁ hD, ih₂ hD, add_zero]
  | neg e ih =>
    change Divisor.degree (-(evalDivF e D)) = 0
    rw [Divisor.degree_neg, ih hD, neg_zero]
  | mul _ _ ih₁ ih₂ => exact ih₁ (ih₂ hD)

private theorem baseChange_span_setup {k : Type u} {F E : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra k E] (hE : IsFunctionField k E)
    (K : Type v) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)] (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    ∃ _ : IsDomain (K ⊗[k] E),
      IsFunctionField K (FractionRing (K ⊗[k] E)) ∧
        FiniteDimensional (fracBaseChange K ι₁).fieldRange (FractionRing (K ⊗[k] E)) ∧
        FiniteDimensional (fracBaseChange K ι₂).fieldRange (FractionRing (K ⊗[k] E)) := by
  have hdom : IsDomain (K ⊗[k] E) := isDomain_tensorProduct_left hE K
  exact ⟨hdom, isFunctionField_fractionRing_tensorProduct hE K,
    (finiteDimensional_and_finrank_le_fracBaseChange K ι₁).1,
    (finiteDimensional_and_finrank_le_fracBaseChange K ι₂).1⟩

theorem degree_evalDivK_eq_zero {k : Type u} {F : Type v} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] {hF : IsFunctionField k F} (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (e : FreeSpanExpr hF) {D : Divisor K (FractionRing (K ⊗[k] F))}
    (hD : Divisor.degree D = 0) : Divisor.degree (evalDivK K e D) = 0 := by
  induction e generalizing D with
  | gen E hE ι₁ ι₂ =>
    obtain ⟨hdom, hEK, hfin1, hfin2⟩ := baseChange_span_setup hE K ι₁ ι₂
    let _ := hdom; let _ := hfin1; let _ := hfin2
    exact degree_spanDivEnd_eq_zero hEK (fracBaseChange K ι₁) (fracBaseChange K ι₂) hD
  | zero => simp [evalDivK]
  | one => simpa [evalDivK] using hD
  | add e₁ e₂ ih₁ ih₂ =>
    change Divisor.degree (evalDivK K e₁ D + evalDivK K e₂ D) = 0
    rw [Divisor.degree_add, ih₁ hD, ih₂ hD, add_zero]
  | neg e ih =>
    change Divisor.degree (-(evalDivK K e D)) = 0
    rw [Divisor.degree_neg, ih hD, neg_zero]
  | mul _ _ ih₁ ih₂ => exact ih₁ (ih₂ hD)

theorem evalPicEnd_divisorClass {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    {hF : IsFunctionField k F} (e : FreeSpanExpr hF) {D : Divisor k F}
    (hD : Divisor.degree D = 0) :
    evalPicEnd e ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ =
      ⟨(Place.orderSystem hF).divisorClass (evalDivF e D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]
        exact degree_evalDivF_eq_zero e hD⟩ := by
  induction e generalizing D with
  | gen E hE ι₁ ι₂ =>
    exact Subtype.ext (spanPicZeroEnd_divisorClass hF hE ι₁ ι₂ D hD)
  | zero => exact Subtype.ext (by simp [evalPicEnd, evalDivF])
  | one => exact Subtype.ext (by simp [evalPicEnd, evalDivF])
  | add e₁ e₂ ih₁ ih₂ =>
    change evalPicEnd e₁ ⟨(Place.orderSystem hF).divisorClass D, _⟩ +
      evalPicEnd e₂ ⟨(Place.orderSystem hF).divisorClass D, _⟩ = _
    rw [ih₁ hD, ih₂ hD]
    apply Subtype.ext
    change (Place.orderSystem hF).divisorClass (evalDivF e₁ D) +
      (Place.orderSystem hF).divisorClass (evalDivF e₂ D) = _
    rw [← map_add]; rfl
  | neg e ih =>
    change -evalPicEnd e ⟨(Place.orderSystem hF).divisorClass D, _⟩ = _
    rw [ih hD]
    apply Subtype.ext
    change -(Place.orderSystem hF).divisorClass (evalDivF e D) = _
    rw [← map_neg]; rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    change evalPicEnd e₁ (evalPicEnd e₂ ⟨(Place.orderSystem hF).divisorClass D, _⟩) = _
    rw [ih₂ hD, ih₁ (degree_evalDivF_eq_zero e₂ hD)]; rfl

theorem horizPairing_evalDivK {k : Type u} {F : Type v} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] {hF : IsFunctionField k F} (K : Type v) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (e : FreeSpanExpr hF) (derK : Derivation k K K) (ω : RegularDiff k F)
    (D : Divisor K (FractionRing (K ⊗[k] F))) :
    horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω) (evalDivK K e D) =
      horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ((evalDiffEnd e).unop ω)) D := by
  induction e generalizing ω D with
  | gen E hE ι₁ ι₂ =>
    obtain ⟨hdom, hEK, hfin1, hfin2⟩ := baseChange_span_setup hE K ι₁ ι₂
    let _ := hdom; let _ := hfin1; let _ := hfin2
    exact horizPairing_spanDivEnd hF hE hFK hEK ι₁ ι₂ derK ω D
  | zero =>
    simp only [evalDivK, AddMonoidHom.zero_apply, map_zero, evalDiffEnd, MulOpposite.unop_zero,
      LinearMap.zero_apply]
    have h0 : horizPairing hF hFK derK (0 : RegularDiff K (FractionRing (K ⊗[k] F))) D = 0 := by
      have h := horizPairing_smul_diff hF hFK derK (0 : K) 0 D
      simpa using h
    exact h0.symm
  | one => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    change horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω)
        (evalDivK K e₁ D + evalDivK K e₂ D) =
      horizPairing hF hFK derK (regularDiffBaseChange hF K hFK
        ((evalDiffEnd e₁).unop ω + (evalDiffEnd e₂).unop ω)) D
    rw [map_add, map_add, horizPairing_add_diff, ih₁, ih₂]
  | neg e ih =>
    let _ : AddCommGroup (RegularDiff k F) := Submodule.addCommGroup _
    let _ : AddCommGroup (RegularDiff K (FractionRing (K ⊗[k] F))) := Submodule.addCommGroup _
    change horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω) (-(evalDivK K e D)) =
      horizPairing hF hFK derK (regularDiffBaseChange hF K hFK (-((evalDiffEnd e).unop ω))) D
    have hneg : ∀ η : RegularDiff K (FractionRing (K ⊗[k] F)),
        horizPairing hF hFK derK (-η) D = -horizPairing hF hFK derK η D := fun η ↦ by
      have h := horizPairing_smul_diff hF hFK derK (-1 : K) η D
      simpa using h
    rw [map_neg, map_neg, hneg, ih]
  | mul e₁ e₂ ih₁ ih₂ =>
    change horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω)
      (evalDivK K e₁ (evalDivK K e₂ D)) = _
    rw [ih₁ ω (evalDivK K e₂ D), ih₂ ((evalDiffEnd e₁).unop ω) D]
    rfl

private theorem exists_finset_cofinite_spec_evalDivK {k : Type u} {F : Type v} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] {hF : IsFunctionField k F}
    (K : Type v) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (e : FreeSpanExpr hF) (D : Divisor K (FractionRing (K ⊗[k] F))) (P_base : Place k F) :
    ∃ S : Finset K,
      (∀ (L : IntermediateField F K), (S : Set K) ⊆ L →
        ∀ τ : F →ₐ[k] K,
          graphPlace hF K hFK τ ∈ (evalDivK K e D).support → ∀ f : F, τ f ∈ L) ∧
      ∀ (L : IntermediateField F K) [FiniteDimensional F L], (S : Set K) ⊆ L →
        ∀ᶠ P_L : Place k L in Filter.cofinite,
          specDiv hF hFK L P_L P_base (evalDivK K e D) =
            evalDivF e (specDiv hF hFK L P_L P_base D) := by
  classical
  induction e generalizing D with
  | zero =>
    refine ⟨∅, fun _ _ τ hτ ↦ by simp [evalDivK] at hτ, fun _ _ _ ↦ Filter.Eventually.of_forall
      fun _ ↦ by simp [evalDivK, evalDivF]⟩
  | one =>
    obtain ⟨x, hx⟩ := hF.exists_transcendental
    have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
    obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮x⟯ F
    let S : Finset K := D.support.biUnion fun Q ↦
      if h : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ then {h.choose x, h.choose y} else ∅
    refine ⟨S, fun L hSL τ hτ ↦ ?_, fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl⟩
    have hxy : τ x ∈ L ∧ τ y ∈ L := by
      have hmemx : τ x ∈ S := Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK τ, hτ, by
        split_ifs with h
        · rw [(graphPlace_injective hF K hFK h.choose_spec).symm]; simp
        · exact absurd ⟨τ, rfl⟩ h⟩
      have hmemy : τ y ∈ S := Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK τ, hτ, by
        split_ifs with h
        · rw [(graphPlace_injective hF K hFK h.choose_spec).symm]; simp
        · exact absurd ⟨τ, rfl⟩ h⟩
      exact ⟨hSL (Finset.mem_coe.mpr hmemx), hSL (Finset.mem_coe.mpr hmemy)⟩
    let Esub : IntermediateField k F :=
      { carrier := {a : F | τ a ∈ L}
        add_mem' := fun {a b} ha hb ↦ by change τ (a + b) ∈ L; rw [map_add]; exact L.add_mem ha hb
        zero_mem' := by change τ 0 ∈ L; rw [map_zero]; exact L.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by change τ (a * b) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
        one_mem' := by change τ 1 ∈ L; rw [map_one]; exact L.one_mem
        inv_mem' := fun {a} ha ↦ by change τ a⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem ha
        algebraMap_mem' := fun c ↦ by
          change τ (algebraMap k F c) ∈ L
          rw [τ.commutes, IsScalarTower.algebraMap_apply k F K]; exact L.algebraMap_mem _ }
    have htop : Esub = ⊤ := eq_top_iff.mpr <|
      (adjoin_pair_eq_top_of_primitive hy).symm ▸ IntermediateField.adjoin_le_iff.mpr (by
        intro z hz; rcases hz with rfl | rfl
        · exact hxy.1
        · exact hxy.2)
    intro f; change f ∈ Esub; rw [htop]; trivial
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨S₁, hsupp₁, hspec₁⟩ := ih₁ D
    obtain ⟨S₂, hsupp₂, hspec₂⟩ := ih₂ D
    refine ⟨S₁ ∪ S₂, fun L hSL τ hτ ↦ ?_, fun L _ hSL ↦ ?_⟩
    · have h1 : (S₁ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_left).trans hSL
      have h2 : (S₂ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_right).trans hSL
      have hmem : graphPlace hF K hFK τ ∈ (evalDivK K e₁ D).support ∪ (evalDivK K e₂ D).support :=
        Finsupp.support_add hτ
      rcases Finset.mem_union.mp hmem with h | h
      · exact hsupp₁ L h1 τ h
      · exact hsupp₂ L h2 τ h
    · have h1 : (S₁ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_left).trans hSL
      have h2 : (S₂ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_right).trans hSL
      filter_upwards [hspec₁ L h1, hspec₂ L h2] with P_L heq₁ heq₂
      change specDiv hF hFK L P_L P_base (evalDivK K e₁ D + evalDivK K e₂ D) =
        evalDivF e₁ (specDiv hF hFK L P_L P_base D) + evalDivF e₂ (specDiv hF hFK L P_L P_base D)
      rw [map_add, heq₁, heq₂]
  | neg e ih =>
    obtain ⟨S, hsupp, hspec⟩ := ih D
    refine ⟨S, fun L hSL τ hτ ↦ hsupp L hSL τ (by simpa [evalDivK] using hτ), fun L _ hSL ↦ ?_⟩
    filter_upwards [hspec L hSL] with P_L heq
    change specDiv hF hFK L P_L P_base (-(evalDivK K e D)) =
      -(evalDivF e (specDiv hF hFK L P_L P_base D))
    rw [map_neg, heq]
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨S₂, _, hspec₂⟩ := ih₂ D
    obtain ⟨S₁, hsupp₁, hspec₁⟩ := ih₁ (evalDivK K e₂ D)
    refine ⟨S₁ ∪ S₂, fun L hSL τ hτ ↦
      hsupp₁ L ((Finset.coe_subset.mpr Finset.subset_union_left).trans hSL) τ hτ,
      fun L _ hSL ↦ ?_⟩
    have h1 : (S₁ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_left).trans hSL
    have h2 : (S₂ : Set K) ⊆ L := (Finset.coe_subset.mpr Finset.subset_union_right).trans hSL
    filter_upwards [hspec₁ L h1, hspec₂ L h2] with P_L heq₁ heq₂
    change specDiv hF hFK L P_L P_base (evalDivK K e₁ (evalDivK K e₂ D)) =
      evalDivF e₁ (evalDivF e₂ (specDiv hF hFK L P_L P_base D))
    rw [heq₁, heq₂]
  | gen E hE ι₁ ι₂ =>
    obtain ⟨hdom, hEK, hfin1, hfin2⟩ := baseChange_span_setup hE K ι₁ ι₂
    let _ := hdom; let _ := hfin1; let _ := hfin2
    have hpt : ∀ Q : Place K (FractionRing (K ⊗[k] F)),
        ∃ SQ : Finset K,
          (∀ (L : IntermediateField F K), (SQ : Set K) ⊆ L →
            ∀ τ : F →ₐ[k] K,
              graphPlace hF K hFK τ ∈ (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
                (WeilDivisor.ofPoint Q)).support → ∀ f : F, τ f ∈ L) ∧
          ∀ (L : IntermediateField F K) [FiniteDimensional F L], (SQ : Set K) ⊆ L →
            ∀ᶠ P_L : Place k L in Filter.cofinite,
              specDiv hF hFK L P_L P_base
                  (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) (WeilDivisor.ofPoint Q)) =
                spanDivEnd ι₁ ι₂ (specDiv hF hFK L P_L P_base (WeilDivisor.ofPoint Q)) := fun Q ↦ by
      rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ₀, rfl⟩
      · refine ⟨∅, fun _ _ τ hτ ↦ False.elim ?_,
            fun L _ _ ↦ Filter.Eventually.of_forall fun P_L ↦ ?_⟩
        · rw [← constDiv_ofPoint, spanDivEnd_baseChange_constDiv hF hE K hFK hEK ι₁ ι₂] at hτ
          have hcoeff := WeilDivisor.mem_support_iff.mp hτ
          rw [coeff_constDiv_of_not_range hF K hFK _ (fun P' h ↦
            constPlace_ne_graphPlace hF K hFK P' τ h.symm)] at hcoeff
          exact hcoeff rfl
        · rw [← constDiv_ofPoint, spanDivEnd_baseChange_constDiv hF hE K hFK hEK ι₁ ι₂,
            specDiv_constDiv, specDiv_constDiv]
      · obtain ⟨Sτ, hSτ_L, hSτ_spec⟩ :=
          exists_finset_cofinite_spec_spanDivEnd hF hE hFK hEK ι₁ ι₂ τ₀ P_base
        refine ⟨Sτ, fun L hSL τ hτ ↦ ?_, hSτ_spec⟩
        have hsp := spanDivEnd_baseChange_graphPlace hF hE K hFK hEK ι₁ ι₂ τ₀
        let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
        let _ : Algebra ι₁.fieldRange K :=
          (τ₀.comp (AlgEquiv.ofInjectiveField ι₁ : F ≃ₐ[k] ι₁.fieldRange).symm.toAlgHom
            ).toRingHom.toAlgebra
        have _ : IsScalarTower k ι₁.fieldRange K := IsScalarTower.of_algebraMap_eq fun c ↦ by
          change algebraMap k K c = τ₀ (e₁.symm (algebraMap k _ c))
          rw [AlgEquiv.commutes, AlgHom.commutes]
        have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
        have _ : CharZero ι₁.fieldRange :=
          charZero_of_injective_algebraMap (algebraMap k _).injective
        have _ : Algebra.IsSeparable ι₁.fieldRange E := inferInstance
        have hsp_eq : spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
            (WeilDivisor.ofPoint (graphPlace hF K hFK τ₀)) =
            ∑ σ : E →ₐ[ι₁.fieldRange] K,
              WeilDivisor.ofPoint (graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂)) := hsp
        rw [hsp_eq] at hτ
        have hne_sum : (∑ σ : E →ₐ[ι₁.fieldRange] K,
            WeilDivisor.ofPoint (graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂)))
            (graphPlace hF K hFK τ) ≠ 0 := Finsupp.mem_support_iff.mp hτ
        rw [Finsupp.finsetSum_apply] at hne_sum
        obtain ⟨σ, -, hσmem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
        have hQeq : graphPlace hF K hFK τ =
            graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂) := by
          by_contra hne
          exact hσmem (WeilDivisor.coeff_ofPoint_of_ne hne)
        have hτeq : τ = (σ.restrictScalars k).comp ι₂ := graphPlace_injective hF K hFK hQeq
        have hcomp : (σ.restrictScalars k).comp ι₁ = τ₀ := by
          ext f; change σ (algebraMap ι₁.fieldRange E (e₁ f)) = τ₀ f
          rw [σ.commutes]; change τ₀ (e₁.symm (e₁ f)) = τ₀ f; rw [e₁.symm_apply_apply]
        intro f; rw [hτeq]; exact (hSτ_L L hSL).2 (σ.restrictScalars k) hcomp (ι₂ f)
    choose SQ hSQ_supp hSQ_spec using hpt
    have hDsum : D = ∑ Q ∈ D.support, D.coeff Q • WeilDivisor.ofPoint Q :=
      WeilDivisor.eq_sum_coeff_smul_ofPoint D
    refine ⟨D.support.biUnion SQ, fun L hSL τ hτ ↦ ?_, fun L _ hSL ↦ ?_⟩
    · change graphPlace hF K hFK τ ∈
        (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) D).support at hτ
      rw [hDsum, map_sum] at hτ
      have hne_sum : (∑ Q ∈ D.support,
          spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
            (D.coeff Q • WeilDivisor.ofPoint Q)) (graphPlace hF K hFK τ) ≠ 0 :=
        Finsupp.mem_support_iff.mp hτ
      rw [Finsupp.finsetSum_apply] at hne_sum
      obtain ⟨Q, hQD, hQne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
      have hQmem : graphPlace hF K hFK τ ∈ (spanDivEnd (fracBaseChange K ι₁)
          (fracBaseChange K ι₂) (D.coeff Q • WeilDivisor.ofPoint Q)).support :=
        Finsupp.mem_support_iff.mpr hQne
      rw [map_zsmul] at hQmem
      have hQmem' : graphPlace hF K hFK τ ∈
          (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
            (WeilDivisor.ofPoint Q)).support :=
        Finsupp.support_smul hQmem
      have hsub : (SQ Q : Set K) ⊆ L :=
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem SQ hQD)).trans hSL
      exact hSQ_supp Q L hsub τ hQmem'
    · have hall : ∀ᶠ P_L : Place k L in Filter.cofinite, ∀ u : D.support,
          specDiv hF hFK L P_L P_base
              (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) (WeilDivisor.ofPoint u.1)) =
            spanDivEnd ι₁ ι₂ (specDiv hF hFK L P_L P_base (WeilDivisor.ofPoint u.1)) :=
        Filter.eventually_all.mpr fun ⟨Q, hQ⟩ ↦ hSQ_spec Q L
          ((Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem SQ hQ)).trans hSL)
      filter_upwards [hall] with P_L hP_L
      change specDiv hF hFK L P_L P_base
          (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) D) =
        spanDivEnd ι₁ ι₂ (specDiv hF hFK L P_L P_base D)
      conv_lhs => rw [hDsum, map_sum, map_sum]
      conv_rhs => rw [hDsum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, hP_L ⟨Q, hQ⟩]

private theorem placePullback_inclusion_eq_restrict {k F K : Type*} [Field k] [Field F]
    [Algebra k F] [Field K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (L : IntermediateField F K) [FiniteDimensional F L]
    (hmem : ∀ f : F, (IsScalarTower.toAlgHom k F K) f ∈ L)
    [FiniteDimensional
      (algHomToIntermediateField L (IsScalarTower.toAlgHom k F K) hmem).fieldRange L]
    (P_L : Place k L) :
    placePullback (algHomToIntermediateField L (IsScalarTower.toAlgHom k F K) hmem) P_L =
      P_L.restrict k F := by
  apply Place.integers_injective
  ext f
  rw [mem_integers_placePullback_iff, Place.mem_integers_restrict_iff]
  rfl

end FreeSpanExpressions

/-! ### 3. Well-Definedness and Faithfulness of `evalDiffEnd` on `FreeSpanExpr` -/

section WellDefinedAndFaithful

private theorem exists_nonspecial_effective_divisor {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) :
    ∃ B₀ : Divisor k F, 0 ≤ B₀ ∧ Divisor.degree B₀ = genus k F ∧ Divisor.dim B₀ = 1 := by
  classical
  have hinf : (Set.univ : Set (Place k F)).Infinite :=
    have _ : Infinite (Place k F) := Place.infinite hF
    Set.infinite_univ
  obtain ⟨T, -, hTcard⟩ := hinf.exists_subset_card_eq (2 * genus k F)
  obtain ⟨S, -, -, hSdeg, hSdim, -⟩ := exists_ofFinset_degree_eq_genus_dim_eq_one hF
    isIntegrallyClosedIn_of_isAlgClosed (T := T)
    (fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (by omega)
  exact ⟨WeilDivisor.ofFinset S, WeilDivisor.ofFinset_nonneg S, hSdeg, hSdim⟩

private theorem eq_of_principal_add_of_dim_eq_one {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {B A : Divisor k F} {u : Fˣ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBdim : Divisor.dim B = 1)
    (heq : A - B = Divisor.principal hF u) : A = B := by
  have _ : FiniteDimensional k (riemannRochSpace B) := finiteDimensional_riemannRochSpace hF B
  have hsub : riemannRochSpace (0 : Divisor k F) ≤ riemannRochSpace B := riemannRochSpace_mono hB
  have hfin0 : Module.finrank k (riemannRochSpace (0 : Divisor k F)) = 1 := by
    rw [← Divisor.dim_def, Divisor.dim_zero_of_isIntegrallyClosedIn hF
      isIntegrallyClosedIn_of_isAlgClosed]
  have hfinB : Module.finrank k (riemannRochSpace B) = 1 := by rw [← Divisor.dim_def]; exact hBdim
  have hL_eq : riemannRochSpace (0 : Divisor k F) = riemannRochSpace B :=
    Submodule.eq_of_le_of_finrank_eq hsub (hfin0.trans hfinB.symm)
  have hu_mem : (u : F) ∈ riemannRochSpace B := by
    rw [mem_riemannRochSpace_units_iff hF]
    have : Divisor.principal hF u + B = A := by rw [← heq]; abel
    rwa [this]
  rw [← hL_eq, riemannRochSpace_zero_of_isIntegrallyClosedIn hF
    isIntegrallyClosedIn_of_isAlgClosed] at hu_mem
  obtain ⟨c, hc⟩ := hu_mem
  have hprin0 : Divisor.principal hF u = 0 := by
    ext P
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, ← hc]
    exact P.ord_algebraMap c
  rw [hprin0] at heq
  exact sub_eq_zero.mp heq

/-- **Well-definedness on `FreeSpanExpr`**: if `evalPicEnd e = 0` on `Pic⁰(F / k)`, then
`evalDiffEnd e = 0` on `RegularDiff k F`. -/
theorem evalDiffEnd_eq_zero_of_evalPicEnd_eq_zero {k : Type u} {F : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (e : FreeSpanExpr hF)
    (he : evalPicEnd e = 0) : evalDiffEnd e = 0 := by
  classical
  let K : Type v := AlgebraicClosure F
  have _ : IsDomain (K ⊗[k] F) := isDomain_tensorProduct_left hF K
  have hFK : IsFunctionField K (FractionRing (K ⊗[k] F)) :=
    isFunctionField_fractionRing_tensorProduct hF K
  let x := hF.exists_transcendental.choose
  have hx : Transcendental k x := hF.exists_transcendental.choose_spec
  obtain ⟨P_base, -⟩ := Place.exists_ord_neg hF hx
  let τ_gen : F →ₐ[k] K := IsScalarTower.toAlgHom k F K
  let Q_gen : Place K (FractionRing (K ⊗[k] F)) := graphPlace hF K hFK τ_gen
  let D_base : Divisor K (FractionRing (K ⊗[k] F)) :=
    WeilDivisor.ofPoint Q_gen - WeilDivisor.ofPoint (constPlace hF K hFK P_base)
  let D_gen : Divisor K (FractionRing (K ⊗[k] F)) := evalDivK K e D_base
  have hD_base_deg : Divisor.degree D_base = 0 := by
    dsimp only [D_base]
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      Q_gen.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK, constPlace_degree, sub_self]
  have hD_gen_deg : Divisor.degree D_gen = 0 := degree_evalDivK_eq_zero K e hD_base_deg
  obtain ⟨B₀, hB₀_nn, hB₀_deg, hB₀_dim⟩ := exists_nonspecial_effective_divisor hF
  have hB₀K_deg : Divisor.degree (constDiv hF K hFK B₀) = genus K (FractionRing (K ⊗[k] F)) := by
    rw [degree_constDiv, hB₀_deg, genus_fractionRing_tensorProduct_eq hF K hFK]
  obtain ⟨A, H, hA_nn, -, hDBA⟩ :=
    exists_effective_divisor_and_principal_of_degree_zero hFK hB₀K_deg hD_gen_deg
  obtain ⟨S_e, hSe_supp, hSe_spec⟩ :=
    exists_finset_cofinite_spec_evalDivK K hFK e D_base P_base
  obtain ⟨S_H, hSH_supp, hSH_spec⟩ := exists_finset_cofinite_spec_principal hF hFK H P_base
  let L : IntermediateField F K := IntermediateField.adjoin F ((S_e ∪ S_H : Finset K) : Set K)
  have _ : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  have hSe_L : (S_e : Set K) ⊆ L := fun c hc ↦ IntermediateField.subset_adjoin F _
    (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hc)))
  have hSH_L : (S_H : Set K) ⊆ L := fun c hc ↦ IntermediateField.subset_adjoin F _
    (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hc)))
  have hL : IsFunctionField k L := hF.finite_extension
  have hτ_gen_L : ∀ f : F, τ_gen f ∈ L := fun f ↦ L.algebraMap_mem f
  have _ : FiniteDimensional (algHomToIntermediateField L τ_gen hτ_gen_L).fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL _ hx
  have hA_spec_eq : ∀ᶠ P_L : Place k L in Filter.cofinite,
      specDiv hF hFK L P_L P_base A = B₀ := by
    filter_upwards [hSe_spec L hSe_L, hSH_spec L hSH_L] with P_L hD_sp ⟨h_P, hH_sp⟩
    have hD_base_sp : specDiv hF hFK L P_L P_base D_base =
        WeilDivisor.ofPoint (P_L.restrict k F) - WeilDivisor.ofPoint P_base := by
      dsimp only [D_base]
      rw [map_sub, specDiv_ofPoint, specDiv_ofPoint,
        specPlace_graphPlace hF hFK L P_L P_base τ_gen hτ_gen_L,
        placePullback_inclusion_eq_restrict L hτ_gen_L P_L, specPlace_constPlace]
    have hD_deg0 : Divisor.degree
        (WeilDivisor.ofPoint (P_L.restrict k F) - WeilDivisor.ofPoint P_base) = 0 := by
      rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        (P_L.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
        P_base.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, sub_self]
    have hD_prin : ∃ h_D : Fˣ, specDiv hF hFK L P_L P_base D_gen = Divisor.principal hF h_D := by
      rw [hD_sp, hD_base_sp]
      have h0 := evalPicEnd_divisorClass e hD_deg0
      rw [he] at h0
      obtain ⟨h_D, hh_D⟩ := (Divisor.mem_principalSubgroup_iff hF).mp
        ((Place.orderSystem hF).divisorClass_eq_zero_iff.mp (congrArg Subtype.val h0.symm))
      exact ⟨h_D, hh_D.symm⟩
    obtain ⟨h_D, hh_D⟩ := hD_prin
    have hrel := congrArg (specDiv hF hFK L P_L P_base) hDBA
    rw [map_sub, map_add, specDiv_constDiv, hh_D, ← hH_sp] at hrel
    have hAB : specDiv hF hFK L P_L P_base A - B₀ = Divisor.principal hF (h_D * h_P⁻¹) := by
      rw [Divisor.principal_mul, Divisor.principal_inv]
      have h1 : Divisor.principal hF h_D + B₀ =
          Divisor.principal hF h_P + specDiv hF hFK L P_L P_base A := sub_eq_iff_eq_add.mp hrel
      have h2 : specDiv hF hFK L P_L P_base A =
          Divisor.principal hF h_D + B₀ - Divisor.principal hF h_P := eq_sub_of_add_eq' h1.symm
      rw [h2]; abel
    exact eq_of_principal_add_of_dim_eq_one hF (specDiv_nonneg hF hFK L P_L P_base hA_nn) hB₀_nn
      hB₀_dim hAB
  have hA_no_graph : ∀ Q ∈ A.support, ∃ P : Place k F, Q = constPlace hF K hFK P := by
    intro Q hQA
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ, rfl⟩
    · exact ⟨P, rfl⟩
    · exfalso
      have hA_eq : A = D_gen + constDiv hF K hFK B₀ - Divisor.principal hFK H := by
        rw [← hDBA]; abel
      have hQ_in : graphPlace hF K hFK τ ∈
          D_gen.support ∪ (Divisor.principal hFK H).support := by
        have hnz := WeilDivisor.mem_support_iff.mp hQA
        rw [hA_eq, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
          coeff_constDiv_of_not_range hF K hFK _
            (fun P h ↦ constPlace_ne_graphPlace hF K hFK P τ h.symm), add_zero] at hnz
        by_contra hnot
        simp only [Finset.mem_union, WeilDivisor.mem_support_iff, not_or, not_not] at hnot
        rw [hnot.1, hnot.2, sub_zero] at hnz; exact hnz rfl
      have hτ_L : ∀ f : F, τ f ∈ L := by
        rcases Finset.mem_union.mp hQ_in with h1 | h2
        · exact hSe_supp L hSe_L τ h1
        · exact hSH_supp L hSH_L τ h2
      let τ_L : F →ₐ[k] L := algHomToIntermediateField L τ hτ_L
      have _ : FiniteDimensional τ_L.fieldRange L :=
        finiteDimensional_fieldRange_of_transcendental hL τ_L hx
      have hA_pos : 0 < A.coeff (graphPlace hF K hFK τ) := by
        have hnn := WeilDivisor.le_iff.mp hA_nn (graphPlace hF K hFK τ)
        have hne := WeilDivisor.mem_support_iff.mp hQA
        rw [WeilDivisor.coeff_zero] at hnn; omega
      have hcof : ∀ᶠ P_L : Place k L in Filter.cofinite, placePullback τ_L P_L ∈ B₀.support := by
        filter_upwards [hA_spec_eq] with P_L hsp
        rw [← hsp, WeilDivisor.mem_support_iff]
        have hcoeff_ge : A.coeff (graphPlace hF K hFK τ) ≤
            (specDiv hF hFK L P_L P_base A).coeff (placePullback τ_L P_L) := by
          have hAsum : A = ∑ R ∈ A.support, A.coeff R • WeilDivisor.ofPoint R :=
            WeilDivisor.eq_sum_coeff_smul_ofPoint A
          conv_rhs => rw [hAsum, map_sum, WeilDivisor.coeff, Finsupp.finsetSum_apply]
          have hterm_nn : ∀ R ∈ A.support,
              0 ≤ (specDiv hF hFK L P_L P_base (A.coeff R • WeilDivisor.ofPoint R)).coeff
                (placePullback τ_L P_L) := fun R _ ↦ by
            rw [map_zsmul, specDiv_ofPoint, WeilDivisor.coeff_zsmul]
            have hRnn : 0 ≤ A.coeff R := by
              simpa [WeilDivisor.coeff_zero] using WeilDivisor.le_iff.mp hA_nn R
            by_cases he : placePullback τ_L P_L = specPlace hF hFK L P_L P_base R
            · rw [he, WeilDivisor.coeff_ofPoint_self, mul_one]; exact hRnn
            · rw [WeilDivisor.coeff_ofPoint_of_ne he, mul_zero]
          have hsingle := Finset.single_le_sum hterm_nn hQA
          rw [map_zsmul, specDiv_ofPoint,
            specPlace_graphPlace hF hFK L P_L P_base τ hτ_L,
            WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hsingle
          exact hsingle
        omega
      have hfin_pre : {P_L : Place k L | placePullback τ_L P_L ∈ B₀.support}.Finite :=
        (B₀.support.finite_toSet.biUnion fun P _ ↦ finite_preimage_placePullback τ_L P).subset
          fun P_L hP_L ↦ Set.mem_biUnion hP_L rfl
      have hfin_compl : {P_L : Place k L | placePullback τ_L P_L ∉ B₀.support}.Finite :=
        Filter.eventually_cofinite.mp hcof
      have huniv_fin : (Set.univ : Set (Place k L)).Finite :=
        (hfin_pre.union hfin_compl).subset fun P_L _ ↦ em (placePullback τ_L P_L ∈ B₀.support)
      have _ : Infinite (Place k L) := Place.infinite hL
      exact Set.infinite_univ huniv_fin
  have hpair_A : ∀ (derK : Derivation k K K) (ω : RegularDiff K (FractionRing (K ⊗[k] F))),
      horizPairing hF hFK derK ω A = 0 := fun derK ω ↦ by
    rw [horizPairing_eq_sum]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨P, rfl⟩ := hA_no_graph Q hQ
    rw [horizLocalTerm_constPlace, mul_zero]
  obtain ⟨derK, hderK⟩ := exists_derivation_ne_zero_of_transcendental hF (K := K)
    (transcendental_map_algHom τ_gen hx)
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro ω
  rw [MulOpposite.unop_zero, LinearMap.zero_apply]
  have hpair0 := congrArg (horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω)) hDBA
  rw [map_sub, map_add, horizPairing_constDiv, add_zero, hpair_A, sub_zero,
    horizPairing_principal_eq_zero] at hpair0
  rw [horizPairing_evalDivK K hFK e derK ω D_base] at hpair0
  dsimp only [D_base] at hpair0
  rw [map_sub, horizPairing_ofPoint_constPlace, sub_zero, horizPairing_ofPoint_graphPlace,
    graphPlaceEval_baseChange, hderK, mul_one] at hpair0
  have hcoord0 : regularDiffCoord hF isIntegrallyClosedIn_of_isAlgClosed hx
      ((evalDiffEnd e).unop ω) = 0 :=
    τ_gen.injective (hpair0.trans (map_zero τ_gen).symm)
  exact regularDiffCoord_injective hF isIntegrallyClosedIn_of_isAlgClosed hx
    (hcoord0.trans (regularDiffCoord_zero hF isIntegrallyClosedIn_of_isAlgClosed hx).symm)

/-- **Faithfulness on `FreeSpanExpr`**: if `evalDiffEnd e = 0` on `RegularDiff k F`, then
`evalPicEnd e = 0` on `Pic⁰(F / k)`. -/
theorem evalPicEnd_eq_zero_of_evalDiffEnd_eq_zero {k : Type u} {F : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (e : FreeSpanExpr hF)
    (he : evalDiffEnd e = 0) : evalPicEnd e = 0 := by
  classical
  let K : Type v := AlgebraicClosure F
  let F_K := FractionRing (K ⊗[k] F)
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : IsDomain (K ⊗[k] F) := isDomain_tensorProduct_left hF K
  have hFK : IsFunctionField K F_K := isFunctionField_fractionRing_tensorProduct hF K
  let x := hF.exists_transcendental.choose
  have hx : Transcendental k x := hF.exists_transcendental.choose_spec
  obtain ⟨P_base, -⟩ := Place.exists_ord_neg hF hx
  let τ_gen : F →ₐ[k] K := IsScalarTower.toAlgHom k F K
  let Q_gen : Place K F_K := graphPlace hF K hFK τ_gen
  let D_base : Divisor K F_K :=
    WeilDivisor.ofPoint Q_gen - WeilDivisor.ofPoint (constPlace hF K hFK P_base)
  let D_gen : Divisor K F_K := evalDivK K e D_base
  have hD_base_deg : Divisor.degree D_base = 0 := by
    dsimp only [D_base]
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      Q_gen.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK, constPlace_degree, sub_self]
  have hD_gen_deg : Divisor.degree D_gen = 0 := degree_evalDivK_eq_zero K e hD_base_deg
  let P_min : ℕ → Prop := fun n ↦ ∃ (B₁ : Divisor k F) (A : Divisor K F_K) (H : F_Kˣ),
    0 ≤ A ∧ (Divisor.degree A).toNat = n ∧
      D_gen + constDiv hF K hFK B₁ - A = Divisor.principal hFK H
  have hP_ne : ∃ n : ℕ, P_min n := by
    obtain ⟨B₀, -, hB₀_deg, -⟩ := exists_nonspecial_effective_divisor hF
    have hB₀K_deg : Divisor.degree (constDiv hF K hFK B₀) = genus K F_K := by
      rw [degree_constDiv, hB₀_deg, genus_fractionRing_tensorProduct_eq hF K hFK]
    obtain ⟨A, H, hA_nn, -, hDBA⟩ :=
      exists_effective_divisor_and_principal_of_degree_zero hFK hB₀K_deg hD_gen_deg
    exact ⟨(Divisor.degree A).toNat, B₀, A, H, hA_nn, rfl, hDBA⟩
  set n₀ := Nat.find hP_ne
  obtain ⟨B₁, A, H, hA_nn, hA_deg_nat, hDBA⟩ := Nat.find_spec hP_ne
  have _hA_deg_nn : 0 ≤ Divisor.degree A := by
    simpa [Divisor.degree_zero] using Divisor.degree_le_of_le hA_nn
  have hA_dim : Divisor.dim A = 1 := by
    have _ : FiniteDimensional K (riemannRochSpace A) := finiteDimensional_riemannRochSpace hFK A
    have hsub : riemannRochSpace (0 : Divisor K F_K) ≤ riemannRochSpace A :=
      riemannRochSpace_mono hA_nn
    have hfin0 : Module.finrank K (riemannRochSpace (0 : Divisor K F_K)) = 1 := by
      rw [← Divisor.dim_def, Divisor.dim_zero_of_isIntegrallyClosedIn hFK
        isIntegrallyClosedIn_of_isAlgClosed]
    have hge1 : 1 ≤ Divisor.dim A := by
      rw [Divisor.dim_def, ← hfin0]; exact Submodule.finrank_mono hsub
    by_contra hne1
    have hgt1 : 1 < Module.finrank K (riemannRochSpace A) := by
      rw [← Divisor.dim_def]; omega
    have hne_sp : riemannRochSpace (0 : Divisor K F_K) ≠ riemannRochSpace A := fun heq ↦ by
      rw [← heq, hfin0] at hgt1; omega
    obtain ⟨f, hfA, hf_not0⟩ : ∃ f ∈ riemannRochSpace A,
        f ∉ riemannRochSpace (0 : Divisor K F_K) := by
      by_contra hall; push Not at hall
      exact hne_sp (le_antisymm hsub hall)
    have hf_not_const : ∀ c : K, f ≠ algebraMap K F_K c := fun c hc ↦ hf_not0 <| by
      rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hFK isIntegrallyClosedIn_of_isAlgClosed]
      exact ⟨c, hc.symm⟩
    have hinfF : (Set.univ : Set (Place k F)).Infinite :=
      have _ : Infinite (Place k F) := Place.infinite hF
      Set.infinite_univ
    obtain ⟨P, hP_notA⟩ : ∃ P : Place k F, constPlace hF K hFK P ∉ A.support := by
      have hfin_pre : {P : Place k F | constPlace hF K hFK P ∈ A.support}.Finite :=
        A.support.finite_toSet.preimage (constPlace_injective hF K hFK).injOn
      obtain ⟨P, -, hP⟩ := (hinfF.sdiff hfin_pre).nonempty
      exact ⟨P, hP⟩
    have hA_coeffP : A.coeff (constPlace hF K hFK P) = 0 :=
      WeilDivisor.mem_support_iff.not_left.mp hP_notA
    have hf_intP : f ∈ (constPlace hF K hFK P).integers := by
      by_cases hf0 : f = 0
      · rw [hf0]; exact zero_mem _
      · rw [Place.mem_integers_iff_ord_nonneg]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfA (constPlace hF K hFK P)
        rw [hA_coeffP, neg_zero] at h1; exact h1
    set c : K := placeVal hFK (constPlace hF K hFK P) f
    set f₁ : F_K := f - algebraMap K F_K c
    have hf₁_ne : f₁ ≠ 0 := sub_ne_zero.mpr (hf_not_const c)
    have hf₁_A : f₁ ∈ riemannRochSpace A :=
      sub_mem hfA (hsub (by
        rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hFK isIntegrallyClosedIn_of_isAlgClosed]
        exact ⟨c, rfl⟩))
    have hf₁_ordP : 1 ≤ (constPlace hF K hFK P).ord f₁ := by
      have hint1 : f₁ ∈ (constPlace hF K hFK P).integers :=
        sub_mem hf_intP ((constPlace hF K hFK P).algebraMap_mem_integers c)
      have hev1 : placeVal hFK (constPlace hF K hFK P) f₁ = 0 := by
        dsimp only [f₁, c]
        rw [placeVal_sub hFK (constPlace hF K hFK P) hf_intP
          ((constPlace hF K hFK P).algebraMap_mem_integers _), placeVal_algebraMap, sub_self]
      exact ord_pos_of_placeVal_eq_zero hFK (constPlace hF K hFK P) hint1 hf₁_ne hev1
    set u₁ : F_Kˣ := Units.mk0 f₁ hf₁_ne
    set A' : Divisor K F_K := Divisor.principal hFK u₁ + A -
      WeilDivisor.ofPoint (constPlace hF K hFK P)
    have hA'_nn : 0 ≤ A' := WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_zero]
      dsimp only [A']
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf₁_ne).mp hf₁_A Q
      by_cases hQP : Q = constPlace hF K hFK P
      · subst hQP; rw [WeilDivisor.coeff_ofPoint_self, hA_coeffP]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQP]; omega
    have hA'_deg : Divisor.degree A' = Divisor.degree A - 1 := by
      dsimp only [A']
      rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_principal hFK u₁, zero_add,
        Divisor.degree_ofPoint, constPlace_degree, Nat.cast_one]
    have hA'_deg_nn : 0 ≤ Divisor.degree A' := by
      simpa [Divisor.degree_zero] using Divisor.degree_le_of_le hA'_nn
    have hlt : (Divisor.degree A').toNat < n₀ := by omega
    have hrel' : D_gen + constDiv hF K hFK (B₁ - WeilDivisor.ofPoint P) - A' =
        Divisor.principal hFK (H * u₁⁻¹) := by
      dsimp only [A']
      rw [map_sub, constDiv_ofPoint, Divisor.principal_mul, Divisor.principal_inv]
      have h1 : D_gen + (constDiv hF K hFK B₁ - WeilDivisor.ofPoint (constPlace hF K hFK P)) -
          (Divisor.principal hFK u₁ + A - WeilDivisor.ofPoint (constPlace hF K hFK P)) =
          (D_gen + constDiv hF K hFK B₁ - A) + -Divisor.principal hFK u₁ := by abel
      rw [h1, hDBA]
    exact Nat.find_min hP_ne hlt ⟨B₁ - WeilDivisor.ofPoint P, A', H * u₁⁻¹, hA'_nn, rfl, hrel'⟩
  have hpair_A_all : ∀ (derK : Derivation k K K) (ω : RegularDiff K F_K),
      horizPairing hF hFK derK ω A = 0 := fun derK ω ↦ by
    let φ : RegularDiff K F_K →ₗ[K] K :=
      { toFun := fun η ↦ horizPairing hF hFK derK η A
        map_add' := fun η₁ η₂ ↦ horizPairing_add_diff hF hFK derK η₁ η₂ A
        map_smul' := fun c η ↦ by
          simpa [smul_eq_mul] using horizPairing_smul_diff hF hFK derK c η A }
    have hker_gen : ∀ η ∈ Set.range (regularDiffBaseChange hF K hFK), φ η = 0 := by
      rintro _ ⟨ω₀, rfl⟩
      change horizPairing hF hFK derK (regularDiffBaseChange hF K hFK ω₀) A = 0
      have hA_eq : A = D_gen + constDiv hF K hFK B₁ - Divisor.principal hFK H := by
        rw [← hDBA]; abel
      rw [hA_eq, map_sub, map_add, horizPairing_constDiv, add_zero,
        horizPairing_principal_eq_zero, sub_zero, horizPairing_evalDivK K hFK e derK ω₀ D_base,
        he, MulOpposite.unop_zero, LinearMap.zero_apply, map_zero]
      have h0 := horizPairing_smul_diff hF hFK derK (0 : K) 0 D_base
      simpa using h0
    have hmem : ω ∈ Submodule.span K (Set.range (regularDiffBaseChange hF K hFK)) := by
      rw [span_range_regularDiffBaseChange_eq_top hF K hFK]; exact Submodule.mem_top
    have hle : Submodule.span K (Set.range (regularDiffBaseChange hF K hFK)) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr fun η hη ↦ hker_gen η hη
    exact hle hmem
  let T : Finset (F →ₐ[k] K) := A.support.biUnion fun Q ↦
    if h : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ then {h.choose} else ∅
  let S_mov : Finset (Place K F_K) := T.image (graphPlace hF K hFK)
  have hS_mov_sub : ∀ Q ∈ S_mov, Q ∈ A.support := fun Q hQ ↦ by
    obtain ⟨τ, hτT, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨Q', hQ'A, hQ'τ⟩ := Finset.mem_biUnion.mp hτT
    split_ifs at hQ'τ with hex
    · rw [Finset.mem_singleton] at hQ'τ; rwa [hQ'τ, ← hex.choose_spec]
    · exact absurd hQ'τ (Finset.notMem_empty _)
  have hS_mov_le_A : WeilDivisor.ofFinset S_mov ≤ A := WeilDivisor.le_iff.mpr fun Q ↦ by
    rw [WeilDivisor.coeff_ofFinset]
    split_ifs with hQ
    · have hQA := hS_mov_sub Q hQ
      have hnn := WeilDivisor.le_iff.mp hA_nn Q
      have hne := WeilDivisor.mem_support_iff.mp hQA
      rw [WeilDivisor.coeff_zero] at hnn; omega
    · simpa [WeilDivisor.coeff_zero] using WeilDivisor.le_iff.mp hA_nn Q
  have hS_mov_dim : Divisor.dim (WeilDivisor.ofFinset S_mov) = 1 := by
    have _ : FiniteDimensional K (riemannRochSpace A) := finiteDimensional_riemannRochSpace hFK A
    have hle1 : Divisor.dim (WeilDivisor.ofFinset S_mov) ≤ 1 := by
      rw [← hA_dim, Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_mono (riemannRochSpace_mono hS_mov_le_A)
    have hge1 : 1 ≤ Divisor.dim (WeilDivisor.ofFinset S_mov) := by
      have _ : FiniteDimensional K (riemannRochSpace (WeilDivisor.ofFinset S_mov)) :=
        finiteDimensional_riemannRochSpace hFK _
      rw [Divisor.dim_def, ← Divisor.dim_zero_of_isIntegrallyClosedIn hFK
        isIntegrallyClosedIn_of_isAlgClosed, Divisor.dim_def]
      exact Submodule.finrank_mono (riemannRochSpace_mono (WeilDivisor.ofFinset_nonneg S_mov))
    omega
  have hA_no_graph : ∀ Q ∈ A.support, ∃ P : Place k F, Q = constPlace hF K hFK P := by
    intro Q hQA
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨τ₀, rfl⟩
    · exact ⟨P, rfl⟩
    · exfalso
      have hτ₀_T : τ₀ ∈ T := Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK τ₀, hQA, by
        split_ifs with hex
        · rw [Finset.mem_singleton]; exact graphPlace_injective hF K hFK hex.choose_spec
        · exact absurd ⟨τ₀, rfl⟩ hex⟩
      obtain ⟨ω, hω1, hω0⟩ := exists_regularDiff_graphPlaceEval_eq_indicator hF K hFK T S_mov
        (fun Q' ↦ by
          dsimp only [S_mov]; rw [Finset.mem_image]; constructor
          · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩
          · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, rfl⟩)
        hS_mov_dim hτ₀_T
      obtain ⟨derK, hderK⟩ := exists_derivation_ne_zero_of_transcendental hF (K := K)
        (transcendental_map_algHom τ₀ hx)
      have hp0 := hpair_A_all derK ω
      rw [horizPairing_eq_sum] at hp0
      have hsingle : ∑ R ∈ A.support, (A.coeff R : K) * horizLocalTerm hF hFK derK ω R =
          (A.coeff (graphPlace hF K hFK τ₀) : K) := by
        rw [Finset.sum_eq_single (graphPlace hF K hFK τ₀)]
        · rw [horizLocalTerm_graphPlace, hω1, hderK, mul_one, mul_one]
        · intro R hRA hRne
          rcases place_eq_constPlace_or_graphPlace hF K hFK R with ⟨P, rfl⟩ | ⟨τ, rfl⟩
          · rw [horizLocalTerm_constPlace, mul_zero]
          · have hτT : τ ∈ T := Finset.mem_biUnion.mpr ⟨graphPlace hF K hFK τ, hRA, by
              split_ifs with hex
              · rw [Finset.mem_singleton]
                exact graphPlace_injective hF K hFK hex.choose_spec
              · exact absurd ⟨τ, rfl⟩ hex⟩
            have hτne : τ ≠ τ₀ := fun h ↦ hRne (congrArg (graphPlace hF K hFK) h)
            rw [horizLocalTerm_graphPlace, hω0 τ hτT hτne, zero_mul, mul_zero]
        · intro h; exact absurd hQA h
      rw [hsingle, Int.cast_eq_zero] at hp0
      exact WeilDivisor.mem_support_iff.mp hQA hp0
  let A₀ : Divisor k F := ∑ Q ∈ A.support,
    if h : ∃ P : Place k F, Q = constPlace hF K hFK P then
      A.coeff Q • WeilDivisor.ofPoint h.choose
    else 0
  have hA_eq_const : A = constDiv hF K hFK A₀ := by
    dsimp only [A₀]; rw [map_sum]
    ext R
    conv_rhs => rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
    by_cases hRA : R ∈ A.support
    · obtain ⟨P, rfl⟩ := hA_no_graph R hRA
      rw [Finset.sum_eq_single (constPlace hF K hFK P)]
      · split_ifs with hex
        · rw [map_zsmul, constDiv_ofPoint,
            (constPlace_injective hF K hFK hex.choose_spec).symm, Finsupp.smul_apply,
            ← WeilDivisor.coeff, WeilDivisor.coeff_ofPoint_self, smul_eq_mul, mul_one]
        · exact absurd ⟨P, rfl⟩ hex
      · intro Q hQA hQne
        obtain ⟨P', rfl⟩ := hA_no_graph Q hQA
        split_ifs with hex
        · rw [map_zsmul, constDiv_ofPoint,
            (constPlace_injective hF K hFK hex.choose_spec).symm, Finsupp.smul_apply,
            ← WeilDivisor.coeff, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQne), smul_zero]
        · exact absurd ⟨P', rfl⟩ hex
      · intro h; exact absurd hRA h
    · rw [Finset.sum_eq_zero fun Q hQA ↦ ?_]
      · exact WeilDivisor.mem_support_iff.not_left.mp hRA
      · obtain ⟨P', rfl⟩ := hA_no_graph Q hQA
        split_ifs with hex
        · rw [map_zsmul, constDiv_ofPoint,
            (constPlace_injective hF K hFK hex.choose_spec).symm, Finsupp.smul_apply,
            ← WeilDivisor.coeff, WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hRA (by rwa [h])),
            smul_zero]
        · exact absurd ⟨P', rfl⟩ hex
  have hrel_const : D_gen - constDiv hF K hFK (A₀ - B₁) = Divisor.principal hFK H := by
    rw [map_sub, ← hA_eq_const]
    have : D_gen - (A - constDiv hF K hFK B₁) = D_gen + constDiv hF K hFK B₁ - A := by abel
    rw [this, hDBA]
  have hdeg_AB : Divisor.degree (A₀ - B₁) = 0 := by
    have h1 := congrArg Divisor.degree hrel_const
    rw [Divisor.degree_sub, hD_gen_deg, zero_sub, degree_constDiv, Divisor.degree_principal hFK H]
      at h1
    omega
  obtain ⟨S_e, -, hSe_spec⟩ := exists_finset_cofinite_spec_evalDivK K hFK e D_base P_base
  obtain ⟨S_H, -, hSH_spec⟩ := exists_finset_cofinite_spec_principal hF hFK H P_base
  let L : IntermediateField F K := IntermediateField.adjoin F ((S_e ∪ S_H : Finset K) : Set K)
  have _ : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  have hSe_L : (S_e : Set K) ⊆ L := fun c hc ↦ IntermediateField.subset_adjoin F _
    (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hc)))
  have hSH_L : (S_H : Set K) ⊆ L := fun c hc ↦ IntermediateField.subset_adjoin F _
    (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hc)))
  have hL : IsFunctionField k L := hF.finite_extension
  have hτ_gen_L : ∀ f : F, τ_gen f ∈ L := fun f ↦ L.algebraMap_mem f
  have _ : FiniteDimensional (algHomToIntermediateField L τ_gen hτ_gen_L).fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL _ hx
  have hgoodL : ∀ᶠ P_L : Place k L in Filter.cofinite,
      evalPicEnd e ⟨(Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint (P_L.restrict k F) - WeilDivisor.ofPoint P_base), by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, Divisor.degree_sub,
            Divisor.degree_ofPoint, Divisor.degree_ofPoint,
            (P_L.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
            P_base.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, sub_self]⟩ =
        ⟨(Place.orderSystem hF).divisorClass (A₀ - B₁), by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdeg_AB⟩ := by
    filter_upwards [hSe_spec L hSe_L, hSH_spec L hSH_L] with P_L hD_sp ⟨h_P, hH_sp⟩
    have hD_base_sp : specDiv hF hFK L P_L P_base D_base =
        WeilDivisor.ofPoint (P_L.restrict k F) - WeilDivisor.ofPoint P_base := by
      dsimp only [D_base]
      rw [map_sub, specDiv_ofPoint, specDiv_ofPoint,
        specPlace_graphPlace hF hFK L P_L P_base τ_gen hτ_gen_L,
        placePullback_inclusion_eq_restrict L hτ_gen_L P_L, specPlace_constPlace]
    have hrel_P := congrArg (specDiv hF hFK L P_L P_base) hrel_const
    rw [map_sub, hD_sp, hD_base_sp, specDiv_constDiv, ← hH_sp] at hrel_P
    have hdeg_P :
        Divisor.degree (WeilDivisor.ofPoint (P_L.restrict k F) - WeilDivisor.ofPoint P_base) = 0 :=
      by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
          (P_L.restrict k F).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
          P_base.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, sub_self]
    rw [evalPicEnd_divisorClass e hdeg_P]
    apply Subtype.ext
    change (Place.orderSystem hF).divisorClass (evalDivF e _) =
      (Place.orderSystem hF).divisorClass (A₀ - B₁)
    rw [← sub_eq_zero, ← map_sub, hrel_P]
    exact (Place.orderSystem hF).divisorClass_eq_zero_iff.mpr
      ((Divisor.mem_principalSubgroup_iff hF).mpr ⟨h_P, rfl⟩)
  let S_badL : Finset (Place k L) := (Filter.eventually_cofinite.mp hgoodL).toFinset
  let S_badF : Finset (Place k F) := S_badL.image fun P_L ↦ P_L.restrict k F
  refine picZeroEnd_eq_zero_of_cofinite_const hF (evalPicEnd e) P_base
    ⟨(Place.orderSystem hF).divisorClass (A₀ - B₁), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdeg_AB⟩
    (Filter.eventually_cofinite.mpr (S_badF.finite_toSet.subset fun P hP ↦ by
      by_contra hnot
      obtain ⟨P_L, rfl⟩ := Place.restrict_surjective hL P
      have hnot_badL : P_L ∉ S_badL := fun hmem ↦ hnot (Finset.mem_image_of_mem _ hmem)
      exact hnot_badL ((Set.Finite.mem_toFinset _).mpr hP)))

end WellDefinedAndFaithful

/-! ### 4. Characteristic-Zero Action and Faithfulness of `CorrZero` on Regular Differentials -/

section CorrZeroAction

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private theorem exists_freeSpanExpr_evalPicEnd_eq {k : Type u} {F : Type v} [Field k]
    [PerfectField k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (ξ : CorrZero hF hex) :
    ∃ e : FreeSpanExpr (isFunctionField_geomFunctionField hF hex),
      evalPicEnd e = corrZeroToEnd hF hex ξ := by
  refine Subring.closure_induction
    (p := fun f _ ↦ ∃ e : FreeSpanExpr (isFunctionField_geomFunctionField hF hex),
      evalPicEnd e = f)
    ?_ ?_ ?_ ?_ ?_ ?_ ξ.2
  · rintro _ ⟨E, _, _, hE, ι₁, ι₂, _, _, rfl⟩
    exact ⟨FreeSpanExpr.gen E hE ι₁ ι₂, rfl⟩
  · exact ⟨FreeSpanExpr.zero, rfl⟩
  · exact ⟨FreeSpanExpr.one, rfl⟩
  · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨FreeSpanExpr.add e₁ e₂, rfl⟩
  · rintro _ _ ⟨e, rfl⟩; exact ⟨FreeSpanExpr.neg e, rfl⟩
  · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨FreeSpanExpr.mul e₁ e₂, rfl⟩

/-- **Characteristic-zero representation of `CorrZero` on regular differentials**:
for any characteristic-zero field `k` and algebraic function field `F / k` with exact constant
field `k`, every divisorial correspondence `ξ ∈ CorrZero hF hex` acts contravariantly as a
`k̄`-linear endomorphism of `RegularDiff k̄ (GeomFunctionField k F hF hex)`. -/
noncomputable def corrDiffPullback {k : Type u} {F : Type v} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    CorrZero hF hex →+*
      (Module.End (AlgebraicClosure k)
        (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex)))ᵐᵒᵖ := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  have hwell : ∀ e₁ e₂ : FreeSpanExpr hFbar, evalPicEnd e₁ = evalPicEnd e₂ →
      evalDiffEnd e₁ = evalDiffEnd e₂ := fun e₁ e₂ heq ↦ by
    have h0 : evalPicEnd (FreeSpanExpr.add e₁ (FreeSpanExpr.neg e₂)) = 0 := by
      change evalPicEnd e₁ + -evalPicEnd e₂ = 0
      rw [heq, add_neg_cancel]
    have hd0 := evalDiffEnd_eq_zero_of_evalPicEnd_eq_zero hFbar _ h0
    let _ : AddCommGroup (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex)) :=
      Submodule.addCommGroup _
    let _ : AddCommGroup (Module.End (AlgebraicClosure k)
        (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex))) := inferInstance
    change evalDiffEnd e₁ + -evalDiffEnd e₂ = 0 at hd0
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hd0)
  refine
    { toFun := fun ξ ↦ evalDiffEnd (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ).choose
      map_one' := hwell _ FreeSpanExpr.one
        ((exists_freeSpanExpr_evalPicEnd_eq hF hex 1).choose_spec.trans (map_one _))
      map_mul' := fun ξ₁ ξ₂ ↦ hwell _
        (FreeSpanExpr.mul (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₁).choose
          (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₂).choose)
        ((exists_freeSpanExpr_evalPicEnd_eq hF hex (ξ₁ * ξ₂)).choose_spec.trans <| by
          rw [map_mul]
          exact congrArg₂ (· * ·)
            (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₁).choose_spec.symm
            (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₂).choose_spec.symm)
      map_zero' := hwell _ FreeSpanExpr.zero
        ((exists_freeSpanExpr_evalPicEnd_eq hF hex 0).choose_spec.trans (map_zero _))
      map_add' := fun ξ₁ ξ₂ ↦ hwell _
        (FreeSpanExpr.add (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₁).choose
          (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₂).choose)
        ((exists_freeSpanExpr_evalPicEnd_eq hF hex (ξ₁ + ξ₂)).choose_spec.trans <| by
          rw [map_add]
          exact congrArg₂ (· + ·)
            (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₁).choose_spec.symm
            (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ₂).choose_spec.symm) }

/-- On any finite geometric span `(E, ι₁, ι₂)`, `corrDiffPullback` sends `mkSpanCorr (E, ι₁, ι₂)`
to `MulOpposite.op (spanDiffPullback (E, ι₁, ι₂))`. -/
@[simp]
theorem corrDiffPullback_mkSpanCorr {k : Type u} {F : Type v} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {E : Type (max u v)} [Field E] [Algebra (AlgebraicClosure k) E]
    (hE : IsFunctionField (AlgebraicClosure k) E)
    (ι₁ ι₂ : GeomFunctionField k F hF hex →ₐ[AlgebraicClosure k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    corrDiffPullback hF hex (mkSpanCorr hF hex hE ι₁ ι₂) =
      MulOpposite.op (spanDiffPullback (isFunctionField_geomFunctionField hF hex) hE ι₁ ι₂) := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  let ξ := mkSpanCorr hF hex hE ι₁ ι₂
  let e₁ := (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ).choose
  let e₂ : FreeSpanExpr hFbar := FreeSpanExpr.gen E hE ι₁ ι₂
  have heq : evalPicEnd (FreeSpanExpr.add e₁ (FreeSpanExpr.neg e₂)) = 0 := by
    change evalPicEnd e₁ + -evalPicEnd e₂ = 0
    rw [(exists_freeSpanExpr_evalPicEnd_eq hF hex ξ).choose_spec]
    change spanPicZeroEnd hFbar hE ι₁ ι₂ + -spanPicZeroEnd hFbar hE ι₁ ι₂ = 0
    exact add_neg_cancel _
  have hd0 := evalDiffEnd_eq_zero_of_evalPicEnd_eq_zero hFbar _ heq
  let _ : AddCommGroup (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex)) :=
    Submodule.addCommGroup _
  let _ : AddCommGroup (Module.End (AlgebraicClosure k)
      (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex))) := inferInstance
  change evalDiffEnd e₁ + -evalDiffEnd e₂ = 0 at hd0
  change evalDiffEnd e₁ = evalDiffEnd e₂
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hd0)

/-- **Characteristic-zero faithfulness on regular differentials**: the ring homomorphism
`corrDiffPullback hF hex` from `CorrZero hF hex` into `(Module.End k̄ (RegularDiff k̄ F̄))ᵐᵒᵖ`
is injective. -/
theorem corrDiffPullback_injective {k : Type u} {F : Type v} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Function.Injective (corrDiffPullback hF hex) := by
  let hFbar := isFunctionField_geomFunctionField hF hex
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  let e := (exists_freeSpanExpr_evalPicEnd_eq hF hex ξ).choose
  have hpic0 : evalPicEnd e = 0 := evalPicEnd_eq_zero_of_evalDiffEnd_eq_zero hFbar e hξ
  exact corrZeroToEnd_injective hF hex <|
    ((exists_freeSpanExpr_evalPicEnd_eq hF hex ξ).choose_spec.symm.trans hpic0).trans
      (map_zero _).symm

/-- When `k` is algebraically closed of characteristic zero, canonical ring isomorphism
`k ≃+* AlgebraicClosure k` identifying `k` with its algebraic closure. -/
private noncomputable def algClosedEquivAlgebraicClosure (k : Type u) [Field k] [IsAlgClosed k] :
    k ≃+* AlgebraicClosure k :=
  RingEquiv.ofBijective (algebraMap k (AlgebraicClosure k))
    ⟨(algebraMap k (AlgebraicClosure k)).injective, fun y ↦ by
      have hy : IsIntegral k y := Algebra.IsIntegral.isIntegral y
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly k y) (ne_of_gt (minpoly.degree_pos hy))
      have h1 : minpoly k y = Polynomial.X - Polynomial.C c := by
        have hdvd : Polynomial.X - Polynomial.C c ∣ minpoly k y := Polynomial.dvd_iff_isRoot.mpr hc
        exact (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C c) (minpoly.monic hy)
          ((Polynomial.irreducible_X_sub_C c).associated_of_dvd
            (minpoly.irreducible hy) hdvd)).symm
      refine ⟨c, ?_⟩
      have h0 := minpoly.aeval k y
      rw [h1, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
      exact h0.symm⟩

/-- When `k` is algebraically closed of characteristic zero, canonical ring isomorphism
`F ≃+* GeomFunctionField k F hF hex` compatible with `k ≃+* AlgebraicClosure k`. -/
private noncomputable def geomFunctionFieldRingEquivOfIsAlgClosed {k : Type u} {F : Type v}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    F ≃+* GeomFunctionField k F hF hex := by
  let ek : k ≃+* AlgebraicClosure k := algClosedEquivAlgebraicClosure k
  let j : (F ⊗[k] AlgebraicClosure k) ≃+* GeomFunctionField k F hF hex :=
    RingEquiv.ofBijective
      (algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hex))
      (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let eF : F ≃+* (F ⊗[k] AlgebraicClosure k) :=
    (Algebra.TensorProduct.rid k k F).symm.toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[k] F)
        (AlgEquiv.ofRingEquiv (f := ek) (fun _ ↦ rfl))).toRingEquiv
  exact eF.trans j

private theorem geomFunctionFieldRingEquivOfIsAlgClosed_comm {k : Type u} {F : Type v}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (c : k) :
    geomFunctionFieldRingEquivOfIsAlgClosed hF hex (algebraMap k F c) =
      algebraMap (AlgebraicClosure k) (GeomFunctionField k F hF hex)
        (algClosedEquivAlgebraicClosure k c) := by
  dsimp only [geomFunctionFieldRingEquivOfIsAlgClosed]
  change algebraMap (F ⊗[k] AlgebraicClosure k) (GeomFunctionField k F hF hex)
    (algebraMap k F c ⊗ₜ[k] 1) =
      algebraMap (AlgebraicClosure k) (GeomFunctionField k F hF hex)
        (algebraMap k (AlgebraicClosure k) c)
  have _ : PerfectField k := PerfectField.ofCharZero
  have h1 : (algebraMap k F c ⊗ₜ[k] (1 : AlgebraicClosure k)) =
      algebraMap k (F ⊗[k] AlgebraicClosure k) c := rfl
  rw [h1, ← IsScalarTower.algebraMap_apply k (F ⊗[k] AlgebraicClosure k)
    (GeomFunctionField k F hF hex), IsScalarTower.algebraMap_apply k (AlgebraicClosure k)
    (GeomFunctionField k F hF hex)]

private noncomputable def regularDiffEquivGeomOfIsAlgClosed {k : Type u} {F : Type v}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    RegularDiff k F ≃ₛₗ[(algClosedEquivAlgebraicClosure k : k →+* AlgebraicClosure k)]
      RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex) := by
  let ek := algClosedEquivAlgebraicClosure k
  let eF := geomFunctionFieldRingEquivOfIsAlgClosed hF hex
  let hcomm := geomFunctionFieldRingEquivOfIsAlgClosed_comm hF hex
  let eqv := weilDifferentialFiltrationEquivOfRingEquiv ek eF hcomm (0 : Divisor k F)
  have h0 : Finsupp.domCongr (Place.equivOfRingEquiv ek eF hcomm) (0 : Divisor k F) = 0 :=
    map_zero _
  exact
    { toFun := fun ω ↦ ⟨(eqv ω).1, h0 ▸ (eqv ω).2⟩
      invFun := fun η ↦ eqv.symm ⟨η.1, h0.symm ▸ η.2⟩
      left_inv := fun ω ↦ by
        change eqv.symm ⟨(eqv ω).1, _⟩ = ω
        have hsub : (⟨(eqv ω).1, Eq.mp (congrArg (fun D ↦ (eqv ω).1 ∈ weilDifferentialFiltration D)
            h0.symm) (h0 ▸ (eqv ω).2)⟩ : ↥(weilDifferentialFiltration _)) = eqv ω := rfl
        rw [hsub, eqv.symm_apply_apply]
      right_inv := fun η ↦ Subtype.ext (by
        change (eqv (eqv.symm ⟨η.1, h0.symm ▸ η.2⟩)).1 = η.1
        rw [eqv.apply_symm_apply])
      map_add' := fun ω₁ ω₂ ↦ Subtype.ext (by
        change (eqv (ω₁ + ω₂)).1 = (eqv ω₁).1 + (eqv ω₂).1; rw [map_add]; rfl)
      map_smul' := fun c ω ↦ Subtype.ext (by
        change (eqv (c • ω)).1 = ek c • (eqv ω).1; rw [map_smulₛₗ]; rfl) }

/-- When `k` is algebraically closed of characteristic zero, `corrDiffPullbackOfIsAlgClosed`
transports `corrDiffPullback` directly onto `(Module.End k (RegularDiff k F))ᵐᵒᵖ`. -/
noncomputable def corrDiffPullbackOfIsAlgClosed {k : Type u} {F : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    CorrZero hF hex →+* (Module.End k (RegularDiff k F))ᵐᵒᵖ := by
  let φ := regularDiffEquivGeomOfIsAlgClosed hF hex
  let conj : Module.End (AlgebraicClosure k)
      (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex)) →+*
      Module.End k (RegularDiff k F) :=
    { toFun := fun T ↦
        { toFun := fun ω ↦ φ.symm (T (φ ω))
          map_add' := fun ω₁ ω₂ ↦ by simp
          map_smul' := fun c ω ↦ by
            simp only [RingHom.id_apply, φ.map_smulₛₗ, LinearMap.map_smul, φ.symm.map_smulₛₗ]
            change ((algClosedEquivAlgebraicClosure k).symm
              (algClosedEquivAlgebraicClosure k c)) • φ.symm (T (φ ω)) = _
            rw [RingEquiv.symm_apply_apply] }
      map_one' := LinearMap.ext fun ω ↦ by simp
      map_mul' := fun T₁ T₂ ↦ LinearMap.ext fun ω ↦ by simp
      map_zero' := LinearMap.ext fun ω ↦ by simp
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun ω ↦ by simp }
  let opConj : (Module.End (AlgebraicClosure k)
      (RegularDiff (AlgebraicClosure k) (GeomFunctionField k F hF hex)))ᵐᵒᵖ →+*
      (Module.End k (RegularDiff k F))ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (conj x.unop)
      map_one' := by simp [MulOpposite.op_one]
      map_mul' := fun x y ↦ by simp [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp [MulOpposite.op_zero]
      map_add' := fun x y ↦ by simp [MulOpposite.unop_add, map_add, MulOpposite.op_add] }
  exact opConj.comp (corrDiffPullback hF hex)

/-- **Characteristic-zero faithfulness on `RegularDiff k F`** for algebraically closed `k`:
`corrDiffPullbackOfIsAlgClosed hF hex` is injective. -/
theorem corrDiffPullbackOfIsAlgClosed_injective {k : Type u} {F : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    Function.Injective (corrDiffPullbackOfIsAlgClosed hF hex) := by
  intro x y hxy
  apply corrDiffPullback_injective hF hex
  apply MulOpposite.unop_injective
  have h1 := congrArg MulOpposite.unop hxy
  let φ := regularDiffEquivGeomOfIsAlgClosed hF hex
  apply LinearMap.ext; intro η
  have h2 := congrArg (fun f : Module.End k (RegularDiff k F) ↦ φ (f (φ.symm η))) h1
  simpa [corrDiffPullbackOfIsAlgClosed, φ] using h2

end CorrZeroAction

end PaperLib.GaloisRepresentation.ModularNewform.CorrDifferentialFaithful
