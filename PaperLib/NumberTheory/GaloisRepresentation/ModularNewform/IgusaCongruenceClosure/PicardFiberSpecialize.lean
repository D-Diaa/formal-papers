/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure.PicardReductionInjective
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeModel
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.UnramifiedFrobenius
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable

/-!
# Kummer–Vandermonde Fiber Splitting, Residue-Fiber Eichler–Shimura Operators, and Hecke Transpose

For algebraic function fields and the modular curves `X₁(L)` (`L ≥ 5`, good prime `ℓ ∤ L`), this
module provides the geometric correspondence infrastructure underlying the Picard-side
Eichler–Shimura congruence strictly under standard Lean axioms:

1. **Kummer–Vandermonde fiber specialization** (`exists_kummer_vandermonde_fiber`): outside a
   finite bad locus `S` of places of `F/Ω` (`Ω` algebraically closed of characteristic zero),
   a finite separable function-field embedding `F →ₐ[Ω] E` splits completely into `[E : F]`
   unramified places whose evaluations of any finite family `ys ⊆ E` are the roots of the
   specialized characteristic polynomial.
2. **Direct residue-fiber Eichler–Shimura divisor operators** (`divisor_eq_sum_ptDiff`,
   `y1EsDivEnd`, `y1EsDivEnd_ofPoint`, `y1EsDivEnd_class`, `y1DiamondPicEnd_comm_y1VerPicEnd`,
   `y1DiamondPicEnd_comm_y1FrobPicEnd`): explicit point-divisor formula for
   `y1VerPicEnd + y1FrobPicEnd ∘ ⟨u⟩` directly on `Pic⁰(Y₁(L)_{k_Q})` and commutation of diamond
   automorphisms with `y1VerPicEnd` and `y1FrobPicEnd`.
3. **Ring-equivalence correspondence equivariance and analytic Hecke transpose**
   (`classGroupEquivOfRingEquiv_spanPicZeroEnd`, `spanPicZeroEnd_transpose_of_dual_involution`,
   `analyticHeckeDual_span_eq`): commutation of semilinear field automorphisms with
   `spanPicZeroEnd`, and the complex modular-curve transpose identity
   `span(heckeComap₂, heckeComap₁) = ⟨ℓ⟩ ∘ span(heckeComap₁, heckeComap₂)`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the
  Mathematical Society of Japan **11**, Princeton University Press (1971), Ch. 7.
* J.-I. Igusa, *Kroneckerian model of fields of elliptic modular functions*, Amer. J. Math. **81**
  (1959), 561–577.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Ch. 3.
-/

public noncomputable section

open CongruenceSubgroup IsLocalRing PaperLib.GaloisRepresentation.ModularNewform
open AnalyticHeckeSpan CastelnuovoCorrespondence ConstantExtensionPlaces CorrSpanFunctoriality
  EichlerShimuraCongruence ModularCurveHecke ModularCurveModel ModularCurveReduction
  ModularDivisorReduction ModularInertiaTriviality ModularPicardReduction RationalHeckeBase
  RationalHeckeModel SpanDivisorAction
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix MatrixGroups NumberField Pointwise Polynomial UpperHalfPlane
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction

namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure

/-! ### 1. Kummer–Vandermonde Fiber Splitting -/

section KummerVandermondeFiber
private theorem vandermonde_charpoly_eq_prod {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (r lam : Fin n → K) (hr : Function.Injective r)
    (hmul : ∀ k j : Fin n, lam k * r k ^ (j : ℕ) = ∑ i : Fin n, r k ^ (i : ℕ) * M i j) :
    M.charpoly = ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k)) := by
  have hmat : Matrix.diagonal lam * Matrix.vandermonde r = Matrix.vandermonde r * M := by
    ext k j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply]
    exact hmul k j
  exact (Matrix.charpoly_eq_of_mul_eq_mul (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
    hmat).symm.trans (Matrix.charpoly_diagonal lam)
private def ringEquivFieldRangeLocal {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (emb : F →ₐ[k] E) : F ≃+* emb.fieldRange :=
  RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨emb x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one emb)
       map_mul' := fun x y ↦ Subtype.ext (map_mul emb x y)
       map_zero' := Subtype.ext (map_zero emb)
       map_add' := fun x y ↦ Subtype.ext (map_add emb x y) } : F →+* emb.fieldRange)
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
private theorem placeEquiv_val {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (P : Place k F₁) (x : F₂) :
    (placeEquivOfAlgEquiv e P).valuation x = P.valuation (e.symm x) :=
  Place.valuation_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun _ ↦ by simp) P x
private theorem degree_domCongr_placeEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (D : Divisor k F₁) :
    Divisor.degree (Finsupp.domCongr (placeEquivOfAlgEquiv e) D) = Divisor.degree D :=
  Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun _ ↦ by simp) D
private theorem finrank_fieldRange_eq_local {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (emb : F →ₐ[k] E) [Algebra F E] [FiniteDimensional F E]
    (hAlg : algebraMap F E = emb.toRingHom) :
    Module.finrank emb.fieldRange E = Module.finrank F E := by
  let e := ringEquivFieldRangeLocal emb
  let b := Module.finBasis F E
  have hli : LinearIndependent emb.fieldRange b := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ i, e.symm (g i) • b i = 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hg
      rw [Algebra.smul_def, Algebra.smul_def, hAlg]
      exact congrArg (· * b i) (congrArg Subtype.val (e.apply_symm_apply (g i)))
    intro i; apply e.symm.injective; rw [map_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i
  have hsp : Submodule.span emb.fieldRange (Set.range b) = ⊤ := by
    rw [eq_top_iff]; intro z _
    rw [← b.sum_repr z]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm : b.repr z i • b i = e (b.repr z i) • b i := by
      rw [Algebra.smul_def, Algebra.smul_def, hAlg]; rfl
    rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)).trans (Fintype.card_fin _)
/-- **Kummer–Vandermonde fiber splitting**: for a finite embedding `emb : F →ₐ[Ω] E` of algebraic
function fields over an algebraically closed field `Ω` of characteristic zero and a finite set
`ys ⊆ E`, outside a finite bad locus `S` of places of `F/Ω` the fiber over `v` consists of
`[E : F]` unramified places of `E`, each element `y ∈ ys` is integral at every fiber place, and
evaluating the coefficients of the characteristic polynomial of `mulLeft F y` at `v` yields the
product `∏ R ∈ fib, (X - y(R))`. -/
theorem exists_kummer_vandermonde_fiber {Ω F E : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E]
    (hF : IsFunctionField Ω F) (hE : IsFunctionField Ω E) (emb : F →ₐ[Ω] E)
    [FiniteDimensional emb.fieldRange E] [Algebra F E] [FiniteDimensional F E]
    (hAlg : algebraMap F E = emb.toRingHom) (ys : Finset E) :
    ∃ S : Finset (Place Ω F), ∀ v : Place Ω F, v ∉ S →
      let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω emb.fieldRange
        (placeEquivOfAlgEquiv (AlgEquiv.ofInjectiveField emb) v)).toFinset
      fib.card = Module.finrank emb.fieldRange E ∧
      (∀ R ∈ fib, Place.ramificationIdx emb.fieldRange R = 1) ∧
      ∀ y ∈ ys,
        ∃ (hyR : ∀ R ∈ fib, y ∈ R.integers)
          (hχv : ∀ k, (LinearMap.mulLeft F y).charpoly.coeff k ∈ v.integers),
          (∑ k ∈ Finset.range ((LinearMap.mulLeft F y).charpoly.natDegree + 1),
              Polynomial.C (placeEval hF v ⟨(LinearMap.mulLeft F y).charpoly.coeff k, hχv k⟩) *
                Polynomial.X ^ k) =
            ∏ R ∈ fib.attach,
              (Polynomial.X - Polynomial.C (placeEval hE R.1 ⟨y, hyR R.1 R.2⟩)) := by
  let e₁ : F ≃ₐ[Ω] emb.fieldRange := AlgEquiv.ofInjectiveField emb
  let eq₁ := placeEquivOfAlgEquiv e₁
  classical
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  have _ : Algebra.IsSeparable F E :=
    (Algebra.IsAlgebraic.of_finite F E).isSeparable_of_perfectField
  have _ : Algebra.IsSeparable emb.fieldRange E :=
    have _ : CharZero emb.fieldRange := charZero_of_injective_algebraMap (algebraMap Ω _).injective
    (Algebra.IsAlgebraic.of_finite emb.fieldRange E).isSeparable_of_perfectField
  obtain ⟨z, hz_gen⟩ := Field.exists_primitive_element F E
  let pb : PowerBasis F F⟮z⟯ :=
    IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral z)
  let pbE : PowerBasis F E :=
    pb.map ((IntermediateField.equivOfEq hz_gen).trans IntermediateField.topEquiv)
  have hpb_gen : pbE.gen = z := by simp [pbE, pb]
  let d := pbE.dim
  have hd_eq : d = Module.finrank emb.fieldRange E :=
    pbE.finrank.symm.trans (finrank_fieldRange_eq_local emb hAlg).symm
  let μ : F[X] := minpoly F z
  obtain ⟨u, w, huw⟩ : IsCoprime μ (Polynomial.derivative μ) := Algebra.IsSeparable.isSeparable F z
  let poleSet (f : F) : Finset (Place Ω F) :=
    if h0 : f = 0 then ∅ else (Divisor.principal hF (Units.mk0 f h0)).support
  have hmem_of_not_pole (v : Place Ω F) (f : F) (hf : v ∉ poleSet f) : f ∈ v.integers := by
    by_cases h0 : f = 0
    · subst h0; exact v.integers.zero_mem
    · rw [Place.mem_integers_iff_ord_nonneg]
      have hord0 : v.ord f = 0 := by
        by_contra hne; apply hf
        simp only [poleSet, h0, ↓reduceDIte, Finsupp.mem_support_iff]
        change WeilDivisor.coeff (Divisor.principal hF (Units.mk0 f h0)) v ≠ 0
        rw [Divisor.coeff_principal]; exact hne
      omega
  let coeffsOf (p : F[X]) : Finset F := (Finset.range (p.natDegree + 1)).image p.coeff
  let matEntries (y : E) : Finset F :=
    Finset.univ.biUnion fun i : Fin d ↦ Finset.univ.image fun j : Fin d ↦
      LinearMap.toMatrix pbE.basis pbE.basis (LinearMap.mulLeft F y) i j
  let allFuncs : Finset F := coeffsOf μ ∪ coeffsOf u ∪ coeffsOf w ∪ ys.biUnion matEntries
  let S : Finset (Place Ω F) := allFuncs.biUnion poleSet
  refine ⟨S, fun v hv ↦ ?_⟩
  have hmem_all : ∀ f ∈ allFuncs, f ∈ v.integers := fun f hf ↦
    hmem_of_not_pole v f fun hmem ↦ hv (Finset.mem_biUnion.mpr ⟨f, hf, hmem⟩)
  have hlift_poly (p : F[X]) (hp : coeffsOf p ⊆ allFuncs) :
      ∃ pI : v.integers[X], pI.map (algebraMap v.integers F) = p := by
    let pI : v.integers[X] := ∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (if hk : k ∈ Finset.range (p.natDegree + 1) then
        ⟨p.coeff k, hmem_all _ (hp (Finset.mem_image_of_mem _ hk))⟩ else 0) * Polynomial.X ^ k
    refine ⟨pI, ?_⟩
    ext k; simp only [pI, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    change (Polynomial.lcoeff F k) _ = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
        simp [hjk], Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := Finset.mem_range.not.mp hk; omega)]
  obtain ⟨μI, hμI⟩ := hlift_poly μ (fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  obtain ⟨uI, huI⟩ := hlift_poly u (fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  obtain ⟨wI, hwI⟩ := hlift_poly w (fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hbezI : uI * μI + wI * Polynomial.derivative μI = 1 := by
    apply Polynomial.map_injective (algebraMap v.integers F) Subtype.val_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      ← Polynomial.derivative_map, hμI, huI, hwI, huw]
  have hμI_sep : (μI.map (IsLocalRing.residue v.integers)).Separable := by
    refine ⟨uI.map (IsLocalRing.residue v.integers), wI.map (IsLocalRing.residue v.integers), ?_⟩
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hbezI, Polynomial.map_one]
  let P₁ : Place Ω emb.fieldRange := eq₁ v
  have hF₁ : IsFunctionField Ω emb.fieldRange := hE.of_isAlgebraic_top
  let eInt : v.integers ≃ₐ[Ω] P₁.integers :=
    { toFun := fun x ↦ ⟨e₁ x.1, by
        rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply]
        exact v.mem_integers_iff.mp x.2⟩
      invFun := fun x ↦ ⟨e₁.symm x.1, by
        have h1 := P₁.mem_integers_iff.mp x.2
        rw [placeEquiv_val] at h1; exact v.mem_integers_iff.mpr h1⟩
      left_inv := fun x ↦ Subtype.ext (e₁.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e₁.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e₁ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e₁ _ _)
      commutes' := fun c ↦ Subtype.ext (e₁.commutes c) }
  let μ₁ : P₁.integers[X] := μI.map eInt.toRingHom
  have hμ₁_min : μ₁.map (algebraMap P₁.integers emb.fieldRange) = minpoly emb.fieldRange z := by
    have hmin_eq : (minpoly F z).map e₁.toRingHom = minpoly emb.fieldRange z := by
      refine minpoly.unique' emb.fieldRange z
        ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) z)).map e₁.toRingHom) ?_ ?_
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap emb.fieldRange E).comp e₁.toRingHom = algebraMap F E := by
          ext x; rw [hAlg]; rfl
        rw [hcomp]; exact minpoly.aeval F z
      · intro q hq
        rw [or_iff_not_imp_left]
        intro hq0 hqz
        have hq' : Polynomial.aeval z (q.map e₁.symm.toRingHom) = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap F E).comp e₁.symm.toRingHom = algebraMap emb.fieldRange E := by
            ext x; rw [RingHom.comp_apply, hAlg]; exact congrArg Subtype.val (e₁.apply_symm_apply x)
          rw [hcomp]; exact hqz
        have hinjS : Function.Injective e₁.symm.toRingHom := e₁.symm.injective
        have hinj : Function.Injective e₁.toRingHom := e₁.injective
        have hle := Polynomial.degree_le_of_dvd (minpoly.dvd F z hq')
          ((Polynomial.map_ne_zero_iff hinjS).mpr hq0)
        rw [Polynomial.degree_map_eq_of_injective hinjS] at hle
        rw [Polynomial.degree_map_eq_of_injective hinj] at hq
        exact not_lt_of_ge hle hq
    rw [← hmin_eq]; change _ = μ.map e₁.toRingHom
    rw [← hμI]; dsimp only [μ₁]; rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun f ↦ μI.map f) (RingHom.ext fun _ ↦ rfl)
  have hμ₁_sep : (μ₁.map (IsLocalRing.residue P₁.integers)).Separable := by
    have _ : IsLocalHom eInt.toRingEquiv.toRingHom :=
      ⟨fun a ha ↦ by simpa [eInt.symm_apply_apply] using ha.map eInt.symm.toRingHom⟩
    let eRes : IsLocalRing.ResidueField v.integers ≃+* IsLocalRing.ResidueField P₁.integers :=
      IsLocalRing.ResidueField.mapEquiv eInt.toRingEquiv
    have hcomp : (IsLocalRing.residue P₁.integers).comp eInt.toRingHom =
        eRes.toRingHom.comp (IsLocalRing.residue v.integers) :=
      RingHom.ext fun x ↦ (IsLocalRing.ResidueField.map_residue eInt.toRingHom x).symm
    change ((μI.map eInt.toRingHom).map (IsLocalRing.residue P₁.integers)).Separable
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    exact hμI_sep.map
  have hdegP₁ : P₁.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P₁ hF₁
  have hμ₁_deg : μ₁.natDegree = d := by
    have hμm : (μI.map (algebraMap v.integers F)).Monic := by
      rw [hμI]; exact minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) z)
    have hμIm : μI.Monic := Polynomial.monic_of_injective Subtype.val_injective hμm
    calc μ₁.natDegree = μI.natDegree :=
        Polynomial.natDegree_map_eq_of_injective
          (eInt.injective : Function.Injective eInt.toRingHom) μI
      _ = (μI.map (algebraMap v.integers F)).natDegree :=
        (hμIm.natDegree_map (algebraMap v.integers F)).symm
      _ = (minpoly F z).natDegree := congrArg Polynomial.natDegree hμI
      _ = d := (IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral z)).symm
  have hμ₁_split : (μ₁.map (IsLocalRing.residue P₁.integers)).Splits := by
    let eRes := (P₁.residueFieldEquivOfDegreeEqOne hdegP₁).toRingEquiv
    have hsp := (IsAlgClosed.splits
      ((μ₁.map (IsLocalRing.residue P₁.integers)).map eRes.symm.toRingHom)).map eRes.toRingHom
    have hinv : ((μ₁.map (IsLocalRing.residue P₁.integers)).map eRes.symm.toRingHom).map
        eRes.toRingHom = μ₁.map (IsLocalRing.residue P₁.integers) := by
      ext n; simp [Polynomial.coeff_map]
    rwa [hinv] at hsp
  obtain ⟨roots_s, hroots_card, hroots_ex⟩ :=
    Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one (k' := Ω) (F' := E)
      hF₁ P₁ hdegP₁ z hμ₁_min hμ₁_sep hμ₁_split
  have hd_pos : 0 < d := by rw [hd_eq]; exact Module.finrank_pos
  have _ : Nonempty (Place Ω E) := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < roots_s.card)
    exact ⟨(hroots_ex a₀ ha₀).choose⟩
  let fib := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω emb.fieldRange P₁).toFinset
  have hfib_iff : ∀ R : Place Ω E, R ∈ fib ↔ R.restrict Ω emb.fieldRange = P₁ := fun R ↦ by
    simp [fib]
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
    (k := Ω) (k' := Ω) (F := emb.fieldRange) (F' := E) P₁ hfib_iff
  have hrel1 : ∀ R ∈ fib, Place.relativeDegree Ω emb.fieldRange R = 1 := fun R _ ↦
    CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hF₁ hE R
  have hchoose_inj : Set.InjOn (fun a : Ω ↦ if ha : a ∈ roots_s then (hroots_ex a ha).choose else
      Classical.arbitrary _) (roots_s : Set Ω) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe] at ha₁ ha₂
    simp only [ha₁, ha₂, ↓reduceDIte] at heq
    let R := (hroots_ex a₁ ha₁).choose
    have h1 : R.valuation (z - algebraMap Ω E a₁) < 1 := (hroots_ex a₁ ha₁).choose_spec.2
    have h2 : R.valuation (z - algebraMap Ω E a₂) < 1 := by
      dsimp only [R]; rw [heq]; exact (hroots_ex a₂ ha₂).choose_spec.2
    by_contra hne
    have htriv := R.isTrivialOn.eq_one (a₂ - a₁) (sub_ne_zero.mpr (Ne.symm hne))
    have hsub : algebraMap Ω E (a₂ - a₁) = (z - algebraMap Ω E a₁) - (z - algebraMap Ω E a₂) := by
      rw [map_sub]; ring
    rw [hsub] at htriv
    exact (Valuation.map_sub_lt _ h1 h2).ne htriv
  have hcard_le : d ≤ fib.card := by
    rw [← hμ₁_deg, ← hroots_card]
    have hsub : roots_s.image (fun a ↦ if ha : a ∈ roots_s then (hroots_ex a ha).choose else
        Classical.arbitrary _) ⊆ fib := by
      intro R hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hR
      simp only [ha, ↓reduceDIte]
      exact (hfib_iff _).mpr (hroots_ex a ha).choose_spec.1
    calc roots_s.card = (roots_s.image _).card := (Finset.card_image_of_injOn hchoose_inj).symm
      _ ≤ fib.card := Finset.card_le_card hsub
  have hram_ge : ∀ R ∈ fib, 1 ≤ Place.ramificationIdx emb.fieldRange R := fun R _ ↦
    Place.ramificationIdx_pos emb.fieldRange R
  have hsum_ge : fib.card ≤ ∑ R ∈ fib, Place.ramificationIdx emb.fieldRange R *
      Place.relativeDegree Ω emb.fieldRange R := by
    calc fib.card = ∑ _R ∈ fib, 1 := by simp
      _ ≤ ∑ R ∈ fib, Place.ramificationIdx emb.fieldRange R *
            Place.relativeDegree Ω emb.fieldRange R := Finset.sum_le_sum fun R hR ↦ by
          rw [hrel1 R hR, _root_.mul_one]; exact hram_ge R hR
  have hfib_card : fib.card = d := le_antisymm (by omega) hcard_le
  have hram1 : ∀ R ∈ fib, Place.ramificationIdx emb.fieldRange R = 1 := fun R hR ↦ by
    by_contra hne
    have hgt : 2 ≤ Place.ramificationIdx emb.fieldRange R := by have := hram_ge R hR; omega
    have hsum_gt : fib.card < ∑ Q' ∈ fib, Place.ramificationIdx emb.fieldRange Q' *
        Place.relativeDegree Ω emb.fieldRange Q' := by
      rw [← Finset.add_sum_erase _ _ hR, hrel1 R hR, _root_.mul_one]
      have hrest : (fib.erase R).card ≤ ∑ Q' ∈ fib.erase R,
          Place.ramificationIdx emb.fieldRange Q' * Place.relativeDegree Ω emb.fieldRange Q' := by
        calc (fib.erase R).card = ∑ _Q' ∈ fib.erase R, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun Q' hQ' ↦ by
            rw [hrel1 Q' (Finset.mem_of_mem_erase hQ'), _root_.mul_one]
            exact hram_ge Q' (Finset.mem_of_mem_erase hQ')
      rw [Finset.card_erase_of_mem hR] at hrest; omega
    omega
  have hz_int : ∀ R ∈ fib, z ∈ R.integers := fun R hR ↦ by
    have hR_res : R.restrict Ω emb.fieldRange = P₁ := (hfib_iff R).mp hR
    have hμ_mon : μ₁.Monic := Polynomial.monic_of_injective Subtype.val_injective
      (hμ₁_min ▸ minpoly.monic (Algebra.IsIntegral.isIntegral z))
    let inc : P₁.integers →+* R.integers :=
      { toFun := fun x ↦ ⟨algebraMap emb.fieldRange E x.1, by
          rw [← Place.mem_integers_restrict_iff (k := Ω) (F := emb.fieldRange), hR_res]
          exact x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hint : IsIntegral R.integers z := by
      refine ⟨μ₁.map inc, hμ_mon.map inc, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap R.integers E).comp inc =
          (algebraMap emb.fieldRange E).comp (algebraMap P₁.integers emb.fieldRange) := rfl
      rw [hcomp, ← Polynomial.eval₂_map, hμ₁_min]
      exact minpoly.aeval emb.fieldRange z
    exact (IsIntegrallyClosed.isIntegral_iff.mp hint).elim fun r hr ↦ hr ▸ r.2
  have hfib_eq_img : fib = roots_s.image (fun a ↦ if ha : a ∈ roots_s then (hroots_ex a ha).choose
      else Classical.arbitrary _) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro R hR; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hR
      simp only [ha, ↓reduceDIte]; exact (hfib_iff _).mpr (hroots_ex a ha).choose_spec.1
    · rw [Finset.card_image_of_injOn hchoose_inj, hroots_card, hμ₁_deg, hfib_card]
  have hz_eval_inj : ∀ (R₁ : Place Ω E) (hR₁ : R₁ ∈ fib) (R₂ : Place Ω E) (hR₂ : R₂ ∈ fib),
      placeEval hE R₁ ⟨z, hz_int R₁ hR₁⟩ = placeEval hE R₂ ⟨z, hz_int R₂ hR₂⟩ → R₁ = R₂ := by
    intro R₁ hR₁ R₂ hR₂ heq
    rw [hfib_eq_img] at hR₁ hR₂
    obtain ⟨a₁, ha₁, hR₁_eq⟩ := Finset.mem_image.mp hR₁
    obtain ⟨a₂, ha₂, hR₂_eq⟩ := Finset.mem_image.mp hR₂
    simp only [ha₁, ↓reduceDIte] at hR₁_eq; simp only [ha₂, ↓reduceDIte] at hR₂_eq
    subst hR₁_eq hR₂_eq
    have hval (a : Ω) (ha : a ∈ roots_s) (hzR : z ∈ (hroots_ex a ha).choose.integers) :
        placeEval hE (hroots_ex a ha).choose ⟨z, hzR⟩ = a := by
      have hlt := (hroots_ex a ha).choose_spec.2
      have h0 := (placeEval_eq_zero_iff hE (hroots_ex a ha).choose
        (⟨z, hzR⟩ - algebraMap Ω _ a)).mpr
          ((hroots_ex a ha).choose.mem_maximalIdeal_iff_valuation_lt_one.mpr (by simpa using hlt))
      rw [map_sub, AlgHom.commutes] at h0; exact sub_eq_zero.mp h0
    have ha_eq : a₁ = a₂ := (hval a₁ ha₁ _).symm.trans (heq.trans (hval a₂ ha₂ _))
    subst ha_eq; rfl
  refine ⟨hfib_card.trans hd_eq, hram1, fun y hy ↦ ?_⟩
  let M : Matrix (Fin d) (Fin d) F := LinearMap.toMatrix pbE.basis pbE.basis (LinearMap.mulLeft F y)
  have hM_mem : ∀ i j : Fin d, M i j ∈ v.integers := fun i j ↦
    hmem_all (M i j) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy,
      Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩))
  let MI : Matrix (Fin d) (Fin d) v.integers := Matrix.of fun i j ↦ ⟨M i j, hM_mem i j⟩
  have hM_eq : M = MI.map (algebraMap v.integers F) := by ext i j; rfl
  have hχ_eq : (LinearMap.mulLeft F y).charpoly = MI.charpoly.map (algebraMap v.integers F) := by
    rw [← LinearMap.charpoly_toMatrix _ pbE.basis]
    change M.charpoly = _; rw [hM_eq, Matrix.charpoly_map]
  have hχv : ∀ k, (LinearMap.mulLeft F y).charpoly.coeff k ∈ v.integers := fun k ↦ by
    rw [hχ_eq, Polynomial.coeff_map]; exact (MI.charpoly.coeff k).2
  have hy_comb (j : Fin d) : y * z ^ (j : ℕ) = ∑ i : Fin d, emb (M i j) * z ^ (i : ℕ) := by
    have h1 := pbE.basis.sum_repr (y * pbE.basis j)
    have hpbj : ∀ k : Fin d, pbE.basis k = z ^ (k : ℕ) := fun k ↦ by
      rw [pbE.basis_eq_pow, hpb_gen]
    rw [hpbj j] at h1
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpbj i, Algebra.smul_def, hAlg]
    simp only [M, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hpbj]; rfl
  have hι_mem (R : Place Ω E) (hR : R ∈ fib) (f : F) (hf : f ∈ v.integers) :
      emb f ∈ R.integers := by
    have hR_res : R.restrict Ω emb.fieldRange = P₁ := (hfib_iff R).mp hR
    have h1 : e₁ f ∈ P₁.integers := by
      rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply]
      exact v.mem_integers_iff.mp hf
    have h2 : algebraMap emb.fieldRange E (e₁ f) ∈ R.integers := by
      rwa [← Place.mem_integers_restrict_iff (k := Ω) (F := emb.fieldRange), hR_res]
    exact h2
  have hι_eval (R : Place Ω E) (hR : R ∈ fib) (f : F) (hf : f ∈ v.integers) :
      placeEval hE R ⟨emb f, hι_mem R hR f hf⟩ = placeEval hF v ⟨f, hf⟩ := by
    let c := placeEval hF v ⟨f, hf⟩
    have hlt_v : v.valuation (f - algebraMap Ω F c) < 1 := by
      have hm := (placeEval_eq_zero_iff hF v (⟨f, hf⟩ - algebraMap Ω v.integers c)).mp (by
        rw [map_sub, AlgHom.commutes]; exact sub_self c)
      simpa using v.mem_maximalIdeal_iff_valuation_lt_one.mp hm
    have hlt_R : R.valuation (emb f - algebraMap Ω E c) < 1 := by
      have hR_res : R.restrict Ω emb.fieldRange = P₁ := (hfib_iff R).mp hR
      have hsub : emb f - algebraMap Ω E c =
          algebraMap emb.fieldRange E (e₁ (f - algebraMap Ω F c)) := by
        rw [map_sub, AlgEquiv.commutes, map_sub, IsScalarTower.algebraMap_apply Ω emb.fieldRange E]
        rfl
      rw [hsub, Place.valuation_algebraMap_restrict Ω emb.fieldRange R, hram1 R hR, pow_one,
        hR_res, placeEquiv_val, AlgEquiv.symm_apply_apply]
      exact hlt_v
    have h0 := (placeEval_eq_zero_iff hE R
      (⟨emb f, hι_mem R hR f hf⟩ - algebraMap Ω R.integers c)).mpr
        (R.mem_maximalIdeal_iff_valuation_lt_one.mpr (by simpa using hlt_R))
    rw [map_sub, AlgHom.commutes] at h0; exact sub_eq_zero.mp h0
  have hyR : ∀ R ∈ fib, y ∈ R.integers := fun R hR ↦ by
    have h0 := hy_comb ⟨0, hd_pos⟩
    simp only [pow_zero, _root_.mul_one] at h0
    rw [h0]; exact sum_mem fun i _ ↦ mul_mem (hι_mem R hR _ (hM_mem i _))
      (pow_mem (hz_int R hR) _)
  refine ⟨hyR, hχv, ?_⟩
  let efib : Fin d ≃ fib := (Fintype.equivFinOfCardEq (by simp [hfib_card])).symm
  let r : Fin d → Ω := fun k ↦ placeEval hE (efib k).1 ⟨z, hz_int (efib k).1 (efib k).2⟩
  let lam : Fin d → Ω := fun k ↦ placeEval hE (efib k).1 ⟨y, hyR (efib k).1 (efib k).2⟩
  have hr_inj : Function.Injective r := fun k₁ k₂ h ↦
    efib.injective (Subtype.ext (hz_eval_inj _ (efib k₁).2 _ (efib k₂).2 h))
  have hmul : ∀ k j : Fin d, lam k * r k ^ (j : ℕ) =
      ∑ i : Fin d, r k ^ (i : ℕ) * placeEval hF v (MI i j) := fun k j ↦ by
    let R := (efib k).1; have hR := (efib k).2
    have h1 : (⟨y, hyR R hR⟩ * ⟨z, hz_int R hR⟩ ^ (j : ℕ) : R.integers) =
        ∑ i : Fin d, ⟨emb (M i j), hι_mem R hR _ (hM_mem i j)⟩ * ⟨z, hz_int R hR⟩ ^ (i : ℕ) :=
      Subtype.ext (by simpa using hy_comb j)
    have h2 := congrArg (placeEval hE R) h1
    rw [map_mul, map_pow, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_mul, map_pow, hι_eval R hR _ (hM_mem i j), mul_comm]; rfl
  have hchar_v := vandermonde_charpoly_eq_prod (MI.map (placeEval hF v).toRingHom) r lam hr_inj hmul
  rw [Matrix.charpoly_map] at hchar_v
  have hlhs : ∑ k ∈ Finset.range ((LinearMap.mulLeft F y).charpoly.natDegree + 1),
      Polynomial.C (placeEval hF v ⟨(LinearMap.mulLeft F y).charpoly.coeff k, hχv k⟩) *
        Polynomial.X ^ k = MI.charpoly.map (placeEval hF v).toRingHom := by
    have hdeg : (LinearMap.mulLeft F y).charpoly.natDegree = MI.charpoly.natDegree := by
      rw [hχ_eq, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
    rw [hdeg]; ext k; change (Polynomial.lcoeff Ω k) _ = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_map]
    by_cases hk : k < MI.charpoly.natDegree + 1
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
      simp only [↓reduceIte, _root_.mul_one]; change placeEval hF v _ = placeEval hF v _
      congr 1; apply Subtype.ext
      change (LinearMap.mulLeft F y).charpoly.coeff k =
        (algebraMap v.integers F) (MI.charpoly.coeff k)
      rw [hχ_eq, Polynomial.coeff_map]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [hjk], Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  rw [hlhs, hchar_v]
  exact Fintype.prod_equiv efib _ (fun R : fib ↦ Polynomial.X -
    Polynomial.C (placeEval hE R.1 ⟨y, hyR R.1 R.2⟩)) (fun _ ↦ rfl)
end KummerVandermondeFiber
/-! ### 2. Direct Residue-Fiber Eichler–Shimura Divisor Operators -/
section ResidueFiberEichlerShimura

/-- Decomposition of a degree-zero divisor over an algebraically closed constant field into a sum
of point differences `[w - w₀]`, both as divisors and as classes in `Pic⁰(F)`. -/
theorem divisor_eq_sum_ptDiff {K F : Type*} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (D : Divisor K F) (hD : Divisor.degree D = 0)
    (w₀ : Place K F) :
    D = ∑ w ∈ D.support, D w • (WeilDivisor.ofPoint w - WeilDivisor.ofPoint w₀) ∧
    (⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Divisor.degreeClass hF).ker) =
      ∑ w ∈ D.support, D w • ptDiff hF w w₀ := by
  have hD_decomp : D = ∑ w ∈ D.support, D w • WeilDivisor.ofPoint w :=
    (Finsupp.sum_single D).symm.trans <|
      Finset.sum_congr rfl fun w _ ↦ WeilDivisor.single_eq_zsmul_ofPoint w (D w)
  have hsum0 : ∑ w ∈ D.support, D w = 0 := by
    have hdeg := congrArg Divisor.degree hD_decomp
    rw [hD, map_sum] at hdeg
    have h1 : ∑ w ∈ D.support, Divisor.degree (D w • WeilDivisor.ofPoint w) =
        ∑ w ∈ D.support, D w := Finset.sum_congr rfl fun w _ ↦ by
      simp [Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField w hF]
    exact h1.symm.trans hdeg.symm
  have hD_eq : D = ∑ w ∈ D.support, D w • (WeilDivisor.ofPoint w - WeilDivisor.ofPoint w₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
    exact hD_decomp
  refine ⟨hD_eq, ?_⟩
  apply Subtype.ext
  change (Place.orderSystem hF).divisorClass D = _
  conv_lhs => rw [hD_eq]
  rw [← AddSubgroup.coe_subtype, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ by
    rw [AddSubgroup.coe_subtype, AddSubgroup.coe_zsmul, map_zsmul, coe_ptDiff]

/-- Explicit divisor-level Eichler–Shimura operator on `Y₁(L)_{k_Q}` for `u : (ZMod L)ˣ`, sending a
place `w` to `[y1FrobPlace w] + ℓ • [y1FrobPlace⁻¹ (⟨u⟩ w)]`, matching
`y1VerPicEnd + y1FrobPicEnd ∘ ⟨u⟩` on `Pic⁰(Y₁(L)_{k_Q})`. -/
def y1EsDivEnd (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)] (u : (ZMod L)ˣ) :
    Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) →+
      Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) :=
  Finsupp.liftAddHom fun w ↦
    zmultiplesHom _
      (WeilDivisor.ofPoint (y1FrobPlace L ℓ h4 Q w) +
        (ℓ : ℤ) • WeilDivisor.ofPoint ((y1FrobPlace L ℓ h4 Q).symm
          (placeEquivOfAlgEquiv (localDiamondFuncAut (ResidueFieldAt Q) L h4 u) w)))

/-- Point-divisor formula for `y1EsDivEnd`. -/
theorem y1EsDivEnd_ofPoint (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)] (u : (ZMod L)ˣ)
    (w : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    y1EsDivEnd L ℓ h4 Q u (WeilDivisor.ofPoint w) =
      WeilDivisor.ofPoint (y1FrobPlace L ℓ h4 Q w) +
        (ℓ : ℤ) • WeilDivisor.ofPoint ((y1FrobPlace L ℓ h4 Q).symm
          (placeEquivOfAlgEquiv (localDiamondFuncAut (ResidueFieldAt Q) L h4 u) w)) := by
  rw [← one_zsmul (WeilDivisor.ofPoint w), ← WeilDivisor.single_eq_zsmul_ofPoint, y1EsDivEnd,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

private theorem algEquiv_picZero_eq_span {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (e : F ≃ₐ[k] F) :
    let _ := finiteDimensional_algEquiv_fieldRange e
    let _ := finiteDimensional_id_fieldRange k F
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF e).toAddMonoidHom =
      spanPicZeroEnd hF hF e.toAlgHom (AlgHom.id k F) := by
  intro _ _
  rw [spanPicZeroEnd_eq_comp, algHomNormPicZero_id, algHomConormPicZero_algEquiv,
    AddMonoidHom.id_comp]

private theorem degreeZeroClassGroupEquivOfAlgEquiv_divisorClass_algClosed_local {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (e : F ≃ₐ[k] F) (D : Divisor k F) (hD : Divisor.degree D = 0) :
    (degreeZeroClassGroupEquivOfAlgEquiv hF hF e
        ⟨(Place.orderSystem hF).divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩).1 =
      (Place.orderSystem hF).divisorClass (Finsupp.domCongr (placeEquivOfAlgEquiv e) D) := by
  classical
  let _ := finiteDimensional_algEquiv_fieldRange e
  let _ := finiteDimensional_id_fieldRange k F
  have hspan := congrArg (fun f : AddMonoid.End _ ↦ (f ⟨(Place.orderSystem hF).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩).1)
    (algEquiv_picZero_eq_span hF e)
  refine hspan.trans ((spanPicZeroEnd_divisorClass hF hF e.toAlgHom (AlgHom.id k F) D hD).trans ?_)
  congr 1
  refine Finsupp.induction_linear D (by simp) (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
    fun P a ↦ ?_
  rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, WeilDivisor.domCongr_ofPoint]
  congr 1
  rw [spanDivEnd_ofPoint_of_isAlgClosed hF e.toAlgHom (AlgHom.id k F) P]
  let ee : F ≃ₐ[k] e.toAlgHom.fieldRange := AlgEquiv.ofInjectiveField e.toAlgHom
  let eId : F ≃ₐ[k] (AlgHom.id k F).fieldRange := AlgEquiv.ofInjectiveField (AlgHom.id k F)
  have hres_id (R : Place k F) :
      (placeEquivOfAlgEquiv eId).symm (R.restrict k (AlgHom.id k F).fieldRange) = R :=
    Place.eq_of_integers_le fun _ hx ↦ by
      rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
        Place.mem_integers_restrict_iff] at hx
      exact hx
  have hfib : (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k e.toAlgHom.fieldRange
      (placeEquivOfAlgEquiv ee P)).toFinset = {placeEquivOfAlgEquiv e P} := by
    ext R; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro hR
      refine Place.eq_of_integers_le fun z hz ↦ ?_
      have h1 : ee (e.symm z) ∈ (R.restrict k e.toAlgHom.fieldRange).integers := by
        rw [Place.mem_integers_restrict_iff]
        change e (e.symm z) ∈ R.integers
        rwa [e.apply_symm_apply]
      rw [hR, Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply] at h1
      rwa [Place.mem_integers_iff, placeEquiv_val]
    · rintro rfl
      refine Place.eq_of_integers_le fun y hy ↦ ?_
      obtain ⟨x, rfl⟩ := ee.surjective y
      rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff] at hy
      change (placeEquivOfAlgEquiv e P).valuation (e x) ≤ 1 at hy
      rw [placeEquiv_val, e.symm_apply_apply] at hy
      rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply]
      exact hy
  have _ : Algebra.IsAlgebraic e.toAlgHom.fieldRange F := Algebra.IsAlgebraic.of_finite _ _
  have _ : IsPurelyInseparable e.toAlgHom.fieldRange F := isPurelyInseparable_algEquiv_fieldRange e
  have hfin1 : Module.finrank e.toAlgHom.fieldRange F = 1 := by
    let eL : e.toAlgHom.fieldRange ≃ₗ[e.toAlgHom.fieldRange] F :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, e.symm x, e.apply_symm_apply x⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (LinearEquiv.finrank_eq eL.symm).trans (Module.finrank_self _)
  have hram : Place.ramificationIdx e.toAlgHom.fieldRange (placeEquivOfAlgEquiv e P) = 1 := by
    have hmul := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      k e.toAlgHom.fieldRange hF.of_isAlgebraic_top (placeEquivOfAlgEquiv e P)
    rwa [CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hF.of_isAlgebraic_top hF _,
      mul_one, hfin1] at hmul
  rw [hfib, Finset.sum_singleton, hram, Nat.cast_one, one_zsmul, hres_id]

private theorem redPicZero_surjective_local (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    Function.Surjective (redPicZero L ℓ h4 hℓL Q hFΩ hFk) := by
  classical
  intro y
  obtain ⟨E, hE⟩ := (Place.orderSystem hFk).divisorClass_surjective y.1
  have hE_deg : Divisor.degree E = 0 := by
    have h0 := y.2; rwa [AddMonoidHom.mem_ker, ← hE, Divisor.degreeClass_divisorClass] at h0
  let liftPt (w : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :=
    (redPlace_surjective L ℓ h4 hℓL Q w).choose
  let D : Divisor (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L) :=
    ∑ w ∈ E.support, E w • WeilDivisor.ofPoint (liftPt w)
  have hredD : redDivisor L ℓ h4 hℓL Q D = E := by
    dsimp only [D]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans (Finsupp.sum_single E)
    rw [map_zsmul, redDivisor_ofPoint, (redPlace_surjective L ℓ h4 hℓL Q w).choose_spec,
      WeilDivisor.single_eq_zsmul_ofPoint]
  have hD_deg : Divisor.degree D = 0 := by
    rw [← degree_redDivisor L ℓ h4 hℓL Q D, hredD, hE_deg]
  refine ⟨⟨(Place.orderSystem hFΩ).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD_deg⟩, ?_⟩
  apply Subtype.ext
  exact (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk _).trans <|
    (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk D).trans <| by rw [hredD, hE]

private lemma end_comp_eq_nsmul_local {G : Type*} [AddCommGroup G]
    (f g : AddMonoid.End G) {n m : ℕ} (h : f * g = n • (1 : AddMonoid.End G)) (hnm : n = m)
    (y : G) : f (g y) = m • y := by
  subst hnm; refine (congrArg (fun φ : AddMonoid.End G ↦ φ y) h).trans ?_
  clear h f g; induction n with
  | zero => rfl
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + y) ih
private lemma addMonoidHom_eq_of_ofPoint_local {α β : Type*} (f g : WeilDivisor α →+ WeilDivisor β)
    (h : ∀ v, f (WeilDivisor.ofPoint v) = g (WeilDivisor.ofPoint v)) (D : WeilDivisor α) :
    f D = g D := by
  induction D using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single v _ => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, h v]
private lemma y1AlgClosureGaloisPlace_eq (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) := isDomain_y1CoordRing_algClosure L h4
    y1AlgClosureGaloisPlace L h4 σ =
      Place.equivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
        (galoisActionY1FunctionField_const L h4 σ) := by
  intro _
  refine Equiv.ext fun v ↦ Place.eq_of_integers_le fun z hz ↦ ?_
  rw [Place.mem_integers_iff, y1AlgClosureGaloisPlace_valuation L h4 σ v z] at hz
  rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]; exact hz
private lemma y1FrobPlace_eq (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    y1FrobPlace L ℓ h4 Q P =
      Place.equivOfRingEquiv (frobResidueFieldAtEquiv ℓ Q)
        (y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q))
        (y1FuncEquivOfRingEquiv_const L h4 (frobResidueFieldAtEquiv ℓ Q)) P := by
  refine Place.eq_of_integers_le fun z hz ↦ ?_
  rw [Place.mem_integers_iff, y1FrobPlace_valuation L ℓ h4 Q P z] at hz
  rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]; exact hz
section ResidueFiberOps
variable (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [hDomQ : IsDomain (Y1CoordRing ℚ L)]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
  [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
  (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
include hℓL hDomQ
/-- Explicit correspondence-span formula for `y1VerPicEnd` on `Pic⁰(Y₁(L)_{k_Q})`. -/
theorem y1VerPicEnd_eq_spanPicZeroEnd (y : (Divisor.degreeClass hFk).ker) :
    let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
      (Y1FunctionField (ResidueFieldAt Q) L)
    let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
    y1VerPicEnd L ℓ h4 Q hFk y =
      spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) y := by
  intro _ _
  let _ := isDomain_y1CoordRing_algClosure L h4
  let hFΩ := ModularJLine.isFunctionField_y1FunctionField_algClosure L h4
  refine (AlgebraicClosure.exists_isArithFrobAt_above_ratPrime hℓ.out Q).elim fun σ hσ ↦ ?_
  refine (redPicZero_surjective_local L ℓ h4 hℓL Q hFΩ hFk y).elim fun x hx ↦ ?_
  refine ((Place.orderSystem hFΩ).divisorClass_surjective x.1).elim fun D hD ↦ ?_
  have hredx : (redPicZero L ℓ h4 hℓL Q hFΩ hFk x).1 =
      (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D) :=
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk x).trans <|
      (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) hD.symm).trans
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk D)
  have hredD_deg : Divisor.degree (redDivisor L ℓ h4 hℓL Q D) = 0 :=
    (Divisor.degreeClass_divisorClass hFk _).symm.trans
      ((congrArg _ hredx.symm).trans (redPicZero L ℓ h4 hℓL Q hFΩ hFk x).2)
  have hdiv : redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ) D) =
      spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) (redDivisor L ℓ h4 hℓL Q D) :=
    addMonoidHom_eq_of_ofPoint_local
      ((redDivisor L ℓ h4 hℓL Q).comp
        (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ)).toAddMonoidHom)
      ((spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)).comp (redDivisor L ℓ h4 hℓL Q))
      (fun v ↦ (congrArg (redDivisor L ℓ h4 hℓL Q) (WeilDivisor.domCongr_ofPoint _ v)).trans <|
        (redDivisor_ofPoint L ℓ h4 hℓL Q _).trans <|
          (congrArg WeilDivisor.ofPoint <|
            (redPlace_y1AlgClosureGaloisPlace_of_isArithFrob L ℓ h4 hℓL Q hσ v).trans
              (y1FrobPlace_eq L ℓ h4 Q (redPlace L ℓ h4 hℓL Q v)).symm).trans <|
            (y1VerDivEnd_ofPoint L ℓ h4 Q hFk (redPlace L ℓ h4 hℓL Q v)).symm.trans <|
              congrArg (spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q))
                (redDivisor_ofPoint L ℓ h4 hℓL Q v).symm) D
  have hstep : y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) =
      spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)
        (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) := by
    refine (redPicZero_galoisAction_of_isArithFrob L ℓ h4 Q hℓL hFΩ hFk σ hσ x).symm.trans ?_
    apply Subtype.ext
    have h1 : (redPicZero L ℓ h4 hℓL Q hFΩ hFk
          (Multiplicative.toAdd (galoisActionPicZero L h4 hFΩ σ) x)).1 =
        (Place.orderSystem hFk).divisorClass
          (redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ) D)) :=
      (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk _).trans <|
        (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) <|
          (coe_galoisActionPicZero_apply L h4 hFΩ σ x).trans <|
            (congrArg _ hD.symm).trans
              (Divisor.classGroupEquivOfRingEquiv_divisorClass _ _ _ _ _ D)).trans <|
          (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk _).trans <|
            congrArg (fun e ↦ (Place.orderSystem hFk).divisorClass
              (redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr e D)))
              (y1AlgClosureGaloisPlace_eq L h4 σ).symm
    exact h1.trans ((congrArg (Place.orderSystem hFk).divisorClass hdiv).trans <|
      (spanPicZeroEnd_divisorClass hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)
        (redDivisor L ℓ h4 hℓL Q D) hredD_deg).symm.trans
        (congrArg (fun z ↦ (spanPicZeroEnd hFk hFk (AlgHom.id _ _)
          (y1RelFrobAlgHom L ℓ h4 Q) z).1) (Subtype.ext hredx).symm))
  exact (congrArg (y1VerPicEnd L ℓ h4 Q hFk) hx.symm).trans <|
    hstep.trans (congrArg (spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)) hx)

/-- Explicit correspondence-span formula for `y1FrobPicEnd` on `Pic⁰(Y₁(L)_{k_Q})`. -/
theorem y1FrobPicEnd_eq_spanPicZeroEnd (z : (Divisor.degreeClass hFk).ker) :
    let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
      (Y1FunctionField (ResidueFieldAt Q) L)
    let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
    y1FrobPicEnd L ℓ h4 Q hFk z =
      spanPicZeroEnd hFk hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _) z := by
  intro _ _
  have hpi := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).2.1
  have hfin := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).2.2
  refine ((Place.orderSystem hFk).divisorClass_surjective z.1).elim fun E hE ↦ ?_
  have hE_deg : Divisor.degree E = 0 :=
    (Divisor.degreeClass_divisorClass hFk E).symm.trans ((congrArg _ hE).trans z.2)
  let E' : Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) :=
    Finsupp.domCongr (y1FrobPlace L ℓ h4 Q).symm E
  have hE'_deg : Divisor.degree E' = 0 := by
    have hdeg_eq (D : Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
        Divisor.degree (Finsupp.domCongr (y1FrobPlace L ℓ h4 Q).symm D) = Divisor.degree D := by
      induction D using Finsupp.induction_linear with
      | zero => simp | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single w a =>
        rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
          WeilDivisor.domCongr_ofPoint, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
          Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFk,
          Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFk]
    exact (hdeg_eq E).trans hE_deg
  let y : (Divisor.degreeClass hFk).ker :=
    ⟨(Place.orderSystem hFk).divisorClass E',
      (Divisor.degreeClass_divisorClass hFk E').trans hE'_deg⟩
  have hdiv_y : spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) E' = E :=
    addMonoidHom_eq_of_ofPoint_local
      ((spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)).comp
        (Finsupp.domCongr (y1FrobPlace L ℓ h4 Q).symm).toAddMonoidHom)
      (AddMonoidHom.id _)
      (fun w ↦ (congrArg (spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q))
        (WeilDivisor.domCongr_ofPoint _ w)).trans <|
          (y1VerDivEnd_ofPoint L ℓ h4 Q hFk _).trans <|
            congrArg WeilDivisor.ofPoint ((y1FrobPlace L ℓ h4 Q).apply_symm_apply w)) E
  have hy_span : spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) y = z :=
    Subtype.ext <| (spanPicZeroEnd_divisorClass hFk hFk (AlgHom.id _ _)
      (y1RelFrobAlgHom L ℓ h4 Q) E' hE'_deg).trans <|
        (congrArg (Place.orderSystem hFk).divisorClass hdiv_y).trans hE
  have hy_ver : y1VerPicEnd L ℓ h4 Q hFk y = z :=
    (y1VerPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk y).trans hy_span
  have hspan_comp : spanPicZeroEnd hFk hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _)
      (spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) y) = ℓ • y := by
    have _ : IsPurelyInseparable (y1RelFrobAlgHom L ℓ h4 Q).fieldRange
        (Y1FunctionField (ResidueFieldAt Q) L) := hpi
    exact end_comp_eq_nsmul_local _ _
      (spanPicZeroEnd_self_mul_transpose_of_isPurelyInseparable hFk (y1RelFrobAlgHom L ℓ h4 Q))
      hfin y
  exact (congrArg (y1FrobPicEnd L ℓ h4 Q hFk) hy_ver.symm).trans <|
    (y1FrobPicEnd_comp_y1VerPicEnd L ℓ h4 Q hFk y).1.trans <|
      hspan_comp.symm.trans
        (congrArg (spanPicZeroEnd hFk hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _)) hy_span)

/-- On degree-zero divisors of `Y₁(L)_{k_Q}`, the Picard endomorphism
`y1VerPicEnd + y1FrobPicEnd ∘ ⟨u⟩` is represented on divisor classes by `y1EsDivEnd`. -/
theorem y1EsDivEnd_class (u : (ZMod L)ˣ)
    (E : Divisor (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (hE : Divisor.degree E = 0) :
    let x : (Divisor.degreeClass hFk).ker :=
      ⟨(Place.orderSystem hFk).divisorClass E, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hE⟩
    let dPic := degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
      (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
    ((y1VerPicEnd L ℓ h4 Q hFk x + y1FrobPicEnd L ℓ h4 Q hFk (dPic x) :
        (Divisor.degreeClass hFk).ker) : (Place.orderSystem hFk).ClassGroup) =
      (Place.orderSystem hFk).divisorClass (y1EsDivEnd L ℓ h4 Q u E) := by
  intro x dPic
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
    (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  let dk := localDiamondFuncAut (ResidueFieldAt Q) L h4 u
  have hEd_deg : Divisor.degree (Finsupp.domCongr (placeEquivOfAlgEquiv dk) E) = 0 :=
    (degree_domCongr_placeEquiv dk E).trans hE
  let xd : (Divisor.degreeClass hFk).ker :=
    ⟨(Place.orderSystem hFk).divisorClass (Finsupp.domCongr (placeEquivOfAlgEquiv dk) E), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hEd_deg⟩
  have hdPic_eq : dPic x = xd :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass_algClosed_local hFk dk E hE)
  have hdiv : spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) E +
      spanDivEnd (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _)
        (Finsupp.domCongr (placeEquivOfAlgEquiv dk) E) = y1EsDivEnd L ℓ h4 Q u E := by
    refine Finsupp.induction_linear E (by simp) (fun _ _ ih₁ ih₂ ↦ by
      simp only [map_add]; rw [← ih₁, ← ih₂]; abel) fun w a ↦ ?_
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      WeilDivisor.domCongr_ofPoint, ← smul_add, y1VerDivEnd_ofPoint L ℓ h4 Q hFk w,
      y1FrobDivEnd_ofPoint L ℓ h4 Q hFk _, y1EsDivEnd_ofPoint L ℓ h4 Q u w]
  have h1 : (y1VerPicEnd L ℓ h4 Q hFk x).1 =
      (Place.orderSystem hFk).divisorClass
        (spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) E) :=
    (congrArg Subtype.val (y1VerPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk x)).trans
      (spanPicZeroEnd_divisorClass hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) E hE)
  have h2 : (y1FrobPicEnd L ℓ h4 Q hFk (dPic x)).1 =
      (Place.orderSystem hFk).divisorClass
        (spanDivEnd (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _)
          (Finsupp.domCongr (placeEquivOfAlgEquiv dk) E)) :=
    (congrArg (fun z ↦ (y1FrobPicEnd L ℓ h4 Q hFk z).1) hdPic_eq).trans <|
      (congrArg Subtype.val (y1FrobPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk xd)).trans
        (spanPicZeroEnd_divisorClass hFk hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _) _ hEd_deg)
  exact (AddSubgroup.coe_add _ _ _).trans <|
    (congrArg₂ (· + ·) h1 h2).trans <| (map_add _ _ _).symm.trans (congrArg _ hdiv)

end ResidueFiberOps

/-! ### 3. Ring-Equivalence Commutation with Correspondences and Analytic Hecke Transpose -/

/-- A semilinear pair of field automorphisms `(σF, σE)` commuting with both legs `(ι₁, ι₂)` of a
finite correspondence span commutes with the induced endomorphism `spanPicZeroEnd` on `Pic⁰`. -/
theorem classGroupEquivOfRingEquiv_spanPicZeroEnd {K F E : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (ι₁ ι₂ : F →ₐ[K] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (g : K ≃+* K) (σF : F ≃+* F) (σE : E ≃+* E)
    (hσF : ∀ c : K, σF (algebraMap K F c) = algebraMap K F (g c))
    (hσE : ∀ c : K, σE (algebraMap K E c) = algebraMap K E (g c))
    (hcomm₁ : ∀ z : F, σE (ι₁ z) = ι₁ (σF z))
    (hcomm₂ : ∀ z : F, σE (ι₂ z) = ι₂ (σF z))
    (x : (Divisor.degreeClass hF).ker) :
    Divisor.classGroupEquivOfRingEquiv g σF hσF hF hF (spanPicZeroEnd hF hE ι₁ ι₂ x).1 =
      (spanPicZeroEnd hF hE ι₁ ι₂
        ⟨Divisor.classGroupEquivOfRingEquiv g σF hσF hF hF x.1, by
          obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective x.1
          have hdeg : Divisor.degree D = 0 := by
            have h0 := x.2
            rwa [AddMonoidHom.mem_ker, ← hD, Divisor.degreeClass_divisorClass] at h0
          rw [AddMonoidHom.mem_ker, ← hD, Divisor.classGroupEquivOfRingEquiv_divisorClass,
            Divisor.degreeClass_divisorClass, Divisor.degree_domCongr_equivOfRingEquiv, hdeg]⟩).1 :=
  by
  classical
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective x.1
  have hdeg : Divisor.degree D = 0 := by
    have h0 := x.2; rwa [AddMonoidHom.mem_ker, ← hD, Divisor.degreeClass_divisorClass] at h0
  let pF := Place.equivOfRingEquiv g σF hσF
  let pE := Place.equivOfRingEquiv g σE hσE
  have hdeg' : Divisor.degree (Finsupp.domCongr pF D) = 0 := by
    rw [Divisor.degree_domCongr_equivOfRingEquiv, hdeg]
  have hx_eq : x = ⟨(Place.orderSystem hF).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdeg⟩ :=
    Subtype.ext hD.symm
  have hcl_eq : (⟨Divisor.classGroupEquivOfRingEquiv g σF hσF hF hF x.1, by
        rw [AddMonoidHom.mem_ker, ← hD, Divisor.classGroupEquivOfRingEquiv_divisorClass,
          Divisor.degreeClass_divisorClass, hdeg']⟩ : (Divisor.degreeClass hF).ker) =
      ⟨(Place.orderSystem hF).divisorClass (Finsupp.domCongr pF D), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hdeg'⟩ :=
    Subtype.ext ((congrArg _ hD.symm).trans
      (Divisor.classGroupEquivOfRingEquiv_divisorClass g σF hσF hF hF D))
  rw [hcl_eq, hx_eq, spanPicZeroEnd_divisorClass hF hE ι₁ ι₂ D hdeg,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    spanPicZeroEnd_divisorClass hF hE ι₁ ι₂ _ hdeg']
  congr 1
  refine Finsupp.induction_linear D (by simp) (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
    fun P a ↦ ?_
  rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    WeilDivisor.domCongr_ofPoint]
  congr 1
  let e₁ : F ≃ₐ[K] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[K] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  have hspP := spanDivEnd_ofPoint_of_isAlgClosed hE ι₁ ι₂ P
  have hspP' := spanDivEnd_ofPoint_of_isAlgClosed hE ι₁ ι₂ (pF P)
  dsimp only at hspP hspP'
  rw [hspP, hspP', map_sum]
  let fibP := (Place.finite_setOf_restrict_eq (k' := K) (F' := E) K ι₁.fieldRange
    (placeEquivOfAlgEquiv e₁ P)).toFinset
  let fibP' := (Place.finite_setOf_restrict_eq (k' := K) (F' := E) K ι₁.fieldRange
    (placeEquivOfAlgEquiv e₁ (pF P))).toFinset
  have hres_comm : ∀ (emb : F →ₐ[K] E) [FiniteDimensional emb.fieldRange E]
      (hcomm : ∀ z, σE (emb z) = emb (σF z))
      (R : Place K E) (Q : Place K F),
      let _ : Algebra.IsIntegral emb.fieldRange E := Algebra.IsIntegral.of_finite _ _
      let e_emb : F ≃ₐ[K] emb.fieldRange := AlgEquiv.ofInjectiveField emb
      (pE R).restrict K emb.fieldRange = placeEquivOfAlgEquiv e_emb (pF Q) ↔
        R.restrict K emb.fieldRange = placeEquivOfAlgEquiv e_emb Q := by
    intro emb _ hcomm R Q _ e_emb
    have hsymm : ∀ z, σE.symm (emb z) = emb (σF.symm z) := fun z ↦
      σE.injective (by rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply])
    have heq_iff : ∀ W₁ W₂ : Place K emb.fieldRange, W₁ = W₂ ↔
        ∀ x : F, e_emb x ∈ W₁.integers → e_emb x ∈ W₂.integers := fun W₁ W₂ ↦
      ⟨fun h x hx ↦ h ▸ hx, fun h ↦ Place.eq_of_integers_le fun y hy ↦ by
        obtain ⟨x, rfl⟩ := e_emb.surjective y; exact h x hy⟩
    rw [heq_iff, heq_iff]
    constructor
    · intro h x hx
      rw [Place.mem_integers_restrict_iff] at hx
      have hx' : e_emb (σF x) ∈ ((pE R).restrict K emb.fieldRange).integers := by
        rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff]
        change (pE R).valuation (emb (σF x)) ≤ 1
        rw [Place.valuation_equivOfRingEquiv, hsymm, RingEquiv.symm_apply_apply]
        exact R.mem_integers_iff.mp hx
      have h1 := h (σF x) hx'
      rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply,
        Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply] at h1
      rwa [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply]
    · intro h x hx
      rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff] at hx
      change (pE R).valuation (emb x) ≤ 1 at hx
      rw [Place.valuation_equivOfRingEquiv, hsymm] at hx
      have hx' : e_emb (σF.symm x) ∈ (R.restrict K emb.fieldRange).integers := by
        rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff]; exact hx
      have h1 := h (σF.symm x) hx'
      rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply] at h1
      rw [Place.mem_integers_iff, placeEquiv_val, AlgEquiv.symm_apply_apply,
        Place.valuation_equivOfRingEquiv]
      exact h1
  have hram : ∀ R : Place K E, Place.ramificationIdx ι₁.fieldRange (pE R) =
      Place.ramificationIdx ι₁.fieldRange R := fun R ↦ by
    let σA : ι₁.fieldRange ≃+* ι₁.fieldRange :=
      e₁.symm.toRingEquiv.trans (σF.trans e₁.toRingEquiv)
    have hK : ∀ a : ι₁.fieldRange, σE (algebraMap ι₁.fieldRange E a) =
        algebraMap ι₁.fieldRange E (σA a) := fun a ↦ by
      obtain ⟨z, rfl⟩ := e₁.surjective a
      change σE (ι₁ z) = ι₁ (σF (e₁.symm (e₁ z)))
      rw [e₁.symm_apply_apply]; exact hcomm₁ z
    have hc : (pE R).valuation.comap (algebraMap ι₁.fieldRange E) =
        (R.valuation.comap (algebraMap ι₁.fieldRange E)).comap σA.symm.toRingHom := by
      ext a
      have h1 : σE.symm (algebraMap ι₁.fieldRange E a) =
          algebraMap ι₁.fieldRange E (σA.symm a) :=
        σE.injective (by rw [RingEquiv.apply_symm_apply, hK, RingEquiv.apply_symm_apply])
      change (pE R).valuation (algebraMap ι₁.fieldRange E a) =
        R.valuation (algebraMap ι₁.fieldRange E (σA.symm a))
      rw [Place.valuation_equivOfRingEquiv, h1]
    rw [Place.ramificationIdx_def, Place.ramificationIdx_def, hc,
      Valuation.ordIndex_comap_of_surjective _ σA.symm.surjective]
  have hpush₂ : ∀ R : Place K E,
      pF ((placeEquivOfAlgEquiv e₂).symm (R.restrict K ι₂.fieldRange)) =
        (placeEquivOfAlgEquiv e₂).symm ((pE R).restrict K ι₂.fieldRange) := fun R ↦
    ((placeEquivOfAlgEquiv e₂).eq_symm_apply.mpr
      ((hres_comm ι₂ hcomm₂ R _).mpr ((placeEquivOfAlgEquiv e₂).apply_symm_apply _).symm).symm)
  refine Finset.sum_bij (fun R _ ↦ pE R) (fun R hR ↦ ?_) (fun _ _ _ _ h ↦ pE.injective h)
    (fun R' hR' ↦ ⟨pE.symm R', ?_, pE.apply_symm_apply R'⟩) (fun R _ ↦ ?_)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hR ⊢
    exact (hres_comm ι₁ hcomm₁ R P).mpr hR
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hR' ⊢
    exact (hres_comm ι₁ hcomm₁ (pE.symm R') P).mp (by rwa [pE.apply_symm_apply])
  · rw [map_zsmul, WeilDivisor.domCongr_ofPoint, hram R, hpush₂ R]

private theorem algEquiv_comm_spanPicZeroEnd {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (ι₁ ι₂ : F →ₐ[k] F) [FiniteDimensional ι₁.fieldRange F]
    [FiniteDimensional ι₂.fieldRange F] (d : F ≃ₐ[k] F)
    (h₁ : d.toAlgHom.comp ι₁ = ι₁.comp d.toAlgHom)
    (h₂ : d.toAlgHom.comp ι₂ = ι₂.comp d.toAlgHom) (x : (Divisor.degreeClass hF).ker) :
    degreeZeroClassGroupEquivOfAlgEquiv hF hF d (spanPicZeroEnd hF hF ι₁ ι₂ x) =
      spanPicZeroEnd hF hF ι₁ ι₂ (degreeZeroClassGroupEquivOfAlgEquiv hF hF d x) := by
  let _ := finiteDimensional_algEquiv_fieldRange d
  let _ := finiteDimensional_comp_fieldRange ι₁ d.toAlgHom
  let _ := finiteDimensional_comp_fieldRange d.toAlgHom ι₁
  let _ := finiteDimensional_comp_fieldRange ι₂ d.toAlgHom
  let _ := finiteDimensional_comp_fieldRange d.toAlgHom ι₂
  have hcon : (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom.comp
        (algHomConormPicZero hF hF ι₁) =
      (algHomConormPicZero hF hF ι₁).comp
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom := by
    rw [← algHomConormPicZero_algEquiv hF hF d, ← algHomConormPicZero_comp hF hF hF ι₁ d.toAlgHom,
      ← algHomConormPicZero_comp hF hF hF d.toAlgHom ι₁, algHomConormPicZero_congr hF hF h₁]
  have hnorm : (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom.comp
        (algHomNormPicZero hF hF ι₂) =
      (algHomNormPicZero hF hF ι₂).comp
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom := by
    have h2' : d.symm.toAlgHom.comp ι₂ = ι₂.comp d.symm.toAlgHom := AlgHom.ext fun z ↦
      d.injective (by
        change d (d.symm (ι₂ z)) = d (ι₂ (d.symm z))
        rw [d.apply_symm_apply]
        have hz := AlgHom.congr_fun h₂ (d.symm z)
        change d (ι₂ (d.symm z)) = ι₂ (d (d.symm z)) at hz
        rw [hz, d.apply_symm_apply])
    let _ := finiteDimensional_algEquiv_fieldRange d.symm
    let _ := finiteDimensional_comp_fieldRange ι₂ d.symm.toAlgHom
    let _ := finiteDimensional_comp_fieldRange d.symm.toAlgHom ι₂
    have hn : (algHomNormPicZero hF hF ι₂).comp (algHomNormPicZero hF hF d.symm.toAlgHom) =
        (algHomNormPicZero hF hF d.symm.toAlgHom).comp (algHomNormPicZero hF hF ι₂) := by
      rw [← algHomNormPicZero_comp hF hF hF ι₂ d.symm.toAlgHom,
        ← algHomNormPicZero_comp hF hF hF d.symm.toAlgHom ι₂, algHomNormPicZero_congr hF hF h2']
    rw [algHomNormPicZero_algEquiv hF hF d.symm, degreeZeroClassGroupEquivOfAlgEquiv_symm,
      AddEquiv.symm_symm] at hn
    exact hn.symm
  have htot : (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom.comp
        (spanPicZeroEnd hF hF ι₁ ι₂) =
      (spanPicZeroEnd hF hF ι₁ ι₂).comp
        (degreeZeroClassGroupEquivOfAlgEquiv hF hF d).toAddMonoidHom := by
    rw [spanPicZeroEnd_eq_comp, ← AddMonoidHom.comp_assoc, hnorm, AddMonoidHom.comp_assoc, hcon,
      ← AddMonoidHom.comp_assoc]
  exact DFunLike.congr_fun htot x

section DiamondFrobVerComm
variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [hDomQ : IsDomain (Y1CoordRing ℚ L)]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
  [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
  (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
include hℓL hDomQ
/-- On `Pic⁰(Y₁(L)_{k_Q})`, every diamond automorphism commutes with `y1VerPicEnd`. -/
theorem y1DiamondPicEnd_comm_y1VerPicEnd (u : (ZMod L)ˣ) (x : (Divisor.degreeClass hFk).ker) :
    let dPic := degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
      (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
    dPic (y1VerPicEnd L ℓ h4 Q hFk x) = y1VerPicEnd L ℓ h4 Q hFk (dPic x) := by
  intro dPic
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
    (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  let dk := localDiamondFuncAut (ResidueFieldAt Q) L h4 u
  exact (congrArg dPic (y1VerPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk x)).trans <|
    (algEquiv_comm_spanPicZeroEnd hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) dk
      (AlgHom.ext fun _ ↦ rfl)
      (AlgHom.ext fun z ↦ localDiamondFuncAut_comm_y1RelFrobAlgHom L ℓ h4 Q u z) x).trans
      (y1VerPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk (dPic x)).symm
/-- On `Pic⁰(Y₁(L)_{k_Q})`, every diamond automorphism commutes with `y1FrobPicEnd`. -/
theorem y1DiamondPicEnd_comm_y1FrobPicEnd (u : (ZMod L)ˣ) (x : (Divisor.degreeClass hFk).ker) :
    let dPic := degreeZeroClassGroupEquivOfAlgEquiv hFk hFk
      (localDiamondFuncAut (ResidueFieldAt Q) L h4 u)
    dPic (y1FrobPicEnd L ℓ h4 Q hFk x) = y1FrobPicEnd L ℓ h4 Q hFk (dPic x) := by
  intro dPic
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
    (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  let dk := localDiamondFuncAut (ResidueFieldAt Q) L h4 u
  exact (congrArg dPic (y1FrobPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk x)).trans <|
    (algEquiv_comm_spanPicZeroEnd hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _) dk
      (AlgHom.ext fun z ↦ localDiamondFuncAut_comm_y1RelFrobAlgHom L ℓ h4 Q u z)
      (AlgHom.ext fun _ ↦ rfl) x).trans
      (y1FrobPicEnd_eq_spanPicZeroEnd L ℓ h4 hℓL Q hFk (dPic x)).symm
end DiamondFrobVerComm
end ResidueFiberEichlerShimura
section AnalyticHeckeTranspose
private def dualDiagEllSL (q : ℕ) [NeZero q] : SL(2, ℝ) :=
  ⟨!![(Real.sqrt q)⁻¹, 0; 0, Real.sqrt q], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos q)))]⟩
private def dualDiagEllPSL (q : ℕ) [NeZero q] : PSL(2, ℝ) :=
  QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (dualDiagEllSL q)
private lemma dualDiagEllPSL_smul (q : ℕ) [NeZero q] (z : ℍ) :
    dualDiagEllPSL q • z = heckeDivEll q z := by
  apply UpperHalfPlane.ext
  have hpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsqC : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
  have hsqc : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  change ((dualDiagEllSL q • z : ℍ) : ℂ) = (z : ℂ) / (q : ℂ)
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [dualDiagEllSL, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero,
    add_zero, zero_mul, zero_add, Complex.ofReal_inv]
  rw [← hsqc]; field_simp [hsqC]
private lemma bezout_coprime_local {M q : ℕ} (hcop : Nat.Coprime q M) :
    (q : ℤ) * Nat.gcdA q M + (M : ℤ) * Nat.gcdB q M = 1 := by
  have hg := Nat.gcd_eq_gcd_ab q M; rw [hcop.gcd_eq_one, Nat.cast_one] at hg; exact hg.symm
private lemma sl2z_map_real_expl (g : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(g 0 0 : ℝ), (g 0 1 : ℝ); (g 1 0 : ℝ), (g 1 1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma dualDiagEllPSL_conj_eq (q : ℕ) [NeZero q] {γ δ : SL(2, ℤ)}
    (h00 : δ 0 0 = γ 0 0) (h01 : (q : ℤ) * δ 0 1 = γ 0 1)
    (h10 : δ 1 0 = (q : ℤ) * γ 1 0) (h11 : δ 1 1 = γ 1 1) :
    dualDiagEllPSL q * sl2zToPSL2R γ * (dualDiagEllPSL q)⁻¹ = sl2zToPSL2R δ := by
  have hpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq2 : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hpos.le
  have hSL : dualDiagEllSL q * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ *
      (dualDiagEllSL q)⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) δ := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl, sl2z_map_real_expl γ, sl2z_map_real_expl δ]
    simp only [dualDiagEllSL, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero,
      Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · rw [h00]; field_simp [hsq]; ring
    · have h01R : (γ 0 1 : ℝ) = (q : ℝ) * (δ 0 1 : ℝ) := by exact_mod_cast h01.symm
      rw [h01R]; field_simp [hsq]; linear_combination -(δ 0 1 : ℝ) * hsq2
    · rw [h10]; push_cast; linear_combination (γ 1 0 : ℝ) * hsq2
    · rw [h11]; field_simp [hsq]; ring
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  rw [sl2zToPSL2R_apply γ, sl2zToPSL2R_apply δ]
  change π (dualDiagEllSL q) * π _ * (π (dualDiagEllSL q))⁻¹ = π _
  rw [← map_inv, ← map_mul, ← map_mul, hSL]
private def dualBezoutTwist {M q : ℕ} (hcop : Nat.Coprime q M) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA q M * (q : ℤ), 1; -Nat.gcdB q M * (M : ℤ), 1], by
    rw [Matrix.det_fin_two_of]; linear_combination bezout_coprime_local hcop⟩
private def dualBezoutDiamond {M q : ℕ} (hcop : Nat.Coprime q M) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA q M, 1; -Nat.gcdB q M * (M : ℤ), (q : ℤ)], by
    rw [Matrix.det_fin_two_of]; linear_combination bezout_coprime_local hcop⟩
private lemma dualBezoutTwist_mem_Gamma1 {M q : ℕ} (hcop : Nat.Coprime q M) :
    dualBezoutTwist hcop ∈ Gamma1 M := by
  have hbez := bezout_coprime_local hcop
  rw [Gamma1_mem]
  refine ⟨?_, by simp [dualBezoutTwist], by simp [dualBezoutTwist]⟩
  change (((Nat.gcdA q M * (q : ℤ) : ℤ) : ZMod M)) = 1
  rw [show Nat.gcdA q M * (q : ℤ) = 1 - (M : ℤ) * Nat.gcdB q M by linarith]; simp
private lemma conj_dualHeckePSL {M q : ℕ} [NeZero q] (hcop : Nat.Coprime q M) :
    ConjAct.toConjAct (sl2zToPSL2R (dualBezoutTwist hcop) * dualDiagEllPSL q) •
        ((Gamma1Upper0 M q).map sl2zToPSL2R) =
      (Gamma1Upper0 M q).map sl2zToPSL2R := by
  have h1 : ConjAct.toConjAct (dualDiagEllPSL q) • ((Gamma1Upper0 M q).map sl2zToPSL2R) =
      ((Gamma1 M ⊓ Gamma0 q).map sl2zToPSL2R) := by
    ext x
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    constructor
    · rintro ⟨γ, hγ, hγx⟩; obtain ⟨b', hb'⟩ := hγ.2
      let δ : SL(2, ℤ) := ⟨!![γ 0 0, b'; (q : ℤ) * γ 1 0, γ 1 1], by
        have hdet := γ.det_coe; rw [Matrix.det_fin_two, hb'] at hdet
        rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
      refine ⟨δ, ⟨(Gamma1_mem M δ).mpr ⟨by simpa [δ] using ((Gamma1_mem M γ).mp hγ.1).1,
        by simpa [δ] using ((Gamma1_mem M γ).mp hγ.1).2.1,
        by simp [δ, ((Gamma1_mem M γ).mp hγ.1).2.2]⟩, Gamma0_mem.mpr (by simp [δ])⟩, ?_⟩
      rw [← dualDiagEllPSL_conj_eq q (γ := γ) (δ := δ) rfl (by simp [δ, hb']) (by simp [δ]) rfl,
        hγx]; group
    · rintro ⟨δ, hδ, rfl⟩
      obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (Gamma0_mem.mp hδ.2)
      let γ : SL(2, ℤ) := ⟨!![δ 0 0, (q : ℤ) * δ 0 1; c', δ 1 1], by
        have hdet := δ.det_coe; rw [Matrix.det_fin_two, hc'] at hdet
        rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
      have hMc' : (M : ℤ) ∣ c' :=
        (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)).dvd_of_dvd_mul_left
          (hc' ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ((Gamma1_mem M δ).mp hδ.1).2.2)
      refine ⟨γ, ⟨(Gamma1_mem M γ).mpr ⟨by simpa [γ] using ((Gamma1_mem M δ).mp hδ.1).1,
        by simpa [γ] using ((Gamma1_mem M δ).mp hδ.1).2.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr (by simpa [γ] using hMc')⟩,
        ⟨δ 0 1, by simp [γ]⟩⟩, ?_⟩
      rw [← dualDiagEllPSL_conj_eq q (γ := γ) (δ := δ) rfl (by simp [γ]) (by simp [γ, hc']) rfl]
      group
  have h2 : ConjAct.toConjAct (sl2zToPSL2R (dualBezoutTwist hcop)) •
        ((Gamma1 M ⊓ Gamma0 q).map sl2zToPSL2R) = (Gamma1Upper0 M q).map sl2zToPSL2R := by
    let δ := dualBezoutTwist hcop; have hδ1 := dualBezoutTwist_mem_Gamma1 hcop
    ext x
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    constructor
    · rintro ⟨γ', hγ', hγ'x⟩
      refine ⟨δ * γ' * δ⁻¹,
        ⟨(Gamma1 M).mul_mem ((Gamma1 M).mul_mem hδ1 hγ'.1) ((Gamma1 M).inv_mem hδ1), ?_⟩, ?_⟩
      · have hq10 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (Gamma0_mem.mp hγ'.2)
        have h01 : (δ * γ' * δ⁻¹) 0 1 =
            -(Nat.gcdA q M * (q : ℤ)) * γ' 0 0 - γ' 1 0 +
              (Nat.gcdA q M * (q : ℤ)) * (Nat.gcdA q M * (q : ℤ)) * γ' 0 1 +
              (Nat.gcdA q M * (q : ℤ)) * γ' 1 1 := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.SpecialLinearGroup.SL2_inv_expl]
          simp only [δ, dualBezoutTwist, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; ring
        rw [h01]
        exact dvd_add
          (dvd_add (dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_left _ _)) _) hq10)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · rw [map_mul, map_mul, map_inv, hγ'x]; dsimp only [δ]; group
    · rintro ⟨γ₁, hγ₁, rfl⟩
      refine ⟨δ⁻¹ * γ₁ * δ,
        ⟨(Gamma1 M).mul_mem ((Gamma1 M).mul_mem ((Gamma1 M).inv_mem hδ1) hγ₁.1) hδ1,
          Gamma0_mem.mpr ?_⟩, ?_⟩
      · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h10 : (δ⁻¹ * γ₁ * δ) 1 0 =
            -((-Nat.gcdB q M * (M : ℤ)) * γ₁ 0 0) * (Nat.gcdA q M * (q : ℤ)) +
              (Nat.gcdA q M * (q : ℤ)) * γ₁ 1 0 * (Nat.gcdA q M * (q : ℤ)) -
              (-Nat.gcdB q M * (M : ℤ)) * γ₁ 0 1 * (-Nat.gcdB q M * (M : ℤ)) +
              (Nat.gcdA q M * (q : ℤ)) * γ₁ 1 1 * (-Nat.gcdB q M * (M : ℤ)) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.SpecialLinearGroup.SL2_inv_expl]
          simp only [δ, dualBezoutTwist, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; ring
        rw [h10]
        exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
          (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hγ₁.2 _) _))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      · rw [map_mul, map_mul, map_inv]
  rw [map_mul, mul_smul, h1, h2]
private lemma dualDiag_bezoutTwist_diag {M q : ℕ} [NeZero q] (hcop : Nat.Coprime q M) :
    dualDiagEllPSL q * sl2zToPSL2R (dualBezoutTwist hcop) * dualDiagEllPSL q =
      sl2zToPSL2R (dualBezoutDiamond hcop) := by
  have hpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq2 : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hpos.le
  have hSL : dualDiagEllSL q *
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (dualBezoutTwist hcop) * dualDiagEllSL q =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (dualBezoutDiamond hcop) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      sl2z_map_real_expl, sl2z_map_real_expl]
    simp only [dualDiagEllSL, dualBezoutTwist, dualBezoutDiamond, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · push_cast; field_simp [hsq]; linear_combination -(Nat.gcdA q M : ℝ) * hsq2
    · push_cast; field_simp [hsq]; ring
    · push_cast; field_simp [hsq]; ring
    · push_cast; linear_combination hsq2
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply]
  change π (dualDiagEllSL q) * π _ * π (dualDiagEllSL q) = π _
  rw [← map_mul, ← map_mul, hSL]

/-- **Dual-involution transpose identity for correspondence spans**: if `w : E ≃ₐ[k] E` and
`u : F ≃ₐ[k] F` satisfy `w ∘ ι₁ = ι₂` and `w ∘ ι₂ = ι₁ ∘ u`, then
`spanPicZeroEnd ι₂ ι₁ = u_* ∘ spanPicZeroEnd ι₁ ι₂` on `Pic⁰(F)`. -/
theorem spanPicZeroEnd_transpose_of_dual_involution {k F E : Type*} [Field k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (w : E ≃ₐ[k] E) (u : F ≃ₐ[k] F) (hw₁ : w.toAlgHom.comp ι₁ = ι₂)
    (hw₂ : w.toAlgHom.comp ι₂ = ι₁.comp u.toAlgHom) :
    spanPicZeroEnd hF hE ι₂ ι₁ =
      (degreeZeroClassGroupEquivOfAlgEquiv hF hF u).toAddMonoidHom.comp
        (spanPicZeroEnd hF hE ι₁ ι₂) := by
  let _ := finiteDimensional_algEquiv_fieldRange w
  let _ := finiteDimensional_algEquiv_fieldRange u
  let _ := finiteDimensional_comp_fieldRange ι₁ w.toAlgHom
  let _ := finiteDimensional_comp_fieldRange ι₂ w.toAlgHom
  let _ := finiteDimensional_comp_fieldRange u.toAlgHom ι₁
  have hcon : algHomConormPicZero hF hE ι₂ =
      (degreeZeroClassGroupEquivOfAlgEquiv hE hE w).toAddMonoidHom.comp
        (algHomConormPicZero hF hE ι₁) := by
    rw [algHomConormPicZero_congr hF hE hw₁.symm, algHomConormPicZero_comp hF hE hE ι₁ w.toAlgHom,
      algHomConormPicZero_algEquiv hE hE w]
  have hnorm : (algHomNormPicZero hF hE ι₁).comp
      (degreeZeroClassGroupEquivOfAlgEquiv hE hE w).toAddMonoidHom =
      (degreeZeroClassGroupEquivOfAlgEquiv hF hF u).toAddMonoidHom.comp
        (algHomNormPicZero hF hE ι₂) := by
    have hn := algHomNormPicZero_congr hF hE hw₂
    rw [algHomNormPicZero_comp hF hE hE ι₂ w.toAlgHom,
      algHomNormPicZero_comp hF hF hE u.toAlgHom ι₁,
      algHomNormPicZero_algEquiv hE hE w, algHomNormPicZero_algEquiv hF hF u] at hn
    refine AddMonoidHom.ext fun y ↦ (degreeZeroClassGroupEquivOfAlgEquiv hF hF u).symm.injective ?_
    have hy := DFunLike.congr_fun hn ((degreeZeroClassGroupEquivOfAlgEquiv hE hE w) y)
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      using hy.symm
  rw [spanPicZeroEnd_eq_comp, spanPicZeroEnd_eq_comp, hcon, ← AddMonoidHom.comp_assoc, hnorm,
    AddMonoidHom.comp_assoc]

/-- **Analytic Hecke transpose identity on `Pic⁰(X₁(L)(ℂ))`**: for every `L ≥ 5` and `ℓ` coprime
to `L`, the Atkin–Lehner-type conjugation `dualBezoutTwist * diag(ℓ^{-1/2}, ℓ^{1/2})` yields
`span(heckeComap₂, heckeComap₁) = ⟨ℓ⟩ ∘ span(heckeComap₁, heckeComap₂)`. -/
theorem analyticHeckeDual_span_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hL : 5 ≤ L)
    (hcop : Nat.Coprime ℓ L) :
    let hFX := isFunctionField_X1 hL
    let hEX := isFunctionField_X1Upper0 hL hcop
    let _ := finiteDimensional_heckeComap₁ hL hcop
    let _ := finiteDimensional_heckeComap₂ hL hcop
    spanPicZeroEnd hFX hEX (heckeComap₂ hcop) (heckeComap₁ L ℓ) =
      (degreeZeroClassGroupEquivOfAlgEquiv hFX hFX
          (analyticDiamondAut hL (ZMod.unitOfCoprime ℓ hcop))).toAddMonoidHom.comp
        (spanPicZeroEnd hFX hEX (heckeComap₁ L ℓ) (heckeComap₂ hcop)) := by
  intro hFX hEX _ _
  let uC := analyticDiamondAut hL (ZMod.unitOfCoprime ℓ hcop)
  let w : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
    Subgroup.compactifiedQuotientConjComap (conj_dualHeckePSL hcop)
  have hw₁ : w.toAlgHom.comp (heckeComap₁ L ℓ) = heckeComap₂ hcop := by
    refine AlgHom.ext fun F ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper0 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    change w (heckeComap₁ L ℓ F) (.ofQuotient (Quotient.mk _ z)) =
      heckeComap₂ hcop F (.ofQuotient (Quotient.mk _ z))
    rw [← Quotient.mk''_eq_mk, heckeComap₂_apply_ofQuotient_mk,
      Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
      Quotient.mk''_eq_mk, Subgroup.quotientConjHomeomorph_mk, ← Quotient.mk''_eq_mk,
      heckeComap₁_apply_ofQuotient_mk, mul_smul, dualDiagEllPSL_smul]
    congr 2; apply Quotient.sound
    exact ⟨⟨sl2zToPSL2R (dualBezoutTwist hcop),
      Subgroup.mem_map_of_mem _ (dualBezoutTwist_mem_Gamma1 hcop)⟩, rfl⟩
  have hw₂ : w.toAlgHom.comp (heckeComap₂ hcop) = (heckeComap₁ L ℓ).comp uC.toAlgHom := by
    refine AlgHom.ext fun F ↦ Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper0 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    change w (heckeComap₂ hcop F) (.ofQuotient (Quotient.mk _ z)) =
      heckeComap₁ L ℓ (uC F) (.ofQuotient (Quotient.mk _ z))
    have hmem0 : dualBezoutDiamond hcop ∈ Gamma0 L := by
      rw [Gamma0_mem]
      change (((-Nat.gcdB ℓ L * (L : ℤ)) : ℤ) : ZMod L) = 0
      simp
    have hunit : (Gamma0Map L).toHomUnits ⟨dualBezoutDiamond hcop, hmem0⟩ =
        ZMod.unitOfCoprime ℓ hcop := by
      apply Units.ext
      change ((ℓ : ℤ) : ZMod L) = (ℓ : ZMod L)
      exact Int.cast_natCast ℓ
    rw [← Quotient.mk''_eq_mk, heckeComap₁_apply_ofQuotient_mk,
      Subgroup.compactifiedQuotientConjComap_apply, Subgroup.compactifiedQuotientConj_ofQuotient,
      Quotient.mk''_eq_mk, Subgroup.quotientConjHomeomorph_mk, ← Quotient.mk''_eq_mk,
      heckeComap₂_apply_ofQuotient_mk, ← dualDiagEllPSL_smul, ← mul_smul, ← _root_.mul_assoc,
      dualDiag_bezoutTwist_diag hcop, UpperHalfPlane.sl2zToPSL2R_smul,
      analyticDiamondAut_apply_ofQuotient hL hmem0 hunit]
  exact spanPicZeroEnd_transpose_of_dual_involution hFX hEX (heckeComap₁ L ℓ)
    (heckeComap₂ hcop) w uC hw₁ hw₂

end AnalyticHeckeTranspose

end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
