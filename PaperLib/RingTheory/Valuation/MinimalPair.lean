module

public import PaperLib.RingTheory.Valuation.RatFuncKuhlmann
public import PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion
public import Mathlib.FieldTheory.Normal.Basic

import PaperLib.Algebra.Tropical.Valuation
import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Profinite Galois Transitivity and Minimal Pairs of Definition

Establishes profinite Galois transitivity for valuation subrings and additive valuations on normal
algebraic extensions `L / K` (and the induced coefficient extension `RatFunc L / RatFunc K`), and
develops the theory of minimal pairs of definition for valuation-transcendental valuations on
`RatFunc K`: existence, the Alexandru–Popescu–Zaharescu (APZ 1988, Thm 2.1) `Q`-truncation
formula, the APZ (1990a, Thm 2.2) common-extension criterion, and finiteness of common extensions.

## Main declarations

* `ValuationSubring.eq_of_comap_eq_of_isPurelyInseparable`,
  `ValuationSubring.exists_algEquiv_comap_eq_of_normal`: profinite Galois transitivity for
  valuation subrings on arbitrary normal extensions `L / K`.
* `AddValuation.exists_algEquiv_comap_eq_of_normal`, `AddValuation.normal_ratFuncBaseMap`,
  `AddValuation.exists_ratFunc_algEquiv_comap_eq_of_normal`: Galois transitivity for additive
  valuations on normal extensions and on `RatFunc L / RatFunc K`.
* `AddValuation.IsMinimalPairOfDef`, `AddValuation.isMinimalPairOfDef_def`,
  `AddValuation.isMinimalPairOfDef_iff`: minimal pairs of definition `(a, γ)`.
* `AddValuation.exists_isMinimalPairOfDef`,
  `AddValuation.monomialRatFunc_eval_eq_of_isMinimalPairOfDef`,
  `AddValuation.truncation_minpoly_eq_of_isMinimalPairOfDef`,
  `AddValuation.truncation_minpoly_eq_inf_eval_of_isMinimalPairOfDef`,
  `AddValuation.monomialRatFunc_comap_eq_iff_apz`,
  `AddValuation.finite_commonExtensions_of_isValuationTranscendental`: existence, `w = v_Q`
  truncation formula, APZ common-extension criterion, and finiteness of common extensions.
-/

public section

open scoped Polynomial IntermediateField

namespace ValuationSubring

section ProfiniteGalois

private lemma mem_iff_pow_mem {L : Type*} [Field L] (B : ValuationSubring L) (x : L)
    {m : ℕ} (hm : 0 < m) : x ^ m ∈ B ↔ x ∈ B := by
  refine ⟨fun hxm ↦ ?_, fun hx ↦ B.pow_mem hx m⟩
  by_contra hx
  have hinv : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx B.zero_mem
  have heq : x = x ^ m * x⁻¹ ^ (m - 1) := by
    cases m with
    | zero => simp at hm
    | succ k =>
      rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0,
        one_pow, mul_one]
  exact hx (heq ▸ MulMemClass.mul_mem hxm (pow_mem hinv _))

/-- Valuation subring extensions along a purely inseparable field extension are unique. -/
theorem eq_of_comap_eq_of_isPurelyInseparable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] {B₁ B₂ : ValuationSubring L}
    (h : B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L)) : B₁ = B₂ := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have hq0 : 0 < q := by let _ := hq; exact expChar_pos K q
  ext x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K q x
  have hm : 0 < q ^ n := pow_pos hq0 n
  rw [← mem_iff_pow_mem B₁ x hm, ← mem_iff_pow_mem B₂ x hm, ← hy, ← mem_comap, ← mem_comap, h]

private noncomputable def sepSubfieldMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : IntermediateField K (separableClosure K L)) : M →+* L :=
  (separableClosure K L).val.toRingHom.comp M.val.toRingHom

private lemma sepSubfieldMap_comp_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M : IntermediateField K (separableClosure K L)) :
    (sepSubfieldMap M).comp (algebraMap K M) = algebraMap K L := by
  ext c
  change (separableClosure K L).val (M.val (algebraMap K M c)) = algebraMap K L c
  rw [M.val.commutes, (separableClosure K L).val.commutes]

/-- **Profinite Galois transitivity for valuation subrings**: in any normal field extension
`L / K`, two valuation subrings of `L` with the same restriction to `K` are conjugate under
`Gal(L / K)`. -/
theorem exists_algEquiv_comap_eq_of_normal {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] {B₁ B₂ : ValuationSubring L}
    (h : B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, B₂.comap (σ : L →+* L) = B₁ := by
  classical
  let S := separableClosure K L
  have : IsGalois K S := ⟨⟩
  let F : FiniteGaloisIntermediateField K S → Set (S ≃ₐ[K] S) := fun M ↦
    {τ | (B₂.comap (sepSubfieldMap M.toIntermediateField)).comap
      (AlgEquiv.restrictNormalHom M.toIntermediateField τ : M →+* M) =
        B₁.comap (sepSubfieldMap M.toIntermediateField)}
  have hne : ∀ M : FiniteGaloisIntermediateField K S, (F M).Nonempty := fun M ↦ by
    have hcomM : (B₁.comap (sepSubfieldMap M.toIntermediateField)).comap (algebraMap K M) =
        (B₂.comap (sepSubfieldMap M.toIntermediateField)).comap (algebraMap K M) := by
      rw [comap_comap, comap_comap, sepSubfieldMap_comp_algebraMap, h]
    obtain ⟨τ₀, hτ₀⟩ := exists_algEquiv_comap_eq (K := K) (L := M) hcomM
    refine ⟨τ₀.liftNormal S, ?_⟩
    change (B₂.comap (sepSubfieldMap M.toIntermediateField)).comap
      (AlgEquiv.restrictNormalHom M.toIntermediateField (τ₀.liftNormal S) : M →+* M) = _
    rw [show AlgEquiv.restrictNormalHom M.toIntermediateField (τ₀.liftNormal S) = τ₀ from
      τ₀.restrict_liftNormal S]
    exact hτ₀
  have hcl : ∀ M : FiniteGaloisIntermediateField K S, IsClosed (F M) := fun M ↦ by
    let target : Set (M ≃ₐ[K] M) :=
      {τ₀ | (B₂.comap (sepSubfieldMap M.toIntermediateField)).comap (τ₀ : M →+* M) =
        B₁.comap (sepSubfieldMap M.toIntermediateField)}
    have hpre : F M = (AlgEquiv.restrictNormalHom M.toIntermediateField) ⁻¹' target := rfl
    rw [hpre]
    exact (Set.toFinite target).isClosed.preimage (InfiniteGalois.restrictNormalHom_continuous _)
  have hdir : Directed (· ⊇ ·) F := fun M₁ M₂ ↦ ⟨M₁ ⊔ M₂,
    fun τ hτ ↦ by
      ext x
      have hx := SetLike.ext_iff.mp hτ
        ⟨x.1, le_sup_left (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩
      change (separableClosure K L).val
          (AlgEquiv.restrictNormalHom (M₁ ⊔ M₂).toIntermediateField τ
            ⟨x.1, le_sup_left (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩ :
              S) ∈ B₂ ↔
        (separableClosure K L).val x.1 ∈ B₁ at hx
      change (separableClosure K L).val
          (AlgEquiv.restrictNormalHom M₁.toIntermediateField τ x : S) ∈ B₂ ↔
        (separableClosure K L).val x.1 ∈ B₁
      have hr₁ : (AlgEquiv.restrictNormalHom M₁.toIntermediateField τ x : S) = τ x.1 :=
        AlgEquiv.restrictNormalHom_apply M₁.toIntermediateField τ x
      have hr₂ : (AlgEquiv.restrictNormalHom (M₁ ⊔ M₂).toIntermediateField τ
          ⟨x.1, le_sup_left (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩ :
            S) = τ x.1 :=
        AlgEquiv.restrictNormalHom_apply (M₁ ⊔ M₂).toIntermediateField τ _
      rw [hr₁]
      rwa [hr₂] at hx,
    fun τ hτ ↦ by
      ext x
      have hx := SetLike.ext_iff.mp hτ
        ⟨x.1, le_sup_right (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩
      change (separableClosure K L).val
          (AlgEquiv.restrictNormalHom (M₁ ⊔ M₂).toIntermediateField τ
            ⟨x.1, le_sup_right (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩ :
              S) ∈ B₂ ↔
        (separableClosure K L).val x.1 ∈ B₁ at hx
      change (separableClosure K L).val
          (AlgEquiv.restrictNormalHom M₂.toIntermediateField τ x : S) ∈ B₂ ↔
        (separableClosure K L).val x.1 ∈ B₁
      have hr₁ : (AlgEquiv.restrictNormalHom M₂.toIntermediateField τ x : S) = τ x.1 :=
        AlgEquiv.restrictNormalHom_apply M₂.toIntermediateField τ x
      have hr₂ : (AlgEquiv.restrictNormalHom (M₁ ⊔ M₂).toIntermediateField τ
          ⟨x.1, le_sup_right (a := M₁.toIntermediateField) (b := M₂.toIntermediateField) x.2⟩ :
            S) = τ x.1 :=
        AlgEquiv.restrictNormalHom_apply (M₁ ⊔ M₂).toIntermediateField τ _
      rw [hr₁]
      rwa [hr₂] at hx⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne
    (fun M ↦ (hcl M).isCompact) hcl
  let σ : L ≃ₐ[K] L := (TauCeti.separableClosureRestrictEquiv K L).symm τ
  refine ⟨σ, ?_⟩
  refine eq_of_comap_eq_of_isPurelyInseparable (K := S) (L := L) ?_
  ext z
  let M := FiniteGaloisIntermediateField.adjoin K {z}
  have hzM : z ∈ M.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {z} rfl
  have hM := SetLike.ext_iff.mp (Set.mem_iInter.mp hτ M) ⟨z, hzM⟩
  change (sepSubfieldMap M.toIntermediateField)
      ((AlgEquiv.restrictNormalHom M.toIntermediateField τ) ⟨z, hzM⟩) ∈ B₂ ↔
    z.1 ∈ B₁ at hM
  have hact : (sepSubfieldMap M.toIntermediateField)
      ((AlgEquiv.restrictNormalHom M.toIntermediateField τ) ⟨z, hzM⟩) = σ z.1 := by
    rw [sepSubfieldMap, RingHom.comp_apply]
    change (((AlgEquiv.restrictNormalHom M.toIntermediateField τ ⟨z, hzM⟩ : M) : S) : L) = σ z.1
    have hr : (AlgEquiv.restrictNormalHom M.toIntermediateField τ ⟨z, hzM⟩ : S) = τ z :=
      AlgEquiv.restrictNormalHom_apply M.toIntermediateField τ ⟨z, hzM⟩
    rw [hr, TauCeti.separableClosureRestrictEquiv_symm_apply_coe]
  rw [hact] at hM
  exact hM

end ProfiniteGalois

end ValuationSubring

namespace AddValuation

open PaperLib.AddValuation

section GaloisTransitivity

section NormalRatFunc

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]

/-- If `L / K` is normal, then `RatFunc L / RatFunc K` (via `ratFuncBaseMap K L`) is normal. -/
theorem normal_ratFuncBaseMap :
    let _ : Algebra (RatFunc K) (RatFunc L) := (ratFuncBaseMap K L).toAlgebra
    Normal (RatFunc K) (RatFunc L) := by
  let _ : Algebra (RatFunc K) (RatFunc L) := (ratFuncBaseMap K L).toAlgebra
  have halg : Algebra.IsAlgebraic (RatFunc K) (RatFunc L) := isAlgebraic_ratFunc_baseMap K L
  refine { toIsAlgebraic := halg, splits' := fun z ↦ ?_ }
  let S : Set (RatFunc L) := Set.range (RatFunc.C : L →+* RatFunc L)
  have hsplit_S : ∀ x ∈ S, IsIntegral (RatFunc K) x ∧
      ((minpoly (RatFunc K) x).map (algebraMap (RatFunc K) (RatFunc L))).Splits := by
    rintro x ⟨b, rfl⟩
    have hint_b : IsIntegral K b := (inferInstance : Normal K L).isIntegral b
    have hkill : Polynomial.aeval (RatFunc.C b)
        ((minpoly K b).map (RatFunc.C : K →+* RatFunc K)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc K) (RatFunc L)).comp (RatFunc.C : K →+* RatFunc K) =
          (RatFunc.C : L →+* RatFunc L).comp (algebraMap K L) := by
        ext c
        change ratFuncBaseMap K L (RatFunc.C c) = RatFunc.C (algebraMap K L c)
        exact ratFuncBaseMap_C c
      rw [hcomp, ← Polynomial.hom_eval₂]
      change RatFunc.C (Polynomial.aeval b (minpoly K b)) = 0
      rw [minpoly.aeval K b, _root_.map_zero]
    have hdvd : minpoly (RatFunc K) (RatFunc.C b) ∣
        (minpoly K b).map (RatFunc.C : K →+* RatFunc K) :=
      minpoly.dvd (RatFunc K) (RatFunc.C b) hkill
    have hsplit_poly : (((minpoly K b).map (RatFunc.C : K →+* RatFunc K)).map
        (algebraMap (RatFunc K) (RatFunc L))).Splits := by
      rw [Polynomial.map_map]
      have hcomp : (algebraMap (RatFunc K) (RatFunc L)).comp (RatFunc.C : K →+* RatFunc K) =
          (RatFunc.C : L →+* RatFunc L).comp (algebraMap K L) := by
        ext c
        change ratFuncBaseMap K L (RatFunc.C c) = RatFunc.C (algebraMap K L c)
        exact ratFuncBaseMap_C c
      rw [hcomp, ← Polynomial.map_map]
      exact ((inferInstance : Normal K L).splits b).map (RatFunc.C : L →+* RatFunc L)
    refine ⟨(halg.isAlgebraic _).isIntegral,
      Polynomial.Splits.of_dvd hsplit_poly ?_ (Polynomial.map_dvd _ hdvd)⟩
    apply Polynomial.map_ne_zero
    exact Polynomial.map_ne_zero (minpoly.ne_zero hint_b)
  have hmem_adjoin : z ∈ IntermediateField.adjoin (RatFunc K) S := by
    have hpoly : ∀ p : L[X],
        algebraMap L[X] (RatFunc L) p ∈ IntermediateField.adjoin (RatFunc K) S := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [_root_.map_add]; exact add_mem ha hb
      | monomial n c =>
        rw [RatFunc.algebraMap_monomial, ← RatFunc.algebraMap_eq_C]
        refine mul_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩) ?_
        have hX : (RatFunc.X : RatFunc L) = algebraMap (RatFunc K) (RatFunc L) RatFunc.X := by
          change (RatFunc.X : RatFunc L) = ratFuncBaseMap K L RatFunc.X
          exact ratFuncBaseMap_X.symm
        rw [hX]
        exact pow_mem (IntermediateField.algebraMap_mem _ RatFunc.X) n
    rw [← RatFunc.num_div_denom z]
    exact div_mem (hpoly z.num) (hpoly z.denom)
  exact IntermediateField.splits_of_mem_adjoin (RatFunc K) (RatFunc L) hsplit_S hmem_adjoin

end NormalRatFunc

private lemma ratFunc_algEquiv_eq_mapRingEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] :
    let _ : Algebra (RatFunc K) (RatFunc L) := (ratFuncBaseMap K L).toAlgebra
    ∀ τ : RatFunc L ≃ₐ[RatFunc K] RatFunc L,
      ∃ σ : L ≃ₐ[K] L, τ.toRingEquiv = TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv := by
  intro _ τ
  have hC_mem : ∀ (e : RatFunc L ≃ₐ[RatFunc K] RatFunc L) (b : L),
      ∃ c : L, e (RatFunc.C b) = RatFunc.C c := by
    intro e b
    have hint := (inferInstance : Normal K L).isIntegral b
    let p := minpoly K b
    have hp := minpoly.aeval K b
    have hkill : Polynomial.eval₂ ((RatFunc.C : L →+* RatFunc L).comp (algebraMap K L))
        (e (RatFunc.C b)) p = 0 := by
      have hcomm : e.toRingHom.comp ((RatFunc.C : L →+* RatFunc L).comp (algebraMap K L)) =
          (RatFunc.C : L →+* RatFunc L).comp (algebraMap K L) := by
        ext k
        rw [RingHom.comp_apply, RingHom.comp_apply, ← ratFuncBaseMap_C]
        change e (algebraMap (RatFunc K) (RatFunc L) (RatFunc.C k)) =
          algebraMap (RatFunc K) (RatFunc L) (RatFunc.C k)
        exact e.commutes (RatFunc.C k)
      rw [← hcomm]
      change Polynomial.eval₂
          (RingHom.comp e.toRingHom ((RatFunc.C : L →+* RatFunc L).comp (algebraMap K L)))
          (e.toRingHom (RatFunc.C b)) p = 0
      rw [← Polynomial.hom_eval₂]
      have heval : Polynomial.eval₂ ((RatFunc.C : L →+* RatFunc L).comp (algebraMap K L))
          (RatFunc.C b) p = 0 := by
        rw [← Polynomial.hom_eval₂]
        change RatFunc.C (Polynomial.aeval b p) = 0
        rw [hp, RingHom.map_zero]
      rw [heval, RingHom.map_zero]
    have hsplit : (p.map (algebraMap K L)).Splits := (inferInstance : Normal K L).splits b
    rw [← Polynomial.eval_map, ← Polynomial.map_map (algebraMap K L) (RatFunc.C : L →+* RatFunc L),
      hsplit.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, mul_eq_zero] at hkill
    rcases hkill with hlc | hprod
    · exfalso
      have h0 : (p.map (algebraMap K L)).leadingCoeff = 0 := by
        exact (map_eq_zero_iff (RatFunc.C : L →+* RatFunc L)
          (RingHom.injective _)).mp hlc
      exact (Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.map_ne_zero (minpoly.ne_zero hint))) h0
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      obtain ⟨u, hu, hu0⟩ := hprod
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu0
      exact ⟨u, hu0⟩
  choose f hf using hC_mem τ
  choose g hg using hC_mem τ.symm
  have hC_inj : Function.Injective (RatFunc.C : L →+* RatFunc L) := RingHom.injective _
  let σ : L ≃ₐ[K] L :=
    { toFun := f
      invFun := g
      left_inv := fun b ↦ hC_inj <| by
        rw [← hg (f b), ← hf b, AlgEquiv.symm_apply_apply]
      right_inv := fun b ↦ hC_inj <| by
        rw [← hf (g b), ← hg b, AlgEquiv.apply_symm_apply]
      map_mul' := fun a b ↦ hC_inj <| by
        rw [← hf (a * b), _root_.map_mul (RatFunc.C : L →+* RatFunc L),
          _root_.map_mul (RatFunc.C : L →+* RatFunc L), ← hf a, ← hf b, _root_.map_mul]
      map_add' := fun a b ↦ hC_inj <| by
        rw [← hf (a + b), _root_.map_add (RatFunc.C : L →+* RatFunc L),
          _root_.map_add (RatFunc.C : L →+* RatFunc L), ← hf a, ← hf b, _root_.map_add]
      commutes' := fun c ↦ hC_inj <| by
        rw [← hf (algebraMap K L c), ← ratFuncBaseMap_C]
        exact τ.commutes (RatFunc.C c) }
  refine ⟨σ, RingEquiv.ext fun z ↦ ?_⟩
  have hpoly : ∀ p : L[X], τ (algebraMap L[X] (RatFunc L) p) =
      TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv (algebraMap L[X] (RatFunc L) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [_root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
    | monomial n c =>
      rw [RatFunc.algebraMap_monomial, _root_.map_mul, _root_.map_mul,
        _root_.map_pow, _root_.map_pow]
      have hX : τ (RatFunc.X : RatFunc L) = RatFunc.X := by
        have hX0 : (RatFunc.X : RatFunc L) = algebraMap (RatFunc K) (RatFunc L) RatFunc.X := by
          change (RatFunc.X : RatFunc L) = ratFuncBaseMap K L RatFunc.X
          exact ratFuncBaseMap_X.symm
        rw [hX0, τ.commutes]
      rw [hX, TauCeti.RatFunc.mapRingEquiv_X, TauCeti.RatFunc.mapRingEquiv_C]
      change τ (RatFunc.C c) * RatFunc.X ^ n = RatFunc.C (σ c) * RatFunc.X ^ n
      rw [hf c]
      rfl
  rw [← RatFunc.num_div_denom z]
  change τ (algebraMap L[X] (RatFunc L) z.num / algebraMap L[X] (RatFunc L) z.denom) =
    (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv)
      (algebraMap L[X] (RatFunc L) z.num / algebraMap L[X] (RatFunc L) z.denom)
  rw [map_div₀, map_div₀, hpoly z.num, hpoly z.denom]

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Profinite Galois transitivity for additive valuations**: in any normal extension `L / K`,
two `WithTop Γ`-valued valuations on `L` with the same restriction to `K` are conjugate under
`Gal(L / K)`. -/
theorem exists_algEquiv_comap_eq_of_normal [Normal K L]
    {w₁ w₂ : AddValuation L (WithTop Γ)}
    (h : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, w₂.comap (σ : L →+* L) = w₁ := by
  have : Algebra.IsAlgebraic K L := (inferInstance : Normal K L).toIsAlgebraic
  have hsub : w₁.valuationSubring.comap (algebraMap K L) =
      w₂.valuationSubring.comap (algebraMap K L) := by
    rw [← valuationSubring_comap, ← valuationSubring_comap, h]
  obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_comap_eq_of_normal hsub
  refine ⟨σ, (valuationSubring_eq_of_comap_eq (K := K) (L := L) ?_ ?_).symm⟩
  · ext c
    rw [comap_apply, comap_apply]
    change w₁ (algebraMap K L c) = w₂ (σ (algebraMap K L c))
    rw [σ.commutes, ← comap_apply (algebraMap K L) w₂, ← h, comap_apply]
  · rw [valuationSubring_comap, hσ]

/-- **Galois transitivity on `RatFunc L / RatFunc K`**: for normal `L / K`, any two valuations
on `RatFunc L` with the same restriction to `RatFunc K` are conjugate by the coefficient
automorphism induced by some `σ : L ≃ₐ[K] L`. -/
theorem exists_ratFunc_algEquiv_comap_eq_of_normal [Normal K L]
    {w₁ w₂ : AddValuation (RatFunc L) (WithTop Γ)}
    (h : w₁.comap (ratFuncBaseMap K L) = w₂.comap (ratFuncBaseMap K L)) :
    ∃ σ : L ≃ₐ[K] L, w₂.comap (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom = w₁ := by
  let _ : Algebra (RatFunc K) (RatFunc L) := (ratFuncBaseMap K L).toAlgebra
  have : Normal (RatFunc K) (RatFunc L) := normal_ratFuncBaseMap K L
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comap_eq_of_normal (K := RatFunc K) (L := RatFunc L) h
  obtain ⟨σ, hσ⟩ := ratFunc_algEquiv_eq_mapRingEquiv τ
  refine ⟨σ, ?_⟩
  change w₂.comap τ.toRingEquiv.toRingHom = w₁ at hτ
  rwa [hσ] at hτ

end GaloisTransitivity

section MinimalPair

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- `(a, γ)` is a *minimal pair of definition* for `(K(X) / K, w)` (relative to `vbar` on `L / K`)
if `monomialRatFunc vbar a γ` restricts to `w` on `RatFunc K` and `a` has minimal degree over `K`
among all elements `b : L` with `(γ : WithTop Γ) ≤ vbar (a - b)`. -/
@[expose] def IsMinimalPairOfDef (vbar : AddValuation L (WithTop Γ))
    (w : AddValuation (RatFunc K) (WithTop Γ)) (a : L) (γ : Γ) : Prop :=
  (monomialRatFunc vbar a γ).comap (ratFuncBaseMap K L) = w ∧
    ∀ b : L, (γ : WithTop Γ) ≤ vbar (a - b) → (minpoly K a).natDegree ≤ (minpoly K b).natDegree

theorem isMinimalPairOfDef_def (vbar : AddValuation L (WithTop Γ))
    (w : AddValuation (RatFunc K) (WithTop Γ)) (a : L) (γ : Γ) :
    IsMinimalPairOfDef vbar w a γ =
      ((monomialRatFunc vbar a γ).comap (ratFuncBaseMap K L) = w ∧
        ∀ b : L, (γ : WithTop Γ) ≤ vbar (a - b) →
          (minpoly K a).natDegree ≤ (minpoly K b).natDegree) :=
  rfl

theorem isMinimalPairOfDef_iff (vbar : AddValuation L (WithTop Γ))
    (w : AddValuation (RatFunc K) (WithTop Γ)) (a : L) (γ : Γ) :
    IsMinimalPairOfDef vbar w a γ ↔
      (monomialRatFunc vbar a γ).comap (ratFuncBaseMap K L) = w ∧
        ∀ b : L, (γ : WithTop Γ) ≤ vbar (a - b) →
          (minpoly K a).natDegree ≤ (minpoly K b).natDegree :=
  Iff.rfl

/-- Given a valuation-transcendental valuation `w` on `RatFunc K`, an `ℕ`-divisible value group
`Γ`, and a common extension `vbar` on an algebraically closed normal extension `L / K` extending
`w|_K`, there exists a common extension `monomialRatFunc vbar a γ` of `w` and `vbar` to
`RatFunc L` with `(a, γ)` a minimal pair of definition. -/
theorem exists_isMinimalPairOfDef [DivisibleBy Γ ℕ] [Normal K L] [IsAlgClosed L]
    (w : AddValuation (RatFunc K) (WithTop Γ)) (hw : w.IsValuationTranscendental)
    (vbar : AddValuation L (WithTop Γ))
    (hv : vbar.comap (algebraMap K L) = w.comap (algebraMap K (RatFunc K))) :
    ∃ (a : L) (γ : Γ), IsMinimalPairOfDef vbar w a γ := by
  classical
  let _ : Algebra (RatFunc K) (RatFunc L) := (ratFuncBaseMap K L).toAlgebra
  have : Algebra.IsAlgebraic (RatFunc K) (RatFunc L) := isAlgebraic_ratFunc_baseMap K L
  obtain ⟨w₀, hw₀⟩ := exists_comap_eq_of_isAlgebraic (K := RatFunc K) (L := RatFunc L) w
  have hv₀ : (w₀.comap (algebraMap L (RatFunc L))).comap (algebraMap K L) =
      vbar.comap (algebraMap K L) := by
    rw [hv]
    ext c
    simp only [comap_apply, RatFunc.algebraMap_eq_C]
    rw [← ratFuncBaseMap_C]
    change w₀ (algebraMap (RatFunc K) (RatFunc L) (RatFunc.C c)) = w (RatFunc.C c)
    rw [← comap_apply (algebraMap (RatFunc K) (RatFunc L)) w₀, hw₀]
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comap_eq_of_normal (K := K) (L := L) hv₀.symm
  let wbar : AddValuation (RatFunc L) (WithTop Γ) :=
    w₀.comap (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom
  have hwbar_com : wbar.comap (ratFuncBaseMap K L) = w := by
    ext x
    change w₀ (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv (ratFuncBaseMap K L x)) = w x
    have hfix : TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv (ratFuncBaseMap K L x) =
        ratFuncBaseMap K L x := by
      have hcomm : (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom.comp
          (ratFuncBaseMap K L) = ratFuncBaseMap K L := by
        refine IsFractionRing.ringHom_ext (A := K[X]) fun p ↦ ?_
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          ratFuncBaseMap_algebraMap, TauCeti.RatFunc.mapRingEquiv_algebraMap]
        congr 1
        ext n
        simp [σ.commutes]
      exact DFunLike.congr_fun hcomm x
    rw [hfix]
    change (w₀.comap (algebraMap (RatFunc K) (RatFunc L))) x = w x
    rw [hw₀]
  have hwbar_vbar : wbar.comap (algebraMap L (RatFunc L)) = vbar := by
    ext b
    rw [comap_apply, RatFunc.algebraMap_eq_C]
    change w₀ (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv (RatFunc.C b)) = vbar b
    rw [TauCeti.RatFunc.mapRingEquiv_C, ← RatFunc.algebraMap_eq_C,
      ← comap_apply (algebraMap L (RatFunc L)) w₀]
    exact DFunLike.congr_fun hσ b
  have hwbar_tr : wbar.IsValuationTranscendental :=
    (isValuationTranscendental_iff_of_algebraic hwbar_com).mpr hw
  obtain ⟨a₀, γ, hmon⟩ := (isValuationTranscendental_iff_exists_monomialRatFunc wbar).mp hwbar_tr
  rw [hwbar_vbar] at hmon
  let P : ℕ → Prop := fun d ↦
    ∃ b : L, (γ : WithTop Γ) ≤ vbar (a₀ - b) ∧ (minpoly K b).natDegree = d
  have hP : ∃ d : ℕ, P d := ⟨(minpoly K a₀).natDegree, a₀, by simp, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨a, ha_le, ha_deg⟩ := Nat.find_spec hP
  have hmon_a : monomialRatFunc vbar a γ = monomialRatFunc vbar a₀ γ := by
    have ha_le' : (γ : WithTop Γ) ≤ vbar (a - a₀) := by
      rw [← neg_sub a₀ a, vbar.map_neg]
      exact ha_le
    exact (monomialRatFunc_eq_iff vbar a a₀ γ γ).mpr ⟨rfl, ha_le'⟩
  refine ⟨a, γ, ?_, fun b hb ↦ ?_⟩
  · rw [hmon_a, ← hmon, hwbar_com]
  · have hb0 : (γ : WithTop Γ) ≤ vbar (a₀ - b) := by
      have htri : min (vbar (a₀ - a)) (vbar (a - b)) ≤ vbar ((a₀ - a) + (a - b)) :=
        vbar.map_add _ _
      have hsub : (a₀ - a) + (a - b) = a₀ - b := by ring
      rw [hsub] at htri
      exact le_trans (le_min ha_le hb) htri
    rw [ha_deg]
    exact Nat.find_min' hP ⟨b, hb0, rfl⟩

/-- Every polynomial `g : K[X]` with `g.degree < (minpoly K a).degree` for a minimal pair `(a, γ)`
satisfies `w (algebraMap K[X] (RatFunc K) g) = vbar (g.aeval a)`. -/
theorem monomialRatFunc_eval_eq_of_isMinimalPairOfDef [IsAlgClosed L]
    {vbar : AddValuation L (WithTop Γ)} {w : AddValuation (RatFunc K) (WithTop Γ)}
    {a : L} {γ : Γ} (hmin : IsMinimalPairOfDef vbar w a γ) {g : K[X]}
    (hdeg : g.degree < (minpoly K a).degree) :
    w (algebraMap K[X] (RatFunc K) g) = vbar (Polynomial.aeval a g) := by
  by_cases hg0 : g = 0
  · simp [hg0, AddValuation.map_zero]
  · have hw_eq : w = (monomialRatFunc vbar a γ).comap (ratFuncBaseMap K L) := hmin.1.symm
    rw [hw_eq, comap_apply, ratFuncBaseMap_algebraMap, monomialRatFunc_algebraMap]
    let gp : L[X] := g.map (algebraMap K L)
    have hgp0 : gp ≠ 0 := Polynomial.map_ne_zero hg0
    have hsplit : gp.Splits := IsAlgClosed.splits gp
    have hlt_roots : ∀ z ∈ gp.roots, vbar (a - z) < (γ : WithTop Γ) := fun z hz ↦ by
      by_contra hnot
      rw [not_lt] at hnot
      have hdeg_le := hmin.2 z hnot
      have hgz : Polynomial.aeval z g = 0 := by
        have hr := (Polynomial.mem_roots hgp0).mp hz
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
      have hdvd : minpoly K z ∣ g := minpoly.dvd K z hgz
      have hz_le : (minpoly K z).natDegree ≤ g.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hg0
      have ha_lt : g.natDegree < (minpoly K a).natDegree :=
        Polynomial.natDegree_lt_natDegree hg0 hdeg
      omega
    have hprod_eval : ∀ s : Multiset L, (∀ z ∈ s, vbar (a - z) < (γ : WithTop Γ)) →
        (linearExtension vbar a (γ : WithTop Γ))
            (s.map fun z ↦ Polynomial.X - Polynomial.C z).prod =
          vbar ((s.map fun z ↦ Polynomial.X - Polynomial.C z).prod.eval a) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C,
          (linearExtension vbar a (γ : WithTop Γ)).map_mul, vbar.map_mul,
          ih (fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))]
        congr 1
        have heq : Polynomial.X - Polynomial.C z =
            (Polynomial.X - Polynomial.C a) + Polynomial.C (a - z) := by
          rw [Polynomial.C_sub]; ring
        have hlt : vbar (a - z) < (γ : WithTop Γ) := hs z (Multiset.mem_cons_self z s)
        rw [heq, (linearExtension vbar a (γ : WithTop Γ)).map_add_eq_of_lt_right
          (by rw [linearExtension_C, linearExtension_self]; exact hlt), linearExtension_C]
    have hlin : (linearExtension vbar a (γ : WithTop Γ)) gp = vbar (gp.eval a) := by
      conv_lhs => rw [hsplit.eq_prod_roots]
      conv_rhs => rw [hsplit.eq_prod_roots]
      rw [(linearExtension vbar a (γ : WithTop Γ)).map_mul, linearExtension_C,
        Polynomial.eval_mul, Polynomial.eval_C, vbar.map_mul, hprod_eval gp.roots hlt_roots]
    rw [hlin, Polynomial.eval_map, Polynomial.aeval_def]

private lemma add_lt_add_of_lt_of_le_withTop {a b c d : WithTop Γ}
    (hab : a < b) (hcd : c ≤ d) (hc : c ≠ ⊤) : a + c < b + d := by
  lift c to Γ using hc
  have ha : a ≠ ⊤ := hab.ne_top
  lift a to Γ using ha
  cases d with
  | top => rw [add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
  | coe d =>
    cases b with
    | top => rw [top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hab) (WithTop.coe_le_coe.mp hcd)

private lemma add_lt_add_of_le_of_lt_withTop {a b c d : WithTop Γ}
    (hab : a ≤ b) (hcd : c < d) (ha : a ≠ ⊤) : a + c < b + d := by
  rw [add_comm a c, add_comm b d]
  exact add_lt_add_of_lt_of_le_withTop hcd hab ha

private lemma lt_of_add_lt_add_right_withTop {a b c : WithTop Γ} (hc : c ≠ ⊤)
    (h : a + c < b + c) : a < b := by
  lift c to Γ using hc
  cases a with
  | top => simp at h
  | coe a =>
    cases b with
    | top => exact WithTop.coe_lt_top _
    | coe b =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
      exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_right h)

private lemma le_val_sum_add_withTop {ι : Type*} (vbar : AddValuation L (WithTop Γ))
    {s : Finset ι} {t : ι → L} {w : Γ} {c : WithTop Γ}
    (ht : ∀ x ∈ s, (w : WithTop Γ) ≤ vbar (t x) + c) :
    (w : WithTop Γ) ≤ vbar (∑ x ∈ s, t x) + c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image (fun x ↦ vbar (t x)) hs
    exact (ht x₀ hx₀).trans (add_le_add (vbar.map_le_sum fun x hx ↦ hmin x hx) le_rfl)

private lemma lt_val_sum_add_withTop {ι : Type*} (vbar : AddValuation L (WithTop Γ))
    {s : Finset ι} {t : ι → L} {w : Γ} {c : WithTop Γ}
    (ht : ∀ x ∈ s, (w : WithTop Γ) < vbar (t x) + c) :
    (w : WithTop Γ) < vbar (∑ x ∈ s, t x) + c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [WithTop.coe_lt_top]
  · obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image (fun x ↦ vbar (t x)) hs
    exact (ht x₀ hx₀).trans_le (add_le_add (vbar.map_le_sum fun x hx ↦ hmin x hx) le_rfl)

private def hasMinWeightAt (vbar : AddValuation L (WithTop Γ)) (P : L[X]) (γ : Γ)
    (j₀ : ℕ) (w : Γ) : Prop :=
  (∀ j < j₀, (w : WithTop Γ) < vbar (P.coeff j) + j • (γ : WithTop Γ)) ∧
    vbar (P.coeff j₀) + j₀ • (γ : WithTop Γ) = (w : WithTop Γ) ∧
    ∀ j, (w : WithTop Γ) ≤ vbar (P.coeff j) + j • (γ : WithTop Γ)

private lemma hasMinWeightAt_one (vbar : AddValuation L (WithTop Γ)) (γ : Γ) :
    hasMinWeightAt vbar (1 : L[X]) γ 0 0 := by
  refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), by simp, fun j ↦ ?_⟩
  cases j with
  | zero => simp
  | succ j => simp [Polynomial.coeff_one, AddValuation.map_zero]

private lemma hasMinWeightAt_mul {P₁ P₂ : L[X]} {γ w₁ w₂ : Γ} {j₁ j₂ : ℕ}
    (vbar : AddValuation L (WithTop Γ))
    (h₁ : hasMinWeightAt vbar P₁ γ j₁ w₁) (h₂ : hasMinWeightAt vbar P₂ γ j₂ w₂) :
    hasMinWeightAt vbar (P₁ * P₂) γ (j₁ + j₂) (w₁ + w₂) := by
  have hterm : ∀ k a b : ℕ, a + b = k →
      ((w₁ + w₂ : Γ) : WithTop Γ) ≤ vbar (P₁.coeff a * P₂.coeff b) + k • (γ : WithTop Γ) ∧
        ((a < j₁ ∨ b < j₂) →
          ((w₁ + w₂ : Γ) : WithTop Γ) < vbar (P₁.coeff a * P₂.coeff b) + k • (γ : WithTop Γ)) := by
    intro k a b hab
    have hadd : vbar (P₁.coeff a * P₂.coeff b) + k • (γ : WithTop Γ) =
        (vbar (P₁.coeff a) + a • (γ : WithTop Γ)) +
          (vbar (P₂.coeff b) + b • (γ : WithTop Γ)) := by
      rw [vbar.map_mul, ← hab, add_nsmul]
      ac_rfl
    have hle : ((w₁ + w₂ : Γ) : WithTop Γ) ≤
        vbar (P₁.coeff a * P₂.coeff b) + k • (γ : WithTop Γ) := by
      rw [hadd, WithTop.coe_add]
      exact add_le_add (h₁.2.2 a) (h₂.2.2 b)
    refine ⟨hle, fun hlt ↦ ?_⟩
    rw [hadd, WithTop.coe_add]
    rcases hlt with ha_lt | hb_lt
    · exact add_lt_add_of_lt_of_le_withTop (h₁.1 a ha_lt) (h₂.2.2 b) WithTop.coe_ne_top
    · exact add_lt_add_of_le_of_lt_withTop (h₁.2.2 a) (h₂.1 b hb_lt) WithTop.coe_ne_top
  refine ⟨fun k hk ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [Polynomial.coeff_mul]
    refine lt_val_sum_add_withTop vbar fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact (hterm k ab.1 ab.2 hab').2 (by omega)
  · have hj_val : vbar (P₁.coeff j₁ * P₂.coeff j₂) + (j₁ + j₂) • (γ : WithTop Γ) =
        ((w₁ + w₂ : Γ) : WithTop Γ) := by
      rw [vbar.map_mul, add_nsmul,
        show vbar (P₁.coeff j₁) + vbar (P₂.coeff j₂) +
            (j₁ • (γ : WithTop Γ) + j₂ • (γ : WithTop Γ)) =
          (vbar (P₁.coeff j₁) + j₁ • (γ : WithTop Γ)) +
            (vbar (P₂.coeff j₂) + j₂ • (γ : WithTop Γ)) by ac_rfl,
        h₁.2.1, h₂.2.1, WithTop.coe_add]
    have hγ_fin : (j₁ + j₂) • (γ : WithTop Γ) ≠ ⊤ := by
      rw [← WithTop.coe_nsmul]
      exact WithTop.coe_ne_top
    have hsum_eq : vbar ((P₁ * P₂).coeff (j₁ + j₂)) = vbar (P₁.coeff j₁ * P₂.coeff j₂) := by
      rw [Polynomial.coeff_mul]
      refine vbar.map_sum_eq_of_lt
          ((Finset.HasAntidiagonal.mem_antidiagonal (a := (j₁, j₂)) (n := j₁ + j₂)).mpr rfl)
          fun ab hab hne ↦ ?_
      have hab' : ab.1 + ab.2 = j₁ + j₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hlt_ab : ab.1 < j₁ ∨ ab.2 < j₂ := by
        have hnot : ¬ (ab.1 = j₁ ∧ ab.2 = j₂) := fun h ↦ hne (Prod.ext h.1 h.2)
        omega
      have hstrict := (hterm (j₁ + j₂) ab.1 ab.2 hab').2 hlt_ab
      rw [← hj_val] at hstrict
      exact lt_of_add_lt_add_right_withTop hγ_fin hstrict
    rw [hsum_eq, hj_val]
  · rw [Polynomial.coeff_mul]
    refine le_val_sum_add_withTop vbar fun ab hab ↦ ?_
    exact (hterm k ab.1 ab.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)).1

private lemma hasMinWeightAt_pow {P : L[X]} {γ w : Γ} {j₀ : ℕ}
    (vbar : AddValuation L (WithTop Γ)) (h : hasMinWeightAt vbar P γ j₀ w) (n : ℕ) :
    hasMinWeightAt vbar (P ^ n) γ (n * j₀) (n • w) := by
  induction n with
  | zero => simpa using hasMinWeightAt_one vbar γ
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, succ_nsmul]
    exact hasMinWeightAt_mul vbar ih h

private lemma linearExtension_le_taylor_coeff (vbar : AddValuation L (WithTop Γ)) (a : L)
    (γ : Γ) (P : L[X]) (j : ℕ) :
    linearExtension vbar a (γ : WithTop Γ) P ≤
      vbar ((P.taylor a).coeff j) + j • (γ : WithTop Γ) := by
  by_cases hj : j ≤ P.natDegree
  · rw [linearExtension_eq_inf_coeff, ← Polynomial.taylor_apply]
    exact Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · have hlt : (P.taylor a).natDegree < j := by
      rw [Polynomial.natDegree_taylor]
      exact lt_of_not_ge hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, vbar.map_zero, WithTop.top_add]
    exact le_top

private lemma exists_hasMinWeightAt_taylor (vbar : AddValuation L (WithTop Γ)) (a : L) (γ : Γ)
    {P : L[X]} (hP0 : P ≠ 0) :
    ∃ (j₀ : ℕ) (w : Γ),
      (w : WithTop Γ) = linearExtension vbar a (γ : WithTop Γ) P ∧
      hasMinWeightAt vbar (P.taylor a) γ j₀ w := by
  classical
  have hfin : linearExtension vbar a (γ : WithTop Γ) P ≠ ⊤ := by
    rw [← monomialRatFunc_algebraMap]
    refine (monomialRatFunc vbar a γ).ne_top_iff.mpr ?_
    exact (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hP0
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hfin
  let s := Finset.range (P.natDegree + 1)
  have hs : s.Nonempty := Finset.nonempty_range_add_one
  let φ : ℕ → WithTop Γ := fun j ↦ vbar ((P.taylor a).coeff j) + j • (γ : WithTop Γ)
  obtain ⟨k, hk, hkmin⟩ := s.exists_min_image φ hs
  have hinf : (w : WithTop Γ) = φ k := by
    rw [hw, linearExtension_eq_inf_coeff]
    change s.inf φ = φ k
    exact le_antisymm (Finset.inf_le hk) (Finset.le_inf_iff.mpr fun j hj ↦ hkmin j hj)
  have hex : ∃ j : ℕ, φ j = (w : WithTop Γ) := ⟨k, hinf.symm⟩
  let j₀ := Nat.find hex
  refine ⟨j₀, w, hw, fun j hj ↦ ?_, Nat.find_spec hex, fun j ↦ ?_⟩
  · have hle : (w : WithTop Γ) ≤ φ j := hw.trans_le (linearExtension_le_taylor_coeff vbar a γ P j)
    have hne : φ j ≠ (w : WithTop Γ) := fun heq ↦ Nat.find_min hex hj heq
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · exact hw.trans_le (linearExtension_le_taylor_coeff vbar a γ P j)

/-- **Alexandru–Popescu–Zaharescu (1988), Theorem 2.1**: For any minimal pair of definition
`(a, γ)` for `(K(X)/K, w)` with `Q := minpoly K a`, the valuation `w` on `K[X]` coincides with
its `Q`-truncation `w_Q`. -/
theorem truncation_minpoly_eq_of_isMinimalPairOfDef
    [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    {vbar : AddValuation L (WithTop Γ)} {w : AddValuation (RatFunc K) (WithTop Γ)}
    {a : L} {γ : Γ} (hmin : IsMinimalPairOfDef vbar w a γ) (f : K[X]) :
    w (algebraMap K[X] (RatFunc K) f) =
      truncation (w.comap (algebraMap K[X] (RatFunc K))) (minpoly K a) f := by
  classical
  let Q := minpoly K a
  let vK := w.comap (algebraMap K[X] (RatFunc K))
  have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hQm : Q.Monic := minpoly.monic hint
  have hQpos : 0 < Q.natDegree := minpoly.natDegree_pos hint
  have hQ0 : Q ≠ 0 := minpoly.ne_zero hint
  change vK f = truncation vK Q f
  by_cases hf0 : f = 0
  · subst hf0
    simp [truncation_def, PaperLib.Polynomial.weightedMin_zero]
  · have hle : truncation vK Q f ≤ vK f := truncation_le vK hQm hQpos f
    have hvK_lin : ∀ p : K[X],
        vK p = linearExtension vbar a (γ : WithTop Γ) (p.map (algebraMap K L)) := fun p ↦ by
      change w (algebraMap K[X] (RatFunc K) p) = _
      rw [← hmin.1, comap_apply, ratFuncBaseMap_algebraMap, monomialRatFunc_algebraMap]
    have hvK_ne_top : ∀ {p : K[X]}, p ≠ 0 → vK p ≠ ⊤ := fun {p} hp0 ↦ by
      change w (algebraMap K[X] (RatFunc K) p) ≠ ⊤
      exact w.ne_top_iff.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hp0)
    let r := PaperLib.Polynomial.expansionDeg Q f
    let fi := PaperLib.Polynomial.expansionCoeff Q f
    have hfr0 : fi r ≠ 0 := PaperLib.Polynomial.expansionCoeff_expansionDeg_ne_zero hQm hQpos hf0
    have htr_ne_top : truncation vK Q f ≠ ⊤ := by
      have hterm : vK (fi r) + r • vK Q ≠ ⊤ := by
        refine WithTop.add_ne_top.mpr ⟨hvK_ne_top hfr0, ?_⟩
        obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (hvK_ne_top hQ0)
        rw [← hα, ← WithTop.coe_nsmul]
        exact WithTop.coe_ne_top
      refine ne_top_of_le_ne_top hterm ?_
      rw [truncation_def, PaperLib.Polynomial.weightedMin_def]
      exact Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self r))
    obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.mp htr_ne_top
    let s := Finset.range (r + 1)
    have hs : s.Nonempty := Finset.nonempty_range_add_one
    let ψ : ℕ → WithTop Γ := fun i ↦ vK (fi i) + i • vK Q
    obtain ⟨i₁, hi₁, hi₁min⟩ := s.exists_min_image ψ hs
    have hinf_eq : (μ : WithTop Γ) = ψ i₁ := by
      rw [hμ, truncation_def, PaperLib.Polynomial.weightedMin_def]
      change s.inf ψ = ψ i₁
      exact le_antisymm (Finset.inf_le hi₁) (Finset.le_inf_iff.mpr fun i hi ↦ hi₁min i hi)
    have hex_i : ∃ i : ℕ, i ≤ r ∧ ψ i = (μ : WithTop Γ) :=
      ⟨i₁, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁), hinf_eq.symm⟩
    let i₀ := Nat.find hex_i
    obtain ⟨hi₀_le, hi₀_eq⟩ := Nat.find_spec hex_i
    have hi₀_lt : ∀ i < i₀, (μ : WithTop Γ) < ψ i := fun i hilt ↦ by
      have hle_i : (μ : WithTop Γ) ≤ ψ i := by
        rw [hμ, truncation_def, PaperLib.Polynomial.weightedMin_def]
        exact Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_of_le (hilt.le.trans hi₀_le)))
      have hne_i : ψ i ≠ (μ : WithTop Γ) :=
        fun heq ↦ Nat.find_min hex_i hilt ⟨hilt.le.trans hi₀_le, heq⟩
      exact lt_of_le_of_ne hle_i (Ne.symm hne_i)
    have hQp0 : Q.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hQ0
    obtain ⟨j₀, wQ, hwQ_eq, hminQ⟩ := exists_hasMinWeightAt_taylor vbar a γ hQp0
    have hwQ_vK : (wQ : WithTop Γ) = vK Q := hwQ_eq.trans (hvK_lin Q).symm
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := by omega
      have h0eq := hminQ.2.1
      rw [hj0, Polynomial.taylor_coeff_zero, Polynomial.eval_map, ← Polynomial.aeval_def,
        minpoly.aeval K a, vbar.map_zero, zero_smul, add_zero] at h0eq
      exact WithTop.top_ne_coe h0eq
    let k := i₀ * j₀
    have hγk_fin : k • (γ : WithTop Γ) ≠ ⊤ := by
      rw [← WithTop.coe_nsmul]
      exact WithTop.coe_ne_top
    let T : ℕ → L[X] := fun i ↦ ((fi i * Q ^ i).map (algebraMap K L)).taylor a
    have hT_eq : ∀ i, T i =
        ((fi i).map (algebraMap K L)).taylor a * ((Q.map (algebraMap K L)).taylor a) ^ i := by
      intro i
      dsimp only [T]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.taylor_mul, Polynomial.taylor_pow]
    have hmin_term : ∀ i, fi i ≠ 0 → ∃ wi : Γ, (wi : WithTop Γ) = vK (fi i) ∧
        hasMinWeightAt vbar (T i) γ (i * j₀) (wi + i • wQ) := fun i hfi0 ↦ by
      obtain ⟨wi, hwi⟩ := WithTop.ne_top_iff_exists.mp (hvK_ne_top hfi0)
      have hdeg_fi : (fi i).degree < Q.degree :=
        PaperLib.Polynomial.degree_expansionCoeff_lt hQm hQpos f i
      have heval_fi : vK (fi i) = vbar (Polynomial.aeval a (fi i)) :=
        monomialRatFunc_eval_eq_of_isMinimalPairOfDef hmin hdeg_fi
      have hmin_fi : hasMinWeightAt vbar (((fi i).map (algebraMap K L)).taylor a) γ 0 wi := by
        refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_, fun j ↦ ?_⟩
        · rw [Polynomial.taylor_coeff_zero, Polynomial.eval_map, ← Polynomial.aeval_def,
            zero_smul, add_zero, ← heval_fi, hwi]
        · rw [hwi, hvK_lin (fi i)]
          exact linearExtension_le_taylor_coeff vbar a γ ((fi i).map (algebraMap K L)) j
      refine ⟨wi, hwi, ?_⟩
      rw [hT_eq i, ← zero_add (i * j₀)]
      exact hasMinWeightAt_mul vbar hmin_fi (hasMinWeightAt_pow vbar hminQ i)
    have hfi0_ne : fi i₀ ≠ 0 := by
      intro h0
      have htop : ψ i₀ = ⊤ := by simp [ψ, h0]
      rw [hi₀_eq] at htop
      exact WithTop.coe_ne_top htop
    obtain ⟨wi₀, hwi₀, hmin_i₀⟩ := hmin_term i₀ hfi0_ne
    have hi₀_at_k : vbar ((T i₀).coeff k) + k • (γ : WithTop Γ) = (μ : WithTop Γ) := by
      calc vbar ((T i₀).coeff k) + k • (γ : WithTop Γ)
          = ((wi₀ + i₀ • wQ : Γ) : WithTop Γ) := hmin_i₀.2.1
        _ = (wi₀ : WithTop Γ) + i₀ • (wQ : WithTop Γ) := by rw [WithTop.coe_add, WithTop.coe_nsmul]
        _ = vK (fi i₀) + i₀ • vK Q := by rw [hwi₀, hwQ_vK]
        _ = (μ : WithTop Γ) := hi₀_eq
    have hother : ∀ i ∈ s, i ≠ i₀ →
        (μ : WithTop Γ) < vbar ((T i).coeff k) + k • (γ : WithTop Γ) := by
      intro i hi hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_k : ψ i ≤ vbar ((T i).coeff k) + k • (γ : WithTop Γ) := by
          have hlin_term : ψ i = linearExtension vbar a (γ : WithTop Γ)
              ((fi i * Q ^ i).map (algebraMap K L)) := by
            dsimp only [ψ]
            rw [hvK_lin (fi i), hvK_lin Q, Polynomial.map_mul, Polynomial.map_pow,
              (linearExtension vbar a (γ : WithTop Γ)).map_mul, map_pow]
          rw [hlin_term]
          exact linearExtension_le_taylor_coeff vbar a γ ((fi i * Q ^ i).map (algebraMap K L)) k
        exact lt_of_lt_of_le (hi₀_lt i hlt) hle_k
      · by_cases hfi0 : fi i = 0
        · simp [T, hfi0, WithTop.coe_lt_top]
        · obtain ⟨wi, hwi, hmin_i⟩ := hmin_term i hfi0
          have hk_lt : k < i * j₀ := Nat.mul_lt_mul_of_pos_right hgt hj₀_pos
          have hle_mu : (μ : WithTop Γ) ≤ ((wi + i • wQ : Γ) : WithTop Γ) := by
            rw [hμ, truncation_def, PaperLib.Polynomial.weightedMin_def, WithTop.coe_add,
              WithTop.coe_nsmul, hwi, hwQ_vK]
            exact Finset.inf_le hi
          exact lt_of_le_of_lt hle_mu (hmin_i.1 k hk_lt)
    have hcoeff_lt : ∀ i ∈ s, i ≠ i₀ → vbar ((T i₀).coeff k) < vbar ((T i).coeff k) := by
      intro i hi hne
      refine lt_of_add_lt_add_right_withTop hγk_fin ?_
      rw [hi₀_at_k]
      exact hother i hi hne
    have hFsum : ((f.map (algebraMap K L)).taylor a).coeff k = ∑ i ∈ s, (T i).coeff k := by
      conv_lhs => rw [← PaperLib.Polynomial.sum_range_expansionDeg_succ hQm hQpos f]
      rw [Polynomial.map_sum, map_sum]
      change (Polynomial.lcoeff L k) (∑ i ∈ s, T i) = ∑ i ∈ s, (Polynomial.lcoeff L k) (T i)
      exact _root_.map_sum (Polynomial.lcoeff L k) _ _
    have hval_coeff : vbar (((f.map (algebraMap K L)).taylor a).coeff k) =
        vbar ((T i₀).coeff k) := by
      rw [hFsum]
      exact vbar.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀_le)) hcoeff_lt
    have hge : vK f ≤ truncation vK Q f := by
      rw [hvK_lin f, ← hμ, ← hi₀_at_k, ← hval_coeff]
      exact linearExtension_le_taylor_coeff vbar a γ (f.map (algebraMap K L)) k
    exact le_antisymm hge hle

/-- Corollary of `truncation_minpoly_eq_of_isMinimalPairOfDef` expressing `w(f)` in terms of
evaluations `vbar (f_i(a))` at the minimal center `a`. -/
theorem truncation_minpoly_eq_inf_eval_of_isMinimalPairOfDef
    [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    {vbar : AddValuation L (WithTop Γ)} {w : AddValuation (RatFunc K) (WithTop Γ)}
    {a : L} {γ : Γ} (hmin : IsMinimalPairOfDef vbar w a γ) (f : K[X]) :
    w (algebraMap K[X] (RatFunc K) f) =
      (Finset.range (PaperLib.Polynomial.expansionDeg (minpoly K a) f + 1)).inf fun i ↦
        vbar (Polynomial.aeval a (PaperLib.Polynomial.expansionCoeff (minpoly K a) f i)) +
          i • w (algebraMap K[X] (RatFunc K) (minpoly K a)) := by
  rw [truncation_minpoly_eq_of_isMinimalPairOfDef hmin f, truncation_def,
    PaperLib.Polynomial.weightedMin_def]
  refine Finset.inf_congr rfl fun i _ ↦ ?_
  have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hdeg :
      (PaperLib.Polynomial.expansionCoeff (minpoly K a) f i).degree < (minpoly K a).degree :=
    PaperLib.Polynomial.degree_expansionCoeff_lt (minpoly.monic hint) (minpoly.natDegree_pos hint)
      f i
  congr 1
  exact monomialRatFunc_eval_eq_of_isMinimalPairOfDef hmin hdeg

/-- **Alexandru–Popescu–Zaharescu (1990a), Theorem 2.2**: Two valuation-transcendental extensions
`w₁, w₂` of `vbar` to `RatFunc L` restrict to the same valuation on `RatFunc K` if and only if
they admit minimal pairs of definition `(a₁, γ₁)` and `(a₂, γ₂)` with `γ₁ = γ₂`,
`minpoly K a₁ = minpoly K a₂`, and `vbar (f.aeval a₁) = vbar (f.aeval a₂)` for all `f : K[X]`
with `f.degree < (minpoly K a₁).degree`. -/
theorem monomialRatFunc_comap_eq_iff_apz [Normal K L] [IsAlgClosed L]
    {vbar : AddValuation L (WithTop Γ)} {w₁ w₂ : AddValuation (RatFunc L) (WithTop Γ)}
    (hw₁ : w₁.IsValuationTranscendental) (_hw₂ : w₂.IsValuationTranscendental)
    (hv₁ : w₁.comap (algebraMap L (RatFunc L)) = vbar)
    (hv₂ : w₂.comap (algebraMap L (RatFunc L)) = vbar) :
    w₁.comap (ratFuncBaseMap K L) = w₂.comap (ratFuncBaseMap K L) ↔
      ∃ (a₁ a₂ : L) (γ₁ γ₂ : Γ),
        w₁ = monomialRatFunc vbar a₁ γ₁ ∧
        w₂ = monomialRatFunc vbar a₂ γ₂ ∧
        IsMinimalPairOfDef vbar (w₁.comap (ratFuncBaseMap K L)) a₁ γ₁ ∧
        IsMinimalPairOfDef vbar (w₂.comap (ratFuncBaseMap K L)) a₂ γ₂ ∧
        γ₁ = γ₂ ∧ minpoly K a₁ = minpoly K a₂ ∧
        ∀ f : K[X], f.degree < (minpoly K a₁).degree →
          vbar (Polynomial.aeval a₁ f) = vbar (Polynomial.aeval a₂ f) := by
  classical
  constructor
  · intro hcom
    obtain ⟨a₁₀, γ₁, hw₁_mon⟩ := (isValuationTranscendental_iff_exists_monomialRatFunc w₁).mp hw₁
    rw [hv₁] at hw₁_mon
    let P : ℕ → Prop := fun d ↦
      ∃ b : L, (γ₁ : WithTop Γ) ≤ vbar (a₁₀ - b) ∧ (minpoly K b).natDegree = d
    have hP : ∃ d : ℕ, P d := ⟨(minpoly K a₁₀).natDegree, a₁₀, by simp, rfl⟩
    obtain ⟨a₁, ha₁_le, ha₁_deg⟩ := Nat.find_spec hP
    have hw₁_eq : w₁ = monomialRatFunc vbar a₁ γ₁ := by
      rw [hw₁_mon]
      exact (monomialRatFunc_eq_iff vbar a₁₀ a₁ γ₁ γ₁).mpr
        ⟨rfl, by simpa [sub_eq_add_neg] using ha₁_le⟩
    have hmin₁ : IsMinimalPairOfDef vbar (w₁.comap (ratFuncBaseMap K L)) a₁ γ₁ := by
      refine ⟨by rw [← hw₁_eq], fun b hb ↦ ?_⟩
      have hb0 : (γ₁ : WithTop Γ) ≤ vbar (a₁₀ - b) := by
        have htri : min (vbar (a₁₀ - a₁)) (vbar (a₁ - b)) ≤ vbar ((a₁₀ - a₁) + (a₁ - b)) :=
          vbar.map_add _ _
        have hsub : (a₁₀ - a₁) + (a₁ - b) = a₁₀ - b := by ring
        rw [hsub] at htri
        exact le_trans (le_min ha₁_le hb) htri
      rw [ha₁_deg]
      exact Nat.find_min' hP ⟨b, hb0, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_ratFunc_algEquiv_comap_eq_of_normal hcom
    have hvσ : vbar.comap σ.toRingHom = vbar := by
      ext b
      rw [comap_apply]
      change vbar (σ b) = vbar b
      conv_lhs => rw [← hv₂, comap_apply, RatFunc.algebraMap_eq_C]
      change w₂ (RatFunc.C (σ.toRingEquiv b)) = vbar b
      rw [← TauCeti.RatFunc.mapRingEquiv_C σ.toRingEquiv b]
      change (w₂.comap (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom) (RatFunc.C b) =
        vbar b
      rw [hσ, ← RatFunc.algebraMap_eq_C, ← comap_apply (algebraMap L (RatFunc L)) w₁, hv₁]
    let a₂ := σ a₁
    have hw₂_eq : w₂ = monomialRatFunc vbar a₂ γ₁ := by
      have hconj : (monomialRatFunc vbar a₂ γ₁).comap
          (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom =
          w₂.comap (TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).toRingHom := by
        rw [comap_mapRingEquiv_monomialRatFunc vbar a₂ γ₁ hvσ]
        change monomialRatFunc vbar (σ.symm a₂) γ₁ = _
        rw [show σ.symm a₂ = a₁ from σ.symm_apply_apply a₁, ← hw₁_eq, ← hσ]
      ext z
      have hz := DFunLike.congr_fun hconj ((TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).symm z)
      rw [comap_apply, comap_apply] at hz
      change (monomialRatFunc vbar a₂ γ₁) ((TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv)
          ((TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).symm z)) =
        w₂ ((TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv)
          ((TauCeti.RatFunc.mapRingEquiv σ.toRingEquiv).symm z)) at hz
      rw [RingEquiv.apply_symm_apply] at hz
      exact hz.symm
    have hvσ_symm : vbar.comap σ.symm.toRingHom = vbar := by
      ext b
      change vbar (σ.symm b) = vbar b
      have hb := DFunLike.congr_fun hvσ (σ.symm b)
      change vbar (σ (σ.symm b)) = vbar (σ.symm b) at hb
      rw [σ.apply_symm_apply] at hb
      exact hb.symm
    have hmin₂ : IsMinimalPairOfDef vbar (w₂.comap (ratFuncBaseMap K L)) a₂ γ₁ := by
      refine ⟨by rw [← hw₂_eq], fun b hb ↦ ?_⟩
      have hb' : (γ₁ : WithTop Γ) ≤ vbar (a₁ - σ.symm b) := by
        have hsub : σ.symm (a₂ - b) = a₁ - σ.symm b := by simp [a₂]
        have hvb : vbar (σ.symm (a₂ - b)) = vbar (a₂ - b) := DFunLike.congr_fun hvσ_symm (a₂ - b)
        rw [hsub] at hvb
        exact hb.trans_eq hvb.symm
      have hdeg := hmin₁.2 (σ.symm b) hb'
      rw [← minpoly.algEquiv_eq σ a₁, minpoly.algEquiv_eq σ.symm b] at hdeg
      exact hdeg
    refine ⟨a₁, a₂, γ₁, γ₁, hw₁_eq, hw₂_eq, hmin₁, hmin₂, rfl,
      (minpoly.algEquiv_eq σ a₁).symm, fun f _ ↦ ?_⟩
    have hfa : Polynomial.aeval a₂ f = σ (Polynomial.aeval a₁ f) := by
      simp [a₂, Polynomial.aeval_algEquiv]
    rw [hfa]
    exact (DFunLike.congr_fun hvσ (Polynomial.aeval a₁ f)).symm
  · rintro ⟨a₁, a₂, γ₁, γ₂, hw₁_eq, hw₂_eq, hmin₁, hmin₂, rfl, hminpoly, hval_lt⟩
    let Q := minpoly K a₁
    have hQ_eq : minpoly K a₂ = Q := hminpoly.symm
    have hint : IsIntegral K a₁ := (Algebra.IsAlgebraic.isAlgebraic (R := K) a₁).isIntegral
    have hQ0 : Q ≠ 0 := minpoly.ne_zero hint
    have hw_Q : w₁.comap (ratFuncBaseMap K L) (algebraMap K[X] (RatFunc K) Q) =
        w₂.comap (ratFuncBaseMap K L) (algebraMap K[X] (RatFunc K) Q) := by
      simp only [comap_apply, ratFuncBaseMap_algebraMap, hw₁_eq, hw₂_eq,
        monomialRatFunc_algebraMap, linearExtension_eq_inf_coeff,
        Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
      refine Finset.inf_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_map,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      cases k with
      | zero =>
        rw [Polynomial.hasseDeriv_zero, LinearMap.id_apply, minpoly.aeval K a₁,
          ← hQ_eq, minpoly.aeval K a₂]
      | succ k =>
        by_cases hk0 : Polynomial.hasseDeriv (k + 1) Q = 0
        · simp [hk0]
        · refine hval_lt _ ?_
          rw [Polynomial.degree_eq_natDegree hk0, Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]
          have hnd := Polynomial.natDegree_hasseDeriv_le Q (k + 1)
          have hQpos : 0 < Q.natDegree := minpoly.natDegree_pos hint
          omega
    have hpoly : ∀ f : K[X],
        w₁.comap (ratFuncBaseMap K L) (algebraMap K[X] (RatFunc K) f) =
          w₂.comap (ratFuncBaseMap K L) (algebraMap K[X] (RatFunc K) f) := fun f ↦ by
      have hQ_eq' : minpoly K a₂ = minpoly K a₁ := hminpoly.symm
      rw [truncation_minpoly_eq_inf_eval_of_isMinimalPairOfDef hmin₁ f,
        truncation_minpoly_eq_inf_eval_of_isMinimalPairOfDef hmin₂ f, hQ_eq']
      refine Finset.inf_congr rfl fun i _ ↦ ?_
      have hdeg_i :
          (PaperLib.Polynomial.expansionCoeff (minpoly K a₁) f i).degree <
            (minpoly K a₁).degree :=
        PaperLib.Polynomial.degree_expansionCoeff_lt (minpoly.monic hint)
          (minpoly.natDegree_pos hint) f i
      rw [hval_lt _ hdeg_i]
      congr 1
      exact congrArg (i • ·) hw_Q
    ext z
    rw [← RatFunc.num_div_denom z, (w₁.comap (ratFuncBaseMap K L)).map_div,
      (w₂.comap (ratFuncBaseMap K L)).map_div, hpoly z.num, hpoly z.denom]

/-- If `(RatFunc K / K, w)` is valuation transcendental and `L / K` is normal and algebraically
closed with `vbar` extending `w|_K`, then `w` and `vbar` admit only finitely many common extensions
to `RatFunc L`. -/
theorem finite_commonExtensions_of_isValuationTranscendental [Normal K L] [IsAlgClosed L]
    (w : AddValuation (RatFunc K) (WithTop Γ)) (hw : w.IsValuationTranscendental)
    (vbar : AddValuation L (WithTop Γ))
    (_hv : vbar.comap (algebraMap K L) = w.comap (algebraMap K (RatFunc K))) :
    Set.Finite { W : AddValuation (RatFunc L) (WithTop Γ) |
      W.comap (ratFuncBaseMap K L) = w ∧ W.comap (algebraMap L (RatFunc L)) = vbar } := by
  classical
  let S : Set (AddValuation (RatFunc L) (WithTop Γ)) :=
    { W | W.comap (ratFuncBaseMap K L) = w ∧ W.comap (algebraMap L (RatFunc L)) = vbar }
  change S.Finite
  rcases S.eq_empty_or_nonempty with hemp | ⟨W₁, hW₁_K, hW₁_L⟩
  · rw [hemp]; exact Set.finite_empty
  · have hW₁_tr : W₁.IsValuationTranscendental :=
      (isValuationTranscendental_iff_of_algebraic hW₁_K).mpr hw
    obtain ⟨a, γ, hW₁_mon⟩ := (isValuationTranscendental_iff_exists_monomialRatFunc W₁).mp hW₁_tr
    rw [hW₁_L] at hW₁_mon
    let W₀ := monomialRatFunc vbar a γ
    let roots := ((minpoly K a).map (algebraMap K L)).roots.toFinset
    have hsub : S ⊆ (fun b : L ↦ monomialRatFunc vbar b γ) '' (roots : Set L) := by
      rintro W ⟨hW_K, hW_L⟩
      have hcom : W.comap (ratFuncBaseMap K L) = W₀.comap (ratFuncBaseMap K L) := by
        dsimp only [W₀]
        rw [hW_K, ← hW₁_mon, hW₁_K]
      obtain ⟨τ, hτ⟩ := exists_ratFunc_algEquiv_comap_eq_of_normal (w₁ := W) (w₂ := W₀) hcom
      have hvτ : vbar.comap τ.toRingHom = vbar := by
        ext c
        rw [comap_apply]
        change vbar (τ c) = vbar c
        conv_lhs =>
          rw [← comap_monomialRatFunc_algebraMap vbar a γ, comap_apply, RatFunc.algebraMap_eq_C]
        change (monomialRatFunc vbar a γ) (RatFunc.C (τ.toRingEquiv c)) = vbar c
        rw [← TauCeti.RatFunc.mapRingEquiv_C τ.toRingEquiv c]
        change (W₀.comap (TauCeti.RatFunc.mapRingEquiv τ.toRingEquiv).toRingHom) (RatFunc.C c) =
          vbar c
        rw [hτ, ← RatFunc.algebraMap_eq_C, ← comap_apply (algebraMap L (RatFunc L)) W, hW_L]
      have hW_eq : W = monomialRatFunc vbar (τ.symm a) γ := by
        rw [← hτ, comap_mapRingEquiv_monomialRatFunc vbar a γ hvτ]
        rfl
      have hroot : τ.symm a ∈ roots := by
        dsimp only [roots]
        rw [Multiset.mem_toFinset]
        have hint : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
        refine (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint))).mpr ?_
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
          ← minpoly.algEquiv_eq τ.symm a, minpoly.aeval]
      exact ⟨τ.symm a, hroot, hW_eq.symm⟩
    exact ((roots.finite_toSet).image _).subset hsub

end MinimalPair

end AddValuation

