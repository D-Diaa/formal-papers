module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
-/

public import PaperLib.RingTheory.HahnSeries.PClosed
public import PaperLib.RingTheory.Valuation.Composite
public import PaperLib.RingTheory.Valuation.Defectless
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.Divisible

import PaperLib.RingTheory.Valuation.Ramification.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Tame Valued Fields, Composition Stability, $p$-Henselianity, and Hahn Series

This module develops the structural theory of tame valued fields (in the sense of Kuhlmann),
stability of Henselianity, defectlessness, divisibility, and tameness under valuation composition
(`A.comapResidue B`), independent defect and $p$-Henselian valuations, and defectlessness/tameness
of Hahn series fields $k(\!(\Gamma)\!)$, proved under standard Lean axioms.

## Main declarations

- **Tame valued fields**: `ValuationSubring.IsTame`, `ValuationSubring.isTame_def`,
  `ValuationSubring.isTame_iff`, `ValuationSubring.IsTame.perfectField`,
  `ValuationSubring.IsDefectless.isAlgClosed_of_isDivisibleValueGroup_of_isAlgClosed`,
  `ValuationSubring.isTame_iff_of_ringEquiv`.
- **Composition stability**: `ValuationSubring.henselianLocalRing_comapResidue_iff`,
  `ValuationSubring.isDefectless_comapResidue_iff`,
  `ValuationSubring.isPDivisibleValueGroup_comapResidue_iff`,
  `ValuationSubring.isDivisibleValueGroup_comapResidue_iff`,
  `ValuationSubring.isTame_and_isDivisibleValueGroup_comapResidue_iff`.
- **Independent defect and $p$-Henselian valuations**: `ValuationSubring.ramificationIdeal`,
  `ValuationSubring.ramificationIdeal_def`, `ValuationSubring.IsIndependentDefect`,
  `ValuationSubring.isIndependentDefect_def`, `ValuationSubring.isIndependentDefect_iff`,
  `ValuationSubring.IsPHenselian`, `ValuationSubring.isPHenselian_def`,
  `ValuationSubring.isPHenselian_iff`, `ValuationSubring.isPHenselian_of_henselianLocalRing`,
  `ValuationSubring.HasDegreePGaloisExt`, `ValuationSubring.hasDegreePGaloisExt_def`,
  `ValuationSubring.hasDegreePGaloisExt_iff`, `ValuationSubring.IsCanonicalPHenselian`,
  `ValuationSubring.isCanonicalPHenselian_def`, `ValuationSubring.isCanonicalPHenselian_iff`,
  `ValuationSubring.isPHenselian_top_rat`.
- **Hahn series fields**: `HahnSeries.residueFieldValuationSubringEquiv`,
  `HahnSeries.ne_top_valuationSubring_of_nontrivial`,
  `HahnSeries.isDefectless_valuationSubring`,
  `HahnSeries.isPDivisibleValueGroup_valuationSubring_of_forall_nsmul`,
  `HahnSeries.isDivisibleValueGroup_valuationSubring`, `HahnSeries.isTame_valuationSubring`,
  `HahnSeries.isDivisibleValueGroup_valuationSubring_rat_rat`,
  `HahnSeries.isTame_valuationSubring_rat_rat`.
-/

@[expose] public section

open Polynomial IsLocalRing

universe u

namespace ValuationSubring

/-! ### 0. Shared Private Helpers -/

section PrivateHelpers

private theorem pow_eq_pow_imp_eq {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {n : ℕ} (hn : n ≠ 0) {x y : G} (h : x ^ n = y ^ n) : x = y :=
  le_antisymm ((pow_le_pow_iff_le_of_pos (Nat.pos_of_ne_zero hn)).mp h.le)
    ((pow_le_pow_iff_le_of_pos (Nat.pos_of_ne_zero hn)).mp h.ge)

private theorem charP_subring_of_field {K : Type*} [Field K] (A : ValuationSubring K) (p : ℕ)
    [CharP K p] : CharP A p :=
  ⟨fun n ↦ by
    have hcoe : ((n : A) : K) = (n : K) := map_natCast A.subtype n
    rw [← Subtype.coe_inj, hcoe, ZeroMemClass.coe_zero]
    exact CharP.cast_eq_zero_iff K p n⟩

private theorem charP_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (p : ℕ)
    [CharP R p] : CharP S p :=
  charP_of_injective_ringHom (f := e.toRingHom) e.injective p

private theorem henselianDefect_congr_right {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B₁ B₂ : ValuationSubring L} (h₁ : B₁.comap (algebraMap K L) = A)
    (h₂ : B₂.comap (algebraMap K L) = A) (hB : B₁ = B₂) :
    henselianDefect h₁ = henselianDefect h₂ := by
  subst hB; rfl

private theorem ramificationIndexOver_and_residueDegreeOver_of_ringEquiv_base
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra L M] (e : K ≃+* L)
    (C : ValuationSubring M) :
    let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
    C.ramificationIndexOver K = C.ramificationIndexOver L ∧
      C.residueDegreeOver K = C.residueDegreeOver L := by
  let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
  constructor
  · rw [ramificationIndexOver_def, ramificationIndexOver_def]
    congr 1; ext g
    rw [mem_valueGroupSubgroup_iff, mem_valueGroupSubgroup_iff]
    refine ⟨fun ⟨k, hk, hgk⟩ ↦ ⟨e k, by simpa using hk, hgk⟩,
      fun ⟨l, hl, hgl⟩ ↦ ⟨e.symm l, by simpa using hl, by
        change C.valuation (algebraMap L M (e (e.symm l))) = (g : C.ValueGroup)
        rw [e.apply_symm_apply, hgl]⟩⟩
  · rw [residueDegreeOver_def, residueDegreeOver_def]
    have hsub : (C.comap (algebraMap L M)).comap e.toRingHom = C.comap (algebraMap K M) := by
      ext k; rfl
    let eRes : ResidueField (C.comap (algebraMap K M)) ≃+*
        ResidueField (C.comap (algebraMap L M)) :=
      ResidueField.mapEquiv (ringEquivOfComap e hsub)
    have hcomm : (algebraMap (ResidueField (C.comap (algebraMap L M))) (ResidueField C)).comp
        eRes.toRingHom =
        (RingEquiv.refl (ResidueField C)).toRingHom.comp
          (algebraMap (ResidueField (C.comap (algebraMap K M))) (ResidueField C)) :=
      RingHom.ext fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change algebraMap _ _ (eRes (residue _ a)) = algebraMap _ _ (residue _ a)
        rw [ResidueField.mapEquiv_apply, ResidueField.map_residue,
          ResidueField.algebraMap_residue, ResidueField.algebraMap_residue]
        rfl
    exact Algebra.finrank_eq_of_equiv_equiv eRes (RingEquiv.refl (ResidueField C)) hcomm

private theorem finiteDimensional_of_ringEquiv_base {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra L M] [FiniteDimensional L M] (e : K ≃+* L) :
    let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
    FiniteDimensional K M := by
  let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
  let _ : Algebra K L := RingHom.toAlgebra e.toRingHom
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let leq : K ≃ₗ[K] L :=
    { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
      right_inv := e.apply_symm_apply, map_add' := map_add e,
      map_smul' := fun k x ↦ by change e (k * x) = e k * e x; rw [map_mul] }
  have _ : FiniteDimensional K L := Module.Finite.equiv leq
  exact FiniteDimensional.trans K L M

end PrivateHelpers

/-! ### 1. Tame Valued Fields -/

section Tame

/-- A valuation subring `A ⊆ K` is *tame* (in the sense of Kuhlmann) if `A` is Henselian,
defectless, has perfect residue field, and its value group is `p`-divisible whenever the residue
field has prime characteristic `p`. -/
def IsTame {K : Type u} [Field K] (A : ValuationSubring K) : Prop :=
  HenselianLocalRing A ∧ A.IsDefectless ∧ PerfectField (ResidueField A) ∧
    ∀ p : ℕ, p.Prime → CharP (ResidueField A) p → A.IsPDivisibleValueGroup p

/-- Definitional unfolding of `ValuationSubring.IsTame`. -/
theorem isTame_def {K : Type u} [Field K] (A : ValuationSubring K) :
    A.IsTame =
      (HenselianLocalRing A ∧ A.IsDefectless ∧ PerfectField (ResidueField A) ∧
        ∀ p : ℕ, p.Prime → CharP (ResidueField A) p → A.IsPDivisibleValueGroup p) := by rfl

/-- Characterization of `ValuationSubring.IsTame`. -/
@[simp]
theorem isTame_iff {K : Type u} [Field K] {A : ValuationSubring K} :
    A.IsTame ↔
      HenselianLocalRing A ∧ A.IsDefectless ∧ PerfectField (ResidueField A) ∧
        ∀ p : ℕ, p.Prime → CharP (ResidueField A) p → A.IsPDivisibleValueGroup p := by
  exact Iff.rfl

/-- **Kuhlmann's perfection lemma.** Every tame valued field is perfect. -/
theorem IsTame.perfectField {K : Type u} [Field K] {A : ValuationSubring K} (hA : A.IsTame) :
    PerfectField K := by
  obtain ⟨_, hdef, _, hpdiv⟩ := hA
  rcases CharP.exists K with ⟨p, _⟩
  by_cases hp0 : p = 0
  · subst hp0
    have _ : CharZero K := CharP.charP_to_charZero K
    exact PerfectField.ofCharZero
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have _ : ExpChar K p := ExpChar.prime hp_prime
    have _ : CharP A p := charP_subring_of_field A p
    have _ : CharP (ResidueField A) p :=
      (CharP.charP_iff_prime_eq_zero hp_prime).mpr
        (by rw [← map_natCast (IsLocalRing.residue A), CharP.cast_eq_zero A p, map_zero])
    have hdivp : A.IsPDivisibleValueGroup p := hpdiv p hp_prime inferInstance
    have _ : ExpChar (ResidueField A) p := ExpChar.prime hp_prime
    have _ : PerfectRing (ResidueField A) p := PerfectField.toPerfectRing p
    refine @PerfectRing.toPerfectField K p _ _ (PerfectRing.ofSurjective K p fun a ↦ ?_)
    by_contra hno
    push Not at hno
    have hirr : Irreducible (X ^ p - C a : K[X]) :=
      irreducible_X_pow_sub_C_of_prime hp_prime fun b hb ↦ hno b hb
    let L := AdjoinRoot (X ^ p - C a)
    have _ : Fact (Irreducible (X ^ p - C a)) := ⟨hirr⟩
    have _ : FiniteDimensional K L :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
    have hfinL : Module.finrank K L = p := by
      rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        Polynomial.natDegree_X_pow_sub_C]
    have _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
    have hpow_in_K : ∀ x : L, ∃ c : K, x ^ p = algebraMap K L c := fun x ↦ by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
      have hroot_pow : (AdjoinRoot.root (X ^ p - C a)) ^ p = algebraMap K L a := by
        have h0 := AdjoinRoot.eval₂_root (X ^ p - C a)
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
        exact h0
      refine Polynomial.induction_on' q (fun f g ⟨cf, hcf⟩ ⟨cg, hcg⟩ ↦ ?_) (fun n k ↦ ?_)
      · refine ⟨cf + cg, ?_⟩
        rw [map_add, add_pow_char, hcf, hcg, map_add]
      · refine ⟨k ^ p * a ^ n, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X,
          mul_pow, ← pow_mul, mul_comm n p, pow_mul, hroot_pow, ← AdjoinRoot.algebraMap_eq,
          ← map_pow, ← map_pow, ← map_mul]
    let B := A.algebraicExtension L
    have he1 : A.ramificationIndex B = 1 := by
      rw [A.ramificationIndex_eq_one_iff]
      ext g
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨x, hx⟩ := B.valuation_surjective (g : B.ValueGroup)
      have hx0 : x ≠ 0 := by rintro rfl; exact g.ne_zero (by simpa using hx.symm)
      obtain ⟨c, hc⟩ := hpow_in_K x
      have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero p hx0 (hc.trans (by simp [h0]))
      have hgp : g ^ p ∈ (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range := by
        rw [ValueGroup.range_unitMap_eq_valueGroupSubgroup, mem_valueGroupSubgroup_iff]
        exact ⟨c, hc0, by rw [← hc, map_pow, hx]; rfl⟩
      obtain ⟨u, hu⟩ := hgp
      obtain ⟨v, hv⟩ := hdivp u
      have heq : (ValueGroup.unitMap A B v) ^ p = g ^ p := by rw [← map_pow, hv]; exact hu
      rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := A) (B := B)]
      exact ⟨v, pow_eq_pow_imp_eq hp_prime.ne_zero heq⟩
    have hf1 : A.residueDegree B = 1 := by
      have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
        A.finiteDimensional_residueField B
      rw [A.residueDegree_eq_one_iff_surjective]
      intro y
      obtain ⟨b, rfl⟩ := residue_surjective y
      obtain ⟨c, hc⟩ := hpow_in_K (b : L)
      have hcA : c ∈ A := by
        rw [← A.comap_algebraicExtension (L := L), mem_comap, ← hc]
        exact B.pow_mem b.2 p
      obtain ⟨r, hr⟩ := surjective_frobenius (ResidueField A) p (residue A ⟨c, hcA⟩)
      refine ⟨r, ?_⟩
      have _ : CharP (ResidueField B) p :=
        charP_of_injective_ringHom (algebraMap (ResidueField A) (ResidueField B)).injective p
      have _ : ExpChar (ResidueField B) p := ExpChar.prime hp_prime
      apply frobenius_inj (ResidueField B) p
      change (algebraMap (ResidueField A) (ResidueField B) r) ^ p = (residue B b) ^ p
      rw [← map_pow, ← map_pow]
      have hr' : r ^ p = residue A ⟨c, hcA⟩ := hr
      rw [hr', ResidueField.algebraMap_residue]
      congr 1; exact Subtype.ext hc.symm
    have hprod := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq A).mp hdef L
    rw [he1, hf1, one_mul, hfinL] at hprod
    exact hp_prime.ne_one hprod.symm

/-- A Henselian, defectless valued field with divisible value group and algebraically closed
residue field is algebraically closed. -/
theorem IsDefectless.isAlgClosed_of_isDivisibleValueGroup_of_isAlgClosed {K : Type u} [Field K]
    {A : ValuationSubring K} [HenselianLocalRing A] (hdef : A.IsDefectless)
    (hdiv : A.IsDivisibleValueGroup) [IsAlgClosed (ResidueField A)] : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun f _ hirr ↦ ?_
  let L := AdjoinRoot f
  have _ : Fact (Irreducible f) := ⟨hirr⟩
  have _ : FiniteDimensional K L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hirr.ne_zero).basis
  let B := A.algebraicExtension L
  have hf1 : A.residueDegree B = 1 := by
    have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
      A.finiteDimensional_residueField B
    exact (A.residueDegree_eq_one_iff_surjective B).mpr algebraMap_surjective_of_isAlgClosed
  have he1 : A.ramificationIndex B = 1 := by
    rw [A.ramificationIndex_eq_one_iff]
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have _ : (B.valueGroupSubgroup K).FiniteIndex := B.finiteIndex_valueGroupSubgroup
    let e : ℕ := (B.valueGroupSubgroup K).index
    have hepos : 0 < e := Subgroup.index_pos
    obtain ⟨u, hu⟩ := pow_index_mem_range_unitMap (A := A) (B := B) g
    obtain ⟨v, hv⟩ := hdiv e hepos.ne' u
    have heq : (ValueGroup.unitMap A B v) ^ e = g ^ e := by rw [← map_pow, hv]; exact hu
    rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup (A := A) (B := B)]
    exact ⟨v, pow_eq_pow_imp_eq hepos.ne' heq⟩
  have hfin : Module.finrank K L = 1 := by
    have hprod := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq A).mp hdef L
    rw [he1, hf1, one_mul] at hprod
    exact hprod.symm
  have hdegf : f.natDegree = 1 := by
    rwa [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hfin
  exact Polynomial.exists_root_of_degree_eq_one
    ((Polynomial.degree_eq_iff_natDegree_eq hirr.ne_zero).mpr hdegf)

private theorem isTame_of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A)
    (hA : A.IsTame) : B.IsTame := by
  obtain ⟨_, hdef, _, hpdiv⟩ := hA
  let eSub : A ≃+* B := ringEquivOfComap e he
  let eRes : ResidueField A ≃+* ResidueField B := ResidueField.mapEquiv eSub
  let eVG : A.ValueGroupˣ ≃* B.ValueGroupˣ := valueGroupUnitsEquivOfRingEquiv e he
  refine ⟨eSub.toRingHom.henselianLocalRing_of_surjective eSub.surjective,
    (isDefectless_iff_of_ringEquiv e he).mp hdef,
    PerfectField.of_ringEquiv eRes, fun p hp hcharB g ↦ ?_⟩
  have hcharA : CharP (ResidueField A) p := charP_of_ringEquiv eRes.symm p
  obtain ⟨h, hh⟩ := hpdiv p hp hcharA (eVG.symm g)
  exact ⟨eVG h, by rw [← map_pow, hh, eVG.apply_symm_apply]⟩

/-- Tameness is invariant under field isomorphisms preserving the valuation subring. -/
theorem isTame_iff_of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) :
    A.IsTame ↔ B.IsTame := by
  refine ⟨isTame_of_ringEquiv e he, isTame_of_ringEquiv e.symm ?_⟩
  ext l; rw [mem_comap, ← he, mem_comap]; simp

end Tame

/-! ### 2. Composition Stability (`v = v̄ ∘ w`) -/

section CompositeStability

/-- **Engler–Prestel Corollary 4.1.4.** A composite valuation subring `A.comapResidue B` is
Henselian if and only if both `A` and `B` are Henselian. -/
theorem henselianLocalRing_comapResidue_iff {K : Type u} [Field K] (A : ValuationSubring K)
    (B : ValuationSubring (ResidueField A)) :
    HenselianLocalRing (A.comapResidue B) ↔ HenselianLocalRing A ∧ HenselianLocalRing B := by
  constructor
  · intro _
    have hB : HenselianLocalRing B :=
      (A.comapResidueToSubring B).henselianLocalRing_of_surjective
        (A.comapResidueToSubring_surjective B)
    have hA : HenselianLocalRing A := by
      rw [henselianLocalRing_iff_forall_finite_comap_eq]
      intro L _ _ _ W₁ W₂ hW₁ hW₂
      have _ : A.valuation.HasExtension W₁.valuation := hasExtension_of_comap_eq hW₁
      have _ : A.valuation.HasExtension W₂.valuation := hasExtension_of_comap_eq hW₂
      have hlift : ∀ (W : ValuationSubring L) [A.valuation.HasExtension W.valuation],
          W.comap (algebraMap K L) = A →
            ∃ B' : ValuationSubring (ResidueField W),
              (W.comapResidue B').comap (algebraMap K L) = A.comapResidue B :=
        fun W _ hW ↦ by
          obtain ⟨B', hB'⟩ := B.exists_comap_eq (L := ResidueField W)
          refine ⟨B', ?_⟩
          ext x
          rw [mem_comap, mem_comapResidue_iff, mem_comapResidue_iff]
          constructor
          · rintro ⟨hxW, hxB⟩
            have hxA : x ∈ A := hW ▸ mem_comap.mpr hxW
            refine ⟨hxA, ?_⟩
            rw [← hB', mem_comap, ResidueField.algebraMap_residue]
            exact hxB
          · rintro ⟨hxA, hxB⟩
            have hxW : algebraMap K L x ∈ W := mem_comap.mp (hW.symm ▸ hxA)
            refine ⟨hxW, ?_⟩
            have hmem : residue A ⟨x, hxA⟩ ∈ B'.comap
                (algebraMap (ResidueField A) (ResidueField W)) := hB'.symm ▸ hxB
            rw [mem_comap, ResidueField.algebraMap_residue] at hmem
            exact hmem
      obtain ⟨B₁, hC₁⟩ := hlift W₁ hW₁
      obtain ⟨B₂, hC₂⟩ := hlift W₂ hW₂
      have hCeq : W₁.comapResidue B₁ = W₂.comapResidue B₂ :=
        (A.comapResidue B).eq_of_comap_eq hC₁ hC₂
      have hW₁_eq : W₁ = coarsenOver A (W₁.comapResidue B₁) :=
        eq_coarsenOver_of_le_of_comap_eq (hC₁.symm ▸ A.comapResidue_le B)
          (W₁.comapResidue_le B₁) hW₁
      have hW₂_eq : W₂ = coarsenOver A (W₂.comapResidue B₂) :=
        eq_coarsenOver_of_le_of_comap_eq (hC₂.symm ▸ A.comapResidue_le B)
          (W₂.comapResidue_le B₂) hW₂
      rw [hW₁_eq, hCeq, ← hW₂_eq]
    exact ⟨hA, hB⟩
  · rintro ⟨_, _⟩
    rw [henselianLocalRing_iff_forall_finite_comap_eq]
    intro L _ _ _ C₁ C₂ hC₁ hC₂
    let W₁ := coarsenOver A C₁
    let W₂ := coarsenOver A C₂
    have hW₁ : W₁.comap (algebraMap K L) = A := comap_coarsenOver (hC₁.symm ▸ A.comapResidue_le B)
    have hW₂ : W₂.comap (algebraMap K L) = A := comap_coarsenOver (hC₂.symm ▸ A.comapResidue_le B)
    have hWeq : W₁ = W₂ := A.eq_of_comap_eq hW₁ hW₂
    have hC₁W : C₁ ≤ W₁ := le_coarsenOver A C₁
    have hC₂W : C₂ ≤ W₁ := hWeq ▸ le_coarsenOver A C₂
    have _ : A.valuation.HasExtension W₁.valuation := hasExtension_of_comap_eq hW₁
    have _ : FiniteDimensional (ResidueField A) (ResidueField W₁) :=
      A.finiteDimensional_residueField W₁
    have hmap_eq : ∀ (C : ValuationSubring L) (hCW : C ≤ W₁),
        C.comap (algebraMap K L) = A.comapResidue B →
          (W₁.mapResidue C hCW).comap (algebraMap (ResidueField A) (ResidueField W₁)) = B := by
      intro C hCW hC
      ext r
      obtain ⟨a, rfl⟩ := residue_surjective r
      rw [mem_comap, ResidueField.algebraMap_residue, mem_mapResidue_iff]
      constructor
      · rintro ⟨w, hw, hwC⟩
        have hmem : algebraMap K L (a : K) ∈ W₁.comapResidue (W₁.mapResidue C hCW) :=
          (W₁.mem_comapResidue_iff).mpr ⟨(algebraMap A W₁ a).2,
            (W₁.mem_mapResidue_iff).mpr ⟨w, hw, hwC⟩⟩
        rw [W₁.comapResidue_mapResidue C hCW] at hmem
        exact ((A.mem_comapResidue_iff).mp (hC ▸ mem_comap.mpr hmem)).2
      · intro hrB
        exact ⟨algebraMap A W₁ a, rfl,
          mem_comap.mp (hC.symm ▸ (A.mem_comapResidue_iff).mpr ⟨a.2, hrB⟩)⟩
    have hBeq : W₁.mapResidue C₁ hC₁W = W₁.mapResidue C₂ hC₂W :=
      B.eq_of_comap_eq (hmap_eq C₁ hC₁W hC₁) (hmap_eq C₂ hC₂W hC₂)
    rw [← W₁.comapResidue_mapResidue C₁ hC₁W, ← W₁.comapResidue_mapResidue C₂ hC₂W]
    exact congrArg W₁.comapResidue hBeq

private theorem exists_monic_map_eq_residue {K : Type*} [Field K] (A : ValuationSubring K)
    (g : (ResidueField A)[X]) (hg : g.Monic) :
    ∃ f : A[X], f.Monic ∧ f.map (IsLocalRing.residue A) = g ∧ f.natDegree = g.natDegree := by
  classical
  let lift : ResidueField A → A := fun r ↦ (IsLocalRing.residue_surjective r).choose
  have hlift : ∀ r, IsLocalRing.residue A (lift r) = r :=
    fun r ↦ (IsLocalRing.residue_surjective r).choose_spec
  let f : A[X] := ∑ i ∈ Finset.range g.natDegree, Polynomial.monomial i (lift (g.coeff i)) +
    Polynomial.monomial g.natDegree 1
  have hcoeff : ∀ i, f.coeff i = if i < g.natDegree then lift (g.coeff i)
      else if i = g.natDegree then 1 else 0 := fun i ↦ by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial,
      show (∑ j ∈ Finset.range g.natDegree, Polynomial.monomial j (lift (g.coeff j))).coeff i =
          ∑ j ∈ Finset.range g.natDegree, (Polynomial.monomial j (lift (g.coeff j))).coeff i from
        map_sum (Polynomial.lcoeff A i) _ _]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hlt : i < g.natDegree
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_range.mpr hlt) hi)]
      simp [ne_of_gt hlt]
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hne : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hlt))
        simp [hne]), zero_add]
      by_cases heq : i = g.natDegree
      · subst heq; simp
      · simp [heq, Ne.symm heq]
  have hdeg : f.natDegree = g.natDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hcoeff n]; simp [not_lt.mpr hn.le, ne_of_gt hn]
    · rw [hcoeff g.natDegree]; simp
  have hmon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff g.natDegree]; simp
  have hmap : f.map (IsLocalRing.residue A) = g := by
    ext i
    rw [Polynomial.coeff_map, hcoeff i]
    split_ifs with hlt heq
    · exact hlift (g.coeff i)
    · rw [map_one, heq, ← Polynomial.leadingCoeff, hg.leadingCoeff]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).symm
  exact ⟨f, hmon, hmap, hdeg⟩

private theorem irreducible_map_subtype_of_monic_irreducible_residue {K : Type*} [Field K]
    (A : ValuationSubring K) {f : A[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (IsLocalRing.residue A))) : Irreducible (f.map A.subtype) := by
  have hmonK : (f.map A.subtype).Monic := hf.map A.subtype
  have hdeg_pos : 0 < (f.map A.subtype).natDegree := by
    rw [hf.natDegree_map, ← hf.natDegree_map (IsLocalRing.residue A)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hmonK.ne_zero (by simp [hpq, h0])
  have hq0 : q ≠ 0 := fun h0 ↦ hmonK.ne_zero (by simp [hpq, h0])
  have hprim : ∀ r : K[X], r ≠ 0 → ∃ (c : K) (r₀ : A[X]),
      c ≠ 0 ∧ r = Polynomial.C c * r₀.map A.subtype ∧ r₀.map (IsLocalRing.residue A) ≠ 0 :=
    fun r hr ↦ by
      obtain ⟨i, hi, himax⟩ := r.support.exists_max_image (fun j ↦ A.valuation (r.coeff j))
        (Polynomial.support_nonempty.mpr hr)
      have hc0 : r.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hvc0 : A.valuation (r.coeff i) ≠ 0 := A.valuation.ne_zero_iff.mpr hc0
      have hmem : ∀ j, (r.coeff i)⁻¹ * r.coeff j ∈ A := fun j ↦ by
        rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
        by_cases hj : j ∈ r.support
        · exact (inv_mul_le_one₀ (zero_lt_iff.mpr hvc0)).mpr (himax j hj)
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero, mul_zero]; exact zero_le_one
      let r₀ : A[X] := ∑ j ∈ r.support, Polynomial.monomial j ⟨(r.coeff i)⁻¹ * r.coeff j, hmem j⟩
      have hr₀_coeff : ∀ j, ((r₀.coeff j : A) : K) = (r.coeff i)⁻¹ * r.coeff j := fun j ↦ by
        have hsum : r₀.coeff j = ∑ l ∈ r.support,
            (Polynomial.monomial l (⟨(r.coeff i)⁻¹ * r.coeff l, hmem l⟩ : A)).coeff j :=
          map_sum (Polynomial.lcoeff A j) _ _
        rw [hsum]
        simp only [Polynomial.coeff_monomial]
        by_cases hj : j ∈ r.support
        · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (fun h ↦ absurd hj h)]
          simp
        · rw [Finset.sum_eq_zero (fun l hl ↦ by
            have hlj : l ≠ j := fun h ↦ hj (h ▸ hl); simp [hlj]),
            Polynomial.notMem_support_iff.mp hj, mul_zero]; rfl
      refine ⟨r.coeff i, r₀, hc0, ?_, ?_⟩
      · ext j
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, A.coe_subtype, hr₀_coeff j,
          ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      · intro h0
        have hi0 := congrArg (fun s : (ResidueField A)[X] ↦ s.coeff i) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi0
        have heq1 : r₀.coeff i = 1 := Subtype.ext (by rw [hr₀_coeff i, inv_mul_cancel₀ hc0]; rfl)
        rw [heq1, map_one] at hi0
        exact one_ne_zero hi0
  obtain ⟨cp, p₀, hcp0, hp_eq, hp₀_ne⟩ := hprim p hp0
  obtain ⟨cq, q₀, hcq0, hq_eq, hq₀_ne⟩ := hprim q hq0
  have hprod_eq : f.map A.subtype = Polynomial.C (cp * cq) * (p₀ * q₀).map A.subtype := by
    rw [hpq, hp_eq, hq_eq, Polynomial.map_mul, map_mul]; ring
  have hsub_inj : Function.Injective A.subtype := Subtype.val_injective
  have hcpq_val : A.valuation (cp * cq) = 1 := by
    have hle1 : A.valuation (cp * cq) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hinv_lt : A.valuation (cp * cq)⁻¹ < 1 := by
        rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
      have hinvA : (cp * cq)⁻¹ ∈ A := (A.valuation_le_one_iff _).mp hinv_lt.le
      have hinvM : (⟨(cp * cq)⁻¹, hinvA⟩ : A) ∈ maximalIdeal A :=
        (A.valuation_lt_one_iff _).mpr hinv_lt
      have heqA : p₀ * q₀ = Polynomial.C ⟨(cp * cq)⁻¹, hinvA⟩ * f := by
        apply Polynomial.map_injective A.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hprod_eq, ← mul_assoc,
          ← Polynomial.C_mul]
        change _ = Polynomial.C ((cp * cq)⁻¹ * (cp * cq)) * _
        rw [inv_mul_cancel₀ (mul_ne_zero hcp0 hcq0), map_one, one_mul, Polynomial.map_mul]
      have hbar0 : (p₀ * q₀).map (IsLocalRing.residue A) = 0 := by
        rw [heqA, Polynomial.map_mul, Polynomial.map_C,
          (IsLocalRing.residue_eq_zero_iff _).mpr hinvM, map_zero, zero_mul]
      rw [Polynomial.map_mul] at hbar0
      exact mul_ne_zero hp₀_ne hq₀_ne hbar0
    have hge1 : 1 ≤ A.valuation (cp * cq) := by
      have hmem : cp * cq ∈ A := (A.valuation_le_one_iff _).mp hle1
      have heqA : f = Polynomial.C ⟨cp * cq, hmem⟩ * (p₀ * q₀) := by
        apply Polynomial.map_injective A.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_C]; exact hprod_eq
      by_contra hlt; push Not at hlt
      have hM : (⟨cp * cq, hmem⟩ : A) ∈ maximalIdeal A := (A.valuation_lt_one_iff _).mpr hlt
      have hfbar0 : f.map (IsLocalRing.residue A) = 0 := by
        rw [heqA, Polynomial.map_mul, Polynomial.map_C,
          (IsLocalRing.residue_eq_zero_iff _).mpr hM, map_zero, zero_mul]
      exact hirr.ne_zero hfbar0
    exact le_antisymm hle1 hge1
  have huA : cp * cq ∈ A := (A.valuation_le_one_iff _).mp hcpq_val.le
  have hu_unit : IsUnit (⟨cp * cq, huA⟩ : A) := (A.valuation_eq_one_iff _).mpr hcpq_val
  have heqA : f = Polynomial.C ⟨cp * cq, huA⟩ * (p₀ * q₀) := by
    apply Polynomial.map_injective A.subtype hsub_inj
    rw [Polynomial.map_mul, Polynomial.map_C]; exact hprod_eq
  have hfac_res : f.map (IsLocalRing.residue A) =
      (Polynomial.C (IsLocalRing.residue A ⟨cp * cq, huA⟩) * p₀.map (IsLocalRing.residue A)) *
        q₀.map (IsLocalRing.residue A) := by
    rw [heqA, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, mul_assoc]
  have hdeg_sum : p₀.natDegree + q₀.natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hprod_eq
    rw [hf.natDegree_map, Polynomial.natDegree_C_mul (mul_ne_zero hcp0 hcq0),
      Polynomial.natDegree_map_eq_of_injective hsub_inj,
      Polynomial.natDegree_mul (fun h0 ↦ hp₀_ne (by simp [h0]))
        (fun h0 ↦ hq₀_ne (by simp [h0]))] at h1
    exact h1.symm
  have hu_res_ne : IsLocalRing.residue A ⟨cp * cq, huA⟩ ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu_unit
  have hbar_sum : (p₀.map (IsLocalRing.residue A)).natDegree +
      (q₀.map (IsLocalRing.residue A)).natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hfac_res
    rw [hf.natDegree_map, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hu_res_ne) hp₀_ne) hq₀_ne,
      Polynomial.natDegree_C_mul hu_res_ne] at h1
    exact h1.symm
  have hp_le : (p₀.map (IsLocalRing.residue A)).natDegree ≤ p₀.natDegree :=
    Polynomial.natDegree_map_le
  have hq_le : (q₀.map (IsLocalRing.residue A)).natDegree ≤ q₀.natDegree :=
    Polynomial.natDegree_map_le
  rcases hirr.isUnit_or_isUnit hfac_res with hup | huq
  · left
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hup
    rw [Polynomial.natDegree_C_mul hu_res_ne] at h0
    have hp0_deg : p.natDegree = 0 := by
      rw [hp_eq, Polynomial.natDegree_C_mul hcp0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]; omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hp0).mpr hp0_deg)
  · right
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit huq
    have hq0_deg : q.natDegree = 0 := by
      rw [hq_eq, Polynomial.natDegree_C_mul hcq0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]; omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hq0).mpr hq0_deg)

private theorem ramificationIndexOver_mul_residueDegreeOver_of_algEquiv {k L₁ L₂ : Type*}
    [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (e : L₁ ≃ₐ[k] L₂) {B₁ : ValuationSubring L₁} {B₂ : ValuationSubring L₂}
    (hB : B₂.comap e.toRingHom = B₁) :
    B₁.ramificationIndexOver k * B₁.residueDegreeOver k =
      B₂.ramificationIndexOver k * B₂.residueDegreeOver k := by
  have he : B₁.ramificationIndexOver k = B₂.ramificationIndexOver k := by
    rw [ramificationIndexOver_def, ramificationIndexOver_def]
    let eVG := valueGroupUnitsEquivOfRingEquiv e.toRingEquiv hB
    have hmap : B₁.valueGroupSubgroup k = (B₂.valueGroupSubgroup k).comap eVG.toMonoidHom := by
      ext u
      rw [Subgroup.mem_comap, mem_valueGroupSubgroup_iff, mem_valueGroupSubgroup_iff]
      let _ : Algebra L₁ L₂ := RingHom.toAlgebra e.toRingHom
      have _ : B₁.valuation.HasExtension B₂.valuation := hasExtension_of_comap_eq hB
      have heVG_val : ∀ v : B₁.ValueGroupˣ,
          (eVG v : B₂.ValueGroup) = ValueGroup.map B₁ B₂ v := fun v ↦ by
        have h1 : eVG v = ValueGroup.unitMap B₁ B₂ v :=
          congrFun (valueGroupUnitsEquivOfRingEquiv_def e.toRingEquiv hB) v
        rw [h1, ValueGroup.coe_unitMap]
      constructor
      · rintro ⟨r, hr0, hru⟩
        refine ⟨r, hr0, ?_⟩
        rw [MulEquiv.coe_toMonoidHom, heVG_val, ← hru, ValueGroup.map_valuation]
        change B₂.valuation (algebraMap k L₂ r) = B₂.valuation (e (algebraMap k L₁ r))
        rw [e.commutes]
      · rintro ⟨r, hr0, hru⟩
        rw [MulEquiv.coe_toMonoidHom] at hru
        refine ⟨r, hr0, (ValueGroup.map_strictMono B₁ B₂).injective ?_⟩
        rw [ValueGroup.map_valuation]
        change B₂.valuation (e (algebraMap k L₁ r)) = ValueGroup.map B₁ B₂ u
        rw [e.commutes, ← heVG_val, hru]
    have hsurj : Function.Surjective eVG.toMonoidHom := by simpa using eVG.surjective
    rw [hmap, Subgroup.index_comap_of_surjective (B₂.valueGroupSubgroup k) hsurj]
  have hf : B₁.residueDegreeOver k = B₂.residueDegreeOver k := by
    rw [residueDegreeOver_def, residueDegreeOver_def]
    have hcom : B₁.comap (algebraMap k L₁) = B₂.comap (algebraMap k L₂) := by
      ext r; rw [mem_comap, mem_comap, ← hB, mem_comap]
      change e (algebraMap k L₁ r) ∈ B₂ ↔ _
      rw [e.commutes]
    let eRes : ResidueField B₁ ≃+* ResidueField B₂ :=
      ResidueField.mapEquiv (ringEquivOfComap e.toRingEquiv hB)
    let eBase : ResidueField (B₁.comap (algebraMap k L₁)) ≃+*
        ResidueField (B₂.comap (algebraMap k L₂)) :=
      ResidueField.mapEquiv (ringEquivOfComap (RingEquiv.refl k) hcom.symm)
    have hcomm : (algebraMap (ResidueField (B₂.comap (algebraMap k L₂))) (ResidueField B₂)).comp
        eBase.toRingHom =
        eRes.toRingHom.comp
          (algebraMap (ResidueField (B₁.comap (algebraMap k L₁))) (ResidueField B₁)) :=
      RingHom.ext fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change algebraMap _ _ (eBase (residue _ a)) = eRes (algebraMap _ _ (residue _ a))
        rw [ResidueField.mapEquiv_apply, ResidueField.map_residue,
          ResidueField.algebraMap_residue, ResidueField.algebraMap_residue,
          ResidueField.mapEquiv_apply, ResidueField.map_residue]
        refine congrArg (residue B₂) (Subtype.ext ?_)
        change algebraMap k L₂ a.1 = e (algebraMap k L₁ a.1)
        exact (e.commutes a.1).symm
    exact Algebra.finrank_eq_of_equiv_equiv eBase eRes hcomm
  rw [he, hf]

private theorem henselianDefect_comapResidue_right_aux :
    ∀ (n : ℕ) {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A]
      (B : ValuationSubring (ResidueField A)) [HenselianLocalRing B]
      (_hC : (A.comapResidue B).IsDefectless)
      (k' : Type u) [Field k'] [Algebra (ResidueField A) k']
      [FiniteDimensional (ResidueField A) k']
      (_hn : Module.finrank (ResidueField A) k' = n),
      henselianDefect (B.comap_algebraicExtension (L := k')) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ A _ B _ hC k' _ _ _ hn
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    by_cases hn1 : n = 1
    · have hhost := finrank_eq_henselianDefect_mul (B.comap_algebraicExtension (L := k'))
      rw [hn, hn1, mul_assoc] at hhost
      exact Nat.eq_one_of_mul_eq_one_right hhost.symm
    · have hgt1 : 1 < Module.finrank (ResidueField A) k' := by omega
      have hnot_surj : ¬ Function.Surjective (algebraMap (ResidueField A) k') := fun hsurj ↦ by
        let e : ResidueField A ≃ₗ[ResidueField A] k' :=
          LinearEquiv.ofBijective (Algebra.linearMap (ResidueField A) k')
            ⟨(algebraMap (ResidueField A) k').injective, hsurj⟩
        have : Module.finrank (ResidueField A) k' = 1 := by
          rw [← e.finrank_eq, Module.finrank_self]
        omega
      obtain ⟨α, hα⟩ : ∃ α : k', α ∉ Set.range (algebraMap (ResidueField A) k') := by
        by_contra! hall; exact hnot_surj hall
      let k₁ := IntermediateField.adjoin (ResidueField A) ({α} : Set k')
      have _ : FiniteDimensional (ResidueField A) k₁ := Module.Finite.of_injective
        (IsScalarTower.toAlgHom (ResidueField A) k₁ k').toLinearMap
        (IsScalarTower.toAlgHom (ResidueField A) k₁ k').injective
      have _ : FiniteDimensional k₁ k' := Module.Finite.right (ResidueField A) k₁ k'
      have hα_int : IsIntegral (ResidueField A) α := Algebra.IsIntegral.isIntegral α
      let g := minpoly (ResidueField A) α
      have hg_mon : g.Monic := minpoly.monic hα_int
      have hg_irr : Irreducible g := minpoly.irreducible hα_int
      have hdeg_gt1 : 1 < g.natDegree := by
        have hpos_g : 0 < g.natDegree :=
          Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg_irr)
        refine lt_of_le_of_ne hpos_g fun h1 ↦ hα ?_
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          ((Polynomial.degree_eq_iff_natDegree_eq hg_irr.ne_zero).mpr h1.symm)
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
        have hq0 : q ≠ 0 := fun h0 ↦ hg_irr.ne_zero (by simp [hq, h0])
        have hqdeg : q.natDegree = 0 := by
          have h2 := congrArg Polynomial.natDegree hq
          rw [← h1, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0,
            Polynomial.natDegree_X_sub_C] at h2; omega
        have hq1 : q = 1 := by
          have hlc := congrArg Polynomial.leadingCoeff hq
          rw [hg_mon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C,
            one_mul, Polynomial.leadingCoeff, hqdeg] at hlc
          rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, ← hlc, map_one]
        refine ⟨r, ?_⟩
        have h0 := minpoly.aeval (ResidueField A) α
        rw [show minpoly (ResidueField A) α = g from rfl, hq, hq1, mul_one, map_sub, aeval_X,
          aeval_C, sub_eq_zero] at h0
        exact h0.symm
      have hfin_k₁ : Module.finrank (ResidueField A) k₁ = g.natDegree :=
        IntermediateField.adjoin.finrank hα_int
      have hfin_k'_lt : Module.finrank k₁ k' < n := by
        have hmul := Module.finrank_mul_finrank (ResidueField A) k₁ k'
        rw [hn, hfin_k₁] at hmul
        have hpos' : 0 < Module.finrank k₁ k' := Module.finrank_pos
        nlinarith
      obtain ⟨f, hf_mon, hf_map, hf_deg⟩ := exists_monic_map_eq_residue A g hg_mon
      have hfK_irr : Irreducible (f.map A.subtype) :=
        irreducible_map_subtype_of_monic_irreducible_residue A hf_mon (hf_map.symm ▸ hg_irr)
      let L := AdjoinRoot (f.map A.subtype)
      have _ : Fact (Irreducible (f.map A.subtype)) := ⟨hfK_irr⟩
      have _ : FiniteDimensional K L :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hfK_irr.ne_zero).basis
      have hfinL : Module.finrank K L = g.natDegree := by
        rw [(AdjoinRoot.powerBasis hfK_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
          hf_mon.natDegree_map, hf_deg]
      have _ : HenselianLocalRing (A.comapResidue B) :=
        (henselianLocalRing_comapResidue_iff A B).mpr ⟨inferInstance, inferInstance⟩
      let W := A.algebraicExtension L
      let C_L := (A.comapResidue B).algebraicExtension L
      have hW_eq : W = coarsenOver A C_L :=
        A.eq_of_comap_eq (A.comap_algebraicExtension (L := L))
          (comap_coarsenOver ((A.comapResidue B).comap_algebraicExtension (L := L) ▸
            A.comapResidue_le B))
      have hC_LW : C_L ≤ W := hW_eq.symm ▸ le_coarsenOver A C_L
      let B_W := W.mapResidue C_L hC_LW
      have hBW_comap : B_W.comap (algebraMap (ResidueField A) (ResidueField W)) = B := by
        ext r
        obtain ⟨a, rfl⟩ := residue_surjective r
        rw [mem_comap, ResidueField.algebraMap_residue, mem_mapResidue_iff]
        have hCLcom : C_L.comap (algebraMap K L) = A.comapResidue B :=
          (A.comapResidue B).comap_algebraicExtension (L := L)
        constructor
        · rintro ⟨w, hw, hwC⟩
          have hmem : algebraMap K L (a : K) ∈ W.comapResidue (W.mapResidue C_L hC_LW) :=
            (W.mem_comapResidue_iff).mpr ⟨(algebraMap A W a).2,
              (W.mem_mapResidue_iff).mpr ⟨w, hw, hwC⟩⟩
          rw [W.comapResidue_mapResidue C_L hC_LW] at hmem
          exact ((A.mem_comapResidue_iff).mp (hCLcom ▸ mem_comap.mpr hmem)).2
        · intro hrB
          exact ⟨algebraMap A W a, rfl,
            mem_comap.mp (hCLcom.symm ▸ (A.mem_comapResidue_iff).mpr ⟨a.2, hrB⟩)⟩
      let β : L := AdjoinRoot.root (f.map A.subtype)
      have hβ_int : IsIntegral A β := ⟨f, hf_mon, by
        have hcomp : algebraMap A L = (algebraMap K L).comp A.subtype := rfl
        rw [hcomp, ← Polynomial.eval₂_map]
        exact AdjoinRoot.eval₂_root (f.map A.subtype)⟩
      have hβW : β ∈ W := (A.mem_algebraicExtension_iff).mpr hβ_int
      let βbar : ResidueField W := residue W ⟨β, hβW⟩
      have hβbar_root : aeval βbar g = 0 := by
        rw [← hf_map, Polynomial.aeval_def, Polynomial.eval₂_map]
        have h0 : f.eval₂ (algebraMap A W) ⟨β, hβW⟩ = 0 := by
          apply Subtype.ext
          rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
          have h1 := AdjoinRoot.eval₂_root (f.map A.subtype)
          rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range] at h1
          exact h1
        have h2 := congrArg (residue W) h0
        rw [map_zero, Polynomial.hom_eval₂] at h2
        have hcomp : (algebraMap (ResidueField A) (ResidueField W)).comp (residue A) =
            (residue W).comp (algebraMap A W) := RingHom.ext fun a ↦
          ResidueField.algebraMap_residue a
        rwa [hcomp]
      have _ : FiniteDimensional (ResidueField A) (ResidueField W) :=
        A.finiteDimensional_residueField W
      have hβbar_ev : g.eval₂ (Algebra.ofId (ResidueField A) (ResidueField W)) βbar = 0 := by
        simpa [Polynomial.aeval_def] using hβbar_root
      let φ : k₁ →ₐ[ResidueField A] ResidueField W :=
        (AdjoinRoot.liftAlgHom g (Algebra.ofId (ResidueField A) (ResidueField W))
          βbar hβbar_ev).comp
          (IntermediateField.adjoinRootEquivAdjoin (ResidueField A) hα_int).symm.toAlgHom
      have hfinW_ge : g.natDegree ≤ Module.finrank (ResidueField A) (ResidueField W) := by
        rw [← hfin_k₁]
        exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
      have hfinW_le : Module.finrank (ResidueField A) (ResidueField W) ≤ g.natDegree := by
        have hle := A.ramificationIndex_mul_residueDegree_le_finrank W
        rw [hfinL, A.residueDegree_def] at hle
        have hepos := A.ramificationIndex_pos W
        nlinarith
      have hfinW_eq : Module.finrank (ResidueField A) (ResidueField W) = g.natDegree :=
        le_antisymm hfinW_le hfinW_ge
      have hφ_surj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
          (hfin_k₁.trans hfinW_eq.symm)).mp φ.injective
      let e₁ : k₁ ≃ₐ[ResidueField A] ResidueField W :=
        AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
      have hBW_def : B_W.ramificationIndexOver (ResidueField A) *
          B_W.residueDegreeOver (ResidueField A) = g.natDegree := by
        have hCL_eq := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq
          (A.comapResidue B)).mp hC L
        rw [(A.comapResidue B).ramificationIndex_eq_ramificationIndexOver,
          (A.comapResidue B).residueDegree_eq_residueDegreeOver, hfinL] at hCL_eq
        have hram := ramificationIndexOver_eq_mul_mapResidue (K := K) hC_LW
        have hres := residueDegreeOver_mapResidue_eq (K := K) hC_LW
        have heW1 : W.ramificationIndexOver K = 1 := by
          have hle := A.ramificationIndex_mul_residueDegree_le_finrank W
          rw [A.ramificationIndex_eq_ramificationIndexOver, A.residueDegree_def,
            hfinW_eq, hfinL] at hle
          have hposW := A.ramificationIndex_pos W
          rw [A.ramificationIndex_eq_ramificationIndexOver] at hposW
          nlinarith
        change C_L.ramificationIndexOver K * C_L.residueDegreeOver K = g.natDegree at hCL_eq
        rw [hram, ← hres, heW1, one_mul] at hCL_eq
        have hgen : ∀ (A' : ValuationSubring K) (hA' : W.comap (algebraMap K L) = A'),
            let _ : Algebra (ResidueField A') (ResidueField W) := by
              have _ := hasExtension_of_comap_eq hA'; exact inferInstance
            B_W.ramificationIndexOver (ResidueField A') *
              B_W.residueDegreeOver (ResidueField A') =
              B_W.ramificationIndexOver (ResidueField (W.comap (algebraMap K L))) *
                B_W.residueDegreeOver (ResidueField (W.comap (algebraMap K L))) := by
          intro A' hA'; subst hA'; rfl
        exact (hgen A (A.comap_algebraicExtension (L := L))).trans hCL_eq
      have hB₁_comap : B_W.comap e₁.toRingHom = B.algebraicExtension k₁ := by
        rw [B.eq_algebraicExtension_iff]
        ext r; rw [mem_comap, mem_comap, ← hBW_comap, mem_comap]
        change e₁ (algebraMap (ResidueField A) k₁ r) ∈ B_W ↔ _
        rw [e₁.commutes]
      have hd₁ : henselianDefect (B.comap_algebraicExtension (L := k₁)) = 1 := by
        have htr := ramificationIndexOver_mul_residueDegreeOver_of_algEquiv e₁ hB₁_comap
        have hhost := finrank_eq_henselianDefect_mul (B.comap_algebraicExtension (L := k₁))
        rw [extRamificationIndex_eq_ramificationIndex, inertiaDegree_eq_residueDegree,
          B.ramificationIndex_eq_ramificationIndexOver, B.residueDegree_eq_residueDegreeOver,
          mul_assoc, htr, hBW_def, hfin_k₁] at hhost
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g.natDegree) (by rw [one_mul, ← hhost])
      have hCL_def : C_L.IsDefectless := isDefectless_algebraicExtension hC
      have hCL_eq_comp : W.comapResidue B_W = C_L := W.comapResidue_mapResidue C_L hC_LW
      have _ : HenselianLocalRing B_W :=
        ((henselianLocalRing_comapResidue_iff W B_W).mp (hCL_eq_comp.symm ▸ inferInstance)).2
      let _ : Algebra (ResidueField W) k' :=
        RingHom.toAlgebra ((algebraMap k₁ k').comp e₁.symm.toRingHom)
      have _ : FiniteDimensional (ResidueField W) k' :=
        finiteDimensional_of_ringEquiv_base e₁.symm.toRingEquiv
      have hfin_Wk'_eq : Module.finrank (ResidueField W) k' = Module.finrank k₁ k' :=
        Algebra.finrank_eq_of_equiv_equiv e₁.symm.toRingEquiv (RingEquiv.refl k') rfl
      have hd_Wk' : henselianDefect (B_W.comap_algebraicExtension (L := k')) = 1 :=
        ih (Module.finrank k₁ k') hfin_k'_lt W B_W (hCL_eq_comp.symm ▸ hCL_def) k' hfin_Wk'_eq
      have hd₂ : henselianDefect ((B.algebraicExtension k₁).comap_algebraicExtension (L := k')) =
          1 := by
        let B' := (B.algebraicExtension k₁).algebraicExtension k'
        have hB'_comap_W : B'.comap (algebraMap (ResidueField W) k') = B_W := by
          ext x; rw [mem_comap]
          change algebraMap k₁ k' (e₁.symm x) ∈ B' ↔ x ∈ B_W
          rw [← mem_comap (f := algebraMap k₁ k'),
            (B.algebraicExtension k₁).comap_algebraicExtension (L := k'),
            ← hB₁_comap, mem_comap]
          change e₁ (e₁.symm x) ∈ B_W ↔ x ∈ B_W
          rw [e₁.apply_symm_apply]
        have hB'_eq_W : B' = B_W.algebraicExtension k' :=
          (B_W.eq_algebraicExtension_iff).mpr hB'_comap_W
        have hhost1 := finrank_eq_henselianDefect_mul
          ((B.algebraicExtension k₁).comap_algebraicExtension (L := k'))
        have hhost2 := finrank_eq_henselianDefect_mul (B_W.comap_algebraicExtension (L := k'))
        rw [extRamificationIndex_eq_ramificationIndex, inertiaDegree_eq_residueDegree,
          (B.algebraicExtension k₁).ramificationIndex_eq_ramificationIndexOver,
          (B.algebraicExtension k₁).residueDegree_eq_residueDegreeOver] at hhost1
        rw [extRamificationIndex_eq_ramificationIndex, inertiaDegree_eq_residueDegree,
          B_W.ramificationIndex_eq_ramificationIndexOver,
          B_W.residueDegree_eq_residueDegreeOver, hd_Wk', one_mul, hfin_Wk'_eq, ← hB'_eq_W]
          at hhost2
        obtain ⟨he_same, hf_same⟩ :=
          ramificationIndexOver_and_residueDegreeOver_of_ringEquiv_base e₁.symm.toRingEquiv B'
        rw [← he_same, ← hf_same, mul_assoc, ← hhost2] at hhost1
        exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos (by rw [one_mul, ← hhost1])
      have hAC : ((B.algebraicExtension k₁).algebraicExtension k').comap
          (algebraMap (ResidueField A) k') = B := by
        rw [IsScalarTower.algebraMap_eq (ResidueField A) k₁ k', ← ValuationSubring.comap_comap,
          (B.algebraicExtension k₁).comap_algebraicExtension (L := k'),
          B.comap_algebraicExtension (L := k₁)]
      have hEq : (B.algebraicExtension k₁).algebraicExtension k' = B.algebraicExtension k' :=
        (B.eq_algebraicExtension_iff).mpr hAC
      have htower := henselianDefect_tower (B.comap_algebraicExtension (L := k₁))
        ((B.algebraicExtension k₁).comap_algebraicExtension (L := k')) hAC
      rw [hd₁, hd₂, one_mul] at htower
      exact (henselianDefect_congr_right (B.comap_algebraicExtension (L := k')) hAC hEq.symm).trans
        htower

/-- **Anscombe–Jahnke Lemma 2.9.** Over Henselian `A` and `B`, the composite valuation subring
`A.comapResidue B` is defectless if and only if both `A` and `B` are defectless. -/
theorem isDefectless_comapResidue_iff {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (B : ValuationSubring (ResidueField A)) [HenselianLocalRing B] :
    (A.comapResidue B).IsDefectless ↔ A.IsDefectless ∧ B.IsDefectless := by
  have _ : HenselianLocalRing (A.comapResidue B) :=
    (henselianLocalRing_comapResidue_iff A B).mpr ⟨inferInstance, inferInstance⟩
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · rw [isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
      intro L _ _ _
      let W := A.algebraicExtension L
      let C_L := (A.comapResidue B).algebraicExtension L
      have hW_eq : W = coarsenOver A C_L :=
        A.eq_of_comap_eq (A.comap_algebraicExtension (L := L))
          (comap_coarsenOver ((A.comapResidue B).comap_algebraicExtension (L := L) ▸
            A.comapResidue_le B))
      have hC_LW : C_L ≤ W := hW_eq.symm ▸ le_coarsenOver A C_L
      have hCeq := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq
        (A.comapResidue B)).mp hC L
      rw [(A.comapResidue B).ramificationIndex_eq_ramificationIndexOver,
        (A.comapResidue B).residueDegree_eq_residueDegreeOver] at hCeq
      change C_L.ramificationIndexOver K * C_L.residueDegreeOver K = Module.finrank K L at hCeq
      rw [ramificationIndexOver_eq_mul_mapResidue (K := K) hC_LW,
        ← residueDegreeOver_mapResidue_eq (K := K) hC_LW, mul_assoc] at hCeq
      have hB_le : (W.mapResidue C_L hC_LW).ramificationIndexOver
            (ResidueField (W.comap (algebraMap K L))) *
          (W.mapResidue C_L hC_LW).residueDegreeOver
            (ResidueField (W.comap (algebraMap K L))) ≤ W.residueDegreeOver K := by
        let A₀ := W.comap (algebraMap K L)
        let B₀ := (W.mapResidue C_L hC_LW).comap (algebraMap (ResidueField A₀) (ResidueField W))
        have _ : B₀.valuation.HasExtension (W.mapResidue C_L hC_LW).valuation :=
          hasExtension_of_comap_eq rfl
        have _ : FiniteDimensional (ResidueField A₀) (ResidueField W) :=
          A₀.finiteDimensional_residueField W
        have hle := B₀.ramificationIndex_mul_residueDegree_le_finrank (W.mapResidue C_L hC_LW)
        rwa [B₀.ramificationIndex_eq_ramificationIndexOver,
          B₀.residueDegree_eq_residueDegreeOver, ← residueDegreeOver_def] at hle
      have hW_le := A.ramificationIndex_mul_residueDegree_le_finrank W
      rw [A.ramificationIndex_eq_ramificationIndexOver,
        A.residueDegree_eq_residueDegreeOver] at hW_le
      have hsq : Module.finrank K L ≤ W.ramificationIndexOver K * W.residueDegreeOver K := by
        rw [← hCeq]; exact Nat.mul_le_mul_left _ hB_le
      rw [A.ramificationIndex_eq_ramificationIndexOver, A.residueDegree_eq_residueDegreeOver]
      exact le_antisymm hW_le hsq
    · rw [isDefectless_iff_henselianDefect_eq_one]
      intro k' _ _ _
      exact henselianDefect_comapResidue_right_aux
        (Module.finrank (ResidueField A) k') A B hC k' rfl
  · rintro ⟨hA, hB⟩
    rw [isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
    intro L _ _ _
    let W := A.algebraicExtension L
    let C_L := (A.comapResidue B).algebraicExtension L
    have hW_eq : W = coarsenOver A C_L :=
      A.eq_of_comap_eq (A.comap_algebraicExtension (L := L))
        (comap_coarsenOver ((A.comapResidue B).comap_algebraicExtension (L := L) ▸
          A.comapResidue_le B))
    have hC_LW : C_L ≤ W := hW_eq.symm ▸ le_coarsenOver A C_L
    rw [(A.comapResidue B).ramificationIndex_eq_ramificationIndexOver,
      (A.comapResidue B).residueDegree_eq_residueDegreeOver]
    change C_L.ramificationIndexOver K * C_L.residueDegreeOver K = Module.finrank K L
    rw [ramificationIndexOver_eq_mul_mapResidue (K := K) hC_LW,
      ← residueDegreeOver_mapResidue_eq (K := K) hC_LW, mul_assoc]
    have hgen : ∀ (A' : ValuationSubring K) (hA' : W.comap (algebraMap K L) = A')
        [HenselianLocalRing A'] (B' : ValuationSubring (ResidueField A')) [HenselianLocalRing B']
        (_hB' : B'.IsDefectless) (_hCL' : C_L.comap (algebraMap K L) = A'.comapResidue B'),
        (W.mapResidue C_L hC_LW).ramificationIndexOver
            (ResidueField (W.comap (algebraMap K L))) *
          (W.mapResidue C_L hC_LW).residueDegreeOver
            (ResidueField (W.comap (algebraMap K L))) = W.residueDegreeOver K := by
      intro A' hA' _ B' _ hB' hCL'
      subst hA'
      have _ : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
        (W.comap (algebraMap K L)).finiteDimensional_residueField W
      have hmap_comap : (W.mapResidue C_L hC_LW).comap
          (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)) = B' := by
        rw [comap_mapResidue_eq (K := K) hC_LW]
        convert (W.comap (algebraMap K L)).mapResidue_comapResidue B' using 1
        ext r; rw [mem_mapResidue_iff, mem_mapResidue_iff, hCL']
      have hB'eq : W.mapResidue C_L hC_LW = B'.algebraicExtension (ResidueField W) :=
        (B'.eq_algebraicExtension_iff).mpr hmap_comap
      have hdefB := (isDefectless_iff_ramificationIndex_mul_residueDegree_eq B').mp hB'
        (ResidueField W)
      rw [B'.ramificationIndex_eq_ramificationIndexOver,
        B'.residueDegree_eq_residueDegreeOver, ← hB'eq] at hdefB
      exact hdefB.trans (residueDegreeOver_def K W).symm
    rw [hgen A (A.comap_algebraicExtension (L := L)) B hB
        ((A.comapResidue B).comap_algebraicExtension (L := L)),
      ← A.ramificationIndex_eq_ramificationIndexOver, ← A.residueDegree_eq_residueDegreeOver]
    exact (isDefectless_iff_ramificationIndex_mul_residueDegree_eq A).mp hA L

/-- For any `p ≠ 0`, `A.comapResidue B` has a `p`-divisible value group if and only if both `A`
and `B` do. -/
theorem isPDivisibleValueGroup_comapResidue_iff {K : Type*} [Field K] (A : ValuationSubring K)
    (B : ValuationSubring (ResidueField A)) {p : ℕ} (hp : p ≠ 0) :
    (A.comapResidue B).IsPDivisibleValueGroup p ↔
      A.IsPDivisibleValueGroup p ∧ B.IsPDivisibleValueGroup p := by
  let C := A.comapResidue B
  let π : C.ValueGroupˣ →* A.ValueGroupˣ :=
    Units.map (C.mapOfLE A (A.comapResidue_le B)).toMonoidHom
  let ι : B.ValueGroupˣ →* C.ValueGroupˣ := (A.valueGroupConvexEmbedding B).toMonoidHom
  have hπ_surj : Function.Surjective π := unitsMap_mapOfLE_surjective (A.comapResidue_le B)
  have hι_inj : Function.Injective ι := A.valueGroupConvexEmbedding_injective B
  have hexact : ι.range = π.ker := A.range_valueGroupConvexEmbedding_eq_ker B
  constructor
  · intro hC
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := hπ_surj a
      obtain ⟨d, hd⟩ := hC c
      exact ⟨π d, by rw [← map_pow, hd]⟩
    · obtain ⟨d, hd⟩ := hC (ι b)
      have hπd_pow : (π d) ^ p = 1 := by
        rw [← map_pow, hd]
        exact MonoidHom.mem_ker.mp (hexact ▸ ⟨b, rfl⟩)
      have hπd : π d = 1 := pow_eq_pow_imp_eq hp (hπd_pow.trans (one_pow p).symm)
      obtain ⟨h, hh⟩ : d ∈ ι.range := hexact.symm ▸ MonoidHom.mem_ker.mpr hπd
      exact ⟨h, hι_inj (by rw [map_pow, hh, hd])⟩
  · rintro ⟨hA, hB⟩ c
    obtain ⟨a, ha⟩ := hA (π c)
    obtain ⟨d, hd⟩ := hπ_surj a
    have hker : c * (d ^ p)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hd, ha, mul_inv_cancel]
    obtain ⟨b, hb⟩ : c * (d ^ p)⁻¹ ∈ ι.range := hexact ▸ hker
    obtain ⟨h, hh⟩ := hB b
    refine ⟨ι h * d, ?_⟩
    rw [mul_pow, ← map_pow, hh, hb, inv_mul_cancel_right]

/-- A composite valuation subring `A.comapResidue B` has a divisible value group if and only if
both `A` and `B` have divisible value groups. -/
theorem isDivisibleValueGroup_comapResidue_iff {K : Type*} [Field K] (A : ValuationSubring K)
    (B : ValuationSubring (ResidueField A)) :
    (A.comapResidue B).IsDivisibleValueGroup ↔
      A.IsDivisibleValueGroup ∧ B.IsDivisibleValueGroup := by
  constructor
  · intro hC
    exact ⟨fun n hn ↦ ((isPDivisibleValueGroup_comapResidue_iff A B hn).mp (hC n hn)).1,
      fun n hn ↦ ((isPDivisibleValueGroup_comapResidue_iff A B hn).mp (hC n hn)).2⟩
  · rintro ⟨hA, hB⟩ n hn
    exact (isPDivisibleValueGroup_comapResidue_iff A B hn).mpr ⟨hA n hn, hB n hn⟩

/-- Composition stability of tameness with divisible value group: `A.comapResidue B` is tame with
divisible value group if and only if both `A` and `B` are tame with divisible value groups. -/
theorem isTame_and_isDivisibleValueGroup_comapResidue_iff {K : Type u} [Field K]
    (A : ValuationSubring K) (B : ValuationSubring (ResidueField A)) :
    ((A.comapResidue B).IsTame ∧ (A.comapResidue B).IsDivisibleValueGroup) ↔
      (A.IsTame ∧ A.IsDivisibleValueGroup) ∧ (B.IsTame ∧ B.IsDivisibleValueGroup) := by
  let eRes := A.residueFieldComapResidueEquiv B
  constructor
  · rintro ⟨⟨hHC, hdefC, _, _⟩, hdivC⟩
    have ⟨hHA, hHB⟩ := (henselianLocalRing_comapResidue_iff A B).mp hHC
    have ⟨hdefA, hdefB⟩ := (isDefectless_comapResidue_iff A B).mp hdefC
    have ⟨hdivA, hdivB⟩ := (isDivisibleValueGroup_comapResidue_iff A B).mp hdivC
    have hperfB : PerfectField (ResidueField B) := PerfectField.of_ringEquiv eRes
    have hB_tame : B.IsTame :=
      ⟨hHB, hdefB, hperfB, fun p hp _ ↦ hdivB.isPDivisibleValueGroup hp.ne_zero⟩
    have hperfA : PerfectField (ResidueField A) := hB_tame.perfectField
    have hA_tame : A.IsTame :=
      ⟨hHA, hdefA, hperfA, fun p hp _ ↦ hdivA.isPDivisibleValueGroup hp.ne_zero⟩
    exact ⟨⟨hA_tame, hdivA⟩, ⟨hB_tame, hdivB⟩⟩
  · rintro ⟨⟨⟨hHA, hdefA, _, _⟩, hdivA⟩, ⟨⟨hHB, hdefB, hperfB, _⟩, hdivB⟩⟩
    have hHC : HenselianLocalRing (A.comapResidue B) :=
      (henselianLocalRing_comapResidue_iff A B).mpr ⟨hHA, hHB⟩
    have hdefC : (A.comapResidue B).IsDefectless :=
      (isDefectless_comapResidue_iff A B).mpr ⟨hdefA, hdefB⟩
    have hdivC : (A.comapResidue B).IsDivisibleValueGroup :=
      (isDivisibleValueGroup_comapResidue_iff A B).mpr ⟨hdivA, hdivB⟩
    have hperfC : PerfectField (ResidueField (A.comapResidue B)) :=
      PerfectField.of_ringEquiv eRes.symm
    exact ⟨⟨hHC, hdefC, hperfC, fun p hp _ ↦ hdivC.isPDivisibleValueGroup hp.ne_zero⟩, hdivC⟩

end CompositeStability

/-! ### 3. Independent Defect and $p$-Henselian Valuations -/

section IndependentDefectAndPHenselian

/-- The *ramification ideal* `Σ_{L/K}` of a valuation extension `B` of `A` in `L / K`, generated
in `B` by all elements `σ(a)/a - 1` lying in `B` for `σ ∈ Aut_K(L)` and `a ∈ Lˣ`. -/
def ramificationIdeal {K L : Type u} [Field K] [Field L] [Algebra K L]
    (_A : ValuationSubring K) (B : ValuationSubring L) : Ideal B :=
  Ideal.span {b : B | ∃ (σ : L ≃ₐ[K] L) (a : L), a ≠ 0 ∧ (b : L) = σ a / a - 1}

/-- Definitional formula for `ValuationSubring.ramificationIdeal`. -/
theorem ramificationIdeal_def {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L) :
    A.ramificationIdeal B =
      Ideal.span {b : B | ∃ (σ : L ≃ₐ[K] L) (a : L), a ≠ 0 ∧ (b : L) = σ a / a - 1} := by rfl

/-- A Galois defect extension `L / K` of prime degree `p` over a Henselian valuation subring `A`
has *independent defect* (in the sense of Kuhlmann–Rzepka) if its ramification ideal
`Σ = A.ramificationIdeal B` is a nonzero idempotent prime ideal (`Σ.IsPrime`, `Σ ≠ ⊥`,
`Σ * Σ = Σ`). -/
def IsIndependentDefect {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    (hAB : B.comap (algebraMap K L) = A) (p : ℕ) : Prop :=
  p.Prime ∧ Module.finrank K L = p ∧ ValuationSubring.henselianDefect hAB = p ∧
    (A.ramificationIdeal B).IsPrime ∧ A.ramificationIdeal B ≠ ⊥ ∧
    A.ramificationIdeal B * A.ramificationIdeal B = A.ramificationIdeal B

/-- Definitional unfolding of `ValuationSubring.IsIndependentDefect`. -/
theorem isIndependentDefect_def {K L : Type u} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L) (hAB : B.comap (algebraMap K L) = A)
    (p : ℕ) :
    A.IsIndependentDefect B hAB p =
      (p.Prime ∧ Module.finrank K L = p ∧ ValuationSubring.henselianDefect hAB = p ∧
        (A.ramificationIdeal B).IsPrime ∧ A.ramificationIdeal B ≠ ⊥ ∧
        A.ramificationIdeal B * A.ramificationIdeal B = A.ramificationIdeal B) := by rfl

/-- Characterization of `ValuationSubring.IsIndependentDefect`. -/
@[simp]
theorem isIndependentDefect_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L} {hAB : B.comap (algebraMap K L) = A}
    {p : ℕ} :
    A.IsIndependentDefect B hAB p ↔
      p.Prime ∧ Module.finrank K L = p ∧ ValuationSubring.henselianDefect hAB = p ∧
        (A.ramificationIdeal B).IsPrime ∧ A.ramificationIdeal B ≠ ⊥ ∧
        A.ramificationIdeal B * A.ramificationIdeal B = A.ramificationIdeal B := by exact Iff.rfl

/-- A valuation subring `A ⊆ K` is *`p`-Henselian* if `A` admits a unique extension to every
Galois extension `L / K` of degree `p`. -/
def IsPHenselian {K : Type u} [Field K] (A : ValuationSubring K) (p : ℕ) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    Module.finrank K L = p →
      ∀ B₁ B₂ : ValuationSubring L,
        B₁.comap (algebraMap K L) = A → B₂.comap (algebraMap K L) = A → B₁ = B₂

/-- Definitional unfolding of `ValuationSubring.IsPHenselian`. -/
theorem isPHenselian_def {K : Type u} [Field K] (A : ValuationSubring K) (p : ℕ) :
    A.IsPHenselian p =
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
        Module.finrank K L = p →
          ∀ B₁ B₂ : ValuationSubring L,
            B₁.comap (algebraMap K L) = A → B₂.comap (algebraMap K L) = A → B₁ = B₂ := by rfl

/-- Characterization of `ValuationSubring.IsPHenselian`. -/
@[simp]
theorem isPHenselian_iff {K : Type u} [Field K] {A : ValuationSubring K} {p : ℕ} :
    A.IsPHenselian p ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
        Module.finrank K L = p →
          ∀ B₁ B₂ : ValuationSubring L,
            B₁.comap (algebraMap K L) = A → B₂.comap (algebraMap K L) = A → B₁ = B₂ := by
  exact Iff.rfl

/-- Every Henselian valuation subring is `p`-Henselian for all `p : ℕ`. -/
theorem isPHenselian_of_henselianLocalRing {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (p : ℕ) : A.IsPHenselian p :=
  fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ A.eq_of_comap_eq h₁ h₂

/-- A field `K` satisfies `HasDegreePGaloisExt K p` if it admits a Galois extension of degree
`p`. -/
def HasDegreePGaloisExt (K : Type u) [Field K] (p : ℕ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L),
    Module.finrank K L = p

/-- Definitional unfolding of `ValuationSubring.HasDegreePGaloisExt`. -/
theorem hasDegreePGaloisExt_def (K : Type u) [Field K] (p : ℕ) :
    HasDegreePGaloisExt K p =
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
        (_ : IsGalois K L), Module.finrank K L = p := by rfl

/-- Characterization of `ValuationSubring.HasDegreePGaloisExt`. -/
@[simp]
theorem hasDegreePGaloisExt_iff {K : Type u} [Field K] {p : ℕ} :
    HasDegreePGaloisExt K p ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
        (_ : IsGalois K L), Module.finrank K L = p := by exact Iff.rfl

/-- A valuation subring `A ⊆ K` is a *canonical `p`-Henselian valuation* if it is `p`-Henselian,
comparable with every `p`-Henselian valuation subring of `K`, and nontrivial whenever `K` admits
both a degree-`p` Galois extension and a nontrivial `p`-Henselian valuation subring. -/
def IsCanonicalPHenselian {K : Type u} [Field K] (A : ValuationSubring K) (p : ℕ) : Prop :=
  A.IsPHenselian p ∧ (∀ U : ValuationSubring K, U.IsPHenselian p → A ≤ U ∨ U ≤ A) ∧
    (HasDegreePGaloisExt K p → (∃ U : ValuationSubring K, U ≠ ⊤ ∧ U.IsPHenselian p) → A ≠ ⊤)

/-- Definitional unfolding of `ValuationSubring.IsCanonicalPHenselian`. -/
theorem isCanonicalPHenselian_def {K : Type u} [Field K] (A : ValuationSubring K) (p : ℕ) :
    A.IsCanonicalPHenselian p =
      (A.IsPHenselian p ∧ (∀ U : ValuationSubring K, U.IsPHenselian p → A ≤ U ∨ U ≤ A) ∧
        (HasDegreePGaloisExt K p → (∃ U : ValuationSubring K, U ≠ ⊤ ∧ U.IsPHenselian p) →
          A ≠ ⊤)) := by rfl

/-- Characterization of `ValuationSubring.IsCanonicalPHenselian`. -/
@[simp]
theorem isCanonicalPHenselian_iff {K : Type u} [Field K] {A : ValuationSubring K} {p : ℕ} :
    A.IsCanonicalPHenselian p ↔
      A.IsPHenselian p ∧ (∀ U : ValuationSubring K, U.IsPHenselian p → A ≤ U ∨ U ≤ A) ∧
        (HasDegreePGaloisExt K p → (∃ U : ValuationSubring K, U ≠ ⊤ ∧ U.IsPHenselian p) →
          A ≠ ⊤) := by exact Iff.rfl

/-- Concrete witness: the trivial valuation subring `⊤` on `ℚ` is `p`-Henselian for all `p`. -/
theorem isPHenselian_top_rat (p : ℕ) : (⊤ : ValuationSubring ℚ).IsPHenselian p :=
  fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ (eq_top_of_comap_eq_top h₁).trans (eq_top_of_comap_eq_top h₂).symm

end IndependentDefectAndPHenselian

end ValuationSubring

/-! ### 4. Hahn Series Fields are Defectless and Tame -/

namespace HahnSeries

section HahnSeriesTame

variable (Γ : Type u) (k : Type u) [LinearOrder Γ] [AddCommGroup Γ] [IsOrderedAddMonoid Γ]
  [Field k]

/-- Canonical ring isomorphism identifying the residue field of
`(HahnSeries.valuation Γ k).valuationSubring` with the coefficient field `k`. -/
noncomputable def residueFieldValuationSubringEquiv :
    ResidueField (HahnSeries.valuation Γ k).valuationSubring ≃+* k :=
  (ResidueField.mapEquiv (nonnegSubringRingEquivValuationSubring Γ k).symm).trans
    (residueFieldNonnegSubringEquivField Γ k)

/-- Inverse action of `HahnSeries.residueFieldValuationSubringEquiv` on constants `c : k`. -/
theorem residueFieldValuationSubringEquiv_symm_apply (c : k) :
    (residueFieldValuationSubringEquiv Γ k).symm c =
      residue (HahnSeries.valuation Γ k).valuationSubring
        ⟨C c, (mem_valuation_valuationSubring_iff (C c)).mpr
          (mem_nonnegSubring_iff.mp (C_mem_nonnegSubring c))⟩ := by
  apply (residueFieldValuationSubringEquiv Γ k).injective
  rw [RingEquiv.apply_symm_apply]
  dsimp [residueFieldValuationSubringEquiv]
  rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
  change c = residueFieldNonnegSubringEquivField Γ k
    (residue (nonnegSubring Γ k)
      ((nonnegSubringRingEquivValuationSubring Γ k).symm
        ⟨C c, (mem_valuation_valuationSubring_iff (C c)).mpr
          (mem_nonnegSubring_iff.mp (C_mem_nonnegSubring c))⟩))
  have h1 : (nonnegSubringRingEquivValuationSubring Γ k).symm
      ⟨C c, (mem_valuation_valuationSubring_iff (C c)).mpr
        (mem_nonnegSubring_iff.mp (C_mem_nonnegSubring c))⟩ =
      nonnegC Γ k c := by
    apply (nonnegSubringRingEquivValuationSubring Γ k).injective
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext rfl
  rw [h1, residueFieldNonnegSubringEquivField_residue]
  simp [nonnegC_def]

/-- Whenever `Γ` is nontrivial, `(HahnSeries.valuation Γ k).valuationSubring ≠ ⊤`. -/
theorem ne_top_valuationSubring_of_nontrivial [Nontrivial Γ] :
    (HahnSeries.valuation Γ k).valuationSubring ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_ne (0 : Γ)
  have hneg : ∃ γ : Γ, γ < 0 := by
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨g, h⟩
    · exact ⟨-g, neg_lt_zero.mpr h⟩
  obtain ⟨γ, hγ⟩ := hneg
  intro htop
  have hmem : single γ (1 : k) ∈ (HahnSeries.valuation Γ k).valuationSubring :=
    htop ▸ ValuationSubring.mem_top _
  have h0 : (0 : WithTop Γ) ≤ (single γ (1 : k)).orderTop :=
    (mem_valuation_valuationSubring_iff _).mp hmem
  rw [orderTop_single one_ne_zero] at h0
  exact not_lt_of_ge (WithTop.coe_le_coe.mp h0) hγ

/-- **Hahn series fields are defectless.** For any linearly ordered abelian group `Γ` and field
`k`, the Hahn valuation subring `(HahnSeries.valuation Γ k).valuationSubring` of `k⟦Γ⟧` is
defectless. -/
theorem isDefectless_valuationSubring :
    (HahnSeries.valuation Γ k).valuationSubring.IsDefectless := by
  let A := (HahnSeries.valuation Γ k).valuationSubring
  rw [ValuationSubring.isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
  intro L _ _ _
  let O_L := A.algebraicExtension L
  let _ : Algebra k (ResidueField O_L) := RingHom.toAlgebra (residueFieldHom Γ k L)
  have hfin := finrank_eq_residue_mul_ramification (Γ := Γ) (K := k) (L := L) rfl
  have he : (valueGroupHom Γ k L).range.index = A.ramificationIndex O_L := by
    rw [A.ramificationIndex_eq_ramificationIndexOver, ValuationSubring.ramificationIndexOver_def]
    congr 1; ext g
    rw [MonoidHom.mem_range, ValuationSubring.mem_valueGroupSubgroup_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.ne_zero, by rw [← hu]; rfl⟩,
      fun ⟨x, hx0, hgx⟩ ↦ ⟨Units.mk0 x hx0, Units.ext hgx⟩⟩
  have hf : Module.finrank k (ResidueField O_L) = A.residueDegree O_L := by
    rw [ValuationSubring.residueDegree_def]
    let e := residueFieldValuationSubringEquiv Γ k
    have hcomm : (algebraMap k (ResidueField O_L)).comp e.toRingHom =
        (RingEquiv.refl (ResidueField O_L)).toRingHom.comp
          (algebraMap (ResidueField A) (ResidueField O_L)) := RingHom.ext fun r ↦ by
      have hr : r = e.symm (e r) := (e.symm_apply_apply r).symm
      rw [hr]
      change residueFieldHom Γ k L (e (e.symm (e r))) =
        algebraMap (ResidueField A) (ResidueField O_L) (e.symm (e r))
      rw [e.apply_symm_apply, residueFieldValuationSubringEquiv_symm_apply,
        ResidueField.algebraMap_residue, residueFieldHom_apply]
      rfl
    exact (Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl (ResidueField O_L)) hcomm).symm
  rw [mul_comm, ← hf, ← he]
  exact hfin.symm

/-- If multiplication by `n` is surjective on `Γ`, then
`(HahnSeries.valuation Γ k).valuationSubring` has an `n`-divisible value group. -/
theorem isPDivisibleValueGroup_valuationSubring_of_forall_nsmul {n : ℕ}
    (hΓ : ∀ g : Γ, ∃ h : Γ, n • h = g) :
    (HahnSeries.valuation Γ k).valuationSubring.IsPDivisibleValueGroup n := by
  let A := (HahnSeries.valuation Γ k).valuationSubring
  intro u
  obtain ⟨x, hx⟩ := A.valuation_surjective (u : A.ValueGroup)
  have hx0 : x ≠ 0 := by rintro rfl; exact u.ne_zero (by simpa using hx.symm)
  obtain ⟨h, hh⟩ := hΓ x.order
  let y : k⟦Γ⟧ := single h 1
  have hy0 : y ≠ 0 := single_ne_zero one_ne_zero
  refine ⟨Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hx]
  have hyp : y ^ n = single x.order 1 := by dsimp [y]; rw [single_pow, hh, one_pow]
  have hu_val : A.valuation ((unitPart x : nonnegSubring Γ k) : k⟦Γ⟧) = 1 := by
    have hord := orderTop_unitPart x
    have hne : ((unitPart x : nonnegSubring Γ k) : k⟦Γ⟧) ≠ 0 := fun h0 ↦ by simp [h0] at hord
    have hmem : ((unitPart x : nonnegSubring Γ k) : k⟦Γ⟧) ∈ A :=
      (mem_valuation_valuationSubring_iff _).mpr hord.ge
    have hinv_mem : (((unitPart x : nonnegSubring Γ k) : k⟦Γ⟧))⁻¹ ∈ A :=
      (mem_valuation_valuationSubring_iff _).mpr
        ((mem_nonnegSubring_and_inv_mem_iff hne).mpr hord).2
    exact le_antisymm ((A.valuation_le_one_iff _).mpr hmem) <| by
      have hle := (A.valuation_le_one_iff _).mpr hinv_mem
      rw [map_inv₀] at hle
      exact (inv_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hne))).mp hle
  rw [hyp]
  conv_rhs => rw [← single_order_mul_unitPart hx0]
  rw [map_mul, hu_val, mul_one]

/-- If `Γ` is divisible (`[DivisibleBy Γ ℕ]`), then `(HahnSeries.valuation Γ k).valuationSubring`
has a divisible value group. -/
theorem isDivisibleValueGroup_valuationSubring [DivisibleBy Γ ℕ] :
    (HahnSeries.valuation Γ k).valuationSubring.IsDivisibleValueGroup := fun n hn ↦
  isPDivisibleValueGroup_valuationSubring_of_forall_nsmul Γ k fun g ↦
    ⟨DivisibleBy.div g n, DivisibleBy.div_cancel g hn⟩

/-- **Hahn series fields over perfect residue fields with `p`-divisible value group are tame.** -/
theorem isTame_valuationSubring [PerfectField k]
    (hΓ : ∀ p : ℕ, p.Prime → CharP k p → ∀ g : Γ, ∃ h : Γ, p • h = g) :
    (HahnSeries.valuation Γ k).valuationSubring.IsTame := by
  let e := residueFieldValuationSubringEquiv Γ k
  refine ⟨inferInstance, isDefectless_valuationSubring Γ k,
    PerfectField.of_ringEquiv e.symm, fun p hp hchar ↦ ?_⟩
  have hchark : CharP k p :=
    charP_of_injective_ringHom e.toRingHom.injective p
  exact isPDivisibleValueGroup_valuationSubring_of_forall_nsmul Γ k (hΓ p hp hchark)

end HahnSeriesTame

section Witnesses

/-- Concrete witness: the Hahn series field `ℚ⟦ℚ⟧` has a divisible value group. -/
theorem isDivisibleValueGroup_valuationSubring_rat_rat :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsDivisibleValueGroup := by
  have _ : DivisibleBy ℚ ℕ :=
    ⟨fun q n ↦ q / n, fun q ↦ by simp, fun {n} q hn ↦ by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩
  exact isDivisibleValueGroup_valuationSubring ℚ ℚ

/-- Concrete witness: the Hahn series field `ℚ⟦ℚ⟧` is tame. -/
theorem isTame_valuationSubring_rat_rat :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsTame :=
  isTame_valuationSubring ℚ ℚ fun p hp _ g ↦
    ⟨g / p, by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]⟩

end Witnesses

end HahnSeries
