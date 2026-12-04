module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Composite
public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.Galois.ArtinSchreier
import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Kummer and Artin–Schreier Criteria for `p`-Henselian Valuations

This module develops Galois transitivity of valuation extensions, Kummer and Artin–Schreier
characterizations of `p`-Henselian valuation subrings, mixed-characteristic Kummer lifting,
cyclotomic eigenspace projection, finitary valuation approximation, and coarsening and forward
composition stability for `p`-Henselianity, under standard Lean axioms.

## Main declarations

- **Galois transitivity and Kummer/Artin–Schreier structure (`ValuationSubring`)**:
  `exists_comap_algEquiv_eq_of_isGalois`, `isGalois_adjoinRoot_X_pow_sub_C`,
  `exists_artinSchreier_of_prime_galois`, `residue_primitiveRoot_ne_one`,
  `exists_mixedChar_kummer_poly`, `exists_cyclotomic_character`, `eigenspaceProjector_spec`.
- **Kummer and Artin–Schreier criteria for `p`-Henselianity (`ValuationSubring`)**:
  `isPHenselian_of_one_add_maximalIdeal_subset_pow`,
  `one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow_of_unique`,
  `one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow`,
  `one_add_maximalIdeal_subset_pow_of_isPHenselian`,
  `isPHenselian_iff_one_add_maximalIdeal_subset_pow`,
  `maximalIdeal_subset_artinSchreier_of_isPHenselian`,
  `isPHenselian_of_maximalIdeal_subset_artinSchreier`,
  `isPHenselian_iff_maximalIdeal_subset_artinSchreier`.
- **Coarsening and forward composition (`ValuationSubring`)**:
  `isPHenselian_of_le_of_isPHenselian`, `residueAutHomOfInv`,
  `isGalois_residueField_of_residueAutHomOfInv_ne_one`,
  `isPHenselian_comapResidue_of_isPHenselian`.
-/

public section

universe u

open Polynomial IsLocalRing WithZero
open scoped IntermediateField

open ValuationSubring

namespace PaperLib.ValuationSubring

section KummerPHenselian

/-- If `y ^ p ∈ A` for `p ≠ 0`, then `y ∈ A`. -/
theorem mem_of_pow_mem_valuationSubring {K : Type u} [Field K] {A : ValuationSubring K}
    {p : ℕ} (hp : p ≠ 0) {y : K} (h : y ^ p ∈ A) : y ∈ A := by
  rw [← A.valuation_le_one_iff]; by_contra hgt; push Not at hgt
  exact not_lt_of_ge ((A.valuation_le_one_iff _).mpr h)
    (by rw [map_pow]; exact one_lt_pow₀ hgt hp)

/-- Any root of a monic polynomial over a valuation subring `A ⊆ K` lies in `A`. -/
theorem mem_of_monic_eval_eq_zero {K : Type u} [Field K] {A : ValuationSubring K}
    {f : A[X]} (hf : f.Monic) {r : K} (hr : (f.map A.subtype).eval r = 0) : r ∈ A := by
  rw [← A.valuation_le_one_iff]; by_contra hgt; push Not at hgt
  have hdeg : (f.map A.subtype).natDegree = f.natDegree := hf.natDegree_map _
  have hpos : 0 < f.natDegree := by
    by_contra h0; push Not at h0
    have h0' : f.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    have hf1 : f = 1 := by
      have hlc : f.coeff 0 = 1 := by rw [← h0', ← leadingCoeff, hf.leadingCoeff]
      rw [eq_C_of_natDegree_eq_zero h0', hlc, map_one]
    rw [hf1, Polynomial.map_one, eval_one] at hr; exact one_ne_zero hr
  have hsum : r ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree, (f.coeff i : K) * r ^ i := by
    rw [Polynomial.eval_eq_sum_range' (by rw [hdeg]; exact Nat.lt_succ_self _),
      Finset.sum_range_succ, ← hdeg, (hf.map A.subtype).coeff_natDegree, one_mul, hdeg] at hr
    simp only [Polynomial.coeff_map, ValuationSubring.coe_subtype] at hr
    exact eq_neg_of_add_eq_zero_right hr
  have hlt : A.valuation (∑ i ∈ Finset.range f.natDegree, (f.coeff i : K) * r ^ i) <
      A.valuation (r ^ f.natDegree) := by
    refine (A.valuation.map_sum_le (g :=
      A.valuation r ^ (f.natDegree - 1)) fun i hi ↦ ?_).trans_lt ?_
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le ((A.valuation_le_one_iff _).mpr (f.coeff i).2)).trans
        (pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.mp hi; omega))
    · rw [map_pow, ← Nat.sub_add_cancel hpos, pow_succ]
      exact (lt_mul_iff_one_lt_right (pow_pos (zero_lt_one.trans hgt) _)).mpr hgt
  exact hlt.ne (by rw [hsum, Valuation.map_neg])

/-- Two monic polynomials over a field with equal degree where one divides the other are equal. -/
theorem monic_eq_of_dvd_of_natDegree_eq {F : Type*} [Field F] {P Q : F[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q) (hdeg : P.natDegree = Q.natDegree) :
    Q = P := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h0 ↦ hQ.ne_zero (by simp [hq, h0])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq; rw [natDegree_mul hP.ne_zero hq0, hdeg] at this; omega
  have hq1 : q = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hQ.leadingCoeff, leadingCoeff_mul, hP.leadingCoeff, one_mul, leadingCoeff, hqdeg] at hlc
    rw [eq_C_of_natDegree_eq_zero hqdeg, ← hlc, map_one]
  rw [hq, hq1, mul_one]

private theorem adjoinRoot_map_subtype_injective {K : Type u} [Field K]
    {A : ValuationSubring K} {f : A[X]} (hf_mon : f.Monic) {fK : K[X]}
    (hfK : f.map A.subtype = fK) :
    Function.Injective (AdjoinRoot.map A.subtype f fK (hfK ▸ dvd_rfl)) := by
  intro x y hxy
  obtain ⟨p, hp_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq hf_mon x
  obtain ⟨q, hq_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq hf_mon y
  rw [AdjoinRoot.map_mk, AdjoinRoot.map_mk] at hxy
  have hpK : (p.map A.subtype).degree < fK.degree :=
    degree_map_le.trans_lt (by rw [← hfK, hf_mon.degree_map A.subtype]; exact hp_deg)
  have hqK : (q.map A.subtype).degree < fK.degree :=
    degree_map_le.trans_lt (by rw [← hfK, hf_mon.degree_map A.subtype]; exact hq_deg)
  have hpqK : p.map A.subtype = q.map A.subtype :=
    (AdjoinRoot.mk_eq_mk_iff_of_degree_lt (hfK ▸ hf_mon.map A.subtype) hpK hqK).mp hxy
  exact congrArg (AdjoinRoot.mk f) (Polynomial.map_injective A.subtype A.subtype_injective hpqK)

/-- If `p` is prime, `(p : ResidueField A) ≠ 0`, and `ζ ∈ A` is a primitive `p`-th root of unity
in `K`, then the residue of `ζ` modulo `𝔪_A` is not `1`. -/
theorem residue_primitiveRoot_ne_one {K : Type u} [Field K] {A : ValuationSubring K}
    {p : ℕ} (hp : p.Prime) (hchar : (p : ResidueField A) ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hζA : ζ ∈ A) :
    residue A ⟨ζ, hζA⟩ ≠ 1 := by
  intro hres1
  have hsum0 : ∑ i ∈ Finset.range p, ζ ^ i = 0 :=
    (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hζ.pow_eq_one, sub_self])).resolve_left
      (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
  have hsumA : ∑ i ∈ Finset.range p, (⟨ζ, hζA⟩ : A) ^ i = 0 := by
    apply Subtype.ext; push_cast; exact hsum0
  have hres := congrArg (residue A) hsumA
  rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, hres1, one_pow],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hres
  exact hchar hres

private theorem two_extensions_contradiction_of_monic_two_roots {K L : Type u} [Field K] [Field L]
    [Algebra K L] {A : ValuationSubring K}
    (huniq : ∀ B₁ B₂ : ValuationSubring L,
      B₁.comap (algebraMap K L) = A → B₂.comap (algebraMap K L) = A → B₁ = B₂)
    {f : A[X]} (hf_mon : f.Monic) {fK : K[X]} (hfK : f.map A.subtype = fK)
    (eL : AdjoinRoot fK ≃+* L) (heL : ∀ k : K, eL (AdjoinRoot.of fK k) = algebraMap K L k)
    {r₁ r₂ : ResidueField A} (hr₁ : (f.map (residue A)).IsRoot r₁)
    (hr₂ : (f.map (residue A)).IsRoot r₂) (hr_ne : r₁ ≠ r₂) : False := by
  classical
  have _ : Module.Finite A (AdjoinRoot f) := hf_mon.finite_adjoinRoot
  have _ : Algebra.IsIntegral A (AdjoinRoot f) := Algebra.IsIntegral.of_finite A (AdjoinRoot f)
  let φ : AdjoinRoot f →+* L :=
    eL.toRingHom.comp (AdjoinRoot.map A.subtype f fK (hfK ▸ dvd_rfl))
  have hker_le : ∀ Q : Ideal (AdjoinRoot f), RingHom.ker φ ≤ Q := fun Q x hx ↦
    (eL.injective.comp (adjoinRoot_map_subtype_injective hf_mon hfK))
      (hx.trans φ.map_zero.symm) ▸ Q.zero_mem
  let mkψ : ∀ r : ResidueField A, (f.map (residue A)).IsRoot r →
      AdjoinRoot f →+* ResidueField A := fun r hr ↦
    AdjoinRoot.lift (residue A) r (by rwa [← Polynomial.eval_map])
  have hψ_surj : ∀ r (hr : (f.map (residue A)).IsRoot r), Function.Surjective (mkψ r hr) :=
    fun r hr s ↦ by obtain ⟨a, rfl⟩ :=
      residue_surjective s; exact ⟨AdjoinRoot.of f a, AdjoinRoot.lift_of _⟩
  have hex_B : ∀ mI : Ideal (AdjoinRoot f), mI.IsMaximal →
      ∃ B : ValuationSubring L, B.comap (algebraMap K L) = A ∧
        (∀ x ∈ mI, φ x ∈ B.nonunits) := fun mI hmI ↦ by
    obtain ⟨B, hB_mem, hB_non⟩ :=
      φ.exists_valuationSubring_mem_and_image_subset_nonunits hmI.ne_top (hker_le mI)
    have hBA : B.comap (algebraMap K L) = A :=
      comap_eq_of_map_maximalIdeal_le (algebraMap A (AdjoinRoot f)) φ
        (Ideal.map_le_iff_le_comap.mpr (Ideal.comap_eq_maximalIdeal_of_isIntegral mI).ge)
        hB_mem hB_non (algebraMap K L) fun v ↦ by
          change algebraMap K L (v : K) =
            eL (AdjoinRoot.map A.subtype f fK (hfK ▸ dvd_rfl) (AdjoinRoot.of f v))
          rw [AdjoinRoot.map_of, heL]; rfl
    exact ⟨B, hBA, hB_non⟩
  obtain ⟨B₁, hB₁A, hB₁m⟩ :=
    hex_B _ (RingHom.ker_isMaximal_of_surjective _ (hψ_surj r₁ hr₁))
  obtain ⟨B₂, hB₂A, hB₂m⟩ :=
    hex_B _ (RingHom.ker_isMaximal_of_surjective _ (hψ_surj r₂ hr₂))
  have hB_eq : B₁ = B₂ := huniq B₁ B₂ hB₁A hB₂A
  subst hB_eq
  obtain ⟨a₁, ha₁⟩ := residue_surjective r₁
  obtain ⟨a₂, ha₂⟩ := residue_surjective r₂
  have hx₁ : AdjoinRoot.root f - AdjoinRoot.of f a₁ ∈ RingHom.ker (mkψ r₁ hr₁) := by
    rw [RingHom.mem_ker, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of, ha₁, sub_self]
  have hx₂ : AdjoinRoot.root f - AdjoinRoot.of f a₂ ∈ RingHom.ker (mkψ r₂ hr₂) := by
    rw [RingHom.mem_ker, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of, ha₂, sub_self]
  have hdiff : φ (AdjoinRoot.of f (a₂ - a₁)) ∈ B₁.nonunits := by
    have heq : AdjoinRoot.of f (a₂ - a₁) =
        (AdjoinRoot.root f - AdjoinRoot.of f a₁) - (AdjoinRoot.root f - AdjoinRoot.of f a₂) := by
      rw [map_sub]; ring
    rw [heq, map_sub]; exact B₁.nonunits.sub_mem (hB₁m _ hx₁) (hB₂m _ hx₂)
  have hφ_diff : φ (AdjoinRoot.of f (a₂ - a₁)) = algebraMap K L ((a₂ - a₁ : A) : K) := by
    change eL (AdjoinRoot.map A.subtype f fK (hfK ▸ dvd_rfl) (AdjoinRoot.of f (a₂ - a₁))) = _
    rw [AdjoinRoot.map_of, heL]; rfl
  rw [hφ_diff, ← mem_nonunits_comap, hB₁A] at hdiff
  have hres := (residue_eq_zero_iff _).mpr (coe_mem_nonunits_iff.mp hdiff)
  rw [map_sub, ha₁, ha₂, sub_eq_zero] at hres; exact hr_ne hres.symm

private theorem valuation_comap_le_one_iff {L : Type u} [Field L] (B : ValuationSubring L)
    (e : L ≃+* L) (x : L) :
    (B.comap e.toRingHom).valuation x ≤ 1 ↔ B.valuation (e x) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, mem_comap]; rfl

/-- Valuation pullback strict inequality under a field automorphism. -/
theorem valuation_comap_lt_one_iff {L : Type u} [Field L] (B : ValuationSubring L)
    (e : L ≃+* L) (x : L) :
    (B.comap e.toRingHom).valuation x < 1 ↔ B.valuation (e x) < 1 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, map_zero]; exact iff_of_true zero_lt_one zero_lt_one
  have h1 : 0 < (B.comap e.toRingHom).valuation x :=
    zero_lt_iff.mpr ((B.comap e.toRingHom).valuation.ne_zero_iff.mpr hx)
  have h2 : 0 < B.valuation (e x) :=
    zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (by simpa using hx))
  rw [← one_lt_inv₀ h1, ← map_inv₀, ← not_le, valuation_comap_le_one_iff, map_inv₀, map_inv₀,
    not_le, one_lt_inv₀ h2]

private theorem valuation_comap_eq_one_iff {L : Type u} [Field L] (B : ValuationSubring L)
    (e : L ≃+* L) (x : L) :
    (B.comap e.toRingHom).valuation x = 1 ↔ B.valuation (e x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt (a := (B.comap e.toRingHom).valuation x),
    ← not_lt (a := B.valuation (e x)), valuation_comap_le_one_iff, valuation_comap_lt_one_iff]

/-- A finite sum of elements of valuation `< 1` has valuation `< 1`. -/
theorem valuation_sum_lt_one {L : Type u} [Field L] (B : ValuationSubring L)
    {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, B.valuation (f i) < 1) :
    B.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (B.valuation.map_add _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem valuation_prod_lt_one {L : Type u} [Field L] (B : ValuationSubring L)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → L)
    (hf : ∀ i ∈ s, B.valuation (f i) < 1) :
    B.valuation (∏ i ∈ s, f i) < 1 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, map_mul]
    exact (mul_le_of_le_one_right zero_le
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)).le).trans_lt
      (hf a (Finset.mem_cons_self a s))

/-- **Galois transitivity of valuation extensions.** Any two valuation subrings `B₁, B₂` of a finite
Galois extension `L / K` contracting to the same valuation subring `A` of `K` are conjugate under
`Gal(L / K)`. -/
theorem exists_comap_algEquiv_eq_of_isGalois {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} {B₁ B₂ : ValuationSubring L}
    (h₁ : B₁.comap (algebraMap K L) = A) (h₂ : B₂.comap (algebraMap K L) = A) :
    ∃ σ : L ≃ₐ[K] L, B₁.comap σ.toRingHom = B₂ := by
  classical
  by_contra hno; push Not at hno
  let O₁ : Finset (ValuationSubring L) :=
    Finset.univ.image (fun σ : L ≃ₐ[K] L ↦ B₁.comap σ.toRingHom)
  let O₂ : Finset (ValuationSubring L) :=
    Finset.univ.image (fun σ : L ≃ₐ[K] L ↦ B₂.comap σ.toRingHom)
  have hdisj : Disjoint O₁ O₂ := Finset.disjoint_left.mpr fun W hW₁ hW₂ ↦ by
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hW₁
    obtain ⟨σ₂, _, hW⟩ := Finset.mem_image.mp hW₂
    refine hno (σ₂.symm.trans σ₁) (by
      ext x; have hx := SetLike.ext_iff.mp hW (σ₂.symm x)
      change σ₁ (σ₂.symm x) ∈ B₁ ↔ x ∈ B₂
      change σ₂ (σ₂.symm x) ∈ B₂ ↔ σ₁ (σ₂.symm x) ∈ B₁ at hx; simpa using hx.symm)
  let S : Finset (ValuationSubring L) := O₁ ∪ O₂
  have hS : ∀ W ∈ S, W.comap (algebraMap K L) = A := fun W hW ↦ by
    rcases Finset.mem_union.mp hW with hW₁ | hW₂
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hW₁
      ext k; rw [mem_comap, mem_comap, ← h₁, mem_comap]
      change σ (algebraMap K L k) ∈ B₁ ↔ _; rw [σ.commutes]
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hW₂
      ext k; rw [mem_comap, mem_comap, ← h₂, mem_comap]
      change σ (algebraMap K L k) ∈ B₂ ↔ _; rw [σ.commutes]
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  let x : L := ∑ W ∈ O₁, e W
  have hval_O₁ : ∀ W ∈ O₁, W.valuation x = 1 := fun W hW ↦ by
    have hsum_lt : W.valuation (∑ V ∈ O₁.erase W, e V) < 1 :=
      valuation_sum_lt_one W (O₁.erase W) e fun V hV ↦
        (he V (Finset.mem_union_left O₂ (Finset.mem_of_mem_erase hV))).2 W
          (Finset.mem_union_left O₂ hW) (Finset.ne_of_mem_erase hV).symm
    have hW1 : W.valuation (e W) = 1 := (he W (Finset.mem_union_left O₂ hW)).1
    rw [show x = e W + ∑ V ∈ O₁.erase W, e V from (Finset.add_sum_erase O₁ e hW).symm,
      W.valuation.map_add_eq_of_lt_left (hW1.symm ▸ hsum_lt), hW1]
  have hval_O₂ : ∀ W ∈ O₂, W.valuation x < 1 := fun W hW ↦
    valuation_sum_lt_one W O₁ e fun V hV ↦
      (he V (Finset.mem_union_left O₂ hV)).2 W (Finset.mem_union_right O₁ hW)
        fun h ↦ Finset.disjoint_left.mp hdisj hV (h ▸ hW)
  have hnorm_B₁ : B₁.valuation (algebraMap K L (Algebra.norm K x)) = 1 := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    exact Finset.prod_eq_one fun σ _ ↦ (valuation_comap_eq_one_iff B₁ σ.toRingEquiv x).mp
      (hval_O₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
  have hnorm_B₂ : B₂.valuation (algebraMap K L (Algebra.norm K x)) < 1 := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact valuation_prod_lt_one B₂ Finset.univ ⟨1, Finset.mem_univ _⟩ (fun σ : L ≃ₐ[K] L ↦ σ x)
      fun σ _ ↦ (valuation_comap_lt_one_iff B₂ σ.toRingEquiv x).mp
        (hval_O₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
  have hA1 : A.valuation (Algebra.norm K x) = 1 := by
    have _ : A.valuation.HasExtension B₁.valuation := hasExtension_of_comap_eq h₁
    exact (ValueGroup.map_strictMono A B₁).injective
      (by rw [ValueGroup.map_valuation, map_one, hnorm_B₁])
  have hA_lt : A.valuation (Algebra.norm K x) < 1 := by
    have _ : A.valuation.HasExtension B₂.valuation := hasExtension_of_comap_eq h₂
    exact (ValueGroup.map_strictMono A B₂).lt_iff_lt.mp
      (by rw [ValueGroup.map_valuation, map_one]; exact hnorm_B₂)
  exact lt_irrefl 1 (hA1 ▸ hA_lt)

private def finSuccEquiv {p : ℕ} (hp : p.Prime) : Fin p ≃ Fin p where
  toFun i := ⟨((i : ℕ) + 1) % p, Nat.mod_lt _ hp.pos⟩
  invFun i := ⟨((i : ℕ) + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
  left_inv i := Fin.ext (by
    have hi := i.isLt; have hp1 := hp.one_lt; dsimp only; rw [Nat.mod_add_mod]
    have h : (i : ℕ) + 1 + (p - 1) = (i : ℕ) + p := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  right_inv i := Fin.ext (by
    have hi := i.isLt; have hp1 := hp.one_lt; dsimp only; rw [Nat.mod_add_mod]
    have h : (i : ℕ) + (p - 1) + 1 = (i : ℕ) + p := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi])

/-- Every non-identity automorphism `τ` of a prime-degree Galois extension `L / K` has order `p`
and its powers `τ ^ i` (`i : Fin p`) biject onto `Gal(L / K)`. -/
theorem orderOf_and_bijective_pow_of_prime_galois {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K L = p) {τ : L ≃ₐ[K] L} (hτ : τ ≠ 1) :
    orderOf τ = p ∧ Function.Bijective (fun i : Fin p ↦ τ ^ (i : ℕ)) := by
  have hcard : Nat.card (L ≃ₐ[K] L) = p := (IsGalois.card_aut_eq_finrank K L).trans hdim
  have hord : orderOf τ = p :=
    (hp.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard τ)).resolve_left
      fun h1 ↦ hτ (orderOf_eq_one_iff.mp h1)
  have hgen : Subgroup.zpowers τ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers τ).trans (hord.trans hcard.symm))
  refine ⟨hord, fun i j hij ↦ ?_, fun σ ↦ ?_⟩
  · change τ ^ (i : ℕ) = τ ^ (j : ℕ) at hij
    by_contra hne; wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hne)))
    have hpow1 : τ ^ ((j : ℕ) - (i : ℕ)) = 1 :=
      mul_right_cancel (by rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hij])
    have hdvd : p ∣ (j : ℕ) - (i : ℕ) := by
      have h := orderOf_dvd_of_pow_eq_one hpow1; rwa [hord] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (by omega) hdvd
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top σ)
    have h0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (by exact_mod_cast hp.ne_zero)
    have hlt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hp.pos)
    refine ⟨⟨(n % (p : ℤ)).toNat, by omega⟩, ?_⟩
    dsimp only; rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← hord, zpow_mod_orderOf]

private theorem exists_trace_one_approx_of_prime_galois {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K L = p) {A : ValuationSubring K} {B₁ B₂ : ValuationSubring L}
    (h₁ : B₁.comap (algebraMap K L) = A) (h₂ : B₂.comap (algebraMap K L) = A) (hne : B₁ ≠ B₂) :
    ∃ (τ : L ≃ₐ[K] L) (w : L),
      orderOf τ = p ∧
      (∀ σ : L ≃ₐ[K] L, ∃ i : Fin p, τ ^ (i : ℕ) = σ) ∧
      (∑ i : Fin p, (τ ^ (i : ℕ)) w = 1) ∧
      B₁.valuation (w - 1) < 1 ∧
      ∀ i : Fin p, (i : ℕ) ≠ 0 → B₁.valuation ((τ ^ (i : ℕ)) w) < 1 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, hτB⟩ := exists_comap_algEquiv_eq_of_isGalois h₁ h₂
  have hτ_ne1 : τ ≠ 1 := fun h1 ↦ hne (by rw [← hτB, h1]; ext x; rfl)
  obtain ⟨hord, hbij⟩ := orderOf_and_bijective_pow_of_prime_galois hp hdim hτ_ne1
  have hinj : Function.Injective (fun i : Fin p ↦ B₁.comap (τ ^ (i : ℕ)).toRingHom) := by
    intro i j hij; by_contra hne_ij
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this hij.symm (Ne.symm hne_ij)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hne_ij)))
    set d : ℕ := (j : ℕ) - (i : ℕ)
    have hfix_d : B₁.comap (τ ^ d).toRingHom = B₁ := by
      ext x; have hx := SetLike.ext_iff.mp hij ((τ ^ (i : ℕ)).symm x)
      have h1 : (τ ^ (i : ℕ)) ((τ ^ (i : ℕ)).symm x) = x := (τ ^ (i : ℕ)).apply_symm_apply x
      have h2 : (τ ^ (j : ℕ)) ((τ ^ (i : ℕ)).symm x) = (τ ^ d) x := by
        rw [show τ ^ (j : ℕ) =
          τ ^ d * τ ^ (i : ℕ) by rw [← Nat.add_sub_of_le hlt.le, add_comm, pow_add],
          AlgEquiv.mul_apply, h1]
      change (τ ^ d) x ∈ B₁ ↔ x ∈ B₁
      change (τ ^ (i : ℕ)) ((τ ^ (i : ℕ)).symm x) ∈ B₁ ↔
        (τ ^ (j : ℕ)) ((τ ^ (i : ℕ)).symm x) ∈ B₁ at hx
      rw [h1, h2] at hx; exact hx.symm
    have hd_ne : (d : ZMod p) ≠ 0 := fun h0 ↦
      Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (by omega)
        ((ZMod.natCast_eq_zero_iff d p).mp h0)
    let k : ℕ := ((d : ZMod p)⁻¹).val
    have hdk : (d * k) % p = 1 % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
      simp [k, Nat.cast_mul, mul_inv_cancel₀ hd_ne])
    have hτ_pow : (τ ^ d) ^ k = τ := by
      rw [← pow_mul, ← pow_mod_orderOf, hord, hdk, Nat.mod_eq_of_lt hp.one_lt, pow_one]
    have hfix_pow : ∀ m : ℕ, B₁.comap ((τ ^ d) ^ m).toRingHom = B₁ := fun m ↦ by
      induction m with
      | zero => ext x; rfl
      | succ m ih =>
        ext x; rw [pow_succ', mem_comap]
        exact (SetLike.ext_iff.mp hfix_d (((τ ^ d) ^ m) x)).trans (SetLike.ext_iff.mp ih x)
    exact hne ((hτ_pow ▸ hfix_pow k).symm.trans hτB)
  let S : Finset (ValuationSubring L) :=
    Finset.univ.image (fun i : Fin p ↦ B₁.comap (τ ^ (i : ℕ)).toRingHom)
  have hS : ∀ W ∈ S, W.comap (algebraMap K L) = A := fun W hW ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
    ext k; rw [mem_comap, mem_comap, ← h₁, mem_comap]
    change (τ ^ (i : ℕ)) (algebraMap K L k) ∈ B₁ ↔ _; rw [(τ ^ (i : ℕ)).commutes]
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  have hB₁S : B₁ ∈ S := Finset.mem_image.mpr ⟨⟨0, hp.pos⟩, Finset.mem_univ _, by ext x; simp⟩
  let y : L := e B₁
  have hy1 : B₁.valuation y = 1 := (he B₁ hB₁S).1
  have hy_lt : ∀ i : Fin p, (i : ℕ) ≠ 0 → B₁.valuation ((τ ^ (i : ℕ)) y) < 1 := fun i hi ↦ by
    have hneW : B₁.comap (τ ^ (i : ℕ)).toRingHom ≠ B₁ := fun heq ↦ by
      have h0 : (⟨0, hp.pos⟩ : Fin p) = i := hinj (by
        dsimp only; rw [pow_zero]
        exact (by ext x; rfl : B₁.comap (1 : L ≃ₐ[K] L).toRingHom = B₁).trans heq.symm)
      exact hi (congrArg Fin.val h0).symm
    exact (valuation_comap_lt_one_iff B₁ (τ ^ (i : ℕ)).toRingEquiv y).mp
      ((he B₁ hB₁S).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hneW)
  let s : L := ∑ i : Fin p, (τ ^ (i : ℕ)) y
  have hs_trace : s = algebraMap K L (Algebra.trace K L y) := by
    rw [trace_eq_sum_automorphisms]
    exact Fintype.sum_bijective (fun i : Fin p ↦ τ ^ (i : ℕ)) hbij
      (fun i : Fin p ↦ (τ ^ (i : ℕ)) y) (fun σ : L ≃ₐ[K] L ↦ σ y) fun _ ↦ rfl
  have hs_sub_y : B₁.valuation (s - y) < 1 := by
    have hsplit : s = y + ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp.pos⟩,
        (τ ^ (i : ℕ)) y := by
      simpa only [s, pow_zero, AlgEquiv.one_apply] using
        (Finset.add_sum_erase (Finset.univ : Finset (Fin p))
          (fun i : Fin p ↦ (τ ^ (i : ℕ)) y) (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p))).symm
    rw [hsplit, add_sub_cancel_left]
    exact valuation_sum_lt_one B₁ _ _ fun i hi ↦
      hy_lt i fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
  have hs_val : B₁.valuation s = 1 := by
    rw [show s = y + (s - y) by ring, B₁.valuation.map_add_eq_of_lt_left (hy1.symm ▸ hs_sub_y), hy1]
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_val
  let w : L := y * s⁻¹
  have hτs : ∀ i : Fin p, (τ ^ (i : ℕ)) s = s := fun i ↦ by rw [hs_trace, (τ ^ (i : ℕ)).commutes]
  refine ⟨τ, w, hord, hbij.2, ?_, ?_, ?_⟩
  · simp_rw [w, map_mul, map_inv₀, hτs, ← Finset.sum_mul]; exact mul_inv_cancel₀ hs_ne
  · have hrew : w - 1 = -(s - y) * s⁻¹ := by dsimp [w]; field_simp [hs_ne]; ring
    rw [hrew, map_mul, Valuation.map_neg, map_inv₀, hs_val, inv_one, mul_one]; exact hs_sub_y
  · intro i hi
    rw [map_mul, map_inv₀, hτs, map_mul, map_inv₀, hs_val, inv_one, mul_one]; exact hy_lt i hi

/-- **Kummer sufficiency for `p`-Henselianity.** If `K` contains a primitive `p`-th root of unity
for a prime `p` and every element of `1 + 𝔪_A` is a `p`-th power in `A`, then `A` is `p`-Henselian
(valid without any residue-characteristic restriction). -/
theorem isPHenselian_of_one_add_maximalIdeal_subset_pow {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime)
    (hζ : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (hpow : ∀ u : A, u - 1 ∈ maximalIdeal A → ∃ y : A, y ^ p = u) :
    A.IsPHenselian p := by
  classical
  obtain ⟨ζ, hζ⟩ := hζ; have hp0 : p ≠ 0 := hp.ne_zero; have _ : NeZero p := ⟨hp0⟩
  have hζ_val : A.valuation ζ = 1 := by
    have hpow1 : A.valuation ζ ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    rcases lt_trichotomy (A.valuation ζ) 1 with hlt | heq | hgt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      have hlt' : A.valuation ζ ^ (m + 1) < 1 := by
        rw [pow_succ']
        exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hlt.le)).trans_lt hlt
      exact absurd hpow1 hlt'.ne
    · exact heq
    · exact absurd hpow1 (one_lt_pow₀ hgt hp0).ne'
  intro L _ _ _ _ hdim B₁ B₂ h₁ h₂
  by_contra hne
  obtain ⟨τ, w, hord, hsurj, _, hw_sub1, hw_lt⟩ :=
    exists_trace_one_approx_of_prime_galois hp hdim h₁ h₂ hne
  let α : L := ∑ i : Fin p, algebraMap K L (ζ ^ (i : ℕ)) * (τ ^ (i : ℕ)) w
  have hζL_val : ∀ k : ℕ, B₁.valuation (algebraMap K L (ζ ^ k)) = 1 := fun k ↦ by
    have _ : A.valuation.HasExtension B₁.valuation := hasExtension_of_comap_eq h₁
    rw [← ValueGroup.map_valuation A B₁, map_pow, hζ_val, one_pow, map_one]
  have hα_sub_w : B₁.valuation (α - w) < 1 := by
    have hsplit : α = w + ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp.pos⟩,
        algebraMap K L (ζ ^ (i : ℕ)) * (τ ^ (i : ℕ)) w := by
      simpa only [α, pow_zero, map_one, one_mul, AlgEquiv.one_apply] using
        (Finset.add_sum_erase (Finset.univ : Finset (Fin p))
          (fun i : Fin p ↦ algebraMap K L (ζ ^ (i : ℕ)) * (τ ^ (i : ℕ)) w)
          (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p))).symm
    rw [hsplit, add_sub_cancel_left]
    refine valuation_sum_lt_one B₁ _ _ fun i hi ↦ ?_
    rw [map_mul, hζL_val, one_mul]; exact hw_lt i fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
  have hα_sub1 : B₁.valuation (α - 1) < 1 := by
    rw [show α - 1 = (α - w) + (w - 1) by ring]
    exact (B₁.valuation.map_add _ _).trans_lt (max_lt hα_sub_w hw_sub1)
  have hα_val : B₁.valuation α = 1 := by
    rw [show α = 1 + (α - 1) by ring,
      B₁.valuation.map_add_eq_of_lt_left (by simpa using hα_sub1), map_one]
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_val
  have hτα : τ α = algebraMap K L ζ⁻¹ * α := by
    have hmul : algebraMap K L ζ * τ α = α := by
      rw [map_sum, Finset.mul_sum]
      simp_rw [fun i : Fin p ↦ show algebraMap K L ζ * τ (algebraMap K L (ζ ^ (i : ℕ)) *
          (τ ^ (i : ℕ)) w) = algebraMap K L (ζ ^ ((i : ℕ) + 1)) * (τ ^ ((i : ℕ) + 1)) w by
        rw [map_mul, τ.commutes, ← mul_assoc, ← map_mul, ← pow_succ' ζ (i : ℕ),
          pow_succ' τ (i : ℕ), AlgEquiv.mul_apply]]
      refine Fintype.sum_equiv (finSuccEquiv hp) _ _ fun i ↦ congrArg₂ (· * ·)
        (congrArg (algebraMap K L) (by
          conv_lhs => rw [← Nat.div_add_mod ((i : ℕ) + 1) p, pow_add, pow_mul, hζ.pow_eq_one,
            one_pow, one_mul]
          rfl)) (by rw [← pow_mod_orderOf, hord]; rfl)
    calc τ α = algebraMap K L ζ⁻¹ * (algebraMap K L ζ * τ α) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hζ.ne_zero hp0), map_one, one_mul]
      _ = algebraMap K L ζ⁻¹ * α := by rw [hmul]
  have hαp_fix : ∀ σ : L ≃ₐ[K] L, σ (α ^ p) = α ^ p := fun σ ↦ by
    obtain ⟨i, rfl⟩ := hsurj σ
    have hstep : ∀ n : ℕ, (τ ^ n) (α ^ p) = α ^ p := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hτα, mul_pow, ← map_pow, inv_pow,
          hζ.pow_eq_one, inv_one, map_one, one_mul]
    exact hstep i
  have hαp_mem : α ^ p ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    fun ⟨σ, _⟩ ↦ hαp_fix σ
  rw [IsGalois.fixedField_top] at hαp_mem
  obtain ⟨uK, huK⟩ := IntermediateField.mem_bot.mp hαp_mem
  have hαp_sub1 : B₁.valuation (α ^ p - 1) < 1 := by
    rw [show α ^ p - 1 = (α - 1) * ∑ i ∈ Finset.range p, α ^ i by rw [mul_comm, geom_sum_mul],
      map_mul]
    have hsum_le : B₁.valuation (∑ i ∈ Finset.range p, α ^ i) ≤ 1 :=
      (B₁.valuation_le_one_iff _).mpr (B₁.toSubring.sum_mem fun i _ ↦
        B₁.toSubring.pow_mem ((B₁.valuation_le_one_iff _).mp hα_val.le) i)
    exact (mul_le_of_le_one_right zero_le hsum_le).trans_lt hα_sub1
  have huA : uK ∈ A := by
    rw [← h₁, mem_comap, huK, ← B₁.valuation_le_one_iff, map_pow, hα_val, one_pow]
  have hu_max : (⟨uK, huA⟩ - 1 : A) ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff]
    have _ : A.valuation.HasExtension B₁.valuation := hasExtension_of_comap_eq h₁
    refine (ValueGroup.map_strictMono A B₁).lt_iff_lt.mp ?_
    rw [ValueGroup.map_valuation, map_one]; change B₁.valuation (algebraMap K L (uK - 1)) < 1
    rw [map_sub, map_one, huK]; exact hαp_sub1
  obtain ⟨c, hc⟩ := hpow ⟨uK, huA⟩ hu_max
  have hcK : (c : K) ^ p = uK := congrArg Subtype.val hc
  have hc_ne : (c : K) ≠ 0 := fun h0 ↦
    pow_ne_zero p hα_ne (by rw [← huK, ← hcK, h0, zero_pow hp0, map_zero])
  have hratio : (α * (algebraMap K L (c : K))⁻¹) ^ p = 1 := by
    rw [mul_pow, inv_pow, ← map_pow, hcK, huK, mul_inv_cancel₀ (pow_ne_zero p hα_ne)]
  obtain ⟨k, _, hk⟩ :=
    (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hratio
  have hα_in_K : α = algebraMap K L (ζ ^ k * (c : K)) := by
    rw [map_mul, map_pow, hk]; have hcL : algebraMap K L (c : K) ≠ 0 := by simpa using hc_ne
    field_simp [hcL]
  have hfix : τ α = α := by rw [hα_in_K, τ.commutes]
  rw [hτα] at hfix
  exact hζ.ne_one hp.one_lt (inv_eq_one.mp ((algebraMap K L).injective
    ((mul_right_cancel₀ hα_ne (hfix.trans (one_mul α).symm)).trans (map_one _).symm)))

/-- If `x ^ p - x ∈ A` for a prime `p`, then `x ∈ A`. -/
theorem mem_of_artinSchreier_mem {K : Type u} [Field K] {A : ValuationSubring K} {p : ℕ}
    (hp : p.Prime) {x : K} (h : x ^ p - x ∈ A) : x ∈ A := by
  rw [← A.valuation_le_one_iff]; by_contra hgt; push Not at hgt
  have hpow_gt : A.valuation x < A.valuation (x ^ p) := by
    rw [map_pow]; obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    rw [hk, pow_succ']
    exact (lt_mul_iff_one_lt_right (zero_lt_one.trans hgt)).mpr
      (one_lt_pow₀ hgt (Nat.succ_ne_zero k))
  have hm_le : A.valuation (x ^ p - x) ≤ 1 := (A.valuation_le_one_iff _).mpr h
  rw [A.valuation.map_sub_eq_of_lt_left hpow_gt, map_pow] at hm_le
  exact not_lt_of_ge hm_le (one_lt_pow₀ hgt hp.ne_zero)

/-- **Artin–Schreier necessity for `p`-Henselianity in characteristic `p`.** If `CharP K p` for a
prime `p` and `A : ValuationSubring K` is `p`-Henselian, then every element of `𝔪_A` lies in the
Artin–Schreier image `{x ^ p - x | x ∈ A}`. -/
theorem maximalIdeal_subset_artinSchreier_of_isPHenselian {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) [CharP K p] (hA : A.IsPHenselian p)
    {m : A} (hm : m ∈ maximalIdeal A) :
    ∃ x : A, x ^ p - x = m := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  suffices hK : ∃ x : K, x ^ p - x = (m : K) by
    obtain ⟨x, hx⟩ := hK
    exact ⟨⟨x, mem_of_artinSchreier_mem hp (hx.symm ▸ m.2)⟩, Subtype.ext (by simpa using hx)⟩
  by_contra hno; push Not at hno
  set fK : K[X] := Polynomial.artinSchreier p (m : K)
  have _ : Fact (Irreducible fK) := ⟨(Polynomial.irreducible_artinSchreier_iff p (m : K)).mpr hno⟩
  let L : Type u := AdjoinRoot fK
  have _ : FiniteDimensional K L :=
    AdjoinRoot.finiteDimensional_artinSchreier_of_one_lt hp.one_lt _
  have _ : IsGalois K L := AdjoinRoot.isGalois_artinSchreier (p := p) (a := (m : K))
  set f : A[X] := X ^ p - X - C m
  have hf_mon : f.Monic := by
    have hdeg1 : (X + C m : A[X]).degree < (X ^ p : A[X]).degree := by
      rw [degree_X_pow]
      exact (degree_add_le _ _).trans_lt (max_lt
        (degree_X_le.trans_lt (WithBot.coe_lt_coe.mpr hp.one_lt))
        (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hp.pos)))
    rw [show f = X ^ p - (X + C m) by dsimp [f]; ring]; exact (monic_X_pow p).sub_of_left hdeg1
  have hm_res : residue A m = 0 := (residue_eq_zero_iff m).mpr hm
  exact two_extensions_contradiction_of_monic_two_roots
    (hA L (AdjoinRoot.finrank_artinSchreier p (m : K))) hf_mon
    (by simp [f, fK, Polynomial.artinSchreier_def]) (RingEquiv.refl L) (fun _ ↦ rfl)
    (r₁ := 0) (r₂ := 1)
    (by simp [f, IsRoot, Polynomial.map_sub, Polynomial.map_pow, hm_res, zero_pow hp.ne_zero])
    (by simp [f, IsRoot, Polynomial.map_sub, Polynomial.map_pow, hm_res]) zero_ne_one

private theorem artinSchreier_of_trace_one {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime) [CharP K p]
    {τ : L ≃ₐ[K] L} (hord : orderOf τ = p)
    (hsurj : ∀ σ : L ≃ₐ[K] L, ∃ i : Fin p, τ ^ (i : ℕ) = σ)
    {w : L} (hw_sum : ∑ i : Fin p, (τ ^ (i : ℕ)) w = 1) :
    let θ : L := -∑ i : Fin p, ((i : ℕ) : L) * (τ ^ (i : ℕ)) w
    τ θ = θ + 1 ∧ ∃ a : K, θ ^ p - θ = algebraMap K L a ∧ ∀ x : K, x ^ p - x ≠ a := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  let θ : L := -∑ i : Fin p, ((i : ℕ) : L) * (τ ^ (i : ℕ)) w
  have hτθ : τ θ = θ + 1 := by
    have hsum_eq : τ (∑ i : Fin p, ((i : ℕ) : L) * (τ ^ (i : ℕ)) w) =
        (∑ j : Fin p, ((j : ℕ) : L) * (τ ^ (j : ℕ)) w) - 1 := by
      rw [map_sum]
      simp_rw [fun i : Fin p ↦ show τ (((i : ℕ) : L) * (τ ^ (i : ℕ)) w) =
          (((finSuccEquiv hp i : ℕ) : L) - 1) * (τ ^ (finSuccEquiv hp i : ℕ)) w by
        rw [map_mul, map_natCast]
        have hτmod : τ ((τ ^ (i : ℕ)) w) = (τ ^ (finSuccEquiv hp i : ℕ)) w := by
          rw [show τ ((τ ^ (i : ℕ)) w) = (τ ^ ((i : ℕ) + 1)) w by
            rw [pow_succ', AlgEquiv.mul_apply], ← pow_mod_orderOf, hord]; rfl
        have hcast : ((i : ℕ) : L) = ((finSuccEquiv hp i : ℕ) : L) - 1 := by
          dsimp [finSuccEquiv]
          by_cases hlast : (i : ℕ) + 1 < p
          · rw [Nat.mod_eq_of_lt hlast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          · have heq : (i : ℕ) + 1 = p := by omega
            rw [heq, Nat.mod_self, Nat.cast_zero, zero_sub]
            exact eq_neg_of_add_eq_zero_left (by
              rw [← Nat.cast_one, ← Nat.cast_add, heq, CharP.cast_eq_zero L p])
        rw [hτmod, hcast]]
      rw [Fintype.sum_equiv (finSuccEquiv hp) _
        (fun j : Fin p ↦ (((j : ℕ) : L) - 1) * (τ ^ (j : ℕ)) w) fun _ ↦ rfl]
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hw_sum]
    dsimp only [θ]; rw [map_neg, hsum_eq, neg_sub, sub_eq_add_neg, add_comm]
  have hAS_fix : ∀ σ : L ≃ₐ[K] L, σ (θ ^ p - θ) = θ ^ p - θ := fun σ ↦ by
    obtain ⟨i, rfl⟩ := hsurj σ
    have hstep : ∀ n : ℕ, (τ ^ n) (θ ^ p - θ) = θ ^ p - θ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_sub, map_pow, hτθ, add_pow_char, one_pow]; ring
    exact hstep i
  have hmem : θ ^ p - θ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    fun ⟨σ, _⟩ ↦ hAS_fix σ
  rw [IsGalois.fixedField_top] at hmem
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨hτθ, a, ha.symm, fun x hx ↦ ?_⟩
  have hdiff : (θ - algebraMap K L x) ^ p = θ - algebraMap K L x := by
    rw [sub_pow_char, sub_eq_iff_eq_add]
    have : θ ^ p - θ = (algebraMap K L x) ^ p - algebraMap K L x := by
      rw [← map_pow, ← map_sub, hx, ha]
    linear_combination this
  let ι : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
  let P : L[X] := ∏ i : ZMod p, (X - C (ι i))
  have hP_eq : P = X ^ p - X := (monic_eq_of_dvd_of_natDegree_eq
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
    ((monic_X_pow p).sub_of_left
      (by rw [degree_X_pow, degree_X]; exact WithBot.coe_lt_coe.mpr hp.one_lt))
    (Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hij (ι.injective heq))))
      (fun i _ ↦ by
        rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero,
          ← map_pow, ZMod.pow_card]))
    (by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
        natDegree_sub_eq_left_of_natDegree_lt
          (by rw [natDegree_X_pow, natDegree_X]; exact hp.one_lt), natDegree_X_pow]
      simp [ZMod.card])).symm
  have hroot : P.IsRoot (θ - algebraMap K L x) := by
    rw [hP_eq, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]; exact hdiff
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, _, hi⟩ := hroot; simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  have hθK : θ = algebraMap K L ((i.val : K) + x) := by
    rw [map_add, map_natCast, show (i.val : L) = ι i by simp [ι], ← hi, sub_add_cancel]
  have hfix : τ θ = θ := by rw [hθK, τ.commutes]
  rw [hτθ] at hfix; exact one_ne_zero (add_left_cancel (hfix.trans (add_zero θ).symm))

/-- **Artin–Schreier sufficiency for `p`-Henselianity in characteristic `p`.** If `CharP K p` for a
prime `p` and every element of `𝔪_A` lies in `{x ^ p - x | x ∈ A}`, then `A` is `p`-Henselian. -/
theorem isPHenselian_of_maximalIdeal_subset_artinSchreier {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) [CharP K p]
    (hAS : ∀ m : A, m ∈ maximalIdeal A → ∃ x : A, x ^ p - x = m) :
    A.IsPHenselian p := by
  classical
  intro L _ _ _ _ hdim B₁ B₂ h₁ h₂
  by_contra hne
  obtain ⟨τ, w, hord, hsurj, hw_sum, _, hw_lt⟩ :=
    exists_trace_one_approx_of_prime_galois hp hdim h₁ h₂ hne
  obtain ⟨_, aK, haK, hno⟩ := artinSchreier_of_trace_one hp hord hsurj hw_sum
  set θ : L := -∑ i : Fin p, ((i : ℕ) : L) * (τ ^ (i : ℕ)) w
  have hθ_lt : B₁.valuation θ < 1 := by
    dsimp only [θ]; rw [Valuation.map_neg]
    refine valuation_sum_lt_one B₁ Finset.univ _ fun i _ ↦ ?_
    by_cases hi : (i : ℕ) = 0
    · simp [hi]
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le
        ((B₁.valuation_le_one_iff _).mpr (natCast_mem B₁.toSubring _))).trans_lt (hw_lt i hi)
  have ha_lt : B₁.valuation (θ ^ p - θ) < 1 := by
    refine (B₁.valuation.map_sub _ _).trans_lt (max_lt ?_ hθ_lt)
    rw [map_pow]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [pow_succ']
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hθ_lt.le)).trans_lt hθ_lt
  have haA : aK ∈ A := by rw [← h₁, mem_comap, ← haK, ← B₁.valuation_le_one_iff]; exact ha_lt.le
  have ha_max : (⟨aK, haA⟩ : A) ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff]
    have _ : A.valuation.HasExtension B₁.valuation := hasExtension_of_comap_eq h₁
    exact (ValueGroup.map_strictMono A B₁).lt_iff_lt.mp (by
      rw [ValueGroup.map_valuation, map_one]; exact haK ▸ ha_lt)
  obtain ⟨c, hc⟩ := hAS ⟨aK, haA⟩ ha_max; exact hno (c : K) (congrArg Subtype.val hc)

/-- **Artin–Schreier characterization of `p`-Henselianity in characteristic `p`.** If `CharP K p`
for a prime `p`, then `A : ValuationSubring K` is `p`-Henselian if and only if every element of
`𝔪_A` is of the form `x ^ p - x` for some `x ∈ A`. -/
theorem isPHenselian_iff_maximalIdeal_subset_artinSchreier {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) [CharP K p] :
    A.IsPHenselian p ↔ ∀ m : A, m ∈ maximalIdeal A → ∃ x : A, x ^ p - x = m :=
  ⟨fun hA _ hm ↦ maximalIdeal_subset_artinSchreier_of_isPHenselian hp hA hm,
    isPHenselian_of_maximalIdeal_subset_artinSchreier hp⟩

/-- **Artin–Schreier generation of degree-`p` Galois extensions in characteristic `p`.** Every
Galois extension `L / K` of prime degree `p` with `CharP K p` is generated by a root `θ` of an
irreducible Artin–Schreier polynomial `X ^ p - X - a` over `K`. -/
theorem exists_artinSchreier_of_prime_galois {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime) [CharP K p]
    (hdim : Module.finrank K L = p) :
    ∃ a : K, (∀ x : K, x ^ p - x ≠ a) ∧
      ∃ θ : L, θ ^ p - θ = algebraMap K L a ∧ K⟮θ⟯ = ⊤ := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have _ : Nontrivial (L ≃ₐ[K] L) := Finite.one_lt_card_iff_nontrivial.mp
    (((IsGalois.card_aut_eq_finrank K L).trans hdim).symm ▸ hp.one_lt)
  obtain ⟨τ, hτ_ne1⟩ := exists_ne (1 : L ≃ₐ[K] L)
  obtain ⟨hord, hbij⟩ := orderOf_and_bijective_pow_of_prime_galois hp hdim hτ_ne1
  obtain ⟨w, hw_tr⟩ := Algebra.trace_surjective K L 1
  have hw_sum : ∑ i : Fin p, (τ ^ (i : ℕ)) w = 1 := by
    have h := trace_eq_sum_automorphisms (K := K) w; rw [hw_tr, map_one] at h; rw [h]
    exact Fintype.sum_bijective (fun i : Fin p ↦ τ ^ (i : ℕ)) hbij
      (fun i ↦ (τ ^ (i : ℕ)) w) (fun σ ↦ σ w) fun _ ↦ rfl
  obtain ⟨hτθ, a, ha, hno⟩ := artinSchreier_of_trace_one hp hord hbij.2 hw_sum
  set θ : L := -∑ i : Fin p, ((i : ℕ) : L) * (τ ^ (i : ℕ)) w
  refine ⟨a, hno, θ, ha, ?_⟩
  have hmul := Module.finrank_mul_finrank K K⟮θ⟯ L; rw [hdim] at hmul
  have hne1 : Module.finrank K K⟮θ⟯ ≠ 1 := fun h1 ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_eq_one_iff.mp h1 ▸ IntermediateField.mem_adjoin_simple_self K θ)
    have hfix : τ θ = θ := by rw [← hc, τ.commutes]
    rw [hτθ] at hfix; exact one_ne_zero (add_left_cancel (hfix.trans (add_zero θ).symm))
  have hsub_top : K⟮θ⟯.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
    (((hp.eq_one_or_self_of_dvd _ ⟨Module.finrank K⟮θ⟯ L, hmul.symm⟩).resolve_left hne1).trans
      hdim.symm)
  exact top_unique fun x _ ↦ by have hx : x ∈ K⟮θ⟯.toSubmodule :=
    hsub_top.symm ▸ Submodule.mem_top; exact hx

/-- Any primitive `p`-th root of unity in `K` lies in every valuation subring `A ⊆ K`. -/
theorem primitiveRoot_mem_valuationSubring {K : Type u} [Field K] (A : ValuationSubring K)
    {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ζ ∈ A :=
  mem_of_pow_mem_valuationSubring hp.ne_zero (hζ.pow_eq_one.symm ▸ A.one_mem)

/-- **Mixed-characteristic Kummer-to-Artin–Schreier polynomial.** If `CharP (ResidueField A) p`
for a prime `p` and `ζ ∈ K` is a primitive `p`-th root of unity, then for every `a₀ : A` there is
a monic polynomial `f : A[X]` satisfying the scaled Kummer identity
`C ((ζ - 1) ^ p) * f.map A.subtype = (1 + C (ζ - 1) * X) ^ p - C (1 + (ζ - 1) ^ p * a₀)` and
reducing modulo `𝔪_A` to the Artin–Schreier polynomial `X ^ p - X - C (residue A a₀)`. -/
theorem exists_mixedChar_kummer_poly {K : Type u} [Field K] {A : ValuationSubring K}
    {p : ℕ} (hp : p.Prime) [CharP (ResidueField A) p] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (a₀ : A) :
    ∃ f : A[X], f.Monic ∧
      C ((ζ - 1) ^ p) * f.map A.subtype =
        (1 + C (ζ - 1) * X) ^ p - C (1 + (ζ - 1) ^ p * (a₀ : K)) ∧
      f.map (residue A) = X ^ p - X - C (residue A a₀) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hζA : ζ ∈ A := primitiveRoot_mem_valuationSubring A hp hζ
  let lam : A := ⟨ζ, hζA⟩ - 1
  have hζ_res : residue A ⟨ζ, hζA⟩ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [sub_pow_char, one_pow, ← map_pow,
      show (⟨ζ, hζA⟩ : A) ^ p = 1 from Subtype.ext (by simpa using hζ.pow_eq_one),
      map_one, sub_self]))
  have hlam_res : residue A lam = 0 := by simp [lam, hζ_res]
  have hprod_p : ∏ i ∈ Finset.Ico 1 p, (1 - ζ ^ i) = (p : K) := by
    have hpoly : (X ^ p - 1 : K[X]) = ∏ i ∈ Finset.range p, (X - C (ζ ^ i)) :=
      monic_eq_of_dvd_of_natDegree_eq (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
        (Polynomial.monic_X_pow_sub_C 1 hp.ne_zero)
        (Finset.prod_dvd_of_coprime
          (fun i hi j hj hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦
              hij (hζ.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq))))
          (fun i _ ↦ by
            rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
              ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]))
        (by
          rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
            Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _,
            ← C_1, Polynomial.natDegree_X_pow_sub_C]; simp)
    have hsplit : (∏ i ∈ Finset.range p, (X - C (ζ ^ i))) =
        (X - 1) * ∏ i ∈ Finset.Ico 1 p, (X - C (ζ ^ i)) := by
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        have := hp.pos; ext i; simp only [Finset.mem_range, Finset.mem_insert,
          Finset.mem_Ico]; omega
      rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
    have hderiv := congrArg (fun q : K[X] ↦ q.derivative.eval 1) (hpoly.trans hsplit)
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_pow,
      eval_X, one_pow, mul_one, derivative_mul, derivative_X, eval_add, eval_sub, eval_one,
      sub_self, zero_mul, add_zero, one_mul, eval_prod, eval_C] at hderiv
    exact hderiv.symm
  let uA : A := ∏ i ∈ Finset.Ico 1 p, (∑ j ∈ Finset.range i, (⟨ζ, hζA⟩ : A) ^ j)
  have hp_eq_u : (p : K) = (-(lam : K)) ^ (p - 1) * (uA : K) := by
    have hterm : ∀ i ∈ Finset.Ico 1 p,
        (1 - ζ ^ i : K) = (-(lam : K)) * ∑ j ∈ Finset.range i, ζ ^ j := fun i _ ↦ by
      rw [show (lam : K) = ζ - 1 from rfl, neg_sub, mul_comm, geom_sum_mul_neg]
    rw [← hprod_p, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Ico]; congr 1; push_cast [uA]; rfl
  have huA_res : residue A uA = -1 := by
    rw [map_prod, Finset.prod_congr rfl fun i _ ↦ by
      rw [map_sum, Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, hζ_res, one_pow],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]]
    have hfac : (∏ i ∈ Finset.Ico 1 p, (i : ResidueField A)) =
        ((Nat.factorial (p - 1) : ℕ) : ResidueField A) := by
      rw [← Nat.cast_prod]; congr 1; conv_lhs => rw [← Nat.sub_add_cancel hp.pos]
      exact Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [hfac]; have h1 :=
      congrArg (ZMod.castHom (dvd_refl p) (ResidueField A)) (ZMod.wilsons_lemma p)
    rwa [map_natCast, map_neg, map_one] at h1
  let c₁ : A := if p = 2 then -uA else uA
  have hc₁_eq : (p : K) = (lam : K) ^ (p - 1) * (c₁ : K) := by
    rw [hp_eq_u]; by_cases hp2 : p = 2
    · subst hp2; simp [c₁]
    · have hodd : Even (p - 1) := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp2
        · exact Nat.even_iff.mpr (by omega)
      rw [hodd.neg_pow]; simp [c₁, hp2]
  have hc₁_res : residue A c₁ = -1 := by
    by_cases hp2 : p = 2
    · subst hp2; simp only [c₁, ↓reduceIte, map_neg, huA_res, neg_neg]
      exact eq_neg_of_add_eq_zero_left (by
        rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero (ResidueField A) 2)
    · simp [c₁, hp2, huA_res]
  let f : A[X] := X ^ p + C c₁ * X - C a₀ +
    ∑ k ∈ Finset.Ioo 1 p, C (((p.choose k / p : ℕ) : A) * c₁ * lam ^ (k - 1)) * X ^ k
  refine ⟨f, ?_, ?_, ?_⟩
  · have hdeg_lt : (C c₁ * X - C a₀ +
        ∑ k ∈ Finset.Ioo 1 p,
          C (((p.choose k / p : ℕ) : A) * c₁ * lam ^ (k - 1)) * X ^ k).degree <
        (X ^ p : A[X]).degree := by
      rw [degree_X_pow]
      refine (degree_add_le _ _).trans_lt (max_lt
        ((degree_sub_le _ _).trans_lt (max_lt
          ((degree_C_mul_X_le c₁).trans_lt (WithBot.coe_lt_coe.mpr hp.one_lt))
          (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hp.pos))))
        ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun k hk ↦
          (degree_C_mul_X_pow_le k _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_Ioo.mp hk).2))))
    rw [show f = X ^ p + (C c₁ * X - C a₀ +
        ∑ k ∈ Finset.Ioo 1 p,
          C (((p.choose k / p : ℕ) : A) * c₁ * lam ^ (k - 1)) * X ^ k) by dsimp only [f]; ring]
    exact (monic_X_pow p).add_of_left hdeg_lt
  · have hrange : Finset.range (p + 1) = insert 0 (insert 1 (insert p (Finset.Ioo 1 p))) := by
      have := hp.two_le; ext k; simp only [Finset.mem_range, Finset.mem_insert,
        Finset.mem_Ioo]; omega
    have hbin : (1 + C (lam : K) * X) ^ p =
        1 + C ((p : K) * (lam : K)) * X + C ((lam : K) ^ p) * X ^ p +
          ∑ k ∈ Finset.Ioo 1 p, C (((p.choose k : ℕ) : K) * (lam : K) ^ k) * X ^ k := by
      rw [add_comm, add_pow, hrange, Finset.sum_insert (by simp [hp.ne_zero.symm]),
        Finset.sum_insert (by simp [hp.ne_one.symm]), Finset.sum_insert (by simp),
        Finset.sum_congr rfl fun k _ ↦ show (C (lam : K) * X) ^ k * 1 ^ (p - k) *
          ((p.choose k : ℕ) : K[X]) = C (((p.choose k : ℕ) : K) * (lam : K) ^ k) * X ^ k by
          rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast C, mul_right_comm, ← map_mul,
            mul_comm ((lam : K) ^ k)]]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one,
        Nat.choose_one_right, Nat.sub_self, Nat.choose_self, mul_pow, ← map_pow, ← map_natCast C,
        map_mul, map_one]; ring
    have hfac_dvd : ∀ n, p ∣ n.factorial ↔ p ≤ n := fun n ↦ by
      induction n with
      | zero => simp [hp.not_dvd_one, hp.ne_zero]
      | succ m ih =>
        rw [Nat.factorial_succ, hp.dvd_mul, ih]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ Nat.le_of_dvd (Nat.succ_pos _) h1) (by omega), fun h ↦ ?_⟩
        by_cases hm : p ≤ m
        · exact Or.inr hm
        · exact Or.inl (by rw [show m + 1 = p by omega])
    have hmid : ∀ k ∈ Finset.Ioo 1 p,
        C ((lam : K) ^ p) * (C ((((p.choose k / p : ℕ) : K) * (c₁ : K) * (lam : K) ^ (k - 1))) *
          X ^ k) = C (((p.choose k : ℕ) : K) * (lam : K) ^ k) * X ^ k := fun k hk ↦ by
      rcases Finset.mem_Ioo.mp hk with ⟨hk1, hkp⟩
      have hdvd : p ∣ p.choose k :=
        (hp.dvd_mul.mp ((hp.dvd_mul.mp ((Nat.choose_mul_factorial_mul_factorial hkp.le).symm ▸
          (hfac_dvd p).mpr le_rfl)).resolve_right fun h ↦
            not_le_of_gt (Nat.sub_lt hp.pos (by omega)) ((hfac_dvd _).mp h))).resolve_right
          fun h ↦ not_le_of_gt hkp ((hfac_dvd k).mp h)
      rw [← mul_assoc, ← map_mul]; congr 2
      have hpow : (lam : K) ^ p * (lam : K) ^ (k - 1) = (lam : K) ^ (p - 1) * (lam : K) ^ k := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (lam : K) ^ p * (((p.choose k / p : ℕ) : K) * (c₁ : K) * (lam : K) ^ (k - 1))
          = ((p.choose k / p : ℕ) : K) * ((lam : K) ^ (p - 1) * (c₁ : K)) * (lam : K) ^ k := by
              linear_combination ((p.choose k / p : ℕ) : K) * (c₁ : K) * hpow
        _ = (((p.choose k / p) * p : ℕ) : K) * (lam : K) ^ k := by rw [← hc₁_eq, Nat.cast_mul]
        _ = ((p.choose k : ℕ) : K) * (lam : K) ^ k := by rw [Nat.div_mul_cancel hdvd]
    have hp1 : (lam : K) ^ p * (c₁ : K) = (p : K) * (lam : K) := by
      rw [show (lam : K) ^ p = (lam : K) ^ (p - 1) * (lam : K) by
        conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ], mul_right_comm, ← hc₁_eq]
    rw [show ζ - 1 = (lam : K) from rfl, hbin]
    simp only [f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum, mul_add, mul_sub, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ioo 1 p, C ((lam : K) ^ p) *
        (C (A.subtype (((p.choose k / p : ℕ) : A) * c₁ * lam ^ (k - 1))) * X ^ k) =
        ∑ k ∈ Finset.Ioo 1 p, C (((p.choose k : ℕ) : K) * (lam : K) ^ k) * X ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simpa only [ValuationSubring.coe_subtype, map_mul, map_natCast, map_pow] using hmid k hk
    rw [hsum_eq, ← mul_assoc (C ((lam : K) ^ p)), ← map_mul, ValuationSubring.coe_subtype, hp1,
      ← map_mul, map_add, map_one]; ring
  · simp only [f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum, hc₁_res, map_neg, map_one,
      neg_mul, one_mul]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk1 : k - 1 ≠ 0 := by have := (Finset.mem_Ioo.mp hk).1; omega
      simp [hlam_res, zero_pow hk1], add_zero]; ring

/-- **Uniform Kummer lifting from unique extension to the specific Kummer extension.** If `p` is
prime, `ζ ∈ K` is a primitive `p`-th root of unity, `m ∈ 𝔪_A`, and `A` extends uniquely to
`AdjoinRoot (X ^ p - C (1 + (ζ - 1) ^ p * m))` whenever this polynomial is irreducible, then
`1 + (ζ - 1) ^ p * m` is a `p`-th power in `K`. -/
theorem one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow_of_unique {K : Type u}
    [Field K] {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {m : A} (hm : m ∈ maximalIdeal A)
    (huniq : ∀ (hno : ∀ y : K, y ^ p ≠ 1 + (ζ - 1) ^ p * (m : K)),
      let _ : Fact (Irreducible (X ^ p - C (1 + (ζ - 1) ^ p * (m : K)))) :=
        ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
      ∀ B₁ B₂ : ValuationSubring (AdjoinRoot (X ^ p - C (1 + (ζ - 1) ^ p * (m : K)))),
        B₁.comap (algebraMap K _) = A → B₂.comap (algebraMap K _) = A → B₁ = B₂) :
    ∃ y : K, y ^ p = 1 + (ζ - 1) ^ p * (m : K) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hζA : ζ ∈ A := primitiveRoot_mem_valuationSubring A hp hζ
  by_contra hno; push Not at hno
  set a : K := 1 + (ζ - 1) ^ p * (m : K)
  set gK : K[X] := X ^ p - C a
  have _ : Fact (Irreducible gK) := ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
  let L : Type u := AdjoinRoot gK
  have huniqL := huniq hno
  by_cases hchar : (p : ResidueField A) ≠ 0
  · let u : A := 1 + (⟨ζ, hζA⟩ - 1) ^ p * m
    have hu_res : residue A u = 1 := by
      have : residue A (u - 1) = 0 := (residue_eq_zero_iff _).mpr
        (by rw [show u - 1 = (⟨ζ, hζA⟩ - 1) ^ p * m by ring]; exact Ideal.mul_mem_left _ _ hm)
      rwa [map_sub, map_one, sub_eq_zero] at this
    have hζp : (⟨ζ, hζA⟩ : A) ^ p = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
    exact two_extensions_contradiction_of_monic_two_roots huniqL
      (Polynomial.monic_X_pow_sub_C u hp.ne_zero)
      (by simp [u, gK, a]) (RingEquiv.refl L) (fun _ ↦ rfl) (r₁ := 1) (r₂ := residue A ⟨ζ, hζA⟩)
      (by simp [IsRoot, Polynomial.map_sub, Polynomial.map_pow, hu_res])
      (by simp [IsRoot, Polynomial.map_sub, Polynomial.map_pow, ← map_pow, hζp, hu_res])
      (Ne.symm (residue_primitiveRoot_ne_one hp hchar hζ hζA))
  · push Not at hchar
    have _ : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
    obtain ⟨f, hf_mon, hpoly_id, hf_bar⟩ := exists_mixedChar_kummer_poly hp hζ m
    have hlam_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
    let θ : L := (AdjoinRoot.root gK - 1) * AdjoinRoot.of gK (ζ - 1)⁻¹
    have hθ_root : Polynomial.eval₂ (AdjoinRoot.of gK) θ (f.map A.subtype) = 0 := by
      have hmul := congrArg (Polynomial.eval₂ (AdjoinRoot.of gK) θ) hpoly_id
      simp only [eval₂_mul, eval₂_C, eval₂_sub, eval₂_pow, eval₂_add, eval₂_one, eval₂_X] at hmul
      have h1 : 1 + AdjoinRoot.of gK (ζ - 1) * θ = AdjoinRoot.root gK := by
        dsimp only [θ]; rw [← mul_assoc, mul_comm (AdjoinRoot.of gK (ζ - 1)), mul_assoc,
          ← map_mul, mul_inv_cancel₀ hlam_ne, map_one, mul_one, add_sub_cancel]
      have hrt : (AdjoinRoot.root gK) ^ p = AdjoinRoot.of gK a := by
        have h0 := AdjoinRoot.eval₂_root gK; simp only [gK, eval₂_sub, eval₂_X_pow, eval₂_C,
          sub_eq_zero] at h0; exact h0
      rw [h1, hrt, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left fun h ↦
        pow_ne_zero p hlam_ne ((AdjoinRoot.of gK).injective (h.trans (map_zero _).symm))
    let toL : AdjoinRoot (f.map A.subtype) →+* L := AdjoinRoot.lift (AdjoinRoot.of gK) θ hθ_root
    let fromL : L →+* AdjoinRoot (f.map A.subtype) :=
      AdjoinRoot.lift (f := gK) (AdjoinRoot.of (f.map A.subtype))
        (1 + AdjoinRoot.of (f.map A.subtype) (ζ - 1) * AdjoinRoot.root (f.map A.subtype)) (by
          simp only [gK, eval₂_sub, eval₂_X_pow, eval₂_C]
          have h := congrArg (Polynomial.eval₂ (AdjoinRoot.of (f.map A.subtype))
            (AdjoinRoot.root (f.map A.subtype))) hpoly_id
          simp only [eval₂_mul, eval₂_C, AdjoinRoot.eval₂_root, mul_zero, eval₂_sub, eval₂_pow,
            eval₂_add, eval₂_one, eval₂_X] at h; exact h.symm)
    have hleft : fromL.comp toL = RingHom.id _ := AdjoinRoot.ringHom_ext (RingHom.ext fun k ↦ by
        change fromL (toL (AdjoinRoot.of _ k)) = _
        dsimp only [toL, fromL]; rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]; rfl) (by
        change fromL (toL (AdjoinRoot.root _)) = _; dsimp only [toL, fromL, θ]
        rw [AdjoinRoot.lift_root, map_mul, map_sub, map_one, AdjoinRoot.lift_root,
          AdjoinRoot.lift_of, add_sub_cancel_left, mul_assoc, mul_comm (AdjoinRoot.root _),
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam_ne, map_one, one_mul]; rfl)
    have hright : toL.comp fromL = RingHom.id _ := AdjoinRoot.ringHom_ext (RingHom.ext fun k ↦ by
        change toL (fromL (AdjoinRoot.of gK k)) = _
        dsimp only [toL, fromL]; rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]; rfl) (by
        change toL (fromL (AdjoinRoot.root gK)) = _; dsimp only [toL, fromL, θ]
        rw [AdjoinRoot.lift_root, map_add, map_one, map_mul, AdjoinRoot.lift_of,
          AdjoinRoot.lift_root, ← mul_assoc, mul_comm (AdjoinRoot.of gK (ζ - 1)), mul_assoc,
          ← map_mul, mul_inv_cancel₀ hlam_ne, map_one, mul_one, add_sub_cancel]; rfl)
    let eL : AdjoinRoot (f.map A.subtype) ≃+* L :=
      { toFun := toL, invFun := fromL, left_inv := RingHom.congr_fun hleft,
        right_inv := RingHom.congr_fun hright, map_mul' := toL.map_mul, map_add' := toL.map_add }
    have hm0 : residue A m = 0 := (residue_eq_zero_iff m).mpr hm
    exact two_extensions_contradiction_of_monic_two_roots huniqL hf_mon rfl eL
      (fun k ↦ by
        change toL (AdjoinRoot.of _ k) = _; dsimp only [toL]; rw [AdjoinRoot.lift_of]; rfl)
      (r₁ := 0) (r₂ := 1) (by rw [hf_bar, hm0]; simp [IsRoot, zero_pow hp.ne_zero])
      (by rw [hf_bar, hm0]; simp [IsRoot]) zero_ne_one

/-- If `K` contains a primitive `p`-th root of unity for a prime `p` and `a : K` is not a `p`-th
power, then `AdjoinRoot (X ^ p - C a)` is a Galois extension of `K` of degree `p`. -/
theorem isGalois_adjoinRoot_X_pow_sub_C {K : Type u} [Field K] {p : ℕ} (hp : p.Prime)
    {ζ a : K} (hζ : IsPrimitiveRoot ζ p) (hno : ∀ y : K, y ^ p ≠ a) :
    let _ : Fact (Irreducible (X ^ p - C a)) := ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
    FiniteDimensional K (AdjoinRoot (X ^ p - C a)) ∧
      Module.finrank K (AdjoinRoot (X ^ p - C a)) = p ∧
      IsGalois K (AdjoinRoot (X ^ p - C a)) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  have hfK_irr : Irreducible (X ^ p - C a) := irreducible_X_pow_sub_C_of_prime hp hno
  have _ : Fact (Irreducible (X ^ p - C a)) := ⟨hfK_irr⟩
  let L : Type u := AdjoinRoot (X ^ p - C a)
  have hdim : Module.finrank K L = p := by
    rw [(AdjoinRoot.powerBasis hfK_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C (n := p) (a := a)
  have hroot_pow : (AdjoinRoot.root (X ^ p - C a)) ^ p = algebraMap K L a := by
    have h0 := AdjoinRoot.eval₂_root (X ^ p - C a)
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hadj_top : K⟮AdjoinRoot.root (X ^ p - C a)⟯ = ⊤ := top_unique fun x _ ↦ by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq q, Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ ↦ by
        rw [Algebra.smul_def]
        exact (K⟮AdjoinRoot.root (X ^ p - C a)⟯).mul_mem (IntermediateField.algebraMap_mem _ _)
          (pow_mem (IntermediateField.mem_adjoin_simple_self K _) i)
  have _ : NeZero (p : K) := ⟨fun hp0 ↦ by
    have _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    exact hζ.ne_one hp.one_lt (sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      (by rw [sub_pow_char, hζ.pow_eq_one, one_pow, sub_self])))⟩
  exact ⟨(AdjoinRoot.powerBasis hfK_irr.ne_zero).finite, hdim,
    ((PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq
      (K := K) (L := L) (n := p)
      ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩).mpr ⟨a, AdjoinRoot.root _, hroot_pow, hadj_top⟩).2.1⟩

/-- **Uniform Kummer `1 + (ζ - 1)^p 𝔪_A` criterion (equicharacteristic and mixed characteristic).**
If `A : ValuationSubring K` is `p`-Henselian for a prime `p` and `ζ ∈ K` is a primitive `p`-th root
of unity, then every element of `1 + (ζ - 1)^p 𝔪_A` is a `p`-th power in `K`. -/
theorem one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) (hA : A.IsPHenselian p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {m : A} (hm : m ∈ maximalIdeal A) :
    ∃ y : K, y ^ p = 1 + (ζ - 1) ^ p * (m : K) := by
  refine one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow_of_unique hp hζ hm fun hno ↦ ?_
  have _ : Fact (Irreducible (X ^ p - C (1 + (ζ - 1) ^ p * (m : K)))) :=
    ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
  have ⟨_, hdim, _⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ hno
  exact hA _ hdim

/-- If `A : ValuationSubring K` is `p`-Henselian for a prime `p`, `(p : ResidueField A) ≠ 0`,
and `K` contains a primitive `p`-th root of unity, then every element of `1 + 𝔪_A` is a `p`-th
power in `A`. -/
theorem one_add_maximalIdeal_subset_pow_of_isPHenselian {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) (hA : A.IsPHenselian p)
    (hchar : (p : ResidueField A) ≠ 0) (hζ : ∃ ζ : K, IsPrimitiveRoot ζ p)
    {u : A} (hu : u - 1 ∈ maximalIdeal A) :
    ∃ y : A, y ^ p = u := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hζA : ζ ∈ A := primitiveRoot_mem_valuationSubring A hp hζ
  obtain ⟨v, hv⟩ : IsUnit ((⟨ζ, hζA⟩ - 1 : A) ^ p) :=
    IsUnit.pow p (notMem_maximalIdeal.mp fun hmax ↦ by
      have h0 := (residue_eq_zero_iff _).mpr hmax
      rw [map_sub, map_one,
        sub_eq_zero] at h0; exact residue_primitiveRoot_ne_one hp hchar hζ hζA h0)
  let m : A := (v⁻¹ : Aˣ) * (u - 1)
  obtain ⟨y, hy⟩ := one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow hp hA hζ
    (Ideal.mul_mem_left _ _ hu)
  have hyu : y ^ p = (u : K) := by
    rw [hy]
    have hprod : ((⟨ζ, hζA⟩ - 1 : A) ^ p * m : A) = u - 1 := by
      dsimp only [m]; rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
    rw [show (ζ - 1) ^ p * (m : K) = (u : K) - 1 by simpa using congrArg Subtype.val hprod,
      add_sub_cancel]
  exact ⟨⟨y, mem_of_pow_mem_valuationSubring hp.ne_zero (hyu.symm ▸ u.2)⟩,
    Subtype.ext (by simpa using hyu)⟩

/-- **Kummer `1 + 𝔪_A` characterization of `p`-Henselianity.** If `p` is prime,
`(p : ResidueField A) ≠ 0`, and `K` contains a primitive `p`-th root of unity, then `A` is
`p`-Henselian if and only if every element of `1 + 𝔪_A` is a `p`-th power in `A`. -/
theorem isPHenselian_iff_one_add_maximalIdeal_subset_pow {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime)
    (hchar : (p : ResidueField A) ≠ 0) (hζ : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    A.IsPHenselian p ↔ ∀ u : A, u - 1 ∈ maximalIdeal A → ∃ y : A, y ^ p = u :=
  ⟨fun hA _ hu ↦ one_add_maximalIdeal_subset_pow_of_isPHenselian hp hA hchar hζ hu,
    isPHenselian_of_one_add_maximalIdeal_subset_pow hp hζ⟩

end KummerPHenselian

/-! ### 2. Coarsening, Forward Composition, Cyclotomic Character, and Approximation -/

section CoarseningAndCyclotomic

/-- Every coarsening `W ≥ A` of a `p`-Henselian valuation subring `A` is `p`-Henselian. -/
theorem isPHenselian_of_le_of_isPHenselian {K : Type u} [Field K] {A W : ValuationSubring K}
    {p : ℕ} (hAW : A ≤ W) (hA : A.IsPHenselian p) : W.IsPHenselian p := by
  intro L _ _ _ _ hdim W₁ W₂ hW₁ hW₂
  have _ : W.valuation.HasExtension W₁.valuation := hasExtension_of_comap_eq hW₁
  have _ : W.valuation.HasExtension W₂.valuation := hasExtension_of_comap_eq hW₂
  let B := W.mapResidue A hAW
  have hlift : ∀ (WL : ValuationSubring L) [W.valuation.HasExtension WL.valuation],
      WL.comap (algebraMap K L) = W →
        ∃ B' : ValuationSubring (ResidueField WL),
          (WL.comapResidue B').comap (algebraMap K L) = A := fun WL _ hWL ↦ by
    obtain ⟨B', hB'⟩ := B.exists_comap_eq (L := ResidueField WL)
    refine ⟨B', ?_⟩; rw [← W.comapResidue_mapResidue A hAW]
    ext x; rw [mem_comap, mem_comapResidue_iff, mem_comapResidue_iff]
    constructor
    · rintro ⟨hxW, hxB⟩
      have hxW0 : x ∈ W := hWL ▸ mem_comap.mpr hxW
      refine ⟨hxW0, ?_⟩
      change residue W ⟨x, hxW0⟩ ∈ B; rw [← hB', mem_comap,
        ResidueField.algebraMap_residue]; exact hxB
    · rintro ⟨hxW0, hxB⟩
      refine ⟨mem_comap.mp (hWL.symm ▸ hxW0), ?_⟩
      have hmem : residue W ⟨x, hxW0⟩ ∈ B'.comap (algebraMap (ResidueField W) (ResidueField WL)) :=
        hB'.symm ▸ hxB
      rwa [mem_comap, ResidueField.algebraMap_residue] at hmem
  obtain ⟨B₁, hC₁⟩ := hlift W₁ hW₁; obtain ⟨B₂, hC₂⟩ := hlift W₂ hW₂
  have hCeq : W₁.comapResidue B₁ = W₂.comapResidue B₂ := hA L hdim _ _ hC₁ hC₂
  rw [eq_coarsenOver_of_le_of_comap_eq (hC₁.symm ▸ hAW) (W₁.comapResidue_le B₁) hW₁, hCeq,
    ← eq_coarsenOver_of_le_of_comap_eq (hC₂.symm ▸ hAW) (W₂.comapResidue_le B₂) hW₂]

/-- The induced homomorphism from `Gal(L / K)` to `Aut(ResidueField W / ResidueField A)` when
`W : ValuationSubring L` is invariant under `Gal(L / K)`. -/
noncomputable def residueAutHomOfInv {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {W : ValuationSubring L} [A.valuation.HasExtension W.valuation]
    (hW_inv : ∀ σ : L ≃ₐ[K] L, W.comap σ.toRingHom = W) :
    (L ≃ₐ[K] L) →* (ResidueField W ≃ₐ[ResidueField A] ResidueField W) where
  toFun σ :=
    let eW : W ≃+* W := ringEquivOfComap σ.toRingEquiv (hW_inv σ)
    { ResidueField.mapEquiv eW with
      commutes' := fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change ResidueField.mapEquiv eW (residue W (algebraMap A W a)) =
          residue W (algebraMap A W a)
        rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
        congr 1; exact Subtype.ext (σ.commutes (a : K)) }
  map_one' := by
    ext r; obtain ⟨w, rfl⟩ := residue_surjective r
    change ResidueField.mapEquiv _ (residue W w) = residue W w
    rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]; rfl
  map_mul' σ τ := by
    ext r; obtain ⟨w, rfl⟩ := residue_surjective r
    change ResidueField.mapEquiv _ (residue W w) =
      ResidueField.mapEquiv _ (ResidueField.mapEquiv _ (residue W w))
    simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue]; rfl

/-- Evaluation of `residueAutHomOfInv` on the residue of an element of `W`. -/
@[simp]
theorem residueAutHomOfInv_apply_residue {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {W : ValuationSubring L} [A.valuation.HasExtension W.valuation]
    (hW_inv : ∀ σ : L ≃ₐ[K] L, W.comap σ.toRingHom = W) (σ : L ≃ₐ[K] L) (w : W) :
    residueAutHomOfInv (A := A) hW_inv σ (residue W w) =
      residue W ⟨σ (w : L), (SetLike.ext_iff.mp (hW_inv σ) (w : L)).mpr w.2⟩ := by
  change ResidueField.mapEquiv (ringEquivOfComap σ.toRingEquiv (hW_inv σ)) (residue W w) = _
  rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]; rfl

/-- If `L / K` is Galois of prime degree `p` and a `Gal(L / K)`-invariant valuation subring `W`
over `A` induces a nontrivial residue automorphism, then `ResidueField W / ResidueField A` is
Galois of degree `p`. -/
theorem isGalois_residueField_of_residueAutHomOfInv_ne_one {K L : Type u} [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {p : ℕ} (hp : p.Prime)
    (hdim : Module.finrank K L = p) {A : ValuationSubring K} {W : ValuationSubring L}
    [A.valuation.HasExtension W.valuation] (hW_inv : ∀ σ : L ≃ₐ[K] L, W.comap σ.toRingHom = W)
    {σ₀ : L ≃ₐ[K] L} (hσ₀ : residueAutHomOfInv (A := A) hW_inv σ₀ ≠ 1) :
    FiniteDimensional (ResidueField A) (ResidueField W) ∧
      Module.finrank (ResidueField A) (ResidueField W) = p ∧
      IsGalois (ResidueField A) (ResidueField W) := by
  classical
  have hfin : FiniteDimensional (ResidueField A) (ResidueField W) :=
    A.finiteDimensional_residueField W
  have hfin_le : Module.finrank (ResidueField A) (ResidueField W) ≤ p := by
    have hle := A.ramificationIndex_mul_residueDegree_le_finrank W
    rw [hdim, A.residueDegree_def] at hle; have hpos := A.ramificationIndex_pos W; nlinarith
  let redAut := residueAutHomOfInv (A := A) hW_inv
  have hcardG : Nat.card (L ≃ₐ[K] L) = p := (IsGalois.card_aut_eq_finrank K L).trans hdim
  have hker_card : Nat.card redAut.ker = 1 :=
    (hp.eq_one_or_self_of_dvd _ (hcardG ▸ Subgroup.card_subgroup_dvd_card redAut.ker)).resolve_right
      fun hcard_eq ↦ hσ₀ (MonoidHom.mem_ker.mp
        (Subgroup.eq_top_of_card_eq _ (hcard_eq.trans hcardG.symm) ▸ Subgroup.mem_top σ₀))
  have hcard_le : p ≤ Nat.card (ResidueField W ≃ₐ[ResidueField A] ResidueField W) :=
    hcardG ▸ Nat.card_le_card_of_injective redAut
      ((MonoidHom.ker_eq_bot_iff redAut).mp (Subgroup.eq_bot_of_card_eq _ hker_card))
  have haut_le : Nat.card (ResidueField W ≃ₐ[ResidueField A] ResidueField W) ≤
      Module.finrank (ResidueField A) (ResidueField W) := by
    let H : Subgroup (ResidueField W ≃ₐ[ResidueField A] ResidueField W) := ⊤
    have hmul := Module.finrank_mul_finrank (ResidueField A)
      (IntermediateField.fixedField H) (ResidueField W)
    have hpos : 0 < Module.finrank (ResidueField A) (IntermediateField.fixedField H) :=
      Module.finrank_pos
    have hcardH : Nat.card H = Nat.card (ResidueField W ≃ₐ[ResidueField A] ResidueField W) :=
      Nat.card_congr (Equiv.Set.univ _)
    rw [IntermediateField.finrank_fixedField_eq_card H, hcardH] at hmul; nlinarith
  have hfin_eq : Module.finrank (ResidueField A) (ResidueField W) = p :=
    le_antisymm hfin_le (hcard_le.trans haut_le)
  exact ⟨hfin, hfin_eq, IsGalois.of_card_aut_eq_finrank (F := ResidueField A) (E := ResidueField W)
    (le_antisymm haut_le (hfin_eq ▸ hcard_le))⟩

/-- If both `A` and `B` are `p`-Henselian for a prime `p`, then their composite
`A.comapResidue B` is `p`-Henselian. -/
theorem isPHenselian_comapResidue_of_isPHenselian {K : Type u} [Field K]
    (A : ValuationSubring K) (B : ValuationSubring (ResidueField A)) {p : ℕ} (hp : p.Prime)
    (hA : A.IsPHenselian p) (hB : B.IsPHenselian p) :
    (A.comapResidue B).IsPHenselian p := by
  classical
  intro L _ _ _ _ hdim C₁ C₂ hC₁ hC₂
  let W₁ := coarsenOver A C₁; let W₂ := coarsenOver A C₂
  have hW₁ : W₁.comap (algebraMap K L) = A := comap_coarsenOver (hC₁.symm ▸ A.comapResidue_le B)
  have hW₂ : W₂.comap (algebraMap K L) = A := comap_coarsenOver (hC₂.symm ▸ A.comapResidue_le B)
  have hWeq : W₁ = W₂ := hA L hdim W₁ W₂ hW₁ hW₂
  have hC₁W : C₁ ≤ W₁ := le_coarsenOver A C₁
  have hC₂W : C₂ ≤ W₁ := hWeq ▸ le_coarsenOver A C₂
  have _ : A.valuation.HasExtension W₁.valuation := hasExtension_of_comap_eq hW₁
  have hmap_eq : ∀ (C : ValuationSubring L) (hCW : C ≤ W₁),
      C.comap (algebraMap K L) = A.comapResidue B →
        (W₁.mapResidue C hCW).comap (algebraMap (ResidueField A) (ResidueField W₁)) = B := by
    intro C hCW hC; ext r; obtain ⟨a, rfl⟩ := residue_surjective r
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
  have hB₁_com := hmap_eq C₁ hC₁W hC₁; have hB₂_com := hmap_eq C₂ hC₂W hC₂
  suffices hBeq : W₁.mapResidue C₁ hC₁W = W₁.mapResidue C₂ hC₂W by
    rw [← W₁.comapResidue_mapResidue C₁ hC₁W, ← W₁.comapResidue_mapResidue C₂ hC₂W]
    exact congrArg W₁.comapResidue hBeq
  have hW₁_inv : ∀ σ : L ≃ₐ[K] L, W₁.comap σ.toRingHom = W₁ := fun σ ↦ by
    refine hA L hdim (W₁.comap σ.toRingHom) W₁ ?_ hW₁
    ext k; rw [mem_comap, mem_comap, ← hW₁, mem_comap]
    change σ (algebraMap K L k) ∈ W₁ ↔ _; rw [σ.commutes]
  by_cases htriv : ∀ σ : L ≃ₐ[K] L, residueAutHomOfInv (A := A) hW₁_inv σ = 1
  · have hpow_mem : ∀ x : ResidueField W₁,
        ∃ c : ResidueField A, x ^ p = algebraMap (ResidueField A) (ResidueField W₁) c := by
      intro x; obtain ⟨w, rfl⟩ := residue_surjective x
      let n : K := Algebra.norm K (w : L)
      have hn_eq : algebraMap K L n = ∏ σ : L ≃ₐ[K] L, σ (w : L) :=
        Algebra.norm_eq_prod_automorphisms (K := K) (w : L)
      have hnA : n ∈ A := by
        rw [← hW₁, mem_comap, hn_eq]
        exact W₁.toSubring.prod_mem fun σ _ ↦ (SetLike.ext_iff.mp (hW₁_inv σ) (w : L)).mpr w.2
      refine ⟨residue A ⟨n, hnA⟩, ?_⟩
      rw [ResidueField.algebraMap_residue]
      have hprodW : (algebraMap A W₁ ⟨n, hnA⟩ : W₁) =
          ∏ σ : L ≃ₐ[K] L,
            ⟨σ (w : L), (SetLike.ext_iff.mp (hW₁_inv σ) (w : L)).mpr w.2⟩ := by
        apply Subtype.ext; push_cast [ValuationSubring.coe_algebraMap_of_hasExtension]; exact hn_eq
      rw [hprodW, map_prod, Finset.prod_congr rfl fun σ _ ↦ by
        simpa only [residueAutHomOfInv_apply_residue, AlgEquiv.one_apply] using
          AlgEquiv.ext_iff.mp (htriv σ) (residue W₁ w),
        Finset.prod_const, Finset.card_univ, show Fintype.card (L ≃ₐ[K] L) = p by
          rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, hdim]]
    ext x; obtain ⟨c, hc⟩ := hpow_mem x
    have hiff : ∀ (B' : ValuationSubring (ResidueField W₁)), x ∈ B' ↔ x ^ p ∈ B' := fun B' ↦
      ⟨fun hx ↦ B'.pow_mem hx p, mem_of_pow_mem_valuationSubring hp.ne_zero⟩
    rw [hiff, hiff, hc, ← mem_comap (f := algebraMap (ResidueField A) _), hB₁_com,
      ← mem_comap (f := algebraMap (ResidueField A) _), hB₂_com]
  · push Not at htriv; obtain ⟨σ₀, hσ₀⟩ := htriv
    have ⟨_, hfin_eq, _⟩ := isGalois_residueField_of_residueAutHomOfInv_ne_one hp hdim hW₁_inv hσ₀
    exact hB (ResidueField W₁) hfin_eq _ _ hB₁_com hB₂_com

/-- **Cyclotomic character of the `p`-th cyclotomic extension.** For a prime `p` with `(p : K) ≠ 0`,
the splitting field `K'` of `X ^ p - 1` over `K` is cyclic Galois of degree `< p` coprime to `p`,
with injective cyclotomic character `χ : Gal(K' / K) ↪ (ZMod p)ˣ`. -/
theorem exists_cyclotomic_character {K : Type u} [Field K] {p : ℕ} (hp : p.Prime)
    (hchar : (p : K) ≠ 0) :
    let K' := Polynomial.SplittingField (X ^ p - 1 : K[X])
    IsGalois K K' ∧
      ∃ (ζ : K') (_ : IsPrimitiveRoot ζ p) (χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ),
        Function.Injective χ ∧
        (∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val) ∧
        Nat.card (K' ≃ₐ[K] K') < p ∧
        Nat.Coprime (Nat.card (K' ≃ₐ[K] K')) p ∧
        IsCyclic (K' ≃ₐ[K] K') := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  let K' := Polynomial.SplittingField (X ^ p - 1 : K[X])
  have hXp_ne : (X ^ p - 1 : K[X]) ≠ 0 := by
    rw [show (1 : K[X]) = C 1 from rfl]; exact Polynomial.X_pow_sub_C_ne_zero hp.pos 1
  have hXp_ne' : (X ^ p - 1 : K'[X]) ≠ 0 := by
    rw [show (1 : K'[X]) = C 1 from rfl]; exact Polynomial.X_pow_sub_C_ne_zero hp.pos 1
  have hsep : (X ^ p - 1 : K[X]).Separable := by
    rw [show (1 : K[X]) = C 1 from rfl]; exact Polynomial.separable_X_pow_sub_C 1 hchar one_ne_zero
  have hgal : IsGalois K K' := IsGalois.of_separable_splitting_field hsep
  have hmap : (X ^ p - 1 : K[X]).map (algebraMap K K') = X ^ p - 1 := by simp
  have hcard_roots : (X ^ p - 1 : K'[X]).roots.card = p := by
    have h1 := Polynomial.Splits.natDegree_eq_card_roots (hmap ▸ Polynomial.SplittingField.splits _)
    rw [show (1 : K'[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C] at h1; exact h1.symm
  have hnodup : (X ^ p - 1 : K'[X]).roots.Nodup := Polynomial.nodup_roots (hmap ▸ hsep.map)
  have hne_one : ∃ ζ ∈ (X ^ p - 1 : K'[X]).roots, ζ ≠ 1 := by
    by_contra hall; push Not at hall
    have hle : (X ^ p - 1 : K'[X]).roots.card ≤ 1 := by
      rw [← Multiset.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card (s := (X ^ p - 1 : K'[X]).roots.toFinset) (t := {1})
        fun x hx ↦ Finset.mem_singleton.mpr (hall x (Multiset.mem_toFinset.mp hx))).trans (by simp)
    have := hp.two_le; omega
  obtain ⟨ζ, hζ_mem, hζ_ne1⟩ := hne_one
  have hζ_pow : ζ ^ p = 1 := by
    have hrt := (Polynomial.mem_roots hXp_ne').mp hζ_mem
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hrt; exact hrt
  have hζ : IsPrimitiveRoot ζ p := (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hζ_pow, fun l hl ↦ by
    by_contra hnd
    have h1 : ζ ^ Nat.gcd l p = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hl) (orderOf_dvd_of_pow_eq_one hζ_pow))
    rw [(hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one, pow_one] at h1; exact hζ_ne1 h1⟩
  have htop : Algebra.adjoin K ({ζ} : Set K') = ⊤ := by
    rw [← Polynomial.SplittingField.adjoin_rootSet (K := K) (f := X ^ p - 1)]
    refine le_antisymm (Algebra.adjoin_le_iff.mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne hXp_ne]; simp [hζ_pow])
      (Algebra.adjoin_le_iff.mpr fun r hr ↦ by
        rw [Polynomial.mem_rootSet_of_ne hXp_ne] at hr
        obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one (sub_eq_zero.mp (by simpa using hr))
        exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k)
  have hex_k : ∀ σ : K' ≃ₐ[K] K', ∃ k : (ZMod p)ˣ, σ ζ = ζ ^ k.val.val := fun σ ↦ by
    have hpow : (σ ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, hk_lt, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hk0 : (k : ZMod p) ≠ 0 := fun h0 ↦ by
      rw [Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff k p).mp h0) hk_lt, pow_zero] at hk
      exact hζ_ne1 (σ.injective (hk.symm.trans (map_one σ).symm))
    exact ⟨Units.mk0 (k : ZMod p) hk0, by simpa [ZMod.val_natCast_of_lt hk_lt] using hk.symm⟩
  let χFun : (K' ≃ₐ[K] K') → (ZMod p)ˣ := fun σ ↦ (hex_k σ).choose
  have hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χFun σ).val.val := fun σ ↦ (hex_k σ).choose_spec
  have hpow_inj : ∀ a b : (ZMod p)ˣ, ζ ^ a.val.val = ζ ^ b.val.val → a = b := fun a b hab ↦
    Units.ext (ZMod.val_injective p (hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a.val)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt b.val))) hab))
  let χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ :=
    { toFun := χFun
      map_one' := hpow_inj _ _ (by rw [← hχ_spec 1, AlgEquiv.one_apply]; simp [ZMod.val_one])
      map_mul' := fun σ τ ↦ hpow_inj _ _ (by
        rw [← hχ_spec (σ * τ), AlgEquiv.mul_apply, hχ_spec τ, map_pow, hχ_spec σ, ← pow_mul]
        have hmod : ((χFun σ).val.val * (χFun τ).val.val) % p = ((χFun σ * χFun τ).val).val := by
          rw [Units.val_mul, ZMod.val_mul]
        conv_lhs => rw [← Nat.div_add_mod ((χFun σ).val.val * (χFun τ).val.val) p, pow_add,
          pow_mul, hζ.pow_eq_one, one_pow, one_mul, hmod]) }
  have hχ_inj : Function.Injective χ := fun σ τ hστ ↦ AlgEquiv.ext fun x ↦ by
    have hx : x ∈ Algebra.adjoin K ({ζ} : Set K') := htop ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy, hχ_spec σ, hχ_spec τ]
      exact congrArg (fun u : (ZMod p)ˣ ↦ ζ ^ u.val.val) hστ
    | algebraMap k => exact (σ.commutes k).trans (τ.commutes k).symm
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz]
    | mul y z _ _ ihy ihz => rw [map_mul, map_mul, ihy, ihz]
  have _ : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  have hlt : Nat.card (K' ≃ₐ[K] K') < p := by
    have hdvd : Nat.card (K' ≃ₐ[K] K') ∣ p - 1 := by
      have hcard_range : Nat.card χ.range = Nat.card (K' ≃ₐ[K] K') :=
        Nat.card_congr (Equiv.ofBijective (fun σ ↦ ⟨χ σ, ⟨σ, rfl⟩⟩)
          ⟨fun _ _ h ↦ hχ_inj (congrArg Subtype.val h),
            fun ⟨y, hy⟩ ↦ by obtain ⟨σ, rfl⟩ := hy; exact ⟨σ, rfl⟩⟩).symm
      rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      exact hcard_range ▸ Subgroup.card_subgroup_dvd_card χ.range
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd; have := hp.pos; omega
  exact ⟨hgal, ζ, hζ, χ, hχ_inj, hχ_spec, hlt,
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Nat.card_pos hlt)).symm,
    isCyclic_of_injective χ hχ_inj⟩

/-- **Kummer eigenspace projector.** For any character `χ : Gal(K' / K) →* (ZMod p)ˣ`, the map
`P(x) = ∏ σ, σ(x) ^ (χ σ)⁻¹` is multiplicative and maps `K'ˣ` into the `χ`-eigenspace modulo
`p`-th powers. -/
theorem eigenspaceProjector_spec {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] {p : ℕ} (hp : p.Prime) {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ} :
    let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
    let P : K' → K' := fun x ↦ ∏ σ : K' ≃ₐ[K] K', σ x ^ e σ
    (∀ x y : K', P (x * y) = P x * P y) ∧
    (∀ (x : K'), x ≠ 0 → ∀ τ : K' ≃ₐ[K] K',
      ∃ c : K', τ (P x) = P x ^ (χ τ).val.val * c ^ p) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
  let P : K' → K' := fun x ↦ ∏ σ : K' ≃ₐ[K] K', σ x ^ e σ
  refine ⟨fun x y ↦ by dsimp only [P]; simp_rw [map_mul, mul_pow, Finset.prod_mul_distrib],
    fun x hx0 τ ↦ ?_⟩
  have he_mod : ∀ ρ : K' ≃ₐ[K] K',
      (p : ℤ) ∣ ((e (τ⁻¹ * ρ) : ℤ) - ((χ τ).val.val : ℤ) * (e ρ : ℤ)) := fun ρ ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((e (τ⁻¹ * ρ) : ℕ) : ZMod p) = ((χ (τ⁻¹ * ρ))⁻¹ : (ZMod p)ˣ).val :=
      ZMod.natCast_zmod_val _
    have h2 : ((e ρ : ℕ) : ZMod p) = ((χ ρ)⁻¹ : (ZMod p)ˣ).val := ZMod.natCast_zmod_val _
    have h3 : (((χ τ).val.val : ℕ) : ZMod p) = (χ τ).val := ZMod.natCast_zmod_val _
    push_cast [h1, h2, h3]
    rw [map_mul, map_inv, Units.val_mul, mul_inv, Units.val_inv_eq_inv_val, inv_inv, mul_comm,
      sub_self]
  let q : (K' ≃ₐ[K] K') → ℤ := fun ρ ↦ (he_mod ρ).choose
  have hq : ∀ ρ, (e (τ⁻¹ * ρ) : ℤ) = (e ρ : ℤ) * ((χ τ).val.val : ℤ) + q ρ * (p : ℤ) := fun ρ ↦ by
    have h := (he_mod ρ).choose_spec; linarith
  refine ⟨∏ ρ : K' ≃ₐ[K] K', (ρ x) ^ q ρ, ?_⟩
  have hτP : τ (P x) = ∏ ρ : K' ≃ₐ[K] K', (ρ x) ^ e (τ⁻¹ * ρ) := by
    dsimp only [P]; rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    change τ (σ x ^ e σ) = (τ * σ) x ^ e (τ⁻¹ * (τ * σ))
    rw [inv_mul_cancel_left, AlgEquiv.mul_apply, map_pow]
  rw [hτP]; dsimp only [P]; rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  rw [← zpow_natCast (ρ x) (e (τ⁻¹ * ρ)), hq ρ, zpow_add₀ (by simpa using hx0), zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast, zpow_natCast]

/-- If `a` is not a `p`-th power and `gcd(k, p) = 1`, then `a ^ k * d ^ p` is not a `p`-th power. -/
theorem not_pow_eq_pow_mul_pow {F : Type*} [Field F] {p k : ℕ} (hp : p.Prime)
    (hk : Nat.Coprime k p) {a d : F} (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hno : ∀ z : F, z ^ p ≠ a) : ∀ z : F, z ^ p ≠ a ^ k * d ^ p := by
  have _ : Fact p.Prime := ⟨hp⟩; intro z hz
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦
    hp.not_dvd_one (hk.symm.dvd_of_dvd_mul_left (by
      rw [mul_one]; exact (ZMod.natCast_eq_zero_iff k p).mp h0))
  let r : ℕ := ((k : ZMod p)⁻¹).val
  have hkr : (k * r) % p = 1 % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
    simp [r, Nat.cast_mul, mul_inv_cancel₀ hk_ne])
  set q : ℕ := k * r / p
  have hdiv : k * r = 1 + p * q := by
    have := Nat.div_add_mod (k * r) p
    rw [hkr, Nat.mod_eq_of_lt hp.one_lt] at this; dsimp only [q]; omega
  refine hno ((z * d⁻¹) ^ r * (a ^ q)⁻¹) ?_
  have h1 : a ^ k = (z * d⁻¹) ^ p := by
    rw [mul_pow, inv_pow, hz, mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hd0), mul_one]
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r p, pow_mul, ← h1, ← pow_mul, hdiv,
    pow_add, pow_one, mul_comm q p, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0), mul_one]

end CoarseningAndCyclotomic

end PaperLib.ValuationSubring
