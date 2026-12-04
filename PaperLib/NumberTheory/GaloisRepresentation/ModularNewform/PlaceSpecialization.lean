/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GoodReductionModel

/-!
# Intrinsic Place and Divisor Specialization for Good-Reduction Models

Given a two-chart good-reduction model `M : GoodReductionAtlas V hFE hFE_bar` of an algebraic
function field `E / K` over a valued algebraically closed field `(K, V)`, this module constructs
the intrinsic place specialization map `M.specPlace : Place K E → Place (ResidueField V) E_bar`
and the effective divisor specialization homomorphism `M.divisorSpecHom`, under standard Lean
axioms:

1. **Chart-0 integral order (`chart0Set`)**: characterizes `A₀ = ⨁ V[x] · b_i` as the
   intersection of `holomorphyRing {Q | x ∈ Q.integers}` with `M.valRing`, proves `A₀ ⊆ R_Q`
   whenever `x ∈ R_Q`, proves `M.redMap` surjects `A₀` onto
   `B₀ = holomorphyRing {P | xBar ∈ P.integers}`, and shows `A₀ ∩ 𝔪_{W_E}` maps to `0` under
   composite evaluation at `Q`.
2. **Chart-0 existence and uniqueness (`existsUnique_specPlace_chart0`)**: uses Chevalley's
   valuation extension theorem and `exists_holomorphyRing_crt` to assign to every `Q` with
   `x ∈ R_Q` a unique place `P : Place (ResidueField V) E_bar` satisfying
   `placeEval hP (M.redMap z) = IsLocalRing.residue V (placeEval hQ z)` on `A₀`.
3. **Global place and divisor specialization (`specPlace`, `divisorSpecHom`)**: glues Chart 0 and
   Chart ∞ (`M.swap`), proves the exact chart characterization `M.specPlace_chart0_iff`, and
   constructs the effective homomorphism `M.divisorSpecHom`.

## References

* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* P. Roquette, *Zur Theorie der Konstantenreduktion algebraischer Mannigfaltigkeiten*,
  J. Reine Angew. Math. **200** (1958), 1–44.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3.
-/

public section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

namespace GoodReductionAtlas

variable {K E E_bar : Type*} [Field K] [IsAlgClosed K]
  [Field E] [Algebra K E] {V : ValuationSubring K}
  {hFE : IsFunctionField K E}
  [Field E_bar] [Algebra (ResidueField V) E_bar]
  {hFE_bar : IsFunctionField (ResidueField V) E_bar}
  (M : GoodReductionAtlas V hFE hFE_bar)

/-- The Chart-0 `V[x]`-order `A₀ = ⨁_{i : Fin n} V[x] · b_i` inside `E`. -/
@[expose]
def chart0Set : Set E :=
  {z : E | ∃ coeff : Fin M.n → V[X],
    z = ∑ i, Polynomial.aeval M.x ((coeff i).map V.subtype) * M.b i}

theorem chart0Set_subset_W_E {z : E} (hz : z ∈ M.chart0Set) : z ∈ M.valRing := by
  obtain ⟨coeff, rfl⟩ := hz
  exact sum_mem fun i _ ↦ mul_mem (M.aeval_V_mem (coeff i)) (M.b_mem i)

theorem chart0Set_eq_inter_W_E (z : E) :
    z ∈ M.chart0Set ↔ z ∈ holomorphyRing ({Q : Place K E | M.x ∈ Q.integers}) ∧ z ∈ M.valRing := by
  refine ⟨fun hz ↦ ⟨?_, M.chart0Set_subset_W_E hz⟩, fun ⟨hhol, hzW⟩ ↦ ?_⟩
  · obtain ⟨coeff, rfl⟩ := hz
    refine (holomorphyRing _).sum_mem fun i _ ↦ (holomorphyRing _).mul_mem ?_ ?_
    · rw [mem_holomorphyRing_iff]
      intro Q hQx
      have hsub : ((Polynomial.aeval M.x : K[X] →ₐ[K] E).range : Set E) ⊆ Q.integers := by
        rintro _ ⟨p, rfl⟩
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | monomial k a =>
          change Polynomial.aeval M.x (Polynomial.monomial k a) ∈ Q.integers
          rw [Polynomial.aeval_monomial]
          exact mul_mem (Q.algebraMap_mem_integers a) (pow_mem hQx k)
      exact hsub ⟨(coeff i).map V.subtype, rfl⟩
    · rw [mem_holomorphyRing_iff]
      intro Q hQx
      have hVx : (((Polynomial.aeval M.x).toRingHom.comp
          (Polynomial.mapRingHom V.subtype)).range : Set E) ⊆ Q.integers := by
        rintro _ ⟨p, rfl⟩
        change Polynomial.aeval M.x (p.map V.subtype) ∈ Q.integers
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
        | monomial k a =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
          exact mul_mem (Q.algebraMap_mem_integers a.1) (pow_mem hQx k)
      exact Q.mem_integers_of_isIntegral (fun r ↦ hVx r.2) (M.b_int i)
  · obtain ⟨coeff, hcoeff, -⟩ := M.b_basis_K0 z hhol
    have hrf : z = ∑ i, M.ratFuncEmb (algebraMap K[X] (RatFunc K) (coeff i)) * M.b i := by
      rw [hcoeff]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [M.ratFuncEmb_algebraMap_poly]
    have hmemG := (M.mem_W_E_iff_coords hrf).mp hzW
    have hcoeffV : ∀ i k, (coeff i).coeff k ∈ V := fun i ↦
      (polyGaussValuation_le_one_iff V (coeff i)).mp (by
        have h := (mem_ratFuncGaussValSubring_iff V _).mp (hmemG i)
        rwa [ratFuncGaussValuation_algebraMap_poly] at h)
    refine ⟨fun i ↦ ∑ k ∈ (coeff i).support, Polynomial.monomial k ⟨(coeff i).coeff k, hcoeffV i k⟩,
      ?_⟩
    rw [hcoeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ext k
    symm
    rw [Polynomial.coeff_map]
    change V.subtype ((Polynomial.lcoeff V k) _) = (coeff i).coeff k
    rw [map_sum]
    change V.subtype (∑ j ∈ (coeff i).support,
      (Polynomial.monomial j ⟨(coeff i).coeff j, hcoeffV i j⟩).coeff k) = _
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ (coeff i).support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
        Finsupp.single_eq_same]; rfl
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
        map_zero, Polynomial.notMem_support_iff.mp hk]

/-- When `M.x ∈ R_Q` (`placeCompositeValSubring V hQ`), every element of `M.chart0Set` lies in
`R_Q`. -/
theorem chart0Set_subset_composite {Q : Place K E} (hQ : Q.degree = 1)
    (hxQ : M.x ∈ placeCompositeValSubring V hQ) {z : E} (hz : z ∈ M.chart0Set) :
    z ∈ placeCompositeValSubring V hQ := by
  let RQ := placeCompositeValSubring V hQ
  have hVx : ∀ p : V[X], Polynomial.aeval M.x (p.map V.subtype) ∈ RQ := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
    | monomial k a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
      exact mul_mem ⟨Q.algebraMap_mem_integers a.1, by rw [placeEval_algebraMap]; exact a.2⟩
        (pow_mem hxQ k)
  have hbRQ : ∀ i, M.b i ∈ RQ := fun i ↦ by
    obtain ⟨p, hp_monic, hp_eval⟩ := M.b_int i
    have hcoeff : ∀ k, (p.coeff k : E) ∈ RQ := fun k ↦ by
      obtain ⟨q, hq⟩ := (p.coeff k).2
      rw [← hq]; exact hVx q
    let pR : RQ[X] := ∑ k ∈ p.support, Polynomial.monomial k ⟨(p.coeff k : E), hcoeff k⟩
    have hpR_map : pR.map RQ.subtype =
        p.map ((Polynomial.aeval M.x).toRingHom.comp
          (Polynomial.mapRingHom V.subtype)).range.subtype := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      change RQ.subtype ((Polynomial.lcoeff RQ k) _) = (p.coeff k : E)
      rw [map_sum]
      change RQ.subtype (∑ j ∈ p.support,
        (Polynomial.monomial j ⟨(p.coeff j : E), hcoeff j⟩).coeff k) = _
      simp only [Polynomial.coeff_monomial]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
          Finsupp.single_eq_same]; rfl
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
          map_zero, Polynomial.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
    have hpR_monic : pR.Monic := by
      have hdeg : pR.natDegree = p.natDegree := by
        have h1 := congrArg Polynomial.natDegree hpR_map
        rwa [Polynomial.natDegree_map_eq_of_injective RQ.subtype_injective,
          Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h1
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      apply Subtype.ext
      have h1 := congrArg (fun r : E[X] ↦ r.coeff p.natDegree) hpR_map
      rw [Polynomial.coeff_map, Polynomial.coeff_map] at h1
      change RQ.subtype (pR.coeff p.natDegree) = 1
      rw [h1]
      change (p.leadingCoeff : E) = 1
      rw [hp_monic.leadingCoeff]; rfl
    have hbi_int : IsIntegral RQ (M.b i) :=
      ⟨pR, hpR_monic, by
        change Polynomial.eval₂ RQ.subtype (M.b i) pR = 0
        rw [← Polynomial.eval_map, hpR_map, Polynomial.eval_map]
        exact hp_eval⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hbi_int
    exact hy ▸ y.2
  obtain ⟨coeff, rfl⟩ := hz
  exact sum_mem fun i _ ↦ mul_mem (hVx (coeff i)) (hbRQ i)

/-- Every reduced Chart-0 basis element `M.bBar i` is regular away from poles of `M.xBar`. -/
theorem bBar_mem_bar0 (i : Fin M.n) :
    M.bBar i ∈ holomorphyRing ({P : Place (ResidueField V) E_bar | M.xBar ∈ P.integers}) := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  obtain ⟨p, hp_monic, hp_eval⟩ := M.b_int i
  let A_Vx := ((Polynomial.aeval M.x).toRingHom.comp (Polynomial.mapRingHom V.subtype)).range
  have hVx_mem : ∀ r : A_Vx, (r : E) ∈ M.valRing := fun r ↦ by
    obtain ⟨q, hq⟩ := r.2
    rw [← hq]; exact M.aeval_V_mem q
  let κ_x := (Polynomial.aeval M.xBar : (ResidueField V)[X] →ₐ[ResidueField V] E_bar).range
  have hVx_bar : ∀ r : A_Vx, M.redMap ⟨(r : E), hVx_mem r⟩ ∈ κ_x := fun r ↦ by
    obtain ⟨q, hq⟩ := r.2
    have hsub : (⟨(r : E), hVx_mem r⟩ : M.valRing) =
        ⟨Polynomial.aeval M.x (q.map V.subtype), M.aeval_V_mem q⟩ := Subtype.ext hq.symm
    rw [hsub, M.redMap_aeval_V]
    exact ⟨q.map (IsLocalRing.residue V), rfl⟩
  let φ_Vx : A_Vx →+* κ_x :=
    { toFun := fun r ↦ ⟨M.redMap ⟨(r : E), hVx_mem r⟩, hVx_bar r⟩
      map_one' := Subtype.ext (map_one M.redMap)
      map_mul' := fun a b ↦ Subtype.ext (map_mul M.redMap ⟨a.1, hVx_mem a⟩ ⟨b.1, hVx_mem b⟩)
      map_zero' := Subtype.ext (map_zero M.redMap)
      map_add' := fun a b ↦ Subtype.ext (map_add M.redMap ⟨a.1, hVx_mem a⟩ ⟨b.1, hVx_mem b⟩) }
  let pBar : κ_x[X] := p.map φ_Vx
  have hpBar_monic : pBar.Monic := hp_monic.map φ_Vx
  have hpBar_eval : Polynomial.eval₂ κ_x.subtype (M.bBar i) pBar = 0 := by
    have hmem_eval : Polynomial.eval₂ A_Vx.subtype (M.b i) p ∈ M.valRing := by
      rw [Polynomial.eval₂_eq_sum]
      exact sum_mem fun k _ ↦ mul_mem (hVx_mem _) (pow_mem (M.b_mem i) k)
    have hred_eval : M.redMap ⟨Polynomial.eval₂ A_Vx.subtype (M.b i) p, hmem_eval⟩ = 0 := by
      have : (⟨Polynomial.eval₂ A_Vx.subtype (M.b i) p, hmem_eval⟩ : M.valRing) = 0 :=
        Subtype.ext hp_eval
      rw [this, map_zero]
    rw [← hred_eval]
    have hsum : (⟨Polynomial.eval₂ A_Vx.subtype (M.b i) p, hmem_eval⟩ : M.valRing) =
        ∑ k ∈ p.support, ⟨(p.coeff k : E), hVx_mem (p.coeff k)⟩ * ⟨M.b i, M.b_mem i⟩ ^ k := by
      apply Subtype.ext
      change Polynomial.eval₂ A_Vx.subtype (M.b i) p = M.valRing.subtype (∑ k ∈ p.support, _)
      rw [map_sum, Polynomial.eval₂_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow]; rfl
    rw [hsum, map_sum, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow]; rfl
  rw [mem_holomorphyRing_iff]
  intro P hPx
  have hκx_sub : (κ_x : Set E_bar) ⊆ P.integers := by
    rintro _ ⟨q, rfl⟩
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | monomial k a =>
      change Polynomial.aeval M.xBar (Polynomial.monomial k a) ∈ P.integers
      rw [Polynomial.aeval_monomial]
      exact mul_mem (P.algebraMap_mem_integers a) (pow_mem hPx k)
  exact P.mem_integers_of_isIntegral (fun r ↦ hκx_sub r.2) ⟨pBar, hpBar_monic, hpBar_eval⟩

theorem redMap_chart0_mem_bar0 {z : E} (hz : z ∈ M.chart0Set) :
    M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩ ∈
      holomorphyRing ({P : Place (ResidueField V) E_bar | M.xBar ∈ P.integers}) := by
  obtain ⟨coeff, rfl⟩ := hz
  have hsum : (⟨∑ i, Polynomial.aeval M.x ((coeff i).map V.subtype) * M.b i,
      M.chart0Set_subset_W_E ⟨coeff, rfl⟩⟩ : M.valRing) =
      ∑ i, ⟨Polynomial.aeval M.x ((coeff i).map V.subtype), M.aeval_V_mem (coeff i)⟩ *
        ⟨M.b i, M.b_mem i⟩ := by ext; simp
  rw [hsum, map_sum]
  refine (holomorphyRing _).sum_mem fun i _ ↦ ?_
  rw [map_mul, M.redMap_aeval_V]
  refine (holomorphyRing _).mul_mem ?_ (M.bBar_mem_bar0 i)
  rw [mem_holomorphyRing_iff]
  intro P hPx
  induction (coeff i).map (IsLocalRing.residue V) using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (P.algebraMap_mem_integers a) (pow_mem hPx k)

theorem redMap_chart0_surj {y : E_bar}
    (hy : y ∈ holomorphyRing ({P : Place (ResidueField V) E_bar | M.xBar ∈ P.integers})) :
    ∃ (z : E) (hz : z ∈ M.chart0Set), M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩ = y := by
  classical
  obtain ⟨coeff, hcoeff, -⟩ := M.b_basis_bar0 y hy
  have hlift : ∀ r : (ResidueField V)[X],
      ∃ p : V[X], p.map (IsLocalRing.residue V) = r := fun r ↦ by
    refine ⟨∑ k ∈ r.support,
        Polynomial.monomial k (IsLocalRing.residue_surjective (r.coeff k)).choose, ?_⟩
    ext k
    rw [Polynomial.coeff_map]
    change IsLocalRing.residue V ((Polynomial.lcoeff V k) _) = r.coeff k
    rw [map_sum]
    change IsLocalRing.residue V (∑ j ∈ r.support,
      (Polynomial.monomial j (IsLocalRing.residue_surjective (r.coeff j)).choose).coeff k) = _
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ r.support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
        Finsupp.single_eq_same]
      exact (IsLocalRing.residue_surjective (r.coeff k)).choose_spec
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
        map_zero, Polynomial.notMem_support_iff.mp hk]
  choose p hp using fun i ↦ hlift (coeff i)
  let z : E := ∑ i, Polynomial.aeval M.x ((p i).map V.subtype) * M.b i
  refine ⟨z, ⟨p, rfl⟩, ?_⟩
  have hsum : (⟨z, M.chart0Set_subset_W_E ⟨p, rfl⟩⟩ : M.valRing) =
      ∑ i, ⟨Polynomial.aeval M.x ((p i).map V.subtype), M.aeval_V_mem (p i)⟩ *
        ⟨M.b i, M.b_mem i⟩ := by ext; simp [z]
  rw [hsum, map_sum, hcoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, M.redMap_aeval_V, hp i]; rfl

theorem chart0_ker_eval {Q : Place K E} (hQ : Q.degree = 1)
    (hxQ : M.x ∈ placeCompositeValSubring V hQ) {z : E} (hz : z ∈ M.chart0Set)
    (hred0 : M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩ = 0) :
    IsLocalRing.residue V ⟨placeEval hQ ⟨z, (M.chart0Set_subset_composite hQ hxQ hz).1⟩,
      (M.chart0Set_subset_composite hQ hxQ hz).2⟩ = 0 := by
  obtain ⟨coeff, hcoeff⟩ := hz
  have hrf : z = ∑ i, M.ratFuncEmb (algebraMap K[X] (RatFunc K) ((coeff i).map V.subtype)) *
      M.b i := by
    rw [hcoeff]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [M.ratFuncEmb_algebraMap_poly]
  have hmaxW : (⟨z, M.chart0Set_subset_W_E ⟨coeff, hcoeff⟩⟩ : M.valRing) ∈
      IsLocalRing.maximalIdeal M.valRing := (M.redMap_eq_zero_iff _).mp hred0
  have hmaxG := (M.mem_maximalIdeal_W_E_iff_coords hrf).mp hmaxW
  have hcoeff_res0 : ∀ (i : Fin M.n) (k : ℕ), IsLocalRing.residue V ((coeff i).coeff k) = 0 := by
    intro i k
    obtain ⟨hi, hmax_i⟩ := hmaxG i
    by_contra hne
    have hv1 : polyGaussValuation V ((coeff i).map V.subtype) = 1 := by
      refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun j ↦ by
        rw [Polynomial.coeff_map]; exact ((coeff i).coeff j).2) ?_
      have hvk : V.valuation (((coeff i).map V.subtype).coeff k) = 1 := by
        rw [Polynomial.coeff_map]
        exact (V.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne)
      rw [← hvk]
      exact le_polyGaussValuation_coeff V ((coeff i).map V.subtype) k
    have hvalG : ratFuncGaussValuation V
        (algebraMap K[X] (RatFunc K) ((coeff i).map V.subtype)) = 1 := by
      rw [ratFuncGaussValuation_algebraMap_poly, hv1]
    have hnzG : algebraMap K[X] (RatFunc K) ((coeff i).map V.subtype) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvalG; exact zero_ne_one hvalG
    have hunit : IsUnit (⟨algebraMap K[X] (RatFunc K) ((coeff i).map V.subtype), hi⟩ :
        ratFuncGaussValSubring V) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap K[X] (RatFunc K) ((coeff i).map V.subtype))⁻¹, by
        rw [mem_ratFuncGaussValSubring_iff, map_inv₀, hvalG, inv_one]⟩,
        Subtype.ext (mul_inv_cancel₀ hnzG)⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax_i hunit
  let RQ := placeCompositeValSubring V hQ
  let evRQ : RQ →+* ResidueField V :=
    (IsLocalRing.residue V).comp
      { toFun := fun w : RQ ↦ ⟨placeEval hQ ⟨w.1, w.2.1⟩, w.2.2⟩
        map_one' := Subtype.ext (map_one (placeEval hQ))
        map_mul' := fun a b ↦ Subtype.ext (map_mul (placeEval hQ) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩)
        map_zero' := Subtype.ext (map_zero (placeEval hQ))
        map_add' := fun a b ↦ Subtype.ext (map_add (placeEval hQ) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) }
  change evRQ ⟨z, M.chart0Set_subset_composite hQ hxQ ⟨coeff, hcoeff⟩⟩ = 0
  have hVxRQ : ∀ p : V[X], Polynomial.aeval M.x (p.map V.subtype) ∈ RQ := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
    | monomial k a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
      exact mul_mem ⟨Q.algebraMap_mem_integers a.1, by rw [placeEval_algebraMap]; exact a.2⟩
        (pow_mem hxQ k)
  have hbRQ : ∀ i, M.b i ∈ RQ := fun i ↦ by
    have hmem : M.b i ∈ M.chart0Set :=
      ⟨fun j ↦ if j = i then 1 else 0, by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp⟩
    exact M.chart0Set_subset_composite hQ hxQ hmem
  have hsumRQ : (⟨z, M.chart0Set_subset_composite hQ hxQ ⟨coeff, hcoeff⟩⟩ : RQ) =
      ∑ i, ⟨Polynomial.aeval M.x ((coeff i).map V.subtype), hVxRQ (coeff i)⟩ *
        ⟨M.b i, hbRQ i⟩ := Subtype.ext (by
          change z = RQ.subtype (∑ i, _)
          rw [map_sum]; exact hcoeff)
  rw [hsumRQ, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul]
  have hpi0 : evRQ ⟨Polynomial.aeval M.x ((coeff i).map V.subtype), hVxRQ (coeff i)⟩ = 0 := by
    have hpi_sum : ∀ p : V[X], (∀ k, IsLocalRing.residue V (p.coeff k) = 0) →
        evRQ ⟨Polynomial.aeval M.x (p.map V.subtype), hVxRQ p⟩ = 0 := fun p hp ↦ by
      have h1 : (⟨Polynomial.aeval M.x (p.map V.subtype), hVxRQ p⟩ : RQ) =
          ∑ k ∈ p.support,
            ⟨algebraMap K E (p.coeff k).1,
              ⟨Q.algebraMap_mem_integers _, by rw [placeEval_algebraMap]; exact (p.coeff k).2⟩⟩ *
            ⟨M.x, hxQ⟩ ^ k := by
        apply Subtype.ext
        change Polynomial.aeval M.x (p.map V.subtype) = RQ.subtype (∑ k ∈ p.support, _)
        rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum,
          Polynomial.sum_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_pow]; rfl
      rw [h1, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_mul]
      have hc0 : evRQ ⟨algebraMap K E (p.coeff k).1,
          ⟨Q.algebraMap_mem_integers _,
            by rw [placeEval_algebraMap]; exact (p.coeff k).2⟩⟩ = 0 := by
        change IsLocalRing.residue V
          ⟨placeEval hQ ⟨algebraMap K E (p.coeff k).1, Q.algebraMap_mem_integers _⟩,
            by rw [placeEval_algebraMap]; exact (p.coeff k).2⟩ = 0
        have hsub : (⟨placeEval hQ ⟨algebraMap K E (p.coeff k).1,
            Q.algebraMap_mem_integers _⟩,
            by rw [placeEval_algebraMap]; exact (p.coeff k).2⟩ : V) = p.coeff k :=
          Subtype.ext (placeEval_algebraMap hQ (p.coeff k).1)
        rw [hsub, hp k]
      rw [hc0, zero_mul]
    exact hpi_sum (coeff i) (hcoeff_res0 i)
  rw [hpi0, zero_mul]

/-- Every place of `E_bar` over `ResidueField V` has degree 1 when `K` is algebraically closed. -/
theorem place_bar_degree_one (_ : GoodReductionAtlas V hFE hFE_bar)
    (P : Place (ResidueField V) E_bar) : P.degree = 1 := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  exact P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar

/-- **Chart-0 Place Specialization Existence and Uniqueness**: if `M.x ∈ R_Q`, there exists a
unique place `P : Place (ResidueField V) E_bar` with `M.xBar ∈ P.integers` such that
`placeEval hP (M.redMap z) = IsLocalRing.residue V (placeEval hQ z)` for all `z ∈ M.chart0Set`. -/
theorem existsUnique_specPlace_chart0 (Q : Place K E)
    (hxQ : M.x ∈ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)) :
    ∃! P : Place (ResidueField V) E_bar,
      ∃ hPx : M.xBar ∈ P.integers,
      ∀ (z : E) (hz : z ∈ M.chart0Set),
        placeEval (M.place_bar_degree_one P)
            ⟨M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩,
              coe_holomorphyRing_subset_integers hPx (M.redMap_chart0_mem_bar0 hz)⟩ =
          IsLocalRing.residue V
            ⟨placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
              ⟨z, (M.chart0Set_subset_composite _ hxQ hz).1⟩,
              (M.chart0Set_subset_composite _ hxQ hz).2⟩ := by
  classical
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  let B₀ := holomorphyRing ({P : Place (ResidueField V) E_bar | M.xBar ∈ P.integers})
  let RQ := placeCompositeValSubring V hQ
  let evRQ : RQ →+* ResidueField V :=
    (IsLocalRing.residue V).comp
      { toFun := fun w : RQ ↦ ⟨placeEval hQ ⟨w.1, w.2.1⟩, w.2.2⟩
        map_one' := Subtype.ext (map_one (placeEval hQ))
        map_mul' := fun a b ↦ Subtype.ext (map_mul (placeEval hQ) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩)
        map_zero' := Subtype.ext (map_zero (placeEval hQ))
        map_add' := fun a b ↦ Subtype.ext (map_add (placeEval hQ) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) }
  have hchart_add : ∀ {z₁ z₂ : E}, z₁ ∈ M.chart0Set → z₂ ∈ M.chart0Set → z₁ + z₂ ∈ M.chart0Set :=
    fun {z₁ z₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
      ⟨fun i ↦ c₁ i + c₂ i, by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.map_add, map_add, add_mul]⟩
  have hchart_neg : ∀ {z : E}, z ∈ M.chart0Set → -z ∈ M.chart0Set :=
    fun {z} ⟨c, hc⟩ ↦
      ⟨fun i ↦ -c i, by
        rw [hc, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.map_neg, map_neg, neg_mul]⟩
  have hchart_mul : ∀ {z₁ z₂ : E}, z₁ ∈ M.chart0Set → z₂ ∈ M.chart0Set → z₁ * z₂ ∈ M.chart0Set :=
    fun {z₁ z₂} h₁ h₂ ↦ by
      rw [M.chart0Set_eq_inter_W_E] at h₁ h₂ ⊢
      exact ⟨mul_mem h₁.1 h₂.1, mul_mem h₁.2 h₂.2⟩
  have hchart_one : (1 : E) ∈ M.chart0Set := by
    rw [M.chart0Set_eq_inter_W_E]; exact ⟨one_mem _, M.valRing.one_mem⟩
  have hwd : ∀ (z₁ z₂ : E) (h₁ : z₁ ∈ M.chart0Set) (h₂ : z₂ ∈ M.chart0Set),
      M.redMap ⟨z₁, M.chart0Set_subset_W_E h₁⟩ = M.redMap ⟨z₂, M.chart0Set_subset_W_E h₂⟩ →
      evRQ ⟨z₁, M.chart0Set_subset_composite hQ hxQ h₁⟩ =
        evRQ ⟨z₂, M.chart0Set_subset_composite hQ hxQ h₂⟩ := fun z₁ z₂ h₁ h₂ heq ↦ by
    have hsub_mem : z₁ - z₂ ∈ M.chart0Set := by
      rw [sub_eq_add_neg]; exact hchart_add h₁ (hchart_neg h₂)
    have hred0 : M.redMap ⟨z₁ - z₂, M.chart0Set_subset_W_E hsub_mem⟩ = 0 := by
      have : (⟨z₁ - z₂, M.chart0Set_subset_W_E hsub_mem⟩ : M.valRing) =
          ⟨z₁, M.chart0Set_subset_W_E h₁⟩ - ⟨z₂, M.chart0Set_subset_W_E h₂⟩ := rfl
      rw [this, map_sub, heq, sub_self]
    have h0 := M.chart0_ker_eval hQ hxQ hsub_mem hred0
    have hsubRQ : (⟨z₁ - z₂, M.chart0Set_subset_composite hQ hxQ hsub_mem⟩ : RQ) =
        ⟨z₁, M.chart0Set_subset_composite hQ hxQ h₁⟩ -
        ⟨z₂, M.chart0Set_subset_composite hQ hxQ h₂⟩ := rfl
    have h0' : evRQ (⟨z₁, M.chart0Set_subset_composite hQ hxQ h₁⟩ -
        ⟨z₂, M.chart0Set_subset_composite hQ hxQ h₂⟩) = 0 := by rwa [← hsubRQ]
    rw [map_sub, sub_eq_zero] at h0'
    exact h0'
  let ψB : B₀.toSubring →+* ResidueField V :=
    { toFun := fun y ↦
        let h := M.redMap_chart0_surj y.2
        evRQ ⟨h.choose, M.chart0Set_subset_composite hQ hxQ h.choose_spec.choose⟩
      map_one' := by
        let h := M.redMap_chart0_surj (1 : B₀.toSubring).2
        rw [hwd h.choose 1 h.choose_spec.choose hchart_one
          (h.choose_spec.choose_spec.trans (map_one M.redMap).symm)]
        exact map_one evRQ
      map_zero' := by
        let h := M.redMap_chart0_surj (0 : B₀.toSubring).2
        have h0 : (0 : E) ∈ M.chart0Set := ⟨0, by simp⟩
        rw [hwd h.choose 0 h.choose_spec.choose h0
          (h.choose_spec.choose_spec.trans (map_zero M.redMap).symm)]
        exact map_zero evRQ
      map_add' := fun y₁ y₂ ↦ by
        let h₁ := M.redMap_chart0_surj y₁.2
        let h₂ := M.redMap_chart0_surj y₂.2
        let h₁₂ := M.redMap_chart0_surj (y₁ + y₂).2
        have heq : M.redMap ⟨h₁₂.choose, M.chart0Set_subset_W_E h₁₂.choose_spec.choose⟩ =
            M.redMap ⟨h₁.choose + h₂.choose,
              M.chart0Set_subset_W_E (hchart_add h₁.choose_spec.choose h₂.choose_spec.choose)⟩ := by
          have hadd : (⟨h₁.choose + h₂.choose,
                M.chart0Set_subset_W_E (hchart_add h₁.choose_spec.choose h₂.choose_spec.choose)⟩ :
                M.valRing) =
              ⟨h₁.choose, M.chart0Set_subset_W_E h₁.choose_spec.choose⟩ +
              ⟨h₂.choose, M.chart0Set_subset_W_E h₂.choose_spec.choose⟩ := rfl
          rw [hadd, map_add, h₁.choose_spec.choose_spec, h₂.choose_spec.choose_spec,
            h₁₂.choose_spec.choose_spec]; rfl
        rw [hwd h₁₂.choose (h₁.choose + h₂.choose) h₁₂.choose_spec.choose
          (hchart_add h₁.choose_spec.choose h₂.choose_spec.choose) heq]
        exact map_add evRQ ⟨h₁.choose, _⟩ ⟨h₂.choose, _⟩
      map_mul' := fun y₁ y₂ ↦ by
        let h₁ := M.redMap_chart0_surj y₁.2
        let h₂ := M.redMap_chart0_surj y₂.2
        let h₁₂ := M.redMap_chart0_surj (y₁ * y₂).2
        have heq : M.redMap ⟨h₁₂.choose, M.chart0Set_subset_W_E h₁₂.choose_spec.choose⟩ =
            M.redMap ⟨h₁.choose * h₂.choose,
              M.chart0Set_subset_W_E (hchart_mul h₁.choose_spec.choose h₂.choose_spec.choose)⟩ := by
          have hmul : (⟨h₁.choose * h₂.choose,
                M.chart0Set_subset_W_E (hchart_mul h₁.choose_spec.choose h₂.choose_spec.choose)⟩ :
                M.valRing) =
              ⟨h₁.choose, M.chart0Set_subset_W_E h₁.choose_spec.choose⟩ *
              ⟨h₂.choose, M.chart0Set_subset_W_E h₂.choose_spec.choose⟩ := rfl
          rw [hmul, map_mul, h₁.choose_spec.choose_spec, h₂.choose_spec.choose_spec,
            h₁₂.choose_spec.choose_spec]; rfl
        rw [hwd h₁₂.choose (h₁.choose * h₂.choose) h₁₂.choose_spec.choose
          (hchart_mul h₁.choose_spec.choose h₂.choose_spec.choose) heq]
        exact map_mul evRQ ⟨h₁.choose, _⟩ ⟨h₂.choose, _⟩ }
  have hψB_red : ∀ (z : E) (hz : z ∈ M.chart0Set),
      ψB ⟨M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩, M.redMap_chart0_mem_bar0 hz⟩ =
        evRQ ⟨z, M.chart0Set_subset_composite hQ hxQ hz⟩ := fun z hz ↦ by
    let h := M.redMap_chart0_surj (M.redMap_chart0_mem_bar0 hz)
    exact hwd h.choose z h.choose_spec.choose hz h.choose_spec.choose_spec
  have hψB_alg : ∀ c : ResidueField V,
      ψB ⟨algebraMap (ResidueField V) E_bar c, B₀.algebraMap_mem c⟩ = c := fun c ↦ by
    obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective c
    have hv_mem : algebraMap K E v.1 ∈ M.chart0Set := by
      rw [M.chart0Set_eq_inter_W_E]
      exact ⟨(holomorphyRing _).algebraMap_mem v.1, mem_of_comap_eq M.comap_base v.2⟩
    have hEq : (⟨algebraMap (ResidueField V) E_bar (IsLocalRing.residue V v),
          B₀.algebraMap_mem _⟩ : B₀.toSubring) =
        ⟨M.redMap ⟨algebraMap K E v.1, M.chart0Set_subset_W_E hv_mem⟩,
          M.redMap_chart0_mem_bar0 hv_mem⟩ :=
      Subtype.ext (M.redMap_algebraMap v).symm
    rw [hEq, hψB_red _ hv_mem]
    change IsLocalRing.residue V ⟨placeEval hQ ⟨algebraMap K E v.1, _⟩, _⟩ = IsLocalRing.residue V v
    congr 1; exact Subtype.ext (placeEval_algebraMap hQ v.1)
  have hψB_surj : Function.Surjective ψB := fun c ↦
    ⟨⟨algebraMap (ResidueField V) E_bar c, B₀.algebraMap_mem c⟩, hψB_alg c⟩
  have hker_max : (RingHom.ker ψB).IsMaximal := RingHom.ker_isMaximal_of_surjective ψB hψB_surj
  obtain ⟨W_P, hBW, hker_non⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψB) hker_max.isPrime.ne_top
  have hκ_le : ∀ c : ResidueField V, algebraMap (ResidueField V) E_bar c ∈ W_P := fun c ↦
    hBW (B₀.algebraMap_mem c)
  have hxbar_B0 : M.xBar ∈ B₀ := by
    rw [mem_holomorphyRing_iff]; exact fun _ hP ↦ hP
  let β : ResidueField V := ψB ⟨M.xBar, hxbar_B0⟩
  let a₀ : B₀ := ⟨M.xBar, hxbar_B0⟩ - algebraMap (ResidueField V) B₀ β
  let a₀R : B₀.toSubring := ⟨a₀.1, a₀.2⟩
  have ha₀_ker : a₀R ∈ RingHom.ker ψB := by
    rw [RingHom.mem_ker]
    have hsub : a₀R = ⟨M.xBar, hxbar_B0⟩ -
        ⟨algebraMap (ResidueField V) E_bar β, B₀.algebraMap_mem β⟩ := Subtype.ext rfl
    rw [hsub, map_sub, hψB_alg β, sub_self]
  have ha₀_ne : (a₀ : E_bar) ≠ 0 := fun h0 ↦ by
    have hlin : Polynomial.aeval M.xBar (Polynomial.X - Polynomial.C β) = 0 := by
      simpa [a₀, map_sub] using h0
    exact Polynomial.X_sub_C_ne_zero β (M.aeval_x_bar_injective (hlin.trans (map_zero _).symm))
  have hWP_ne_top : W_P ≠ ⊤ := by
    intro htop
    have hnon : (a₀ : E_bar) ∈ W_P.nonunits := hker_non ⟨a₀R, ha₀_ker, rfl⟩
    rcases W_P.mem_nonunits_iff_or.mp hnon with h0 | hnot
    · exact ha₀_ne h0
    · exact hnot (by rw [htop]; trivial)
  let P : Place (ResidueField V) E_bar := Place.ofValuationSubring hFE_bar hκ_le hWP_ne_top
  have hP_x : M.xBar ∈ P.integers := by
    rw [Place.integers_ofValuationSubring]; exact hBW hxbar_B0
  have hP_eval : ∀ y : B₀,
      placeEval (M.place_bar_degree_one P)
        ⟨y.1, coe_holomorphyRing_subset_integers hP_x y.2⟩ = ψB ⟨y.1, y.2⟩ := fun y ↦ by
    rw [placeEval_eq_iff]
    let d : B₀.toSubring := ⟨y.1, y.2⟩ -
      ⟨algebraMap (ResidueField V) E_bar (ψB ⟨y.1, y.2⟩), B₀.algebraMap_mem _⟩
    have hd_ker : d ∈ RingHom.ker ψB := by
      rw [RingHom.mem_ker, map_sub, hψB_alg, sub_self]
    have hnon : (d : E_bar) ∈ W_P.nonunits := hker_non ⟨d, hd_ker, rfl⟩
    change P.valuation (d : E_bar) < 1
    rcases W_P.mem_nonunits_iff_or.mp hnon with h0 | hnot
    · rw [h0, map_zero]; exact zero_lt_one
    · have hv_le : P.valuation (d : E_bar) ≤ 1 := by
        rw [← Place.mem_integers_iff, Place.integers_ofValuationSubring]; exact hBW d.2
      refine lt_of_le_of_ne hv_le fun hv1 ↦ hnot ?_
      rw [← Place.integers_ofValuationSubring hFE_bar hκ_le hWP_ne_top, Place.mem_integers_iff,
        map_inv₀, hv1, inv_one]
  refine ⟨P, ⟨hP_x, fun z hz ↦ ?_⟩, fun P' ⟨hP'_x, hP'_eval⟩ ↦ ?_⟩
  · rw [hP_eval ⟨M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩, M.redMap_chart0_mem_bar0 hz⟩,
      hψB_red z hz]; rfl
  · -- Uniqueness via `exists_holomorphyRing_crt` on `B₀ ⧸ (a₀)`.
    by_contra hne
    have hP'_eq_ψ : ∀ y : B₀,
        placeEval (M.place_bar_degree_one P')
          ⟨y.1, coe_holomorphyRing_subset_integers hP'_x y.2⟩ = ψB ⟨y.1, y.2⟩ := fun y ↦ by
      obtain ⟨z, hz, hz_eq⟩ := M.redMap_chart0_surj y.2
      have hy_eq : y = ⟨M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩, M.redMap_chart0_mem_bar0 hz⟩ :=
        Subtype.ext hz_eq.symm
      rw [hy_eq, hψB_red z hz]
      exact hP'_eval z hz
    -- `B₀ ⧸ Ideal.span {a₀}` is spanned over `κ` by `{bBar i}` (hence finite-dimensional).
    have hfin_quot : FiniteDimensional (ResidueField V) (B₀ ⧸ Ideal.span ({a₀} : Set B₀)) := by
      let S_gen : Finset (B₀ ⧸ Ideal.span ({a₀} : Set B₀)) :=
        Finset.univ.image fun i : Fin M.n ↦
          Ideal.Quotient.mk (Ideal.span ({a₀} : Set B₀)) ⟨M.bBar i, M.bBar_mem_bar0 i⟩
      refine Module.Finite.of_fg_top
        (Submodule.fg_def.mpr ⟨(S_gen : Set _), S_gen.finite_toSet, ?_⟩)
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨coeff, hcoeff, -⟩ := M.b_basis_bar0 y.1 y.2
      have hmod : y - ∑ i : Fin M.n,
          algebraMap (ResidueField V) B₀ ((coeff i).eval β) * ⟨M.bBar i, M.bBar_mem_bar0 i⟩ ∈
          Ideal.span ({a₀} : Set B₀) := by
        rw [Ideal.mem_span_singleton]
        have hdvd : ∀ p : (ResidueField V)[X], ∃ q : (ResidueField V)[X],
            p - Polynomial.C (p.eval β) = (Polynomial.X - Polynomial.C β) * q := fun p ↦
          Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
        choose q hq using fun i ↦ hdvd (coeff i)
        have hq_mem : ∀ i, Polynomial.aeval M.xBar (q i) ∈ B₀ := fun i ↦ by
          rw [mem_holomorphyRing_iff]; intro P₁ hP₁
          induction q i using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
          | monomial k a =>
            rw [Polynomial.aeval_monomial]
            exact mul_mem (P₁.algebraMap_mem_integers a) (pow_mem hP₁ k)
        refine ⟨∑ i, ⟨Polynomial.aeval M.xBar (q i), hq_mem i⟩ * ⟨M.bBar i, M.bBar_mem_bar0 i⟩,
          Subtype.ext ?_⟩
        change y.1 - B₀.val (∑ i, _) = a₀.1 * B₀.val (∑ i, _)
        rw [map_sum, map_sum, Finset.mul_sum, hcoeff, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hqi := congrArg (Polynomial.aeval M.xBar) (hq i)
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hqi
        change Polynomial.aeval M.xBar (coeff i) * M.bBar i -
            algebraMap (ResidueField V) E_bar ((coeff i).eval β) * M.bBar i =
          (M.xBar - algebraMap (ResidueField V) E_bar β) *
            (Polynomial.aeval M.xBar (q i) * M.bBar i)
        rw [← sub_mul, hqi, mul_assoc]
      have h0 : Ideal.Quotient.mk (Ideal.span ({a₀} : Set B₀))
          (y - ∑ i : Fin M.n, algebraMap (ResidueField V) B₀ ((coeff i).eval β) *
            ⟨M.bBar i, M.bBar_mem_bar0 i⟩) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmod
      rw [map_sub, map_sum, sub_eq_zero] at h0
      rw [h0]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Algebra.smul_def]
      change (Ideal.Quotient.mkₐ (ResidueField V) (Ideal.span ({a₀} : Set B₀)))
          ((coeff i).eval β • ⟨M.bBar i, M.bBar_mem_bar0 i⟩) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ ((coeff i).eval β)
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    -- Find a pole `Q₀` of `M.xBar` (`Q₀ ∉ {P | M.xBar ∈ P.integers}`).
    have hex_pole : ∃ Q₀ : Place (ResidueField V) E_bar, M.xBar ∉ Q₀.integers := by
      by_contra hall; push Not at hall
      exact M.x_bar_transc (mem_algebraicClosure_iff.mp
        ((Place.mem_algebraicClosure_iff_forall_mem_integers hFE_bar).mpr hall))
    obtain ⟨Q₀, hQ₀⟩ := hex_pole
    let S_a : Finset (Place (ResidueField V) E_bar) :=
      ((Divisor.principal hFE_bar (Units.mk0 a₀.1 ha₀_ne)).support).filter fun P₁ ↦
        M.xBar ∈ P₁.integers ∧ 0 < P₁.ord a₀.1
    have hSa : ∀ P₁, P₁ ∈ S_a ↔ M.xBar ∈ P₁.integers ∧ 0 < P₁.ord a₀.1 := fun P₁ ↦ by
      simp only [S_a, Finset.mem_filter, Finsupp.mem_support_iff]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
      change (Divisor.principal hFE_bar (Units.mk0 a₀.1 ha₀_ne)).coeff P₁ ≠ 0
      rw [Divisor.coeff_principal]; exact h2.ne'
    have hP_in : P ∈ S_a := (hSa P).mpr ⟨hP_x, (P.valuation_lt_one_iff_ord_pos ha₀_ne).mp
      ((placeEval_eq_zero_iff _ _).mp (by rw [hP_eval a₀, RingHom.mem_ker.mp ha₀_ker]))⟩
    have hP'_in : P' ∈ S_a := (hSa P').mpr ⟨hP'_x, (P'.valuation_lt_one_iff_ord_pos ha₀_ne).mp
      ((placeEval_eq_zero_iff _ _).mp (by rw [hP'_eq_ψ a₀, RingHom.mem_ker.mp ha₀_ker]))⟩
    obtain ⟨r, hr1, hr0⟩ := exists_holomorphyRing_crt hFE_bar hQ₀ a₀ ha₀_ne S_a hSa P hP_in
    have h1 : ψB ⟨r.1, r.2⟩ = 1 := by rw [← hP_eval r]; exact hr1
    have h0 : ψB ⟨r.1, r.2⟩ = 0 := by rw [← hP'_eq_ψ r]; exact hr0 P' hP'_in hne
    exact one_ne_zero (h1.symm.trans h0)

/-- **Intrinsic Place Specialization `M.specPlace : Place K E → Place (ResidueField V) E_bar`**:
specializes `Q` using Chart 0 when `M.x ∈ R_Q`, and using Chart ∞ (`M.swap`) otherwise. -/
noncomputable def specPlace (Q : Place K E) : Place (ResidueField V) E_bar := by
  classical
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  exact if hx : M.x ∈ placeCompositeValSubring V hQ then
    (M.existsUnique_specPlace_chart0 Q hx).choose
  else
    (M.swap.existsUnique_specPlace_chart0 Q
      (((placeCompositeValSubring V hQ).mem_or_inv_mem M.x).resolve_left hx)).choose

theorem specPlace_chart0_mem_integers {Q : Place K E}
    (hx : M.x ∈ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)) :
    M.xBar ∈ (M.specPlace Q).integers := by
  classical
  dsimp only [specPlace]; simp only [hx, ↓reduceDIte]
  exact (M.existsUnique_specPlace_chart0 Q hx).choose_spec.1.1

theorem specPlace_chart0_eval {Q : Place K E}
    (hx : M.x ∈ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE))
    {z : E} (hz : z ∈ M.chart0Set) :
    placeEval (M.place_bar_degree_one (M.specPlace Q))
        ⟨M.redMap ⟨z, M.chart0Set_subset_W_E hz⟩,
          coe_holomorphyRing_subset_integers (M.specPlace_chart0_mem_integers hx)
            (M.redMap_chart0_mem_bar0 hz)⟩ =
      IsLocalRing.residue V
        ⟨placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨z, (M.chart0Set_subset_composite _ hx hz).1⟩,
          (M.chart0Set_subset_composite _ hx hz).2⟩ := by
  classical
  have hdef : M.specPlace Q = (M.existsUnique_specPlace_chart0 Q hx).choose := by
    dsimp only [specPlace]; simp only [hx, ↓reduceDIte]
  have hsp := (M.existsUnique_specPlace_chart0 Q hx).choose_spec.1.2 z hz
  generalize_proofs hp1 hp2 hp3 hp4
  revert hp1 hp2 hp3 hp4
  rw [hdef]
  intros
  exact hsp

theorem specPlace_chartInf_notMem_integers {Q : Place K E}
    (hx : M.x ∉ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)) :
    M.xBar ∉ (M.specPlace Q).integers := by
  classical
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  have hxinv : M.x⁻¹ ∈ placeCompositeValSubring V hQ :=
    ((placeCompositeValSubring V hQ).mem_or_inv_mem M.x).resolve_left hx
  have hdef : M.specPlace Q = (M.swap.existsUnique_specPlace_chart0 Q hxinv).choose := by
    dsimp only [specPlace]; simp only [hx, ↓reduceDIte]
  have hxinv_chart : M.x⁻¹ ∈ M.swap.chart0Set := by
    rw [M.swap.chart0Set_eq_inter_W_E]
    exact ⟨mem_holomorphyRing_iff.mpr fun _ hP ↦ hP, M.x_inv_mem⟩
  have hres0 : IsLocalRing.residue V
      ⟨placeEval hQ ⟨M.x⁻¹, hxinv.1⟩, hxinv.2⟩ = 0 := by
    by_contra hne
    have hunitV : IsUnit (⟨placeEval hQ ⟨M.x⁻¹, hxinv.1⟩, hxinv.2⟩ : V) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
    have hne0 : placeEval hQ ⟨M.x⁻¹, hxinv.1⟩ ≠ 0 := fun h0 ↦
      hunitV.ne_zero (Subtype.ext h0)
    have hval1 : Q.valuation M.x⁻¹ = 1 :=
      le_antisymm ((Place.mem_integers_iff Q).mp hxinv.1)
        (le_of_not_gt fun hlt ↦ hne0 ((placeEval_eq_zero_iff hQ ⟨M.x⁻¹, hxinv.1⟩).mpr hlt))
    have hx_int : M.x ∈ Q.integers := by
      rw [Place.mem_integers_iff]
      have h1 := congrArg Inv.inv hval1
      rw [← map_inv₀, inv_inv, inv_one] at h1
      exact h1.le
    obtain ⟨uV, huV⟩ := hunitV
    have hev_x : placeEval hQ ⟨M.x, hx_int⟩ = (uV⁻¹ : Vˣ).1.1 := by
      apply mul_left_cancel₀ hne0
      have hmul : (⟨M.x⁻¹, hxinv.1⟩ : Q.integers) * ⟨M.x, hx_int⟩ = 1 :=
        Subtype.ext (inv_mul_cancel₀ M.x_ne_zero)
      rw [← map_mul, hmul, map_one]
      have hmulV := congrArg Subtype.val uV.mul_inv
      simpa [huV] using hmulV.symm
    exact hx ⟨hx_int, hev_x ▸ (uV⁻¹ : Vˣ).1.2⟩
  have hsp := (M.swap.existsUnique_specPlace_chart0 Q hxinv).choose_spec.1.2 M.x⁻¹ hxinv_chart
  have hval_lt : (M.specPlace Q).valuation M.xBar⁻¹ < 1 := by
    rw [hdef]
    let P_inf := (M.swap.existsUnique_specPlace_chart0 Q hxinv).choose
    have hP_xinv : M.xBar⁻¹ ∈ P_inf.integers :=
      (M.swap.existsUnique_specPlace_chart0 Q hxinv).choose_spec.1.1
    have hred_inv : M.swap.redMap ⟨M.x⁻¹, M.swap.chart0Set_subset_W_E hxinv_chart⟩ = M.xBar⁻¹ :=
      M.redMap_x_inv
    have hsub : (⟨M.swap.redMap ⟨M.x⁻¹, M.swap.chart0Set_subset_W_E hxinv_chart⟩,
        coe_holomorphyRing_subset_integers hP_xinv (M.swap.redMap_chart0_mem_bar0 hxinv_chart)⟩ :
        P_inf.integers) = ⟨M.xBar⁻¹, hP_xinv⟩ := Subtype.ext hred_inv
    have hev0 : placeEval (M.place_bar_degree_one P_inf) ⟨M.xBar⁻¹, hP_xinv⟩ = 0 := by
      rw [← hsub]; exact hsp.trans hres0
    exact (placeEval_eq_zero_iff (M.place_bar_degree_one P_inf) ⟨M.xBar⁻¹, hP_xinv⟩).mp hev0
  intro hmem
  have h1 : (M.specPlace Q).valuation (M.xBar * M.xBar⁻¹) < 1 := by
    rw [map_mul]
    have hle : (M.specPlace Q).valuation M.xBar ≤ 1 := (Place.mem_integers_iff _).mp hmem
    exact (mul_le_mul_of_nonneg_right hle zero_le).trans_lt (by simpa using hval_lt)
  rw [mul_inv_cancel₀ M.x_bar_ne_zero, map_one] at h1
  exact lt_irrefl 1 h1

/-- Chart-0 domain exact characterization: `M.xBar ∈ (M.specPlace Q).integers` iff `M.x ∈ R_Q`. -/
theorem specPlace_chart0_iff (Q : Place K E) :
    M.xBar ∈ (M.specPlace Q).integers ↔
      M.x ∈ placeCompositeValSubring V (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) :=
  ⟨fun h ↦ by
    by_contra hnot
    exact M.specPlace_chartInf_notMem_integers hnot h,
   fun h ↦ M.specPlace_chart0_mem_integers h⟩

/-- Chart symmetry of `specPlace` away from Chart 0: if `M.x ∉ R_Q`, then
`M.swap.specPlace Q = M.specPlace Q`. -/
theorem specPlace_swap_of_notMem {Q : Place K E}
    (hx : M.x ∉ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)) :
    M.swap.specPlace Q = M.specPlace Q := by
  classical
  let hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  have hxinv : M.x⁻¹ ∈ placeCompositeValSubring V hQ :=
    ((placeCompositeValSubring V hQ).mem_or_inv_mem M.x).resolve_left hx
  dsimp only [specPlace]
  simp only [hx, ↓reduceDIte]
  change (if h : M.x⁻¹ ∈ placeCompositeValSubring V hQ then _ else _) = _
  simp only [hxinv, ↓reduceDIte]

/-- **Good-Reduction Divisor Specialization Homomorphism**: pushes Weil divisors forward along
`M.specPlace : Place K E → Place (ResidueField V) E_bar`. -/
@[expose]
noncomputable def divisorSpecHom : Divisor K E →+ Divisor (ResidueField V) E_bar :=
  Finsupp.mapDomain.addMonoidHom M.specPlace

@[simp]
theorem divisorSpecHom_ofPoint (Q : Place K E) :
    M.divisorSpecHom (WeilDivisor.ofPoint Q) = WeilDivisor.ofPoint (M.specPlace Q) := by
  rw [← one_zsmul (WeilDivisor.ofPoint Q), ← WeilDivisor.single_eq_zsmul_ofPoint,
    ← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint]
  exact Finsupp.mapDomain_single

/-- `M.divisorSpecHom` preserves effective divisors (`0 ≤ C → 0 ≤ M.divisorSpecHom C`). -/
theorem divisorSpecHom_nonneg {C : Divisor K E} (hC : 0 ≤ C) :
    0 ≤ M.divisorSpecHom C := by
  classical
  intro P
  change (0 : ℤ) ≤ (Finsupp.mapDomain M.specPlace C) P
  rw [Finsupp.mapDomain_apply]
  refine Finsupp.sum_nonneg fun Q _ ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hC Q
  · exact le_rfl

end GoodReductionAtlas

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
