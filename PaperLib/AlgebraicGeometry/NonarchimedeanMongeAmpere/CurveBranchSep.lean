module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchCover
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# Branch Separation on Projective Curve Models

Proves:
1. `exists_integral_separating_pair`: given a top-dimensional special-fiber point `η` and two
   distinct Berkovich points `p ≠ q` reducing to `η`, produces a finite birational cover
   `π : 𝒳' ⟶ 𝒳` preserving `isAmple` and separating the reduction centers of `p` and `q`.
2. `exists_branchSeparated_projectiveModel`: well-founded induction separating all branches over
   `topSpecialFiberPoints`.
3. `evalNorm_const_on_punctured_component`: for any `u ∈ K(X)ˣ` and `η ∈ topSpecialFiberPoints`,
   `q ↦ X.evalNorm K ... u q` is constant on `red⁻¹(V_η \ finite)`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchCover AlgebraicGeometry.CurveDegree
open scoped Cardinal

namespace AlgebraicGeometry.CurveBranchSep

section SeminormValuationSubring

private lemma seminorm_div_of_field {L : Type*} [Field L] (v : MulRingSeminorm L) (a b : L) :
    v (a / b) = v a / v b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hvb0 : v b ≠ 0 := fun h ↦ by
      have h1 : v 1 = 0 := by
        rw [← mul_inv_cancel₀ hb, map_mul, h, zero_mul]
      exact one_ne_zero ((map_one v).symm.trans h1)
    rw [eq_div_iff hvb0, ← map_mul, div_mul_cancel₀ a hb]

/-- The valuation subring `{z : L | v z ≤ 1}` associated to a non-trivial ultrametric
multiplicative seminorm `v` on a field `L`. -/
def valuationSubringOfSeminorm {L : Type*} [Field L] (v : MulRingSeminorm L)
    (hv : v.IsUltrametric) : ValuationSubring L where
  carrier := {z : L | v z ≤ 1}
  mul_mem' {a b} ha hb := by
    change v a ≤ 1 at ha
    change v b ≤ 1 at hb
    change v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ha (apply_nonneg v b)).trans (by simpa using hb)
  one_mem' := by change v 1 ≤ 1; rw [map_one]
  add_mem' {a b} ha hb := by
    change v (a + b) ≤ 1
    exact (hv a b).trans (max_le ha hb)
  zero_mem' := by change v 0 ≤ 1; rw [map_zero]; exact zero_le_one
  neg_mem' {a} ha := by
    change v (-a) ≤ 1
    rwa [map_neg_eq_map]
  mem_or_inv_mem' a := by
    change v a ≤ 1 ∨ v a⁻¹ ≤ 1
    by_cases ha : a = 0
    · left; subst ha; simp
    · by_cases h1 : v a ≤ 1
      · exact Or.inl h1
      · right
        have hgt : 1 < v a := lt_of_not_ge h1
        have hinv : v a⁻¹ = (v a)⁻¹ := by
          rw [inv_eq_one_div, seminorm_div_of_field, map_one, one_div]
        rw [hinv]
        exact inv_le_one_of_one_le₀ hgt.le

private lemma mem_valuationSubringOfSeminorm_iff {L : Type*} [Field L]
    (v : MulRingSeminorm L) (hv : v.IsUltrametric) (z : L) :
    z ∈ valuationSubringOfSeminorm v hv ↔ v z ≤ 1 := Iff.rfl

private lemma lt_one_of_mem_nonunits_valuationSubringOfSeminorm {L : Type*} [Field L]
    (v : MulRingSeminorm L) (hv : v.IsUltrametric) {z : L}
    (hz : z ∈ (valuationSubringOfSeminorm v hv).nonunits) :
    v z < 1 := by
  let V := valuationSubringOfSeminorm v hv
  have hz_lt : V.valuation z < 1 := (V.mem_nonunits_iff).mp hz
  have hz_mem : v z ≤ 1 := (V.valuation_le_one_iff z).mp hz_lt.le
  by_cases hz0 : z = 0
  · subst hz0; simp
  · refine lt_of_le_of_ne hz_mem fun heq ↦ ?_
    have hinv_mem : z⁻¹ ∈ V := by
      rw [mem_valuationSubringOfSeminorm_iff, inv_eq_one_div, seminorm_div_of_field,
        map_one, heq, div_one]
    have hinv_val : V.valuation z⁻¹ ≤ 1 := (V.valuation_le_one_iff z⁻¹).mpr hinv_mem
    have h1 : V.valuation z * V.valuation z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
    have hne0 : V.valuation z⁻¹ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hpos : 0 < V.valuation z⁻¹ := zero_lt_iff.mpr hne0
    have hle1 : V.valuation z * V.valuation z⁻¹ < 1 * V.valuation z⁻¹ :=
      mul_lt_mul_of_pos_right hz_lt hpos
    rw [one_mul, h1] at hle1
    exact not_lt_of_ge hinv_val hle1

private lemma eq_one_of_valuation_eq_one_valuationSubringOfSeminorm {L : Type*} [Field L]
    (v : MulRingSeminorm L) (hv : v.IsUltrametric) {z : L}
    (hz : (valuationSubringOfSeminorm v hv).valuation z = 1) :
    v z = 1 := by
  let V := valuationSubringOfSeminorm v hv
  have hz0 : z ≠ 0 := by
    intro h0; subst h0; simp at hz
  have hmem : v z ≤ 1 := (V.valuation_le_one_iff z).mp hz.le
  have hinv_val : V.valuation z⁻¹ = 1 := by
    rw [map_inv₀, hz, inv_one]
  have hinv_mem : v z⁻¹ ≤ 1 := (V.valuation_le_one_iff z⁻¹).mp hinv_val.le
  have hinv_eq : v z⁻¹ = (v z)⁻¹ := by
    rw [inv_eq_one_div, seminorm_div_of_field, map_one, one_div]
  have hmul : v z * v z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  nlinarith [apply_nonneg v z, apply_nonneg v z⁻¹]

/-- If two ultrametric multiplicative seminorms on `L / K` extending `‖·‖` determine the same
valuation subring of `L` (and `K` is nontrivially valued), then they are equal. -/
theorem eq_seminorm_of_valuationSubring_eq {K L : Type*} [NontriviallyNormedField K]
    [Field L] [Algebra K L] (v₁ v₂ : MulRingSeminorm L)
    (hv₁ : v₁.IsUltrametric) (hv₂ : v₂.IsUltrametric)
    (h1_ext : ∀ c : K, v₁ (algebraMap K L c) = ‖c‖)
    (h2_ext : ∀ c : K, v₂ (algebraMap K L c) = ‖c‖)
    (hV : valuationSubringOfSeminorm v₁ hv₁ = valuationSubringOfSeminorm v₂ hv₂) :
    v₁ = v₂ := by
  obtain ⟨c₀, hc₀⟩ := NormedField.exists_one_lt_norm K
  have hc₀_pos : 0 < ‖c₀‖ := zero_lt_one.trans hc₀
  have hlogc_pos : 0 < Real.log ‖c₀‖ := Real.log_pos hc₀
  have hle_iff : ∀ z : L, v₁ z ≤ 1 ↔ v₂ z ≤ 1 := fun z ↦ by
    have := SetLike.ext_iff.mp hV z
    exact this
  have hlt_iff : ∀ z : L, v₁ z < 1 ↔ v₂ z < 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp
    · have hinv : ∀ (v : MulRingSeminorm L), v z < 1 ↔ ¬ v z⁻¹ ≤ 1 := fun v ↦ by
        have hvp : 0 < v z := by
          by_contra hle
          have hz0 : v z = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg v z)
          have h1 : v 1 = 0 := by rw [← mul_inv_cancel₀ hz, map_mul, hz0, zero_mul]
          exact one_ne_zero ((map_one v).symm.trans h1)
        rw [inv_eq_one_div, seminorm_div_of_field, map_one, one_div, inv_le_one_iff₀]
        constructor
        · intro hlt
          rintro (hle | h1)
          · have hvp' : 0 < v z := hvp; linarith
          · exact hlt.not_ge h1
        · intro hnot
          by_contra hge
          exact hnot (Or.inr (not_lt.mp hge))
      rw [hinv v₁, hinv v₂, not_iff_not]
      exact hle_iff z⁻¹
  have hrat : ∀ (z : L) (m : ℤ) (n : ℕ), 0 < n →
      (v₁ z < ‖c₀‖ ^ ((m : ℝ) / n) ↔ v₂ z < ‖c₀‖ ^ ((m : ℝ) / n)) := by
    intro z m n hn
    have hnorm_m : ∀ (v : MulRingSeminorm L) (hv_ext : ∀ c : K, v (algebraMap K L c) = ‖c‖),
        v (algebraMap K L c₀ ^ m) = ‖c₀‖ ^ m := fun v hv_ext ↦ by
      rw [map_zpow₀, hv_ext]
    have hiff : ∀ (v : MulRingSeminorm L) (hv_ext : ∀ c : K, v (algebraMap K L c) = ‖c‖),
        v z < ‖c₀‖ ^ ((m : ℝ) / n) ↔ v (z ^ n / algebraMap K L c₀ ^ m) < 1 := by
      intro v hv_ext
      rw [seminorm_div_of_field, map_pow, hnorm_m v hv_ext,
        div_lt_one (zpow_pos hc₀_pos m)]
      have hl : (v z) ^ (n : ℝ) < (‖c₀‖ ^ ((m : ℝ) / n)) ^ (n : ℝ) ↔
          v z < ‖c₀‖ ^ ((m : ℝ) / n) :=
        Real.rpow_lt_rpow_iff (apply_nonneg v z)
          (Real.rpow_pos_of_pos hc₀_pos _).le (Nat.cast_pos.mpr hn)
      have hr : (‖c₀‖ ^ ((m : ℝ) / n)) ^ (n : ℝ) = ‖c₀‖ ^ m := by
        rw [← Real.rpow_mul hc₀_pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
          Real.rpow_intCast]
      rw [← hl, Real.rpow_natCast, hr]
    rw [hiff v₁ h1_ext, hiff v₂ h2_ext, hlt_iff]
  ext z
  by_cases hz : z = 0
  · subst hz; simp
  have hv_pos : ∀ (v : MulRingSeminorm L), 0 < v z := fun v ↦ by
    by_contra hle
    have hz0 : v z = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg v z)
    have h1 : v 1 = 0 := by rw [← mul_inv_cancel₀ hz, map_mul, hz0, zero_mul]
    exact one_ne_zero ((map_one v).symm.trans h1)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have h2lt1 : v₂ z < v₁ z := not_le.mp hlt
    have hlog_lt :
        Real.log (v₂ z) / Real.log ‖c₀‖ < Real.log (v₁ z) / Real.log ‖c₀‖ :=
      div_lt_div_of_pos_right (Real.log_lt_log (hv_pos v₂) h2lt1) hlogc_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlog_lt
    have hq_eq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
    have hv₂_lt : v₂ z < ‖c₀‖ ^ ((q.num : ℝ) / q.den) := by
      rw [← hq_eq, ← Real.log_lt_log_iff (hv_pos v₂) (Real.rpow_pos_of_pos hc₀_pos _),
        Real.log_rpow hc₀_pos]
      exact (div_lt_iff₀ hlogc_pos).mp hq1
    have hv₁_gt : ‖c₀‖ ^ ((q.num : ℝ) / q.den) < v₁ z := by
      rw [← hq_eq, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hc₀_pos _) (hv_pos v₁),
        Real.log_rpow hc₀_pos]
      exact (lt_div_iff₀ hlogc_pos).mp hq2
    exact hv₁_gt.not_ge ((hrat z q.num q.den q.pos).mpr hv₂_lt).le
  · by_contra hlt
    have h1lt2 : v₁ z < v₂ z := not_le.mp hlt
    have hlog_lt :
        Real.log (v₁ z) / Real.log ‖c₀‖ < Real.log (v₂ z) / Real.log ‖c₀‖ :=
      div_lt_div_of_pos_right (Real.log_lt_log (hv_pos v₁) h1lt2) hlogc_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlog_lt
    have hq_eq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
    have hv₁_lt : v₁ z < ‖c₀‖ ^ ((q.num : ℝ) / q.den) := by
      rw [← hq_eq, ← Real.log_lt_log_iff (hv_pos v₁) (Real.rpow_pos_of_pos hc₀_pos _),
        Real.log_rpow hc₀_pos]
      exact (div_lt_iff₀ hlogc_pos).mp hq1
    have hv₂_gt : ‖c₀‖ ^ ((q.num : ℝ) / q.den) < v₂ z := by
      rw [← hq_eq, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hc₀_pos _) (hv_pos v₂),
        Real.log_rpow hc₀_pos]
      exact (lt_div_iff₀ hlogc_pos).mp hq2
    exact hv₂_gt.not_ge ((hrat z q.num q.den q.pos).mp hv₁_lt).le

end SeminormValuationSubring

section IntegralSeparation

lemma isIntegral_of_isIntegral_subring_range {B L : Type*} [CommRing B] [Field L]
    (iB : B →+* L) {S : Subring L} (hS : S ≤ iB.range)
    {u : L} (hu : _root_.IsIntegral S u) :
    let _ : Algebra B L := iB.toAlgebra
    _root_.IsIntegral B u := by
  let _ : Algebra B L := iB.toAlgebra
  obtain ⟨P, hP_monic, hP_eval⟩ := hu
  let n := P.natDegree
  choose b hb using fun i : Fin n ↦ hS (P.coeff i.1).2
  let Q : Polynomial B :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)
  refine ⟨Q, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_
    calc (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (b i)).degree + (Polynomial.X ^ (i : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
      _ < n := by simp
  · have hQ_eval : Polynomial.eval₂ iB u Q = Polynomial.aeval u P := by
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
      change u ^ n + Polynomial.eval₂RingHom iB u
          (∑ i : Fin n, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)) = _
      rw [map_sum]
      have hsumQ : ∑ i : Fin n, (Polynomial.eval₂RingHom iB u)
            (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)) =
          ∑ i : Fin n, (P.coeff i.1 : L) * u ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change Polynomial.eval₂ iB u (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)) = _
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hb i]
      rw [hsumQ, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rw [Finset.sum_range_succ, P.coeff_natDegree, hP_monic.leadingCoeff, map_one, one_mul,
        add_comm, Finset.sum_fin_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      split_ifs with hk'
      · rfl
      · exact absurd hk hk'
    change Polynomial.eval₂ iB u Q = 0
    rw [hQ_eval, Polynomial.aeval_def]
    exact hP_eval

lemma baseRingToFunctionField_model_compat' {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (c : NormedField.valuationSubring K) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    j.functionFieldMap (algebraMap (NormedField.valuationSubring K) 𝒳.functionField c) =
      algebraMap K X.functionField (c : K) := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap (NormedField.valuationSubring K) 𝒳.functionField) ≫ j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp
          (NormedField.valuationSubring K).subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
      ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

/-- Given a top-dimensional special-fiber point `η ∈ topSpecialFiberPoints K 𝒳` and two
distinct Berkovich points `p ≠ q` reducing to `η`, there exists a finite birational projective
cover `π : 𝒳' ⟶ 𝒳` (preserving `isAmple`) that separates the reduction centers of `p` and `q`. -/
theorem exists_integral_separating_pair {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsRegular X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    {p q : X.BerkovichAnalytification K} (hpq : p ≠ q)
    (hp : reductionCenter h𝒳 p = η) (hq : reductionCenter h𝒳 q = η) :
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (π : 𝒳' ⟶ 𝒳) (_ : IsDominant π) (j' : X ⟶ 𝒳')
      (h𝒳' : IsProperFlatModelOver K X 𝒳' j') (A' : InvertibleSheaf 𝒳'),
      IsFinite π ∧ IsIso π.functionFieldMap ∧
      π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π = j ∧ (LineBundleClass.mk A').IsAmple ∧
      reductionCenter h𝒳' p ≠ reductionCenter h𝒳' q := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  obtain ⟨hη_sp, htr_one⟩ := hη
  let _ : Algebra κ (𝒳.residueField η) := (specialFiberResidueFieldHom K 𝒳 hη_sp).toAlgebra
  have htr : Algebra.trdeg κ (𝒳.residueField η) = (X.varietyDim K : Cardinal) := by
    rw [htr_one, hdim, Nat.cast_one]
  let d := X.varietyDim K
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒳.residueField η)
  have hcard_s : #s = (d : Cardinal) := hs.cardinalMk_eq_trdeg.trans htr
  have hfin_s : Finite s :=
    Cardinal.lt_aleph0_iff_finite.mp (hcard_s.trans_lt (Cardinal.natCast_lt_aleph0))
  let _ : Fintype s := Fintype.ofFinite s
  have hfc : Fintype.card s = d := by
    rw [← Nat.cast_inj (R := Cardinal), ← Cardinal.mk_fintype, hcard_s]
  let e_s : Fin d ≃ s := (Fintype.equivFinOfCardEq hfc).symm
  let y : Fin d → 𝒳.residueField η := fun i ↦ (e_s i).1
  have hy_ind : AlgebraicIndependent κ y := hs.1.comp e_s e_s.injective
  choose t_stalk ht_stalk using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (y i)
  let iB : 𝒳.presheaf.stalk η →+* X.functionField :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk η) 𝒳.functionField)
  have hiB : Function.Injective iB :=
    j.functionFieldMap.hom.injective.comp
      (IsFractionRing.injective (𝒳.presheaf.stalk η) 𝒳.functionField)
  have hL : ∀ c : R, iB (algebraMap R (𝒳.presheaf.stalk η) c) =
      algebraMap K X.functionField (c : K) := fun c ↦ by
    change j.functionFieldMap (algebraMap (𝒳.presheaf.stalk η) 𝒳.functionField
      (algebraMap R (𝒳.presheaf.stalk η) c)) = _
    rw [← IsScalarTower.algebraMap_apply R (𝒳.presheaf.stalk η) 𝒳.functionField c]
    exact baseRingToFunctionField_model_compat' h𝒳 c
  have hF : ∀ c : R, (𝒳.residue η).hom (algebraMap R (𝒳.presheaf.stalk η) c) =
      algebraMap κ (𝒳.residueField η) (IsLocalRing.residue R c) := fun c ↦ by
    change (𝒳.residue η).hom (algebraMap R (𝒳.presheaf.stalk η) c) =
      specialFiberResidueFieldHom K 𝒳 hη_sp (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]; rfl
  let t : Fin d → X.functionField := iB ∘ t_stalk
  have ht_ind : AlgebraicIndependent K t :=
    algebraicIndependent_lift_of_valuationSubring R iB hiB
      (algebraMap R (𝒳.presheaf.stalk η)) hL (𝒳.residue η).hom hF
      (by convert hy_ind using 1; ext i; exact ht_stalk i)
  have ht_tb : IsTranscendenceBasis K t :=
    ht_ind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by
      rw [← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := X)]; simp [d])
  let F₀ : IntermediateField K X.functionField := IntermediateField.adjoin K (Set.range t)
  have halg_F₀ : Algebra.IsAlgebraic F₀ X.functionField := ht_tb.isAlgebraic_field
  have htr_congr : ∀ {ξ : 𝒳} (h : ξ = η)
      (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R),
      (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
       Algebra.trdeg κ (𝒳.residueField ξ)) = (X.varietyDim K : Cardinal) := by
    intro ξ h hξ; cases h; exact htr
  have hp_gen : p.point = genericPoint X := point_eq_genericPoint_of_reductionCenter_trdeg_eq h𝒳
    ((htr_congr hp (reductionCenter_over_eq_closedPoint h𝒳 p)).ge)
  have hq_gen : q.point = genericPoint X := point_eq_genericPoint_of_reductionCenter_trdeg_eq h𝒳
    ((htr_congr hq (reductionCenter_over_eq_closedPoint h𝒳 q)).ge)
  let semiOf : ∀ r : X.BerkovichAnalytification K, r.point = genericPoint X →
      MulRingSeminorm X.functionField := fun r hr ↦
    r.seminorm.comp (((X.residueFieldCongr hr.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  let vp := semiOf p hp_gen
  let vq := semiOf q hq_gen
  have hvp_u : vp.IsUltrametric := p.isUltrametric.comp _
  have hvq_u : vq.IsUltrametric := q.isUltrametric.comp _
  have hresFromBase : ∀ (x : X) (c : K),
      X.residueFieldFromBase K x c = algebraMap K (X.residueField x) c := fun x c ↦ by
    rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
    rfl
  have hsemi_ext : ∀ (r : X.BerkovichAnalytification K) (hr : r.point = genericPoint X) (c : K),
      semiOf r hr (algebraMap K X.functionField c) = ‖c‖ := by
    intro r hr c
    change r.seminorm ((X.residueFieldCongr hr.symm).hom
      ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c))) = ‖c‖
    have hresK : (X.residue (genericPoint X)).hom (algebraMap K X.functionField c) =
        algebraMap K (X.residueField (genericPoint X)) c := by
      change (X.residue (genericPoint X)) (algebraMap K X.functionField c) = _
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk]
      rfl
    have hmap : (X.residueFieldCongr hr.symm).hom
        ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c)) =
        X.residueFieldFromBase K r.point c := by
      rw [hresK, hresFromBase]
      have hgen : ∀ {x y : X} (h : x = y),
          (X.residueFieldCongr h).hom (algebraMap K (X.residueField x) c) =
            algebraMap K (X.residueField y) c := by
        rintro x _ rfl; simp
      exact hgen hr.symm
    rw [hmap]
    exact r.extends_norm c
  have hvp_ne_vq : vp ≠ vq := by
    intro h
    apply hpq
    refine Scheme.BerkovichAnalytification.ext (hp_gen.trans hq_gen.symm) fun a ↦ ?_
    let g₁ : X.functionField →+* X.residueField p.point :=
      ((X.residueFieldCongr hp_gen.symm).hom).hom.comp (X.residue (genericPoint X)).hom
    have hg₁_surj : Function.Surjective g₁ :=
      (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr hp_gen.symm).hom).surjective.comp
        Ideal.Quotient.mk_surjective
    obtain ⟨b, rfl⟩ := hg₁_surj a
    have heq : vp b = vq b := congrArg (fun v : MulRingSeminorm X.functionField ↦ v b) h
    refine heq.trans ?_
    change q.seminorm _ = q.seminorm _
    congr 1
    have hcongr_comp : ∀ {x y z : X} (hxy : x = y) (hyz : y = z) (u : X.residueField x),
        (X.residueFieldCongr (hxy.trans hyz)).hom u =
          (X.residueFieldCongr hyz).hom ((X.residueFieldCongr hxy).hom u) := by
      rintro x _ _ rfl rfl u; simp
    have htmp := hcongr_comp hp_gen.symm (hp_gen.trans hq_gen.symm)
      ((X.residue (genericPoint X)).hom b)
    simpa [g₁] using htmp
  have hpoly_fac : ∀ (P : MvPolynomial (Fin d) K), P ≠ 0 →
      ∃ (c₀ : K) (q_stalk : 𝒳.presheaf.stalk η), c₀ ≠ 0 ∧ IsUnit q_stalk ∧
        MvPolynomial.aeval t P = algebraMap K X.functionField c₀ * iB q_stalk ∧
        vp (iB q_stalk) = 1 ∧ vq (iB q_stalk) = 1 := by
    intro P hP0
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
    obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hsupp
      (fun m ↦ P.coeff m) (fun m hm ↦ MvPolynomial.mem_support_iff.mp hm)
    let c₀ : K := P.coeff m₀
    have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    let coeffQ : (Fin d →₀ ℕ) → R := fun m ↦
      if hm : m ∈ P.support then ⟨P.coeff m / c₀, hmax m hm⟩ else 0
    let Q : MvPolynomial (Fin d) R := ∑ m ∈ P.support, MvPolynomial.monomial m (coeffQ m)
    have hQcoeff : ∀ m, Q.coeff m = coeffQ m := fun m ↦ by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hm : m ∈ P.support <;> simp [hm, coeffQ]
    have hQmap : MvPolynomial.map R.subtype Q = MvPolynomial.C c₀⁻¹ * P := by
      ext m
      rw [MvPolynomial.coeff_map, hQcoeff, MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ P.support
      · simp only [coeffQ, hm, dite_true, ValuationSubring.coe_subtype, div_eq_inv_mul]
      · have h0 : P.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
        simp only [coeffQ, hm, dite_false, map_zero, h0, mul_zero]
    let q_stalk : 𝒳.presheaf.stalk η :=
      MvPolynomial.eval₂ (algebraMap R (𝒳.presheaf.stalk η)) t_stalk Q
    have hq_unit : IsUnit q_stalk := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hres0 : (𝒳.residue η).hom q_stalk = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have hevalF : MvPolynomial.aeval y (MvPolynomial.map (IsLocalRing.residue R) Q) = 0 := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        have hcomp : (algebraMap κ (𝒳.residueField η)).comp (IsLocalRing.residue R) =
            (𝒳.residue η).hom.comp (algebraMap R (𝒳.presheaf.stalk η)) := by
          ext c; exact (hF c).symm
        rw [hcomp]
        have hy_eq : y = fun i ↦ (𝒳.residue η).hom (t_stalk i) :=
          funext fun i ↦ (ht_stalk i).symm
        rw [hy_eq, ← MvPolynomial.hom_eval₂]
        exact hres0
      have hQres0 : MvPolynomial.map (IsLocalRing.residue R) Q = 0 :=
        (algebraicIndependent_iff.mp hy_ind) _ hevalF
      have hcm := congrArg (fun f : MvPolynomial (Fin d) κ ↦ f.coeff m₀) hQres0
      rw [MvPolynomial.coeff_map, hQcoeff] at hcm
      have hQm₀ : coeffQ m₀ = 1 := by
        apply Subtype.ext
        simp only [coeffQ, hm₀, dite_true, Subring.coe_one, c₀, div_self hc₀]
      rw [hQm₀, map_one] at hcm
      exact one_ne_zero hcm
    have hP_eq : MvPolynomial.aeval t P = algebraMap K X.functionField c₀ * iB q_stalk := by
      have h1 : iB q_stalk = MvPolynomial.aeval t (MvPolynomial.map R.subtype Q) := by
        rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        have hcomp : iB.comp (algebraMap R (𝒳.presheaf.stalk η)) =
            (algebraMap K X.functionField).comp R.subtype := by
          ext c; exact hL c
        rw [hcomp]; rfl
      rw [h1, hQmap, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc₀, map_one, one_mul]
    have hval_one : ∀ (r : X.BerkovichAnalytification K) (hr : r.point = genericPoint X)
        (hred : reductionCenter h𝒳 r = η), semiOf r hr (iB q_stalk) = 1 := by
      intro r hr hred
      have hq' : IsUnit ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hred)).inv q_stalk) :=
        hq_unit.map _
      obtain ⟨𝒰, hξ𝒰, s, hs⟩ := 𝒳.presheaf.exists_germ_eq
        ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hred)).inv q_stalk)
      have hmem_basic : reductionCenter h𝒳 r ∈ 𝒳.basicOpen s := by
        rw [Scheme.mem_basicOpen 𝒳 s (reductionCenter h𝒳 r) hξ𝒰, hs]
        exact hq'
      have heval1 := evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳 r s hmem_basic
      have hr_mem : r.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 hξ𝒰
      rw [Scheme.evalNorm_of_mem _ hr_mem] at heval1
      have hgen_mem : genericPoint X ∈ j ⁻¹ᵁ 𝒰 := hr ▸ hr_mem
      have _ : Nonempty 𝒰 := ⟨⟨reductionCenter h𝒳 r, hξ𝒰⟩⟩
      have _ : Nonempty (j ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint X, hgen_mem⟩⟩
      have hstalk_eq : ∀ {a b : 𝒳} (hab : a = b) (u : 𝒳.presheaf.stalk b),
          algebraMap (𝒳.presheaf.stalk a) 𝒳.functionField
            ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hab)).inv u) =
          algebraMap (𝒳.presheaf.stalk b) 𝒳.functionField u := by
        rintro a _ rfl u; simp
      have hgerm : iB q_stalk =
          X.presheaf.germ (j ⁻¹ᵁ 𝒰) (genericPoint X) hgen_mem (j.app 𝒰 s) := by
        dsimp only [iB]
        rw [RingHom.comp_apply, ← hstalk_eq hred q_stalk, ← hs,
          Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hξ𝒰 s]
        exact ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap 𝒰) s
      have hev : (X.residueFieldCongr hr.symm).hom
          ((X.residue (genericPoint X)).hom (iB q_stalk)) =
          X.evaluation (j ⁻¹ᵁ 𝒰) r.point hr_mem (j.app 𝒰 s) := by
        rw [hgerm]
        have hgen :
            ∀ {x y : X} (h : x = y) (hx : x ∈ j ⁻¹ᵁ 𝒰) (hy : y ∈ j ⁻¹ᵁ 𝒰),
              X.evaluation (j ⁻¹ᵁ 𝒰) y hy (j.app 𝒰 s) =
                (X.residueFieldCongr h).hom (X.evaluation (j ⁻¹ᵁ 𝒰) x hx (j.app 𝒰 s)) := by
          rintro x _ rfl _ _; simp
        exact (hgen hr.symm hgen_mem hr_mem).symm
      change r.seminorm ((X.residueFieldCongr hr.symm).hom
        ((X.residue (genericPoint X)).hom (iB q_stalk))) = 1
      rw [hev]
      exact heval1
    exact ⟨c₀, q_stalk, hc₀, hq_unit, hP_eq, hval_one p hp_gen hp, hval_one q hq_gen hq⟩
  let ratSub : IntermediateField K X.functionField :=
    { carrier := {z | ∃ P Q : MvPolynomial (Fin d) K,
          MvPolynomial.aeval t Q ≠ 0 ∧ z = MvPolynomial.aeval t P / MvPolynomial.aeval t Q}
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
          by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ₁ hQ₂]; ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : MvPolynomial.aeval t P = 0
        · exact ⟨0, 1, by simp, by simp [hP]⟩
        · exact ⟨Q, P, hP, by rw [inv_div]⟩
      algebraMap_mem' := fun a ↦ ⟨MvPolynomial.C a, 1, by simp, by simp⟩ }
  have hF₀_le : F₀ ≤ ratSub := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  have hagree_F₀ : ∀ c : F₀, vp (c : X.functionField) = vq (c : X.functionField) := by
    intro c
    obtain ⟨P, Q, hQ_ne, hcz⟩ := hF₀_le c.2
    have hP_val : ∀ (P : MvPolynomial (Fin d) K),
        vp (MvPolynomial.aeval t P) = vq (MvPolynomial.aeval t P) := by
      intro Rpoly
      by_cases hR0 : Rpoly = 0
      · simp [hR0]
      · obtain ⟨c₀, qs, _, _, hR_eq, hvp1, hvq1⟩ := hpoly_fac Rpoly hR0
        rw [hR_eq, map_mul, map_mul, hsemi_ext p hp_gen c₀, hsemi_ext q hq_gen c₀, hvp1, hvq1]
    rw [hcz, seminorm_div_of_field, seminorm_div_of_field, hP_val P, hP_val Q]
  let Vp : ValuationSubring X.functionField := valuationSubringOfSeminorm vp hvp_u
  let Vq : ValuationSubring X.functionField := valuationSubringOfSeminorm vq hvq_u
  have hVp_ne_Vq : Vp ≠ Vq := fun h ↦ hvp_ne_vq
    (eq_seminorm_of_valuationSubring_eq vp vq hvp_u hvq_u
      (hsemi_ext p hp_gen) (hsemi_ext q hq_gen) h)
  have hcomap_eq : Vp.comap (algebraMap F₀ X.functionField) =
      Vq.comap (algebraMap F₀ X.functionField) := by
    ext c
    change vp (c : X.functionField) ≤ 1 ↔ vq (c : X.functionField) ≤ 1
    rw [hagree_F₀ c]
  obtain ⟨u, hu_nonunit, hu_vq1, hu_all⟩ :=
    ValuationSubring.exists_mem_nonunits_valuation_eq_one hVp_ne_Vq hcomap_eq
  have hvp_u_lt : vp u < 1 := lt_one_of_mem_nonunits_valuationSubringOfSeminorm vp hvp_u hu_nonunit
  have hvq_u_eq : vq u = 1 := eq_one_of_valuation_eq_one_valuationSubringOfSeminorm vq hvq_u hu_vq1
  let A₀ := Vp.comap (algebraMap F₀ X.functionField)
  have hA₀_sub_range : ∀ c ∈ A₀, (c : X.functionField) ∈ iB.range := by
    intro c hc
    by_cases hc0 : (c : X.functionField) = 0
    · exact ⟨0, by simp [hc0]⟩
    obtain ⟨P, Q, hQ_ne, hcz⟩ := hF₀_le c.2
    have hP_ne : P ≠ 0 := by
      intro h0; apply hc0; rw [hcz, h0, map_zero, zero_div]
    have hQ_ne' : Q ≠ 0 := by
      intro h0; apply hQ_ne; rw [h0, map_zero]
    obtain ⟨cP, qP, hcP0, hqPu, hP_eq, hqP_vp, -⟩ := hpoly_fac P hP_ne
    obtain ⟨cQ, qQ, hcQ0, hqQu, hQ_eq, hqQ_vp, -⟩ := hpoly_fac Q hQ_ne'
    have hnorm_le : ‖cP / cQ‖ ≤ 1 := by
      have hle : vp (c : X.functionField) ≤ 1 := hc
      rw [hcz, seminorm_div_of_field, hP_eq, hQ_eq, map_mul, map_mul,
        hsemi_ext p hp_gen cP, hsemi_ext p hp_gen cQ, hqP_vp, hqQ_vp, mul_one, mul_one,
        ← norm_div] at hle
      exact hle
    let rPQ : R := ⟨cP / cQ, hnorm_le⟩
    obtain ⟨qQinv, hqQinv⟩ := isUnit_iff_exists_inv.mp hqQu
    refine ⟨algebraMap R (𝒳.presheaf.stalk η) rPQ * qP * qQinv, ?_⟩
    rw [map_mul, map_mul, hL rPQ]
    change algebraMap K X.functionField (cP / cQ) * iB qP * iB qQinv = (c : X.functionField)
    have hqQ_ne : iB qQ ≠ 0 := by
      intro h0
      have h1 : iB (qQ * qQinv) = 0 := by rw [map_mul, h0, zero_mul]
      rw [hqQinv, map_one] at h1
      exact one_ne_zero h1
    have hinv_eq : iB qQinv = (iB qQ)⁻¹ := by
      apply mul_left_cancel₀ hqQ_ne
      rw [← map_mul, hqQinv, map_one, mul_inv_cancel₀ hqQ_ne]
    rw [hinv_eq, map_div₀, hcz, hP_eq, hQ_eq]
    field_simp
  let s₀ : Set X.functionField := Set.range (algebraMap A₀ X.functionField)
  have hu_mem_iInf : u ∈ ⨅ W : {W : ValuationSubring X.functionField // s₀ ⊆ W.toSubring},
      W.1.toSubring := by
    rw [Subring.mem_iInf]
    rintro ⟨W, hW⟩
    apply hu_all W
    intro c hcA₀
    exact hW ⟨⟨c, hcA₀⟩, rfl⟩
  rw [iInf_valuationSubring_superset] at hu_mem_iInf
  have hs₀_range : Subring.closure s₀ ≤ iB.range := by
    refine Subring.closure_le.mpr ?_
    rintro _ ⟨⟨c, hcA₀⟩, rfl⟩
    exact hA₀_sub_range c hcA₀
  have hu_int_B : let _ : Algebra (𝒳.presheaf.stalk η) X.functionField := iB.toAlgebra
      _root_.IsIntegral (𝒳.presheaf.stalk η) u :=
    isIntegral_of_isIntegral_subring_range iB hs₀_range hu_mem_iInf
  have _ : IsIso j.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j
  let h : 𝒳.functionField := (asIso j.functionFieldMap).inv u
  have hh_map : j.functionFieldMap h = u := by
    change ((asIso j.functionFieldMap).inv ≫ j.functionFieldMap) u = u
    simp
  have hh_int : _root_.IsIntegral (𝒳.presheaf.stalk η) h := by
    let _ : Algebra (𝒳.presheaf.stalk η) X.functionField := iB.toAlgebra
    obtain ⟨P, hP_monic, hP_eval⟩ := hu_int_B
    refine ⟨P, hP_monic, ?_⟩
    apply j.functionFieldMap.hom.injective
    rw [map_zero, ← hP_eval, ← hh_map]
    exact Polynomial.hom_eval₂ P (algebraMap (𝒳.presheaf.stalk η) 𝒳.functionField)
      j.functionFieldMap.hom h
  obtain ⟨𝒳', _, _, π, hDomπ, j', h𝒳', A',
      hFinπ, hIso_ff, hπ_over, hj'π, hA', hstalk⟩ :=
    exists_finite_birational_adjoin h𝒳 A hA η hh_int
  refine ⟨𝒳', inferInstance, inferInstance, π, hDomπ, j', h𝒳', A',
    hFinπ, hIso_ff, hπ_over, hj'π, hA', ?_⟩
  intro hξ_eq
  let ξ' := reductionCenter h𝒳' p
  have hπξ' : π ξ' = η := by
    rw [← hp]
    exact reductionCenter_comp_of_morphism h𝒳 h𝒳' π hj'π hπ_over p
  obtain ⟨z', hz'⟩ := hstalk ξ' hπξ'
  obtain ⟨𝒰', hξ𝒰', u', hu'⟩ := 𝒳'.presheaf.exists_germ_eq z'
  have _ : IsOpenImmersion j' := isOpenImmersion_of_isProperFlatModelOver K h𝒳'
  have _ : Nonempty 𝒰' := ⟨⟨ξ', hξ𝒰'⟩⟩
  have hgerm_u' : 𝒳'.germToFunctionField 𝒰' u' = π.functionFieldMap.hom h := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField 𝒳' hξ𝒰' u', hu']
    exact hz'
  have hj'_germ : X.germToFunctionField (j' ⁻¹ᵁ 𝒰') (j'.app 𝒰' u') = u := by
    have _ : Nonempty (j' ⁻¹ᵁ 𝒰') :=
      ⟨⟨p.point, mem_of_reductionCenter_mem h𝒳' hξ𝒰'⟩⟩
    have hg := ConcreteCategory.congr_hom (j'.germToFunctionField_functionFieldMap 𝒰') u'
    change j'.functionFieldMap.hom (𝒳'.germToFunctionField 𝒰' u') =
      X.germToFunctionField (j' ⁻¹ᵁ 𝒰') (j'.app 𝒰' u') at hg
    rw [← hg, hgerm_u']
    have hcomp_ff : π.functionFieldMap ≫ j'.functionFieldMap = j.functionFieldMap := by
      have hcong : ∀ {f g : X ⟶ 𝒳} [IsDominant f] [IsDominant g],
          f = g → f.functionFieldMap = g.functionFieldMap := by
        rintro f g _ _ rfl; rfl
      exact (Scheme.Hom.functionFieldMap_comp j' π).symm.trans (hcong hj'π)
    calc j'.functionFieldMap (π.functionFieldMap h)
        = (π.functionFieldMap ≫ j'.functionFieldMap) h := rfl
      _ = j.functionFieldMap h := by rw [hcomp_ff]
      _ = u := hh_map
  have heval_semi : ∀ (r : X.BerkovichAnalytification K) (hr : r.point = genericPoint X)
      (hred : reductionCenter h𝒳' r ∈ 𝒰'),
      X.evalNorm K (j' ⁻¹ᵁ 𝒰') (j'.app 𝒰' u') r = semiOf r hr u := by
    intro r hr hred
    have hr_mem : r.point ∈ j' ⁻¹ᵁ 𝒰' := mem_of_reductionCenter_mem h𝒳' hred
    rw [Scheme.evalNorm_of_mem _ hr_mem]
    have hgen_mem : genericPoint X ∈ j' ⁻¹ᵁ 𝒰' := hr ▸ hr_mem
    have _ : Nonempty (j' ⁻¹ᵁ 𝒰') := ⟨⟨r.point, hr_mem⟩⟩
    have hgerm_u :
        u = X.presheaf.germ (j' ⁻¹ᵁ 𝒰') (genericPoint X) hgen_mem (j'.app 𝒰' u') := by
      rw [← hj'_germ]
    change r.seminorm (X.evaluation (j' ⁻¹ᵁ 𝒰') r.point hr_mem (j'.app 𝒰' u')) =
      r.seminorm ((X.residueFieldCongr hr.symm).hom ((X.residue (genericPoint X)).hom u))
    congr 1
    rw [hgerm_u]
    have hgen :
        ∀ {x y : X} (h : x = y) (hx : x ∈ j' ⁻¹ᵁ 𝒰') (hy : y ∈ j' ⁻¹ᵁ 𝒰'),
          X.evaluation (j' ⁻¹ᵁ 𝒰') y hy (j'.app 𝒰' u') =
            (X.residueFieldCongr h).hom
              (X.evaluation (j' ⁻¹ᵁ 𝒰') x hx (j'.app 𝒰' u')) := by
      rintro x _ rfl _ _; simp
    exact hgen hr.symm hgen_mem hr_mem
  have hp_lt : X.evalNorm K (j' ⁻¹ᵁ 𝒰') (j'.app 𝒰' u') p < 1 := by
    rw [heval_semi p hp_gen hξ𝒰']; exact hvp_u_lt
  have hq_eq : X.evalNorm K (j' ⁻¹ᵁ 𝒰') (j'.app 𝒰' u') q = 1 := by
    rw [heval_semi q hq_gen (hξ_eq ▸ hξ𝒰')]; exact hvq_u_eq
  by_cases hbas : ξ' ∈ 𝒳'.basicOpen u'
  · have hp_one := evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳' p u' hbas
    exact absurd hp_one hp_lt.ne
  · have hq_mem : reductionCenter h𝒳' q ∈ 𝒰' := hξ_eq ▸ hξ𝒰'
    have hq_not : reductionCenter h𝒳' q ∉ 𝒳'.basicOpen u' := by
      rwa [← hξ_eq]
    have hq_lt :=
      evalNorm_pullback_lt_one_of_notMem_basicOpen_reductionCenter h𝒳' q u' hq_mem hq_not
    exact absurd hq_eq hq_lt.ne

end IntegralSeparation

section BranchSeparation

private lemma algebraic_residueField_of_isFinite {𝒳' 𝒳 : Scheme.{u}}
    (π : 𝒳' ⟶ 𝒳) [IsFinite π] (η' : 𝒳') :
    let _ : Algebra (𝒳.residueField (π η')) (𝒳'.residueField η') :=
      (π.residueFieldMap η').hom.toAlgebra
    Algebra.IsAlgebraic (𝒳.residueField (π η')) (𝒳'.residueField η') := by
  let η : 𝒳 := π η'
  let _ : Algebra (𝒳.residueField η) (𝒳'.residueField η') :=
    (π.residueFieldMap η').hom.toAlgebra
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, _⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let V : 𝒳'.Opens := π ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage π
  have hη'V : η' ∈ V := hηU
  have hint : (π.app U).hom.IsIntegral := IsIntegralHom.isIntegral_app π U hU
  let P : Ideal Γ(𝒳', V) := (hV.primeIdealOf ⟨η', hη'V⟩).asIdeal
  let _ := 𝒳'.presheaf.algebra_section_stalk ⟨η', hη'V⟩
  have _ : IsLocalization.AtPrime (𝒳'.presheaf.stalk η') P :=
    hV.isLocalization_stalk ⟨η', hη'V⟩
  have hcompat :
      ((𝒳'.residue η').hom.comp (𝒳'.presheaf.germ V η' hη'V).hom).comp (π.app U).hom =
        ((π.residueFieldMap η').hom.comp (𝒳.residue η).hom).comp
          (𝒳.presheaf.germ U η hηU).hom := by
    ext x
    calc (𝒳'.residue η') ((𝒳'.presheaf.germ V η' hη'V) ((π.app U) x))
        = ((π.app U ≫ 𝒳'.presheaf.germ (π ⁻¹ᵁ U) η' hηU) ≫ 𝒳'.residue η') x := rfl
      _ = ((𝒳.presheaf.germ U (π η') hηU ≫ π.stalkMap η') ≫ 𝒳'.residue η') x := by
          rw [Scheme.Hom.germ_stalkMap]
      _ = (𝒳.presheaf.germ U (π η') hηU ≫ (π.stalkMap η' ≫ 𝒳'.residue η')) x := rfl
      _ = (𝒳.presheaf.germ U (π η') hηU ≫ (𝒳.residue η ≫ π.residueFieldMap η')) x := by
          rw [Scheme.residue_residueFieldMap]
      _ = (π.residueFieldMap η') ((𝒳.residue η) (𝒳.presheaf.germ U η hηU x)) := rfl
  have hgerm_alg : ∀ x : Γ(𝒳', V),
      IsAlgebraic (𝒳.residueField η)
        ((𝒳'.residue η').hom (𝒳'.presheaf.germ V η' hη'V x)) := by
    intro x
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := hint x
    refine IsIntegral.isAlgebraic ?_
    refine ⟨Q.map ((𝒳.residue η).hom.comp (𝒳.presheaf.germ U η hηU).hom),
      hQ_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂
      ((π.residueFieldMap η').hom.comp
        ((𝒳.residue η).hom.comp (𝒳.presheaf.germ U η hηU).hom))
      ((𝒳'.residue η').hom (𝒳'.presheaf.germ V η' hη'V x)) Q = 0
    have hcomp2 :
        (π.residueFieldMap η').hom.comp
            ((𝒳.residue η).hom.comp (𝒳.presheaf.germ U η hηU).hom) =
          ((𝒳'.residue η').hom.comp (𝒳'.presheaf.germ V η' hη'V).hom).comp
            (π.app U).hom := by
      ext y; exact (ConcreteCategory.congr_hom (CommRingCat.hom_ext_iff.mpr hcompat) y).symm
    rw [hcomp2, ← Polynomial.eval₂_map]
    have h0 := congrArg ((𝒳'.residue η').hom.comp (𝒳'.presheaf.germ V η' hη'V).hom) hQ_eval
    rw [map_zero, Polynomial.hom_eval₂] at h0
    simpa [Polynomial.eval₂_map] using h0
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨s, rfl⟩ := 𝒳'.residue_surjective η' z
  obtain ⟨⟨a, t, htP⟩, hst⟩ := IsLocalization.surj P.primeCompl s
  have hunit : IsUnit (𝒳'.presheaf.germ V η' hη'V t) :=
    IsLocalization.map_units (𝒳'.presheaf.stalk η') ⟨t, htP⟩
  have hbar_t_ne : (𝒳'.residue η').hom (𝒳'.presheaf.germ V η' hη'V t) ≠ 0 :=
    (hunit.map (𝒳'.residue η').hom).ne_zero
  have hz_eq : (𝒳'.residue η').hom s =
      (𝒳'.residue η').hom (𝒳'.presheaf.germ V η' hη'V a) *
        ((𝒳'.residue η').hom (𝒳'.presheaf.germ V η' hη'V t))⁻¹ := by
    have h1 := congrArg (𝒳'.residue η').hom hst
    rw [map_mul] at h1
    exact (eq_mul_inv_iff_mul_eq₀ hbar_t_ne).mpr h1
  rw [hz_eq]
  exact (hgerm_alg a).mul (hgerm_alg t).inv

theorem trdeg_residueField_eq_of_isFinite {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳' 𝒳 : Scheme.{u}}
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    (π : 𝒳' ⟶ 𝒳) [IsFinite π]
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
    {η' : 𝒳'}
    (hη' : (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) η' =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (π η') =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    (let _ := (specialFiberResidueFieldHom K 𝒳' hη').toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (𝒳'.residueField η')) =
    (let _ := (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (𝒳.residueField (π η'))) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (𝒳.residueField (π η')) :=
    (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
  let _ : Algebra κ (𝒳'.residueField η') :=
    (specialFiberResidueFieldHom K 𝒳' hη').toAlgebra
  let _ : Algebra (𝒳.residueField (π η')) (𝒳'.residueField η') :=
    (π.residueFieldMap η').hom.toAlgebra
  have _ : π.IsOver (Spec (.of R)) := ⟨hπ_over⟩
  have _ : IsScalarTower κ (𝒳.residueField (π η')) (𝒳'.residueField η') :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      change specialFiberResidueFieldHom K 𝒳' hη' (IsLocalRing.residue R c) =
        (π.residueFieldMap η').hom
          (specialFiberResidueFieldHom K 𝒳 hη (IsLocalRing.residue R c))
      rw [specialFiberResidueFieldHom_residue, specialFiberResidueFieldHom_residue]
      exact (Scheme.Hom.residueFieldMap_algebraMap R π η' c).symm
  have halg : Algebra.IsAlgebraic (𝒳.residueField (π η')) (𝒳'.residueField η') :=
    algebraic_residueField_of_isFinite π η'
  rw [← trdeg_add_eq κ (𝒳.residueField (π η')) (A := 𝒳'.residueField η'),
    trdeg_eq_zero_iff.mpr halg, add_zero]

private def branchPairs {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    Set (X.BerkovichAnalytification K × X.BerkovichAnalytification K) :=
  {pq | pq.1 ≠ pq.2 ∧
    reductionCenter h𝒳 pq.1 ∈ topSpecialFiberPoints K 𝒳 ∧
    reductionCenter h𝒳 pq.1 = reductionCenter h𝒳 pq.2}

private lemma branchPairs_finite {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1) :
    (branchPairs h𝒳).Finite := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have htop_fin : (topSpecialFiberPoints K 𝒳).Finite :=
    finite_topSpecialFiberPoints h𝒳 hdim
  let S : Set (X.BerkovichAnalytification K) :=
    ⋃ η ∈ topSpecialFiberPoints K 𝒳, {p | reductionCenter h𝒳 p = η}
  have hS_fin : S.Finite := htop_fin.biUnion fun η hη ↦
    finite_reductionCenter_preimage_of_trdeg_eq h𝒳 hη.choose
      (by rw [hdim, Nat.cast_one]; exact hη.choose_spec)
  refine (hS_fin.prod hS_fin).subset fun pq ⟨_, htop, heq⟩ ↦ ?_
  exact ⟨Set.mem_biUnion htop rfl, Set.mem_biUnion (heq ▸ htop) rfl⟩

private lemma exists_branchSeparated_aux {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsRegular X] [LocallyOfFiniteType (X ↘ Spec (.of K))] (hdim : X.varietyDim K = 1) :
    ∀ (n : ℕ) (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
      [IsIntegral 𝒳] (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
      (A : InvertibleSheaf 𝒳), (LineBundleClass.mk A).IsAmple →
      (branchPairs h𝒳).ncard = n →
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (π : 𝒳' ⟶ 𝒳) (_ : IsDominant π) (j' : X ⟶ 𝒳')
      (h𝒳' : IsProperFlatModelOver K X 𝒳' j') (A' : InvertibleSheaf 𝒳'),
      IsFinite π ∧ IsIso π.functionFieldMap ∧
      π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π = j ∧ (LineBundleClass.mk A').IsAmple ∧
      ∀ η' ∈ topSpecialFiberPoints K 𝒳', ∀ p q : X.BerkovichAnalytification K,
        reductionCenter h𝒳' p = η' → reductionCenter h𝒳' q = η' → p = q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒳 _ _ j h𝒳 A hA hcard
    by_cases hne : (branchPairs h𝒳).Nonempty
    · obtain ⟨⟨p, q⟩, hpq, htop, heq⟩ := hne
      let η := reductionCenter h𝒳 p
      have hq : reductionCenter h𝒳 q = η := heq.symm
      obtain ⟨𝒳₁, _, _, π₁, _, j₁, h𝒳₁, A₁,
          hFin₁, _, hπ₁_over, hj₁π₁, hA₁, hsep⟩ :=
        exists_integral_separating_pair h𝒳 hdim A hA htop hpq rfl hq
      have hsub : branchPairs h𝒳₁ ⊆ branchPairs h𝒳 := by
        rintro ⟨a, b⟩ ⟨hab, ha_top, hab_eq⟩
        have hπa : π₁ (reductionCenter h𝒳₁ a) = reductionCenter h𝒳 a :=
          reductionCenter_comp_of_morphism h𝒳 h𝒳₁ π₁ hj₁π₁ hπ₁_over a
        have hπb : π₁ (reductionCenter h𝒳₁ b) = reductionCenter h𝒳 b :=
          reductionCenter_comp_of_morphism h𝒳 h𝒳₁ π₁ hj₁π₁ hπ₁_over b
        have htrdeg := trdeg_residueField_eq_of_isFinite π₁ hπ₁_over
          (reductionCenter_over_eq_closedPoint h𝒳₁ a)
          (hπa ▸ reductionCenter_over_eq_closedPoint h𝒳 a)
        have htr_congr : ∀ {y z : 𝒳} (hyz : y = z)
            (hy : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) y =
              IsLocalRing.closedPoint (NormedField.valuationSubring K))
            (hz : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
              IsLocalRing.closedPoint (NormedField.valuationSubring K)),
            (let _ := (specialFiberResidueFieldHom K 𝒳 hy).toAlgebra
             Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
               (𝒳.residueField y) = 1) →
            (let _ := (specialFiberResidueFieldHom K 𝒳 hz).toAlgebra
             Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
               (𝒳.residueField z) = 1) := by
          rintro y _ rfl _ _; exact id
        have ha_top' : reductionCenter h𝒳 a ∈ topSpecialFiberPoints K 𝒳 :=
          ⟨reductionCenter_over_eq_closedPoint h𝒳 a,
            htr_congr hπa _ _ (htrdeg.symm.trans ha_top.choose_spec)⟩
        exact ⟨hab, ha_top', by rw [← hπa, ← hπb, hab_eq]⟩
      have hnot_mem : (p, q) ∉ branchPairs h𝒳₁ := fun hmem ↦
        hsep hmem.2.2
      have hssub : branchPairs h𝒳₁ ⊂ branchPairs h𝒳 :=
        Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq_set ↦
          hnot_mem (heq_set ▸ ⟨hpq, htop, heq⟩)⟩
      have hlt : (branchPairs h𝒳₁).ncard < n := by
        rw [← hcard]
        exact Set.ncard_lt_ncard hssub (branchPairs_finite h𝒳 hdim)
      obtain ⟨𝒳', _, _, π₂, _, j', h𝒳', A', hFin₂, _, hπ₂_over, hj'π₂, hA', hbr'⟩ :=
        ih (branchPairs h𝒳₁).ncard hlt 𝒳₁ j₁ h𝒳₁ A₁ hA₁ rfl
      have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
      have _ : IsOpenImmersion j' := isOpenImmersion_of_isProperFlatModelOver K h𝒳'
      have _ : IsIso j.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j
      have _ : IsIso j'.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j'
      have hj'π : j' ≫ (π₂ ≫ π₁) = j := by rw [← Category.assoc, hj'π₂, hj₁π₁]
      have hIso_ff : IsIso (π₂ ≫ π₁).functionFieldMap := by
        have hcong : ∀ {f g : X ⟶ 𝒳} [IsDominant f] [IsDominant g],
            f = g → f.functionFieldMap = g.functionFieldMap := by
          rintro f g _ _ rfl; rfl
        have heq_ff : (π₂ ≫ π₁).functionFieldMap ≫ j'.functionFieldMap =
            j.functionFieldMap :=
          (Scheme.Hom.functionFieldMap_comp j' (π₂ ≫ π₁)).symm.trans (hcong hj'π)
        have hcomp : IsIso ((π₂ ≫ π₁).functionFieldMap ≫ j'.functionFieldMap) :=
          heq_ff ▸ inferInstance
        exact IsIso.of_isIso_comp_right (π₂ ≫ π₁).functionFieldMap j'.functionFieldMap
      refine ⟨𝒳', inferInstance, inferInstance, π₂ ≫ π₁, inferInstance, j', h𝒳', A',
        inferInstance, hIso_ff, ?_, hj'π, hA', hbr'⟩
      rw [Category.assoc, hπ₁_over, hπ₂_over]
    · have hempty : branchPairs h𝒳 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
      have _ : IsDominant (𝟙 𝒳) := inferInstance
      refine ⟨𝒳, inferInstance, inferInstance, 𝟙 𝒳, inferInstance, j, h𝒳, A,
        inferInstance, ?_, by simp, by simp, hA, fun η' hη' p q hp hq ↦ ?_⟩
      · rw [Scheme.Hom.functionFieldMap_id]; infer_instance
      · by_contra hpq
        have hmem : (p, q) ∈ branchPairs h𝒳 := ⟨hpq, hp ▸ hη', hp.trans hq.symm⟩
        rw [hempty] at hmem
        exact hmem

/-- **Branch Separation**: any projective integral proper flat model `(𝒳, j)` of a regular
proper curve admits a finite birational cover `π : 𝒳' ⟶ 𝒳` (preserving projectivity/ampleness)
such that every top-dimensional special-fiber point `η' ∈ topSpecialFiberPoints K 𝒳'` has at most
one Berkovich point reducing to `η'`. -/
theorem exists_branchSeparated_projectiveModel {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsRegular X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple) :
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (π : 𝒳' ⟶ 𝒳) (_ : IsDominant π) (j' : X ⟶ 𝒳')
      (h𝒳' : IsProperFlatModelOver K X 𝒳' j') (A' : InvertibleSheaf 𝒳'),
      IsFinite π ∧ IsIso π.functionFieldMap ∧
      π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π = j ∧ (LineBundleClass.mk A').IsAmple ∧
      ∀ η' ∈ topSpecialFiberPoints K 𝒳', ∀ p q : X.BerkovichAnalytification K,
        reductionCenter h𝒳' p = η' → reductionCenter h𝒳' q = η' → p = q :=
  exists_branchSeparated_aux hdim (branchPairs h𝒳).ncard 𝒳 j h𝒳 A hA rfl

end BranchSeparation

end AlgebraicGeometry.CurveBranchSep
