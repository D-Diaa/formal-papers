module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchCover
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchSep
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SubringGluing
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Punctured-Component Constancy on Branch-Separated Curve Models

Proves `evalNorm_const_on_punctured_component`: on a branch-separated projective regular curve
model `(𝒳, j)`, any rational function `f ∈ Γ(X, U)` with nonzero generic germ has constant
evaluation norm on `red⁻¹(V_η \ finite)` for every `η ∈ topSpecialFiberPoints K 𝒳`.
Also proves `exists_punctured_component_mem_open` for avoiding complements of generic-dense opens.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchCover AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveBranchSep
open scoped Cardinal

namespace AlgebraicGeometry.CurvePunctured

private lemma isDominant_of_isOpenImmersion_integral {X Y : Scheme.{u}}
    [Nonempty X] [IrreducibleSpace Y] (f : X ⟶ Y) [IsOpenImmersion f] :
    IsDominant f :=
  ⟨fun y ↦ mem_closure_iff.mpr fun U hU hy ↦ by
    simpa using (PreirreducibleSpace.isPreirreducible_univ (X := Y)) U (Set.range f)
      hU f.isOpenEmbedding.isOpen_range (by simpa using ⟨y, hy⟩)
      (by simpa using Set.range_nonempty f)⟩

private lemma seminorm_div_of_field {L : Type*} [Field L] (v : MulRingSeminorm L) (a b : L) :
    v (a / b) = v a / v b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hmul : v (a / b) * v b = v a := by
      rw [← map_mul, div_mul_cancel₀ a hb]
    have hvb : v b ≠ 0 := fun h0 ↦ by
      have h1 : v 1 = 0 := by rw [← mul_inv_cancel₀ hb, map_mul, h0, zero_mul]
      exact one_ne_zero ((map_one v).symm.trans h1)
    exact eq_div_of_mul_eq hvb hmul

private lemma ultrametric_finset_sum_le {L ι : Type*} [Ring L] (v : MulRingSeminorm L)
    (hv : v.IsUltrametric) (s : Finset ι) (f : ι → L) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma germToFunctionField_res {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens}
    (hVU : V ≤ U) [hV : Nonempty V] (a : Γ(X, U)) :
    let _ : Nonempty U := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
    X.germToFunctionField V (X.presheaf.map (homOfLE hVU).op a) =
      X.germToFunctionField U a := by
  let _ : Nonempty U := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
  have h : X.presheaf.map (homOfLE hVU).op ≫ X.germToFunctionField V =
      X.germToFunctionField U := by
    simp [Scheme.germToFunctionField]
  exact ConcreteCategory.congr_hom h a

private lemma coeff_poly_X_pow_add_fin_sum {R' : Type*} [Semiring R'] (m : ℕ)
    (c : Fin m → R') (k : ℕ) :
    (Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff k =
      if hk : k < m then c ⟨k, hk⟩ else if k = m then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  change (if k = m then 1 else 0) +
    (Polynomial.lcoeff R' k) (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp [hk, hk.ne]
    · intro j _ hj; split_ifs with h
      · exact absurd (Fin.ext h.symm) hj
      · rfl
    · intro hm; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin m)) hm
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _; split_ifs with h
      · exact absurd (h.symm ▸ j.isLt) hk
      · rfl

private lemma ultrametric_root_le_one {L : Type*} [CommRing L] (v : MulRingSeminorm L)
    (hv : v.IsUltrametric) (P : Polynomial L) (hmon : P.Monic)
    (hcoeff : ∀ i, v (P.coeff i) ≤ 1) (x : L) (hroot : P.eval x = 0) :
    v x ≤ 1 := by
  by_contra hlt
  have hgt : 1 < v x := not_le.mp hlt
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hP1 : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hd0]
      have hl : P.coeff P.natDegree = 1 := hmon.leadingCoeff
      rw [hl, map_one]
    rw [hP1, Polynomial.eval_one] at hroot
    exact one_ne_zero ((map_one v).symm.trans (by rw [hroot, map_zero]))
  have heq : x ^ P.natDegree =
      - ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    have hsum := hroot
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
      show P.coeff P.natDegree = 1 from hmon.leadingCoeff, one_mul] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hv_le : v (x ^ P.natDegree) ≤ (v x) ^ (P.natDegree - 1) := by
    rw [heq, map_neg_eq_map]
    refine ultrametric_finset_sum_le v hv _ _ (pow_nonneg (apply_nonneg v x) _) fun i hi ↦ ?_
    have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
    have hi_le : i ≤ P.natDegree - 1 := Nat.le_pred_of_lt hi_lt
    calc v (P.coeff i * x ^ i)
        = v (P.coeff i) * v (x ^ i) := map_mul v _ _
      _ ≤ 1 * (v x) ^ i := by
          refine mul_le_mul (hcoeff i) ?_ (apply_nonneg v _) zero_le_one
          rw [map_pow]
      _ = (v x) ^ i := one_mul _
      _ ≤ (v x) ^ (P.natDegree - 1) := pow_le_pow_right₀ hgt.le hi_le
  have hv_pow : v (x ^ P.natDegree) = (v x) ^ P.natDegree := map_pow v x P.natDegree
  have hlt_pow : (v x) ^ (P.natDegree - 1) < (v x) ^ P.natDegree :=
    pow_lt_pow_right₀ hgt (Nat.sub_lt hdeg_pos Nat.one_pos)
  linarith

private lemma ultrametric_tie_of_sum_eq_zero {L : Type*} [CommRing L] (v : MulRingSeminorm L)
    (hv : v.IsUltrametric) (s : Finset ℕ) (f : ℕ → L) (hsum : ∑ i ∈ s, f i = 0)
    {i₀ : ℕ} (hi₀ : i₀ ∈ s) (hpos : 0 < v (f i₀)) :
    ∃ j ∈ s, j ≠ i₀ ∧ v (f i₀) ≤ v (f j) := by
  by_contra h
  push Not at h
  have her : (s.erase i₀).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs1 : s = {i₀} := by
      ext k; constructor
      · intro hk
        by_contra hki
        exact Finset.notMem_empty k
          (hne ▸ Finset.mem_erase.mpr ⟨fun heq ↦ hki (Finset.mem_singleton.mpr heq), hk⟩)
      · intro hk
        rw [Finset.mem_singleton.mp hk]; exact hi₀
    rw [hs1, Finset.sum_singleton] at hsum
    rw [hsum, map_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (s.erase i₀) (fun i ↦ v (f i)) her
  have hj_s : j ∈ s := (Finset.mem_erase.mp hj_mem).2
  have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj_mem).1
  have hlt_j : v (f j) < v (f i₀) := h j hj_s hj_ne
  have hi₀_eq : f i₀ = - ∑ k ∈ s.erase i₀, f k := by
    have hs_split := Finset.add_sum_erase s f hi₀
    rw [hsum] at hs_split
    exact eq_neg_of_add_eq_zero_left hs_split
  have hle : v (f i₀) ≤ v (f j) := by
    rw [hi₀_eq, map_neg_eq_map]
    refine ultrametric_finset_sum_le v hv _ _ (apply_nonneg v _) fun k hk ↦ ?_
    exact hj_max k hk
  linarith

private lemma exists_pow_norm_eq_of_isAlgebraic {K L : Type*} [NormedField K] [Field L]
    [Algebra K L] (v : MulRingSeminorm L) (hv : v.IsUltrametric)
    (F₀ : IntermediateField K L) (halg : Algebra.IsAlgebraic F₀ L)
    (hF₀_norm : ∀ c : F₀, c ≠ 0 → ∃ a : Kˣ, v (c : L) = ‖(a : K)‖)
    {u : L} (hu : u ≠ 0) :
    ∃ (n : ℕ) (c : Kˣ), 0 < n ∧ v u ^ n = ‖(c : K)‖ := by
  have hint : _root_.IsIntegral F₀ u := (halg.isAlgebraic u).isIntegral
  let P : Polynomial F₀ := minpoly F₀ u
  have hP_ne : P ≠ 0 := minpoly.ne_zero hint
  have hP_supp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
  have hsum : ∑ i ∈ P.support, (P.coeff i : L) * u ^ i = 0 := by
    have h0 : Polynomial.aeval u P = 0 := minpoly.aeval F₀ u
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at h0
    simpa [Polynomial.sum_def] using h0
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Finset.exists_max_image P.support (fun i ↦ v ((P.coeff i : L) * u ^ i)) hP_supp
  have hvu_pos : 0 < v u := by
    by_contra hle
    have h0 : v u = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg v u)
    have h1 : v 1 = 0 := by rw [← mul_inv_cancel₀ hu, map_mul, h0, zero_mul]
    exact one_ne_zero ((map_one v).symm.trans h1)
  have hv_pos : ∀ i ∈ P.support, 0 < v ((P.coeff i : L) * u ^ i) := by
    intro i hi
    have hci : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    obtain ⟨a, ha⟩ := hF₀_norm (P.coeff i) hci
    rw [map_mul, ha, map_pow]
    exact mul_pos (norm_pos_iff.mpr a.ne_zero) (pow_pos hvu_pos i)
  obtain ⟨j, hj_mem, hj_ne, hj_ge⟩ :=
    ultrametric_tie_of_sum_eq_zero v hv P.support (fun i ↦ (P.coeff i : L) * u ^ i)
      hsum hi₀_mem (hv_pos i₀ hi₀_mem)
  have heq_ij : v ((P.coeff i₀ : L) * u ^ i₀) = v ((P.coeff j : L) * u ^ j) :=
    le_antisymm hj_ge (hi₀_max j hj_mem)
  obtain ⟨a, ha⟩ := hF₀_norm (P.coeff i₀) (Polynomial.mem_support_iff.mp hi₀_mem)
  obtain ⟨b, hb⟩ := hF₀_norm (P.coeff j) (Polynomial.mem_support_iff.mp hj_mem)
  rw [map_mul, map_mul, ha, hb, map_pow, map_pow] at heq_ij
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · refine ⟨i₀ - j, b * a⁻¹, Nat.sub_pos_of_lt hlt, ?_⟩
    have hpow : v u ^ i₀ = v u ^ j * v u ^ (i₀ - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hpow] at heq_ij
    have hne : v u ^ j ≠ 0 := (pow_pos hvu_pos j).ne'
    have hmul : ‖(a : K)‖ * v u ^ (i₀ - j) = ‖(b : K)‖ :=
      mul_left_cancel₀ hne (by
        calc v u ^ j * (‖(a : K)‖ * v u ^ (i₀ - j))
            = ‖(a : K)‖ * (v u ^ j * v u ^ (i₀ - j)) := by ring
          _ = v u ^ j * ‖(b : K)‖ := by rw [heq_ij, mul_comm])
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr a.ne_zero) (by
      calc ‖(a : K)‖ * v u ^ (i₀ - j) = ‖(b : K)‖ := hmul
        _ = ‖(a : K)‖ * (‖(b : K)‖ * ‖(a : K)‖⁻¹) := by
            rw [mul_comm ‖(b : K)‖, ← mul_assoc,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr a.ne_zero), one_mul])
  · refine ⟨j - i₀, a * b⁻¹, Nat.sub_pos_of_lt hgt, ?_⟩
    have hpow : v u ^ j = v u ^ i₀ * v u ^ (j - i₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hgt.le]
    rw [hpow] at heq_ij
    have hne : v u ^ i₀ ≠ 0 := (pow_pos hvu_pos i₀).ne'
    have hmul : ‖(b : K)‖ * v u ^ (j - i₀) = ‖(a : K)‖ :=
      mul_left_cancel₀ hne (by
        calc v u ^ i₀ * (‖(b : K)‖ * v u ^ (j - i₀))
            = ‖(b : K)‖ * (v u ^ i₀ * v u ^ (j - i₀)) := by ring
          _ = v u ^ i₀ * ‖(a : K)‖ := by rw [← heq_ij, mul_comm])
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr b.ne_zero) (by
      calc ‖(b : K)‖ * v u ^ (j - i₀) = ‖(a : K)‖ := hmul
        _ = ‖(b : K)‖ * (‖(a : K)‖ * ‖(b : K)‖⁻¹) := by
            rw [mul_comm ‖(a : K)‖, ← mul_assoc,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr b.ne_zero), one_mul])

private lemma prime_valuationSubring_eq_bot_or_maximalIdeal {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (I : Ideal (NormedField.valuationSubring K)) [I.IsPrime] :
    I = ⊥ ∨ I = IsLocalRing.maximalIdeal (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) ?_
    obtain ⟨ϖ, hϖ0, hϖ_lt, _⟩ := exists_pseudoUniformizer K
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hx_nu : x ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hxI
    have hx_lt : ‖(x : K)‖ < 1 :=
      NormedField.mem_nonunits_valuationSubring_iff.mp ((IsLocalRing.mem_maximalIdeal x).mp hx_nu)
    have hxK0 : (x : K) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    have hx_pos : 0 < ‖(x : K)‖ := norm_pos_iff.mpr hxK0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx_pos hϖ_lt
    have hdiv_mem : (ϖ : K) ^ n / (x : K) ∈ R := by
      change ‖(ϖ : K) ^ n / (x : K)‖ ≤ 1
      rw [norm_div, norm_pow]
      exact (div_le_one hx_pos).mpr hn.le
    have hϖ_pow : ϖ ^ n ∈ I := by
      have hmul : ϖ ^ n = x * ⟨(ϖ : K) ^ n / (x : K), hdiv_mem⟩ := by
        apply Subtype.ext; push_cast; field_simp [hxK0]
      rw [hmul]
      exact I.mul_mem_right _ hxI
    have hϖI : ϖ ∈ I := Ideal.IsPrime.mem_of_pow_mem ‹_› n hϖ_pow
    intro y hy
    have hy_lt : ‖(y : K)‖ < 1 :=
      NormedField.mem_nonunits_valuationSubring_iff.mp ((IsLocalRing.mem_maximalIdeal y).mp hy)
    have hϖ_pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr hϖ0
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hϖ_pos hy_lt
    have hdiv_mem' : (y : K) ^ m / (ϖ : K) ∈ R := by
      change ‖(y : K) ^ m / (ϖ : K)‖ ≤ 1
      rw [norm_div, norm_pow]
      exact (div_le_one hϖ_pos).mpr hm.le
    have hy_pow : y ^ m ∈ I := by
      have hmul : y ^ m = ϖ * ⟨(y : K) ^ m / (ϖ : K), hdiv_mem'⟩ := by
        apply Subtype.ext; push_cast; field_simp [hϖ0]
      rw [hmul]
      exact I.mul_mem_right _ hϖI
    exact Ideal.IsPrime.mem_of_pow_mem ‹_› m hy_pow

private lemma exists_preimage_of_over_eq_bot {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {z : 𝒳} (hz : ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z).asIdeal = ⊥) :
    ∃ x : X, j x = z := by
  let y : Spec (.of K) := genericPoint (Spec (.of K))
  have hy : (NormedField.specValuationSubringMap K) y =
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z := by
    apply PrimeSpectrum.ext
    rw [hz]
    rw [NormedField.specValuationSubringMap_def]
    change Ideal.comap (NormedField.valuationSubring K).subtype y.asIdeal = ⊥
    have hy0 : y.asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal (Subsingleton.elim y ⟨⊥, Ideal.isPrime_bot⟩)
    rw [hy0]
    exact Ideal.comap_bot_of_injective _ (NormedField.valuationSubring K).subtype_injective
  obtain ⟨q, hq1, _⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  refine ⟨h𝒳.isPullback.isoPullback.inv q, ?_⟩
  change (h𝒳.isPullback.isoPullback.inv ≫ j) q = z
  have hinv : h𝒳.isPullback.isoPullback.inv ≫ j =
      Limits.pullback.fst (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
        (NormedField.specValuationSubringMap K) := by
    rw [Iso.inv_comp_eq, h𝒳.isPullback.isoPullback_hom_fst]
  rw [hinv]
  exact hq1

private lemma stalk_algebraMap_comp_stalkSpecializes {R : Type u} [CommRing R]
    {S : Scheme.{u}} [S.Over (Spec (.of R))] {z w : S} (hsp : z ⤳ w) (c : R) :
    (S.presheaf.stalkSpecializes hsp) (algebraMap R (S.presheaf.stalk w) c) =
      algebraMap R (S.presheaf.stalk z) c := by
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply]
  exact ConcreteCategory.congr_hom
    (S.presheaf.germ_stalkSpecializes (U := ⊤) trivial hsp)
    (Scheme.Modules.baseRingToGlobalSections R S c)

private lemma not_specializes_of_mem_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    {x : X} (hx : x ≠ genericPoint X) :
    ¬ (j x ⤳ η) := by
  intro hsp
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (𝒳.residueField η) := (specialFiberResidueFieldHom K 𝒳 hη.1).toAlgebra
  have htr_pos : 0 < Algebra.trdeg κ (𝒳.residueField η) := by
    rw [hη.2]; exact zero_lt_one
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒳.residueField η)
  have hs_ne : s.Nonempty := by
    by_contra h
    have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have h0 : Algebra.trdeg κ (𝒳.residueField η) = 0 := by
      rw [← hs.cardinalMk_eq_trdeg, he]; simp
    rw [h0] at htr_pos
    exact lt_irrefl 0 htr_pos
  obtain ⟨y₀, hy₀⟩ := hs_ne
  have hy₀_tr : Transcendental κ y₀ := by
    have hind := hs.1
    rw [algebraicIndependent_iff] at hind
    intro halg
    obtain ⟨P, hP0, hPeval⟩ := halg
    let Q : MvPolynomial s κ :=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ⟨y₀, hy₀⟩) P
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hP0
      have hmap := congrArg (MvPolynomial.eval₂ (Polynomial.C : κ →+* Polynomial κ)
        (fun _ : s ↦ Polynomial.X)) hQ0
      have hid_all : ∀ P' : Polynomial κ, MvPolynomial.eval₂ (Polynomial.C : κ →+* Polynomial κ)
          (fun _ : s ↦ Polynomial.X)
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ⟨y₀, hy₀⟩) P') = P' := fun P' ↦ by
        induction P' using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [Polynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
        | monomial n a =>
          simp only [Polynomial.eval₂_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
          exact Polynomial.C_mul_X_pow_eq_monomial
      rw [hid_all P, MvPolynomial.eval₂_zero] at hmap
      exact hmap
    have hQ_eval : MvPolynomial.aeval (Subtype.val : s → 𝒳.residueField η) Q = 0 := by
      have hsub_all : ∀ P' : Polynomial κ, MvPolynomial.aeval (Subtype.val : s → 𝒳.residueField η)
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ⟨y₀, hy₀⟩) P') =
          Polynomial.aeval y₀ P' := fun P' ↦ by
        induction P' using Polynomial.induction_on' with
        | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
        | monomial n a =>
          simp only [Polynomial.eval₂_monomial, map_mul, MvPolynomial.aeval_C, map_pow,
            MvPolynomial.aeval_X, Polynomial.aeval_monomial]
      change MvPolynomial.aeval (Subtype.val : s → 𝒳.residueField η)
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ⟨y₀, hy₀⟩) P) = 0
      rw [hsub_all P, hPeval]
    exact hQ_ne (hind Q hQ_eval)
  obtain ⟨t_stalk, ht_stalk⟩ := Ideal.Quotient.mk_surjective y₀
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have hclosed_x : IsClosed ({x} : Set X) := by
    let cV : Set X := closure ({x} : Set X)
    have hcV_irr : IsIrreducible cV := isIrreducible_singleton.closure
    have hcV_cl : IsClosed cV := isClosed_closure
    have hcV_ne : cV ≠ Set.univ := fun heq ↦ hx <| by
      have hgen_mem : genericPoint X ∈ cV := heq ▸ Set.mem_univ _
      have hsp1 : x ⤳ genericPoint X := specializes_iff_mem_closure.mpr hgen_mem
      have hsp2 : genericPoint X ⤳ x := genericPoint_specializes x
      exact ((hsp2.antisymm hsp1).eq).symm
    have hlt : topologicalKrullDim cV < topologicalKrullDim X :=
      hcV_cl.topologicalKrullDim_lt hcV_ne (Scheme.topologicalKrullDim_ne_top K)
    rw [Scheme.topologicalKrullDim_eq_varietyDim K, hdim] at hlt
    have _ : IrreducibleSpace cV := Subtype.irreducibleSpace hcV_irr
    have hne_irr : Nonempty (IrreducibleCloseds cV) :=
      ⟨⟨closure {⟨x, subset_closure (Set.mem_singleton x)⟩},
        isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have hnonneg : 0 ≤ topologicalKrullDim cV := Order.krullDim_nonneg_iff.mpr hne_irr
    have hle0 : topologicalKrullDim cV ≤ 0 := by
      cases h : topologicalKrullDim cV with
      | bot => exact bot_le
      | coe a =>
        cases ha : a with
        | top => simp [h, ha] at hlt
        | coe m =>
          have hlt_m : (m : ℕ) < 1 := by
            rw [h, ha] at hlt; exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
          have hm0 : m = 0 := by omega
          rw [hm0]; rfl
    have hsub : Subsingleton cV :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp (le_antisymm hle0 hnonneg)
    have heq_set : ({x} : Set X) = cV := Set.Subset.antisymm subset_closure fun z hz ↦ by
      have : (⟨z, hz⟩ : cV) = ⟨x, subset_closure (Set.mem_singleton x)⟩ := hsub.elim _ _
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val this)
    rw [heq_set]; exact hcV_cl
  have hfin_x : FiniteDimensional K (X.residueField x) :=
    Scheme.finiteDimensional_residueField_of_isClosed K hclosed_x
  have halg_x : Algebra.IsAlgebraic K (X.residueField x) := Algebra.IsAlgebraic.of_finite K _
  let ψ : 𝒳.presheaf.stalk η →+* X.residueField x :=
    (X.residue x).hom.comp ((j.stalkMap x).hom.comp (𝒳.presheaf.stalkSpecializes hsp).hom)
  have hψ_R : ∀ c : R, ψ (algebraMap R (𝒳.presheaf.stalk η) c) =
      algebraMap K (X.residueField x) (c : K) := fun c ↦ by
    change (X.residue x) ((j.stalkMap x) ((𝒳.presheaf.stalkSpecializes hsp)
      (algebraMap R (𝒳.presheaf.stalk η) c))) = _
    rw [stalk_algebraMap_comp_stalkSpecializes hsp c]
    have hj_R : (j.stalkMap x) (algebraMap R (𝒳.presheaf.stalk (j x)) c) =
        algebraMap K (X.presheaf.stalk x) (c : K) := by
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
        Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply,
        ← CommRingCat.comp_apply, Scheme.Hom.germ_stalkMap j ⊤ x trivial,
        CommRingCat.comp_apply]
      congr 1
      rw [Scheme.Modules.baseRingToGlobalSections_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
      have hw := congrArg Scheme.Hom.appTop h𝒳.isPullback.w
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hw
      have hc_spec : (NormedField.specValuationSubringMap K).appTop
          ((Scheme.ΓSpecIso (.of R)).inv c) = (Scheme.ΓSpecIso (.of K)).inv (c : K) := by
        rw [NormedField.specValuationSubringMap_def]
        exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom R.subtype)) c).symm
      have htmp := ConcreteCategory.congr_hom hw ((Scheme.ΓSpecIso (.of R)).inv c)
      change j.appTop ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) =
        (X ↘ Spec (.of K)).appTop
          ((NormedField.specValuationSubringMap K).appTop ((Scheme.ΓSpecIso (.of R)).inv c))
        at htmp
      rw [hc_spec] at htmp
      exact htmp
    rw [hj_R, Scheme.algebraMap_stalk_eq_baseRingToStalk]
    exact (RingHom.congr_fun
      (Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk K X x) (c : K)).symm
  have halg_elem : IsAlgebraic K (ψ t_stalk) := (halg_x.isAlgebraic (ψ t_stalk))
  obtain ⟨P, hP0, hPeval⟩ := halg_elem
  have hP_supp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hP_supp
    (fun m ↦ P.coeff m) (fun m hm ↦ Polynomial.mem_support_iff.mp hm)
  let c₀ : K := P.coeff m₀
  have hc₀ : c₀ ≠ 0 := Polynomial.mem_support_iff.mp hm₀
  let coeffQ : ℕ → R := fun m ↦ if hm : m ∈ P.support then ⟨P.coeff m / c₀, hmax m hm⟩ else 0
  let Q : Polynomial R := ∑ m ∈ P.support, Polynomial.monomial m (coeffQ m)
  have hQcoeff : ∀ m, Q.coeff m = coeffQ m := fun m ↦ by
    dsimp only [Q]
    change (Polynomial.lcoeff R m) (∑ x ∈ P.support, Polynomial.monomial x (coeffQ x)) = coeffQ m
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    by_cases hm : m ∈ P.support
    · simp [hm]
    · simp [coeffQ, hm]
  have hQ_m₀ : Q.coeff m₀ = 1 := by
    rw [hQcoeff m₀]
    dsimp only [coeffQ]
    split_ifs
    apply Subtype.ext
    simp [c₀, div_self hc₀]
  have hQ_bar_ne : Q.map (IsLocalRing.residue R) ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun f : Polynomial κ ↦ f.coeff m₀) h0
    rw [Polynomial.coeff_map, hQ_m₀, map_one, Polynomial.coeff_zero] at hc1
    exact one_ne_zero hc1
  have hQ_eval_ψ : Polynomial.eval₂ (algebraMap R (X.residueField x)) (ψ t_stalk) Q = 0 := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hmul : (∑ m ∈ Q.support, algebraMap R (X.residueField x) (Q.coeff m) * ψ t_stalk ^ m) =
        algebraMap K (X.residueField x) c₀⁻¹ *
          Polynomial.aeval (ψ t_stalk) P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun m hm ↦ ?_
      · ext m; constructor
        · intro hm
          have hcm : Q.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
          rw [hQcoeff m] at hcm
          by_contra hms
          exact hcm (by simp [coeffQ, hms])
        · intro hm
          rw [Polynomial.mem_support_iff, hQcoeff m]
          simp only [coeffQ, hm, ↓reduceDIte]
          intro hsub
          have h0 : P.coeff m / c₀ = 0 := congrArg Subtype.val hsub
          exact Polynomial.mem_support_iff.mp hm ((div_eq_zero_iff.mp h0).resolve_right hc₀)
      · have hmP : m ∈ P.support := hm
        rw [hQcoeff m]
        simp only [coeffQ, hmP, ↓reduceDIte]
        change algebraMap K (X.residueField x) (P.coeff m / c₀) * ψ t_stalk ^ m =
          algebraMap K (X.residueField x) c₀⁻¹ *
            (algebraMap K (X.residueField x) (P.coeff m) * ψ t_stalk ^ m)
        rw [div_eq_inv_mul, map_mul, mul_assoc]
    rw [hmul, hPeval, mul_zero]
  let valQ : 𝒳.presheaf.stalk η :=
    Polynomial.eval₂ (algebraMap R (𝒳.presheaf.stalk η)) t_stalk Q
  have hψ_valQ : ψ valQ = 0 := by
    dsimp only [valQ]
    rw [Polynomial.hom_eval₂]
    have hcomp : ψ.comp (algebraMap R (𝒳.presheaf.stalk η)) =
        algebraMap R (X.residueField x) := by
      ext c; exact hψ_R c
    rw [hcomp]
    exact hQ_eval_ψ
  have hmem_max : valQ ∈ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk η) :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ψ) (RingHom.mem_ker.mpr hψ_valQ)
  have hres0 : (𝒳.residue η).hom valQ = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem_max
  have heval_y₀ : Polynomial.aeval y₀ (Q.map (IsLocalRing.residue R)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap κ (𝒳.residueField η)).comp (IsLocalRing.residue R) =
        (𝒳.residue η).hom.comp (algebraMap R (𝒳.presheaf.stalk η)) := by
      ext c
      change specialFiberResidueFieldHom K 𝒳 hη.1 (IsLocalRing.residue R c) = _
      rw [specialFiberResidueFieldHom_residue]; rfl
    have ht_stalk' : (𝒳.residue η).hom t_stalk = y₀ := ht_stalk
    rw [hcomp, ← ht_stalk', ← Polynomial.hom_eval₂]
    exact hres0
  exact hy₀_tr ⟨Q.map (IsLocalRing.residue R), hQ_bar_ne, heval_y₀⟩

private lemma stalk_prime_eq_bot_or_maximalIdeal {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (P : Ideal (𝒳.presheaf.stalk η)) [P.IsPrime]
    (hP_ne : P ≠ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk η)) :
    P = ⊥ := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  let B := 𝒳.presheaf.stalk η
  obtain ⟨_, ⟨U, (hU : IsAffineOpen U), rfl⟩, hηU, _⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨η, hηU⟩
  let Qη : Ideal Γ(𝒳, U) := (hU.primeIdealOf ⟨η, hηU⟩).asIdeal
  have _ : IsLocalization.AtPrime B Qη := hU.isLocalization_stalk ⟨η, hηU⟩
  let P₀ : Ideal Γ(𝒳, U) := P.comap (algebraMap Γ(𝒳, U) B)
  have hP₀_le : P₀ ≤ Qη := by
    intro a ha
    by_contra haQ
    exact Ideal.IsPrime.ne_top ‹_›
      (P.eq_top_of_isUnit_mem ha (IsLocalization.map_units B ⟨a, show a ∈ Qη.primeCompl from haQ⟩))
  let zU : PrimeSpectrum Γ(𝒳, U) := ⟨P₀, inferInstance⟩
  let z : 𝒳 := hU.fromSpec zU
  have hzU : z ∈ U := hU.fromSpec_preimage_self.ge (Set.mem_univ zU)
  have hzP : (hU.primeIdealOf ⟨z, hzU⟩).asIdeal = P₀ :=
    congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective
      (hU.fromSpec_primeIdealOf ⟨z, hzU⟩))
  have hz_sp : z ⤳ η := by
    have hspSpec : zU ⤳ hU.primeIdealOf ⟨η, hηU⟩ :=
      (PrimeSpectrum.le_iff_specializes zU (hU.primeIdealOf ⟨η, hηU⟩)).mp hP₀_le
    simpa only [z, hU.fromSpec_primeIdealOf] using hspSpec.map hU.fromSpec.continuous
  have hP_eq_map : P = P₀.map (algebraMap Γ(𝒳, U) B) := by
    refine le_antisymm ?_ Ideal.map_comap_le
    intro x hx
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Qη.primeCompl x
    have haP : algebraMap Γ(𝒳, U) B a ∈ P := by
      have hm : algebraMap Γ(𝒳, U) B s.1 * IsLocalization.mk' B a s =
          algebraMap Γ(𝒳, U) B a :=
        IsLocalization.mk'_spec' B a s
      rw [← hm]; exact P.mul_mem_left _ hx
    have hu : IsUnit (algebraMap Γ(𝒳, U) B s.1) := IsLocalization.map_units B s
    have hu_inv : algebraMap Γ(𝒳, U) B s.1 * (hu.unit⁻¹ : Bˣ) = 1 := by
      have h := Units.mul_inv hu.unit
      rwa [hu.unit_spec] at h
    have hmk : IsLocalization.mk' B a s =
        (hu.unit⁻¹ : Bˣ) • algebraMap Γ(𝒳, U) B a := by
      apply hu.mul_left_cancel
      change algebraMap Γ(𝒳, U) B s.1 * IsLocalization.mk' B a s =
        algebraMap Γ(𝒳, U) B s.1 * ((hu.unit⁻¹ : Bˣ) * algebraMap Γ(𝒳, U) B a)
      rw [IsLocalization.mk'_spec' B a s, ← mul_assoc, hu_inv, one_mul]
    rw [hmk]
    exact (P₀.map (algebraMap Γ(𝒳, U) B)).smul_mem _ (Ideal.mem_map_of_mem _ haP)
  let zR := (𝒳 ↘ Spec (.of R)) z
  have _ : zR.asIdeal.IsPrime := zR.isPrime
  rcases prime_valuationSubring_eq_bot_or_maximalIdeal zR.asIdeal with hbot | hmax
  · obtain ⟨x, hxj⟩ := exists_preimage_of_over_eq_bot h𝒳 hbot
    by_cases hx_gen : x = genericPoint X
    · have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
      have _ : IsDominant j := isDominant_of_isOpenImmersion_integral j
      have hz_gen : z = genericPoint 𝒳 := by
        rw [← hxj, hx_gen]; exact j.genericPoint_eq_of_isDominant
      have _ : Nonempty U := ⟨⟨z, hzU⟩⟩
      have hP₀_bot : P₀ = ⊥ := by
        rw [← hzP]
        have : (⟨z, hzU⟩ : U) = ⟨genericPoint 𝒳, hz_gen ▸ hzU⟩ := Subtype.ext hz_gen
        rw [this, hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
        rfl
      rw [hP_eq_map, hP₀_bot, Ideal.map_bot]
    · exact absurd (hxj ▸ hz_sp)
        (not_specializes_of_mem_topSpecialFiberPoints h𝒳 hdim hη hx_gen)
  · have hz_sp_pt : (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R :=
      PrimeSpectrum.ext hmax
    have hmax_η : Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) w =
        IsLocalRing.closedPoint R) η :=
      AlgebraicGeometry.GraphCompactification.maximal_specialFiber_of_trdeg_ge K 𝒳 1
        (fun w hw ↦ by
          have := trdeg_residueField_le_varietyDim_of_model K h𝒳 hw
          rwa [hdim, Nat.cast_one] at this)
        hη.1 hη.2.ge
    have hη_le_z : η ≤ z := Scheme.le_iff_specializes.mpr hz_sp
    have hz_le_η : z ≤ η := hmax_η.2 hz_sp_pt hη_le_z
    have hη_sp_z : η ⤳ z := Scheme.le_iff_specializes.mp hz_le_η
    have hz_eq_η : z = η := (hz_sp.antisymm hη_sp_z).eq
    have hP₀_eq : P₀ = Qη := by
      rw [← hzP]
      congr 2
      exact Subtype.ext hz_eq_η
    exfalso
    apply hP_ne
    rw [hP_eq_map, hP₀_eq]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal Qη B

private lemma mem_integralClosure_stalk_of_le_one {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (hsep : ∀ η' ∈ topSpecialFiberPoints K 𝒳, ∀ p q : X.BerkovichAnalytification K,
      reductionCenter h𝒳 p = η' → reductionCenter h𝒳 q = η' → p = q)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (p₀ : X.BerkovichAnalytification K) (hp₀_gen : p₀.point = genericPoint X)
    (hp₀_red : reductionCenter h𝒳 p₀ = η)
    {w : X.functionField}
    (hw_le : p₀.seminorm ((X.residueFieldCongr hp₀_gen.symm).hom
      ((X.residue (genericPoint X)).hom w)) ≤ 1) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    let _ : IsDominant j := isDominant_of_isOpenImmersion_integral j
    let iB : 𝒳.presheaf.stalk η →+* X.functionField :=
      j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk η) 𝒳.functionField)
    w ∈ integralClosure (Subring.closure (iB.range : Set X.functionField)) X.functionField := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsDominant j := isDominant_of_isOpenImmersion_integral j
  let iB : 𝒳.presheaf.stalk η →+* X.functionField :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk η) 𝒳.functionField)
  have hiB : Function.Injective iB :=
    j.functionFieldMap.hom.injective.comp
      (IsFractionRing.injective (𝒳.presheaf.stalk η) 𝒳.functionField)
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  rintro ⟨W, hW_sub⟩
  change w ∈ W
  by_cases hW_top : W = ⊤
  · subst hW_top; trivial
  have hW_mem : ∀ q : 𝒳.presheaf.stalk η, iB q ∈ W := fun q ↦ hW_sub ⟨q, rfl⟩
  have hW_local : ∀ q : 𝒳.presheaf.stalk η,
      IsUnit (⟨iB q, hW_mem q⟩ : W) → IsUnit q := by
    let φ : 𝒳.presheaf.stalk η →+* W := iB.codRestrict W.toSubring hW_mem
    let P : Ideal (𝒳.presheaf.stalk η) := (IsLocalRing.maximalIdeal W).comap φ
    have hP_ne_bot : P ≠ ⊥ := by
      have hne_univ : (W : Set X.functionField) ≠ Set.univ := fun heq ↦ hW_top <| by
        ext z
        rw [Set.ext_iff] at heq
        exact ⟨fun _ ↦ trivial, fun _ ↦ (heq z).mpr trivial⟩
      obtain ⟨z, hzW⟩ := Set.nonempty_compl.mpr hne_univ
      have hz0 : z ≠ 0 := fun h0 ↦ hzW (h0 ▸ W.toSubring.zero_mem)
      have hz_inv : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hzW
      have hz_inv_m : (⟨z⁻¹, hz_inv⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
        have hcoe := congrArg (Subtype.val : W → X.functionField) hu'
        push_cast at hcoe
        have huz : (u : X.functionField) = z :=
          mul_left_cancel₀ (inv_ne_zero hz0) (hcoe.trans (inv_mul_cancel₀ hz0).symm)
        exact hzW (huz ▸ u.2)
      have _ : IsIso j.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j
      let z𝒳 : 𝒳.functionField := (asIso j.functionFieldMap).inv z⁻¹
      have hz𝒳 : j.functionFieldMap.hom z𝒳 = z⁻¹ :=
        ConcreteCategory.congr_hom (asIso j.functionFieldMap).inv_hom_id z⁻¹
      obtain ⟨⟨a_𝒳, s_𝒳⟩, hfrac⟩ :=
        IsLocalization.surj (nonZeroDivisors (𝒳.presheaf.stalk η)) z𝒳
      have hfrac' : z⁻¹ * iB s_𝒳.1 = iB a_𝒳 := by
        have h := congrArg j.functionFieldMap.hom hfrac
        rw [map_mul, hz𝒳] at h
        exact h
      have ha_ne : a_𝒳 ≠ 0 := by
        intro ha0
        rw [ha0, map_zero] at hfrac'
        rcases mul_eq_zero.mp hfrac' with hz_inv0 | hs0
        · exact inv_ne_zero hz0 hz_inv0
        · have hs_inj : iB s_𝒳.1 = 0 → s_𝒳.1 = 0 := fun h0 ↦ hiB (h0.trans (map_zero _).symm)
          exact nonZeroDivisors.ne_zero s_𝒳.2 (hs_inj hs0)
      have haP : a_𝒳 ∈ P := by
        change φ a_𝒳 ∈ IsLocalRing.maximalIdeal W
        have heq_W : φ a_𝒳 = ⟨z⁻¹, hz_inv⟩ * φ s_𝒳.1 := by
          apply Subtype.ext; push_cast; exact hfrac'.symm
        rw [heq_W]
        exact (IsLocalRing.maximalIdeal W).mul_mem_right _ hz_inv_m
      exact fun hbot ↦ ha_ne (by rw [← Ideal.mem_bot, ← hbot]; exact haP)
    have hP_max : P = IsLocalRing.maximalIdeal (𝒳.presheaf.stalk η) := by
      by_contra hne
      exact hP_ne_bot (stalk_prime_eq_bot_or_maximalIdeal h𝒳 hdim hη P hne)
    intro q hqu
    rw [← IsLocalRing.notMem_maximalIdeal, ← hP_max]
    intro hqP
    exact (IsLocalRing.mem_maximalIdeal (φ q)).mp hqP hqu
  obtain ⟨q, hq_gen, hq_val, hq_red⟩ :=
    exists_shilovPoint_of_valuationSubring h𝒳 hη.1 (by dsimp only; rw [hη.2, hdim, Nat.cast_one])
      W hW_mem ⟨hW_local⟩
  have hqp : q = p₀ := hsep η hη q p₀ hq_red hp₀_red
  have hcongr_val : ∀ {x : X} (hx : x = genericPoint X)
      (a : X.residueField (genericPoint X)),
      (hx ▸ a : X.residueField x) = (X.residueFieldCongr hx.symm).hom a := by
    rintro _ rfl a; rfl
  rw [← hq_val w, hcongr_val hq_gen, q.mem_valuationSubring_iff]
  have hcongr : p₀.seminorm ((X.residueFieldCongr hp₀_gen.symm).hom
        ((X.residue (genericPoint X)).hom w)) =
      q.seminorm ((X.residueFieldCongr hq_gen.symm).hom
        ((X.residue (genericPoint X)).hom w)) := by
    subst hqp
    congr 1
  rw [← hcongr]
  exact hw_le

private lemma exists_mvPolynomial_div_of_mem_adjoin {K L : Type*} [Field K] [Field L]
    [Algebra K L] {σ : Type*} {t : σ → L} (ht : AlgebraicIndependent K t)
    {c : L} (hc : c ∈ IntermediateField.adjoin K (Set.range t)) :
    ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ c = MvPolynomial.aeval t P / MvPolynomial.aeval t Q := by
  let S : Subfield L :=
    { carrier := { z : L | ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧
        z = MvPolynomial.aeval t P / MvPolynomial.aeval t Q }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        have ha₁ : MvPolynomial.aeval t Q₁ ≠ 0 :=
          fun h ↦ hQ₁ ((algebraicIndependent_iff.mp ht) Q₁ h)
        have ha₂ : MvPolynomial.aeval t Q₂ ≠ 0 :=
          fun h ↦ hQ₂ ((algebraicIndependent_iff.mp ht) Q₂ h)
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [map_add, map_mul]
        field_simp [ha₁, ha₂]
      neg_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        exact ⟨-P, Q, hQ, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by simp [div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨Q, P, hP, by simp [inv_div]⟩ }
  let S' : IntermediateField K L :=
    { S with algebraMap_mem' := fun a ↦ ⟨MvPolynomial.C a, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin K (Set.range t) ≤ S' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
  exact hle hc

/-- On a branch-separated projective regular curve model `(𝒳, j)`, any rational function
`f ∈ Γ(X, U)` with nonzero generic germ has constant evaluation norm on `red⁻¹(V_η \ F)` for
every `η ∈ topSpecialFiberPoints K 𝒳` and some finite set `F ⊂ 𝒳`. -/
theorem evalNorm_const_on_punctured_component {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsRegular X] [LocallyOfFiniteType (X ↘ Spec (.of K))] (hdim : X.varietyDim K = 1)
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (hsep : ∀ η' ∈ topSpecialFiberPoints K 𝒳, ∀ p q : X.BerkovichAnalytification K,
      reductionCenter h𝒳 p = η' → reductionCenter h𝒳 q = η' → p = q)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (U : X.Opens) (f : Γ(X, U)) (hU_gen : genericPoint X ∈ U)
    (hf0 : let _ : Nonempty U := ⟨⟨genericPoint X, hU_gen⟩⟩; X.germToFunctionField U f ≠ 0) :
    ∃ (p₀ : X.BerkovichAnalytification K) (F : Set 𝒳),
      p₀.point = genericPoint X ∧ reductionCenter h𝒳 p₀ = η ∧ F.Finite ∧
      ∀ q : X.BerkovichAnalytification K,
        reductionCenter h𝒳 q ∈ closure ({η} : Set 𝒳) \ F →
        q.point ∈ U ∧ X.evalNorm K U f q = X.evalNorm K U f p₀ := by
  classical
  have _ : Nonempty U := ⟨⟨genericPoint X, hU_gen⟩⟩
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsDominant j := isDominant_of_isOpenImmersion_integral j
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  obtain ⟨p₀, hp₀_gen, hp₀_red⟩ :=
    exists_shilovPoint_of_trdeg_eq h𝒳 hη.1 (by dsimp only; rw [hη.2, hdim, Nat.cast_one])
  let semiOf : ∀ r : X.BerkovichAnalytification K, r.point = genericPoint X →
      MulRingSeminorm X.functionField := fun r hr ↦
    r.seminorm.comp (((X.residueFieldCongr hr.symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  let vp := semiOf p₀ hp₀_gen
  have hvp_u : vp.IsUltrametric := p₀.isUltrametric.comp _
  let _ : Algebra κ (𝒳.residueField η) := (specialFiberResidueFieldHom K 𝒳 hη.1).toAlgebra
  have htr : Algebra.trdeg κ (𝒳.residueField η) = (X.varietyDim K : Cardinal) := by
    rw [hη.2, hdim, Nat.cast_one]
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
      specialFiberResidueFieldHom K 𝒳 hη.1 (IsLocalRing.residue R c)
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
  have hresFromBase : ∀ (x : X) (c : K),
      X.residueFieldFromBase K x c = algebraMap K (X.residueField x) c := fun x c ↦ by
    rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
    rfl
  have hsemi_ext : ∀ c : K, vp (algebraMap K X.functionField c) = ‖c‖ := fun c ↦ by
    change p₀.seminorm ((X.residueFieldCongr hp₀_gen.symm).hom
      ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c))) = ‖c‖
    have hresK : (X.residue (genericPoint X)).hom (algebraMap K X.functionField c) =
        algebraMap K (X.residueField (genericPoint X)) c := by
      change (X.residue (genericPoint X)) (algebraMap K X.functionField c) = _
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk]
      rfl
    have hmap : (X.residueFieldCongr hp₀_gen.symm).hom
        ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c)) =
        X.residueFieldFromBase K p₀.point c := by
      rw [hresK, hresFromBase]
      have hgen : ∀ {x y : X} (h : x = y),
          (X.residueFieldCongr h).hom (algebraMap K (X.residueField x) c) =
            algebraMap K (X.residueField y) c := by
        rintro x _ rfl; simp
      exact hgen hp₀_gen.symm
    rw [hmap]
    exact p₀.extends_norm c
  have hF₀_norm : ∀ c : F₀, c ≠ 0 → ∃ a : Kˣ, vp (c : X.functionField) = ‖(a : K)‖ := by
    intro c hc0
    obtain ⟨P, Q, hQ0, hcz⟩ := exists_mvPolynomial_div_of_mem_adjoin ht_ind c.2
    have hP0 : P ≠ 0 := fun h0 ↦ hc0 (Subtype.ext (by rw [hcz, h0, map_zero, zero_div]; rfl))
    have hpoly : ∀ (M : MvPolynomial (Fin d) K), M ≠ 0 →
        ∃ a₀ : K, a₀ ≠ 0 ∧ vp (MvPolynomial.aeval t M) = ‖a₀‖ := by
      intro M hM0
      have hsupp : M.support.Nonempty := MvPolynomial.support_nonempty.mpr hM0
      obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hsupp
        (fun m ↦ M.coeff m) (fun m hm ↦ MvPolynomial.mem_support_iff.mp hm)
      let a₀ : K := M.coeff m₀
      have ha₀ : a₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
      let coeffN : (Fin d →₀ ℕ) → R := fun m ↦
        if hm : m ∈ M.support then ⟨M.coeff m / a₀, hmax m hm⟩ else 0
      let N : MvPolynomial (Fin d) R := ∑ m ∈ M.support, MvPolynomial.monomial m (coeffN m)
      have hNcoeff : ∀ m, N.coeff m = coeffN m := fun m ↦ by
        dsimp only [N]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        by_cases hm : m ∈ M.support
        · simp [hm]
        · simp only [hm, ↓reduceIte, ↓reduceDIte, coeffN]
      let q_stalk : 𝒳.presheaf.stalk η :=
        MvPolynomial.eval₂ (algebraMap R (𝒳.presheaf.stalk η)) t_stalk N
      have hq_unit : IsUnit q_stalk := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have hres0 : (𝒳.residue η).hom q_stalk = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
        have heval_y : MvPolynomial.aeval y (MvPolynomial.map (IsLocalRing.residue R) N) = 0 := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          have hcomp : (algebraMap κ (𝒳.residueField η)).comp (IsLocalRing.residue R) =
              (𝒳.residue η).hom.comp (algebraMap R (𝒳.presheaf.stalk η)) := by
            ext r; exact (hF r).symm
          rw [hcomp]
          have hy_eq : y = fun i ↦ (𝒳.residue η).hom (t_stalk i) :=
            funext fun i ↦ (ht_stalk i).symm
          rw [hy_eq, ← MvPolynomial.hom_eval₂]
          exact hres0
        have hN_res0 : MvPolynomial.map (IsLocalRing.residue R) N = 0 :=
          (algebraicIndependent_iff.mp hy_ind) _ heval_y
        have hm₀_eq : (MvPolynomial.map (IsLocalRing.residue R) N).coeff m₀ = 1 := by
          rw [MvPolynomial.coeff_map, hNcoeff m₀]
          dsimp only [coeffN]
          split_ifs
          have h1 : (⟨M.coeff m₀ / a₀, hmax m₀ hm₀⟩ : R) = 1 :=
            Subtype.ext (by simp [a₀, div_self ha₀])
          rw [h1, map_one]
        rw [hN_res0, AddMonoidAlgebra.coeff_zero] at hm₀_eq
        exact zero_ne_one hm₀_eq
      have hM_eq : MvPolynomial.aeval t M = algebraMap K X.functionField a₀ * iB q_stalk := by
        have hN_map : iB q_stalk = MvPolynomial.aeval t (MvPolynomial.map R.subtype N) := by
          dsimp only [q_stalk]
          rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          have hcomp : iB.comp (algebraMap R (𝒳.presheaf.stalk η)) =
              (algebraMap K X.functionField).comp R.subtype := by
            ext r; exact hL r
          rw [hcomp]; rfl
        rw [hN_map, ← MvPolynomial.aeval_C t a₀, ← map_mul]
        congr 1
        ext m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hNcoeff m]
        by_cases hm : m ∈ M.support
        · dsimp only [coeffN]
          split_ifs
          exact (mul_div_cancel₀ _ ha₀).symm
        · dsimp only [coeffN]
          split_ifs
          change M.coeff m = a₀ * (0 : K)
          rw [mul_zero]
          exact MvPolynomial.notMem_support_iff.mp hm
      have hvp_q : vp (iB q_stalk) = 1 := by
        obtain ⟨𝒰, hη𝒰, s, hs⟩ := 𝒳.presheaf.exists_germ_eq q_stalk
        have hq' : IsUnit (𝒳.presheaf.germ 𝒰 η hη𝒰 s) := by rwa [hs]
        have hmem_basic : reductionCenter h𝒳 p₀ ∈ 𝒳.basicOpen s := by
          rw [hp₀_red, Scheme.mem_basicOpen 𝒳 s η hη𝒰]
          exact hq'
        have heval1 := evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳 p₀ s hmem_basic
        have hp₀_mem : p₀.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 (hp₀_red.symm ▸ hη𝒰)
        rw [Scheme.evalNorm_of_mem _ hp₀_mem] at heval1
        have hgen_mem : genericPoint X ∈ j ⁻¹ᵁ 𝒰 := hp₀_gen ▸ hp₀_mem
        have _ : Nonempty 𝒰 := ⟨⟨η, hη𝒰⟩⟩
        have _ : Nonempty (j ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint X, hgen_mem⟩⟩
        have hgerm : iB q_stalk =
            X.presheaf.germ (j ⁻¹ᵁ 𝒰) (genericPoint X) hgen_mem (j.app 𝒰 s) := by
          dsimp only [iB]
          rw [RingHom.comp_apply, ← hs,
            Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hη𝒰 s]
          exact ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap 𝒰) s
        have hev : (X.residueFieldCongr hp₀_gen.symm).hom
            ((X.residue (genericPoint X)).hom (iB q_stalk)) =
            X.evaluation (j ⁻¹ᵁ 𝒰) p₀.point hp₀_mem (j.app 𝒰 s) := by
          rw [hgerm]
          have hgen :
              ∀ {x y : X} (h : x = y) (hx : x ∈ j ⁻¹ᵁ 𝒰) (hy : y ∈ j ⁻¹ᵁ 𝒰),
                X.evaluation (j ⁻¹ᵁ 𝒰) y hy (j.app 𝒰 s) =
                  (X.residueFieldCongr h).hom (X.evaluation (j ⁻¹ᵁ 𝒰) x hx (j.app 𝒰 s)) := by
            rintro x _ rfl _ _; simp
          exact (hgen hp₀_gen.symm hgen_mem hp₀_mem).symm
        change p₀.seminorm ((X.residueFieldCongr hp₀_gen.symm).hom
          ((X.residue (genericPoint X)).hom (iB q_stalk))) = 1
        rw [hev]
        exact heval1
      refine ⟨a₀, ha₀, ?_⟩
      rw [hM_eq, map_mul, hsemi_ext a₀, hvp_q, mul_one]
    obtain ⟨aP, haP0, haP⟩ := hpoly P hP0
    obtain ⟨aQ, haQ0, haQ⟩ := hpoly Q hQ0
    refine ⟨Units.mk0 (aP / aQ) (div_ne_zero haP0 haQ0), ?_⟩
    rw [hcz, seminorm_div_of_field, haP, haQ, Units.val_mk0, norm_div]
  obtain ⟨n, c, hn_pos, hvn⟩ :=
    exists_pow_norm_eq_of_isAlgebraic vp hvp_u F₀ halg_F₀ hF₀_norm hf0
  let u : X.functionField := X.germToFunctionField U f
  let w : X.functionField := u ^ n * (algebraMap K X.functionField (c : K))⁻¹
  have hvp_w : vp w = 1 := by
    change vp (u ^ n * (algebraMap K X.functionField (c : K))⁻¹) = 1
    rw [map_mul, map_pow, hvn]
    have hinv_c : vp (algebraMap K X.functionField (c : K))⁻¹ = ‖(c : K)‖⁻¹ := by
      rw [← map_inv₀, hsemi_ext, norm_inv]
    rw [hinv_c, mul_inv_cancel₀ (norm_ne_zero_iff.mpr c.ne_zero)]
  have hvp_winv : vp w⁻¹ = 1 := by
    have hmul : vp w * vp w⁻¹ = 1 := by
      have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hvp_w; exact zero_ne_one hvp_w
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
    rw [hvp_w, one_mul] at hmul
    exact hmul
  have hw_int : w ∈ integralClosure (Subring.closure (iB.range : Set X.functionField))
      X.functionField :=
    mem_integralClosure_stalk_of_le_one h𝒳 hdim hsep hη p₀ hp₀_gen hp₀_red hvp_w.le
  have hwinv_int : w⁻¹ ∈ integralClosure (Subring.closure (iB.range : Set X.functionField))
      X.functionField :=
    mem_integralClosure_stalk_of_le_one h𝒳 hdim hsep hη p₀ hp₀_gen hp₀_red hvp_winv.le
  let _ : Algebra (𝒳.presheaf.stalk η) X.functionField := iB.toAlgebra
  have hw_intB : _root_.IsIntegral (𝒳.presheaf.stalk η) w :=
    isIntegral_of_isIntegral_subring_range iB (le_of_eq (Subring.closure_eq iB.range)) hw_int
  have hwinv_intB : _root_.IsIntegral (𝒳.presheaf.stalk η) w⁻¹ :=
    isIntegral_of_isIntegral_subring_range iB (le_of_eq (Subring.closure_eq iB.range)) hwinv_int
  obtain ⟨P₁, hP₁_monic, hP₁_eval⟩ := hw_intB
  obtain ⟨P₂, hP₂_monic, hP₂_eval⟩ := hwinv_intB
  obtain ⟨_, ⟨U₀, (hU₀ : IsAffineOpen U₀), rfl⟩, hηU₀, _⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let B := 𝒳.presheaf.stalk η
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨η, hηU₀⟩
  let Qη : Ideal Γ(𝒳, U₀) := (hU₀.primeIdealOf ⟨η, hηU₀⟩).asIdeal
  have _ : IsLocalization.AtPrime B Qη := hU₀.isLocalization_stalk ⟨η, hηU₀⟩
  let n₁ := P₁.natDegree
  let n₂ := P₂.natDegree
  choose num₁ den₁ hfrac₁ using fun i : Fin n₁ ↦
    IsLocalization.exists_mk'_eq Qη.primeCompl (P₁.coeff i.1)
  choose num₂ den₂ hfrac₂ using fun i : Fin n₂ ↦
    IsLocalization.exists_mk'_eq Qη.primeCompl (P₂.coeff i.1)
  let D : Γ(𝒳, U₀) := (∏ i : Fin n₁, (den₁ i).1) * (∏ i : Fin n₂, (den₂ i).1)
  have hD_not : D ∈ Qη.primeCompl :=
    mul_mem (prod_mem fun i _ ↦ (den₁ i).2) (prod_mem fun i _ ↦ (den₂ i).2)
  let 𝒰₀ : 𝒳.Opens := 𝒳.basicOpen D
  have h𝒰₀_le : 𝒰₀ ≤ U₀ := 𝒳.basicOpen_le D
  have hη𝒰₀ : η ∈ 𝒰₀ := by
    rw [Scheme.mem_basicOpen 𝒳 D η hηU₀]
    exact IsLocalization.map_units B ⟨D, hD_not⟩
  have hD_unit : IsUnit (𝒳.presheaf.map (homOfLE h𝒰₀_le).op D) :=
    𝒳.toRingedSpace.isUnit_res_basicOpen D
  have hden₁_unit : ∀ i : Fin n₁, IsUnit (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (den₁ i).1) := by
    intro i
    have hdvd : (den₁ i).1 ∣ D :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    exact isUnit_of_dvd_unit (map_dvd _ hdvd) hD_unit
  have hden₂_unit : ∀ i : Fin n₂, IsUnit (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (den₂ i).1) := by
    intro i
    have hdvd : (den₂ i).1 ∣ D :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    exact isUnit_of_dvd_unit (map_dvd _ hdvd) hD_unit
  let a₁ : Fin n₁ → Γ(𝒳, 𝒰₀) := fun i ↦
    𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₁ i) * ((hden₁_unit i).unit⁻¹ : Γ(𝒳, 𝒰₀)ˣ)
  let a₂ : Fin n₂ → Γ(𝒳, 𝒰₀) := fun i ↦
    𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₂ i) * ((hden₂_unit i).unit⁻¹ : Γ(𝒳, 𝒰₀)ˣ)
  have ha₁_germ : ∀ i : Fin n₁, 𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (a₁ i) = P₁.coeff i.1 := by
    intro i
    rw [← hfrac₁ i]
    have hu_den : IsUnit (algebraMap Γ(𝒳, U₀) B (den₁ i).1) := IsLocalization.map_units B (den₁ i)
    apply hu_den.mul_left_cancel
    change algebraMap Γ(𝒳, U₀) B (den₁ i).1 * 𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (a₁ i) =
      algebraMap Γ(𝒳, U₀) B (den₁ i).1 * IsLocalization.mk' B (num₁ i) (den₁ i)
    rw [IsLocalization.mk'_spec' B (num₁ i) (den₁ i)]
    have hgerm_den : algebraMap Γ(𝒳, U₀) B (den₁ i).1 =
        𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (den₁ i).1) :=
      (TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE h𝒰₀_le) η hη𝒰₀ (den₁ i).1).symm
    have hgerm_num : algebraMap Γ(𝒳, U₀) B (num₁ i) =
        𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₁ i)) :=
      (TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE h𝒰₀_le) η hη𝒰₀ (num₁ i)).symm
    rw [hgerm_den, hgerm_num, ← map_mul]
    congr 1
    dsimp only [a₁]
    rw [← mul_assoc, mul_comm _ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₁ i)), mul_assoc]
    change 𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₁ i) *
      (((hden₁_unit i).unit : Γ(𝒳, 𝒰₀)) * ((hden₁_unit i).unit⁻¹ : Γ(𝒳, 𝒰₀)ˣ)) = _
    rw [Units.mul_inv, mul_one]
  have ha₂_germ : ∀ i : Fin n₂, 𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (a₂ i) = P₂.coeff i.1 := by
    intro i
    rw [← hfrac₂ i]
    have hu_den : IsUnit (algebraMap Γ(𝒳, U₀) B (den₂ i).1) := IsLocalization.map_units B (den₂ i)
    apply hu_den.mul_left_cancel
    change algebraMap Γ(𝒳, U₀) B (den₂ i).1 * 𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (a₂ i) =
      algebraMap Γ(𝒳, U₀) B (den₂ i).1 * IsLocalization.mk' B (num₂ i) (den₂ i)
    rw [IsLocalization.mk'_spec' B (num₂ i) (den₂ i)]
    have hgerm_den : algebraMap Γ(𝒳, U₀) B (den₂ i).1 =
        𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (den₂ i).1) :=
      (TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE h𝒰₀_le) η hη𝒰₀ (den₂ i).1).symm
    have hgerm_num : algebraMap Γ(𝒳, U₀) B (num₂ i) =
        𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₂ i)) :=
      (TopCat.Presheaf.germ_res_apply 𝒳.presheaf (homOfLE h𝒰₀_le) η hη𝒰₀ (num₂ i)).symm
    rw [hgerm_den, hgerm_num, ← map_mul]
    congr 1
    dsimp only [a₂]
    rw [← mul_assoc, mul_comm _ (𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₂ i)), mul_assoc]
    change 𝒳.presheaf.map (homOfLE h𝒰₀_le).op (num₂ i) *
      (((hden₂_unit i).unit : Γ(𝒳, 𝒰₀)) * ((hden₂_unit i).unit⁻¹ : Γ(𝒳, 𝒰₀)ˣ)) = _
    rw [Units.mul_inv, mul_one]
  let U' : X.Opens := X.basicOpen f
  have hU'_le : U' ≤ U := X.basicOpen_le f
  have hU'_gen : genericPoint X ∈ U' := by
    rw [Scheme.mem_basicOpen X f (genericPoint X) hU_gen]
    rw [isUnit_iff_ne_zero]
    intro hgerm0
    apply hf0
    change algebraMap (X.presheaf.stalk (genericPoint X)) X.functionField
      (X.presheaf.germ U (genericPoint X) hU_gen f) = 0
    rw [hgerm0, map_zero]
  have hU'_compl_fin : (U' : Set X)ᶜ.Finite :=
    finite_of_isClosed_not_mem_genericPoint hdim U'.isOpen.isClosed_compl (not_not.mpr hU'_gen)
  let Z_bad : Set 𝒳 := ⋃ x ∈ (U' : Set X)ᶜ, closure ({j x} : Set 𝒳)
  have hZ_bad_cl : IsClosed Z_bad := hU'_compl_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hη_not_bad : η ∉ Z_bad := by
    rw [Set.mem_iUnion₂]
    rintro ⟨x, hx_compl, hcl⟩
    have hx_ne : x ≠ genericPoint X := fun h0 ↦ hx_compl (h0 ▸ hU'_gen)
    exact not_specializes_of_mem_topSpecialFiberPoints h𝒳 hdim hη hx_ne
      (specializes_iff_mem_closure.mpr hcl)
  let Z_excl : Set 𝒳 := (𝒰₀ : Set 𝒳)ᶜ ∪ Z_bad
  have hZ_excl_cl : IsClosed Z_excl := 𝒰₀.isOpen.isClosed_compl.union hZ_bad_cl
  have hη_not_excl : η ∉ Z_excl := fun h ↦ h.elim (fun h0 ↦ h0 hη𝒰₀) hη_not_bad
  obtain ⟨V₀, _, _, ιV₀, _, _, _, hgenV₀, hdimV₀⟩ :=
    exists_integral_specialFiber_component K 𝒳 hη.1
  have hV₀_dim1 : V₀.varietyDim κ = 1 :=
    Nat.cast_injective (hdimV₀.trans hη.2)
  let ZV₀ : Set V₀ := ιV₀ ⁻¹' Z_excl
  have hZV₀_cl : IsClosed ZV₀ := hZ_excl_cl.preimage ιV₀.continuous
  have hZV₀_gen : genericPoint V₀ ∉ ZV₀ := by
    change ιV₀ (genericPoint V₀) ∉ Z_excl
    rw [hgenV₀]
    exact hη_not_excl
  have hZV₀_fin : ZV₀.Finite := finite_of_isClosed_not_mem_genericPoint hV₀_dim1 hZV₀_cl hZV₀_gen
  let F : Set 𝒳 := ιV₀ '' ZV₀
  have hF_fin : F.Finite := hZV₀_fin.image ιV₀
  refine ⟨p₀, F, hp₀_gen, hp₀_red, hF_fin, fun q hq_mem ↦ ?_⟩
  have hq_cl : reductionCenter h𝒳 q ∈ closure ({η} : Set 𝒳) := hq_mem.1
  have hq_not_F : reductionCenter h𝒳 q ∉ F := hq_mem.2
  have hcl_sub_range : closure ({η} : Set 𝒳) ⊆ Set.range ιV₀ :=
    ιV₀.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint V₀, hgenV₀⟩)
  have hq_not_excl : reductionCenter h𝒳 q ∉ Z_excl := by
    intro hbad
    obtain ⟨v, hv⟩ := hcl_sub_range hq_cl
    exact hq_not_F ⟨v, show ιV₀ v ∈ Z_excl from hv ▸ hbad, hv⟩
  have hred_𝒰₀ : reductionCenter h𝒳 q ∈ 𝒰₀ := by
    by_contra hnot
    exact hq_not_excl (Or.inl hnot)
  have hred_not_bad : reductionCenter h𝒳 q ∉ Z_bad := fun hbad ↦ hq_not_excl (Or.inr hbad)
  have hq𝒰₀ : q.point ∈ j ⁻¹ᵁ 𝒰₀ := mem_of_reductionCenter_mem h𝒳 hred_𝒰₀
  have hj_sp : j q.point ⤳ reductionCenter h𝒳 q := by
    rw [specializes_iff_forall_open]
    intro W hW hredW
    exact mem_of_reductionCenter_mem h𝒳 (𝒰 := ⟨W, hW⟩) hredW
  have hqU' : q.point ∈ U' := by
    by_contra hnot
    exact hred_not_bad (Set.mem_iUnion₂.mpr ⟨q.point, hnot, specializes_iff_mem_closure.mp hj_sp⟩)
  have hqU : q.point ∈ U := hU'_le hqU'
  refine ⟨hqU, ?_⟩
  let V : X.Opens := U' ⊓ j ⁻¹ᵁ 𝒰₀
  have hqV : q.point ∈ V := ⟨hqU', hq𝒰₀⟩
  have _ : Nonempty V := ⟨⟨q.point, hqV⟩⟩
  have _ : Nonempty 𝒰₀ := ⟨⟨η, hη𝒰₀⟩⟩
  have _ : Nonempty (j ⁻¹ᵁ 𝒰₀) := ⟨⟨q.point, hq𝒰₀⟩⟩
  let f_U' : Γ(X, U') := X.presheaf.map (homOfLE hU'_le).op f
  have hf_U'_unit : IsUnit f_U' := X.toRingedSpace.isUnit_res_basicOpen f
  let f_V : Γ(X, V) := X.presheaf.map (homOfLE inf_le_left).op f_U'
  have hf_V_unit : IsUnit f_V := hf_U'_unit.map _
  let toV : K →+* Γ(X, V) :=
    (X.presheaf.map (homOfLE le_top).op).hom.comp
      (((X ↘ Spec (.of K)).appTop.hom).comp ((Scheme.ΓSpecIso (.of K)).inv).hom)
  have htoV_ff : ∀ a : K, X.germToFunctionField V (toV a) = algebraMap K X.functionField a := by
    intro a
    dsimp only [toV, RingHom.comp_apply]
    rw [germToFunctionField_res le_top, ← Scheme.Modules.baseRingToGlobalSections_apply K X a,
      ← X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := genericPoint X) trivial,
      ← Scheme.baseRingToStalk_apply, ← Scheme.algebraMap_stalk_eq_baseRingToStalk]
    have hst := Scheme.baseStalkFunctionFieldIsScalarTower (k := K) (X := X) (genericPoint X)
    exact (@IsScalarTower.algebraMap_apply K (X.presheaf.stalk (genericPoint X)) X.functionField
      _ _ _ (Scheme.stalkBaseAlgebra K X (genericPoint X))
      (stalkFunctionFieldAlgebra X (genericPoint X))
      (Scheme.functionFieldBaseAlgebra K X) hst a).symm
  have htoV_ev : ∀ a : K, X.evaluation V q.point hqV (toV a) =
      X.residueFieldFromBase K q.point a := by
    intro a
    dsimp only [toV, RingHom.comp_apply]
    change X.evaluation V q.point hqV (X.presheaf.map (homOfLE le_top).op _) = _
    have hev_top : X.evaluation V q.point hqV (X.presheaf.map (homOfLE le_top).op
        (((X ↘ Spec (.of K)).appTop.hom) ((Scheme.ΓSpecIso (.of K)).inv a))) =
        X.evaluation ⊤ q.point (Opens.mem_top q.point)
          (((X ↘ Spec (.of K)).appTop.hom) ((Scheme.ΓSpecIso (.of K)).inv a)) := by
      simp only [Scheme.evaluation, CommRingCat.hom_comp, RingHom.comp_apply]
      congr 1
      exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) q.point hqV _
    rw [hev_top, Scheme.residueFieldFromBase_eq_Γevaluation]
    rfl
  let w_V : Γ(X, V) := f_V ^ n * toV (c⁻¹ : K)
  let w_V_inv : Γ(X, V) := ((hf_V_unit.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V)) ^ n * toV (c : K)
  have hw_V_mul : w_V * w_V_inv = 1 := by
    dsimp only [w_V, w_V_inv]
    calc (f_V ^ n * toV (c⁻¹ : K)) *
          (((hf_V_unit.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V)) ^ n * toV (c : K))
        = (f_V * ((hf_V_unit.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V))) ^ n *
            (toV (c⁻¹ : K) * toV (c : K)) := by ring
      _ = ((hf_V_unit.unit : Γ(X, V)) * ((hf_V_unit.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V))) ^ n *
            toV ((c⁻¹ : K) * (c : K)) := by
          rw [IsUnit.unit_spec, map_mul]
      _ = 1 := by
          rw [Units.mul_inv, one_pow, inv_mul_cancel₀ c.ne_zero, map_one, mul_one]
  have hf_V_ff : X.germToFunctionField V f_V = u := by
    have _ : Nonempty U' := ⟨⟨q.point, hqU'⟩⟩
    dsimp only [f_V, f_U', u]
    rw [germToFunctionField_res inf_le_left, germToFunctionField_res hU'_le]
  have hw_V_ff : X.germToFunctionField V w_V = w := by
    dsimp only [w_V, w]
    rw [map_mul, map_pow, hf_V_ff, htoV_ff, map_inv₀]
  have hw_V_inv_ff : X.germToFunctionField V w_V_inv = w⁻¹ := by
    have hmul : X.germToFunctionField V w_V * X.germToFunctionField V w_V_inv = 1 := by
      rw [← map_mul, hw_V_mul, map_one]
    rw [hw_V_ff] at hmul
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hvp_w; exact zero_ne_one hvp_w
    exact mul_left_cancel₀ hw0 (hmul.trans (mul_inv_cancel₀ hw0).symm)
  let jtoV : Γ(𝒳, 𝒰₀) →+* Γ(X, V) :=
    (X.presheaf.map (homOfLE (inf_le_right : V ≤ j ⁻¹ᵁ 𝒰₀)).op).hom.comp (j.app 𝒰₀).hom
  have hjtoV_ff : ∀ s : Γ(𝒳, 𝒰₀),
      X.germToFunctionField V (jtoV s) = iB (𝒳.presheaf.germ 𝒰₀ η hη𝒰₀ s) := by
    intro s
    dsimp only [jtoV, RingHom.comp_apply, iB]
    rw [germToFunctionField_res inf_le_right]
    have hg := (ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap 𝒰₀) s).symm
    change X.germToFunctionField (j ⁻¹ᵁ 𝒰₀) (j.app 𝒰₀ s) =
      j.functionFieldMap.hom (𝒳.germToFunctionField 𝒰₀ s) at hg
    rw [hg, Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hη𝒰₀ s]
  have hjtoV_ev : ∀ s : Γ(𝒳, 𝒰₀), q.seminorm (X.evaluation V q.point hqV (jtoV s)) ≤ 1 := by
    intro s
    have hev : X.evaluation V q.point hqV (jtoV s) =
        X.evaluation (j ⁻¹ᵁ 𝒰₀) q.point hq𝒰₀ (j.app 𝒰₀ s) := by
      dsimp only [jtoV, RingHom.comp_apply, Scheme.evaluation, CommRingCat.hom_comp]
      congr 1
      exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_right) q.point hqV
        (j.app 𝒰₀ s)
    have hle := evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳 q s hred_𝒰₀
    rw [X.evalNorm_of_mem _ hq𝒰₀] at hle
    rwa [hev]
  let Q₁ : Polynomial Γ(X, V) :=
    Polynomial.X ^ n₁ + ∑ i : Fin n₁, Polynomial.C (jtoV (a₁ i)) * Polynomial.X ^ (i : ℕ)
  let Q₂ : Polynomial Γ(X, V) :=
    Polynomial.X ^ n₂ + ∑ i : Fin n₂, Polynomial.C (jtoV (a₂ i)) * Polynomial.X ^ (i : ℕ)
  have hQ₁_monic : Q₁.Monic := by
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n₁)).mpr fun i _ ↦ ?_
    calc (Polynomial.C (jtoV (a₁ i)) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (jtoV (a₁ i))).degree + (Polynomial.X ^ (i : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
      _ < n₁ := by simp
  have hQ₂_monic : Q₂.Monic := by
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n₂)).mpr fun i _ ↦ ?_
    calc (Polynomial.C (jtoV (a₂ i)) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (jtoV (a₂ i))).degree + (Polynomial.X ^ (i : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
      _ < n₂ := by simp
  have hQ₁_eval : Polynomial.eval₂ (RingHom.id Γ(X, V)) w_V Q₁ = 0 := by
    apply X.germToFunctionField_injective V
    rw [map_zero, Polynomial.hom_eval₂]
    have hmap : Q₁.map ((X.germToFunctionField V).hom.comp (RingHom.id Γ(X, V))) =
        P₁.map iB := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      have hP₁_eq : P₁ = Polynomial.X ^ n₁ +
          ∑ i : Fin n₁, Polynomial.C (P₁.coeff i.1) * Polynomial.X ^ (i : ℕ) := by
        ext k
        rw [coeff_poly_X_pow_add_fin_sum n₁ (fun i ↦ P₁.coeff i.1) k]
        split_ifs with hk heq
        · rfl
        · exact heq ▸ hP₁_monic.leadingCoeff
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm heq))
      conv_rhs => rw [hP₁_eq]
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp only [RingHom.comp_apply, RingHom.id_apply, hjtoV_ff, ha₁_germ]
    rw [← Polynomial.eval_map, hmap, hw_V_ff, Polynomial.eval_map]
    exact hP₁_eval
  have hQ₂_eval : Polynomial.eval₂ (RingHom.id Γ(X, V)) w_V_inv Q₂ = 0 := by
    apply X.germToFunctionField_injective V
    rw [map_zero, Polynomial.hom_eval₂]
    have hmap : Q₂.map ((X.germToFunctionField V).hom.comp (RingHom.id Γ(X, V))) =
        P₂.map iB := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      have hP₂_eq : P₂ = Polynomial.X ^ n₂ +
          ∑ i : Fin n₂, Polynomial.C (P₂.coeff i.1) * Polynomial.X ^ (i : ℕ) := by
        ext k
        rw [coeff_poly_X_pow_add_fin_sum n₂ (fun i ↦ P₂.coeff i.1) k]
        split_ifs with hk heq
        · rfl
        · exact heq ▸ hP₂_monic.leadingCoeff
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm heq))
      conv_rhs => rw [hP₂_eq]
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp only [RingHom.comp_apply, RingHom.id_apply, hjtoV_ff, ha₂_germ]
    rw [← Polynomial.eval_map, hmap, hw_V_inv_ff, Polynomial.eval_map]
    exact hP₂_eval
  let evQ₁ := Q₁.map (X.evaluation V q.point hqV).hom
  have hevQ₁_monic : evQ₁.Monic := hQ₁_monic.map _
  have hevQ₁_eval : evQ₁.eval (X.evaluation V q.point hqV w_V) = 0 := by
    dsimp only [evQ₁]
    rw [Polynomial.eval_map]
    have h := congrArg (X.evaluation V q.point hqV) hQ₁_eval
    rw [map_zero, Polynomial.hom_eval₂] at h
    simpa only [RingHom.comp_id] using h
  have hevQ₁_coeff : ∀ i, q.seminorm (evQ₁.coeff i) ≤ 1 := by
    intro i
    dsimp only [evQ₁, Q₁]
    rw [Polynomial.coeff_map, coeff_poly_X_pow_add_fin_sum n₁ (fun k ↦ jtoV (a₁ k)) i]
    split_ifs
    · exact hjtoV_ev _
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]; exact zero_le_one
  have hw_le : q.seminorm (X.evaluation V q.point hqV w_V) ≤ 1 :=
    ultrametric_root_le_one q.seminorm q.isUltrametric evQ₁ hevQ₁_monic hevQ₁_coeff _ hevQ₁_eval
  let evQ₂ := Q₂.map (X.evaluation V q.point hqV).hom
  have hevQ₂_monic : evQ₂.Monic := hQ₂_monic.map _
  have hevQ₂_eval : evQ₂.eval (X.evaluation V q.point hqV w_V_inv) = 0 := by
    dsimp only [evQ₂]
    rw [Polynomial.eval_map]
    have h := congrArg (X.evaluation V q.point hqV) hQ₂_eval
    rw [map_zero, Polynomial.hom_eval₂] at h
    simpa only [RingHom.comp_id] using h
  have hevQ₂_coeff : ∀ i, q.seminorm (evQ₂.coeff i) ≤ 1 := by
    intro i
    dsimp only [evQ₂, Q₂]
    rw [Polynomial.coeff_map, coeff_poly_X_pow_add_fin_sum n₂ (fun k ↦ jtoV (a₂ k)) i]
    split_ifs
    · exact hjtoV_ev _
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]; exact zero_le_one
  have hwinv_le : q.seminorm (X.evaluation V q.point hqV w_V_inv) ≤ 1 :=
    ultrametric_root_le_one q.seminorm q.isUltrametric evQ₂ hevQ₂_monic hevQ₂_coeff _ hevQ₂_eval
  have hw_eq1 : q.seminorm (X.evaluation V q.point hqV w_V) = 1 := by
    have hmul : q.seminorm (X.evaluation V q.point hqV w_V) *
        q.seminorm (X.evaluation V q.point hqV w_V_inv) = 1 := by
      rw [← map_mul, ← map_mul, hw_V_mul, map_one, map_one]
    have hge1 : 1 ≤ q.seminorm (X.evaluation V q.point hqV w_V) := by
      by_contra hlt
      have hlt' : q.seminorm (X.evaluation V q.point hqV w_V) < 1 := not_le.mp hlt
      have hmul_lt : q.seminorm (X.evaluation V q.point hqV w_V) *
          q.seminorm (X.evaluation V q.point hqV w_V_inv) < 1 :=
        calc q.seminorm (X.evaluation V q.point hqV w_V) *
              q.seminorm (X.evaluation V q.point hqV w_V_inv)
            ≤ q.seminorm (X.evaluation V q.point hqV w_V) * 1 :=
              mul_le_mul_of_nonneg_left hwinv_le (apply_nonneg _ _)
          _ = q.seminorm (X.evaluation V q.point hqV w_V) := mul_one _
          _ < 1 := hlt'
      exact hmul_lt.ne hmul
    exact le_antisymm hw_le hge1
  have hq_pow : X.evalNorm K U f q ^ n * ‖(c : K)‖⁻¹ = 1 := by
    have hev_w : X.evalNorm K V w_V q = 1 := by
      rw [X.evalNorm_of_mem w_V hqV]
      exact hw_eq1
    have hev_split : X.evalNorm K V w_V q = X.evalNorm K U f q ^ n * ‖(c : K)‖⁻¹ := by
      dsimp only [w_V]
      have hpow_norm : ∀ m : ℕ, X.evalNorm K V (f_V ^ m) q = X.evalNorm K V f_V q ^ m :=
        fun m ↦ by
          induction m with
          | zero => simp [X.evalNorm_of_mem _ hqV]
          | succ k ih => rw [pow_succ, pow_succ, X.evalNorm_mul, ih]
      rw [X.evalNorm_mul, hpow_norm n, X.evalNorm_res inf_le_left f_U' hqV,
        X.evalNorm_res hU'_le f hqU', X.evalNorm_of_mem (toV (c⁻¹ : K)) hqV, htoV_ev,
        q.extends_norm, norm_inv]
    rwa [hev_split] at hev_w
  have hp₀_pow : X.evalNorm K U f p₀ ^ n = ‖(c : K)‖ := by
    have hgen_eval : vp u = X.evalNorm K U f p₀ := by
      rw [X.evalNorm_of_mem f (hp₀_gen ▸ hU_gen)]
      have hgen :
          ∀ {x y : X} (h : x = y) (hx : x ∈ U) (hy : y ∈ U),
            X.evaluation U y hy f = (X.residueFieldCongr h).hom (X.evaluation U x hx f) := by
        rintro x _ rfl _ _; simp
      change p₀.seminorm ((X.residueFieldCongr hp₀_gen.symm).hom
        ((X.residue (genericPoint X)).hom (X.germToFunctionField U f))) = _
      congr 1
      exact (hgen hp₀_gen.symm hU_gen (hp₀_gen ▸ hU_gen)).symm
    rw [← hgen_eval]
    exact hvn
  have hpow_eq : X.evalNorm K U f q ^ n = X.evalNorm K U f p₀ ^ n := by
    rw [hp₀_pow]
    have hc_ne : (‖(c : K)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
    calc X.evalNorm K U f q ^ n
        = X.evalNorm K U f q ^ n * ‖(c : K)‖⁻¹ * ‖(c : K)‖ := by
          rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
      _ = 1 * ‖(c : K)‖ := by rw [hq_pow]
      _ = ‖(c : K)‖ := one_mul _
  exact (pow_left_inj₀ (X.evalNorm_nonneg U f q) (X.evalNorm_nonneg U f p₀) hn_pos.ne').mp
    hpow_eq

/-- On a proper flat model `(𝒳, j)` of a 1D integral `K`-curve `X`, for any `η ∈
topSpecialFiberPoints K 𝒳` and any open `A ⊆ X` containing `genericPoint X`, there is a finite
subset `F ⊂ 𝒳` such that `red q ∈ closure {η} \ F → q.point ∈ A`. -/
theorem exists_punctured_component_mem_open {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    (hdim : X.varietyDim K = 1)
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (A : X.Opens) (hA_gen : genericPoint X ∈ A) :
    ∃ F : Set 𝒳, F.Finite ∧
      ∀ q : X.BerkovichAnalytification K,
        reductionCenter h𝒳 q ∈ closure ({η} : Set 𝒳) \ F → q.point ∈ A := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsDominant j := isDominant_of_isOpenImmersion_integral j
  let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  let _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have hA_compl_fin : (A : Set X)ᶜ.Finite :=
    finite_of_isClosed_not_mem_genericPoint hdim A.isOpen.isClosed_compl (not_not.mpr hA_gen)
  let Z_bad : Set 𝒳 := ⋃ x ∈ (A : Set X)ᶜ, closure ({j x} : Set 𝒳)
  have hZ_bad_cl : IsClosed Z_bad := hA_compl_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hη_not_bad : η ∉ Z_bad := by
    rw [Set.mem_iUnion₂]
    rintro ⟨x, hx_compl, hcl⟩
    have hx_ne : x ≠ genericPoint X := fun h0 ↦ hx_compl (h0 ▸ hA_gen)
    exact not_specializes_of_mem_topSpecialFiberPoints h𝒳 hdim hη hx_ne
      (specializes_iff_mem_closure.mpr hcl)
  obtain ⟨V₀, _, _, ιV₀, _, _, _, hgenV₀, hdimV₀⟩ :=
    exists_integral_specialFiber_component K 𝒳 hη.1
  have hV₀_dim1 : V₀.varietyDim κ = 1 :=
    Nat.cast_injective (hdimV₀.trans hη.2)
  let ZV₀ : Set V₀ := ιV₀ ⁻¹' Z_bad
  have hZV₀_cl : IsClosed ZV₀ := hZ_bad_cl.preimage ιV₀.continuous
  have hZV₀_gen : genericPoint V₀ ∉ ZV₀ := by
    change ιV₀ (genericPoint V₀) ∉ Z_bad
    rw [hgenV₀]
    exact hη_not_bad
  have hZV₀_fin : ZV₀.Finite := finite_of_isClosed_not_mem_genericPoint hV₀_dim1 hZV₀_cl hZV₀_gen
  refine ⟨ιV₀ '' ZV₀, hZV₀_fin.image ιV₀, fun q hq_mem ↦ ?_⟩
  have hcl_sub_range : closure ({η} : Set 𝒳) ⊆ Set.range ιV₀ :=
    ιV₀.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint V₀, hgenV₀⟩)
  have hq_not_bad : reductionCenter h𝒳 q ∉ Z_bad := by
    intro hbad
    obtain ⟨v, hv⟩ := hcl_sub_range hq_mem.1
    exact hq_mem.2 ⟨v, show ιV₀ v ∈ Z_bad from hv ▸ hbad, hv⟩
  have hj_sp : j q.point ⤳ reductionCenter h𝒳 q := by
    rw [specializes_iff_forall_open]
    intro W hW hredW
    exact mem_of_reductionCenter_mem h𝒳 (𝒰 := ⟨W, hW⟩) hredW
  by_contra hnot
  exact hq_not_bad (Set.mem_iUnion₂.mpr ⟨q.point, hnot, specializes_iff_mem_closure.mp hj_sp⟩)

end AlgebraicGeometry.CurvePunctured
