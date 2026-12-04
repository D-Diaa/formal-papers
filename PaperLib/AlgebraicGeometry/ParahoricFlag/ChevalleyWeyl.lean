/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleySmooth
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Weyl
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl

/-!
# Weyl-Word Kernel and Simply-Connected Bruhat Decomposition

For a valid Dynkin type `t` and Chevalley datum `D : t.ChevalleyDatum ht`, this module proves:

1. **Weyl-word kernel over `ℤ`**: every simple-Weyl word spelling `1` in the finite Weyl group
   lies in `(D.torusPoints ℤ).range`, hence `ker (D.weylProjection F) = (D.torusPoints F).range`
   over every field `F`.
2. **Simply-connected Bruhat decomposition for `G_elem`**: every element of the root-generated
   subgroup `chevalleyElemPoints D F` factors as `u₁ * w(l) * t_sc * u₂` with `t_sc` in the
   coroot-generated torus `chevalleyScTorusPoints D F`.

## Main declarations

* `AlgebraicGeometry.Parahoric.weylWordElem`,
  `AlgebraicGeometry.Parahoric.weylWordElem_mem_chevalleyBigCell_iff`,
  `AlgebraicGeometry.Parahoric.weylWordElem_eq_one_of_mem_borelSubgroup`,
  `AlgebraicGeometry.Parahoric.weylWordElem_mem_torusPoints_int_of_eq_one`,
  `AlgebraicGeometry.Parahoric.weylWordElem_mem_torusPoints_of_eq_one`,
  `AlgebraicGeometry.Parahoric.mem_ker_weylProjection_iff`: simple-Weyl words, their big-cell
  criterion, the integral Weyl-word kernel theorem, and identification of `ker (D.weylProjection F)`
  with `(D.torusPoints F).range`.
* `AlgebraicGeometry.Parahoric.chevalley_torusPoints_injective`: injectivity of the torus
  parametrization `D.torusPoints A`.
* `AlgebraicGeometry.Parahoric.chevalleyElemPoints`,
  `AlgebraicGeometry.Parahoric.chevalleyScTorusPoints`,
  `AlgebraicGeometry.Parahoric.chevalleyScBorel`,
  `AlgebraicGeometry.Parahoric.chevalleyScWeylSubgroup`: elementary Chevalley subgroup,
  coroot-generated torus, simply-connected Borel subgroup, and simply-connected Weyl subgroup.
* `AlgebraicGeometry.Parahoric.chevalleyElemPoints_normal`,
  `AlgebraicGeometry.Parahoric.weylElement_mem_normalizer_chevalleyScTorusPoints`,
  `AlgebraicGeometry.Parahoric.mem_chevalleyElemPoints_iff_exists_scBruhat`: normality of
  `chevalleyElemPoints D F` and its simply-connected Bruhat decomposition over every field `F`.
* `AlgebraicGeometry.Parahoric.nontrivial_chevalleyElemPoints`: non-vacuity witness showing
  `chevalleyElemPoints D A` is nontrivial over every nontrivial commutative ring `A`.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType
open scoped Matrix

namespace AlgebraicGeometry.Parahoric

universe u v

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Weyl-Word Kernel over `ℤ` and `ker (D.weylProjection F)` -/

section WeylKernel

/-- Product of pinned simple Weyl representatives `n_{α_i}(1)` along a word `l`. -/
noncomputable def weylWordElem (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l : List (Fin t.rank)) : D.points A :=
  (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod

/-- The simple-Weyl word element associated to the empty word is `1`. -/
@[simp]
theorem weylWordElem_nil (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    weylWordElem D A [] = 1 := by
  simp [weylWordElem]

/-- Prepending a simple reflection index `i` to a word `l` left-multiplies `weylWordElem D A l` by
`D.weylElement (t.simpleIndex ht i) A 1`. -/
@[simp]
theorem weylWordElem_cons (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (i : Fin t.rank) (l : List (Fin t.rank)) :
    weylWordElem D A (i :: l) = D.weylElement (t.simpleIndex ht i) A 1 * weylWordElem D A l := by
  simp [weylWordElem]

/-- `weylWordElem D A` sends list concatenation `l₁ ++ l₂` to multiplication in `D.points A`. -/
@[simp]
theorem weylWordElem_append (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l₁ l₂ : List (Fin t.rank)) :
    weylWordElem D A (l₁ ++ l₂) = weylWordElem D A l₁ * weylWordElem D A l₂ := by
  simp [weylWordElem]

/-- Definitional unfolding of `weylWordElem D A l` as the product of pinned simple Weyl
representatives `D.weylElement (t.simpleIndex ht i) A 1` along `l`. -/
theorem weylWordElem_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l : List (Fin t.rank)) :
    weylWordElem D A l = (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod := by
  rfl

/-- An element `n : D.points A` lies in `D.weylSubgroup A` if and only if it factors as
`weylWordElem D A l * D.torusPoints A s` for some word `l` and torus parameter `s`. -/
theorem mem_weylSubgroup_iff_exists_weylWordElem_mul_torus (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (n : D.points A) :
    n ∈ D.weylSubgroup A ↔
      ∃ (l : List (Fin t.rank)) (s : Fin t.rank → Aˣ),
        n = weylWordElem D A l * D.torusPoints A s :=
  mem_weylSubgroup_iff_exists_word_mul_torus D A n

/-- Over any commutative ring `A`, the torus parametrization
`D.torusPoints A : (Fin t.rank → Aˣ) →* D.points A` is injective. -/
theorem chevalley_torusPoints_injective (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Function.Injective (D.torusPoints A) := by
  intro s₁ s₂ h
  apply eq_of_span_eq_top_of_torusCharacter_eq D.span_range_coordinateWeight_eq_top
  intro j
  apply Units.ext
  have hj := congrArg (fun g : D.points A =>
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) j j) h
  simpa only [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    TauCeti.diagGL_coe, Matrix.diagonal_apply_eq] using hj

/-- Every simple-Weyl word element `weylWordElem D A l` lies in `D.weylSubgroup A`. -/
theorem weylWordElem_mem_weylSubgroup (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l : List (Fin t.rank)) :
    weylWordElem D A l ∈ D.weylSubgroup A := by
  induction l with
  | nil => simp [weylWordElem]
  | cons i l ih =>
    rw [weylWordElem_cons]
    exact Subgroup.mul_mem _ (D.weylElement_mem_weylSubgroup A i) ih

/-- Applying `Matrix.GeneralLinearGroup.map φ` to `weylWordElem D A l` along a ring homomorphism
`φ : A →+* B` yields `weylWordElem D B l`. -/
theorem map_weylWordElem (D : t.ChevalleyDatum ht) {A : Type v} {B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (l : List (Fin t.rank)) :
    Matrix.GeneralLinearGroup.map φ
        ((weylWordElem D A l : Matrix.GeneralLinearGroup (Fin D.dim) A)) =
      (weylWordElem D B l : Matrix.GeneralLinearGroup (Fin D.dim) B) := by
  induction l with
  | nil => simp [weylWordElem]
  | cons i l ih =>
    simp only [weylWordElem_cons, Subgroup.coe_mul, map_mul, ih]
    rw [D.map_weylElement φ (t.simpleIndex ht i) 1, map_one]

/-- Over any field `F`, the Weyl projection maps `weylWordElem D F l` to the finite Weyl group
word product `t.geckWeylWordProd ht l`. -/
@[simp]
theorem weylProjection_weylWordElem (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (l : List (Fin t.rank)) :
    D.weylProjection F ⟨weylWordElem D F l, weylWordElem_mem_weylSubgroup D F l⟩ =
      t.geckWeylWordProd ht l := by
  induction l with
  | nil =>
    have h1 : (⟨weylWordElem D F [], weylWordElem_mem_weylSubgroup D F []⟩ :
        D.weylSubgroup F) = 1 := by
      apply Subtype.ext; simp [weylWordElem]
    rw [h1, map_one, geckWeylWordProd_nil]
  | cons i l ih =>
    have hmul : (⟨weylWordElem D F (i :: l), weylWordElem_mem_weylSubgroup D F (i :: l)⟩ :
        D.weylSubgroup F) =
        ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩ *
        ⟨weylWordElem D F l, weylWordElem_mem_weylSubgroup D F l⟩ := by
      apply Subtype.ext; simp [weylWordElem_cons]
    rw [hmul, map_mul, D.weylProjection_weylElement F i, ih, geckWeylWordProd_cons]

/-- Weight-rank equivalence `Set.range D.weight ≃ Set.range (chevalleyWeightRank D)` compatible
with `chevalleyWeightRank`. -/
private noncomputable def chevalleyWeightRangeEquiv (D : t.ChevalleyDatum ht) :
    Set.range D.weight ≃ Set.range (chevalleyWeightRank D) where
  toFun μ := ⟨chevalleyWeightRank D μ.2.choose, Set.mem_range_self _⟩
  invFun a := ⟨D.weight a.2.choose, Set.mem_range_self _⟩
  left_inv μ := by
    apply Subtype.ext
    let b : Set.range (chevalleyWeightRank D) :=
      ⟨chevalleyWeightRank D μ.2.choose, Set.mem_range_self _⟩
    have h1 : chevalleyWeightRank D b.2.choose = chevalleyWeightRank D μ.2.choose :=
      b.2.choose_spec
    have h2 : D.weight b.2.choose = D.weight μ.2.choose :=
      (chevalleyWeightRank_eq_iff D _ _).mp h1
    exact h2.trans μ.2.choose_spec
  right_inv a := by
    apply Subtype.ext
    let μ : Set.range D.weight := ⟨D.weight a.2.choose, Set.mem_range_self _⟩
    have h1 : D.weight μ.2.choose = D.weight a.2.choose := μ.2.choose_spec
    have h2 : chevalleyWeightRank D μ.2.choose = chevalleyWeightRank D a.2.choose :=
      (chevalleyWeightRank_eq_iff D _ _).mpr h1
    exact h2.trans a.2.choose_spec

private theorem chevalleyWeightRangeEquiv_apply (D : t.ChevalleyDatum ht) (j : Fin D.dim) :
    (chevalleyWeightRangeEquiv D ⟨D.weight j, Set.mem_range_self j⟩).1 =
      chevalleyWeightRank D j := by
  let μ : Set.range D.weight := ⟨D.weight j, Set.mem_range_self j⟩
  exact (chevalleyWeightRank_eq_iff D _ _).mpr μ.2.choose_spec

private theorem det_toSquareBlockProp_congr {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) {p q : n → Prop}
    [dp : DecidablePred p] [dq : DecidablePred q] (h : p = q) :
    (M.toSquareBlockProp p).det = (M.toSquareBlockProp q).det := by
  subst h
  cases Subsingleton.elim dp dq
  rfl

/-- A simple-Weyl word lies in the open big cell over a nontrivial ring if and only if it spells
the identity in the finite Weyl group. -/
theorem weylWordElem_mem_chevalleyBigCell_iff (D : t.ChevalleyDatum ht) (A : Type v)
    [CommRing A] [Nontrivial A] (l : List (Fin t.rank)) :
    weylWordElem D A l ∈ chevalleyBigCell D A ↔ t.geckWeylWordProd ht l = 1 := by
  rw [mem_chevalleyBigCell_iff_isUnit_denom, eval_chevalleyBigCellDenom_of_point,
    IsUnit.prod_univ_iff]
  have hiff := D.isUnit_leading_weight_minors_weylWord_iff l A (chevalleyWeightRangeEquiv D)
  rw [← hiff]
  constructor
  · intro h ⟨a, i, hi⟩
    have hpred : (fun j => chevalleyWeightRangeEquiv D ⟨D.weight j, Set.mem_range_self j⟩ ≤
        ⟨a, i, hi⟩) = (fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i) := by
      ext j
      change (chevalleyWeightRangeEquiv D ⟨D.weight j, Set.mem_range_self j⟩).1 ≤ a ↔ _
      rw [chevalleyWeightRangeEquiv_apply, ← hi]
    rw [det_toSquareBlockProp_congr _ hpred]
    simpa only [weylWordElem] using h i
  · intro h i
    have hpred : (fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i) =
        (fun j => chevalleyWeightRangeEquiv D ⟨D.weight j, Set.mem_range_self j⟩ ≤
          ⟨chevalleyWeightRank D i, i, rfl⟩) := by
      ext j
      change _ ↔ (chevalleyWeightRangeEquiv D ⟨D.weight j, Set.mem_range_self j⟩).1 ≤
        chevalleyWeightRank D i
      rw [chevalleyWeightRangeEquiv_apply]
    simpa only [weylWordElem, det_toSquareBlockProp_congr _ hpred] using
      h ⟨chevalleyWeightRank D i, i, rfl⟩

/-- If a simple-Weyl word lies in the Borel subgroup over a field, it spells `1` in `W`. -/
theorem weylWordElem_eq_one_of_mem_borelSubgroup (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    {l : List (Fin t.rank)} (hl : weylWordElem D F l ∈ D.borelSubgroup F) :
    t.geckWeylWordProd ht l = 1 := by
  rw [← weylWordElem_mem_chevalleyBigCell_iff D F l, mem_chevalleyBigCell_iff]
  obtain ⟨u, hu, s, hEq⟩ := (D.mem_borelSubgroup_iff F).mp hl
  refine ⟨1, Subgroup.one_mem _, s,
    (D.torusPoints F s)⁻¹ * u * D.torusPoints F s, ?_, by rw [← hEq]; group⟩
  have hs_inv : (D.torusPoints F s)⁻¹ ∈ (D.torusPoints F).range :=
    ⟨s⁻¹, map_inv (D.torusPoints F) s⟩
  exact (Subgroup.mem_normalizer_iff.mp
    (D.range_torusPoints_le_normalizer_positivePoints F hs_inv) u).mp (by simpa using hu)

private theorem weylWordElem_blockDiag_rat (D : t.ChevalleyDatum ht) {l : List (Fin t.rank)}
    (hl : t.geckWeylWordProd ht l = 1) {j k : Fin D.dim} (hjk : D.weight j ≠ D.weight k) :
    (((weylWordElem D ℚ l : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
      Matrix (Fin D.dim) (Fin D.dim) ℚ)) j k = 0 := by
  have hproj :
      D.weylProjection ℚ ⟨weylWordElem D ℚ l, weylWordElem_mem_weylSubgroup D ℚ l⟩ = 1 :=
    (weylProjection_weylWordElem D ℚ l).trans hl
  have hcomm := (D.weylProjection_eq_one_iff ℚ
    ⟨weylWordElem D ℚ l, weylWordElem_mem_weylSubgroup D ℚ l⟩).mp hproj
  have hne : ∃ r : Fin t.rank, D.weight j r ≠ D.weight k r := by
    by_contra hall; push Not at hall; exact hjk (funext hall)
  obtain ⟨r, hr⟩ := hne
  let s : Fin t.rank → ℚˣ := fun i => if i = r then Units.mk0 2 (by norm_num) else 1
  have hmat := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim) ℚ =>
    (M : Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) (hcomm s)
  simp only [Units.val_mul, diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmat
  have hchar : torusCharacter s (D.weight j) ≠ torusCharacter s (D.weight k) := by
    have hval (w : Fin t.rank → ℤ) :
        (torusCharacter s w : ℚ) = (2 : ℚ) ^ (w r) := by
      rw [torusCharacter_def, ← Units.coeHom_apply, map_prod,
        Finset.prod_eq_single r (fun i _ hir => by simp [s, hir]) (by simp)]
      simp [s]
    intro heq
    have h2 : (2 : ℚ) ^ (D.weight j r) = (2 : ℚ) ^ (D.weight k r) := by
      rw [← hval, ← hval, heq]
    have hpow : ∀ a b : ℤ, (2 : ℚ) ^ a = (2 : ℚ) ^ b → a = b := by
      intro a b hab
      have hpos : (1 : ℚ) < 2 := by norm_num
      exact (zpow_right_strictMono₀ hpos).injective hab
    exact hr (hpow _ _ h2)
  have hsub : ((torusCharacter s (D.weight k) : ℚ) - (torusCharacter s (D.weight j) : ℚ)) *
      (((weylWordElem D ℚ l : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ)) j k = 0 := by
    linear_combination hmat
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Units.val_injective.ne hchar.symm))

/-- A simple-Weyl word spelling `1` in `W` lies in `(D.torusPoints ℚ).range`. -/
private theorem weylWordElem_mem_torusPoints_rat_of_eq_one (D : t.ChevalleyDatum ht)
    {l : List (Fin t.rank)} (hl : t.geckWeylWordProd ht l = 1) :
    weylWordElem D ℚ l ∈ (D.torusPoints ℚ).range := by
  have hbc : weylWordElem D ℚ l ∈ chevalleyBigCell D ℚ :=
    (weylWordElem_mem_chevalleyBigCell_iff D ℚ l).mpr hl
  obtain ⟨uNeg, huNeg, s, uPos, huPos, hEq⟩ := (mem_chevalleyBigCell_iff D ℚ _).mp hbc
  have hNeg_inv : uNeg⁻¹ ∈ chevalleyNegPoints D ℚ := Subgroup.inv_mem _ huNeg
  have hL_tri : Matrix.BlockTriangular
      ((((uNeg⁻¹ * weylWordElem D ℚ l : D.points ℚ) :
        Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ)) (OrderDual.toDual ∘ chevalleyWeightRank D) := by
    intro j k hjk
    have hjk' : chevalleyWeightRank D j < chevalleyWeightRank D k :=
      OrderDual.toDual_lt_toDual.mp hjk
    change ∑ m : Fin D.dim,
      ((((uNeg⁻¹ : D.points ℚ) : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ) j m) *
      (((weylWordElem D ℚ l : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ) m k) = 0
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hmk : D.weight m = D.weight k
    · have hlt : (OrderDual.toDual ∘ chevalleyWeightRank D) m <
          (OrderDual.toDual ∘ chevalleyWeightRank D) j := by
        change OrderDual.toDual (chevalleyWeightRank D m) <
          OrderDual.toDual (chevalleyWeightRank D j)
        rw [OrderDual.toDual_lt_toDual, (chevalleyWeightRank_eq_iff D m k).mpr hmk]
        exact hjk'
      rw [(blockUnitriangular_chevalleyNegPoints D ℚ hNeg_inv).blockTriangular hlt, zero_mul]
    · rw [weylWordElem_blockDiag_rat D hl hmk, mul_zero]
  have hR_eq : uNeg⁻¹ * weylWordElem D ℚ l = D.torusPoints ℚ s * uPos := by
    rw [hEq]; group
  have huPos_one : uPos = 1 := by
    apply Subtype.ext; apply Units.ext; ext j k
    have hdiag_t : ∀ i : Fin D.dim,
        (((D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) i i) ≠ 0 := by
      intro i
      rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
        TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
      exact Units.ne_zero _
    have hmul_entry : ((((D.torusPoints ℚ s * uPos : D.points ℚ) :
        Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) =
        (((D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) j j) *
        (((uPos : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) := by
      simp only [Subgroup.coe_mul, Units.val_mul, D.coe_torusPoints,
        UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
    rcases lt_trichotomy (chevalleyWeightRank D j) (chevalleyWeightRank D k) with hlt | heq | hgt
    · have hzero : ((((D.torusPoints ℚ s * uPos : D.points ℚ) :
          Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) = 0 := by
        rw [← hR_eq]
        exact hL_tri (OrderDual.toDual_lt_toDual.mpr hlt)
      rw [hmul_entry] at hzero
      have hjk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
      simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hjk]
      exact (mul_eq_zero.mp hzero).resolve_left (hdiag_t j)
    · simpa only [Subgroup.coe_one, Units.val_one] using
        (blockUnitriangular_positivePoints D ℚ huPos).apply_of_eq heq
    · have hjk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
      simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hjk]
      exact (blockUnitriangular_positivePoints D ℚ huPos).blockTriangular hgt
  rw [huPos_one, mul_one] at hEq
  have huNeg_one : uNeg = 1 := by
    apply Subtype.ext; apply Units.ext; ext j k
    have hdiag_t : ∀ i : Fin D.dim,
        (((D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) i i) ≠ 0 := by
      intro i
      rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
        TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
      exact Units.ne_zero _
    have hmul_entry : ((((uNeg * D.torusPoints ℚ s : D.points ℚ) :
        Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) =
        (((uNeg : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) *
        (((D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) k k) := by
      simp only [Subgroup.coe_mul, Units.val_mul, D.coe_torusPoints,
        UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
        Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    rcases lt_trichotomy (chevalleyWeightRank D j) (chevalleyWeightRank D k) with hlt | heq | hgt
    · have hjk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
      simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hjk]
      exact (blockUnitriangular_chevalleyNegPoints D ℚ huNeg).blockTriangular
        (OrderDual.toDual_lt_toDual.mpr hlt)
    · simpa only [Subgroup.coe_one, Units.val_one] using
        (blockUnitriangular_chevalleyNegPoints D ℚ huNeg).apply_of_eq
          (congrArg OrderDual.toDual heq)
    · have hneq : D.weight j ≠ D.weight k := fun h =>
        (ne_of_gt hgt) ((chevalleyWeightRank_eq_iff D j k).mpr h)
      have hzero : ((((uNeg * D.torusPoints ℚ s : D.points ℚ) :
          Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
          Matrix (Fin D.dim) (Fin D.dim) ℚ) j k) = 0 := by
        rw [← hEq]; exact weylWordElem_blockDiag_rat D hl hneq
      rw [hmul_entry] at hzero
      have hjk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
      simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply_ne hjk]
      exact (mul_eq_zero.mp hzero).resolve_right (hdiag_t k)
  rw [huNeg_one, one_mul] at hEq
  exact ⟨s, hEq.symm⟩

/-- **Weyl-word kernel theorem over `ℤ`**: every simple-Weyl word spelling `1` in `W` lies in
`(D.torusPoints ℤ).range`. -/
theorem weylWordElem_mem_torusPoints_int_of_eq_one (D : t.ChevalleyDatum ht)
    {l : List (Fin t.rank)} (hl : t.geckWeylWordProd ht l = 1) :
    weylWordElem D ℤ l ∈ (D.torusPoints ℤ).range := by
  obtain ⟨s, hs⟩ := weylWordElem_mem_torusPoints_rat_of_eq_one D hl
  let R : Subring ℚ := (Int.castRingHom ℚ).range
  have hmem : ∀ i j, (((D.torusPoints ℚ s : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
      Matrix (Fin D.dim) (Fin D.dim) ℚ) i j) ∈ R := by
    intro i j
    rw [hs]
    have hmap := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim) ℚ =>
      (M : Matrix (Fin D.dim) (Fin D.dim) ℚ) i j)
      (map_weylWordElem D (Int.castRingHom ℚ) l)
    rw [← hmap]
    exact ⟨((weylWordElem D ℤ l : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
      Matrix (Fin D.dim) (Fin D.dim) ℤ) i j, rfl⟩
  have hmem_inv : ∀ i j,
      ((((D.torusPoints ℚ s)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) ℚ) :
        Matrix (Fin D.dim) (Fin D.dim) ℚ) i j) ∈ R := by
    intro i j
    rw [hs]
    have hmap := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim) ℚ =>
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) ℚ).val i j)
      (map_weylWordElem D (Int.castRingHom ℚ) l)
    rw [← hmap, ← map_inv]
    exact ⟨(((weylWordElem D ℤ l)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
      Matrix (Fin D.dim) (Fin D.dim) ℤ) i j, rfl⟩
  have hcoords := torusPoints_coords_mem_subring D R s
    (fun i => hmem i i) (fun i => by
      simpa only [map_inv] using hmem_inv i i)
  have hex : ∀ r : Fin t.rank, ∃ u : ℤˣ, ((u : ℤ) : ℚ) = (s r : ℚ) := by
    intro r
    obtain ⟨a, ha⟩ := (hcoords r).1
    obtain ⟨b, hb⟩ := (hcoords r).2
    have hab : a * b = 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_one]
      change (Int.castRingHom ℚ) a * (Int.castRingHom ℚ) b = 1
      rw [ha, hb, Units.mul_inv]
    have hba : b * a = 1 := by rw [mul_comm, hab]
    exact ⟨⟨a, b, hab, hba⟩, ha⟩
  choose u hu using hex
  refine ⟨u, ?_⟩
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.map_injective (f := Int.castRingHom ℚ)
    (Int.cast_injective (α := ℚ))
  rw [map_weylWordElem D (Int.castRingHom ℚ) l, ← hs]
  apply Units.ext; ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, D.coe_torusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have hm := congrArg Units.val
      (map_torusCharacter (Int.castRingHom ℚ) u (D.coordinateWeight i))
    have hEq_u : (fun r => Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (u r)) = s := by
      funext r; apply Units.ext; exact hu r
    rw [hEq_u] at hm
    exact hm
  · exact map_zero _

/-- Over every commutative ring `A`, a simple-Weyl word spelling `1` in `W` lies in
`(D.torusPoints A).range`. -/
theorem weylWordElem_mem_torusPoints_of_eq_one (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    {l : List (Fin t.rank)} (hl : t.geckWeylWordProd ht l = 1) :
    weylWordElem D A l ∈ (D.torusPoints A).range := by
  obtain ⟨u, hu⟩ := weylWordElem_mem_torusPoints_int_of_eq_one D hl
  refine ⟨fun r => Units.map (Int.castRingHom A : ℤ →* A) (u r), ?_⟩
  apply Subtype.ext
  rw [← map_weylWordElem D (Int.castRingHom A) l, ← hu]
  apply Units.ext; ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, D.coe_torusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    exact (congrArg Units.val
      (map_torusCharacter (Int.castRingHom A) u (D.coordinateWeight i))).symm
  · exact (map_zero _).symm

/-- Over every field `F`, the kernel of `D.weylProjection F` is exactly the actual torus
`(D.torusPoints F).range`. -/
theorem mem_ker_weylProjection_iff (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (g : D.weylSubgroup F) :
    g ∈ (D.weylProjection F).ker ↔ (g : D.points F) ∈ (D.torusPoints F).range := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_word_mul_torus D F g.1).mp g.2
    have hmul : g = ⟨weylWordElem D F l, weylWordElem_mem_weylSubgroup D F l⟩ *
        ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ := by
      apply Subtype.ext; exact hls
    rw [hmul, map_mul, weylProjection_weylWordElem, D.weylProjection_torusPoints, mul_one] at hg
    obtain ⟨u, hu⟩ := weylWordElem_mem_torusPoints_of_eq_one D F hg
    refine ⟨u * s, ?_⟩
    rw [map_mul, hu]
    exact hls.symm
  · rintro ⟨s, hs⟩
    have hEq : g = ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ := by
      apply Subtype.ext; exact hs.symm
    rw [hEq, D.weylProjection_torusPoints]

end WeylKernel

/-! ### 2. Simply-Connected Bruhat Decomposition for `chevalleyElemPoints` -/

section ElemBruhat

/-- The elementary Chevalley subgroup `G_elem(A) = ⟨U_γ(A) : γ ∈ Φ⟩ ≤ D.points A`. -/
noncomputable def chevalleyElemPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  Subgroup.closure (⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A))

/-- Definitional unfolding of `chevalleyElemPoints D A` as the subgroup generated by all root
subgroups `D.rootSubgroupPoints γ A`. -/
theorem chevalleyElemPoints_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    chevalleyElemPoints D A =
      Subgroup.closure (⋃ γ : Fin t.numRoots, Set.range (D.rootSubgroupPoints γ A)) := by
  rfl

/-- Every root subgroup element `D.rootSubgroupPoints γ A u` lies in `chevalleyElemPoints D A`. -/
@[simp]
theorem rootSubgroupPoints_mem_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (γ : Fin t.numRoots) (u : Multiplicative A) :
    D.rootSubgroupPoints γ A u ∈ chevalleyElemPoints D A :=
  Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨γ, u, rfl⟩)

/-- The positive unipotent subgroup `D.positivePoints A` is contained in
`chevalleyElemPoints D A`. -/
theorem positivePoints_le_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    D.positivePoints A ≤ chevalleyElemPoints D A := by
  rw [D.positivePoints_eq_closure, Subgroup.closure_le]
  rintro _ ⟨γ, _, u, rfl⟩
  exact rootSubgroupPoints_mem_chevalleyElemPoints D A γ u

/-- Every root Weyl element `D.weylElement γ A s` lies in `chevalleyElemPoints D A`. -/
theorem weylElement_mem_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (γ : Fin t.numRoots) (s : Aˣ) :
    D.weylElement γ A s ∈ chevalleyElemPoints D A := by
  rw [D.weylElement_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (rootSubgroupPoints_mem_chevalleyElemPoints D A _ _)
    (rootSubgroupPoints_mem_chevalleyElemPoints D A _ _))
    (rootSubgroupPoints_mem_chevalleyElemPoints D A _ _)

/-- Every simple-Weyl word element `weylWordElem D A l` lies in `chevalleyElemPoints D A`. -/
theorem weylWordElem_mem_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (l : List (Fin t.rank)) :
    weylWordElem D A l ∈ chevalleyElemPoints D A := by
  induction l with
  | nil => simp [weylWordElem]
  | cons i l ih =>
    rw [weylWordElem_cons]
    exact Subgroup.mul_mem _ (weylElement_mem_chevalleyElemPoints D A _ _) ih

/-- The coroot-generated torus `T_sc(A) = ⟨h_{α_i}(Aˣ) : i⟩ ≤ D.points A`. -/
noncomputable def chevalleyScTorusPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  Subgroup.closure (⋃ i : Fin t.rank, Set.range (D.simpleCorootPoints i A))

/-- Definitional unfolding of `chevalleyScTorusPoints D A` as the subgroup generated by all simple
coroot images `D.simpleCorootPoints i A`. -/
theorem chevalleyScTorusPoints_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    chevalleyScTorusPoints D A =
      Subgroup.closure (⋃ i : Fin t.rank, Set.range (D.simpleCorootPoints i A)) := by
  rfl

/-- Every simple coroot point `D.simpleCorootPoints i A s` lies in `chevalleyScTorusPoints D A`. -/
@[simp]
theorem simpleCorootPoints_mem_chevalleyScTorusPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (i : Fin t.rank) (s : Aˣ) :
    D.simpleCorootPoints i A s ∈ chevalleyScTorusPoints D A :=
  Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, s, rfl⟩)

/-- The coroot-generated torus `chevalleyScTorusPoints D A` is contained in the full torus
`(D.torusPoints A).range`. -/
theorem chevalleyScTorusPoints_le_range_torusPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    chevalleyScTorusPoints D A ≤ (D.torusPoints A).range := by
  rw [chevalleyScTorusPoints, Subgroup.closure_le]
  rintro _ h
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.mp h
  rw [D.simpleCorootPoints_eq_torusPoints]
  exact ⟨_, rfl⟩

/-- The coroot-generated torus `chevalleyScTorusPoints D A` is contained in
`chevalleyElemPoints D A`. -/
theorem chevalleyScTorusPoints_le_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    chevalleyScTorusPoints D A ≤ chevalleyElemPoints D A := by
  rw [chevalleyScTorusPoints, Subgroup.closure_le]
  rintro _ h
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.mp h
  have h1 : D.simpleCorootPoints i A s ∈ Subgroup.closure
      (Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) A) ∪
        Set.range (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) A)) := by
    rw [D.closure_simpleRootPair_eq]
    exact Subgroup.subset_closure (Or.inl (Or.inr ⟨s, rfl⟩))
  refine (Subgroup.closure_le _).mpr ?_ h1
  rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · exact rootSubgroupPoints_mem_chevalleyElemPoints D A _ u
  · exact rootSubgroupPoints_mem_chevalleyElemPoints D A _ u

/-- The full torus `(D.torusPoints A).range` normalizes the elementary subgroup
`chevalleyElemPoints D A`. -/
theorem range_torusPoints_le_normalizer_chevalleyElemPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    (D.torusPoints A).range ≤ Subgroup.normalizer (chevalleyElemPoints D A) := by
  rintro _ ⟨s, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  have hconj (u : Fin t.rank → Aˣ) :
      ∀ g ∈ chevalleyElemPoints D A,
        D.torusPoints A u * g * (D.torusPoints A u)⁻¹ ∈ chevalleyElemPoints D A := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨γ, v, rfl⟩ := Set.mem_iUnion.mp hx
      have hv := D.torusPoints_conj_rootSubgroupPoints γ A u v.toAdd
      rw [ofAdd_toAdd] at hv
      rw [hv]
      exact rootSubgroupPoints_mem_chevalleyElemPoints D A γ _
    | one => simp
    | mul x y _ _ hx hy =>
      have : D.torusPoints A u * (x * y) * (D.torusPoints A u)⁻¹ =
          (D.torusPoints A u * x * (D.torusPoints A u)⁻¹) *
          (D.torusPoints A u * y * (D.torusPoints A u)⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have : D.torusPoints A u * x⁻¹ * (D.torusPoints A u)⁻¹ =
          (D.torusPoints A u * x * (D.torusPoints A u)⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ hx
  intro g
  refine ⟨fun hg => hconj s g hg, fun hg => ?_⟩
  have hinv := hconj s⁻¹ _ hg
  have : D.torusPoints A s⁻¹ * (D.torusPoints A s * g * (D.torusPoints A s)⁻¹) *
      (D.torusPoints A s⁻¹)⁻¹ = g := by
    simp only [map_inv]; group
  rwa [this] at hinv

/-- The join of `chevalleyElemPoints D A` and the torus `(D.torusPoints A).range` equals
`chevalleyGenPoints D A`. -/
theorem chevalleyElemPoints_sup_torusPoints_eq_gen (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    chevalleyElemPoints D A ⊔ (D.torusPoints A).range = chevalleyGenPoints D A := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [chevalleyElemPoints_def, Subgroup.closure_le]
      rintro _ h; obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp h
      exact rootSubgroupPoints_mem_chevalleyGenPoints D A γ u
    · rintro _ ⟨s, rfl⟩; exact torusPoints_mem_chevalleyGenPoints D A s
  · rw [chevalleyGenPoints_def, Subgroup.closure_le]
    rintro _ (h | ⟨s, rfl⟩)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure h)
    · exact Subgroup.mem_sup_right ⟨s, rfl⟩

/-- Over every field `F`, `chevalleyElemPoints D F` is normal in `D.points F`. -/
theorem chevalleyElemPoints_normal (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    (chevalleyElemPoints D F).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff, ← chevalleyGenPoints_eq_top D F,
    ← chevalleyElemPoints_sup_torusPoints_eq_gen D F]
  exact sup_le (chevalleyElemPoints D F).le_normalizer
    (range_torusPoints_le_normalizer_chevalleyElemPoints D F)

/-- Simple Weyl representatives normalize `chevalleyScTorusPoints`. -/
theorem weylElement_mem_normalizer_chevalleyScTorusPoints (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (i : Fin t.rank) :
    D.weylElement (t.simpleIndex ht i) A 1 ∈
      Subgroup.normalizer (chevalleyScTorusPoints D A) := by
  have hconj_gen (j : Fin t.rank) (s : Aˣ) :
      D.weylElement (t.simpleIndex ht i) A 1 * D.simpleCorootPoints j A s *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ ∈ chevalleyScTorusPoints D A := by
    rw [D.simpleCorootPoints_eq_torusPoints, D.weylElement_conj_torusPoints]
    have hpar : D.simpleReflectionTorusParameter i A (D.simpleCorootParameter j A s) =
        D.simpleCorootParameter j A s *
          D.simpleCorootParameter i A (s ^ (-t.cartanMatrix i j)) := by
      funext r
      rw [D.simpleReflectionTorusParameter_apply, Pi.mul_apply, D.simpleCorootParameter_apply,
        D.simpleCorootParameter_apply, D.coordinateRoot_def,
        D.torusCharacter_simpleCorootParameter j A s
          ⟨_, D.root_mem_weightLattice (t.simpleIndex ht i)⟩]
      change s ^ (D.weightLatticeBasis r : Fin t.rank → ℤ) j /
          (s ^ ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) j)) ^
            (D.weightLatticeBasis r : Fin t.rank → ℤ) i =
        s ^ (D.weightLatticeBasis r : Fin t.rank → ℤ) j *
          (s ^ (-t.cartanMatrix i j)) ^ (D.weightLatticeBasis r : Fin t.rank → ℤ) i
      rw [t.root_simpleIndex ht i]
      simp only [div_eq_mul_inv, ← zpow_mul, ← zpow_neg]
      congr 1; congr 1; ring
    rw [hpar, map_mul, ← D.simpleCorootPoints_eq_torusPoints,
      ← D.simpleCorootPoints_eq_torusPoints]
    exact Subgroup.mul_mem _ (simpleCorootPoints_mem_chevalleyScTorusPoints D A j s)
      (simpleCorootPoints_mem_chevalleyScTorusPoints D A i _)
  have hconj : ∀ g ∈ chevalleyScTorusPoints D A,
      D.weylElement (t.simpleIndex ht i) A 1 * g *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ ∈ chevalleyScTorusPoints D A := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, s, rfl⟩ := Set.mem_iUnion.mp hx
      exact hconj_gen j s
    | one => simp
    | mul x y _ _ hx hy =>
      have : D.weylElement (t.simpleIndex ht i) A 1 * (x * y) *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
          (D.weylElement (t.simpleIndex ht i) A 1 * x *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹) *
          (D.weylElement (t.simpleIndex ht i) A 1 * y *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have : D.weylElement (t.simpleIndex ht i) A 1 * x⁻¹ *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
          (D.weylElement (t.simpleIndex ht i) A 1 * x *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ hx
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg => hconj g hg, fun hg => ?_⟩
  have h2 := hconj _ hg
  have hsq := D.weylElement_mul_self i A
  have hcomm : Commute (D.simpleCorootPoints i A (-1)) g := by
    obtain ⟨u, hu⟩ := chevalleyScTorusPoints_le_range_torusPoints D A
      (simpleCorootPoints_mem_chevalleyScTorusPoints D A i (-1))
    have hmem : D.weylElement (t.simpleIndex ht i) A 1 * g *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ ∈ (D.torusPoints A).range :=
      chevalleyScTorusPoints_le_range_torusPoints D A hg
    have hgT : g ∈ (D.torusPoints A).range := by
      have hnorm := D.weylElement_mem_normalizer_range_torusPoints i A
      exact (Subgroup.mem_normalizer_iff.mp hnorm g).mpr hmem
    obtain ⟨v, hv⟩ := hgT
    rw [← hu, ← hv]
    exact (Commute.all u v).map (D.torusPoints A)
  have hrew : D.weylElement (t.simpleIndex ht i) A 1 *
      (D.weylElement (t.simpleIndex ht i) A 1 * g *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹) *
      (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ = g := by
    have hmul : D.weylElement (t.simpleIndex ht i) A 1 *
        (D.weylElement (t.simpleIndex ht i) A 1 * g *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹) *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
        (D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A 1) * g *
        (D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by
      group
    rw [hmul, hsq, hcomm.eq, mul_inv_cancel_right]
  rwa [hrew] at h2

/-- Simply-connected Borel subgroup `B_sc(A) = U⁺(A) ⊔ T_sc(A)`. -/
noncomputable def chevalleyScBorel (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  D.positivePoints A ⊔ chevalleyScTorusPoints D A

/-- An element `g : D.points A` lies in `chevalleyScBorel D A` if and only if it factors as
`u * t₀` with `u ∈ D.positivePoints A` and `t₀ ∈ chevalleyScTorusPoints D A`. -/
theorem mem_chevalleyScBorel_iff (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (g : D.points A) :
    g ∈ chevalleyScBorel D A ↔
      ∃ u ∈ D.positivePoints A, ∃ t₀ ∈ chevalleyScTorusPoints D A, g = u * t₀ := by
  have hnorm : chevalleyScTorusPoints D A ≤ Subgroup.normalizer (D.positivePoints A) :=
    (chevalleyScTorusPoints_le_range_torusPoints D A).trans
      (D.range_torusPoints_le_normalizer_positivePoints A)
  rw [chevalleyScBorel, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm]
  constructor
  · rintro ⟨u, hu, t₀, ht₀, rfl⟩; exact ⟨u, hu, t₀, ht₀, rfl⟩
  · rintro ⟨u, hu, t₀, ht₀, rfl⟩; exact ⟨u, hu, t₀, ht₀, rfl⟩

/-- Simply-connected Weyl subgroup `N_sc(A) = ⟨n_i(1), T_sc(A)⟩`. -/
noncomputable def chevalleyScWeylSubgroup (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  Subgroup.closure
    ((chevalleyScTorusPoints D A : Set (D.points A)) ∪
      Set.range fun i : Fin t.rank => D.weylElement (t.simpleIndex ht i) A 1)

/-- The simply-connected Weyl subgroup `chevalleyScWeylSubgroup D A` is contained in
`D.weylSubgroup A`. -/
theorem chevalleyScWeylSubgroup_le_weylSubgroup (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] :
    chevalleyScWeylSubgroup D A ≤ D.weylSubgroup A := by
  rw [chevalleyScWeylSubgroup, Subgroup.closure_le]
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨s, rfl⟩ := chevalleyScTorusPoints_le_range_torusPoints D A hg
    exact D.torusPoints_mem_weylSubgroup A s
  · exact D.weylElement_mem_weylSubgroup A i

/-- An element `g : D.points A` lies in `chevalleyScWeylSubgroup D A` if and only if it factors
as `weylWordElem D A l * t₀` with `t₀ ∈ chevalleyScTorusPoints D A`. -/
theorem mem_chevalleyScWeylSubgroup_iff_exists_word_mul_scTorus (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] (g : D.points A) :
    g ∈ chevalleyScWeylSubgroup D A ↔
      ∃ (l : List (Fin t.rank)) (t₀ : D.points A),
        t₀ ∈ chevalleyScTorusPoints D A ∧ g = weylWordElem D A l * t₀ := by
  constructor
  · intro hg
    let W0 := Subgroup.closure
      (Set.range fun i : Fin t.rank => D.weylElement (t.simpleIndex ht i) A 1)
    have hwl_mem : ∀ l' : List (Fin t.rank), weylWordElem D A l' ∈ W0 := by
      intro l'
      induction l' with
      | nil => simp [weylWordElem]
      | cons i tl ih =>
        rw [weylWordElem_cons]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih
    have hW0_norm : W0 ≤ Subgroup.normalizer (chevalleyScTorusPoints D A) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact weylElement_mem_normalizer_chevalleyScTorusPoints D A i
    have hsup : chevalleyScWeylSubgroup D A = W0 ⊔ chevalleyScTorusPoints D A := by
      apply le_antisymm
      · rw [chevalleyScWeylSubgroup, Subgroup.closure_le]
        rintro _ (h | ⟨i, rfl⟩)
        · exact Subgroup.mem_sup_right h
        · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
      · refine sup_le ?_ ?_
        · rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
        · intro x hx
          exact Subgroup.subset_closure (Or.inl hx)
    rw [hsup, ← SetLike.mem_coe,
      Subgroup.coe_mul_of_left_le_normalizer_right _ _ hW0_norm] at hg
    obtain ⟨w, hw, t₀, ht₀, rfl⟩ := hg
    have hw_word : ∀ x ∈ W0, ∃ (l : List (Fin t.rank)) (t₁ : D.points A),
        t₁ ∈ chevalleyScTorusPoints D A ∧ x = weylWordElem D A l * t₁ := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact ⟨[i], 1, Subgroup.one_mem _, by simp⟩
      | one => exact ⟨[], 1, Subgroup.one_mem _, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨l₁, t₁, ht₁, rfl⟩ := hx
        obtain ⟨l₂, t₂, ht₂, rfl⟩ := hy
        have ht₁' : (weylWordElem D A l₂)⁻¹ * t₁ * weylWordElem D A l₂ ∈
            chevalleyScTorusPoints D A :=
          (Subgroup.mem_normalizer_iff.mp (hW0_norm (Subgroup.inv_mem _ (hwl_mem l₂))) t₁).mp
            (by simpa using ht₁)
        refine ⟨l₁ ++ l₂,
          ((weylWordElem D A l₂)⁻¹ * t₁ * weylWordElem D A l₂) * t₂,
          Subgroup.mul_mem _ ht₁' ht₂, ?_⟩
        rw [weylWordElem_append]; group
      | inv x _ hx =>
        obtain ⟨l, t₁, ht₁, rfl⟩ := hx
        have hinv_word : ∀ l' : List (Fin t.rank),
            ∃ (l'' : List (Fin t.rank)) (t₂ : D.points A),
              t₂ ∈ chevalleyScTorusPoints D A ∧
                (weylWordElem D A l')⁻¹ = weylWordElem D A l'' * t₂ := by
          intro l'
          induction l' with
          | nil => exact ⟨[], 1, Subgroup.one_mem _, by simp⟩
          | cons i tl ih =>
            obtain ⟨l'', t₂, ht₂, hEq⟩ := ih
            have hni_inv : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
                D.weylElement (t.simpleIndex ht i) A 1 * D.simpleCorootPoints i A (-1) := by
              have hsq := D.weylElement_mul_self i A
              have hinv_neg : (D.simpleCorootPoints i A (-1))⁻¹ =
                  D.simpleCorootPoints i A (-1) := by
                rw [← map_inv]; simp
              calc (D.weylElement (t.simpleIndex ht i) A 1)⁻¹
                  = (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ *
                    (D.weylElement (t.simpleIndex ht i) A 1 *
                      D.weylElement (t.simpleIndex ht i) A 1) *
                    (D.simpleCorootPoints i A (-1))⁻¹ := by rw [hsq]; group
                _ = D.weylElement (t.simpleIndex ht i) A 1 * D.simpleCorootPoints i A (-1) := by
                    rw [hinv_neg]; group
            have ht₂' : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ * t₂ *
                D.weylElement (t.simpleIndex ht i) A 1 ∈ chevalleyScTorusPoints D A :=
              (Subgroup.mem_normalizer_iff.mp
                (weylElement_mem_normalizer_chevalleyScTorusPoints D A i) _).mpr
                (by simpa [mul_assoc] using ht₂)
            refine ⟨l'' ++ [i],
              ((D.weylElement (t.simpleIndex ht i) A 1)⁻¹ * t₂ *
                D.weylElement (t.simpleIndex ht i) A 1) * D.simpleCorootPoints i A (-1),
              Subgroup.mul_mem _ ht₂' (simpleCorootPoints_mem_chevalleyScTorusPoints D A i (-1)),
              ?_⟩
            rw [weylWordElem_cons, mul_inv_rev, hEq, weylWordElem_append,
              weylWordElem_cons, weylWordElem_nil, mul_one]
            calc weylWordElem D A l'' * t₂ * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹
                = weylWordElem D A l'' * t₂ *
                  (D.weylElement (t.simpleIndex ht i) A 1 * D.simpleCorootPoints i A (-1)) := by
                  rw [hni_inv]
              _ = weylWordElem D A l'' * D.weylElement (t.simpleIndex ht i) A 1 *
                  ((D.weylElement (t.simpleIndex ht i) A 1)⁻¹ * t₂ *
                    D.weylElement (t.simpleIndex ht i) A 1 *
                    D.simpleCorootPoints i A (-1)) := by group
        obtain ⟨l'', t₂, ht₂, hEq⟩ := hinv_word l
        have ht₁' : (weylWordElem D A l'')⁻¹ * t₁⁻¹ * weylWordElem D A l'' ∈
            chevalleyScTorusPoints D A :=
          (Subgroup.mem_normalizer_iff.mp
            (hW0_norm (Subgroup.inv_mem _ (hwl_mem l''))) t₁⁻¹).mp
            (by simpa using Subgroup.inv_mem _ ht₁)
        refine ⟨l'', ((weylWordElem D A l'')⁻¹ * t₁⁻¹ * weylWordElem D A l'') * t₂,
          Subgroup.mul_mem _ ht₁' ht₂, ?_⟩
        rw [mul_inv_rev, hEq]; group
    obtain ⟨l, t₁, ht₁, rfl⟩ := hw_word w hw
    exact ⟨l, t₁ * t₀, Subgroup.mul_mem _ ht₁ ht₀, by group⟩
  · rintro ⟨l, t₀, ht₀, rfl⟩
    refine Subgroup.mul_mem _ ?_ (Subgroup.subset_closure (Or.inl ht₀))
    induction l with
    | nil => simp [weylWordElem]
    | cons i tl ih =>
      rw [weylWordElem_cons]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)) ih

/-- Rank-1 Bruhat step for `chevalleyScBorel` and `chevalleyScWeylSubgroup`. -/
private theorem simpleWeyl_mul_scBruhat_mem (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (i : Fin t.rank) (n : D.points F) (hn : n ∈ chevalleyScWeylSubgroup D F)
    (b₁ : D.points F) (hb₁ : b₁ ∈ chevalleyScBorel D F)
    (b₂ : D.points F) (hb₂ : b₂ ∈ chevalleyScBorel D F) :
    ∃ n' ∈ chevalleyScWeylSubgroup D F, ∃ b₁' ∈ chevalleyScBorel D F,
      ∃ b₂' ∈ chevalleyScBorel D F,
      D.weylElement (t.simpleIndex ht i) F 1 * (b₁ * n * b₂) = b₁' * n' * b₂' := by
  let α := t.simpleIndex ht i
  let ni := D.weylElement α F 1
  have hni_scW : ni ∈ chevalleyScWeylSubgroup D F := Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  obtain ⟨u₁, hu₁, t₁, ht₁, rfl⟩ := (mem_chevalleyScBorel_iff D F b₁).mp hb₁
  obtain ⟨a, u', hu', rfl⟩ :=
    (mem_positivePoints_iff_exists_simple_mul_diff D i F u₁).mp hu₁
  have hcomm : D.rootSubgroupPoints α F (ofAdd a) * u' =
      (D.rootSubgroupPoints α F (ofAdd a) * u' * (D.rootSubgroupPoints α F (ofAdd a))⁻¹) *
        D.rootSubgroupPoints α F (ofAdd a) := by group
  let u'' := D.rootSubgroupPoints α F (ofAdd a) * u' * (D.rootSubgroupPoints α F (ofAdd a))⁻¹
  have hu'' : u'' ∈ posPointsDiffSimple D i F :=
    (Subgroup.mem_normalizer_iff.mp (simpleRoot_mem_normalizer_posPointsDiffSimple D i F a).1 u').mp
      hu'
  have hdiff_le_pos : posPointsDiffSimple D i F ≤ D.positivePoints F := by
    rw [posPointsDiffSimple_def]
    refine iSup₂_le fun γ hγ => ?_
    rintro _ ⟨v, rfl⟩
    exact D.rootSubgroupPoints_mem_positivePoints F hγ.1 v
  have hni_u'' : ni * u'' * ni⁻¹ ∈ chevalleyScBorel D F :=
    Subgroup.mem_sup_left (hdiff_le_pos
      ((Subgroup.mem_normalizer_iff.mp
        (weylElement_mem_normalizer_posPointsDiffSimple D i F) u'').mp hu''))
  let m := t₁ * n
  have hm_scW : m ∈ chevalleyScWeylSubgroup D F :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ht₁)) hn
  have hm_W : m ∈ D.weylSubgroup F := chevalleyScWeylSubgroup_le_weylSubgroup D F hm_scW
  let w := D.weylProjection F ⟨m, hm_W⟩
  let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ α
  by_cases hδ : δ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  · obtain ⟨c, hc⟩ :=
      weylSubgroup_conj_rootSubgroupPoints D F m⁻¹ (Subgroup.inv_mem _ hm_W) α a
    have hproj : D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm_W⟩ = w⁻¹ := by
      have hInv :
          (⟨m⁻¹, Subgroup.inv_mem _ hm_W⟩ : D.weylSubgroup F) = (⟨m, hm_W⟩)⁻¹ := rfl
      rw [hInv, map_inv]
    have hmem_B : m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * m ∈ chevalleyScBorel D F := by
      have : m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * (m⁻¹)⁻¹ = _ := hc
      rw [inv_inv, hproj] at this; rw [this]
      exact Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F hδ _)
    refine ⟨ni * m, Subgroup.mul_mem _ hni_scW hm_scW,
      ni * u'' * ni⁻¹, hni_u'',
      (m⁻¹ * D.rootSubgroupPoints α F (ofAdd a) * m) * b₂,
      Subgroup.mul_mem _ hmem_B hb₂, ?_⟩
    have hswap : D.rootSubgroupPoints α F (ofAdd a) * u' =
        u'' * D.rootSubgroupPoints α F (ofAdd a) := hcomm
    rw [hswap]
    dsimp only [ni, α, m]
    group
  · by_cases ha0 : a = 0
    · subst ha0
      refine ⟨ni * m, Subgroup.mul_mem _ hni_scW hm_scW,
        ni * u'' * ni⁻¹, hni_u'', b₂, hb₂, ?_⟩
      have hu''_eq : u'' = u' := by simp [u'']
      rw [hu''_eq]; simp only [ofAdd_zero, map_one, one_mul]; dsimp only [ni, α, m]; group
    · let au : Fˣ := Units.mk0 a ha0
      have hexch := D.weylElement_mul_rootSubgroup_mul_weylElement i F au
      have hnegδ : δ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
        (mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) δ).resolve_left
          hδ
      have hmα_pos : (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm_W⟩)
          ((t.simplyConnectedRootDatum ht).reflectionPerm α α) ∈
          posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        have hproj : D.weylProjection F ⟨m⁻¹, Subgroup.inv_mem _ hm_W⟩ = w⁻¹ := by
          have hInv :
              (⟨m⁻¹, Subgroup.inv_mem _ hm_W⟩ : D.weylSubgroup F) =
                (⟨m, hm_W⟩ : D.weylSubgroup F)⁻¹ := rfl
          rw [hInv, map_inv]
        rw [hproj]
        have hEq : (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹
            ((t.simplyConnectedRootDatum ht).reflectionPerm α α) =
            (t.simplyConnectedRootDatum ht).reflectionPerm δ δ := by
          apply (t.simplyConnectedRootDatum ht).root.injective
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
            ← RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, smul_neg, ← RootPairing.weylGroup_apply_root]
        rw [hEq, mem_posRoots, ← DynkinType.reflectionPerm_rationalRootSystem]
        exact (isPos_reflectionPerm_self_iff_mem_negRoots (t.rationalRootSystem ht)
          (t.rationalBase ht) δ).mpr hnegδ
      have hconj_ni := D.weylElement_conj_rootSubgroupPoints i α F (-((au⁻¹ : Fˣ) : F))
      obtain ⟨c', hc'⟩ :=
        weylSubgroup_conj_rootSubgroupPoints D F m⁻¹ (Subgroup.inv_mem _ hm_W)
        ((t.simplyConnectedRootDatum ht).reflectionPerm α α)
        (((t.chevalleyWeylSign ht α α : ℤ) : F) * -((au⁻¹ : Fˣ) : F))
      have hmem_B :
          m⁻¹ * (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) *
              m ∈ chevalleyScBorel D F := by
        rw [hconj_ni]
        have hc'' :
            m⁻¹ * D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm α α) F
              (ofAdd (((t.chevalleyWeylSign ht α α : ℤ) : F) * -((au⁻¹ : Fˣ) : F))) *
                (m⁻¹)⁻¹ = _ := hc'
        rw [inv_inv] at hc''; rw [hc'']
        exact Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F hmα_pos _)
      have hni_x : ni * D.rootSubgroupPoints α F (ofAdd a) =
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)) *
          (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) := by
        have h1 := congrArg (· * ni⁻¹) hexch
        rw [mul_inv_cancel_right] at h1
        simpa only [au, Units.val_mk0, mul_assoc] using h1
      have hleft_B : (ni * u'' * ni⁻¹) *
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)) ∈ chevalleyScBorel D F :=
        Subgroup.mul_mem _ hni_u'' (Subgroup.mul_mem _
          (Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
              (DynkinType.simpleIndex_mem_support i))) _))
          (Subgroup.mem_sup_right (simpleCorootPoints_mem_chevalleyScTorusPoints D F i (-au⁻¹))))
      refine ⟨m, hm_scW,
        (ni * u'' * ni⁻¹) *
          (D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-au⁻¹)), hleft_B,
        (m⁻¹ * (ni * D.rootSubgroupPoints α F (ofAdd (-((au⁻¹ : Fˣ) : F))) * ni⁻¹) * m) *
          b₂,
        Subgroup.mul_mem _ hmem_B hb₂, ?_⟩
      have hswap : D.rootSubgroupPoints α F (ofAdd a) * u' =
          u'' * D.rootSubgroupPoints α F (ofAdd a) := hcomm
      rw [hswap]
      have hstep1 : ni * (u'' * D.rootSubgroupPoints α F (ofAdd a) * t₁ * n * b₂) =
          (ni * u'' * ni⁻¹) * (ni * D.rootSubgroupPoints α F (ofAdd a)) * m * b₂ := by
        dsimp only [m]; group
      rw [hstep1, hni_x]; group

/-- **Simply-connected Bruhat decomposition** for `chevalleyElemPoints D F`: over every field `F`,
every element of `chevalleyElemPoints D F` factors as `u₁ * w(l) * t_sc * u₂` with
`u₁, u₂ ∈ D.positivePoints F` and `t_sc ∈ chevalleyScTorusPoints D F`. -/
theorem mem_chevalleyElemPoints_iff_exists_scBruhat (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] (g : D.points F) :
    g ∈ chevalleyElemPoints D F ↔
      ∃ (u₁ u₂ : D.points F) (l : List (Fin t.rank)) (t₀ : D.points F),
        u₁ ∈ D.positivePoints F ∧ u₂ ∈ D.positivePoints F ∧
          t₀ ∈ chevalleyScTorusPoints D F ∧ g = u₁ * weylWordElem D F l * t₀ * u₂ := by
  constructor
  · intro hg
    let S : Set (D.points F) :=
      {x | ∃ n ∈ chevalleyScWeylSubgroup D F, ∃ b₁ ∈ chevalleyScBorel D F,
        ∃ b₂ ∈ chevalleyScBorel D F, x = b₁ * n * b₂}
    have h1 : (1 : D.points F) ∈ S :=
      ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
    have hB_mul : ∀ b ∈ chevalleyScBorel D F, ∀ x ∈ S, b * x ∈ S := by
      rintro b hb _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
      exact ⟨n, hn, b * b₁, Subgroup.mul_mem _ hb hb₁, b₂, hb₂, by group⟩
    have hni_mul : ∀ i : Fin t.rank, ∀ x ∈ S,
        D.weylElement (t.simpleIndex ht i) F 1 * x ∈ S := by
      rintro i _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
      exact simpleWeyl_mul_scBruhat_mem D F i n hn b₁ hb₁ b₂ hb₂
    have hW_mul : ∀ n ∈ chevalleyScWeylSubgroup D F, ∀ x ∈ S, n * x ∈ S := by
      intro n hn x hx
      obtain ⟨l, t₀, ht₀, rfl⟩ :=
        (mem_chevalleyScWeylSubgroup_iff_exists_word_mul_scTorus D F n).mp hn
      rw [mul_assoc]
      have hts : t₀ * x ∈ S := hB_mul _ (Subgroup.mem_sup_right ht₀) x hx
      have hword : ∀ (l' : List (Fin t.rank)) (y : D.points F), y ∈ S →
          weylWordElem D F l' * y ∈ S := by
        intro l'
        induction l' with
        | nil => intro y hy; simpa using hy
        | cons i tl ih =>
          intro y hy
          rw [weylWordElem_cons, mul_assoc]
          exact hni_mul i _ (ih y hy)
      exact hword l _ hts
    let G_S : Subgroup (D.points F) :=
      { carrier := S
        one_mem' := h1
        mul_mem' := by
          rintro _ _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ hy
          rw [mul_assoc, mul_assoc]
          exact hB_mul b₁ hb₁ _ (hW_mul n hn _ (hB_mul b₂ hb₂ _ hy))
        inv_mem' := by
          rintro _ ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩
          exact ⟨n⁻¹, Subgroup.inv_mem _ hn, b₂⁻¹, Subgroup.inv_mem _ hb₂,
            b₁⁻¹, Subgroup.inv_mem _ hb₁, by group⟩ }
    have hle : chevalleyElemPoints D F ≤ G_S := by
      rw [chevalleyElemPoints_def, Subgroup.closure_le]
      rintro _ hx
      obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
      have hmem := D.rootSubgroupPoints_mem_closure γ F u
      refine ((Subgroup.closure_le G_S).mpr ?_) hmem
      rintro _ h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      rcases hi with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · exact ⟨1, Subgroup.one_mem _, D.rootSubgroupPoints (t.simpleIndex ht i) F v,
          Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
              (DynkinType.simpleIndex_mem_support i))) v),
          1, Subgroup.one_mem _, by simp⟩
      · let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)
        have hε : ((ε : ℤ) : F) * ((ε : ℤ) : F) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul]; simp
        have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) F
          (((ε : ℤ) : F) * v.toAdd)
        rw [← mul_assoc, hε, one_mul, ofAdd_toAdd] at hconj
        rw [← hconj]
        have hni_S : D.weylElement (t.simpleIndex ht i) F 1 ∈ G_S :=
          ⟨D.weylElement (t.simpleIndex ht i) F 1, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩),
            1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
        have hx_S : D.rootSubgroupPoints (t.simpleIndex ht i) F
            (ofAdd (((ε : ℤ) : F) * v.toAdd)) ∈ G_S :=
          ⟨1, Subgroup.one_mem _,
            D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (((ε : ℤ) : F) * v.toAdd)),
            Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_positivePoints F
              ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
                (DynkinType.simpleIndex_mem_support i))) _),
            1, Subgroup.one_mem _, by simp⟩
        exact G_S.mul_mem (G_S.mul_mem hni_S hx_S) (G_S.inv_mem hni_S)
    obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ := hle hg
    obtain ⟨u₁, hu₁, t₁, ht₁, rfl⟩ := (mem_chevalleyScBorel_iff D F b₁).mp hb₁
    obtain ⟨u₂, hu₂, t₂, ht₂, rfl⟩ := (mem_chevalleyScBorel_iff D F b₂).mp hb₂
    have hm_scW : t₁ * n ∈ chevalleyScWeylSubgroup D F :=
      Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ht₁)) hn
    obtain ⟨l, tₘ, htₘ, hml⟩ :=
      (mem_chevalleyScWeylSubgroup_iff_exists_word_mul_scTorus D F (t₁ * n)).mp hm_scW
    have ht₂_norm : t₂ ∈ Subgroup.normalizer (D.positivePoints F) :=
      D.range_torusPoints_le_normalizer_positivePoints F
        (chevalleyScTorusPoints_le_range_torusPoints D F ht₂)
    let u₂' := t₂⁻¹ * u₂ * t₂
    have hu₂' : u₂' ∈ D.positivePoints F :=
      (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ ht₂_norm) u₂).mp
        (by simpa using hu₂)
    refine ⟨u₁, u₂', l, tₘ * t₂, hu₁, hu₂', Subgroup.mul_mem _ htₘ ht₂, ?_⟩
    have hstep : u₁ * t₁ * n * (u₂ * t₂) = u₁ * (t₁ * n) * (t₂ * u₂') := by
      dsimp only [u₂']; group
    rw [hstep, hml]; group
  · rintro ⟨u₁, u₂, l, t₀, hu₁, hu₂, ht₀, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (positivePoints_le_chevalleyElemPoints D F hu₁)
      (weylWordElem_mem_chevalleyElemPoints D F l))
      (chevalleyScTorusPoints_le_chevalleyElemPoints D F ht₀))
      (positivePoints_le_chevalleyElemPoints D F hu₂)

/-- Over every nontrivial commutative ring `A`, the elementary Chevalley subgroup
`chevalleyElemPoints D A` is nontrivial. -/
theorem nontrivial_chevalleyElemPoints (D : t.ChevalleyDatum ht) (A : Type v)
    [CommRing A] [Nontrivial A] :
    Nontrivial (chevalleyElemPoints D A) := by
  let i : Fin t.rank := ⟨0, t.rank_pos ht⟩
  refine ⟨⟨⟨weylWordElem D A [i], weylWordElem_mem_chevalleyElemPoints D A [i]⟩, 1, ?_⟩⟩
  intro hEq
  have h1 : weylWordElem D A [i] = 1 := congrArg Subtype.val hEq
  have hbc : weylWordElem D A [i] ∈ chevalleyBigCell D A := by
    rw [h1, ← weylWordElem_nil D A, weylWordElem_mem_chevalleyBigCell_iff, geckWeylWordProd_nil]
  have hw : t.geckWeylWordProd ht [i] = 1 :=
    (weylWordElem_mem_chevalleyBigCell_iff D A [i]).mp hbc
  have hroot := congrArg
    (fun w => w • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) hw
  rw [geckWeylWordProd_cons, geckWeylWordProd_nil, mul_one, one_smul,
    RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply_self] at hroot
  have hcoord := congrFun hroot i
  simp only [Pi.neg_apply, t.root_simpleIndex ht i, t.cartanMatrix_apply_same] at hcoord
  omega

end ElemBruhat

end AlgebraicGeometry.Parahoric
