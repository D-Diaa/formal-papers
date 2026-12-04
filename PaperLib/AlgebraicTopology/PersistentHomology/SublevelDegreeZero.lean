module

public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Topology.Algebra.Support

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Degree-$0$ Sublevel Persistent Homology, Naturality, and Path-Component Finiteness

This module establishes the functorial identification between degree-$0$ sublevel persistent
singular homology and the free-object diagram on sublevel path components, together with
stabilization and finiteness theorems for sublevel path-component transition maps on compact
intervals and for eventually constant continuous real-valued functions.

## Main declarations

- `AlgebraicTopology.zerothHomotopyFunctor`: the path-components functor `TopCat.{w} ⥤ Type w`.
- `AlgebraicTopology.sSet_homology₀Iso_naturality`: naturality of `SSet.homology₀Iso`.
- `AlgebraicTopology.singularHomology₀Iso_naturality`: naturality of `TopCat.singularHomology₀Iso`
  with respect to `AlgebraicTopology.zerothHomotopyFunctor`.
- `AlgebraicTopology.sublevelHomologyZeroIso`: natural isomorphism between
  `AlgebraicTopology.sublevelPersistentHomologyFunctor f C R 0` and
  `TauCeti.sublevelFunctor f ⋙ zerothHomotopyFunctor ⋙ Limits.sigmaConst.obj R`.
- `AlgebraicTopology.sublevelInclusion`: the topological inclusion morphism
  `TopCat.of {x | φ x ≤ u} ⟶ TopCat.of {x | φ x ≤ v}` for `u ≤ v`.
- `AlgebraicTopology.exists_sublevel_Icc_eq_empty`,
  `AlgebraicTopology.exists_sublevel_Icc_eq_univ`,
  `AlgebraicTopology.finite_range_zerothHomotopy_sublevel_Icc`: endpoint stabilization and
  finiteness of the transition range on `ZerothHomotopy` for continuous functions on `[a, b]`
  at `u < v`.
- `AlgebraicTopology.IsEventuallyConstReal`: predicate for functions `ℝ → ℝ` constant outside a
  bounded interval, closed under compact support, constants, addition, negation, subtraction, and
  shifted minima and maxima.
- `AlgebraicTopology.IsEventuallyConstReal.exists_sublevel_eq_empty`,
  `AlgebraicTopology.IsEventuallyConstReal.exists_sublevel_eq_univ`,
  `AlgebraicTopology.finite_range_zerothHomotopy_sublevel_real`: endpoint stabilization and
  finiteness of the transition range on `ZerothHomotopy` for continuous eventually constant real
  functions at `u < v`.

## Formalization notes

None.
-/

public section

open CategoryTheory Limits

universe w v u

namespace AlgebraicTopology

noncomputable section

section ZerothHomotopyFunctor

/-- The path-components functor `TopCat.{w} ⥤ Type w`, sending a topological space `X` to
`ZerothHomotopy X` and a continuous map `f : X ⟶ Y` to the induced map on path components. -/
@[expose]
def zerothHomotopyFunctor : TopCat.{w} ⥤ Type w where
  obj X := ZerothHomotopy X
  map {X Y} f := TypeCat.ofHom (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f)
    (fun _ _ h ↦ ZerothHomotopy.sound (h.map f.hom.continuous)))
  map_id _ := by
    ext x
    induction x
    rfl
  map_comp _ _ := by
    ext x
    induction x
    rfl

/-- Definitional unfolding of `AlgebraicTopology.zerothHomotopyFunctor`. -/
lemma zerothHomotopyFunctor_def :
    zerothHomotopyFunctor.{w} =
      { obj := fun X ↦ ZerothHomotopy X
        map := fun {X Y} f ↦ TypeCat.ofHom (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f)
          (fun _ _ h ↦ ZerothHomotopy.sound (h.map f.hom.continuous)))
        map_id := fun _ ↦ by
          ext x
          induction x
          rfl
        map_comp := fun _ _ ↦ by
          ext x
          induction x
          rfl } :=
  rfl

/-- Object evaluation of `AlgebraicTopology.zerothHomotopyFunctor`. -/
lemma zerothHomotopyFunctor_obj (X : TopCat.{w}) :
    zerothHomotopyFunctor.obj X = ZerothHomotopy X :=
  rfl

/-- Morphism action of `AlgebraicTopology.zerothHomotopyFunctor`. -/
lemma zerothHomotopyFunctor_map {X Y : TopCat.{w}} (f : X ⟶ Y) :
    zerothHomotopyFunctor.map f =
      TypeCat.ofHom (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f)
        (fun _ _ h ↦ ZerothHomotopy.sound (h.map f.hom.continuous))) :=
  rfl

/-- Action of `AlgebraicTopology.zerothHomotopyFunctor.map f` on a path component
`ZerothHomotopy.mk x`. -/
@[simp]
lemma zerothHomotopyFunctor_map_mk {X Y : TopCat.{w}} (f : X ⟶ Y) (x : X) :
    zerothHomotopyFunctor.map f (ZerothHomotopy.mk x) = ZerothHomotopy.mk (f x) :=
  rfl

end ZerothHomotopyFunctor

section Naturality

/-- Naturality of `SSet.homology₀Iso` with respect to morphisms of simplicial sets. -/
theorem sSet_homology₀Iso_naturality {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) {X Y : SSet.{w}} (g : X ⟶ Y) :
    (SSet.homologyFunctor R 0).map g ≫ (SSet.homology₀Iso Y R).hom =
      (SSet.homology₀Iso X R).hom ≫ (Limits.sigmaConst.obj R).map (SSet.π₀Functor.map g) := by
  dsimp only [SSet.homologyFunctor, SSet.π₀Functor]
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi (X.chainComplex R).cycles₀Iso.inv).1
  apply SSet.chainComplex_hom_ext
  intro x
  have hx : X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
    simp
  rw [reassoc_of% hx]
  rw [reassoc_of% hx]
  have hL : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0 ≫ SSet.homologyMap g R 0 ≫
      (SSet.homology₀Iso Y R).hom =
      Sigma.ι (fun (_ : SSet.π₀ Y) ↦ R) (SSet.π₀.mk (g.app _ x)) := by
    dsimp only [SSet.homologyMap]
    rw [HomologicalComplex.homologyπ_naturality_assoc]
    have hcyc : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        HomologicalComplex.cyclesMap (SSet.chainComplexMap g R) 0 =
        (Y.chainComplex R).liftCycles (Y.ιChainComplex (g.app _ x)) 0 (by simp) (by simp) := by
      apply (cancel_mono ((Y.chainComplex R).iCycles 0)).1
      simp
    rw [← Category.assoc ((X.chainComplex R).liftCycles _ _ _ _), hcyc,
      SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
  rw [hL]
  symm
  rw [← Category.assoc ((X.chainComplex R).liftCycles _ _ _ _)]
  rw [← Category.assoc ((X.chainComplex R).liftCycles _ _ _ _ ≫ _)]
  rw [Category.assoc ((X.chainComplex R).liftCycles _ _ _ _)]
  rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
  dsimp only [sigmaConst]
  rw [Sigma.ι_comp_map']
  simp

/-- Naturality of `TopCat.singularHomology₀Iso` with respect to continuous maps and
`AlgebraicTopology.zerothHomotopyFunctor`. -/
theorem singularHomology₀Iso_naturality {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ (TopCat.singularHomology₀Iso Y R).hom =
      (TopCat.singularHomology₀Iso X R).hom ≫
        (Limits.sigmaConst.obj R).map (zerothHomotopyFunctor.map f) := by
  have hπ : SSet.π₀Functor.map (TopCat.toSSet.map f) ≫
      TopCat.zerothHomotopyEquiv.toIso.symm.hom =
      TopCat.zerothHomotopyEquiv.toIso.symm.hom ≫ zerothHomotopyFunctor.map f := by
    dsimp only [SSet.π₀Functor]
    ext c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x₀, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
    change TopCat.zerothHomotopyEquiv.symm
        (SSet.mapπ₀ (TopCat.toSSet.map f) (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x₀))) =
      zerothHomotopyFunctor.map f
        (TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x₀)))
    have hx : (TopCat.toSSet.map f).app _ (TopCat.toSSetObj₀Equiv.symm x₀) =
        TopCat.toSSetObj₀Equiv.symm (f x₀) := rfl
    rw [SSet.mapπ₀_mk, hx, TopCat.zerothHomotopyEquiv_symm_mk,
      TopCat.zerothHomotopyEquiv_symm_mk, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, zerothHomotopyFunctor_map_mk]
  have hNat := sSet_homology₀Iso_naturality R (TopCat.toSSet.map f)
  dsimp only [SSet.homologyFunctor, SSet.π₀Functor] at hNat
  dsimp only [SSet.π₀Functor] at hπ
  change SSet.homologyMap (TopCat.toSSet.map f) R 0 ≫
      ((SSet.homology₀Iso (TopCat.toSSet.obj Y) R).hom ≫
      (Limits.sigmaConst.obj R).map TopCat.zerothHomotopyEquiv.toIso.symm.hom) =
    ((SSet.homology₀Iso (TopCat.toSSet.obj X) R).hom ≫
      (Limits.sigmaConst.obj R).map TopCat.zerothHomotopyEquiv.toIso.symm.hom) ≫
      (Limits.sigmaConst.obj R).map (zerothHomotopyFunctor.map f)
  dsimp only [zerothHomotopyFunctor] at hπ ⊢
  rw [← Category.assoc, hNat, Category.assoc, ← Functor.map_comp, hπ, Functor.map_comp,
    ← Category.assoc]

/-- Natural isomorphism identifying the degree-`0` sublevel persistent singular homology diagram
`sublevelPersistentHomologyFunctor f C R 0` with the coproduct of copies of `R` indexed by
sublevel path components. -/
noncomputable def sublevelHomologyZeroIso {X : Type w} [TopologicalSpace X] {P : Type*}
    [Preorder P] (f : X → P) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) :
    PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor f C R 0 ≅
      TauCeti.sublevelFunctor f ⋙ zerothHomotopyFunctor ⋙ Limits.sigmaConst.obj R :=
  NatIso.ofComponents
    (fun p ↦ TopCat.singularHomology₀Iso ((TauCeti.sublevelFunctor f).obj p) R)
    fun {_ _} h ↦ singularHomology₀Iso_naturality R ((TauCeti.sublevelFunctor f).map h)

/-- Definitional unfolding of `AlgebraicTopology.sublevelHomologyZeroIso`. -/
lemma sublevelHomologyZeroIso_def {X : Type w} [TopologicalSpace X] {P : Type*} [Preorder P]
    (f : X → P) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) :
    sublevelHomologyZeroIso f R =
      NatIso.ofComponents
        (fun p ↦ TopCat.singularHomology₀Iso ((TauCeti.sublevelFunctor f).obj p) R)
        fun {_ _} h ↦ singularHomology₀Iso_naturality R ((TauCeti.sublevelFunctor f).map h) := by
  rfl

/-- Forward component at `p` of `AlgebraicTopology.sublevelHomologyZeroIso`. -/
@[simp]
lemma sublevelHomologyZeroIso_hom_app {X : Type w} [TopologicalSpace X] {P : Type*} [Preorder P]
    (f : X → P) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (p : P) :
    (sublevelHomologyZeroIso f R).hom.app p =
      (TopCat.singularHomology₀Iso (TopCat.of {x : X | f x ≤ p}) R).hom := by
  rfl

/-- Inverse component at `p` of `AlgebraicTopology.sublevelHomologyZeroIso`. -/
@[simp]
lemma sublevelHomologyZeroIso_inv_app {X : Type w} [TopologicalSpace X] {P : Type*} [Preorder P]
    (f : X → P) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (p : P) :
    (sublevelHomologyZeroIso f R).inv.app p =
      (TopCat.singularHomology₀Iso (TopCat.of {x : X | f x ≤ p}) R).inv := by
  rfl

end Naturality

section SublevelFinitenessHelpers

/-- The inclusion morphism `TopCat.of {x | φ x ≤ u} ⟶ TopCat.of {x | φ x ≤ v}` between
sublevel sets of a real-valued function `φ` for `u ≤ v`. -/
def sublevelInclusion {X : Type*} [TopologicalSpace X] (φ : X → ℝ) {u v : ℝ} (huv : u ≤ v) :
    TopCat.of {x : X | φ x ≤ u} ⟶ TopCat.of {x : X | φ x ≤ v} :=
  (TauCeti.sublevelPair φ huv).map

/-- Definitional unfolding of `AlgebraicTopology.sublevelInclusion`. -/
lemma sublevelInclusion_def {X : Type*} [TopologicalSpace X] (φ : X → ℝ) {u v : ℝ}
    (huv : u ≤ v) :
    sublevelInclusion φ huv = (TauCeti.sublevelPair φ huv).map := by
  rfl

/-- Pointwise evaluation of `AlgebraicTopology.sublevelInclusion`. -/
@[simp]
lemma sublevelInclusion_apply {X : Type*} [TopologicalSpace X] (φ : X → ℝ) {u v : ℝ}
    (huv : u ≤ v) (x : {x : X | φ x ≤ u}) :
    (sublevelInclusion φ huv x : X) = x := by
  rfl

private lemma exists_subdivision_Icc {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (step : ℝ), 0 < M ∧ 0 ≤ step ∧ step < δ ∧
      (∀ k : Fin M,
        Set.Icc (a + (k : ℕ) * step) (a + ((k : ℕ) + 1) * step) ⊆ Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, ∃ k : Fin M,
        x ∈ Set.Icc (a + (k : ℕ) * step) (a + ((k : ℕ) + 1) * step)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := N + 1
  let step : ℝ := (b - a) / M
  have hMpos : 0 < M := Nat.succ_pos N
  have hMRpos : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hMRpos.le
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ hMRpos, mul_comm δ (M : ℝ)]
    have h1 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) * δ < (M : ℝ) * δ := by
      gcongr
      exact Nat.lt_succ_self N
    exact h1.trans h2
  have hsub : ∀ k : Fin M,
      Set.Icc (a + (k : ℕ) * step) (a + ((k : ℕ) + 1) * step) ⊆ Set.Icc a b := by
    intro k y hy
    refine ⟨?_, ?_⟩
    · have hk0 : (0 : ℝ) ≤ (k : ℕ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      linarith [hy.1]
    · have hkM : (((k : ℕ) : ℝ) + 1) ≤ (M : ℝ) := by
        norm_cast
        exact k.isLt
      have hmul : (((k : ℕ) : ℝ) + 1) * step ≤ (M : ℝ) * step :=
        mul_le_mul_of_nonneg_right hkM hstep_nonneg
      have hMstep : (M : ℝ) * step = b - a := mul_div_cancel₀ _ hMRpos.ne'
      linarith [hy.2]
  refine ⟨M, step, hMpos, hstep_nonneg, hstep_lt, hsub, fun x hx ↦ ?_⟩
  let S : Finset (Fin M) :=
    Finset.univ.filter (fun k : Fin M ↦ x ≤ a + (((k : ℕ) : ℝ) + 1) * step)
  have hlast_mem : (⟨M - 1, Nat.sub_lt hMpos zero_lt_one⟩ : Fin M) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hM1 : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
      rw [Nat.cast_sub hMpos]
      ring
    rw [hM1, mul_div_cancel₀ _ hMRpos.ne']
    linarith [hx.2]
  let k := S.min' ⟨_, hlast_mem⟩
  have hk_mem : k ∈ S := Finset.min'_mem S _
  have hk_upper : x ≤ a + (((k : ℕ) : ℝ) + 1) * step := (Finset.mem_filter.mp hk_mem).2
  have hk_lower : a + ((k : ℕ) : ℝ) * step ≤ x := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · rw [hk0, Nat.cast_zero, zero_mul, add_zero]
      exact hx.1
    · let prev : Fin M := ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hprev_lt : prev < k := by
        change (k : ℕ) - 1 < (k : ℕ)
        exact Nat.sub_lt hkpos zero_lt_one
      have hprev_not : prev ∉ S := fun hmem ↦
        (Finset.min'_le S prev hmem).not_gt hprev_lt
      rw [Finset.mem_filter] at hprev_not
      have hlt : a + (((prev : ℕ) : ℝ) + 1) * step < x := by
        by_contra hle
        exact hprev_not ⟨Finset.mem_univ _, le_of_not_gt hle⟩
      have hprev_eq : (((prev : ℕ) : ℝ) + 1) = ((k : ℕ) : ℝ) := by
        norm_cast
        exact Nat.sub_add_cancel hkpos
      rw [hprev_eq] at hlt
      exact hlt.le
  exact ⟨k, hk_lower, hk_upper⟩

private lemma linear_combo_mem_Icc {x y c d : ℝ} (hx : x ∈ Set.Icc c d) (hy : y ∈ Set.Icc c d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * x + t * y ∈ Set.Icc c d :=
  ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private lemma linear_combo_lt {x y B : ℝ} (hx : x < B) (hy : y < B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (1 - t) * x + t * y < B := by
  have h1 : (1 - t) * (B - x) + t * (B - y) > 0 := by
    by_cases ht : t = 0
    · subst ht; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have hA : 0 ≤ (1 - t) * (B - x) := mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hx).le
      have hB : 0 < t * (B - y) := mul_pos htpos (sub_pos.mpr hy)
      linarith
  linarith

private lemma linear_combo_gt {x y B : ℝ} (hx : B < x) (hy : B < y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    B < (1 - t) * x + t * y := by
  have h := linear_combo_lt (neg_lt_neg hx) (neg_lt_neg hy) ht0 ht1
  linarith

end SublevelFinitenessHelpers

section CompactIntervalFiniteness

/-- For a continuous function `φ` on a nonempty compact interval `[a, b]` (`a ≤ b`), all
sublevel sets `{x | φ x ≤ t}` are empty for `t` strictly below some threshold `t₀`. -/
theorem exists_sublevel_Icc_eq_empty {a b : ℝ} (hab : a ≤ b) {φ : Set.Icc a b → ℝ}
    (hφ : Continuous φ) :
    ∃ t₀ : ℝ, ∀ t < t₀, {x : Set.Icc a b | φ x ≤ t} = ∅ := by
  have hne : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn hne hφ.continuousOn
  refine ⟨φ x₀, fun t ht ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hle : φ x₀ ≤ φ x := hx₀ (Set.mem_univ x)
  exact not_lt_of_ge (hle.trans hx) ht

/-- For a continuous function `φ` on a compact interval `[a, b]`, all sublevel sets
`{x | φ x ≤ t}` equal `Set.univ` for all `t` above some threshold `t₁`. -/
theorem exists_sublevel_Icc_eq_univ {a b : ℝ} {φ : Set.Icc a b → ℝ} (hφ : Continuous φ) :
    ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → {x : Set.Icc a b | φ x ≤ t} = Set.univ := by
  obtain ⟨t₁, ht₁⟩ := (isCompact_univ.image hφ).bddAbove
  refine ⟨t₁, fun t ht ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  have hx : φ x ≤ t₁ := ht₁ (Set.mem_image_of_mem φ (Set.mem_univ x))
  exact hx.trans ht

/-- For a continuous function `φ` on a compact interval `[a, b]` and strict levels `u < v`, the
induced transition map on path components `ZerothHomotopy {x | φ x ≤ u} →
ZerothHomotopy {x | φ x ≤ v}` has finite range. -/
theorem finite_range_zerothHomotopy_sublevel_Icc {a b : ℝ} {φ : Set.Icc a b → ℝ}
    (hφ : Continuous φ) {u v : ℝ} (huv : u < v) :
    (Set.range (zerothHomotopyFunctor.map (TauCeti.sublevelPair φ huv.le).map)).Finite := by
  classical
  let f : ZerothHomotopy {x : Set.Icc a b | φ x ≤ u} →
      ZerothHomotopy {x : Set.Icc a b | φ x ≤ v} :=
    zerothHomotopyFunctor.map (TauCeti.sublevelPair φ huv.le).map
  change (Set.range f).Finite
  by_cases hne : Nonempty {x : Set.Icc a b | φ x ≤ u}
  swap
  · have hrange : Set.range f = ∅ := by
      rw [Set.range_eq_empty_iff]
      refine ⟨fun c ↦ ?_⟩
      obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective c
      exact hne ⟨x⟩
    rw [hrange]
    exact Set.finite_empty
  obtain ⟨x₀⟩ := hne
  have hab : a ≤ b := x₀.1.2.1.trans x₀.1.2.2
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hφ
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.mp huc (v - u) (sub_pos.mpr huv)
  obtain ⟨M, step, _, _, hstep_lt, _, hcov⟩ := exists_subdivision_Icc hab hδ
  let J : Fin M → Set ℝ := fun k ↦
    Set.Icc (a + (k : ℕ) * step) (a + ((k : ℕ) + 1) * step)
  have hjoin : ∀ k : Fin M, ∀ x y : {x : Set.Icc a b | φ x ≤ u},
      (x.1 : ℝ) ∈ J k → (y.1 : ℝ) ∈ J k →
      f (ZerothHomotopy.mk x) = f (ZerothHomotopy.mk y) := by
    intro k x y hxJ hyJ
    have hval : ∀ t : unitInterval,
        ((1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * (y.1 : ℝ)) ∈ Set.Icc a b :=
      fun t ↦ linear_combo_mem_Icc x.1.2 y.1.2 t.2.1 t.2.2
    have hJ : ∀ t : unitInterval,
        ((1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * (y.1 : ℝ)) ∈ J k :=
      fun t ↦ linear_combo_mem_Icc hxJ hyJ t.2.1 t.2.2
    have hsub : ∀ t : unitInterval,
        φ ⟨(1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * (y.1 : ℝ), hval t⟩ ≤ v := by
      intro t
      have htJ := hJ t
      have hdist : dist (⟨(1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * (y.1 : ℝ), hval t⟩ :
          Set.Icc a b) x.1 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [htJ.1, htJ.2, hxJ.1, hxJ.2]
      have hφdist := hδφ hdist
      rw [Real.dist_eq, abs_lt] at hφdist
      have hxu : φ x.1 ≤ u := x.2
      linarith [hφdist.2]
    let γ : Path
        (⟨x.1, (x.2 : φ x.1 ≤ u).trans huv.le⟩ : {z : Set.Icc a b | φ z ≤ v})
        (⟨y.1, (y.2 : φ y.1 ≤ u).trans huv.le⟩ : {z : Set.Icc a b | φ z ≤ v}) :=
      { toFun := fun t ↦ ⟨⟨(1 - (t : ℝ)) * (x.1 : ℝ) + (t : ℝ) * (y.1 : ℝ), hval t⟩, hsub t⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        source' := by ext; simp
        target' := by ext; simp }
    change ZerothHomotopy.mk ((TauCeti.sublevelPair φ huv.le).map x) =
      ZerothHomotopy.mk ((TauCeti.sublevelPair φ huv.le).map y)
    exact ZerothHomotopy.sound γ
  let g : Fin M → ZerothHomotopy {z : Set.Icc a b | φ z ≤ v} := fun k ↦
    if h : ∃ x : {x : Set.Icc a b | φ x ≤ u}, (x.1 : ℝ) ∈ J k then
      f (ZerothHomotopy.mk h.choose)
    else
      f (ZerothHomotopy.mk x₀)
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨k, hxk⟩ := hcov (x.1 : ℝ) x.1.2
  have hex : ∃ x' : {x : Set.Icc a b | φ x ≤ u}, (x'.1 : ℝ) ∈ J k := ⟨x, hxk⟩
  refine ⟨k, ?_⟩
  dsimp only [g]
  rw [dite_eq_left hex]
  exact hjoin k hex.choose x hex.choose_spec hxk

end CompactIntervalFiniteness

section EventuallyConstReal

/-- A function `φ : ℝ → ℝ` is *eventually constant* if there exist `K, c : ℝ` such that
`φ x = c` whenever `K < |x|`. -/
def IsEventuallyConstReal (φ : ℝ → ℝ) : Prop :=
  ∃ K c : ℝ, ∀ x : ℝ, K < |x| → φ x = c

/-- Definitional unfolding of `AlgebraicTopology.IsEventuallyConstReal`. -/
lemma isEventuallyConstReal_def (φ : ℝ → ℝ) :
    IsEventuallyConstReal φ = ∃ K c : ℝ, ∀ x : ℝ, K < |x| → φ x = c := by
  rfl

/-- Characterization of `AlgebraicTopology.IsEventuallyConstReal`. -/
lemma isEventuallyConstReal_iff (φ : ℝ → ℝ) :
    IsEventuallyConstReal φ ↔ ∃ K c : ℝ, ∀ x : ℝ, K < |x| → φ x = c :=
  Iff.rfl

private lemma IsEventuallyConstReal.exists_pos {φ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ) :
    ∃ K c : ℝ, 0 < K ∧ ∀ x : ℝ, K < |x| → φ x = c := by
  obtain ⟨K₀, c, hc⟩ := hφ
  refine ⟨max K₀ 1, c, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
  exact hc x (lt_of_le_of_lt (le_max_left _ _) hx)

/-- Every compactly supported function `φ : ℝ → ℝ` is eventually constant (with exterior value
`0`). -/
theorem IsEventuallyConstReal.of_hasCompactSupport {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    IsEventuallyConstReal φ := by
  obtain ⟨K, hK⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨K, 0, fun x hx ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hxsupp
  have hmem := hK hxsupp
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact not_lt_of_ge hmem hx

/-- Every constant function `ℝ → ℝ` is eventually constant. -/
theorem IsEventuallyConstReal.const (c : ℝ) :
    IsEventuallyConstReal (fun _ ↦ c) :=
  ⟨0, c, fun _ _ ↦ rfl⟩

/-- The sum of two eventually constant functions `ℝ → ℝ` is eventually constant. -/
theorem IsEventuallyConstReal.add {φ ψ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ)
    (hψ : IsEventuallyConstReal ψ) :
    IsEventuallyConstReal (φ + ψ) := by
  obtain ⟨K₁, c₁, h₁⟩ := hφ
  obtain ⟨K₂, c₂, h₂⟩ := hψ
  refine ⟨max K₁ K₂, c₁ + c₂, fun x hx ↦ ?_⟩
  rw [Pi.add_apply, h₁ x (lt_of_le_of_lt (le_max_left _ _) hx),
    h₂ x (lt_of_le_of_lt (le_max_right _ _) hx)]

/-- The negation of an eventually constant function `ℝ → ℝ` is eventually constant. -/
theorem IsEventuallyConstReal.neg {φ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ) :
    IsEventuallyConstReal (-φ) := by
  obtain ⟨K, c, h⟩ := hφ
  exact ⟨K, -c, fun x hx ↦ by rw [Pi.neg_apply, h x hx]⟩

/-- The difference of two eventually constant functions `ℝ → ℝ` is eventually constant. -/
theorem IsEventuallyConstReal.sub {φ ψ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ)
    (hψ : IsEventuallyConstReal ψ) :
    IsEventuallyConstReal (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add hψ.neg

/-- Shifted pointwise minimum `x ↦ min (φ (x - ε)) (φ (x + ε))` of an eventually constant function
is eventually constant. -/
theorem IsEventuallyConstReal.min_shift {φ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ) (ε : ℝ) :
    IsEventuallyConstReal (fun x ↦ min (φ (x - ε)) (φ (x + ε))) := by
  obtain ⟨K, c, h⟩ := hφ
  refine ⟨K + |ε|, c, fun x hx ↦ ?_⟩
  have h1 : K < |x - ε| := by
    have htri : |x| ≤ |x - ε| + |ε| := by
      simpa [sub_add_cancel] using abs_add_le (x - ε) ε
    linarith
  have h2 : K < |x + ε| := by
    have htri : |x| ≤ |x + ε| + |ε| := by
      simpa [add_sub_cancel_right, abs_neg] using abs_add_le (x + ε) (-ε)
    linarith
  dsimp only
  rw [h (x - ε) h1, h (x + ε) h2, min_self]

/-- Shifted pointwise maximum `x ↦ max (φ (x - ε)) (φ (x + ε))` of an eventually constant function
is eventually constant. -/
theorem IsEventuallyConstReal.max_shift {φ : ℝ → ℝ} (hφ : IsEventuallyConstReal φ) (ε : ℝ) :
    IsEventuallyConstReal (fun x ↦ max (φ (x - ε)) (φ (x + ε))) := by
  obtain ⟨K, c, h⟩ := hφ
  refine ⟨K + |ε|, c, fun x hx ↦ ?_⟩
  have h1 : K < |x - ε| := by
    have htri : |x| ≤ |x - ε| + |ε| := by
      simpa [sub_add_cancel] using abs_add_le (x - ε) ε
    linarith
  have h2 : K < |x + ε| := by
    have htri : |x| ≤ |x + ε| + |ε| := by
      simpa [add_sub_cancel_right, abs_neg] using abs_add_le (x + ε) (-ε)
    linarith
  dsimp only
  rw [h (x - ε) h1, h (x + ε) h2, max_self]

/-- For a continuous eventually constant function `φ : ℝ → ℝ`, all sublevel sets `{x | φ x ≤ t}`
are empty for `t` strictly below some threshold `t₀`. -/
theorem IsEventuallyConstReal.exists_sublevel_eq_empty {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hev : IsEventuallyConstReal φ) :
    ∃ t₀ : ℝ, ∀ t < t₀, {x : ℝ | φ x ≤ t} = ∅ := by
  obtain ⟨K, c, hKpos, hc⟩ := hev.exists_pos
  let S : Set ℝ := Set.Icc (-K - 1) (K + 1)
  have hS_ne : S.Nonempty := ⟨0, by simp only [S, Set.mem_Icc]; constructor <;> linarith⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn hS_ne hφ.continuousOn
  have hK1_mem : K + 1 ∈ S := by
    simp only [S, Set.mem_Icc]
    constructor <;> linarith
  have hK1_abs : K < |K + 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hc_ge : φ x₀ ≤ c := by
    simpa [hc (K + 1) hK1_abs] using hx₀ hK1_mem
  refine ⟨φ x₀, fun t ht ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hx₀le : φ x₀ ≤ φ x := by
    by_cases hxS : x ∈ S
    · exact hx₀ hxS
    · have habs : K < |x| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hxS
        rcases hxS with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      simpa [hc x habs] using hc_ge
  exact not_lt_of_ge (hx₀le.trans hx) ht

/-- For a continuous eventually constant function `φ : ℝ → ℝ`, all sublevel sets `{x | φ x ≤ t}`
equal `Set.univ` for `t` above some threshold `t₁`. -/
theorem IsEventuallyConstReal.exists_sublevel_eq_univ {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hev : IsEventuallyConstReal φ) :
    ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → {x : ℝ | φ x ≤ t} = Set.univ := by
  obtain ⟨K, c, hKpos, hc⟩ := hev.exists_pos
  let S : Set ℝ := Set.Icc (-K - 1) (K + 1)
  have hS_ne : S.Nonempty := ⟨0, by simp only [S, Set.mem_Icc]; constructor <;> linarith⟩
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hS_ne hφ.continuousOn
  have hK1_mem : K + 1 ∈ S := by
    simp only [S, Set.mem_Icc]
    constructor <;> linarith
  have hK1_abs : K < |K + 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hc_le : c ≤ φ x₁ := by
    simpa [hc (K + 1) hK1_abs] using hx₁ hK1_mem
  refine ⟨φ x₁, fun t ht ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  have hle_x₁ : φ x ≤ φ x₁ := by
    by_cases hxS : x ∈ S
    · exact hx₁ hxS
    · have habs : K < |x| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hxS
        rcases hxS with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      simpa [hc x habs] using hc_le
  exact hle_x₁.trans ht

/-- For a continuous eventually constant function `φ : ℝ → ℝ` and strict levels `u < v`, the
induced transition map on path components `ZerothHomotopy {x | φ x ≤ u} →
ZerothHomotopy {x | φ x ≤ v}` has finite range. -/
theorem finite_range_zerothHomotopy_sublevel_real {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hev : IsEventuallyConstReal φ) {u v : ℝ} (huv : u < v) :
    (Set.range (zerothHomotopyFunctor.map (TauCeti.sublevelPair φ huv.le).map)).Finite := by
  classical
  let f : ZerothHomotopy {x : ℝ | φ x ≤ u} → ZerothHomotopy {x : ℝ | φ x ≤ v} :=
    zerothHomotopyFunctor.map (TauCeti.sublevelPair φ huv.le).map
  change (Set.range f).Finite
  by_cases hne : Nonempty {x : ℝ | φ x ≤ u}
  swap
  · have hrange : Set.range f = ∅ := by
      rw [Set.range_eq_empty_iff]
      refine ⟨fun c ↦ ?_⟩
      obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective c
      exact hne ⟨x⟩
    rw [hrange]
    exact Set.finite_empty
  obtain ⟨x₀⟩ := hne
  obtain ⟨K, c, hKpos, hc⟩ := hev.exists_pos
  have huc : UniformContinuousOn φ (Set.Icc (-K) K) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.mp huc (v - u) (sub_pos.mpr huv)
  have hKK : -K ≤ K := by linarith
  obtain ⟨M, step, _, _, hstep_lt, hsub_Icc, hcov⟩ := exists_subdivision_Icc hKK hδ
  let J : Fin M → Set ℝ := fun k ↦
    Set.Icc (-K + (k : ℕ) * step) (-K + ((k : ℕ) + 1) * step)
  let R : Fin M ⊕ Bool → Set ℝ
    | Sum.inl k => J k
    | Sum.inr false => Set.Iio (-K)
    | Sum.inr true => Set.Ioi K
  have hcov_R : ∀ x : ℝ, ∃ i : Fin M ⊕ Bool, x ∈ R i := by
    intro x
    rcases lt_or_ge x (-K) with hlt | hge
    · exact ⟨Sum.inr false, hlt⟩
    · rcases le_or_gt x K with hle | hgt
      · obtain ⟨k, hk⟩ := hcov x ⟨hge, hle⟩
        exact ⟨Sum.inl k, hk⟩
      · exact ⟨Sum.inr true, hgt⟩
  have hjoin : ∀ i : Fin M ⊕ Bool, ∀ x y : {x : ℝ | φ x ≤ u},
      (x : ℝ) ∈ R i → (y : ℝ) ∈ R i →
      f (ZerothHomotopy.mk x) = f (ZerothHomotopy.mk y) := by
    intro i x y hxR hyR
    have hsub : ∀ t : unitInterval,
        φ ((1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ)) ≤ v := by
      intro t
      cases i with
      | inl k =>
        change (x : ℝ) ∈ J k at hxR
        change (y : ℝ) ∈ J k at hyR
        have hval_J : (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) ∈ J k :=
          linear_combo_mem_Icc hxR hyR t.2.1 t.2.2
        have hx_Icc : (x : ℝ) ∈ Set.Icc (-K) K := hsub_Icc k hxR
        have ht_Icc : (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) ∈ Set.Icc (-K) K :=
          hsub_Icc k hval_J
        have hdist : dist ((1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ)) (x : ℝ) < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hval_J.1, hval_J.2, hxR.1, hxR.2]
        have hφdist := hδφ _ ht_Icc _ hx_Icc hdist
        rw [Real.dist_eq, abs_lt] at hφdist
        have hxu : φ x ≤ u := x.2
        linarith [hφdist.2]
      | inr b =>
        cases b with
        | false =>
          change (x : ℝ) < -K at hxR
          change (y : ℝ) < -K at hyR
          have hlt : (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) < -K :=
            linear_combo_lt hxR hyR t.2.1 t.2.2
          have habs_x : K < |(x : ℝ)| := by
            rw [abs_of_neg (by linarith)]
            linarith
          have habs_t : K < |(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ)| := by
            rw [abs_of_neg (by linarith)]
            linarith
          rw [hc _ habs_t, ← hc _ habs_x]
          exact (x.2 : φ x ≤ u).trans huv.le
        | true =>
          change K < (x : ℝ) at hxR
          change K < (y : ℝ) at hyR
          have hgt : K < (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ) :=
            linear_combo_gt hxR hyR t.2.1 t.2.2
          have habs_x : K < |(x : ℝ)| := by
            rw [abs_of_pos (by linarith)]
            linarith
          have habs_t : K < |(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ)| := by
            rw [abs_of_pos (by linarith)]
            linarith
          rw [hc _ habs_t, ← hc _ habs_x]
          exact (x.2 : φ x ≤ u).trans huv.le
    let γ : Path
        (⟨x.1, (x.2 : φ x ≤ u).trans huv.le⟩ : {z : ℝ | φ z ≤ v})
        (⟨y.1, (y.2 : φ y ≤ u).trans huv.le⟩ : {z : ℝ | φ z ≤ v}) :=
      { toFun := fun t ↦ ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ), hsub t⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp }
    change ZerothHomotopy.mk ((TauCeti.sublevelPair φ huv.le).map x) =
      ZerothHomotopy.mk ((TauCeti.sublevelPair φ huv.le).map y)
    exact ZerothHomotopy.sound γ
  let g : Fin M ⊕ Bool → ZerothHomotopy {z : ℝ | φ z ≤ v} := fun i ↦
    if h : ∃ x : {x : ℝ | φ x ≤ u}, (x : ℝ) ∈ R i then
      f (ZerothHomotopy.mk h.choose)
    else
      f (ZerothHomotopy.mk x₀)
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨i, hxi⟩ := hcov_R (x : ℝ)
  have hex : ∃ x' : {x : ℝ | φ x ≤ u}, (x' : ℝ) ∈ R i := ⟨x, hxi⟩
  refine ⟨i, ?_⟩
  dsimp only [g]
  rw [dite_eq_left hex]
  exact hjoin i hex.choose x hex.choose_spec hxi

end EventuallyConstReal

end

end AlgebraicTopology
