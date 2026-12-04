module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyCollection
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Triangular
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Length
public import TauCeti.GroupTheory.TitsSystem.Coxeter

import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Finite Chevalley Tits System and Weyl Projection Kernel

For any valid Dynkin type `t` and Chevalley datum `D : t.ChevalleyDatum ht`, this module
establishes:

1. Word-normal forms for `D.weylSubgroup A` (`exists_torusPoints_mul_weylWord_of_mem_weylSubgroup`),
   `weylProjection_weylWord`, and `borelSubgroup_inf_weylSubgroup_eq_range_torusPoints` over any
   field `F`.
2. The elementary Chevalley subgroup `elementaryPoints D A = D.borelSubgroup A ⊔ D.weylSubgroup A`
   and root-subgroup conjugation by Weyl words and elements of `D.weylSubgroup F`.
3. The finite Chevalley Tits system `finiteTitsSystem D F` on `elementaryPoints D F` over any
   field `F` (of arbitrary characteristic), together with
   `ker_weylProjection_eq_range_torusPoints`.
-/

public section

open Multiplicative
open scoped Pointwise
open TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra

namespace AlgebraicGeometry.Parahoric

universe v v'

attribute [local instance high] Algebra.toModule

section FiniteTits

variable {t : DynkinType} {ht : t.Valid}

/-- Every element of `D.weylSubgroup A` can be written as `t * n_l` with `t ∈ T_D(A)` and a word
`l : List (Fin t.rank)` in the simple Weyl representatives. -/
theorem exists_torusPoints_mul_weylWord_of_mem_weylSubgroup (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] {n : D.points A} (hn : n ∈ D.weylSubgroup A) :
    ∃ (s : Fin t.rank → Aˣ) (l : List (Fin t.rank)),
      n = D.torusPoints A s * (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod := by
  let word (l : List (Fin t.rank)) : D.points A :=
    (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod
  let S : Set (D.points A) :=
    {x | ∃ (s : Fin t.rank → Aˣ) (l : List (Fin t.rank)), x = D.torusPoints A s * word l}
  have hnorm : ∀ (l : List (Fin t.rank)) (s : Fin t.rank → Aˣ),
      ∃ s', word l * D.torusPoints A s = D.torusPoints A s' * word l := by
    intro l s
    have hl : word l ∈ D.weylSubgroup A :=
      Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact D.weylElement_mem_weylSubgroup A i
    have hconj := (Subgroup.mem_normalizer_iff.mp
      (D.weylSubgroup_le_normalizer_range_torusPoints A hl) (D.torusPoints A s)).mp ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hconj
    refine ⟨s', ?_⟩
    rw [hs']
    group
  have hH : D.weylSubgroup A ≤
      { carrier := S
        one_mem' := ⟨1, [], by simp [word]⟩
        mul_mem' := by
          rintro x y ⟨s₁, l₁, rfl⟩ ⟨s₂, l₂, rfl⟩
          obtain ⟨s₂', hs₂'⟩ := hnorm l₁ s₂
          refine ⟨s₁ * s₂', l₁ ++ l₂, ?_⟩
          have hwapp : word (l₁ ++ l₂) = word l₁ * word l₂ := by
            simp [word, List.map_append, List.prod_append]
          rw [map_mul, hwapp]
          calc D.torusPoints A s₁ * word l₁ * (D.torusPoints A s₂ * word l₂)
              = D.torusPoints A s₁ * (word l₁ * D.torusPoints A s₂) * word l₂ := by group
            _ = D.torusPoints A s₁ * (D.torusPoints A s₂' * word l₁) * word l₂ := by rw [hs₂']
            _ = D.torusPoints A s₁ * D.torusPoints A s₂' * (word l₁ * word l₂) := by group
        inv_mem' := by
          rintro x ⟨s, l, rfl⟩
          have hinv_word : ∀ l : List (Fin t.rank), (word l)⁻¹ ∈ S := by
            intro l
            induction l with
            | nil => exact ⟨1, [], by simp [word]⟩
            | cons i l ih =>
              obtain ⟨s', l', hl'⟩ := ih
              have hni_inv : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ =
                  D.torusPoints A (D.simpleCorootParameter i A (-1))⁻¹ *
                    D.weylElement (t.simpleIndex ht i) A 1 := by
                have hsq := D.weylElement_mul_self i A
                rw [D.simpleCorootPoints_eq_torusPoints] at hsq
                rw [map_inv]
                calc (D.weylElement (t.simpleIndex ht i) A 1)⁻¹
                    = (D.weylElement (t.simpleIndex ht i) A 1 *
                        D.weylElement (t.simpleIndex ht i) A 1)⁻¹ *
                        D.weylElement (t.simpleIndex ht i) A 1 := by group
                  _ = _ := by rw [hsq]
              obtain ⟨s'', hs''⟩ := hnorm l' (D.simpleCorootParameter i A (-1))⁻¹
              refine ⟨s' * s'', l' ++ [i], ?_⟩
              have hwcons : word (i :: l) = D.weylElement (t.simpleIndex ht i) A 1 * word l := by
                simp [word]
              have hwapp : word (l' ++ [i]) = word l' * D.weylElement (t.simpleIndex ht i) A 1 := by
                simp [word]
              rw [hwcons, mul_inv_rev, hl', hni_inv, map_mul, hwapp]
              calc D.torusPoints A s' * word l' *
                    (D.torusPoints A (D.simpleCorootParameter i A (-1))⁻¹ *
                      D.weylElement (t.simpleIndex ht i) A 1)
                  = D.torusPoints A s' *
                      (word l' * D.torusPoints A (D.simpleCorootParameter i A (-1))⁻¹) *
                      D.weylElement (t.simpleIndex ht i) A 1 := by group
                _ = D.torusPoints A s' * (D.torusPoints A s'' * word l') *
                      D.weylElement (t.simpleIndex ht i) A 1 := by rw [hs'']
                _ = _ := by group
          obtain ⟨s₁, l₁, hl₁⟩ := hinv_word l
          obtain ⟨s₂, hs₂⟩ := hnorm l₁ s⁻¹
          refine ⟨s₁ * s₂, l₁, ?_⟩
          rw [mul_inv_rev, hl₁, map_mul, ← map_inv]
          calc D.torusPoints A s₁ * word l₁ * D.torusPoints A s⁻¹
              = D.torusPoints A s₁ * (word l₁ * D.torusPoints A s⁻¹) := by group
            _ = D.torusPoints A s₁ * (D.torusPoints A s₂ * word l₁) := by rw [hs₂]
            _ = _ := by group : Subgroup (D.points A)} := by
    rw [D.weylSubgroup_def, Subgroup.closure_le]
    rintro x (⟨s, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨s, [], by simp [word]⟩
    · exact ⟨1, [i], by simp [word]⟩
  exact hH hn

/-- The Weyl projection of a word in the simple Weyl representatives is `t.geckWeylWordProd ht`. -/
theorem weylProjection_weylWord (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (l : List (Fin t.rank)) :
    D.weylProjection F
        ⟨(l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod,
          Subgroup.list_prod_mem _ fun _ hx => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
            exact D.weylElement_mem_weylSubgroup F i⟩ =
      t.geckWeylWordProd ht l := by
  induction l with
  | nil =>
    rw [geckWeylWordProd_nil]
    exact (D.weylProjection F).map_one
  | cons i l ih =>
    have hm : (⟨((i :: l).map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod,
        Subgroup.list_prod_mem _ fun _ hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          exact D.weylElement_mem_weylSubgroup F j⟩ : D.weylSubgroup F) =
        ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩ *
          ⟨(l.map fun j => D.weylElement (t.simpleIndex ht j) F 1).prod,
            Subgroup.list_prod_mem _ fun _ hx => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
              exact D.weylElement_mem_weylSubgroup F j⟩ := by
      apply Subtype.ext; simp
    rw [hm, map_mul, D.weylProjection_weylElement, ih, geckWeylWordProd_cons]

/-- Over any field `F`, `D.borelSubgroup F ⊓ D.weylSubgroup F = (D.torusPoints F).range`. -/
theorem borelSubgroup_inf_weylSubgroup_eq_range_torusPoints (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] :
    D.borelSubgroup F ⊓ D.weylSubgroup F = (D.torusPoints F).range := by
  apply le_antisymm
  · rintro g ⟨hgB, hgN⟩
    obtain ⟨u, huU, s, rfl⟩ := (D.mem_borelSubgroup_iff F).mp hgB
    have huN : u ∈ D.weylSubgroup F := by
      have : u = u * D.torusPoints F s * (D.torusPoints F s)⁻¹ := by group
      rw [this]
      exact mul_mem hgN (inv_mem (D.torusPoints_mem_weylSubgroup F s))
    obtain ⟨s', l, hul⟩ := exists_torusPoints_mul_weylWord_of_mem_weylSubgroup D F huN
    have hw1 : t.geckWeylWordProd ht l = 1 := by
      rw [← D.isUnit_leading_weight_minors_mul_weylWord_mul_iff l F (weightBlockEquiv D)
        (((D.torusPoints F s' : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F))
        (1 : Matrix (Fin D.dim) (Fin D.dim) F)
        (prBlockTri_torusPoints D F s'
          (OrderDual.toDual ∘ fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩))
        (Matrix.blockTriangular_one)
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (D.torusPoints F s' : Matrix.GeneralLinearGroup (Fin D.dim) F).isUnit)
        (by simp)]
      intro a
      have hmat : (((D.torusPoints F s' : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F) *
          ((((l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F)) * 1) =
          ((u : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F) := by
        rw [hul, mul_one]
        rfl
      rw [hmat]
      have hU0 : (((u : Matrix.GeneralLinearGroup (Fin D.dim) F) :
          Matrix (Fin D.dim) (Fin D.dim) F)).BlockUnitriangular
            (fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩) := by
        have hp : (fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩) =
            weightBlockRank D := funext fun j => (weightBlockRank_apply D j).symm
        rw [hp]
        exact blockUnitriangular_of_mem_positivePoints D F huU
      exact (hU0.toSquareBlockProp
        (fun j => weightBlockEquiv D ⟨D.weight j, Set.mem_range_self j⟩ ≤ a)).isUnit_det
    have hproj : D.weylProjection F ⟨u, huN⟩ = 1 := by
      have hu_eq : (⟨u, huN⟩ : D.weylSubgroup F) =
          ⟨D.torusPoints F s', D.torusPoints_mem_weylSubgroup F s'⟩ *
            ⟨(l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod,
              Subgroup.list_prod_mem _ fun _ hx => by
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
                exact D.weylElement_mem_weylSubgroup F i⟩ := Subtype.ext hul
      rw [hu_eq, map_mul, D.weylProjection_torusPoints, one_mul, weylProjection_weylWord, hw1]
    have hcomm := (D.weylProjection_eq_iff F ⟨u, huN⟩ 1).mp hproj
    have hu1 : u = 1 := by
      apply (D.points F).subtype_injective
      apply Units.ext
      ext i j
      by_cases hij : D.weight i = D.weight j
      · exact (blockUnitriangular_of_mem_positivePoints D F huU).apply_of_eq
          ((weightBlockRank_eq_iff D i j).mpr hij)
      · have hne : i ≠ j := fun h => hij (by rw [h])
        change (((u : Matrix.GeneralLinearGroup (Fin D.dim) F) :
            Matrix (Fin D.dim) (Fin D.dim) F) i j) =
          (1 : Matrix (Fin D.dim) (Fin D.dim) F) i j
        rw [Matrix.one_apply_ne hne]
        apply (algebraMap F (AlgebraicClosure F)).injective
        rw [map_zero]
        have hsep : ∃ r : Fin t.rank → (AlgebraicClosure F)ˣ,
            torusCharacter r (D.weight i) ≠ torusCharacter r (D.weight j) := by
          by_contra hall
          push Not at hall
          exact hij (weightChar_injective (K := AlgebraicClosure F)
            (MonoidHom.ext fun x => by simpa only [weightChar_apply] using hall x))
        obtain ⟨r, hr⟩ := hsep
        have hcr := hcomm r
        simp only [map_one, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at hcr
        have hentry := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim)
            (AlgebraicClosure F) =>
            (M : Matrix (Fin D.dim) (Fin D.dim) (AlgebraicClosure F)) i j) hcr
        simp only [Matrix.GeneralLinearGroup.coe_mul, diagGL_coe, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.GeneralLinearGroup.map_apply] at hentry
        have hsub : (algebraMap F (AlgebraicClosure F))
              (((u : Matrix.GeneralLinearGroup (Fin D.dim) F) :
                Matrix (Fin D.dim) (Fin D.dim) F) i j) *
            ((torusCharacter r (D.weight j) : AlgebraicClosure F) -
              (torusCharacter r (D.weight i) : AlgebraicClosure F)) = 0 := by
          linear_combination hentry
        rcases mul_eq_zero.mp hsub with h0 | h0
        · exact h0
        · exact absurd (Units.ext (sub_eq_zero.mp h0).symm) hr
    rw [hu1, one_mul]
    exact ⟨s, rfl⟩
  · exact le_inf (D.range_torusPoints_le_borelSubgroup F) (by
      rintro _ ⟨s, rfl⟩; exact D.torusPoints_mem_weylSubgroup F s)

/-- The elementary Chevalley subgroup `E_D(A) = B(A) ⊔ N(A) ≤ D.points A`. -/
noncomputable def elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    Subgroup (D.points A) :=
  D.borelSubgroup A ⊔ D.weylSubgroup A

@[simp]
theorem elementaryPoints_def (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    elementaryPoints D A = D.borelSubgroup A ⊔ D.weylSubgroup A := (rfl)

theorem borelSubgroup_le_elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    D.borelSubgroup A ≤ elementaryPoints D A := le_sup_left

theorem weylSubgroup_le_elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    D.weylSubgroup A ≤ elementaryPoints D A := le_sup_right

theorem torusPoints_mem_elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (s : Fin t.rank → Aˣ) : D.torusPoints A s ∈ elementaryPoints D A :=
  borelSubgroup_le_elementaryPoints D A (D.range_torusPoints_le_borelSubgroup A ⟨s, rfl⟩)

theorem rootSubgroupPoints_mem_elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (γ : Fin t.numRoots) (u : Multiplicative A) :
    D.rootSubgroupPoints γ A u ∈ elementaryPoints D A := by
  rw [← ofAdd_toAdd u]
  refine (t.rationalBase ht).induction_simple_reflect γ
    (p := fun k => ∀ c : A, D.rootSubgroupPoints k A (ofAdd c) ∈ elementaryPoints D A)
    (fun k hk c => ?_) (fun k α hk hα c => ?_) u.toAdd
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hk
    exact borelSubgroup_le_elementaryPoints D A
      (D.positivePoints_le_borelSubgroup A (D.rootSubgroupPoints_mem_positivePoints A
        ((mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support hk)) _))
  · obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
    rw [reflectionPerm_rationalRootSystem]
    let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) k
    have hε : ((ε : ℤ) : A) * ((ε : ℤ) : A) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul]; simp
    have hconj := D.weylElement_conj_rootSubgroupPoints i k A (((ε : ℤ) : A) * c)
    rw [← mul_assoc, hε, one_mul] at hconj
    rw [← hconj]
    have hni : D.weylElement (t.simpleIndex ht i) A 1 ∈ elementaryPoints D A :=
      weylSubgroup_le_elementaryPoints D A (D.weylElement_mem_weylSubgroup A i)
    exact mul_mem (mul_mem hni (hk _)) (inv_mem hni)

theorem negativePoints_le_elementaryPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A] :
    negativePoints D A ≤ elementaryPoints D A :=
  (negativePoints_le_iff D).mpr fun γ _ u => rootSubgroupPoints_mem_elementaryPoints D A γ u

theorem map_elementaryPoints_le (D : t.ChevalleyDatum ht) {A : Type v} {B : Type v'}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (elementaryPoints D A).map ((D.pointsPresentation A).map (D.pointsPresentation B) f) ≤
      elementaryPoints D B := by
  rw [elementaryPoints_def, Subgroup.map_sup]
  refine sup_le ?_ ?_
  · exact (D.map_borelSubgroup_le A f).trans (borelSubgroup_le_elementaryPoints D B)
  · rw [Subgroup.map_le_iff_le_comap, D.weylSubgroup_def, Subgroup.closure_le]
    rintro x (⟨s, rfl⟩ | ⟨i, rfl⟩)
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, D.map_torusPoints]
      exact torusPoints_mem_elementaryPoints D B _
    · rw [SetLike.mem_coe, Subgroup.mem_comap]
      have hmap_w : ((D.pointsPresentation A).map (D.pointsPresentation B) f)
          (D.weylElement (t.simpleIndex ht i) A 1) = D.weylElement (t.simpleIndex ht i) B 1 := by
        apply Subtype.ext
        rw [GeneralLinear.IntegralPointsPresentation.coe_map, D.map_weylElement, map_one]
      rw [hmap_w]
      exact weylSubgroup_le_elementaryPoints D B (D.weylElement_mem_weylSubgroup B i)

/-- Conjugating a root subgroup by a word in the simple Weyl representatives scales the parameter
by a sign `±1` and shifts the root by `geckWeylWordProd`. -/
theorem weylWord_conj_rootSubgroupPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l : List (Fin t.rank)) (γ : Fin t.numRoots) :
    ∃ ε : ℤˣ, ∀ u : A,
      (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod *
        D.rootSubgroupPoints γ A (ofAdd u) *
        ((l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod)⁻¹ =
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ) A
            (ofAdd ((ε : A) * u)) := by
  induction l generalizing γ with
  | nil => exact ⟨1, fun u => by simp [geckWeylWordProd_nil]⟩
  | cons i l ih =>
    obtain ⟨ε₁, hε₁⟩ := ih γ
    let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ
    let ε₂ := t.chevalleyWeylSign ht (t.simpleIndex ht i) δ
    let wl : D.points A := (l.map fun j => D.weylElement (t.simpleIndex ht j) A 1).prod
    refine ⟨ε₂ * ε₁, fun u => ?_⟩
    rw [List.map_cons, List.prod_cons, mul_inv_rev, geckWeylWordProd_cons, map_mul,
      Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
    change D.weylElement (t.simpleIndex ht i) A 1 * wl *
        D.rootSubgroupPoints γ A (ofAdd u) *
        (wl⁻¹ * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹) = _
    calc D.weylElement (t.simpleIndex ht i) A 1 * wl *
          D.rootSubgroupPoints γ A (ofAdd u) *
          (wl⁻¹ * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹)
        = D.weylElement (t.simpleIndex ht i) A 1 *
            (wl * D.rootSubgroupPoints γ A (ofAdd u) * wl⁻¹) *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by group
      _ = D.weylElement (t.simpleIndex ht i) A 1 *
            D.rootSubgroupPoints δ A (ofAdd ((ε₁ : A) * u)) *
            (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by rw [hε₁ u]
      _ = D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) δ) A
            (ofAdd ((ε₂ : A) * ((ε₁ : A) * u))) :=
          D.weylElement_conj_rootSubgroupPoints i δ A _
      _ = _ := by
          congr 2
          push_cast [Units.val_mul]
          ring

/-- Conjugating a root subgroup by an element `n ∈ D.weylSubgroup F` scales the parameter by a unit
and shifts the root by `D.weylProjection F n`. -/
theorem prWeylSubgp_conj_rootSubgpPts (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (n : D.weylSubgroup F) (γ : Fin t.numRoots) :
    ∃ c : Fˣ, ∀ u : F,
      (n : D.points F) * D.rootSubgroupPoints γ F (ofAdd u) * (n : D.points F)⁻¹ =
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F n) γ) F
            (ofAdd ((c : F) * u)) := by
  obtain ⟨s, l, hnl⟩ := exists_torusPoints_mul_weylWord_of_mem_weylSubgroup D F n.2
  let wl : D.points F := (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod
  have hwlN : wl ∈ D.weylSubgroup F := Subgroup.list_prod_mem _ fun _ hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact D.weylElement_mem_weylSubgroup F i
  have hn_eq : n = ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ * ⟨wl, hwlN⟩ :=
    Subtype.ext hnl
  have hw : D.weylProjection F n = t.geckWeylWordProd ht l := by
    rw [hn_eq, map_mul, D.weylProjection_torusPoints, one_mul, weylProjection_weylWord]
  obtain ⟨ε, hε⟩ := weylWord_conj_rootSubgroupPoints D F l γ
  let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ
  refine ⟨torusCharacter s (D.coordinateRoot δ) * Units.map (Int.castRingHom F).toMonoidHom ε,
    fun u => ?_⟩
  rw [hw, hnl, mul_inv_rev]
  change D.torusPoints F s * wl * D.rootSubgroupPoints γ F (ofAdd u) *
      (wl⁻¹ * (D.torusPoints F s)⁻¹) = _
  calc D.torusPoints F s * wl * D.rootSubgroupPoints γ F (ofAdd u) *
        (wl⁻¹ * (D.torusPoints F s)⁻¹)
      = D.torusPoints F s * (wl * D.rootSubgroupPoints γ F (ofAdd u) * wl⁻¹) *
          (D.torusPoints F s)⁻¹ := by group
    _ = D.torusPoints F s * D.rootSubgroupPoints δ F (ofAdd ((ε : F) * u)) *
          (D.torusPoints F s)⁻¹ := by rw [hε u]
    _ = D.rootSubgroupPoints δ F
          (ofAdd ((torusCharacter s (D.coordinateRoot δ) : F) * ((ε : F) * u))) :=
        D.torusPoints_conj_rootSubgroupPoints δ F s _
    _ = _ := by
        congr 2
        simp [Units.val_mul, mul_assoc]

private lemma simpleWeyl_mul_borel_mul_weyl_subset_single (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] (i : Fin t.rank) (n : D.weylSubgroup F)
    (hpos : (t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F n)⁻¹
        (t.simpleIndex ht i) ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (b : D.points F) (hb : b ∈ D.borelSubgroup F) :
    D.weylElement (t.simpleIndex ht i) F 1 * b * (n : D.points F) ∈
      DoubleCoset.doubleCoset (D.weylElement (t.simpleIndex ht i) F 1 * (n : D.points F))
        (D.borelSubgroup F) (D.borelSubgroup F) := by
  obtain ⟨u', hu', s, a, rfl⟩ := exists_positiveExcludingSimple_mul_torus_mul_simpleRoot D i F hb
  let ni := D.weylElement (t.simpleIndex ht i) F 1
  have h1 : ni * u' * ni⁻¹ ∈ D.borelSubgroup F :=
    D.positivePoints_le_borelSubgroup F (positiveExcludingSimple_le_positivePoints D i F
      (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
  have h2 : ni * D.torusPoints F s * ni⁻¹ ∈ D.borelSubgroup F := by
    have hmem := (Subgroup.mem_normalizer_iff.mp
      (D.weylSubgroup_le_normalizer_range_torusPoints F (D.weylElement_mem_weylSubgroup F i))
      (D.torusPoints F s)).mp ⟨s, rfl⟩
    exact D.range_torusPoints_le_borelSubgroup F hmem
  obtain ⟨c, hc⟩ := prWeylSubgp_conj_rootSubgpPts D F n⁻¹ (t.simpleIndex ht i)
  have h3 : (n : D.points F)⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) *
      (n : D.points F) ∈ D.borelSubgroup F := by
    have hconj := hc a
    simp only [Subgroup.coe_inv, inv_inv, map_inv] at hconj
    rw [hconj]
    exact D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F hpos _)
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨(ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹), mul_mem h1 h2,
    (n : D.points F)⁻¹ * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd a) * (n : D.points F),
    h3, ?_⟩
  dsimp only [ni]
  group

private lemma simpleWeyl_mul_borel_mul_weyl_subset_union (D : t.ChevalleyDatum ht)
    (F : Type v) [Field F] (i : Fin t.rank) (n : D.weylSubgroup F)
    (b : D.points F) (hb : b ∈ D.borelSubgroup F) :
    D.weylElement (t.simpleIndex ht i) F 1 * b * (n : D.points F) ∈
      DoubleCoset.doubleCoset (D.weylElement (t.simpleIndex ht i) F 1 * (n : D.points F))
        (D.borelSubgroup F) (D.borelSubgroup F) ∪
      DoubleCoset.doubleCoset (n : D.points F) (D.borelSubgroup F) (D.borelSubgroup F) := by
  let P := t.simplyConnectedRootDatum ht
  let αi := t.simpleIndex ht i
  by_cases hpos : P.weylGroupToPerm (D.weylProjection F n)⁻¹ αi ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht)
  · exact Or.inl (simpleWeyl_mul_borel_mul_weyl_subset_single D F i n hpos b hb)
  · obtain ⟨u', hu', s, a, rfl⟩ := exists_positiveExcludingSimple_mul_torus_mul_simpleRoot D i F hb
    let ni := D.weylElement αi F 1
    have h1 : ni * u' * ni⁻¹ ∈ D.borelSubgroup F :=
      D.positivePoints_le_borelSubgroup F (positiveExcludingSimple_le_positivePoints D i F
        (weylElement_conj_mem_positiveExcludingSimple D i F hu'))
    have h2 : ni * D.torusPoints F s * ni⁻¹ ∈ D.borelSubgroup F :=
      D.range_torusPoints_le_borelSubgroup F ((Subgroup.mem_normalizer_iff.mp
        (D.weylSubgroup_le_normalizer_range_torusPoints F (D.weylElement_mem_weylSubgroup F i))
        (D.torusPoints F s)).mp ⟨s, rfl⟩)
    by_cases ha : a = 0
    · left
      subst ha
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨(ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹), mul_mem h1 h2, 1, one_mem _, ?_⟩
      simp only [ofAdd_zero, map_one, mul_one, ni, αi]
      group
    · right
      let u : Fˣ := Units.mk0 a ha
      have hrank1 := D.weylElement_mul_rootSubgroup_mul_weylElement i F u
      have hni_x : ni * D.rootSubgroupPoints αi F (ofAdd a) =
          (D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-u⁻¹)) *
          (ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹) := by
        have h' := congrArg (· * ni⁻¹) hrank1
        simpa only [mul_assoc, mul_inv_cancel, mul_one, u, Units.val_mk0, ni, αi] using h'
      have hneg_pos : P.weylGroupToPerm (D.weylProjection F n)⁻¹ (P.reflectionPerm αi αi) ∈
          posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        have hnotpos : ¬ (t.rationalBase ht).IsPos
            (P.weylGroupToPerm (D.weylProjection F n)⁻¹ αi) := by
          simpa only [mem_posRoots] using hpos
        have hperm_neg : P.weylGroupToPerm (D.weylProjection F n)⁻¹ (P.reflectionPerm αi αi) =
            (t.rationalRootSystem ht).reflectionPerm
              (P.weylGroupToPerm (D.weylProjection F n)⁻¹ αi)
              (P.weylGroupToPerm (D.weylProjection F n)⁻¹ αi) := by
          rw [reflectionPerm_rationalRootSystem]
          apply P.root.injective
          rw [← P.weylGroup_apply_root, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, smul_neg, P.weylGroup_apply_root,
            ← RootPairing.reflection_apply_self, ← RootPairing.root_reflectionPerm]
        rw [hperm_neg, mem_posRoots]
        exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) _).resolve_left hnotpos
      obtain ⟨c, hc⟩ := prWeylSubgp_conj_rootSubgpPts D F n⁻¹ (P.reflectionPerm αi αi)
      have hleftB : D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
          D.simpleCorootPoints i F (-u⁻¹) ∈ D.borelSubgroup F := by
        refine mul_mem ?_ ?_
        · exact D.positivePoints_le_borelSubgroup F (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr
              (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))) _)
        · rw [D.simpleCorootPoints_eq_torusPoints]
          exact D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩
      have hrightB : (n : D.points F)⁻¹ *
          (ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹) *
          (n : D.points F) ∈ D.borelSubgroup F := by
        rw [D.weylElement_conj_rootSubgroupPoints]
        have hconj := hc ((t.chevalleyWeylSign ht (t.simpleIndex ht i) αi : F) *
          (-((u⁻¹ : Fˣ) : F)))
        simp only [Subgroup.coe_inv, inv_inv, map_inv] at hconj
        rw [hconj]
        exact D.positivePoints_le_borelSubgroup F
          (D.rootSubgroupPoints_mem_positivePoints F hneg_pos _)
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨(ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹) *
          (D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
            D.simpleCorootPoints i F (-u⁻¹)),
        mul_mem (mul_mem h1 h2) hleftB,
        (n : D.points F)⁻¹ * (ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹) *
          (n : D.points F),
        hrightB, ?_⟩
      calc ni * (u' * D.torusPoints F s * D.rootSubgroupPoints αi F (ofAdd a)) * (n : D.points F)
          = (ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹) *
              (ni * D.rootSubgroupPoints αi F (ofAdd a)) * (n : D.points F) := by group
        _ = (ni * u' * ni⁻¹) * (ni * D.torusPoints F s * ni⁻¹) *
              ((D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) *
                D.simpleCorootPoints i F (-u⁻¹)) *
              (ni * D.rootSubgroupPoints αi F (ofAdd (-((u⁻¹ : Fˣ) : F))) * ni⁻¹)) *
              (n : D.points F) := by rw [hni_x]
        _ = _ := by group

private noncomputable abbrev elemB (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    Subgroup (elementaryPoints D F) :=
  (D.borelSubgroup F).subgroupOf (elementaryPoints D F)

private noncomputable abbrev elemN (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    Subgroup (elementaryPoints D F) :=
  (D.weylSubgroup F).subgroupOf (elementaryPoints D F)

private lemma elemB_subgroupOf_elemN_normal (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    ((elemB D F).subgroupOf (elemN D F)).Normal := by
  constructor
  intro n hn g
  have hBN : (elemB D F).subgroupOf (elemN D F) =
      ((D.torusPoints F).range.subgroupOf (elementaryPoints D F)).subgroupOf (elemN D F) := by
    ext x
    change (x.1.1 ∈ D.borelSubgroup F) ↔ x.1.1 ∈ (D.torusPoints F).range
    rw [← borelSubgroup_inf_weylSubgroup_eq_range_torusPoints D F]
    exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
  rw [hBN] at hn ⊢
  change g.1.1 * n.1.1 * g.1.1⁻¹ ∈ (D.torusPoints F).range
  exact (Subgroup.mem_normalizer_iff.mp
    (D.weylSubgroup_le_normalizer_range_torusPoints F g.2) n.1.1).mp hn

private noncomputable def elemSimpleWeyl (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (i : Fin t.rank) : elemN D F :=
  ⟨⟨D.weylElement (t.simpleIndex ht i) F 1,
    weylSubgroup_le_elementaryPoints D F (D.weylElement_mem_weylSubgroup F i)⟩,
    D.weylElement_mem_weylSubgroup F i⟩

private lemma closure_elemSimpleWeyl_eq_top (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    [((elemB D F).subgroupOf (elemN D F)).Normal] :
    Subgroup.closure
        (Set.range fun i : Fin t.rank =>
          QuotientGroup.mk (s := (elemB D F).subgroupOf (elemN D F)) (elemSimpleWeyl D F i)) =
      ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨s, l, hnl⟩ := exists_torusPoints_mul_weylWord_of_mem_weylSubgroup D F n.2
  let tN : elemN D F :=
    ⟨⟨D.torusPoints F s, torusPoints_mem_elementaryPoints D F s⟩,
      D.torusPoints_mem_weylSubgroup F s⟩
  have hprod_val : ((l.map (elemSimpleWeyl D F)).prod : elementaryPoints D F).1 =
      (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod := by
    let φ : elemN D F →* D.points F :=
      (elementaryPoints D F).subtype.comp (elemN D F).subtype
    change φ (l.map (elemSimpleWeyl D F)).prod = _
    rw [map_list_prod]
    simp [φ, List.map_map, Function.comp_def, elemSimpleWeyl]
  have hsplit : n = tN * (l.map (elemSimpleWeyl D F)).prod := by
    apply Subtype.ext; apply Subtype.ext
    change n.1.1 = D.torusPoints F s * ((l.map (elemSimpleWeyl D F)).prod : elementaryPoints D F).1
    rw [hprod_val]
    exact hnl
  rw [hsplit]
  let mkHom := QuotientGroup.mk' ((elemB D F).subgroupOf (elemN D F))
  change mkHom (tN * (l.map (elemSimpleWeyl D F)).prod) ∈ _
  rw [map_mul]
  have h1 : mkHom tN = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact D.range_torusPoints_le_borelSubgroup F ⟨s, rfl⟩
  rw [h1, one_mul, map_list_prod]
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  exact Subgroup.subset_closure ⟨i, rfl⟩

/-- **The finite Chevalley Tits system**: over every field `F` (of arbitrary characteristic),
`(elementaryPoints D F, B(F), N(F), {nᵢ T_D(F)})` forms a `TauCeti.TitsSystem`. -/
noncomputable def finiteTitsSystem (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    TauCeti.TitsSystem (elementaryPoints D F) where
  subgroupB := elemB D F
  subgroupN := elemN D F
  closure_subgroupB_union_subgroupN := by
    rw [← Subgroup.sup_eq_closure]
    apply Subgroup.map_injective (elementaryPoints D F).subtype_injective
    rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (borelSubgroup_le_elementaryPoints D F),
      Subgroup.map_subgroupOf_eq_of_le (weylSubgroup_le_elementaryPoints D F), Subgroup.map_top,
      Subgroup.range_subtype, elementaryPoints_def]
  intersection_normal := elemB_subgroupOf_elemN_normal D F
  simple := Set.range fun i : Fin t.rank =>
    QuotientGroup.mk (s := (elemB D F).subgroupOf (elemN D F)) (elemSimpleWeyl D F i)
  closure_simple := @closure_elemSimpleWeyl_eq_top t ht D F _ (elemB_subgroupOf_elemN_normal D F)
  exists_simpleRep_mul_self_mem := by
    rintro s ⟨i, rfl⟩
    refine ⟨elemSimpleWeyl D F i, rfl, ?_⟩
    change D.weylElement (t.simpleIndex ht i) F 1 * D.weylElement (t.simpleIndex ht i) F 1 ∈
      D.borelSubgroup F
    rw [D.weylElement_mul_self, D.simpleCorootPoints_eq_torusPoints]
    exact D.range_torusPoints_le_borelSubgroup F ⟨_, rfl⟩
  mul_doubleCoset_subset := by
    rintro s ⟨i, rfl⟩
    refine ⟨elemSimpleWeyl D F i, rfl, fun w x hx => ?_⟩
    rcases Set.mem_mul.mp hx with ⟨a, ha, c, hc, rfl⟩
    rcases DoubleCoset.mem_doubleCoset.mp ha with ⟨b₁, hb₁, b₂, hb₂, haeq⟩
    rcases DoubleCoset.mem_doubleCoset.mp hc with ⟨b₃, hb₃, b₄, hb₄, hceq⟩
    have hmid := simpleWeyl_mul_borel_mul_weyl_subset_union D F i ⟨w.1.1, w.2⟩
      (b₂.1 * b₃.1) (mul_mem hb₂ hb₃)
    rcases hmid with hleft | hright
    · left
      rcases DoubleCoset.mem_doubleCoset.mp hleft with ⟨d₁, hd₁, d₂, hd₂, hdeq⟩
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨⟨b₁.1 * d₁, borelSubgroup_le_elementaryPoints D F (mul_mem hb₁ hd₁)⟩,
        mul_mem hb₁ hd₁,
        ⟨d₂ * b₄.1, borelSubgroup_le_elementaryPoints D F (mul_mem hd₂ hb₄)⟩,
        mul_mem hd₂ hb₄, ?_⟩
      apply Subtype.ext
      rw [haeq, hceq]
      change b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * w.1.1 * b₄.1) =
        b₁.1 * d₁ * (D.weylElement (t.simpleIndex ht i) F 1 * w.1.1) * (d₂ * b₄.1)
      calc b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * w.1.1 * b₄.1)
          = b₁.1 * (D.weylElement (t.simpleIndex ht i) F 1 * (b₂.1 * b₃.1) * w.1.1) * b₄.1 := by
            group
        _ = b₁.1 * (d₁ * (D.weylElement (t.simpleIndex ht i) F 1 * w.1.1) * d₂) * b₄.1 := by
            rw [hdeq]
        _ = _ := by group
    · right
      rcases DoubleCoset.mem_doubleCoset.mp hright with ⟨d₁, hd₁, d₂, hd₂, hdeq⟩
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨⟨b₁.1 * d₁, borelSubgroup_le_elementaryPoints D F (mul_mem hb₁ hd₁)⟩,
        mul_mem hb₁ hd₁,
        ⟨d₂ * b₄.1, borelSubgroup_le_elementaryPoints D F (mul_mem hd₂ hb₄)⟩,
        mul_mem hd₂ hb₄, ?_⟩
      apply Subtype.ext
      rw [haeq, hceq]
      change b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * w.1.1 * b₄.1) =
        b₁.1 * d₁ * w.1.1 * (d₂ * b₄.1)
      calc b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * w.1.1 * b₄.1)
          = b₁.1 * (D.weylElement (t.simpleIndex ht i) F 1 * (b₂.1 * b₃.1) * w.1.1) * b₄.1 := by
            group
        _ = b₁.1 * (d₁ * w.1.1 * d₂) * b₄.1 := by rw [hdeq]
        _ = _ := by group
  exists_conj_not_mem := by
    rintro s ⟨i, rfl⟩
    let αi := t.simpleIndex ht i
    let ni := D.weylElement αi F 1
    refine ⟨elemSimpleWeyl D F i, rfl,
      ⟨⟨D.rootSubgroupPoints αi F (ofAdd 1),
        borelSubgroup_le_elementaryPoints D F (D.positivePoints_le_borelSubgroup F
          (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr
              (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))) _))⟩,
        D.positivePoints_le_borelSubgroup F
          (D.rootSubgroupPoints_mem_positivePoints F
            ((mem_posRoots _ _ _).mpr
              (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))) _)⟩, ?_⟩
    intro hmem
    change ni * D.rootSubgroupPoints αi F (ofAdd 1) * ni⁻¹ ∈ D.borelSubgroup F at hmem
    rw [D.weylElement_conj_rootSubgroupPoints] at hmem
    have hneg : (t.simplyConnectedRootDatum ht).reflectionPerm αi αi ∈
        negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      rw [← reflectionPerm_rationalRootSystem, mem_negRoots]
      intro hpos_neg
      have h1 := (RootPairing.Base.isPos_iff (t.rationalBase ht)).mp hpos_neg
      have h2 := (RootPairing.Base.isPos_iff (t.rationalBase ht)).mp
        (RootPairing.Base.isPos_of_mem_support (b := t.rationalBase ht)
          (simpleIndex_mem_support (ht := ht) i))
      have hneg_ht : (t.rationalBase ht).height ((t.rationalRootSystem ht).reflectionPerm αi αi) =
          -(t.rationalBase ht).height αi := (t.rationalBase ht).height_reflectionPerm_self αi
      rw [hneg_ht] at h1
      linarith
    have hbot : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm αi αi) F
        (ofAdd ((t.chevalleyWeylSign ht αi αi : F) * 1)) = 1 := by
      have hinf : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm αi αi) F
          (ofAdd ((t.chevalleyWeylSign ht αi αi : F) * 1)) ∈
          negativePoints D F ⊓ D.borelSubgroup F :=
        ⟨rootSubgroupPoints_mem_negativePoints D F hneg _, hmem⟩
      rwa [negativePoints_inf_borelSubgroup_eq_bot, Subgroup.mem_bot] at hinf
    have hpos1 : D.rootSubgroupPoints αi F (ofAdd 1) = 1 := by
      have hconj := D.weylElement_conj_rootSubgroupPoints i αi F 1
      rw [hbot] at hconj
      calc D.rootSubgroupPoints αi F (ofAdd 1)
          = ni⁻¹ * (ni * D.rootSubgroupPoints αi F (ofAdd 1) * ni⁻¹) * ni := by group
        _ = ni⁻¹ * 1 * ni := by rw [hconj]
        _ = 1 := by group
    have hneg1 : D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm αi αi) F
        (ofAdd (-1)) = 1 := by
      rw [mul_one] at hbot
      rcases Int.units_eq_one_or (t.chevalleyWeylSign ht αi αi) with hε | hε
      · rw [hε, Units.val_one, Int.cast_one] at hbot
        simpa [ofAdd_neg, map_inv] using congrArg Inv.inv hbot
      · rwa [hε, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hbot
    have hni1 : ni = 1 := by
      simp only [ni, D.weylElement_def, inv_one, Units.val_one, hpos1, hneg1, mul_one]
    have hproj1 : D.weylProjection F ⟨ni, D.weylElement_mem_weylSubgroup F i⟩ = 1 := by
      have : (⟨ni, D.weylElement_mem_weylSubgroup F i⟩ : D.weylSubgroup F) = 1 := Subtype.ext hni1
      rw [this, map_one]
    rw [D.weylProjection_weylElement] at hproj1
    have hfix := congrArg (fun w : (t.simplyConnectedRootDatum ht).weylGroup =>
      w • (t.simplyConnectedRootDatum ht).root αi) hproj1
    dsimp only [αi] at hfix
    rw [RootPairing.weylGroup.ofIdx_smul, one_smul] at hfix
    have href : RootPairing.Equiv.reflection (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) •
        (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) =
        -(t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) :=
      (t.simplyConnectedRootDatum ht).reflection_apply_self (t.simpleIndex ht i)
    rw [href] at hfix
    have h2 : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) = 0 := by
      have : (2 : ℤ) • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) = 0 := by
        rw [two_zsmul]
        have hadd := congrArg (· + (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) hfix
        simpa only [neg_add_cancel] using hadd.symm
      exact smul_eq_zero.mp this |>.resolve_left (by decide)
    exact (t.simplyConnectedRootDatum ht).ne_zero (t.simpleIndex ht i) h2

@[simp]
theorem finiteTitsSystem_subgroupB (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    (finiteTitsSystem D F).subgroupB = (D.borelSubgroup F).subgroupOf (elementaryPoints D F) :=
  (rfl)

@[simp]
theorem finiteTitsSystem_subgroupN (D : t.ChevalleyDatum ht) (F : Type v) [Field F] :
    (finiteTitsSystem D F).subgroupN = (D.weylSubgroup F).subgroupOf (elementaryPoints D F) :=
  (rfl)

/-- **Kernel of the Weyl projection**: over every field `F` (of arbitrary characteristic),
`ker (D.weylProjection F) = (D.torusPoints F).range` inside `D.weylSubgroup F`. -/
theorem ker_weylProjection_eq_range_torusPoints (D : t.ChevalleyDatum ht) (F : Type v) [Field F]
    (n : D.weylSubgroup F) :
    D.weylProjection F n = 1 ↔ (n : D.points F) ∈ (D.torusPoints F).range := by
  constructor
  · intro hn1
    let T := finiteTitsSystem D F
    let nE : T.subgroupN := ⟨⟨n.1, weylSubgroup_le_elementaryPoints D F n.2⟩, n.2⟩
    let w : T.WeylGroup := QuotientGroup.mk nE
    have hcell_eq : ∀ s ∈ T.simple, T.bruhatCell s * T.bruhatCell w = T.bruhatCell (s * w) := by
      rintro s ⟨i, rfl⟩
      apply Set.Subset.antisymm
      · rintro x hx
        rcases Set.mem_mul.mp hx with ⟨a, ha, c, hc, rfl⟩
        let siN : T.subgroupN := elemSimpleWeyl D F i
        change a ∈ T.bruhatCell (QuotientGroup.mk siN) at ha
        change a * c ∈ T.bruhatCell (QuotientGroup.mk (siN * nE))
        rw [T.bruhatCell_mk] at ha hc ⊢
        rcases DoubleCoset.mem_doubleCoset.mp ha with ⟨b₁, hb₁, b₂, hb₂, haeq⟩
        rcases DoubleCoset.mem_doubleCoset.mp hc with ⟨b₃, hb₃, b₄, hb₄, hceq⟩
        have hpos : (t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection F n)⁻¹
            (t.simpleIndex ht i) ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
          rw [hn1, inv_one, map_one, Equiv.Perm.one_apply]
          exact (mem_posRoots _ _ _).mpr
            (RootPairing.Base.isPos_of_mem_support (simpleIndex_mem_support i))
        have hmid := simpleWeyl_mul_borel_mul_weyl_subset_single D F i n hpos
          (b₂.1 * b₃.1) (mul_mem hb₂ hb₃)
        rcases DoubleCoset.mem_doubleCoset.mp hmid with ⟨d₁, hd₁, d₂, hd₂, hdeq⟩
        rw [DoubleCoset.mem_doubleCoset]
        refine ⟨⟨b₁.1 * d₁, borelSubgroup_le_elementaryPoints D F (mul_mem hb₁ hd₁)⟩,
          mul_mem hb₁ hd₁,
          ⟨d₂ * b₄.1, borelSubgroup_le_elementaryPoints D F (mul_mem hd₂ hb₄)⟩,
          mul_mem hd₂ hb₄, ?_⟩
        apply Subtype.ext
        rw [haeq, hceq]
        change b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * n.1 * b₄.1) =
          b₁.1 * d₁ * (D.weylElement (t.simpleIndex ht i) F 1 * n.1) * (d₂ * b₄.1)
        calc b₁.1 * D.weylElement (t.simpleIndex ht i) F 1 * b₂.1 * (b₃.1 * n.1 * b₄.1)
            = b₁.1 * (D.weylElement (t.simpleIndex ht i) F 1 * (b₂.1 * b₃.1) * n.1) * b₄.1 := by
              group
          _ = b₁.1 * (d₁ * (D.weylElement (t.simpleIndex ht i) F 1 * n.1) * d₂) * b₄.1 := by
              rw [hdeq]
          _ = _ := by group
      · exact T.subset_bruhatCell_mul_of_mem_simple ⟨i, rfl⟩ w
    have hw1 : w = 1 := by
      obtain ⟨l, hlS, hlen, hprod⟩ :=
        T.wordLength_le_iff.mp (le_refl (T.simpleGenerators.wordLength w))
      cases l with
      | nil => exact hprod.symm
      | cons s rest =>
        exfalso
        have hs : s ∈ T.simple := hlS s List.mem_cons_self
        have hlt : T.simpleGenerators.wordLength w < T.simpleGenerators.wordLength (s * w) :=
          (T.bruhatCell_mul_eq_iff_wordLength_lt hs w).mp (hcell_eq s hs)
        have hsw : s * w = rest.prod := by
          rw [← hprod, List.prod_cons, ← mul_assoc]
          have hss : s * s = 1 := by
            conv_lhs => arg 1; rw [← T.inv_simple hs]
            exact inv_mul_cancel s
          rw [hss, one_mul]
        have hle : T.simpleGenerators.wordLength (s * w) ≤ rest.length :=
          T.wordLength_le_iff.mpr
            ⟨rest, fun x hx => hlS x (List.mem_cons_of_mem _ hx), le_rfl, hsw.symm⟩
        simp only [List.length_cons] at hlen
        omega
    have hnB : (n : D.points F) ∈ D.borelSubgroup F :=
      (QuotientGroup.eq_one_iff nE).mp hw1
    rw [← borelSubgroup_inf_weylSubgroup_eq_range_torusPoints D F]
    exact ⟨hnB, n.2⟩
  · rintro ⟨s, hs⟩
    have : n = ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ := Subtype.ext hs.symm
    rw [this, D.weylProjection_torusPoints]

end FiniteTits

end AlgebraicGeometry.Parahoric
