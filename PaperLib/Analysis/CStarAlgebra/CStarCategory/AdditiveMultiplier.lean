module

public import PaperLib.Analysis.CStarCategory.Adjointable
public import PaperLib.Analysis.CStarCategory.NonDegenerate

/-!
# Multiplier–Additive-Hull Compatibility and Non-Degenerate Additive Extension

This module establishes the canonical unitary equivalence between `(M(A))_⊕` and `M(A_⊕)` for a
(possibly non-unital) complex $C^*$-category `A`, proves that `A.additiveHull` admits all finite
multiplier direct sums, proves the non-degenerate universal property `liftAdditiveHullNonDegenerate`
of `A.additiveHull` together with uniqueness up to canonical unitary natural isomorphism, and
provides `[Nontrivial]` positive and negative witnesses for `HasFiniteMultiplierDirectSums`.

## Main declarations

* `CStarCategory.AdditiveHullHom.singleEntry`, `CStarCategory.AdditiveHullHom.rowMatrix`,
  `CStarCategory.AdditiveHullHom.colMatrix`, `CStarCategory.AdditiveHullHom.colOf`,
  `CStarCategory.AdditiveHullHom.eq_sum_singleEntry`
* `CStarCategory.additiveHullMultiplierToMultiplierAdditiveHull`,
  `CStarCategory.multiplierAdditiveHullToAdditiveHullMultiplier`,
  `CStarCategory.multiplierAdditiveHullEquiv`, `CStarCategory.multiplierAdditiveHullHomEquiv`
* `CStarCategory.AdditiveHull.inSingletonMultiplier`,
  `CStarCategory.AdditiveHull.isMultiplierDirectSum_inSingleton`,
  `CStarCategory.HasFiniteMultiplierDirectSums`,
  `CStarCategory.hasFiniteMultiplierDirectSums_iff_multiplier`,
  `CStarCategory.hasFiniteDirectSums_additiveHull`,
  `CStarCategory.hasFiniteMultiplierDirectSums_additiveHull`
* `CStarFunctor.liftAdditiveHullNonDegenerate`,
  `CStarFunctor.liftAdditiveHullNonDegenerate_isNonDegenerate`,
  `CStarFunctor.liftAdditiveHullNonDegenerate_comp_toAdditiveHull`,
  `CStarFunctor.liftAdditiveHullNonDegenerate_unique_iso`
* Non-vacuity witnesses: `CStarCategory.hasFiniteMultiplierDirectSums_additiveHull_complex`,
  `CStarCategory.not_hasFiniteMultiplierDirectSums_ofCStarAlgebra_complex`,
  `CStarCategory.hasFiniteMultiplierDirectSums_additiveHull_zeroAtInfty_nat`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

open Filter Topology

namespace CStarCategory

/-! ### Auxiliary single-entry, row, and column matrices in `A.additiveHull` -/

section MatrixHelpers

open AdditiveHullHom

variable {A : CStarCategory.{u, v}}

/-- Single-entry matrix in `AdditiveHullHom A xs ys` with `a` at `(j, i)` and `0` elsewhere. -/
noncomputable def AdditiveHullHom.singleEntry {xs ys : List A.Obj}
    (j : Fin ys.length) (i : Fin xs.length) (a : A.Hom (xs.get i) (ys.get j)) :
    AdditiveHullHom A xs ys :=
  ⟨fun j' i' ↦ @dite _ (j' = j) (Classical.propDecidable _)
    (fun hj ↦ @dite _ (i' = i) (Classical.propDecidable _)
      (fun hi ↦ castHom (congrArg xs.get hi.symm) (congrArg ys.get hj.symm) a) (fun _ ↦ 0))
    (fun _ ↦ 0)⟩

@[simp, grind =] lemma AdditiveHullHom.singleEntry_same {xs ys : List A.Obj}
    (j : Fin ys.length) (i : Fin xs.length) (a : A.Hom (xs.get i) (ys.get j)) :
    (singleEntry j i a).entry j i = a := by simp [singleEntry]

@[simp] lemma AdditiveHullHom.singleEntry_of_ne_left {xs ys : List A.Obj}
    {j j' : Fin ys.length} (hj : j' ≠ j) (i i' : Fin xs.length)
    (a : A.Hom (xs.get i) (ys.get j)) : (singleEntry j i a).entry j' i' = 0 := by
  simp [singleEntry, hj]

@[simp] lemma AdditiveHullHom.singleEntry_of_ne_right {xs ys : List A.Obj}
    (j j' : Fin ys.length) {i i' : Fin xs.length} (hi : i' ≠ i)
    (a : A.Hom (xs.get i) (ys.get j)) : (singleEntry j i a).entry j' i' = 0 := by
  by_cases hj : j' = j <;> simp [singleEntry, hj, hi]

lemma AdditiveHullHom.eq_sum_singleEntry {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    f = ∑ j : Fin ys.length, ∑ i : Fin xs.length, singleEntry j i (f.entry j i) := by
  ext j i
  rw [sum_entry, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hj' ↦ by
    rw [sum_entry]; exact Finset.sum_eq_zero fun i' _ ↦ singleEntry_of_ne_left hj'.symm i' i _]
  rw [sum_entry, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hi' ↦
    singleEntry_of_ne_right j j hi'.symm _]
  exact (singleEntry_same j i _).symm

lemma AdditiveHullHom.comp_singleEntry_singleEntry {xs ys zs : List A.Obj}
    (k : Fin zs.length) (j : Fin ys.length) (i : Fin xs.length)
    (b : A.Hom (ys.get j) (zs.get k)) (a : A.Hom (xs.get i) (ys.get j)) :
    comp A (singleEntry k j b) (singleEntry j i a) = singleEntry k i (A.comp b a) := by
  ext k' i'; rw [comp_entry]
  by_cases hk : k' = k
  · subst hk
    by_cases hi : i' = i
    · subst hi
      rw [singleEntry_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hj' ↦ by
        rw [singleEntry_of_ne_right k' k' hj', A.zero_comp], singleEntry_same, singleEntry_same]
    · rw [singleEntry_of_ne_right k' k' hi]
      exact Finset.sum_eq_zero fun j' _ ↦ by rw [singleEntry_of_ne_right j j' hi, A.comp_zero]
  · rw [singleEntry_of_ne_left hk]
    exact Finset.sum_eq_zero fun j' _ ↦ by rw [singleEntry_of_ne_left hk, A.zero_comp]

/-- Row matrix `xs → [xs.get i]` with entry `a` at `(0, i)` and `0` elsewhere. -/
noncomputable def AdditiveHullHom.rowMatrix (xs : List A.Obj) (i : Fin xs.length)
    (a : A.Hom (xs.get i) (xs.get i)) : AdditiveHullHom A xs [xs.get i] :=
  singleEntry (ys := [xs.get i]) 0 i a

/-- Column matrix `[z] → xs` with entry `a : A.Hom z (xs.get i)` at `(i, 0)` and `0` elsewhere. -/
noncomputable def AdditiveHullHom.colMatrix {z : A.Obj} (xs : List A.Obj) (i : Fin xs.length)
    (a : A.Hom z (xs.get i)) : AdditiveHullHom A [z] xs :=
  singleEntry (xs := [z]) i 0 a

/-- Extract the `i`-th column of `F : AdditiveHullHom A xs ys` as a morphism `[xs.get i] → ys`. -/
def AdditiveHullHom.colOf {xs ys : List A.Obj} (F : AdditiveHullHom A xs ys)
    (i : Fin xs.length) : AdditiveHullHom A [xs.get i] ys :=
  ⟨fun j k ↦ castHom (by simp [Fin.eq_zero k]) rfl (F.entry j i)⟩

@[simp, grind =] lemma AdditiveHullHom.colOf_entry {xs ys : List A.Obj}
    (F : AdditiveHullHom A xs ys) (i : Fin xs.length) (j : Fin ys.length) :
    (colOf F i).entry j 0 = F.entry j i := rfl

lemma AdditiveHullHom.colMatrix_comp_singleton {z : A.Obj} (xs : List A.Obj)
    (i : Fin xs.length) (s : A.Hom (xs.get i) (xs.get i)) (t : A.Hom z (xs.get i)) :
    comp A (colMatrix xs i s) (singleEntry (xs := [z]) (ys := [xs.get i]) 0 0 t) =
      colMatrix xs i (A.comp s t) :=
  comp_singleEntry_singleEntry (xs := [z]) (ys := [xs.get i]) (zs := xs) i 0 0 s t

end MatrixHelpers

/-! ### Compatibility of `multiplier` and `additiveHull` (`\label{thm:csc-am-equiv}`) -/

section MultiplierAdditiveHull

open AdditiveHullHom

variable (A : CStarCategory.{u, v})

private lemma sum_actLeft {w x y : A.Obj} {ι : Type*} (s : Finset ι)
    (m : MultiplierHom A x y) (f : ι → A.Hom w x) :
    m.actLeft (∑ k ∈ s, f k) = ∑ k ∈ s, m.actLeft (f k) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Forward morphism map `A.multiplier.additiveHull.Hom xs ys → A.additiveHull.multiplier.Hom xs ys`
assembling a matrix of multipliers into a double centralizer on `A.additiveHull`. -/
noncomputable def additiveHullMultiplierToMap {xs ys : List A.Obj}
    (M : AdditiveHullHom A.multiplier xs ys) :
    MultiplierHom A.additiveHull (xs : A.additiveHull.Obj) (ys : A.additiveHull.Obj) :=
  let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
  let L : A.additiveHull.Hom xs' xs' → A.additiveHull.Hom xs' ys' := fun f ↦
    (⟨fun j i ↦ ∑ r : Fin xs.length,
      (M.entry j r).actLeft ((f : AdditiveHullHom A xs xs).entry r i)⟩ : AdditiveHullHom A xs ys)
  let R : A.additiveHull.Hom ys' ys' → A.additiveHull.Hom xs' ys' := fun g ↦
    (⟨fun k i ↦ ∑ j : Fin ys.length,
      (M.entry j i).actRight ((g : AdditiveHullHom A ys ys).entry k j)⟩ : AdditiveHullHom A xs ys)
  MultiplierHom.ofPair L R fun f g ↦
    AdditiveHullHom.ext (A := A) (xs := xs) (ys := ys) (funext fun k ↦ funext fun i ↦ by
      let f' : AdditiveHullHom A xs xs := f; let g' : AdditiveHullHom A ys ys := g
      let rf : AdditiveHullHom A xs ys := R g; let lf : AdditiveHullHom A xs ys := L f
      change (comp A rf f').entry k i = (comp A g' lf).entry k i
      rw [comp_entry, comp_entry]
      change ∑ r : Fin xs.length, A.comp (∑ j : Fin ys.length,
          (M.entry j r).actRight (g'.entry k j)) (f'.entry r i) =
        ∑ j : Fin ys.length, A.comp (g'.entry k j) (∑ r : Fin xs.length,
          (M.entry j r).actLeft (f'.entry r i))
      simp only [sum_comp, comp_sum, MultiplierHom.central_gen]
      exact Finset.sum_comm)

lemma additiveHullMultiplierToMap_left_entry {xs ys : List A.Obj}
    (M : AdditiveHullHom A.multiplier xs ys) (f : AdditiveHullHom A xs xs)
    (j : Fin ys.length) (i : Fin xs.length) :
    ((additiveHullMultiplierToMap A M).left f : AdditiveHullHom A xs ys).entry j i =
      ∑ r : Fin xs.length, (M.entry j r).actLeft (f.entry r i) := rfl

lemma additiveHullMultiplierToMap_right_entry {xs ys : List A.Obj}
    (M : AdditiveHullHom A.multiplier xs ys) (g : AdditiveHullHom A ys ys)
    (k : Fin ys.length) (i : Fin xs.length) :
    ((additiveHullMultiplierToMap A M).right g : AdditiveHullHom A xs ys).entry k i =
      ∑ j : Fin ys.length, (M.entry j i).actRight (g.entry k j) := rfl

lemma additiveHullMultiplierToMap_actLeft_entry {ws xs ys : List A.Obj}
    (M : AdditiveHullHom A.multiplier xs ys) (f : AdditiveHullHom A ws xs)
    (j : Fin ys.length) (k : Fin ws.length) :
    ((MultiplierHom.actLeft (A := A.additiveHull) (x := (ws : A.additiveHull.Obj))
        (y := (xs : A.additiveHull.Obj)) (z := (ys : A.additiveHull.Obj))
        (additiveHullMultiplierToMap A M) f : A.additiveHull.Hom ws ys) :
        AdditiveHullHom A ws ys).entry j k =
      ∑ r : Fin xs.length, (M.entry j r).actLeft (f.entry r k) := by
  let ws' : A.additiveHull.Obj := ws; let xs' : A.additiveHull.Obj := xs
  let ys' : A.additiveHull.Obj := ys
  let m' : MultiplierHom A.additiveHull xs' ys' := additiveHullMultiplierToMap A M
  let f₀ : A.additiveHull.Hom ws' xs' := f
  obtain ⟨s, t, -, -, hst, -⟩ := A.additiveHull.exists_comp_left_eq (x := ws') (y := xs') f₀
  have hact : m'.actLeft f₀ = A.additiveHull.comp (m'.left s) t := by
    rw [hst, MultiplierHom.actLeft_comp, MultiplierHom.actLeft_eq_left]
  let s' : AdditiveHullHom A xs xs := s; let t' : AdditiveHullHom A ws xs := t
  let ms : AdditiveHullHom A xs ys := m'.left s
  have hfac : f = comp A s' t' := hst
  have hact' : (m'.actLeft f₀ : AdditiveHullHom A ws ys) = comp A ms t' := hact
  change (m'.actLeft f₀ : AdditiveHullHom A ws ys).entry j k = _
  rw [hact', comp_entry, hfac]
  have hms : ∀ x, ms.entry j x = ∑ r : Fin xs.length, (M.entry j r).actLeft (s'.entry r x) :=
    fun x ↦ additiveHullMultiplierToMap_left_entry A M s' j x
  simp_rw [hms, sum_comp, comp_entry, ← MultiplierHom.actLeft_comp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (sum_actLeft A _ _ _).symm

/-- Canonical unital, isometric $C^*$-functor `(M(A))_⊕ → M(A_⊕)`
(`\label{thm:csc-am-equiv}`). -/
noncomputable def additiveHullMultiplierToMultiplierAdditiveHull :
    CStarFunctor A.multiplier.additiveHull A.additiveHull.multiplier where
  obj xs := xs
  map M := additiveHullMultiplierToMap A M
  map_add {xs ys} M₁ M₂ := by
    let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    refine MultiplierHom.ext_left (x := xs') (y := ys') (ContinuousLinearMap.ext fun f ↦
      AdditiveHullHom.ext (A := A) (xs := xsL) (ys := ysL) (funext fun j ↦ funext fun i ↦ ?_))
    let M₁' : AdditiveHullHom A.multiplier xsL ysL := M₁
    let M₂' : AdditiveHullHom A.multiplier xsL ysL := M₂
    let f' : AdditiveHullHom A xsL xsL := f
    change ∑ r : Fin xsL.length, (M₁'.entry j r + M₂'.entry j r).actLeft (f'.entry r i) =
      (∑ r, (M₁'.entry j r).actLeft (f'.entry r i)) + ∑ r, (M₂'.entry j r).actLeft (f'.entry r i)
    simp [MultiplierHom.actLeft_add_multiplier, Finset.sum_add_distrib]
  map_smul {xs ys} c M := by
    let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    refine MultiplierHom.ext_left (x := xs') (y := ys') (ContinuousLinearMap.ext fun f ↦
      AdditiveHullHom.ext (A := A) (xs := xsL) (ys := ysL) (funext fun j ↦ funext fun i ↦ ?_))
    let M' : AdditiveHullHom A.multiplier xsL ysL := M; let f' : AdditiveHullHom A xsL xsL := f
    change ∑ r : Fin xsL.length, (c • M'.entry j r).actLeft (f'.entry r i) =
      c • ∑ r, (M'.entry j r).actLeft (f'.entry r i)
    simp [MultiplierHom.actLeft_smul_multiplier, Finset.smul_sum]
  map_comp {xs ys zs} M₂ M₁ := by
    let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
    let zs' : A.additiveHull.Obj := zs
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys; let zsL : List A.Obj := zs
    refine MultiplierHom.ext_left (x := xs') (y := zs') (ContinuousLinearMap.ext fun f ↦
      AdditiveHullHom.ext (A := A) (xs := xsL) (ys := zsL) (funext fun k ↦ funext fun i ↦ ?_))
    let M₂' : AdditiveHullHom A.multiplier ysL zsL := M₂
    let M₁' : AdditiveHullHom A.multiplier xsL ysL := M₁
    let f' : AdditiveHullHom A xsL xsL := f
    let g : AdditiveHullHom A xsL ysL := (additiveHullMultiplierToMap A M₁').left f'
    change ∑ r : Fin xsL.length, ((comp A.multiplier M₂' M₁').entry k r).actLeft (f'.entry r i) =
      ((MultiplierHom.actLeft (A := A.additiveHull) (x := xs') (y := ys') (z := zs')
        (additiveHullMultiplierToMap A M₂') g : A.additiveHull.Hom xs' zs') :
        AdditiveHullHom A xsL zsL).entry k i
    rw [additiveHullMultiplierToMap_actLeft_entry A M₂' g k i]
    simp only [g, comp_entry, additiveHullMultiplierToMap_left_entry,
      MultiplierHom.actLeft_sum_multiplier, MultiplierHom.actLeft_comp_multiplier, sum_actLeft]
    exact Finset.sum_comm
  map_starHom {xs ys} M := by
    let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    refine MultiplierHom.ext_left (x := ys') (y := xs') (ContinuousLinearMap.ext fun g ↦
      AdditiveHullHom.ext (A := A) (xs := ysL) (ys := xsL) (funext fun i ↦ funext fun l ↦ ?_))
    let M' : AdditiveHullHom A.multiplier xsL ysL := M; let g' : AdditiveHullHom A ysL ysL := g
    change ∑ r : Fin ysL.length, (A.multiplier.starHom (M'.entry r i)).actLeft (g'.entry r l) =
      A.starHom (((additiveHullMultiplierToMap A M').right (starHom A g') :
        AdditiveHullHom A xsL ysL).entry l i)
    simp only [additiveHullMultiplierToMap_right_entry, starHom_entry,
      MultiplierHom.actLeft_starHom, starHom_sum]

@[simp, grind =] lemma additiveHullMultiplierToMultiplierAdditiveHull_obj
    (xs : A.multiplier.additiveHull.Obj) :
    (A.additiveHullMultiplierToMultiplierAdditiveHull).obj xs = xs := rfl

lemma additiveHullMultiplierToMultiplierAdditiveHull_isUnitalFunctor :
    A.additiveHullMultiplierToMultiplierAdditiveHull.IsUnitalFunctor := fun xs ↦ by
  let xs' : A.additiveHull.Obj := xs; let xsL : List A.Obj := xs
  refine MultiplierHom.ext_left (x := xs') (y := xs') (ContinuousLinearMap.ext fun f ↦
    AdditiveHullHom.ext (A := A) (xs := xsL) (ys := xsL) (funext fun j ↦ funext fun i ↦ ?_))
  let f' : AdditiveHullHom A xsL xsL := f
  change ∑ r : Fin xsL.length,
      ((idHom (A := A.multiplier) xsL).entry j r).actLeft (f'.entry r i) = f'.entry j i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hrj ↦ by
    rw [idHom_entry_of_ne (A := A.multiplier) xsL hrj, MultiplierHom.actLeft_zero_multiplier]]
  rw [idHom_entry_self (A := A.multiplier), multiplier_idObj, MultiplierHom.actLeft_id]

/-- Inverse morphism map `A.additiveHull.multiplier.Hom xs ys → A.multiplier.additiveHull.Hom xs ys`
extracting matrix entries via diagonal single-entry test matrices. -/
noncomputable def multiplierAdditiveHullToMap {xs ys : List A.Obj}
    (m : MultiplierHom A.additiveHull (xs : A.additiveHull.Obj) (ys : A.additiveHull.Obj)) :
    AdditiveHullHom A.multiplier xs ys :=
  ⟨fun j i ↦ MultiplierHom.ofPair
    (fun a ↦ ((m.left (singleEntry i i a) : AdditiveHullHom A xs ys).entry j i))
    (fun b ↦ ((m.right (singleEntry j j b) : AdditiveHullHom A xs ys).entry j i))
    (fun a b ↦ by
      let eᵢ : AdditiveHullHom A xs xs := singleEntry i i a
      let eⱼ : AdditiveHullHom A ys ys := singleEntry j j b
      have h := congrArg (fun M : AdditiveHullHom A xs ys ↦ M.entry j i) (m.central eᵢ eⱼ)
      let mr : AdditiveHullHom A xs ys := m.right eⱼ
      let ml : AdditiveHullHom A xs ys := m.left eᵢ
      change (comp A mr eᵢ).entry j i = (comp A eⱼ ml).entry j i at h
      rw [comp_entry, comp_entry] at h
      simp only [eᵢ, eⱼ] at h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun r _ hri ↦ by
            rw [singleEntry_of_ne_left hri, A.comp_zero],
          singleEntry_same,
          Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun s _ hsj ↦ by
            rw [singleEntry_of_ne_right j j hsj, A.zero_comp],
          singleEntry_same] at h
      exact h)⟩

lemma multiplierAdditiveHullToMap_entry_left {xs ys : List A.Obj}
    (m : MultiplierHom A.additiveHull (xs : A.additiveHull.Obj) (ys : A.additiveHull.Obj))
    (j : Fin ys.length) (i : Fin xs.length) (a : A.Hom (xs.get i) (xs.get i)) :
    ((multiplierAdditiveHullToMap A m).entry j i).left a =
      ((m.left (singleEntry i i a) : AdditiveHullHom A xs ys).entry j i) := rfl

lemma multiplierAdditiveHullToMap_left_inv {xs ys : List A.Obj}
    (M : AdditiveHullHom A.multiplier xs ys) :
    multiplierAdditiveHullToMap A (additiveHullMultiplierToMap A M) = M := by
  refine AdditiveHullHom.ext (A := A.multiplier) (xs := xs) (ys := ys)
    (funext fun j ↦ funext fun i ↦ MultiplierHom.ext_left (x := xs.get i) (y := ys.get j)
      (ContinuousLinearMap.ext fun a ↦ ?_))
  rw [multiplierAdditiveHullToMap_entry_left, additiveHullMultiplierToMap_left_entry,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun r _ hri ↦ by
      rw [singleEntry_of_ne_left hri, MultiplierHom.actLeft_zero]]
  rw [singleEntry_same, MultiplierHom.actLeft_eq_left]

lemma multiplierAdditiveHullToMap_right_inv {xs ys : List A.Obj}
    (m : MultiplierHom A.additiveHull (xs : A.additiveHull.Obj) (ys : A.additiveHull.Obj)) :
    additiveHullMultiplierToMap A (multiplierAdditiveHullToMap A m) = m := by
  let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
  let m' : MultiplierHom A.additiveHull xs' ys' := m
  let lhs : MultiplierHom A.additiveHull xs' ys' :=
    additiveHullMultiplierToMap A (multiplierAdditiveHullToMap A m)
  refine MultiplierHom.ext_left (x := xs') (y := ys') (ContinuousLinearMap.ext fun f ↦ ?_)
  have hsingle : ∀ (r s : Fin xs.length) (a : A.Hom (xs.get s) (xs.get r)),
      lhs.left (singleEntry (xs := xs) (ys := xs) r s a : A.additiveHull.Hom xs' xs') =
        m'.left (singleEntry (xs := xs) (ys := xs) r s a : A.additiveHull.Hom xs' xs') :=
    fun r s a ↦ by
      obtain ⟨u, v, -, -, rfl, -⟩ := A.exists_comp_left_eq a
      let e₁ : A.additiveHull.Hom xs' xs' := singleEntry (xs := xs) (ys := xs) r r u
      let e₂ : A.additiveHull.Hom xs' xs' := singleEntry (xs := xs) (ys := xs) r s v
      let e₁₂ : A.additiveHull.Hom xs' xs' := singleEntry (xs := xs) (ys := xs) r s (A.comp u v)
      have hfac : e₁₂ = A.additiveHull.comp e₁ e₂ :=
        (comp_singleEntry_singleEntry r r s u v).symm
      refine AdditiveHullHom.ext (A := A) (xs := xs) (ys := ys) (funext fun j ↦ funext fun i ↦ ?_)
      have hL := congrArg (fun M : AdditiveHullHom A xs ys ↦ M.entry j i)
        (by rw [hfac, m'.left_comp] : m'.left e₁₂ = A.additiveHull.comp (m'.left e₁) e₂)
      let mu : AdditiveHullHom A xs ys := m'.left e₁
      change ∑ t : Fin xs.length, _ = (m'.left e₁₂ : AdditiveHullHom A xs ys).entry j i
      rw [hL]
      change ∑ t : Fin xs.length, _ =
        (comp A mu (singleEntry (xs := xs) (ys := xs) r s v)).entry j i
      rw [comp_entry]
      by_cases his : i = s
      · subst his
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun t _ htr ↦ by
              rw [singleEntry_of_ne_left htr, MultiplierHom.actLeft_zero],
            Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun t _ htr ↦ by
              rw [singleEntry_of_ne_left htr, A.comp_zero],
            singleEntry_same, singleEntry_same, MultiplierHom.actLeft_comp,
            MultiplierHom.actLeft_eq_left, multiplierAdditiveHullToMap_entry_left]
      · rw [Finset.sum_eq_zero fun t _ ↦ by
              rw [singleEntry_of_ne_right r t his, MultiplierHom.actLeft_zero],
            Finset.sum_eq_zero fun t _ ↦ by rw [singleEntry_of_ne_right r t his, A.comp_zero]]
  let f' : AdditiveHullHom A xs xs := f
  let srs (r s : Fin xs.length) : A.additiveHull.Hom xs' xs' :=
    singleEntry (xs := xs) (ys := xs) r s (f'.entry r s)
  have hf : f = ∑ r : Fin xs.length, ∑ s : Fin xs.length, srs r s := eq_sum_singleEntry f'
  change lhs.left f = m'.left f
  rw [hf, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun s _ ↦ hsingle r s (f'.entry r s)

/-- Canonical inverse unital, isometric $C^*$-functor `M(A_⊕) → (M(A))_⊕`
(`\label{thm:csc-am-equiv}`). -/
noncomputable def multiplierAdditiveHullToAdditiveHullMultiplier :
    CStarFunctor A.additiveHull.multiplier A.multiplier.additiveHull where
  obj xs := xs
  map {xs ys} m := multiplierAdditiveHullToMap A (xs := xs) (ys := ys) m
  map_add {xs ys} m₁ m₂ := by
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    let M₁ : AdditiveHullHom A.multiplier xsL ysL := multiplierAdditiveHullToMap A m₁
    let M₂ : AdditiveHullHom A.multiplier xsL ysL := multiplierAdditiveHullToMap A m₂
    change multiplierAdditiveHullToMap A (xs := xsL) (ys := ysL) (m₁ + m₂) = M₁ + M₂
    rw [← multiplierAdditiveHullToMap_left_inv A (M₁ + M₂)]
    exact congrArg (multiplierAdditiveHullToMap A (xs := xsL) (ys := ysL)) <| by
      have h := A.additiveHullMultiplierToMultiplierAdditiveHull.map_add
        (x := (xsL : A.multiplier.additiveHull.Obj)) (y := (ysL : A.multiplier.additiveHull.Obj))
        M₁ M₂
      change additiveHullMultiplierToMap A (M₁ + M₂) =
        additiveHullMultiplierToMap A M₁ + additiveHullMultiplierToMap A M₂ at h
      rw [h, multiplierAdditiveHullToMap_right_inv, multiplierAdditiveHullToMap_right_inv]
  map_smul {xs ys} c m := by
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    let M : AdditiveHullHom A.multiplier xsL ysL := multiplierAdditiveHullToMap A m
    change multiplierAdditiveHullToMap A (xs := xsL) (ys := ysL) (c • m) = c • M
    rw [← multiplierAdditiveHullToMap_left_inv A (c • M)]
    exact congrArg (multiplierAdditiveHullToMap A (xs := xsL) (ys := ysL)) <| by
      have h := A.additiveHullMultiplierToMultiplierAdditiveHull.map_smul
        (x := (xsL : A.multiplier.additiveHull.Obj)) (y := (ysL : A.multiplier.additiveHull.Obj))
        c M
      change additiveHullMultiplierToMap A (c • M) = c • additiveHullMultiplierToMap A M at h
      rw [h, multiplierAdditiveHullToMap_right_inv]
  map_comp {xs ys zs} m₂ m₁ := by
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys; let zsL : List A.Obj := zs
    let M₂ : AdditiveHullHom A.multiplier ysL zsL := multiplierAdditiveHullToMap A m₂
    let M₁ : AdditiveHullHom A.multiplier xsL ysL := multiplierAdditiveHullToMap A m₁
    change multiplierAdditiveHullToMap A (xs := xsL) (ys := zsL)
      (A.additiveHull.multiplier.comp m₂ m₁) = comp A.multiplier M₂ M₁
    rw [← multiplierAdditiveHullToMap_left_inv A (comp A.multiplier M₂ M₁)]
    exact congrArg (multiplierAdditiveHullToMap A (xs := xsL) (ys := zsL)) <| by
      have h := A.additiveHullMultiplierToMultiplierAdditiveHull.map_comp
        (x := (xsL : A.multiplier.additiveHull.Obj)) (y := (ysL : A.multiplier.additiveHull.Obj))
        (z := (zsL : A.multiplier.additiveHull.Obj)) M₂ M₁
      change additiveHullMultiplierToMap A (comp A.multiplier M₂ M₁) =
        A.additiveHull.multiplier.comp (additiveHullMultiplierToMap A M₂)
          (additiveHullMultiplierToMap A M₁) at h
      rw [h, multiplierAdditiveHullToMap_right_inv, multiplierAdditiveHullToMap_right_inv]
  map_starHom {xs ys} m := by
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    let M : AdditiveHullHom A.multiplier xsL ysL := multiplierAdditiveHullToMap A m
    change multiplierAdditiveHullToMap A (xs := ysL) (ys := xsL)
      (A.additiveHull.multiplier.starHom m) = starHom A.multiplier M
    rw [← multiplierAdditiveHullToMap_left_inv A (starHom A.multiplier M)]
    exact congrArg (multiplierAdditiveHullToMap A (xs := ysL) (ys := xsL)) <| by
      have h := A.additiveHullMultiplierToMultiplierAdditiveHull.map_starHom
        (x := (xsL : A.multiplier.additiveHull.Obj)) (y := (ysL : A.multiplier.additiveHull.Obj)) M
      change additiveHullMultiplierToMap A (starHom A.multiplier M) =
        A.additiveHull.multiplier.starHom (additiveHullMultiplierToMap A M) at h
      rw [h, multiplierAdditiveHullToMap_right_inv]

@[simp, grind =] lemma multiplierAdditiveHullToAdditiveHullMultiplier_obj
    (xs : A.additiveHull.multiplier.Obj) :
    (A.multiplierAdditiveHullToAdditiveHullMultiplier).obj xs = xs := rfl

/-- Left inverse identity for `(M(A))_⊕ ≃ M(A_⊕)`. -/
theorem multiplierAdditiveHullTo_comp_toMultiplier :
    A.multiplierAdditiveHullToAdditiveHullMultiplier.comp
      A.additiveHullMultiplierToMultiplierAdditiveHull =
      CStarFunctor.id A.multiplier.additiveHull :=
  CStarFunctor.ext rfl (heq_of_eq (funext fun xs ↦ funext fun ys ↦ funext fun M ↦
    multiplierAdditiveHullToMap_left_inv A (xs := xs) (ys := ys) M))

/-- Right inverse identity for `(M(A))_⊕ ≃ M(A_⊕)`. -/
theorem toMultiplier_comp_multiplierAdditiveHullTo :
    A.additiveHullMultiplierToMultiplierAdditiveHull.comp
      A.multiplierAdditiveHullToAdditiveHullMultiplier =
      CStarFunctor.id A.additiveHull.multiplier :=
  CStarFunctor.ext rfl (heq_of_eq (funext fun xs ↦ funext fun ys ↦ funext fun m ↦
    multiplierAdditiveHullToMap_right_inv A (xs := xs) (ys := ys) m))

/-- `A.additiveHullMultiplierToMultiplierAdditiveHull` is faithful. -/
theorem additiveHullMultiplierToMultiplierAdditiveHull_isFaithful :
    A.additiveHullMultiplierToMultiplierAdditiveHull.IsFaithful :=
  fun xs ys M₁ M₂ h ↦ by
    have h' := congrArg (multiplierAdditiveHullToMap A (xs := xs) (ys := ys)) h
    exact (multiplierAdditiveHullToMap_left_inv A M₁).symm.trans
      (h'.trans (multiplierAdditiveHullToMap_left_inv A M₂))

/-- `A.multiplierAdditiveHullToAdditiveHullMultiplier` is faithful. -/
theorem multiplierAdditiveHullToAdditiveHullMultiplier_isFaithful :
    A.multiplierAdditiveHullToAdditiveHullMultiplier.IsFaithful :=
  fun xs ys m₁ m₂ h ↦ by
    have h' := congrArg (additiveHullMultiplierToMap A (xs := xs) (ys := ys)) h
    exact (multiplierAdditiveHullToMap_right_inv A m₁).symm.trans
      (h'.trans (multiplierAdditiveHullToMap_right_inv A m₂))

/-- `A.multiplierAdditiveHullToAdditiveHullMultiplier` is a unital $C^*$-functor. -/
theorem multiplierAdditiveHullToAdditiveHullMultiplier_isUnitalFunctor :
    A.multiplierAdditiveHullToAdditiveHullMultiplier.IsUnitalFunctor := fun xs ↦ by
  let xs' : A.multiplier.additiveHull.Obj := xs
  have h := congrArg (multiplierAdditiveHullToMap A (xs := xs') (ys := xs'))
    (A.additiveHullMultiplierToMultiplierAdditiveHull_isUnitalFunctor xs')
  exact h.symm.trans (multiplierAdditiveHullToMap_left_inv A _)

/-- Canonical identity-on-objects unitary equivalence `(M(A))_⊕ ≃ᵤ M(A_⊕)`
(`\label{thm:csc-am-equiv}`). -/
noncomputable def multiplierAdditiveHullEquiv :
    UnitaryEquivalence A.multiplier.additiveHull A.additiveHull.multiplier where
  functor := A.additiveHullMultiplierToMultiplierAdditiveHull
  inverse := A.multiplierAdditiveHullToAdditiveHullMultiplier
  isUnital_functor := A.additiveHullMultiplierToMultiplierAdditiveHull_isUnitalFunctor
  isUnital_inverse := A.multiplierAdditiveHullToAdditiveHullMultiplier_isUnitalFunctor
  unitIso xs := UnitaryIso.refl A.multiplier.additiveHull xs
  unitIso_naturality {xs ys} M := by
    have h : A.multiplierAdditiveHullToAdditiveHullMultiplier.map
        (A.additiveHullMultiplierToMultiplierAdditiveHull.map M) = M :=
      multiplierAdditiveHullToMap_left_inv A (xs := xs) (ys := ys) M
    change A.multiplier.additiveHull.comp (A.multiplier.additiveHull.idObj ys) M =
      A.multiplier.additiveHull.comp _ (A.multiplier.additiveHull.idObj xs)
    rw [h, A.multiplier.additiveHull.idObj_comp, A.multiplier.additiveHull.comp_idObj]
  counitIso ys := UnitaryIso.refl A.additiveHull.multiplier ys
  counitIso_naturality {xs ys} m := by
    have h : A.additiveHullMultiplierToMultiplierAdditiveHull.map
        (A.multiplierAdditiveHullToAdditiveHullMultiplier.map m) = m :=
      multiplierAdditiveHullToMap_right_inv A (xs := xs) (ys := ys) m
    change A.additiveHull.multiplier.comp (A.additiveHull.multiplier.idObj ys) _ =
      A.additiveHull.multiplier.comp m (A.additiveHull.multiplier.idObj xs)
    rw [h, A.additiveHull.multiplier.idObj_comp, A.additiveHull.multiplier.comp_idObj]

/-- Isometric $\mathbb{C}$-linear equivalence on hom-spaces
`(M(A))_⊕(xs, ys) ≃ₗᵢ[ℂ] M(A_⊕)(xs, ys)` (`\label{thm:csc-am-equiv}`). -/
noncomputable def multiplierAdditiveHullHomEquiv (xs ys : A.multiplier.additiveHull.Obj) :
    A.multiplier.additiveHull.Hom xs ys ≃ₗᵢ[ℂ]
      A.additiveHull.multiplier.Hom (A.additiveHullMultiplierToMultiplierAdditiveHull.obj xs)
        (A.additiveHullMultiplierToMultiplierAdditiveHull.obj ys) where
  toFun := A.additiveHullMultiplierToMultiplierAdditiveHull.map
  invFun := A.multiplierAdditiveHullToAdditiveHullMultiplier.map
  left_inv M := multiplierAdditiveHullToMap_left_inv A (xs := xs) (ys := ys) M
  right_inv m := multiplierAdditiveHullToMap_right_inv A (xs := xs) (ys := ys) m
  map_add' := A.additiveHullMultiplierToMultiplierAdditiveHull.map_add
  map_smul' := A.additiveHullMultiplierToMultiplierAdditiveHull.map_smul
  norm_map' M := A.additiveHullMultiplierToMultiplierAdditiveHull.norm_map_eq_of_faithful
    A.additiveHullMultiplierToMultiplierAdditiveHull_isFaithful M

lemma multiplierAdditiveHullHomEquiv_apply
    (xs ys : A.multiplier.additiveHull.Obj) (M : A.multiplier.additiveHull.Hom xs ys) :
    A.multiplierAdditiveHullHomEquiv xs ys M =
      A.additiveHullMultiplierToMultiplierAdditiveHull.map M := rfl

lemma multiplierAdditiveHullHomEquiv_symm_apply
    (xs ys : A.multiplier.additiveHull.Obj)
    (m : A.additiveHull.multiplier.Hom (A.additiveHullMultiplierToMultiplierAdditiveHull.obj xs)
      (A.additiveHullMultiplierToMultiplierAdditiveHull.obj ys)) :
    (A.multiplierAdditiveHullHomEquiv xs ys).symm m =
      A.multiplierAdditiveHullToAdditiveHullMultiplier.map m := rfl

/-- Intertwining of `(M(A))_⊕ ≃ M(A_⊕)` with the canonical ideal inclusions `kappa`. -/
lemma multiplierAdditiveHullTo_map_kappa_entry {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) (j : Fin ys.length) (i : Fin xs.length) :
    (multiplierAdditiveHullToMap A (xs := xs) (ys := ys)
      ((kappa A.additiveHull).map (x := (xs : A.additiveHull.Obj))
        (y := (ys : A.additiveHull.Obj)) f)).entry j i = (kappa A).map (f.entry j i) := by
  let xs' : A.additiveHull.Obj := xs; let ys' : A.additiveHull.Obj := ys
  refine MultiplierHom.ext_left (ContinuousLinearMap.ext fun (a : A.Hom (xs.get i) (xs.get i)) ↦ ?_)
  have hk := kappa_map_left (A := A.additiveHull) (x := xs') (y := ys') f (singleEntry i i a)
  have he := congrArg (fun M : AdditiveHullHom A xs ys ↦ M.entry j i) hk
  change (((kappa A.additiveHull).map (x := xs') (y := ys') f).left (singleEntry i i a) :
      AdditiveHullHom A xs ys).entry j i = (comp A f (singleEntry i i a)).entry j i at he
  change (((kappa A.additiveHull).map (x := xs') (y := ys') f).left (singleEntry i i a) :
      AdditiveHullHom A xs ys).entry j i = A.comp (f.entry j i) a
  rw [he, comp_entry, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun r _ hri ↦ by
    rw [singleEntry_of_ne_left hri, A.comp_zero], singleEntry_same]

end MultiplierAdditiveHull

/-! ### Finite multiplier direct sums (`\label{prop:csc-am-direct-sums}`) -/

section MultiplierDirectSums

open AdditiveHullHom

variable (A : CStarCategory.{u, v})

/-- Canonical singleton column multiplier `[xs.get i] → xs` in `A.additiveHull.multiplier`. -/
noncomputable def AdditiveHull.inSingletonMultiplier (xs : List A.Obj) (i : Fin xs.length) :
    A.additiveHull.multiplier.Hom (A.toAdditiveHull.obj (xs.get i)) (xs : A.additiveHull.Obj) :=
  A.additiveHullMultiplierToMultiplierAdditiveHull.map
    (x := ([xs.get i] : A.multiplier.additiveHull.Obj))
    (y := (xs : A.multiplier.additiveHull.Obj))
    (AdditiveHull.inSingleton (A := A.multiplier) xs i)

/-- Every list `xs` is the multiplier direct sum of its singletons `[xs.get i]` in
`A.additiveHull` (`\label{prop:csc-am-direct-sums}`(i)). -/
theorem AdditiveHull.isMultiplierDirectSum_inSingleton (xs : List A.Obj) :
    A.additiveHull.IsMultiplierDirectSum
      (fun i : Fin xs.length ↦ A.toAdditiveHull.obj (xs.get i)) (xs : A.additiveHull.Obj)
      (AdditiveHull.inSingletonMultiplier A xs) := by
  let xs' : A.additiveHull.Obj := xs
  let xsM : A.multiplier.additiveHull.Obj := xs
  let Φ := A.additiveHullMultiplierToMultiplierAdditiveHull
  have hΦu := A.additiveHullMultiplierToMultiplierAdditiveHull_isUnitalFunctor
  rw [isMultiplierDirectSum_iff_fintype (A := A.additiveHull)
    (x := fun i : Fin xs.length ↦ A.toAdditiveHull.obj (xs.get i)) (s := xs')]
  refine ⟨fun i ↦ ?_, ?_⟩
  · let xᵢ : A.multiplier.additiveHull.Obj := [xs.get i]
    let ιi : A.multiplier.additiveHull.Hom xᵢ xsM :=
      AdditiveHull.inSingleton (A := A.multiplier) xs i
    change A.additiveHull.multiplier.comp (A.additiveHull.multiplier.starHom (Φ.map ιi))
        (Φ.map ιi) = A.additiveHull.multiplier.idObj (Φ.obj xᵢ)
    rw [← Φ.map_starHom, ← Φ.map_comp,
      (A.multiplier.additiveHull.isIsometry_iff _).mp
        (AdditiveHull.isIsometry_inSingleton (A := A.multiplier) xs i), hΦu]
  · let xM : Fin xs.length → A.multiplier.additiveHull.Obj := fun i ↦ [xs.get i]
    let ι : ∀ i : Fin xs.length, A.multiplier.additiveHull.Hom (xM i) xsM :=
      fun i ↦ AdditiveHull.inSingleton (A := A.multiplier) xs i
    change (∑ i : Fin xs.length, A.additiveHull.multiplier.comp (Φ.map (ι i))
        (A.additiveHull.multiplier.starHom (Φ.map (ι i)))) =
      A.additiveHull.multiplier.idObj (Φ.obj xsM)
    calc ∑ i : Fin xs.length, A.additiveHull.multiplier.comp (Φ.map (ι i))
            (A.additiveHull.multiplier.starHom (Φ.map (ι i)))
        = Φ.map (∑ i : Fin xs.length, A.multiplier.additiveHull.comp (ι i)
            (A.multiplier.additiveHull.starHom (ι i))) := by
          rw [Φ.map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Φ.map_starHom, ← Φ.map_comp]
      _ = A.additiveHull.multiplier.idObj (Φ.obj xsM) := by
          rw [show (∑ i : Fin xs.length, A.multiplier.additiveHull.comp (ι i)
              (A.multiplier.additiveHull.starHom (ι i))) = A.multiplier.additiveHull.idObj xsM from
            AdditiveHull.sum_inSingleton_comp_starHom (A := A.multiplier) xs, hΦu]

/-- A (possibly non-unital) $C^*$-category `B` *admits all finite multiplier direct sums* if every
finite list of objects admits a multiplier direct sum in `B`. -/
def HasFiniteMultiplierDirectSums (B : CStarCategory.{u, v}) : Prop :=
  ∀ xs : List B.Obj,
    ∃ (s : B.Obj) (inc : ∀ i : Fin xs.length, B.multiplier.Hom (xs.get i) s),
      B.IsMultiplierDirectSum (fun i ↦ xs.get i) s inc

lemma hasFiniteMultiplierDirectSums_def (B : CStarCategory.{u, v}) :
    B.HasFiniteMultiplierDirectSums = (∀ xs : List B.Obj,
      ∃ (s : B.Obj) (inc : ∀ i : Fin xs.length, B.multiplier.Hom (xs.get i) s),
        B.IsMultiplierDirectSum (fun i ↦ xs.get i) s inc) := rfl

@[simp, grind =] lemma hasFiniteMultiplierDirectSums_iff (B : CStarCategory.{u, v}) :
    B.HasFiniteMultiplierDirectSums ↔ ∀ xs : List B.Obj,
      ∃ (s : B.Obj) (inc : ∀ i : Fin xs.length, B.multiplier.Hom (xs.get i) s),
        B.IsMultiplierDirectSum (fun i ↦ xs.get i) s inc := Iff.rfl

/-- `B` admits finite multiplier direct sums if and only if its multiplier category `B.multiplier`
admits finite $*$-direct sums. -/
theorem hasFiniteMultiplierDirectSums_iff_multiplier (B : CStarCategory.{u, v}) :
    B.HasFiniteMultiplierDirectSums ↔ B.multiplier.HasFiniteDirectSums :=
  forall_congr' fun xs ↦ exists_congr fun s ↦ exists_congr fun inc ↦
    isMultiplierDirectSum_iff_fintype B (fun i ↦ xs.get i) s inc

/-- For any unital $C^*$-category `C`, its additive hull `C.additiveHull` admits all finite
$*$-direct sums. -/
theorem hasFiniteDirectSums_additiveHull (C : CStarCategory.{u, v}) [C.HasIdentities] :
    C.additiveHull.HasFiniteDirectSums := by
  intro xss
  induction xss with
  | nil =>
    have := C.additiveHull_subsingleton_of_nil_left []
    exact ⟨[], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | cons x xs ih =>
    obtain ⟨s, ι, hiso, hsum⟩ := ih
    let x' : List C.Obj := x; let s' : List C.Obj := s
    let t : C.additiveHull.Obj := x' ++ s'
    let inL : C.additiveHull.Hom x t := AdditiveHull.inLeft x' s'
    let inR : C.additiveHull.Hom s t := AdditiveHull.inRight x' s'
    let inc : ∀ i : Fin (x :: xs).length, C.additiveHull.Hom ((x :: xs).get i) t
      | ⟨0, _⟩ => inL
      | ⟨k + 1, hk⟩ => C.additiveHull.comp inR (ι ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    refine ⟨t, inc, fun i ↦ ?_, ?_⟩
    · rcases i with ⟨_ | k, hk⟩
      · exact AdditiveHull.isIsometry_inLeft x' s'
      · rw [C.additiveHull.isIsometry_iff]
        change C.additiveHull.comp (C.additiveHull.starHom (C.additiveHull.comp inR (ι _)))
          (C.additiveHull.comp inR (ι _)) = C.additiveHull.idObj _
        rw [C.additiveHull.starHom_comp, C.additiveHull.comp_assoc,
          ← C.additiveHull.comp_assoc (C.additiveHull.starHom inR),
          (C.additiveHull.isIsometry_iff inR).mp (AdditiveHull.isIsometry_inRight x' s'),
          C.additiveHull.idObj_comp]
        exact (C.additiveHull.isIsometry_iff _).mp (hiso _)
    · change (∑ i : Fin (xs.length + 1), C.additiveHull.comp (inc i)
          (C.additiveHull.starHom (inc i))) = C.additiveHull.idObj t
      rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin xs.length, C.additiveHull.comp (inc j.succ)
            (C.additiveHull.starHom (inc j.succ))) =
          C.additiveHull.comp inR (C.additiveHull.starHom inR) := by
        calc ∑ j : Fin xs.length, C.additiveHull.comp (C.additiveHull.comp inR (ι j))
                (C.additiveHull.starHom (C.additiveHull.comp inR (ι j)))
            = C.additiveHull.comp inR (C.additiveHull.comp (∑ j : Fin xs.length,
                  C.additiveHull.comp (ι j) (C.additiveHull.starHom (ι j)))
                  (C.additiveHull.starHom inR)) := by
              rw [sum_comp, comp_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                simp only [C.additiveHull.starHom_comp, C.additiveHull.comp_assoc]
          _ = C.additiveHull.comp inR (C.additiveHull.starHom inR) := by
              rw [hsum, C.additiveHull.idObj_comp]
      rw [htail]
      exact AdditiveHull.inLeft_comp_starHom_add_inRight x' s'

/-- `A.additiveHull` admits all finite multiplier direct sums
(`\label{prop:csc-am-direct-sums}`(iv)). -/
theorem hasFiniteMultiplierDirectSums_additiveHull :
    A.additiveHull.HasFiniteMultiplierDirectSums := by
  rw [hasFiniteMultiplierDirectSums_iff_multiplier]
  intro xss
  let xss' : List A.multiplier.additiveHull.Obj := xss
  obtain ⟨s, ι, hiso, hsum⟩ := hasFiniteDirectSums_additiveHull A.multiplier xss'
  let Φ := A.additiveHullMultiplierToMultiplierAdditiveHull
  have hΦu := A.additiveHullMultiplierToMultiplierAdditiveHull_isUnitalFunctor
  refine ⟨Φ.obj s, fun i ↦ Φ.map (ι i), fun i ↦ ?_, ?_⟩
  · change A.additiveHull.multiplier.comp (A.additiveHull.multiplier.starHom (Φ.map (ι i)))
        (Φ.map (ι i)) = A.additiveHull.multiplier.idObj (Φ.obj (xss'.get i))
    rw [← Φ.map_starHom, ← Φ.map_comp, (A.multiplier.additiveHull.isIsometry_iff _).mp (hiso i),
      hΦu]
  · calc ∑ i : Fin xss'.length, A.additiveHull.multiplier.comp (Φ.map (ι i))
            (A.additiveHull.multiplier.starHom (Φ.map (ι i)))
        = Φ.map (∑ i : Fin xss'.length, A.multiplier.additiveHull.comp (ι i)
            (A.multiplier.additiveHull.starHom (ι i))) := by
          rw [Φ.map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Φ.map_starHom, ← Φ.map_comp]
      _ = A.additiveHull.multiplier.idObj (Φ.obj s) := by rw [hsum, hΦu]

end MultiplierDirectSums

end CStarCategory

namespace CStarFunctor

section LiftAdditiveHullNonDegenerate

open CStarCategory CStarCategory.AdditiveHullHom

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

private lemma multiplier_sum_left {D : CStarCategory.{u, v}} {x y : D.Obj} {κ : Type*}
    (s : Finset κ) (g : κ → D.multiplier.Hom x y) (a : D.Hom x x) :
    (∑ k ∈ s, g k).left a = ∑ k ∈ s, (g k).left a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk]; exact congrArg (_ + ·) ih

private lemma multiplier_sum_right {D : CStarCategory.{u, v}} {x y : D.Obj} {κ : Type*}
    (s : Finset κ) (g : κ → D.multiplier.Hom x y) (b : D.Hom y y) :
    (∑ k ∈ s, g k).right b = ∑ k ∈ s, (g k).right b := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk]; exact congrArg (_ + ·) ih

private lemma tendsto_ultrastrong_sum {D : CStarCategory.{u, v}} {x y : D.Obj} {ι κ : Type*}
    {l : Filter ι} (s : Finset κ) (f : κ → ι → D.multiplier.Hom x y) (m : κ → D.multiplier.Hom x y)
    (hf : ∀ k ∈ s, Tendsto (f k) l (@nhds _ (D.ultrastrongTopology x y) (m k))) :
    Tendsto (fun t ↦ ∑ k ∈ s, f k t) l (@nhds _ (D.ultrastrongTopology x y) (∑ k ∈ s, m k)) := by
  rw [D.tendsto_ultrastrong_iff_end]
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · simp_rw [multiplier_sum_left s _ a]
    exact tendsto_finsetSum s fun k hk ↦ (D.tendsto_ultrastrong_iff_end.mp (hf k hk)).1 a
  · simp_rw [multiplier_sum_right s _ b]
    exact tendsto_finsetSum s fun k hk ↦ (D.tendsto_ultrastrong_iff_end.mp (hf k hk)).2 b

private lemma isNonDegenerate_liftAdditiveHull_of_fixedSum
    (F : CStarFunctor A B.multiplier) (hF : F.IsNonDegenerate)
    (sumObj : List A.Obj → B.Obj)
    (inHom : ∀ (xs : List A.Obj) (i : Fin xs.length),
      B.multiplier.Hom (F.obj (xs.get i)) (sumObj xs))
    (hsum : ∀ xs : List A.Obj, B.IsMultiplierDirectSum (fun i ↦ F.obj (xs.get i)) (sumObj xs)
      (inHom xs)) :
    (F.liftAdditiveHull sumObj inHom (fun xs i ↦ (hsum xs).1 i)
      (fun xs _ _ hij ↦ (hsum xs).2.1 _ _ hij.symm)).IsNonDegenerate := by
  let Fbar := F.extendMultiplier hF
  have hFbar_u : Fbar.IsUnitalFunctor := F.extendMultiplier_isUnitalFunctor hF
  have hFbar_c : Fbar.IsUltrastrongContinuousOnBounded :=
    F.extendMultiplier_isUltrastrongContinuousOnBounded hF
  have hiso : ∀ xs i, B.multiplier.IsIsometry (inHom xs i) := fun xs i ↦ (hsum xs).1 i
  have horth : ∀ xs ⦃i j⦄, i ≠ j →
      B.multiplier.comp (B.multiplier.starHom (inHom xs j)) (inHom xs i) = 0 :=
    fun xs _ _ hij ↦ (hsum xs).2.1 _ _ hij.symm
  have hid : ∀ xs, (∑ i : Fin xs.length,
      B.multiplier.comp (inHom xs i) (B.multiplier.starHom (inHom xs i))) =
      B.multiplier.idObj (sumObj xs) :=
    fun xs ↦ ((isMultiplierDirectSum_iff_fintype B _ _ _).mp (hsum xs)).2
  let Ψ := A.multiplierAdditiveHullToAdditiveHullMultiplier
  let G : CStarFunctor A.additiveHull.multiplier B.multiplier :=
    (Fbar.liftAdditiveHull sumObj inHom hiso horth).comp Ψ
  have hG_u : G.IsUnitalFunctor := fun xs ↦ by
    change (Fbar.liftAdditiveHull sumObj inHom hiso horth).map
        (Ψ.map (A.additiveHull.multiplier.idObj xs)) = B.multiplier.idObj (sumObj xs)
    rw [A.multiplierAdditiveHullToAdditiveHullMultiplier_isUnitalFunctor xs]
    exact Fbar.liftAdditiveHull_isUnitalFunctor sumObj inHom hFbar_u hid xs
  have hG_c : G.IsUltrastrongContinuousOnBounded := by
    intro xs ys R m hm
    let _ : TopologicalSpace (A.additiveHull.multiplier.Hom xs ys) :=
      A.additiveHull.ultrastrongTopology xs ys
    let l : Filter (A.additiveHull.multiplier.Hom xs ys) :=
      𝓝[Metric.closedBall (0 : A.additiveHull.multiplier.Hom xs ys) R] m
    have hl_t : Tendsto _root_.id l (𝓝 m) := tendsto_id.mono_right nhdsWithin_le_nhds
    have hl_bdd : ∀ᶠ t in l, t ∈ Metric.closedBall (0 : A.additiveHull.multiplier.Hom xs ys) R :=
      self_mem_nhdsWithin
    have hent_le : ∀ (t : A.additiveHull.multiplier.Hom xs ys)
        (j : Fin (ys : List A.Obj).length) (i : Fin (xs : List A.Obj).length),
        t ∈ Metric.closedBall (0 : A.additiveHull.multiplier.Hom xs ys) R →
        (multiplierAdditiveHullToMap A t).entry j i ∈
          Metric.closedBall (0 : A.multiplier.Hom ((xs : List A.Obj).get i)
            ((ys : List A.Obj).get j)) R := fun t j i ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at ht ⊢
      exact (norm_entry_le (multiplierAdditiveHullToMap A t) j i).trans ((Ψ.norm_map_le t).trans ht)
    have hentry_tend : ∀ (j : Fin (ys : List A.Obj).length) (i : Fin (xs : List A.Obj).length),
        Tendsto (fun t : A.additiveHull.multiplier.Hom xs ys ↦
            (multiplierAdditiveHullToMap A t).entry j i) l
          (@nhds _ (A.ultrastrongTopology ((xs : List A.Obj).get i) ((ys : List A.Obj).get j))
            ((multiplierAdditiveHullToMap A m).entry j i)) := by
      intro j i; rw [A.tendsto_ultrastrong_iff_end]
      have hconv := A.additiveHull.tendsto_ultrastrong_iff_end.mp hl_t
      let ev : A.additiveHull.Hom xs ys →ₗ[ℂ]
          A.Hom ((xs : List A.Obj).get i) ((ys : List A.Obj).get j) :=
        { toFun := fun M ↦ (M : AdditiveHullHom A xs ys).entry j i
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hent_cont : Continuous ev := (ev.mkContinuous 1 fun M ↦
        (norm_entry_le (M : AdditiveHullHom A xs ys) j i).trans_eq (one_mul _).symm).continuous
      exact ⟨fun a ↦ (hent_cont.tendsto _).comp (hconv.1 (singleEntry (xs := xs) (ys := xs) i i a)),
        fun b ↦ (hent_cont.tendsto _).comp (hconv.2 (singleEntry (xs := ys) (ys := ys) j j b))⟩
    change Tendsto (fun t ↦ ∑ j : Fin (ys : List A.Obj).length, ∑ i : Fin (xs : List A.Obj).length,
        B.multiplier.comp (inHom ys j) (B.multiplier.comp
          (Fbar.map ((multiplierAdditiveHullToMap A t).entry j i))
          (B.multiplier.starHom (inHom xs i))))
      l (@nhds _ (B.ultrastrongTopology (sumObj xs) (sumObj ys))
        (∑ j : Fin (ys : List A.Obj).length, ∑ i : Fin (xs : List A.Obj).length,
          B.multiplier.comp (inHom ys j) (B.multiplier.comp
            (Fbar.map ((multiplierAdditiveHullToMap A m).entry j i))
            (B.multiplier.starHom (inHom xs i)))))
    refine tendsto_ultrastrong_sum Finset.univ _ _ fun j _ ↦
      tendsto_ultrastrong_sum Finset.univ _ _ fun i _ ↦ ?_
    have hF_ent : Tendsto (fun t ↦ Fbar.map ((multiplierAdditiveHullToMap A t).entry j i)) l
        (@nhds _ (B.ultrastrongTopology (F.obj ((xs : List A.Obj).get i))
            (F.obj ((ys : List A.Obj).get j)))
          (Fbar.map ((multiplierAdditiveHullToMap A m).entry j i))) :=
      (@ContinuousWithinAt.tendsto _ _
        (A.ultrastrongTopology ((xs : List A.Obj).get i) ((ys : List A.Obj).get j))
        (B.ultrastrongTopology (F.obj ((xs : List A.Obj).get i))
          (F.obj ((ys : List A.Obj).get j))) _ _ _
        (hFbar_c _ _ R _ (hent_le m j i hm))).comp
        (@tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ _
          (A.ultrastrongTopology ((xs : List A.Obj).get i) ((ys : List A.Obj).get j)) _ _ _ _
          (hentry_tend j i) (hl_bdd.mono fun t ht ↦ hent_le t j i ht))
    exact (@Continuous.tendsto _ _ (B.ultrastrongTopology (sumObj xs)
        (F.obj ((ys : List A.Obj).get j)))
      (B.ultrastrongTopology (sumObj xs) (sumObj ys)) _
      (B.continuous_comp_left_ultrastrongTopology (inHom ys j)) _).comp
      ((@Continuous.tendsto _ _ (B.ultrastrongTopology (F.obj ((xs : List A.Obj).get i))
          (F.obj ((ys : List A.Obj).get j)))
        (B.ultrastrongTopology (sumObj xs) (F.obj ((ys : List A.Obj).get j))) _
        (B.continuous_comp_right_ultrastrongTopology (B.multiplier.starHom (inHom xs i))) _).comp
        hF_ent)
  have hEq : G.comp (kappa A.additiveHull) = F.liftAdditiveHull sumObj inHom hiso horth := by
    refine CStarFunctor.ext rfl (heq_of_eq (funext fun xs ↦ funext fun ys ↦ funext fun f ↦ ?_))
    let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
    let f' : AdditiveHullHom A xsL ysL := f
    change ∑ j : Fin ysL.length, ∑ i : Fin xsL.length,
        B.multiplier.comp (inHom ysL j) (B.multiplier.comp (Fbar.map
          ((multiplierAdditiveHullToMap A (xs := xsL) (ys := ysL)
            ((kappa A.additiveHull).map (x := (xsL : A.additiveHull.Obj))
              (y := (ysL : A.additiveHull.Obj)) f')).entry j i))
          (B.multiplier.starHom (inHom xsL i))) =
      ∑ j : Fin ysL.length, ∑ i : Fin xsL.length,
        B.multiplier.comp (inHom ysL j) (B.multiplier.comp
          (F.map (f'.entry j i)) (B.multiplier.starHom (inHom xsL i)))
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [A.multiplierAdditiveHullTo_map_kappa_entry f' j i]
    exact congrArg (fun m ↦ B.multiplier.comp (inHom ysL j)
      (B.multiplier.comp m (B.multiplier.starHom (inHom xsL i))))
      (F.extendMultiplier_map_kappa hF (f'.entry j i))
  rw [← hEq]
  exact isNonDegenerate_comp_kappa_of_isUnital_of_isUltrastrongContinuous G hG_u hG_c

/-- Chosen multiplier direct-sum object for `xs : List A.Obj` under `F : A → B.multiplier`,
strictly equal to `F.obj x` on singletons `[x]`. -/
noncomputable def liftAdditiveHullNonDegenerateObj (B : CStarCategory.{u₂, v₂})
    (F : CStarFunctor A B.multiplier) (hB : B.HasFiniteMultiplierDirectSums) : List A.Obj → B.Obj
  | [x] => F.obj x
  | xs => (hB (xs.map F.obj)).choose

/-- Chosen multiplier direct-sum inclusions for `liftAdditiveHullNonDegenerateObj`. -/
noncomputable def liftAdditiveHullNonDegenerateInHom (B : CStarCategory.{u₂, v₂})
    (F : CStarFunctor A B.multiplier) (hB : B.HasFiniteMultiplierDirectSums) :
    ∀ (xs : List A.Obj) (i : Fin xs.length),
      B.multiplier.Hom (F.obj (xs.get i)) (liftAdditiveHullNonDegenerateObj B F hB xs)
  | [x], i =>
    castHom (congrArg F.obj (by simp [Fin.eq_zero i])) rfl (B.multiplier.idObj (F.obj x))
  | [], i => Fin.elim0 i
  | x :: y :: rest, i =>
    let xs := x :: y :: rest
    have hget : (xs.map F.obj).get (Fin.cast (List.length_map _).symm i) = F.obj (xs.get i) := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]; rfl
    castHom hget rfl ((hB (xs.map F.obj)).choose_spec.choose (Fin.cast (List.length_map _).symm i))

private lemma isMultiplierDirectSum_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    {x : Fin m → B.Obj} {y : Fin n → B.Obj} (hxy : ∀ i, y (e i) = x i) {s : B.Obj}
    {inc : ∀ j : Fin n, B.multiplier.Hom (y j) s} (hsum : B.IsMultiplierDirectSum y s inc) :
    B.IsMultiplierDirectSum x s (fun i ↦ castHom (hxy i) rfl (inc (e i))) := by
  rw [isMultiplierDirectSum_iff_fintype] at hsum ⊢
  have hiso : ∀ {u u' : B.multiplier.Obj} (hu : u = u') (k : B.multiplier.Hom u s),
      B.multiplier.IsIsometry (castHom hu rfl k) ↔ B.multiplier.IsIsometry k := by
    intro _ _ hu _; subst hu; rfl
  have hproj : ∀ {u u' : B.multiplier.Obj} (hu : u = u') (k : B.multiplier.Hom u s),
      B.multiplier.comp (castHom hu rfl k) (B.multiplier.starHom (castHom hu rfl k)) =
        B.multiplier.comp k (B.multiplier.starHom k) := by
    intro _ _ hu _; subst hu; rfl
  refine ⟨fun i ↦ (hiso _ _).mpr (hsum.1 (e i)), ?_⟩
  calc ∑ i : Fin m, B.multiplier.comp (castHom (hxy i) rfl (inc (e i)))
          (B.multiplier.starHom (castHom (hxy i) rfl (inc (e i))))
      = ∑ i : Fin m, B.multiplier.comp (inc (e i)) (B.multiplier.starHom (inc (e i))) :=
        Finset.sum_congr rfl fun i _ ↦ hproj (hxy i) (inc (e i))
    _ = B.multiplier.idObj s :=
        (e.sum_comp fun j ↦ B.multiplier.comp (inc j) (B.multiplier.starHom (inc j))).trans hsum.2

lemma liftAdditiveHullNonDegenerate_isMultiplierDirectSum (B : CStarCategory.{u₂, v₂})
    (F : CStarFunctor A B.multiplier) (hB : B.HasFiniteMultiplierDirectSums) (xs : List A.Obj) :
    B.IsMultiplierDirectSum (fun i ↦ F.obj (xs.get i)) (liftAdditiveHullNonDegenerateObj B F hB xs)
      (liftAdditiveHullNonDegenerateInHom B F hB xs) := by
  match xs with
  | [] =>
    rw [isMultiplierDirectSum_iff_fintype]
    exact ⟨fun i ↦ Fin.elim0 i, ((isMultiplierDirectSum_iff_fintype B _ _ _).mp
      (hB ([] : List B.Obj)).choose_spec.choose_spec).2⟩
  | [x] =>
    rw [isMultiplierDirectSum_iff_fintype]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [Fin.eq_zero i]
      dsimp only [liftAdditiveHullNonDegenerateInHom, liftAdditiveHullNonDegenerateObj]
      rw [castHom_rfl, B.multiplier.isIsometry_iff]
      change B.multiplier.comp (B.multiplier.starHom (B.multiplier.idObj (F.obj x)))
        (B.multiplier.idObj (F.obj x)) = B.multiplier.idObj (F.obj x)
      rw [B.multiplier.starHom_idObj, B.multiplier.idObj_comp]
    · rw [show (Finset.univ : Finset (Fin 1)) = {0} from by ext m; simp [Fin.eq_zero m],
        Finset.sum_singleton]
      dsimp only [liftAdditiveHullNonDegenerateInHom, liftAdditiveHullNonDegenerateObj]
      rw [castHom_rfl]
      change B.multiplier.comp (B.multiplier.idObj (F.obj x))
        (B.multiplier.starHom (B.multiplier.idObj (F.obj x))) = B.multiplier.idObj (F.obj x)
      rw [B.multiplier.starHom_idObj, B.multiplier.idObj_comp]
  | x :: y :: rest =>
    exact isMultiplierDirectSum_reindex
      (Fin.castOrderIso (List.length_map (f := F.obj)).symm).toEquiv
      (fun i ↦ by rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]; rfl)
      (hB ((x :: y :: rest).map F.obj)).choose_spec.choose_spec

/-- Non-degenerate universal property of `A.additiveHull`
(`\label{thm:csc-am-nondegenerate-lift}`): if `B` admits finite multiplier direct sums, then any
non-degenerate $C^*$-functor `F : A → B.multiplier` extends strictly along `A.toAdditiveHull` to a
non-degenerate $C^*$-functor `F_⊕ : A.additiveHull → B.multiplier`. -/
noncomputable def liftAdditiveHullNonDegenerate (F : CStarFunctor A B.multiplier)
    (hB : B.HasFiniteMultiplierDirectSums) : CStarFunctor A.additiveHull B.multiplier :=
  F.liftAdditiveHull (liftAdditiveHullNonDegenerateObj B F hB)
    (liftAdditiveHullNonDegenerateInHom B F hB)
    (fun xs i ↦ (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB xs).1 i)
    (fun xs _ _ hij ↦
      (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB xs).2.1 _ _ hij.symm)

/-- Explicit matrix-sum formula for `(F.liftAdditiveHullNonDegenerate hB).map f`. -/
lemma liftAdditiveHullNonDegenerate_map (F : CStarFunctor A B.multiplier)
    (hB : B.HasFiniteMultiplierDirectSums) {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    ((F.liftAdditiveHullNonDegenerate hB).map f :
        B.multiplier.Hom (liftAdditiveHullNonDegenerateObj B F hB xs)
          (liftAdditiveHullNonDegenerateObj B F hB ys)) =
      ∑ j : Fin ys.length, ∑ i : Fin xs.length,
        B.multiplier.comp (liftAdditiveHullNonDegenerateInHom B F hB ys j)
          (B.multiplier.comp (F.map (f.entry j i))
            (B.multiplier.starHom (liftAdditiveHullNonDegenerateInHom B F hB xs i))) := rfl

/-- The additive-hull lift `F.liftAdditiveHullNonDegenerate hB` is non-degenerate whenever `F` is
non-degenerate (`\label{thm:csc-am-nondegenerate-lift}`(ii)). -/
theorem liftAdditiveHullNonDegenerate_isNonDegenerate (F : CStarFunctor A B.multiplier)
    (hF : F.IsNonDegenerate) (hB : B.HasFiniteMultiplierDirectSums) :
    (F.liftAdditiveHullNonDegenerate hB).IsNonDegenerate :=
  isNonDegenerate_liftAdditiveHull_of_fixedSum F hF (liftAdditiveHullNonDegenerateObj B F hB)
    (liftAdditiveHullNonDegenerateInHom B F hB)
    (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB)

/-- `F.liftAdditiveHullNonDegenerate hB` strictly extends `F` along `A.toAdditiveHull`
(`\label{thm:csc-am-nondegenerate-lift}`(i)). -/
@[simp, grind =] theorem liftAdditiveHullNonDegenerate_comp_toAdditiveHull
    (F : CStarFunctor A B.multiplier) (hB : B.HasFiniteMultiplierDirectSums) :
    (F.liftAdditiveHullNonDegenerate hB).comp A.toAdditiveHull = F := by
  refine CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun a ↦ ?_))
  have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext m; simp [Fin.eq_zero m]
  change ∑ j : Fin 1, ∑ i : Fin 1,
      B.multiplier.comp (liftAdditiveHullNonDegenerateInHom B F hB [y] j)
        (B.multiplier.comp (F.map ((A.toAdditiveHull.map a : AdditiveHullHom A [x] [y]).entry j i))
          (B.multiplier.starHom (liftAdditiveHullNonDegenerateInHom B F hB [x] i))) = F.map a
  rw [h1, Finset.sum_singleton, Finset.sum_singleton]
  dsimp only [liftAdditiveHullNonDegenerateInHom, liftAdditiveHullNonDegenerateObj]
  rw [castHom_rfl, castHom_rfl]
  change B.multiplier.comp (B.multiplier.idObj (F.obj y))
      (B.multiplier.comp (F.map a)
        (B.multiplier.starHom (B.multiplier.idObj (F.obj x)))) = F.map a
  rw [B.multiplier.starHom_idObj, B.multiplier.idObj_comp, B.multiplier.comp_idObj]

private lemma map_eq_castHom_of_eq {C : CStarCategory.{u, v}} {D : CStarCategory.{u₂, v₂}}
    {F G : CStarFunctor C D} (h : F = G) {x y : C.Obj} (a : C.Hom x y) :
    F.map a = castHom (congrFun (congrArg CStarFunctor.obj h) x).symm
      (congrFun (congrArg CStarFunctor.obj h) y).symm (G.map a) := by
  subst h; rfl

private lemma inSingletonMultiplier_extract_entry (A : CStarCategory.{u, v}) {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) (j : Fin ys.length) (i : Fin xs.length) :
    A.additiveHull.multiplier.comp
      (A.additiveHull.multiplier.starHom (AdditiveHull.inSingletonMultiplier A ys j))
      (A.additiveHull.multiplier.comp
        ((kappa A.additiveHull).map (x := (xs : A.additiveHull.Obj))
          (y := (ys : A.additiveHull.Obj)) f)
        (AdditiveHull.inSingletonMultiplier A xs i)) =
      (kappa A.additiveHull).map (x := A.toAdditiveHull.obj (xs.get i))
        (y := A.toAdditiveHull.obj (ys.get j)) (A.toAdditiveHull.map (f.entry j i)) := by
  refine A.multiplierAdditiveHullToAdditiveHullMultiplier_isFaithful ?_
  let Ψ := A.multiplierAdditiveHullToAdditiveHullMultiplier
  let xsM : A.additiveHull.multiplier.Obj := xs
  let ysM : A.additiveHull.multiplier.Obj := ys
  let xᵢM : A.additiveHull.multiplier.Obj := [xs.get i]
  let yⱼM : A.additiveHull.multiplier.Obj := [ys.get j]
  let ιxs : A.additiveHull.multiplier.Hom xᵢM xsM := AdditiveHull.inSingletonMultiplier A xs i
  let ιys : A.additiveHull.multiplier.Hom yⱼM ysM := AdditiveHull.inSingletonMultiplier A ys j
  let kf : A.additiveHull.multiplier.Hom xsM ysM :=
    (kappa A.additiveHull).map (x := (xs : A.additiveHull.Obj)) (y := (ys : A.additiveHull.Obj)) f
  have hιy : Ψ.map ιys = AdditiveHull.inSingleton (A := A.multiplier) ys j :=
    multiplierAdditiveHullToMap_left_inv A (AdditiveHull.inSingleton (A := A.multiplier) ys j)
  have hιx : Ψ.map ιxs = AdditiveHull.inSingleton (A := A.multiplier) xs i :=
    multiplierAdditiveHullToMap_left_inv A (AdditiveHull.inSingleton (A := A.multiplier) xs i)
  have hlhs : Ψ.map (A.additiveHull.multiplier.comp (A.additiveHull.multiplier.starHom ιys)
      (A.additiveHull.multiplier.comp kf ιxs)) =
      A.multiplier.additiveHull.comp
        (A.multiplier.additiveHull.starHom (AdditiveHull.inSingleton (A := A.multiplier) ys j))
        (A.multiplier.additiveHull.comp (Ψ.map kf)
          (AdditiveHull.inSingleton (A := A.multiplier) xs i)) := by
    rw [Ψ.map_comp, Ψ.map_starHom, Ψ.map_comp, hιy, hιx]; rfl
  change Ψ.map (A.additiveHull.multiplier.comp (A.additiveHull.multiplier.starHom ιys)
    (A.additiveHull.multiplier.comp kf ιxs)) = _
  rw [hlhs]
  refine AdditiveHullHom.ext (A := A.multiplier) (xs := [xs.get i]) (ys := [ys.get j])
    (funext fun k ↦ funext fun l ↦ ?_)
  rw [Fin.eq_zero k, Fin.eq_zero l]
  change (AdditiveHullHom.comp A.multiplier
      (AdditiveHullHom.starHom A.multiplier (AdditiveHull.inSingleton (A := A.multiplier) ys j))
      (AdditiveHullHom.comp A.multiplier
        (multiplierAdditiveHullToMap A (xs := xs) (ys := ys) kf)
        (AdditiveHull.inSingleton (A := A.multiplier) xs i))).entry 0 0 =
    (multiplierAdditiveHullToMap A (xs := [xs.get i]) (ys := [ys.get j])
      ((kappa A.additiveHull).map (x := ([xs.get i] : A.additiveHull.Obj))
        (y := ([ys.get j] : A.additiveHull.Obj))
        (A.toAdditiveHull.map (f.entry j i)))).entry 0 0
  have hrhs : (multiplierAdditiveHullToMap A (xs := [xs.get i]) (ys := [ys.get j])
      ((kappa A.additiveHull).map (x := ([xs.get i] : A.additiveHull.Obj))
        (y := ([ys.get j] : A.additiveHull.Obj))
        (A.toAdditiveHull.map (f.entry j i)))).entry 0 0 = (kappa A).map (f.entry j i) := by
    rw [A.multiplierAdditiveHullTo_map_kappa_entry (xs := [xs.get i]) (ys := [ys.get j])
      (A.toAdditiveHull.map (f.entry j i)) 0 0]
    rfl
  have hιy_ne : ∀ r : Fin ys.length, r ≠ j →
      (AdditiveHull.inSingleton (A := A.multiplier) ys j).entry r 0 = 0 := fun r hrj ↦ by
    simp [AdditiveHull.inSingleton_entry, hrj.symm]; rfl
  have hιx_ne : ∀ s : Fin xs.length, s ≠ i →
      (AdditiveHull.inSingleton (A := A.multiplier) xs i).entry s 0 = 0 := fun s hsi ↦ by
    simp [AdditiveHull.inSingleton_entry, hsi.symm]; rfl
  have hin_y : (AdditiveHull.inSingleton (A := A.multiplier) ys j).entry j 0 =
      A.multiplier.idObj (ys.get j) := by
    simp only [AdditiveHull.inSingleton_entry, ↓reduceDIte]; rfl
  have hin_x : (AdditiveHull.inSingleton (A := A.multiplier) xs i).entry i 0 =
      A.multiplier.idObj (xs.get i) := by
    simp only [AdditiveHull.inSingleton_entry, ↓reduceDIte]; rfl
  rw [hrhs]
  simp only [comp_entry, starHom_entry]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hrj ↦ by
        rw [hιy_ne r hrj]; change A.multiplier.comp (A.multiplier.starHom 0) _ = 0
        rw [A.multiplier.starHom_zero, A.multiplier.zero_comp],
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun s _ hsi ↦ by
        rw [hιx_ne s hsi]; change A.multiplier.comp _ 0 = 0; rw [A.multiplier.comp_zero]]
  rw [hin_y, hin_x]
  change A.multiplier.comp (A.multiplier.starHom (A.multiplier.idObj (ys.get j)))
      (A.multiplier.comp ((multiplierAdditiveHullToMap A (xs := xs) (ys := ys) kf).entry j i)
        (A.multiplier.idObj (xs.get i))) = (kappa A).map (f.entry j i)
  rw [A.multiplier.starHom_idObj, A.multiplier.idObj_comp, A.multiplier.comp_idObj]
  exact A.multiplierAdditiveHullTo_map_kappa_entry f j i

private lemma map_inSingletonMultiplier_extract_entry
    (G : CStarFunctor A.additiveHull.multiplier B.multiplier) {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) (j : Fin ys.length) (i : Fin xs.length) :
    B.multiplier.comp
      (B.multiplier.starHom (G.map (AdditiveHull.inSingletonMultiplier A ys j)))
      (B.multiplier.comp
        (G.map ((kappa A.additiveHull).map (x := (xs : A.additiveHull.Obj))
          (y := (ys : A.additiveHull.Obj)) f))
        (G.map (AdditiveHull.inSingletonMultiplier A xs i))) =
      G.map ((kappa A.additiveHull).map (x := A.toAdditiveHull.obj (xs.get i))
        (y := A.toAdditiveHull.obj (ys.get j)) (A.toAdditiveHull.map (f.entry j i))) := by
  let xsM : A.additiveHull.multiplier.Obj := xs
  let ysM : A.additiveHull.multiplier.Obj := ys
  let xᵢM : A.additiveHull.multiplier.Obj := [xs.get i]
  let yⱼM : A.additiveHull.multiplier.Obj := [ys.get j]
  let ιxs : A.additiveHull.multiplier.Hom xᵢM xsM := AdditiveHull.inSingletonMultiplier A xs i
  let ιys : A.additiveHull.multiplier.Hom yⱼM ysM := AdditiveHull.inSingletonMultiplier A ys j
  let kf : A.additiveHull.multiplier.Hom xsM ysM :=
    (kappa A.additiveHull).map (x := (xs : A.additiveHull.Obj)) (y := (ys : A.additiveHull.Obj)) f
  change B.multiplier.comp (B.multiplier.starHom (G.map ιys))
    (B.multiplier.comp (G.map kf) (G.map ιxs)) = _
  rw [← G.map_starHom, ← G.map_comp, ← G.map_comp]
  exact congrArg G.map (inSingletonMultiplier_extract_entry A f j i)

private lemma liftAdditiveHullNonDegenerate_unique_map (F : CStarFunctor A B.multiplier)
    (H : CStarFunctor A.additiveHull B.multiplier) (hH : H.IsNonDegenerate)
    (hHF : H.comp A.toAdditiveHull = F)
    (hH_obj : ∀ x : A.Obj, H.obj (A.toAdditiveHull.obj x) = F.obj x)
    (jHom : ∀ (xs : List A.Obj) (i : Fin xs.length),
      B.multiplier.Hom (F.obj (xs.get i)) (H.obj xs))
    (hjHom : ∀ xs i, jHom xs i = castHom (hH_obj (xs.get i)) rfl
      ((H.extendMultiplier hH).map (AdditiveHull.inSingletonMultiplier A xs i)))
    (hH_iso : ∀ xs i, B.multiplier.IsIsometry (jHom xs i))
    (hH_orth : ∀ xs ⦃i j : Fin xs.length⦄, i ≠ j →
      B.multiplier.comp (B.multiplier.starHom (jHom xs j)) (jHom xs i) = 0)
    (hH_id : ∀ xs, ∑ i : Fin xs.length, B.multiplier.comp (jHom xs i)
      (B.multiplier.starHom (jHom xs i)) = B.multiplier.idObj (H.obj xs))
    {xs ys : A.additiveHull.Obj} (f : A.additiveHull.Hom xs ys) :
    H.map f = (F.liftAdditiveHull H.obj jHom hH_iso hH_orth).map f := by
  let xs' : List A.Obj := xs; let ys' : List A.Obj := ys
  let f' : AdditiveHullHom A xs' ys' := f
  change H.map f' = ∑ j : Fin ys'.length, ∑ i : Fin xs'.length,
    B.multiplier.comp (jHom ys' j) (B.multiplier.comp (F.map (f'.entry j i))
      (B.multiplier.starHom (jHom xs' i)))
  have hentry : ∀ (j : Fin ys'.length) (i : Fin xs'.length),
      B.multiplier.comp (B.multiplier.starHom (jHom ys' j))
        (B.multiplier.comp (H.map f') (jHom xs' i)) = F.map (f'.entry j i) := fun j i ↦ by
    rw [hjHom xs' i, hjHom ys' j]
    have hmap := map_inSingletonMultiplier_extract_entry (H.extendMultiplier hH) f' j i
    have hk₁ : (H.extendMultiplier hH).map ((kappa A.additiveHull).map
        (x := (xs' : A.additiveHull.Obj)) (y := (ys' : A.additiveHull.Obj)) f') = H.map f' :=
      H.extendMultiplier_map_kappa hH f'
    have hk₂ : (H.extendMultiplier hH).map ((kappa A.additiveHull).map
        (x := A.toAdditiveHull.obj (xs'.get i)) (y := A.toAdditiveHull.obj (ys'.get j))
        (A.toAdditiveHull.map (f'.entry j i))) =
        castHom (hH_obj (xs'.get i)).symm (hH_obj (ys'.get j)).symm (F.map (f'.entry j i)) :=
      (H.extendMultiplier_map_kappa hH (A.toAdditiveHull.map (f'.entry j i))).trans
        (map_eq_castHom_of_eq hHF (f'.entry j i))
    have hmap' : B.multiplier.comp (B.multiplier.starHom
          ((H.extendMultiplier hH).map (AdditiveHull.inSingletonMultiplier A ys' j)))
          (B.multiplier.comp (H.map f')
            ((H.extendMultiplier hH).map (AdditiveHull.inSingletonMultiplier A xs' i))) =
        castHom (hH_obj (xs'.get i)).symm (hH_obj (ys'.get j)).symm (F.map (f'.entry j i)) := by
      rw [← hk₁, ← hk₂]; exact hmap
    have hcast_eq : ∀ {u₁ u₂ v₁ v₂ w₁ w₂ : B.multiplier.Obj} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (a : B.multiplier.Hom v₁ w₂) (b : B.multiplier.Hom w₁ w₂) (c : B.multiplier.Hom u₁ w₁)
        (d : B.multiplier.Hom u₂ v₂),
        B.multiplier.comp (B.multiplier.starHom a) (B.multiplier.comp b c) =
          castHom hu.symm hv.symm d →
        B.multiplier.comp (B.multiplier.starHom (castHom hv rfl a))
          (B.multiplier.comp b (castHom hu rfl c)) = d := by
      intro _ _ _ _ _ _ hu hv _ _ _ _ h; subst hu hv; exact h
    exact hcast_eq (hH_obj (xs'.get i)) (hH_obj (ys'.get j)) _ _ _ _ hmap'
  calc H.map f'
      = B.multiplier.comp (B.multiplier.idObj (H.obj ys'))
          (B.multiplier.comp (H.map f') (B.multiplier.idObj (H.obj xs'))) := by
        rw [B.multiplier.comp_idObj, B.multiplier.idObj_comp]
    _ = B.multiplier.comp
          (∑ j : Fin ys'.length, B.multiplier.comp (jHom ys' j)
            (B.multiplier.starHom (jHom ys' j)))
          (B.multiplier.comp (H.map f')
            (∑ i : Fin xs'.length, B.multiplier.comp (jHom xs' i)
              (B.multiplier.starHom (jHom xs' i)))) := by
        rw [hH_id ys', hH_id xs']
    _ = ∑ j : Fin ys'.length, ∑ i : Fin xs'.length,
          B.multiplier.comp (jHom ys' j) (B.multiplier.comp (F.map (f'.entry j i))
            (B.multiplier.starHom (jHom xs' i))) := by
        rw [CStarCategory.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [CStarCategory.comp_sum, CStarCategory.comp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gentry_assoc (jHom ys' j) (H.map f') (jHom xs' i), hentry j i]
where
  gentry_assoc {u v w z : B.multiplier.Obj} (p : B.multiplier.Hom v z) (q : B.multiplier.Hom w z)
      (r : B.multiplier.Hom u w) :
      B.multiplier.comp (B.multiplier.comp p (B.multiplier.starHom p))
        (B.multiplier.comp q (B.multiplier.comp r (B.multiplier.starHom r))) =
      B.multiplier.comp p
        (B.multiplier.comp (B.multiplier.comp (B.multiplier.starHom p) (B.multiplier.comp q r))
          (B.multiplier.starHom r)) := by
    simp only [MultiplierHom.comp_assoc]

private lemma liftAdditiveHull_exists_iso_of_map_eq (F : CStarFunctor A B.multiplier)
    (sum₁ : List A.Obj → B.multiplier.Obj)
    (in₁ : ∀ (xs : List A.Obj) (i : Fin xs.length), B.multiplier.Hom (F.obj (xs.get i)) (sum₁ xs))
    (h₁_iso : ∀ xs i, B.multiplier.IsIsometry (in₁ xs i))
    (h₁_id : ∀ xs, ∑ i : Fin xs.length, B.multiplier.comp (in₁ xs i)
      (B.multiplier.starHom (in₁ xs i)) = B.multiplier.idObj (sum₁ xs))
    (h₁_orth : ∀ xs ⦃i j : Fin xs.length⦄, i ≠ j →
      B.multiplier.comp (B.multiplier.starHom (in₁ xs j)) (in₁ xs i) = 0)
    (H : CStarFunctor A.additiveHull B.multiplier)
    (jHom : ∀ (xs : List A.Obj) (i : Fin xs.length),
      B.multiplier.Hom (F.obj (xs.get i)) (H.obj xs))
    (hH_iso : ∀ xs i, B.multiplier.IsIsometry (jHom xs i))
    (hH_id : ∀ xs, ∑ i : Fin xs.length, B.multiplier.comp (jHom xs i)
      (B.multiplier.starHom (jHom xs i)) = B.multiplier.idObj (H.obj xs))
    (hH_orth : ∀ xs ⦃i j : Fin xs.length⦄, i ≠ j →
      B.multiplier.comp (B.multiplier.starHom (jHom xs j)) (jHom xs i) = 0)
    (hH_map : ∀ {xs ys : A.additiveHull.Obj} (f : A.additiveHull.Hom xs ys),
      H.map f = (F.liftAdditiveHull H.obj jHom hH_iso hH_orth).map f) :
    ∃ u : ∀ xs : A.additiveHull.Obj,
        B.multiplier.UnitaryIso ((F.liftAdditiveHull sum₁ in₁ h₁_iso h₁_orth).obj xs) (H.obj xs),
      ∀ {xs ys : A.additiveHull.Obj} (f : A.additiveHull.Hom xs ys),
        B.multiplier.comp (u ys).hom ((F.liftAdditiveHull sum₁ in₁ h₁_iso h₁_orth).map f) =
          B.multiplier.comp (H.map f) (u xs).hom := by
  refine ⟨fun xs ↦ F.liftAdditiveHullChangeSumIso sum₁ in₁ H.obj jHom h₁_iso h₁_id hH_iso hH_id xs,
    fun {xs ys} f ↦ ?_⟩
  rw [hH_map f]
  exact F.liftAdditiveHull_changeSum_naturality sum₁ in₁ H.obj jHom
    (h_iso₁ := h₁_iso) (h_id₁ := h₁_id) (h_iso₂ := hH_iso) (h_id₂ := hH_id)
    (h_orth₁ := h₁_orth) (h_orth₂ := hH_orth) f

private noncomputable def uniqueJHom (F : CStarFunctor A B.multiplier)
    (H : CStarFunctor A.additiveHull B.multiplier) (hH : H.IsNonDegenerate)
    (hHF : H.comp A.toAdditiveHull = F) (xs : List A.Obj) (i : Fin xs.length) :
    B.multiplier.Hom (F.obj (xs.get i)) (H.obj xs) :=
  castHom (congrFun (congrArg CStarFunctor.obj hHF) (xs.get i)) rfl
    ((H.extendMultiplier hH).map (AdditiveHull.inSingletonMultiplier A xs i))

private lemma uniqueJHom_isMultiplierDirectSum (F : CStarFunctor A B.multiplier)
    (H : CStarFunctor A.additiveHull B.multiplier) (hH : H.IsNonDegenerate)
    (hHF : H.comp A.toAdditiveHull = F) (xs : List A.Obj) :
    B.IsMultiplierDirectSum (fun i ↦ F.obj (xs.get i)) (H.obj xs)
      (uniqueJHom F H hH hHF xs) := by
  have hsum := H.preserves_isMultiplierDirectSum hH
    (AdditiveHull.isMultiplierDirectSum_inSingleton A xs)
  have hsum1 := hsum.1
  have hsum2 := ((isMultiplierDirectSum_iff_fintype B _ _ _).mp hsum).2
  have hiso : ∀ {u u' : B.multiplier.Obj} (hu : u = u') (k : B.multiplier.Hom u (H.obj xs)),
      B.multiplier.IsIsometry (castHom hu rfl k) ↔ B.multiplier.IsIsometry k := by
    intro _ _ hu _; subst hu; rfl
  have hproj : ∀ {u u' : B.multiplier.Obj} (hu : u = u') (k : B.multiplier.Hom u (H.obj xs)),
      B.multiplier.comp (castHom hu rfl k) (B.multiplier.starHom (castHom hu rfl k)) =
        B.multiplier.comp k (B.multiplier.starHom k) := by
    intro _ _ hu _; subst hu; rfl
  exact (isMultiplierDirectSum_iff_fintype B _ _ _).mpr
    ⟨fun i ↦ (hiso _ _).mpr (hsum1 i), (Finset.sum_congr rfl fun i _ ↦ hproj _ _).trans hsum2⟩

/-- Uniqueness up to canonical unitary natural isomorphism for non-degenerate extensions along
`A.toAdditiveHull` (`\label{thm:csc-am-nondegenerate-lift}`(iii)). -/
theorem liftAdditiveHullNonDegenerate_unique_iso (F : CStarFunctor A B.multiplier)
    (hB : B.HasFiniteMultiplierDirectSums) (H : CStarFunctor A.additiveHull B.multiplier)
    (hH : H.IsNonDegenerate) (hHF : H.comp A.toAdditiveHull = F) :
    ∃ u : ∀ xs : A.additiveHull.Obj,
        B.multiplier.UnitaryIso ((F.liftAdditiveHullNonDegenerate hB).obj xs) (H.obj xs),
      ∀ {xs ys : A.additiveHull.Obj} (f : A.additiveHull.Hom xs ys),
        B.multiplier.comp (u ys).hom ((F.liftAdditiveHullNonDegenerate hB).map f) =
          B.multiplier.comp (H.map f) (u xs).hom :=
  liftAdditiveHull_exists_iso_of_map_eq F
    (liftAdditiveHullNonDegenerateObj B F hB) (liftAdditiveHullNonDegenerateInHom B F hB)
    (fun xs i ↦ (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB xs).1 i)
    (fun xs ↦ ((isMultiplierDirectSum_iff_fintype B _ _ _).mp
      (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB xs)).2)
    (fun xs _ _ hij ↦
      (liftAdditiveHullNonDegenerate_isMultiplierDirectSum B F hB xs).2.1 _ _ hij.symm)
    H (uniqueJHom F H hH hHF)
    (fun xs i ↦ (uniqueJHom_isMultiplierDirectSum F H hH hHF xs).1 i)
    (fun xs ↦ ((isMultiplierDirectSum_iff_fintype B _ _ _).mp
      (uniqueJHom_isMultiplierDirectSum F H hH hHF xs)).2)
    (fun xs _ _ hij ↦ (uniqueJHom_isMultiplierDirectSum F H hH hHF xs).2.1 _ _ hij.symm)
    (fun f ↦ liftAdditiveHullNonDegenerate_unique_map F H hH hHF
      (fun x ↦ congrFun (congrArg CStarFunctor.obj hHF) x) (uniqueJHom F H hH hHF)
      (fun _ _ ↦ rfl)
      (fun xs i ↦ (uniqueJHom_isMultiplierDirectSum F H hH hHF xs).1 i)
      (fun xs _ _ hij ↦ (uniqueJHom_isMultiplierDirectSum F H hH hHF xs).2.1 _ _ hij.symm)
      (fun xs ↦ ((isMultiplierDirectSum_iff_fintype B _ _ _).mp
        (uniqueJHom_isMultiplierDirectSum F H hH hHF xs)).2) f)

end LiftAdditiveHullNonDegenerate

end CStarFunctor

namespace CStarCategory

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ZeroAtInfty

/-- Positive `[Nontrivial]` non-vacuity witness: `(ofCStarAlgebra ℂ).additiveHull` has nontrivial
`2 × 2` matrix endomorphism algebra and admits all finite multiplier direct sums. -/
theorem hasFiniteMultiplierDirectSums_additiveHull_complex :
    let C := ofCStarAlgebra.{0, 0} ℂ
    let xs : List C.Obj := [PUnit.unit, PUnit.unit]
    Nontrivial (C.additiveHull.Hom xs xs) ∧ C.additiveHull.HasFiniteMultiplierDirectSums :=
  ⟨isDirectSum_inSingleton_complex_witness.1, hasFiniteMultiplierDirectSums_additiveHull _⟩

/-- Negative `[Nontrivial]` non-vacuity witness: `ofCStarAlgebra ℂ` has a nontrivial endomorphism
algebra yet fails `HasFiniteMultiplierDirectSums`. -/
theorem not_hasFiniteMultiplierDirectSums_ofCStarAlgebra_complex :
    let C := ofCStarAlgebra.{0, 0} ℂ
    Nontrivial (C.Hom PUnit.unit PUnit.unit) ∧ ¬ C.HasFiniteMultiplierDirectSums := by
  intro C
  refine ⟨inferInstanceAs (Nontrivial ℂ), fun h ↦ ?_⟩
  rw [hasFiniteMultiplierDirectSums_iff_multiplier] at h
  let u : C.multiplier.Obj := PUnit.unit
  obtain ⟨w, inc, hiso, hsum⟩ := h [u, u]
  let G := C.multiplierEquivOfHasIdentities.inverse
  let f : Fin 2 → ℂ := fun i ↦ G.map (inc i)
  have hf_iso : ∀ i : Fin 2, star (f i) * f i = 1 := fun i ↦ by
    have hi := congrArg G.map (hiso i)
    have h1 := G.map_comp (C.multiplier.starHom (inc i)) (inc i)
    have h2 := G.map_starHom (inc i)
    have h3 := C.multiplierEquivOfHasIdentities.isUnital_inverse ([u, u].get i)
    rw [h1, h2, h3] at hi; exact hi
  have hf_sum : ∑ i : Fin 2, f i * star (f i) = 1 := by
    have hs := congrArg G.map hsum
    have h1 := G.map_sum Finset.univ (fun i : Fin [u, u].length ↦
      C.multiplier.comp (inc i) (C.multiplier.starHom (inc i)))
    have h2 := C.multiplierEquivOfHasIdentities.isUnital_inverse w
    rw [h1, h2] at hs
    simp only [G.map_comp, G.map_starHom] at hs
    exact hs
  rw [Fin.sum_univ_two, mul_comm (f 0), hf_iso 0, mul_comm (f 1), hf_iso 1] at hf_sum
  norm_num at hf_sum

/-- Non-unital `[Nontrivial]` positive witness: `(ofCStarAlgebra C₀(ℕ, ℂ)).additiveHull` is
non-unital with nontrivial `2 × 2` endomorphism space yet admits all finite multiplier direct
sums. -/
theorem hasFiniteMultiplierDirectSums_additiveHull_zeroAtInfty_nat :
    let A₀ := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    let xs : List A₀.Obj := [PUnit.unit, PUnit.unit]
    ¬ A₀.additiveHull.IsUnital ∧ Nontrivial (A₀.additiveHull.Hom xs xs) ∧
      A₀.additiveHull.HasFiniteMultiplierDirectSums :=
  ⟨not_isUnital_additiveHull_zeroAtInfty_nat.2, not_isUnital_additiveHull_zeroAtInfty_nat.1,
    hasFiniteMultiplierDirectSums_additiveHull _⟩

end Witnesses

end CStarCategory
