/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathDiagMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTopCoeff
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Wreath Cochain Equivalences, Diagonal Cocycles, and Exact Base/Diagonal Pullbacks

Computes the cochain complexes and induced cohomology maps of the wreath-product resolution
`W_• ⊗ B_•(H)^{⊗ p}` (`wreathResolution k H p`) and the tensor-bar resolution `B_•(H)^{⊗ p}`:

1. Explicit cochain equivalences `tensorBarCochainEquiv` and `wreathCochainEquiv` together with
   their differentials (`tensorBarCochainDiff`, `wreathCochainDiffH`, `wreathCochainDiffV`) and the
   Koszul Leibniz rule on pure tensor cochains `tensorBarPureCochain`.
2. For every prime `p`, the `C_p`-invariant diagonal tensor cocycles `diagTensorCocycle H hp r₀ q c`
   in `Z^{r₀ + p * q}(W_• ⊗ B_•(H)^{⊗ p}; ZMod p)` and their exact pullbacks along `baseToWreath`
   (vanishing for `r₀ ≥ 1`) and `diagToWreath` (vanishing in Künneth slots `n > r₀ + (p - 1) * q`,
   and equaling `cubeDiagTopCoeff hp q • [c]` at the top slot `n = r₀ + (p - 1) * q`).

## References

* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Ann. of Math. (2) **94**
  (1971), 549–572.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeChains
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathSimplexBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathDiagMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTopCoeff

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap

/-! ### Section 1: Tensor-Bar and Wreath Cochain Equivalences -/

section CochainEquivs

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ)

/-- Cochain equivalence identifying `Hom_{k[H^p]}(B_d(H)^{⊗ p}, k)` with `TensorBarIdx H p d → k`
(`\label{def:sct-wcm-cochain}`). -/
@[expose] def tensorBarCochainEquiv (d : ℕ) :
    (((tensorBarResolution k H p).complex.linearYonedaObj k
        (Rep.trivial k (Fin p → H) k)).X d : Type) ≃ₗ[k] (TensorBarIdx H p d → k) where
  toFun f x := f.hom (Finsupp.single x (MonoidAlgebra.single 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) φ
  left_inv f := by
    let f' : free k (Fin p → H) (TensorBarIdx H p d) ⟶ Rep.trivial k (Fin p → H) k := f
    change freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) _ = f'
    exact free_ext _ _ _ _ _ fun x ↦ by simp [Rep.freeLift, f']; rfl
  right_inv φ := funext fun x ↦ by
    change (freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) φ).hom _ = _
    simp [Rep.freeLift]

/-- Explicit cochain differential on `TensorBarIdx H p d → k` (`\label{def:sct-wcm-cochain}`). -/
@[expose] def tensorBarCochainDiff (d : ℕ) :
    (TensorBarIdx H p d → k) →ₗ[k] (TensorBarIdx H p (d + 1) → k) where
  toFun f x :=
    ∑ i : Fin p,
      if h : 0 < x.deg i then
        let n := x.deg i - 1
        have hn : x.deg i = n + 1 := by omega
        let xi : Fin (n + 1) → H := x.tuple i ∘ Fin.cast hn.symm
        (zSign (degPrefix x.deg i) : k) *
          (f (updateBarIdx x i hn (fun j ↦ xi j.succ)) +
            ∑ j : Fin (n + 1),
              (-1 : k) ^ (j.val + 1) * f (updateBarIdx x i hn (j.contractNth (· * ·) xi)))
      else 0
  map_add' f₁ f₂ := by
    funext x; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp only [mul_add, Finset.sum_add_distrib]; ring
    · simp
  map_smul' c f := by
    funext x; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [mul_left_comm c]
      refine congrArg (_ * ·) ?_
      rw [mul_add, Finset.mul_sum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    · rw [mul_zero]

theorem tensorBarCochainEquiv_d (d : ℕ)
    (f : ((tensorBarResolution k H p).complex.linearYonedaObj k
      (Rep.trivial k (Fin p → H) k)).X d) :
    tensorBarCochainEquiv k H p (d + 1)
        (((tensorBarResolution k H p).complex.linearYonedaObj k
          (Rep.trivial k (Fin p → H) k)).d d (d + 1) f) =
      tensorBarCochainDiff k H p d (tensorBarCochainEquiv k H p d f) := by
  let f' : free k (Fin p → H) (TensorBarIdx H p d) ⟶ Rep.trivial k (Fin p → H) k := f
  funext x
  have hd_eq : (tensorBarResolution k H p).complex.d (d + 1) d = tensorBarDiff k H p d :=
    tensorBarResolution_complex_d k H p d
  have h0 : tensorBarCochainEquiv k H p (d + 1)
      (((tensorBarResolution k H p).complex.linearYonedaObj k
        (Rep.trivial k (Fin p → H) k)).d d (d + 1) f) x =
      f'.hom ((tensorBarDiff k H p d).hom (Finsupp.single x (MonoidAlgebra.single 1 1))) :=
    congrArg (fun (φ : free k (Fin p → H) (TensorBarIdx H p (d + 1)) ⟶
      free k (Fin p → H) (TensorBarIdx H p d)) ↦
        f'.hom (φ.hom (Finsupp.single x (MonoidAlgebra.single 1 1)))) hd_eq
  rw [h0, tensorBarDiff_single, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [tensorBarCochainDiff, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [map_smul, map_add, map_sum, smul_eq_mul]
    congr 1
    rw [trivial_hom_single_mul_gen, maAugGen_single, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trivial_hom_single_mul_gen, maAugGen_single]; rfl
  · exact map_zero f'.hom

theorem tensorBarCochainDiff_apply (d : ℕ) (f : TensorBarIdx H p d → k)
    (x : TensorBarIdx H p (d + 1)) :
    tensorBarCochainDiff k H p d f x =
      ∑ i : Fin p,
        if h : 0 < x.deg i then
          let n := x.deg i - 1
          have hn : x.deg i = n + 1 := (Nat.sub_add_cancel h).symm
          let xi : Fin (n + 1) → H := x.tuple i ∘ Fin.cast hn.symm
          (zSign (degPrefix x.deg i) : k) *
            (f (updateBarIdx x i hn (fun j ↦ xi j.succ)) +
              ∑ j : Fin (n + 1),
                (-1 : k) ^ (j.val + 1) * f (updateBarIdx x i hn (j.contractNth (· * ·) xi)))
        else 0 := rfl

/-- Pure tensor cochain `φ_0 ⊗ ⋯ ⊗ φ_{p-1}` supported at multidegree `a : Fin p → ℕ`
(`\label{def:sct-wcm-pure}`). -/
@[expose] def tensorBarPureCochain {d : ℕ} (a : Fin p → ℕ)
    (φ : ∀ i : Fin p, (Fin (a i) → H) → k) : TensorBarIdx H p d → k :=
  fun x ↦
    if h : x.deg = a then
      ∏ i : Fin p, φ i (x.tuple i ∘ Fin.cast (congrFun h i).symm)
    else 0

omit [Group H] in
@[simp] theorem tensorBarPureCochain_apply {d : ℕ} (a : Fin p → ℕ)
    (φ : ∀ i : Fin p, (Fin (a i) → H) → k) (x : TensorBarIdx H p d) :
    tensorBarPureCochain k H p a φ x =
      if h : x.deg = a then ∏ i : Fin p, φ i (x.tuple i ∘ Fin.cast (congrFun h i).symm)
      else 0 := rfl

/-- **Koszul Leibniz Rule** for `tensorBarCochainDiff` on pure tensor cochains
(`\label{thm:sct-wcm-leibniz}`). -/
theorem tensorBarCochainDiff_pureCochain {d : ℕ} (a : Fin p → ℕ)
    (φ : ∀ i : Fin p, (Fin (a i) → H) → k) :
    tensorBarCochainDiff k H p d (tensorBarPureCochain k H p a φ) =
      ∑ i : Fin p,
        (zSign (degPrefix a i) : k) •
          tensorBarPureCochain k H p (Function.update a i (a i + 1))
            (fun j ↦
              if hji : j = i then
                fun u ↦ inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i)
                  (u ∘ Fin.cast (by subst hji; simp))
              else
                fun u ↦ φ j (u ∘ Fin.cast (by simp [hji]))) := by
  funext x
  rw [Finset.sum_apply]
  dsimp only [tensorBarCochainDiff, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hdeg : x.deg = Function.update a i (a i + 1)
  · have hpos : 0 < x.deg i := by rw [hdeg, Function.update_self]; omega
    have hxi_deg : x.deg i = a i + 1 := by rw [hdeg, Function.update_self]
    have hpre : degPrefix x.deg i = degPrefix a i := by
      rw [hdeg]; exact degPrefix_update_of_le a le_rfl (a i + 1)
    rw [dite_eq_left_of_eq_true (eq_true hpos), hpre]
    dsimp only [tensorBarPureCochain]
    rw [dite_eq_left_of_eq_true (eq_true hdeg)]
    congr 1
    let rest := ∏ j : Fin p,
      if hji : j = i then (1 : k)
      else φ j (x.tuple j ∘ Fin.cast (by rw [hdeg, Function.update_of_ne hji] : a j = x.deg j))
    have hupd_eq : ∀ (hn : x.deg i = (x.deg i - 1) + 1) (u : Fin (x.deg i - 1) → H),
        (updateBarIdx x i hn u).deg = a := by
      intro hn u; funext j
      simp only [updateBarIdx_deg]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, hxi_deg]; omega
      · rw [Function.update_of_ne hji, hdeg, Function.update_of_ne hji]
    have heval_upd : ∀ (hn : x.deg i = (x.deg i - 1) + 1) (u : Fin (x.deg i - 1) → H),
        (if h : (updateBarIdx x i hn u).deg = a then
            ∏ j : Fin p, φ j ((updateBarIdx x i hn u).tuple j ∘ Fin.cast (congrFun h j).symm)
          else 0) =
          φ i (u ∘ Fin.cast (by rw [hxi_deg]; omega : a i = x.deg i - 1)) * rest := by
      intro hn u
      rw [dite_eq_left_of_eq_true (eq_true (hupd_eq hn u)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest_eq : rest = ∏ j ∈ Finset.univ.erase i,
          φ j ((updateBarIdx x i hn u).tuple j ∘ Fin.cast (congrFun (hupd_eq hn u) j).symm) := by
        dsimp only [rest]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), dite_eq_left_of_eq_true (eq_true rfl),
          one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rw [dite_eq_right_of_eq_false (eq_false hji)]
        congr 1; funext l
        simp only [updateBarIdx_tuple_of_ne _ _ _ _ hji, Function.comp_apply]
        exact congrArg (x.tuple j) (Fin.ext rfl)
      rw [hrest_eq]; congr 1; congr 1; funext l
      simp only [updateBarIdx_tuple_self, Function.comp_apply]
      exact congrArg u (Fin.ext rfl)
    have hrhs_prod : (∏ j : Fin p,
        (if hji : j = i then
            fun u ↦ inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i)
              (u ∘ Fin.cast (by subst hji; simp))
          else
            fun u ↦ φ j (u ∘ Fin.cast (by simp [hji])))
          (x.tuple j ∘ Fin.cast (congrFun hdeg j).symm)) =
        inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i)
          (x.tuple i ∘ Fin.cast hxi_deg.symm) * rest := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest_eq : rest = ∏ j ∈ Finset.univ.erase i,
          (if hji : j = i then
              fun u ↦ inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i)
                (u ∘ Fin.cast (by subst hji; simp))
            else
              fun u ↦ φ j (u ∘ Fin.cast (by simp [hji])))
            (x.tuple j ∘ Fin.cast (congrFun hdeg j).symm) := by
        dsimp only [rest]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), dite_eq_left_of_eq_true (eq_true rfl),
          one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [hji, ↓reduceDIte]
        exact congrArg (φ j) (funext fun l ↦ congrArg (x.tuple j) (Fin.ext rfl))
      rw [hrest_eq]; congr 1
      simp only [↓reduceDIte]
      exact congrArg (inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i))
        (funext fun l ↦ congrArg (x.tuple i) (Fin.ext rfl))
    rw [hrhs_prod]
    have hn : x.deg i = (x.deg i - 1) + 1 := by omega
    rw [heval_upd hn, Finset.sum_congr rfl fun j _ ↦
      congrArg ((-1 : k) ^ (j.val + 1) * ·) (heval_upd hn _)]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← add_mul]
    congr 1
    rw [inhomogeneousCochains.d_hom_apply]
    simp only [Representation.trivial_apply, smul_eq_mul]
    have hhead : (fun j : Fin (x.deg i - 1) ↦ (x.tuple i ∘ Fin.cast hn.symm) j.succ) ∘
          Fin.cast (by rw [hxi_deg]; omega : a i = x.deg i - 1) =
        fun j : Fin (a i) ↦ (x.tuple i ∘ Fin.cast hxi_deg.symm) j.succ := by
      funext l; exact congrArg (x.tuple i) (Fin.ext (by simp))
    rw [hhead]; congr 1
    have hlen : x.deg i - 1 + 1 = a i + 1 := by omega
    refine Finset.sum_nbij' (Fin.cast hlen) (Fin.cast hlen.symm)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ by ext; simp) (fun _ _ ↦ by ext; simp) (fun j _ ↦ ?_)
    refine congrArg ((-1 : k) ^ (j.val + 1) * ·) (congrArg (φ i) (funext fun l ↦ ?_))
    simp only [Function.comp_apply]
    rcases lt_trichotomy l.val j.val with h1 | h2 | h3
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h1]),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h1])]
      exact congrArg (x.tuple i) (Fin.ext (by simp))
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h2]),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h2])]
      exact congrArg₂ (· * ·)
        (congrArg (x.tuple i) (Fin.ext (by simp)))
        (congrArg (x.tuple i) (Fin.ext (by simp)))
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h3]),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h3])]
      exact congrArg (x.tuple i) (Fin.ext (by simp))
  · dsimp only [tensorBarPureCochain]
    rw [dite_eq_right_of_eq_false (eq_false hdeg), mul_zero]
    by_cases hpos : 0 < x.deg i
    · rw [dite_eq_left_of_eq_true (eq_true hpos)]
      have hne_upd : ∀ (hn : x.deg i = (x.deg i - 1) + 1) (u : Fin (x.deg i - 1) → H),
          (updateBarIdx x i hn u).deg ≠ a := by
        intro hn u heq; apply hdeg; funext j
        by_cases hji : j = i
        · subst hji; have hj := congrFun heq j
          simp only [updateBarIdx_deg, Function.update_self] at hj
          rw [Function.update_self]; omega
        · have hj := congrFun heq j
          simp only [updateBarIdx_deg, Function.update_of_ne hji] at hj
          rw [Function.update_of_ne hji, hj]
      rw [dite_eq_right_of_eq_false (eq_false (hne_upd _ _)), zero_add,
        Finset.sum_eq_zero fun j _ ↦ by
          rw [dite_eq_right_of_eq_false (eq_false (hne_upd _ _)), mul_zero],
        mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hpos)]

theorem tensorBarCochainDiff_pureCochain_of_cocycle {d : ℕ} (a : Fin p → ℕ)
    (φ : ∀ i : Fin p, (Fin (a i) → H) → k)
    (hcoc : ∀ i : Fin p, inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i) = 0) :
    tensorBarCochainDiff k H p d (tensorBarPureCochain k H p a φ) = 0 := by
  rw [tensorBarCochainDiff_pureCochain]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  funext x; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  dsimp only [tensorBarPureCochain]
  split_ifs with hdeg
  · have hzero : (∏ j : Fin p,
        (if hji : j = i then
            fun u ↦ inhomogeneousCochains.d (Rep.trivial k H k) (a i) (φ i)
              (u ∘ Fin.cast (by subst hji; simp))
          else
            fun u ↦ φ j (u ∘ Fin.cast (by simp [hji])))
          (x.tuple j ∘ Fin.cast (congrFun hdeg j).symm)) = 0 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), dite_eq_left_of_eq_true (eq_true rfl),
        hcoc i]
      change (0 : (Fin (a i + 1) → H) → k) _ * _ = 0
      rw [Pi.zero_apply, zero_mul]
    rw [hzero, mul_zero]
  · rw [mul_zero]

section WreathCochain

variable [NeZero p]

/-- Cochain equivalence identifying `Hom_{k[H ≀ C_p]}((W_• ⊗ B_•(H)^{⊗ p})_d, k)` with tuples
`∀ r : Fin (d + 1), TensorBarIdx H p (d - r) → k` (`\label{def:sct-wcm-wreath-cochain}`). -/
@[expose] def wreathCochainEquiv (d : ℕ) :
    (((wreathResolution k H p).complex.linearYonedaObj k
        (Rep.trivial k (WreathCyc H p) k)).X d : Type) ≃ₗ[k]
      (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) where
  toFun f r x := f.hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := freeLift k (WreathCyc H p) (Rep.trivial k (WreathCyc H p) k) fun ⟨r, x⟩ ↦ φ r x
  left_inv f := by
    let f' : free k (WreathCyc H p) (WreathIdx H p d) ⟶ Rep.trivial k (WreathCyc H p) k := f
    change freeLift k (WreathCyc H p) (Rep.trivial k (WreathCyc H p) k) _ = f'
    exact free_ext _ _ _ _ _ fun ⟨r, x⟩ ↦ by simp [Rep.freeLift, f']; rfl
  right_inv φ := funext fun r ↦ funext fun x ↦ by
    change (freeLift k (WreathCyc H p) (Rep.trivial k (WreathCyc H p) k) _).hom _ = _
    simp [Rep.freeLift]

/-- Horizontal cochain differential `d_H` on `wreathCochainEquiv` coordinates
(`\label{def:sct-wcm-wreath-cochain}`). -/
@[expose] def wreathCochainDiffH (d : ℕ) :
    (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) →ₗ[k]
      (∀ s : Fin (d + 2), TensorBarIdx H p (d + 1 - s.val) → k) where
  toFun f s x :=
    Fin.cases (motive := fun s : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - s.val) → k)
      (fun _ ↦ 0)
      (fun r x' ↦
        let y : TensorBarIdx H p (d - r.val) :=
          ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub_succ_eq_sub d r.val), x'.tuple⟩
        if Odd (r.val + 1) then
          (cycActSign (cycGen p)⁻¹ y.deg : k) * f r (cycActBar (cycGen p)⁻¹ y) - f r y
        else
          ∑ c : Cyc p, (cycActSign c⁻¹ y.deg : k) * f r (cycActBar c⁻¹ y)) s x
  map_add' f₁ f₂ := by
    funext s x; revert x
    refine Fin.cases ?_ ?_ s
    · intro _; simp only [Pi.add_apply, Fin.cases_zero, add_zero]
    · intro r x'
      simp only [Fin.cases_succ, Pi.add_apply]
      split_ifs
      · ring
      · simp only [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext s x; revert x
    refine Fin.cases ?_ ?_ s
    · intro _; simp only [Pi.smul_apply, RingHom.id_apply, Fin.cases_zero, smul_zero]
    · intro r x'
      simp only [Fin.cases_succ, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs
      · ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vertical cochain differential `d_V` on `wreathCochainEquiv` coordinates
(`\label{def:sct-wcm-wreath-cochain}`). -/
@[expose] def wreathCochainDiffV (d : ℕ) :
    (∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k) →ₗ[k]
      (∀ s : Fin (d + 2), TensorBarIdx H p (d + 1 - s.val) → k) where
  toFun f s x :=
    Fin.lastCases (motive := fun s : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - s.val) → k)
      (fun _ ↦ 0)
      (fun r x' ↦
        let x'' : TensorBarIdx H p (d - r.val + 1) :=
          ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r.2)), x'.tuple⟩
        (-1 : k) ^ r.val * tensorBarCochainDiff k H p (d - r.val) (f r) x'') s x
  map_add' f₁ f₂ := by
    funext s x; revert x
    refine Fin.lastCases ?_ ?_ s
    · intro _; simp only [Pi.add_apply, Fin.lastCases_last, add_zero]
    · intro r x'
      simp only [Fin.lastCases_castSucc, Pi.add_apply, map_add, mul_add]
  map_smul' a f := by
    funext s x; revert x
    refine Fin.lastCases ?_ ?_ s
    · intro _; simp only [Pi.smul_apply, RingHom.id_apply, Fin.lastCases_last, smul_zero]
    · intro r x'
      simp only [Fin.lastCases_castSucc, Pi.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul]
      ring

omit [Group H] in
theorem wreathCochainDiffH_apply (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k)
    (s : Fin (d + 2)) (x : TensorBarIdx H p (d + 1 - s.val)) :
    wreathCochainDiffH k H p d f s x =
      Fin.cases (motive := fun s : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - s.val) → k)
        (fun _ ↦ 0)
        (fun r x' ↦
          let y : TensorBarIdx H p (d - r.val) :=
            ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub_succ_eq_sub d r.val), x'.tuple⟩
          if Odd (r.val + 1) then
            (cycActSign (cycGen p)⁻¹ y.deg : k) * f r (cycActBar (cycGen p)⁻¹ y) - f r y
          else
            ∑ c : Cyc p, (cycActSign c⁻¹ y.deg : k) * f r (cycActBar c⁻¹ y)) s x := rfl

omit [NeZero p] in
theorem wreathCochainDiffV_apply (d : ℕ)
    (f : ∀ r : Fin (d + 1), TensorBarIdx H p (d - r.val) → k)
    (s : Fin (d + 2)) (x : TensorBarIdx H p (d + 1 - s.val)) :
    wreathCochainDiffV k H p d f s x =
      Fin.lastCases (motive := fun s : Fin (d + 2) ↦ TensorBarIdx H p (d + 1 - s.val) → k)
        (fun _ ↦ 0)
        (fun r x' ↦
          let x'' : TensorBarIdx H p (d - r.val + 1) :=
            ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r.2)), x'.tuple⟩
          (-1 : k) ^ r.val * tensorBarCochainDiff k H p (d - r.val) (f r) x'') s x := rfl

theorem wreathCochainEquiv_d (d : ℕ)
    (f : ((wreathResolution k H p).complex.linearYonedaObj k
      (Rep.trivial k (WreathCyc H p) k)).X d) :
    wreathCochainEquiv k H p (d + 1)
        (((wreathResolution k H p).complex.linearYonedaObj k
          (Rep.trivial k (WreathCyc H p) k)).d d (d + 1) f) =
      wreathCochainDiffH k H p d (wreathCochainEquiv k H p d f) +
        wreathCochainDiffV k H p d (wreathCochainEquiv k H p d f) := by
  let f' : free k (WreathCyc H p) (WreathIdx H p d) ⟶ Rep.trivial k (WreathCyc H p) k := f
  funext s x
  have hd_eq : (wreathResolution k H p).complex.d (d + 1) d = wreathDiff k H p d :=
    wreathResolution_complex_d k H p d
  have h0 : wreathCochainEquiv k H p (d + 1)
      (((wreathResolution k H p).complex.linearYonedaObj k
        (Rep.trivial k (WreathCyc H p) k)).d d (d + 1) f) s x =
      f'.hom ((wreathDiff k H p d).hom (Finsupp.single ⟨s, x⟩ (MonoidAlgebra.single 1 1))) :=
    congrArg (fun (φ : free k (WreathCyc H p) (WreathIdx H p (d + 1)) ⟶
      free k (WreathCyc H p) (WreathIdx H p d)) ↦
        f'.hom (φ.hom (Finsupp.single ⟨s, x⟩ (MonoidAlgebra.single 1 1)))) hd_eq
  rw [h0, wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    map_add]
  clear h0
  congr 1
  · revert x
    refine Fin.cases ?_ ?_ s
    · intro x; rw [wreathDiffH_single_zero, map_zero]; rfl
    · intro r x
      rw [wreathDiffH_single_succ]
      dsimp only [wreathCochainDiffH, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.cases_succ]
      split_ifs
      · rw [map_sub, map_smul, trivial_hom_single_mul_gen, maAugGen_single, one_mul, smul_eq_mul]
        rfl
      · rw [map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, trivial_hom_single_mul_gen, maAugGen_single, one_mul, smul_eq_mul]; rfl
  · revert x
    refine Fin.lastCases ?_ ?_ s
    · intro x; rw [wreathDiffV_single_last, map_zero]
      dsimp only [wreathCochainDiffV, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.lastCases_last]
    · intro r x
      rw [wreathDiffV_single_castSucc, map_smul, smul_eq_mul]
      dsimp only [wreathCochainDiffV, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.lastCases_castSucc]
      congr 1
      let g' : free k (Fin p → H) (TensorBarIdx H p (d - r.val)) ⟶ Rep.trivial k (Fin p → H) k :=
        freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) (wreathCochainEquiv k H p d f r)
      have hpull : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - r.val))).V,
          f'.hom (Finsupp.mapDomain (fun y ↦ (⟨r, y⟩ : WreathIdx H p d))
            (v.mapRange (baseToWreathMA k H p) (map_zero _))) = g'.hom v := by
        intro v
        have hmr_add : ∀ u₁ u₂ : TensorBarIdx H p (d - r.val) →₀ MonoidAlgebra k (Fin p → H),
            (u₁ + u₂).mapRange (baseToWreathMA k H p) (map_zero _) =
              u₁.mapRange (baseToWreathMA k H p) (map_zero _) +
              u₂.mapRange (baseToWreathMA k H p) (map_zero _) := fun _ _ ↦ by ext idx; simp
        have hmr_smul : ∀ (a : k) (u : TensorBarIdx H p (d - r.val) →₀ MonoidAlgebra k (Fin p → H)),
            (a • u).mapRange (baseToWreathMA k H p) (map_zero _) =
              a • u.mapRange (baseToWreathMA k H p) (map_zero _) := fun _ _ ↦ by ext idx; simp
        induction v using Finsupp.induction_linear with
        | zero => simp [Finsupp.mapRange_zero, Finsupp.mapDomain_zero]
        | add _ _ h₁ h₂ => rw [hmr_add, Finsupp.mapDomain_add, map_add, map_add, h₁, h₂]
        | single y m =>
          induction m using MonoidAlgebra.induction_on with
          | of h₀ =>
            rw [MonoidAlgebra.of_apply, Finsupp.mapRange_single, baseToWreathMA_single,
              Finsupp.mapDomain_single, trivial_hom_single_mul_gen, trivial_hom_single_mul_gen,
              maAugGen_single, maAugGen_single, one_mul, one_mul]
            change wreathCochainEquiv k H p d f r y = g'.hom _
            simp [g', Rep.freeLift]
          | add _ _ h₁ h₂ =>
            rw [Finsupp.single_add, hmr_add, Finsupp.mapDomain_add, map_add, map_add, h₁, h₂]
          | smul _ _ hm =>
            rw [← Finsupp.smul_single, hmr_smul, Finsupp.mapDomain_smul, map_smul, map_smul, hm]
      rw [hpull]
      let g : ((tensorBarResolution k H p).complex.linearYonedaObj k
          (Rep.trivial k (Fin p → H) k)).X (d - r.val) := g'
      have hdg := congrFun (tensorBarCochainEquiv_d k H p (d - r.val) g)
        ⟨x.deg, x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r.2)), x.tuple⟩
      have hgr : tensorBarCochainEquiv k H p (d - r.val) g = wreathCochainEquiv k H p d f r :=
        LinearEquiv.apply_symm_apply (tensorBarCochainEquiv k H p (d - r.val)) _
      rw [hgr] at hdg
      rw [← hdg]
      exact (congrArg (fun (φ : free k (Fin p → H) (TensorBarIdx H p (d - r.val + 1)) ⟶
        free k (Fin p → H) (TensorBarIdx H p (d - r.val))) ↦
          g'.hom (φ.hom (Finsupp.single
            ⟨x.deg, x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r.2)), x.tuple⟩
            (MonoidAlgebra.single 1 1)))) (tensorBarResolution_complex_d k H p (d - r.val))).symm

/-- Pulling back a wreath cochain along `baseToWreath` evaluates at horizontal degree `r = 0`
(`\label{lem:sct-wcm-base-pullback}`). -/
theorem baseToWreath_cochain_apply (d : ℕ)
    (f : ((wreathResolution k H p).complex.linearYonedaObj k
      (Rep.trivial k (WreathCyc H p) k)).X d) :
    tensorBarCochainEquiv k H p d
        (((wreathBaseIncl H p).linearYonedaObjMap (resTrivialSelf k (wreathBaseIncl H p))
          (baseToWreath k H p)).f d f) =
      wreathCochainEquiv k H p d f 0 := by
  let f' : free k (WreathCyc H p) (WreathIdx H p d) ⟶ Rep.trivial k (WreathCyc H p) k := f
  funext x
  have hly : (((wreathBaseIncl H p).linearYonedaObjMap (resTrivialSelf k (wreathBaseIncl H p))
      (baseToWreath k H p)).f d f :
      (tensorBarResolution k H p).complex.X d ⟶ Rep.trivial k (Fin p → H) k) =
      (baseToWreath k H p).f d ≫ (Rep.resFunctor (wreathBaseIncl H p)).map f' ≫
        resTrivialSelf k (wreathBaseIncl H p) :=
    MonoidHom.linearYonedaObjMap_f_apply (wreathBaseIncl H p)
      (resTrivialSelf k (wreathBaseIncl H p)) (baseToWreath k H p) d f'
  have heval : tensorBarCochainEquiv k H p d
      (((wreathBaseIncl H p).linearYonedaObjMap (resTrivialSelf k (wreathBaseIncl H p))
        (baseToWreath k H p)).f d f) x =
      (resTrivialSelf k (wreathBaseIncl H p)).hom
        (f'.hom ((baseToWreathF k H p d).hom (Finsupp.single x (MonoidAlgebra.single 1 1)))) :=
    congrArg (fun (g : free k (Fin p → H) (TensorBarIdx H p d) ⟶ Rep.trivial k (Fin p → H) k) ↦
      g.hom (Finsupp.single x (MonoidAlgebra.single 1 1))) hly
  rw [heval, baseToWreathF_single]; rfl

/-- Evaluating a wreath cochain on an unsheared basis vector `(unshearEquiv d).symm (single ...)`
(`\label{lem:sct-wcm-unshear-eval}`). -/
theorem wreathCochain_unshearEquiv_symm_single (d : ℕ)
    (f : free k (WreathCyc H p) (WreathIdx H p d) ⟶ Rep.trivial k (WreathCyc H p) k)
    (r : Fin (d + 1)) (c : Cyc p) (g : Fin p → H) (y : TensorBarIdx H p (d - r.val)) (a : k) :
    f.hom ((unshearEquiv k H p d).symm (Finsupp.single ⟨r, c, g, y⟩ a)) =
      a * (cycActSign c⁻¹ y.deg : k) *
        f.hom (Finsupp.single ⟨r, cycActBar c⁻¹ y⟩ (MonoidAlgebra.single 1 1)) := by
  have hsymm : (unshearEquiv k H p d).symm (Finsupp.single (⟨r, c, g, y⟩ : UnshearedIdx H p d) a) =
      Finsupp.single ⟨r, cycActBar c⁻¹ y⟩
        (MonoidAlgebra.single (SemidirectProduct.mk g c) (a * (cycActSign c⁻¹ y.deg : k))) := by
    apply (unshearEquiv k H p d).injective
    rw [LinearEquiv.apply_symm_apply, unshearEquiv_single]
    change _ = Finsupp.single (⟨r, c, g, cycActBar c (cycActBar c⁻¹ y)⟩ : UnshearedIdx H p d)
      (a * (cycActSign c⁻¹ y.deg : k) * (cycActSign c (cycActBar c⁻¹ y).deg : k))
    rw [← cycActBar_mul, mul_inv_cancel, cycActBar_one, cycActBar_deg]
    congr 1
    let yd := shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c⁻¹).val y.deg
    have h1 : (cycActSign c⁻¹ y.deg : k) * (cycActSign c yd : k) = 1 := by
      rw [← Int.cast_mul, mul_comm, ← cycActSign_mul, mul_inv_cancel, cycActSign_one, Int.cast_one]
    calc a = a * 1 := (mul_one a).symm
      _ = a * ((cycActSign c⁻¹ y.deg : k) * (cycActSign c yd : k)) := by rw [h1]
      _ = a * (cycActSign c⁻¹ y.deg : k) * (cycActSign c yd : k) := by ring
  rw [hsymm, trivial_hom_single_mul_gen, maAugGen_single]

/-- Evaluating a wreath cochain on `embedPair d r m v` when the `r`-th slice `φ` is `C_p`-invariant:
factors as `cycPairAug m * (freeLift φ)(v)` (`\label{lem:sct-wcm-unshear-eval}`). -/
theorem wreathCochain_unshearEquiv_symm_embedPair (d : ℕ)
    (f : free k (WreathCyc H p) (WreathIdx H p d) ⟶ Rep.trivial k (WreathCyc H p) k)
    (r : Fin (d + 1)) (φ : TensorBarIdx H p (d - r.val) → k)
    (hslice : ∀ y, f.hom (Finsupp.single ⟨r, y⟩ (MonoidAlgebra.single 1 1)) = φ y)
    (hinv : ∀ (c : Cyc p) (y : TensorBarIdx H p (d - r.val)),
      (cycActSign c y.deg : k) * φ (cycActBar c y) = φ y)
    (m : MonoidAlgebra k (Cyc p × Cyc p))
    (v : (free k (Fin p → H) (TensorBarIdx H p (d - r.val))).V) :
    f.hom ((unshearEquiv k H p d).symm (embedPair k H p d r m v)) =
      cycPairAug k p m * (freeLift k (Fin p → H) (Rep.trivial k (Fin p → H) k) φ).hom v := by
  induction m using MonoidAlgebra.induction_on with
  | of cc =>
    rcases cc with ⟨c₁, c₂⟩
    rw [MonoidAlgebra.of_apply, cycPairAug_single, one_mul, embedPair_single, one_smul]
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single y u =>
      induction u using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, cycShiftBar_single, embedUnsheared_single, one_mul,
          wreathCochain_unshearEquiv_symm_single, hslice, cycActBar_deg, ← cycActBar_mul,
          mul_assoc]
        have hsign : (cycActSign c₂ y.deg : k) *
            ((cycActSign c₁⁻¹ (shiftDegPow (NeZero.pos p) (Multiplicative.toAdd c₂).val y.deg) : k)
              * φ (cycActBar (c₁⁻¹ * c₂) y)) = φ y := by
          rw [← mul_assoc, ← Int.cast_mul, mul_comm (cycActSign c₂ y.deg), ← cycActSign_mul,
            hinv (c₁⁻¹ * c₂) y]
        rw [hsign, trivial_hom_single_mul_gen, maAugGen_single, one_mul]
        simp [Rep.freeLift]
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
      | smul _ _ hu =>
        rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, map_smul, hu]
  | add m₁ m₂ h₁ h₂ =>
    have he_add : embedPair k H p d r (m₁ + m₂) v =
        embedPair k H p d r m₁ v + embedPair k H p d r m₂ v := by
      let L : MonoidAlgebra k (Cyc p × Cyc p) →ₗ[k] (UnshearedIdx H p d →₀ k) :=
        (Finsupp.lsum k fun cc : Cyc p × Cyc p ↦
          LinearMap.toSpanSingleton k (UnshearedIdx H p d →₀ k)
            (embedUnsheared k H p d r cc.1 (cycShiftBar k H p (d - r.val) cc.2 v))) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
      exact L.map_add m₁ m₂
    rw [he_add, map_add, map_add, map_add, add_mul, h₁, h₂]
  | smul a m₁ hm =>
    have he_smul : embedPair k H p d r (a • m₁) v = a • embedPair k H p d r m₁ v := by
      let L : MonoidAlgebra k (Cyc p × Cyc p) →ₗ[k] (UnshearedIdx H p d →₀ k) :=
        (Finsupp.lsum k fun cc : Cyc p × Cyc p ↦
          LinearMap.toSpanSingleton k (UnshearedIdx H p d →₀ k)
            (embedUnsheared k H p d r cc.1 (cycShiftBar k H p (d - r.val) cc.2 v))) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
      exact L.map_smul a m₁
    rw [he_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hm, mul_assoc]

end WreathCochain

end CochainEquivs

/-! ### Section 2: Diagonal Tensor Cocycles `diagTensorCocycle` and Exact Pullbacks -/

section DiagTensorCocycles

variable (H : Type) [Group H]

/-- For every prime `p`, the Koszul cyclic shift sign on constant multidegree `fun _ ↦ q` is `1`
in `ZMod p` (`\label{lem:sct-wcm-sign-const}`). -/
theorem cycActSign_const_zmod {p : ℕ} (hp : p.Prime) [NeZero p] (c : Cyc p) (q : ℕ) :
    ((cycActSign c (fun _ : Fin p ↦ q) : ℤ) : ZMod p) = 1 := by
  have hgen : ((cycActSign (cycGen p) (fun _ : Fin p ↦ q) : ℤ) : ZMod p) = 1 := by
    rw [cycActSign_cycGen]
    rw [shiftDegSign_eq_zSign]
    have hpre : degPrefix (fun _ : Fin p ↦ q) ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ =
        (p - 1) * q := by
      simp_rw [degPrefix_eq_sum]
      set last : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      have hlv : last.val = p - 1 := rfl
      have hset : Finset.univ.filter (· < last) = Finset.univ.erase last := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, Fin.lt_def]
        have hj := j.isLt
        constructor
        · intro hlt heq; rw [heq] at hlt; omega
        · intro hne; have hne' : j.val ≠ last.val := fun h ↦ hne (Fin.ext h); omega
      rw [hset, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hpre]
    by_cases hp2 : p = 2
    · subst hp2
      rw [zSign_cast_eq]
      have hneg : (-1 : ZMod 2) = 1 := by decide
      rw [hneg, one_pow]
    · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
      have hp1 : p - 1 = 2 * m := by omega
      rw [hp1, show q * (2 * m * q) = 2 * (q * (m * q)) by ring, zSign_two_mul_eq_one, Int.cast_one]
  have hpow : ∀ t : ℕ, ((cycActSign (cycGen p ^ t) (fun _ : Fin p ↦ q) : ℤ) : ZMod p) = 1 := by
    intro t
    induction t with
    | zero => rw [pow_zero, cycActSign_one, Int.cast_one]
    | succ t ih =>
      rw [pow_succ', cycActSign_mul]
      have hstep : ∀ n : ℕ, shiftDegPow (NeZero.pos p) n (fun _ : Fin p ↦ q) =
          fun _ : Fin p ↦ q := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn => simp only [shiftDegPow_succ, ihn]; funext _; rfl
      rw [Int.cast_mul, hstep _, hgen, ih, one_mul]
  have hmem : ∃ t : ℕ, cycGen p ^ t = c := by
    refine ⟨(Multiplicative.toAdd c).val, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
  obtain ⟨t, rfl⟩ := hmem
  exact hpow t

omit [Group H] in
/-- For every prime `p` and cochain `φ : (Fin q → H) → ZMod p`, the `p`-fold tensor power
`φ^{⊗ p}` is strictly `C_p`-invariant with Koszul sign (`\label{lem:sct-wcm-sign-const}`). -/
theorem tensorBarPureCochain_const_cycInvariant {p : ℕ} (hp : p.Prime) [NeZero p]
    {m : ℕ} (q : ℕ) (φ : (Fin q → H) → ZMod p) (c : Cyc p) (y : TensorBarIdx H p m) :
    (cycActSign c y.deg : ZMod p) *
        tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) (cycActBar c y) =
      tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) y := by
  have hshift_one : ∀ a : Fin p → ℕ, shiftDeg (NeZero.pos p) a = (fun _ ↦ q) ↔ a = (fun _ ↦ q) := by
    intro a; constructor
    · intro h; funext i
      have := congrFun h (shiftIdxInv (NeZero.pos p) i)
      simpa [shiftDeg_apply, shiftIdx_inv] using this
    · intro h; subst h; funext _; rfl
  have hshift_const : ∀ (n : ℕ) (a : Fin p → ℕ),
      shiftDegPow (NeZero.pos p) n a = (fun _ ↦ q) ↔ a = (fun _ ↦ q) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro a; simp only [shiftDegPow_succ]; exact (hshift_one _).trans (ih a)
  have hdeg_iff : (cycActBar c y).deg = (fun _ ↦ q) ↔ y.deg = (fun _ ↦ q) := by
    rw [cycActBar_deg]; exact hshift_const _ _
  dsimp only [tensorBarPureCochain]
  by_cases hy : y.deg = fun _ ↦ q
  · have hy' : (cycActBar c y).deg = fun _ ↦ q := hdeg_iff.2 hy
    have hsign : (cycActSign c y.deg : ZMod p) = 1 := by
      rw [hy]; exact cycActSign_const_zmod hp c q
    rw [dite_eq_left_of_eq_true (eq_true hy'), dite_eq_left_of_eq_true (eq_true hy), hsign, one_mul]
    have hprod_step : ∀ (n : ℕ) (z : TensorBarIdx H p m) (hz : z.deg = fun _ ↦ q)
        (hz' : (shiftBarIdxPow (NeZero.pos p) n z).deg = fun _ ↦ q),
        ∏ i : Fin p, φ ((shiftBarIdxPow (NeZero.pos p) n z).tuple i ∘
          Fin.cast (congrFun hz' i).symm) =
        ∏ i : Fin p, φ (z.tuple i ∘ Fin.cast (congrFun hz i).symm) := by
      intro n
      induction n with
      | zero => intro z hz _; rfl
      | succ n ih =>
        intro z hz hz'
        let w := shiftBarIdxPow (NeZero.pos p) n z
        have hw : w.deg = fun _ ↦ q := by
          change (shiftBarIdxPow (NeZero.pos p) n z).deg = fun _ ↦ q
          rw [shiftBarIdxPow_deg]; exact (hshift_const n z.deg).2 hz
        let e : Fin p ≃ Fin p :=
          ⟨shiftIdx (NeZero.pos p), shiftIdxInv (NeZero.pos p),
            shiftIdxInv_inv (NeZero.pos p), shiftIdx_inv (NeZero.pos p)⟩
        have hstep : ∏ i : Fin p, φ ((shiftBarIdx (NeZero.pos p) w).tuple i ∘
              Fin.cast (congrFun hz' i).symm) =
            ∏ i : Fin p, φ (w.tuple i ∘ Fin.cast (congrFun hw i).symm) :=
          Fintype.prod_equiv e _ _ fun i ↦ by dsimp only [e]; rw [shiftBarIdx_tuple]; congr 1
        exact hstep.trans (ih z hz hw)
    exact hprod_step _ y hy hy'
  · have hy' : (cycActBar c y).deg ≠ fun _ ↦ q := mt hdeg_iff.1 hy
    rw [dite_eq_right_of_eq_false (eq_false hy'), dite_eq_right_of_eq_false (eq_false hy),
      mul_zero]

/-- Degree-`(r₀ + p * q)` wreath cochain supported ONLY at horizontal degree `r₀`, where it equals
`φ^{⊗ p}` (`\label{def:sct-wcm-diagcocycle}`). -/
@[expose] def diagTensorFun (p : ℕ) (r₀ q : ℕ) (φ : (Fin q → H) → ZMod p) :
    ∀ r : Fin (r₀ + p * q + 1), TensorBarIdx H p (r₀ + p * q - r.val) → ZMod p :=
  fun r x ↦
    if r.val = r₀ then tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) x else 0

omit [Group H] in
@[simp] theorem diagTensorFun_apply (p r₀ q : ℕ) (φ : (Fin q → H) → ZMod p)
    (r : Fin (r₀ + p * q + 1)) (x : TensorBarIdx H p (r₀ + p * q - r.val)) :
    diagTensorFun H p r₀ q φ r x =
      if r.val = r₀ then tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) x
      else 0 := rfl

/-- `diagTensorFun H p r₀ q φ` is a cocycle in `Hom_{ZMod p[H ≀ C_p]}(W_• ⊗ B_•(H)^{⊗ p}, ZMod p)`
whenever `φ` is a `q`-cocycle on `H` (`\label{thm:sct-wcm-diagcocycle}`). -/
theorem diagTensorFun_isCocycle {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (φ : (Fin q → H) → ZMod p)
    (hcoc : inhomogeneousCochains.d (Rep.trivial (ZMod p) H (ZMod p)) q φ = 0) :
    (((wreathResolution (ZMod p) H p).complex.linearYonedaObj (ZMod p)
        (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p))).d (r₀ + p * q) (r₀ + p * q + 1))
      ((wreathCochainEquiv (ZMod p) H p (r₀ + p * q)).symm (diagTensorFun H p r₀ q φ)) = 0 := by
  apply (wreathCochainEquiv (ZMod p) H p (r₀ + p * q + 1)).injective
  rw [map_zero, wreathCochainEquiv_d, LinearEquiv.apply_symm_apply]
  have hH : wreathCochainDiffH (ZMod p) H p (r₀ + p * q) (diagTensorFun H p r₀ q φ) = 0 := by
    funext s x; revert x
    refine Fin.cases ?_ ?_ s
    · intro _; rfl
    · intro r x'
      change wreathCochainDiffH (ZMod p) H p (r₀ + p * q) (diagTensorFun H p r₀ q φ) r.succ x' = 0
      dsimp only [wreathCochainDiffH, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.cases_succ]
      let y : TensorBarIdx H p (r₀ + p * q - r.val) :=
        ⟨x'.deg, x'.sum_deg.trans (Nat.succ_sub_succ_eq_sub _ r.val), x'.tuple⟩
      by_cases hr : r.val = r₀
      · have hinv : ∀ (c : Cyc p),
            (cycActSign c y.deg : ZMod p) * diagTensorFun H p r₀ q φ r (cycActBar c y) =
              diagTensorFun H p r₀ q φ r y := fun c ↦ by
          dsimp only [diagTensorFun]
          rw [ite_eq_left hr, ite_eq_left hr]
          exact tensorBarPureCochain_const_cycInvariant H hp q φ c y
        split_ifs
        · rw [hinv (cycGen p)⁻¹, sub_self]
        · rw [Finset.sum_congr rfl fun c _ ↦ hinv c⁻¹, Finset.sum_const, Finset.card_univ]
          have hcard : Fintype.card (Cyc p) = p := card_cyc p
          rw [hcard, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · dsimp only [diagTensorFun]
        simp only [ite_eq_right hr, mul_zero, sub_self, Finset.sum_const_zero, ite_self]
  have hV : wreathCochainDiffV (ZMod p) H p (r₀ + p * q) (diagTensorFun H p r₀ q φ) = 0 := by
    funext s x; revert x
    refine Fin.lastCases ?_ ?_ s
    · intro _
      change wreathCochainDiffV (ZMod p) H p (r₀ + p * q) (diagTensorFun H p r₀ q φ)
        (Fin.last _) _ = 0
      dsimp only [wreathCochainDiffV, LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.lastCases_last]
    · intro r x'
      change wreathCochainDiffV (ZMod p) H p (r₀ + p * q) (diagTensorFun H p r₀ q φ)
        r.castSucc x' = 0
      dsimp only [wreathCochainDiffV, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Fin.lastCases_castSucc]
      by_cases hr : r.val = r₀
      · have heq : diagTensorFun H p r₀ q φ r =
            tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) := by
          funext z; dsimp only [diagTensorFun]; rw [ite_eq_left hr]
        rw [heq, tensorBarCochainDiff_pureCochain_of_cocycle (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ)
          (fun _ ↦ hcoc), Pi.zero_apply, mul_zero]
      · have heq : diagTensorFun H p r₀ q φ r = 0 := by
          funext z; change diagTensorFun H p r₀ q φ r z = 0
          dsimp only [diagTensorFun]; rw [ite_eq_right hr]
        rw [heq, map_zero, Pi.zero_apply, mul_zero]
  rw [hH, hV, add_zero]

/-- Diagonal wreath cocycle `diagTensorCocycle H hp r₀ q c` associated to a `q`-cocycle `c` on `H`
(`\label{def:sct-wcm-diagcocycle}`). -/
@[expose] def diagTensorCocycle {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (c : cocycles (Rep.trivial (ZMod p) H (ZMod p)) q) :
    ((wreathResolution (ZMod p) H p).complex.linearYonedaObj (ZMod p)
      (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p))).cycles (r₀ + p * q) :=
  ((wreathResolution (ZMod p) H p).complex.linearYonedaObj (ZMod p)
      (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p))).cyclesMk
    ((wreathCochainEquiv (ZMod p) H p (r₀ + p * q)).symm
      (diagTensorFun H p r₀ q (iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q c)))
    (r₀ + p * q + 1) (by simp)
    (diagTensorFun_isCocycle H hp r₀ q _ (by
      rw [← inhomogeneousCochains.d_def]
      exact (inhomogeneousCochains (Rep.trivial (ZMod p) H (ZMod p))).moduleCat_d_iCycles_apply
        q (q + 1) c))

/-- Cohomology class `wreathDiagClass H hp r₀ q c ∈ H^{r₀ + p * q}(H ≀ C_p; ZMod p)`
(`\label{def:sct-wcm-diagcocycle}`). -/
@[expose] def wreathDiagClass {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (c : cocycles (Rep.trivial (ZMod p) H (ZMod p)) q) :
    groupCohomology (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)) (r₀ + p * q) :=
  (groupCohomologyIso (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)) (r₀ + p * q)
      (wreathResolution (ZMod p) H p)).inv
    (((wreathResolution (ZMod p) H p).complex.linearYonedaObj (ZMod p)
      (Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p))).homologyπ (r₀ + p * q)
      (diagTensorCocycle H hp r₀ q c))

/-- For `r₀ ≥ 1`, `wreathDiagClass H hp (r₀ + 1) q c` restricts to `0` on the base `H^p`
(`\label{thm:sct-wcm-base-vanish}`). -/
theorem res_base_wreathDiagClass_succ {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (c : cocycles (Rep.trivial (ZMod p) H (ZMod p)) q) :
    groupCohomology.map (wreathBaseIncl H p) (resTrivialSelf (ZMod p) (wreathBaseIncl H p))
      (r₀ + 1 + p * q) (wreathDiagClass H hp (r₀ + 1) q c) = 0 := by
  let A := Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)
  let B := Rep.trivial (ZMod p) (Fin p → H) (ZMod p)
  let P := wreathResolution (ZMod p) H p
  let Q := tensorBarResolution (ZMod p) H p
  let d := r₀ + 1 + p * q
  have hnat := ConcreteCategory.congr_hom
    ((wreathBaseIncl H p).groupCohomologyIso_inv_naturality
      (resTrivialSelf (ZMod p) (wreathBaseIncl H p)) Q P (baseToWreath (ZMod p) H p)
      (baseToWreath_f_zero_comp_π (ZMod p) H p) d)
    ((P.complex.linearYonedaObj (ZMod p) A).homologyπ d (diagTensorCocycle H hp (r₀ + 1) q c))
  simp only [ConcreteCategory.comp_apply] at hnat
  change groupCohomology.map (wreathBaseIncl H p) (resTrivialSelf (ZMod p) (wreathBaseIncl H p)) d
      ((groupCohomologyIso A d P).inv
        ((P.complex.linearYonedaObj (ZMod p) A).homologyπ d (diagTensorCocycle H hp (r₀ + 1) q c)))
    = 0
  rw [← hnat]
  have hmap := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((wreathBaseIncl H p).linearYonedaObjMap (resTrivialSelf (ZMod p) (wreathBaseIncl H p))
        (baseToWreath (ZMod p) H p)) d)
    (diagTensorCocycle H hp (r₀ + 1) q c)
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap]
  have hcyc0 : HomologicalComplex.cyclesMap
      ((wreathBaseIncl H p).linearYonedaObjMap (resTrivialSelf (ZMod p) (wreathBaseIncl H p))
        (baseToWreath (ZMod p) H p)) d (diagTensorCocycle H hp (r₀ + 1) q c) = 0 := by
    apply (Q.complex.linearYonedaObj (ZMod p) B).moduleCat_iCycles_injective d
    rw [map_zero, (P.complex.linearYonedaObj (ZMod p) A).moduleCat_iCycles_cyclesMap_apply d]
    apply (tensorBarCochainEquiv (ZMod p) H p d).injective
    rw [map_zero, baseToWreath_cochain_apply]
    have hiz : (P.complex.linearYonedaObj (ZMod p) A).iCycles d
        (diagTensorCocycle H hp (r₀ + 1) q c) =
        (wreathCochainEquiv (ZMod p) H p d).symm
          (diagTensorFun H p (r₀ + 1) q (iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q c)) :=
      (P.complex.linearYonedaObj (ZMod p) A).i_cyclesMk _ (d + 1) (by simp) _
    rw [hiz, LinearEquiv.apply_symm_apply]
    funext x; change diagTensorFun H p (r₀ + 1) q _ 0 x = 0
    dsimp only [diagTensorFun]; rw [ite_eq_right (by simp)]
  rw [hcyc0, map_zero, map_zero]

private lemma pureCochain_evalBar_vanish_of_lt {p : ℕ} (hp : p.Prime) [NeZero p]
    {a q : ℕ} (haq : a < q) (h : Fin a → H) (φ : (Fin q → H) → ZMod p)
    (v : CubeChains a p) :
    (freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
      (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))).hom
      (evalBar (ZMod p) H p a (p * q) h v) = 0 := by
  let L : free (ZMod p) (Fin p → H) (TensorBarIdx H p (p * q)) ⟶
      Rep.trivial (ZMod p) (Fin p → H) (ZMod p) :=
    freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
      (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))
  change L.hom (evalBar (ZMod p) H p a (p * q) h v) = 0
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single w c =>
    rw [evalBar_single]
    split_ifs with htot
    · rw [trivial_hom_single_mul_gen, maAugGen_single]
      have hne : (evalBarIdx h w htot).deg ≠ fun _ ↦ q := by
        intro heq
        have h0 := congrFun heq ⟨0, hp.pos⟩
        simp only [evalBarIdx_deg, neDeg_eq] at h0
        have hle : (w ⟨0, hp.pos⟩).1.card ≤ a + 1 := by
          have := Finset.card_le_univ (w ⟨0, hp.pos⟩).1
          simpa using this
        omega
      have hL : L.hom (Finsupp.single (evalBarIdx h w htot) (MonoidAlgebra.single 1 1)) =
          tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) (evalBarIdx h w htot) := by
        simp [L, Rep.freeLift]
      rw [hL]; dsimp only [tensorBarPureCochain]
      rw [dite_eq_right_of_eq_false (eq_false hne), mul_zero]
    · rw [map_zero]

private lemma pureCochain_evalBar_eq_top {p : ℕ} (hp : p.Prime)
    (q : ℕ) (h : Fin q → H) (φ : (Fin q → H) → ZMod p) (v : CubeChains q p) :
    (freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
      (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))).hom
      (evalBar (ZMod p) H p q (p * q) h v) =
      ((v (fun _ : Fin p ↦ neUniv q) : ℤ) : ZMod p) * φ h := by
  have : Fact p.Prime := ⟨hp⟩
  let L : free (ZMod p) (Fin p → H) (TensorBarIdx H p (p * q)) ⟶
      Rep.trivial (ZMod p) (Fin p → H) (ZMod p) :=
    freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
      (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))
  change L.hom (evalBar (ZMod p) H p q (p * q) h v) = _
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.zero_apply, Int.cast_zero, zero_mul]
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, Finsupp.add_apply, Int.cast_add, add_mul, h₁, h₂]
  | single w c =>
    by_cases hw : w = fun _ : Fin p ↦ neUniv q
    · subst hw
      rw [Finsupp.single_eq_same, evalBar_single_neUniv, trivial_hom_single_mul_gen,
        maAugGen_single]
      let topIdx : TensorBarIdx H p (p * q) :=
        { deg := fun _ ↦ q, sum_deg := by simp, tuple := fun _ ↦ h }
      have hL : L.hom (Finsupp.single topIdx (MonoidAlgebra.single 1 1)) =
          tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) topIdx := by
        simp [L, Rep.freeLift]
      rw [hL]; dsimp only [tensorBarPureCochain, topIdx]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      congr 1
      simp only [Fin.cast_refl, Function.comp_id, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact ZMod.pow_card (φ h)
    · rw [Finsupp.single_eq_of_ne (Ne.symm hw), Int.cast_zero, zero_mul, evalBar_single]
      split_ifs with htot
      · rw [trivial_hom_single_mul_gen, maAugGen_single]
        have hne : (evalBarIdx h w htot).deg ≠ fun _ ↦ q := by
          intro heq; apply hw; funext i
          have hi := congrFun heq i
          simp only [evalBarIdx_deg, neDeg_eq] at hi
          apply Subtype.ext; rw [neUniv_val]
          apply Finset.eq_univ_of_card
          rw [Fintype.card_fin]; have := Finset.card_pos.2 (w i).2; omega
        have hL : L.hom (Finsupp.single (evalBarIdx h w htot) (MonoidAlgebra.single 1 1)) =
            tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) (evalBarIdx h w htot) := by
          simp [L, Rep.freeLift]
        rw [hL]; dsimp only [tensorBarPureCochain]
        rw [dite_eq_right_of_eq_false (eq_false hne), mul_zero]
      · rw [map_zero]

/-- **Exact Diagonal Pullback on Cochains** (`diagToWreath` on `diagTensorFun H p r₀ q φ`):
* vanishes identically in every Künneth slot `n > r₀ + (p - 1) * q`;
* in the top slot `n = r₀ + (p - 1) * q` (degree `q` on `H`), equals
  `cubeDiagTopCoeff hp q • φ` on the nose (`\label{thm:sct-wcm-diag-pullback}`). -/
theorem diagToWreath_cochain_diagTensorFun {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (φ : (Fin q → H) → ZMod p) :
    let d := r₀ + p * q
    let F := (wreathCochainEquiv (ZMod p) H p d).symm (diagTensorFun H p r₀ q φ)
    let G := ((wreathDiagIncl H p).linearYonedaObjMap (resTrivialSelf (ZMod p) (wreathDiagIncl H p))
      (diagToWreath (ZMod p) H p)).f d F
    (∀ (n : Fin (d + 1)), r₀ + (p - 1) * q < n.val →
        cyclicProdCochainEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H d G n = 0) ∧
    (∀ (n : Fin (d + 1)) (hn : n.val = r₀ + (p - 1) * q) (h : Fin (d - n.val) → H),
        cyclicProdCochainEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H d G n h =
          cubeDiagTopCoeff hp q *
            φ (h ∘ Fin.cast (by
              have hp1 : 1 ≤ p := hp.one_lt.le
              have hmul : (p - 1) * q + q = p * q := by
                calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
                  _ = p * q := by rw [Nat.sub_add_cancel hp1]
              omega : q = d - n.val))) := by
  intro d F G
  let F' : free (ZMod p) (WreathCyc H p) (WreathIdx H p d) ⟶
      Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p) := F
  have hF_slice : ∀ (r : Fin (d + 1)) (y : TensorBarIdx H p (d - r.val)),
      F'.hom (Finsupp.single ⟨r, y⟩ (MonoidAlgebra.single 1 1)) = diagTensorFun H p r₀ q φ r y := by
    intro r y
    change wreathCochainEquiv (ZMod p) H p d F r y = _
    dsimp only [F]; rw [LinearEquiv.apply_symm_apply]
  have hF_eval : ∀ (n : Fin (d + 1)) (h : Fin (d - n.val) → H),
      cyclicProdCochainEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H d G n h =
        if hr : r₀ ≤ n.val then
          cycPairAug (ZMod p) p (wDiagElem (ZMod p) p r₀ (n.val - r₀)) *
            (freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
              (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))).hom
              (evalBar (ZMod p) H p (d - n.val) (d - r₀) h
                (cubeDiag hp.pos (d - n.val) (n.val - r₀)))
        else 0 := by
    intro n h
    have hly : (G :
        (cyclicProdResolution (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H).complex.X d ⟶
          Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)) =
        (diagToWreath (ZMod p) H p).f d ≫ (Rep.resFunctor (wreathDiagIncl H p)).map F' ≫
          resTrivialSelf (ZMod p) (wreathDiagIncl H p) :=
      MonoidHom.linearYonedaObjMap_f_apply (wreathDiagIncl H p)
        (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) (diagToWreath (ZMod p) H p) d F'
    have heval : cyclicProdCochainEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H d G n h =
        F'.hom ((diagToWreathF (ZMod p) H p d).hom
          (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) :=
      congrArg (fun (g : free (ZMod p) (Cyc p × H) (ProdIdx H d) ⟶
          Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)) ↦
        g.hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) hly
    rw [heval]
    rw [← (unshearEquiv (ZMod p) H p d).symm_apply_apply ((diagToWreathF (ZMod p) H p d).hom _),
      unshearEquiv_diagToWreathF_single]
    rw [diagToWreathUnsheared_eq]
    rw [map_sum, map_sum]
    have hzero_ne : ∀ u : Fin (n.val + 1), u.val ≠ r₀ →
        F'.hom ((unshearEquiv (ZMod p) H p d).symm
          (embedPair (ZMod p) H p d ⟨u.val, by omega⟩ (wDiagElem (ZMod p) p u.val (n.val - u.val))
            (evalBar (ZMod p) H p (d - n.val) (d - u.val) h
              (cubeDiag hp.pos (d - n.val) (n.val - u.val))))) = 0 := by
      intro u hu
      have hsl : ∀ y, F'.hom (Finsupp.single ⟨⟨u.val, by omega⟩, y⟩ (MonoidAlgebra.single 1 1)) =
          (0 : TensorBarIdx H p (d - u.val) → ZMod p) y := fun y ↦ by
        rw [hF_slice]; dsimp only [diagTensorFun]; exact ite_eq_right hu
      rw [wreathCochain_unshearEquiv_symm_embedPair (ZMod p) H p d F' ⟨u.val, by omega⟩ 0 hsl
        (fun _ _ ↦ by simp)]
      have hL0 : freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
          (0 : TensorBarIdx H p (d - (⟨u.val, by omega⟩ : Fin (d + 1)).val) → ZMod p) = 0 :=
        free_ext _ _ _ _ _ fun y ↦ by simp [Rep.freeLift]
      rw [hL0]; simp
    by_cases hr : r₀ ≤ n.val
    · rw [dite_eq_left_of_eq_true (eq_true hr),
        Finset.sum_eq_single (⟨r₀, by omega⟩ : Fin (n.val + 1))
          (fun u _ hu ↦ hzero_ne u fun hv ↦ hu (Fin.ext hv))
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have hsl : ∀ y, F'.hom (Finsupp.single ⟨⟨r₀, by omega⟩, y⟩ (MonoidAlgebra.single 1 1)) =
          tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ) y := fun y ↦ by
        rw [hF_slice]; dsimp only [diagTensorFun]; exact ite_eq_left rfl
      exact wreathCochain_unshearEquiv_symm_embedPair (ZMod p) H p d F' ⟨r₀, by omega⟩
        (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ)) hsl
        (fun c y ↦ tensorBarPureCochain_const_cycInvariant H hp q φ c y) _ _
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      exact Finset.sum_eq_zero fun u _ ↦ hzero_ne u (by have := u.isLt; omega)
  have hmul : (p - 1) * q + q = p * q := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
      _ = p * q := by rw [Nat.sub_add_cancel hp1]
  refine ⟨fun n hn ↦ ?_, fun n hn h ↦ ?_⟩
  · funext h
    rw [hF_eval n h]
    have hr : r₀ ≤ n.val := by omega
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    have haq : d - n.val < q := by omega
    have hsub : d - r₀ = p * q := by omega
    have hvan : ∀ (m : ℕ) (hm : m = p * q) (v : CubeChains (d - n.val) p),
        (freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
          (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))).hom
          (evalBar (ZMod p) H p (d - n.val) m h v) = 0 := by
      rintro _ rfl v; exact pureCochain_evalBar_vanish_of_lt H hp haq h φ v
    rw [hvan _ hsub, mul_zero]; rfl
  · rw [hF_eval n h]
    have hr : r₀ ≤ n.val := by omega
    have hnr : n.val - r₀ = (p - 1) * q := by omega
    have hdn : d - n.val = q := by omega
    have hsub : d - r₀ = p * q := by omega
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    have haug1 : cycPairAug (ZMod p) p (wDiagElem (ZMod p) p r₀ (n.val - r₀)) = 1 := by
      rw [hnr]; exact cycPairAug_wDiagElem_top hp r₀ q
    rw [haug1, one_mul]
    have hgen : ∀ (a m r' : ℕ) (ha : a = q) (hm : m = p * q) (hr' : r' = (p - 1) * q)
        (h' : Fin a → H),
        (freeLift (ZMod p) (Fin p → H) (Rep.trivial (ZMod p) (Fin p → H) (ZMod p))
          (tensorBarPureCochain (ZMod p) H p (fun _ ↦ q) (fun _ ↦ φ))).hom
          (evalBar (ZMod p) H p a m h' (cubeDiag hp.pos a r')) =
        cubeDiagTopCoeff hp q * φ (h' ∘ Fin.cast ha.symm) := by
      rintro a m r' rfl rfl rfl h'
      exact pureCochain_evalBar_eq_top H hp a h' φ (cubeDiag hp.pos a ((p - 1) * a))
    exact hgen (d - n.val) (d - r₀) (n.val - r₀) hdn hsub hnr h

/-- **Cohomology-level Diagonal Pullback of `wreathDiagClass`** into the Künneth splitting
`cyclicProdHomologyEquiv`:
* vanishes in every slot `n > r₀ + (p - 1) * q`;
* in the top slot `n = r₀ + (p - 1) * q`, equals `cubeDiagTopCoeff hp q • [c]`
  (`\label{thm:sct-wcm-diag-cohom}`). -/
theorem res_diag_wreathDiagClass {p : ℕ} (hp : p.Prime) [NeZero p] (r₀ q : ℕ)
    (c : cocycles (Rep.trivial (ZMod p) H (ZMod p)) q) :
    let d := r₀ + p * q
    let hcard : (Nat.card (Cyc p) : ZMod p) = 0 := by rw [natCard_cyc, ZMod.natCast_self]
    let κ :=
      (cyclicProdHomologyEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H hcard d).toLinearMap
      |>.comp (groupCohomologyIso (Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)) d
        (cyclicProdResolution (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H)).hom.hom
    let cls := κ (groupCohomology.map (wreathDiagIncl H p)
        (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) d (wreathDiagClass H hp r₀ q c))
    (∀ n : Fin (d + 1), r₀ + (p - 1) * q < n.val → cls n = 0) ∧
    (∀ (n : Fin (d + 1)) (hn : n.val = r₀ + (p - 1) * q),
        cls n =
          cubeDiagTopCoeff hp q •
            (cast (congrArg (fun m ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) m : Type))
              (by
                have hp1 : 1 ≤ p := hp.one_lt.le
                have hmul : (p - 1) * q + q = p * q := by
                  calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
                    _ = p * q := by rw [Nat.sub_add_cancel hp1]
                omega : q = d - n.val))
              (π (Rep.trivial (ZMod p) H (ZMod p)) q c))) := by
  intro d hcard κ cls
  let A := Rep.trivial (ZMod p) (WreathCyc H p) (ZMod p)
  let B := Rep.trivial (ZMod p) (Cyc p × H) (ZMod p)
  let P := wreathResolution (ZMod p) H p
  let Q := cyclicProdResolution (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H
  let ψ := (wreathDiagIncl H p).linearYonedaObjMap
    (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) (diagToWreath (ZMod p) H p)
  let zQ : (Q.complex.linearYonedaObj (ZMod p) B).cycles d :=
    HomologicalComplex.cyclesMap ψ d (diagTensorCocycle H hp r₀ q c)
  have hcls : cls =
      cyclicProdHomologyEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H hcard d
        ((Q.complex.linearYonedaObj (ZMod p) B).homologyπ d zQ) := by
    dsimp only [cls, κ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1
    have hnat := ConcreteCategory.congr_hom
      ((wreathDiagIncl H p).groupCohomologyIso_inv_naturality
        (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) Q P (diagToWreath (ZMod p) H p)
        (diagToWreath_f_zero_comp_π (ZMod p) H p) d)
      ((P.complex.linearYonedaObj (ZMod p) A).homologyπ d (diagTensorCocycle H hp r₀ q c))
    simp only [ConcreteCategory.comp_apply] at hnat
    have hcomp : groupCohomology.map (wreathDiagIncl H p)
          (resTrivialSelf (ZMod p) (wreathDiagIncl H p)) d (wreathDiagClass H hp r₀ q c) =
        (groupCohomologyIso B d Q).inv
          (HomologicalComplex.homologyMap ψ d
            ((P.complex.linearYonedaObj (ZMod p) A).homologyπ d
              (diagTensorCocycle H hp r₀ q c))) := hnat.symm
    rw [hcomp]
    have hinv_hom := ConcreteCategory.congr_hom (groupCohomologyIso B d Q).inv_hom_id
      (HomologicalComplex.homologyMap ψ d
        ((P.complex.linearYonedaObj (ZMod p) A).homologyπ d (diagTensorCocycle H hp r₀ q c)))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv_hom
    change (groupCohomologyIso B d Q).hom ((groupCohomologyIso B d Q).inv _) = _
    rw [hinv_hom]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ d)
      (diagTensorCocycle H hp r₀ q c)
  have hizQ : (Q.complex.linearYonedaObj (ZMod p) B).iCycles d zQ =
      ψ.f d ((wreathCochainEquiv (ZMod p) H p d).symm
        (diagTensorFun H p r₀ q (iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q c))) := by
    dsimp only [zQ]
    rw [(P.complex.linearYonedaObj (ZMod p) A).moduleCat_iCycles_cyclesMap_apply d]
    congr 1
    exact (P.complex.linearYonedaObj (ZMod p) A).i_cyclesMk _ (d + 1) (by simp) _
  have hcoch := diagToWreath_cochain_diagTensorFun H hp r₀ q
    (iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q c)
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [hcls]
    obtain ⟨hcoc, hpeq⟩ := cyclicProdHomologyEquiv_homologyπ (ZMod p) (cycGen p)
      (cycGen_mem_zpowers p) H hcard d zQ n
    rw [hpeq]
    have hcz : cocyclesMk (cyclicProdCochainEquiv (ZMod p) (cycGen p) (cycGen_mem_zpowers p) H d
        ((Q.complex.linearYonedaObj (ZMod p) B).iCycles d zQ) n) hcoc = 0 := by
      apply (inhomogeneousCochains (Rep.trivial (ZMod p) H (ZMod p))).moduleCat_iCycles_injective
        (d - n.val)
      change iCocycles _ _ (cocyclesMk _ hcoc) = iCocycles _ _ 0
      rw [iCocycles_mk, map_zero, hizQ]
      exact hcoch.1 n hn
    rw [hcz, map_zero]
  · rw [hcls]
    obtain ⟨hcoc, hpeq⟩ := cyclicProdHomologyEquiv_homologyπ (ZMod p) (cycGen p)
      (cycGen_mem_zpowers p) H hcard d zQ n
    rw [hpeq]
    have hdn : q = d - n.val := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hmul : (p - 1) * q + q = p * q := by
        calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
          _ = p * q := by rw [Nat.sub_add_cancel hp1]
      omega
    have hgen : ∀ (m : ℕ) (hm : q = m) (f : (Fin m → H) → ZMod p)
        (hf : inhomogeneousCochains.d (Rep.trivial (ZMod p) H (ZMod p)) m f = 0),
        (∀ h : Fin m → H, f h = cubeDiagTopCoeff hp q *
          iCocycles (Rep.trivial (ZMod p) H (ZMod p)) q c (h ∘ Fin.cast hm)) →
        π (Rep.trivial (ZMod p) H (ZMod p)) m (cocyclesMk f hf) =
          cubeDiagTopCoeff hp q •
            cast (congrArg (fun n' ↦ (groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) n' : Type))
              hm) (π (Rep.trivial (ZMod p) H (ZMod p)) q c) := by
      rintro _ rfl f hf hval
      dsimp only [cast_eq]
      rw [← map_smul]
      congr 1
      apply (inhomogeneousCochains (Rep.trivial (ZMod p) H (ZMod p))).moduleCat_iCycles_injective q
      change iCocycles _ q (cocyclesMk f hf) = iCocycles _ q (cubeDiagTopCoeff hp q • c)
      rw [iCocycles_mk, map_smul]
      funext h; exact hval h
    exact hgen (d - n.val) hdn _ hcoc fun h ↦ by
      rw [hizQ]; exact hcoch.2 n hn h

end DiagTensorCocycles

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathCohomMap`:
`cycActSign_const_zmod` equals `1` at `p = 2, 3` and `res_base_wreathDiagClass_succ` vanishes at
`r₀ = 0, q = 0` for `H = Cyc 2, p = 2`. -/
theorem ground_and_sharpness_wreathCohomMap :
    ((cycActSign (cycGen 2) (fun _ : Fin 2 ↦ 1) : ℤ) : ZMod 2) = 1 ∧
      ((cycActSign (cycGen 3) (fun _ : Fin 3 ↦ 1) : ℤ) : ZMod 3) = 1 ∧
      ∀ c : cocycles (Rep.trivial (ZMod 2) (Cyc 2) (ZMod 2)) 0,
        groupCohomology.map (wreathBaseIncl (Cyc 2) 2)
          (resTrivialSelf (ZMod 2) (wreathBaseIncl (Cyc 2) 2))
          (0 + 1 + 2 * 0) (wreathDiagClass (Cyc 2) Nat.prime_two (0 + 1) 0 c) = 0 :=
  ⟨cycActSign_const_zmod Nat.prime_two (cycGen 2) 1,
    cycActSign_const_zmod Nat.prime_three (cycGen 3) 1,
    fun c ↦ res_base_wreathDiagClass_succ (Cyc 2) Nat.prime_two 0 0 c⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap
