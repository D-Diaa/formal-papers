module

public import PaperLib.RepresentationTheory.HeckeAlgebra.MonodromicHeckeAlgebroid

/-!
# Bar Involution, Bott–Samelson Generators, and Standard Pairings on Monodromic Hecke Algebroids

Given a Coxeter system `cs : CoxeterSystem M W` with simple reflections indexed by `B` and a right
`W`-action `MulAction Wᵐᵒᵖ O` on a type of monodromy parameters `O`, this module builds the bar
involution, Bott–Samelson / Kazhdan–Lusztig generators, and standard pairings on the monodromic
Hecke algebroid `IwahoriHeckeAlgebra.MonodromicHeckeAlgebroid cs`:

1. **Bar Involution and Bott–Samelson Generators**: the semilinear functorial involution
   `barInv cs L L'`, simple generators `klGenSimple cs L s`, word generators `klGenWord cs L u`
   (proved bar-invariant), and coefficients `klGenCoeff cs L u x`.
2. **Standard Forms and Biadjointness**: the $\mathbb{Z}[v, v^{-1}]$-bilinear form
   `bilinearForm cs L L'`, the sesquilinear diagonal pairing `stdForm cs L L'`, and the
   sesquilinear Soergel pairing `soergelForm cs L L'` satisfying exact `klGenSimple`-biadjointness.
3. **Concrete Rank-1 Examples**: explicit rank-1 ($A_1$) computations on `PUnit` and `Bool`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped LaurentPolynomial
open CoxeterSystem Finsupp LaurentPolynomial

namespace IwahoriHeckeAlgebra

/-! ### 1. Bar Involution and Kazhdan–Lusztig Bott–Samelson Generators -/

section BarAndKL

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The bar-inverted simple generator $\overline{H_s^L}$. -/
noncomputable def barGenSimple (L : O) (s : B) :
    MonodromicHeckeHom cs L (monAct L (cs.simple s)) :=
  let _ := Classical.decEq O
  if h : monAct L (cs.simple s) = L then
    stdH cs L (cs.simple s) + (v - vInv) • stdHOf cs 1 (by simp [h])
  else stdH cs L (cs.simple s)

/-- Definitional equality for `IwahoriHeckeAlgebra.barGenSimple`. -/
theorem barGenSimple_def (L : O) (s : B) :
    barGenSimple cs L s =
      let _ := Classical.decEq O
      if h : monAct L (cs.simple s) = L then
        stdH cs L (cs.simple s) + (v - vInv) • stdHOf cs 1 (by simp [h])
      else stdH cs L (cs.simple s) := by
  rfl

theorem barGenSimple_of_eq {L : O} {s : B} (h : monAct L (cs.simple s) = L) :
    barGenSimple cs L s = stdH cs L (cs.simple s) + (v - vInv) • stdHOf cs 1 (by simp [h]) := by
  classical
  simp [barGenSimple_def, h]

theorem barGenSimple_of_ne {L : O} {s : B} (h : monAct L (cs.simple s) ≠ L) :
    barGenSimple cs L s = stdH cs L (cs.simple s) := by
  classical
  simp [barGenSimple_def, h]

private theorem toFinsupp_barGenSimple_congr {A₁ A₂ : O} (h : A₁ = A₂) (s : B) :
    toFinsupp cs A₁ (monAct A₁ (cs.simple s)) (barGenSimple cs A₁ s) =
      toFinsupp cs A₂ (monAct A₂ (cs.simple s)) (barGenSimple cs A₂ s) := by
  subst h; rfl

private theorem comp_barGenSimple_stdH (L : O) (s : B) :
    heckeComp cs (barGenSimple cs L s) (stdH cs (monAct L (cs.simple s)) (cs.simple s)) =
      stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
        (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  by_cases h : monAct L (cs.simple s) = L
  · rw [barGenSimple_of_eq cs h, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      comp_simple_simple_of_eq cs h]
    apply toFinsupp_injective cs
    simp only [map_add, map_smul, toFinsupp_homCast, toFinsupp_stdHOf, toFinsupp_stdH,
      toFinsupp_comp_stdHOf_one_left]
    rw [add_right_comm, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, zero_add]
  · rw [barGenSimple_of_ne cs h, comp_simple_simple_of_ne cs h]

private theorem comp_stdH_barGenSimple (L : O) (s : B) :
    heckeComp cs (stdH cs L (cs.simple s)) (barGenSimple cs (monAct L (cs.simple s)) s) =
      stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
        (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  have hact : monAct (monAct L (cs.simple s)) (cs.simple s) = L := by
    rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
  by_cases h : monAct L (cs.simple s) = L
  · have h' : monAct (monAct L (cs.simple s)) (cs.simple s) = monAct L (cs.simple s) := by
      rw [hact, h]
    rw [barGenSimple_of_eq cs h', map_add, map_smul, comp_simple_simple_of_eq cs h]
    apply toFinsupp_injective cs
    simp only [map_add, map_smul, toFinsupp_homCast, toFinsupp_stdHOf, toFinsupp_stdH,
      toFinsupp_comp_stdHOf_one_right]
    rw [add_right_comm, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, zero_add]
  · have h' : monAct (monAct L (cs.simple s)) (cs.simple s) ≠ monAct L (cs.simple s) := by
      rw [hact]; exact ne_comm.mp h
    rw [barGenSimple_of_ne cs h', comp_simple_simple_of_ne cs h]

private theorem comp_barGenSimple_barGenSimple_of_eq {L : O} {s : B}
    (h : monAct L (cs.simple s) = L) :
    heckeComp cs (barGenSimple cs L s) (barGenSimple cs (monAct L (cs.simple s)) s) =
      (v - vInv) • homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one, h])
          (barGenSimple cs L s) +
        stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
          (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  have h' : monAct (monAct L (cs.simple s)) (cs.simple s) = monAct L (cs.simple s) := by
    rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one, h]
  rw [barGenSimple_of_eq cs h, barGenSimple_of_eq cs h']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    comp_simple_simple_of_eq cs h]
  apply toFinsupp_injective cs
  simp only [map_add, map_smul, toFinsupp_homCast, toFinsupp_stdHOf, toFinsupp_stdH,
    toFinsupp_comp_stdHOf_one_left, toFinsupp_comp_stdHOf_one_right, smul_add, smul_smul]
  rw [add_right_comm ((vInv - v) • _), ← add_smul, sub_add_sub_cancel, sub_self, zero_smul,
    zero_add]
  abel1

private theorem comp_barGenSimple_barGenSimple_of_ne {L : O} {s : B}
    (h : monAct L (cs.simple s) ≠ L) :
    heckeComp cs (barGenSimple cs L s) (barGenSimple cs (monAct L (cs.simple s)) s) =
      stdHOf cs (L := L) (L' := monAct (monAct L (cs.simple s)) (cs.simple s)) 1
        (by simp [← monAct_mul, cs.simple_mul_simple_self]) := by
  have h' : monAct (monAct L (cs.simple s)) (cs.simple s) ≠ monAct L (cs.simple s) := by
    rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]; exact ne_comm.mp h
  rw [barGenSimple_of_ne cs h, barGenSimple_of_ne cs h', comp_simple_simple_of_ne cs h]

private noncomputable def barGenWord (L : O) :
    (ω : List B) → MonodromicHeckeHom cs L (monAct L (cs.wordProd ω))
  | [] => homCast cs (by simp) (stdH cs L 1)
  | s :: ω =>
    homCast cs (by simp)
      (heckeComp cs (barGenSimple cs L s) (barGenWord (monAct L (cs.simple s)) ω))

private theorem barGenWord_nil (L : O) :
    barGenWord cs L [] = homCast cs (by simp) (stdH cs L 1) := by
  rfl

private theorem barGenWord_cons (L : O) (s : B) (ω : List B) :
    barGenWord cs L (s :: ω) =
      homCast cs (by simp)
        (heckeComp cs (barGenSimple cs L s) (barGenWord cs (monAct L (cs.simple s)) ω)) := by
  rfl

private theorem stdWord_congr_list {L : O} {u v : List B} (h : u = v) :
    stdWord cs L u = homCast cs (by rw [h]) (stdWord cs L v) := by
  subst h; simp

private theorem toFinsupp_barGenWord_congr {L₁ L₂ : O} (h : L₁ = L₂) (ω : List B) :
    toFinsupp cs L₁ (monAct L₁ (cs.wordProd ω)) (barGenWord cs L₁ ω) =
      toFinsupp cs L₂ (monAct L₂ (cs.wordProd ω)) (barGenWord cs L₂ ω) := by
  subst h; rfl

private theorem barGenWord_singleton (L : O) (s : B) :
    barGenWord cs L [s] = homCast cs (by simp) (barGenSimple cs L s) := by
  apply toFinsupp_injective cs
  rw [barGenWord_cons, toFinsupp_homCast, barGenWord_nil, heckeComp_homCast_right,
    toFinsupp_homCast, ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_right, toFinsupp_homCast]

private theorem barGenWord_append (L : O) (u w : List B) :
    barGenWord cs L (u ++ w) =
      homCast cs (by simp)
        (heckeComp cs (barGenWord cs L u) (barGenWord cs (monAct L (cs.wordProd u)) w)) := by
  induction u generalizing L with
  | nil =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have h0 : monAct L (1 : W) = monAct L (cs.wordProd ([] : List B)) := by simp
    rw [barGenWord_nil, comp_homCast_left_of_toFinsupp cs h0 (stdH cs L 1)
      (homCast cs (by simp) (barGenWord cs (monAct L (1 : W)) w))
      (barGenWord cs (monAct L (cs.wordProd [])) w)
      (by rw [toFinsupp_homCast, toFinsupp_barGenWord_congr cs h0]),
      ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_left, toFinsupp_homCast]
    exact toFinsupp_barGenWord_congr cs (monAct_one L).symm w
  | cons s u ih =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have hsu : monAct (monAct L (cs.simple s)) (cs.wordProd u) =
        monAct L (cs.wordProd (s :: u)) := by simp
    have hstep : barGenWord cs L ((s :: u) ++ w) =
        homCast cs (by simp)
          (heckeComp cs (barGenSimple cs L s)
            (barGenWord cs (monAct L (cs.simple s)) (u ++ w))) := by
      rfl
    rw [hstep, toFinsupp_homCast, ih (monAct L (cs.simple s)), heckeComp_homCast_right,
      toFinsupp_homCast, ← comp_assoc]
    rw [barGenWord_cons, comp_homCast_left_of_toFinsupp cs hsu
      (heckeComp cs (barGenSimple cs L s) (barGenWord cs (monAct L (cs.simple s)) u))
      (homCast cs (by rw [hsu])
        (barGenWord cs (monAct (monAct L (cs.simple s)) (cs.wordProd u)) w))
      (barGenWord cs (monAct L (cs.wordProd (s :: u))) w)
      (by rw [toFinsupp_homCast, toFinsupp_barGenWord_congr cs hsu]),
      heckeComp_homCast_right, toFinsupp_homCast]

private theorem barGenWord_mul_stdWord_reverse (L : O) (ω : List B) :
    heckeComp cs (barGenWord cs L ω) (stdWord cs (monAct L (cs.wordProd ω)) ω.reverse) =
      stdHOf cs (L := L)
        (L' := monAct (monAct L (cs.wordProd ω)) (cs.wordProd ω.reverse)) 1
        (by simp [← monAct_mul]) := by
  induction ω generalizing L with
  | nil =>
    apply toFinsupp_injective cs
    have h0 : monAct L (1 : W) = monAct L (cs.wordProd ([] : List B)) := by simp
    have h1 : monAct (monAct L (1 : W)) (cs.wordProd ([] : List B)) =
        monAct (monAct L (cs.wordProd [])) (cs.wordProd ([] : List B).reverse) := by simp
    rw [barGenWord_nil, comp_homCast_left_of_toFinsupp cs h0 (stdH cs L 1)
      (homCast cs h1 (stdWord cs (monAct L (1 : W)) []))
      (stdWord cs (monAct L (cs.wordProd [])) ([] : List B).reverse)
      (by
        rw [toFinsupp_homCast]
        change toFinsupp cs _ _ (stdWord cs (monAct L (1 : W)) []) =
          toFinsupp cs _ _ (stdWord cs (monAct L (cs.wordProd [])) [])
        exact toFinsupp_stdWord_congr cs h0 []),
      ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_left, stdWord_nil]
    simp only [toFinsupp_homCast, toFinsupp_stdH, toFinsupp_stdHOf]
  | cons s ω ih =>
    have hsu : monAct (monAct L (cs.simple s)) (cs.wordProd ω) =
        monAct L (cs.wordProd (s :: ω)) := by simp
    rw [barGenWord_cons, stdWord_congr_list cs List.reverse_cons, heckeComp_homCast_right]
    have h1 := comp_homCast_left_of_toFinsupp cs hsu
      (heckeComp cs (barGenSimple cs L s) (barGenWord cs (monAct L (cs.simple s)) ω))
      (homCast cs (by rw [hsu])
        (stdWord cs (monAct (monAct L (cs.simple s)) (cs.wordProd ω)) (ω.reverse ++ [s])))
      (stdWord cs (monAct L (cs.wordProd (s :: ω))) (ω.reverse ++ [s]))
      (by rw [toFinsupp_homCast, toFinsupp_stdWord_congr cs hsu])
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast, h1, toFinsupp_stdHOf, heckeComp_homCast_right, toFinsupp_homCast,
      stdWord_append, heckeComp_homCast_right, toFinsupp_homCast, comp_assoc,
      ← comp_assoc cs (barGenWord cs (monAct L (cs.simple s)) ω), ih (monAct L (cs.simple s))]
    have hL : monAct (monAct (monAct L (cs.simple s)) (cs.wordProd ω)) (cs.wordProd ω.reverse) =
        monAct L (cs.simple s) := by simp [← monAct_mul, cs.wordProd_reverse]
    have h2 := comp_homCast_left_of_toFinsupp cs hL.symm
      (stdHOf cs 1 (cs.one_mem_monodromyHom (monAct L (cs.simple s))))
      (homCast cs (by rw [hL]) (stdWord cs (monAct L (cs.simple s)) [s]))
      (stdWord cs (monAct (monAct (monAct L (cs.simple s)) (cs.wordProd ω))
        (cs.wordProd ω.reverse)) [s])
      (by rw [toFinsupp_homCast, toFinsupp_stdWord_congr cs hL.symm])
    have hs1 :
        stdHOf cs (L := monAct L (cs.simple s))
          (L' := monAct (monAct (monAct L (cs.simple s)) (cs.wordProd ω))
            (cs.wordProd ω.reverse)) 1 (by simp [← monAct_mul]) =
        homCast cs hL.symm (stdHOf cs 1 (cs.one_mem_monodromyHom (monAct L (cs.simple s)))) := by
      rw [homCast_stdHOf]
    rw [hs1, h2, heckeComp_stdHOf_one_left,
      stdWord_of_isReduced cs _ (by simp [CoxeterSystem.IsReduced]),
      heckeComp_homCast_right, toFinsupp_homCast, cs.wordProd_singleton, comp_barGenSimple_stdH,
      toFinsupp_stdHOf]

private theorem stdWord_reverse_mul_barGenWord (L : O) (ω : List B) :
    heckeComp cs (stdWord cs L ω.reverse) (barGenWord cs (monAct L (cs.wordProd ω.reverse)) ω) =
      stdHOf cs (L := L)
        (L' := monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd ω)) 1
        (by simp [← monAct_mul]) := by
  induction ω generalizing L with
  | nil =>
    apply toFinsupp_injective cs
    have h0 : monAct L (1 : W) = monAct L (cs.wordProd ([] : List B).reverse) := by simp
    have h1 : stdWord cs L ([] : List B).reverse = homCast cs (by simp) (stdH cs L 1) :=
      stdWord_nil cs L
    rw [h1, comp_homCast_left_of_toFinsupp cs h0 (stdH cs L 1)
      (homCast cs (by simp) (barGenWord cs (monAct L (1 : W)) []))
      (barGenWord cs (monAct L (cs.wordProd ([] : List B).reverse)) [])
      (by rw [toFinsupp_homCast]; exact toFinsupp_barGenWord_congr cs h0 []),
      ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_left, barGenWord_nil]
    simp only [toFinsupp_homCast, toFinsupp_stdH, toFinsupp_stdHOf]
  | cons s ω ih =>
    have hrev : monAct L (cs.wordProd (ω.reverse ++ [s])) =
        monAct L (cs.wordProd (s :: ω).reverse) := by
      rw [List.reverse_cons]
    have hL : monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s]) =
        monAct L (cs.wordProd (ω.reverse ++ [s])) := by simp
    apply toFinsupp_injective cs
    rw [stdWord_congr_list cs List.reverse_cons,
      comp_homCast_left_of_toFinsupp cs hrev
        (stdWord cs L (ω.reverse ++ [s]))
        (homCast cs (by rw [hrev])
          (barGenWord cs (monAct L (cs.wordProd (ω.reverse ++ [s]))) (s :: ω)))
        (barGenWord cs (monAct L (cs.wordProd (s :: ω).reverse)) (s :: ω))
        (by rw [toFinsupp_homCast, toFinsupp_barGenWord_congr cs hrev]),
      heckeComp_homCast_right, toFinsupp_homCast]
    rw [stdWord_append, comp_homCast_left_of_toFinsupp cs hL
      (heckeComp cs (stdWord cs L ω.reverse) (stdWord cs (monAct L (cs.wordProd ω.reverse)) [s]))
      (homCast cs (by rw [hL]) (barGenWord cs (monAct (monAct L (cs.wordProd ω.reverse))
        (cs.wordProd [s])) (s :: ω)))
      (barGenWord cs (monAct L (cs.wordProd (ω.reverse ++ [s]))) (s :: ω))
      (by rw [toFinsupp_homCast, toFinsupp_barGenWord_congr cs hL])]
    rw [heckeComp_homCast_right, toFinsupp_homCast, barGenWord_cons, heckeComp_homCast_right,
      toFinsupp_homCast, comp_assoc, ← comp_assoc cs (stdWord cs _ [s]),
      stdWord_of_isReduced cs (monAct L (cs.wordProd ω.reverse))
        (by simp [CoxeterSystem.IsReduced] : cs.IsReduced [s])]
    have hs1 : stdH cs (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s]) =
        homCast cs (by simp) (stdH cs (monAct L (cs.wordProd ω.reverse)) (cs.simple s)) := by
      apply toFinsupp_injective cs; simp
    have hss : monAct (monAct L (cs.wordProd ω.reverse)) (cs.simple s) =
        monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s]) := by simp
    rw [hs1, comp_homCast_left_of_toFinsupp cs hss (stdH cs _ (cs.simple s))
      (homCast cs (by rw [hss]) (barGenSimple cs (monAct (monAct L (cs.wordProd ω.reverse))
        (cs.simple s)) s))
      (barGenSimple cs (monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s])) s)
      (by rw [toFinsupp_homCast]; exact toFinsupp_barGenSimple_congr cs hss s)]
    have h_s2 : heckeComp cs (stdH cs (monAct L (cs.wordProd ω.reverse)) (cs.simple s))
        (homCast cs (by rw [hss])
          (barGenSimple cs (monAct (monAct L (cs.wordProd ω.reverse)) (cs.simple s)) s)) =
        homCast cs (by simp [← monAct_mul])
          (stdHOf cs 1 (cs.one_mem_monodromyHom (monAct L (cs.wordProd ω.reverse)))) := by
      rw [heckeComp_homCast_right, comp_stdH_barGenSimple]
      apply toFinsupp_injective cs; simp
    rw [h_s2, comp_homCast_left_of_toFinsupp cs (by
        simp [← monAct_mul] :
        monAct L (cs.wordProd ω.reverse) =
          monAct (monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s])) (cs.simple s))
      (stdHOf cs 1 (cs.one_mem_monodromyHom (monAct L (cs.wordProd ω.reverse))))
      (homCast cs (by simp [← monAct_mul])
        (barGenWord cs (monAct L (cs.wordProd ω.reverse)) ω))
      (barGenWord cs
        (monAct (monAct (monAct L (cs.wordProd ω.reverse)) (cs.wordProd [s])) (cs.simple s)) ω)
      (by
        rw [toFinsupp_homCast]
        exact toFinsupp_barGenWord_congr cs (by simp [← monAct_mul]) ω)]
    rw [heckeComp_homCast_right, heckeComp_homCast_right, toFinsupp_homCast,
      heckeComp_stdHOf_one_left, ih L,
      toFinsupp_stdHOf, toFinsupp_stdHOf]

private theorem barGenWord_eq_of_isReduced (L : O) {ω ω' : List B}
    (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω') (hprod : cs.wordProd ω = cs.wordProd ω') :
    barGenWord cs L ω = homCast cs (by rw [hprod]) (barGenWord cs L ω') := by
  have hL : monAct L (cs.wordProd ω) = monAct L (cs.wordProd ω') := by rw [hprod]
  let S₁ := stdWord cs (monAct L (cs.wordProd ω)) ω.reverse
  let S₂ := stdWord cs (monAct L (cs.wordProd ω')) ω'.reverse
  have hS : toFinsupp cs (monAct L (cs.wordProd ω)) _ S₁ =
      toFinsupp cs (monAct L (cs.wordProd ω')) _ S₂ := by
    simp only [S₁, S₂, stdWord_of_isReduced cs _ hω.reverse, stdWord_of_isReduced cs _ hω'.reverse,
      toFinsupp_stdH, cs.wordProd_reverse, hprod]
  have hrev1 : monAct (monAct L (cs.wordProd ω)) (cs.wordProd ω.reverse) = L := by
    simp [← monAct_mul, cs.wordProd_reverse]
  have hrev2 : monAct (monAct L (cs.wordProd ω')) (cs.wordProd ω'.reverse) = L := by
    simp [← monAct_mul, cs.wordProd_reverse]
  let S₂' := homCast cs hrev2 S₂
  have hl1 : heckeComp cs (homCast cs hL (barGenWord cs L ω)) S₂' =
      stdHOf cs 1 (cs.one_mem_monodromyHom L) := by
    rw [comp_homCast_left_of_toFinsupp cs hL (barGenWord cs L ω) (homCast cs hrev1 S₁) S₂'
      (by simp only [S₂', toFinsupp_homCast]; exact hS)]
    rw [heckeComp_homCast_right, barGenWord_mul_stdWord_reverse, homCast_stdHOf]
  have hl2 : heckeComp cs S₂' (barGenWord cs L ω') =
      stdHOf cs 1 (cs.one_mem_monodromyHom (monAct L (cs.wordProd ω'))) := by
    have htmp := comp_homCast_left_of_toFinsupp cs hrev2 S₂
      (homCast cs (by rw [hrev2])
        (barGenWord cs (monAct (monAct L (cs.wordProd ω')) (cs.wordProd ω'.reverse)) ω'))
      (barGenWord cs L ω')
      (by rw [toFinsupp_homCast]; exact toFinsupp_barGenWord_congr cs hrev2 ω')
    apply toFinsupp_injective cs
    rw [show S₂' = homCast cs hrev2 S₂ from rfl, htmp, heckeComp_homCast_right, toFinsupp_homCast,
      stdWord_reverse_mul_barGenWord, toFinsupp_stdHOf, toFinsupp_stdHOf]
  apply toFinsupp_injective cs
  rw [toFinsupp_homCast]
  calc toFinsupp cs L _ (barGenWord cs L ω)
      = toFinsupp cs L _ (homCast cs hL (barGenWord cs L ω)) := (toFinsupp_homCast cs hL _).symm
    _ = toFinsupp cs L _ (heckeComp cs (homCast cs hL (barGenWord cs L ω))
          (stdHOf cs 1 (cs.one_mem_monodromyHom _))) := by rw [heckeComp_stdHOf_one_right]
    _ = toFinsupp cs L _ (heckeComp cs (homCast cs hL (barGenWord cs L ω))
          (heckeComp cs S₂' (barGenWord cs L ω'))) := by rw [hl2]
    _ = toFinsupp cs L _ (heckeComp cs (heckeComp cs (homCast cs hL (barGenWord cs L ω)) S₂')
          (barGenWord cs L ω')) := by rw [comp_assoc]
    _ = toFinsupp cs L _ (barGenWord cs L ω') := by rw [hl1, heckeComp_stdHOf_one_left]

private noncomputable def barGenBasis {L L' : O} (x : W) (hx : x ∈ cs.monodromyHom L L') :
    MonodromicHeckeHom cs L L' :=
  homCast cs
    (by rw [← (cs.exists_isReduced x).choose_spec.2, (cs.mem_monodromyHom_iff L L' x).mp hx])
    (barGenWord cs L (cs.exists_isReduced x).choose)

private theorem barGenBasis_eq_barGenWord {L L' : O} {x : W} (hx : x ∈ cs.monodromyHom L L')
    {ω : List B} (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = x) :
    barGenBasis cs x hx =
      homCast cs (by rw [hprod, (cs.mem_monodromyHom_iff L L' x).mp hx])
        (barGenWord cs L ω) := by
  have hspec := (cs.exists_isReduced x).choose_spec
  rw [barGenBasis, barGenWord_eq_of_isReduced cs L hspec.1 hω (hspec.2.symm.trans hprod.symm),
    homCast_trans]

/-- The $\mathbb{Z}$-linear bar involution $\overline{(-)}$ on `MonodromicHeckeHom cs L L'`. -/
noncomputable def barInv (L L' : O) :
    MonodromicHeckeHom cs L L' →+ MonodromicHeckeHom cs L L' where
  toFun f := f.sum fun x c ↦ LaurentPolynomial.invert c • barGenBasis cs x.1 x.2
  map_zero' := by simp
  map_add' f g := by
    classical
    rw [Finsupp.sum_add_index'] <;> simp [add_smul]

private theorem barInv_apply {L L' : O} (f : MonodromicHeckeHom cs L L') :
    barInv cs L L' f = f.sum fun x c ↦ LaurentPolynomial.invert c • barGenBasis cs x.1 x.2 :=
  rfl

private theorem barInv_stdHOf {L L' : O} (x : W) (hx : x ∈ cs.monodromyHom L L') :
    barInv cs L L' (stdHOf cs x hx) = barGenBasis cs x hx := by
  rw [barInv_apply, stdHOf_def, Finsupp.sum_single_index (by simp), map_one, one_smul]

private theorem barInv_stdH (L : O) (w : W) :
    barInv cs L (monAct L w) (stdH cs L w) =
      barGenBasis cs w ((cs.mem_monodromyHom_iff L (monAct L w) w).mpr rfl) := by
  rw [← stdHOf_monAct, barInv_stdHOf]

@[simp]
theorem barInv_smul {L L' : O} (c : ℤ[T;T⁻¹]) (f : MonodromicHeckeHom cs L L') :
    barInv cs L L' (c • f) = LaurentPolynomial.invert c • barInv cs L L' f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | single x a =>
    rw [barInv_apply, barInv_apply, Finsupp.smul_single, smul_eq_mul,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_mul, smul_smul]

@[simp]
theorem barInv_homCast {L L₁ L₂ : O} (h : L₁ = L₂) (f : MonodromicHeckeHom cs L L₁) :
    barInv cs L L₂ (homCast cs h f) = homCast cs h (barInv cs L L₁ f) := by
  subst h; rw [homCast_rfl, homCast_rfl]

@[simp]
theorem barInv_stdHOf_one (L : O) :
    barInv cs L L (stdHOf cs 1 (cs.one_mem_monodromyHom L)) =
      stdHOf cs 1 (cs.one_mem_monodromyHom L) := by
  rw [barInv_stdHOf, barGenBasis_eq_barGenWord cs _ (by simp [CoxeterSystem.IsReduced])
    cs.wordProd_nil, barGenWord_nil]
  apply toFinsupp_injective cs; simp

theorem barInv_stdH_one (L : O) :
    barInv cs L (monAct L 1) (stdH cs L 1) = stdH cs L 1 := by
  have h1 : monAct L (1 : W) = L := monAct_one L
  have hcast : stdH cs L 1 = homCast cs h1.symm (stdHOf cs 1 (cs.one_mem_monodromyHom L)) := by
    apply toFinsupp_injective cs; simp
  rw [hcast, barInv_homCast, barInv_stdHOf_one, ← hcast]

private theorem barGenBasis_simple (L : O) (s : B) :
    barGenBasis cs (cs.simple s)
        ((cs.mem_monodromyHom_iff L (monAct L (cs.simple s)) _).mpr rfl) =
      barGenSimple cs L s := by
  rw [barGenBasis_eq_barGenWord cs _ (by simp [CoxeterSystem.IsReduced]) (cs.wordProd_singleton s),
    barGenWord_singleton, homCast_trans, homCast_rfl]

theorem barInv_simple_of_eq {L : O} {s : B} (h : monAct L (cs.simple s) = L) :
    barInv cs L (monAct L (cs.simple s)) (stdH cs L (cs.simple s)) =
      stdH cs L (cs.simple s) + (v - vInv) • stdHOf cs 1 (by simp [h]) := by
  rw [barInv_stdH, barGenBasis_simple, barGenSimple_of_eq cs h]

theorem barInv_simple_of_ne {L : O} {s : B} (h : monAct L (cs.simple s) ≠ L) :
    barInv cs L (monAct L (cs.simple s)) (stdH cs L (cs.simple s)) =
      stdH cs L (cs.simple s) := by
  rw [barInv_stdH, barGenBasis_simple, barGenSimple_of_ne cs h]

private theorem barGenBasis_mul_simple_of_not_isRightDescent {L L' : O} {x : W}
    (hx : x ∈ cs.monodromyHom L L') {s : B} (hs : ¬cs.IsRightDescent x s) :
    barGenBasis cs (x * cs.simple s) (by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]) =
      heckeComp cs (barGenBasis cs x hx) (barGenSimple cs L' s) := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced x
  have hred : cs.IsReduced (ω ++ [s]) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hprod,
      cs.not_isRightDescent_iff.mp hs, hprod, hω.eq, List.length_append, List.length_singleton]
  have hprod' : cs.wordProd (ω ++ [s]) = x * cs.simple s := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hprod]
  have hL : monAct L (cs.wordProd ω) = L' := by
    rw [← hprod, (cs.mem_monodromyHom_iff L L' x).mp hx]
  rw [barGenBasis_eq_barGenWord cs _ hred hprod', barGenWord_append,
    barGenBasis_eq_barGenWord cs hx hω hprod.symm, barGenWord_singleton]
  apply toFinsupp_injective cs
  rw [toFinsupp_homCast, toFinsupp_homCast, heckeComp_homCast_right, toFinsupp_homCast,
    comp_homCast_left_of_toFinsupp cs hL (barGenWord cs L ω)
      (homCast cs (by rw [hL]) (barGenSimple cs (monAct L (cs.wordProd ω)) s))
      (barGenSimple cs L' s)
      (by rw [toFinsupp_homCast]; exact toFinsupp_barGenSimple_congr cs hL s),
    heckeComp_homCast_right, toFinsupp_homCast]

private theorem barInv_mulSimpleRight_stdHOf {L L' : O} {x : W} (hx : x ∈ cs.monodromyHom L L')
    (s : B) :
    barInv cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s (stdHOf cs x hx)) =
      heckeComp cs (barGenBasis cs x hx) (barGenSimple cs L' s) := by
  by_cases hd : cs.IsRightDescent x s
  · let x' := x * cs.simple s
    have hnd : ¬cs.IsRightDescent x' s := cs.isRightDescent_iff_not_isRightDescent_mul.mp hd
    have hx' : x' ∈ cs.monodromyHom L (monAct L' (cs.simple s)) := by
      rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]
    have hxx' : x' * cs.simple s = x := by simp [x', cs.simple_mul_simple_cancel_right]
    have hact : monAct (monAct L' (cs.simple s)) (cs.simple s) = L' := by
      rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
    have hbar_x : barGenBasis cs x hx =
        homCast cs hact
          (heckeComp cs (barGenBasis cs x' hx') (barGenSimple cs (monAct L' (cs.simple s)) s)) := by
      have hmul := barGenBasis_mul_simple_of_not_isRightDescent cs hx' hnd
      apply toFinsupp_injective cs
      rw [toFinsupp_homCast, ← hmul]
      have hcongr {u₁ u₂ : W} {A₁ A₂ : O} (hu : u₁ = u₂) (hA : A₁ = A₂)
          (h1 : u₁ ∈ cs.monodromyHom L A₁) (h2 : u₂ ∈ cs.monodromyHom L A₂) :
          toFinsupp cs L A₁ (barGenBasis cs u₁ h1) =
            toFinsupp cs L A₂ (barGenBasis cs u₂ h2) := by
        subst hu hA; rfl
      exact hcongr hxx'.symm hact.symm hx _
    by_cases hstab : monAct L' (cs.simple s) = L'
    · rw [mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hx hd hstab, map_add, barInv_smul,
        map_sub, invert_vInv, invert_v, barInv_stdHOf, barInv_stdHOf]
      have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) =
          monAct L' (cs.simple s) := by
        rw [hact, hstab]
      apply toFinsupp_injective cs
      rw [hbar_x, comp_homCast_left_of_toFinsupp cs hact
        (heckeComp cs (barGenBasis cs x' hx') (barGenSimple cs (monAct L' (cs.simple s)) s))
        (homCast cs (by rw [hact])
          (barGenSimple cs (monAct (monAct L' (cs.simple s)) (cs.simple s)) s))
        (barGenSimple cs L' s)
        (by rw [toFinsupp_homCast]; exact toFinsupp_barGenSimple_congr cs hact s),
        heckeComp_homCast_right, toFinsupp_homCast, comp_assoc,
        comp_barGenSimple_barGenSimple_of_eq cs hstab']
      simp only [map_add, map_smul, heckeComp_homCast_right, toFinsupp_homCast,
        toFinsupp_comp_stdHOf_one_right]
      congr 2
      rw [← toFinsupp_homCast cs hact, ← hbar_x]
      rw [barGenBasis, barGenBasis, toFinsupp_homCast, toFinsupp_homCast]
    · rw [mulSimpleRight_stdHOf_of_isRightDescent_of_ne cs hx hd hstab, barInv_stdHOf]
      have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) ≠
          monAct L' (cs.simple s) := by
        rw [hact]; exact ne_comm.mp hstab
      apply toFinsupp_injective cs
      rw [hbar_x, comp_homCast_left_of_toFinsupp cs hact
        (heckeComp cs (barGenBasis cs x' hx') (barGenSimple cs (monAct L' (cs.simple s)) s))
        (homCast cs (by rw [hact])
          (barGenSimple cs (monAct (monAct L' (cs.simple s)) (cs.simple s)) s))
        (barGenSimple cs L' s)
        (by rw [toFinsupp_homCast]; exact toFinsupp_barGenSimple_congr cs hact s),
        heckeComp_homCast_right, toFinsupp_homCast, comp_assoc,
        comp_barGenSimple_barGenSimple_of_ne cs hstab', toFinsupp_comp_stdHOf_one_right]
  · rw [mulSimpleRight_stdHOf_of_not_isRightDescent cs hx hd, barInv_stdHOf]
    exact barGenBasis_mul_simple_of_not_isRightDescent cs hx hd

private theorem barInv_mulSimpleRight {L L' : O} (f : MonodromicHeckeHom cs L L') (s : B) :
    barInv cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s f) =
      heckeComp cs (barInv cs L L' f) (barGenSimple cs L' s) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single x c =>
    have hx : x.1 ∈ cs.monodromyHom L L' := x.2
    have hsin : Finsupp.single x c = c • stdHOf cs x.1 hx := by
      rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsin, map_smul, barInv_smul, barInv_smul, map_smul, LinearMap.smul_apply]
    congr 1
    rw [barInv_mulSimpleRight_stdHOf, barInv_stdHOf]

@[simp]
theorem barInv_comp {L L' L'' : O} (f : MonodromicHeckeHom cs L L')
    (g : MonodromicHeckeHom cs L' L'') :
    barInv cs L L'' (heckeComp cs f g) = heckeComp cs (barInv cs L L' f) (barInv cs L' L'' g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single y c =>
    rcases y with ⟨y, hy⟩
    have hsin : Finsupp.single (⟨y, hy⟩ : HBasis cs L' L'') c = c • stdHOf cs y hy := by
      rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsin, map_smul, barInv_smul, barInv_smul, map_smul]; congr 1
    clear hsin c
    induction hn : cs.length y using Nat.strong_induction_on generalizing L'' y with
    | _ n ih =>
      by_cases hy1 : y = 1
      · subst hy1
        have hL'' : L' = L'' :=
          (monAct_one L').symm.trans ((cs.mem_monodromyHom_iff L' L'' 1).mp hy)
        subst hL''; simp
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hy1
      let y' := y * cs.simple j
      have hnj : ¬cs.IsRightDescent y' j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hy' : y' ∈ cs.monodromyHom L' (monAct L'' (cs.simple j)) := by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L' L'' y).mp hy]
      have hlt : cs.length y' < n := by rw [← hn]; exact hj
      have hcast : monAct (monAct L'' (cs.simple j)) (cs.simple j) = L'' := by
        rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
      have hstep : stdHOf cs y hy =
          homCast cs hcast
            (mulSimpleRight cs L' (monAct L'' (cs.simple j)) j (stdHOf cs y' hy')) := by
        apply toFinsupp_injective cs
        rw [toFinsupp_homCast, mulSimpleRight_stdHOf_of_not_isRightDescent cs hy' hnj,
          toFinsupp_stdHOf, toFinsupp_stdHOf, cs.simple_mul_simple_cancel_right]
      rw [hstep, heckeComp_homCast_right, barInv_homCast, barInv_homCast, ← mulSimpleRight_comp,
        barInv_mulSimpleRight, ih _ hlt y' hy' rfl, barInv_mulSimpleRight,
        comp_assoc, heckeComp_homCast_right]

@[simp]
theorem barInv_barInv {L L' : O} (f : MonodromicHeckeHom cs L L') :
    barInv cs L L' (barInv cs L L' f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x c =>
    rcases x with ⟨x, hx⟩
    have hsin : Finsupp.single (⟨x, hx⟩ : HBasis cs L L') c = c • stdHOf cs x hx := by
      rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsin, barInv_smul, barInv_smul, LaurentPolynomial.involutive_invert]; congr 1
    clear hsin c
    induction hn : cs.length x using Nat.strong_induction_on generalizing L' x with
    | _ n ih =>
      by_cases hx1 : x = 1
      · subst hx1
        have hL' : L = L' := (monAct_one L).symm.trans ((cs.mem_monodromyHom_iff L L' 1).mp hx)
        subst hL'; simp
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hx1
      let x' := x * cs.simple j
      have hnj : ¬cs.IsRightDescent x' j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hx' : x' ∈ cs.monodromyHom L (monAct L' (cs.simple j)) := by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]
      have hlt : cs.length x' < n := by rw [← hn]; exact hj
      have hcast : monAct (monAct L' (cs.simple j)) (cs.simple j) = L' := by
        rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
      have hstep : stdHOf cs x hx =
          homCast cs hcast
            (heckeComp cs (stdHOf cs x' hx')
              (stdH cs (monAct L' (cs.simple j)) (cs.simple j))) := by
        rw [heckeComp_simple_right]
        apply toFinsupp_injective cs
        rw [toFinsupp_homCast, mulSimpleRight_stdHOf_of_not_isRightDescent cs hx' hnj,
          toFinsupp_stdHOf, toFinsupp_stdHOf, cs.simple_mul_simple_cancel_right]
      rw [hstep, barInv_homCast, barInv_comp, barInv_homCast, barInv_comp,
        ih _ hlt x' hx' rfl]
      congr 2
      by_cases hstab :
          monAct (monAct L' (cs.simple j)) (cs.simple j) = monAct L' (cs.simple j)
      · rw [barInv_simple_of_eq cs hstab, map_add, barInv_smul, map_sub, invert_v, invert_vInv,
          barInv_simple_of_eq cs hstab]
        have h1 : barInv cs (monAct L' (cs.simple j))
            (monAct (monAct L' (cs.simple j)) (cs.simple j))
            (stdHOf cs 1 (by simp [hstab])) = stdHOf cs 1 (by simp [hstab]) := by
          have hc : stdHOf cs 1 (by simp [hstab] :
              (1 : W) ∈ cs.monodromyHom (monAct L' (cs.simple j))
                (monAct (monAct L' (cs.simple j)) (cs.simple j))) =
              homCast cs hstab.symm (stdHOf cs 1 (cs.one_mem_monodromyHom _)) := by
            rw [homCast_stdHOf]
          rw [hc, barInv_homCast, barInv_stdHOf_one]
        rw [h1, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
      · rw [barInv_simple_of_ne cs hstab, barInv_simple_of_ne cs hstab]

/-- Uniqueness of the bar involution: any family of `LaurentPolynomial.invert`-semilinear additive
maps compatible with composition that fixes `stdH cs L 1` and agrees with `barGenSimple` on simple
generators coincides with `barInv cs`. -/
theorem barInv_unique
    (φ : (L L' : O) → MonodromicHeckeHom cs L L' →+ MonodromicHeckeHom cs L L')
    (hsmul : ∀ {L L' : O} (c : ℤ[T;T⁻¹]) (f : MonodromicHeckeHom cs L L'),
      φ L L' (c • f) = LaurentPolynomial.invert c • φ L L' f)
    (hcomp : ∀ {L L' L'' : O} (f : MonodromicHeckeHom cs L L')
      (g : MonodromicHeckeHom cs L' L''),
      φ L L'' (heckeComp cs f g) = heckeComp cs (φ L L' f) (φ L' L'' g))
    (hone : ∀ (L : O), φ L (monAct L 1) (stdH cs L 1) = stdH cs L 1)
    (hsimple : ∀ (L : O) (s : B),
      φ L (monAct L (cs.simple s)) (stdH cs L (cs.simple s)) = barGenSimple cs L s)
    {L L' : O} (f : MonodromicHeckeHom cs L L') :
    φ L L' f = barInv cs L L' f := by
  have hcast_φ : ∀ {A A₁ A₂ : O} (h : A₁ = A₂) (g : MonodromicHeckeHom cs A A₁),
      φ A A₂ (homCast cs h g) = homCast cs h (φ A A₁ g) := by
    intro A A₁ A₂ h g; subst h; rw [homCast_rfl, homCast_rfl]
  have honeOf : ∀ (A : O),
      φ A A (stdHOf cs 1 (cs.one_mem_monodromyHom A)) =
        stdHOf cs 1 (cs.one_mem_monodromyHom A) := by
    intro A
    have h1 : monAct A (1 : W) = A := monAct_one A
    have hcast : stdHOf cs 1 (cs.one_mem_monodromyHom A) = homCast cs h1 (stdH cs A 1) := by
      apply toFinsupp_injective cs; simp
    rw [hcast, hcast_φ, hone]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x c =>
    rcases x with ⟨x, hx⟩
    have hsin : Finsupp.single (⟨x, hx⟩ : HBasis cs L L') c = c • stdHOf cs x hx := by
      rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsin, hsmul, barInv_smul]; congr 1
    clear hsin c
    induction hn : cs.length x using Nat.strong_induction_on generalizing L' x with
    | _ n ih =>
      by_cases hx1 : x = 1
      · subst hx1
        have hL' : L = L' := (monAct_one L).symm.trans ((cs.mem_monodromyHom_iff L L' 1).mp hx)
        subst hL'
        rw [honeOf, barInv_stdHOf_one]
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hx1
      let x' := x * cs.simple j
      have hnj : ¬cs.IsRightDescent x' j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hx' : x' ∈ cs.monodromyHom L (monAct L' (cs.simple j)) := by
        rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x).mp hx]
      have hlt : cs.length x' < n := by rw [← hn]; exact hj
      have hcast : monAct (monAct L' (cs.simple j)) (cs.simple j) = L' := by
        rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
      have hstep : stdHOf cs x hx =
          homCast cs hcast
            (heckeComp cs (stdHOf cs x' hx')
              (stdH cs (monAct L' (cs.simple j)) (cs.simple j))) := by
        rw [heckeComp_simple_right]
        apply toFinsupp_injective cs
        rw [toFinsupp_homCast, mulSimpleRight_stdHOf_of_not_isRightDescent cs hx' hnj,
          toFinsupp_stdHOf, toFinsupp_stdHOf, cs.simple_mul_simple_cancel_right]
      rw [hstep, hcast_φ, hcomp, barInv_homCast, barInv_comp, ih _ hlt x' hx' rfl, hsimple,
        barInv_stdH, barGenBasis_simple]

/-- The simple Bott–Samelson / Kazhdan–Lusztig generator $\underline{H}_s^L$. -/
noncomputable def klGenSimple (L : O) (s : B) :
    MonodromicHeckeHom cs L (monAct L (cs.simple s)) :=
  let _ := Classical.decEq O
  if h : monAct L (cs.simple s) = L then
    stdH cs L (cs.simple s) + v • stdHOf cs 1 (by simp [h])
  else stdH cs L (cs.simple s)

/-- Definitional equality for `IwahoriHeckeAlgebra.klGenSimple`. -/
theorem klGenSimple_def (L : O) (s : B) :
    klGenSimple cs L s =
      let _ := Classical.decEq O
      if h : monAct L (cs.simple s) = L then
        stdH cs L (cs.simple s) + v • stdHOf cs 1 (by simp [h])
      else stdH cs L (cs.simple s) := by
  rfl

theorem klGenSimple_of_eq {L : O} {s : B} (h : monAct L (cs.simple s) = L) :
    klGenSimple cs L s = stdH cs L (cs.simple s) + v • stdHOf cs 1 (by simp [h]) := by
  classical
  simp [klGenSimple_def, h]

theorem klGenSimple_of_ne {L : O} {s : B} (h : monAct L (cs.simple s) ≠ L) :
    klGenSimple cs L s = stdH cs L (cs.simple s) := by
  classical
  simp [klGenSimple_def, h]

@[simp]
theorem barInv_klGenSimple (L : O) (s : B) :
    barInv cs L (monAct L (cs.simple s)) (klGenSimple cs L s) = klGenSimple cs L s := by
  by_cases h : monAct L (cs.simple s) = L
  · rw [klGenSimple_of_eq cs h, map_add, barInv_smul, invert_v, barInv_simple_of_eq cs h]
    have h1 : barInv cs L (monAct L (cs.simple s)) (stdHOf cs 1 (by simp [h])) =
        stdHOf cs 1 (by simp [h]) := by
      have hc : stdHOf cs 1 (by simp [h] :
          (1 : W) ∈ cs.monodromyHom L (monAct L (cs.simple s))) =
          homCast cs h.symm (stdHOf cs 1 (cs.one_mem_monodromyHom L)) := by
        rw [homCast_stdHOf]
      rw [hc, barInv_homCast, barInv_stdHOf_one]
    rw [h1, add_assoc, ← add_smul, sub_add_cancel]
  · rw [klGenSimple_of_ne cs h, barInv_simple_of_ne cs h]

/-- The Bott–Samelson element $\underline{H}_{\underline{u}}^L$ attached to `u : List B`. -/
noncomputable def klGenWord (L : O) :
    (u : List B) → MonodromicHeckeHom cs L (monAct L (cs.wordProd u))
  | [] => homCast cs (by simp) (stdH cs L 1)
  | s :: u =>
    homCast cs (by simp)
      (heckeComp cs (klGenSimple cs L s) (klGenWord (monAct L (cs.simple s)) u))

theorem klGenWord_nil (L : O) :
    klGenWord cs L [] = homCast cs (by simp) (stdH cs L 1) := by
  rfl

theorem klGenWord_cons (L : O) (s : B) (u : List B) :
    klGenWord cs L (s :: u) =
      homCast cs (by simp)
        (heckeComp cs (klGenSimple cs L s) (klGenWord cs (monAct L (cs.simple s)) u)) := by
  rfl

private theorem toFinsupp_klGenWord_congr {L₁ L₂ : O} (h : L₁ = L₂) (u : List B) :
    toFinsupp cs L₁ (monAct L₁ (cs.wordProd u)) (klGenWord cs L₁ u) =
      toFinsupp cs L₂ (monAct L₂ (cs.wordProd u)) (klGenWord cs L₂ u) := by
  subst h; rfl

theorem klGenWord_singleton (L : O) (s : B) :
    klGenWord cs L [s] = homCast cs (by simp) (klGenSimple cs L s) := by
  apply toFinsupp_injective cs
  rw [klGenWord_cons, toFinsupp_homCast, klGenWord_nil, heckeComp_homCast_right, toFinsupp_homCast,
    ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_right, toFinsupp_homCast]

theorem klGenWord_append (L : O) (u w : List B) :
    klGenWord cs L (u ++ w) =
      homCast cs (by simp)
        (heckeComp cs (klGenWord cs L u) (klGenWord cs (monAct L (cs.wordProd u)) w)) := by
  induction u generalizing L with
  | nil =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have h0 : monAct L (1 : W) = monAct L (cs.wordProd ([] : List B)) := by simp
    rw [klGenWord_nil, comp_homCast_left_of_toFinsupp cs h0 (stdH cs L 1)
      (homCast cs (by simp) (klGenWord cs (monAct L (1 : W)) w))
      (klGenWord cs (monAct L (cs.wordProd [])) w)
      (by rw [toFinsupp_homCast, toFinsupp_klGenWord_congr cs h0]),
      ← stdHOf_monAct, toFinsupp_comp_stdHOf_one_left, toFinsupp_homCast]
    exact toFinsupp_klGenWord_congr cs (monAct_one L).symm w
  | cons s u ih =>
    apply toFinsupp_injective cs
    rw [toFinsupp_homCast]
    have hsu : monAct (monAct L (cs.simple s)) (cs.wordProd u) =
        monAct L (cs.wordProd (s :: u)) := by simp
    have hstep : klGenWord cs L ((s :: u) ++ w) =
        homCast cs (by simp)
          (heckeComp cs (klGenSimple cs L s)
            (klGenWord cs (monAct L (cs.simple s)) (u ++ w))) := by
      rfl
    rw [hstep, toFinsupp_homCast, ih (monAct L (cs.simple s)), heckeComp_homCast_right,
      toFinsupp_homCast, ← comp_assoc]
    rw [klGenWord_cons, comp_homCast_left_of_toFinsupp cs hsu
      (heckeComp cs (klGenSimple cs L s) (klGenWord cs (monAct L (cs.simple s)) u))
      (homCast cs (by rw [hsu])
        (klGenWord cs (monAct (monAct L (cs.simple s)) (cs.wordProd u)) w))
      (klGenWord cs (monAct L (cs.wordProd (s :: u))) w)
      (by rw [toFinsupp_homCast, toFinsupp_klGenWord_congr cs hsu]),
      heckeComp_homCast_right, toFinsupp_homCast]

theorem klGenWord_concat (L : O) (u : List B) (s : B) :
    klGenWord cs L (u ++ [s]) =
      homCast cs (by simp)
        (heckeComp cs (klGenWord cs L u) (klGenSimple cs (monAct L (cs.wordProd u)) s)) := by
  rw [klGenWord_append, klGenWord_singleton, heckeComp_homCast_right, homCast_trans]

@[simp]
theorem barInv_klGenWord (L : O) (u : List B) :
    barInv cs L (monAct L (cs.wordProd u)) (klGenWord cs L u) = klGenWord cs L u := by
  induction u generalizing L with
  | nil =>
    rw [klGenWord_nil, barInv_homCast]; congr 1; exact barInv_stdH_one cs L
  | cons s u ih =>
    rw [klGenWord_cons, barInv_homCast, barInv_comp, barInv_klGenSimple, ih]

/-- The polynomial coefficient $p_{\underline{u}}^{x, L}$ of $H_x^L$ in
$\underline{H}_{\underline{u}}^L$. -/
noncomputable def klGenCoeff (L : O) (u : List B) (x : W) : ℤ[T;T⁻¹] :=
  toFinsupp cs L (monAct L (cs.wordProd u)) (klGenWord cs L u) x

/-- Definitional equality for `IwahoriHeckeAlgebra.klGenCoeff`. -/
theorem klGenCoeff_def (L : O) (u : List B) (x : W) :
    klGenCoeff cs L u x = toFinsupp cs L (monAct L (cs.wordProd u)) (klGenWord cs L u) x := by
  rfl

theorem klGenCoeff_eq_zero_of_monAct_ne {L : O} {u : List B} {x : W}
    (hx : monAct L x ≠ monAct L (cs.wordProd u)) :
    klGenCoeff cs L u x = 0 :=
  toFinsupp_apply_of_notMem cs _ (by simpa [cs.mem_monodromyHom_iff] using hx)

theorem klGenCoeff_of_mem {L : O} {u : List B} {x : W}
    (hx : x ∈ cs.monodromyHom L (monAct L (cs.wordProd u))) :
    klGenCoeff cs L u x = klGenWord cs L u ⟨x, hx⟩ :=
  toFinsupp_apply_of_mem cs _ hx

end BarAndKL

/-! ### 2. Standard Forms and Biadjointness -/

private theorem finsuppBilin_symm {W : Type*} (f g : W →₀ ℤ[T;T⁻¹]) :
    (f.sum fun w c ↦ c * g w) = g.sum fun w c ↦ c * f w := by
  classical
  rw [Finsupp.sum, Finsupp.sum]
  have hf : ∑ w ∈ f.support, f w * g w = ∑ w ∈ f.support ∪ g.support, f w * g w :=
    Finset.sum_subset Finset.subset_union_left fun w _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  have hg : ∑ w ∈ g.support, g w * f w = ∑ w ∈ f.support ∪ g.support, g w * f w :=
    Finset.sum_subset Finset.subset_union_right fun w _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  rw [hf, hg]
  exact Finset.sum_congr rfl fun w _ ↦ mul_comm (f w) (g w)

section StandardForms

variable {B W O : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [MulAction Wᵐᵒᵖ O]

/-- The $\mathbb{Z}[v, v^{-1}]$-bilinear standard form on `MonodromicHeckeHom cs L L'`, given on
basis vectors by $\langle H_x^L, H_y^L \rangle_{\mathrm{bil}} = \delta_{x,y}$. -/
noncomputable def bilinearForm (L L' : O) :
    MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]]
      MonodromicHeckeHom cs L L' →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] where
  toFun f :=
    { toFun := fun g ↦ (toFinsupp cs L L' f).sum fun w c ↦ c * toFinsupp cs L L' g w
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, Finsupp.add_apply, mul_add, Finsupp.sum_add]
      map_smul' := fun c g ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    change (toFinsupp cs L L' (f₁ + f₂)).sum (fun w c ↦ c * toFinsupp cs L L' g w) =
      ((toFinsupp cs L L' f₁).sum fun w c ↦ c * toFinsupp cs L L' g w) +
        (toFinsupp cs L L' f₂).sum fun w c ↦ c * toFinsupp cs L L' g w
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' c f := by
    refine LinearMap.ext fun g ↦ ?_
    change (toFinsupp cs L L' (c • f)).sum (fun w a ↦ a * toFinsupp cs L L' g w) =
      c * (toFinsupp cs L L' f).sum fun w a ↦ a * toFinsupp cs L L' g w
    rw [map_smul, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul, mul_assoc]

/-- Definitional equality for `IwahoriHeckeAlgebra.bilinearForm`. -/
theorem bilinearForm_def (L L' : O) (f g : MonodromicHeckeHom cs L L') :
    bilinearForm cs L L' f g =
      (toFinsupp cs L L' f).sum fun w c ↦ c * toFinsupp cs L L' g w := by
  rfl

@[simp]
theorem bilinearForm_homCast {L L₁ L₂ : O} (h : L₁ = L₂)
    (f g : MonodromicHeckeHom cs L L₁) :
    bilinearForm cs L L₂ (homCast cs h f) (homCast cs h g) = bilinearForm cs L L₁ f g := by
  subst h; rw [homCast_rfl, homCast_rfl]

theorem bilinearForm_symm {L L' : O} (f g : MonodromicHeckeHom cs L L') :
    bilinearForm cs L L' f g = bilinearForm cs L L' g f :=
  finsuppBilin_symm _ _

@[simp]
theorem bilinearForm_stdHOf {L L' : O} {x y : W}
    (hx : x ∈ cs.monodromyHom L L') (hy : y ∈ cs.monodromyHom L L') :
    bilinearForm cs L L' (stdHOf cs x hx) (stdHOf cs y hy) =
      let _ := Classical.decEq W; if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [bilinearForm_def]
  · simp [bilinearForm_def, Finsupp.single_apply, hxy, Ne.symm hxy]

theorem bilinearForm_klGenWord_stdHOf {L : O} (u : List B) {x : W}
    (hx : x ∈ cs.monodromyHom L (monAct L (cs.wordProd u))) :
    bilinearForm cs L (monAct L (cs.wordProd u)) (klGenWord cs L u) (stdHOf cs x hx) =
      klGenCoeff cs L u x := by
  rw [bilinearForm_symm, bilinearForm_def, toFinsupp_stdHOf,
    Finsupp.sum_single_index (zero_mul _), one_mul, klGenCoeff_def]

theorem bilinearForm_mulSimpleRight {L L' : O} (s : B)
    (f : MonodromicHeckeHom cs L L')
    (g : MonodromicHeckeHom cs L (monAct L' (cs.simple s))) :
    bilinearForm cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s f) g =
      bilinearForm cs L L' f
        (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
          (mulSimpleRight cs L (monAct L' (cs.simple s)) s g)) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single x a =>
    have hx : x.1 ∈ cs.monodromyHom L L' := x.2
    have hsm : Finsupp.single x a = a • stdHOf cs x.1 hx := by
      rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    congr 1
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single y b =>
      have hy : y.1 ∈ cs.monodromyHom L (monAct L' (cs.simple s)) := y.2
      have hsmb : Finsupp.single y b = b • stdHOf cs y.1 hy := by
        rw [stdHOf_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmb, map_smul, map_smul, map_smul, map_smul]; congr 1
      have hxy : x.1 * cs.simple s = y.1 ↔ x.1 = y.1 * cs.simple s :=
        ⟨fun h ↦ by rw [← h, cs.simple_mul_simple_cancel_right],
         fun h ↦ by rw [h, cs.simple_mul_simple_cancel_right]⟩
      by_cases hstab : monAct L' (cs.simple s) = L'
      · have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) =
            monAct L' (cs.simple s) := by
          rw [hstab, hstab]
        by_cases hdx : cs.IsRightDescent x.1 s <;> by_cases hdy : cs.IsRightDescent y.1 s
        · rw [mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hx hdx hstab,
            mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hy hdy hstab']
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            homCast_stdHOf, bilinearForm_stdHOf, smul_eq_mul, hxy]
        · rw [mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hx hdx hstab,
            mulSimpleRight_stdHOf_of_not_isRightDescent cs hy hdy]
          have hne : x.1 ≠ y.1 := fun h ↦ hdy (h ▸ hdx)
          simp [homCast_stdHOf, hne, hxy]
        · rw [mulSimpleRight_stdHOf_of_not_isRightDescent cs hx hdx,
            mulSimpleRight_stdHOf_of_isRightDescent_of_eq cs hy hdy hstab']
          have hne : x.1 ≠ y.1 := fun h ↦ hdx (h ▸ hdy)
          simp [homCast_stdHOf, hne, hxy]
        · rw [mulSimpleRight_stdHOf_of_not_isRightDescent cs hx hdx,
            mulSimpleRight_stdHOf_of_not_isRightDescent cs hy hdy]
          simp [homCast_stdHOf, hxy]
      · have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) ≠
            monAct L' (cs.simple s) := by
          rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]; exact ne_comm.mp hstab
        have hmx : mulSimpleRight cs L L' s (stdHOf cs x.1 hx) =
            stdHOf cs (x.1 * cs.simple s) (by
              rw [cs.mem_monodromyHom_iff, monAct_mul, (cs.mem_monodromyHom_iff L L' x.1).mp hx]) :=
          by
          by_cases hdx : cs.IsRightDescent x.1 s
          · exact mulSimpleRight_stdHOf_of_isRightDescent_of_ne cs hx hdx hstab
          · exact mulSimpleRight_stdHOf_of_not_isRightDescent cs hx hdx
        have hmy : mulSimpleRight cs L (monAct L' (cs.simple s)) s (stdHOf cs y.1 hy) =
            stdHOf cs (y.1 * cs.simple s) (by
              rw [cs.mem_monodromyHom_iff, monAct_mul,
                (cs.mem_monodromyHom_iff L (monAct L' (cs.simple s)) y.1).mp hy]) := by
          by_cases hdy : cs.IsRightDescent y.1 s
          · exact mulSimpleRight_stdHOf_of_isRightDescent_of_ne cs hy hdy hstab'
          · exact mulSimpleRight_stdHOf_of_not_isRightDescent cs hy hdy
        rw [hmx, hmy, homCast_stdHOf, bilinearForm_stdHOf, bilinearForm_stdHOf]
        simp [hxy]

theorem bilinearForm_comp_klGenSimple {L L' : O} (s : B)
    (f : MonodromicHeckeHom cs L L')
    (g : MonodromicHeckeHom cs L (monAct L' (cs.simple s))) :
    bilinearForm cs L (monAct L' (cs.simple s)) (heckeComp cs f (klGenSimple cs L' s)) g =
      bilinearForm cs L L' f
        (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
          (heckeComp cs g (klGenSimple cs (monAct L' (cs.simple s)) s))) := by
  by_cases hstab : monAct L' (cs.simple s) = L'
  · have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) = monAct L' (cs.simple s) := by
      rw [hstab, hstab]
    rw [klGenSimple_of_eq cs hstab, klGenSimple_of_eq cs hstab']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, heckeComp_simple_right,
      smul_eq_mul]
    rw [bilinearForm_mulSimpleRight]; congr 1; congr 1
    simp only [bilinearForm_def, toFinsupp_homCast, toFinsupp_comp_stdHOf_one_right]
  · have hstab' : monAct (monAct L' (cs.simple s)) (cs.simple s) ≠ monAct L' (cs.simple s) := by
      rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]; exact ne_comm.mp hstab
    rw [klGenSimple_of_ne cs hstab, klGenSimple_of_ne cs hstab', heckeComp_simple_right,
      heckeComp_simple_right]
    exact bilinearForm_mulSimpleRight cs s f g

/-- The sesquilinear diagonal standard form on `MonodromicHeckeHom cs L L'`, linear in the first
argument and `LaurentPolynomial.invert`-semilinear in the second, given on standard basis vectors
by $\langle H_x^L, H_y^L \rangle = \delta_{x,y}$. -/
noncomputable def stdForm (L L' : O) :
    MonodromicHeckeHom cs L L' →+ MonodromicHeckeHom cs L L' →+ ℤ[T;T⁻¹] where
  toFun f :=
    { toFun := fun g ↦
        (toFinsupp cs L L' f).sum fun w c ↦
          c * LaurentPolynomial.invert (toFinsupp cs L L' g w)
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by simp only [map_add, Finsupp.add_apply, mul_add, Finsupp.sum_add] }
  map_zero' := by refine AddMonoidHom.ext fun g ↦ by simp
  map_add' f₁ f₂ := by
    refine AddMonoidHom.ext fun g ↦ ?_
    change (toFinsupp cs L L' (f₁ + f₂)).sum
        (fun w c ↦ c * LaurentPolynomial.invert (toFinsupp cs L L' g w)) =
      ((toFinsupp cs L L' f₁).sum
        fun w c ↦ c * LaurentPolynomial.invert (toFinsupp cs L L' g w)) +
      (toFinsupp cs L L' f₂).sum
        fun w c ↦ c * LaurentPolynomial.invert (toFinsupp cs L L' g w)
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Definitional equality for `IwahoriHeckeAlgebra.stdForm`. -/
theorem stdForm_def (L L' : O) (f g : MonodromicHeckeHom cs L L') :
    stdForm cs L L' f g =
      (toFinsupp cs L L' f).sum fun w c ↦
        c * LaurentPolynomial.invert (toFinsupp cs L L' g w) := by
  rfl

@[simp]
theorem stdForm_smul_left {L L' : O} (c : ℤ[T;T⁻¹]) (f g : MonodromicHeckeHom cs L L') :
    stdForm cs L L' (c • f) g = c * stdForm cs L L' f g := by
  simp only [stdForm_def, map_smul, Finsupp.mul_sum]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul, mul_assoc]

@[simp]
theorem stdForm_smul_right {L L' : O} (c : ℤ[T;T⁻¹]) (f g : MonodromicHeckeHom cs L L') :
    stdForm cs L L' f (c • g) = LaurentPolynomial.invert c * stdForm cs L L' f g := by
  simp only [stdForm_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem stdForm_homCast {L L₁ L₂ : O} (h : L₁ = L₂) (f g : MonodromicHeckeHom cs L L₁) :
    stdForm cs L L₂ (homCast cs h f) (homCast cs h g) = stdForm cs L L₁ f g := by
  subst h; rw [homCast_rfl, homCast_rfl]

@[simp]
theorem stdForm_stdHOf {L L' : O} {x y : W}
    (hx : x ∈ cs.monodromyHom L L') (hy : y ∈ cs.monodromyHom L L') :
    stdForm cs L L' (stdHOf cs x hx) (stdHOf cs y hy) =
      let _ := Classical.decEq W; if x = y then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp [stdForm_def]
  · simp [stdForm_def, Finsupp.single_apply, hxy, Ne.symm hxy]

theorem stdForm_apply_stdHOf {L L' : O} (f : MonodromicHeckeHom cs L L') {x : W}
    (hx : x ∈ cs.monodromyHom L L') :
    stdForm cs L L' f (stdHOf cs x hx) = toFinsupp cs L L' f x := by
  classical
  rw [stdForm_def, toFinsupp_stdHOf]
  have hsum :
      (toFinsupp cs L L' f).sum
          (fun w c ↦ c * LaurentPolynomial.invert (Finsupp.single x (1 : ℤ[T;T⁻¹]) w)) =
        ∑ w ∈ (toFinsupp cs L L' f).support,
          if w = x then toFinsupp cs L L' f w else 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Finsupp.single_apply, eq_comm (a := w)]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

theorem stdForm_klGenWord_stdHOf {L : O} (u : List B) {x : W}
    (hx : x ∈ cs.monodromyHom L (monAct L (cs.wordProd u))) :
    stdForm cs L (monAct L (cs.wordProd u)) (klGenWord cs L u) (stdHOf cs x hx) =
      klGenCoeff cs L u x :=
  stdForm_apply_stdHOf cs _ hx

theorem stdForm_one_klGenWord {L : O} (u : List B) (h : monAct L (cs.wordProd u) = L) :
    stdForm cs L L (stdHOf cs 1 (cs.one_mem_monodromyHom L))
      (homCast cs h (klGenWord cs L u)) = LaurentPolynomial.invert (klGenCoeff cs L u 1) := by
  simp [stdForm_def, Finsupp.sum_single_index, klGenCoeff_def]

theorem stdForm_mulSimpleRight_stdHOf {L L' : O} (s : B) {x y : W}
    (hx : x ∈ cs.monodromyHom L L')
    (hy : y ∈ cs.monodromyHom L (monAct L' (cs.simple s))) :
    stdForm cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s (stdHOf cs x hx))
      (stdHOf cs y hy) =
    LaurentPolynomial.invert (stdForm cs L L' (stdHOf cs x hx)
      (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
        (mulSimpleRight cs L (monAct L' (cs.simple s)) s (stdHOf cs y hy)))) := by
  have hlhs : stdForm cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s (stdHOf cs x hx))
      (stdHOf cs y hy) =
      bilinearForm cs L (monAct L' (cs.simple s)) (mulSimpleRight cs L L' s (stdHOf cs x hx))
        (stdHOf cs y hy) := by
    rw [stdForm_apply_stdHOf, bilinearForm_symm, bilinearForm_def, toFinsupp_stdHOf,
      Finsupp.sum_single_index (zero_mul _), one_mul]
  have hrhs : LaurentPolynomial.invert (stdForm cs L L' (stdHOf cs x hx)
      (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
        (mulSimpleRight cs L (monAct L' (cs.simple s)) s (stdHOf cs y hy)))) =
      bilinearForm cs L L' (stdHOf cs x hx)
        (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
          (mulSimpleRight cs L (monAct L' (cs.simple s)) s (stdHOf cs y hy))) := by
    rw [stdForm_def, toFinsupp_stdHOf, Finsupp.sum_single_index (zero_mul _), one_mul,
      LaurentPolynomial.involutive_invert, bilinearForm_def, toFinsupp_stdHOf,
      Finsupp.sum_single_index (zero_mul _), one_mul]
  rw [hlhs, hrhs, bilinearForm_mulSimpleRight]

/-- The Soergel sesquilinear standard form on `MonodromicHeckeHom cs L L'`, defined by
$\langle f, g \rangle_{\mathrm{Soe}} = \overline{\langle \overline{f}, g \rangle_{\mathrm{bil}}}$.
-/
noncomputable def soergelForm (L L' : O) :
    MonodromicHeckeHom cs L L' →+ MonodromicHeckeHom cs L L' →+ ℤ[T;T⁻¹] where
  toFun f :=
    { toFun := fun g ↦
        LaurentPolynomial.invert (bilinearForm cs L L' (barInv cs L L' f) g)
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by simp only [map_add] }
  map_zero' := by refine AddMonoidHom.ext fun g ↦ by simp
  map_add' f₁ f₂ := by
    refine AddMonoidHom.ext fun g ↦ ?_
    change LaurentPolynomial.invert (bilinearForm cs L L' (barInv cs L L' (f₁ + f₂)) g) =
      LaurentPolynomial.invert (bilinearForm cs L L' (barInv cs L L' f₁) g) +
        LaurentPolynomial.invert (bilinearForm cs L L' (barInv cs L L' f₂) g)
    simp only [map_add, LinearMap.add_apply]

/-- Definitional equality for `IwahoriHeckeAlgebra.soergelForm`. -/
theorem soergelForm_def (L L' : O) (f g : MonodromicHeckeHom cs L L') :
    soergelForm cs L L' f g =
      LaurentPolynomial.invert (bilinearForm cs L L' (barInv cs L L' f) g) := by
  rfl

@[simp]
theorem soergelForm_smul_left {L L' : O} (c : ℤ[T;T⁻¹]) (f g : MonodromicHeckeHom cs L L') :
    soergelForm cs L L' (c • f) g = c * soergelForm cs L L' f g := by
  simp [soergelForm_def, LaurentPolynomial.involutive_invert c]

@[simp]
theorem soergelForm_smul_right {L L' : O} (c : ℤ[T;T⁻¹]) (f g : MonodromicHeckeHom cs L L') :
    soergelForm cs L L' f (c • g) = LaurentPolynomial.invert c * soergelForm cs L L' f g := by
  simp [soergelForm_def]

@[simp]
theorem soergelForm_homCast {L L₁ L₂ : O} (h : L₁ = L₂) (f g : MonodromicHeckeHom cs L L₁) :
    soergelForm cs L L₂ (homCast cs h f) (homCast cs h g) = soergelForm cs L L₁ f g := by
  subst h; rw [homCast_rfl, homCast_rfl]

theorem soergelForm_comp_klGenSimple {L L' : O} (s : B)
    (f : MonodromicHeckeHom cs L L')
    (g : MonodromicHeckeHom cs L (monAct L' (cs.simple s))) :
    soergelForm cs L (monAct L' (cs.simple s)) (heckeComp cs f (klGenSimple cs L' s)) g =
      soergelForm cs L L' f
        (homCast cs (by rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one])
          (heckeComp cs g (klGenSimple cs (monAct L' (cs.simple s)) s))) := by
  simp only [soergelForm_def, barInv_comp, barInv_klGenSimple, bilinearForm_comp_klGenSimple]

theorem soergelForm_one_klGenWord {L : O} (u : List B) (h : monAct L (cs.wordProd u) = L) :
    soergelForm cs L L (stdHOf cs 1 (cs.one_mem_monodromyHom L))
      (homCast cs h (klGenWord cs L u)) = LaurentPolynomial.invert (klGenCoeff cs L u 1) := by
  rw [soergelForm_def, barInv_stdHOf_one, bilinearForm_symm, bilinearForm_def, toFinsupp_homCast,
    toFinsupp_stdHOf, Finsupp.sum]
  rw [Finset.sum_eq_single 1]
  · simp [klGenCoeff_def]
  · intro w _ hw; simp [Ne.symm hw]
  · intro h1; simp [Finsupp.notMem_support_iff.mp h1]

theorem soergelForm_klGenWord_klGenWord {L : O} (u w : List B)
    (h : monAct L (cs.wordProd u) = monAct L (cs.wordProd w)) :
    soergelForm cs L (monAct L (cs.wordProd u)) (klGenWord cs L u)
      (homCast cs h.symm (klGenWord cs L w)) =
      ∑ x ∈ (toFinsupp cs L (monAct L (cs.wordProd u)) (klGenWord cs L u)).support,
        LaurentPolynomial.invert (klGenCoeff cs L u x) *
          LaurentPolynomial.invert (klGenCoeff cs L w x) := by
  rw [soergelForm_def, barInv_klGenWord, bilinearForm_def, toFinsupp_homCast, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, klGenCoeff_def, klGenCoeff_def]

end StandardForms

/-! ### 3. Non-Vacuous Concrete Rank-1 Examples -/

section Examples

private lemma finTwo_if_decide_eq_one (x : Fin 2) :
    (if decide (x = 1) then (1 : Fin 2) else 0) = x := by
  fin_cases x <;> rfl

/-- Rank-1 (`A_1`) unipotent witness: for `Equiv.Perm (Fin 2)` acting trivially on `PUnit`,
`klGenSimple` carries the `v • 1` term, `H_s^2 = (v⁻¹ - v) H_s + 1`, `klGenWord [0, 0]` has
coefficients `v² + 1` and `v + v⁻¹`, and `bilinearForm` is biadjoint whereas `stdForm` is not. -/
theorem monodromicHecke_permTwo_punit :
    let cs := TauCeti.permCoxeterSystem 2
    let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ PUnit :=
      { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let s := cs.simple (0 : Fin 1)
    let Hs : MonodromicHeckeHom cs PUnit.unit PUnit.unit := stdH cs PUnit.unit s
    klGenSimple cs PUnit.unit (0 : Fin 1) = Hs + v • stdH cs PUnit.unit 1 ∧
      heckeComp cs Hs Hs = (vInv - v) • Hs + stdH cs PUnit.unit 1 ∧
      klGenCoeff cs PUnit.unit [0, 0] 1 = v * v + 1 ∧
      klGenCoeff cs PUnit.unit [0, 0] s = v + vInv ∧
      bilinearForm cs PUnit.unit PUnit.unit (heckeComp cs Hs Hs) Hs =
        bilinearForm cs PUnit.unit PUnit.unit Hs (heckeComp cs Hs Hs) ∧
      stdForm cs PUnit.unit PUnit.unit (heckeComp cs Hs Hs) Hs ≠
        stdForm cs PUnit.unit PUnit.unit Hs (heckeComp cs Hs Hs) := by
  let cs := TauCeti.permCoxeterSystem 2
  let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ PUnit :=
    { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let s := cs.simple (0 : Fin 1)
  let Hs : MonodromicHeckeHom cs PUnit.unit PUnit.unit := stdH cs PUnit.unit s
  have htf (A : PUnit) (w : Equiv.Perm (Fin 2)) :
      toFinsupp cs PUnit.unit A (stdH cs PUnit.unit w) = Finsupp.single w 1 := by
    rw [show (stdH cs PUnit.unit w : MonodromicHeckeHom cs PUnit.unit A) =
      homCast cs (rfl : monAct PUnit.unit w = A) (stdH cs PUnit.unit w) from
        (homCast_rfl cs _).symm, toFinsupp_homCast, toFinsupp_stdH]
  have h1 : klGenSimple cs PUnit.unit (0 : Fin 1) = Hs + v • stdH cs PUnit.unit 1 := by
    rw [klGenSimple_of_eq cs rfl, stdHOf_monAct]
  have h2 : heckeComp cs Hs Hs = (vInv - v) • Hs + stdH cs PUnit.unit 1 := by
    apply toFinsupp_injective cs
    have hcomp := congrArg (toFinsupp cs PUnit.unit PUnit.unit)
      (comp_simple_simple_of_eq cs (L := PUnit.unit) (s := 0) rfl)
    simp only [map_add, map_smul, toFinsupp_homCast, toFinsupp_stdHOf, htf] at hcomp
    simp only [map_add, map_smul, Hs, s, htf]
    exact hcomp
  have h1eq : stdH cs PUnit.unit 1 = stdHOf cs 1 (cs.one_mem_monodromyHom PUnit.unit) := by
    apply toFinsupp_injective cs; rw [htf, toFinsupp_stdHOf]
  have hkl :
      klGenWord cs PUnit.unit [0, 0] =
        (v + vInv) • Hs + (v * v + 1) • stdH cs PUnit.unit 1 := by
    rw [klGenWord_cons, klGenWord_singleton, homCast_rfl, homCast_rfl, h1]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h2]
    have hHs1 : heckeComp cs Hs (stdH cs PUnit.unit 1) = Hs := by
      rw [h1eq, heckeComp_stdHOf_one_right]
    have h1Hs : heckeComp cs (stdH cs PUnit.unit 1) Hs = Hs := by
      rw [h1eq, heckeComp_stdHOf_one_left]
    have h11 : heckeComp cs (stdH cs PUnit.unit 1) (stdH cs PUnit.unit 1) =
        stdH cs PUnit.unit 1 := by
      rw [h1eq, heckeComp_stdHOf_one_left]
    rw [hHs1, h1Hs, h11]
    module
  have hs_ne : s ≠ 1 := cs.simple_ne_one 0
  have hseq : Hs = stdHOf cs s (by simp) := by
    apply toFinsupp_injective cs; dsimp only [Hs]; rw [htf, toFinsupp_stdHOf]
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · change toFinsupp cs PUnit.unit (monAct PUnit.unit (cs.wordProd [0, 0]))
        (klGenWord cs PUnit.unit [0, 0]) 1 = v * v + 1
    rw [hkl]
    simp [Hs, htf, hs_ne]
  · change toFinsupp cs PUnit.unit (monAct PUnit.unit (cs.wordProd [0, 0]))
        (klGenWord cs PUnit.unit [0, 0]) s = v + vInv
    rw [hkl]
    simp [Hs, htf, Ne.symm hs_ne]
  · have hcomp : heckeComp cs Hs Hs = mulSimpleRight cs PUnit.unit PUnit.unit 0 Hs := by
      dsimp only [Hs, s]
      exact heckeComp_simple_right cs (stdH cs PUnit.unit (cs.simple 0)) 0
    have hmul := bilinearForm_mulSimpleRight cs (0 : Fin 1) Hs Hs
    rw [homCast_rfl] at hmul
    rw [hcomp]
    exact hmul
  · rw [h2]
    have hst1 : stdForm cs PUnit.unit PUnit.unit ((vInv - v) • Hs + stdH cs PUnit.unit 1) Hs =
        vInv - v := by
      rw [h1eq, hseq, map_add, AddMonoidHom.add_apply, stdForm_smul_left, stdForm_stdHOf,
        stdForm_stdHOf]
      simp [Ne.symm hs_ne]
    have hst2 : stdForm cs PUnit.unit PUnit.unit Hs ((vInv - v) • Hs + stdH cs PUnit.unit 1) =
        v - vInv := by
      rw [h1eq, hseq, map_add, stdForm_smul_right, stdForm_stdHOf, stdForm_stdHOf]
      simp [hs_ne]
    rw [hst1, hst2]
    intro heq
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) heq
    simp [v_def, vInv_def] at hc

/-- Rank-1 (`A_1`) monodromic witness: for `Equiv.Perm (Fin 2)` acting transitively on `Bool`,
`monAct false s = true`, `klGenSimple cs false 0 = stdH cs false s`, `barInv` fixes
`stdH cs false s`, and `heckeComp` of the two `s` generators between `false` and `true` is `1`. -/
theorem monodromicHecke_permTwo_bool :
    let cs := TauCeti.permCoxeterSystem 2
    let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ Bool :=
      { smul := fun σ b ↦ decide (σ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1)
        one_smul := fun b ↦ by cases b <;> rfl
        mul_smul := fun σ τ b ↦ by
          change decide ((τ.unop * σ.unop)⁻¹ (if b then (1 : Fin 2) else 0) = 1) =
            decide (σ.unop⁻¹ (if decide (τ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1) then
              (1 : Fin 2) else 0) = 1)
          rw [finTwo_if_decide_eq_one, mul_inv_rev]; rfl }
    let s := cs.simple (0 : Fin 1)
    monAct false s = true ∧
      klGenSimple cs false (0 : Fin 1) = stdH cs false s ∧
      barInv cs false (monAct false s) (stdH cs false s) = stdH cs false s ∧
      heckeComp cs (stdHOf cs s (by
          rw [cs.mem_monodromyHom_iff, monAct_def]
          dsimp only [s, cs]
          change decide (((TauCeti.permCoxeterSystem 2).simple 0)⁻¹ (0 : Fin 2) = 1) = true
          simp only [TauCeti.permCoxeterSystem_simple,
            TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
          decide : s ∈ cs.monodromyHom false true))
        (stdHOf cs s (by
          rw [cs.mem_monodromyHom_iff, monAct_def]
          dsimp only [s, cs]
          change decide (((TauCeti.permCoxeterSystem 2).simple 0)⁻¹ (1 : Fin 2) = 1) = false
          simp only [TauCeti.permCoxeterSystem_simple,
            TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
          decide : s ∈ cs.monodromyHom true false)) =
        stdHOf cs 1 (cs.one_mem_monodromyHom false) := by
  let cs := TauCeti.permCoxeterSystem 2
  let _ : MulAction (Equiv.Perm (Fin 2))ᵐᵒᵖ Bool :=
    { smul := fun σ b ↦ decide (σ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1)
      one_smul := fun b ↦ by cases b <;> rfl
      mul_smul := fun σ τ b ↦ by
        change decide ((τ.unop * σ.unop)⁻¹ (if b then (1 : Fin 2) else 0) = 1) =
          decide (σ.unop⁻¹ (if decide (τ.unop⁻¹ (if b then (1 : Fin 2) else 0) = 1) then
            (1 : Fin 2) else 0) = 1)
        rw [finTwo_if_decide_eq_one, mul_inv_rev]; rfl }
  let s := cs.simple (0 : Fin 1)
  have hact : monAct false s = true := by
    rw [monAct_def]
    dsimp only [s, cs]
    change decide (((TauCeti.permCoxeterSystem 2).simple 0)⁻¹ (0 : Fin 2) = 1) = true
    simp only [TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
    decide
  have hne : monAct false s ≠ false := by rw [hact]; decide
  refine ⟨hact, klGenSimple_of_ne cs hne, barInv_simple_of_ne cs hne, ?_⟩
  have hss := comp_simple_simple_of_ne cs (L := false) (s := 0) hne
  have hact_ss : monAct (monAct false s) s = false := by
    rw [← monAct_mul, cs.simple_mul_simple_self, monAct_one]
  apply toFinsupp_injective cs
  have hleft :
      stdHOf cs s (by
          rw [cs.mem_monodromyHom_iff, monAct_def]
          dsimp only [s, cs]
          change decide (((TauCeti.permCoxeterSystem 2).simple 0)⁻¹ (0 : Fin 2) = 1) = true
          simp only [TauCeti.permCoxeterSystem_simple,
            TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ (m := 1)]
          decide : s ∈ cs.monodromyHom false true) =
        homCast cs hact (stdH cs false s) := by
    apply toFinsupp_injective cs; simp
  rw [hleft, comp_homCast_left_of_toFinsupp cs hact (stdH cs false s)
    (homCast cs hact_ss (stdH cs (monAct false s) s))
    (stdHOf cs s _) (by simp), heckeComp_homCast_right, toFinsupp_homCast]
  dsimp only [s]
  rw [hss, toFinsupp_stdHOf, toFinsupp_stdHOf]

end Examples

end IwahoriHeckeAlgebra
