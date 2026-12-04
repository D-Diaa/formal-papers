/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Profinite.SplittingRatio
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import PaperLib.GroupTheory.Profinite.TorsionHaar
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Compact Groups with Order-$3$ Splitting Automorphisms and Explicit Bounds on $c_3$

This module formalizes the splitting-automorphism rigidity theorem at exponent $3$ on compact
topological groups and derives the explicit bounds $3 / 4 \le c_3 \le 7 / 8$ for the exponent-$3$
class splitting ratio suprema $c_3$.

## Main results

* **Order-$3$ splitting rigidity on compact groups**:
  `Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths`,
  `Group.twistedSolutionSet_three_eq_univ_of_haarProb_gt_seven_eighths`,
  `Group.twistedSolutionSet_three_eq_univ_of_continuousAut_gt_seven_eighths`,
  `Group.twistedSolutionSet_three_eq_univ_of_continuousAut_real_gt_seven_eighths`,
  `Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt`,
  `Group.twistedSolutionSet_three_eq_univ_of_haarProb_gt`,
  `Group.twistedSolutionSet_three_eq_univ_of_continuousAut_haarProb_gt`,
  `Group.twistedSolutionSet_three_eq_univ_of_continuousAut_haarProb_real_gt`:
  if $G$ is a compact topological group and $\alpha \in \mathrm{Aut}(G)$ satisfies $\alpha^3 = 1$
  with measurable solution set $X_{3,\alpha}(G)$ of normalized Haar probability strictly greater
  than $7 / 8$ (in particular $> 15 / 16$), without assuming continuity of $\alpha$, then
  $X_{3,\alpha}(G) = G$, together with the `ℝ≥0∞`-valued and $T_1$ continuous-automorphism forms.
* **Upper bounds $c_3 \le 7 / 8 \le 15 / 16 < 1$**:
  `Group.splittingRatio_three_le_seven_eighths_of_ne_one`,
  `Group.classSplittingRatioSup_three_le_seven_eighths`,
  `Group.splittingRatio_three_le_fifteen_sixteenths_of_ne_one`,
  `Group.classSplittingRatioSup_three_le_fifteen_sixteenths`,
  `Group.classSplittingRatioSup_all_three_lt_one`,
  `Group.classSplittingRatioSup_solvable_three_lt_one`.
* **Solvable alternating witness $A_4$ and lower bound $3 / 4 \le c_3$**:
  `Group.isSolvable_alternating_fin_four`,
  `Monoid.exponentType_alternating_fin_four_three`,
  `Group.splittingRatio_alternating_fin_four_id_three`,
  `Group.three_fourths_le_classSplittingRatioSup_solvable_three`,
  `Group.three_fourths_le_classSplittingRatioSup_all_three`.

## References

* E. I. Khukhro, *Nilpotency of solvable groups admitting a splitting automorphism of prime order*,
  Algebra and Logic (1980), `doi:10.1007/bf01669107`.
* E. I. Khukhro, *$p$-Automorphisms of Finite $p$-Groups*, Cambridge University Press (1998),
  `doi:10.1017/cbo9780511526008`.
* L. Lévai and L. Pyber, *Profinite groups with many commuting pairs or involutions*,
  Archiv der Mathematik (2000), `doi:10.1007/s000130050466`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Springer-Verlag, Berlin (2010),
  `doi:10.1007/978-3-642-01642-4`.
* K. Ersoy, *Finite groups with a splitting automorphism of odd order*,
  Archiv der Mathematik (2016), `doi:10.1007/s00013-016-0874-6`.
* M. Soleimani Malekan, A. Abdollahi, and M. Ebrahimi, *Compact groups with many elements of
  bounded order*, Journal of Group Theory (2020), `doi:10.1515/jgth-2020-0045`.

## Tags

compact group, profinite group, splitting automorphism, Engel group, Haar measure, alternating group
-/

public section

universe u

open scoped commutatorElement ENNReal

/-! ### 1. Compact Groups with Order-$3$ Splitting Automorphisms -/

namespace Group

section CompactOrderThree

private lemma conj_inv_eq_mul_commutatorElement {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (p u : G) :
    u⁻¹ * p * u = p * ⁅p, u⁆ := by
  have hcu : u⁻¹ * ⁅u, p⁆ * u = ⁅u, p⁆ := by
    rw [← (IsBoundedEngel.commute_commutatorElement_left u p).inv_right.eq]
    simp [mul_assoc]
  have hcp : p⁻¹ * ⁅u, p⁆ * p = ⁅u, p⁆ := by
    rw [← (IsBoundedEngel.commute_commutatorElement_right u p).inv_right.eq]
    simp [mul_assoc]
  have h1 : p * u⁻¹ * p⁻¹ * u = ⁅u, p⁆ := by
    calc p * u⁻¹ * p⁻¹ * u = u⁻¹ * ⁅u, p⁆ * u := by rw [commutatorElement_def]; group
      _ = ⁅u, p⁆ := hcu
  have h2 : u⁻¹ * p⁻¹ * u * p = ⁅u, p⁆ := by
    calc u⁻¹ * p⁻¹ * u * p = p⁻¹ * (p * u⁻¹ * p⁻¹ * u) * p := by group
      _ = p⁻¹ * ⁅u, p⁆ * p := by rw [h1]
      _ = ⁅u, p⁆ := hcp
  have h3 : (u⁻¹ * p⁻¹ * u * p)⁻¹ = ⁅p, u⁆ := by
    rw [h2, commutatorElement_inv]
  calc u⁻¹ * p * u = p * (u⁻¹ * p⁻¹ * u * p)⁻¹ := by
        simp only [mul_inv_rev, inv_inv]; group
    _ = p * ⁅p, u⁆ := by rw [h3]

private lemma commutatorElement_mul_center_left {G : Type*} [Group G] {z c d : G}
    (hz : z ∈ Subgroup.center G) :
    ⁅z * c, d⁆ = ⁅c, d⁆ := by
  have hc1 : z * (c * d * c⁻¹) = (c * d * c⁻¹) * z := (Subgroup.mem_center_iff.mp hz _).symm
  calc ⁅z * c, d⁆ = z * (c * d * c⁻¹) * z⁻¹ * d⁻¹ := by
        rw [commutatorElement_def]; simp only [mul_inv_rev, mul_assoc]
    _ = (c * d * c⁻¹) * z * z⁻¹ * d⁻¹ := by rw [hc1]
    _ = ⁅c, d⁆ := by rw [commutatorElement_def]; group

private lemma commutatorElement_mul_center_right {G : Type*} [Group G] {z c d : G}
    (hz : z ∈ Subgroup.center G) :
    ⁅c, z * d⁆ = ⁅c, d⁆ := by
  have hc1 : c * z = z * c := Subgroup.mem_center_iff.mp hz c
  have hc2 : (z * d)⁻¹ = d⁻¹ * z⁻¹ := mul_inv_rev z d
  have hc3 : z * (c * d * c⁻¹ * d⁻¹) = (c * d * c⁻¹ * d⁻¹) * z :=
    (Subgroup.mem_center_iff.mp hz _).symm
  calc ⁅c, z * d⁆ = (c * z) * d * c⁻¹ * (z * d)⁻¹ := by
        rw [commutatorElement_def]; simp only [mul_assoc]
    _ = z * (c * d * c⁻¹ * d⁻¹) * z⁻¹ := by rw [hc1, hc2]; group
    _ = (c * d * c⁻¹ * d⁻¹) * z * z⁻¹ := by rw [hc3]
    _ = ⁅c, d⁆ := by rw [commutatorElement_def]; group

private lemma commutatorElement_mul_center_right' {G : Type*} [Group G] {z c d : G}
    (hz : z ∈ Subgroup.center G) :
    ⁅c * z, d⁆ = ⁅c, d⁆ := by
  rw [Subgroup.mem_center_iff.mp hz c, commutatorElement_mul_center_left hz]

private lemma commute_commutatorElement_of_two_engel {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (a b c d : G) :
    Commute ⁅a, b⁆ ⁅c, d⁆ := by
  let k : G := ⁅a, b⁆
  have hconj : ∀ x : G, k * x * k⁻¹ = ⁅k, x⁆ * x := fun x ↦ conj_eq_commutatorElement_mul
  have hkc : ⁅k, c⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center a b c
  have hkd : ⁅k, d⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center a b d
  have hkcd : k * ⁅c, d⁆ * k⁻¹ = ⁅c, d⁆ := by
    calc k * ⁅c, d⁆ * k⁻¹
        = ⁅k * c * k⁻¹, k * d * k⁻¹⁆ := by rw [commutatorElement_def, commutatorElement_def]; group
      _ = ⁅⁅k, c⁆ * c, ⁅k, d⁆ * d⁆ := by rw [hconj c, hconj d]
      _ = ⁅c, d⁆ := by
          rw [commutatorElement_mul_center_left hkc, commutatorElement_mul_center_right hkd]
  calc k * ⁅c, d⁆ = (k * ⁅c, d⁆ * k⁻¹) * k := by group
    _ = ⁅c, d⁆ * k := by rw [hkcd]

private lemma commutatorElement_inv_left_of_two_engel {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (x y : G) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  have hcomm : x⁻¹ * ⁅x, y⁆⁻¹ = ⁅x, y⁆⁻¹ * x⁻¹ :=
    (IsBoundedEngel.commute_commutatorElement_left x y).inv_left.inv_right.symm.eq
  calc ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x := by
        rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev, inv_inv,
          inv_inv]
        group
    _ = ⁅x, y⁆⁻¹ * x⁻¹ * x := by rw [hcomm]
    _ = ⁅x, y⁆⁻¹ := by group

private lemma commutatorElement_triple_inv_left {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (a b c : G) :
    ⁅⁅a, b⁆, c⁆⁻¹ = ⁅⁅b, a⁆, c⁆ := by
  rw [← commutatorElement_inv a b, commutatorElement_inv_left_of_two_engel]

private lemma commutatorElement_mul_left_of_two_engel {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (a b v : G) :
    ⁅a * b, v⁆ = ⁅a, v⁆ * ⁅b, v⁆ * ⁅⁅a, v⁆, b⁆ := by
  have hcent : ⁅⁅a, v⁆, b⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center a v b
  have hrot : ⁅⁅b, v⁆, a⁆⁻¹ = ⁅⁅a, v⁆, b⁆ := by
    rw [commutatorElement_triple_inv_left,
      IsBoundedEngel.commutatorElement_commutatorElement_rotate v b a,
      IsBoundedEngel.commutatorElement_commutatorElement_rotate b a v]
  have hcomm : Commute ⁅b, v⁆ ⁅a, v⁆ := commute_commutatorElement_of_two_engel b v a v
  have hconj : a * ⁅b, v⁆ * a⁻¹ = ⁅a, ⁅b, v⁆⁆ * ⁅b, v⁆ := conj_eq_commutatorElement_mul
  calc ⁅a * b, v⁆ = a * ⁅b, v⁆ * a⁻¹ * ⁅a, v⁆ := commutatorElement_mul_left_eq_conj_mul a b v
    _ = (⁅a, ⁅b, v⁆⁆ * ⁅b, v⁆) * ⁅a, v⁆ := by rw [hconj]
    _ = (⁅⁅b, v⁆, a⁆⁻¹ * ⁅b, v⁆) * ⁅a, v⁆ := by rw [commutatorElement_inv]
    _ = ⁅⁅a, v⁆, b⁆ * (⁅b, v⁆ * ⁅a, v⁆) := by rw [hrot, mul_assoc]
    _ = ⁅⁅a, v⁆, b⁆ * (⁅a, v⁆ * ⁅b, v⁆) := by rw [hcomm.eq]
    _ = ⁅a, v⁆ * ⁅b, v⁆ * ⁅⁅a, v⁆, b⁆ := (Subgroup.mem_center_iff.mp hcent _).symm

private lemma commutatorElement_mul_right_of_two_engel {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (w a b : G) :
    ⁅w, a * b⁆ = ⁅w, a⁆ * ⁅w, b⁆ * ⁅⁅w, a⁆, b⁆ := by
  have hcent : ⁅⁅w, a⁆, b⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center w a b
  have hrot : ⁅⁅w, b⁆, a⁆⁻¹ = ⁅⁅w, a⁆, b⁆ := by
    rw [commutatorElement_triple_inv_left,
      IsBoundedEngel.commutatorElement_commutatorElement_rotate b w a]
  have hconj : a * ⁅w, b⁆ * a⁻¹ = ⁅a, ⁅w, b⁆⁆ * ⁅w, b⁆ := conj_eq_commutatorElement_mul
  calc ⁅w, a * b⁆ = ⁅w, a⁆ * (a * ⁅w, b⁆ * a⁻¹) := by
        rw [commutatorElement_mul_right_eq_mul_conj w a b, mul_assoc, mul_assoc, mul_assoc]
    _ = ⁅w, a⁆ * (⁅a, ⁅w, b⁆⁆ * ⁅w, b⁆) := by rw [hconj]
    _ = ⁅w, a⁆ * (⁅⁅w, b⁆, a⁆⁻¹ * ⁅w, b⁆) := by rw [commutatorElement_inv]
    _ = ⁅w, a⁆ * (⁅⁅w, a⁆, b⁆ * ⁅w, b⁆) := by rw [hrot]
    _ = ⁅w, a⁆ * ⁅w, b⁆ * ⁅⁅w, a⁆, b⁆ := by
        rw [(Subgroup.mem_center_iff.mp hcent ⁅w, b⁆).symm, mul_assoc]

private lemma commutatorElement_triple_mul_left_of_two_engel {G : Type*} [Group G]
    [IsBoundedEngel 2 G] (a b v w : G) :
    ⁅⁅a * b, v⁆, w⁆ = ⁅⁅a, v⁆, w⁆ * ⁅⁅b, v⁆, w⁆ := by
  have hz : ⁅⁅a, v⁆, b⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center a v b
  have hcent : ⁅⁅a, v⁆, w⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center a v w
  rw [commutatorElement_mul_left_of_two_engel a b v, commutatorElement_mul_center_right' hz,
    commutatorElement_mul_left_of_two_engel ⁅a, v⁆ ⁅b, v⁆ w,
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hcent ⁅b, v⁆).symm,
    mul_one]

private lemma commutatorElement_triple_mul_right_of_two_engel {G : Type*} [Group G]
    [IsBoundedEngel 2 G] (p q a b : G) :
    ⁅⁅p, q⁆, a * b⁆ = ⁅⁅p, q⁆, a⁆ * ⁅⁅p, q⁆, b⁆ := by
  have hcent : ⁅⁅p, q⁆, a⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center p q a
  rw [commutatorElement_mul_right_of_two_engel ⁅p, q⁆ a b,
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hcent b).symm, mul_one]

private def twistedThreeResidual {G : Type*} [Group G] (α : MulAut G) (g u : G) : G :=
  ⁅u, α g⁆ * ⁅⁅u, α g⁆, α (α g)⁆ * ⁅α (α g), α (α u)⁆

private lemma twistedThreeResidual_eq_inv_of_mem {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (α : MulAut G) {g x : G} (hx : x ∈ twistedSolutionSet G α.toMonoidHom 3)
    (hgx : g * x ∈ twistedSolutionSet G α.toMonoidHom 3) :
    (g * α g * α (α g))⁻¹ = twistedThreeResidual α g x := by
  have hx' : x * α x * α (α x) = 1 := by
    simpa [mem_twistedSolutionSet_iff, twistedPowProd_three] using hx
  have hgx' : g * x * α g * α x * α (α g) * α (α x) = 1 := by
    simpa [mem_twistedSolutionSet_iff, twistedPowProd_three, map_mul, mul_assoc] using hgx
  have hxa : x * α x = (α (α x))⁻¹ := eq_inv_of_mul_eq_one_left hx'
  have hstep1 : x * α g = α g * ⁅x, α g⁆ * x := by
    calc x * α g = α g * ((α g)⁻¹ * x * α g) := by group
      _ = α g * (x * ⁅x, α g⁆) := by rw [conj_inv_eq_mul_commutatorElement]
      _ = α g * ⁅x, α g⁆ * x := by
          rw [(IsBoundedEngel.commute_commutatorElement_left x (α g)).symm.eq, mul_assoc]
  have hstep2 : (α (α x))⁻¹ * α (α g) * α (α x) = α (α g) * ⁅α (α g), α (α x)⁆ :=
    conj_inv_eq_mul_commutatorElement (α (α g)) (α (α x))
  have hstep3 : ⁅x, α g⁆ * α (α g) = α (α g) * ⁅x, α g⁆ * ⁅⁅x, α g⁆, α (α g)⁆ := by
    calc ⁅x, α g⁆ * α (α g) = α (α g) * ((α (α g))⁻¹ * ⁅x, α g⁆ * α (α g)) := by group
      _ = α (α g) * ⁅x, α g⁆ * ⁅⁅x, α g⁆, α (α g)⁆ := by
          rw [conj_inv_eq_mul_commutatorElement, mul_assoc]
  have hprod : (g * α g * α (α g)) * twistedThreeResidual α g x = 1 := by
    calc (g * α g * α (α g)) * twistedThreeResidual α g x
        = g * α g * (α (α g) * ⁅x, α g⁆ * ⁅⁅x, α g⁆, α (α g)⁆) * ⁅α (α g), α (α x)⁆ := by
          simp only [twistedThreeResidual, mul_assoc]
      _ = g * α g * (⁅x, α g⁆ * α (α g)) * ⁅α (α g), α (α x)⁆ := by rw [← hstep3]
      _ = g * α g * ⁅x, α g⁆ * (α (α g) * ⁅α (α g), α (α x)⁆) := by simp only [mul_assoc]
      _ = g * α g * ⁅x, α g⁆ * ((α (α x))⁻¹ * α (α g) * α (α x)) := by rw [← hstep2]
      _ = g * α g * ⁅x, α g⁆ * (x * α x) * α (α g) * α (α x) := by
          rw [← hxa]; simp only [mul_assoc]
      _ = g * (α g * ⁅x, α g⁆ * x) * α x * α (α g) * α (α x) := by simp only [mul_assoc]
      _ = g * (x * α g) * α x * α (α g) * α (α x) := by rw [← hstep1]
      _ = g * x * α g * α x * α (α g) * α (α x) := by simp only [mul_assoc]
      _ = 1 := hgx'
  exact (eq_inv_of_mul_eq_one_right hprod).symm

private lemma twistedThreeResidual_mul {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (α : MulAut G) (g x₀ y : G) :
    twistedThreeResidual α g (x₀ * y) =
      twistedThreeResidual α g x₀ * twistedThreeResidual α g y *
        ⁅⁅x₀, α g⁆, y⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y)⁆ := by
  let v := α g
  let w := α (α g)
  let a₂ := α (α x₀)
  let b₂ := α (α y)
  have h1 : ⁅x₀ * y, v⁆ = ⁅x₀, v⁆ * ⁅y, v⁆ * ⁅⁅x₀, v⁆, y⁆ :=
    commutatorElement_mul_left_of_two_engel x₀ y v
  have h2 : ⁅⁅x₀ * y, v⁆, w⁆ = ⁅⁅x₀, v⁆, w⁆ * ⁅⁅y, v⁆, w⁆ :=
    commutatorElement_triple_mul_left_of_two_engel x₀ y v w
  have h3 : ⁅w, α (α (x₀ * y))⁆ = ⁅w, a₂⁆ * ⁅w, b₂⁆ * ⁅⁅w, a₂⁆, b₂⁆ := by
    rw [map_mul, map_mul]
    exact commutatorElement_mul_right_of_two_engel w a₂ b₂
  have hz1 : ⁅⁅x₀, v⁆, y⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center x₀ v y
  have hz2 : ⁅⁅x₀, v⁆, w⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center x₀ v w
  have hz3 : ⁅⁅y, v⁆, w⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center y v w
  have hcomm : Commute ⁅y, v⁆ ⁅w, a₂⁆ := commute_commutatorElement_of_two_engel y v w a₂
  have hc1 : ∀ u : G, ⁅⁅x₀, v⁆, y⁆ * u = u * ⁅⁅x₀, v⁆, y⁆ :=
    fun u ↦ (Subgroup.mem_center_iff.mp hz1 u).symm
  have hc2 : ∀ u : G, u * ⁅⁅x₀, v⁆, w⁆ = ⁅⁅x₀, v⁆, w⁆ * u := Subgroup.mem_center_iff.mp hz2
  have hc3 : ∀ u : G, u * ⁅⁅y, v⁆, w⁆ = ⁅⁅y, v⁆, w⁆ * u := Subgroup.mem_center_iff.mp hz3
  change ⁅x₀ * y, v⁆ * ⁅⁅x₀ * y, v⁆, w⁆ * ⁅w, α (α (x₀ * y))⁆ =
    (⁅x₀, v⁆ * ⁅⁅x₀, v⁆, w⁆ * ⁅w, a₂⁆) * (⁅y, v⁆ * ⁅⁅y, v⁆, w⁆ * ⁅w, b₂⁆) *
      ⁅⁅x₀, v⁆, y⁆ * ⁅⁅w, a₂⁆, b₂⁆
  rw [h2, h1, h3]
  calc (⁅x₀, v⁆ * ⁅y, v⁆ * ⁅⁅x₀, v⁆, y⁆) * (⁅⁅x₀, v⁆, w⁆ * ⁅⁅y, v⁆, w⁆) *
        (⁅w, a₂⁆ * ⁅w, b₂⁆ * ⁅⁅w, a₂⁆, b₂⁆)
      = ⁅x₀, v⁆ * ⁅y, v⁆ * (⁅⁅x₀, v⁆, y⁆ * (⁅⁅x₀, v⁆, w⁆ * ⁅⁅y, v⁆, w⁆ * ⁅w, a₂⁆ * ⁅w, b₂⁆)) *
          ⁅⁅w, a₂⁆, b₂⁆ := by simp only [mul_assoc]
    _ = ⁅x₀, v⁆ * (⁅y, v⁆ * ⁅⁅x₀, v⁆, w⁆) * (⁅⁅y, v⁆, w⁆ * ⁅w, a₂⁆) * ⁅w, b₂⁆ *
          ⁅⁅x₀, v⁆, y⁆ * ⁅⁅w, a₂⁆, b₂⁆ := by rw [hc1]; simp only [mul_assoc]
    _ = ⁅x₀, v⁆ * ⁅⁅x₀, v⁆, w⁆ * ((⁅y, v⁆ * ⁅w, a₂⁆) * ⁅⁅y, v⁆, w⁆) * ⁅w, b₂⁆ *
          ⁅⁅x₀, v⁆, y⁆ * ⁅⁅w, a₂⁆, b₂⁆ := by
        rw [hc2 ⁅y, v⁆, ← hc3 ⁅w, a₂⁆]; simp only [mul_assoc]
    _ = (⁅x₀, v⁆ * ⁅⁅x₀, v⁆, w⁆ * ⁅w, a₂⁆) * (⁅y, v⁆ * ⁅⁅y, v⁆, w⁆ * ⁅w, b₂⁆) *
          ⁅⁅x₀, v⁆, y⁆ * ⁅⁅w, a₂⁆, b₂⁆ := by
        rw [hcomm.eq]; simp only [mul_assoc]

private lemma twistedThreeStepFive_mul {G : Type*} [Group G] [IsBoundedEngel 2 G]
    (α : MulAut G) (g x₀ y₀ z : G) :
    (⁅⁅x₀, α g⁆, y₀ * z⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α (y₀ * z))⁆) =
      (⁅⁅x₀, α g⁆, y₀⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆) *
        (⁅⁅x₀, α g⁆, z⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆) := by
  have h1 : ⁅⁅x₀, α g⁆, y₀ * z⁆ = ⁅⁅x₀, α g⁆, y₀⁆ * ⁅⁅x₀, α g⁆, z⁆ :=
    commutatorElement_triple_mul_right_of_two_engel x₀ (α g) y₀ z
  have h2 : ⁅⁅α (α g), α (α x₀)⁆, α (α (y₀ * z))⁆ =
      ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆ := by
    rw [map_mul, map_mul]
    exact commutatorElement_triple_mul_right_of_two_engel (α (α g)) (α (α x₀)) (α (α y₀)) (α (α z))
  have hz : ⁅⁅x₀, α g⁆, z⁆ ∈ Subgroup.center G :=
    IsBoundedEngel.commutatorElement_commutatorElement_mem_center x₀ (α g) z
  have hc : ⁅⁅x₀, α g⁆, z⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆ =
      ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆ * ⁅⁅x₀, α g⁆, z⁆ :=
    (Subgroup.mem_center_iff.mp hz _).symm
  rw [h1, h2]
  calc (⁅⁅x₀, α g⁆, y₀⁆ * ⁅⁅x₀, α g⁆, z⁆) *
        (⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆)
      = ⁅⁅x₀, α g⁆, y₀⁆ * (⁅⁅x₀, α g⁆, z⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆) *
          ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆ := by simp only [mul_assoc]
    _ = ⁅⁅x₀, α g⁆, y₀⁆ * (⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆ * ⁅⁅x₀, α g⁆, z⁆) *
          ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆ := by rw [hc]
    _ = (⁅⁅x₀, α g⁆, y₀⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y₀)⁆) *
          (⁅⁅x₀, α g⁆, z⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α z)⁆) := by simp only [mul_assoc]

private lemma haarProb_real_inter_preimage_mul_gt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {S : Set G} (hS : MeasurableSet S) (a : G) {c : ℝ}
    (hc : c < (TauCeti.haarProb G).real S) :
    2 * c - 1 < (TauCeti.haarProb G).real (S ∩ (fun y ↦ a * y) ⁻¹' S) := by
  have hpre : c ≤ (TauCeti.haarProb G).real ((fun y ↦ a * y) ⁻¹' S) := by
    rw [MeasureTheory.haarProb_real_preimage_mul_left]
    exact hc.le
  have hinter := MeasureTheory.haarProb_real_inter_gt hS
    (hS.preimage (continuous_const_mul a).measurable) hc hpre
  linarith

private lemma isBoundedEngel_two_of_haarProb_real_gt_seven_eighths {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {α : MulAut G} (hα : α ^ 3 = 1)
    (hmeas : MeasurableSet (twistedSolutionSet G α.toMonoidHom 3))
    (hm : (7 / 8 : ℝ) < (TauCeti.haarProb G).real (twistedSolutionSet G α.toMonoidHom 3)) :
    IsBoundedEngel 2 G := by
  refine ⟨fun a b ↦ ?_⟩
  rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero]
  let g8 : Fin 8 → G := fun k ↦ match k.val with
    | 0 => 1
    | 1 => b
    | 2 => a
    | 3 => a⁻¹
    | 4 => a * b⁻¹
    | 5 => b * a⁻¹
    | 6 => a * b
    | _ => b⁻¹ * a⁻¹
  let M : Set G := ⋂ k : Fin 8, (fun y ↦ g8 k * y) ⁻¹' twistedSolutionSet G α.toMonoidHom 3
  have hM_gt : (0 : ℝ) < (TauCeti.haarProb G).real M := by
    have hbound := MeasureTheory.haarProb_real_iInter_preimage_mul_gt (G := G) (n := 8)
      (by decide) g8 hmeas (ε := 1 / 8) (by norm_num; exact hm)
    norm_num at hbound
    exact hbound
  obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_haarProb_real_pos hM_gt
  have hmem : ∀ k : Fin 8, g8 k * x ∈ twistedSolutionSet G α.toMonoidHom 3 := Set.mem_iInter.mp hx
  exact commutatorElement_commutatorElement_eq_one_of_twisted_eight hα
    (by simpa only [g8, Fin.val_zero, one_mul] using hmem 0)
    (hmem 1) (hmem 2) (hmem 3) (hmem 4) (hmem 5) (hmem 6) (hmem 7)

/-- **Order-$3$ splitting rigidity on compact topological groups**: if $G$ is a compact
topological group and $\alpha \in \mathrm{Aut}(G)$ satisfies $\alpha^3 = 1$ with measurable
solution set $X_{3,\alpha}(G)$ of real-valued normalized Haar probability strictly greater than
$7 / 8$ (without assuming continuity of $\alpha$), then $X_{3,\alpha}(G) = G$. -/
theorem twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : MulAut G) (hα : α ^ 3 = 1)
    (hmeas : MeasurableSet (twistedSolutionSet G α.toMonoidHom 3))
    (hm : (7 / 8 : ℝ) < (TauCeti.haarProb G).real (twistedSolutionSet G α.toMonoidHom 3)) :
    twistedSolutionSet G α.toMonoidHom 3 = Set.univ := by
  let X : Set G := twistedSolutionSet G α.toMonoidHom 3
  -- Step 1: Deduce that `G` is `2`-Engel from the eight-translate intersection.
  have h2Engel : IsBoundedEngel 2 G :=
    isBoundedEngel_two_of_haarProb_real_gt_seven_eighths hα hmeas hm
  ext g
  simp only [Set.mem_univ, iff_true]
  -- Step 2: Shift by `g` to obtain `Z = X ∩ g⁻¹ X` of measure `> 3 / 4` where `R` is constant.
  let Z : Set G := X ∩ (fun y ↦ g * y) ⁻¹' X
  have hZ_meas : MeasurableSet Z :=
    hmeas.inter (hmeas.preimage (continuous_const_mul g).measurable)
  have hZ_gt : (3 / 4 : ℝ) < (TauCeti.haarProb G).real Z := by
    have := haarProb_real_inter_preimage_mul_gt hmeas g hm
    linarith
  obtain ⟨x₀, hx₀⟩ :=
    MeasureTheory.nonempty_of_haarProb_real_pos (lt_trans (by norm_num) hZ_gt)
  have hR_eq : ∀ u ∈ Z, (g * α g * α (α g))⁻¹ = twistedThreeResidual α g u :=
    fun _ hu ↦ twistedThreeResidual_eq_inv_of_mem α hu.1 hu.2
  -- Step 3: Shift by `x₀` to get `W = Z ∩ x₀⁻¹ Z` of measure `> 1 / 2` where `C(x₀, -)` is `R₀⁻¹`.
  let W : Set G := Z ∩ (fun y ↦ x₀ * y) ⁻¹' Z
  have hW_meas : MeasurableSet W :=
    hZ_meas.inter (hZ_meas.preimage (continuous_const_mul x₀).measurable)
  have hW_gt : (1 / 2 : ℝ) < (TauCeti.haarProb G).real W := by
    have := haarProb_real_inter_preimage_mul_gt hZ_meas x₀ hZ_gt
    linarith
  obtain ⟨y₀, hy₀⟩ :=
    MeasureTheory.nonempty_of_haarProb_real_pos (lt_trans (by norm_num) hW_gt)
  let R₀ : G := (g * α g * α (α g))⁻¹
  have hW_id : ∀ y ∈ W,
      R₀⁻¹ = ⁅⁅x₀, α g⁆, y⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y)⁆ := by
    intro y hy
    have hmul := twistedThreeResidual_mul α g x₀ y
    rw [← hR_eq (x₀ * y) hy.2, ← hR_eq x₀ hx₀, ← hR_eq y hy.1] at hmul
    have hcancel : 1 = R₀ * ⁅⁅x₀, α g⁆, y⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y)⁆ := by
      apply mul_left_cancel (a := R₀)
      simpa only [R₀, mul_one, mul_assoc] using hmul
    calc R₀⁻¹ = R₀⁻¹ * 1 := (mul_one R₀⁻¹).symm
      _ = R₀⁻¹ * (R₀ * (⁅⁅x₀, α g⁆, y⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y)⁆)) := by
          rw [hcancel]; simp only [mul_assoc]
      _ = ⁅⁅x₀, α g⁆, y⁆ * ⁅⁅α (α g), α (α x₀)⁆, α (α y)⁆ := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
  -- Step 4: Shift by `y₀` and cancel `R₀⁻¹` from the multiplicativity of `C(x₀, -)`.
  let T : Set G := W ∩ (fun z ↦ y₀ * z) ⁻¹' W
  have hT_gt : (0 : ℝ) < (TauCeti.haarProb G).real T := by
    have := haarProb_real_inter_preimage_mul_gt hW_meas y₀ hW_gt
    linarith
  obtain ⟨z, hz⟩ := MeasureTheory.nonempty_of_haarProb_real_pos hT_gt
  have hy₀_eq := hW_id y₀ hy₀
  have hz_eq := hW_id z hz.1
  have hyz_eq := hW_id (y₀ * z) hz.2
  rw [twistedThreeStepFive_mul, ← hy₀_eq, ← hz_eq] at hyz_eq
  have hR₀_inv_eq_one : R₀⁻¹ = 1 := by
    apply mul_left_cancel (a := R₀⁻¹)
    rw [mul_one]
    exact hyz_eq.symm
  have hsol : g * α g * α (α g) = 1 := by simpa [R₀] using hR₀_inv_eq_one
  simpa [X, mem_twistedSolutionSet_iff, twistedPowProd_three] using hsol

/-- `ℝ≥0∞`-valued form of
`Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths`. -/
theorem twistedSolutionSet_three_eq_univ_of_haarProb_gt_seven_eighths {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : MulAut G) (hα : α ^ 3 = 1)
    (hmeas : MeasurableSet (twistedSolutionSet G α.toMonoidHom 3))
    (hm : (7 / 8 : ℝ≥0∞) < TauCeti.haarProb G (twistedSolutionSet G α.toMonoidHom 3)) :
    twistedSolutionSet G α.toMonoidHom 3 = Set.univ := by
  have hm_real :
      (7 / 8 : ℝ) < (TauCeti.haarProb G).real (twistedSolutionSet G α.toMonoidHom 3) := by
    have hlt := ENNReal.toReal_strict_mono (MeasureTheory.measure_ne_top (TauCeti.haarProb G) _) hm
    have hlhs : ((7 / 8 : ℝ≥0∞)).toReal = (7 / 8 : ℝ) := by
      simp [ENNReal.toReal_div]
    rwa [hlhs, ← MeasureTheory.measureReal_def] at hlt
  exact twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths α hα hmeas hm_real

private lemma measurableSet_twistedSolutionSet_continuousAut {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [MeasurableSpace G] [BorelSpace G]
    (α : TauCeti.ContinuousAut G) :
    MeasurableSet (twistedSolutionSet G α.toMulAut.toMonoidHom 3) := by
  have hcont : Continuous (α.toMulAut.toMonoidHom : G → G) := by
    rw [MulEquiv.coe_toMonoidHom, TauCeti.ContinuousAut.coe_toMulAut]
    exact α.continuous.congr fun _ ↦ rfl
  exact (isClosed_twistedSolutionSet hcont 3).measurableSet

/-- Continuous-automorphism `ℝ≥0∞`-valued $7 / 8$ splitting rigidity on a $T_1$ compact
topological group, discharging measurability automatically via `Group.isClosed_twistedSolutionSet`.
-/
theorem twistedSolutionSet_three_eq_univ_of_continuousAut_gt_seven_eighths {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : TauCeti.ContinuousAut G) (hα : α ^ 3 = 1)
    (hm : (7 / 8 : ℝ≥0∞) <
      TauCeti.haarProb G (twistedSolutionSet G α.toMulAut.toMonoidHom 3)) :
    twistedSolutionSet G α.toMulAut.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_haarProb_gt_seven_eighths α.toMulAut
    (by rw [← map_pow, hα, map_one]) (measurableSet_twistedSolutionSet_continuousAut α) hm

/-- Continuous-automorphism real-valued $7 / 8$ splitting rigidity on a $T_1$ compact
topological group. -/
theorem twistedSolutionSet_three_eq_univ_of_continuousAut_real_gt_seven_eighths {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (α : TauCeti.ContinuousAut G) (hα : α ^ 3 = 1)
    (hm : (7 / 8 : ℝ) <
      (TauCeti.haarProb G).real (twistedSolutionSet G α.toMulAut.toMonoidHom 3)) :
    twistedSolutionSet G α.toMulAut.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths α.toMulAut
    (by rw [← map_pow, hα, map_one]) (measurableSet_twistedSolutionSet_continuousAut α) hm

/-- Corollary of `Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths` at the
weaker threshold $15 / 16$: if $G$ is a compact topological group and $\alpha \in \mathrm{Aut}(G)$
satisfies $\alpha^3 = 1$ with measurable solution set $X_{3,\alpha}(G)$ of real-valued normalized
Haar probability strictly greater than $15 / 16$ (without assuming continuity of $\alpha$), then
$X_{3,\alpha}(G) = G$. -/
theorem twistedSolutionSet_three_eq_univ_of_haarProb_real_gt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : MulAut G) (hα : α ^ 3 = 1)
    (hmeas : MeasurableSet (twistedSolutionSet G α.toMonoidHom 3))
    (hm : (15 / 16 : ℝ) < (TauCeti.haarProb G).real (twistedSolutionSet G α.toMonoidHom 3)) :
    twistedSolutionSet G α.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths α hα hmeas
    (lt_trans (by norm_num) hm)

/-- `ℝ≥0∞`-valued form of `Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt`. -/
theorem twistedSolutionSet_three_eq_univ_of_haarProb_gt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : MulAut G) (hα : α ^ 3 = 1)
    (hmeas : MeasurableSet (twistedSolutionSet G α.toMonoidHom 3))
    (hm : (15 / 16 : ℝ≥0∞) < TauCeti.haarProb G (twistedSolutionSet G α.toMonoidHom 3)) :
    twistedSolutionSet G α.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_haarProb_gt_seven_eighths α hα hmeas
    (lt_trans
      ((ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
        (by norm_num [ENNReal.toReal_div]))
      hm)

/-- Continuous-automorphism form of `Group.twistedSolutionSet_three_eq_univ_of_haarProb_gt` on a
$T_1$ compact topological group, discharging measurability automatically via
`Group.isClosed_twistedSolutionSet`. -/
theorem twistedSolutionSet_three_eq_univ_of_continuousAut_haarProb_gt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : TauCeti.ContinuousAut G) (hα : α ^ 3 = 1)
    (hm : (15 / 16 : ℝ≥0∞) <
      TauCeti.haarProb G (twistedSolutionSet G α.toMulAut.toMonoidHom 3)) :
    twistedSolutionSet G α.toMulAut.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_haarProb_gt α.toMulAut
    (by rw [← map_pow, hα, map_one]) (measurableSet_twistedSolutionSet_continuousAut α) hm

/-- Real-valued continuous-automorphism form of
`Group.twistedSolutionSet_three_eq_univ_of_haarProb_real_gt` on a $T_1$ compact topological group.
-/
theorem twistedSolutionSet_three_eq_univ_of_continuousAut_haarProb_real_gt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (α : TauCeti.ContinuousAut G) (hα : α ^ 3 = 1)
    (hm : (15 / 16 : ℝ) <
      (TauCeti.haarProb G).real (twistedSolutionSet G α.toMulAut.toMonoidHom 3)) :
    twistedSolutionSet G α.toMulAut.toMonoidHom 3 = Set.univ :=
  twistedSolutionSet_three_eq_univ_of_continuousAut_real_gt_seven_eighths α hα
    (lt_trans (by norm_num) hm)

end CompactOrderThree

/-! ### 2. Upper Bounds on $c_3$ and the Alternating Witness $A_4$ -/

section BoundsAndWitness

/-- If $G$ is a finite group and $\varphi \in \mathrm{Aut}(G)$ satisfies $\varphi^3 = 1$ with
$r_3(G, \varphi) \ne 1$, then $r_3(G, \varphi) \le 7 / 8$. -/
theorem splittingRatio_three_le_seven_eighths_of_ne_one {G : Type*} [Group G] [Finite G]
    {φ : MulAut G} (hφ : φ ^ 3 = 1) (hne : splittingRatio G φ 3 ≠ 1) :
    splittingRatio G φ 3 ≤ 7 / 8 := by
  by_contra hlt
  push Not at hlt
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hm : (7 / 8 : ℝ) <
      (TauCeti.haarProb G).real (twistedSolutionSet G φ.toMonoidHom 3) := by
    rwa [TauCeti.haarProb_real_apply, ← splittingRatio_def]
  have huniv := twistedSolutionSet_three_eq_univ_of_haarProb_real_gt_seven_eighths φ hφ
    MeasurableSet.of_discrete hm
  exact hne ((splittingRatio_eq_one_iff φ 3).mpr huniv)

/-- For every class `C : FiniteGrp.{u} → Prop`, $c_3(\mathcal{C}) \le 7 / 8$. -/
theorem classSplittingRatioSup_three_le_seven_eighths (C : FiniteGrp.{u} → Prop) :
    classSplittingRatioSup C 3 ≤ 7 / 8 := by
  rw [classSplittingRatioSup_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨G, -, φ, hφ, hne, rfl⟩
  exact splittingRatio_three_le_seven_eighths_of_ne_one hφ hne

/-- If $G$ is a finite group and $\varphi \in \mathrm{Aut}(G)$ satisfies $\varphi^3 = 1$ with
$r_3(G, \varphi) \ne 1$, then $r_3(G, \varphi) \le 15 / 16$ (weaker corollary of
`Group.splittingRatio_three_le_seven_eighths_of_ne_one`). -/
theorem splittingRatio_three_le_fifteen_sixteenths_of_ne_one {G : Type*} [Group G] [Finite G]
    {φ : MulAut G} (hφ : φ ^ 3 = 1) (hne : splittingRatio G φ 3 ≠ 1) :
    splittingRatio G φ 3 ≤ 15 / 16 :=
  (splittingRatio_three_le_seven_eighths_of_ne_one hφ hne).trans (by norm_num)

/-- For every class `C : FiniteGrp.{u} → Prop`, $c_3(\mathcal{C}) \le 15 / 16$ (weaker corollary
of `Group.classSplittingRatioSup_three_le_seven_eighths`). -/
theorem classSplittingRatioSup_three_le_fifteen_sixteenths (C : FiniteGrp.{u} → Prop) :
    classSplittingRatioSup C 3 ≤ 15 / 16 :=
  (classSplittingRatioSup_three_le_seven_eighths C).trans (by norm_num)

/-- Over all finite groups, $c_3(\mathcal{F}) < 1$. -/
theorem classSplittingRatioSup_all_three_lt_one :
    classSplittingRatioSup allFiniteGroups.{u} 3 < 1 :=
  (classSplittingRatioSup_three_le_seven_eighths allFiniteGroups.{u}).trans_lt (by norm_num)

/-- Over all finite solvable groups, $c_3(\mathcal{S}) < 1$. -/
theorem classSplittingRatioSup_solvable_three_lt_one :
    classSplittingRatioSup solvableFiniteGroups.{u} 3 < 1 :=
  (classSplittingRatioSup_three_le_seven_eighths solvableFiniteGroups.{u}).trans_lt
    (by norm_num)

/-- The alternating group $A_4$ (`alternatingGroup (Fin 4)`) is solvable. -/
theorem isSolvable_alternating_fin_four : IsSolvable (alternatingGroup (Fin 4)) :=
  alternatingGroup.isSolvable (by simp)

private lemma alternating_fin_four_pow_three_eq_one_iff (g : alternatingGroup (Fin 4)) :
    g ^ 3 = 1 ↔ g = 1 ∨ g ∉ alternatingGroup.kleinFour (Fin 4) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hcoe := alternatingGroup.coe_kleinFour_of_card_eq_four (α := Fin 4) h4
  by_cases hg : g ∈ alternatingGroup.kleinFour (Fin 4)
  · have hg' : g = 1 ∨ (g : Equiv.Perm (Fin 4)).cycleType = {2, 2} := by
      have hm : g ∈ ({1} : Set (alternatingGroup (Fin 4))) ∪
          {h : alternatingGroup (Fin 4) | (h : Equiv.Perm (Fin 4)).cycleType = {2, 2}} := by
        rwa [← hcoe]
      simpa only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] using hm
    rcases hg' with rfl | hct
    · simp
    · have hord : orderOf (g : Equiv.Perm (Fin 4)) = 2 := by
        rw [← Equiv.Perm.lcm_cycleType, hct]
        decide
      have hsq : g ^ 2 = 1 := by
        apply Subtype.ext
        simp [OneMemClass.coe_one, ← hord]
      have hne1 : g ≠ 1 := by
        intro h1
        rw [h1, OneMemClass.coe_one, orderOf_one] at hord
        omega
      have hcube : g ^ 3 = g := by
        calc g ^ 3 = g ^ 2 * g := rfl
          _ = 1 * g := by rw [hsq]
          _ = g := one_mul g
      simp [hcube, hne1, hg]
  · simp only [hg, not_false_eq_true, or_true, iff_true]
    have hnot : (g : Equiv.Perm (Fin 4)).cycleType ≠ {} ∧
        (g : Equiv.Perm (Fin 4)).cycleType ≠ {2, 2} := by
      have hm : g ∉ ({1} : Set (alternatingGroup (Fin 4))) ∪
          {h : alternatingGroup (Fin 4) | (h : Equiv.Perm (Fin 4)).cycleType = {2, 2}} := by
        rwa [← hcoe]
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at hm
      refine ⟨?_, hm.2⟩
      intro hemp
      apply hm.1
      apply Subtype.ext
      exact Equiv.Perm.cycleType_eq_zero.mp hemp
    have hsign : Equiv.Perm.sign (g : Equiv.Perm (Fin 4)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp g.2
    rw [Equiv.Perm.sign_of_cycleType] at hsign
    have hsum : (g : Equiv.Perm (Fin 4)).cycleType.sum ≤ 4 := by
      rw [Equiv.Perm.sum_cycleType]
      exact (g : Equiv.Perm (Fin 4)).support.card_le_univ.trans_eq (by simp)
    have hge2 : ∀ k ∈ (g : Equiv.Perm (Fin 4)).cycleType, 2 ≤ k :=
      fun _ hk ↦ Equiv.Perm.two_le_of_mem_cycleType hk
    have hle_sum : 2 * (g : Equiv.Perm (Fin 4)).cycleType.card ≤
        (g : Equiv.Perm (Fin 4)).cycleType.sum := by
      simpa [smul_eq_mul, mul_comm] using Multiset.card_nsmul_le_sum hge2
    have hcard_le : (g : Equiv.Perm (Fin 4)).cycleType.card ≤ 2 := by omega
    have hcard_ne0 : (g : Equiv.Perm (Fin 4)).cycleType.card ≠ 0 := by
      intro h0
      exact hnot.1 (Multiset.card_eq_zero.mp h0)
    have hcard_cases : (g : Equiv.Perm (Fin 4)).cycleType.card = 1 ∨
        (g : Equiv.Perm (Fin 4)).cycleType.card = 2 := by omega
    rcases hcard_cases with h1 | h2
    · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp h1
      have hk2 : 2 ≤ k := hge2 k (by rw [hk]; exact Multiset.mem_singleton_self k)
      have hk4 : k ≤ 4 := by
        have hs : (g : Equiv.Perm (Fin 4)).cycleType.sum = k := by rw [hk, Multiset.sum_singleton]
        omega
      rw [hk, Multiset.sum_singleton, Multiset.card_singleton] at hsign
      interval_cases k
      · exact absurd hsign (by decide)
      · have hord : orderOf (g : Equiv.Perm (Fin 4)) = 3 := by
          rw [← Equiv.Perm.lcm_cycleType, hk]
          decide
        apply Subtype.ext
        simp [OneMemClass.coe_one, ← hord]
      · exact absurd hsign (by decide)
    · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
      have ha2 : 2 ≤ a := hge2 a (by rw [hab]; simp)
      have hb2 : 2 ≤ b := hge2 b (by rw [hab]; simp)
      have hsum_ab : (g : Equiv.Perm (Fin 4)).cycleType.sum = a + b := by rw [hab]; simp
      have ha_eq : a = 2 := by omega
      have hb_eq : b = 2 := by omega
      rw [ha_eq, hb_eq] at hab
      exact absurd hab hnot.2

end BoundsAndWitness

end Group

/-- Exact exponent-$3$ count for $A_4$: $e_{A_4}(3) = 9$. -/
theorem Monoid.exponentType_alternating_fin_four_three :
    Monoid.exponentType (alternatingGroup (Fin 4)) 3 = 9 := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four h4
  have hcardK : Nat.card (alternatingGroup.kleinFour (Fin 4)) = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four h4
  let S : Set (alternatingGroup (Fin 4)) := Monoid.powSolSet 3 (alternatingGroup (Fin 4))
  let K : Set (alternatingGroup (Fin 4)) :=
    (alternatingGroup.kleinFour (Fin 4) : Set (alternatingGroup (Fin 4)))
  have hcompl : Sᶜ = K \ {1} := by
    ext g
    simp only [S, K, Set.mem_compl_iff, Monoid.mem_powSolSet_iff,
      Group.alternating_fin_four_pow_three_eq_one_iff, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff]
    tauto
  have hK_ncard : K.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact hcardK
  have hdiff_ncard : (K \ {1}).ncard = 3 := by
    have h1K : (1 : alternatingGroup (Fin 4)) ∈ K := (alternatingGroup.kleinFour (Fin 4)).one_mem
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (s := ({1} : Set (alternatingGroup (Fin 4)))) (t := K)
      (Set.singleton_subset_iff.mpr h1K) (Set.toFinite K)
    rw [Set.ncard_singleton, hK_ncard] at hadd
    omega
  have htot := Set.ncard_add_ncard_compl S
  rw [hcardA4, hcompl, hdiff_ncard] at htot
  rw [Monoid.exponentType_def, Nat.card_coe_set_eq]
  change S.ncard = 9
  omega

namespace Group

section AlternatingWitness

/-- Solvable lower-bound witness on $A_4$ (order $12$): $r_3(A_4, \mathrm{id}) = 3 / 4$. -/
theorem splittingRatio_alternating_fin_four_id_three :
    splittingRatio (alternatingGroup (Fin 4)) 1 3 = 3 / 4 := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  rw [splittingRatio_id, Monoid.exponentType_alternating_fin_four_three, hcard]
  norm_num

/-- Lower bound $3 / 4 \le c_3(\mathcal{S})$ witnessed by $A_4$. -/
theorem three_fourths_le_classSplittingRatioSup_solvable_three :
    3 / 4 ≤ classSplittingRatioSup solvableFiniteGroups.{u} 3 := by
  rw [← splittingRatio_alternating_fin_four_id_three]
  have hsolv : solvableFiniteGroups (FiniteGrp.of (ULift.{u} (alternatingGroup (Fin 4)))) := by
    rw [solvableFiniteGroups_apply]
    have _ : IsSolvable (alternatingGroup (Fin 4)) := isSolvable_alternating_fin_four
    exact isSolvable_of_isSolvable_injective
      (f := (MulEquiv.ulift (α := alternatingGroup (Fin 4))).toMonoidHom)
      (MulEquiv.ulift (α := alternatingGroup (Fin 4))).injective
  exact splittingRatio_le_classSplittingRatioSup_ulift hsolv (one_pow 3) (by
    rw [splittingRatio_alternating_fin_four_id_three]; norm_num)

/-- Lower bound $3 / 4 \le c_3(\mathcal{F})$ witnessed by $A_4$. -/
theorem three_fourths_le_classSplittingRatioSup_all_three :
    3 / 4 ≤ classSplittingRatioSup allFiniteGroups.{u} 3 :=
  three_fourths_le_classSplittingRatioSup_solvable_three.trans
    (classSplittingRatioSup_solvable_le_all 3)

end AlternatingWitness

end Group
