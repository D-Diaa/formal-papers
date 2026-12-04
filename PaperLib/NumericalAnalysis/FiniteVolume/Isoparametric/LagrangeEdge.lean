module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Green.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Trace

/-!
# Equidistant Isoparametric Lagrange Edges and Segment Chains

This module develops equidistant isoparametric Lagrange curves of arbitrary degree `k + 1` on
`[0, 1]` valued in real modules and normed spaces, explicit quadratic (`k = 1`) and cubic
(`k = 2`) curved edge parametrizations with analytic derivatives, piecewise-`C¹` closed segment
chains on `ℂ` with exact Green circulation sums, and non-straight parabolic and unit-square
witnesses.

## Main declarations

* Equidistant isoparametric Lagrange edges: `isoLagrangeNode`, `isoLagrangeBasis`,
  `isoLagrangeEdge`, `eval_isoLagrangeBasis_self`, `eval_isoLagrangeBasis_of_ne`,
  `sum_isoLagrangeBasis`, `sum_eval_isoLagrangeBasis`, `eval_isoLagrangeBasis_one_sub`,
  `isoLagrangeEdge_node`, `isoLagrangeEdge_zero`, `isoLagrangeEdge_one`, `isoLagrangeEdge_const`,
  `isoLagrangeEdge_straight_eq_lineMap`, `isoLagrangeEdge_comp_one_sub`,
  `isoLagrangeEdge_affineMap`, `contDiff_isoLagrangeEdge`, `isPiecewiseC1On_isoLagrangeEdge`,
  `absolutelyContinuousOnInterval_isoLagrangeEdge`, `addHaar_image_isoLagrangeEdge_eq_zero`,
  `volume_image_isoLagrangeEdge_eq_zero`, `volume_image_isoLagrangeEdge_euclidean_eq_zero`.
* Explicit quadratic and cubic curved edges: `quadEdge`, `quadEdgeDeriv`,
  `quadEdge_eq_isoLagrangeEdge`, `quadEdge_zero`, `quadEdge_half`, `quadEdge_one`,
  `quadEdge_const`, `quadEdge_straight`, `quadEdgeDeriv_straight`, `quadEdge_comp_one_sub`,
  `quadEdgeDeriv_comp_one_sub`, `hasDerivAt_quadEdge`, `deriv_quadEdge`, `contDiff_quadEdge`,
  `isPiecewiseC1On_quadEdge`, `absolutelyContinuousOnInterval_quadEdge`,
  `volume_image_quadEdge_eq_zero`, `cubicEdge`, `cubicEdgeDeriv`, `cubicEdge_eq_isoLagrangeEdge`,
  `cubicEdge_zero`, `cubicEdge_oneThird`, `cubicEdge_twoThirds`, `cubicEdge_one`,
  `cubicEdge_const`, `cubicEdge_straight`, `cubicEdgeDeriv_straight`, `cubicEdge_comp_one_sub`,
  `cubicEdgeDeriv_comp_one_sub`, `hasDerivAt_cubicEdge`, `deriv_cubicEdge`, `contDiff_cubicEdge`,
  `isPiecewiseC1On_cubicEdge`, `absolutelyContinuousOnInterval_cubicEdge`,
  `volume_image_cubicEdge_eq_zero`.
* Piecewise-`C¹` segment chains on `ℂ`: `segmentChain`, `segmentChain_eqOn_Ico`,
  `segmentChain_eqOn_Ioo`, `segmentChain_zero`, `segmentChain_nat`, `segmentChain_length`,
  `segmentChain_closed`, `isPiecewiseC1On_segmentChain`,
  `absolutelyContinuousOnInterval_segmentChain`, `volume_image_segmentChain_eq_zero`,
  `intervalIntegrable_circulationFun_segmentChain`, `integral_circulationFun_segmentChain`.
* Witnesses: `unitSquareVertices`, `unitSquareSegmentChain`, `unitSquareSegmentChain_closed`,
  `isPiecewiseC1On_unitSquareSegmentChain`, `absolutelyContinuousOnInterval_unitSquareSegmentChain`,
  `volume_image_unitSquareSegmentChain_eq_zero`, `integral_circulationFun_unitSquareSegmentChain`.

## References

* S. C. Brenner and L. R. Scott (2002), *The Mathematical Theory of Finite Element Methods*,
  2nd ed., Springer-Verlag, New York, `doi:10.1007/978-1-4757-3658-8`.
* W. Gautschi (2011), *Numerical Analysis*, 2nd ed., Birkhäuser, Boston,
  `doi:10.1007/978-0-8176-8259-0`.
* M. Lenoir (1986), *Optimal Isoparametric Finite Elements and Error Estimates for Domains Involving
  Curved Boundaries*, SIAM Journal on Numerical Analysis, `doi:10.1137/0723036`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Polynomial Topology

namespace PaperLib.NumericalAnalysis.Isoparametric

/-! ### Private Helpers -/

private lemma poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ p.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private lemma affineMap_lineMap_real (a b t : ℝ) :
    AffineMap.lineMap a b t = (b - a) * t + a := by
  simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]
  ring

private lemma isPiecewiseC1On_comp_lineMap_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {c d t₀ : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ c d) :
    TauCeti.IsPiecewiseC1On (fun t ↦ γ (AffineMap.lineMap c d (t - t₀))) t₀ (t₀ + 1) := by
  have ht0 : t₀ ≤ t₀ + 1 := by linarith
  by_cases hcd : c = d
  · subst hcd
    have hconst : (fun t ↦ γ (AffineMap.lineMap c c (t - t₀))) = fun _ ↦ γ c := by
      ext t
      simp [AffineMap.lineMap_same]
    rw [hconst]
    exact TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  · let θ : ℝ → ℝ := fun t ↦ AffineMap.lineMap c d (t - t₀)
    have hθ_eq : ∀ t, θ t = (d - c) * (t - t₀) + c := fun t ↦ by
      simp [θ, affineMap_lineMap_real]
    have hθ_cd : ContDiff ℝ 1 θ := by
      have hfun : θ = fun t ↦ (d - c) * (t - t₀) + c := funext hθ_eq
      rw [hfun]
      fun_prop
    have hθ_cont : Continuous θ := hθ_cd.continuous
    have hmap_uIcc : MapsTo θ (uIcc t₀ (t₀ + 1)) (uIcc c d) := by
      intro t ht
      rw [uIcc_of_le ht0] at ht
      have h01 : t - t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hseg : θ t ∈ segment ℝ c d :=
        (convex_segment c d).lineMap_mem (left_mem_segment ℝ c d) (right_mem_segment ℝ c d) h01
      rwa [segment_eq_uIcc] at hseg
    obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
    let ψ : ℝ → ℝ := fun y ↦ t₀ + (y - c) / (d - c)
    let q : Finset ℝ := p.image ψ
    have hψ_θ : ∀ t, ψ (θ t) = t := fun t ↦ by
      rw [hθ_eq]
      simp only [ψ]
      have hdc : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
      field_simp [hdc]
      ring
    refine TauCeti.IsPiecewiseC1On.of_breakpoints
      (hγ.continuousOn.comp hθ_cont.continuousOn hmap_uIcc) q ?_ fun u v huv hdisj ↦ ?_
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, hyp, rfl⟩
      have hy : y ∈ Ioo (min c d) (max c d) := hp hyp
      rw [min_eq_left ht0, max_eq_right ht0]
      have h01 : (y - c) / (d - c) ∈ Ioo (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hcd with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hy
          have hdc : 0 < d - c := sub_pos.mpr hlt
          exact ⟨div_pos (sub_pos.mpr hy.1) hdc, (div_lt_one hdc).mpr (by linarith [hy.2])⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hy
          have hcd_pos : 0 < c - d := sub_pos.mpr hgt
          have hrew : (y - c) / (d - c) = (c - y) / (c - d) := by
            field_simp [hcd_pos.ne']
            ring
          rw [hrew]
          exact ⟨div_pos (sub_pos.mpr hy.2) hcd_pos,
            (div_lt_one hcd_pos).mpr (by linarith [hy.1])⟩
      exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
    · rcases le_or_gt v u with hvu | huv_lt
      · intro t ht
        have hpt : Icc u v = {t} := by
          ext s
          simp only [mem_Icc, mem_singleton_iff]
          exact ⟨fun hs ↦ le_antisymm (hs.2.trans (hvu.trans ht.1)) (ht.2.trans (hvu.trans hs.1)),
            fun hs ↦ hs ▸ ht⟩
        rw [hpt]
        exact contDiffWithinAt_singleton
      · have hsub_u : Icc u v ⊆ uIcc t₀ (t₀ + 1) := huv
        rcases lt_or_gt_of_ne hcd with hlt | hgt
        · have himg : MapsTo θ (Icc u v) (Icc (θ u) (θ v)) := fun t ht ↦ by
            rw [hθ_eq, hθ_eq, hθ_eq]
            exact ⟨by nlinarith [ht.1, hlt.le], by nlinarith [ht.2, hlt.le]⟩
          have hIcc_sub : Icc (θ u) (θ v) ⊆ uIcc c d := by
            intro y hy
            have hyu : θ u ∈ uIcc c d := hmap_uIcc (hsub_u ⟨le_rfl, huv_lt.le⟩)
            have hyv : θ v ∈ uIcc c d := hmap_uIcc (hsub_u ⟨huv_lt.le, le_rfl⟩)
            exact uIcc_subset_uIcc hyu hyv (Icc_subset_uIcc hy)
          have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (θ u) (θ v)) := by
            rw [Set.disjoint_left]
            intro y hyp hyIoo
            have hqmem : ψ y ∈ (↑q : Set ℝ) :=
              Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ (Finset.mem_coe.mp hyp))
            have hdc : 0 < d - c := sub_pos.mpr hlt
            have hmemIoo : ψ y ∈ Ioo u v := by
              rw [← hψ_θ u, ← hψ_θ v]
              simp only [ψ, mem_Ioo]
              constructor <;> linarith [hyIoo.1, hyIoo.2,
                div_lt_div_of_pos_right (sub_lt_sub_right hyIoo.1 c) hdc,
                div_lt_div_of_pos_right (sub_lt_sub_right hyIoo.2 c) hdc]
            exact Set.disjoint_left.mp hdisj hqmem hmemIoo
          exact (hC1 (θ u) (θ v) hIcc_sub hdisj').comp hθ_cd.contDiffOn himg
        · have himg : MapsTo θ (Icc u v) (Icc (θ v) (θ u)) := fun t ht ↦ by
            rw [hθ_eq, hθ_eq, hθ_eq]
            exact ⟨by nlinarith [ht.2, hgt.le], by nlinarith [ht.1, hgt.le]⟩
          have hIcc_sub : Icc (θ v) (θ u) ⊆ uIcc c d := by
            intro y hy
            have hyu : θ u ∈ uIcc c d := hmap_uIcc (hsub_u ⟨le_rfl, huv_lt.le⟩)
            have hyv : θ v ∈ uIcc c d := hmap_uIcc (hsub_u ⟨huv_lt.le, le_rfl⟩)
            exact uIcc_subset_uIcc hyv hyu (Icc_subset_uIcc hy)
          have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (θ v) (θ u)) := by
            rw [Set.disjoint_left]
            intro y hyp hyIoo
            have hqmem : ψ y ∈ (↑q : Set ℝ) :=
              Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ (Finset.mem_coe.mp hyp))
            have hcd_pos : 0 < c - d := sub_pos.mpr hgt
            have hψ_eq : ∀ z, ψ z = t₀ + (c - z) / (c - d) := fun z ↦ by
              simp only [ψ]
              field_simp [hcd_pos.ne']
              ring
            have hmemIoo : ψ y ∈ Ioo u v := by
              rw [← hψ_θ u, ← hψ_θ v, hψ_eq y, hψ_eq (θ u), hψ_eq (θ v)]
              simp only [mem_Ioo]
              constructor <;> linarith [
                div_lt_div_of_pos_right (sub_lt_sub_left hyIoo.2 c) hcd_pos,
                div_lt_div_of_pos_right (sub_lt_sub_left hyIoo.1 c) hcd_pos]
            exact Set.disjoint_left.mp hdisj hqmem hmemIoo
          exact (hC1 (θ v) (θ u) hIcc_sub hdisj').comp hθ_cd.contDiffOn himg

/-! ### 1. Equidistant Isoparametric Lagrange Curves -/

section IsoLagrange

/-- The `j`-th equidistant Lagrange node `(j : ℝ) / (k + 1)` on `[0, 1]` for degree `k + 1`. -/
def isoLagrangeNode (k : ℕ) (j : Fin (k + 2)) : ℝ :=
  (j.1 : ℝ) / ((k : ℝ) + 1)

/-- Definitional formula for `isoLagrangeNode`. -/
theorem isoLagrangeNode_def (k : ℕ) (j : Fin (k + 2)) :
    isoLagrangeNode k j = (j.1 : ℝ) / ((k : ℝ) + 1) := by rfl

@[simp, grind =]
theorem isoLagrangeNode_zero (k : ℕ) : isoLagrangeNode k 0 = 0 := by
  simp [isoLagrangeNode]

@[simp, grind =]
theorem isoLagrangeNode_last (k : ℕ) : isoLagrangeNode k (Fin.last (k + 1)) = 1 := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp [isoLagrangeNode, div_self hk]

@[simp, grind =]
theorem isoLagrangeNode_rev (k : ℕ) (j : Fin (k + 2)) :
    isoLagrangeNode k j.rev = 1 - isoLagrangeNode k j := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [isoLagrangeNode, Fin.val_rev]
  have hle : j.1 ≤ k + 1 := Nat.le_of_lt_succ j.2
  have hcast : ((k + 2 - (j.1 + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) - (j.1 : ℝ) := by
    have hsub : k + 2 - (j.1 + 1) = k + 1 - j.1 := by omega
    rw [hsub, Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  field_simp [hk]

@[simp, grind =]
theorem isoLagrangeNode_one_one : isoLagrangeNode 1 1 = 1 / 2 := by
  norm_num [isoLagrangeNode]

@[simp, grind =]
theorem isoLagrangeNode_two_one : isoLagrangeNode 2 1 = 1 / 3 := by
  norm_num [isoLagrangeNode]

@[simp, grind =]
theorem isoLagrangeNode_two_two : isoLagrangeNode 2 2 = 2 / 3 := by
  norm_num [isoLagrangeNode]

/-- The equidistant Lagrange nodes `isoLagrangeNode k` are strictly increasing. -/
theorem isoLagrangeNode_strictMono (k : ℕ) : StrictMono (isoLagrangeNode k) := by
  intro i j hij
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hk

/-- The equidistant Lagrange nodes `isoLagrangeNode k` are pairwise distinct. -/
theorem isoLagrangeNode_injective (k : ℕ) : Function.Injective (isoLagrangeNode k) :=
  (isoLagrangeNode_strictMono k).injective

/-- Every equidistant Lagrange node lies in `[0, 1]`. -/
theorem isoLagrangeNode_mem_Icc (k : ℕ) (j : Fin (k + 2)) :
    isoLagrangeNode k j ∈ Icc (0 : ℝ) 1 := by
  have h0 := (isoLagrangeNode_strictMono k).monotone (Fin.zero_le j)
  have h1 := (isoLagrangeNode_strictMono k).monotone (Fin.le_last j)
  rw [isoLagrangeNode_zero] at h0
  rw [isoLagrangeNode_last] at h1
  exact ⟨h0, h1⟩

/-- The `j`-th equidistant Lagrange basis polynomial of degree `k + 1` on `[0, 1]`. -/
def isoLagrangeBasis (k : ℕ) (j : Fin (k + 2)) : ℝ[X] :=
  Lagrange.basis Finset.univ (isoLagrangeNode k) j

/-- Definitional formula for `isoLagrangeBasis`. -/
theorem isoLagrangeBasis_def (k : ℕ) (j : Fin (k + 2)) :
    isoLagrangeBasis k j = Lagrange.basis Finset.univ (isoLagrangeNode k) j := by rfl

@[simp, grind =]
theorem eval_isoLagrangeBasis_self (k : ℕ) (j : Fin (k + 2)) :
    (isoLagrangeBasis k j).eval (isoLagrangeNode k j) = 1 :=
  Lagrange.eval_basis_self (isoLagrangeNode_injective k).injOn (Finset.mem_univ j)

@[simp, grind =]
theorem eval_isoLagrangeBasis_of_ne (k : ℕ) {i j : Fin (k + 2)} (hij : i ≠ j) :
    (isoLagrangeBasis k i).eval (isoLagrangeNode k j) = 0 :=
  Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)

/-- Kronecker delta evaluation of `isoLagrangeBasis` at the equidistant nodes. -/
theorem eval_isoLagrangeBasis_node (k : ℕ) (i j : Fin (k + 2)) :
    (isoLagrangeBasis k i).eval (isoLagrangeNode k j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact eval_isoLagrangeBasis_self k i
  · exact eval_isoLagrangeBasis_of_ne k h

/-- Partition of unity for the equidistant Lagrange basis polynomials in `ℝ[X]`. -/
@[simp]
theorem sum_isoLagrangeBasis (k : ℕ) : ∑ j : Fin (k + 2), isoLagrangeBasis k j = 1 :=
  Lagrange.sum_basis (isoLagrangeNode_injective k).injOn Finset.univ_nonempty

@[simp]
theorem sum_eval_isoLagrangeBasis (k : ℕ) (t : ℝ) :
    ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t = 1 := by
  rw [← Polynomial.eval_finsetSum, sum_isoLagrangeBasis, Polynomial.eval_one]

/-- Degree of the equidistant Lagrange basis polynomial `isoLagrangeBasis k j`. -/
theorem natDegree_isoLagrangeBasis (k : ℕ) (j : Fin (k + 2)) :
    (isoLagrangeBasis k j).natDegree = k + 1 := by
  rw [isoLagrangeBasis_def]
  simpa using Lagrange.natDegree_basis (isoLagrangeNode_injective k).injOn (Finset.mem_univ j)

/-- Reversing `t ↦ 1 - t` maps `isoLagrangeBasis k j` to `isoLagrangeBasis k j.rev`. -/
@[simp, grind =]
theorem eval_isoLagrangeBasis_one_sub (k : ℕ) (j : Fin (k + 2)) (t : ℝ) :
    (isoLagrangeBasis k j).eval (1 - t) = (isoLagrangeBasis k j.rev).eval t := by
  simp only [isoLagrangeBasis, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_bij (fun m _ ↦ m.rev) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_erase] at hm ⊢
    exact ⟨Fin.rev_ne_iff.mpr (by simpa using hm.1), Finset.mem_univ _⟩
  · intro m₁ _ m₂ _ h
    exact Fin.rev_injective h
  · intro n hn
    rw [Finset.mem_erase] at hn
    refine ⟨n.rev, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.rev_rev n⟩
    intro heq
    apply hn.1
    rw [← heq, Fin.rev_rev]
  · intro m _
    have hj : isoLagrangeNode k j = 1 - isoLagrangeNode k j.rev := by
      rw [isoLagrangeNode_rev]; ring
    have hm : isoLagrangeNode k m = 1 - isoLagrangeNode k m.rev := by
      rw [isoLagrangeNode_rev]; ring
    rw [hj, hm]
    have hsub1 : (1 - isoLagrangeNode k j.rev) - (1 - isoLagrangeNode k m.rev) =
        -(isoLagrangeNode k j.rev - isoLagrangeNode k m.rev) := by ring
    have hsub2 : (1 - t) - (1 - isoLagrangeNode k m.rev) =
        -(t - isoLagrangeNode k m.rev) := by ring
    rw [hsub1, hsub2, inv_neg, neg_mul_neg]

/-- Linear coordinate reproduction by the equidistant Lagrange basis polynomials. -/
@[simp]
theorem sum_eval_isoLagrangeBasis_mul_node (k : ℕ) (t : ℝ) :
    ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t * isoLagrangeNode k j = t := by
  have hdeg : (Polynomial.X : ℝ[X]).degree < (Finset.univ : Finset (Fin (k + 2))).card := by
    rw [Polynomial.degree_X, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : 1 < k + 2)
  have hinterp := congrArg (Polynomial.eval t)
    (Lagrange.eq_interpolate (isoLagrangeNode_injective k).injOn hdeg).symm
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  simpa [isoLagrangeBasis, mul_comm] using hinterp

/-- Equidistant isoparametric Lagrange curve of degree `k + 1` determined by `k + 2` control
points `pts : Fin (k + 2) → E`. -/
def isoLagrangeEdge {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (k : ℕ) (pts : Fin (k + 2) → E) (t : ℝ) : E :=
  ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • pts j

/-- Definitional formula for `isoLagrangeEdge`. -/
theorem isoLagrangeEdge_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (k : ℕ) (pts : Fin (k + 2) → E) (t : ℝ) :
    isoLagrangeEdge k pts t = ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • pts j := by rfl

section ModuleAPI

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Nodal interpolation property of `isoLagrangeEdge` at each equidistant node. -/
@[simp, grind =]
theorem isoLagrangeEdge_node (k : ℕ) (pts : Fin (k + 2) → E) (j : Fin (k + 2)) :
    isoLagrangeEdge k pts (isoLagrangeNode k j) = pts j := by
  rw [isoLagrangeEdge_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    eval_isoLagrangeBasis_self, one_smul]
  have hzero :
      ∑ i ∈ Finset.univ.erase j, (isoLagrangeBasis k i).eval (isoLagrangeNode k j) • pts i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [eval_isoLagrangeBasis_of_ne k (Finset.mem_erase.mp hi).1, zero_smul]
  rw [hzero, add_zero]

@[simp, grind =]
theorem isoLagrangeEdge_zero (k : ℕ) (pts : Fin (k + 2) → E) :
    isoLagrangeEdge k pts 0 = pts 0 := by
  simpa only [isoLagrangeNode_zero] using isoLagrangeEdge_node k pts 0

@[simp, grind =]
theorem isoLagrangeEdge_one (k : ℕ) (pts : Fin (k + 2) → E) :
    isoLagrangeEdge k pts 1 = pts (Fin.last (k + 1)) := by
  simpa only [isoLagrangeNode_last] using isoLagrangeEdge_node k pts (Fin.last (k + 1))

@[simp]
theorem isoLagrangeEdge_const (k : ℕ) (c : E) (t : ℝ) :
    isoLagrangeEdge k (fun _ ↦ c) t = c := by
  rw [isoLagrangeEdge_def, ← Finset.sum_smul, sum_eval_isoLagrangeBasis, one_smul]

/-- Reversing the parameter `t ↦ 1 - t` reverses the control point ordering via `Fin.rev`. -/
@[simp, grind =]
theorem isoLagrangeEdge_comp_one_sub (k : ℕ) (pts : Fin (k + 2) → E) (t : ℝ) :
    isoLagrangeEdge k pts (1 - t) = isoLagrangeEdge k (pts ∘ Fin.rev) t := by
  simp only [isoLagrangeEdge_def, eval_isoLagrangeBasis_one_sub]
  refine Finset.sum_bij (fun j _ ↦ j.rev) (fun j _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.rev_injective h)
    (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩) (fun j _ ↦ by simp)

/-- Equivariance of `isoLagrangeEdge` under `ℝ`-linear maps. -/
theorem isoLagrangeEdge_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (k : ℕ) (pts : Fin (k + 2) → E) (t : ℝ) :
    f (isoLagrangeEdge k pts t) = isoLagrangeEdge k (f ∘ pts) t := by
  simp [isoLagrangeEdge_def, map_sum, map_smul]

end ModuleAPI

section AffineAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Reduction of `isoLagrangeEdge` to `AffineMap.lineMap` when control points lie on a segment. -/
theorem isoLagrangeEdge_straight_eq_lineMap (k : ℕ) {a b : E} {pts : Fin (k + 2) → E}
    (hpts : ∀ j, pts j = AffineMap.lineMap a b (isoLagrangeNode k j)) (t : ℝ) :
    isoLagrangeEdge k pts t = AffineMap.lineMap a b t := by
  rw [isoLagrangeEdge_def]
  simp_rw [hpts, AffineMap.lineMap_apply_module', smul_add, Finset.sum_add_distrib, smul_smul,
    ← Finset.sum_smul, sum_eval_isoLagrangeBasis_mul_node, sum_eval_isoLagrangeBasis, one_smul]

/-- Straight-segment reduction of `isoLagrangeEdge` on `fun j ↦ lineMap a b (node j)`. -/
@[simp]
theorem isoLagrangeEdge_lineMap (k : ℕ) (a b : E) (t : ℝ) :
    isoLagrangeEdge k (fun j ↦ AffineMap.lineMap a b (isoLagrangeNode k j)) t =
      AffineMap.lineMap a b t :=
  isoLagrangeEdge_straight_eq_lineMap k (fun _ ↦ rfl) t

/-- Equivariance of `isoLagrangeEdge` under affine maps. -/
@[simp, grind =]
theorem isoLagrangeEdge_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : E →ᵃ[ℝ] F) (k : ℕ) (pts : Fin (k + 2) → E) (t : ℝ) :
    T (isoLagrangeEdge k pts t) = isoLagrangeEdge k (T ∘ pts) t := by
  have hT : ∀ x : E, T x = T.linear x + T 0 := fun x ↦ by
    simpa only [vadd_eq_add, add_zero] using T.map_vadd 0 x
  calc
    T (isoLagrangeEdge k pts t)
      = T.linear (∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • pts j) + T 0 := by
          rw [isoLagrangeEdge_def, hT]
    _ = (∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • T.linear (pts j)) +
          (∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t) • T 0 := by
          rw [map_sum, sum_eval_isoLagrangeBasis, one_smul]
          simp only [map_smul]
    _ = ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • (T.linear (pts j) + T 0) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_add]
    _ = isoLagrangeEdge k (T ∘ pts) t := by
          rw [isoLagrangeEdge_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Function.comp_apply, hT (pts j)]

end AffineAPI

section RegularityAPI

/-- Every equidistant isoparametric Lagrange curve is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_isoLagrangeEdge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (pts : Fin (k + 2) → E) :
    ContDiff ℝ ⊤ (isoLagrangeEdge k pts) := by
  have hfun : isoLagrangeEdge k pts =
      fun t ↦ ∑ j : Fin (k + 2), (isoLagrangeBasis k j).eval t • pts j := rfl
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ (poly_eval_contDiff (isoLagrangeBasis k j) ⊤).smul contDiff_const

/-- Every equidistant isoparametric Lagrange curve is piecewise `C¹` on any interval `[[a, b]]`. -/
theorem isPiecewiseC1On_isoLagrangeEdge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (pts : Fin (k + 2) → E) (a b : ℝ) :
    TauCeti.IsPiecewiseC1On (isoLagrangeEdge k pts) a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn ((contDiff_isoLagrangeEdge k pts).of_le le_top).contDiffOn

/-- Every equidistant isoparametric Lagrange curve is absolutely continuous on any `[[a, b]]`. -/
theorem absolutelyContinuousOnInterval_isoLagrangeEdge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (pts : Fin (k + 2) → E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (isoLagrangeEdge k pts) a b :=
  (isPiecewiseC1On_isoLagrangeEdge k pts a b).absolutelyContinuousOnInterval

/-- In any finite-dimensional real normed space of dimension `> 1`, the image of `[[a, b]]`
under `isoLagrangeEdge k pts` has zero additive Haar measure. -/
theorem addHaar_image_isoLagrangeEdge_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : 1 < Module.finrank ℝ E)
    (k : ℕ) (pts : Fin (k + 2) → E) (a b : ℝ) :
    μ (isoLagrangeEdge k pts '' uIcc a b) = 0 :=
  (absolutelyContinuousOnInterval_isoLagrangeEdge k pts a b).addHaar_image_uIcc_eq_zero μ hdim

/-- Planar boundary nullity on `ℂ`: the trace of `isoLagrangeEdge` on `[[a, b]]` has area `0`. -/
theorem volume_image_isoLagrangeEdge_eq_zero (k : ℕ) (pts : Fin (k + 2) → ℂ) (a b : ℝ) :
    volume (isoLagrangeEdge k pts '' uIcc a b) = 0 :=
  addHaar_image_isoLagrangeEdge_eq_zero volume
    (by rw [Complex.finrank_real_complex]; norm_num) k pts a b

/-- Planar boundary nullity on `ℂ` over `Icc a b`. -/
theorem volume_image_isoLagrangeEdge_Icc_eq_zero (k : ℕ) (pts : Fin (k + 2) → ℂ) (a b : ℝ) :
    volume (isoLagrangeEdge k pts '' Icc a b) = 0 :=
  measure_mono_null (image_mono Icc_subset_uIcc) (volume_image_isoLagrangeEdge_eq_zero k pts a b)

/-- Planar boundary nullity on `EuclideanSpace ℝ (Fin 2)`: the trace on `[[a, b]]` has volume
zero. -/
theorem volume_image_isoLagrangeEdge_euclidean_eq_zero
    (k : ℕ) (pts : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    volume (isoLagrangeEdge k pts '' uIcc a b) = 0 :=
  addHaar_image_isoLagrangeEdge_eq_zero volume
    (by rw [finrank_euclideanSpace_fin]; norm_num) k pts a b

/-- Planar boundary nullity on `EuclideanSpace ℝ (Fin 2)` over `Icc a b`. -/
theorem volume_image_isoLagrangeEdge_euclidean_Icc_eq_zero
    (k : ℕ) (pts : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    volume (isoLagrangeEdge k pts '' Icc a b) = 0 :=
  measure_mono_null (image_mono Icc_subset_uIcc)
    (volume_image_isoLagrangeEdge_euclidean_eq_zero k pts a b)

end RegularityAPI

end IsoLagrange

/-! ### 2. Explicit Quadratic and Cubic Curved Edges -/

section QuadAndCubic

section ModuleFormulas

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Explicit quadratic isoparametric edge (`k = 1`, nodes `0, 1/2, 1`) through `p₀`, `pMid`,
`p₁`. -/
def quadEdge (p₀ pMid p₁ : E) (t : ℝ) : E :=
  ((1 - t) * (1 - 2 * t)) • p₀ + (4 * t * (1 - t)) • pMid + (t * (2 * t - 1)) • p₁

/-- Definitional formula for `quadEdge`. -/
theorem quadEdge_def (p₀ pMid p₁ : E) (t : ℝ) :
    quadEdge p₀ pMid p₁ t =
      ((1 - t) * (1 - 2 * t)) • p₀ + (4 * t * (1 - t)) • pMid + (t * (2 * t - 1)) • p₁ := by rfl

/-- Explicit derivative of `quadEdge p₀ pMid p₁` with respect to `t`. -/
def quadEdgeDeriv (p₀ pMid p₁ : E) (t : ℝ) : E :=
  (4 * t - 3) • p₀ + (4 * (1 - 2 * t)) • pMid + (4 * t - 1) • p₁

/-- Definitional formula for `quadEdgeDeriv`. -/
theorem quadEdgeDeriv_def (p₀ pMid p₁ : E) (t : ℝ) :
    quadEdgeDeriv p₀ pMid p₁ t =
      (4 * t - 3) • p₀ + (4 * (1 - 2 * t)) • pMid + (4 * t - 1) • p₁ := by rfl

/-- Explicit cubic isoparametric edge (`k = 2`, nodes `0, 1/3, 2/3, 1`) through
`p₀, p₁₃, p₂₃, p₁`. -/
def cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) : E :=
  ((1 - t) * (3 * t - 1) * (3 * t - 2) / 2) • p₀ +
    (9 * t * (1 - t) * (2 - 3 * t) / 2) • p₁₃ +
    (9 * t * (3 * t - 1) * (1 - t) / 2) • p₂₃ +
    (t * (3 * t - 1) * (3 * t - 2) / 2) • p₁

/-- Definitional formula for `cubicEdge`. -/
theorem cubicEdge_def (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    cubicEdge p₀ p₁₃ p₂₃ p₁ t =
      ((1 - t) * (3 * t - 1) * (3 * t - 2) / 2) • p₀ +
        (9 * t * (1 - t) * (2 - 3 * t) / 2) • p₁₃ +
        (9 * t * (3 * t - 1) * (1 - t) / 2) • p₂₃ +
        (t * (3 * t - 1) * (3 * t - 2) / 2) • p₁ := by rfl

/-- Explicit derivative of `cubicEdge p₀ p₁₃ p₂₃ p₁` with respect to `t`. -/
def cubicEdgeDeriv (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) : E :=
  (-(27 * t ^ 2 - 36 * t + 11) / 2) • p₀ +
    (9 * (9 * t ^ 2 - 10 * t + 2) / 2) • p₁₃ +
    (9 * (-9 * t ^ 2 + 8 * t - 1) / 2) • p₂₃ +
    ((27 * t ^ 2 - 18 * t + 2) / 2) • p₁

/-- Definitional formula for `cubicEdgeDeriv`. -/
theorem cubicEdgeDeriv_def (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    cubicEdgeDeriv p₀ p₁₃ p₂₃ p₁ t =
      (-(27 * t ^ 2 - 36 * t + 11) / 2) • p₀ +
        (9 * (9 * t ^ 2 - 10 * t + 2) / 2) • p₁₃ +
        (9 * (-9 * t ^ 2 + 8 * t - 1) / 2) • p₂₃ +
        ((27 * t ^ 2 - 18 * t + 2) / 2) • p₁ := by rfl

private lemma eval_isoLagrangeBasis_eq_prod {k : ℕ} (j : Fin (k + 2)) (t : ℝ) :
    (isoLagrangeBasis k j).eval t =
      ∏ m ∈ Finset.univ.erase j,
        (isoLagrangeNode k j - isoLagrangeNode k m)⁻¹ * (t - isoLagrangeNode k m) := by
  simp [isoLagrangeBasis, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]

/-- Identification of `quadEdge` with `isoLagrangeEdge 1 ![p₀, pMid, p₁]`. -/
theorem quadEdge_eq_isoLagrangeEdge (p₀ pMid p₁ : E) (t : ℝ) :
    quadEdge p₀ pMid p₁ t = isoLagrangeEdge 1 ![p₀, pMid, p₁] t := by
  have h0 : (isoLagrangeBasis 1 0).eval t = (1 - t) * (1 - 2 * t) := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [he, Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  have h1 : (isoLagrangeBasis 1 1).eval t = 4 * t * (1 - t) := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [he, Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  have h2 : (isoLagrangeBasis 1 2).eval t = t * (2 * t - 1) := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he, Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  rw [isoLagrangeEdge_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2]
  rfl

/-- Identification of `cubicEdge` with `isoLagrangeEdge 2 ![p₀, p₁₃, p₂₃, p₁]`. -/
theorem cubicEdge_eq_isoLagrangeEdge (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    cubicEdge p₀ p₁₃ p₂₃ p₁ t = isoLagrangeEdge 2 ![p₀, p₁₃, p₂₃, p₁] t := by
  have h0 : (isoLagrangeBasis 2 0).eval t = (1 - t) * (3 * t - 1) * (3 * t - 2) / 2 := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [he, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  have h1 : (isoLagrangeBasis 2 1).eval t = 9 * t * (1 - t) * (2 - 3 * t) / 2 := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    rw [he, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  have h2 : (isoLagrangeBasis 2 2).eval t = 9 * t * (3 * t - 1) * (1 - t) / 2 := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    rw [he, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  have h3 : (isoLagrangeBasis 2 3).eval t = t * (3 * t - 1) * (3 * t - 2) / 2 := by
    rw [eval_isoLagrangeBasis_eq_prod]
    have he : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [he, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    conv_lhs => simp only [isoLagrangeNode]; norm_num
    ring
  rw [isoLagrangeEdge_def, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, h3]
  rfl

@[simp, grind =]
theorem quadEdge_zero (p₀ pMid p₁ : E) : quadEdge p₀ pMid p₁ 0 = p₀ := by
  simp [quadEdge]

@[simp, grind =]
theorem quadEdge_half (p₀ pMid p₁ : E) : quadEdge p₀ pMid p₁ 2⁻¹ = pMid := by
  simp only [quadEdge]
  norm_num

@[simp, grind =]
theorem quadEdge_one (p₀ pMid p₁ : E) : quadEdge p₀ pMid p₁ 1 = p₁ := by
  simp only [quadEdge]
  norm_num

@[simp, grind =]
theorem quadEdge_const (c : E) (t : ℝ) : quadEdge c c c t = c := by
  rw [quadEdge_eq_isoLagrangeEdge]
  have h : (![c, c, c] : Fin 3 → E) = fun _ ↦ c := by
    ext j
    fin_cases j <;> rfl
  rw [h, isoLagrangeEdge_const]

@[simp, grind =]
theorem quadEdge_comp_one_sub (p₀ pMid p₁ : E) (t : ℝ) :
    quadEdge p₀ pMid p₁ (1 - t) = quadEdge p₁ pMid p₀ t := by
  simp only [quadEdge]
  have h1 : (1 - (1 - t)) * (1 - 2 * (1 - t)) = t * (2 * t - 1) := by ring
  have h2 : 4 * (1 - t) * (1 - (1 - t)) = 4 * t * (1 - t) := by ring
  have h3 : (1 - t) * (2 * (1 - t) - 1) = (1 - t) * (1 - 2 * t) := by ring
  rw [h1, h2, h3]
  abel

@[simp, grind =]
theorem cubicEdge_zero (p₀ p₁₃ p₂₃ p₁ : E) : cubicEdge p₀ p₁₃ p₂₃ p₁ 0 = p₀ := by
  simp [cubicEdge]

@[simp, grind =]
theorem cubicEdge_oneThird (p₀ p₁₃ p₂₃ p₁ : E) :
    cubicEdge p₀ p₁₃ p₂₃ p₁ 3⁻¹ = p₁₃ := by
  simp only [cubicEdge]
  norm_num

@[simp, grind =]
theorem cubicEdge_twoThirds (p₀ p₁₃ p₂₃ p₁ : E) :
    cubicEdge p₀ p₁₃ p₂₃ p₁ (2 / 3) = p₂₃ := by
  simp only [cubicEdge]
  norm_num

@[simp, grind =]
theorem cubicEdge_one (p₀ p₁₃ p₂₃ p₁ : E) : cubicEdge p₀ p₁₃ p₂₃ p₁ 1 = p₁ := by
  simp only [cubicEdge]
  norm_num

@[simp, grind =]
theorem cubicEdge_const (c : E) (t : ℝ) : cubicEdge c c c c t = c := by
  rw [cubicEdge_eq_isoLagrangeEdge]
  have h : (![c, c, c, c] : Fin 4 → E) = fun _ ↦ c := by
    ext j
    fin_cases j <;> rfl
  rw [h, isoLagrangeEdge_const]

@[simp, grind =]
theorem cubicEdge_comp_one_sub (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    cubicEdge p₀ p₁₃ p₂₃ p₁ (1 - t) = cubicEdge p₁ p₂₃ p₁₃ p₀ t := by
  simp only [cubicEdge]
  have h0 : (1 - (1 - t)) * (3 * (1 - t) - 1) * (3 * (1 - t) - 2) / 2 =
      t * (3 * t - 1) * (3 * t - 2) / 2 := by ring
  have h1 : 9 * (1 - t) * (1 - (1 - t)) * (2 - 3 * (1 - t)) / 2 =
      9 * t * (3 * t - 1) * (1 - t) / 2 := by ring
  have h2 : 9 * (1 - t) * (3 * (1 - t) - 1) * (1 - (1 - t)) / 2 =
      9 * t * (1 - t) * (2 - 3 * t) / 2 := by ring
  have h3 : (1 - t) * (3 * (1 - t) - 1) * (3 * (1 - t) - 2) / 2 =
      (1 - t) * (3 * t - 1) * (3 * t - 2) / 2 := by ring
  rw [h0, h1, h2, h3]
  abel

end ModuleFormulas

section GroupFormulas

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Straight-segment reduction of `quadEdge` when the midpoint is
`AffineMap.lineMap p₀ p₁ 2⁻¹`. -/
@[simp, grind =]
theorem quadEdge_straight (p₀ p₁ : E) (t : ℝ) :
    quadEdge p₀ (AffineMap.lineMap p₀ p₁ (2⁻¹ : ℝ)) p₁ t = AffineMap.lineMap p₀ p₁ t := by
  simp only [quadEdge, AffineMap.lineMap_apply_module']
  module

/-- Straight-segment reduction of `quadEdgeDeriv` when `pMid = AffineMap.lineMap p₀ p₁ 2⁻¹`. -/
@[simp, grind =]
theorem quadEdgeDeriv_straight (p₀ p₁ : E) (t : ℝ) :
    quadEdgeDeriv p₀ (AffineMap.lineMap p₀ p₁ (2⁻¹ : ℝ)) p₁ t = p₁ - p₀ := by
  simp only [quadEdgeDeriv, AffineMap.lineMap_apply_module']
  module

/-- Reversal of the quadratic derivative under `t ↦ 1 - t`. -/
@[simp, grind =]
theorem quadEdgeDeriv_comp_one_sub (p₀ pMid p₁ : E) (t : ℝ) :
    quadEdgeDeriv p₀ pMid p₁ (1 - t) = -quadEdgeDeriv p₁ pMid p₀ t := by
  simp only [quadEdgeDeriv]
  have h1 : 4 * (1 - t) - 3 = -(4 * t - 1) := by ring
  have h2 : 4 * (1 - 2 * (1 - t)) = -(4 * (1 - 2 * t)) := by ring
  have h3 : 4 * (1 - t) - 1 = -(4 * t - 3) := by ring
  rw [h1, h2, h3, neg_smul, neg_smul, neg_smul]
  abel

/-- Straight-segment reduction of `cubicEdge` when interior nodes lie at `1/3` and `2/3`. -/
@[simp, grind =]
theorem cubicEdge_straight (p₀ p₁ : E) (t : ℝ) :
    cubicEdge p₀ (AffineMap.lineMap p₀ p₁ (3⁻¹ : ℝ))
        (AffineMap.lineMap p₀ p₁ (2 / 3 : ℝ)) p₁ t =
      AffineMap.lineMap p₀ p₁ t := by
  simp only [cubicEdge, AffineMap.lineMap_apply_module']
  module

/-- Straight-segment reduction of `cubicEdgeDeriv` when interior nodes lie at `1/3` and `2/3`. -/
@[simp, grind =]
theorem cubicEdgeDeriv_straight (p₀ p₁ : E) (t : ℝ) :
    cubicEdgeDeriv p₀ (AffineMap.lineMap p₀ p₁ (3⁻¹ : ℝ))
        (AffineMap.lineMap p₀ p₁ (2 / 3 : ℝ)) p₁ t =
      p₁ - p₀ := by
  simp only [cubicEdgeDeriv, AffineMap.lineMap_apply_module']
  module

/-- Reversal of the cubic derivative under `t ↦ 1 - t`. -/
@[simp, grind =]
theorem cubicEdgeDeriv_comp_one_sub (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    cubicEdgeDeriv p₀ p₁₃ p₂₃ p₁ (1 - t) = -cubicEdgeDeriv p₁ p₂₃ p₁₃ p₀ t := by
  simp only [cubicEdgeDeriv]
  have h0 : -(27 * (1 - t) ^ 2 - 36 * (1 - t) + 11) / 2 =
      -((27 * t ^ 2 - 18 * t + 2) / 2) := by ring
  have h1 : 9 * (9 * (1 - t) ^ 2 - 10 * (1 - t) + 2) / 2 =
      -(9 * (-9 * t ^ 2 + 8 * t - 1) / 2) := by ring
  have h2 : 9 * (-9 * (1 - t) ^ 2 + 8 * (1 - t) - 1) / 2 =
      -(9 * (9 * t ^ 2 - 10 * t + 2) / 2) := by ring
  have h3 : (27 * (1 - t) ^ 2 - 18 * (1 - t) + 2) / 2 =
      -(-(27 * t ^ 2 - 36 * t + 11) / 2) := by ring
  rw [h0, h1, h2, h3, neg_smul, neg_smul, neg_smul, neg_smul]
  abel

end GroupFormulas

section CalculusQuadCubic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Analytic derivative of `quadEdge`. -/
theorem hasDerivAt_quadEdge (p₀ pMid p₁ : E) (t : ℝ) :
    HasDerivAt (quadEdge p₀ pMid p₁) (quadEdgeDeriv p₀ pMid p₁ t) t := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (1 - 2 * x)) (4 * t - 3) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]; ring
  have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x * (1 - x)) (4 * (1 - 2 * t)) t := by
    have h := ((hasDerivAt_id t).const_mul 4).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]; ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ x * (2 * x - 1)) (4 * t - 1) t := by
    have h := (hasDerivAt_id t).mul
      (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t (1 : ℝ)))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]; ring
  exact ((hd0.smul_const p₀).add (hd1.smul_const pMid)).add (hd2.smul_const p₁)

/-- Canonical `deriv` of `quadEdge`. -/
@[simp, grind =]
theorem deriv_quadEdge (p₀ pMid p₁ : E) (t : ℝ) :
    deriv (quadEdge p₀ pMid p₁) t = quadEdgeDeriv p₀ pMid p₁ t :=
  (hasDerivAt_quadEdge p₀ pMid p₁ t).deriv

/-- `quadEdge` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_quadEdge (p₀ pMid p₁ : E) :
    ContDiff ℝ ⊤ (quadEdge p₀ pMid p₁) := by
  have heq : quadEdge p₀ pMid p₁ = isoLagrangeEdge 1 ![p₀, pMid, p₁] :=
    funext (quadEdge_eq_isoLagrangeEdge p₀ pMid p₁)
  rw [heq]
  exact contDiff_isoLagrangeEdge 1 ![p₀, pMid, p₁]

/-- `quadEdge` is piecewise `C¹` on any interval `[[a, b]]`. -/
theorem isPiecewiseC1On_quadEdge (p₀ pMid p₁ : E) (a b : ℝ) :
    TauCeti.IsPiecewiseC1On (quadEdge p₀ pMid p₁) a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn ((contDiff_quadEdge p₀ pMid p₁).of_le le_top).contDiffOn

/-- `quadEdge` is absolutely continuous on any interval `[[a, b]]`. -/
theorem absolutelyContinuousOnInterval_quadEdge (p₀ pMid p₁ : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (quadEdge p₀ pMid p₁) a b :=
  (isPiecewiseC1On_quadEdge p₀ pMid p₁ a b).absolutelyContinuousOnInterval

/-- Analytic derivative of `cubicEdge`. -/
theorem hasDerivAt_cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    HasDerivAt (cubicEdge p₀ p₁₃ p₂₃ p₁) (cubicEdgeDeriv p₀ p₁₃ p₂₃ p₁ t) t := by
  have hd0 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (3 * x - 1) * (3 * x - 2) / 2)
      (-(27 * t ^ 2 - 36 * t + 11) / 2) t := by
    have h := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      (((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_const t (1 : ℝ)))).mul
      (((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_const t (2 : ℝ)))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
  have hd1 : HasDerivAt (fun x : ℝ ↦ 9 * x * (1 - x) * (2 - 3 * x) / 2)
      (9 * (9 * t ^ 2 - 10 * t + 2) / 2) t := by
    have h := ((((hasDerivAt_id t).const_mul 9).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).mul
      ((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 3))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ 9 * x * (3 * x - 1) * (1 - x) / 2)
      (9 * (-9 * t ^ 2 + 8 * t - 1) / 2) t := by
    have h := ((((hasDerivAt_id t).const_mul 9).mul
      (((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_const t (1 : ℝ)))).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ x * (3 * x - 1) * (3 * x - 2) / 2)
      ((27 * t ^ 2 - 18 * t + 2) / 2) t := by
    have h := (((hasDerivAt_id t).mul
      (((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_const t (1 : ℝ)))).mul
      (((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_const t (2 : ℝ)))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring
  exact (((hd0.smul_const p₀).add (hd1.smul_const p₁₃)).add
    (hd2.smul_const p₂₃)).add (hd3.smul_const p₁)

/-- Canonical `deriv` of `cubicEdge`. -/
@[simp, grind =]
theorem deriv_cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) (t : ℝ) :
    deriv (cubicEdge p₀ p₁₃ p₂₃ p₁) t = cubicEdgeDeriv p₀ p₁₃ p₂₃ p₁ t :=
  (hasDerivAt_cubicEdge p₀ p₁₃ p₂₃ p₁ t).deriv

/-- `cubicEdge` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) :
    ContDiff ℝ ⊤ (cubicEdge p₀ p₁₃ p₂₃ p₁) := by
  have heq : cubicEdge p₀ p₁₃ p₂₃ p₁ = isoLagrangeEdge 2 ![p₀, p₁₃, p₂₃, p₁] :=
    funext (cubicEdge_eq_isoLagrangeEdge p₀ p₁₃ p₂₃ p₁)
  rw [heq]
  exact contDiff_isoLagrangeEdge 2 ![p₀, p₁₃, p₂₃, p₁]

/-- `cubicEdge` is piecewise `C¹` on any interval `[[a, b]]`. -/
theorem isPiecewiseC1On_cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) (a b : ℝ) :
    TauCeti.IsPiecewiseC1On (cubicEdge p₀ p₁₃ p₂₃ p₁) a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn
    ((contDiff_cubicEdge p₀ p₁₃ p₂₃ p₁).of_le le_top).contDiffOn

/-- `cubicEdge` is absolutely continuous on any interval `[[a, b]]`. -/
theorem absolutelyContinuousOnInterval_cubicEdge (p₀ p₁₃ p₂₃ p₁ : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (cubicEdge p₀ p₁₃ p₂₃ p₁) a b :=
  (isPiecewiseC1On_cubicEdge p₀ p₁₃ p₂₃ p₁ a b).absolutelyContinuousOnInterval

end CalculusQuadCubic

/-- Planar boundary nullity for `quadEdge` on `ℂ`: its trace on `[[a, b]]` has area `0`. -/
theorem volume_image_quadEdge_eq_zero (p₀ pMid p₁ : ℂ) (a b : ℝ) :
    volume (quadEdge p₀ pMid p₁ '' uIcc a b) = 0 := by
  have heq : quadEdge p₀ pMid p₁ = isoLagrangeEdge 1 ![p₀, pMid, p₁] :=
    funext (quadEdge_eq_isoLagrangeEdge p₀ pMid p₁)
  rw [heq]
  exact volume_image_isoLagrangeEdge_eq_zero 1 ![p₀, pMid, p₁] a b

/-- Planar boundary nullity for `quadEdge` on `ℂ` over `Icc 0 1`. -/
theorem volume_image_quadEdge_Icc_eq_zero (p₀ pMid p₁ : ℂ) :
    volume (quadEdge p₀ pMid p₁ '' Icc (0 : ℝ) 1) = 0 := by
  simpa only [uIcc_of_le zero_le_one] using volume_image_quadEdge_eq_zero p₀ pMid p₁ 0 1

/-- Planar boundary nullity for `quadEdge` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_image_quadEdge_euclidean_eq_zero
    (p₀ pMid p₁ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    volume (quadEdge p₀ pMid p₁ '' uIcc a b) = 0 := by
  have heq : quadEdge p₀ pMid p₁ = isoLagrangeEdge 1 ![p₀, pMid, p₁] :=
    funext (quadEdge_eq_isoLagrangeEdge p₀ pMid p₁)
  rw [heq]
  exact volume_image_isoLagrangeEdge_euclidean_eq_zero 1 ![p₀, pMid, p₁] a b

/-- Planar boundary nullity for `cubicEdge` on `ℂ`: its trace on `[[a, b]]` has area `0`. -/
theorem volume_image_cubicEdge_eq_zero (p₀ p₁₃ p₂₃ p₁ : ℂ) (a b : ℝ) :
    volume (cubicEdge p₀ p₁₃ p₂₃ p₁ '' uIcc a b) = 0 := by
  have heq : cubicEdge p₀ p₁₃ p₂₃ p₁ = isoLagrangeEdge 2 ![p₀, p₁₃, p₂₃, p₁] :=
    funext (cubicEdge_eq_isoLagrangeEdge p₀ p₁₃ p₂₃ p₁)
  rw [heq]
  exact volume_image_isoLagrangeEdge_eq_zero 2 ![p₀, p₁₃, p₂₃, p₁] a b

end QuadAndCubic

/-! ### 3. Piecewise-`C¹` Segment Chains on `ℂ` -/

section SegmentChain

/-- Concatenation of `S` parametrized planar arcs `L l : ℝ → ℂ` over `[a l, b l]` into a single
curve on `[0, S]`, mapping `[l, l + 1)` affinely onto `[a l, b l)` and `S` to `b (Fin.rev 0)`. -/
def segmentChain {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) (t : ℝ) : ℂ :=
  if ht0 : t < 0 then
    L 0 (a 0)
  else if htS : (S : ℝ) ≤ t then
    L (Fin.rev 0) (b (Fin.rev 0))
  else
    let idx : ℕ := Nat.floor t
    let hidx : idx < S := (Nat.floor_lt (not_lt.mp ht0)).mpr (lt_of_not_ge htS)
    let l : Fin S := ⟨idx, hidx⟩
    L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ)))

/-- Definitional formula for `segmentChain`. -/
theorem segmentChain_def {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) (t : ℝ) :
    segmentChain L a b t =
      if ht0 : t < 0 then
        L 0 (a 0)
      else if htS : (S : ℝ) ≤ t then
        L (Fin.rev 0) (b (Fin.rev 0))
      else
        let idx : ℕ := Nat.floor t
        let hidx : idx < S := (Nat.floor_lt (not_lt.mp ht0)).mpr (lt_of_not_ge htS)
        let l : Fin S := ⟨idx, hidx⟩
        L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ))) := by rfl

/-- On each half-open cell `[l, l + 1)`, `segmentChain` agrees with the `l`-th segment affinely
reparametrized from `[l, l + 1)` to `[a l, b l)`. -/
theorem segmentChain_eqOn_Ico {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (l : Fin S) :
    EqOn (segmentChain L a b) (fun t ↦ L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ))))
      (Ico (l : ℝ) ((l : ℝ) + 1)) := by
  intro t ht
  have ht0 : ¬ t < 0 := not_lt.mpr ((Nat.cast_nonneg l.1).trans ht.1)
  have htS : ¬ (S : ℝ) ≤ t := by
    have hlS : (l : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast l.2
    exact not_le.mpr (ht.2.trans_le hlS)
  have hfl : Nat.floor t = l.1 :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg l.1).trans ht.1)).mpr ⟨ht.1, by simpa using ht.2⟩
  rw [segmentChain_def, dite_eq_right ht0, dite_eq_right htS]
  have hfin : (⟨Nat.floor t, (Nat.floor_lt (not_lt.mp ht0)).mpr (lt_of_not_ge htS)⟩ : Fin S) = l :=
    Fin.ext hfl
  dsimp only
  rw [hfin, hfl]

/-- On each open cell `(l, l + 1)`, `segmentChain` agrees with the `l`-th affinely reparametrized
segment. -/
theorem segmentChain_eqOn_Ioo {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (l : Fin S) :
    EqOn (segmentChain L a b) (fun t ↦ L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ))))
      (Ioo (l : ℝ) ((l : ℝ) + 1)) :=
  (segmentChain_eqOn_Ico L a b l).mono Ioo_subset_Ico_self

@[simp, grind =]
theorem segmentChain_zero {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) :
    segmentChain L a b 0 = L 0 (a 0) := by
  have hmem : (0 : ℝ) ∈ Ico ((0 : Fin S) : ℝ) (((0 : Fin S) : ℝ) + 1) := by
    simp
  simpa using segmentChain_eqOn_Ico L a b 0 hmem

@[simp, grind =]
theorem segmentChain_nat {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    {n : ℕ} (hn : n < S) :
    segmentChain L a b n = L ⟨n, hn⟩ (a ⟨n, hn⟩) := by
  have hmem : (n : ℝ) ∈ Ico ((⟨n, hn⟩ : Fin S) : ℝ) (((⟨n, hn⟩ : Fin S) : ℝ) + 1) := by
    simp
  simpa using segmentChain_eqOn_Ico L a b ⟨n, hn⟩ hmem

/-- Value of `segmentChain` at a `Fin S` integer node. -/
theorem segmentChain_coe_fin {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (l : Fin S) :
    segmentChain L a b l = L l (a l) :=
  segmentChain_nat L a b l.2

@[simp, grind =]
theorem segmentChain_length {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) :
    segmentChain L a b S = L (Fin.rev 0) (b (Fin.rev 0)) := by
  have h0 : ¬ (S : ℝ) < 0 := not_lt.mpr (Nat.cast_nonneg S)
  rw [segmentChain_def, dite_eq_right h0, dite_eq_left le_rfl]

/-- Under matching terminal and initial endpoints, `segmentChain` is closed on `[0, S]`. -/
theorem segmentChain_closed {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (hclosed : L (Fin.rev 0) (b (Fin.rev 0)) = L 0 (a 0)) :
    segmentChain L a b 0 = segmentChain L a b S := by
  rw [segmentChain_zero, segmentChain_length, hclosed]

private theorem segmentChain_eqOn_Icc {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (hjoin : ∀ (l : Fin S) (hl : l.1 + 1 < S), L l (b l) = L ⟨l.1 + 1, hl⟩ (a ⟨l.1 + 1, hl⟩))
    (l : Fin S) :
    EqOn (segmentChain L a b) (fun t ↦ L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ))))
      (Icc (l : ℝ) ((l : ℝ) + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact segmentChain_eqOn_Ico L a b l ⟨ht.1, hlt⟩
  · have hrhs : AffineMap.lineMap (a l) (b l) (((l : ℝ) + 1) - (l : ℝ)) = b l := by
      simp
    dsimp only
    rw [hrhs]
    by_cases hnext : l.1 + 1 < S
    · have hcast : (l : ℝ) + 1 = ((l.1 + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, segmentChain_nat L a b hnext, ← hjoin l hnext]
    · have hS : l.1 + 1 = S := by omega
      have hlast : l = Fin.rev 0 := by
        ext
        rw [Fin.val_rev_zero, Nat.pred_eq_sub_one]
        omega
      have hcast : (l : ℝ) + 1 = (S : ℝ) := by exact_mod_cast hS
      rw [hcast, segmentChain_length, ← hlast]

/-- A segment chain of piecewise-`C¹` arcs with matching interior junctions is piecewise `C¹` on
`[0, S]`. -/
theorem isPiecewiseC1On_segmentChain {S : ℕ} [NeZero S] (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (hL : ∀ l : Fin S, TauCeti.IsPiecewiseC1On (L l) (a l) (b l))
    (hjoin : ∀ (l : Fin S) (hl : l.1 + 1 < S), L l (b l) = L ⟨l.1 + 1, hl⟩ (a ⟨l.1 + 1, hl⟩)) :
    TauCeti.IsPiecewiseC1On (segmentChain L a b) 0 S := by
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hstep : ∀ k < S, TauCeti.IsPiecewiseC1On (segmentChain L a b) (τ k) (τ (k + 1)) := by
    intro k hk
    let l : Fin S := ⟨k, hk⟩
    have hpc := isPiecewiseC1On_comp_lineMap_sub (t₀ := (l : ℝ)) (hL l)
    have heq : EqOn (segmentChain L a b)
        (fun t ↦ L l (AffineMap.lineMap (a l) (b l) (t - (l : ℝ))))
        (uIcc (τ k) (τ (k + 1))) := by
      have hle : τ k ≤ τ (k + 1) := by dsimp [τ]; push_cast; linarith
      rw [uIcc_of_le hle]
      simpa only [τ, Nat.cast_add, Nat.cast_one] using segmentChain_eqOn_Icc L a b hjoin l
    have htau : τ (k + 1) = (l : ℝ) + 1 := by dsimp [τ, l]; push_cast; ring
    exact (htau ▸ hpc).congr heq
  simpa only [τ, Nat.cast_zero] using TauCeti.IsPiecewiseC1On.trans_iterate hstep

/-- A segment chain of absolutely continuous arcs with matching interior junctions is absolutely
continuous on `[0, S]`. -/
theorem absolutelyContinuousOnInterval_segmentChain {S : ℕ} [NeZero S]
    (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (hL : ∀ l : Fin S, AbsolutelyContinuousOnInterval (L l) (a l) (b l))
    (hjoin : ∀ (l : Fin S) (hl : l.1 + 1 < S), L l (b l) = L ⟨l.1 + 1, hl⟩ (a ⟨l.1 + 1, hl⟩)) :
    AbsolutelyContinuousOnInterval (segmentChain L a b) 0 S := by
  let τ : Fin (S + 1) → ℝ := fun k ↦ (k : ℝ)
  have hstep : ∀ i : Fin S,
      AbsolutelyContinuousOnInterval (segmentChain L a b) (τ i.castSucc) (τ i.succ) := by
    intro l
    let θ : ℝ → ℝ := fun t ↦ (b l - a l) * t + (a l - (b l - a l) * (l : ℝ))
    have hθ_eq : ∀ t, θ t = AffineMap.lineMap (a l) (b l) (t - (l : ℝ)) := fun t ↦ by
      simp only [θ, affineMap_lineMap_real]; ring
    have hmap : MapsTo θ (uIcc (τ l.castSucc) (τ l.succ)) (uIcc (a l) (b l)) := by
      intro t ht
      have hle : τ l.castSucc ≤ τ l.succ := by
        simp [τ, Fin.val_castSucc]
      rw [uIcc_of_le hle] at ht
      have h01 : t - (l : ℝ) ∈ Icc (0 : ℝ) 1 := by
        simp only [τ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hθ_eq]
      have hseg := (convex_segment (a l) (b l)).lineMap_mem
        (left_mem_segment ℝ (a l) (b l)) (right_mem_segment ℝ (a l) (b l)) h01
      rwa [segment_eq_uIcc] at hseg
    have hac : AbsolutelyContinuousOnInterval (L l ∘ θ) (τ l.castSucc) (τ l.succ) :=
      (hL l).comp_affine (b l - a l) (a l - (b l - a l) * (l : ℝ)) hmap
    have heq : EqOn (segmentChain L a b) (L l ∘ θ) (uIcc (τ l.castSucc) (τ l.succ)) := by
      have hle : τ l.castSucc ≤ τ l.succ := by simp [τ, Fin.val_castSucc]
      rw [uIcc_of_le hle]
      intro t ht
      rw [Function.comp_apply, hθ_eq]
      have ht' : t ∈ Icc (l : ℝ) ((l : ℝ) + 1) := by
        simpa only [τ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using ht
      exact segmentChain_eqOn_Icc L a b hjoin l ht'
    exact hac.congr heq.symm
  simpa only [τ, Fin.val_zero, Nat.cast_zero, Fin.val_last] using
    AbsolutelyContinuousOnInterval.of_subdivision hstep

/-- Planar boundary nullity for a segment chain on `ℂ`: its trace on `[0, S]` has area `0`. -/
theorem volume_image_segmentChain_eq_zero {S : ℕ} [NeZero S]
    (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ)
    (hL : ∀ l : Fin S, AbsolutelyContinuousOnInterval (L l) (a l) (b l))
    (hjoin : ∀ (l : Fin S) (hl : l.1 + 1 < S), L l (b l) = L ⟨l.1 + 1, hl⟩ (a ⟨l.1 + 1, hl⟩)) :
    volume (segmentChain L a b '' Icc (0 : ℝ) S) = 0 := by
  have hac := absolutelyContinuousOnInterval_segmentChain L a b hL hjoin
  simpa only [uIcc_of_le (Nat.cast_nonneg S)] using
    hac.addHaar_image_uIcc_eq_zero volume (by rw [Complex.finrank_real_complex]; norm_num)

private lemma segmentChain_piece_integrable_and_integral {S : ℕ} [NeZero S]
    (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) {P Q : ℂ → ℝ}
    (hL : ∀ l : Fin S, AbsolutelyContinuousOnInterval (L l) (a l) (b l))
    (hP : ∀ l : Fin S, ContinuousOn P (L l '' uIcc (a l) (b l)))
    (hQ : ∀ l : Fin S, ContinuousOn Q (L l '' uIcc (a l) (b l))) (l : Fin S) :
    IntervalIntegrable (TauCeti.Green.circulationFun P Q (segmentChain L a b))
        volume (l : ℝ) ((l : ℝ) + 1) ∧
      (∫ t in (l : ℝ)..((l : ℝ) + 1),
          TauCeti.Green.circulationFun P Q (segmentChain L a b) t) =
        ∫ s in a l..b l, TauCeti.Green.circulationFun P Q (L l) s := by
  let γ : ℝ → ℂ := L l ∘ AffineMap.lineMap (a l) (b l)
  let g : ℝ → ℂ := fun t ↦ γ (t - (l : ℝ))
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
    TauCeti.absolutelyContinuousOnInterval_comp_lineMap_iff.mpr (hL l)
  have hγ_img : γ '' uIcc 0 1 ⊆ L l '' uIcc (a l) (b l) := by
    rintro z ⟨u, hu, rfl⟩
    rw [uIcc_of_le zero_le_one] at hu
    have hmem : AffineMap.lineMap (a l) (b l) u ∈ uIcc (a l) (b l) := by
      rw [← segment_eq_uIcc]
      exact (convex_segment (a l) (b l)).lineMap_mem
        (left_mem_segment ℝ (a l) (b l)) (right_mem_segment ℝ (a l) (b l)) hu
    exact ⟨AffineMap.lineMap (a l) (b l) u, hmem, rfl⟩
  have hPγ : ContinuousOn P (γ '' uIcc 0 1) := (hP l).mono hγ_img
  have hQγ : ContinuousOn Q (γ '' uIcc 0 1) := (hQ l).mono hγ_img
  have hγ_int : IntervalIntegrable (TauCeti.Green.circulationFun P Q γ) volume 0 1 :=
    hγ_ac.intervalIntegrable_circulationFun hPγ hQγ
  have hcirc_shift : ∀ t,
      TauCeti.Green.circulationFun P Q g t = TauCeti.Green.circulationFun P Q γ (t - (l : ℝ)) :=
    fun t ↦ by
      rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.circulationFun_eq_oneForm,
        show deriv g t = deriv γ (t - (l : ℝ)) from deriv_comp_sub_const γ (l : ℝ) t]
  have hg_int : IntervalIntegrable (TauCeti.Green.circulationFun P Q g)
      volume (l : ℝ) ((l : ℝ) + 1) := by
    have hshift : IntervalIntegrable (fun t ↦ TauCeti.Green.circulationFun P Q γ (t - (l : ℝ)))
        volume (l : ℝ) ((l : ℝ) + 1) := by
      simpa only [zero_add, add_comm (1 : ℝ)] using hγ_int.comp_sub_right (l : ℝ)
    simpa only [← hcirc_shift] using hshift
  have hle : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
  have hae : TauCeti.Green.circulationFun P Q g =ᵐ[volume.restrict (uIoc (l : ℝ) ((l : ℝ) + 1))]
      TauCeti.Green.circulationFun P Q (segmentChain L a b) := by
    rw [uIoc_of_le hle, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have heq : EqOn g (segmentChain L a b) (Ioo (l : ℝ) ((l : ℝ) + 1)) :=
      (segmentChain_eqOn_Ioo L a b l).symm
    rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.circulationFun_eq_oneForm,
      heq ht, heq.deriv isOpen_Ioo ht]
  have hsc_int : IntervalIntegrable (TauCeti.Green.circulationFun P Q (segmentChain L a b))
      volume (l : ℝ) ((l : ℝ) + 1) := hg_int.congr_ae hae
  refine ⟨hsc_int, ?_⟩
  calc
    (∫ t in (l : ℝ)..((l : ℝ) + 1),
        TauCeti.Green.circulationFun P Q (segmentChain L a b) t)
      = ∫ t in (l : ℝ)..((l : ℝ) + 1), TauCeti.Green.circulationFun P Q g t := by
          refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
          rw [uIoo_of_le hle] at ht
          have heq : EqOn (segmentChain L a b) g (Ioo (l : ℝ) ((l : ℝ) + 1)) :=
            segmentChain_eqOn_Ioo L a b l
          rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.circulationFun_eq_oneForm,
            heq ht, heq.deriv isOpen_Ioo ht]
    _ = ∫ t in (l : ℝ)..((l : ℝ) + 1),
          TauCeti.Green.circulationFun P Q γ (t - (l : ℝ)) := by
          simp_rw [hcirc_shift]
    _ = ∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P Q γ t := by
          rw [intervalIntegral.integral_comp_sub_right]
          simp
    _ = ∫ s in a l..b l, TauCeti.Green.circulationFun P Q (L l) s :=
          TauCeti.Green.integral_circulationFun_comp_lineMap

/-- Interval-integrability of planar circulation along a segment chain on `[0, S]`. -/
theorem intervalIntegrable_circulationFun_segmentChain {S : ℕ} [NeZero S]
    (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) {P Q : ℂ → ℝ}
    (hL : ∀ l : Fin S, AbsolutelyContinuousOnInterval (L l) (a l) (b l))
    (hP : ∀ l : Fin S, ContinuousOn P (L l '' uIcc (a l) (b l)))
    (hQ : ∀ l : Fin S, ContinuousOn Q (L l '' uIcc (a l) (b l))) :
    IntervalIntegrable (TauCeti.Green.circulationFun P Q (segmentChain L a b))
      volume (0 : ℝ) S := by
  have aux : ∀ n : ℕ, n ≤ S →
      IntervalIntegrable (TauCeti.Green.circulationFun P Q (segmentChain L a b))
        volume (0 : ℝ) n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hpiece := (segmentChain_piece_integrable_and_integral L a b hL hP hQ
        ⟨n, by omega⟩).1
      have hprev := ih (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using hprev.trans hpiece
  exact aux S le_rfl

/-- Exact circulation sum formula: the circulation of `(P, Q)` around `segmentChain L a b` on
`[0, S]` equals the sum of the segment circulations over `l : Fin S`. -/
theorem integral_circulationFun_segmentChain {S : ℕ} [NeZero S]
    (L : Fin S → ℝ → ℂ) (a b : Fin S → ℝ) (P Q : ℂ → ℝ)
    (hL : ∀ l : Fin S, AbsolutelyContinuousOnInterval (L l) (a l) (b l))
    (hP : ∀ l : Fin S, ContinuousOn P (L l '' uIcc (a l) (b l)))
    (hQ : ∀ l : Fin S, ContinuousOn Q (L l '' uIcc (a l) (b l))) :
    (∫ t in (0 : ℝ)..S, TauCeti.Green.circulationFun P Q (segmentChain L a b) t) =
      ∑ l : Fin S, ∫ s in a l..b l, TauCeti.Green.circulationFun P Q (L l) s := by
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := S) (a := τ)
    (f := TauCeti.Green.circulationFun P Q (segmentChain L a b))
    fun k hk ↦ by
      simpa only [τ, Nat.cast_add, Nat.cast_one] using
        (segmentChain_piece_integrable_and_integral L a b hL hP hQ ⟨k, hk⟩).1
  rw [← Fin.sum_univ_eq_sum_range] at hadj
  simpa only [τ, Nat.cast_zero] using hadj.symm.trans (Finset.sum_congr rfl fun l _ ↦ by
    simpa only [τ, Nat.cast_add, Nat.cast_one] using
      (segmentChain_piece_integrable_and_integral L a b hL hP hQ l).2)

end SegmentChain

/-! ### 4. Concrete Non-Vacuity and Non-Straight Witnesses -/

section Witnesses

/-- Parabolic arc witness for `quadEdge`: taking `p₀ = 0`, `pMid = 1/2 + i/4`, `p₁ = 1` produces
the exact parabola `t ↦ t + t(1 - t) i`, which is genuinely curved, piecewise `C¹`, and planar
area-null on `[0, 1]`. -/
private theorem quadEdge_parabolicArc_witness :
    let p₀ : ℂ := 0
    let pMid : ℂ := (1 / 2 : ℝ) + (1 / 4 : ℝ) * Complex.I
    let p₁ : ℂ := 1
    (∀ t : ℝ, quadEdge p₀ pMid p₁ t = (t : ℂ) + (t * (1 - t) : ℝ) * Complex.I) ∧
      quadEdge p₀ pMid p₁ (1 / 2) ≠ AffineMap.lineMap p₀ p₁ (1 / 2 : ℝ) ∧
      TauCeti.IsPiecewiseC1On (quadEdge p₀ pMid p₁) 0 1 ∧
      volume (quadEdge p₀ pMid p₁ '' Icc (0 : ℝ) 1) = 0 := by
  intro p₀ pMid p₁
  refine ⟨fun t ↦ ?_, ?_, isPiecewiseC1On_quadEdge p₀ pMid p₁ 0 1,
    volume_image_quadEdge_Icc_eq_zero p₀ pMid p₁⟩
  · apply Complex.ext
    · simp only [quadEdge, p₀, pMid, p₁, Complex.add_re, Complex.smul_re, Complex.zero_re,
        mul_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_one, Complex.one_re]
      ring
    · simp only [quadEdge, p₀, pMid, p₁, Complex.add_im, Complex.smul_im, Complex.zero_im,
        mul_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_one, Complex.one_im]
      ring
  · intro heq
    have him := congrArg Complex.im heq
    simp only [one_div, quadEdge_half, AffineMap.lineMap_apply_module', p₀, pMid, p₁,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Complex.smul_im,
      Complex.one_im, sub_zero, smul_eq_mul, add_zero] at him
    norm_num at him

/-- Cubic non-quadratic arc witness for `cubicEdge`: taking `p₀ = 0`, `p₁₃ = 1/3 + (2/27) i`,
`p₂₃ = 2/3 - (2/27) i`, `p₁ = 1` gives `t ↦ t + t(1 - t)(1 - 2t) i`, which departs from the
straight line at `t = 1/3` while agreeing with `(0, 1/2, 1)` at `t = 1/2`. -/
private theorem cubicEdge_cubicArc_witness :
    let p₀ : ℂ := 0
    let p₁₃ : ℂ := (1 / 3 : ℝ) + (2 / 27 : ℝ) * Complex.I
    let p₂₃ : ℂ := (2 / 3 : ℝ) - (2 / 27 : ℝ) * Complex.I
    let p₁ : ℂ := 1
    (∀ t : ℝ, cubicEdge p₀ p₁₃ p₂₃ p₁ t =
        (t : ℂ) + (t * (1 - t) * (1 - 2 * t) : ℝ) * Complex.I) ∧
      cubicEdge p₀ p₁₃ p₂₃ p₁ (1 / 3) ≠ AffineMap.lineMap p₀ p₁ (1 / 3 : ℝ) ∧
      cubicEdge p₀ p₁₃ p₂₃ p₁ (1 / 2) = quadEdge p₀ (1 / 2 : ℂ) p₁ (1 / 2) ∧
      TauCeti.IsPiecewiseC1On (cubicEdge p₀ p₁₃ p₂₃ p₁) 0 1 ∧
      volume (cubicEdge p₀ p₁₃ p₂₃ p₁ '' Icc (0 : ℝ) 1) = 0 := by
  intro p₀ p₁₃ p₂₃ p₁
  refine ⟨fun t ↦ ?_, ?_, ?_, isPiecewiseC1On_cubicEdge p₀ p₁₃ p₂₃ p₁ 0 1, ?_⟩
  · apply Complex.ext
    · simp only [cubicEdge, p₀, p₁₃, p₂₃, p₁, Complex.add_re, Complex.smul_re, Complex.zero_re,
        mul_zero, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_one, Complex.one_re]
      ring
    · simp only [cubicEdge, p₀, p₁₃, p₂₃, p₁, Complex.add_im, Complex.smul_im, Complex.zero_im,
        mul_zero, zero_add, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.one_im, add_zero]
      ring
  · intro heq
    have him := congrArg Complex.im heq
    simp only [one_div, cubicEdge_oneThird, AffineMap.lineMap_apply_module', p₀, p₁₃, p₁,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Complex.smul_im,
      Complex.one_im, sub_zero, smul_eq_mul, add_zero] at him
    norm_num at him
  · apply Complex.ext
    · simp only [cubicEdge, quadEdge, p₀, p₁₃, p₂₃, p₁, Complex.add_re, Complex.smul_re,
        Complex.zero_re, mul_zero, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_one, Complex.one_re, Complex.div_ofNat_re]
      norm_num
    · simp only [cubicEdge, quadEdge, p₀, p₁₃, p₂₃, p₁, Complex.add_im, Complex.smul_im,
        Complex.zero_im, mul_zero, zero_add, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_one, Complex.one_im,
        Complex.div_ofNat_im, add_zero]
      norm_num
  · simpa only [uIcc_of_le zero_le_one] using
      volume_image_cubicEdge_eq_zero p₀ p₁₃ p₂₃ p₁ 0 1

/-- Vertices `![0, 1, 1 + i, i]` of the positively oriented unit square in `ℂ`. -/
def unitSquareVertices : Fin 4 → ℂ :=
  ![0, 1, 1 + Complex.I, Complex.I]

/-- Definitional formula for `unitSquareVertices`. -/
theorem unitSquareVertices_def : unitSquareVertices = ![0, 1, 1 + Complex.I, Complex.I] := by rfl

/-- Closed piecewise-`C¹` segment chain traversing the boundary of the unit square `[0, 1]^2`
counterclockwise on `[0, 4]`. -/
def unitSquareSegmentChain (t : ℝ) : ℂ :=
  segmentChain
    (fun l : Fin 4 ↦
      fun s ↦ AffineMap.lineMap (unitSquareVertices l) (unitSquareVertices (l + 1)) s)
    (fun _ ↦ 0) (fun _ ↦ 1) t

/-- Definitional formula for `unitSquareSegmentChain`. -/
theorem unitSquareSegmentChain_def (t : ℝ) :
    unitSquareSegmentChain t =
      segmentChain
        (fun l : Fin 4 ↦
          fun s ↦ AffineMap.lineMap (unitSquareVertices l) (unitSquareVertices (l + 1)) s)
        (fun _ ↦ 0) (fun _ ↦ 1) t := by rfl

private lemma unitSquareSegmentChain_join (l : Fin 4) (hl : l.1 + 1 < 4) :
    AffineMap.lineMap (unitSquareVertices l) (unitSquareVertices (l + 1)) (1 : ℝ) =
      AffineMap.lineMap (unitSquareVertices ⟨l.1 + 1, hl⟩)
        (unitSquareVertices (⟨l.1 + 1, hl⟩ + 1)) (0 : ℝ) := by
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  congr 1
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt hl]

/-- The unit square segment chain is closed: its endpoints at `0` and `4` coincide. -/
theorem unitSquareSegmentChain_closed :
    unitSquareSegmentChain 0 = unitSquareSegmentChain 4 := by
  rw [unitSquareSegmentChain_def, unitSquareSegmentChain_def]
  refine segmentChain_closed _ _ _ ?_
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  have hrev : (Fin.rev (0 : Fin 4)) + 1 = 0 := by decide
  rw [hrev]

/-- The unit square segment chain is piecewise `C¹` on `[0, 4]`. -/
theorem isPiecewiseC1On_unitSquareSegmentChain :
    TauCeti.IsPiecewiseC1On unitSquareSegmentChain 0 4 := by
  rw [show unitSquareSegmentChain =
      segmentChain
        (fun l : Fin 4 ↦
          fun s ↦ AffineMap.lineMap (unitSquareVertices l) (unitSquareVertices (l + 1)) s)
        (fun _ ↦ 0) (fun _ ↦ 1) from rfl]
  exact isPiecewiseC1On_segmentChain _ _ _
    (fun l ↦ TauCeti.IsPiecewiseC1On.of_contDiffOn (by
      have hcd : ContDiff ℝ 1
          (fun s : ℝ ↦ AffineMap.lineMap (unitSquareVertices l)
            (unitSquareVertices (l + 1)) s) := by
        simp_rw [AffineMap.lineMap_apply_module']
        fun_prop
      exact hcd.contDiffOn))
    unitSquareSegmentChain_join

/-- The unit square segment chain is absolutely continuous on `[0, 4]`. -/
theorem absolutelyContinuousOnInterval_unitSquareSegmentChain :
    AbsolutelyContinuousOnInterval unitSquareSegmentChain 0 4 :=
  isPiecewiseC1On_unitSquareSegmentChain.absolutelyContinuousOnInterval

/-- The unit square boundary has zero planar area. -/
theorem volume_image_unitSquareSegmentChain_eq_zero :
    volume (unitSquareSegmentChain '' Icc (0 : ℝ) 4) = 0 := by
  simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] using
    absolutelyContinuousOnInterval_unitSquareSegmentChain.addHaar_image_uIcc_eq_zero
      volume (by rw [Complex.finrank_real_complex]; norm_num)

/-- Exact Green area circulation `∮ x dy = 1` around `unitSquareSegmentChain`. -/
theorem integral_circulationFun_unitSquareSegmentChain :
    (∫ t in (0 : ℝ)..4,
        TauCeti.Green.circulationFun (fun _ ↦ 0) Complex.re unitSquareSegmentChain t) = 1 := by
  let L : Fin 4 → ℝ → ℂ := fun l s ↦
    AffineMap.lineMap (unitSquareVertices l) (unitSquareVertices (l + 1)) s
  have hL : ∀ l : Fin 4, AbsolutelyContinuousOnInterval (L l) 0 1 := fun l ↦
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by
      have hcd : ContDiff ℝ 1 (L l) := by
        simp_rw [L, AffineMap.lineMap_apply_module']
        fun_prop
      exact hcd.contDiffOn) |>.absolutelyContinuousOnInterval
  have hsum := integral_circulationFun_segmentChain L (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 0) Complex.re hL (fun _ ↦ continuousOn_const)
    (fun _ ↦ Complex.continuous_re.continuousOn)
  have hunit : unitSquareSegmentChain = segmentChain L (fun _ ↦ 0) (fun _ ↦ 1) := rfl
  rw [hunit]
  norm_num only [Nat.cast_ofNat] at hsum ⊢
  rw [hsum, Fin.sum_univ_four]
  have hderiv : ∀ (p q : ℂ) (s : ℝ), deriv (fun u : ℝ ↦ AffineMap.lineMap p q u) s = q - p :=
    fun p q s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ AffineMap.lineMap p q u) (q - p) s := by
        have h : (fun u : ℝ ↦ AffineMap.lineMap p q u) = fun u ↦ p + u • (q - p) := by
          ext u
          rw [AffineMap.lineMap_apply_module']
          abel
        rw [h]
        simpa using ((hasDerivAt_id s).smul_const (q - p)).const_add p
      exact hd.deriv
  have hcirc : ∀ (p q : ℂ) (s : ℝ),
      TauCeti.Green.circulationFun (fun _ ↦ 0) Complex.re (fun u ↦ AffineMap.lineMap p q u) s =
        (AffineMap.lineMap p q s).re * (q - p).im := fun p q s ↦ by
    rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply, hderiv]
    simp
  simp_rw [L, hcirc, unitSquareVertices]
  norm_num [AffineMap.lineMap_apply_module']

end Witnesses

end PaperLib.NumericalAnalysis.Isoparametric
