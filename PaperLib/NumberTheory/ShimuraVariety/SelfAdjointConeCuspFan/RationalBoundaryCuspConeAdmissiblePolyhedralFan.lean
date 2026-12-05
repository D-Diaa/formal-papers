module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Toric.FultonSubdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import PaperLib.AlgebraicGeometry.ShimuraVarieties.AdelicQuotient
import PaperLib.Geometry.Toric.SimplicialCone
import PaperLib.GroupTheory.ArithmeticLattice.Congruence
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
import TauCeti.Geometry.Toric.Algebraic.Ray.Equiv
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# Self-Adjoint Cusp Cones, Admissible Polyhedral Fans, and Toroidal Boundary Incidence

This module develops Ash–Mumford–Rapoport–Tai combinatorial boundary theory for rational boundary
components of Shimura varieties under standard Lean axioms.
-/

public section

namespace NumberTheory.DeligneTorusConeLattice

open scoped InnerProductSpace Pointwise

universe u v w

private lemma div_two_mul_norm_add_one_lt {V : Type*} [NormedAddCommGroup V] {δ : ℝ}
    (hδ : 0 < δ) (y : V) : (δ / (2 * (‖y‖ + 1))) * ‖y‖ < δ := by
  have hle : ‖y‖ / (‖y‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [norm_nonneg y])
  calc (δ / (2 * (‖y‖ + 1))) * ‖y‖ = (δ / 2) * (‖y‖ / (‖y‖ + 1)) := by field_simp
    _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ < δ := by linarith

private lemma zero_mem_closure_convexCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hne : (C : Set V).Nonempty) : (0 : V) ∈ closure (C : Set V) :=
  let ⟨y, hy⟩ := hne
  mem_closure_of_tendsto (by simpa only [zero_smul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y)
    (Filter.Eventually.of_forall fun _ ↦ C.smul_mem (by positivity) hy)
section SelfAdjointCone
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- An open, nonempty, salient convex cone `C ⊆ V` equal to its own open dual cone. -/
def IsSelfAdjointOpenCone (C : ConvexCone ℝ V) : Prop :=
  IsOpen (C : Set V) ∧ (C : Set V).Nonempty ∧
    closure (C : Set V) ∩ -(closure (C : Set V)) ⊆ {0} ∧
    ∀ y : V, y ∈ C ↔ ∀ x ∈ closure (C : Set V), x ≠ 0 → 0 < ⟪x, y⟫_ℝ

theorem isSelfAdjointOpenCone_iff (C : ConvexCone ℝ V) :
    IsSelfAdjointOpenCone C ↔ IsOpen (C : Set V) ∧ (C : Set V).Nonempty ∧
      closure (C : Set V) ∩ -(closure (C : Set V)) ⊆ {0} ∧
      ∀ y : V, y ∈ C ↔ ∀ x ∈ closure (C : Set V), x ≠ 0 → 0 < ⟪x, y⟫_ℝ := Iff.rfl

theorem isSelfAdjointOpenCone_def (C : ConvexCone ℝ V) : IsSelfAdjointOpenCone C =
    (IsOpen (C : Set V) ∧ (C : Set V).Nonempty ∧
      closure (C : Set V) ∩ -(closure (C : Set V)) ⊆ {0} ∧
      ∀ y : V, y ∈ C ↔ ∀ x ∈ closure (C : Set V), x ≠ 0 → 0 < ⟪x, y⟫_ℝ) :=
  propext (isSelfAdjointOpenCone_iff C)

theorem IsSelfAdjointOpenCone.isOpen {C : ConvexCone ℝ V} (hC : IsSelfAdjointOpenCone C) :
    IsOpen (C : Set V) := hC.1

theorem IsSelfAdjointOpenCone.nonempty {C : ConvexCone ℝ V} (hC : IsSelfAdjointOpenCone C) :
    (C : Set V).Nonempty := hC.2.1

theorem IsSelfAdjointOpenCone.closure_inter_neg_subset {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) :
    closure (C : Set V) ∩ -(closure (C : Set V)) ⊆ {0} := hC.2.2.1

theorem IsSelfAdjointOpenCone.mem_iff {C : ConvexCone ℝ V} (hC : IsSelfAdjointOpenCone C)
    (y : V) : y ∈ C ↔ ∀ x ∈ closure (C : Set V), x ≠ 0 → 0 < ⟪x, y⟫_ℝ := hC.2.2.2 y

theorem IsSelfAdjointOpenCone.zero_mem_closure {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) : (0 : V) ∈ closure (C : Set V) :=
  zero_mem_closure_convexCone hC.nonempty

theorem IsSelfAdjointOpenCone.closure_inter_neg_eq {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) : closure (C : Set V) ∩ -(closure (C : Set V)) = {0} :=
  Set.Subset.antisymm hC.closure_inter_neg_subset <| Set.singleton_subset_iff.2
    ⟨hC.zero_mem_closure, by simpa only [Set.mem_neg, neg_zero] using hC.zero_mem_closure⟩

private lemma open_convexCone_closure_add_mem {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V))
    {x y : V} (hx : x ∈ closure (C : Set V)) (hy : y ∈ C) : x + y ∈ C := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen y hy
  obtain ⟨z, hzC, hzx⟩ := Metric.mem_closure_iff.1 hx δ hδ
  have hy' : y + (x - z) ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact dist_eq_norm x z ▸ hzx
  exact (show z + (y + (x - z)) = x + y by abel) ▸ C.add_mem hzC (hball hy')

theorem IsSelfAdjointOpenCone.interior_closure_eq {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) : interior (closure (C : Set V)) = (C : Set V) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hC.isOpen)
  obtain ⟨y₀, hy₀⟩ := hC.nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let t := δ / (2 * (‖y₀‖ + 1)); have ht : 0 < t := by positivity
  have hmem : x - t • y₀ ∈ closure (C : Set V) := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]; exact div_two_mul_norm_add_one_lt hδ y₀
  exact SetLike.mem_coe.2 (by simpa only [sub_add_cancel] using
    open_convexCone_closure_add_mem hC.isOpen hmem (C.smul_mem ht hy₀))

theorem IsSelfAdjointOpenCone.mem_closure_iff {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) (x : V) :
    x ∈ closure (C : Set V) ↔ ∀ y ∈ C, 0 ≤ ⟪x, y⟫_ℝ := by
  refine ⟨fun hx y hy ↦ ?_, fun hnonneg ↦ ?_⟩
  · by_cases hx0 : x = 0; · subst hx0; simp only [inner_zero_left, le_refl]
    exact ((hC.mem_iff y).1 hy x hx hx0).le
  · obtain ⟨y₀, hy₀⟩ := hC.nonempty
    have hcl : IsClosed {z : V | 0 ≤ ⟪z, x⟫_ℝ} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    refine mem_closure_of_tendsto (by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y₀))
      (Filter.Eventually.of_forall fun n ↦ (hC.mem_iff _).2 fun u hu hu0 ↦ ?_)
    have hmem : u ∈ {z : V | 0 ≤ ⟪z, x⟫_ℝ} := hcl.closure_eq ▸
      closure_mono (fun z hz ↦ by dsimp; rw [real_inner_comm]; exact hnonneg z hz) hu
    rw [inner_add_right, inner_smul_right]
    exact add_pos_of_nonneg_of_pos hmem (mul_pos (by positivity) ((hC.mem_iff y₀).1 hy₀ u hu hu0))
end SelfAdjointCone
section RationalClosure
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Rational vectors in `V` with respect to an integral lattice `i : N →+ V`. -/
def rationalSpanSet (i : N →+ V) : Set V :=
  {v : V | ∃ (m : ℕ) (n : N), 0 < m ∧ (m : ℝ) • v = i n}

@[simp] theorem mem_rationalSpanSet_iff (i : N →+ V) (v : V) :
    v ∈ rationalSpanSet i ↔ ∃ (m : ℕ) (n : N), 0 < m ∧ (m : ℝ) • v = i n := Iff.rfl

/-- The Ash–Mumford–Rapoport–Tai rational polyhedral closure `C^*(F)` of `C` for `i : N →+ V`. -/
def rationalPolyhedralClosure (i : N →+ V) (C : ConvexCone ℝ V) : PointedCone ℝ V :=
  PointedCone.hull ℝ (closure (C : Set V) ∩ rationalSpanSet i)

@[simp] theorem mem_rationalPolyhedralClosure_iff (i : N →+ V) (C : ConvexCone ℝ V) (x : V) :
    x ∈ rationalPolyhedralClosure i C ↔
      x ∈ PointedCone.hull ℝ (closure (C : Set V) ∩ rationalSpanSet i) := Iff.rfl

theorem rationalPolyhedralClosure_def (i : N →+ V) (C : ConvexCone ℝ V) :
    rationalPolyhedralClosure i C = PointedCone.hull ℝ (closure (C : Set V) ∩ rationalSpanSet i) :=
  PointedCone.ext (mem_rationalPolyhedralClosure_iff i C)

/-- When `C` is nonempty, `rationalPolyhedralClosure i C` is contained in `closure C`. -/
theorem rationalPolyhedralClosure_subset_closure (i : N →+ V) {C : ConvexCone ℝ V}
    (hne : (C : Set V).Nonempty) :
    (rationalPolyhedralClosure i C : Set V) ⊆ closure (C : Set V) := by
  let K := C.closure.toPointedCone (ConvexCone.mem_closure.2 (zero_mem_closure_convexCone hne))
  rw [← ConvexCone.coe_closure C]; change (rationalPolyhedralClosure i C : Set V) ⊆ (K : Set V)
  rw [rationalPolyhedralClosure_def]
  exact Submodule.span_le.2 fun _ hx ↦ ConvexCone.mem_closure.2 hx.1

private lemma sum_rat_smul_mem_rationalSpanSet {i : N →+ V} {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (q : Fin d → ℚ) :
    (∑ j : Fin d, (q j : ℝ) • i (bN j)) ∈ rationalSpanSet i := by
  let D : ℕ := ∏ j : Fin d, (q j).den
  refine ⟨D, ∑ j : Fin d, (((D / (q j).den : ℕ) : ℤ) * (q j).num) • bN j,
    Finset.prod_pos fun j _ ↦ (q j).pos, ?_⟩
  rw [Finset.smul_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; congr 1
  have hdiv : ((D / (q j).den : ℕ) : ℝ) * ((q j).den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  rw [Rat.cast_def, ← hdiv, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (q j).den_nz)]
  push_cast; rfl

/-- Every open convex cone `C` is contained in its rational polyhedral closure `C^*(F)`. -/
theorem mem_rationalPolyhedralClosure_of_mem_cone {i : N →+ V}
    (hi : TauCeti.Toric.IsIntegralLattice i) {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V))
    {x : V} (hx : x ∈ C) : x ∈ rationalPolyhedralClosure i C := by
  let _ := hi.free; let _ := hi.finite; let d := Module.finrank ℤ N
  let bN := Module.finBasis ℤ N; let bV : Module.Basis (Fin d) ℝ V := hi.isBaseChange.basis bN
  have hbV (j : Fin d) : bV j = i (bN j) := by simpa [bV] using hi.isBaseChange.basis_apply bN j
  by_cases hd : d = 0
  · exact (show x = 0 from (bV.sum_repr x).symm.trans
      (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hd ▸ j))).symm ▸ zero_mem _
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  let M : ℝ := (∑ j : Fin d, ‖bV j‖) + 1; let δ : ℝ := ε / (2 * M)
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  have hδM : δ * M = ε / 2 := by dsimp [δ]; field_simp
  let c : Fin d → ℝ := fun j ↦ bV.repr x j
  choose p hp_lo hp_hi using fun j ↦
    exists_rat_btwn (sub_lt_self (c j) (div_pos hδ (by exact_mod_cast hdpos : (0 : ℝ) < d)))
  let s : ℝ := ∑ j : Fin d, (c j - (p j : ℝ))
  have hs_pos : 0 < s :=
    Finset.sum_pos (fun j _ ↦ sub_pos.2 (hp_hi j)) ⟨⟨0, hdpos⟩, Finset.mem_univ _⟩
  have hs_lt : s < δ := by
    simpa [s, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _
      (by exact_mod_cast hdpos : (0 : ℝ) < d).ne'] using Finset.sum_lt_sum
      (fun j _ ↦ (sub_lt_comm.1 (hp_lo j)).le) ⟨⟨0, hdpos⟩, Finset.mem_univ _,
        sub_lt_comm.1 (hp_lo _)⟩
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hs_lt
  have hr_pos : (0 : ℝ) < r := hs_pos.trans hr_gt
  let v₀ : V := ∑ j : Fin d, (p j : ℝ) • bV j; let v (k : Fin d) : V := v₀ + (r : ℝ) • bV k
  have hv_rat (q : Fin d → ℚ) : (∑ j : Fin d, (q j : ℝ) • bV j) ∈ rationalSpanSet i := by
    simp_rw [hbV]; exact sum_rat_smul_mem_rationalSpanSet bN q
  have hvQ (k : Fin d) : v k ∈ rationalSpanSet i := (show v k = ∑ j : Fin d,
      ((p j + if j = k then r else 0 : ℚ) : ℝ) • bV j by simp only [v, v₀, Rat.cast_add,
      apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, add_smul, ite_smul, zero_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]) ▸ hv_rat _
  have hv₀_norm : ‖v₀ - x‖ < ε / 2 := calc
    ‖v₀ - x‖ = ‖∑ j : Fin d, ((p j : ℝ) - c j) • bV j‖ := by
      conv_lhs => rw [← bV.sum_repr x]; simp only [v₀, c, ← Finset.sum_sub_distrib, ← sub_smul]
    _ ≤ ∑ j : Fin d, |(p j : ℝ) - c j| * ‖bV j‖ :=
      (norm_sum_le _ _).trans_eq (by simp [norm_smul])
    _ ≤ ∑ j : Fin d, δ * ‖bV j‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by rw [abs_of_neg (sub_neg.2 (hp_hi j)), neg_sub]; exact
        (sub_lt_comm.1 (hp_lo j)).le.trans (div_le_self hδ.le (by exact_mod_cast hdpos)))
      (norm_nonneg _)
    _ < δ * M := by rw [← Finset.mul_sum]; exact mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε / 2 := hδM
  have hvk_ball (k : Fin d) : v k ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖v k - x‖ = ‖(v₀ - x) + (r : ℝ) • bV k‖ := by dsimp [v]; rw [add_sub_right_comm]
      _ ≤ ‖v₀ - x‖ + (r : ℝ) * ‖bV k‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le])
      _ < ε / 2 + δ * M := add_lt_add hv₀_norm (mul_lt_mul' hr_lt.le (lt_of_le_of_lt
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (bV j)) (Finset.mem_univ k))
        (lt_add_one _)) (norm_nonneg _) hδ)
      _ = ε := by rw [hδM, add_halves]
  have hcomb : (1 - s / (r : ℝ)) • v₀ + ∑ k : Fin d, ((c k - (p k : ℝ)) / (r : ℝ)) • v k = x := by
    have hcoeff : (1 - s / (r : ℝ)) + ∑ k : Fin d, (c k - (p k : ℝ)) / (r : ℝ) = 1 := by
      rw [← Finset.sum_div]; dsimp only [s]; ring
    simp_rw [v, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← add_assoc, ← add_smul,
      hcoeff, one_smul, smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    conv_rhs => rw [← bV.sum_repr x]
    dsimp only [v₀, c]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
  rw [← hcomb]; exact Submodule.add_mem _ (PointedCone.smul_mem _ (sub_nonneg.2
      ((div_le_one hr_pos).2 hr_gt.le)) (PointedCone.subset_hull ⟨subset_closure (hball
      (Metric.mem_ball.2 ((dist_eq_norm v₀ x).symm ▸ hv₀_norm.trans (half_lt_self hε)))),
      hv_rat p⟩)) (Submodule.sum_mem _ fun k _ ↦ PointedCone.smul_mem _
      (div_nonneg (sub_pos.2 (hp_hi k)).le hr_pos.le)
      (PointedCone.subset_hull ⟨subset_closure (hball (hvk_ball k)), hvQ k⟩))

theorem subset_rationalPolyhedralClosure_of_isOpen {i : N →+ V}
    (hi : TauCeti.Toric.IsIntegralLattice i) {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V)) :
    (C : Set V) ⊆ rationalPolyhedralClosure i C :=
  fun _ hx ↦ mem_rationalPolyhedralClosure_of_mem_cone hi hopen hx
end RationalClosure
section SelfAdjointRationalClosure
variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem IsSelfAdjointOpenCone.interior_rationalPolyhedralClosure_eq
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) :
    interior (rationalPolyhedralClosure i C : Set V) = (C : Set V) :=
  Set.Subset.antisymm ((interior_mono (rationalPolyhedralClosure_subset_closure i
    hC.nonempty)).trans hC.interior_closure_eq.subset)
    (interior_maximal (subset_rationalPolyhedralClosure_of_isOpen hi hC.isOpen) hC.isOpen)

theorem IsSelfAdjointOpenCone.salient_rationalPolyhedralClosure
    (i : N →+ V) {C : ConvexCone ℝ V} (hC : IsSelfAdjointOpenCone C) :
    ((rationalPolyhedralClosure i C : PointedCone ℝ V) : ConvexCone ℝ V).Salient :=
  fun _ hx hx0 hnx ↦ hx0 (hC.closure_inter_neg_subset
    ⟨rationalPolyhedralClosure_subset_closure i hC.nonempty hx,
      by simpa using rationalPolyhedralClosure_subset_closure i hC.nonempty hnx⟩)

theorem IsSelfAdjointOpenCone.span_rationalPolyhedralClosure_eq_top
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) :
    Submodule.span ℝ (rationalPolyhedralClosure i C : Set V) = ⊤ := by
  refine _root_.eq_top_iff.2 fun z _ ↦ ?_; obtain ⟨x₀, hx₀⟩ := hC.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isOpen x₀ hx₀
  by_cases hz : z = 0; · subst hz; exact zero_mem _
  let t := ε / (2 * ‖z‖); have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.2 hz))
  have hmem : x₀ + t • z ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [show ε / (2 * ‖z‖) * ‖z‖ = ε / 2 by field_simp]; linarith
  have hsub := subset_rationalPolyhedralClosure_of_isOpen hi hC.isOpen
  exact (inv_smul_smul₀ ht.ne' z).symm ▸ Submodule.smul_mem _ t⁻¹ (by
    simpa using sub_mem (Submodule.subset_span (R := ℝ) (hsub (hball hmem)))
      (Submodule.subset_span (R := ℝ) (hsub hx₀)))
end SelfAdjointRationalClosure
section ConeRelInterior
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- The relative interior of a pointed cone `σ ⊆ V` inside its real linear span. -/
def coneRelInterior (σ : PointedCone ℝ V) : Set V :=
  {x ∈ (σ : Set V) | ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    U ∩ (Submodule.span ℝ (σ : Set V) : Set V) ⊆ σ}

@[simp] theorem mem_coneRelInterior_iff (σ : PointedCone ℝ V) (x : V) :
    x ∈ coneRelInterior σ ↔ x ∈ σ ∧ ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      U ∩ (Submodule.span ℝ (σ : Set V) : Set V) ⊆ σ := Iff.rfl

theorem coneRelInterior_subset (σ : PointedCone ℝ V) : coneRelInterior σ ⊆ (σ : Set V) :=
  fun _ hx ↦ hx.1

theorem coneRelInterior_eq_interior_of_span_eq_top {σ : PointedCone ℝ V}
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    coneRelInterior σ = interior (σ : Set V) := by
  ext x; simp only [mem_coneRelInterior_iff, hspan, Submodule.top_coe, Set.inter_univ,
    mem_interior]
  exact ⟨fun ⟨_, U, hU, hxU, hs⟩ ↦ ⟨U, hs, hU, hxU⟩, fun ⟨U, hs, hU, hxU⟩ ↦ ⟨hs hxU, U, hU, hxU,
    hs⟩⟩

private lemma affineSpan_cone_eq_span (σ : PointedCone ℝ V) :
    (affineSpan ℝ (σ : Set V) : Set V) = (Submodule.span ℝ (σ : Set V) : Set V) :=
  Set.Subset.antisymm (fun _ hx ↦ (affineSpan_le (Q := (Submodule.span ℝ
      (σ : Set V)).toAffineSubspace).2 Submodule.subset_span) hx) fun _ hx ↦ by
    have hdir : Submodule.span ℝ (σ : Set V) ≤ (affineSpan ℝ (σ : Set V)).direction :=
      Submodule.span_le.2 fun y hy ↦ by
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy)
          (subset_affineSpan ℝ _ (zero_mem σ))
    simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir hx)
      (subset_affineSpan ℝ _ (zero_mem σ))

private lemma coneRelInterior_eq_intrinsicInterior (σ : PointedCone ℝ V) :
    coneRelInterior σ = intrinsicInterior ℝ (σ : Set V) := by
  have haff := affineSpan_cone_eq_span σ
  ext x; simp only [mem_coneRelInterior_iff, mem_intrinsicInterior, mem_interior]
  refine ⟨fun ⟨hxσ, U, hU, hxU, hsub⟩ ↦ ⟨⟨x, subset_affineSpan ℝ _ hxσ⟩, ⟨Subtype.val ⁻¹' U,
    fun y hy ↦ hsub ⟨hy, haff ▸ y.2⟩, hU.preimage continuous_subtype_val, hxU⟩, rfl⟩, ?_⟩
  rintro ⟨⟨y, hy⟩, ⟨W, hWsub, hWopen, hyW⟩, rfl⟩
  obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.1 hWopen
  exact ⟨hWsub hyW, U, hUopen, hyW, fun z ⟨hzU, hzs⟩ ↦
    hWsub (show (⟨z, SetLike.mem_coe.1 (haff.symm ▸ hzs)⟩ :
      affineSpan ℝ (σ : Set V)) ∈ Subtype.val ⁻¹' U from hzU)⟩

theorem nonempty_coneRelInterior [FiniteDimensional ℝ V] (σ : PointedCone ℝ V) :
    (coneRelInterior σ).Nonempty := (coneRelInterior_eq_intrinsicInterior σ).symm ▸
  Set.Nonempty.intrinsicInterior σ.convex ⟨0, zero_mem σ⟩

theorem coneRelInterior_sub_smul_mem {σ : PointedCone ℝ V} {x y : V}
    (hx : x ∈ coneRelInterior σ) (hy : y ∈ σ) : ∃ t : ℝ, 0 < t ∧ x - t • y ∈ σ := by
  obtain ⟨hxσ, U, hUopen, hxU, hUsub⟩ := hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen x hxU
  let t := δ / (2 * (‖y‖ + 1)); have ht : 0 < t := by positivity
  refine ⟨t, ht, hUsub ⟨hball (Metric.mem_ball.2 ?_), sub_mem (Submodule.subset_span hxσ)
    (Submodule.smul_mem _ t (Submodule.subset_span hy))⟩⟩
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
  exact div_two_mul_norm_add_one_lt hδ y

theorem zero_notMem_coneRelInterior_of_ne_bot {σ : PointedCone ℝ V}
    (hsal : (σ : ConvexCone ℝ V).Salient) (hne : σ ≠ ⊥) : (0 : V) ∉ coneRelInterior σ := by
  intro h0; obtain ⟨y, hyσ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨t, ht, hneg⟩ := coneRelInterior_sub_smul_mem h0 hyσ
  rw [zero_sub] at hneg; exact hsal (t • y) (σ.smul_mem ht.le hyσ) (smul_ne_zero ht.ne' hy0) hneg

theorem coneRelInterior_map_injective {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (e : V₁ →ₗ[ℝ] V₂) (he : Function.Injective e) (σ : PointedCone ℝ V₁) :
    coneRelInterior (σ.map e) = e '' coneRelInterior σ := by
  let eqv : V₁ ≃L[ℝ] LinearMap.range e := (LinearEquiv.ofInjective e he).toContinuousLinearEquiv
  have hspan : Submodule.span ℝ ((σ.map e : PointedCone ℝ V₂) : Set V₂) =
      (Submodule.span ℝ (σ : Set V₁)).map e := by
    rw [show ((σ.map e : PointedCone ℝ V₂) : Set V₂) = e '' (σ : Set V₁) from
      Set.ext fun _ ↦ PointedCone.mem_map, Submodule.map_span]
  ext y; constructor
  · rintro ⟨⟨x, hxσ, rfl⟩, U₂, hU₂, hxU₂, hU₂sub⟩
    refine ⟨x, ⟨hxσ, eqv ⁻¹' (Subtype.val ⁻¹' U₂), hU₂.preimage
      (continuous_subtype_val.comp eqv.continuous), hxU₂, fun z ⟨hzU, hzs⟩ ↦ ?_⟩, rfl⟩
    obtain ⟨w, hwσ, hwz⟩ := hU₂sub ⟨hzU, hspan ▸ Submodule.mem_map_of_mem hzs⟩
    exact (he hwz) ▸ hwσ
  · rintro ⟨x, ⟨hxσ, U₁, hU₁, hxU₁, hU₁sub⟩, rfl⟩
    obtain ⟨U₂, hU₂, hU₂eq⟩ := isOpen_induced_iff.1 (hU₁.preimage eqv.symm.continuous)
    refine ⟨⟨x, hxσ, rfl⟩, U₂, hU₂, by
      change (⟨e x, LinearMap.mem_range_self e x⟩ : LinearMap.range e) ∈ Subtype.val ⁻¹' U₂
      rw [hU₂eq]; change eqv.symm (eqv x) ∈ U₁; simpa using hxU₁, fun z ⟨hzU₂, hzs⟩ ↦ ?_⟩
    rw [hspan] at hzs; obtain ⟨u, hu, rfl⟩ := hzs
    have huU : u ∈ U₁ := by
      change eqv u ∈ Subtype.val ⁻¹' U₂ at hzU₂; rw [hU₂eq] at hzU₂; simpa using hzU₂
    exact ⟨u, hU₁sub ⟨huU, hu⟩, rfl⟩
end ConeRelInterior
theorem IsSelfAdjointOpenCone.coneRelInterior_rationalPolyhedralClosure_eq
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {C : ConvexCone ℝ V}
    (hC : IsSelfAdjointOpenCone C) :
    coneRelInterior (rationalPolyhedralClosure i C) = (C : Set V) :=
  (coneRelInterior_eq_interior_of_span_eq_top (hC.span_rationalPolyhedralClosure_eq_top hi)).trans
    (hC.interior_rationalPolyhedralClosure_eq hi)

/-! ### 2. Rational cusp cone data and boundary-component posets -/

section CuspDataAndPosets
/-- A rational cusp cone `(N, V, i, C, Γ)` in the sense of Ash–Mumford–Rapoport–Tai. -/
structure RationalCuspCone (N : Type u) (V : Type v) [AddCommGroup N]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Integral lattice embedding `N →+ V`. -/
  latticeMap : N →+ V
  isIntegralLattice : TauCeti.Toric.IsIntegralLattice latticeMap
  /-- Open homogeneous self-adjoint cone `C ⊆ V`. -/
  cone : ConvexCone ℝ V
  isSelfAdjointOpen : IsSelfAdjointOpenCone cone
  /-- Arithmetic subgroup `Γ ≤ Aut(N)` preserving `cone`. -/
  arithGroup : Subgroup (N ≃ₗ[ℤ] N)
  arithGroup_preserves_cone : ∀ γ ∈ arithGroup, ∀ x ∈ cone,
    isIntegralLattice.extend latticeMap γ.toAddMonoidHom x ∈ cone

/-- Alias for `RationalCuspCone` preserving the datum naming convention. -/
abbrev RationalCuspConeDatum (N : Type u) (V : Type v) [AddCommGroup N]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] := RationalCuspCone N V
namespace RationalCuspCone
variable {N : Type u} {V : Type v} [AddCommGroup N]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
@[ext] theorem ext {D₁ D₂ : RationalCuspCone N V} (hlat : D₁.latticeMap = D₂.latticeMap)
    (hcone : D₁.cone = D₂.cone) (hgroup : D₁.arithGroup = D₂.arithGroup) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only [mk.injEq]; exact ⟨hlat, hcone, hgroup⟩

private lemma extend_symm_comp_apply (D : RationalCuspCone N V) (γ : N ≃ₗ[ℤ] N) (x : V) :
    (D.isIntegralLattice.extend D.latticeMap γ.symm.toAddMonoidHom)
      ((D.isIntegralLattice.extend D.latticeMap γ.toAddMonoidHom) x) = x := by
  change (D.isIntegralLattice.extend D.latticeMap γ.symm.toAddMonoidHom).comp _ x = x
  rw [D.isIntegralLattice.extend_comp D.isIntegralLattice, show γ.symm.toAddMonoidHom.comp
    γ.toAddMonoidHom = AddMonoidHom.id N by ext; simp, D.isIntegralLattice.extend_id]; rfl

/-- Real linear automorphism of `V` induced by an integral automorphism `γ : N ≃ₗ[ℤ] N`. -/
noncomputable def realAction (D : RationalCuspCone N V) (γ : N ≃ₗ[ℤ] N) : V ≃ₗ[ℝ] V :=
  { D.isIntegralLattice.extend D.latticeMap γ.toAddMonoidHom with
    invFun := D.isIntegralLattice.extend D.latticeMap γ.symm.toAddMonoidHom
    left_inv := extend_symm_comp_apply D γ, right_inv := extend_symm_comp_apply D γ.symm }

@[simp] theorem realAction_apply_lattice (D : RationalCuspCone N V) (γ : N ≃ₗ[ℤ] N) (n : N) :
    D.realAction γ (D.latticeMap n) = D.latticeMap (γ n) :=
  D.isIntegralLattice.extend_apply D.latticeMap γ.toAddMonoidHom n

theorem realAction_one (D : RationalCuspCone N V) : D.realAction 1 = LinearEquiv.refl ℝ V :=
  LinearEquiv.ext fun x ↦ LinearMap.congr_fun
    (D.isIntegralLattice.eq_extend (f := AddMonoidHom.id N) fun _ ↦ by simp).symm x

theorem realAction_mul (D : RationalCuspCone N V) (γ δ : N ≃ₗ[ℤ] N) :
    D.realAction (γ * δ) = (D.realAction δ).trans (D.realAction γ) := LinearEquiv.ext fun x ↦
  (LinearMap.congr_fun (D.isIntegralLattice.extend_comp D.isIntegralLattice
    δ.toAddMonoidHom γ.toAddMonoidHom) x).symm

@[simp] theorem realAction_symm (D : RationalCuspCone N V) (γ : N ≃ₗ[ℤ] N) :
    (D.realAction γ).symm = D.realAction γ⁻¹ := LinearEquiv.ext fun _ ↦ rfl

theorem realAction_mem_cone (D : RationalCuspCone N V) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ D.arithGroup) {x : V} (hx : x ∈ D.cone) : D.realAction γ x ∈ D.cone :=
  D.arithGroup_preserves_cone γ hγ x hx

@[simp] theorem realAction_mem_cone_iff (D : RationalCuspCone N V) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ D.arithGroup) (x : V) : D.realAction γ x ∈ D.cone ↔ x ∈ D.cone :=
  ⟨fun hx ↦ by simpa [← realAction_symm] using D.realAction_mem_cone (D.arithGroup.inv_mem hγ) hx,
    D.realAction_mem_cone hγ⟩

theorem realAction_mem_closure_cone_iff (D : RationalCuspCone N V) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ D.arithGroup) (x : V) :
    D.realAction γ x ∈ closure (D.cone : Set V) ↔ x ∈ closure (D.cone : Set V) := by
  have _ := D.isIntegralLattice.finiteDimensional
  let h := (D.realAction γ).toContinuousLinearEquiv.toHomeomorph
  have himg : h '' (D.cone : Set V) = (D.cone : Set V) := Set.Subset.antisymm
    (fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ D.realAction_mem_cone hγ hz) fun y hy ↦ ⟨D.realAction γ⁻¹ y,
      D.realAction_mem_cone (D.arithGroup.inv_mem hγ) hy, (D.realAction γ).apply_symm_apply y⟩
  change h x ∈ closure (D.cone : Set V) ↔ _; conv_lhs => rw [← himg, ← h.image_closure]
  exact h.injective.mem_set_image

/-- The rational polyhedral closure `C^*(D)` attached to a `RationalCuspCone`. -/
def rationalClosure (D : RationalCuspCone N V) : PointedCone ℝ V :=
  rationalPolyhedralClosure D.latticeMap D.cone

theorem rationalClosure_def (D : RationalCuspCone N V) :
    D.rationalClosure = rationalPolyhedralClosure D.latticeMap D.cone :=
  PointedCone.ext fun _ ↦ .rfl

theorem subset_rationalClosure (D : RationalCuspCone N V) : (D.cone : Set V) ⊆ D.rationalClosure :=
  subset_rationalPolyhedralClosure_of_isOpen D.isIntegralLattice D.isSelfAdjointOpen.isOpen

theorem rationalClosure_subset_closure (D : RationalCuspCone N V) :
    (D.rationalClosure : Set V) ⊆ closure (D.cone : Set V) :=
  rationalPolyhedralClosure_subset_closure D.latticeMap D.isSelfAdjointOpen.nonempty

theorem salient_rationalClosure (D : RationalCuspCone N V) :
    ((D.rationalClosure : PointedCone ℝ V) : ConvexCone ℝ V).Salient :=
  D.isSelfAdjointOpen.salient_rationalPolyhedralClosure D.latticeMap

theorem coneRelInterior_rationalClosure_eq (D : RationalCuspCone N V) :
    coneRelInterior D.rationalClosure = (D.cone : Set V) :=
  D.isSelfAdjointOpen.coneRelInterior_rationalPolyhedralClosure_eq D.isIntegralLattice

theorem realAction_mem_rationalSpanSet_iff (D : RationalCuspCone N V) (γ : N ≃ₗ[ℤ] N) (x : V) :
    D.realAction γ x ∈ rationalSpanSet D.latticeMap ↔ x ∈ rationalSpanSet D.latticeMap := by
  refine ⟨fun ⟨m, n, hm, hmn⟩ ↦ ⟨m, γ⁻¹ n, hm, ?_⟩, fun ⟨m, n, hm, hmn⟩ ↦ ⟨m, γ n, hm, ?_⟩⟩
  · apply (D.realAction γ).injective; rw [map_smul, hmn, realAction_apply_lattice]; simp
  · rw [← map_smul, hmn, realAction_apply_lattice]

theorem map_rationalClosure_eq (D : RationalCuspCone N V) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ D.arithGroup) :
    D.rationalClosure.map (D.realAction γ : V →ₗ[ℝ] V) = D.rationalClosure := by
  let S := closure (D.cone : Set V) ∩ rationalSpanSet D.latticeMap
  have hS : (D.realAction γ : V →ₗ[ℝ] V) '' S = S := Set.Subset.antisymm
    (fun _ ⟨_, ⟨hC, hQ⟩, hzx⟩ ↦ hzx ▸ ⟨(D.realAction_mem_closure_cone_iff hγ _).2 hC,
      (D.realAction_mem_rationalSpanSet_iff γ _).2 hQ⟩)
    (fun y ⟨hC, hQ⟩ ↦ ⟨D.realAction γ⁻¹ y, ⟨(D.realAction_mem_closure_cone_iff
      (D.arithGroup.inv_mem hγ) y).2 hC, (D.realAction_mem_rationalSpanSet_iff γ⁻¹ y).2 hQ⟩,
      (D.realAction γ).apply_symm_apply y⟩)
  rw [rationalClosure_def, rationalPolyhedralClosure_def, PointedCone.map, Submodule.map_span]
  exact congrArg (PointedCone.hull ℝ) hS

theorem realAction_mem_rationalClosure_iff (D : RationalCuspCone N V) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ D.arithGroup) (x : V) :
    D.realAction γ x ∈ D.rationalClosure ↔ x ∈ D.rationalClosure := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ D.map_rationalClosure_eq hγ ▸ PointedCone.mem_map.2 ⟨x, hx, rfl⟩⟩
  have hx' : D.realAction γ⁻¹ (D.realAction γ x) ∈ D.rationalClosure.map
      (D.realAction γ⁻¹ : V →ₗ[ℝ] V) := PointedCone.mem_map.2 ⟨D.realAction γ x, hx, rfl⟩
  rwa [D.map_rationalClosure_eq (D.arithGroup.inv_mem hγ), ← realAction_symm,
    (D.realAction γ).symm_apply_apply x] at hx'

/-- Level-`ℓ` principal congruence subgroup `Γ_ℓ = {γ ∈ Γ | γ ≡ id (mod ℓ)}` in `D.arithGroup`. -/
def principalCongruence (D : RationalCuspCone N V) (ℓ : ℕ) : Subgroup (N ≃ₗ[ℤ] N) where
  carrier := {γ ∈ D.arithGroup | ∀ n : N, ∃ m : N, γ n - n = (ℓ : ℤ) • m}
  one_mem' := ⟨D.arithGroup.one_mem, fun _ ↦ ⟨0, by simp⟩⟩
  mul_mem' := fun {γ δ} ⟨hγ, hγc⟩ ⟨hδ, hδc⟩ ↦ ⟨D.arithGroup.mul_mem hγ hδ, fun n ↦
    let ⟨mδ, hmδ⟩ := hδc n; let ⟨mγ, hmγ⟩ := hγc (δ n)
    ⟨mγ + mδ, by rw [show (γ * δ) n - n = (γ (δ n) - δ n) + (δ n - n) by
      simp [sub_add_sub_cancel], hmγ, hmδ, smul_add]⟩⟩
  inv_mem' := fun {γ} ⟨hγ, hγc⟩ ↦ ⟨D.arithGroup.inv_mem hγ, fun n ↦
    let ⟨m, hm⟩ := hγc (γ⁻¹ n)
    ⟨-m, by rw [show γ⁻¹ n - n = -(γ (γ⁻¹ n) - γ⁻¹ n) by simp, hm, smul_neg]⟩⟩

@[simp] theorem mem_principalCongruence_iff (D : RationalCuspCone N V) (ℓ : ℕ) {γ : N ≃ₗ[ℤ] N} :
    γ ∈ D.principalCongruence ℓ ↔ γ ∈ D.arithGroup ∧ ∀ n : N, ∃ m : N, γ n - n = (ℓ : ℤ) • m :=
  Iff.rfl

theorem principalCongruence_le (D : RationalCuspCone N V) (ℓ : ℕ) :
    D.principalCongruence ℓ ≤ D.arithGroup := fun _ h ↦ h.1

theorem principalCongruence_anti (D : RationalCuspCone N V) {d ℓ : ℕ} (hd : d ∣ ℓ) :
    D.principalCongruence ℓ ≤ D.principalCongruence d := fun _ ⟨hγ, hcong⟩ ↦
  ⟨hγ, fun n ↦ let ⟨m, hm⟩ := hcong n; let ⟨k, hk⟩ := hd
    ⟨(k : ℤ) • m, by rw [hm, hk, Nat.cast_mul, smul_smul]⟩⟩

private noncomputable def basisConjGL {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) : (N ≃ₗ[ℤ] N) →* Matrix.GeneralLinearGroup (Fin d) ℤ where
  toFun γ := ⟨LinearMap.toMatrix bN bN (γ : N →ₗ[ℤ] N),
    LinearMap.toMatrix bN bN (γ.symm : N →ₗ[ℤ] N),
    by rw [← LinearMap.toMatrix_comp bN bN bN, show (γ : N →ₗ[ℤ] N).comp (γ.symm : N →ₗ[ℤ] N) =
      LinearMap.id from LinearMap.ext γ.apply_symm_apply, LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_comp bN bN bN, show (γ.symm : N →ₗ[ℤ] N).comp (γ : N →ₗ[ℤ] N) =
      LinearMap.id from LinearMap.ext γ.symm_apply_apply, LinearMap.toMatrix_id]⟩
  map_one' := Units.ext (by
    change LinearMap.toMatrix bN bN (LinearMap.id : N →ₗ[ℤ] N) = 1
    rw [LinearMap.toMatrix_id])
  map_mul' γ δ := Units.ext (by
    change LinearMap.toMatrix bN bN ((γ : N →ₗ[ℤ] N).comp (δ : N →ₗ[ℤ] N)) =
      LinearMap.toMatrix bN bN (γ : N →ₗ[ℤ] N) * LinearMap.toMatrix bN bN (δ : N →ₗ[ℤ] N)
    rw [LinearMap.toMatrix_comp bN bN bN])

private lemma basisConjGL_injective {d : ℕ} (bN : Module.Basis (Fin d) ℤ N) :
    Function.Injective (basisConjGL (N := N) bN) := fun _ _ h ↦
  LinearEquiv.ext <| LinearMap.congr_fun <| (LinearMap.toMatrix bN bN).injective <|
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin d) ℤ ↦ (g : Matrix (Fin d) (Fin d) ℤ)) h

private lemma basisConjGL_entry {d : ℕ} (bN : Module.Basis (Fin d) ℤ N) (γ : N ≃ₗ[ℤ] N)
    (i j : Fin d) : ((basisConjGL bN γ : Matrix (Fin d) (Fin d) ℤ) i j) = bN.repr (γ (bN j)) i :=
  LinearMap.toMatrix_apply bN bN (γ : N →ₗ[ℤ] N) i j

private lemma mem_principalCongruence_iff_mem_zmod (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (ℓ : ℕ) {γ : N ≃ₗ[ℤ] N} (hγ : γ ∈ D.arithGroup) :
    γ ∈ D.principalCongruence ℓ ↔
      basisConjGL bN γ ∈ Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin d) ℓ := by
  rw [mem_principalCongruence_iff,
    Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd]
  refine ⟨fun ⟨_, h⟩ i j ↦ ?_, fun h ↦ ⟨hγ, fun n ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := h (bN j); refine ⟨bN.coord i m, ?_⟩
    rw [basisConjGL_entry, Matrix.one_apply, show (if i = j then (1 : ℤ) else 0) =
        bN.repr (bN j) i by rw [Module.Basis.repr_self_apply]; simp [eq_comm],
      ← Module.Basis.coord_apply, ← Module.Basis.coord_apply, ← map_sub, hm, map_zsmul, smul_eq_mul]
  · choose c hc using h; let mj (j : Fin d) : N := bN.equivFun.symm fun i ↦ c i j
    have hb (j : Fin d) : γ (bN j) - bN j = (ℓ : ℤ) • mj j := by
      apply bN.repr.injective; ext i
      rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_sub, map_zsmul, smul_eq_mul,
        Module.Basis.coord_apply, Module.Basis.coord_apply, ← basisConjGL_entry,
        Module.Basis.repr_self_apply, show (if j = i then (1 : ℤ) else 0) =
          (1 : Matrix (Fin d) (Fin d) ℤ) i j by rw [Matrix.one_apply]; simp [eq_comm], hc i j,
        Module.Basis.coord_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    refine ⟨∑ j : Fin d, bN.repr n j • mj j, ?_⟩; conv_lhs => rw [← bN.sum_repr n]
    simp only [map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub, hb, Finset.smul_sum,
      smul_comm (bN.repr n _ : ℤ) (ℓ : ℤ)]

private noncomputable def congruenceQuotHom (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (ℓ : ℕ) :
    D.arithGroup →* Matrix.GeneralLinearGroup (Fin d) (ZMod ℓ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod ℓ))).comp
    ((basisConjGL bN).comp D.arithGroup.subtype)

private lemma ker_congruenceQuotHom (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (ℓ : ℕ) :
    (congruenceQuotHom D bN ℓ).ker = (D.principalCongruence ℓ).subgroupOf D.arithGroup := by
  ext ⟨γ, hγ⟩; simp only [MonoidHom.mem_ker, congruenceQuotHom, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Subgroup.mem_subgroupOf, mem_principalCongruence_iff_mem_zmod D bN ℓ hγ,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def]

theorem normal_principalCongruence_subgroupOf (D : RationalCuspCone N V) (ℓ : ℕ) :
    ((D.principalCongruence ℓ).subgroupOf D.arithGroup).Normal :=
  let _ := D.isIntegralLattice.free; let _ := D.isIntegralLattice.finite
  ker_congruenceQuotHom D (Module.finBasis ℤ N) ℓ ▸ (congruenceQuotHom _ _ ℓ).normal_ker

theorem finiteIndex_principalCongruence (D : RationalCuspCone N V) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ((D.principalCongruence ℓ).subgroupOf D.arithGroup).FiniteIndex :=
  let _ := D.isIntegralLattice.free; let _ := D.isIntegralLattice.finite
  let _ : NeZero ℓ := ⟨hℓ.ne'⟩
  ker_congruenceQuotHom D (Module.finBasis ℤ N) ℓ ▸ Subgroup.finiteIndex_ker _
end RationalCuspCone
/-- Boundary-component poset assigning each `F : ℬ` its `RationalCuspCone` and functorial
lattice face embeddings partitioning `C^*(F) \ {0}` by `{C(F') | F' ≤ F}`. -/
structure CuspBoundaryPoset (ℬ : Type w) [PartialOrder ℬ] where
  /-- Integral cusp lattice attached to `F : ℬ`. -/
  lattice : ℬ → Type u
  [addCommGroup : ∀ F : ℬ, AddCommGroup (lattice F)]
  /-- Real ambient inner product space attached to `F : ℬ`. -/
  space : ℬ → Type v
  [normedAddCommGroup : ∀ F : ℬ, NormedAddCommGroup (space F)]
  [innerProductSpace : ∀ F : ℬ, InnerProductSpace ℝ (space F)]
  /-- Rational cusp cone attached to `F : ℬ`. -/
  datum : ∀ F : ℬ, RationalCuspCone (lattice F) (space F)
  /-- Functorial face lattice embedding for `F₁ ≤ F₂`. -/
  faceEmbed : ∀ {F₁ F₂ : ℬ}, F₁ ≤ F₂ → (lattice F₁ →+ lattice F₂)
  faceEmbed_injective : ∀ {F₁ F₂ : ℬ} (h : F₁ ≤ F₂), Function.Injective (faceEmbed h)
  faceEmbed_refl : ∀ (F : ℬ), faceEmbed (le_refl F) = AddMonoidHom.id (lattice F)
  faceEmbed_trans : ∀ {F₁ F₂ F₃ : ℬ} (h₁₂ : F₁ ≤ F₂) (h₂₃ : F₂ ≤ F₃),
    faceEmbed (h₁₂.trans h₂₃) = (faceEmbed h₂₃).comp (faceEmbed h₁₂)
  faceEmbed_real_isFaceOf : ∀ {F₁ F₂ : ℬ} (h : F₁ ≤ F₂),
    ((datum F₁).rationalClosure.map
      ((datum F₁).isIntegralLattice.extend (datum F₂).latticeMap (faceEmbed h))).IsFaceOf
      (datum F₂).rationalClosure
  cusp_partition : ∀ (F : ℬ) {x : space F}, x ∈ (datum F).rationalClosure → x ≠ 0 →
    ∃! F' : {F' : ℬ // F' ≤ F}, x ∈ (datum F').cone.map
      ((datum F').isIntegralLattice.extend (datum F).latticeMap (faceEmbed F'.2))
namespace CuspBoundaryPoset
attribute [instance] addCommGroup normedAddCommGroup innerProductSpace
variable {ℬ : Type w} [PartialOrder ℬ] (S : CuspBoundaryPoset ℬ)
/-- Real-linear embedding `V(F₁) →ₗ[ℝ] V(F₂)` induced by `S.faceEmbed h` for `F₁ ≤ F₂`. -/
noncomputable def realFaceEmbed {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) : S.space F₁ →ₗ[ℝ] S.space F₂ :=
  (S.datum F₁).isIntegralLattice.extend (S.datum F₂).latticeMap (S.faceEmbed h)

@[simp] theorem realFaceEmbed_apply {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) (n : S.lattice F₁) :
    S.realFaceEmbed h ((S.datum F₁).latticeMap n) = (S.datum F₂).latticeMap (S.faceEmbed h n) :=
  (S.datum F₁).isIntegralLattice.extend_apply (S.datum F₂).latticeMap (S.faceEmbed h) n

theorem realFaceEmbed_refl (F : ℬ) : S.realFaceEmbed (le_refl F) = LinearMap.id := by
  rw [realFaceEmbed, S.faceEmbed_refl, (S.datum F).isIntegralLattice.extend_id]

theorem realFaceEmbed_trans {F₁ F₂ F₃ : ℬ} (h₁₂ : F₁ ≤ F₂) (h₂₃ : F₂ ≤ F₃) :
    S.realFaceEmbed (h₁₂.trans h₂₃) = (S.realFaceEmbed h₂₃).comp (S.realFaceEmbed h₁₂) := by
  rw [realFaceEmbed, S.faceEmbed_trans]; exact ((S.datum F₁).isIntegralLattice.extend_comp
    (S.datum F₂).isIntegralLattice (S.faceEmbed h₁₂) (S.faceEmbed h₂₃)).symm

theorem realFaceEmbed_injective {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) :
    Function.Injective (S.realFaceEmbed h) := by
  let h₁ := (S.datum F₁).isIntegralLattice; let h₂ := (S.datum F₂).isIntegralLattice
  let _ := h₁.free; let _ := h₁.finite
  let b₁ := Module.finBasis ℤ (S.lattice F₁); let b₁V := h₁.isBaseChange.basis b₁
  have hliR : LinearIndependent ℝ ((S.datum F₂).latticeMap ∘ (S.faceEmbed h ∘ b₁)) :=
    (TauCeti.Toric.linearIndependent_comp_iff_of_liftBaseChange_injective
      h₂.isBaseChange.liftBaseChange_injective).2 <| b₁.linearIndependent.map'
      (S.faceEmbed h).toIntLinearMap (LinearMap.ker_eq_bot.2 (S.faceEmbed_injective h))
  rw [injective_iff_map_eq_zero]; intro x hx
  have hsum : ∑ j, (b₁V.repr x j) • (S.datum F₂).latticeMap (S.faceEmbed h (b₁ j)) = 0 := by
    rw [← hx]; conv_rhs => rw [← b₁V.sum_repr x]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, show b₁V j = (S.datum F₁).latticeMap (b₁ j) by
        simpa [b₁V] using h₁.isBaseChange.basis_apply b₁ j, S.realFaceEmbed_apply]
  have hz := (linearIndependent_iff'.1 hliR) Finset.univ (fun j ↦ b₁V.repr x j) hsum
  rw [← b₁V.sum_repr x]; exact Finset.sum_eq_zero fun j hj ↦ by rw [hz j hj, zero_smul]

theorem map_rationalClosure_isFaceOf {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) :
    ((S.datum F₁).rationalClosure.map (S.realFaceEmbed h)).IsFaceOf
      (S.datum F₂).rationalClosure := S.faceEmbed_real_isFaceOf h
end CuspBoundaryPoset
end CuspDataAndPosets

/-! ### 3. Γ-admissible polyhedral fans, congruence neatness, and boundary compatibility -/

section AdmissibleCuspFans
variable {N : Type u} {V : Type v} [AddCommGroup N]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Predicate characterizing a `Γ`-admissible rational polyhedral cone decomposition `cones` of
the rational closure `D.rationalClosure` for a subgroup `Γ ≤ D.arithGroup`. -/
structure IsAdmissibleCuspFan (D : RationalCuspCone N V) (Γ : Subgroup (N ≃ₗ[ℤ] N))
    (cones : Set (PointedCone ℝ V)) : Prop where
  isToricCone : ∀ ⦃σ : PointedCone ℝ V⦄, σ ∈ cones → TauCeti.Toric.IsToricCone D.latticeMap σ
  mem_of_isFaceOf : ∀ ⦃σ τ : PointedCone ℝ V⦄, σ ∈ cones → τ.IsFaceOf σ → τ ∈ cones
  inf_isFaceOf : ∀ ⦃σ τ : PointedCone ℝ V⦄, σ ∈ cones → τ ∈ cones → (σ ⊓ τ).IsFaceOf σ
  cover_eq : (⋃ σ ∈ cones, (σ : Set V)) = (D.rationalClosure : Set V)
  act_mem : ∀ ⦃γ : N ≃ₗ[ℤ] N⦄, γ ∈ Γ → ∀ ⦃σ : PointedCone ℝ V⦄, σ ∈ cones →
    σ.map (D.realAction γ : V →ₗ[ℝ] V) ∈ cones
  finite_orbits : ∃ S : Set (PointedCone ℝ V), S.Finite ∧ S ⊆ cones ∧
    ∀ σ ∈ cones, ∃ γ ∈ Γ, ∃ τ ∈ S, σ = τ.map (D.realAction γ : V →ₗ[ℝ] V)

/-- A bundled `Γ`-admissible rational polyhedral fan on a `RationalCuspCone`. -/
structure AdmissibleCuspFan (D : RationalCuspCone N V) (Γ : Subgroup (N ≃ₗ[ℤ] N)) where
  /-- Set of toric cones in the admissible fan. -/
  cones : Set (PointedCone ℝ V)
  isAdmissible : IsAdmissibleCuspFan D Γ cones

namespace AdmissibleCuspFan
variable {D : RationalCuspCone N V} {Γ : Subgroup (N ≃ₗ[ℤ] N)}

@[ext] theorem ext {fan₁ fan₂ : AdmissibleCuspFan D Γ} (h : fan₁.cones = fan₂.cones) :
    fan₁ = fan₂ := by cases fan₁; cases fan₂; simp only [mk.injEq]; exact h

theorem isToricCone (fan : AdmissibleCuspFan D Γ) {σ : PointedCone ℝ V} (hσ : σ ∈ fan.cones) :
    TauCeti.Toric.IsToricCone D.latticeMap σ := fan.isAdmissible.isToricCone hσ

theorem mem_of_isFaceOf (fan : AdmissibleCuspFan D Γ) {σ τ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) (hτ : τ.IsFaceOf σ) : τ ∈ fan.cones :=
  fan.isAdmissible.mem_of_isFaceOf hσ hτ

theorem inf_isFaceOf (fan : AdmissibleCuspFan D Γ) {σ τ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) (hτ : τ ∈ fan.cones) : (σ ⊓ τ).IsFaceOf σ :=
  fan.isAdmissible.inf_isFaceOf hσ hτ

theorem inf_mem (fan : AdmissibleCuspFan D Γ) {σ τ : PointedCone ℝ V} (hσ : σ ∈ fan.cones)
    (hτ : τ ∈ fan.cones) : σ ⊓ τ ∈ fan.cones := fan.mem_of_isFaceOf hσ (fan.inf_isFaceOf hσ hτ)

theorem cover_eq (fan : AdmissibleCuspFan D Γ) :
    (⋃ σ ∈ fan.cones, (σ : Set V)) = (D.rationalClosure : Set V) := fan.isAdmissible.cover_eq

theorem act_mem (fan : AdmissibleCuspFan D Γ) {γ : N ≃ₗ[ℤ] N} (hγ : γ ∈ Γ) {σ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) : σ.map (D.realAction γ : V →ₗ[ℝ] V) ∈ fan.cones :=
  fan.isAdmissible.act_mem hγ hσ

theorem cone_le_rationalClosure (fan : AdmissibleCuspFan D Γ) {σ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) : σ ≤ D.rationalClosure := fun _ hx ↦ by
  rw [← SetLike.mem_coe, ← fan.cover_eq]; exact Set.mem_biUnion hσ hx

theorem bot_mem (fan : AdmissibleCuspFan D Γ) : (⊥ : PointedCone ℝ V) ∈ fan.cones :=
  let ⟨_, hσ, _⟩ := Set.mem_iUnion₂.1 (fan.cover_eq ▸ SetLike.mem_coe.2 (zero_mem _))
  fan.mem_of_isFaceOf hσ (fan.isToricCone hσ).salient.bot_isFaceOf

theorem cone_eq_dual_finset (fan : AdmissibleCuspFan D Γ) {σ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) : ∃ S : Finset (Module.Dual ℝ V), ∀ x : V, x ∈ σ ↔ ∀ f ∈ S, 0 ≤ f x := by
  have _ := D.isIntegralLattice.finiteDimensional
  obtain ⟨K, ⟨S, hSK⟩, hK⟩ := ((fan.isToricCone hσ).fg.cone_dualFG).exists_fg_dual
  exact ⟨S, fun x ↦ by change x ∈ (σ : Set V) ↔ _; rw [← hK, ← hSK, PointedCone.dual_hull]; rfl⟩

theorem face_exists_supporting_functional (fan : AdmissibleCuspFan D Γ) {σ τ : PointedCone ℝ V}
    (hσ : σ ∈ fan.cones) (hτ : τ.IsFaceOf σ) :
    ∃ f : Module.Dual ℝ V, (∀ x ∈ σ, 0 ≤ f x) ∧ ∀ x ∈ σ, f x = 0 ↔ x ∈ τ :=
  have _ := D.isIntegralLattice.finiteDimensional
  hτ.exists_nonneg_linear_zero_iff (fan.isToricCone hσ).fg

theorem latticeCharacter_eq_zero_of_mem_cone (fan : AdmissibleCuspFan D Γ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ fan.cones) (m : N →+ ℤ)
    (hm : ∀ n : N, D.latticeMap n ∈ σ → m n = 0) {y : V} (hy : y ∈ σ) :
    D.isIntegralLattice.realCharacter m y = 0 := by
  obtain ⟨s, hs⟩ := TauCeti.Toric.isLatticeRational_iff.1 (fan.isToricCone hσ).rational
  rw [hs] at hy; refine Submodule.span_induction (fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ by
    rw [D.isIntegralLattice.realCharacter_apply,
      hm v (hs ▸ PointedCone.subset_hull ⟨v, hv, rfl⟩), Int.cast_zero])
    (by simp) (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb]) (fun a _ _ ha ↦ by simp [ha]) hy

theorem primitiveGenerator_realAction (fan : AdmissibleCuspFan D Γ) {γ : N ≃ₗ[ℤ] N}
    (hγ : γ ∈ Γ) {σ : PointedCone ℝ V} (hσ : σ ∈ fan.cones) (ρ : TauCeti.Toric.ToricRay σ) :
    γ (TauCeti.Toric.primitiveGenerator D.isIntegralLattice (fan.isToricCone hσ) ρ) =
      TauCeti.Toric.primitiveGenerator D.isIntegralLattice
        (fan.isToricCone (fan.act_mem hγ hσ)) (ρ.map (D.realAction γ)) :=
  TauCeti.Toric.primitiveGenerator_map_equiv (f := γ.toAddEquiv) (e := D.realAction γ)
    (fun n ↦ D.realAction_apply_lattice γ n) D.isIntegralLattice (fan.isToricCone hσ) ρ

/-- Finite `TauCeti.Toric.Fan` generated by any finite subset `S ⊆ fan.cones`. -/
noncomputable def toFiniteFan (fan : AdmissibleCuspFan D Γ) (S : Set (PointedCone ℝ V))
    (hS : S.Finite) (hSsub : S ⊆ fan.cones) : TauCeti.Toric.Fan D.latticeMap :=
  TauCeti.Toric.Fan.ofCones D.isIntegralLattice S hS (fun _ h ↦ fan.isToricCone (hSsub h))
    (fun _ _ h₁ h₂ ↦ fan.inf_isFaceOf (hSsub h₁) (hSsub h₂))

theorem toFiniteFan_cones_subset (fan : AdmissibleCuspFan D Γ) (S : Set (PointedCone ℝ V))
    (hS : S.Finite) (hSsub : S ⊆ fan.cones) : (fan.toFiniteFan S hS hSsub).cones ⊆ fan.cones :=
  fun _ hτ ↦ let ⟨_, hσ, hface⟩ := (TauCeti.Toric.Fan.mem_ofCones_cones ..).1 hτ
  fan.mem_of_isFaceOf (hSsub hσ) hface
end AdmissibleCuspFan

theorem IsAdmissibleCuspFan.mono_finiteIndex {D : RationalCuspCone N V}
    {Γ' Γ : Subgroup (N ≃ₗ[ℤ] N)} (hΓ : Γ' ≤ Γ) [hfin : (Γ'.subgroupOf Γ).FiniteIndex]
    {cones : Set (PointedCone ℝ V)} (hfan : IsAdmissibleCuspFan D Γ cones) :
    IsAdmissibleCuspFan D Γ' cones := by
  refine ⟨hfan.isToricCone, hfan.mem_of_isFaceOf, hfan.inf_isFaceOf, hfan.cover_eq,
    fun _ hγ _ hσ ↦ hfan.act_mem (hΓ hγ) hσ, ?_⟩
  obtain ⟨S, hSfin, hSsub, hSorb⟩ := hfan.finite_orbits; let H := Γ'.subgroupOf Γ
  have _ : Finite (Γ ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.1 hfin
  let R := Set.range (fun q : Γ ⧸ H ↦ (q.out : N ≃ₗ[ℤ] N)⁻¹)
  refine ⟨(fun p : PointedCone ℝ V × (N ≃ₗ[ℤ] N) ↦
      p.1.map (D.realAction p.2 : V →ₗ[ℝ] V)) '' (S ×ˢ R),
    (hSfin.prod (Set.finite_range _)).image _,
    by rintro _ ⟨⟨τ, δ⟩, ⟨hτ, ⟨q, rfl⟩⟩, rfl⟩; exact hfan.act_mem (Γ.inv_mem q.out.2) (hSsub hτ),
    fun σ hσ ↦ ?_⟩
  obtain ⟨γ, hγ, τ, hτ, rfl⟩ := hSorb σ hσ
  let q : Γ ⧸ H := QuotientGroup.mk (s := H) ⟨γ⁻¹, Γ.inv_mem hγ⟩
  have hmem : (⟨γ⁻¹, Γ.inv_mem hγ⟩ : Γ)⁻¹ * q.out ∈ H :=
    (QuotientGroup.eq).1 (Quotient.out_eq q).symm
  let δ : N ≃ₗ[ℤ] N := (q.out : N ≃ₗ[ℤ] N)⁻¹
  refine ⟨γ * (q.out : N ≃ₗ[ℤ] N), by simpa [H, Subgroup.mem_subgroupOf] using hmem,
    τ.map (D.realAction δ : V →ₗ[ℝ] V), ⟨⟨τ, δ⟩, ⟨hτ, ⟨q, rfl⟩⟩, rfl⟩, ?_⟩
  rw [PointedCone.map_map]; congr 1; ext x
  simpa [δ] using LinearEquiv.congr_fun (D.realAction_mul (γ * (q.out : N ≃ₗ[ℤ] N)) δ) x

/-- Restricting a `Γ`-admissible fan to a finite-index subgroup `Γ' ≤ Γ`. -/
def AdmissibleCuspFan.restrictFiniteIndex {D : RationalCuspCone N V}
    {Γ' Γ : Subgroup (N ≃ₗ[ℤ] N)} (hΓ : Γ' ≤ Γ) [(Γ'.subgroupOf Γ).FiniteIndex]
    (fan : AdmissibleCuspFan D Γ) : AdmissibleCuspFan D Γ' :=
  ⟨fan.cones, fan.isAdmissible.mono_finiteIndex hΓ⟩

/-- Every `D.arithGroup`-admissible fan restricts to `D.principalCongruence ℓ` for `0 < ℓ`. -/
def AdmissibleCuspFan.restrictPrincipalCongruence {D : RationalCuspCone N V}
    (fan : AdmissibleCuspFan D D.arithGroup) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    AdmissibleCuspFan D (D.principalCongruence ℓ) :=
  have _ := D.finiteIndex_principalCongruence hℓ
  fan.restrictFiniteIndex (D.principalCongruence_le ℓ)

/-- For level `ℓ ≥ 3`, `D.principalCongruence ℓ` embeds into a Borel-neat congruence subgroup
of `GL_d(ℤ)` and is therefore torsion-free. -/
theorem principalCongruence_isTorsionFree (D : RationalCuspCone N V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree (D.principalCongruence ℓ) := by
  let _ := D.isIntegralLattice.free; let _ := D.isIntegralLattice.finite
  let bN := Module.finBasis ℤ N
  have hneat := (Matrix.GeneralLinearGroup.isBorelNeat_principalCongruenceSubgroupZMod
    (I := Fin (Module.finrank ℤ N)) hℓ).mono (show (D.principalCongruence ℓ).map
      (RationalCuspCone.basisConjGL bN) ≤ _ by
        rintro _ ⟨γ, hγ, rfl⟩
        exact (RationalCuspCone.mem_principalCongruence_iff_mem_zmod D bN ℓ hγ.1).1 hγ)
  have _ := hneat.isMulTorsionFree
  exact Function.Injective.isMulTorsionFree (MonoidHom.codRestrict
    ((RationalCuspCone.basisConjGL bN).comp (D.principalCongruence ℓ).subtype)
    ((D.principalCongruence ℓ).map (RationalCuspCone.basisConjGL bN)) fun x ↦ ⟨x.1, x.2, rfl⟩)
    fun _ _ h ↦ Subtype.ext (RationalCuspCone.basisConjGL_injective bN (congrArg Subtype.val h))

/-- Compatible family of admissible fans `{fan F}_{F ∈ ℬ}` over a `CuspBoundaryPoset ℬ`. -/
structure CompatibleCuspFanFamily {ℬ : Type w} [PartialOrder ℬ] (S : CuspBoundaryPoset ℬ)
    (Γ : ∀ F : ℬ, Subgroup (S.lattice F ≃ₗ[ℤ] S.lattice F)) where
  /-- Admissible fan assigned to cusp `F : ℬ`. -/
  fan : ∀ F : ℬ, AdmissibleCuspFan (S.datum F) (Γ F)
  map_mem_cones : ∀ {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) {σ : PointedCone ℝ (S.space F₁)},
    σ ∈ (fan F₁).cones → σ.map (S.realFaceEmbed h) ∈ (fan F₂).cones
  cones_on_face : ∀ {F₁ F₂ : ℬ} (h : F₁ ≤ F₂) {τ : PointedCone ℝ (S.space F₂)},
    τ ∈ (fan F₂).cones → τ ≤ (S.datum F₁).rationalClosure.map (S.realFaceEmbed h) →
    ∃ σ ∈ (fan F₁).cones, τ = σ.map (S.realFaceEmbed h)

theorem CompatibleCuspFanFamily.inter_face_mem_image {ℬ : Type w} [PartialOrder ℬ]
    {S : CuspBoundaryPoset ℬ} {Γ : ∀ F : ℬ, Subgroup (S.lattice F ≃ₗ[ℤ] S.lattice F)}
    (ℱ : CompatibleCuspFanFamily S Γ) {F₁ F₂ : ℬ} (h : F₁ ≤ F₂)
    {τ : PointedCone ℝ (S.space F₂)} (hτ : τ ∈ (ℱ.fan F₂).cones) :
    ∃! σ : {σ : PointedCone ℝ (S.space F₁) // σ ∈ (ℱ.fan F₁).cones},
      τ ⊓ (S.datum F₁).rationalClosure.map (S.realFaceEmbed h) =
        σ.1.map (S.realFaceEmbed h) := by
  obtain ⟨σ, hσ, hσeq⟩ := ℱ.cones_on_face h ((ℱ.fan F₂).mem_of_isFaceOf hτ
    ((S.map_rationalClosure_isFaceOf h).inf_of_le ((ℱ.fan F₂).cone_le_rationalClosure hτ)))
    inf_le_right
  have hsub {A B : PointedCone ℝ (S.space F₁)}
      (hAB : A.map (S.realFaceEmbed h) = B.map (S.realFaceEmbed h)) : A ≤ B := fun _ hx ↦
    let ⟨_, hy, hyx⟩ := PointedCone.mem_map.1 (hAB ▸ PointedCone.mem_map.2 ⟨_, hx, rfl⟩)
    (S.realFaceEmbed_injective h hyx) ▸ hy
  exact ⟨⟨σ, hσ⟩, hσeq, fun ⟨_, _⟩ hσ'eq ↦
    Subtype.ext (le_antisymm (hsub (hσ'eq.symm.trans hσeq)) (hsub (hσeq.symm.trans hσ'eq)))⟩
end AdmissibleCuspFans

/-! ### 4. Unimodular simplicial star-subdivision smoothness -/

section SmoothSubdivision
variable {N : Type u} {V : Type v} [AddCommGroup N]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Real pointed cone in `V` generated by the rays of `C : LatticeCone d m` via `bN`. -/
@[expose] noncomputable def latticeConeRealCone (D : RationalCuspCone N V) {d m : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (C : TauCeti.Toric.LatticeCone d m) : PointedCone ℝ V :=
  PointedCone.hull ℝ (Set.range fun r : Fin m ↦ D.latticeMap (bN.equivFun.symm (C.vec r)))

theorem latticeConeRealCone_def (D : RationalCuspCone N V) {d m : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (C : TauCeti.Toric.LatticeCone d m) :
    latticeConeRealCone D bN C = PointedCone.hull ℝ
      (Set.range fun r : Fin m ↦ D.latticeMap (bN.equivFun.symm (C.vec r))) := rfl

private noncomputable def realCoordEquiv (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) : (Fin d → ℝ) ≃ₗ[ℝ] V :=
  (D.isIntegralLattice.isBaseChange.basis bN).equivFun.symm

private lemma realCoordEquiv_intVec (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (v : Fin d → ℤ) :
    realCoordEquiv D bN (fun j ↦ (v j : ℝ)) = D.latticeMap (bN.equivFun.symm v) := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [realCoordEquiv, Module.Basis.equivFun_symm_apply,
    D.isIntegralLattice.isBaseChange.basis_apply bN, map_zsmul, Int.cast_smul_eq_zsmul]; rfl

section
open TauCeti.Toric

theorem linearIndependent_latticeConeRealCone_gens (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) {C : LatticeCone d d} (hC : C.IsNondegenerate) :
    LinearIndependent ℝ (fun r : Fin d ↦ D.latticeMap (bN.equivFun.symm (C.vec r))) := by
  have hdet : (C.ratMatrix.map (Rat.castHom ℝ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, LatticeCone.det_ratMatrix]
    exact Rat.cast_ne_zero.2 (Int.cast_ne_zero.2 hC)
  exact (show (fun r : Fin d ↦ D.latticeMap (bN.equivFun.symm (C.vec r))) =
      realCoordEquiv D bN ∘ (C.ratMatrix.map (Rat.castHom ℝ)).col from funext fun r ↦ by
    rw [Function.comp_apply, show (C.ratMatrix.map (Rat.castHom ℝ)).col r =
      fun j ↦ (C.vec r j : ℝ) from funext fun j ↦ by
        simp [Matrix.col_apply, LatticeCone.ratMatrix_apply], realCoordEquiv_intVec]) ▸
    (Matrix.linearIndependent_cols_of_det_ne_zero hdet).map'
      (realCoordEquiv D bN).toLinearMap (LinearEquiv.ker _)

theorem isToricCone_latticeConeRealCone (D : RationalCuspCone N V) {d m : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) (C : LatticeCone d m)
    (hsal : ((latticeConeRealCone D bN C : PointedCone ℝ V) : ConvexCone ℝ V).Salient) :
    IsToricCone D.latticeMap (latticeConeRealCone D bN C) := by
  classical
  let S := Finset.univ.image fun r : Fin m ↦ bN.equivFun.symm (C.vec r)
  refine ⟨?_, hsal⟩; rw [latticeConeRealCone_def, show Set.range (fun r : Fin m ↦
    D.latticeMap (bN.equivFun.symm (C.vec r))) = D.latticeMap '' (S : Set N) by ext x; simp [S]]
  exact isLatticeRational_hull_image D.latticeMap S

theorem isToricCone_latticeConeRealCone_of_isNondegenerate (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) {C : LatticeCone d d} (hC : C.IsNondegenerate) :
    IsToricCone D.latticeMap (latticeConeRealCone D bN C) :=
  isToricCone_latticeConeRealCone D bN C
    (PointedCone.salient_hull_range (linearIndependent_latticeConeRealCone_gens D bN hC))

/-- A nonsingular `LatticeCone d d` (`|det| = 1`) induces a `ℤ`-basis of `N` whose real image
generates `latticeConeRealCone D bN C`, giving a smooth toric cone of multiplicity `1`. -/
theorem basis_of_isNonsingular (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) {C : LatticeCone d d} (hC : C.IsNonsingular) :
    ∃ b' : Module.Basis (Fin d) ℤ N, (∀ r : Fin d, b' r = bN.equivFun.symm (C.vec r)) ∧
      latticeConeRealCone D bN C = PointedCone.hull ℝ (Set.range (D.latticeMap ∘ b')) := by
  have hunit : IsUnit C.generatorMatrix.det :=
    LatticeCone.det_def C ▸ Int.isUnit_iff_abs_eq.2 ((LatticeCone.isNonsingular_iff C).1 hC)
  let b' := bN.map (Matrix.toLinearEquiv bN C.generatorMatrix hunit)
  have hb' (r : Fin d) : b' r = bN.equivFun.symm (C.vec r) := by
    change (Matrix.toLinearEquiv bN C.generatorMatrix hunit) (bN r) = _
    rw [Matrix.toLinearEquiv_apply, Matrix.toLin_self, Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LatticeCone.generatorMatrix_apply]
  exact ⟨b', hb', by rw [latticeConeRealCone_def]; congr 1; ext x; simp [hb']⟩

theorem latticeConeRealCone_le_of_nonneg_dualCoordRat (D : RationalCuspCone N V) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) {C C' : LatticeCone d d}
    (hC : C.IsNondegenerate) (hnn : ∀ r j : Fin d, 0 ≤ C.dualCoordRat (C'.vec r) j) :
    latticeConeRealCone D bN C' ≤ latticeConeRealCone D bN C := by
  rw [latticeConeRealCone_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩; dsimp only
  have hsum : (fun x : Fin d ↦ (C'.vec r x : ℝ)) =
      ∑ j : Fin d, (C.dualCoordRat (C'.vec r) j : ℝ) • (fun x : Fin d ↦ (C.vec j x : ℝ)) :=
    funext fun x ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrArg (Rat.cast : ℚ → ℝ) (LatticeCone.sum_dualCoordRat_smul_vec hC (C'.vec r) x)).symm
  rw [show D.latticeMap (bN.equivFun.symm (C'.vec r)) = ∑ j : Fin d,
      (C.dualCoordRat (C'.vec r) j : ℝ) • D.latticeMap (bN.equivFun.symm (C.vec j)) from by
    rw [← realCoordEquiv_intVec D bN, hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, realCoordEquiv_intVec]]
  exact Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _
    (Rat.cast_nonneg.2 (hnn r j)) (PointedCone.subset_hull ⟨j, rfl⟩)

/-- Every nondegenerate simplicial lattice cone in an admissible fan admits a finite unimodular
simplicial subdivision preserving cone inclusion, smoothness, orientation sign, and cocycles. -/
theorem admissibleArithmeticFan_smoothSubdivision_cone (D : RationalCuspCone N V)
    {Γ : Subgroup (N ≃ₗ[ℤ] N)} (fan : AdmissibleCuspFan D Γ) {d : ℕ}
    (bN : Module.Basis (Fin d) ℤ N) {C : LatticeCone d d} (hC : C.IsNondegenerate)
    (hmem : latticeConeRealCone D bN C ∈ fan.cones) :
    ∃ cones : List (LatticeCone d d),
      (∀ C' ∈ cones, C'.det = C.orientationSign ∧ C'.IsNonsingular ∧
        C'.orientationSign = C.orientationSign) ∧
      (∀ C' ∈ cones, IsToricCone D.latticeMap (latticeConeRealCone D bN C') ∧
        ∃ b' : Module.Basis (Fin d) ℤ N,
          latticeConeRealCone D bN C' = PointedCone.hull ℝ (Set.range (D.latticeMap ∘ b'))) ∧
      (∀ C' ∈ cones, latticeConeRealCone D bN C' ≤ latticeConeRealCone D bN C ∧
        (latticeConeRealCone D bN C' : Set V) ⊆ D.rationalClosure) ∧
      Finsupp.single C (1 : ℤ) - (cones.map fun C' ↦ Finsupp.single C' (1 : ℤ)).sum ∈
        coneCocycleRelSubgroup d ∧ ∀ {M : Type*} [AddCommGroup M] (F : LatticeCone d d → M),
        IsAlternatingConeCocycle F → F C = (cones.map F).sum := by
  obtain ⟨cones, hdet, hnn, hch⟩ := exists_unimodular_subdivision hC
  have hsign : C.orientationSign = 1 ∨ C.orientationSign = -1 := by
    rw [LatticeCone.orientationSign_def]; rcases lt_or_gt_of_ne hC with h | h <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have hns : ∀ C' ∈ cones, C'.IsNonsingular ∧ C'.orientationSign = C.orientationSign :=
    fun C' hC' ↦ by
      rw [LatticeCone.isNonsingular_iff, LatticeCone.orientationSign_def, hdet C' hC']
      rcases hsign with hs | hs <;> simp [hs]
  refine ⟨cones, fun C' hC' ↦ ⟨hdet C' hC', hns C' hC'⟩,
    fun C' hC' ↦ ?_, fun C' hC' ↦
      let hle := latticeConeRealCone_le_of_nonneg_dualCoordRat D bN hC (hnn C' hC')
      ⟨hle, hle.trans (fan.cone_le_rationalClosure hmem)⟩,
    hch, fun {M} _ F hF ↦ hF.eq_sum_of_sub_mem hch⟩
  obtain ⟨b', _, hb'cone⟩ := basis_of_isNonsingular D bN (hns C' hC').1
  have hreg := isRegularCone_hull_image_basis D.isIntegralLattice b' Set.univ
  rw [Set.image_univ, ← Set.range_comp] at hreg
  exact ⟨hb'cone ▸ hreg.toIsToricCone, b', hb'cone⟩

/-- Compatibility of `TauCeti.Toric.Fan.IsSubdivision` refinements with `D.rationalClosure` and
principal congruence admissibility. -/
theorem fanSubdivision_admissible_congruence_compat (D : RationalCuspCone N V)
    (fan : AdmissibleCuspFan D D.arithGroup) {Φ' Φ : Fan D.latticeMap}
    (hsub : Φ'.IsSubdivision Φ) (hΦ : Φ.support ⊆ (D.rationalClosure : Set V)) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : Φ'.support ⊆ (D.rationalClosure : Set V) ∧
      (∀ σ ∈ Φ'.cones, ∃ τ ∈ Φ.cones, σ ≤ τ ∧ IsToricCone D.latticeMap σ) ∧
      IsAdmissibleCuspFan D (D.principalCongruence ℓ) fan.cones :=
  ⟨hsub.support_eq ▸ hΦ, fun _ hσ ↦ let ⟨τ, hτ, hle⟩ := hsub.exists_cone_le hσ
    ⟨τ, hτ, hle, Φ'.isToricCone hσ⟩, (fan.restrictPrincipalCongruence hℓ).isAdmissible⟩
end
end SmoothSubdivision

/-! ### 5. Boundary-divisor incidence poset and minimal boundary closure -/

section BoundaryIncidence
variable {ℬ : Type w} [PartialOrder ℬ]
/-- Open cusp cone `C(F')` embedded into `S.space F` via `S.realFaceEmbed h` for `F' ≤ F`. -/
@[expose] noncomputable def embeddedCuspCone (S : CuspBoundaryPoset ℬ) {F' F : ℬ} (h : F' ≤ F) :
    ConvexCone ℝ (S.space F) := (S.datum F').cone.map (S.realFaceEmbed h)

/-- Rational polyhedral closure `C^*(F')` embedded into `S.space F` for `F' ≤ F`. -/
@[expose] noncomputable def embeddedRationalClosure (S : CuspBoundaryPoset ℬ) {F' F : ℬ}
    (h : F' ≤ F) : PointedCone ℝ (S.space F) :=
  (S.datum F').rationalClosure.map (S.realFaceEmbed h)

@[simp] theorem mem_embeddedCuspCone_iff (S : CuspBoundaryPoset ℬ) {F' F : ℬ} (h : F' ≤ F)
    (x : S.space F) :
    x ∈ embeddedCuspCone S h ↔ ∃ u ∈ (S.datum F').cone, S.realFaceEmbed h u = x := Iff.rfl

@[simp] theorem mem_embeddedRationalClosure_iff (S : CuspBoundaryPoset ℬ) {F' F : ℬ} (h : F' ≤ F)
    (x : S.space F) : x ∈ embeddedRationalClosure S h ↔
      ∃ u ∈ (S.datum F').rationalClosure, S.realFaceEmbed h u = x := PointedCone.mem_map

theorem embeddedCuspCone_subset_embeddedRationalClosure (S : CuspBoundaryPoset ℬ) {F' F : ℬ}
    (h : F' ≤ F) : (embeddedCuspCone S h : Set (S.space F)) ⊆ embeddedRationalClosure S h :=
  fun _ ⟨u, hu, hux⟩ ↦ ⟨u, (S.datum F').subset_rationalClosure hu, hux⟩

theorem embeddedRationalClosure_mono (S : CuspBoundaryPoset ℬ) {F₁ F₂ F : ℬ}
    (h₁₂ : F₁ ≤ F₂) (h₂ : F₂ ≤ F) :
    embeddedRationalClosure S (h₁₂.trans h₂) ≤ embeddedRationalClosure S h₂ := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨S.realFaceEmbed h₁₂ u, (S.map_rationalClosure_isFaceOf h₁₂).le ⟨u, hu, rfl⟩,
    (LinearMap.congr_fun (S.realFaceEmbed_trans h₁₂ h₂) u).symm⟩

theorem embeddedRationalClosure_subset_closure (S : CuspBoundaryPoset ℬ) {F' F : ℬ} (h : F' ≤ F) :
    (embeddedRationalClosure S h : Set (S.space F)) ⊆
      closure (embeddedCuspCone S h : Set (S.space F)) := by
  have _ := (S.datum F').isIntegralLattice.finiteDimensional
  have _ := (S.datum F).isIntegralLattice.finiteDimensional
  rintro _ ⟨u, hu, rfl⟩; exact image_closure_subset_closure_image
    (LinearMap.continuous_of_finiteDimensional _)
    ⟨u, (S.datum F').rationalClosure_subset_closure hu, rfl⟩
section
variable (S : CuspBoundaryPoset ℬ) {Γ : ∀ F : ℬ, Subgroup (S.lattice F ≃ₗ[ℤ] S.lattice F)}
  (ℱ : CompatibleCuspFanFamily S Γ)
theorem cone_le_embeddedRationalClosure_of_relInterior_mem {F' F : ℬ} (hF' : F' ≤ F)
    {σ : PointedCone ℝ (S.space F)} (hσ : σ ∈ (ℱ.fan F).cones)
    {x : S.space F} (hx : x ∈ coneRelInterior σ) (hxC : x ∈ embeddedCuspCone S hF') :
    σ ≤ embeddedRationalClosure S hF' := fun y hy ↦ by
  obtain ⟨t, ht, hsub⟩ := coneRelInterior_sub_smul_mem hx hy
  have hmem := ((S.map_rationalClosure_isFaceOf hF').add_mem_iff_mem
    ((ℱ.fan F).cone_le_rationalClosure hσ hsub)
    ((ℱ.fan F).cone_le_rationalClosure hσ (σ.smul_mem ht.le hy))).1
    (by simpa [sub_add_cancel] using embeddedCuspCone_subset_embeddedRationalClosure S hF' hxC)
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
    (embeddedRationalClosure S hF').smul_mem (inv_pos.2 ht).le hmem.2

theorem coneRelInterior_subset_embeddedCuspCone_of_mem {F' F : ℬ} (hF' : F' ≤ F)
    {σ : PointedCone ℝ (S.space F)} (hσ : σ ∈ (ℱ.fan F).cones)
    {x : S.space F} (hx : x ∈ coneRelInterior σ) (hxC : x ∈ embeddedCuspCone S hF') :
    coneRelInterior σ ⊆ embeddedCuspCone S hF' := by
  obtain ⟨σ₀, hσ₀, rfl⟩ := ℱ.cones_on_face hF' hσ
    (cone_le_embeddedRationalClosure_of_relInterior_mem S ℱ hF' hσ hx hxC)
  have _ := (S.datum F').isIntegralLattice.finiteDimensional
  have hinj := S.realFaceEmbed_injective hF'
  rw [coneRelInterior_map_injective (S.realFaceEmbed hF') hinj σ₀] at hx ⊢
  obtain ⟨x₀, hx₀, hx₀eq⟩ := hx; obtain ⟨u, hu, hu_eq⟩ := hxC
  rintro _ ⟨y₀, hy₀, rfl⟩
  obtain ⟨t, ht, hsub⟩ := coneRelInterior_sub_smul_mem hy₀ (coneRelInterior_subset σ₀ hx₀)
  exact ⟨y₀, sub_add_cancel y₀ (t • x₀) ▸ open_convexCone_closure_add_mem
    (S.datum F').isSelfAdjointOpen.isOpen ((S.datum F').rationalClosure_subset_closure
      ((ℱ.fan F').cone_le_rationalClosure hσ₀ hsub))
    ((S.datum F').cone.smul_mem ht ((hinj (hx₀eq.trans hu_eq.symm)) ▸ hu)), rfl⟩

theorem exists_unique_cuspStratum_of_cone {F : ℬ} {σ : PointedCone ℝ (S.space F)}
    (hσ : σ ∈ (ℱ.fan F).cones) (hne : σ ≠ ⊥) :
    ∃! F' : {F' : ℬ // F' ≤ F}, coneRelInterior σ ⊆ embeddedCuspCone S F'.2 := by
  have _ := (S.datum F).isIntegralLattice.finiteDimensional
  obtain ⟨x, hx⟩ := nonempty_coneRelInterior σ
  obtain ⟨F', hF'x, hF'uniq⟩ := S.cusp_partition F ((ℱ.fan F).cone_le_rationalClosure hσ
    (coneRelInterior_subset σ hx)) fun h0 ↦ zero_notMem_coneRelInterior_of_ne_bot
      ((ℱ.fan F).isToricCone hσ).salient hne (h0 ▸ hx)
  exact ⟨F', coneRelInterior_subset_embeddedCuspCone_of_mem S ℱ F'.2 hσ hx hF'x,
    fun G hG ↦ hF'uniq G (hG hx)⟩

/-- Nonzero cones of `ℱ.fan F` ordered by face inclusion (`τ ≤ σ ↔ τ.cone.IsFaceOf σ.cone`). -/
structure ToroidalBoundaryStratum (F : ℬ) where
  /-- Underlying nonzero toric cone in the fan at `F`. -/
  cone : PointedCone ℝ (S.space F)
  mem_cones : cone ∈ (ℱ.fan F).cones
  ne_bot : cone ≠ ⊥

@[ext] theorem ToroidalBoundaryStratum.ext (F : ℬ) {τ σ : ToroidalBoundaryStratum S ℱ F}
    (h : τ.cone = σ.cone) : τ = σ := by cases τ; cases σ; congr

instance instPartialOrderToroidalBoundaryStratum (F : ℬ) :
    PartialOrder (ToroidalBoundaryStratum S ℱ F) where
  le τ σ := τ.cone ≤ σ.cone; le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ToroidalBoundaryStratum.ext S ℱ F (le_antisymm h₁ h₂)

theorem toroidalBoundaryStratum_le_iff_isFaceOf (F : ℬ)
    (τ σ : ToroidalBoundaryStratum S ℱ F) : τ ≤ σ ↔ τ.cone.IsFaceOf σ.cone :=
  ⟨fun h ↦ by simpa [inf_eq_right.2 (show τ.cone ≤ σ.cone from h)] using
    (ℱ.fan F).inf_isFaceOf σ.mem_cones τ.mem_cones, fun h ↦ h.le⟩

/-- Unique Baily–Borel boundary stratum `F' ≤ F` whose cusp cone contains `coneRelInterior σ`. -/
noncomputable def strataMap (F : ℬ) (σ : ToroidalBoundaryStratum S ℱ F) : {F' : ℬ // F' ≤ F} :=
  Classical.choose (exists_unique_cuspStratum_of_cone S ℱ σ.mem_cones σ.ne_bot).exists

theorem strataMap_subset_embeddedCuspCone (F : ℬ) (σ : ToroidalBoundaryStratum S ℱ F) :
    coneRelInterior σ.cone ⊆ embeddedCuspCone S (strataMap S ℱ F σ).2 :=
  Classical.choose_spec (exists_unique_cuspStratum_of_cone S ℱ σ.mem_cones σ.ne_bot).exists

theorem strataMap_eq_iff (F : ℬ) (σ : ToroidalBoundaryStratum S ℱ F) (F' : {F' : ℬ // F' ≤ F}) :
    strataMap S ℱ F σ = F' ↔ coneRelInterior σ.cone ⊆ embeddedCuspCone S F'.2 :=
  ⟨fun h ↦ h ▸ strataMap_subset_embeddedCuspCone S ℱ F σ, fun h ↦
    (exists_unique_cuspStratum_of_cone S ℱ σ.mem_cones σ.ne_bot).unique
      (strataMap_subset_embeddedCuspCone S ℱ F σ) h⟩

theorem strataMap_mono (F : ℬ) {τ σ : ToroidalBoundaryStratum S ℱ F} (hle : τ ≤ σ) :
    (strataMap S ℱ F τ).1 ≤ (strataMap S ℱ F σ).1 := by
  have _ := (S.datum F).isIntegralLattice.finiteDimensional
  obtain ⟨x, hx⟩ := nonempty_coneRelInterior τ.cone
  obtain ⟨x₂, hx₂⟩ := nonempty_coneRelInterior σ.cone
  obtain ⟨u, hu, hux⟩ := (show τ.cone ≤ σ.cone from hle).trans
    (cone_le_embeddedRationalClosure_of_relInterior_mem S ℱ (strataMap S ℱ F σ).2 σ.mem_cones
      hx₂ (strataMap_subset_embeddedCuspCone S ℱ F σ hx₂)) (coneRelInterior_subset τ.cone hx)
  obtain ⟨F'', ⟨w, hw, hwu⟩, _⟩ := S.cusp_partition (strataMap S ℱ F σ).1 hu fun h0 ↦
    zero_notMem_coneRelInterior_of_ne_bot ((ℱ.fan F).isToricCone τ.mem_cones).salient τ.ne_bot
      ((by rw [← hux, h0, map_zero] : x = 0) ▸ hx)
  have hτeq := (strataMap_eq_iff S ℱ F τ ⟨F''.1, F''.2.trans (strataMap S ℱ F σ).2⟩).2
    (coneRelInterior_subset_embeddedCuspCone_of_mem S ℱ _ τ.mem_cones hx ⟨w, hw, by
      rw [S.realFaceEmbed_trans F''.2 (strataMap S ℱ F σ).2, LinearMap.comp_apply]
      exact (congrArg (S.realFaceEmbed (strataMap S ℱ F σ).2) hwu).trans hux⟩)
  rw [congrArg Subtype.val hτeq]; exact F''.2

/-- Monotone incidence map from toroidal boundary strata at `F` to Baily–Borel strata `ℬ`. -/
noncomputable def strataMapHom (F : ℬ) : ToroidalBoundaryStratum S ℱ F →o ℬ where
  toFun σ := (strataMap S ℱ F σ).1; monotone' _ _ h := strataMap_mono S ℱ F h

/-- Normal-crossing incidence / minimal-boundary closure theorem for `ℱ.fan F`. -/
theorem cuspIncidencePoset_minimalBoundary_closure (F : ℬ) :
    (∀ σ : ToroidalBoundaryStratum S ℱ F,
      coneRelInterior σ.cone ⊆ embeddedCuspCone S (strataMap S ℱ F σ).2 ∧
        σ.cone ≤ embeddedRationalClosure S (strataMap S ℱ F σ).2) ∧
      (∀ {τ σ : ToroidalBoundaryStratum S ℱ F}, τ.cone.IsFaceOf σ.cone →
        strataMapHom S ℱ F τ ≤ strataMapHom S ℱ F σ) ∧
      (∀ {τ : ToroidalBoundaryStratum S ℱ F} {F' : ℬ} (hF' : F' ≤ F),
        strataMapHom S ℱ F τ ≤ F' →
        (τ.cone : Set (S.space F)) ⊆ closure (embeddedCuspCone S hF' : Set (S.space F))) := by
  have _ := (S.datum F).isIntegralLattice.finiteDimensional
  have hle (τ : ToroidalBoundaryStratum S ℱ F) :
      τ.cone ≤ embeddedRationalClosure S (strataMap S ℱ F τ).2 :=
    let ⟨x, hx⟩ := nonempty_coneRelInterior τ.cone
    cone_le_embeddedRationalClosure_of_relInterior_mem S ℱ (strataMap S ℱ F τ).2
      τ.mem_cones hx (strataMap_subset_embeddedCuspCone S ℱ F τ hx)
  refine ⟨fun σ ↦ ⟨strataMap_subset_embeddedCuspCone S ℱ F σ, hle σ⟩,
    fun hface ↦ (strataMapHom S ℱ F).monotone
      ((toroidalBoundaryStratum_le_iff_isFaceOf S ℱ F _ _).2 hface),
    fun {τ F'} hF' hsub ↦ Set.Subset.trans ((hle τ).trans
      (embeddedRationalClosure_mono S hsub hF')) (embeddedRationalClosure_subset_closure S hF')⟩
end
end BoundaryIncidence

/-! ### 6. Concrete positive and negative non-vacuity witnesses -/

section ConcreteWitnesses
/-- The open positive half-line `(0, ∞)` in `ℝ`. -/
def posHalfLineCone : ConvexCone ℝ ℝ where
  carrier := Set.Ioi (0 : ℝ); smul_mem' _ hc _ hx := by simpa [Set.mem_Ioi] using mul_pos hc hx
  add_mem' _ hx _ hy := add_pos hx hy

theorem isSelfAdjointOpenCone_posHalfLine : IsSelfAdjointOpenCone posHalfLineCone :=
  ⟨isOpen_Ioi, ⟨1, zero_lt_one⟩, fun x ⟨h1, h2⟩ ↦ by
    simp only [Set.mem_singleton_iff]
    linarith [(by simpa [posHalfLineCone, closure_Ioi] using h1 : 0 ≤ x),
      (by simpa [posHalfLineCone, closure_Ioi] using h2 : 0 ≤ -x)],
    fun y ↦ ⟨fun hy x hx hx0 ↦ mul_pos hy
      (lt_of_le_of_ne (by simpa [posHalfLineCone, closure_Ioi] using hx) hx0.symm),
      fun h ↦ by simpa [posHalfLineCone] using h 1 (subset_closure zero_lt_one) one_ne_zero⟩⟩

/-- The open positive orthant `(0, ∞)^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def posOrthantCone (d : ℕ) : ConvexCone ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ j : Fin d, 0 < x j}
  smul_mem' _ hc _ hx j := mul_pos hc (hx j); add_mem' _ hx _ hy j := add_pos (hx j) (hy j)

theorem closure_posOrthantCone_eq (d : ℕ) :
    closure (posOrthantCone d : Set (EuclideanSpace ℝ (Fin d))) = {x | ∀ j : Fin d, 0 ≤ x j} :=
  Set.Subset.antisymm (closure_minimal (fun _ hx j ↦ (hx j).le) (by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 ≤ x j} = ⋂ j, {x | 0 ≤ x j} by
      ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)))
    fun x hx ↦ mem_closure_of_tendsto (by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))))) (Filter.Eventually.of_forall fun n j ↦ by
      dsimp; simpa using add_pos_of_nonneg_of_pos (hx j) (by positivity : (0 : ℝ) < 1 / (n + 1)))

theorem isSelfAdjointOpenCone_posOrthant (d : ℕ) : IsSelfAdjointOpenCone (posOrthantCone d) := by
  refine ⟨?_, ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩, fun x ⟨h1, h2⟩ ↦ ?_,
    fun y ↦ ⟨fun hy x hx hx0 ↦ ?_, fun h j ↦ ?_⟩⟩
  · rw [show (posOrthantCone d : Set (EuclideanSpace ℝ (Fin d))) = ⋂ j, {x | 0 < x j} by
      ext; simp only [Set.mem_iInter]; rfl]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)
  · rw [closure_posOrthantCone_eq d] at h1 h2; simp only [Set.mem_singleton_iff]
    ext j; have : 0 ≤ -x j := h2 j; simp only [PiLp.zero_apply]; linarith [h1 j]
  · rw [closure_posOrthantCone_eq d] at hx
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
      by_contra hn; push Not at hn; exact hx0 (by ext j; exact hn j)
    rw [PiLp.inner_apply]; exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hy j).le (hx j))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hy j₀) (lt_of_le_of_ne (hx j₀) hj₀.symm)⟩
  · let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have he : e ∈ closure (posOrthantCone d : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [closure_posOrthantCone_eq]; intro i
      change 0 ≤ (Pi.single j (1 : ℝ) : Fin d → ℝ) i; by_cases hij : i = j <;> simp [hij]
    have hyj := h e he fun h0 ↦ by have h' := congrFun (congrArg WithLp.ofLp h0) j; simp [e] at h'
    rw [PiLp.inner_apply] at hyj; simpa [e, Pi.single_apply] using hyj

/-- Standard integral lattice map `(Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def posOrthantLatticeMap (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun j ↦ (v j : ℝ))
  map_zero' := (by ext j; simp); map_add' _ _ := (by ext j; simp)

private lemma posOrthantLatticeMap_basis (d : ℕ) (j : Fin d) :
    posOrthantLatticeMap d (Pi.basisFun ℤ (Fin d) j) = EuclideanSpace.basisFun (Fin d) ℝ j := by
  ext i; simp [posOrthantLatticeMap, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, Pi.single_apply]

theorem isIntegralLattice_posOrthantLatticeMap (d : ℕ) :
    TauCeti.Toric.IsIntegralLattice (posOrthantLatticeMap d) :=
  TauCeti.Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ (Fin d))
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (posOrthantLatticeMap_basis d)

/-- Coordinate-swap automorphism on `Fin 2 → ℤ` generating the order-2 arithmetic group. -/
def orthantSwapAut : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v j := v (Equiv.swap 0 1 j); invFun v j := v (Equiv.swap 0 1 j)
  left_inv v := (by ext j; simp); right_inv v := (by ext j; simp)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Order-2 coordinate-swap subgroup of `Aut_ℤ(ℤ²)`. -/
def orthantSwapGroup : Subgroup ((Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) where
  carrier := {γ | γ = 1 ∨ γ = orthantSwapAut}; one_mem' := Or.inl rfl
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;>
    [exact Or.inl (mul_one 1); exact Or.inr (one_mul _); exact Or.inr (mul_one _);
      exact Or.inl (LinearEquiv.ext fun v ↦ funext fun j ↦ by simp [orthantSwapAut])]
  inv_mem' := by rintro a (rfl | rfl) <;> [exact Or.inl inv_one; exact Or.inr rfl]

/-- Concrete `RationalCuspCone` witness on `(0, ∞)^2` with coordinate-swap group. -/
noncomputable def orthantSwapCuspCone :
    RationalCuspCone (Fin 2 → ℤ) (EuclideanSpace ℝ (Fin 2)) where
  latticeMap := posOrthantLatticeMap 2
  isIntegralLattice := isIntegralLattice_posOrthantLatticeMap 2
  cone := posOrthantCone 2; isSelfAdjointOpen := isSelfAdjointOpenCone_posOrthant 2
  arithGroup := orthantSwapGroup
  arithGroup_preserves_cone := by
    rintro γ (rfl | rfl) x hx j
    · rw [← (isIntegralLattice_posOrthantLatticeMap 2).eq_extend (g := LinearMap.id)
        (fun _ ↦ rfl), LinearMap.id_apply]; exact hx j
    · let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v (Equiv.swap 0 1 i))
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [← (isIntegralLattice_posOrthantLatticeMap 2).eq_extend (g := S) fun _ ↦ by ext i; rfl]
      exact hx _

private lemma posOrthantCuspCone_rationalClosure_eq {d : ℕ}
    (D : RationalCuspCone (Fin d → ℤ) (EuclideanSpace ℝ (Fin d)))
    (hl : D.latticeMap = posOrthantLatticeMap d) (hc : D.cone = posOrthantCone d) :
    D.rationalClosure = PointedCone.hull ℝ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) := by
  refine le_antisymm (Submodule.span_le.2 fun x ⟨hx, _⟩ ↦ ?_) (Submodule.span_le.2 ?_)
  · have hcl := (closure_posOrthantCone_eq d).subset (hc ▸ hx)
    exact (show x = ∑ j : Fin d, x j • EuclideanSpace.basisFun (Fin d) ℝ j by
      ext i; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply,
        Finset.sum_apply]) ▸
      Submodule.sum_mem _ fun j _ ↦
        PointedCone.smul_mem _ (hcl j) (PointedCone.subset_hull ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hcl : EuclideanSpace.basisFun (Fin d) ℝ j ∈ closure (D.cone : Set _) := by
      rw [hc, closure_posOrthantCone_eq]; intro i
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> norm_num
    exact PointedCone.subset_hull ⟨hcl, 1, Pi.basisFun ℤ (Fin d) j, zero_lt_one,
      by rw [hl, posOrthantLatticeMap_basis d j, Nat.cast_one, one_smul]⟩

private lemma posOrthantFaces_isAdmissible {d : ℕ}
    (D : RationalCuspCone (Fin d → ℤ) (EuclideanSpace ℝ (Fin d)))
    (hl : D.latticeMap = posOrthantLatticeMap d) (hc : D.cone = posOrthantCone d) :
    IsAdmissibleCuspFan D D.arithGroup
      {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin d)) | σ.IsFaceOf D.rationalClosure} := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hclos := posOrthantCuspCone_rationalClosure_eq D hl hc
  have hface_eq {σ} (hσ : σ.IsFaceOf D.rationalClosure) :
      σ = PointedCone.hull ℝ (b '' {j : Fin d | b j ∈ σ}) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hj))
    have hxnn : ∀ j, 0 ≤ x j := (closure_posOrthantCone_eq d).subset
      (hc ▸ D.rationalClosure_subset_closure (hσ.le hx))
    have hsum : x = ∑ j : Fin d, x j • b j := by
      ext i; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply,
        Finset.sum_apply]
    have hcl (j : Fin d) : b j ∈ D.rationalClosure := hclos ▸ PointedCone.subset_hull ⟨j, rfl⟩
    have hp (j : Fin d) : x j • b j ∈ PointedCone.hull ℝ (b '' {j : Fin d | b j ∈ σ}) := by
      rcases eq_or_lt_of_le (hxnn j) with h0 | hp
      · rw [← h0, zero_smul]; exact zero_mem _
      · have hdecomp : x = x j • b j + ∑ k ∈ Finset.univ.erase j, x k • b k := by
          conv_lhs => rw [hsum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have h12 := (hσ.add_mem_iff_mem (D.rationalClosure.smul_mem (hxnn j) (hcl j))
          (Submodule.sum_mem _ fun k _ ↦ D.rationalClosure.smul_mem (hxnn k) (hcl k))).1
          (hdecomp ▸ hx)
        refine PointedCone.smul_mem _ hp.le (PointedCone.subset_hull ⟨j, ?_, rfl⟩)
        simpa [smul_smul, inv_mul_cancel₀ hp.ne'] using σ.smul_mem (inv_pos.2 hp).le h12.1
    exact hsum ▸ Submodule.sum_mem _ fun j _ ↦ hp j
  refine ⟨fun σ hσ ↦ ⟨?_, fun x hx hx0 hnx ↦ D.salient_rationalClosure x (hσ.le hx) hx0
      (hσ.le hnx)⟩, fun _ _ hσ hτ ↦ hτ.trans hσ, fun _ _ hσ hτ ↦ hτ.inf_of_le hσ.le,
    Set.Subset.antisymm (fun _ hx ↦ let ⟨_, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hx; hσ.le hxσ)
      (fun _ hx ↦ Set.mem_biUnion (PointedCone.IsFaceOf.refl _) hx), fun γ hγ σ hσ ↦ ?_,
    ⟨_, (Set.finite_range fun I : Set (Fin d) ↦ PointedCone.hull ℝ (b '' I)).subset
      fun σ hσ ↦ ⟨_, (hface_eq hσ).symm⟩, fun _ h ↦ h, fun σ hσ ↦ ⟨1, D.arithGroup.one_mem, σ,
        hσ, by simp [D.realAction_one]⟩⟩⟩
  · rw [hface_eq hσ]
    let S := (Finset.univ.filter fun j : Fin d ↦ b j ∈ σ).image (Pi.basisFun ℤ (Fin d))
    rw [show b '' {j : Fin d | b j ∈ σ} = D.latticeMap '' (S : Set (Fin d → ℤ)) by
      rw [hl, Finset.coe_image, Set.image_image, Set.image_congr fun j _ ↦
        posOrthantLatticeMap_basis d j]; ext _; simp [b, EuclideanSpace.basisFun_apply]]
    exact TauCeti.Toric.isLatticeRational_hull_image _ S
  · change (σ.map (D.realAction γ : _ →ₗ[ℝ] _)).IsFaceOf D.rationalClosure
    rw [← D.map_rationalClosure_eq hγ]
    exact (PointedCone.isFaceOf_map_iff (D.realAction γ).injective).2 hσ

/-- Canonical `orthantSwapGroup`-admissible fan of faces of the positive quadrant in `ℝ^2`. -/
noncomputable def orthantAdmissibleFan :
    AdmissibleCuspFan orthantSwapCuspCone orthantSwapCuspCone.arithGroup :=
  ⟨_, posOrthantFaces_isAdmissible orthantSwapCuspCone rfl rfl⟩

/-- Positive concrete `CuspBoundaryPoset (Fin 2)` witness built from `posOrthantCone F.val`. -/
@[reducible, expose] noncomputable def posOrthantBoundaryPoset : CuspBoundaryPoset (Fin 2) where
  lattice F := Fin F.val → ℤ; space F := EuclideanSpace ℝ (Fin F.val)
  datum F :=
    { latticeMap := posOrthantLatticeMap F.val, arithGroup := ⊥
      isIntegralLattice := isIntegralLattice_posOrthantLatticeMap F.val
      cone := posOrthantCone F.val, isSelfAdjointOpen := isSelfAdjointOpenCone_posOrthant F.val
      arithGroup_preserves_cone := by
        rintro γ rfl x hx; rw [← (isIntegralLattice_posOrthantLatticeMap F.val).eq_extend
          (g := LinearMap.id) (fun _ ↦ rfl), LinearMap.id_apply]; exact hx }
  faceEmbed {F₁ F₂} _ :=
    { toFun := fun v j ↦ if hj : j.val < F₁.val then v ⟨j.val, hj⟩ else 0
      map_zero' := (by ext j; split_ifs <;> rfl)
      map_add' := fun _ _ ↦ (by ext j; dsimp; split_ifs <;> simp) }
  faceEmbed_injective h _ _ hv := by ext k; simpa [k.isLt] using congrFun hv (Fin.castLE h k)
  faceEmbed_refl F := AddMonoidHom.ext fun _ ↦ funext fun j ↦ by simp
  faceEmbed_trans h₁₂ _ := AddMonoidHom.ext fun _ ↦ funext fun j ↦ by
    dsimp; split_ifs with h1 h2 <;> first | rfl | exact absurd (lt_of_lt_of_le h1 h₁₂) h2
  faceEmbed_real_isFaceOf {F₁ F₂} h := by
    have hbot {n : ℕ} (f : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (K : PointedCone ℝ (EuclideanSpace ℝ (Fin 0))) : K.map f = ⊥ :=
      eq_bot_iff.2 fun _ ⟨u, _, hu⟩ ↦
        hu ▸ (Subsingleton.elim u 0).symm ▸ (map_zero f).symm ▸ zero_mem _
    fin_cases F₁ <;> fin_cases F₂ <;> dsimp only
    · rw [hbot]; exact ((isSelfAdjointOpenCone_posOrthant 0).salient_rationalPolyhedralClosure
        _).bot_isFaceOf
    · rw [hbot]; exact ((isSelfAdjointOpenCone_posOrthant 1).salient_rationalPolyhedralClosure
        _).bot_isFaceOf
    · exact absurd h (by decide)
    · rw [← (isIntegralLattice_posOrthantLatticeMap 1).eq_extend (g := LinearMap.id)
        (fun v ↦ by ext i; fin_cases i; rfl), PointedCone.map_id]
      exact PointedCone.IsFaceOf.refl _
  cusp_partition F {x} hx hx0 := by
    fin_cases F <;> dsimp only
    · exact absurd (Subsingleton.elim x 0) hx0
    · have hcl : ∀ j : Fin 1, 0 ≤ x j := (closure_posOrthantCone_eq 1).subset
        (rationalPolyhedralClosure_subset_closure _
          (isSelfAdjointOpenCone_posOrthant 1).nonempty hx)
      refine ⟨⟨1, le_rfl⟩, ⟨x, fun j ↦ ?_, by
        rw [← (isIntegralLattice_posOrthantLatticeMap 1).eq_extend (g := LinearMap.id)
          (fun v ↦ by ext i; fin_cases i; rfl), LinearMap.id_apply]⟩,
        fun ⟨G, _⟩ hxG ↦ ?_⟩
      · fin_cases j
        exact lt_of_le_of_ne (hcl 0) fun h0 ↦ hx0 (by ext k; fin_cases k; exact h0.symm)
      · fin_cases G <;> dsimp only
        · obtain ⟨u, _, rfl⟩ := hxG
          rw [Subsingleton.elim u 0, map_zero] at hx0; exact (hx0 rfl).elim
        · rfl

private lemma map_fin0_bot {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (f : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] V₂) (K : PointedCone ℝ (EuclideanSpace ℝ (Fin 0))) :
    K.map f = ⊥ := eq_bot_iff.2 fun _ ⟨u, _, hu⟩ ↦
  hu ▸ (Subsingleton.elim u 0).symm ▸ (map_zero f).symm ▸ zero_mem _

/-- Concrete compatible family of `⊥`-admissible fans over `posOrthantBoundaryPoset`. -/
noncomputable def posOrthantCompatibleFanFamily :
    CompatibleCuspFanFamily posOrthantBoundaryPoset
      (fun F ↦ (posOrthantBoundaryPoset.datum F).arithGroup) where
  fan F := ⟨_, posOrthantFaces_isAdmissible (posOrthantBoundaryPoset.datum F) rfl rfl⟩
  map_mem_cones {F₁ F₂} h {σ} hσ := by
    fin_cases F₁ <;> fin_cases F₂ <;> dsimp only
    · rw [map_fin0_bot]
      exact (posOrthantBoundaryPoset.datum 0).salient_rationalClosure.bot_isFaceOf
    · rw [map_fin0_bot]
      exact (posOrthantBoundaryPoset.datum 1).salient_rationalClosure.bot_isFaceOf
    · exact absurd h (by decide)
    · change (σ.map (posOrthantBoundaryPoset.realFaceEmbed h)).IsFaceOf _
      rw [posOrthantBoundaryPoset.realFaceEmbed_refl 1, PointedCone.map_id]; exact hσ
  cones_on_face {F₁ F₂} h {τ} hτ hle := by
    fin_cases F₁ <;> fin_cases F₂ <;> dsimp only
    · exact ⟨⊥, (posOrthantBoundaryPoset.datum 0).salient_rationalClosure.bot_isFaceOf,
        by rw [map_fin0_bot]; exact eq_bot_iff.2 fun x _ ↦ Subsingleton.elim x 0⟩
    · exact ⟨⊥, (posOrthantBoundaryPoset.datum 0).salient_rationalClosure.bot_isFaceOf,
        by rw [map_fin0_bot] at hle ⊢; exact le_bot_iff.1 hle⟩
    · exact absurd h (by decide)
    · exact ⟨τ, hτ, by rw [posOrthantBoundaryPoset.realFaceEmbed_refl 1, PointedCone.map_id]⟩

private lemma posOrthantCompatibleFanFamily_fan_cones (F : Fin 2) :
    (posOrthantCompatibleFanFamily.fan F).cones =
      {σ | σ.IsFaceOf (posOrthantBoundaryPoset.datum F).rationalClosure} := rfl

/-- Nonzero top toroidal boundary stratum at `F = 1` in `posOrthantCompatibleFanFamily`. -/
noncomputable def posOrthantTopStratum :
    ToroidalBoundaryStratum posOrthantBoundaryPoset posOrthantCompatibleFanFamily 1 where
  cone := (posOrthantBoundaryPoset.datum 1).rationalClosure
  mem_cones := posOrthantCompatibleFanFamily_fan_cones 1 ▸ PointedCone.IsFaceOf.refl _
  ne_bot hbot := by
    have he : EuclideanSpace.basisFun (Fin 1) ℝ (0 : Fin 1) ∈
        (posOrthantBoundaryPoset.datum 1).rationalClosure := by
      rw [posOrthantCuspCone_rationalClosure_eq (d := 1) _ rfl rfl]
      exact PointedCone.subset_hull ⟨(0 : Fin 1), rfl⟩
    have h1 := congrFun (congrArg WithLp.ofLp
      ((Submodule.mem_bot ℝ).1 (hbot ▸ he))) (0 : Fin 1)
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h1

/-- Joint-hypothesis witness instantiating `cuspIncidencePoset_minimalBoundary_closure` on
`posOrthantBoundaryPoset` and `posOrthantCompatibleFanFamily`. -/
theorem posOrthantIncidenceWitness :
    strataMapHom posOrthantBoundaryPoset posOrthantCompatibleFanFamily 1 posOrthantTopStratum = 1 ∧
      coneRelInterior posOrthantTopStratum.cone ⊆
        embeddedCuspCone posOrthantBoundaryPoset (le_refl (1 : Fin 2)) ∧
      (posOrthantTopStratum.cone : Set (posOrthantBoundaryPoset.space 1)) ⊆
        closure (embeddedCuspCone posOrthantBoundaryPoset (le_refl (1 : Fin 2)) :
          Set (posOrthantBoundaryPoset.space 1)) := by
  have hmain := cuspIncidencePoset_minimalBoundary_closure
    posOrthantBoundaryPoset posOrthantCompatibleFanFamily 1
  have hsm := (hmain.1 posOrthantTopStratum).1
  let F' := strataMap posOrthantBoundaryPoset posOrthantCompatibleFanFamily 1 posOrthantTopStratum
  have hF'1 : F'.1 = 1 := by
    obtain ⟨x, hx⟩ := nonempty_coneRelInterior posOrthantTopStratum.cone
    have hne : x ≠ 0 := fun h0 ↦ zero_notMem_coneRelInterior_of_ne_bot
      ((posOrthantCompatibleFanFamily.fan 1).isToricCone posOrthantTopStratum.mem_cones).salient
      posOrthantTopStratum.ne_bot (h0 ▸ hx)
    obtain ⟨u, _, hux⟩ := hsm hx
    by_cases h0 : F'.1 = 0
    · exfalso
      have _ : Subsingleton (posOrthantBoundaryPoset.space F'.1) :=
        h0 ▸ (inferInstance : Subsingleton (EuclideanSpace ℝ (Fin 0)))
      rw [Subsingleton.elim u 0, map_zero] at hux; exact hne hux.symm
    · exact Fin.eq_one_of_ne_zero F'.1 h0
  have htr : ∀ G : {G : Fin 2 // G ≤ 1}, G.1 = 1 →
      embeddedCuspCone posOrthantBoundaryPoset G.2 =
        embeddedCuspCone posOrthantBoundaryPoset (le_refl (1 : Fin 2)) :=
    fun ⟨_, _⟩ hG ↦ by cases hG; rfl
  exact ⟨hF'1, (htr F' hF'1) ▸ hsm, hmain.2.2 (le_refl (1 : Fin 2)) (le_of_eq hF'1)⟩

section
open TauCeti.Toric
/-- Concrete witness invoking `admissibleArithmeticFan_smoothSubdivision_cone` on
`LatticeCone.standard 2`. -/
theorem orthantSmoothSubdivisionWitness :
    ∃ cones : List (LatticeCone 2 2), cones ≠ [] ∧
      (∀ C' ∈ cones, C'.det = 1 ∧ C'.IsNonsingular) ∧
      (∀ C' ∈ cones, latticeConeRealCone orthantSwapCuspCone (Pi.basisFun ℤ (Fin 2)) C' ≤
        orthantSwapCuspCone.rationalClosure) ∧
      Finsupp.single (LatticeCone.standard 2) (1 : ℤ) -
          (cones.map fun C' ↦ Finsupp.single C' (1 : ℤ)).sum ∈ coneCocycleRelSubgroup 2 ∧
      ∀ {M : Type u} [AddCommGroup M] (F : LatticeCone 2 2 → M),
        IsAlternatingConeCocycle F → F (LatticeCone.standard 2) = (cones.map F).sum := by
  let C := LatticeCone.standard 2
  have hdet : C.det = 1 := by
    rw [LatticeCone.det_def, show C.generatorMatrix = 1 by ext i j; simp [C,
      LatticeCone.generatorMatrix_apply, LatticeCone.standard_vec, Matrix.one_apply,
      Pi.single_apply], Matrix.det_one]
  have hC : C.IsNondegenerate := (LatticeCone.isNondegenerate_iff C).2 (by simp [hdet])
  have hcone_eq : latticeConeRealCone orthantSwapCuspCone (Pi.basisFun ℤ (Fin 2)) C =
      orthantSwapCuspCone.rationalClosure := by
    rw [latticeConeRealCone_def, posOrthantCuspCone_rationalClosure_eq _ rfl rfl]; congr 1; ext v
    simp only [Set.mem_range, orthantSwapCuspCone, show ∀ i : Fin 2,
      (Pi.basisFun ℤ (Fin 2)).equivFun.symm (C.vec i) = Pi.basisFun ℤ (Fin 2) i from
      fun i ↦ by ext j; simp [C, LatticeCone.standard_vec], posOrthantLatticeMap_basis 2]
  obtain ⟨cones, h1, _, h3, h4, h5⟩ := admissibleArithmeticFan_smoothSubdivision_cone.{0, 0, u}
    orthantSwapCuspCone orthantAdmissibleFan (Pi.basisFun ℤ (Fin 2)) hC
    (hcone_eq ▸ PointedCone.IsFaceOf.refl _)
  have hsign : C.orientationSign = 1 := by rw [LatticeCone.orientationSign_def, hdet]; norm_num
  have hne : cones ≠ [] := fun hnil ↦ by
    obtain ⟨⟨F, hF, hFne⟩, _⟩ := exists_isAlternatingConeCocycle_and_not
    exact hFne (by simpa [hnil] using hF.eq_sum_of_sub_mem h4)
  exact ⟨cones, hne, fun C' hC' ↦ ⟨hsign ▸ (h1 C' hC').1, (h1 C' hC').2.1⟩,
    fun C' hC' ↦ hcone_eq ▸ (h3 C' hC').1, h4, h5⟩
end
/-- Negative witness: `⊤ : ConvexCone ℝ ℝ` fails `IsSelfAdjointOpenCone` (not salient). -/
theorem not_isSelfAdjointOpenCone_top_real : ¬ IsSelfAdjointOpenCone (⊤ : ConvexCone ℝ ℝ) :=
  fun h ↦ (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ)) (h.closure_inter_neg_subset
    ⟨subset_closure trivial, by rw [Set.mem_neg]; exact subset_closure trivial⟩)
end ConcreteWitnesses
end NumberTheory.DeligneTorusConeLattice
