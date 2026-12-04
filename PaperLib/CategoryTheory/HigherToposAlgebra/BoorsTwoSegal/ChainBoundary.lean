module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationEquiv
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Lattice
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Simplex Boundary Fibrations and Finite Poset Chains

This module establishes two building blocks for functorial Reedy fibrant replacement of
coaugmented double spaces:

1. **Simplex Boundary Restriction (`isHurewiczFibration_restrictBoundary`)**: via an explicit
   radial retraction of `I × Δ^k` onto `{0} × Δ^k ∪ I × ∂Δ^k`, restricting continuous maps
   `C(Δ^k, Z) → C(∂Δ^k, Z)` is a Hurewicz fibration for every space `Z` and every test universe.
2. **Chains in Finite Posets (`Chain`, `ChainElem`)**: order-canonical indexing of finite chains,
   codimension-1 faces matching `Fin.succAbove`, monotone images, and top-element insertion.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology unitInterval

universe u w

namespace CategoryTheory.SimplicialObject.BoorsReedy

/-! ### 1. Simplex boundary restriction as a Hurewicz fibration -/

section BoundaryRestriction

/-- The boundary `∂Δ^k` of the standard `k`-simplex: points with at least one zero coordinate. -/
@[expose] def simplexBoundary (k : ℕ) : Set (StdSimplex ℝ (Fin (k + 1))) :=
  { x | ∃ i : Fin (k + 1), x.weights i = 0 }

lemma mem_simplexBoundary_iff {k : ℕ} {x : StdSimplex ℝ (Fin (k + 1))} :
    x ∈ simplexBoundary k ↔ ∃ i : Fin (k + 1), x.weights i = 0 := Iff.rfl

lemma isClosed_simplexBoundary (k : ℕ) : IsClosed (simplexBoundary k) := by
  have heq : simplexBoundary k = ⋃ i : Fin (k + 1), { x : StdSimplex ℝ (Fin (k + 1)) |
      x.weights i = 0 } := by
    ext x; simp [simplexBoundary]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_singleton.preimage (StdSimplex.continuous_weights_apply ℝ i)

instance instT2SpaceStdSimplex (k : ℕ) : T2Space (StdSimplex ℝ (Fin (k + 1))) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).t2Space

instance instCompactSpaceSimplexBoundary (k : ℕ) : CompactSpace (simplexBoundary k) :=
  isCompact_iff_compactSpace.mp (isClosed_simplexBoundary k).isCompact

instance instT2SpaceSimplexBoundary (k : ℕ) : T2Space (simplexBoundary k) :=
  inferInstance

lemma simplexBoundary_zero_eq_empty : simplexBoundary 0 = ∅ := by
  ext x
  simp only [mem_simplexBoundary_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i
  have hi : i = 0 := Fin.eq_zero i
  have htot : x.weights 0 = 1 := by simp
  rw [hi, htot]; norm_num

instance instSubsingletonBoundaryZeroMap (Z : Type u) [TopologicalSpace Z] :
    Subsingleton C(simplexBoundary 0, Z) := by
  constructor
  intro f g
  ext ⟨x, hx⟩
  rw [simplexBoundary_zero_eq_empty] at hx
  exact hx.elim

private noncomputable def minWeight {k : ℕ} (x : StdSimplex ℝ (Fin (k + 2))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x.weights i)

private lemma minWeight_nonneg {k : ℕ} (x : StdSimplex ℝ (Fin (k + 2))) :
    0 ≤ minWeight x :=
  (Finset.le_inf'_iff _ _).2 fun i _ ↦ x.weights_nonneg i

private lemma minWeight_le {k : ℕ} (x : StdSimplex ℝ (Fin (k + 2))) (i : Fin (k + 2)) :
    minWeight x ≤ x.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private lemma minWeight_eq_zero_iff {k : ℕ} (x : StdSimplex ℝ (Fin (k + 2))) :
    minWeight x = 0 ↔ x ∈ simplexBoundary (k + 1) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x.weights i)
    exact ⟨i, hi.symm.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ minWeight_le x i) (minWeight_nonneg x)

private lemma continuous_minWeight (k : ℕ) : Continuous (minWeight (k := k)) :=
  Continuous.finset_inf'_apply _ fun i _ ↦ StdSimplex.continuous_weights_apply ℝ i

private noncomputable def radialScale {k : ℕ} (t : I) (x : StdSimplex ℝ (Fin (k + 2))) : ℝ :=
  max (1 - (t : ℝ) / 2) (1 - (k + 2 : ℝ) * minWeight x)

private lemma half_le_radialScale {k : ℕ} (t : I) (x : StdSimplex ℝ (Fin (k + 2))) :
    (1 / 2 : ℝ) ≤ radialScale t x := by
  have ht : (t : ℝ) ≤ 1 := t.2.2
  exact le_trans (by linarith) (le_max_left _ _)

private lemma radialScale_pos {k : ℕ} (t : I) (x : StdSimplex ℝ (Fin (k + 2))) :
    0 < radialScale t x :=
  lt_of_lt_of_le (by norm_num) (half_le_radialScale t x)

private lemma radialScale_le_one {k : ℕ} (t : I) (x : StdSimplex ℝ (Fin (k + 2))) :
    radialScale t x ≤ 1 := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hm : 0 ≤ minWeight x := minWeight_nonneg x
  have hk : (0 : ℝ) ≤ (k + 2 : ℝ) := by positivity
  exact max_le (by linarith) (by nlinarith)

private lemma continuous_radialScale (k : ℕ) :
    Continuous (fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦ radialScale p.1 p.2) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_fst |>.div_const 2)).max
    (continuous_const.sub (continuous_const.mul ((continuous_minWeight k).comp continuous_snd)))

private noncomputable def radialRetract (k : ℕ) :
    C(I × StdSimplex ℝ (Fin (k + 2)), I × StdSimplex ℝ (Fin (k + 2))) where
  toFun p :=
    let μ := radialScale p.1 p.2
    let lam := 1 / μ
    let t' : I := ⟨2 - lam * (2 - (p.1 : ℝ)), by
      have hμ_pos : 0 < μ := radialScale_pos p.1 p.2
      have hμ_le : μ ≤ 1 := radialScale_le_one p.1 p.2
      have hμ_ge : 1 - (p.1 : ℝ) / 2 ≤ μ := le_max_left _ _
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hlam_ge : 1 ≤ lam := (one_le_div hμ_pos).2 hμ_le
      have hprod_le : lam * (2 - (p.1 : ℝ)) ≤ 2 := by
        dsimp only [lam]
        rw [one_div, inv_mul_le_iff₀ hμ_pos]; linarith
      constructor <;> nlinarith⟩
    let w : Fin (k + 2) → ℝ := fun i ↦ (1 - lam) / (k + 2 : ℝ) + lam * p.2.weights i
    let x' : StdSimplex ℝ (Fin (k + 2)) :=
      ⟨Finsupp.equivFunOnFinite.symm w, by
        intro i
        change 0 ≤ (1 - lam) / (k + 2 : ℝ) + lam * p.2.weights i
        have hμ_pos : 0 < μ := radialScale_pos p.1 p.2
        have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hlam_pos : 0 < lam := div_pos zero_lt_one hμ_pos
        have hμ_ge : 1 - (k + 2 : ℝ) * minWeight p.2 ≤ μ := le_max_right _ _
        have hle : minWeight p.2 ≤ p.2.weights i := minWeight_le p.2 i
        have hstep : 1 - lam * (1 - (k + 2 : ℝ) * minWeight p.2) ≥ 0 := by
          have : lam * (1 - (k + 2 : ℝ) * minWeight p.2) ≤ 1 := by
            dsimp only [lam]
            rw [one_div, inv_mul_le_iff₀ hμ_pos]; linarith
          linarith
        have hdiv : 0 ≤ (1 - lam * (1 - (k + 2 : ℝ) * minWeight p.2)) / (k + 2 : ℝ) :=
          div_nonneg hstep hk_pos.le
        have hrew : (1 - lam * (1 - (k + 2 : ℝ) * minWeight p.2)) / (k + 2 : ℝ) =
            (1 - lam) / (k + 2 : ℝ) + lam * minWeight p.2 := by field_simp; ring
        rw [hrew] at hdiv
        nlinarith, by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, w]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, p.2.total_of_fintype]
        have hk_ne : (k + 2 : ℝ) ≠ 0 := by positivity
        have hcast : ((k + 2 : ℕ) : ℝ) = (k + 2 : ℝ) := by push_cast; ring
        rw [hcast]
        field_simp
        ring⟩
    (t', x')
  continuous_toFun := by
    have hμ : Continuous fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦ radialScale p.1 p.2 :=
      continuous_radialScale k
    have hlam : Continuous fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦ 1 / radialScale p.1 p.2 :=
      continuous_const.div hμ fun p ↦ ne_of_gt (radialScale_pos p.1 p.2)
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.sub
        (hlam.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 2))).continuous_iff]
      refine continuous_pi fun i ↦ ?_
      change Continuous fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦
        (1 - 1 / radialScale p.1 p.2) / (k + 2 : ℝ) +
          (1 / radialScale p.1 p.2) * p.2.weights i
      exact ((continuous_const.sub hlam).div_const _).add
        (hlam.mul ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd))

private lemma radialRetract_mem_union {k : ℕ} (t : I) (x : StdSimplex ℝ (Fin (k + 2))) :
    (radialRetract k (t, x)).1 = 0 ∨ (radialRetract k (t, x)).2 ∈ simplexBoundary (k + 1) := by
  by_cases h : 1 - (k + 2 : ℝ) * minWeight x ≤ 1 - (t : ℝ) / 2
  · left
    apply Subtype.ext
    have hμ : radialScale t x = 1 - (t : ℝ) / 2 := max_eq_left h
    have hne : (1 - (t : ℝ) / 2 : ℝ) ≠ 0 := by linarith [t.2.2]
    have hne2 : (2 - (t : ℝ) : ℝ) ≠ 0 := by linarith [t.2.2]
    change 2 - (1 / radialScale t x) * (2 - (t : ℝ)) = 0
    rw [hμ]
    have hdiv : 1 / (1 - (t : ℝ) / 2) = 2 / (2 - (t : ℝ)) := by field_simp
    rw [hdiv]; field_simp; ring
  · right
    push Not at h
    have hμ : radialScale t x = 1 - (k + 2 : ℝ) * minWeight x := max_eq_right h.le
    have hμ_ne : radialScale t x ≠ 0 := ne_of_gt (radialScale_pos t x)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ x.weights j)
    refine ⟨i, ?_⟩
    change (1 - 1 / radialScale t x) / (k + 2 : ℝ) + (1 / radialScale t x) * x.weights i = 0
    have hxi : x.weights i = minWeight x := hi.symm
    rw [hxi]
    have hk_ne : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [hμ] at hμ_ne ⊢
    field_simp
    ring

private lemma radialRetract_zero {k : ℕ} (x : StdSimplex ℝ (Fin (k + 2))) :
    radialRetract k (0, x) = (0, x) := by
  have hμ : radialScale 0 x = 1 :=
    le_antisymm (radialScale_le_one 0 x) (by
      have : (1 - ((0 : I) : ℝ) / 2) = 1 := by norm_num
      exact this ▸ le_max_left _ _)
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (1 / radialScale 0 x) * (2 - ((0 : I) : ℝ)) = 0
    rw [hμ]; norm_num
  · ext i
    change (1 - 1 / radialScale 0 x) / (k + 2 : ℝ) + (1 / radialScale 0 x) * x.weights i =
      x.weights i
    rw [hμ]; norm_num

private lemma radialRetract_boundary {k : ℕ} (t : I) {x : StdSimplex ℝ (Fin (k + 2))}
    (hx : x ∈ simplexBoundary (k + 1)) : radialRetract k (t, x) = (t, x) := by
  have hm : minWeight x = 0 := (minWeight_eq_zero_iff x).2 hx
  have hμ : radialScale t x = 1 :=
    le_antisymm (radialScale_le_one t x) (by
      have : 1 - (k + 2 : ℝ) * minWeight x = 1 := by rw [hm]; ring
      exact this ▸ le_max_right _ _)
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (1 / radialScale t x) * (2 - (t : ℝ)) = (t : ℝ)
    rw [hμ]; ring
  · ext i
    change (1 - 1 / radialScale t x) / (k + 2 : ℝ) + (1 / radialScale t x) * x.weights i =
      x.weights i
    rw [hμ]; norm_num

/-- Restriction map `C(Δ^k, Z) → C(∂Δ^k, Z)`. -/
@[expose] noncomputable def restrictBoundary (k : ℕ) (Z : Type u) [TopologicalSpace Z] :
    C(StdSimplex ℝ (Fin (k + 1)), Z) → C(simplexBoundary k, Z) :=
  fun f ↦ f.comp (ContinuousMap.subtypeVal (simplexBoundary k))

@[simp] lemma restrictBoundary_apply {k : ℕ} {Z : Type u} [TopologicalSpace Z]
    (f : C(StdSimplex ℝ (Fin (k + 1)), Z)) (x : simplexBoundary k) :
    restrictBoundary k Z f x = f x.1 := rfl

lemma continuous_restrictBoundary (k : ℕ) (Z : Type u) [TopologicalSpace Z] :
    Continuous (restrictBoundary k Z) :=
  ContinuousMap.continuous_precomp (ContinuousMap.subtypeVal (simplexBoundary k))

/-- Restricting continuous maps from `Δ^k` to `∂Δ^k` is a Hurewicz fibration for every target space
`Z : Type u` and every test universe `w`. -/
theorem isHurewiczFibration_restrictBoundary (k : ℕ) (Z : Type u) [TopologicalSpace Z] :
    TauCeti.IsHurewiczFibration.{w} (restrictBoundary k Z) := by
  cases k with
  | zero => exact TauCeti.isHurewiczFibration_of_subsingleton
  | succ k =>
    refine TauCeti.isHurewiczFibration_iff.2
      ⟨continuous_restrictBoundary (k + 1) Z, fun A _ f H hH ↦ ?_⟩
    classical
    let R := radialRetract k
    let C₀ : Set ((I × A) × StdSimplex ℝ (Fin (k + 2))) :=
      { q | (R (q.1.1, q.2)).1 = 0 }
    let C₁ : Set ((I × A) × StdSimplex ℝ (Fin (k + 2))) :=
      { q | (R (q.1.1, q.2)).2 ∈ simplexBoundary (k + 1) }
    have hRcont : Continuous (fun q : (I × A) × StdSimplex ℝ (Fin (k + 2)) ↦ R (q.1.1, q.2)) :=
      R.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hC₀ : IsClosed C₀ := isClosed_singleton.preimage (continuous_fst.comp hRcont)
    have hC₁ : IsClosed C₁ :=
      (isClosed_simplexBoundary (k + 1)).preimage (continuous_snd.comp hRcont)
    have hcov : C₀ ∪ C₁ = Set.univ := Set.eq_univ_iff_forall.2 fun q ↦
      radialRetract_mem_union q.1.1 q.2
    let G0 : (I × A) × StdSimplex ℝ (Fin (k + 2)) → Z :=
      fun q ↦ f q.1.2 (R (q.1.1, q.2)).2
    let Gfun : (I × A) × StdSimplex ℝ (Fin (k + 2)) → Z := fun q ↦
      if h : (R (q.1.1, q.2)).2 ∈ simplexBoundary (k + 1) then
        H ((R (q.1.1, q.2)).1, q.1.2) ⟨(R (q.1.1, q.2)).2, h⟩
      else f q.1.2 (R (q.1.1, q.2)).2
    have hagree : ∀ q ∈ C₀, Gfun q = G0 q := by
      intro q hq0
      dsimp only [Gfun, G0]
      split_ifs with h1
      · rw [show (R (q.1.1, q.2)).1 = 0 from hq0]
        exact DFunLike.congr_fun (hH q.1.2) ⟨(R (q.1.1, q.2)).2, h1⟩
      · rfl
    have hG0_cont : Continuous G0 := by
      have hf_unc : Continuous (fun p : A × StdSimplex ℝ (Fin (k + 2)) ↦ f p.1 p.2) :=
        continuous_eval.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)
      exact hf_unc.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp hRcont))
    have hG_on_C₀ : ContinuousOn Gfun C₀ := hG0_cont.continuousOn.congr hagree
    have hG_on_C₁ : ContinuousOn Gfun C₁ := by
      have hH_unc : Continuous (fun p : (I × A) × simplexBoundary (k + 1) ↦ H p.1 p.2) :=
        continuous_eval.comp ((H.continuous.comp continuous_fst).prodMk continuous_snd)
      have hsub : Continuous (fun q : C₁ ↦
          (((R (q.1.1.1, q.1.2)).1, q.1.1.2),
            (⟨(R (q.1.1.1, q.1.2)).2, q.2⟩ : simplexBoundary (k + 1)))) :=
        (((continuous_fst.comp hRcont).comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)).prodMk
          (((continuous_snd.comp hRcont).comp continuous_subtype_val).subtype_mk _)
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Set.domRestrict C₁ Gfun = fun q : C₁ ↦
          H ((R (q.1.1.1, q.1.2)).1, q.1.1.2) ⟨(R (q.1.1.1, q.1.2)).2, q.2⟩ := by
        funext q
        change (if h : _ then _ else _) = _
        split_ifs with h
        · rfl
        · exact absurd q.2 h
      rw [hEq]
      exact hH_unc.comp hsub
    have hG_cont : Continuous Gfun := by
      rw [← continuousOn_univ, ← hcov]
      exact (continuousOn_union_iff_of_isClosed hC₀ hC₁).2 ⟨hG_on_C₀, hG_on_C₁⟩
    let G : C(I × A, C(StdSimplex ℝ (Fin (k + 2)), Z)) :=
      ContinuousMap.curry ⟨Gfun, hG_cont⟩
    refine ⟨G, ?_, ?_⟩
    · ext ⟨t, a⟩ ⟨x, hx⟩
      change Gfun ((t, a), x) = H (t, a) ⟨x, hx⟩
      dsimp only [Gfun]
      have hrx : R (t, x) = (t, x) := radialRetract_boundary t hx
      have hmem : (R (t, x)).2 ∈ simplexBoundary (k + 1) := by rw [hrx]; exact hx
      simp only [hmem, ↓reduceDIte]
      have heq1 : (R (t, x)).1 = t :=
        congrArg (fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦ p.1) hrx
      have heq2 : (⟨(R (t, x)).2, hmem⟩ : simplexBoundary (k + 1)) = ⟨x, hx⟩ :=
        Subtype.ext (congrArg (fun p : I × StdSimplex ℝ (Fin (k + 2)) ↦ p.2) hrx)
      rw [heq1, heq2]
    · intro a
      ext x
      change Gfun ((0, a), x) = f a x
      have hmem0 : ((0, a), x) ∈ C₀ := by
        change (R (0, x)).1 = 0
        rw [radialRetract_zero]
      rw [hagree _ hmem0]
      change f a (R (0, x)).2 = f a x
      rw [radialRetract_zero]

end BoundaryRestriction

/-! ### 2. Chains in finite posets -/

section Chains

/-- A nonempty strictly ordered chain in a finite poset `Q`, represented as a nonempty finset whose
elements are pairwise comparable. -/
abbrev Chain (Q : Type) [PartialOrder Q] : Type :=
  { s : Finset Q // s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a }

/-- Wrapper for elements of a chain `c`, carrying its canonical linear order. -/
@[ext] structure ChainElem {Q : Type} [PartialOrder Q] (c : Chain Q) : Type where
  /-- The underlying element of the poset `Q`. -/
  val : Q
  /-- Proof that `val` belongs to the chain `c`. -/
  mem : val ∈ c.1

namespace Chain

variable {Q : Type} [PartialOrder Q]

/-- Simplicial dimension `|c| - 1` of a chain `c`. -/
@[expose] def dim (c : Chain Q) : ℕ := c.1.card - 1

lemma card_eq_dim_add_one (c : Chain Q) : c.1.card = c.dim + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.2 c.2.1)).symm

instance instDecidableEqChainElem [DecidableEq Q] (c : Chain Q) : DecidableEq (ChainElem c) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨fun h ↦ ChainElem.ext h, congrArg ChainElem.val⟩

instance instFintypeChainElem (c : Chain Q) : Fintype (ChainElem c) :=
  Fintype.ofEquiv c.1
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.val, x.mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_chainElem (c : Chain Q) : Fintype.card (ChainElem c) = c.dim + 1 := by
  have he : ChainElem c ≃ c.1 :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he, Fintype.card_coe, c.card_eq_dim_add_one]

instance instLinearOrderChainElem [DecidableLE Q] (c : Chain Q) : LinearOrder (ChainElem c) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbd := hab.trans hbd
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := ChainElem.ext (le_antisymm hab hba)
  le_total a b := c.2.2 a.val a.mem b.val b.mem
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Canonical order isomorphism `Fin (c.dim + 1) ≃o ChainElem c`. -/
noncomputable def vert [DecidableLE Q] (c : Chain Q) : Fin (c.dim + 1) ≃o ChainElem c :=
  Fintype.orderIsoFinOfCardEq (α := ChainElem c) c.card_chainElem

/-- Index of an element `q ∈ c.1` in `Fin (c.dim + 1)`. -/
noncomputable def indexOf [DecidableLE Q] (c : Chain Q) (q : Q) (hq : q ∈ c.1) :
    Fin (c.dim + 1) :=
  c.vert.symm ⟨q, hq⟩

@[simp] lemma vert_indexOf [DecidableLE Q] (c : Chain Q) (q : Q) (hq : q ∈ c.1) :
    (c.vert (c.indexOf q hq)).val = q :=
  congrArg ChainElem.val (c.vert.apply_symm_apply ⟨q, hq⟩)

@[simp] lemma indexOf_vert [DecidableLE Q] (c : Chain Q) (i : Fin (c.dim + 1)) :
    c.indexOf (c.vert i).val (c.vert i).mem = i :=
  c.vert.symm_apply_apply i

lemma vert_le_vert_iff [DecidableLE Q] (c : Chain Q) {i j : Fin (c.dim + 1)} :
    (c.vert i).val ≤ (c.vert j).val ↔ i ≤ j :=
  c.vert.le_iff_le

lemma vert_cast_eq [DecidableLE Q] {c₁ c₂ : Chain Q} (h : c₁ = c₂) (i : Fin (c₁.dim + 1)) :
    (c₂.vert (Fin.cast (congrArg (fun d : Chain Q ↦ d.dim + 1) h) i)).val = (c₁.vert i).val := by
  subst h; rfl

/-- Minimum element of a chain `c`. -/
noncomputable def minElem [DecidableLE Q] (c : Chain Q) : Q := (c.vert 0).val

@[simp] lemma vert_zero [DecidableLE Q] (c : Chain Q) : (c.vert 0).val = c.minElem := by rfl

lemma minElem_mem [DecidableLE Q] (c : Chain Q) : c.minElem ∈ c.1 := (c.vert 0).mem

lemma minElem_le [DecidableLE Q] (c : Chain Q) {q : Q} (hq : q ∈ c.1) : c.minElem ≤ q := by
  have h : (c.vert 0).val ≤ (c.vert (c.indexOf q hq)).val :=
    (c.vert_le_vert_iff).2 (Fin.zero_le _)
  rwa [c.vert_indexOf q hq] at h

lemma minElem_le_of_subset [DecidableLE Q] {c d : Chain Q} (h : d.1 ⊆ c.1) :
    c.minElem ≤ d.minElem :=
  c.minElem_le (h d.minElem_mem)

/-- Order-preserving index inclusion `Fin (d.dim + 1) → Fin (c.dim + 1)` for `d.1 ⊆ c.1`. -/
noncomputable def inclIdx [DecidableLE Q] {c d : Chain Q} (h : d.1 ⊆ c.1) :
    Fin (d.dim + 1) → Fin (c.dim + 1) :=
  fun i ↦ c.indexOf (d.vert i).val (h (d.vert i).mem)

@[simp] lemma vert_inclIdx [DecidableLE Q] {c d : Chain Q} (h : d.1 ⊆ c.1) (i : Fin (d.dim + 1)) :
    (c.vert (inclIdx h i)).val = (d.vert i).val :=
  c.vert_indexOf (d.vert i).val (h (d.vert i).mem)

lemma inclIdx_strictMono [DecidableLE Q] {c d : Chain Q} (h : d.1 ⊆ c.1) :
    StrictMono (inclIdx h) := by
  intro i j hij
  have hlt : (d.vert i).val < (d.vert j).val := d.vert.strictMono hij
  have hlt' : (c.vert (inclIdx h i)).val < (c.vert (inclIdx h j)).val := by
    simpa [inclIdx] using hlt
  exact c.vert.strictMono.lt_iff_lt.1 hlt'

lemma inclIdx_refl [DecidableLE Q] (c : Chain Q) : inclIdx (Finset.Subset.refl c.1) = id := by
  funext i; exact c.indexOf_vert i

lemma inclIdx_trans [DecidableLE Q] {e d c : Chain Q} (h₁ : e.1 ⊆ d.1) (h₂ : d.1 ⊆ c.1) :
    inclIdx h₂ ∘ inclIdx h₁ = inclIdx (h₁.trans h₂) := by
  funext i
  apply c.vert.injective; apply ChainElem.ext
  simp [inclIdx]

/-- Codimension-1 face obtained by omitting vertex `j` from a chain of dimension `k + 1`. -/
@[expose] noncomputable def face [DecidableEq Q] [DecidableLE Q] {k : ℕ} (c : Chain Q)
    (hc : c.dim = k + 1) (j : Fin (k + 2)) : Chain Q :=
  ⟨c.1.erase (c.vert (Fin.cast (by omega) j)).val, by
    refine ⟨?_, fun a ha b hb ↦
      c.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
    have hcard : (c.1.erase (c.vert (Fin.cast (by omega) j)).val).card = k + 1 := by
      rw [Finset.card_erase_of_mem (c.vert _).mem, c.card_eq_dim_add_one, hc]; omega
    exact Finset.card_pos.1 (by omega)⟩

lemma face_subset [DecidableEq Q] [DecidableLE Q] {k : ℕ} (c : Chain Q) (hc : c.dim = k + 1)
    (j : Fin (k + 2)) : (c.face hc j).1 ⊆ c.1 :=
  Finset.erase_subset _ _

lemma face_ssubset [DecidableEq Q] [DecidableLE Q] {k : ℕ} (c : Chain Q) (hc : c.dim = k + 1)
    (j : Fin (k + 2)) : (c.face hc j).1 ⊂ c.1 :=
  Finset.erase_ssubset (c.vert _).mem

lemma face_dim [DecidableEq Q] [DecidableLE Q] {k : ℕ} (c : Chain Q) (hc : c.dim = k + 1)
    (j : Fin (k + 2)) : (c.face hc j).dim = k := by
  change (c.1.erase (c.vert (Fin.cast (by omega) j)).val).card - 1 = k
  rw [Finset.card_erase_of_mem (c.vert _).mem, c.card_eq_dim_add_one, hc]
  omega

lemma strictMono_fin_unique {m n : ℕ} {f g : Fin m → Fin n} (hf : StrictMono f)
    (hg : StrictMono g) (hrange : Set.range f = Set.range g) : f = g := by
  have hstep : ∀ (a : ℕ) (ha : a < m), f ⟨a, ha⟩ = g ⟨a, ha⟩ := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      have hmem : ∀ x, x ∈ Set.range f ↔ x ∈ Set.range g := fun x ↦ Set.ext_iff.1 hrange x
      have hf_in_g : ∃ b : Fin m, g b = f ⟨a, ha⟩ := (hmem _).1 ⟨⟨a, ha⟩, rfl⟩
      have hg_in_f : ∃ b : Fin m, f b = g ⟨a, ha⟩ := (hmem _).2 ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨b, hb⟩ := hf_in_g
      obtain ⟨d, hd⟩ := hg_in_f
      have hle1 : a ≤ b.val := by
        by_contra hlt
        have hlt' : b.val < a := Nat.lt_of_not_ge hlt
        have heq := ih b.val hlt' b.isLt
        have : f ⟨b.val, b.isLt⟩ = f ⟨a, ha⟩ := heq.trans hb
        exact ne_of_lt hlt' (congrArg Fin.val (hf.injective this))
      have hle2 : a ≤ d.val := by
        by_contra hlt
        have hlt' : d.val < a := Nat.lt_of_not_ge hlt
        have heq := ih d.val hlt' d.isLt
        have : g ⟨d.val, d.isLt⟩ = g ⟨a, ha⟩ := heq.symm.trans hd
        exact ne_of_lt hlt' (congrArg Fin.val (hg.injective this))
      have hfg : g ⟨a, ha⟩ ≤ f ⟨a, ha⟩ := hb ▸ hg.monotone (Fin.le_def.2 hle1)
      have hgf : f ⟨a, ha⟩ ≤ g ⟨a, ha⟩ := hd ▸ hf.monotone (Fin.le_def.2 hle2)
      exact le_antisymm hgf hfg
  funext ⟨a, ha⟩; exact hstep a ha

lemma inclIdx_face_eq_succAbove [DecidableEq Q] [DecidableLE Q] {k : ℕ} (c : Chain Q)
    (hc : c.dim = k + 1) (j : Fin (k + 2)) :
    (fun i : Fin (k + 1) ↦
      Fin.cast (by omega)
        (inclIdx (c.face_subset hc j)
          (Fin.cast (congrArg (· + 1) (c.face_dim hc j).symm) i))) =
    j.succAbove := by
  apply strictMono_fin_unique
  · intro a b hab
    exact (inclIdx_strictMono (c.face_subset hc j)) (Fin.lt_def.2 (Fin.lt_def.1 hab))
  · exact Fin.strictMono_succAbove j
  · ext x
    rw [Fin.range_succAbove]
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩ hx
      have hmem := ((c.face hc j).vert
        (Fin.cast (congrArg (· + 1) (c.face_dim hc j).symm) i)).mem
      have hidx : inclIdx (c.face_subset hc j)
          (Fin.cast (congrArg (· + 1) (c.face_dim hc j).symm) i) =
          Fin.cast (by omega) j := Fin.ext (by simpa using congrArg Fin.val hx)
      have hval : ((c.face hc j).vert
          (Fin.cast (congrArg (· + 1) (c.face_dim hc j).symm) i)).val =
          (c.vert (Fin.cast (by omega) j)).val := by
        simpa [inclIdx] using congrArg (fun a ↦ (c.vert a).val) hidx
      rw [hval] at hmem
      exact (Finset.mem_erase.1 hmem).1 rfl
    · intro hxj
      have hne : (c.vert (Fin.cast (by omega) x)).val ≠
          (c.vert (Fin.cast (by omega) j)).val := by
        intro heq
        exact hxj (Fin.ext (by simpa using congrArg Fin.val (c.vert.injective (ChainElem.ext heq))))
      have hmem : (c.vert (Fin.cast (by omega) x)).val ∈ (c.face hc j).1 :=
        Finset.mem_erase.2 ⟨hne, (c.vert _).mem⟩
      refine ⟨Fin.cast (congrArg (· + 1) (c.face_dim hc j)) ((c.face hc j).indexOf _ hmem), ?_⟩
      apply Fin.ext
      have hcast : Fin.cast (congrArg (· + 1) (c.face_dim hc j).symm)
          (Fin.cast (congrArg (· + 1) (c.face_dim hc j)) ((c.face hc j).indexOf _ hmem)) =
          (c.face hc j).indexOf _ hmem := by ext; rfl
      change (inclIdx (c.face_subset hc j) _).val = x.val
      rw [hcast]
      simp [inclIdx]

/-- Image of a chain under a monotone map `π : Q₁ →o Q₂` (automatically deduplicated). -/
@[expose] def map {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂] [DecidableEq Q₂]
    (π : Q₁ →o Q₂) (c : Chain Q₁) : Chain Q₂ :=
  ⟨c.1.image π, c.2.1.image π, by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rcases c.2.2 a ha b hb with hab | hba
    · exact Or.inl (π.monotone hab)
    · exact Or.inr (π.monotone hba)⟩

lemma map_id [DecidableEq Q] (c : Chain Q) : c.map OrderHom.id = c := Subtype.ext Finset.image_id

lemma map_comp {Q₁ Q₂ Q₃ : Type} [PartialOrder Q₁] [PartialOrder Q₂] [PartialOrder Q₃]
    [DecidableEq Q₂] [DecidableEq Q₃] (π₁ : Q₁ →o Q₂) (π₂ : Q₂ →o Q₃) (c : Chain Q₁) :
    (c.map π₁).map π₂ = c.map (π₂.comp π₁) :=
  Subtype.ext Finset.image_image

lemma map_minElem {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    (π : Q₁ →o Q₂) (c : Chain Q₁) : (c.map π).minElem = π c.minElem := by
  apply le_antisymm
  · exact (c.map π).minElem_le (Finset.mem_image_of_mem π c.minElem_mem)
  · obtain ⟨q, hq, hπq⟩ := Finset.mem_image.1 (c.map π).minElem_mem
    rw [← hπq]
    exact π.monotone (c.minElem_le hq)

/-- Induced vertex-index map `Fin (c.dim + 1) → Fin ((c.map π).dim + 1)`. -/
noncomputable def mapIdx {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    (π : Q₁ →o Q₂) (c : Chain Q₁) : Fin (c.dim + 1) → Fin ((c.map π).dim + 1) :=
  fun i ↦ (c.map π).indexOf (π (c.vert i).val) (Finset.mem_image_of_mem π (c.vert i).mem)

@[simp] lemma vert_mapIdx {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    (π : Q₁ →o Q₂) (c : Chain Q₁) (i : Fin (c.dim + 1)) :
    ((c.map π).vert (c.mapIdx π i)).val = π (c.vert i).val :=
  (c.map π).vert_indexOf (π (c.vert i).val) (Finset.mem_image_of_mem π (c.vert i).mem)

lemma mapIdx_id [DecidableEq Q] [DecidableLE Q] (c : Chain Q) :
    (fun i ↦ Fin.cast (congrArg (fun d : Chain Q ↦ d.dim + 1) c.map_id)
      (c.mapIdx OrderHom.id i)) = id := by
  funext i
  apply c.vert.injective; apply ChainElem.ext
  rw [vert_cast_eq c.map_id]
  exact vert_indexOf (c.map OrderHom.id) (OrderHom.id (c.vert i).val)
    (Finset.mem_image_of_mem OrderHom.id (c.vert i).mem)

lemma mapIdx_subset {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    (π : Q₁ →o Q₂) {c d : Chain Q₁} (h : d.1 ⊆ c.1) :
    c.mapIdx π ∘ inclIdx h = inclIdx (Finset.image_subset_image h) ∘ d.mapIdx π := by
  funext i
  apply (c.map π).vert.injective; apply ChainElem.ext
  dsimp only [Function.comp_apply]
  have hL : ((c.map π).vert (c.mapIdx π (inclIdx h i))).val = π (c.vert (inclIdx h i)).val :=
    vert_indexOf (c.map π) _ _
  have hR : ((c.map π).vert (inclIdx (Finset.image_subset_image h) (d.mapIdx π i))).val =
      ((d.map π).vert (d.mapIdx π i)).val :=
    vert_indexOf (c.map π) _ _
  rw [hL, hR]
  have hL2 : (c.vert (inclIdx h i)).val = (d.vert i).val := vert_indexOf c _ _
  have hR2 : ((d.map π).vert (d.mapIdx π i)).val = π (d.vert i).val := vert_indexOf (d.map π) _ _
  rw [hL2, hR2]

lemma mapIdx_comp {Q₁ Q₂ Q₃ : Type} [PartialOrder Q₁] [PartialOrder Q₂] [PartialOrder Q₃]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    [DecidableEq Q₃] [DecidableLE Q₃] (π₁ : Q₁ →o Q₂) (π₂ : Q₂ →o Q₃) (c : Chain Q₁) :
    (fun i ↦ Fin.cast (congrArg (fun d : Chain Q₃ ↦ d.dim + 1) (c.map_comp π₁ π₂))
      ((c.map π₁).mapIdx π₂ (c.mapIdx π₁ i))) = c.mapIdx (π₂.comp π₁) := by
  funext i
  apply (c.map (π₂.comp π₁)).vert.injective; apply ChainElem.ext
  rw [vert_cast_eq (c.map_comp π₁ π₂)]
  have h1 : (((c.map π₁).map π₂).vert ((c.map π₁).mapIdx π₂ (c.mapIdx π₁ i))).val =
      π₂ ((c.map π₁).vert (c.mapIdx π₁ i)).val :=
    vert_indexOf ((c.map π₁).map π₂) _ _
  have h2 : ((c.map π₁).vert (c.mapIdx π₁ i)).val = π₁ (c.vert i).val :=
    vert_indexOf (c.map π₁) _ _
  have h3 : ((c.map (π₂.comp π₁)).vert (c.mapIdx (π₂.comp π₁) i)).val =
      (π₂.comp π₁) (c.vert i).val :=
    vert_indexOf (c.map (π₂.comp π₁)) _ _
  rw [h1, h2, h3]; rfl

/-- Add the top element `⊤` to a chain `c` in a poset with `OrderTop`. -/
@[expose] def insertTop [DecidableEq Q] [OrderTop Q] (c : Chain Q) : Chain Q :=
  ⟨insert ⊤ c.1, ⟨⊤, Finset.mem_insert_self _ _⟩, by
    intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact Or.inr le_top
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact Or.inl le_top
      · exact c.2.2 a ha' b hb'⟩

lemma top_mem_insertTop [DecidableEq Q] [OrderTop Q] (c : Chain Q) : (⊤ : Q) ∈ (c.insertTop).1 :=
  Finset.mem_insert_self _ _

lemma subset_insertTop [DecidableEq Q] [OrderTop Q] (c : Chain Q) : c.1 ⊆ (c.insertTop).1 :=
  Finset.subset_insert _ _

lemma insertTop_minElem [DecidableEq Q] [DecidableLE Q] [OrderTop Q] (c : Chain Q) :
    (c.insertTop).minElem = c.minElem := by
  apply le_antisymm
  · exact minElem_le_of_subset c.subset_insertTop
  · rcases Finset.mem_insert.1 (c.insertTop).minElem_mem with h | h
    · rw [h]; exact le_top
    · exact c.minElem_le h

/-- Singleton chain `{q}`. -/
@[expose] def singleton (q : Q) : Chain Q :=
  ⟨{q}, Finset.singleton_nonempty q, by
    intro a ha b hb
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
    exact Or.inl le_rfl⟩

lemma singleton_dim (q : Q) : (singleton q).dim = 0 := by simp [dim, singleton]

lemma singleton_minElem [DecidableLE Q] (q : Q) : (singleton q).minElem = q :=
  Finset.mem_singleton.1 (singleton q).minElem_mem

lemma singleton_top_subset_insertTop [DecidableEq Q] [OrderTop Q] (c : Chain Q) :
    (singleton (⊤ : Q)).1 ⊆ (c.insertTop).1 := by
  intro x hx
  rw [Finset.mem_singleton.1 hx]
  exact Finset.mem_insert_self _ _

lemma insertTop_subset_insertTop [DecidableEq Q] [OrderTop Q] {d c : Chain Q} (h : d.1 ⊆ c.1) :
    (d.insertTop).1 ⊆ (c.insertTop).1 :=
  Finset.insert_subset_insert ⊤ h

lemma indexOf_top_eq_last [DecidableEq Q] [DecidableLE Q] [OrderTop Q] (c : Chain Q) :
    (c.insertTop).indexOf ⊤ c.top_mem_insertTop = Fin.last (c.insertTop).dim := by
  apply le_antisymm (Fin.le_last _)
  rw [← (c.insertTop).vert_le_vert_iff, vert_indexOf]
  exact le_top

end Chain

end Chains

end CategoryTheory.SimplicialObject.BoorsReedy
