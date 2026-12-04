/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Lower Barrier Cones, Copositivity, and Sublevel Compactness

The lower barrier cone of a subset `C` of a real topological vector space consists of those
continuous linear functionals `c : StrongDual ℝ Y` that are bounded below on `C`. Every
functional in the lower barrier cone of a nonempty set `C` is copositive on its recession cone
`Set.recessionCone ℝ C`, and in finite dimensions the closure of the lower barrier cone of a
nonempty closed convex set equals the set of all functionals copositive on `Set.recessionCone ℝ C`.
Strict copositivity on the recession cone yields compact sublevel sets and global attainment on
`C`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Convex.lowerBarrierCone`: the lower barrier cone
  `{c : StrongDual ℝ Y | BddBelow (c '' C)}`.
- `PaperLib.Convex.IsCopositiveOn`: copositivity of a continuous linear functional on a set `K`
  (`∀ d ∈ K, 0 ≤ c d`).
- `PaperLib.Convex.IsStrictlyCopositiveOn`: strict copositivity of a continuous linear functional
  on a set `K` (`∀ d ∈ K, d ≠ 0 → 0 < c d`).

## Main results

- Basic cone and monotonicity API for `PaperLib.Convex.lowerBarrierCone`:
  `PaperLib.Convex.lowerBarrierCone_def`, `PaperLib.Convex.mem_lowerBarrierCone_iff`,
  `PaperLib.Convex.mem_lowerBarrierCone_iff_exists_le`, `PaperLib.Convex.lowerBarrierCone_empty`,
  `PaperLib.Convex.zero_mem_lowerBarrierCone`, `PaperLib.Convex.add_mem_lowerBarrierCone`,
  `PaperLib.Convex.smul_mem_lowerBarrierCone_of_nonneg`, `PaperLib.Convex.convex_lowerBarrierCone`,
  `PaperLib.Convex.lowerBarrierCone_anti`, and
  `PaperLib.Convex.lowerBarrierCone_eq_univ_of_isBounded`.
- Copositivity API and recession-cone inclusion:
  `PaperLib.Convex.isCopositiveOn_def`, `PaperLib.Convex.isCopositiveOn_iff`,
  `PaperLib.Convex.isStrictlyCopositiveOn_def`, `PaperLib.Convex.isStrictlyCopositiveOn_iff`,
  `PaperLib.Convex.IsStrictlyCopositiveOn.isCopositiveOn`, `PaperLib.Convex.isCopositiveOn_mono`,
  `PaperLib.Convex.isStrictlyCopositiveOn_mono`, `PaperLib.Convex.isClosed_setOf_isCopositiveOn`,
  and `PaperLib.Convex.lowerBarrierCone_subset_isCopositiveOn_recessionCone`.
- `PaperLib.Convex.closure_lowerBarrierCone_eq`: in a finite-dimensional real normed space, the
  closure of `PaperLib.Convex.lowerBarrierCone C` for a nonempty closed convex set `C` equals the
  cone of functionals copositive on `Set.recessionCone ℝ C`.
- `PaperLib.Convex.isCompact_sublevel_of_isStrictlyCopositiveOn`,
  `PaperLib.Convex.exists_isMinOn_of_isStrictlyCopositiveOn`,
  `PaperLib.Convex.mem_lowerBarrierCone_of_isStrictlyCopositiveOn`,
  `PaperLib.Convex.bddBelow_image_of_isStrictlyCopositiveOn`: strict copositivity on the recession
  cone of a closed convex set in finite dimension implies compact sublevels, attainment (when
  `C.Nonempty`), membership in `PaperLib.Convex.lowerBarrierCone C`, and `BddBelow (c '' C)`.
- `PaperLib.Convex.exists_mem_closure_lowerBarrierCone_notMem_lowerBarrierCone`,
  `PaperLib.Convex.exists_isStrictlyCopositiveOn_and_boundary_noncompact_sublevel`: concrete
  separation witnesses on `EuclideanSpace ℝ (Fin 2)` separating the lower barrier cone from its
  closure and strict copositivity from boundary copositivity.

## References

- R. T. Rockafellar, *Level Sets and Continuity of Conjugate Convex Functions*,
  Transactions of the American Mathematical Society 123 (1966), no. 1, 46–63.
  DOI: `10.1090/s0002-9947-1966-0192318-x`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970.
  ISBN: `0-691-08069-0`, DOI: `10.1515/9781400873173`.
- A. Auslender, R. Cominetti, and J.-P. Crouzeix, *Convex Functions with Unbounded Level Sets
  and Applications to Duality Theory*, SIAM Journal on Optimization 3 (1993), no. 4, 669–687.
  DOI: `10.1137/0803034`.
- A. Auslender and Marc Teboulle, *Asymptotic Cones and Functions in Optimization and Variational
  Inequalities*, Springer-Verlag, New York, 2003. DOI: `10.1007/b97594`.
-/

public section

open Filter Metric Set Topology

namespace PaperLib.Convex

/-! ### 1. Lower barrier cone -/

section LowerBarrierCone

variable {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- The *lower barrier cone* of `C : Set Y`, consisting of continuous linear functionals
`c : StrongDual ℝ Y` that are bounded below on `C`. -/
def lowerBarrierCone (C : Set Y) : Set (StrongDual ℝ Y) :=
  {c | BddBelow (c '' C)}

/-- Definitional characterization of `PaperLib.Convex.lowerBarrierCone`. -/
theorem lowerBarrierCone_def (C : Set Y) :
    lowerBarrierCone C = {c : StrongDual ℝ Y | BddBelow (c '' C)} := by
  rw [lowerBarrierCone]

/-- Membership in `PaperLib.Convex.lowerBarrierCone C` means `c '' C` is bounded below. -/
@[simp, grind =]
theorem mem_lowerBarrierCone_iff {C : Set Y} {c : StrongDual ℝ Y} :
    c ∈ lowerBarrierCone C ↔ BddBelow (c '' C) := by
  rw [lowerBarrierCone]
  rfl

/-- Explicit lower-bound characterization of membership in
`PaperLib.Convex.lowerBarrierCone C`. -/
theorem mem_lowerBarrierCone_iff_exists_le {C : Set Y} {c : StrongDual ℝ Y} :
    c ∈ lowerBarrierCone C ↔ ∃ m : ℝ, ∀ x ∈ C, m ≤ c x := by
  simp only [mem_lowerBarrierCone_iff, bddBelow_def, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- The lower barrier cone of the empty set is the entire dual space. -/
@[simp]
theorem lowerBarrierCone_empty :
    lowerBarrierCone (∅ : Set Y) = Set.univ := by
  ext c
  simp

/-- The zero functional always belongs to `PaperLib.Convex.lowerBarrierCone C`. -/
theorem zero_mem_lowerBarrierCone (C : Set Y) :
    (0 : StrongDual ℝ Y) ∈ lowerBarrierCone C := by
  rw [mem_lowerBarrierCone_iff_exists_le]
  exact ⟨0, fun _ _ ↦ le_rfl⟩

/-- `PaperLib.Convex.lowerBarrierCone C` is closed under addition. -/
theorem add_mem_lowerBarrierCone {C : Set Y} {c₁ c₂ : StrongDual ℝ Y}
    (hc₁ : c₁ ∈ lowerBarrierCone C) (hc₂ : c₂ ∈ lowerBarrierCone C) :
    c₁ + c₂ ∈ lowerBarrierCone C := by
  obtain ⟨m₁, hm₁⟩ := mem_lowerBarrierCone_iff_exists_le.mp hc₁
  obtain ⟨m₂, hm₂⟩ := mem_lowerBarrierCone_iff_exists_le.mp hc₂
  rw [mem_lowerBarrierCone_iff_exists_le]
  exact ⟨m₁ + m₂, fun x hx ↦ add_le_add (hm₁ x hx) (hm₂ x hx)⟩

/-- `PaperLib.Convex.lowerBarrierCone C` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_lowerBarrierCone_of_nonneg {C : Set Y} {c : StrongDual ℝ Y} {t : ℝ}
    (ht : 0 ≤ t) (hc : c ∈ lowerBarrierCone C) :
    t • c ∈ lowerBarrierCone C := by
  obtain ⟨m, hm⟩ := mem_lowerBarrierCone_iff_exists_le.mp hc
  rw [mem_lowerBarrierCone_iff_exists_le]
  exact ⟨t * m, fun x hx ↦ mul_le_mul_of_nonneg_left (hm x hx) ht⟩

/-- `PaperLib.Convex.lowerBarrierCone C` is a convex subset of `StrongDual ℝ Y`. -/
theorem convex_lowerBarrierCone (C : Set Y) :
    Convex ℝ (lowerBarrierCone C) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb _
  exact add_mem_lowerBarrierCone (smul_mem_lowerBarrierCone_of_nonneg ha hc₁)
    (smul_mem_lowerBarrierCone_of_nonneg hb hc₂)

/-- `PaperLib.Convex.lowerBarrierCone` is antitone with respect to set inclusion. -/
theorem lowerBarrierCone_anti {C₁ C₂ : Set Y} (hC : C₁ ⊆ C₂) :
    lowerBarrierCone C₂ ⊆ lowerBarrierCone C₁ := by
  intro c hc
  exact hc.mono (Set.image_mono hC)

end LowerBarrierCone

section BoundedBarrierCone

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every continuous linear functional is bounded below on a bounded set, so the lower barrier
cone of a bounded set in a real seminormed space is the whole strong dual. -/
theorem lowerBarrierCone_eq_univ_of_isBounded {C : Set Y} (hC : Bornology.IsBounded C) :
    lowerBarrierCone C = Set.univ := by
  ext c
  simp only [mem_univ, iff_true]
  rw [mem_lowerBarrierCone_iff_exists_le]
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  refine ⟨-(‖c‖ * R), fun x hx ↦ ?_⟩
  have hle : ‖c x‖ ≤ ‖c‖ * R :=
    (c.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg c))
  rw [Real.norm_eq_abs] at hle
  linarith [neg_le_abs (c x), abs_le.mp hle]

end BoundedBarrierCone

/-! ### 2. Copositivity and strict copositivity -/

section Copositive

variable {Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- A functional `c : StrongDual ℝ Y` is *copositive* on `K : Set Y` if `0 ≤ c d` for every
`d ∈ K`. -/
def IsCopositiveOn (K : Set Y) (c : StrongDual ℝ Y) : Prop :=
  ∀ d ∈ K, 0 ≤ c d

/-- Definitional unfolding of `PaperLib.Convex.IsCopositiveOn`. -/
theorem isCopositiveOn_def (K : Set Y) (c : StrongDual ℝ Y) :
    IsCopositiveOn K c = (∀ d ∈ K, 0 ≤ c d) := by
  rw [IsCopositiveOn]

/-- Characterization of `PaperLib.Convex.IsCopositiveOn`. -/
@[grind =]
theorem isCopositiveOn_iff {K : Set Y} {c : StrongDual ℝ Y} :
    IsCopositiveOn K c ↔ ∀ d ∈ K, 0 ≤ c d := by
  rw [IsCopositiveOn]

/-- A functional `c : StrongDual ℝ Y` is *strictly copositive* on `K : Set Y` if `0 < c d` for
every nonzero `d ∈ K`. -/
def IsStrictlyCopositiveOn (K : Set Y) (c : StrongDual ℝ Y) : Prop :=
  ∀ d ∈ K, d ≠ 0 → 0 < c d

/-- Definitional unfolding of `PaperLib.Convex.IsStrictlyCopositiveOn`. -/
theorem isStrictlyCopositiveOn_def (K : Set Y) (c : StrongDual ℝ Y) :
    IsStrictlyCopositiveOn K c = (∀ d ∈ K, d ≠ 0 → 0 < c d) := by
  rw [IsStrictlyCopositiveOn]

/-- Characterization of `PaperLib.Convex.IsStrictlyCopositiveOn`. -/
@[grind =]
theorem isStrictlyCopositiveOn_iff {K : Set Y} {c : StrongDual ℝ Y} :
    IsStrictlyCopositiveOn K c ↔ ∀ d ∈ K, d ≠ 0 → 0 < c d := by
  rw [IsStrictlyCopositiveOn]

/-- Strict copositivity implies copositivity. -/
theorem IsStrictlyCopositiveOn.isCopositiveOn {K : Set Y} {c : StrongDual ℝ Y}
    (hc : IsStrictlyCopositiveOn K c) : IsCopositiveOn K c := by
  intro d hd
  by_cases hd0 : d = 0
  · simp [hd0]
  · exact (hc d hd hd0).le

/-- Copositivity is antitone in the cone/set argument. -/
theorem isCopositiveOn_mono {K₁ K₂ : Set Y} {c : StrongDual ℝ Y}
    (hK : K₁ ⊆ K₂) (hc : IsCopositiveOn K₂ c) : IsCopositiveOn K₁ c :=
  fun d hd ↦ hc d (hK hd)

/-- Strict copositivity is antitone in the cone/set argument. -/
theorem isStrictlyCopositiveOn_mono {K₁ K₂ : Set Y} {c : StrongDual ℝ Y}
    (hK : K₁ ⊆ K₂) (hc : IsStrictlyCopositiveOn K₂ c) : IsStrictlyCopositiveOn K₁ c :=
  fun d hd hd0 ↦ hc d (hK hd) hd0

/-- Every functional in the lower barrier cone of a nonempty set `C` is copositive on
`Set.recessionCone ℝ C`. Nonemptiness of `C` is essential, as `Set.recessionCone ℝ ∅ = ⊤` while
`PaperLib.Convex.lowerBarrierCone ∅ = Set.univ`. -/
theorem lowerBarrierCone_subset_isCopositiveOn_recessionCone {C : Set Y} (hC : C.Nonempty) :
    lowerBarrierCone C ⊆
      {c : StrongDual ℝ Y | IsCopositiveOn (Set.recessionCone ℝ C : Set Y) c} := by
  intro c hc d hd
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨m, hm⟩ := mem_lowerBarrierCone_iff_exists_le.mp hc
  by_contra hneg
  have hcd : c d < 0 := lt_of_not_ge hneg
  let t : ℝ := (c x₀ - m + 1) / (-c d)
  have hxm : 0 ≤ c x₀ - m + 1 := by linarith [hm x₀ hx₀]
  have ht : 0 ≤ t := div_nonneg hxm (neg_pos.mpr hcd).le
  have hmem : x₀ + t • d ∈ C := (Set.mem_recessionCone.mp hd) x₀ hx₀ t ht
  have hle : m ≤ c (x₀ + t • d) := hm (x₀ + t • d) hmem
  have heval : c (x₀ + t • d) = c x₀ + t * c d := by
    simp only [map_add, map_smul, smul_eq_mul]
  have hmul : t * c d = -(c x₀ - m + 1) := by
    dsimp [t]
    have hne : (-c d) ≠ 0 := (neg_pos.mpr hcd).ne'
    calc
      (c x₀ - m + 1) / (-c d) * c d = -((c x₀ - m + 1) / (-c d) * (-c d)) := by ring
      _ = -(c x₀ - m + 1) := by rw [div_mul_cancel₀ _ hne]
  linarith

end Copositive

section CopositiveTopology

variable {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y] [ContinuousSMul ℝ Y]

/-- The set of functionals copositive on any `K : Set Y` is closed in `StrongDual ℝ Y`. -/
theorem isClosed_setOf_isCopositiveOn (K : Set Y) :
    IsClosed {c : StrongDual ℝ Y | IsCopositiveOn K c} := by
  have hEq :
      {c : StrongDual ℝ Y | IsCopositiveOn K c} = ⋂ d ∈ K, {c : StrongDual ℝ Y | 0 ≤ c d} := by
    ext c
    simp [isCopositiveOn_iff]
  rw [hEq]
  exact isClosed_biInter fun d _ ↦ isClosed_le continuous_const (continuous_eval_const d)

end CopositiveTopology

/-! ### 3. Closure of the lower barrier cone and compact sublevels -/

section FiniteDimensional

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma exists_eval_eq_strongDual_dual (Φ : StrongDual ℝ (StrongDual ℝ Y)) :
    ∃ d : Y, ∀ c : StrongDual ℝ Y, c d = Φ c := by
  let ψ : Module.Dual ℝ (Module.Dual ℝ Y) :=
    Φ.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  refine ⟨(Module.evalEquiv ℝ Y).symm ψ, fun c ↦ ?_⟩
  change c.toLinearMap ((Module.evalEquiv ℝ Y).symm ψ) = Φ c
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

/-- **Closure of the lower barrier cone**: for a nonempty closed convex set `C` in a
finite-dimensional real normed space, the closure of `PaperLib.Convex.lowerBarrierCone C` is the
cone of continuous linear functionals copositive on `Set.recessionCone ℝ C`. -/
theorem closure_lowerBarrierCone_eq {C : Set Y} (hconv : Convex ℝ C) (hclosed : IsClosed C)
    (hne : C.Nonempty) :
    closure (lowerBarrierCone C) =
      {c : StrongDual ℝ Y | IsCopositiveOn (Set.recessionCone ℝ C : Set Y) c} := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal
      (lowerBarrierCone_subset_isCopositiveOn_recessionCone hne)
      (isClosed_setOf_isCopositiveOn _)
  · intro c hc
    by_contra hcnot
    obtain ⟨Φ, u, hΦc, hΦB⟩ := geometric_hahn_banach_point_closed
      (convex_lowerBarrierCone C).closure isClosed_closure hcnot
    have hu_neg : u < 0 := by
      have h0 : (0 : StrongDual ℝ Y) ∈ closure (lowerBarrierCone C) :=
        subset_closure (zero_mem_lowerBarrierCone C)
      simpa using hΦB 0 h0
    have hΦ_nonneg : ∀ c' ∈ lowerBarrierCone C, 0 ≤ Φ c' := by
      intro c' hc'
      by_contra hneg
      have hΦc' : Φ c' < 0 := lt_of_not_ge hneg
      let t : ℝ := (1 - u) / (-Φ c')
      have ht : 0 ≤ t := div_nonneg (by linarith) (neg_pos.mpr hΦc').le
      have hmem : t • c' ∈ closure (lowerBarrierCone C) :=
        subset_closure (smul_mem_lowerBarrierCone_of_nonneg ht hc')
      have hlt := hΦB (t • c') hmem
      have hval : Φ (t • c') = u - 1 := by
        rw [map_smul, smul_eq_mul]
        dsimp [t]
        have hne_c' : (-Φ c') ≠ 0 := (neg_pos.mpr hΦc').ne'
        calc
          (1 - u) / (-Φ c') * Φ c' = -((1 - u) / (-Φ c') * (-Φ c')) := by ring
          _ = -(1 - u) := by rw [div_mul_cancel₀ _ hne_c']
          _ = u - 1 := by ring
      linarith
    obtain ⟨d, hd_eq⟩ := exists_eval_eq_strongDual_dual Φ
    have hd_rec : d ∈ Set.recessionCone ℝ C := by
      rw [Set.mem_recessionCone]
      intro x₀ hx₀ t ht
      by_contra hxnot
      obtain ⟨c', v, hc'x, hc'C⟩ := geometric_hahn_banach_point_closed hconv hclosed hxnot
      have hc'mem : c' ∈ lowerBarrierCone C :=
        mem_lowerBarrierCone_iff_exists_le.mpr ⟨v, fun b hb ↦ (hc'C b hb).le⟩
      have hc'd_nonneg : 0 ≤ c' d := by
        rw [hd_eq c']
        exact hΦ_nonneg c' hc'mem
      have hv_lt : v < c' x₀ := hc'C x₀ hx₀
      have hlt_v : c' x₀ + t * c' d < v := by
        simpa [map_add, map_smul, smul_eq_mul] using hc'x
      have hmul : t * c' d < 0 := by linarith
      exact not_lt_of_ge (mul_nonneg ht hc'd_nonneg) hmul
    have hcd_nonneg : 0 ≤ c d := hc d hd_rec
    have hcd_neg : c d < 0 := by
      rw [hd_eq c]
      exact hΦc.trans hu_neg
    linarith

end FiniteDimensional

section NormedRay

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma mem_recessionCone_of_ray_mem {C : Set Y} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {x₀ w : Y} (hx₀ : x₀ ∈ C)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∈ C) : w ∈ Set.recessionCone ℝ C := by
  change w ∈ (Set.recessionCone ℝ C : Set Y)
  rw [hconv.recessionCone_eq_asymptoticCone hclosed ⟨x₀, hx₀⟩, mem_asymptoticCone_iff]
  refine (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds w).asymptoticNhds_vadd_const x₀
    |>.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using hray t ht

end NormedRay

section FiniteDimensional

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma exists_nonzero_recession_of_not_isBounded {K : Set Y} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hne : K.Nonempty) (hunbdd : ¬ Bornology.IsBounded K) :
    ∃ w ∈ Set.recessionCone ℝ K, w ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∀ k : ℕ, ∃ x ∈ K, (k : ℝ) + 1 ≤ ‖x - x₀‖ := fun k ↦ by
    by_contra hle
    push Not at hle
    apply hunbdd
    exact (Metric.isBounded_closedBall (x := x₀) (r := (k : ℝ) + 1)).subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hle x hx).le
  choose seq hseqK hseqNorm using hex
  let u : ℕ → Y := fun k ↦ ‖seq k - x₀‖⁻¹ • (seq k - x₀)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : Y) 1 := fun k ↦ by
    have hpos : 0 < ‖seq k - x₀‖ := lt_of_lt_of_le (by positivity) (hseqNorm k)
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hwSphere, φ, hφmono, hφtend⟩ := (isCompact_sphere (0 : Y) 1).isSeqCompact hu_mem
  refine ⟨w, mem_recessionCone_of_ray_mem hconv hclosed hx₀ fun t ht ↦ ?_,
    fun h0 ↦ by simp [h0] at hwSphere⟩
  refine hclosed.mem_of_tendsto (tendsto_const_nhds.add (hφtend.const_smul t)) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil t)] with k hk
  have htk : t ≤ ‖seq (φ k) - x₀‖ := by
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have h2 : (Nat.ceil t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h3 : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφmono.id_le k)
    linarith [hseqNorm (φ k)]
  have hpos : 0 < ‖seq (φ k) - x₀‖ := lt_of_lt_of_le (by positivity) (hseqNorm (φ k))
  set a : ℝ := t / ‖seq (φ k) - x₀‖
  change x₀ + t • u (φ k) ∈ K
  rw [show x₀ + t • u (φ k) = (1 - a) • x₀ + a • seq (φ k) by
    dsimp [u, a]
    rw [smul_smul, div_eq_mul_inv]
    module]
  exact hconv hx₀ (hseqK (φ k)) (by linarith [(div_le_one hpos).mpr htk])
    (div_nonneg ht hpos.le) (by ring)

/-- For a closed convex set `C` in a finite-dimensional real normed space, if `c : StrongDual ℝ Y`
is strictly copositive on `Set.recessionCone ℝ C`, then every sublevel set `{x ∈ C | c x ≤ α}`
is compact. -/
theorem isCompact_sublevel_of_isStrictlyCopositiveOn {C : Set Y} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {c : StrongDual ℝ Y}
    (hc : IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set Y) c) (α : ℝ) :
    IsCompact {x ∈ C | c x ≤ α} := by
  let S : Set Y := {x ∈ C | c x ≤ α}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · change IsCompact S
    rw [hS_empty]
    exact isCompact_empty
  · have hS_closed : IsClosed S :=
      hclosed.inter (isClosed_le c.continuous continuous_const)
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * c x ≤ a * α := mul_le_mul_of_nonneg_left hx.2 ha
      have h2 : b * c y ≤ b * α := mul_le_mul_of_nonneg_left hy.2 hb
      linarith [show a * α + b * α = α by rw [← add_mul, hab, one_mul]]
    have hS_bdd : Bornology.IsBounded S := by
      by_contra hunbdd
      obtain ⟨d, hdS, hd0⟩ :=
        exists_nonzero_recession_of_not_isBounded hS_conv hS_closed hS_ne hunbdd
      obtain ⟨x₀, hx₀S⟩ := hS_ne
      have hdC : d ∈ Set.recessionCone ℝ C :=
        mem_recessionCone_of_ray_mem hconv hclosed hx₀S.1 fun t ht ↦
          ((Set.mem_recessionCone.mp hdS) x₀ hx₀S t ht).1
      have hcd_pos : 0 < c d := hc d hdC hd0
      let t : ℝ := (α - c x₀ + 1) / c d
      have hax : 0 ≤ α - c x₀ + 1 := by linarith [hx₀S.2]
      have ht : 0 ≤ t := div_nonneg hax hcd_pos.le
      have hmem : x₀ + t • d ∈ S := (Set.mem_recessionCone.mp hdS) x₀ hx₀S t ht
      have hle : c (x₀ + t • d) ≤ α := hmem.2
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hmul : t * c d = α - c x₀ + 1 := by
        dsimp [t]
        exact div_mul_cancel₀ _ hcd_pos.ne'
      linarith
    exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

/-- For a nonempty closed convex set `C` in a finite-dimensional real normed space, every
functional `c : StrongDual ℝ Y` that is strictly copositive on `Set.recessionCone ℝ C` attains
its minimum on `C`. -/
theorem exists_isMinOn_of_isStrictlyCopositiveOn {C : Set Y} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) (hne : C.Nonempty) {c : StrongDual ℝ Y}
    (hc : IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set Y) c) :
    ∃ x ∈ C, IsMinOn c C x := by
  obtain ⟨x₀, hx₀⟩ := hne
  let S : Set Y := {x ∈ C | c x ≤ c x₀}
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hS_comp : IsCompact S :=
    isCompact_sublevel_of_isStrictlyCopositiveOn hconv hclosed hc (c x₀)
  obtain ⟨x, hxS, hx_min⟩ := hS_comp.exists_isMinOn hS_ne c.continuous.continuousOn
  refine ⟨x, hxS.1, fun y hy ↦ ?_⟩
  by_cases hyS : c y ≤ c x₀
  · exact hx_min ⟨hy, hyS⟩
  · exact hxS.2.trans (le_of_not_ge hyS)

/-- For a closed convex set `C` in a finite-dimensional real normed space, every functional
strictly copositive on `Set.recessionCone ℝ C` lies in `PaperLib.Convex.lowerBarrierCone C` (in
particular, `BddBelow (c '' C)`). -/
theorem mem_lowerBarrierCone_of_isStrictlyCopositiveOn {C : Set Y} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {c : StrongDual ℝ Y}
    (hc : IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set Y) c) :
    c ∈ lowerBarrierCone C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨x, -, hx⟩ := exists_isMinOn_of_isStrictlyCopositiveOn hconv hclosed hne hc
    exact mem_lowerBarrierCone_iff_exists_le.mpr ⟨c x, fun y hy ↦ hx hy⟩

/-- For a closed convex set `C` in a finite-dimensional real normed space, every functional
strictly copositive on `Set.recessionCone ℝ C` is bounded below on `C`. -/
theorem bddBelow_image_of_isStrictlyCopositiveOn {C : Set Y} (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {c : StrongDual ℝ Y}
    (hc : IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set Y) c) :
    BddBelow (c '' C) :=
  mem_lowerBarrierCone_iff.mp (mem_lowerBarrierCone_of_isStrictlyCopositiveOn hconv hclosed hc)

end FiniteDimensional

/-! ### 4. Separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma sqrt_concave_combo {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : 2 * (Real.sqrt x * Real.sqrt y) ≤ x + y := by
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
  calc
    (a * Real.sqrt x + b * Real.sqrt y) ^ 2
        = a ^ 2 * (Real.sqrt x) ^ 2 + a * b * (2 * (Real.sqrt x * Real.sqrt y)) +
          b ^ 2 * (Real.sqrt y) ^ 2 := by ring
    _ ≤ a ^ 2 * x + a * b * (x + y) + b ^ 2 * y := by
          rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
          nlinarith [mul_nonneg ha hb]
    _ = (a + b) * (a * x + b * y) := by ring
    _ = a * x + b * y := by rw [hab, one_mul]

private lemma convex_sqrtEpigraph :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1} := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_⟩
  have hconc := sqrt_concave_combo hp.1 hq.1 ha hb hab
  have h1 : a * (-Real.sqrt (p.ofLp 0)) ≤ a * p.ofLp 1 := mul_le_mul_of_nonneg_left hp.2 ha
  have h2 : b * (-Real.sqrt (q.ofLp 0)) ≤ b * q.ofLp 1 := mul_le_mul_of_nonneg_left hq.2 hb
  change -Real.sqrt (a * p.ofLp 0 + b * q.ofLp 0) ≤ a * p.ofLp 1 + b * q.ofLp 1
  linarith

private lemma isClosed_sqrtEpigraph :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1} := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ _).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ _).continuous
  exact (isClosed_le continuous_const h0).inter
    (isClosed_le (Real.continuous_sqrt.comp h0).neg h1)

private lemma mem_recessionCone_sqrtEpigraph_iff (d : EuclideanSpace ℝ (Fin 2)) :
    d ∈ Set.recessionCone ℝ {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1} ↔
      0 ≤ d.ofLp 0 ∧ 0 ≤ d.ofLp 1 := by
  constructor
  · intro hd
    have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1} := by
      simp
    have hd1 := (Set.mem_recessionCone.mp hd) 0 h0mem 1 zero_le_one
    have hd0_nonneg : 0 ≤ d.ofLp 0 := by
      simpa using hd1.1
    refine ⟨hd0_nonneg, ?_⟩
    by_contra hneg
    have hd1_neg : d.ofLp 1 < 0 := lt_of_not_ge hneg
    let t : ℝ := (d.ofLp 0 + 1) / (d.ofLp 1) ^ 2
    have hsq_pos : 0 < (d.ofLp 1) ^ 2 := sq_pos_of_ne_zero hd1_neg.ne
    have ht_pos : 0 < t := div_pos (by linarith) hsq_pos
    have hmem := (Set.mem_recessionCone.mp hd) 0 h0mem t ht_pos.le
    have hsqrt : t * (-d.ofLp 1) ≤ Real.sqrt (t * d.ofLp 0) := by
      have hmem1 : -Real.sqrt (t * d.ofLp 0) ≤ t * d.ofLp 1 := by
        simpa using hmem.2
      linarith
    have hsq_le : (t * (-d.ofLp 1)) ^ 2 ≤ t * d.ofLp 0 := by
      calc
        (t * (-d.ofLp 1)) ^ 2 ≤ (Real.sqrt (t * d.ofLp 0)) ^ 2 := by
          have hlow : -(Real.sqrt (t * d.ofLp 0)) ≤ t * (-d.ofLp 1) := by
            linarith [Real.sqrt_nonneg (t * d.ofLp 0), mul_pos ht_pos (neg_pos.mpr hd1_neg)]
          exact sq_le_sq' hlow hsqrt
        _ = t * d.ofLp 0 := Real.sq_sqrt (mul_nonneg ht_pos.le hd0_nonneg)
    have hdiv : t * (d.ofLp 1) ^ 2 ≤ d.ofLp 0 := by
      have hfactor : t * (t * (d.ofLp 1) ^ 2) ≤ t * d.ofLp 0 := by
        calc
          t * (t * (d.ofLp 1) ^ 2) = (t * (-d.ofLp 1)) ^ 2 := by ring
          _ ≤ t * d.ofLp 0 := hsq_le
      exact le_of_mul_le_mul_left hfactor ht_pos
    have heq : t * (d.ofLp 1) ^ 2 = d.ofLp 0 + 1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ hsq_pos.ne'
    linarith
  · rintro ⟨hd0, hd1⟩
    rw [Set.mem_recessionCone]
    intro p hp t ht
    refine ⟨add_nonneg hp.1 (mul_nonneg ht hd0), ?_⟩
    have hmono : Real.sqrt (p.ofLp 0) ≤ Real.sqrt (p.ofLp 0 + t * d.ofLp 0) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg ht hd0))
    have hmul : 0 ≤ t * d.ofLp 1 := mul_nonneg ht hd1
    change -Real.sqrt (p.ofLp 0 + t * d.ofLp 0) ≤ p.ofLp 1 + t * d.ofLp 1
    linarith [hp.2]

/-- **Witness 1 (barrier cone vs. its closure)**: for the nonempty closed convex set
`C = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1}`, the
coordinate functional `c = EuclideanSpace.proj 1` (representing `(0, 1)`) is copositive on
`Set.recessionCone ℝ C` and therefore lies in `closure (PaperLib.Convex.lowerBarrierCone C)`, yet
fails to lie in `PaperLib.Convex.lowerBarrierCone C` (it is unbounded below on `C`). -/
theorem exists_mem_closure_lowerBarrierCone_notMem_lowerBarrierCone :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (c : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      C = {p | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1} ∧
      c = EuclideanSpace.proj (1 : Fin 2) ∧
      Convex ℝ C ∧ IsClosed C ∧ C.Nonempty ∧
      c ∈ closure (lowerBarrierCone C) ∧
      IsCopositiveOn (Set.recessionCone ℝ C : Set _) c ∧
      c ∉ lowerBarrierCone C := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1}
  let c : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
  have hne : C.Nonempty := ⟨0, by simp [C]⟩
  have hcop : IsCopositiveOn (Set.recessionCone ℝ C : Set _) c := by
    intro d hd
    exact ((mem_recessionCone_sqrtEpigraph_iff d).mp hd).2
  have hclos : c ∈ closure (lowerBarrierCone C) := by
    rw [closure_lowerBarrierCone_eq convex_sqrtEpigraph isClosed_sqrtEpigraph hne]
    exact hcop
  have hnot : c ∉ lowerBarrierCone C := by
    rw [mem_lowerBarrierCone_iff_exists_le]
    rintro ⟨m, hm⟩
    let t : ℝ := max 0 (-m + 1)
    have ht : 0 ≤ t := le_max_left _ _
    let p : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) (t ^ 2) + EuclideanSpace.single (1 : Fin 2) (-t)
    have hp0 : p.ofLp 0 = t ^ 2 := by
      simp [p]
    have hp1 : p.ofLp 1 = -t := by
      simp [p]
    have hpC : p ∈ C := by
      refine ⟨hp0 ▸ sq_nonneg t, ?_⟩
      rw [hp0, hp1, Real.sqrt_sq ht]
    have hle : m ≤ c p := hm p hpC
    have hcp : c p = -t := hp1
    linarith [le_max_right (0 : ℝ) (-m + 1)]
  exact ⟨C, c, rfl, rfl, convex_sqrtEpigraph, isClosed_sqrtEpigraph, hne, hclos, hcop, hnot⟩

/-- **Witness 2 (strict copositivity vs. boundary copositivity)**: on the closed convex set
`C = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1}`, the
functional `(1, 1)` is strictly copositive on `Set.recessionCone ℝ C` (giving compact sublevels
for every threshold and global attainment on `C`), whereas the boundary functional `(1, 0)` lies
in `PaperLib.Convex.lowerBarrierCone C` and is copositive on `Set.recessionCone ℝ C`, yet fails
strict copositivity and has a noncompact `0`-sublevel set. -/
theorem exists_isStrictlyCopositiveOn_and_boundary_noncompact_sublevel :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (cStrict cBdry : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      Convex ℝ C ∧ IsClosed C ∧ C.Nonempty ∧
      IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set _) cStrict ∧
      (∀ α : ℝ, IsCompact {x ∈ C | cStrict x ≤ α}) ∧
      (∃ x ∈ C, IsMinOn cStrict C x) ∧
      cBdry ∈ lowerBarrierCone C ∧
      IsCopositiveOn (Set.recessionCone ℝ C : Set _) cBdry ∧
      ¬ IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set _) cBdry ∧
      ¬ IsCompact {x ∈ C | cBdry x ≤ 0} := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 ≤ p.ofLp 0 ∧ -Real.sqrt (p.ofLp 0) ≤ p.ofLp 1}
  let cStrict : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
  let cBdry : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.proj (0 : Fin 2)
  have hne : C.Nonempty := ⟨0, by simp [C]⟩
  have hstrict : IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set _) cStrict := by
    intro d hd hd0
    have hd_coords := (mem_recessionCone_sqrtEpigraph_iff d).mp hd
    have hne_coords : d.ofLp 0 ≠ 0 ∨ d.ofLp 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hd0
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    change 0 < d.ofLp 0 + d.ofLp 1
    rcases hne_coords with h0 | h1
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hd_coords.1 h0.symm) hd_coords.2
    · exact add_pos_of_nonneg_of_pos hd_coords.1 (lt_of_le_of_ne hd_coords.2 h1.symm)
  have hcomp : ∀ α : ℝ, IsCompact {x ∈ C | cStrict x ≤ α} :=
    isCompact_sublevel_of_isStrictlyCopositiveOn convex_sqrtEpigraph isClosed_sqrtEpigraph hstrict
  have hmin : ∃ x ∈ C, IsMinOn cStrict C x :=
    exists_isMinOn_of_isStrictlyCopositiveOn convex_sqrtEpigraph isClosed_sqrtEpigraph hne hstrict
  have hbdry_mem : cBdry ∈ lowerBarrierCone C :=
    mem_lowerBarrierCone_iff_exists_le.mpr ⟨0, fun x hx ↦ hx.1⟩
  have hbdry_cop : IsCopositiveOn (Set.recessionCone ℝ C : Set _) cBdry :=
    lowerBarrierCone_subset_isCopositiveOn_recessionCone hne hbdry_mem
  have hbdry_not_strict : ¬ IsStrictlyCopositiveOn (Set.recessionCone ℝ C : Set _) cBdry := by
    intro hs
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    have he1_rec : e1 ∈ Set.recessionCone ℝ C := by
      rw [mem_recessionCone_sqrtEpigraph_iff]
      simp [e1]
    have he1_ne : e1 ≠ 0 := by
      intro h0
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
      simp [e1] at hval
    have hpos := hs e1 he1_rec he1_ne
    have hval0 : cBdry e1 = 0 := by
      simp [cBdry, e1]
    linarith
  have hbdry_noncomp : ¬ IsCompact {x ∈ C | cBdry x ≤ 0} := by
    intro hkc
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mp
      hkc.isBounded
    let r : ℝ := max 0 R + 1
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) r
    have hp0 : p.ofLp 0 = 0 := by simp [p]
    have hp1 : p.ofLp 1 = r := by simp [p]
    have hpS : p ∈ {x ∈ C | cBdry x ≤ 0} := by
      refine ⟨⟨hp0 ▸ le_rfl, ?_⟩, ?_⟩
      · rw [hp0, hp1, Real.sqrt_zero, neg_zero]
        exact add_nonneg (le_max_left 0 R) zero_le_one
      · change p.ofLp 0 ≤ 0
        rw [hp0]
    have hp_ball : ‖p‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hpS
    have hp_norm : ‖p‖ = r := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (add_nonneg (le_max_left 0 R) zero_le_one)]
    linarith [le_max_right (0 : ℝ) R]
  exact ⟨C, cStrict, cBdry, convex_sqrtEpigraph, isClosed_sqrtEpigraph, hne,
    hstrict, hcomp, hmin, hbdry_mem, hbdry_cop, hbdry_not_strict, hbdry_noncomp⟩

end Witnesses

end PaperLib.Convex
