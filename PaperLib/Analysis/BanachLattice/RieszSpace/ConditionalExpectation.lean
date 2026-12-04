module

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Analysis.BanachLattice.RieszSpace.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional Expectations and Filtrations on Dedekind-Complete Riesz Spaces

This module introduces the foundational interfaces for conditional expectation operators,
conditional Riesz triples, and filtrations on Dedekind-complete real Riesz spaces:

1. **Order continuity on directed sets**:
   - `PaperLib.RieszSpace.isLUB_of_directedOn_of_isOrderContinuous`,
     `PaperLib.RieszSpace.isGLB_of_directedOn_of_isOrderContinuous`.
2. **Conditional expectation operators and conditional Riesz triples**:
   - `PaperLib.RieszSpace.IsConditionalExpectation`: strictly positive, order-continuous real-linear
     projection `F : E →ₗ[ℝ] E` fixing a weak order unit `e`.
   - `PaperLib.RieszSpace.ConditionalRieszTriple`: bundled triple `(E, e, F)` with `IsWeakUnit e`
     and `IsConditionalExpectation e F`.
   - Automatic Dedekind completeness and lattice closure of `LinearMap.range F`
     (`IsConditionalExpectation.sSup_mem_range`, `IsConditionalExpectation.sInf_mem_range`,
     `sup_mem_range`, `inf_mem_range`, `abs_mem_range`, `posPart_mem_range`, `negPart_mem_range`).
3. **Filtrations**:
   - `PaperLib.RieszSpace.ConditionalFiltration`: preordered family of conditional expectations
     `(F_i)` on `(E, e)` satisfying the tower laws `F_i ∘ F_j = F_j ∘ F_i = F_i` for `i ≤ j`, with
     monotonicity of ranges `LinearMap.range (F i) ≤ LinearMap.range (F j)`.
4. **Non-degenerate concrete witnesses**:
   - Coordinate-averaging conditional expectation `PaperLib.RieszSpace.finTwoAvgCondExp` on
     `Fin 2 → ℝ` and a three-level dyadic filtration `PaperLib.RieszSpace.finFourDyadicFiltration`
     on `Fin 4 → ℝ`.

## Main declarations

- `PaperLib.RieszSpace.isLUB_of_directedOn_of_isOrderContinuous`,
  `PaperLib.RieszSpace.isGLB_of_directedOn_of_isOrderContinuous`
- `PaperLib.RieszSpace.IsConditionalExpectation`, `PaperLib.RieszSpace.ConditionalRieszTriple`,
  `PaperLib.RieszSpace.IsConditionalExpectation.mono`,
  `PaperLib.RieszSpace.IsConditionalExpectation.abs_map_le`,
  `PaperLib.RieszSpace.IsConditionalExpectation.sSup_mem_range`,
  `PaperLib.RieszSpace.IsConditionalExpectation.sInf_mem_range`
- `PaperLib.RieszSpace.ConditionalFiltration`,
  `PaperLib.RieszSpace.ConditionalFiltration.range_mono`
- `PaperLib.RieszSpace.finTwoAvgCondExp`,
  `PaperLib.RieszSpace.isConditionalExpectation_finTwoAvgCondExp`,
  `PaperLib.RieszSpace.finTwoAvgCondExp_nontrivial`,
  `PaperLib.RieszSpace.finFourDyadicFiltration`
-/

public section

namespace PaperLib.RieszSpace

open Set

universe u

section OrderContinuityHelpers

private lemma orderTendsto_const_sub {Γ F : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] {z : Γ → F} (a : F)
    (hz : VectorLattice.OrderTendsto z 0) :
    VectorLattice.OrderTendsto (fun γ ↦ a - z γ) a := by
  simpa [sub_eq_add_neg] using (VectorLattice.orderTendsto_const (Γ := Γ) a).add hz.neg

private lemma orderTendsto_add_const {Γ F : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] {z : Γ → F} (a : F)
    (hz : VectorLattice.OrderTendsto z 0) :
    VectorLattice.OrderTendsto (fun γ ↦ z γ + a) a := by
  simpa using hz.add (VectorLattice.orderTendsto_const (Γ := Γ) a)

/-- An order-continuous monotone map between Dedekind-complete vector lattices preserves suprema
of nonempty upward-directed sets. -/
theorem isLUB_of_directedOn_of_isOrderContinuous {E F : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [AddCommGroup F]
    [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F] {f : E → F}
    (hf_mono : Monotone f) (hf_oc : VectorLattice.IsOrderContinuous f) {S : Set E}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) {a : E} (ha : IsLUB S a) :
    IsLUB (f '' S) (f a) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hf_mono (ha.1 hs), fun w hw ↦ ?_⟩
  have hneS : Nonempty ↥S := ⟨⟨hne.some, hne.some_mem⟩⟩
  have hdirS : IsDirectedOrder ↥S := ⟨fun s t ↦ by
    obtain ⟨u, hu, hsu, htu⟩ := hdir s.1 s.2 t.1 t.2
    exact ⟨⟨u, hu⟩, hsu, htu⟩⟩
  let z : ↥S → E := fun s ↦ a - s.1
  have hz_td : VectorLattice.TendstoDown z 0 := by
    refine ⟨fun s t hst ↦ sub_le_sub_left (Subtype.coe_le_coe.mpr hst) a, ⟨?_, ?_⟩⟩
    · rintro _ ⟨s, rfl⟩
      exact sub_nonneg.mpr (ha.1 s.2)
    · intro b hb
      have hub : a - b ∈ upperBounds S := fun s hs ↦
        le_sub_comm.mp (hb ⟨⟨s, hs⟩, rfl⟩)
      have hsum : a + b ≤ a := le_sub_iff_add_le.mp (ha.2 hub)
      simpa using add_le_add_left hsum (-a)
  have hx_ot : VectorLattice.OrderTendsto (fun s : ↥S ↦ s.1) a := by
    have h := orderTendsto_const_sub a (VectorLattice.OrderTendsto.of_tendstoDown hz_td)
    simpa [z] using h
  have hfx := hf_oc.orderTendsto hx_ot
  obtain ⟨T, _, _, hTglb, hTbound⟩ := hfx
  refine sub_nonpos.mp <| hTglb.2 fun t ht ↦ ?_
  obtain ⟨s₀, hs₀⟩ := hTbound t ht
  have hle : |f s₀.1 - f a| ≤ t := hs₀ s₀ le_rfl
  have hsub : f a - f s₀.1 ≤ t := (le_abs_self _).trans <| by
    simpa [abs_sub_comm] using hle
  exact (sub_le_sub_left (hw ⟨s₀.1, s₀.2, rfl⟩) (f a)).trans hsub

/-- An order-continuous monotone map between Dedekind-complete vector lattices preserves infima
of nonempty downward-directed sets. -/
theorem isGLB_of_directedOn_of_isOrderContinuous {E F : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [AddCommGroup F]
    [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F] {f : E → F}
    (hf_mono : Monotone f) (hf_oc : VectorLattice.IsOrderContinuous f) {S : Set E}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≥ ·) S) {a : E} (ha : IsGLB S a) :
    IsGLB (f '' S) (f a) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hf_mono (ha.1 hs), fun w hw ↦ ?_⟩
  have hneS : Nonempty (↥S)ᵒᵈ := ⟨OrderDual.toDual ⟨hne.some, hne.some_mem⟩⟩
  have hdirS : IsDirectedOrder (↥S)ᵒᵈ := ⟨fun s t ↦ by
    obtain ⟨u, hu, hsu, htu⟩ := hdir (OrderDual.ofDual s).1 (OrderDual.ofDual s).2
      (OrderDual.ofDual t).1 (OrderDual.ofDual t).2
    exact ⟨OrderDual.toDual ⟨u, hu⟩, hsu, htu⟩⟩
  let z : (↥S)ᵒᵈ → E := fun s ↦ (OrderDual.ofDual s).1 - a
  have hz_td : VectorLattice.TendstoDown z 0 := by
    refine ⟨fun s t hst ↦ sub_le_sub_right (Subtype.coe_le_coe.mpr hst) a, ⟨?_, ?_⟩⟩
    · rintro _ ⟨s, rfl⟩
      exact sub_nonneg.mpr (ha.1 (OrderDual.ofDual s).2)
    · intro b hb
      have hlb : a + b ∈ lowerBounds S := fun s hs ↦ by
        have h1 : b ≤ s - a := hb ⟨OrderDual.toDual ⟨s, hs⟩, rfl⟩
        have h2 := add_le_add_right h1 a
        simpa [add_comm, sub_add_cancel] using h2
      have hle : a + b ≤ a := ha.2 hlb
      simpa using add_le_add_right hle (-a)
  have hx_ot : VectorLattice.OrderTendsto (fun s : (↥S)ᵒᵈ ↦ (OrderDual.ofDual s).1) a := by
    have h := orderTendsto_add_const a (VectorLattice.OrderTendsto.of_tendstoDown hz_td)
    simpa [z] using h
  have hfx := hf_oc.orderTendsto hx_ot
  obtain ⟨T, _, _, hTglb, hTbound⟩ := hfx
  refine sub_nonpos.mp <| hTglb.2 fun t ht ↦ ?_
  obtain ⟨s₀, hs₀⟩ := hTbound t ht
  have hle : |f (OrderDual.ofDual s₀).1 - f a| ≤ t := hs₀ s₀ le_rfl
  have hsub : f (OrderDual.ofDual s₀).1 - f a ≤ t := (le_abs_self _).trans hle
  exact (sub_le_sub_right (hw ⟨(OrderDual.ofDual s₀).1, (OrderDual.ofDual s₀).2, rfl⟩)
    (f a)).trans hsub

end OrderContinuityHelpers

section ConditionalExpectationDefs

/-- A conditional expectation operator on a Dedekind-complete real Riesz space `(E, e)` is a
strictly positive, order-continuous real-linear projection `F : E →ₗ[ℝ] E` fixing `e`. -/
structure IsConditionalExpectation {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] (e : E) (F : E →ₗ[ℝ] E) : Prop where
  /-- Positivity on the positive cone. -/
  map_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ F x
  /-- Strict positivity on the positive cone. -/
  eq_zero_of_nonneg_map_eq_zero : ∀ ⦃x : E⦄, 0 ≤ x → F x = 0 → x = 0
  /-- Order continuity of `F`. -/
  orderContinuous : VectorLattice.IsOrderContinuous F
  /-- Projection (idempotence) property. -/
  idem : ∀ x : E, F (F x) = F x
  /-- Normalization on the weak unit `e`. -/
  map_unit : F e = e

/-- A conditional Riesz triple `(E, e, F)` consists of a Dedekind-complete Riesz space `E`, a weak
order unit `e`, and a conditional expectation operator `F` on `(E, e)`. -/
structure ConditionalRieszTriple (E : Type u) [AddCommGroup E] [ConditionallyCompleteLattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] where
  /-- The weak order unit `e`. -/
  unit : E
  /-- The conditional expectation operator `F`. -/
  condExp : E →ₗ[ℝ] E
  /-- Proof that `unit` is a weak order unit. -/
  isWeakUnit : IsWeakUnit unit
  /-- Proof that `condExp` is a conditional expectation preserving `unit`. -/
  isCondExp : IsConditionalExpectation unit condExp

namespace IsConditionalExpectation

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] {e : E} {F : E →ₗ[ℝ] E} (hF : IsConditionalExpectation e F)

include hF

/-- Conditional expectation operators are monotone. -/
theorem mono : Monotone F := fun x y hxy ↦ by
  have h := hF.map_nonneg (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at h

/-- Conditional expectation satisfies `|F x| ≤ F |x|`. -/
theorem abs_map_le (x : E) : |F x| ≤ F |x| := by
  change F x ⊔ (-F x) ≤ F |x|
  exact sup_le (hF.mono (le_abs_self x)) (by rw [← F.map_neg x]; exact hF.mono (neg_le_abs x))

/-- An element `x` lies in `LinearMap.range F` if and only if `F x = x`. -/
theorem mem_range_iff {x : E} : x ∈ LinearMap.range F ↔ F x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  exact hF.idem y

/-- A conditional expectation preserves suprema of nonempty upward-directed sets. -/
theorem isLUB_of_directedOn {S : Set E} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
    {a : E} (ha : IsLUB S a) : IsLUB (F '' S) (F a) :=
  isLUB_of_directedOn_of_isOrderContinuous hF.mono hF.orderContinuous hne hdir ha

/-- A conditional expectation preserves infima of nonempty downward-directed sets. -/
theorem isGLB_of_directedOn {S : Set E} (hne : S.Nonempty) (hdir : DirectedOn (· ≥ ·) S)
    {a : E} (ha : IsGLB S a) : IsGLB (F '' S) (F a) :=
  isGLB_of_directedOn_of_isOrderContinuous hF.mono hF.orderContinuous hne hdir ha

/-- The range of a conditional expectation is closed under nonempty bounded-above suprema. -/
theorem sSup_mem_range {S : Set E} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hS : ∀ s ∈ S, s ∈ LinearMap.range F) : sSup S ∈ LinearMap.range F := by
  rw [hF.mem_range_iff]
  have hub : sSup S ≤ F (sSup S) := csSup_le hne fun s hs ↦ by
    have hFs : F s = s := (hF.mem_range_iff).mp (hS s hs)
    simpa [hFs] using hF.mono (le_csSup hbdd hs)
  have hzero : F (F (sSup S) - sSup S) = 0 := by
    rw [map_sub, hF.idem, sub_self]
  have hdiff := hF.eq_zero_of_nonneg_map_eq_zero (sub_nonneg.mpr hub) hzero
  exact eq_of_sub_eq_zero hdiff

/-- The range of a conditional expectation is closed under nonempty bounded-below infima. -/
theorem sInf_mem_range {S : Set E} (hne : S.Nonempty) (hbdd : BddBelow S)
    (hS : ∀ s ∈ S, s ∈ LinearMap.range F) : sInf S ∈ LinearMap.range F := by
  rw [hF.mem_range_iff]
  have hlb : F (sInf S) ≤ sInf S := le_csInf hne fun s hs ↦ by
    have hFs : F s = s := (hF.mem_range_iff).mp (hS s hs)
    simpa [hFs] using hF.mono (csInf_le hbdd hs)
  have hzero : F (sInf S - F (sInf S)) = 0 := by
    rw [map_sub, hF.idem, sub_self]
  have hdiff := hF.eq_zero_of_nonneg_map_eq_zero (sub_nonneg.mpr hlb) hzero
  exact (eq_of_sub_eq_zero hdiff).symm

/-- The range of a conditional expectation is closed under binary `⊔`. -/
theorem sup_mem_range {x y : E} (hx : x ∈ LinearMap.range F) (hy : y ∈ LinearMap.range F) :
    x ⊔ y ∈ LinearMap.range F := by
  have h := hF.sSup_mem_range (S := {x, y}) ⟨x, mem_insert x {y}⟩
    ⟨x ⊔ y, by rintro z (rfl | rfl); exacts [le_sup_left, le_sup_right]⟩
    (by rintro z (rfl | rfl); exacts [hx, hy])
  simpa using h

/-- The range of a conditional expectation is closed under binary `⊓`. -/
theorem inf_mem_range {x y : E} (hx : x ∈ LinearMap.range F) (hy : y ∈ LinearMap.range F) :
    x ⊓ y ∈ LinearMap.range F := by
  have h := hF.sInf_mem_range (S := {x, y}) ⟨x, mem_insert x {y}⟩
    ⟨x ⊓ y, by rintro z (rfl | rfl); exacts [inf_le_left, inf_le_right]⟩
    (by rintro z (rfl | rfl); exacts [hx, hy])
  simpa using h

/-- The range of a conditional expectation is closed under `|·|`. -/
theorem abs_mem_range {x : E} (hx : x ∈ LinearMap.range F) : |x| ∈ LinearMap.range F :=
  hF.sup_mem_range hx (Submodule.neg_mem _ hx)

/-- The range of a conditional expectation is closed under positive parts. -/
theorem posPart_mem_range {x : E} (hx : x ∈ LinearMap.range F) : x⁺ ∈ LinearMap.range F :=
  hF.sup_mem_range hx (Submodule.zero_mem _)

/-- The range of a conditional expectation is closed under negative parts. -/
theorem negPart_mem_range {x : E} (hx : x ∈ LinearMap.range F) : x⁻ ∈ LinearMap.range F :=
  hF.sup_mem_range (Submodule.neg_mem _ hx) (Submodule.zero_mem _)

end IsConditionalExpectation

/-- A filtration on a Dedekind-complete Riesz space `E` with weak unit `e` indexed by a preorder
`ι` is a family of conditional expectations `(F_i)_{i ∈ ι}` satisfying the tower property
`F_i ∘ F_j = F_j ∘ F_i = F_i` whenever `i ≤ j`. -/
structure ConditionalFiltration (E : Type u) (ι : Type*) [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [Preorder ι] (e : E) where
  /-- The conditional expectation at filtration level `i`. -/
  condExp : ι → (E →ₗ[ℝ] E)
  /-- Each `condExp i` is a conditional expectation preserving `e`. -/
  isCondExp : ∀ i : ι, IsConditionalExpectation e (condExp i)
  /-- Left tower property: `F_i ∘ F_j = F_i` for `i ≤ j`. -/
  tower_left : ∀ ⦃i j : ι⦄, i ≤ j → (condExp i).comp (condExp j) = condExp i
  /-- Right tower property: `F_j ∘ F_i = F_i` for `i ≤ j`. -/
  tower_right : ∀ ⦃i j : ι⦄, i ≤ j → (condExp j).comp (condExp i) = condExp i

namespace ConditionalFiltration

variable {E : Type u} {ι : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
  [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [Preorder ι] {e : E}
  (𝔽 : ConditionalFiltration E ι e)

/-- Pointwise left tower identity `F_i (F_j x) = F_i x` for `i ≤ j`. -/
@[simp]
theorem comp_left {i j : ι} (hij : i ≤ j) (x : E) :
    𝔽.condExp i (𝔽.condExp j x) = 𝔽.condExp i x :=
  LinearMap.congr_fun (𝔽.tower_left hij) x

/-- Pointwise right tower identity `F_j (F_i x) = F_i x` for `i ≤ j`. -/
@[simp]
theorem comp_right {i j : ι} (hij : i ≤ j) (x : E) :
    𝔽.condExp j (𝔽.condExp i x) = 𝔽.condExp i x :=
  LinearMap.congr_fun (𝔽.tower_right hij) x

/-- Filtration ranges are monotone: `LinearMap.range (F i) ≤ LinearMap.range (F j)` for `i ≤ j`. -/
theorem range_mono {i j : ι} (hij : i ≤ j) :
    LinearMap.range (𝔽.condExp i) ≤ LinearMap.range (𝔽.condExp j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨𝔽.condExp i x, 𝔽.comp_right hij x⟩

end ConditionalFiltration

end ConditionalExpectationDefs

section Witnesses

private lemma exists_mem_forall_lt_of_directedOn {n : ℕ} {S : Set (Fin n → ℝ)} (hs₀ : S.Nonempty)
    (hdir : DirectedOn (· ≥ ·) S) {δ : ℝ}
    (hcoord : ∀ j : Fin n, ∃ s ∈ S, s j < δ) :
    ∃ s ∈ S, ∀ j : Fin n, s j < δ := by
  have hfin : ∀ I : Finset (Fin n), ∃ s ∈ S, ∀ j ∈ I, s j < δ := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨s₀, hs₀⟩ := hs₀
      exact ⟨s₀, hs₀, by simp⟩
    | @insert a I' _ ih =>
      obtain ⟨s₁, hs₁, ha⟩ := hcoord a
      obtain ⟨s₂, hs₂, hI'⟩ := ih
      obtain ⟨s, hs, hss₁, hss₂⟩ := hdir s₁ hs₁ s₂ hs₂
      refine ⟨s, hs, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact lt_of_le_of_lt (hss₁ j) ha
      · exact lt_of_le_of_lt (hss₂ j) (hI' j hj')
  obtain ⟨s, hs, hall⟩ := hfin Finset.univ
  exact ⟨s, hs, fun j ↦ hall j (Finset.mem_univ j)⟩

private lemma isOrderContinuous_fin {n : ℕ} (hn : 0 < n)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hT_nonneg : ∀ ⦃x : Fin n → ℝ⦄, 0 ≤ x → 0 ≤ T x)
    {C : ℝ} (hC : 0 < C)
    (hT_le : ∀ (s : Fin n → ℝ) (i : Fin n), 0 ≤ s → T s i ≤ C * ∑ j : Fin n, s j) :
    VectorLattice.IsOrderContinuous T := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro Γ _ _ _ x a hx
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := hx
  have hmono : ∀ ⦃p q : Fin n → ℝ⦄, p ≤ q → T p ≤ T q := fun p q hpq ↦ by
    have h := hT_nonneg (sub_nonneg.mpr hpq)
    rwa [map_sub, sub_nonneg] at h
  refine ⟨T '' S, ⟨T s₀, s₀, hs₀, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hwu, hwv⟩ := hdir u hu v hv
    exact ⟨T w, ⟨w, hw, rfl⟩, hmono hwu, hmono hwv⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hT_nonneg (hglb.1 hs)
  · intro b hb i
    by_contra hlt
    push Not at hlt
    have hbi : (0 : ℝ) < b i := hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let δ : ℝ := b i / (n * C)
    have hδ : 0 < δ := div_pos hbi (mul_pos hn_pos hC)
    have hcoord : ∀ j : Fin n, ∃ s ∈ S, s j < δ := by
      intro j
      by_contra hno
      push Not at hno
      have hlb : (fun k : Fin n ↦ if k = j then δ else 0) ∈ lowerBounds S := by
        intro s hs k
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          exact hno s hs
        · simp only [hkj, ↓reduceIte]
          exact (hglb.1 hs k : (0 : ℝ) ≤ s k)
      have hle0 : (if j = j then δ else 0) ≤ (0 : ℝ) := hglb.2 hlb j
      simp only [↓reduceIte] at hle0
      linarith
    obtain ⟨s, hs, hs_lt⟩ := exists_mem_forall_lt_of_directedOn ⟨s₀, hs₀⟩ hdir hcoord
    have hsum : ∑ j : Fin n, s j < n * δ := by
      calc
        ∑ j : Fin n, s j < ∑ _j : Fin n, δ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ hs_lt j)
        _ = n * δ := by simp
    have hTs_lt : T s i < b i := by
      have h1' := hT_le s i (hglb.1 hs)
      have h2' : C * ∑ j : Fin n, s j < C * (n * δ) := mul_lt_mul_of_pos_left hsum hC
      have h3' : C * (n * δ) = b i := by dsimp [δ]; field_simp
      linarith
    exact absurd (hb ⟨s, hs, rfl⟩ i : b i ≤ T s i) (not_le_of_gt hTs_lt)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := hbound s hs
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    have h1 : |T (x γ) - T a| ≤ T |x γ - a| := by
      rw [← T.map_sub (x γ) a]
      change T (x γ - a) ⊔ (-T (x γ - a)) ≤ T |x γ - a|
      exact sup_le (hmono (le_abs_self _))
        (by rw [← T.map_neg (x γ - a)]; exact hmono (neg_le_abs _))
    exact h1.trans (hmono (hγ₀ γ hγ))

/-- Coordinate-averaging linear operator on `Fin 2 → ℝ`. -/
noncomputable def finTwoAvgCondExp : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x _ := (x 0 + x 1) / 2
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma finTwoAvgCondExp_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    finTwoAvgCondExp x i = (x 0 + x 1) / 2 := rfl

/-- `finTwoAvgCondExp` is a conditional expectation operator on `(Fin 2 → ℝ, 1)`. -/
theorem isConditionalExpectation_finTwoAvgCondExp :
    IsConditionalExpectation (1 : Fin 2 → ℝ) finTwoAvgCondExp where
  map_nonneg x hx i := by
    change (0 : ℝ) ≤ finTwoAvgCondExp x i
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    rw [finTwoAvgCondExp_apply]
    linarith
  eq_zero_of_nonneg_map_eq_zero x hx hx0 := by
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    have havg : (x 0 + x 1) / 2 = 0 := congrFun hx0 0
    ext i
    fin_cases i <;> dsimp <;> linarith
  orderContinuous := isOrderContinuous_fin (by decide : 0 < 2) finTwoAvgCondExp
    (fun x hx _ ↦ by
      change (0 : ℝ) ≤ finTwoAvgCondExp x _
      rw [finTwoAvgCondExp_apply]
      exact div_nonneg (add_nonneg (hx 0 : 0 ≤ x 0) (hx 1 : 0 ≤ x 1)) (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun s _ _ ↦ by
      rw [finTwoAvgCondExp_apply, Fin.sum_univ_two]
      linarith)
  idem x := by
    ext i
    simp only [finTwoAvgCondExp_apply]
    ring
  map_unit := by
    ext i
    rw [finTwoAvgCondExp_apply]
    simp

/-- Non-triviality witness: `LinearMap.range finTwoAvgCondExp` is strictly contained in
`Fin 2 → ℝ`, with `![1, 0]` outside the range. -/
theorem finTwoAvgCondExp_nontrivial :
    ∃ x : Fin 2 → ℝ, finTwoAvgCondExp x ≠ x := by
  refine ⟨![1, 0], fun h ↦ ?_⟩
  have h0 := congrFun h 0
  rw [finTwoAvgCondExp_apply] at h0
  norm_num at h0

/-- Three-level dyadic conditional expectation operators on `Fin 4 → ℝ` indexed by `Fin 3`. -/
noncomputable def finFourDyadicOp : Fin 3 → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)
  | 0 =>
    { toFun := fun x _ ↦ (x 0 + x 1 + x 2 + x 3) / 4
      map_add' := fun x y ↦ by
        ext i
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  | 1 =>
    { toFun := fun x i ↦ if i.val < 2 then (x 0 + x 1) / 2 else (x 2 + x 3) / 2
      map_add' := fun x y ↦ by
        ext i
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  | 2 => LinearMap.id

private lemma finFourDyadicOp_zero (x : Fin 4 → ℝ) (i : Fin 4) :
    finFourDyadicOp 0 x i = (x 0 + x 1 + x 2 + x 3) / 4 := rfl

private lemma finFourDyadicOp_one (x : Fin 4 → ℝ) (i : Fin 4) :
    finFourDyadicOp 1 x i = if i.val < 2 then (x 0 + x 1) / 2 else (x 2 + x 3) / 2 := rfl

private lemma finFourDyadicOp_two (x : Fin 4 → ℝ) :
    finFourDyadicOp 2 x = x := rfl

private lemma isCondExp_finFour_zero :
    IsConditionalExpectation (1 : Fin 4 → ℝ) (finFourDyadicOp 0) := by
  refine ⟨fun x hx j ↦ ?_, fun x hx hx0 ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · change (0 : ℝ) ≤ finFourDyadicOp 0 x j
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    have h2 : 0 ≤ x 2 := hx 2
    have h3 : 0 ≤ x 3 := hx 3
    rw [finFourDyadicOp_zero]; linarith
  · have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    have h2 : 0 ≤ x 2 := hx 2
    have h3 : 0 ≤ x 3 := hx 3
    have havg : (x 0 + x 1 + x 2 + x 3) / 4 = 0 := congrFun hx0 0
    ext j; fin_cases j <;> dsimp <;> linarith
  · refine isOrderContinuous_fin (by decide : 0 < 4) _ (fun x hx j ↦ ?_)
      (by norm_num : (0 : ℝ) < 1 / 4) fun s _ _ ↦ ?_
    · change (0 : ℝ) ≤ finFourDyadicOp 0 x j
      have h0 : 0 ≤ x 0 := hx 0
      have h1 : 0 ≤ x 1 := hx 1
      have h2 : 0 ≤ x 2 := hx 2
      have h3 : 0 ≤ x 3 := hx 3
      rw [finFourDyadicOp_zero]; linarith
    · rw [finFourDyadicOp_zero, Fin.sum_univ_four]; linarith
  · ext j; simp only [finFourDyadicOp_zero]; ring
  · ext j; rw [finFourDyadicOp_zero]; simp; norm_num

private lemma isCondExp_finFour_one :
    IsConditionalExpectation (1 : Fin 4 → ℝ) (finFourDyadicOp 1) := by
  refine ⟨fun x hx j ↦ ?_, fun x hx hx0 ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · change (0 : ℝ) ≤ finFourDyadicOp 1 x j
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    have h2 : 0 ≤ x 2 := hx 2
    have h3 : 0 ≤ x 3 := hx 3
    rw [finFourDyadicOp_one]; split_ifs <;> linarith
  · have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    have h2 : 0 ≤ x 2 := hx 2
    have h3 : 0 ≤ x 3 := hx 3
    have ha : (x 0 + x 1) / 2 = 0 := by simpa [finFourDyadicOp_one] using congrFun hx0 0
    have hb : (x 2 + x 3) / 2 = 0 := by simpa [finFourDyadicOp_one] using congrFun hx0 2
    ext j; fin_cases j <;> dsimp <;> linarith
  · refine isOrderContinuous_fin (by decide : 0 < 4) _ (fun x hx j ↦ ?_)
      (by norm_num : (0 : ℝ) < 1 / 2) fun s j hs ↦ ?_
    · change (0 : ℝ) ≤ finFourDyadicOp 1 x j
      have h0 : 0 ≤ x 0 := hx 0
      have h1 : 0 ≤ x 1 := hx 1
      have h2 : 0 ≤ x 2 := hx 2
      have h3 : 0 ≤ x 3 := hx 3
      rw [finFourDyadicOp_one]; split_ifs <;> linarith
    · have h0 : 0 ≤ s 0 := hs 0
      have h1 : 0 ≤ s 1 := hs 1
      have h2 : 0 ≤ s 2 := hs 2
      have h3 : 0 ≤ s 3 := hs 3
      rw [finFourDyadicOp_one, Fin.sum_univ_four]; split_ifs <;> linarith
  · ext j; fin_cases j <;> simp [finFourDyadicOp_one]
  · ext j; fin_cases j <;> simp [finFourDyadicOp_one]

/-- Non-degenerate three-step dyadic filtration on `(Fin 4 → ℝ, 1)` indexed by `Fin 3`. -/
noncomputable def finFourDyadicFiltration :
    ConditionalFiltration (Fin 4 → ℝ) (Fin 3) (1 : Fin 4 → ℝ) where
  condExp := finFourDyadicOp
  isCondExp i :=
    match i with
    | ⟨0, _⟩ => isCondExp_finFour_zero
    | ⟨1, _⟩ => isCondExp_finFour_one
    | ⟨2, _⟩ =>
      ⟨fun _ hx ↦ hx, fun _ _ h ↦ h, VectorLattice.IsOrderContinuous.id, fun _ ↦ rfl, rfl⟩
  tower_left i j hij := by
    fin_cases i <;> fin_cases j
    all_goals
      try exact absurd hij (by decide)
    all_goals
      refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
      fin_cases k <;> simp [finFourDyadicOp_zero, finFourDyadicOp_one, finFourDyadicOp_two] <;> ring
  tower_right i j hij := by
    fin_cases i <;> fin_cases j
    all_goals
      try exact absurd hij (by decide)
    all_goals
      refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
      fin_cases k <;> simp [finFourDyadicOp_zero, finFourDyadicOp_one, finFourDyadicOp_two] <;> ring

/-- Strict inclusion of filtration ranges in `finFourDyadicFiltration`. -/
theorem finFourDyadicFiltration_strict_ranges :
    LinearMap.range (finFourDyadicFiltration.condExp 0) <
      LinearMap.range (finFourDyadicFiltration.condExp 1) ∧
    LinearMap.range (finFourDyadicFiltration.condExp 1) <
      LinearMap.range (finFourDyadicFiltration.condExp 2) := by
  refine ⟨lt_of_le_of_ne (finFourDyadicFiltration.range_mono (by decide)) ?_,
      lt_of_le_of_ne (finFourDyadicFiltration.range_mono (by decide)) ?_⟩
  · intro hEq
    have hmem : (![1, 1, 0, 0] : Fin 4 → ℝ) ∈
        LinearMap.range (finFourDyadicFiltration.condExp 1) := by
      refine ⟨![1, 1, 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [finFourDyadicFiltration, finFourDyadicOp_one]
    rw [← hEq] at hmem
    obtain ⟨y, hy⟩ := hmem
    have h0 := congrFun hy 0
    have h2 := congrFun hy 2
    simp [finFourDyadicFiltration, finFourDyadicOp_zero] at h0 h2
    linarith
  · intro hEq
    have hmem : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈
        LinearMap.range (finFourDyadicFiltration.condExp 2) :=
      ⟨![1, 0, 0, 0], rfl⟩
    rw [← hEq] at hmem
    obtain ⟨y, hy⟩ := hmem
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp [finFourDyadicFiltration, finFourDyadicOp_one] at h0 h1
    linarith

end Witnesses

end PaperLib.RieszSpace
