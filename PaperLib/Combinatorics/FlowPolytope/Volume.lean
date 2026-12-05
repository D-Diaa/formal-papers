module

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Flow Polytopes, Normalized Lattice Volume, and the Lidskii Volume Formula

Real nonnegative flow polytopes on acyclic ordered directed multigraphs, their intrinsic
normalized lattice volume via the integer-flow lattice, and a proof under standard Lean axioms of
the
Postnikov--Stanley / Baldoni--Vergne (Lidskii) volume formula equating the normalized volume
of an augmented unit-source flow polytope to the number of nonnegative integer Kostant flows
with indegree-shifted net flow.

## Main declarations

- `FlowPolytope.realNetFlow`, `FlowPolytope.realFlowPolytope`, `FlowPolytope.flowKerSubspace`,
  `FlowPolytope.intFlowLattice`, `FlowPolytope.unitNetFlow`, `FlowPolytope.CRYEdge`,
  `FlowPolytope.cryPolytope`.
- `FlowPolytope.augSrc`, `FlowPolytope.augDst`, `FlowPolytope.augmentedFlowPolytope`,
  `FlowPolytope.projectedFlowPolytope`, `FlowPolytope.flowKerEquiv`,
  `FlowPolytope.intFlowHaarMeasure`, `FlowPolytope.addHaar_eq_of_intBasis`,
  `FlowPolytope.normalizedFlowVolume`, `FlowPolytope.cryNormalizedVolume`.
- `FlowPolytope.volume_projectedFlowPolytope_eq_add_children`,
  `FlowPolytope.volume_projectedFlowPolytope_eq_zero_of_indeg_zero_outdeg_pos`,
  `FlowPolytope.volume_projectedFlowPolytope_terminal`.
- `FlowPolytope.inDeg`, `FlowPolytope.KostantFlow`, `FlowPolytope.kostantFlowEquiv`,
  `FlowPolytope.factorial_mul_volume_projectedFlowPolytope_eq_card_kostantFlow`,
  `FlowPolytope.normalizedFlowVolume_eq_card_kostantFlow`,
  `FlowPolytope.cryNormalizedVolume_eq_card_kostantFlow`.
- Concrete witnesses: `FlowPolytope.cryNormalizedVolume_one`,
  `FlowPolytope.cryNormalizedVolume_two`, `FlowPolytope.realFlowPolytope_nonempty_witness`,
  `FlowPolytope.not_mem_realFlowPolytope_witness`.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace FlowPolytope

/-! ### 1. Real Nonnegative Flow Polytopes and the Chan--Robbins--Yuen Polytope -/

section RealFlowPolytope

variable {n : ℕ} {E : Type*} [Fintype E]

/-- Net flow at vertex `v` of a real edge weighting `x : E → ℝ` on `(src, dst)`: outgoing flow
minus incoming flow. -/
def realNetFlow (src dst : E → Fin (n + 1)) (x : E → ℝ) (v : Fin (n + 1)) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x e) -
    (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), x e)

theorem realNetFlow_def (src dst : E → Fin (n + 1)) (x : E → ℝ) (v : Fin (n + 1)) :
    realNetFlow src dst x v = (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x e) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), x e) := rfl

@[simp, grind =] theorem realNetFlow_zero (src dst : E → Fin (n + 1)) (v : Fin (n + 1)) :
    realNetFlow src dst 0 v = 0 := by simp [realNetFlow]

@[simp, grind =] theorem realNetFlow_add (src dst : E → Fin (n + 1)) (x y : E → ℝ)
    (v : Fin (n + 1)) :
    realNetFlow src dst (x + y) v = realNetFlow src dst x v + realNetFlow src dst y v := by
  simp only [realNetFlow, Pi.add_apply, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem realNetFlow_smul (src dst : E → Fin (n + 1)) (c : ℝ) (x : E → ℝ)
    (v : Fin (n + 1)) : realNetFlow src dst (c • x) v = c * realNetFlow src dst x v := by
  simp only [realNetFlow, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

@[simp, grind =] theorem realNetFlow_sub (src dst : E → Fin (n + 1)) (x y : E → ℝ)
    (v : Fin (n + 1)) :
    realNetFlow src dst (x - y) v = realNetFlow src dst x v - realNetFlow src dst y v := by
  simp only [realNetFlow, Pi.sub_apply, Finset.sum_sub_distrib]; ring

/-- The sum of `realNetFlow` over all vertices vanishes identically. -/
theorem sum_realNetFlow (src dst : E → Fin (n + 1)) (x : E → ℝ) :
    ∑ v : Fin (n + 1), realNetFlow src dst x v = 0 := by
  simp only [realNetFlow, Finset.sum_sub_distrib]
  rw [Finset.sum_fiberwise_of_maps_to (g := src) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_fiberwise_of_maps_to (g := dst) (fun _ _ ↦ Finset.mem_univ _), sub_self]

/-- The real nonnegative flow polytope on `(src, dst)` with net-flow vector `a`. -/
def realFlowPolytope (src dst : E → Fin (n + 1)) (a : Fin (n + 1) → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ v, realNetFlow src dst x v = a v}

theorem realFlowPolytope_def (src dst : E → Fin (n + 1)) (a : Fin (n + 1) → ℝ) :
    realFlowPolytope src dst a = {x | (∀ e, 0 ≤ x e) ∧ ∀ v, realNetFlow src dst x v = a v} := rfl

@[simp, grind =] theorem mem_realFlowPolytope_iff (src dst : E → Fin (n + 1))
    (a : Fin (n + 1) → ℝ) (x : E → ℝ) :
    x ∈ realFlowPolytope src dst a ↔ (∀ e, 0 ≤ x e) ∧ ∀ v, realNetFlow src dst x v = a v := Iff.rfl

/-- The linear subspace of real circulations (zero net flow at every vertex). -/
def flowKerSubspace (src dst : E → Fin (n + 1)) : Submodule ℝ (E → ℝ) where
  carrier := {y | ∀ v, realNetFlow src dst y v = 0}
  add_mem' hx hy v := by simp [hx v, hy v]
  zero_mem' v := by simp
  smul_mem' _ _ hx v := by simp [hx v]

@[simp, grind =] theorem mem_flowKerSubspace_iff (src dst : E → Fin (n + 1)) (y : E → ℝ) :
    y ∈ flowKerSubspace src dst ↔ ∀ v, realNetFlow src dst y v = 0 := Iff.rfl

/-- The integer-flow lattice inside `flowKerSubspace src dst`: circulations with integer
coordinates on every edge. -/
def intFlowLattice (src dst : E → Fin (n + 1)) : AddSubgroup (flowKerSubspace src dst) where
  carrier := {y | ∀ e, ∃ k : ℤ, y.1 e = k}
  add_mem' hx hy e := let ⟨k₁, h₁⟩ := hx e; let ⟨k₂, h₂⟩ := hy e; ⟨k₁ + k₂, by simp [h₁, h₂]⟩
  zero_mem' _ := ⟨0, by simp⟩
  neg_mem' hx e := let ⟨k, h⟩ := hx e; ⟨-k, by simp [h]⟩

@[simp, grind =] theorem mem_intFlowLattice_iff (src dst : E → Fin (n + 1))
    (y : flowKerSubspace src dst) : y ∈ intFlowLattice src dst ↔ ∀ e, ∃ k : ℤ, y.1 e = k := Iff.rfl

/-- Unit net-flow vector `(1, 0, ..., 0, -1)` on `Fin (m + 2)`. -/
def unitNetFlow (m : ℕ) : Fin (m + 2) → ℝ :=
  fun v ↦ if v = 0 then 1 else if v = Fin.last (m + 1) then -1 else 0

theorem unitNetFlow_def (m : ℕ) (v : Fin (m + 2)) :
    unitNetFlow m v = if v = 0 then 1 else if v = Fin.last (m + 1) then -1 else 0 := rfl

@[simp, grind =] theorem unitNetFlow_zero (m : ℕ) : unitNetFlow m 0 = 1 := by simp [unitNetFlow]

@[simp, grind =] theorem unitNetFlow_last (m : ℕ) : unitNetFlow m (Fin.last (m + 1)) = -1 := by
  have h : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := fun h0 ↦ by
    have := congrArg Fin.val h0; simp at this
  simp [unitNetFlow, h]

/-- `unitNetFlow m` vanishes at every intermediate vertex `v ∉ {0, m + 1}`. -/
theorem unitNetFlow_of_ne_zero_ne_last (m : ℕ) {v : Fin (m + 2)}
    (h0 : v ≠ 0) (hl : v ≠ Fin.last (m + 1)) : unitNetFlow m v = 0 := by simp [unitNetFlow, h0, hl]

/-- The sum of `unitNetFlow m` over all `m + 2` vertices is `0`. -/
theorem sum_unitNetFlow (m : ℕ) : ∑ v : Fin (m + 2), unitNetFlow m v = 0 := by
  rw [Fin.sum_univ_castSucc, unitNetFlow_last, Fin.sum_univ_succ]
  have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have hmid : ∑ i : Fin m, unitNetFlow m i.succ.castSucc = 0 :=
    Finset.sum_eq_zero fun i _ ↦ unitNetFlow_of_ne_zero_ne_last m
      (fun h ↦ by have := congrArg Fin.val h; simp at this)
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  rw [h0, unitNetFlow_zero, hmid]; ring

/-- Unit source vector `(1, 0, ..., 0)` on `Fin (m + 1)`. -/
def unitSource (m : ℕ) : Fin (m + 1) → ℝ := fun v ↦ if v = 0 then 1 else 0

theorem unitSource_def (m : ℕ) (v : Fin (m + 1)) : unitSource m v = if v = 0 then 1 else 0 := rfl

@[simp, grind =] theorem unitSource_zero (m : ℕ) : unitSource m 0 = 1 := by simp [unitSource]

@[simp, grind =] theorem unitSource_of_ne_zero (m : ℕ) {v : Fin (m + 1)} (hv : v ≠ 0) :
    unitSource m v = 0 := by simp [unitSource, hv]

@[simp, grind =] theorem unitNetFlow_castSucc (m : ℕ) (i : Fin (m + 1)) :
    unitNetFlow m i.castSucc = unitSource m i := by
  have hl : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
  by_cases hi : i = 0
  · subst hi; simp [unitNetFlow, unitSource]
  · have h0 : i.castSucc ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
    simp [unitNetFlow, unitSource, hi, h0, hl]

/-- Edges of the complete directed acyclic graph on `Fin (n + 1)` (`0 < 1 < ... < n`). -/
abbrev CompleteEdge (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- Source endpoint of an edge in `CompleteEdge n`. -/
def completeSrc (n : ℕ) (e : CompleteEdge n) : Fin (n + 1) := e.1.1

/-- Target endpoint of an edge in `CompleteEdge n`. -/
def completeDst (n : ℕ) (e : CompleteEdge n) : Fin (n + 1) := e.1.2

@[simp, grind =] theorem completeSrc_apply (n : ℕ) (e : CompleteEdge n) :
    completeSrc n e = e.1.1 := rfl

@[simp, grind =] theorem completeDst_apply (n : ℕ) (e : CompleteEdge n) :
    completeDst n e = e.1.2 := rfl

/-- Every edge of `CompleteEdge n` is directed from smaller to larger vertex. -/
theorem completeSrc_lt_completeDst (n : ℕ) (e : CompleteEdge n) :
    completeSrc n e < completeDst n e := e.2

/-- Edges of the complete directed graph on `0, 1, ..., m + 1` underlying `CRY_{m+1}`. -/
abbrev CRYEdge (m : ℕ) : Type := CompleteEdge (m + 1)

/-- The Chan--Robbins--Yuen flow polytope `CRY_{m+1}`: nonnegative real flows on the complete
ordered directed graph on `{0, 1, ..., m + 1}` with net flow `(1, 0, ..., 0, -1)`. -/
def cryPolytope (m : ℕ) : Set (CRYEdge m → ℝ) :=
  realFlowPolytope (completeSrc (m + 1)) (completeDst (m + 1)) (unitNetFlow m)

theorem cryPolytope_def (m : ℕ) :
    cryPolytope m = realFlowPolytope (completeSrc (m + 1)) (completeDst (m + 1)) (unitNetFlow m) :=
  rfl

@[simp, grind =] theorem mem_cryPolytope_iff (m : ℕ) (x : CRYEdge m → ℝ) :
    x ∈ cryPolytope m ↔ (∀ e, 0 ≤ x e) ∧
      ∀ v, realNetFlow (completeSrc (m + 1)) (completeDst (m + 1)) x v = unitNetFlow m v := Iff.rfl

end RealFlowPolytope

/-! ### 2. Sink-Augmented Graphs, Integer-Flow Lattice Haar Measure, and Normalized Volume -/

section AugmentedEndpoints

variable {m : ℕ} {E : Type*}

/-- Source map of the sink-augmented graph on `Fin (m + 2)` with exit edges `i → m + 1`. -/
def augSrc (src : E → Fin (m + 1)) : E ⊕ Fin (m + 1) → Fin (m + 2)
  | Sum.inl e => (src e).castSucc
  | Sum.inr i => i.castSucc

/-- Target map of the sink-augmented graph on `Fin (m + 2)` with exit sink `Fin.last (m + 1)`. -/
def augDst (dst : E → Fin (m + 1)) : E ⊕ Fin (m + 1) → Fin (m + 2)
  | Sum.inl e => (dst e).castSucc
  | Sum.inr _ => Fin.last (m + 1)

@[simp, grind =] theorem augSrc_inl (src : E → Fin (m + 1)) (e : E) :
    augSrc src (Sum.inl e) = (src e).castSucc := rfl

@[simp, grind =] theorem augSrc_inr (src : E → Fin (m + 1)) (i : Fin (m + 1)) :
    augSrc src (Sum.inr i) = i.castSucc := rfl

@[simp, grind =] theorem augDst_inl (dst : E → Fin (m + 1)) (e : E) :
    augDst dst (Sum.inl e) = (dst e).castSucc := rfl

@[simp, grind =] theorem augDst_inr (dst : E → Fin (m + 1)) (i : Fin (m + 1)) :
    augDst dst (Sum.inr i) = Fin.last (m + 1) := rfl

end AugmentedEndpoints

section AugmentedFlowPolytope

variable {m : ℕ} {E : Type*} [Fintype E]

/-- The full flow polytope of the sink-augmented graph with net-flow vector `a`. -/
def augmentedFlowPolytope (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) :
    Set (E ⊕ Fin (m + 1) → ℝ) := realFlowPolytope (augSrc src) (augDst dst) a

theorem augmentedFlowPolytope_def (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) :
    augmentedFlowPolytope src dst a = realFlowPolytope (augSrc src) (augDst dst) a := rfl

/-- The coordinate projection of the sink-augmented flow polytope onto the internal edges `E`,
with supply vector `s : Fin (m + 1) → ℝ` at `{0, ..., m}`. -/
def projectedFlowPolytope (src dst : E → Fin (m + 1)) (s : Fin (m + 1) → ℝ) : Set (E → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧ ∀ i : Fin (m + 1),
    ∑ e ∈ Finset.univ.filter (fun e ↦ src e = i), z e ≤
      s i + ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = i), z e}

theorem projectedFlowPolytope_def (src dst : E → Fin (m + 1)) (s : Fin (m + 1) → ℝ) :
    projectedFlowPolytope src dst s = {z | (∀ e, 0 ≤ z e) ∧ ∀ i : Fin (m + 1),
      ∑ e ∈ Finset.univ.filter (fun e ↦ src e = i), z e ≤
        s i + ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = i), z e} := rfl

@[simp, grind =] theorem mem_projectedFlowPolytope_iff (src dst : E → Fin (m + 1))
    (s : Fin (m + 1) → ℝ) (z : E → ℝ) :
    z ∈ projectedFlowPolytope src dst s ↔ (∀ e, 0 ≤ z e) ∧ ∀ i : Fin (m + 1),
      ∑ e ∈ Finset.univ.filter (fun e ↦ src e = i), z e ≤
        s i + ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = i), z e := Iff.rfl

private lemma measurableSet_projectedFlowPolytope (src dst : E → Fin (m + 1))
    (s : Fin (m + 1) → ℝ) : MeasurableSet (projectedFlowPolytope src dst s) := by
  rw [projectedFlowPolytope_def, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun e' ↦
      measurableSet_le measurable_const (measurable_pi_apply e')).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_le (Finset.measurable_sum _ fun e' _ ↦ measurable_pi_apply e')
        (measurable_const.add (Finset.measurable_sum _ fun e' _ ↦ measurable_pi_apply e')))

private lemma realNetFlow_aug_castSucc (src dst : E → Fin (m + 1))
    (x : E ⊕ Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    realNetFlow (augSrc src) (augDst dst) x i.castSucc =
      x (Sum.inr i) + realNetFlow src dst (x ∘ Sum.inl) i := by
  classical
  simp only [realNetFlow, Fintype.sum_sum_type, Finset.sum_filter]
  have h1 : ∀ e, (if augSrc src (Sum.inl e) = i.castSucc then x (Sum.inl e) else 0) =
      if src e = i then x (Sum.inl e) else 0 := fun _ ↦ by simp [Fin.castSucc_inj]
  have h2 : ∀ j, (if augSrc src (Sum.inr j) = i.castSucc then x (Sum.inr j) else 0) =
      if j = i then x (Sum.inr j) else 0 := fun _ ↦ by simp [Fin.castSucc_inj]
  have h3 : ∀ e, (if augDst dst (Sum.inl e) = i.castSucc then x (Sum.inl e) else 0) =
      if dst e = i then x (Sum.inl e) else 0 := fun _ ↦ by simp [Fin.castSucc_inj]
  have h4 : ∀ j, (if augDst dst (Sum.inr j) = i.castSucc then x (Sum.inr j) else 0) = 0 :=
    fun _ ↦ by simp [(Fin.castSucc_ne_last i).symm]
  simp only [h1, h2, h3, h4, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Function.comp_apply]; ring

private lemma realNetFlow_aug_eq_iff (src dst : E → Fin (m + 1))
    (a : Fin (m + 2) → ℝ) (ha : ∑ v, a v = 0) (x : E ⊕ Fin (m + 1) → ℝ) :
    (∀ v, realNetFlow (augSrc src) (augDst dst) x v = a v) ↔
      ∀ i : Fin (m + 1), x (Sum.inr i) = a i.castSucc - realNetFlow src dst (x ∘ Sum.inl) i := by
  refine ⟨fun hx i ↦ ?_, fun hx v ↦ Fin.lastCases ?_ (fun i ↦ ?_) v⟩
  · have hi := hx i.castSucc; rw [realNetFlow_aug_castSucc] at hi; linarith
  · have hsum := sum_realNetFlow (augSrc src) (augDst dst) x
    rw [Fin.sum_univ_castSucc] at hsum ha
    have hcast : ∑ i : Fin (m + 1), realNetFlow (augSrc src) (augDst dst) x i.castSucc =
        ∑ i : Fin (m + 1), a i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by rw [realNetFlow_aug_castSucc, hx i]; ring
    linarith
  · rw [realNetFlow_aug_castSucc, hx i]; ring

/-- Unique flow lifting `z : E → ℝ` to the sink-augmented graph with net flow `a`. -/
def augLift (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) (z : E → ℝ) :
    E ⊕ Fin (m + 1) → ℝ
  | Sum.inl e => z e
  | Sum.inr i => a i.castSucc - realNetFlow src dst z i

@[simp, grind =] theorem augLift_inl (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ)
    (z : E → ℝ) (e : E) : augLift src dst a z (Sum.inl e) = z e := rfl

@[simp, grind =] theorem augLift_inr (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ)
    (z : E → ℝ) (i : Fin (m + 1)) :
    augLift src dst a z (Sum.inr i) = a i.castSucc - realNetFlow src dst z i := rfl

/-- Canonical linear equivalence between `flowKerSubspace` of a sink-augmented graph and `E → ℝ`. -/
def flowKerEquiv (src dst : E → Fin (m + 1)) :
    flowKerSubspace (augSrc src) (augDst dst) ≃ₗ[ℝ] (E → ℝ) where
  toFun y e := y.1 (Sum.inl e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨augLift src dst 0 z, by
    rw [mem_flowKerSubspace_iff]
    exact (realNetFlow_aug_eq_iff src dst 0 (by simp) _).mpr fun _ ↦ rfl⟩
  left_inv y := by
    ext (e | i)
    · rfl
    · exact ((realNetFlow_aug_eq_iff src dst 0 (by simp) y.1).mp y.2 i).symm
  right_inv _ := rfl

@[simp, grind =] theorem flowKerEquiv_apply (src dst : E → Fin (m + 1))
    (y : flowKerSubspace (augSrc src) (augDst dst)) (e : E) :
    flowKerEquiv src dst y e = y.1 (Sum.inl e) := rfl

@[simp, grind =] theorem flowKerEquiv_symm_inl (src dst : E → Fin (m + 1)) (z : E → ℝ) (e : E) :
    ((flowKerEquiv src dst).symm z).1 (Sum.inl e) = z e := rfl

@[simp, grind =] theorem flowKerEquiv_symm_inr (src dst : E → Fin (m + 1)) (z : E → ℝ)
    (i : Fin (m + 1)) :
    ((flowKerEquiv src dst).symm z).1 (Sum.inr i) = -realNetFlow src dst z i := by
  change (0 : Fin (m + 2) → ℝ) i.castSucc - realNetFlow src dst z i = _; simp

/-- `flowKerEquiv` maps `intFlowLattice` bijectively onto the standard lattice `ℤ^E ⊆ ℝ^E`. -/
theorem mem_intFlowLattice_iff_flowKerEquiv (src dst : E → Fin (m + 1))
    (y : flowKerSubspace (augSrc src) (augDst dst)) :
    y ∈ intFlowLattice (augSrc src) (augDst dst) ↔
      ∀ e : E, ∃ k : ℤ, flowKerEquiv src dst y e = k := by
  refine ⟨fun hy e ↦ hy (Sum.inl e), fun hz e ↦ ?_⟩
  have hy := (realNetFlow_aug_eq_iff src dst 0 (by simp) y.1).mp y.2
  cases e with
  | inl e => exact hz e
  | inr i =>
    rw [hy i, Pi.zero_apply, zero_sub, realNetFlow]
    choose k hk using hz
    refine ⟨(∑ e ∈ Finset.univ.filter (fun e ↦ dst e = i), k e) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = i), k e), ?_⟩
    have hsub : ∀ e : E, y.1 (Sum.inl e) = (k e : ℝ) := hk
    simp only [Int.cast_sub, Int.cast_sum, Function.comp_apply]; simp_rw [hsub]; ring

/-- Any two bases of a finite-dimensional real vector space related by unimodular integer
transition matrices define the exact same Haar measure. -/
theorem addHaar_eq_of_intBasis {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (b₁ b₂ : Module.Basis ι ℝ V)
    (h12 : ∀ i j, ∃ k : ℤ, b₁.toMatrix b₂ i j = k)
    (h21 : ∀ i j, ∃ k : ℤ, b₂.toMatrix b₁ i j = k) :
    b₁.addHaar = b₂.addHaar := by
  classical
  have : FiniteDimensional ℝ V := b₁.finiteDimensional_of_finite
  have : SecondCountableTopology V := b₁.equivFunL.toHomeomorph.secondCountableTopology
  rw [eq_comm, Module.Basis.addHaar_eq_iff, Module.Basis.coe_parallelepiped,
    MeasureTheory.Measure.addHaar_parallelepiped]
  choose A₀ hA using h12
  choose B₀ hB using h21
  let A : Matrix ι ι ℤ := Matrix.of A₀
  let B : Matrix ι ι ℤ := Matrix.of B₀
  have hM1 : b₁.toMatrix b₂ = (Int.castRingHom ℝ).mapMatrix A := by ext i j; exact hA i j
  have hM2 : b₂.toMatrix b₁ = (Int.castRingHom ℝ).mapMatrix B := by ext i j; exact hB i j
  have hmul : (Int.castRingHom ℝ).mapMatrix (A * B) = (1 : Matrix ι ι ℝ) := by
    rw [map_mul, ← hM1, ← hM2, Module.Basis.toMatrix_mul_toMatrix_flip]
  have hAB : A * B = 1 := by
    ext i j
    have hij := congrFun (congrFun hmul i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.one_apply] at hij ⊢
    by_cases h : i = j
    · subst h; simp only [↓reduceIte] at hij ⊢; exact_mod_cast hij
    · simp only [h, ↓reduceIte] at hij ⊢; exact_mod_cast hij
  have hdet_mul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet_unit : A.det = 1 ∨ A.det = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul).imp And.left And.left
  have hdet_real : |b₁.det b₂| = 1 := by
    rw [Module.Basis.det_apply, hM1, ← RingHom.map_det (Int.castRingHom ℝ) A]
    rcases hdet_unit with h | h <;> simp [h]
  rw [hdet_real, ENNReal.ofReal_one]

/-- Canonical `ℤ`-basis of `flowKerSubspace (augSrc src) (augDst dst)`. -/
noncomputable def intFlowBasis (src dst : E → Fin (m + 1)) :
    Module.Basis E ℝ (flowKerSubspace (augSrc src) (augDst dst)) :=
  (Pi.basisFun ℝ E).map (flowKerEquiv src dst).symm

/-- Intrinsic integer-flow lattice Haar measure on `flowKerSubspace (augSrc src) (augDst dst)`. -/
noncomputable def intFlowHaarMeasure (src dst : E → Fin (m + 1)) :
    Measure (flowKerSubspace (augSrc src) (augDst dst)) := (intFlowBasis src dst).addHaar

/-- Pushing `intFlowHaarMeasure` forward along `flowKerEquiv` yields Lebesgue `volume` on
`E → ℝ`. -/
theorem map_flowKerEquiv_intFlowHaarMeasure (src dst : E → Fin (m + 1)) :
    Measure.map (flowKerEquiv src dst) (intFlowHaarMeasure src dst) = volume := by
  classical
  let e : flowKerSubspace (augSrc src) (augDst dst) ≃L[ℝ] (E → ℝ) :=
    (flowKerEquiv src dst).toContinuousLinearEquiv
  have hbasis : (intFlowBasis src dst).map e.toLinearEquiv = Pi.basisFun ℝ E := by
    ext j; simp [intFlowBasis, e]
  rw [intFlowHaarMeasure,
    show (flowKerEquiv src dst : flowKerSubspace (augSrc src) (augDst dst) → (E → ℝ)) = e from rfl,
    Module.Basis.map_addHaar (intFlowBasis src dst) e, hbasis, Module.Basis.addHaar_def,
    Module.Basis.parallelepiped_basisFun, MeasureTheory.addHaarMeasure_eq_volume_pi]

/-- Translate of `augmentedFlowPolytope src dst a` into `flowKerSubspace` by
`augLift src dst a 0`. -/
def shiftedAugmentedPolytope (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) :
    Set (flowKerSubspace (augSrc src) (augDst dst)) :=
  {y | y.1 + augLift src dst a 0 ∈ augmentedFlowPolytope src dst a}

/-- `intFlowHaarMeasure` of `shiftedAugmentedPolytope` equals `volume` of
`projectedFlowPolytope`. -/
theorem intFlowHaarMeasure_shiftedAugmentedPolytope (src dst : E → Fin (m + 1))
    (a : Fin (m + 2) → ℝ) (ha : ∑ v, a v = 0) :
    intFlowHaarMeasure src dst (shiftedAugmentedPolytope src dst a) =
      volume (projectedFlowPolytope src dst (fun i ↦ a i.castSucc)) := by
  classical
  let e : flowKerSubspace (augSrc src) (augDst dst) ≃L[ℝ] (E → ℝ) :=
    (flowKerEquiv src dst).toContinuousLinearEquiv
  have hpre : shiftedAugmentedPolytope src dst a =
      e ⁻¹' projectedFlowPolytope src dst (fun i ↦ a i.castSucc) := by
    ext y
    simp only [shiftedAugmentedPolytope, Set.mem_ofPred_eq, augmentedFlowPolytope,
      mem_realFlowPolytope_iff, Set.mem_preimage, mem_projectedFlowPolytope_iff]
    have hy := (realNetFlow_aug_eq_iff src dst 0 (by simp) y.1).mp y.2
    have hnet : ∀ v, realNetFlow (augSrc src) (augDst dst) (y.1 + augLift src dst a 0) v = a v := by
      rw [realNetFlow_aug_eq_iff src dst a ha]; intro i
      have hi := hy i
      simp only [Pi.add_apply, augLift_inr, realNetFlow_zero, sub_zero, Pi.zero_apply,
        zero_sub] at hi ⊢
      have hcomp : ((y.1 + augLift src dst a 0) ∘ Sum.inl) = (y.1 ∘ Sum.inl) := by
        ext; simp [augLift]
      rw [hcomp, hi]; ring
    have he_eq : ∀ e', e y e' = y.1 (Sum.inl e') := fun _ ↦ rfl
    have hbal : (∀ e', 0 ≤ (y.1 + augLift src dst a 0) e') ↔
        (∀ e', 0 ≤ e y e') ∧ ∀ i : Fin (m + 1),
          ∑ e' ∈ Finset.univ.filter (fun e' ↦ src e' = i), e y e' ≤
            a i.castSucc + ∑ e' ∈ Finset.univ.filter (fun e' ↦ dst e' = i), e y e' := by
      constructor
      · intro h
        refine ⟨fun e' ↦ by simpa [he_eq, augLift] using h (Sum.inl e'), fun i ↦ ?_⟩
        have hi := h (Sum.inr i)
        simp only [Pi.add_apply, augLift_inr, realNetFlow_zero, sub_zero] at hi
        rw [hy i, Pi.zero_apply, zero_sub, realNetFlow] at hi
        simp only [Function.comp_apply, he_eq] at hi ⊢; linarith
      · rintro ⟨h1, h2⟩ (e' | i)
        · simpa [he_eq, augLift] using h1 e'
        · simp only [Pi.add_apply, augLift_inr, realNetFlow_zero, sub_zero]
          rw [hy i, Pi.zero_apply, zero_sub, realNetFlow]
          have hi := h2 i; simp only [Function.comp_apply, he_eq] at hi ⊢; linarith
    exact ⟨fun h ↦ hbal.mp h.1, fun h ↦ ⟨hbal.mpr h, hnet⟩⟩
  rw [hpre, ← map_flowKerEquiv_intFlowHaarMeasure src dst]
  exact (Measure.map_apply e.continuous.measurable
    (measurableSet_projectedFlowPolytope src dst _)).symm

/-- Normalized lattice volume `|E|! * intFlowHaarMeasure(P)` of the sink-augmented flow polytope. -/
noncomputable def normalizedFlowVolume (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) : ℝ :=
  ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
    (intFlowHaarMeasure src dst (shiftedAugmentedPolytope src dst a)).toReal

theorem normalizedFlowVolume_def (src dst : E → Fin (m + 1)) (a : Fin (m + 2) → ℝ) :
    normalizedFlowVolume src dst a = ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
      (intFlowHaarMeasure src dst (shiftedAugmentedPolytope src dst a)).toReal := rfl

/-- `normalizedFlowVolume` equals `|E|! * volume(projectedFlowPolytope).toReal` when `∑ a = 0`. -/
theorem normalizedFlowVolume_eq_factorial_mul_projected (src dst : E → Fin (m + 1))
    (a : Fin (m + 2) → ℝ) (ha : ∑ v, a v = 0) :
    normalizedFlowVolume src dst a = ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
      (volume (projectedFlowPolytope src dst (fun i ↦ a i.castSucc))).toReal := by
  rw [normalizedFlowVolume_def, intFlowHaarMeasure_shiftedAugmentedPolytope src dst a ha]

/-- Equivalence splitting `CRYEdge m` into internal edges on `Fin (m + 1)` and sink-exit edges. -/
def cryEdgeEquiv (m : ℕ) : CompleteEdge m ⊕ Fin (m + 1) ≃ CRYEdge m where
  toFun
    | Sum.inl e => ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last (m + 1)), Fin.castSucc_lt_last i⟩
  invFun e :=
    if h : e.1.2 = Fin.last (m + 1) then
      Sum.inr (e.1.1.castPred (fun h1 ↦ lt_irrefl _ (h ▸ h1 ▸ e.2)))
    else
      Sum.inl ⟨(e.1.1.castPred (fun h1 ↦ not_lt_of_ge (Fin.le_last _) (h1 ▸ e.2)),
        e.1.2.castPred h), by simpa only [Fin.lt_def, Fin.coe_castPred] using e.2⟩
  left_inv
    | Sum.inl e => by simp [Fin.castSucc_ne_last e.1.2]
    | Sum.inr _ => by simp
  right_inv e := by
    by_cases h : e.1.2 = Fin.last (m + 1)
    · simp only [h, ↓reduceDIte, Fin.castSucc_castPred]
      exact Subtype.ext (Prod.ext rfl h.symm)
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Fin.castSucc_castPred _ _) (Fin.castSucc_castPred _ _))

theorem cryEdgeEquiv_src (m : ℕ) (e : CompleteEdge m ⊕ Fin (m + 1)) :
    completeSrc (m + 1) (cryEdgeEquiv m e) = augSrc (completeSrc m) e := by cases e <;> rfl

theorem cryEdgeEquiv_dst (m : ℕ) (e : CompleteEdge m ⊕ Fin (m + 1)) :
    completeDst (m + 1) (cryEdgeEquiv m e) = augDst (completeDst m) e := by cases e <;> rfl

/-- Transporting `cryPolytope m` along `cryEdgeEquiv m` gives `augmentedFlowPolytope` of `K_{m+1}`
with net flow `unitNetFlow m`. -/
theorem preimage_cryPolytope_eq_augmented (m : ℕ) :
    (Equiv.piCongrLeft' (fun _ ↦ ℝ) (cryEdgeEquiv m)) ⁻¹' cryPolytope m =
      augmentedFlowPolytope (completeSrc m) (completeDst m) (unitNetFlow m) := by
  ext x
  simp only [Set.mem_preimage, mem_cryPolytope_iff, augmentedFlowPolytope, mem_realFlowPolytope_iff]
  have hnet_eq : ∀ v, realNetFlow (completeSrc (m + 1)) (completeDst (m + 1))
      ((Equiv.piCongrLeft' (fun _ ↦ ℝ) (cryEdgeEquiv m)) x) v =
      realNetFlow (augSrc (completeSrc m)) (augDst (completeDst m)) x v := fun v ↦ by
    simp only [realNetFlow, Finset.sum_filter]
    congr 1 <;> rw [← (cryEdgeEquiv m).sum_comp] <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
    · rw [cryEdgeEquiv_src, Equiv.piCongrLeft'_apply]; simp
    · rw [cryEdgeEquiv_dst, Equiv.piCongrLeft'_apply]; simp
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e ↦ by simpa [Equiv.piCongrLeft'_apply] using h1 (cryEdgeEquiv m e),
      fun v ↦ (hnet_eq v).symm.trans (h2 v)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun e ↦ by simpa [Equiv.piCongrLeft'_apply] using h1 ((cryEdgeEquiv m).symm e),
      fun v ↦ (hnet_eq v).trans (h2 v)⟩⟩

/-- Normalized lattice volume of the Chan--Robbins--Yuen polytope `CRY_{m+1}`. -/
noncomputable def cryNormalizedVolume (m : ℕ) : ℝ :=
  normalizedFlowVolume (completeSrc m) (completeDst m) (unitNetFlow m)

theorem cryNormalizedVolume_def (m : ℕ) :
    cryNormalizedVolume m = normalizedFlowVolume (completeSrc m) (completeDst m) (unitNetFlow m) :=
  rfl

end AugmentedFlowPolytope

/-! ### 3. Shear Subdivision, Zero-Volume, and Terminal Simplex Lemmas -/

section ReductionMoves

variable {m : ℕ} {E : Type*}

/-- Left reduction child source map: replaces `e₂ : j → k` with `i → k`, keeping `e₁ : i → j`. -/
def leftSrc [DecidableEq E] (src : E → Fin (m + 1)) (e₁ e₂ : E) : E → Fin (m + 1) :=
  Function.update src e₂ (src e₁)

/-- Right reduction child target map: replaces `e₁ : i → j` with `i → k`, keeping `e₂ : j → k`. -/
def rightDst [DecidableEq E] (dst : E → Fin (m + 1)) (e₁ e₂ : E) : E → Fin (m + 1) :=
  Function.update dst e₁ (dst e₂)

private lemma leftSrc_lt_dst [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) :
    ∀ e, leftSrc src e₁ e₂ e < dst e := fun e ↦ by
  by_cases h : e = e₂
  · subst h; simp only [leftSrc, Function.update_self]; exact (hlt e₁).trans (hjoin ▸ hlt e)
  · simp [leftSrc, h, hlt e]

private lemma src_lt_rightDst [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) :
    ∀ e, src e < rightDst dst e₁ e₂ e := fun e ↦ by
  by_cases h : e = e₁
  · subst h; simp only [rightDst, Function.update_self]; exact (hlt e).trans (hjoin ▸ hlt e₂)
  · simp [rightDst, h, hlt e]

private lemma ne_of_dst_eq_src {src dst : E → Fin (m + 1)} (hlt : ∀ e, src e < dst e)
    {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) : e₁ ≠ e₂ := fun h ↦ (hlt e₁).ne' (h ▸ hjoin)

end ReductionMoves

section Subdivision

variable {m : ℕ} {E : Type*} [Fintype E]

private lemma sum_split_two [DecidableEq E] {M : Type*} [AddCommMonoid M]
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (f : E → M) :
    ∑ e : E, f e = f e₁ + f e₂ + ∑ e ∈ (Finset.univ.erase e₂).erase e₁, f e := by
  have h1 : e₁ ∈ Finset.univ.erase e₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e₁⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₂), ← Finset.add_sum_erase _ _ h1]; abel

private lemma toLin'_transvection_apply [DecidableEq E] (e₁ e₂ : E) (c : ℝ) (z : E → ℝ) (e : E) :
    Matrix.toLin' (Matrix.transvection e₁ e₂ c) z e =
      if e = e₁ then z e₁ + c * z e₂ else z e := by
  rw [Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.single_mulVec_eq]
  by_cases he : e = e₁
  · subst he; simp
  · simp [he]

private lemma image_pieceLeft [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) (s : Fin (m + 1) → ℝ) :
    Matrix.toLin' (Matrix.transvection e₁ e₂ (-1 : ℝ)) ''
        {z ∈ projectedFlowPolytope src dst s | z e₂ ≤ z e₁} =
      projectedFlowPolytope (leftSrc src e₁ e₂) dst s := by
  set T := Matrix.toLin' (Matrix.transvection e₁ e₂ (-1 : ℝ))
  have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
  have hT : ∀ z e, T z e = if e = e₁ then z e₁ - z e₂ else z e := fun z e ↦ by
    simpa [T, sub_eq_add_neg] using toLin'_transvection_apply e₁ e₂ (-1) z e
  have hsum_bal : ∀ z : E → ℝ, ∀ v : Fin (m + 1),
      (∑ e ∈ Finset.univ.filter (fun e ↦ leftSrc src e₁ e₂ e = v), T z e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), T z e) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), z e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), z e) := fun z v ↦ by
    simp only [Finset.sum_filter]
    rw [sum_split_two hne, sum_split_two hne, sum_split_two hne, sum_split_two hne]
    have hr1 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if leftSrc src e₁ e₂ e = v then T z e else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if src e = v then z e else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [leftSrc, (Finset.mem_erase.mp he).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, hT]
    have hr2 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if dst e = v then T z e else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if dst e = v then z e else 0) :=
      Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1, hT]
    rw [hr1, hr2]
    simp only [leftSrc, Function.update_of_ne hne, Function.update_self, hT, ↓reduceIte, hne.symm]
    rw [← hjoin]
    by_cases h1 : src e₁ = v <;> by_cases h2 : dst e₁ = v <;> by_cases h3 : dst e₂ = v <;>
      simp [h1, h2, h3] <;> ring
  ext w; constructor
  · rintro ⟨z, ⟨⟨hpos, hbal⟩, hle⟩, rfl⟩
    refine ⟨fun e ↦ ?_, fun v ↦ by linarith [hsum_bal z v, hbal v]⟩
    rw [hT]; split_ifs <;> [linarith; exact hpos e]
  · rintro ⟨hpos, hbal⟩
    let z : E → ℝ := fun e ↦ if e = e₁ then w e₁ + w e₂ else w e
    have hTz : T z = w := by
      ext e; rw [hT]
      by_cases he : e = e₁
      · subst he; simp [z, hne.symm]
      · simp [z, he]
    refine ⟨z, ⟨⟨fun e ↦ ?_, fun v ↦ ?_⟩, ?_⟩, hTz⟩
    · simp only [z]; split_ifs <;> [linarith [hpos e₁, hpos e₂]; exact hpos e]
    · have := hsum_bal z v; rw [hTz] at this; linarith [hbal v]
    · simp only [z, ↓reduceIte, hne.symm]; linarith [hpos e₁]

private lemma image_pieceRight [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) (s : Fin (m + 1) → ℝ) :
    Matrix.toLin' (Matrix.transvection e₂ e₁ (-1 : ℝ)) ''
        {z ∈ projectedFlowPolytope src dst s | z e₁ ≤ z e₂} =
      projectedFlowPolytope src (rightDst dst e₁ e₂) s := by
  set T := Matrix.toLin' (Matrix.transvection e₂ e₁ (-1 : ℝ))
  have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
  have hT : ∀ z e, T z e = if e = e₂ then z e₂ - z e₁ else z e := fun z e ↦ by
    simpa [T, sub_eq_add_neg] using toLin'_transvection_apply e₂ e₁ (-1) z e
  have hsum_bal : ∀ z : E → ℝ, ∀ v : Fin (m + 1),
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), T z e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ rightDst dst e₁ e₂ e = v), T z e) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), z e) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), z e) := fun z v ↦ by
    simp only [Finset.sum_filter]
    rw [sum_split_two hne, sum_split_two hne, sum_split_two hne, sum_split_two hne]
    have hr1 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if src e = v then T z e else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if src e = v then z e else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, hT]
    have hr2 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if rightDst dst e₁ e₂ e = v then T z e else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if dst e = v then z e else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [rightDst, (Finset.mem_erase.mp he).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1, hT]
    rw [hr1, hr2]
    simp only [rightDst, Function.update_of_ne hne.symm, Function.update_self, hT, ↓reduceIte, hne]
    rw [← hjoin]
    by_cases h1 : src e₁ = v <;> by_cases h2 : dst e₁ = v <;> by_cases h3 : dst e₂ = v <;>
      simp [h1, h2, h3] <;> ring
  ext w; constructor
  · rintro ⟨z, ⟨⟨hpos, hbal⟩, hle⟩, rfl⟩
    refine ⟨fun e ↦ ?_, fun v ↦ by linarith [hsum_bal z v, hbal v]⟩
    rw [hT]; split_ifs <;> [linarith; exact hpos e]
  · rintro ⟨hpos, hbal⟩
    let z : E → ℝ := fun e ↦ if e = e₂ then w e₂ + w e₁ else w e
    have hTz : T z = w := by
      ext e; rw [hT]
      by_cases he : e = e₂
      · subst he; simp [z, hne]
      · simp [z, he]
    refine ⟨z, ⟨⟨fun e ↦ ?_, fun v ↦ ?_⟩, ?_⟩, hTz⟩
    · simp only [z]; split_ifs <;> [linarith [hpos e₁, hpos e₂]; exact hpos e]
    · have := hsum_bal z v; rw [hTz] at this; linarith [hbal v]
    · simp only [z, ↓reduceIte, hne]; linarith [hpos e₂]

private lemma volume_eq_hyperplane_zero {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    volume {z : E → ℝ | z e₁ = z e₂} = 0 := by
  classical
  let K : Submodule ℝ (E → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e₁ -
      LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e₂)
  have hK : ({z : E → ℝ | z e₁ = z e₂} : Set (E → ℝ)) = (K : Set (E → ℝ)) := by
    ext z; simp [K, sub_eq_zero]
  have hne_top : K ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single e₁ (1 : ℝ) ∈ K := htop.symm ▸ Submodule.mem_top
    simp [K, hne.symm] at hmem
  rw [hK]; exact MeasureTheory.Measure.addHaar_submodule volume K hne_top

private lemma volume_coord_zero_eq_zero (e₀ : E) :
    volume {z : E → ℝ | z e₀ = 0} = 0 := by
  classical
  let K : Submodule ℝ (E → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e₀)
  have hK : ({z : E → ℝ | z e₀ = 0} : Set (E → ℝ)) = (K : Set (E → ℝ)) := by ext z; simp [K]
  have hne_top : K ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single e₀ (1 : ℝ) ∈ K := htop.symm ▸ Submodule.mem_top
    simp [K] at hmem
  rw [hK]; exact MeasureTheory.Measure.addHaar_submodule volume K hne_top

/-- **Shear subdivision identity**: for any reducible edge pair `(e₁, e₂)` with `dst e₁ = src e₂`
in an acyclic ordered multigraph, the Lebesgue volume of `projectedFlowPolytope` is the sum of
the volumes of its left and right reduction children. -/
theorem volume_projectedFlowPolytope_eq_add_children [DecidableEq E]
    {src dst : E → Fin (m + 1)} (hlt : ∀ e, src e < dst e)
    {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) (s : Fin (m + 1) → ℝ) :
    volume (projectedFlowPolytope src dst s) =
      volume (projectedFlowPolytope (leftSrc src e₁ e₂) dst s) +
        volume (projectedFlowPolytope src (rightDst dst e₁ e₂) s) := by
  have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
  let P := projectedFlowPolytope src dst s
  let PL := {z ∈ P | z e₂ ≤ z e₁}
  let PR := {z ∈ P | z e₁ ≤ z e₂}
  have hunion : P = PL ∪ PR := by
    ext z; simp only [PL, PR, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ (le_total (z e₂) (z e₁)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hinter_zero : volume (PL ∩ PR) = 0 :=
    measure_mono_null (fun z ⟨h1, h2⟩ ↦ le_antisymm h2.2 h1.2) (volume_eq_hyperplane_zero hne)
  have hPR_meas : MeasurableSet PR :=
    (measurableSet_projectedFlowPolytope src dst s).inter
      (measurableSet_le (measurable_pi_apply e₁) (measurable_pi_apply e₂))
  have hvol_split : volume P = volume PL + volume PR := by
    have h : volume (PL ∪ PR) + volume (PL ∩ PR) = volume PL + volume PR :=
      measure_union_add_inter PL hPR_meas
    rw [← hunion, hinter_zero, add_zero] at h
    exact h
  have hvol_L : volume (projectedFlowPolytope (leftSrc src e₁ e₂) dst s) = volume PL := by
    rw [← image_pieceLeft hlt hjoin s, MeasureTheory.Measure.addHaar_image_linearMap,
      LinearMap.det_toLin', Matrix.det_transvection_of_ne e₁ e₂ hne, abs_one,
      ENNReal.ofReal_one, one_mul]
  have hvol_R : volume (projectedFlowPolytope src (rightDst dst e₁ e₂) s) = volume PR := by
    rw [← image_pieceRight hlt hjoin s, MeasureTheory.Measure.addHaar_image_linearMap,
      LinearMap.det_toLin', Matrix.det_transvection_of_ne e₂ e₁ hne.symm, abs_one,
      ENNReal.ofReal_one, one_mul]
  rw [hvol_L, hvol_R, hvol_split]

/-- If some nonzero vertex `v` has no incoming edges and at least one outgoing edge `e₀`, then
`projectedFlowPolytope src dst (unitSource m)` has Lebesgue measure `0`. -/
theorem volume_projectedFlowPolytope_eq_zero_of_indeg_zero_outdeg_pos
    {src dst : E → Fin (m + 1)} {v : Fin (m + 1)} (hv : v ≠ 0)
    (hin : ∀ e, dst e ≠ v) {e₀ : E} (hout : src e₀ = v) :
    volume (projectedFlowPolytope src dst (unitSource m)) = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) (volume_coord_zero_eq_zero e₀)
  have hbal := hz.2 v
  have hin_empty : Finset.univ.filter (fun e ↦ dst e = v) = ∅ := by ext e; simp [hin e]
  rw [unitSource_of_ne_zero m hv, hin_empty, Finset.sum_empty, add_zero] at hbal
  have hle : z e₀ ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), z e :=
    Finset.single_le_sum (fun e _ ↦ hz.1 e) (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hout⟩)
  exact le_antisymm (hle.trans hbal) (hz.1 e₀)

/-- If every edge starts at vertex `0`, then `projectedFlowPolytope src dst (unitSource m)` is
a coordinate reindexing of the unit orthant simplex, hence has volume `(1 / |E|!)`. -/
theorem volume_projectedFlowPolytope_terminal {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) (hzero : ∀ e, src e = 0) :
    volume (projectedFlowPolytope src dst (unitSource m)) =
      ENNReal.ofReal (((Nat.factorial (Fintype.card E) : ℕ) : ℝ)⁻¹) := by
  let d := Fintype.card E
  let eqv : E ≃ Fin d := Fintype.equivFin E
  let meqv : (E → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqv
  have hmp : MeasurePreserving meqv volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eqv
  have hpre : projectedFlowPolytope src dst (unitSource m) =
      meqv ⁻¹' MeasureTheory.orthantSimplex d 1 := by
    ext z
    simp only [mem_projectedFlowPolytope_iff, Set.mem_preimage,
      MeasureTheory.mem_orthantSimplex_iff]
    have hdst_ne0 : ∀ e : E, dst e ≠ 0 := fun e h ↦ lt_irrefl _ (hzero e ▸ h ▸ hlt e)
    have hmeqv_apply : ∀ i : Fin d, meqv z i = z (eqv.symm i) := fun i ↦ by
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d ↦ ℝ) eqv z (eqv.symm i)
      simpa [meqv] using this
    have hsum_eq : ∑ i : Fin d, meqv z i = ∑ e : E, z e := by
      simp_rw [hmeqv_apply]; exact eqv.symm.sum_comp z
    have hpos_iff : (∀ e : E, 0 ≤ z e) ↔ (∀ i : Fin d, 0 ≤ meqv z i) := by
      simp_rw [hmeqv_apply]
      exact ⟨fun h i ↦ h (eqv.symm i), fun h e ↦ by simpa using h (eqv e)⟩
    have hsrc0 : Finset.univ.filter (fun e ↦ src e = 0) = Finset.univ := by ext e; simp [hzero e]
    have hdst0 : Finset.univ.filter (fun e ↦ dst e = 0) = ∅ := by ext e; simp [hdst_ne0 e]
    refine ⟨fun ⟨hpos, hbal⟩ ↦
        ⟨hpos_iff.mp hpos, by rw [hsum_eq]; simpa [hsrc0, hdst0] using hbal 0⟩,
      fun ⟨hpos, hsum⟩ ↦ ⟨hpos_iff.mpr hpos, fun i ↦ ?_⟩⟩
    by_cases hi : i = 0
    · subst hi
      rw [hsrc0, hdst0, unitSource_zero, Finset.sum_empty, add_zero, ← hsum_eq]
      exact hsum
    · have hsrci : Finset.univ.filter (fun e ↦ src e = i) = ∅ := by
        ext e; simp [hzero e, Ne.symm hi]
      rw [hsrci, Finset.sum_empty, unitSource_of_ne_zero m hi, zero_add]
      exact Finset.sum_nonneg fun e _ ↦ (hpos_iff.mpr hpos) e
  rw [hpre, hmp.measure_preimage (MeasureTheory.measurableSet_orthantSimplex d 1).nullMeasurableSet,
    MeasureTheory.volume_orthantSimplex d zero_le_one, one_pow, one_div]

end Subdivision

/-! ### 4. Kostant Integer Flows and the Postnikov--Stanley / Baldoni--Vergne Formula -/

section KostantVolume

variable {m : ℕ} {E : Type*} [Fintype E]

/-- Indegree of vertex `v` in the ordered multigraph `(src, dst)`. -/
def inDeg (dst : E → Fin (m + 1)) (v : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter (fun e ↦ dst e = v)).card

theorem inDeg_def (dst : E → Fin (m + 1)) (v : Fin (m + 1)) :
    inDeg dst v = (Finset.univ.filter (fun e ↦ dst e = v)).card := rfl

/-- Nonnegative integer Kostant flows on `(src, dst)` with exit sink `m + 1` and net flow
`(0, indeg(1) - 1, ..., indeg(m) - 1)` on `{0, ..., m}`. -/
@[ext]
structure KostantFlow (src dst : E → Fin (m + 1)) where
  /-- Edge flow values on internal edges `E`. -/
  edge : E → ℕ
  /-- Exit flow values on sink edges `i → m + 1`. -/
  exit : Fin (m + 1) → ℕ
  /-- Vertex balance equation at every `v : Fin (m + 1)`. -/
  balance : ∀ v : Fin (m + 1),
    (exit v : ℤ) + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (edge e : ℤ) =
      (if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) +
        ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), (edge e : ℤ)

private lemma kostantFlow_sum_le {src dst : E → Fin (m + 1)} (hlt : ∀ e, src e < dst e)
    (x : KostantFlow src dst) :
    ∀ k : ℕ, ∀ v : Fin (m + 1), v.val ≤ k →
      x.exit v + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x.edge e ≤
        (Fintype.card E + 1) ^ (k + 1) := by
  intro k; induction k with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext (Nat.le_zero.mp hv); subst hv0
    have h0 := x.balance 0
    have hdst0 : Finset.univ.filter (fun e ↦ dst e = 0) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; exact Nat.not_lt_zero _ (h ▸ hlt e)
    simp only [↓reduceIte, hdst0, Finset.sum_empty, add_zero] at h0
    have hnat : x.exit 0 + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = 0), x.edge e = 0 := by
      exact_mod_cast h0
    omega
  | succ k ih =>
    intro v hv
    have hbal := x.balance v
    have hbound : ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), x.edge e ≤
        (Finset.univ.filter (fun e ↦ dst e = v)).card * (Fintype.card E + 1) ^ (k + 1) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun e he ↦ ?_
      have hed : dst e = v := (Finset.mem_filter.mp he).2
      have h1 : x.edge e ≤ ∑ e' ∈ Finset.univ.filter (fun e' ↦ src e' = src e), x.edge e' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
      exact (h1.trans (Nat.le_add_left _ _)).trans
        (ih (src e) (Nat.lt_succ_iff.mp (lt_of_lt_of_le (hed ▸ hlt e) hv)))
    have hcard_le : (Finset.univ.filter (fun e ↦ dst e = v)).card ≤ Fintype.card E :=
      Finset.card_le_univ _
    have hsupply : (if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) ≤ (Fintype.card E : ℤ) := by
      split_ifs <;> [positivity; (have : inDeg dst v ≤ Fintype.card E := hcard_le; omega)]
    have hlhs : ((x.exit v + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x.edge e : ℕ) : ℤ) ≤
        (Fintype.card E : ℤ) +
          ((∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), x.edge e : ℕ) : ℤ) := by
      push_cast; linarith
    have hlhs_nat : x.exit v + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x.edge e ≤
        Fintype.card E + ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), x.edge e := by
      exact_mod_cast hlhs
    have hpow_ge : Fintype.card E ≤ (Fintype.card E + 1) ^ (k + 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
    calc x.exit v + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), x.edge e
        ≤ Fintype.card E + Fintype.card E * (Fintype.card E + 1) ^ (k + 1) :=
          hlhs_nat.trans (Nat.add_le_add_left (hbound.trans (Nat.mul_le_mul_right _ hcard_le)) _)
      _ ≤ (Fintype.card E + 1) ^ (k + 1) + Fintype.card E * (Fintype.card E + 1) ^ (k + 1) :=
          Nat.add_le_add_right hpow_ge _
      _ = (Fintype.card E + 1) ^ (k + 2) := by rw [pow_succ']; ring

/-- Every acyclic ordered multigraph has only finitely many Kostant integer flows. -/
theorem finite_kostantFlow {src dst : E → Fin (m + 1)} (hlt : ∀ e, src e < dst e) :
    Finite (KostantFlow src dst) := by
  let B : ℕ := (Fintype.card E + 1) ^ (m + 1) + 1
  let f : KostantFlow src dst → (E → Fin B) × (Fin (m + 1) → Fin B) := fun x ↦
    (fun e ↦ ⟨x.edge e, by
        have h1 : x.edge e ≤ ∑ e' ∈ Finset.univ.filter (fun e' ↦ src e' = src e), x.edge e' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
        have h2 := kostantFlow_sum_le hlt x m (src e) (Nat.le_of_lt_succ (src e).isLt)
        omega⟩,
      fun v ↦ ⟨x.exit v, by
        have h2 := kostantFlow_sum_le hlt x m v (Nat.le_of_lt_succ v.isLt); omega⟩)
  refine Finite.of_injective f fun x y hxy ↦ ?_
  ext e
  · exact congrArg (fun p ↦ (p.1 e).val) hxy
  · exact congrArg (fun p ↦ (p.2 e).val) hxy

/-- If some nonzero vertex `v` has indegree `0`, then `KostantFlow src dst` is empty. -/
theorem isEmpty_kostantFlow_of_inDeg_zero {src dst : E → Fin (m + 1)}
    {v : Fin (m + 1)} (hv : v ≠ 0) (hin : inDeg dst v = 0) :
    IsEmpty (KostantFlow src dst) := by
  refine ⟨fun x ↦ ?_⟩
  have hbal := x.balance v
  have hempty : Finset.univ.filter (fun e ↦ dst e = v) = ∅ := Finset.card_eq_zero.mp hin
  simp only [hv, ↓reduceIte, hin, CharP.cast_eq_zero, zero_sub, hempty, Finset.sum_empty,
    add_zero] at hbal
  have hsum_nonneg : (0 : ℤ) ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (x.edge e : ℤ) :=
    Finset.sum_nonneg fun e _ ↦ Int.natCast_nonneg (x.edge e)
  linarith [Int.natCast_nonneg (x.exit v)]

/-- If every edge starts at `0` and every nonzero vertex has positive indegree, then
`KostantFlow src dst` has a unique element. -/
theorem unique_kostantFlow_of_src_zero {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) (hzero : ∀ e, src e = 0)
    (hin : ∀ v : Fin (m + 1), v ≠ 0 → 0 < inDeg dst v) :
    Nonempty (Unique (KostantFlow src dst)) := by
  have hdst_ne0 : ∀ e : E, dst e ≠ 0 := fun e h ↦ lt_irrefl _ (hzero e ▸ h ▸ hlt e)
  let x0 : KostantFlow src dst :=
    { edge := fun _ ↦ 0
      exit := fun v ↦ if v = 0 then 0 else inDeg dst v - 1
      balance := fun v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · have hsrci : Finset.univ.filter (fun e ↦ src e = v) = ∅ := by
            ext e; simp [hzero e, Ne.symm hv]
          have hpos : 1 ≤ inDeg dst v := hin v hv
          simp only [hv, ↓reduceIte, hsrci, add_zero, CharP.cast_eq_zero, Finset.sum_const_zero]
          omega }
  refine ⟨⟨⟨x0⟩, fun x ↦ ?_⟩⟩
  have hx0_all : x.exit 0 = 0 ∧ ∀ e : E, x.edge e = 0 := by
    have h0 := x.balance 0
    have hsrc0 : Finset.univ.filter (fun e ↦ src e = 0) = Finset.univ := by ext e; simp [hzero e]
    have hdst0 : Finset.univ.filter (fun e ↦ dst e = 0) = ∅ := by ext e; simp [hdst_ne0 e]
    simp only [↓reduceIte, hsrc0, hdst0, Finset.sum_empty, add_zero] at h0
    have hnat : x.exit 0 + ∑ e : E, x.edge e = 0 := by exact_mod_cast h0
    have hsum0 : ∑ e : E, x.edge e = 0 := by omega
    exact ⟨by omega, fun e ↦ Finset.sum_eq_zero_iff.mp hsum0 e (Finset.mem_univ e)⟩
  ext e
  · exact hx0_all.2 e
  · by_cases hv : e = 0
    · subst hv; exact hx0_all.1
    · have hbal := x.balance e
      have hsrci : Finset.univ.filter (fun e' ↦ src e' = e) = ∅ := by
        ext e'; simp [hzero e', Ne.symm hv]
      have hdst_zero : ∑ e' ∈ Finset.univ.filter (fun e' ↦ dst e' = e), (x.edge e' : ℤ) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by simp [hx0_all.2 e']
      simp only [hv, ↓reduceIte, hsrci, Finset.sum_empty, add_zero, hdst_zero] at hbal
      have hpos : 1 ≤ inDeg dst e := hin e hv
      simp only [x0, hv, ↓reduceIte]; omega

private lemma inDeg_rightDst [DecidableEq E] {dst : E → Fin (m + 1)}
    (e₁ e₂ : E) (v : Fin (m + 1)) :
    (inDeg (rightDst dst e₁ e₂) v : ℤ) =
      (inDeg dst v : ℤ) + (if dst e₂ = v then 1 else 0) - (if dst e₁ = v then 1 else 0) := by
  simp only [inDeg, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)]
  have hrest : ∑ e ∈ Finset.univ.erase e₁, (if rightDst dst e₁ e₂ e = v then 1 else 0) =
      ∑ e ∈ Finset.univ.erase e₁, (if dst e = v then 1 else 0) :=
    Finset.sum_congr rfl fun e he ↦ by simp [rightDst, (Finset.mem_erase.mp he).1]
  rw [hrest]; simp only [rightDst, Function.update_self, Nat.cast_add]
  by_cases h1 : dst e₁ = v <;> by_cases h2 : dst e₂ = v
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]; ring
  · simp [h1, h2]

/-- Balance equivalence for the left Morales--Shi branch `f e₂ ≤ f e₁`. -/
theorem kostantFlow_balance_left_iff [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂)
    (f : E → ℕ) (b : Fin (m + 1) → ℕ) (hle : f e₂ ≤ f e₁) :
    (∀ v, (b v : ℤ) + ∑ e ∈ Finset.univ.filter (fun e ↦ leftSrc src e₁ e₂ e = v),
        ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ) =
      (if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) +
        ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v),
          ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ)) ↔
    (∀ v, (b v : ℤ) + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (f e : ℤ) =
      (if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) +
        ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), (f e : ℤ)) := by
  have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
  have hdiff : ∀ v : Fin (m + 1),
      (∑ e ∈ Finset.univ.filter (fun e ↦ leftSrc src e₁ e₂ e = v),
          ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ)) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v),
          ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ)) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (f e : ℤ)) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), (f e : ℤ)) := fun v ↦ by
    simp only [Finset.sum_filter]
    rw [sum_split_two hne, sum_split_two hne, sum_split_two hne, sum_split_two hne]
    have hr1 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if leftSrc src e₁ e₂ e = v then ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ) else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if src e = v then (f e : ℤ) else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [leftSrc, (Finset.mem_erase.mp he).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1]
    have hr2 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if dst e = v then ((Function.update f e₁ (f e₁ - f e₂)) e : ℤ) else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if dst e = v then (f e : ℤ) else 0) :=
      Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1]
    rw [hr1, hr2]
    simp only [leftSrc, Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Function.update_self, Nat.cast_sub hle]
    rw [← hjoin]
    by_cases h1 : src e₁ = v <;> by_cases h2 : dst e₁ = v <;> by_cases h3 : dst e₂ = v <;>
      simp [h1, h2, h3] <;> ring
  constructor <;> intro h v <;> linarith [h v, hdiff v]

/-- Balance equivalence for the right Morales--Shi branch `f e₁ < f e₂`. -/
theorem kostantFlow_balance_right_iff [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂)
    (f : E → ℕ) (b : Fin (m + 1) → ℕ) (hlt_f : f e₁ < f e₂) :
    (∀ v, (b v : ℤ) + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v),
        ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ) =
      (if v = 0 then (0 : ℤ) else (inDeg (rightDst dst e₁ e₂) v : ℤ) - 1) +
        ∑ e ∈ Finset.univ.filter (fun e ↦ rightDst dst e₁ e₂ e = v),
          ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ)) ↔
    (∀ v, (b v : ℤ) + ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (f e : ℤ) =
      (if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) +
        ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), (f e : ℤ)) := by
  have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
  have hd1_ne0 : dst e₁ ≠ 0 := fun h0 ↦ Nat.not_lt_zero _ (h0 ▸ hlt e₁)
  have hd2_ne0 : dst e₂ ≠ 0 := fun h0 ↦ Nat.not_lt_zero _ (h0 ▸ hlt e₂)
  have hcast : ((f e₂ - f e₁ - 1 : ℕ) : ℤ) = (f e₂ : ℤ) - (f e₁ : ℤ) - 1 := by omega
  have hdiff : ∀ v : Fin (m + 1),
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v),
          ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ)) -
        ((if v = 0 then (0 : ℤ) else (inDeg (rightDst dst e₁ e₂) v : ℤ) - 1) +
          ∑ e ∈ Finset.univ.filter (fun e ↦ rightDst dst e₁ e₂ e = v),
            ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ)) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), (f e : ℤ)) -
        ((if v = 0 then (0 : ℤ) else (inDeg dst v : ℤ) - 1) +
          ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), (f e : ℤ)) := fun v ↦ by
    rw [inDeg_rightDst e₁ e₂ v]
    simp only [Finset.sum_filter]
    rw [sum_split_two hne, sum_split_two hne, sum_split_two hne, sum_split_two hne]
    have hr1 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if src e = v then ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ) else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if src e = v then (f e : ℤ) else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1]
    have hr2 : ∑ e ∈ (Finset.univ.erase e₂).erase e₁,
        (if rightDst dst e₁ e₂ e = v then ((Function.update f e₂ (f e₂ - f e₁ - 1)) e : ℤ)
          else 0) =
        ∑ e ∈ (Finset.univ.erase e₂).erase e₁, (if dst e = v then (f e : ℤ) else 0) :=
      Finset.sum_congr rfl fun e he ↦ by
        simp [rightDst, (Finset.mem_erase.mp he).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1]
    rw [hr1, hr2]
    simp only [rightDst, Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Function.update_self, hcast]
    rw [← hjoin]
    by_cases hv0 : v = 0
    · subst hv0; simp only [↓reduceIte, hd1_ne0, hd2_ne0]
    · simp only [hv0, ↓reduceIte]
      by_cases h1 : src e₁ = v <;> by_cases h2 : dst e₁ = v <;> by_cases h3 : dst e₂ = v <;>
        simp [h1, h2, h3] <;> ring
  constructor <;> intro h v <;> linarith [h v, hdiff v]

/-- **Morales--Shi reduction bijection** for Kostant integer flows: for any reducible edge pair
`(e₁, e₂)` with `dst e₁ = src e₂`, `KostantFlow src dst` splits bijectively into
`KostantFlow (leftSrc src e₁ e₂) dst ⊕ KostantFlow src (rightDst dst e₁ e₂)`. -/
def kostantFlowEquiv [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) :
    KostantFlow src dst ≃
      KostantFlow (leftSrc src e₁ e₂) dst ⊕ KostantFlow src (rightDst dst e₁ e₂) where
  toFun x :=
    if h : x.edge e₂ ≤ x.edge e₁ then
      Sum.inl ⟨Function.update x.edge e₁ (x.edge e₁ - x.edge e₂), x.exit,
        (kostantFlow_balance_left_iff hlt hjoin x.edge x.exit h).mpr x.balance⟩
    else
      Sum.inr ⟨Function.update x.edge e₂ (x.edge e₂ - x.edge e₁ - 1), x.exit,
        (kostantFlow_balance_right_iff hlt hjoin x.edge x.exit (Nat.lt_of_not_ge h)).mpr x.balance⟩
  invFun
    | Sum.inl y =>
      ⟨Function.update y.edge e₁ (y.edge e₁ + y.edge e₂), y.exit, by
        have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
        have hle : Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₂ ≤
            Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₁ := by simp [hne.symm]
        have hupd : Function.update (Function.update y.edge e₁ (y.edge e₁ + y.edge e₂)) e₁
            (Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₁ -
              Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₂) = y.edge := by
          ext e; by_cases he : e = e₁
          · subst he; simp [hne.symm]
          · simp [he]
        exact (kostantFlow_balance_left_iff hlt hjoin _ y.exit hle).mp (hupd.symm ▸ y.balance)⟩
    | Sum.inr z =>
      ⟨Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1), z.exit, by
        have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
        have hlt_f : Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₁ <
            Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₂ := by
          simp only [Function.update_of_ne hne, Function.update_self]; omega
        have hupd : Function.update (Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1)) e₂
            (Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₂ -
              Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₁ - 1) = z.edge := by
          ext e; by_cases he : e = e₂
          · subst he; simp only [Function.update_self, Function.update_of_ne hne]; omega
          · simp [he]
        exact (kostantFlow_balance_right_iff hlt hjoin _ z.exit hlt_f).mp (hupd.symm ▸ z.balance)⟩
  left_inv x := by
    have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
    by_cases h : x.edge e₂ ≤ x.edge e₁ <;> simp only [h, ↓reduceDIte] <;> ext e
    · by_cases he : e = e₁
      · subst he; simp only [Function.update_self, Function.update_of_ne hne.symm]; omega
      · simp [he]
    · rfl
    · by_cases he : e = e₂
      · subst he; simp only [Function.update_self, Function.update_of_ne hne]; omega
      · simp [he]
    · rfl
  right_inv
    | Sum.inl y => by
      have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
      have hle : Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₂ ≤
          Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) e₁ := by simp [hne.symm]
      simp only [hle, ↓reduceDIte]; congr 1; ext e
      · by_cases he : e = e₁
        · subst he; simp [hne.symm]
        · simp [he]
      · rfl
    | Sum.inr z => by
      have hne : e₁ ≠ e₂ := ne_of_dst_eq_src hlt hjoin
      have hnot : ¬ Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₂ ≤
          Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) e₁ := by
        simp only [Function.update_self, Function.update_of_ne hne]; omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext e
      · by_cases he : e = e₂
        · subst he; simp only [Function.update_self, Function.update_of_ne hne]; omega
        · simp [he]
      · rfl

@[simp, grind =]
theorem kostantFlowEquiv_symm_inl_edge [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂)
    (y : KostantFlow (leftSrc src e₁ e₂) dst) :
    ((kostantFlowEquiv hlt hjoin).symm (Sum.inl y)).edge =
      Function.update y.edge e₁ (y.edge e₁ + y.edge e₂) := rfl

@[simp, grind =]
theorem kostantFlowEquiv_symm_inr_edge [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂)
    (z : KostantFlow src (rightDst dst e₁ e₂)) :
    ((kostantFlowEquiv hlt hjoin).symm (Sum.inr z)).edge =
      Function.update z.edge e₂ (z.edge e₂ + z.edge e₁ + 1) := rfl

private lemma volume_projectedFlowPolytope_ne_top {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) :
    volume (projectedFlowPolytope src dst (unitSource m)) ≠ ⊤ := by
  have hbound : ∀ k : ℕ, ∀ z ∈ projectedFlowPolytope src dst (unitSource m),
      ∀ v : Fin (m + 1), v.val ≤ k →
        ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), z e ≤
          ((Fintype.card E + 1 : ℝ) ^ (k + 1)) := by
    intro k; induction k with
    | zero =>
      intro z hz v hv
      have hv0 : v = 0 := Fin.ext (Nat.le_zero.mp hv); subst hv0
      have h0 := hz.2 0
      have hdst0 : Finset.univ.filter (fun e ↦ dst e = 0) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h; exact Nat.not_lt_zero _ (h ▸ hlt e)
      rw [unitSource_zero, hdst0, Finset.sum_empty, add_zero] at h0
      exact h0.trans (by rw [pow_one]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)])
    | succ k ih =>
      intro z hz v hv
      have hbal := hz.2 v
      have hunit : unitSource m v ≤ 1 := by by_cases hv0 : v = 0 <;> simp [hv0]
      have hin_le : ∑ e ∈ Finset.univ.filter (fun e ↦ dst e = v), z e ≤
          ((Finset.univ.filter (fun e ↦ dst e = v)).card : ℝ) *
            ((Fintype.card E + 1 : ℝ) ^ (k + 1)) := by
        have hnsmul := Finset.sum_le_card_nsmul (Finset.univ.filter (fun e ↦ dst e = v)) z
          ((Fintype.card E + 1 : ℝ) ^ (k + 1)) fun e he ↦ by
            have hed : dst e = v := (Finset.mem_filter.mp he).2
            have h1 : z e ≤ ∑ e' ∈ Finset.univ.filter (fun e' ↦ src e' = src e), z e' :=
              Finset.single_le_sum (fun e' _ ↦ hz.1 e')
                (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
            exact h1.trans (ih z hz (src e) (Nat.lt_succ_iff.mp (lt_of_lt_of_le (hed ▸ hlt e) hv)))
        simpa [nsmul_eq_mul] using hnsmul
      have hcard_le : ((Finset.univ.filter (fun e ↦ dst e = v)).card : ℝ) ≤
          (Fintype.card E : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.filter (fun e ↦ dst e = v)))
      have hpow_ge1 : (1 : ℝ) ≤ (Fintype.card E + 1 : ℝ) ^ (k + 1) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)])
      have hmul := mul_le_mul_of_nonneg_right hcard_le
        (by positivity : (0 : ℝ) ≤ (Fintype.card E + 1 : ℝ) ^ (k + 1))
      calc ∑ e ∈ Finset.univ.filter (fun e ↦ src e = v), z e
          ≤ 1 + (Fintype.card E : ℝ) * ((Fintype.card E + 1 : ℝ) ^ (k + 1)) := by linarith
        _ ≤ (Fintype.card E + 1 : ℝ) ^ (k + 1) +
            (Fintype.card E : ℝ) * ((Fintype.card E + 1 : ℝ) ^ (k + 1)) := by linarith
        _ = (Fintype.card E + 1 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring
  let M : ℝ := (Fintype.card E + 1 : ℝ) ^ (m + 1)
  have hsub : projectedFlowPolytope src dst (unitSource m) ⊆
      Set.Icc (0 : E → ℝ) (fun _ ↦ M) := by
    intro z hz
    refine ⟨hz.1, fun e ↦ ?_⟩
    have h1 : z e ≤ ∑ e' ∈ Finset.univ.filter (fun e' ↦ src e' = src e), z e' :=
      Finset.single_le_sum (fun e' _ ↦ hz.1 e') (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
    exact h1.trans (hbound m z hz (src e) (Nat.le_of_lt_succ (src e).isLt))
  exact ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top.ne) (measure_mono hsub)

private def redDefect (src dst : E → Fin (m + 1)) : ℕ :=
  m * Fintype.card E - ∑ e : E, ((dst e).val - (src e).val)

private lemma sum_edge_length_le {src dst : E → Fin (m + 1)} :
    ∑ e : E, ((dst e).val - (src e).val) ≤ m * Fintype.card E := by
  calc ∑ e : E, ((dst e).val - (src e).val)
      ≤ ∑ _e : E, m := Finset.sum_le_sum fun e _ ↦ by have := (dst e).isLt; omega
    _ = m * Fintype.card E := by simp [mul_comm]

private lemma redDefect_left_lt [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) :
    redDefect (leftSrc src e₁ e₂) dst < redDefect src dst := by
  have hsum_lt : ∑ e : E, ((dst e).val - (src e).val) <
      ∑ e : E, ((dst e).val - (leftSrc src e₁ e₂ e).val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₂),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₂)]
    have hrest : ∑ e ∈ Finset.univ.erase e₂, ((dst e).val - (src e).val) =
        ∑ e ∈ Finset.univ.erase e₂, ((dst e).val - (leftSrc src e₁ e₂ e).val) :=
      Finset.sum_congr rfl fun e he ↦ by simp [leftSrc, (Finset.mem_erase.mp he).1]
    rw [hrest]; simp only [leftSrc, Function.update_self]
    have h1 : (src e₁).val < (dst e₁).val := hlt e₁
    have h2 : (src e₂).val < (dst e₂).val := hlt e₂
    have hj : (dst e₁).val = (src e₂).val := congrArg Fin.val hjoin; omega
  have hle := sum_edge_length_le (src := leftSrc src e₁ e₂) (dst := dst)
  simp only [redDefect]; omega

private lemma redDefect_right_lt [DecidableEq E] {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) {e₁ e₂ : E} (hjoin : dst e₁ = src e₂) :
    redDefect src (rightDst dst e₁ e₂) < redDefect src dst := by
  have hsum_lt : ∑ e : E, ((dst e).val - (src e).val) <
      ∑ e : E, ((rightDst dst e₁ e₂ e).val - (src e).val) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)]
    have hrest : ∑ e ∈ Finset.univ.erase e₁, ((dst e).val - (src e).val) =
        ∑ e ∈ Finset.univ.erase e₁, ((rightDst dst e₁ e₂ e).val - (src e).val) :=
      Finset.sum_congr rfl fun e he ↦ by simp [rightDst, (Finset.mem_erase.mp he).1]
    rw [hrest]; simp only [rightDst, Function.update_self]
    have h1 : (src e₁).val < (dst e₁).val := hlt e₁
    have h2 : (src e₂).val < (dst e₂).val := hlt e₂
    have hj : (dst e₁).val = (src e₂).val := congrArg Fin.val hjoin; omega
  have hle := sum_edge_length_le (src := src) (dst := rightDst dst e₁ e₂)
  simp only [redDefect]; omega

/-- **Postnikov--Stanley / Baldoni--Vergne (Lidskii) volume formula** for projected unit-source
flow polytopes: for any acyclic ordered multigraph `(src, dst)` on `Fin (m + 1)` in which every
nonzero vertex has positive indegree, `|E|! * vol(P(G))` equals the number of Kostant integer
flows on `(src, dst)`. -/
theorem factorial_mul_volume_projectedFlowPolytope_eq_card_kostantFlow
    {src dst : E → Fin (m + 1)} (hlt : ∀ e, src e < dst e)
    (hin : ∀ v : Fin (m + 1), v ≠ 0 → 0 < inDeg dst v) :
    ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
      (volume (projectedFlowPolytope src dst (unitSource m))).toReal =
        (Nat.card (KostantFlow src dst) : ℝ) := by
  classical
  have hmain : ∀ d : ℕ, ∀ (src dst : E → Fin (m + 1)),
      redDefect src dst = d → (∀ e, src e < dst e) →
      (∀ v : Fin (m + 1), v ≠ 0 → 0 < inDeg dst v) →
      ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
        (volume (projectedFlowPolytope src dst (unitSource m))).toReal =
          (Nat.card (KostantFlow src dst) : ℝ) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro src dst hd hlt hin
      by_cases hred : ∃ e₁ e₂ : E, dst e₁ = src e₂
      · obtain ⟨e₁, e₂, hjoin⟩ := hred
        have hlt_L := leftSrc_lt_dst hlt hjoin
        have hlt_R := src_lt_rightDst hlt hjoin
        have htoReal : (volume (projectedFlowPolytope src dst (unitSource m))).toReal =
            (volume (projectedFlowPolytope (leftSrc src e₁ e₂) dst (unitSource m))).toReal +
              (volume (projectedFlowPolytope src (rightDst dst e₁ e₂) (unitSource m))).toReal := by
          rw [volume_projectedFlowPolytope_eq_add_children hlt hjoin (unitSource m),
            ENNReal.toReal_add (volume_projectedFlowPolytope_ne_top hlt_L)
              (volume_projectedFlowPolytope_ne_top hlt_R)]
        have : Finite (KostantFlow (leftSrc src e₁ e₂) dst) := finite_kostantFlow hlt_L
        have : Finite (KostantFlow src (rightDst dst e₁ e₂)) := finite_kostantFlow hlt_R
        have hcard_split : Nat.card (KostantFlow src dst) =
            Nat.card (KostantFlow (leftSrc src e₁ e₂) dst) +
              Nat.card (KostantFlow src (rightDst dst e₁ e₂)) := by
          rw [Nat.card_congr (kostantFlowEquiv hlt hjoin), Nat.card_sum]
        have hL := ih (redDefect (leftSrc src e₁ e₂) dst)
          (hd ▸ redDefect_left_lt hlt hjoin) (leftSrc src e₁ e₂) dst rfl hlt_L hin
        have hR : ((Nat.factorial (Fintype.card E) : ℕ) : ℝ) *
            (volume (projectedFlowPolytope src (rightDst dst e₁ e₂) (unitSource m))).toReal =
              (Nat.card (KostantFlow src (rightDst dst e₁ e₂)) : ℝ) := by
          by_cases hinR : ∀ v : Fin (m + 1), v ≠ 0 → 0 < inDeg (rightDst dst e₁ e₂) v
          · exact ih (redDefect src (rightDst dst e₁ e₂))
              (hd ▸ redDefect_right_lt hlt hjoin) src (rightDst dst e₁ e₂) rfl hlt_R hinR
          · push Not at hinR
            obtain ⟨v, hv0, hvin⟩ := hinR
            have hv_eq : v = dst e₁ := by
              by_contra hne_v
              have hin_v := inDeg_rightDst (dst := dst) e₁ e₂ v
              have hpos_v : 0 < inDeg dst v := hin v hv0
              have : (inDeg (rightDst dst e₁ e₂) v : ℤ) ≥ (inDeg dst v : ℤ) := by
                simp only [Ne.symm hne_v, ↓reduceIte, sub_zero] at hin_v
                split_ifs at hin_v <;> linarith
              omega
            subst hv_eq
            have hzero_in : ∀ e : E, rightDst dst e₁ e₂ e ≠ dst e₁ := fun e he ↦ by
              have hcard0 : (Finset.univ.filter (fun e ↦ rightDst dst e₁ e₂ e = dst e₁)).card = 0 :=
                Nat.eq_zero_of_le_zero hvin
              have hmem : e ∈ Finset.univ.filter (fun e ↦ rightDst dst e₁ e₂ e = dst e₁) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
              rw [Finset.card_eq_zero.mp hcard0] at hmem
              exact Finset.notMem_empty e hmem
            have hvol0 := volume_projectedFlowPolytope_eq_zero_of_indeg_zero_outdeg_pos
              hv0 hzero_in (e₀ := e₂) hjoin.symm
            have : IsEmpty (KostantFlow src (rightDst dst e₁ e₂)) :=
              isEmpty_kostantFlow_of_inDeg_zero hv0 (Nat.eq_zero_of_le_zero hvin)
            simp [hvol0]
        rw [htoReal, mul_add, hL, hR, hcard_split, Nat.cast_add]
      · have hzero : ∀ e : E, src e = 0 := fun e ↦ by
          by_contra hne0
          obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (hin (src e) hne0)
          exact hred ⟨e₁, e, (Finset.mem_filter.mp he₁).2⟩
        have hvol := volume_projectedFlowPolytope_terminal hlt hzero
        have ⟨huniq⟩ := unique_kostantFlow_of_src_zero hlt hzero hin
        have hfact_pos : (0 : ℝ) < (Nat.factorial (Fintype.card E) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (Fintype.card E)
        rw [hvol, ENNReal.toReal_ofReal (inv_nonneg.mpr hfact_pos.le),
          mul_inv_cancel₀ hfact_pos.ne', Nat.card_unique, Nat.cast_one]
  exact hmain (redDefect src dst) src dst rfl hlt hin

/-- **Normalized volume formula** for any sink-augmented acyclic ordered multigraph on `Fin (m + 1)`
with unit net flow `(1, 0, ..., 0, -1)` and positive indegrees at all nonzero vertices. -/
theorem normalizedFlowVolume_eq_card_kostantFlow {src dst : E → Fin (m + 1)}
    (hlt : ∀ e, src e < dst e) (hin : ∀ v : Fin (m + 1), v ≠ 0 → 0 < inDeg dst v) :
    normalizedFlowVolume src dst (unitNetFlow m) = (Nat.card (KostantFlow src dst) : ℝ) := by
  rw [normalizedFlowVolume_eq_factorial_mul_projected src dst (unitNetFlow m) (sum_unitNetFlow m),
    show (fun i : Fin (m + 1) ↦ unitNetFlow m i.castSucc) = unitSource m from
      funext (unitNetFlow_castSucc m)]
  exact factorial_mul_volume_projectedFlowPolytope_eq_card_kostantFlow hlt hin

/-- In `CompleteEdge m`, vertex `v : Fin (m + 1)` has indegree `v.val`. -/
theorem inDeg_completeDst (m : ℕ) (v : Fin (m + 1)) : inDeg (completeDst m) v = v.val := by
  rw [inDeg_def]
  have hbij : (Finset.univ.filter (fun e : CompleteEdge m ↦ completeDst m e = v)).card =
      (Finset.univ.filter (fun u : Fin (m + 1) ↦ u < v)).card :=
    Finset.card_bij (fun e _ ↦ e.1.1)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 ▸ e.2⟩)
      (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext h
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)))
      (fun u hu ↦ ⟨⟨(u, v), (Finset.mem_filter.mp hu).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hcard : (Finset.univ.filter (fun u : Fin (m + 1) ↦ u < v)).card =
      (Finset.range v.val).card :=
    Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans v.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  rw [hbij, hcard, Finset.card_range]

/-- **Postnikov--Stanley / Baldoni--Vergne volume formula for `CRY_{m+1}`**: the normalized
lattice volume of `CRY_{m+1}` equals the number of Kostant integer flows on `CompleteEdge m`
(nonnegative integer flows on `K_{m+2}` with net flow `(0, 0, 1, ..., m - 1, -C(m, 2))`). -/
theorem cryNormalizedVolume_eq_card_kostantFlow (m : ℕ) :
    cryNormalizedVolume m = (Nat.card (KostantFlow (completeSrc m) (completeDst m)) : ℝ) := by
  rw [cryNormalizedVolume_def]
  refine normalizedFlowVolume_eq_card_kostantFlow (completeSrc_lt_completeDst m) fun v hv ↦ ?_
  rw [inDeg_completeDst]
  exact Nat.pos_of_ne_zero (fun h ↦ hv (Fin.ext h))

end KostantVolume

/-! ### 5. Non-Vacuity Witnesses and Base Cases (`m = 1` and `m = 2`) -/

section Witnesses

/-- Non-vacuity witness: `cryPolytope 1` is nonempty, containing the unit flow on edge `0 → 2`. -/
theorem realFlowPolytope_nonempty_witness :
    ∃ x : CRYEdge 1 → ℝ, x ∈ cryPolytope 1 := by
  let e02 : CRYEdge 1 := ⟨(0, Fin.last 2), by decide⟩
  refine ⟨fun e ↦ if e = e02 then 1 else 0, fun e ↦ ?_, fun v ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [realNetFlow_def, Finset.sum_filter]
    have h1 : ∀ e : CRYEdge 1,
        (if completeSrc (1 + 1) e = v then if e = e02 then (1 : ℝ) else 0 else 0) =
          if e = e02 then if completeSrc (1 + 1) e02 = v then 1 else 0 else 0 := fun e ↦ by
      by_cases he : e = e02
      · subst he; rfl
      · simp [he]
    have h2 : ∀ e : CRYEdge 1,
        (if completeDst (1 + 1) e = v then if e = e02 then (1 : ℝ) else 0 else 0) =
          if e = e02 then if completeDst (1 + 1) e02 = v then 1 else 0 else 0 := fun e ↦ by
      by_cases he : e = e02
      · subst he; rfl
      · simp [he]
    simp_rw [h1, h2, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    fin_cases v <;> simp [unitNetFlow, e02]

/-- Non-tautology witness: the zero flow does not belong to `cryPolytope 1`. -/
theorem not_mem_realFlowPolytope_witness :
    ∃ x : CRYEdge 1 → ℝ, x ∉ cryPolytope 1 := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 := h.2 0; simp at h0

/-- Base case `m = 1`: the normalized volume of `CRY_2` is `1`. -/
theorem cryNormalizedVolume_one : cryNormalizedVolume 1 = 1 := by
  rw [cryNormalizedVolume_eq_card_kostantFlow 1]
  have ⟨huniq⟩ := unique_kostantFlow_of_src_zero (completeSrc_lt_completeDst 1)
    (fun e ↦ by
      have h1 : e.1.1.val < e.1.2.val := e.2
      have h2 : e.1.2.val < 2 := e.1.2.isLt
      exact Fin.ext (by simp only [completeSrc, Fin.val_zero]; omega))
    (fun v hv ↦ by
      rw [inDeg_completeDst]; exact Nat.pos_of_ne_zero fun h ↦ hv (Fin.ext h))
  rw [Nat.card_unique, Nat.cast_one]

/-- Base case `m = 2`: the normalized volume of `CRY_3` is `1`. -/
theorem cryNormalizedVolume_two : cryNormalizedVolume 2 = 1 := by
  rw [cryNormalizedVolume_eq_card_kostantFlow 2]
  let x0 : KostantFlow (completeSrc 2) (completeDst 2) :=
    { edge := fun _ ↦ 0
      exit := fun v ↦ if v = (2 : Fin 3) then 1 else 0
      balance := fun v ↦ by fin_cases v <;> simp [inDeg_completeDst] }
  have hcard : Nat.card (KostantFlow (completeSrc 2) (completeDst 2)) = 1 := by
    have : Unique (KostantFlow (completeSrc 2) (completeDst 2)) :=
      ⟨⟨x0⟩, fun x ↦ by
        have hzero0 : x.exit 0 = 0 ∧
            ∀ e : CompleteEdge 2, completeSrc 2 e = 0 → x.edge e = 0 := by
          have h0 := x.balance 0
          have hdst0 : Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeDst 2 e = 0) = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            intro h
            have hd : e.1.2 = 0 := (Finset.mem_filter.mp h).2
            exact Nat.not_lt_zero _ (hd ▸ e.2)
          simp only [↓reduceIte, hdst0, Finset.sum_empty, add_zero] at h0
          have hnat : x.exit 0 + ∑ e ∈ Finset.univ.filter
              (fun e : CompleteEdge 2 ↦ completeSrc 2 e = 0), x.edge e = 0 := by exact_mod_cast h0
          have hs0 : ∑ e ∈ Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeSrc 2 e = 0),
              x.edge e = 0 := by omega
          exact ⟨by omega, fun e he ↦ Finset.sum_eq_zero_iff.mp hs0 e
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)⟩
        have hzero1 : x.exit 1 = 0 ∧
            ∀ e : CompleteEdge 2, completeSrc 2 e = 1 → x.edge e = 0 := by
          have h1 := x.balance 1
          have hdst1 : ∑ e ∈ Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeDst 2 e = 1),
              (x.edge e : ℤ) = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              have hd : e.1.2 = 1 := (Finset.mem_filter.mp he).2
              have hs : e.1.1 = 0 := Fin.ext (by
                have := e.2; rw [hd] at this; exact Nat.lt_one_iff.mp this)
              simp [hzero0.2 e hs]
          have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
          simp only [h1ne0, ↓reduceIte, inDeg_completeDst, Fin.val_one, Nat.cast_one, sub_self,
            hdst1, add_zero] at h1
          have hnat : x.exit 1 + ∑ e ∈ Finset.univ.filter
              (fun e : CompleteEdge 2 ↦ completeSrc 2 e = 1), x.edge e = 0 := by exact_mod_cast h1
          have hs1 : ∑ e ∈ Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeSrc 2 e = 1),
              x.edge e = 0 := by omega
          exact ⟨by omega, fun e he ↦ Finset.sum_eq_zero_iff.mp hs1 e
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)⟩
        have hall : ∀ e : CompleteEdge 2, x.edge e = 0 := fun e ↦ by
          have hlt : e.1.1.val < 2 := by have := e.2; have := e.1.2.isLt; omega
          rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h | h
          · exact hzero0.2 e (Fin.ext h)
          · exact hzero1.2 e (Fin.ext h)
        have hb2 : x.exit 2 = 1 := by
          have h2 := x.balance 2
          have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
          have hsum_s : ∑ e ∈ Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeSrc 2 e = 2),
              (x.edge e : ℤ) = 0 := Finset.sum_eq_zero fun e _ ↦ by simp [hall e]
          have hsum_d : ∑ e ∈ Finset.univ.filter (fun e : CompleteEdge 2 ↦ completeDst 2 e = 2),
              (x.edge e : ℤ) = 0 := Finset.sum_eq_zero fun e _ ↦ by simp [hall e]
          simp only [h2ne0, ↓reduceIte, inDeg_completeDst, Fin.val_two, hsum_s, hsum_d,
            add_zero] at h2
          omega
        ext e
        · exact hall e
        · fin_cases e
          · exact hzero0.1
          · exact hzero1.1
          · exact hb2⟩
    exact Nat.card_unique
  rw [hcard, Nat.cast_one]

end Witnesses

end FlowPolytope
