module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Cut-Set Series, Parallel, and Subgraph Monotonicity Laws

Establishes cut-set and subgraph monotonicity laws for finite conductance networks
(`effectiveConductance`, `effectiveResistance`) and simple graphs (`SimpleGraph.dist`,
`SimpleGraph.induce`):

1. **Cut-Vertex Series Law**: If `V = V₁ ∪ V₂` with `V₁ ∩ V₂ = {a}` and zero cross-conductance
   between `V₁ \ {a}` and `V₂ \ {a}`, Dirichlet energy splits additively across `V₁` and `V₂`,
   block conductances/resistances match restricted networks, and `R_eff(x, y) = R_eff(x, a) +
   R_eff(a, y)` (with simple-graph bridges `R_eff(G; x, y) = R_eff(G; x, a) + R_eff(G; a, y)` and
   `G.dist x y = G.dist x a + G.dist a y`).
2. **Vertex-Cutset Generalized Parallel Lower Bound**: If `S : Finset V` separates `x ∈ K_x` from
   `y ∉ K_x` (`Disjoint K_x S`, zero cross-conductance out of `K_x`), shorting `S` increases
   conductance into `K_x ∪ S`, clamped minimum potentials give `C_eff(H; x, S) ≤ ∑ z ∈ S,
   C_eff(H; x, z)`, and `R_eff(c; x, y) ≥ (1 / |S|) * inf_{z ∈ S} R_eff(c|_{K_x ∪ S}; x, z)` (with
   `dist_{G[K_x ∪ S]}(x, z) ≤ G.dist x y` for some `z ∈ S`).
3. **Induced-Subgraph Rayleigh and Graph-Distance Monotonicity**: Monotonicity of
   `effectiveConductance`, anti-monotonicity of `effectiveResistance` under conductance-increasing
   embeddings and inclusions `U₁ ⊆ U₂`, and `(G.induce U₂).dist x y ≤ (G.induce U₁).dist x y`,
   illustrated by `Fin 3` and `Fin 4` graph witnesses and bypass-edge counterexamples.

## Main declarations

- Restricted networks & series laws: `ProbabilityTheory.restrictConductance`,
  `ProbabilityTheory.networkEnergy_cutVertex_eq`,
  `ProbabilityTheory.effectiveConductance_cutVertex_series`,
  `ProbabilityTheory.effectiveResistance_cutVertex_series`.
- Shorting & cutset parallel bounds: `ProbabilityTheory.effectiveConductance_le_shorted_cutset`,
  `ProbabilityTheory.effectiveConductance_finset_le_sum`,
  `ProbabilityTheory.effectiveResistance_ge_inv_card_mul_sInf_cutset`,
  `ProbabilityTheory.exists_mem_cutset_effectiveResistance_le`.
- Rayleigh monotonicity: `ProbabilityTheory.effectiveConductance_le_of_embedding`,
  `ProbabilityTheory.effectiveResistance_le_of_embedding`,
  `ProbabilityTheory.effectiveConductance_restrictConductance_mono`,
  `ProbabilityTheory.effectiveResistance_restrictConductance_anti`.
- Simple-graph bridges & witnesses: `SimpleGraph.unitConductance_induce`,
  `SimpleGraph.walkAvoidSet`, `SimpleGraph.effectiveResistance_unitConductance_cutVertex`,
  `SimpleGraph.dist_cutVertex_eq`, `SimpleGraph.effectiveResistance_unitConductance_cutset_bound`,
  `SimpleGraph.dist_cutset_bound`, `SimpleGraph.pathGraph_three_series_witness`,
  `SimpleGraph.top_fin_three_bypass_counterexample`, `SimpleGraph.cycleGraph_four_parallel_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Restricted conductance networks and the cut-vertex series law -/

section CutVertexSeries

/-- The restriction of a conductance kernel `c : V → V → ℝ≥0` to a vertex subset `U : Set V`. -/
def restrictConductance {V : Type*} (c : V → V → ℝ≥0) (U : Set V) (x y : U) : ℝ≥0 := c x y

/-- Definitional expansion of `restrictConductance`. -/
theorem restrictConductance_def {V : Type*} (c : V → V → ℝ≥0) (U : Set V) :
    restrictConductance c U = fun x y : U ↦ c x y := by rfl

/-- Pointwise evaluation of `restrictConductance c U`. -/
@[simp, grind =]
theorem restrictConductance_apply {V : Type*} (c : V → V → ℝ≥0) (U : Set V) (x y : U) :
    restrictConductance c U x y = c x y := by rfl

/-- Restricting a conductance network `c` to any subset `U : Set V` preserves symmetry. -/
theorem isConductanceNetwork_restrictConductance {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (U : Set V) :
    IsConductanceNetwork (restrictConductance c U) :=
  isConductanceNetwork_iff.mpr fun x y ↦ hc.symm x y

private lemma voltageSet_self_eq_empty {V : Type*} (a : V) :
    voltageSet ({a} : Set V) {a} = ∅ := by
  ext f
  simp only [mem_voltageSet_iff, Set.mem_singleton_iff, forall_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro h1 h0; linarith

private lemma effectiveConductance_self_eq_zero {V : Type*} [Fintype V]
    (c : V → V → ℝ≥0) (a : V) : effectiveConductance c {a} {a} = 0 := by
  rw [effectiveConductance_def, voltageSet_self_eq_empty, Set.image_empty, Real.sInf_empty]

/-- Effective conductance between any two vertex sets is nonnegative. -/
theorem effectiveConductance_nonneg' {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A B : Set V) :
    0 ≤ effectiveConductance c A B := by
  rw [effectiveConductance_def]
  exact Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ networkEnergy_nonneg c f

/-- Effective resistance between any two vertices is nonnegative. -/
theorem effectiveResistance_nonneg {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (a b : V) :
    0 ≤ effectiveResistance c a b := by
  rw [effectiveResistance_def]; exact inv_nonneg.mpr (effectiveConductance_nonneg' c {a} {b})

/-- Effective resistance from any vertex `a` to itself vanishes
(`effectiveResistance c a a = 0`). -/
@[simp, grind =]
theorem effectiveResistance_self {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (a : V) :
    effectiveResistance c a a = 0 := by
  rw [effectiveResistance_def, effectiveConductance_self_eq_zero, inv_zero]

private lemma sum_subtype_eq_sum_ite {V : Type*} [Fintype V] (U : Set V) [Fintype U]
    [DecidablePred (· ∈ U)] (φ : V → ℝ) :
    (∑ u : U, φ u.1) = ∑ u : V, if u ∈ U then φ u else 0 := by
  let s : Finset V := Finset.univ.filter (· ∈ U)
  have heq : (∑ u : U, φ u.1) = ∑ u : s, φ u.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp [s]) _ _ fun _ ↦ rfl
  rw [heq, Finset.sum_coe_sort s φ, Finset.sum_filter]

private lemma networkEnergy_restrictConductance_eq {V : Type*} [Fintype V]
    (c : V → V → ℝ≥0) (U : Set V) [Fintype U] [DecidablePred (· ∈ U)] (f : V → ℝ) :
    networkEnergy (restrictConductance c U) (f ∘ Subtype.val) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if u ∈ U ∧ v ∈ U then (c u v : ℝ) * (f u - f v) ^ 2 else 0 := by
  rw [networkEnergy_eq_half_sum_sq]; congr 1
  simp_rw [restrictConductance_apply, Function.comp_apply]
  rw [sum_subtype_eq_sum_ite U (fun u ↦ ∑ v : U, (c u v.1 : ℝ) * (f u - f v.1) ^ 2)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ U
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      sum_subtype_eq_sum_ite U (fun v ↦ (c u v : ℝ) * (f u - f v) ^ 2)]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ U <;> simp [hu, hv]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    exact (Finset.sum_eq_zero fun v _ ↦ by simp [hu]).symm

private lemma cutVertex_mem_left {V : Type*} {a : V} {V₁ V₂ : Set V} (h : V₁ ∩ V₂ = {a}) :
    a ∈ V₁ := (Set.inter_subset_left (s := V₁) (t := V₂)) (h ▸ Set.mem_singleton a)

private lemma cutVertex_mem_right {V : Type*} {a : V} {V₁ V₂ : Set V} (h : V₁ ∩ V₂ = {a}) :
    a ∈ V₂ := (Set.inter_subset_right (s := V₁) (t := V₂)) (h ▸ Set.mem_singleton a)

private lemma cutVertex_notMem_left_of_ne {V : Type*} {a : V} {V₁ V₂ : Set V}
    (h : V₁ ∩ V₂ = {a}) {v : V} (hv : v ∈ V₂) (hva : v ≠ a) : v ∉ V₁ := fun hv₁ ↦
  hva (Set.mem_singleton_iff.mp (h ▸ ⟨hv₁, hv⟩))

private lemma cutVertex_term_eq {V : Type*} {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    {a : V} {V₁ V₂ : Set V} [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0) (f : V → ℝ) (u v : V) :
    (c u v : ℝ) * (f u - f v) ^ 2 =
      (if u ∈ V₁ ∧ v ∈ V₁ then (c u v : ℝ) * (f u - f v) ^ 2 else 0) +
        (if u ∈ V₂ ∧ v ∈ V₂ then (c u v : ℝ) * (f u - f v) ^ 2 else 0) := by
  split_ifs with h1 h2 h3
  · have hua : u = a := Set.mem_singleton_iff.mp (hinter ▸ ⟨h1.1, h2.1⟩)
    have hva : v = a := Set.mem_singleton_iff.mp (hinter ▸ ⟨h1.2, h2.2⟩)
    subst hua hva; ring
  · ring
  · ring
  · rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ u) with hu₁ | hu₂ <;>
      rcases (Set.mem_union _ _ _).mp (hunion ▸ Set.mem_univ v) with hv₁ | hv₂
    · exact absurd ⟨hu₁, hv₁⟩ h1
    · have hua : u ≠ a := fun h ↦ h3 ⟨h ▸ cutVertex_mem_right hinter, hv₂⟩
      have hva : v ≠ a := fun h ↦ h1 ⟨hu₁, h ▸ cutVertex_mem_left hinter⟩
      simp [hcross u hu₁ hua v hv₂ hva]
    · have hua : u ≠ a := fun h ↦ h1 ⟨h ▸ cutVertex_mem_left hinter, hv₁⟩
      have hva : v ≠ a := fun h ↦ h3 ⟨hu₂, h ▸ cutVertex_mem_right hinter⟩
      simp [(hc.symm u v).trans (hcross v hv₁ hva u hu₂ hua)]
    · exact absurd ⟨hu₂, hv₂⟩ h3

/-- **Cut-vertex Dirichlet energy decomposition.** If `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {a}`, and
no positive-conductance edge crosses between `V₁ \ {a}` and `V₂ \ {a}`, then `networkEnergy c f`
equals the sum of the restricted Dirichlet energies on `V₁` and `V₂`. -/
theorem networkEnergy_cutVertex_eq {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V} [Fintype V₁] [Fintype V₂]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0) (f : V → ℝ) :
    networkEnergy c f =
      networkEnergy (restrictConductance c V₁) (f ∘ Subtype.val) +
        networkEnergy (restrictConductance c V₂) (f ∘ Subtype.val) := by
  classical
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_restrictConductance_eq c V₁ f,
    networkEnergy_restrictConductance_eq c V₂ f, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ cutVertex_term_eq hc hunion hinter hcross f u v

/-- **Block compatibility (left block).** For any two vertices `x, z ∈ V₁` in a cut-vertex
decomposition `(V₁, V₂)` at `a`, the effective conductance `effectiveConductance c {x} {z}` equals
the restricted effective conductance in `V₁`. -/
theorem effectiveConductance_cutVertex_left {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V} [Fintype V₁]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0)
    {x z : V} (hx : x ∈ V₁) (hz : z ∈ V₁) :
    effectiveConductance c {x} {z} =
      effectiveConductance (restrictConductance c V₁) {⟨x, hx⟩} {⟨z, hz⟩} := by
  classical
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  rcases eq_or_ne x z with rfl | hxz
  · have hsub : (⟨x, hx⟩ : V₁) = ⟨x, hz⟩ := rfl
    rw [hsub, effectiveConductance_self_eq_zero, effectiveConductance_self_eq_zero]
  · have hdisj : Disjoint ({x} : Set V) {z} := Set.disjoint_singleton.mpr hxz
    have hdisj₁ : Disjoint ({⟨x, hx⟩} : Set V₁) {⟨z, hz⟩} :=
      Set.disjoint_singleton.mpr fun h ↦ hxz (Subtype.ext_iff.mp h)
    have ha₁ : a ∈ V₁ := cutVertex_mem_left hinter
    rw [effectiveConductance_def, effectiveConductance_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ((voltageSet_nonempty hdisj₁).image _) ?_
      rintro _ ⟨f₁, hf₁, rfl⟩
      rw [← effectiveConductance_def]
      let f : V → ℝ := fun v ↦ if hv : v ∈ V₁ then f₁ ⟨v, hv⟩ else f₁ ⟨a, ha₁⟩
      have hf_mem : f ∈ voltageSet ({x} : Set V) {z} :=
        mem_voltageSet_iff.mpr
          ⟨fun u hu ↦ by
            rw [Set.mem_singleton_iff.mp hu]
            simpa [f, hx] using (mem_voltageSet_iff.mp hf₁).1 ⟨x, hx⟩ rfl,
           fun u hu ↦ by
            rw [Set.mem_singleton_iff.mp hu]
            simpa [f, hz] using (mem_voltageSet_iff.mp hf₁).2 ⟨z, hz⟩ rfl⟩
      have hE2 : networkEnergy (restrictConductance c V₂) (f ∘ Subtype.val) = 0 := by
        rw [networkEnergy_eq_half_sum_sq]
        have hconst : ∀ u : V₂, f u.1 = f₁ ⟨a, ha₁⟩ := fun ⟨u, hu₂⟩ ↦ by
          by_cases hua : u = a
          · subst hua; simp [f, ha₁]
          · simp [f, cutVertex_notMem_left_of_ne hinter hu₂ hua]
        simp [hconst]
      have hE : networkEnergy c f = networkEnergy (restrictConductance c V₁) f₁ := by
        rw [networkEnergy_cutVertex_eq hc hunion hinter hcross f,
          (funext fun v ↦ by simp [f] : f ∘ Subtype.val = f₁), hE2, add_zero]
      exact hE ▸ effectiveConductance_le_networkEnergy c hf_mem
    · refine le_csInf ((voltageSet_nonempty hdisj).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [← effectiveConductance_def]
      have hf₁ : f ∘ Subtype.val ∈ voltageSet ({⟨x, hx⟩} : Set V₁) {⟨z, hz⟩} :=
        mem_voltageSet_iff.mpr
          ⟨fun u hu ↦ (Set.mem_singleton_iff.mp hu) ▸ (mem_voltageSet_iff.mp hf).1 x rfl,
           fun u hu ↦ (Set.mem_singleton_iff.mp hu) ▸ (mem_voltageSet_iff.mp hf).2 z rfl⟩
      have hle : networkEnergy (restrictConductance c V₁) (f ∘ Subtype.val) ≤
          networkEnergy c f := by
        rw [networkEnergy_cutVertex_eq hc hunion hinter hcross f]
        linarith [networkEnergy_nonneg (restrictConductance c V₂) (f ∘ Subtype.val)]
      exact (effectiveConductance_le_networkEnergy (restrictConductance c V₁) hf₁).trans hle

/-- **Block compatibility (right block).** For `y, w ∈ V₂` in a cut-vertex decomposition `(V₁, V₂)`
at `a`, `effectiveConductance c {y} {w}` equals the restricted effective conductance in `V₂`. -/
theorem effectiveConductance_cutVertex_right {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V} [Fintype V₂]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0) {y w : V} (hy : y ∈ V₂) (hw : w ∈ V₂) :
    effectiveConductance c {y} {w} =
      effectiveConductance (restrictConductance c V₂) {⟨y, hy⟩} {⟨w, hw⟩} :=
  effectiveConductance_cutVertex_left hc (Set.union_comm V₁ V₂ ▸ hunion)
    (Set.inter_comm V₁ V₂ ▸ hinter)
    (fun u hu hua v hv hva ↦ (hc.symm u v).trans (hcross v hv hva u hu hua)) hy hw

/-- **Block compatibility for effective resistance (left block).** -/
theorem effectiveResistance_cutVertex_left {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V} [Fintype V₁]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0) {x z : V} (hx : x ∈ V₁) (hz : z ∈ V₁) :
    effectiveResistance c x z = effectiveResistance (restrictConductance c V₁) ⟨x, hx⟩ ⟨z, hz⟩ := by
  rw [effectiveResistance_def, effectiveResistance_def,
    effectiveConductance_cutVertex_left hc hunion hinter hcross hx hz]

/-- **Block compatibility for effective resistance (right block).** -/
theorem effectiveResistance_cutVertex_right {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V} [Fintype V₂]
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0) {y w : V} (hy : y ∈ V₂) (hw : w ∈ V₂) :
    effectiveResistance c y w = effectiveResistance (restrictConductance c V₂) ⟨y, hy⟩ ⟨w, hw⟩ := by
  rw [effectiveResistance_def, effectiveResistance_def,
    effectiveConductance_cutVertex_right hc hunion hinter hcross hy hw]

private lemma series_quad_identity (C₁ C₂ t : ℝ) (hsum : C₁ + C₂ ≠ 0) :
    (1 - t) ^ 2 * C₁ + t ^ 2 * C₂ =
      (C₁ + C₂) * (t - C₁ / (C₁ + C₂)) ^ 2 + (C₁ * C₂) / (C₁ + C₂) := by
  field_simp [hsum]; ring

private lemma networkEnergy_affine_eq {W : Type*} [Fintype W] (H : W → W → ℝ≥0)
    (α β : ℝ) (f : W → ℝ) :
    networkEnergy H (fun w ↦ α + β * f w) = β ^ 2 * networkEnergy H f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  have hterm : ∀ u v : W, (H u v : ℝ) * ((α + β * f u) - (α + β * f v)) ^ 2 =
      β ^ 2 * ((H u v : ℝ) * (f u - f v) ^ 2) := fun u v ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma series_conductance_le_left {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0)
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₂) (hxa : x ≠ a) :
    effectiveConductance c {x} {y} ≤ effectiveConductance c {x} {a} := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  rw [effectiveConductance_def, effectiveConductance_def]
  refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr hxa)).image _) ?_
  rintro _ ⟨f₁, hf₁, rfl⟩
  rw [← effectiveConductance_def]
  let g : V → ℝ := fun v ↦ if v ∈ V₁ then f₁ v else 0
  have hg_mem : g ∈ voltageSet ({x} : Set V) {y} := mem_voltageSet_iff.mpr
    ⟨fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]; simp [g, hx, (mem_voltageSet_iff.mp hf₁).1 x rfl],
     fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu]
      by_cases hya : y = a
      · subst hya; simp [g, (mem_voltageSet_iff.mp hf₁).2 y rfl]
      · simp [g, cutVertex_notMem_left_of_ne hinter hy hya]⟩
  have hgV₁ : (g ∘ Subtype.val : V₁ → ℝ) = f₁ ∘ Subtype.val := funext fun u ↦ by simp [g, u.2]
  have hgV₂ : (g ∘ Subtype.val : V₂ → ℝ) = 0 := funext fun ⟨u, hu₂⟩ ↦ by
    by_cases hua : u = a
    · subst hua; simp [g, cutVertex_mem_left hinter, (mem_voltageSet_iff.mp hf₁).2 u rfl]
    · simp [g, cutVertex_notMem_left_of_ne hinter hu₂ hua]
  have hE_le : networkEnergy c g ≤ networkEnergy c f₁ := by
    rw [networkEnergy_cutVertex_eq hc hunion hinter hcross g,
      networkEnergy_cutVertex_eq hc hunion hinter hcross f₁, hgV₁, hgV₂,
      show networkEnergy (restrictConductance c V₂) (0 : V₂ → ℝ) = 0 by
        rw [networkEnergy_eq_half_sum_sq]; simp, add_zero]
    linarith [networkEnergy_nonneg (restrictConductance c V₂) (f₁ ∘ Subtype.val)]
  exact (effectiveConductance_le_networkEnergy c hg_mem).trans hE_le

/-- **Cut-vertex series law for effective conductance.** For `x ∈ V₁ \ {a}` and `y ∈ V₂ \ {a}`,
`effectiveConductance c {x} {y} = (C₁ * C₂) / (C₁ + C₂)` where `C₁ = effectiveConductance c {x} {a}`
and `C₂ = effectiveConductance c {a} {y}`. -/
theorem effectiveConductance_cutVertex_series {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0)
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₂) (hxa : x ≠ a) (hay : a ≠ y) :
    effectiveConductance c {x} {y} =
      (effectiveConductance c {x} {a} * effectiveConductance c {a} {y}) /
        (effectiveConductance c {x} {a} + effectiveConductance c {a} {y}) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  set C₁ : ℝ := effectiveConductance c {x} {a}
  set C₂ : ℝ := effectiveConductance c {a} {y}
  have ha₁ : a ∈ V₁ := cutVertex_mem_left hinter
  have ha₂ : a ∈ V₂ := cutVertex_mem_right hinter
  have hxy : x ≠ y := fun h ↦ hxa (Set.mem_singleton_iff.mp (hinter ▸ ⟨hx, h ▸ hy⟩))
  have hC₁_nn : 0 ≤ C₁ := effectiveConductance_nonneg c (Set.disjoint_singleton.mpr hxa)
  have hC₂_nn : 0 ≤ C₂ := effectiveConductance_nonneg c (Set.disjoint_singleton.mpr hay)
  have hC_nn : 0 ≤ effectiveConductance c {x} {y} :=
    effectiveConductance_nonneg c (Set.disjoint_singleton.mpr hxy)
  rcases eq_or_lt_of_le hC₁_nn with hC₁0 | hC₁_pos
  · have hC0 : effectiveConductance c {x} {y} = 0 :=
      le_antisymm ((series_conductance_le_left hc hunion hinter hcross hx hy hxa).trans
        hC₁0.symm.le) hC_nn
    rw [hC0, ← hC₁0]; simp
  rcases eq_or_lt_of_le hC₂_nn with hC₂0 | hC₂_pos
  · have hle' := series_conductance_le_left hc (Set.union_comm V₁ V₂ ▸ hunion)
      (Set.inter_comm V₁ V₂ ▸ hinter)
      (fun u hu hua v hv hva ↦ (hc.symm u v).trans (hcross v hv hva u hu hua)) hy hx hay.symm
    rw [effectiveConductance_symm c {y} {x}, effectiveConductance_symm c {y} {a}] at hle'
    have hC0 : effectiveConductance c {x} {y} = 0 := le_antisymm (hle'.trans hC₂0.symm.le) hC_nn
    rw [hC0, ← hC₂0]; simp
  have hsum_pos : 0 < C₁ + C₂ := add_pos hC₁_pos hC₂_pos
  refine le_antisymm ?_ ?_
  · set α : ℝ := C₁ / (C₁ + C₂)
    have h1mα : 1 - α = C₂ / (C₁ + C₂) := by
      dsimp only [α]; field_simp [hsum_pos.ne']; ring
    have hupper : ∀ f₁ ∈ voltageSet ({x} : Set V) {a},
        ∀ f₂ ∈ voltageSet ({a} : Set V) {y},
        effectiveConductance c {x} {y} ≤
          (1 - α) ^ 2 * networkEnergy c f₁ + α ^ 2 * networkEnergy c f₂ := by
      intro f₁ hf₁ f₂ hf₂
      let g : V → ℝ := fun v ↦ if v ∈ V₁ then α + (1 - α) * f₁ v else α * f₂ v
      have hgV₁ : (g ∘ Subtype.val : V₁ → ℝ) = fun v ↦ α + (1 - α) * (f₁ ∘ Subtype.val) v :=
        funext fun v ↦ by simp [g, v.2]
      have hgV₂ : (g ∘ Subtype.val : V₂ → ℝ) = fun v ↦ 0 + α * (f₂ ∘ Subtype.val) v := by
        ext ⟨v, hv⟩
        by_cases hva : v = a
        · subst hva
          simp [g, ha₁, (mem_voltageSet_iff.mp hf₁).2 v rfl, (mem_voltageSet_iff.mp hf₂).1 v rfl]
        · simp [g, cutVertex_notMem_left_of_ne hinter hv hva]
      have hg_mem : g ∈ voltageSet ({x} : Set V) {y} := mem_voltageSet_iff.mpr
        ⟨fun u hu ↦ by
          rw [Set.mem_singleton_iff.mp hu]; simp [g, hx, (mem_voltageSet_iff.mp hf₁).1 x rfl],
         fun u hu ↦ by
          rw [Set.mem_singleton_iff.mp hu]
          simp [g, cutVertex_notMem_left_of_ne hinter hy hay.symm,
            (mem_voltageSet_iff.mp hf₂).2 y rfl]⟩
      have hE1 : networkEnergy (restrictConductance c V₁) (g ∘ Subtype.val) ≤
          (1 - α) ^ 2 * networkEnergy c f₁ := by
        rw [hgV₁, networkEnergy_affine_eq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [networkEnergy_cutVertex_eq hc hunion hinter hcross f₁]
        linarith [networkEnergy_nonneg (restrictConductance c V₂) (f₁ ∘ Subtype.val)]
      have hE2 : networkEnergy (restrictConductance c V₂) (g ∘ Subtype.val) ≤
          α ^ 2 * networkEnergy c f₂ := by
        rw [hgV₂, networkEnergy_affine_eq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [networkEnergy_cutVertex_eq hc hunion hinter hcross f₂]
        linarith [networkEnergy_nonneg (restrictConductance c V₁) (f₂ ∘ Subtype.val)]
      have hg_le := effectiveConductance_le_networkEnergy c hg_mem
      rw [networkEnergy_cutVertex_eq hc hunion hinter hcross g] at hg_le
      linarith
    have hinf_mul : ∀ {u v : ℝ} {p q : V} (hpq : p ≠ q),
        0 < u → (∀ f ∈ voltageSet ({p} : Set V) {q}, v ≤ u * networkEnergy c f) →
        v ≤ u * effectiveConductance c {p} {q} := by
      intro u v p q hpq hu hbound
      have hinf : v / u ≤ sInf (networkEnergy c '' voltageSet ({p} : Set V) {q}) := by
        refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr hpq)).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        exact (div_le_iff₀ hu).mpr (by linarith [hbound f hf])
      rw [← effectiveConductance_def] at hinf
      rwa [div_le_iff₀ hu, mul_comm (effectiveConductance c {p} {q})] at hinf
    have hstep1 : ∀ f₁ ∈ voltageSet ({x} : Set V) {a},
        effectiveConductance c {x} {y} - (1 - α) ^ 2 * networkEnergy c f₁ ≤ α ^ 2 * C₂ :=
      fun f₁ hf₁ ↦ hinf_mul hay (sq_pos_of_pos (div_pos hC₁_pos hsum_pos))
        fun f₂ hf₂ ↦ by linarith [hupper f₁ hf₁ f₂ hf₂]
    have hstep2 : effectiveConductance c {x} {y} - α ^ 2 * C₂ ≤ (1 - α) ^ 2 * C₁ :=
      hinf_mul hxa (h1mα ▸ sq_pos_of_pos (div_pos hC₂_pos hsum_pos))
        fun f₁ hf₁ ↦ by linarith [hstep1 f₁ hf₁]
    have halg : (1 - α) ^ 2 * C₁ + α ^ 2 * C₂ = (C₁ * C₂) / (C₁ + C₂) := by
      rw [h1mα]; dsimp only [α]; field_simp [hsum_pos.ne']; ring
    linarith
  · rw [effectiveConductance_def]
    refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr hxy)).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    set t : ℝ := g a
    have hinv_aff : ∀ {U : Set V} [Fintype U] {C α β : ℝ} (hβ : β ≠ 0) {f : U → ℝ},
        f = (fun v ↦ α + β⁻¹ * (g ∘ Subtype.val) v) →
        C ≤ networkEnergy (restrictConductance c U) f →
        β ^ 2 * C ≤ networkEnergy (restrictConductance c U) (g ∘ Subtype.val) := by
      intro U _ C α β hβ f hf hC
      have hpos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
      rw [hf, networkEnergy_affine_eq, inv_pow] at hC
      have hmul := mul_le_mul_of_nonneg_left hC hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hE1_bound : (1 - t) ^ 2 * C₁ ≤
        networkEnergy (restrictConductance c V₁) (g ∘ Subtype.val) := by
      rcases eq_or_ne (1 - t) 0 with ht1 | ht1
      · rw [ht1, zero_pow two_ne_zero, zero_mul]
        exact networkEnergy_nonneg (restrictConductance c V₁) (g ∘ Subtype.val)
      · let f₁ : V₁ → ℝ := fun v ↦ -t / (1 - t) + (1 - t)⁻¹ * (g ∘ Subtype.val) v
        have hf₁_mem : f₁ ∈ voltageSet ({⟨x, hx⟩} : Set V₁) {⟨a, ha₁⟩} :=
          mem_voltageSet_iff.mpr
            ⟨fun u hu ↦ by
              rw [Set.mem_singleton_iff.mp hu]; dsimp only [f₁, Function.comp_apply]
              rw [(mem_voltageSet_iff.mp hg).1 x rfl]; field_simp [ht1]; ring,
             fun u hu ↦ by
              rw [Set.mem_singleton_iff.mp hu]; dsimp only [f₁, Function.comp_apply, t]
              field_simp [ht1]; ring⟩
        exact hinv_aff ht1 rfl (by
          dsimp only [C₁]; rw [effectiveConductance_cutVertex_left hc hunion hinter hcross hx ha₁]
          exact effectiveConductance_le_networkEnergy (restrictConductance c V₁) hf₁_mem)
    have hE2_bound : t ^ 2 * C₂ ≤
        networkEnergy (restrictConductance c V₂) (g ∘ Subtype.val) := by
      rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0, zero_pow two_ne_zero, zero_mul]
        exact networkEnergy_nonneg (restrictConductance c V₂) (g ∘ Subtype.val)
      · let f₂ : V₂ → ℝ := fun v ↦ 0 + t⁻¹ * (g ∘ Subtype.val) v
        have hf₂_mem : f₂ ∈ voltageSet ({⟨a, ha₂⟩} : Set V₂) {⟨y, hy⟩} :=
          mem_voltageSet_iff.mpr
            ⟨fun u hu ↦ by
              rw [Set.mem_singleton_iff.mp hu]; dsimp only [f₂, Function.comp_apply, t]
              rw [zero_add, inv_mul_cancel₀ ht0],
             fun u hu ↦ by
              rw [Set.mem_singleton_iff.mp hu]; dsimp only [f₂, Function.comp_apply]
              rw [(mem_voltageSet_iff.mp hg).2 y rfl, mul_zero, add_zero]⟩
        exact hinv_aff ht0 rfl (by
          dsimp only [C₂]; rw [effectiveConductance_cutVertex_right hc hunion hinter hcross ha₂ hy]
          exact effectiveConductance_le_networkEnergy (restrictConductance c V₂) hf₂_mem)
    have hquad : (C₁ * C₂) / (C₁ + C₂) ≤ (1 - t) ^ 2 * C₁ + t ^ 2 * C₂ := by
      rw [series_quad_identity C₁ C₂ t hsum_pos.ne']
      linarith [mul_nonneg hsum_pos.le (sq_nonneg (t - C₁ / (C₁ + C₂)))]
    rw [networkEnergy_cutVertex_eq hc hunion hinter hcross g]
    linarith

/-- **Cut-vertex series law for effective resistance (positive conductance case).** -/
theorem effectiveResistance_cutVertex_series_of_pos {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0)
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₂)
    (hxa_pos : 0 < effectiveConductance c {x} {a})
    (hay_pos : 0 < effectiveConductance c {a} {y}) :
    effectiveResistance c x y = effectiveResistance c x a + effectiveResistance c a y := by
  have hxa : x ≠ a := fun h ↦ by
    rw [h, effectiveConductance_self_eq_zero] at hxa_pos; exact lt_irrefl 0 hxa_pos
  have hay : a ≠ y := fun h ↦ by
    rw [← h, effectiveConductance_self_eq_zero] at hay_pos; exact lt_irrefl 0 hay_pos
  rw [effectiveResistance_def, effectiveResistance_def, effectiveResistance_def,
    effectiveConductance_cutVertex_series hc hunion hinter hcross hx hy hxa hay]
  field_simp [hxa_pos.ne', hay_pos.ne']; ring

/-- **Cut-vertex series law for effective resistance.** For `x ∈ V₁` and `y ∈ V₂`, whenever
`0 < effectiveConductance c {x} {a}` and `0 < effectiveConductance c {a} {y}` (or `x = a` or
`a = y`), `effectiveResistance c x y = effectiveResistance c x a + effectiveResistance c a y`. -/
theorem effectiveResistance_cutVertex_series {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {a : V} {V₁ V₂ : Set V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a})
    (hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → c u v = 0)
    {x y : V} (hx : x ∈ V₁) (hy : y ∈ V₂)
    (hpos : (0 < effectiveConductance c {x} {a} ∧
      0 < effectiveConductance c {a} {y}) ∨ x = a ∨ a = y) :
    effectiveResistance c x y = effectiveResistance c x a + effectiveResistance c a y := by
  rcases hpos with ⟨hxa_pos, hay_pos⟩ | rfl | rfl
  · exact effectiveResistance_cutVertex_series_of_pos hc hunion hinter hcross hx hy hxa_pos hay_pos
  · simp
  · simp

end CutVertexSeries

/-! ### Subgraph Rayleigh monotonicity and vertex-cutset parallel lower bounds -/

section SubgraphRayleighAndCutsetParallel

/-- **Rayleigh monotonicity under conductance-increasing vertex embeddings.** If `ι : V₁ ↪ V₂`
satisfies `c₁ u v ≤ c₂ (ι u) (ι v)` for all `u, v : V₁`, then `effectiveConductance c₁ A₁ B₁ ≤
effectiveConductance c₂ (ι '' A₁) (ι '' B₁)` for any disjoint subsets `A₁, B₁ : Set V₁`. -/
theorem effectiveConductance_le_of_embedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {c₁ : V₁ → V₁ → ℝ≥0} {c₂ : V₂ → V₂ → ℝ≥0} (ι : V₁ ↪ V₂)
    (hι : ∀ u v, c₁ u v ≤ c₂ (ι u) (ι v))
    {A₁ B₁ : Set V₁} (hAB : Disjoint A₁ B₁) :
    effectiveConductance c₁ A₁ B₁ ≤ effectiveConductance c₂ (ι '' A₁) (ι '' B₁) := by
  classical
  rw [effectiveConductance_def, effectiveConductance_def]
  refine le_csInf
    ((voltageSet_nonempty (Set.disjoint_image_of_injective ι.injective hAB)).image _) ?_
  rintro _ ⟨f₂, hf₂, rfl⟩
  rw [← effectiveConductance_def]
  have hf₁ : f₂ ∘ ι ∈ voltageSet A₁ B₁ := mem_voltageSet_iff.mpr
    ⟨fun u hu ↦ (mem_voltageSet_iff.mp hf₂).1 (ι u) (Set.mem_image_of_mem ι hu),
     fun u hu ↦ (mem_voltageSet_iff.mp hf₂).2 (ι u) (Set.mem_image_of_mem ι hu)⟩
  have hE : networkEnergy c₁ (f₂ ∘ ι) ≤ networkEnergy c₂ f₂ := by
    rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hstep1 : ∑ u : V₁, ∑ v : V₁, (c₁ u v : ℝ) * (f₂ (ι u) - f₂ (ι v)) ^ 2 ≤
        ∑ u : V₁, ∑ v : V₁, (c₂ (ι u) (ι v) : ℝ) * (f₂ (ι u) - f₂ (ι v)) ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hι u v)) (sq_nonneg _)
    have himg : ∀ u : V₁,
        ∑ v : V₁, (c₂ (ι u) (ι v) : ℝ) * (f₂ (ι u) - f₂ (ι v)) ^ 2 ≤
          ∑ y : V₂, (c₂ (ι u) y : ℝ) * (f₂ (ι u) - f₂ y) ^ 2 := fun u ↦ by
      rw [← Finset.sum_image (f := fun y ↦ (c₂ (ι u) y : ℝ) * (f₂ (ι u) - f₂ y) ^ 2)
        (fun _ _ _ _ h ↦ ι.injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    refine hstep1.trans ((Finset.sum_le_sum fun u _ ↦ himg u).trans ?_)
    rw [← Finset.sum_image (f := fun x ↦ ∑ y : V₂, (c₂ x y : ℝ) * (f₂ x - f₂ y) ^ 2)
      (fun _ _ _ _ h ↦ ι.injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  exact (effectiveConductance_le_networkEnergy c₁ hf₁).trans hE

/-- **Effective resistance anti-monotonicity under conductance-increasing embeddings.** -/
theorem effectiveResistance_le_of_embedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {c₁ : V₁ → V₁ → ℝ≥0} {c₂ : V₂ → V₂ → ℝ≥0} (ι : V₁ ↪ V₂)
    (hι : ∀ u v, c₁ u v ≤ c₂ (ι u) (ι v))
    {x y : V₁} (hpos : 0 < effectiveConductance c₁ {x} {y}) :
    effectiveResistance c₂ (ι x) (ι y) ≤ effectiveResistance c₁ x y := by
  have hxy : x ≠ y := fun h ↦ by
    rw [h, effectiveConductance_self_eq_zero] at hpos; exact lt_irrefl 0 hpos
  have hle : effectiveConductance c₁ {x} {y} ≤ effectiveConductance c₂ {ι x} {ι y} := by
    simpa only [Set.image_singleton] using
      effectiveConductance_le_of_embedding ι hι (Set.disjoint_singleton.mpr hxy)
  rw [effectiveResistance_def, effectiveResistance_def]; exact inv_anti₀ hpos hle

/-- **Induced-subset Rayleigh monotonicity for restricted conductance networks.** -/
theorem effectiveConductance_restrictConductance_mono {V : Type*}
    (c : V → V → ℝ≥0) {U₁ U₂ : Set V} [Fintype U₁] [Fintype U₂] (hU : U₁ ⊆ U₂)
    {A₁ B₁ : Set U₁} (hAB : Disjoint A₁ B₁) :
    effectiveConductance (restrictConductance c U₁) A₁ B₁ ≤
      effectiveConductance (restrictConductance c U₂)
        (Set.inclusion hU '' A₁) (Set.inclusion hU '' B₁) :=
  effectiveConductance_le_of_embedding (c₁ := restrictConductance c U₁)
    (c₂ := restrictConductance c U₂) ⟨Set.inclusion hU, Set.inclusion_injective hU⟩
    (fun _ _ ↦ le_rfl) hAB

/-- **Induced-subset effective resistance anti-monotonicity for restricted networks.** -/
theorem effectiveResistance_restrictConductance_anti {V : Type*}
    (c : V → V → ℝ≥0) {U₁ U₂ : Set V} [Fintype U₁] [Fintype U₂] (hU : U₁ ⊆ U₂)
    {x y : U₁} (hpos : 0 < effectiveConductance (restrictConductance c U₁) {x} {y}) :
    effectiveResistance (restrictConductance c U₂)
        (Set.inclusion hU x) (Set.inclusion hU y) ≤
      effectiveResistance (restrictConductance c U₁) x y :=
  effectiveResistance_le_of_embedding (c₁ := restrictConductance c U₁)
    (c₂ := restrictConductance c U₂) ⟨Set.inclusion hU, Set.inclusion_injective hU⟩
    (fun _ _ ↦ le_rfl) hpos

/-- **Shorting / wiring inequality for a separating vertex cutset.** If `K_x : Set V` and
`S : Finset V` satisfy `x ∈ K_x`, `y ∉ K_x`, `Disjoint K_x S`, and zero cross-conductance between
`K_x` and `(K_x ∪ S)ᶜ`, then `effectiveConductance c {x} {y}` is bounded above by the effective
conductance from `x` to `S` in the restricted network on `K_x ∪ S`. -/
theorem effectiveConductance_le_shorted_cutset {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    [Fintype (K_x ∪ (S : Set V) : Set V)]
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0) :
    effectiveConductance c {x} {y} ≤
      effectiveConductance (restrictConductance c (K_x ∪ (S : Set V)))
        {⟨x, Or.inl hxK⟩} {v : (K_x ∪ (S : Set V) : Set V) | (v : V) ∈ S} := by
  classical
  have hdisj_Vx : Disjoint ({⟨x, Or.inl hxK⟩} : Set (K_x ∪ (S : Set V) : Set V))
      {v : (K_x ∪ (S : Set V) : Set V) | (v : V) ∈ S} :=
    Set.disjoint_singleton_left.mpr (by simpa using Set.disjoint_left.mp hdisj hxK)
  rw [effectiveConductance_def, effectiveConductance_def]
  refine le_csInf ((voltageSet_nonempty hdisj_Vx).image _) ?_
  rintro _ ⟨f₁, hf₁, rfl⟩
  rw [← effectiveConductance_def]
  let f : V → ℝ := fun v ↦ if hv : v ∈ K_x then f₁ ⟨v, Or.inl hv⟩ else 0
  have hf_mem : f ∈ voltageSet ({x} : Set V) {y} :=
    mem_voltageSet_iff.mpr
      ⟨fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu]
        simpa [f, hxK] using (mem_voltageSet_iff.mp hf₁).1 ⟨x, Or.inl hxK⟩ rfl,
       fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; simp [f, hyK]⟩
  have hf_comp : f ∘ Subtype.val = f₁ := by
    ext ⟨v, hvK | hvS⟩
    · simp [f, hvK]
    · simp [f, Set.disjoint_right.mp hdisj hvS, (mem_voltageSet_iff.mp hf₁).2 ⟨v, Or.inr hvS⟩ hvS]
  have hE : networkEnergy c f =
      networkEnergy (restrictConductance c (K_x ∪ (S : Set V))) f₁ := by
    rw [← hf_comp, networkEnergy_eq_half_sum_sq,
      networkEnergy_restrictConductance_eq c (K_x ∪ (S : Set V)) f]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_)
    by_cases huK : u ∈ K_x <;> by_cases huS : u ∈ S <;>
      by_cases hvK : v ∈ K_x <;> by_cases hvS : v ∈ S
    all_goals first
      | exact absurd huS (Set.disjoint_left.mp hdisj huK)
      | exact absurd hvS (Set.disjoint_left.mp hdisj hvK)
      | (rw [hcross u huK v hvK hvS]; simp [huK, huS, hvK, hvS])
      | (rw [hc.symm u v, hcross v hvK u huK huS]; simp [huK, huS, hvK, hvS])
      | simp [f, huK, huS, hvK, hvS]
  exact hE ▸ effectiveConductance_le_networkEnergy c hf_mem

private noncomputable def unitClamp (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma unitClamp_sq_sub_le (a b : ℝ) :
    (unitClamp a - unitClamp b) ^ 2 ≤ (a - b) ^ 2 := by
  wlog hab : b ≤ a
  · simpa only [sub_sq_comm a b, sub_sq_comm (unitClamp a) (unitClamp b)] using
      this b a (le_of_not_ge hab)
  have huv : min 1 b ≤ min 1 a := min_le_min le_rfl hab
  have hmono : unitClamp b ≤ unitClamp a := max_le_max le_rfl huv
  have hmin : min 1 a - min 1 b ≤ a - b := by
    rcases le_total a 1 with ha1 | ha1
    · rw [min_eq_right ha1, min_eq_right (hab.trans ha1)]
    · rw [min_eq_left ha1]
      rcases le_total b 1 with hb1 | hb1 <;>
        [rw [min_eq_right hb1]; rw [min_eq_left hb1]] <;> linarith
  have hmax : max 0 (min 1 a) - max 0 (min 1 b) ≤ min 1 a - min 1 b := by
    rcases le_total (min 1 b) 0 with hb0 | hb0
    · rw [max_eq_left hb0]
      rcases le_total (min 1 a) 0 with ha0 | ha0 <;>
        [rw [max_eq_left ha0]; rw [max_eq_right ha0]] <;> linarith
    · rw [max_eq_right hb0, max_eq_right (hb0.trans huv)]
  have hdiff : unitClamp a - unitClamp b ≤ a - b := hmax.trans hmin
  have hnonneg : 0 ≤ unitClamp a - unitClamp b := sub_nonneg.mpr hmono
  nlinarith

private lemma inf'_sub_inf'_sq_le_sum_sq {W : Type*} (S : Finset W) (hS : S.Nonempty)
    (a b : W → ℝ) :
    (S.inf' hS a - S.inf' hS b) ^ 2 ≤ ∑ z ∈ S, (a z - b z) ^ 2 := by
  obtain ⟨z₁, hz₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hS a
  obtain ⟨z₂, hz₂, hmin₂⟩ := Finset.exists_mem_eq_inf' hS b
  rcases le_total (S.inf' hS a) (S.inf' hS b) with hle | hle
  · have h1 : 0 ≤ S.inf' hS b - S.inf' hS a := sub_nonneg.mpr hle
    have h2 : S.inf' hS b - S.inf' hS a ≤ b z₁ - a z₁ :=
      hmin₁ ▸ sub_le_sub_right (Finset.inf'_le b hz₁) _
    exact (by nlinarith : (S.inf' hS a - S.inf' hS b) ^ 2 ≤ (a z₁ - b z₁) ^ 2).trans
      (Finset.single_le_sum (fun z _ ↦ sq_nonneg (a z - b z)) hz₁)
  · have h1 : 0 ≤ S.inf' hS a - S.inf' hS b := sub_nonneg.mpr hle
    have h2 : S.inf' hS a - S.inf' hS b ≤ a z₂ - b z₂ :=
      hmin₂ ▸ sub_le_sub_right (Finset.inf'_le a hz₂) _
    exact (by nlinarith : (S.inf' hS a - S.inf' hS b) ^ 2 ≤ (a z₂ - b z₂) ^ 2).trans
      (Finset.single_le_sum (fun z _ ↦ sq_nonneg (a z - b z)) hz₂)

/-- **Clamped minimum subadditivity.** For any finite weight kernel `H : W → W → ℝ≥0`, vertex
`x : W`, and finite set `S : Finset W`, `effectiveConductance H {x} (S : Set W) ≤
∑ z ∈ S, effectiveConductance H {x} {z}`. -/
theorem effectiveConductance_finset_le_sum {W : Type*} [Fintype W]
    (H : W → W → ℝ≥0) (x : W) (S : Finset W) :
    effectiveConductance H {x} (S : Set W) ≤ ∑ z ∈ S, effectiveConductance H {x} {z} := by
  classical
  by_cases hxS : x ∈ S
  · have hemp : voltageSet ({x} : Set W) (S : Set W) = ∅ := by
      ext f
      simp only [mem_voltageSet_iff, Set.mem_singleton_iff, forall_eq, Finset.mem_coe,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h0; linarith [h0 x hxS]
    rw [effectiveConductance_def, hemp, Set.image_empty, Real.sInf_empty]
    exact Finset.sum_nonneg fun z _ ↦ effectiveConductance_nonneg' H {x} {z}
  · by_cases hSne : S.Nonempty
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      set δ : ℝ := ε / (S.card : ℝ)
      have hex : ∀ z : W, ∃ f : W → ℝ, z ∈ S →
          f ∈ voltageSet ({x} : Set W) {z} ∧
            networkEnergy H f < effectiveConductance H {x} {z} + δ := by
        intro z
        by_cases hzS : z ∈ S
        · have hne : (networkEnergy H '' voltageSet ({x} : Set W) {z}).Nonempty :=
            (voltageSet_nonempty
              (Set.disjoint_singleton.mpr fun (h : x = z) ↦ hxS (h ▸ hzS))).image _
          have hlt : effectiveConductance H {x} {z} < effectiveConductance H {x} {z} + δ :=
            lt_add_of_pos_right _ (div_pos hε hcard_pos)
          rw [effectiveConductance_def] at hlt
          obtain ⟨_, ⟨f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
          rw [← effectiveConductance_def] at hr
          exact ⟨f, fun _ ↦ ⟨hf, hr⟩⟩
        · exact ⟨0, fun h ↦ absurd h hzS⟩
      choose f hf using hex
      let g : W → ℝ := fun w ↦ S.inf' hSne (fun z ↦ unitClamp (f z w))
      have hg_mem : g ∈ voltageSet ({x} : Set W) (S : Set W) := by
        refine mem_voltageSet_iff.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rw [Set.mem_singleton_iff.mp hu]
          have hconst : ∀ z ∈ S, unitClamp (f z x) = 1 := fun z hz ↦ by
            rw [(mem_voltageSet_iff.mp (hf z hz).1).1 x rfl]; norm_num [unitClamp]
          exact le_antisymm
            (Finset.inf'_le_of_le _ hSne.choose_spec (hconst _ hSne.choose_spec).le)
            (Finset.le_inf' _ _ fun z hz ↦ (hconst z hz).ge)
        · rw [Finset.mem_coe] at hu
          have hle0 : g u ≤ 0 := by
            have hfu : unitClamp (f u u) = 0 := by
              rw [(mem_voltageSet_iff.mp (hf u hu).1).2 u rfl]; norm_num [unitClamp]
            exact hfu ▸ Finset.inf'_le (fun z ↦ unitClamp (f z u)) hu
          exact le_antisymm hle0 (Finset.le_inf' _ _ fun z _ ↦ le_max_left 0 _)
      have hE_g : networkEnergy H g ≤ ∑ z ∈ S, networkEnergy H (f z) := by
        rw [networkEnergy_eq_half_sum_sq]
        have hpt : ∀ u v : W,
            (H u v : ℝ) * (g u - g v) ^ 2 ≤ ∑ z ∈ S, (H u v : ℝ) * (f z u - f z v) ^ 2 :=
          fun u v ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((inf'_sub_inf'_sq_le_sum_sq S hSne
              (fun z ↦ unitClamp (f z u)) (fun z ↦ unitClamp (f z v))).trans
              (Finset.sum_le_sum fun z _ ↦ unitClamp_sq_sub_le (f z u) (f z v)))
              (NNReal.coe_nonneg _)
        calc (1 / 2 : ℝ) * ∑ u : W, ∑ v : W, (H u v : ℝ) * (g u - g v) ^ 2
            ≤ (1 / 2 : ℝ) * ∑ u : W, ∑ v : W,
                ∑ z ∈ S, (H u v : ℝ) * (f z u - f z v) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v) (by positivity)
          _ = ∑ z ∈ S, networkEnergy H (f z) := by
              simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ ↦ (networkEnergy_eq_half_sum_sq H (f z)).symm
      have hE_sum : ∑ z ∈ S, networkEnergy H (f z) ≤
          (∑ z ∈ S, effectiveConductance H {x} {z}) + ε := by
        have hlt_sum := Finset.sum_le_sum fun z hz ↦ (hf z hz).2.le
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ ε hcard_pos.ne'] at hlt_sum
        exact hlt_sum
      exact (effectiveConductance_le_networkEnergy H hg_mem).trans (hE_g.trans hE_sum)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.coe_empty, Finset.sum_empty]
      have h1 : (fun _ : W ↦ (1 : ℝ)) ∈ voltageSet ({x} : Set W) ∅ :=
        mem_voltageSet_iff.mpr ⟨fun _ _ ↦ rfl, fun _ h ↦ False.elim h⟩
      exact (effectiveConductance_le_networkEnergy H h1).trans
        (by rw [networkEnergy_eq_half_sum_sq]; simp)

private def cutsetSubFinset {V : Type*} (K_x : Set V) (S : Finset V) :
    Finset (K_x ∪ (S : Set V) : Set V) :=
  S.attach.map
    ⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; cases h; rfl⟩

private lemma coe_cutsetSubFinset {V : Type*} (K_x : Set V) (S : Finset V) :
    ((cutsetSubFinset K_x S : Finset (K_x ∪ (S : Set V) : Set V)) :
      Set (K_x ∪ (S : Set V) : Set V)) =
      {v : (K_x ∪ (S : Set V) : Set V) | (v : V) ∈ S} := by
  ext ⟨v, hv⟩
  simp only [cutsetSubFinset, Finset.coe_map, Set.mem_image, Finset.mem_coe,
    Finset.mem_attach, true_and, Subtype.exists, Set.mem_ofPred_eq]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun hvS ↦ ⟨v, hvS, rfl⟩⟩
  have hav : a = v := Subtype.ext_iff.mp h
  exact hav ▸ ha

private lemma card_cutsetSubFinset {V : Type*} (K_x : Set V) (S : Finset V) :
    (cutsetSubFinset K_x S).card = S.card := by
  simp [cutsetSubFinset]

/-- **Nonemptiness of a separating vertex cutset.** Whenever `0 < effectiveConductance c {x} {y}`,
any separating vertex cutset `S : Finset V` must be nonempty. -/
theorem cutset_nonempty_of_effectiveConductance_pos {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0)
    (hpos : 0 < effectiveConductance c {x} {y}) :
    S.Nonempty := by
  classical
  let _ : Fintype (K_x ∪ (S : Set V) : Set V) := Fintype.ofFinite _
  by_contra hSne
  have hle1 := effectiveConductance_le_shorted_cutset hc hxK hyK hdisj hcross
  have hle2 := effectiveConductance_finset_le_sum (restrictConductance c (K_x ∪ (S : Set V)))
    ⟨x, Or.inl hxK⟩ (cutsetSubFinset K_x S)
  rw [coe_cutsetSubFinset] at hle2
  have hsub_emp : cutsetSubFinset K_x S = ∅ := by
    rw [← Finset.card_eq_zero, card_cutsetSubFinset,
      Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
  rw [hsub_emp, Finset.sum_empty] at hle2
  linarith

private lemma exists_mem_cutset_pos_and_resistance_le {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    [Fintype (K_x ∪ (S : Set V) : Set V)]
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0)
    (hpos : 0 < effectiveConductance c {x} {y}) :
    ∃ (z : V) (hz : z ∈ S),
      0 < effectiveConductance (restrictConductance c (K_x ∪ (S : Set V)))
        {⟨x, Or.inl hxK⟩} {⟨z, Or.inr hz⟩} ∧
      (1 / (S.card : ℝ)) *
        effectiveResistance (restrictConductance c (K_x ∪ (S : Set V)))
          ⟨x, Or.inl hxK⟩ ⟨z, Or.inr hz⟩ ≤
        effectiveResistance c x y := by
  have hSne : S.Nonempty :=
    cutset_nonempty_of_effectiveConductance_pos hc hxK hyK hdisj hcross hpos
  let S_Vx : Finset (K_x ∪ (S : Set V) : Set V) := cutsetSubFinset K_x S
  have hS_Vx_ne : S_Vx.Nonempty := by
    rw [← Finset.card_pos, card_cutsetSubFinset]; exact hSne.card_pos
  let φ : (K_x ∪ (S : Set V) : Set V) → ℝ := fun v ↦
    effectiveConductance (restrictConductance c (K_x ∪ (S : Set V))) {⟨x, Or.inl hxK⟩} {v}
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image S_Vx φ hS_Vx_ne
  have hz₀ : v₀.1 ∈ S := by
    have hv₀' : v₀ ∈ (S_Vx : Set (K_x ∪ (S : Set V) : Set V)) := hv₀_mem
    rwa [coe_cutsetSubFinset] at hv₀'
  have hv₀_eq : v₀ = ⟨v₀.1, Or.inr hz₀⟩ := Subtype.ext rfl
  have hchain : effectiveConductance c {x} {y} ≤ (S.card : ℝ) * φ v₀ := by
    have h1 := effectiveConductance_le_shorted_cutset hc hxK hyK hdisj hcross
    have h2 := effectiveConductance_finset_le_sum (restrictConductance c (K_x ∪ (S : Set V)))
      ⟨x, Or.inl hxK⟩ S_Vx
    rw [coe_cutsetSubFinset] at h2
    have h3 : ∑ v ∈ S_Vx, φ v ≤ (S.card : ℝ) * φ v₀ :=
      (Finset.sum_le_sum fun v hv ↦ hv₀_max v hv).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, card_cutsetSubFinset])
    exact h1.trans (h2.trans h3)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hφ_pos : 0 < φ v₀ := by
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hcard_pos.le (le_of_not_gt hle)]
  refine ⟨v₀.1, hz₀, hv₀_eq ▸ hφ_pos, ?_⟩
  rw [effectiveResistance_def, effectiveResistance_def, ← hv₀_eq]
  have hinv := inv_anti₀ hpos hchain
  rw [mul_inv] at hinv
  simpa only [one_div] using hinv

/-- **Generalized parallel lower bound (witness form in the shorted subgraph).** Whenever
`0 < effectiveConductance c {x} {y}`, there exists `z ∈ S` such that
`(1 / (S.card : ℝ)) * effectiveResistance (restrictConductance c (K_x ∪ S)) x z ≤
effectiveResistance c x y`. -/
theorem exists_mem_cutset_effectiveResistance_restrict_le {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    [Fintype (K_x ∪ (S : Set V) : Set V)]
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0)
    (hpos : 0 < effectiveConductance c {x} {y}) :
    ∃ (z : V) (hz : z ∈ S),
      (1 / (S.card : ℝ)) *
        effectiveResistance (restrictConductance c (K_x ∪ (S : Set V)))
          ⟨x, Or.inl hxK⟩ ⟨z, Or.inr hz⟩ ≤
        effectiveResistance c x y :=
  let ⟨z, hz, _, hle⟩ := exists_mem_cutset_pos_and_resistance_le hc hxK hyK hdisj hcross hpos
  ⟨z, hz, hle⟩

/-- **Generalized parallel lower bound (`sInf` form in the shorted subgraph).** Whenever
`0 < effectiveConductance c {x} {y}`,
`effectiveResistance c x y ≥ (1 / S.card) * sInf {R_eff(c|_{V_x}; x, z) : z ∈ S}`. -/
theorem effectiveResistance_ge_inv_card_mul_sInf_cutset {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    [Fintype (K_x ∪ (S : Set V) : Set V)]
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0)
    (hpos : 0 < effectiveConductance c {x} {y}) :
    (1 / (S.card : ℝ)) *
      sInf ((fun v : (K_x ∪ (S : Set V) : Set V) ↦
        effectiveResistance (restrictConductance c (K_x ∪ (S : Set V)))
          ⟨x, Or.inl hxK⟩ v) ''
        {v : (K_x ∪ (S : Set V) : Set V) | (v : V) ∈ S}) ≤
      effectiveResistance c x y := by
  obtain ⟨z, hz, hle⟩ :=
    exists_mem_cutset_effectiveResistance_restrict_le hc hxK hyK hdisj hcross hpos
  have hbdd : BddBelow ((fun v : (K_x ∪ (S : Set V) : Set V) ↦
      effectiveResistance (restrictConductance c (K_x ∪ (S : Set V)))
        ⟨x, Or.inl hxK⟩ v) '' {v : (K_x ∪ (S : Set V) : Set V) | (v : V) ∈ S}) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact effectiveResistance_nonneg _ _ _⟩
  exact (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨⟨z, Or.inr hz⟩, hz, rfl⟩)
    (by positivity)).trans hle

/-- **Generalized parallel lower bound (ambient network witness form).** By Rayleigh
monotonicity, there also exists `z ∈ S` such that
`(1 / (S.card : ℝ)) * effectiveResistance c x z ≤ effectiveResistance c x y`. -/
theorem exists_mem_cutset_effectiveResistance_le {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {K_x : Set V} {S : Finset V}
    {x y : V} (hxK : x ∈ K_x) (hyK : y ∉ K_x) (hdisj : Disjoint K_x (S : Set V))
    (hcross : ∀ u ∈ K_x, ∀ v, v ∉ K_x → v ∉ S → c u v = 0)
    (hpos : 0 < effectiveConductance c {x} {y}) :
    ∃ z ∈ S, (1 / (S.card : ℝ)) * effectiveResistance c x z ≤ effectiveResistance c x y := by
  classical
  let _ : Fintype (K_x ∪ (S : Set V) : Set V) := Fintype.ofFinite _
  obtain ⟨z, hz, hpos_sub, hle⟩ :=
    exists_mem_cutset_pos_and_resistance_le hc hxK hyK hdisj hcross hpos
  have hres_le := effectiveResistance_le_of_embedding
    (⟨Subtype.val, Subtype.val_injective⟩ : (K_x ∪ (S : Set V) : Set V) ↪ V)
    (fun _ _ ↦ le_rfl) hpos_sub
  exact ⟨z, hz, (mul_le_mul_of_nonneg_left hres_le (by positivity)).trans hle⟩

end SubgraphRayleighAndCutsetParallel

end ProbabilityTheory

/-! ### Simple-graph cut-vertex, cutset, and induced-subgraph bridges -/

namespace SimpleGraph

section GraphCutSetBridges

/-- The unit conductance network of an induced subgraph `G.induce U` equals
`restrictConductance G.unitConductance U`. -/
@[simp]
theorem unitConductance_induce {V : Type*} (G : SimpleGraph V) (U : Set V) :
    (G.induce U).unitConductance = restrictConductance G.unitConductance U := by
  ext x y
  by_cases h : G.Adj x y
  · rw [restrictConductance_apply, unitConductance_of_adj h,
      unitConductance_of_adj (induce_adj.mpr h)]
  · rw [restrictConductance_apply, unitConductance_of_not_adj h,
      unitConductance_of_not_adj (fun h' ↦ h (induce_adj.mp h'))]

private lemma sq_sub_le_networkEnergy_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) (f : V → ℝ) :
    (f u - f v) ^ 2 ≤ networkEnergy G.unitConductance f := by
  classical
  set φ : V → ℝ := fun x ↦ ∑ y : V, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2
  have hφ_nonneg : ∀ x : V, 0 ≤ φ x := fun x ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hφu : (f u - f v) ^ 2 ≤ φ u := by
    have hle := Finset.single_le_sum (fun y _ ↦
      mul_nonneg (NNReal.coe_nonneg (G.unitConductance u y)) (sq_nonneg (f u - f y)))
      (Finset.mem_univ v)
    simpa [φ, unitConductance_of_adj hadj] using hle
  have hφv : (f u - f v) ^ 2 ≤ φ v := by
    have hle := Finset.single_le_sum (fun y _ ↦
      mul_nonneg (NNReal.coe_nonneg (G.unitConductance v y)) (sq_nonneg (f v - f y)))
      (Finset.mem_univ u)
    rw [unitConductance_of_adj hadj.symm, NNReal.coe_one, one_mul] at hle
    exact (by ring : (f u - f v) ^ 2 = (f v - f u) ^ 2) ▸ hle
  have hsum_ge : 2 * (f u - f v) ^ 2 ≤ ∑ x : V, φ x := by
    rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ u), ← Finset.add_sum_erase
      (Finset.univ.erase u) φ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ v⟩)]
    linarith [Finset.sum_nonneg fun x (_ : x ∈ (Finset.univ.erase u).erase v) ↦ hφ_nonneg x]
  rw [networkEnergy_eq_half_sum_sq]
  change (f u - f v) ^ 2 ≤ (1 / 2 : ℝ) * ∑ x : V, φ x
  linarith

/-- In any finite simple graph `G`, distinct reachable vertices `u ≠ v` have strictly positive
unit-conductance effective conductance `0 < effectiveConductance G.unitConductance {u} {v}`. -/
theorem effectiveConductance_singleton_pos_of_reachable {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (hreach : G.Reachable u v) (huv : u ≠ v) :
    0 < effectiveConductance G.unitConductance {u} {v} := by
  obtain ⟨p⟩ := hreach
  set L : ℕ := p.length
  have hL_pos : 0 < L := by cases p with | nil => exact absurd rfl huv | cons _ _ => simp [L]
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hle : (1 : ℝ) / (L : ℝ) ^ 2 ≤ effectiveConductance G.unitConductance {u} {v} := by
    rw [effectiveConductance_def]
    refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr huv)).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    let g : Fin L → ℝ := fun i ↦ f (p.getVert i) - f (p.getVert (i + 1))
    have htel : ∑ i : Fin L, g i = f u - f v := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (p.getVert i) - f (p.getVert (i + 1))),
        Finset.sum_range_sub' (fun i ↦ f (p.getVert i)) L, p.getVert_zero, p.getVert_length]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin L ↦ (1 : ℝ)) g
    have h1 : (∑ i : Fin L, (1 : ℝ) * g i) ^ 2 = 1 := by
      simp only [one_mul, htel, (mem_voltageSet_iff.mp hf).1 u rfl,
        (mem_voltageSet_iff.mp hf).2 v rfl]; norm_num
    have h2 : ∑ _ : Fin L, (1 : ℝ) ^ 2 = (L : ℝ) := by simp
    have h3 : ∑ i : Fin L, (g i) ^ 2 ≤ (L : ℝ) * networkEnergy G.unitConductance f :=
      (Finset.sum_le_sum fun i _ ↦
        sq_sub_le_networkEnergy_of_adj G (p.adj_getVert_succ i.isLt) f).trans (by simp)
    have hbound : 1 ≤ (L : ℝ) ^ 2 * networkEnergy G.unitConductance f := by
      calc (1 : ℝ) = (∑ i : Fin L, (1 : ℝ) * g i) ^ 2 := h1.symm
        _ ≤ (L : ℝ) * ∑ i : Fin L, (g i) ^ 2 := h2 ▸ hcs
        _ ≤ (L : ℝ) * ((L : ℝ) * networkEnergy G.unitConductance f) :=
            mul_le_mul_of_nonneg_left h3 hL_real_pos.le
        _ = (L : ℝ) ^ 2 * networkEnergy G.unitConductance f := by ring
    exact (div_le_iff₀ (sq_pos_of_pos hL_real_pos)).mpr (by linarith)
  exact lt_of_lt_of_le (div_pos one_pos (sq_pos_of_pos hL_real_pos)) hle

/-- **Induced-subgraph Rayleigh monotonicity for simple graphs.** For `U₁ ⊆ U₂` and `x, y : U₁`
with `0 < effectiveConductance (G.induce U₁).unitConductance {x} {y}`, effective resistance
decreases upon passing to `G.induce U₂`. -/
theorem effectiveResistance_induce_anti {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Set V}
    [Fintype U₁] [Fintype U₂] (hU : U₁ ⊆ U₂)
    {x y : U₁} (hpos : 0 < effectiveConductance (G.induce U₁).unitConductance {x} {y}) :
    effectiveResistance (G.induce U₂).unitConductance (Set.inclusion hU x) (Set.inclusion hU y) ≤
      effectiveResistance (G.induce U₁).unitConductance x y := by
  simp_rw [unitConductance_induce] at hpos ⊢
  exact effectiveResistance_restrictConductance_anti G.unitConductance hU hpos

/-- **Induced-subgraph graph-distance monotonicity.** For `U₁ ⊆ U₂`, if `x` and `y` are reachable
in `G.induce U₁`, then `(G.induce U₂).dist ⟨x, hU hx₁⟩ ⟨y, hU hy₁⟩ ≤
(G.induce U₁).dist ⟨x, hx₁⟩ ⟨y, hy₁⟩`. -/
theorem dist_induce_anti {V : Type*} (G : SimpleGraph V) {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂)
    {x y : V} (hx₁ : x ∈ U₁) (hy₁ : y ∈ U₁) (hreach : (G.induce U₁).Reachable ⟨x, hx₁⟩ ⟨y, hy₁⟩) :
    (G.induce U₂).dist ⟨x, hU hx₁⟩ ⟨y, hU hy₁⟩ ≤ (G.induce U₁).dist ⟨x, hx₁⟩ ⟨y, hy₁⟩ :=
  (G.induceHomOfLE hU).toHom.dist_le hreach

/-- **Graph-theoretic cut-vertex series law for effective resistance.** If `x` and `y` are
reachable in `G` and every walk `p : G.Walk x y` passes through `a`, then
`effectiveResistance G.unitConductance x y = effectiveResistance G.unitConductance x a +
effectiveResistance G.unitConductance a y`. -/
theorem effectiveResistance_unitConductance_cutVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) {x y a : V} (hreach : G.Reachable x y)
    (hcut : ∀ p : G.Walk x y, a ∈ p.support) :
    effectiveResistance G.unitConductance x y =
      effectiveResistance G.unitConductance x a + effectiveResistance G.unitConductance a y := by
  classical
  let V₁ : Set V := {v | ∃ p : G.Walk x v, a ∉ p.support.dropLast}
  let V₂ : Set V := insert a V₁ᶜ
  obtain ⟨q⟩ := hreach
  have haq : a ∈ q.support := hcut q
  have hx₁ : x ∈ V₁ := ⟨Walk.nil, by simp⟩
  have ha₁ : a ∈ V₁ := by
    refine ⟨q.takeUntil a haq, fun hmem ↦ ?_⟩
    have hcnt := Walk.count_support_takeUntil_eq_one q haq
    have hpos := List.count_pos_iff.mpr hmem
    have hsum : (q.takeUntil a haq).support.count a =
        (q.takeUntil a haq).support.dropLast.count a + 1 := by
      nth_rw 1 [← Walk.dropLast_support_concat (q.takeUntil a haq)]
      rw [List.count_append, List.count_cons_self, List.count_nil, zero_add]
    omega
  have hy₂ : y ∈ V₂ := by
    by_cases hya : y = a
    · exact hya ▸ Set.mem_insert a V₁ᶜ
    · refine Set.mem_insert_of_mem a fun ⟨p, hp⟩ ↦ ?_
      have hap : a ∈ p.support := hcut p
      rw [← Walk.dropLast_support_concat p, List.mem_append, List.mem_singleton] at hap
      rcases hap with h1 | h2 <;> [exact hp h1; exact hya h2.symm]
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext v; simp only [V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_univ,
      iff_true]; tauto
  have hinter : V₁ ∩ V₂ = {a} := by
    ext v; simp only [V₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hv₁, hv₂⟩ ↦ hv₂.resolve_right fun h ↦ h hv₁, fun hva ↦ by
      subst hva; exact ⟨ha₁, Or.inl rfl⟩⟩
  have hcross : ∀ u ∈ V₁, u ≠ a → ∀ v ∈ V₂, v ≠ a → G.unitConductance u v = 0 := by
    intro u ⟨pu, hpu⟩ hua v hv₂ hva
    refine unitConductance_of_not_adj fun hadj ↦
      (Set.mem_insert_iff.mp hv₂).resolve_left hva ⟨pu.concat hadj, ?_⟩
    rw [Walk.support_concat, List.dropLast_concat, ← Walk.dropLast_support_concat pu,
      List.mem_append, List.mem_singleton]
    rintro (h1 | h2) <;> [exact hpu h1; exact hua h2.symm]
  have hpos_disj : (0 < effectiveConductance G.unitConductance {x} {a} ∧
      0 < effectiveConductance G.unitConductance {a} {y}) ∨ x = a ∨ a = y := by
    rcases eq_or_ne x a with rfl | hxa; · exact Or.inr (Or.inl rfl)
    rcases eq_or_ne a y with rfl | hay; · exact Or.inr (Or.inr rfl)
    exact Or.inl
      ⟨effectiveConductance_singleton_pos_of_reachable G (q.takeUntil a haq).reachable hxa,
       effectiveConductance_singleton_pos_of_reachable G (q.dropUntil a haq).reachable hay⟩
  exact effectiveResistance_cutVertex_series (isConductanceNetwork_unitConductance G)
    hunion hinter hcross hx₁ hy₂ hpos_disj

/-- **Graph-theoretic cut-vertex series law for path distance.** If `x` and `y` are reachable in
`G` and every walk `p : G.Walk x y` passes through `a`, then
`G.dist x y = G.dist x a + G.dist a y`. -/
theorem dist_cutVertex_eq {V : Type*} (G : SimpleGraph V) {x y a : V}
    (hreach : G.Reachable x y) (hcut : ∀ p : G.Walk x y, a ∈ p.support) :
    G.dist x y = G.dist x a + G.dist a y := by
  classical
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hap : a ∈ p.support := hcut p
  have hlen : (p.takeUntil a hap).length + (p.dropUntil a hap).length = G.dist x y := by
    rw [← Walk.length_append, p.take_spec hap, hp]
  have hle : G.dist x a + G.dist a y ≤ G.dist x y := by
    linarith [dist_le (p.takeUntil a hap), dist_le (p.dropUntil a hap)]
  have hge := (p.takeUntil a hap).reachable.dist_triangle_left y
  omega

/-- The set of vertices reachable from `x` in `G` by a walk whose vertex support avoids `S`. -/
def walkAvoidSet {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : Set V :=
  {v | ∃ p : G.Walk x v, ∀ w ∈ p.support, w ∉ S}

/-- Definitional expansion of `walkAvoidSet`. -/
theorem walkAvoidSet_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) :
    walkAvoidSet G S x = {v | ∃ p : G.Walk x v, ∀ w ∈ p.support, w ∉ S} := by rfl

/-- Membership characterization for `walkAvoidSet G S x`. -/
@[simp, grind =]
theorem mem_walkAvoidSet_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} {x v : V} :
    v ∈ walkAvoidSet G S x ↔ ∃ p : G.Walk x v, ∀ w ∈ p.support, w ∉ S := by rfl

/-- Whenever `x ∉ S`, `x` belongs to `walkAvoidSet G S x`. -/
theorem mem_walkAvoidSet_self {V : Type*} {G : SimpleGraph V} {S : Finset V} {x : V}
    (hxS : x ∉ S) : x ∈ walkAvoidSet G S x :=
  ⟨Walk.nil, fun w hw ↦ by rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hxS⟩

private lemma walkAvoidSet_disjoint {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) :
    Disjoint (walkAvoidSet G S x) (S : Set V) :=
  Set.disjoint_left.mpr fun v ⟨p, hp⟩ hvS ↦ hp v p.end_mem_support hvS

private lemma walkAvoidSet_notMem_of_cut {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {x y : V} (hcut : ∀ p : G.Walk x y, ∃ z ∈ S, z ∈ p.support) : y ∉ walkAvoidSet G S x := by
  rintro ⟨p, hp⟩; obtain ⟨z, hzS, hzp⟩ := hcut p; exact hp z hzp hzS

private lemma walkAvoidSet_no_cross {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) :
    ∀ u ∈ walkAvoidSet G S x, ∀ v, v ∉ walkAvoidSet G S x → v ∉ S → G.unitConductance u v = 0 := by
  intro u ⟨p, hp⟩ v hvK hvS
  refine unitConductance_of_not_adj fun hadj ↦ hvK ⟨p.concat hadj, fun w hw ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  rcases hw with h1 | h2 <;> [exact hp w h1; exact h2 ▸ hvS]

private lemma exists_induce_walk_of_walkAvoidSet {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {x : V} :
    ∀ {u y : V} (p : G.Walk u y), y ∉ walkAvoidSet G S x → (hu : u ∈ walkAvoidSet G S x) →
      ∃ (z : V) (hz : z ∈ S)
        (q : (G.induce (walkAvoidSet G S x ∪ (S : Set V))).Walk ⟨u, Or.inl hu⟩ ⟨z, Or.inr hz⟩),
        q.length ≤ p.length := by
  intro u y p hyK hu
  induction p with
  | nil => exact absurd hu hyK
  | @cons u w y hadj p' ih =>
    by_cases hwS : w ∈ S
    · exact ⟨w, hwS, Walk.cons (induce_adj.mpr hadj) Walk.nil, by simp⟩
    · obtain ⟨pu, hpu⟩ := hu
      have hwK : w ∈ walkAvoidSet G S x := by
        refine ⟨pu.concat hadj, fun v hv ↦ ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | h2 <;> [exact hpu v h1; exact h2 ▸ hwS]
      obtain ⟨z, hz, q', hlen⟩ := ih hyK hwK
      exact ⟨z, hz, Walk.cons (induce_adj.mpr hadj) q', by simp only [Walk.length_cons]; omega⟩

/-- Any finite vertex set `S : Finset V` separating `x ∉ S` from a reachable vertex `y ∉ S`
must be nonempty. -/
theorem cutset_nonempty_of_separating {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {x y : V} (hreach : G.Reachable x y) (hxS : x ∉ S) (_hyS : y ∉ S)
    (hcut : ∀ p : G.Walk x y, ∃ z ∈ S, z ∈ p.support) : S.Nonempty := by
  obtain ⟨p⟩ := hreach
  obtain ⟨z, hz, -, -⟩ := exists_induce_walk_of_walkAvoidSet G p
    (walkAvoidSet_notMem_of_cut G hcut) (mem_walkAvoidSet_self hxS)
  exact ⟨z, hz⟩

/-- **Graph-theoretic vertex-cutset parallel bound for effective resistance.** If `S : Finset V`
separates `x ∉ S` from a reachable vertex `y ∉ S`, then there exists `z ∈ S` such that
`effectiveResistance G.unitConductance x y ≥
(1 / S.card) * effectiveResistance (G.induce (walkAvoidSet G S x ∪ S)).unitConductance x z`. -/
theorem effectiveResistance_unitConductance_cutset_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S : Finset V} {x y : V}
    [Fintype (walkAvoidSet G S x ∪ (S : Set V) : Set V)]
    (hreach : G.Reachable x y) (hxS : x ∉ S) (_hyS : y ∉ S)
    (hcut : ∀ p : G.Walk x y, ∃ z ∈ S, z ∈ p.support) :
    ∃ (z : V) (hz : z ∈ S),
      (1 / (S.card : ℝ)) *
        effectiveResistance (G.induce (walkAvoidSet G S x ∪ (S : Set V))).unitConductance
          ⟨x, Or.inl (mem_walkAvoidSet_self hxS)⟩ ⟨z, Or.inr hz⟩ ≤
        effectiveResistance G.unitConductance x y := by
  have hxK := mem_walkAvoidSet_self (G := G) hxS
  have hyK := walkAvoidSet_notMem_of_cut G hcut
  have hpos := effectiveConductance_singleton_pos_of_reachable G hreach (fun h ↦ hyK (h ▸ hxK))
  rw [unitConductance_induce]
  exact exists_mem_cutset_effectiveResistance_restrict_le (isConductanceNetwork_unitConductance G)
    hxK hyK (walkAvoidSet_disjoint G S x) (walkAvoidSet_no_cross G S x) hpos

/-- **Graph-theoretic vertex-cutset bound for path distance.** If `S : Finset V` separates
`x ∉ S` from a reachable vertex `y ∉ S`, then there exists `z ∈ S` such that
`(G.induce (walkAvoidSet G S x ∪ S)).dist x z ≤ G.dist x y`. -/
theorem dist_cutset_bound {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {x y : V} (hreach : G.Reachable x y) (hxS : x ∉ S) (_hyS : y ∉ S)
    (hcut : ∀ p : G.Walk x y, ∃ z ∈ S, z ∈ p.support) :
    ∃ (z : V) (hz : z ∈ S),
      (G.induce (walkAvoidSet G S x ∪ (S : Set V))).dist
          ⟨x, Or.inl (mem_walkAvoidSet_self hxS)⟩ ⟨z, Or.inr hz⟩ ≤
        G.dist x y := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨z, hz, q, hlen⟩ := exists_induce_walk_of_walkAvoidSet G p
    (walkAvoidSet_notMem_of_cut G hcut) (mem_walkAvoidSet_self hxS)
  exact ⟨z, hz, (dist_le q).trans (hp ▸ hlen)⟩

/-- **Scaled real-valued vertex-cutset bound for path distance.** -/
theorem real_dist_cutset_bound {V : Type*} (G : SimpleGraph V) {S : Finset V}
    {x y : V} (hreach : G.Reachable x y) (hxS : x ∉ S) (hyS : y ∉ S)
    (hcut : ∀ p : G.Walk x y, ∃ z ∈ S, z ∈ p.support) :
    ∃ (z : V) (hz : z ∈ S),
      (1 / (S.card : ℝ)) *
        ((G.induce (walkAvoidSet G S x ∪ (S : Set V))).dist
          ⟨x, Or.inl (mem_walkAvoidSet_self hxS)⟩ ⟨z, Or.inr hz⟩ : ℝ) ≤
        (G.dist x y : ℝ) := by
  obtain ⟨z, hz, hdist⟩ := dist_cutset_bound G hreach hxS hyS hcut
  have hinv_le : (1 : ℝ) / (S.card : ℝ) ≤ 1 := div_le_one_of_le₀
    (Nat.one_le_cast.mpr (Finset.Nonempty.card_pos ⟨z, hz⟩)) (by positivity)
  exact ⟨z, hz, (mul_le_of_le_one_left (Nat.cast_nonneg _) hinv_le).trans
    (Nat.cast_le.mpr hdist)⟩

end GraphCutSetBridges

/-! ### Concrete `Fin 3` and `Fin 4` cut-set witnesses and sharpness counterexamples -/

section ConcreteWitnesses

private lemma effectiveConductance_fin_three_zero_one (G : SimpleGraph (Fin 3))
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) :
    effectiveConductance G.unitConductance {(0 : Fin 3)} {(1 : Fin 3)} =
      1 + (G.unitConductance 0 2 : ℝ) / (1 + (G.unitConductance 0 2 : ℝ)) := by
  set c02 : ℝ := (G.unitConductance 0 2 : ℝ)
  have hden_pos : 0 < 1 + c02 := by linarith [NNReal.coe_nonneg (G.unitConductance 0 2)]
  let h : Fin 3 → ℝ := ![1, 0, c02 / (1 + c02)]
  have hh0 : h 0 = 1 := rfl
  have hh1 : h 1 = 0 := rfl
  have hh2 : h 2 = c02 / (1 + c02) := rfl
  have hh_mem : h ∈ voltageSet {(0 : Fin 3)} {(1 : Fin 3)} := mem_voltageSet_iff.mpr
    ⟨fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hh0,
     fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hh1⟩
  have hv2 : vertexConductance G.unitConductance 2 = c02 + 1 := by
    rw [vertexConductance_def, Fin.sum_univ_three,
      (isConductanceNetwork_unitConductance G).symm 2 0, unitConductance_of_adj h12.symm,
      unitConductance_self]
    change c02 + 1 + 0 = c02 + 1; ring
  have hne : 1 + c02 ≠ 0 := hden_pos.ne'
  have hpos2 : 0 < vertexConductance G.unitConductance 2 := by linarith
  have hharm : ∀ x : Fin 3, x ∉ ({(0 : Fin 3)} : Set (Fin 3)) ∪ {(1 : Fin 3)} →
      networkTransitionOp G.unitConductance h x = h x := fun x hx ↦ by
    fin_cases x
    · exact absurd (Or.inl rfl) hx
    · exact absurd (Or.inr rfl) hx
    · change networkTransitionOp G.unitConductance h 2 = h 2
      rw [networkTransitionOp_apply, Fin.sum_univ_three]
      simp_rw [conductanceKernel_real_singleton_of_pos hpos2, hv2]
      rw [(isConductanceNetwork_unitConductance G).symm 2 0,
        unitConductance_of_adj h12.symm, unitConductance_self, hh0, hh1, hh2]
      change c02 / (c02 + 1) * 1 + (1 : ℝ) / (c02 + 1) * 0 + 0 / (c02 + 1) * (c02 / (1 + c02)) =
        c02 / (1 + c02)
      rw [add_comm c02 1]; field_simp; ring
  rw [effectiveConductance_eq_networkEnergy_of_harmonic
      (isConductanceNetwork_unitConductance G) hh_mem hharm,
    networkEnergy_eq_half_sum_sq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, unitConductance_self, unitConductance_of_adj h01,
    unitConductance_of_adj h01.symm, unitConductance_of_adj h12,
    (isConductanceNetwork_unitConductance G).symm 2 0, unitConductance_of_adj h12.symm,
    hh0, hh1, hh2]
  change (1 / 2 : ℝ) * (0 * (1 - 1) ^ 2 + 1 * (1 - 0) ^ 2 + c02 * (1 - c02 / (1 + c02)) ^ 2 +
    (1 * (0 - 1) ^ 2 + 0 * (0 - 0) ^ 2 + 1 * (0 - c02 / (1 + c02)) ^ 2) +
    (c02 * (c02 / (1 + c02) - 1) ^ 2 + 1 * (c02 / (1 + c02) - 0) ^ 2 +
      0 * (c02 / (1 + c02) - c02 / (1 + c02)) ^ 2)) = 1 + c02 / (1 + c02)
  field_simp; ring

private lemma effectiveConductance_fin_three_one_two_eq_zero_one (G : SimpleGraph (Fin 3))
    (hsym : ∀ u v : Fin 3, G.Adj (Equiv.swap 0 2 u) (Equiv.swap 0 2 v) ↔ G.Adj u v) :
    effectiveConductance G.unitConductance {(1 : Fin 3)} {(2 : Fin 3)} =
      effectiveConductance G.unitConductance {(0 : Fin 3)} {(1 : Fin 3)} := by
  let σ := Equiv.swap (0 : Fin 3) 2
  have hσ0 : σ 0 = 2 := by decide
  have hσ1 : σ 1 = 1 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hadj_iff : ∀ u v : Fin 3, G.unitConductance (σ u) (σ v) = G.unitConductance u v := by
    intro u v; by_cases h : G.Adj u v
    · rw [unitConductance_of_adj ((hsym u v).mpr h), unitConductance_of_adj h]
    · rw [unitConductance_of_not_adj (fun h' ↦ h ((hsym u v).mp h')), unitConductance_of_not_adj h]
  refine le_antisymm ?_ ?_
  · rw [effectiveConductance_symm G.unitConductance {(1 : Fin 3)} {(2 : Fin 3)}]
    simpa only [Equiv.coe_toEmbedding, Set.image_singleton, hσ2, hσ1] using
      effectiveConductance_le_of_embedding (c₁ := G.unitConductance) (c₂ := G.unitConductance)
        σ.toEmbedding (fun u v ↦ (hadj_iff u v).ge)
        (Set.disjoint_singleton.mpr (by decide : (2 : Fin 3) ≠ 1))
  · rw [effectiveConductance_symm G.unitConductance {(1 : Fin 3)} {(2 : Fin 3)}]
    simpa only [Equiv.coe_toEmbedding, Set.image_singleton, hσ0, hσ1] using
      effectiveConductance_le_of_embedding (c₁ := G.unitConductance) (c₂ := G.unitConductance)
        σ.toEmbedding (fun u v ↦ (hadj_iff u v).symm.le)
        (Set.disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 1))

private lemma walk_pathGraph_three_mem_one (p : (pathGraph 3).Walk 0 2) :
    (1 : Fin 3) ∈ p.support := by
  cases p with
  | @cons _ v _ hadj _ =>
    have hv : v = 1 := by
      fin_cases v <;> [exact absurd hadj (by decide); rfl; exact absurd hadj (by decide)]
    subst hv; simp

/-- **Concrete `Fin 3` cut-vertex series witness (`1 + 1 = 2`).** On `pathGraph 3`, vertex `1`
separates `0` from `2`, giving exact series equality `R_eff(0, 2) = R_eff(0, 1) + R_eff(1, 2) = 2`
and `dist 0 2 = dist 0 1 + dist 1 2 = 2`. -/
theorem pathGraph_three_series_witness :
    effectiveResistance (pathGraph 3).unitConductance 0 1 = 1 ∧
    effectiveResistance (pathGraph 3).unitConductance 1 2 = 1 ∧
    effectiveResistance (pathGraph 3).unitConductance 0 2 = 2 ∧
    effectiveResistance (pathGraph 3).unitConductance 0 2 =
      effectiveResistance (pathGraph 3).unitConductance 0 1 +
        effectiveResistance (pathGraph 3).unitConductance 1 2 ∧
    (pathGraph 3).dist 0 2 = (pathGraph 3).dist 0 1 + (pathGraph 3).dist 1 2 := by
  have hC01 : effectiveConductance (pathGraph 3).unitConductance {(0 : Fin 3)} {(1 : Fin 3)} =
      1 := by
    rw [effectiveConductance_fin_three_zero_one (pathGraph 3) (by decide) (by decide),
      unitConductance_of_not_adj (by decide : ¬ (pathGraph 3).Adj 0 2)]; norm_num
  have hC12 : effectiveConductance (pathGraph 3).unitConductance {(1 : Fin 3)} {(2 : Fin 3)} =
      1 := by
    rw [effectiveConductance_fin_three_one_two_eq_zero_one (pathGraph 3) (by decide), hC01]
  have hR01 : effectiveResistance (pathGraph 3).unitConductance 0 1 = 1 := by
    rw [effectiveResistance_def, hC01]; norm_num
  have hR12 : effectiveResistance (pathGraph 3).unitConductance 1 2 = 1 := by
    rw [effectiveResistance_def, hC12]; norm_num
  have hreach : (pathGraph 3).Reachable 0 2 :=
    (Walk.cons (by decide : (pathGraph 3).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)).reachable
  have hser := effectiveResistance_unitConductance_cutVertex (pathGraph 3) hreach
    walk_pathGraph_three_mem_one
  refine ⟨hR01, hR12, ?_, hser, dist_cutVertex_eq (pathGraph 3) hreach walk_pathGraph_three_mem_one⟩
  rw [hser, hR01, hR12]; norm_num

/-- **Sharpness counterexample on `Fin 3`: adding a bypass edge breaks series equality.**
In `⊤ : SimpleGraph (Fin 3)`, the direct edge `{0, 2}` bypasses vertex `1`, so
`R_eff(0, 2) = 2 / 3 < 4 / 3 = R_eff(0, 1) + R_eff(1, 2)` and
`dist 0 2 = 1 < 2 = dist 0 1 + dist 1 2`. -/
theorem top_fin_three_bypass_counterexample :
    effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 0 2 = 2 / 3 ∧
    effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 0 2 <
      effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 0 1 +
        effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 1 2 ∧
    (⊤ : SimpleGraph (Fin 3)).dist 0 2 <
      (⊤ : SimpleGraph (Fin 3)).dist 0 1 + (⊤ : SimpleGraph (Fin 3)).dist 1 2 := by
  have hC01 : effectiveConductance (⊤ : SimpleGraph (Fin 3)).unitConductance
      {(0 : Fin 3)} {(1 : Fin 3)} = 3 / 2 := by
    rw [effectiveConductance_fin_three_zero_one (⊤ : SimpleGraph (Fin 3)) (by decide) (by decide),
      unitConductance_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)]; norm_num
  have hC12 : effectiveConductance (⊤ : SimpleGraph (Fin 3)).unitConductance
      {(1 : Fin 3)} {(2 : Fin 3)} = 3 / 2 := by
    rw [effectiveConductance_fin_three_one_two_eq_zero_one (⊤ : SimpleGraph (Fin 3)) (by decide),
      hC01]
  have hR02 : effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 0 2 = 2 / 3 := by
    rw [effectiveResistance_def, effectiveConductance_top_fin_three]; norm_num
  have hR01 : effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 0 1 = 2 / 3 := by
    rw [effectiveResistance_def, hC01]; norm_num
  have hR12 : effectiveResistance (⊤ : SimpleGraph (Fin 3)).unitConductance 1 2 = 2 / 3 := by
    rw [effectiveResistance_def, hC12]; norm_num
  refine ⟨hR02, ?_, ?_⟩
  · rw [hR02, hR01, hR12]; norm_num
  · rw [dist_top_of_ne (by decide : (0 : Fin 3) ≠ 2),
      dist_top_of_ne (by decide : (0 : Fin 3) ≠ 1),
      dist_top_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    omega

private lemma unitConductance_cycleGraph_four (u v : Fin 4) :
    ((cycleGraph 4).unitConductance u v : ℝ) = if (cycleGraph 4).Adj u v then 1 else 0 := by
  by_cases h : (cycleGraph 4).Adj u v <;> simp [h]

private lemma effectiveConductance_cycleGraph_four_zero_two :
    effectiveConductance (cycleGraph 4).unitConductance {(0 : Fin 4)} {(2 : Fin 4)} = 1 := by
  let h : Fin 4 → ℝ := ![1, 1 / 2, 0, 1 / 2]
  have h0 : h 0 = 1 := rfl
  have h1 : h 1 = 1 / 2 := rfl
  have h2 : h 2 = 0 := rfl
  have h3 : h 3 = 1 / 2 := rfl
  have hh_mem : h ∈ voltageSet {(0 : Fin 4)} {(2 : Fin 4)} := mem_voltageSet_iff.mpr
    ⟨fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ h0,
     fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ h2⟩
  have hadj : (cycleGraph 4).Adj 0 1 ∧ ¬ (cycleGraph 4).Adj 0 2 ∧ (cycleGraph 4).Adj 0 3 ∧
      (cycleGraph 4).Adj 1 0 ∧ ¬ (cycleGraph 4).Adj 1 1 ∧ (cycleGraph 4).Adj 1 2 ∧
      ¬ (cycleGraph 4).Adj 1 3 ∧ ¬ (cycleGraph 4).Adj 2 0 ∧ (cycleGraph 4).Adj 2 1 ∧
      (cycleGraph 4).Adj 2 3 ∧ (cycleGraph 4).Adj 3 0 ∧ ¬ (cycleGraph 4).Adj 3 1 ∧
      (cycleGraph 4).Adj 3 2 ∧ ¬ (cycleGraph 4).Adj 3 3 := by decide
  have hv1 : vertexConductance (cycleGraph 4).unitConductance 1 = 2 := by
    rw [vertexConductance_def, Fin.sum_univ_four]
    simp only [unitConductance_cycleGraph_four, hadj, ↓reduceIte]; norm_num
  have hv3 : vertexConductance (cycleGraph 4).unitConductance 3 = 2 := by
    rw [vertexConductance_def, Fin.sum_univ_four]
    simp only [unitConductance_cycleGraph_four, hadj, ↓reduceIte]; norm_num
  have hpos1 : 0 < vertexConductance (cycleGraph 4).unitConductance 1 := by linarith
  have hpos3 : 0 < vertexConductance (cycleGraph 4).unitConductance 3 := by linarith
  have hharm : ∀ x : Fin 4, x ∉ ({(0 : Fin 4)} : Set (Fin 4)) ∪ {(2 : Fin 4)} →
      networkTransitionOp (cycleGraph 4).unitConductance h x = h x := fun x hx ↦ by
    fin_cases x
    · exact absurd (Or.inl rfl) hx
    · change networkTransitionOp (cycleGraph 4).unitConductance h 1 = h 1
      rw [networkTransitionOp_apply, Fin.sum_univ_four]
      simp_rw [conductanceKernel_real_singleton_of_pos hpos1, hv1, unitConductance_cycleGraph_four]
      simp only [hadj, ↓reduceIte, h0, h1, h2, h3]; norm_num
    · exact absurd (Or.inr rfl) hx
    · change networkTransitionOp (cycleGraph 4).unitConductance h 3 = h 3
      rw [networkTransitionOp_apply, Fin.sum_univ_four]
      simp_rw [conductanceKernel_real_singleton_of_pos hpos3, hv3, unitConductance_cycleGraph_four]
      simp only [hadj, ↓reduceIte, h0, h1, h2, h3]; norm_num
  rw [effectiveConductance_eq_networkEnergy_of_harmonic
      (isConductanceNetwork_unitConductance (cycleGraph 4)) hh_mem hharm,
    networkEnergy_eq_half_sum_sq, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]; simp_rw [unitConductance_cycleGraph_four]
  simp only [hadj, ↓reduceIte, h0, h1, h2, h3]; norm_num

private lemma effectiveConductance_cycleGraph_four_induce_zero_one :
    let U : Set (Fin 4) := {0, 1, 3}
    effectiveConductance ((cycleGraph 4).induce U).unitConductance
        {⟨0, by simp [U]⟩} {⟨1, by simp [U]⟩} = 1 := by
  intro U
  let e : Fin 3 ≃ U :=
    { toFun := ![⟨1, by simp [U]⟩, ⟨0, by simp [U]⟩, ⟨3, by simp [U]⟩]
      invFun := fun v ↦ if v.1 = 1 then 0 else if v.1 = 0 then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> rfl }
  have hadj_iff : ∀ u v : Fin 3,
      ((cycleGraph 4).induce U).unitConductance (e u) (e v) =
        (pathGraph 3).unitConductance u v := by
    intro u v; fin_cases u <;> fin_cases v <;> dsimp only [e]
    all_goals first
      | (rw [unitConductance_of_adj (induce_adj.mpr (by decide)),
          unitConductance_of_adj (by decide)])
      | (rw [unitConductance_of_not_adj (fun h ↦ absurd (induce_adj.mp h) (by decide)),
          unitConductance_of_not_adj (by decide)])
  have hP : effectiveConductance (pathGraph 3).unitConductance {(0 : Fin 3)} {(1 : Fin 3)} = 1 := by
    rw [effectiveConductance_fin_three_zero_one (pathGraph 3) (by decide) (by decide),
      unitConductance_of_not_adj (by decide : ¬ (pathGraph 3).Adj 0 2)]; norm_num
  rw [← hP]; refine le_antisymm ?_ ?_
  · rw [effectiveConductance_symm ((cycleGraph 4).induce U).unitConductance]
    simpa [e] using effectiveConductance_le_of_embedding
      (c₁ := ((cycleGraph 4).induce U).unitConductance) (c₂ := (pathGraph 3).unitConductance)
      e.symm.toEmbedding (fun u v ↦ by simpa using (hadj_iff (e.symm u) (e.symm v)).le)
      (Set.disjoint_singleton.mpr (by decide : (⟨1, by simp [U]⟩ : U) ≠ ⟨0, by simp [U]⟩))
  · rw [effectiveConductance_symm ((cycleGraph 4).induce U).unitConductance]
    simpa [e] using effectiveConductance_le_of_embedding
      (c₁ := (pathGraph 3).unitConductance) (c₂ := ((cycleGraph 4).induce U).unitConductance)
      e.toEmbedding (fun u v ↦ (hadj_iff u v).ge)
      (Set.disjoint_singleton.mpr (by decide : (0 : Fin 3) ≠ 1))

/-- **Concrete `Fin 4` generalized parallel bound witness (`1 ≥ (1 / 2) * 1`).** In the `4`-cycle
`cycleGraph 4`, the cutset `S = {1, 3}` of cardinality `2` separates `0` from `2`:
`R_eff(0, 2) = 1 ≥ (1 / 2) * 1 = (1 / |S|) * R_eff(G[V_0]; 0, 1)` (with strict inequality
`1 / 2 < 1`), and `dist_{G[V_0]}(0, 1) = 1 ≤ 2 = dist_G(0, 2)`. -/
theorem cycleGraph_four_parallel_witness :
    let S : Finset (Fin 4) := {1, 3}
    let U : Set (Fin 4) := {0, 1, 3}
    S.card = 2 ∧
    effectiveResistance (cycleGraph 4).unitConductance 0 2 = 1 ∧
    effectiveResistance ((cycleGraph 4).induce U).unitConductance
        ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ = 1 ∧
    (1 / (S.card : ℝ)) *
      effectiveResistance ((cycleGraph 4).induce U).unitConductance
        ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ <
      effectiveResistance (cycleGraph 4).unitConductance 0 2 ∧
    ((cycleGraph 4).induce U).dist ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ ≤
      (cycleGraph 4).dist 0 2 := by
  intro S U
  have hS : S.card = 2 := by decide
  have hR02 : effectiveResistance (cycleGraph 4).unitConductance 0 2 = 1 := by
    rw [effectiveResistance_def, effectiveConductance_cycleGraph_four_zero_two]; norm_num
  have hRU : effectiveResistance ((cycleGraph 4).induce U).unitConductance
      ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ = 1 := by
    rw [effectiveResistance_def, effectiveConductance_cycleGraph_four_induce_zero_one]; norm_num
  have hdist_le : ((cycleGraph 4).induce U).dist ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ ≤
      (cycleGraph 4).dist 0 2 := by
    have h1 : ((cycleGraph 4).induce U).dist ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩ = 1 :=
      dist_eq_one_iff_adj.mpr (induce_adj.mpr (by decide))
    have h2 := ((Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)).reachable).pos_dist_of_ne
      (by decide)
    omega
  refine ⟨hS, hR02, hRU, by rw [hS, hRU, hR02]; norm_num, hdist_le⟩

end ConcreteWitnesses
end SimpleGraph
end
