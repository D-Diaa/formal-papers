module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Network Kron Trace and Resistance-Metric Uniqueness

This module proves the finite-network trace (Kron reduction / Schur complement) and
resistance-metric uniqueness theorems for finite symmetric conductance networks under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

- `PaperLib.ProbabilityTheory.kronElimConductance`,
  `PaperLib.ProbabilityTheory.restrictedLaplacianMatrix`: one-vertex Kron reduction and
  basepoint-restricted graph Laplacian matrix.
- `PaperLib.ProbabilityTheory.networkEnergy_eq_zero_iff_const`,
  `PaperLib.ProbabilityTheory.vertexConductance_pos_of_effectiveConductance_pos`: energy and degree
  positivity on connected finite networks.
- `PaperLib.ProbabilityTheory.networkEnergy_eq_kronElim_add`,
  `PaperLib.ProbabilityTheory.effectiveConductance_kronElim`,
  `PaperLib.ProbabilityTheory.exists_traceConductance_of_effectiveConductance_pos`: Kron energy
  decomposition and existence of the trace conductance network.
- `PaperLib.ProbabilityTheory.restrictedLaplacianMatrix_isUnit`,
  `PaperLib.ProbabilityTheory.greenMatrix_apply_eq`,
  `PaperLib.ProbabilityTheory.eq_of_effectiveResistance_eq`: Green-matrix formula and uniqueness of
  a zero-diagonal connected conductance network from its effective resistances, with `Fin 2`
  zero-diagonal sharpness counterexample.
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open scoped NNReal Matrix

/-! ### Energy Positivity and Vertex Conductance -/

private lemma networkEnergy_scale_sub {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f : V → ℝ) (a b : ℝ) :
    networkEnergy c (fun z ↦ (f z - b) / a) = a⁻¹ ^ 2 * networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  have hterm : ∀ x y : V, (c x y : ℝ) * ((f x - b) / a - (f y - b) / a) ^ 2 =
      a⁻¹ ^ 2 * ((c x y : ℝ) * (f x - f y) ^ 2) := fun _ _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma networkDirichlet_eq_sum_mul_laplacian {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (f g : V → ℝ) :
    networkDirichlet c f g = ∑ x : V, f x * ∑ y : V, (c x y : ℝ) * (g x - g y) := by
  rw [networkDirichlet_def]
  have h1 : ∑ x : V, ∑ y : V, (c x y : ℝ) * (f x - f y) * (g x - g y) =
      (∑ x : V, ∑ y : V, (c x y : ℝ) * f x * (g x - g y)) -
      (∑ x : V, ∑ y : V, (c x y : ℝ) * f y * (g x - g y)) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ x : V, ∑ y : V, (c x y : ℝ) * f y * (g x - g y) =
      -(∑ x : V, ∑ y : V, (c x y : ℝ) * f x * (g x - g y)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hc.symm x y]; ring
  have h3 : ∀ x : V, f x * ∑ y : V, (c x y : ℝ) * (g x - g y) =
      ∑ y : V, (c x y : ℝ) * f x * (g x - g y) := fun x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; simp_rw [h3]; ring

/-- On a connected finite conductance network, a function has zero Dirichlet energy if and only if
it is constant. -/
theorem networkEnergy_eq_zero_iff_const {V : Type*} [Fintype V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) (f : V → ℝ) :
    networkEnergy c f = 0 ↔ ∀ x y : V, f x = f y := by
  refine ⟨fun hE x y ↦ by_contra fun hxy ↦ ?_, fun hconst ↦ ?_⟩
  · have hg : (fun z ↦ (f z - f y) / (f x - f y)) ∈ voltageSet {x} {y} := mem_voltageSet_iff.mpr
      ⟨fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact div_self (sub_ne_zero.mpr hxy),
       fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp⟩
    have hEg : networkEnergy c (fun z ↦ (f z - f y) / (f x - f y)) = 0 := by
      rw [networkEnergy_scale_sub, hE, mul_zero]
    linarith [effectiveConductance_le_networkEnergy c hg,
      hc_conn x y (fun h ↦ hxy (congrArg f h))]
  · rw [networkEnergy_def, networkDirichlet_eq_sum_mul_laplacian hc f f]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.sum_eq_zero fun y _ ↦ by rw [hconst x y, sub_self, mul_zero], mul_zero]

/-- If the effective conductance between two distinct vertices is positive, then the total
incident conductance at the source vertex is strictly positive. -/
theorem vertexConductance_pos_of_effectiveConductance_pos {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {x y : V} (hxy : x ≠ y)
    (hpos : 0 < effectiveConductance c {x} {y}) : 0 < vertexConductance c x := by
  classical
  by_contra hle
  have hc_zero : ∀ v : V, c x v = 0 := (vertexConductance_eq_zero_iff c x).mp
    (le_antisymm (not_lt.mp hle) (vertexConductance_nonneg c x))
  have hf : (fun z ↦ if z = x then (1 : ℝ) else 0) ∈ voltageSet {x} {y} := mem_voltageSet_iff.mpr
    ⟨fun z hz ↦ by simp [Set.mem_singleton_iff.mp hz],
     fun z hz ↦ by simp [Set.mem_singleton_iff.mp hz, hxy.symm]⟩
  have hEf : networkEnergy c (fun z ↦ if z = x then (1 : ℝ) else 0) = 0 := by
    rw [networkEnergy_def, networkDirichlet_eq_sum_mul_laplacian hc]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzx : z = x
    · subst hzx; rw [Finset.sum_eq_zero fun v _ ↦ by simp [hc_zero v], mul_zero]
    · simp [hzx]
  linarith [effectiveConductance_le_networkEnergy c hf]

/-! ### One-Vertex Kron Reduction -/

/-- One-vertex Kron reduction (star-mesh transform) eliminating vertex `z` from the conductance
network `c`. -/
noncomputable def kronElimConductance {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) (x y : {v : V // v ≠ z}) : ℝ≥0 :=
  if x = y then 0
  else c x.1 y.1 + NNReal.mk ((c z x.1 : ℝ) * (c z y.1 : ℝ) / vertexConductance c z)
    (div_nonneg (by positivity) (vertexConductance_nonneg c z))

/-- Unfolded formula for `kronElimConductance`. -/
theorem kronElimConductance_def {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) :
    kronElimConductance c z = fun x y : {v : V // v ≠ z} ↦
      if x = y then 0
      else c x.1 y.1 + NNReal.mk ((c z x.1 : ℝ) * (c z y.1 : ℝ) / vertexConductance c z)
        (div_nonneg (by positivity) (vertexConductance_nonneg c z)) := by rfl

/-- Pointwise evaluation of `kronElimConductance`. -/
@[simp] theorem kronElimConductance_apply {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) (x y : {v : V // v ≠ z}) :
    kronElimConductance c z x y = if x = y then 0
      else c x.1 y.1 + NNReal.mk ((c z x.1 : ℝ) * (c z y.1 : ℝ) / vertexConductance c z)
        (div_nonneg (by positivity) (vertexConductance_nonneg c z)) := by rfl

/-- The diagonal entries of the Kron-reduced conductance vanish. -/
theorem kronElimConductance_self {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) (x : {v : V // v ≠ z}) :
    kronElimConductance c z x x = 0 := by simp [kronElimConductance_apply]

private lemma coe_kronElimConductance {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) (x y : {v : V // v ≠ z}) :
    (kronElimConductance c z x y : ℝ) = if x = y then 0
      else (c x.1 y.1 : ℝ) + (c z x.1 : ℝ) * (c z y.1 : ℝ) / vertexConductance c z := by
  rw [kronElimConductance_apply]; split_ifs <;> rfl

/-- One-vertex Kron reduction preserves symmetry of a conductance network. -/
theorem isConductanceNetwork_kronElimConductance {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (z : V) :
    IsConductanceNetwork (kronElimConductance c z) := by
  rw [isConductanceNetwork_iff]; intro x y; apply NNReal.coe_injective
  rw [coe_kronElimConductance, coe_kronElimConductance]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, Ne.symm hxy, ↓reduceIte]; rw [hc.symm x.1 y.1]; ring

private lemma sum_univ_eq_add_sum_subtype_ne {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (g : V → ℝ) : ∑ v : V, g v = g z + ∑ x : {v : V // v ≠ z}, g x.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]; congr 1; symm
  exact Finset.sum_bij (fun (x : {v : V // v ≠ z}) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Exact energy decomposition for one-vertex Kron reduction: the energy on the full network
equals the Kron-reduced energy plus a quadratic penalty measuring the deviation of `f z` from the
conductance-weighted average of `f` over the remaining vertices. -/
theorem networkEnergy_eq_kronElim_add {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    {z : V} (hd : 0 < vertexConductance c z) (f : V → ℝ) :
    networkEnergy c f =
      networkEnergy (kronElimConductance c z) (fun x ↦ f x.1) +
      vertexConductance c z *
        (f z - (vertexConductance c z)⁻¹ *
          ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * f x.1) ^ 2 := by
  set d : ℝ := vertexConductance c z; have hd_ne : d ≠ 0 := ne_of_gt hd
  have hsum_d : ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) = d := by
    rw [show d = vertexConductance c z from rfl, vertexConductance_def,
      sum_univ_eq_add_sum_subtype_ne z (fun v ↦ (c z v : ℝ)), hdiag z, NNReal.coe_zero, zero_add]
  set μ : ℝ := d⁻¹ * ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * f x.1
  have hsum_zero : ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f x.1 - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_d]
    dsimp only [μ]; field_simp [hd_ne]; ring
  have hE_split : networkEnergy c f =
      (1 / 2 : ℝ) * ∑ x : {v : V // v ≠ z}, ∑ y : {v : V // v ≠ z},
        (c x.1 y.1 : ℝ) * (f x.1 - f y.1) ^ 2 +
      ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f z - f x.1) ^ 2 := by
    rw [networkEnergy_eq_half_sum_sq,
      sum_univ_eq_add_sum_subtype_ne z (fun u ↦ ∑ v : V, (c u v : ℝ) * (f u - f v) ^ 2),
      sum_univ_eq_add_sum_subtype_ne z (fun v ↦ (c z v : ℝ) * (f z - f v) ^ 2)]
    have hinner : ∀ x : {v : V // v ≠ z}, ∑ v : V, (c x.1 v : ℝ) * (f x.1 - f v) ^ 2 =
        (c z x.1 : ℝ) * (f z - f x.1) ^ 2 +
        ∑ y : {v : V // v ≠ z}, (c x.1 y.1 : ℝ) * (f x.1 - f y.1) ^ 2 := fun x ↦ by
      rw [sum_univ_eq_add_sum_subtype_ne z (fun v ↦ (c x.1 v : ℝ) * (f x.1 - f v) ^ 2),
        hc.symm x.1 z]; congr 1; ring
    simp_rw [hinner, Finset.sum_add_distrib]
    simp only [sub_self, sq, mul_zero, zero_add]; ring
  have hstar_var : ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f z - f x.1) ^ 2 =
      d * (f z - μ) ^ 2 + ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f x.1 - μ) ^ 2 := by
    have hpt : ∀ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f z - f x.1) ^ 2 =
        (c z x.1 : ℝ) * (f z - μ) ^ 2 - 2 * (f z - μ) * ((c z x.1 : ℝ) * (f x.1 - μ)) +
        (c z x.1 : ℝ) * (f x.1 - μ) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_d, hsum_zero]; ring
  have hkron_term : (1 / 2 : ℝ) * ∑ x : {v : V // v ≠ z}, ∑ y : {v : V // v ≠ z},
        ((c z x.1 : ℝ) * (c z y.1 : ℝ) / d) * (f x.1 - f y.1) ^ 2 =
      ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * (f x.1 - μ) ^ 2 := by
    have hpt : ∀ x y : {v : V // v ≠ z},
        ((c z x.1 : ℝ) * (c z y.1 : ℝ) / d) * (f x.1 - f y.1) ^ 2 =
          d⁻¹ * (((c z x.1 : ℝ) * (f x.1 - μ) ^ 2) * (c z y.1 : ℝ) -
            2 * ((c z x.1 : ℝ) * (f x.1 - μ)) * ((c z y.1 : ℝ) * (f y.1 - μ)) +
            (c z x.1 : ℝ) * ((c z y.1 : ℝ) * (f y.1 - μ) ^ 2)) := fun _ _ ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hsum_d, hsum_zero]; field_simp [hd_ne]; ring
  have hE_kron : networkEnergy (kronElimConductance c z) (fun x ↦ f x.1) =
      (1 / 2 : ℝ) * ∑ x : {v : V // v ≠ z}, ∑ y : {v : V // v ≠ z},
        (c x.1 y.1 : ℝ) * (f x.1 - f y.1) ^ 2 +
      (1 / 2 : ℝ) * ∑ x : {v : V // v ≠ z}, ∑ y : {v : V // v ≠ z},
        ((c z x.1 : ℝ) * (c z y.1 : ℝ) / d) * (f x.1 - f y.1) ^ 2 := by
    rw [networkEnergy_eq_half_sum_sq]
    have hpt : ∀ x y : {v : V // v ≠ z}, (kronElimConductance c z x y : ℝ) * (f x.1 - f y.1) ^ 2 =
        (c x.1 y.1 : ℝ) * (f x.1 - f y.1) ^ 2 +
        ((c z x.1 : ℝ) * (c z y.1 : ℝ) / d) * (f x.1 - f y.1) ^ 2 := fun x y ↦ by
      rw [coe_kronElimConductance]; split_ifs with hxy
      · subst hxy; simp
      · ring
    simp_rw [hpt, Finset.sum_add_distrib]; ring
  rw [hE_split, hstar_var, hE_kron, hkron_term]; ring

private lemma networkEnergy_kronElim_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    {z : V} (hd : 0 < vertexConductance c z) (f : V → ℝ) :
    networkEnergy (kronElimConductance c z) (fun x ↦ f x.1) ≤ networkEnergy c f := by
  rw [networkEnergy_eq_kronElim_add hc hdiag hd f]
  linarith [mul_nonneg hd.le (sq_nonneg (f z - (vertexConductance c z)⁻¹ *
    ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * f x.1))]

private noncomputable def harmonicExtend {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (z : V) (u : {v : V // v ≠ z} → ℝ) : V → ℝ :=
  fun v ↦ if hv : v = z then
      (vertexConductance c z)⁻¹ * ∑ x : {v : V // v ≠ z}, (c z x.1 : ℝ) * u x
    else u ⟨v, hv⟩

private lemma networkEnergy_harmonicExtend {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    {z : V} (hd : 0 < vertexConductance c z) (u : {v : V // v ≠ z} → ℝ) :
    networkEnergy c (harmonicExtend c z u) = networkEnergy (kronElimConductance c z) u := by
  rw [networkEnergy_eq_kronElim_add hc hdiag hd (harmonicExtend c z u)]
  have hne : ∀ x : {v : V // v ≠ z}, harmonicExtend c z u x.1 = u x :=
    fun x ↦ by simp [harmonicExtend, x.2]
  rw [show (fun x : {v : V // v ≠ z} ↦ harmonicExtend c z u x.1) = u from funext hne]
  simp_rw [hne]; simp [harmonicExtend]

/-- One-vertex Kron reduction preserves effective conductance between any disjoint subsets of the
remaining vertices. -/
theorem effectiveConductance_kronElim {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    {z : V} (hd : 0 < vertexConductance c z)
    {A B : Set {v : V // v ≠ z}} (hAB : Disjoint A B) :
    effectiveConductance (kronElimConductance c z) A B =
      effectiveConductance c (Subtype.val '' A) (Subtype.val '' B) := by
  have hAB' := Set.disjoint_image_of_injective Subtype.val_injective hAB
  apply le_antisymm
  · rw [effectiveConductance_def c]
    refine le_csInf ((voltageSet_nonempty hAB').image (networkEnergy c)) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hu : (fun x : {v : V // v ≠ z} ↦ f x.1) ∈ voltageSet A B := mem_voltageSet_iff.mpr
      ⟨fun x hx ↦ (mem_voltageSet_iff.mp hf).1 x.1 ⟨x, hx, rfl⟩,
       fun x hx ↦ (mem_voltageSet_iff.mp hf).2 x.1 ⟨x, hx, rfl⟩⟩
    exact (effectiveConductance_le_networkEnergy _ hu).trans
      (networkEnergy_kronElim_le hc hdiag hd f)
  · rw [effectiveConductance_def (kronElimConductance c z)]
    refine le_csInf ((voltageSet_nonempty hAB).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hf : harmonicExtend c z u ∈ voltageSet (Subtype.val '' A) (Subtype.val '' B) :=
      mem_voltageSet_iff.mpr
        ⟨by rintro _ ⟨x, hx, rfl⟩; simp [harmonicExtend, x.2, (mem_voltageSet_iff.mp hu).1 x hx],
         by rintro _ ⟨x, hx, rfl⟩; simp [harmonicExtend, x.2, (mem_voltageSet_iff.mp hu).2 x hx]⟩
    simpa [networkEnergy_harmonicExtend hc hdiag hd u] using
      effectiveConductance_le_networkEnergy c hf

/-! ### Finite-Network Trace Existence -/

private lemma networkEnergy_comp_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (c : V₂ → V₂ → ℝ≥0) (f : V₂ → ℝ) :
    networkEnergy (fun x y ↦ c (e x) (e y)) (f ∘ e) = networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]; congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma effectiveConductance_comp_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (c : V₂ → V₂ → ℝ≥0) (S T : Set V₁) :
    effectiveConductance (fun x y ↦ c (e x) (e y)) S T =
      effectiveConductance c (e '' S) (e '' T) := by
  rw [effectiveConductance_def, effectiveConductance_def]; congr 1; ext r; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ e.symm, mem_voltageSet_iff.mpr
      ⟨by rintro _ ⟨x, hx, rfl⟩; simp [(mem_voltageSet_iff.mp hg).1 x hx],
       by rintro _ ⟨x, hx, rfl⟩; simp [(mem_voltageSet_iff.mp hg).2 x hx]⟩, ?_⟩
    rw [← networkEnergy_comp_equiv e c (g ∘ e.symm)]
    exact congrArg (networkEnergy _) (funext fun _ ↦ by simp)
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f ∘ e, mem_voltageSet_iff.mpr
      ⟨fun x hx ↦ (mem_voltageSet_iff.mp hf).1 (e x) ⟨x, hx, rfl⟩,
       fun x hx ↦ (mem_voltageSet_iff.mp hf).2 (e x) ⟨x, hx, rfl⟩⟩,
      networkEnergy_comp_equiv e c f⟩

private lemma exists_traceConductance_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ≥0},
      IsConductanceNetwork c → (∀ v, c v v = 0) →
      (∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) →
      ∀ (A : Finset V), A.Nonempty → (Finset.univ \ A).card = n →
      ∃ w : A → A → ℝ≥0, IsConductanceNetwork w ∧ (∀ a : A, w a a = 0) ∧
        (∀ a b : A, a ≠ b →
          effectiveConductance w {a} {b} = effectiveConductance c {a.1} {b.1}) ∧
        (∀ f : V → ℝ, networkEnergy w (fun a : A ↦ f a.1) ≤ networkEnergy c f) ∧
        (∀ u : A → ℝ, ∃ f : V → ℝ,
          (∀ a : A, f a.1 = u a) ∧ networkEnergy c f = networkEnergy w u) := by
  intro n; induction n with
  | zero =>
    intro V _ _ _ c hc hdiag _ A _ hcard
    have hmem : ∀ v : V, v ∈ A := fun v ↦ by
      by_contra hv
      exact (Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).ne' hcard
    let e : A ≃ V := ⟨Subtype.val, fun v ↦ ⟨v, hmem v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨fun a b ↦ c (e a) (e b), isConductanceNetwork_iff.mpr fun a b ↦ hc.symm a.1 b.1,
      fun a ↦ hdiag a.1, fun a b _ ↦ by rw [effectiveConductance_comp_equiv e c]; simp [e],
      fun f ↦ le_of_eq (networkEnergy_comp_equiv e c f), fun u ↦ ⟨u ∘ e.symm, fun a ↦ by simp [e],
        by rw [← networkEnergy_comp_equiv e c (u ∘ e.symm)]
           exact congrArg _ (funext fun _ ↦ by simp)⟩⟩
  | succ n ih =>
    intro V _ _ _ c hc hdiag hc_conn A hA hcard
    obtain ⟨z, hz_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ A).card)
    have hzA : z ∉ A := (Finset.mem_sdiff.mp hz_sdiff).2
    obtain ⟨a₀, ha₀⟩ := hA; have hza₀ : z ≠ a₀ := fun h ↦ hzA (h ▸ ha₀)
    have hdz := vertexConductance_pos_of_effectiveConductance_pos hc hza₀ (hc_conn z a₀ hza₀)
    let V' := {v : V // v ≠ z}; have : Nonempty V' := ⟨⟨a₀, hza₀.symm⟩⟩
    let c' := kronElimConductance c z
    have hc_conn' : ∀ x y : V', x ≠ y → 0 < effectiveConductance c' {x} {y} := fun x y hxy ↦ by
      rw [effectiveConductance_kronElim hc hdiag hdz (Set.disjoint_singleton.mpr hxy),
        Set.image_singleton, Set.image_singleton]
      exact hc_conn x.1 y.1 (fun h ↦ hxy (Subtype.ext h))
    let A' : Finset V' := Finset.univ.filter (fun v : V' ↦ v.1 ∈ A)
    have hcard' : (Finset.univ \ A').card = n := by
      have hbij : (Finset.univ \ A').card = ((Finset.univ \ A).erase z).card :=
        Finset.card_bij (fun (v : V') _ ↦ v.1)
          (fun v hv ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun h ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
              (Finset.mem_filter.mp hm).2⟩, rfl⟩)
      rw [hbij, Finset.card_erase_of_mem hz_sdiff, hcard]; omega
    obtain ⟨w', hw', hdiag_w', hEC_w', hE_le', hExt'⟩ := ih
      (isConductanceNetwork_kronElimConductance hc z) (kronElimConductance_self c z) hc_conn' A'
      ⟨⟨a₀, hza₀.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩ hcard'
    let e : A ≃ A' :=
      ⟨fun a ↦ ⟨⟨a.1, fun h ↦ hzA (h ▸ a.2)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩,
        fun a' ↦ ⟨a'.1.1, (Finset.mem_filter.mp a'.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨fun a b ↦ w' (e a) (e b), isConductanceNetwork_iff.mpr fun a b ↦ hw'.symm (e a) (e b),
      fun a ↦ hdiag_w' (e a), ?_, fun f ↦ ?_, fun u ↦ ?_⟩
    · intro a b hab; have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
      rw [effectiveConductance_comp_equiv e w', Set.image_singleton, Set.image_singleton,
        hEC_w' (e a) (e b) heab, effectiveConductance_kronElim hc hdiag hdz
          (Set.disjoint_singleton.mpr (fun h ↦ heab (Subtype.ext h)))]; simp [e]
    · exact (networkEnergy_comp_equiv e w' (fun a' : A' ↦ f a'.1.1)).le.trans
        ((hE_le' (fun v : V' ↦ f v.1)).trans (networkEnergy_kronElim_le hc hdiag hdz f))
    · obtain ⟨f', hf'_eq, hf'_E⟩ := hExt' (u ∘ e.symm)
      refine ⟨harmonicExtend c z f', fun a ↦ by
          simpa [harmonicExtend, show a.1 ≠ z from fun h ↦ hzA (h ▸ a.2), e] using hf'_eq (e a),
        by rw [networkEnergy_harmonicExtend hc hdiag hdz f', hf'_E,
            ← networkEnergy_comp_equiv e w' (u ∘ e.symm)]
           exact congrArg _ (funext fun _ ↦ by simp)⟩

/-- Existence of the finite-network trace (Kron reduction onto an arbitrary nonempty subset `A`):
there is a zero-diagonal symmetric conductance network on `A` preserving all pairwise effective
conductances and realizing the minimal Dirichlet energy over extensions to `V`. -/
theorem exists_traceConductance_of_effectiveConductance_pos
    {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (A : Finset V) (hA : A.Nonempty) :
    ∃ w : A → A → ℝ≥0, IsConductanceNetwork w ∧ (∀ a : A, w a a = 0) ∧
      (∀ a b : A, a ≠ b →
        effectiveConductance w {a} {b} = effectiveConductance c {a.1} {b.1}) ∧
      (∀ f : V → ℝ, networkEnergy w (fun a : A ↦ f a.1) ≤ networkEnergy c f) ∧
      (∀ u : A → ℝ, ∃ f : V → ℝ,
        (∀ a : A, f a.1 = u a) ∧ networkEnergy c f = networkEnergy w u) := by
  classical
  exact exists_traceConductance_aux (Finset.univ \ A).card hc hdiag hc_conn A hA rfl

/-! ### Basepoint-Restricted Laplacian, Green Matrix, and Uniqueness -/

/-- The Dirichlet-restricted graph Laplacian matrix obtained by deleting the row and column of
the basepoint `o`. -/
noncomputable def restrictedLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (o : V) : Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ :=
  fun x y ↦ if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ)

/-- Unfolded formula for `restrictedLaplacianMatrix`. -/
theorem restrictedLaplacianMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (o : V) : restrictedLaplacianMatrix c o = fun x y : {v : V // v ≠ o} ↦
      if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ) := by rfl

/-- Entrywise formula for `restrictedLaplacianMatrix`. -/
@[simp] theorem restrictedLaplacianMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ≥0) (o : V) (x y : {v : V // v ≠ o}) : restrictedLaplacianMatrix c o x y =
      if x = y then vertexConductance c x.1 else -(c x.1 y.1 : ℝ) := by rfl

private lemma restrictedLaplacianMatrix_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (o : V) :
    (restrictedLaplacianMatrix c o)ᵀ = restrictedLaplacianMatrix c o := by
  ext x y; simp only [Matrix.transpose_apply, restrictedLaplacianMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy, hc.symm y.1 x.1]

private def zeroExtend {V : Type*} [DecidableEq V] (o : V) (u : {v : V // v ≠ o} → ℝ) : V → ℝ :=
  fun v ↦ if hv : v = o then 0 else u ⟨v, hv⟩

private lemma restrictedLaplacianMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hdiag : ∀ v, c v v = 0) (o : V)
    (u : {v : V // v ≠ o} → ℝ) (x : {v : V // v ≠ o}) :
    (restrictedLaplacianMatrix c o *ᵥ u) x =
      ∑ v : V, (c x.1 v : ℝ) * (zeroExtend o u x.1 - zeroExtend o u v) := by
  have hrhs : ∑ v : V, (c x.1 v : ℝ) * (zeroExtend o u x.1 - zeroExtend o u v) =
      vertexConductance c x.1 * u x - ∑ y : {v : V // v ≠ o}, (c x.1 y.1 : ℝ) * u y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← vertexConductance_def]
    rw [sum_univ_eq_add_sum_subtype_ne o (fun v ↦ (c x.1 v : ℝ) * zeroExtend o u v)]
    simp only [zeroExtend, x.2, ↓reduceDIte, mul_zero, zero_add]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by simp [y.2]
  rw [hrhs, Matrix.mulVec, dotProduct]
  have hterm : ∀ y : {v : V // v ≠ o}, restrictedLaplacianMatrix c o x y * u y =
      (if x = y then vertexConductance c x.1 * u x else 0) - (c x.1 y.1 : ℝ) * u y := fun y ↦ by
    simp only [restrictedLaplacianMatrix_apply]; split_ifs with hxy
    · subst hxy; rw [hdiag x.1, NNReal.coe_zero, zero_mul, sub_zero]
    · ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- On a connected zero-diagonal finite conductance network, the basepoint-restricted Laplacian
matrix is invertible. -/
theorem restrictedLaplacianMatrix_isUnit {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) (o : V) :
    IsUnit (restrictedLaplacianMatrix c o) := by
  set L := restrictedLaplacianMatrix c o
  have hinj : Function.Injective (Matrix.toLin' L) := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hE : networkEnergy c (zeroExtend o u) = 0 := by
      rw [networkEnergy_def, networkDirichlet_eq_sum_mul_laplacian hc,
        sum_univ_eq_add_sum_subtype_ne o (fun w ↦
          zeroExtend o u w * ∑ v : V, (c w v : ℝ) * (zeroExtend o u w - zeroExtend o u v))]
      have hdot : ∑ x : {v : V // v ≠ o}, zeroExtend o u x.1 *
            ∑ v : V, (c x.1 v : ℝ) * (zeroExtend o u x.1 - zeroExtend o u v) =
          dotProduct u (L *ᵥ u) := Finset.sum_congr rfl fun x _ ↦ by
        rw [restrictedLaplacianMatrix_mulVec_apply hdiag o u x]; simp [zeroExtend, x.2]
      have hmul : L *ᵥ u = 0 := hu
      rw [hdot, hmul, dotProduct_zero]; simp [zeroExtend]
    have hconst := (networkEnergy_eq_zero_iff_const hc hc_conn (zeroExtend o u)).mp hE
    funext x; simpa [zeroExtend, x.2] using hconst x.1 o
  let e := LinearEquiv.ofBijective (Matrix.toLin' L)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine isUnit_iff_exists.mpr ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩ <;>
    (apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_one,
      Matrix.toLin'_toMatrix']
     exact LinearMap.ext fun u ↦ by first | exact e.apply_symm_apply u | exact e.symm_apply_apply u)

private lemma effectiveConductance_eq_networkEnergy_of_laplacian_zero {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) {A B : Set V} {f : V → ℝ}
    (hf : f ∈ voltageSet A B)
    (hlap : ∀ w : V, w ∉ A ∪ B → ∑ z : V, (c w z : ℝ) * (f w - f z) = 0) :
    effectiveConductance c A B = networkEnergy c f := by
  apply le_antisymm (effectiveConductance_le_networkEnergy c hf)
  rw [effectiveConductance_def]; refine le_csInf ⟨networkEnergy c f, f, hf, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  have hcross : networkDirichlet c (g - f) f = 0 := by
    rw [networkDirichlet_eq_sum_mul_laplacian hc (g - f) f]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ A ∪ B
    · rw [mem_voltageSet_iff] at hf hg
      rcases hw with hwA | hwB <;> simp [hf.1, hf.2, hg.1, hg.2, *]
    · rw [hlap w hw, mul_zero]
  have hdecomp : networkEnergy c g =
      networkEnergy c f + 2 * networkDirichlet c (g - f) f + networkEnergy c (g - f) := by
    conv_lhs => rw [show g = f + (g - f) from funext fun _ ↦ by simp]
    rw [networkEnergy_def, networkDirichlet_add_left, networkDirichlet_add_right,
      networkDirichlet_add_right, networkDirichlet_symm c f (g - f), ← networkEnergy_def,
      ← networkEnergy_def]; ring
  linarith [networkEnergy_nonneg c (g - f)]

private lemma greenMatrix_resistance_pair {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (o : V) {u v : V} (huv : u ≠ v) :
    let rhs : {z : V // z ≠ o} → ℝ :=
      fun z ↦ (if z.1 = u then 1 else 0) - (if z.1 = v then 1 else 0)
    let htilde : V → ℝ := zeroExtend o ((restrictedLaplacianMatrix c o)⁻¹ *ᵥ rhs)
    effectiveResistance c u v = htilde u - htilde v := by
  intro rhs htilde; set L := restrictedLaplacianMatrix c o
  have hLG : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L
    ((Matrix.isUnit_iff_isUnit_det L).mp (restrictedLaplacianMatrix_isUnit hc hdiag hc_conn o))
  have hlap : ∀ w : V, ∑ z : V, (c w z : ℝ) * (htilde w - htilde z) =
      (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
    have hne : ∀ w : {z : V // z ≠ o}, ∑ z : V, (c w.1 z : ℝ) * (htilde w.1 - htilde z) =
        (if w.1 = u then 1 else 0) - (if w.1 = v then 1 else 0) := fun w ↦ by
      change ∑ z : V, (c w.1 z : ℝ) *
          (zeroExtend o (L⁻¹ *ᵥ rhs) w.1 - zeroExtend o (L⁻¹ *ᵥ rhs) z) = rhs w
      rw [← restrictedLaplacianMatrix_mulVec_apply hdiag o (L⁻¹ *ᵥ rhs) w,
        Matrix.mulVec_mulVec, hLG, Matrix.one_mulVec]
    intro w; by_cases hwo : w = o
    · rw [hwo]
      have htot_L : ∑ w : V, ∑ z : V, (c w z : ℝ) * (htilde w - htilde z) = 0 := by
        simpa [networkDirichlet_const_left] using
          (networkDirichlet_eq_sum_mul_laplacian hc (fun _ ↦ 1) htilde).symm
      have htot_R : ∑ w : V, ((if w = u then (1 : ℝ) else 0) - (if w = v then 1 else 0)) = 0 := by
        simp [Finset.sum_sub_distrib]
      rw [sum_univ_eq_add_sum_subtype_ne o
        (fun w ↦ ∑ z : V, (c w z : ℝ) * (htilde w - htilde z))] at htot_L
      rw [sum_univ_eq_add_sum_subtype_ne o
        (fun w ↦ (if w = u then (1 : ℝ) else 0) - (if w = v then 1 else 0))] at htot_R
      have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun x (_ : x ∈ Finset.univ) ↦ hne x
      linarith
    · exact hne ⟨w, hwo⟩
  have hE : networkEnergy c htilde = htilde u - htilde v := by
    rw [networkEnergy_def, networkDirichlet_eq_sum_mul_laplacian hc htilde htilde]
    simp_rw [hlap, mul_sub, Finset.sum_sub_distrib]; simp
  have hpos : 0 < htilde u - htilde v := by
    refine lt_of_le_of_ne (hE ▸ networkEnergy_nonneg c htilde) fun h0 ↦ ?_
    have hconst := (networkEnergy_eq_zero_iff_const hc hc_conn htilde).mp (by linarith)
    have hu_eq := hlap u
    rw [Finset.sum_eq_zero fun z _ ↦ by rw [hconst u z, sub_self, mul_zero]] at hu_eq
    simp [huv] at hu_eq
  let f : V → ℝ := fun z ↦ (htilde z - htilde v) / (htilde u - htilde v)
  have hf : f ∈ voltageSet {u} {v} := mem_voltageSet_iff.mpr
    ⟨fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact div_self (ne_of_gt hpos),
     fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp [f]⟩
  have hlap_f : ∀ w : V, w ∉ ({u} : Set V) ∪ {v} → ∑ z : V, (c w z : ℝ) * (f w - f z) = 0 :=
    fun w hw ↦ by
      have hlw : ∑ z : V, (c w z : ℝ) * (htilde w - htilde z) = 0 := by
        rw [hlap w]; simp [show w ≠ u from fun h ↦ hw (Or.inl h),
          show w ≠ v from fun h ↦ hw (Or.inr h)]
      have hpt : ∀ z : V, (c w z : ℝ) * (f w - f z) =
          (htilde u - htilde v)⁻¹ * ((c w z : ℝ) * (htilde w - htilde z)) :=
        fun _ ↦ by simp only [f]; ring
      simp_rw [hpt, ← Finset.mul_sum, hlw, mul_zero]
  have hEC : effectiveConductance c {u} {v} = (htilde u - htilde v)⁻¹ := by
    rw [effectiveConductance_eq_networkEnergy_of_laplacian_zero hc hf hlap_f]
    change networkEnergy c (fun z ↦ (htilde z - htilde v) / (htilde u - htilde v)) = _
    rw [networkEnergy_scale_sub, hE]; field_simp [ne_of_gt hpos]
  rw [effectiveResistance_def, hEC, inv_inv]

/-- Exact Green-matrix formula: the inverse of the basepoint-restricted Laplacian expresses the
two-point Green function in terms of pairwise effective resistances. -/
theorem greenMatrix_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (hdiag : ∀ v, c v v = 0)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (o : V) (x y : {v : V // v ≠ o}) :
    (restrictedLaplacianMatrix c o)⁻¹ x y =
      (1 / 2 : ℝ) * (effectiveResistance c x.1 o + effectiveResistance c y.1 o -
        effectiveResistance c x.1 y.1) := by
  set L := restrictedLaplacianMatrix c o; set G := L⁻¹
  have hG_symm : ∀ a b : {v : V // v ≠ o}, G a b = G b a := by
    have hT : Gᵀ = G := by
      dsimp only [G]; rw [Matrix.transpose_nonsing_inv, restrictedLaplacianMatrix_transpose hc o]
    exact fun a b ↦ congrFun (congrFun hT.symm a) b
  have hdiag_R : ∀ a : {v : V // v ≠ o}, effectiveResistance c a.1 o = G a a := fun a ↦ by
    have hrhs : (fun z : {v : V // v ≠ o} ↦
        (if z.1 = a.1 then (1 : ℝ) else 0) - (if z.1 = o then 1 else 0)) =
        fun z ↦ if z = a then 1 else 0 := funext fun z ↦ by simp [z.2, Subtype.ext_iff]
    rw [greenMatrix_resistance_pair hc hdiag hc_conn o a.2, hrhs]
    simp [zeroExtend, a.2, Matrix.mulVec, dotProduct, G, L]
  by_cases hxy : x = y
  · subst hxy; rw [hdiag_R x, effectiveResistance_self]; ring
  · have hRxy : effectiveResistance c x.1 y.1 = G x x + G y y - 2 * G x y := by
      have hrhs : (fun z : {v : V // v ≠ o} ↦
          (if z.1 = x.1 then (1 : ℝ) else 0) - (if z.1 = y.1 then 1 else 0)) =
          fun z ↦ (if z = x then 1 else 0) - (if z = y then 1 else 0) :=
        funext fun z ↦ by simp [Subtype.ext_iff]
      rw [greenMatrix_resistance_pair hc hdiag hc_conn o (fun h ↦ hxy (Subtype.ext h)), hrhs]
      simp only [zeroExtend, x.2, y.2, ↓reduceDIte]
      have hmul : ∀ a : {v : V // v ≠ o},
          (G *ᵥ fun z ↦ (if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)) a =
            G a x - G a y := fun a ↦ by
        rw [Matrix.mulVec, dotProduct]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (G *ᵥ fun z ↦ (if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)) x -
        (G *ᵥ fun z ↦ (if z = x then (1 : ℝ) else 0) - (if z = y then 1 else 0)) y = _
      rw [hmul x, hmul y, hG_symm y x]; ring
    rw [hdiag_R x, hdiag_R y, hRxy]; ring

private lemma restrictedLaplacianMatrix_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ≥0} (hdiag : ∀ v, c v v = 0) (o : V) (x : {v : V // v ≠ o}) :
    ∑ y : {v : V // v ≠ o}, restrictedLaplacianMatrix c o x y = (c x.1 o : ℝ) := by
  have h := restrictedLaplacianMatrix_mulVec_apply hdiag o (fun _ ↦ 1) x
  rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_sum_subtype_ne o] at h
  have h0 : ∑ y : {v : V // v ≠ o}, (c x.1 y.1 : ℝ) *
      (zeroExtend o (fun _ ↦ 1) x.1 - zeroExtend o (fun _ ↦ 1) y.1) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by simp [zeroExtend, x.2, y.2]
  rw [h0] at h
  simpa [zeroExtend, x.2] using h

/-- Resistance-metric uniqueness: a connected zero-diagonal finite conductance network is uniquely
determined by its pairwise effective resistances. -/
theorem eq_of_effectiveResistance_eq {V : Type*} [Fintype V] {w₁ w₂ : V → V → ℝ≥0}
    (hw₁ : IsConductanceNetwork w₁) (hd₁ : ∀ v, w₁ v v = 0)
    (hc₁ : ∀ x y : V, x ≠ y → 0 < effectiveConductance w₁ {x} {y})
    (hw₂ : IsConductanceNetwork w₂) (hd₂ : ∀ v, w₂ v v = 0)
    (hc₂ : ∀ x y : V, x ≠ y → 0 < effectiveConductance w₂ {x} {y})
    (hR : ∀ x y : V, x ≠ y → effectiveResistance w₁ x y = effectiveResistance w₂ x y) :
    w₁ = w₂ := by
  classical
  funext x y; by_cases hxy : x = y
  · subst hxy; rw [hd₁ x, hd₂ x]
  · have hG_eq : (restrictedLaplacianMatrix w₁ x)⁻¹ = (restrictedLaplacianMatrix w₂ x)⁻¹ := by
      ext a b
      rw [greenMatrix_apply_eq hw₁ hd₁ hc₁ x a b, greenMatrix_apply_eq hw₂ hd₂ hc₂ x a b,
        hR a.1 x a.2, hR b.1 x b.2]
      by_cases hab : a = b
      · subst hab; rw [effectiveResistance_self, effectiveResistance_self]
      · rw [hR a.1 b.1 (fun h ↦ hab (Subtype.ext h))]
    have hL_eq : restrictedLaplacianMatrix w₁ x = restrictedLaplacianMatrix w₂ x := by
      rw [← Matrix.nonsing_inv_nonsing_inv (restrictedLaplacianMatrix w₁ x)
          ((Matrix.isUnit_iff_isUnit_det _).mp (restrictedLaplacianMatrix_isUnit hw₁ hd₁ hc₁ x)),
        ← Matrix.nonsing_inv_nonsing_inv (restrictedLaplacianMatrix w₂ x)
          ((Matrix.isUnit_iff_isUnit_det _).mp (restrictedLaplacianMatrix_isUnit hw₂ hd₂ hc₂ x)),
        hG_eq]
    have hrow : (w₁ y x : ℝ) = (w₂ y x : ℝ) := by
      rw [← restrictedLaplacianMatrix_row_sum hd₁ x ⟨y, Ne.symm hxy⟩,
        ← restrictedLaplacianMatrix_row_sum hd₂ x ⟨y, Ne.symm hxy⟩, hL_eq]
    rw [hw₁.symm x y, hw₂.symm x y, NNReal.coe_injective hrow]

/-! ### Non-Degenerate Witness and Sharpness Counterexample -/

/-- Non-degenerate witness on the three-vertex path graph: eliminating the middle vertex produces
a single edge of conductance `1 / 2`, matching the series effective conductance between the
endpoints. -/
private theorem pathGraph_three_kronElim_witness :
    let c := (SimpleGraph.pathGraph 3).unitConductance
    let a0 : {v : Fin 3 // v ≠ 1} := ⟨0, by decide⟩
    let a2 : {v : Fin 3 // v ≠ 1} := ⟨2, by decide⟩
    kronElimConductance c 1 a0 a2 = (1 / 2 : ℝ≥0) ∧
      effectiveConductance (kronElimConductance c 1) {a0} {a2} = 1 / 2 ∧
      effectiveConductance c {0} {2} = 1 / 2 := by
  intro c a0 a2
  have hc02 : c 0 2 = 0 := SimpleGraph.unitConductance_of_not_adj (by decide)
  have hc10 : c 1 0 = 1 := SimpleGraph.unitConductance_of_adj (by decide)
  have hc11 : c 1 1 = 0 := SimpleGraph.unitConductance_self _ 1
  have hc12 : c 1 2 = 1 := SimpleGraph.unitConductance_of_adj (by decide)
  have hd1 : vertexConductance c 1 = 2 := by
    rw [vertexConductance_def, Fin.sum_univ_three, hc10, hc11, hc12]; norm_num
  refine ⟨by
      apply NNReal.coe_injective
      rw [coe_kronElimConductance, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      change (c 0 2 : ℝ) + (c 1 0 : ℝ) * (c 1 2 : ℝ) / vertexConductance c 1 = (1 / 2 : ℝ≥0)
      rw [hc02, hc10, hc12, hd1]; norm_num,
    by rw [effectiveConductance_kronElim (SimpleGraph.isConductanceNetwork_unitConductance _)
         (SimpleGraph.unitConductance_self _) (by linarith)
           (Set.disjoint_singleton.mpr (by decide))]
       simpa [a0, a2] using SimpleGraph.effectiveConductance_pathGraph_three,
    SimpleGraph.effectiveConductance_pathGraph_three⟩

/-- Sharpness of the zero-diagonal hypothesis in resistance-metric uniqueness: adding positive
self-loop conductances leaves all pairwise effective resistances unchanged while producing a
distinct symmetric conductance network. -/
theorem exists_distinct_conductanceNetwork_same_effectiveResistance_of_nonzero_diag :
    ∃ w₁ w₂ : Fin 2 → Fin 2 → ℝ≥0, IsConductanceNetwork w₁ ∧ IsConductanceNetwork w₂ ∧
      (∀ x y : Fin 2, x ≠ y → 0 < effectiveConductance w₁ {x} {y}) ∧
      (∀ x y : Fin 2, x ≠ y → 0 < effectiveConductance w₂ {x} {y}) ∧
      (∀ x y : Fin 2, effectiveResistance w₁ x y = effectiveResistance w₂ x y) ∧ w₁ ≠ w₂ := by
  let w₁ : Fin 2 → Fin 2 → ℝ≥0 := fun x y ↦ if x = y then 0 else 1
  let w₂ : Fin 2 → Fin 2 → ℝ≥0 := fun _ _ ↦ 1
  have hE_eq : ∀ f : Fin 2 → ℝ, networkEnergy w₁ f = networkEnergy w₂ f := fun f ↦ by
    rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      by_cases hxy : x = y <;> simp [w₁, w₂, hxy]
  have hEC_eq : ∀ A B : Set (Fin 2), effectiveConductance w₁ A B = effectiveConductance w₂ A B :=
    fun A B ↦ by rw [effectiveConductance_def, effectiveConductance_def]; congr 1; ext; simp [hE_eq]
  have hEC_pos : ∀ x y : Fin 2, x ≠ y → 0 < effectiveConductance w₁ {x} {y} := fun x y hxy ↦ by
    have hge : 1 ≤ effectiveConductance w₁ {x} {y} := by
      rw [effectiveConductance_def]
      refine le_csInf ((voltageSet_nonempty (Set.disjoint_singleton.mpr hxy)).image _) ?_
      rintro _ ⟨f, hf, rfl⟩; rw [mem_voltageSet_iff] at hf
      rw [networkEnergy_eq_half_sum_sq, Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · simp [w₁, hf.1 0 rfl, hf.2 1 rfl]; norm_num
      · simp [w₁, hf.1 1 rfl, hf.2 0 rfl]; norm_num
      · exact absurd rfl hxy
    linarith
  refine ⟨w₁, w₂, isConductanceNetwork_iff.mpr fun x y ↦ by
      by_cases hxy : x = y <;> simp [w₁, hxy, eq_comm],
    isConductanceNetwork_iff.mpr fun _ _ ↦ rfl, hEC_pos,
    fun x y hxy ↦ by rw [← hEC_eq]; exact hEC_pos x y hxy,
    fun x y ↦ by rw [effectiveResistance_def, effectiveResistance_def, hEC_eq],
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [w₁, w₂] at h0⟩

end PaperLib.ProbabilityTheory

end
