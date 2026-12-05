/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UniformOperator
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Port Graphs and the Tweaked $s$-Wide Replacement Product

Formalizes port-labeled regular graphs (`SimpleGraph.RegularPortGraph`), local invertibility,
Cayley port labelings, and the tweaked $s$-wide replacement product walk operators and walks:

1. **Port-labeled regular graphs**: `RegularPortGraph`, `rotMap`, `IsLocallyInvertible`, and
   symmetric doubly stochastic walk matrix `portWalkMatrix` with unit RMS contraction.
2. **Cayley port labelings**: `cayleyPortGraph` and agreement with `normWalkMatrix` of
   `SimpleGraph.mulCayley`.
3. **Replacement-product operators**: `interCloudRot`, `interCloudMatrix`,
   `intraCloudWalkMatrix`, `tweakedStepMatrix`, `tweakedStepTarget`, `tweakedStepRev`, and
   `tweakedStepEquiv`.
4. **Tweaked $s$-wide walks**: `SWideWalk`, `sWideWalkSeq`, `sWideWalkStart`, `sWideWalkEnd`,
   `sWideOuterCoords`, `sWideWalkConcatEquiv`, `sWideWalkShiftEquiv`, and `stepProd` moment
   identities (`uniformExpect_prod_sWideWalkSeq_eq_uniformInner_stepProd`).

## Main declarations

* `SimpleGraph.RegularPortGraph`, `SimpleGraph.RegularPortGraph.rotMap`,
  `SimpleGraph.RegularPortGraph.IsLocallyInvertible`,
  `SimpleGraph.RegularPortGraph.portWalkMatrix`, `SimpleGraph.cayleyPortGraph`.
* `SimpleGraph.interCloudRot`, `SimpleGraph.interCloudMatrix`,
  `SimpleGraph.intraCloudWalkMatrix`, `SimpleGraph.tweakedStepMatrix`,
  `SimpleGraph.tweakedStepTarget`, `SimpleGraph.tweakedStepRev`, `SimpleGraph.tweakedStepEquiv`.
* `SimpleGraph.SWideWalk`, `SimpleGraph.card_sWideWalk`, `SimpleGraph.sWideWalkSeq`,
  `SimpleGraph.sWideWalkStart`, `SimpleGraph.sWideWalkEnd`, `SimpleGraph.sWideOuterCoords`,
  `SimpleGraph.sWideWalkSplitLeft`, `SimpleGraph.sWideWalkSplitRight`,
  `SimpleGraph.sWideWalkConcat`, `SimpleGraph.sWideWalkConcatEquiv`,
  `SimpleGraph.sWideWalkShiftEquiv`,
  `SimpleGraph.uniformExpect_prod_sWideWalkSeq_eq_uniformInner_stepProd`.
-/

public section

open Finset Matrix PaperLib
open scoped BigOperators Kronecker

namespace SimpleGraph

private lemma rmsOpNorm_le_one_of_rms {U : Type*} [Fintype U] [DecidableEq U] (A : Matrix U U ℝ)
    (h : ∀ x : U → ℝ, Matrix.rmsVecNorm (A *ᵥ x) ≤ Matrix.rmsVecNorm x) :
    Matrix.rmsOpNorm A ≤ 1 := by
  rw [← Matrix.inducedMatOpNorm_rms_rms]
  exact Matrix.inducedMatOpNorm_le_of_forall (by simp) zero_le_one fun x ↦ by
    simpa only [one_mul] using h x

/-! ### 1. Regular Port Graphs and Port Walk Matrices -/

section RegularPortGraphSection

/-- A `d`-regular port-labeled graph on vertex set `V` with involutive rotation map
`(v, j) ↦ (neighbor v j, portInv v j)`. -/
@[ext]
structure RegularPortGraph (V : Type*) (d : ℕ) where
  /-- Target vertex reached from `v` along outgoing port `j`. -/
  neighbor : V → Fin d → V
  /-- Incoming port at `neighbor v j` paired with `(v, j)`. -/
  portInv : V → Fin d → Fin d
  /-- Traversing the matched incoming port returns to the original vertex. -/
  involution_neighbor : ∀ v j, neighbor (neighbor v j) (portInv v j) = v
  /-- Traversing the matched incoming port returns to the original port. -/
  involution_port : ∀ v j, portInv (neighbor v j) (portInv v j) = j

attribute [simp] RegularPortGraph.involution_neighbor RegularPortGraph.involution_port

variable {V : Type*} {d : ℕ}

/-- The rotation map `(v, j) ↦ (G.neighbor v j, G.portInv v j)` on `V × Fin d`. -/
def RegularPortGraph.rotMap (G : RegularPortGraph V d) : V × Fin d ≃ V × Fin d where
  toFun p := (G.neighbor p.1 p.2, G.portInv p.1 p.2)
  invFun p := (G.neighbor p.1 p.2, G.portInv p.1 p.2)
  left_inv p := Prod.ext (G.involution_neighbor p.1 p.2) (G.involution_port p.1 p.2)
  right_inv p := Prod.ext (G.involution_neighbor p.1 p.2) (G.involution_port p.1 p.2)

/-- Definitional function characterization of `RegularPortGraph.rotMap`. -/
theorem RegularPortGraph.rotMap_def (G : RegularPortGraph V d) :
    (G.rotMap : V × Fin d → V × Fin d) = fun p ↦ (G.neighbor p.1 p.2, G.portInv p.1 p.2) := by
  rfl

@[simp, grind =] theorem RegularPortGraph.rotMap_apply (G : RegularPortGraph V d) (v : V)
    (j : Fin d) : G.rotMap (v, j) = (G.neighbor v j, G.portInv v j) := by rfl

@[simp, grind =] theorem RegularPortGraph.rotMap_fst (G : RegularPortGraph V d)
    (p : V × Fin d) : (G.rotMap p).1 = G.neighbor p.1 p.2 := by rfl

@[simp, grind =] theorem RegularPortGraph.rotMap_snd (G : RegularPortGraph V d)
    (p : V × Fin d) : (G.rotMap p).2 = G.portInv p.1 p.2 := by rfl

@[simp] theorem RegularPortGraph.rotMap_symm (G : RegularPortGraph V d) :
    G.rotMap.symm = G.rotMap := by rfl

@[simp] theorem RegularPortGraph.rotMap_rotMap (G : RegularPortGraph V d) (p : V × Fin d) :
    G.rotMap (G.rotMap p) = p := G.rotMap.left_inv p

/-- A `RegularPortGraph` is *locally invertible* if `portInv v j` depends only on `j`. -/
def RegularPortGraph.IsLocallyInvertible (G : RegularPortGraph V d) : Prop :=
  ∃ φ : Fin d ≃ Fin d, ∀ v j, G.portInv v j = φ j

/-- Definitional equality for `RegularPortGraph.IsLocallyInvertible`. -/
theorem RegularPortGraph.isLocallyInvertible_def (G : RegularPortGraph V d) :
    G.IsLocallyInvertible = (∃ φ : Fin d ≃ Fin d, ∀ v j, G.portInv v j = φ j) := by rfl

@[simp, grind =] theorem RegularPortGraph.isLocallyInvertible_iff (G : RegularPortGraph V d) :
    G.IsLocallyInvertible ↔ ∃ φ : Fin d ≃ Fin d, ∀ v j, G.portInv v j = φ j := Iff.rfl

/-- Random-walk transition matrix of a `RegularPortGraph` over `V`. -/
noncomputable def RegularPortGraph.portWalkMatrix [DecidableEq V] (H : RegularPortGraph V d) :
    Matrix V V ℝ := Matrix.of fun u v ↦
  ((Finset.univ.filter fun j : Fin d ↦ H.neighbor u j = v).card : ℝ) / (d : ℝ)

/-- Definitional expansion of `RegularPortGraph.portWalkMatrix`. -/
theorem RegularPortGraph.portWalkMatrix_def [DecidableEq V] (H : RegularPortGraph V d) :
    H.portWalkMatrix = Matrix.of fun u v ↦
      ((Finset.univ.filter fun j : Fin d ↦ H.neighbor u j = v).card : ℝ) / (d : ℝ) := by rfl

@[simp, grind =] theorem RegularPortGraph.portWalkMatrix_apply [DecidableEq V]
    (H : RegularPortGraph V d) (u v : V) : H.portWalkMatrix u v =
      ((Finset.univ.filter fun j : Fin d ↦ H.neighbor u j = v).card : ℝ) / (d : ℝ) := by rfl

/-- Every `RegularPortGraph.portWalkMatrix` is symmetric. -/
theorem RegularPortGraph.isSymm_portWalkMatrix [DecidableEq V] (H : RegularPortGraph V d) :
    H.portWalkMatrix.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, portWalkMatrix_apply]; congr 2
  refine Finset.card_bij (fun j _ ↦ H.portInv v j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun k hk ↦ ?_) <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  · rw [← hj, H.involution_neighbor]
  · calc j₁ = H.portInv (H.neighbor v j₁) (H.portInv v j₁) := (H.involution_port v j₁).symm
      _ = H.portInv (H.neighbor v j₂) (H.portInv v j₂) := by rw [hj₁, h, ← hj₂]
      _ = j₂ := H.involution_port v j₂
  · exact ⟨H.portInv u k, by rw [← hk, H.involution_neighbor], by rw [← hk, H.involution_port]⟩

section PortWalkOperators
variable [Fintype V] [DecidableEq V] (H : RegularPortGraph V d)

/-- Action of `H.portWalkMatrix` on a vector `x : V → ℝ` at vertex `u`. -/
theorem RegularPortGraph.portWalkMatrix_mulVec_apply (x : V → ℝ) (u : V) :
    (H.portWalkMatrix *ᵥ x) u = (d : ℝ)⁻¹ * ∑ j : Fin d, x (H.neighbor u j) := by
  simp only [Matrix.mulVec, dotProduct, portWalkMatrix_apply, div_eq_inv_mul, mul_assoc,
    ← Finset.mul_sum]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin d))) (t := (univ : Finset V))
    (g := H.neighbor u) (fun _ _ ↦ mem_univ _) (f := fun j ↦ x (H.neighbor u j))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hc : ∑ j ∈ univ.filter (fun j : Fin d ↦ H.neighbor u j = v), x (H.neighbor u j) =
      ∑ _j ∈ univ.filter (fun j : Fin d ↦ H.neighbor u j = v), x v :=
    Finset.sum_congr rfl fun j hj ↦ congrArg x (mem_filter.mp hj).2
  rw [hc, Finset.sum_const, nsmul_eq_mul]

/-- When `0 < d`, `H.portWalkMatrix` fixes the all-ones vector. -/
theorem RegularPortGraph.portWalkMatrix_mulVec_one (hd : 0 < d) :
    H.portWalkMatrix *ᵥ (1 : V → ℝ) = 1 := by
  ext u; rw [H.portWalkMatrix_mulVec_apply]; simp [Nat.cast_ne_zero.mpr hd.ne']

/-- Every `RegularPortGraph.portWalkMatrix` is self-adjoint under `Matrix.unifAdjoint`. -/
theorem RegularPortGraph.unifAdjoint_portWalkMatrix :
    Matrix.unifAdjoint H.portWalkMatrix = H.portWalkMatrix :=
  Matrix.unifAdjoint_eq_self_of_isSymm H.isSymm_portWalkMatrix

/-- When `0 < d`, `H.portWalkMatrix` is a contraction for `Matrix.rmsVecNorm`. -/
theorem RegularPortGraph.rmsVecNorm_portWalkMatrix_mulVec_le (hd : 0 < d) (x : V → ℝ) :
    Matrix.rmsVecNorm (H.portWalkMatrix *ᵥ x) ≤ Matrix.rmsVecNorm x := by
  rcases isEmpty_or_nonempty V with hV | hV; · simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (u : V) : ((H.portWalkMatrix *ᵥ x) u) ^ 2 ≤
      (d : ℝ)⁻¹ * ∑ j : Fin d, x (H.neighbor u j) ^ 2 := by
    rw [H.portWalkMatrix_mulVec_apply, mul_pow, inv_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
      (fun j ↦ x (H.neighbor u j))
    simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    calc ((d : ℝ) ^ 2)⁻¹ * (∑ j : Fin d, x (H.neighbor u j)) ^ 2
        ≤ ((d : ℝ) ^ 2)⁻¹ * ((d : ℝ) * ∑ j : Fin d, x (H.neighbor u j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
      _ = (d : ℝ)⁻¹ * ∑ j : Fin d, x (H.neighbor u j) ^ 2 := by field_simp [hd_pos.ne']
  have hrot : ∑ u : V, ∑ j : Fin d, x (H.neighbor u j) ^ 2 = (d : ℝ) * ∑ v : V, x v ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have hcomp := H.rotMap.sum_comp (fun q : V × Fin d ↦ x q.1 ^ 2)
    have hlhs : ∑ p : V × Fin d, x (H.rotMap p).1 ^ 2 =
        ∑ p : V × Fin d, x (H.neighbor p.1 p.2) ^ 2 := Finset.sum_congr rfl fun p _ ↦ by simp
    rw [hlhs] at hcomp; rw [hcomp, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Matrix.rmsVecNorm_eq_sqrt_mean_sq, Matrix.rmsVecNorm_eq_sqrt_mean_sq]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hv_pos.le)
  calc ∑ u : V, ((H.portWalkMatrix *ᵥ x) u) ^ 2
      ≤ ∑ u : V, ((d : ℝ)⁻¹ * ∑ j : Fin d, x (H.neighbor u j) ^ 2) :=
        Finset.sum_le_sum fun u _ ↦ hpt u
    _ = (d : ℝ)⁻¹ * ∑ u : V, ∑ j : Fin d, x (H.neighbor u j) ^ 2 := (Finset.mul_sum ..).symm
    _ = ∑ v : V, x v ^ 2 := by rw [hrot]; field_simp [hd_pos.ne']

/-- When `0 < d`, `H.portWalkMatrix` has `Matrix.rmsOpNorm ≤ 1`. -/
theorem RegularPortGraph.rmsOpNorm_portWalkMatrix_le_one (hd : 0 < d) :
    Matrix.rmsOpNorm H.portWalkMatrix ≤ 1 :=
  rmsOpNorm_le_one_of_rms _ (H.rmsVecNorm_portWalkMatrix_mulVec_le hd)

end PortWalkOperators
end RegularPortGraphSection

/-! ### 2. Cayley Port Graphs -/

section CayleyPortGraphSection

variable {R : Type*} [Group R] {d : ℕ} (gen : Fin d → R) (invIdx : Fin d ≃ Fin d)
  (hinv : ∀ j, gen (invIdx j) = (gen j)⁻¹) (hinv_invol : ∀ j, invIdx (invIdx j) = j)

/-- Canonical `RegularPortGraph` on a group `R` from generators `gen : Fin d → R` and an
involutive inverse pairing `invIdx : Fin d ≃ Fin d` with `gen (invIdx j) = (gen j)⁻¹`. -/
def cayleyPortGraph : RegularPortGraph R d where
  neighbor v j := v * gen j
  portInv _ j := invIdx j
  involution_neighbor v j := by simp [mul_assoc, hinv]
  involution_port _ j := hinv_invol j

/-- Definitional expansion of `SimpleGraph.cayleyPortGraph`. -/
theorem cayleyPortGraph_def : cayleyPortGraph gen invIdx hinv hinv_invol =
    { neighbor := fun v j ↦ v * gen j, portInv := fun _ j ↦ invIdx j,
      involution_neighbor := fun v j ↦ by simp [mul_assoc, hinv],
      involution_port := fun _ j ↦ hinv_invol j } := by rfl

@[simp, grind =] theorem cayleyPortGraph_neighbor (v : R) (j : Fin d) :
    (cayleyPortGraph gen invIdx hinv hinv_invol).neighbor v j = v * gen j := by rfl

@[simp, grind =] theorem cayleyPortGraph_portInv (v : R) (j : Fin d) :
    (cayleyPortGraph gen invIdx hinv hinv_invol).portInv v j = invIdx j := by rfl

/-- Every Cayley port graph is locally invertible. -/
theorem isLocallyInvertible_cayleyPortGraph :
    (cayleyPortGraph gen invIdx hinv hinv_invol).IsLocallyInvertible := ⟨invIdx, fun _ _ ↦ rfl⟩

/-- For injective `gen` avoiding `1` (`0 < d`), `portWalkMatrix` of `cayleyPortGraph` equals
`SimpleGraph.normWalkMatrix` of `SimpleGraph.mulCayley (Set.range gen)`. -/
theorem portWalkMatrix_cayleyPortGraph_eq_normWalkMatrix [Fintype R] [DecidableEq R]
    (hginj : Function.Injective gen) (hne1 : ∀ j, gen j ≠ 1) (hd : 0 < d)
    [DecidableRel (SimpleGraph.mulCayley (Set.range gen)).Adj] :
    (cayleyPortGraph gen invIdx hinv hinv_invol).portWalkMatrix =
      (SimpleGraph.mulCayley (Set.range gen)).normWalkMatrix := by
  let G := SimpleGraph.mulCayley (Set.range gen)
  have hadj_iff (u v : R) : G.Adj u v ↔ u ≠ v ∧ ∃ j : Fin d, u * gen j = v := by
    rw [SimpleGraph.mulCayley_adj]
    refine and_congr_right fun _ ↦ ⟨?_, fun ⟨j, hj⟩ ↦ Or.inl ⟨j, by simp [← hj]⟩⟩
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨j, by simp [hj]⟩
    · exact ⟨invIdx j, by rw [hinv, show gen j = v⁻¹ * u from hj, _root_.mul_inv_rev,
        inv_inv, mul_inv_cancel_left]⟩
  have hdeg (u : R) : G.degree u = d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset u = Finset.univ.image (fun j : Fin d ↦ u * gen j) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, hadj_iff, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦
        ⟨fun huv ↦ hne1 j (by rw [← huv] at hj; simpa using hj), j, hj⟩⟩
    rw [hset, card_image_of_injective _ (fun _ _ h ↦ hginj (mul_left_cancel h)), card_univ,
      Fintype.card_fin]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext u v; rw [RegularPortGraph.portWalkMatrix_apply, SimpleGraph.normWalkMatrix_apply]
  change ((Finset.univ.filter fun j : Fin d ↦ u * gen j = v).card : ℝ) / (d : ℝ) =
    if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0
  by_cases hadj : G.Adj u v
  · obtain ⟨_, j₀, hj₀⟩ := (hadj_iff u v).mp hadj
    have hfilt : (Finset.univ.filter fun j : Fin d ↦ u * gen j = v) = {j₀} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ hginj (mul_left_cancel (h.trans hj₀.symm)), fun h ↦ h ▸ hj₀⟩
    rw [hfilt, card_singleton, Nat.cast_one, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h),
      hdeg u, one_div]
  · have hfilt : (Finset.univ.filter fun j : Fin d ↦ u * gen j = v) = ∅ := by
      rw [filter_eq_empty_iff]; intro j _ h
      exact hadj ((hadj_iff u v).mpr ⟨fun huv ↦ hne1 j (by rw [← huv] at h; simpa using h), j, h⟩)
    rw [hfilt, card_empty, Nat.cast_zero, zero_div, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]

end CayleyPortGraphSection

/-! ### 3. Inter-Cloud and Intra-Cloud Replacement Product Operators -/

section CloudOperators

section InterCloud
variable {V_G : Type*} {d₁ s : ℕ} (G : RegularPortGraph V_G d₁)

/-- The `i`-th inter-cloud rotation involution on `V_G × (Fin s → Fin d₁)` for `i : Fin s`. -/
def interCloudRot (i : Fin s) : V_G × (Fin s → Fin d₁) ≃ V_G × (Fin s → Fin d₁) where
  toFun p := (G.neighbor p.1 (p.2 i), Function.update p.2 i (G.portInv p.1 (p.2 i)))
  invFun p := (G.neighbor p.1 (p.2 i), Function.update p.2 i (G.portInv p.1 (p.2 i)))
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv _ := Prod.ext (by simp) (by simp)

/-- Definitional function characterization of `SimpleGraph.interCloudRot`. -/
theorem interCloudRot_def (i : Fin s) :
    (interCloudRot G i : V_G × (Fin s → Fin d₁) → V_G × (Fin s → Fin d₁)) =
      fun p ↦ (G.neighbor p.1 (p.2 i), Function.update p.2 i (G.portInv p.1 (p.2 i))) := by rfl

@[simp, grind =] theorem interCloudRot_apply (i : Fin s) (v : V_G) (h : Fin s → Fin d₁) :
    interCloudRot G i (v, h) = (G.neighbor v (h i), Function.update h i (G.portInv v (h i))) := by
  rfl

@[simp, grind =] theorem interCloudRot_fst (i : Fin s) (p : V_G × (Fin s → Fin d₁)) :
    (interCloudRot G i p).1 = G.neighbor p.1 (p.2 i) := by rfl

@[simp, grind =] theorem interCloudRot_snd (i : Fin s) (p : V_G × (Fin s → Fin d₁)) :
    (interCloudRot G i p).2 = Function.update p.2 i (G.portInv p.1 (p.2 i)) := by rfl

@[simp] theorem interCloudRot_symm (i : Fin s) :
    (interCloudRot G i).symm = interCloudRot G i := by rfl

@[simp] theorem interCloudRot_interCloudRot (i : Fin s) (p : V_G × (Fin s → Fin d₁)) :
    interCloudRot G i (interCloudRot G i p) = p := (interCloudRot G i).left_inv p

/-- When `G` is locally invertible, `(interCloudRot G i p).2` depends only on `p.2` via an
equivalence on `Fin s → Fin d₁`. -/
theorem interCloudRot_snd_of_isLocallyInvertible {G : RegularPortGraph V_G d₁}
    (hG : G.IsLocallyInvertible) (i : Fin s) :
    ∃ ψ : (Fin s → Fin d₁) ≃ (Fin s → Fin d₁),
      ∀ p : V_G × (Fin s → Fin d₁), (interCloudRot G i p).2 = ψ p.2 := by
  classical
  obtain ⟨φ, hφ⟩ := (RegularPortGraph.isLocallyInvertible_iff G).mp hG
  refine ⟨⟨fun h ↦ Function.update h i (φ (h i)),
    fun h ↦ Function.update h i (φ.symm (h i)), fun h ↦ by simp, fun h ↦ by simp⟩, fun p ↦ ?_⟩
  ext j; simp only [interCloudRot_snd, Equiv.coe_fn_mk]
  by_cases hj : j = i
  · subst hj; simp [hφ]
  · simp [hj]

/-- Permutation matrix on `V_G × (Fin s → Fin d₁)` induced by `interCloudRot G i`. -/
noncomputable def interCloudMatrix [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    Matrix (V_G × (Fin s → Fin d₁)) (V_G × (Fin s → Fin d₁)) ℝ :=
  Matrix.of fun p q ↦ if interCloudRot G i p = q then (1 : ℝ) else 0

/-- Definitional expansion of `SimpleGraph.interCloudMatrix`. -/
theorem interCloudMatrix_def [DecidableEq V_G] (s : ℕ) (i : Fin s) : interCloudMatrix G s i =
    Matrix.of fun p q ↦ if interCloudRot G i p = q then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem interCloudMatrix_apply [DecidableEq V_G] (s : ℕ) (i : Fin s)
    (p q : V_G × (Fin s → Fin d₁)) :
    interCloudMatrix G s i p q = if interCloudRot G i p = q then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem interCloudMatrix_mulVec_apply [Fintype V_G] [DecidableEq V_G] (s : ℕ)
    (i : Fin s) (x : V_G × (Fin s → Fin d₁) → ℝ) (p : V_G × (Fin s → Fin d₁)) :
    (interCloudMatrix G s i *ᵥ x) p = x (interCloudRot G i p) := by simp [Matrix.mulVec, dotProduct]

/-- `interCloudMatrix G s i` is an involution (`M * M = 1`). -/
theorem interCloudMatrix_mul_self [Fintype V_G] [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    interCloudMatrix G s i * interCloudMatrix G s i = 1 := by
  ext p q
  simp only [Matrix.mul_apply, interCloudMatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (interCloudRot G i p) (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

/-- `interCloudMatrix G s i` fixes the all-ones vector. -/
theorem interCloudMatrix_mulVec_one [Fintype V_G] [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    interCloudMatrix G s i *ᵥ (1 : V_G × (Fin s → Fin d₁) → ℝ) = 1 := by ext p; simp

/-- Every `SimpleGraph.interCloudMatrix` is symmetric. -/
theorem isSymm_interCloudMatrix [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    (interCloudMatrix G s i).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, interCloudMatrix_apply]
  have heq : (interCloudRot G i q = p) ↔ (interCloudRot G i p = q) :=
    ⟨fun h ↦ by rw [← h, interCloudRot_interCloudRot],
     fun h ↦ by rw [← h, interCloudRot_interCloudRot]⟩
  simp [heq]

/-- Every `SimpleGraph.interCloudMatrix` is self-adjoint under `Matrix.unifAdjoint`. -/
theorem unifAdjoint_interCloudMatrix [Fintype V_G] [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    Matrix.unifAdjoint (interCloudMatrix G s i) = interCloudMatrix G s i :=
  Matrix.unifAdjoint_eq_self_of_isSymm (isSymm_interCloudMatrix G s i)

/-- `interCloudMatrix G s i` preserves `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_interCloudMatrix_mulVec [Fintype V_G] [DecidableEq V_G] (s : ℕ) (i : Fin s)
    (x : V_G × (Fin s → Fin d₁) → ℝ) :
    Matrix.rmsVecNorm (interCloudMatrix G s i *ᵥ x) = Matrix.rmsVecNorm x := by
  rw [Matrix.rmsVecNorm_eq_sqrt_mean_sq, Matrix.rmsVecNorm_eq_sqrt_mean_sq]; congr 2
  simpa [interCloudMatrix_mulVec_apply] using
    (interCloudRot G i).sum_comp (fun q : V_G × (Fin s → Fin d₁) ↦ x q ^ 2)

/-- Every `SimpleGraph.interCloudMatrix` has `Matrix.rmsOpNorm ≤ 1`. -/
theorem rmsOpNorm_interCloudMatrix_le_one [Fintype V_G] [DecidableEq V_G] (s : ℕ) (i : Fin s) :
    Matrix.rmsOpNorm (interCloudMatrix G s i) ≤ 1 :=
  rmsOpNorm_le_one_of_rms _ fun x ↦ (rmsVecNorm_interCloudMatrix_mulVec G s i x).le

end InterCloud

section IntraCloud
variable (V_G : Type*) [DecidableEq V_G] {V_H : Type*} [DecidableEq V_H] {d₂ : ℕ}

/-- Intra-cloud random walk matrix `(1 : Matrix V_G V_G ℝ) ⊗ₖ H.portWalkMatrix`. -/
noncomputable def intraCloudWalkMatrix (H : RegularPortGraph V_H d₂) :
    Matrix (V_G × V_H) (V_G × V_H) ℝ := (1 : Matrix V_G V_G ℝ) ⊗ₖ H.portWalkMatrix

/-- Definitional expansion of `SimpleGraph.intraCloudWalkMatrix`. -/
theorem intraCloudWalkMatrix_def (H : RegularPortGraph V_H d₂) :
    intraCloudWalkMatrix V_G H = (1 : Matrix V_G V_G ℝ) ⊗ₖ H.portWalkMatrix := by rfl

@[simp, grind =] theorem intraCloudWalkMatrix_apply (H : RegularPortGraph V_H d₂)
    (p q : V_G × V_H) :
    intraCloudWalkMatrix V_G H p q = if p.1 = q.1 then H.portWalkMatrix p.2 q.2 else 0 := by
  rw [intraCloudWalkMatrix_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Every `SimpleGraph.intraCloudWalkMatrix` is symmetric. -/
theorem isSymm_intraCloudWalkMatrix (H : RegularPortGraph V_H d₂) :
    (intraCloudWalkMatrix V_G H).IsSymm := by
  ext p q; have hsym := (H.isSymm_portWalkMatrix.apply q.2 p.2).symm
  by_cases h : p.1 = q.1
  · simp only [Matrix.transpose_apply, intraCloudWalkMatrix_apply, h, ite_true, hsym]
  · simp only [Matrix.transpose_apply, intraCloudWalkMatrix_apply, h, Ne.symm h, ite_false]

section IntraCloudOperators
variable [Fintype V_G] [Fintype V_H] (H : RegularPortGraph V_H d₂)

/-- Action of `intraCloudWalkMatrix V_G H` on `x : V_G × V_H → ℝ` slice-wise. -/
theorem intraCloudWalkMatrix_mulVec_apply (x : V_G × V_H → ℝ) (p : V_G × V_H) :
    (intraCloudWalkMatrix V_G H *ᵥ x) p = (H.portWalkMatrix *ᵥ fun h ↦ x (p.1, h)) p.2 := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Explicit port-sum formula for `(intraCloudWalkMatrix V_G H *ᵥ x) p`. -/
theorem intraCloudWalkMatrix_mulVec_eq_sum (x : V_G × V_H → ℝ) (p : V_G × V_H) :
    (intraCloudWalkMatrix V_G H *ᵥ x) p = (d₂ : ℝ)⁻¹ * ∑ j : Fin d₂, x (p.1, H.neighbor p.2 j) :=
  (intraCloudWalkMatrix_mulVec_apply V_G H x p).trans (H.portWalkMatrix_mulVec_apply _ p.2)

/-- When `0 < d₂`, `intraCloudWalkMatrix V_G H` fixes the all-ones vector. -/
theorem intraCloudWalkMatrix_mulVec_one (hd₂ : 0 < d₂) :
    intraCloudWalkMatrix V_G H *ᵥ (1 : V_G × V_H → ℝ) = 1 := by
  ext p; rw [intraCloudWalkMatrix_mulVec_apply]
  exact congrFun (H.portWalkMatrix_mulVec_one hd₂) p.2

/-- Kronecker adjoint identity for `SimpleGraph.intraCloudWalkMatrix`. -/
theorem unifAdjoint_intraCloudWalkMatrix :
    Matrix.unifAdjoint (intraCloudWalkMatrix V_G H) =
      (1 : Matrix V_G V_G ℝ) ⊗ₖ Matrix.unifAdjoint H.portWalkMatrix := by
  rw [intraCloudWalkMatrix_def, Matrix.unifAdjoint_kronecker, Matrix.unifAdjoint_one]

/-- Every `SimpleGraph.intraCloudWalkMatrix` is self-adjoint under `Matrix.unifAdjoint`. -/
theorem unifAdjoint_intraCloudWalkMatrix_eq_self :
    Matrix.unifAdjoint (intraCloudWalkMatrix V_G H) = intraCloudWalkMatrix V_G H :=
  Matrix.unifAdjoint_eq_self_of_isSymm (isSymm_intraCloudWalkMatrix V_G H)

/-- When `0 < d₂`, `intraCloudWalkMatrix V_G H` is a contraction for `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_intraCloudWalkMatrix_mulVec_le (hd₂ : 0 < d₂) (x : V_G × V_H → ℝ) :
    Matrix.rmsVecNorm (intraCloudWalkMatrix V_G H *ᵥ x) ≤ Matrix.rmsVecNorm x := by
  rcases isEmpty_or_nonempty V_G with hG | hG; · simp
  rcases isEmpty_or_nonempty V_H with hH | hH; · simp
  have hvH_pos : (0 : ℝ) < Fintype.card V_H := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_pos : (0 : ℝ) < Fintype.card (V_G × V_H) := Nat.cast_pos.mpr Fintype.card_pos
  have hslice (v : V_G) :
      ∑ h : V_H, ((intraCloudWalkMatrix V_G H *ᵥ x) (v, h)) ^ 2 ≤ ∑ h : V_H, x (v, h) ^ 2 := by
    have hsq := sq_le_sq₀ (Matrix.rmsVecNorm_nonneg _) (Matrix.rmsVecNorm_nonneg _) |>.mpr
      (H.rmsVecNorm_portWalkMatrix_mulVec_le hd₂ (fun h ↦ x (v, h)))
    rw [Matrix.rmsVecNorm_sq, Matrix.rmsVecNorm_sq] at hsq
    simpa [intraCloudWalkMatrix_mulVec_apply] using (div_le_div_iff_of_pos_right hvH_pos).mp hsq
  rw [Matrix.rmsVecNorm_eq_sqrt_mean_sq, Matrix.rmsVecNorm_eq_sqrt_mean_sq]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hprod_pos.le)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; exact Finset.sum_le_sum fun v _ ↦ hslice v

/-- When `0 < d₂`, `intraCloudWalkMatrix V_G H` has `Matrix.rmsOpNorm ≤ 1`. -/
theorem rmsOpNorm_intraCloudWalkMatrix_le_one (hd₂ : 0 < d₂) :
    Matrix.rmsOpNorm (intraCloudWalkMatrix V_G H) ≤ 1 :=
  rmsOpNorm_le_one_of_rms _ (rmsVecNorm_intraCloudWalkMatrix_mulVec_le V_G H hd₂)

end IntraCloudOperators
end IntraCloud
end CloudOperators

/-! ### 4. Tweaked Step Matrix, Combinatorial Target, and Reversal -/

section TweakedStep
variable {V_G : Type*} {d₁ s d₂ : ℕ}

section TweakedMatrix
variable [Fintype V_G] [DecidableEq V_G] (G : RegularPortGraph V_G d₁)
  (H : RegularPortGraph (Fin s → Fin d₁) d₂) (hs : 0 < s)

/-- The `i`-th tweaked $s$-wide replacement-product transition matrix. -/
noncomputable def tweakedStepMatrix (i : ℕ) :
    Matrix (V_G × (Fin s → Fin d₁)) (V_G × (Fin s → Fin d₁)) ℝ :=
  intraCloudWalkMatrix V_G H * interCloudMatrix G s ⟨i % s, Nat.mod_lt i hs⟩ *
    intraCloudWalkMatrix V_G H

/-- Definitional expansion of `SimpleGraph.tweakedStepMatrix`. -/
theorem tweakedStepMatrix_def (i : ℕ) : tweakedStepMatrix G H hs i =
    intraCloudWalkMatrix V_G H * interCloudMatrix G s ⟨i % s, Nat.mod_lt i hs⟩ *
      intraCloudWalkMatrix V_G H := by rfl

/-- `SimpleGraph.tweakedStepMatrix` is `s`-periodic in the step index `i`. -/
theorem tweakedStepMatrix_periodic (i : ℕ) :
    tweakedStepMatrix G H hs (i + s) = tweakedStepMatrix G H hs i := by
  simp only [tweakedStepMatrix_def, Nat.add_mod_right]

/-- When `0 < d₂`, `tweakedStepMatrix G H hs i` fixes the all-ones vector. -/
theorem tweakedStepMatrix_mulVec_one (hd₂ : 0 < d₂) (i : ℕ) :
    tweakedStepMatrix G H hs i *ᵥ (1 : V_G × (Fin s → Fin d₁) → ℝ) = 1 := by
  rw [tweakedStepMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    intraCloudWalkMatrix_mulVec_one V_G H hd₂, interCloudMatrix_mulVec_one,
    intraCloudWalkMatrix_mulVec_one V_G H hd₂]

/-- Every `SimpleGraph.tweakedStepMatrix` is symmetric. -/
theorem isSymm_tweakedStepMatrix (i : ℕ) : (tweakedStepMatrix G H hs i).IsSymm := by
  rw [tweakedStepMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_intraCloudWalkMatrix V_G H).eq, (isSymm_interCloudMatrix G s _).eq, Matrix.mul_assoc]

/-- Every `SimpleGraph.tweakedStepMatrix` is self-adjoint under `Matrix.unifAdjoint`. -/
theorem unifAdjoint_tweakedStepMatrix (i : ℕ) :
    Matrix.unifAdjoint (tweakedStepMatrix G H hs i) = tweakedStepMatrix G H hs i :=
  Matrix.unifAdjoint_eq_self_of_isSymm (isSymm_tweakedStepMatrix G H hs i)

/-- When `0 < d₂`, `tweakedStepMatrix G H hs i` has `Matrix.rmsOpNorm ≤ 1`. -/
theorem rmsOpNorm_tweakedStepMatrix_le_one (hd₂ : 0 < d₂) (i : ℕ) :
    Matrix.rmsOpNorm (tweakedStepMatrix G H hs i) ≤ 1 := by
  rw [tweakedStepMatrix_def]
  have ha := rmsOpNorm_intraCloudWalkMatrix_le_one V_G H hd₂
  have hb := rmsOpNorm_interCloudMatrix_le_one G s ⟨i % s, Nat.mod_lt i hs⟩
  have h1 : Matrix.rmsOpNorm (intraCloudWalkMatrix V_G H *
      interCloudMatrix G s ⟨i % s, Nat.mod_lt i hs⟩) ≤ 1 := by
    refine (Matrix.rmsOpNorm_mul_le _ _).trans ?_
    calc Matrix.rmsOpNorm (intraCloudWalkMatrix V_G H) *
          Matrix.rmsOpNorm (interCloudMatrix G s ⟨i % s, Nat.mod_lt i hs⟩)
        ≤ 1 * 1 := mul_le_mul ha hb (Matrix.rmsOpNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine (Matrix.rmsOpNorm_mul_le _ _).trans ?_
  calc Matrix.rmsOpNorm (intraCloudWalkMatrix V_G H *
        interCloudMatrix G s ⟨i % s, Nat.mod_lt i hs⟩) *
        Matrix.rmsOpNorm (intraCloudWalkMatrix V_G H)
      ≤ 1 * 1 := mul_le_mul h1 ha (Matrix.rmsOpNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end TweakedMatrix

section TweakedComb
variable (G : RegularPortGraph V_G d₁) (H : RegularPortGraph (Fin s → Fin d₁) d₂) (hs : 0 < s)

/-- Combinatorial target of one tweaked step `step : Fin d₂ × Fin d₂` from `p` at time `i`. -/
def tweakedStepTarget (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    V_G × (Fin s → Fin d₁) :=
  let mid := interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (p.1, H.neighbor p.2 step.1)
  (mid.1, H.neighbor mid.2 step.2)

/-- Definitional expansion of `SimpleGraph.tweakedStepTarget`. -/
theorem tweakedStepTarget_def (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    tweakedStepTarget G H hs i p step =
      let mid := interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (p.1, H.neighbor p.2 step.1)
      (mid.1, H.neighbor mid.2 step.2) := by rfl

@[simp, grind =] theorem tweakedStepTarget_apply (i : ℕ) (v : V_G) (h : Fin s → Fin d₁)
    (j₁ j₂ : Fin d₂) : tweakedStepTarget G H hs i (v, h) (j₁, j₂) =
      let mid := interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (v, H.neighbor h j₁)
      (mid.1, H.neighbor mid.2 j₂) := by rfl

/-- Matched reverse step pair inverting `tweakedStepTarget G H hs i p step`. -/
def tweakedStepRev (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    Fin d₂ × Fin d₂ :=
  let h₂ := (interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (p.1, H.neighbor p.2 step.1)).2
  (H.portInv h₂ step.2, H.portInv p.2 step.1)

/-- Definitional expansion of `SimpleGraph.tweakedStepRev`. -/
theorem tweakedStepRev_def (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    tweakedStepRev G H hs i p step =
      let h₂ := (interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (p.1, H.neighbor p.2 step.1)).2
      (H.portInv h₂ step.2, H.portInv p.2 step.1) := by rfl

@[simp, grind =] theorem tweakedStepRev_apply (i : ℕ) (v : V_G) (h : Fin s → Fin d₁)
    (j₁ j₂ : Fin d₂) : tweakedStepRev G H hs i (v, h) (j₁, j₂) =
      let h₂ := (interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (v, H.neighbor h j₁)).2
      (H.portInv h₂ j₂, H.portInv h j₁) := by rfl

private lemma tweakedStep_mid_back (i : ℕ) (v : V_G) (h : Fin s → Fin d₁) (j₁ j₂ : Fin d₂) :
    let mid := interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩ (v, H.neighbor h j₁)
    interCloudRot G ⟨i % s, Nat.mod_lt i hs⟩
      (mid.1, H.neighbor (H.neighbor mid.2 j₂) (H.portInv mid.2 j₂)) =
      (v, H.neighbor h j₁) := by
  intro mid; rw [H.involution_neighbor, show (mid.1, mid.2) = mid from rfl,
    interCloudRot_interCloudRot]

/-- Applying `tweakedStepTarget` from the reversed state `(target, rev)` recovers `p`. -/
theorem tweakedStepTarget_rev (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    tweakedStepTarget G H hs i (tweakedStepTarget G H hs i p step)
      (tweakedStepRev G H hs i p step) = p := by
  rcases p with ⟨v, h⟩; rcases step with ⟨j₁, j₂⟩
  rw [tweakedStepTarget_def, tweakedStepRev_def]; simp only [tweakedStepTarget_apply]
  rw [tweakedStep_mid_back G H hs]; exact Prod.ext rfl (H.involution_neighbor h j₁)

/-- Applying `tweakedStepRev` from the reversed state `(target, rev)` recovers `step`. -/
theorem tweakedStepRev_rev (i : ℕ) (p : V_G × (Fin s → Fin d₁)) (step : Fin d₂ × Fin d₂) :
    tweakedStepRev G H hs i (tweakedStepTarget G H hs i p step)
      (tweakedStepRev G H hs i p step) = step := by
  rcases p with ⟨v, h⟩; rcases step with ⟨j₁, j₂⟩
  rw [tweakedStepTarget_def, tweakedStepRev_def]; simp only [tweakedStepRev_apply]
  rw [tweakedStep_mid_back G H hs]; exact Prod.ext (H.involution_port h j₁) (H.involution_port _ j₂)

/-- Involutive equivalence `(p, step) ↦ (tweakedStepTarget ..., tweakedStepRev ...)`. -/
def tweakedStepEquiv (i : ℕ) : (V_G × (Fin s → Fin d₁)) × (Fin d₂ × Fin d₂) ≃
    (V_G × (Fin s → Fin d₁)) × (Fin d₂ × Fin d₂) where
  toFun x := (tweakedStepTarget G H hs i x.1 x.2, tweakedStepRev G H hs i x.1 x.2)
  invFun x := (tweakedStepTarget G H hs i x.1 x.2, tweakedStepRev G H hs i x.1 x.2)
  left_inv x := Prod.ext (tweakedStepTarget_rev G H hs i x.1 x.2)
    (tweakedStepRev_rev G H hs i x.1 x.2)
  right_inv x := Prod.ext (tweakedStepTarget_rev G H hs i x.1 x.2)
    (tweakedStepRev_rev G H hs i x.1 x.2)

/-- Definitional function characterization of `SimpleGraph.tweakedStepEquiv`. -/
theorem tweakedStepEquiv_def (i : ℕ) :
    (tweakedStepEquiv G H hs i : (V_G × (Fin s → Fin d₁)) × (Fin d₂ × Fin d₂) →
      (V_G × (Fin s → Fin d₁)) × (Fin d₂ × Fin d₂)) =
      fun x ↦ (tweakedStepTarget G H hs i x.1 x.2, tweakedStepRev G H hs i x.1 x.2) := by rfl

@[simp, grind =] theorem tweakedStepEquiv_apply (i : ℕ) (p : V_G × (Fin s → Fin d₁))
    (step : Fin d₂ × Fin d₂) : tweakedStepEquiv G H hs i (p, step) =
      (tweakedStepTarget G H hs i p step, tweakedStepRev G H hs i p step) := by rfl

@[simp] theorem tweakedStepEquiv_symm (i : ℕ) :
    (tweakedStepEquiv G H hs i).symm = tweakedStepEquiv G H hs i := by rfl

/-- Vector action of `tweakedStepMatrix G H hs i` as uniform average over `Fin d₂ × Fin d₂`. -/
theorem tweakedStepMatrix_mulVec_eq_sum_target [Fintype V_G] [DecidableEq V_G] (hd₂ : 0 < d₂)
    (i : ℕ) (f : V_G × (Fin s → Fin d₁) → ℝ) (p : V_G × (Fin s → Fin d₁)) :
    (tweakedStepMatrix G H hs i *ᵥ f) p =
      ((d₂ : ℝ) ^ 2)⁻¹ * ∑ step : Fin d₂ × Fin d₂, f (tweakedStepTarget G H hs i p step) := by
  have hd₂_ne : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  rw [tweakedStepMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    intraCloudWalkMatrix_mulVec_eq_sum]
  simp only [interCloudMatrix_mulVec_apply, intraCloudWalkMatrix_mulVec_eq_sum,
    ← Finset.mul_sum, ← mul_assoc]
  rw [Fintype.sum_prod_type, show (d₂ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ = ((d₂ : ℝ) ^ 2)⁻¹ by
    field_simp [hd₂_ne]]; congr 1

/-- Entrywise representation of `tweakedStepMatrix G H hs i` by counting matching step pairs. -/
theorem tweakedStepMatrix_apply_eq_card_div [Fintype V_G] [DecidableEq V_G] (hd₂ : 0 < d₂)
    (i : ℕ) (p q : V_G × (Fin s → Fin d₁)) : tweakedStepMatrix G H hs i p q =
      ((Finset.univ.filter fun step : Fin d₂ × Fin d₂ ↦
        tweakedStepTarget G H hs i p step = q).card : ℝ) / ((d₂ : ℝ) ^ 2) := by
  let δ : V_G × (Fin s → Fin d₁) → ℝ := fun r ↦ if r = q then 1 else 0
  have hlhs : (tweakedStepMatrix G H hs i *ᵥ δ) p = tweakedStepMatrix G H hs i p q := by
    simp [Matrix.mulVec, dotProduct, δ]
  rw [← hlhs, tweakedStepMatrix_mulVec_eq_sum_target G H hs hd₂ i δ p, div_eq_inv_mul]
  congr 1; simp [δ, Finset.sum_boole]

end TweakedComb
end TweakedStep

/-! ### 5. Tweaked $s$-Wide Walks, Splitting Equivalences, and Moment Identities -/

section SWideWalkSection

/-- An `s`-wide tweaked replacement-product walk of length `len` on `V_G × (Fin s → Fin d₁)`. -/
@[ext]
structure SWideWalk (V_G : Type*) (s d₁ d₂ len : ℕ) where
  /-- Initial vertex `(v, h) ∈ V_G × (Fin s → Fin d₁)` of the walk. -/
  start : V_G × (Fin s → Fin d₁)
  /-- Sequence of `len` double-intra-cloud step pairs `(j₁, j₂) ∈ Fin d₂ × Fin d₂`. -/
  steps : Fin len → Fin d₂ × Fin d₂

section SWideWalkCore
variable {V_G : Type*} {s d₁ d₂ : ℕ}

/-- Equivalence identifying `SWideWalk V_G s d₁ d₂ len` with `(start, steps)`. -/
def sWideWalkEquivProd (V_G : Type*) (s d₁ d₂ len : ℕ) :
    SWideWalk V_G s d₁ d₂ len ≃ (V_G × (Fin s → Fin d₁)) × (Fin len → Fin d₂ × Fin d₂) where
  toFun w := (w.start, w.steps)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional characterization of `SimpleGraph.sWideWalkEquivProd`. -/
theorem sWideWalkEquivProd_def (V_G : Type*) (s d₁ d₂ len : ℕ) :
    (sWideWalkEquivProd V_G s d₁ d₂ len :
      SWideWalk V_G s d₁ d₂ len → (V_G × (Fin s → Fin d₁)) × (Fin len → Fin d₂ × Fin d₂)) =
      fun w ↦ (w.start, w.steps) := by rfl

@[simp, grind =] theorem sWideWalkEquivProd_apply (V_G : Type*) (s d₁ d₂ len : ℕ)
    (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkEquivProd V_G s d₁ d₂ len w = (w.start, w.steps) := by rfl

@[simp, grind =] theorem sWideWalkEquivProd_symm_apply (V_G : Type*) (s d₁ d₂ len : ℕ)
    (p : (V_G × (Fin s → Fin d₁)) × (Fin len → Fin d₂ × Fin d₂)) :
    (sWideWalkEquivProd V_G s d₁ d₂ len).symm p = ⟨p.1, p.2⟩ := by rfl

instance instDecidableEqSWideWalk [DecidableEq V_G] {len : ℕ} :
    DecidableEq (SWideWalk V_G s d₁ d₂ len) := (sWideWalkEquivProd V_G s d₁ d₂ len).decidableEq

instance instFintypeSWideWalk [Fintype V_G] {len : ℕ} :
    Fintype (SWideWalk V_G s d₁ d₂ len) :=
  Fintype.ofEquiv _ (sWideWalkEquivProd V_G s d₁ d₂ len).symm

/-- Cardinality of `SWideWalk V_G s d₁ d₂ len`: `|V_G| * d₁ ^ s * d₂ ^ (2 * len)`. -/
theorem card_sWideWalk (V_G : Type*) [Fintype V_G] (s d₁ d₂ len : ℕ) :
    Fintype.card (SWideWalk V_G s d₁ d₂ len) = Fintype.card V_G * d₁ ^ s * d₂ ^ (2 * len) := by
  rw [Fintype.card_congr (sWideWalkEquivProd V_G s d₁ d₂ len), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp [← sq, ← pow_mul]

/-- Starting vertex `w.start` of a walk `w : SWideWalk V_G s d₁ d₂ len`. -/
def sWideWalkStart {len : ℕ} (w : SWideWalk V_G s d₁ d₂ len) : V_G × (Fin s → Fin d₁) := w.start

/-- Definitional equality for `SimpleGraph.sWideWalkStart`. -/
theorem sWideWalkStart_def {len : ℕ} (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkStart w = w.start := by rfl

@[simp, grind =] theorem sWideWalkStart_apply {len : ℕ} (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkStart w = w.start := by rfl

/-- Left subwalk of length `len₁` obtained from a walk of length `len₁ + 1 + len₂`. -/
def sWideWalkSplitLeft {len₁ len₂ : ℕ} (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    SWideWalk V_G s d₁ d₂ len₁ where
  start := w.start
  steps t := w.steps ⟨t.val, by omega⟩

/-- Definitional characterization of `SimpleGraph.sWideWalkSplitLeft`. -/
theorem sWideWalkSplitLeft_def {len₁ len₂ : ℕ} (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    sWideWalkSplitLeft w = ⟨w.start, fun t ↦ w.steps ⟨t.val, by omega⟩⟩ := by rfl

@[simp] theorem sWideWalkSplitLeft_start {len₁ len₂ : ℕ}
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    (sWideWalkSplitLeft w).start = w.start := by rfl

@[simp] theorem sWideWalkSplitLeft_steps {len₁ len₂ : ℕ}
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) (t : Fin len₁) :
    (sWideWalkSplitLeft w).steps t = w.steps ⟨t.val, by omega⟩ := by rfl

section ConcatSection
variable {len₁ len₂ : ℕ} (w₁ : SWideWalk V_G s d₁ d₂ len₁) (bridge : Fin d₂ × Fin d₂)
  (steps₂ : Fin len₂ → Fin d₂ × Fin d₂)

/-- Concatenation of `w₁`, a bridge step `bridge`, and suffix steps `steps₂`. -/
def sWideWalkConcat : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂) where
  start := w₁.start
  steps t := if h₁ : t.val < len₁ then w₁.steps ⟨t.val, h₁⟩
    else if _ : t.val = len₁ then bridge else steps₂ ⟨t.val - (len₁ + 1), by omega⟩

/-- Definitional characterization of `SimpleGraph.sWideWalkConcat`. -/
theorem sWideWalkConcat_def : sWideWalkConcat w₁ bridge steps₂ = ⟨w₁.start, fun t ↦
    if h₁ : t.val < len₁ then w₁.steps ⟨t.val, h₁⟩
    else if _ : t.val = len₁ then bridge else steps₂ ⟨t.val - (len₁ + 1), by omega⟩⟩ := by rfl

@[simp] theorem sWideWalkConcat_start :
    (sWideWalkConcat w₁ bridge steps₂).start = w₁.start := by rfl

/-- Step evaluation of `SimpleGraph.sWideWalkConcat`. -/
theorem sWideWalkConcat_steps (t : Fin (len₁ + 1 + len₂)) :
    (sWideWalkConcat w₁ bridge steps₂).steps t = if h₁ : t.val < len₁ then w₁.steps ⟨t.val, h₁⟩
      else if _ : t.val = len₁ then bridge else steps₂ ⟨t.val - (len₁ + 1), by omega⟩ := by rfl

end ConcatSection

/-- Equivalence `(w₁, bridge, steps₂) ≃ SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)`. -/
def sWideWalkConcatEquiv (V_G : Type*) (s d₁ d₂ len₁ len₂ : ℕ) :
    SWideWalk V_G s d₁ d₂ len₁ × (Fin d₂ × Fin d₂) × (Fin len₂ → Fin d₂ × Fin d₂) ≃
      SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂) where
  toFun p := sWideWalkConcat p.1 p.2.1 p.2.2
  invFun w := (sWideWalkSplitLeft w, w.steps ⟨len₁, by omega⟩,
    fun t ↦ w.steps ⟨len₁ + 1 + t.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨w₁, bridge, steps₂⟩
    refine Prod.ext (SWideWalk.ext rfl (funext fun t ↦ ?_)) (Prod.ext ?_ (funext fun t ↦ ?_))
    · simp [sWideWalkSplitLeft_steps, sWideWalkConcat_steps, t.isLt]
    · simp [sWideWalkConcat_steps]
    · simp only [sWideWalkConcat_steps]; split_ifs <;> try omega
      exact congrArg steps₂ (Fin.ext (by dsimp; omega))
  right_inv w := by
    refine SWideWalk.ext rfl (funext fun t ↦ ?_)
    simp only [sWideWalkConcat_steps, sWideWalkSplitLeft_steps]; split_ifs with h₁ h₂
    · rfl
    · exact congrArg w.steps (Fin.ext h₂.symm)
    · exact congrArg w.steps (Fin.ext (by dsimp; omega))

/-- Definitional characterization of `SimpleGraph.sWideWalkConcatEquiv`. -/
theorem sWideWalkConcatEquiv_def (V_G : Type*) (s d₁ d₂ len₁ len₂ : ℕ) :
    (sWideWalkConcatEquiv V_G s d₁ d₂ len₁ len₂ :
      SWideWalk V_G s d₁ d₂ len₁ × (Fin d₂ × Fin d₂) × (Fin len₂ → Fin d₂ × Fin d₂) →
        SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) =
      fun p ↦ sWideWalkConcat p.1 p.2.1 p.2.2 := by rfl

@[simp, grind =] theorem sWideWalkConcatEquiv_apply (V_G : Type*) (s d₁ d₂ len₁ len₂ : ℕ)
    (w₁ : SWideWalk V_G s d₁ d₂ len₁) (bridge : Fin d₂ × Fin d₂)
    (steps₂ : Fin len₂ → Fin d₂ × Fin d₂) : sWideWalkConcatEquiv V_G s d₁ d₂ len₁ len₂
      (w₁, bridge, steps₂) = sWideWalkConcat w₁ bridge steps₂ := by rfl

@[simp, grind =] theorem sWideWalkConcatEquiv_symm_apply (V_G : Type*) (s d₁ d₂ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    (sWideWalkConcatEquiv V_G s d₁ d₂ len₁ len₂).symm w =
      (sWideWalkSplitLeft w, w.steps ⟨len₁, by omega⟩,
        fun t ↦ w.steps ⟨len₁ + 1 + t.val, by omega⟩) := by rfl

private def sWideWalkZeroEquiv (V_G : Type*) (s d₁ d₂ : ℕ) :
    SWideWalk V_G s d₁ d₂ 0 ≃ V_G × (Fin s → Fin d₁) where
  toFun w := w.start
  invFun p := ⟨p, Fin.elim0⟩
  left_inv _ := SWideWalk.ext rfl (funext fun t ↦ Fin.elim0 t)
  right_inv _ := rfl

private def sWideWalkSnocEquiv (V_G : Type*) (s d₁ d₂ m : ℕ) :
    SWideWalk V_G s d₁ d₂ (m + 1) ≃ SWideWalk V_G s d₁ d₂ m × (Fin d₂ × Fin d₂) where
  toFun w := (⟨w.start, fun i ↦ w.steps i.castSucc⟩, w.steps (Fin.last m))
  invFun p := ⟨p.1.start, Fin.snoc p.1.steps p.2⟩
  left_inv w := SWideWalk.ext rfl (funext fun i ↦ Fin.lastCases (by simp) (by simp) i)
  right_inv p := Prod.ext (SWideWalk.ext rfl (funext fun i ↦ by simp)) (by simp)

end SWideWalkCore

section SWideWalkTrajectory
variable {V_G : Type*} {d₁ s d₂ : ℕ} (G : RegularPortGraph V_G d₁)
  (H : RegularPortGraph (Fin s → Fin d₁) d₂) (hs : 0 < s)

private def sWideWalkSeqAux (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) :
    (t : ℕ) → t ≤ len → V_G × (Fin s → Fin d₁)
  | 0, _ => w.start
  | t + 1, ht => tweakedStepTarget G H hs (k₁ + t)
      (sWideWalkSeqAux k₁ len w t (Nat.le_of_lt ht)) (w.steps ⟨t, ht⟩)

/-- Sequence of vertices `Fin (len + 1) → V_G × (Fin s → Fin d₁)` visited by `w`. -/
def sWideWalkSeq (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) (t : Fin (len + 1)) :
    V_G × (Fin s → Fin d₁) := sWideWalkSeqAux G H hs k₁ len w t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Definitional characterization of `SimpleGraph.sWideWalkSeq`. -/
theorem sWideWalkSeq_def (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) (t : Fin (len + 1)) :
    sWideWalkSeq G H hs k₁ len w t = match t with
      | ⟨0, _⟩ => w.start
      | ⟨u + 1, hu⟩ => tweakedStepTarget G H hs (k₁ + u)
          (sWideWalkSeq G H hs k₁ len w ⟨u, Nat.lt_of_succ_lt hu⟩)
          (w.steps ⟨u, Nat.lt_succ_iff.mp hu⟩) := by rcases t with ⟨_ | u, hu⟩ <;> rfl

@[simp, grind =] theorem sWideWalkSeq_zero (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkSeq G H hs k₁ len w 0 = w.start := by rfl

@[simp] theorem sWideWalkSeq_succ (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) (t : ℕ)
    (ht : t < len) : sWideWalkSeq G H hs k₁ len w ⟨t + 1, by omega⟩ =
      tweakedStepTarget G H hs (k₁ + t) (sWideWalkSeq G H hs k₁ len w ⟨t, by omega⟩)
        (w.steps ⟨t, ht⟩) := by rfl

/-- Shifting the starting step index `k₁` by a period `s` leaves `sWideWalkSeq` unchanged. -/
theorem sWideWalkSeq_add_period (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkSeq G H hs (k₁ + s) len w = sWideWalkSeq G H hs k₁ len w := by
  funext ⟨t, ht⟩; induction t with
  | zero => rfl
  | succ t ih =>
    rw [sWideWalkSeq_succ G H hs (k₁ + s) len w t (by omega),
      sWideWalkSeq_succ G H hs k₁ len w t (by omega), ih (by omega)]
    simp only [tweakedStepTarget_def, show (k₁ + s + t) % s = (k₁ + t) % s by
      rw [add_right_comm, Nat.add_mod_right]]

private lemma sWideWalkSeq_shift_eq {len₁ len₂ : ℕ} (k₁ off : ℕ)
    (w₁ : SWideWalk V_G s d₁ d₂ len₁) (w₂ : SWideWalk V_G s d₁ d₂ len₂) (hoff : off + len₂ ≤ len₁)
    (hstart : w₂.start = sWideWalkSeq G H hs k₁ len₁ w₁ ⟨off, by omega⟩)
    (hsteps : ∀ j : Fin len₂, w₂.steps j = w₁.steps ⟨off + j.val, by omega⟩)
    (t : Fin (len₂ + 1)) :
    sWideWalkSeq G H hs (k₁ + off) len₂ w₂ t =
      sWideWalkSeq G H hs k₁ len₁ w₁ ⟨off + t.val, by omega⟩ := by
  rcases t with ⟨t, ht⟩; induction t with
  | zero => exact hstart
  | succ t ih =>
    have hfin : (⟨off + (t + 1), by omega⟩ : Fin (len₁ + 1)) = ⟨(off + t) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [sWideWalkSeq_succ G H hs (k₁ + off) len₂ w₂ t (by omega), ih (by omega), hfin,
      sWideWalkSeq_succ G H hs k₁ len₁ w₁ (off + t) (by omega), hsteps ⟨t, by omega⟩, add_assoc]

/-- Terminal vertex `sWideWalkSeq G H hs k₁ len w ⟨len, _⟩` of a walk `w`. -/
def sWideWalkEnd (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) : V_G × (Fin s → Fin d₁) :=
  sWideWalkSeq G H hs k₁ len w ⟨len, Nat.lt_succ_self len⟩

/-- Definitional expansion of `SimpleGraph.sWideWalkEnd`. -/
theorem sWideWalkEnd_def (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) :
    sWideWalkEnd G H hs k₁ len w =
      sWideWalkSeq G H hs k₁ len w ⟨len, Nat.lt_succ_self len⟩ := by rfl

@[simp] theorem sWideWalkEnd_zero (k₁ : ℕ) (w : SWideWalk V_G s d₁ d₂ 0) :
    sWideWalkEnd G H hs k₁ 0 w = w.start := by rfl

/-- Last-step recurrence for `SimpleGraph.sWideWalkEnd`. -/
theorem sWideWalkEnd_succ (k₁ m : ℕ) (w : SWideWalk V_G s d₁ d₂ (m + 1)) :
    sWideWalkEnd G H hs k₁ (m + 1) w = tweakedStepTarget G H hs (k₁ + m)
      (sWideWalkEnd G H hs k₁ m ⟨w.start, fun i ↦ w.steps i.castSucc⟩)
      (w.steps (Fin.last m)) := by
  have hp := sWideWalkSeq_shift_eq G H hs k₁ 0 w ⟨w.start, fun i ↦ w.steps i.castSucc⟩
    (by omega) rfl (fun j ↦ congrArg w.steps (Fin.ext (Nat.zero_add j.val).symm))
    ⟨m, Nat.lt_succ_self m⟩
  rw [sWideWalkEnd_def, sWideWalkSeq_succ G H hs k₁ (m + 1) w m (Nat.lt_succ_self m)]
  simp only [Nat.add_zero, Nat.zero_add] at hp
  rw [← hp]; rfl

/-- Sequence of outer vertices in `V_G` visited along a tweaked $s$-wide walk. -/
def sWideOuterCoords (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) (t : Fin (len + 1)) : V_G :=
  (sWideWalkSeq G H hs k₁ len w t).1

/-- Definitional expansion of `SimpleGraph.sWideOuterCoords`. -/
theorem sWideOuterCoords_def (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len) :
    sWideOuterCoords G H hs k₁ len w = fun t ↦ (sWideWalkSeq G H hs k₁ len w t).1 := by rfl

@[simp, grind =] theorem sWideOuterCoords_apply (k₁ len : ℕ) (w : SWideWalk V_G s d₁ d₂ len)
    (t : Fin (len + 1)) :
    sWideOuterCoords G H hs k₁ len w t = (sWideWalkSeq G H hs k₁ len w t).1 := by rfl

/-- Right subwalk of length `len₂` obtained from a walk of length `len₁ + 1 + len₂`. -/
def sWideWalkSplitRight (k₁ len₁ len₂ : ℕ) (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    SWideWalk V_G s d₁ d₂ len₂ where
  start := sWideWalkSeq G H hs k₁ (len₁ + 1 + len₂) w ⟨len₁ + 1, by omega⟩
  steps t := w.steps ⟨len₁ + 1 + t.val, by omega⟩

/-- Definitional characterization of `SimpleGraph.sWideWalkSplitRight`. -/
theorem sWideWalkSplitRight_def (k₁ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    sWideWalkSplitRight G H hs k₁ len₁ len₂ w =
      ⟨sWideWalkSeq G H hs k₁ (len₁ + 1 + len₂) w ⟨len₁ + 1, by omega⟩,
        fun t ↦ w.steps ⟨len₁ + 1 + t.val, by omega⟩⟩ := by rfl

@[simp] theorem sWideWalkSplitRight_start (k₁ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) :
    (sWideWalkSplitRight G H hs k₁ len₁ len₂ w).start =
      sWideWalkSeq G H hs k₁ (len₁ + 1 + len₂) w ⟨len₁ + 1, by omega⟩ := by rfl

@[simp] theorem sWideWalkSplitRight_steps (k₁ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) (t : Fin len₂) :
    (sWideWalkSplitRight G H hs k₁ len₁ len₂ w).steps t =
      w.steps ⟨len₁ + 1 + t.val, by omega⟩ := by rfl

/-- Vertex preservation along the left subwalk `sWideWalkSplitLeft w`. -/
theorem sWideWalkSeq_splitLeft (k₁ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) (t : Fin (len₁ + 1)) :
    sWideWalkSeq G H hs k₁ len₁ (sWideWalkSplitLeft w) t =
      sWideWalkSeq G H hs k₁ (len₁ + 1 + len₂) w ⟨t.val, by omega⟩ := by
  simpa using sWideWalkSeq_shift_eq G H hs k₁ 0 w (sWideWalkSplitLeft w)
    (by omega) rfl (fun j ↦ congrArg w.steps (Fin.ext (Nat.zero_add j.val).symm)) t

/-- Vertex preservation along the right subwalk `sWideWalkSplitRight G H hs k₁ len₁ len₂ w`. -/
theorem sWideWalkSeq_splitRight (k₁ len₁ len₂ : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (len₁ + 1 + len₂)) (t : Fin (len₂ + 1)) :
    sWideWalkSeq G H hs (k₁ + len₁ + 1) len₂ (sWideWalkSplitRight G H hs k₁ len₁ len₂ w) t =
      sWideWalkSeq G H hs k₁ (len₁ + 1 + len₂) w ⟨len₁ + 1 + t.val, by omega⟩ := by
  simpa [add_assoc] using sWideWalkSeq_shift_eq G H hs k₁ (len₁ + 1) w
    (sWideWalkSplitRight G H hs k₁ len₁ len₂ w) (by omega) rfl (fun _ ↦ rfl) t

private def sWideWalkBackFrom (k₁ m : ℕ) (revPrefix : Fin m → Fin d₂ × Fin d₂)
    (vM : V_G × (Fin s → Fin d₁)) : ℕ → V_G × (Fin s → Fin d₁)
  | 0 => vM
  | d + 1 => if h : m - (d + 1) < m then tweakedStepTarget G H hs (k₁ + (m - (d + 1)))
      (sWideWalkBackFrom k₁ m revPrefix vM d) (revPrefix ⟨m - (d + 1), h⟩) else vM

private lemma sWideWalkBackFrom_step (k₁ m : ℕ) (revPrefix : Fin m → Fin d₂ × Fin d₂)
    (vM : V_G × (Fin s → Fin d₁)) (t : ℕ) (ht : t < m) :
    sWideWalkBackFrom G H hs k₁ m revPrefix vM (m - t) = tweakedStepTarget G H hs (k₁ + t)
      (sWideWalkBackFrom G H hs k₁ m revPrefix vM (m - (t + 1))) (revPrefix ⟨t, ht⟩) := by
  rw [show m - t = (m - (t + 1)) + 1 by omega, sWideWalkBackFrom]; split_ifs with h
  · simp only [show m - (m - (t + 1) + 1) = t by omega]
  · exfalso; omega

private def sWideWalkUnshift (k₁ m len : ℕ) (revPrefix : Fin m → Fin d₂ × Fin d₂)
    (w₂ : SWideWalk V_G s d₁ d₂ len) : SWideWalk V_G s d₁ d₂ (m + len) where
  start := sWideWalkBackFrom G H hs k₁ m revPrefix w₂.start m
  steps t := if h : t.val < m then tweakedStepRev G H hs (k₁ + t.val)
      (sWideWalkBackFrom G H hs k₁ m revPrefix w₂.start (m - (t.val + 1))) (revPrefix ⟨t.val, h⟩)
    else w₂.steps ⟨t.val - m, by omega⟩

private lemma sWideWalkSeq_unshift_le (k₁ m len : ℕ) (revPrefix : Fin m → Fin d₂ × Fin d₂)
    (w₂ : SWideWalk V_G s d₁ d₂ len) (t : ℕ) (ht : t ≤ m) :
    sWideWalkSeq G H hs k₁ (m + len) (sWideWalkUnshift G H hs k₁ m len revPrefix w₂)
      ⟨t, by omega⟩ = sWideWalkBackFrom G H hs k₁ m revPrefix w₂.start (m - t) := by
  induction t with
  | zero => simp [sWideWalkUnshift]
  | succ t ih =>
    have htm : t < m := by omega
    rw [sWideWalkSeq_succ G H hs k₁ (m + len) _ t (by omega), ih (Nat.le_of_lt htm)]
    dsimp only [sWideWalkUnshift]; split_ifs
    rw [sWideWalkBackFrom_step G H hs k₁ m revPrefix w₂.start t htm, tweakedStepTarget_rev]

private lemma sWideWalkBackFrom_of_walk (k₁ m len : ℕ) (w : SWideWalk V_G s d₁ d₂ (m + len))
    (d : ℕ) (hd : d ≤ m) :
    sWideWalkBackFrom G H hs k₁ m
      (fun j : Fin m ↦ tweakedStepRev G H hs (k₁ + j.val)
        (sWideWalkSeq G H hs k₁ (m + len) w ⟨j.val, by omega⟩) (w.steps ⟨j.val, by omega⟩))
      (sWideWalkSeq G H hs k₁ (m + len) w ⟨m, by omega⟩) d =
      sWideWalkSeq G H hs k₁ (m + len) w ⟨m - d, by omega⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : m - (d + 1) < m := by omega
    rw [sWideWalkBackFrom]; split_ifs
    rw [ih (Nat.le_of_lt hd), show (⟨m - d, by omega⟩ : Fin (m + len + 1)) =
      ⟨(m - (d + 1)) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      sWideWalkSeq_succ G H hs k₁ (m + len) w (m - (d + 1)) (by omega), tweakedStepTarget_rev]

/-- Shift equivalence decomposing a walk of length `m + len` into the reversed `m`-step prefix
and the `len`-step right subwalk starting at vertex `m`. -/
def sWideWalkShiftEquiv (k₁ m len : ℕ) :
    SWideWalk V_G s d₁ d₂ (m + len) ≃ (Fin m → Fin d₂ × Fin d₂) × SWideWalk V_G s d₁ d₂ len where
  toFun w := (fun t : Fin m ↦ tweakedStepRev G H hs (k₁ + t.val)
      (sWideWalkSeq G H hs k₁ (m + len) w ⟨t.val, by omega⟩) (w.steps ⟨t.val, by omega⟩),
     ⟨sWideWalkSeq G H hs k₁ (m + len) w ⟨m, by omega⟩, fun t ↦ w.steps ⟨m + t.val, by omega⟩⟩)
  invFun p := sWideWalkUnshift G H hs k₁ m len p.1 p.2
  left_inv w := by
    refine SWideWalk.ext (by dsimp [sWideWalkUnshift]; simpa [Nat.sub_self] using
      sWideWalkBackFrom_of_walk G H hs k₁ m len w m le_rfl) (funext fun t ↦ ?_)
    dsimp only [sWideWalkUnshift]; split_ifs with h
    · rw [sWideWalkBackFrom_of_walk G H hs k₁ m len w (m - (t.val + 1)) (by omega),
        show (⟨m - (m - (t.val + 1)), by omega⟩ : Fin (m + len + 1)) =
          ⟨t.val + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        sWideWalkSeq_succ G H hs k₁ (m + len) w t.val (by omega), tweakedStepRev_rev]
    · exact congrArg w.steps (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨revPrefix, w₂⟩
    refine Prod.ext (funext fun t ↦ ?_) (SWideWalk.ext ?_ (funext fun t ↦ ?_))
    · dsimp only
      rw [sWideWalkSeq_unshift_le G H hs k₁ m len revPrefix w₂ t.val (Nat.le_of_lt t.isLt)]
      dsimp only [sWideWalkUnshift]; split_ifs with h
      · rw [sWideWalkBackFrom_step G H hs k₁ m revPrefix w₂.start t.val t.isLt,
          tweakedStepRev_rev]
      · exact absurd t.isLt h
    · dsimp only
      rw [sWideWalkSeq_unshift_le G H hs k₁ m len revPrefix w₂ m le_rfl, Nat.sub_self]; rfl
    · dsimp only [sWideWalkUnshift]; split_ifs with h
      · omega
      · exact congrArg w₂.steps (Fin.ext (by dsimp; omega))

/-- Definitional characterization of `SimpleGraph.sWideWalkShiftEquiv`. -/
theorem sWideWalkShiftEquiv_def (k₁ m len : ℕ) (w : SWideWalk V_G s d₁ d₂ (m + len)) :
    sWideWalkShiftEquiv G H hs k₁ m len w = (fun t : Fin m ↦ tweakedStepRev G H hs (k₁ + t.val)
        (sWideWalkSeq G H hs k₁ (m + len) w ⟨t.val, by omega⟩) (w.steps ⟨t.val, by omega⟩),
       ⟨sWideWalkSeq G H hs k₁ (m + len) w ⟨m, by omega⟩,
         fun t ↦ w.steps ⟨m + t.val, by omega⟩⟩) := by rfl

@[simp, grind =] theorem sWideWalkShiftEquiv_snd (k₁ m len : ℕ)
    (w : SWideWalk V_G s d₁ d₂ (m + len)) : (sWideWalkShiftEquiv G H hs k₁ m len w).2 =
      ⟨sWideWalkSeq G H hs k₁ (m + len) w ⟨m, by omega⟩,
        fun t ↦ w.steps ⟨m + t.val, by omega⟩⟩ := by rfl

/-- Vertex preservation along `(sWideWalkShiftEquiv G H hs k₁ m len w).2`. -/
theorem sWideWalkSeq_shiftEquiv_snd (k₁ m len : ℕ) (w : SWideWalk V_G s d₁ d₂ (m + len))
    (t : Fin (len + 1)) :
    sWideWalkSeq G H hs (k₁ + m) len (sWideWalkShiftEquiv G H hs k₁ m len w).2 t =
      sWideWalkSeq G H hs k₁ (m + len) w ⟨m + t.val, by omega⟩ :=
  sWideWalkSeq_shift_eq G H hs k₁ m w _ (by omega) rfl (fun _ ↦ rfl) t

/-- Base-case (`len = 0`) walk expectation identity. -/
theorem uniformExpect_prod_sWideWalkSeq_zero [Fintype V_G] (k₁ : ℕ)
    (f : Fin 1 → V_G × (Fin s → Fin d₁) → ℝ) :
    ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ 0 ↦ ∏ t : Fin 1, f t (sWideWalkSeq G H hs k₁ 0 w t)) =
      ProductFourier.uniformExpect (f 0) := by
  let e := sWideWalkZeroEquiv V_G s d₁ d₂
  have hfn : (fun w : SWideWalk V_G s d₁ d₂ 0 ↦ ∏ t : Fin 1, f t (sWideWalkSeq G H hs k₁ 0 w t)) =
      f 0 ∘ e := by funext w; simp [e, sWideWalkZeroEquiv]
  rw [hfn, ProductFourier.uniformExpect_equiv e (f 0)]

/-- Inductive one-step reduction for weighted walk expectations over `SWideWalk`. -/
theorem uniformExpect_prod_sWideWalkSeq_mul_succ [Fintype V_G] [DecidableEq V_G] (k₁ m : ℕ)
    (f : Fin (m + 2) → V_G × (Fin s → Fin d₁) → ℝ) (g : V_G × (Fin s → Fin d₁) → ℝ) :
    ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ (m + 1) ↦
          (∏ t : Fin (m + 2), f t (sWideWalkSeq G H hs k₁ (m + 1) w t)) *
            g (sWideWalkEnd G H hs k₁ (m + 1) w)) =
      ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ m ↦
          (∏ t : Fin (m + 1), f t.castSucc (sWideWalkSeq G H hs k₁ m w t)) *
            (tweakedStepMatrix G H hs (k₁ + m) *ᵥ
              (fun p ↦ f (Fin.last (m + 1)) p * g p)) (sWideWalkEnd G H hs k₁ m w)) := by
  by_cases hd₂ : d₂ = 0
  · subst hd₂; have : IsEmpty (SWideWalk V_G s d₁ 0 (m + 1)) := ⟨fun w ↦ Fin.elim0 (w.steps 0).1⟩
    have hmat0 : tweakedStepMatrix G H hs (k₁ + m) = 0 := by
      ext p q; simp [tweakedStepMatrix_def, intraCloudWalkMatrix_apply,
        RegularPortGraph.portWalkMatrix_apply, Matrix.mul_apply]
    rw [ProductFourier.uniformExpect_def, ProductFourier.uniformExpect_def, Fintype.card_eq_zero,
      hmat0]; simp
  have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero hd₂
  let e := sWideWalkSnocEquiv V_G s d₁ d₂ m
  have hprefix (w' : SWideWalk V_G s d₁ d₂ m) (step : Fin d₂ × Fin d₂) (t : Fin (m + 1)) :
      sWideWalkSeq G H hs k₁ (m + 1) (e.symm (w', step)) t.castSucc =
        sWideWalkSeq G H hs k₁ m w' t := by
    have h := sWideWalkSeq_shift_eq G H hs k₁ 0 (e.symm (w', step)) w' (by omega) rfl
      (fun j ↦ by
        dsimp only [e, sWideWalkSnocEquiv, Equiv.coe_fn_symm_mk]
        have hj : (⟨0 + j.val, by omega⟩ : Fin (m + 1)) = j.castSucc :=
          Fin.ext (Nat.zero_add j.val)
        rw [hj]
        simp) t
    have ht : (⟨0 + t.val, by omega⟩ : Fin (m + 2)) = t.castSucc :=
      Fin.ext (Nat.zero_add t.val)
    rw [Nat.add_zero, ht] at h
    exact h.symm
  have hend (w' : SWideWalk V_G s d₁ d₂ m) (step : Fin d₂ × Fin d₂) :
      sWideWalkEnd G H hs k₁ (m + 1) (e.symm (w', step)) =
        tweakedStepTarget G H hs (k₁ + m) (sWideWalkEnd G H hs k₁ m w') step := by
    rw [sWideWalkEnd_succ]; congr 1
    · exact congrArg (sWideWalkEnd G H hs k₁ m) (SWideWalk.ext rfl (funext fun i ↦ by simp [e,
        sWideWalkSnocEquiv]))
    · simp [e, sWideWalkSnocEquiv]
  have hinner (w' : SWideWalk V_G s d₁ d₂ m) :
      ∑ step : Fin d₂ × Fin d₂,
        (∏ t : Fin (m + 2), f t (sWideWalkSeq G H hs k₁ (m + 1) (e.symm (w', step)) t)) *
          g (sWideWalkEnd G H hs k₁ (m + 1) (e.symm (w', step))) =
      (∏ t : Fin (m + 1), f t.castSucc (sWideWalkSeq G H hs k₁ m w' t)) *
        ∑ step : Fin d₂ × Fin d₂, (fun p ↦ f (Fin.last (m + 1)) p * g p)
          (tweakedStepTarget G H hs (k₁ + m) (sWideWalkEnd G H hs k₁ m w') step) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun step _ ↦ ?_
    rw [Fin.prod_univ_castSucc, ← show sWideWalkEnd G H hs k₁ (m + 1) (e.symm (w', step)) =
      sWideWalkSeq G H hs k₁ (m + 1) (e.symm (w', step)) (Fin.last (m + 1)) from rfl,
      hend w' step, Finset.prod_congr rfl fun t _ ↦ by rw [hprefix w' step t]]; ring
  rw [← ProductFourier.uniformExpect_equiv e.symm, ProductFourier.uniformExpect_def]
  simp only [Function.comp_apply]; rw [Fintype.sum_prod_type]; simp_rw [hinner]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_mul, Nat.cast_pow,
    div_eq_inv_mul, mul_inv, mul_assoc, ProductFourier.uniformExpect_def, div_eq_inv_mul]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [tweakedStepMatrix_mulVec_eq_sum_target G H hs hd₂_pos (k₁ + m)]; ring

private lemma uniformExpect_prod_sWideWalkSeq_mul_stepProd [Fintype V_G] [DecidableEq V_G]
    (k₁ len : ℕ) (f : ℕ → V_G × (Fin s → Fin d₁) → ℝ) (g : V_G × (Fin s → Fin d₁) → ℝ) :
    ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ len ↦
          (∏ t : Fin (len + 1), f t.val (sWideWalkSeq G H hs k₁ len w t)) *
            g (sWideWalkEnd G H hs k₁ len w)) =
      ProductFourier.uniformInner g (Matrix.stepProd (fun t ↦ match t with
        | 0 => Matrix.diagonal (f 0)
        | t + 1 => Matrix.diagonal (f (t + 1)) * tweakedStepMatrix G H hs (k₁ + t))
        0 len *ᵥ 1) := by
  let B : ℕ → Matrix (V_G × (Fin s → Fin d₁)) (V_G × (Fin s → Fin d₁)) ℝ := fun t ↦
    match t with
    | 0 => Matrix.diagonal (f 0)
    | t + 1 => Matrix.diagonal (f (t + 1)) * tweakedStepMatrix G H hs (k₁ + t)
  induction len generalizing g with
  | zero =>
    let e := sWideWalkZeroEquiv V_G s d₁ d₂
    have hfn : (fun w : SWideWalk V_G s d₁ d₂ 0 ↦
        (∏ t : Fin 1, f t.val (sWideWalkSeq G H hs k₁ 0 w t)) *
          g (sWideWalkEnd G H hs k₁ 0 w)) = (fun p ↦ g p * (B 0 *ᵥ 1) p) ∘ e := by
      funext w; simp [B, e, sWideWalkZeroEquiv, Matrix.mulVec_diagonal, mul_comm]
    rw [hfn, ProductFourier.uniformExpect_equiv e _, ProductFourier.uniformInner_def]; simp [B]
  | succ m ih =>
    rw [uniformExpect_prod_sWideWalkSeq_mul_succ G H hs k₁ m (fun t ↦ f t.val) g]
    have hcongr : (fun w : SWideWalk V_G s d₁ d₂ m ↦
        (∏ t : Fin (m + 1), f t.castSucc.val (sWideWalkSeq G H hs k₁ m w t)) *
          (tweakedStepMatrix G H hs (k₁ + m) *ᵥ
            (fun p ↦ f (Fin.last (m + 1)).val p * g p)) (sWideWalkEnd G H hs k₁ m w)) =
        fun w : SWideWalk V_G s d₁ d₂ m ↦
          (∏ t : Fin (m + 1), f t.val (sWideWalkSeq G H hs k₁ m w t)) *
            (tweakedStepMatrix G H hs (k₁ + m) *ᵥ
              (Matrix.diagonal (f (m + 1)) *ᵥ g)) (sWideWalkEnd G H hs k₁ m w) := by
      funext w; congr 2; ext p; simp [Matrix.mulVec_diagonal]
    rw [hcongr, ih (tweakedStepMatrix G H hs (k₁ + m) *ᵥ (Matrix.diagonal (f (m + 1)) *ᵥ g)),
      Matrix.stepProd_succ_right B (Nat.zero_le (m + 1)), ← Matrix.mulVec_mulVec,
      Matrix.uniformInner_mulVec_eq_unifAdjoint, unifAdjoint_tweakedStepMatrix,
      Matrix.uniformInner_mulVec_eq_unifAdjoint,
      Matrix.unifAdjoint_eq_self_of_isSymm (Matrix.isSymm_diagonal _), ← Matrix.mulVec_mulVec]

/-- Exact walk-counting identity tying `uniformExpect` of a vertex-weight product over `SWideWalk`
to an iterated `Matrix.stepProd` pairing under `ProductFourier.uniformInner`. -/
theorem uniformExpect_prod_sWideWalkSeq_eq_uniformInner_stepProd [Fintype V_G] [DecidableEq V_G]
    (k₁ len : ℕ) (f : Fin (len + 1) → V_G × (Fin s → Fin d₁) → ℝ) :
    ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ len ↦
          ∏ t : Fin (len + 1), f t (sWideWalkSeq G H hs k₁ len w t)) =
      ProductFourier.uniformInner (1 : V_G × (Fin s → Fin d₁) → ℝ) (Matrix.stepProd
        (fun t ↦ match t with
          | 0 => Matrix.diagonal (f 0)
          | t + 1 => if h : t + 1 ≤ len then Matrix.diagonal (f ⟨t + 1, Nat.lt_succ_iff.mpr h⟩) *
              tweakedStepMatrix G H hs (k₁ + t) else 1) 0 len *ᵥ 1) := by
  let fNat : ℕ → V_G × (Fin s → Fin d₁) → ℝ := fun t ↦
    if h : t ≤ len then f ⟨t, Nat.lt_succ_iff.mpr h⟩ else 0
  have h1 : (fun w : SWideWalk V_G s d₁ d₂ len ↦
      ∏ t : Fin (len + 1), f t (sWideWalkSeq G H hs k₁ len w t)) =
      fun w : SWideWalk V_G s d₁ d₂ len ↦
        (∏ t : Fin (len + 1), fNat t.val (sWideWalkSeq G H hs k₁ len w t)) *
          (1 : V_G × (Fin s → Fin d₁) → ℝ) (sWideWalkEnd G H hs k₁ len w) := by
    funext w; rw [Pi.one_apply, mul_one]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [fNat, Nat.lt_succ_iff.mp t.isLt]
  rw [h1, uniformExpect_prod_sWideWalkSeq_mul_stepProd G H hs k₁ len fNat 1]; congr 2
  refine Matrix.stepProd_congr fun t _ ht ↦ ?_
  cases t with | zero => simp [fNat] | succ t => simp [fNat, ht]

/-- Endpoint correlation identity for positive-length walks (`m + 1`) via `Matrix.stepProd`. -/
theorem uniformExpect_sWideWalkStart_mul_sWideWalkEnd_succ [Fintype V_G] [DecidableEq V_G]
    (k₁ m : ℕ) (f₀ f₁ : V_G × (Fin s → Fin d₁) → ℝ) :
    ProductFourier.uniformExpect
        (fun w : SWideWalk V_G s d₁ d₂ (m + 1) ↦
          f₀ (sWideWalkStart w) * f₁ (sWideWalkEnd G H hs k₁ (m + 1) w)) =
      ProductFourier.uniformInner f₁
        (Matrix.stepProd (fun i ↦ tweakedStepMatrix G H hs i) k₁ (k₁ + m) *ᵥ f₀) := by
  let fNat : ℕ → V_G × (Fin s → Fin d₁) → ℝ := fun t ↦ if t = 0 then f₀ else 1
  have hlhs : (fun w : SWideWalk V_G s d₁ d₂ (m + 1) ↦
      f₀ (sWideWalkStart w) * f₁ (sWideWalkEnd G H hs k₁ (m + 1) w)) =
      fun w : SWideWalk V_G s d₁ d₂ (m + 1) ↦
        (∏ t : Fin (m + 2), fNat t.val (sWideWalkSeq G H hs k₁ (m + 1) w t)) *
          f₁ (sWideWalkEnd G H hs k₁ (m + 1) w) := by
    funext w; rw [Fin.prod_univ_succ]
    simp [fNat, Finset.prod_eq_one, sWideWalkStart_apply, sWideWalkSeq_zero]
  rw [hlhs, uniformExpect_prod_sWideWalkSeq_mul_stepProd G H hs k₁ (m + 1) fNat f₁]
  let B : ℕ → Matrix (V_G × (Fin s → Fin d₁)) (V_G × (Fin s → Fin d₁)) ℝ := fun t ↦
    match t with
    | 0 => Matrix.diagonal (fNat 0)
    | t + 1 => Matrix.diagonal (fNat (t + 1)) * tweakedStepMatrix G H hs (k₁ + t)
  change ProductFourier.uniformInner f₁ (Matrix.stepProd B 0 (m + 1) *ᵥ 1) = _
  rw [Matrix.stepProd_succ_left B (Nat.zero_le (m + 1)), ← Matrix.mulVec_mulVec]
  have hB0 : B 0 *ᵥ 1 = f₀ := by ext p; simp [B, fNat, Matrix.mulVec_diagonal]
  have hstep : Matrix.stepProd B 1 (m + 1) =
      Matrix.stepProd (fun i ↦ tweakedStepMatrix G H hs i) k₁ (k₁ + m) := by
    rw [← Nat.zero_add 1, ← Matrix.stepProd_shift B 1 0 m]
    have hcongr : Matrix.stepProd (fun i ↦ B (i + 1)) 0 m =
        Matrix.stepProd (fun i ↦ tweakedStepMatrix G H hs (k₁ + i)) 0 m :=
      Matrix.stepProd_congr fun i _ _ ↦ by simp [B, fNat]
    rw [hcongr]
    simpa only [add_comm _ k₁, Nat.zero_add, Nat.add_zero] using
      Matrix.stepProd_shift (fun i ↦ tweakedStepMatrix G H hs i) k₁ 0 m
  rw [hB0, hstep]

end SWideWalkTrajectory
end SWideWalkSection

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def finTwoCompletePortGraph : RegularPortGraph (Fin 2) 1 where
  neighbor v _ := v + 1
  portInv _ j := j
  involution_neighbor v _ := by fin_cases v <;> decide
  involution_port _ j := by fin_cases j; decide

private def finOneFuncPortGraph : RegularPortGraph (Fin 1 → Fin 1) 1 where
  neighbor h _ := h
  portInv _ j := j
  involution_neighbor _ _ := rfl
  involution_port _ _ := rfl

private def finThreeNonLocInvPortGraph : RegularPortGraph (Fin 3) 2 where
  neighbor v j := match v, j with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 1 | 2, 1 => 0
  portInv v j := match v, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0 | 2, 0 => 1 | 2, 1 => 1
  involution_neighbor v j := by fin_cases v <;> fin_cases j <;> decide
  involution_port v j := by fin_cases v <;> fin_cases j <;> decide

/-- Non-vacuity witness on `K₂` (`Fin 2`, degree `1`) and `Fin 1 → Fin 1` (`s = 1`, `d₂ = 1`). -/
theorem exists_regularPortGraph_isLocallyInvertible_fin_two :
    ∃ (G : RegularPortGraph (Fin 2) 1) (H : RegularPortGraph (Fin 1 → Fin 1) 1)
      (w : SWideWalk (Fin 2) 1 1 1 2),
      G.IsLocallyInvertible ∧ G.portWalkMatrix = (⊤ : SimpleGraph (Fin 2)).normWalkMatrix ∧
        interCloudMatrix G 1 0 * interCloudMatrix G 1 0 = 1 ∧
        sWideWalkSeq G H (by decide) 0 2 w 0 = (0, fun _ ↦ 0) ∧
        sWideWalkSeq G H (by decide) 0 2 w 1 = (1, fun _ ↦ 0) ∧
        sWideWalkSeq G H (by decide) 0 2 w 2 = (0, fun _ ↦ 0) := by
  let w : SWideWalk (Fin 2) 1 1 1 2 := ⟨(0, fun _ ↦ 0), fun _ ↦ (0, 0)⟩
  refine ⟨finTwoCompletePortGraph, finOneFuncPortGraph, w, ⟨Equiv.refl _, fun _ _ ↦ rfl⟩,
    ?_, interCloudMatrix_mul_self _ 1 0, rfl, ?_, ?_⟩
  · ext u v; fin_cases u <;> fin_cases v <;>
      simp [finTwoCompletePortGraph, RegularPortGraph.portWalkMatrix_apply,
        SimpleGraph.normWalkMatrix_apply]
  · change sWideWalkSeq finTwoCompletePortGraph finOneFuncPortGraph (by decide) 0 2 w
      ⟨0 + 1, by decide⟩ = _
    rw [sWideWalkSeq_succ _ _ (by decide) 0 2 w 0 (by decide)]
    ext <;> simp [w, finTwoCompletePortGraph, finOneFuncPortGraph, Fin.eq_zero]
  · change sWideWalkSeq finTwoCompletePortGraph finOneFuncPortGraph (by decide) 0 2 w
      ⟨1 + 1, by decide⟩ = _
    rw [sWideWalkSeq_succ _ _ (by decide) 0 2 w 1 (by decide),
      show (⟨0 + 1, by omega⟩ : Fin 3) = ⟨0 + 1, by decide⟩ from rfl,
      sWideWalkSeq_succ _ _ (by decide) 0 2 w 0 (by decide)]
    ext <;> simp [w, finTwoCompletePortGraph, finOneFuncPortGraph, Fin.eq_zero]

/-- Sharpness witness: on `K₃` (`Fin 3`, degree `2`), port inversion can depend on the vertex. -/
theorem exists_regularPortGraph_not_isLocallyInvertible_fin_three :
    ∃ G : RegularPortGraph (Fin 3) 2, ¬ G.IsLocallyInvertible := by
  refine ⟨finThreeNonLocInvPortGraph, fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (RegularPortGraph.isLocallyInvertible_iff _).mp h
  have h0 : (0 : Fin 2) = φ 0 :=
    (show (0 : Fin 2) = finThreeNonLocInvPortGraph.portInv 0 0 from rfl).trans (hφ 0 0)
  have h2 : (1 : Fin 2) = φ 0 :=
    (show (1 : Fin 2) = finThreeNonLocInvPortGraph.portInv 2 0 from rfl).trans (hφ 2 0)
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h2.symm)

end Witnesses

end SimpleGraph
