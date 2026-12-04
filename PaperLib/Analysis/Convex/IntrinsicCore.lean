/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.AlgebraicCore
public import PaperLib.Analysis.Convex.Straszewicz
public import PaperLib.Analysis.Convex.StepAffine.Halfspace
public import Mathlib.Geometry.Convex.Cone.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic Core, Convex Cone Faces, Associated Subspaces, and Relative Conical Halfspaces

This module develops the topology-free algebraic theory of relative algebraic interiority, convex
faces of cones, associated subspaces, and relative conical halfspaces over an arbitrary real vector
space `E` under standard Lean axioms without topological or finite-dimensionality assumptions:

1. **Relative algebraic interior (`Set.intrinsicCore`) and algebraic openness (`Set.IsAlgOpen`,
   `Set.IsRelAlgOpen`)**: line-interval characterizations of `Set.algebraicCore` and
   `Set.intrinsicCore`, the convex characterization `Convex.mem_intrinsicCore_iff`, and
   affine/linear hull agreement `ConvexCone.affineSpan_coe_eq_span_coe` and
   `ConvexCone.span_eq_sub` for nonempty convex cones.
2. **Convex faces on cones without topology**: monotone-chain union closure
   `Set.IsConvexFace.sUnion_of_isChain`, positive-scaling closure for nonempty convex faces of a
   convex cone `Set.IsConvexFace.smul_mem_of_convexCone`, and intrinsic-core absorption
   `Set.IsConvexFace.eq_self_of_inter_intrinsicCore_nonempty`.
3. **Associated vector subspace, asymmetry, and relative conical halfspaces**: `ConvexCone.neg`,
   `ConvexCone.associatedSubspace`, `ConvexCone.supAssociatedSubspace`,
   `ConvexCone.IsAsymmetric`, `ConvexCone.IsHalfspaceIn` (bridged to
   `PaperLib.StepAffine.IsHalfspace` on `⊤`), and the subspace-complement characterization
   `ConvexCone.IsAsymmetric.isHalfspaceIn_iff`.
4. **Domain and sharpness witnesses**: an infinite-dimensional positive orthant cone on
   `ℕ →₀ ℝ` with empty intrinsic core, alongside planar witnesses separating `Set.algebraicCore`
   from `Set.intrinsicCore`.

## Main declarations

* `Set.mem_algebraicCore_iff_dir_Ioo`, `Set.mem_algebraicCore_iff_line_Ioo`,
  `Set.IsAlgOpen`, `Set.intrinsicCore`, `Set.IsRelAlgOpen`,
  `Convex.mem_intrinsicCore_iff`, `ConvexCone.smul_mem_intrinsicCore`,
  `ConvexCone.affineSpan_coe_eq_span_coe`, `ConvexCone.span_eq_sub`.
* `Set.IsConvexFace.sUnion_of_isChain`, `Set.IsConvexFace.smul_mem_of_convexCone`,
  `Set.IsConvexFace.toConvexCone`, `Set.IsConvexFace.eq_self_of_inter_intrinsicCore_nonempty`.
* `ConvexCone.neg`, `ConvexCone.associatedSubspace`, `ConvexCone.supAssociatedSubspace`,
  `ConvexCone.IsAsymmetric`, `ConvexCone.IsHalfspaceIn`, `ConvexCone.isHalfspaceIn_top_iff`,
  `ConvexCone.IsAsymmetric.isHalfspaceIn_iff`,
  `ConvexCone.isAsymmetric_and_isHalfspace_linearPosCone`.
* `ConvexCone.finsuppPosOrthant`, `ConvexCone.intrinsicCore_finsuppPosOrthant_eq_empty`,
  `Set.algebraicCore_posHorizRay_eq_empty`, `Set.isRelAlgOpen_posHorizRay`.
-/

public section

open Set
open scoped Pointwise

/-! ### 1. Algebraic Openness and Relative Algebraic Interior -/

section IntrinsicCore

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Set

/-- Open-interval direction characterization of `Set.algebraicCore`. -/
theorem mem_algebraicCore_iff_dir_Ioo {Q : Set E} {z : E} :
    z ∈ algebraicCore Q ↔
      z ∈ Q ∧ ∀ v : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • v ∈ Q := by
  rw [mem_algebraicCore_iff_abs]
  refine ⟨fun hz ↦ ⟨?_, fun v ↦ ?_⟩, fun ⟨_, hz⟩ v ↦ ?_⟩
  · obtain ⟨t₀, ht₀, h0⟩ := hz 0
    simpa using h0 0 (by simpa using ht₀.le)
  · obtain ⟨t₀, ht₀, hv⟩ := hz v
    exact ⟨t₀, ht₀, fun t ht ↦ hv t (abs_lt.mpr ht).le⟩
  · obtain ⟨δ, hδ, hv⟩ := hz v
    refine ⟨δ / 2, half_pos hδ, fun t ht ↦ hv t ?_⟩
    exact abs_lt.mp (lt_of_le_of_lt ht (half_lt_self hδ))

/-- Straight-line interval characterization of `Set.algebraicCore`: `z ∈ algebraicCore Q` if and
only if `z ∈ Q` and every line through `z` and `y ≠ z` meets `Q` in a symmetric open interval
around `z`. -/
theorem mem_algebraicCore_iff_line_Ioo {Q : Set E} {z : E} :
    z ∈ algebraicCore Q ↔
      z ∈ Q ∧ ∀ y : E, y ≠ z → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • (y - z) ∈ Q := by
  rw [mem_algebraicCore_iff_dir_Ioo]
  refine and_congr_right fun hzQ ↦ ⟨fun h y _ ↦ h (y - z), fun h v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_pos, fun _ _ ↦ by simpa using hzQ⟩
  · have hne : z + v ≠ z := fun heq ↦ hv (add_left_cancel (heq.trans (add_zero z).symm))
    simpa using h (z + v) hne

/-- The algebraic core of the empty set is empty. -/
theorem algebraicCore_empty : algebraicCore (∅ : Set E) = ∅ :=
  subset_empty_iff.mp (algebraicCore_subset ∅)

/-- The algebraic core of the whole space is the whole space. -/
theorem algebraicCore_univ : algebraicCore (Set.univ : Set E) = Set.univ := by
  ext z
  exact ⟨fun _ ↦ mem_univ z, fun _ _ ↦ ⟨1, one_pos, fun _ _ _ ↦ mem_univ _⟩⟩

/-- A set `Q : Set E` is *algebraically open* if it coincides with its algebraic core. -/
def IsAlgOpen (Q : Set E) : Prop := algebraicCore Q = Q

/-- Definitional equality for `Set.IsAlgOpen`. -/
theorem isAlgOpen_def (Q : Set E) : IsAlgOpen Q = (algebraicCore Q = Q) := by rfl

/-- Characterization of `Set.IsAlgOpen`. -/
@[simp, grind =]
theorem isAlgOpen_iff {Q : Set E} : IsAlgOpen Q ↔ algebraicCore Q = Q := by rfl

/-- Subset characterization of `Set.IsAlgOpen`. -/
theorem isAlgOpen_iff_subset {Q : Set E} : IsAlgOpen Q ↔ Q ⊆ algebraicCore Q :=
  ⟨fun h ↦ h.symm.subset, fun h ↦ (algebraicCore_subset Q).antisymm h⟩

/-- The *relative algebraic interior* (or *intrinsic core*) of `Q : Set E`, consisting of all
`z ∈ Q` such that every line through `z` inside `affineSpan ℝ Q` meets `Q` in a nontrivial open
interval around `z`. -/
def intrinsicCore (Q : Set E) : Set E :=
  {z ∈ Q | ∀ y ∈ (affineSpan ℝ Q : Set E),
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • (y - z) ∈ Q}

/-- Definitional equality for `Set.intrinsicCore`. -/
theorem intrinsicCore_def (Q : Set E) :
    intrinsicCore Q =
      {z ∈ Q | ∀ y ∈ (affineSpan ℝ Q : Set E),
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • (y - z) ∈ Q} := by rfl

/-- Membership characterization for `Set.intrinsicCore`. -/
@[simp, grind =]
theorem mem_intrinsicCore_iff {Q : Set E} {z : E} :
    z ∈ intrinsicCore Q ↔
      z ∈ Q ∧ ∀ y ∈ (affineSpan ℝ Q : Set E),
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • (y - z) ∈ Q := by rfl

/-- Every point of the intrinsic core of `Q` belongs to `Q`. -/
theorem intrinsicCore_subset {Q : Set E} : intrinsicCore Q ⊆ Q := fun _ hz ↦ hz.1

/-- The intrinsic core of the empty set is empty. -/
@[simp, grind =]
theorem intrinsicCore_empty : intrinsicCore (∅ : Set E) = ∅ :=
  subset_empty_iff.mp intrinsicCore_subset

/-- The algebraic core is contained in the relative algebraic interior. -/
theorem algebraicCore_subset_intrinsicCore {Q : Set E} : algebraicCore Q ⊆ intrinsicCore Q :=
  fun z hz ↦
    let ⟨hzQ, h⟩ := mem_algebraicCore_iff_dir_Ioo.mp hz
    ⟨hzQ, fun y _ ↦ h (y - z)⟩

/-- Direction-vector characterization of `Set.intrinsicCore`. -/
theorem mem_intrinsicCore_iff_dir {Q : Set E} {z : E} :
    z ∈ intrinsicCore Q ↔
      z ∈ Q ∧ ∀ v ∈ (affineSpan ℝ Q).direction,
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • v ∈ Q := by
  refine and_congr_right fun hzQ ↦ ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy : z + v ∈ affineSpan ℝ Q := by
      simpa [add_comm, vadd_eq_add] using
        AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ Q hzQ)
    simpa using h (z + v) hy
  · refine h (y - z) ?_
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ Q hzQ)

/-- When `affineSpan ℝ Q = ⊤`, the algebraic core and intrinsic core coincide. -/
theorem algebraicCore_eq_intrinsicCore_of_affineSpan_eq_top {Q : Set E}
    (hQ : affineSpan ℝ Q = ⊤) : algebraicCore Q = intrinsicCore Q := by
  ext z
  rw [mem_algebraicCore_iff_dir_Ioo, mem_intrinsicCore_iff_dir, hQ]
  simp

/-- A set `Q : Set E` is *relatively algebraically open* if it equals its intrinsic core. -/
def IsRelAlgOpen (Q : Set E) : Prop := intrinsicCore Q = Q

/-- Definitional equality for `Set.IsRelAlgOpen`. -/
theorem isRelAlgOpen_def (Q : Set E) : IsRelAlgOpen Q = (intrinsicCore Q = Q) := by rfl

/-- Characterization of `Set.IsRelAlgOpen`. -/
@[simp, grind =]
theorem isRelAlgOpen_iff {Q : Set E} : IsRelAlgOpen Q ↔ intrinsicCore Q = Q := by rfl

/-- Subset characterization of `Set.IsRelAlgOpen`. -/
theorem isRelAlgOpen_iff_subset {Q : Set E} : IsRelAlgOpen Q ↔ Q ⊆ intrinsicCore Q :=
  ⟨fun h ↦ h.symm.subset, fun h ↦ intrinsicCore_subset.antisymm h⟩

end Set

namespace Convex

/-- For a convex set `Q : Set E`, `z` lies in `Set.intrinsicCore Q` if and only if `z ∈ Q` and
every line segment through `z` with another point of `Q` extends symmetrically around `z` in `Q`.
-/
theorem mem_intrinsicCore_iff {Q : Set E} (hQ : Convex ℝ Q) {z : E} :
    z ∈ Set.intrinsicCore Q ↔
      z ∈ Q ∧ ∀ y ∈ Q, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • (y - z) ∈ Q := by
  rw [Set.mem_intrinsicCore_iff_dir]
  refine and_congr_right fun hzQ ↦ ⟨fun h y hyQ ↦ ?_, fun h v hv ↦ ?_⟩
  · exact h (y - z) (direction_affineSpan ℝ Q ▸ vsub_mem_vectorSpan ℝ hyQ hzQ)
  · rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hzQ] at hv
    obtain ⟨c, t, ht_sub, _, hv_eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hv
    subst hv_eq
    have hex : ∀ w ∈ (fun q ↦ q -ᵥ z) '' Q,
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, z + t • w ∈ Q := by
      rintro w ⟨q, hqQ, rfl⟩
      simpa [vsub_eq_sub] using h q hqQ
    choose! δ hδ_pos hδ_mem using hex
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨1, one_pos, fun r _ ↦ by simpa using hzQ⟩
    · let n : ℝ := (t.card : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr htne)
      let f : E → ℝ := fun w ↦ δ w / (n * (|c w| + 1))
      have hf_pos : ∀ w ∈ t, 0 < f w := fun w hw ↦
        div_pos (hδ_pos w (ht_sub hw)) (by positivity)
      let Δ : ℝ := t.inf' htne f
      have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff htne).mpr hf_pos
      refine ⟨Δ, hΔ_pos, fun r hr ↦ ?_⟩
      have hmem : ∀ w ∈ t, z + (n * r * c w) • w ∈ Q := fun w hw ↦ by
        have hΔle : Δ ≤ f w := Finset.inf'_le f hw
        have hlt : |r| < Δ := abs_lt.mpr hr
        have hmul : |n * r * c w| < δ w := by
          have h1 : |r| * (n * (|c w| + 1)) < δ w := by
            have hle_div : |r| < δ w / (n * (|c w| + 1)) := hlt.trans_le hΔle
            exact (lt_div_iff₀ (by positivity : 0 < n * (|c w| + 1))).mp hle_div
          calc
            |n * r * c w| = |r| * (n * |c w|) := by
              rw [abs_mul, abs_mul, abs_of_pos hn_pos]; ring
            _ ≤ |r| * (n * (|c w| + 1)) := by
              gcongr; linarith
            _ < δ w := h1
        have hIoo : n * r * c w ∈ Set.Ioo (-(δ w)) (δ w) := abs_lt.mp hmul
        exact hδ_mem w (ht_sub hw) (n * r * c w) hIoo
      have hcm :
          t.centerMass (fun _ ↦ (1 : ℝ)) (fun w ↦ z + (n * r * c w) • w) =
            z + r • ∑ w ∈ t, c w • w := by
        have hsum1 : ∑ _w ∈ t, (1 : ℝ) = n := by simp [n]
        rw [Finset.centerMass, hsum1]
        simp only [one_smul, Finset.sum_add_distrib, Finset.sum_const, smul_add,
          ← Nat.cast_smul_eq_nsmul ℝ]
        change n⁻¹ • (n • z) + n⁻¹ • ∑ w ∈ t, (n * r * c w) • w = z + r • ∑ w ∈ t, c w • w
        rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, Finset.smul_sum, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [hn_pos.ne']
      rw [← hcm]
      exact hQ.centerMass_mem (fun _ _ ↦ zero_le_one) (by simpa using htne) hmem

end Convex

namespace ConvexCone

/-- Any positive scalar multiple of an intrinsic-core point of a convex cone remains in the
intrinsic core. -/
theorem smul_mem_intrinsicCore {K : ConvexCone ℝ E} {c : ℝ} (hc : 0 < c)
    {z : E} (hz : z ∈ Set.intrinsicCore (K : Set E)) :
    c • z ∈ Set.intrinsicCore (K : Set E) := by
  rw [K.convex.mem_intrinsicCore_iff] at hz ⊢
  refine ⟨K.smul_mem hc hz.1, fun y hy ↦ ?_⟩
  obtain ⟨δ, hδ, hseg⟩ := hz.2 (c⁻¹ • y) (K.smul_mem (inv_pos.mpr hc) hy)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h1 : z + t • (c⁻¹ • y - z) ∈ K := hseg t ht
  have h2 : c • (z + t • (c⁻¹ • y - z)) = c • z + t • (y - c • z) := by
    match_scalars
    · ring
    · rw [mul_left_comm, mul_inv_cancel₀ hc.ne', mul_one]
  rw [← h2]
  exact K.smul_mem hc h1

/-- For a nonempty convex cone `K : ConvexCone ℝ E`, its `Submodule.span ℝ (K : Set E)` equals
the set difference `(K : Set E) - (K : Set E)`. -/
theorem span_eq_sub {K : ConvexCone ℝ E} (hKne : (K : Set E).Nonempty) :
    (Submodule.span ℝ (K : Set E) : Set E) = (K : Set E) - (K : Set E) := by
  refine subset_antisymm ?_ ?_
  · let S : Submodule ℝ E :=
      { carrier := (K : Set E) - (K : Set E)
        zero_mem' := by obtain ⟨c, hc⟩ := hKne; exact ⟨c, hc, c, hc, sub_self c⟩
        add_mem' := by
          rintro _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
          exact ⟨y₁ + y₂, K.add_mem hy₁ hy₂, z₁ + z₂, K.add_mem hz₁ hz₂, add_sub_add_comm ..⟩
        smul_mem' := by
          rintro r _ ⟨y, hy, z, hz, rfl⟩
          rcases lt_trichotomy r 0 with hr | rfl | hr
          · refine ⟨(-r) • z, K.smul_mem (neg_pos.mpr hr) hz,
              (-r) • y, K.smul_mem (neg_pos.mpr hr) hy, ?_⟩
            module
          · obtain ⟨c, hc⟩ := hKne
            exact ⟨c, hc, c, hc, by simp⟩
          · exact ⟨r • y, K.smul_mem hr hy, r • z, K.smul_mem hr hz, (smul_sub r y z).symm⟩ }
    have hKS : (K : Set E) ⊆ S := fun x hx ↦
      let ⟨c, hc⟩ := hKne
      ⟨x + c, K.add_mem hx hc, c, hc, add_sub_cancel_right x c⟩
    exact Submodule.span_le.mpr hKS
  · rintro _ ⟨y, hy, z, hz, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)

/-- For a nonempty convex cone `K : ConvexCone ℝ E`, its affine hull coincides with its linear
span `Submodule.span ℝ (K : Set E)`. -/
theorem affineSpan_coe_eq_span_coe {K : ConvexCone ℝ E} (hKne : (K : Set E).Nonempty) :
    (affineSpan ℝ (K : Set E) : Set E) = Submodule.span ℝ (K : Set E) := by
  have ⟨y₀, hy₀⟩ := hKne
  have h0 : (0 : E) ∈ affineSpan ℝ (K : Set E) := by
    have h2 : (2 : ℝ) • y₀ ∈ K := K.smul_mem (by positivity) hy₀
    have hzero : (0 : E) = AffineMap.lineMap y₀ ((2 : ℝ) • y₀) (-1 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module]
      match_scalars; ring
    rw [hzero]
    exact AffineMap.lineMap_mem (-1 : ℝ) (subset_affineSpan ℝ _ hy₀) (subset_affineSpan ℝ _ h2)
  have hspan_aff : affineSpan ℝ (K : Set E) = (Submodule.span ℝ (K : Set E)).toAffineSubspace := by
    refine le_antisymm ?_ ?_
    · exact affineSpan_le.mpr fun x hx ↦ Submodule.subset_span hx
    · intro x hx
      change x ∈ (Submodule.span ℝ (K : Set E) : Set E) at hx
      rw [span_eq_sub hKne] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hyA : y ∈ affineSpan ℝ (K : Set E) := subset_affineSpan ℝ _ hy
      have hzA : z ∈ affineSpan ℝ (K : Set E) := subset_affineSpan ℝ _ hz
      have hdir : y - z ∈ (affineSpan ℝ (K : Set E)).direction :=
        AffineSubspace.vsub_mem_direction hyA hzA
      simpa using AffineSubspace.vadd_mem_of_mem_direction hdir h0
  simpa using congrArg (fun (A : AffineSubspace ℝ E) ↦ (A : Set E)) hspan_aff

end ConvexCone

end IntrinsicCore

/-! ### 2. Convex Faces on Cones without Topology -/

section ConeFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Set.IsConvexFace

/-- The union of any chain of convex faces of `Q` is a convex face of `Q`. -/
theorem sUnion_of_isChain {Q : Set E} {C : Set (Set E)}
    (hChain : IsChain (· ⊆ ·) C) (hFaces : ∀ F ∈ C, Set.IsConvexFace Q F) :
    Set.IsConvexFace Q (⋃₀ C) := by
  rw [Set.isConvexFace_iff]
  refine ⟨hChain.directedOn.convex_sUnion fun F hF ↦ (hFaces F hF).convex, ⟨?_, ?_⟩⟩
  · exact Set.sUnion_subset fun F hF ↦ (hFaces F hF).subset
  · rintro x hx y hy z ⟨F, hFC, hzF⟩ hzxy
    exact ⟨F, hFC, (hFaces F hFC).isExtreme.left_mem_of_mem_openSegment hx hy hzF hzxy⟩

/-- Every nonempty convex face `F` of a convex cone `K` is closed under positive scalar
multiplication. -/
theorem smul_mem_of_convexCone {K : ConvexCone ℝ E} {F : Set E}
    (hF : Set.IsConvexFace (K : Set E) F) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ∈ F) :
    c • x ∈ F := by
  let α : ℝ := 1 / (2 * max c 1)
  have hmax : 1 ≤ max c 1 := le_max_right c 1
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    linarith
  have hαc_lt : α * c < 1 := by
    dsimp [α]
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    have hc_le : c ≤ max c 1 := le_max_left c 1
    linarith
  let d : ℝ := (1 - α * c) / (1 - α)
  have hd_pos : 0 < d := div_pos (sub_pos.mpr hαc_lt) (sub_pos.mpr hα_lt)
  have hxK : x ∈ K := hF.subset hx
  have hcombo : x ∈ openSegment ℝ (c • x) (d • x) := by
    refine ⟨α, 1 - α, hα_pos, sub_pos.mpr hα_lt, by ring, ?_⟩
    rw [smul_smul, smul_smul, ← add_smul]
    have hcoeff : α * c + (1 - α) * d = 1 := by
      dsimp [d]
      field_simp [(sub_ne_zero.mpr hα_lt.ne).symm]
      ring
    rw [hcoeff, one_smul]
  exact hF.isExtreme.left_mem_of_mem_openSegment
    (K.smul_mem hc hxK) (K.smul_mem hd_pos hxK) hx hcombo

/-- Views a convex face `F` of a convex cone `K` as a `ConvexCone ℝ E`. -/
def toConvexCone {K : ConvexCone ℝ E} {F : Set E} (hF : Set.IsConvexFace (K : Set E) F) :
    ConvexCone ℝ E where
  carrier := F
  smul_mem' _ hc _ hx := hF.smul_mem_of_convexCone hc hx
  add_mem' x hx y hy := by
    have hmid : (2⁻¹ : ℝ) • (x + y) ∈ F := by
      rw [smul_add]
      exact hF.convex hx hy (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_smul] using hF.smul_mem_of_convexCone (by positivity : (0 : ℝ) < 2) hmid

/-- Carrier equality for `Set.IsConvexFace.toConvexCone`. -/
@[simp, norm_cast]
theorem coe_toConvexCone {K : ConvexCone ℝ E} {F : Set E}
    (hF : Set.IsConvexFace (K : Set E) F) : (hF.toConvexCone : Set E) = F := by rfl

/-- Membership in `Set.IsConvexFace.toConvexCone`. -/
@[simp, grind =]
theorem mem_toConvexCone {K : ConvexCone ℝ E} {F : Set E}
    (hF : Set.IsConvexFace (K : Set E) F) {x : E} : x ∈ hF.toConvexCone ↔ x ∈ F := by rfl

/-- Any convex face of a convex set `Q` that meets `Set.intrinsicCore Q` equals `Q`. -/
theorem eq_self_of_inter_intrinsicCore_nonempty {Q F : Set E} (hQ : Convex ℝ Q)
    (hF : Set.IsConvexFace Q F) (hne : (F ∩ Set.intrinsicCore Q).Nonempty) : F = Q := by
  refine hF.subset.antisymm fun y hyQ ↦ ?_
  obtain ⟨x, hxF, hxint⟩ := hne
  obtain ⟨δ, hδ, hseg⟩ := (hQ.mem_intrinsicCore_iff.mp hxint).2 y hyQ
  let s : ℝ := -(δ / 2)
  have hs : s ∈ Set.Ioo (-δ) δ := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have huQ : x + s • (y - x) ∈ Q := hseg s hs
  let t : ℝ := δ / (2 + δ)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith
  have hopen : x ∈ openSegment ℝ y (x + s • (y - x)) := by
    refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt, by ring, ?_⟩
    dsimp [t, s]
    match_scalars <;> field_simp <;> ring
  exact hF.isExtreme.left_mem_of_mem_openSegment hyQ huQ hxF hopen

end Set.IsConvexFace

end ConeFaces

/-! ### 3. Associated Vector Subspaces, Asymmetry, and Relative Conical Halfspaces -/

namespace ConvexCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The opposite cone `-K` of a convex cone `K : ConvexCone ℝ E`. -/
def neg (K : ConvexCone ℝ E) : ConvexCone ℝ E :=
  K.comap (-LinearMap.id)

/-- Carrier of `ConvexCone.neg K`. -/
@[simp, norm_cast]
theorem coe_neg (K : ConvexCone ℝ E) : (K.neg : Set E) = -(K : Set E) := by rfl

/-- Membership characterization for `ConvexCone.neg`. -/
@[simp, grind =]
theorem mem_neg {K : ConvexCone ℝ E} {x : E} : x ∈ K.neg ↔ -x ∈ K := by rfl

/-- Double negation of a convex cone is itself. -/
@[simp]
theorem neg_neg (K : ConvexCone ℝ E) : K.neg.neg = K := by
  ext x
  simp

/-- The vector subspace $\{h \in E \mid \forall y \in K,\, \forall t \in \mathbb{R},\,
y + t h \in K\}$ associated with a convex cone `K : ConvexCone ℝ E`. -/
def associatedSubspace (K : ConvexCone ℝ E) : Submodule ℝ E where
  carrier := {h : E | ∀ y ∈ K, ∀ t : ℝ, y + t • h ∈ K}
  zero_mem' y hy _ := by simpa using hy
  add_mem' {h₁ h₂} hh₁ hh₂ y hy t := by
    rw [smul_add, ← add_assoc]
    exact hh₂ (y + t • h₁) (hh₁ y hy t) t
  smul_mem' c h hh y hy t := by
    rw [smul_smul]
    exact hh y hy (t * c)

/-- Definitional equality for `ConvexCone.associatedSubspace`. -/
theorem associatedSubspace_def (K : ConvexCone ℝ E) :
    (K.associatedSubspace : Set E) = {h : E | ∀ y ∈ K, ∀ t : ℝ, y + t • h ∈ K} := by rfl

/-- Membership characterization for `ConvexCone.associatedSubspace`. -/
@[simp, grind =]
theorem mem_associatedSubspace_iff {K : ConvexCone ℝ E} {h : E} :
    h ∈ K.associatedSubspace ↔ ∀ y ∈ K, ∀ t : ℝ, y + t • h ∈ K := by rfl

/-- `associatedSubspace K` is the greatest subspace `V` of `E` satisfying `V + K ⊆ K`. -/
theorem le_associatedSubspace_iff {K : ConvexCone ℝ E} {V : Submodule ℝ E} :
    V ≤ K.associatedSubspace ↔ ∀ v ∈ V, ∀ y ∈ K, v + y ∈ K := by
  refine ⟨fun hV v hv y hy ↦ ?_, fun hV v hv ↦ mem_associatedSubspace_iff.mpr fun y hy t ↦ ?_⟩
  · simpa [add_comm] using (mem_associatedSubspace_iff.mp (hV hv)) y hy 1
  · rw [add_comm]
    exact hV (t • v) (V.smul_mem t hv) y hy

/-- `associatedSubspace K` is the greatest subspace `V` of `E` satisfying `(V : Set E) + K = K`. -/
theorem le_associatedSubspace_iff_add_eq {K : ConvexCone ℝ E} {V : Submodule ℝ E} :
    V ≤ K.associatedSubspace ↔ (V : Set E) + (K : Set E) = (K : Set E) := by
  rw [le_associatedSubspace_iff]
  refine ⟨fun h ↦ Subset.antisymm ?_ fun y hy ↦ ⟨0, V.zero_mem, y, hy, zero_add y⟩,
    fun hEq v hv y hy ↦ ?_⟩
  · rintro _ ⟨v, hv, y, hy, rfl⟩
    exact h v hv y hy
  · change v + y ∈ (K : Set E)
    rw [← hEq]
    exact ⟨v, hv, y, hy, rfl⟩

/-- The associated subspace of `-K` coincides with the associated subspace of `K`. -/
@[simp]
theorem associatedSubspace_neg (K : ConvexCone ℝ E) :
    K.neg.associatedSubspace = K.associatedSubspace := by
  ext h
  simp only [mem_associatedSubspace_iff, mem_neg]
  refine ⟨fun hh y hy t ↦ ?_, fun hh y hy t ↦ ?_⟩
  · simpa [neg_add_rev, smul_neg, add_comm] using hh (-y) (by simpa using hy) (-t)
  · rw [neg_add, ← neg_smul]
    exact hh (-y) hy (-t)

/-- For a nonempty convex cone `K`, its associated subspace is contained in its linear
span `Submodule.span ℝ (K : Set E)`. -/
theorem associatedSubspace_le_span {K : ConvexCone ℝ E} (hKne : (K : Set E).Nonempty) :
    K.associatedSubspace ≤ Submodule.span ℝ (K : Set E) := by
  intro h hh
  obtain ⟨y, hy⟩ := hKne
  rw [← add_sub_cancel_left y h]
  exact Submodule.sub_mem _
    (Submodule.subset_span (by simpa using mem_associatedSubspace_iff.mp hh y hy 1))
    (Submodule.subset_span hy)

/-- The convex cone $K \cup L_K$ formed by uniting a convex cone `K` with its associated
subspace `K.associatedSubspace`. -/
def supAssociatedSubspace (K : ConvexCone ℝ E) : ConvexCone ℝ E where
  carrier := (K : Set E) ∪ K.associatedSubspace
  smul_mem' c hc x hx := by
    rcases hx with hxK | hxL
    · exact Or.inl (K.smul_mem hc hxK)
    · exact Or.inr (K.associatedSubspace.smul_mem c hxL)
  add_mem' x hx y hy := by
    rcases hx with hxK | hxL <;> rcases hy with hyK | hyL
    · exact Or.inl (K.add_mem hxK hyK)
    · exact Or.inl (by simpa using mem_associatedSubspace_iff.mp hyL x hxK 1)
    · exact Or.inl (by simpa [add_comm] using mem_associatedSubspace_iff.mp hxL y hyK 1)
    · exact Or.inr (K.associatedSubspace.add_mem hxL hyL)

/-- Carrier of `ConvexCone.supAssociatedSubspace`. -/
@[simp, norm_cast]
theorem coe_supAssociatedSubspace (K : ConvexCone ℝ E) :
    (K.supAssociatedSubspace : Set E) = (K : Set E) ∪ K.associatedSubspace := by rfl

/-- Membership characterization for `ConvexCone.supAssociatedSubspace`. -/
@[simp, grind =]
theorem mem_supAssociatedSubspace_iff {K : ConvexCone ℝ E} {x : E} :
    x ∈ K.supAssociatedSubspace ↔ x ∈ K ∨ x ∈ K.associatedSubspace := by rfl

/-- A convex cone `K : ConvexCone ℝ E` is *asymmetric* if `K ∩ (-K) = ∅`. -/
def IsAsymmetric (K : ConvexCone ℝ E) : Prop :=
  Disjoint (K : Set E) K.neg

/-- Definitional equality for `ConvexCone.IsAsymmetric`. -/
theorem isAsymmetric_def (K : ConvexCone ℝ E) :
    K.IsAsymmetric = Disjoint (K : Set E) K.neg := by rfl

/-- Elementwise characterization of `ConvexCone.IsAsymmetric`. -/
@[simp, grind =]
theorem isAsymmetric_iff {K : ConvexCone ℝ E} :
    K.IsAsymmetric ↔ ∀ x ∈ K, -x ∉ K := by
  simp [IsAsymmetric, Set.disjoint_left]

/-- An asymmetric convex cone is blunt (`0 ∉ K`). -/
theorem IsAsymmetric.blunt {K : ConvexCone ℝ E} (hK : K.IsAsymmetric) : K.Blunt :=
  fun h0 ↦ isAsymmetric_iff.mp hK 0 h0 (by simpa using h0)

/-- An asymmetric convex cone is salient. -/
theorem IsAsymmetric.salient {K : ConvexCone ℝ E} (hK : K.IsAsymmetric) : K.Salient :=
  fun x hx _ ↦ isAsymmetric_iff.mp hK x hx

/-- A convex cone is asymmetric if and only if it is both blunt and salient. -/
theorem isAsymmetric_iff_blunt_and_salient {K : ConvexCone ℝ E} :
    K.IsAsymmetric ↔ K.Blunt ∧ K.Salient := by
  refine ⟨fun hK ↦ ⟨hK.blunt, hK.salient⟩, fun ⟨hB, hS⟩ ↦ isAsymmetric_iff.mpr fun x hx hnx ↦ ?_⟩
  by_cases hx0 : x = 0
  · exact hB (hx0 ▸ hx)
  · exact hS x hx hx0 hnx

/-- A convex cone `K` is asymmetric if and only if `K` is disjoint from its associated
subspace `K.associatedSubspace`. -/
theorem isAsymmetric_iff_disjoint_associatedSubspace {K : ConvexCone ℝ E} :
    K.IsAsymmetric ↔ Disjoint (K : Set E) K.associatedSubspace := by
  refine ⟨fun hK ↦ Set.disjoint_left.mpr fun h hhK hhL ↦ ?_, fun hdisj ↦ ?_⟩
  · have hneg : -h ∈ K := by
      have := mem_associatedSubspace_iff.mp hhL h hhK (-2)
      rwa [show h + (-2 : ℝ) • h = -h by module] at this
    exact isAsymmetric_iff.mp hK h hhK hneg
  · rw [isAsymmetric_iff]
    intro x hx hnx
    have h0K : (0 : E) ∈ K := by simpa using K.add_mem hx hnx
    exact Set.disjoint_left.mp hdisj h0K K.associatedSubspace.zero_mem

/-- A convex cone `H : ConvexCone ℝ E` contained in a subspace `Z : Submodule ℝ E` is a *conical
halfspace in `Z`* if `(Z : Set E) \ H` is convex. -/
def IsHalfspaceIn (Z : Submodule ℝ E) (H : ConvexCone ℝ E) : Prop :=
  (H : Set E) ⊆ Z ∧ Convex ℝ ((Z : Set E) \ H)

/-- Definitional equality for `ConvexCone.IsHalfspaceIn`. -/
theorem isHalfspaceIn_def (Z : Submodule ℝ E) (H : ConvexCone ℝ E) :
    H.IsHalfspaceIn Z = ((H : Set E) ⊆ Z ∧ Convex ℝ ((Z : Set E) \ H)) := by rfl

/-- Characterization of `ConvexCone.IsHalfspaceIn`. -/
@[simp, grind =]
theorem isHalfspaceIn_iff {Z : Submodule ℝ E} {H : ConvexCone ℝ E} :
    H.IsHalfspaceIn Z ↔ (H : Set E) ⊆ Z ∧ Convex ℝ ((Z : Set E) \ H) := by rfl

/-- `IsHalfspaceIn ⊤ H` coincides with `PaperLib.StepAffine.IsHalfspace H`. -/
theorem isHalfspaceIn_top_iff {H : ConvexCone ℝ E} :
    H.IsHalfspaceIn ⊤ ↔ PaperLib.StepAffine.IsHalfspace H := by
  simp [IsHalfspaceIn, PaperLib.StepAffine.isHalfspace_iff, Set.compl_eq_univ_sdiff]

/-- For any conical halfspace `H` in `Z`, the complement `(Z : Set E) \ H` is a convex cone. -/
def IsHalfspaceIn.complConvexCone {Z : Submodule ℝ E} {H : ConvexCone ℝ E}
    (hH : H.IsHalfspaceIn Z) : ConvexCone ℝ E where
  carrier := (Z : Set E) \ H
  smul_mem' c hc x hx := by
    refine ⟨Z.smul_mem c hx.1, fun hcx ↦ hx.2 ?_⟩
    simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using H.smul_mem (inv_pos.mpr hc) hcx
  add_mem' x hx y hy := by
    have hmid : (2⁻¹ : ℝ) • (x + y) ∈ (Z : Set E) \ H := by
      rw [smul_add]
      exact (isHalfspaceIn_iff.mp hH).2 hx hy (by norm_num) (by norm_num) (by norm_num)
    refine ⟨Z.add_mem hx.1 hy.1, fun hxy ↦ hmid.2 ?_⟩
    exact H.smul_mem (by positivity : (0 : ℝ) < 2⁻¹) hxy

/-- Carrier of `ConvexCone.IsHalfspaceIn.complConvexCone`. -/
@[simp, norm_cast]
theorem coe_complConvexCone {Z : Submodule ℝ E} {H : ConvexCone ℝ E} (hH : H.IsHalfspaceIn Z) :
    (hH.complConvexCone : Set E) = (Z : Set E) \ H := by rfl

/-- Membership characterization for `ConvexCone.IsHalfspaceIn.complConvexCone`. -/
@[simp, grind =]
theorem mem_complConvexCone_iff {Z : Submodule ℝ E} {H : ConvexCone ℝ E}
    (hH : H.IsHalfspaceIn Z) {x : E} :
    x ∈ hH.complConvexCone ↔ x ∈ (Z : Set E) \ H := by rfl

private lemma IsAsymmetric.mem_associatedSubspace_of_notMem_union_neg {Z : Submodule ℝ E}
    {H : ConvexCone ℝ E} (hHasym : H.IsAsymmetric) (hhalf : H.IsHalfspaceIn Z)
    {x : E} (hxZ : x ∈ Z) (hxH : ¬ (x ∈ H ∨ -x ∈ H)) : x ∈ H.associatedSubspace := by
  rw [mem_associatedSubspace_iff]
  intro y hy t
  by_contra hyth
  have h1 : y + t • x ∈ hhalf.complConvexCone :=
    mem_complConvexCone_iff hhalf |>.mpr
      ⟨Z.add_mem ((isHalfspaceIn_iff.mp hhalf).1 hy) (Z.smul_mem t hxZ), hyth⟩
  have h2 : (-t) • x ∈ hhalf.complConvexCone := by
    refine (mem_complConvexCone_iff hhalf).mpr ⟨Z.smul_mem (-t) hxZ, fun hmem ↦ ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have ht' : 0 < -t := neg_pos.mpr ht
      have hsm := H.smul_mem (inv_pos.mpr ht') hmem
      rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul] at hsm
      exact hxH (Or.inl hsm)
    · exact hHasym.blunt (by simpa using hmem)
    · have : (-t) • x = t • (-x) := by rw [neg_smul, smul_neg]
      rw [this] at hmem
      have hsm := H.smul_mem (inv_pos.mpr ht) hmem
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hsm
      exact hxH (Or.inr hsm)
  have hsum : (y + t • x) + (-t) • x ∈ (Z : Set E) \ H :=
    (mem_complConvexCone_iff hhalf).mp (hhalf.complConvexCone.add_mem h1 h2)
  have heq : (y + t • x) + (-t) • x = y := by module
  rw [heq] at hsum
  exact hsum.2 hy

/-- An asymmetric convex cone `H` contained in a subspace `Z` is a conical halfspace in `Z` if
and only if `Z \ (H ∪ (-H))` is a linear subspace; in this case, `Z ∩ L_H = Z \ (H ∪ (-H))`. -/
theorem IsAsymmetric.isHalfspaceIn_iff {Z : Submodule ℝ E} {H : ConvexCone ℝ E}
    (hHasym : H.IsAsymmetric) (hHZ : (H : Set E) ⊆ Z) :
    H.IsHalfspaceIn Z ↔
      ∃ W : Submodule ℝ E, (W : Set E) = (Z : Set E) \ ((H : Set E) ∪ H.neg) := by
  refine ⟨fun hhalf ↦ ⟨Z ⊓ H.associatedSubspace, ?_⟩,
    fun ⟨W, hW⟩ ↦ ConvexCone.isHalfspaceIn_iff.mpr ⟨hHZ, ?_⟩⟩
  · ext x
    simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff,
      Set.mem_union, coe_neg, Set.mem_neg]
    refine ⟨fun ⟨hxZ, hxL⟩ ↦ ⟨hxZ, ?_⟩, fun ⟨hxZ, hxH⟩ ↦
      ⟨hxZ, hHasym.mem_associatedSubspace_of_notMem_union_neg hhalf hxZ hxH⟩⟩
    rintro (hxH | hnxH)
    · exact Set.disjoint_left.mp (isAsymmetric_iff_disjoint_associatedSubspace.mp hHasym) hxH hxL
    · exact Set.disjoint_left.mp (isAsymmetric_iff_disjoint_associatedSubspace.mp hHasym)
        hnxH (H.associatedSubspace.neg_mem hxL)
  · refine convex_iff_forall_pos.mpr fun x ⟨hxZ, hxH⟩ y ⟨hyZ, hyH⟩ a b ha hb _ ↦ ?_
    refine ⟨Z.add_mem (Z.smul_mem a hxZ) (Z.smul_mem b hyZ), fun hsum ↦ ?_⟩
    have hxW : x ∈ (W : Set E) := by
      rw [hW]
      refine ⟨hxZ, fun hmem ↦ ?_⟩
      rcases hmem with hxH' | hnxH
      · exact hxH hxH'
      · have hax : a • (-x) ∈ H := H.smul_mem ha (by simpa using hnxH)
        have hby : b • y ∈ H := by
          convert H.add_mem hsum hax using 1
          module
        have hsm := H.smul_mem (inv_pos.mpr hb) hby
        rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hsm
        exact hyH hsm
    have hyW : y ∈ (W : Set E) := by
      rw [hW]
      refine ⟨hyZ, fun hmem ↦ ?_⟩
      rcases hmem with hyH' | hnyH
      · exact hyH hyH'
      · have hby : b • (-y) ∈ H := H.smul_mem hb (by simpa using hnyH)
        have hax : a • x ∈ H := by
          convert H.add_mem hsum hby using 1
          module
        have hsm := H.smul_mem (inv_pos.mpr ha) hax
        rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hsm
        exact hxH hsm
    have hsumW : a • x + b • y ∈ (W : Set E) := W.add_mem (W.smul_mem a hxW) (W.smul_mem b hyW)
    rw [hW] at hsumW
    exact hsumW.2 (Or.inl hsum)

/-- For an asymmetric conical halfspace `H` in a subspace `Z`,
`Z ∩ H.associatedSubspace = Z \ (H ∪ (-H))`. -/
theorem IsAsymmetric.coe_inf_associatedSubspace_eq {Z : Submodule ℝ E} {H : ConvexCone ℝ E}
    (hHasym : H.IsAsymmetric) (hhalf : H.IsHalfspaceIn Z) :
    ((Z ⊓ H.associatedSubspace : Submodule ℝ E) : Set E) =
      (Z : Set E) \ ((H : Set E) ∪ H.neg) := by
  ext x
  simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff, Set.mem_union,
    coe_neg, Set.mem_neg]
  refine ⟨fun ⟨hxZ, hxL⟩ ↦ ⟨hxZ, fun hmem ↦ ?_⟩, fun ⟨hxZ, hxH⟩ ↦
    ⟨hxZ, hHasym.mem_associatedSubspace_of_notMem_union_neg hhalf hxZ hxH⟩⟩
  rcases hmem with hxH | hnxH
  · exact Set.disjoint_left.mp (isAsymmetric_iff_disjoint_associatedSubspace.mp hHasym) hxH hxL
  · exact Set.disjoint_left.mp (isAsymmetric_iff_disjoint_associatedSubspace.mp hHasym)
       hnxH (H.associatedSubspace.neg_mem hxL)

/-- When an asymmetric conical halfspace `H` in `Z` is nonempty, its associated subspace
`H.associatedSubspace` equals `Z \ (H ∪ (-H))`. -/
theorem IsAsymmetric.coe_associatedSubspace_eq_of_nonempty {Z : Submodule ℝ E} {H : ConvexCone ℝ E}
    (hHasym : H.IsAsymmetric) (hhalf : H.IsHalfspaceIn Z) (hHne : (H : Set E).Nonempty) :
    (H.associatedSubspace : Set E) = (Z : Set E) \ ((H : Set E) ∪ H.neg) := by
  have hle : H.associatedSubspace ≤ Z :=
    (associatedSubspace_le_span hHne).trans
      (Submodule.span_le.mpr (ConvexCone.isHalfspaceIn_iff.mp hhalf).1)
  simpa [inf_of_le_right hle] using hHasym.coe_inf_associatedSubspace_eq hhalf

/-- Every linear functional `φ : E →ₗ[ℝ] ℝ` defines an asymmetric conical halfspace
`{y : E | 0 < φ y}`. -/
def linearPosCone (φ : E →ₗ[ℝ] ℝ) : ConvexCone ℝ E where
  carrier := {y : E | 0 < φ y}
  smul_mem' c hc y hy := by simpa [map_smul, smul_eq_mul] using mul_pos hc hy
  add_mem' x hx y hy := by simpa [map_add] using add_pos hx hy

/-- Carrier of `ConvexCone.linearPosCone`. -/
@[simp, norm_cast]
theorem coe_linearPosCone (φ : E →ₗ[ℝ] ℝ) :
    (linearPosCone φ : Set E) = {y : E | 0 < φ y} := by rfl

/-- Membership characterization for `ConvexCone.linearPosCone`. -/
@[simp, grind =]
theorem mem_linearPosCone_iff {φ : E →ₗ[ℝ] ℝ} {y : E} :
    y ∈ linearPosCone φ ↔ 0 < φ y := by rfl

/-- `ConvexCone.linearPosCone φ` is always an asymmetric conical halfspace. -/
theorem isAsymmetric_and_isHalfspace_linearPosCone (φ : E →ₗ[ℝ] ℝ) :
    (linearPosCone φ).IsAsymmetric ∧ PaperLib.StepAffine.IsHalfspace (linearPosCone φ) := by
  refine ⟨isAsymmetric_iff.mpr fun x hx hnx ↦ ?_, PaperLib.StepAffine.isHalfspace_iff.mpr ?_⟩
  · simp only [mem_linearPosCone_iff, map_neg] at hx hnx
    linarith
  · have hcompl : (linearPosCone φ : Set E)ᶜ = φ ⁻¹' Set.Iic 0 := by
      ext x; simp
    rw [hcompl]
    exact (convex_Iic (0 : ℝ)).linear_preimage φ

end ConvexCone

/-! ### 4. Concrete Infinite-Dimensional and Planar Witnesses -/

section Witnesses

/-- Positive orthant cone `{f : ℕ →₀ ℝ | f ≠ 0 ∧ ∀ i, 0 ≤ f i}` in the infinite-dimensional real
vector space `ℕ →₀ ℝ`. -/
def ConvexCone.finsuppPosOrthant : ConvexCone ℝ (ℕ →₀ ℝ) where
  carrier := {f : ℕ →₀ ℝ | f ≠ 0 ∧ ∀ i, 0 ≤ f i}
  smul_mem' c hc f hf :=
    ⟨smul_ne_zero hc.ne' hf.1, fun i ↦ mul_nonneg hc.le (hf.2 i)⟩
  add_mem' f hf g hg := by
    refine ⟨fun hfg ↦ hf.1 ?_, fun i ↦ add_nonneg (hf.2 i) (hg.2 i)⟩
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have hi := congrArg (fun u : ℕ →₀ ℝ ↦ u i) hfg
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hi
    have hfi : (0 : ℝ) ≤ f i := hf.2 i
    have hgi : (0 : ℝ) ≤ g i := hg.2 i
    linarith

/-- Membership characterization for `ConvexCone.finsuppPosOrthant`. -/
@[simp, grind =]
theorem ConvexCone.mem_finsuppPosOrthant_iff {f : ℕ →₀ ℝ} :
    f ∈ ConvexCone.finsuppPosOrthant ↔ f ≠ 0 ∧ ∀ i, 0 ≤ f i := by rfl

/-- `ConvexCone.finsuppPosOrthant` is asymmetric and nonempty. -/
theorem ConvexCone.isAsymmetric_finsuppPosOrthant :
    ConvexCone.finsuppPosOrthant.IsAsymmetric ∧
      (ConvexCone.finsuppPosOrthant : Set (ℕ →₀ ℝ)).Nonempty := by
  refine ⟨ConvexCone.isAsymmetric_iff.mpr fun f hf hnf ↦ ?_,
    ⟨Finsupp.single 0 1, ConvexCone.mem_finsuppPosOrthant_iff.mpr
      ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun i ↦ ?_⟩⟩⟩
  · rw [ConvexCone.mem_finsuppPosOrthant_iff] at hf hnf
    refine hf.1 ?_
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have hfi : (0 : ℝ) ≤ f i := hf.2 i
    have hnfi : (0 : ℝ) ≤ (-f) i := hnf.2 i
    have hneg : (-f) i = -(f i) := rfl
    linarith
  · simp [Finsupp.single_apply]; split_ifs <;> norm_num

/-- On the infinite-dimensional space `ℕ →₀ ℝ`, the positive orthant cone has empty intrinsic
core. -/
theorem ConvexCone.intrinsicCore_finsuppPosOrthant_eq_empty :
    Set.intrinsicCore (ConvexCone.finsuppPosOrthant : Set (ℕ →₀ ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨j, hj0⟩ : ∃ j : ℕ, f j = 0 := by
    by_contra h
    push Not at h
    have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    exact hinf (f.support.finite_toSet.subset fun j _ ↦ Finsupp.mem_support_iff.mpr (h j))
  have hej : Finsupp.single j (1 : ℝ) ∈ ConvexCone.finsuppPosOrthant :=
    ConvexCone.mem_finsuppPosOrthant_iff.mpr ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun i ↦ by
      simp [Finsupp.single_apply]; split_ifs <;> norm_num⟩
  obtain ⟨δ, hδ, hseg⟩ :=
    (ConvexCone.finsuppPosOrthant.convex.mem_intrinsicCore_iff.mp hf).2
      (Finsupp.single j 1) hej
  let t : ℝ := -(δ / 2)
  have ht : t ∈ Set.Ioo (-δ) δ := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hmem := ConvexCone.mem_finsuppPosOrthant_iff.mp (hseg t ht)
  have hle := hmem.2 j
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Finsupp.single_eq_same, hj0, sub_zero, mul_one, zero_add] at hle
  linarith [hδ, show t < 0 from by dsimp [t]; linarith]

/-- In `ℝ × ℝ`, the positive horizontal ray `{p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}` has empty
algebraic core (`Set.algebraicCore`) while being relatively algebraically open. -/
theorem Set.algebraicCore_posHorizRay_eq_empty :
    Set.algebraicCore {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hpS, hdir⟩ := Set.mem_algebraicCore_iff_dir_Ioo.mp hp
  obtain ⟨δ, hδ, hseg⟩ := hdir (0, 1)
  have hmem := hseg (δ / 2) ⟨by linarith, by linarith⟩
  have hz : (p + (δ / 2) • ((0, 1) : ℝ × ℝ)).2 = 0 := hmem.2
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, hpS.2, zero_add] at hz
  linarith

/-- In `ℝ × ℝ`, the positive horizontal ray `{p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}` is relatively
algebraically open. -/
theorem Set.isRelAlgOpen_posHorizRay :
    Set.IsRelAlgOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}
  have hSconv : Convex ℝ S := by
    refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact add_pos (mul_pos ha hx.1) (mul_pos hb hy.1)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]
  rw [Set.isRelAlgOpen_iff_subset]
  intro z hz
  rw [hSconv.mem_intrinsicCore_iff]
  refine ⟨hz, fun y hy ↦ ?_⟩
  let d : ℝ := |y.1 - z.1| + 1
  have hd_pos : 0 < d := by positivity
  refine ⟨z.1 / d, div_pos hz.1 hd_pos, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have ht_abs : |t| < z.1 / d := abs_lt.mpr ht
    have hmul : |t| * |y.1 - z.1| < z.1 := by
      calc
        |t| * |y.1 - z.1| ≤ |t| * d := by
          gcongr; exact le_add_of_le_of_nonneg le_rfl zero_le_one
        _ < (z.1 / d) * d := mul_lt_mul_of_pos_right ht_abs hd_pos
        _ = z.1 := div_mul_cancel₀ z.1 hd_pos.ne'
    have hlo : -(t * (y.1 - z.1)) < z.1 := by
      have : -(t * (y.1 - z.1)) ≤ |t * (y.1 - z.1)| := neg_le_abs _
      rw [abs_mul] at this
      linarith
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hz.2, hy.2, sub_self,
      mul_zero, add_zero]

end Witnesses
