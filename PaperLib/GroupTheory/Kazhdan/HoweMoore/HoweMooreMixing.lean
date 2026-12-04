/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Homogeneous.SLInvariantMeasure
public import PaperLib.RepresentationTheory.Continuous.Mixing
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import PaperLib.MeasureTheory.Group.SpecialOrthogonal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mautner Weak-Limit Generalization, Cartan Decomposition, and Howe–Moore Mixing for `SL(2, ℝ)`

This module generalizes Mautner's weak-limit invariance lemma to arbitrary group sequences, proves
weak sequential compactness of closed balls in arbitrary `[RCLike 𝕜]` Hilbert spaces, establishes
the Cartan `K A K` decomposition and compactness of Frobenius balls in `SL(2, ℝ)`, proves Howe–Moore
`C₀` matrix-coefficient decay / cocompact strong mixing (`ContRepresentation.IsC0Along` and
`ContRepresentation.IsStronglyMixingAlong`) and Moore's noncompact-subgroup ergodicity corollary,
and constructs the strongly continuous unitary Koopman representation of `SL(2, ℝ)` on `L²(ℝ²)`,
proving all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General weak-limit Mautner invariance and Hilbert weak compactness**:
   `PaperLib.ContRepresentation.IsUnitary.apply_eq_self_of_tendsto_weak_conj` and
   `PaperLib.InnerProductSpace.isSeqCompact_closedBall_weakSpace` (without separability).
2. **Cartan `K A K` decomposition of `SL(2, ℝ)`**:
   `PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup`,
   `PaperLib.Matrix.SpecialOrthogonalGroup.coe_toSpecialLinearGroup`,
   `PaperLib.Matrix.SpecialOrthogonalGroup.continuous_toSpecialLinearGroup`,
   `PaperLib.Matrix.SpecialOrthogonalGroup.compactSpace_fin_two`,
   `PaperLib.Matrix.SpecialLinearGroup.frobNormSq`,
   `PaperLib.Matrix.SpecialLinearGroup.frobNormSq_def`,
   `PaperLib.Matrix.SpecialLinearGroup.frobNormSq_eq`,
   `PaperLib.Matrix.SpecialLinearGroup.continuous_frobNormSq`,
   `PaperLib.Matrix.SpecialLinearGroup.cartanDecomp`,
   `PaperLib.Matrix.SpecialLinearGroup.isCompact_frobNormSq_le`,
   and `PaperLib.Matrix.SpecialLinearGroup.tendsto_frobNormSq_cocompact`.
3. **Howe–Moore vanishing, cocompact mixing, and Moore ergodicity**:
   `PaperLib.ContRepresentation.sl2_isStronglyMixingAlong_cocompact`,
   `PaperLib.ContRepresentation.sl2_isC0Along_cocompact`, and
   `PaperLib.ContRepresentation.sl2_invariants_restrict_eq_bot_of_unbounded_frobNormSq`.
4. **Koopman representation on `L²(ℝ²)`**:
   `PaperLib.ContRepresentation.sl2KoopmanRep`,
   `PaperLib.ContRepresentation.sl2KoopmanRep_apply`,
   `PaperLib.ContRepresentation.sl2KoopmanRep_coeFn`,
   `PaperLib.ContRepresentation.isUnitary_sl2KoopmanRep`,
   `PaperLib.ContRepresentation.isJointlyContinuous_sl2KoopmanRep`, and
   `PaperLib.ContRepresentation.sl2KoopmanRep_invariants_eq_bot`.

Note: To avoid incompatible transitive build dependencies in
`PaperLib.Dynamics.Homogeneous.Mautner`, this module derives the internal `SL(2, ℝ)` horocycle
invariance lemmas privately and states the cocompact mixing conclusions directly in terms of the
canonical predicates `ContRepresentation.IsC0Along` and `ContRepresentation.IsStronglyMixingAlong`
from `PaperLib.RepresentationTheory.Continuous.Mixing`.
-/

open scoped MatrixGroups Topology InnerProductSpace CompactlySupported

public section

open Filter MeasureTheory Matrix

/-! ### 1. General weak-limit Mautner invariance -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

/-- **General weak-limit Mautner invariance lemma** for arbitrary `[RCLike 𝕜]` inner product spaces:
if `π (g k)⁻¹ v` converges weakly to `w` along an arbitrary sequence `g : ℕ → G` and
`g k * u * (g k)⁻¹ → 1`, then `π u w = w`. -/
theorem IsUnitary.apply_eq_self_of_tendsto_weak_conj {𝕜 G H : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {π : ContRepresentation 𝕜 G H} (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {g : ℕ → G} {v w : H}
    (hw : Tendsto (fun k : ℕ ↦ toWeakSpace 𝕜 H (π (g k)⁻¹ v)) atTop (𝓝 (toWeakSpace 𝕜 H w)))
    {u : G} (hu : Tendsto (fun k : ℕ ↦ g k * u * (g k)⁻¹) atTop (𝓝 1)) :
    π u w = w := by
  let z : H := π u w - w
  have heval : ∀ ℓ : StrongDual 𝕜 H, Tendsto (fun k ↦ ℓ (π (g k)⁻¹ v)) atTop (𝓝 (ℓ w)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw
  have hweak_diff : Tendsto (fun k : ℕ ↦ ⟪z, π u (π (g k)⁻¹ v) - π (g k)⁻¹ v⟫_𝕜) atTop
      (𝓝 ⟪z, z⟫_𝕜) := by
    let ℓ₁ : StrongDual 𝕜 H := (InnerProductSpace.toDualMap 𝕜 H (π u⁻¹ z) : StrongDual 𝕜 H)
    let ℓ₂ : StrongDual 𝕜 H := (InnerProductSpace.toDualMap 𝕜 H z : StrongDual 𝕜 H)
    have ht := (heval ℓ₁).sub (heval ℓ₂)
    have hfun : (fun k : ℕ ↦ ℓ₁ (π (g k)⁻¹ v) - ℓ₂ (π (g k)⁻¹ v)) =
        fun k ↦ ⟪z, π u (π (g k)⁻¹ v) - π (g k)⁻¹ v⟫_𝕜 := by
      ext k; dsimp only [ℓ₁, ℓ₂]
      rw [InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply,
        ← hunit.inner_map_right u z (π (g k)⁻¹ v), inner_sub_right]
    have hlim : ℓ₁ w - ℓ₂ w = ⟪z, z⟫_𝕜 := by
      dsimp only [ℓ₁, ℓ₂, z]
      rw [InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply,
        ← hunit.inner_map_right u (π u w - w) w, inner_sub_right]
    rw [hfun, hlim] at ht; exact ht
  have hstrong_norm : Tendsto (fun k : ℕ ↦ ‖π u (π (g k)⁻¹ v) - π (g k)⁻¹ v‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : G ↦ ‖π x v - v‖) :=
      ((hsc.continuous_apply v).sub continuous_const).norm
    have hlim : Tendsto (fun k : ℕ ↦ ‖π (g k * u * (g k)⁻¹) v - v‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_one, one_apply_eq_self, sub_self, norm_zero] using
        (hcont.tendsto 1).comp hu
    have heq : (fun k : ℕ ↦ ‖π (g k * u * (g k)⁻¹) v - v‖) =
        fun k ↦ ‖π u (π (g k)⁻¹ v) - π (g k)⁻¹ v‖ := by
      ext k
      calc ‖π (g k * u * (g k)⁻¹) v - v‖
          = ‖π (g k)⁻¹ (π (g k * u * (g k)⁻¹) v - v)‖ := (hunit.norm_map (g k)⁻¹ _).symm
        _ = ‖π ((g k)⁻¹ * (g k * u * (g k)⁻¹)) v - π (g k)⁻¹ v‖ := by
            rw [map_sub, ← mul_apply_eq_comp, ← map_mul]
        _ = ‖π (u * (g k)⁻¹) v - π (g k)⁻¹ v‖ := by congr 2; group
        _ = ‖π u (π (g k)⁻¹ v) - π (g k)⁻¹ v‖ := by rw [map_mul, mul_apply_eq_comp]
    simpa only [heq] using hlim
  have hnorm_zero : Tendsto (fun k : ℕ ↦ ⟪z, π u (π (g k)⁻¹ v) - π (g k)⁻¹ v⟫_𝕜) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_inner_le_norm z _) (by simpa using hstrong_norm.const_mul ‖z‖))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique hweak_diff hnorm_zero))

end PaperLib.ContRepresentation

/-! ### 2. Weak sequential compactness in arbitrary Hilbert spaces -/

namespace PaperLib.InnerProductSpace

/-- Weak sequential compactness of every closed ball in an arbitrary `[RCLike 𝕜]` Hilbert space,
without any separability assumption. -/
theorem isSeqCompact_closedBall_weakSpace (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (R : ℝ) :
    IsSeqCompact (toWeakSpace 𝕜 H '' Metric.closedBall (0 : H) R) := by
  let : UniformConvexSpace H :=
    @_root_.InnerProductSpace.toUniformConvexSpace H _
      (_root_.InnerProductSpace.rclikeToReal 𝕜 H)
  exact TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := 𝕜) (E := H)) 0 R)

end PaperLib.InnerProductSpace

/-! ### 3. Cartan `K A K` decomposition of `SL(2, ℝ)` -/

namespace PaperLib.Matrix.SpecialOrthogonalGroup

open _root_.Matrix.SpecialOrthogonalGroup

/-- Canonical group homomorphism `SO(2, ℝ) →* SL(2, ℝ)`. -/
def toSpecialLinearGroup : Matrix.specialOrthogonalGroup (Fin 2) ℝ →* SL(2, ℝ) where
  toFun k := ⟨k.1, (Matrix.mem_specialOrthogonalGroup_iff.mp k.2).2⟩
  map_one' := by ext i j; rfl
  map_mul' a b := by ext i j; rfl

@[simp] theorem coe_toSpecialLinearGroup (k : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (toSpecialLinearGroup k : Matrix (Fin 2) (Fin 2) ℝ) = k.1 := by
  unfold toSpecialLinearGroup; rfl

theorem continuous_toSpecialLinearGroup : Continuous toSpecialLinearGroup :=
  continuous_induced_rng.mpr continuous_subtype_val

/-- Compactness of `SO(2, ℝ)` as the continuous image of `[0, 2π]` under `so2Rotation`. -/
theorem compactSpace_fin_two : CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  refine ⟨?_⟩
  have himg : Set.univ = so2Rotation '' Set.Icc 0 (2 * Real.pi) := by
    ext k; simp only [Set.mem_univ, Set.mem_image, true_iff]
    obtain ⟨γ, ⟨hγ_mem, rfl⟩, -⟩ := existsUnique_so2Rotation_Ico k
    exact ⟨γ, Set.Ico_subset_Icc_self hγ_mem, rfl⟩
  rw [himg]
  exact isCompact_Icc.image continuous_so2Rotation

end PaperLib.Matrix.SpecialOrthogonalGroup

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix.SpecialLinearGroup

/-- Frobenius squared norm `∑ i j, g_{ij}²` on `SL(2, ℝ)`. -/
def frobNormSq (g : SL(2, ℝ)) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, g.1 i j ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.SpecialLinearGroup.frobNormSq`. -/
theorem frobNormSq_def (g : SL(2, ℝ)) :
    frobNormSq g = ∑ i : Fin 2, ∑ j : Fin 2, g.1 i j ^ 2 := by
  rw [frobNormSq]

theorem frobNormSq_eq (g : SL(2, ℝ)) :
    frobNormSq g = g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2 := by
  simp only [frobNormSq, Fin.sum_univ_two]; ring

theorem continuous_frobNormSq : Continuous frobNormSq := by
  have hc : ∀ i j : Fin 2, Continuous (fun g : SL(2, ℝ) ↦ g.1 i j) := fun i j ↦
    (continuous_apply_apply i j).comp continuous_subtype_val
  have h2 : ∀ i j : Fin 2, Continuous (fun g : SL(2, ℝ) ↦ g.1 i j ^ 2) := fun i j ↦
    (continuous_pow 2).comp (hc i j)
  rw [show frobNormSq = fun g ↦ g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2 from
    funext frobNormSq_eq]
  exact (((h2 0 0).add (h2 0 1)).add (h2 1 0)).add (h2 1 1)

private lemma mem_so2_of_col_orthonormal (A : SL(2, ℝ))
    (h0 : A.1 0 0 ^ 2 + A.1 1 0 ^ 2 = 1) (h1 : A.1 0 1 ^ 2 + A.1 1 1 ^ 2 = 1)
    (_h01 : A.1 0 0 * A.1 0 1 + A.1 1 0 * A.1 1 1 = 0) :
    A.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_fin_two_iff.mpr ?_
  have hdet := A.fin_two_mul_sub_mul_eq_one
  have hd1 : A.1 0 0 - A.1 1 1 = 0 := by
    nlinarith [sq_nonneg (A.1 0 0 - A.1 1 1), sq_nonneg (A.1 0 1 + A.1 1 0)]
  have hd2 : A.1 0 1 + A.1 1 0 = 0 := by
    nlinarith [sq_nonneg (A.1 0 0 - A.1 1 1), sq_nonneg (A.1 0 1 + A.1 1 0)]
  exact ⟨by linarith, by linarith, by rw [show A.1 0 1 = -A.1 1 0 by linarith, neg_sq]; exact h0⟩

private lemma frobNormSq_mul_so2_right (g : SL(2, ℝ))
    (k : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    frobNormSq (g * PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k) =
      frobNormSq g := by
  obtain ⟨h00, h01, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp k.2
  have hmul : ∀ i j : Fin 2,
      (g * PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k).1 i j =
        g.1 i 0 * k.1 0 j + g.1 i 1 * k.1 1 j :=
    fun i j ↦ by
      change (g.1 * (PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k).1) i j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [frobNormSq_eq, hmul 0 0, hmul 0 1, hmul 1 0, hmul 1 1, frobNormSq_eq,
    show k.1 1 0 = -k.1 0 1 by linarith, ← h00]
  linear_combination (g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2) * hnorm

/-- **Cartan `K A K` decomposition of `SL(2, ℝ)`**: every `g : SL(2, ℝ)` factors as
`toSpecialLinearGroup k₁ * dilation (2 * t) * toSpecialLinearGroup k₂` with
`k₁, k₂ ∈ SO(2, ℝ)` and `0 ≤ t`, and satisfies `frobNormSq g = exp (2 * t) + exp (-(2 * t))`. -/
theorem cartanDecomp (g : SL(2, ℝ)) :
    ∃ (k₁ k₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (t : ℝ),
      0 ≤ t ∧
      g = PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k₁ * dilation (2 * t) *
        PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k₂ ∧
      frobNormSq g = Real.exp (2 * t) + Real.exp (-(2 * t)) := by
  let a : ℝ := g.1 0 0 ^ 2 + g.1 1 0 ^ 2
  let b : ℝ := g.1 0 1 ^ 2 + g.1 1 1 ^ 2
  let c : ℝ := g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1
  have hdet_g : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := g.fin_two_mul_sub_mul_eq_one
  have hdet_S : a * b - c ^ 2 = 1 := by
    dsimp only [a, b, c]
    calc (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) * (g.1 0 1 ^ 2 + g.1 1 1 ^ 2) -
          (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) ^ 2
        = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) ^ 2 := by ring
      _ = 1 := by rw [hdet_g, one_pow]
  have ha_pos : 0 < a := lt_of_le_of_ne (by dsimp only [a]; positivity) fun h0 ↦ by
    rw [← h0, zero_mul, zero_sub] at hdet_S; linarith [sq_nonneg c]
  have hb_pos : 0 < b := lt_of_le_of_ne (by dsimp only [b]; positivity) fun h0 ↦ by
    rw [← h0, mul_zero, zero_sub] at hdet_S; linarith [sq_nonneg c]
  let r : ℝ := Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)
  have hr_sq : r ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_prod : ((a + b + r) / 2) * ((a + b - r) / 2) = 1 := by nlinarith [hr_sq, hdet_S]
  have htr_ge : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b), sq_nonneg c, hdet_S]
  have hr_lt_sum : r < a + b := by nlinarith [hr_sq, ha_pos, hb_pos, hdet_S, hlam_prod]
  let lam₁ : ℝ := (a + b + r) / 2
  let lam₂ : ℝ := (a + b - r) / 2
  have hlam₁_ge1 : 1 ≤ lam₁ := by
    dsimp only [lam₁]; linarith [Real.sqrt_nonneg ((a - b) ^ 2 + 4 * c ^ 2)]
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le zero_lt_one hlam₁_ge1
  let t : ℝ := Real.log lam₁ / 2
  have ht_nonneg : 0 ≤ t := div_nonneg (Real.log_nonneg hlam₁_ge1) (by norm_num)
  have hexp_pos : Real.exp (2 * t) = lam₁ := by
    rw [show 2 * t = Real.log lam₁ by dsimp only [t]; ring, Real.exp_log hlam₁_pos]
  have hexp_neg : Real.exp (-(2 * t)) = lam₂ := by
    rw [Real.exp_neg, hexp_pos]; exact (eq_inv_of_mul_eq_one_right hlam_prod).symm
  have hfrob_formula : Real.exp (2 * t) + Real.exp (-(2 * t)) = frobNormSq g := by
    rw [hexp_pos, hexp_neg, frobNormSq_eq]; dsimp only [lam₁, lam₂, a, b]; ring
  by_cases hz : (a - b = 0 ∧ c = 0)
  · have hr0 : r = 0 := by dsimp only [r]; rw [hz.1, hz.2]; simp
    have ha1 : a = 1 := by nlinarith [hz.1, hz.2, hdet_S]
    have ht0 : t = 0 := by
      dsimp only [t, lam₁]; rw [hr0, show a + b + 0 = 2 by linarith [hz.1]]; norm_num
    have hg_so2 := mem_so2_of_col_orthonormal g ha1 (by linarith [hz.1]) hz.2
    refine ⟨⟨g.1, hg_so2⟩, 1, t, ht_nonneg, ?_, hfrob_formula.symm⟩
    rw [ht0, mul_zero, dilation_zero, map_one, mul_one, mul_one]
    ext i j; rfl
  · let z : ℂ := ⟨a - b, 2 * c⟩
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hre : a - b = 0 := by simpa [z] using congrArg Complex.re h0
      have him : 2 * c = 0 := by simpa [z] using congrArg Complex.im h0
      exact hz ⟨hre, by linarith⟩
    have hz_norm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [z, r]; congr 1; ring
    have hr_pos : 0 < r := hz_norm ▸ norm_pos_iff.mpr hz_ne
    let θ : ℝ := z.arg / 2
    have hcos2_id : Real.cos θ ^ 2 - Real.sin θ ^ 2 = (a - b) / r := by
      have h2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) := by
        rw [Real.cos_two_mul]; linear_combination -Real.cos_sq_add_sin_sq θ
      rw [h2, show 2 * θ = z.arg by dsimp only [θ]; ring, Complex.cos_arg hz_ne, hz_norm]
    have hsin2_id : 2 * Real.sin θ * Real.cos θ = (2 * c) / r := by
      rw [← Real.sin_two_mul, show 2 * θ = z.arg by dsimp only [θ]; ring,
        Complex.sin_arg, hz_norm]
    let toSL := PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup
    let k₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      _root_.Matrix.SpecialOrthogonalGroup.so2Rotation (-θ)
    let D : SL(2, ℝ) := dilation (2 * t)
    let M : SL(2, ℝ) := g * (toSL k₂)⁻¹
    have hk₂_inv : (toSL k₂)⁻¹ = toSL (_root_.Matrix.SpecialOrthogonalGroup.so2Rotation θ) := by
      dsimp only [toSL]
      rw [← map_inv, show k₂⁻¹ = _root_.Matrix.SpecialOrthogonalGroup.so2Rotation θ by
        dsimp only [k₂]; rw [← _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_neg, neg_neg]]
    have hM_mul : ∀ i j : Fin 2,
        M.1 i j = (g.1 * (_root_.Matrix.SpecialOrthogonalGroup.so2Rotation θ).1) i j :=
      fun i j ↦ by
        change ((g * (toSL k₂)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j = _
        rw [hk₂_inv, coe_mul]; dsimp only [toSL]
        rw [PaperLib.Matrix.SpecialOrthogonalGroup.coe_toSpecialLinearGroup]
    have hM00 : M.1 0 0 = g.1 0 0 * Real.cos θ + g.1 0 1 * Real.sin θ := by
      simp [hM_mul, Matrix.mul_apply, Fin.sum_univ_two,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_zero,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_zero]
    have hM10 : M.1 1 0 = g.1 1 0 * Real.cos θ + g.1 1 1 * Real.sin θ := by
      simp [hM_mul, Matrix.mul_apply, Fin.sum_univ_two,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_zero,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_zero]
    have hM01 : M.1 0 1 = -g.1 0 0 * Real.sin θ + g.1 0 1 * Real.cos θ := by
      simp [hM_mul, Matrix.mul_apply, Fin.sum_univ_two,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_one,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_one]
    have hM11 : M.1 1 1 = -g.1 1 0 * Real.sin θ + g.1 1 1 * Real.cos θ := by
      simp [hM_mul, Matrix.mul_apply, Fin.sum_univ_two,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_one,
        _root_.Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_one]
    have hM_col0 : M.1 0 0 ^ 2 + M.1 1 0 ^ 2 = lam₁ := by
      rw [hM00, hM10]
      have hcs := Real.cos_sq_add_sin_sq θ
      calc (g.1 0 0 * Real.cos θ + g.1 0 1 * Real.sin θ) ^ 2 +
            (g.1 1 0 * Real.cos θ + g.1 1 1 * Real.sin θ) ^ 2
          = (a + b) / 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            (a - b) / 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
            c * (2 * Real.sin θ * Real.cos θ) := by dsimp only [a, b, c]; ring
        _ = (a + b) / 2 + ((a - b) ^ 2 + 4 * c ^ 2) / (2 * r) := by
            rw [hcs, hcos2_id, hsin2_id]; ring
        _ = lam₁ := by rw [← hr_sq]; field_simp [hr_pos.ne']; dsimp only [lam₁]; ring
    have hM_col1 : M.1 0 1 ^ 2 + M.1 1 1 ^ 2 = lam₂ := by
      have hfrobM : frobNormSq M = a + b := by
        dsimp only [M, toSL]
        rw [← map_inv PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup k₂,
          frobNormSq_mul_so2_right, frobNormSq_eq]
        dsimp only [a, b]; ring
      rw [frobNormSq_eq] at hfrobM
      have hsum : lam₁ + lam₂ = a + b := by dsimp only [lam₁, lam₂]; ring
      linarith [hfrobM, hM_col0, hsum]
    have hM_orth : M.1 0 0 * M.1 0 1 + M.1 1 0 * M.1 1 1 = 0 := by
      rw [hM00, hM10, hM01, hM11]
      calc (g.1 0 0 * Real.cos θ + g.1 0 1 * Real.sin θ) *
              (-g.1 0 0 * Real.sin θ + g.1 0 1 * Real.cos θ) +
            (g.1 1 0 * Real.cos θ + g.1 1 1 * Real.sin θ) *
              (-g.1 1 0 * Real.sin θ + g.1 1 1 * Real.cos θ)
          = -((a - b) / 2) * (2 * Real.sin θ * Real.cos θ) +
              c * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by dsimp only [a, b, c]; ring
        _ = 0 := by rw [hsin2_id, hcos2_id]; ring
    let Dinv : SL(2, ℝ) := dilation (-(2 * t))
    have hD_inv : D⁻¹ = Dinv := dilation_inv (2 * t)
    let k₁SL : SL(2, ℝ) := M * D⁻¹
    have hk₁_mem : k₁SL.1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
      have hk_mul : ∀ i j : Fin 2, k₁SL.1 i j = (M.1 * Dinv.1) i j := fun i j ↦ by
        dsimp only [k₁SL]; rw [hD_inv]; rfl
      have hD00 : Dinv.1 0 0 = Real.exp (-t) := by
        change (dilation (-(2 * t)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
        simp [coe_dilation, show -(2 * t) / 2 = -t by ring]
      have hD01 : Dinv.1 0 1 = 0 := by
        change (dilation (-(2 * t)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
        simp [coe_dilation]
      have hD10 : Dinv.1 1 0 = 0 := by
        change (dilation (-(2 * t)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
        simp [coe_dilation]
      have hD11 : Dinv.1 1 1 = Real.exp t := by
        change (dilation (-(2 * t)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
        simp [coe_dilation, show -(-(2 * t) / 2) = t by ring]
      have e00 : k₁SL.1 0 0 = M.1 0 0 * Real.exp (-t) := by
        simp [hk_mul, Matrix.mul_apply, Fin.sum_univ_two, hD00, hD10]
      have e10 : k₁SL.1 1 0 = M.1 1 0 * Real.exp (-t) := by
        simp [hk_mul, Matrix.mul_apply, Fin.sum_univ_two, hD00, hD10]
      have e01 : k₁SL.1 0 1 = M.1 0 1 * Real.exp t := by
        simp [hk_mul, Matrix.mul_apply, Fin.sum_univ_two, hD01, hD11]
      have e11 : k₁SL.1 1 1 = M.1 1 1 * Real.exp t := by
        simp [hk_mul, Matrix.mul_apply, Fin.sum_univ_two, hD01, hD11]
      have hexp_t_sq : Real.exp t ^ 2 = lam₁ := by
        rw [← Real.exp_nat_mul]; simpa [show (2 : ℕ) * t = 2 * t by norm_num] using hexp_pos
      have hexp_mt_sq : Real.exp (-t) ^ 2 = lam₂ := by
        rw [← Real.exp_nat_mul]; simpa [show (2 : ℕ) * (-t) = -(2 * t) by norm_num] using hexp_neg
      refine mem_so2_of_col_orthonormal k₁SL ?_ ?_ ?_
      · rw [e00, e10]; calc _ = (M.1 0 0 ^ 2 + M.1 1 0 ^ 2) * Real.exp (-t) ^ 2 := by ring
          _ = 1 := by rw [hM_col0, hexp_mt_sq, hlam_prod]
      · rw [e01, e11]; calc _ = (M.1 0 1 ^ 2 + M.1 1 1 ^ 2) * Real.exp t ^ 2 := by ring
          _ = 1 := by rw [hM_col1, hexp_t_sq, mul_comm]; exact hlam_prod
      · rw [e00, e10, e01, e11]
        calc _ = (M.1 0 0 * M.1 0 1 + M.1 1 0 * M.1 1 1) * (Real.exp (-t) * Real.exp t) := by ring
          _ = 0 := by rw [hM_orth, zero_mul]
    refine ⟨⟨k₁SL.1, hk₁_mem⟩, k₂, t, ht_nonneg, ?_, hfrob_formula.symm⟩
    have hk₁_eq : toSL ⟨k₁SL.1, hk₁_mem⟩ = M * D⁻¹ := by
      ext i j; rfl
    rw [hk₁_eq]; dsimp only [D, M, toSL]; group

/-- Compactness of every Frobenius sublevel set `{g : SL(2, ℝ) | frobNormSq g ≤ R}` in
`SL(2, ℝ)`. -/
theorem isCompact_frobNormSq_le (R : ℝ) :
    IsCompact {g : SL(2, ℝ) | frobNormSq g ≤ R} := by
  have : CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    PaperLib.Matrix.SpecialOrthogonalGroup.compactSpace_fin_two
  let T : ℝ := Real.log (max R 1) / 2
  let Φ : Matrix.specialOrthogonalGroup (Fin 2) ℝ × ℝ ×
      Matrix.specialOrthogonalGroup (Fin 2) ℝ → SL(2, ℝ) :=
    fun p ↦ PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup p.1 * dilation (2 * p.2.1) *
      PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup p.2.2
  have hcont_dil : Continuous (fun s : ℝ ↦ dilation s) := by
    refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
    change Continuous (fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) i j)
    fin_cases i <;> fin_cases j <;> simp only [coe_dilation, Matrix.of_apply]
    · continuity
    · exact continuous_const
    · exact continuous_const
    · continuity
  have hcont_Φ : Continuous Φ :=
    ((PaperLib.Matrix.SpecialOrthogonalGroup.continuous_toSpecialLinearGroup.comp
        continuous_fst).mul
      (hcont_dil.comp (continuous_const.mul (continuous_fst.comp continuous_snd)))).mul
      (PaperLib.Matrix.SpecialOrthogonalGroup.continuous_toSpecialLinearGroup.comp
        (continuous_snd.comp continuous_snd))
  have hK_compact : IsCompact (Set.univ ×ˢ (Set.Icc 0 T ×ˢ Set.univ) :
      Set (Matrix.specialOrthogonalGroup (Fin 2) ℝ × ℝ ×
        Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_univ)
  refine (hK_compact.image hcont_Φ).of_isClosed_subset
    (isClosed_le continuous_frobNormSq continuous_const) ?_
  intro g hg
  change frobNormSq g ≤ R at hg
  rcases cartanDecomp g with ⟨k₁, k₂, t, ht_nonneg, hdecomp, hfrob⟩
  have hexp_le : Real.exp (2 * t) ≤ max R 1 := by
    have hpos : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
    exact (show Real.exp (2 * t) ≤ R by linarith [hfrob, hg]).trans (le_max_left R 1)
  have ht_le : t ≤ T := by
    have h2t : 2 * t ≤ Real.log (max R 1) := (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le
    dsimp only [T]; linarith
  exact ⟨(k₁, t, k₂), ⟨trivial, ⟨ht_nonneg, ht_le⟩, trivial⟩, hdecomp.symm⟩

/-- The Frobenius squared norm tends to `+∞` along the cocompact filter of `SL(2, ℝ)`. -/
theorem tendsto_frobNormSq_cocompact : Tendsto frobNormSq (cocompact SL(2, ℝ)) atTop := by
  refine tendsto_atTop.mpr fun R ↦ ?_
  refine mem_of_superset (isCompact_frobNormSq_le R).compl_mem_cocompact fun g hg ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hg
  exact hg.le

end PaperLib.Matrix.SpecialLinearGroup

/-! ### 4. Howe–Moore mixing and Moore ergodicity for `SL(2, ℝ)` -/

namespace PaperLib.ContRepresentation

open _root_.ContRepresentation

private noncomputable def sl2UpperUnipotent (s : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else s) else (if j = 0 then 0 else 1),
    by simp [Matrix.det_fin_two]⟩

private lemma sl2UpperUnipotent_coe (s : ℝ) (i j : Fin 2) :
    (sl2UpperUnipotent s : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if i = 0 then (if j = 0 then 1 else s) else (if j = 0 then 0 else 1) :=
  rfl

private lemma sl2UpperUnipotent_inv (s : ℝ) :
    (sl2UpperUnipotent s)⁻¹ = sl2UpperUnipotent (-s) := by
  refine inv_eq_iff_mul_eq_one.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sl2UpperUnipotent_coe]

private noncomputable def sl2LowerUnipotent (s : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then s else 1),
    by simp [Matrix.det_fin_two]⟩

private lemma sl2LowerUnipotent_coe (s : ℝ) (i j : Fin 2) :
    (sl2LowerUnipotent s : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then s else 1) :=
  rfl

private noncomputable def sl2Weyl : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0),
    by simp [Matrix.det_fin_two]⟩

private lemma sl2Weyl_coe (i j : Fin 2) :
    (sl2Weyl : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0) :=
  rfl

private lemma sl2Weyl_eq_unip :
    sl2Weyl = sl2LowerUnipotent 1 * sl2UpperUnipotent (-1) * sl2LowerUnipotent 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Weyl_coe,
      sl2LowerUnipotent_coe, sl2UpperUnipotent_coe]

private lemma tendsto_sl2LowerUnipotent_one :
    Tendsto sl2LowerUnipotent (𝓝 0) (𝓝 1) := by
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · simp [sl2LowerUnipotent_coe]
  · simp [sl2LowerUnipotent_coe]
  · suffices h : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) by
      simpa [sl2LowerUnipotent_coe] using h
    exact tendsto_id
  · simp [sl2LowerUnipotent_coe]

private lemma IsUnitary.apply_eq_self_of_inner_eq_self {𝕜 G H : Type*} [RCLike 𝕜]
    [Group G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {π : ContRepresentation 𝕜 G H} (hunit : π.IsUnitary) {g : G} {w : H}
    (hinner : ⟪π g w, w⟫_𝕜 = ⟪w, w⟫_𝕜) : π g w = w := by
  have hsub : ⟪π g w - w, π g w - w⟫_𝕜 = 0 := by
    have hconj : ⟪w, π g w⟫_𝕜 = ⟪w, w⟫_𝕜 := by
      rw [← inner_conj_symm, hinner, inner_self_eq_norm_sq_to_K]; simp
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hunit.inner_map_map, hinner, hconj]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

private lemma sl2_unipotent_invariants_eq_full_invariants {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {π : ContRepresentation 𝕜 SL(2, ℝ) H} (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {w : H} (hw : ∀ s : ℝ, π (sl2UpperUnipotent s) w = w) :
    w ∈ π.invariants := by
  have hw_unip_inv : ∀ s : ℝ, π (sl2UpperUnipotent s)⁻¹ w = w := fun s ↦ by
    rw [sl2UpperUnipotent_inv]; exact hw (-s)
  have hinner_conj_unip : ∀ (g : SL(2, ℝ)) (s₁ s₂ : ℝ),
      ⟪π (sl2UpperUnipotent s₁ * g * sl2UpperUnipotent s₂) w, w⟫_𝕜 = ⟪π g w, w⟫_𝕜 :=
    fun g s₁ s₂ ↦ by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hw s₂,
        hunit.inner_map_left (sl2UpperUnipotent s₁), hw_unip_inv s₁]
  have hw_dil : ∀ r : ℝ, π (Matrix.SpecialLinearGroup.dilation (2 * r)) w = w := by
    intro r
    let M : ℕ → SL(2, ℝ) := fun n ↦
      ⟨Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then Real.exp r else 0)
          else (if j = 0 then (1 : ℝ) / ((n : ℝ) + 1) else Real.exp (-r)),
        by simp [Matrix.det_fin_two, Real.exp_neg]⟩
    have hM_coe : ∀ n (i j : Fin 2), (M n : Matrix (Fin 2) (Fin 2) ℝ) i j =
        if i = 0 then (if j = 0 then Real.exp r else 0)
        else (if j = 0 then (1 : ℝ) / ((n : ℝ) + 1) else Real.exp (-r)) := fun _ _ _ ↦ rfl
    have hM_eq : ∀ n : ℕ,
        M n = sl2UpperUnipotent ((Real.exp r - 1) * ((n : ℝ) + 1)) *
          sl2LowerUnipotent ((1 : ℝ) / ((n : ℝ) + 1)) *
          sl2UpperUnipotent ((Real.exp (-r) - 1) * ((n : ℝ) + 1)) := by
      intro n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hM_coe, Matrix.mul_apply, Fin.sum_univ_two, sl2UpperUnipotent_coe,
          sl2LowerUnipotent_coe, Real.exp_neg] <;>
        field_simp [hn] <;> ring
    have hM_lim : Tendsto M atTop (𝓝 (Matrix.SpecialLinearGroup.dilation (2 * r))) := by
      refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
      fin_cases i <;> fin_cases j <;>
        simp [hM_coe, Matrix.SpecialLinearGroup.coe_dilation, show (2 * r) / 2 = r by ring]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hL_lim : Tendsto (fun n : ℕ ↦ sl2LowerUnipotent ((1 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 1) :=
      tendsto_sl2LowerUnipotent_one.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq_seq : (fun n : ℕ ↦ ⟪π (M n) w, w⟫_𝕜) =
        fun n : ℕ ↦ ⟪π (sl2LowerUnipotent ((1 : ℝ) / ((n : ℝ) + 1))) w, w⟫_𝕜 := by
      ext n; rw [hM_eq n]; exact hinner_conj_unip _ _ _
    have hcont_inner : Continuous (fun g : SL(2, ℝ) ↦ ⟪π g w, w⟫_𝕜) :=
      (hsc.continuous_apply w).inner continuous_const
    have hlhs : Tendsto (fun n : ℕ ↦ ⟪π (M n) w, w⟫_𝕜) atTop
        (𝓝 ⟪π (Matrix.SpecialLinearGroup.dilation (2 * r)) w, w⟫_𝕜) :=
      (hcont_inner.tendsto _).comp hM_lim
    have hrhs : Tendsto (fun n : ℕ ↦ ⟪π (sl2LowerUnipotent ((1 : ℝ) / ((n : ℝ) + 1))) w, w⟫_𝕜)
        atTop (𝓝 ⟪w, w⟫_𝕜) := by
      simpa only [Function.comp_def, map_one, one_apply_eq_self] using
        (hcont_inner.tendsto 1).comp hL_lim
    rw [heq_seq] at hlhs
    exact IsUnitary.apply_eq_self_of_inner_eq_self hunit (tendsto_nhds_unique hlhs hrhs)
  have hw_lower : ∀ t : ℝ, π (sl2LowerUnipotent t) w = w := by
    intro t
    let L : ℕ → SL(2, ℝ) := fun n ↦
      Matrix.SpecialLinearGroup.dilation (2 * (n : ℝ)) * sl2LowerUnipotent t *
        Matrix.SpecialLinearGroup.dilation (-(2 * (n : ℝ)))
    have hL_eq : ∀ n : ℕ, L n = sl2LowerUnipotent (Real.exp (-(2 * (n : ℝ))) * t) := fun n ↦ by
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
      have hcoe : ∀ (s : ℝ) (i j : Fin 2), sl2LowerUnipotent s i j =
          if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then s else 1) :=
        fun _ _ _ ↦ rfl
      fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.SpecialLinearGroup.dilation_conj_apply_zero_zero,
          Matrix.SpecialLinearGroup.dilation_conj_apply_zero_one,
          Matrix.SpecialLinearGroup.dilation_conj_apply_one_zero,
          Matrix.SpecialLinearGroup.dilation_conj_apply_one_one, hcoe]
    have hL_lim : Tendsto L atTop (𝓝 1) := by
      rw [funext hL_eq]
      refine tendsto_sl2LowerUnipotent_one.comp ?_
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * (n : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
      simpa using hexp.mul_const t
    have heq_seq : (fun n : ℕ ↦ ⟪π (L n) w, w⟫_𝕜) =
        fun _ ↦ ⟪π (sl2LowerUnipotent t) w, w⟫_𝕜 := by
      ext n; dsimp only [L]
      have hneg : π (Matrix.SpecialLinearGroup.dilation (-(2 * (n : ℝ)))) w = w := by
        simpa [mul_neg] using hw_dil (-(n : ℝ))
      have hinv_dil : (Matrix.SpecialLinearGroup.dilation (2 * (n : ℝ)))⁻¹ =
          Matrix.SpecialLinearGroup.dilation (-(2 * (n : ℝ))) :=
        Matrix.SpecialLinearGroup.dilation_inv _
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hneg,
        hunit.inner_map_left, hinv_dil, hneg]
    have hcont_inner : Continuous (fun g : SL(2, ℝ) ↦ ⟪π g w, w⟫_𝕜) :=
      (hsc.continuous_apply w).inner continuous_const
    have hlhs : Tendsto (fun n : ℕ ↦ ⟪π (L n) w, w⟫_𝕜) atTop (𝓝 ⟪w, w⟫_𝕜) := by
      simpa only [Function.comp_def, map_one, one_apply_eq_self] using
        (hcont_inner.tendsto 1).comp hL_lim
    rw [heq_seq] at hlhs
    exact IsUnitary.apply_eq_self_of_inner_eq_self hunit (tendsto_const_nhds_iff.mp hlhs)
  have hw_weyl : π sl2Weyl w = w := by
    rw [sl2Weyl_eq_unip, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hw_lower 1, hw (-1), hw_lower 1]
  let negSL : SL(2, ℝ) → SL(2, ℝ) := fun g ↦
    ⟨-g.1, by simp [Matrix.det_fin_two, g.fin_two_mul_sub_mul_eq_one]⟩
  have hweyl_sq : ∀ g : SL(2, ℝ), sl2Weyl * (sl2Weyl * g) = negSL g := fun g ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Weyl_coe, negSL]
  have hneg_neg : ∀ g : SL(2, ℝ), negSL (negSL g) = g := fun g ↦ by ext i j; simp [negSL]
  have hweyl_fourth : ∀ g : SL(2, ℝ),
      sl2Weyl * (sl2Weyl * (sl2Weyl * (sl2Weyl * g))) = g := fun g ↦ by
    rw [hweyl_sq, hweyl_sq, hneg_neg]
  have hw_pos : ∀ g : SL(2, ℝ), 0 < g.1 0 0 → π g w = w := by
    intro g hg00
    have hfac : g = sl2LowerUnipotent (g.1 1 0 / g.1 0 0) *
        Matrix.SpecialLinearGroup.dilation (2 * Real.log (g.1 0 0)) *
        sl2UpperUnipotent (g.1 0 1 / g.1 0 0) := by
      have hdet := g.fin_two_mul_sub_mul_eq_one
      have hne : g.1 0 0 ≠ 0 := hg00.ne'
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sl2LowerUnipotent_coe, sl2UpperUnipotent_coe,
          Matrix.SpecialLinearGroup.coe_dilation,
          show (2 * Real.log (g.1 0 0)) / 2 = Real.log (g.1 0 0) by ring,
          Real.exp_neg, Real.exp_log hg00] <;>
        field_simp [hne]; linarith
    rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hw _, hw_dil _, hw_lower _]
  have hw_nz : ∀ g : SL(2, ℝ), g.1 0 0 ≠ 0 → π g w = w := by
    intro g hg00
    rcases lt_or_gt_of_ne hg00 with hlt | hgt
    · have hneg_pos : 0 < (negSL g).1 0 0 := by change 0 < -g.1 0 0; linarith
      have hg_eq : g = sl2Weyl * (sl2Weyl * negSL g) := by
        rw [hweyl_sq, hneg_neg]
      rw [hg_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hw_pos _ hneg_pos,
        hw_weyl, hw_weyl]
    · exact hw_pos g hgt
  simp only [ContRepresentation.mem_invariants]; intro g
  by_cases hg00 : g.1 0 0 = 0
  · have h10 : g.1 1 0 ≠ 0 := by
      have hdet := g.fin_two_mul_sub_mul_eq_one
      intro h0; rw [hg00, h0] at hdet; norm_num at hdet
    have hwg00 : (sl2Weyl * g).1 0 0 ≠ 0 := by
      change (sl2Weyl.1 * g.1) 0 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sl2Weyl_coe]
    have hg_eq : g = sl2Weyl * (sl2Weyl * (sl2Weyl * (sl2Weyl * g))) := (hweyl_fourth g).symm
    rw [hg_eq, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      hw_nz (sl2Weyl * g) hwg00, hw_weyl, hw_weyl, hw_weyl]
  · exact hw_nz g hg00

private lemma apply_eq_self_of_tendsto_weak_dilation_atTop {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {π : ContRepresentation 𝕜 SL(2, ℝ) H} (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {v w : H}
    (hw : Tendsto (fun n : ℕ ↦
      toWeakSpace 𝕜 H (π (Matrix.SpecialLinearGroup.dilation (2 * t n)) v))
      atTop (𝓝 (toWeakSpace 𝕜 H w))) :
    w ∈ π.invariants := by
  refine sl2_unipotent_invariants_eq_full_invariants hunit hsc fun s ↦ ?_
  let g : ℕ → SL(2, ℝ) := fun n ↦ Matrix.SpecialLinearGroup.dilation (-(2 * t n))
  have hg_inv : ∀ n : ℕ, (g n)⁻¹ = Matrix.SpecialLinearGroup.dilation (2 * t n) := fun n ↦ by
    dsimp only [g]; rw [Matrix.SpecialLinearGroup.dilation_inv, neg_neg]
  have hw' : Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 H (π (g n)⁻¹ v)) atTop (𝓝 (toWeakSpace 𝕜 H w)) := by
    simpa only [hg_inv] using hw
  have hu : Tendsto (fun n : ℕ ↦ g n * sl2UpperUnipotent s * (g n)⁻¹) atTop (𝓝 1) := by
    have hconj : ∀ n : ℕ, g n * sl2UpperUnipotent s * (g n)⁻¹ =
        sl2UpperUnipotent (Real.exp (-(2 * t n)) * s) := fun n ↦ by
      have hmul : g n * sl2UpperUnipotent s * (g n)⁻¹ =
          Matrix.SpecialLinearGroup.dilation (-(2 * t n)) * sl2UpperUnipotent s *
            Matrix.SpecialLinearGroup.dilation (-(-(2 * t n))) := by
        dsimp only [g]
        rw [Matrix.SpecialLinearGroup.dilation_inv]
      rw [hmul]
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
      have hcoe : ∀ (u : ℝ) (i j : Fin 2), sl2UpperUnipotent u i j =
          if i = 0 then (if j = 0 then 1 else u) else (if j = 0 then 0 else 1) :=
        fun _ _ _ ↦ rfl
      fin_cases i <;> fin_cases j
      · exact (Matrix.SpecialLinearGroup.dilation_conj_apply_zero_zero
          (-(2 * t n)) (sl2UpperUnipotent s)).trans (by simp [hcoe])
      · exact (Matrix.SpecialLinearGroup.dilation_conj_apply_zero_one
          (-(2 * t n)) (sl2UpperUnipotent s)).trans (by simp [hcoe])
      · exact (Matrix.SpecialLinearGroup.dilation_conj_apply_one_zero
          (-(2 * t n)) (sl2UpperUnipotent s)).trans (by simp [hcoe])
      · exact (Matrix.SpecialLinearGroup.dilation_conj_apply_one_one
          (-(2 * t n)) (sl2UpperUnipotent s)).trans (by simp [hcoe])
    have hupper_lim : Tendsto sl2UpperUnipotent (𝓝 0) (𝓝 1) := by
      refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
      fin_cases i <;> fin_cases j
      · simp [sl2UpperUnipotent_coe]
      · suffices h : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) by
          simpa [sl2UpperUnipotent_coe] using h
        exact tendsto_id
      · simp [sl2UpperUnipotent_coe]
      · simp [sl2UpperUnipotent_coe]
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * t n)) * s) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * t n))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop (by norm_num)))
      simpa using h0.mul_const s
    simpa only [hconj, Function.comp_def] using hupper_lim.comp hexp
  exact IsUnitary.apply_eq_self_of_tendsto_weak_conj hunit hsc hw' hu

/-- **Howe–Moore strong mixing along `cocompact SL(2, ℝ)`** for strongly continuous unitary
representations without nonzero invariant vectors on arbitrary `[RCLike 𝕜]` Hilbert spaces. -/
theorem sl2_isStronglyMixingAlong_cocompact {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {π : ContRepresentation 𝕜 SL(2, ℝ) H}
    (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous) (hinv : π.invariants = ⊥) :
    π.IsStronglyMixingAlong (cocompact SL(2, ℝ)) := by
  rw [isStronglyMixingAlong_iff]
  intro ξ η; by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hex_seq : ∀ n : ℕ, ∃ g : SL(2, ℝ),
      (n : ℝ) ≤ PaperLib.Matrix.SpecialLinearGroup.frobNormSq g ∧ ε ≤ ‖⟪π g ξ, η⟫_𝕜‖ := by
    intro n
    rcases (hfreq.and_eventually
      (PaperLib.Matrix.SpecialLinearGroup.tendsto_frobNormSq_cocompact
        (eventually_ge_atTop (n : ℝ)))).exists with ⟨g, hgε, hgn⟩
    exact ⟨g, hgn, by simpa [dist_zero_right] using hgε⟩
  choose g hg_frob hg_eps using hex_seq
  choose k₁ k₂ t ht_nonneg hg_cartan hfrob_eq using fun n ↦
    PaperLib.Matrix.SpecialLinearGroup.cartanDecomp (g n)
  choose θ₁ hθ₁_mem using fun n ↦
    (_root_.Matrix.SpecialOrthogonalGroup.existsUnique_so2Rotation_Ico (k₁ n)).exists
  choose θ₂ hθ₂_mem using fun n ↦
    (_root_.Matrix.SpecialOrthogonalGroup.existsUnique_so2Rotation_Ico (k₂ n)).exists
  obtain ⟨θ₁₀, _, φ₁, hφ₁_mono, hθ₁_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ Set.Ico_subset_Icc_self (hθ₁_mem n).1)
  obtain ⟨θ₂₀, _, φ₂, hφ₂_mono, hθ₂_lim⟩ := isCompact_Icc.tendsto_subseq
    fun n ↦ Set.Ico_subset_Icc_self (hθ₂_mem (φ₁ n)).1
  let k₁₀ := _root_.Matrix.SpecialOrthogonalGroup.so2Rotation θ₁₀
  let k₂₀ := _root_.Matrix.SpecialOrthogonalGroup.so2Rotation θ₂₀
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hk₁_sub : Tendsto (fun n ↦ k₁ (φ n)) atTop (𝓝 k₁₀) := by
    have hk1 : ∀ n, k₁ n = _root_.Matrix.SpecialOrthogonalGroup.so2Rotation (θ₁ n) :=
      fun n ↦ (hθ₁_mem n).2.symm
    simp_rw [hk1]
    exact (_root_.Matrix.SpecialOrthogonalGroup.continuous_so2Rotation.tendsto θ₁₀).comp
      (hθ₁_lim.comp hφ₂_mono.tendsto_atTop)
  have hk₂_sub : Tendsto (fun n ↦ k₂ (φ n)) atTop (𝓝 k₂₀) := by
    have hk2 : ∀ n, k₂ n = _root_.Matrix.SpecialOrthogonalGroup.so2Rotation (θ₂ n) :=
      fun n ↦ (hθ₂_mem n).2.symm
    simp_rw [hk2]
    exact (_root_.Matrix.SpecialOrthogonalGroup.continuous_so2Rotation.tendsto θ₂₀).comp hθ₂_lim
  let toSL := PaperLib.Matrix.SpecialOrthogonalGroup.toSpecialLinearGroup
  let v₀ : H := π (toSL k₂₀) ξ
  let x : ℕ → H := fun n ↦ π (Matrix.SpecialLinearGroup.dilation (2 * t (φ n))) v₀
  have hx_ball : ∀ n, x n ∈ Metric.closedBall (0 : H) ‖v₀‖ := fun n ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right, x, hunit.norm_map, le_rfl]
  obtain ⟨_, ⟨w, _, rfl⟩, ψ, hψ_mono, hw_lim⟩ :=
    (PaperLib.InnerProductSpace.isSeqCompact_closedBall_weakSpace 𝕜 H ‖v₀‖)
      (fun n ↦ ⟨x n, hx_ball n, rfl⟩)
  have ht_lim : Tendsto (fun n ↦ t (φ (ψ n))) atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (2 * M) + 1)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (((hφ₁_mono.comp hφ₂_mono |>.comp hψ_mono).tendsto_atTop).eventually_ge_atTop N)
    refine eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    have hgeN : (N : ℝ) ≤ PaperLib.Matrix.SpecialLinearGroup.frobNormSq (g (φ (ψ n))) :=
      le_trans (Nat.cast_le.mpr (hK n hn)) (hg_frob (φ (ψ n)))
    have hexp_neg_lt1 : Real.exp (-(2 * t (φ (ψ n)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [ht_nonneg (φ (ψ n))])
    have hexp_ge : Real.exp (2 * M) ≤ Real.exp (2 * t (φ (ψ n))) := by
      linarith [hfrob_eq (φ (ψ n))]
    linarith [Real.exp_le_exp.mp hexp_ge]
  have hw_inv : w ∈ π.invariants :=
    apply_eq_self_of_tendsto_weak_dilation_atTop hunit hsc ht_lim hw_lim
  have hw0 : w = 0 := by rw [hinv] at hw_inv; exact hw_inv
  have hmid_lim : Tendsto (fun n ↦
      ⟪π (toSL k₁₀ * Matrix.SpecialLinearGroup.dilation (2 * t (φ (ψ n))) *
          toSL k₂₀) ξ, η⟫_𝕜) atTop (𝓝 0) := by
    have heq : (fun n ↦
        ⟪π (toSL k₁₀ * Matrix.SpecialLinearGroup.dilation (2 * t (φ (ψ n))) *
            toSL k₂₀) ξ, η⟫_𝕜) =
        fun n ↦ starRingEnd 𝕜 ⟪π (toSL k₁₀)⁻¹ η, x (ψ n)⟫_𝕜 := by
      ext n; dsimp only [x]
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        hunit.inner_map_left (toSL k₁₀)]
      exact (inner_conj_symm _ _).symm
    have hdual : Tendsto (fun n ↦ ⟪π (toSL k₁₀)⁻¹ η, x (ψ n)⟫_𝕜) atTop
        (𝓝 ⟪π (toSL k₁₀)⁻¹ η, w⟫_𝕜) := by
      simpa [_root_.InnerProductSpace.toDual_apply_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim
          (_root_.InnerProductSpace.toDual 𝕜 H (π (toSL k₁₀)⁻¹ η))
    rw [hw0, inner_zero_right] at hdual
    rw [heq]; simpa [Function.comp_def] using (RCLike.continuous_conj.tendsto 0).comp hdual
  have hdiff_lim : Tendsto (fun n ↦
      ‖⟪π (g (φ (ψ n))) ξ, η⟫_𝕜 -
        ⟪π (toSL k₁₀ * Matrix.SpecialLinearGroup.dilation (2 * t (φ (ψ n))) *
          toSL k₂₀) ξ, η⟫_𝕜‖) atTop (𝓝 0) := by
    let sₙ : ℕ → SL(2, ℝ) := fun n ↦ toSL (k₁ (φ (ψ n))) * (toSL k₁₀)⁻¹
    let tₙ : ℕ → SL(2, ℝ) := fun n ↦ (toSL k₂₀)⁻¹ * toSL (k₂ (φ (ψ n)))
    have hs_lim : Tendsto sₙ atTop (𝓝 1) := by
      have h1 :=
        (PaperLib.Matrix.SpecialOrthogonalGroup.continuous_toSpecialLinearGroup.tendsto k₁₀).comp
          (hk₁_sub.comp hψ_mono.tendsto_atTop)
      simpa [sₙ, toSL, Function.comp_def] using h1.mul_const (toSL k₁₀)⁻¹
    have ht_lim' : Tendsto tₙ atTop (𝓝 1) := by
      have h2 :=
        (PaperLib.Matrix.SpecialOrthogonalGroup.continuous_toSpecialLinearGroup.tendsto k₂₀).comp
          (hk₂_sub.comp hψ_mono.tendsto_atTop)
      simpa [tₙ, toSL, Function.comp_def] using h2.const_mul (toSL k₂₀)⁻¹
    have hb1 : Tendsto (fun n ↦ ‖π (tₙ n) ξ - ξ‖ * ‖η‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((((hsc.continuous_apply ξ).sub (continuous_const (y := ξ))).norm.tendsto 1).comp
          ht_lim').mul_const ‖η‖
    have hb2 : Tendsto (fun n ↦ ‖ξ‖ * ‖π (sₙ n)⁻¹ η - η‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((((hsc.continuous_apply η).sub (continuous_const (y := η))).norm.tendsto 1).comp
          (by simpa using hs_lim.inv)).const_mul ‖ξ‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hb1.add hb2)
    have hg_eq : g (φ (ψ n)) = sₙ n * (toSL k₁₀ *
        Matrix.SpecialLinearGroup.dilation (2 * t (φ (ψ n))) * toSL k₂₀) * tₙ n := by
      rw [hg_cartan (φ (ψ n))]; dsimp only [sₙ, tₙ, toSL]; group
    rw [hg_eq]; exact hunit.norm_inner_mul_mul_sub_le _ _ _ ξ η
  have hmain_lim : Tendsto (fun n ↦ ⟪π (g (φ (ψ n))) ξ, η⟫_𝕜) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim).add hmid_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hmain_lim ε hε)
  have hlt := hN N le_rfl
  rw [dist_zero_right] at hlt
  linarith [hg_eps (φ (ψ N))]

/-- **Howe–Moore `C₀` matrix-coefficient decay along `cocompact SL(2, ℝ)`** for strongly
continuous unitary representations without nonzero invariant vectors. -/
theorem sl2_isC0Along_cocompact {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {π : ContRepresentation 𝕜 SL(2, ℝ) H}
    (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous) (hinv : π.invariants = ⊥) :
    π.IsC0Along (cocompact SL(2, ℝ)) :=
  (isStronglyMixingAlong_iff_isC0Along π (cocompact SL(2, ℝ))).mp
    (sl2_isStronglyMixingAlong_cocompact hunit hsc hinv)

/-- **Moore's ergodicity / invariant-free restriction corollary**: under a strongly continuous
unitary `SL(2, ℝ)` representation with `π.invariants = ⊥`, any subgroup `S ≤ SL(2, ℝ)` unbounded
in Frobenius norm has `(π.restrict S.subtype).invariants = ⊥`. -/
theorem sl2_invariants_restrict_eq_bot_of_unbounded_frobNormSq {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {π : ContRepresentation 𝕜 SL(2, ℝ) H}
    (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous) (hinv : π.invariants = ⊥)
    {S : Subgroup SL(2, ℝ)}
    (hunbdd : ∀ R : ℝ, ∃ s ∈ S, R ≤ PaperLib.Matrix.SpecialLinearGroup.frobNormSq s) :
    (π.restrict S.subtype).invariants = ⊥ := by
  ext v; simp only [ContRepresentation.mem_invariants, Submodule.mem_bot]
  constructor
  · intro hv
    choose s hsS hs_frob using fun n : ℕ ↦ hunbdd (n : ℝ)
    have hs_tend : Tendsto s atTop (cocompact SL(2, ℝ)) := by
      refine Filter.tendsto_def.mpr fun U hU ↦ ?_
      obtain ⟨K, hK, hKU⟩ := Filter.mem_cocompact.mp hU
      obtain ⟨M, hM⟩ :=
        (hK.image PaperLib.Matrix.SpecialLinearGroup.continuous_frobNormSq).bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ hKU ?_⟩
      change s n ∉ K
      intro hsn
      have h1 : PaperLib.Matrix.SpecialLinearGroup.frobNormSq (s n) ≤ M :=
        hM (Set.mem_image_of_mem _ hsn)
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hs_frob n]
    have hmix := ((isStronglyMixingAlong_iff π (cocompact SL(2, ℝ))).mp
      (sl2_isStronglyMixingAlong_cocompact hunit hsc hinv) v v).comp hs_tend
    have hconst : ((fun g : SL(2, ℝ) ↦ ⟪π g v, v⟫_𝕜) ∘ s) = fun _ ↦ ⟪v, v⟫_𝕜 := by
      ext n
      have hvn := hv ⟨s n, hsS n⟩
      change π (s n) v = v at hvn
      dsimp only [Function.comp_def]
      rw [hvn]
    rw [hconst] at hmix
    exact inner_self_eq_zero.mp (tendsto_const_nhds_iff.mp hmix)
  · rintro rfl _; simp

/-! ### 5. Koopman representation of `SL(2, ℝ)` on `L²(ℝ²)` and pure witness -/

private lemma continuous_mulVec_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun x : Fin 2 → ℝ ↦ A.mulVec x) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> continuity

private lemma sl2_inv_mulVec_measurePreserving (g : SL(2, ℝ)) :
    MeasurePreserving (fun x : Fin 2 → ℝ ↦ g⁻¹.1.mulVec x)
      (volume : Measure (Fin 2 → ℝ)) volume :=
  ⟨(continuous_mulVec_fin2 g⁻¹.1).measurable, Dynamics.map_mulVec_volume g⁻¹⟩

/-- Unitary Koopman representation of `SL(2, ℝ)` on `L²(ℝ²)` given by
`(sl2KoopmanRep 𝕜 g f) x = f (g⁻¹ x)`. -/
noncomputable def sl2KoopmanRep (𝕜 : Type*) [RCLike 𝕜] :
    ContRepresentation 𝕜 SL(2, ℝ) (Lp 𝕜 2 (volume : Measure (Fin 2 → ℝ))) where
  toMonoidHom :=
    { toFun := fun g ↦
        (Lp.compMeasurePreservingₗᵢ 𝕜 (fun x : Fin 2 → ℝ ↦ g⁻¹.1.mulVec x)
          (sl2_inv_mulVec_measurePreserving g)).toContinuousLinearMap
      map_one' := by
        ext1 f
        exact Lp.ext ((Lp.coeFn_compMeasurePreserving f
          (sl2_inv_mulVec_measurePreserving 1)).trans (ae_of_all _ fun x ↦ by simp))
      map_mul' := fun g h ↦ by
        ext1 f
        have h1 := Lp.coeFn_compMeasurePreserving f (sl2_inv_mulVec_measurePreserving (g * h))
        have h2 := Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (fun x : Fin 2 → ℝ ↦ h⁻¹.1.mulVec x)
            (sl2_inv_mulVec_measurePreserving h) f)
          (sl2_inv_mulVec_measurePreserving g)
        have h3 := (sl2_inv_mulVec_measurePreserving g).quasiMeasurePreserving.ae
          (Lp.coeFn_compMeasurePreserving f (sl2_inv_mulVec_measurePreserving h))
        refine Lp.ext (h1.trans (EventuallyEq.trans ?_ (h2.trans h3).symm))
        refine ae_of_all _ fun x ↦ congrArg f ?_
        rw [_root_.mul_inv_rev]; ext i
        change ((h⁻¹.1 * g⁻¹.1).mulVec x) i = (h⁻¹.1.mulVec (g⁻¹.1.mulVec x)) i
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring }

/-- Pointwise operator formula for `PaperLib.ContRepresentation.sl2KoopmanRep`. -/
@[simp] theorem sl2KoopmanRep_apply (𝕜 : Type*) [RCLike 𝕜] (g : SL(2, ℝ))
    (f : Lp 𝕜 2 (volume : Measure (Fin 2 → ℝ))) :
    sl2KoopmanRep 𝕜 g f =
      Lp.compMeasurePreserving (fun x : Fin 2 → ℝ ↦ g⁻¹.1.mulVec x)
        ⟨(Matrix.toLin' g⁻¹.1).continuous_of_finiteDimensional.measurable,
          Dynamics.map_mulVec_volume g⁻¹⟩ f := by
  rfl

theorem sl2KoopmanRep_coeFn (𝕜 : Type*) [RCLike 𝕜] (g : SL(2, ℝ))
    (f : Lp 𝕜 2 (volume : Measure (Fin 2 → ℝ))) :
    (sl2KoopmanRep 𝕜 g f : (Fin 2 → ℝ) → 𝕜) =ᵐ[volume] fun x ↦ f (g⁻¹.1.mulVec x) := by
  rw [sl2KoopmanRep_apply]
  exact Lp.coeFn_compMeasurePreserving f _

theorem isUnitary_sl2KoopmanRep (𝕜 : Type*) [RCLike 𝕜] :
    (sl2KoopmanRep 𝕜).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]; intro g f
  exact (Lp.compMeasurePreservingₗᵢ 𝕜 (fun x : Fin 2 → ℝ ↦ g⁻¹.1.mulVec x)
    (sl2_inv_mulVec_measurePreserving g)).norm_map f

theorem isJointlyContinuous_sl2KoopmanRep (𝕜 : Type*) [RCLike 𝕜] :
    (sl2KoopmanRep 𝕜).IsJointlyContinuous := by
  refine (isUnitary_sl2KoopmanRep 𝕜).isJointlyContinuous_of_continuousAt_one fun f ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hdense : DenseRange (CompactlySupportedContinuousMap.toLp 2
      (volume : Measure (Fin 2 → ℝ)) 𝕜 : C_c(Fin 2 → ℝ, 𝕜) → Lp 𝕜 2 volume) :=
    CompactlySupportedContinuousMap.denseRange_toLp (by norm_num) volume 𝕜
  obtain ⟨φLp, ⟨φ, hφ_eq⟩, hφ_dist⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_range ▸ Set.mem_univ f) (ε / 3) (by linarith)
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
  let R₀ : ℝ := max R 0 + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith [le_max_right R 0]
  let B : Set (Fin 2 → ℝ) := Metric.closedBall 0 (2 * R₀ + 1)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_lt_top : volume B < ⊤ := (isCompact_closedBall 0 (2 * R₀ + 1)).measure_lt_top
  let M : ℝ := (volume B).toReal ^ (1 / 2 : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := (ε / 3) / M
  have hη_pos : 0 < η := div_pos (by linarith) hM_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous) η hη_pos
  let ρ : ℝ := min (1 / 4) (δ / (4 * R₀ + 4))
  have hρ_pos : 0 < ρ := by positivity
  let U : Set SL(2, ℝ) :=
    {g : SL(2, ℝ) | ∀ i j : Fin 2, |g⁻¹.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ρ}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : SL(2, ℝ) | |g⁻¹.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ρ} by ext g; simp [U]]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt ?_ continuous_const
    have hinv : Continuous (fun g : SL(2, ℝ) ↦ g⁻¹) := continuous_inv
    have hval : Continuous (fun g : SL(2, ℝ) ↦ g.1) := continuous_subtype_val
    exact (((continuous_apply_apply i j).comp (hval.comp hinv)).sub continuous_const).abs
  have h1_mem : (1 : SL(2, ℝ)) ∈ U := fun i j ↦ by simpa [inv_one] using hρ_pos
  refine Filter.mem_of_superset (hU_open.mem_nhds h1_mem) fun g hgU ↦ ?_
  have hd1 : dist (sl2KoopmanRep 𝕜 g f) (sl2KoopmanRep 𝕜 g φLp) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (isUnitary_sl2KoopmanRep 𝕜).norm_map, ← dist_eq_norm]
    exact hφ_dist
  have hd3 : dist φLp f < ε / 3 := by rw [dist_comm]; exact hφ_dist
  have hnorm_diff : ∀ x : Fin 2 → ℝ, ‖g⁻¹.1.mulVec x - x‖ ≤ 2 * ρ * ‖x‖ := by
    intro x; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    let A : Matrix (Fin 2) (Fin 2) ℝ := g⁻¹.1
    have hsub : (A.mulVec x - x) i =
        ∑ j : Fin 2, (A i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * x j := by
      rw [Pi.sub_apply]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring
    change |(A.mulVec x - x) i| ≤ 2 * ρ * ‖x‖
    rw [hsub]
    calc |∑ j : Fin 2, (A i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * x j|
        ≤ ∑ j : Fin 2, |A i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| * ‖x j‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin 2, ρ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hgU i j).le (norm_le_pi_norm x j) (norm_nonneg _) hρ_pos.le
      _ = 2 * ρ * ‖x‖ := by simp; ring
  have hpointwise : ∀ x : Fin 2 → ℝ, ‖φ (g⁻¹.1.mulVec x) - φ x‖ ≤ B.indicator (fun _ ↦ η) x := by
    intro x; by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      have hx_norm : ‖x‖ ≤ 2 * R₀ + 1 := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have hdist_small : dist (g⁻¹.1.mulVec x) x < δ := by
        rw [dist_eq_norm]
        have hρ_le : ρ ≤ δ / (4 * R₀ + 4) := min_le_right _ _
        calc ‖g⁻¹.1.mulVec x - x‖ ≤ 2 * ρ * ‖x‖ := hnorm_diff x
          _ ≤ 2 * (δ / (4 * R₀ + 4)) * (2 * R₀ + 1) := by gcongr
          _ = δ * ((4 * R₀ + 2) / (4 * R₀ + 4)) := by ring
          _ < δ := by
              have hpos_den : 0 < 4 * R₀ + 4 := by linarith
              nlinarith [show (4 * R₀ + 2) / (4 * R₀ + 4) < 1 by rw [div_lt_one hpos_den]; linarith]
      rw [← dist_eq_norm]; exact (hδ hdist_small).le
    · rw [Set.indicator_of_notMem hxB]
      have hx_gt : 2 * R₀ + 1 < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxB
      have hx_out : x ∉ tsupport (φ : (Fin 2 → ℝ) → 𝕜) := fun hxK ↦ by
        have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
        linarith [le_max_left R 0]
      have hgx_out : g⁻¹.1.mulVec x ∉ tsupport (φ : (Fin 2 → ℝ) → 𝕜) := fun hgxK ↦ by
        let y : Fin 2 → ℝ := g⁻¹.1.mulVec x
        have h1 : ‖y‖ ≤ R := by simpa [y, Metric.mem_closedBall, dist_zero_right] using hR hgxK
        have hdiff_le : ‖y - x‖ ≤ (1 / 2) * ‖x‖ :=
          (hnorm_diff x).trans (by have : ρ ≤ 1 / 4 := min_le_left _ _; nlinarith [norm_nonneg x])
        have hnorm_lb : (1 / 2) * ‖x‖ ≤ ‖y‖ := by
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            simpa [add_comm] using norm_le_norm_sub_add x y
          have hsym : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
          linarith
        linarith [le_max_left R 0]
      rw [image_eq_zero_of_notMem_tsupport hgx_out, image_eq_zero_of_notMem_tsupport hx_out,
        sub_zero, norm_zero]
  have hd2 : dist (sl2KoopmanRep 𝕜 g φLp) φLp < ε / 3 := by
    rw [dist_eq_norm]
    have hae : (sl2KoopmanRep 𝕜 g φLp - φLp : Lp 𝕜 2 volume) =ᵐ[volume]
        fun x ↦ φ (g⁻¹.1.mulVec x) - φ x := by
      have h2 : (φLp : (Fin 2 → ℝ) → 𝕜) =ᵐ[volume] φ := by
        rw [← hφ_eq]
        exact CompactlySupportedContinuousMap.coeFn_toLp (p := 2) (μ := volume) 𝕜 φ
      have h3 : (fun x ↦ φLp (g⁻¹.1.mulVec x)) =ᵐ[volume] fun x ↦ φ (g⁻¹.1.mulVec x) :=
        (sl2_inv_mulVec_measurePreserving g).quasiMeasurePreserving.ae h2
      filter_upwards [Lp.coeFn_sub (sl2KoopmanRep 𝕜 g φLp) φLp,
        sl2KoopmanRep_coeFn 𝕜 g φLp, h3, h2] with x hsx hx1 hx3 hx2
      rw [hsx, Pi.sub_apply, hx1, hx3, hx2]
    have hnorm_le : ‖sl2KoopmanRep 𝕜 g φLp - φLp‖ ≤
        (eLpNorm (B.indicator (fun _ ↦ η)) 2 (volume : Measure (Fin 2 → ℝ))).toReal := by
      rw [Lp.norm_def]
      have hmono : eLpNorm (sl2KoopmanRep 𝕜 g φLp - φLp : Lp 𝕜 2 volume) 2 volume ≤
          eLpNorm (B.indicator (fun _ ↦ η)) 2 volume := by
        refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
        filter_upwards [hae] with x hx
        rw [hx]; exact hpointwise x
      have htop : eLpNorm (B.indicator (fun _ ↦ η)) 2 (volume : Measure (Fin 2 → ℝ)) ≠ ⊤ := by
        rw [eLpNorm_indicator_const hB_meas.nullMeasurableSet (by norm_num) (by norm_num)]
        exact ENNReal.mul_ne_top (by simp)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_lt_top.ne).ne
      exact ENNReal.toReal_mono htop hmono
    have hconst_eval :
        (eLpNorm (B.indicator (fun _ ↦ η)) 2 (volume : Measure (Fin 2 → ℝ))).toReal =
          η * (volume B).toReal ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_indicator_const hB_meas.nullMeasurableSet (by norm_num) (by norm_num),
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hη_pos,
        ENNReal.toReal_ofReal hη_pos.le, ← ENNReal.toReal_rpow]; norm_num
    have hfin : η * (volume B).toReal ^ (1 / 2 : ℝ) < ε / 3 := by
      dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
      nlinarith [show (volume B).toReal ^ (1 / 2 : ℝ) < M by dsimp only [M]; linarith]
    exact hnorm_le.trans_lt (hconst_eval ▸ hfin)
  rw [show sl2KoopmanRep 𝕜 1 f = f by simp]
  calc dist (sl2KoopmanRep 𝕜 g f) f
      ≤ dist (sl2KoopmanRep 𝕜 g f) (sl2KoopmanRep 𝕜 g φLp) +
          (dist (sl2KoopmanRep 𝕜 g φLp) φLp + dist φLp f) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε := by linarith

/-- The `SL(2, ℝ)` Koopman representation on `L²(ℝ²)` has no nonzero invariant vectors
(`(sl2KoopmanRep 𝕜).invariants = ⊥`). -/
theorem sl2KoopmanRep_invariants_eq_bot (𝕜 : Type*) [RCLike 𝕜] :
    (sl2KoopmanRep 𝕜).invariants = ⊥ := by
  ext f; simp only [ContRepresentation.mem_invariants, Submodule.mem_bot]
  constructor
  · intro hf; suffices h0 : ‖f‖ = 0 from norm_eq_zero.mp h0
    by_contra hne
    have hint_f : Integrable (fun x : Fin 2 → ℝ ↦ ‖f x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have hnorm_int : ‖f‖ ^ 2 = ∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2 := by
      have h1 : (‖f‖ ^ 2 : 𝕜) = ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) f).symm
      rw [L2.inner_def] at h1
      have h2 := congrArg (RCLike.reCLM (K := 𝕜)) h1
      rw [← ContinuousLinearMap.integral_comp_comm RCLike.reCLM
        (L2.integrable_inner (𝕜 := 𝕜) f f), RCLike.reCLM_apply, RCLike.re_ofReal_pow] at h2
      simpa [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] using h2
    have hsq_pos : 0 < ∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2 := by
      rw [← hnorm_int]; exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    let A : ℕ → Set (Fin 2 → ℝ) := fun n ↦
      {x : Fin 2 → ℝ | |x 0| ≤ (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ |x 1|}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      (measurableSet_le (continuous_apply 0).abs.measurable measurable_const).inter
        (measurableSet_le measurable_const (continuous_apply 1).abs.measurable)
    have hA_mono : Monotone A := fun m n hmn x hx ↦
      ⟨hx.1.trans (by exact_mod_cast Nat.succ_le_succ hmn),
        le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hmn)) hx.2⟩
    have hUnion : (⋃ n : ℕ, A n) = {x : Fin 2 → ℝ | x 1 ≠ 0} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]; constructor
      · rintro ⟨n, _, hn⟩ h1; rw [h1, abs_zero] at hn
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      · intro hx1
        obtain ⟨n₁, hn₁⟩ := exists_nat_ge |x 0|
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (abs_pos.mpr hx1)
        refine ⟨max n₁ n₂,
          hn₁.trans (by exact_mod_cast le_trans (le_max_left n₁ n₂) (Nat.le_succ _)),
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (le_max_right n₁ n₂))).trans hn₂.le⟩
    have hzero_axis : (volume : Measure (Fin 2 → ℝ)) {x : Fin 2 → ℝ | x 1 = 0} = 0 := by
      let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let H0 : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker proj1
      have hne_top : H0 ≠ ⊤ := fun htop ↦ by
        have hmem : (![0, 1] : Fin 2 → ℝ) ∈ H0 := htop ▸ Submodule.mem_top
        simp [H0, proj1] at hmem
      exact MeasureTheory.Measure.addHaar_submodule volume H0 hne_top
    have hae_union : (⋃ n : ℕ, A n : Set (Fin 2 → ℝ)) =ᵐ[volume] Set.univ := by
      rw [hUnion, ae_eq_univ]; convert hzero_axis using 2; ext x; simp
    have hfull : ∫ x in ⋃ n : ℕ, A n, ‖f x‖ ^ 2 = ∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2 := by
      rw [setIntegral_congr_set hae_union, MeasureTheory.setIntegral_univ]
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in A n, ‖f x‖ ^ 2) atTop
        (𝓝 (∫ x in ⋃ n : ℕ, A n, ‖f x‖ ^ 2)) := by
      simp_rw [← integral_indicator (hA_meas _),
        ← integral_indicator (MeasurableSet.iUnion hA_meas)]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
        (fun n ↦ hint_f.1.indicator (hA_meas n)) hint_f (fun n ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ ?_)
      · by_cases hx : x ∈ A n <;> simp [hx, Real.norm_of_nonneg (sq_nonneg _)]
      · by_cases hx : x ∈ ⋃ n : ℕ, A n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
          simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hA_mono hn hn₀)]
        · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
          have hnot : x ∉ A n := fun hAn ↦ hx (Set.mem_iUnion.mpr ⟨n, hAn⟩)
          simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
    have hzero_n : ∀ n : ℕ, ∫ x in A n, ‖f x‖ ^ 2 = 0 := by
      intro n
      let M : ℝ := 2 * (n + 1 : ℝ) ^ 2 + 1
      have hM_pos : 0 < M := by positivity
      let u : ℕ → SL(2, ℝ) := fun k ↦ sl2UpperUnipotent ((k : ℝ) * M)
      let T : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun k x ↦ (u k)⁻¹.1.mulVec x
      let E : ℕ → Set (Fin 2 → ℝ) := fun k ↦ T k ⁻¹' A n
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
        (hA_meas n).preimage (sl2_inv_mulVec_measurePreserving (u k)).measurable
      have hE_disj : ∀ j k : ℕ, j ≠ k → Disjoint (E j) (E k) := by
        intro j k hjk; rw [Set.disjoint_left]; intro x hxj hxk
        have hcoe : ∀ s : ℝ,
            (sl2UpperUnipotent s)⁻¹.1.mulVec x = ![x 0 - s * x 1, x 1] := fun s ↦ by
          rw [sl2UpperUnipotent_inv]
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2UpperUnipotent_coe]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2UpperUnipotent_coe]
        simp only [E, T, Set.mem_preimage, Set.mem_ofPred_eq, A, u, hcoe] at hxj hxk
        have hj0 : |x 0 - (j : ℝ) * M * x 1| ≤ (n + 1 : ℝ) := by simpa using hxj.1
        have hk0 : |x 0 - (k : ℝ) * M * x 1| ≤ (n + 1 : ℝ) := by simpa using hxk.1
        have hx1 : 1 / (n + 1 : ℝ) ≤ |x 1| := by simpa using hxj.2
        have hdiff : |((k : ℝ) - (j : ℝ)) * M * x 1| ≤ 2 * (n + 1 : ℝ) := by
          calc |((k : ℝ) - (j : ℝ)) * M * x 1|
              = |(x 0 - (j : ℝ) * M * x 1) - (x 0 - (k : ℝ) * M * x 1)| := by congr 1; ring
            _ ≤ 2 * (n + 1 : ℝ) := by
                linarith [abs_sub (x 0 - (j : ℝ) * M * x 1) (x 0 - (k : ℝ) * M * x 1)]
        have hjk_int : (k : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hjk.symm)
        have hjk_ge : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by exact_mod_cast Int.one_le_abs hjk_int
        have hstep3 : 2 * (n + 1 : ℝ) < M * (1 / (n + 1 : ℝ)) := by
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          rw [show M * (1 / (n + 1 : ℝ)) = 2 * (n + 1 : ℝ) + 1 / (n + 1 : ℝ) by
            dsimp only [M]; field_simp [hn1.ne']]
          linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        have hmul_lb : M * (1 / (n + 1 : ℝ)) ≤ |((k : ℝ) - (j : ℝ)) * M * x 1| := by
          rw [abs_mul, abs_mul, abs_of_pos hM_pos]
          exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_right hjk_ge hM_pos.le])
            hx1 (by positivity) (by positivity)
        linarith
      have hE_int : ∀ k : ℕ, ∫ x in E k, ‖f x‖ ^ 2 = ∫ y in A n, ‖f y‖ ^ 2 := by
        intro k
        have h1 := sl2KoopmanRep_coeFn 𝕜 (u k) f; rw [hf (u k)] at h1
        have hae_norm : (fun x ↦ ‖f (T k x)‖ ^ 2) =ᵐ[volume] fun x ↦ ‖f x‖ ^ 2 :=
          h1.symm.mono fun x hx ↦ by dsimp only [T]; dsimp only at hx; rw [hx]
        have hinvL : (u k).1 * (u k)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (u k))
        have hinvR : (u k)⁻¹.1 * (u k).1 = 1 := congrArg Subtype.val (inv_mul_cancel (u k))
        let e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
          { toFun := T k, invFun := fun y ↦ (u k).1.mulVec y
            left_inv := fun x ↦ by
              dsimp only [T]; rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
            right_inv := fun y ↦ by
              dsimp only [T]; rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
            continuous_toFun := continuous_mulVec_fin2 (u k)⁻¹.1
            continuous_invFun := continuous_mulVec_fin2 (u k).1 }
        calc ∫ x in E k, ‖f x‖ ^ 2
            = ∫ x in T k ⁻¹' A n, ‖f (T k x)‖ ^ 2 :=
              setIntegral_congr_ae (hE_meas k) (hae_norm.symm.mono fun x hx _ ↦ hx)
          _ = ∫ y in A n, ‖f y‖ ^ 2 :=
              (sl2_inv_mulVec_measurePreserving (u k)).setIntegral_preimage_emb
                e.measurableEmbedding (fun y ↦ ‖f y‖ ^ 2) (A n)
      by_contra hAn_ne
      have hAn_pos : 0 < ∫ y in A n, ‖f y‖ ^ 2 :=
        lt_of_le_of_ne (setIntegral_nonneg (hA_meas n) fun _ _ ↦ sq_nonneg _) (Ne.symm hAn_ne)
      obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2) / ∫ y in A n, ‖f y‖ ^ 2)
      have hsum_eq : ∫ x in ⋃ k ∈ Finset.range N, E k, ‖f x‖ ^ 2 =
          (N : ℝ) * ∫ y in A n, ‖f y‖ ^ 2 := by
        rw [integral_biUnion_finset (Finset.range N) (fun k _ ↦ hE_meas k)
          (fun i _ j _ hij ↦ hE_disj i j hij) fun k _ ↦ hint_f.integrableOn]
        simp [hE_int]
      have hle_full : ∫ x in ⋃ k ∈ Finset.range N, E k, ‖f x‖ ^ 2 ≤ ∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2 :=
        setIntegral_le_integral hint_f (ae_of_all _ fun _ ↦ sq_nonneg _)
      linarith [(div_lt_iff₀ hAn_pos).mp hN]
    have hzero_full : ∫ x : Fin 2 → ℝ, ‖f x‖ ^ 2 = 0 := by
      rw [← hfull]; exact tendsto_nhds_unique hlim_int (by simp [hzero_n])
    exact absurd hzero_full hsq_pos.ne'
  · rintro rfl g; simp

/-- **Non-vacuity and sharpness witness for `SL(2, ℝ)` Howe–Moore mixing**:
1. The complex Koopman representation `sl2KoopmanRep ℂ` on `L²(ℝ²)` is unitary, jointly
   continuous, has `invariants = ⊥`, satisfies `IsC0Along (cocompact SL(2, ℝ))` and
   `IsStronglyMixingAlong (cocompact SL(2, ℝ))`, and retains trivial invariants when restricted
   to the unbounded cyclic dilation subgroup `⟨dilation 2⟩`.
2. Sharpness over abelian non-compact groups: the strongly continuous unitary character
   representation `ContRepresentation.expAddCharRep 1` of `Multiplicative ℝ` on `ℂ` has
   `invariants = ⊥`, yet fails `IsC0Along (cocompact _)` and `IsStronglyMixingAlong (cocompact _)`.
-/
private theorem sl2KoopmanRep_howeMoore_witness :
    ((sl2KoopmanRep ℂ).IsUnitary ∧ (sl2KoopmanRep ℂ).IsJointlyContinuous ∧
      (sl2KoopmanRep ℂ).invariants = ⊥ ∧
      (sl2KoopmanRep ℂ).IsC0Along (cocompact SL(2, ℝ)) ∧
      (sl2KoopmanRep ℂ).IsStronglyMixingAlong (cocompact SL(2, ℝ)) ∧
      ((sl2KoopmanRep ℂ).restrict
        (Subgroup.zpowers (Matrix.SpecialLinearGroup.dilation (2 : ℝ))).subtype).invariants =
        ⊥) ∧
    ((ContRepresentation.expAddCharRep 1).IsUnitary ∧
      (ContRepresentation.expAddCharRep 1).IsJointlyContinuous ∧
      (ContRepresentation.expAddCharRep 1).invariants = ⊥ ∧
      ¬ (ContRepresentation.expAddCharRep 1).IsC0Along (cocompact (Multiplicative ℝ)) ∧
      ¬ (ContRepresentation.expAddCharRep 1).IsStronglyMixingAlong
        (cocompact (Multiplicative ℝ))) := by
  have hu := isUnitary_sl2KoopmanRep ℂ
  have hsc := isJointlyContinuous_sl2KoopmanRep ℂ
  have hinv := sl2KoopmanRep_invariants_eq_bot ℂ
  have hc0 := sl2_isC0Along_cocompact hu hsc hinv
  have hmix := sl2_isStronglyMixingAlong_cocompact hu hsc hinv
  have hsub : ((sl2KoopmanRep ℂ).restrict
      (Subgroup.zpowers (Matrix.SpecialLinearGroup.dilation (2 : ℝ))).subtype).invariants =
      ⊥ := by
    refine sl2_invariants_restrict_eq_bot_of_unbounded_frobNormSq hu hsc hinv fun R ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.log (max R 1) / 2)
    refine ⟨Matrix.SpecialLinearGroup.dilation (2 : ℝ) ^ (n : ℤ),
      Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, ?_⟩
    rw [Matrix.SpecialLinearGroup.dilation_zpow, PaperLib.Matrix.SpecialLinearGroup.frobNormSq_eq]
    simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Int.cast_natCast]
    have hexp : max R 1 ≤ Real.exp ((n : ℝ) * 2) :=
      (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
    have heq_frob : Real.exp ((n : ℝ) * 2 / 2) ^ 2 = Real.exp ((n : ℝ) * 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    linarith [le_max_left R 1, sq_nonneg (Real.exp (-((n : ℝ) * 2 / 2)))]
  have hchar_u := ContRepresentation.isUnitary_expAddCharRep 1
  have hchar_sc := ContRepresentation.isJointlyContinuous_expAddCharRep 1
  have hchar_inv : (ContRepresentation.expAddCharRep 1).invariants = ⊥ := by
    ext z; simp only [ContRepresentation.mem_invariants, Submodule.mem_bot]
    constructor
    · intro hz
      have hpi := hz (Multiplicative.ofAdd Real.pi)
      rw [ContRepresentation.expAddCharRep_apply, toAdd_ofAdd] at hpi
      have hval : Complex.exp (↑(1 * Real.pi) * Complex.I) = -1 := by simp [Complex.exp_pi_mul_I]
      rw [hval] at hpi
      exact (mul_eq_zero.mp (by linear_combination -hpi : (2 : ℂ) * z = 0)).resolve_left
        (by norm_num)
    · rintro rfl g; simp
  have hchar_not_mix : ¬ (ContRepresentation.expAddCharRep 1).IsStronglyMixingAlong
      (cocompact (Multiplicative ℝ)) := by
    intro hmix'
    have htend := (isStronglyMixingAlong_iff (ContRepresentation.expAddCharRep 1)
      (cocompact (Multiplicative ℝ))).mp hmix' (1 : ℂ) (1 : ℂ)
    have hnorm : Tendsto (fun g : Multiplicative ℝ ↦
        ‖⟪ContRepresentation.expAddCharRep 1 g 1, (1 : ℂ)⟫_ℂ‖)
        (cocompact (Multiplicative ℝ)) (𝓝 ‖(0 : ℂ)‖) :=
      (continuous_norm.tendsto 0).comp htend
    have hconst : (fun g : Multiplicative ℝ ↦
        ‖⟪ContRepresentation.expAddCharRep 1 g 1, (1 : ℂ)⟫_ℂ‖) = fun _ ↦ 1 := by
      ext g
      simp [ContRepresentation.expAddCharRep_apply, RCLike.inner_apply, Complex.norm_exp]
    rw [hconst, norm_zero] at hnorm
    have hne_bot : (cocompact (Multiplicative ℝ)).NeBot :=
      Filter.cocompact_neBot_iff.mpr inferInstance
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)
  have hchar_not_c0 : ¬ (ContRepresentation.expAddCharRep 1).IsC0Along
      (cocompact (Multiplicative ℝ)) :=
    fun hc0' ↦ hchar_not_mix hc0'.isStronglyMixingAlong
  exact ⟨⟨hu, hsc, hinv, hc0, hmix, hsub⟩,
    ⟨hchar_u, hchar_sc, hchar_inv, hchar_not_c0, hchar_not_mix⟩⟩

end PaperLib.ContRepresentation

end
