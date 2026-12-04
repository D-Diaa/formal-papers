/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Nuclearity Permanence, Injective Tensor Topology, and Iterated Projective Tensor Powers

Permanence of nuclear locally convex spaces under uniform completion and projective tensor
products, Hausdorffness and dense uniform embeddings of projective tensor products, the locally
convex injective tensor topology and Grothendieck's topological equivalence `π = ε`, universal
bilinear lifting and canonical continuous linear equivalences on completed projective tensor
products, and iterated completed projective tensor powers together with their identification on
Schwartz spaces.

## Main declarations

- **Nuclearity permanence**: `IsNuclearSpace.completion`, `IsNuclearSpace.projectiveTensor`,
  `IsNuclearSpace.completedProjectiveTensor`.
- **Hausdorffness and dense uniform embeddings**: `LocallyConvex.ProjectiveTensor.t2Space`,
  `LocallyConvex.ProjectiveTensor.isUniformEmbedding_coe`,
  `LocallyConvex.ProjectiveTensor.injective_coe`, `LocallyConvex.ProjectiveTensor.denseRange_coe`.
- **Injective tensor topology and Grothendieck `π = ε` equivalence**:
  `LocallyConvex.InjectiveTensor`, `LocallyConvex.ProjectiveTensor.toInjectiveTensorCLM`,
  `LocallyConvex.ProjectiveTensor.toInjectiveTensorCLE`,
  `Seminorm.injectiveTensor_map_toComplL_left`,
  `LocallyConvex.ProjectiveTensor.isUniformEmbedding_map_toComplL_left`,
  `LocallyConvex.ProjectiveTensor.denseRange_map_toComplL_left`,
  `LocallyConvex.ProjectiveTensor.isUniformEmbedding_toCompleted_left`,
  `LocallyConvex.ProjectiveTensor.denseRange_toCompleted_left`.
- **Universal property and canonical equivalences on `CompletedProjectiveTensor`**:
  `LocallyConvex.CompletedProjectiveTensor.congrCLE`,
  `LocallyConvex.CompletedProjectiveTensor.liftBilinear`,
  `LocallyConvex.CompletedProjectiveTensor.liftBilinear_tmul`,
  `LocallyConvex.CompletedProjectiveTensor.liftBilinear_unique`,
  `LocallyConvex.CompletedProjectiveTensor.leftUnitCLE`,
  `LocallyConvex.CompletedProjectiveTensor.rightUnitCLE`,
  `LocallyConvex.CompletedProjectiveTensor.piFiniteCLE`.
- **Iterated completed projective tensor powers and Schwartz spaces**:
  `LocallyConvex.CompletedProjectiveTensorPow`,
  `LocallyConvex.CompletedProjectiveTensorPow.powZeroCLE`,
  `LocallyConvex.CompletedProjectiveTensorPow.powOneCLE`,
  `LocallyConvex.CompletedProjectiveTensorPow.powSuccCLE`,
  `SchwartzMap.zeroDimCLE`, `SchwartzMap.completedProjectiveTensorPowCLE`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped BigOperators NNReal SchwartzMap TensorProduct Uniformity

/-! ### Part 1: Nuclearity permanence under completion and projective tensor products -/

section NuclearityPermanence

section NuclearCompletion

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E]

private noncomputable def localCompletionRestrictionFwd
    {r : Seminorm 𝕜 (UniformSpace.Completion E)} (hr : Continuous r) :
    r.LocalCompletion →L[𝕜]
      (r.comp (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)).toLinearMap).LocalCompletion :=
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  let p : Seminorm 𝕜 E := r.comp ι.toLinearMap
  let f : E →L[𝕜] p.LocalCompletion :=
    ⟨p.toLocalCompletion, p.continuous_toLocalCompletion (hr.comp ι.continuous)⟩
  have hnorm : ∀ u : UniformSpace.Completion E, ‖f.fromCompletion u‖ = r u := fun u ↦ by
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp f.fromCompletion.continuous) hr
    | ih a => rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact p.norm_toLocalCompletion a
  r.localCompletionLift f.fromCompletion.toLinearMap 1 fun u ↦ by rw [one_mul]; exact (hnorm u).le

private noncomputable def localCompletionRestrictionInv
    (r : Seminorm 𝕜 (UniformSpace.Completion E)) :
    (r.comp (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)).toLinearMap).LocalCompletion →L[𝕜]
      r.LocalCompletion :=
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  (r.comp ι.toLinearMap).localCompletionLift (r.toLocalCompletion.comp ι.toLinearMap) 1
    fun a ↦ by simp [ι]

/-- The separated uniform completion of a nuclear locally convex space is nuclear. -/
theorem IsNuclearSpace.completion [hE : IsNuclearSpace 𝕜 E] :
    IsNuclearSpace 𝕜 (UniformSpace.Completion E) := by
  refine ⟨fun r hr ↦ ?_⟩
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  let p : Seminorm 𝕜 E := r.comp ι.toLinearMap
  obtain ⟨q, hq, hpq, hnuc⟩ := hE.exists_le_mem_nuclearOperators p (hr.comp ι.continuous)
  let s : Seminorm 𝕜 (UniformSpace.Completion E) := q.completion hq
  have hs : Continuous s := q.continuous_completion hq
  have hrs : r ≤ s := fun u ↦ by
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le hr hs
    | ih a => rw [q.completion_coe hq a]; exact hpq a
  have hsq : s.comp ι.toLinearMap = q := by ext a; exact q.completion_coe hq a
  refine ⟨s, hs, hrs, ?_⟩
  let eq_s : (s.comp ι.toLinearMap).LocalCompletion →L[𝕜] q.LocalCompletion :=
    (s.comp ι.toLinearMap).localCompletionLift q.toLocalCompletion 1 fun a ↦ by
      rw [one_mul, Seminorm.norm_toLocalCompletion, hsq]
  let fwd_s : s.LocalCompletion →L[𝕜] q.LocalCompletion :=
    eq_s.comp (localCompletionRestrictionFwd hs)
  let inv_r : p.LocalCompletion →L[𝕜] r.LocalCompletion := localCompletionRestrictionInv r
  have hfac : Seminorm.localLinkingOfLe hrs =
      inv_r.comp ((Seminorm.localLinkingOfLe hpq).comp fwd_s) := by
    ext w
    induction w using s.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      change Seminorm.localLinkingOfLe hrs (s.toLocalCompletion u) =
        inv_r (Seminorm.localLinkingOfLe hpq (fwd_s (s.toLocalCompletion u)))
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      induction u using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq (r.continuous_toLocalCompletion hr)
          (inv_r.continuous.comp ((Seminorm.localLinkingOfLe hpq).continuous.comp
            (fwd_s.continuous.comp (s.continuous_toLocalCompletion hs))))
      | ih a =>
        have hfwd_a : fwd_s (s.toLocalCompletion (a : UniformSpace.Completion E)) =
            q.toLocalCompletion a := by
          change eq_s (localCompletionRestrictionFwd hs (s.toLocalCompletion (ι a))) =
            q.toLocalCompletion a
          have h1 : localCompletionRestrictionFwd hs (s.toLocalCompletion (ι a)) =
              (s.comp ι.toLinearMap).toLocalCompletion a := by
            simp only [localCompletionRestrictionFwd,
              Seminorm.localCompletionLift_apply_toLocalCompletion]
            exact ContinuousLinearMap.fromCompletion_apply_coe _ a
          rw [h1]
          exact (s.comp ι.toLinearMap).localCompletionLift_apply_toLocalCompletion _ 1 _ a
        rw [hfwd_a, Seminorm.localLinkingOfLe_apply_toLocalCompletion]
        simp [inv_r, localCompletionRestrictionInv, p, ι]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

end NuclearCompletion

section NuclearProjectiveTensor

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private noncomputable def localTensorBilin (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    p.LocalCompletion →L[𝕜] q.LocalCompletion →L[𝕜]
      (LocallyConvex.ProjectiveTensor.seminorm p q).LocalCompletion :=
  let pq := LocallyConvex.ProjectiveTensor.seminorm p q
  let Φ₀ : E →ₗ[𝕜] F →ₗ[𝕜] pq.LocalCompletion :=
    (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F).compr₂ pq.toLocalCompletion
  have hΦ₀ : ∀ u v, ‖Φ₀ u v‖ ≤ p u * q v := fun u v ↦ by
    change ‖pq.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v)‖ ≤ p u * q v
    rw [Seminorm.norm_toLocalCompletion]
    exact p.projectiveTensor_tmul_le q u v
  let Φ₁fun : E → q.LocalCompletion →L[𝕜] pq.LocalCompletion :=
    fun u ↦ q.localCompletionLift (Φ₀ u) (p u) (hΦ₀ u)
  let Φ₁ : E →ₗ[𝕜] (q.LocalCompletion →L[𝕜] pq.LocalCompletion) :=
    { toFun := Φ₁fun
      map_add' := fun u₁ u₂ ↦ by
        ext w
        induction w using q.localCompletionInduction with
        | hclosed =>
          exact isClosed_eq (Φ₁fun (u₁ + u₂)).continuous (Φ₁fun u₁ + Φ₁fun u₂).continuous
        | ih v =>
          change Φ₁fun (u₁ + u₂) (q.toLocalCompletion v) =
            Φ₁fun u₁ (q.toLocalCompletion v) + Φ₁fun u₂ (q.toLocalCompletion v)
          simp only [Φ₁fun, Seminorm.localCompletionLift_apply_toLocalCompletion, map_add,
            LinearMap.add_apply]
      map_smul' := fun c u ↦ by
        ext w
        induction w using q.localCompletionInduction with
        | hclosed =>
          exact isClosed_eq (Φ₁fun (c • u)).continuous (c • Φ₁fun u).continuous
        | ih v =>
          change Φ₁fun (c • u) (q.toLocalCompletion v) =
            c • Φ₁fun u (q.toLocalCompletion v)
          simp only [Φ₁fun, Seminorm.localCompletionLift_apply_toLocalCompletion, map_smul,
            LinearMap.smul_apply] }
  p.localCompletionLift Φ₁ 1 fun u ↦ by
    rw [one_mul]; exact q.norm_localCompletionLift_le (Φ₀ u) (p u) (apply_nonneg p u) (hΦ₀ u)

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem localTensorBilin_apply_toLocalCompletion (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : E) (v : F) :
    localTensorBilin p q (p.toLocalCompletion u) (q.toLocalCompletion v) =
      (LocallyConvex.ProjectiveTensor.seminorm p q).toLocalCompletion
        (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v) := by
  unfold localTensorBilin
  simp only [Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

omit [TopologicalSpace E] [TopologicalSpace F] in
private theorem norm_localTensorBilin_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (a : p.LocalCompletion) (b : q.LocalCompletion) :
    ‖localTensorBilin p q a b‖ ≤ ‖a‖ * ‖b‖ := by
  have ha : ‖localTensorBilin p q a‖ ≤ ‖a‖ := by
    dsimp only [localTensorBilin]
    simpa only [one_mul] using p.norm_localCompletionLift_apply_le _ 1 _ a
  exact ((localTensorBilin p q a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg b))

/-- The locally convex projective tensor product of two nuclear spaces over `[RCLike 𝕜]` is
nuclear. -/
theorem IsNuclearSpace.projectiveTensor [hE : IsNuclearSpace 𝕜 E] [hF : IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) := by
  have hne : Nonempty
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
    ⟨(⟨0, continuous_const⟩, ⟨0, continuous_const⟩)⟩
  have hdir : Directed (· ≤ ·) (LocallyConvex.ProjectiveTensor.seminormFamily 𝕜 E F) := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩
    exact ⟨(⟨p₁ ⊔ p₂, hp₁.max hp₂⟩, ⟨q₁ ⊔ q₂, hq₁.max hq₂⟩),
      fun u ↦ Seminorm.projectiveTensor_mono le_sup_left le_sup_left u.toTensorProduct,
      fun u ↦ Seminorm.projectiveTensor_mono le_sup_right le_sup_right u.toTensorProduct⟩
  refine IsNuclearSpace.of_withSeminorms LocallyConvex.ProjectiveTensor.withSeminorms hdir ?_
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  obtain ⟨p', hp', hpp', hnucE⟩ := hE.exists_le_mem_nuclearOperators p hp
  obtain ⟨q', hq', hqq', hnucF⟩ := hF.exists_le_mem_nuclearOperators q hq
  have hpq_le : LocallyConvex.ProjectiveTensor.seminorm p q ≤
      (1 : ℝ≥0) • LocallyConvex.ProjectiveTensor.seminorm p' q' := by
    rw [one_smul]; exact fun u ↦ Seminorm.projectiveTensor_mono hpp' hqq' u.toTensorProduct
  refine ⟨(⟨p', hp'⟩, ⟨q', hq'⟩), 1, hpq_le, ?_⟩
  obtain ⟨f, x, hfx, hTE⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnucE
  obtain ⟨g, y, hgy, hTF⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hnucF
  let pq := LocallyConvex.ProjectiveTensor.seminorm p q
  let pq' := LocallyConvex.ProjectiveTensor.seminorm p' q'
  let B : ℕ → ℕ → E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 := fun i j ↦
    LinearMap.mk₂ 𝕜 (fun u v ↦ f i (p'.toLocalCompletion u) * g j (q'.toLocalCompletion v))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  have hB : ∀ i j u v, normSeminorm 𝕜 𝕜 (B i j u v) ≤ (‖f i‖ * ‖g j‖) * p' u * q' v :=
    fun i j u v ↦ by
      change ‖f i (p'.toLocalCompletion u) * g j (q'.toLocalCompletion v)‖ ≤ _
      rw [norm_mul]
      have h1 : ‖f i (p'.toLocalCompletion u)‖ ≤ ‖f i‖ * p' u := by
        simpa only [Seminorm.norm_toLocalCompletion] using (f i).le_opNorm (p'.toLocalCompletion u)
      have h2 : ‖g j (q'.toLocalCompletion v)‖ ≤ ‖g j‖ * q' v := by
        simpa only [Seminorm.norm_toLocalCompletion] using (g j).le_opNorm (q'.toLocalCompletion v)
      calc ‖f i (p'.toLocalCompletion u)‖ * ‖g j (q'.toLocalCompletion v)‖
          ≤ (‖f i‖ * p' u) * (‖g j‖ * q' v) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (‖f i‖ * ‖g j‖) * p' u * q' v := by ring
  let h : ℕ → ℕ → StrongDual 𝕜 pq'.LocalCompletion := fun i j ↦
    pq'.localCompletionLift
      ((TensorProduct.lift (B i j)).comp (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).toLinearMap)
      (‖f i‖ * ‖g j‖) fun w ↦ by
        change ‖TensorProduct.lift (B i j) w.toTensorProduct‖ ≤
          (‖f i‖ * ‖g j‖) * (p'.projectiveTensor q') w.toTensorProduct
        simpa only [coe_normSeminorm] using
          Seminorm.apply_lift_le_mul_projectiveTensor p' q' (normSeminorm 𝕜 𝕜) (B i j) (hB i j)
            w.toTensorProduct
  have hh_norm : ∀ i j, ‖h i j‖ ≤ ‖f i‖ * ‖g j‖ := fun i j ↦
    pq'.norm_localCompletionLift_le _ _ (by positivity) _
  have hh_tmul : ∀ i j u v,
      h i j (pq'.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v)) =
        f i (p'.toLocalCompletion u) * g j (q'.toLocalCompletion v) := fun i j u v ↦ by
    dsimp only [h]
    rw [pq'.localCompletionLift_apply_toLocalCompletion]
    simp [B]
  let Φ := localTensorBilin p q
  let z : ℕ → ℕ → pq.LocalCompletion := fun i j ↦ Φ (x i) (y j)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let H : ℕ → StrongDual 𝕜 pq'.LocalCompletion := fun n ↦ h (e n).1 (e n).2
  let Z : ℕ → pq.LocalCompletion := fun n ↦ z (e n).1 (e n).2
  have hprod_sum : Summable fun ij : ℕ × ℕ ↦ ‖h ij.1 ij.2‖ * ‖z ij.1 ij.2‖ := by
    refine (hfx.mul_of_nonneg hgy (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨i, j⟩ ↦ ?_
    calc ‖h i j‖ * ‖z i j‖ ≤ (‖f i‖ * ‖g j‖) * (‖x i‖ * ‖y j‖) :=
          mul_le_mul (hh_norm i j) (norm_localTensorBilin_le p q (x i) (y j))
            (norm_nonneg _) (by positivity)
      _ = (‖f i‖ * ‖x i‖) * (‖g j‖ * ‖y j‖) := by ring
  have hHZ_sum : Summable fun n : ℕ ↦ ‖H n‖ * ‖Z n‖ := hprod_sum.comp_injective e.injective
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
  refine ⟨H, Z, hHZ_sum, fun w ↦ ?_⟩
  let op : ℕ → pq'.LocalCompletion →L[𝕜] pq.LocalCompletion := fun n ↦ (H n).smulRight (Z n)
  have hop_sum : Summable fun n ↦ ‖op n‖ :=
    hHZ_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simp [op, ContinuousLinearMap.norm_smulRight_apply]
  have hhas : ∀ w', HasSum (fun n ↦ H n w' • Z n) ((∑' n, op n) w') := fun w' ↦ by
    simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
      (ContinuousLinearMap.apply 𝕜 pq.LocalCompletion w').hasSum hop_sum.of_norm.hasSum
  have hS_eq : ∑' n, op n = Seminorm.localLinking hpq_le := by
    ext w'
    induction w' using pq'.localCompletionInduction with
    | hclosed => exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hpq_le).continuous
    | ih t =>
      have hlin : (∑' n, op n).toLinearMap.comp pq'.toLocalCompletion =
          (Seminorm.localLinking hpq_le).toLinearMap.comp pq'.toLocalCompletion := by
        refine LocallyConvex.ProjectiveTensor.linearMap_ext fun u v ↦ ?_
        let t₀ := pq'.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v)
        change (∑' n, op n) t₀ = Seminorm.localLinking hpq_le t₀
        rw [Seminorm.localLinking_apply_toLocalCompletion]
        let a : ℕ → p.LocalCompletion := fun i ↦ f i (p'.toLocalCompletion u) • x i
        let b : ℕ → q.LocalCompletion := fun j ↦ g j (q'.toLocalCompletion v) • y j
        have ha : HasSum a (p.toLocalCompletion u) := by
          simpa only [Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
            hTE (p'.toLocalCompletion u)
        have hb : HasSum b (q.toLocalCompletion v) := by
          simpa only [Seminorm.localLinkingOfLe_apply_toLocalCompletion] using
            hTF (q'.toLocalCompletion v)
        have hterm : ∀ i j, Φ (a i) (b j) = h i j t₀ • z i j := fun i j ↦ by
          simp only [a, b, map_smul, smul_apply, smul_smul, hh_tmul, z, t₀, mul_comm]
        have hsum_ij : Summable fun ij : ℕ × ℕ ↦ Φ (a ij.1) (b ij.2) := by
          refine Summable.of_norm <|
            (hprod_sum.mul_right (p' u * q' v)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              fun ⟨i, j⟩ ↦ ?_
          rw [hterm i j, norm_smul]
          have ht₀ : ‖t₀‖ ≤ p' u * q' v := by
            rw [Seminorm.norm_toLocalCompletion]; exact p'.projectiveTensor_tmul_le q' u v
          calc ‖h i j t₀‖ * ‖z i j‖
              ≤ (‖h i j‖ * ‖t₀‖) * ‖z i j‖ :=
                mul_le_mul_of_nonneg_right ((h i j).le_opNorm t₀) (norm_nonneg _)
            _ ≤ (‖h i j‖ * (p' u * q' v)) * ‖z i j‖ := by gcongr
            _ = (‖h i j‖ * ‖z i j‖) * (p' u * q' v) := by ring
        have htsum_eq : ∑' ij : ℕ × ℕ, Φ (a ij.1) (b ij.2) =
            pq.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v) := by
          rw [hsum_ij.tsum_prod' (fun i ↦ hsum_ij.prod_factor i)]
          simp_rw [fun i ↦ ((Φ (a i)).hasSum hb).tsum_eq]
          let ev : p.LocalCompletion →L[𝕜] pq.LocalCompletion :=
            (ContinuousLinearMap.apply 𝕜 pq.LocalCompletion (q.toLocalCompletion v)).comp Φ
          have hev : HasSum (fun i ↦ Φ (a i) (q.toLocalCompletion v))
              (Φ (p.toLocalCompletion u) (q.toLocalCompletion v)) := ev.hasSum ha
          rw [hev.tsum_eq, localTensorBilin_apply_toLocalCompletion]
        let Fij : ℕ × ℕ → pq.LocalCompletion := fun ij ↦ h ij.1 ij.2 t₀ • z ij.1 ij.2
        have hhas_ij : HasSum Fij
            (pq.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v)) :=
          htsum_eq ▸ hsum_ij.hasSum.congr_fun fun ⟨i, j⟩ ↦ (hterm i j).symm
        have hhas_e : HasSum (fun n ↦ Fij (e n))
            (pq.toLocalCompletion (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F u v)) :=
          (e.hasSum_iff (f := Fij)).mpr hhas_ij
        exact (hhas t₀).unique hhas_e
      exact LinearMap.congr_fun hlin t
  exact hS_eq ▸ hhas w

/-- The completed projective tensor product of two nuclear spaces over `[RCLike 𝕜]` is nuclear. -/
theorem IsNuclearSpace.completedProjectiveTensor
    [IsNuclearSpace 𝕜 E] [IsNuclearSpace 𝕜 F] :
    IsNuclearSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
  let _ : IsNuclearSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) :=
    IsNuclearSpace.projectiveTensor
  IsNuclearSpace.completion

end NuclearProjectiveTensor

end NuclearityPermanence

/-! ### Part 2: Hausdorffness and dense uniform embedding of `ProjectiveTensor` -/

namespace LocallyConvex

namespace ProjectiveTensor

section Hausdorff

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [LocallyConvexSpace ℝ F]

private theorem exists_strongDual_eq_one_eq_zero_on
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
    [LocallyConvexSpace ℝ G] {S : Submodule 𝕜 G} (hS : IsClosed (S : Set G))
    {x : G} (hx : x ∉ S) :
    ∃ φ : StrongDual 𝕜 G, φ x = 1 ∧ ∀ a ∈ S, φ a = 0 := by
  obtain ⟨f, u, hS_lt, hu_lt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    ((S.restrictScalars ℝ).convex) hS hx
  have hf_zero : ∀ a ∈ S, f a = 0 := fun a ha ↦ by
    by_contra hfa
    have hlt := hS_lt (((( |u| + 1 : ℝ) : 𝕜) * (f a)⁻¹) • a) (S.smul_mem _ ha)
    have hval : f (((( |u| + 1 : ℝ) : 𝕜) * (f a)⁻¹) • a) = ((|u| + 1 : ℝ) : 𝕜) := by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfa, mul_one]
    rw [hval, RCLike.ofReal_re] at hlt
    linarith [le_abs_self u]
  have hfx : f x ≠ 0 := by
    intro h0
    have h0_lt : (0 : ℝ) < u := by simpa using hS_lt 0 S.zero_mem
    rw [h0, map_zero] at hu_lt
    linarith
  exact ⟨(f x)⁻¹ • f, by simp [inv_mul_cancel₀ hfx], fun a ha ↦ by simp [hf_zero a ha]⟩

/-- The locally convex projective tensor product of two Hausdorff locally convex spaces over
`[RCLike 𝕜]` is Hausdorff. -/
theorem t2Space : T2Space (ProjectiveTensor 𝕜 E F) := by
  have ht1 : T1Space (ProjectiveTensor 𝕜 E F) := by
    refine WithSeminorms.T1_of_separating (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)) fun u hu ↦ ?_
    by_contra hzero; push Not at hzero
    obtain ⟨z⟩ := u
    have hz_ne : z ≠ 0 := fun hz ↦ hu (ext hz)
    obtain ⟨E₀, hfinE₀, hzE₀⟩ :=
      TensorProduct.exists_finite_submodule_left_of_setFinite {z} (Set.finite_singleton z)
    obtain ⟨z₀, hz₀⟩ := hzE₀ rfl
    let b := Module.finBasis 𝕜 E₀
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz_ne (by rw [← hz₀, h0, map_zero])
    have hne_coeff : ∃ i, TensorProduct.equivFinsuppOfBasisLeft b z₀ i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz₀_ne ((TensorProduct.equivFinsuppOfBasisLeft b).injective
        (by rw [map_zero]; exact Finsupp.ext hall))
    obtain ⟨i, hi⟩ := hne_coeff
    let S : Submodule 𝕜 E := (LinearMap.ker (b.coord i)).map E₀.subtype
    have : FiniteDimensional 𝕜 S := Module.Finite.map _ _
    have hbi_not : (b i : E) ∉ S := by
      rintro ⟨v, hv, hveq⟩
      obtain rfl : v = b i := E₀.subtype_injective hveq
      have hv0 : b.coord i (b i) = 0 := LinearMap.mem_ker.mp hv
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same] at hv0
      exact one_ne_zero hv0
    obtain ⟨φ, hφi, hφS⟩ :=
      exists_strongDual_eq_one_eq_zero_on (Submodule.isClosed_of_finiteDimensional S) hbi_not
    have hcoord : b.coord i = φ.toLinearMap.comp E₀.subtype := by
      refine b.ext fun j ↦ ?_
      rw [Module.Basis.coord_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      by_cases hji : j = i
      · subst hji; simpa using hφi.symm
      · have hφj : φ (b j : E) = 0 :=
          hφS (b j : E) ⟨b j, LinearMap.mem_ker.mpr (by
            rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]), rfl⟩
        rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
        exact hφj.symm
    set y := TensorProduct.equivFinsuppOfBasisLeft b z₀ i
    have hy_eq : y = TensorProduct.lid 𝕜 F (φ.toLinearMap.rTensor F z) := by
      rw [← hz₀, ← LinearMap.rTensor_comp_apply, ← hcoord]
      exact TensorProduct.equivFinsuppOfBasisLeft_apply b z₀ i
    obtain ⟨ψ, hψ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) (Ne.symm hi)
    have hψy_ne : ψ y ≠ 0 := fun h0 ↦ by rw [map_zero, h0, map_zero] at hψ; exact lt_irrefl 0 hψ
    let B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜 :=
      LinearMap.mk₂ 𝕜 (fun x w ↦ φ x * ψ w)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
    have hlift : TensorProduct.lift B z = ψ y := by
      rw [hy_eq]
      have hlin : TensorProduct.lift B =
          (ψ.toLinearMap.comp (TensorProduct.lid 𝕜 F).toLinearMap).comp
            (φ.toLinearMap.rTensor F) := by
        ext x w
        simp [B]
      exact LinearMap.congr_fun hlin z
    let pφ : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
    let qψ : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
    have hle : ‖ψ y‖ ≤ (pφ.projectiveTensor qψ) z := by
      rw [← hlift]
      have hbound := Seminorm.apply_lift_le_mul_projectiveTensor pφ qψ (normSeminorm 𝕜 𝕜) B (C := 1)
        (fun x w ↦ by simp [B, pφ, qψ]) z
      simpa only [coe_normSeminorm, one_mul] using hbound
    have h0 : (pφ.projectiveTensor qψ) z = 0 :=
      hzero (⟨pφ, continuous_norm.comp φ.continuous⟩, ⟨qψ, continuous_norm.comp ψ.continuous⟩)
    rw [h0] at hle
    exact hψy_ne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  infer_instance

/-- The canonical inclusion `ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F` is a
uniform embedding when `E` and `F` are Hausdorff locally convex spaces over `[RCLike 𝕜]`. -/
theorem isUniformEmbedding_coe :
    IsUniformEmbedding ((↑) : ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F) :=
  have := t2Space (𝕜 := 𝕜) (E := E) (F := F)
  UniformSpace.Completion.isUniformEmbedding_coe _

/-- The canonical inclusion `ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F` is
injective when `E` and `F` are Hausdorff locally convex spaces over `[RCLike 𝕜]`. -/
theorem injective_coe :
    Function.Injective ((↑) : ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F) :=
  (isUniformEmbedding_coe (𝕜 := 𝕜) (E := E) (F := F)).injective

end Hausdorff

/-- The canonical inclusion `ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F` has dense
range. -/
theorem denseRange_coe {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    DenseRange ((↑) : ProjectiveTensor 𝕜 E F → CompletedProjectiveTensor 𝕜 E F) :=
  UniformSpace.Completion.denseRange_coe

end ProjectiveTensor

/-! ### Part 3: Injective tensor topology and Grothendieck `π = ε` equivalence -/

section InjectiveTensorAlgebra

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex injective (`ε`)
tensor topology generated by all continuous injective cross-seminorms `p ⊗_ε q`. -/
structure InjectiveTensor where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace InjectiveTensor

/-- Forget the injective tensor topology wrapper. -/
def toEquiv : InjectiveTensor 𝕜 E F ≃ E ⊗[𝕜] F := ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `InjectiveTensor 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (InjectiveTensor 𝕜 E F) := (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the injective tensor topology wrapper. -/
def toAddEquiv : InjectiveTensor 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `InjectiveTensor 𝕜 E F`. -/
instance instModule : Module 𝕜 (InjectiveTensor 𝕜 E F) := (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : InjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `InjectiveTensor 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (InjectiveTensor 𝕜 E F) :=
  Module.compHom (InjectiveTensor 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → InjectiveTensor 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] : IsScalarTower ℝ 𝕜 (InjectiveTensor 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

@[ext]
theorem ext {u v : InjectiveTensor 𝕜 E F} (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : InjectiveTensor 𝕜 E F) :
    equiv 𝕜 E F u = u.toTensorProduct := rfl
@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl
@[simp] theorem toTensorProduct_zero : (0 : InjectiveTensor 𝕜 E F).toTensorProduct = 0 := rfl
@[simp] theorem toTensorProduct_add (u v : InjectiveTensor 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl
@[simp] theorem toTensorProduct_neg (u : InjectiveTensor 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl
@[simp] theorem toTensorProduct_sub (u v : InjectiveTensor 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl
@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : InjectiveTensor 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl
@[simp] theorem mk_zero : (mk 0 : InjectiveTensor 𝕜 E F) = 0 := rfl
@[simp] theorem mk_add (u v : E ⊗[𝕜] F) :
    (mk (u + v) : InjectiveTensor 𝕜 E F) = mk u + mk v := rfl
@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : InjectiveTensor 𝕜 E F) = -mk u := rfl
@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) :
    (mk (u - v) : InjectiveTensor 𝕜 E F) = mk u - mk v := rfl
@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : InjectiveTensor 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] InjectiveTensor 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Two linear maps out of `InjectiveTensor 𝕜 E F` agree when they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : InjectiveTensor 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

end InjectiveTensor

end InjectiveTensorAlgebra

section InjectiveTensorTopology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

namespace InjectiveTensor

/-- Injective cross-seminorm on `InjectiveTensor 𝕜 E F` associated to seminorms `p` and `q`. -/
noncomputable def seminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (InjectiveTensor 𝕜 E F) :=
  (p.injectiveTensor q).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem seminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : InjectiveTensor 𝕜 E F) : seminorm p q u = (p.injectiveTensor q) u.toTensorProduct := rfl

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- The family of all continuous injective cross-seminorms on `InjectiveTensor 𝕜 E F`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (InjectiveTensor 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ seminorm pq.1.1 pq.2.1

@[simp] theorem seminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (u : InjectiveTensor 𝕜 E F) :
    seminormFamily 𝕜 E F pq u = (pq.1.1.injectiveTensor pq.2.1) u.toTensorProduct := rfl

/-- The locally convex injective topology on `InjectiveTensor 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InjectiveTensor 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `InjectiveTensor 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

noncomputable instance instUniformSpace : UniformSpace (InjectiveTensor 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (InjectiveTensor 𝕜 E F)

noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (InjectiveTensor 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (InjectiveTensor 𝕜 E F)

noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (InjectiveTensor 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := InjectiveTensor 𝕜 E F)⟩

noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (InjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

@[fun_prop]
theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm p q) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f g : InjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

end InjectiveTensor

namespace ProjectiveTensor

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical continuous linear identity map `ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F`
reflecting the domination `ε ≤ π`. -/
noncomputable def toInjectiveTensorCLM :
    ProjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (InjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
    (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms InjectiveTensor.withSeminorms _
      fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact Seminorm.injectiveTensor_le_projectiveTensor p q u.toTensorProduct

@[simp] theorem toInjectiveTensorCLM_apply (u : ProjectiveTensor 𝕜 E F) :
    toInjectiveTensorCLM 𝕜 E F u = ⟨u.toTensorProduct⟩ := rfl

@[simp] theorem toInjectiveTensorCLM_tmul (x : E) (y : F) :
    toInjectiveTensorCLM 𝕜 E F (tmul 𝕜 E F x y) = InjectiveTensor.tmul 𝕜 E F x y := rfl

end ProjectiveTensor

end InjectiveTensorTopology

section GrothendieckPiEpsilonCLE

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- **Grothendieck's topological equivalence `π = ε`**: when `E` is nuclear over `[RCLike 𝕜]`,
the projective and injective tensor topologies on `E ⊗[𝕜] F` coincide. -/
noncomputable def ProjectiveTensor.toInjectiveTensorCLE :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensor 𝕜 E F where
  toLinearMap := (ProjectiveTensor.toInjectiveTensorCLM 𝕜 E F).toLinearMap
  invFun u := ⟨u.toTensorProduct⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (ProjectiveTensor.toInjectiveTensorCLM 𝕜 E F).continuous
  continuous_invFun := by
    let invLM : InjectiveTensor 𝕜 E F →ₗ[𝕜] ProjectiveTensor 𝕜 E F :=
      (ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap.comp
        (InjectiveTensor.equiv 𝕜 E F).toLinearMap
    refine WithSeminorms.continuous_of_isBounded InjectiveTensor.withSeminorms
      ProjectiveTensor.withSeminorms invLM fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
    obtain ⟨p', hp', -, C, hC, hdom⟩ :=
      IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor hp q
    refine ⟨{(⟨p', hp'⟩, ⟨q, hq⟩)}, ⟨C, hC⟩, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact hdom u.toTensorProduct

@[simp] theorem ProjectiveTensor.toInjectiveTensorCLE_apply (u : ProjectiveTensor 𝕜 E F) :
    ProjectiveTensor.toInjectiveTensorCLE 𝕜 E F u = ⟨u.toTensorProduct⟩ := rfl

@[simp] theorem ProjectiveTensor.toInjectiveTensorCLE_symm_apply (u : InjectiveTensor 𝕜 E F) :
    (ProjectiveTensor.toInjectiveTensorCLE 𝕜 E F).symm u = ⟨u.toTensorProduct⟩ := rfl

end GrothendieckPiEpsilonCLE

end LocallyConvex

section InjectiveCompletionPreservation

/-- Completing the left factor preserves every injective cross-seminorm `p ⊗_ε q` identically
along `UniformSpace.Completion.toComplL`. -/
theorem Seminorm.injectiveTensor_map_toComplL_left {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F]
    {p : Seminorm 𝕜 E} (hp : Continuous p) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    ((p.completion hp).injectiveTensor q)
        (TensorProduct.map
          (UniformSpace.Completion.toComplL (S := 𝕜) (α := E)).toLinearMap LinearMap.id z) =
      (p.injectiveTensor q) z := by
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  let pHat := p.completion hp
  let j : p.Pre →L[𝕜] pHat.Pre :=
    (pHat.toPre.toLinearMap.comp (ι.toLinearMap.comp p.ofPre.toLinearMap)).mkContinuous 1
      fun x ↦ by
        rw [one_mul]
        change pHat (x.toCarrier : UniformSpace.Completion E) ≤ p x.toCarrier
        rw [p.completion_coe hp]
  have hj_norm : ∀ x : p.Pre, ‖j x‖ = ‖x‖ := fun x ↦ p.completion_coe hp x.toCarrier
  have hj_op : ‖j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hj_dense : DenseRange j := by
    have hcomp : (⇑j : p.Pre → pHat.Pre) = (pHat.toPre ∘ ι) ∘ p.ofPre := rfl
    rw [hcomp]
    have hd1 : DenseRange (pHat.toPre ∘ ι) :=
      pHat.toPre.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe
        (pHat.continuous_toPre (p.continuous_completion hp))
    exact hd1.comp p.ofPre.surjective.denseRange
      ((pHat.continuous_toPre (p.continuous_completion hp)).comp ι.continuous)
  have hcongr : TensorProduct.congr pHat.toPre q.toPre
      (TensorProduct.map ι.toLinearMap LinearMap.id z) =
      TensorProduct.map j.toLinearMap (ContinuousLinearMap.id 𝕜 q.Pre).toLinearMap
        (TensorProduct.congr p.toPre q.toPre z) := by
    induction z with
    | tmul x y => simp [j]
    | add u v hu hv => simp [hu, hv]
  let P : StrongDual 𝕜 pHat.Pre →L[𝕜] StrongDual 𝕜 p.Pre := ContinuousLinearMap.precomp 𝕜 j
  have hP_norm : ∀ Φ : StrongDual 𝕜 pHat.Pre, ‖P Φ‖ = ‖Φ‖ := fun Φ ↦ by
    apply le_antisymm
    · exact (ContinuousLinearMap.opNorm_comp_le Φ j).trans
        (mul_le_of_le_one_right (norm_nonneg Φ) hj_op)
    · refine ContinuousLinearMap.opNorm_le_bound Φ (norm_nonneg (P Φ)) fun y ↦ ?_
      have hclosed : IsClosed {w : pHat.Pre | ‖Φ w‖ ≤ ‖P Φ‖ * ‖w‖} :=
        isClosed_le (continuous_norm.comp Φ.continuous) (continuous_const.mul continuous_norm)
      have hsub : Set.range j ⊆ {w : pHat.Pre | ‖Φ w‖ ≤ ‖P Φ‖ * ‖w‖} := by
        rintro _ ⟨x, rfl⟩
        change ‖(P Φ) x‖ ≤ ‖P Φ‖ * ‖j x‖
        rw [hj_norm x]; exact (P Φ).le_opNorm x
      have huniv : {w : pHat.Pre | ‖Φ w‖ ≤ ‖P Φ‖ * ‖w‖} = Set.univ :=
        Set.eq_univ_of_subset (closure_minimal hsub hclosed) hj_dense.closure_eq
      have hy : y ∈ {w : pHat.Pre | ‖Φ w‖ ≤ ‖P Φ‖ * ‖w‖} := by rw [huniv]; trivial
      exact hy
  have hP_surj : Function.Surjective P := fun φ ↦ by
    let φE : E →L[𝕜] 𝕜 := ⟨φ.toLinearMap.comp p.toPre.toLinearMap,
      φ.continuous.comp (p.continuous_toPre hp)⟩
    have hbound : ∀ u : UniformSpace.Completion E, ‖φE.fromCompletion u‖ ≤ ‖φ‖ * pHat u :=
      fun u ↦ by
        induction u using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_le (continuous_norm.comp φE.fromCompletion.continuous)
            (continuous_const.mul (p.continuous_completion hp))
        | ih a =>
          rw [ContinuousLinearMap.fromCompletion_apply_coe, p.completion_coe hp]
          change ‖φ (p.toPre a)‖ ≤ ‖φ‖ * p a
          simpa only [Seminorm.norm_toPre] using φ.le_opNorm (p.toPre a)
    refine ⟨(φE.fromCompletion.toLinearMap.comp pHat.ofPre.toLinearMap).mkContinuous ‖φ‖
      fun w ↦ hbound w.toCarrier, ?_⟩
    ext x
    change φE.fromCompletion (x.toCarrier : UniformSpace.Completion E) = φ x
    rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl
  let T : StrongDual 𝕜 p.Pre →L[𝕜] q.Pre :=
    TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre (TensorProduct.congr p.toPre q.toPre z)
  have hcontract : TensorProduct.contractStrongDual 𝕜 pHat.Pre q.Pre
      (TensorProduct.congr pHat.toPre q.toPre
        (TensorProduct.map ι.toLinearMap LinearMap.id z)) = T.comp P := by
    rw [hcongr, TensorProduct.contractStrongDual_map]; ext Φ; rfl
  rw [Seminorm.injectiveTensor_def, Seminorm.injectiveTensor_def,
    TensorProduct.injectiveSeminorm_apply, TensorProduct.injectiveSeminorm_apply, hcontract]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound (T.comp P) (norm_nonneg T) fun Φ ↦ by
      rw [ContinuousLinearMap.comp_apply, ← hP_norm Φ]; exact T.le_opNorm (P Φ))
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (T.comp P)) fun φ ↦ by
      obtain ⟨Φ, rfl⟩ := hP_surj φ
      rw [hP_norm Φ]; exact (T.comp P).le_opNorm Φ)

end InjectiveCompletionPreservation

namespace LocallyConvex

namespace ProjectiveTensor

section MapToComplLeft

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E] [IsNuclearSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private theorem isUniformInducing_map_toComplL_left :
    IsUniformInducing
      (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
        (ContinuousLinearMap.id 𝕜 F)) := by
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  let T := ProjectiveTensor.map ι (ContinuousLinearMap.id 𝕜 F)
  have hws_comp : WithSeminorms
      ((ProjectiveTensor.seminormFamily 𝕜 (UniformSpace.Completion E) F).comp T.toLinearMap) := by
    refine (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).congr ?_ ?_
    · rintro ⟨⟨pHat, hpHat⟩, ⟨q, hq⟩⟩
      refine ⟨{(⟨pHat.comp ι.toLinearMap, hpHat.comp ι.continuous⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change (pHat.projectiveTensor q)
          (TensorProduct.map ι.toLinearMap LinearMap.id u.toTensorProduct) ≤
        ((pHat.comp ι.toLinearMap).projectiveTensor q) u.toTensorProduct
      simpa only [one_mul] using
        Seminorm.projectiveTensor_map_le (p₁ := pHat.comp ι.toLinearMap) (p₂ := pHat)
          (q₁ := q) (q₂ := q) (f := ι.toLinearMap) (g := LinearMap.id)
          (C₁ := 1) (C₂ := 1) (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      obtain ⟨p', hp', -, C, hC, hpi⟩ :=
        IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor hp q
      refine ⟨{(⟨p'.completion hp', p'.continuous_completion hp'⟩, ⟨q, hq⟩)}, ⟨C, hC⟩, fun u ↦ ?_⟩
      rw [Finset.sup_singleton]
      calc (p.projectiveTensor q) u.toTensorProduct
          ≤ C * (p'.injectiveTensor q) u.toTensorProduct := hpi u.toTensorProduct
        _ = C * ((p'.completion hp').injectiveTensor q)
              (TensorProduct.map ι.toLinearMap LinearMap.id u.toTensorProduct) := by
            rw [Seminorm.injectiveTensor_map_toComplL_left hp' q u.toTensorProduct]
        _ ≤ C * ((p'.completion hp').projectiveTensor q)
              (TensorProduct.map ι.toLinearMap LinearMap.id u.toTensorProduct) :=
            mul_le_mul_of_nonneg_left (Seminorm.injectiveTensor_le_projectiveTensor _ _ _) hC
  have hnhds : 𝓝 (0 : ProjectiveTensor 𝕜 E F) =
      (𝓝 (0 : ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)).comap T := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hws_comp,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1
        (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := UniformSpace.Completion E) (F := F)),
      Filter.comap_iInf]
    exact iInf_congr fun pq ↦ by rw [Filter.comap_comap]; rfl
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map T T) (𝓤 (ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)) =
    𝓤 (ProjectiveTensor 𝕜 E F)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1; funext ⟨a, b⟩; exact (map_sub T b a).symm

/-- When `E` is nuclear and Hausdorff over `[RCLike 𝕜]`, mapping the left factor into its
completion yields a uniform embedding
`ProjectiveTensor 𝕜 E F → ProjectiveTensor 𝕜 (UniformSpace.Completion E) F`. -/
theorem isUniformEmbedding_map_toComplL_left [T2Space E] :
    IsUniformEmbedding
      (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
        (ContinuousLinearMap.id 𝕜 F)) := by
  refine ⟨isUniformInducing_map_toComplL_left, ?_⟩
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  obtain ⟨r, hr⟩ := ι.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (UniformSpace.Completion.isUniformEmbedding_coe E).injective)
  intro u v huv
  apply ProjectiveTensor.ext
  have h1 : TensorProduct.map ι.toLinearMap (LinearMap.id (R := 𝕜) (M := F)) u.toTensorProduct =
      TensorProduct.map ι.toLinearMap (LinearMap.id (R := 𝕜) (M := F)) v.toTensorProduct :=
    congrArg ProjectiveTensor.toTensorProduct huv
  have h2 := congrArg (TensorProduct.map r (LinearMap.id (R := 𝕜) (M := F))) h1
  simpa only [← LinearMap.comp_apply, ← TensorProduct.map_comp, hr, LinearMap.id_comp,
    TensorProduct.map_id, LinearMap.id_apply] using h2

/-- Composing the left completion map with completion inclusion yields a uniform embedding
`ProjectiveTensor 𝕜 E F →L[𝕜] CompletedProjectiveTensor 𝕜 (UniformSpace.Completion E) F` when `E`
is nuclear and both `E` and `F` are Hausdorff locally convex over `[RCLike 𝕜]`. -/
theorem isUniformEmbedding_toCompleted_left
    [T2Space E] [ContinuousSMul 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [LocallyConvexSpace ℝ E]
    [T2Space F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [LocallyConvexSpace ℝ F] :
    IsUniformEmbedding
      ((UniformSpace.Completion.toComplL (S := 𝕜)
          (α := ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)).comp
        (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
          (ContinuousLinearMap.id 𝕜 F))) := by
  have : T2Space (ProjectiveTensor 𝕜 E F) := t2Space
  have hind : IsUniformInducing
      ((UniformSpace.Completion.toComplL (S := 𝕜)
          (α := ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)).comp
        (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
          (ContinuousLinearMap.id 𝕜 F))) :=
    (UniformSpace.Completion.isUniformInducing_coe _).comp isUniformInducing_map_toComplL_left
  exact ⟨hind, hind.isInducing.injective⟩

end MapToComplLeft

section DenseRangeMapToComplLeft

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Mapping the left factor into its completion has dense range in
`ProjectiveTensor 𝕜 (UniformSpace.Completion E) F`. -/
theorem denseRange_map_toComplL_left :
    DenseRange
      (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
        (ContinuousLinearMap.id 𝕜 F)) := by
  let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := E)
  let T := ProjectiveTensor.map ι (ContinuousLinearMap.id 𝕜 F)
  let S : Submodule 𝕜 (ProjectiveTensor 𝕜 (UniformSpace.Completion E) F) :=
    (LinearMap.range T.toLinearMap).topologicalClosure
  have hpure : ∀ (u : UniformSpace.Completion E) (y : F),
      ProjectiveTensor.tmul 𝕜 (UniformSpace.Completion E) F u y ∈ S := fun u y ↦ by
    let g : UniformSpace.Completion E →ₗ[𝕜] ProjectiveTensor 𝕜 (UniformSpace.Completion E) F :=
      (ProjectiveTensor.tmul 𝕜 (UniformSpace.Completion E) F).flip y
    have hg_cont : Continuous g := by
      refine continuous_of_continuousAt_zero g.toAddMonoidHom ?_
      rw [ContinuousAt, (ProjectiveTensor.withSeminorms
        (𝕜 := 𝕜) (E := UniformSpace.Completion E) (F := F)).tendsto_nhds]
      intro ⟨⟨pHat, hpHat⟩, ⟨q, _⟩⟩ ε hε
      have h0 : pHat 0 * q y = 0 := by simp
      filter_upwards [((hpHat.mul continuous_const).tendsto 0).eventually_lt_const (h0 ▸ hε)]
        with v hv
      rw [map_zero, sub_zero]
      exact (pHat.projectiveTensor_tmul_le q v y).trans_lt hv
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact (Submodule.isClosed_topologicalClosure _).preimage hg_cont
    | ih a =>
      exact Submodule.le_topologicalClosure _ ⟨ProjectiveTensor.tmul 𝕜 E F a y, by simp [T, ι]⟩
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z⟩ -
    induction z with
    | tmul u y => exact hpure u y
    | add a b ha hb => exact S.add_mem ha hb
  rw [DenseRange, dense_iff_closure_eq]
  change (S : Set (ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)) = Set.univ
  rw [hS]; rfl

/-- Composing the left completion map with completion inclusion has dense range in
`CompletedProjectiveTensor 𝕜 (UniformSpace.Completion E) F`. -/
theorem denseRange_toCompleted_left :
    DenseRange
      ((UniformSpace.Completion.toComplL (S := 𝕜)
          (α := ProjectiveTensor 𝕜 (UniformSpace.Completion E) F)).comp
        (ProjectiveTensor.map (UniformSpace.Completion.toComplL (S := 𝕜) (α := E))
          (ContinuousLinearMap.id 𝕜 F))) :=
  UniformSpace.Completion.denseRange_coe.comp denseRange_map_toComplL_left
    (UniformSpace.Completion.continuous_coe _)

end DenseRangeMapToComplLeft

end ProjectiveTensor

/-! ### Part 4: Universal property and canonical equivalences on `CompletedProjectiveTensor` -/

namespace CompletedProjectiveTensor

section CongrCLE

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

/-- Functorial continuous linear equivalence `e₁ ⊗̂ e₂` on completed projective tensor products. -/
noncomputable def congrCLE (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂) :
    CompletedProjectiveTensor 𝕜 E₁ F₁ ≃L[𝕜] CompletedProjectiveTensor 𝕜 E₂ F₂ where
  toLinearMap := (map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).toLinearMap
  invFun := map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap
  left_inv z := DFunLike.congr_fun
    (by
      rw [← map_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
        ContinuousLinearEquiv.coe_symm_comp_coe, map_id] :
      (map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap).comp
        (map e₁.toContinuousLinearMap e₂.toContinuousLinearMap) = ContinuousLinearMap.id 𝕜 _) z
  right_inv z := DFunLike.congr_fun
    (by
      rw [← map_comp, ContinuousLinearEquiv.coe_comp_coe_symm,
        ContinuousLinearEquiv.coe_comp_coe_symm, map_id] :
      (map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).comp
        (map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap) =
        ContinuousLinearMap.id 𝕜 _) z
  continuous_toFun := (map e₁.toContinuousLinearMap e₂.toContinuousLinearMap).continuous
  continuous_invFun := (map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap).continuous

@[grind =]
theorem congrCLE_tmul (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂) (x : E₁) (y : F₁) :
    congrCLE e₁ e₂ (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (e₁ x) (e₂ y) :=
  map_tmul e₁.toContinuousLinearMap e₂.toContinuousLinearMap x y

@[simp]
theorem congrCLE_symm (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂) :
    (congrCLE e₁ e₂).symm = congrCLE e₁.symm e₂.symm := rfl

end CongrCLE

section UniversalProperty

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G]
  [CompleteSpace G] [T2Space G] [PolynormableSpace 𝕜 G]

/-- Universal property of `CompletedProjectiveTensor 𝕜 E F`: every jointly continuous bilinear map
`B : E →ₗ[𝕜] F →ₗ[𝕜] G` into a complete Hausdorff polynormable space lifts uniquely to a continuous
linear map `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
noncomputable def liftBilinear (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ≥0),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ (C : ℝ) * p x * q y) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  let f₀ : ProjectiveTensor 𝕜 E F →ₗ[𝕜] G :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      (PolynormableSpace.withSeminorms 𝕜 G) f₀ fun ⟨r, hr⟩ ↦ ?_
    obtain ⟨p, q, C, hp, hq, hbound⟩ := hB r hr
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, C, ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.le_def.2 fun u ↦
      Seminorm.apply_lift_le_mul_projectiveTensor p q r B hbound u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

@[grind =]
theorem liftBilinear_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ≥0),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ (C : ℝ) * p x * q y)
    (x : E) (y : F) :
    liftBilinear B hB (tmul 𝕜 E F x y) = B x y := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  simp [liftBilinear, tmul_apply, ContinuousLinearMap.fromCompletion_apply_coe]

theorem liftBilinear_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ≥0),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ (C : ℝ) * p x * q y)
    (f : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hf : ∀ x y, f (tmul 𝕜 E F x y) = B x y) :
    f = liftBilinear B hB :=
  continuousLinearMap_ext fun x y ↦ by rw [hf, liftBilinear_tmul]

end UniversalProperty

section CanonicalCLEs

variable (𝕜 E : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [CompleteSpace E] [T2Space E] [PolynormableSpace 𝕜 E]

/-- Left unit equivalence `CompletedProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E` for a complete Hausdorff
polynormable space `E`. -/
noncomputable def leftUnitCLE : CompletedProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E :=
  let fwd : CompletedProjectiveTensor 𝕜 𝕜 E →L[𝕜] E :=
    liftBilinear (LinearMap.lsmul 𝕜 E) fun r hr ↦
      ⟨normSeminorm 𝕜 𝕜, r, 1, continuous_norm, hr, fun c x ↦ by simp [map_smul_eq_mul]⟩
  let inv : E →L[𝕜] CompletedProjectiveTensor 𝕜 𝕜 E :=
    ⟨tmul 𝕜 𝕜 E 1,
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_right 1)⟩
  have hleft : inv.comp fwd = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun c x ↦ ?_
    change tmul 𝕜 𝕜 E 1 (fwd (tmul 𝕜 𝕜 E c x)) = tmul 𝕜 𝕜 E c x
    rw [liftBilinear_tmul]
    change tmul 𝕜 𝕜 E 1 (c • x) = tmul 𝕜 𝕜 E c x
    rw [map_smul, ← LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
  { toLinearMap := fwd.toLinearMap, invFun := inv
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun x ↦ by
      change fwd (tmul 𝕜 𝕜 E 1 x) = x; rw [liftBilinear_tmul]; exact one_smul 𝕜 x
    continuous_toFun := fwd.continuous, continuous_invFun := inv.continuous }

@[grind =]
theorem leftUnitCLE_tmul (c : 𝕜) (x : E) :
    leftUnitCLE 𝕜 E (tmul 𝕜 𝕜 E c x) = c • x := by
  have h : (leftUnitCLE 𝕜 E).toContinuousLinearMap =
      liftBilinear (LinearMap.lsmul 𝕜 E) (fun r hr ↦
        ⟨normSeminorm 𝕜 𝕜, r, 1, continuous_norm, hr, fun c x ↦ by simp [map_smul_eq_mul]⟩) := rfl
  exact (DFunLike.congr_fun h (tmul 𝕜 𝕜 E c x)).trans (liftBilinear_tmul _ _ c x)

@[simp]
theorem leftUnitCLE_symm_apply (x : E) : (leftUnitCLE 𝕜 E).symm x = tmul 𝕜 𝕜 E 1 x := rfl

/-- Right unit equivalence `CompletedProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E` for a complete Hausdorff
polynormable space `E`. -/
noncomputable def rightUnitCLE : CompletedProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E :=
  let fwd : CompletedProjectiveTensor 𝕜 E 𝕜 →L[𝕜] E :=
    liftBilinear (LinearMap.lsmul 𝕜 E).flip fun r hr ↦
      ⟨r, normSeminorm 𝕜 𝕜, 1, hr, continuous_norm, fun x c ↦ by
        simp [map_smul_eq_mul, mul_comm]⟩
  let inv : E →L[𝕜] CompletedProjectiveTensor 𝕜 E 𝕜 :=
    ⟨(tmul 𝕜 E 𝕜).flip 1,
      (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left 1)⟩
  have hleft : inv.comp fwd = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x c ↦ ?_
    change tmul 𝕜 E 𝕜 (fwd (tmul 𝕜 E 𝕜 x c)) 1 = tmul 𝕜 E 𝕜 x c
    rw [liftBilinear_tmul]
    change tmul 𝕜 E 𝕜 (c • x) 1 = tmul 𝕜 E 𝕜 x c
    rw [map_smul, LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
  { toLinearMap := fwd.toLinearMap, invFun := inv
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun x ↦ by
      change fwd (tmul 𝕜 E 𝕜 x 1) = x; rw [liftBilinear_tmul]; exact one_smul 𝕜 x
    continuous_toFun := fwd.continuous, continuous_invFun := inv.continuous }

@[grind =]
theorem rightUnitCLE_tmul (x : E) (c : 𝕜) :
    rightUnitCLE 𝕜 E (tmul 𝕜 E 𝕜 x c) = c • x := by
  have h : (rightUnitCLE 𝕜 E).toContinuousLinearMap =
      liftBilinear (LinearMap.lsmul 𝕜 E).flip (fun r hr ↦
        ⟨r, normSeminorm 𝕜 𝕜, 1, hr, continuous_norm, fun x c ↦ by
          simp [map_smul_eq_mul, mul_comm]⟩) := rfl
  exact (DFunLike.congr_fun h (tmul 𝕜 E 𝕜 x c)).trans (liftBilinear_tmul _ _ x c)

@[simp]
theorem rightUnitCLE_symm_apply (x : E) : (rightUnitCLE 𝕜 E).symm x = tmul 𝕜 E 𝕜 x 1 := rfl

variable {ι : Type*} [Fintype ι]

/-- Finite product equivalence `CompletedProjectiveTensor 𝕜 E (ι → 𝕜) ≃L[𝕜] (ι → E)` for a complete
Hausdorff polynormable space `E`. -/
noncomputable def piFiniteCLE : CompletedProjectiveTensor 𝕜 E (ι → 𝕜) ≃L[𝕜] (ι → E) :=
  let _ : DecidableEq ι := Classical.decEq ι
  let B : E →ₗ[𝕜] (ι → 𝕜) →ₗ[𝕜] (ι → E) :=
    LinearMap.mk₂ 𝕜 (fun x v i ↦ v i • x)
      (fun _ _ _ ↦ by ext i; exact smul_add _ _ _)
      (fun _ _ _ ↦ by ext i; exact smul_comm _ _ _)
      (fun _ _ _ ↦ by ext i; exact add_smul _ _ _)
      (fun _ _ _ ↦ by ext i; exact mul_smul _ _ _)
  let fwd : CompletedProjectiveTensor 𝕜 E (ι → 𝕜) →L[𝕜] (ι → E) :=
    liftBilinear B fun r hr ↦ by
      let sing : ι → E →ₗ[𝕜] (ι → E) := fun i ↦
        { toFun := fun x ↦ (Pi.single i x : ι → E)
          map_add' := fun x y ↦ Pi.single_add (f := fun _ : ι ↦ E) i x y
          map_smul' := fun c x ↦ Pi.single_smul (f := fun _ : ι ↦ E) i c x }
      have hsing_cont : ∀ i : ι, Continuous (sing i) := fun i ↦
        continuous_pi fun j ↦ by
          by_cases hji : j = i
          · subst hji; exact (funext fun x ↦ by simp [sing] : (fun x ↦ sing j x j) = id) ▸
              continuous_id
          · exact (funext fun x ↦ by simp [sing, Pi.single_eq_of_ne hji] :
              (fun x ↦ sing i x j) = fun _ ↦ 0) ▸ continuous_const
      let ri : ι → Seminorm 𝕜 E := fun i ↦ r.comp (sing i)
      let p : Seminorm 𝕜 E := Finset.univ.sup ri
      have hr_sum : ∀ (s : Finset ι) (g : ι → ι → E), r (∑ i ∈ s, g i) ≤ ∑ i ∈ s, r (g i) := by
        intro s g; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (map_add_le_add r _ _).trans (add_le_add_right ih _)
      refine ⟨p, normSeminorm 𝕜 (ι → 𝕜), Fintype.card ι,
        Seminorm.continuous_finsetSup fun i _ ↦ hr.comp (hsing_cont i), continuous_norm,
        fun x v ↦ ?_⟩
      have hdecomp : B x v = ∑ i : ι, v i • sing i x := by
        ext j; simp [B, sing, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      calc r (∑ i : ι, v i • sing i x)
          ≤ ∑ i : ι, r (v i • sing i x) := hr_sum Finset.univ _
        _ = ∑ i : ι, ‖v i‖ * ri i x := Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul r _ _
        _ ≤ ∑ _ : ι, ‖v‖ * p x := Finset.sum_le_sum fun i _ ↦
              mul_le_mul (norm_le_pi_norm v i) (Finset.le_sup (f := ri) (Finset.mem_univ i) x)
                (apply_nonneg (ri i) x) (norm_nonneg v)
        _ = (Fintype.card ι : ℝ) * p x * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let e : ι → (ι → 𝕜) := fun i ↦ Pi.single i (1 : 𝕜)
  let invCLM : (ι → E) →L[𝕜] CompletedProjectiveTensor 𝕜 E (ι → 𝕜) :=
    ∑ i : ι, (ContinuousLinearMap.mk ((tmul 𝕜 E (ι → 𝕜)).flip (e i))
      ((UniformSpace.Completion.continuous_coe _).comp
        (ProjectiveTensor.continuous_tmul_left (e i)))).comp (ContinuousLinearMap.proj i)
  have hinv_eq : ∀ f : ι → E, invCLM f = ∑ i : ι, tmul 𝕜 E (ι → 𝕜) (f i) (e i) := fun f ↦ by
    simp only [invCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]; rfl
  let invFun : (ι → E) → CompletedProjectiveTensor 𝕜 E (ι → 𝕜) :=
    fun f ↦ ∑ i : ι, tmul 𝕜 E (ι → 𝕜) (f i) (e i)
  have hinv_cont : Continuous invFun := by
    have : invFun = invCLM := funext fun f ↦ (hinv_eq f).symm; rw [this]; exact invCLM.continuous
  have hleft : invCLM.comp fwd = ContinuousLinearMap.id 𝕜 _ := by
    refine continuousLinearMap_ext fun x v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hinv_eq, liftBilinear_tmul]
    have hterm : ∀ i : ι, tmul 𝕜 E (ι → 𝕜) (v i • x) (e i) = tmul 𝕜 E (ι → 𝕜) x (v i • e i) :=
      fun i ↦ by rw [map_smul, LinearMap.smul_apply, ← map_smul]
    change ∑ i : ι, tmul 𝕜 E (ι → 𝕜) (v i • x) (e i) = tmul 𝕜 E (ι → 𝕜) x v
    simp_rw [hterm, ← map_sum]; congr 1; ext j; simp [e, Finset.sum_apply, Pi.single_apply]
  { toLinearMap := fwd.toLinearMap, invFun := invFun
    left_inv := fun z ↦ (hinv_eq (fwd z)).symm.trans (DFunLike.congr_fun hleft z)
    right_inv := fun f ↦ by
      change fwd (∑ i : ι, tmul 𝕜 E (ι → 𝕜) (f i) (e i)) = f
      rw [map_sum]; ext j; rw [Finset.sum_apply]
      have hterm : ∀ i : ι, fwd (tmul 𝕜 E (ι → 𝕜) (f i) (e i)) j = e i j • f i := fun i ↦
        congrFun (liftBilinear_tmul B _ (f i) (e i)) j
      simp_rw [hterm]; simp [e, Pi.single_apply]
    continuous_toFun := fwd.continuous, continuous_invFun := hinv_cont }

@[grind =]
theorem piFiniteCLE_tmul (x : E) (v : ι → 𝕜) :
    piFiniteCLE 𝕜 E (ι := ι) (tmul 𝕜 E (ι → 𝕜) x v) = fun i ↦ v i • x := by
  let _ : DecidableEq ι := Classical.decEq ι
  have h : (piFiniteCLE 𝕜 E (ι := ι)).symm (fun i ↦ v i • x) = tmul 𝕜 E (ι → 𝕜) x v := by
    have hinv : (piFiniteCLE 𝕜 E (ι := ι)).symm (fun i ↦ v i • x) =
        ∑ i : ι, tmul 𝕜 E (ι → 𝕜) (v i • x) (Pi.single i (1 : 𝕜)) := by unfold piFiniteCLE; rfl
    rw [hinv]
    have hterm : ∀ i : ι, tmul 𝕜 E (ι → 𝕜) (v i • x) (Pi.single i (1 : 𝕜)) =
        tmul 𝕜 E (ι → 𝕜) x (v i • Pi.single i (1 : 𝕜)) := fun i ↦ by
      rw [map_smul, LinearMap.smul_apply, ← map_smul]
    simp_rw [hterm, ← map_sum]; congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [← h, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem piFiniteCLE_symm_apply [DecidableEq ι] (f : ι → E) :
    (piFiniteCLE 𝕜 E (ι := ι)).symm f = ∑ i : ι, tmul 𝕜 E (ι → 𝕜) (f i) (Pi.single i 1) := by
  apply (piFiniteCLE 𝕜 E (ι := ι)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_sum]; ext j; rw [Finset.sum_apply]
  have hterm : ∀ i : ι,
      piFiniteCLE 𝕜 E (ι := ι) (tmul 𝕜 E (ι → 𝕜) (f i) (Pi.single i (1 : 𝕜))) j =
        (Pi.single i (1 : 𝕜) : ι → 𝕜) j • f i := fun i ↦
    congrFun (piFiniteCLE_tmul 𝕜 E (f i) (Pi.single i (1 : 𝕜))) j
  simp_rw [hterm]; simp [Pi.single_apply]

end CanonicalCLEs

end CompletedProjectiveTensor

end LocallyConvex

end

/-! ### Part 5: Iterated completed projective tensor powers and Schwartz spaces -/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped BigOperators NNReal SchwartzMap TensorProduct

namespace LocallyConvex

section TensorPowDef

universe u v

/-- Bundled carrier and locally convex uniform structures used to construct iterated completed
projective tensor powers `CompletedProjectiveTensorPow`. -/
structure TensorPowSpace (𝕜 : Type u) [NormedField 𝕜] where
  /-- Underlying vector space carrier. -/
  carrier : Type (max u v)
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `𝕜`-module structure on `carrier`. -/
  module : Module 𝕜 carrier
  /-- Uniform space structure on `carrier`. -/
  uniformSpace : UniformSpace carrier
  /-- Uniform additive group compatibility on `carrier`. -/
  isUniformAddGroup : IsUniformAddGroup carrier
  /-- Polynormable locally convex structure on `carrier`. -/
  polynormableSpace : PolynormableSpace 𝕜 carrier

/-- Recursive construction of the `n`-th iterated completed projective tensor power bundle. -/
noncomputable def tensorPowSpace (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : ℕ → TensorPowSpace.{u, v} 𝕜
  | 0 =>
    { carrier := ULift.{v} 𝕜, addCommGroup := inferInstance, module := inferInstance
      uniformSpace := inferInstance, isUniformAddGroup := inferInstance
      polynormableSpace := (norm_withSeminorms 𝕜 (ULift.{v} 𝕜)).toPolynormableSpace }
  | n + 1 =>
    let prev := tensorPowSpace 𝕜 E n
    let _ := prev.addCommGroup; let _ := prev.module; let _ := prev.uniformSpace
    { carrier := CompletedProjectiveTensor 𝕜 prev.carrier E, addCommGroup := inferInstance
      module := inferInstance, uniformSpace := inferInstance
      isUniformAddGroup := inferInstance, polynormableSpace := inferInstance }

/-- The `n`-th iterated completed projective tensor power `E^{⊗̂_π n}` of a topological `𝕜`-vector
space `E`, defined recursively by `0 ↦ ULift 𝕜` and `n + 1 ↦ E^{⊗̂_π n} ⊗̂_π E`. -/
noncomputable def CompletedProjectiveTensorPow (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (n : ℕ) : Type (max u v) :=
  (tensorPowSpace 𝕜 E n).carrier

namespace CompletedProjectiveTensorPow

section Instances

variable {𝕜 : Type u} {E : Type v} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

noncomputable instance instAddCommGroup (n : ℕ) :
    AddCommGroup (CompletedProjectiveTensorPow 𝕜 E n) := (tensorPowSpace 𝕜 E n).addCommGroup
noncomputable instance instModule (n : ℕ) :
    Module 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) := (tensorPowSpace 𝕜 E n).module
noncomputable instance instUniformSpace (n : ℕ) :
    UniformSpace (CompletedProjectiveTensorPow 𝕜 E n) := (tensorPowSpace 𝕜 E n).uniformSpace
noncomputable instance instIsUniformAddGroup (n : ℕ) :
    IsUniformAddGroup (CompletedProjectiveTensorPow 𝕜 E n) :=
  (tensorPowSpace 𝕜 E n).isUniformAddGroup
noncomputable instance instPolynormableSpace (n : ℕ) :
    PolynormableSpace 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) :=
  (tensorPowSpace 𝕜 E n).polynormableSpace
noncomputable instance instContinuousSMul (n : ℕ) :
    ContinuousSMul 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) :=
  PolynormableSpace.continuousSMul 𝕜 _
noncomputable instance instModuleReal [NormedAlgebra ℝ 𝕜] (n : ℕ) :
    Module ℝ (CompletedProjectiveTensorPow 𝕜 E n) :=
  Module.compHom (CompletedProjectiveTensorPow 𝕜 E n) (algebraMap ℝ 𝕜)
noncomputable instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] (n : ℕ) :
    IsScalarTower ℝ 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] (n : ℕ) :
    LocallyConvexSpace ℝ (CompletedProjectiveTensorPow 𝕜 E n) :=
  (PolynormableSpace.withSeminorms 𝕜 _).toLocallyConvexSpace

noncomputable instance instCompleteSpace [CompleteSpace 𝕜] :
    ∀ n : ℕ, CompleteSpace (CompletedProjectiveTensorPow 𝕜 E n)
  | 0 => inferInstanceAs (CompleteSpace (ULift.{v} 𝕜))
  | n + 1 =>
    let prev := tensorPowSpace 𝕜 E n
    let _ := prev.addCommGroup; let _ := prev.module; let _ := prev.uniformSpace
    inferInstanceAs (CompleteSpace (CompletedProjectiveTensor 𝕜 prev.carrier E))

noncomputable instance instT2Space : ∀ n : ℕ, T2Space (CompletedProjectiveTensorPow 𝕜 E n)
  | 0 => inferInstanceAs (T2Space (ULift.{v} 𝕜))
  | n + 1 =>
    let prev := tensorPowSpace 𝕜 E n
    let _ := prev.addCommGroup; let _ := prev.module; let _ := prev.uniformSpace
    inferInstanceAs (T2Space (CompletedProjectiveTensor 𝕜 prev.carrier E))

end Instances

section FrechetAndNuclear

noncomputable instance instIsFrechetSpace {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] :
    ∀ n : ℕ, IsFrechetSpace 𝕜 (CompletedProjectiveTensorPow 𝕜 E n)
  | 0 => IsFrechetSpace.of_normed (𝕜 := 𝕜) (E := ULift.{v} 𝕜)
  | n + 1 =>
    let _ : IsFrechetSpace 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) := instIsFrechetSpace n
    IsFrechetSpace.completedProjectiveTensor (𝕜 := 𝕜)
      (E := CompletedProjectiveTensorPow 𝕜 E n) (F := E)

noncomputable instance instIsNuclearSpace {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E] :
    ∀ n : ℕ, IsNuclearSpace 𝕜 (CompletedProjectiveTensorPow 𝕜 E n)
  | 0 =>
    have : FiniteDimensional 𝕜 (ULift.{v} 𝕜) := Module.Finite.equiv ULift.moduleEquiv.symm
    IsNuclearSpace.of_finiteDimensional (𝕜 := 𝕜) (E := ULift.{v} 𝕜)
  | n + 1 =>
    let _ : IsNuclearSpace 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) := instIsNuclearSpace n
    IsNuclearSpace.completedProjectiveTensor (𝕜 := 𝕜)
      (E := CompletedProjectiveTensorPow 𝕜 E n) (F := E)

end FrechetAndNuclear

section Equivalences

variable (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Canonical equivalence identifying the `0`-th completed projective tensor power with `𝕜`. -/
noncomputable def powZeroCLE : CompletedProjectiveTensorPow 𝕜 E 0 ≃L[𝕜] 𝕜 :=
  (LinearIsometryEquiv.ulift (R := 𝕜) (E := 𝕜)).toContinuousLinearEquiv

/-- Canonical equivalence unfolding `CompletedProjectiveTensorPow 𝕜 E (n + 1)` into
`CompletedProjectiveTensor 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) E`. -/
noncomputable def powSuccCLE (n : ℕ) :
    CompletedProjectiveTensorPow 𝕜 E (n + 1) ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 (CompletedProjectiveTensorPow 𝕜 E n) E :=
  ContinuousLinearEquiv.refl 𝕜 _

end Equivalences

section PowOne

variable (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [CompleteSpace E] [T2Space E] [PolynormableSpace 𝕜 E]

/-- Canonical equivalence identifying the `1`-st completed projective tensor power with `E` when
`E` is complete, Hausdorff, and polynormable. -/
noncomputable def powOneCLE : CompletedProjectiveTensorPow 𝕜 E 1 ≃L[𝕜] E :=
  (powSuccCLE 𝕜 E 0).trans
    ((CompletedProjectiveTensor.congrCLE (powZeroCLE 𝕜 E) (ContinuousLinearEquiv.refl 𝕜 E)).trans
      (CompletedProjectiveTensor.leftUnitCLE 𝕜 E))

@[grind =]
theorem powOneCLE_tmul (c : 𝕜) (x : E) :
    powOneCLE 𝕜 E ((powSuccCLE 𝕜 E 0).symm
      (CompletedProjectiveTensor.tmul 𝕜 _ E ((powZeroCLE 𝕜 E).symm c) x)) = c • x := by
  change CompletedProjectiveTensor.leftUnitCLE 𝕜 E
      (CompletedProjectiveTensor.congrCLE (powZeroCLE 𝕜 E) (ContinuousLinearEquiv.refl 𝕜 E)
        (powSuccCLE 𝕜 E 0 ((powSuccCLE 𝕜 E 0).symm
          (CompletedProjectiveTensor.tmul 𝕜 _ E ((powZeroCLE 𝕜 E).symm c) x)))) = c • x
  rw [ContinuousLinearEquiv.apply_symm_apply, CompletedProjectiveTensor.congrCLE_tmul,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.refl_apply,
    CompletedProjectiveTensor.leftUnitCLE_tmul]

@[simp]
theorem powOneCLE_symm_apply (x : E) :
    (powOneCLE 𝕜 E).symm x = (powSuccCLE 𝕜 E 0).symm
      (CompletedProjectiveTensor.tmul 𝕜 _ E ((powZeroCLE 𝕜 E).symm 1) x) := by
  apply (powOneCLE 𝕜 E).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, powOneCLE_tmul, one_smul]

end PowOne

end CompletedProjectiveTensorPow

end TensorPowDef

end LocallyConvex

namespace SchwartzMap

/-- Canonical equivalence `𝓢(EuclideanSpace ℝ (Fin 0), ℂ) ≃L[ℂ] ℂ` given by evaluation at `0`. -/
noncomputable def zeroDimCLE : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) ≃L[ℂ] ℂ :=
  let fwdLM : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfwd : Continuous fwdLM := by
    refine WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 0)) ℂ) (norm_withSeminorms ℂ ℂ) fwdLM
      fun _ ↦ ⟨{(0, 0)}, 1, Seminorm.le_def.2 fun f ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    simpa [fwdLM, pow_zero, one_mul, norm_iteratedFDeriv_zero] using f.le_seminorm ℂ 0 0 0
  { toLinearMap := fwdLM
    invFun := fun c ↦ c • hermitePiSchwartz 0 Fin.elim0
    left_inv := fun f ↦ by
      ext x; rw [Subsingleton.elim x 0]; simp [fwdLM, hermitePiSchwartz_apply]
    right_inv := fun c ↦ by simp [fwdLM, hermitePiSchwartz_apply]
    continuous_toFun := hfwd
    continuous_invFun := continuous_id.smul continuous_const }

@[simp]
theorem zeroDimCLE_apply (f : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ)) : zeroDimCLE f = f 0 := rfl

@[simp]
theorem zeroDimCLE_symm_apply (c : ℂ) (x : EuclideanSpace ℝ (Fin 0)) :
    zeroDimCLE.symm c x = c := by
  change (c • hermitePiSchwartz 0 Fin.elim0) x = c
  simp [hermitePiSchwartz_apply]

/-- Iterated completed projective tensor equivalence identifying the `m`-th completed projective
tensor power of `𝓢(EuclideanSpace ℝ (Fin 1), ℂ)` with `𝓢(EuclideanSpace ℝ (Fin m), ℂ)`. -/
noncomputable def completedProjectiveTensorPowCLE :
    ∀ m : ℕ,
      LocallyConvex.CompletedProjectiveTensorPow ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) m ≃L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  | 0 => (LocallyConvex.CompletedProjectiveTensorPow.powZeroCLE ℂ _).trans zeroDimCLE.symm
  | m + 1 =>
    (LocallyConvex.CompletedProjectiveTensorPow.powSuccCLE ℂ _ m).trans
      ((LocallyConvex.CompletedProjectiveTensor.congrCLE
          (completedProjectiveTensorPowCLE m) (ContinuousLinearEquiv.refl ℂ _)).trans
        (completedProjectiveTensorCLE m 1))

@[simp]
theorem completedProjectiveTensorPowCLE_zero
    (z : LocallyConvex.CompletedProjectiveTensorPow ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) 0)
    (x : EuclideanSpace ℝ (Fin 0)) :
    completedProjectiveTensorPowCLE 0 z x =
      LocallyConvex.CompletedProjectiveTensorPow.powZeroCLE ℂ _ z := by
  change zeroDimCLE.symm (LocallyConvex.CompletedProjectiveTensorPow.powZeroCLE ℂ _ z) x = _
  simp

@[grind =]
theorem completedProjectiveTensorPowCLE_succ_tmul (m : ℕ)
    (u : LocallyConvex.CompletedProjectiveTensorPow ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) m)
    (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    completedProjectiveTensorPowCLE (m + 1)
        ((LocallyConvex.CompletedProjectiveTensorPow.powSuccCLE ℂ _ m).symm
          (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ u g)) =
      tensorMul (completedProjectiveTensorPowCLE m u) g := by
  change completedProjectiveTensorCLE m 1
      (LocallyConvex.CompletedProjectiveTensor.congrCLE
        (completedProjectiveTensorPowCLE m) (ContinuousLinearEquiv.refl ℂ _)
        (LocallyConvex.CompletedProjectiveTensorPow.powSuccCLE ℂ _ m
          ((LocallyConvex.CompletedProjectiveTensorPow.powSuccCLE ℂ _ m).symm
            (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ u g)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    LocallyConvex.CompletedProjectiveTensor.congrCLE_tmul, ContinuousLinearEquiv.refl_apply,
    completedProjectiveTensorCLE_tmul]

end SchwartzMap

end
