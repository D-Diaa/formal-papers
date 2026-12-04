/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.Separation
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Grothendieck's Tensor-Inductive Limit Caveat (Remark 4.5.1.3)

This module proves Grothendieck's general obstruction theorem on the non-commutation of completed
projective tensor products with strict LF inductive limits
(Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Ch. I, §1, No. 3,
Remark 1, p. 47):

Let $E$ be a non-normable Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let
$F = \varinjlim_{m \ge 0} F_m$ be a Hausdorff locally convex inductive limit of a strictly
increasing sequence of closed Fréchet subspaces $F_0 \subsetneq F_1 \subsetneq \cdots \subset F$
(a strict LF-space). Then the canonical continuous linear map
$$
  \varinjlim_{m \ge 0} (F_m \widehat{\otimes}_\pi E) \longrightarrow F \widehat{\otimes}_\pi E
$$
is **not** a linear topological isomorphism: there exists a linear functional $\Lambda$ on
$F \otimes_\pi E$ whose restriction to each step $F_m \otimes_\pi E$ is continuous (extending
continuously to every $F_m \widehat{\otimes}_\pi E$ and hence to the inductive limit
$\varinjlim_m (F_m \widehat{\otimes}_\pi E)$), yet $\Lambda$ fails to be continuous on
$F \otimes_\pi E$.

## Main declarations

- `exists_dual_unbounded_on_seminorm_closedBall_of_not_isNormableSpace`: on a non-normable
  locally convex space $E$, no continuous seminorm $p$ bounds every continuous linear functional
  $\psi \in E'$ on its closed unit ball $\{p \le 1\}$.
- `StrictLFSequence`: a strictly increasing defining sequence of Fréchet subspaces
  $F_0 \subsetneq F_1 \subsetneq \cdots$ exhausting $F$ with its locally convex inductive limit
  topology.
- `exists_inductive_continuous_not_projectiveTensor_continuous`: constructs $\Lambda$ continuous
  on every step $F_m \otimes_\pi E$ yet discontinuous on $F \otimes_\pi E$.
- `grothendieck_not_continuousLinearEquiv_inductive_completedProjectiveTensor`: no continuous
  linear equivalence between $\varinjlim_m (F_m \widehat{\otimes}_\pi E)$ and
  $F \widehat{\otimes}_\pi E$ can intertwine the canonical step inclusions.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function LocallyConvex Set Topology
open scoped ComplexOrder NNReal TensorProduct

namespace PeriodicSchauder

section NonNormableDual

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- On a non-normable locally convex space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
for every continuous seminorm $p$ on $E$, there exists a continuous linear functional
$\psi \in E'$ that is unbounded on the closed unit ball $\{x \in E \mid p(x) \le 1\}$. -/
theorem exists_dual_unbounded_on_seminorm_closedBall_of_not_isNormableSpace
    (hnot : ¬ IsNormableSpace 𝕜 E) {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ ψ : E →L[𝕜] 𝕜, ∀ M : ℝ, ∃ e : E, p e ≤ 1 ∧ M < ‖ψ e‖ := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  let S : Set E := p.closedBall 0 1
  have hnot_bdd : ¬ IsVonNBounded 𝕜 S := by
    intro hS_bdd
    apply hnot
    refine ⟨p, (PolynormableSpace.withSeminorms 𝕜 E).congr ?_ ?_⟩
    · intro _
      exact ⟨{⟨p, hp⟩}, 1, by simp⟩
    · rintro ⟨q, hq⟩
      have hqS : BddAbove (q '' S) :=
        ((PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bddAbove.mp hS_bdd)
          ⟨q, hq⟩
      obtain ⟨M, hM⟩ := hqS
      let M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hle : q ≤ M'.toNNReal • p := by
        have hsub : ∀ x : E, p x ≤ 1 → (M'⁻¹.toNNReal • q) x ≤ 1 := fun x hx ↦ by
          change (M'⁻¹.toNNReal : ℝ) * q x ≤ 1
          rw [Real.coe_toNNReal _ (inv_nonneg.mpr hM'_pos.le)]
          have hqx : q x ≤ M' := (hM (mem_image_of_mem q (by simpa [S] using hx))).trans
            (le_max_left M 1)
          exact (mul_le_mul_of_nonneg_left hqx (inv_nonneg.mpr hM'_pos.le)).trans_eq
            (inv_mul_cancel₀ hM'_pos.ne')
        have hinv := Seminorm.le_inv_smul_of_le_one_of_le (p₀ := p) (q := M'⁻¹.toNNReal • q)
          one_pos hsub
        intro x
        have hx' := hinv x
        change (M'⁻¹.toNNReal : ℝ) * q x ≤ ((1 : ℝ)⁻¹.toNNReal : ℝ) * p x at hx'
        rw [inv_one, Real.toNNReal_one, NNReal.coe_one, one_mul,
          Real.coe_toNNReal _ (inv_nonneg.mpr hM'_pos.le)] at hx'
        change q x ≤ (M'.toNNReal : ℝ) * p x
        rw [Real.coe_toNNReal _ hM'_pos.le]
        calc q x = M' * (M'⁻¹ * q x) := by field_simp [hM'_pos.ne']
          _ ≤ M' * p x := mul_le_mul_of_nonneg_left hx' hM'_pos.le
      refine ⟨{()}, M'.toNNReal, ?_⟩
      simpa only [Finset.sup_singleton, Seminorm.comp_id] using hle
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded] at hnot_bdd
  push Not at hnot_bdd
  obtain ⟨ψ, hψ_unbdd⟩ := hnot_bdd
  refine ⟨ψ, fun M ↦ ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : 𝕜)] at hψ_unbdd
  push Not at hψ_unbdd
  obtain ⟨_, ⟨e, heS, rfl⟩, heM⟩ := not_subset.mp (hψ_unbdd M)
  refine ⟨e, ?_, ?_⟩
  · simpa [S, Seminorm.mem_closedBall_zero] using heS
  · simpa [Metric.mem_closedBall, dist_zero_right] using heM

end NonNormableDual

/-- A strictly increasing defining sequence of Fréchet subspaces `step m ⊊ step (m + 1)`
exhausting a vector space `F`, presenting `F` as a strict LF-space under the locally convex
inductive limit topology `StrictLFSequence.topology`. -/
structure StrictLFSequence (𝕜 F : Type*) [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] where
  /-- The `m`-th Fréchet subspace of `F`. -/
  step : ℕ → Submodule 𝕜 F
  /-- Uniform structure on each step `step m`. -/
  stepUniform : ∀ m, UniformSpace (step m)
  /-- Each step is a Fréchet space. -/
  stepFrechet : ∀ m, @IsFrechetSpace 𝕜 (step m) _ _ _ (stepUniform m)
  /-- Monotonicity `step m ≤ step (m + 1)`. -/
  mono : Monotone step
  /-- Strict containment `step m < step (m + 1)` at every level. -/
  strictMono : ∀ m, step m < step (m + 1)
  /-- Exhaustion `⋃ m, step m = univ`. -/
  iUnion_eq : (⋃ m, (step m : Set F)) = Set.univ
  /-- Each transition inclusion `step m ↪ step (m + 1)` is a topological embedding (strictness). -/
  isEmbedding_step : ∀ m,
    @Topology.IsEmbedding (step m) (step (m + 1))
      (stepUniform m).toTopologicalSpace (stepUniform (m + 1)).toTopologicalSpace
      (Submodule.inclusion (mono (Nat.le_succ m)))

section GrothendieckCaveat

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsFrechetSpace 𝕜 E]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

namespace StrictLFSequence

variable (S : StrictLFSequence 𝕜 F)

/-- Type alias for the `m`-th Fréchet step `S.step m` carrying its canonical uniform structure. -/
abbrev Step (m : ℕ) : Type _ := S.step m

/-- The canonical inclusion `step m →ₗ[𝕜] F`. -/
def incl (m : ℕ) : S.step m →ₗ[𝕜] F := (S.step m).subtype

@[simp] theorem incl_apply (m : ℕ) (x : S.step m) : S.incl m x = (x : F) := rfl

/-- The locally convex inductive limit topology on `F` induced by `S`. -/
@[instance_reducible]
def topology : TopologicalSpace F :=
  @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ S.step m) F _ _
    (fun m ↦ (S.stepUniform m).toTopologicalSpace) _ _
    (fun m ↦ (S.incl m).restrictScalars ℝ)

/-- Every element of `F` belongs to some step `S.step m`. -/
theorem exists_mem_step (x : F) : ∃ m : ℕ, x ∈ S.step m := by
  have hx : x ∈ ⋃ m, (S.step m : Set F) := S.iUnion_eq.symm ▸ Set.mem_univ x
  simpa only [Set.mem_iUnion, SetLike.mem_coe] using hx

/-- The step inclusion `S.incl m` as a continuous linear map into `(F, S.topology)`. -/
def inclCLM (m : ℕ) :
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    let _ : TopologicalSpace F := S.topology
    S.step m →L[𝕜] F :=
  let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
  let _ : TopologicalSpace F := S.topology
  { toLinearMap := S.incl m
    cont := @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun k ↦ S.step k) F _ _
      (fun k ↦ (S.stepUniform k).toTopologicalSpace) _ _
      (fun k ↦ (S.incl k).restrictScalars ℝ) m }

@[simp] theorem inclCLM_apply (m : ℕ) (x : S.step m) : S.inclCLM m x = (x : F) := rfl

/-- Given closedness of each step `S.step m` in the inductive limit topology `S.topology`,
Hahn–Banach produces continuous `𝕜`-linear functionals `φ m : F →L[𝕜] 𝕜` and vectors
`y m ∈ S.step (m + 1)` with `φ m = 0` on `S.step m` and `φ m (y m) = 1`. -/
theorem exists_separating_duals
    (hclosed : ∀ m, @IsClosed F S.topology (S.step m : Set F)) :
    let _ : TopologicalSpace F := S.topology
    ∃ (φ : ℕ → (F →L[𝕜] 𝕜)) (y : ℕ → F),
      (∀ m, y m ∈ S.step (m + 1)) ∧
      (∀ m, ∀ x ∈ S.step m, φ m x = 0) ∧
      (∀ m, φ m (y m) = 1) := by
  have hstepSMul : ∀ m, @ContinuousSMul 𝕜 (S.step m) _ _ (S.stepUniform m).toTopologicalSpace :=
    fun m ↦
      let _ : UniformSpace (S.step m) := S.stepUniform m
      have _ : IsFrechetSpace 𝕜 (S.step m) := S.stepFrechet m
      have _ : PolynormableSpace 𝕜 (S.step m) := IsFrechetSpace.polynormableSpace (𝕜 := 𝕜)
      (PolynormableSpace.withSeminorms 𝕜 (S.step m)).continuousSMul
  let _ : TopologicalSpace F := S.topology
  have _ : IsTopologicalAddGroup F := inferInstance
  have _ : ContinuousSMul ℝ F := inferInstance
  have _ : LocallyConvexSpace ℝ F := inferInstance
  have _ : ContinuousSMul 𝕜 F :=
    @TauCeti.FinalLocallyConvexTopology.continuousSMul ℕ (fun m ↦ S.step m) F 𝕜 _ _ _ _ _
      (fun m ↦ (S.stepUniform m).toTopologicalSpace) hstepSMul _ _ _ _ S.incl
  have hchoose : ∀ m : ℕ, ∃ (φ : F →L[𝕜] 𝕜) (y : F),
      y ∈ S.step (m + 1) ∧ (∀ x ∈ S.step m, φ x = 0) ∧ φ y = 1 := fun m ↦ by
    have hlt := S.strictMono m
    obtain ⟨y, hy1, hy0⟩ : ∃ y ∈ S.step (m + 1), y ∉ S.step m := by
      by_contra! hall
      exact hlt.not_ge hall
    have hconv : Convex ℝ (S.step m : Set F) := ((S.step m).restrictScalars ℝ).convex
    obtain ⟨gK, s, hgK_lt, hsy⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv (hclosed m) hy0
    have hgK_zero : ∀ x ∈ S.step m, gK x = 0 := fun x hx ↦ by
      by_contra hne
      have hsub : ∀ c : 𝕜, RCLike.re (gK (c • x)) < s := fun c ↦
        hgK_lt (c • x) ((S.step m).smul_mem c hx)
      let c : 𝕜 := ((|s| + 1 : ℝ) : 𝕜) * (gK x)⁻¹
      have h1 := hsub c
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one,
        RCLike.ofReal_re] at h1
      linarith [le_abs_self s]
    have hgK_ne : gK y ≠ 0 := by
      intro h0
      have hs0 : (0 : ℝ) < s := by
        simpa only [map_zero] using hgK_lt 0 (S.step m).zero_mem
      have hre : RCLike.re (gK y) = 0 := by rw [h0, map_zero]
      linarith
    refine ⟨(gK y)⁻¹ • gK, y, hy1, fun x hx ↦ ?_, ?_⟩
    · simp [hgK_zero x hx]
    · simp [inv_mul_cancel₀ hgK_ne]
  choose φ y hy1 hφ0 hφy using hchoose
  exact ⟨φ, y, hy1, hφ0, hφy⟩

end StrictLFSequence

/-- Helper construction of the Grothendieck functional `Λ` together with its finite-step
truncations `Λtrunc m : CompletedProjectiveTensor 𝕜 F E →L[𝕜] 𝕜` that agree with `Λ` on
`S.step m ⊗ E`. -/
private theorem exists_grothendieck_functional_with_truncations
    (S : StrictLFSequence 𝕜 F)
    (hclosed : ∀ m, @IsClosed F S.topology (S.step m : Set F))
    (hnot : ¬ IsNormableSpace 𝕜 E) :
    let _ : TopologicalSpace F := S.topology
    ∃ (Λ : ProjectiveTensor 𝕜 F E →ₗ[𝕜] 𝕜)
      (Λtrunc : ℕ → CompletedProjectiveTensor 𝕜 F E →L[𝕜] 𝕜),
      (∀ (m : ℕ) (x : F) (e : E), x ∈ S.step m →
        Λtrunc m (CompletedProjectiveTensor.tmul 𝕜 F E x e) =
          Λ (ProjectiveTensor.tmul 𝕜 F E x e)) ∧
      (∀ {m n : ℕ}, m ≤ n →
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        ∀ u : CompletedProjectiveTensor 𝕜 (S.step m) E,
          Λtrunc n (CompletedProjectiveTensor.map (S.inclCLM m)
            (ContinuousLinearMap.id 𝕜 E) u) =
          Λtrunc m (CompletedProjectiveTensor.map (S.inclCLM m)
            (ContinuousLinearMap.id 𝕜 E) u)) ∧
      ¬ Continuous Λ := by
  have hstepSMul : ∀ m, @ContinuousSMul 𝕜 (S.step m) _ _ (S.stepUniform m).toTopologicalSpace :=
    fun m ↦
      let _ : UniformSpace (S.step m) := S.stepUniform m
      have _ : IsFrechetSpace 𝕜 (S.step m) := S.stepFrechet m
      have _ : PolynormableSpace 𝕜 (S.step m) := IsFrechetSpace.polynormableSpace (𝕜 := 𝕜)
      (PolynormableSpace.withSeminorms 𝕜 (S.step m)).continuousSMul
  let _ : TopologicalSpace F := S.topology
  have : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜)
  have : T2Space E := IsFrechetSpace.t2Space (𝕜 := 𝕜)
  have : LocallyConvexSpace ℝ E := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜)
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : IsTopologicalAddGroup F := inferInstance
  have : ContinuousSMul ℝ F := inferInstance
  have : LocallyConvexSpace ℝ F := inferInstance
  have : ContinuousSMul 𝕜 F :=
    @TauCeti.FinalLocallyConvexTopology.continuousSMul ℕ (fun m ↦ S.step m) F 𝕜 _ _ _ _ _
      (fun m ↦ (S.stepUniform m).toTopologicalSpace) hstepSMul _ _ _ _ S.incl
  have : PolynormableSpace 𝕜 F :=
    @TauCeti.FinalLocallyConvexTopology.polynormableSpace ℕ (fun m ↦ S.step m) F 𝕜 _ _ _ _ _
      (fun m ↦ (S.stepUniform m).toTopologicalSpace) hstepSMul _ _ _ _ S.incl
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  obtain ⟨φ, y, hy1, hφ0, hφy⟩ := S.exists_separating_duals hclosed
  have hstep_ψ : ∀ (m : ℕ) (prev : Fin m → (E →L[𝕜] 𝕜)),
      ∃ ψ : E →L[𝕜] 𝕜, ∀ M : ℝ, ∃ e : E,
        (p m ⊔ (Finset.univ.sup fun j : Fin m ↦ (normSeminorm 𝕜 𝕜).comp (prev j).toLinearMap)) e
          ≤ 1 ∧ M < ‖ψ e‖ := fun m prev ↦ by
    let r : Seminorm 𝕜 E :=
      p m ⊔ (Finset.univ.sup fun j : Fin m ↦ (normSeminorm 𝕜 𝕜).comp (prev j).toLinearMap)
    have hr_cont : Continuous r :=
      (hp.continuous_seminorm m).sup
        (Seminorm.continuous_finsetSup fun j _ ↦ continuous_norm.comp (prev j).continuous)
    exact exists_dual_unbounded_on_seminorm_closedBall_of_not_isNormableSpace hnot hr_cont
  let ψRec : ∀ m : ℕ, Fin m → (E →L[𝕜] 𝕜) := Nat.rec (fun i ↦ i.elim0) fun m prev ↦
    Fin.snoc (α := fun _ ↦ E →L[𝕜] 𝕜) prev (hstep_ψ m prev).choose
  let ψ : ℕ → (E →L[𝕜] 𝕜) := fun m ↦ (hstep_ψ m (ψRec m)).choose
  have hψRec_eq : ∀ (m : ℕ) (j : Fin m), ψRec m j = ψ j.1 := fun m ↦ by
    induction m with
    | zero => intro j; exact j.elim0
    | succ m ih =>
      refine Fin.lastCases ?_ fun j ↦ ?_
      · simp [ψRec, ψ]
      · exact (Fin.snoc_castSucc (α := fun _ ↦ E →L[𝕜] 𝕜)
          (hstep_ψ m (ψRec m)).choose (ψRec m) j).trans (ih j)
  have hψ_unbdd : ∀ (m : ℕ) (M : ℝ), ∃ e : E,
      p m e ≤ 1 ∧ (∀ j < m, ‖ψ j e‖ ≤ 1) ∧ M < ‖ψ m e‖ := fun m M ↦ by
    obtain ⟨e, he_le, heM⟩ := (hstep_ψ m (ψRec m)).choose_spec M
    refine ⟨e, le_trans (le_sup_left (a := p m) _) he_le, fun j hj ↦ ?_, heM⟩
    have hj_le : ((normSeminorm 𝕜 𝕜).comp (ψRec m ⟨j, hj⟩).toLinearMap) e ≤ 1 := by
      refine le_trans ?_ (le_trans (le_sup_right (a := p m) _) he_le)
      exact (Finset.le_sup (f := fun i : Fin m ↦
        (normSeminorm 𝕜 𝕜).comp (ψRec m i).toLinearMap) (Finset.mem_univ ⟨j, hj⟩)) e
    simpa [hψRec_eq m ⟨j, hj⟩] using hj_le
  let Bfun : F → E → 𝕜 := fun x e ↦ ∑' m : ℕ, φ m x * ψ m e
  have hBfun_eq_sum : ∀ {N : ℕ} {x : F}, x ∈ S.step N → ∀ e : E,
      Bfun x e = ∑ m ∈ Finset.range N, φ m x * ψ m e := fun {N} {x} hx e ↦ by
    refine tsum_eq_sum fun m hm ↦ ?_
    have hge : N ≤ m := by simpa [Finset.mem_range] using hm
    simp [hφ0 m x (S.mono hge hx)]
  have hB_add_left : ∀ x₁ x₂ : F, ∀ e : E, Bfun (x₁ + x₂) e = Bfun x₁ e + Bfun x₂ e := by
    intro x₁ x₂ e
    obtain ⟨N₁, hN₁⟩ := S.exists_mem_step x₁
    obtain ⟨N₂, hN₂⟩ := S.exists_mem_step x₂
    let N := max N₁ N₂
    have hx₁ : x₁ ∈ S.step N := S.mono (le_max_left _ _) hN₁
    have hx₂ : x₂ ∈ S.step N := S.mono (le_max_right _ _) hN₂
    rw [hBfun_eq_sum ((S.step N).add_mem hx₁ hx₂), hBfun_eq_sum hx₁, hBfun_eq_sum hx₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_add, add_mul]
  have hB_smul_left : ∀ (c : 𝕜) (x : F) (e : E), Bfun (c • x) e = c * Bfun x e := by
    intro c x e
    obtain ⟨N, hN⟩ := S.exists_mem_step x
    rw [hBfun_eq_sum ((S.step N).smul_mem c hN), hBfun_eq_sum hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]
  have hB_add_right : ∀ (x : F) (e₁ e₂ : E), Bfun x (e₁ + e₂) = Bfun x e₁ + Bfun x e₂ := by
    intro x e₁ e₂
    obtain ⟨N, hN⟩ := S.exists_mem_step x
    rw [hBfun_eq_sum hN, hBfun_eq_sum hN, hBfun_eq_sum hN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_add, mul_add]
  have hB_smul_right : ∀ (x : F) (c : 𝕜) (e : E), Bfun x (c • e) = c * Bfun x e := by
    intro x c e
    obtain ⟨N, hN⟩ := S.exists_mem_step x
    rw [hBfun_eq_sum hN, hBfun_eq_sum hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]; ring
  let B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦
        { toFun := fun e ↦ Bfun x e
          map_add' := hB_add_right x
          map_smul' := hB_smul_right x }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext (hB_add_left x₁ x₂)
      map_smul' := fun c x ↦ LinearMap.ext (hB_smul_left c x) }
  let Λ : ProjectiveTensor 𝕜 F E →ₗ[𝕜] 𝕜 :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv 𝕜 F E).toLinearMap
  let termCLM : ℕ → CompletedProjectiveTensor 𝕜 F E →L[𝕜] 𝕜 := fun j ↦ by
    let Bj : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜 :=
      { toFun := fun x ↦ (φ j x) • (ψ j).toLinearMap
        map_add' := fun x₁ x₂ ↦ by ext e; simp [add_mul]
        map_smul' := fun c x ↦ by ext e; simp [mul_assoc] }
    let fj : ProjectiveTensor 𝕜 F E →ₗ[𝕜] 𝕜 :=
      (TensorProduct.lift Bj).comp (ProjectiveTensor.equiv 𝕜 F E).toLinearMap
    have hfj : Continuous fj := by
      refine WithSeminorms.continuous_of_isBounded
        (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := F) (F := E))
        (norm_withSeminorms 𝕜 𝕜) fj fun _ ↦ ?_
      let qj : Seminorm 𝕜 F := (normSeminorm 𝕜 𝕜).comp (φ j).toLinearMap
      let rj : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp (ψ j).toLinearMap
      have hqj : Continuous qj := continuous_norm.comp (φ j).continuous
      have hrj : Continuous rj := continuous_norm.comp (ψ j).continuous
      refine ⟨{(⟨qj, hqj⟩, ⟨rj, hrj⟩)}, 1, ?_⟩
      rw [Finset.sup_singleton, one_smul]
      refine Seminorm.le_def.2 fun u ↦ ?_
      change (normSeminorm 𝕜 𝕜) (TensorProduct.lift Bj u.toTensorProduct) ≤
        (qj.projectiveTensor rj) u.toTensorProduct
      have hle := Seminorm.apply_lift_le_mul_projectiveTensor qj rj (normSeminorm 𝕜 𝕜) Bj
        (fun x e ↦ by
          change ‖φ j x * ψ j e‖ ≤ 1 * ‖φ j x‖ * ‖ψ j e‖
          rw [norm_mul, one_mul]) u.toTensorProduct
      rwa [one_mul] at hle
    exact (ContinuousLinearMap.mk fj hfj).fromCompletion
  have hterm_tmul : ∀ (j : ℕ) (x : F) (e : E),
      termCLM j (CompletedProjectiveTensor.tmul 𝕜 F E x e) = φ j x * ψ j e := fun j x e ↦ by
    simp [termCLM, CompletedProjectiveTensor.tmul_apply,
      ContinuousLinearMap.fromCompletion_apply_coe]
  let Λtrunc : ℕ → CompletedProjectiveTensor 𝕜 F E →L[𝕜] 𝕜 :=
    fun m ↦ ∑ j ∈ Finset.range m, termCLM j
  have hΛtrunc_tmul : ∀ (m : ℕ) (x : F) (e : E),
      Λtrunc m (CompletedProjectiveTensor.tmul 𝕜 F E x e) =
        ∑ j ∈ Finset.range m, φ j x * ψ j e := fun m x e ↦ by
    change (∑ j ∈ Finset.range m, termCLM j) (CompletedProjectiveTensor.tmul 𝕜 F E x e) = _
    rw [sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_tmul j x e
  refine ⟨Λ, Λtrunc, ?_, ?_, ?_⟩
  · intro m x e hx
    rw [hΛtrunc_tmul]
    exact (hBfun_eq_sum hx e).symm
  · intro m n hmn
    dsimp only
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    intro u
    let ιm := CompletedProjectiveTensor.map (S.inclCLM m) (ContinuousLinearMap.id 𝕜 E)
    have hEq : (Λtrunc n).comp ιm = (Λtrunc m).comp ιm := by
      apply CompletedProjectiveTensor.continuousLinearMap_ext
      intro x e
      simp only [ContinuousLinearMap.comp_apply, ιm, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply, hΛtrunc_tmul]
      have hx_m : (S.inclCLM m x : F) ∈ S.step m := x.2
      have hx_n : (S.inclCLM m x : F) ∈ S.step n := S.mono hmn x.2
      rw [← hBfun_eq_sum hx_n e, ← hBfun_eq_sum hx_m e]
    exact DFunLike.congr_fun hEq u
  · intro hΛ_cont
    have hnorm_cont : Continuous ((normSeminorm 𝕜 𝕜).comp Λ) := continuous_norm.comp hΛ_cont
    obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_of_continuous
      (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := F) (F := E)) _ hnorm_cont
    let q : Seminorm 𝕜 F := s.sup fun pq ↦ pq.1.1
    let rE : Seminorm 𝕜 E := s.sup fun pq ↦ pq.2.1
    have hrE_cont : Continuous rE := Seminorm.continuous_finsetSup fun pq _ ↦ pq.2.2
    obtain ⟨t, D, _, hrE_le⟩ := Seminorm.bound_of_continuous hp rE hrE_cont
    let K : ℕ := t.sup id
    have hrE_pK : rE ≤ D • p K := hrE_le.trans <|
      IsOrderedSMul.smul_le_smul_left _ _
        (Finset.sup_le fun k hk ↦ hp_mono (Finset.le_sup (f := id) hk)) D
    have htmul_bound : ∀ (x : F) (e : E), ‖Bfun x e‖ ≤ (C : ℝ) * (D : ℝ) * q x * p K e := by
      intro x e
      have h1 := hbound (ProjectiveTensor.tmul 𝕜 F E x e)
      change ‖Bfun x e‖ ≤ (C : ℝ) * (s.sup (ProjectiveTensor.seminormFamily 𝕜 F E))
        (ProjectiveTensor.tmul 𝕜 F E x e) at h1
      have h2 : (s.sup (ProjectiveTensor.seminormFamily 𝕜 F E))
          (ProjectiveTensor.tmul 𝕜 F E x e) ≤ q x * rE e := by
        rw [Seminorm.finset_sup_apply]
        have hnn : (s.sup fun i ↦
            NNReal.mk ((ProjectiveTensor.seminormFamily 𝕜 F E i) (ProjectiveTensor.tmul 𝕜 F E x e))
              (apply_nonneg _ _)) ≤
            NNReal.mk (q x * rE e) (mul_nonneg (apply_nonneg q x) (apply_nonneg rE e)) := by
          refine Finset.sup_le fun pq hpq ↦ ?_
          change (ProjectiveTensor.seminormFamily 𝕜 F E pq) (ProjectiveTensor.tmul 𝕜 F E x e) ≤
            q x * rE e
          rw [ProjectiveTensor.seminormFamily_apply]
          have hle := pq.1.1.projectiveTensor_tmul_le pq.2.1 x e
          have hq1 : pq.1.1 x ≤ q x := (Finset.le_sup (f := fun z ↦ z.1.1) hpq) x
          have hr1 : pq.2.1 e ≤ rE e := (Finset.le_sup (f := fun z ↦ z.2.1) hpq) e
          exact hle.trans (mul_le_mul hq1 hr1 (apply_nonneg _ _) (apply_nonneg q x))
        exact_mod_cast hnn
      have h3 : rE e ≤ (D : ℝ) * p K e := hrE_pK e
      calc ‖Bfun x e‖ ≤ (C : ℝ) * (q x * rE e) := h1.trans (mul_le_mul_of_nonneg_left h2 C.2)
        _ ≤ (C : ℝ) * (q x * ((D : ℝ) * p K e)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 (apply_nonneg q x)) C.2
        _ = (C : ℝ) * (D : ℝ) * q x * p K e := by ring
    let S_tail : ℝ := ∑ j ∈ Finset.range K, ‖φ j (y K)‖
    let M : ℝ := (C : ℝ) * (D : ℝ) * q (y K) + S_tail + 1
    obtain ⟨e, he_pK, he_prev, he_M⟩ := hψ_unbdd K M
    have hBe : Bfun (y K) e = (∑ j ∈ Finset.range K, φ j (y K) * ψ j e) + ψ K e := by
      rw [hBfun_eq_sum (hy1 K), Finset.sum_range_succ, hφy K, one_mul]
    have htail_le : ‖∑ j ∈ Finset.range K, φ j (y K) * ψ j e‖ ≤ S_tail := by
      calc ‖∑ j ∈ Finset.range K, φ j (y K) * ψ j e‖
          ≤ ∑ j ∈ Finset.range K, ‖φ j (y K) * ψ j e‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, ‖φ j (y K)‖ := Finset.sum_le_sum fun j hj ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (he_prev j (Finset.mem_range.mp hj))
    have hlower : ‖ψ K e‖ - S_tail ≤ ‖Bfun (y K) e‖ := by
      have htri : ‖ψ K e‖ ≤ ‖Bfun (y K) e‖ + ‖∑ j ∈ Finset.range K, φ j (y K) * ψ j e‖ := by
        have hsub : ψ K e = Bfun (y K) e - ∑ j ∈ Finset.range K, φ j (y K) * ψ j e := by
          rw [hBe]; ring
        rw [hsub]
        exact norm_sub_le _ _
      linarith
    have hupper : ‖Bfun (y K) e‖ ≤ (C : ℝ) * (D : ℝ) * q (y K) := by
      have h := htmul_bound (y K) e
      have hnonneg : 0 ≤ (C : ℝ) * (D : ℝ) * q (y K) :=
        mul_nonneg (mul_nonneg C.2 D.2) (apply_nonneg q (y K))
      exact h.trans (mul_le_of_le_one_right hnonneg he_pK)
    linarith

/-- **Grothendieck's Tensor-Inductive Limit Caveat (Remark 4.5.1.3)**:
Let `E` be a non-normable Fréchet space over `𝕜 ∈ {ℝ, ℂ}`, and let `S` be a strictly increasing
defining sequence of closed Fréchet subspaces `F_m ⊊ F_{m+1}` presenting `F = ⋃ m, F_m` with its
locally convex inductive limit topology.

Then there exists a `𝕜`-linear functional `Λ : ProjectiveTensor 𝕜 F E →ₗ[𝕜] 𝕜` such that:
1. On every step `F_m`, the restriction `Λ ∘ (incl m ⊗ id_E)` is continuous on
   `ProjectiveTensor 𝕜 (F_m) E`,
2. Yet `Λ` is **not** continuous on `ProjectiveTensor 𝕜 F E`. -/
theorem exists_inductive_continuous_not_projectiveTensor_continuous
    (S : StrictLFSequence 𝕜 F)
    (hclosed : ∀ m, @IsClosed F S.topology (S.step m : Set F))
    (hnot : ¬ IsNormableSpace 𝕜 E) :
    let _ : TopologicalSpace F := S.topology
    ∃ Λ : ProjectiveTensor 𝕜 F E →ₗ[𝕜] 𝕜,
      (∀ m : ℕ,
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        Continuous (Λ.comp (ProjectiveTensor.map (S.inclCLM m)
          (ContinuousLinearMap.id 𝕜 E)).toLinearMap)) ∧
      ¬ Continuous Λ := by
  let _ : TopologicalSpace F := S.topology
  obtain ⟨Λ, Λtrunc, hagree, -, hnot_cont⟩ :=
    exists_grothendieck_functional_with_truncations (𝕜 := 𝕜) (E := E) S hclosed hnot
  refine ⟨Λ, fun m ↦ ?_, hnot_cont⟩
  let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
  let compCLM : ProjectiveTensor 𝕜 (S.step m) E →L[𝕜] 𝕜 :=
    ((Λtrunc m).comp (UniformSpace.Completion.toComplL (S := 𝕜))).comp
      (ProjectiveTensor.map (S.inclCLM m) (ContinuousLinearMap.id 𝕜 E))
  have hEq : Λ.comp (ProjectiveTensor.map (S.inclCLM m) (ContinuousLinearMap.id 𝕜 E)).toLinearMap =
      compCLM.toLinearMap := by
    apply ProjectiveTensor.linearMap_ext
    intro x e
    change Λ (ProjectiveTensor.tmul 𝕜 F E (S.incl m x) e) =
      Λtrunc m (CompletedProjectiveTensor.tmul 𝕜 F E (S.incl m x) e)
    exact (hagree m (S.incl m x) e x.2).symm
  rw [hEq]
  exact compCLM.continuous

/-- The `m`-th completed projective tensor product step `S.step m ⊗̂_π E'`. -/
abbrev StrictLFSequence.StepTensor (S : StrictLFSequence 𝕜 F) (E' : Type*)
    [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] (m : ℕ) : Type _ :=
  let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
  CompletedProjectiveTensor 𝕜 (S.step m) E'

/-- For `m ≤ n`, the step inclusion `S.step m → S.step n` is continuous with respect to the step
Fréchet topologies. -/
theorem StrictLFSequence.continuous_inclusion (S : StrictLFSequence 𝕜 F) {m n : ℕ} (hmn : m ≤ n) :
    @Continuous (S.step m) (S.step n) (S.stepUniform m).toTopologicalSpace
      (S.stepUniform n).toTopologicalSpace (Submodule.inclusion (S.mono hmn)) := by
  induction hmn with
  | refl => exact @continuous_id (S.step m) (S.stepUniform m).toTopologicalSpace
  | @step k hmk ih =>
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    let _ : TopologicalSpace (S.step k) := (S.stepUniform k).toTopologicalSpace
    let _ : TopologicalSpace (S.step (k + 1)) := (S.stepUniform (k + 1)).toTopologicalSpace
    exact (S.isEmbedding_step k).continuous.comp ih

/-- **Non-Isomorphism of `lim_→ (F_m ⊗̂_π E)` and `F ⊗̂_π E` (Remark 4.5.1.3)**:
Under the hypotheses of Grothendieck's caveat (a non-normable Fréchet space `E` and a strict
LF-space `F = ⋃ m, F_m` with strictly increasing closed Fréchet steps `F_m ⊊ F_{m+1}`), no
continuous linear equivalence `e : I ≃L[𝕜] CompletedProjectiveTensor 𝕜 F E` from a locally convex
inductive limit `I = lim_→ (F_m ⊗̂_π E)` (equipped with `TauCeti.finalLocallyConvexTopology` along
linear maps `j m : F_m ⊗̂_π E →ₗ[𝕜] I`) can intertwine the canonical step maps
`CompletedProjectiveTensor.map (incl m) id`. -/
theorem grothendieck_not_continuousLinearEquiv_inductive_completedProjectiveTensor
    (S : StrictLFSequence 𝕜 F)
    (hclosed : ∀ m, @IsClosed F S.topology (S.step m : Set F))
    (hnot : ¬ IsNormableSpace 𝕜 E)
    {I : Type*} [AddCommGroup I] [Module 𝕜 I] [Module ℝ I] [IsScalarTower ℝ 𝕜 I]
    (j : ∀ m : ℕ, S.StepTensor E m →ₗ[𝕜] I)
    (e :
      let _ : TopologicalSpace F := S.topology
      let _ : TopologicalSpace I :=
        @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ S.StepTensor E m) I
          (fun m ↦
            let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
            inferInstance)
          (fun m ↦
            let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
            inferInstance)
          (fun m ↦
            let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
            inferInstance)
          _ _ (fun m ↦ (j m).restrictScalars ℝ)
      I ≃L[𝕜] CompletedProjectiveTensor 𝕜 F E)
    (hcompat : ∀ (m : ℕ) (u : S.StepTensor E m),
      let _ : TopologicalSpace F := S.topology
      let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
      e (j m u) = CompletedProjectiveTensor.map (S.inclCLM m)
        (ContinuousLinearMap.id 𝕜 E) u) :
    False := by
  let _ : TopologicalSpace F := S.topology
  let _ : TopologicalSpace I :=
    @TauCeti.finalLocallyConvexTopology ℕ (fun m ↦ S.StepTensor E m) I
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      _ _ (fun m ↦ (j m).restrictScalars ℝ)
  obtain ⟨Λ, Λtrunc, hagree, hstabilize, hΛ_not⟩ :=
    exists_grothendieck_functional_with_truncations (𝕜 := 𝕜) (E := E) S hclosed hnot
  let stepTrans : ∀ {m n : ℕ} (hmn : m ≤ n),
      let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
      let _ : TopologicalSpace (S.step n) := (S.stepUniform n).toTopologicalSpace
      S.step m →L[𝕜] S.step n := fun {m n} hmn ↦
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    let _ : TopologicalSpace (S.step n) := (S.stepUniform n).toTopologicalSpace
    ⟨Submodule.inclusion (S.mono hmn), S.continuous_inclusion hmn⟩
  have hcompat_trans : ∀ {m n : ℕ} (hmn : m ≤ n) (u : S.StepTensor E m),
      let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
      let _ : TopologicalSpace (S.step n) := (S.stepUniform n).toTopologicalSpace
      j n (CompletedProjectiveTensor.map (stepTrans hmn) (ContinuousLinearMap.id 𝕜 E) u) =
        j m u := fun {m n} hmn u ↦ by
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    let _ : TopologicalSpace (S.step n) := (S.stepUniform n).toTopologicalSpace
    apply e.injective
    rw [hcompat n, hcompat m]
    have hcomp := CompletedProjectiveTensor.map_comp (S.inclCLM n) (stepTrans hmn)
      (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 E)
    have hcomp_u := DFunLike.congr_fun hcomp u
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_comp] using
      hcomp_u.symm.trans (by congr 1)
  let W : Submodule 𝕜 I := ⨆ m : ℕ, LinearMap.range (j m)
  have hmem_W_iff : ∀ w : I, w ∈ W ↔ ∃ m : ℕ, w ∈ LinearMap.range (j m) := fun w ↦ by
    have hdir : Directed (· ≤ ·) (fun m : ℕ ↦ LinearMap.range (j m)) := fun m₁ m₂ ↦ by
      refine ⟨max m₁ m₂, ?_, ?_⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, hcompat_trans (le_max_left m₁ m₂) u⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, hcompat_trans (le_max_right m₁ m₂) u⟩
    simpa [W] using Submodule.mem_iSup_of_directed (fun m : ℕ ↦ LinearMap.range (j m)) hdir
  have hval_indep : ∀ {m n : ℕ} {w : I},
      w ∈ LinearMap.range (j m) → w ∈ LinearMap.range (j n) →
      Λtrunc m (e w) = Λtrunc n (e w) := by
    intro m n w hm hn
    obtain ⟨u, rfl⟩ := hm
    obtain ⟨v, hv⟩ := hn
    rcases le_total m n with hmn | hnm
    · rw [hcompat m]
      exact (hstabilize hmn u).symm
    · rw [← hv, hcompat n]
      exact hstabilize hnm v
  let μWfun : W → 𝕜 := fun w ↦
    Λtrunc ((hmem_W_iff w.1).mp w.2).choose (e w.1)
  have hμW_eq : ∀ (m : ℕ) (w : W), w.1 ∈ LinearMap.range (j m) → μWfun w = Λtrunc m (e w.1) :=
    fun m w hw ↦ hval_indep ((hmem_W_iff w.1).mp w.2).choose_spec hw
  let μW : W →ₗ[𝕜] 𝕜 :=
    { toFun := μWfun
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨m₁, hm₁⟩ := (hmem_W_iff w₁.1).mp w₁.2
        obtain ⟨m₂, hm₂⟩ := (hmem_W_iff w₂.1).mp w₂.2
        let M := max m₁ m₂
        have h1M : w₁.1 ∈ LinearMap.range (j M) := by
          obtain ⟨u, hu⟩ := hm₁
          exact ⟨_, by rw [hcompat_trans (le_max_left m₁ m₂) u, hu]⟩
        have h2M : w₂.1 ∈ LinearMap.range (j M) := by
          obtain ⟨u, hu⟩ := hm₂
          exact ⟨_, by rw [hcompat_trans (le_max_right m₁ m₂) u, hu]⟩
        have hsumM : (w₁ + w₂ : W).1 ∈ LinearMap.range (j M) :=
          (LinearMap.range (j M)).add_mem h1M h2M
        rw [hμW_eq M (w₁ + w₂) hsumM, hμW_eq M w₁ h1M, hμW_eq M w₂ h2M]
        simp [map_add]
      map_smul' := fun c w ↦ by
        obtain ⟨m, hm⟩ := (hmem_W_iff w.1).mp w.2
        have hcm : (c • w : W).1 ∈ LinearMap.range (j m) :=
          (LinearMap.range (j m)).smul_mem c hm
        rw [hμW_eq m (c • w) hcm, hμW_eq m w hm]
        simp [map_smul] }
  obtain ⟨μ, hμ_ext⟩ := μW.exists_extend
  have hμ_j : ∀ (m : ℕ) (u : S.StepTensor E m),
      let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
      μ (j m u) = Λtrunc m (CompletedProjectiveTensor.map (S.inclCLM m)
        (ContinuousLinearMap.id 𝕜 E) u) := fun m u ↦ by
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    have hjW : j m u ∈ W := (hmem_W_iff (j m u)).mpr ⟨m, ⟨u, rfl⟩⟩
    have h1 : μ (j m u) = μWfun ⟨j m u, hjW⟩ := DFunLike.congr_fun hμ_ext ⟨j m u, hjW⟩
    rw [h1, hμW_eq m ⟨j m u, hjW⟩ ⟨u, rfl⟩, hcompat m u]
  have hμ_cont : Continuous μ := by
    rw [@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ
      (fun m ↦ S.StepTensor E m) I
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      (fun m ↦
        let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
        inferInstance)
      _ _ (fun m ↦ (j m).restrictScalars ℝ) 𝕜 _ _ _ _ _ _ 𝕜 _ _ _ _ _ _ μ]
    intro m
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    have hcomp : (fun u : S.StepTensor E m ↦ μ (j m u)) =
        (Λtrunc m).comp (CompletedProjectiveTensor.map (S.inclCLM m)
          (ContinuousLinearMap.id 𝕜 E)) := funext fun u ↦ hμ_j m u
    change Continuous (fun u : S.StepTensor E m ↦ μ (j m u))
    rw [hcomp]
    exact ((Λtrunc m).comp (CompletedProjectiveTensor.map (S.inclCLM m)
      (ContinuousLinearMap.id 𝕜 E))).continuous
  let μCLM : I →L[𝕜] 𝕜 := ⟨μ, hμ_cont⟩
  let ΛCLM : ProjectiveTensor 𝕜 F E →L[𝕜] 𝕜 :=
    (μCLM.comp e.symm.toContinuousLinearMap).comp (UniformSpace.Completion.toComplL (S := 𝕜))
  have hΛ_eq : Λ = ΛCLM.toLinearMap := by
    apply ProjectiveTensor.linearMap_ext
    intro x e₀
    obtain ⟨m, hx⟩ := S.exists_mem_step x
    let _ : TopologicalSpace (S.step m) := (S.stepUniform m).toTopologicalSpace
    let xm : S.step m := ⟨x, hx⟩
    have ht : (UniformSpace.Completion.toComplL (S := 𝕜)) (ProjectiveTensor.tmul 𝕜 F E x e₀) =
        e (j m (CompletedProjectiveTensor.tmul 𝕜 (S.step m) E xm e₀)) := by
      rw [hcompat m]
      change CompletedProjectiveTensor.tmul 𝕜 F E x e₀ = _
      rw [CompletedProjectiveTensor.map_tmul]
      rfl
    change Λ (ProjectiveTensor.tmul 𝕜 F E x e₀) =
      μ (e.symm ((UniformSpace.Completion.toComplL (S := 𝕜)) (ProjectiveTensor.tmul 𝕜 F E x e₀)))
    rw [ht, e.symm_apply_apply, hμ_j m, CompletedProjectiveTensor.map_tmul]
    exact (hagree m x e₀ hx).symm
  exact hΛ_not (hΛ_eq ▸ ΛCLM.continuous)

end GrothendieckCaveat

end PeriodicSchauder
