/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.SeminormExtension

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Strict Countable Locally Convex Inductive Limits

This module establishes the structural and boundedness theory of strict countable locally convex
inductive limits over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Gluing compatible seminorms (`Seminorm.glueOfInductive`)**: a family of seminorms
   $(p_n)_{n \in \mathbb{N}}$ satisfying $p_{n+1} \circ T_n = p_n$ descends uniquely to a seminorm
   $P$ on any inductive cocone $(L, \iota)$ with injective stage maps covering $L$, and $P$ is
   continuous when $L$ carries the final locally convex topology.
2. **Continuous seminorm extension to strict inductive limits
   (`Seminorm.exists_continuous_extension_of_strictInductive`)**: when every step $T_n$ is a
   topological embedding between locally convex spaces, any continuous seminorm on a stage $E_m$
   extends to a continuous seminorm on the inductive limit $L$.
3. **Embeddings, automatic Hausdorffness, and closed stages (Schaefer Ch. II, 6.4)**:
   - Every stage inclusion $\iota_m \colon E_m \to L$ is a topological embedding
     (`LocallyConvex.isEmbedding_of_strictInductive`).
   - If every stage $E_m$ is Hausdorff, then $L$ is automatically Hausdorff
     (`LocallyConvex.t2Space_of_strictInductive`).
   - If every step $T_m \colon E_m \to E_{m+1}$ is a closed embedding, then every stage inclusion
     $\iota_m \colon E_m \to L$ is a closed embedding
     (`LocallyConvex.isClosedEmbedding_of_closedStrictInductive`).
4. **Regularity of strict inductive limits with closed steps (Schaefer Ch. II, 6.5)**:
   When every step $T_m$ is a closed embedding (in particular when every stage $E_m$ is complete
   and Hausdorff), a subset $B \subseteq L$ is von Neumann bounded if and only if there exists
   $m \in \mathbb{N}$ and a von Neumann bounded subset $B_m \subseteq E_m$ such that
   $B = \iota_m(B_m)$ (`LocallyConvex.exists_stage_isVonNBounded_of_closedStrictInductive`,
   `LocallyConvex.isVonNBounded_iff_exists_stage_of_closedStrictInductive`).

All results are established both for an arbitrary inductive cocone $(L, \iota)$ carrying the final
locally convex topology and for the canonical construction `LocallyConvex.CountableInductiveLimit`.

## Main declarations

- `Seminorm.glueOfInductive`, `Seminorm.glueOfInductive_comp`, `Seminorm.continuous_glueOfInductive`
- `Seminorm.exists_continuous_extension_of_strictInductive`,
  `Seminorm.exists_continuous_extension_ge_of_closedStrictInductive`
- `LocallyConvex.isEmbedding_of_strictInductive`, `LocallyConvex.t2Space_of_strictInductive`,
  `LocallyConvex.isClosedEmbedding_of_closedStrictInductive`,
  `LocallyConvex.exists_stage_isVonNBounded_of_closedStrictInductive`,
  `LocallyConvex.isVonNBounded_iff_exists_stage_of_closedStrictInductive`,
  `LocallyConvex.exists_stage_isVonNBounded_of_completeStrictInductive`
- `LocallyConvex.CountableInductiveLimit.isEmbedding_of`,
  `LocallyConvex.CountableInductiveLimit.t2Space_of_isEmbedding`,
  `LocallyConvex.CountableInductiveLimit.isClosedEmbedding_of`,
  `LocallyConvex.CountableInductiveLimit.exists_stage_isVonNBounded_of_isClosedEmbedding`,
  `LocallyConvex.CountableInductiveLimit.isVonNBounded_iff_exists_stage_of_isClosedEmbedding`,
  `LocallyConvex.CountableInductiveLimit.exists_stage_isVonNBounded_of_completeSpace`
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function Set TopologicalSpace Topology
open scoped ComplexOrder Pointwise

namespace Seminorm

section GlueInductive

variable {𝕜 : Type*} [NormedField 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]

private lemma comp_inductiveTransition_of_succ {p : ∀ n, Seminorm 𝕜 (E n)}
    (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) {m n : ℕ} (hmn : m ≤ n) :
    (p n).comp (LocallyConvex.inductiveTransition T hmn).toLinearMap = p m := by
  induction n, hmn using Nat.le_induction with
  | base =>
    ext x
    simp
  | succ n hmn ih =>
    ext x
    rw [Seminorm.comp_apply, ← LocallyConvex.inductiveTransition_succ_right T hmn]
    change p (n + 1) (T n (LocallyConvex.inductiveTransition T hmn x)) = p m x
    have hstep := congr($(hp n) (LocallyConvex.inductiveTransition T hmn x))
    rw [Seminorm.comp_apply] at hstep
    exact hstep.trans (congr($(ih) x))

private lemma exists_stage_seminorm_eq {ι : ∀ n, E n →L[𝕜] L}
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) {p : ∀ n, Seminorm 𝕜 (E n)}
    (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) {j k : ℕ} (hjk : j ≤ k) (y : E j) :
    ∃ y' : E k, ι k y' = ι j y ∧ p k y' = p j y :=
  ⟨LocallyConvex.inductiveTransition T hjk y,
    congr($(LocallyConvex.comp_inductiveTransition_of_succ hι hjk) y),
    congr($(comp_inductiveTransition_of_succ hp hjk) y)⟩

private lemma seminorm_apply_eq_of_eq {ι : ∀ n, E n →L[𝕜] L}
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    {p : ∀ n, Seminorm 𝕜 (E n)} (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    {j k : ℕ} {y : E j} {y' : E k} (h : ι j y = ι k y') : p j y = p k y' := by
  rcases le_total j k with hjk | hkj
  · obtain ⟨z, hz, hpz⟩ := exists_stage_seminorm_eq hι hp hjk y
    rw [← hpz, hinj k (hz.trans h)]
  · obtain ⟨z, hz, hpz⟩ := exists_stage_seminorm_eq hι hp hkj y'
    rw [← hpz, hinj j (h.trans hz.symm)]

/-- Glues a compatible family of seminorms `p n : Seminorm 𝕜 (E n)` (`p (n + 1) ∘ T n = p n`) onto
an inductive cocone `(L, ι)` whose injective stage maps cover `L`. -/
def glueOfInductive (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) :
    Seminorm 𝕜 L where
  toFun x := p (hcover x).choose (hcover x).choose_spec.choose
  map_zero' := by
    have hz : p (hcover 0).choose (hcover 0).choose_spec.choose = p 0 0 :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover 0).choose_spec.choose_spec.trans (map_zero (ι 0)).symm)
    rw [hz, map_zero]
  add_le' x₁ x₂ := by
    let m₁ := (hcover x₁).choose
    let y₁ := (hcover x₁).choose_spec.choose
    let m₂ := (hcover x₂).choose
    let y₂ := (hcover x₂).choose_spec.choose
    have hy₁ : ι m₁ y₁ = x₁ := (hcover x₁).choose_spec.choose_spec
    have hy₂ : ι m₂ y₂ = x₂ := (hcover x₂).choose_spec.choose_spec
    obtain ⟨z₁, hz₁, hp₁⟩ := exists_stage_seminorm_eq hι hp (le_max_left m₁ m₂) y₁
    obtain ⟨z₂, hz₂, hp₂⟩ := exists_stage_seminorm_eq hι hp (le_max_right m₁ m₂) y₂
    have heq : ι (max m₁ m₂) (z₁ + z₂) = x₁ + x₂ := by
      rw [map_add, hz₁, hz₂, hy₁, hy₂]
    have hsum : p (hcover (x₁ + x₂)).choose (hcover (x₁ + x₂)).choose_spec.choose =
        p (max m₁ m₂) (z₁ + z₂) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (x₁ + x₂)).choose_spec.choose_spec.trans heq.symm)
    rw [hsum, ← hp₁, ← hp₂]
    exact map_add_le_add (p (max m₁ m₂)) z₁ z₂
  neg' x := by
    have heq : ι (hcover x).choose (-(hcover x).choose_spec.choose) = -x := by
      rw [map_neg, (hcover x).choose_spec.choose_spec]
    have hneg : p (hcover (-x)).choose (hcover (-x)).choose_spec.choose =
        p (hcover x).choose (-(hcover x).choose_spec.choose) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (-x)).choose_spec.choose_spec.trans heq.symm)
    rw [hneg, map_neg_eq_map]
  smul' c x := by
    have heq : ι (hcover x).choose (c • (hcover x).choose_spec.choose) = c • x := by
      rw [map_smul, (hcover x).choose_spec.choose_spec]
    have hsmul : p (hcover (c • x)).choose (hcover (c • x)).choose_spec.choose =
        p (hcover x).choose (c • (hcover x).choose_spec.choose) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (c • x)).choose_spec.choose_spec.trans heq.symm)
    rw [hsmul, map_smul_eq_mul]

/-- Evaluating `Seminorm.glueOfInductive` on the image of `ι n` recovers `p n`. -/
@[simp, grind =]
theorem glueOfInductive_apply (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    (n : ℕ) (z : E n) :
    glueOfInductive ι hι hinj hcover p hp (ι n z) = p n z :=
  seminorm_apply_eq_of_eq hι hinj hp ((hcover (ι n z)).choose_spec.choose_spec)

/-- Composing `Seminorm.glueOfInductive` with `ι n` recovers `p n`. -/
@[simp]
theorem glueOfInductive_comp (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) (n : ℕ) :
    (glueOfInductive ι hι hinj hcover p hp).comp (ι n).toLinearMap = p n := by
  ext z
  exact glueOfInductive_apply ι hι hinj hcover p hp n z

end GlueInductive

section StrictExtensions

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- When `L` carries `TauCeti.finalLocallyConvexTopology` for `ι`, `glueOfInductive` is continuous
provided every stage seminorm `p n` is continuous. -/
theorem continuous_glueOfInductive (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    (hp_cont : ∀ n, Continuous (p n)) :
    Continuous (glueOfInductive ι hι hinj hcover p hp) := by
  have hcont : @Continuous L ℝ
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) inferInstance
      (glueOfInductive ι hι hinj hcover p hp) := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (fun n ↦ (ι n).toLinearMap)]
    intro n
    have hcomp : (glueOfInductive ι hι hinj hcover p hp).comp (ι n).toLinearMap = p n :=
      glueOfInductive_comp ι hι hinj hcover p hp n
    simpa only [hcomp] using hp_cont n
  rwa [← htL] at hcont

variable [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]

/-- Recursively extends a continuous seminorm `p₀` on stage `E m` along topologically inducing
step maps `T n : E n →L[𝕜] E (n + 1)` to a compatible family of continuous seminorms on all
stages `E n`. -/
private theorem exists_compatible_continuous_seminorm_family (hT : ∀ n, IsInducing (T n))
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) :
    ∃ p : ∀ n, Seminorm 𝕜 (E n),
      (∀ n, Continuous (p n)) ∧ (∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) ∧ p m = p₀ := by
  let extStep : ∀ k, {q : Seminorm 𝕜 (E (m + k)) // Continuous q} →
      {q : Seminorm 𝕜 (E (m + (k + 1))) // Continuous q} :=
    fun k q ↦
      let h := exists_continuous_extension_of_isInducing (T (m + k)) (hT (m + k)) q.2
      ⟨h.choose, h.choose_spec.1⟩
  have hextStep_comp : ∀ k (q : {q : Seminorm 𝕜 (E (m + k)) // Continuous q}),
      (extStep k q).1.comp (T (m + k)).toLinearMap = q.1 :=
    fun k q ↦ (exists_continuous_extension_of_isInducing (T (m + k)) (hT (m + k)) q.2).choose_spec.2
  let seq : ∀ k, {q : Seminorm 𝕜 (E (m + k)) // Continuous q} :=
    Nat.rec ⟨p₀, hp₀⟩ extStep
  let p : ∀ n, Seminorm 𝕜 (E n) := fun n ↦
    if h : m ≤ n then
      (Nat.add_sub_cancel' h ▸ (seq (n - m)).1 : Seminorm 𝕜 (E n))
    else
      p₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).toLinearMap
  have hp_ge : ∀ d : ℕ, p (m + d) = (seq d).1 := fun d ↦ by
    simp only [p, Nat.le_add_right, ↓reduceDIte]
    have hsub : m + d - m = d := Nat.add_sub_cancel_left m d
    generalize Nat.add_sub_cancel' (Nat.le_add_right m d) = pf
    revert pf
    rw [hsub]
    intro pf
    rfl
  have hp_lt : ∀ n (h : ¬ m ≤ n),
      p n = p₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).toLinearMap :=
    fun n h ↦ dite_eq_right h
  refine ⟨p, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · by_cases h : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hp_ge d]
      exact (seq d).2
    · rw [hp_lt n h]
      exact hp₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).continuous
  · by_cases h : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      change (p (m + (d + 1))).comp (T (m + d)).toLinearMap = p (m + d)
      rw [hp_ge (d + 1), hp_ge d]
      exact hextStep_comp d (seq d)
    · by_cases h' : m ≤ n + 1
      · have hmeq : m = n + 1 := le_antisymm h' (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
        subst hmeq
        have hpm : p (n + 1) = p₀ := hp_ge 0
        rw [hpm, hp_lt n h]
        have htr : LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h) = T n :=
          LocallyConvex.inductiveTransition_succ T n
        rw [htr]
      · rw [hp_lt (n + 1) h', hp_lt n h]
        ext x
        simp only [Seminorm.comp_apply]
        have hcomp := LocallyConvex.inductiveTransition_comp T (Nat.le_succ n)
          (Nat.le_of_not_ge h')
        rw [LocallyConvex.inductiveTransition_succ] at hcomp
        exact congrArg p₀ (congr($hcomp x))
  · exact hp_ge 0

/-- **Continuous seminorm extension to a strict inductive limit**: if every step map `T n` is
topologically inducing between locally convex spaces and `L` carries the final locally convex
topology, then every continuous seminorm on any stage `E m` extends to a continuous seminorm on
`L`. -/
theorem exists_continuous_extension_of_strictInductive (hT : ∀ n, IsInducing (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) :
    ∃ P : Seminorm 𝕜 L, Continuous P ∧ P.comp (ι m).toLinearMap = p₀ := by
  obtain ⟨p, hp_cont, hp_compat, hpm⟩ := exists_compatible_continuous_seminorm_family hT m hp₀
  refine ⟨glueOfInductive ι hι hinj hcover p hp_compat,
    continuous_glueOfInductive ι hι hinj hcover htL p hp_compat hp_cont, ?_⟩
  rw [glueOfInductive_comp, hpm]

/-- **Continuous seminorm extension with point separation on a closed-step strict inductive limit**:
if every step map `T n` is a closed embedding and `x₀ ∉ Set.range (ι m)`, then any continuous
seminorm `p₀` on `E m` extends to a continuous seminorm `P` on `L` with `C ≤ P x₀`. -/
theorem exists_continuous_extension_ge_of_closedStrictInductive
    (hT : ∀ n, IsClosedEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) {x₀ : L} (hx₀ : x₀ ∉ range (ι m))
    (C : ℝ) :
    ∃ P : Seminorm 𝕜 L, Continuous P ∧ P.comp (ι m).toLinearMap = p₀ ∧ C ≤ P x₀ := by
  obtain ⟨k, y₀, hy₀⟩ := hcover x₀
  have hmk : m ≤ k := by
    by_contra! hkm
    apply hx₀
    refine ⟨LocallyConvex.inductiveTransition T hkm.le y₀, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, LocallyConvex.comp_inductiveTransition_of_succ hι hkm.le,
      hy₀]
  have hcl : IsClosedEmbedding (LocallyConvex.inductiveTransition T hmk) :=
    LocallyConvex.inductiveTransition_isClosedEmbedding hT hmk
  have hy₀_not : y₀ ∉ closure (range (LocallyConvex.inductiveTransition T hmk)) := by
    rw [hcl.isClosed_range.closure_eq]
    rintro ⟨z, hz⟩
    apply hx₀
    refine ⟨z, ?_⟩
    rw [← LocallyConvex.comp_inductiveTransition_of_succ hι hmk, ContinuousLinearMap.comp_apply,
      hz, hy₀]
  obtain ⟨p_k, hpk_cont, hpk_comp, hpk_ge⟩ :=
    exists_continuous_extension_ge_of_not_mem_closure (LocallyConvex.inductiveTransition T hmk)
      hcl.isInducing hp₀ hy₀_not C
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_extension_of_strictInductive (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL
      k hpk_cont
  refine ⟨P, hP_cont, ?_, ?_⟩
  · ext z
    have h1 := congr($hP_comp (LocallyConvex.inductiveTransition T hmk z))
    rw [Seminorm.comp_apply] at h1
    change P (ι k (LocallyConvex.inductiveTransition T hmk z)) = _ at h1
    rw [← ContinuousLinearMap.comp_apply, LocallyConvex.comp_inductiveTransition_of_succ hι hmk]
      at h1
    change P (ι m z) = p₀ z
    rw [h1]
    exact congr($hpk_comp z)
  · rw [← hy₀]
    have h1 := congr($hP_comp y₀)
    rw [Seminorm.comp_apply] at h1
    exact hpk_ge.trans_eq h1.symm

end StrictExtensions

end Seminorm

namespace LocallyConvex

section StrictInductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- **Schaefer Ch. II, 6.4 (stage embeddings)**: in a strict countable locally convex inductive
limit (each step `T n` a topological embedding), every canonical stage map `ι m : E m →L[𝕜] L` is a
topological embedding. -/
theorem isEmbedding_of_strictInductive (hT : ∀ n, IsEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) : IsEmbedding (ι m) := by
  refine ⟨⟨?_⟩, hinj m⟩
  have hle : (inferInstance : TopologicalSpace (E m)) ≤ tL.induced (ι m) :=
    (ι m).continuous.le_induced
  refine le_antisymm hle ?_
  have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E m) := LocallyConvexSpace.of_real
  let _ : PolynormableSpace 𝕜 (E m) := LocallyConvexSpace.toPolynormableSpace
  have hIsTopL : IsTopologicalAddGroup L := by
    have h : @IsTopologicalAddGroup L
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ :=
      inferInstance
    rwa [← htL] at h
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [@isOpen_iff_mem_nhds (E m) (tL.induced (ι m))]
  intro x hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hshift : (fun z : E m ↦ x + z) ⁻¹' U ∈ 𝓝 (0 : E m) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E m)).mem_iff.mp hshift
  obtain ⟨P, hP_cont, hP_comp⟩ := Seminorm.exists_continuous_extension_of_strictInductive
    (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL m hp_cont
  let V : Set L := {y : L | P (y - ι m x) < 1}
  have hV_open : IsOpen V :=
    isOpen_lt (hP_cont.comp (continuous_sub_right (ι m x))) continuous_const
  have hVx : ι m x ∈ V := by
    change P (ι m x - ι m x) < 1
    rw [sub_self, map_zero]
    exact one_pos
  have hpre_sub : ι m ⁻¹' V ⊆ U := fun z hz ↦ by
    have h1 : p (z - x) < 1 := by
      have hcomp := congr($hP_comp (z - x))
      rw [Seminorm.comp_apply] at hcomp
      change P (ι m (z - x)) = p (z - x) at hcomp
      rw [map_sub] at hcomp
      exact hcomp ▸ hz
    have hmem : x + (z - x) ∈ U := hp_sub (p.mem_ball_zero.mpr h1)
    rwa [add_sub_cancel] at hmem
  have hopen_ind : @IsOpen (E m) (tL.induced (ι m)) (ι m ⁻¹' V) := isOpen_induced hV_open
  exact Filter.mem_of_superset (@IsOpen.mem_nhds (E m) (tL.induced (ι m)) _ _ hopen_ind hVx)
    hpre_sub

/-- **Schaefer Ch. II, 6.4 (automatic Hausdorffness)**: a strict countable locally convex inductive
limit of Hausdorff locally convex spaces is automatically Hausdorff (`T2Space`). -/
theorem t2Space_of_strictInductive [∀ n, T2Space (E n)] (hT : ∀ n, IsEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    T2Space L := by
  have hIsTopL : IsTopologicalAddGroup L := by
    have h : @IsTopologicalAddGroup L
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ :=
      inferInstance
    rwa [← htL] at h
  have hT1 : T1Space L := by
    rw [t1Space_iff_exists_open]
    intro x y hxy
    obtain ⟨n₁, z₁, rfl⟩ := hcover x
    obtain ⟨n₂, z₂, rfl⟩ := hcover y
    let m := max n₁ n₂
    let w₁ : E m := inductiveTransition T (le_max_left n₁ n₂) z₁
    let w₂ : E m := inductiveTransition T (le_max_right n₁ n₂) z₂
    have hw₁ : ι m w₁ = ι n₁ z₁ :=
      congr($(comp_inductiveTransition_of_succ hι (le_max_left _ _)) z₁)
    have hw₂ : ι m w₂ = ι n₂ z₂ :=
      congr($(comp_inductiveTransition_of_succ hι (le_max_right _ _)) z₂)
    have hne : w₁ ≠ w₂ := fun heq ↦ hxy (by rw [← hw₁, ← hw₂, heq])
    have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
    let _ : LocallyConvexSpace 𝕜 (E m) := LocallyConvexSpace.of_real
    let _ : PolynormableSpace 𝕜 (E m) := LocallyConvexSpace.toPolynormableSpace
    have hcompl : ({0}ᶜ : Set (E m)) ∈ 𝓝 (w₁ - w₂) :=
      isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr hne)
    have hshift : (fun z : E m ↦ (w₁ - w₂) + z) ⁻¹' ({0}ᶜ : Set (E m)) ∈ 𝓝 (0 : E m) :=
      (continuous_const_add (w₁ - w₂)).continuousAt.preimage_mem_nhds (by simpa using hcompl)
    obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E m)).mem_iff.mp hshift
    have hp_pos : 0 < p (w₁ - w₂) := by
      by_contra! hle
      have hmem : -(w₁ - w₂) ∈ p.ball 0 1 := by
        rw [p.mem_ball_zero, map_neg_eq_map]
        linarith
      have hne0 : (w₁ - w₂) + -(w₁ - w₂) ≠ 0 := hp_sub hmem
      exact hne0 (add_neg_cancel _)
    obtain ⟨P, hP_cont, hP_comp⟩ := Seminorm.exists_continuous_extension_of_strictInductive
      (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL m hp_cont
    refine ⟨{z : L | P (z - ι m w₂) > 0},
      isOpen_lt continuous_const (hP_cont.comp (continuous_sub_right (ι m w₂))), ?_, ?_⟩
    · change 0 < P (ι n₁ z₁ - ι m w₂)
      rw [← hw₁, ← map_sub]
      have h1 := congr($hP_comp (w₁ - w₂))
      rw [Seminorm.comp_apply] at h1
      exact h1.symm ▸ hp_pos
    · change ¬ (0 < P (ι n₂ z₂ - ι m w₂))
      rw [← hw₂, sub_self, map_zero]
      exact lt_irrefl 0
  infer_instance

/-- **Schaefer Ch. II, 6.4 (closed stage embeddings)**: if every step map `T n` is a closed
topological embedding, then every canonical stage map `ι m : E m →L[𝕜] L` is a closed topological
embedding. -/
theorem isClosedEmbedding_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) : IsClosedEmbedding (ι m) := by
  refine ⟨isEmbedding_of_strictInductive (fun n ↦ (hT n).isEmbedding) ι hι hinj hcover htL m, ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨P, hP_cont, hP_comp, hP_ge⟩ :=
    Seminorm.exists_continuous_extension_ge_of_closedStrictInductive hT ι hι hinj hcover htL m
      (p₀ := 0) continuous_const hx 1
  refine Filter.mem_of_superset
    ((isOpen_lt continuous_const hP_cont).mem_nhds (lt_of_lt_of_le zero_lt_one hP_ge)) ?_
  rintro y hy ⟨z, rfl⟩
  have h0 : P (ι m z) = 0 := congr($hP_comp z)
  exact (lt_irrefl (0 : ℝ)) (h0 ▸ hy)

/-- **Schaefer Ch. II, 6.5 (regularity of closed-step strict inductive limits)**: in a strict
countable locally convex inductive limit whose step maps `T n` are closed embeddings, every von
Neumann bounded subset `B ⊆ L` is contained in the image of a single stage `E m` and its preimage
in `E m` is von Neumann bounded. -/
theorem exists_stage_isVonNBounded_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m := by
  have hsub : ∃ m : ℕ, B ⊆ range (ι m) := by
    by_contra! hnot
    -- Inductively pick a strictly increasing sequence of stages `k n` and points
    -- `x n ∈ B \ range (ι (k n))` with `x n = ι (k (n + 1)) (y n)`.
    have hstep : ∀ r : ℕ, ∃ k' : ℕ, r < k' ∧ ∃ y : E k', ι k' y ∈ B ∧ ι k' y ∉ range (ι r) := by
      intro r
      obtain ⟨x, hxB, hx_not⟩ := Set.not_subset.mp (hnot r)
      obtain ⟨k, y, rfl⟩ := hcover x
      have hrk : r < k := by
        by_contra! hkr
        apply hx_not
        refine ⟨inductiveTransition T hkr y, ?_⟩
        rw [← ContinuousLinearMap.comp_apply, comp_inductiveTransition_of_succ hι hkr]
      exact ⟨k, hrk, y, hxB, hx_not⟩
    let k : ℕ → ℕ := Nat.rec 0 fun _ r ↦ (hstep r).choose
    have hk_lt : ∀ n, k n < k (n + 1) := fun n ↦ (hstep (k n)).choose_spec.1
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ hk_lt
    have hle_k : ∀ n, n ≤ k n := hk_mono.id_le
    let y : ∀ n, E (k (n + 1)) := fun n ↦ (hstep (k n)).choose_spec.2.choose
    have hyB : ∀ n, ι (k (n + 1)) (y n) ∈ B := fun n ↦ (hstep (k n)).choose_spec.2.choose_spec.1
    have hy_not : ∀ n, ι (k (n + 1)) (y n) ∉ range (ι (k n)) :=
      fun n ↦ (hstep (k n)).choose_spec.2.choose_spec.2
    -- Build compatible continuous seminorms `p n` on `E (k n)` with `p (n + 1) (y n) ≥ n + 1`.
    have hy_not_cl : ∀ n,
        y n ∉ closure (range (inductiveTransition T (hk_lt n).le)) := fun n ↦ by
      have hcl := inductiveTransition_isClosedEmbedding hT (hk_lt n).le
      rw [hcl.isClosed_range.closure_eq]
      rintro ⟨z, hz⟩
      apply hy_not n
      refine ⟨z, ?_⟩
      rw [← comp_inductiveTransition_of_succ hι (hk_lt n).le, ContinuousLinearMap.comp_apply, hz]
    let nextSem : ∀ n, {q : Seminorm 𝕜 (E (k n)) // Continuous q} →
        {q : Seminorm 𝕜 (E (k (n + 1))) // Continuous q} := fun n q ↦
      let h := Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.2 (hy_not_cl n) ((n : ℝ) + 1)
      ⟨h.choose, h.choose_spec.1⟩
    have hnext_comp : ∀ n (q : {q : Seminorm 𝕜 (E (k n)) // Continuous q}),
        (nextSem n q).1.comp (inductiveTransition T (hk_lt n).le).toLinearMap = q.1 :=
      fun n q ↦ (Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.2 (hy_not_cl n) ((n : ℝ) + 1)).choose_spec.2.1
    have hnext_ge : ∀ n (q : {q : Seminorm 𝕜 (E (k n)) // Continuous q}),
        (n : ℝ) + 1 ≤ (nextSem n q).1 (y n) :=
      fun n q ↦ (Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.2 (hy_not_cl n) ((n : ℝ) + 1)).choose_spec.2.2
    let pSeq : ∀ n, {q : Seminorm 𝕜 (E (k n)) // Continuous q} :=
      Nat.rec ⟨0, continuous_const⟩ nextSem
    have hpSeq_comp : ∀ {a b : ℕ} (hab : a ≤ b),
        (pSeq b).1.comp (inductiveTransition T (hk_mono.monotone hab)).toLinearMap =
          (pSeq a).1 := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base =>
        ext z
        simp
      | succ b hab ih =>
        ext z
        have hcomp := inductiveTransition_comp T (hk_mono.monotone hab) (hk_lt b).le
        have h1 := congr($(hnext_comp b (pSeq b))
          (inductiveTransition T (hk_mono.monotone hab) z))
        rw [Seminorm.comp_apply] at h1 ⊢
        change (pSeq (b + 1)).1 (inductiveTransition T (hk_lt b).le
          (inductiveTransition T (hk_mono.monotone hab) z)) = _ at h1
        rw [← ContinuousLinearMap.comp_apply, hcomp] at h1
        exact h1.trans (congr($ih z))
    -- Pull back `pSeq` to every stage `E r` using `r ≤ k r`.
    let q : ∀ r, Seminorm 𝕜 (E r) := fun r ↦
      (pSeq r).1.comp (inductiveTransition T (hle_k r)).toLinearMap
    have hq_cont : ∀ r, Continuous (q r) := fun r ↦
      (pSeq r).2.comp (inductiveTransition T (hle_k r)).continuous
    have hq_compat : ∀ r, (q (r + 1)).comp (T r).toLinearMap = q r := fun r ↦ by
      ext z
      have h1 := congr($(hpSeq_comp (Nat.le_succ r)) (inductiveTransition T (hle_k r) z))
      have hc₁ := inductiveTransition_comp T (Nat.le_succ r) (hle_k (r + 1))
      rw [inductiveTransition_succ] at hc₁
      have hc₂ := inductiveTransition_comp T (hle_k r) (hk_lt r).le
      simp only [q, Seminorm.comp_apply] at h1 ⊢
      change (pSeq (r + 1)).1 ((inductiveTransition T (hle_k (r + 1))).comp (T r) z) = _
      rw [hc₁]
      change _ = (pSeq r).1 (inductiveTransition T (hle_k r) z)
      rw [← h1]
      exact congrArg (pSeq (r + 1)).1 (congr($hc₂ z)).symm
    let P : Seminorm 𝕜 L := Seminorm.glueOfInductive ι hι hinj hcover q hq_compat
    have hP_cont : Continuous P :=
      Seminorm.continuous_glueOfInductive ι hι hinj hcover htL q hq_compat hq_cont
    have hP_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ P (ι (k (n + 1)) (y n)) := fun n ↦ by
      rw [Seminorm.glueOfInductive_apply]
      have h1 := congr($(hpSeq_comp (hle_k (n + 1))) (y n))
      simp only [q, Seminorm.comp_apply] at h1 ⊢
      rw [h1]
      exact hnext_ge n (pSeq n)
    -- Contradict von Neumann boundedness of `B` using the continuous seminorm `P`.
    have hball : P.ball 0 1 ∈ 𝓝 (0 : L) := Seminorm.ball_mem_nhds hP_cont one_pos
    obtain ⟨c, hc_pos, hcB⟩ := (hB hball).exists_pos
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have hlt_c : c < ((n : ℝ) + 1) := hn.trans (lt_add_one _)
    have hmem : (((n : ℝ) + 1 : 𝕜))⁻¹ • ι (k (n + 1)) (y n) ∈ P.ball 0 1 := by
      have hsub_smul : B ⊆ (((n : ℝ) + 1 : 𝕜)) • P.ball 0 1 :=
        hcB (((n : ℝ) + 1 : 𝕜)) (by
          rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl,
            RCLike.norm_ofReal, abs_of_pos (by positivity)]
          exact hlt_c.le)
      obtain ⟨w, hw, hweq⟩ := hsub_smul (hyB n)
      have hne : (((n : ℝ) + 1 : 𝕜)) ≠ 0 := by
        rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl]
        exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
      rw [← hweq, inv_smul_smul₀ hne]
      exact hw
    rw [P.mem_ball_zero, map_smul_eq_mul, norm_inv] at hmem
    have hnorm : ‖(((n : ℝ) + 1 : 𝕜))‖ = (n : ℝ) + 1 := by
      rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl,
        RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [hnorm] at hmem
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle1 : (1 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * P (ι (k (n + 1)) (y n)) := by
      have h := mul_le_mul_of_nonneg_left (hP_ge n) (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at h
    linarith
  obtain ⟨m, hm⟩ := hsub
  have himg : B = ι m '' (ι m ⁻¹' B) := (image_preimage_eq_iff.mpr hm).symm
  have hemb : IsEmbedding (ι m) :=
    isEmbedding_of_strictInductive (fun n ↦ (hT n).isEmbedding) ι hι hinj hcover htL m
  exact ⟨m, ι m ⁻¹' B, hB.preimage_of_isInducing (ι m) hemb.isInducing, himg⟩

/-- **Schaefer Ch. II, 6.5 (equivalence characterization of bounded sets)**: in a closed-step strict
countable locally convex inductive limit, a subset `B ⊆ L` is von Neumann bounded if and only if
it is the image of a von Neumann bounded subset of a single stage `E m`. -/
theorem isVonNBounded_iff_exists_stage_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} :
    IsVonNBounded 𝕜 B ↔ ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m := by
  refine ⟨exists_stage_isVonNBounded_of_closedStrictInductive hT ι hι hinj hcover htL, ?_⟩
  rintro ⟨m, B_m, hBm, rfl⟩
  exact hBm.image (ι m)

end StrictInductiveLimit

section CompleteStrictInductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- **Schaefer Ch. II, 6.5 (complete Hausdorff stages)**: a strict countable locally convex
inductive limit of complete Hausdorff locally convex spaces is automatically regular (every
bounded subset lies as a bounded subset inside a single stage `E m`). -/
theorem exists_stage_isVonNBounded_of_completeStrictInductive (hT : ∀ n, IsEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m :=
  exists_stage_isVonNBounded_of_closedStrictInductive
    (fun n ↦ isClosedEmbedding_of_isEmbedding_of_completeSpace (T n) (hT n))
    ι hι hinj hcover htL hB

end CompleteStrictInductiveLimit

/-! ### Specializations to `CountableInductiveLimit` -/

namespace CountableInductiveLimit

section StrictCanonical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- In `CountableInductiveLimit T`, if every step `T n` is a topological embedding, then every
canonical inclusion `CountableInductiveLimit.of T m` is a topological embedding. -/
theorem isEmbedding_of (hT : ∀ n, IsEmbedding (T n)) (m : ℕ) :
    IsEmbedding (of T m) :=
  isEmbedding_of_strictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl m

/-- **Schaefer Ch. II, 6.4**: if every stage `E n` is a Hausdorff locally convex space and every
step `T n` is a topological embedding, then `CountableInductiveLimit T` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isEmbedding [∀ n, T2Space (E n)] (hT : ∀ n, IsEmbedding (T n)) :
    T2Space (CountableInductiveLimit T) :=
  t2Space_of_strictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

/-- If every step `T n` is a closed embedding, then every canonical inclusion
`CountableInductiveLimit.of T m` is a closed embedding. -/
theorem isClosedEmbedding_of (hT : ∀ n, IsClosedEmbedding (T n)) (m : ℕ) :
    IsClosedEmbedding (of T m) :=
  isClosedEmbedding_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl m

/-- **Schaefer Ch. II, 6.5**: if every step `T n` is a closed embedding, then every von Neumann
bounded subset of `CountableInductiveLimit T` is the image of a von Neumann bounded subset of a
single stage `E m`. -/
theorem exists_stage_isVonNBounded_of_isClosedEmbedding (hT : ∀ n, IsClosedEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  exists_stage_isVonNBounded_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl hB

/-- Equivalence characterization of von Neumann bounded subsets in a closed-step strict
`CountableInductiveLimit T`. -/
theorem isVonNBounded_iff_exists_stage_of_isClosedEmbedding (hT : ∀ n, IsClosedEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} :
    IsVonNBounded 𝕜 B ↔ ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  isVonNBounded_iff_exists_stage_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

end StrictCanonical

section CompleteCanonical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Schaefer Ch. II, 6.5 (complete Hausdorff stages)**: for a strict inductive limit of complete
Hausdorff locally convex spaces, every von Neumann bounded subset of `CountableInductiveLimit T`
is the image of a von Neumann bounded subset of a single stage `E m`. -/
theorem exists_stage_isVonNBounded_of_completeSpace (hT : ∀ n, IsEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  exists_stage_isVonNBounded_of_completeStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl hB

end CompleteCanonical

end CountableInductiveLimit

end LocallyConvex
