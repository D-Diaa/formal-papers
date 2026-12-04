/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.StrictInductive.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import PaperLib.Analysis.LocallyConvex.StrictInductive.DieudonneSchwartz
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Direct-Sum Realization and Sharpness Witnesses for Strict Inductive Limits

This module establishes Part (iv) of the Dieudonné–Schwartz theorem on `ℕ →₀ ℝ`, together with
counterexamples separating strictness, closed steps, and regularity, all proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.LocallyConvex.finsuppSupportedLt`: the `ℝ`-submodule of finitely supported real
  sequences supported on `{k : ℕ | k < n}`.
* `PaperLib.LocallyConvex.finsuppSupportedLtEquivFin`: the canonical `ℝ`-linear equivalence
  `finsuppSupportedLt n ≃ₗ[ℝ] (Fin n → ℝ)`.
* `PaperLib.LocallyConvex.finsuppSupportedLtTopology`: the Euclidean product topology on
  `finsuppSupportedLt n` induced via `finsuppSupportedLtEquivFin n`.
* `PaperLib.LocallyConvex.finsuppSupportedLtCLE`: the canonical continuous `ℝ`-linear equivalence
  `finsuppSupportedLt n ≃L[ℝ] (Fin n → ℝ)`.
* `PaperLib.LocallyConvex.disjointDyadicLp2`: disjointly supported dyadic vectors
  `∑' k, 2⁻ᵏ e_{pair(m, k)}` in `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main results

* `PaperLib.LocallyConvex.finsuppSupportedLt_zero`,
  `PaperLib.LocallyConvex.mem_finsuppSupportedLt_iff`,
  `PaperLib.LocallyConvex.single_mem_finsuppSupportedLt`,
  `PaperLib.LocallyConvex.finsuppSupportedLt_mono`,
  `PaperLib.LocallyConvex.finsuppSupportedLt_strictMono`,
  `PaperLib.LocallyConvex.finsuppSupportedLtEquivFin_apply`,
  `PaperLib.LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_coe`,
  `PaperLib.LocallyConvex.finsuppSupportedLtCLE_apply`,
  `PaperLib.LocallyConvex.finsuppSupportedLtCLE_symm_apply_coe`: algebraic and topological API
  for prefix-supported finitely supported sequences.
* `PaperLib.LocallyConvex.isStrictInductiveSystem_finsuppSupportedLt`,
  `PaperLib.LocallyConvex.hasClosedSteps_finsuppSupportedLt`,
  `PaperLib.LocallyConvex.dieudonneSchwartz_finsupp_nat_real`: Part (iv) of the
  Dieudonné–Schwartz theorem on `ℕ →₀ ℝ`.
* `PaperLib.LocallyConvex.not_isStrictInductiveSystem_lp_two_norm_weak`: norm-to-weak
  counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` having closed steps yet failing strictness.
* `PaperLib.LocallyConvex.norm_disjointDyadicLp2_le`,
  `PaperLib.LocallyConvex.disjointDyadicLp2_apply_pair`,
  `PaperLib.LocallyConvex.strict_nonClosed_nonRegular_lp_two_counterexample`: strict inductive
  system in `lp (fun _ : ℕ ↦ ℝ) 2` failing closed steps, ambient closedness, and regularity.

## References

* [N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*][bourbaki1987] (1987),
  Springer-Verlag, Berlin, Chapters II–III, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4,
  MR910295.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [F. Trèves, *Topological Vector Spaces, Distributions and Kernels*][treves1967] (1967),
  Academic Press, New York–London, MR225131.

## Tags

locally convex space, strict inductive limit, direct sum, Dieudonné–Schwartz theorem, regularity
-/

public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ENNReal NNReal Pointwise

namespace PaperLib.LocallyConvex

open _root_.LocallyConvex

section InducedHelpers

private lemma induced_isTopologicalAddGroup {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] (f : A →+ B) :
    @IsTopologicalAddGroup A (TopologicalSpace.induced f inferInstance) _ := by
  let _ := TopologicalSpace.induced f inferInstance
  exact isTopologicalAddGroup_induced f

private lemma induced_continuousSMul {R A B : Type*} [Semiring R] [TopologicalSpace R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [TopologicalSpace B]
    [ContinuousSMul R B] (f : A →ₗ[R] B) :
    @ContinuousSMul R A _ _ (TopologicalSpace.induced f inferInstance) := by
  let _ := TopologicalSpace.induced f inferInstance
  exact continuousSMul_induced f

private lemma induced_locallyConvexSpace {R A B : Type*} [Semiring R] [PartialOrder R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] [TopologicalSpace B]
    [LocallyConvexSpace R B] (f : A →ₗ[R] B) :
    @LocallyConvexSpace R A _ _ _ _ (TopologicalSpace.induced f inferInstance) := by
  let _ := TopologicalSpace.induced f inferInstance
  exact LocallyConvexSpace.induced f

private lemma induced_t2Space {A B : Type*} [TopologicalSpace B] [T2Space B] {f : A → B}
    (hf : Function.Injective f) : @T2Space A (TopologicalSpace.induced f inferInstance) := by
  let _ := TopologicalSpace.induced f inferInstance
  exact T2Space.of_injective_continuous hf continuous_induced_dom

private lemma induced_continuous_dom {A B : Type*} [tB : TopologicalSpace B] (g : A → B) :
    @Continuous A B (TopologicalSpace.induced g tB) tB g := by
  let _ := TopologicalSpace.induced g tB
  exact continuous_induced_dom

private lemma induced_continuous_rng_of {A B C : Type*} [tA : TopologicalSpace A]
    [tC : TopologicalSpace C] {g : B → C} {h : A → B}
    (hcont : @Continuous A C tA tC (g ∘ h)) :
    @Continuous A B tA (TopologicalSpace.induced g tC) h := by
  let _ := TopologicalSpace.induced g tC
  exact continuous_induced_rng.mpr hcont

private lemma le_of_continuous_id {A : Type*} {t₁ t₂ : TopologicalSpace A}
    (h : @Continuous A A t₁ t₂ id) : t₁ ≤ t₂ := by
  let _ := t₁
  exact (@continuous_id_iff_le A t₁ t₂).mp h

private lemma continuous_comp_top {A B C : Type*} {tA : TopologicalSpace A}
    {tB : TopologicalSpace B} {tC : TopologicalSpace C} {f : B → C} {g : A → B}
    (hf : @Continuous B C tB tC f) (hg : @Continuous A B tA tB g) :
    @Continuous A C tA tC (f ∘ g) := by
  let _ := tA; let _ := tB; let _ := tC
  exact hf.comp hg

private lemma isClosed_mem_of_tendsto_top {A : Type*} {tA : TopologicalSpace A} {s : Set A}
    (hs : @IsClosed A tA s) {u : ℕ → A} {a : A} (hu : Tendsto u atTop (@nhds A tA a))
    (hmem : ∀ m, u m ∈ s) : a ∈ s := by
  let _ := tA
  exact hs.mem_of_tendsto hu (Eventually.of_forall hmem)

private lemma topology_le_norm_of_seminorm_bound {E : Type*} [nE : NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : TopologicalSpace E} (hadd : @IsTopologicalAddGroup E t _)
    (hsmul : @ContinuousSMul ℝ E _ _ t) (hlc : @LocallyConvexSpace ℝ E _ _ _ _ t)
    (hbound : ∀ q : Seminorm ℝ E, @Continuous E ℝ t _ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, q x ≤ C * ‖x‖) :
    nE.toUniformSpace.toTopologicalSpace ≤ t := by
  intro U hUo
  rw [@isOpen_iff_mem_nhds E nE.toUniformSpace.toTopologicalSpace]
  intro x₀ hx₀
  have hU_nhds : (fun x : E ↦ x + x₀) ⁻¹' U ∈ @nhds E t 0 := by
    let _ := t
    exact ((continuous_add_const x₀).isOpen_preimage U hUo).mem_nhds (by simpa using hx₀)
  have hex : ∃ q : Seminorm ℝ E, ∃ r > 0, @Continuous E ℝ t _ q ∧ q.ball 0 r ⊆
      (fun x : E ↦ x + x₀) ⁻¹' U := by
    let _ := t
    have hws := with_gaugeSeminormFamily (𝕜 := ℝ) (E := E)
    obtain ⟨s, r, hr, hsub⟩ := (hws.mem_nhds_iff 0 _).mp hU_nhds
    refine ⟨s.sup (gaugeSeminormFamily ℝ E), r, hr,
      Finset.sup_induction (p := fun p : Seminorm ℝ E ↦ Continuous ⇑p) continuous_const
        (fun _ ha _ hb ↦ Continuous.max ha hb) fun i _ ↦ hws.continuous_seminorm i, hsub⟩
  obtain ⟨q, r, hr, hq_cont, hsub⟩ := hex
  obtain ⟨C, hC0, hq_all⟩ := hbound q hq_cont
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds x₀ (div_pos hr (by positivity : (0 : ℝ) < C + 1))) fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hqx : q (x - x₀) < r := by
    calc q (x - x₀) ≤ C * ‖x - x₀‖ := hq_all (x - x₀)
      _ ≤ C * (r / (C + 1)) := mul_le_mul_of_nonneg_left hx.le hC0
      _ < (C + 1) * (r / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C)
          (div_pos hr (by positivity))
      _ = r := mul_div_cancel₀ r (by positivity)
  have hmem : x - x₀ + x₀ ∈ U := hsub (by simpa [Seminorm.mem_ball_zero] using hqx)
  rwa [sub_add_cancel] at hmem

end InducedHelpers

section FinsuppDirectSum

/-- The `ℝ`-submodule of finitely supported real sequences supported in `{k : ℕ | k < n}`. -/
@[expose]
def finsuppSupportedLt (n : ℕ) : Submodule ℝ (ℕ →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {k : ℕ | k < n}

/-- Definitional unfolding of `PaperLib.LocallyConvex.finsuppSupportedLt`. -/
theorem finsuppSupportedLt_def (n : ℕ) :
    finsuppSupportedLt n = Finsupp.supported ℝ ℝ {k : ℕ | k < n} := rfl

/-- The `0`-th prefix subspace `finsuppSupportedLt 0` is `⊥`. -/
@[simp]
theorem finsuppSupportedLt_zero : finsuppSupportedLt 0 = ⊥ := by
  simp [finsuppSupportedLt]

/-- Membership characterization for `PaperLib.LocallyConvex.finsuppSupportedLt n`. -/
@[grind =]
theorem mem_finsuppSupportedLt_iff {n : ℕ} {x : ℕ →₀ ℝ} :
    x ∈ finsuppSupportedLt n ↔ ∀ k : ℕ, n ≤ k → x k = 0 := by
  rw [finsuppSupportedLt, Finsupp.mem_supported']
  simp only [Set.mem_ofPred_eq, not_lt]

/-- A single-coordinate finitely supported vector at `k < n` lies in `finsuppSupportedLt n`. -/
theorem single_mem_finsuppSupportedLt {n k : ℕ} (hk : k < n) (c : ℝ) :
    Finsupp.single k c ∈ finsuppSupportedLt n :=
  Finsupp.single_mem_supported ℝ c hk

/-- `PaperLib.LocallyConvex.finsuppSupportedLt` is monotone in `n`. -/
theorem finsuppSupportedLt_mono : Monotone finsuppSupportedLt :=
  fun _ _ hmn ↦ Finsupp.supported_mono fun _ hk ↦ lt_of_lt_of_le hk hmn

/-- `PaperLib.LocallyConvex.finsuppSupportedLt` is strictly monotone in `n`. -/
theorem finsuppSupportedLt_strictMono : StrictMono finsuppSupportedLt :=
  strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne
    (finsuppSupportedLt_mono (Nat.le_succ n)) fun h ↦ by
      have hmem := single_mem_finsuppSupportedLt (Nat.lt_succ_self n) (1 : ℝ)
      rw [← h, mem_finsuppSupportedLt_iff] at hmem
      simpa using hmem n le_rfl

/-- Canonical `ℝ`-linear equivalence `finsuppSupportedLt n ≃ₗ[ℝ] (Fin n → ℝ)`. -/
@[expose]
noncomputable def finsuppSupportedLtEquivFin (n : ℕ) :
    finsuppSupportedLt n ≃ₗ[ℝ] (Fin n → ℝ) :=
  (Finsupp.supportedEquivFinsupp {k : ℕ | k < n}).trans
    ((Finsupp.domLCongr Fin.equivSubtype.symm).trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)))

/-- Coordinate evaluation of `PaperLib.LocallyConvex.finsuppSupportedLtEquivFin`. -/
@[simp]
theorem finsuppSupportedLtEquivFin_apply (n : ℕ) (x : finsuppSupportedLt n) (i : Fin n) :
    finsuppSupportedLtEquivFin n x i = (x : ℕ →₀ ℝ) (i : ℕ) := rfl

/-- Coordinate evaluation of `(PaperLib.LocallyConvex.finsuppSupportedLtEquivFin n).symm`. -/
@[simp]
theorem finsuppSupportedLtEquivFin_symm_apply_coe (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ((finsuppSupportedLtEquivFin n).symm v : ℕ →₀ ℝ) (i : ℕ) = v i := by
  have h := congr_fun ((finsuppSupportedLtEquivFin n).apply_symm_apply v) i
  simpa [finsuppSupportedLtEquivFin_apply] using h

/-- Vanishing beyond `n` for `(PaperLib.LocallyConvex.finsuppSupportedLtEquivFin n).symm v`. -/
theorem finsuppSupportedLtEquivFin_symm_apply_of_le (n : ℕ) (v : Fin n → ℝ) {k : ℕ}
    (hk : n ≤ k) :
    ((finsuppSupportedLtEquivFin n).symm v : ℕ →₀ ℝ) k = 0 :=
  mem_finsuppSupportedLt_iff.mp ((finsuppSupportedLtEquivFin n).symm v).2 k hk

/-- The canonical Euclidean topology on `finsuppSupportedLt n`, induced via
`finsuppSupportedLtEquivFin n : finsuppSupportedLt n ≃ₗ[ℝ] (Fin n → ℝ)`. -/
@[expose, instance_reducible]
noncomputable def finsuppSupportedLtTopology (n : ℕ) : TopologicalSpace (finsuppSupportedLt n) :=
  TopologicalSpace.induced (finsuppSupportedLtEquivFin n) inferInstance

/-- Definitional unfolding of `PaperLib.LocallyConvex.finsuppSupportedLtTopology`. -/
theorem finsuppSupportedLtTopology_def (n : ℕ) :
    finsuppSupportedLtTopology n =
      TopologicalSpace.induced (finsuppSupportedLtEquivFin n) inferInstance := rfl

/-- Canonical continuous `ℝ`-linear equivalence `finsuppSupportedLt n ≃L[ℝ] (Fin n → ℝ)` for
`finsuppSupportedLtTopology n`. -/
@[expose]
noncomputable def finsuppSupportedLtCLE (n : ℕ) :
    let _ := finsuppSupportedLtTopology n
    finsuppSupportedLt n ≃L[ℝ] (Fin n → ℝ) :=
  let _ := finsuppSupportedLtTopology n
  { finsuppSupportedLtEquivFin n with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr
      (continuous_id.congr fun v ↦ ((finsuppSupportedLtEquivFin n).apply_symm_apply v).symm) }

/-- Coordinate evaluation of `PaperLib.LocallyConvex.finsuppSupportedLtCLE`. -/
theorem finsuppSupportedLtCLE_apply (n : ℕ) (x : finsuppSupportedLt n) (i : Fin n) :
    let _ := finsuppSupportedLtTopology n
    finsuppSupportedLtCLE n x i = (x : ℕ →₀ ℝ) (i : ℕ) := rfl

/-- Coordinate evaluation of `(PaperLib.LocallyConvex.finsuppSupportedLtCLE n).symm`. -/
theorem finsuppSupportedLtCLE_symm_apply_coe (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    let _ := finsuppSupportedLtTopology n
    ((finsuppSupportedLtCLE n).symm v : ℕ →₀ ℝ) (i : ℕ) = v i :=
  finsuppSupportedLtEquivFin_symm_apply_coe n v i

private lemma finsuppSupportedLt_isTopologicalAddGroup (n : ℕ) :
    @IsTopologicalAddGroup (finsuppSupportedLt n) (finsuppSupportedLtTopology n) _ :=
  induced_isTopologicalAddGroup (finsuppSupportedLtEquivFin n).toAddMonoidHom

private lemma finsuppSupportedLt_continuousSMul (n : ℕ) :
    @ContinuousSMul ℝ (finsuppSupportedLt n) _ _ (finsuppSupportedLtTopology n) :=
  induced_continuousSMul (finsuppSupportedLtEquivFin n).toLinearMap

private lemma finsuppSupportedLt_locallyConvexSpace (n : ℕ) :
    @LocallyConvexSpace ℝ (finsuppSupportedLt n) _ _ _ _ (finsuppSupportedLtTopology n) :=
  induced_locallyConvexSpace (finsuppSupportedLtEquivFin n).toLinearMap

/-- `(finsuppSupportedLt, finsuppSupportedLtTopology)` is a strict countable locally convex
inductive system on `ℕ →₀ ℝ`. -/
theorem isStrictInductiveSystem_finsuppSupportedLt :
    IsStrictInductiveSystem finsuppSupportedLt finsuppSupportedLtTopology := by
  refine ⟨finsuppSupportedLt_mono, fun x ↦ ?_,
    finsuppSupportedLt_isTopologicalAddGroup, finsuppSupportedLt_continuousSMul,
    finsuppSupportedLt_locallyConvexSpace, fun n h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := x.support.bddAbove
    refine ⟨N + 1, mem_finsuppSupportedLt_iff.mpr fun k hk ↦ ?_⟩
    by_contra hxk
    exact absurd (hN (Finsupp.mem_support_iff.mpr hxk)) (not_le_of_gt hk)
  · let _ := finsuppSupportedLtTopology n
    let _ := finsuppSupportedLtTopology (n + 1)
    let f : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun v i ↦ if hi : (i : ℕ) < n then v ⟨i, hi⟩ else 0
    have hf_cont : Continuous f := continuous_pi fun i ↦ by
      by_cases hi : (i : ℕ) < n
      · simpa [f, hi] using continuous_apply (⟨i, hi⟩ : Fin n)
      · simpa [f, hi] using (continuous_const : Continuous fun _ : Fin n → ℝ ↦ (0 : ℝ))
    let g : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun w i ↦ w i.castSucc
    have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_apply i.castSucc
    have hf_left : ∀ v : Fin n → ℝ, g (f v) = v := fun v ↦ funext fun i ↦ by simp [g, f, i.isLt]
    have hf_ind : Topology.IsInducing f :=
      Topology.IsInducing.of_comp hf_cont hg_cont (by
        rw [show g ∘ f = id from funext hf_left]
        exact Topology.IsInducing.id)
    have hcomp : (finsuppSupportedLtEquivFin (n + 1)) ∘ Submodule.inclusion h =
        f ∘ finsuppSupportedLtEquivFin n := by
      ext x i
      by_cases hi : (i : ℕ) < n
      · simp [f, hi]
      · simp only [comp_apply, finsuppSupportedLtEquivFin_apply, Submodule.coe_inclusion, f, hi,
          ↓reduceDIte]
        exact mem_finsuppSupportedLt_iff.mp x.2 (i : ℕ) (not_lt.mp hi)
    have h1 :
        Topology.IsInducing ((finsuppSupportedLtEquivFin (n + 1)) ∘ Submodule.inclusion h) := by
      rw [hcomp]
      exact hf_ind.comp ⟨rfl⟩
    exact ((show Topology.IsInducing (finsuppSupportedLtEquivFin (n + 1)) from
      ⟨rfl⟩).of_comp_iff).mp h1

private lemma finsuppSupportedLt_t2Space (n : ℕ) :
    @T2Space (finsuppSupportedLt n) (finsuppSupportedLtTopology n) :=
  induced_t2Space (finsuppSupportedLtEquivFin n).injective

private lemma finsuppSupportedLt_completeSpace (n : ℕ) :
    @CompleteSpace (finsuppSupportedLt n) (@IsTopologicalAddGroup.rightUniformSpace
      (finsuppSupportedLt n) _ (finsuppSupportedLtTopology n)
      (finsuppSupportedLt_isTopologicalAddGroup n)) := by
  let _ := finsuppSupportedLtTopology n
  let _ := finsuppSupportedLt_isTopologicalAddGroup n
  let _ : UniformSpace (finsuppSupportedLt n) :=
    IsTopologicalAddGroup.rightUniformSpace (finsuppSupportedLt n)
  have : IsUniformAddGroup (finsuppSupportedLt n) := isUniformAddGroup_of_addCommGroup
  let eH := (finsuppSupportedLtCLE n).toHomeomorph
  have he : IsUniformEmbedding eH.symm.toEquiv :=
    ⟨AddMonoidHom.isUniformInducing_of_isInducing
      (f := (finsuppSupportedLtEquivFin n).symm.toAddMonoidHom) eH.symm.isInducing,
      eH.symm.injective⟩
  exact (completeSpace_congr he).mp inferInstance

private lemma finsuppSupportedLt_baireSpace (n : ℕ) :
    @BaireSpace (finsuppSupportedLt n) (finsuppSupportedLtTopology n) := by
  let _ := finsuppSupportedLtTopology n
  exact (finsuppSupportedLtCLE n).toHomeomorph.isOpenEmbedding.baireSpace

private lemma finsuppSupportedLt_firstCountable (n : ℕ) :
    @FirstCountableTopology (finsuppSupportedLt n) (finsuppSupportedLtTopology n) := by
  let _ := finsuppSupportedLtTopology n
  exact (finsuppSupportedLtCLE n).toHomeomorph.isEmbedding.firstCountableTopology

/-- `PaperLib.LocallyConvex.finsuppSupportedLt` with `finsuppSupportedLtTopology` has closed
steps. -/
theorem hasClosedSteps_finsuppSupportedLt :
    HasClosedSteps finsuppSupportedLt finsuppSupportedLtTopology :=
  HasClosedSteps.of_completeSpace isStrictInductiveSystem_finsuppSupportedLt
    finsuppSupportedLt_completeSpace finsuppSupportedLt_t2Space

private lemma finsuppSupportedLt_barrelledSpace (n : ℕ) :
    @BarrelledSpace ℝ (finsuppSupportedLt n) _ _ _ (finsuppSupportedLtTopology n) := by
  let _ := finsuppSupportedLtTopology n
  have : IsTopologicalAddGroup (finsuppSupportedLt n) := finsuppSupportedLt_isTopologicalAddGroup n
  have : ContinuousSMul ℝ (finsuppSupportedLt n) := finsuppSupportedLt_continuousSMul n
  have : BaireSpace (finsuppSupportedLt n) := finsuppSupportedLt_baireSpace n
  infer_instance

private lemma finsuppSupportedLt_bornologicalSpace (n : ℕ) :
    @BornologicalSpace ℝ (finsuppSupportedLt n) _ _ _ (finsuppSupportedLtTopology n) := by
  let _ := finsuppSupportedLtTopology n
  have : IsTopologicalAddGroup (finsuppSupportedLt n) := finsuppSupportedLt_isTopologicalAddGroup n
  have : ContinuousSMul ℝ (finsuppSupportedLt n) := finsuppSupportedLt_continuousSMul n
  have : FirstCountableTopology (finsuppSupportedLt n) := finsuppSupportedLt_firstCountable n
  infer_instance

/-- **Dieudonné–Schwartz Theorem, Part (iv) (Direct-Sum Realization on `ℕ →₀ ℝ`)**. -/
theorem dieudonneSchwartz_finsupp_nat_real :
    let t := strictInductiveTopology finsuppSupportedLt finsuppSupportedLtTopology
    Nontrivial (ℕ →₀ ℝ) ∧ @T2Space (ℕ →₀ ℝ) t ∧ @LocallyConvexSpace ℝ (ℕ →₀ ℝ) _ _ _ _ t ∧
      @CompleteSpace (ℕ →₀ ℝ) (@IsTopologicalAddGroup.rightUniformSpace (ℕ →₀ ℝ) _ t
        (strictInductiveTopology_isTopologicalAddGroup _ _)) ∧
      @BarrelledSpace ℝ (ℕ →₀ ℝ) _ _ _ t ∧ @BornologicalSpace ℝ (ℕ →₀ ℝ) _ _ _ t ∧
      IsRegularInductiveLimit finsuppSupportedLt finsuppSupportedLtTopology ∧
      ¬ @BaireSpace (ℕ →₀ ℝ) t ∧ ¬ @FirstCountableTopology (ℕ →₀ ℝ) t ∧
      ¬ @TopologicalSpace.MetrizableSpace (ℕ →₀ ℝ) t := by
  have hS := isStrictInductiveSystem_finsuppSupportedLt
  have hclosed := hasClosedSteps_finsuppSupportedLt
  have hinf : ∀ N : ℕ, ∃ n ≥ N, finsuppSupportedLt n < finsuppSupportedLt (n + 1) := fun N ↦
    ⟨N, le_rfl, finsuppSupportedLt_strictMono (Nat.lt_succ_self N)⟩
  exact ⟨⟨0, Finsupp.single 0 1, fun h ↦ by simpa using DFunLike.congr_fun h 0⟩,
    hS.t2Space hclosed finsuppSupportedLt_t2Space,
    strictInductiveTopology_locallyConvexSpace_real _ _,
    hS.completeSpace hclosed finsuppSupportedLt_completeSpace,
    hS.barrelledSpace_real finsuppSupportedLt_barrelledSpace,
    hS.bornologicalSpace_real finsuppSupportedLt_bornologicalSpace,
    hS.isRegularInductiveLimit hclosed, hS.not_baireSpace hclosed hinf,
    hS.not_firstCountableTopology hclosed finsuppSupportedLt_completeSpace hinf,
    hS.not_metrizableSpace hclosed finsuppSupportedLt_completeSpace hinf⟩

end FinsuppDirectSum

section SharpnessWitnesses

private noncomputable def lp2WeakS : ℕ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦ ⊤

@[instance_reducible]
private noncomputable def lp2WeakTop : ∀ n, TopologicalSpace (lp2WeakS n)
  | 0 => TopologicalSpace.induced (lp2WeakS 0).subtype inferInstance
  | m + 1 => TopologicalSpace.induced
      (fun x : lp2WeakS (m + 1) ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x : lp (fun _ : ℕ ↦ ℝ) 2))
      inferInstance

/-- **Non-strict counterexample**: on `lp (fun _ : ℕ ↦ ℝ) 2`, taking every step to be `⊤` with
the `ℓ²`-norm topology on step `0` and `WeakSpace ℝ (lp _ 2)` on steps `n + 1` gives a covering
monotone system of Hausdorff locally convex spaces with continuous inclusions and closed steps
(`HasClosedSteps`), yet fails `IsStrictInductiveSystem` and fails to induce the step `0` topology
from `strictInductiveTopology`. -/
theorem not_isStrictInductiveSystem_lp_two_norm_weak :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let S : ℕ → Submodule ℝ V := fun _ ↦ ⊤
    let τ : ∀ n, TopologicalSpace (S n) := fun n ↦ match n with
      | 0 => TopologicalSpace.induced (S 0).subtype inferInstance
      | m + 1 => TopologicalSpace.induced (fun x : S (m + 1) ↦ toWeakSpace ℝ V (x : V))
          inferInstance
    HasClosedSteps S τ ∧
      (∀ n, @IsTopologicalAddGroup (S n) (τ n) _ ∧ @ContinuousSMul ℝ (S n) _ _ (τ n) ∧
        @LocallyConvexSpace ℝ (S n) _ _ _ _ (τ n) ∧ @T2Space (S n) (τ n)) ∧
      (∀ (n : ℕ) (h : S n ≤ S (n + 1)),
        @Continuous (S n) (S (n + 1)) (τ n) (τ (n + 1)) (Submodule.inclusion h)) ∧
      ¬ IsStrictInductiveSystem S τ ∧
      ¬ @Topology.IsInducing (S 0) V (τ 0) (strictInductiveTopology S τ) (S 0).subtype := by
  change HasClosedSteps lp2WeakS lp2WeakTop ∧
    (∀ n, @IsTopologicalAddGroup (lp2WeakS n) (lp2WeakTop n) _ ∧
      @ContinuousSMul ℝ (lp2WeakS n) _ _ (lp2WeakTop n) ∧
      @LocallyConvexSpace ℝ (lp2WeakS n) _ _ _ _ (lp2WeakTop n) ∧
      @T2Space (lp2WeakS n) (lp2WeakTop n)) ∧
    (∀ (n : ℕ) (h : lp2WeakS n ≤ lp2WeakS (n + 1)),
      @Continuous (lp2WeakS n) (lp2WeakS (n + 1)) (lp2WeakTop n) (lp2WeakTop (n + 1))
        (Submodule.inclusion h)) ∧
    ¬ IsStrictInductiveSystem lp2WeakS lp2WeakTop ∧
    ¬ @Topology.IsInducing (lp2WeakS 0) (lp (fun _ : ℕ ↦ ℝ) 2) (lp2WeakTop 0)
      (strictInductiveTopology lp2WeakS lp2WeakTop) (lp2WeakS 0).subtype
  let V := lp (fun _ : ℕ ↦ ℝ) 2
  have hlcW : LocallyConvexSpace ℝ (WeakSpace ℝ V) := WeakBilin.locallyConvexSpace
  -- Step 1: Closed steps, TVS axioms on each step, and continuous transition inclusions.
  have hclosed : HasClosedSteps lp2WeakS lp2WeakTop := fun n ↦ ⟨le_rfl, by
    let _ := lp2WeakTop (n + 1)
    have heq : {x : lp2WeakS (n + 1) | (x : V) ∈ lp2WeakS n} = Set.univ := by
      ext; simp [lp2WeakS]
    rw [heq]
    exact isClosed_univ⟩
  have htvs : ∀ n, @IsTopologicalAddGroup (lp2WeakS n) (lp2WeakTop n) _ ∧
      @ContinuousSMul ℝ (lp2WeakS n) _ _ (lp2WeakTop n) ∧
      @LocallyConvexSpace ℝ (lp2WeakS n) _ _ _ _ (lp2WeakTop n) ∧
      @T2Space (lp2WeakS n) (lp2WeakTop n) := fun n ↦ by
    cases n with
    | zero =>
      exact ⟨induced_isTopologicalAddGroup (lp2WeakS 0).subtype.toAddMonoidHom,
        induced_continuousSMul (lp2WeakS 0).subtype,
        induced_locallyConvexSpace (lp2WeakS 0).subtype,
        induced_t2Space Subtype.val_injective⟩
    | succ n =>
      let g : lp2WeakS (n + 1) →ₗ[ℝ] WeakSpace ℝ V :=
        (toWeakSpaceCLM ℝ V).toLinearMap.comp (lp2WeakS (n + 1)).subtype
      exact ⟨induced_isTopologicalAddGroup g.toAddMonoidHom, induced_continuousSMul g,
        induced_locallyConvexSpace g,
        induced_t2Space (f := g) fun _ _ h ↦ Subtype.ext ((toWeakSpace ℝ V).injective h)⟩
  have hcont : ∀ (n : ℕ) (h : lp2WeakS n ≤ lp2WeakS (n + 1)),
      @Continuous (lp2WeakS n) (lp2WeakS (n + 1)) (lp2WeakTop n) (lp2WeakTop (n + 1))
        (Submodule.inclusion h) := fun n _ ↦ by
    cases n with
    | zero =>
      exact induced_continuous_rng_of (tA := lp2WeakTop 0)
        ((toWeakSpaceCLM ℝ V).continuous.comp (induced_continuous_dom (lp2WeakS 0).subtype))
    | succ n =>
      exact induced_continuous_rng_of (tA := lp2WeakTop (n + 1))
        (induced_continuous_dom (fun x : lp2WeakS (n + 1) ↦ toWeakSpace ℝ V (x : V)))
  -- Step 2: Step 0 → Step 1 fails to be topologically inducing (norm ≠ weak on ℓ²).
  have hnot_ind_01 : ¬ @Topology.IsInducing (lp2WeakS 0) (lp2WeakS 1) (lp2WeakTop 0)
      (lp2WeakTop 1) (Submodule.inclusion (le_rfl : lp2WeakS 0 ≤ lp2WeakS 1)) := fun hind ↦ by
    apply not_isTopologicalHomomorphism_toWeakSpaceCLM_lp_two
    refine ⟨(toWeakSpaceCLM ℝ V).continuous, ?_⟩
    have he0_ind : @Topology.IsInducing V (lp2WeakS 0) inferInstance (lp2WeakTop 0)
        (fun v ↦ ⟨v, trivial⟩) := by
      let _ : TopologicalSpace (lp2WeakS 0) := lp2WeakTop 0
      exact (show Topology.IsInducing (lp2WeakS 0).subtype from ⟨rfl⟩).of_comp_iff.mp
        Topology.IsInducing.id
    have hind_w : @Topology.IsInducing (lp2WeakS 1) (WeakSpace ℝ V) (lp2WeakTop 1) inferInstance
        (fun x : lp2WeakS 1 ↦ toWeakSpace ℝ V (x : V)) :=
      @Topology.IsInducing.mk _ _ (lp2WeakTop 1) inferInstance _ rfl
    let _ := lp2WeakTop 0
    let _ := lp2WeakTop 1
    exact hind_w.comp (hind.comp he0_ind)
  -- Step 3: Ambient strict inductive topology cannot induce the norm topology on step 0.
  have hnot_ind_ambient : ¬ @Topology.IsInducing (lp2WeakS 0) V (lp2WeakTop 0)
      (strictInductiveTopology lp2WeakS lp2WeakTop) (lp2WeakS 0).subtype := fun hind ↦ by
    apply not_isTopologicalHomomorphism_toWeakSpaceCLM_lp_two
    refine ⟨(toWeakSpaceCLM ℝ V).continuous, ?_⟩
    have hweak_le_ind : TopologicalSpace.induced (toWeakSpaceCLM ℝ V) inferInstance ≤
        strictInductiveTopology lp2WeakS lp2WeakTop := by
      have he1_weak : @Continuous V (lp2WeakS 1)
          (TopologicalSpace.induced (toWeakSpaceCLM ℝ V) inferInstance) (lp2WeakTop 1)
          (fun v ↦ ⟨v, trivial⟩) :=
        induced_continuous_rng_of
          (tA := TopologicalSpace.induced (toWeakSpaceCLM ℝ V) inferInstance)
          (induced_continuous_dom (toWeakSpaceCLM ℝ V))
      exact le_of_continuous_id (continuous_comp_top
        (tA := TopologicalSpace.induced (toWeakSpaceCLM ℝ V) inferInstance)
        (tB := lp2WeakTop 1) (tC := strictInductiveTopology lp2WeakS lp2WeakTop)
        (strictInductiveTopology_continuous_subtype lp2WeakS lp2WeakTop 1) he1_weak)
    have hind_le_norm : strictInductiveTopology lp2WeakS lp2WeakTop ≤
        (inferInstance : TopologicalSpace V) := by
      have he0 : @Continuous V (lp2WeakS 0)
          (strictInductiveTopology lp2WeakS lp2WeakTop) (lp2WeakTop 0) (fun v ↦ ⟨v, trivial⟩) := by
        let _ := lp2WeakTop 0
        let _ := strictInductiveTopology lp2WeakS lp2WeakTop
        exact hind.continuous_iff.mpr continuous_id
      have he0_out : @Continuous (lp2WeakS 0) V (lp2WeakTop 0) inferInstance
          (lp2WeakS 0).subtype :=
        induced_continuous_dom (lp2WeakS 0).subtype
      exact le_of_continuous_id (continuous_comp_top
        (tA := strictInductiveTopology lp2WeakS lp2WeakTop) (tB := lp2WeakTop 0)
        (tC := inferInstance) he0_out he0)
    exact ⟨le_antisymm (continuous_iff_le_induced.mp (toWeakSpaceCLM ℝ V).continuous)
      (hweak_le_ind.trans hind_le_norm)⟩
  exact ⟨hclosed, htvs, hcont, fun hsys ↦ hnot_ind_01 (hsys.isInducing_inclusion 0),
    hnot_ind_ambient⟩

/-- Sequence of disjointly supported dyadic vectors `m ↦ ∑' k, 2⁻ᵏ e_{pair(m, k)}` in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
@[expose]
noncomputable def disjointDyadicLp2 (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k • lp.single 2 (Nat.pair m k) (1 : ℝ)

/-- Definitional unfolding of `PaperLib.LocallyConvex.disjointDyadicLp2`. -/
theorem disjointDyadicLp2_def (m : ℕ) :
    disjointDyadicLp2 m = ∑' k : ℕ, (1 / 2 : ℝ) ^ k • lp.single 2 (Nat.pair m k) (1 : ℝ) := rfl

private lemma norm_smul_single_disjointDyadicLp2 (m k : ℕ) :
    ‖(1 / 2 : ℝ) ^ k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k) 1‖ = (1 / 2 : ℝ) ^ k := by
  rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, mul_one]

private lemma summable_disjointDyadicLp2 (m : ℕ) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k) 1) :=
  Summable.of_norm (by simp only [norm_smul_single_disjointDyadicLp2]; exact summable_geometric_two)

/-- Norm bound `‖disjointDyadicLp2 m‖ ≤ 2` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem norm_disjointDyadicLp2_le (m : ℕ) : ‖disjointDyadicLp2 m‖ ≤ 2 :=
  tsum_of_norm_bounded hasSum_geometric_two fun k ↦ (norm_smul_single_disjointDyadicLp2 m k).le

/-- Evaluation of `PaperLib.LocallyConvex.disjointDyadicLp2 m` at Rosenberg–Strong
(`Nat.pair`) coordinates. -/
theorem disjointDyadicLp2_apply_pair (m m' k : ℕ) :
    (disjointDyadicLp2 m : ℕ → ℝ) (Nat.pair m' k) = if m = m' then (1 / 2 : ℝ) ^ k else 0 := by
  let evalCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (Nat.pair m' k)
  change evalCLM (disjointDyadicLp2 m) = _
  rw [disjointDyadicLp2, evalCLM.map_tsum (summable_disjointDyadicLp2 m)]
  by_cases hm : m = m'
  · subst hm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, tsum_eq_single k]
    · change (1 / 2 : ℝ) ^ k *
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k) 1) (Nat.pair m k) = _
      rw [lp.coeFn_single, Pi.single_eq_same, mul_one]
    · intro k' hk'
      change (1 / 2 : ℝ) ^ k' *
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k') 1) (Nat.pair m k) = 0
      rw [lp.coeFn_single, Pi.single_eq_of_ne (fun h ↦ hk' (Nat.pair_eq_pair.mp h).2.symm),
        mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine HasSum.tsum_eq ?_
    have hzero : (fun k' : ℕ ↦ evalCLM ((1 / 2 : ℝ) ^ k' •
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k') 1)) = 0 := funext fun k' ↦ by
      change (1 / 2 : ℝ) ^ k' *
          (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (Nat.pair m k') 1) (Nat.pair m' k) = 0
      rw [lp.coeFn_single, Pi.single_eq_of_ne (fun h ↦ hm (Nat.pair_eq_pair.mp h).1.symm),
        mul_zero]
    rw [hzero]
    exact hasSum_zero

private noncomputable def strictNonClosedAmbient : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ ((finitelySupportedLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∪
    Set.range disjointDyadicLp2)

private noncomputable def strictNonClosedStep (n : ℕ) : Submodule ℝ strictNonClosedAmbient :=
  (Submodule.span ℝ ((finitelySupportedLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∪
    disjointDyadicLp2 '' {m : ℕ | m < n})).comap strictNonClosedAmbient.subtype

@[instance_reducible]
private noncomputable def strictNonClosedTop (n : ℕ) :
    TopologicalSpace (strictNonClosedStep n) :=
  TopologicalSpace.induced (fun x : strictNonClosedStep n ↦ ((x : strictNonClosedAmbient) :
    lp (fun _ : ℕ ↦ ℝ) 2)) inferInstance

private lemma range_single_mem_finitelySupportedLp2 (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    (∑ i ∈ Finset.range m, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) ∈ finitelySupportedLp2 :=
  finitelySupportedLp2.sum_mem fun i _ ↦ single_mem_finitelySupportedLp2 i _

private lemma strictNonClosed_hy_not_S (n : ℕ) :
    (⟨disjointDyadicLp2 n, Submodule.subset_span (Or.inr (mem_range_self n))⟩ :
      strictNonClosedAmbient) ∉ strictNonClosedStep n := fun hn ↦ by
  change disjointDyadicLp2 n ∈ Submodule.span ℝ
    ((finitelySupportedLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∪
      disjointDyadicLp2 '' {m : ℕ | m < n}) at hn
  rw [Submodule.span_union, Submodule.mem_sup] at hn
  rcases hn with ⟨f, hf, g, hg, hfg⟩
  have hsp : Submodule.span ℝ (finitelySupportedLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      finitelySupportedLp2 := Submodule.span_eq _
  rw [hsp] at hf
  have hf_fin : (Function.support (f : ℕ → ℝ)).Finite := mem_finitelySupportedLp2_iff.mp hf
  obtain ⟨K, hK⟩ := (hf_fin.toFinset.bddAbove : BddAbove (hf_fin.toFinset : Set ℕ))
  have hf_zero : (f : ℕ → ℝ) (Nat.pair n (K + 1)) = 0 := by
    by_contra hne
    have hle := hK (hf_fin.mem_toFinset.mpr hne)
    have hlt : K + 1 ≤ Nat.pair n (K + 1) := Nat.right_le_pair n (K + 1)
    omega
  have hg_zero : (g : ℕ → ℝ) (Nat.pair n (K + 1)) = 0 := by
    rw [Submodule.mem_span_image_iff_exists_fun] at hg
    rcases hg with ⟨s, hs, c, rfl⟩
    simp only [Finset.sum_apply, lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [disjointDyadicLp2_apply_pair (m : ℕ) n (K + 1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (hs m.2).ne, mul_zero]
  have hsum_val :=
    congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (z : ℕ → ℝ) (Nat.pair n (K + 1))) hfg
  simp only [lp.coeFn_add, Pi.add_apply, hf_zero, hg_zero, add_zero,
    disjointDyadicLp2_apply_pair n n (K + 1), ite_true] at hsum_val
  exact (by positivity : (1 / 2 : ℝ) ^ (K + 1) ≠ 0) hsum_val.symm

private lemma strictNonClosed_lim_fin (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i))
      atTop (𝓝 x) :=
  (lp.hasSum_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

private lemma strictNonClosed_tendsto_step {n : ℕ} (u : ℕ → strictNonClosedStep n)
    (l : strictNonClosedStep n)
    (hu : Tendsto (fun m ↦ ((u m : strictNonClosedAmbient) : lp (fun _ : ℕ ↦ ℝ) 2)) atTop
      (𝓝 ((l : strictNonClosedAmbient) : lp (fun _ : ℕ ↦ ℝ) 2))) :
    Tendsto u atTop (@nhds (strictNonClosedStep n) (strictNonClosedTop n) l) := by
  let _ := strictNonClosedTop n
  rw [nhds_induced, Filter.tendsto_comap_iff]
  exact hu

private lemma strictNonClosed_mono : Monotone strictNonClosedStep := fun _ _ hmn _ hx ↦
  Submodule.span_mono (Set.union_subset_union_right _
    (Set.image_mono fun _ hk ↦ lt_of_lt_of_le hk hmn)) hx

private lemma strictNonClosed_cov :
    ∀ x : strictNonClosedAmbient, ∃ n : ℕ, x ∈ strictNonClosedStep n := fun ⟨x, hx⟩ ↦ by
  change ∃ n : ℕ, x ∈ Submodule.span ℝ
    ((finitelySupportedLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∪
      disjointDyadicLp2 '' {m : ℕ | m < n})
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with hz | ⟨m, rfl⟩
    · exact ⟨0, Submodule.subset_span (Or.inl hz)⟩
    · exact ⟨m + 1, Submodule.subset_span (Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩)⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, hn₁⟩
    rcases ih₂ with ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, Submodule.add_mem _
      (Submodule.span_mono (Set.union_subset_union_right _
        (Set.image_mono fun _ hm ↦ lt_of_lt_of_le hm (le_max_left n₁ n₂))) hn₁)
      (Submodule.span_mono (Set.union_subset_union_right _
        (Set.image_mono fun _ hm ↦ lt_of_lt_of_le hm (le_max_right n₁ n₂))) hn₂)⟩
  | smul c _ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n, Submodule.smul_mem _ c hn⟩

private lemma strictNonClosed_inductiveTopology_eq_norm :
    strictInductiveTopology strictNonClosedStep strictNonClosedTop =
      (inferInstance : NormedAddCommGroup strictNonClosedAmbient).toUniformSpace.toTopologicalSpace
      := by
  let V := lp (fun _ : ℕ ↦ ℝ) 2
  let tInd := strictInductiveTopology strictNonClosedStep strictNonClosedTop
  let tNorm : TopologicalSpace strictNonClosedAmbient :=
    (inferInstance : NormedAddCommGroup strictNonClosedAmbient).toUniformSpace.toTopologicalSpace
  have hf_in_S : ∀ (n : ℕ) {f : V} (hf : f ∈ finitelySupportedLp2),
      (⟨f, Submodule.subset_span (Or.inl hf)⟩ : strictNonClosedAmbient) ∈
        strictNonClosedStep n := fun _ _ hf ↦ Submodule.subset_span (Or.inl hf)
  have h_le_all : ∀ q : Seminorm ℝ strictNonClosedAmbient,
      @Continuous strictNonClosedAmbient ℝ tInd _ q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : strictNonClosedAmbient, q x ≤ C * ‖(x : V)‖ := fun q hq_cont ↦ by
    have hq0_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : strictNonClosedStep 0,
        q (x : strictNonClosedAmbient) ≤ C * ‖((x : strictNonClosedAmbient) : V)‖ := by
      let q₀ : Seminorm ℝ (strictNonClosedStep 0) := q.comp (strictNonClosedStep 0).subtype
      have hcont_0 : @Continuous (strictNonClosedStep 0) ℝ (strictNonClosedTop 0) _ q₀ :=
        continuous_comp_top (tA := strictNonClosedTop 0) (tB := tInd) (tC := inferInstance) hq_cont
          (strictInductiveTopology_continuous_subtype strictNonClosedStep strictNonClosedTop 0)
      have hball : q₀.ball 0 1 ∈ @nhds (strictNonClosedStep 0) (strictNonClosedTop 0) 0 := by
        let _ := strictNonClosedTop 0
        exact q₀.ball_mem_nhds hcont_0 one_pos
      rw [strictNonClosedTop, nhds_induced, Filter.mem_comap] at hball
      rcases hball with ⟨W, hW, hW_sub⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hW
      refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
      by_cases hx0 : ((x : strictNonClosedAmbient) : V) = 0
      · have hx_eq : x = 0 := Subtype.ext (Subtype.ext hx0)
        simp [hx_eq]
      · have hnx_pos : 0 < ‖((x : strictNonClosedAmbient) : V)‖ := norm_pos_iff.mpr hx0
        let c : ℝ := (δ / 2) / ‖((x : strictNonClosedAmbient) : V)‖
        have hc_pos : 0 < c := by positivity
        have hmem : q₀ (c • x) < 1 := by
          rw [← Seminorm.mem_ball_zero]
          apply hW_sub
          apply hδ_sub
          rw [Metric.mem_ball, dist_eq_norm]
          change ‖c • ((x : strictNonClosedAmbient) : V) - 0‖ < δ
          rw [sub_zero, norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hnx_pos.ne']
          linarith
        have hsmul_q : q₀ (c • x) = c * q (x : strictNonClosedAmbient) := by
          change q (c • (x : strictNonClosedAmbient)) = c * q (x : strictNonClosedAmbient)
          rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
        rw [hsmul_q] at hmem
        calc q (x : strictNonClosedAmbient) = c⁻¹ * (c * q (x : strictNonClosedAmbient)) := by
              field_simp [hc_pos.ne']
          _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hmem.le (inv_nonneg.mpr hc_pos.le)
          _ = 2 / δ * ‖((x : strictNonClosedAmbient) : V)‖ := by
              simp only [c, mul_one, inv_div]; ring
    obtain ⟨C, hC0, hC_le⟩ := hq0_bdd
    refine ⟨C, hC0, fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := strictNonClosed_cov x
    let qₙ : Seminorm ℝ (strictNonClosedStep n) := q.comp (strictNonClosedStep n).subtype
    have hcont_n : @Continuous (strictNonClosedStep n) ℝ (strictNonClosedTop n) _ qₙ :=
      continuous_comp_top (tA := strictNonClosedTop n) (tB := tInd) (tC := inferInstance) hq_cont
        (strictInductiveTopology_continuous_subtype strictNonClosedStep strictNonClosedTop n)
    let u : ℕ → strictNonClosedStep n := fun m ↦
      ⟨⟨∑ i ∈ Finset.range m, lp.single 2 i ((x : V) i),
        Submodule.subset_span (Or.inl (range_single_mem_finitelySupportedLp2 (x : V) m))⟩,
        strictNonClosed_mono (Nat.zero_le n)
          (hf_in_S 0 (range_single_mem_finitelySupportedLp2 (x : V) m))⟩
    have hu_lim : Tendsto (fun m ↦ ((u m : strictNonClosedAmbient) : V)) atTop (𝓝 (x : V)) :=
      strictNonClosed_lim_fin (x : V)
    have hu_Sn : Tendsto u atTop (@nhds (strictNonClosedStep n) (strictNonClosedTop n) ⟨x, hn⟩) :=
      strictNonClosed_tendsto_step u ⟨x, hn⟩ hu_lim
    have hq_lim : Tendsto (fun m ↦ qₙ (u m)) atTop (𝓝 (qₙ ⟨x, hn⟩)) := by
      let _ := strictNonClosedTop n
      exact (hcont_n.tendsto ⟨x, hn⟩).comp hu_Sn
    exact le_of_tendsto_of_tendsto hq_lim
      (tendsto_const_nhds.mul (continuous_norm.tendsto _ |>.comp hu_lim))
      (Eventually.of_forall fun m ↦
        hC_le ⟨_, hf_in_S 0 (range_single_mem_finitelySupportedLp2 (x : V) m)⟩)
  refine le_antisymm ?_ ?_
  · rw [strictInductiveTopology_le_iff]
    intro n
    let _ := tNorm
    let _ := strictNonClosedTop n
    have hsub_ind : Topology.IsInducing (Subtype.val : strictNonClosedAmbient → V) :=
      isometry_subtype_coe.isUniformInducing.isInducing
    exact hsub_ind.continuous_iff.mpr (induced_continuous_dom _)
  · exact topology_le_norm_of_seminorm_bound
      (strictInductiveTopology_isTopologicalAddGroup strictNonClosedStep strictNonClosedTop)
      (strictInductiveTopology_continuousSMul_real strictNonClosedStep strictNonClosedTop)
      (strictInductiveTopology_locallyConvexSpace_real strictNonClosedStep strictNonClosedTop)
      h_le_all

/-- **Strict non-closed-steps / non-regular counterexample**: inside `lp (fun _ : ℕ ↦ ℝ) 2`,
let `E` be the subspace spanned by `finitelySupportedLp2` and `Set.range disjointDyadicLp2`, and
let `S n` be spanned by `finitelySupportedLp2` and `{disjointDyadicLp2 m | m < n}` with the
`ℓ²`-subspace topology. Then `(S, τ)` is a strictly increasing `IsStrictInductiveSystem`, yet
`¬ HasClosedSteps S τ`, every `S n` fails to be closed in `(E, strictInductiveTopology S τ)`, and
`¬ IsRegularInductiveLimit S τ`. -/
theorem strict_nonClosed_nonRegular_lp_two_counterexample :
    let V := lp (fun _ : ℕ ↦ ℝ) 2
    let E := Submodule.span ℝ ((finitelySupportedLp2 : Set V) ∪ Set.range disjointDyadicLp2)
    let S : ℕ → Submodule ℝ E := fun n ↦
      (Submodule.span ℝ ((finitelySupportedLp2 : Set V) ∪ disjointDyadicLp2 '' {m : ℕ | m < n})
        ).comap E.subtype
    let τ : ∀ n, TopologicalSpace (S n) := fun n ↦
      TopologicalSpace.induced (fun x : S n ↦ ((x : E) : V)) inferInstance
    IsStrictInductiveSystem S τ ∧ (∀ n : ℕ, S n < S (n + 1)) ∧ ¬ HasClosedSteps S τ ∧
      (∀ n : ℕ, ¬ @IsClosed E (strictInductiveTopology S τ) (S n : Set E)) ∧
      ¬ IsRegularInductiveLimit S τ := by
  change IsStrictInductiveSystem strictNonClosedStep strictNonClosedTop ∧
    (∀ n : ℕ, strictNonClosedStep n < strictNonClosedStep (n + 1)) ∧
    ¬ HasClosedSteps strictNonClosedStep strictNonClosedTop ∧
    (∀ n : ℕ, ¬ @IsClosed strictNonClosedAmbient
      (strictInductiveTopology strictNonClosedStep strictNonClosedTop)
      (strictNonClosedStep n : Set strictNonClosedAmbient)) ∧
    ¬ IsRegularInductiveLimit strictNonClosedStep strictNonClosedTop
  let V := lp (fun _ : ℕ ↦ ℝ) 2
  have hf_in_S : ∀ (n : ℕ) {f : V} (hf : f ∈ finitelySupportedLp2),
      (⟨f, Submodule.subset_span (Or.inl hf)⟩ : strictNonClosedAmbient) ∈
        strictNonClosedStep n := fun _ _ hf ↦ Submodule.subset_span (Or.inl hf)
  -- Step 1: Strict inductive system and strict monotonicity of steps.
  have hsys : IsStrictInductiveSystem strictNonClosedStep strictNonClosedTop :=
    ⟨strictNonClosed_mono, strictNonClosed_cov,
      fun n ↦ induced_isTopologicalAddGroup
        (strictNonClosedAmbient.subtype.comp (strictNonClosedStep n).subtype).toAddMonoidHom,
      fun n ↦ induced_continuousSMul
        (strictNonClosedAmbient.subtype.comp (strictNonClosedStep n).subtype),
      fun n ↦ induced_locallyConvexSpace
        (strictNonClosedAmbient.subtype.comp (strictNonClosedStep n).subtype),
      fun n h ↦ by
        let _ : TopologicalSpace (strictNonClosedStep n) := strictNonClosedTop n
        let _ : TopologicalSpace (strictNonClosedStep (n + 1)) := strictNonClosedTop (n + 1)
        let g : strictNonClosedStep (n + 1) → V := fun x ↦ ((x : strictNonClosedAmbient) : V)
        have hg : Topology.IsInducing g := ⟨rfl⟩
        have hgf : Topology.IsInducing (g ∘ Submodule.inclusion h) := ⟨rfl⟩
        exact hg.of_comp_iff.mp hgf⟩
  have hlt : ∀ n : ℕ, strictNonClosedStep n < strictNonClosedStep (n + 1) := fun n ↦
    lt_of_le_of_ne (strictNonClosed_mono (Nat.le_succ n)) fun h ↦
      strictNonClosed_hy_not_S n (h ▸ Submodule.subset_span (Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩))
  -- Step 2: Strict inductive topology coincides with the ℓ²-norm subspace topology.
  let tInd := strictInductiveTopology strictNonClosedStep strictNonClosedTop
  let tNorm : TopologicalSpace strictNonClosedAmbient :=
    (inferInstance : NormedAddCommGroup strictNonClosedAmbient).toUniformSpace.toTopologicalSpace
  have ht_eq : tInd = tNorm := strictNonClosed_inductiveTopology_eq_norm
  -- Step 3: Steps fail to be closed both in the ambient limit and between consecutive steps.
  have hnot_cl_ambient : ∀ n : ℕ, ¬ @IsClosed strictNonClosedAmbient tInd
      (strictNonClosedStep n : Set strictNonClosedAmbient) := fun n hcl ↦ by
    rw [ht_eq] at hcl
    let y₀ : strictNonClosedAmbient :=
      ⟨disjointDyadicLp2 n, Submodule.subset_span (Or.inr (mem_range_self n))⟩
    let u : ℕ → strictNonClosedAmbient := fun m ↦
      ⟨∑ i ∈ Finset.range m, lp.single 2 i ((y₀ : V) i),
        Submodule.subset_span (Or.inl (range_single_mem_finitelySupportedLp2 (y₀ : V) m))⟩
    have hu_lim : Tendsto u atTop (@nhds strictNonClosedAmbient tNorm y₀) :=
      isometry_subtype_coe.isUniformInducing.isInducing.tendsto_nhds_iff.mpr
        (strictNonClosed_lim_fin (y₀ : V))
    exact strictNonClosed_hy_not_S n (isClosed_mem_of_tendsto_top hcl hu_lim fun m ↦
      strictNonClosed_mono (Nat.zero_le n)
        (hf_in_S 0 (range_single_mem_finitelySupportedLp2 (y₀ : V) m)))
  have hnot_cl_steps : ¬ HasClosedSteps strictNonClosedStep strictNonClosedTop := fun hcl ↦ by
    have hcl0 := hcl.isClosed_mem 0
    let y₀ : strictNonClosedAmbient :=
      ⟨disjointDyadicLp2 0, Submodule.subset_span (Or.inr (mem_range_self 0))⟩
    have hy₀_1 : y₀ ∈ strictNonClosedStep 1 :=
      Submodule.subset_span (Or.inr ⟨0, Nat.zero_lt_one, rfl⟩)
    let u : ℕ → strictNonClosedStep 1 := fun m ↦
      ⟨⟨∑ i ∈ Finset.range m, lp.single 2 i ((y₀ : V) i),
        Submodule.subset_span (Or.inl (range_single_mem_finitelySupportedLp2 (y₀ : V) m))⟩,
        strictNonClosed_mono (Nat.zero_le 1)
          (hf_in_S 0 (range_single_mem_finitelySupportedLp2 (y₀ : V) m))⟩
    have hu_lim : Tendsto u atTop
        (@nhds (strictNonClosedStep 1) (strictNonClosedTop 1) ⟨y₀, hy₀_1⟩) :=
      strictNonClosed_tendsto_step u ⟨y₀, hy₀_1⟩ (strictNonClosed_lim_fin (y₀ : V))
    exact strictNonClosed_hy_not_S 0 (isClosed_mem_of_tendsto_top hcl0 hu_lim fun m ↦
      hf_in_S 0 (range_single_mem_finitelySupportedLp2 (y₀ : V) m))
  -- Step 4: The bounded set {disjointDyadicLp2 m | m ∈ ℕ} escapes every step, refuting regularity.
  have hnot_reg : ¬ IsRegularInductiveLimit strictNonClosedStep strictNonClosedTop := fun hreg ↦ by
    let B : Set strictNonClosedAmbient := Set.range fun m : ℕ ↦
      (⟨disjointDyadicLp2 m, Submodule.subset_span (Or.inr (mem_range_self m))⟩ :
        strictNonClosedAmbient)
    have hB_bdd : @IsVonNBounded ℝ strictNonClosedAmbient _ _ _ tInd B := by
      rw [ht_eq]
      exact (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨2, fun _ ⟨m, hm⟩ ↦
        hm ▸ norm_disjointDyadicLp2_le m⟩
    obtain ⟨N, hBN, _⟩ := (hreg B).mp hB_bdd
    exact strictNonClosed_hy_not_S N (hBN ⟨N, rfl⟩)
  exact ⟨hsys, hlt, hnot_cl_steps, hnot_cl_ambient, hnot_reg⟩

end SharpnessWitnesses

end PaperLib.LocallyConvex
