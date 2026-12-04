/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.ApproximationProperty
public import Mathlib.Analysis.LocallyConvex.Polar

import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.BanachDiskPermanence
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Nuclear Operators Between Locally Convex Spaces and Trace-Sum Invariance

This module develops Grothendieck's notion of nuclear linear operators between general locally
convex topological vector spaces over `[RCLike 𝕜]` via absolutely summable series against
equicontinuous dual sequences and `𝕜`-balanced Banach disks (`LocallyConvex.IsNuclearPresentation`,
`LocallyConvex.IsNuclearOperator`, `LocallyConvex.nuclearOperatorSubmodule`), together with the
ideal/permanence calculus, equivalence with `TauCeti.nuclearOperators` on Banach spaces, and
Grothendieck's trace-sum invariance theorem under the locally convex approximation property.

In particular, we establish:
1. Polar and von Neumann boundedness characterizations for equicontinuous families of continuous
   linear functionals (`equicontinuous_seq_iff_exists_mem_nhds_polar`,
   `exists_bound_of_equicontinuous_isVonNBounded`).
2. `IsNuclearPresentation`, `IsNuclearOperator`, and the `𝕜`-submodule `nuclearOperatorSubmodule`,
   containing all continuous finite-rank operators (`finiteRankCLM_le_nuclearOperatorSubmodule`)
   and forming a two-sided operator ideal under left/right composition and conjugation by
   continuous linear equivalences.
3. Coincidence with `TauCeti.nuclearOperators` when the domain is normed and the target is a
   Banach space (`isNuclearOperator_iff_mem_tauCeti_nuclearOperators`).
4. Absolute summability of nuclear trace sums (`IsNuclearPresentation.summable_norm_trace`,
   `IsNuclearPresentation.summable_trace`), null-sequence rescaling
   (`IsNuclearPresentation.exists_rescaled_tendsto_zero`), and vanishing/well-definedness of trace
   sums on spaces with `LocallyConvex.HasApproximationProperty`
   (`IsNuclearPresentation.tsum_trace_eq_zero_of_eq_zero`,
   `IsNuclearPresentation.tsum_trace_eq_of_eq`).

## Main declarations

- `LocallyConvex.equicontinuous_seq_iff_exists_mem_nhds_polar`,
  `LocallyConvex.exists_bound_of_equicontinuous_isVonNBounded`: polar and uniform boundedness
  characterizations for equicontinuous families in `StrongDual 𝕜 E`.
- `LocallyConvex.IsNuclearPresentation`, `LocallyConvex.isNuclearPresentation_def`,
  `LocallyConvex.IsNuclearOperator`, `LocallyConvex.isNuclearOperator_def`,
  `LocallyConvex.isNuclearOperator_iff`, `LocallyConvex.IsNuclearPresentation.isNuclearOperator`:
  Banach-disk nuclear presentations and nuclear operators between topological vector spaces.
- `LocallyConvex.IsNuclearPresentation.zero`, `LocallyConvex.isNuclearOperator_zero`,
  `LocallyConvex.IsNuclearPresentation.smul`, `LocallyConvex.IsNuclearOperator.smul`,
  `LocallyConvex.IsNuclearPresentation.neg`, `LocallyConvex.IsNuclearOperator.neg`,
  `LocallyConvex.IsNuclearPresentation.add`, `LocallyConvex.IsNuclearOperator.add`,
  `LocallyConvex.IsNuclearPresentation.sub`, `LocallyConvex.IsNuclearOperator.sub`,
  `LocallyConvex.IsNuclearPresentation.smulRight`, `LocallyConvex.isNuclearOperator_smulRight`,
  `LocallyConvex.IsNuclearPresentation.finset_sum`,
  `LocallyConvex.IsNuclearOperator.of_mem_finiteRankCLM`,
  `LocallyConvex.nuclearOperatorSubmodule`, `LocallyConvex.mem_nuclearOperatorSubmodule`,
  `LocallyConvex.finiteRankCLM_le_nuclearOperatorSubmodule`: algebraic closure and submodule
  structure of nuclear operators.
- `LocallyConvex.IsNuclearPresentation.comp_left`, `LocallyConvex.IsNuclearOperator.comp_left`,
  `LocallyConvex.IsNuclearPresentation.comp_right`, `LocallyConvex.IsNuclearOperator.comp_right`,
  `LocallyConvex.IsNuclearPresentation.conj`, `LocallyConvex.IsNuclearOperator.conj`:
  two-sided ideal and equivalence-conjugation permanence.
- `LocallyConvex.isNuclearOperator_iff_mem_tauCeti_nuclearOperators`: equivalence with
  `TauCeti.nuclearOperators` for normed domains and Banach codomains.
- `LocallyConvex.IsNuclearPresentation.summable_norm_trace`,
  `LocallyConvex.IsNuclearPresentation.summable_trace`,
  `LocallyConvex.IsNuclearPresentation.exists_rescaled_tendsto_zero`,
  `LocallyConvex.IsNuclearPresentation.tsum_trace_eq_zero_of_eq_zero`,
  `LocallyConvex.IsNuclearPresentation.tsum_trace_eq_of_eq`: trace-sum summability, null-sequence
  rescaling, and trace-sum invariance under `LocallyConvex.HasApproximationProperty`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped Pointwise Uniformity

namespace LocallyConvex

/-! ### Section 1: Equicontinuous families of continuous linear functionals -/

section EquicontinuousFamilies

/-- An indexed family `φ : ι → StrongDual 𝕜 E` of continuous linear functionals on a topological
vector space `E` over `[RCLike 𝕜]` is equicontinuous if and only if there exists a neighborhood
`U ∈ 𝓝 (0 : E)` whose polar contains every `φ i`. -/
theorem equicontinuous_seq_iff_exists_mem_nhds_polar {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {φ : ι → StrongDual 𝕜 E} :
    Equicontinuous (fun i (v : E) ↦ φ i v) ↔
      ∃ U ∈ 𝓝 (0 : E), ∀ i, φ i ∈ StrongDual.polar 𝕜 U := by
  have hrange :
      Equicontinuous (fun i (v : E) ↦ φ i v) ↔
        Equicontinuous (fun (ψ : Set.range φ) (v : E) ↦ (ψ : StrongDual 𝕜 E) v) := by
    constructor
    · intro h x₀ s hs
      filter_upwards [h x₀ s hs] with x hx ψ
      obtain ⟨i, hi⟩ := ψ.2
      simpa only [hi] using hx i
    · intro h x₀ s hs
      filter_upwards [h x₀ s hs] with x hx i
      exact hx ⟨φ i, Set.mem_range_self i⟩
  rw [hrange, StrongDual.equicontinuous_iff_exists_mem_nhds_polar]
  simp only [Set.range_subset_iff]

/-- Every equicontinuous family `φ : ι → StrongDual 𝕜 E` is uniformly bounded on every real
von Neumann bounded subset `S ⊆ E`. -/
theorem exists_bound_of_equicontinuous_isVonNBounded {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {φ : ι → StrongDual 𝕜 E} {S : Set E}
    (hφ : Equicontinuous fun i (v : E) ↦ φ i v) (hS : IsVonNBounded ℝ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ v ∈ S, ‖φ i v‖ ≤ C := by
  obtain ⟨U, hU, hφU⟩ := equicontinuous_seq_iff_exists_mem_nhds_polar.1 hφ
  obtain ⟨r, hr_pos, hr⟩ := (hS hU).exists_pos
  have hrS : S ⊆ r • U := hr r (by rw [Real.norm_of_nonneg hr_pos.le])
  refine ⟨r, hr_pos.le, fun i v hv ↦ ?_⟩
  obtain ⟨u, huU, rfl⟩ := hrS hv
  dsimp only
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hr_pos]
  exact mul_le_of_le_one_right hr_pos.le (hφU i u huU)

end EquicontinuousFamilies

/-! ### Section 2: Internal interleaving and Banach-disk helpers -/

section InternalHelpers

/-- Bijection `ℕ ⊕ ℕ ≃ ℕ` interleaving even and odd natural numbers. -/
private def interleaveEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv x := by
    cases x with
    | inl k => simp
    | inr k => simp [Nat.add_mod, Nat.mul_add_div]
  right_inv m := by
    dsimp only
    split_ifs with h
    · simp; omega
    · simp; omega

private lemma interleaveEquiv_symm_apply (m : ℕ) :
    interleaveEquiv.symm m = if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2) :=
  rfl

private lemma hasSum_interleave {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f g : ℕ → M} {a b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun m ↦ if m % 2 = 0 then f (m / 2) else g (m / 2)) (a + b) := by
  have heq : (fun m ↦ if m % 2 = 0 then f (m / 2) else g (m / 2)) =
      Sum.elim f g ∘ interleaveEquiv.symm := by
    ext m
    simp only [Function.comp_apply, interleaveEquiv_symm_apply]
    split_ifs <;> rfl
  rw [heq, interleaveEquiv.symm.hasSum_iff]
  exact HasSum.sum (f := Sum.elim f g) hf hg

private lemma summable_interleave {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f g : ℕ → M} (hf : Summable f) (hg : Summable g) :
    Summable (fun m ↦ if m % 2 = 0 then f (m / 2) else g (m / 2)) :=
  (hasSum_interleave hf.hasSum hg.hasSum).summable

private lemma equicontinuous_interleave {E 𝕜 : Type*} [TopologicalSpace E] [UniformSpace 𝕜]
    {f g : ℕ → E → 𝕜} (hf : Equicontinuous f) (hg : Equicontinuous g) :
    Equicontinuous (fun m v ↦ if m % 2 = 0 then f (m / 2) v else g (m / 2) v) := by
  intro x₀ s hs
  filter_upwards [hf x₀ s hs, hg x₀ s hs] with x hfx hgx m
  split_ifs
  · exact hfx (m / 2)
  · exact hgx (m / 2)

private lemma isBanachDisk_singleton_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] : IsBanachDisk ({(0 : F)} : Set F) := by
  have hbd : IsBoundedDisk ({(0 : F)} : Set F) :=
    { zero_mem := rfl
      balanced := balanced_iff_smul_mem.2 fun c _ _ hx ↦ by
        simp [Set.mem_singleton_iff.1 hx]
      convex := convex_singleton (0 : F)
      isVonNBounded := fun U hU ↦ Filter.Eventually.of_forall fun c _ hx ↦ by
        rw [Set.mem_singleton_iff.1 hx]
        exact ⟨0, mem_of_mem_nhds hU, smul_zero c⟩ }
  have hsub : Subsingleton (DiskSpan ({(0 : F)} : Set F)) := ⟨fun x y ↦ by
    apply DiskSpan.ext
    have hx : (x : F) ∈ (⊥ : Submodule ℝ F) := by
      simpa [Submodule.span_singleton_eq_bot] using x.coe_mem
    have hy : (y : F) ∈ (⊥ : Submodule ℝ F) := by
      simpa [Submodule.span_singleton_eq_bot] using y.coe_mem
    rw [(Submodule.mem_bot ℝ).1 hx, (Submodule.mem_bot ℝ).1 hy]⟩
  exact
    { toIsBoundedDisk := hbd
      completeSpace := by
        let _ : Subsingleton (DiskSpan ({(0 : F)} : Set F)) := hsub
        infer_instance }

private lemma balanced_singleton_zero {𝕜 F : Type*} [SeminormedRing 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] : Balanced 𝕜 ({(0 : F)} : Set F) :=
  balanced_iff_smul_mem.2 fun _ _ _ hx ↦ by simp [Set.mem_singleton_iff.1 hx]

end InternalHelpers

/-! ### Section 3: Nuclear presentations and nuclear operators -/

section Definitions

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [TopologicalSpace F]

/-- A **nuclear presentation** of a continuous linear map `A : E →L[𝕜] F` consists of an `ℓ¹`
scalar sequence `lam : ℕ → 𝕜`, an equicontinuous sequence of continuous linear functionals
`φ : ℕ → StrongDual 𝕜 E`, and a sequence `x : ℕ → F` contained in some `𝕜`-balanced Banach disk
`B ⊆ F` such that `A v = ∑' m, lam m • φ m v • x m` unconditionally in `F` for every `v : E`. -/
def IsNuclearPresentation (A : E →L[𝕜] F) (lam : ℕ → 𝕜)
    (φ : ℕ → StrongDual 𝕜 E) (x : ℕ → F) : Prop :=
  Summable (fun m ↦ ‖lam m‖) ∧
  Equicontinuous (fun m (v : E) ↦ φ m v) ∧
  (∃ B : Set F, IsBanachDisk B ∧ Balanced 𝕜 B ∧ ∀ m, x m ∈ B) ∧
  ∀ v : E, HasSum (fun m ↦ lam m • φ m v • x m) (A v)

/-- Definitional unfolding of `LocallyConvex.IsNuclearPresentation`. -/
theorem isNuclearPresentation_def (A : E →L[𝕜] F) (lam : ℕ → 𝕜)
    (φ : ℕ → StrongDual 𝕜 E) (x : ℕ → F) :
    IsNuclearPresentation A lam φ x =
      (Summable (fun m ↦ ‖lam m‖) ∧
        Equicontinuous (fun m (v : E) ↦ φ m v) ∧
        (∃ B : Set F, IsBanachDisk B ∧ Balanced 𝕜 B ∧ ∀ m, x m ∈ B) ∧
        ∀ v : E, HasSum (fun m ↦ lam m • φ m v • x m) (A v)) :=
  rfl

/-- A continuous linear map `A : E →L[𝕜] F` is a **nuclear operator**
(`LocallyConvex.IsNuclearOperator A`) if it admits a nuclear presentation. -/
def IsNuclearOperator (A : E →L[𝕜] F) : Prop :=
  ∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (x : ℕ → F),
    IsNuclearPresentation A lam φ x

/-- Definitional unfolding of `LocallyConvex.IsNuclearOperator`. -/
theorem isNuclearOperator_def (A : E →L[𝕜] F) :
    IsNuclearOperator A =
      (∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (x : ℕ → F),
        IsNuclearPresentation A lam φ x) :=
  rfl

/-- Characterization of `LocallyConvex.IsNuclearOperator`. -/
theorem isNuclearOperator_iff {A : E →L[𝕜] F} :
    IsNuclearOperator A ↔
      ∃ (lam : ℕ → 𝕜) (φ : ℕ → StrongDual 𝕜 E) (x : ℕ → F),
        IsNuclearPresentation A lam φ x :=
  Iff.rfl

/-- Any operator admitting a nuclear presentation is a nuclear operator. -/
theorem IsNuclearPresentation.isNuclearOperator {A : E →L[𝕜] F} {lam : ℕ → 𝕜}
    {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F} (h : IsNuclearPresentation A lam φ x) :
    IsNuclearOperator A :=
  ⟨lam, φ, x, h⟩

end Definitions

/-! ### Section 4: Algebraic closure, submodule structure, and two-sided ideal properties -/

section AlgebraAndIdeal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [TopologicalSpace F]

/-- The zero operator admits the trivial nuclear presentation `(0, 0, 0)`. -/
theorem IsNuclearPresentation.zero :
    IsNuclearPresentation (0 : E →L[𝕜] F) 0 0 0 :=
  ⟨by simp,
    fun _ _ hs ↦ Filter.Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hs,
    ⟨{(0 : F)}, isBanachDisk_singleton_zero, balanced_singleton_zero, fun _ ↦ rfl⟩,
    fun _ ↦ by simp⟩

/-- The zero operator is nuclear. -/
theorem isNuclearOperator_zero : IsNuclearOperator (0 : E →L[𝕜] F) :=
  IsNuclearPresentation.zero.isNuclearOperator

/-- Scaling the scalar sequence of a nuclear presentation yields a nuclear presentation of
`c • A`. -/
theorem IsNuclearPresentation.smul [ContinuousConstSMul 𝕜 F]
    {A : E →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) (c : 𝕜) :
    IsNuclearPresentation (c • A) (fun m ↦ c * lam m) φ x := by
  refine ⟨?_, h.2.1, h.2.2.1, fun v ↦ ?_⟩
  · simpa only [norm_mul] using h.1.mul_left ‖c‖
  · simpa only [FunLike.coe_smul, Pi.smul_apply, smul_smul, mul_assoc] using
      (h.2.2.2 v).const_smul c

/-- Scalar multiples of nuclear operators are nuclear. -/
theorem IsNuclearOperator.smul [ContinuousConstSMul 𝕜 F] {A : E →L[𝕜] F}
    (hA : IsNuclearOperator A) (c : 𝕜) : IsNuclearOperator (c • A) :=
  let ⟨_, _, _, h⟩ := hA
  (h.smul c).isNuclearOperator

/-- Negating the scalar sequence of a nuclear presentation yields a nuclear presentation of
`-A`. -/
theorem IsNuclearPresentation.neg [IsTopologicalAddGroup F]
    {A : E →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) :
    IsNuclearPresentation (-A) (fun m ↦ -lam m) φ x := by
  refine ⟨by simpa only [norm_neg] using h.1, h.2.1, h.2.2.1, fun v ↦ ?_⟩
  simpa only [FunLike.coe_neg, Pi.neg_apply, neg_smul] using (h.2.2.2 v).neg

/-- Negatives of nuclear operators are nuclear. -/
theorem IsNuclearOperator.neg [IsTopologicalAddGroup F] {A : E →L[𝕜] F}
    (hA : IsNuclearOperator A) : IsNuclearOperator (-A) :=
  let ⟨_, _, _, h⟩ := hA
  h.neg.isNuclearOperator

/-- Interleaving two nuclear presentations yields a nuclear presentation of `A₁ + A₂`. -/
theorem IsNuclearPresentation.add [ContinuousAdd F]
    {A₁ A₂ : E →L[𝕜] F} {lam₁ lam₂ : ℕ → 𝕜} {φ₁ φ₂ : ℕ → StrongDual 𝕜 E} {x₁ x₂ : ℕ → F}
    (h₁ : IsNuclearPresentation A₁ lam₁ φ₁ x₁) (h₂ : IsNuclearPresentation A₂ lam₂ φ₂ x₂) :
    IsNuclearPresentation (A₁ + A₂)
      (fun m ↦ if m % 2 = 0 then lam₁ (m / 2) else lam₂ (m / 2))
      (fun m ↦ if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
      (fun m ↦ if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2)) := by
  obtain ⟨B₁, hB₁, hBal₁, hx₁⟩ := h₁.2.2.1
  obtain ⟨B₂, hB₂, hBal₂, hx₂⟩ := h₂.2.2.1
  refine ⟨?_, ?_, ⟨B₁ + B₂, hB₁.add hB₂, hBal₁.add hBal₂, fun m ↦ ?_⟩, fun v ↦ ?_⟩
  · have hnorm :
        (fun m ↦ ‖if m % 2 = 0 then lam₁ (m / 2) else lam₂ (m / 2)‖) =
          fun m ↦ if m % 2 = 0 then ‖lam₁ (m / 2)‖ else ‖lam₂ (m / 2)‖ := by
      ext m; split_ifs <;> rfl
    rw [hnorm]
    exact summable_interleave h₁.1 h₂.1
  · have hφ :
        (fun m (v : E) ↦ (if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2)) v) =
          fun m v ↦ if m % 2 = 0 then φ₁ (m / 2) v else φ₂ (m / 2) v := by
      ext m v; split_ifs <;> rfl
    rw [hφ]
    exact equicontinuous_interleave h₁.2.1 h₂.2.1
  · dsimp only
    split_ifs
    · exact ⟨x₁ (m / 2), hx₁ (m / 2), 0, hB₂.zero_mem, add_zero _⟩
    · exact ⟨0, hB₁.zero_mem, x₂ (m / 2), hx₂ (m / 2), zero_add _⟩
  · have hterm :
        (fun m ↦
            (if m % 2 = 0 then lam₁ (m / 2) else lam₂ (m / 2)) •
              (if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2)) v •
                (if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2))) =
          fun m ↦
            if m % 2 = 0 then lam₁ (m / 2) • φ₁ (m / 2) v • x₁ (m / 2)
            else lam₂ (m / 2) • φ₂ (m / 2) v • x₂ (m / 2) := by
      ext m; split_ifs <;> rfl
    rw [hterm, FunLike.coe_add, Pi.add_apply]
    exact hasSum_interleave
      (f := fun k ↦ lam₁ k • φ₁ k v • x₁ k) (g := fun k ↦ lam₂ k • φ₂ k v • x₂ k)
      (h₁.2.2.2 v) (h₂.2.2.2 v)

/-- Sums of nuclear operators are nuclear. -/
theorem IsNuclearOperator.add [ContinuousAdd F] {A₁ A₂ : E →L[𝕜] F}
    (h₁ : IsNuclearOperator A₁) (h₂ : IsNuclearOperator A₂) : IsNuclearOperator (A₁ + A₂) :=
  let ⟨_, _, _, hp₁⟩ := h₁
  let ⟨_, _, _, hp₂⟩ := h₂
  (hp₁.add hp₂).isNuclearOperator

/-- Interleaving `h₁` with the negated presentation `h₂` yields a nuclear presentation of
`A₁ - A₂`. -/
theorem IsNuclearPresentation.sub [IsTopologicalAddGroup F]
    {A₁ A₂ : E →L[𝕜] F} {lam₁ lam₂ : ℕ → 𝕜} {φ₁ φ₂ : ℕ → StrongDual 𝕜 E} {x₁ x₂ : ℕ → F}
    (h₁ : IsNuclearPresentation A₁ lam₁ φ₁ x₁) (h₂ : IsNuclearPresentation A₂ lam₂ φ₂ x₂) :
    IsNuclearPresentation (A₁ - A₂)
      (fun m ↦ if m % 2 = 0 then lam₁ (m / 2) else -lam₂ (m / 2))
      (fun m ↦ if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
      (fun m ↦ if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2)) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Differences of nuclear operators are nuclear. -/
theorem IsNuclearOperator.sub [IsTopologicalAddGroup F] {A₁ A₂ : E →L[𝕜] F}
    (h₁ : IsNuclearOperator A₁) (h₂ : IsNuclearOperator A₂) : IsNuclearOperator (A₁ - A₂) :=
  let ⟨_, _, _, hp₁⟩ := h₁
  let ⟨_, _, _, hp₂⟩ := h₂
  (hp₁.sub hp₂).isNuclearOperator

/-- Every rank-one continuous linear operator `φ.smulRight y` admits a single-term nuclear
presentation. -/
theorem IsNuclearPresentation.smulRight [IsScalarTower ℝ 𝕜 F] [ContinuousAdd F]
    [ContinuousSMul 𝕜 F] (φ : StrongDual 𝕜 E) (y : F) :
    IsNuclearPresentation (φ.smulRight y)
      (fun m ↦ if m = 0 then (1 : 𝕜) else 0) (fun _ ↦ φ) (fun _ ↦ y) := by
  obtain ⟨B, hB, hBal, hyB⟩ :=
    exists_balanced_isBanachDisk_containing_fin (𝕜 := 𝕜) (fun _ : Fin 1 ↦ y)
  refine ⟨?_, ?_, ⟨B, hB, hBal, fun _ ↦ hyB 0⟩, fun v ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp [Finset.mem_singleton.not.1 hm]
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 (φ.continuous.tendsto x₀) ε hε] with x hx _
    rwa [dist_comm]
  · have hterm :
        (fun m : ℕ ↦ (if m = 0 then (1 : 𝕜) else 0) • φ v • y) =
          fun m : ℕ ↦ if m = 0 then φ v • y else 0 := by
      ext m; split_ifs <;> simp
    rw [hterm, ContinuousLinearMap.smulRight_apply]
    exact hasSum_ite_eq 0 (φ v • y)

/-- Every rank-one continuous linear operator is nuclear. -/
theorem isNuclearOperator_smulRight [IsScalarTower ℝ 𝕜 F] [ContinuousAdd F]
    [ContinuousSMul 𝕜 F] (φ : StrongDual 𝕜 E) (y : F) :
    IsNuclearOperator (φ.smulRight y) :=
  (IsNuclearPresentation.smulRight φ y).isNuclearOperator

/-- A finite sum of operators admitting nuclear presentations is a nuclear operator. -/
theorem IsNuclearPresentation.finset_sum {ι : Type*} [ContinuousAdd F]
    {s : Finset ι} {A : ι → E →L[𝕜] F}
    {lam : ι → ℕ → 𝕜} {φ : ι → ℕ → StrongDual 𝕜 E} {x : ι → ℕ → F}
    (h : ∀ i ∈ s, IsNuclearPresentation (A i) (lam i) (φ i) (x i)) :
    IsNuclearOperator (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isNuclearOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).isNuclearOperator.add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

variable (𝕜 E F) in
/-- The `𝕜`-submodule of nuclear continuous linear operators from `E` to `F`. -/
def nuclearOperatorSubmodule [ContinuousAdd F] [ContinuousConstSMul 𝕜 F] :
    Submodule 𝕜 (E →L[𝕜] F) where
  carrier := {A | IsNuclearOperator A}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isNuclearOperator_zero
  smul_mem' c _ h := h.smul c

/-- Membership in `nuclearOperatorSubmodule 𝕜 E F` is equivalent to `IsNuclearOperator`. -/
@[simp, grind =]
theorem mem_nuclearOperatorSubmodule [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]
    {A : E →L[𝕜] F} :
    A ∈ nuclearOperatorSubmodule 𝕜 E F ↔ IsNuclearOperator A :=
  Iff.rfl

/-- Every continuous finite-rank linear operator is nuclear. -/
theorem IsNuclearOperator.of_mem_finiteRankCLM [IsScalarTower ℝ 𝕜 F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {A : E →L[𝕜] F} (hA : A ∈ finiteRankCLM 𝕜 E F) :
    IsNuclearOperator A := by
  obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
  exact Submodule.sum_mem (nuclearOperatorSubmodule 𝕜 E F) fun i _ ↦
    isNuclearOperator_smulRight (φ i) (y i)

variable (𝕜 E F) in
/-- Continuous finite-rank operators form a submodule of the nuclear operators. -/
theorem finiteRankCLM_le_nuclearOperatorSubmodule [IsScalarTower ℝ 𝕜 F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] :
    finiteRankCLM 𝕜 E F ≤ nuclearOperatorSubmodule 𝕜 E F :=
  fun _ hA ↦ IsNuclearOperator.of_mem_finiteRankCLM hA

/-- Post-composition with a continuous linear map preserves nuclear presentations. -/
theorem IsNuclearPresentation.comp_left {G : Type*} [IsScalarTower ℝ 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G]
    {A : E →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) (S : F →L[𝕜] G) :
    IsNuclearPresentation (S.comp A) lam φ (fun m ↦ S (x m)) := by
  obtain ⟨B, hB, hBal, hxB⟩ := h.2.2.1
  refine ⟨h.1, h.2.1,
    ⟨S '' B, hB.image_of_continuousLinearMap_field S, hBal.image_continuousLinearMap S,
      fun m ↦ Set.mem_image_of_mem S (hxB m)⟩,
    fun v ↦ ?_⟩
  simpa only [map_smul, ContinuousLinearMap.comp_apply] using S.hasSum (h.2.2.2 v)

/-- Post-composition with a continuous linear map preserves nuclear operators. -/
theorem IsNuclearOperator.comp_left {G : Type*} [IsScalarTower ℝ 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G]
    {A : E →L[𝕜] F} (hA : IsNuclearOperator A) (S : F →L[𝕜] G) :
    IsNuclearOperator (S.comp A) :=
  let ⟨_, _, _, h⟩ := hA
  (h.comp_left S).isNuclearOperator

/-- Pre-composition with a continuous linear map preserves nuclear presentations. -/
theorem IsNuclearPresentation.comp_right {D : Type*}
    [AddCommGroup D] [Module 𝕜 D] [TopologicalSpace D]
    {A : E →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) (R : D →L[𝕜] E) :
    IsNuclearPresentation (A.comp R) lam (fun m ↦ (φ m).comp R) x := by
  refine ⟨h.1, fun d₀ s hs ↦ ?_, h.2.2.1, fun d ↦ h.2.2.2 (R d)⟩
  exact (R.continuous.tendsto d₀).eventually (h.2.1 (R d₀) s hs)

/-- Pre-composition with a continuous linear map preserves nuclear operators. -/
theorem IsNuclearOperator.comp_right {D : Type*}
    [AddCommGroup D] [Module 𝕜 D] [TopologicalSpace D]
    {A : E →L[𝕜] F} (hA : IsNuclearOperator A) (R : D →L[𝕜] E) :
    IsNuclearOperator (A.comp R) :=
  let ⟨_, _, _, h⟩ := hA
  (h.comp_right R).isNuclearOperator

/-- Conjugation by a continuous linear equivalence `T : E ≃L[𝕜] F` preserves nuclear
presentations. -/
theorem IsNuclearPresentation.conj [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    {A : F →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 F} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) (T : E ≃L[𝕜] F) :
    IsNuclearPresentation
      (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap))
      lam (fun m ↦ (φ m).comp T.toContinuousLinearMap) (fun m ↦ T.symm (x m)) :=
  (h.comp_right T.toContinuousLinearMap).comp_left T.symm.toContinuousLinearMap

/-- Conjugation by a continuous linear equivalence preserves nuclear operators. -/
theorem IsNuclearOperator.conj [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    {A : F →L[𝕜] F} (hA : IsNuclearOperator A) (T : E ≃L[𝕜] F) :
    IsNuclearOperator (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap)) :=
  let ⟨_, _, _, h⟩ := hA
  (h.conj T).isNuclearOperator

end AlgebraAndIdeal

/-! ### Section 5: Equivalence with `TauCeti.nuclearOperators` on Banach spaces -/

section BanachEquivalence

/-- For a normed space `E` and a Banach space `F` over `[RCLike 𝕜]`,
`LocallyConvex.IsNuclearOperator` coincides with membership in `TauCeti.nuclearOperators 𝕜 E F`. -/
theorem isNuclearOperator_iff_mem_tauCeti_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[𝕜] F} :
    IsNuclearOperator A ↔ A ∈ TauCeti.nuclearOperators 𝕜 E F := by
  constructor
  · rintro ⟨lam, φ, x, hlam, hφ, ⟨B, hB, -, hxB⟩, hsum⟩
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    obtain ⟨U, hU, hφU⟩ := equicontinuous_seq_iff_exists_mem_nhds_polar.1 hφ
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.1 hU
    have hr2_pos : 0 < r / 2 := half_pos hr_pos
    have hφ_bound : ∀ m, ‖φ m‖ ≤ (r / 2)⁻¹ := fun m ↦ by
      refine ContinuousLinearMap.opNorm_le_bound (φ m) (inv_nonneg.2 hr2_pos.le) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        let c : 𝕜 := ((r / 2 / ‖v‖ : ℝ) : 𝕜)
        have hc_pos : 0 < r / 2 / ‖v‖ := div_pos hr2_pos hv_pos
        have hcv_mem : c • v ∈ U := by
          refine hrU ?_
          rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
            abs_of_pos hc_pos, div_mul_cancel₀ _ hv_pos.ne']
          linarith
        have hle1 : ‖φ m (c • v)‖ ≤ 1 := hφU m (c • v) hcv_mem
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos] at hle1
        have hle2 : r / 2 * ‖φ m v‖ ≤ ‖v‖ := by
          rwa [div_mul_eq_mul_div, div_le_one hv_pos] at hle1
        rw [inv_mul_eq_div, le_div_iff₀' hr2_pos]
        exact hle2
    have hB_bdd : IsBounded B :=
      (NormedSpace.isVonNBounded_iff ℝ).1 hB.isBoundedDisk.isVonNBounded
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB_bdd
    refine ⟨fun m ↦ lam m • φ m, x, ?_, fun v ↦ ?_⟩
    · refine (hlam.mul_right ((r / 2)⁻¹ * max C 0)).of_nonneg_of_le (fun _ ↦ by positivity)
        fun m ↦ ?_
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hφ_bound m) ((hC (x m) (hxB m)).trans (le_max_left C 0))
          (norm_nonneg _) (inv_nonneg.2 hr2_pos.le))
        (norm_nonneg _)
    · refine (hsum v).congr_fun fun m ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  · intro hA
    obtain ⟨a, u, y, ha, hu, hy, hsum⟩ :=
      TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hA
    refine ⟨a, u, y, ha, ?_, ?_, hsum⟩
    · rw [equicontinuous_seq_iff_exists_mem_nhds_polar]
      refine ⟨Metric.closedBall (0 : E) 1, Metric.closedBall_mem_nhds 0 one_pos, fun m v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      calc ‖u m v‖ ≤ ‖u m‖ * ‖v‖ := (u m).le_opNorm v
        _ ≤ 1 * 1 := mul_le_mul (hu m) hv (norm_nonneg v) zero_le_one
        _ = 1 := one_mul 1
    · refine ⟨Metric.closedBall (0 : F) 1, IsBanachDisk.closedBall_unit,
        balanced_closedBall_zero, fun m ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy m

end BanachEquivalence

/-! ### Section 6: Trace-sum convergence, rescaling, and vanishing under AP -/

section TraceAndApproximation

/-- For any nuclear presentation of an endomorphism `A : E →L[𝕜] E`, the sequence
`m ↦ ‖lam m * φ m (x m)‖` is summable. -/
theorem IsNuclearPresentation.summable_norm_trace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {A : E →L[𝕜] E} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → E}
    (h : IsNuclearPresentation A lam φ x) :
    Summable fun m ↦ ‖lam m * φ m (x m)‖ := by
  obtain ⟨B, hB, -, hxB⟩ := h.2.2.1
  obtain ⟨C, -, hC⟩ :=
    exists_bound_of_equicontinuous_isVonNBounded h.2.1 hB.isBoundedDisk.isVonNBounded
  refine (h.1.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC m (x m) (hxB m)) (norm_nonneg _)

/-- For any nuclear presentation of an endomorphism `A : E →L[𝕜] E`, the trace series
`m ↦ lam m * φ m (x m)` is summable in `𝕜`. -/
theorem IsNuclearPresentation.summable_trace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {A : E →L[𝕜] E} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → E}
    (h : IsNuclearPresentation A lam φ x) :
    Summable fun m ↦ lam m * φ m (x m) :=
  h.summable_norm_trace.of_norm

/-- Every nuclear presentation `(lam, φ, x)` of `A : E →L[𝕜] F` can be rescaled to a nuclear
presentation `(lam', φ, x')` with the same functionals `φ`, termwise equal vectors
`lam' m • x' m = lam m • x m`, and `x' m → 0` in `F`. -/
theorem IsNuclearPresentation.exists_rescaled_tendsto_zero {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F]
    {A : E →L[𝕜] F} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → F}
    (h : IsNuclearPresentation A lam φ x) :
    ∃ (lam' : ℕ → 𝕜) (x' : ℕ → F),
      IsNuclearPresentation A lam' φ x' ∧
      Tendsto x' atTop (𝓝 0) ∧
      ∀ m, lam' m • x' m = lam m • x m := by
  obtain ⟨B, hB, hBal, hxB⟩ := h.2.2.1
  have : IsBoundedDisk B := hB.isBoundedDisk
  obtain ⟨c, hc1, hc_top, hclam⟩ := h.1.exists_tendsto_atTop_summable_mul
  have hc_pos : ∀ m, 0 < c m := fun m ↦ zero_lt_one.trans_le (hc1 m)
  let lam' : ℕ → 𝕜 := fun m ↦ (c m : 𝕜) * lam m
  let x' : ℕ → F := fun m ↦ (((c m)⁻¹ : ℝ) : 𝕜) • x m
  have hsmul : ∀ m, lam' m • x' m = lam m • x m := fun m ↦ by
    simp only [lam', x', smul_smul]
    congr 1
    calc
      (c m : 𝕜) * lam m * (((c m)⁻¹ : ℝ) : 𝕜)
        = ((c m * (c m)⁻¹ : ℝ) : 𝕜) * lam m := by
          push_cast
          ring
      _ = lam m := by
          rw [mul_inv_cancel₀ (hc_pos m).ne', RCLike.ofReal_one, one_mul]
  have hx'B : ∀ m, x' m ∈ B := fun m ↦ by
    refine hBal.smul_mem ?_ (hxB m)
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hc_pos m))]
    exact inv_le_one_of_one_le₀ (hc1 m)
  have hpres : IsNuclearPresentation A lam' φ x' := by
    refine ⟨?_, h.2.1, ⟨B, hB, hBal, hx'B⟩, fun v ↦ ?_⟩
    · refine hclam.congr fun m ↦ ?_
      simp only [lam', norm_mul, RCLike.norm_ofReal, abs_of_pos (hc_pos m)]
    · refine (h.2.2.2 v).congr_fun fun m ↦ ?_
      calc
        lam' m • φ m v • x' m = φ m v • (lam' m • x' m) := smul_comm _ _ _
        _ = φ m v • (lam m • x m) := by rw [hsmul m]
        _ = lam m • φ m v • x m := smul_comm _ _ _
  let u : ℕ → DiskSpan B := fun m ↦
    DiskSpan.fieldSmul hBal (((c m)⁻¹ : ℝ) : 𝕜) (DiskSpan.ofMem B (Submodule.subset_span (hxB m)))
  have hu_norm : ∀ m, ‖u m‖ ≤ (c m)⁻¹ := fun m ↦ by
    rw [DiskSpan.norm_fieldSmul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hc_pos m))]
    exact mul_le_of_le_one_right (inv_pos.2 (hc_pos m)).le (DiskSpan.norm_le_one_of_mem (hxB m))
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun m ↦ norm_nonneg (u m)) hu_norm (tendsto_inv_atTop_zero.comp hc_top)
  have hx'_tendsto : Tendsto x' atTop (𝓝 0) := by
    have hcomp := ((diskSpanInclusion B).continuous.tendsto' 0 0 (map_zero _)).comp hu_tendsto
    simpa only [Function.comp_def, diskSpanInclusion_apply, u, DiskSpan.coe_fieldSmul,
      DiskSpan.coe_ofMem] using hcomp
  exact ⟨lam', x', hpres, hx'_tendsto, hsmul⟩

/-- **Trace-sum vanishing under the Approximation Property**: on any topological vector space `E`
over `[RCLike 𝕜]` satisfying `LocallyConvex.HasApproximationProperty 𝕜 E`, every nuclear
presentation of the zero operator `0 : E →L[𝕜] E` has trace sum equal to `0`. -/
theorem IsNuclearPresentation.tsum_trace_eq_zero_of_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [HasApproximationProperty 𝕜 E]
    {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → E}
    (h : IsNuclearPresentation (0 : E →L[𝕜] E) lam φ x) :
    ∑' m, lam m * φ m (x m) = 0 := by
  obtain ⟨lam', x', h', hx'_zero, hsmul⟩ := h.exists_rescaled_tendsto_zero
  have htrace_eq : ∀ m, lam m * φ m (x m) = lam' m * φ m (x' m) := fun m ↦ by
    calc
      lam m * φ m (x m) = φ m (lam m • x m) := by rw [map_smul, smul_eq_mul]
      _ = φ m (lam' m • x' m) := by rw [hsmul m]
      _ = lam' m * φ m (x' m) := by rw [map_smul, smul_eq_mul]
  simp_rw [htrace_eq]
  obtain ⟨U, hU, hφU⟩ := equicontinuous_seq_iff_exists_mem_nhds_polar.1 h'.2.1
  let T : 𝕜 := ∑' m, lam' m * φ m (x' m)
  let S : ℝ := ∑' m, ‖lam' m‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hT_norm_le : ‖T‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := ε / (S + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hc_ne : ((δ : 𝕜)) ≠ 0 := RCLike.ofReal_eq_zero.not.mpr hδ_pos.ne'
    have hV : ((δ : 𝕜)) • U ∈ 𝓝 (0 : E) := (set_smul_mem_nhds_zero_iff hc_ne).2 hU
    have hK : IsPrecompactSet (insert (0 : E) (Set.range x')) :=
      isPrecompactSet_insert_range_of_tendsto hx'_zero
    obtain ⟨R, hR_fin, hRK⟩ :=
      hasApproximationProperty_iff.1 (inferInstance : HasApproximationProperty 𝕜 E) _ hK _ hV
    have hR_bound : ∀ m, ‖φ m (R (x' m) - x' m)‖ ≤ δ := fun m ↦ by
      obtain ⟨u, huU, hu_eq⟩ := hRK (x' m) (Set.mem_insert_of_mem _ (Set.mem_range_self m))
      rw [← hu_eq, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right hδ_pos.le (hφU m u huU)
    have hR_hasSum : HasSum (fun m ↦ lam' m * φ m (R (x' m))) 0 := by
      obtain ⟨n, ψ, w, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hR_fin
      have hterm :
          (fun m ↦ lam' m * φ m ((∑ j : Fin n, (ψ j).smulRight (w j)) (x' m))) =
            fun m ↦ ∑ j : Fin n, ψ j (lam' m • φ m (w j) • x' m) := by
        ext m
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hterm]
      have hzero : (0 : 𝕜) = ∑ _ : Fin n, (0 : 𝕜) := by simp
      rw [hzero]
      refine hasSum_sum fun j _ ↦ ?_
      simpa only [FunLike.coe_zero, Pi.zero_apply, map_zero] using
        (ψ j).hasSum (h'.2.2.2 (w j))
    have hsub : HasSum (fun m ↦ lam' m * φ m (R (x' m) - x' m)) (-T) := by
      have hdiff := hR_hasSum.sub h'.summable_trace.hasSum
      rw [zero_sub] at hdiff
      refine hdiff.congr_fun fun m ↦ ?_
      rw [map_sub, mul_sub]
    have hbound : ∀ m, ‖lam' m * φ m (R (x' m) - x' m)‖ ≤ ‖lam' m‖ * δ := fun m ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hR_bound m) (norm_nonneg _)
    have hle : ‖-T‖ ≤ S * δ :=
      hsub.norm_le_of_bounded (h'.1.hasSum.mul_right δ) hbound
    rw [norm_neg] at hle
    calc
      ‖T‖ ≤ S * (ε / (S + 1)) := hle
      _ ≤ (S + 1) * (ε / (S + 1)) := by
        gcongr
        linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact norm_eq_zero.1 (le_antisymm hT_norm_le (norm_nonneg T))

/-- **Presentation independence of the nuclear trace sum**: on any topological vector space `E`
over `[RCLike 𝕜]` satisfying `LocallyConvex.HasApproximationProperty 𝕜 E`, any two nuclear
presentations of the same endomorphism `A : E →L[𝕜] E` yield the same trace sum. -/
theorem IsNuclearPresentation.tsum_trace_eq_of_eq {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [HasApproximationProperty 𝕜 E]
    {A : E →L[𝕜] E} {lam₁ lam₂ : ℕ → 𝕜} {φ₁ φ₂ : ℕ → StrongDual 𝕜 E} {x₁ x₂ : ℕ → E}
    (h₁ : IsNuclearPresentation A lam₁ φ₁ x₁)
    (h₂ : IsNuclearPresentation A lam₂ φ₂ x₂) :
    ∑' m, lam₁ m * φ₁ m (x₁ m) = ∑' m, lam₂ m * φ₂ m (x₂ m) := by
  have hdiff :
      IsNuclearPresentation (0 : E →L[𝕜] E)
        (fun m ↦ if m % 2 = 0 then lam₁ (m / 2) else -lam₂ (m / 2))
        (fun m ↦ if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
        (fun m ↦ if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2)) := by
    simpa only [sub_self] using h₁.sub h₂
  have hzero := hdiff.tsum_trace_eq_zero_of_eq_zero
  have hsum :
      HasSum
        (fun m ↦
          (if m % 2 = 0 then lam₁ (m / 2) else -lam₂ (m / 2)) *
            (if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
              (if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2)))
        ((∑' m, lam₁ m * φ₁ m (x₁ m)) + -(∑' m, lam₂ m * φ₂ m (x₂ m))) := by
    have hterm :
        (fun m ↦
          (if m % 2 = 0 then lam₁ (m / 2) else -lam₂ (m / 2)) *
            (if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
              (if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2))) =
          fun m ↦
            if m % 2 = 0 then lam₁ (m / 2) * φ₁ (m / 2) (x₁ (m / 2))
            else -(lam₂ (m / 2) * φ₂ (m / 2) (x₂ (m / 2))) := by
      ext m
      split_ifs <;> simp
    rw [hterm]
    exact hasSum_interleave
      (f := fun k ↦ lam₁ k * φ₁ k (x₁ k)) (g := fun k ↦ -(lam₂ k * φ₂ k (x₂ k)))
      h₁.summable_trace.hasSum h₂.summable_trace.hasSum.neg
  have hsub : (∑' m, lam₁ m * φ₁ m (x₁ m)) - (∑' m, lam₂ m * φ₂ m (x₂ m)) = 0 := by
    rw [sub_eq_add_neg, ← hsum.tsum_eq, hzero]
  exact sub_eq_zero.1 hsub

end TraceAndApproximation

end LocallyConvex
