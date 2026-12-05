module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.RatLemmas

/-!
# Norming Subspaces, Plichko Spaces, Projectional Skeletons, and Retractional Skeletons

Foundational Banach-space and metric-space infrastructure for $r$-norming dual subspaces,
$r$-Plichko Banach spaces, Kubiś's projectional skeletons, Lipschitz retractional skeletons, the
Separable Complementation Property (SCP), the Lipschitz Separable Retractional Property (LSRP), and
a parametric Plichko back-and-forth engine for bounded separable projections.

## Main declarations

* `Submodule.IsNormingWith`, `Submodule.IsNormingWith.one_le_of_nontrivial`,
  `Submodule.IsNormingWith.mono_const`, `Submodule.IsNormingWith.mono_submodule`,
  `Submodule.isNormingWith_iff_forall_exists`, `Submodule.isNormingWith_iff_forall_exists_le`,
  `Submodule.isNormingWith_top`, `Submodule.IsNormingWith.topologicalClosure`.
* `NormedSpace.IsPlichkoWitness`, `NormedSpace.IsPlichkoWith`,
  `NormedSpace.IsPlichkoWitness.topologicalClosure`,
  `NormedSpace.IsPlichkoWith.one_le_of_nontrivial`,
  `NormedSpace.isPlichkoWith_one_of_separableSpace`.
* `NormedSpace.ProjectionalSkeleton`, `NormedSpace.ProjectionalSkeleton.IsBoundedBy`,
  `NormedSpace.ProjectionalSkeleton.IsCommutative`,
  `NormedSpace.ProjectionalSkeleton.sigma_complete_of_totallyOrdered`,
  `NormedSpace.ProjectionalSkeleton.exists_mem_range_of_isSeparable`.
* `Metric.LipschitzRetractionalSkeleton`, `Metric.LipschitzRetractionalSkeleton.IsBoundedBy`,
  `Metric.LipschitzRetractionalSkeleton.IsCommutative`,
  `Metric.LipschitzRetractionalSkeleton.sigma_complete_of_totallyOrdered`,
  `Metric.LipschitzRetractionalSkeleton.exists_mem_range_of_isSeparable`.
* `NormedSpace.HasSeparableComplementationWith`, `NormedSpace.HasSeparableComplementation`,
  `Metric.HasLipschitzSeparableRetractionWith`, `Metric.HasLipschitzSeparableRetraction`.
* `NormedSpace.exists_proj_of_plichko_closed_pair`,
  `NormedSpace.exists_plichko_closed_pair_of_finStep`,
  `NormedSpace.hasSeparableComplementationWith_of_isPlichkoWith`,
  `NormedSpace.isPlichkoWith_one_real`, `NormedSpace.projectionalSkeletonReal`,
  `Metric.lipschitzRetractionalSkeletonReal`,
  `NormedSpace.hasSeparableComplementationWith_one_real`.
-/

@[expose] public section

open Set

section OrderHelpers

private lemma exists_monotone_cofinal_in_chain {Γ : Type*} [PartialOrder Γ] {C : Set Γ}
    (hC_ne : C.Nonempty) (hC_cnt : C.Countable) (hC_chain : IsChain (· ≤ ·) C) :
    ∃ u : ℕ → Γ, Monotone u ∧ (∀ n, u n ∈ C) ∧ ∀ t ∈ C, ∃ n, t ≤ u n := by
  classical
  obtain ⟨e, he⟩ := hC_cnt.exists_eq_range hC_ne
  have heC : ∀ n, e n ∈ C := fun n ↦ he.symm ▸ mem_range_self n
  have hmax : ∀ a ∈ C, ∀ b ∈ C, ∃ c ∈ C, a ≤ c ∧ b ≤ c := fun a ha b hb ↦ by
    rcases eq_or_ne a b with rfl | hne
    · exact ⟨a, ha, le_rfl, le_rfl⟩
    · exact (hC_chain ha hb hne).elim (fun h ↦ ⟨b, hb, h, le_rfl⟩) fun h ↦ ⟨a, ha, le_rfl, h⟩
  let u : ℕ → {x // x ∈ C} := Nat.rec ⟨e 0, heC 0⟩ fun n prev ↦
    ⟨Classical.choose (hmax prev.1 prev.2 (e (n + 1)) (heC (n + 1))),
      (Classical.choose_spec (hmax prev.1 prev.2 (e (n + 1)) (heC (n + 1)))).1⟩
  have hu_step : ∀ n, (u n).1 ≤ (u (n + 1)).1 ∧ e (n + 1) ≤ (u (n + 1)).1 := fun n ↦
    (Classical.choose_spec (hmax (u n).1 (u n).2 (e (n + 1)) (heC (n + 1)))).2
  refine ⟨fun n ↦ (u n).1, monotone_nat_of_le_succ fun n ↦ (hu_step n).1, fun n ↦ (u n).2, ?_⟩
  rintro t ht; rw [he] at ht; rcases ht with ⟨_ | k, rfl⟩
  · exact ⟨0, le_rfl⟩
  · exact ⟨k + 1, (hu_step k).2⟩

private lemma exists_monotone_majorant {Γ : Type*} [PartialOrder Γ] (hdir : IsDirectedOrder Γ)
    (g : ℕ → Γ) : ∃ u : ℕ → Γ, Monotone u ∧ ∀ n, g n ≤ u n := by
  classical
  let _ : IsDirectedOrder Γ := hdir
  let u : ℕ → Γ := Nat.rec (g 0) fun n prev ↦ Classical.choose (exists_ge_ge prev (g (n + 1)))
  have hu_step : ∀ n, u n ≤ u (n + 1) ∧ g (n + 1) ≤ u (n + 1) := fun n ↦
    Classical.choose_spec (exists_ge_ge (u n) (g (n + 1)))
  refine ⟨u, monotone_nat_of_le_succ fun n ↦ (hu_step n).1, fun n ↦ ?_⟩
  cases n with | zero => exact le_rfl | succ k => exact (hu_step k).2

end OrderHelpers

/-! ### 1. $r$-Norming Subspaces -/

namespace Submodule
section Norming
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A submodule `N` of the continuous dual `StrongDual ℝ X` is *`r`-norming* if every `x : X`
satisfies `‖x‖ ≤ r * sup { |f x| | f ∈ N, ‖f‖ ≤ 1 }`. -/
def IsNormingWith (r : ℝ) (N : Submodule ℝ (StrongDual ℝ X)) : Prop :=
  ∀ x : X, ‖x‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|}

lemma isNormingWith_def (r : ℝ) (N : Submodule ℝ (StrongDual ℝ X)) :
    N.IsNormingWith r = ∀ x : X, ‖x‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} := rfl

@[grind =] lemma isNormingWith_iff {r : ℝ} {N : Submodule ℝ (StrongDual ℝ X)} :
    N.IsNormingWith r ↔ ∀ x : X, ‖x‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} := Iff.rfl

/-- The set of unit-ball dual evaluations `{|f x| | f ∈ N, ‖f‖ ≤ 1}` is nonempty. -/
lemma normingSet_nonempty (N : Submodule ℝ (StrongDual ℝ X)) (x : X) :
    {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|}.Nonempty := ⟨0, 0, N.zero_mem, by simp, by simp⟩

/-- The set `{|f x| | f ∈ N, ‖f‖ ≤ 1}` is bounded above by `‖x‖`. -/
lemma normingSet_bddAbove (N : Submodule ℝ (StrongDual ℝ X)) (x : X) :
    BddAbove {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} :=
  ⟨‖x‖, fun _ ⟨f, _, hf, h⟩ ↦ h ▸ (Real.norm_eq_abs _).symm.trans_le
    ((f.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg x)).trans_eq (one_mul _)))⟩

/-- The supremum of `{|f x| | f ∈ N, ‖f‖ ≤ 1}` is nonnegative. -/
lemma normingSup_nonneg (N : Submodule ℝ (StrongDual ℝ X)) (x : X) :
    0 ≤ sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} :=
  le_csSup (normingSet_bddAbove N x) ⟨0, N.zero_mem, by simp, by simp⟩

/-- The supremum of `{|f x| | f ∈ N, ‖f‖ ≤ 1}` is at most `‖x‖`. -/
lemma normingSup_le_norm (N : Submodule ℝ (StrongDual ℝ X)) (x : X) :
    sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} ≤ ‖x‖ :=
  csSup_le (normingSet_nonempty N x) fun _ ⟨f, _, hf, h⟩ ↦ h ▸ (Real.norm_eq_abs _).symm.trans_le
    ((f.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg x)).trans_eq (one_mul _)))

/-- Monotonicity of `Submodule.IsNormingWith` in the constant `r`. -/
theorem IsNormingWith.mono_const {r r' : ℝ} {N : Submodule ℝ (StrongDual ℝ X)}
    (hN : N.IsNormingWith r) (hrr' : r ≤ r') : N.IsNormingWith r' := fun x ↦
  (hN x).trans (mul_le_mul_of_nonneg_right hrr' (normingSup_nonneg N x))

/-- Monotonicity of `Submodule.IsNormingWith` in the dual submodule `N`. -/
theorem IsNormingWith.mono_submodule {r : ℝ} {N₁ N₂ : Submodule ℝ (StrongDual ℝ X)}
    (hN : N₁.IsNormingWith r) (hle : N₁ ≤ N₂) : N₂.IsNormingWith r := fun x ↦ by
  by_cases hr : 0 ≤ r
  · refine (hN x).trans (mul_le_mul_of_nonneg_left ?_ hr)
    exact csSup_le_csSup (normingSet_bddAbove N₂ x) (normingSet_nonempty N₁ x)
      fun _ ⟨f, hf, hfn, h⟩ ↦ ⟨f, hle hf, hfn, h⟩
  · have hx0 : ‖x‖ = 0 := le_antisymm ((hN x).trans
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (normingSup_nonneg N₁ x))) (norm_nonneg x)
    have hs0 : sSup {t : ℝ | ∃ f ∈ N₂, ‖f‖ ≤ 1 ∧ t = |f x|} = 0 :=
      le_antisymm ((normingSup_le_norm N₂ x).trans hx0.le) (normingSup_nonneg N₂ x)
    rw [hx0, hs0, mul_zero]

/-- Strict-approximation characterization of `r`-norming subspaces for `0 < r`. -/
theorem isNormingWith_iff_forall_exists {r : ℝ} (hr : 0 < r) {N : Submodule ℝ (StrongDual ℝ X)} :
    N.IsNormingWith r ↔ ∀ (x : X) (ε : ℝ), 0 < ε → ∃ f ∈ N, ‖f‖ ≤ 1 ∧ ‖x‖ - ε < r * |f x| := by
  refine ⟨fun hN x ε hε ↦ ?_, fun h x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · have hlt : (‖x‖ - ε) / r < sSup {t : ℝ | ∃ f ∈ N, ‖f‖ ≤ 1 ∧ t = |f x|} := by
      rw [div_lt_iff₀ hr]; linarith [hN x]
    obtain ⟨t, ⟨f, hf, hfn, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (normingSet_nonempty N x) hlt
    exact ⟨f, hf, hfn, by rwa [div_lt_iff₀ hr, mul_comm] at ht⟩
  · obtain ⟨f, hf, hfn, hlt⟩ := h x ε hε
    linarith [mul_le_mul_of_nonneg_left
      (le_csSup (normingSet_bddAbove N x) ⟨f, hf, hfn, rfl⟩) hr.le]

/-- Rescaled strict-approximation characterization of `r`-norming subspaces for `0 < r`. -/
theorem isNormingWith_iff_forall_exists_le {r : ℝ} (hr : 0 < r)
    {N : Submodule ℝ (StrongDual ℝ X)} :
    N.IsNormingWith r ↔ ∀ (x : X) (ε : ℝ), 0 < ε → ∃ f ∈ N, ‖f‖ ≤ r ∧ ‖x‖ - ε < |f x| := by
  rw [isNormingWith_iff_forall_exists hr]
  refine ⟨fun h x ε hε ↦ ?_, fun h x ε hε ↦ ?_⟩
  · obtain ⟨f, hf, hfn, hlt⟩ := h x ε hε
    refine ⟨r • f, N.smul_mem r hf, ?_, by simpa [abs_mul, abs_of_pos hr] using hlt⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hfn hr.le).trans_eq (mul_one r)
  · obtain ⟨f, hf, hfn, hlt⟩ := h x ε hε
    refine ⟨r⁻¹ • f, N.smul_mem r⁻¹ hf, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left hfn (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
    · have hval : r * |(r⁻¹ • f) x| = |f x| := by
        simp [abs_mul, abs_of_pos (inv_pos.mpr hr), ← mul_assoc, mul_inv_cancel₀ hr.ne']
      linarith

/-- Passing to the norm closure of an `r`-norming subspace preserves the `r`-norming property. -/
theorem IsNormingWith.topologicalClosure {r : ℝ} {N : Submodule ℝ (StrongDual ℝ X)}
    (hN : N.IsNormingWith r) : N.topologicalClosure.IsNormingWith r :=
  hN.mono_submodule N.le_topologicalClosure

end Norming

section NormingNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Any `r`-norming subspace of the dual of a nontrivial real normed space satisfies `1 ≤ r`. -/
theorem IsNormingWith.one_le_of_nontrivial [Nontrivial X] {r : ℝ}
    {N : Submodule ℝ (StrongDual ℝ X)} (hN : N.IsNormingWith r) : 1 ≤ r := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := hN x; have hsup0 := normingSup_nonneg N x
  have hr_pos : 0 < r := by
    by_contra hr; linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hsup0]
  have h2 := mul_le_mul_of_nonneg_left (normingSup_le_norm N x) hr_pos.le
  exact le_of_mul_le_mul_right (by linarith : 1 * ‖x‖ ≤ r * ‖x‖) hxpos

/-- The whole dual space `⊤ : Submodule ℝ (StrongDual ℝ X)` is `1`-norming, by Hahn--Banach. -/
theorem isNormingWith_top : (⊤ : Submodule ℝ (StrongDual ℝ X)).IsNormingWith 1 := fun x ↦ by
  rw [one_mul]; obtain ⟨g, hgn, hgx⟩ := exists_dual_vector'' ℝ x
  exact le_csSup (normingSet_bddAbove ⊤ x)
    ⟨g, trivial, hgn, by simpa [abs_of_nonneg (norm_nonneg x)] using congrArg abs hgx.symm⟩

end NormingNormed
end Submodule

/-! ### 2. $r$-Plichko Spaces -/

namespace NormedSpace
section Plichko
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A pair `(Δ, N)` consisting of a linearly dense subset `Δ ⊆ X` and an `r`-norming dual
submodule `N ≤ StrongDual ℝ X` is an *`r`-Plichko witness* for `X` if every `f ∈ N` is countably
supported on `Δ`. -/
def IsPlichkoWitness (r : ℝ) (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)) : Prop :=
  (Submodule.span ℝ Δ).topologicalClosure = ⊤ ∧
    N.IsNormingWith r ∧ ∀ f ∈ N, {x ∈ Δ | f x ≠ 0}.Countable

lemma isPlichkoWitness_def (r : ℝ) (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)) :
    IsPlichkoWitness r Δ N = ((Submodule.span ℝ Δ).topologicalClosure = ⊤ ∧
      N.IsNormingWith r ∧ ∀ f ∈ N, {x ∈ Δ | f x ≠ 0}.Countable) := rfl

@[grind =] lemma isPlichkoWitness_iff {r : ℝ} {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} :
    IsPlichkoWitness r Δ N ↔ (Submodule.span ℝ Δ).topologicalClosure = ⊤ ∧
      N.IsNormingWith r ∧ ∀ f ∈ N, {x ∈ Δ | f x ≠ 0}.Countable := Iff.rfl

end Plichko

/-- A real seminormed space `X` is *`r`-Plichko* if it admits an `r`-Plichko witness `(Δ, N)`. -/
def IsPlichkoWith (r : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)), IsPlichkoWitness r Δ N

lemma isPlichkoWith_def (r : ℝ) (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    IsPlichkoWith r X =
      ∃ (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)), IsPlichkoWitness r Δ N := rfl

section Plichko
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

@[grind =] lemma isPlichkoWith_iff {r : ℝ} : IsPlichkoWith r X ↔
    ∃ (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)), IsPlichkoWitness r Δ N := Iff.rfl

/-- Monotonicity of `NormedSpace.IsPlichkoWitness` in the constant `r`. -/
theorem IsPlichkoWitness.mono_const {r r' : ℝ} {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)}
    (hW : IsPlichkoWitness r Δ N) (hrr' : r ≤ r') : IsPlichkoWitness r' Δ N :=
  ⟨hW.1, hW.2.1.mono_const hrr', hW.2.2⟩

/-- Monotonicity of `NormedSpace.IsPlichkoWith` in the constant `r`. -/
theorem IsPlichkoWith.mono_const {r r' : ℝ} (hX : IsPlichkoWith r X) (hrr' : r ≤ r') :
    IsPlichkoWith r' X :=
  let ⟨Δ, N, hW⟩ := hX; ⟨Δ, N, hW.mono_const hrr'⟩

/-- The norm closure of the dual submodule `N` in an `r`-Plichko witness `(Δ, N)` remains an
`r`-Plichko witness for `X`. -/
theorem IsPlichkoWitness.topologicalClosure {r : ℝ} {Δ : Set X}
    {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) :
    IsPlichkoWitness r Δ N.topologicalClosure := by
  refine ⟨hW.1, hW.2.1.topologicalClosure, fun f hf ↦ ?_⟩
  have hseq : ∀ n : ℕ, ∃ g ∈ N, ‖f - g‖ < (1 : ℝ) / (n + 1 : ℕ) := fun n ↦ by
    obtain ⟨g, hgN, hdist⟩ := Metric.mem_closure_iff.mp hf ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
    exact ⟨g, hgN, by simpa [dist_eq_norm] using hdist⟩
  choose g hgN hgn using hseq
  refine (countable_iUnion fun n ↦ hW.2.2 (g n) (hgN n)).mono fun x ⟨hxΔ, hfx⟩ ↦ ?_
  have hpos : 0 < |f x| := abs_pos.mpr hfx
  by_cases hx0 : ‖x‖ = 0
  · exfalso
    linarith [(Real.norm_eq_abs _).symm.trans_le ((f.le_opNorm x).trans_eq (by rw [hx0, mul_zero]))]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hxpos)
    refine mem_iUnion.mpr ⟨n, hxΔ, fun hgnx ↦ ?_⟩
    have hle : |f x| ≤ ‖f - g n‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs, hgnx] using (f - g n).le_opNorm x
    have hn' : (1 : ℝ) / (n + 1 : ℕ) < |f x| / ‖x‖ := by simpa using hn
    linarith [(mul_lt_mul_of_pos_right (hgn n) hxpos).trans
      ((mul_lt_mul_of_pos_right hn' hxpos).trans_eq (div_mul_cancel₀ _ hxpos.ne'))]

end Plichko

section PlichkoNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every nontrivial `r`-Plichko real normed space satisfies `1 ≤ r`. -/
theorem IsPlichkoWith.one_le_of_nontrivial [Nontrivial X] {r : ℝ} (hX : IsPlichkoWith r X) :
    1 ≤ r := let ⟨_, _, hW⟩ := hX; hW.2.1.one_le_of_nontrivial

/-- Every separable real normed space is `1`-Plichko, witnessed by a countable dense subset `Δ` and
the full dual space `⊤`. -/
theorem isPlichkoWith_one_of_separableSpace [TopologicalSpace.SeparableSpace X] :
    IsPlichkoWith 1 X := by
  obtain ⟨Δ, hΔcnt, hΔdense⟩ := TopologicalSpace.exists_countable_dense X
  refine ⟨Δ, ⊤, ?_, Submodule.isNormingWith_top, fun _ _ ↦ hΔcnt.mono fun _ hx ↦ hx.1⟩
  ext x; simp only [Submodule.mem_top, iff_true]
  exact closure_mono Submodule.subset_span (hΔdense x)

end PlichkoNormed

/-! ### 3. Projectional Skeletons -/

/-- A *projectional skeleton* on a real normed space `X` indexed by an up-directed partial order `Γ`
(Kubiś): a monotone commuting-on-chains family of bounded linear projections with separable ranges
that is σ-complete along monotone sequences and covers `X`. -/
@[ext]
structure ProjectionalSkeleton (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Γ : Type*) [PartialOrder Γ] where
  /-- The family of bounded linear projections indexed by `Γ`. -/
  proj : Γ → (X →L[ℝ] X)
  /-- The index set `Γ` is upward directed. -/
  directed : IsDirectedOrder Γ
  /-- Each `proj s` is idempotent. -/
  idempotent : ∀ s, (proj s).comp (proj s) = proj s
  /-- Each `proj s` has separable range. -/
  separable_range : ∀ s, TopologicalSpace.IsSeparable (Set.range (proj s))
  /-- Compatibility `P_s ∘ P_t = P_s` for `s ≤ t`. -/
  comp_le_left : ∀ {s t}, s ≤ t → (proj s).comp (proj t) = proj s
  /-- Compatibility `P_t ∘ P_s = P_s` for `s ≤ t`. -/
  comp_le_right : ∀ {s t}, s ≤ t → (proj t).comp (proj s) = proj s
  /-- σ-completeness along monotone sequences in `Γ`. -/
  sigma_complete : ∀ u : ℕ → Γ, Monotone u →
    ∃ s : Γ, IsLUB (Set.range u) s ∧ Set.range (proj s) = closure (⋃ n, Set.range (proj (u n)))
  /-- The union of the ranges covers the whole space `X`. -/
  iUnion_range : (⋃ s : Γ, Set.range (proj s)) = Set.univ

namespace ProjectionalSkeleton
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Γ : Type*} [PartialOrder Γ]

/-- A projectional skeleton is *bounded by `r`* if `‖S.proj s‖ ≤ r` for all `s : Γ`. -/
def IsBoundedBy (S : ProjectionalSkeleton X Γ) (r : ℝ) : Prop := ∀ s : Γ, ‖S.proj s‖ ≤ r

lemma isBoundedBy_def (S : ProjectionalSkeleton X Γ) (r : ℝ) :
    S.IsBoundedBy r = ∀ s : Γ, ‖S.proj s‖ ≤ r := rfl

@[grind =] lemma isBoundedBy_iff {S : ProjectionalSkeleton X Γ} {r : ℝ} :
    S.IsBoundedBy r ↔ ∀ s : Γ, ‖S.proj s‖ ≤ r := Iff.rfl

/-- A projectional skeleton is *commutative* if all projections in the family pairwise commute. -/
def IsCommutative (S : ProjectionalSkeleton X Γ) : Prop :=
  ∀ s t : Γ, (S.proj s).comp (S.proj t) = (S.proj t).comp (S.proj s)

lemma isCommutative_def (S : ProjectionalSkeleton X Γ) :
    S.IsCommutative = ∀ s t : Γ, (S.proj s).comp (S.proj t) = (S.proj t).comp (S.proj s) := rfl

@[grind =] lemma isCommutative_iff {S : ProjectionalSkeleton X Γ} :
    S.IsCommutative ↔ ∀ s t : Γ, (S.proj s).comp (S.proj t) = (S.proj t).comp (S.proj s) := Iff.rfl

@[simp, grind =] lemma proj_proj (S : ProjectionalSkeleton X Γ) (s : Γ) (x : X) :
    S.proj s (S.proj s x) = S.proj s x := DFunLike.congr_fun (S.idempotent s) x

lemma proj_eq_self_of_mem_range (S : ProjectionalSkeleton X Γ) {s : Γ} {x : X}
    (hx : x ∈ Set.range (S.proj s)) : S.proj s x = x := by
  rcases hx with ⟨y, rfl⟩; exact S.proj_proj s y

/-- The ranges of a projectional skeleton are monotone in the index `s : Γ`. -/
theorem range_mono (S : ProjectionalSkeleton X Γ) {s t : Γ} (hst : s ≤ t) :
    Set.range (S.proj s) ⊆ Set.range (S.proj t) := by
  rintro _ ⟨x, rfl⟩; exact ⟨S.proj s x, DFunLike.congr_fun (S.comp_le_right hst) x⟩

/-- The range of every projection in a projectional skeleton is closed. -/
theorem isClosed_range (S : ProjectionalSkeleton X Γ) (s : Γ) :
    IsClosed (Set.range (S.proj s)) := by
  have heq : Set.range (S.proj s) = {x : X | S.proj s x = x} :=
    Set.ext fun x ↦ ⟨S.proj_eq_self_of_mem_range, fun hx ↦ ⟨x, hx⟩⟩
  exact heq ▸ isClosed_eq (S.proj s).continuous continuous_id

/-- σ-completeness along any nonempty countable chain in `Γ`. -/
theorem sigma_complete_of_totallyOrdered (S : ProjectionalSkeleton X Γ) {C : Set Γ}
    (hC_ne : C.Nonempty) (hC_cnt : C.Countable) (hC_chain : IsChain (· ≤ ·) C) :
    ∃ s : Γ, IsLUB C s ∧ Set.range (S.proj s) = closure (⋃ t ∈ C, Set.range (S.proj t)) := by
  obtain ⟨u, hu_mono, huC, hC_le⟩ := exists_monotone_cofinal_in_chain hC_ne hC_cnt hC_chain
  obtain ⟨s, hs_lub, hs_range⟩ := S.sigma_complete u hu_mono
  refine ⟨s, ⟨fun t ht ↦ ?_, fun b hb ↦ hs_lub.2 ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := hC_le t ht; exact hn.trans (hs_lub.1 (mem_range_self n))
  · rintro _ ⟨n, rfl⟩; exact hb (huC n)
  · rw [hs_range]; congr 1
    refine Subset.antisymm (iUnion_subset fun n ↦
      subset_biUnion_of_mem (u := fun t ↦ Set.range (S.proj t)) (huC n))
      (iUnion₂_subset fun t ht ↦ ?_)
    obtain ⟨n, hn⟩ := hC_le t ht
    exact (S.range_mono hn).trans (subset_iUnion (fun k ↦ Set.range (S.proj (u k))) n)

/-- Every countable subset of `X` is contained in the range of some projection `S.proj s`. -/
theorem exists_mem_range_of_countable (S : ProjectionalSkeleton X Γ) {A : Set X}
    (hA : A.Countable) : ∃ s : Γ, A ⊆ Set.range (S.proj s) := by
  classical
  have h0 : (0 : X) ∈ ⋃ s : Γ, Set.range (S.proj s) := by rw [S.iUnion_range]; trivial
  have hΓ_ne : Nonempty Γ := let ⟨s, _⟩ := mem_iUnion.mp h0; ⟨s⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨Classical.arbitrary Γ, empty_subset _⟩
  · obtain ⟨f, hf⟩ := hA.exists_eq_range hAne
    have hcov : ∀ n, f n ∈ ⋃ s : Γ, Set.range (S.proj s) := fun _ ↦ by rw [S.iUnion_range]; trivial
    choose g hg using fun n ↦ mem_iUnion.mp (hcov n)
    obtain ⟨u, hu_mono, hg_le⟩ := exists_monotone_majorant S.directed g
    obtain ⟨s, -, hs_range⟩ := S.sigma_complete u hu_mono
    refine ⟨s, ?_⟩; rw [hf, hs_range]; rintro _ ⟨n, rfl⟩
    exact subset_closure (mem_iUnion.mpr ⟨n, S.range_mono (hg_le n) (hg n)⟩)

/-- Every separable subset of `X` is contained in the range of some projection `S.proj s`. -/
theorem exists_mem_range_of_isSeparable (S : ProjectionalSkeleton X Γ) {A : Set X}
    (hA : TopologicalSpace.IsSeparable A) : ∃ s : Γ, A ⊆ Set.range (S.proj s) :=
  let ⟨_, hDcnt, hDsub⟩ := hA; let ⟨s, hs⟩ := S.exists_mem_range_of_countable hDcnt
  ⟨s, hDsub.trans ((S.isClosed_range s).closure_subset_iff.mpr hs)⟩

end ProjectionalSkeleton
end NormedSpace

/-! ### 4. Lipschitz Retractional Skeletons -/

namespace Metric

/-- A *Lipschitz retractional skeleton* on a pseudometric space `M` indexed by an up-directed
partial order `Γ`: a monotone commuting-on-chains family of Lipschitz retractions with separable
ranges that is σ-complete along monotone sequences and covers `M`. -/
@[ext]
structure LipschitzRetractionalSkeleton (M : Type*) [PseudoMetricSpace M]
    (Γ : Type*) [PartialOrder Γ] where
  /-- The family of Lipschitz retractions indexed by `Γ`. -/
  retract : Γ → (M → M)
  /-- The index set `Γ` is upward directed. -/
  directed : IsDirectedOrder Γ
  /-- Each `retract s` is globally Lipschitz. -/
  isLipschitz : ∀ s, Metric.IsLipschitz (retract s)
  /-- Each `retract s` is idempotent. -/
  idempotent : ∀ s, retract s ∘ retract s = retract s
  /-- Each `retract s` has separable range. -/
  separable_range : ∀ s, TopologicalSpace.IsSeparable (Set.range (retract s))
  /-- Compatibility `r_s ∘ r_t = r_s` for `s ≤ t`. -/
  comp_le_left : ∀ {s t}, s ≤ t → retract s ∘ retract t = retract s
  /-- Compatibility `r_t ∘ r_s = r_s` for `s ≤ t`. -/
  comp_le_right : ∀ {s t}, s ≤ t → retract t ∘ retract s = retract s
  /-- σ-completeness along monotone sequences in `Γ`. -/
  sigma_complete : ∀ u : ℕ → Γ, Monotone u →
    ∃ s : Γ, IsLUB (Set.range u) s ∧
      Set.range (retract s) = closure (⋃ n, Set.range (retract (u n)))
  /-- The union of the ranges covers the whole space `M`. -/
  iUnion_range : (⋃ s : Γ, Set.range (retract s)) = Set.univ

namespace LipschitzRetractionalSkeleton
section PseudoMetric
variable {M : Type*} [PseudoMetricSpace M] {Γ : Type*} [PartialOrder Γ]

/-- A Lipschitz retractional skeleton is *bounded by `r`* if `Metric.lipschitzSeminorm (S.retract s)
≤ r` for all `s : Γ`. -/
def IsBoundedBy (S : LipschitzRetractionalSkeleton M Γ) (r : ℝ) : Prop :=
  ∀ s : Γ, Metric.lipschitzSeminorm (S.retract s) ≤ r

lemma isBoundedBy_def (S : LipschitzRetractionalSkeleton M Γ) (r : ℝ) :
    S.IsBoundedBy r = ∀ s : Γ, Metric.lipschitzSeminorm (S.retract s) ≤ r := rfl

@[grind =] lemma isBoundedBy_iff {S : LipschitzRetractionalSkeleton M Γ} {r : ℝ} :
    S.IsBoundedBy r ↔ ∀ s : Γ, Metric.lipschitzSeminorm (S.retract s) ≤ r := Iff.rfl

/-- A Lipschitz retractional skeleton is *commutative* if all retractions pairwise commute. -/
def IsCommutative (S : LipschitzRetractionalSkeleton M Γ) : Prop :=
  ∀ s t : Γ, S.retract s ∘ S.retract t = S.retract t ∘ S.retract s

lemma isCommutative_def (S : LipschitzRetractionalSkeleton M Γ) :
    S.IsCommutative = ∀ s t : Γ, S.retract s ∘ S.retract t = S.retract t ∘ S.retract s := rfl

@[grind =] lemma isCommutative_iff {S : LipschitzRetractionalSkeleton M Γ} :
    S.IsCommutative ↔ ∀ s t : Γ, S.retract s ∘ S.retract t = S.retract t ∘ S.retract s := Iff.rfl

@[simp, grind =] lemma retract_retract (S : LipschitzRetractionalSkeleton M Γ) (s : Γ) (x : M) :
    S.retract s (S.retract s x) = S.retract s x := congrFun (S.idempotent s) x

lemma retract_eq_self_of_mem_range (S : LipschitzRetractionalSkeleton M Γ) {s : Γ} {x : M}
    (hx : x ∈ Set.range (S.retract s)) : S.retract s x = x := by
  rcases hx with ⟨y, rfl⟩; exact S.retract_retract s y

/-- The ranges of a Lipschitz retractional skeleton are monotone in the index `s : Γ`. -/
theorem range_mono (S : LipschitzRetractionalSkeleton M Γ) {s t : Γ} (hst : s ≤ t) :
    Set.range (S.retract s) ⊆ Set.range (S.retract t) := by
  rintro _ ⟨x, rfl⟩; exact ⟨S.retract s x, congrFun (S.comp_le_right hst) x⟩

/-- σ-completeness along any nonempty countable chain in `Γ`. -/
theorem sigma_complete_of_totallyOrdered (S : LipschitzRetractionalSkeleton M Γ) {C : Set Γ}
    (hC_ne : C.Nonempty) (hC_cnt : C.Countable) (hC_chain : IsChain (· ≤ ·) C) :
    ∃ s : Γ, IsLUB C s ∧ Set.range (S.retract s) = closure (⋃ t ∈ C, Set.range (S.retract t)) := by
  obtain ⟨u, hu_mono, huC, hC_le⟩ := exists_monotone_cofinal_in_chain hC_ne hC_cnt hC_chain
  obtain ⟨s, hs_lub, hs_range⟩ := S.sigma_complete u hu_mono
  refine ⟨s, ⟨fun t ht ↦ ?_, fun b hb ↦ hs_lub.2 ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := hC_le t ht; exact hn.trans (hs_lub.1 (mem_range_self n))
  · rintro _ ⟨n, rfl⟩; exact hb (huC n)
  · rw [hs_range]; congr 1
    refine Subset.antisymm (iUnion_subset fun n ↦
      subset_biUnion_of_mem (u := fun t ↦ Set.range (S.retract t)) (huC n))
      (iUnion₂_subset fun t ht ↦ ?_)
    obtain ⟨n, hn⟩ := hC_le t ht
    exact (S.range_mono hn).trans (subset_iUnion (fun k ↦ Set.range (S.retract (u k))) n)

/-- Every countable subset of `M` is contained in the range of some retraction `S.retract s`,
assuming `Γ` is nonempty. -/
theorem exists_mem_range_of_countable [Nonempty Γ] (S : LipschitzRetractionalSkeleton M Γ)
    {A : Set M} (hA : A.Countable) : ∃ s : Γ, A ⊆ Set.range (S.retract s) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨Classical.arbitrary Γ, empty_subset _⟩
  · obtain ⟨f, hf⟩ := hA.exists_eq_range hAne
    have hcov : ∀ n, f n ∈ ⋃ t : Γ, Set.range (S.retract t) := fun _ ↦ by
      rw [S.iUnion_range]; trivial
    choose g hg using fun n ↦ mem_iUnion.mp (hcov n)
    obtain ⟨u, hu_mono, hg_le⟩ := exists_monotone_majorant S.directed g
    obtain ⟨s, -, hs_range⟩ := S.sigma_complete u hu_mono
    refine ⟨s, ?_⟩; rw [hf, hs_range]; rintro _ ⟨n, rfl⟩
    exact subset_closure (mem_iUnion.mpr ⟨n, S.range_mono (hg_le n) (hg n)⟩)

end PseudoMetric

section Metric
variable {M : Type*} [MetricSpace M] {Γ : Type*} [PartialOrder Γ]

/-- On a metric space `M`, the range of every retraction in a Lipschitz retractional skeleton is
closed. -/
theorem isClosed_range (S : LipschitzRetractionalSkeleton M Γ) (s : Γ) :
    IsClosed (Set.range (S.retract s)) := by
  have heq : Set.range (S.retract s) = {x : M | S.retract s x = x} :=
    Set.ext fun x ↦ ⟨S.retract_eq_self_of_mem_range, fun hx ↦ ⟨x, hx⟩⟩
  exact heq ▸ isClosed_eq (S.isLipschitz s).continuous continuous_id

/-- On a metric space `M` with nonempty index set `Γ`, every separable subset of `M` is contained
in the range of some retraction `S.retract s`. -/
theorem exists_mem_range_of_isSeparable [Nonempty Γ] (S : LipschitzRetractionalSkeleton M Γ)
    {A : Set M} (hA : TopologicalSpace.IsSeparable A) : ∃ s : Γ, A ⊆ Set.range (S.retract s) :=
  let ⟨_, hDcnt, hDsub⟩ := hA; let ⟨s, hs⟩ := S.exists_mem_range_of_countable hDcnt
  ⟨s, hDsub.trans ((S.isClosed_range s).closure_subset_iff.mpr hs)⟩

end Metric
end LipschitzRetractionalSkeleton
end Metric

/-! ### 5. Separable Complementation and Lipschitz Separable Retraction Properties -/

namespace NormedSpace

/-- A real normed space `X` has the *`r`-Separable Complementation Property* (`r`-SCP) if every
separable subspace `Y₀ ≤ X` is contained in the range of a bounded linear projection `P : X →L[ℝ] X`
with `‖P‖ ≤ r` and separable range. -/
def HasSeparableComplementationWith (r : ℝ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : Prop :=
  ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
    ∃ P : X →L[ℝ] X, P.comp P = P ∧ ‖P‖ ≤ r ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
      (Y₀ : Set X) ⊆ Set.range P

lemma hasSeparableComplementationWith_def (r : ℝ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : HasSeparableComplementationWith r X =
      ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
        ∃ P : X →L[ℝ] X, P.comp P = P ∧ ‖P‖ ≤ r ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
          (Y₀ : Set X) ⊆ Set.range P := rfl

/-- A real normed space `X` has the *Separable Complementation Property* (SCP) if every separable
subspace `Y₀ ≤ X` is contained in the range of a bounded linear projection with separable range. -/
def HasSeparableComplementation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
    ∃ P : X →L[ℝ] X, P.comp P = P ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
      (Y₀ : Set X) ⊆ Set.range P

lemma hasSeparableComplementation_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasSeparableComplementation X =
      ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
        ∃ P : X →L[ℝ] X, P.comp P = P ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
          (Y₀ : Set X) ⊆ Set.range P := rfl

section SCP
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[grind =] lemma hasSeparableComplementationWith_iff {r : ℝ} :
    HasSeparableComplementationWith r X ↔
      ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
        ∃ P : X →L[ℝ] X, P.comp P = P ∧ ‖P‖ ≤ r ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
          (Y₀ : Set X) ⊆ Set.range P := Iff.rfl

@[grind =] lemma hasSeparableComplementation_iff :
    HasSeparableComplementation X ↔
      ∀ Y₀ : Submodule ℝ X, TopologicalSpace.IsSeparable (Y₀ : Set X) →
        ∃ P : X →L[ℝ] X, P.comp P = P ∧ TopologicalSpace.IsSeparable (Set.range P) ∧
          (Y₀ : Set X) ⊆ Set.range P := Iff.rfl

/-- Monotonicity of `NormedSpace.HasSeparableComplementationWith` in the norm bound `r`. -/
theorem HasSeparableComplementationWith.mono_const {r r' : ℝ}
    (hX : HasSeparableComplementationWith r X) (hrr' : r ≤ r') :
    HasSeparableComplementationWith r' X := fun Y₀ hY₀ ↦
  let ⟨P, hP, hPn, hPsep, hPsub⟩ := hX Y₀ hY₀; ⟨P, hP, hPn.trans hrr', hPsep, hPsub⟩

/-- The `r`-Separable Complementation Property implies the Separable Complementation Property. -/
theorem HasSeparableComplementationWith.hasSeparableComplementation {r : ℝ}
    (hX : HasSeparableComplementationWith r X) : HasSeparableComplementation X := fun Y₀ hY₀ ↦ by
  obtain ⟨P, hP, -, hPsep, hPsub⟩ := hX Y₀ hY₀; exact ⟨P, hP, hPsep, hPsub⟩

/-- A real normed space admitting an `r`-bounded projectional skeleton has `r`-SCP. -/
theorem hasSeparableComplementationWith_of_projectionalSkeleton {Γ : Type*} [PartialOrder Γ]
    (S : ProjectionalSkeleton X Γ) {r : ℝ} (hS : S.IsBoundedBy r) :
    HasSeparableComplementationWith r X := fun _ hY₀ ↦
  let ⟨s, hs⟩ := S.exists_mem_range_of_isSeparable hY₀
  ⟨S.proj s, S.idempotent s, hS s, S.separable_range s, hs⟩

/-- A real normed space admitting a projectional skeleton has SCP. -/
theorem hasSeparableComplementation_of_projectionalSkeleton {Γ : Type*} [PartialOrder Γ]
    (S : ProjectionalSkeleton X Γ) : HasSeparableComplementation X := fun _ hY₀ ↦
  let ⟨s, hs⟩ := S.exists_mem_range_of_isSeparable hY₀
  ⟨S.proj s, S.idempotent s, S.separable_range s, hs⟩

end SCP
end NormedSpace

namespace Metric

/-- A pseudometric space `M` has the *`r`-Lipschitz Separable Retractional Property* (`r`-LSRP) if
every separable subset `S₀ ⊆ M` is contained in the range of a Lipschitz retraction `R : M → M`
with `Metric.lipschitzSeminorm R ≤ r` and separable range. -/
def HasLipschitzSeparableRetractionWith (r : ℝ) (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
    ∃ R : M → M, Metric.IsLipschitz R ∧ Metric.lipschitzSeminorm R ≤ r ∧ R ∘ R = R ∧
      TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R

lemma hasLipschitzSeparableRetractionWith_def (r : ℝ) (M : Type*) [PseudoMetricSpace M] :
    HasLipschitzSeparableRetractionWith r M = ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
      ∃ R : M → M, Metric.IsLipschitz R ∧ Metric.lipschitzSeminorm R ≤ r ∧ R ∘ R = R ∧
        TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R := rfl

/-- A pseudometric space `M` has the *Lipschitz Separable Retractional Property* (LSRP) if every
separable subset `S₀ ⊆ M` is contained in the range of a Lipschitz retraction with separable
range. -/
def HasLipschitzSeparableRetraction (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
    ∃ R : M → M, Metric.IsLipschitz R ∧ R ∘ R = R ∧
      TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R

lemma hasLipschitzSeparableRetraction_def (M : Type*) [PseudoMetricSpace M] :
    HasLipschitzSeparableRetraction M = ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
      ∃ R : M → M, Metric.IsLipschitz R ∧ R ∘ R = R ∧
        TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R := rfl

section LSRP
variable {M : Type*} [PseudoMetricSpace M]

@[grind =] lemma hasLipschitzSeparableRetractionWith_iff {r : ℝ} :
    HasLipschitzSeparableRetractionWith r M ↔ ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
      ∃ R : M → M, Metric.IsLipschitz R ∧ Metric.lipschitzSeminorm R ≤ r ∧ R ∘ R = R ∧
        TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R := Iff.rfl

@[grind =] lemma hasLipschitzSeparableRetraction_iff :
    HasLipschitzSeparableRetraction M ↔ ∀ S₀ : Set M, TopologicalSpace.IsSeparable S₀ →
      ∃ R : M → M, Metric.IsLipschitz R ∧ R ∘ R = R ∧
        TopologicalSpace.IsSeparable (Set.range R) ∧ S₀ ⊆ Set.range R := Iff.rfl

/-- Monotonicity of `Metric.HasLipschitzSeparableRetractionWith` in the constant `r`. -/
theorem HasLipschitzSeparableRetractionWith.mono_const {r r' : ℝ}
    (hM : HasLipschitzSeparableRetractionWith r M) (hrr' : r ≤ r') :
    HasLipschitzSeparableRetractionWith r' M := fun S₀ hS₀ ↦
  let ⟨R, hRlip, hRn, hRid, hRsep, hRsub⟩ := hM S₀ hS₀
  ⟨R, hRlip, hRn.trans hrr', hRid, hRsep, hRsub⟩

/-- The `r`-LSRP implies the Lipschitz Separable Retractional Property. -/
theorem HasLipschitzSeparableRetractionWith.hasLipschitzSeparableRetraction {r : ℝ}
    (hM : HasLipschitzSeparableRetractionWith r M) : HasLipschitzSeparableRetraction M :=
  fun S₀ hS₀ ↦ by
    obtain ⟨R, hRlip, -, hRid, hRsep, hRsub⟩ := hM S₀ hS₀; exact ⟨R, hRlip, hRid, hRsep, hRsub⟩

/-- A metric space admitting an `r`-bounded Lipschitz retractional skeleton with nonempty index
set has `r`-LSRP. -/
theorem hasLipschitzSeparableRetractionWith_of_skeleton {M' : Type*} [MetricSpace M']
    {Γ : Type*} [PartialOrder Γ] [Nonempty Γ] (S : LipschitzRetractionalSkeleton M' Γ)
    {r : ℝ} (hS : S.IsBoundedBy r) : HasLipschitzSeparableRetractionWith r M' := fun _ hS₀ ↦
  let ⟨s, hs⟩ := S.exists_mem_range_of_isSeparable hS₀
  ⟨S.retract s, S.isLipschitz s, hS s, S.idempotent s, S.separable_range s, hs⟩

/-- A metric space admitting a Lipschitz retractional skeleton with nonempty index set has LSRP. -/
theorem hasLipschitzSeparableRetraction_of_skeleton {M' : Type*} [MetricSpace M']
    {Γ : Type*} [PartialOrder Γ] [Nonempty Γ] (S : LipschitzRetractionalSkeleton M' Γ) :
    HasLipschitzSeparableRetraction M' := fun _ hS₀ ↦
  let ⟨s, hs⟩ := S.exists_mem_range_of_isSeparable hS₀
  ⟨S.retract s, S.isLipschitz s, S.idempotent s, S.separable_range s, hs⟩

end LSRP
end Metric

/-! ### 6. Plichko Back-and-Forth Projection Engine -/

namespace NormedSpace
section PlichkoEngine
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def evalRatComb {A : Set X} (c : A →₀ ℚ) : X :=
  c.sum fun a q ↦ (q : ℝ) • (a : X)

private lemma evalRatComb_add {A : Set X} (c₁ c₂ : A →₀ ℚ) :
    evalRatComb (c₁ + c₂) = evalRatComb c₁ + evalRatComb c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])

private lemma evalRatComb_zero {A : Set X} : evalRatComb (0 : A →₀ ℚ) = 0 := by simp [evalRatComb]

private lemma evalRatComb_single {A : Set X} (a : A) (q : ℚ) :
    evalRatComb (Finsupp.single a q) = (q : ℝ) • (a : X) := by simp [evalRatComb]

private lemma evalRatComb_finset_sum {ι : Type*} {A : Set X} (s : Finset ι) (f : ι → A →₀ ℚ) :
    evalRatComb (∑ i ∈ s, f i) = ∑ i ∈ s, evalRatComb (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRatComb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, evalRatComb_add, ih, Finset.sum_insert ha]

private lemma abs_apply_le_norm {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1) (x : X) : |f x| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le
    ((f.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg x)).trans_eq (one_mul _)))

private lemma exists_rat_span_approx_of_mem_closure {A : Set X} {y : X}
    (hy : y ∈ (Submodule.span ℝ A).topologicalClosure) (ε : ℝ) (hε : 0 < ε) :
    ∃ (c : A →₀ ℚ), ‖y - evalRatComb c‖ < ε := by
  classical
  obtain ⟨z, hz_span, hz_dist⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hz_span
  have happrox : ∀ i : Fin n, ∃ q : ℚ, |f i - (q : ℝ)| * ‖(g i : X)‖ < ε / (2 * (n + 1 : ℕ)) :=
    fun i ↦ by
      have hpos : 0 < ε / (2 * (n + 1 : ℕ)) := by positivity
      by_cases hgi : ‖(g i : X)‖ = 0
      · exact ⟨0, by simpa [hgi] using hpos⟩
      · have hnp : 0 < ‖(g i : X)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgi)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (f i) (div_pos hpos hnp))
        have habs : |f i - (q : ℝ)| < ε / (2 * (n + 1 : ℕ)) / ‖(g i : X)‖ :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ⟨q, (mul_lt_mul_of_pos_right habs hnp).trans_eq (div_mul_cancel₀ _ hnp.ne')⟩
  choose q hq using happrox
  refine ⟨∑ i : Fin n, Finsupp.single (g i) (q i), ?_⟩
  simp only [evalRatComb_finset_sum, evalRatComb_single]
  have hdiff : ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ < ε / 2 := by
    have hlt : (n : ℝ) < (n + 1 : ℕ) := by norm_cast; omega
    calc
      ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖
          = ‖∑ i : Fin n, (f i - (q i : ℝ)) • (g i : X)‖ := by
            rw [← Finset.sum_sub_distrib]
            exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm)
      _ ≤ ∑ i : Fin n, |f i - (q i : ℝ)| * ‖(g i : X)‖ := (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ _i : Fin n, (ε / (2 * (n + 1 : ℕ))) := Finset.sum_le_sum fun i _ ↦ (hq i).le
      _ = (n : ℝ) * (ε / (2 * (n + 1 : ℕ))) := by simp
      _ = ((n : ℝ) / (n + 1 : ℕ)) * (ε / 2) := by ring
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
            ((div_lt_one (by positivity)).mpr hlt) (half_pos hε)
      _ = ε / 2 := one_mul _
  have hdist' : ‖y - ∑ i : Fin n, f i • (g i : X)‖ < ε / 2 := by simpa [dist_eq_norm] using hz_dist
  have htri : ‖y - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ ≤ ‖y - ∑ i : Fin n, f i • (g i : X)‖ +
      ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - ∑ i : Fin n, f i • (g i : X))
      ((∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X))
  exact (htri.trans_lt (add_lt_add hdist' hdiff)).trans_eq (add_halves ε)

private lemma exists_countable_subset_closure_span {Δ A : Set X}
    (hΔ : (Submodule.span ℝ Δ).topologicalClosure = ⊤) (hA : A.Countable) :
    ∃ B₀ : Set X, B₀ ⊆ Δ ∧ B₀.Countable ∧ A ⊆ (Submodule.span ℝ B₀).topologicalClosure := by
  classical
  choose c hc using fun (a : A) (n : ℕ) ↦ exists_rat_span_approx_of_mem_closure (y := (a : X))
    (by rw [hΔ]; trivial) ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  let B₀ : Set X := ⋃ (a : A) (n : ℕ), (Subtype.val : Δ → X) '' (c a n).support
  have _ : Countable A := hA.to_subtype
  refine ⟨B₀, iUnion_subset fun _ ↦ iUnion_subset fun _ _ ⟨x, _, h⟩ ↦ h ▸ x.2,
    countable_iUnion fun a ↦ countable_iUnion fun n ↦
      ((c a n).support.finite_toSet.countable).image _, fun y hy ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨evalRatComb (c ⟨y, hy⟩ n), Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_iUnion.mpr ⟨⟨y, hy⟩, mem_iUnion.mpr ⟨n, ⟨x, hx, rfl⟩⟩⟩)), ?_⟩
  rw [dist_eq_norm]; exact (hc ⟨y, hy⟩ n).trans (by simpa using hn)

/-- If `(Δ, N)` is an `r`-Plichko witness for a real Banach space `X` (`0 < r`), and `(B, C)` is a
closed back-and-forth pair (`B ⊆ Δ` countable, `C ⊆ N`, every `f ∈ C` vanishes on `Δ \ B`, and `C`
is `r`-norming on `(Submodule.span ℝ B).topologicalClosure`), then there exists a bounded linear
projection `P : X →L[ℝ] X` of norm at most `r` onto the separable closed subspace
`(Submodule.span ℝ B).topologicalClosure` that fixes `B` and annihilates `Δ \ B`. -/
theorem exists_proj_of_plichko_closed_pair [CompleteSpace X] {r : ℝ} {Δ : Set X}
    {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) (hr : 0 < r)
    {B : Set X} (hB_sub : B ⊆ Δ) (hB_cnt : B.Countable)
    {C : Set (StrongDual ℝ X)} (hC_supp : ∀ f ∈ C, ∀ x ∈ Δ \ B, f x = 0)
    (hC_norm : ∀ v ∈ (Submodule.span ℝ B).topologicalClosure,
      ‖v‖ ≤ r * sSup {t : ℝ | ∃ f ∈ C, ‖f‖ ≤ 1 ∧ t = |f v|}) :
    ∃ P : X →L[ℝ] X, P.comp P = P ∧ ‖P‖ ≤ r ∧
      Set.range P = ((Submodule.span ℝ B).topologicalClosure : Set X) ∧
      TopologicalSpace.IsSeparable (Set.range P) ∧
      (∀ x ∈ B, P x = x) ∧ (∀ x ∈ Δ \ B, P x = 0) := by
  classical
  let Y : Submodule ℝ X := (Submodule.span ℝ B).topologicalClosure
  let e : (Δ →₀ ℝ) →ₗ[ℝ] X := Finsupp.linearCombination ℝ (Subtype.val : Δ → X)
  let q : (Δ →₀ ℝ) →ₗ[ℝ] X :=
    Finsupp.linearCombination ℝ fun x : Δ ↦ if (x : X) ∈ B then (x : X) else 0
  have hdense : DenseRange e := fun x ↦ by
    have hmem : x ∈ closure (Submodule.span ℝ Δ : Set X) := by
      change x ∈ (Submodule.span ℝ Δ).topologicalClosure; rw [hW.1]; trivial
    have hrng := Finsupp.range_linearCombination ℝ (v := (Subtype.val : Δ → X))
    have hrange : Set.range e = (Submodule.span ℝ Δ : Set X) := by
      simpa [e, LinearMap.coe_range, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
        congrArg SetLike.coe hrng
    rwa [hrange]
  have hq_mem : ∀ z : Δ →₀ ℝ, q z ∈ Submodule.span ℝ B := fun z ↦ by
    rw [Finsupp.linearCombination_apply]; refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hx : (x : X) ∈ B
    · simp only [hx, ↓reduceIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    · simp [hx]
  have hfeq : ∀ f ∈ C, ∀ z : Δ →₀ ℝ, f (q z) = f (e z) := fun f hf z ↦ by
    simp only [q, e, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun x _ ↦ ?_
    by_cases hx : (x : X) ∈ B
    · simp [hx]
    · simp [hx, hC_supp f hf x.1 ⟨x.2, hx⟩]
  have hnorm : ∀ z : Δ →₀ ℝ, ‖q z‖ ≤ r * ‖e z‖ := fun z ↦ by
    refine (hC_norm (q z) (Submodule.le_topologicalClosure _ (hq_mem z))).trans
      (mul_le_mul_of_nonneg_left (Real.sSup_le ?_ (norm_nonneg _)) hr.le)
    rintro t ⟨f, hfC, hfn, rfl⟩; rw [hfeq f hfC z]; exact abs_apply_le_norm hfn (e z)
  let P : X →L[ℝ] X := q.extendOfNorm e
  have hPe : ∀ z : Δ →₀ ℝ, P (e z) = q z := LinearMap.extendOfNorm_eq hdense ⟨r, hnorm⟩
  have hPB : ∀ x ∈ B, P x = x := fun x hx ↦ by
    simpa [e, q, hx] using hPe (Finsupp.single ⟨x, hB_sub hx⟩ 1)
  have hPdiff : ∀ x ∈ Δ \ B, P x = 0 := fun x ⟨hxΔ, hxB⟩ ↦ by
    simpa [e, q, hxB] using hPe (Finsupp.single ⟨x, hxΔ⟩ 1)
  have hP_on_Y : ∀ v ∈ Y, P v = v :=
    (isClosed_eq P.continuous continuous_id).closure_subset_iff.mpr
      (Submodule.span_le (p := P.toLinearMap.eqLocus LinearMap.id) |>.mpr hPB)
  have hP_range_sub : Set.range P ⊆ (Y : Set X) := by
    rintro _ ⟨x, rfl⟩
    refine hdense.induction_on x
      ((Submodule.span ℝ B).isClosed_topologicalClosure.preimage P.continuous) fun z ↦ ?_
    rw [hPe z]; exact Submodule.le_topologicalClosure _ (hq_mem z)
  have hP_range : Set.range P = (Y : Set X) :=
    Subset.antisymm hP_range_sub fun v hv ↦ ⟨v, hP_on_Y v hv⟩
  refine ⟨P, ContinuousLinearMap.ext fun x ↦ hP_on_Y (P x) (hP_range_sub ⟨x, rfl⟩),
    LinearMap.opNorm_extendOfNorm_le hdense hr.le hnorm, hP_range, ?_, hPB, hPdiff⟩
  rw [hP_range]; exact (hB_cnt.isSeparable.span).closure

/-- Parametric finitary back-and-forth closure engine for `r`-Plichko spaces: given an `r`-Plichko
witness `(Δ, N)` (`0 < r`), a countable subset `B₀ ⊆ Δ`, and any finitary closure step `finStep`
mapping finite subsets of `Δ` to countable subsets of `Δ`, there exists a countable pair `(B, C)`
with `B₀ ⊆ B ⊆ Δ`, `B` closed under `finStep`, `C ⊆ N`, every `f ∈ C` supported inside `B`, and `C`
`r`-norming on `(Submodule.span ℝ B).topologicalClosure`. -/
theorem exists_plichko_closed_pair_of_finStep {r : ℝ} {Δ : Set X}
    {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) (hr : 0 < r)
    {B₀ : Set X} (hB₀_sub : B₀ ⊆ Δ) (hB₀_cnt : B₀.Countable) (finStep : Finset X → Set X)
    (hstep : ∀ F : Finset X, (↑F : Set X) ⊆ Δ → finStep F ⊆ Δ ∧ (finStep F).Countable) :
    ∃ (B : Set X) (C : Set (StrongDual ℝ X)), B₀ ⊆ B ∧ B ⊆ Δ ∧ B.Countable ∧
      (∀ F : Finset X, (↑F : Set X) ⊆ B → finStep F ⊆ B) ∧ C ⊆ N ∧ C.Countable ∧
      (∀ f ∈ C, ∀ x ∈ Δ \ B, f x = 0) ∧
      (∀ v ∈ (Submodule.span ℝ B).topologicalClosure,
        ‖v‖ ≤ r * sSup {t : ℝ | ∃ f ∈ C, ‖f‖ ≤ 1 ∧ t = |f v|}) := by
  classical
  choose normFunc hnormFunc_mem hnormFunc_norm hnormFunc_lt using fun (v : X) (k : ℕ) ↦
    (Submodule.isNormingWith_iff_forall_exists hr).mp hW.2.1 v ((1 : ℝ) / (k + 1 : ℕ))
      (by positivity)
  let qLin (S : Set X) : Set X := Set.range (evalRatComb : (S →₀ ℚ) → X)
  let Cstep (S : Set X) : Set (StrongDual ℝ X) := ⋃ (v : qLin S) (k : ℕ), {normFunc v.1 k}
  let Bstep (S : Set X) : Set X :=
    S ∪ (⋃ f ∈ Cstep S, {x ∈ Δ | f x ≠ 0}) ∪ ⋃ (F : Finset X) (_ : (↑F : Set X) ⊆ S), finStep F
  have hCstep_sub : ∀ S : Set X, Cstep S ⊆ N := fun S ↦
    iUnion_subset fun v ↦ iUnion_subset fun k _ h ↦ h ▸ hnormFunc_mem v.1 k
  have hCstep_cnt : ∀ {S : Set X}, S.Countable → (Cstep S).Countable := fun {S} hS ↦ by
    have _ : Countable S := hS.to_subtype
    have _ : Countable (qLin S) := (countable_range _).to_subtype
    exact countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _
  have hBstep_props : ∀ {S : Set X}, S ⊆ Δ → S.Countable → Bstep S ⊆ Δ ∧ (Bstep S).Countable :=
    fun {S} hS_sub hS_cnt ↦ by
      have hFset : {F : Finset X | (↑F : Set X) ⊆ S}.Countable := by
        have _ : Countable S := hS_cnt.to_subtype
        let mapF : Finset S → Finset X := fun G ↦ G.map ⟨Subtype.val, Subtype.val_injective⟩
        refine (countable_range mapF).mono ?_; intro F hF; refine ⟨F.subtype (· ∈ S), ?_⟩
        ext x; simp only [mapF, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨_, _⟩, hyF, h⟩ ↦ h ▸ hyF, fun hxF ↦ ⟨⟨x, hF hxF⟩, hxF, rfl⟩⟩
      exact ⟨union_subset (union_subset hS_sub (iUnion₂_subset fun _ _ _ hx ↦ hx.1))
          (iUnion₂_subset fun F hF ↦ (hstep F (hF.trans hS_sub)).1),
        (hS_cnt.union ((hCstep_cnt hS_cnt).biUnion fun f hf ↦ hW.2.2 f (hCstep_sub S hf))).union
          (hFset.biUnion fun F hF ↦ (hstep F (hF.trans hS_sub)).2)⟩
  let Bn : ℕ → Set X := Nat.rec B₀ fun _ S ↦ Bstep S
  have hBn_mono : Monotone Bn :=
    monotone_nat_of_le_succ fun _ ↦ subset_union_left.trans subset_union_left
  have hBn_props : ∀ n, Bn n ⊆ Δ ∧ (Bn n).Countable :=
    Nat.rec ⟨hB₀_sub, hB₀_cnt⟩ fun _ ih ↦ hBstep_props ih.1 ih.2
  let B : Set X := ⋃ n, Bn n
  let C : Set (StrongDual ℝ X) := ⋃ n, Cstep (Bn n)
  refine ⟨B, C, subset_iUnion Bn 0, iUnion_subset fun n ↦ (hBn_props n).1,
    countable_iUnion fun n ↦ (hBn_props n).2, ?_, iUnion_subset fun n ↦ hCstep_sub (Bn n),
    countable_iUnion fun n ↦ hCstep_cnt (hBn_props n).2, ?_, ?_⟩
  · intro F hF
    choose idx hidx using fun x (hx : x ∈ F) ↦ mem_iUnion.mp (hF hx)
    let m : ℕ := F.attach.sup fun x ↦ idx x.1 x.2
    have hFm : (↑F : Set X) ⊆ Bn m := fun x hx ↦
      hBn_mono (Finset.le_sup (f := fun y : {y // y ∈ F} ↦ idx y.1 y.2)
        (Finset.mem_attach F ⟨x, hx⟩)) (hidx x hx)
    have hstep_sub : finStep F ⊆ Bn (m + 1) := fun x hx ↦
      subset_union_right (mem_iUnion.mpr ⟨F, mem_iUnion.mpr ⟨hFm, hx⟩⟩)
    exact hstep_sub.trans (subset_iUnion Bn (m + 1))
  · intro f hf x ⟨hxΔ, hxB⟩
    rcases mem_iUnion.mp hf with ⟨n, hfn⟩
    by_contra hfx
    exact hxB (mem_iUnion.mpr
      ⟨n + 1, subset_union_left (subset_union_right (mem_biUnion hfn ⟨hxΔ, hfx⟩))⟩)
  · intro v hv
    have hbdd : BddAbove {t : ℝ | ∃ f ∈ C, ‖f‖ ≤ 1 ∧ t = |f v|} :=
      ⟨‖v‖, fun _ ⟨f, _, hfn, h⟩ ↦ h ▸ abs_apply_le_norm hfn v⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc⟩ := exists_rat_span_approx_of_mem_closure hv (ε / (2 * (1 + r))) (by positivity)
    let w : X := evalRatComb c
    choose idx hidx using fun a (_ : a ∈ c.support) ↦ mem_iUnion.mp a.2
    let m : ℕ := c.support.attach.sup fun a ↦ idx a.1 a.2
    have hw_mem : w ∈ qLin (Bn m) := by
      refine ⟨∑ a ∈ c.support.attach, Finsupp.single
        (⟨(a.1 : X), hBn_mono (Finset.le_sup (f := fun b : {b // b ∈ c.support} ↦ idx b.1 b.2)
          (Finset.mem_attach _ a)) (hidx a.1 a.2)⟩ : ↥(Bn m)) (c a.1), ?_⟩
      simp only [evalRatComb_finset_sum, evalRatComb_single]
      exact Finset.sum_attach c.support fun a ↦ ((c a : ℝ) • (a : X))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    let f : StrongDual ℝ X := normFunc w k
    have hfC : f ∈ C :=
      mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨w, hw_mem⟩, mem_iUnion.mpr ⟨k, rfl⟩⟩⟩
    have hfn : ‖f‖ ≤ 1 := hnormFunc_norm w k
    have hflt : ‖w‖ - (1 : ℝ) / (k + 1 : ℕ) < r * |f w| := hnormFunc_lt w k
    have hmul_sup : r * |f v| ≤ r * sSup {t : ℝ | ∃ g ∈ C, ‖g‖ ≤ 1 ∧ t = |g v|} :=
      mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨f, hfC, hfn, rfl⟩) hr.le
    have hvw : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (v - w) w
    have hfw : |f w| - |f v| ≤ ‖v - w‖ :=
      (abs_sub_abs_le_abs_sub (f w) (f v)).trans <| by
        simpa [map_sub, norm_sub_rev] using abs_apply_le_norm hfn (w - v)
    have hpos1r : 0 < 1 + r := by linarith
    have hcomb : (1 + r) * ‖v - w‖ < ε / 2 :=
      (mul_lt_mul_of_pos_left hc hpos1r).trans_eq (by field_simp [hpos1r.ne'])
    have hrf : r * |f w| ≤ r * |f v| + r * ‖v - w‖ := by nlinarith
    have hk' : (1 : ℝ) / (k + 1 : ℕ) < ε / 2 := by simpa using hk
    linarith

/-- Every `r`-Plichko real Banach space (`0 < r`) has the `r`-Separable Complementation
Property. -/
theorem hasSeparableComplementationWith_of_isPlichkoWith [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    (hX : IsPlichkoWith r X) : HasSeparableComplementationWith r X := by
  obtain ⟨Δ, N, hW⟩ := hX
  rintro Y₀ ⟨D, hDcnt, hDsub⟩
  obtain ⟨B₀, hB₀_sub, hB₀_cnt, hDB₀⟩ := exists_countable_subset_closure_span hW.1 hDcnt
  obtain ⟨B, C, hB₀B, hB_sub, hB_cnt, -, -, -, hC_supp, hC_norm⟩ :=
    exists_plichko_closed_pair_of_finStep hW hr hB₀_sub hB₀_cnt (fun _ ↦ ∅)
      (fun _ _ ↦ ⟨empty_subset _, countable_empty⟩)
  obtain ⟨P, hP_idem, hP_norm, hP_range, hP_sep, -, -⟩ :=
    exists_proj_of_plichko_closed_pair hW hr hB_sub hB_cnt hC_supp hC_norm
  refine ⟨P, hP_idem, hP_norm, hP_sep, ?_⟩
  rw [hP_range]
  have hD_in : D ⊆ ((Submodule.span ℝ B).topologicalClosure : Set X) :=
    hDB₀.trans (Submodule.topologicalClosure_mono (Submodule.span_mono hB₀B))
  exact hDsub.trans ((Submodule.span ℝ B).isClosed_topologicalClosure.closure_subset_iff.mpr hD_in)

end PlichkoEngine

/-! ### 7. Concrete Witnesses on `ℝ` -/

/-- The real line `ℝ` is `1`-Plichko. -/
theorem isPlichkoWith_one_real : IsPlichkoWith 1 ℝ := isPlichkoWith_one_of_separableSpace

/-- Canonical `1`-bounded commutative projectional skeleton on `ℝ` indexed by `Unit`. -/
def projectionalSkeletonReal : ProjectionalSkeleton ℝ Unit where
  proj _ := ContinuousLinearMap.id ℝ ℝ
  directed := inferInstance
  idempotent _ := rfl
  separable_range _ := TopologicalSpace.IsSeparable.of_separableSpace _
  comp_le_left _ := rfl
  comp_le_right _ := rfl
  sigma_complete _ _ :=
    ⟨(), ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, by simp [Set.range_id, iUnion_const]⟩
  iUnion_range := by simp [Set.range_id, iUnion_const]

/-- The canonical projectional skeleton on `ℝ` is `1`-bounded. -/
theorem projectionalSkeletonReal_isBoundedBy_one : projectionalSkeletonReal.IsBoundedBy 1 :=
  fun _ ↦ by simp [projectionalSkeletonReal]

/-- The canonical projectional skeleton on `ℝ` is commutative. -/
theorem projectionalSkeletonReal_isCommutative : projectionalSkeletonReal.IsCommutative :=
  fun _ _ ↦ rfl

/-- The real line `ℝ` has the `1`-Separable Complementation Property. -/
theorem hasSeparableComplementationWith_one_real : HasSeparableComplementationWith 1 ℝ :=
  hasSeparableComplementationWith_of_isPlichkoWith one_pos isPlichkoWith_one_real

end NormedSpace

namespace Metric

/-- Canonical `1`-bounded commutative Lipschitz retractional skeleton on `ℝ` indexed by `Unit`. -/
def lipschitzRetractionalSkeletonReal : LipschitzRetractionalSkeleton ℝ Unit where
  retract _ := id
  directed := inferInstance
  isLipschitz _ := isLipschitz_id
  idempotent _ := rfl
  separable_range _ := TopologicalSpace.IsSeparable.of_separableSpace _
  comp_le_left _ := rfl
  comp_le_right _ := rfl
  sigma_complete _ _ :=
    ⟨(), ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, by simp [Set.range_id, iUnion_const]⟩
  iUnion_range := by simp [Set.range_id, iUnion_const]

/-- The canonical Lipschitz retractional skeleton on `ℝ` is `1`-bounded. -/
theorem lipschitzRetractionalSkeletonReal_isBoundedBy_one :
    lipschitzRetractionalSkeletonReal.IsBoundedBy 1 := fun _ ↦ lipschitzSeminorm_id_le_one

/-- The canonical Lipschitz retractional skeleton on `ℝ` is commutative. -/
theorem lipschitzRetractionalSkeletonReal_isCommutative :
    lipschitzRetractionalSkeletonReal.IsCommutative := fun _ _ ↦ rfl

/-- The real line `ℝ` has the `1`-Lipschitz Separable Retractional Property. -/
theorem hasLipschitzSeparableRetractionWith_one_real : HasLipschitzSeparableRetractionWith 1 ℝ :=
  hasLipschitzSeparableRetractionWith_of_skeleton lipschitzRetractionalSkeletonReal
    lipschitzRetractionalSkeletonReal_isBoundedBy_one

end Metric
