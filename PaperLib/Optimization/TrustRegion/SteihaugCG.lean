module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Safeguarded Steihaug–Toint Truncated Conjugate Gradient

Layer 3 formalization of the safeguarded Steihaug–Toint truncated conjugate gradient (sCG)
method for minimizing `p ↦ ⟪g, p⟫ + (1 / 2) * ⟪p, H p⟫` over an arbitrary closed convex
trust-region domain `S : Set E` (containing `0`) in a real inner product space `E`.

## Main declarations

- **Feasible step caps & ray exits**: `Optimization.IsFeasibleStepCap`, `Optimization.rayExitStep`
  (`_def`, `_nonneg`, `_zero_dir`, `le_rayExitStep`, `rayExitStep_le`, `_mono`),
  `Optimization.add_smul_rayExitStep_mem`, `Optimization.mem_of_le_rayExitStep`,
  `Optimization.isFeasibleStepCap_rayExitStep`, `Optimization.rayExitStep_biInter`,
  `Optimization.rayExitStep_iInter`, `Optimization.rayExitStep_inter`,
  `Optimization.bddAbove_rayExitSet_of_isBounded`,
  `Optimization.add_smul_rayExitStep_mem_of_isBounded`,
  `Optimization.mem_of_le_rayExitStep_of_isBounded`,
  `Optimization.isFeasibleStepCap_rayExitStep_of_isBounded`,
  `Optimization.rayExitStep_eq_inf_of_bounded`, `Optimization.rayExitStep_iInter_of_isBounded`,
  `Optimization.rayExitStep_closedBall_zero`.
- **Quadratic model & state machine**: `Optimization.quadObj` (`_def`, `_zero`, `_add_smul`),
  `Optimization.SteihaugState` (`mk_p`--`mk_truncated`), `Optimization.steihaugInit`,
  `Optimization.IsInteriorStep`, `Optimization.steihaugStep`, `Optimization.steihaugStep_cases`,
  `Optimization.steihaugIter`, `Optimization.steihaugIter_eq_of_halted`.
- **Invariants, conjugacy, curvature recurrence & decrease**: `Optimization.steihaugIter_residual`,
  `Optimization.steihaugIter_halted_of_truncated`,
  `Optimization.steihaugIter_truncated_eq_false_of_not_halted`,
  `Optimization.steihaugIter_halted_iff_of_not_truncated`,
  `Optimization.steihaugIter_norm_residual_le_of_halted_not_truncated`,
  `Optimization.steihaugIter_lt_norm_residual_of_not_halted`,
  `Optimization.steihaugIter_r_ne_zero_of_not_halted`, `Optimization.steihaugIter_mem`,
  `Optimization.steihaugIter_inner_r_d`, `Optimization.steihaugIter_d_ne_zero_of_not_halted`,
  `Optimization.steihaugIter_inner_r_next_d`, `Optimization.steihaugIter_inner_r_H_d`,
  `Optimization.steihaugIter_inner_r_next_r`, `Optimization.steihaugIter_inner_d_H_d_next`,
  `Optimization.steihaugIter_curv_recurrence`, `Optimization.quadObj_steihaugStep_eq_of_interior`,
  `Optimization.quadObj_steihaugStep_le_of_boundary`,
  `Optimization.quadObj_steihaugStep_le_of_nonpos_curv`, `Optimization.quadObj_steihaugStep_le`,
  `Optimization.quadObj_steihaugIter_succ_le`, `Optimization.quadObj_steihaugIter_antitone`,
  `Optimization.quadObj_steihaugIter_nonpos`.
- **Concrete 2D witnesses**: `Optimization.steihaug_diag_posDef_witness`,
  `Optimization.steihaug_negCurv_witness`, `Optimization.rayExitStep_inter_not_min_of_unbounded`.
-/

@[expose] public section

namespace Optimization

open scoped InnerProductSpace

/-! ### Feasible Step Caps and Ray Exit Steps -/

section RayExitBasic
variable {E : Type*} [Add E] [SMul ℝ E]

/-- `τ` is a feasible step cap for `S` from `p` along `d` if `0 ≤ τ` and `p + t • d ∈ S`
for every `t ∈ Set.Icc (0 : ℝ) τ`. -/
def IsFeasibleStepCap (S : Set E) (p d : E) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ t ∈ Set.Icc (0 : ℝ) τ, p + t • d ∈ S

@[simp, grind =] theorem isFeasibleStepCap_iff {S : Set E} {p d : E} {τ : ℝ} :
    IsFeasibleStepCap S p d τ ↔
      0 ≤ τ ∧ ∀ t ∈ Set.Icc (0 : ℝ) τ, p + t • d ∈ S := Iff.rfl

theorem IsFeasibleStepCap.mem {S : Set E} {p d : E} {τ t : ℝ}
    (h : IsFeasibleStepCap S p d τ) (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    p + t • d ∈ S := h.2 t ht

theorem IsFeasibleStepCap.mono {S : Set E} {p d : E} {τ τ' : ℝ}
    (h : IsFeasibleStepCap S p d τ) (hτ' : 0 ≤ τ') (hle : τ' ≤ τ) :
    IsFeasibleStepCap S p d τ' := ⟨hτ', fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hle⟩⟩

theorem isFeasibleStepCap_biInter {ι : Type*} {s : Set ι} {C : ι → Set E}
    {p d : E} {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ i ∈ s, IsFeasibleStepCap (C i) p d τ) :
    IsFeasibleStepCap (⋂ i ∈ s, C i) p d τ :=
  ⟨hτ, fun t ht ↦ Set.mem_iInter₂.mpr fun i hi ↦ (h i hi).2 t ht⟩

theorem isFeasibleStepCap_iInter {ι : Type*} {C : ι → Set E} {p d : E} {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ i, IsFeasibleStepCap (C i) p d τ) :
    IsFeasibleStepCap (⋂ i, C i) p d τ :=
  ⟨hτ, fun t ht ↦ Set.mem_iInter.mpr fun i ↦ (h i).2 t ht⟩

theorem isFeasibleStepCap_inter {S₁ S₂ : Set E} {p d : E} {τ : ℝ}
    (h₁ : IsFeasibleStepCap S₁ p d τ) (h₂ : IsFeasibleStepCap S₂ p d τ) :
    IsFeasibleStepCap (S₁ ∩ S₂) p d τ :=
  ⟨h₁.1, fun t ht ↦ ⟨h₁.2 t ht, h₂.2 t ht⟩⟩

/-- Real-valued supremum step length along `t ↦ p + t • d` remaining in `S`.
In `ℝ`, `sSup` of an empty or unbounded-above set defaults to `0`; boundary-membership and
intersection theorems explicitly assume ray-boundedness or `Bornology.IsBounded S`. -/
noncomputable def rayExitStep (S : Set E) (p d : E) : ℝ :=
  sSup {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S}

/-- Definitional unfolding of `rayExitStep`. -/
theorem rayExitStep_def (S : Set E) (p d : E) :
    rayExitStep S p d = sSup {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S} := rfl

/-- `rayExitStep S p d` is unconditionally nonnegative. -/
theorem rayExitStep_nonneg (S : Set E) (p d : E) : 0 ≤ rayExitStep S p d :=
  Real.sSup_nonneg fun _ hτ ↦ hτ.1

/-- Lower bound on `rayExitStep` from any feasible nonnegative ray parameter `t`. -/
theorem le_rayExitStep {S : Set E} {p d : E} {t : ℝ}
    (hbdd : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S}) (ht : 0 ≤ t)
    (hmem : p + t • d ∈ S) : t ≤ rayExitStep S p d := le_csSup hbdd ⟨ht, hmem⟩

/-- Upper bound criterion for `rayExitStep` (requiring `0 ≤ M` to guard the default `0`). -/
theorem rayExitStep_le {S : Set E} {p d : E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℝ, 0 ≤ τ → p + τ • d ∈ S → τ ≤ M) : rayExitStep S p d ≤ M :=
  Real.sSup_le (fun τ hτ ↦ h τ hτ.1 hτ.2) hM
end RayExitBasic

section RayExitModule
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem isFeasibleStepCap_zero {S : Set E} {p : E} (hp : p ∈ S) (d : E) :
    IsFeasibleStepCap S p d 0 :=
  ⟨le_rfl, fun _ ht ↦ by simpa [le_antisymm ht.2 ht.1] using hp⟩

/-- Along `d = 0`, `rayExitStep S p 0 = 0` unconditionally (`Set.Ici 0` is unbounded above and
`∅` is empty, both having `sSup = 0` in `ℝ`). -/
@[simp, grind =] theorem rayExitStep_zero_dir (S : Set E) (p : E) :
    rayExitStep S p 0 = 0 := by
  rw [rayExitStep_def]
  by_cases hp : p ∈ S
  · have hset : {τ : ℝ | 0 ≤ τ ∧ p + τ • (0 : E) ∈ S} = Set.Ici 0 := by
      ext τ; simp [hp]
    rw [hset]; exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici (0 : ℝ))
  · have hset : {τ : ℝ | 0 ≤ τ ∧ p + τ • (0 : E) ∈ S} = ∅ := by ext τ; simp [hp]
    rw [hset, Real.sSup_empty]

theorem rayExitStep_mono {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂) {p d : E} (hp : p ∈ S₁)
    (hbdd : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S₂}) :
    rayExitStep S₁ p d ≤ rayExitStep S₂ p d :=
  csSup_le_csSup hbdd ⟨0, le_rfl, by simpa using hp⟩ fun _ hτ ↦ ⟨hτ.1, hsub hτ.2⟩
end RayExitModule

section RayExitClosedConvex
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

private lemma isClosed_rayExitSet {S : Set E} (hclosed : IsClosed S) (p d : E) :
    IsClosed {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S} :=
  isClosed_Ici.inter (hclosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))

/-- When `S` is closed, `p ∈ S`, and the ray set is bounded above, `p + rayExitStep S p d • d`
lies in `S`. -/
theorem add_smul_rayExitStep_mem {S : Set E} (hclosed : IsClosed S) {p d : E}
    (hp : p ∈ S) (hbdd : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S}) :
    p + rayExitStep S p d • d ∈ S :=
  ((isClosed_rayExitSet hclosed p d).csSup_mem ⟨0, le_rfl, by simpa using hp⟩ hbdd).2

/-- When `S` is closed and convex, `p ∈ S`, and the ray set is bounded above, every `t` with
`0 ≤ t ≤ rayExitStep S p d` satisfies `p + t • d ∈ S`. -/
theorem mem_of_le_rayExitStep {S : Set E} (hclosed : IsClosed S) (hconv : Convex ℝ S)
    {p d : E} (hp : p ∈ S) (hbdd : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S})
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ rayExitStep S p d) : p + t • d ∈ S := by
  set τ := rayExitStep S p d
  have hτ_mem := add_smul_rayExitStep_mem hclosed hp hbdd
  rcases (rayExitStep_nonneg S p d).eq_or_lt with hτ0 | hτ_pos
  · simpa [le_antisymm (ht.trans hτ0.symm.le) ht0] using hp
  · have hcomb : p + t • d = (1 - t / τ) • p + (t / τ) • (p + τ • d) := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
        div_mul_cancel₀ t hτ_pos.ne']
    rw [hcomb]
    exact hconv hp hτ_mem (sub_nonneg.mpr ((div_le_one hτ_pos).mpr ht))
      (div_nonneg ht0 hτ_pos.le) (sub_add_cancel _ _)

/-- For closed convex `S` with `p ∈ S` and bounded ray set, `rayExitStep S p d` is feasible. -/
theorem isFeasibleStepCap_rayExitStep {S : Set E} (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {p d : E} (hp : p ∈ S)
    (hbdd : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S}) :
    IsFeasibleStepCap S p d (rayExitStep S p d) :=
  ⟨rayExitStep_nonneg S p d, fun _ ht ↦ mem_of_le_rayExitStep hclosed hconv hp hbdd ht.1 ht.2⟩

/-- Exact finite-intersection formula for `rayExitStep` over closed convex ray-bounded sets. -/
theorem rayExitStep_biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (C : ι → Set E) {p d : E} (hclosed : ∀ i ∈ s, IsClosed (C i))
    (hconv : ∀ i ∈ s, Convex ℝ (C i)) (hp : ∀ i ∈ s, p ∈ C i)
    (hbdd : ∀ i ∈ s, BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ C i}) :
    rayExitStep (⋂ i ∈ s, C i) p d = s.inf' hs (fun i ↦ rayExitStep (C i) p d) := by
  have ⟨i₀, hi₀⟩ := hs
  have hp_inter : p ∈ ⋂ i ∈ s, C i := Set.mem_iInter₂.mpr hp
  have hbdd_inter : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ ⋂ i ∈ s, C i} := by
    obtain ⟨M, hM⟩ := hbdd i₀ hi₀
    exact ⟨M, fun τ hτ ↦ hM ⟨hτ.1, Set.mem_iInter₂.mp hτ.2 i₀ hi₀⟩⟩
  refine le_antisymm (Finset.le_inf' hs _ fun i hi ↦
    rayExitStep_mono (fun _ hx ↦ Set.mem_iInter₂.mp hx i hi) hp_inter (hbdd i hi)) ?_
  have hm_nn : 0 ≤ s.inf' hs (fun i ↦ rayExitStep (C i) p d) :=
    Finset.le_inf' hs _ fun i _ ↦ rayExitStep_nonneg (C i) p d
  exact le_rayExitStep hbdd_inter hm_nn (Set.mem_iInter₂.mpr fun i hi ↦
    mem_of_le_rayExitStep (hclosed i hi) (hconv i hi) (hp i hi) (hbdd i hi) hm_nn
      (Finset.inf'_le (fun j ↦ rayExitStep (C j) p d) hi))

/-- Exact `Fintype` intersection formula for `rayExitStep` over closed convex ray-bounded sets. -/
theorem rayExitStep_iInter {ι : Type*} [Fintype ι] [Nonempty ι] (C : ι → Set E) {p d : E}
    (hclosed : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) (hp : ∀ i, p ∈ C i)
    (hbdd : ∀ i, BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ C i}) :
    rayExitStep (⋂ i, C i) p d =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ rayExitStep (C i) p d) := by
  rw [show (⋂ i, C i) = ⋂ i ∈ (Finset.univ : Finset ι), C i by ext x; simp]
  exact rayExitStep_biInter Finset.univ Finset.univ_nonempty C
    (fun i _ ↦ hclosed i) (fun i _ ↦ hconv i) (fun i _ ↦ hp i) (fun i _ ↦ hbdd i)

/-- Binary intersection formula for `rayExitStep` on closed convex ray-bounded sets. -/
theorem rayExitStep_inter {S₁ S₂ : Set E} (hclosed₁ : IsClosed S₁)
    (hclosed₂ : IsClosed S₂) (hconv₁ : Convex ℝ S₁) (hconv₂ : Convex ℝ S₂)
    {p d : E} (hp₁ : p ∈ S₁) (hp₂ : p ∈ S₂)
    (hbdd₁ : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S₁})
    (hbdd₂ : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S₂}) :
    rayExitStep (S₁ ∩ S₂) p d = min (rayExitStep S₁ p d) (rayExitStep S₂ p d) := by
  obtain ⟨M, hM⟩ := hbdd₁
  have hbi : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S₁ ∩ S₂} :=
    ⟨M, fun _ hτ ↦ hM ⟨hτ.1, hτ.2.1⟩⟩
  have hm := le_min (rayExitStep_nonneg S₁ p d) (rayExitStep_nonneg S₂ p d)
  exact le_antisymm
    (le_min (rayExitStep_mono Set.inter_subset_left ⟨hp₁, hp₂⟩ ⟨M, hM⟩)
      (rayExitStep_mono Set.inter_subset_right ⟨hp₁, hp₂⟩ hbdd₂))
    (le_rayExitStep hbi hm
      ⟨mem_of_le_rayExitStep hclosed₁ hconv₁ hp₁ ⟨M, hM⟩ hm (min_le_left _ _),
       mem_of_le_rayExitStep hclosed₂ hconv₂ hp₂ hbdd₂ hm (min_le_right _ _)⟩)
end RayExitClosedConvex

section RayExitBounded
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For bounded `S` and nonzero `d`, the ray set `{τ ≥ 0 | p + τ • d ∈ S}` is bounded. -/
theorem bddAbove_rayExitSet_of_isBounded {S : Set E} (hbdd : Bornology.IsBounded S)
    (p : E) {d : E} (hd : d ≠ 0) : BddAbove {τ : ℝ | 0 ≤ τ ∧ p + τ • d ∈ S} := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : E)
  refine ⟨(max C 0 + ‖p‖) / ‖d‖, fun τ hτ ↦ ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hd)]
  have hmem : ‖p + τ • d‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC hτ.2
  have htri : τ * ‖d‖ ≤ ‖p + τ • d‖ + ‖p‖ := by
    calc τ * ‖d‖ = ‖τ • d‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.1]
      _ = ‖(p + τ • d) - p‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖p + τ • d‖ + ‖p‖ := norm_sub_le _ _
  linarith [le_max_left C 0]

/-- For closed bounded `S` with `p ∈ S`, `p + rayExitStep S p d • d ∈ S` for every `d`. -/
theorem add_smul_rayExitStep_mem_of_isBounded {S : Set E} (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S) {p : E} (hp : p ∈ S) (d : E) :
    p + rayExitStep S p d • d ∈ S := by
  by_cases hd : d = 0
  · simpa [hd] using hp
  · exact add_smul_rayExitStep_mem hclosed hp (bddAbove_rayExitSet_of_isBounded hbdd p hd)

/-- For closed convex bounded `S` with `p ∈ S`, `0 ≤ t ≤ rayExitStep S p d` implies
`p + t • d ∈ S` for every `d`. -/
theorem mem_of_le_rayExitStep_of_isBounded {S : Set E} (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) {p : E} (hp : p ∈ S) (d : E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ rayExitStep S p d) : p + t • d ∈ S := by
  by_cases hd : d = 0
  · simpa [hd] using hp
  · exact mem_of_le_rayExitStep hclosed hconv hp
      (bddAbove_rayExitSet_of_isBounded hbdd p hd) ht0 ht

/-- For closed convex bounded `S` with `p ∈ S`, `rayExitStep S p d` is a feasible step cap. -/
theorem isFeasibleStepCap_rayExitStep_of_isBounded {S : Set E} (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) {p : E} (hp : p ∈ S) (d : E) :
    IsFeasibleStepCap S p d (rayExitStep S p d) :=
  ⟨rayExitStep_nonneg S p d,
    fun _ ht ↦ mem_of_le_rayExitStep_of_isBounded hclosed hconv hbdd hp d ht.1 ht.2⟩

/-- Exact finite-intersection formula for `rayExitStep` over closed convex bounded sets. -/
theorem rayExitStep_eq_inf_of_bounded {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (C : ι → Set E) {p : E} (hclosed : ∀ i ∈ s, IsClosed (C i))
    (hconv : ∀ i ∈ s, Convex ℝ (C i)) (hbdd : ∀ i ∈ s, Bornology.IsBounded (C i))
    (hp : ∀ i ∈ s, p ∈ C i) (d : E) :
    rayExitStep (⋂ i ∈ s, C i) p d = s.inf' hs (fun i ↦ rayExitStep (C i) p d) := by
  by_cases hd : d = 0
  · subst hd; rw [rayExitStep_zero_dir]
    exact (le_antisymm
      (by have ⟨i₀, hi₀⟩ := hs; exact (Finset.inf'_le _ hi₀).trans (by simp))
      (Finset.le_inf' hs _ fun _ _ ↦ by simp)).symm
  · exact rayExitStep_biInter s hs C hclosed hconv hp
      (fun i hi ↦ bddAbove_rayExitSet_of_isBounded (hbdd i hi) p hd)

/-- Exact `Fintype` intersection formula for `rayExitStep` over closed convex bounded sets. -/
theorem rayExitStep_iInter_of_isBounded {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : ι → Set E) {p : E} (hclosed : ∀ i, IsClosed (C i))
    (hconv : ∀ i, Convex ℝ (C i)) (hbdd : ∀ i, Bornology.IsBounded (C i))
    (hp : ∀ i, p ∈ C i) (d : E) :
    rayExitStep (⋂ i, C i) p d =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ rayExitStep (C i) p d) := by
  rw [show (⋂ i, C i) = ⋂ i ∈ (Finset.univ : Finset ι), C i by ext x; simp]
  exact rayExitStep_eq_inf_of_bounded Finset.univ Finset.univ_nonempty C
    (fun i _ ↦ hclosed i) (fun i _ ↦ hconv i) (fun i _ ↦ hbdd i) (fun i _ ↦ hp i) d

/-- From `0`, the ray exit step of `Metric.closedBall 0 Δ` along nonzero `d` is `Δ / ‖d‖`. -/
theorem rayExitStep_closedBall_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) {d : E} (hd : d ≠ 0) :
    rayExitStep (Metric.closedBall (0 : E) Δ) 0 d = Δ / ‖d‖ := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  refine le_antisymm
    (rayExitStep_le (div_nonneg hΔ hdn.le) fun τ hτ hmem ↦ ?_)
    (le_rayExitStep (bddAbove_rayExitSet_of_isBounded Metric.isBounded_closedBall 0 hd)
      (div_nonneg hΔ hdn.le) ?_)
  · rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hτ] at hmem
    exact (le_div_iff₀ hdn).mpr hmem
  · rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hΔ hdn.le), div_mul_cancel₀ Δ hdn.ne']
end RayExitBounded

/-! ### Quadratic Model Objective -/

section QuadObj
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic trust-region model `m(p) = ⟪g, p⟫ + (1 / 2) * ⟪p, H p⟫`. -/
noncomputable def quadObj (g : E) (H : E →L[ℝ] E) (p : E) : ℝ :=
  ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (g : E) (H : E →L[ℝ] E) (p : E) :
    quadObj g H p = ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ := rfl

@[simp, grind =] theorem quadObj_zero (g : E) (H : E →L[ℝ] E) : quadObj g H 0 = 0 := by
  simp [quadObj_def]

/-- Exact Taylor expansion of `quadObj g H` along `p + t • d` for symmetric `H`. -/
theorem quadObj_add_smul {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g p d : E) (t : ℝ) :
    quadObj g H (p + t • d) =
      quadObj g H p + t * ⟪g + H p, d⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪d, H d⟫_ℝ := by
  have hsymm : ⟪p, H d⟫_ℝ = ⟪H p, d⟫_ℝ := (hH p d).symm
  have hcomm : ⟪d, H p⟫_ℝ = ⟪H p, d⟫_ℝ := real_inner_comm (H p) d
  simp only [quadObj_def, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hsymm, hcomm]; ring
end QuadObj

/-! ### Steihaug–Toint State Machine -/

/-- State record `(p, r, d, halted, truncated)` of the safeguarded Steihaug–Toint truncated
conjugate gradient algorithm over a carrier type `E`. -/
@[ext]
structure SteihaugState (E : Type*) where
  /-- Current iterate vector `p`. -/
  p : E
  /-- Current residual vector `r` (tracking `g + H p`). -/
  r : E
  /-- Current search direction `d`. -/
  d : E
  /-- Termination flag: once `true`, subsequent transitions leave the state unchanged. -/
  halted : Bool
  /-- Truncation flag: `true` iff termination occurred via nonpositive curvature or boundary. -/
  truncated : Bool

namespace SteihaugState
theorem mk_p {E : Type*} (p r d : E) (h t : Bool) : (SteihaugState.mk p r d h t).p = p := rfl

theorem mk_r {E : Type*} (p r d : E) (h t : Bool) : (SteihaugState.mk p r d h t).r = r := rfl

theorem mk_d {E : Type*} (p r d : E) (h t : Bool) : (SteihaugState.mk p r d h t).d = d := rfl

theorem mk_halted {E : Type*} (p r d : E) (h t : Bool) :
    (SteihaugState.mk p r d h t).halted = h := rfl

theorem mk_truncated {E : Type*} (p r d : E) (h t : Bool) :
    (SteihaugState.mk p r d h t).truncated = t := rfl
end SteihaugState

section SteihaugInit
variable {E : Type*} [NormedAddCommGroup E]

/-- Initial Steihaug–Toint state at `p₀ = 0`, `r₀ = g`, `d₀ = -g`,
halted iff `‖g‖ ≤ tol`. -/
noncomputable def steihaugInit (g : E) (tol : ℝ) : SteihaugState E :=
  ⟨0, g, -g, if ‖g‖ ≤ tol then true else false, false⟩

/-- Definitional unfolding of `steihaugInit`. -/
theorem steihaugInit_def (g : E) (tol : ℝ) :
    steihaugInit g tol = ⟨0, g, -g, if ‖g‖ ≤ tol then true else false, false⟩ := rfl

@[simp, grind =] theorem steihaugInit_p (g : E) (tol : ℝ) : (steihaugInit g tol).p = 0 := rfl

@[simp, grind =] theorem steihaugInit_r (g : E) (tol : ℝ) : (steihaugInit g tol).r = g := rfl

@[simp, grind =] theorem steihaugInit_d (g : E) (tol : ℝ) : (steihaugInit g tol).d = -g := rfl

@[simp, grind =] theorem steihaugInit_halted (g : E) (tol : ℝ) :
    (steihaugInit g tol).halted = if ‖g‖ ≤ tol then true else false := rfl

@[simp, grind =] theorem steihaugInit_truncated (g : E) (tol : ℝ) :
    (steihaugInit g tol).truncated = false := rfl
end SteihaugInit

section SteihaugDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Active interior CG step predicate: not halted, strictly positive curvature
`κ = ⟪st.d, H st.d⟫`, and `α = ‖st.r‖ ^ 2 / κ < rayExitStep S st.p st.d`. -/
def IsInteriorStep (H : E →L[ℝ] E) (S : Set E) (st : SteihaugState E) : Prop :=
  st.halted = false ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
    ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ < rayExitStep S st.p st.d

@[simp, grind =] theorem isInteriorStep_iff (H : E →L[ℝ] E) (S : Set E)
    (st : SteihaugState E) :
    IsInteriorStep H S st ↔
      st.halted = false ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
        ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ < rayExitStep S st.p st.d := Iff.rfl

/-- One transition of the safeguarded Steihaug–Toint truncated CG algorithm on `S`.
Halted states stay fixed; nonpositive curvature (`κ ≤ 0`) or boundary hits (`τ ≤ α`)
step to `p' = p + τ • d` with `r' = g + H p'`, `halted = true`, `truncated = true`;
otherwise (`κ > 0`, `α < τ`) take an interior CG step `p' = p + α • d`, `r' = r + α • H d`,
`d' = -r' + (‖r'‖^2 / ‖r‖^2) • d`, halting iff `‖r'‖ ≤ tol`. -/
noncomputable def steihaugStep (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (st : SteihaugState E) : SteihaugState E :=
  if st.halted then st
  else
    let κ := ⟪st.d, H st.d⟫_ℝ; let τ := rayExitStep S st.p st.d
    if κ ≤ 0 then ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩
    else
      let α := ‖st.r‖ ^ 2 / κ
      if τ ≤ α then ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩
      else
        let r' := st.r + α • H st.d; let β := ‖r'‖ ^ 2 / ‖st.r‖ ^ 2
        ⟨st.p + α • st.d, r', -r' + β • st.d,
          if ‖r'‖ ≤ tol then true else false, false⟩

/-- Definitional unfolding of `steihaugStep`. -/
theorem steihaugStep_def (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (st : SteihaugState E) :
    steihaugStep g H S tol st =
      if st.halted then st
      else
        let κ := ⟪st.d, H st.d⟫_ℝ; let τ := rayExitStep S st.p st.d
        if κ ≤ 0 then ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩
        else
          let α := ‖st.r‖ ^ 2 / κ
          if τ ≤ α then ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩
          else
            let r' := st.r + α • H st.d; let β := ‖r'‖ ^ 2 / ‖st.r‖ ^ 2
            ⟨st.p + α • st.d, r', -r' + β • st.d,
              if ‖r'‖ ≤ tol then true else false, false⟩ := rfl

@[simp, grind =] theorem steihaugStep_of_halted {g : E} {H : E →L[ℝ] E} {S : Set E}
    {tol : ℝ} {st : SteihaugState E} (h : st.halted = true) :
    steihaugStep g H S tol st = st := by rw [steihaugStep_def]; simp [h]

/-- Explicit transition formula for a nonpositive-curvature truncation step. -/
theorem steihaugStep_of_nonpos_curv {g : E} {H : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hh : st.halted = false) (hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0) :
    steihaugStep g H S tol st =
      let τ := rayExitStep S st.p st.d
      ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩ := by
  rw [steihaugStep_def]; simp [hh, hκ]

/-- Explicit transition formula for a positive-curvature boundary-truncation step. -/
theorem steihaugStep_of_boundary {g : E} {H : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hh : st.halted = false) (hκ : 0 < ⟪st.d, H st.d⟫_ℝ)
    (hb : rayExitStep S st.p st.d ≤ ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ) :
    steihaugStep g H S tol st =
      let τ := rayExitStep S st.p st.d
      ⟨st.p + τ • st.d, g + H (st.p + τ • st.d), st.d, true, true⟩ := by
  rw [steihaugStep_def]; simp [hh, not_le.mpr hκ, hb]

/-- Explicit transition formula for an interior conjugate-gradient step. -/
theorem steihaugStep_of_interior {g : E} {H : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hint : IsInteriorStep H S st) :
    steihaugStep g H S tol st =
      let α := ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ
      let r' := st.r + α • H st.d; let β := ‖r'‖ ^ 2 / ‖st.r‖ ^ 2
      ⟨st.p + α • st.d, r', -r' + β • st.d,
        if ‖r'‖ ≤ tol then true else false, false⟩ := by
  rcases hint with ⟨hh, hκ, hα⟩
  rw [steihaugStep_def]; simp [hh, not_le.mpr hκ, not_le.mpr hα]

/-- On a truncated step with `st.r = g + H st.p`, the residual equals `st.r + τ • H st.d`. -/
theorem steihaugStep_r_of_truncated {g : E} {H : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hres : st.r = g + H st.p) (hh : st.halted = false)
    (htr : ⟪st.d, H st.d⟫_ℝ ≤ 0 ∨
      rayExitStep S st.p st.d ≤ ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ) :
    (steihaugStep g H S tol st).r = st.r + rayExitStep S st.p st.d • H st.d := by
  by_cases hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0
  · rw [steihaugStep_of_nonpos_curv hh hκ]; dsimp only; rw [map_add, map_smul, hres, add_assoc]
  · rw [steihaugStep_of_boundary hh (lt_of_not_ge hκ) (htr.resolve_left hκ)]; dsimp only
    rw [map_add, map_smul, hres, add_assoc]

/-- Exhaustive 4-way branch decomposition for `steihaugStep`. -/
theorem steihaugStep_cases (H : E →L[ℝ] E) (S : Set E) (st : SteihaugState E) :
    st.halted = true ∨ (st.halted = false ∧ ⟪st.d, H st.d⟫_ℝ ≤ 0) ∨
    (st.halted = false ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
      rayExitStep S st.p st.d ≤ ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ) ∨
    IsInteriorStep H S st := by
  by_cases hh : st.halted = true
  · exact Or.inl hh
  · have hf : st.halted = false := Bool.eq_false_iff.mpr hh
    by_cases hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0
    · exact Or.inr (Or.inl ⟨hf, hκ⟩)
    · have hκp : 0 < ⟪st.d, H st.d⟫_ℝ := lt_of_not_ge hκ
      by_cases hb : rayExitStep S st.p st.d ≤ ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ
      · exact Or.inr (Or.inr (Or.inl ⟨hf, hκp, hb⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hf, hκp, lt_of_not_ge hb⟩))

/-- Iterated Steihaug–Toint state sequence starting from `steihaugInit g tol`. -/
noncomputable def steihaugIter (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ) :
    ℕ → SteihaugState E
  | 0 => steihaugInit g tol
  | k + 1 => steihaugStep g H S tol (steihaugIter g H S tol k)

@[simp, grind =] theorem steihaugIter_zero (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ) :
    steihaugIter g H S tol 0 = steihaugInit g tol := rfl

@[simp, grind =] theorem steihaugIter_succ (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (k : ℕ) : steihaugIter g H S tol (k + 1) =
      steihaugStep g H S tol (steihaugIter g H S tol k) := rfl

/-- Once `steihaugIter` halts at step `k`, all subsequent iterates remain identical. -/
theorem steihaugIter_eq_of_halted {g : E} {H : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {k m : ℕ} (hh : (steihaugIter g H S tol k).halted = true) (hkm : k ≤ m) :
    steihaugIter g H S tol m = steihaugIter g H S tol k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [steihaugIter_succ, ih, steihaugStep_of_halted hh]
end SteihaugDefs

/-! ### Core Invariants, Orthogonality, and Curvature Recurrence -/

section SteihaugInvariants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Residual consistency invariant: `(steihaugIter g H S tol k).r = g + H p_k` for all `k`. -/
theorem steihaugIter_residual (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ) (k : ℕ) :
    (steihaugIter g H S tol k).r = g + H (steihaugIter g H S tol k).p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [steihaugIter_succ]
    rcases steihaugStep_cases H S (steihaugIter g H S tol k) with
      hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh]; exact ih
    · rw [steihaugStep_of_nonpos_curv hh hκ]
    · rw [steihaugStep_of_boundary hh hκ hb]
    · rw [steihaugStep_of_interior hint]; simp only [map_add, map_smul, ih]; abel

/-- Any truncated iterate is necessarily halted. -/
theorem steihaugIter_halted_of_truncated (g : E) (H : E →L[ℝ] E) (S : Set E)
    (tol : ℝ) {k : ℕ} (htr : (steihaugIter g H S tol k).truncated = true) :
    (steihaugIter g H S tol k).halted = true := by
  induction k with
  | zero => simp at htr
  | succ k ih =>
    rw [steihaugIter_succ] at htr ⊢
    rcases steihaugStep_cases H S (steihaugIter g H S tol k) with
      hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh] at htr ⊢; exact ih htr
    · rw [steihaugStep_of_nonpos_curv hh hκ]
    · rw [steihaugStep_of_boundary hh hκ hb]
    · rw [steihaugStep_of_interior hint] at htr; simp at htr

/-- Contrapositive form: any non-halted iterate is not truncated. -/
theorem steihaugIter_truncated_eq_false_of_not_halted (g : E) (H : E →L[ℝ] E)
    (S : Set E) (tol : ℝ) {k : ℕ} (hh : (steihaugIter g H S tol k).halted = false) :
    (steihaugIter g H S tol k).truncated = false := by
  cases htr : (steihaugIter g H S tol k).truncated
  · rfl
  · exact absurd ((steihaugIter_halted_of_truncated g H S tol htr).symm.trans hh) (by decide)

/-- Exact halting characterization for non-truncated iterates:
when `truncated = false`, `halted = true ↔ ‖r_k‖ ≤ tol`. -/
theorem steihaugIter_halted_iff_of_not_truncated (g : E) (H : E →L[ℝ] E) (S : Set E)
    (tol : ℝ) {k : ℕ} (htr : (steihaugIter g H S tol k).truncated = false) :
    (steihaugIter g H S tol k).halted = true ↔ ‖(steihaugIter g H S tol k).r‖ ≤ tol := by
  induction k with
  | zero => simp
  | succ k ih =>
    set st := steihaugIter g H S tol k; rw [steihaugIter_succ] at htr ⊢
    rcases steihaugStep_cases H S st with hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh] at htr ⊢; exact ih htr
    · rw [steihaugStep_of_nonpos_curv hh hκ] at htr; simp at htr
    · rw [steihaugStep_of_boundary hh hκ hb] at htr; simp at htr
    · rw [steihaugStep_of_interior hint]; simp

/-- Tolerance guarantee upon interior halting: if `halted = true` and `truncated = false`,
then `‖g + H p‖ ≤ tol`. -/
theorem steihaugIter_norm_residual_le_of_halted_not_truncated (g : E) (H : E →L[ℝ] E)
    (S : Set E) (tol : ℝ) {k : ℕ} (hh : (steihaugIter g H S tol k).halted = true)
    (htr : (steihaugIter g H S tol k).truncated = false) :
    ‖g + H (steihaugIter g H S tol k).p‖ ≤ tol := by
  rw [← steihaugIter_residual g H S tol k]
  exact (steihaugIter_halted_iff_of_not_truncated g H S tol htr).mp hh

/-- While the algorithm has not halted, the residual norm strictly exceeds `tol`. -/
theorem steihaugIter_lt_norm_residual_of_not_halted (g : E) (H : E →L[ℝ] E)
    (S : Set E) (tol : ℝ) {k : ℕ} (hh : (steihaugIter g H S tol k).halted = false) :
    tol < ‖(steihaugIter g H S tol k).r‖ := by
  have htr := steihaugIter_truncated_eq_false_of_not_halted g H S tol hh
  exact lt_of_not_ge fun hle ↦ by
    have h1 := (steihaugIter_halted_iff_of_not_truncated g H S tol htr).mpr hle; simp [hh] at h1

/-- When `0 ≤ tol`, any non-halted iterate has a nonzero residual. -/
theorem steihaugIter_r_ne_zero_of_not_halted {g : E} {H : E →L[ℝ] E} {S : Set E}
    {tol : ℝ} (htol : 0 ≤ tol) {k : ℕ}
    (hh : (steihaugIter g H S tol k).halted = false) :
    (steihaugIter g H S tol k).r ≠ 0 :=
  norm_pos_iff.mp (htol.trans_lt (steihaugIter_lt_norm_residual_of_not_halted g H S tol hh))

/-- Trust-region feasibility invariant: when `S` is closed, convex, bounded, and contains `0`,
every iterate `(steihaugIter g H S tol k).p` lies in `S`. -/
theorem steihaugIter_mem {S : Set E} (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (hbdd : Bornology.IsBounded S) (h0 : (0 : E) ∈ S)
    (g : E) (H : E →L[ℝ] E) (tol : ℝ) (k : ℕ) : (steihaugIter g H S tol k).p ∈ S := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    set st := steihaugIter g H S tol k; rw [steihaugIter_succ]
    rcases steihaugStep_cases H S st with hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh]; exact ih
    · rw [steihaugStep_of_nonpos_curv hh hκ]
      exact add_smul_rayExitStep_mem_of_isBounded hclosed hbdd ih st.d
    · rw [steihaugStep_of_boundary hh hκ hb]
      exact add_smul_rayExitStep_mem_of_isBounded hclosed hbdd ih st.d
    · rw [steihaugStep_of_interior hint]
      exact mem_of_le_rayExitStep_of_isBounded hclosed hconv hbdd ih st.d
        (div_nonneg (sq_nonneg _) hint.2.1.le) hint.2.2.le

/-- Descent-direction invariant: whenever `(steihaugIter g H S tol k)` is not truncated,
`⟪r_k, d_k⟫ = -‖r_k‖ ^ 2`. Does not require symmetry of `H`. -/
theorem steihaugIter_inner_r_d (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ) {k : ℕ}
    (htr : (steihaugIter g H S tol k).truncated = false) :
    ⟪(steihaugIter g H S tol k).r, (steihaugIter g H S tol k).d⟫_ℝ =
      -‖(steihaugIter g H S tol k).r‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set st := steihaugIter g H S tol k; rw [steihaugIter_succ] at htr ⊢
    rcases steihaugStep_cases H S st with hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh] at htr ⊢; exact ih htr
    · rw [steihaugStep_of_nonpos_curv hh hκ] at htr; simp at htr
    · rw [steihaugStep_of_boundary hh hκ hb] at htr; simp at htr
    · have hdesc := ih (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1)
      have hκ_ne : ⟪st.d, H st.d⟫_ℝ ≠ 0 := hint.2.1.ne'
      rw [steihaugStep_of_interior hint]; dsimp only
      set α := ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ; set r' := st.r + α • H st.d
      have hperp : ⟪r', st.d⟫_ℝ = 0 := by
        dsimp only [r', α]
        rw [inner_add_left, real_inner_smul_left, hdesc, real_inner_comm st.d (H st.d)]
        field_simp [hκ_ne]; ring
      rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
        real_inner_smul_right, hperp, mul_zero, add_zero]

/-- When `0 ≤ tol`, every non-halted iterate has a nonzero search direction `d`. -/
theorem steihaugIter_d_ne_zero_of_not_halted {g : E} {H : E →L[ℝ] E} {S : Set E}
    {tol : ℝ} (htol : 0 ≤ tol) {k : ℕ}
    (hh : (steihaugIter g H S tol k).halted = false) :
    (steihaugIter g H S tol k).d ≠ 0 := by
  intro hd
  have hdesc := steihaugIter_inner_r_d g H S tol
    (steihaugIter_truncated_eq_false_of_not_halted g H S tol hh)
  rw [hd, inner_zero_right] at hdesc
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (steihaugIter_r_ne_zero_of_not_halted htol hh))]

/-- One-step residual-direction orthogonality: after an interior step at `k`, `r_{k+1} ⊥ d_k`. -/
theorem steihaugIter_inner_r_next_d (g : E) (H : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    {k : ℕ} (hint : IsInteriorStep H S (steihaugIter g H S tol k)) :
    ⟪(steihaugIter g H S tol (k + 1)).r, (steihaugIter g H S tol k).d⟫_ℝ = 0 := by
  have hdesc := steihaugIter_inner_r_d g H S tol
    (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1)
  have hκ_ne : ⟪(steihaugIter g H S tol k).d, H (steihaugIter g H S tol k).d⟫_ℝ ≠ 0 :=
    hint.2.1.ne'
  rw [steihaugIter_succ, steihaugStep_of_interior hint]; dsimp only
  rw [inner_add_left, real_inner_smul_left, hdesc,
    real_inner_comm (steihaugIter g H S tol k).d (H (steihaugIter g H S tol k).d)]
  field_simp [hκ_ne]; ring

private lemma interior_step_conjugacy_identities {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {r d : E} (hκ_pos : 0 < ⟪d, H d⟫_ℝ)
    (hcurv : ⟪r, H d⟫_ℝ = -⟪d, H d⟫_ℝ) :
    let α := ‖r‖ ^ 2 / ⟪d, H d⟫_ℝ; let r' := r + α • H d
    let β := ‖r'‖ ^ 2 / ‖r‖ ^ 2; let d' := -r' + β • d
    ⟪r', r⟫_ℝ = 0 ∧ ⟪r', H d⟫_ℝ = β * ⟪d, H d⟫_ℝ ∧ ⟪d, H d'⟫_ℝ = 0 ∧
      ⟪r', H d'⟫_ℝ = -⟪d', H d'⟫_ℝ := by
  intro α r' β d'
  have hκ_ne : ⟪d, H d⟫_ℝ ≠ 0 := hκ_pos.ne'
  have hr'_r : ⟪r', r⟫_ℝ = 0 := by
    dsimp only [r', α]
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm r (H d), hcurv]; field_simp [hκ_ne]; ring
  have hr'_Hd : ⟪r', H d⟫_ℝ = β * ⟪d, H d⟫_ℝ := by
    by_cases hr : r = 0
    · subst hr; have hr'0 : r' = 0 := by simp [r', α]
      simp [hr'0, β]
    · have hr_sq_ne : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
      have hHd : H d = α⁻¹ • (r' - r) := by
        dsimp only [r']; rw [add_sub_cancel_left, inv_smul_smul₀ (div_ne_zero hr_sq_ne hκ_ne)]
      have hinner : ⟪r', H d⟫_ℝ = ⟪r', α⁻¹ • (r' - r)⟫_ℝ :=
        congrArg (⟪r', ·⟫_ℝ) hHd
      rw [hinner, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        hr'_r, sub_zero]
      dsimp only [α, β]; field_simp [hr_sq_ne, hκ_ne]
  have hd_Hd' : ⟪d, H d'⟫_ℝ = 0 := by
    have hs : ⟪H d, d'⟫_ℝ = ⟪d, H d'⟫_ℝ := hH d d'
    rw [← hs, real_inner_comm d' (H d)]; dsimp only [d']
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hr'_Hd]; ring
  have hr'_Hd' : ⟪r', H d'⟫_ℝ = -⟪d', H d'⟫_ℝ := by
    have hr'_eq : r' = -d' + β • d := by dsimp only [d']; abel
    rw [hr'_eq, inner_add_left, inner_neg_left, real_inner_smul_left, hd_Hd', mul_zero, add_zero]
  exact ⟨hr'_r, hr'_Hd, hd_Hd', hr'_Hd'⟩

/-- Curvature-residual invariant: for symmetric `H`, whenever `(steihaugIter g H S tol k)` is
not truncated, `⟪r_k, H d_k⟫ = -⟪d_k, H d_k⟫`. -/
theorem steihaugIter_inner_r_H_d {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (S : Set E) (tol : ℝ) {k : ℕ}
    (htr : (steihaugIter g H S tol k).truncated = false) :
    ⟪(steihaugIter g H S tol k).r, H (steihaugIter g H S tol k).d⟫_ℝ =
      -⟪(steihaugIter g H S tol k).d, H (steihaugIter g H S tol k).d⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [steihaugIter_succ] at htr ⊢
    rcases steihaugStep_cases H S (steihaugIter g H S tol k) with
      hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
    · rw [steihaugStep_of_halted hh] at htr ⊢; exact ih htr
    · rw [steihaugStep_of_nonpos_curv hh hκ] at htr; simp at htr
    · rw [steihaugStep_of_boundary hh hκ hb] at htr; simp at htr
    · rw [steihaugStep_of_interior hint]
      exact (interior_step_conjugacy_identities hH hint.2.1
        (ih (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1))).2.2.2

/-- Adjacent residual orthogonality: for symmetric `H`, after an interior step at `k`,
`⟪r_{k+1}, r_k⟫ = 0`. -/
theorem steihaugIter_inner_r_next_r {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (S : Set E) (tol : ℝ) {k : ℕ}
    (hint : IsInteriorStep H S (steihaugIter g H S tol k)) :
    ⟪(steihaugIter g H S tol (k + 1)).r, (steihaugIter g H S tol k).r⟫_ℝ = 0 := by
  have hcurv := steihaugIter_inner_r_H_d hH g S tol
    (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1)
  rw [steihaugIter_succ, steihaugStep_of_interior hint]
  exact (interior_step_conjugacy_identities hH hint.2.1 hcurv).1

/-- Adjacent `H`-conjugacy: for symmetric `H`, after an interior step at `k`,
`⟪d_k, H d_{k+1}⟫ = 0`. -/
theorem steihaugIter_inner_d_H_d_next {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) (S : Set E) (tol : ℝ) {k : ℕ}
    (hint : IsInteriorStep H S (steihaugIter g H S tol k)) :
    ⟪(steihaugIter g H S tol k).d, H (steihaugIter g H S tol (k + 1)).d⟫_ℝ = 0 := by
  have hcurv := steihaugIter_inner_r_H_d hH g S tol
    (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1)
  rw [steihaugIter_succ, steihaugStep_of_interior hint]
  exact (interior_step_conjugacy_identities hH hint.2.1 hcurv).2.2.1

/-- **D'Azevedo single-synchronization curvature recurrence**: for symmetric `H` and any
interior step at `k`, `⟪d', H d'⟫ = ⟪r', H r'⟫ - β ^ 2 * ⟪d, H d⟫` where
`β = ‖r'‖ ^ 2 / ‖r‖ ^ 2`. -/
theorem steihaugIter_curv_recurrence {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) (S : Set E) (tol : ℝ) {k : ℕ}
    (hint : IsInteriorStep H S (steihaugIter g H S tol k)) :
    ⟪(steihaugIter g H S tol (k + 1)).d, H (steihaugIter g H S tol (k + 1)).d⟫_ℝ =
      ⟪(steihaugIter g H S tol (k + 1)).r, H (steihaugIter g H S tol (k + 1)).r⟫_ℝ -
        (‖(steihaugIter g H S tol (k + 1)).r‖ ^ 2 /
            ‖(steihaugIter g H S tol k).r‖ ^ 2) ^ 2 *
          ⟪(steihaugIter g H S tol k).d, H (steihaugIter g H S tol k).d⟫_ℝ := by
  set st := steihaugIter g H S tol k
  have hcurv := steihaugIter_inner_r_H_d hH g S tol
    (steihaugIter_truncated_eq_false_of_not_halted g H S tol hint.1)
  have hcross := (interior_step_conjugacy_identities hH hint.2.1 hcurv).2.1
  rw [steihaugIter_succ, steihaugStep_of_interior hint]; dsimp only
  set r' := st.r + (‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ) • H st.d
  have hsymm : ⟪st.d, H r'⟫_ℝ = ⟪r', H st.d⟫_ℝ := by
    have hs : ⟪H st.d, r'⟫_ℝ = ⟪st.d, H r'⟫_ℝ := hH st.d r'
    rw [← hs, real_inner_comm r' (H st.d)]
  rw [map_add, map_neg, map_smul]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hsymm, hcross]; ring
end SteihaugInvariants

/-! ### Quadratic Decrease and Monotonicity Theorems -/

section QuadDecrease
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact one-step quadratic objective decrease along an interior Steihaug–Toint step. -/
theorem quadObj_steihaugStep_eq_of_interior {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -‖st.r‖ ^ 2) (hint : IsInteriorStep H S st) :
    quadObj g H (steihaugStep g H S tol st).p =
      quadObj g H st.p - (1 / 2 : ℝ) * ‖st.r‖ ^ 4 / ⟪st.d, H st.d⟫_ℝ := by
  have hκ_ne : ⟪st.d, H st.d⟫_ℝ ≠ 0 := hint.2.1.ne'
  rw [steihaugStep_of_interior hint]; dsimp only
  rw [quadObj_add_smul hH, ← hres, hdesc]; field_simp [hκ_ne]; ring

/-- Quantitative decrease along a positive-curvature boundary-truncation step. -/
theorem quadObj_steihaugStep_le_of_boundary {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -‖st.r‖ ^ 2) (hh : st.halted = false)
    (hκ : 0 < ⟪st.d, H st.d⟫_ℝ)
    (hb : rayExitStep S st.p st.d ≤ ‖st.r‖ ^ 2 / ⟪st.d, H st.d⟫_ℝ) :
    quadObj g H (steihaugStep g H S tol st).p ≤
      quadObj g H st.p - (1 / 2 : ℝ) * rayExitStep S st.p st.d * ‖st.r‖ ^ 2 := by
  have hτκ : rayExitStep S st.p st.d * ⟪st.d, H st.d⟫_ℝ ≤ ‖st.r‖ ^ 2 :=
    (le_div_iff₀ hκ).mp hb
  rw [steihaugStep_of_boundary hh hκ hb]; dsimp only; rw [quadObj_add_smul hH, ← hres, hdesc]
  linarith [mul_le_mul_of_nonneg_left hτκ (rayExitStep_nonneg S st.p st.d)]

/-- Quantitative decrease along a nonpositive-curvature truncation step. -/
theorem quadObj_steihaugStep_le_of_nonpos_curv {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {S : Set E} {tol : ℝ}
    {st : SteihaugState E} (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -‖st.r‖ ^ 2) (hh : st.halted = false)
    (hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0) :
    quadObj g H (steihaugStep g H S tol st).p ≤
      quadObj g H st.p - rayExitStep S st.p st.d * ‖st.r‖ ^ 2 := by
  rw [steihaugStep_of_nonpos_curv hh hκ]; dsimp only; rw [quadObj_add_smul hH, ← hres, hdesc]
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (1 / 2 : ℝ) * rayExitStep S st.p st.d ^ 2) hκ]

/-- One-step quadratic decrease for `steihaugStep` from any state satisfying residual
consistency and the descent identity when not halted. -/
theorem quadObj_steihaugStep_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {S : Set E} {tol : ℝ} {st : SteihaugState E}
    (hres : st.r = g + H st.p)
    (hdesc : st.halted = false → ⟪st.r, st.d⟫_ℝ = -‖st.r‖ ^ 2) :
    quadObj g H (steihaugStep g H S tol st).p ≤ quadObj g H st.p := by
  rcases steihaugStep_cases H S st with hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | hint
  · rw [steihaugStep_of_halted hh]
  · linarith [quadObj_steihaugStep_le_of_nonpos_curv (S := S) (tol := tol) hH hres
      (hdesc hh) hh hκ, mul_nonneg (rayExitStep_nonneg S st.p st.d) (sq_nonneg ‖st.r‖)]
  · linarith [quadObj_steihaugStep_le_of_boundary (S := S) (tol := tol) hH hres
      (hdesc hh) hh hκ hb, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (rayExitStep_nonneg S st.p st.d)) (sq_nonneg ‖st.r‖)]
  · linarith [quadObj_steihaugStep_eq_of_interior (S := S) (tol := tol) hH hres
      (hdesc hint.1) hint,
      div_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖st.r‖ ^ 4) hint.2.1.le]

/-- Successive iterates never increase the quadratic model objective. -/
theorem quadObj_steihaugIter_succ_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (S : Set E) (tol : ℝ) (k : ℕ) :
    quadObj g H (steihaugIter g H S tol (k + 1)).p ≤
      quadObj g H (steihaugIter g H S tol k).p :=
  quadObj_steihaugStep_le hH (steihaugIter_residual g H S tol k)
    (fun hh ↦ steihaugIter_inner_r_d g H S tol
      (steihaugIter_truncated_eq_false_of_not_halted g H S tol hh))

/-- The quadratic model values along `steihaugIter` are antitone in `k`. -/
theorem quadObj_steihaugIter_antitone {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (S : Set E) (tol : ℝ) :
    Antitone (fun k ↦ quadObj g H (steihaugIter g H S tol k).p) :=
  antitone_nat_of_succ_le (quadObj_steihaugIter_succ_le hH g S tol)

/-- Every Steihaug–Toint iterate achieves `quadObj g H (steihaugIter g H S tol k).p ≤ 0`. -/
theorem quadObj_steihaugIter_nonpos {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) (S : Set E) (tol : ℝ) (k : ℕ) :
    quadObj g H (steihaugIter g H S tol k).p ≤ 0 :=
  (quadObj_steihaugIter_antitone hH g S tol (Nat.zero_le k)).trans (by simp)
end QuadDecrease

/-! ### Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  change a * a + b * b = a ^ 2 + b ^ 2; ring

private lemma mkVec2_norm_axis {a : ℝ} (ha : 0 ≤ a) : ‖mkVec2 a 0‖ = a := by
  have hsq : ‖mkVec2 a 0‖ ^ 2 = a ^ 2 := by rw [mkVec2_norm_sq]; ring
  nlinarith [norm_nonneg (mkVec2 a 0)]

private noncomputable def diagOp2 : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkVec2 (2 * v 0) (3 * v 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring)
      map_smul' := fun t v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring) }

private lemma diagOp2_isSymmetric : (diagOp2 : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  change v 0 * (2 * u 0) + v 1 * (3 * u 1) = (2 * v 0) * u 0 + (3 * v 1) * u 1; ring

private lemma diagOp2_coercive (v : Vec2) : 2 * ‖v‖ ^ 2 ≤ ⟪v, diagOp2 v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  change 2 * (v 0 * v 0 + v 1 * v 1) ≤ (2 * v 0) * v 0 + (3 * v 1) * v 1
  nlinarith [sq_nonneg (v 1)]

/-- **Positive-definite interior convergence witness on `EuclideanSpace ℝ (Fin 2)`**:
with symmetric coercive diagonal Hessian `diag(2, 3)` (`2 * ‖v‖ ^ 2 ≤ ⟪v, H v⟫`), gradient
`g = (2, 0)`, trust-region ball `Metric.closedBall 0 2`, and `tol = 0`, `steihaugIter` takes an
interior CG step (`α = 1/2 < 1 = τ`) and converges exactly at `k = 1` to `p₁ = (-1, 0)` with
`halted = true`, `truncated = false`, `g + H p₁ = 0`, and `quadObj g H p₁ = -1 < 0`. -/
theorem steihaug_diag_posDef_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∀ v, 2 * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) ∧
      let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
      let st1 := steihaugIter g H S 0 1
      st1.halted = true ∧ st1.truncated = false ∧ st1.p ∈ S ∧
      g + H st1.p = 0 ∧ quadObj g H st1.p = -1 ∧ quadObj g H st1.p < 0 := by
  refine ⟨mkVec2 2 0, diagOp2, diagOp2_isSymmetric, diagOp2_coercive, ?_⟩
  dsimp only
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 2; set g : Vec2 := mkVec2 2 0
  have hg_norm : ‖g‖ = 2 := mkVec2_norm_axis (by norm_num)
  have hHg : diagOp2 g = (2 : ℝ) • g := by
    ext i; fin_cases i <;> simp [g, diagOp2, mkVec2]
  have hHng : diagOp2 (-g) = (2 : ℝ) • (-g) := by rw [map_neg, hHg, smul_neg]
  have hh0 : (steihaugIter g diagOp2 S 0 0).halted = false := by simp [hg_norm]
  have hκ0 : ⟪(steihaugIter g diagOp2 S 0 0).d, diagOp2 (steihaugIter g diagOp2 S 0 0).d⟫_ℝ =
      8 := by
    simp only [steihaugIter_zero, steihaugInit_d, hHng, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, hg_norm]; norm_num
  have hτ0 : rayExitStep S 0 (-g) = 1 := by
    have hd0_ne : -g ≠ 0 := norm_pos_iff.mp (by rw [norm_neg, hg_norm]; norm_num)
    rw [rayExitStep_closedBall_zero (by norm_num) hd0_ne, norm_neg, hg_norm]; norm_num
  have hint0 : IsInteriorStep diagOp2 S (steihaugIter g diagOp2 S 0 0) := by
    refine ⟨hh0, by rw [hκ0]; norm_num, ?_⟩
    rw [hκ0, steihaugIter_zero, steihaugInit_r, steihaugInit_p, steihaugInit_d, hτ0, hg_norm]
    norm_num
  have hst1 : steihaugIter g diagOp2 S 0 1 = ⟨(1 / 2 : ℝ) • (-g), 0, 0, true, false⟩ := by
    have h1 : (2 ^ 2 / 8 * 2 : ℝ) = 1 := by norm_num
    have hcoeff : (2 : ℝ) ^ 2 / 8 = 1 / 2 := by norm_num
    rw [steihaugIter_succ, steihaugStep_of_interior hint0]; dsimp only
    rw [hκ0, steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, hg_norm,
      zero_add, hHng, smul_smul, h1, one_smul, add_neg_cancel, hcoeff]; simp
  have hp1_mem : (1 / 2 : ℝ) • (-g) ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_neg, hg_norm]; norm_num
  have hres1 : g + diagOp2 ((1 / 2 : ℝ) • (-g)) = 0 := by
    rw [map_smul, hHng, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, add_neg_cancel]
  have hq1 : quadObj g diagOp2 ((1 / 2 : ℝ) • (-g)) = -1 := by
    rw [quadObj_def, map_smul, hHng, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    simp only [real_inner_smul_right, real_inner_smul_left, inner_neg_right, inner_neg_left,
      real_inner_self_eq_norm_sq, hg_norm]; norm_num
  refine ⟨by rw [hst1], by rw [hst1], by rw [hst1]; exact hp1_mem, by rw [hst1]; exact hres1,
    by rw [hst1]; exact hq1, by rw [hst1, hq1]; norm_num⟩

/-- **Negative-curvature truncation witness on `EuclideanSpace ℝ (Fin 2)`**:
with `H = -id`, `g = (1, 0)`, `S = Metric.closedBall 0 1`, and `tol = 0`, `steihaugIter`
truncates immediately on the boundary (`halted = true`, `truncated = true`, `‖p₁‖ = 1`) with
strict decrease `quadObj g H p₁ = -3/2 < 0`. -/
theorem steihaug_negCurv_witness :
    let g : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let st1 := steihaugIter g H S 0 1
    st1.halted = true ∧ st1.truncated = true ∧ st1.p ∈ S ∧ ‖st1.p‖ = 1 ∧
      quadObj g H st1.p = -(3 / 2 : ℝ) ∧ quadObj g H st1.p < 0 := by
  dsimp only
  set g : Vec2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  set H : Vec2 →L[ℝ] Vec2 := -ContinuousLinearMap.id ℝ Vec2
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hg_norm : ‖g‖ = 1 := mkVec2_norm_axis (by norm_num)
  have hh0 : (steihaugIter g H S 0 0).halted = false := by simp [hg_norm]
  have hκ0 : ⟪(steihaugIter g H S 0 0).d, H (steihaugIter g H S 0 0).d⟫_ℝ = -1 := by
    simp [H, hg_norm]
  have hτ0 : rayExitStep S 0 (-g) = 1 := by
    have hd0_ne : -g ≠ 0 := norm_pos_iff.mp (by rw [norm_neg, hg_norm]; norm_num)
    rw [rayExitStep_closedBall_zero (by norm_num) hd0_ne, norm_neg, hg_norm, div_one]
  have hst1 : steihaugIter g H S 0 1 = ⟨-g, g + H (-g), -g, true, true⟩ := by
    rw [steihaugIter_succ, steihaugStep_of_nonpos_curv hh0 (by rw [hκ0]; norm_num)]
    simp only [steihaugIter_zero, steihaugInit_p, steihaugInit_d, hτ0, zero_add, one_smul]
  have hq1 : quadObj g H (-g) = -(3 / 2 : ℝ) := by
    simp only [quadObj_def, H, neg_apply, ContinuousLinearMap.id_apply, neg_neg,
      inner_neg_right, inner_neg_left, real_inner_self_eq_norm_sq, hg_norm]; norm_num
  refine ⟨by rw [hst1], by rw [hst1],
    by rw [hst1, Metric.mem_closedBall, dist_zero_right, norm_neg, hg_norm],
    by rw [hst1]; simp [hg_norm], by rw [hst1]; exact hq1, by rw [hst1, hq1]; norm_num⟩

/-- **Sharpness counterexample for ray-boundedness in `rayExitStep_inter`**: when `S₁` is the
unit ball and `S₂ = Set.univ`, `rayExitStep S₂ 0 e₁` defaults to `0` via
`Real.sSup_of_not_bddAbove`, so `rayExitStep (S₁ ∩ S₂) 0 e₁ = 1 ≠ 0 = min ...`. -/
theorem rayExitStep_inter_not_min_of_unbounded :
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    rayExitStep (S₁ ∩ S₂) 0 e₁ = 1 ∧
      min (rayExitStep S₁ 0 e₁) (rayExitStep S₂ 0 e₁) = 0 ∧
      rayExitStep (S₁ ∩ S₂) 0 e₁ ≠
        min (rayExitStep S₁ 0 e₁) (rayExitStep S₂ 0 e₁) := by
  dsimp only
  set e₁ : Vec2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  set S₁ : Set Vec2 := Metric.closedBall 0 1; set S₂ : Set Vec2 := Set.univ
  have he_norm : ‖e₁‖ = 1 := mkVec2_norm_axis (by norm_num)
  have he_ne : e₁ ≠ 0 := norm_pos_iff.mp (by rw [he_norm]; norm_num)
  have h1 : rayExitStep S₁ 0 e₁ = 1 := by
    rw [rayExitStep_closedBall_zero (by norm_num) he_ne, he_norm, div_one]
  have h2 : rayExitStep S₂ 0 e₁ = 0 := by
    rw [rayExitStep_def]
    have hset : {τ : ℝ | 0 ≤ τ ∧ (0 : Vec2) + τ • e₁ ∈ S₂} = Set.Ici 0 := by
      ext τ; simp [S₂]
    rw [hset]; exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici (0 : ℝ))
  have h12 : rayExitStep (S₁ ∩ S₂) 0 e₁ = 1 := by simpa [S₂, Set.inter_univ] using h1
  refine ⟨h12, by rw [h1, h2]; norm_num, by rw [h12, h1, h2]; norm_num⟩
end Witnesses
end Optimization
