module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sets

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Pi

/-!
# Abstract Polymer Expansions and Inductive Ratio Bounds

Finite complex-weight polymer partition functions, Kotecký–Preiss / Ueltschi inductive
nonvanishing and ratio contraction bounds, inductive spatial-decay bounds for boundary-perturbed
partition-function ratios, and the finite-graph connected-cluster tree-sum inequality.

## Main declarations

- `ProbabilityTheory.polymerPartitionZ`, `ProbabilityTheory.polymerPartitionZ_def`,
  `ProbabilityTheory.polymerPartitionZ_empty`, `ProbabilityTheory.polymerPartitionZ_singleton`,
  `ProbabilityTheory.polymerPartitionZ_eq_add`,
  `ProbabilityTheory.polymerPartitionZ_union_of_compat`.
- `ProbabilityTheory.polymerPartitionZ_ratio_le`,
  `ProbabilityTheory.polymerPartitionZ_ratio_diff_le`,
  `ProbabilityTheory.polymerPartitionZ_erase_finset_ratio_diff_le`.
- `ProbabilityTheory.connectedFinset_weight_sum_le`.
- `ProbabilityTheory.exists_nontrivial_polymerPartitionZ_witness`,
  `ProbabilityTheory.exists_nontrivial_connectedFinset_witness`.
-/

public section

namespace ProbabilityTheory

open Finset

/-! ### 1. Polymer partition function and fundamental identities -/

/-- Partition function `Z(S)` of a finite polymer set `S` with complex weights `w` and pairwise
incompatibility relation `incompat`: the sum of `∏ γ ∈ Γ, w γ` over all pairwise compatible
subsets `Γ ⊆ S`. -/
def polymerPartitionZ {P : Type*} (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (S : Finset P) : ℂ :=
  ∑ Γ ∈ S.powerset.filter (fun Γ ↦ ∀ p ∈ Γ.offDiag, ¬ incompat p.1 p.2), ∏ γ ∈ Γ, w γ

/-- Explicit pairwise-compatibility characterization of `polymerPartitionZ`. -/
theorem polymerPartitionZ_def {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (w : P → ℂ) (S : Finset P) :
    polymerPartitionZ incompat w S =
      ∑ Γ ∈ S.powerset.filter (fun Γ ↦ ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ incompat γ₁ γ₂),
        ∏ γ ∈ Γ, w γ := by
  rw [polymerPartitionZ]
  refine Finset.sum_congr (Finset.filter_congr fun Γ _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_offDiag, Prod.forall]
  exact ⟨fun h γ₁ h₁ γ₂ h₂ hne ↦ h γ₁ γ₂ ⟨h₁, h₂, hne⟩,
    fun h γ₁ γ₂ ⟨h₁, h₂, hne⟩ ↦ h γ₁ h₁ γ₂ h₂ hne⟩

@[simp]
theorem polymerPartitionZ_empty {P : Type*} (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) : polymerPartitionZ incompat w ∅ = 1 := by
  rw [polymerPartitionZ]
  have hf : ((∅ : Finset P).powerset.filter
      (fun Γ ↦ ∀ p ∈ Γ.offDiag, ¬ incompat p.1 p.2)) = {∅} := by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun p hp ↦ by simp [h] at hp⟩⟩
  rw [hf]; simp

/-- Partition function of a singleton polymer set `{γ}` equals `1 + w γ`. -/
theorem polymerPartitionZ_singleton {P : Type*} (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (γ : P) : polymerPartitionZ incompat w {γ} = 1 + w γ := by
  classical
  rw [polymerPartitionZ]
  have hf : (({γ} : Finset P).powerset.filter
      (fun Γ ↦ ∀ p ∈ Γ.offDiag, ¬ incompat p.1 p.2)) = {∅, {γ}} := by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun p hp ↦ by rcases h with rfl | rfl <;> simp at hp⟩⟩
  rw [hf, Finset.sum_pair (by simp)]; simp

/-- Fundamental recursion for `polymerPartitionZ` at `γ ∈ S`: splitting compatible subsets
according to whether they omit or contain `γ`. -/
theorem polymerPartitionZ_eq_add {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (hsymm : Std.Symm incompat) (w : P → ℂ)
    {S : Finset P} {γ : P} (hγ : γ ∈ S) :
    polymerPartitionZ incompat w S =
      polymerPartitionZ incompat w (S.erase γ) +
        w γ * polymerPartitionZ incompat w (S.filter fun η ↦ η ≠ γ ∧ ¬ incompat γ η) := by
  rw [polymerPartitionZ, polymerPartitionZ, polymerPartitionZ]
  let compat : Finset P → Prop := fun Γ ↦ ∀ p ∈ Γ.offDiag, ¬ incompat p.1 p.2
  rw [← Finset.sum_filter_add_sum_filter_not (S.powerset.filter compat) (fun Γ ↦ γ ∉ Γ)
    (fun Γ ↦ ∏ x ∈ Γ, w x)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]; tauto
  · rw [Finset.mul_sum]; refine (Finset.sum_bij (fun Γ' _ ↦ insert γ Γ') ?_ ?_ ?_ ?_).symm
    · intro Γ' hΓ'; simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hΓ' ⊢
      refine ⟨⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ hγ)
        fun hx' ↦ (Finset.mem_filter.mp (hΓ'.1 hx')).1, fun p hp ↦ ?_⟩, Finset.mem_insert_self γ Γ'⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert] at hp
      rcases hp with ⟨ha | ha, hb | hb, hne⟩
      · exact absurd (ha.trans hb.symm) hne
      · exact ha ▸ (Finset.mem_filter.mp (hΓ'.1 hb)).2.2
      · exact fun hc ↦ (Finset.mem_filter.mp (hΓ'.1 ha)).2.2 (hsymm.symm _ _ (hb ▸ hc))
      · exact hΓ'.2 p (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)
    · intro Γ₁ h₁ Γ₂ h₂ heq; simp only [Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
      have h1 : γ ∉ Γ₁ := fun h ↦ (Finset.mem_filter.mp (h₁.1 h)).2.1 rfl
      have h2 : γ ∉ Γ₂ := fun h ↦ (Finset.mem_filter.mp (h₂.1 h)).2.1 rfl
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase γ) heq
    · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hΓ
      refine ⟨Γ.erase γ, ?_, Finset.insert_erase hΓ.2⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx ↦ ?_, fun p hp ↦ hΓ.1.2 p ?_⟩
      · rw [Finset.mem_erase] at hx
        exact Finset.mem_filter.mpr ⟨hΓ.1.1 hx.2, hx.1, fun hc ↦
          hΓ.1.2 (γ, x) (Finset.mem_offDiag.mpr ⟨hΓ.2, hx.2, hx.1.symm⟩) hc⟩
      · simp only [Finset.mem_offDiag, Finset.mem_erase] at hp ⊢; exact ⟨hp.1.2, hp.2.1.2, hp.2.2⟩
    · intro Γ' hΓ'; simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ'
      rw [Finset.prod_insert fun h ↦ (Finset.mem_filter.mp (hΓ'.1 h)).2.1 rfl]

/-- Multiplicativity of `polymerPartitionZ` across disjoint mutually compatible polymer sets. -/
theorem polymerPartitionZ_union_of_compat {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (hsymm : Std.Symm incompat) (w : P → ℂ)
    {S₁ S₂ : Finset P} (hdisj : Disjoint S₁ S₂)
    (hcompat : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ incompat x y) :
    polymerPartitionZ incompat w (S₁ ∪ S₂) =
      polymerPartitionZ incompat w S₁ * polymerPartitionZ incompat w S₂ := by
  rw [polymerPartitionZ, polymerPartitionZ, polymerPartitionZ, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨Γ₁, Γ₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    refine ⟨Finset.union_subset_union hp.1.1 hp.2.1, fun p hp' ↦ ?_⟩
    simp only [Finset.mem_offDiag, Finset.mem_union] at hp'
    rcases hp' with ⟨ha1 | ha2, hb1 | hb2, hne⟩
    · exact hp.1.2 p (Finset.mem_offDiag.mpr ⟨ha1, hb1, hne⟩)
    · exact hcompat _ (hp.1.1 ha1) _ (hp.2.1 hb2)
    · exact fun hc ↦ hcompat _ (hp.1.1 hb1) _ (hp.2.1 ha2) (hsymm.symm _ _ hc)
    · exact hp.2.2 p (Finset.mem_offDiag.mpr ⟨ha2, hb2, hne⟩)
  · intro ⟨Γ₁, Γ₂⟩ h₁ ⟨Γ₁', Γ₂'⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    have e1 := congrArg (· ∩ S₁) heq; have e2 := congrArg (· ∩ S₂) heq
    simp only [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right h₁.2.1).symm,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right h₂.2.1).symm,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h₁.1.1),
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h₂.1.1),
      Finset.inter_eq_left.mpr h₁.1.1, Finset.inter_eq_left.mpr h₂.1.1,
      Finset.inter_eq_left.mpr h₁.2.1, Finset.inter_eq_left.mpr h₂.2.1,
      Finset.union_empty, Finset.empty_union] at e1 e2
    exact Prod.ext e1 e2
  · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ
    refine ⟨(Γ ∩ S₁, Γ ∩ S₂), ?_, by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hΓ.1]⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.inter_subset_right, fun p hp ↦ hΓ.2 p ?_⟩,
      ⟨Finset.inter_subset_right, fun p hp ↦ hΓ.2 p ?_⟩⟩ <;>
    · simp only [Finset.mem_offDiag, Finset.mem_inter] at hp ⊢; exact ⟨hp.1.1, hp.2.1.1, hp.2.2⟩
  · intro ⟨Γ₁, Γ₂⟩ hp; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    exact (Finset.prod_union (hdisj.mono hp.1.1 hp.2.1)).symm

/-! ### 2. Kotecký–Preiss / Ueltschi inductive ratio and spatial-decay bounds -/

private lemma one_sub_half_inv_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x / 2)⁻¹ ≤ Real.exp x := by
  have hpos : 0 < 1 - x / 2 := by linarith
  exact (inv_le_iff_one_le_mul₀' hpos).mpr
    ((show 1 ≤ (1 - x / 2) * (1 + x) by nlinarith [hx0, hx1]).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hpos.le))

private lemma half_div_one_sub_half_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (x / 2) / (1 - x / 2) ≤ 2 * x := (div_le_iff₀ (by linarith)).mpr (by nlinarith)

private lemma ratio_erase_finset_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (w : P → ℂ) (a : P → ℝ) {T : Finset P}
    (hZ : ∀ U ⊆ T, polymerPartitionZ incompat w U ≠ 0)
    (hratio : ∀ U ⊆ T, ∀ η ∈ U,
      ‖polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U‖ ≤
        Real.exp (a η)) :
    ∀ K ⊆ T, ‖polymerPartitionZ incompat w (T \ K) / polymerPartitionZ incompat w T‖ ≤
        Real.exp (∑ η ∈ K, a η) := by
  intro K; induction K using Finset.induction_on with
  | empty => intro _; simp [hZ T Subset.rfl]
  | insert η K₀ hη ih =>
      intro hsub; have hK₀ := Subset.trans (Finset.subset_insert _ _) hsub
      have hη_mem := Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self _ _), hη⟩
      have hsdiff : T \ insert η K₀ = (T \ K₀).erase η := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsdiff, ← div_mul_div_cancel₀ (a := polymerPartitionZ incompat w ((T \ K₀).erase η))
        (hZ (T \ K₀) Finset.sdiff_subset), norm_mul, Finset.sum_insert hη, Real.exp_add]
      exact mul_le_mul (hratio (T \ K₀) Finset.sdiff_subset η hη_mem) (ih hK₀)
        (norm_nonneg _) (Real.exp_pos _).le

private lemma ratio_erase_finset_diff_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (w : P → ℂ) (a d : P → ℝ) {T B K₀ : Finset P}
    (ha0 : ∀ η ∈ T, 0 ≤ a η) (hZ : ∀ U ⊆ T, polymerPartitionZ incompat w U ≠ 0)
    (hZB : ∀ U ⊆ T, polymerPartitionZ incompat w (U \ B) ≠ 0)
    (hratio : ∀ U ⊆ T, ∀ η ∈ U,
      ‖polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U‖ ≤
        Real.exp (a η))
    (hratioB : ∀ U ⊆ T, ∀ η ∈ U \ B,
      ‖polymerPartitionZ incompat w ((U \ B).erase η) / polymerPartitionZ incompat w (U \ B)‖ ≤
        Real.exp (a η)) (hK₀ : K₀ ⊆ T)
    (hdiff : ∀ U ⊆ T, ∀ η ∈ K₀, η ∈ U →
      ‖polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U -
        (if η ∈ B then (1 : ℂ) else polymerPartitionZ incompat w ((U \ B).erase η) /
          polymerPartitionZ incompat w (U \ B))‖ ≤ 2 * a η * Real.exp (-d η)) :
    ∀ K ⊆ K₀, ‖polymerPartitionZ incompat w (T \ K) / polymerPartitionZ incompat w T -
        polymerPartitionZ incompat w ((T \ B) \ K) / polymerPartitionZ incompat w (T \ B)‖ ≤
        2 * Real.exp (∑ η ∈ K, a η) * ∑ η ∈ K, a η * Real.exp (-d η) := by
  intro K; induction K using Finset.induction_on with
  | empty => intro _; simp [hZ T Subset.rfl, hZB T Subset.rfl]
  | insert η K' hη ih =>
      intro hsub; have hK' := Subset.trans (Finset.subset_insert _ _) hsub
      have hηK₀ := hsub (Finset.mem_insert_self _ _)
      have hηT := hK₀ hηK₀; have hηS₀ := Finset.mem_sdiff.mpr ⟨hηT, hη⟩
      have hZ₀ := hZ (T \ K') Finset.sdiff_subset; have hZB₀ := hZB (T \ K') Finset.sdiff_subset
      have hZTB_eq : (T \ B) \ K' = (T \ K') \ B := by ext x; simp only [Finset.mem_sdiff]; tauto
      let r := polymerPartitionZ incompat w ((T \ K').erase η) /
        polymerPartitionZ incompat w (T \ K')
      let p := polymerPartitionZ incompat w (T \ K') / polymerPartitionZ incompat w T
      let r' : ℂ := if η ∈ B then (1 : ℂ) else polymerPartitionZ incompat w
        (((T \ K') \ B).erase η) / polymerPartitionZ incompat w ((T \ K') \ B)
      let p' := polymerPartitionZ incompat w ((T \ B) \ K') / polymerPartitionZ incompat w (T \ B)
      have hLHS : polymerPartitionZ incompat w (T \ insert η K') /
          polymerPartitionZ incompat w T = r * p := by
        have hs : T \ insert η K' = (T \ K').erase η := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hs]; dsimp [r, p]; rw [div_mul_div_cancel₀ hZ₀]
      have hRHS : polymerPartitionZ incompat w ((T \ B) \ insert η K') /
          polymerPartitionZ incompat w (T \ B) = r' * p' := by
        by_cases hηB : η ∈ B
        · have hs : (T \ B) \ insert η K' = (T \ B) \ K' := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hx ↦ h2 (Or.inr hx)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun e ↦ h1.2 (e ▸ hηB)) h2⟩⟩
          rw [hs]; dsimp [r', p']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hηB h, one_mul]
        · have hs : (T \ B) \ insert η K' = ((T \ K') \ B).erase η := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hs]; dsimp [r', p']
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hηB, hZTB_eq, div_mul_div_cancel₀ hZB₀]
      have hdiff_b := hdiff (T \ K') Finset.sdiff_subset η hηK₀ hηS₀
      have hp_b := ratio_erase_finset_le incompat w a hZ hratio K' (Subset.trans hK' hK₀)
      have hr'_b : ‖r'‖ ≤ Real.exp (a η) := by
        by_cases hηB : η ∈ B
        · dsimp [r']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hηB h, norm_one]
          exact Real.one_le_exp (ha0 η hηT)
        · dsimp [r']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hηB]
          exact hratioB (T \ K') Finset.sdiff_subset η (Finset.mem_sdiff.mpr ⟨hηS₀, hηB⟩)
      have hexp_m := Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha0 η hηT) :
        ∑ x ∈ K', a x ≤ a η + ∑ x ∈ K', a x)
      rw [hLHS, hRHS, show r * p - r' * p' = (r - r') * p + r' * (p - p') by ring]
      have hstep1 : ‖(r - r') * p + r' * (p - p')‖ ≤
          (2 * a η * Real.exp (-d η)) * Real.exp (∑ x ∈ K', a x) + Real.exp (a η) *
            (2 * Real.exp (∑ x ∈ K', a x) * ∑ x ∈ K', a x * Real.exp (-d x)) :=
        ((norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])).trans <| add_le_add
          (mul_le_mul hdiff_b hp_b (norm_nonneg _)
            (by positivity [ha0 η hηT, Real.exp_pos (-d η)]))
          (mul_le_mul hr'_b (ih hK') (norm_nonneg _) (Real.exp_pos _).le)
      have h1 := mul_le_mul_of_nonneg_left hexp_m
        (show 0 ≤ 2 * a η * Real.exp (-d η) by positivity [ha0 η hηT, Real.exp_pos (-d η)])
      have h2 : Real.exp (a η) * (2 * Real.exp (∑ x ∈ K', a x) * ∑ x ∈ K', a x * Real.exp (-d x)) =
          2 * Real.exp (a η + ∑ x ∈ K', a x) * ∑ x ∈ K', a x * Real.exp (-d x) := by
        rw [Real.exp_add]; ring
      rw [Finset.sum_insert hη, Finset.sum_insert hη]; linarith

/-- Kotecký–Preiss / Ueltschi inductive nonvanishing and ratio bounds for finite complex-weight
polymer partition functions. -/
theorem polymerPartitionZ_ratio_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (hsymm : Std.Symm incompat) (w : P → ℂ) (a : P → ℝ)
    (S : Finset P) (ha0 : ∀ γ ∈ S, 0 ≤ a γ) (ha1 : ∀ γ ∈ S, a γ ≤ 1 / 2)
    (hkp : ∀ γ ∈ S,
      ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) ≤ a γ / 2) :
    ∀ S' ⊆ S, polymerPartitionZ incompat w S' ≠ 0 ∧
      ∀ γ ∈ S',
        ‖polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S'‖ ≤
          Real.exp (a γ) ∧
        ‖1 - polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S'‖ ≤
          2 * a γ := by
  intro S'; induction S' using Finset.strongInduction with
  | H S' ih =>
    intro hS'S
    have hstep : ∀ γ ∈ S', polymerPartitionZ incompat w S' ≠ 0 ∧
        ‖polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S'‖ ≤
          Real.exp (a γ) ∧
        ‖1 - polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S'‖ ≤
          2 * a γ := by
      intro γ hγ
      let T := S'.erase γ; let N := S'.filter (fun η ↦ η ≠ γ ∧ incompat γ η)
      let M := S'.filter (fun η ↦ η ≠ γ ∧ ¬ incompat γ η)
      have hT_sub_S : T ⊆ S := Subset.trans (Finset.erase_subset γ S') hS'S
      have hT_ssub : T ⊂ S' := Finset.erase_ssubset hγ
      have hIH : ∀ U ⊆ T, polymerPartitionZ incompat w U ≠ 0 ∧ ∀ η ∈ U,
          ‖polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U‖ ≤
            Real.exp (a η) ∧
          ‖1 - polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U‖ ≤
            2 * a η := fun U hUT ↦
        ih U (Finset.ssubset_of_subset_of_ssubset hUT hT_ssub) (Subset.trans hUT hT_sub_S)
      have hNT : N ⊆ T := fun η hη ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hη).2.1, (Finset.mem_filter.mp hη).1⟩
      have hMT : M = T \ N := by
        ext η; simp only [M, T, N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hM_ratio := hMT ▸ ratio_erase_finset_le incompat w a
        (fun U hUT ↦ (hIH U hUT).1) (fun U hUT η hηU ↦ ((hIH U hUT).2 η hηU).1) N hNT
      have hZT := (hIH T Subset.rfl).1
      let z := w γ * polymerPartitionZ incompat w M / polymerPartitionZ incompat w T
      have hZ_fac : polymerPartitionZ incompat w S' = (1 + z) * polymerPartitionZ incompat w T := by
        dsimp [z]
        rw [add_mul, one_mul, div_mul_cancel₀ _ hZT, ← polymerPartitionZ_eq_add incompat hsymm w hγ]
      have hN_sub : N ⊆ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η) := fun η hη ↦
        Finset.mem_filter.mpr ⟨hS'S (Finset.mem_filter.mp hη).1, (Finset.mem_filter.mp hη).2⟩
      have hsum_N := Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun η hη _ ↦
        ha0 η (Finset.mem_filter.mp hη).1
      have hz_norm : ‖z‖ ≤ a γ / 2 := calc
        ‖z‖ = ‖w γ‖ * ‖polymerPartitionZ incompat w M / polymerPartitionZ incompat w T‖ := by
            dsimp [z]; rw [mul_div_assoc, norm_mul]
        _ ≤ ‖w γ‖ * Real.exp (∑ η ∈ N, a η) := mul_le_mul_of_nonneg_left hM_ratio (norm_nonneg _)
        _ ≤ ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_N) (norm_nonneg _)
        _ ≤ a γ / 2 := hkp γ (hS'S hγ)
      have haγ0 := ha0 γ (hS'S hγ); have haγ1 := ha1 γ (hS'S hγ)
      have hone_z : 1 - a γ / 2 ≤ ‖1 + z‖ := by
        have htri : (1 : ℝ) ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
        linarith
      have hpos_low : 0 < 1 - a γ / 2 := by linarith
      have hone_z_ne : (1 : ℂ) + z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hone_z; linarith
      have hratio_eq :
          polymerPartitionZ incompat w T / polymerPartitionZ incompat w S' = (1 + z)⁻¹ := by
        rw [hZ_fac, div_mul_eq_div_div, div_right_comm, div_self hZT, one_div]
      refine ⟨hZ_fac ▸ mul_ne_zero hone_z_ne hZT, ?_, ?_⟩
      · rw [hratio_eq, norm_inv]
        exact (inv_anti₀ hpos_low hone_z).trans (one_sub_half_inv_le_exp haγ0 haγ1)
      · have hdiff_eq : 1 - polymerPartitionZ incompat w T / polymerPartitionZ incompat w S' =
            z / (1 + z) := by rw [hratio_eq]; field_simp [hone_z_ne]; ring
        rw [hdiff_eq, norm_div]
        exact (div_le_div₀ (by linarith) hz_norm hpos_low hone_z).trans
          (half_div_one_sub_half_le haγ0 haγ1)
    rcases S'.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
    · simp
    · exact ⟨(hstep γ₀ hγ₀).1, fun γ hγ ↦ (hstep γ hγ).2⟩

/-- Inductive spatial-decay bound on the difference between single-polymer partition-function
ratios on `S'` and `S' \ B` for any polymer `γ ∈ S' \ B`. -/
theorem polymerPartitionZ_ratio_diff_le {P : Type*} [DecidableEq P] (incompat : P → P → Prop)
    [DecidableRel incompat] (hsymm : Std.Symm incompat) (w : P → ℂ) (a : P → ℝ)
    (S B : Finset P) (d cost : P → ℝ)
    (ha0 : ∀ γ ∈ S, 0 ≤ a γ) (ha1 : ∀ γ ∈ S, a γ ≤ 1 / 2)
    (hkp : ∀ γ ∈ S,
      ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) ≤ a γ / 2)
    (_hcost0 : ∀ γ ∈ S, 0 ≤ cost γ) (hdB : ∀ η ∈ B, d η ≤ 0)
    (hdtri : ∀ γ ∈ S, ∀ η ∈ S, η ≠ γ → incompat γ η → d γ ≤ cost γ + cost η + d η)
    (hdecay : ∀ γ ∈ S,
      Real.exp (2 * a γ + cost γ) * ‖w γ‖ *
        Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) *
        (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η * Real.exp (cost η)) ≤ a γ) :
    ∀ S' ⊆ S, ∀ γ ∈ S' \ B,
      ‖polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S' -
        polymerPartitionZ incompat w ((S' \ B).erase γ) /
          polymerPartitionZ incompat w (S' \ B)‖ ≤ 2 * a γ * Real.exp (-d γ) := by
  have hbase := polymerPartitionZ_ratio_le incompat hsymm w a S ha0 ha1 hkp
  intro S'; induction S' using Finset.strongInduction with
  | H S' ih =>
    intro hS'S γ hγ; rcases Finset.mem_sdiff.mp hγ with ⟨hγS', hγB⟩
    have hγSB : γ ∈ S' \ B := Finset.mem_sdiff.mpr ⟨hγS', hγB⟩
    let T := S'.erase γ; let N := S'.filter (fun η ↦ η ≠ γ ∧ incompat γ η)
    let M := S'.filter (fun η ↦ η ≠ γ ∧ ¬ incompat γ η)
    have hT_sub_S : T ⊆ S := Subset.trans (Finset.erase_subset γ S') hS'S
    have hT_ssub : T ⊂ S' := Finset.erase_ssubset hγS'
    have hNT : N ⊆ T := fun η hη ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hη).2.1, (Finset.mem_filter.mp hη).1⟩
    have hdiff_sub : ∀ U ⊆ T, ∀ η ∈ N, η ∈ U →
        ‖polymerPartitionZ incompat w (U.erase η) / polymerPartitionZ incompat w U -
          (if η ∈ B then (1 : ℂ) else polymerPartitionZ incompat w ((U \ B).erase η) /
            polymerPartitionZ incompat w (U \ B))‖ ≤ 2 * a η * Real.exp (-d η) := by
      intro U hUT η _ hηU; by_cases hηB : η ∈ B
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hηB h]
        have h1 := ((hbase U (Subset.trans hUT hT_sub_S)).2 η hηU).2; rw [norm_sub_rev] at h1
        exact h1.trans (le_mul_of_one_le_right
          (mul_nonneg zero_le_two (ha0 η (hT_sub_S (hUT hηU))))
          (Real.one_le_exp (neg_nonneg.mpr (hdB η hηB))))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hηB]
        exact ih U (Finset.ssubset_of_subset_of_ssubset hUT hT_ssub)
          (Subset.trans hUT hT_sub_S) η (Finset.mem_sdiff.mpr ⟨hηU, hηB⟩)
    have hMT : M = T \ N := by
      ext η; simp only [M, T, N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hMBT : (S' \ B).filter (fun η ↦ η ≠ γ ∧ ¬ incompat γ η) = (T \ B) \ N := by
      ext η; simp only [T, N, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hTB_eq : (S' \ B).erase γ = T \ B := by
      ext η; simp only [T, Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hM_diff : ‖polymerPartitionZ incompat w M / polymerPartitionZ incompat w T -
        polymerPartitionZ incompat w ((S' \ B).filter fun η ↦ η ≠ γ ∧ ¬ incompat γ η) /
          polymerPartitionZ incompat w ((S' \ B).erase γ)‖ ≤
        2 * Real.exp (∑ η ∈ N, a η) * ∑ η ∈ N, a η * Real.exp (-d η) := by
      rw [hMT, hMBT, hTB_eq]
      exact ratio_erase_finset_diff_le incompat w a d (fun η hη ↦ ha0 η (hT_sub_S hη))
        (fun U hUT ↦ (hbase U (Subset.trans hUT hT_sub_S)).1)
        (fun U hUT ↦ (hbase (U \ B) (Subset.trans Finset.sdiff_subset
          (Subset.trans hUT hT_sub_S))).1)
        (fun U hUT η hηU ↦ ((hbase U (Subset.trans hUT hT_sub_S)).2 η hηU).1)
        (fun U hUT η hηUB ↦ ((hbase (U \ B) (Subset.trans Finset.sdiff_subset
          (Subset.trans hUT hT_sub_S))).2 η hηUB).1) hNT hdiff_sub N Subset.rfl
    let R := polymerPartitionZ incompat w (S'.erase γ) / polymerPartitionZ incompat w S'
    let R' := polymerPartitionZ incompat w ((S' \ B).erase γ) /
      polymerPartitionZ incompat w (S' \ B)
    have hZT_ne := (hbase T hT_sub_S).1
    have hZTB_ne := (hbase ((S' \ B).erase γ)
      (Subset.trans (Finset.erase_subset γ _) (Subset.trans Finset.sdiff_subset hS'S))).1
    have hR_ne : R ≠ 0 := div_ne_zero hZT_ne (hbase S' hS'S).1
    have hR'_ne : R' ≠ 0 :=
      div_ne_zero hZTB_ne (hbase (S' \ B) (Subset.trans Finset.sdiff_subset hS'S)).1
    have hinv_diff : R'⁻¹ - R⁻¹ = w γ *
        (polymerPartitionZ incompat w ((S' \ B).filter fun η ↦ η ≠ γ ∧ ¬ incompat γ η) /
          polymerPartitionZ incompat w ((S' \ B).erase γ) -
        polymerPartitionZ incompat w M / polymerPartitionZ incompat w T) := by
      have h1 : R⁻¹ = 1 + w γ * (polymerPartitionZ incompat w M / polymerPartitionZ incompat w T) :=
        by dsimp [R, T, M]; rw [inv_div, polymerPartitionZ_eq_add incompat hsymm w hγS',
          add_div, div_self hZT_ne, mul_div_assoc]
      have h2 : R'⁻¹ = 1 + w γ *
          (polymerPartitionZ incompat w ((S' \ B).filter fun η ↦ η ≠ γ ∧ ¬ incompat γ η) /
            polymerPartitionZ incompat w ((S' \ B).erase γ)) := by
        dsimp [R']
        rw [inv_div, polymerPartitionZ_eq_add incompat hsymm w hγSB, add_div, div_self hZTB_ne,
          mul_div_assoc]
      rw [h1, h2]; ring
    have hN_sub : N ⊆ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η) := fun η hη ↦
      Finset.mem_filter.mpr ⟨hS'S (Finset.mem_filter.mp hη).1, (Finset.mem_filter.mp hη).2⟩
    have hsum_N := Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun η hη _ ↦
      ha0 η (Finset.mem_filter.mp hη).1
    have hsum_N_cost := Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun η hη _ ↦
      mul_nonneg (ha0 η (Finset.mem_filter.mp hη).1) (Real.exp_pos (cost η)).le
    have hdtri_sum : ∑ η ∈ N, a η * Real.exp (-d η) ≤
        Real.exp (cost γ) * Real.exp (-d γ) * ∑ η ∈ N, a η * Real.exp (cost η) := by
      rw [← Real.exp_add, Finset.mul_sum]; refine Finset.sum_le_sum fun η hη ↦ ?_
      rw [Finset.mem_filter] at hη
      have hexp : Real.exp (-d η) ≤ Real.exp (cost γ + -d γ) * Real.exp (cost η) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          linarith [hdtri γ (hS'S hγS') η (hS'S hη.1) hη.2.1 hη.2.2])
      calc a η * Real.exp (-d η)
          ≤ a η * (Real.exp (cost γ + -d γ) * Real.exp (cost η)) :=
            mul_le_mul_of_nonneg_left hexp (ha0 η (hS'S hη.1))
        _ = Real.exp (cost γ + -d γ) * (a η * Real.exp (cost η)) := by ring
    have hdecay_N : Real.exp (2 * a γ + cost γ) * ‖w γ‖ * Real.exp (∑ η ∈ N, a η) *
        (∑ η ∈ N, a η * Real.exp (cost η)) ≤ a γ :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_N)
        (by positivity [Real.exp_pos (2 * a γ + cost γ), norm_nonneg (w γ)])) hsum_N_cost
        (Finset.sum_nonneg fun η hη ↦ mul_nonneg
          (ha0 η (hS'S (Finset.mem_filter.mp hη).1)) (Real.exp_pos _).le)
        (by positivity [Real.exp_pos (2 * a γ + cost γ), norm_nonneg (w γ),
          Real.exp_pos (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η)])).trans
        (hdecay γ (hS'S hγS'))
    rw [show R - R' = R * R' * (R'⁻¹ - R⁻¹) by
      rw [inv_eq_one_div, inv_eq_one_div]; field_simp [hR_ne, hR'_ne],
      hinv_diff, norm_mul, norm_mul, norm_mul, norm_sub_rev]
    have h1 := mul_le_mul (mul_le_mul ((hbase S' hS'S).2 γ hγS').1
      ((hbase (S' \ B) (Subset.trans Finset.sdiff_subset hS'S)).2 γ hγSB).1
      (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hM_diff (norm_nonneg _))
      (mul_nonneg (norm_nonneg (w γ)) (norm_nonneg (_ : ℂ)))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have h2 : Real.exp (a γ) * Real.exp (a γ) *
        (‖w γ‖ * (2 * Real.exp (∑ η ∈ N, a η) * ∑ η ∈ N, a η * Real.exp (-d η))) ≤
        Real.exp (a γ) * Real.exp (a γ) * (‖w γ‖ * (2 * Real.exp (∑ η ∈ N, a η) *
          (Real.exp (cost γ) * Real.exp (-d γ) * ∑ η ∈ N, a η * Real.exp (cost η)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdtri_sum (by positivity)) (norm_nonneg _)) (by positivity)
    have h3 : Real.exp (a γ) * Real.exp (a γ) * (‖w γ‖ * (2 * Real.exp (∑ η ∈ N, a η) *
        (Real.exp (cost γ) * Real.exp (-d γ) * ∑ η ∈ N, a η * Real.exp (cost η)))) =
        2 * (Real.exp (2 * a γ + cost γ) * ‖w γ‖ * Real.exp (∑ η ∈ N, a η) *
          (∑ η ∈ N, a η * Real.exp (cost η))) * Real.exp (-d γ) := by
      rw [show 2 * a γ + cost γ = a γ + a γ + cost γ by ring, Real.exp_add, Real.exp_add]; ring
    exact (h1.trans (h2.trans_eq h3)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay_N zero_le_two)
        (Real.exp_pos _).le)

/-- Multi-polymer spatial-decay bound obtained by telescoping single-polymer ratio differences
over any subset `A ⊆ S \ B`. -/
theorem polymerPartitionZ_erase_finset_ratio_diff_le {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat] (hsymm : Std.Symm incompat)
    (w : P → ℂ) (a : P → ℝ) (S B : Finset P) (d cost : P → ℝ)
    (ha0 : ∀ γ ∈ S, 0 ≤ a γ) (ha1 : ∀ γ ∈ S, a γ ≤ 1 / 2)
    (hkp : ∀ γ ∈ S,
      ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) ≤ a γ / 2)
    (hcost0 : ∀ γ ∈ S, 0 ≤ cost γ) (hdB : ∀ η ∈ B, d η ≤ 0)
    (hdtri : ∀ γ ∈ S, ∀ η ∈ S, η ≠ γ → incompat γ η → d γ ≤ cost γ + cost η + d η)
    (hdecay : ∀ γ ∈ S,
      Real.exp (2 * a γ + cost γ) * ‖w γ‖ *
        Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) *
        (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η * Real.exp (cost η)) ≤ a γ)
    {A : Finset P} (hA : A ⊆ S \ B) :
    ‖polymerPartitionZ incompat w (S \ A) / polymerPartitionZ incompat w S -
      polymerPartitionZ incompat w ((S \ B) \ A) / polymerPartitionZ incompat w (S \ B)‖ ≤
      2 * Real.exp (∑ γ ∈ A, a γ) * ∑ γ ∈ A, a γ * Real.exp (-d γ) := by
  have hbase := polymerPartitionZ_ratio_le incompat hsymm w a S ha0 ha1 hkp
  have hdiff := polymerPartitionZ_ratio_diff_le incompat hsymm w a S B d cost
    ha0 ha1 hkp hcost0 hdB hdtri hdecay
  refine ratio_erase_finset_diff_le incompat w a d ha0
    (fun U hUS ↦ (hbase U hUS).1)
    (fun U hUS ↦ (hbase (U \ B) (Subset.trans Finset.sdiff_subset hUS)).1)
    (fun U hUS η hηU ↦ ((hbase U hUS).2 η hηU).1)
    (fun U hUS η hηUB ↦ ((hbase (U \ B) (Subset.trans Finset.sdiff_subset hUS)).2 η hηUB).1)
    (Subset.trans hA Finset.sdiff_subset) (fun U hUS η hηA hηU ↦ ?_) A Subset.rfl
  have hηB : η ∉ B := (Finset.mem_sdiff.mp (hA hηA)).2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hηB]
  exact hdiff U hUS η (Finset.mem_sdiff.mpr ⟨hηU, hηB⟩)

/-! ### 3. Connected-cluster tree-sum inequality -/

private lemma exists_adj_root_of_connected {E : Type*} [DecidableEq E] {G : SimpleGraph E}
    {Γ : Finset E} {e : E} (he : e ∈ Γ) (hconn : (G.induce (Γ : Set E)).Connected)
    (c : (G.induce ((Γ.erase e : Finset E) : Set E)).ConnectedComponent) :
    ∃ v : (Γ.erase e : Set E), v ∈ c.supp ∧ G.Adj e v.1 := by
  classical
  rcases c.exists_rep with ⟨w, hw⟩
  rcases hconn ⟨w.1, (Finset.mem_erase.mp w.2).2⟩ ⟨e, he⟩ with ⟨p⟩
  have key : ∀ {x y : (Γ : Set E)} (q : (G.induce (Γ : Set E)).Walk x y),
      y.1 = e → ∀ (hxne : x.1 ≠ e), ∃ v : (Γ.erase e : Set E),
        (G.induce ((Γ.erase e : Finset E) : Set E)).Reachable
          ⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩ v ∧ G.Adj v.1 e := by
    intro x y q hy_eq; induction q with
    | nil => intro hxne; exact absurd hy_eq hxne
    | @cons x y z hadj q ih =>
        intro hxne; by_cases hy : y.1 = e
        · exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩, SimpleGraph.Reachable.refl _,
            by simpa [hy] using hadj⟩
        · rcases ih hy_eq hy with ⟨v, hreach, hadj_v⟩
          have hadj' : (G.induce ((Γ.erase e : Finset E) : Set E)).Adj
              ⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hadj
          exact ⟨v, hadj'.reachable.trans hreach, hadj_v⟩
  rcases key p rfl (Finset.mem_erase.mp w.2).1 with ⟨v, hreach, hadj⟩
  exact ⟨v, by change Quot.mk _ v = c; rw [← hw]; exact Quot.sound hreach.symm, hadj.symm⟩

private lemma connected_induce_component_image {E : Type*} [DecidableEq E] {G : SimpleGraph E}
    {S : Finset E} (c : (G.induce (S : Set E)).ConnectedComponent)
    [DecidablePred fun v : S ↦ v ∈ c.supp] :
    (G.induce (((S.attach.filter fun v ↦ v ∈ c.supp).image Subtype.val : Finset E) :
      Set E)).Connected := by
  let H := G.induce (S : Set E)
  let Γc : Finset E := (S.attach.filter fun v ↦ v ∈ c.supp).image Subtype.val
  rcases c.exists_rep with ⟨w, hw⟩
  have : Nonempty (Γc : Set E) := ⟨⟨w.1, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
    ⟨Finset.mem_attach _ _, (SimpleGraph.ConnectedComponent.mem_supp_iff c w).mpr hw⟩, rfl⟩⟩⟩
  change (G.induce (Γc : Set E)).Connected; refine ⟨fun a b ↦ ?_⟩
  rcases Finset.mem_image.mp a.2 with ⟨a', ha', ha_eq⟩
  rcases Finset.mem_image.mp b.2 with ⟨b', hb', hb_eq⟩
  have ha_supp : a' ∈ c.supp := (Finset.mem_filter.mp ha').2
  have hb_supp : b' ∈ c.supp := (Finset.mem_filter.mp hb').2
  rcases (SimpleGraph.ConnectedComponent.eq.mp (((SimpleGraph.ConnectedComponent.mem_supp_iff
    c a').mp ha_supp).trans ((SimpleGraph.ConnectedComponent.mem_supp_iff c b').mp
      hb_supp).symm) : H.Reachable a' b') with ⟨p⟩
  have hwalk : ∀ {x y : S} (q : H.Walk x y) (hx : x ∈ c.supp) (hxΓ : x.1 ∈ Γc) (hyΓ : y.1 ∈ Γc),
      (G.induce (Γc : Set E)).Reachable ⟨x.1, hxΓ⟩ ⟨y.1, hyΓ⟩ := by
    intro x y q; induction q with
    | nil => intro _ hxΓ hyΓ; exact SimpleGraph.Reachable.refl _
    | @cons x z y hadj q ih =>
        intro hx hxΓ hyΓ
        have hz : z ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c z).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx))
        have hzΓ : z.1 ∈ Γc :=
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hz⟩, rfl⟩
        have hadj' : (G.induce (Γc : Set E)).Adj ⟨x.1, hxΓ⟩ ⟨z.1, hzΓ⟩ := hadj
        exact hadj'.reachable.trans (ih hz hzΓ hyΓ)
  simpa [ha_eq, hb_eq] using hwalk p ha_supp (ha_eq.symm ▸ a.2) (hb_eq.symm ▸ b.2)

private lemma connectedFinset_component_tuple {E : Type*} [DecidableEq E] (adj : E → E → Prop)
    [DecidableRel adj] (hsymm : Std.Symm adj) (wt : E → ℝ) (U : Finset E) {n : ℕ} {e : E}
    {Γ : Finset E} (hΓU : Γ ⊆ U) (heΓ : e ∈ Γ) (hcardΓ : Γ.card ≤ n + 1)
    (hconnΓ : ((SimpleGraph.fromRel adj).induce (Γ : Set E)).Connected) :
    ∃ p ∈ (U.filter (fun e' ↦ e' ≠ e ∧ adj e e')).pi (fun x ↦ insert ∅
      (U.powerset.filter (fun (C : Finset E) ↦
        x ∈ C ∧ C.card ≤ n ∧ ((SimpleGraph.fromRel adj).induce (C : Set E)).Connected))),
      insert e ((U.filter (fun e' ↦ e' ≠ e ∧ adj e e')).attach.biUnion fun x ↦ p x.1 x.2) = Γ ∧
      ∏ y ∈ Γ, wt y = wt e *
        ∏ x ∈ (U.filter (fun e' ↦ e' ≠ e ∧ adj e e')).attach, ∏ y ∈ p x.1 x.2, wt y := by
  classical
  let G := SimpleGraph.fromRel adj; let nbr := U.filter (fun e' ↦ e' ≠ e ∧ adj e e')
  let H := G.induce ((Γ.erase e : Finset E) : Set E)
  let comp (c : H.ConnectedComponent) : Finset E :=
    ((Γ.erase e).attach.filter fun v ↦ v ∈ c.supp).image Subtype.val
  have hrep : ∀ c : H.ConnectedComponent, ∃ v : (Γ.erase e : Set E), v ∈ c.supp ∧ v.1 ∈ nbr := by
    intro c; rcases exists_adj_root_of_connected heΓ hconnΓ c with ⟨v, hvc, hadj⟩
    refine ⟨v, hvc, Finset.mem_filter.mpr ⟨hΓU (Finset.erase_subset e Γ v.2),
      ((SimpleGraph.fromRel_adj adj e v.1).mp hadj).1.symm,
      ((SimpleGraph.fromRel_adj adj e v.1).mp hadj).2.elim id (fun h ↦ hsymm.symm _ _ h)⟩⟩
  let rep (c : H.ConnectedComponent) : E := (hrep c).choose.1
  have hrep_mem : ∀ c, rep c ∈ comp c := fun c ↦ Finset.mem_image.mpr
    ⟨(hrep c).choose, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hrep c).choose_spec.1⟩, rfl⟩
  have hrep_nbr : ∀ c, rep c ∈ nbr := fun c ↦ (hrep c).choose_spec.2
  have hcomp_disj : Pairwise fun c₁ c₂ ↦ Disjoint (comp c₁) (comp c₂) := by
    intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨v₁, hv1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨v₂, hv2, hv_eq⟩
    exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ v₁).mp
      (Finset.mem_filter.mp hv1).2).symm.trans (Subtype.ext hv_eq.symm ▸
        (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ v₂).mp (Finset.mem_filter.mp hv2).2))
  have hrep_inj : Function.Injective rep := fun c₁ c₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hcomp_disj hne) (hrep_mem c₁) (heq ▸ hrep_mem c₂)
  have hbiUnion_comp : (Finset.univ : Finset H.ConnectedComponent).biUnion comp = Γ.erase e := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, comp, Finset.mem_image,
      Finset.mem_filter]
    exact ⟨fun ⟨_, v, _, hv⟩ ↦ hv ▸ v.2, fun hx ↦ ⟨H.connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩,
      ⟨Finset.mem_attach _ _, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩, rfl⟩⟩
  let p : ∀ x ∈ nbr, Finset E := fun x _ ↦
    if h : ∃ c : H.ConnectedComponent, rep c = x then comp h.choose else ∅
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [Finset.mem_pi]; intro x hx; dsimp [p]; split_ifs with hex
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
          exact hΓU (Finset.erase_subset e Γ v.2)),
        ?_, ?_, ?_⟩)
      · have hmem := hrep_mem hex.choose; rwa [hex.choose_spec] at hmem
      · have hsub : comp hex.choose ⊆ Γ.erase e := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩; exact v.2
        have := Finset.card_erase_of_mem heΓ; exact (Finset.card_le_card hsub).trans (by omega)
      · convert connected_induce_component_image hex.choose
    · exact Finset.mem_insert_self _ _
  · have hbiUnion_p : (nbr.attach.biUnion fun x ↦ p x.1 x.2) = Γ.erase e := by
      rw [← hbiUnion_comp]; ext y
      simp only [Finset.mem_biUnion, Finset.mem_attach, Finset.mem_univ, true_and,
        Subtype.exists, p]
      refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun ⟨c, hy⟩ ↦ ⟨rep c, hrep_nbr c, ?_⟩⟩
      · split_ifs at hy with hex
        · exact ⟨hex.choose, hy⟩
        · exact absurd hy (Finset.notMem_empty y)
      · split_ifs with hex
        · rwa [hrep_inj hex.choose_spec]
        · exact absurd ⟨c, rfl⟩ hex
    rw [hbiUnion_p, Finset.insert_erase heΓ]
  · have hprod_erase : ∏ y ∈ Γ.erase e, wt y = ∏ c : H.ConnectedComponent, ∏ y ∈ comp c, wt y :=
      (congrArg (∏ y ∈ ·, wt y) hbiUnion_comp).symm.trans
        (Finset.prod_biUnion fun c₁ _ c₂ _ hne ↦ hcomp_disj hne)
    have hprod_p : ∏ x ∈ nbr.attach, ∏ y ∈ p x.1 x.2, wt y =
        ∏ c : H.ConnectedComponent, ∏ y ∈ comp c, wt y := by
      let Srep := nbr.attach.filter (fun x ↦ ∃ c : H.ConnectedComponent, rep c = x.1)
      rw [← Finset.prod_subset (Finset.filter_subset _ _) fun x _ hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
        dsimp [p]; split_ifs with hex
        · exact absurd hex hx
        · exact Finset.prod_empty]
      refine (Finset.prod_bij (fun c _ ↦ ⟨rep c, hrep_nbr c⟩)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, c, rfl⟩)
        (fun c₁ _ c₂ _ heq ↦ hrep_inj (congrArg (fun (z : {x // x ∈ nbr}) ↦ z.1) heq))
        (fun x hx ↦ by
          rcases (Finset.mem_filter.mp hx).2 with ⟨c, hc⟩
          exact ⟨c, Finset.mem_univ c, Subtype.ext hc⟩)
        (fun c _ ↦ by
          dsimp [p]; split_ifs with hex
          · rw [hrep_inj hex.choose_spec]
          · exact absurd ⟨c, rfl⟩ hex)).symm
    rw [← Finset.mul_prod_erase Γ wt heΓ, hprod_erase, hprod_p]

/-- Finite-graph connected-cluster tree-sum inequality: if nonnegative vertex weights `wt` and
bounds `b ≥ 0` satisfy `∑_{e' ∈ N_U(e)} wt(e') exp(b(e')) ≤ b(e)` for all `e ∈ U`, then for
every `n : ℕ` and `e ∈ U`, the sum of `∏ x ∈ Γ, wt x` over all connected subsets `Γ ⊆ U` of
cardinality at most `n` containing `e` is at most `wt e * Real.exp (b e)`. -/
theorem connectedFinset_weight_sum_le {E : Type*} [DecidableEq E] (adj : E → E → Prop)
    [DecidableRel adj] (hsymm : Std.Symm adj) (wt b : E → ℝ) (U : Finset E)
    (hwt : ∀ e ∈ U, 0 ≤ wt e) (hb : ∀ e ∈ U, 0 ≤ b e)
    (hsum : ∀ e ∈ U,
      ∑ e' ∈ U.filter (fun e' ↦ e' ≠ e ∧ adj e e'), wt e' * Real.exp (b e') ≤ b e) :
    ∀ (n : ℕ) (e : E), e ∈ U →
      (∑ Γ ∈ U.powerset.filter (fun (Γ : Finset E) ↦
          e ∈ Γ ∧ Γ.card ≤ n ∧ ((SimpleGraph.fromRel adj).induce (Γ : Set E)).Connected),
        ∏ x ∈ Γ, wt x) ≤ wt e * Real.exp (b e) := by
  classical
  let G := SimpleGraph.fromRel adj
  intro n; induction n with
  | zero =>
      intro e he
      have hf : (U.powerset.filter (fun (Γ : Finset E) ↦
          e ∈ Γ ∧ Γ.card ≤ 0 ∧ (G.induce (Γ : Set E)).Connected)) = ∅ := by
        ext Γ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ heΓ hcard _
        exact Finset.notMem_empty e ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)) ▸ heΓ)
      rw [hf, Finset.sum_empty]
      exact mul_nonneg (hwt e he) (zero_le_one.trans (Real.one_le_exp (hb e he)))
  | succ n ih =>
      intro e he
      let nbr := U.filter (fun e' ↦ e' ≠ e ∧ adj e e')
      let L := U.powerset.filter (fun (Γ : Finset E) ↦
        e ∈ Γ ∧ Γ.card ≤ n + 1 ∧ (G.induce (Γ : Set E)).Connected)
      let clus (x : E) : Finset (Finset E) := U.powerset.filter (fun (C : Finset E) ↦
        x ∈ C ∧ C.card ≤ n ∧ (G.induce (C : Set E)).Connected)
      let clus0 (x : E) : Finset (Finset E) := insert ∅ (clus x)
      have hspec : ∀ Γ ∈ L, _ := fun Γ hΓ ↦ by
        simp only [L, Finset.mem_filter, Finset.mem_powerset] at hΓ
        exact connectedFinset_component_tuple adj hsymm wt U hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2
      let Φ : Finset E → ∀ x ∈ nbr, Finset E := fun Γ x hx ↦
        if h : Γ ∈ L then (hspec Γ h).choose x hx else ∅
      have hΦ_eq : ∀ {Γ}, (hΓ : Γ ∈ L) → Φ Γ = (hspec Γ hΓ).choose := fun hΓ ↦
        funext fun x ↦ funext fun hx ↦ by dsimp [Φ]; split_ifs; rfl
      have hΦ_inj : Set.InjOn Φ (L : Set (Finset E)) := fun Γ₁ h₁ Γ₂ h₂ heq ↦ by
        have r1 := (hspec Γ₁ h₁).choose_spec.2.1; have r2 := (hspec Γ₂ h₂).choose_spec.2.1
        rw [← hΦ_eq h₁] at r1; rw [← hΦ_eq h₂] at r2; rw [← r1, ← r2, heq]
      have hL_sum : ∑ Γ ∈ L, ∏ y ∈ Γ, wt y =
          wt e * ∑ Γ ∈ L, ∏ x ∈ nbr.attach, ∏ y ∈ Φ Γ x.1 x.2, wt y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
        rw [hΦ_eq hΓ]; exact (hspec Γ hΓ).choose_spec.2.2
      have himage_le : ∑ Γ ∈ L, ∏ x ∈ nbr.attach, ∏ y ∈ Φ Γ x.1 x.2, wt y ≤
          ∑ p ∈ nbr.pi clus0, ∏ x ∈ nbr.attach, ∏ y ∈ p x.1 x.2, wt y := by
        rw [← Finset.sum_image (f := fun p ↦ ∏ x ∈ nbr.attach, ∏ y ∈ p x.1 x.2, wt y)
          (fun Γ₁ h₁ Γ₂ h₂ heq ↦ hΦ_inj h₁ h₂ heq)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨Γ, hΓ, rfl⟩
          rw [hΦ_eq hΓ]; convert (hspec Γ hΓ).choose_spec.1) fun p hp _ ↦
          Finset.prod_nonneg fun x _ ↦ Finset.prod_nonneg fun y hy ↦ hwt y <| by
            rcases Finset.mem_insert.mp ((Finset.mem_pi.mp hp) x.1 x.2) with h0 | hC'
            · rw [h0] at hy; exact False.elim (Finset.notMem_empty y hy)
            · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hC').1) hy
      have hfactor : ∀ x ∈ nbr, ∑ C ∈ clus0 x, ∏ y ∈ C, wt y ≤
          Real.exp (wt x * Real.exp (b x)) := fun x hx ↦ by
        have hnot : ∅ ∉ clus x := fun h ↦ Finset.notMem_empty x (Finset.mem_filter.mp h).2.1
        rw [show ∑ C ∈ clus0 x, ∏ y ∈ C, wt y = 1 + ∑ C ∈ clus x, ∏ y ∈ C, wt y by
          dsimp [clus0]; rw [Finset.sum_insert hnot, Finset.prod_empty]]
        have hih : ∑ C ∈ clus x, ∏ y ∈ C, wt y ≤ wt x * Real.exp (b x) := by
          convert ih x (Finset.mem_filter.mp hx).1
        linarith [Real.add_one_le_exp (wt x * Real.exp (b x))]
      have hprod_le : ∏ x ∈ nbr, ∑ C ∈ clus0 x, ∏ y ∈ C, wt y ≤ Real.exp (b e) := by
        calc
          ∏ x ∈ nbr, ∑ C ∈ clus0 x, ∏ y ∈ C, wt y
              ≤ ∏ x ∈ nbr, Real.exp (wt x * Real.exp (b x)) :=
                Finset.prod_le_prod₀ (fun x _ ↦ Finset.sum_nonneg fun C hC ↦
                  Finset.prod_nonneg fun y hy ↦ by
                    rcases Finset.mem_insert.mp hC with h0 | hC'
                    · rw [h0] at hy; exact False.elim (Finset.notMem_empty y hy)
                    · exact hwt y
                        ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC').1) hy)) hfactor
          _ = Real.exp (∑ x ∈ nbr, wt x * Real.exp (b x)) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (b e) := Real.exp_le_exp.mpr (hsum e he)
      rw [hL_sum]
      exact mul_le_mul_of_nonneg_left
        (himage_le.trans ((Finset.prod_sum nbr clus0 (fun _ C ↦ ∏ y ∈ C, wt y)).symm ▸ hprod_le))
        (hwt e he)

/-! ### 4. Nontrivial two-element witnesses -/

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  have h1 : 1 - t ≤ (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-t)]
  simpa using inv_anti₀ (sub_pos.mpr ht) h1

/-- Explicit two-polymer incompatible witness confirming non-vacuity of `polymerPartitionZ` and
the Kotecký–Preiss ratio hypotheses. -/
theorem exists_nontrivial_polymerPartitionZ_witness :
    ∃ (incompat : Bool → Bool → Prop) (_ : DecidableRel incompat)
      (w : Bool → ℂ) (a : Bool → ℝ) (S : Finset Bool),
      Std.Symm incompat ∧ incompat false true ∧
      (∀ γ ∈ S, 0 ≤ a γ) ∧ (∀ γ ∈ S, a γ ≤ 1 / 2) ∧
      (∀ γ ∈ S,
        ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) ≤ a γ / 2) ∧
      polymerPartitionZ incompat w S = (9 / 8 : ℂ) ∧ polymerPartitionZ incompat w S ≠ 0 ∧
      ‖polymerPartitionZ incompat w (S.erase false) / polymerPartitionZ incompat w S‖ ≤
        Real.exp (a false) := by
  let incompat : Bool → Bool → Prop := (· ≠ ·)
  let w : Bool → ℂ := fun _ ↦ (1 / 16 : ℂ); let a : Bool → ℝ := fun _ ↦ 1 / 4
  let S : Finset Bool := Finset.univ
  have hsymm : Std.Symm incompat := ⟨fun _ _ h ↦ h.symm⟩
  have hkp : ∀ γ ∈ S,
      ‖w γ‖ * Real.exp (∑ η ∈ S.filter (fun η ↦ η ≠ γ ∧ incompat γ η), a η) ≤ a γ / 2 := by
    intro γ _
    have hfilt : S.filter (fun η ↦ η ≠ γ ∧ incompat γ η) = {!γ} := by
      ext η; cases γ <;> cases η <;> simp [S, incompat]
    rw [hfilt, Finset.sum_singleton, show ‖w γ‖ = 1 / 16 by simp [w]]
    have hexp : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
      (exp_le_inv_one_sub (by norm_num)).trans (by norm_num)
    dsimp [a]; linarith
  have hZ_eq : polymerPartitionZ incompat w S = (9 / 8 : ℂ) := by
    have hfilt : S.filter (fun η ↦ η ≠ false ∧ ¬ incompat false η) = ∅ := by
      ext η; cases η <;> simp [S, incompat]
    have herase : S.erase false = {true} := by ext η; cases η <;> simp [S]
    have hrec := polymerPartitionZ_eq_add incompat hsymm w (Finset.mem_univ false)
    rw [herase, hfilt, polymerPartitionZ_singleton, polymerPartitionZ_empty] at hrec
    rw [hrec]; norm_num [w]
  have hbase := polymerPartitionZ_ratio_le incompat hsymm w a S (fun _ _ ↦ by norm_num [a])
    (fun _ _ ↦ by norm_num [a]) hkp S Subset.rfl
  exact ⟨incompat, inferInstance, w, a, S, hsymm, by decide, (fun _ _ ↦ by norm_num [a]),
    (fun _ _ ↦ by norm_num [a]), hkp, hZ_eq, hbase.1, (hbase.2 false (Finset.mem_univ _)).1⟩

/-- Explicit two-vertex connected-cluster witness confirming non-vacuity of
`connectedFinset_weight_sum_le`. -/
theorem exists_nontrivial_connectedFinset_witness :
    ∃ (adj : Bool → Bool → Prop) (_ : DecidableRel adj)
      (wt b : Bool → ℝ) (U : Finset Bool),
      Std.Symm adj ∧ adj false true ∧
      (∀ e ∈ U, 0 ≤ wt e) ∧ (∀ e ∈ U, 0 ≤ b e) ∧
      (∀ e ∈ U,
        ∑ e' ∈ U.filter (fun e' ↦ e' ≠ e ∧ adj e e'), wt e' * Real.exp (b e') ≤ b e) ∧
      (∑ Γ ∈ U.powerset.filter (fun (Γ : Finset Bool) ↦ false ∈ Γ ∧ Γ.card ≤ 2 ∧
          ((SimpleGraph.fromRel adj).induce (Γ : Set Bool)).Connected),
        ∏ x ∈ Γ, wt x) ≤ wt false * Real.exp (b false) := by
  let adj : Bool → Bool → Prop := (· ≠ ·)
  let wt : Bool → ℝ := fun _ ↦ 1 / 4; let b : Bool → ℝ := fun _ ↦ 1 / 2
  let U : Finset Bool := Finset.univ; have hsymm : Std.Symm adj := ⟨fun _ _ h ↦ h.symm⟩
  have hsum : ∀ e ∈ U,
      ∑ e' ∈ U.filter (fun e' ↦ e' ≠ e ∧ adj e e'), wt e' * Real.exp (b e') ≤ b e := by
    intro e _
    have hfilt : U.filter (fun e' ↦ e' ≠ e ∧ adj e e') = {!e} := by
      ext e'; cases e <;> cases e' <;> simp [U, adj]
    rw [hfilt, Finset.sum_singleton]
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := (exp_le_inv_one_sub (by norm_num)).trans (by norm_num)
    dsimp [wt, b]; linarith
  exact ⟨adj, inferInstance, wt, b, U, hsymm, by decide, (fun _ _ ↦ by norm_num [wt]),
    (fun _ _ ↦ by norm_num [b]), hsum,
    connectedFinset_weight_sum_le adj hsymm wt b U (fun _ _ ↦ by norm_num [wt])
      (fun _ _ ↦ by norm_num [b]) hsum 2 false (Finset.mem_univ _)⟩

end ProbabilityTheory
