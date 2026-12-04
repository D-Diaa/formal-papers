module

public import PaperLib.Analysis.LipschitzFree.Pointed
public import PaperLib.Analysis.LipschitzFree.Skeleton

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.RatLemmas

/-!
# Norming Criteria and Kubiś's Canonical Projectional Skeleton

This module develops Kalton's norming extension criteria on `LipZero M` (`LipZero.dualSubmodule`,
`LipZero.isNormingWith_dualSubmodule_of_approx`, `LipZero.isNormingWith_dualSubmodule_of_exact`,
`LipZero.dist_le_normingSup_of_isNormingWith`, `LipZero.exists_mem_sub_eq_of_isNormingWith`,
`LipZero.exists_mem_eq_of_isNormingWith`), the closure characterization
`LipschitzFree.delta_mem_subspace_iff`, and Kubiś's canonical commutative projectional skeleton
`NormedSpace.ProjectionalSkeleton.ofPlichkoWitness` together with Dirac permanence
`LipschitzFree.ofPlichkoWitness_proj_delta_mem_zero_or_self`.

## Main declarations

* `LipZero.dualSubmodule`, `LipZero.dualSubmodule_def`, `LipZero.mem_dualSubmodule_iff`,
  `LipZero.dualSubmodule_top`, `LipZero.isNormingWith_dualSubmodule_of_approx`,
  `LipZero.isNormingWith_dualSubmodule_of_exact`, `LipZero.dist_le_normingSup_of_isNormingWith`,
  `LipZero.exists_mem_sub_eq_of_isNormingWith`, `LipZero.exists_mem_eq_of_isNormingWith`,
  `LipZero.isNormingWith_dualSubmodule_top_real`.
* `LipschitzFree.delta_mem_subspace_iff`.
* `NormedSpace.PlichkoSkeletonIndex`, `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness`,
  `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_isBoundedBy`,
  `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_isCommutative`,
  `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_proj_mem`,
  `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_proj_notMem`,
  `NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_range`,
  `LipschitzFree.ofPlichkoWitness_proj_delta_mem_zero_or_self`.
-/

public section

open Filter Set Topology

/-! ### 1. Kalton's Norming Criteria on `LipZero M` -/

namespace LipZero

section Kalton

variable {M : Type*} [MetricSpace M] [Zero M]

/-- The dual submodule of `StrongDual ℝ (LipschitzFree M (0 : M))` corresponding to a linear
subspace `N₀ ≤ LipZero M` under the inverse of `LipschitzFree.dualEquiv M (0 : M)`. -/
@[expose] noncomputable def dualSubmodule (N₀ : Submodule ℝ (LipZero M)) :
    Submodule ℝ (StrongDual ℝ (LipschitzFree M (0 : M))) :=
  N₀.map (LipschitzFree.dualEquiv M (0 : M)).symm.toLinearMap

/-- Definitional unfolding of `LipZero.dualSubmodule`. -/
lemma dualSubmodule_def (N₀ : Submodule ℝ (LipZero M)) :
    dualSubmodule N₀ = N₀.map (LipschitzFree.dualEquiv M (0 : M)).symm.toLinearMap := rfl

/-- Membership characterization for `LipZero.dualSubmodule`. -/
@[simp, grind =]
lemma mem_dualSubmodule_iff {N₀ : Submodule ℝ (LipZero M)}
    {φ : StrongDual ℝ (LipschitzFree M (0 : M))} :
    φ ∈ dualSubmodule N₀ ↔ LipschitzFree.dualEquiv M (0 : M) φ ∈ N₀ := by
  refine ⟨?_, fun h ↦ ⟨LipschitzFree.dualEquiv M (0 : M) φ, h,
    (LipschitzFree.dualEquiv M (0 : M)).symm_apply_apply φ⟩⟩
  rintro ⟨f, hf, rfl⟩
  change LipschitzFree.dualEquiv M (0 : M) ((LipschitzFree.dualEquiv M (0 : M)).symm f) ∈ N₀
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hf

/-- The dual submodule corresponding to `⊤ : Submodule ℝ (LipZero M)` is `⊤`. -/
@[simp]
lemma dualSubmodule_top :
    dualSubmodule (⊤ : Submodule ℝ (LipZero M)) = ⊤ := by
  ext φ
  simp

private lemma normingSup_eq_pairingSup (N₀ : Submodule ℝ (LipZero M))
    (μ : LipschitzFree M (0 : M)) :
    sSup {t : ℝ | ∃ φ ∈ dualSubmodule N₀, ‖φ‖ ≤ 1 ∧ t = |φ μ|} =
      sSup {t : ℝ | ∃ g ∈ N₀, ‖g‖ ≤ 1 ∧ t = |LipschitzFree.pairing g μ|} := by
  congr 1
  ext t
  constructor
  · rintro ⟨φ, hφ, hφn, rfl⟩
    refine ⟨LipschitzFree.dualEquiv M (0 : M) φ, mem_dualSubmodule_iff.mp hφ, ?_, ?_⟩
    · simpa only [(LipschitzFree.dualEquiv M (0 : M)).norm_map] using hφn
    · rw [← LipschitzFree.dualEquiv_zero_symm_apply,
        (LipschitzFree.dualEquiv M (0 : M)).symm_apply_apply]
  · rintro ⟨g, hg, hgn, rfl⟩
    refine ⟨(LipschitzFree.dualEquiv M (0 : M)).symm g, mem_dualSubmodule_iff.mpr ?_, ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.apply_symm_apply] using hg
    · simpa only [LinearIsometryEquiv.norm_map] using hgn
    · rw [LipschitzFree.dualEquiv_zero_symm_apply]

/-- **Kalton's asymptotic finite-subset extension criterion**: if every `1`-Lipschitz
`f : LipZero M` can be approximated arbitrarily well on every finite subset `F` containing `0` by
elements `g ∈ N₀` with `‖g‖ ≤ r + ε`, then `LipZero.dualSubmodule N₀` is `r`-norming on
`LipschitzFree M (0 : M)`. -/
theorem isNormingWith_dualSubmodule_of_approx {r : ℝ} (hr : 0 < r)
    {N₀ : Submodule ℝ (LipZero M)}
    (h : ∀ (F : Finset M), (0 : M) ∈ F → ∀ f : LipZero M, ‖f‖ ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ N₀, ‖g‖ ≤ r + ε ∧ ∀ x ∈ F, |g x - f x| ≤ ε) :
    (dualSubmodule N₀).IsNormingWith r := by
  classical
  let p : LipschitzFree M (0 : M) → ℝ := fun μ ↦
    sSup {t : ℝ | ∃ φ ∈ dualSubmodule N₀, ‖φ‖ ≤ 1 ∧ t = |φ μ|}
  have hp_fin : ∀ ν ∈ Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M))),
      ‖ν‖ ≤ r * p ν := by
    intro ν hν
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hν
    let F : Finset M := insert 0 c.support
    let Mc : ℝ := ∑ x ∈ c.support, |c x|
    have hMc : 0 ≤ Mc := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hpν : 0 ≤ p ν := Submodule.normingSup_nonneg (dualSubmodule N₀) ν
    refine (LipschitzFree.norm_le_iff (mul_nonneg hr.le hpν)).mpr fun f ↦ ?_
    by_cases hf0 : ‖f‖ = 0
    · have hf_zero : f = 0 := norm_eq_zero.mp hf0
      rw [hf_zero, LipschitzFree.pairing_zero_left, abs_zero, norm_zero, mul_zero]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      let f₁ : LipZero M := ‖f‖⁻¹ • f
      have hf₁_norm : ‖f₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hf_pos, inv_mul_cancel₀ hf0]
      have hf₁_bound : |LipschitzFree.pairing f₁ ν| ≤ r * p ν := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε : ℝ := δ / (p ν + Mc + 1)
        have hden : 0 < p ν + Mc + 1 := by linarith
        have hε : 0 < ε := div_pos hδ hden
        obtain ⟨g, hgN, hgn, hgapx⟩ := h F (Finset.mem_insert_self 0 c.support) f₁ hf₁_norm ε hε
        have hrε_pos : 0 < r + ε := add_pos hr hε
        let φ : StrongDual ℝ (LipschitzFree M (0 : M)) :=
          (LipschitzFree.dualEquiv M (0 : M)).symm ((r + ε)⁻¹ • g)
        have hφ_mem : φ ∈ dualSubmodule N₀ := by
          rw [mem_dualSubmodule_iff, LinearIsometryEquiv.apply_symm_apply]
          exact N₀.smul_mem _ hgN
        have hφ_norm : ‖φ‖ ≤ 1 := by
          rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hrε_pos), inv_mul_eq_div]
          exact (div_le_one hrε_pos).mpr hgn
        have hφ_le : |φ ν| ≤ p ν :=
          le_csSup (Submodule.normingSet_bddAbove (dualSubmodule N₀) ν) ⟨φ, hφ_mem, hφ_norm, rfl⟩
        have hg_pair : |LipschitzFree.pairing g ν| ≤ (r + ε) * p ν := by
          have hφ_val : |φ ν| = (r + ε)⁻¹ * |LipschitzFree.pairing g ν| := by
            simp only [φ, LipschitzFree.dualEquiv_zero_symm_apply,
              LipschitzFree.pairing_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hrε_pos)]
          rw [hφ_val] at hφ_le
          have := mul_le_mul_of_nonneg_left hφ_le hrε_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hrε_pos.ne', one_mul] at this
        have hdiff_pair : |LipschitzFree.pairing f₁ ν - LipschitzFree.pairing g ν| ≤ Mc * ε := by
          rw [← LipschitzFree.pairing_sub_left, ← hc, Finsupp.sum]
          have hmap : LipschitzFree.pairing (f₁ - g)
              (∑ x ∈ c.support, c x • LipschitzFree.delta x) =
              ∑ x ∈ c.support, c x * (f₁ x - g x) := by
            induction c.support using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, LipschitzFree.pairing_add_right,
                LipschitzFree.pairing_smul_right, LipschitzFree.pairing_delta, sub_apply, ih,
                Finset.sum_insert ha]
          rw [hmap]
          calc |∑ x ∈ c.support, c x * (f₁ x - g x)|
            _ ≤ ∑ x ∈ c.support, |c x * (f₁ x - g x)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x ∈ c.support, |c x| * |f₁ x - g x| := by
              refine Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
            _ ≤ ∑ x ∈ c.support, |c x| * ε := by
              refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_sub_comm]
              exact hgapx x (Finset.mem_insert_of_mem hx)
            _ = Mc * ε := (Finset.sum_mul _ _ _).symm
        have htri : |LipschitzFree.pairing f₁ ν| ≤
            |LipschitzFree.pairing g ν| +
              |LipschitzFree.pairing f₁ ν - LipschitzFree.pairing g ν| := by
          have hadd := abs_add_le
            (LipschitzFree.pairing g ν) (LipschitzFree.pairing f₁ ν - LipschitzFree.pairing g ν)
          rwa [add_sub_cancel] at hadd
        have hε_bound : ε * (p ν + Mc) < δ := by
          rw [show ε * (p ν + Mc) = δ * ((p ν + Mc) / (p ν + Mc + 1)) by simp [ε]; ring]
          exact mul_lt_of_lt_one_right hδ ((div_lt_one hden).mpr (by linarith))
        linarith
      have hf_eq : f = ‖f‖ • f₁ := by simp [f₁, smul_smul, hf0]
      conv_lhs => rw [hf_eq, LipschitzFree.pairing_smul_left, abs_mul, abs_of_pos hf_pos]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hf₁_bound hf_pos.le
  rw [Submodule.isNormingWith_iff]
  intro μ
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hmem : μ ∈ closure (Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M))) :
      Set (LipschitzFree M (0 : M))) := by
    change μ ∈ (Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M)))).topologicalClosure
    rw [LipschitzFree.closure_span_range_delta]
    trivial
  obtain ⟨ν, hν_span, hμν⟩ := Metric.mem_closure_iff.mp hmem (η / (1 + r)) (by positivity)
  have hμν_norm : ‖μ - ν‖ < η / (1 + r) := by simpa only [dist_eq_norm] using hμν
  have hp_tri : p ν ≤ p μ + ‖μ - ν‖ := by
    refine Real.sSup_le ?_ (add_nonneg (Submodule.normingSup_nonneg (dualSubmodule N₀) μ)
      (norm_nonneg _))
    rintro _ ⟨φ, hφ_mem, hφ_norm, rfl⟩
    have h1 : |φ ν| ≤ |φ μ| + |φ (ν - μ)| := by
      have hadd := abs_add_le (φ μ) (φ (ν - μ))
      rwa [← map_add, add_sub_cancel] at hadd
    have h2 : |φ μ| ≤ p μ :=
      le_csSup (Submodule.normingSet_bddAbove (dualSubmodule N₀) μ) ⟨φ, hφ_mem, hφ_norm, rfl⟩
    have h3 : |φ (ν - μ)| ≤ ‖μ - ν‖ := by
      rw [← Real.norm_eq_abs]
      have hle := (φ.le_opNorm (ν - μ)).trans
        ((mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)).trans_eq (one_mul _))
      rwa [norm_sub_rev] at hle
    linarith
  have hν_le := hp_fin ν hν_span
  have hμ_tri : ‖μ‖ ≤ ‖μ - ν‖ + ‖ν‖ := by
    simpa only [sub_add_cancel] using norm_add_le (μ - ν) ν
  have hr_comb : (1 + r) * ‖μ - ν‖ < η :=
    (mul_lt_mul_of_pos_left hμν_norm (by linarith)).trans_eq
      (mul_div_cancel₀ η (by linarith : (1 + r) ≠ 0))
  nlinarith

/-- **Kalton's exact finite-subset extension criterion** (valid for all `0 ≤ r`): if every
`f : LipZero M` extends exactly on every finite subset `F` containing `0` to some `g ∈ N₀` with
`‖g‖ ≤ r * ‖f‖`, then `LipZero.dualSubmodule N₀` is `r`-norming on `LipschitzFree M (0 : M)`. -/
theorem isNormingWith_dualSubmodule_of_exact {r : ℝ} (hr : 0 ≤ r)
    {N₀ : Submodule ℝ (LipZero M)}
    (h : ∀ (F : Finset M), (0 : M) ∈ F → ∀ f : LipZero M,
      ∃ g ∈ N₀, ‖g‖ ≤ r * ‖f‖ ∧ ∀ x ∈ F, g x = f x) :
    (dualSubmodule N₀).IsNormingWith r := by
  classical
  rcases lt_or_eq_of_le hr with hr_pos | rfl
  · refine isNormingWith_dualSubmodule_of_approx hr_pos fun F h0 f hf ε hε ↦ ?_
    obtain ⟨g, hgN, hgn, hgeq⟩ := h F h0 f
    refine ⟨g, hgN, hgn.trans ?_, fun x hx ↦ ?_⟩
    · exact (mul_le_of_le_one_right hr_pos.le hf).trans (by linarith)
    · rw [hgeq x hx, sub_self, abs_zero]
      exact hε.le
  · have hM_sub : ∀ x : M, x = 0 := fun x ↦ by
      obtain ⟨g, _, hgn, hgeq⟩ := h ({0, x} : Finset M) (Finset.mem_insert_self 0 {x})
        (distSubPoint (0 : M))
      rw [zero_mul] at hgn
      have hg0 : g = 0 := norm_eq_zero.mp (le_antisymm hgn (norm_nonneg g))
      have hx : dist x 0 = 0 := by
        have h1 := hgeq x (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        rw [hg0, zero_apply, distSubPoint_apply, dist_self, sub_zero] at h1
        exact h1.symm
      exact dist_eq_zero.mp hx
    rw [Submodule.isNormingWith_iff]
    intro μ
    have hspan_bot : Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      rw [hM_sub x, LipschitzFree.delta_zero]
    have htop_bot : (⊤ : Submodule ℝ (LipschitzFree M (0 : M))) = ⊥ := by
      rw [← LipschitzFree.closure_span_range_delta, hspan_bot]
      ext ν
      change ν ∈ closure ((⊥ : Submodule ℝ (LipschitzFree M (0 : M))) :
        Set (LipschitzFree M (0 : M))) ↔ ν = 0
      constructor
      · intro hν
        rw [Metric.mem_closure_iff] at hν
        refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
        obtain ⟨y, hy0, hy⟩ := hν ε hε
        rw [SetLike.mem_coe, Submodule.mem_bot] at hy0
        simpa [hy0, dist_zero_right] using hy.le
      · rintro rfl
        exact subset_closure (Submodule.zero_mem _)
    have hμ0 : μ = 0 := by
      rw [← Submodule.mem_bot ℝ, ← htop_bot]
      trivial
    rw [hμ0, norm_zero, zero_mul]

/-- **Two-point converse of Kalton's norming lemma**: if `LipZero.dualSubmodule N₀` is `r`-norming
on `LipschitzFree M (0 : M)`, then
`dist x y ≤ r * sup { |g x - g y| | g ∈ N₀, ‖g‖ ≤ 1 }` for all `x, y : M`. -/
theorem dist_le_normingSup_of_isNormingWith {r : ℝ} {N₀ : Submodule ℝ (LipZero M)}
    (hN : (dualSubmodule N₀).IsNormingWith r) (x y : M) :
    dist x y ≤ r * sSup {t : ℝ | ∃ g ∈ N₀, ‖g‖ ≤ 1 ∧ t = |g x - g y|} := by
  have h := (Submodule.isNormingWith_iff.mp hN) (LipschitzFree.delta x - LipschitzFree.delta y)
  rw [LipschitzFree.norm_delta_sub, normingSup_eq_pairingSup] at h
  simpa only [LipschitzFree.pairing_sub_right, LipschitzFree.pairing_delta] using h

/-- **Two-point exact extension from `r`-norming dual subspaces**: if `0 < r` and
`LipZero.dualSubmodule N₀` is `r`-norming on `LipschitzFree M (0 : M)`, then for all `x, y : M`,
`f : LipZero M`, and `ε > 0`, there exists `g ∈ N₀` with `g x - g y = f x - f y` and
`‖g‖ ≤ (r + ε) * ‖f‖`. -/
theorem exists_mem_sub_eq_of_isNormingWith {r : ℝ} (hr : 0 < r)
    {N₀ : Submodule ℝ (LipZero M)} (hN : (dualSubmodule N₀).IsNormingWith r)
    (x y : M) (f : LipZero M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ N₀, g x - g y = f x - f y ∧ ‖g‖ ≤ (r + ε) * ‖f‖ := by
  by_cases hxy : f x = f y
  · refine ⟨0, N₀.zero_mem, by simp [hxy], ?_⟩
    rw [norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg f)
  · have hd_pos : 0 < dist x y := dist_pos.mpr fun heq ↦ hxy (congrArg f heq)
    have hsup_le := dist_le_normingSup_of_isNormingWith hN x y
    have hrε : 0 < r + ε := add_pos hr hε
    have hlt : dist x y / (r + ε) < sSup {t : ℝ | ∃ g ∈ N₀, ‖g‖ ≤ 1 ∧ t = |g x - g y|} := by
      have h1 : dist x y / (r + ε) < dist x y / r :=
        div_lt_div_of_pos_left hd_pos hr (by linarith)
      have h2 : dist x y / r ≤ sSup {t : ℝ | ∃ g ∈ N₀, ‖g‖ ≤ 1 ∧ t = |g x - g y|} :=
        (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hsup_le)
      exact h1.trans_le h2
    have hne : {t : ℝ | ∃ g ∈ N₀, ‖g‖ ≤ 1 ∧ t = |g x - g y|}.Nonempty :=
      ⟨0, 0, N₀.zero_mem, by simp, by simp⟩
    obtain ⟨t, ⟨h, hhN, hhn, rfl⟩, hht⟩ := exists_lt_of_lt_csSup hne hlt
    have hh_pos : 0 < |h x - h y| := (div_pos hd_pos hrε).trans hht
    have hh_ne : h x - h y ≠ 0 := abs_pos.mp hh_pos
    let c : ℝ := (f x - f y) / (h x - h y)
    refine ⟨c • h, N₀.smul_mem c hhN, ?_, ?_⟩
    · simp only [smul_apply, ← mul_sub, c, div_mul_cancel₀ _ hh_ne]
    · rw [norm_smul, Real.norm_eq_abs, show |c| = |f x - f y| / |h x - h y| from abs_div _ _]
      calc (|f x - f y| / |h x - h y|) * ‖h‖
        _ ≤ (|f x - f y| / |h x - h y|) * 1 :=
          mul_le_mul_of_nonneg_left hhn (div_nonneg (abs_nonneg _) hh_pos.le)
        _ = |f x - f y| / |h x - h y| := mul_one _
        _ ≤ (‖f‖ * dist x y) / (dist x y / (r + ε)) := by
          refine div_le_div₀ (by positivity) (dist_le_norm_mul_dist f x y) (div_pos hd_pos hrε)
            hht.le
        _ = (r + ε) * ‖f‖ := by field_simp [hd_pos.ne']

/-- Pointed two-point exact extension from `r`-norming dual subspaces: for every `x : M`,
`f : LipZero M`, and `ε > 0`, there exists `g ∈ N₀` with `g x = f x` and `‖g‖ ≤ (r + ε) * ‖f‖`. -/
theorem exists_mem_eq_of_isNormingWith {r : ℝ} (hr : 0 < r)
    {N₀ : Submodule ℝ (LipZero M)} (hN : (dualSubmodule N₀).IsNormingWith r)
    (x : M) (f : LipZero M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ N₀, g x = f x ∧ ‖g‖ ≤ (r + ε) * ‖f‖ := by
  obtain ⟨g, hgN, hgeq, hgn⟩ := exists_mem_sub_eq_of_isNormingWith hr hN x 0 f hε
  refine ⟨g, hgN, ?_, hgn⟩
  simpa only [map_zero, sub_zero] using hgeq

end Kalton

end LipZero

/-! ### 2. Subspace Membership Characterization on Diracs -/

namespace LipschitzFree

/-- For a subset `S` containing `0`, `delta x ∈ subspace S` if and only if `x ∈ closure S`. -/
theorem delta_mem_subspace_iff {M : Type*} [MetricSpace M] [Zero M] {S : Set M}
    (h0 : (0 : M) ∈ S) {x : M} :
    delta x ∈ subspace S ↔ x ∈ closure S := by
  have hne : S.Nonempty := ⟨0, h0⟩
  constructor
  · intro hx
    let hLip : LipZero M := LipZeroMap.mkOfIsLipschitz (fun z ↦ Metric.infDist z S)
      (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun a b ↦ by
        have hle : ∀ u v : M, Metric.infDist u S - Metric.infDist v S ≤ dist u v := by
          intro u v
          rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
          have : Nonempty S := hne.to_subtype
          have hci : (⨅ y : S, dist u ↑y) - dist u v ≤ ⨅ y : S, dist v ↑y :=
            le_ciInf fun s : S ↦ tsub_le_iff_left.mpr
              ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ s).trans
                (dist_triangle u v s))
          linarith [tsub_le_iff_left.mp hci]
        rw [Real.dist_eq, one_mul, abs_sub_le_iff]
        exact ⟨hle a b, by rw [dist_comm]; exact hle b a⟩⟩)
      (Metric.infDist_zero_of_mem h0)
    have hvan : subspace S ≤
        LinearMap.ker ((dualEquiv M (0 : M)).symm hLip).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (isClosed_eq ((dualEquiv M (0 : M)).symm hLip).continuous continuous_const)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp [hLip, Metric.infDist_zero_of_mem hs]
    have hinf : Metric.infDist x S = 0 := by
      have hkx := hvan hx
      rw [LinearMap.mem_ker] at hkx
      simpa [hLip] using hkx
    exact (Metric.mem_closure_iff_infDist_zero hne).mpr hinf
  · intro hx
    have hsub : delta '' closure S ⊆ (subspace S : Set (LipschitzFree M (0 : M))) := by
      refine (image_closure_subset_closure_image isometry_delta.continuous).trans ?_
      refine closure_minimal ?_ (isClosed_subspace S)
      rintro _ ⟨s, hs, rfl⟩
      exact delta_mem_subspace hs
    exact hsub ⟨x, hx, rfl⟩

end LipschitzFree

/-! ### 3. Kubiś's Canonical Projectional Skeleton from a Plichko Witness -/

namespace NormedSpace

section CanonicalSkeleton

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The canonical index poset `Γ(Δ, N)` associated with an `r`-Plichko witness `(Δ, N)` for `X`:
countable subsets `B ⊆ Δ` such that `{f ∈ N | ∀ x ∈ Δ \ B, f x = 0}` is `r`-norming on
`(Submodule.span ℝ B).topologicalClosure`, ordered by inclusion. -/
@[expose] def PlichkoSkeletonIndex
    (r : ℝ) (Δ : Set X) (N : Submodule ℝ (StrongDual ℝ X)) : Type _ :=
  {B : Set X // B ⊆ Δ ∧ B.Countable ∧
    ∀ v ∈ (Submodule.span ℝ B).topologicalClosure,
      ‖v‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ B, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f v|}}

instance instPartialOrderPlichkoSkeletonIndex (r : ℝ) (Δ : Set X)
    (N : Submodule ℝ (StrongDual ℝ X)) : PartialOrder (PlichkoSkeletonIndex r Δ N) :=
  Subtype.partialOrder _

private lemma eq_of_eqOn_of_closure_span_top {Δ : Set X}
    (hΔ : (Submodule.span ℝ Δ).topologicalClosure = ⊤) {P₁ P₂ : X →L[ℝ] X}
    (h : ∀ x ∈ Δ, P₁ x = P₂ x) : P₁ = P₂ := by
  have hker : Submodule.span ℝ Δ ≤ LinearMap.ker (P₁ - P₂).toLinearMap :=
    Submodule.span_le.mpr fun x hx ↦ by simp [h x hx]
  have htop : (⊤ : Submodule ℝ X) ≤ LinearMap.ker (P₁ - P₂).toLinearMap := by
    rw [← hΔ]
    exact Submodule.topologicalClosure_minimal _ hker
      (isClosed_eq (P₁ - P₂).continuous continuous_const)
  ext x
  exact sub_eq_zero.mp (htop Submodule.mem_top)

private lemma exists_countable_subset_closure_span_single {Δ : Set X}
    (hΔ : (Submodule.span ℝ Δ).topologicalClosure = ⊤) (x : X) :
    ∃ B₀ : Set X, B₀ ⊆ Δ ∧ B₀.Countable ∧ x ∈ (Submodule.span ℝ B₀).topologicalClosure := by
  classical
  have hmem : ∀ n : ℕ, ∃ z ∈ Submodule.span ℝ Δ, dist x z < (1 : ℝ) / (n + 1 : ℕ) := fun n ↦
    Metric.mem_closure_iff.mp
      (by change x ∈ (Submodule.span ℝ Δ).topologicalClosure; rw [hΔ]; trivial)
      ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  choose z hz_span hz_dist using hmem
  have hfin : ∀ n : ℕ, ∃ F : Finset X, (↑F : Set X) ⊆ Δ ∧ z n ∈ Submodule.span ℝ (F : Set X) :=
    fun n ↦ by
      obtain ⟨m, f, g, hsum⟩ := Submodule.mem_span_set'.mp (hz_span n)
      refine ⟨Finset.univ.image (fun i : Fin m ↦ (g i : X)), fun _ hy ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact (g i).2
      · rw [← hsum]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose F hF_sub hF_mem using hfin
  refine ⟨⋃ n, (F n : Set X), iUnion_subset fun n ↦ hF_sub n,
    countable_iUnion fun n ↦ (F n).finite_toSet.countable, ?_⟩
  change x ∈ closure (Submodule.span ℝ (⋃ n, (F n : Set X)) : Set X)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨z n, SetLike.mem_coe.mpr (Submodule.span_mono (subset_iUnion (fun k ↦ (F k : Set X)) n)
    (hF_mem n)), (hz_dist n).trans (by simpa using hn)⟩

private lemma enlarge_plichkoIndex {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N)
    {B₀ : Set X} (hB₀_sub : B₀ ⊆ Δ) (hB₀_cnt : B₀.Countable) :
    ∃ B : PlichkoSkeletonIndex r Δ N, B₀ ⊆ B.1 := by
  obtain ⟨B, C, hsub, hBsub, hBcnt, -, hCN, -, hCsupp, hCnorm⟩ :=
    exists_plichko_closed_pair_of_finStep hW hr hB₀_sub hB₀_cnt (fun _ ↦ ∅)
      (fun _ _ ↦ ⟨empty_subset _, countable_empty⟩)
  have hBnorm : ∀ v ∈ (Submodule.span ℝ B).topologicalClosure,
      ‖v‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ B, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f v|} := by
    intro v hv
    let Sset : Set ℝ := {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ B, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f v|}
    have hbdd : BddAbove Sset :=
      ⟨‖v‖, fun _ ⟨f, _, _, hfn, heq⟩ ↦ heq ▸ (Real.norm_eq_abs _).symm.trans_le
        ((f.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hfn (norm_nonneg v)).trans_eq
          (one_mul _)))⟩
    have h0_le : 0 ≤ sSup Sset :=
      le_csSup hbdd ⟨0, N.zero_mem, fun _ _ ↦ rfl, by simp, by simp⟩
    have hsup_le : sSup {t : ℝ | ∃ f ∈ C, ‖f‖ ≤ 1 ∧ t = |f v|} ≤ sSup Sset := by
      refine Real.sSup_le ?_ h0_le
      rintro _ ⟨f, hfC, hfn, rfl⟩
      exact le_csSup hbdd ⟨f, hCN hfC, fun x hx ↦ hCsupp f hfC x hx, hfn, rfl⟩
    exact (hCnorm v hv).trans (mul_le_mul_of_nonneg_left hsup_le hr.le)
  exact ⟨⟨B, hBsub, hBcnt, hBnorm⟩, hsub⟩

/-- **Kubiś's canonical projectional skeleton**: every `r`-Plichko witness `(Δ, N)` (`0 < r`) on a
real Banach space `X` induces a canonical `r`-bounded commutative projectional skeleton on `X`
indexed by `NormedSpace.PlichkoSkeletonIndex r Δ N`. -/
noncomputable def ProjectionalSkeleton.ofPlichkoWitness [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) :
    ProjectionalSkeleton X (PlichkoSkeletonIndex r Δ N) where
  proj B := (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
    (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
    (fun _ hf x hx ↦ hf.2 x hx)
    (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose
  directed := ⟨fun B₁ B₂ ↦ by
    obtain ⟨B, hsub⟩ := enlarge_plichkoIndex hr hW (union_subset B₁.2.1 B₂.2.1)
      (B₁.2.2.1.union B₂.2.2.1)
    exact ⟨B, subset_union_left.trans hsub, subset_union_right.trans hsub⟩⟩
  idempotent B := (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
    (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
    (fun _ hf x hx ↦ hf.2 x hx)
    (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose_spec.1
  separable_range B := (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
    (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
    (fun _ hf x hx ↦ hf.2 x hx)
    (fun v hv ↦ by
      simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose_spec.2.2.2.1
  comp_le_left {B₁ B₂} hle := by
    have hsp₁ := (exists_proj_of_plichko_closed_pair hW hr B₁.2.1 B₁.2.2.1
      (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B₁.1, f x = 0})
      (fun _ hf x hx ↦ hf.2 x hx)
      (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B₁.2.2.2 v hv)).choose_spec
    have hsp₂ := (exists_proj_of_plichko_closed_pair hW hr B₂.2.1 B₂.2.2.1
      (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B₂.1, f x = 0})
      (fun _ hf x hx ↦ hf.2 x hx)
      (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B₂.2.2.2 v hv)).choose_spec
    refine eq_of_eqOn_of_closure_span_top hW.1 fun x hxΔ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    by_cases hx₁ : x ∈ B₁.1
    · rw [hsp₂.2.2.2.2.1 x (hle hx₁), hsp₁.2.2.2.2.1 x hx₁]
    · by_cases hx₂ : x ∈ B₂.1
      · rw [hsp₂.2.2.2.2.1 x hx₂]
      · rw [hsp₂.2.2.2.2.2 x ⟨hxΔ, hx₂⟩, map_zero, hsp₁.2.2.2.2.2 x ⟨hxΔ, hx₁⟩]
  comp_le_right {B₁ B₂} hle := by
    have hsp₁ := (exists_proj_of_plichko_closed_pair hW hr B₁.2.1 B₁.2.2.1
      (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B₁.1, f x = 0})
      (fun _ hf x hx ↦ hf.2 x hx)
      (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B₁.2.2.2 v hv)).choose_spec
    have hsp₂ := (exists_proj_of_plichko_closed_pair hW hr B₂.2.1 B₂.2.2.1
      (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B₂.1, f x = 0})
      (fun _ hf x hx ↦ hf.2 x hx)
      (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B₂.2.2.2 v hv)).choose_spec
    refine eq_of_eqOn_of_closure_span_top hW.1 fun x hxΔ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    by_cases hx₁ : x ∈ B₁.1
    · rw [hsp₁.2.2.2.2.1 x hx₁, hsp₂.2.2.2.2.1 x (hle hx₁)]
    · rw [hsp₁.2.2.2.2.2 x ⟨hxΔ, hx₁⟩, map_zero]
  sigma_complete u hu := by
    classical
    have hsp : ∀ B : PlichkoSkeletonIndex r Δ N, _ := fun B ↦
      (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
        (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
        (fun _ hf x hx ↦ hf.2 x hx)
        (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose_spec
    let B : Set X := ⋃ n, (u n).1
    have hBsub : B ⊆ Δ := iUnion_subset fun n ↦ (u n).2.1
    have hBcnt : B.Countable := countable_iUnion fun n ↦ (u n).2.2.1
    have hBnorm : ∀ v ∈ (Submodule.span ℝ B).topologicalClosure,
        ‖v‖ ≤ r * sSup {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ B, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f v|} := by
      intro v hv
      let Sset : Set ℝ := {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ B, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f v|}
      have hSset_bdd : BddAbove Sset :=
        ⟨‖v‖, fun _ ⟨f, _, _, hfn, heq⟩ ↦ heq ▸ (Real.norm_eq_abs _).symm.trans_le
          ((f.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hfn (norm_nonneg v)).trans_eq
            (one_mul _)))⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hv' : v ∈ closure (Submodule.span ℝ B : Set X) := hv
      obtain ⟨w, hw_span, hvw⟩ := Metric.mem_closure_iff.mp hv' (ε / (2 * (1 + r))) (by positivity)
      have hvw_norm : ‖v - w‖ < ε / (2 * (1 + r)) := by simpa only [dist_eq_norm] using hvw
      obtain ⟨klen, fcoef, gvec, hsum⟩ := Submodule.mem_span_set'.mp (SetLike.mem_coe.mp hw_span)
      choose idx hidx using fun i : Fin klen ↦ mem_iUnion.mp (gvec i).2
      let m : ℕ := Finset.univ.sup idx
      have hw_mem : w ∈ (Submodule.span ℝ (u m).1).topologicalClosure := by
        refine Submodule.le_topologicalClosure _ ?_
        rw [← hsum]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact hu (Finset.le_sup (Finset.mem_univ i)) (hidx i)
      have hwm := (u m).2.2.2 w hw_mem
      let Sset_m : Set ℝ :=
        {t : ℝ | ∃ f ∈ N, (∀ x ∈ Δ \ (u m).1, f x = 0) ∧ ‖f‖ ≤ 1 ∧ t = |f w|}
      have hSset_m_ne : Sset_m.Nonempty := ⟨0, 0, N.zero_mem, fun _ _ ↦ rfl, by simp, by simp⟩
      have hlt : (‖w‖ - ε / 2) / r < sSup Sset_m := by
        rw [div_lt_iff₀ hr]
        linarith
      obtain ⟨t, ⟨f, hfN, hfsupp, hfn, rfl⟩, hft⟩ := exists_lt_of_lt_csSup hSset_m_ne hlt
      have hfB : ∀ x ∈ Δ \ B, f x = 0 := fun x ⟨hxΔ, hxB⟩ ↦
        hfsupp x ⟨hxΔ, fun hxm ↦ hxB (mem_iUnion.mpr ⟨m, hxm⟩)⟩
      have hfv_le : |f v| ≤ sSup Sset := le_csSup hSset_bdd ⟨f, hfN, hfB, hfn, rfl⟩
      have hfw_diff : |f w| - |f v| ≤ ‖v - w‖ := by
        refine (abs_sub_abs_le_abs_sub (f w) (f v)).trans ?_
        rw [← map_sub, ← Real.norm_eq_abs]
        have hle := (f.le_opNorm (w - v)).trans
          ((mul_le_mul_of_nonneg_right hfn (norm_nonneg _)).trans_eq (one_mul _))
        rwa [norm_sub_rev] at hle
      have hw_lt : ‖w‖ - ε / 2 < r * |f w| := by
        rw [div_lt_iff₀ hr, mul_comm] at hft
        exact hft
      have hv_tri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v - w) w
      have hpos1r : 0 < 1 + r := by linarith
      have hcomb : (1 + r) * ‖v - w‖ < ε / 2 := by
        calc (1 + r) * ‖v - w‖
          _ < (1 + r) * (ε / (2 * (1 + r))) := mul_lt_mul_of_pos_left hvw_norm hpos1r
          _ = ε / 2 := by field_simp [hpos1r.ne']
      nlinarith
    let Bidx : PlichkoSkeletonIndex r Δ N := ⟨B, hBsub, hBcnt, hBnorm⟩
    refine ⟨Bidx, ⟨?_, fun b hb ↦ ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact subset_iUnion (fun k ↦ (u k).1) n
    · exact iUnion_subset fun n ↦ hb (mem_range_self n)
    · rw [(hsp Bidx).2.2.1]
      refine Subset.antisymm ?_ ?_
      · let Umod : Submodule ℝ X :=
          { carrier := ⋃ n, ((Submodule.span ℝ (u n).1).topologicalClosure : Set X)
            zero_mem' := mem_iUnion.mpr ⟨0, SetLike.mem_coe.mpr (Submodule.zero_mem _)⟩
            add_mem' := fun {a b} ha hb ↦ by
              rcases mem_iUnion.mp ha with ⟨m, hm⟩
              rcases mem_iUnion.mp hb with ⟨n, hn⟩
              refine mem_iUnion.mpr ⟨max m n, SetLike.mem_coe.mpr ?_⟩
              exact (Submodule.span ℝ (u (max m n)).1).topologicalClosure.add_mem
                (Submodule.topologicalClosure_mono (Submodule.span_mono (hu (le_max_left m n))) hm)
                (Submodule.topologicalClosure_mono (Submodule.span_mono (hu (le_max_right m n))) hn)
            smul_mem' := fun c {a} ha ↦ by
              rcases mem_iUnion.mp ha with ⟨n, hn⟩
              exact mem_iUnion.mpr ⟨n, SetLike.mem_coe.mpr
                ((Submodule.span ℝ (u n).1).topologicalClosure.smul_mem c hn)⟩ }
        have hB_le : (Submodule.span ℝ B).topologicalClosure ≤ Umod.topologicalClosure := by
          refine Submodule.topologicalClosure_minimal _ ?_ Umod.isClosed_topologicalClosure
          refine Submodule.span_le.mpr fun x hx ↦ ?_
          rcases mem_iUnion.mp hx with ⟨n, hxn⟩
          exact Submodule.le_topologicalClosure _
            (mem_iUnion.mpr ⟨n, SetLike.mem_coe.mpr (Submodule.le_topologicalClosure _
              (Submodule.subset_span hxn))⟩)
        have hU_eq : (Umod : Set X) = ⋃ n, Set.range
            ((exists_proj_of_plichko_closed_pair hW hr (u n).2.1 (u n).2.2.1
              (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ (u n).1, f x = 0})
              (fun _ hf x hx ↦ hf.2 x hx)
              (fun w hw ↦ by
                simpa only [Set.mem_ofPred_eq, and_assoc] using (u n).2.2.2 w hw)).choose) := by
          ext y
          change y ∈ (⋃ n, ((Submodule.span ℝ (u n).1).topologicalClosure : Set X)) ↔
            y ∈ ⋃ n, Set.range ((exists_proj_of_plichko_closed_pair hW hr (u n).2.1 (u n).2.2.1
              (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ (u n).1, f x = 0})
              (fun _ hf x hx ↦ hf.2 x hx)
              (fun w hw ↦ by
                simpa only [Set.mem_ofPred_eq, and_assoc] using (u n).2.2.2 w hw)).choose)
          simp only [mem_iUnion, (hsp (u _)).2.2.1]
        simpa only [Submodule.topologicalClosure_coe, hU_eq] using
          show ((Submodule.span ℝ B).topologicalClosure : Set X) ⊆ (Umod.topologicalClosure : Set X)
            from hB_le
      · refine closure_minimal (iUnion_subset fun n ↦ ?_)
          (Submodule.span ℝ B).isClosed_topologicalClosure
        rw [(hsp (u n)).2.2.1]
        exact Submodule.topologicalClosure_mono
          (Submodule.span_mono (subset_iUnion (fun k ↦ (u k).1) n))
  iUnion_range := by
    have hsp : ∀ B : PlichkoSkeletonIndex r Δ N, _ := fun B ↦
      (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
        (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
        (fun _ hf x hx ↦ hf.2 x hx)
        (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose_spec
    refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨B₀, hB₀_sub, hB₀_cnt, hxB₀⟩ := exists_countable_subset_closure_span_single hW.1 x
    obtain ⟨B, hsub⟩ := enlarge_plichkoIndex hr hW hB₀_sub hB₀_cnt
    refine ⟨B, ?_⟩
    rw [(hsp B).2.2.1]
    exact Submodule.topologicalClosure_mono (Submodule.span_mono hsub) hxB₀

private lemma ofPlichkoWitness_proj_spec [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N)
    (B : PlichkoSkeletonIndex r Δ N) :
    ((ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B).comp
        ((ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B) =
      (ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B ∧
      ‖(ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B‖ ≤ r ∧
      Set.range ((ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B) =
        ((Submodule.span ℝ B.1).topologicalClosure : Set X) ∧
      TopologicalSpace.IsSeparable
        (Set.range ((ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B)) ∧
      (∀ x ∈ B.1, (ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B x = x) ∧
      (∀ x ∈ Δ \ B.1, (ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B x = 0) :=
  (exists_proj_of_plichko_closed_pair hW hr B.2.1 B.2.2.1
    (C := {f : StrongDual ℝ X | f ∈ N ∧ ∀ x ∈ Δ \ B.1, f x = 0})
    (fun _ hf x hx ↦ hf.2 x hx)
    (fun v hv ↦ by simpa only [Set.mem_ofPred_eq, and_assoc] using B.2.2.2 v hv)).choose_spec

/-- `ProjectionalSkeleton.ofPlichkoWitness` is bounded by `r`. -/
theorem ProjectionalSkeleton.ofPlichkoWitness_isBoundedBy [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) :
    (ProjectionalSkeleton.ofPlichkoWitness hr hW).IsBoundedBy r := fun B ↦
  (ofPlichkoWitness_proj_spec hr hW B).2.1

/-- `ProjectionalSkeleton.ofPlichkoWitness` is commutative. -/
theorem ProjectionalSkeleton.ofPlichkoWitness_isCommutative [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N) :
    (ProjectionalSkeleton.ofPlichkoWitness hr hW).IsCommutative := fun B₁ B₂ ↦ by
  refine eq_of_eqOn_of_closure_span_top hW.1 fun x hxΔ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  by_cases hx₁ : x ∈ B₁.1 <;> by_cases hx₂ : x ∈ B₂.1
  · rw [(ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.1 x hx₂,
      (ofPlichkoWitness_proj_spec hr hW B₁).2.2.2.2.1 x hx₁,
      (ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.1 x hx₂]
  · rw [(ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.2 x ⟨hxΔ, hx₂⟩, map_zero,
      (ofPlichkoWitness_proj_spec hr hW B₁).2.2.2.2.1 x hx₁,
      (ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.2 x ⟨hxΔ, hx₂⟩]
  · rw [(ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.1 x hx₂,
      (ofPlichkoWitness_proj_spec hr hW B₁).2.2.2.2.2 x ⟨hxΔ, hx₁⟩, map_zero]
  · rw [(ofPlichkoWitness_proj_spec hr hW B₂).2.2.2.2.2 x ⟨hxΔ, hx₂⟩,
      (ofPlichkoWitness_proj_spec hr hW B₁).2.2.2.2.2 x ⟨hxΔ, hx₁⟩, map_zero, map_zero]

/-- Elements of `B.1` are fixed by `(ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B`. -/
theorem ProjectionalSkeleton.ofPlichkoWitness_proj_mem [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N)
    {B : PlichkoSkeletonIndex r Δ N} {x : X} (hx : x ∈ B.1) :
    (ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B x = x :=
  (ofPlichkoWitness_proj_spec hr hW B).2.2.2.2.1 x hx

/-- Elements of `Δ \ B.1` are mapped to `0` by
`(ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B`. -/
theorem ProjectionalSkeleton.ofPlichkoWitness_proj_notMem [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N)
    {B : PlichkoSkeletonIndex r Δ N} {x : X} (hx : x ∈ Δ \ B.1) :
    (ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B x = 0 :=
  (ofPlichkoWitness_proj_spec hr hW B).2.2.2.2.2 x hx

/-- The range of `(ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B` is
`(Submodule.span ℝ B.1).topologicalClosure`. -/
theorem ProjectionalSkeleton.ofPlichkoWitness_range [CompleteSpace X] {r : ℝ} (hr : 0 < r)
    {Δ : Set X} {N : Submodule ℝ (StrongDual ℝ X)} (hW : IsPlichkoWitness r Δ N)
    (B : PlichkoSkeletonIndex r Δ N) :
    Set.range ((ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B) =
      ((Submodule.span ℝ B.1).topologicalClosure : Set X) :=
  (ofPlichkoWitness_proj_spec hr hW B).2.2.1

end CanonicalSkeleton

end NormedSpace

namespace LipschitzFree

/-- **Dirac permanence for Kubiś's canonical skeleton**: when a Plichko witness `(Δ, N)` for
`LipschitzFree M (0 : M)` satisfies `Δ ⊆ Set.range delta`, every projection in
`NormedSpace.ProjectionalSkeleton.ofPlichkoWitness hr hW` satisfies
`P (delta x) = 0 ∨ P (delta x) = delta x` for all `x : M`. -/
theorem ofPlichkoWitness_proj_delta_mem_zero_or_self {M : Type*} [MetricSpace M] [Zero M]
    {r : ℝ} (hr : 0 < r) {Δ : Set (LipschitzFree M (0 : M))}
    {N : Submodule ℝ (StrongDual ℝ (LipschitzFree M (0 : M)))}
    (hW : NormedSpace.IsPlichkoWitness r Δ N) (hΔ : Δ ⊆ Set.range (delta (M := M)))
    (B : NormedSpace.PlichkoSkeletonIndex r Δ N) (x : M) :
    (NormedSpace.ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B (delta x) = 0 ∨
      (NormedSpace.ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B (delta x) = delta x := by
  let D : Set M := {z : M | delta z ∈ Δ ∪ {0}}
  have h0D : (0 : M) ∈ D := Or.inr (by simp)
  have hΔ_sub : Δ ⊆ (subspace D : Set (LipschitzFree M (0 : M))) := fun μ hμ ↦ by
    obtain ⟨z, hz⟩ := hΔ hμ
    rw [← hz]
    exact delta_mem_subspace (Or.inl (hz.symm ▸ hμ))
  have hsub_top : subspace D = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hW.1]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun μ hμ ↦ hΔ_sub hμ) (isClosed_subspace D)
  have hDx : x ∈ closure D := by
    rw [← delta_mem_subspace_iff h0D, hsub_top]
    trivial
  let P := (NormedSpace.ProjectionalSkeleton.ofPlichkoWitness hr hW).proj B
  have hP_D : ∀ z ∈ D, P (delta z) = 0 ∨ P (delta z) = delta z := fun z hz ↦ by
    rcases hz with hzΔ | hz0
    · by_cases hzB : delta z ∈ B.1
      · exact Or.inr (NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_proj_mem hr hW hzB)
      · exact Or.inl
          (NormedSpace.ProjectionalSkeleton.ofPlichkoWitness_proj_notMem hr hW ⟨hzΔ, hzB⟩)
    · rw [Set.mem_singleton_iff.mp hz0, map_zero]
      exact Or.inl rfl
  have hclosed : IsClosed {z : M | P (delta z) = 0 ∨ P (delta z) = delta z} :=
    (isClosed_eq (P.continuous.comp isometry_delta.continuous) continuous_const).union
      (isClosed_eq (P.continuous.comp isometry_delta.continuous) isometry_delta.continuous)
  exact hclosed.closure_subset_iff.mpr hP_D hDx

end LipschitzFree

section Witnesses

/-- Concrete norming witness on `ℝ`: `LipZero.dualSubmodule ⊤` is `1`-norming on
`LipschitzFree ℝ (0 : ℝ)`. -/
theorem LipZero.isNormingWith_dualSubmodule_top_real :
    (LipZero.dualSubmodule (⊤ : Submodule ℝ (LipZero ℝ))).IsNormingWith 1 :=
  LipZero.isNormingWith_dualSubmodule_of_exact zero_le_one fun _ _ f ↦
    ⟨f, trivial, by rw [one_mul], fun _ _ ↦ rfl⟩

end Witnesses
