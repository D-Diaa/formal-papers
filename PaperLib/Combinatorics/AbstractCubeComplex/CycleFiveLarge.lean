module

public import PaperLib.Combinatorics.AbstractCubeComplex.CycleComplex

import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Five-Largeness and Sharpness for Cycle Cube Complexes

This module completes the analysis of the cycle cube complexes `cycleCubeComplex k` by proving
that `cycleCubeComplex k` is `5`-large (`IsFiveLarge`) for all `k ≥ 6`, while `cycleCubeComplex 4`
and `cycleCubeComplex 5` are not `5`-large (`not_isFiveLarge_four`, `not_isFiveLarge_five`),
establishing sharpness of the threshold `k ≥ 6`.

## Main declarations

- `AbstractCubeComplex.cycleCubeComplex.isFiveLarge`: for `k ≥ 6`, `cycleCubeComplex k` is
  `5`-large (each cubical $2$-ball is homeomorphic to `Set.Icc (-2 : ℝ) 2`, hence contractible).
- `AbstractCubeComplex.cycleCubeComplex.not_isFiveLarge_four`: `cycleCubeComplex 4` is not
  `5`-large.
- `AbstractCubeComplex.cycleCubeComplex.not_isFiveLarge_five`: `cycleCubeComplex 5` is not
  `5`-large.
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace AbstractCubeComplex

section CycleFiveLarge

private lemma zmodCastInj {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j₁ j₂ : ℤ}
    (h1 : -2 ≤ j₁ ∧ j₁ ≤ 2) (h2 : -2 ≤ j₂ ∧ j₂ ≤ 2)
    (heq : v + (j₁ : ZMod k) = v + (j₂ : ZMod k)) : j₁ = j₂ := by
  have hdiff : ((j₁ - j₂ : ℤ) : ZMod k) = 0 := by
    push_cast; exact sub_eq_zero.mpr (add_left_cancel heq)
  by_cases hle : j₂ ≤ j₁
  · have hm : (j₁ - j₂).toNat < k := by omega
    have hnat : ((j₁ - j₂).toNat : ZMod k) = 0 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; exact hdiff
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv; omega
  · have hm : (j₂ - j₁).toNat < k := by omega
    have hdiff' : ((j₂ - j₁ : ℤ) : ZMod k) = 0 := by
      rw [show j₂ - j₁ = -(j₁ - j₂) by ring, Int.cast_neg, hdiff, neg_zero]
    have hnat : ((j₂ - j₁).toNat : ZMod k) = 0 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; exact hdiff'
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv; omega

private lemma zmodAddOneCastInj {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j₁ j₂ : ℤ}
    (h1 : -2 ≤ j₁ ∧ j₁ ≤ 2) (h2 : -2 ≤ j₂ ∧ j₂ ≤ 2)
    (heq : v + (j₂ : ZMod k) = v + (j₁ : ZMod k) + 1) : j₂ = j₁ + 1 := by
  have hdiff : ((j₂ - (j₁ + 1) : ℤ) : ZMod k) = 0 := by
    push_cast
    have h1' : (j₂ : ZMod k) = (j₁ : ZMod k) + 1 := add_left_cancel (by linear_combination heq)
    linear_combination h1'
  by_cases hle : j₁ + 1 ≤ j₂
  · have hm : (j₂ - (j₁ + 1)).toNat < k := by omega
    have hnat : ((j₂ - (j₁ + 1)).toNat : ZMod k) = 0 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; exact hdiff
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv; omega
  · have hm : (j₁ + 1 - j₂).toNat < k := by omega
    have hdiff' : ((j₁ + 1 - j₂ : ℤ) : ZMod k) = 0 := by
      rw [show j₁ + 1 - j₂ = -(j₂ - (j₁ + 1)) by ring, Int.cast_neg, hdiff, neg_zero]
    have hnat : ((j₁ + 1 - j₂).toNat : ZMod k) = 0 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; exact hdiff'
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv; omega

private lemma cycleStepAdj {k : ℕ} (hk : 2 ≤ k) (x : ZMod k) :
    (cycleCubeComplex k).oneSkeleton.Adj x (x + 1) := by
  refine cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ ?_, .inl rfl⟩
  have hv := congrArg ZMod.val (by linear_combination -h : (1 : ZMod k) = 0)
  rw [ZMod.val_one'' (by omega : k ≠ 1), ZMod.val_zero] at hv; omega

private lemma cycleDist_add_intCast_le {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ}
    (hj : -2 ≤ j ∧ j ≤ 2) : (cycleCubeComplex k).cubicalDist v (v + (j : ZMod k)) ≤ 2 := by
  rw [cubicalDist_def, cycleCubeComplex_cubicalAdjGraph_eq]
  have hadj := cycleStepAdj (by omega : 2 ≤ k)
  rcases hj with ⟨hj1, hj2⟩
  interval_cases j
  · have h1 := (hadj (v - 1)).symm
    rw [sub_add_cancel] at h1
    have h2 := (hadj (v - 2)).symm
    rw [show (v - 2 : ZMod k) + 1 = v - 1 by ring,
      show v - 2 = v + ((-2 : ℤ) : ZMod k) by push_cast; ring] at h2
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons h1
      (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))).trans (by simp)
  · have h1 := (hadj (v - 1)).symm
    rw [sub_add_cancel, show v - 1 = v + ((-1 : ℤ) : ZMod k) by push_cast; ring] at h1
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil)).trans (by simp)
  · simp
  · have h1 := hadj v
    rw [show v + 1 = v + ((1 : ℤ) : ZMod k) by push_cast; ring] at h1
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil)).trans (by simp)
  · have h2 := hadj (v + 1)
    rw [show v + 1 + 1 = v + ((2 : ℤ) : ZMod k) by push_cast; ring] at h2
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj v)
      (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))).trans (by simp)

private lemma cycleBall_mem_exists {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    (u : { u : ZMod k // (cycleCubeComplex k).cubicalDist v u ≤ 2 }) :
    ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 ∧ u.1 = v + (j : ZMod k) := by
  rcases u with ⟨w, hw⟩
  have hu : (cycleCubeComplex k).oneSkeleton.dist v w ≤ 2 := by
    simpa [cubicalDist_def, cycleCubeComplex_cubicalAdjGraph_eq] using hw
  have hreach := (cycleCubeComplex_oneSkeleton_connected (by omega : 3 ≤ k)) v w
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp] at hu
  cases p with
  | nil => exact ⟨0, by omega, by omega, by simp⟩
  | @cons _ b _ hab p1 =>
    rcases (cycleCubeComplex_oneSkeleton_adj.mp hab).2 with rfl | hb
    · cases p1 with
      | nil => exact ⟨1, by omega, by omega, by push_cast; ring⟩
      | @cons _ c _ hbc p2 =>
        cases p2 with
        | nil =>
          rcases (cycleCubeComplex_oneSkeleton_adj.mp hbc).2 with rfl | hc
          · exact ⟨2, by omega, by omega, by push_cast; ring⟩
          · exact ⟨0, by omega, by omega, by simpa using (add_right_cancel hc).symm⟩
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hu; omega
    · cases p1 with
      | nil => exact ⟨-1, by omega, by omega, by dsimp only; rw [hb]; push_cast; ring⟩
      | @cons _ c _ hbc p2 =>
        cases p2 with
        | nil =>
          rcases (cycleCubeComplex_oneSkeleton_adj.mp hbc).2 with rfl | hc
          · exact ⟨0, by omega, by omega, by dsimp only; rw [hb]; simp⟩
          · exact ⟨-2, by omega, by omega, by dsimp only; rw [hb, hc]; push_cast; ring⟩
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hu; omega

private def posOf {k : ℕ} (v u : ZMod k) : ℝ :=
  if u = v + ((-2 : ℤ) : ZMod k) then -2
  else if u = v + ((-1 : ℤ) : ZMod k) then -1
  else if u = v + ((0 : ℤ) : ZMod k) then 0
  else if u = v + ((1 : ℤ) : ZMod k) then 1
  else if u = v + ((2 : ℤ) : ZMod k) then 2
  else 0

private lemma posOf_add_intCast {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ}
    (hj : -2 ≤ j ∧ j ≤ 2) : posOf v (v + (j : ZMod k)) = (j : ℝ) := by
  rcases hj with ⟨hj1, hj2⟩
  interval_cases j <;> dsimp only [posOf] <;> split_ifs with h1 h2 h3 h4 h5 <;> norm_num
  all_goals exfalso
  all_goals first
    | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl
    | (have h := zmodCastInj hk v (by decide) (by decide) h1; omega)
    | (have h := zmodCastInj hk v (by decide) (by decide) h2; omega)
    | (have h := zmodCastInj hk v (by decide) (by decide) h3; omega)
    | (have h := zmodCastInj hk v (by decide) (by decide) h4; omega)

private def coordB {k : ℕ} (v : ZMod k)
    (σ : ↥((cycleCubeComplex k).cubicalBall 2 v)) : ℝ :=
  (∑ u ∈ σ.1, posOf v u.1) / (σ.1.card : ℝ)

private lemma coordB_mem_Icc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    (σ : ↥((cycleCubeComplex k).cubicalBall 2 v)) : coordB v σ ∈ Set.Icc (-2 : ℝ) 2 := by
  have hne : σ.1.Nonempty := ((cycleCubeComplex k).cubicalBall 2 v).nonempty_of_mem σ.2
  have hcpos : (0 : ℝ) < (σ.1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hterm : ∀ u ∈ σ.1, (-2 : ℝ) ≤ posOf v u.1 ∧ posOf v u.1 ≤ 2 := fun u _ ↦ by
    obtain ⟨j, hj1, hj2, heq⟩ := cycleBall_mem_exists hk v u
    rw [heq, posOf_add_intCast hk v ⟨hj1, hj2⟩]
    exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
  have hlo : ∑ _u ∈ σ.1, (-2 : ℝ) ≤ ∑ u ∈ σ.1, posOf v u.1 :=
    Finset.sum_le_sum fun u hu ↦ (hterm u hu).1
  have hhi : ∑ u ∈ σ.1, posOf v u.1 ≤ ∑ _u ∈ σ.1, (2 : ℝ) :=
    Finset.sum_le_sum fun u hu ↦ (hterm u hu).2
  simp only [Finset.sum_const, nsmul_eq_mul] at hlo hhi
  exact ⟨(le_div_iff₀ hcpos).mpr (by linarith), (div_le_iff₀ hcpos).mpr (by linarith)⟩

private def toIcc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    (x : ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision.Realization) :
    Set.Icc (-2 : ℝ) 2 := by
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite ↥((cycleCubeComplex k).cubicalBall 2 v)
  refine ⟨∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ * coordB v σ, ?_⟩
  obtain ⟨hnn, hsum, _⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.2
  have hsum' : ∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ = 1 := by
    simpa [Finsupp.sum_fintype] using hsum
  have hlo : ∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ * (-2 : ℝ) ≤
      ∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ * coordB v σ :=
    Finset.sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (coordB_mem_Icc hk v σ).1 (hnn σ)
  have hhi : ∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ * coordB v σ ≤
      ∑ σ : ↥((cycleCubeComplex k).cubicalBall 2 v), x.1 σ * (2 : ℝ) :=
    Finset.sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (coordB_mem_Icc hk v σ).2 (hnn σ)
  rw [← Finset.sum_mul, hsum', one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma continuous_toIcc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) :
    Continuous (toIcc hk v) := by
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite ↥((cycleCubeComplex k).cubicalBall 2 v)
  refine Continuous.subtype_mk (continuous_finsetSum Finset.univ fun σ _ ↦ ?_) _
  exact ((continuous_apply σ).comp (continuous_realization_coe _)).mul continuous_const

private def ballV {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    { u : ZMod k // (cycleCubeComplex k).cubicalDist v u ≤ 2 } :=
  ⟨v + (j : ZMod k), cycleDist_add_intCast_le hk v hj⟩

private def vB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    ↥((cycleCubeComplex k).cubicalBall 2 v) :=
  ⟨{ballV hk v j hj}, by rw [mem_cubicalBall_iff]; simp [mem_cycleCubeComplex_iff]⟩

private def eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 1) :
    ↥((cycleCubeComplex k).cubicalBall 2 v) :=
  ⟨{ballV hk v j (by omega), ballV hk v (j + 1) (by omega)}, by
    rw [mem_cubicalBall_iff, mem_cycleCubeComplex_iff]
    right; refine ⟨v + (j : ZMod k), ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, ballV, Int.cast_add, Int.cast_one]
    congr 1; ring_nf⟩

private lemma vB_eq_of_eq {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j₁ j₂ : ℤ}
    (h1 : -2 ≤ j₁ ∧ j₁ ≤ 2) (h2 : -2 ≤ j₂ ∧ j₂ ≤ 2) (h : j₁ = j₂) :
    vB hk v j₁ h1 = vB hk v j₂ h2 := by
  subst h; rfl

private lemma vB_le_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    vB hk v j (by omega) ≤ eB hk v j hj := fun x hx ↦ by
  simp only [vB, Finset.mem_singleton] at hx
  subst hx; simp [eB]

private lemma vB_succ_le_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    vB hk v (j + 1) (by omega) ≤ eB hk v j hj := fun x hx ↦ by
  simp only [vB, Finset.mem_singleton] at hx
  subst hx; simp [eB]

private lemma card_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    (eB hk v j hj).1.card = 2 := by
  simp only [eB]
  exact Finset.card_pair (fun h ↦ by
    have := zmodCastInj hk v (by omega) (by omega) (congrArg Subtype.val h); omega)

private lemma vB_ne_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    vB hk v j (by omega) ≠ eB hk v j hj := fun heq ↦ by
  have hc := congrArg (fun σ : ↥((cycleCubeComplex k).cubicalBall 2 v) ↦ σ.1.card) heq
  rw [card_eB hk v hj] at hc; simp [vB] at hc

private lemma vB_succ_ne_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    vB hk v (j + 1) (by omega) ≠ eB hk v j hj := fun heq ↦ by
  have hc := congrArg (fun σ : ↥((cycleCubeComplex k).cubicalBall 2 v) ↦ σ.1.card) heq
  rw [card_eB hk v hj] at hc; simp [vB] at hc

private lemma coordB_vB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 2) :
    coordB v (vB hk v j hj) = (j : ℝ) := by
  simp [coordB, vB, ballV, posOf_add_intCast hk v hj]

private lemma coordB_eB {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1) :
    coordB v (eB hk v j hj) = (j : ℝ) + 1 / 2 := by
  have hne : ballV hk v j (by omega) ≠ ballV hk v (j + 1) (by omega) := fun h ↦ by
    have := zmodCastInj hk v (by omega) (by omega) (congrArg Subtype.val h); omega
  dsimp only [coordB, eB]
  rw [Finset.sum_pair hne, Finset.card_pair hne]
  dsimp only [ballV]
  rw [posOf_add_intCast hk v (by omega : -2 ≤ j ∧ j ≤ 2),
    posOf_add_intCast hk v (by omega : -2 ≤ j + 1 ∧ j + 1 ≤ 2), Int.cast_add, Int.cast_one]
  norm_num; ring

private def segPt {V : Type*} {B : AbstractCubeComplex V}
    (a b : ↥B) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    B.barycentricSubdivision.Realization := by
  classical
  let c : ↥B →₀ ℝ := (1 - r) • Finsupp.single a (1 : ℝ) + r • Finsupp.single b (1 : ℝ)
  have hsum : c.sum (fun _ s ↦ s) = 1 := by
    dsimp only [c]
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; ring
  refine ⟨c, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, hsum, ?_⟩⟩
  · intro σ
    have ha0 : (0 : ℝ) ≤ Finsupp.single a (1 : ℝ) σ := by by_cases h : a = σ <;> simp [h]
    have hb0 : (0 : ℝ) ≤ Finsupp.single b (1 : ℝ) σ := by by_cases h : b = σ <;> simp [h]
    exact add_nonneg (mul_nonneg (by linarith [hr.2]) ha0) (mul_nonneg hr.1 hb0)
  · rw [mem_barycentricSubdivision_iff]
    have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc ↦ by
      rw [hc, Finsupp.sum_zero_index] at hsum; norm_num at hsum
    refine ⟨hne, fun σ hσ τ hτ _ ↦ ?_⟩
    have hsub : c.support ⊆ {a, b} := Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset (by simp)))
      (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset (by simp))))
    have hσ' := hsub hσ; have hτ' := hsub hτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ' hτ'
    rcases hσ' with rfl | rfl <;> rcases hτ' with rfl | rfl
    · exact .inl le_rfl
    · exact .inl hab
    · exact .inr hab
    · exact .inl le_rfl

private lemma segPt_fst {V : Type*} {B : AbstractCubeComplex V}
    (a b : ↥B) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hne : a ≠ b) :
    (segPt a b hab r hr).1 a = 1 - r := by
  dsimp only [segPt]; simp [hne.symm]

private lemma segPt_snd {V : Type*} {B : AbstractCubeComplex V}
    (a b : ↥B) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hne : a ≠ b) :
    (segPt a b hab r hr).1 b = r := by
  dsimp only [segPt]; simp [hne]

private lemma segPt_ne {V : Type*} {B : AbstractCubeComplex V}
    (a b : ↥B) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) {σ : ↥B}
    (hsa : σ ≠ a) (hsb : σ ≠ b) : (segPt a b hab r hr).1 σ = 0 := by
  dsimp only [segPt]; simp [hsa.symm, hsb.symm]

private lemma sum_segPt_mul {V : Type*} {B : AbstractCubeComplex V} [Fintype ↥B]
    (a b : ↥B) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hne : a ≠ b) (f : ↥B → ℝ) :
    ∑ σ : ↥B, (segPt a b hab r hr).1 σ * f σ = (1 - r) * f a + r * f b := by
  classical
  have hsum : ∑ σ : ↥B, (segPt a b hab r hr).1 σ * f σ =
      ∑ σ ∈ ({a, b} : Finset ↥B), (segPt a b hab r hr).1 σ * f σ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    simp [segPt_ne a b hab r hr hσ.1 hσ.2]
  rw [hsum, Finset.sum_pair hne, segPt_fst a b hab r hr hne, segPt_snd a b hab r hr hne]

private def jOf (t : ℝ) : ℤ :=
  if t < -1 then -2 else if t < 0 then -1 else if t < 1 then 0 else 1

private lemma jOf_bd {t : ℝ} : -2 ≤ jOf t ∧ jOf t ≤ 1 := by
  dsimp only [jOf]; split_ifs <;> omega

private lemma jOf_itv {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    (jOf t : ℝ) ≤ t ∧ t ≤ (jOf t : ℝ) + 1 := by
  dsimp only [jOf]; rcases ht with ⟨hlo, hhi⟩
  split_ifs <;> constructor <;> push_cast <;> linarith

private lemma jOf_eq {m : ℤ} {t : ℝ} (hm1 : -2 ≤ m) (hm2 : m ≤ 1)
    (hlo : (m : ℝ) ≤ t) (hhi : t < (m : ℝ) + 1) : jOf t = m := by
  interval_cases m <;> dsimp only [jOf] <;> push_cast at hlo hhi <;>
    split_ifs <;> first | rfl | linarith

private def segPtAt {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 1)
    (t : ℝ) (ht : (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1) :
    ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision.Realization :=
  let r := t - (j : ℝ)
  if hr : r ≤ 1 / 2 then
    segPt (vB hk v j (by omega)) (eB hk v j hj) (vB_le_eB hk v hj)
      (2 * r) ⟨by linarith [ht.1], by linarith⟩
  else
    segPt (vB hk v (j + 1) (by omega)) (eB hk v j hj) (vB_succ_le_eB hk v hj)
      (2 - 2 * r) ⟨by linarith [ht.2], by linarith⟩

private lemma segPtAt_eq {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    {j₁ j₂ : ℤ} (h1 : -2 ≤ j₁ ∧ j₁ ≤ 1) (h2 : -2 ≤ j₂ ∧ j₂ ≤ 1) {t : ℝ}
    (ht1 : (j₁ : ℝ) ≤ t ∧ t ≤ (j₁ : ℝ) + 1) (ht2 : (j₂ : ℝ) ≤ t ∧ t ≤ (j₂ : ℝ) + 1)
    (heq : j₁ = j₂) : segPtAt hk v j₁ h1 t ht1 = segPtAt hk v j₂ h2 t ht2 := by
  subst heq; rfl

private lemma segPtAt_le {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1)
    {t : ℝ} (ht : (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1) (hr : t - (j : ℝ) ≤ 1 / 2) :
    segPtAt hk v j hj t ht = segPt (vB hk v j (by omega)) (eB hk v j hj) (vB_le_eB hk v hj)
      (2 * (t - (j : ℝ))) ⟨by linarith [ht.1], by linarith⟩ :=
  dite_eq_left hr

private lemma segPtAt_gt {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 1)
    {t : ℝ} (ht : (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1) (hr : ¬ t - (j : ℝ) ≤ 1 / 2) :
    segPtAt hk v j hj t ht = segPt (vB hk v (j + 1) (by omega)) (eB hk v j hj)
      (vB_succ_le_eB hk v hj) (2 - 2 * (t - (j : ℝ))) ⟨by linarith [ht.2], by linarith⟩ :=
  dite_eq_right hr

private def fromIcc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) (t : Set.Icc (-2 : ℝ) 2) :
    ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision.Realization :=
  segPtAt hk v (jOf t.1) jOf_bd t.1 (jOf_itv t.2)

private lemma toIcc_fromIcc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) :
    Function.RightInverse (fromIcc hk v) (toIcc hk v) := by
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite ↥((cycleCubeComplex k).cubicalBall 2 v)
  intro t
  apply Subtype.ext
  dsimp only [toIcc, fromIcc]
  set j := jOf t.1
  have hj : -2 ≤ j ∧ j ≤ 1 := jOf_bd
  have htj := jOf_itv t.2
  by_cases hr : t.1 - (j : ℝ) ≤ 1 / 2
  · rw [segPtAt_le hk v hj htj hr, sum_segPt_mul _ _ _ _ _ (vB_ne_eB hk v hj) (coordB v),
      coordB_vB hk v, coordB_eB hk v]
    ring
  · rw [segPtAt_gt hk v hj htj hr, sum_segPt_mul _ _ _ _ _ (vB_succ_ne_eB hk v hj) (coordB v),
      coordB_vB hk v, coordB_eB hk v, Int.cast_add, Int.cast_one]
    ring

private lemma cycleBall_cubes_cases {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    (σ : Finset { u : ZMod k // (cycleCubeComplex k).cubicalDist v u ≤ 2 })
    (hσ : σ ∈ (cycleCubeComplex k).cubicalBall 2 v) :
    (∃ j : ℤ, ∃ hj : -2 ≤ j ∧ j ≤ 2, σ = (vB hk v j hj).1) ∨
      (∃ j : ℤ, ∃ hj : -2 ≤ j ∧ j ≤ 1, σ = (eB hk v j hj).1) := by
  rw [mem_cubicalBall_iff, mem_cycleCubeComplex_iff] at hσ
  rcases hσ with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hne : σ.Nonempty := by
      have : (σ.image Subtype.val).Nonempty := hi ▸ Finset.singleton_nonempty i
      exact Finset.image_nonempty.mp this
    obtain ⟨u, hu⟩ := hne
    have hsing : σ = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw ↦ by
        have hwu : w.1 = u.1 := by
          have hw' : w.1 ∈ ({i} : Finset (ZMod k)) := hi ▸ Finset.mem_image_of_mem _ hw
          have hu' : u.1 ∈ ({i} : Finset (ZMod k)) := hi ▸ Finset.mem_image_of_mem _ hu
          simp only [Finset.mem_singleton] at hw' hu'; exact hw'.trans hu'.symm
        exact Subtype.ext hwu⟩
    obtain ⟨j, hj1, hj2, heq⟩ := cycleBall_mem_exists hk v u
    left; refine ⟨j, ⟨hj1, hj2⟩, hsing.trans ?_⟩
    simp only [vB, ballV]; congr 1; exact Subtype.ext heq
  · have hi_mem : i ∈ σ.image Subtype.val := hi ▸ Finset.mem_insert_self i {i + 1}
    have hi1_mem : i + 1 ∈ σ.image Subtype.val :=
      hi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (i + 1))
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hi_mem
    obtain ⟨u₂, hu₂, hu₂eq⟩ := Finset.mem_image.mp hi1_mem
    obtain ⟨j₁, h1a, h1b, hj1⟩ := cycleBall_mem_exists hk v u₁
    obtain ⟨j₂, h2a, h2b, hj2⟩ := cycleBall_mem_exists hk v u₂
    have hj_succ : j₂ = j₁ + 1 := zmodAddOneCastInj hk v ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      (by linear_combination hj2.symm + hu₂eq + hj1)
    have hj1_bd : -2 ≤ j₁ ∧ j₁ ≤ 1 := ⟨h1a, by omega⟩
    right; refine ⟨j₁, hj1_bd, ?_⟩
    ext w
    simp only [eB, ballV, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      have hw' : w.1 ∈ ({u₁.1, u₁.1 + 1} : Finset (ZMod k)) :=
        hi ▸ Finset.mem_image_of_mem _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with h | h
      · left; exact Subtype.ext (h.trans hj1)
      · right; exact Subtype.ext (by push_cast; rw [h, hj1]; ring)
    · rintro (rfl | rfl)
      · exact (Subtype.ext hj1.symm :
          (⟨v + ↑j₁, cycleDist_add_intCast_le hk v ⟨h1a, h1b⟩⟩ :
            { u // (cycleCubeComplex k).cubicalDist v u ≤ 2 }) = u₁) ▸ hu₁
      · exact (Subtype.ext (by dsimp only; rw [hj2, hj_succ]) :
          (⟨v + ↑(j₁ + 1), cycleDist_add_intCast_le hk v (by omega)⟩ :
            { u // (cycleCubeComplex k).cubicalDist v u ≤ 2 }) = u₂) ▸ hu₂

private lemma cycleBall_simplex_subset_lt {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    {S : Finset ↥((cycleCubeComplex k).cubicalBall 2 v)}
    (hch : IsChain (· ≤ ·) (S : Set ↥((cycleCubeComplex k).cubicalBall 2 v)))
    {a b : ↥((cycleCubeComplex k).cubicalBall 2 v)} (ha : a ∈ S) (hb : b ∈ S) (hlt : a.1 ⊂ b.1) :
    ∃ j : ℤ, ∃ hj : -2 ≤ j ∧ j ≤ 1,
      S ⊆ {vB hk v j (by omega), eB hk v j hj} ∨
        S ⊆ {vB hk v (j + 1) (by omega), eB hk v j hj} := by
  have hle : ∀ c ∈ S, a ≤ c ∨ c ≤ a := fun c hc ↦
    if hca : a = c then .inl (hca ▸ le_rfl) else hch ha hc hca
  rcases cycleBall_cubes_cases hk v a.1 a.2 with ⟨j, hj, haeq⟩ | ⟨j, hj, haeq⟩ <;>
    rcases cycleBall_cubes_cases hk v b.1 b.2 with ⟨m, hm, hbeq⟩ | ⟨m, hm, hbeq⟩
  · exfalso
    have h1 : a.1.card = 1 := by rw [haeq]; simp [vB]
    have h2 : b.1.card = 1 := by rw [hbeq]; simp [vB]
    have := Finset.card_lt_card hlt; omega
  · have hc_mem : ∀ c ∈ S, c = a ∨ c = b := fun c hc ↦ by
      rcases hle c hc with hac | hca
      · rcases cycleBall_cubes_cases hk v c.1 c.2 with ⟨n, hn, hceq⟩ | ⟨n, hn, hceq⟩
        · have h1 : a.1.card = 1 := by rw [haeq]; simp [vB]
          have h2 : c.1.card = 1 := by rw [hceq]; simp [vB]
          exact .inl (Subtype.ext (Finset.eq_of_subset_of_card_le hac (by omega)).symm)
        · by_cases hbc : b = c
          · exact .inr hbc.symm
          · exfalso
            have hnb : b.1.card = 2 := by rw [hbeq]; exact card_eB hk v hm
            have hnc : c.1.card = 2 := by rw [hceq]; exact card_eB hk v hn
            rcases hch hb hc hbc with hle_bc | hle_cb
            · exact hbc (Subtype.ext (Finset.eq_of_subset_of_card_le hle_bc (by omega)))
            · exact hbc (Subtype.ext (Finset.eq_of_subset_of_card_le hle_cb (by omega)).symm)
      · have h1 : a.1.card = 1 := by rw [haeq]; simp [vB]
        rcases cycleBall_cubes_cases hk v c.1 c.2 with ⟨n, hn, hceq⟩ | ⟨n, hn, hceq⟩
        · have h2 : c.1.card = 1 := by rw [hceq]; simp [vB]
          exact .inl (Subtype.ext (Finset.eq_of_subset_of_card_le hca (by omega)))
        · exfalso
          have hc2 : c.1.card = 2 := by rw [hceq]; exact card_eB hk v hn
          have := Finset.card_le_card hca; omega
    have hau : (vB hk v j hj).1 ⊆ (eB hk v m hm).1 := haeq ▸ hbeq ▸ hlt.subset
    have hmem := hau (Finset.mem_singleton_self _)
    simp only [eB, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hmem | hmem
    · have hj_eq : j = m := zmodCastInj hk v hj (by omega) (congrArg Subtype.val hmem)
      refine ⟨m, hm, .inl fun c hc ↦ ?_⟩
      rcases hc_mem c hc with rfl | rfl
      · simp [Subtype.ext haeq, vB_eq_of_eq hk v hj (by omega) hj_eq]
      · simp [Subtype.ext hbeq]
    · have hj_eq : j = m + 1 := zmodCastInj hk v hj (by omega) (congrArg Subtype.val hmem)
      refine ⟨m, hm, .inr fun c hc ↦ ?_⟩
      rcases hc_mem c hc with rfl | rfl
      · simp [Subtype.ext haeq, vB_eq_of_eq hk v hj (by omega) hj_eq]
      · simp [Subtype.ext hbeq]
  · exfalso
    have h1 : a.1.card = 2 := by rw [haeq]; exact card_eB hk v hj
    have h2 : b.1.card = 1 := by rw [hbeq]; simp [vB]
    have := Finset.card_lt_card hlt; omega
  · exfalso
    have h1 : a.1.card = 2 := by rw [haeq]; exact card_eB hk v hj
    have h2 : b.1.card = 2 := by rw [hbeq]; exact card_eB hk v hm
    have := Finset.card_lt_card hlt; omega

private lemma cycleBall_simplex_subset {k : ℕ} (hk : 6 ≤ k) (v : ZMod k)
    {S : Finset ↥((cycleCubeComplex k).cubicalBall 2 v)}
    (hS : S ∈ ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision) :
    ∃ j : ℤ, ∃ hj : -2 ≤ j ∧ j ≤ 1,
      S ⊆ {vB hk v j (by omega), eB hk v j hj} ∨
        S ⊆ {vB hk v (j + 1) (by omega), eB hk v j hj} := by
  classical
  rw [mem_barycentricSubdivision_iff] at hS
  obtain ⟨⟨a, ha⟩, hch⟩ := hS
  by_cases hlen : ∃ b ∈ S, a ≠ b
  · obtain ⟨b, hb, hab⟩ := hlen
    rcases hch ha hb hab with hle_ab | hle_ba
    · exact cycleBall_simplex_subset_lt hk v hch ha hb
        (Finset.ssubset_iff_subset_ne.mpr ⟨hle_ab, fun h ↦ hab (Subtype.ext h)⟩)
    · exact cycleBall_simplex_subset_lt hk v hch hb ha
        (Finset.ssubset_iff_subset_ne.mpr ⟨hle_ba, fun h ↦ hab (Subtype.ext h.symm)⟩)
  · push Not at hlen
    rcases cycleBall_cubes_cases hk v a.1 a.2 with ⟨j, hj, haeq⟩ | ⟨j, hj, haeq⟩
    · by_cases hj2 : j ≤ 1
      · refine ⟨j, ⟨hj.1, hj2⟩, .inl fun c hc ↦ ?_⟩
        rw [← hlen c hc, show a = vB hk v j hj from Subtype.ext haeq]
        exact Finset.mem_insert_self _ _
      · have hjeq : j = 2 := by omega
        refine ⟨1, by omega, .inr fun c hc ↦ ?_⟩
        rw [← hlen c hc, show a = vB hk v (1 + 1) (by omega) from
          (Subtype.ext haeq).trans (vB_eq_of_eq hk v hj (by omega) (by omega))]
        exact Finset.mem_insert_self _ _
    · refine ⟨j, hj, .inl fun c hc ↦ ?_⟩
      rw [← hlen c hc, show a = eB hk v j hj from Subtype.ext haeq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma vB_ne_vB_succ {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {m : ℤ}
    (hm : -2 ≤ m ∧ m ≤ 1) : vB hk v m (by omega) ≠ vB hk v (m + 1) (by omega) := fun heq ↦ by
  have hmem : ballV hk v m (by omega) ∈ (vB hk v (m + 1) (by omega)).1 :=
    heq ▸ Finset.mem_singleton_self _
  simp only [vB, Finset.mem_singleton] at hmem
  have := zmodCastInj hk v (by omega) (by omega) (congrArg Subtype.val hmem)
  omega

private lemma eB_ne_eB_succ {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) {m : ℤ}
    (hm : -2 ≤ m ∧ m + 1 ≤ 1) : eB hk v m (by omega) ≠ eB hk v (m + 1) (by omega) := fun heq ↦ by
  have hmem : ballV hk v m (by omega) ∈ (eB hk v (m + 1) (by omega)).1 :=
    heq ▸ Finset.mem_insert_self _ _
  simp only [eB, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;>
    have := zmodCastInj hk v (by omega) (by omega) (congrArg Subtype.val h) <;> omega

private lemma fromIcc_toIcc {k : ℕ} (hk : 6 ≤ k) (v : ZMod k) :
    Function.LeftInverse (fromIcc hk v) (toIcc hk v) := by
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite ↥((cycleCubeComplex k).cubicalBall 2 v)
  intro x
  obtain ⟨hnn, hsum, hsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.2
  rcases cycleBall_simplex_subset hk v hsupp with ⟨m, hm, hsub | hsub⟩
  · have hzero : ∀ σ ∉ ({vB hk v m (by omega), eB hk v m hm} : Finset _), x.1 σ = 0 :=
      fun σ hσ ↦ Finsupp.notMem_support_iff.mp fun h ↦ hσ (hsub h)
    have hxsum : x.1 (vB hk v m (by omega)) + x.1 (eB hk v m hm) = 1 := by
      rw [← hsum, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl),
        Finset.sum_pair (vB_ne_eB hk v hm)]
    have hxv : x.1 (vB hk v m (by omega)) = 1 - x.1 (eB hk v m hm) := by linarith
    have ht_val : (toIcc hk v x).1 = (m : ℝ) + 1 / 2 * x.1 (eB hk v m hm) := by
      dsimp only [toIcc]
      rw [← Finset.sum_subset (Finset.subset_univ ({vB hk v m (by omega), eB hk v m hm} : Finset _))
          (fun σ _ hσ ↦ by simp [hzero σ hσ]),
        Finset.sum_pair (vB_ne_eB hk v hm), coordB_vB hk v, coordB_eB hk v, hxv]
      ring
    have hbd_e : 0 ≤ x.1 (eB hk v m hm) ∧ x.1 (eB hk v m hm) ≤ 1 :=
      ⟨hnn _, by linarith [hnn (vB hk v m (by omega))]⟩
    have hj_eq : jOf (toIcc hk v x).1 = m := jOf_eq hm.1 hm.2
      (by linarith [hbd_e.1]) (by linarith [hbd_e.2])
    have htm : (m : ℝ) ≤ (toIcc hk v x).1 ∧ (toIcc hk v x).1 ≤ (m : ℝ) + 1 :=
      ⟨by linarith [hbd_e.1], by linarith [hbd_e.2]⟩
    dsimp only [fromIcc]
    rw [segPtAt_eq hk v jOf_bd hm (jOf_itv (toIcc hk v x).2) htm hj_eq,
      segPtAt_le hk v hm htm (by linarith [hbd_e.2])]
    apply Subtype.ext; ext σ
    by_cases h1 : σ = vB hk v m (by omega)
    · subst h1; rw [segPt_fst _ _ _ _ _ (vB_ne_eB hk v hm)]; linarith
    · by_cases h2 : σ = eB hk v m hm
      · subst h2; rw [segPt_snd _ _ _ _ _ (vB_ne_eB hk v hm)]; linarith
      · rw [segPt_ne _ _ _ _ _ h1 h2]; exact (hzero σ (by simp [h1, h2])).symm
  · have hzero : ∀ σ ∉ ({vB hk v (m + 1) (by omega), eB hk v m hm} : Finset _), x.1 σ = 0 :=
      fun σ hσ ↦ Finsupp.notMem_support_iff.mp fun h ↦ hσ (hsub h)
    have hxsum : x.1 (vB hk v (m + 1) (by omega)) + x.1 (eB hk v m hm) = 1 := by
      rw [← hsum, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl),
        Finset.sum_pair (vB_succ_ne_eB hk v hm)]
    have hxe : x.1 (eB hk v m hm) = 1 - x.1 (vB hk v (m + 1) (by omega)) := by linarith
    have ht_val : (toIcc hk v x).1 = (m : ℝ) + (1 + x.1 (vB hk v (m + 1) (by omega))) / 2 := by
      dsimp only [toIcc]
      rw [← Finset.sum_subset
          (Finset.subset_univ ({vB hk v (m + 1) (by omega), eB hk v m hm} : Finset _))
          (fun σ _ hσ ↦ by simp [hzero σ hσ]),
        Finset.sum_pair (vB_succ_ne_eB hk v hm), coordB_vB hk v, coordB_eB hk v, hxe]
      push_cast; ring
    have hbd_v : 0 ≤ x.1 (vB hk v (m + 1) (by omega)) ∧
        x.1 (vB hk v (m + 1) (by omega)) ≤ 1 :=
      ⟨hnn _, by linarith [hnn (eB hk v m hm)]⟩
    by_cases hv1 : x.1 (vB hk v (m + 1) (by omega)) = 1
    · have he0 : x.1 (eB hk v m hm) = 0 := by linarith
      have ht1 : (toIcc hk v x).1 = (m : ℝ) + 1 := by linarith
      by_cases hm1 : m = 1
      · subst hm1
        have ht2 : (toIcc hk v x).1 = 2 := by push_cast at ht1; linarith
        have hj_eq : jOf (toIcc hk v x).1 = 1 := by dsimp only [jOf]; rw [ht2]; norm_num
        have htm : ((1 : ℤ) : ℝ) ≤ (toIcc hk v x).1 ∧ (toIcc hk v x).1 ≤ ((1 : ℤ) : ℝ) + 1 := by
          push_cast; exact ⟨by linarith, by linarith⟩
        dsimp only [fromIcc]
        rw [segPtAt_eq hk v jOf_bd (by omega : -2 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 1)
            (jOf_itv (toIcc hk v x).2) htm hj_eq,
          segPtAt_gt hk v (by omega : -2 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 1) htm (by push_cast; linarith)]
        apply Subtype.ext; ext σ
        by_cases h1 : σ = vB hk v (1 + 1) (by omega)
        · subst h1
          rw [segPt_fst _ _ _ _ _ (vB_succ_ne_eB hk v (by omega : -2 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 1))]
          rw [ht2, hv1]; norm_num
        · by_cases h2 : σ = eB hk v 1 (by omega)
          · subst h2
            rw [segPt_snd _ _ _ _ _ (vB_succ_ne_eB hk v (by omega : -2 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 1))]
            linarith
          · rw [segPt_ne _ _ _ _ _ h1 h2]
            refine (hzero σ ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h1, h2⟩
      · have hm1_lt : m + 1 ≤ 1 := by omega
        have hj_eq : jOf (toIcc hk v x).1 = m + 1 :=
          jOf_eq (by omega) hm1_lt (by push_cast; linarith) (by push_cast; linarith)
        have htm : ((m + 1 : ℤ) : ℝ) ≤ (toIcc hk v x).1 ∧
            (toIcc hk v x).1 ≤ ((m + 1 : ℤ) : ℝ) + 1 := by
          push_cast; exact ⟨by linarith, by linarith⟩
        dsimp only [fromIcc]
        rw [segPtAt_eq hk v jOf_bd (by omega : -2 ≤ m + 1 ∧ m + 1 ≤ 1)
            (jOf_itv (toIcc hk v x).2) htm hj_eq,
          segPtAt_le hk v (by omega : -2 ≤ m + 1 ∧ m + 1 ≤ 1) htm (by push_cast; linarith)]
        apply Subtype.ext; ext σ
        by_cases h1 : σ = vB hk v (m + 1) (by omega)
        · subst h1
          rw [segPt_fst _ _ _ _ _ (vB_ne_eB hk v (by omega : -2 ≤ m + 1 ∧ m + 1 ≤ 1))]
          push_cast; linarith
        · by_cases h2 : σ = eB hk v (m + 1) (by omega)
          · subst h2
            rw [segPt_snd _ _ _ _ _ (vB_ne_eB hk v (by omega : -2 ≤ m + 1 ∧ m + 1 ≤ 1))]
            push_cast
            have : (2 : ℝ) * ((toIcc hk v x).1 - ((m : ℝ) + 1)) = 0 := by linarith
            rw [this]
            refine (hzero _ ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h1, (eB_ne_eB_succ hk v ⟨hm.1, hm1_lt⟩).symm⟩
          · rw [segPt_ne _ _ _ _ _ h1 h2]
            by_cases h3 : σ = eB hk v m hm
            · subst h3; exact he0.symm
            · exact (hzero σ (by simp [h1, h3])).symm
    · have hv_lt1 : x.1 (vB hk v (m + 1) (by omega)) < 1 := lt_of_le_of_ne hbd_v.2 hv1
      have hj_eq : jOf (toIcc hk v x).1 = m :=
        jOf_eq hm.1 hm.2 (by linarith [hbd_v.1]) (by linarith)
      have htm : (m : ℝ) ≤ (toIcc hk v x).1 ∧ (toIcc hk v x).1 ≤ (m : ℝ) + 1 :=
        ⟨by linarith [hbd_v.1], by linarith⟩
      dsimp only [fromIcc]
      rw [segPtAt_eq hk v jOf_bd hm (jOf_itv (toIcc hk v x).2) htm hj_eq]
      by_cases hpos : 0 < x.1 (vB hk v (m + 1) (by omega))
      · rw [segPtAt_gt hk v hm htm (by linarith)]
        apply Subtype.ext; ext σ
        by_cases h1 : σ = vB hk v (m + 1) (by omega)
        · subst h1; rw [segPt_fst _ _ _ _ _ (vB_succ_ne_eB hk v hm)]; linarith
        · by_cases h2 : σ = eB hk v m hm
          · subst h2; rw [segPt_snd _ _ _ _ _ (vB_succ_ne_eB hk v hm)]; linarith
          · rw [segPt_ne _ _ _ _ _ h1 h2]; exact (hzero σ (by simp [h1, h2])).symm
      · have hv0 : x.1 (vB hk v (m + 1) (by omega)) = 0 :=
          le_antisymm (not_lt.mp hpos) hbd_v.1
        have he1 : x.1 (eB hk v m hm) = 1 := by linarith
        rw [segPtAt_le hk v hm htm (by linarith)]
        apply Subtype.ext; ext σ
        by_cases h1 : σ = vB hk v m (by omega)
        · subst h1; rw [segPt_fst _ _ _ _ _ (vB_ne_eB hk v hm)]
          have : (1 : ℝ) - 2 * ((toIcc hk v x).1 - (m : ℝ)) = 0 := by linarith
          rw [this]
          refine (hzero _ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨vB_ne_vB_succ hk v hm, vB_ne_eB hk v hm⟩
        · by_cases h2 : σ = eB hk v m hm
          · subst h2; rw [segPt_snd _ _ _ _ _ (vB_ne_eB hk v hm)]; linarith
          · rw [segPt_ne _ _ _ _ _ h1 h2]
            by_cases h3 : σ = vB hk v (m + 1) (by omega)
            · subst h3; exact hv0.symm
            · exact (hzero σ (by simp [h2, h3])).symm

/-- For `k ≥ 6`, `cycleCubeComplex k` is `5`-large (`IsFiveLarge`): each cubical $2$-ball
realization is homeomorphic to `[-2, 2]`, hence contractible. -/
theorem cycleCubeComplex.isFiveLarge {k : ℕ} (hk : 6 ≤ k) :
    (cycleCubeComplex k).IsFiveLarge := by
  have : NeZero k := ⟨by omega⟩
  rw [isFiveLarge_iff]
  refine ⟨cycleCubeComplex.isLocallyFiveLarge k, fun v ↦ ?_⟩
  let e : ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision.Realization ≃
      Set.Icc (-2 : ℝ) 2 :=
    ⟨toIcc hk v, fromIcc hk v, fromIcc_toIcc hk v, toIcc_fromIcc hk v⟩
  have hhomeo :
      ((cycleCubeComplex k).cubicalBall 2 v).barycentricSubdivision.Realization ≃ₜ
        Set.Icc (-2 : ℝ) 2 :=
    Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_toIcc hk v)
  have hcon : ContractibleSpace (Set.Icc (-2 : ℝ) 2) :=
    (convex_Icc (-2 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
  exact hhomeo.contractibleSpace

private lemma cycleCubeComplex_not_isFiveLarge_of_ball_univ {k : ℕ} (hk : 3 ≤ k)
    (hball : ∀ u : ZMod k, (cycleCubeComplex k).cubicalDist 0 u ≤ 2) :
    ¬ (cycleCubeComplex k).IsFiveLarge := by
  classical
  intro h5
  have : NeZero k := ⟨by omega⟩
  obtain ⟨_, hcon⟩ := isFiveLarge_iff.mp h5
  have hcon0 := hcon (0 : ZMod k)
  let B := (cycleCubeComplex k).cubicalBall 2 (0 : ZMod k)
  let eV : { u : ZMod k // (cycleCubeComplex k).cubicalDist 0 u ≤ 2 } ≃ ZMod k :=
    { toFun := Subtype.val
      invFun := fun u ↦ ⟨u, hball u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eC : ↥B ≃ ↥(cycleCubeComplex k) :=
    { toFun := fun s ↦ ⟨s.1.image eV, (mem_cubicalBall_iff).mp s.2⟩
      invFun := fun s ↦ ⟨s.1.image eV.symm, by
        rw [mem_cubicalBall_iff, Finset.image_image]
        have heq : s.1.image (Subtype.val ∘ eV.symm) = s.1 := by
          ext u; simp [eV]
        rw [heq]; exact s.2⟩
      left_inv := fun s ↦ Subtype.ext (by
        ext ⟨u, hu⟩
        simp only [Finset.mem_image, eV]
        constructor
        · rintro ⟨a, ⟨w, hw, rfl⟩, h⟩
          exact Subtype.ext (congrArg Subtype.val h) ▸ hw
        · intro h
          exact ⟨u, ⟨⟨u, hu⟩, h, rfl⟩, rfl⟩)
      right_inv := fun s ↦ Subtype.ext (by
        ext u; simp only [Finset.mem_image, eV]
        constructor
        · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩; exact hw
        · intro h; exact ⟨⟨u, hball u⟩, ⟨u, h, rfl⟩, rfl⟩) }
  let f : B.barycentricSubdivision.Realization →
      (cycleCubeComplex k).barycentricSubdivision.Realization := fun x ↦
    ⟨x.1.equivMapDomain eC, TauCeti.mem_standardGeometricComplex_space_iff.mpr (by
      obtain ⟨hnn, hsum, hsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.2
      refine ⟨fun σ ↦ by rw [Finsupp.equivMapDomain_apply]; exact hnn _, ?_, ?_⟩
      · rw [Finsupp.equivMapDomain_eq_mapDomain,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hsum]
      · rw [mem_barycentricSubdivision_iff]
        rw [mem_barycentricSubdivision_iff] at hsupp
        refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
        · obtain ⟨σ, hσ⟩ := hsupp.1
          refine ⟨eC σ, Finsupp.mem_support_iff.mpr ?_⟩
          rw [Finsupp.equivMapDomain_apply, eC.symm_apply_apply]
          exact Finsupp.mem_support_iff.mp hσ
        · have ha' : eC.symm a ∈ x.1.support := by
            simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using ha
          have hb' : eC.symm b ∈ x.1.support := by
            simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hb
          have hne : eC.symm a ≠ eC.symm b := fun h ↦ hab (eC.symm.injective h)
          rcases hsupp.2 ha' hb' hne with hle | hle
          · left
            have hsub : (eC (eC.symm a)).1 ⊆ (eC (eC.symm b)).1 :=
              Finset.image_subset_image (f := eV) hle
            rwa [eC.apply_symm_apply, eC.apply_symm_apply] at hsub
          · right
            have hsub : (eC (eC.symm b)).1 ⊆ (eC (eC.symm a)).1 :=
              Finset.image_subset_image (f := eV) hle
            rwa [eC.apply_symm_apply, eC.apply_symm_apply] at hsub)⟩
  let g : (cycleCubeComplex k).barycentricSubdivision.Realization →
      B.barycentricSubdivision.Realization := fun y ↦
    ⟨y.1.equivMapDomain eC.symm, TauCeti.mem_standardGeometricComplex_space_iff.mpr (by
      obtain ⟨hnn, hsum, hsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp y.2
      refine ⟨fun σ ↦ by rw [Finsupp.equivMapDomain_apply]; exact hnn _, ?_, ?_⟩
      · rw [Finsupp.equivMapDomain_eq_mapDomain,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hsum]
      · rw [mem_barycentricSubdivision_iff]
        rw [mem_barycentricSubdivision_iff] at hsupp
        refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
        · obtain ⟨σ, hσ⟩ := hsupp.1
          refine ⟨eC.symm σ, Finsupp.mem_support_iff.mpr ?_⟩
          rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, eC.apply_symm_apply]
          exact Finsupp.mem_support_iff.mp hσ
        · have ha' : eC a ∈ y.1.support := by
            simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using ha
          have hb' : eC b ∈ y.1.support := by
            simpa [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] using hb
          have hne : eC a ≠ eC b := fun h ↦ hab (eC.injective h)
          rcases hsupp.2 ha' hb' hne with hle | hle
          · left
            have hsub : (eC.symm (eC a)).1 ⊆ (eC.symm (eC b)).1 :=
              Finset.image_subset_image (f := eV.symm) hle
            rwa [eC.symm_apply_apply, eC.symm_apply_apply] at hsub
          · right
            have hsub : (eC.symm (eC b)).1 ⊆ (eC.symm (eC a)).1 :=
              Finset.image_subset_image (f := eV.symm) hle
            rwa [eC.symm_apply_apply, eC.symm_apply_apply] at hsub)⟩
  have heq_fg : Function.LeftInverse g f ∧ Function.RightInverse g f :=
    ⟨fun x ↦ Subtype.ext (by ext σ; simp [f, g, Finsupp.equivMapDomain_apply]),
     fun y ↦ Subtype.ext (by ext σ; simp [f, g, Finsupp.equivMapDomain_apply])⟩
  let eqv : B.barycentricSubdivision.Realization ≃
      (cycleCubeComplex k).barycentricSubdivision.Realization :=
    ⟨f, g, heq_fg.1, heq_fg.2⟩
  have hcont_f : Continuous f := by
    have hce := (cycleCubeComplex k).barycentricSubdivision.isClosedEmbedding_realization_coe
      (Set.toFinite _)
    refine hce.isEmbedding.continuous_iff.mpr (continuous_pi fun σ ↦ ?_)
    have happly : (fun a : B.barycentricSubdivision.Realization ↦
        ((fun x : (cycleCubeComplex k).barycentricSubdivision.Realization ↦
          (x.1 : ↥(cycleCubeComplex k) → ℝ)) ∘ f) a σ) =
        fun x ↦ x.1 (eC.symm σ) := funext fun x ↦ by
      simp [f, Finsupp.equivMapDomain_apply]
    rw [happly]
    exact (continuous_apply (eC.symm σ)).comp (continuous_realization_coe _)
  have hhomeo : B.barycentricSubdivision.Realization ≃ₜ
      (cycleCubeComplex k).barycentricSubdivision.Realization :=
    Continuous.homeoOfEquivCompactToT2 (f := eqv) hcont_f
  obtain ⟨hS1⟩ := cycleCubeComplex_realization_homeo_addCircle hk
  have hconC : ContractibleSpace (cycleCubeComplex k).barycentricSubdivision.Realization :=
    hhomeo.symm.contractibleSpace
  have hconS1 : ContractibleSpace (AddCircle (k : ℝ)) := hS1.symm.contractibleSpace
  exact AddCircle.not_contractibleSpace (k : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne k)) hconS1

/-- `cycleCubeComplex 4` is **not** `5`-large (`¬ IsFiveLarge`): the cubical $2$-ball around `0`
already equals all of `cycleCubeComplex 4`, whose realization is $S^1$ (not contractible). -/
theorem cycleCubeComplex.not_isFiveLarge_four : ¬ (cycleCubeComplex 4).IsFiveLarge := by
  refine cycleCubeComplex_not_isFiveLarge_of_ball_univ (by omega) fun u ↦ ?_
  rw [cubicalDist_def, cycleCubeComplex_cubicalAdjGraph_eq]
  have hadj := cycleStepAdj (k := 4) (by omega)
  fin_cases u
  · change (cycleCubeComplex 4).oneSkeleton.dist 0 0 ≤ 2; rw [SimpleGraph.dist_self]; simp
  · exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 0) SimpleGraph.Walk.nil)).trans
      (by simp)
  · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 0)
      (SimpleGraph.Walk.cons (hadj 1) SimpleGraph.Walk.nil))
  · exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 3).symm SimpleGraph.Walk.nil)).trans
      (by simp)

/-- `cycleCubeComplex 5` is **not** `5`-large (`¬ IsFiveLarge`): the cubical $2$-ball around `0`
already equals all of `cycleCubeComplex 5`, whose realization is $S^1$ (not contractible). -/
theorem cycleCubeComplex.not_isFiveLarge_five : ¬ (cycleCubeComplex 5).IsFiveLarge := by
  refine cycleCubeComplex_not_isFiveLarge_of_ball_univ (by omega) fun u ↦ ?_
  rw [cubicalDist_def, cycleCubeComplex_cubicalAdjGraph_eq]
  have hadj := cycleStepAdj (k := 5) (by omega)
  fin_cases u
  · change (cycleCubeComplex 5).oneSkeleton.dist 0 0 ≤ 2; rw [SimpleGraph.dist_self]; simp
  · exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 0) SimpleGraph.Walk.nil)).trans
      (by simp)
  · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 0)
      (SimpleGraph.Walk.cons (hadj 1) SimpleGraph.Walk.nil))
  · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 4).symm
      (SimpleGraph.Walk.cons (hadj 3).symm SimpleGraph.Walk.nil))
  · exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons (hadj 4).symm SimpleGraph.Walk.nil)).trans
      (by simp)

end CycleFiveLarge

end AbstractCubeComplex
