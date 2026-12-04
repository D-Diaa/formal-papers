/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelFormBridge
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length

/-!
# Ample Cones, Wall-Descent Vanishing, Weak Lefschetz, and the Left-Tensor Hard Lefschetz Engine

This file supplies the geometric and algebraic engine for the Elias–Williamson Hodge–Riemann
induction on Soergel bimodules:

* **Part 1 — Ample & wall-ample cones and Coxeter left-descent lemma**:
  `IsAmple`, `IsWallAmple`, existence (`exists_isAmple`, `exists_isWallAmple`), segment convexity
  (`IsAmple.segment`, `IsAmple.segment_to_wall`), wall-to-ample perturbation
  (`IsWallAmple.exists_pos_perturb_ample`), root positivity on `inversions`,
  `inversions_mul_ofIdx_right`, and `coxeter_left_descent_of_right_ascent`.
* **Part 2 — Wall-descent vanishing lemma**:
  `lefschetzForm_frobRightSpace_diag_eq_zero_of_ker`,
  `lefschetzForm_frobRight_diag_eq_zero_of_ker`, and its form-preserving morphism corollary
  `lefschetzForm_eq_zero_of_hom_frobRight_ker`.
* **Part 3 — `WeakLefschetz`, right-tensor propagation, and isotropicity**:
  `frobRightCounit`, `frobRightLeftForm_rsmul_ι`, `WeakLefschetz`, `WeakLefschetz.regular`,
  `WeakLefschetz.pullback`, `WeakLefschetz.frobTensorRight_eq`, and
  `leftForm_comp_eq_zero_of_adjoint_zero`.
* **Part 4 — Left-tensor global Hard Lefschetz engine and segment homotopy**:
  `frobLeftShiftMap`, `leftSpec_frobLeft_pow_diag_of_wl`, `hardLefschetz_of_leftTensor_wl`,
  `satisfiesHR_ample_of_exists_and_forall_HL`, `satisfiesHR_wall_of_ample_and_HL`, and
  `exists_ample_satisfiesHR_frobTensorRight`.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti SoergelKV
open LinearMap (BilinForm)
open scoped DirectSum

universe uι uF uM uN

/-! ### Part 1: Ample Cone, Wall-Ample Cone & Coxeter Left-Descent Lemma -/

section AmpleCone

variable {ι : Type uι} {M : Type uM} {N : Type uN}
  [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]
  (P : RootPairing ι ℝ M N) (b : P.Base)

/-- An element `ρ : N` is ample relative to base `b` if every simple root pairs positively with
`ρ`. -/
def IsAmple (ρ : N) : Prop :=
  ∀ i : b.support, 0 < P.root' i.1 ρ

/-- An element `ρ₀ : N` is wall-ample on the `s`-wall if `⟨α_s, ρ₀⟩ = 0` and every other simple
root pairs positively with `ρ₀`. -/
def IsWallAmple (s : b.support) (ρ₀ : N) : Prop :=
  P.root' s.1 ρ₀ = 0 ∧ ∀ i : b.support, i ≠ s → 0 < P.root' i.1 ρ₀

@[simp]
theorem isAmple_iff {ρ : N} : IsAmple P b ρ ↔ ∀ i : b.support, 0 < P.root' i.1 ρ := Iff.rfl

@[simp]
theorem isWallAmple_iff {s : b.support} {ρ₀ : N} :
    IsWallAmple P b s ρ₀ ↔ P.root' s.1 ρ₀ = 0 ∧ ∀ i : b.support, i ≠ s → 0 < P.root' i.1 ρ₀ :=
  Iff.rfl

theorem IsAmple.root'_pos {ρ : N} (hρ : IsAmple P b ρ) {i : ι} (hi : i ∈ b.support) :
    0 < P.root' i ρ := hρ ⟨i, hi⟩

theorem IsWallAmple.root'_eq_zero {s : b.support} {ρ₀ : N} (hρ₀ : IsWallAmple P b s ρ₀) :
    P.root' s.1 ρ₀ = 0 := hρ₀.1

theorem IsWallAmple.root'_pos_of_ne {s : b.support} {ρ₀ : N} (hρ₀ : IsWallAmple P b s ρ₀)
    {i : ι} (hi : i ∈ b.support) (hne : i ≠ s.1) : 0 < P.root' i ρ₀ :=
  hρ₀.2 ⟨i, hi⟩ (fun h ↦ hne (congrArg Subtype.val h))

theorem exists_isAmple : ∃ ρ : N, IsAmple P b ρ := by
  obtain ⟨ρ, hρ⟩ := b.exists_forall_root'_eq (fun _ ↦ (1 : ℝ))
  exact ⟨ρ, fun i ↦ by rw [hρ i.1 i.2]; exact zero_lt_one⟩

theorem exists_isWallAmple (s : b.support) : ∃ ρ₀ : N, IsWallAmple P b s ρ₀ := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := b.exists_forall_root'_eq (fun i ↦ if i = s.1 then (0 : ℝ) else 1)
  refine ⟨ρ₀, ?_, fun i hi ↦ ?_⟩
  · rw [hρ₀ s.1 s.2]; simp
  · rw [hρ₀ i.1 i.2, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hi]; exact zero_lt_one

theorem IsAmple.segment {ρ₀ ρ₁ : N} (h₀ : IsAmple P b ρ₀) (h₁ : IsAmple P b ρ₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsAmple P b ((1 - t) • ρ₀ + t • ρ₁) := by
  intro i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0 := h₀ i; have h1 := h₁ i
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using h0
  · nlinarith [ht.2]

theorem IsAmple.segment_to_wall {s : b.support} {ρ₀ ρ₁ : N}
    (h₁ : IsAmple P b ρ₁) (h₀ : IsWallAmple P b s ρ₀)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : IsAmple P b ((1 - t) • ρ₀ + t • ρ₁) := by
  intro i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := h₁ i
  by_cases hi : i = s
  · subst hi; rw [h₀.1, mul_zero, zero_add]; exact mul_pos ht.1 h1
  · have h0 := h₀.2 i hi; nlinarith [ht.1, ht.2]

theorem IsAmple.segment_from_ample_to_wall {s : b.support} {ρ₀ ρ₁ : N}
    (h₁ : IsAmple P b ρ₁) (h₀ : IsWallAmple P b s ρ₀)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : IsAmple P b ((1 - t) • ρ₁ + t • ρ₀) := by
  have h := h₁.segment_to_wall P b h₀ (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [sub_sub_cancel, add_comm] using h

theorem IsWallAmple.exists_pos_perturb_ample [Finite ι] {s : b.support} {ρ₀ : N}
    (hρ₀ : IsWallAmple P b s ρ₀) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
      IsAmple P b (ρ₀ + ε • ((2 : ℝ)⁻¹ • P.coroot s.1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let v : N := (2 : ℝ)⁻¹ • P.coroot s.1
  let bound : ι → ℝ := fun j ↦
    if hj : j ∈ b.support ∧ j ≠ s.1 ∧ P.root' j v < 0 then
      P.root' j ρ₀ / (-P.root' j v)
    else 1
  have hbound_pos : ∀ j : ι, 0 < bound j := fun j ↦ by
    dsimp only [bound]
    split_ifs with hj
    · exact div_pos (hρ₀.root'_pos_of_ne P b hj.1 hj.2.1) (neg_pos.mpr hj.2.2)
    · exact zero_lt_one
  let S : Finset ℝ := insert 1 (Finset.univ.image bound)
  let ε₁ : ℝ := S.inf' (Finset.insert_nonempty _ _) id
  have hε₁_pos : 0 < ε₁ := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr'
      exact hbound_pos j
  refine ⟨ε₁, hε₁_pos, fun ε hε i ↦ ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  by_cases hi : i = s
  · subst hi
    have hv : P.root' i.1 v = 1 := by
      simp [v, map_smul, smul_eq_mul]
    rw [hρ₀.1, hv, mul_one, zero_add]; exact hε.1
  · have ha : 0 < P.root' i.1 ρ₀ := hρ₀.2 i hi
    have hne : i.1 ≠ s.1 := fun h ↦ hi (Subtype.ext h)
    change 0 < P.root' i.1 ρ₀ + ε * P.root' i.1 v
    by_cases hneg : P.root' i.1 v < 0
    · have hle : ε₁ ≤ bound i.1 :=
        Finset.inf'_le id
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound (Finset.mem_univ _)))
      have hlt : ε < P.root' i.1 ρ₀ / (-P.root' i.1 v) := by
        have hbi : bound i.1 = P.root' i.1 ρ₀ / (-P.root' i.1 v) := by
          dsimp only [bound]; exact dite_eq_left_iff.mpr fun h ↦ absurd ⟨i.2, hne, hneg⟩ h
        exact lt_of_lt_of_le hε.2 (hbi ▸ hle)
      have hmul : ε * (-P.root' i.1 v) < P.root' i.1 ρ₀ :=
        (lt_div_iff₀ (neg_pos.mpr hneg)).mp hlt
      linarith
    · push Not at hneg
      have := mul_nonneg hε.1.le hneg
      linarith

/-- Pairing invariance on coweights: `⟨α_i, w(y)⟩ = ⟨α_{w⁻¹(i)}, y⟩`. -/
theorem root'_weylCoweightEquiv (w : P.weylGroup) (i : ι) (y : N) :
    P.root' i (weylCoweightEquiv P w y) = P.root' (P.weylGroupToPerm w⁻¹ i) y := by
  have h := toLinearMap_smul_weylCoweightEquiv P w⁻¹ (P.root i) (weylCoweightEquiv P w y)
  rw [P.weylGroup_apply_root, ← weylCoweightEquiv_mul, inv_mul_cancel, weylCoweightEquiv_one] at h
  exact h.symm

/-- Every positive root pairs positively with an ample element. -/
theorem IsAmple.root'_pos_of_isPos {ρ : N}
    (hρ : IsAmple P b ρ) {β : ι} (hβ : b.IsPos β) : 0 < P.root' β ρ :=
  RootPairing.root'_pos_of_isPos (P := P) (b := b) (fun i hi ↦ hρ ⟨i, hi⟩) hβ

/-- Every inversion of `w` pairs positively with an ample element. -/
theorem IsAmple.root'_pos_of_mem_inversions {ρ : N}
    (hρ : IsAmple P b ρ) {w : P.weylGroup} {β : ι} (hβ : β ∈ inversions P b w) :
    0 < P.root' β ρ :=
  hρ.root'_pos_of_isPos P b ((mem_inversions P b w β).mp hβ).1

/-- Every positive root other than `α_s` pairs positively with a wall-ample element on the
`s`-wall. -/
theorem IsWallAmple.root'_pos_of_isPos_of_ne [P.IsReduced]
    {s : b.support} {ρ₀ : N} (hρ₀ : IsWallAmple P b s ρ₀) {β : ι}
    (hβ : b.IsPos β) (hne : β ≠ s.1) : 0 < P.root' β ρ₀ := by
  obtain ⟨f, -, hf⟩ :=
    exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b β).mpr hβ)
  have hex : ∃ k ∈ b.support, k ≠ s.1 ∧ f k ≠ 0 := by
    by_contra! hall
    have hsmul : P.root β = f s.1 • P.root s.1 := by
      rw [hf, Finset.sum_eq_single s.1]
      · intro k hk hks; simp [hall k hk hks]
      · intro hs; exact absurd s.2 hs
    obtain ⟨ρ₁, hρ₁⟩ := exists_isAmple P b
    have hneg : P.root β ≠ -P.root s.1 := fun h ↦ by
      have h1 : 0 < P.root' β ρ₁ := hρ₁.root'_pos_of_isPos P b hβ
      have h2 : 0 < P.root' s.1 ρ₁ := hρ₁ s
      have h3 : P.root' β ρ₁ = -P.root' s.1 ρ₁ := by
        change P.toLinearMap (P.root β) ρ₁ = -P.toLinearMap (P.root s.1) ρ₁
        rw [h, map_neg, LinearMap.neg_apply]
      linarith
    have hli := IsReduced.linearIndependent P hne hneg
    have hdep : (1 : ℝ) • P.root β + (-(f s.1 : ℝ)) • P.root s.1 = 0 := by
      rw [one_smul, hsmul, neg_smul, ← Nat.cast_smul_eq_nsmul ℝ, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -(f s.1 : ℝ)]
      (by simpa [Fin.sum_univ_two] using hdep) 0
    exact one_ne_zero h0
  obtain ⟨k, hk, hks, hfk⟩ := hex
  simp only [root', hf, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k, hk, nsmul_pos (hρ₀.root'_pos_of_ne P b hk hks) hfk⟩
  by_cases hjs : j = s.1
  · subst hjs; simp [hρ₀.1]
  · exact nsmul_nonneg (hρ₀.root'_pos_of_ne P b hj hjs).le _

/-- Inversion-set recursion under a right ascent `w * s > w`:
`inversions (w * s) = insert s (reflectionPerm s '' inversions w)`. -/
theorem inversions_mul_ofIdx_right [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    {w : P.weylGroup} {s : b.support}
    (hasc : (weylCoxeterSystem P b).length w <
      (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P s.1)) :
    inversions P b (w * RootPairing.weylGroup.ofIdx P s.1) =
      insert s.1 (P.reflectionPerm s.1 '' inversions P b w) := by
  have hs_not : s.1 ∉ inversions P b w := by
    intro hmem
    have hlt : (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P s.1) <
        (weylCoxeterSystem P b).length w := by
      rw [length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq]
      exact (ncard_inversions_mul_ofIdx_lt_iff P b w (b.isPos_of_mem_support s.2)).mpr hmem
    omega
  ext β
  simp only [Set.mem_insert_iff, Set.mem_image]
  constructor
  · intro hβ
    by_cases hβs : β = s.1
    · exact Or.inl hβs
    · refine Or.inr ⟨P.reflectionPerm s.1 β, ?_, P.reflectionPerm_self s.1 β⟩
      have hβ' := (mem_inversions P b _ _).mp hβ
      refine (mem_inversions P b w _).mpr ⟨hβ'.1.reflectionPerm s.2 hβs, ?_⟩
      simpa [RootPairing.weylGroupToPerm_mul_ofIdx_apply] using hβ'.2
  · rintro (rfl | ⟨γ, hγ, rfl⟩)
    · exact (mem_inversions_mul_ofIdx_iff_not_mem P w b (b.isPos_of_mem_support s.2)).mpr hs_not
    · have hγs : γ ≠ s.1 := fun h ↦ hs_not (h ▸ hγ)
      have hγ' := (mem_inversions P b w γ).mp hγ
      refine (mem_inversions P b _ _).mpr ⟨hγ'.1.reflectionPerm s.2 hγs, ?_⟩
      rw [RootPairing.weylGroupToPerm_mul_ofIdx_apply, P.reflectionPerm_self]
      exact hγ'.2

/-- **Coxeter left-descent lemma for a right ascent**: if `w * s > w` and `r` is a left descent of
`w` (so `u = r * w` satisfies `ℓ(w) = ℓ(u) + 1`), then:
1. `u * s > u` (`ℓ(u * s) = ℓ(u) + 1`),
2. for every `IsWallAmple P b s ρ₀`, `0 < P.root' r.1 (weylCoweightEquiv P u ρ₀)`,
3. for every `IsWallAmple P b s ρ₀` and `β ∈ inversions P b u`, `0 < P.root' β ρ₀`. -/
theorem coxeter_left_descent_of_right_ascent [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    {w : P.weylGroup} {r s : b.support}
    (hleft : (weylCoxeterSystem P b).length w =
      (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P r.1 * w) + 1)
    (hasc : (weylCoxeterSystem P b).length w <
      (weylCoxeterSystem P b).length (w * RootPairing.weylGroup.ofIdx P s.1)) :
    let u := RootPairing.weylGroup.ofIdx P r.1 * w
    (weylCoxeterSystem P b).length (u * RootPairing.weylGroup.ofIdx P s.1) =
        (weylCoxeterSystem P b).length u + 1 ∧
      (∀ ρ₀ : N, IsWallAmple P b s ρ₀ → 0 < P.root' r.1 (weylCoweightEquiv P u ρ₀)) ∧
      (∀ ρ₀ : N, IsWallAmple P b s ρ₀ → ∀ β ∈ inversions P b u, 0 < P.root' β ρ₀) := by
  let cs := weylCoxeterSystem P b
  set u := RootPairing.weylGroup.ofIdx P r.1 * w
  have hr : cs.simple r = RootPairing.weylGroup.ofIdx P r.1 := weylCoxeterSystem_simple P b r
  have hs : cs.simple s = RootPairing.weylGroup.ofIdx P s.1 := weylCoxeterSystem_simple P b s
  have hw_eq : w = cs.simple r * u := by
    simp only [u, ← hr, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hu_asc : cs.length (u * RootPairing.weylGroup.ofIdx P s.1) = cs.length u + 1 := by
    rw [← hs]
    rcases cs.length_mul_simple u s with h | h
    · exact h
    · exfalso
      have hle : cs.length (w * cs.simple s) ≤ cs.length (u * cs.simple s) + 1 := by
        rw [hw_eq, mul_assoc]
        rcases cs.length_simple_mul (u * cs.simple s) r with h' | h' <;> omega
      have hlt : cs.length w < cs.length (w * cs.simple s) := by rwa [hs]
      have hl : cs.length w = cs.length u + 1 := hleft
      omega
  have hu_s_pos : b.IsPos (P.weylGroupToPerm u s.1) := by
    have hnot : ¬ cs.IsRightDescent u s := by
      rw [CoxeterSystem.IsRightDescent, hs, hu_asc]; omega
    exact not_not.mp ((not_iff_not.mpr (isRightDescent_weylCoxeterSystem_iff P b u s)).mp hnot)
  have hw_s_pos : b.IsPos (P.weylGroupToPerm w s.1) := by
    have hnot : ¬ cs.IsRightDescent w s := by
      rw [CoxeterSystem.IsRightDescent, hs]
      have hlt : cs.length w < cs.length (w * RootPairing.weylGroup.ofIdx P s.1) := hasc
      omega
    exact not_not.mp ((not_iff_not.mpr (isRightDescent_weylCoxeterSystem_iff P b w s)).mp hnot)
  refine ⟨hu_asc, fun ρ₀ hρ₀ ↦ ?_, fun ρ₀ hρ₀ β hβ ↦ ?_⟩
  · rw [root'_weylCoweightEquiv]
    have hpos_γ : b.IsPos (P.weylGroupToPerm u⁻¹ r.1) := by
      have hnot : ¬ cs.IsRightDescent u⁻¹ r := by
        rw [CoxeterSystem.IsRightDescent]
        have h1 : cs.length (u⁻¹ * cs.simple r) = cs.length w := by
          have hinv : (u⁻¹ * cs.simple r)⁻¹ = w := by
            rw [mul_inv_rev, cs.inv_simple, inv_inv, hw_eq]
          rw [← hinv, cs.length_inv]
        have hl : cs.length w = cs.length u + 1 := hleft
        rw [h1, cs.length_inv]; omega
      exact not_not.mp ((not_iff_not.mpr (isRightDescent_weylCoxeterSystem_iff P b u⁻¹ r)).mp hnot)
    have hne_s : P.weylGroupToPerm u⁻¹ r.1 ≠ s.1 := fun heq ↦ by
      have hus : P.weylGroupToPerm u s.1 = r.1 := by
        rw [← heq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      have hws : P.weylGroupToPerm w s.1 = P.reflectionPerm r.1 r.1 := by
        rw [hw_eq, hr, map_mul, Equiv.Perm.mul_apply, hus, RootPairing.weylGroupToPerm_ofIdx_apply]
      rw [hws] at hw_s_pos
      exact (RootPairing.Base.IsPos.neg_iff_not b r.1).mp hw_s_pos (b.isPos_of_mem_support r.2)
    exact hρ₀.root'_pos_of_isPos_of_ne P b hpos_γ hne_s
  · have hβ' := (mem_inversions P b u β).mp hβ
    have hne : β ≠ s.1 := fun h ↦ hβ'.2 (h ▸ hu_s_pos)
    exact hρ₀.root'_pos_of_isPos_of_ne P b hβ'.1 hne

end AmpleCone

/-! ### Part 2: Wall-Descent Vanishing Lemma -/

section WallDescentVanishing

variable {ι : Type uι} {M : Type uM} {N : Type uN}
  [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]

/-- Abstract wall-descent vanishing lemma on `frobRightSpace g`: for the diagonal Lefschetz
operator `L_diag = L₀ × L₀` with `SatisfiesHL g L₀`, any `X = (a, b) ∈ piece (-k)` (`k ≥ 1`)
killed by `L_diag ^ k` has `b = 0`, hence vanishes under `form (L_diag ^ m X) X`. -/
theorem lefschetzForm_frobRightSpace_diag_eq_zero_of_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : GradedFormSpace V} {L₀ : V →ₗ[ℝ] V} (hHL : SatisfiesHL g L₀)
    {k : ℕ} (_hk : 1 ≤ k) {X : V × V}
    (hX_mem : X ∈ (frobRightSpace g).piece (-(k : ℤ)))
    (hX_ker : (LinearMap.prodMap L₀ L₀ ^ k) X = 0) (m : ℕ) :
    (frobRightSpace g).form ((LinearMap.prodMap L₀ L₀ ^ m) X) X = 0 := by
  have hpow : ∀ (n : ℕ) (p : V × V),
      (LinearMap.prodMap L₀ L₀ ^ n) p = ((L₀ ^ n) p.1, (L₀ ^ n) p.2) := by
    intro n; induction n with
    | zero => intro p; rfl
    | succ n ih => intro p; simp [pow_succ', ih]
  have hb_mem : X.2 ∈ g.piece (-((k + 1 : ℕ) : ℤ)) := by
    have h2 := ((mem_frobRightSpace_piece_iff g (-(k : ℤ)) X).mp hX_mem).2
    rwa [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega] at h2
  have hb_ker_k : (L₀ ^ k) X.2 = 0 := by
    have := congrArg Prod.snd hX_ker; rwa [hpow] at this
  have hb_ker_succ : (L₀ ^ (k + 1)) X.2 = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hb_ker_k, map_zero]
  have hb_zero : X.2 = 0 := by
    have hinj := (hHL.bijective_pow (k + 1)).1
    have h0 : lefschetzPow g L₀ hHL.isLefschetz (k + 1) ⟨X.2, hb_mem⟩ = 0 :=
      Subtype.ext (by change (L₀ ^ (k + 1)) X.2 = 0; exact hb_ker_succ)
    exact congrArg Subtype.val (hinj (h0.trans (map_zero _).symm))
  rw [hpow]
  change g.form ((L₀ ^ m) X.1) X.2 + g.form ((L₀ ^ m) X.2) X.1 = 0
  rw [hb_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- On `frobTensorRight P B i`, when `P.root' i ρ₀ = 0`, `leftSpecLefschetz` corresponds under
`leftSpecFrobRightEquiv` to the diagonal operator `L₀ × L₀`. -/
theorem leftSpecFrobRightEquiv_lefschetz_of_root_eq_zero (P : RootPairing ι ℝ M N)
    (B : GradedRBimodule ℝ N) (i : ι) {ρ₀ : N} (h0 : P.root' i ρ₀ = 0)
    (z : leftSpec (frobTensorRight P B i)) :
    leftSpecFrobRightEquiv P B i (leftSpecLefschetz (frobTensorRight P B i) ρ₀ z) =
      LinearMap.prodMap (leftSpecLefschetz B ρ₀) (leftSpecLefschetz B ρ₀)
        (leftSpecFrobRightEquiv P B i z) := by
  have havg : (2 : ℝ)⁻¹ • (ρ₀ + P.coreflection i ρ₀) = ρ₀ := by
    rw [P.coreflection_apply, h0, zero_smul, sub_zero, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h := leftSpecFrobRightEquiv_rsmul_ι P B i ρ₀ z
  rw [h0, havg] at h
  change leftSpecFrobRightEquiv P B i
      (leftSpecRsmul (frobTensorRight P B i) (SymmetricAlgebra.ι ℝ N ρ₀) z) =
    (leftSpecRsmul B (SymmetricAlgebra.ι ℝ N ρ₀) (leftSpecFrobRightEquiv P B i z).1,
      leftSpecRsmul B (SymmetricAlgebra.ι ℝ N ρ₀) (leftSpecFrobRightEquiv P B i z).2)
  simpa [zero_smul, add_zero, zero_add] using h

/-- **Wall-Descent Vanishing Lemma on `frobTensorRight`**: if `P.root' i ρ₀ = 0` and
`SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ₀)`, then for any `k ≥ 1` and any
`X ∈ (leftSpecGrading (frobTensorRight P B i)).piece (-k)` with `(L_R(ρ₀) ^ k) X = 0`,
`(frobTensorRightForm P ω i).specBilin ((L_R(ρ₀) ^ (k - 1)) X) X = 0`. -/
theorem lefschetzForm_frobRight_diag_eq_zero_of_ker (P : RootPairing ι ℝ M N)
    {B : GradedRBimodule ℝ N} (ω : InvariantForm B) (i : ι) {ρ₀ : N} (h0 : P.root' i ρ₀ = 0)
    (hHL : SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ₀))
    {k : ℕ} (hk : 1 ≤ k) {X : leftSpec (frobTensorRight P B i)}
    (hX_mem : X ∈ (leftSpecGrading (frobTensorRight P B i)).piece (-(k : ℤ)))
    (hX_ker : (leftSpecLefschetz (frobTensorRight P B i) ρ₀ ^ k) X = 0) :
    (InvariantForm.frobTensorRightForm P ω i).specBilin
      ((leftSpecLefschetz (frobTensorRight P B i) ρ₀ ^ (k - 1)) X) X = 0 := by
  let e := leftSpecFrobRightEquiv P B i
  let L' := leftSpecLefschetz (frobTensorRight P B i) ρ₀
  let L₀ := leftSpecLefschetz B ρ₀
  have hpow : ∀ (n : ℕ) (z : leftSpec (frobTensorRight P B i)),
      e ((L' ^ n) z) = (LinearMap.prodMap L₀ L₀ ^ n) (e z) := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        leftSpecFrobRightEquiv_lefschetz_of_root_eq_zero P B i h0, ih]
  have hmem' : e X ∈ (frobRightSpace ω.toGradedFormSpace).piece (-(k : ℤ)) := by
    rw [mem_frobRightSpace_piece_iff]
    exact (leftSpecFrobRightEquiv_mem_piece_iff P B i (-(k : ℤ)) X).mp hX_mem
  have hker' : (LinearMap.prodMap L₀ L₀ ^ k) (e X) = 0 := by
    rw [← hpow k X, hX_ker, map_zero]
  have hvan := lefschetzForm_frobRightSpace_diag_eq_zero_of_ker hHL hk hmem' hker' (k - 1)
  rw [InvariantForm.frobTensorRightForm_specBilin_eq, hpow (k - 1) X]
  exact hvan

/-- Form-preserving morphism corollary of the Wall-Descent Vanishing Lemma: if
`ι : C ⟶ frobTensorRight P B i` pulls back `frobTensorRightForm P ω i` to `ωC`, `P.root' i ρ₀ = 0`,
and `SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ₀)`, then for any `k ≥ 1` and
`X ∈ (leftSpecGrading C).piece (-k)` with `(leftSpecLefschetz C ρ₀ ^ k) X = 0`,
`ωC.specBilin ((leftSpecLefschetz C ρ₀ ^ (k - 1)) X) X = 0`. -/
theorem lefschetzForm_eq_zero_of_hom_frobRight_ker (P : RootPairing ι ℝ M N)
    {B C : GradedRBimodule ℝ N} (ω : InvariantForm B) (ωC : InvariantForm C) (i : ι)
    (ι : C ⟶ frobTensorRight P B i)
    (hform : ωC = (InvariantForm.frobTensorRightForm P ω i).pullback ι)
    {ρ₀ : N} (h0 : P.root' i ρ₀ = 0)
    (hHL : SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ₀))
    {k : ℕ} (hk : 1 ≤ k) {X : leftSpec C}
    (hX_mem : X ∈ (leftSpecGrading C).piece (-(k : ℤ)))
    (hX_ker : (leftSpecLefschetz C ρ₀ ^ k) X = 0) :
    ωC.specBilin ((leftSpecLefschetz C ρ₀ ^ (k - 1)) X) X = 0 := by
  have hpow_map : ∀ (n : ℕ) (z : leftSpec C),
      leftSpecMap ι ((leftSpecLefschetz C ρ₀ ^ n) z) =
        (leftSpecLefschetz (frobTensorRight P B i) ρ₀ ^ n) (leftSpecMap ι z) := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change leftSpecMap ι (leftSpecRsmul C _ _) = leftSpecRsmul _ _ _
      rw [leftSpecMap_rsmul, ih]
  rw [hform, InvariantForm.specBilin_pullback, hpow_map (k - 1) X]
  exact lefschetzForm_frobRight_diag_eq_zero_of_ker P ω i h0 hHL hk
    (leftSpecMap_mem_piece ι hX_mem) (by rw [← hpow_map k X, hX_ker, map_zero])

end WallDescentVanishing

/-! ### Part 3: `WeakLefschetz`, Right-Tensor Propagation & Isotropicity -/

section WeakLefschetzSection

variable {ι : Type uι} {M : Type uM} {N : Type uN}
  [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]

/-- The right-Frobenius counit `frobTensorRight P B i ⟶ B.shift 1`, sending
`(a, b) ↦ a + B.rsmul b (halfCoroot P i)`. -/
noncomputable def frobRightCounit (P : RootPairing ι ℝ M N) (B : GradedRBimodule ℝ N) (i : ι) :
    frobTensorRight P B i ⟶ B.shift 1 where
  toLinearMap :=
    { toFun := fun x ↦ frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i)
      map_add' := fun x y ↦ by
        change (frobRightFst P x + frobRightFst P y) +
          B.rsmul (frobRightSnd P x + frobRightSnd P y) (halfCoroot P i) = _
        rw [B.rsmul_add]; abel
      map_smul' := fun c x ↦ by
        change c • frobRightFst P x + B.rsmul (c • frobRightSnd P x) (halfCoroot P i) =
          c • (frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i))
        rw [B.rsmul_smul_left, smul_add] }
  map_lsmul' r x := by
    change B.lsmul r (frobRightFst P x) + B.rsmul (B.lsmul r (frobRightSnd P x)) (halfCoroot P i) =
      B.lsmul r (frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i))
    rw [B.lsmul_add, B.lsmul_rsmul_comm]
  map_rsmul' x r := by
    let A := (demazureOp P i).demazure (r * halfCoroot P i)
    let C := (demazureOp P i).demazure r
    have hdecomp : r = A + C * halfCoroot P i := frobenius_decomp P i r
    change (B.rsmul (frobRightFst P x) A +
        B.rsmul (frobRightSnd P x) (halfCoroot P i ^ 2 * C)) +
        B.rsmul (B.rsmul (frobRightFst P x) C + B.rsmul (frobRightSnd P x) A) (halfCoroot P i) =
      B.rsmul (frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i)) r
    rw [hdecomp, B.rsmul_add, B.rsmul_add, B.add_rsmul, B.add_rsmul, ← B.rsmul_mul, ← B.rsmul_mul,
      ← B.rsmul_mul, ← B.rsmul_mul]
    rw [show halfCoroot P i * A = A * halfCoroot P i by ring,
      show halfCoroot P i * (C * halfCoroot P i) = halfCoroot P i ^ 2 * C by ring]
    abel
  map_piece' {k x} hx := by
    have hx' := (frob_piece_iff P B i k x).mp hx
    change frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i) ∈
      (B.grading.shift 1).piece k
    rw [TauCeti.InternalGrading.shift_piece]
    refine Submodule.add_mem _ hx'.1 ?_
    have h := B.rsmul_mem (halfCoroot_mem_soergelGrading_two P i) hx'.2
    rwa [show k + -1 + 2 = k + 1 by omega] at h

@[simp]
theorem frobRightCounit_apply (P : RootPairing ι ℝ M N) (B : GradedRBimodule ℝ N) (i : ι)
    (x : frobTensorRight P B i) :
    (frobRightCounit P B i x : B) =
      frobRightFst P x + B.rsmul (frobRightSnd P x) (halfCoroot P i) := rfl

/-- Shifted right-Frobenius functoriality: a degree-`+1` morphism `f : B ⟶ C.shift 1` induces
`frobRightShiftMap P i f : frobTensorRight P B i ⟶ (frobTensorRight P C i).shift 1`. -/
noncomputable def frobRightShiftMap (P : RootPairing ι ℝ M N) (i : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) :
    frobTensorRight P B i ⟶ (frobTensorRight P C i).shift 1 where
  toLinearMap := (frobRightMap P i f).toLinearMap
  map_lsmul' r x := (frobRightMap P i f).map_lsmul' r x
  map_rsmul' x r := (frobRightMap P i f).map_rsmul' x r
  map_piece' {k x} hx := by
    have hx' := (frob_piece_iff P B i k x).mp hx
    change frobRightMk P i (f (frobRightFst P x)) (f (frobRightSnd P x)) ∈
      ((frobTensorRight P C i).grading.shift 1).piece k
    rw [TauCeti.InternalGrading.shift_piece]
    refine (frob_piece_iff P C i (k + 1) _).mpr ⟨?_, ?_⟩
    · have h1 : (f (frobRightFst P x) : C) ∈ (C.grading.shift 1).piece (k + 1) := f.map_piece hx'.1
      rwa [TauCeti.InternalGrading.shift_piece] at h1
    · have h2 : (f (frobRightSnd P x) : C) ∈ (C.grading.shift 1).piece (k - 1) := f.map_piece hx'.2
      rw [TauCeti.InternalGrading.shift_piece] at h2
      rwa [show k - 1 + 1 = k + 1 - 1 by omega] at h2

@[simp]
theorem frobRightShiftMap_fst (P : RootPairing ι ℝ M N) (i : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) (x : frobTensorRight P B i) :
    frobRightFst P (i := i) (frobRightShiftMap P i f x : frobTensorRight P C i) =
      f (frobRightFst P x) :=
  rfl

@[simp]
theorem frobRightShiftMap_snd (P : RootPairing ι ℝ M N) (i : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) (x : frobTensorRight P B i) :
    frobRightSnd P (i := i) (frobRightShiftMap P i f x : frobTensorRight P C i) =
      f (frobRightSnd P x) :=
  rfl

/-- **5-Line Right-Tensor Propagation Identity**: expanding `frobTensorRightForm` after right
multiplication by `ι ρ` splits off `s_i(ι ρ)` on the two cross-terms plus
`(P.root' i ρ) • ω (frobRightCounit x) (frobRightCounit y)`. -/
theorem frobRightLeftForm_rsmul_ι (P : RootPairing ι ℝ M N) {B : GradedRBimodule ℝ N}
    (ω : InvariantForm B) (i : ι) (x y : frobTensorRight P B i) (ρ : N) :
    (InvariantForm.frobTensorRightForm P ω i).toFun
        ((frobTensorRight P B i).rsmul x (SymmetricAlgebra.ι ℝ N ρ)) y =
      ω.toFun (B.rsmul (frobRightFst P x)
          (weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) (SymmetricAlgebra.ι ℝ N ρ)))
          (frobRightSnd P y) +
      ω.toFun (B.rsmul (frobRightSnd P x)
          (weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) (SymmetricAlgebra.ι ℝ N ρ)))
          (frobRightFst P y) +
      (P.root' i ρ) • ω.toFun (frobRightCounit P B i x) (frobRightCounit P B i y) := by
  let a₁ := frobRightFst P x; let b₁ := frobRightSnd P x
  let a₂ := frobRightFst P y; let b₂ := frobRightSnd P y
  let Λ := halfCoroot P i
  let sρ : soergelRing ℝ N :=
    weylAlgEquiv P (RootPairing.weylGroup.ofIdx P i) (SymmetricAlgebra.ι ℝ N ρ)
  have hC : (demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ) =
      algebraMap ℝ (soergelRing ℝ N) (P.root' i ρ) := demazureOp_ι P i ρ
  have hA : (demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ * Λ) =
      sρ + (P.root' i ρ) • Λ := by
    rw [demazureOp_ι_mul_halfCoroot]
    have h2Λ : (2 : ℝ) • Λ = SymmetricAlgebra.ι ℝ N (P.coroot i) := by
      rw [show Λ = SymmetricAlgebra.ι ℝ N ((2 : ℝ)⁻¹ • P.coroot i) from halfCoroot_eq P i,
        map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hcorefl : SymmetricAlgebra.ι ℝ N (P.coreflection i ρ) =
        SymmetricAlgebra.ι ℝ N ρ - (P.root' i ρ) • ((2 : ℝ) • Λ) := by
      rw [P.coreflection_apply, map_sub, map_smul, h2Λ]
    have hsρ : sρ = SymmetricAlgebra.ι ℝ N ρ - (P.root' i ρ) • ((2 : ℝ) • Λ) := by
      simpa only [sρ, weylAlgEquiv_ι, weylCoweightEquiv_ofIdx] using hcorefl
    rw [hsρ, map_smul, map_add, hcorefl, smul_add, smul_sub, smul_smul, smul_smul,
      show (2 : ℝ)⁻¹ * P.root' i ρ * 2 = P.root' i ρ by ring, ← add_sub_assoc, ← add_smul]
    have hhalf : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    rw [hhalf, one_smul, smul_smul,
      show P.root' i ρ * 2 = P.root' i ρ + P.root' i ρ by ring, add_smul]
    abel
  change ω.toFun (B.rsmul a₁ ((demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ * Λ)) +
      B.rsmul b₁ (Λ ^ 2 * (demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ))) b₂ +
    ω.toFun (B.rsmul a₁ ((demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ)) +
      B.rsmul b₁ ((demazureOp P i).demazure (SymmetricAlgebra.ι ℝ N ρ * Λ))) a₂ = _
  rw [hC, hA, B.add_rsmul, B.add_rsmul, B.rsmul_algebraMap',
    show Λ ^ 2 * algebraMap ℝ (soergelRing ℝ N) (P.root' i ρ) =
      (P.root' i ρ) • (Λ * Λ) by
      rw [mul_comm, Algebra.smul_def, sq],
    show B.rsmul a₁ ((P.root' i ρ) • Λ) = (P.root' i ρ) • B.rsmul a₁ Λ by
      rw [Algebra.smul_def, B.rsmul_mul, B.rsmul_algebraMap', B.rsmul_smul_left],
    show B.rsmul b₁ ((P.root' i ρ) • Λ) = (P.root' i ρ) • B.rsmul b₁ Λ by
      rw [Algebra.smul_def, B.rsmul_mul, B.rsmul_algebraMap', B.rsmul_smul_left],
    show B.rsmul b₁ ((P.root' i ρ) • (Λ * Λ)) = (P.root' i ρ) • B.rsmul (B.rsmul b₁ Λ) Λ by
      rw [Algebra.smul_def, B.rsmul_mul, B.rsmul_algebraMap', B.rsmul_smul_left, B.rsmul_mul]]
  simp only [frobRightCounit_apply, ω.add_left, ω.add_right, ω.smul_left, smul_add]
  have hadj1 : ω.toFun (B.rsmul a₁ Λ) b₂ = ω.toFun a₁ (B.rsmul b₂ Λ) := ω.rsmul_adj Λ a₁ b₂
  have hadj2 : ω.toFun (B.rsmul (B.rsmul b₁ Λ) Λ) b₂ = ω.toFun (B.rsmul b₁ Λ) (B.rsmul b₂ Λ) :=
    ω.rsmul_adj Λ (B.rsmul b₁ Λ) b₂
  rw [hadj1, hadj2]
  abel

/-- **Weak Lefschetz structure** on a graded bimodule `B` with invariant form `ω` at Weyl group
element `w`: records a decomposition of the defect `ω(x · ι ρ, y) - w(ι ρ) * ω(x, y)` into
lower-length target bimodules weighted by inversions of `w` and Hodge–Riemann signs. -/
structure WeakLefschetz [Finite ι] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (w : P.weylGroup) (B : GradedRBimodule ℝ N) (ω : InvariantForm B) where
  /-- Number of lower-length terms. -/
  m : ℕ
  /-- Lower-length Weyl group elements indexing the target terms. -/
  z : Fin m → P.weylGroup
  /-- Strict length decrease `ℓ(z α) < ℓ(w)`. -/
  length_z_lt : ∀ α, (weylCoxeterSystem P b).length (z α) < (weylCoxeterSystem P b).length w
  /-- Parity compatibility `Even (ℓ(w) - 1 - ℓ(z α))`. -/
  even_sub : ∀ α, Even (((weylCoxeterSystem P b).length w : ℤ) - 1 -
    ((weylCoxeterSystem P b).length (z α) : ℤ))
  /-- Inversion root index for each term. -/
  rootIdx : Fin m → ι
  /-- Each root index is an inversion of `w`. -/
  rootIdx_mem : ∀ α, rootIdx α ∈ inversions P b w
  /-- Target graded `R`-bimodules. -/
  target : Fin m → GradedRBimodule ℝ N
  /-- Invariant forms on the target bimodules. -/
  targetForm : ∀ α, InvariantForm (target α)
  /-- Degree-`+1` bimodule morphisms `B ⟶ (target α).shift 1`. -/
  hom : ∀ α, B ⟶ (target α).shift 1
  /-- The Weak Lefschetz defect identity over full `R`. -/
  wl_eq : ∀ (x y : B) (ρ : N),
    ω.toFun (B.rsmul x (SymmetricAlgebra.ι ℝ N ρ)) y -
      weylAlgEquiv P w (SymmetricAlgebra.ι ℝ N ρ) * ω.toFun x y =
    ∑ α : Fin m, (P.root' (rootIdx α) ρ) •
      ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length w : ℤ) - 1 -
        ((weylCoxeterSystem P b).length (z α) : ℤ)) / 2)) •
      (targetForm α).toFun (hom α x) (hom α y)

/-- Base case: `regularBimodule ℝ N` satisfies `WeakLefschetz` at `w = 1` with `m = 0`. -/
noncomputable def WeakLefschetz.regular [Finite ι] (P : RootPairing ι ℝ M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    WeakLefschetz P b 1 (regularBimodule ℝ N) (InvariantForm.regularForm ℝ N) where
  m := 0
  z := Fin.elim0
  length_z_lt α := α.elim0
  even_sub α := α.elim0
  rootIdx := Fin.elim0
  rootIdx_mem α := α.elim0
  target := Fin.elim0
  targetForm α := α.elim0
  hom α := α.elim0
  wl_eq x y ρ := by
    rw [Finset.univ_eq_empty, Finset.sum_empty, weylAlgEquiv_one]
    change (SymmetricAlgebra.ι ℝ N ρ * regToRing x) * regToRing y -
      SymmetricAlgebra.ι ℝ N ρ * (regToRing x * regToRing y) = 0
    ring

@[simp]
theorem WeakLefschetz.regular_m [Finite ι] (P : RootPairing ι ℝ M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    (WeakLefschetz.regular P b).m = 0 := rfl

/-- Pulling back a `WeakLefschetz` structure along a form-preserving bimodule morphism
`ι : C ⟶ B`. -/
noncomputable def WeakLefschetz.pullback [Finite ι] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {w : P.weylGroup}
    {B C : GradedRBimodule ℝ N} {ω : InvariantForm B} (wl : WeakLefschetz P b w B ω)
    (ι : C ⟶ B) : WeakLefschetz P b w C (ω.pullback ι) where
  m := wl.m
  z := wl.z
  length_z_lt := wl.length_z_lt
  even_sub := wl.even_sub
  rootIdx := wl.rootIdx
  rootIdx_mem := wl.rootIdx_mem
  target := wl.target
  targetForm := wl.targetForm
  hom α := ι ≫ wl.hom α
  wl_eq x y ρ := by
    change ω.toFun (ι (C.rsmul x (SymmetricAlgebra.ι ℝ N ρ))) (ι y) -
        weylAlgEquiv P w (SymmetricAlgebra.ι ℝ N ρ) * ω.toFun (ι x) (ι y) = _
    rw [ι.map_rsmul]
    exact wl.wl_eq (ι x) (ι y) ρ

@[simp]
theorem WeakLefschetz.pullback_m [Finite ι] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {w : P.weylGroup}
    {B C : GradedRBimodule ℝ N} {ω : InvariantForm B} (wl : WeakLefschetz P b w B ω)
    (ι : C ⟶ B) : (wl.pullback ι).m = wl.m := rfl

/-- Right-tensor propagation of the Weak Lefschetz identity from `u` to `u * s` along
`frobTensorRight P B s.1`: produces the explicit sum of the new `s`-counit term plus
`frobTensorRightForm` of the reflected old terms. -/
theorem WeakLefschetz.frobTensorRight_eq [Finite ι] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {u : P.weylGroup}
    {B : GradedRBimodule ℝ N} {ω : InvariantForm B} (wl : WeakLefschetz P b u B ω)
    (s : b.support) (x y : frobTensorRight P B s.1) (ρ : N) :
    (InvariantForm.frobTensorRightForm P ω s.1).toFun
        ((frobTensorRight P B s.1).rsmul x (SymmetricAlgebra.ι ℝ N ρ)) y -
      weylAlgEquiv P (u * RootPairing.weylGroup.ofIdx P s.1) (SymmetricAlgebra.ι ℝ N ρ) *
        (InvariantForm.frobTensorRightForm P ω s.1).toFun x y =
      (P.root' s.1 ρ) • ω.toFun (frobRightCounit P B s.1 x) (frobRightCounit P B s.1 y) +
      ∑ α : Fin wl.m, (P.root' (P.reflectionPerm s.1 (wl.rootIdx α)) ρ) •
        ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
          ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) •
        (InvariantForm.frobTensorRightForm P (wl.targetForm α) s.1).toFun
          (frobRightShiftMap P s.1 (wl.hom α) x) (frobRightShiftMap P s.1 (wl.hom α) y) := by
  let ρ' : N := P.coreflection s.1 ρ
  have h1 : weylAlgEquiv P (RootPairing.weylGroup.ofIdx P s.1) (SymmetricAlgebra.ι ℝ N ρ) =
      SymmetricAlgebra.ι ℝ N ρ' := by
    rw [weylAlgEquiv_ι, weylCoweightEquiv_ofIdx]
  have h2 : weylAlgEquiv P (u * RootPairing.weylGroup.ofIdx P s.1) (SymmetricAlgebra.ι ℝ N ρ) =
      weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ') := by
    rw [weylAlgEquiv_mul, h1]
  have hwl1 := wl.wl_eq (frobRightFst P x) (frobRightSnd P y) ρ'
  have hwl2 := wl.wl_eq (frobRightSnd P x) (frobRightFst P y) ρ'
  rw [frobRightLeftForm_rsmul_ι, h1, h2]
  change (ω.toFun (B.rsmul (frobRightFst P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightSnd P y) +
      ω.toFun (B.rsmul (frobRightSnd P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightFst P y) +
      (P.root' s.1 ρ) • ω.toFun (frobRightCounit P B s.1 x) (frobRightCounit P B s.1 y)) -
    weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ') *
      (ω.toFun (frobRightFst P x) (frobRightSnd P y) +
        ω.toFun (frobRightSnd P x) (frobRightFst P y)) = _
  have hsub :
      (ω.toFun (B.rsmul (frobRightFst P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightSnd P y) +
        ω.toFun (B.rsmul (frobRightSnd P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightFst P y) +
        (P.root' s.1 ρ) • ω.toFun (frobRightCounit P B s.1 x) (frobRightCounit P B s.1 y)) -
      weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ') *
        (ω.toFun (frobRightFst P x) (frobRightSnd P y) +
          ω.toFun (frobRightSnd P x) (frobRightFst P y)) =
      (P.root' s.1 ρ) • ω.toFun (frobRightCounit P B s.1 x) (frobRightCounit P B s.1 y) +
      ((ω.toFun (B.rsmul (frobRightFst P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightSnd P y) -
          weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ') *
            ω.toFun (frobRightFst P x) (frobRightSnd P y)) +
        (ω.toFun (B.rsmul (frobRightSnd P x) (SymmetricAlgebra.ι ℝ N ρ')) (frobRightFst P y) -
          weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ') *
            ω.toFun (frobRightSnd P x) (frobRightFst P y))) := by ring
  rw [hsub, hwl1, hwl2, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← smul_add, ← smul_add, P.root'_coreflection s.1 (wl.rootIdx α) ρ]
  rfl

end WeakLefschetzSection

section Isotropicity

variable {F : Type uF} {N : Type uN} [Field F] [AddCommGroup N] [Module F N]

/-- **3-Line Isotropicity Lemma**: if `f : C.shift d ⟶ D` and `g : D ⟶ C.shift (-d)` are adjoint
with respect to left-`R`-bilinear forms `ωC, ωD` and `f ≫ g = 0`, then `ωD (f x) (f y) = 0`
over full `R`. -/
theorem leftForm_comp_eq_zero_of_adjoint_zero
    {C D : GradedRBimodule F N} {d : ℤ} (ωC : InvariantForm C) (ωD : InvariantForm D)
    (f : C.shift d ⟶ D) (g : D ⟶ C.shift (-d))
    (hadj : ∀ (x : C) (y : D), ωD.toFun (f x) y = ωC.toFun x (g y))
    (hcomp : f ≫ g = 0) (x y : C) :
    ωD.toFun (f x) (f y) = 0 := by
  have hgf : (g (f y) : C) = 0 := congrArg (fun h : C.shift d ⟶ C.shift (-d) ↦ (h y : C)) hcomp
  rw [hadj x (f y), hgf]
  exact ωC.zero_right x

/-- Subsingleton-Hom specialization of `leftForm_comp_eq_zero_of_adjoint_zero`. -/
theorem leftForm_comp_eq_zero_of_subsingleton_hom
    {C D : GradedRBimodule F N} {d : ℤ} (ωC : InvariantForm C) (ωD : InvariantForm D)
    (f : C.shift d ⟶ D) (g : D ⟶ C.shift (-d))
    (hadj : ∀ (x : C) (y : D), ωD.toFun (f x) y = ωC.toFun x (g y))
    [Subsingleton (C.shift d ⟶ C.shift (-d))] (x y : C) :
    ωD.toFun (f x) (f y) = 0 :=
  leftForm_comp_eq_zero_of_adjoint_zero ωC ωD f g hadj (Subsingleton.elim _ _) x y

end Isotropicity

/-! ### Part 4: Left-Tensor Hard Lefschetz Engine & Segment Homotopy -/

section LeftTensorEngine

variable {ι : Type uι} {M : Type uM} {N : Type uN}
  [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]

/-- Shifted left-Frobenius functoriality: a degree-`+1` morphism `f : B ⟶ C.shift 1` induces
`frobLeftShiftMap P r f : frobTensorLeft P r B ⟶ (frobTensorLeft P r C).shift 1`. -/
noncomputable def frobLeftShiftMap (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) :
    frobTensorLeft P r B ⟶ (frobTensorLeft P r C).shift 1 where
  toLinearMap := (frobLeftMap P r f).toLinearMap
  map_lsmul' s x := (frobLeftMap P r f).map_lsmul' s x
  map_rsmul' x s := (frobLeftMap P r f).map_rsmul' x s
  map_piece' {k x} hx := by
    have hx' := (frobLeft_piece_iff P r k x).mp hx
    change frobLeftMk P r (f (frobLeftFst P x)) (f (frobLeftSnd P x)) ∈
      ((frobTensorLeft P r C).grading.shift 1).piece k
    rw [TauCeti.InternalGrading.shift_piece]
    refine (frobLeft_piece_iff P r (k + 1) _).mpr ⟨?_, ?_⟩
    · have h1 : (f (frobLeftFst P x) : C) ∈ (C.grading.shift 1).piece (k + 1) := f.map_piece hx'.1
      rwa [TauCeti.InternalGrading.shift_piece] at h1
    · have h2 : (f (frobLeftSnd P x) : C) ∈ (C.grading.shift 1).piece (k + -1) := f.map_piece hx'.2
      rw [TauCeti.InternalGrading.shift_piece] at h2
      rwa [show k + -1 + 1 = k + 1 + -1 by omega] at h2

@[simp]
theorem frobLeftShiftMap_fst (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) (x : frobTensorLeft P r B) :
    frobLeftFst P (i := r) (frobLeftShiftMap P r f x : frobTensorLeft P r C) =
      f (frobLeftFst P x) :=
  rfl

/-- Canonical identification of `leftSpec (C.shift d)` with `leftSpec C` as `ℝ`-vector spaces
(carrier-identical, since left multiplication is unchanged by grading shift). -/
noncomputable def leftSpecShiftEquiv (C : GradedRBimodule ℝ N) (d : ℤ) :
    leftSpec (C.shift d) ≃ₗ[ℝ] leftSpec C := LinearEquiv.refl ℝ (leftSpec C)

@[simp]
theorem leftSpecShiftEquiv_mk (C : GradedRBimodule ℝ N) (d : ℤ) (x : C) :
    leftSpecShiftEquiv C d (leftSpecMk (C.shift d) x) = leftSpecMk C x := rfl

theorem leftSpecShiftEquiv_mem_piece (C : GradedRBimodule ℝ N) (d k : ℤ)
    {v : leftSpec (C.shift d)} (hv : v ∈ (leftSpecGrading (C.shift d)).piece k) :
    leftSpecShiftEquiv C d v ∈ (leftSpecGrading C).piece (k + d) := by
  obtain ⟨x, hx, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  change (x : C) ∈ (C.grading.shift d).piece k at hx
  rw [TauCeti.InternalGrading.shift_piece] at hx
  exact leftSpecMk_mem_piece hx

/-- Induced map `leftSpec (frobTensorLeft P r B) →ₗ[ℝ] leftSpec (frobTensorLeft P r C)` of
degree `+1` associated to `f : B ⟶ C.shift 1`. -/
noncomputable def leftSpecFrobLeftShift (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) :
    leftSpec (frobTensorLeft P r B) →ₗ[ℝ] leftSpec (frobTensorLeft P r C) :=
  (leftSpecShiftEquiv (frobTensorLeft P r C) 1).toLinearMap.comp
    (leftSpecMap (frobLeftShiftMap P r f))

@[simp]
theorem leftSpecFrobLeftShift_mk (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) (x : frobTensorLeft P r B) :
    leftSpecFrobLeftShift P r f (leftSpecMk (frobTensorLeft P r B) x) =
      leftSpecMk (frobTensorLeft P r C) (frobLeftShiftMap P r f x) := rfl

theorem leftSpecFrobLeftShift_mem_piece (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) {k : ℤ}
    {v : leftSpec (frobTensorLeft P r B)}
    (hv : v ∈ (leftSpecGrading (frobTensorLeft P r B)).piece k) :
    leftSpecFrobLeftShift P r f v ∈ (leftSpecGrading (frobTensorLeft P r C)).piece (k + 1) :=
  leftSpecShiftEquiv_mem_piece _ 1 k (leftSpecMap_mem_piece (frobLeftShiftMap P r f) hv)

theorem leftSpecFrobLeftShift_lefschetz (P : RootPairing ι ℝ M N) (r : ι)
    {B C : GradedRBimodule ℝ N} (f : B ⟶ C.shift 1) (ρ : N)
    (v : leftSpec (frobTensorLeft P r B)) :
    leftSpecFrobLeftShift P r f (leftSpecLefschetz (frobTensorLeft P r B) ρ v) =
      leftSpecLefschetz (frobTensorLeft P r C) ρ (leftSpecFrobLeftShift P r f v) := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorLeft P r B) v
  simp only [leftSpecLefschetz_mk, leftSpecFrobLeftShift_mk]
  exact congrArg (leftSpecMk (frobTensorLeft P r C)) ((frobLeftShiftMap P r f).map_rsmul x _)

private theorem leftSpecLefschetz_pow_mk (B : GradedRBimodule ℝ N) (ρ : N) :
    ∀ (n : ℕ) (x : B),
      (leftSpecLefschetz B ρ ^ n) (leftSpecMk B x) =
        leftSpecMk B (B.rsmul x ((SymmetricAlgebra.ι ℝ N ρ) ^ n))
  | 0, x => by simp [B.rsmul_one]
  | n + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, leftSpecLefschetz_pow_mk B ρ n x, leftSpecLefschetz_mk,
      pow_succ', mul_comm (SymmetricAlgebra.ι ℝ N ρ), B.rsmul_mul]

private theorem frobLeftCounit_lefschetz_pow (P : RootPairing ι ℝ M N) (r : ι)
    (B : GradedRBimodule ℝ N) (ρ : N) :
    ∀ (n : ℕ) (v : leftSpec (frobTensorLeft P r B)),
      frobLeftCounit P r B ((leftSpecLefschetz (frobTensorLeft P r B) ρ ^ n) v) =
        (leftSpecLefschetz B ρ ^ n) (frobLeftCounit P r B v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change frobLeftCounit P r B (leftSpecRsmul _ _ _) = leftSpecRsmul _ _ _
    rw [frobLeftCounit_rsmul, frobLeftCounit_lefschetz_pow P r B ρ n v]

private theorem frobLeftUnit_lefschetz_pow (P : RootPairing ι ℝ M N) (r : ι)
    (B : GradedRBimodule ℝ N) (ρ : N) :
    ∀ (n : ℕ) (u : leftSpec B),
      frobLeftUnit P r B ((leftSpecLefschetz B ρ ^ n) u) =
        (leftSpecLefschetz (frobTensorLeft P r B) ρ ^ n) (frobLeftUnit P r B u)
  | 0, _ => rfl
  | n + 1, u => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change frobLeftUnit P r B (leftSpecRsmul _ _ _) = leftSpecRsmul _ _ _
    rw [frobLeftUnit_rsmul, frobLeftUnit_lefschetz_pow P r B ρ n u]

private theorem leftSpecMap_lefschetz_pow {B C : GradedRBimodule ℝ N} (f : B ⟶ C) (ρ : N) :
    ∀ (n : ℕ) (v : leftSpec B),
      leftSpecMap f ((leftSpecLefschetz B ρ ^ n) v) =
        (leftSpecLefschetz C ρ ^ n) (leftSpecMap f v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change leftSpecMap f (leftSpecRsmul _ _ _) = leftSpecRsmul _ _ _
    rw [leftSpecMap_rsmul, leftSpecMap_lefschetz_pow f ρ n v]

private theorem mem_piece_of_frobLeftUnit_mem_piece (P : RootPairing ι ℝ M N) (r : ι)
    {B : GradedRBimodule ℝ N} (hfree : (GradedRModule.ofBimodule B).IsGradedFree) {m : ℤ}
    {z : leftSpec B}
    (hz : frobLeftUnit P r B z ∈ (leftSpecGrading (frobTensorLeft P r B)).piece m) :
    z ∈ (leftSpecGrading B).piece (m - 1) := by
  classical
  let d := DirectSum.decompose (leftSpecGrading B).piece z
  have hsum : ∑ k ∈ (d : ⨁ k : ℤ, (leftSpecGrading B).piece k).support, (d k : leftSpec B) = z := by
    have h := DirectSum.sum_support_decompose (leftSpecGrading B).piece z
    simpa [d] using h
  have hzero : ∀ k : ℤ, k ≠ m - 1 → (d k : leftSpec B) = 0 := by
    intro k hk
    have hfk : frobLeftUnit P r B (d k : leftSpec B) = 0 := by
      let S := (d : ⨁ j : ℤ, (leftSpecGrading B).piece j).support
      have hdecomp_u : ∀ j : ℤ,
          frobLeftUnit P r B (d j : leftSpec B) ∈
            (leftSpecGrading (frobTensorLeft P r B)).piece (j + 1) := fun j ↦ by
        refine frobLeftUnit_mem_piece P r B ?_
        have hdj := (d j).2
        rwa [show j + 1 - 1 = j by omega]
      let f : ⨁ i : ℤ, (leftSpecGrading (frobTensorLeft P r B)).piece i :=
        ∑ j ∈ S, DirectSum.of (fun i : ℤ ↦ (leftSpecGrading (frobTensorLeft P r B)).piece i)
          (j + 1) ⟨frobLeftUnit P r B (d j : leftSpec B), hdecomp_u j⟩
      let g : ⨁ i : ℤ, (leftSpecGrading (frobTensorLeft P r B)).piece i :=
        DirectSum.of (fun i : ℤ ↦ (leftSpecGrading (frobTensorLeft P r B)).piece i)
          m ⟨frobLeftUnit P r B z, hz⟩
      have hfg : f = g := by
        apply (leftSpecGrading (frobTensorLeft P r B)).isInternal.1
        change DirectSum.coeLinearMap _ f = DirectSum.coeLinearMap _ g
        simp only [f, g, map_sum, DirectSum.coeLinearMap_of]
        rw [← map_sum, hsum]
      by_cases hkS : k ∈ S
      · have hcomp := congrArg (fun x : ⨁ i : ℤ, (leftSpecGrading (frobTensorLeft P r B)).piece i ↦
            (x (k + 1) : leftSpec (frobTensorLeft P r B))) hfg
        have hLHS : ((f (k + 1) : (leftSpecGrading (frobTensorLeft P r B)).piece (k + 1)) :
            leftSpec (frobTensorLeft P r B)) = frobLeftUnit P r B (d k : leftSpec B) := by
          have hfin : (f (k + 1) : (leftSpecGrading (frobTensorLeft P r B)).piece (k + 1)) =
              ∑ j ∈ S, (DirectSum.of (fun i : ℤ ↦
                (leftSpecGrading (frobTensorLeft P r B)).piece i) (j + 1)
                ⟨frobLeftUnit P r B (d j : leftSpec B), hdecomp_u j⟩) (k + 1) := by
            simp only [f, DirectSum.sum_apply]
          rw [hfin, Finset.sum_eq_single k]
          · simp [DirectSum.of_eq_same]
          · intro j _ hjk
            have hne : k + 1 ≠ j + 1 := by omega
            exact DirectSum.of_eq_of_ne _ _ _ hne
          · intro hk'; exact absurd hkS hk'
        have hRHS : ((g (k + 1) : (leftSpecGrading (frobTensorLeft P r B)).piece (k + 1)) :
            leftSpec (frobTensorLeft P r B)) = 0 := by
          have hne : k + 1 ≠ m := by omega
          have hg0 : g (k + 1) = 0 := DirectSum.of_eq_of_ne _ _ _ hne
          rw [hg0]; rfl
        rw [← hLHS, hcomp, hRHS]
      · have hd0 : d k = 0 := DFinsupp.notMem_support_iff.mp hkS
        rw [hd0]; exact map_zero _
    exact frobLeftUnit_injective P r hfree (hfk.trans (map_zero _).symm)
  rw [← hsum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : k = m - 1
  · subst hk; exact (d (m - 1)).2
  · rw [hzero k hk]; exact Submodule.zero_mem _

/-- **Key specialized left-tensor diagonal identity**: for a form-preserving morphism
`ι : B_w ⟶ frobTensorLeft P r.1 B_u` and `wl : WeakLefschetz P b u B_u ω_u`, pairing
`(L_R(ρ)^(m+1)) X` with `X` expands into `P.root' r.1 (u(ρ))` times the `B_u`-Lefschetz form
on `frobLeftCounit (leftSpecMap ι X)` plus the `wl`-weighted sum of left-tensor forms on
`target α`. -/
theorem leftSpec_frobLeft_pow_diag_of_wl [Finite ι] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {u : P.weylGroup}
    {B_w B_u : GradedRBimodule ℝ N} (ω_w : InvariantForm B_w) (ω_u : InvariantForm B_u)
    (r : b.support) (ι : B_w ⟶ frobTensorLeft P r.1 B_u)
    (hform : ω_w = (ω_u.frobLeftLeftForm P r.1).pullback ι)
    (wl : WeakLefschetz P b u B_u ω_u) (ρ : N) (m : ℕ) (X : leftSpec B_w) :
    ω_w.specBilin ((leftSpecLefschetz B_w ρ ^ (m + 1)) X) X =
      P.root' r.1 (weylCoweightEquiv P u ρ) *
        ω_u.specBilin ((leftSpecLefschetz B_u ρ ^ m) (frobLeftCounit P r.1 B_u (leftSpecMap ι X)))
          (frobLeftCounit P r.1 B_u (leftSpecMap ι X)) +
      ∑ α : Fin wl.m,
        P.root' (wl.rootIdx α) ρ *
          ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
            ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) *
          ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
            ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
              (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)))
            (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)) := by
  obtain ⟨x₀, rfl⟩ := leftSpecMk_surjective B_w X
  let x : frobTensorLeft P r.1 B_u := ι x₀
  let a : B_u := frobLeftFst P x
  have hLHS : ω_w.specBilin ((leftSpecLefschetz B_w ρ ^ (m + 1)) (leftSpecMk B_w x₀))
      (leftSpecMk B_w x₀) =
      soergelAug ℝ N ((demazureOp P r.1).demazure
        (ω_u.toFun (B_u.rsmul (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m))
          (SymmetricAlgebra.ι ℝ N ρ)) a)) := by
    rw [hform, InvariantForm.specBilin_pullback, leftSpecMap_lefschetz_pow, leftSpecMap_mk,
      leftSpecLefschetz_pow_mk, InvariantForm.frobLeftLeftForm_specBilin_mk]
    have hfst : frobLeftFst P ((frobTensorLeft P r.1 B_u).rsmul x
        ((SymmetricAlgebra.ι ℝ N ρ) ^ (m + 1))) =
        B_u.rsmul (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) (SymmetricAlgebra.ι ℝ N ρ) := by
      change B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ (m + 1)) = _
      rw [pow_succ, B_u.rsmul_mul]
    rw [hfst]
  have hwl := wl.wl_eq (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) a ρ
  have hadd : ω_u.toFun (B_u.rsmul (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m))
      (SymmetricAlgebra.ι ℝ N ρ)) a =
      weylAlgEquiv P u (SymmetricAlgebra.ι ℝ N ρ) *
        ω_u.toFun (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) a +
      ∑ α : Fin wl.m, (P.root' (wl.rootIdx α) ρ) •
        ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
          ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) •
        (wl.targetForm α).toFun
          (wl.hom α (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m))) (wl.hom α a) :=
    eq_add_of_sub_eq' hwl
  rw [hLHS, hadd, map_add, map_add, weylAlgEquiv_ι, soergelAug_demazureOp_ι_mul]
  congr 1
  · rw [leftSpecMap_mk, frobLeftCounit_mk, leftSpecLefschetz_pow_mk, InvariantForm.specBilin_mk]
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [demazureOp_smul P r.1, demazureOp_smul P r.1, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    let xα : frobTensorLeft P r.1 (wl.target α) := frobLeftShiftMap P r.1 (wl.hom α) x
    have hpow_α :
        (leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
          (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι (leftSpecMk B_w x₀))) =
        leftSpecMk (frobTensorLeft P r.1 (wl.target α))
          ((frobTensorLeft P r.1 (wl.target α)).rsmul xα ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) :=
      leftSpecLefschetz_pow_mk (frobTensorLeft P r.1 (wl.target α)) ρ m xα
    have hRHS : ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
        ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
          (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι (leftSpecMk B_w x₀))))
        (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι (leftSpecMk B_w x₀))) =
        soergelAug ℝ N ((demazureOp P r.1).demazure
          ((wl.targetForm α).toFun
            (frobLeftFst P ((frobTensorLeft P r.1 (wl.target α)).rsmul xα
              ((SymmetricAlgebra.ι ℝ N ρ) ^ m))) (frobLeftFst P xα))) := by
      rw [hpow_α, leftSpecMap_mk, leftSpecFrobLeftShift_mk]
      exact InvariantForm.frobLeftLeftForm_specBilin_mk P r.1 (wl.targetForm α) _ _
    have hfst_α : frobLeftFst P ((frobTensorLeft P r.1 (wl.target α)).rsmul xα
        ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) =
        (wl.hom α (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m)) : wl.target α) := by
      change (wl.target α).rsmul (wl.hom α a) ((SymmetricAlgebra.ι ℝ N ρ) ^ m) = _
      exact ((wl.hom α).map_rsmul a _).symm
    have hRHS' : ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
        ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
          (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι (leftSpecMk B_w x₀))))
        (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι (leftSpecMk B_w x₀))) =
        soergelAug ℝ N ((demazureOp P r.1).demazure
          ((wl.targetForm α).toFun
            (wl.hom α (B_u.rsmul a ((SymmetricAlgebra.ι ℝ N ρ) ^ m))) (wl.hom α a))) := by
      rw [hRHS, hfst_α]; rfl
    exact hRHS'.symm

/-- **Left-Tensor Hard Lefschetz Engine**: if `ι : B_w ⟶ frobTensorLeft P r.1 B_u` is
form-preserving with injective `leftSpecMap ι`, `ℓ(w) = ℓ(u) + 1`, `B_u` is graded-free and
satisfies Hodge–Riemann at `ρ` with `WeakLefschetz` structure `wl`, `P.root' r.1 (u(ρ)) > 0`,
`B_w` satisfies the length-`w` parity vanishing, and every lower `wl`-term is nonnegative with the
`w`-Hodge–Riemann sign on kernels of `L_R(ρ) ^ (m + 1)`, then `B_w` satisfies Hard Lefschetz at
`ρ`. -/
theorem hardLefschetz_of_leftTensor_wl [Finite ι] {P : RootPairing ι ℝ M N}
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {w u : P.weylGroup}
    {B_w B_u : GradedRBimodule ℝ N} [FiniteDimensional ℝ (leftSpec B_w)]
    (hfree_u : (GradedRModule.ofBimodule B_u).IsGradedFree)
    (ω_w : InvariantForm B_w) (ω_u : InvariantForm B_u)
    (hnd_w : ω_w.specBilin.Nondegenerate)
    (r : b.support)
    (hlen : (weylCoxeterSystem P b).length w = (weylCoxeterSystem P b).length u + 1)
    (ι : B_w ⟶ frobTensorLeft P r.1 B_u)
    (hform : ω_w = (ω_u.frobLeftLeftForm P r.1).pullback ι)
    (hinj : Function.Injective (leftSpecMap ι))
    (hparity : ∀ k : ℕ, ¬ Even (((weylCoxeterSystem P b).length w : ℤ) - (k : ℤ)) →
      (leftSpecGrading B_w).piece (-(k : ℤ)) = ⊥)
    (wl : WeakLefschetz P b u B_u ω_u) (ρ : N)
    (hpos_r : 0 < P.root' r.1 (weylCoweightEquiv P u ρ))
    (hHR_u : SatisfiesHR ω_u.toGradedFormSpace ((weylCoxeterSystem P b).length u)
      (leftSpecLefschetz B_u ρ))
    (hlower : ∀ (m : ℕ), Even (((weylCoxeterSystem P b).length w : ℤ) - ((m + 1 : ℕ) : ℤ)) →
      ∀ (X : leftSpec B_w),
        X ∈ (leftSpecGrading B_w).piece (-((m + 1 : ℕ) : ℤ)) →
        (leftSpecLefschetz B_w ρ ^ (m + 1)) X = 0 →
        ∀ α : Fin wl.m,
          0 ≤ ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length w : ℤ) - ((m + 1 : ℕ) : ℤ)) / 2)) *
            (P.root' (wl.rootIdx α) ρ *
              ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
                ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) *
              ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
                ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
                  (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)))
                (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)))) :
    SatisfiesHL ω_w.toGradedFormSpace (leftSpecLefschetz B_w ρ) := by
  have hLw := isLefschetzOp_leftSpecLefschetz ω_w ρ
  refine (satisfiesHL_iff_inj_pow hLw hnd_w).mpr fun k ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro ⟨X, hX_mem⟩ hX_ker
  have hX_pow : (leftSpecLefschetz B_w ρ ^ k) X = 0 := by
    have h := congrArg Subtype.val hX_ker
    simpa [coe_lefschetzPow] using h
  refine Subtype.ext ?_
  cases k with
  | zero => simpa using hX_pow
  | succ m =>
    by_cases heven : Even (((weylCoxeterSystem P b).length w : ℤ) - ((m + 1 : ℕ) : ℤ))
    · have heq_sub : ((weylCoxeterSystem P b).length w : ℤ) - ((m + 1 : ℕ) : ℤ) =
          ((weylCoxeterSystem P b).length u : ℤ) - (m : ℤ) := by omega
      let y : leftSpec B_u := frobLeftCounit P r.1 B_u (leftSpecMap ι X)
      have hy_mem : y ∈ (leftSpecGrading B_u).piece (-(m : ℤ)) := by
        have h := frobLeftCounit_mem_piece P r.1 B_u (leftSpecMap_mem_piece ι hX_mem)
        rwa [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at h
      have hy_prim : (⟨y, hy_mem⟩ : ω_u.toGradedFormSpace.piece (-(m : ℤ))) ∈
          primitiveSubspace ω_u.toGradedFormSpace (leftSpecLefschetz B_u ρ) m := by
        change (leftSpecLefschetz B_u ρ ^ (m + 1)) y = 0
        rw [← frobLeftCounit_lefschetz_pow, ← leftSpecMap_lefschetz_pow, hX_pow,
          map_zero, map_zero]
      have hy_zero : y = 0 := by
        by_contra hy_ne
        have hy_sub_ne : (⟨y, hy_mem⟩ : ω_u.toGradedFormSpace.piece (-(m : ℤ))) ≠ 0 :=
          fun h ↦ hy_ne (congrArg Subtype.val h)
        have hpos_u : 0 < ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - (m : ℤ)) / 2)) *
            ω_u.specBilin ((leftSpecLefschetz B_u ρ ^ m) y) y :=
          hHR_u.hr m (heq_sub ▸ heven) ⟨y, hy_mem⟩ hy_prim hy_sub_ne
        have hdiag := leftSpec_frobLeft_pow_diag_of_wl ω_w ω_u r ι hform wl ρ m X
        rw [hX_pow, map_zero, LinearMap.zero_apply] at hdiag
        let sgn : ℝ :=
          (-1 : ℝ) ^ ((((weylCoxeterSystem P b).length w : ℤ) - ((m + 1 : ℕ) : ℤ)) / 2)
        have hmul0 : 0 = sgn * (P.root' r.1 (weylCoweightEquiv P u ρ) *
              ω_u.specBilin ((leftSpecLefschetz B_u ρ ^ m) y) y) +
            ∑ α : Fin wl.m, sgn * (P.root' (wl.rootIdx α) ρ *
              ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
                ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) *
              ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
                ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
                  (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)))
                (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X))) := by
          have := congrArg (sgn * ·) hdiag
          simpa [mul_add, Finset.mul_sum] using this
        have hterm1 : 0 < sgn * (P.root' r.1 (weylCoweightEquiv P u ρ) *
            ω_u.specBilin ((leftSpecLefschetz B_u ρ ^ m) y) y) := by
          have hsgn : sgn =
              (-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - (m : ℤ)) / 2) := by
            simp only [sgn, heq_sub]
          rw [hsgn, mul_left_comm]
          exact mul_pos hpos_r hpos_u
        have hsum_nn : 0 ≤ ∑ α : Fin wl.m, sgn * (P.root' (wl.rootIdx α) ρ *
            ((-1 : ℝ) ^ ((((weylCoxeterSystem P b).length u : ℤ) - 1 -
              ((weylCoxeterSystem P b).length (wl.z α) : ℤ)) / 2)) *
            ((wl.targetForm α).frobLeftLeftForm P r.1).specBilin
              ((leftSpecLefschetz (frobTensorLeft P r.1 (wl.target α)) ρ ^ m)
                (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X)))
              (leftSpecFrobLeftShift P r.1 (wl.hom α) (leftSpecMap ι X))) :=
          Finset.sum_nonneg fun α _ ↦ hlower m heven X hX_mem hX_pow α
        linarith
      have hmem_range : leftSpecMap ι X ∈ LinearMap.range (frobLeftUnit P r.1 B_u) := by
        rw [frobLeftUnit_range_eq_ker_counit]
        exact hy_zero
      obtain ⟨z, hz⟩ := hmem_range
      have hz_mem : z ∈ (leftSpecGrading B_u).piece (-((m + 2 : ℕ) : ℤ)) := by
        have h := mem_piece_of_frobLeftUnit_mem_piece P r.1 hfree_u
          (hz.symm ▸ leftSpecMap_mem_piece ι hX_mem)
        rwa [show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by omega] at h
      have hz_ker_succ : (leftSpecLefschetz B_u ρ ^ (m + 1)) z = 0 := by
        apply frobLeftUnit_injective P r.1 hfree_u
        rw [map_zero, frobLeftUnit_lefschetz_pow, hz, ← leftSpecMap_lefschetz_pow, hX_pow,
          map_zero]
      have hz_ker_two : (leftSpecLefschetz B_u ρ ^ (m + 2)) z = 0 := by
        rw [pow_succ', mul_apply_eq_comp, hz_ker_succ, map_zero]
      have hz_zero : z = 0 := by
        have hinj_u := (hHR_u.hl.bijective_pow (m + 2)).1
        have h0 : lefschetzPow ω_u.toGradedFormSpace (leftSpecLefschetz B_u ρ)
            hHR_u.hl.isLefschetz (m + 2) ⟨z, hz_mem⟩ = 0 :=
          Subtype.ext (by change (leftSpecLefschetz B_u ρ ^ (m + 2)) z = 0; exact hz_ker_two)
        exact congrArg Subtype.val (hinj_u (h0.trans (map_zero _).symm))
      exact hinj (by rw [← hz, hz_zero, map_zero]; exact (map_zero _).symm)
    · have hbot := hparity (m + 1) heven
      change X ∈ (leftSpecGrading B_w).piece (-((m + 1 : ℕ) : ℤ)) at hX_mem
      rw [hbot, Submodule.mem_bot] at hX_mem
      exact hX_mem

/-! ### Segment Homotopy on `IsAmple` / `IsWallAmple` and Wall-Crossing into `IsAmple` -/

theorem leftSpecLefschetz_add (B : GradedRBimodule ℝ N) (y₁ y₂ : N) :
    leftSpecLefschetz B (y₁ + y₂) = leftSpecLefschetz B y₁ + leftSpecLefschetz B y₂ := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp only [leftSpecLefschetz_mk, LinearMap.add_apply, map_add, B.add_rsmul]

theorem leftSpecLefschetz_smul (B : GradedRBimodule ℝ N) (c : ℝ) (y : N) :
    leftSpecLefschetz B (c • y) = c • leftSpecLefschetz B y := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp only [leftSpecLefschetz_mk, LinearMap.smul_apply, map_smul]
  have hr : B.rsmul a (c • SymmetricAlgebra.ι ℝ N y) =
      c • B.rsmul a (SymmetricAlgebra.ι ℝ N y) := by
    rw [Algebra.smul_def, B.rsmul_mul, B.rsmul_algebraMap', B.rsmul_smul_left]
  rw [hr, map_smul]

/-- **Open-cone Hodge–Riemann (`gHR_open`)**: if Hard Lefschetz holds on the whole ample cone and
Hodge–Riemann holds at one ample point `ρ₀`, then Hodge–Riemann holds at every ample point. -/
theorem satisfiesHR_ample_of_exists_and_forall_HL {P : RootPairing ι ℝ M N} {b : P.Base}
    {B : GradedRBimodule ℝ N} [FiniteDimensional ℝ (leftSpec B)] {ω : InvariantForm B} {d : ℕ}
    {ρ₀ : N} (hρ₀ : IsAmple P b ρ₀)
    (hHR₀ : SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B ρ₀))
    (hHL : ∀ ρ, IsAmple P b ρ → SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ)) :
    ∀ ρ, IsAmple P b ρ → SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B ρ) := by
  intro ρ₁ hρ₁
  refine hodgeRiemann_of_segment_hardLefschetz (fun t ht ↦ ?_) hHR₀
  rw [← leftSpecLefschetz_smul, ← leftSpecLefschetz_smul, ← leftSpecLefschetz_add]
  exact hHL _ (hρ₀.segment P b hρ₁ ht)

/-- **Wall Hodge–Riemann (`gHR_wall`)**: if Hodge–Riemann holds on the open ample cone and
Hard Lefschetz holds at a wall-ample point `ρ₀`, then Hodge–Riemann holds at `ρ₀`. -/
theorem satisfiesHR_wall_of_ample_and_HL {P : RootPairing ι ℝ M N} {b : P.Base}
    {B : GradedRBimodule ℝ N} [FiniteDimensional ℝ (leftSpec B)] {ω : InvariantForm B} {d : ℕ}
    {s : b.support} {ρ₀ : N} (hρ₀ : IsWallAmple P b s ρ₀)
    (hHR_open : ∀ ρ, IsAmple P b ρ →
      SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B ρ))
    (hHL₀ : SatisfiesHL ω.toGradedFormSpace (leftSpecLefschetz B ρ₀)) :
    SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B ρ₀) := by
  obtain ⟨ρ₁, hρ₁⟩ := exists_isAmple P b
  refine hodgeRiemann_of_segment_hardLefschetz (fun t ht ↦ ?_) (hHR_open ρ₁ hρ₁)
  rw [← leftSpecLefschetz_smul, ← leftSpecLefschetz_smul, ← leftSpecLefschetz_add]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simpa using hHL₀
  · exact (hHR_open _ (hρ₁.segment_from_ample_to_wall P b hρ₀ ⟨ht.1, hlt⟩)).hl

/-- **Wall-crossing into the ample cone**: if `(B, ω, d)` satisfies Hodge–Riemann at a wall-ample
`ρ₀` on the `s`-wall, then `frobTensorRight P B s.1` satisfies Hodge–Riemann at degree `d + 1` at
some ample point `ρ`. -/
theorem exists_ample_satisfiesHR_frobTensorRight [Finite ι] (P : RootPairing ι ℝ M N) (b : P.Base)
    {B : GradedRBimodule ℝ N} [FiniteDimensional ℝ (leftSpec B)] {ω : InvariantForm B} {d : ℕ}
    (s : b.support) {ρ₀ : N} (hρ₀ : IsWallAmple P b s ρ₀)
    (hHR₀ : SatisfiesHR ω.toGradedFormSpace d (leftSpecLefschetz B ρ₀)) :
    ∃ ρ : N, IsAmple P b ρ ∧
      SatisfiesHR (InvariantForm.frobTensorRightForm P ω s.1).toGradedFormSpace (d + 1)
        (leftSpecLefschetz (frobTensorRight P B s.1) ρ) := by
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
    exists_pos_satisfiesHR_frobTensorRight P ω s.1 hρ₀.1 hHR₀
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hρ₀.exists_pos_perturb_ample P b
  let ε : ℝ := min ε₀ ε₁ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₀_pos hε₁_pos)
  have hε_def : ε = min ε₀ ε₁ / 2 := rfl
  have hε_lt₀ : ε < ε₀ := by linarith [min_le_left ε₀ ε₁, lt_min hε₀_pos hε₁_pos, hε_def]
  have hε_lt₁ : ε < ε₁ := by linarith [min_le_right ε₀ ε₁, lt_min hε₀_pos hε₁_pos, hε_def]
  exact ⟨ρ₀ + ε • ((2 : ℝ)⁻¹ • P.coroot s.1),
    hε₁ ε ⟨hε_pos, hε_lt₁⟩, hε₀ ε ⟨hε_pos, hε_lt₀⟩⟩

end LeftTensorEngine

end SoergelBimodule
