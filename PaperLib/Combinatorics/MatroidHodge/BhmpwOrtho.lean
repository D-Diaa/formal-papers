module

public import PaperLib.Combinatorics.MatroidHodge.BhmpwDecomp
public import PaperLib.Combinatorics.MatroidHodge.ColoopBlowup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality and Diagonal Degree Identities for the BHMPW Decomposition

This file proves the three top-degree intersection identities for the BHMPW semi-small
decomposition of `bergmanFan M` at a non-coloop `e ∈ M.E`:
- `Matroid.balancedDeg_bhmpwPull_mul_psi`: cross orthogonality `deg(θ(a) · ψ_G(y)) = 0`.
- `Matroid.balancedDeg_psi_mul_psi_of_ne`: off-diagonal orthogonality
  `deg(ψ_F(y₁) · ψ_G(y₂)) = 0`.
- `Matroid.balancedDeg_psi_mul_psi_self`: diagonal degree
  `deg(ψ_G(y₁) · ψ_G(y₂)) = -deg_{B_G}(y₁ · y₂)`.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace Matroid

section BhmpwOrthoProof

variable {α : Type} [Finite α] [DecidableEq α]

/-! ### 1. Basic `bhmpwPhi` and Index Helpers -/

private lemma bhmpwPhi_X_inl (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) :
    bhmpwPhi M G (MvPolynomial.X (Sum.inl H)) =
      (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
        (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H) := by
  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl H)) = _
  rw [MvPolynomial.aeval_X]; rfl

/-- Evaluation of `bhmpwPhi` on a right-factor variable `Sum.inr K`. -/
lemma bhmpwPhi_X_inr (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e)
    (K : BergmanRay (M ／ (G.plus.val : Set α))) :
    bhmpwPhi M G (MvPolynomial.X (Sum.inr K)) =
      (bergmanFan M).rayClass (bhmpwRightRay M G K) := by
  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr K)) = _
  rw [MvPolynomial.aeval_X]; rfl

private lemma bhmpwPhi_monomial_mem_piece (M : Matroid α) [M.Loopless] {e : α}
    (G : BhmpwIdx M e)
    (σ : Finset (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α)))) :
    bhmpwPhi M G (∏ v ∈ σ, MvPolynomial.X v) ∈ (bergmanFan M).piece σ.card := by
  induction σ using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, map_one, Finset.card_empty]
    exact SetLike.GradedOne.one_mem
  | cons v s hv ih =>
    rw [Finset.prod_cons, map_mul, Finset.card_cons, Nat.add_comm]
    refine SetLike.GradedMul.mul_mem ?_ ih
    cases v with
    | inl H =>
      rw [bhmpwPhi_X_inl]
      exact Submodule.add_mem _ ((bergmanFan M).rayClass_mem_one _)
        ((bergmanFan M).rayClass_mem_one _)
    | inr K =>
      rw [bhmpwPhi_X_inr]
      exact (bergmanFan M).rayClass_mem_one _

private lemma bhmpwBaseFan_coneMonomial_eq_mk (M : Matroid α) [M.Loopless] {e : α}
    (G : BhmpwIdx M e)
    (σ : Finset (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α)))) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bhmpwBaseFan M G).coneMonomial σ =
      Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal (∏ v ∈ σ, MvPolynomial.X v) := by
  dsimp only
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  rw [SimplicialFan.coneMonomial_def, map_prod]; rfl

omit [Finite α] in
private lemma bhmpwIdx_plus_injective (M : Matroid α) {e : α} {F G : BhmpwIdx M e}
    (h : F.plus = G.plus) : F = G := by
  apply BhmpwIdx.ext; apply BergmanRay.ext
  have hv : insert e F.ray.val = insert e G.ray.val := congrArg BergmanRay.val h
  have h1 := congrArg (fun s : Finset α ↦ s.erase e) hv
  simpa [Finset.erase_insert F.notMem, Finset.erase_insert G.notMem] using h1

/-- A ray `R` strictly containing `F⁺` determines a Bergman ray `R \ F⁺` of `M ／ F⁺`. -/
def superRayOfPlus (M : Matroid α) {e : α} (F : BhmpwIdx M e)
    {R : BergmanRay M} (hss : F.plus.val ⊂ R.val) :
    BergmanRay (M ／ (F.plus.val : Set α)) where
  val := R.val \ F.plus.val
  isFlat := by
    rw [contract_isFlat_iff_of_isFlat F.plus.isFlat]
    refine ⟨?_, Finset.disjoint_coe.mpr disjoint_sdiff_self_right⟩
    have hEq : (F.plus.val : Set α) ∪ ((R.val \ F.plus.val : Finset α) : Set α) =
        (R.val : Set α) := by
      rw [← Finset.coe_union, Finset.union_sdiff_of_subset hss.le]
    exact hEq ▸ R.isFlat
  nonempty := Finset.sdiff_nonempty.mpr hss.not_ge
  ssubset_ground := by
    rw [contract_ground, Finset.coe_sdiff]
    refine ⟨Set.sdiff_subset_sdiff_left R.subset_ground, fun hrev ↦ ?_⟩
    have hRE : (R.val : Set α) = M.E := Set.Subset.antisymm R.subset_ground fun x hx ↦
      if hxF : x ∈ (F.plus.val : Set α) then hss.le hxF else (hrev ⟨hx, hxF⟩).1
    exact R.ssubset_ground.2 hRE.symm.subset

omit [Finite α] in
@[simp] lemma superRayOfPlus_val (M : Matroid α) {e : α} (F : BhmpwIdx M e)
    {R : BergmanRay M} (hss : F.plus.val ⊂ R.val) :
    (superRayOfPlus M F hss).val = R.val \ F.plus.val := rfl

omit [Finite α] in
lemma bhmpwRightRay_superRayOfPlus (M : Matroid α) {e : α} (F : BhmpwIdx M e)
    {R : BergmanRay M} (hss : F.plus.val ⊂ R.val) :
    bhmpwRightRay M F (superRayOfPlus M F hss) = R := by
  apply BergmanRay.ext
  change F.plus.val ∪ (R.val \ F.plus.val) = R.val
  exact Finset.union_sdiff_of_subset hss.le

lemma bhmpwPull_delRay (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (G.delRay heE hne)) =
      (bergmanFan M).rayClass G.ray + (bergmanFan M).rayClass G.plus := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  rw [bhmpwPull_rayClass]
  have hneGP : G.ray ≠ G.plus := fun h ↦ G.notMem (congrArg BergmanRay.val h ▸
    Finset.mem_insert_self e G.ray.val)
  have h1 : G.ray.val \ {e} = (G.delRay heE hne).val := by
    change G.ray.val \ {e} = G.ray.val
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem G.notMem]
  have h2 : G.plus.val \ {e} = (G.delRay heE hne).val := by
    change insert e G.ray.val \ {e} = G.ray.val
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert G.notMem]
  rw [Finset.sum_eq_add G.ray G.plus hneGP]
  · simp only [h1, h2, ↓reduceIte]
  · intro R _ ⟨hR1, hR2⟩
    refine ite_eq_right_iff.mpr fun hEq ↦ ?_
    change R.val \ {e} = G.ray.val at hEq
    by_cases heR : e ∈ R.val
    · exfalso; apply hR2; apply BergmanRay.ext
      change R.val = insert e G.ray.val
      rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heR]
    · exfalso; apply hR1; apply BergmanRay.ext
      rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heR]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bhmpwPhi_X_inl_eq_bhmpwPull (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    ∃ H_N : BergmanRay (M ＼ {e}),
      bhmpwPhi M G (MvPolynomial.X (Sum.inl H)) =
        bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H_N) := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  have heH : e ∉ H.val := fun h ↦ G.notMem (by
    have hs : (H.val : Set α) ⊆ (G.ray.val : Set α) := by
      simpa [restrict_ground_eq] using H.subset_ground
    exact hs h)
  have h1 : (bhmpwLeftRay M G H).val ≠ {e} := fun hEq ↦ by
    have : e ∈ H.val := hEq.symm ▸ Finset.mem_singleton_self e
    exact heH this
  let H_N : BergmanRay (M ＼ {e}) := nonColoopRaySdiff M heE hne (bhmpwLeftRay M G H) h1
  have hHN_val : H_N.val = H.val := by
    change H.val \ {e} = H.val
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heH]
  refine ⟨H_N, ?_⟩
  rw [bhmpwPhi_X_inl, bhmpwPull_rayClass]
  have hneLR : bhmpwLeftRay M G H ≠ bhmpwLeftPlusRay M G H := fun h ↦
    heH (congrArg BergmanRay.val h ▸ Finset.mem_insert_self e H.val)
  have hL : (bhmpwLeftRay M G H).val \ {e} = H_N.val := rfl
  have hR : (bhmpwLeftPlusRay M G H).val \ {e} = H_N.val := by
    rw [hHN_val]
    change insert e H.val \ {e} = H.val
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert heH]
  symm
  rw [Finset.sum_eq_add (bhmpwLeftRay M G H) (bhmpwLeftPlusRay M G H) hneLR]
  · simp only [hL, hR, ↓reduceIte]
  · intro R _ ⟨hR1, hR2⟩
    refine ite_eq_right_iff.mpr fun hEq ↦ ?_
    rw [hHN_val] at hEq
    by_cases heR : e ∈ R.val
    · exfalso; apply hR2; apply BergmanRay.ext
      change R.val = insert e H.val
      rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heR]
    · exfalso; apply hR1; apply BergmanRay.ext
      change R.val = H.val
      rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heR]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Orthogonality and Diagonal Degree Identities -/

/-- Cross orthogonality: `deg_{Σ_M}(θ(a) * ψ_G(y)) = 0`. -/
theorem balancedDeg_bhmpwPull_mul_psi (M : Matroid α) [M.Loopless]
    {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (hr3 : 3 ≤ M.rank)
    (G : BhmpwIdx M e) {m₁ m₂ : ℕ} (hm : m₁ + (m₂ + 1) = (bergmanFan M).dim)
    {a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (ha : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      a ∈ (bergmanFan (M ＼ {e})).piece m₁)
    {y : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y ∈ (bhmpwBaseFan M G).piece m₂) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPull M heE hne a * bhmpwPsi M G y,
        hm ▸ SetLike.GradedMul.mul_mem (bhmpwPull_mem_piece M heE hne ha)
          (bhmpwPsi_mem_piece M G hy)⟩ = 0 := by
  dsimp only at a ha y hy ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  have hprod : bhmpwRho M heE hne G a * y = 0 := by
    have hmem := SetLike.GradedMul.mul_mem (bhmpwRho_mem_piece M heE hne G ha) hy
    have hdim := bhmpwBaseFan_dim M G hr3
    have hbot := (bhmpwBaseFan M G).piece_eq_bot_of_gt (k := m₁ + m₂) (by omega)
    rw [hbot] at hmem
    exact hmem
  have hzero : bhmpwPull M heE hne a * bhmpwPsi M G y = 0 := by
    rw [bhmpwPull_mul_psi M heE hne G a y, hprod, map_zero]
  have hsub : (⟨bhmpwPull M heE hne a * bhmpwPsi M G y,
      hm ▸ SetLike.GradedMul.mul_mem (bhmpwPull_mem_piece M heE hne ha)
        (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) = 0 :=
    Subtype.ext hzero
  rw [hsub, map_zero]

/-- Off-diagonal orthogonality when `F.plus.val ⊂ G.plus.val`. -/
private lemma balancedDeg_psi_mul_psi_of_ssubset (M : Matroid α) [M.Loopless]
    {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (hr3 : 3 ≤ M.rank)
    {F G : BhmpwIdx M e} (hss : F.plus.val ⊂ G.plus.val)
    {m₁ m₂ : ℕ} (hm : (m₁ + 1) + (m₂ + 1) = (bergmanFan M).dim)
    {y₁ : let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
      let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
      (bhmpwBaseFan M F).ChowRing}
    (hy₁ : let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
      let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
      y₁ ∈ (bhmpwBaseFan M F).piece m₁)
    {y₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y₂ ∈ (bhmpwBaseFan M G).piece m₂) :
    let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
    let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPsi M F y₁ * bhmpwPsi M G y₂,
        hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hy₁)
          (bhmpwPsi_mem_piece M G hy₂)⟩ = 0 := by
  dsimp only at y₁ hy₁ y₂ hy₂ ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
  let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  suffices hgen : ∀ x (hx : x ∈ (bhmpwBaseFan M F).piece m₁),
      ∀ y (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M F x * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G hy)⟩ = 0 from hgen y₁ hy₁ y₂ hy₂
  intro x hx
  let sF : Set (bhmpwBaseFan M F).ChowRing :=
    {z | ∃ σ ∈ (bhmpwBaseFan M F).cones, σ.card = m₁ ∧ z = (bhmpwBaseFan M F).coneMonomial σ}
  have hx' : x ∈ Submodule.span ℝ sF := by
    rwa [← (bhmpwBaseFan M F).piece_eq_span_coneMonomial]
  refine Submodule.span_induction (s := sF)
    (p := fun x _ ↦ ∀ (hx : x ∈ (bhmpwBaseFan M F).piece m₁) y
      (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M F x * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G hy)⟩ = 0)
    (fun _ ⟨σ₁, _, hcard₁, hEq₁⟩ hx y hy ↦ ?_)
    (fun _ y hy ↦ by
      have h0 : (⟨bhmpwPsi M F 0 * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F (Submodule.zero_mem _))
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero])
    (fun a b ha_s hb_s ha hb hab y hy ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M F).piece m₁ := by
        rwa [(bhmpwBaseFan M F).piece_eq_span_coneMonomial]
      have hb_m : b ∈ (bhmpwBaseFan M F).piece m₁ := by
        rwa [(bhmpwBaseFan M F).piece_eq_span_coneMonomial]
      have hadd : (⟨bhmpwPsi M F (a + b) * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hab)
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          ⟨bhmpwPsi M F a * bhmpwPsi M G y,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F ha_m)
              (bhmpwPsi_mem_piece M G hy)⟩ +
          ⟨bhmpwPsi M F b * bhmpwPsi M G y,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hb_m)
              (bhmpwPsi_mem_piece M G hy)⟩ := by
        apply Subtype.ext; change bhmpwPsi M F (a + b) * _ = _ + _; rw [map_add, add_mul]
      rw [hadd, map_add, ha ha_m y hy, hb hb_m y hy, add_zero])
    (fun r a ha_s ha hra y hy ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M F).piece m₁ := by
        rwa [(bhmpwBaseFan M F).piece_eq_span_coneMonomial]
      have hsm : (⟨bhmpwPsi M F (r • a) * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hra)
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          r • ⟨bhmpwPsi M F a * bhmpwPsi M G y,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F ha_m)
              (bhmpwPsi_mem_piece M G hy)⟩ := by
        apply Subtype.ext; change bhmpwPsi M F (r • a) * _ = r • _; rw [map_smul, smul_mul_assoc]
      rw [hsm, map_smul, ha ha_m y hy, smul_zero]) hx' hx
  subst hEq₁
  let sG : Set (bhmpwBaseFan M G).ChowRing :=
    {z | ∃ σ ∈ (bhmpwBaseFan M G).cones, σ.card = m₂ ∧ z = (bhmpwBaseFan M G).coneMonomial σ}
  have hy' : y ∈ Submodule.span ℝ sG := by
    rwa [← (bhmpwBaseFan M G).piece_eq_span_coneMonomial]
  refine Submodule.span_induction (s := sG)
    (p := fun y _ ↦ ∀ (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M F ((bhmpwBaseFan M F).coneMonomial σ₁) * bhmpwPsi M G y,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G hy)⟩ = 0)
    (fun _ ⟨σ₂, _, hcard₂, hEq₂⟩ hy ↦ ?_)
    (fun _ ↦ by
      have h0 : (⟨bhmpwPsi M F ((bhmpwBaseFan M F).coneMonomial σ₁) * bhmpwPsi M G 0,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G (Submodule.zero_mem _))⟩ :
          (bergmanFan M).piece (bergmanFan M).dim) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero])
    (fun a b ha_s hb_s ha hb hab ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have hb_m : b ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have hadd : (⟨bhmpwPsi M F _ * bhmpwPsi M G (a + b),
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G hab)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          ⟨bhmpwPsi M F _ * bhmpwPsi M G a,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
              (bhmpwPsi_mem_piece M G ha_m)⟩ +
          ⟨bhmpwPsi M F _ * bhmpwPsi M G b,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
              (bhmpwPsi_mem_piece M G hb_m)⟩ := by
        apply Subtype.ext; change _ * bhmpwPsi M G (a + b) = _ + _; rw [map_add, mul_add]
      rw [hadd, map_add, ha ha_m, hb hb_m, add_zero])
    (fun r a ha_s ha hra ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have hsm : (⟨bhmpwPsi M F _ * bhmpwPsi M G (r • a),
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
            (bhmpwPsi_mem_piece M G hra)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          r • ⟨bhmpwPsi M F _ * bhmpwPsi M G a,
            hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
              (bhmpwPsi_mem_piece M G ha_m)⟩ := by
        apply Subtype.ext; change _ * bhmpwPsi M G (r • a) = r • _; rw [map_smul, mul_smul_comm]
      rw [hsm, map_smul, ha ha_m, smul_zero]) hy' hy
  subst hEq₂
  let p₁ := ∏ v ∈ σ₁, MvPolynomial.X (R := ℝ) v
  let p₂ := ∏ v ∈ σ₂, MvPolynomial.X (R := ℝ) v
  have hψ₁ : bhmpwPsi M F ((bhmpwBaseFan M F).coneMonomial σ₁) =
      (bergmanFan M).rayClass F.plus * bhmpwPhi M F p₁ := by
    rw [bhmpwBaseFan_coneMonomial_eq_mk, bhmpwPsi_quot]
  have hψ₂ : bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₂) =
      (bergmanFan M).rayClass G.plus * bhmpwPhi M G p₂ := by
    rw [bhmpwBaseFan_coneMonomial_eq_mk, bhmpwPsi_quot]
  let rem := bhmpwPhi M F p₁ * ((bergmanFan M).rayClass G.plus * bhmpwPhi M G p₂)
  have hrem_mem : rem ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) := by
    have h1 : bhmpwPhi M F p₁ ∈ (bergmanFan M).piece m₁ :=
      hcard₁ ▸ bhmpwPhi_monomial_mem_piece M F σ₁
    have h2 : bhmpwPhi M G p₂ ∈ (bergmanFan M).piece m₂ :=
      hcard₂ ▸ bhmpwPhi_monomial_mem_piece M G σ₂
    have hm' : m₁ + (1 + m₂) = (bergmanFan M).dim - 1 := by omega
    exact hm' ▸ SetLike.GradedMul.mul_mem h1
      (SetLike.GradedMul.mul_mem ((bergmanFan M).rayClass_mem_one G.plus) h2)
  have hrew : (⟨bhmpwPsi M F ((bhmpwBaseFan M F).coneMonomial σ₁) *
      bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₂),
      hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hx)
        (bhmpwPsi_mem_piece M G hy)⟩ :
      (bergmanFan M).piece (bergmanFan M).dim) =
      ⟨(bergmanFan M).rayClass F.plus * rem, by
        have hpos : 1 ≤ (bergmanFan M).dim := by
          rw [bergmanFan_dim]; omega
        have hmul := SetLike.GradedMul.mul_mem ((bergmanFan M).rayClass_mem_one F.plus) hrem_mem
        rwa [Nat.add_sub_of_le hpos] at hmul⟩ := by
    apply Subtype.ext
    change bhmpwPsi M F _ * bhmpwPsi M G _ = (bergmanFan M).rayClass F.plus * rem
    rw [hψ₁, hψ₂, mul_assoc]
  rw [hrew, (bergmanFan M).balancedDeg_rayClass_mul (isBalanced_bergmanFan M) F.plus
    ⟨rem, hrem_mem⟩]
  -- Show `starPull F.plus rem = bhmpwIota M F z` with `z ∈ B_F.piece (m₁ + 1 + m₂) = ⊥`.
  have hlift_v : ∀ v : BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α)),
      ∃ z : (bhmpwBaseFan M F).ChowRing, z ∈ (bhmpwBaseFan M F).piece 1 ∧
        (bergmanFan M).starPull F.plus (bhmpwPhi M G (MvPolynomial.X v)) =
          bhmpwIota M F z := fun v ↦ by
    cases v with
    | inl H =>
      obtain ⟨H_N, hHN⟩ := bhmpwPhi_X_inl_eq_bhmpwPull M heE hne G H
      refine ⟨bhmpwRho M heE hne F ((bergmanFan (M ＼ {e})).rayClass H_N),
        bhmpwRho_mem_piece M heE hne F ((bergmanFan (M ＼ {e})).rayClass_mem_one H_N), ?_⟩
      rw [hHN, starPull_bhmpwPull_eq M heE hne F]
    | inr K =>
      have hssR : F.plus.val ⊂ (bhmpwRightRay M G K).val :=
        lt_of_lt_of_le hss Finset.subset_union_left
      let K' := superRayOfPlus M F hssR
      refine ⟨(bhmpwBaseFan M F).rayClass (Sum.inr K'),
        (bhmpwBaseFan M F).rayClass_mem_one _, ?_⟩
      rw [bhmpwPhi_X_inr, ← bhmpwRightRay_superRayOfPlus M F hssR, ← bhmpwPhi_X_inr M F K',
        starPull_bhmpwPhi M F (MvPolynomial.X (Sum.inr K'))]
      rfl
  have hlift_p₂ : ∃ z₂ : (bhmpwBaseFan M F).ChowRing, z₂ ∈ (bhmpwBaseFan M F).piece σ₂.card ∧
      (bergmanFan M).starPull F.plus (bhmpwPhi M G p₂) = bhmpwIota M F z₂ := by
    suffices hgen : ∀ s : Finset (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
        BergmanRay (M ／ (G.plus.val : Set α))),
        ∃ z₂ : (bhmpwBaseFan M F).ChowRing, z₂ ∈ (bhmpwBaseFan M F).piece s.card ∧
          (bergmanFan M).starPull F.plus (bhmpwPhi M G (∏ v ∈ s, MvPolynomial.X v)) =
            bhmpwIota M F z₂ from hgen σ₂
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨1, SetLike.GradedOne.one_mem, ?_⟩
      rw [Finset.prod_empty, map_one, map_one, map_one]
    | cons v t hv ih =>
      obtain ⟨zv, hzv_mem, hzv_eq⟩ := hlift_v v
      obtain ⟨zt, hzt_mem, hzt_eq⟩ := ih
      refine ⟨zv * zt, by
        rw [Finset.card_cons, Nat.add_comm]
        exact SetLike.GradedMul.mul_mem hzv_mem hzt_mem, ?_⟩
      rw [Finset.prod_cons, map_mul, map_mul, hzv_eq, hzt_eq, map_mul]
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := hlift_p₂
  let K_G := superRayOfPlus M F hss
  have hG_eq : (bergmanFan M).starPull F.plus ((bergmanFan M).rayClass G.plus) =
      bhmpwIota M F ((bhmpwBaseFan M F).rayClass (Sum.inr K_G)) := by
    rw [← bhmpwRightRay_superRayOfPlus M F hss, ← bhmpwPhi_X_inr M F K_G,
      starPull_bhmpwPhi M F (MvPolynomial.X (Sum.inr K_G))]
    rfl
  let z := (bhmpwBaseFan M F).coneMonomial σ₁ *
    ((bhmpwBaseFan M F).rayClass (Sum.inr K_G) * z₂)
  have hz_mem : z ∈ (bhmpwBaseFan M F).piece (m₁ + (1 + m₂)) :=
    SetLike.GradedMul.mul_mem (hcard₁ ▸ (bhmpwBaseFan M F).coneMonomial_mem_piece σ₁)
      (SetLike.GradedMul.mul_mem ((bhmpwBaseFan M F).rayClass_mem_one _) (hcard₂ ▸ hz₂_mem))
  have hz_zero : z = 0 := by
    have hdim := bhmpwBaseFan_dim M F hr3
    have hbot := (bhmpwBaseFan M F).piece_eq_bot_of_gt (k := m₁ + (1 + m₂)) (by omega)
    rw [hbot] at hz_mem
    exact hz_mem
  have hstar_zero : (bergmanFan M).starPull F.plus rem = 0 := by
    change (bergmanFan M).starPull F.plus
      (bhmpwPhi M F p₁ * ((bergmanFan M).rayClass G.plus * bhmpwPhi M G p₂)) = 0
    rw [map_mul, map_mul, starPull_bhmpwPhi, ← bhmpwBaseFan_coneMonomial_eq_mk, hG_eq, hz₂_eq,
      ← map_mul, ← map_mul]
    change bhmpwIota M F z = 0
    rw [hz_zero, map_zero]
  have hsub : (⟨(bergmanFan M).starPull F.plus rem,
      (bergmanFan M).starPull_mem_piece F.plus hrem_mem⟩ :
      ((bergmanFan M).star F.plus).piece ((bergmanFan M).star F.plus).dim) = 0 :=
    Subtype.ext hstar_zero
  rw [hsub, map_zero]

/-- Off-diagonal orthogonality: for `F ≠ G`, `deg_{Σ_M}(ψ_F(y₁) * ψ_G(y₂)) = 0`. -/
theorem balancedDeg_psi_mul_psi_of_ne (M : Matroid α) [M.Loopless]
    {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (hr3 : 3 ≤ M.rank)
    {F G : BhmpwIdx M e} (hFG : F ≠ G)
    {m₁ m₂ : ℕ} (hm : (m₁ + 1) + (m₂ + 1) = (bergmanFan M).dim)
    {y₁ : let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
      let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
      (bhmpwBaseFan M F).ChowRing}
    (hy₁ : let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
      let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
      y₁ ∈ (bhmpwBaseFan M F).piece m₁)
    {y₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y₂ ∈ (bhmpwBaseFan M G).piece m₂) :
    let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
    let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPsi M F y₁ * bhmpwPsi M G y₂,
        hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hy₁)
          (bhmpwPsi_mem_piece M G hy₂)⟩ = 0 := by
  dsimp only at y₁ hy₁ y₂ hy₂ ⊢
  let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
  let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  have hnePlus : F.plus ≠ G.plus := fun h ↦ hFG (bhmpwIdx_plus_injective M h)
  by_cases hcone : ({F.plus, G.plus} : Finset (BergmanRay M)) ∈ (bergmanFan M).cones
  · have hch := (mem_bergmanFan_cones_iff M).mp hcone
    rcases hch F.plus (by simp) G.plus (by simp) with hsub | hsub
    · have hss : F.plus.val ⊂ G.plus.val :=
        lt_of_le_of_ne hsub (fun hEq ↦ hnePlus (BergmanRay.ext hEq))
      exact balancedDeg_psi_mul_psi_of_ssubset M heE hne hr3 hss hm hy₁ hy₂
    · have hss : G.plus.val ⊂ F.plus.val :=
        lt_of_le_of_ne hsub (fun hEq ↦ hnePlus (BergmanRay.ext hEq.symm))
      have hcomm : (⟨bhmpwPsi M F y₁ * bhmpwPsi M G y₂,
          hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hy₁)
            (bhmpwPsi_mem_piece M G hy₂)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          ⟨bhmpwPsi M G y₂ * bhmpwPsi M F y₁,
            (show (m₂ + 1) + (m₁ + 1) = (bergmanFan M).dim by omega) ▸
              SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hy₂)
                (bhmpwPsi_mem_piece M F hy₁)⟩ := by
        apply Subtype.ext; exact mul_comm _ _
      rw [hcomm]
      exact balancedDeg_psi_mul_psi_of_ssubset M heE hne hr3 hss (by omega) hy₂ hy₁
  · obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
    obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
    have hpair0 : (bergmanFan M).rayClass F.plus * (bergmanFan M).rayClass G.plus = 0 := by
      have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hcone
      rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hnePlus] at h0
    have hzero : bhmpwPsi M F (Ideal.Quotient.mk _ p₁) *
        bhmpwPsi M G (Ideal.Quotient.mk _ p₂) = 0 := by
      rw [bhmpwPsi_quot, bhmpwPsi_quot]
      calc (bergmanFan M).rayClass F.plus * bhmpwPhi M F p₁ *
            ((bergmanFan M).rayClass G.plus * bhmpwPhi M G p₂)
          = ((bergmanFan M).rayClass F.plus * (bergmanFan M).rayClass G.plus) *
              (bhmpwPhi M F p₁ * bhmpwPhi M G p₂) := by ring
        _ = 0 := by rw [hpair0, zero_mul]
    have hsub : (⟨bhmpwPsi M F (Ideal.Quotient.mk _ p₁) *
        bhmpwPsi M G (Ideal.Quotient.mk _ p₂),
        hm ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M F hy₁)
          (bhmpwPsi_mem_piece M G hy₂)⟩ :
        (bergmanFan M).piece (bergmanFan M).dim) = 0 := Subtype.ext hzero
    rw [hsub, map_zero]

/-- Diagonal degree identity: `deg_{Σ_M}(ψ_G(y₁) * ψ_G(y₂)) = -deg_{B_G}(y₁ * y₂)`. -/
theorem balancedDeg_psi_mul_psi_self (M : Matroid α) [M.Loopless]
    {e : α} (hr3 : 3 ≤ M.rank) (G : BhmpwIdx M e) {m₁ m₂ : ℕ}
    (hm : m₁ + m₂ = let _ : (M ↾ (G.ray.val : Set α)).Loopless :=
        restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).dim)
    {y₁ y₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy₁ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y₁ ∈ (bhmpwBaseFan M G).piece m₁)
    (hy₂ : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y₂ ∈ (bhmpwBaseFan M G).piece m₂) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPsi M G y₁ * bhmpwPsi M G y₂,
        (show (m₁ + 1) + (m₂ + 1) = (bergmanFan M).dim by
          have := bhmpwBaseFan_dim M G hr3; dsimp only at this hm; omega) ▸
          SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hy₁)
            (bhmpwPsi_mem_piece M G hy₂)⟩ =
      -(bhmpwBaseFan M G).balancedDeg
        ((isBalanced_bergmanFan _).prod (isBalanced_bergmanFan _))
        ⟨y₁ * y₂, hm ▸ SetLike.GradedMul.mul_mem hy₁ hy₂⟩ := by
  dsimp only at hm y₁ y₂ hy₁ hy₂ ⊢
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ↾ (G.plus.val : Set α)).Loopless := restr_is_loopless M G.plus.subset_ground
  let _ : ((M ↾ (G.plus.val : Set α)) ＼ {e}).Loopless :=
    coloop_delete_loopless (M ↾ (G.plus.val : Set α))
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let _ : (M ↾ (G.plus.val : Set α)).Nonempty :=
    ⟨⟨e, by rw [restrict_ground_eq]; exact Finset.mem_insert_self e _⟩⟩
  let L := bergmanFan (M ↾ (G.ray.val : Set α))
  let L' := bergmanFan (M ↾ (G.plus.val : Set α))
  let R := bergmanFan (M ／ (G.plus.val : Set α))
  let hL := isBalanced_bergmanFan (M ↾ (G.ray.val : Set α))
  let hL' := isBalanced_bergmanFan (M ↾ (G.plus.val : Set α))
  let hR := isBalanced_bergmanFan (M ／ (G.plus.val : Set α))
  let starIso := bergmanFanStarIso M G.plus
  let eqIso := bergmanFanEqIso G.restrict_delete_eq
  let colPull : L.ChowRing →ₐ[ℝ] L'.ChowRing :=
    (coloopPull (M ↾ (G.plus.val : Set α)) G.isColoop_restrict).comp
      eqIso.symm.chowEquiv.toAlgHom
  have hcolPull_mem : ∀ {k a}, a ∈ L.piece k → colPull a ∈ L'.piece k := fun ha ↦
    coloopPull_mem_piece _ G.isColoop_restrict (eqIso.symm.chowEquiv_mem_piece ha)
  -- Express `starIso.chowEquiv (starPull G.plus x_{G⁺})` as `-(inl α_{L'} + inr β_R)`.
  obtain ⟨j₀, hj₀E, hj₀G⟩ := Set.exists_of_ssubset G.plus.ssubset_ground
  have hj₀G' : j₀ ∉ G.plus.val := fun h ↦ hj₀G h
  have heG : e ∈ G.plus.val := Finset.mem_insert_self e _
  have heE' : e ∈ groundFinset M := G.plus.val_subset_groundFinset heG
  have hj₀E' : j₀ ∈ groundFinset M := mem_groundFinset.mpr hj₀E
  let c : α → ℝ := fun i ↦ (if i = e then 1 else 0) - (if i = j₀ then 1 else 0)
  have hf_mem : (fun F : BergmanRay M ↦ ∑ i ∈ F.val, c i) ∈ (bergmanFan M).linForms :=
    ⟨c, by simp [c, heE', hj₀E'], fun _ ↦ rfl⟩
  have hf1 : (∑ i ∈ G.plus.val, c i) = 1 := by
    simp [c, heG, hj₀G']
  let β_R : R.ChowRing := ∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
    (if j₀ ∉ K.val then (1 : ℝ) else 0) • R.rayClass K
  have hβ_mem : β_R ∈ R.piece 1 :=
    Submodule.sum_mem _ fun K _ ↦ Submodule.smul_mem _ _ (R.rayClass_mem_one K)
  have hself_eq : starIso.chowEquiv ((bergmanFan M).starPull G.plus
      ((bergmanFan M).rayClass G.plus)) =
      -(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
        SimplicialFan.prodInrHom L' R β_R) := by
    rw [(bergmanFan M).starPull_rayClass_self_eq G.plus hf_mem hf1, map_neg, map_sum]
    congr 1
    rw [← Equiv.sum_comp starIso.toEquiv.symm]
    simp_rw [map_smul, starIso.chowEquiv_rayClass, Equiv.apply_symm_apply]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [bergmanAlpha_eq_at (M ↾ (G.plus.val : Set α))
        (by rw [restrict_ground_eq]; exact heG), bergmanAlphaAt_val, map_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have hHval : (starIso.toEquiv.symm (Sum.inl H)).1.val = H.val := rfl
      have hj₀H : j₀ ∉ H.val := fun h ↦ hj₀G (by
        have hs : (H.val : Set α) ⊆ (G.plus.val : Set α) := by
          simpa [restrict_ground_eq] using H.subset_ground
        exact hs h)
      have hcH : (∑ i ∈ (starIso.toEquiv.symm (Sum.inl H)).1.val, c i) =
          if e ∈ H.val then (1 : ℝ) else 0 := by
        rw [hHval]; simp [c, hj₀H]
      rw [hcH]
      by_cases heH : e ∈ H.val
      · simp only [heH, ↓reduceIte, one_smul]
        exact (SimplicialFan.prodInlHom_rayClass L' R H).symm
      · simp [heH]
    · simp only [β_R, map_sum, map_smul, SimplicialFan.prodInrHom_rayClass]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hKval : (starIso.toEquiv.symm (Sum.inr K)).1.val = G.plus.val ∪ K.val := rfl
      have hdj : Disjoint G.plus.val K.val :=
        Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
      have hcK : (∑ i ∈ (starIso.toEquiv.symm (Sum.inr K)).1.val, c i) =
          if j₀ ∉ K.val then (1 : ℝ) else 0 := by
        rw [hKval, Finset.sum_union hdj, hf1]
        have heK : e ∉ K.val := Finset.disjoint_left.mp hdj heG
        by_cases hjK : j₀ ∈ K.val <;> simp [c, heK, hjK]
      rw [hcK]
  -- Key linear identity on `(bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim`.
  have hdim_eq : 1 + (bhmpwBaseFan M G).dim = (L'.prod R).dim := by
    have hcol := G.isColoop_restrict
    have hr := coloop_delete_rank (M ↾ (G.plus.val : Set α)) hcol
    rw [G.restrict_delete_eq] at hr
    have hpos : 1 ≤ (M ↾ (G.ray.val : Set α)).rank := by
      rw [restrict_rank_eq]; exact G.ray.rk_pos
    change 1 + (L.prod R).dim = (L'.prod R).dim
    simp only [L, L', R, SimplicialFan.prod_dim, bergmanFan_dim]; omega
  let prodF := SimplicialFan.prodMap colPull (AlgHom.id ℝ R.ChowRing)
  have hprodF_mem : ∀ {k z}, z ∈ (bhmpwBaseFan M G).piece k → prodF z ∈ (L'.prod R).piece k :=
    fun hz ↦ SimplicialFan.prodMap_mem_piece hcolPull_mem (fun hb ↦ hb) hz
  let lhsLin : (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (L'.prod R).balancedDeg (hL'.prod hR)
        ⟨-(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
            SimplicialFan.prodInrHom L' R β_R) * prodF z.1,
          hdim_eq ▸ SetLike.GradedMul.mul_mem
            (Submodule.neg_mem _ (Submodule.add_mem _
              (SimplicialFan.prodInlHom_mem_piece L' R (bergmanAlpha _).2)
              (SimplicialFan.prodInrHom_mem_piece L' R hβ_mem)))
            (hprodF_mem z.2)⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change _ * prodF (z₁.1 + z₂.1) = _ + _; rw [map_add, mul_add]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply]
        refine (congrArg ((L'.prod R).balancedDeg (hL'.prod hR)) ?_).trans
          (map_smul ((L'.prod R).balancedDeg (hL'.prod hR)) r _)
        apply Subtype.ext
        change _ * prodF (r • z.1) = r • (_ * prodF z.1); rw [map_smul, mul_smul_comm] }
  have hlhs_eq : lhsLin = -((bhmpwBaseFan M G).balancedDeg (hL.prod hR)) := by
    refine (bhmpwBaseFan M G).linearMap_piece_dim_eq_of_coneMonomial fun σ hσ hcard ↦ ?_
    rw [LinearMap.neg_apply, (bhmpwBaseFan M G).balancedDeg_coneMonomial (hL.prod hR) hσ hcard]
    have hσ' := (SimplicialFan.mem_prod_cones_iff L R).mp hσ
    have hLle := L.card_le_dim hσ'.1
    have hRle := R.card_le_dim hσ'.2
    have hsumc : (SimplicialFan.leftPart σ).card + (SimplicialFan.rightPart σ).card = σ.card := by
      have hu := SimplicialFan.union_map_leftPart_rightPart σ
      have hd := SimplicialFan.disjoint_map_inl_inr (SimplicialFan.leftPart σ)
        (SimplicialFan.rightPart σ)
      calc (SimplicialFan.leftPart σ).card + (SimplicialFan.rightPart σ).card
          = ((SimplicialFan.leftPart σ).map SimplicialFan.inlEmb).card +
            ((SimplicialFan.rightPart σ).map SimplicialFan.inrEmb).card := by simp
        _ = ((SimplicialFan.leftPart σ).map SimplicialFan.inlEmb ∪
              (SimplicialFan.rightPart σ).map SimplicialFan.inrEmb).card :=
            (Finset.card_union_of_disjoint hd).symm
        _ = σ.card := by rw [hu]
    have hLcard : (SimplicialFan.leftPart σ).card = L.dim := by
      change σ.card = (L.prod R).dim at hcard
      rw [SimplicialFan.prod_dim] at hcard; omega
    have hRcard : (SimplicialFan.rightPart σ).card = R.dim := by
      change σ.card = (L.prod R).dim at hcard
      rw [SimplicialFan.prod_dim] at hcard; omega
    let aL : L.piece L.dim :=
      ⟨L.coneMonomial (SimplicialFan.leftPart σ), hLcard ▸ L.coneMonomial_mem_piece _⟩
    let bR : R.piece R.dim :=
      ⟨R.coneMonomial (SimplicialFan.rightPart σ), hRcard ▸ R.coneMonomial_mem_piece _⟩
    have hcm : (bhmpwBaseFan M G).coneMonomial σ =
        SimplicialFan.prodInlHom L R aL.1 * SimplicialFan.prodInrHom L R bR.1 := by
      change (L.prod R).coneMonomial σ =
        SimplicialFan.prodInlHom L R (L.coneMonomial (SimplicialFan.leftPart σ)) *
        SimplicialFan.prodInrHom L R (R.coneMonomial (SimplicialFan.rightPart σ))
      rw [SimplicialFan.prodInlHom_coneMonomial, SimplicialFan.prodInrHom_coneMonomial,
        ← SimplicialFan.coneMonomial_union _ (SimplicialFan.disjoint_map_inl_inr _ _),
        SimplicialFan.union_map_leftPart_rightPart]
    have hpf : prodF ((bhmpwBaseFan M G).coneMonomial σ) =
        SimplicialFan.prodInlHom L' R (colPull aL.1) * SimplicialFan.prodInrHom L' R bR.1 := by
      rw [hcm, map_mul]
      have h1 : prodF (SimplicialFan.prodInlHom L R aL.1) =
          SimplicialFan.prodInlHom L' R (colPull aL.1) := by
        change SimplicialFan.prodMap colPull (AlgHom.id ℝ R.ChowRing)
          (SimplicialFan.prodInlHom L R aL.1) = _
        have hcomp : (SimplicialFan.prodMap colPull (AlgHom.id ℝ R.ChowRing)).comp
            (SimplicialFan.prodInlHom L R) =
            (SimplicialFan.prodInlHom L' R).comp colPull := by
          apply L.chowRing_algHom_ext; intro v
          simp [SimplicialFan.prodInlHom_rayClass, SimplicialFan.prodMap_rayClass_inl]
        exact AlgHom.congr_fun hcomp aL.1
      have h2 : prodF (SimplicialFan.prodInrHom L R bR.1) =
          SimplicialFan.prodInrHom L' R bR.1 := by
        have hcomp : (SimplicialFan.prodMap colPull (AlgHom.id ℝ R.ChowRing)).comp
            (SimplicialFan.prodInrHom L R) = SimplicialFan.prodInrHom L' R := by
          apply R.chowRing_algHom_ext; intro v
          simp [SimplicialFan.prodInrHom_rayClass, SimplicialFan.prodMap_rayClass_inr]
        exact AlgHom.congr_fun hcomp bR.1
      rw [h1, h2]
    have hβ_kill : β_R * bR.1 = 0 := by
      have hmR := SetLike.GradedMul.mul_mem hβ_mem bR.2
      have hbot := R.piece_eq_bot_of_gt (k := 1 + R.dim) (by omega)
      rw [hbot] at hmR; exact hmR
    have hdimL' : 1 + L.dim = L'.dim := by
      have hcol := G.isColoop_restrict
      have hr := coloop_delete_rank (M ↾ (G.plus.val : Set α)) hcol
      rw [G.restrict_delete_eq] at hr
      have hpos : 1 ≤ (M ↾ (G.ray.val : Set α)).rank := by
        rw [restrict_rank_eq]; exact G.ray.rk_pos
      simp only [L, L', bergmanFan_dim]; omega
    let xL' : L'.piece L'.dim :=
      ⟨(bergmanAlpha (M ↾ (G.plus.val : Set α))).1 * colPull aL.1,
        hdimL' ▸ SetLike.GradedMul.mul_mem (bergmanAlpha _).2 (hcolPull_mem aL.2)⟩
    have hprod_eq : -(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
        SimplicialFan.prodInrHom L' R β_R) * prodF ((bhmpwBaseFan M G).coneMonomial σ) =
        -(SimplicialFan.prodInlHom L' R xL'.1 * SimplicialFan.prodInrHom L' R bR.1) := by
      rw [hpf]
      have hvan : SimplicialFan.prodInrHom L' R β_R *
          (SimplicialFan.prodInlHom L' R (colPull aL.1) *
            SimplicialFan.prodInrHom L' R bR.1) = 0 := by
        calc SimplicialFan.prodInrHom L' R β_R *
              (SimplicialFan.prodInlHom L' R (colPull aL.1) * SimplicialFan.prodInrHom L' R bR.1)
            = SimplicialFan.prodInlHom L' R (colPull aL.1) *
              SimplicialFan.prodInrHom L' R (β_R * bR.1) := by rw [map_mul]; ring
          _ = 0 := by rw [hβ_kill, map_zero, mul_zero]
      calc -(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
              SimplicialFan.prodInrHom L' R β_R) *
            (SimplicialFan.prodInlHom L' R (colPull aL.1) * SimplicialFan.prodInrHom L' R bR.1)
          = -(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 *
              (SimplicialFan.prodInlHom L' R (colPull aL.1) * SimplicialFan.prodInrHom L' R bR.1) +
              SimplicialFan.prodInrHom L' R β_R *
              (SimplicialFan.prodInlHom L' R (colPull aL.1) *
                SimplicialFan.prodInrHom L' R bR.1)) := by
            ring
        _ = -(SimplicialFan.prodInlHom L' R xL'.1 * SimplicialFan.prodInrHom L' R bR.1) := by
            rw [hvan, add_zero, ← mul_assoc, ← map_mul]
    have hsub : (⟨-(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
          SimplicialFan.prodInrHom L' R β_R) * prodF ((bhmpwBaseFan M G).coneMonomial σ),
          hdim_eq ▸ SetLike.GradedMul.mul_mem
            (Submodule.neg_mem _ (Submodule.add_mem _
              (SimplicialFan.prodInlHom_mem_piece L' R (bergmanAlpha _).2)
              (SimplicialFan.prodInrHom_mem_piece L' R hβ_mem)))
            (hprodF_mem (hcard ▸ (bhmpwBaseFan M G).coneMonomial_mem_piece σ))⟩ :
        (L'.prod R).piece (L'.prod R).dim) =
        -⟨SimplicialFan.prodInlHom L' R xL'.1 * SimplicialFan.prodInrHom L' R bR.1,
          SetLike.GradedMul.mul_mem (SimplicialFan.prodInlHom_mem_piece L' R xL'.2)
            (SimplicialFan.prodInrHom_mem_piece L' R bR.2)⟩ := by
      apply Subtype.ext; exact hprod_eq
    change (L'.prod R).balancedDeg (hL'.prod hR) _ = -1
    rw [hsub, map_neg, SimplicialFan.balancedDeg_prod_mul hL' hR xL' bR]
    have hdegL' : L'.balancedDeg hL' xL' = 1 := by
      let aDel : (bergmanFan ((M ↾ (G.plus.val : Set α)) ＼ {e})).piece
          (bergmanFan ((M ↾ (G.plus.val : Set α)) ＼ {e})).dim :=
        ⟨eqIso.symm.chowEquiv aL.1, eqIso.symm.dim_eq ▸ eqIso.symm.chowEquiv_mem_piece aL.2⟩
      have hxEq : xL' = ⟨(bergmanAlpha (M ↾ (G.plus.val : Set α))).1 *
          coloopPull (M ↾ (G.plus.val : Set α)) G.isColoop_restrict aDel.1, by
          have hdim : 1 + (bergmanFan ((M ↾ (G.plus.val : Set α)) ＼ {e})).dim = L'.dim := by
            have := coloop_delete_rank (M ↾ (G.plus.val : Set α)) G.isColoop_restrict
            have := G.restrict_plus_rank_ge_two
            simp only [L', bergmanFan_dim]; omega
          exact hdim ▸ SetLike.GradedMul.mul_mem (bergmanAlpha _).2
            (coloopPull_mem_piece _ G.isColoop_restrict aDel.2)⟩ := by
        apply Subtype.ext; rfl
      rw [hxEq, balancedDeg_bergmanAlpha_mul_coloopPull (M ↾ (G.plus.val : Set α))
        G.isColoop_restrict G.restrict_plus_rank_ge_two aDel,
        SimplicialFan.balancedDeg_fanIso eqIso.symm hL
          (isBalanced_bergmanFan ((M ↾ (G.plus.val : Set α)) ＼ {e})) aL,
        L.balancedDeg_coneMonomial hL hσ'.1 hLcard]
    have hdegR : R.balancedDeg hR bR = 1 := R.balancedDeg_coneMonomial hR hσ'.2 hRcard
    rw [hdegL', hdegR, mul_one]
  -- Reduce `(y₁, y₂)` to cone monomials by double `Submodule.span_induction`.
  have hmd : (m₁ + 1) + (m₂ + 1) = (bergmanFan M).dim := by
    have := bhmpwBaseFan_dim M G hr3; omega
  suffices hgen : ∀ x (hx : x ∈ (bhmpwBaseFan M G).piece m₁),
      ∀ y (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M G x * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G hy)⟩ =
      -(bhmpwBaseFan M G).balancedDeg (hL.prod hR)
        ⟨x * y, hm ▸ SetLike.GradedMul.mul_mem hx hy⟩ from hgen y₁ hy₁ y₂ hy₂
  intro x hx
  let sG1 : Set (bhmpwBaseFan M G).ChowRing :=
    {z | ∃ σ ∈ (bhmpwBaseFan M G).cones, σ.card = m₁ ∧ z = (bhmpwBaseFan M G).coneMonomial σ}
  have hx' : x ∈ Submodule.span ℝ sG1 := by
    rwa [← (bhmpwBaseFan M G).piece_eq_span_coneMonomial]
  refine Submodule.span_induction (s := sG1)
    (p := fun x _ ↦ ∀ (hx : x ∈ (bhmpwBaseFan M G).piece m₁) y
      (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M G x * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G hy)⟩ =
      -(bhmpwBaseFan M G).balancedDeg (hL.prod hR)
        ⟨x * y, hm ▸ SetLike.GradedMul.mul_mem hx hy⟩)
    (fun _ ⟨σ₁, _, hcard₁, hEq₁⟩ hx y hy ↦ ?_)
    (fun _ y hy ↦ by
      have h1 : (⟨bhmpwPsi M G 0 * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G (Submodule.zero_mem _))
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) = 0 := by
        apply Subtype.ext; simp
      have h2 : (⟨(0 : (bhmpwBaseFan M G).ChowRing) * y,
          hm ▸ SetLike.GradedMul.mul_mem (Submodule.zero_mem _) hy⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) = 0 := by
        apply Subtype.ext; simp
      rw [h1, h2, map_zero, map_zero, neg_zero])
    (fun a b ha_s hb_s ha hb hab y hy ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₁ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have hb_m : b ∈ (bhmpwBaseFan M G).piece m₁ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have h1 : (⟨bhmpwPsi M G (a + b) * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hab)
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          ⟨bhmpwPsi M G a * bhmpwPsi M G y,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G ha_m)
              (bhmpwPsi_mem_piece M G hy)⟩ +
          ⟨bhmpwPsi M G b * bhmpwPsi M G y,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hb_m)
              (bhmpwPsi_mem_piece M G hy)⟩ := by
        apply Subtype.ext; change bhmpwPsi M G (a + b) * _ = _ + _; rw [map_add, add_mul]
      have h2 : (⟨(a + b) * y, hm ▸ SetLike.GradedMul.mul_mem hab hy⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) =
          ⟨a * y, hm ▸ SetLike.GradedMul.mul_mem ha_m hy⟩ +
          ⟨b * y, hm ▸ SetLike.GradedMul.mul_mem hb_m hy⟩ := by
        apply Subtype.ext; exact add_mul a b y
      rw [h1, h2, map_add, map_add, ha ha_m y hy, hb hb_m y hy, neg_add])
    (fun r a ha_s ha hra y hy ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₁ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have h1 : (⟨bhmpwPsi M G (r • a) * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hra)
            (bhmpwPsi_mem_piece M G hy)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          r • ⟨bhmpwPsi M G a * bhmpwPsi M G y,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G ha_m)
              (bhmpwPsi_mem_piece M G hy)⟩ := by
        apply Subtype.ext; change bhmpwPsi M G (r • a) * _ = r • _; rw [map_smul, smul_mul_assoc]
      have h2 : (⟨(r • a) * y, hm ▸ SetLike.GradedMul.mul_mem hra hy⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) =
          r • ⟨a * y, hm ▸ SetLike.GradedMul.mul_mem ha_m hy⟩ := by
        apply Subtype.ext; exact smul_mul_assoc r a y
      rw [h1, h2, map_smul, map_smul, ha ha_m y hy, smul_neg]) hx' hx
  subst hEq₁
  let sG2 : Set (bhmpwBaseFan M G).ChowRing :=
    {z | ∃ σ ∈ (bhmpwBaseFan M G).cones, σ.card = m₂ ∧ z = (bhmpwBaseFan M G).coneMonomial σ}
  have hy' : y ∈ Submodule.span ℝ sG2 := by
    rwa [← (bhmpwBaseFan M G).piece_eq_span_coneMonomial]
  refine Submodule.span_induction (s := sG2)
    (p := fun y _ ↦ ∀ (hy : y ∈ (bhmpwBaseFan M G).piece m₂),
      (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₁) * bhmpwPsi M G y,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G hy)⟩ =
      -(bhmpwBaseFan M G).balancedDeg (hL.prod hR)
        ⟨(bhmpwBaseFan M G).coneMonomial σ₁ * y, hm ▸ SetLike.GradedMul.mul_mem hx hy⟩)
    (fun _ ⟨σ₂, _, hcard₂, hEq₂⟩ hy ↦ ?_)
    (fun _ ↦ by
      have h1 : (⟨bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₁) * bhmpwPsi M G 0,
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G (Submodule.zero_mem _))⟩ :
          (bergmanFan M).piece (bergmanFan M).dim) = 0 := by apply Subtype.ext; simp
      have h2 : (⟨(bhmpwBaseFan M G).coneMonomial σ₁ * 0,
          hm ▸ SetLike.GradedMul.mul_mem hx (Submodule.zero_mem _)⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) = 0 := by apply Subtype.ext; simp
      rw [h1, h2, map_zero, map_zero, neg_zero])
    (fun a b ha_s hb_s ha hb hab ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have hb_m : b ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have h1 : (⟨bhmpwPsi M G _ * bhmpwPsi M G (a + b),
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G hab)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          ⟨bhmpwPsi M G _ * bhmpwPsi M G a,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
              (bhmpwPsi_mem_piece M G ha_m)⟩ +
          ⟨bhmpwPsi M G _ * bhmpwPsi M G b,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
              (bhmpwPsi_mem_piece M G hb_m)⟩ := by
        apply Subtype.ext; change _ * bhmpwPsi M G (a + b) = _ + _; rw [map_add, mul_add]
      have h2 : (⟨_ * (a + b), hm ▸ SetLike.GradedMul.mul_mem hx hab⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) =
          ⟨_ * a, hm ▸ SetLike.GradedMul.mul_mem hx ha_m⟩ +
          ⟨_ * b, hm ▸ SetLike.GradedMul.mul_mem hx hb_m⟩ := by
        apply Subtype.ext; exact mul_add _ a b
      rw [h1, h2, map_add, map_add, ha ha_m, hb hb_m, neg_add])
    (fun r a ha_s ha hra ↦ by
      have ha_m : a ∈ (bhmpwBaseFan M G).piece m₂ := by
        rwa [(bhmpwBaseFan M G).piece_eq_span_coneMonomial]
      have h1 : (⟨bhmpwPsi M G _ * bhmpwPsi M G (r • a),
          hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
            (bhmpwPsi_mem_piece M G hra)⟩ : (bergmanFan M).piece (bergmanFan M).dim) =
          r • ⟨bhmpwPsi M G _ * bhmpwPsi M G a,
            hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
              (bhmpwPsi_mem_piece M G ha_m)⟩ := by
        apply Subtype.ext; change _ * bhmpwPsi M G (r • a) = r • _; rw [map_smul, mul_smul_comm]
      have h2 : (⟨_ * (r • a), hm ▸ SetLike.GradedMul.mul_mem hx hra⟩ :
          (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim) =
          r • ⟨_ * a, hm ▸ SetLike.GradedMul.mul_mem hx ha_m⟩ := by
        apply Subtype.ext; exact mul_smul_comm r _ a
      rw [h1, h2, map_smul, map_smul, ha ha_m, smul_neg]) hy' hy
  subst hEq₂
  let p₁ := ∏ v ∈ σ₁, MvPolynomial.X (R := ℝ) v
  let p₂ := ∏ v ∈ σ₂, MvPolynomial.X (R := ℝ) v
  let rem := (bergmanFan M).rayClass G.plus * bhmpwPhi M G (p₁ * p₂)
  have hrem_mem : rem ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) := by
    have h1 : bhmpwPhi M G p₁ ∈ (bergmanFan M).piece m₁ :=
      hcard₁ ▸ bhmpwPhi_monomial_mem_piece M G σ₁
    have h2 : bhmpwPhi M G p₂ ∈ (bergmanFan M).piece m₂ :=
      hcard₂ ▸ bhmpwPhi_monomial_mem_piece M G σ₂
    have hm' : 1 + (m₁ + m₂) = (bergmanFan M).dim - 1 := by
      have := bhmpwBaseFan_dim M G hr3; omega
    have hmul := SetLike.GradedMul.mul_mem ((bergmanFan M).rayClass_mem_one G.plus)
      (SetLike.GradedMul.mul_mem h1 h2)
    rw [← map_mul (bhmpwPhi M G) p₁ p₂] at hmul
    exact hm' ▸ hmul
  have hrew : (⟨bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₁) *
      bhmpwPsi M G ((bhmpwBaseFan M G).coneMonomial σ₂),
      hmd ▸ SetLike.GradedMul.mul_mem (bhmpwPsi_mem_piece M G hx)
        (bhmpwPsi_mem_piece M G hy)⟩ :
      (bergmanFan M).piece (bergmanFan M).dim) =
      ⟨(bergmanFan M).rayClass G.plus * rem, by
        have hpos : 1 ≤ (bergmanFan M).dim := by rw [bergmanFan_dim]; omega
        have hmul := SetLike.GradedMul.mul_mem ((bergmanFan M).rayClass_mem_one G.plus) hrem_mem
        rwa [Nat.add_sub_of_le hpos] at hmul⟩ := by
    apply Subtype.ext
    change bhmpwPsi M G _ * bhmpwPsi M G _ = (bergmanFan M).rayClass G.plus * rem
    rw [bhmpwBaseFan_coneMonomial_eq_mk, bhmpwBaseFan_coneMonomial_eq_mk,
      bhmpwPsi_quot, bhmpwPsi_quot]
    change (bergmanFan M).rayClass G.plus * bhmpwPhi M G p₁ *
        ((bergmanFan M).rayClass G.plus * bhmpwPhi M G p₂) =
        (bergmanFan M).rayClass G.plus *
          ((bergmanFan M).rayClass G.plus * bhmpwPhi M G (p₁ * p₂))
    rw [map_mul]; ring
  rw [hrew, (bergmanFan M).balancedDeg_rayClass_mul (isBalanced_bergmanFan M) G.plus
    ⟨rem, hrem_mem⟩,
    ← SimplicialFan.balancedDeg_fanIso starIso ((isBalanced_bergmanFan M).star G.plus)
      (hL'.prod hR)]
  let z : (bhmpwBaseFan M G).piece (bhmpwBaseFan M G).dim :=
    ⟨(bhmpwBaseFan M G).coneMonomial σ₁ * (bhmpwBaseFan M G).coneMonomial σ₂,
      hm ▸ SetLike.GradedMul.mul_mem (hcard₁ ▸ (bhmpwBaseFan M G).coneMonomial_mem_piece σ₁)
        (hcard₂ ▸ (bhmpwBaseFan M G).coneMonomial_mem_piece σ₂)⟩
  have hstar_prod : starIso.chowEquiv ((bergmanFan M).starPull G.plus rem) =
      -(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
        SimplicialFan.prodInrHom L' R β_R) * prodF z.1 := by
    change starIso.chowEquiv ((bergmanFan M).starPull G.plus
      ((bergmanFan M).rayClass G.plus * bhmpwPhi M G (p₁ * p₂))) = _
    rw [map_mul, map_mul, hself_eq, starPull_bhmpwPhi M G (p₁ * p₂)]
    congr 1
    have hiota : starIso.chowEquiv (bhmpwIota M G (Ideal.Quotient.mk _ (p₁ * p₂))) =
        prodF (Ideal.Quotient.mk _ (p₁ * p₂)) := by
      change starIso.chowEquiv (starIso.chowEquiv.symm (prodF _)) = _
      exact starIso.chowEquiv.apply_symm_apply _
    rw [hiota]
    congr 1
    rw [map_mul, ← bhmpwBaseFan_coneMonomial_eq_mk, ← bhmpwBaseFan_coneMonomial_eq_mk]
  have hsub : (⟨starIso.chowEquiv ((bergmanFan M).starPull G.plus rem),
      starIso.dim_eq ▸ starIso.chowEquiv_mem_piece
        ((bergmanFan M).starPull_mem_piece G.plus hrem_mem)⟩ :
      (L'.prod R).piece (L'.prod R).dim) =
      ⟨-(SimplicialFan.prodInlHom L' R (bergmanAlpha (M ↾ (G.plus.val : Set α))).1 +
          SimplicialFan.prodInrHom L' R β_R) * prodF z.1,
        hdim_eq ▸ SetLike.GradedMul.mul_mem
          (Submodule.neg_mem _ (Submodule.add_mem _
            (SimplicialFan.prodInlHom_mem_piece L' R (bergmanAlpha _).2)
            (SimplicialFan.prodInrHom_mem_piece L' R hβ_mem)))
          (hprodF_mem z.2)⟩ := Subtype.ext hstar_prod
  rw [hsub]
  exact LinearMap.congr_fun hlhs_eq z


end BhmpwOrthoProof

end Matroid
