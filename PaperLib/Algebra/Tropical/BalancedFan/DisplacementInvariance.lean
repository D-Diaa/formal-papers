module

public import PaperLib.Algebra.Tropical.BalancedFan.UniformBergman
public import PaperLib.Algebra.Tropical.BalancedFan.WallCrossing

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Displacement Invariance of Tropical Intersection Degree and Canonical Fan Degree

This module establishes the existence of generic transversal shifts
(`WeightedConeComplex.exists_isTransversalShift`), proves displacement invariance of the
transversal intersection degree across wall crossings for complementary-dimensional balanced
rational polyhedral fans (`WeightedConeComplex.transversalInterDeg_eq_of_isTransversalShift`),
defines the canonical shift-independent intersection degree (`WeightedConeComplex.interDeg`) and
tropical degree (`WeightedConeComplex.tropicalDegree`) via intersection with the uniform Bergman
fan `WeightedConeComplex.standardTropicalLinearSpace`, and computes $2$D degree witnesses on
`WeightedConeComplex.standardTropLineFan2D`.

## Main declarations

- `WeightedConeComplex.exists_isTransversalShift`,
  `WeightedConeComplex.isTransversalShift_neg_iff`, `WeightedConeComplex.transversalInterDeg_neg`
- `WeightedConeComplex.transversalInterDeg_eq_of_isTransversalShift`
- `WeightedConeComplex.interDeg`, `WeightedConeComplex.interDeg_def`,
  `WeightedConeComplex.interDeg_eq_transversalInterDeg`, `WeightedConeComplex.interDeg_comm`
- `WeightedConeComplex.tropicalDegree`, `WeightedConeComplex.tropicalDegree_def`,
  `WeightedConeComplex.exists_isTransversalShift_standardTropicalLinearSpace`,
  `WeightedConeComplex.tropicalDegree_eq_transversalInterDeg`
- `WeightedConeComplex.interDeg_standardTropLineFan2D_self`,
  `WeightedConeComplex.tropicalDegree_standardTropLineFan2D`
-/

public section

namespace WeightedConeComplex

open Set Filter Topology
open scoped Pointwise

section GenericShiftAndSymmetry

variable {n : ℕ}

private noncomputable def finsetInfPos {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ := by
  classical exact if hne : S.Nonempty then S.inf' hne f else 1

private lemma finsetInfPos_pos {α : Type*} {S : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ S, 0 < f x) : 0 < finsetInfPos S f := by
  classical dsimp only [finsetInfPos]
  split_ifs with hne
  · exact (Finset.lt_inf'_iff hne).mpr hf
  · exact zero_lt_one

private lemma finsetInfPos_le {α : Type*} {S : Finset α} {f : α → ℝ} {x : α} (hx : x ∈ S) :
    finsetInfPos S f ≤ f x := by
  classical dsimp only [finsetInfPos]
  split_ifs with hne
  · exact Finset.inf'_le f hx
  · exact absurd ⟨x, hx⟩ hne

private lemma mem_ball_iff_Ioo {t₀ δ t : ℝ} : t ∈ Metric.ball t₀ δ ↔ t₀ - δ < t ∧ t < t₀ + δ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma mem_shifted_cone_iff {v p : Fin n → ℝ} {σ : PointedCone ℝ (Fin n → ℝ)} :
    p ∈ (fun x ↦ v + x) '' (σ : Set (Fin n → ℝ)) ↔ p - v ∈ σ :=
  ⟨fun ⟨_, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_left],
    fun hp ↦ ⟨p - v, hp, add_sub_cancel v p⟩⟩

private lemma stableConePair_of_notMem_wall {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v : Fin n → ℝ}
    (hv : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n → v ∉ τ₁.coneSpan ⊔ τ₂.coneSpan)
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones)
    {p : Fin n → ℝ} (hp₁ : p - v ∈ σ₁) (hp₂ : p ∈ σ₂) :
    p - v ∈ intrinsicInterior ℝ (σ₁ : Set (Fin n → ℝ)) ∧
      p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) ∧
      PaperLib.PointedCone.IsStableConePair σ₁ σ₂ := by
  obtain ⟨τ₁, ⟨hτ₁_f, hpτ₁⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF₁.isRationalCone h₁).fg hp₁
  obtain ⟨τ₂, ⟨hτ₂_f, hpτ₂⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF₂.isRationalCone h₂).fg hp₂
  have hnot_lt : ¬ Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n := fun hlt ↦
    hv τ₁ (mem_faceClosure_iff.mpr ⟨σ₁, h₁, hτ₁_f⟩) τ₂ (mem_faceClosure_iff.mpr ⟨σ₂, h₂, hτ₂_f⟩)
      hlt ((show v = p - (p - v) by abel) ▸ Submodule.sub_mem _
        (Submodule.mem_sup_right (τ₂.subset_coneSpan (intrinsicInterior_subset hpτ₂)))
        (Submodule.mem_sup_left (τ₁.subset_coneSpan (intrinsicInterior_subset hpτ₁))))
  have hle_n : Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) ≤ n :=
    (Submodule.finrank_le _).trans (by simp)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq τ₁.coneSpan τ₂.coneSpan
  rw [show Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) = n by omega,
    ← PointedCone.coneDim_def, ← PointedCone.coneDim_def] at hgr
  have hτ₁_le : τ₁.coneDim ≤ σ₁.coneDim :=
    Submodule.finrank_mono (PointedCone.coneSpan_mono hτ₁_f.le)
  have hτ₂_le : τ₂.coneDim ≤ σ₂.coneDim :=
    Submodule.finrank_mono (PointedCone.coneSpan_mono hτ₂_f.le)
  have := hF₁.isPureComplex σ₁ h₁; have := hF₂.isPureComplex σ₂ h₂
  have hτ₁_eq := PointedCone.eq_of_isFaceOf_of_coneDim_eq hτ₁_f (by omega)
  have hτ₂_eq := PointedCone.eq_of_isFaceOf_of_coneDim_eq hτ₂_f (by omega)
  exact ⟨hτ₁_eq ▸ hpτ₁, hτ₂_eq ▸ hpτ₂, PointedCone.isStableConePair_of_coneSpan_inf_eq_bot
    (by rw [← hτ₁_eq, ← hτ₂_eq]; exact Submodule.finrank_eq_zero.mp (by omega)) (by omega)⟩

private lemma isTransversalShift_of_notMem_wall {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v : Fin n → ℝ}
    (hv : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n → v ∉ τ₁.coneSpan ⊔ τ₂.coneSpan) :
    F₁.IsTransversalShift F₂ v :=
  isTransversalShift_of_forall_mem_intrinsicInterior hF₁.isPolyhedralQuasifan
    hF₂.isPolyhedralQuasifan hF₁.isPureComplex hF₂.isPureComplex hdim
    fun _ h₁ _ h₂ _ hp₁ hp₂ ↦ stableConePair_of_notMem_wall hF₁ hF₂ hdim hv h₁ h₂ hp₁ hp₂

/-- **Existence of generic transversal shifts**: any two complementary-dimensional balanced
rational polyhedral fans in $\mathbb{R}^n$ admit a transversal shift $v \in \mathbb{R}^n$. -/
theorem exists_isTransversalShift {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) :
    ∃ v : Fin n → ℝ, F₁.IsTransversalShift F₂ v := by
  classical
  let WallH : Finset (Submodule ℝ (Fin n → ℝ)) :=
    ((hF₁.isPolyhedralQuasifan.1.toFinset ×ˢ hF₂.isPolyhedralQuasifan.1.toFinset).image
      fun p ↦ p.1.coneSpan ⊔ p.2.coneSpan).filter fun H ↦ Module.finrank ℝ H < n
  obtain ⟨v, hv⟩ := exists_notMem_finset_submodule WallH fun _ hH ↦ (Finset.mem_filter.mp hH).2
  exact ⟨v, isTransversalShift_of_notMem_wall hF₁ hF₂ hdim fun τ₁ h₁ τ₂ h₂ hlt ↦
    hv _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(τ₁, τ₂), Finset.mem_product.mpr
      ⟨hF₁.isPolyhedralQuasifan.1.mem_toFinset.mpr h₁,
        hF₂.isPolyhedralQuasifan.1.mem_toFinset.mpr h₂⟩, rfl⟩, hlt⟩)⟩

private lemma shiftedSupport_inter_neg_eq (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) :
    F₂.shiftedSupport (-v) ∩ F₁.support =
      (fun p ↦ p - v) '' (F₁.shiftedSupport v ∩ F₂.support) := by
  ext q; simp only [Set.mem_inter_iff, mem_shiftedSupport_iff, sub_neg_eq_add, Set.mem_image]
  exact ⟨fun ⟨hq₂, hq₁⟩ ↦ ⟨q + v, ⟨by simpa using hq₁, hq₂⟩, add_sub_cancel_right q v⟩,
    fun ⟨p, ⟨hp₁, hp₂⟩, hpq⟩ ↦ ⟨by rwa [← hpq, sub_add_cancel], by rwa [← hpq]⟩⟩

private lemma pair_mem_neg_iff {F₁ F₂ : WeightedConeComplex n} {v q : Fin n → ℝ}
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} :
    (σ₂ ∈ F₂.cones ∧ σ₁ ∈ F₁.cones ∧
      q ∈ (fun x ↦ -v + x) '' (σ₂ : Set (Fin n → ℝ)) ∧ q ∈ σ₁) ↔
    (σ₁ ∈ F₁.cones ∧ σ₂ ∈ F₂.cones ∧
      q + v ∈ (fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∧ q + v ∈ σ₂) := by
  simp only [mem_shifted_cone_iff, sub_neg_eq_add, add_sub_cancel_right]; tauto

private lemma existsUnique_pair_neg_iff (F₁ F₂ : WeightedConeComplex n) (v q : Fin n → ℝ) :
    (∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      pair.1 ∈ F₂.cones ∧ pair.2 ∈ F₁.cones ∧
        q ∈ (fun x ↦ -v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ q ∈ pair.2) ↔
    (∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      pair.1 ∈ F₁.cones ∧ pair.2 ∈ F₂.cones ∧
        q + v ∈ (fun x ↦ v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ q + v ∈ pair.2) :=
  ⟨fun ⟨⟨σ₂, σ₁⟩, hq, hu⟩ ↦ ⟨(σ₁, σ₂), pair_mem_neg_iff.mp hq, fun ⟨τ₁, τ₂⟩ hp ↦
      have e := hu (y := (τ₂, τ₁)) (pair_mem_neg_iff.mpr hp)
      Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩,
   fun ⟨⟨σ₁, σ₂⟩, hp, hu⟩ ↦ ⟨(σ₂, σ₁), pair_mem_neg_iff.mpr hp, fun ⟨τ₂, τ₁⟩ hq ↦
      have e := hu (y := (τ₁, τ₂)) (pair_mem_neg_iff.mp hq)
      Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩⟩

/-- Negating the shift vector swaps the roles of `F₁` and `F₂` in `IsTransversalShift`. -/
theorem isTransversalShift_neg_iff {F₁ F₂ : WeightedConeComplex n} {v : Fin n → ℝ} :
    F₂.IsTransversalShift F₁ (-v) ↔ F₁.IsTransversalShift F₂ v := by
  have hsymm : ∀ (A B : WeightedConeComplex n) (w : Fin n → ℝ),
      A.IsTransversalShift B w → B.IsTransversalShift A (-w) := fun A B w h ↦ by
    have hset := shiftedSupport_inter_neg_eq A B w; rw [isTransversalShift_iff]
    refine ⟨hset ▸ h.finite_inter.image _, fun q hq ↦ ?_⟩
    rcases hset ▸ hq with ⟨p, hp, rfl⟩
    exact (existsUnique_pair_neg_iff A B w (p - w)).mpr
      (h.existsUnique_pair (by simpa [sub_add_cancel] using hp))
  exact ⟨fun h ↦ by simpa using hsymm F₂ F₁ (-v) h, hsymm F₁ F₂ v⟩

/-- Negating the shift vector preserves `transversalInterDeg` under fan swap. -/
theorem transversalInterDeg_neg (F₁ F₂ : WeightedConeComplex n) (v : Fin n → ℝ) :
    F₂.transversalInterDeg F₁ (-v) = F₁.transversalInterDeg F₂ v := by
  classical
  have hset := shiftedSupport_inter_neg_eq F₁ F₂ v
  by_cases hfin : (F₁.shiftedSupport v ∩ F₂.support).Finite
  · have hfin' : (F₂.shiftedSupport (-v) ∩ F₁.support).Finite := hset ▸ hfin.image _
    rw [transversalInterDeg_eq_sum_toFinset hfin', transversalInterDeg_eq_sum_toFinset hfin]
    refine Finset.sum_bij (fun q _ ↦ q + v)
      (fun q hq ↦ by rcases hset ▸ (hfin'.mem_toFinset.mp hq) with ⟨p, hp, rfl⟩
                     simpa using hfin.mem_toFinset.mpr hp)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun p hp ↦ ⟨p - v, hfin'.mem_toFinset.mpr (hset ▸ ⟨p, hfin.mem_toFinset.mp hp, rfl⟩),
        sub_add_cancel p v⟩) (fun q _ ↦ ?_)
    rw [transversalWeight_def, transversalWeight_def]
    by_cases hL : ∃! pair : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
        pair.1 ∈ F₂.cones ∧ pair.2 ∈ F₁.cones ∧
          q ∈ (fun x ↦ -v + x) '' (pair.1 : Set (Fin n → ℝ)) ∧ q ∈ pair.2
    · have hR := (existsUnique_pair_neg_iff F₁ F₂ v q).mp hL
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
      have ⟨⟨σ₂, σ₁⟩, _, hu⟩ := hL
      have heq := hu (y := (hR.exists.choose.2, hR.exists.choose.1))
        (pair_mem_neg_iff.mpr hR.exists.choose_spec)
      have hR_eq : hR.exists.choose = (σ₁, σ₂) :=
        Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      rw [hu _ hL.exists.choose_spec, hR_eq]; dsimp only
      rw [PaperLib.PointedCone.coneLatticeIndex_comm]; ring
    · have hR := mt (existsUnique_pair_neg_iff F₁ F₂ v q).mpr hL
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
  · have hnot' : ¬ (F₂.shiftedSupport (-v) ∩ F₁.support).Finite := fun hfin' ↦ hfin <|
      (show F₁.shiftedSupport v ∩ F₂.support =
        (fun q ↦ q + v) '' (F₂.shiftedSupport (-v) ∩ F₁.support) by
          rw [hset, Set.image_image]; simp) ▸ hfin'.image _
    rw [transversalInterDeg_def, transversalInterDeg_def,
      dite_eq_right_iff.mpr (fun h ↦ absurd h hnot'),
      dite_eq_right_iff.mpr (fun h ↦ absurd h hfin)]

end GenericShiftAndSymmetry

section DisplacementInvarianceAndDegree

variable {n : ℕ}

private lemma exists_notMem_Ioo (W : Finset ℝ) {x y : ℝ} (hxy : x < y) :
    ∃ s ∈ Set.Ioo x y, s ∉ W := by
  classical
  let W_in := W.filter (fun t ↦ x < t ∧ t < y)
  by_cases hne : W_in.Nonempty
  · let u := W_in.min' hne
    rcases Finset.mem_filter.mp (Finset.min'_mem W_in hne) with ⟨_, hxu, huy⟩
    exact ⟨(x + u) / 2, ⟨by linarith, by linarith⟩, fun hsW ↦ by
      have := Finset.min'_le W_in ((x + u) / 2)
        (Finset.mem_filter.mpr ⟨hsW, by linarith, by linarith⟩); linarith⟩
  · exact ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, fun hsW ↦
      hne ⟨(x + y) / 2, Finset.mem_filter.mpr ⟨hsW, by linarith, by linarith⟩⟩⟩

private lemma eq_of_locally_const_except_finset (f : ℝ → ℕ) (W : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → a ∉ W → b ∉ W →
      (∀ t ∈ Set.Icc a b, t ∉ W → ∃ δ > 0, ∀ s ∈ Metric.ball t δ, f s = f t) →
      (∀ t ∈ W, t ∈ Set.Ioo a b → ∃ δ > 0, ∃ c : ℕ, ∀ s ∈ Metric.ball t δ, s ≠ t → f s = c) →
      f a = f b := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro a b hab haW hbW hreg hwall
    let W_in := W.filter (fun t ↦ t ∈ Set.Ioo a b)
    by_cases hne : W_in.Nonempty
    · let t₀ := W_in.min' hne
      rcases Finset.mem_filter.mp (Finset.min'_mem W_in hne) with ⟨ht₀W, ht₀_ioo⟩
      obtain ⟨δ, hδ_pos, c, hδ_c⟩ := hwall t₀ ht₀W ht₀_ioo
      let s₁ : ℝ := max ((a + t₀) / 2) (t₀ - δ / 2)
      have hs₁_lt : s₁ < t₀ := max_lt (by linarith [ht₀_ioo.1]) (by linarith)
      have hs₁_ball : s₁ ∈ Metric.ball t₀ δ :=
        mem_ball_iff_Ioo.mpr ⟨by linarith [le_max_right ((a + t₀) / 2) (t₀ - δ / 2)], by linarith⟩
      obtain ⟨s₂, hs₂_ioo, hs₂_notW⟩ :=
        exists_notMem_Ioo W (lt_min ht₀_ioo.2 (by linarith : t₀ < t₀ + δ))
      have hs₂_ball : s₂ ∈ Metric.ball t₀ δ := mem_ball_iff_Ioo.mpr
        ⟨by linarith [hs₂_ioo.1], lt_of_lt_of_le hs₂_ioo.2 (min_le_right _ _)⟩
      have hleft_eq : f a = f s₁ := by
        refine ih 0 (by have := Finset.card_pos.mpr ⟨t₀, ht₀W⟩; omega) ∅ rfl
          (lt_max_of_lt_left (by linarith [ht₀_ioo.1])).le
          (Finset.notMem_empty a) (Finset.notMem_empty s₁) (fun t ht _ ↦ ?_)
          (fun t ht ↦ absurd ht (Finset.notMem_empty t))
        refine hreg t ⟨ht.1, ht.2.trans (hs₁_lt.trans_le ht₀_ioo.2.le).le⟩ fun htW ↦ ?_
        by_cases hta : t = a
        · exact haW (hta ▸ htW)
        · have hle := Finset.min'_le W_in t (Finset.mem_filter.mpr
            ⟨htW, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2.trans_lt (hs₁_lt.trans ht₀_ioo.2)⟩⟩)
          linarith [ht.2]
      have hright_eq : f s₂ = f b := by
        refine ih (W.erase t₀).card (hn ▸ Finset.card_erase_lt_of_mem ht₀W) (W.erase t₀) rfl
          (lt_of_lt_of_le hs₂_ioo.2 (min_le_left _ _)).le
          (fun h ↦ hs₂_notW (Finset.erase_subset t₀ W h)) (fun h ↦ hbW (Finset.erase_subset t₀ W h))
          (fun t ht ht_not ↦ hreg t ⟨(ht₀_ioo.1.trans hs₂_ioo.1).le.trans ht.1, ht.2⟩
            (fun htW ↦ ht_not (Finset.mem_erase.mpr ⟨by linarith [ht.1, hs₂_ioo.1], htW⟩)))
          (fun t ht ht_ioo ↦ hwall t (Finset.erase_subset t₀ W ht)
            ⟨(ht₀_ioo.1.trans hs₂_ioo.1).trans ht_ioo.1, ht_ioo.2⟩)
      exact hleft_eq.trans ((hδ_c s₁ hs₁_ball hs₁_lt.ne).trans
        ((hδ_c s₂ hs₂_ball hs₂_ioo.1.ne').symm.trans hright_eq))
    · have hloc : IsLocallyConstant (fun x : Set.Icc a b ↦ f x.1) := by
        rw [IsLocallyConstant.iff_eventually_eq]; rintro ⟨t, ht⟩
        obtain ⟨δ, hδ_pos, hδ⟩ := hreg t ht fun htW ↦ by
          by_cases hta : t = a
          · exact haW (hta ▸ htW)
          · by_cases htb : t = b
            · exact hbW (htb ▸ htW)
            · exact hne ⟨t, Finset.mem_filter.mpr
                ⟨htW, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩⟩⟩
        exact Filter.Eventually.mono
          ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
            (Metric.mem_ball_self hδ_pos)) fun ⟨s, _⟩ hsb ↦ hδ s hsb
      have : PreconnectedSpace (Set.Icc a b) :=
        Subtype.preconnectedSpace (isConnected_Icc hab).isPreconnected
      exact hloc.apply_eq_of_preconnectedSpace ⟨a, Set.left_mem_Icc.mpr hab⟩
        ⟨b, Set.right_mem_Icc.mpr hab⟩

private lemma transversalInterDeg_segment_eq {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v₀ w : Fin n → ℝ}
    (hT₀ : F₁.IsTransversalShift F₂ v₀) {T : ℝ} (hT_pos : 0 < T)
    (WallH BadU : Finset (Submodule ℝ (Fin n → ℝ)))
    (hWallH_sub : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n → τ₁.coneSpan ⊔ τ₂.coneSpan ∈ WallH)
    (hWallH_prop : ∀ H ∈ WallH, Module.finrank ℝ H < n ∧ (T • w) ∉ H ∧ (T • w - v₀) ∉ H)
    (hWallH_bad : ∀ H ∈ WallH, Module.finrank ℝ H + 2 ≤ n → H ∈ BadU)
    (hBad_inter : ∀ H ∈ WallH, ∀ H' ∈ WallH, H ≠ H' → H ⊓ H' ∈ BadU)
    (hBad : ∀ U ∈ BadU, Module.finrank ℝ U + 2 ≤ n ∧ w ∉ U ⊔ Submodule.span ℝ {v₀}) :
    F₁.transversalInterDeg F₂ v₀ = F₁.transversalInterDeg F₂ (T • w) := by
  classical
  let v₁ : Fin n → ℝ := T • w
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ (1 - t) • v₀ + t • v₁
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = v₀ := by simp [γ]
  have hγ1 : γ 1 = T • w := by simp [γ, v₁]
  have hT₁ : F₁.IsTransversalShift F₂ v₁ :=
    isTransversalShift_of_notMem_wall hF₁ hF₂ hdim fun τ₁ h₁ τ₂ h₂ hlt ↦
      (hWallH_prop _ (hWallH_sub τ₁ h₁ τ₂ h₂ hlt)).2.1
  have hγ_notBad : ∀ {t : ℝ}, 0 < t → ∀ U ∈ BadU, γ t ∉ U := by
    intro t ht U hU hmem
    have hw_mem : (t * T) • w ∈ U ⊔ Submodule.span ℝ {v₀} := by
      rw [show (t * T) • w = γ t - (1 - t) • v₀ by simp [γ, v₁, mul_smul]]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    have hsm := (U ⊔ Submodule.span ℝ {v₀}).smul_mem (t * T)⁻¹ hw_mem
    rw [inv_smul_smul₀ (mul_ne_zero ht.ne' hT_pos.ne')] at hsm; exact (hBad U hU).2 hsm
  have hroot_uniq : ∀ H ∈ WallH, ∀ s₁ s₂ : ℝ, γ s₁ ∈ H → γ s₂ ∈ H → s₁ = s₂ := by
    intro H hH s₁ s₂ hs₁ hs₂; by_contra hne
    have hdiff : (s₁ - s₂) • (v₁ - v₀) ∈ H := by
      rw [show (s₁ - s₂) • (v₁ - v₀) = γ s₁ - γ s₂ by simp only [γ]; module]
      exact H.sub_mem hs₁ hs₂
    exact (hWallH_prop H hH).2.2
      (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using H.smul_mem (s₁ - s₂)⁻¹ hdiff)
  let rootH (H : Submodule ℝ (Fin n → ℝ)) : ℝ :=
    if h : ∃ t : ℝ, γ t ∈ H then Classical.choose h else 0
  let W : Finset ℝ := (WallH.image rootH).filter (fun t ↦ t ∈ Set.Ioo (0 : ℝ) 1)
  have hW_iff : ∀ t : ℝ, t ∈ W ↔ t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ H ∈ WallH, γ t ∈ H := fun t ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨H, hH, rfl⟩, hioo⟩; refine ⟨hioo, H, hH, ?_⟩
      dsimp only [rootH] at hioo ⊢; split_ifs at hioo ⊢ with hex
      · exact Classical.choose_spec hex
      · exfalso; linarith [hioo.1]
    · rintro ⟨hioo, H, hH, htH⟩; refine ⟨⟨H, hH, ?_⟩, hioo⟩
      dsimp only [rootH]; split_ifs with hex
      · exact hroot_uniq H hH _ t (Classical.choose_spec hex) htH
      · exact absurd ⟨t, htH⟩ hex
  have hT_of_notMem : ∀ t : ℝ, (∀ H ∈ WallH, γ t ∉ H) → F₁.IsTransversalShift F₂ (γ t) :=
    fun t ht ↦ isTransversalShift_of_notMem_wall hF₁ hF₂ hdim fun τ₁ h₁ τ₂ h₂ hlt hmem ↦
      ht (τ₁.coneSpan ⊔ τ₂.coneSpan) (hWallH_sub τ₁ h₁ τ₂ h₂ hlt) hmem
  rw [← hγ0, ← hγ1]
  refine eq_of_locally_const_except_finset (fun t ↦ F₁.transversalInterDeg F₂ (γ t)) W
    zero_le_one (fun h ↦ by linarith [(hW_iff 0).mp h |>.1.1])
    (fun h ↦ by linarith [(hW_iff 1).mp h |>.1.2]) ?_ ?_
  · intro t ht htW
    have hT_t : F₁.IsTransversalShift F₂ (γ t) := by
      by_cases ht0 : t = 0
      · exact ht0 ▸ (hγ0 ▸ hT₀)
      · by_cases ht1 : t = 1
        · exact ht1 ▸ (hγ1 ▸ hT₁)
        · exact hT_of_notMem t fun H hH hmem ↦ htW ((hW_iff t).mpr
            ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, H, hH, hmem⟩)
    obtain ⟨ε, hε_pos, hε⟩ := exists_ball_isTransversalShift_of_isTransversalShift hF₁ hF₂ hdim hT_t
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Metric.isOpen_ball.preimage hγ_cont).mem_nhds (Metric.mem_ball_self hε_pos))
    exact ⟨δ, hδ_pos, fun s hs ↦ (hε (γ s) (hδ s hs)).2⟩
  · intro t₀ ht₀W ht₀_ioo
    obtain ⟨_, H₀, hH₀, ht₀_H₀⟩ := (hW_iff t₀).mp ht₀W
    obtain ⟨_, _, hu₀_not⟩ := hWallH_prop H₀ hH₀
    have hH₀_dim : Module.finrank ℝ H₀ + 1 = n := by
      by_contra hne_dim
      exact hγ_notBad ht₀_ioo.1 H₀ (hWallH_bad H₀ hH₀ (by omega)) ht₀_H₀
    obtain ⟨φ, hφ_ker, hφ_u₀⟩ := exists_linearForm_ker_eq hH₀_dim hu₀_not
    have hφγ : ∀ t : ℝ, φ (γ t) = t - t₀ := fun t ↦ by
      have hφt₀ : φ (γ t₀) = 0 := by rw [← LinearMap.mem_ker, hφ_ker]; exact ht₀_H₀
      have h1 := congrArg φ (show γ t - γ t₀ = (t - t₀) • (v₁ - v₀) by simp only [γ]; module)
      rw [map_sub, hφt₀, sub_zero, map_smul, hφ_u₀, smul_eq_mul, mul_one] at h1; exact h1
    have hγ₀_wall' : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
        Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
          γ t₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan → τ₁.coneSpan ⊔ τ₂.coneSpan = H₀ := by
      intro τ₁ h₁ τ₂ h₂ hlt hmem; by_contra hne_H₀
      exact hγ_notBad ht₀_ioo.1 _
        (hBad_inter _ (hWallH_sub τ₁ h₁ τ₂ h₂ hlt) H₀ hH₀ hne_H₀) ⟨hmem, ht₀_H₀⟩
    have hex_d : ∀ H : Submodule ℝ (Fin n → ℝ), ∃ d > 0, H ∈ WallH →
        ∀ t ∈ Metric.ball t₀ d, t ≠ t₀ → γ t ∉ H := fun H ↦ by
      by_cases hH : H ∈ WallH
      · by_cases hroot : ∃ s : ℝ, γ s ∈ H
        · obtain ⟨s, hs⟩ := hroot
          by_cases hst₀ : s = t₀
          · exact ⟨1, zero_lt_one, fun _ t _ hne htH ↦ hne (hst₀ ▸ hroot_uniq H hH t s htH hs)⟩
          · exact ⟨|t₀ - s|, abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hst₀)),
              fun _ t ht _ htH ↦ by
                have heq := hroot_uniq H hH t s htH hs
                rw [Metric.mem_ball, Real.dist_eq, heq, abs_sub_comm] at ht; exact lt_irrefl _ ht⟩
        · exact ⟨1, zero_lt_one, fun _ t _ _ htH ↦ hroot ⟨t, htH⟩⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hH⟩
    choose d hd_pos hd_prop using hex_d
    exact exists_ball_punctured_const_of_wall hF₁ hF₂ hdim hH₀_dim hγ_cont hφ_ker hφγ hγ₀_wall'
      ⟨finsetInfPos WallH d, finsetInfPos_pos fun H _ ↦ hd_pos H, fun t ht hne_t ↦
        hT_of_notMem t fun H hH ↦ hd_prop H hH t (Metric.ball_subset_ball (finsetInfPos_le hH) ht)
          hne_t⟩

/-- **Displacement invariance of tropical intersection degree**: for any two
complementary-dimensional balanced rational polyhedral fans $\mathcal{F}_1, \mathcal{F}_2$ in
$\mathbb{R}^n$, all transversal shifts $v_0, v_1 \in \mathbb{R}^n$ yield the exact same
transversal intersection degree $\deg_{\mathrm{tr}}(\mathcal{F}_1, \mathcal{F}_2; v_0) =
\deg_{\mathrm{tr}}(\mathcal{F}_1, \mathcal{F}_2; v_1)$. -/
theorem transversalInterDeg_eq_of_isTransversalShift {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v₀ v₁ : Fin n → ℝ}
    (hT₀ : F₁.IsTransversalShift F₂ v₀) (hT₁ : F₁.IsTransversalShift F₂ v₁) :
    F₁.transversalInterDeg F₂ v₀ = F₁.transversalInterDeg F₂ v₁ := by
  classical
  let AllSub : Finset (Submodule ℝ (Fin n → ℝ)) :=
    (hF₁.isPolyhedralQuasifan.1.toFinset ×ˢ hF₂.isPolyhedralQuasifan.1.toFinset).image
      fun p ↦ p.1.coneSpan ⊔ p.2.coneSpan
  let WallH : Finset (Submodule ℝ (Fin n → ℝ)) := AllSub.filter fun H ↦ Module.finrank ℝ H < n
  let BadU : Finset (Submodule ℝ (Fin n → ℝ)) :=
    AllSub.filter (fun U ↦ Module.finrank ℝ U + 2 ≤ n) ∪
      ((WallH ×ˢ WallH).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ p.1 ⊓ p.2)
  have hBadU_dim : ∀ U ∈ BadU, Module.finrank ℝ U + 2 ≤ n := by
    intro U hU; rcases Finset.mem_union.mp hU with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · obtain ⟨p, hfilt, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_filter.mp hfilt with ⟨hprod, hne⟩
      rcases Finset.mem_product.mp hprod with ⟨hH₁, hH₂⟩
      have hlt₁ : Module.finrank ℝ p.1 < n := (Finset.mem_filter.mp hH₁).2
      have hlt₂ : Module.finrank ℝ p.2 < n := (Finset.mem_filter.mp hH₂).2
      by_cases hle : p.1 ≤ p.2
      · have hfr := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
        rw [inf_eq_left.mpr hle]; omega
      · have hfr := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hle); omega
  let Avoid : Finset (Submodule ℝ (Fin n → ℝ)) :=
    WallH ∪ BadU.image (fun U ↦ U ⊔ Submodule.span ℝ {v₀}) ∪
      BadU.image (fun U ↦ U ⊔ Submodule.span ℝ {v₁})
  have hsup_lt : ∀ U ∈ BadU, ∀ x : Fin n → ℝ, Module.finrank ℝ ↥(U ⊔ Submodule.span ℝ {x}) < n :=
    fun U hU x ↦ by
      have hU2 := hBadU_dim U hU
      have hsp : Module.finrank ℝ (Submodule.span ℝ ({x} : Set (Fin n → ℝ))) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({x} : Set (Fin n → ℝ))
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq U
        (Submodule.span ℝ ({x} : Set (Fin n → ℝ)))
      omega
  obtain ⟨w, hw⟩ := exists_notMem_finset_submodule Avoid fun W hW ↦ by
    rcases Finset.mem_union.mp hW with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h2; exact hsup_lt U hU v₀
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h3; exact hsup_lt U hU v₁
  have hw_wall : ∀ H ∈ WallH, w ∉ H :=
    fun H hH ↦ hw H (Finset.mem_union_left _ (Finset.mem_union_left _ hH))
  let badT (H : Submodule ℝ (Fin n → ℝ)) (u : Fin n → ℝ) : ℝ :=
    if h : ∃ t : ℝ, t • w - u ∈ H then Classical.choose h else 0
  have hbadT_uniq : ∀ H ∈ WallH, ∀ u : Fin n → ℝ, ∀ t : ℝ, t • w - u ∈ H → t = badT H u := by
    intro H hH u t ht; dsimp only [badT]; split_ifs with hex
    · have hs := Classical.choose_spec hex; by_contra hne
      have hdiff : (t - Classical.choose hex) • w ∈ H := by
        rw [show (t - Classical.choose hex) • w = (t • w - u) - (Classical.choose hex • w - u)
          by module]; exact H.sub_mem ht hs
      have hsm := H.smul_mem (t - Classical.choose hex)⁻¹ hdiff
      rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hsm; exact hw_wall H hH hsm
    · exact absurd ⟨t, ht⟩ hex
  let T : ℝ := 1 + ∑ H ∈ WallH, (|badT H v₀| + |badT H v₁|)
  have hsum_nn : 0 ≤ ∑ H ∈ WallH, (|badT H v₀| + |badT H v₁|) :=
    Finset.sum_nonneg fun H _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hT_pos : 0 < T := by linarith
  have hWallH_sub : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n → τ₁.coneSpan ⊔ τ₂.coneSpan ∈ WallH :=
    fun τ₁ h₁ τ₂ h₂ hlt ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(τ₁, τ₂), Finset.mem_product.mpr ⟨hF₁.isPolyhedralQuasifan.1.mem_toFinset.mpr h₁,
        hF₂.isPolyhedralQuasifan.1.mem_toFinset.mpr h₂⟩, rfl⟩, hlt⟩
  have hT_wall : ∀ H ∈ WallH,
      Module.finrank ℝ H < n ∧ T • w ∉ H ∧ T • w - v₀ ∉ H ∧ T • w - v₁ ∉ H := fun H hH ↦ by
    have hle_sum : |badT H v₀| + |badT H v₁| ≤ ∑ H' ∈ WallH, (|badT H' v₀| + |badT H' v₁|) :=
      Finset.single_le_sum (f := fun H' ↦ |badT H' v₀| + |badT H' v₁|)
        (fun H' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hH
    refine ⟨(Finset.mem_filter.mp hH).2,
      fun hm ↦ hw_wall H hH (by simpa [inv_smul_smul₀ hT_pos.ne'] using H.smul_mem T⁻¹ hm),
      fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have := hbadT_uniq H hH v₀ T hm; linarith [le_abs_self (badT H v₀), abs_nonneg (badT H v₁)]
    · have := hbadT_uniq H hH v₁ T hm; linarith [le_abs_self (badT H v₁), abs_nonneg (badT H v₀)]
  have hWallH_bad : ∀ H ∈ WallH, Module.finrank ℝ H + 2 ≤ n → H ∈ BadU := fun H hH h2 ↦
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1, h2⟩)
  have hBad_inter : ∀ H ∈ WallH, ∀ H' ∈ WallH, H ≠ H' → H ⊓ H' ∈ BadU := fun H hH H' hH' hne ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(H, H'),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH, hH'⟩, hne⟩, rfl⟩)
  have hw_bad0 : ∀ U ∈ BadU, Module.finrank ℝ U + 2 ≤ n ∧ w ∉ U ⊔ Submodule.span ℝ {v₀} :=
    fun U hU ↦ ⟨hBadU_dim U hU,
      hw _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU)))⟩
  have hw_bad1 : ∀ U ∈ BadU, Module.finrank ℝ U + 2 ≤ n ∧ w ∉ U ⊔ Submodule.span ℝ {v₁} :=
    fun U hU ↦ ⟨hBadU_dim U hU, hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU))⟩
  exact (transversalInterDeg_segment_eq hF₁ hF₂ hdim hT₀ hT_pos WallH BadU hWallH_sub
      (fun H hH ↦ ⟨(hT_wall H hH).1, (hT_wall H hH).2.1, (hT_wall H hH).2.2.1⟩)
      hWallH_bad hBad_inter hw_bad0).trans
    (transversalInterDeg_segment_eq hF₁ hF₂ hdim hT₁ hT_pos WallH BadU hWallH_sub
      (fun H hH ↦ ⟨(hT_wall H hH).1, (hT_wall H hH).2.1, (hT_wall H hH).2.2.2⟩)
      hWallH_bad hBad_inter hw_bad1).symm

/-- Canonical shift-independent tropical intersection degree $\deg(\mathcal{F}_1, \mathcal{F}_2)$
of two weighted cone complexes in $\mathbb{R}^n$: evaluates `F₁.transversalInterDeg F₂ v` at any
transversal shift `v` when one exists, and `0` otherwise. -/
noncomputable def interDeg (F₁ F₂ : WeightedConeComplex n) : ℕ := by
  classical
  exact if h : ∃ v : Fin n → ℝ, F₁.IsTransversalShift F₂ v then
    F₁.transversalInterDeg F₂ h.choose
  else 0

/-- Definitional unfolding of `WeightedConeComplex.interDeg`. -/
lemma interDeg_def (F₁ F₂ : WeightedConeComplex n) :
    F₁.interDeg F₂ =
      @dite ℕ (∃ v : Fin n → ℝ, F₁.IsTransversalShift F₂ v) (Classical.propDecidable _)
        (fun h ↦ F₁.transversalInterDeg F₂ h.choose) (fun _ ↦ 0) := by rfl

/-- For complementary-dimensional balanced rational fans, `F₁.interDeg F₂` agrees with
`F₁.transversalInterDeg F₂ v` at every transversal shift `v`. -/
theorem interDeg_eq_transversalInterDeg {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {v : Fin n → ℝ}
    (hT : F₁.IsTransversalShift F₂ v) :
    F₁.interDeg F₂ = F₁.transversalInterDeg F₂ v := by
  classical
  rw [interDeg_def]; split_ifs with h
  · exact transversalInterDeg_eq_of_isTransversalShift hF₁ hF₂ hdim h.choose_spec hT
  · exact absurd ⟨v, hT⟩ h

/-- Symmetry of the canonical tropical intersection degree: `F₁.interDeg F₂ = F₂.interDeg F₁`. -/
theorem interDeg_comm {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) :
    F₁.interDeg F₂ = F₂.interDeg F₁ := by
  obtain ⟨v, hT⟩ := exists_isTransversalShift hF₁ hF₂ hdim
  rw [interDeg_eq_transversalInterDeg hF₁ hF₂ hdim hT,
    interDeg_eq_transversalInterDeg hF₂ hF₁ (by omega) (isTransversalShift_neg_iff.mpr hT),
    transversalInterDeg_neg]

/-- Canonical tropical degree $\deg(\mathcal{F})$ of a weighted cone complex $\mathcal{F}$ in
$\mathbb{R}^n$, defined as the intersection degree of $\mathcal{F}$ with the standard tropical
linear space `standardTropicalLinearSpace (n - F.complexDim) n`. -/
noncomputable def tropicalDegree (F : WeightedConeComplex n) : ℕ :=
  F.interDeg (standardTropicalLinearSpace (n - F.complexDim) n)

/-- Definitional unfolding of `WeightedConeComplex.tropicalDegree`. -/
lemma tropicalDegree_def (F : WeightedConeComplex n) :
    F.tropicalDegree = F.interDeg (standardTropicalLinearSpace (n - F.complexDim) n) := by rfl

/-- Any balanced rational fan $\mathcal{F}$ with $\dim(\mathcal{F}) < n$ admits a transversal
shift against `standardTropicalLinearSpace (n - F.complexDim) n`. -/
theorem exists_isTransversalShift_standardTropicalLinearSpace {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) (hdim : F.complexDim < n) :
    ∃ v : Fin n → ℝ, F.IsTransversalShift (standardTropicalLinearSpace (n - F.complexDim) n) v :=
  exists_isTransversalShift hF
    (isBalancedRationalFan_standardTropicalLinearSpace (by omega) (by omega))
    (by rw [complexDim_standardTropicalLinearSpace (by omega) (by omega)]; omega)

/-- For a balanced rational fan $\mathcal{F}$ with $\dim(\mathcal{F}) < n$, `F.tropicalDegree`
equals `F.transversalInterDeg (standardTropicalLinearSpace (n - F.complexDim) n) v` at any
transversal shift `v`. -/
theorem tropicalDegree_eq_transversalInterDeg {F : WeightedConeComplex n}
    (hF : F.IsBalancedRationalFan) (hdim : F.complexDim < n) {v : Fin n → ℝ}
    (hT : F.IsTransversalShift (standardTropicalLinearSpace (n - F.complexDim) n) v) :
    F.tropicalDegree =
      F.transversalInterDeg (standardTropicalLinearSpace (n - F.complexDim) n) v := by
  rw [tropicalDegree_def]
  exact interDeg_eq_transversalInterDeg hF
    (isBalancedRationalFan_standardTropicalLinearSpace (by omega) (by omega))
    (by rw [complexDim_standardTropicalLinearSpace (by omega) (by omega)]; omega) hT

private lemma mem_intRay_neg_e0_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![-1, 0] : Fin 2 → ℤ) ↔ x 0 ≤ 0 ∧ x 1 = 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 0, by linarith, by ext i; fin_cases i <;> simp [hx1]⟩⟩

private lemma mem_intRay_neg_e1_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![0, -1] : Fin 2 → ℤ) ↔ x 0 = 0 ∧ x 1 ≤ 0 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx1⟩ ↦ ⟨-x 1, by linarith, by ext i; fin_cases i <;> simp [hx0]⟩⟩

private lemma mem_intRay_diag_iff {x : Fin 2 → ℝ} :
    x ∈ PointedCone.intRay (![1, 1] : Fin 2 → ℤ) ↔ 0 ≤ x 0 ∧ x 0 = x 1 := by
  rw [PointedCone.intRay_def, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by subst h; simp [hc],
    fun ⟨hx0, hx01⟩ ↦ ⟨x 0, hx0, by ext i; fin_cases i <;> simp [hx01]⟩⟩

private lemma intVecToReal_mem_intrinsicInterior_intRay {m : ℕ} {w : Fin m → ℤ} {i₀ : Fin m}
    (hw : w i₀ ≠ 0) :
    intVecToReal w ∈ intrinsicInterior ℝ (PointedCone.intRay w : Set (Fin m → ℝ)) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _
    ((PointedCone.intRay_def w).symm ▸ PointedCone.subset_hull rfl), ?_⟩
  have hwi : (w i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
  have hev : ∀ᶠ y in 𝓝 (intVecToReal w), 0 ≤ y i₀ / (w i₀ : ℝ) :=
    (((continuous_apply i₀).div_const _).tendsto _).eventually
      (lt_mem_nhds (by simp [div_self hwi])) |>.mono fun _ hy ↦ hy.le
  refine hev.mono fun y hy hy_aff ↦ ?_
  have hy_span : y ∈ Submodule.span ℝ ({intVecToReal w} : Set (Fin m → ℝ)) := by
    have h1 : (PointedCone.intRay w).coneSpan =
        Submodule.span ℝ ({intVecToReal w} : Set (Fin m → ℝ)) := by
      rw [PointedCone.coneSpan_def, PointedCone.intRay_def]
      exact Submodule.span_span_of_tower (Nonneg ℝ) ℝ _
    rw [← h1, ← SetLike.mem_coe, ← PointedCone.coe_affineSpan_eq_coneSpan]; exact hy_aff
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
  rw [PointedCone.intRay_def]
  exact PointedCone.mem_hull_singleton.mpr
    ⟨c, by simpa [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hwi] using hy, rfl⟩

private lemma coneDim_standardTropLineFan2D : standardTropLineFan2D.complexDim = 1 := by
  have hg := (PointedCone.isOutwardRidgeGenerator_bot_intRay (n := 2) (v := ![-1, 0])
    (i₀ := 0) (Or.inr rfl)).coneDim_add_one
  rw [← isBalancedRationalFan_standardTropLineFan2D.isPureComplex _
    (mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl))]; simpa using hg.symm

/-- Canonical self-intersection degree of the planar tropical line fan is `1`. -/
theorem interDeg_standardTropLineFan2D_self :
    standardTropLineFan2D.interDeg standardTropLineFan2D = 1 := by
  obtain ⟨hT, hdeg⟩ := isTransversalShift_standardTropLineFan2D_witness
  have hbal := isBalancedRationalFan_standardTropLineFan2D
  exact (interDeg_eq_transversalInterDeg hbal hbal
    (by rw [coneDim_standardTropLineFan2D]) hT).trans hdeg

/-- Canonical tropical degree of the planar tropical line fan is `1`. -/
theorem tropicalDegree_standardTropLineFan2D : standardTropLineFan2D.tropicalDegree = 1 := by
  classical
  have hcd := coneDim_standardTropLineFan2D
  rw [tropicalDegree_def, hcd]
  have hbal1 := isBalancedRationalFan_standardTropLineFan2D
  have hbal2 := isBalancedRationalFan_standardTropicalLinearSpace (k := 2 - 1) (n := 2)
    (by decide) (by decide)
  have hdim : standardTropLineFan2D.complexDim +
      (standardTropicalLinearSpace (2 - 1) 2).complexDim = 2 := by
    rw [hcd, complexDim_standardTropicalLinearSpace (by decide) (by decide)]
  let ι₀ : Fin ((2 - 1) - 1) ↪ Fin 2 := Fin.castLEEmb (by decide)
  let σ₂ := standardTropicalCone ι₀; let r0 := PointedCone.intRay (![-1, 0] : Fin 2 → ℤ)
  let v : Fin 2 → ℝ := ![1, 0]
  have hσ₂_mem : σ₂ ∈ (standardTropicalLinearSpace (2 - 1) 2).cones :=
    mem_cones_standardTropicalLinearSpace_iff.mpr ⟨ι₀, rfl⟩
  have hmem_σ₂ : ∀ x : Fin 2 → ℝ, x ∈ σ₂ ↔ x 0 = x 1 := fun x ↦ by
    rw [mem_standardTropicalCone_iff (by decide) (by decide)]
    exact ⟨fun h ↦ h.2.2 0 1 (fun ⟨j, _⟩ ↦ Fin.elim0 j) (fun ⟨j, _⟩ ↦ Fin.elim0 j),
      fun hx01 ↦ ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
        fun m₁ m₂ _ _ ↦ by fin_cases m₁ <;> fin_cases m₂ <;> simp [hx01]⟩⟩
  have hpair_only : ∀ C₁ ∈ standardTropLineFan2D.cones,
      ∀ C₂ ∈ (standardTropicalLinearSpace (2 - 1) 2).cones,
      ∀ p : Fin 2 → ℝ, p - v ∈ C₁ → p ∈ C₂ → C₁ = r0 ∧ C₂ = σ₂ ∧ p = 0 := by
    intro C₁ h₁ C₂ h₂ p hp₁ hp₂
    obtain ⟨ι, rfl⟩ := mem_cones_standardTropicalLinearSpace_iff.mp h₂
    have hι : ι = ι₀ := by ext j; exact Fin.elim0 j
    subst hι; have hp01 : p 0 = p 1 := (hmem_σ₂ p).mp hp₂
    rcases mem_cones_standardTropLineFan2D_iff.mp h₁ with rfl | rfl | rfl <;>
      simp only [mem_intRay_neg_e0_iff, mem_intRay_neg_e1_iff, mem_intRay_diag_iff, v] at hp₁
    · exact ⟨rfl, rfl, by simp at hp₁; ext i; fin_cases i <;> simp <;> linarith⟩
    · exfalso; simp at hp₁; linarith
    · exfalso; simp at hp₁; linarith
  have hst : PaperLib.PointedCone.IsStableConePair r0 σ₂ := by
    have hinf : r0.coneSpan ⊓ σ₂.coneSpan = ⊥ := by
      rw [eq_bot_iff]; intro w ⟨hw₁, hw₂⟩
      dsimp only [r0] at hw₁
      rw [PointedCone.coneSpan_def, PointedCone.intRay_def, Submodule.span_span_of_tower] at hw₁
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      have hle_span : σ₂.coneSpan ≤ Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)} := by
        rw [PointedCone.coneSpan_def]
        exact Submodule.span_le.mpr fun x hx ↦ Submodule.mem_span_singleton.mpr
          ⟨x 0, by ext i; fin_cases i <;> simp [(hmem_σ₂ x).mp hx]⟩
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hle_span hw₂)
      have hb0 := congrFun hb 0; have hb1 := congrFun hb 1; simp at hb0 hb1
      simp [(by linarith : a = 0)]
    exact PointedCone.isStableConePair_of_coneSpan_inf_eq_bot hinf
      (by rw [hbal1.isPureComplex r0 (mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl)),
        hbal2.isPureComplex σ₂ hσ₂_mem]; exact hdim)
  have hT : standardTropLineFan2D.IsTransversalShift (standardTropicalLinearSpace (2 - 1) 2) v := by
    refine isTransversalShift_of_forall_mem_intrinsicInterior hbal1.isPolyhedralQuasifan
      hbal2.isPolyhedralQuasifan hbal1.isPureComplex hbal2.isPureComplex hdim
      fun C₁ h₁ C₂ h₂ p hp₁ hp₂ ↦ ?_
    obtain ⟨rfl, rfl, rfl⟩ := hpair_only C₁ h₁ C₂ h₂ p hp₁ hp₂
    have hsub : (0 : Fin 2 → ℝ) - v = intVecToReal (![-1, 0] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp [v]
    refine ⟨hsub ▸ intVecToReal_mem_intrinsicInterior_intRay (i₀ := 0) (by decide), ?_, hst⟩
    rw [mem_intrinsicInterior_standardTropicalCone_iff (by decide) (by decide)]
    exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
      fun m₁ m₂ _ _ ↦ by fin_cases m₁ <;> fin_cases m₂ <;> simp⟩
  rw [interDeg_eq_transversalInterDeg hbal1 hbal2 hdim hT, transversalInterDeg_eq_sum_pairs hT]
  have hfilt :
      ((standardTropLineFan2D.cones ×ˢ (standardTropicalLinearSpace (2 - 1) 2).cones).filter
        (fun pair ↦ ((fun x ↦ v + x) '' (pair.1 : Set (Fin 2 → ℝ)) ∩
          (pair.2 : Set (Fin 2 → ℝ))).Nonempty)) = {(r0, σ₂)} := by
    ext ⟨C₁, C₂⟩; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨⟨h₁, h₂⟩, ⟨p, hp₁, hp₂⟩⟩ ↦
        let ⟨e1, e2, _⟩ := hpair_only C₁ h₁ C₂ h₂ p (mem_shifted_cone_iff.mp hp₁) hp₂
        Prod.ext e1 e2,
      fun heq ↦ heq ▸ ⟨⟨mem_cones_standardTropLineFan2D_iff.mpr (Or.inl rfl), hσ₂_mem⟩,
        ⟨0, mem_shifted_cone_iff.mpr (by dsimp only [r0]; rw [mem_intRay_neg_e0_iff]; simp [v]),
          (hmem_σ₂ 0).mpr rfl⟩⟩⟩
  have hidx : PaperLib.PointedCone.coneLatticeIndex r0 σ₂ = 1 := by
    rw [PaperLib.PointedCone.coneLatticeIndex_def, AddSubgroup.index_eq_one, eq_top_iff]; intro u _
    have hm1 : (![-1, 0] : Fin 2 → ℤ) ∈ r0.coneLattice := by
      dsimp only [r0]; rw [PointedCone.mem_coneLattice_iff]; apply PointedCone.subset_coneSpan
      rw [PointedCone.intRay_def]; exact PointedCone.subset_hull rfl
    have hm2 : (![1, 1] : Fin 2 → ℤ) ∈ σ₂.coneLattice := by
      rw [PointedCone.mem_coneLattice_iff]; apply PointedCone.subset_coneSpan
      rw [SetLike.mem_coe, hmem_σ₂]; simp
    rw [show u = (-u 0 + u 1) • (![-1, 0] : Fin 2 → ℤ) + u 1 • (![1, 1] : Fin 2 → ℤ) by
      ext i; fin_cases i <;> simp]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ hm1 _))
      (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ hm2 _))
  rw [hfilt, Finset.sum_singleton, weight_standardTropLineFan2D,
    weight_standardTropicalLinearSpace, hidx]

end DisplacementInvarianceAndDegree

end WeightedConeComplex
