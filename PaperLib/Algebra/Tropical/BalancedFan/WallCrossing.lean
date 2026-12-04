module

public import PaperLib.Algebra.Tropical.BalancedFan.RidgeLattice

/-!
# Wall-Crossing Invariance Across a Codimension-One Wall

This module proves the local punctured-ball constancy of the transversal intersection degree when a
continuous family of shifts `γ : ℝ → (Fin n → ℝ)` crosses a unique codimension-one wall `H₀`
transversally at `t₀` (`WeightedConeComplex.exists_ball_punctured_const_of_wall`), via the
four-way partition of stable cone pairs around `γ t₀` (outer, interior, left-ridge boundary, and
right-ridge boundary), ridge lattice-index factorization, and zero-tension ridge balancing.

## Main declarations

- `WeightedConeComplex.exists_ball_punctured_const_of_wall`
-/

public section

namespace WeightedConeComplex

open Set Filter Topology

section WallCrossing

variable {n : ℕ}

private noncomputable def filterPairs {α : Type*} (S : Finset α) (P : α → Prop) : Finset α := by
  classical exact S.filter P

private lemma mem_filterPairs {α : Type*} {S : Finset α} {P : α → Prop} {x : α} :
    x ∈ filterPairs S P ↔ x ∈ S ∧ P x := by
  classical dsimp only [filterPairs]; exact Finset.mem_filter

private noncomputable def iteProp {α : Type*} (P : Prop) (a b : α) : α := by
  classical exact if P then a else b

private lemma iteProp_eq_ite {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    iteProp P a b = if P then a else b := by
  classical dsimp only [iteProp]; split_ifs <;> rfl

private lemma sum_filterPairs {α β : Type*} [AddCommMonoid β] (S : Finset α) (P : α → Prop)
    (f : α → β) : (∑ x ∈ filterPairs S P, f x) = ∑ x ∈ S, iteProp (P x) (f x) 0 := by
  classical
  have hf : filterPairs S P = S.filter P := by ext x; simp only [mem_filterPairs, Finset.mem_filter]
  rw [hf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ (iteProp_eq_ite (P x) (f x) 0).symm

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

private lemma pure_dim_sum {F₁ F₂ : WeightedConeComplex n} (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones) :
    σ₁.coneDim + σ₂.coneDim = n := by
  rw [hF₁.isPureComplex σ₁ h₁, hF₂.isPureComplex σ₂ h₂, hdim]

private abbrev pairAct (v : Fin n → ℝ)
    (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  ((fun x ↦ v + x) '' (q.1 : Set (Fin n → ℝ)) ∩ (q.2 : Set (Fin n → ℝ))).Nonempty

private noncomputable def pairTerm (F₁ F₂ : WeightedConeComplex n)
    (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : ℕ :=
  F₁.weight q.1 * F₂.weight q.2 * PaperLib.PointedCone.coneLatticeIndex q.1 q.2

private def stablePairWith (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (P : ∀ {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)},
      PaperLib.PointedCone.IsStableConePair σ₁ σ₂ → σ₁.coneDim + σ₂.coneDim = n → Prop)
    (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  ∃ (h₁ : q.1 ∈ F₁.cones) (h₂ : q.2 ∈ F₂.cones)
    (hst : PaperLib.PointedCone.IsStableConePair q.1 q.2),
    P hst (pure_dim_sum hF₁ hF₂ hdim h₁ h₂)

private abbrev isOutPair (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (v : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  stablePairWith F₁ F₂ hF₁ hF₂ hdim
    (fun hst dsum ↦ ¬ (stableLeft hst dsum v ∈ q.1 ∧ stableRight hst dsum v ∈ q.2)) q

private abbrev isIntPair (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (v : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  stablePairWith F₁ F₂ hF₁ hF₂ hdim
    (fun hst dsum ↦ stableLeft hst dsum v ∈ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ)) ∧
      stableRight hst dsum v ∈ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ))) q

private abbrev isLeftPair (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (v : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  stablePairWith F₁ F₂ hF₁ hF₂ hdim
    (fun hst dsum ↦ stableLeft hst dsum v ∈ q.1 ∧
      stableRight hst dsum v ∈ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ)) ∧
      stableLeft hst dsum v ∉ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ))) q

private abbrev isRightPair (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (v : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  stablePairWith F₁ F₂ hF₁ hF₂ hdim
    (fun hst dsum ↦ stableLeft hst dsum v ∈ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ)) ∧
      stableRight hst dsum v ∈ q.2 ∧
      stableRight hst dsum v ∉ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ))) q

private abbrev isBothBdryPair (F₁ F₂ : WeightedConeComplex n) (hF₁ : F₁.IsBalancedRationalFan)
    (hF₂ : F₂.IsBalancedRationalFan) (hdim : F₁.complexDim + F₂.complexDim = n)
    (v : Fin n → ℝ) (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) : Prop :=
  stablePairWith F₁ F₂ hF₁ hF₂ hdim
    (fun hst dsum ↦ stableLeft hst dsum v ∈ q.1 ∧ stableRight hst dsum v ∈ q.2 ∧
      stableLeft hst dsum v ∉ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ)) ∧
      stableRight hst dsum v ∉ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ))) q

private lemma isRightPair_iff_isLeftPair_swap {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) (v : Fin n → ℝ)
    (σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)) :
    isRightPair F₁ F₂ hF₁ hF₂ hdim v (σ₁, σ₂) ↔
      isLeftPair F₂ F₁ hF₂ hF₁ (by omega) (-v) (σ₂, σ₁) := by
  dsimp only [isRightPair, isLeftPair, stablePairWith]; constructor
  · rintro ⟨h₁, h₂, hst, hx₁, hx₂, hx₂_not⟩
    obtain ⟨hl, hr⟩ := stableLeft_right_swap_neg hst (pure_dim_sum hF₁ hF₂ hdim h₁ h₂) v
    exact ⟨h₂, h₁, hst.symm, by rwa [hl], by rwa [hr], by rwa [hl]⟩
  · rintro ⟨h₂, h₁, hst, hy₁, hy₂, hy₁_not⟩
    obtain ⟨hl, hr⟩ := stableLeft_right_swap_neg hst.symm (pure_dim_sum hF₁ hF₂ hdim h₁ h₂) v
    exact ⟨h₁, h₂, hst.symm, by rwa [hr] at hy₂, by rwa [hl] at hy₁, by rwa [hl] at hy₁_not⟩

private lemma isBothBdryPair_false {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {H₀ : Submodule ℝ (Fin n → ℝ)}
    (hH₀_dim : Module.finrank ℝ H₀ + 1 = n) {v₀ : Fin n → ℝ}
    (hv₀_wall : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
        v₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan → τ₁.coneSpan ⊔ τ₂.coneSpan = H₀)
    (q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) :
    ¬ isBothBdryPair F₁ F₂ hF₁ hF₂ hdim v₀ q := by
  rintro ⟨h₁, h₂, hst, hx₁, hx₂, hx₁_not, hx₂_not⟩
  have hdsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
  obtain ⟨τ₁, ⟨hτ₁_face, hx₁_τ₁⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF₁.isRationalCone h₁).fg hx₁
  obtain ⟨τ₂, ⟨hτ₂_face, hx₂_τ₂⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF₂.isRationalCone h₂).fg hx₂
  have hτ₁_lt : τ₁.coneDim < q.1.coneDim :=
    (Submodule.finrank_mono (PointedCone.coneSpan_mono hτ₁_face.le)).lt_of_ne
      fun h ↦ hx₁_not ((PointedCone.eq_of_isFaceOf_of_coneDim_eq hτ₁_face h) ▸ hx₁_τ₁)
  have hτ₂_lt : τ₂.coneDim < q.2.coneDim :=
    (Submodule.finrank_mono (PointedCone.coneSpan_mono hτ₂_face.le)).lt_of_ne
      fun h ↦ hx₂_not ((PointedCone.eq_of_isFaceOf_of_coneDim_eq hτ₂_face h) ▸ hx₂_τ₂)
  have hv₀_mem : v₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan := by
    rw [← stableRight_sub_stableLeft hst hdsum v₀]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (τ₂.subset_coneSpan (intrinsicInterior_subset hx₂_τ₂)))
      (Submodule.mem_sup_left (τ₁.subset_coneSpan (intrinsicInterior_subset hx₁_τ₁)))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq τ₁.coneSpan τ₂.coneSpan
  rw [← PointedCone.coneDim_def, ← PointedCone.coneDim_def] at hgr
  rw [hv₀_wall τ₁ (mem_faceClosure_iff.mpr ⟨q.1, h₁, hτ₁_face⟩)
    τ₂ (mem_faceClosure_iff.mpr ⟨q.2, h₂, hτ₂_face⟩) (by omega) hv₀_mem] at hgr; omega

private lemma ite_five_eq {α : Type*} [AddCommMonoid α] (a : α)
    {p₁ p₂ p₃ p₄ p₅ : Prop} [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄]
    [Decidable p₅]
    (h : (p₁ ∧ ¬p₂ ∧ ¬p₃ ∧ ¬p₄ ∧ ¬p₅) ∨ (¬p₁ ∧ p₂ ∧ ¬p₃ ∧ ¬p₄ ∧ ¬p₅) ∨
         (¬p₁ ∧ ¬p₂ ∧ p₃ ∧ ¬p₄ ∧ ¬p₅) ∨ (¬p₁ ∧ ¬p₂ ∧ ¬p₃ ∧ p₄ ∧ ¬p₅) ∨
         (¬p₁ ∧ ¬p₂ ∧ ¬p₃ ∧ ¬p₄ ∧ p₅)) :
    (if p₁ then a else 0) + (if p₂ then a else 0) + (if p₃ then a else 0) +
      (if p₄ then a else 0) + (if p₅ then a else 0) = a := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
    ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> simp [h1, h2, h3, h4, h5]

private lemma pairTerm_eq_four_cases {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) (v₀ v : Fin n → ℝ)
    {q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)}
    (h₁ : q.1 ∈ F₁.cones) (h₂ : q.2 ∈ F₂.cones)
    (hst : PaperLib.PointedCone.IsStableConePair q.1 q.2)
    (hact : pairAct v q) (hbf : ¬ isBothBdryPair F₁ F₂ hF₁ hF₂ hdim v₀ q) :
    iteProp (isOutPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q) (pairTerm F₁ F₂ q) 0 +
      iteProp (isIntPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q) (pairTerm F₁ F₂ q) 0 +
      iteProp (isLeftPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q) (pairTerm F₁ F₂ q) 0 +
      iteProp (isRightPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q) (pairTerm F₁ F₂ q) 0 =
    pairTerm F₁ F₂ q := by
  classical
  simp only [iteProp_eq_ite]
  let dsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
  have hex_iff : ∀ {P : ∀ {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)},
      PaperLib.PointedCone.IsStableConePair σ₁ σ₂ → σ₁.coneDim + σ₂.coneDim = n → Prop},
      stablePairWith F₁ F₂ hF₁ hF₂ hdim P q ↔ P hst dsum :=
    fun {_} ↦ ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, hst, h⟩⟩
  have h5 : (if isOutPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q then pairTerm F₁ F₂ q else 0) +
      (if isIntPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q then pairTerm F₁ F₂ q else 0) +
      (if isLeftPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q then pairTerm F₁ F₂ q else 0) +
      (if isRightPair F₁ F₂ hF₁ hF₂ hdim v₀ q ∧ pairAct v q then pairTerm F₁ F₂ q else 0) +
      (if False then pairTerm F₁ F₂ q else 0) = pairTerm F₁ F₂ q := by
    simp only [isOutPair, isIntPair, isLeftPair, isRightPair, hex_iff, hact, and_true]
    refine ite_five_eq (pairTerm F₁ F₂ q) ?_
    by_cases hm₁ : stableLeft hst dsum v₀ ∈ q.1
    · by_cases hm₂ : stableRight hst dsum v₀ ∈ q.2
      · by_cases hi₁ : stableLeft hst dsum v₀ ∈ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ))
        · by_cases hi₂ : stableRight hst dsum v₀ ∈ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ))
          · exact Or.inr (Or.inl ⟨by tauto, ⟨hi₁, hi₂⟩, by tauto, by tauto, by tauto⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by tauto, by tauto, by tauto, ⟨hi₁, hm₂, hi₂⟩, by tauto⟩)))
        · by_cases hi₂ : stableRight hst dsum v₀ ∈ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ))
          · exact Or.inr (Or.inr (Or.inl
              ⟨by tauto, by tauto, ⟨hm₁, hi₂, hi₁⟩, by tauto, by tauto⟩))
          · exact absurd (hex_iff.mpr ⟨hm₁, hm₂, hi₁, hi₂⟩) hbf
      · have hi₂ : stableRight hst dsum v₀ ∉ intrinsicInterior ℝ (q.2 : Set (Fin n → ℝ)) :=
          fun h ↦ hm₂ (intrinsicInterior_subset h)
        exact Or.inl ⟨by tauto, by tauto, by tauto, by tauto, by tauto⟩
    · have hi₁ : stableLeft hst dsum v₀ ∉ intrinsicInterior ℝ (q.1 : Set (Fin n → ℝ)) :=
        fun h ↦ hm₁ (intrinsicInterior_subset h)
      exact Or.inl ⟨by tauto, by tauto, by tauto, by tauto, by tauto⟩
  simpa only [ite_false, add_zero] using h5

private lemma exists_leftRidge_of_isLeftPair {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n) {H₀ : Submodule ℝ (Fin n → ℝ)}
    (hH₀_dim : Module.finrank ℝ H₀ + 1 = n) {v₀ : Fin n → ℝ}
    (hv₀_wall : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
        v₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan → τ₁.coneSpan ⊔ τ₂.coneSpan = H₀)
    {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} (h₁ : σ₁ ∈ F₁.cones) (h₂ : σ₂ ∈ F₂.cones)
    (hleft : isLeftPair F₁ F₂ hF₁ hF₂ hdim v₀ (σ₁, σ₂)) :
    ∃ τ₁ ∈ F₁.faceClosure, τ₁.IsFaceOf σ₁ ∧ τ₁.coneDim + 1 = F₁.complexDim ∧
      τ₁.coneSpan ⊔ σ₂.coneSpan = H₀ ∧
      ∃ p : Fin n → ℝ, p - v₀ ∈ intrinsicInterior ℝ (τ₁ : Set (Fin n → ℝ)) ∧
        p ∈ intrinsicInterior ℝ (σ₂ : Set (Fin n → ℝ)) := by
  rcases hleft with ⟨_, _, hst, hx₁, hx₂_int, hx₁_not⟩
  have dsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
  obtain ⟨τ₁, ⟨hτ₁_face, hx₁_τ₁⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (hF₁.isRationalCone h₁).fg hx₁
  have hτ₁_lt : τ₁.coneDim < σ₁.coneDim :=
    (Submodule.finrank_mono (PointedCone.coneSpan_mono hτ₁_face.le)).lt_of_ne
      fun h ↦ hx₁_not ((PointedCone.eq_of_isFaceOf_of_coneDim_eq hτ₁_face h) ▸ hx₁_τ₁)
  have hv₀_mem : v₀ ∈ τ₁.coneSpan ⊔ σ₂.coneSpan := by
    rw [← stableRight_sub_stableLeft hst dsum v₀]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (σ₂.subset_coneSpan (intrinsicInterior_subset hx₂_int)))
      (Submodule.mem_sup_left (τ₁.subset_coneSpan (intrinsicInterior_subset hx₁_τ₁)))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq τ₁.coneSpan σ₂.coneSpan
  rw [← PointedCone.coneDim_def, ← PointedCone.coneDim_def] at hgr
  have hτ₁_fc : τ₁ ∈ F₁.faceClosure := mem_faceClosure_iff.mpr ⟨σ₁, h₁, hτ₁_face⟩
  have hL_H₀ := hv₀_wall τ₁ hτ₁_fc σ₂
    (mem_faceClosure_iff.mpr ⟨σ₂, h₂, PointedCone.IsFaceOf.refl σ₂⟩) (by omega) hv₀_mem
  have hsub_eq : stableRight hst dsum v₀ - v₀ = stableLeft hst dsum v₀ := by
    nth_rw 2 [← stableRight_sub_stableLeft hst dsum v₀]; abel_nf
  refine ⟨τ₁, hτ₁_fc, hτ₁_face, ?_, hL_H₀, stableRight hst dsum v₀, hsub_eq.symm ▸ hx₁_τ₁, hx₂_int⟩
  rw [hL_H₀] at hgr
  have := hF₁.isPureComplex σ₁ h₁; have := hF₂.isPureComplex σ₂ h₂; omega

private lemma left_ridge_sum_eq {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n)
    {H₀ : Submodule ℝ (Fin n → ℝ)} (hH₀_dim : Module.finrank ℝ H₀ + 1 = n)
    {γ : ℝ → (Fin n → ℝ)} (hγ_cont : Continuous γ) {t₀ : ℝ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ} (hφ_ker : LinearMap.ker φ = H₀) (hφγ : ∀ t, φ (γ t) = t - t₀)
    (hγ₀_wall : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
        γ t₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan → τ₁.coneSpan ⊔ τ₂.coneSpan = H₀) :
    ∃ δ > 0, ∀ t₁ ∈ Set.Ioo (t₀ - δ) t₀, ∀ t₂ ∈ Set.Ioo t₀ (t₀ + δ),
      (∑ q ∈ filterPairs (F₁.cones ×ˢ F₂.cones)
          (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧ pairAct (γ t₁) q),
        pairTerm F₁ F₂ q) =
      ∑ q ∈ filterPairs (F₁.cones ×ˢ F₂.cones)
          (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧ pairAct (γ t₂) q),
        pairTerm F₁ F₂ q := by
  classical
  let LeftRidges : Finset (PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) :=
    (hF₁.isPolyhedralQuasifan.1.toFinset ×ˢ F₂.cones).filter fun r ↦
      r.1.coneDim + 1 = F₁.complexDim ∧ r.1.coneSpan ⊔ r.2.coneSpan = H₀ ∧
      ∃ p : Fin n → ℝ, p - γ t₀ ∈ intrinsicInterior ℝ (r.1 : Set (Fin n → ℝ)) ∧
        p ∈ intrinsicInterior ℝ (r.2 : Set (Fin n → ℝ))
  by_cases hLR : LeftRidges.Nonempty
  · obtain ⟨⟨r₁₀, r₂₀⟩, hr₀⟩ := hLR
    rcases Finset.mem_filter.mp hr₀ with ⟨hr₀_prod, _, hr₀_H₀, _⟩
    rcases Finset.mem_product.mp hr₀_prod with ⟨hr₁₀_fc, hr₂₀⟩
    obtain ⟨σ₀, hσ₀, hface₀⟩ :=
      mem_faceClosure_iff.mp (hF₁.isPolyhedralQuasifan.1.mem_toFinset.mp hr₁₀_fc)
    obtain ⟨ψ, z₀, hψ_surj, hψ_ker, _, hz₀_not, hψ_rel⟩ := exists_int_quotient_hom hH₀_dim
      (((hF₁.isRationalCone hσ₀).of_isFaceOf hface₀).sup (hF₂.isRationalCone hr₂₀))
      (PointedCone.coneSpan_sup.trans hr₀_H₀)
    let K_sat : AddSubgroup (Fin n → ℤ) := H₀.toAddSubgroup.comap intVecToRealAddHom
    let α : ℝ := φ (intVecToReal z₀)
    have hα_ne : α ≠ 0 := fun h0 ↦ hz₀_not (hφ_ker ▸ LinearMap.mem_ker.mpr h0)
    have hφ_int : ∀ u : Fin n → ℤ, φ (intVecToReal u) = α * (ψ u : ℝ) := fun u ↦ by
      have hrel := LinearMap.mem_ker.mp (hφ_ker.symm ▸ hψ_rel u)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hrel; rw [hrel, mul_comm]
    have hgen_ex : ∀ τ₁ σ₁ : PointedCone ℝ (Fin n → ℝ), ∃ u : Fin n → ℤ,
        σ₁ ∈ F₁.incidentRidgeFacets τ₁ → σ₁.IsOutwardRidgeGenerator τ₁ u := fun τ₁ σ₁ ↦ by
      by_cases hσ₁ : σ₁ ∈ F₁.incidentRidgeFacets τ₁
      · rcases mem_incidentRidgeFacets_iff.mp hσ₁ with ⟨h₁, hface, hcd⟩
        exact ⟨_, fun _ ↦
          (hF₁.isRationalCone h₁).exists_isOutwardRidgeGenerator hface hcd |>.choose_spec⟩
      · exact ⟨0, fun h ↦ absurd h hσ₁⟩
    choose ridgeGen hridgeGen using hgen_ex
    have hfiber_mem : ∀ r ∈ LeftRidges, ∀ σ₁ ∈ F₁.incidentRidgeFacets r.1,
        φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 →
        ∃ (h₁ : σ₁ ∈ F₁.cones) (h₂ : r.2 ∈ F₂.cones)
          (hst : PaperLib.PointedCone.IsStableConePair σ₁ r.2),
          isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) (σ₁, r.2) ∧
          stableLeft hst (pure_dim_sum hF₁ hF₂ hdim h₁ h₂) (γ t₀) ∈
            intrinsicInterior ℝ (r.1 : Set (Fin n → ℝ)) ∧
          stableRight hst (pure_dim_sum hF₁ hF₂ hdim h₁ h₂) (γ t₀) ∈
            intrinsicInterior ℝ (r.2 : Set (Fin n → ℝ)) ∧ r.1.coneSpan ⊔ r.2.coneSpan = H₀ := by
      intro r hr σ₁ hσ₁_inc hu_φ
      rcases Finset.mem_filter.mp hr with ⟨hr_prod, hr_dim, hr_H₀, p, hp₁, hp₂⟩
      rcases mem_incidentRidgeFacets_iff.mp hσ₁_inc with ⟨h₁, hface, _⟩
      have h₂ := (Finset.mem_product.mp hr_prod).2
      have hsup_top : σ₁.coneSpan ⊔ r.2.coneSpan = ⊤ := by
        rw [PointedCone.coneSpan_eq_sup_of_isOutwardRidgeGenerator
          (hridgeGen r.1 σ₁ hσ₁_inc), sup_right_comm, hr_H₀]
        exact sup_span_singleton_eq_top hH₀_dim
          fun hm ↦ hu_φ (LinearMap.mem_ker.mp (hφ_ker.symm ▸ hm))
      have hdim_sum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
      have hst : PaperLib.PointedCone.IsStableConePair σ₁ r.2 :=
        PointedCone.isStableConePair_of_coneSpan_inf_eq_bot
        (by have hg := Submodule.finrank_sup_add_finrank_inf_eq σ₁.coneSpan r.2.coneSpan
            rw [hsup_top, finrank_top, Module.finrank_fin_fun, ← PointedCone.coneDim_def,
              ← PointedCone.coneDim_def] at hg
            exact Submodule.finrank_eq_zero.mp (by omega)) hdim_sum
      obtain ⟨hx₁_eq, hx₂_eq⟩ := stableLeft_right_eq_of_mem hst hdim_sum
        (hface.le (intrinsicInterior_subset hp₁)) (intrinsicInterior_subset hp₂)
      exact ⟨h₁, h₂, hst, ⟨h₁, h₂, hst, hx₁_eq ▸ hface.le (intrinsicInterior_subset hp₁),
        hx₂_eq ▸ hp₂, fun hint ↦ by
          rw [hface.eq_of_mem_intrinsicInterior hint (hx₁_eq ▸ intrinsicInterior_subset hp₁),
            hF₁.isPureComplex σ₁ h₁] at hr_dim; omega⟩, hx₁_eq ▸ hp₁, hx₂_eq ▸ hp₂, hr_H₀⟩
    have huniq_ridge : ∀ {r₁ r₂ σ₁}, r₁ ∈ LeftRidges → r₂ ∈ LeftRidges → r₁.2 = r₂.2 →
        σ₁ ∈ F₁.incidentRidgeFacets r₁.1 → σ₁ ∈ F₁.incidentRidgeFacets r₂.1 →
        φ (intVecToReal (ridgeGen r₁.1 σ₁)) ≠ 0 → r₁ = r₂ := by
      intro r₁ r₂ σ₁ hr₁ hr₂ hr_snd hinc₁ hinc₂ hu₁
      obtain ⟨h₁, _, hst, _, hx₁_int₁, _, _⟩ := hfiber_mem r₁ hr₁ σ₁ hinc₁ hu₁
      obtain ⟨p₂, hp₂_int, hp₂_σ₂⟩ := (Finset.mem_filter.mp hr₂).2.2.2
      have hface₁ := (mem_incidentRidgeFacets_iff.mp hinc₁).2.1
      have hface₂ := (mem_incidentRidgeFacets_iff.mp hinc₂).2.1
      have hx₁_eq2 := (stableLeft_right_eq_of_mem hst (pure_dim_sum hF₁ hF₂ hdim h₁
        (Finset.mem_product.mp (Finset.mem_filter.mp hr₁).1).2)
        (hface₂.le (intrinsicInterior_subset hp₂_int)) (hr_snd ▸ intrinsicInterior_subset hp₂_σ₂)).1
      exact Prod.ext ((PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior
        (hF₁.isRationalCone h₁).fg (hface₁.le (intrinsicInterior_subset hx₁_int₁))).unique
        ⟨hface₁, hx₁_int₁⟩ ⟨hface₂, hx₁_eq2.symm ▸ hp₂_int⟩) hr_snd
    let ActivePairs := (LeftRidges ×ˢ F₁.cones).filter fun p ↦
      p.2 ∈ F₁.incidentRidgeFacets p.1.1 ∧ φ (intVecToReal (ridgeGen p.1.1 p.2)) ≠ 0
    have hsingle : ∀ r ∈ LeftRidges, ∀ σ₁ ∈ F₁.incidentRidgeFacets r.1,
        φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 →
        ∃ δ > 0, ∀ t ∈ Metric.ball t₀ δ, t ≠ t₀ →
          (pairAct (γ t) (σ₁, r.2) ↔ (t < t₀ ∧ 0 < φ (intVecToReal (ridgeGen r.1 σ₁))) ∨
            (t₀ < t ∧ φ (intVecToReal (ridgeGen r.1 σ₁)) < 0)) := by
      intro r hr σ₁ hσ₁_inc hu_φ
      obtain ⟨h₁, h₂, hst, _, hx₁_int, hx₂_int, hr_H₀⟩ := hfiber_mem r hr σ₁ hσ₁_inc hu_φ
      let dsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
      have hface := (mem_incidentRidgeFacets_iff.mp hσ₁_inc).2.1
      have hgen := hridgeGen r.1 σ₁ hσ₁_inc; let u := ridgeGen r.1 σ₁
      obtain ⟨y, hy, huy⟩ := hgen.exists_add_mem
      have hτ₁_ker : r.1.coneSpan ≤ LinearMap.ker φ := by rw [hφ_ker, ← hr_H₀]; exact le_sup_left
      have hσ₂_ker : r.2.coneSpan ≤ LinearMap.ker φ := by rw [hφ_ker, ← hr_H₀]; exact le_sup_right
      have hφ_x₁ : ∀ t : ℝ, φ (stableLeft hst dsum (γ t)) = t₀ - t := fun t ↦ by
        have hsub := congrArg φ (stableRight_sub_stableLeft hst dsum (γ t))
        have h0 : φ (stableRight hst dsum (γ t)) = 0 :=
          LinearMap.mem_ker.mp (hσ₂_ker (stableRight_mem_coneSpan hst dsum (γ t)))
        rw [map_sub, hφγ t, h0, zero_sub] at hsub; linarith
      let c : ℝ → ℝ := fun t ↦ (t₀ - t) / φ (intVecToReal u)
      let z₁ : ℝ → (Fin n → ℝ) := fun t ↦ stableLeft hst dsum (γ t) - c t • (intVecToReal u + y)
      have hz₁_span : ∀ t : ℝ, z₁ t ∈ r.1.coneSpan := fun t ↦ by
        refine PointedCone.ker_le_of_isOutwardRidgeGenerator hgen hτ₁_ker hu_φ (z₁ t)
          (σ₁.coneSpan.sub_mem (stableLeft_mem_coneSpan hst dsum (γ t))
            (σ₁.coneSpan.smul_mem _ (σ₁.subset_coneSpan huy))) ?_
        simp only [z₁, map_sub, map_smul, map_add, hφ_x₁ t, LinearMap.mem_ker.mp (hτ₁_ker hy),
          add_zero, smul_eq_mul, c]; rw [div_mul_cancel₀ _ hu_φ, sub_self]
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
        ((PointedCone.eventually_mem_intrinsicInterior_of_mem_coneSpan
          (((continuous_stableLeft hst dsum).comp hγ_cont).sub
            ((continuous_const.sub continuous_id |>.div_const _).smul continuous_const))
          hz₁_span (by simpa [z₁, c] using hx₁_int)).and
        (PointedCone.eventually_mem_intrinsicInterior_of_mem_coneSpan
          ((continuous_stableRight hst dsum).comp hγ_cont)
          (fun t ↦ stableRight_mem_coneSpan hst dsum (γ t)) hx₂_int))
      refine ⟨δ, hδ_pos, fun t ht hne_t ↦ ?_⟩
      rcases hδ_ball t ht with ⟨ht₁, ht₂⟩
      rw [pairAct, nonempty_shifted_inter_iff_stable hst dsum (γ t)]
      refine ⟨fun ⟨hx₁_mem, _⟩ ↦ ?_, fun hcase ↦ ⟨?_, intrinsicInterior_subset ht₂⟩⟩
      · rcases Submodule.mem_sup.mp
          ((PointedCone.coneSpan_eq_sup_of_isOutwardRidgeGenerator hgen) ▸
            stableLeft_mem_coneSpan hst dsum (γ t)) with ⟨w, hw, _, hru, hx₁_eq⟩
        obtain ⟨r₀, rfl⟩ := Submodule.mem_span_singleton.mp hru
        have hr₀_nn :=
          PointedCone.coeff_nonneg_of_mem_of_isOutwardRidgeGenerator hgen hw (hx₁_eq ▸ hx₁_mem)
        have hφ_eq : t₀ - t = r₀ * φ (intVecToReal u) := by
          have h1 := congrArg φ hx₁_eq
          rw [hφ_x₁ t, map_add, LinearMap.mem_ker.mp (hτ₁_ker hw), zero_add,
            map_smul, smul_eq_mul] at h1; exact h1.symm
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · exact Or.inl ⟨hlt, by_contra fun hle ↦ by
            have := mul_nonpos_of_nonneg_of_nonpos hr₀_nn (not_lt.mp hle); linarith⟩
        · exact Or.inr ⟨hgt, by_contra fun hge ↦ by
            have := mul_nonneg hr₀_nn (not_lt.mp hge); linarith⟩
      · have hc_pos : 0 < c t := hcase.elim (fun ⟨_, hp⟩ ↦ div_pos (by linarith) hp)
          fun ⟨_, hn⟩ ↦ div_pos_of_neg_of_neg (by linarith) hn
        rw [show stableLeft hst dsum (γ t) = z₁ t + c t • (intVecToReal u + y) by simp [z₁]]
        exact σ₁.add_mem (hface.le (intrinsicInterior_subset ht₁))
          (PointedCone.smul_mem σ₁ hc_pos.le huy)
    have hex_δ : ∀ p : (PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ)) ×
        PointedCone ℝ (Fin n → ℝ), ∃ δ > 0, p ∈ ActivePairs →
        ∀ t ∈ Metric.ball t₀ δ, t ≠ t₀ → (pairAct (γ t) (p.2, p.1.2) ↔
          (t < t₀ ∧ 0 < φ (intVecToReal (ridgeGen p.1.1 p.2))) ∨
          (t₀ < t ∧ φ (intVecToReal (ridgeGen p.1.1 p.2)) < 0)) := fun p ↦ by
      by_cases hp : p ∈ ActivePairs
      · obtain ⟨hprod, hinc, hu⟩ := Finset.mem_filter.mp hp
        obtain ⟨δ, hδ_pos, hδ⟩ := hsingle p.1 (Finset.mem_product.mp hprod).1 p.2 hinc hu
        exact ⟨δ, hδ_pos, fun _ ↦ hδ⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hp⟩
    choose δ_fn hδ_pos hδ_prop using hex_δ
    let δ : ℝ := finsetInfPos ActivePairs δ_fn
    have hδ_pos_all : 0 < δ := finsetInfPos_pos fun p _ ↦ hδ_pos p
    refine ⟨δ, hδ_pos_all, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := mem_ball_iff_Ioo.mpr ⟨ht₁.1, by linarith [ht₁.2]⟩
    have ht₂_ball : t₂ ∈ Metric.ball t₀ δ := mem_ball_iff_Ioo.mpr ⟨by linarith [ht₂.1], ht₂.2⟩
    have hsum_t : ∀ t : ℝ,
        (∑ q ∈ filterPairs (F₁.cones ×ˢ F₂.cones)
            (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧ pairAct (γ t) q),
          pairTerm F₁ F₂ q) =
        ∑ r ∈ LeftRidges, ∑ σ₁ ∈ filterPairs (F₁.incidentRidgeFacets r.1)
          (fun σ₁ ↦ φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 ∧ pairAct (γ t) (σ₁, r.2)),
          pairTerm F₁ F₂ (σ₁, r.2) := fun t ↦ by
      have hbij :
          (∑ q ∈ filterPairs (F₁.cones ×ˢ F₂.cones)
              (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧ pairAct (γ t) q),
            pairTerm F₁ F₂ q) =
          ∑ p ∈ filterPairs ActivePairs (fun p ↦ pairAct (γ t) (p.2, p.1.2)),
            pairTerm F₁ F₂ (p.2, p.1.2) := by
        refine (Finset.sum_bij (fun p _ ↦ (p.2, p.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · rintro ⟨r, σ₁⟩ hp
          rcases mem_filterPairs.mp hp with ⟨hpA, hact⟩
          rcases Finset.mem_filter.mp hpA with ⟨hp_prod, hinc, hu⟩
          obtain ⟨h₁, h₂, _, hleft, _, _, _⟩ :=
            hfiber_mem r (Finset.mem_product.mp hp_prod).1 σ₁ hinc hu
          exact mem_filterPairs.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hleft, hact⟩
        · rintro ⟨r₁, σ₁⟩ hp₁ ⟨r₂, σ₁'⟩ hp₂ heq
          rcases Prod.mk.inj heq with ⟨rfl, hr_snd⟩
          rcases Finset.mem_filter.mp (mem_filterPairs.mp hp₁).1 with ⟨hp₁_prod, hinc₁, hu₁⟩
          rcases Finset.mem_filter.mp (mem_filterPairs.mp hp₂).1 with ⟨hp₂_prod, hinc₂, _⟩
          exact Prod.ext (huniq_ridge (Finset.mem_product.mp hp₁_prod).1
            (Finset.mem_product.mp hp₂_prod).1 hr_snd hinc₁ hinc₂ hu₁) rfl
        · rintro ⟨σ₁, σ₂⟩ hq
          rcases mem_filterPairs.mp hq with ⟨hprod, hleft, hact⟩
          rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
          obtain ⟨τ₁, hτ₁_fc, hτ₁_face, hτ₁_dim, hL_H₀, p, hp₁, hp₂⟩ :=
            exists_leftRidge_of_isLeftPair hF₁ hF₂ hdim hH₀_dim hγ₀_wall h₁ h₂ hleft
          have hσ₁_inc : σ₁ ∈ F₁.incidentRidgeFacets τ₁ := mem_incidentRidgeFacets_iff.mpr
            ⟨h₁, hτ₁_face, by rw [hF₁.isPureComplex σ₁ h₁]; exact hτ₁_dim⟩
          have hu_φ : φ (intVecToReal (ridgeGen τ₁ σ₁)) ≠ 0 := fun hu0 ↦ by
            have hle_H₀ : σ₁.coneSpan ≤ H₀ := by
              rw [PointedCone.coneSpan_eq_sup_of_isOutwardRidgeGenerator
                (hridgeGen τ₁ σ₁ hσ₁_inc)]
              exact sup_le (hL_H₀ ▸ le_sup_left) (Submodule.span_le.mpr
                (Set.singleton_subset_iff.mpr (hφ_ker ▸ LinearMap.mem_ker.mpr hu0)))
            have hfr : n ≤ Module.finrank ℝ H₀ := by
              simpa [Module.finrank_fin_fun] using Submodule.finrank_mono
                ((PaperLib.PointedCone.IsStableConePair.coneSpan_sup_eq_top
                  hleft.2.2.choose).symm.trans_le (sup_le hle_H₀ (hL_H₀ ▸ le_sup_right)))
            omega
          refine ⟨((τ₁, σ₂), σ₁), mem_filterPairs.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hF₁.isPolyhedralQuasifan.1.mem_toFinset.mpr hτ₁_fc, h₂⟩,
              hτ₁_dim, hL_H₀, p, hp₁, hp₂⟩, h₁⟩, hσ₁_inc, hu_φ⟩, hact⟩, rfl⟩
      have hfilt_eq : filterPairs ActivePairs (fun p ↦ pairAct (γ t) (p.2, p.1.2)) =
          filterPairs (LeftRidges ×ˢ F₁.cones) (fun p ↦
            (p.2 ∈ F₁.incidentRidgeFacets p.1.1 ∧ φ (intVecToReal (ridgeGen p.1.1 p.2)) ≠ 0) ∧
              pairAct (γ t) (p.2, p.1.2)) := by
        ext p; simp only [mem_filterPairs, ActivePairs, Finset.mem_filter, and_assoc]
      rw [hbij, hfilt_eq, sum_filterPairs, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_filterPairs, ← Finset.sum_subset (fun σ₁ h ↦ (mem_incidentRidgeFacets_iff.mp h).1)]
      · refine Finset.sum_congr rfl fun σ₁ hσ₁ ↦ ?_
        have hiff : ((σ₁ ∈ F₁.incidentRidgeFacets r.1 ∧
            φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0) ∧ pairAct (γ t) (σ₁, r.2)) ↔
            (φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 ∧ pairAct (γ t) (σ₁, r.2)) :=
          ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hσ₁, h.1⟩, h.2⟩⟩
        classical simp only [iteProp_eq_ite, hiff]
      · intro σ₁ _ hnot
        have hfalse : ¬ ((σ₁ ∈ F₁.incidentRidgeFacets r.1 ∧
            φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0) ∧ pairAct (γ t) (σ₁, r.2)) :=
          fun h ↦ hnot h.1.1
        classical simp only [iteProp_eq_ite, hfalse, ite_false]
    rw [hsum_t t₁, hsum_t t₂]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨σ₁₀, hσ₁₀, hτ₁₀⟩ := mem_faceClosure_iff.mp (hF₁.isPolyhedralQuasifan.1.mem_toFinset.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1)
    have hr_H₀ : r.1.coneSpan ⊔ r.2.coneSpan = H₀ := (Finset.mem_filter.mp hr).2.2.1
    have hfiber_sum : ∀ (t : ℝ) (_ : t ∈ Metric.ball t₀ δ) (_ : t ≠ t₀)
        (P : ℝ → Prop), ¬ P 0 →
        (∀ u : Fin n → ℤ, φ (intVecToReal u) ≠ 0 →
          (((t < t₀ ∧ 0 < φ (intVecToReal u)) ∨ (t₀ < t ∧ φ (intVecToReal u) < 0)) ↔
            P (φ (intVecToReal u)))) →
        (∑ σ₁ ∈ filterPairs (F₁.incidentRidgeFacets r.1)
            (fun σ₁ ↦ φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 ∧ pairAct (γ t) (σ₁, r.2)),
          pairTerm F₁ F₂ (σ₁, r.2)) =
          F₂.weight r.2 * ((r.1.coneLattice ⊔ r.2.coneLattice).relIndex K_sat) *
            ∑ σ₁ ∈ filterPairs (F₁.incidentRidgeFacets r.1)
              (fun σ₁ ↦ P (φ (intVecToReal (ridgeGen r.1 σ₁)))),
              F₁.weight σ₁ * (ψ (ridgeGen r.1 σ₁)).natAbs := by
      intro t ht_ball ht_ne P hP0 hP
      have hact_eq : filterPairs (F₁.incidentRidgeFacets r.1)
            (fun σ₁ ↦ φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 ∧ pairAct (γ t) (σ₁, r.2)) =
          filterPairs (F₁.incidentRidgeFacets r.1)
            (fun σ₁ ↦ P (φ (intVecToReal (ridgeGen r.1 σ₁)))) := by
        ext σ₁; simp only [mem_filterPairs]; refine and_congr_right fun hinc ↦ ?_
        have hp_mem : ∀ (hu : φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0), (r, σ₁) ∈ ActivePairs :=
          fun hu ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hr, (mem_incidentRidgeFacets_iff.mp hinc).1⟩, hinc, hu⟩
        refine ⟨fun ⟨hu, hact⟩ ↦ (hP _ hu).mp ((hδ_prop (r, σ₁) (hp_mem hu) t
            (Metric.ball_subset_ball (finsetInfPos_le (hp_mem hu)) ht_ball) ht_ne).mp hact),
          fun hp ↦ ?_⟩
        have hu : φ (intVecToReal (ridgeGen r.1 σ₁)) ≠ 0 := fun hu0 ↦ hP0 (hu0 ▸ hp)
        exact ⟨hu, (hδ_prop (r, σ₁) (hp_mem hu) t
          (Metric.ball_subset_ball (finsetInfPos_le (hp_mem hu)) ht_ball)
          ht_ne).mpr ((hP _ hu).mpr hp)⟩
      rw [hact_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ hσ₁ ↦ ?_
      rcases mem_filterPairs.mp hσ₁ with ⟨hinc, hp⟩
      have hu_ψ : ψ (ridgeGen r.1 σ₁) ≠ 0 := fun hu0 ↦
        hP0 ((by rw [hφ_int, hu0]; simp : φ (intVecToReal (ridgeGen r.1 σ₁)) = 0) ▸ hp)
      have hidx := PointedCone.coneLatticeIndex_eq_relIndex_mul_natAbs (hridgeGen r.1 σ₁ hinc)
        (hr_H₀ ▸ le_sup_left) (hr_H₀ ▸ le_sup_right) hψ_surj hψ_ker hu_ψ
      dsimp only [pairTerm]; rw [hidx]; ring
    rw [hfiber_sum t₁ ht₁_ball ht₁.2.ne (fun y : ℝ ↦ 0 < y) (lt_irrefl 0)
        (fun _ _ ↦ ⟨fun h ↦ h.elim And.right (fun h2 ↦ absurd h2.1 (by linarith [ht₁.2])),
          fun h ↦ Or.inl ⟨ht₁.2, h⟩⟩),
      hfiber_sum t₂ ht₂_ball ht₂.1.ne' (fun y : ℝ ↦ y < 0) (lt_irrefl 0)
        (fun _ _ ↦ ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 (by linarith [ht₂.1])) And.right,
          fun h ↦ Or.inr ⟨ht₂.1, h⟩⟩)]
    congr 1
    have hfilt_pos : filterPairs (F₁.incidentRidgeFacets r.1)
        (fun σ₁ ↦ 0 < φ (intVecToReal (ridgeGen r.1 σ₁))) =
        (F₁.incidentRidgeFacets r.1).filter
          (fun σ₁ ↦ 0 < φ (intVecToReal (ridgeGen r.1 σ₁))) := by
      ext σ₁; simp only [mem_filterPairs, Finset.mem_filter]
    have hfilt_neg : filterPairs (F₁.incidentRidgeFacets r.1)
        (fun σ₁ ↦ φ (intVecToReal (ridgeGen r.1 σ₁)) < 0) =
        (F₁.incidentRidgeFacets r.1).filter
          (fun σ₁ ↦ φ (intVecToReal (ridgeGen r.1 σ₁)) < 0) := by
      ext σ₁; simp only [mem_filterPairs, Finset.mem_filter]
    rw [hfilt_pos, hfilt_neg]
    exact ridge_pos_sum_eq_neg_sum hF₁ hσ₁₀ hτ₁₀
      (by rw [hF₁.isPureComplex σ₁₀ hσ₁₀]; exact (Finset.mem_filter.mp hr).2.1)
      (hr_H₀ ▸ le_sup_left) hα_ne hψ_ker hφ_int (ridgeGen r.1) (fun σ₁ hσ₁ ↦ hridgeGen r.1 σ₁ hσ₁)
  · refine ⟨1, zero_lt_one, fun t₁ _ t₂ _ ↦ ?_⟩
    have hemp : ∀ t : ℝ, filterPairs (F₁.cones ×ˢ F₂.cones)
        (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧ pairAct (γ t) q) = ∅ := fun t ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨σ₁, σ₂⟩ hq
      rcases mem_filterPairs.mp hq with ⟨hprod, hleft, _⟩
      obtain ⟨τ₁, hτ₁_fc, _, hτ₁_dim, hL_H₀, p, hp₁, hp₂⟩ := exists_leftRidge_of_isLeftPair
        hF₁ hF₂ hdim hH₀_dim hγ₀_wall (Finset.mem_product.mp hprod).1
        (Finset.mem_product.mp hprod).2 hleft
      exact hLR ⟨(τ₁, σ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hF₁.isPolyhedralQuasifan.1.mem_toFinset.mpr hτ₁_fc, (Finset.mem_product.mp hprod).2⟩,
        hτ₁_dim, hL_H₀, p, hp₁, hp₂⟩⟩
    rw [hemp t₁, hemp t₂]

/-- **Single-wall crossing invariance**: if a continuous path `γ : ℝ → (Fin n → ℝ)` crosses a
unique codimension-one wall hyperplane `H₀ = ker φ` at `t₀` with `φ (γ t) = t - t₀` and all nearby
`t ≠ t₀` are transversal shifts, then `F₁.transversalInterDeg F₂ (γ t)` is constant on a
punctured ball around `t₀`. -/
theorem exists_ball_punctured_const_of_wall {F₁ F₂ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) (hF₂ : F₂.IsBalancedRationalFan)
    (hdim : F₁.complexDim + F₂.complexDim = n)
    {H₀ : Submodule ℝ (Fin n → ℝ)} (hH₀_dim : Module.finrank ℝ H₀ + 1 = n)
    {γ : ℝ → (Fin n → ℝ)} (hγ_cont : Continuous γ) {t₀ : ℝ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ} (hφ_ker : LinearMap.ker φ = H₀) (hφγ : ∀ t, φ (γ t) = t - t₀)
    (hγ₀_wall : ∀ τ₁ ∈ F₁.faceClosure, ∀ τ₂ ∈ F₂.faceClosure,
      Module.finrank ℝ ↥(τ₁.coneSpan ⊔ τ₂.coneSpan) < n →
        γ t₀ ∈ τ₁.coneSpan ⊔ τ₂.coneSpan → τ₁.coneSpan ⊔ τ₂.coneSpan = H₀)
    (hpunct_trans : ∃ δ₀ > 0, ∀ t ∈ Metric.ball t₀ δ₀, t ≠ t₀ → F₁.IsTransversalShift F₂ (γ t)) :
    ∃ δ > 0, ∃ c : ℕ, ∀ t ∈ Metric.ball t₀ δ, t ≠ t₀ →
      F₁.transversalInterDeg F₂ (γ t) = c := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_trans⟩ := hpunct_trans
  obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ :=
    left_ridge_sum_eq hF₁ hF₂ hdim hH₀_dim hγ_cont hφ_ker hφγ hγ₀_wall
  have hγ₀_wall_neg : ∀ τ₂ ∈ F₂.faceClosure, ∀ τ₁ ∈ F₁.faceClosure,
      Module.finrank ℝ ↥(τ₂.coneSpan ⊔ τ₁.coneSpan) < n →
        -γ t₀ ∈ τ₂.coneSpan ⊔ τ₁.coneSpan → τ₂.coneSpan ⊔ τ₁.coneSpan = H₀ :=
    fun τ₂ h₂ τ₁ h₁ hlt hmem ↦ by
      rw [sup_comm] at hlt hmem ⊢
      have hneg := (τ₁.coneSpan ⊔ τ₂.coneSpan).neg_mem hmem; rw [neg_neg] at hneg
      exact hγ₀_wall τ₁ h₁ τ₂ h₂ hlt hneg
  obtain ⟨δ_R, hδ_R_pos, hδ_R⟩ := left_ridge_sum_eq hF₂ hF₁ (by omega) hH₀_dim
    (γ := fun t ↦ -γ t) hγ_cont.neg (φ := -φ) (by ext x; simp [hφ_ker])
    (fun t ↦ by simp [hφγ t]) hγ₀_wall_neg
  let AllPairs := F₁.cones ×ˢ F₂.cones
  have hex_out : ∀ q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      ∃ δ > 0, isOutPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q →
        ∀ t ∈ Metric.ball t₀ δ, ¬ pairAct (γ t) q := fun q ↦ by
    by_cases hq : isOutPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q
    · rcases hq with ⟨h₁, h₂, hst, hnot⟩
      let dsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
      by_cases hx₁ : stableLeft hst dsum (γ t₀) ∈ q.1
      · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
          (PointedCone.eventually_notMem_cone (hF₂.isRationalCone h₂).fg
            ((continuous_stableRight hst dsum).comp hγ_cont) fun hx₂ ↦ hnot ⟨hx₁, hx₂⟩)
        exact ⟨δ, hδ_pos, fun _ t ht hact ↦ hδ t ht
          ((nonempty_shifted_inter_iff_stable hst dsum (γ t)).mp hact).2⟩
      · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
          (PointedCone.eventually_notMem_cone (hF₁.isRationalCone h₁).fg
            ((continuous_stableLeft hst dsum).comp hγ_cont) hx₁)
        exact ⟨δ, hδ_pos, fun _ t ht hact ↦ hδ t ht
          ((nonempty_shifted_inter_iff_stable hst dsum (γ t)).mp hact).1⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hq⟩
  have hex_int : ∀ q : PointedCone ℝ (Fin n → ℝ) × PointedCone ℝ (Fin n → ℝ),
      ∃ δ > 0, isIntPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q →
        ∀ t ∈ Metric.ball t₀ δ, pairAct (γ t) q := fun q ↦ by
    by_cases hq : isIntPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q
    · rcases hq with ⟨h₁, h₂, hst, hx₁, hx₂⟩
      let dsum := pure_dim_sum hF₁ hF₂ hdim h₁ h₂
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
        ((PointedCone.eventually_mem_intrinsicInterior_of_mem_coneSpan
          ((continuous_stableLeft hst dsum).comp hγ_cont)
          (fun t ↦ stableLeft_mem_coneSpan hst dsum (γ t)) hx₁).and
        (PointedCone.eventually_mem_intrinsicInterior_of_mem_coneSpan
          ((continuous_stableRight hst dsum).comp hγ_cont)
          (fun t ↦ stableRight_mem_coneSpan hst dsum (γ t)) hx₂))
      exact ⟨δ, hδ_pos, fun _ t ht ↦ (nonempty_shifted_inter_iff_stable hst dsum (γ t)).mpr
        ⟨intrinsicInterior_subset (hδ t ht).1, intrinsicInterior_subset (hδ t ht).2⟩⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hq⟩
  choose δ_out hδ_out_pos hδ_out using hex_out
  choose δ_int hδ_int_pos hδ_int using hex_int
  let δ := min δ₀ (min (min δ_L δ_R) (min (finsetInfPos AllPairs δ_out)
    (finsetInfPos AllPairs δ_int)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (lt_min hδ_L_pos hδ_R_pos)
    (lt_min (finsetInfPos_pos fun q _ ↦ hδ_out_pos q) (finsetInfPos_pos fun q _ ↦ hδ_int_pos q)))
  have hpair_eq : ∀ t₁ ∈ Set.Ioo (t₀ - δ) t₀, ∀ t₂ ∈ Set.Ioo t₀ (t₀ + δ),
      F₁.transversalInterDeg F₂ (γ t₁) = F₁.transversalInterDeg F₂ (γ t₂) := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := mem_ball_iff_Ioo.mpr ⟨ht₁.1, by linarith [ht₁.2]⟩
    have ht₂_ball : t₂ ∈ Metric.ball t₀ δ := mem_ball_iff_Ioo.mpr ⟨by linarith [ht₂.1], ht₂.2⟩
    have hT₁ := hδ₀_trans t₁ (Metric.ball_subset_ball (min_le_left _ _) ht₁_ball) ht₁.2.ne
    have hT₂ := hδ₀_trans t₂ (Metric.ball_subset_ball (min_le_left _ _) ht₂_ball) ht₂.1.ne'
    have hdeg_split : ∀ (t : ℝ) (hT : F₁.IsTransversalShift F₂ (γ t)),
        F₁.transversalInterDeg F₂ (γ t) =
          (∑ q ∈ filterPairs AllPairs (fun q ↦ isOutPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
              pairAct (γ t) q), pairTerm F₁ F₂ q) +
          (∑ q ∈ filterPairs AllPairs (fun q ↦ isIntPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
              pairAct (γ t) q), pairTerm F₁ F₂ q) +
          (∑ q ∈ filterPairs AllPairs (fun q ↦ isLeftPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
              pairAct (γ t) q), pairTerm F₁ F₂ q) +
          (∑ q ∈ filterPairs AllPairs (fun q ↦ isRightPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
              pairAct (γ t) q), pairTerm F₁ F₂ q) := fun t hT ↦ by
      rw [transversalInterDeg_eq_sum_pairs hT]
      change (∑ q ∈ AllPairs.filter (pairAct (γ t)), pairTerm F₁ F₂ q) = _
      rw [Finset.sum_filter, sum_filterPairs, sum_filterPairs, sum_filterPairs, sum_filterPairs,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rcases Finset.mem_product.mp hq with ⟨h₁, h₂⟩
      by_cases hact : pairAct (γ t) q
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hact hnot)]
        rcases hact with ⟨p, hp₁, hp₂⟩
        obtain ⟨_, _, hst, _⟩ := hF₁.mem_intrinsicInterior_of_isTransversalShift hF₂ hdim hT
          h₁ h₂ (mem_shifted_cone_iff.mp hp₁) hp₂
        exact (pairTerm_eq_four_cases hF₁ hF₂ hdim (γ t₀) (γ t) h₁ h₂ hst ⟨p, hp₁, hp₂⟩
          (isBothBdryPair_false hF₁ hF₂ hdim hH₀_dim hγ₀_wall q)).symm
      · simp only [iteProp_eq_ite, isOutPair, isIntPair, isLeftPair, isRightPair, hact,
          and_false, ite_false, add_zero]
    have hout_zero : ∀ t ∈ Metric.ball t₀ δ,
        (∑ q ∈ filterPairs AllPairs (fun q ↦ isOutPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
          pairAct (γ t) q), pairTerm F₁ F₂ q) = 0 := fun t ht ↦
      Finset.sum_eq_zero fun q hq ↦ by
        rcases mem_filterPairs.mp hq with ⟨hqS, hout, hact⟩
        exact absurd hact (hδ_out q hout t (Metric.ball_subset_ball ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_left _ _).trans (finsetInfPos_le hqS)))) ht))
    have hint_const : ∀ t ∈ Metric.ball t₀ δ,
        (∑ q ∈ filterPairs AllPairs (fun q ↦ isIntPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
          pairAct (γ t) q), pairTerm F₁ F₂ q) =
        ∑ q ∈ filterPairs AllPairs (isIntPair F₁ F₂ hF₁ hF₂ hdim (γ t₀)), pairTerm F₁ F₂ q :=
      fun t ht ↦ by
        congr 1; ext q; simp only [mem_filterPairs]
        exact ⟨fun ⟨hqS, hint, _⟩ ↦ ⟨hqS, hint⟩, fun ⟨hqS, hint⟩ ↦ ⟨hqS, hint, hδ_int q hint t
          (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (finsetInfPos_le hqS)))) ht)⟩⟩
    have hright_filt : ∀ t : ℝ,
        (∑ q ∈ filterPairs AllPairs (fun q ↦ isRightPair F₁ F₂ hF₁ hF₂ hdim (γ t₀) q ∧
          pairAct (γ t) q), pairTerm F₁ F₂ q) =
        ∑ q ∈ filterPairs (F₂.cones ×ˢ F₁.cones)
          (fun q ↦ isLeftPair F₂ F₁ hF₂ hF₁ (by omega) (-γ t₀) q ∧ pairAct (-γ t) q),
          pairTerm F₂ F₁ q := fun t ↦ by
      refine Finset.sum_bij (fun q _ ↦ q.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_ ?_
      · rintro ⟨σ₁, σ₂⟩ hq
        rcases mem_filterPairs.mp hq with ⟨hqS, hright, p, hp₁, hp₂⟩
        rcases Finset.mem_product.mp hqS with ⟨h₁, h₂⟩
        exact mem_filterPairs.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩,
          (isRightPair_iff_isLeftPair_swap hF₁ hF₂ hdim (γ t₀) σ₁ σ₂).mp hright,
          ⟨p - γ t, mem_shifted_cone_iff.mpr (by simpa [sub_neg_eq_add] using hp₂),
            mem_shifted_cone_iff.mp hp₁⟩⟩
      · rintro ⟨σ₂, σ₁⟩ hq
        rcases mem_filterPairs.mp hq with ⟨hq_prod, hleft, q', hq₂', hq₁'⟩
        rcases Finset.mem_product.mp hq_prod with ⟨h₂, h₁⟩
        exact ⟨(σ₁, σ₂), mem_filterPairs.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩,
          (isRightPair_iff_isLeftPair_swap hF₁ hF₂ hdim (γ t₀) σ₁ σ₂).mpr hleft,
          ⟨q' + γ t, mem_shifted_cone_iff.mpr (by simpa using hq₁'),
            by simpa [sub_neg_eq_add] using mem_shifted_cone_iff.mp hq₂'⟩⟩, rfl⟩
      · rintro ⟨σ₁, σ₂⟩ _; dsimp only [pairTerm, Prod.swap]
        rw [PaperLib.PointedCone.coneLatticeIndex_comm]; ring
    have hδ_le_L : δ ≤ δ_L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_le_R : δ ≤ δ_R :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [hdeg_split t₁ hT₁, hdeg_split t₂ hT₂, hout_zero t₁ ht₁_ball, hout_zero t₂ ht₂_ball,
      hint_const t₁ ht₁_ball, hint_const t₂ ht₂_ball,
      hδ_L t₁ ⟨by linarith [ht₁.1], ht₁.2⟩ t₂ ⟨ht₂.1, by linarith [ht₂.2]⟩,
      hright_filt t₁, hright_filt t₂,
      hδ_R t₁ ⟨by linarith [ht₁.1], ht₁.2⟩ t₂ ⟨ht₂.1, by linarith [ht₂.2]⟩]
  refine ⟨δ, hδ_pos, F₁.transversalInterDeg F₂ (γ (t₀ + δ / 2)), fun t ht hne_t ↦ ?_⟩
  have hbounds := mem_ball_iff_Ioo.mp ht
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · exact hpair_eq t ⟨hbounds.1, hlt⟩ (t₀ + δ / 2) ⟨by linarith, by linarith⟩
  · exact (hpair_eq (t₀ - δ / 2) ⟨by linarith, by linarith⟩ t ⟨hgt, hbounds.2⟩).symm.trans
      (hpair_eq (t₀ - δ / 2) ⟨by linarith, by linarith⟩ (t₀ + δ / 2) ⟨by linarith, by linarith⟩)

end WallCrossing

end WeightedConeComplex
