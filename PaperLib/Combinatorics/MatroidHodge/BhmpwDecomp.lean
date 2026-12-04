module

public import PaperLib.Combinatorics.MatroidHodge.BhmpwPull

/-!
# BHMPW Gysin Pushforward and Intertwining Identities

Builds the BHMPW Gysin pushforward `ψ_G : A^*(B_G) →ₗ[ℝ] A^*(Σ_M)` for each `G : BhmpwIdx M e`,
proves its degree-shift property, and establishes the star and module intertwining identities
`starPull G⁺ (θ a) = ι_G (ρ_G a)` and `θ a * ψ_G y = ψ_G (ρ_G a * y)`.
-/

@[expose] public section

open Finset

namespace Matroid

variable {α : Type} [Finite α] [DecidableEq α]

section BhmpwPushforward

/-- Lift a ray `H` of `M ↾ G` to the ray `H` of `M`. -/
def bhmpwLeftRay (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) : BergmanRay M where
  val := H.val
  isFlat := ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).1
  nonempty := H.nonempty
  ssubset_ground :=
    ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2.trans_ssubset G.ray.ssubset_ground

/-- Lift a ray `H` of `M ↾ G` to the ray `insert e H` of `M`. -/
def bhmpwLeftPlusRay (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) : BergmanRay M where
  val := insert e H.val
  isFlat := by
    have hHG : (H.val : Set α) ⊆ (G.ray.val : Set α) :=
      ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
    have heH : e ∉ (H.val : Set α) := fun h ↦ G.notMem (hHG h)
    have hflat_plus : (M ↾ (G.plus.val : Set α)).IsFlat (insert e (H.val : Set α)) := by
      rw [coloop_isFlat_iff _ G.isColoop_restrict, G.restrict_delete_eq,
        Set.insert_sdiff_self_of_notMem heH]
      refine ⟨?_, H.isFlat⟩
      rw [restrict_ground_eq]
      change insert e (H.val : Set α) ⊆ ((insert e G.ray.val : Finset α) : Set α)
      rw [Finset.coe_insert]; exact Set.insert_subset_insert hHG
    simpa [Finset.coe_insert] using
      ((restrict_isFlat_iff_of_isFlat G.plus.isFlat).mp hflat_plus).1
  nonempty := Finset.insert_nonempty e H.val
  ssubset_ground := by
    have hHG : (H.val : Set α) ⊆ (G.ray.val : Set α) :=
      ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
    have hsub : ((insert e H.val : Finset α) : Set α) ⊆ (G.plus.val : Set α) := by
      change ((insert e H.val : Finset α) : Set α) ⊆ ((insert e G.ray.val : Finset α) : Set α)
      rw [Finset.coe_insert, Finset.coe_insert]; exact Set.insert_subset_insert hHG
    exact hsub.trans_ssubset G.plus.ssubset_ground

/-- Lift a ray `K` of `M ／ G⁺` to the ray `G⁺ ∪ K` of `M`. -/
def bhmpwRightRay (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (K : BergmanRay (M ／ (G.plus.val : Set α))) : BergmanRay M where
  val := G.plus.val ∪ K.val
  isFlat := by
    simpa [Finset.coe_union] using
      ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).1
  nonempty := G.plus.nonempty.mono Finset.subset_union_left
  ssubset_ground := by
    rw [Finset.coe_union]
    have hKsub : (K.val : Set α) ⊆ M.E \ (G.plus.val : Set α) := by
      simpa [contract_ground] using K.subset_ground
    refine ⟨Set.union_subset G.plus.subset_ground (hKsub.trans Set.sdiff_subset), fun hrev ↦ ?_⟩
    obtain ⟨x, hxC, hxK⟩ := Set.exists_of_ssubset K.ssubset_ground
    rw [contract_ground] at hxC
    rcases hrev hxC.1 with hxG | hxK'
    · exact hxC.2 hxG
    · exact hxK hxK'

omit [Finite α] [DecidableEq α] in
@[simp] lemma bhmpwLeftRay_val (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) :
    (bhmpwLeftRay M G H).val = H.val := rfl

omit [Finite α] in
@[simp] lemma bhmpwLeftPlusRay_val (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (H : BergmanRay (M ↾ (G.ray.val : Set α))) :
    (bhmpwLeftPlusRay M G H).val = insert e H.val := rfl

omit [Finite α] in
@[simp] lemma bhmpwRightRay_val (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    (K : BergmanRay (M ／ (G.plus.val : Set α))) :
    (bhmpwRightRay M G K).val = G.plus.val ∪ K.val := rfl

omit [Finite α] in
/-- Every ray strictly below `G⁺` other than `{e}` and `G` comes from `M ↾ G`. -/
private lemma bhmpw_below_classify (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    {F : BergmanRay M} (hFss : F.val ⊂ G.plus.val) (h1 : F.val ≠ {e}) (h2 : F.val ≠ G.ray.val) :
    ∃ H : BergmanRay (M ↾ (G.ray.val : Set α)), H.val = F.val \ {e} ∧
      (F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) := by
  have hFsub : F.val \ {e} ⊆ G.ray.val := fun x hx ↦ by
    obtain ⟨hxF, hxne⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp (hFss.le hxF) with rfl | hxG
    · exact absurd rfl (Finset.notMem_singleton.mp hxne)
    · exact hxG
  have hFne : (F.val \ {e}).Nonempty := by
    by_contra hne'
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne')
    obtain ⟨x, hx⟩ := F.nonempty
    exact h1 (Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hx) ▸ hx)))
  have hFssG : ((F.val \ {e} : Finset α) : Set α) ⊂ (M ↾ (G.ray.val : Set α)).E := by
    rw [restrict_ground_eq]
    refine ⟨Finset.coe_subset.mpr hFsub, fun hrev ↦ ?_⟩
    have hEqS := Finset.Subset.antisymm hFsub (Finset.coe_subset.mp hrev)
    by_cases heF : e ∈ F.val
    · apply hFss.ne; change F.val = insert e G.ray.val
      rw [← hEqS, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
    · apply h2; rw [← hEqS, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
  have hFflatR : (M ↾ (G.ray.val : Set α)).IsFlat ((F.val \ {e} : Finset α) : Set α) := by
    have hfp : (M ↾ (G.plus.val : Set α)).IsFlat (F.val : Set α) :=
      (restrict_isFlat_iff_of_isFlat G.plus.isFlat).mpr ⟨F.isFlat, Finset.coe_subset.mpr hFss.le⟩
    have hfd := ((coloop_isFlat_iff _ G.isColoop_restrict).mp hfp).2
    rw [G.restrict_delete_eq] at hfd; simpa [Finset.coe_sdiff] using hfd
  refine ⟨⟨F.val \ {e}, hFflatR, hFne, hFssG⟩, rfl, ?_⟩
  by_cases heF : e ∈ F.val
  · right; apply BergmanRay.ext; change F.val = insert e (F.val \ {e})
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
  · left; apply BergmanRay.ext; change F.val = F.val \ {e}
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]

/-- Every ray strictly above `G⁺` comes from a ray of `M ／ G⁺`. -/
private def bhmpwAboveRay (M : Matroid α) {e : α} (G : BhmpwIdx M e)
    {F : BergmanRay M} (hFss : G.plus.val ⊂ F.val) :
    BergmanRay (M ／ (G.plus.val : Set α)) where
  val := F.val \ G.plus.val
  isFlat := by
    rw [contract_isFlat_iff_of_isFlat G.plus.isFlat]
    refine ⟨?_, Finset.disjoint_coe.mpr disjoint_sdiff_self_right⟩
    have hEq : (G.plus.val : Set α) ∪ ((F.val \ G.plus.val : Finset α) : Set α) = (F.val : Set α) :=
      by rw [← Finset.coe_union, Finset.union_sdiff_of_subset hFss.le]
    exact hEq ▸ F.isFlat
  nonempty := Finset.sdiff_nonempty.mpr hFss.not_ge
  ssubset_ground := by
    rw [contract_ground, Finset.coe_sdiff]
    refine ⟨Set.sdiff_subset_sdiff_left F.subset_ground, fun hrev ↦ ?_⟩
    have hFE : (F.val : Set α) = M.E := Set.Subset.antisymm F.subset_ground fun x hx ↦
      if hxG : x ∈ (G.plus.val : Set α) then hFss.le hxG else (hrev ⟨hx, hxG⟩).1
    exact F.ssubset_ground.2 hFE.symm.subset

/-- Polynomial evaluation `MvPolynomial →ₐ[ℝ] A^*(Σ_M)` sending `inl H ↦ x_H + x_{insert e H}`
and `inr K ↦ x_{G⁺ ∪ K}`. -/
noncomputable def bhmpwPhi (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) :
    MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α))) ℝ →ₐ[ℝ] (bergmanFan M).ChowRing :=
  MvPolynomial.aeval
    (Sum.elim
      (fun H ↦ (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
        (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H))
      (fun K ↦ (bergmanFan M).rayClass (bhmpwRightRay M G K)))

lemma starPull_bhmpwPhi (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e)
    (p : MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α))) ℝ) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).starPull G.plus (bhmpwPhi M G p) =
      bhmpwIota M G (Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal p) := by
  dsimp only
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ↾ (G.plus.val : Set α)).Loopless := restr_is_loopless M G.plus.subset_ground
  let _ : ((M ↾ (G.plus.val : Set α)) ＼ {e}).Loopless :=
    coloop_delete_loopless (M ↾ (G.plus.val : Set α))
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  have hEq : ((bergmanFan M).starPull G.plus).comp (bhmpwPhi M G) =
      (bhmpwIota M G).comp (Ideal.Quotient.mkₐ ℝ (bhmpwBaseFan M G).chowIdeal) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, bhmpwPhi, MvPolynomial.aeval_X]
    change (bergmanFan M).starPull G.plus _ = bhmpwIota M G ((bhmpwBaseFan M G).rayClass v)
    let starIso := bergmanFanStarIso M G.plus
    let eqIso := bergmanFanEqIso G.restrict_delete_eq
    cases v with
    | inl H =>
      simp only [Sum.elim_inl, map_add]
      change _ = starIso.symm.chowEquiv
        (SimplicialFan.prodMap _ _ ((bhmpwBaseFan M G).rayClass (Sum.inl H)))
      rw [SimplicialFan.prodMap_rayClass_inl, AlgHom.comp_apply]
      let H' : BergmanRay ((M ↾ (G.plus.val : Set α)) ＼ {e}) := eqIso.toEquiv.symm H
      have hH'_val : H'.val = H.val := by
        have h := bergmanFanEqIso_toEquiv_val G.restrict_delete_eq H'
        rw [Equiv.apply_symm_apply] at h; exact h.symm
      have hEq1 : eqIso.symm.chowEquiv ((bergmanFan (M ↾ (G.ray.val : Set α))).rayClass H) =
          (bergmanFan ((M ↾ (G.plus.val : Set α)) ＼ {e})).rayClass H' :=
        eqIso.symm.chowEquiv_rayClass H
      change _ = starIso.symm.chowEquiv (SimplicialFan.prodInlHom _ _
        (coloopPull (M ↾ (G.plus.val : Set α)) G.isColoop_restrict (eqIso.symm.chowEquiv _)))
      rw [hEq1, coloopPull_rayClass, map_add, SimplicialFan.prodInlHom_rayClass,
        SimplicialFan.prodInlHom_rayClass, map_add, starIso.symm.chowEquiv_rayClass,
        starIso.symm.chowEquiv_rayClass]
      have hL : (bergmanFan M).starPull G.plus ((bergmanFan M).rayClass (bhmpwLeftRay M G H)) =
          ((bergmanFan M).star G.plus).rayClass
            (starIso.toEquiv.symm (Sum.inl (coloopRayLeft _ G.isColoop_restrict H'))) := by
        have hEqW : (starIso.toEquiv.symm
            (Sum.inl (coloopRayLeft _ G.isColoop_restrict H'))).1 = bhmpwLeftRay M G H := by
          apply BergmanRay.ext
          exact hH'_val
        rw [← hEqW, (bergmanFan M).starPull_rayClass_of_mem G.plus]
      have hR : (bergmanFan M).starPull G.plus ((bergmanFan M).rayClass (bhmpwLeftPlusRay M G H)) =
          ((bergmanFan M).star G.plus).rayClass
            (starIso.toEquiv.symm (Sum.inl (coloopRayRight _ G.isColoop_restrict H'))) := by
        have hEqW : (starIso.toEquiv.symm
            (Sum.inl (coloopRayRight _ G.isColoop_restrict H'))).1 = bhmpwLeftPlusRay M G H := by
          apply BergmanRay.ext
          change insert e H'.val = insert e H.val
          rw [hH'_val]
        rw [← hEqW, (bergmanFan M).starPull_rayClass_of_mem G.plus]
      rw [hL, hR]; rfl
    | inr K =>
      simp only [Sum.elim_inr]
      change _ = starIso.symm.chowEquiv
        (SimplicialFan.prodMap _ _ ((bhmpwBaseFan M G).rayClass (Sum.inr K)))
      rw [SimplicialFan.prodMap_rayClass_inr, AlgHom.id_apply, SimplicialFan.prodInrHom_rayClass,
        starIso.symm.chowEquiv_rayClass]
      have hEqW : (starIso.toEquiv.symm (Sum.inr K)).1 = bhmpwRightRay M G K := by
        apply BergmanRay.ext; rfl
      rw [← hEqW, (bergmanFan M).starPull_rayClass_of_mem G.plus]; rfl
  exact AlgHom.congr_fun hEq p

/-- The BHMPW Gysin pushforward `ψ_G : A^*(B_G) →ₗ[ℝ] A^*(Σ_M)` sending
`y ↦ x_{G⁺} * Φ_G(y)`. -/
noncomputable def bhmpwPsi (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bhmpwBaseFan M G).ChowRing →ₗ[ℝ] (bergmanFan M).ChowRing :=
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let J : Ideal (bergmanFan M).ChowRing :=
    { carrier := {a | (bergmanFan M).rayClass G.plus * a = 0}
      add_mem' := fun ha hb ↦ by change _ * (_ + _) = 0; rw [mul_add, ha, hb, add_zero]
      zero_mem' := mul_zero _
      smul_mem' := fun c _ h ↦ by change _ * (c * _) = 0; rw [mul_left_comm, h, mul_zero] }
  let mkJ : (bergmanFan M).ChowRing →ₐ[ℝ] (bergmanFan M).ChowRing ⧸ J := Ideal.Quotient.mkₐ ℝ J
  have hsr : ∀ τ, τ ∉ (bhmpwBaseFan M G).cones →
      ∏ v ∈ τ, mkJ (bhmpwPhi M G (MvPolynomial.X v)) = 0 := fun τ hτ ↦ by
      rw [← map_prod]; refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      change (bergmanFan M).rayClass G.plus * ∏ v ∈ τ, bhmpwPhi M G (MvPolynomial.X v) = 0
      rw [SimplicialFan.mem_prod_cones_iff, not_and_or] at hτ
      rcases hτ with hL | hR
      · rw [mem_bergmanFan_cones_iff] at hL
        change ¬(∀ A ∈ SimplicialFan.leftPart τ, ∀ B ∈ SimplicialFan.leftPart τ,
          A.val ⊆ B.val ∨ B.val ⊆ A.val) at hL
        push Not at hL
        obtain ⟨H₁, hH₁, H₂, hH₂, h12, h21⟩ := hL
        have hne : H₁ ≠ H₂ := fun h ↦ h12 (h ▸ Subset.rfl)
        have hnotPair : ∀ (A B : BergmanRay M),
            (A = bhmpwLeftRay M G H₁ ∨ A = bhmpwLeftPlusRay M G H₁) →
            (B = bhmpwLeftRay M G H₂ ∨ B = bhmpwLeftPlusRay M G H₂) →
            (bergmanFan M).rayClass A * (bergmanFan M).rayClass B = 0 := by
          intro A B hA hB
          have he1 : e ∉ H₁.val := fun h ↦ G.notMem
            (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H₁.isFlat).2 h)
          have he2 : e ∉ H₂.val := fun h ↦ G.notMem
            (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H₂.isFlat).2 h)
          have hsubA : A.val \ {e} = H₁.val := by
            rcases hA with rfl | rfl
            · rw [Finset.sdiff_singleton_eq_erase]; exact Finset.erase_eq_of_notMem he1
            · change insert e H₁.val \ {e} = H₁.val
              rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert he1]
          have hsubB : B.val \ {e} = H₂.val := by
            rcases hB with rfl | rfl
            · rw [Finset.sdiff_singleton_eq_erase]; exact Finset.erase_eq_of_notMem he2
            · change insert e H₂.val \ {e} = H₂.val
              rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert he2]
          have hABne : A ≠ B := fun h ↦
            hne (BergmanRay.ext (hsubA.symm.trans ((congrArg (·.val \ {e}) h).trans hsubB)))
          have hnot2 : ({A, B} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
            rw [mem_bergmanFan_cones_iff]
            intro hch
            rcases hch A (by simp) B (by simp) with hAB | hBA
            · exact h12 (hsubA ▸ hsubB ▸ Finset.sdiff_subset_sdiff hAB Subset.rfl)
            · exact h21 (hsubA ▸ hsubB ▸ Finset.sdiff_subset_sdiff hBA Subset.rfl)
          have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hABne] at h0
        have h1m : (Sum.inl H₁ : _ ⊕ _) ∈ τ := SimplicialFan.mem_leftPart.mp hH₁
        have h2m : (Sum.inl H₂ : _ ⊕ _) ∈ τ.erase (Sum.inl H₁) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (Sum.inl.inj h).symm, SimplicialFan.mem_leftPart.mp hH₂⟩
        rw [← Finset.mul_prod_erase _ _ h1m, ← Finset.mul_prod_erase _ _ h2m,
          ← mul_assoc (bhmpwPhi M G _)]
        have hp : bhmpwPhi M G (MvPolynomial.X (Sum.inl H₁)) *
            bhmpwPhi M G (MvPolynomial.X (Sum.inl H₂)) = 0 := by
          simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inl]
          rw [add_mul, mul_add, mul_add,
            hnotPair _ _ (Or.inl rfl) (Or.inl rfl), hnotPair _ _ (Or.inl rfl) (Or.inr rfl),
            hnotPair _ _ (Or.inr rfl) (Or.inl rfl), hnotPair _ _ (Or.inr rfl) (Or.inr rfl)]
          ring
        rw [hp, zero_mul, mul_zero]
      · rw [mem_bergmanFan_cones_iff] at hR
        change ¬(∀ A ∈ SimplicialFan.rightPart τ, ∀ B ∈ SimplicialFan.rightPart τ,
          A.val ⊆ B.val ∨ B.val ⊆ A.val) at hR
        push Not at hR
        obtain ⟨K₁, hK₁, K₂, hK₂, h12, h21⟩ := hR
        have hne : K₁ ≠ K₂ := fun h ↦ h12 (h ▸ Subset.rfl)
        have hdj1 : Disjoint G.plus.val K₁.val :=
          Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K₁.isFlat).2
        have hdj2 : Disjoint G.plus.val K₂.val :=
          Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K₂.isFlat).2
        have hRne : bhmpwRightRay M G K₁ ≠ bhmpwRightRay M G K₂ := fun h ↦ by
          have hEq : G.plus.val ∪ K₁.val = G.plus.val ∪ K₂.val :=
            congrArg (fun R : BergmanRay M ↦ R.val) h
          have hs := congrArg (fun s ↦ s \ G.plus.val) hEq
          rw [Finset.union_sdiff_cancel_left hdj1, Finset.union_sdiff_cancel_left hdj2] at hs
          exact hne (BergmanRay.ext hs)
        have hnot2 : ({bhmpwRightRay M G K₁, bhmpwRightRay M G K₂} : Finset (BergmanRay M)) ∉
            (bergmanFan M).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch (bhmpwRightRay M G K₁) (by simp) (bhmpwRightRay M G K₂) (by simp) with
              hAB | hBA
          · exact h12 (by
              have := Finset.sdiff_subset_sdiff hAB (Subset.rfl : G.plus.val ⊆ G.plus.val)
              rwa [bhmpwRightRay_val, bhmpwRightRay_val, Finset.union_sdiff_cancel_left hdj1,
                Finset.union_sdiff_cancel_left hdj2] at this)
          · exact h21 (by
              have := Finset.sdiff_subset_sdiff hBA (Subset.rfl : G.plus.val ⊆ G.plus.val)
              rwa [bhmpwRightRay_val, bhmpwRightRay_val, Finset.union_sdiff_cancel_left hdj1,
                Finset.union_sdiff_cancel_left hdj2] at this)
        have hp : bhmpwPhi M G (MvPolynomial.X (Sum.inr K₁)) *
            bhmpwPhi M G (MvPolynomial.X (Sum.inr K₂)) = 0 := by
          simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inr]
          have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hRne] at h0
        have h1m : (Sum.inr K₁ : _ ⊕ _) ∈ τ := SimplicialFan.mem_rightPart.mp hK₁
        have h2m : (Sum.inr K₂ : _ ⊕ _) ∈ τ.erase (Sum.inr K₁) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (Sum.inr.inj h).symm,
            SimplicialFan.mem_rightPart.mp hK₂⟩
        rw [← Finset.mul_prod_erase _ _ h1m, ← Finset.mul_prod_erase _ _ h2m,
          ← mul_assoc (bhmpwPhi M G _), hp, zero_mul, mul_zero]
  have hlin : ∀ f, f ∈ (bhmpwBaseFan M G).linForms →
      ∑ v, f v • mkJ (bhmpwPhi M G (MvPolynomial.X v)) = 0 := fun f hf ↦ by
      have hsum : ∑ v, f v • mkJ (bhmpwPhi M G (MvPolynomial.X v)) =
          mkJ (bhmpwPhi M G (∑ v, MvPolynomial.C (f v) * MvPolynomial.X v)) := by
        simp [map_sum, map_mul, Algebra.smul_def]
      rw [hsum]; refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      change (bergmanFan M).rayClass G.plus *
        bhmpwPhi M G (∑ v, MvPolynomial.C (f v) * MvPolynomial.X v) = 0
      rw [SimplicialFan.mem_prod_linForms_iff, mem_bergmanFan_linForms_iff,
        mem_bergmanFan_linForms_iff] at hf
      obtain ⟨⟨c₁, hc₁_sum, hc₁_eq⟩, ⟨c₂, hc₂_sum, hc₂_eq⟩⟩ := hf
      have hgL : groundFinset (M ↾ (G.ray.val : Set α)) = G.ray.val := by
        ext i; simp [mem_groundFinset, restrict_ground_eq]
      have hgR : groundFinset (M ／ (G.plus.val : Set α)) = groundFinset M \ G.plus.val := by
        ext i; simp [mem_groundFinset, contract_ground]
      rw [hgL] at hc₁_sum; rw [hgR] at hc₂_sum
      let cM : α → ℝ := fun i ↦ if i ∈ G.ray.val then c₁ i else if i ∈ G.plus.val then 0 else c₂ i
      have hcM_sum : ∑ i ∈ groundFinset M, cM i = 0 := by
        rw [← Finset.sum_sdiff G.plus.val_subset_groundFinset]
        have h1 : ∑ i ∈ groundFinset M \ G.plus.val, cM i =
            ∑ i ∈ groundFinset M \ G.plus.val, c₂ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hnotP : i ∉ G.plus.val := (Finset.mem_sdiff.mp hi).2
            have hnotG : i ∉ G.ray.val := fun h ↦ hnotP (Finset.mem_insert_of_mem h)
            simp [cM, hnotP, hnotG]
        have h2 : ∑ i ∈ G.plus.val, cM i = ∑ i ∈ G.ray.val, c₁ i := by
          change ∑ i ∈ insert e G.ray.val, cM i = _
          rw [Finset.sum_insert G.notMem]
          have heP : e ∈ G.plus.val := Finset.mem_insert_self e _
          simp only [cM, G.notMem, heP, ↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        rw [h1, h2, hc₁_sum, hc₂_sum, add_zero]
      have hrel := congrArg ((bergmanFan M).rayClass G.plus * ·)
        ((bergmanFan M).sum_smul_rayClass_eq_zero (⟨cM, hcM_sum, fun _ ↦ rfl⟩ :
          (fun F : BergmanRay M ↦ ∑ i ∈ F.val, cM i) ∈ (bergmanFan M).linForms))
      rw [mul_zero, Finset.mul_sum] at hrel
      rw [map_sum, Fintype.sum_sum_type, mul_add, ← hrel]
      have hterm : ∀ F : BergmanRay M,
          (bergmanFan M).rayClass G.plus * ((∑ i ∈ F.val, cM i) • (bergmanFan M).rayClass F) =
          if F.val ⊂ G.plus.val ∨ G.plus.val ⊂ F.val then
            (∑ i ∈ F.val, cM i) • ((bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass F)
          else 0 := fun F ↦ by
        rw [mul_smul_comm]
        split_ifs with hcmp
        · rfl
        · push Not at hcmp
          by_cases hEq : F = G.plus
          · subst hEq
            have h0 : ∑ i ∈ G.plus.val, cM i = 0 := by
              change ∑ i ∈ insert e G.ray.val, cM i = 0
              rw [Finset.sum_insert G.notMem]
              have heP : e ∈ G.plus.val := Finset.mem_insert_self e _
              simp only [cM, G.notMem, heP, ↓reduceIte, zero_add]
              rw [← hc₁_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
            rw [h0, zero_smul]
          · have hnot2 : ({G.plus, F} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
              rw [mem_bergmanFan_cones_iff]
              intro hch
              rcases hch G.plus (by simp) F (by simp) with hsub | hsub
              · exact hcmp.2 (lt_of_le_of_ne hsub (fun h ↦ hEq (BergmanRay.ext h.symm)))
              · exact hcmp.1 (lt_of_le_of_ne hsub (fun h ↦ hEq (BergmanRay.ext h)))
            have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
            rw [SimplicialFan.coneMonomial_def, Finset.prod_pair (Ne.symm hEq)] at h0
            rw [h0, smul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      let S_below := Finset.univ.filter fun F : BergmanRay M ↦ F.val ⊂ G.plus.val
      let S_above := Finset.univ.filter fun F : BergmanRay M ↦ G.plus.val ⊂ F.val
      have hdisj : Disjoint S_below S_above := Finset.disjoint_left.mpr fun F h1 h2 ↦
        (Finset.mem_filter.mp h1).2.asymm (Finset.mem_filter.mp h2).2
      have hunion : (Finset.univ.filter fun F : BergmanRay M ↦
          F.val ⊂ G.plus.val ∨ G.plus.val ⊂ F.val) = S_below ∪ S_above := by
        ext F; simp [S_below, S_above]
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · -- Below `G⁺`
        rw [Finset.mul_sum]
        have hLHS : ∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
            (bergmanFan M).rayClass G.plus * bhmpwPhi M G
              (MvPolynomial.C (f (Sum.inl H)) * MvPolynomial.X (Sum.inl H)) =
            ∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              (∑ i ∈ H.val, c₁ i) • ((bergmanFan M).rayClass G.plus *
                (bergmanFan M).rayClass (bhmpwLeftRay M G H)) +
            ∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              (∑ i ∈ H.val, c₁ i) • ((bergmanFan M).rayClass G.plus *
                (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          simp only [bhmpwPhi, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add,
            show f (Sum.inl H) = (f ∘ Sum.inl) H from rfl, hc₁_eq H]
        rw [hLHS]
        let SL := Finset.univ.image (bhmpwLeftRay M G)
        let SR := Finset.univ.image (bhmpwLeftPlusRay M G)
        have hdjLR : Disjoint SL SR := Finset.disjoint_left.mpr fun F hL hR ↦ by
          obtain ⟨H₁, _, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨H₂, _, hEq⟩ := Finset.mem_image.mp hR
          have he1 : e ∈ H₁.val :=
            (congrArg (fun R : BergmanRay M ↦ R.val) hEq) ▸ Finset.mem_insert_self e _
          exact G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H₁.isFlat).2 he1)
        have hsub_below : SL ∪ SR ⊆ S_below := by
          intro F hF
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hF with hL | hR
          · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hL
            have hHG : H.val ⊆ G.ray.val :=
              Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
            exact lt_of_le_of_ne (hHG.trans (Finset.subset_insert e G.ray.val))
              (fun hEq ↦ G.notMem (hHG (hEq.symm ▸ Finset.mem_insert_self e _)))
          · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hR
            have hHss : H.val ⊂ G.ray.val := by
              have h := H.ssubset_ground
              rw [restrict_ground_eq] at h; exact Finset.coe_ssubset.mp h
            refine lt_of_le_of_ne (Finset.insert_subset_insert e hHss.le) fun hEq ↦ ?_
            have heH : e ∉ H.val := fun h ↦ G.notMem (hHss.le h)
            have hs : (insert e H.val).erase e = (insert e G.ray.val).erase e :=
              congrArg (fun s ↦ s.erase e) hEq
            rw [Finset.erase_insert heH, Finset.erase_insert G.notMem] at hs
            exact hHss.ne hs
        rw [← Finset.sum_subset hsub_below, Finset.sum_union hdjLR]
        · have hinjL : Function.Injective (bhmpwLeftRay M G) := fun _ _ h ↦
            BergmanRay.ext (congrArg (fun R : BergmanRay M ↦ R.val) h)
          have hinjR : Function.Injective (bhmpwLeftPlusRay M G) := fun H₁ H₂ h ↦ by
            have he1 : e ∉ H₁.val := fun hm ↦
              G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H₁.isFlat).2 hm)
            have he2 : e ∉ H₂.val := fun hm ↦
              G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H₂.isFlat).2 hm)
            have hs := congrArg (fun R : BergmanRay M ↦ R.val.erase e) h
            change (insert e H₁.val).erase e = (insert e H₂.val).erase e at hs
            rw [Finset.erase_insert he1, Finset.erase_insert he2] at hs
            exact BergmanRay.ext hs
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjL h),
            Finset.sum_image (fun _ _ _ _ h ↦ hinjR h)]
          congr 1
          · refine Finset.sum_congr rfl fun H _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiG : i ∈ G.ray.val :=
              ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hi
            simp [cM, hiG]
          · refine Finset.sum_congr rfl fun H _ ↦ ?_
            congr 1
            have heH : e ∉ H.val := fun hm ↦
              G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hm)
            change ∑ i ∈ H.val, c₁ i = ∑ i ∈ insert e H.val, cM i
            rw [Finset.sum_insert heH]
            have heP : e ∈ G.plus.val := Finset.mem_insert_self e _
            simp only [cM, G.notMem, heP, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiG : i ∈ G.ray.val :=
              ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hi
            simp [hiG]
        · intro F hF hFnot
          have hFss : F.val ⊂ G.plus.val := (Finset.mem_filter.mp hF).2
          rw [Finset.mem_union] at hFnot; push Not at hFnot
          have hzero : ∑ i ∈ F.val, cM i = 0 := by
            by_cases h1 : F.val = {e}
            · have heP : e ∈ G.plus.val := Finset.mem_insert_self e _
              simp [h1, cM, G.notMem, heP]
            · by_cases h2 : F.val = G.ray.val
              · rw [h2, ← hc₁_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [cM, hi]
              · exfalso
                obtain ⟨H, _, hEq | hEq⟩ := bhmpw_below_classify M G hFss h1 h2
                · exact hFnot.1 (Finset.mem_image.mpr ⟨H, Finset.mem_univ _, hEq.symm⟩)
                · exact hFnot.2 (Finset.mem_image.mpr ⟨H, Finset.mem_univ _, hEq.symm⟩)
          rw [hzero, zero_smul]
      · -- Above `G⁺`
        rw [Finset.mul_sum]
        have hbij_above : S_above = Finset.univ.image (bhmpwRightRay M G) := by
          ext F
          simp only [S_above, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hFss
            exact ⟨bhmpwAboveRay M G hFss, BergmanRay.ext (Finset.union_sdiff_of_subset hFss.le)⟩
          · rintro ⟨K, rfl⟩
            have hdj : Disjoint G.plus.val K.val :=
              Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
            obtain ⟨x, hx⟩ := K.nonempty
            exact lt_of_le_of_ne Finset.subset_union_left fun hEq ↦
              Finset.disjoint_left.mp hdj (hEq ▸ Finset.mem_union_right G.plus.val hx) hx
        have hinjR : Function.Injective (bhmpwRightRay M G) := fun K₁ K₂ h ↦ by
          have hdj1 : Disjoint G.plus.val K₁.val :=
            Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K₁.isFlat).2
          have hdj2 : Disjoint G.plus.val K₂.val :=
            Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K₂.isFlat).2
          have hs := congrArg (fun R : BergmanRay M ↦ R.val \ G.plus.val) h
          change (G.plus.val ∪ K₁.val) \ G.plus.val = (G.plus.val ∪ K₂.val) \ G.plus.val at hs
          rw [Finset.union_sdiff_cancel_left hdj1, Finset.union_sdiff_cancel_left hdj2] at hs
          exact BergmanRay.ext hs
        rw [hbij_above, Finset.sum_image (fun _ _ _ _ h ↦ hinjR h)]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        simp only [bhmpwPhi, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inr,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
          show f (Sum.inr K) = (f ∘ Sum.inr) K from rfl, hc₂_eq K]
        congr 1
        have hdj : Disjoint G.plus.val K.val :=
          Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
        change ∑ i ∈ K.val, c₂ i = ∑ i ∈ G.plus.val ∪ K.val, cM i
        rw [Finset.sum_union hdj]
        have hG0 : ∑ i ∈ G.plus.val, cM i = 0 := by
          change ∑ i ∈ insert e G.ray.val, cM i = 0
          rw [Finset.sum_insert G.notMem]
          have heP : e ∈ G.plus.val := Finset.mem_insert_self e _
          simp only [cM, G.notMem, heP, ↓reduceIte, zero_add]
          rw [← hc₁_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        rw [hG0, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnotP : i ∉ G.plus.val := Finset.disjoint_right.mp hdj hi
        have hnotG : i ∉ G.ray.val := fun h ↦ hnotP (Finset.mem_insert_of_mem h)
        simp [cM, hnotP, hnotG]
  have hann : ∀ {p}, p ∈ (bhmpwBaseFan M G).chowIdeal →
      (bergmanFan M).rayClass G.plus * bhmpwPhi M G p = 0 := fun {p} hp ↦ by
    let ψ := (bhmpwBaseFan M G).liftChowHom
      (fun v ↦ mkJ (bhmpwPhi M G (MvPolynomial.X v))) hsr hlin
    have hcomp : ψ.comp (Ideal.Quotient.mkₐ ℝ (bhmpwBaseFan M G).chowIdeal) =
        mkJ.comp (bhmpwPhi M G) :=
      MvPolynomial.algHom_ext fun v ↦ by
        simp only [AlgHom.comp_apply]
        exact (bhmpwBaseFan M G).liftChowHom_rayClass _ hsr hlin v
    have h0 : mkJ (bhmpwPhi M G p) = 0 := by
      have h := AlgHom.congr_fun hcomp p
      simp only [AlgHom.comp_apply] at h
      rw [← h]; change ψ (Ideal.Quotient.mk _ p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  { toFun := fun x ↦ Quotient.liftOn' x
      (fun p ↦ (bergmanFan M).rayClass G.plus * bhmpwPhi M G p)
      (fun p q h ↦ by
        have h0 : _ * bhmpwPhi M G (p - q) = 0 := hann (Ideal.Quotient.eq.mp (Quotient.sound' h))
        rwa [map_sub, mul_sub, sub_eq_zero] at h0)
    map_add' := fun x y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_add (Ideal.Quotient.mk _)]
      change _ * bhmpwPhi M G (p + q) = _ * bhmpwPhi M G p + _ * bhmpwPhi M G q
      rw [map_add, mul_add]
    map_smul' := fun r x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsm : r • Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal p =
          Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal (r • p) :=
        (map_smul (Ideal.Quotient.mkₐ ℝ (bhmpwBaseFan M G).chowIdeal) r p).symm
      rw [hsm, RingHom.id_apply]
      change _ * bhmpwPhi M G (r • p) = r • (_ * bhmpwPhi M G p)
      rw [map_smul, mul_smul_comm] }

lemma bhmpwPsi_quot (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e)
    (p : MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α))) ℝ) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwPsi M G (Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal p) =
      (bergmanFan M).rayClass G.plus * bhmpwPhi M G p := by
  dsimp only; rfl

lemma bhmpwPsi_mem_piece (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) {m : ℕ}
    {y : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y ∈ (bhmpwBaseFan M G).piece m) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwPsi M G y ∈ (bergmanFan M).piece (m + 1) := by
  dsimp only at y hy ⊢
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  rw [(bhmpwBaseFan M G).piece_eq_span_coneMonomial] at hy
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
  rw [hEq, SimplicialFan.coneMonomial_def]
  have hcm : (∏ v ∈ σ, (bhmpwBaseFan M G).rayClass v) =
      Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal (∏ v ∈ σ, MvPolynomial.X v) := by
    rw [map_prod]; rfl
  rw [hcm, bhmpwPsi_quot, map_prod]
  have hprod : ∀ (s : Finset _), (∏ v ∈ s, bhmpwPhi M G (MvPolynomial.X v)) ∈
      (bergmanFan M).piece s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using SetLike.GradedOne.one_mem
    | cons v s hv ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_comm]
      have hv1 : bhmpwPhi M G (MvPolynomial.X v) ∈ (bergmanFan M).piece 1 := by
        cases v with
        | inl H =>
          simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inl]
          exact ((bergmanFan M).piece 1).add_mem ((bergmanFan M).rayClass_mem_one _)
            ((bergmanFan M).rayClass_mem_one _)
        | inr K =>
          simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inr]
          exact (bergmanFan M).rayClass_mem_one _
      exact SetLike.GradedMul.mul_mem hv1 ih
  rw [add_comm]
  exact SetLike.GradedMul.mul_mem ((bergmanFan M).rayClass_mem_one G.plus)
    (hcard ▸ hprod σ)

/-- Key generator lemma: for every ray `Q` of `M ＼ {e}`, there is a polynomial `r_Q` over `B_G`
lifting `ρ_G(x_Q)` such that `θ(x_Q) * x_{G⁺} = x_{G⁺} * Φ_G(r_Q)` and
`starPull G⁺ (θ(x_Q)) = ι_G(ρ_G(x_Q))`. -/
private lemma bhmpw_generator_intertwine (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) (Q : BergmanRay (M ＼ {e})) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    ∃ r : MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
        BergmanRay (M ／ (G.plus.val : Set α))) ℝ,
      Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal r =
        bhmpwRho M heE hne G ((bergmanFan (M ＼ {e})).rayClass Q) ∧
      bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass Q) * (bergmanFan M).rayClass G.plus =
        (bergmanFan M).rayClass G.plus * bhmpwPhi M G r ∧
      (bergmanFan M).starPull G.plus (bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass Q)) =
        bhmpwIota M G (Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal r) := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α)).Loopless :=
    restr_is_loopless (M ＼ {e}) (G.delRay heE hne).subset_ground
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let G_N := G.delRay heE hne
  let eqIso := bergmanFanEqIso (G.del_restrict_eq heE hne)
  let starIsoN := bergmanFanStarIso (M ＼ {e}) G_N
  by_cases hQG : Q = G_N
  · -- Case `Q = G_N`: use `c(i₀) = 1`, `c(j₀) = -1` with `i₀ ∈ G`, `j₀ ∈ M.E \ G⁺`.
    subst hQG
    obtain ⟨i₀, hi₀⟩ := G.ray.nonempty
    obtain ⟨j₀, hj₀E, hj₀G⟩ := Set.exists_of_ssubset G.plus.ssubset_ground
    have hi₀E : i₀ ∈ groundFinset M := G.ray.val_subset_groundFinset hi₀
    have hj₀Em : j₀ ∈ groundFinset M := mem_groundFinset.mpr hj₀E
    have hi₀N : i₀ ∈ groundFinset (M ＼ {e}) := G_N.val_subset_groundFinset hi₀
    have hj₀ne : j₀ ≠ e := fun h ↦ hj₀G (by rw [h]; exact Finset.mem_insert_self e _)
    have hj₀N : j₀ ∈ groundFinset (M ＼ {e}) := by
      rw [mem_groundFinset, delete_ground]; exact ⟨hj₀E, hj₀ne⟩
    have hj₀notG : j₀ ∉ G.ray.val := fun h ↦ hj₀G (Finset.mem_insert_of_mem h)
    let c : α → ℝ := fun i ↦ (if i = i₀ then 1 else 0) - (if i = j₀ then 1 else 0)
    let r : MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
        BergmanRay (M ／ (G.plus.val : Set α))) ℝ :=
      -(∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
          if i₀ ∈ H.val then MvPolynomial.X (Sum.inl H) else 0) -
       (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
          if j₀ ∉ K.val then MvPolynomial.X (Sum.inr K) else 0)
    have hfN : (fun R : BergmanRay (M ＼ {e}) ↦ ∑ i ∈ R.val, c i) ∈
        (bergmanFan (M ＼ {e})).linForms := ⟨c, by simp [c, hi₀N, hj₀N], fun _ ↦ rfl⟩
    have hfN1 : ∑ i ∈ G_N.val, c i = 1 := by
      change ∑ i ∈ G.ray.val, c i = 1
      simp [c, Finset.sum_sub_distrib, hi₀, hj₀notG]
    have hpull_G : bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass G_N) =
        (bergmanFan M).rayClass G.ray + (bergmanFan M).rayClass G.plus := by
      rw [bhmpwPull_rayClass]
      have hsub : ({G.ray, G.plus} : Finset (BergmanRay M)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have hneGP : G.ray ≠ G.plus := fun h ↦
          G.notMem (congrArg (fun R : BergmanRay M ↦ R.val) h ▸ Finset.mem_insert_self e _)
        rw [Finset.sum_pair hneGP]
        have h1 : G.ray.val \ {e} = G_N.val := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem G.notMem]; rfl
        have h2 : G.plus.val \ {e} = G_N.val := by
          change insert e G.ray.val \ {e} = G.ray.val
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert G.notMem]
        simp [h1, h2]
      · intro F _ hFnot
        rw [Finset.mem_insert, Finset.mem_singleton] at hFnot; push Not at hFnot
        have hneq : F.val \ {e} ≠ G_N.val := fun hEq ↦ by
          by_cases heF : e ∈ F.val
          · apply hFnot.2; apply BergmanRay.ext
            change F.val = insert e G_N.val
            rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
          · apply hFnot.1; apply BergmanRay.ext
            change F.val = G_N.val
            rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
        simp [hneq]
    have hfM : (fun F : BergmanRay M ↦ ∑ i ∈ F.val, c i) ∈ (bergmanFan M).linForms :=
      ⟨c, by simp [c, hi₀E, hj₀Em], fun _ ↦ rfl⟩
    have hfM1 : ∑ i ∈ G.plus.val, c i = 1 := by
      change ∑ i ∈ insert e G.ray.val, c i = 1
      have hi₀P : i₀ ∈ insert e G.ray.val := Finset.mem_insert_of_mem hi₀
      have hj₀P : j₀ ∉ insert e G.ray.val := hj₀G
      simp [c, Finset.sum_sub_distrib, hi₀P, hj₀P]
    have hcoeff_star : ∀ F : BergmanRay M,
        (F.val ⊂ G.plus.val ∨ G.plus.val ⊂ F.val) →
        ∑ i ∈ F.val, c i =
          (if F = G.ray then 1 else 0) +
          (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
            if i₀ ∈ H.val ∧ (F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) then 1 else 0) +
          (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
            if j₀ ∉ K.val ∧ F = bhmpwRightRay M G K then 1 else 0) := by
      intro F hcmp
      rcases hcmp with hss | hss
      · have hj₀F : j₀ ∉ F.val := fun h ↦ hj₀G (hss.le h)
        have hR0 : ∀ K : BergmanRay (M ／ (G.plus.val : Set α)), F ≠ bhmpwRightRay M G K :=
          fun K hEq ↦ by
            have h1 := congrArg (fun R : BergmanRay M ↦ R.val) hEq
            have hle : G.plus.val ⊆ F.val := h1 ▸ Finset.subset_union_left
            exact hss.not_ge hle
        simp only [hR0, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
        by_cases hFG : F = G.ray
        · subst hFG
          have hL0 : ∀ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              G.ray ≠ bhmpwLeftRay M G H ∧ G.ray ≠ bhmpwLeftPlusRay M G H := fun H ↦
            ⟨fun hEq ↦ by
              have h := H.ssubset_ground; rw [restrict_ground_eq] at h
              exact h.ne (congrArg (fun R : BergmanRay M ↦ (R.val : Set α)) hEq).symm,
             fun hEq ↦ G.notMem (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸
               Finset.mem_insert_self e _)⟩
          have hsum0 : (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val ∧ (G.ray = bhmpwLeftRay M G H ∨ G.ray = bhmpwLeftPlusRay M G H) then
                (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun H _ ↦ by simp [(hL0 H).1, (hL0 H).2]
          simp [c, Finset.sum_sub_distrib, hi₀, hj₀notG, hsum0]
        · simp only [hFG, ↓reduceIte, zero_add]
          by_cases h1 : F.val = {e}
          · have hi₀e : i₀ ∉ F.val := fun h ↦ G.notMem (Finset.mem_singleton.mp (h1 ▸ h) ▸ hi₀)
            have hL0 : ∀ H : BergmanRay (M ↾ (G.ray.val : Set α)),
                F ≠ bhmpwLeftRay M G H ∧ F ≠ bhmpwLeftPlusRay M G H := fun H ↦
              ⟨fun hEq ↦ by
                have heH : e ∈ H.val :=
                  (congrArg (fun R : BergmanRay M ↦ R.val) hEq).symm ▸
                    h1 ▸ Finset.mem_singleton_self e
                exact G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 heH),
               fun hEq ↦ by
                obtain ⟨x, hx⟩ := H.nonempty
                have hx1 : x ∈ ({e} : Finset α) :=
                  h1 ▸ (congrArg (fun R : BergmanRay M ↦ R.val) hEq) ▸ Finset.mem_insert_of_mem hx
                exact G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
                  (Finset.mem_singleton.mp hx1 ▸ hx))⟩
            simp [c, Finset.sum_sub_distrib, hi₀e, hj₀F, fun H ↦ (hL0 H).1, fun H ↦ (hL0 H).2]
          · obtain ⟨H₀, hH₀val, hmatch⟩ :=
              bhmpw_below_classify M G hss h1 (fun hEq ↦ hFG (BergmanRay.ext hEq))
            have hi₀_iff : i₀ ∈ F.val ↔ i₀ ∈ H₀.val := by
              have hne_i : i₀ ≠ e := fun h ↦ G.notMem (h ▸ hi₀)
              simp [hH₀val, hne_i]
            rw [Finset.sum_eq_single H₀]
            · simp [c, Finset.sum_sub_distrib, hj₀F, hmatch, hi₀_iff]
            · intro H _ hHne
              have hnotm : ¬(F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) := by
                rintro (hEq | hEq)
                · have heH : e ∉ H.val := fun hm ↦
                    G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hm)
                  apply hHne; apply BergmanRay.ext; rw [hH₀val]
                  rw [congrArg (fun R : BergmanRay M ↦ R.val) hEq, bhmpwLeftRay_val,
                    Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heH]
                · have heH : e ∉ H.val := fun hm ↦
                    G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hm)
                  apply hHne; apply BergmanRay.ext; rw [hH₀val]
                  rw [congrArg (fun R : BergmanRay M ↦ R.val) hEq]
                  change H.val = insert e H.val \ {e}
                  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert heH]
              simp [hnotm]
            · intro h0; exact absurd (Finset.mem_univ H₀) h0
      · have hi₀F : i₀ ∈ F.val := hss.le (Finset.mem_insert_of_mem hi₀)
        have hFG : F ≠ G.ray := fun hEq ↦ hss.not_ge (hEq ▸ Finset.subset_insert e G.ray.val)
        have hL0 : ∀ H : BergmanRay (M ↾ (G.ray.val : Set α)),
            F ≠ bhmpwLeftRay M G H ∧ F ≠ bhmpwLeftPlusRay M G H := fun H ↦
          ⟨fun hEq ↦ hss.not_ge ((congrArg (fun R : BergmanRay M ↦ R.val) hEq).symm ▸
             (Finset.coe_subset.mp
               ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2).trans
               (Finset.subset_insert e G.ray.val)),
           fun hEq ↦ hss.not_ge ((congrArg (fun R : BergmanRay M ↦ R.val) hEq).symm ▸
             Finset.insert_subset_insert e
               (Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2))⟩
        simp only [hFG, ↓reduceIte, zero_add]
        have hsumL0 : (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
            if i₀ ∈ H.val ∧ (F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) then
              (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun H _ ↦ by simp [(hL0 H).1, (hL0 H).2]
        rw [hsumL0, zero_add]
        let K₀ : BergmanRay (M ／ (G.plus.val : Set α)) := bhmpwAboveRay M G hss
        have hFK₀ : F = bhmpwRightRay M G K₀ :=
          BergmanRay.ext (Finset.union_sdiff_of_subset hss.le).symm
        have hj₀_iff : j₀ ∈ F.val ↔ j₀ ∈ K₀.val := by
          change j₀ ∈ F.val ↔ j₀ ∈ F.val \ G.plus.val
          simp [show j₀ ∉ G.plus.val from hj₀G]
        rw [Finset.sum_eq_single K₀]
        · simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi₀F, ↓reduceIte, hj₀_iff]
          by_cases hjK : j₀ ∈ K₀.val <;> simp [hjK, hFK₀]
        · intro K _ hKne
          have hneq : F ≠ bhmpwRightRay M G K := fun hEq ↦ by
            have hdj : Disjoint G.plus.val K.val :=
              Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
            apply hKne; apply BergmanRay.ext
            change K.val = F.val \ G.plus.val
            rw [congrArg (fun R : BergmanRay M ↦ R.val) hEq]
            change K.val = (G.plus.val ∪ K.val) \ G.plus.val
            rw [Finset.union_sdiff_cancel_left hdj]
          simp [hneq]
        · intro h0; exact absurd (Finset.mem_univ K₀) h0
    refine ⟨r, ?_, ?_, ?_⟩
    · -- `mk r = ρ_G(x_{G_N})`
      change Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal r =
        SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
          (starIsoN.chowEquiv ((bergmanFan (M ＼ {e})).starPull G_N
            ((bergmanFan (M ＼ {e})).rayClass G_N)))
      rw [(bergmanFan (M ＼ {e})).starPull_rayClass_self_eq G_N hfN hfN1,
        map_neg, map_neg, map_sum, map_sum]
      have hLHS : Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal r =
          -(∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val then (bhmpwBaseFan M G).rayClass (Sum.inl H) else 0) -
           (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
              if j₀ ∉ K.val then (bhmpwBaseFan M G).rayClass (Sum.inr K) else 0) := by
        simp only [r, map_sub, map_neg, map_sum,
          apply_ite (Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal), map_zero]
        rfl
      rw [hLHS, sub_eq_add_neg, ← neg_add]
      congr 1
      have hsum_eqv := Fintype.sum_equiv starIsoN.toEquiv
        (fun w ↦ SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
          (starIsoN.chowEquiv ((∑ i ∈ w.1.val, c i) •
            ((bergmanFan (M ＼ {e})).star G_N).rayClass w)))
        (fun x ↦ SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
          ((∑ i ∈ (starIsoN.toEquiv.symm x).1.val, c i) •
            ((bergmanFan _).prod (bergmanFan _)).rayClass x))
        (fun w ↦ by
          rw [map_smul, starIsoN.chowEquiv_rayClass, Equiv.symm_apply_apply])
      rw [hsum_eqv, Fintype.sum_sum_type]
      congr 1
      · refine (Fintype.sum_equiv eqIso.toEquiv _ _ fun H ↦ ?_).symm
        rw [map_smul, SimplicialFan.prodMap_rayClass_inl]
        change (∑ i ∈ (starIsoN.toEquiv.symm (Sum.inl H)).1.val, c i) •
          SimplicialFan.prodInlHom _ _ (eqIso.chowEquiv _) = _
        rw [eqIso.chowEquiv_rayClass, SimplicialFan.prodInlHom_rayClass]
        have hHval : (starIsoN.toEquiv.symm (Sum.inl H)).1.val = H.val := rfl
        have hHval' : (eqIso.toEquiv H).val = H.val :=
          bergmanFanEqIso_toEquiv_val (G.del_restrict_eq heE hne) H
        have hj₀H : j₀ ∉ H.val := fun hm ↦
          hj₀notG (((restrict_isFlat_iff_of_isFlat G_N.isFlat).mp H.isFlat).2 hm)
        rw [hHval, hHval']
        simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', hj₀H, ↓reduceIte, sub_zero]
        split_ifs <;> simp
      · have hR : ∀ K : BergmanRay ((M ＼ {e}) ／ (G_N.val : Set α)),
            SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
              ((∑ i ∈ (starIsoN.toEquiv.symm (Sum.inr K)).1.val, c i) •
                ((bergmanFan _).prod (bergmanFan _)).rayClass (Sum.inr K)) =
            ∑ K' : BergmanRay (M ／ (G.plus.val : Set α)),
              if bhmpwContractIncl M heE hne G K' = K then
                (if j₀ ∉ K'.val then (bhmpwBaseFan M G).rayClass (Sum.inr K') else 0)
              else 0 := fun K ↦ by
          rw [map_smul, SimplicialFan.prodMap_rayClass_inr]
          by_cases hex : ∃ K', bhmpwContractIncl M heE hne G K' = K
          · obtain ⟨K', rfl⟩ := hex
            rw [bhmpwSigma_rayClass_incl, SimplicialFan.prodInrHom_rayClass]
            rw [Finset.sum_eq_single K']
            · simp only [↓reduceIte]
              have hval : (starIsoN.toEquiv.symm
                  (Sum.inr (bhmpwContractIncl M heE hne G K'))).1.val = G.ray.val ∪ K'.val := rfl
              rw [hval]
              have hi₀U : i₀ ∈ G.ray.val ∪ K'.val := Finset.mem_union_left _ hi₀
              have hj₀U : j₀ ∈ G.ray.val ∪ K'.val ↔ j₀ ∈ K'.val := by
                simp [hj₀notG]
              simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', hi₀U, hj₀U, ↓reduceIte]
              by_cases hjK : j₀ ∈ K'.val <;> simp [hjK]
            · intro A _ hAne
              simp [show bhmpwContractIncl M heE hne G A ≠ bhmpwContractIncl M heE hne G K' from
                fun h ↦ hAne (bhmpwContractIncl_inj M heE hne G h)]
            · intro h0; exact absurd (Finset.mem_univ K') h0
          · push Not at hex
            rw [bhmpwSigma_rayClass_of_notMem _ _ _ _ _ hex, map_zero, smul_zero]
            exact (Finset.sum_eq_zero fun A _ ↦ by simp [hex A]).symm
        symm
        refine (Finset.sum_congr rfl fun K _ ↦ hR K).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K' _ ↦ ?_
        rw [Finset.sum_eq_single (bhmpwContractIncl M heE hne G K')]
        · simp
        · intro K _ hKne; simp [hKne.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
    · -- `θ(x_{G_N}) * x_{G⁺} = x_{G⁺} * Φ_G(r)`
      rw [hpull_G]
      have hrel := congrArg ((bergmanFan M).rayClass G.plus * ·)
        ((bergmanFan M).sum_smul_rayClass_eq_zero hfM)
      rw [mul_zero, Finset.mul_sum] at hrel
      have hsplit : ∑ F : BergmanRay M,
          (bergmanFan M).rayClass G.plus * ((∑ i ∈ F.val, c i) • (bergmanFan M).rayClass F) =
          (bergmanFan M).rayClass G.plus *
            ((bergmanFan M).rayClass G.plus + (bergmanFan M).rayClass G.ray -
              bhmpwPhi M G r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.plus)]
        have hterm0 : ∀ F ∈ Finset.univ.erase G.plus,
            (bergmanFan M).rayClass G.plus * ((∑ i ∈ F.val, c i) • (bergmanFan M).rayClass F) =
            ((if F = G.ray then (1 : ℝ) else 0) +
              (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
                if i₀ ∈ H.val ∧ (F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) then 1
                else 0) +
              (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
                if j₀ ∉ K.val ∧ F = bhmpwRightRay M G K then 1 else 0)) •
              ((bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass F) := by
          intro F hF
          have hFne : F ≠ G.plus := (Finset.mem_erase.mp hF).1
          by_cases hcmp : F.val ⊂ G.plus.val ∨ G.plus.val ⊂ F.val
          · rw [mul_smul_comm, hcoeff_star F hcmp]
          · push Not at hcmp
            have hnot2 : ({G.plus, F} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
              rw [mem_bergmanFan_cones_iff]
              intro hch
              rcases hch G.plus (by simp) F (by simp) with hsub | hsub
              · exact hcmp.2 (lt_of_le_of_ne hsub (fun h ↦ hFne (BergmanRay.ext h.symm)))
              · exact hcmp.1 (lt_of_le_of_ne hsub (fun h ↦ hFne (BergmanRay.ext h)))
            have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
            rw [SimplicialFan.coneMonomial_def, Finset.prod_pair (Ne.symm hFne)] at h0
            rw [mul_smul_comm, h0, smul_zero, smul_zero]
        rw [Finset.sum_congr rfl hterm0]
        simp_rw [add_smul, Finset.sum_add_distrib]
        have hneGP : G.ray ≠ G.plus := fun h ↦
          G.notMem (congrArg (fun R : BergmanRay M ↦ R.val) h ▸ Finset.mem_insert_self e _)
        have hGpart : (∑ F ∈ Finset.univ.erase G.plus,
            (if F = G.ray then (1 : ℝ) else 0) •
              ((bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass F)) =
            (bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass G.ray := by
          rw [Finset.sum_eq_single G.ray]
          · simp
          · intro F _ hFne; simp [hFne]
          · intro h0; exact absurd (Finset.mem_erase.mpr ⟨hneGP, Finset.mem_univ _⟩) h0
        have hLpart : (∑ F ∈ Finset.univ.erase G.plus,
            (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val ∧ (F = bhmpwLeftRay M G H ∨ F = bhmpwLeftPlusRay M G H) then
                (1 : ℝ) else 0) •
              ((bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass F)) =
            (bergmanFan M).rayClass G.plus *
              ∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
                if i₀ ∈ H.val then (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
                  (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H) else 0 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          by_cases hiH : i₀ ∈ H.val
          · have hLneP : bhmpwLeftRay M G H ≠ G.plus := fun hEq ↦
              G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
                (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸ Finset.mem_insert_self e _))
            have hRneP : bhmpwLeftPlusRay M G H ≠ G.plus := fun hEq ↦ by
              have heH : e ∉ H.val := fun hm ↦
                G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2 hm)
              have hs := congrArg (fun R : BergmanRay M ↦ R.val.erase e) hEq
              change (insert e H.val).erase e = (insert e G.ray.val).erase e at hs
              rw [Finset.erase_insert heH, Finset.erase_insert G.notMem] at hs
              have hss := H.ssubset_ground; rw [restrict_ground_eq] at hss
              exact hss.ne (Finset.coe_inj.mpr hs)
            have hLRne : bhmpwLeftRay M G H ≠ bhmpwLeftPlusRay M G H := fun hEq ↦
              G.notMem (((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
                (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸ Finset.mem_insert_self e _))
            have hsub2 : ({bhmpwLeftRay M G H, bhmpwLeftPlusRay M G H} : Finset (BergmanRay M)) ⊆
                Finset.univ.erase G.plus := by
              intro F hF
              rcases Finset.mem_insert.mp hF with rfl | hF'
              · exact Finset.mem_erase.mpr ⟨hLneP, Finset.mem_univ _⟩
              · rw [Finset.mem_singleton.mp hF']
                exact Finset.mem_erase.mpr ⟨hRneP, Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsub2, Finset.sum_pair hLRne]
            · simp [hiH, mul_add]
            · intro F _ hFnot
              rw [Finset.mem_insert, Finset.mem_singleton] at hFnot; push Not at hFnot
              simp [hFnot.1, hFnot.2]
          · simp [hiH]
        have hRpart : (∑ F ∈ Finset.univ.erase G.plus,
            (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
              if j₀ ∉ K.val ∧ F = bhmpwRightRay M G K then (1 : ℝ) else 0) •
              ((bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass F)) =
            (bergmanFan M).rayClass G.plus *
              ∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
                if j₀ ∉ K.val then (bergmanFan M).rayClass (bhmpwRightRay M G K) else 0 := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          by_cases hjK : j₀ ∉ K.val
          · have hKneP : bhmpwRightRay M G K ≠ G.plus := fun hEq ↦ by
              have hdj : Disjoint G.plus.val K.val :=
                Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
              obtain ⟨x, hx⟩ := K.nonempty
              exact Finset.disjoint_left.mp hdj
                (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸ Finset.mem_union_right _ hx) hx
            rw [Finset.sum_eq_single (bhmpwRightRay M G K)]
            · simp [hjK]
            · intro F _ hFne; simp [hFne]
            · intro h0; exact absurd (Finset.mem_erase.mpr ⟨hKneP, Finset.mem_univ _⟩) h0
          · simp [hjK]
        have hphi_r : bhmpwPhi M G r =
            -(∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
                if i₀ ∈ H.val then (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
                  (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H) else 0) -
             (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
                if j₀ ∉ K.val then (bergmanFan M).rayClass (bhmpwRightRay M G K) else 0) := by
          simp only [r, map_sub, map_neg, map_sum, apply_ite (bhmpwPhi M G), map_zero]
          simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
        rw [hfM1, one_smul, hGpart, hLpart, hRpart, hphi_r]
        ring
      rw [hsplit] at hrel
      have hEq := eq_of_sub_eq_zero (by rw [← hrel]; ring :
        ((bergmanFan M).rayClass G.ray + (bergmanFan M).rayClass G.plus) *
            (bergmanFan M).rayClass G.plus -
          (bergmanFan M).rayClass G.plus * bhmpwPhi M G r = 0)
      exact hEq
    · -- `starPull G⁺ (θ(x_{G_N})) = ι_G(quot r)`
      rw [← starPull_bhmpwPhi M G r, hpull_G, map_add]
      rw [(bergmanFan M).starPull_rayClass_self_eq G.plus hfM hfM1]
      have hterm_s : ∀ w : (bergmanFan M).StarVert G.plus,
          (∑ i ∈ w.1.val, c i) • ((bergmanFan M).star G.plus).rayClass w =
          ((if w.1 = G.ray then (1 : ℝ) else 0) +
            (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val ∧ (w.1 = bhmpwLeftRay M G H ∨ w.1 = bhmpwLeftPlusRay M G H) then 1
              else 0) +
            (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
              if j₀ ∉ K.val ∧ w.1 = bhmpwRightRay M G K then 1 else 0)) •
            ((bergmanFan M).star G.plus).rayClass w := fun w ↦ by
        have hcmp : w.1.val ⊂ G.plus.val ∨ G.plus.val ⊂ w.1.val := by
          rcases (mem_bergmanFan_cones_iff M).mp w.2.2 w.1 (by simp) G.plus (by simp) with h | h
          · exact Or.inl (lt_of_le_of_ne h (fun hEq ↦ w.2.1 (BergmanRay.ext hEq)))
          · exact Or.inr (lt_of_le_of_ne h (fun hEq ↦ w.2.1 (BergmanRay.ext hEq.symm)))
        rw [hcoeff_star w.1 hcmp]
      simp_rw [hterm_s, add_smul, Finset.sum_add_distrib]
      have hG_star : (∑ w : (bergmanFan M).StarVert G.plus,
          (if w.1 = G.ray then (1 : ℝ) else 0) • ((bergmanFan M).star G.plus).rayClass w) =
          (bergmanFan M).starPull G.plus ((bergmanFan M).rayClass G.ray) := by
        have hmemG : G.ray ≠ G.plus ∧ ({G.plus, G.ray} : Finset (BergmanRay M)) ∈
            (bergmanFan M).cones := by
          refine ⟨fun h ↦ G.notMem (congrArg (fun R : BergmanRay M ↦ R.val) h ▸
            Finset.mem_insert_self e _), (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
          have hle := Finset.subset_insert e G.ray.val
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
            first | exact Or.inl Subset.rfl | exact Or.inl hle | exact Or.inr hle
        let wG : (bergmanFan M).StarVert G.plus := ⟨G.ray, hmemG⟩
        rw [Finset.sum_eq_single wG]
        · simp [wG, (bergmanFan M).starPull_rayClass_of_mem G.plus wG]
        · intro w _ hneW
          simp [show w.1 ≠ G.ray from fun h ↦ hneW (Subtype.ext h)]
        · intro h0; exact absurd (Finset.mem_univ wG) h0
      have hL_star : (∑ w : (bergmanFan M).StarVert G.plus,
          (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
            if i₀ ∈ H.val ∧ (w.1 = bhmpwLeftRay M G H ∨ w.1 = bhmpwLeftPlusRay M G H) then
              (1 : ℝ) else 0) • ((bergmanFan M).star G.plus).rayClass w) =
          (bergmanFan M).starPull G.plus
            (∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val then (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
                (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H) else 0) := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm, map_sum]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        by_cases hiH : i₀ ∈ H.val
        · have hHG : H.val ⊆ G.ray.val :=
            Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat G.ray.isFlat).mp H.isFlat).2
          have hmem1 : bhmpwLeftRay M G H ≠ G.plus ∧
              ({G.plus, bhmpwLeftRay M G H} : Finset (BergmanRay M)) ∈ (bergmanFan M).cones := by
            refine ⟨fun hEq ↦ G.notMem (hHG (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸
              Finset.mem_insert_self e _)), (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            have hle := hHG.trans (Finset.subset_insert e G.ray.val)
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
              first | exact Or.inl Subset.rfl | exact Or.inl hle | exact Or.inr hle
          have hmem2 : bhmpwLeftPlusRay M G H ≠ G.plus ∧
              ({G.plus, bhmpwLeftPlusRay M G H} : Finset (BergmanRay M)) ∈
                (bergmanFan M).cones := by
            refine ⟨fun hEq ↦ by
              have heH : e ∉ H.val := fun hm ↦ G.notMem (hHG hm)
              have hs := congrArg (fun R : BergmanRay M ↦ R.val.erase e) hEq
              change (insert e H.val).erase e = (insert e G.ray.val).erase e at hs
              rw [Finset.erase_insert heH, Finset.erase_insert G.notMem] at hs
              have hss := H.ssubset_ground; rw [restrict_ground_eq] at hss
              exact hss.ne (Finset.coe_inj.mpr hs),
              (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            have hle := Finset.insert_subset_insert e hHG
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
              first | exact Or.inl Subset.rfl | exact Or.inl hle | exact Or.inr hle
          let w1 : (bergmanFan M).StarVert G.plus := ⟨bhmpwLeftRay M G H, hmem1⟩
          let w2 : (bergmanFan M).StarVert G.plus := ⟨bhmpwLeftPlusRay M G H, hmem2⟩
          have hw12 : w1 ≠ w2 := fun hEq ↦
            G.notMem (hHG (congrArg (fun z : (bergmanFan M).StarVert G.plus ↦ z.1.val) hEq ▸
              Finset.mem_insert_self e _))
          rw [← Finset.sum_subset (Finset.subset_univ ({w1, w2} : Finset _)),
            Finset.sum_pair hw12]
          · simp only [hiH, w1, w2, ↓reduceIte, true_and, true_or, or_true, one_smul, map_add]
            rw [← (bergmanFan M).starPull_rayClass_of_mem G.plus w1,
              ← (bergmanFan M).starPull_rayClass_of_mem G.plus w2]
          · intro w _ hwnot
            rw [Finset.mem_insert, Finset.mem_singleton] at hwnot; push Not at hwnot
            have h1 : w.1 ≠ bhmpwLeftRay M G H := fun h ↦ hwnot.1 (Subtype.ext h)
            have h2 : w.1 ≠ bhmpwLeftPlusRay M G H := fun h ↦ hwnot.2 (Subtype.ext h)
            simp [h1, h2]
        · simp [hiH]
      have hR_star : (∑ w : (bergmanFan M).StarVert G.plus,
          (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
            if j₀ ∉ K.val ∧ w.1 = bhmpwRightRay M G K then (1 : ℝ) else 0) •
            ((bergmanFan M).star G.plus).rayClass w) =
          (bergmanFan M).starPull G.plus
            (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
              if j₀ ∉ K.val then (bergmanFan M).rayClass (bhmpwRightRay M G K) else 0) := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm, map_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        by_cases hjK : j₀ ∉ K.val
        · have hmem : bhmpwRightRay M G K ≠ G.plus ∧
              ({G.plus, bhmpwRightRay M G K} : Finset (BergmanRay M)) ∈ (bergmanFan M).cones := by
            refine ⟨fun hEq ↦ by
              have hdj : Disjoint G.plus.val K.val :=
                Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat).2
              obtain ⟨x, hx⟩ := K.nonempty
              exact Finset.disjoint_left.mp hdj
                (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸ Finset.mem_union_right _ hx) hx,
              (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            have hle : G.plus.val ⊆ (bhmpwRightRay M G K).val := Finset.subset_union_left
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
              first | exact Or.inl Subset.rfl | exact Or.inl hle | exact Or.inr hle
          let wK : (bergmanFan M).StarVert G.plus := ⟨bhmpwRightRay M G K, hmem⟩
          rw [Finset.sum_eq_single wK]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hjK, rfl⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hjK h), one_smul]
            exact ((bergmanFan M).starPull_rayClass_of_mem G.plus wK).symm
          · intro w _ hneW
            simp [show w.1 ≠ bhmpwRightRay M G K from fun h ↦ hneW (Subtype.ext h)]
          · intro h0; exact absurd (Finset.mem_univ wK) h0
        · simp [hjK]
      have hphi_r : bhmpwPhi M G r =
          -(∑ H : BergmanRay (M ↾ (G.ray.val : Set α)),
              if i₀ ∈ H.val then (bergmanFan M).rayClass (bhmpwLeftRay M G H) +
                (bergmanFan M).rayClass (bhmpwLeftPlusRay M G H) else 0) -
           (∑ K : BergmanRay (M ／ (G.plus.val : Set α)),
              if j₀ ∉ K.val then (bergmanFan M).rayClass (bhmpwRightRay M G K) else 0) := by
        simp only [r, map_sub, map_neg, map_sum, apply_ite (bhmpwPhi M G), map_zero]
        simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [hG_star, hL_star, hR_star, hphi_r, map_sub, map_neg]
      ring
  · -- Case `Q ≠ G_N`: split into `Q ⊂ G_N`, `G_N ⊂ Q`, or incomparable.
    by_cases hsub : Q.val ⊆ G.ray.val
    · -- `Q ⊂ G`: `Q` is a ray `H` of `M ↾ G`.
      have hQss : (Q.val : Set α) ⊂ (M ↾ (G.ray.val : Set α)).E := by
        rw [restrict_ground_eq]
        exact ⟨Finset.coe_subset.mpr hsub, fun hrev ↦
          hQG (BergmanRay.ext (Finset.Subset.antisymm hsub (Finset.coe_subset.mp hrev)))⟩
      have hQflat : (M ↾ (G.ray.val : Set α)).IsFlat (Q.val : Set α) := by
        rw [← G.del_restrict_eq heE hne]
        exact (restrict_isFlat_iff_of_isFlat G_N.isFlat).mpr ⟨Q.isFlat, Finset.coe_subset.mpr hsub⟩
      let H : BergmanRay (M ↾ (G.ray.val : Set α)) := ⟨Q.val, hQflat, Q.nonempty, hQss⟩
      have hpull_Q : bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass Q) =
          bhmpwPhi M G (MvPolynomial.X (Sum.inl H)) := by
        rw [bhmpwPull_rayClass]
        simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inl]
        have hneLR : bhmpwLeftRay M G H ≠ bhmpwLeftPlusRay M G H := fun hEq ↦
          coloopRay_notMem M Q (congrArg (fun R : BergmanRay M ↦ R.val) hEq ▸
            Finset.mem_insert_self e _)
        rw [← Finset.sum_subset (Finset.subset_univ ({bhmpwLeftRay M G H, bhmpwLeftPlusRay M G H} :
            Finset _)), Finset.sum_pair hneLR]
        · have h1 : (bhmpwLeftRay M G H).val \ {e} = Q.val := by
            rw [bhmpwLeftRay_val, Finset.sdiff_singleton_eq_erase]
            exact Finset.erase_eq_of_notMem (coloopRay_notMem M Q)
          have h2 : (bhmpwLeftPlusRay M G H).val \ {e} = Q.val := by
            change insert e Q.val \ {e} = Q.val
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (coloopRay_notMem M Q)]
          simp only [h1, h2, ↓reduceIte]
        · intro F _ hFnot
          rw [Finset.mem_insert, Finset.mem_singleton] at hFnot; push Not at hFnot
          have hneq : F.val \ {e} ≠ Q.val := fun hEq ↦ by
            by_cases heF : e ∈ F.val
            · apply hFnot.2; apply BergmanRay.ext
              change F.val = insert e Q.val
              rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
            · apply hFnot.1; apply BergmanRay.ext
              change F.val = Q.val
              rw [← hEq, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
          simp [hneq]
      refine ⟨MvPolynomial.X (Sum.inl H), ?_, ?_, ?_⟩
      · have hmem : Q ≠ G_N ∧ ({G_N, Q} : Finset (BergmanRay (M ＼ {e}))) ∈
            (bergmanFan (M ＼ {e})).cones := by
          refine ⟨hQG, (mem_bergmanFan_cones_iff _).mpr fun A hA B hB ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
            first | exact Or.inl Subset.rfl | exact Or.inl hsub | exact Or.inr hsub
        let wQ : (bergmanFan (M ＼ {e})).StarVert G_N := ⟨Q, hmem⟩
        have hEqW : starIsoN.toEquiv wQ = Sum.inl (eqIso.toEquiv.symm H) := by
          apply starIsoN.toEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply Subtype.ext; apply BergmanRay.ext
          change H.val = (eqIso.toEquiv.symm H).val
          have h := bergmanFanEqIso_toEquiv_val (G.del_restrict_eq heE hne) (eqIso.toEquiv.symm H)
          rw [Equiv.apply_symm_apply] at h; exact h
        change (bhmpwBaseFan M G).rayClass (Sum.inl H) =
          SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
            (starIsoN.chowEquiv ((bergmanFan (M ＼ {e})).starPull G_N
              ((bergmanFan (M ＼ {e})).rayClass wQ.1)))
        rw [(bergmanFan (M ＼ {e})).starPull_rayClass_of_mem G_N wQ,
          starIsoN.chowEquiv_rayClass, hEqW, SimplicialFan.prodMap_rayClass_inl]
        change _ = SimplicialFan.prodInlHom _ _ (eqIso.chowEquiv _)
        rw [eqIso.chowEquiv_rayClass, Equiv.apply_symm_apply, SimplicialFan.prodInlHom_rayClass]
      · rw [hpull_Q, mul_comm]
      · rw [hpull_Q, starPull_bhmpwPhi]
    · by_cases hsup : G.ray.val ⊆ Q.val
      · -- `G ⊂ Q`: let `K = Q \ G : BergmanRay ((M ＼ {e}) ／ G)`.
        have hKflat : ((M ＼ {e}) ／ (G_N.val : Set α)).IsFlat
            ((Q.val \ G.ray.val : Finset α) : Set α) := by
          rw [contract_isFlat_iff_of_isFlat G_N.isFlat]
          refine ⟨?_, Finset.disjoint_coe.mpr disjoint_sdiff_self_right⟩
          have hEq : (G_N.val : Set α) ∪ ((Q.val \ G.ray.val : Finset α) : Set α) =
              (Q.val : Set α) := by
            change (G.ray.val : Set α) ∪ _ = _
            rw [← Finset.coe_union, Finset.union_sdiff_of_subset hsup]
          exact hEq ▸ Q.isFlat
        have hKne : (Q.val \ G.ray.val).Nonempty := Finset.sdiff_nonempty.mpr fun hrev ↦
          hQG (BergmanRay.ext (Finset.Subset.antisymm hrev hsup))
        have hKss : ((Q.val \ G.ray.val : Finset α) : Set α) ⊂
            ((M ＼ {e}) ／ (G_N.val : Set α)).E := by
          rw [contract_ground, Finset.coe_sdiff]
          refine ⟨Set.sdiff_subset_sdiff_left Q.subset_ground, fun hrev ↦ ?_⟩
          have hQE : (Q.val : Set α) = (M ＼ {e}).E := by
            apply Set.Subset.antisymm Q.subset_ground
            intro x hx
            by_cases hxG : x ∈ (G.ray.val : Set α)
            · exact hsup hxG
            · exact (hrev ⟨hx, hxG⟩).1
          exact Q.ssubset_ground.2 hQE.symm.subset
        let K : BergmanRay ((M ＼ {e}) ／ (G_N.val : Set α)) :=
          ⟨Q.val \ G.ray.val, hKflat, hKne, hKss⟩
        have hmem : Q ≠ G_N ∧ ({G_N, Q} : Finset (BergmanRay (M ＼ {e}))) ∈
            (bergmanFan (M ＼ {e})).cones := by
          refine ⟨hQG, (mem_bergmanFan_cones_iff _).mpr fun A hA B hB ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
            first | exact Or.inl Subset.rfl | exact Or.inl hsup | exact Or.inr hsup
        let wQ : (bergmanFan (M ＼ {e})).StarVert G_N := ⟨Q, hmem⟩
        have hEqW : starIsoN.toEquiv wQ = Sum.inr K := by
          apply starIsoN.toEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply Subtype.ext; apply BergmanRay.ext
          exact (Finset.union_sdiff_of_subset hsup).symm
        have hrhoQ : bhmpwRho M heE hne G ((bergmanFan (M ＼ {e})).rayClass Q) =
            SimplicialFan.prodInrHom _ _ (bhmpwSigma M heE hne G ((bergmanFan _).rayClass K)) := by
          change SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
            (starIsoN.chowEquiv ((bergmanFan (M ＼ {e})).starPull G_N
              ((bergmanFan (M ＼ {e})).rayClass wQ.1))) = _
          rw [(bergmanFan (M ＼ {e})).starPull_rayClass_of_mem G_N wQ,
            starIsoN.chowEquiv_rayClass, hEqW, SimplicialFan.prodMap_rayClass_inr]
        have hnotComp : ∀ F : BergmanRay M, F.val \ {e} = Q.val → e ∉ F.val →
            F ≠ G.plus ∧ ({G.plus, F} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
          intro F hF heF
          have hFQ : F.val = Q.val := by
            rw [← hF, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
          refine ⟨fun hEq ↦ heF (hEq ▸ Finset.mem_insert_self e _), ?_⟩
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch G.plus (by simp) F (by simp) with h1 | h2
          · exact heF (h1 (Finset.mem_insert_self e _))
          · obtain ⟨x, hx⟩ := hKne
            have hxQ := (Finset.mem_sdiff.mp hx).1
            have hxG := (Finset.mem_sdiff.mp hx).2
            rcases Finset.mem_insert.mp (h2 (hFQ.symm ▸ hxQ)) with rfl | hxG'
            · exact coloopRay_notMem M Q hxQ
            · exact hxG hxG'
        by_cases hex : ∃ K' : BergmanRay (M ／ (G.plus.val : Set α)),
            bhmpwContractIncl M heE hne G K' = K
        · obtain ⟨K', hK'⟩ := hex
          have hK'val : K'.val = Q.val \ G.ray.val :=
            congrArg (fun R : BergmanRay _ ↦ R.val) hK'
          have hR_sdiff : (bhmpwRightRay M G K').val \ {e} = Q.val := by
            change (insert e G.ray.val ∪ K'.val) \ {e} = Q.val
            rw [hK'val, Finset.insert_union, Finset.sdiff_singleton_eq_erase,
              Finset.erase_insert (by
                rw [Finset.mem_union]; push Not
                exact ⟨G.notMem, fun h ↦ coloopRay_notMem M Q (Finset.mem_sdiff.mp h).1⟩),
              Finset.union_sdiff_of_subset hsup]
          refine ⟨MvPolynomial.X (Sum.inr K'), ?_, ?_, ?_⟩
          · rw [hrhoQ, ← hK', bhmpwSigma_rayClass_incl, SimplicialFan.prodInrHom_rayClass]; rfl
          · rw [bhmpwPull_rayClass, Finset.sum_mul]
            simp only [bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inr]
            rw [Finset.sum_eq_single (bhmpwRightRay M G K')]
            · simp only [hR_sdiff, ↓reduceIte, mul_comm]
            · intro F _ hFne
              split_ifs with hFs
              · by_cases heF : e ∈ F.val
                · exfalso; apply hFne; apply BergmanRay.ext
                  change F.val = insert e G.ray.val ∪ K'.val
                  rw [hK'val, Finset.insert_union, Finset.union_sdiff_of_subset hsup, ← hFs,
                    Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
                · obtain ⟨hneGP, hnot2⟩ := hnotComp F hFs heF
                  have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
                  rw [SimplicialFan.coneMonomial_def, Finset.prod_pair (Ne.symm hneGP)] at h0
                  rw [mul_comm, h0]
              · exact zero_mul _
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · rw [← starPull_bhmpwPhi, bhmpwPull_rayClass, map_sum]
            rw [Finset.sum_eq_single (bhmpwRightRay M G K')]
            · simp only [hR_sdiff, ↓reduceIte, bhmpwPhi, MvPolynomial.aeval_X, Sum.elim_inr]
            · intro F _ hFne
              split_ifs with hFs
              · by_cases heF : e ∈ F.val
                · exfalso; apply hFne; apply BergmanRay.ext
                  change F.val = insert e G.ray.val ∪ K'.val
                  rw [hK'val, Finset.insert_union, Finset.union_sdiff_of_subset hsup, ← hFs,
                    Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
                · obtain ⟨hneGP, hnot2⟩ := hnotComp F hFs heF
                  exact (bergmanFan M).starPull_rayClass_of_notMem G.plus F hneGP hnot2
              · exact map_zero _
            · intro h0; exact absurd (Finset.mem_univ _) h0
        · push Not at hex
          have hnoPlus : ∀ F : BergmanRay M, F.val \ {e} = Q.val → e ∉ F.val := by
            intro F hFs heF
            have hF_eq : F.val = insert e Q.val := by
              rw [← hFs, Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
            have hK'flat : (M ／ (G.plus.val : Set α)).IsFlat (K.val : Set α) := by
              rw [contract_isFlat_iff_of_isFlat G.plus.isFlat]
              have hdj : Disjoint (G.plus.val : Set α) (K.val : Set α) := by
                rw [Set.disjoint_left]
                intro x hxP hxK
                rcases Finset.mem_insert.mp hxP with rfl | hxG
                · exact coloopRay_notMem M Q (Finset.mem_sdiff.mp hxK).1
                · exact (Finset.mem_sdiff.mp hxK).2 hxG
              have hU : (G.plus.val : Set α) ∪ (K.val : Set α) = (F.val : Set α) := by
                rw [hF_eq]; change ((insert e G.ray.val : Finset α) : Set α) ∪
                  ((Q.val \ G.ray.val : Finset α) : Set α) = _
                rw [← Finset.coe_union, Finset.insert_union, Finset.union_sdiff_of_subset hsup]
              exact ⟨hU ▸ F.isFlat, hdj⟩
            have hK'ss : (K.val : Set α) ⊂ (M ／ (G.plus.val : Set α)).E := by
              have hE : ((M ＼ {e}) ／ (G_N.val : Set α)).E = (M ／ (G.plus.val : Set α)).E := by
                rw [contract_ground, contract_ground, delete_ground]
                change (M.E \ {e}) \ (G.ray.val : Set α) =
                  M.E \ ((insert e G.ray.val : Finset α) : Set α)
                ext x
                exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by
                    rw [Finset.coe_insert]; rintro (rfl | hx)
                    · exact h2 rfl
                    · exact h3 hx⟩,
                  fun ⟨h1, h2⟩ ↦ by
                    simp only [Finset.coe_insert, Set.mem_insert_iff, not_or] at h2
                    exact ⟨⟨h1, h2.1⟩, h2.2⟩⟩
              exact hE ▸ K.ssubset_ground
            exact hex ⟨K.val, hK'flat, K.nonempty, hK'ss⟩ (BergmanRay.ext rfl)
          refine ⟨0, ?_, ?_, ?_⟩
          · rw [map_zero, hrhoQ, bhmpwSigma_rayClass_of_notMem _ _ _ _ _ hex, map_zero]
          · rw [map_zero, mul_zero, bhmpwPull_rayClass, Finset.sum_mul]
            refine Finset.sum_eq_zero fun F _ ↦ ?_
            split_ifs with hFs
            · obtain ⟨hneGP, hnot2⟩ := hnotComp F hFs (hnoPlus F hFs)
              have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
              rw [SimplicialFan.coneMonomial_def, Finset.prod_pair (Ne.symm hneGP)] at h0
              rw [mul_comm, h0]
            · exact zero_mul _
          · rw [map_zero, map_zero, bhmpwPull_rayClass, map_sum]
            refine Finset.sum_eq_zero fun F _ ↦ ?_
            split_ifs with hFs
            · obtain ⟨hneGP, hnot2⟩ := hnotComp F hFs (hnoPlus F hFs)
              exact (bergmanFan M).starPull_rayClass_of_notMem G.plus F hneGP hnot2
            · exact map_zero _
      · -- `Q` incomparable to `G`
        have hnot2N : ({G_N, Q} : Finset (BergmanRay (M ＼ {e}))) ∉
            (bergmanFan (M ＼ {e})).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch G_N (by simp) Q (by simp) with h | h
          · exact hsup h
          · exact hsub h
        have hnot2M : ∀ F : BergmanRay M, F.val \ {e} = Q.val →
            F ≠ G.plus ∧ ({G.plus, F} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
          intro F hFs
          refine ⟨fun hEq ↦ hQG (BergmanRay.ext (hFs.symm.trans (by
            rw [hEq]; change insert e G.ray.val \ {e} = G.ray.val
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert G.notMem]))), ?_⟩
          rw [mem_bergmanFan_cones_iff]
          intro hch
          have hGP : G.plus.val \ {e} = G.ray.val := by
            change insert e G.ray.val \ {e} = G.ray.val
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert G.notMem]
          rcases hch G.plus (by simp) F (by simp) with h | h
          · exact hsup (hGP ▸ hFs ▸ Finset.sdiff_subset_sdiff h Subset.rfl)
          · exact hsub (hGP ▸ hFs ▸ Finset.sdiff_subset_sdiff h Subset.rfl)
        refine ⟨0, ?_, ?_, ?_⟩
        · rw [map_zero]
          change 0 = SimplicialFan.prodMap _ _ (starIsoN.chowEquiv
            ((bergmanFan (M ＼ {e})).starPull G_N ((bergmanFan (M ＼ {e})).rayClass Q)))
          rw [(bergmanFan (M ＼ {e})).starPull_rayClass_of_notMem G_N Q hQG hnot2N,
            map_zero, map_zero]
        · rw [map_zero, mul_zero, bhmpwPull_rayClass, Finset.sum_mul]
          refine Finset.sum_eq_zero fun F _ ↦ ?_
          split_ifs with hFs
          · obtain ⟨hneGP, hnot2⟩ := hnot2M F hFs
            have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
            rw [SimplicialFan.coneMonomial_def, Finset.prod_pair (Ne.symm hneGP)] at h0
            rw [mul_comm, h0]
          · exact zero_mul _
        · rw [map_zero, map_zero, bhmpwPull_rayClass, map_sum]
          refine Finset.sum_eq_zero fun F _ ↦ ?_
          split_ifs with hFs
          · obtain ⟨hneGP, hnot2⟩ := hnot2M F hFs
            exact (bergmanFan M).starPull_rayClass_of_notMem G.plus F hneGP hnot2
          · exact map_zero _

/-- Star intertwining: `(Σ_M.starPull G⁺) (θ a) = ι_G (ρ_G a)`. -/
theorem starPull_bhmpwPull_eq (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e)
    (a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan M).starPull G.plus (bhmpwPull M heE hne a) =
      bhmpwIota M G (bhmpwRho M heE hne G a) := by
  dsimp only at a ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  have hEq : ((bergmanFan M).starPull G.plus).comp (bhmpwPull M heE hne) =
      (bhmpwIota M G).comp (bhmpwRho M heE hne G) := by
    apply (bergmanFan (M ＼ {e})).chowRing_algHom_ext
    intro Q
    obtain ⟨r, hr1, _, hr3⟩ := bhmpw_generator_intertwine M heE hne G Q
    simpa [hr1] using hr3
  exact AlgHom.congr_fun hEq a

/-- Module intertwining (projection formula): `θ a * ψ_G y = ψ_G (ρ_G a * y)`. -/
theorem bhmpwPull_mul_psi (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e)
    (a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing)
    (y : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwPull M heE hne a * bhmpwPsi M G y = bhmpwPsi M G (bhmpwRho M heE hne G a * y) := by
  dsimp only at a y ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  -- Induct over `a` as an algebra generated by `rayClass Q`.
  let S : Subalgebra ℝ (bergmanFan (M ＼ {e})).ChowRing :=
    { carrier := {a | ∀ y, bhmpwPull M heE hne a * bhmpwPsi M G y =
        bhmpwPsi M G (bhmpwRho M heE hne G a * y)}
      mul_mem' := fun {a₁ a₂} ha₁ ha₂ y ↦ by
        rw [map_mul, mul_assoc, ha₂, ha₁, ← mul_assoc, ← map_mul]
      one_mem' := fun y ↦ by simp
      add_mem' := fun {a₁ a₂} ha₁ ha₂ y ↦ by
        rw [map_add, map_add, add_mul, add_mul, map_add, ha₁, ha₂]
      zero_mem' := fun y ↦ by simp
      algebraMap_mem' := fun r y ↦ by
        simp [Algebra.algebraMap_eq_smul_one, map_smul] }
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x
    rintro -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : Ideal.Quotient.mk (bergmanFan (M ＼ {e})).chowIdeal (MvPolynomial.C r) =
          algebraMap ℝ _ r := rfl
      rw [this]; exact S.algebraMap_mem r
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]; exact S.add_mem ih₁ ih₂
    | mul_X p Q ih =>
      rw [map_mul]
      refine S.mul_mem ih fun y ↦ ?_
      change bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass Q) * bhmpwPsi M G y =
        bhmpwPsi M G (bhmpwRho M heE hne G ((bergmanFan (M ＼ {e})).rayClass Q) * y)
      obtain ⟨r, hr1, hr2, _⟩ := bhmpw_generator_intertwine M heE hne G Q
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [bhmpwPsi_quot, ← mul_assoc, hr2, mul_assoc, ← map_mul, ← bhmpwPsi_quot, map_mul, hr1]
  have hmem : a ∈ S := htop.symm ▸ trivial
  exact hmem y

end BhmpwPushforward

end Matroid
