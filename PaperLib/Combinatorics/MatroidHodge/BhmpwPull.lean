module

public import PaperLib.Combinatorics.MatroidHodge.ColoopBlowup

/-!
# BHMPW Semi-Small Decomposition Maps for Bergman Fans

For a finite loopless matroid `M` and a non-coloop element `e ∈ M.E`, let `N = M ＼ {e}`.
This module builds the algebraic maps underlying the Braden–Huh–Matherne–Proudfoot–Wang
semi-small orthogonal decomposition of the Chow ring `A^*(Σ_M)` over `A^*(Σ_N)`:

- `SimplicialFan.prodMap`: functoriality of Chow rings of product fans.
- `Matroid.bergmanFanEqIso`: fan isomorphism induced by matroid equality.
- `Matroid.bhmpwPull`: non-coloop deletion pullback `θ : A^*(Σ_N) →ₐ[ℝ] A^*(Σ_M)`, with
  `Matroid.isNef_bhmpwPull` and `Matroid.balancedDeg_bhmpwPull`.
- `Matroid.BhmpwIdx`: the index set `S_e` of proper nonempty flats `G` of `M` not containing `e`
  such that `G ∪ {e}` is a proper flat of `M`.
- `Matroid.bhmpwSigma`, `Matroid.bhmpwRho`, `Matroid.bhmpwIota`, `Matroid.bhmpwPsi`:
  the contraction restriction, star-factor pullback (preserving ampleness), star inclusion, and
  Gysin pushforward maps, together with their intertwining identities
  `starPull G⁺ (θ a) = ι_G (ρ_G a)` and `θ a * ψ_G y = ψ_G (ρ_G a * y)`.
-/

@[expose] public section

open Finset

namespace SimplicialFan

section ProdMap

variable {V₁ V₂ W₁ W₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]

/-- Functorial algebra homomorphism on Chow rings of product fans induced by a pair of algebra
homomorphisms on the factors. -/
noncomputable def prodMap {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    (f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing) (f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing) :
    (S₁.prod S₂).ChowRing →ₐ[ℝ] (T₁.prod T₂).ChowRing :=
  (prodTensorEquiv T₁ T₂).toAlgHom.comp
    ((Algebra.TensorProduct.map f₁ f₂).comp (prodTensorEquiv S₁ S₂).symm.toAlgHom)

lemma prodMap_prodInlHom {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    (f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing) (f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing)
    (a : S₁.ChowRing) :
    prodMap f₁ f₂ (prodInlHom S₁ S₂ a) = prodInlHom T₁ T₂ (f₁ a) := by
  have h1 : (prodTensorEquiv S₁ S₂).symm (prodInlHom S₁ S₂ a) = a ⊗ₜ[ℝ] (1 : S₂.ChowRing) := by
    apply (prodTensorEquiv S₁ S₂).injective
    rw [AlgEquiv.apply_symm_apply, prodTensorEquiv_tmul, map_one, mul_one]
  change (prodTensorEquiv T₁ T₂)
    (Algebra.TensorProduct.map f₁ f₂ ((prodTensorEquiv S₁ S₂).symm (prodInlHom S₁ S₂ a))) = _
  rw [h1, Algebra.TensorProduct.map_tmul, map_one, prodTensorEquiv_tmul, map_one, mul_one]

lemma prodMap_prodInrHom {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    (f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing) (f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing)
    (b : S₂.ChowRing) :
    prodMap f₁ f₂ (prodInrHom S₁ S₂ b) = prodInrHom T₁ T₂ (f₂ b) := by
  have h1 : (prodTensorEquiv S₁ S₂).symm (prodInrHom S₁ S₂ b) = (1 : S₁.ChowRing) ⊗ₜ[ℝ] b := by
    apply (prodTensorEquiv S₁ S₂).injective
    rw [AlgEquiv.apply_symm_apply, prodTensorEquiv_tmul, map_one, one_mul]
  change (prodTensorEquiv T₁ T₂)
    (Algebra.TensorProduct.map f₁ f₂ ((prodTensorEquiv S₁ S₂).symm (prodInrHom S₁ S₂ b))) = _
  rw [h1, Algebra.TensorProduct.map_tmul, map_one, prodTensorEquiv_tmul, map_one, one_mul]

@[simp] lemma prodMap_rayClass_inl {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    (f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing) (f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing) (v₁ : V₁) :
    prodMap f₁ f₂ ((S₁.prod S₂).rayClass (Sum.inl v₁)) =
      prodInlHom T₁ T₂ (f₁ (S₁.rayClass v₁)) := by
  rw [← prodInlHom_rayClass S₁ S₂ v₁, prodMap_prodInlHom]

@[simp] lemma prodMap_rayClass_inr {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    (f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing) (f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing) (v₂ : V₂) :
    prodMap f₁ f₂ ((S₁.prod S₂).rayClass (Sum.inr v₂)) =
      prodInrHom T₁ T₂ (f₂ (S₂.rayClass v₂)) := by
  rw [← prodInrHom_rayClass S₁ S₂ v₂, prodMap_prodInrHom]

lemma prodMap_mem_piece {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {T₁ : SimplicialFan W₁} {T₂ : SimplicialFan W₂}
    {f₁ : S₁.ChowRing →ₐ[ℝ] T₁.ChowRing} {f₂ : S₂.ChowRing →ₐ[ℝ] T₂.ChowRing}
    (hf₁ : ∀ {k a}, a ∈ S₁.piece k → f₁ a ∈ T₁.piece k)
    (hf₂ : ∀ {k b}, b ∈ S₂.piece k → f₂ b ∈ T₂.piece k)
    {k : ℕ} {x : (S₁.prod S₂).ChowRing} (hx : x ∈ (S₁.prod S₂).piece k) :
    prodMap f₁ f₂ x ∈ (T₁.prod T₂).piece k := by
  rw [(S₁.prod S₂).piece_eq_span_coneMonomial] at hx
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rw [hEq, ← union_map_leftPart_rightPart σ, coneMonomial_def,
    Finset.prod_union (disjoint_map_inl_inr _ _), map_mul]
  have hL : prodMap f₁ f₂ (∏ x ∈ (leftPart σ).map inlEmb, (S₁.prod S₂).rayClass x) =
      prodInlHom T₁ T₂ (f₁ (S₁.coneMonomial (leftPart σ))) := by
    rw [← coneMonomial_def, ← prodInlHom_coneMonomial S₁ S₂, prodMap_prodInlHom]
  have hR : prodMap f₁ f₂ (∏ x ∈ (rightPart σ).map inrEmb, (S₁.prod S₂).rayClass x) =
      prodInrHom T₁ T₂ (f₂ (S₂.coneMonomial (rightPart σ))) := by
    rw [← coneMonomial_def, ← prodInrHom_coneMonomial S₁ S₂, prodMap_prodInrHom]
  rw [hL, hR]
  have hsum : (leftPart σ).card + (rightPart σ).card = k := by
    rw [← card_eq_card_leftPart_add_card_rightPart σ, hcard]
  exact hsum ▸ SetLike.GradedMul.mul_mem
    (prodInlHom_mem_piece T₁ T₂ (hf₁ (S₁.coneMonomial_mem_piece _)))
    (prodInrHom_mem_piece T₁ T₂ (hf₂ (S₂.coneMonomial_mem_piece _)))

end ProdMap

end SimplicialFan

namespace Matroid

variable {α : Type} [Finite α] [DecidableEq α]

/-- Fan isomorphism between Bergman fans of propositionally equal matroids. -/
noncomputable def bergmanFanEqIso {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    (h : M₁ = M₂) : SimplicialFan.FanIso (bergmanFan M₁) (bergmanFan M₂) := by
  subst h
  exact SimplicialFan.FanIso.refl (bergmanFan M₁)

lemma bergmanFanEqIso_toEquiv_val {M₁ M₂ : Matroid α} [M₁.Loopless] [M₂.Loopless]
    (h : M₁ = M₂) (F : BergmanRay M₁) :
    ((bergmanFanEqIso h).toEquiv F).val = F.val := by
  subst h; rfl

section NonColoopPullback

omit [Finite α] [DecidableEq α] in
lemma not_isColoop_delete_loopless (M : Matroid α) [M.Loopless] {e : α} :
    (M ＼ {e}).Loopless :=
  coloop_delete_loopless M

omit [Finite α] [DecidableEq α] in
lemma not_isColoop_delete_rank (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e) :
    (M ＼ {e}).rank = M.rank :=
  deleteElem_rank_eq_of_not_isColoop hne

omit [Finite α] [DecidableEq α] in
lemma not_isColoop_delete_nonempty (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e)
    (hr : 1 ≤ M.rank) : (M ＼ {e}).Nonempty := by
  have hrN : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hne
  refine ⟨?_⟩
  by_contra hE
  rw [Set.not_nonempty_iff_eq_empty] at hE
  have h0 : (M ＼ {e}).rank = 0 := by rw [← rk_ground, hE, rk_empty]
  omega

omit [Finite α] [DecidableEq α] in
lemma not_isColoop_ground_sdiff_not_isFlat (M : Matroid α) {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) : ¬ M.IsFlat (M.E \ {e}) := by
  intro hF
  have hcl : M.closure (M.E \ {e}) = M.E := by
    by_contra hne_cl
    exact hne (isColoop_iff_sdiff_closure.mpr hne_cl)
  have hEq : M.E \ {e} = M.E := hF.closure.symm.trans hcl
  exact (hEq.symm.subset heE).2 rfl

omit [Finite α] [DecidableEq α] in
lemma isFlat_delete_sdiff_of_isFlat (M : Matroid α) {e : α} {F : Set α} (hF : M.IsFlat F) :
    (M ＼ {e}).IsFlat (F \ {e}) := by
  rw [isFlat_iff_closure_eq, delete_closure_eq]
  have hsd : (F \ {e}) \ {e} = F \ {e} := by ext x; simp
  rw [hsd]
  apply Set.Subset.antisymm
  · exact Set.sdiff_subset_sdiff_left
      ((M.closure_subset_closure Set.sdiff_subset).trans hF.closure.subset)
  · exact Set.subset_sdiff.mpr ⟨M.subset_closure _ (Set.sdiff_subset.trans hF.subset_ground),
      disjoint_sdiff_self_left⟩

/-- Deleting a non-coloop `e` sends any Bergman ray `F ≠ {e}` of `M` to the Bergman ray
`F \ {e}` of `M ＼ {e}`. -/
def nonColoopRaySdiff (M : Matroid α) {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    (F : BergmanRay M) (h1 : F.val ≠ {e}) : BergmanRay (M ＼ {e}) where
  val := F.val \ {e}
  isFlat := by
    simpa [Finset.coe_sdiff] using isFlat_delete_sdiff_of_isFlat M F.isFlat
  nonempty := by
    by_contra hne'
    rw [Finset.not_nonempty_iff_eq_empty] at hne'
    have hsub : F.val ⊆ {e} := Finset.sdiff_eq_empty_iff_subset.mp hne'
    obtain ⟨x, hx⟩ := F.nonempty
    exact h1 (Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hx) ▸ hx)))
  ssubset_ground := by
    have hsub : ((F.val \ {e} : Finset α) : Set α) ⊆ (M ＼ {e}).E := by
      rw [Finset.coe_sdiff, Finset.coe_singleton, delete_ground]
      exact Set.sdiff_subset_sdiff_left F.subset_ground
    refine ⟨hsub, fun hrev ↦ ?_⟩
    have hEqS : ((F.val \ {e} : Finset α) : Set α) = M.E \ {e} :=
      Set.Subset.antisymm (by rwa [delete_ground] at hsub) (by rwa [delete_ground] at hrev)
    by_cases heF : e ∈ F.val
    · have hFE : (F.val : Set α) = M.E := by
        apply Set.Subset.antisymm F.subset_ground
        intro x hx
        by_cases hxe : x = e
        · exact hxe ▸ heF
        · exact (Finset.mem_sdiff.mp (hEqS.symm.subset ⟨hx, hxe⟩)).1
      exact F.ssubset_ground.2 hFE.symm.subset
    · have hF_eq : (F.val : Set α) = M.E \ {e} := by
        rw [← hEqS, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
      exact not_isColoop_ground_sdiff_not_isFlat M heE hne (hF_eq ▸ F.isFlat)

/-- Canonical lift of a Bergman ray `H` of `M ＼ {e}` to its closure `M.closure H` in `M`. -/
noncomputable def nonColoopClosureLift (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e)
    (H : BergmanRay (M ＼ {e})) : BergmanRay M where
  val := (Set.toFinite (M.closure (H.val : Set α))).toFinset
  isFlat := by
    rw [Set.Finite.coe_toFinset]
    exact M.isFlat_closure _
  nonempty := by
    obtain ⟨x, hx⟩ := H.nonempty
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr (M.subset_closure _ (by
      intro y hy
      exact (by simpa [delete_ground] using H.subset_ground hy : y ∈ M.E ∧ y ≠ e).1) hx)⟩
  ssubset_ground := by
    rw [Set.Finite.coe_toFinset]
    refine ⟨M.closure_subset_ground _, fun hsub ↦ ?_⟩
    have hrk : M.rk (H.val : Set α) = M.rank := by
      rw [← rk_closure_eq, Set.Subset.antisymm (M.closure_subset_ground _) hsub, rk_ground]
    have hHrk : (M ＼ {e}).rk (H.val : Set α) = M.rk (H.val : Set α) := by
      rw [delete_rk_eq, Set.sdiff_singleton_eq_self (fun h ↦ coloopRay_notMem M H h)]
    have hlt := H.rk_lt_rank
    rw [hHrk, not_isColoop_delete_rank M hne] at hlt
    omega

omit [DecidableEq α] in
lemma nonColoopClosureLift_coe (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e)
    (H : BergmanRay (M ＼ {e})) :
    ((nonColoopClosureLift M hne H).val : Set α) = M.closure (H.val : Set α) :=
  Set.Finite.coe_toFinset _

lemma nonColoopClosureLift_sdiff (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e)
    (H : BergmanRay (M ＼ {e})) :
    (nonColoopClosureLift M hne H).val \ {e} = H.val := by
  apply Finset.coe_injective
  rw [Finset.coe_sdiff, Finset.coe_singleton, nonColoopClosureLift_coe]
  have hflat := H.isFlat.closure
  rw [delete_closure_eq] at hflat
  have heH : e ∉ (H.val : Set α) := fun h ↦ coloopRay_notMem M H h
  rwa [Set.sdiff_singleton_eq_self heH] at hflat

omit [DecidableEq α] in
lemma nonColoopClosureLift_rk (M : Matroid α) {e : α} (hne : ¬ M.IsColoop e)
    (H : BergmanRay (M ＼ {e})) :
    M.rk ((nonColoopClosureLift M hne H).val : Set α) = (M ＼ {e}).rk (H.val : Set α) := by
  rw [nonColoopClosureLift_coe, rk_closure_eq, delete_rk_eq,
    Set.sdiff_singleton_eq_self (fun h ↦ coloopRay_notMem M H h)]

/-- Non-coloop deletion pullback `θ : A^*(Σ_{M ＼ {e}}) →ₐ[ℝ] A^*(Σ_M)` sending
`x_H ↦ ∑_{F \ {e} = H} x_F`. -/
noncomputable def bhmpwPull (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    (bergmanFan (M ＼ {e})).ChowRing →ₐ[ℝ] (bergmanFan M).ChowRing :=
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  (bergmanFan (M ＼ {e})).liftChowHom
    (fun H ↦ ∑ F : BergmanRay M,
      if F.val \ {e} = H.val then (bergmanFan M).rayClass F else 0)
    (fun τ hτ ↦ by
      rw [mem_bergmanFan_cones_iff] at hτ
      change ¬(∀ A ∈ τ, ∀ B ∈ τ, A.val ⊆ B.val ∨ B.val ⊆ A.val) at hτ
      push Not at hτ
      obtain ⟨H₁, hH₁, H₂, hH₂, h12, h21⟩ := hτ
      have hne12 : H₁ ≠ H₂ := fun h ↦ h12 (h ▸ Subset.rfl)
      have hprod12 :
          (∑ F₁ : BergmanRay M,
            if F₁.val \ {e} = H₁.val then (bergmanFan M).rayClass F₁ else 0) *
          (∑ F₂ : BergmanRay M,
            if F₂.val \ {e} = H₂.val then (bergmanFan M).rayClass F₂ else 0) = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun F₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun F₂ _ ↦ ?_
        split_ifs with hF₁ hF₂
        · have hFne : F₁ ≠ F₂ := fun h ↦ hne12 (BergmanRay.ext (hF₁.symm.trans (h ▸ hF₂)))
          have hnot2 : ({F₁, F₂} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
            rw [mem_bergmanFan_cones_iff]
            intro hch
            rcases hch F₁ (by simp) F₂ (by simp) with hAB | hBA
            · exact h12 (hF₁ ▸ hF₂ ▸ Finset.sdiff_subset_sdiff hAB Subset.rfl)
            · exact h21 (hF₁ ▸ hF₂ ▸ Finset.sdiff_subset_sdiff hBA Subset.rfl)
          have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hFne] at h0
        · ring
        · ring
        · ring
      have hH₂' : H₂ ∈ τ.erase H₁ := Finset.mem_erase.mpr ⟨hne12.symm, hH₂⟩
      rw [← Finset.mul_prod_erase _ _ hH₁, ← Finset.mul_prod_erase _ _ hH₂', ← mul_assoc,
        hprod12, zero_mul])
    (fun f hf ↦ by
      obtain ⟨c, hc_sum, hcf⟩ := hf
      let cM : α → ℝ := fun i ↦ if i = e then 0 else c i
      have hEqG : groundFinset M = insert e (groundFinset (M ＼ {e})) := by
        ext i
        simp only [mem_groundFinset, Finset.mem_insert, delete_ground, Set.mem_sdiff,
          Set.mem_singleton_iff]
        exact ⟨fun hi ↦ by by_cases hie : i = e <;> [exact Or.inl hie; exact Or.inr ⟨hi, hie⟩],
          fun h ↦ h.elim (fun hi ↦ hi ▸ heE) And.left⟩
      have hcM_sum : ∑ i ∈ groundFinset M, cM i = 0 := by
        have he_notN : e ∉ groundFinset (M ＼ {e}) := by simp [mem_groundFinset, delete_ground]
        rw [hEqG, Finset.sum_insert he_notN]
        simp only [cM, ↓reduceIte, zero_add]
        have hcongr : ∑ i ∈ groundFinset (M ＼ {e}), (if i = e then 0 else c i) =
            ∑ i ∈ groundFinset (M ＼ {e}), c i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne_i : i ≠ e := (by simpa [delete_ground] using mem_groundFinset.mp hi :
              i ∈ M.E ∧ i ≠ e).2
            simp [hne_i]
        rw [hcongr, hc_sum]
      have hrel := (bergmanFan M).sum_smul_rayClass_eq_zero (⟨cM, hcM_sum, fun _ ↦ rfl⟩ :
        (fun F : BergmanRay M ↦ ∑ i ∈ F.val, cM i) ∈ (bergmanFan M).linForms)
      have hswap :
          (∑ H : BergmanRay (M ＼ {e}), f H • ∑ F : BergmanRay M,
            if F.val \ {e} = H.val then (bergmanFan M).rayClass F else 0) =
          ∑ F : BergmanRay M, (∑ i ∈ F.val, cM i) • (bergmanFan M).rayClass F := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        by_cases h1 : F.val = {e}
        · have hLHS : ∀ H : BergmanRay (M ＼ {e}), F.val \ {e} ≠ H.val := fun H hEq ↦ by
            rw [h1, Finset.sdiff_self] at hEq
            exact H.nonempty.ne_empty hEq.symm
          have hzero : (∑ H : BergmanRay (M ＼ {e}), f H •
              if F.val \ {e} = H.val then (bergmanFan M).rayClass F else 0) = 0 :=
            Finset.sum_eq_zero fun H _ ↦ by simp [hLHS H]
          rw [hzero, h1, Finset.sum_singleton]
          simp [cM]
        · let H₀ := nonColoopRaySdiff M heE hne F h1
          rw [Finset.sum_eq_single H₀]
          · have hEq : F.val \ {e} = H₀.val := rfl
            simp only [hEq, ↓reduceIte, hcf H₀]
            congr 1
            have hsum_sdiff : ∑ i ∈ F.val \ {e}, c i = ∑ i ∈ F.val, cM i := by
              by_cases heF : e ∈ F.val
              · rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ heF]
                simp only [cM, ↓reduceIte, zero_add]
                exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
              · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
                exact Finset.sum_congr rfl fun i hi ↦ by
                  simp [cM, show i ≠ e from fun h ↦ heF (h ▸ hi)]
            exact hsum_sdiff
          · intro H _ hHne
            have hneq : F.val \ {e} ≠ H.val := fun hEq ↦ hHne (BergmanRay.ext hEq.symm)
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ H₀) h
      exact hswap.trans hrel)

lemma bhmpwPull_rayClass (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (H : BergmanRay (M ＼ {e})) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H) =
      ∑ F : BergmanRay M, if F.val \ {e} = H.val then (bergmanFan M).rayClass F else 0 := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  unfold bhmpwPull
  exact (bergmanFan (M ＼ {e})).liftChowHom_rayClass _ _ _ H

lemma bhmpwPull_mem_piece (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) {k : ℕ}
    {a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (ha : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      a ∈ (bergmanFan (M ＼ {e})).piece k) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    bhmpwPull M heE hne a ∈ (bergmanFan M).piece k := by
  dsimp only at a ha ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  rw [(bergmanFan (M ＼ {e})).piece_eq_span_coneMonomial] at ha
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha₁ ha₂ ↦ by rw [map_add]; exact Submodule.add_mem _ ha₁ ha₂)
    (fun r _ _ ha₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha₁) ha
  rw [hEq, SimplicialFan.coneMonomial_def, map_prod]
  have hfac : ∀ H ∈ σ,
      bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H) ∈ (bergmanFan M).piece 1 := by
    intro H _
    rw [bhmpwPull_rayClass]
    refine Submodule.sum_mem _ fun F _ ↦ ?_
    split_ifs
    · exact (bergmanFan M).rayClass_mem_one F
    · exact Submodule.zero_mem _
  have hprod : ∀ (s : Finset (BergmanRay (M ＼ {e}))),
      (∀ H ∈ s, bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H) ∈ (bergmanFan M).piece 1) →
      (∏ H ∈ s, bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H)) ∈
        (bergmanFan M).piece s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using SetLike.GradedOne.one_mem
    | cons a s ha_not ih =>
      intro hs
      rw [Finset.prod_cons, Finset.card_cons, add_comm]
      exact SetLike.GradedMul.mul_mem (hs a (Finset.mem_cons_self a s))
        (ih fun H hH ↦ hs H (Finset.mem_cons_of_mem hH))
  exact hcard ▸ hprod σ hfac

/-- The non-coloop deletion pullback preserves nefness. -/
theorem isNef_bhmpwPull (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e)
    {h : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).piece 1}
    (hh : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).IsNef h) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    (bergmanFan M).IsNef ⟨bhmpwPull M heE hne h.1, bhmpwPull_mem_piece M heE hne h.2⟩ := by
  dsimp only at h hh ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  intro τ hτ
  rw [mem_bergmanFan_cones_iff] at hτ
  let τ' : Finset (BergmanRay (M ＼ {e})) :=
    Finset.univ.filter fun H ↦ ∃ F ∈ τ, F.val \ {e} = H.val
  have hτ' : τ' ∈ (bergmanFan (M ＼ {e})).cones := by
    rw [mem_bergmanFan_cones_iff]
    intro H₁ hH₁ H₂ hH₂
    obtain ⟨F₁, hF₁, hEq₁⟩ := (Finset.mem_filter.mp hH₁).2
    obtain ⟨F₂, hF₂, hEq₂⟩ := (Finset.mem_filter.mp hH₂).2
    rcases hτ F₁ hF₁ F₂ hF₂ with hsub | hsub
    · exact Or.inl (hEq₁ ▸ hEq₂ ▸ Finset.sdiff_subset_sdiff hsub Subset.rfl)
    · exact Or.inr (hEq₁ ▸ hEq₂ ▸ Finset.sdiff_subset_sdiff hsub Subset.rfl)
  obtain ⟨c, hc_eq, hc_zero, hc_nonneg⟩ := hh τ' hτ'
  let cM : BergmanRay M → ℝ := fun F ↦
    if h1 : F.val = {e} then 0 else c (nonColoopRaySdiff M heE hne F h1)
  refine ⟨cM, ?_, ?_, ?_⟩
  · change bhmpwPull M heE hne h.1 = ∑ F : BergmanRay M, cM F • (bergmanFan M).rayClass F
    rw [hc_eq, map_sum]
    simp_rw [map_smul, bhmpwPull_rayClass, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    by_cases h1 : F.val = {e}
    · have hLHS : ∀ H : BergmanRay (M ＼ {e}), F.val \ {e} ≠ H.val := fun H hEq ↦ by
        rw [h1, Finset.sdiff_self] at hEq
        exact H.nonempty.ne_empty hEq.symm
      have hzero : (∑ H : BergmanRay (M ＼ {e}), c H •
          if F.val \ {e} = H.val then (bergmanFan M).rayClass F else 0) = 0 :=
        Finset.sum_eq_zero fun H _ ↦ by simp [hLHS H]
      rw [hzero]; simp [cM, h1]
    · let H₀ := nonColoopRaySdiff M heE hne F h1
      rw [Finset.sum_eq_single H₀]
      · have hEq : F.val \ {e} = H₀.val := rfl
        simp only [hEq, ↓reduceIte, cM, h1, ↓reduceDIte, H₀]
      · intro H _ hHne
        have hneq : F.val \ {e} ≠ H.val := fun hEq ↦ hHne (BergmanRay.ext hEq.symm)
        simp [hneq]
      · intro h0; exact absurd (Finset.mem_univ H₀) h0
  · intro F hF
    by_cases h1 : F.val = {e}
    · simp [cM, h1]
    · simp only [cM, h1, ↓reduceDIte]
      exact hc_zero _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, hF, rfl⟩)
  · intro F _ hins
    by_cases h1 : F.val = {e}
    · simp [cM, h1]
    · simp only [cM, h1, ↓reduceDIte]
      let H₀ := nonColoopRaySdiff M heE hne F h1
      by_cases hmem : H₀ ∈ τ'
      · exact (hc_zero H₀ hmem).ge
      · refine hc_nonneg H₀ hmem ?_
        rw [mem_bergmanFan_cones_iff] at hins ⊢
        intro A hA B hB
        have hmem_ex : ∀ Q ∈ insert H₀ τ', ∃ R ∈ insert F τ, R.val \ {e} = Q.val := fun Q hQ ↦ by
          rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact ⟨F, Finset.mem_insert_self F τ, rfl⟩
          · obtain ⟨R, hR, hEq⟩ := (Finset.mem_filter.mp hQ').2
            exact ⟨R, Finset.mem_insert_of_mem hR, hEq⟩
        obtain ⟨R₁, hR₁, hEq₁⟩ := hmem_ex A hA
        obtain ⟨R₂, hR₂, hEq₂⟩ := hmem_ex B hB
        rcases hins R₁ hR₁ R₂ hR₂ with hsub | hsub
        · exact Or.inl (hEq₁ ▸ hEq₂ ▸ Finset.sdiff_subset_sdiff hsub Subset.rfl)
        · exact Or.inr (hEq₁ ▸ hEq₂ ▸ Finset.sdiff_subset_sdiff hsub Subset.rfl)

private lemma exists_mem_of_max_flatChain {N : Matroid α} [N.Loopless]
    {τ : Finset (BergmanRay N)} (hτ : τ ∈ (bergmanFan N).cones)
    (hcard : τ.card = (bergmanFan N).dim) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < N.rank) :
    ∃ H ∈ τ, N.rk (H.val : Set α) = k := by
  rw [mem_bergmanFan_cones_iff] at hτ
  rw [bergmanFan_dim] at hcard
  let img := τ.image (fun H : BergmanRay N ↦ N.rk (H.val : Set α))
  have hsub : img ⊆ Finset.Ico 1 N.rank := by
    intro r hr
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ico.mpr ⟨H.rk_pos, H.rk_lt_rank⟩
  have hcard_img : img.card = (Finset.Ico 1 N.rank).card := by
    rw [Finset.card_image_of_injOn (fun H₁ hH₁ H₂ hH₂ hEq ↦ isFlatChain_eq_of_rk_eq hτ hH₁ hH₂ hEq),
      hcard, Nat.card_Ico]
  have hEq : img = Finset.Ico 1 N.rank := Finset.eq_of_subset_of_card_le hsub hcard_img.ge
  have hk_mem : k ∈ img := hEq ▸ Finset.mem_Ico.mpr ⟨hk1, hkr⟩
  exact Finset.mem_image.mp hk_mem

/-- The non-coloop deletion pullback preserves top-degree evaluation:
`deg_{Σ_M}(θ(a)) = deg_{Σ_{M ＼ {e}}}(a)`. -/
theorem balancedDeg_bhmpwPull (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e)
    (a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).piece (bergmanFan (M ＼ {e})).dim) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPull M heE hne a.1, by
        have hdim : (bergmanFan (M ＼ {e})).dim = (bergmanFan M).dim := by
          rw [bergmanFan_dim, bergmanFan_dim, not_isColoop_delete_rank M hne]
        exact hdim ▸ bhmpwPull_mem_piece M heE hne a.2⟩ =
      (bergmanFan (M ＼ {e})).balancedDeg (isBalanced_bergmanFan (M ＼ {e})) a := by
  dsimp only at a ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  have hdim : (bergmanFan (M ＼ {e})).dim = (bergmanFan M).dim := by
    rw [bergmanFan_dim, bergmanFan_dim, not_isColoop_delete_rank M hne]
  let φ : (bergmanFan (M ＼ {e})).piece (bergmanFan (M ＼ {e})).dim →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨bhmpwPull M heE hne x.1, hdim ▸ bhmpwPull_mem_piece M heE hne x.2⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change bhmpwPull M heE hne (x.1 + y.1) = _; exact map_add _ _ _
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        refine (congrArg ((bergmanFan M).balancedDeg (isBalanced_bergmanFan M)) ?_).trans
          (map_smul _ r _)
        apply Subtype.ext
        change bhmpwPull M heE hne (r • x.1) = _; exact map_smul _ _ _ }
  have hEq : φ = (bergmanFan (M ＼ {e})).balancedDeg (isBalanced_bergmanFan (M ＼ {e})) := by
    refine (bergmanFan (M ＼ {e})).linearMap_piece_dim_eq_of_coneMonomial fun τ hτ hcard ↦ ?_
    rw [(bergmanFan (M ＼ {e})).balancedDeg_coneMonomial (isBalanced_bergmanFan (M ＼ {e})) hτ hcard]
    change (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).coneMonomial τ), _⟩ = 1
    let f₀ := nonColoopClosureLift M hne
    have hτ_img_cone : τ.image f₀ ∈ (bergmanFan M).cones := by
      rw [mem_bergmanFan_cones_iff] at hτ ⊢
      intro F₁ hF₁ F₂ hF₂
      obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp hF₁
      obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp hF₂
      rcases hτ H₁ hH₁ H₂ hH₂ with hsub | hsub
      · left; rw [← Finset.coe_subset, nonColoopClosureLift_coe, nonColoopClosureLift_coe]
        exact M.closure_subset_closure (Finset.coe_subset.mpr hsub)
      · right; rw [← Finset.coe_subset, nonColoopClosureLift_coe, nonColoopClosureLift_coe]
        exact M.closure_subset_closure (Finset.coe_subset.mpr hsub)
    have hf₀_inj : Function.Injective f₀ := fun H₁ H₂ h ↦ by
      have h1 := nonColoopClosureLift_sdiff M hne H₁
      have h2 := nonColoopClosureLift_sdiff M hne H₂
      exact BergmanRay.ext (h1.symm.trans ((congrArg (·.val \ {e}) h).trans h2))
    have hτ_img_card : (τ.image f₀).card = (bergmanFan M).dim := by
      rw [Finset.card_image_of_injective _ hf₀_inj, hcard, hdim]
    have hpull_eq : bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).coneMonomial τ) =
        (bergmanFan M).coneMonomial (τ.image f₀) := by
      rw [SimplicialFan.coneMonomial_def, map_prod]
      have hfac : ∀ H ∈ τ, bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass H) =
          ∑ F ∈ Finset.univ.filter (fun F : BergmanRay M ↦ F.val \ {e} = H.val),
            (bergmanFan M).rayClass F := fun H _ ↦ by
        rw [bhmpwPull_rayClass, Finset.sum_filter]
      rw [Finset.prod_congr rfl hfac, ← Finset.prod_coe_sort τ, Finset.prod_univ_sum]
      rw [Finset.sum_eq_single (fun H : {H // H ∈ τ} ↦ f₀ H.1)]
      · rw [SimplicialFan.coneMonomial_def, Finset.prod_image (fun _ _ _ _ h ↦ hf₀_inj h)]
        exact Finset.prod_coe_sort τ (fun H ↦ (bergmanFan M).rayClass (f₀ H))
      · intro g hg hgne
        have hmem_g : ∀ (H : BergmanRay (M ＼ {e})) (hH : H ∈ τ),
            (g ⟨H, hH⟩).val \ {e} = H.val := fun H hH ↦
          (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hg) ⟨H, hH⟩)).2
        have hbad_ne : (τ.attach.filter fun x ↦ g x ≠ f₀ x.1).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hgne; funext x
          by_contra hne_x
          exact (Finset.eq_empty_iff_forall_notMem.mp hempty x)
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ x, hne_x⟩)
        obtain ⟨x_max, hx_max, hmax⟩ :=
          Finset.exists_max_image _ (fun x : {H // H ∈ τ} ↦ (M ＼ {e}).rk (x.1.val : Set α)) hbad_ne
        have hne_max : g x_max ≠ f₀ x_max.1 := (Finset.mem_filter.mp hx_max).2
        have hsub_cl : ((f₀ x_max.1).val : Set α) ⊆ ((g x_max).val : Set α) := by
          have hHsub : (x_max.1.val : Set α) ⊆ ((g x_max).val : Set α) := by
            have hs := hmem_g x_max.1 x_max.2
            exact hs ▸ Finset.coe_subset.mpr Finset.sdiff_subset
          have hcl := (M.closure_subset_closure hHsub).trans (g x_max).isFlat.closure.subset
          simpa [f₀, nonColoopClosureLift] using hcl
        have hlt_rk : (M ＼ {e}).rk (x_max.1.val : Set α) < M.rk ((g x_max).val : Set α) := by
          rw [← nonColoopClosureLift_rk M hne x_max.1]
          exact lt_of_le_of_ne (M.rk_mono hsub_cl) fun hEq ↦ hne_max (BergmanRay.ext
            (Finset.coe_injective (eq_of_isFlat_subset_of_rk_eq
              (f₀ x_max.1).isFlat (g x_max).isFlat hsub_cl hEq).symm))
        have hle_rk : M.rk ((g x_max).val : Set α) ≤ (M ＼ {e}).rk (x_max.1.val : Set α) + 1 := by
          have hsub_ins : ((g x_max).val : Set α) ⊆ insert e (x_max.1.val : Set α) := by
            intro y hy
            by_cases hye : y = e
            · rw [hye]; exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem e (hmem_g x_max.1 x_max.2 ▸
                Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr hye⟩)
          have h1 := M.rk_mono hsub_ins
          have h2 : M.rk (insert e (x_max.1.val : Set α)) ≤ M.rk (x_max.1.val : Set α) + 1 :=
            M.rk_insert_le (M.isRkFinite_set _) e
          have h3 : (M ＼ {e}).rk (x_max.1.val : Set α) = M.rk (x_max.1.val : Set α) := by
            rw [delete_rk_eq, Set.sdiff_singleton_eq_self (fun h ↦ coloopRay_notMem M x_max.1 h)]
          omega
        have hrk_eq : M.rk ((g x_max).val : Set α) = (M ＼ {e}).rk (x_max.1.val : Set α) + 1 := by
          omega
        have hk_lt : (M ＼ {e}).rk (x_max.1.val : Set α) + 1 < (M ＼ {e}).rank := by
          rw [not_isColoop_delete_rank M hne]
          have := (g x_max).rk_lt_rank
          omega
        obtain ⟨H', hH'τ, hH'rk⟩ := exists_mem_of_max_flatChain hτ hcard (by omega) hk_lt
        let x' : {H // H ∈ τ} := ⟨H', hH'τ⟩
        have hx'_ne : x' ≠ x_max := fun h ↦ by
          have := congrArg (fun x : {H // H ∈ τ} ↦ (M ＼ {e}).rk (x.1.val : Set α)) h
          dsimp only [x'] at this; omega
        have hg_x' : g x' = f₀ H' := by
          by_contra hbad'
          have hle := hmax x' (Finset.mem_filter.mpr ⟨Finset.mem_attach _ x', hbad'⟩)
          dsimp only [x'] at hle; omega
        have hrk_same : M.rk ((g x_max).val : Set α) = M.rk ((g x').val : Set α) := by
          rw [hrk_eq, hg_x', nonColoopClosureLift_rk M hne H', hH'rk]
        have hg_ne : g x_max ≠ g x' := fun h ↦
          hx'_ne (Subtype.ext (BergmanRay.ext
            ((hmem_g H' hH'τ).symm.trans ((congrArg (·.val \ {e}) h.symm).trans
              (hmem_g x_max.1 x_max.2)))))
        have hnot2 : ({g x_max, g x'} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch (g x_max) (by simp) (g x') (by simp) with hsub | hsub
          · exact hg_ne (BergmanRay.ext (Finset.coe_injective
              (eq_of_isFlat_subset_of_rk_eq (g x_max).isFlat (g x').isFlat
                (Finset.coe_subset.mpr hsub) hrk_same)))
          · exact hg_ne.symm (BergmanRay.ext (Finset.coe_injective
              (eq_of_isFlat_subset_of_rk_eq (g x').isFlat (g x_max).isFlat
                (Finset.coe_subset.mpr hsub) hrk_same.symm)))
        have hpair0 : (bergmanFan M).rayClass (g x_max) * (bergmanFan M).rayClass (g x') = 0 := by
          have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hg_ne] at h0
        have hx'mem : x' ∈ Finset.univ.erase x_max :=
          Finset.mem_erase.mpr ⟨hx'_ne, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x_max),
          ← Finset.mul_prod_erase _ _ hx'mem, ← mul_assoc, hpair0, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Fintype.mem_piFinset]
        intro x
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonColoopClosureLift_sdiff M hne x.1⟩
    have hdeg := (bergmanFan M).balancedDeg_coneMonomial (isBalanced_bergmanFan M)
      hτ_img_cone hτ_img_card
    rw [← hdeg]; congr 1; apply Subtype.ext; exact hpull_eq
  exact LinearMap.congr_fun hEq a

end NonColoopPullback

section BhmpwMaps

/-- The BHMPW index set `S_e` for a non-coloop `e ∈ M.E`: proper nonempty flats `G` of `M` not
containing `e` such that `insert e G` is also a proper flat of `M`. -/
structure BhmpwIdx (M : Matroid α) (e : α) where
  /-- The underlying proper nonempty flat `G` of `M` not containing `e`. -/
  ray : BergmanRay M
  notMem : e ∉ ray.val
  plus_isFlat : M.IsFlat (insert e (ray.val : Set α))
  plus_ssubset : insert e (ray.val : Set α) ⊂ M.E

omit [Finite α] [DecidableEq α] in
lemma BhmpwIdx.ext {M : Matroid α} {e : α} {G₁ G₂ : BhmpwIdx M e} (h : G₁.ray = G₂.ray) :
    G₁ = G₂ := by
  cases G₁; cases G₂; cases h; rfl

noncomputable instance instFintypeBhmpwIdx (M : Matroid α) (e : α) : Fintype (BhmpwIdx M e) :=
  Fintype.ofInjective (fun G : BhmpwIdx M e ↦ G.ray) (fun _ _ h ↦ BhmpwIdx.ext h)

/-- The flat `G⁺ = insert e G` as a Bergman ray of `M`. -/
def BhmpwIdx.plus {M : Matroid α} {e : α} (G : BhmpwIdx M e) : BergmanRay M where
  val := insert e G.ray.val
  isFlat := by simpa [Finset.coe_insert] using G.plus_isFlat
  nonempty := Finset.insert_nonempty e G.ray.val
  ssubset_ground := by simpa [Finset.coe_insert] using G.plus_ssubset

/-- The flat `G` viewed as a Bergman ray of `M ＼ {e}`. -/
def BhmpwIdx.delRay {M : Matroid α} {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    (G : BhmpwIdx M e) : BergmanRay (M ＼ {e}) where
  val := G.ray.val
  isFlat := by
    have h := isFlat_delete_sdiff_of_isFlat M (e := e) G.ray.isFlat
    rwa [Set.sdiff_singleton_eq_self (fun hmem ↦ G.notMem hmem)] at h
  nonempty := G.ray.nonempty
  ssubset_ground := by
    have hsub : (G.ray.val : Set α) ⊆ (M ＼ {e}).E := by
      rw [delete_ground]
      exact Set.subset_sdiff.mpr ⟨G.ray.subset_ground,
        Set.disjoint_singleton_right.mpr (fun hmem ↦ G.notMem hmem)⟩
    refine ⟨hsub, fun hrev ↦ not_isColoop_ground_sdiff_not_isFlat M heE hne ?_⟩
    have hEq : (G.ray.val : Set α) = M.E \ {e} :=
      Set.Subset.antisymm (by rwa [delete_ground] at hsub) (by rwa [delete_ground] at hrev)
    exact hEq ▸ G.ray.isFlat

omit [Finite α] in
lemma BhmpwIdx.isColoop_restrict {M : Matroid α} {e : α} (G : BhmpwIdx M e) :
    (M ↾ (G.plus.val : Set α)).IsColoop e := by
  have heG : e ∈ (M ↾ (G.plus.val : Set α)).E := by
    rw [restrict_ground_eq]; exact Finset.mem_insert_self e _
  rw [isColoop_iff_sdiff_closure]
  intro hEq
  have hsd : (M ↾ (G.plus.val : Set α)).E \ {e} = (G.ray.val : Set α) := by
    rw [restrict_ground_eq]
    change ((insert e G.ray.val : Finset α) : Set α) \ {e} = (G.ray.val : Set α)
    rw [Finset.coe_insert, Set.insert_sdiff_self_of_notMem (fun h ↦ G.notMem h)]
  have hsubGP : (G.ray.val : Set α) ⊆ (G.plus.val : Set α) :=
    Finset.coe_subset.mpr (Finset.subset_insert e G.ray.val)
  rw [hsd, M.restrict_closure_eq hsubGP G.plus.subset_ground, G.ray.isFlat.closure] at hEq
  have h1 : e ∈ (G.ray.val : Set α) ∩ (G.plus.val : Set α) := hEq.symm.subset heG
  exact G.notMem h1.1

omit [Finite α] in
lemma BhmpwIdx.restrict_delete_eq {M : Matroid α} {e : α} (G : BhmpwIdx M e) :
    (M ↾ (G.plus.val : Set α)) ＼ {e} = M ↾ (G.ray.val : Set α) := by
  rw [delete_eq_restrict, restrict_ground_eq, restrict_restrict_eq _ Set.sdiff_subset]
  congr 1
  change ((insert e G.ray.val : Finset α) : Set α) \ {e} = (G.ray.val : Set α)
  rw [Finset.coe_insert, Set.insert_sdiff_self_of_notMem (fun h ↦ G.notMem h)]

omit [Finite α] [DecidableEq α] in
lemma BhmpwIdx.del_restrict_eq {M : Matroid α} {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    (G : BhmpwIdx M e) :
    (M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α) = M ↾ (G.ray.val : Set α) := by
  change (M ＼ {e}) ↾ (G.ray.val : Set α) = M ↾ (G.ray.val : Set α)
  rw [delete_eq_restrict]
  exact restrict_restrict_eq M (Set.subset_sdiff.mpr ⟨G.ray.subset_ground,
    Set.disjoint_singleton_right.mpr (fun h ↦ G.notMem h)⟩)

lemma BhmpwIdx.restrict_plus_rank_ge_two {M : Matroid α} [M.Loopless] {e : α} (G : BhmpwIdx M e) :
    2 ≤ (M ↾ (G.plus.val : Set α)).rank := by
  have hcol := G.isColoop_restrict
  have hr := coloop_delete_rank (M ↾ (G.plus.val : Set α)) hcol
  rw [G.restrict_delete_eq, restrict_rank_eq M] at hr
  have hpos := G.ray.rk_pos
  omega

/-- The BHMPW summand fan `B_G = Σ_{M ↾ G} × Σ_{M ／ G⁺}`. -/
noncomputable abbrev bhmpwBaseFan (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    SimplicialFan (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
      BergmanRay (M ／ (G.plus.val : Set α))) :=
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  (bergmanFan (M ↾ (G.ray.val : Set α))).prod (bergmanFan (M ／ (G.plus.val : Set α)))

lemma bhmpwBaseFan_dim (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e)
    (hr3 : 3 ≤ M.rank) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bhmpwBaseFan M G).dim + 2 = (bergmanFan M).dim := by
  dsimp only
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  rw [SimplicialFan.prod_dim, bergmanFan_dim, bergmanFan_dim, bergmanFan_dim]
  have h1 : (M ↾ (G.ray.val : Set α)).rank = M.rk (G.ray.val : Set α) :=
    restrict_rank_eq M
  have h2 : (M ／ (G.plus.val : Set α)).rank + M.rk (G.plus.val : Set α) = M.rank :=
    contract_rank_add_rk_eq M (G.plus.val : Set α)
  have h3 : M.rk (G.ray.val : Set α) + 1 = M.rk (G.plus.val : Set α) := by
    have hcol := G.isColoop_restrict
    have hr := coloop_delete_rank (M ↾ (G.plus.val : Set α)) hcol
    rw [G.restrict_delete_eq, restrict_rank_eq M,
      restrict_rank_eq M] at hr
    exact hr
  have hpos1 := G.ray.rk_pos
  have hlt := G.plus.rk_lt_rank
  omega

/-- Every Bergman ray of `M ／ G⁺` is also a Bergman ray of `(M ＼ {e}) ／ G`. -/
def bhmpwContractIncl (M : Matroid α) {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    (G : BhmpwIdx M e) (K : BergmanRay (M ／ (G.plus.val : Set α))) :
    BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)) where
  val := K.val
  isFlat := by
    rw [contract_isFlat_iff_of_isFlat (G.delRay heE hne).isFlat]
    have hK := (contract_isFlat_iff_of_isFlat G.plus.isFlat).mp K.isFlat
    have hdj : Disjoint (G.ray.val : Set α) (K.val : Set α) :=
      hK.2.mono_left (Finset.coe_subset.mpr (Finset.subset_insert e G.ray.val))
    have heK : e ∉ (K.val : Set α) :=
      Set.disjoint_left.mp hK.2 (Finset.mem_insert_self e _)
    have hEqU : ((G.plus.val : Set α) ∪ (K.val : Set α)) \ {e} =
        ((G.delRay heE hne).val : Set α) ∪ (K.val : Set α) := by
      change ((((insert e G.ray.val : Finset α) : Set α) ∪ (K.val : Set α)) \ {e}) =
        (G.ray.val : Set α) ∪ (K.val : Set α)
      rw [Finset.coe_insert, Set.insert_union,
        Set.insert_sdiff_self_of_notMem (by
          simp only [Set.mem_union, not_or]; exact ⟨fun h ↦ G.notMem h, heK⟩)]
    refine ⟨hEqU ▸ isFlat_delete_sdiff_of_isFlat M hK.1, hdj⟩
  nonempty := K.nonempty
  ssubset_ground := by
    have hE : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).E =
        (M ／ (G.plus.val : Set α)).E := by
      rw [contract_ground, contract_ground, delete_ground]
      change (M.E \ {e}) \ (G.ray.val : Set α) = M.E \ ((insert e G.ray.val : Finset α) : Set α)
      ext x
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by
          rw [Finset.coe_insert]; rintro (rfl | hx)
          · exact h2 rfl
          · exact h3 hx⟩,
        fun ⟨h1, h2⟩ ↦ by
          simp only [Finset.coe_insert, Set.mem_insert_iff, not_or] at h2
          exact ⟨⟨h1, h2.1⟩, h2.2⟩⟩
    exact hE ▸ K.ssubset_ground

omit [Finite α] in
lemma bhmpwContractIncl_inj (M : Matroid α) {e : α} (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    (G : BhmpwIdx M e) : Function.Injective (bhmpwContractIncl M heE hne G) :=
  fun _ _ h ↦ BergmanRay.ext (congrArg
    (fun R : BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)) ↦ R.val) h)

/-- Contraction restriction homomorphism
`σ_G : A^*(Σ_{(M ＼ {e}) ／ G}) →ₐ[ℝ] A^*(Σ_{M ／ G⁺})` killing rays not flat in `M ／ G⁺`. -/
noncomputable def bhmpwSigma (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
      contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).ChowRing →ₐ[ℝ]
      (bergmanFan (M ／ (G.plus.val : Set α))).ChowRing :=
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let j := bhmpwContractIncl M heE hne G
  (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).liftChowHom
    (fun K ↦ ∑ K' : BergmanRay (M ／ (G.plus.val : Set α)),
      if j K' = K then (bergmanFan (M ／ (G.plus.val : Set α))).rayClass K' else 0)
    (fun τ hτ ↦ by
      rw [mem_bergmanFan_cones_iff] at hτ
      change ¬(∀ A ∈ τ, ∀ B ∈ τ, A.val ⊆ B.val ∨ B.val ⊆ A.val) at hτ
      push Not at hτ
      obtain ⟨K₁, hK₁, K₂, hK₂, h12, h21⟩ := hτ
      have hne12 : K₁ ≠ K₂ := fun h ↦ h12 (h ▸ Subset.rfl)
      have hprod12 :
          (∑ A : BergmanRay (M ／ (G.plus.val : Set α)),
            if j A = K₁ then (bergmanFan (M ／ (G.plus.val : Set α))).rayClass A else 0) *
          (∑ B : BergmanRay (M ／ (G.plus.val : Set α)),
            if j B = K₂ then (bergmanFan (M ／ (G.plus.val : Set α))).rayClass B else 0) = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun A _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        split_ifs with hA hB
        · have hABne : A ≠ B := fun h ↦ hne12 (hA.symm.trans (h ▸ hB))
          have hnot2 : ({A, B} : Finset (BergmanRay (M ／ (G.plus.val : Set α)))) ∉
              (bergmanFan (M ／ (G.plus.val : Set α))).cones := by
            rw [mem_bergmanFan_cones_iff]
            intro hch
            have hAv : A.val = K₁.val := congrArg (fun R : BergmanRay _ ↦ R.val) hA
            have hBv : B.val = K₂.val := congrArg (fun R : BergmanRay _ ↦ R.val) hB
            rcases hch A (by simp) B (by simp) with hAB | hBA
            · exact h12 (hAv ▸ hBv ▸ hAB)
            · exact h21 (hAv ▸ hBv ▸ hBA)
          have h0 := (bergmanFan (M ／ (G.plus.val : Set α))).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hABne] at h0
        · ring
        · ring
        · ring
      have hK₂' : K₂ ∈ τ.erase K₁ := Finset.mem_erase.mpr ⟨hne12.symm, hK₂⟩
      rw [← Finset.mul_prod_erase _ _ hK₁, ← Finset.mul_prod_erase _ _ hK₂', ← mul_assoc,
        hprod12, zero_mul])
    (fun f hf ↦ by
      obtain ⟨c, hc_sum, hcf⟩ := hf
      have hE : groundFinset (M ／ (G.plus.val : Set α)) =
          groundFinset ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)) := by
        ext x
        simp only [mem_groundFinset, contract_ground, delete_ground, Set.mem_sdiff,
          Set.mem_singleton_iff]
        change x ∈ M.E ∧ x ∉ ((insert e G.ray.val : Finset α) : Set α) ↔
          (x ∈ M.E ∧ x ≠ e) ∧ x ∉ (G.ray.val : Set α)
        simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; tauto
      have hfR : (fun K' : BergmanRay (M ／ (G.plus.val : Set α)) ↦ ∑ i ∈ K'.val, c i) ∈
          (bergmanFan (M ／ (G.plus.val : Set α))).linForms :=
        ⟨c, hE.symm ▸ hc_sum, fun _ ↦ rfl⟩
      have hrel := (bergmanFan (M ／ (G.plus.val : Set α))).sum_smul_rayClass_eq_zero hfR
      refine Eq.trans ?_ hrel
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K' _ ↦ ?_
      rw [Finset.sum_eq_single (j K')]
      · simp only [↓reduceIte, hcf (j K')]; rfl
      · intro K _ hKne; simp only [hKne.symm, ↓reduceIte, smul_zero]
      · intro h; exact absurd (Finset.mem_univ (j K')) h)

lemma bhmpwSigma_rayClass_incl (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) (K' : BergmanRay (M ／ (G.plus.val : Set α))) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
      contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwSigma M heE hne G ((bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).rayClass
      (bhmpwContractIncl M heE hne G K')) =
      (bergmanFan (M ／ (G.plus.val : Set α))).rayClass K' := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  unfold bhmpwSigma
  rw [(bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).liftChowHom_rayClass]
  rw [Finset.sum_eq_single K']
  · simp
  · intro A _ hAne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (bhmpwContractIncl_inj M heE hne G h) hAne
  · intro h; exact absurd (Finset.mem_univ K') h

lemma bhmpwSigma_rayClass_of_notMem (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e)
    (K : BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)))
    (hnot : ∀ K' : BergmanRay (M ／ (G.plus.val : Set α)), bhmpwContractIncl M heE hne G K' ≠ K) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
      contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwSigma M heE hne G
      ((bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).rayClass K) = 0 := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  unfold bhmpwSigma
  rw [(bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).liftChowHom_rayClass]
  exact Finset.sum_eq_zero fun A _ ↦ by simp [hnot A]

lemma bhmpwSigma_mem_piece (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) {k : ℕ}
    {x : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
        contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
      (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).ChowRing}
    (hx : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
        contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
      x ∈ (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).piece k) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
      contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwSigma M heE hne G x ∈ (bergmanFan (M ／ (G.plus.val : Set α))).piece k := by
  dsimp only at x hx ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  rw [(bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).piece_eq_span_coneMonomial] at hx
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rw [hEq, SimplicialFan.coneMonomial_def, map_prod]
  have hfac : ∀ K ∈ σ, bhmpwSigma M heE hne G
      ((bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))).rayClass K) ∈
      (bergmanFan (M ／ (G.plus.val : Set α))).piece 1 := fun K _ ↦ by
    by_cases hex : ∃ K', bhmpwContractIncl M heE hne G K' = K
    · obtain ⟨K', rfl⟩ := hex
      rw [bhmpwSigma_rayClass_incl]; exact (bergmanFan _).rayClass_mem_one K'
    · push Not at hex
      rw [bhmpwSigma_rayClass_of_notMem _ _ _ _ _ hex]; exact Submodule.zero_mem _
  have hprod : ∀ (s : Finset (BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)))),
      (∀ K ∈ s, bhmpwSigma M heE hne G ((bergmanFan _).rayClass K) ∈ (bergmanFan _).piece 1) →
      (∏ K ∈ s, bhmpwSigma M heE hne G ((bergmanFan _).rayClass K)) ∈
        (bergmanFan (M ／ (G.plus.val : Set α))).piece s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using SetLike.GradedOne.one_mem
    | cons a s ha_not ih =>
      intro hs
      rw [Finset.prod_cons, Finset.card_cons, add_comm]
      exact SetLike.GradedMul.mul_mem (hs a (Finset.mem_cons_self a s))
        (ih fun K hK ↦ hs K (Finset.mem_cons_of_mem hK))
  exact hcard ▸ hprod σ hfac

/-- The star-factor pullback `ρ_G : A^*(Σ_{M ＼ {e}}) →ₐ[ℝ] A^*(B_G)`. -/
noncomputable def bhmpwRho (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bergmanFan (M ＼ {e})).ChowRing →ₐ[ℝ] (bhmpwBaseFan M G).ChowRing :=
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α)).Loopless :=
    restr_is_loopless (M ＼ {e}) (G.delRay heE hne).subset_ground
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let eqIso := bergmanFanEqIso (G.del_restrict_eq heE hne)
  (SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)).comp
    ((bergmanFanStarIso (M ＼ {e}) (G.delRay heE hne)).chowEquiv.toAlgHom.comp
      ((bergmanFan (M ＼ {e})).starPull (G.delRay heE hne)))

lemma bhmpwRho_mem_piece (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e) {k : ℕ}
    {a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (ha : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      a ∈ (bergmanFan (M ＼ {e})).piece k) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwRho M heE hne G a ∈ (bhmpwBaseFan M G).piece k := by
  dsimp only at a ha ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α)).Loopless :=
    restr_is_loopless (M ＼ {e}) (G.delRay heE hne).subset_ground
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  exact SimplicialFan.prodMap_mem_piece
    (fun h ↦ (bergmanFanEqIso (G.del_restrict_eq heE hne)).chowEquiv_mem_piece h)
    (fun h ↦ bhmpwSigma_mem_piece M heE hne G h)
    ((bergmanFanStarIso (M ＼ {e}) (G.delRay heE hne)).chowEquiv_mem_piece
      ((bergmanFan (M ＼ {e})).starPull_mem_piece (G.delRay heE hne) ha))

/-- The star-factor pullback `ρ_G` preserves ampleness. -/
theorem isAmple_bhmpwRho (M : Matroid α) [M.Loopless] {e : α} (heE : e ∈ M.E)
    (hne : ¬ M.IsColoop e) (G : BhmpwIdx M e)
    {h : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).piece 1}
    (hh : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).IsAmple h) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bhmpwBaseFan M G).IsAmple ⟨bhmpwRho M heE hne G h.1, bhmpwRho_mem_piece M heE hne G h.2⟩ := by
  dsimp only at h hh ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α)).Loopless :=
    restr_is_loopless (M ＼ {e}) (G.delRay heE hne).subset_ground
  let _ : ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)).Loopless :=
    contract_loopless_of_isFlat (M ＼ {e}) (G.delRay heE hne).isFlat
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let eqIso := bergmanFanEqIso (G.del_restrict_eq heE hne)
  let starIso := bergmanFanStarIso (M ＼ {e}) (G.delRay heE hne)
  let h₁ := (hh.starPull (G.delRay heE hne)).fanIso starIso
  let emb : (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕ BergmanRay (M ／ (G.plus.val : Set α))) ↪
      (BergmanRay ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α)) ⊕
        BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α))) :=
    ⟨Sum.map eqIso.toEquiv.symm (bhmpwContractIncl M heE hne G), fun x y hxy ↦ by
      cases x <;> cases y <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at hxy
      · exact congrArg Sum.inl (eqIso.toEquiv.symm.injective hxy)
      · exact congrArg Sum.inr (bhmpwContractIncl_inj M heE hne G hxy)⟩
  have hcone : ∀ σ : Finset _, σ ∈ (bhmpwBaseFan M G).cones →
      σ.map emb ∈ ((bergmanFan ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α))).prod
        (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)))).cones := by
    intro σ hσ
    rw [SimplicialFan.mem_prod_cones_iff] at hσ ⊢
    constructor
    · have hL : SimplicialFan.leftPart (σ.map emb) =
          (SimplicialFan.leftPart σ).map eqIso.toEquiv.symm.toEmbedding := by
        ext H
        simp only [SimplicialFan.mem_leftPart, Finset.mem_map]
        constructor
        · rintro ⟨x, hx, hEq⟩
          cases x with
          | inl A =>
            exact ⟨A, hx, Sum.inl.inj hEq⟩
          | inr _ => dsimp only [emb, Function.Embedding.coeFn_mk, Sum.map_inr] at hEq; cases hEq
        · rintro ⟨A, hA, rfl⟩
          exact ⟨Sum.inl A, hA, rfl⟩
      rw [hL]
      exact (eqIso.symm.cones_iff _).mp hσ.1
    · have hσ2 := (mem_bergmanFan_cones_iff _).mp hσ.2
      rw [mem_bergmanFan_cones_iff]
      intro A hA B hB
      obtain ⟨x, hx, hEqx⟩ := Finset.mem_map.mp (SimplicialFan.mem_rightPart.mp hA)
      obtain ⟨y, hy, hEqy⟩ := Finset.mem_map.mp (SimplicialFan.mem_rightPart.mp hB)
      cases x with
      | inl _ => dsimp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl] at hEqx; cases hEqx
      | inr K₁ =>
        cases y with
        | inl _ => dsimp only [emb, Function.Embedding.coeFn_mk, Sum.map_inl] at hEqy; cases hEqy
        | inr K₂ =>
          have h1 : bhmpwContractIncl M heE hne G K₁ = A := Sum.inr.inj hEqx
          have h2 : bhmpwContractIncl M heE hne G K₂ = B := Sum.inr.inj hEqy
          have hK₁ : K₁ ∈ SimplicialFan.rightPart σ := SimplicialFan.mem_rightPart.mpr hx
          have hK₂ : K₂ ∈ SimplicialFan.rightPart σ := SimplicialFan.mem_rightPart.mpr hy
          simpa [← h1, ← h2, bhmpwContractIncl] using hσ2 K₁ hK₁ K₂ hK₂
  intro τ hτ
  obtain ⟨c, hc_eq, hc_zero, hc_pos⟩ := h₁ (τ.map emb) (hcone τ hτ)
  refine ⟨fun v ↦ c (emb v), ?_, ?_, ?_⟩
  · change SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
      (starIso.chowEquiv ((bergmanFan (M ＼ {e})).starPull (G.delRay heE hne) h.1)) = _
    have hc_eq' : starIso.chowEquiv
        ((bergmanFan (M ＼ {e})).starPull (G.delRay heE hne) h.1) =
        ∑ v, c v • ((bergmanFan ((M ＼ {e}) ↾ ((G.delRay heE hne).val : Set α))).prod
          (bergmanFan ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)))).rayClass v := hc_eq
    rw [hc_eq', map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    · refine Fintype.sum_equiv eqIso.toEquiv _ _ fun H ↦ ?_
      rw [map_smul, SimplicialFan.prodMap_rayClass_inl]
      change c (Sum.inl H) • SimplicialFan.prodInlHom _ _ (eqIso.chowEquiv _) = _
      rw [eqIso.chowEquiv_rayClass, SimplicialFan.prodInlHom_rayClass]
      change c (Sum.inl H) • _ = c (Sum.inl (eqIso.toEquiv.symm (eqIso.toEquiv H))) • _
      rw [Equiv.symm_apply_apply]
    · have hR : ∀ K : BergmanRay ((M ＼ {e}) ／ ((G.delRay heE hne).val : Set α)),
          SimplicialFan.prodMap eqIso.chowEquiv.toAlgHom (bhmpwSigma M heE hne G)
            (c (Sum.inr K) • ((bergmanFan _).prod (bergmanFan _)).rayClass (Sum.inr K)) =
          ∑ K' : BergmanRay (M ／ (G.plus.val : Set α)),
            if bhmpwContractIncl M heE hne G K' = K then
              c (Sum.inr K) • (bhmpwBaseFan M G).rayClass (Sum.inr K') else 0 := fun K ↦ by
        rw [map_smul, SimplicialFan.prodMap_rayClass_inr]
        by_cases hex : ∃ K', bhmpwContractIncl M heE hne G K' = K
        · obtain ⟨K', rfl⟩ := hex
          rw [bhmpwSigma_rayClass_incl, SimplicialFan.prodInrHom_rayClass]
          rw [Finset.sum_eq_single K']
          · simp
          · intro A _ hAne
            exact ite_eq_right_iff.mpr fun h ↦ absurd (bhmpwContractIncl_inj M heE hne G h) hAne
          · intro h0; exact absurd (Finset.mem_univ K') h0
        · push Not at hex
          rw [bhmpwSigma_rayClass_of_notMem _ _ _ _ _ hex, map_zero, smul_zero]
          exact (Finset.sum_eq_zero fun A _ ↦ by simp [hex A]).symm
      simp_rw [hR]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K' _ ↦ ?_
      rw [Finset.sum_eq_single (bhmpwContractIncl M heE hne G K')]
      · simp only [↓reduceIte]; rfl
      · intro K _ hKne; simp [hKne.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro v hv
    exact hc_zero (emb v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro v hv hins
    have hnot : emb v ∉ τ.map emb := fun hm ↦ by
      obtain ⟨w, hw, hEq⟩ := Finset.mem_map.mp hm
      exact hv (emb.injective hEq ▸ hw)
    have hmap_ins : insert (emb v) (τ.map emb) = (insert v τ).map emb := by
      ext x; simp
    exact hc_pos (emb v) hnot (hmap_ins ▸ hcone (insert v τ) hins)

/-- The star inclusion `ι_G : A^*(B_G) →ₐ[ℝ] A^*((Σ_M).star G⁺)`. -/
noncomputable def bhmpwIota (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    (bhmpwBaseFan M G).ChowRing →ₐ[ℝ] ((bergmanFan M).star G.plus).ChowRing :=
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ↾ (G.plus.val : Set α)).Loopless := restr_is_loopless M G.plus.subset_ground
  let _ : ((M ↾ (G.plus.val : Set α)) ＼ {e}).Loopless :=
    coloop_delete_loopless (M ↾ (G.plus.val : Set α))
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let eqIso := bergmanFanEqIso G.restrict_delete_eq
  let colPull := (coloopPull (M ↾ (G.plus.val : Set α)) G.isColoop_restrict).comp
    eqIso.symm.chowEquiv.toAlgHom
  (bergmanFanStarIso M G.plus).symm.chowEquiv.toAlgHom.comp
    (SimplicialFan.prodMap colPull (AlgHom.id ℝ _))

lemma bhmpwIota_mem_piece (M : Matroid α) [M.Loopless] {e : α} (G : BhmpwIdx M e) {k : ℕ}
    {y : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y ∈ (bhmpwBaseFan M G).piece k) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwIota M G y ∈ ((bergmanFan M).star G.plus).piece k := by
  dsimp only at y hy ⊢
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ↾ (G.plus.val : Set α)).Loopless := restr_is_loopless M G.plus.subset_ground
  let _ : ((M ↾ (G.plus.val : Set α)) ＼ {e}).Loopless :=
    coloop_delete_loopless (M ↾ (G.plus.val : Set α))
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  let eqIso := bergmanFanEqIso G.restrict_delete_eq
  let colPull := (coloopPull (M ↾ (G.plus.val : Set α)) G.isColoop_restrict).comp
    eqIso.symm.chowEquiv.toAlgHom
  have hcol : ∀ {m a}, a ∈ (bergmanFan (M ↾ (G.ray.val : Set α))).piece m →
      colPull a ∈ (bergmanFan (M ↾ (G.plus.val : Set α))).piece m := fun ha ↦
    coloopPull_mem_piece (M ↾ (G.plus.val : Set α)) G.isColoop_restrict
      (eqIso.symm.chowEquiv_mem_piece ha)
  have hpm := SimplicialFan.prodMap_mem_piece (f₁ := colPull) (f₂ := AlgHom.id ℝ _)
    hcol (fun hb ↦ hb) hy
  exact (bergmanFanStarIso M G.plus).symm.chowEquiv_mem_piece hpm


end BhmpwMaps

end Matroid
