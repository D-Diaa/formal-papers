module

public import PaperLib.Combinatorics.MatroidHodge.MatroidTrunc
public import PaperLib.Combinatorics.MatroidHodge.FanBlowup

/-!
# Coloop Blowup Tower for Bergman Fans

For a finite loopless nonempty matroid `M` with a coloop `e` and `2 ≤ M.rank`, let `N = M ＼ {e}`.
This module constructs the Bergman fan `Σ_M` from `Σ_N` by starting with a `ℙ¹`-bundle over `Σ_N`
and performing a sequence of 2-cone stellar subdivisions indexed by upper sets `U` of proper
nonempty flats of `N`:
- `SimplicialFan.equivTransport` / `SimplicialFan.equivTransportIso`: transport of a simplicial
  fan along a bijection of its ray index set.
- `Matroid.coloopPull`: pullback `A^*(Σ_N) →ₐ[ℝ] A^*(Σ_M)` sending `x_H ↦ x_H + x_{insert e H}`.
- `Matroid.fullKahler_bergmanFan_of_isColoop`: if `Σ_N` satisfies `FullKahler`, then `Σ_M`
  satisfies `FullKahler`.
- `Matroid.balancedDeg_bergmanAlpha_mul_coloopPull`: the projection formula
  `deg_{Σ_M}(α_M · coloopPull(a)) = deg_{Σ_N}(a)`.
-/

@[expose] public section

open Finset

namespace SimplicialFan

section EquivTransport

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Transport a simplicial fan `S` along a bijection `e : V ≃ W` of its ray set. -/
def equivTransport (S : SimplicialFan V) (e : V ≃ W) : SimplicialFan W where
  dim := S.dim
  cones := S.cones.image (fun σ ↦ σ.map e.toEmbedding)
  empty_mem := Finset.mem_image.mpr ⟨∅, S.empty_mem, by simp⟩
  singleton_mem w := Finset.mem_image.mpr ⟨{e.symm w}, S.singleton_mem (e.symm w), by simp⟩
  down_closed {σ τ} hσ hτσ := by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    let τ₀ : Finset V := τ.map e.symm.toEmbedding
    have hτ₀_sub : τ₀ ⊆ σ₀ := fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨v', hv', hEq⟩ := Finset.mem_map.mp (hτσ hw)
      simpa [← hEq] using hv'
    refine Finset.mem_image.mpr ⟨τ₀, S.down_closed hσ₀ hτ₀_sub, by ext w; simp [τ₀]⟩
  card_le_dim {σ} hσ := by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    simpa using S.card_le_dim hσ₀
  pure {σ} hσ := by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨τ₀, hτ₀, hsub, hcard⟩ := S.pure hσ₀
    exact ⟨τ₀.map e.toEmbedding, Finset.mem_image.mpr ⟨τ₀, hτ₀, rfl⟩,
      Finset.map_subset_map.mpr hsub, by simpa using hcard⟩
  linForms :=
    { carrier := {f : W → ℝ | (f ∘ e) ∈ S.linForms}
      add_mem' := fun ha hb ↦ S.linForms.add_mem ha hb
      zero_mem' := S.linForms.zero_mem
      smul_mem' := fun r _ ha ↦ S.linForms.smul_mem r ha }
  simplicial {σ} hσ t := by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨g, hg, hgt⟩ := S.simplicial hσ₀ (t ∘ e)
    refine ⟨g ∘ e.symm, ?_, fun w hw ↦ ?_⟩
    · change (g ∘ e.symm ∘ e) ∈ S.linForms
      have hEq : g ∘ e.symm ∘ e = g := by ext v; simp
      rwa [hEq]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      simpa using hgt v hv

@[simp] lemma equivTransport_dim (S : SimplicialFan V) (e : V ≃ W) :
    (S.equivTransport e).dim = S.dim := rfl

lemma mem_equivTransport_cones_iff (S : SimplicialFan V) (e : V ≃ W) {σ : Finset W} :
    σ ∈ (S.equivTransport e).cones ↔ σ.map e.symm.toEmbedding ∈ S.cones := by
  constructor
  · intro hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hσ
    have hEq : (σ₀.map e.toEmbedding).map e.symm.toEmbedding = σ₀ := by ext v; simp
    simpa [hEq] using hσ₀
  · intro hσ
    exact Finset.mem_image.mpr ⟨σ.map e.symm.toEmbedding, hσ, by ext w; simp⟩

@[simp] lemma mem_equivTransport_linForms_iff (S : SimplicialFan V) (e : V ≃ W) {f : W → ℝ} :
    f ∈ (S.equivTransport e).linForms ↔ (f ∘ e) ∈ S.linForms := Iff.rfl

/-- Canonical fan isomorphism `S ≅ S.equivTransport e`. -/
def equivTransportIso (S : SimplicialFan V) (e : V ≃ W) :
    FanIso S (S.equivTransport e) where
  toEquiv := e
  dim_eq := rfl
  cones_iff σ := by
    rw [mem_equivTransport_cones_iff]
    have hEq : (σ.map e.toEmbedding).map e.symm.toEmbedding = σ := by ext v; simp
    rw [hEq]
  linForms_iff _ := Iff.rfl

end EquivTransport

section P1BundleDegree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Projection formula for a `ℙ¹`-bundle section: `deg(x_{true} · π^*(a)) = deg_B(a)`. -/
theorem balancedDeg_p1Bundle_inr_mul_baseHom {B : SimplicialFan V} (hB : B.IsBalanced)
    (c : V → ℝ) (a : B.piece B.dim) :
    (B.p1Bundle c).balancedDeg (hB.p1Bundle c)
      ⟨(B.p1Bundle c).rayClass (Sum.inr true) * p1BundleBaseHom B c a.1, by
        have hm := SetLike.GradedMul.mul_mem ((B.p1Bundle c).rayClass_mem_one (Sum.inr true))
          (p1BundleBaseHom_mem_piece B c a.2)
        simpa [add_comm] using hm⟩ =
      B.balancedDeg hB a := by
  have h1 := (B.p1Bundle c).balancedDeg_rayClass_mul (hB.p1Bundle c) (Sum.inr true)
    ⟨p1BundleBaseHom B c a.1, by simpa using p1BundleBaseHom_mem_piece B c a.2⟩
  have h2 := balancedDeg_fanIso (p1StarInrIso B c true)
    ((hB.p1Bundle c).star (Sum.inr true)) hB
    ⟨(B.p1Bundle c).starPull (Sum.inr true) (p1BundleBaseHom B c a.1),
      (B.p1Bundle c).starPull_mem_piece (Sum.inr true)
        (by simpa using p1BundleBaseHom_mem_piece B c a.2)⟩
  rw [h1, ← h2]
  congr 1
  apply Subtype.ext
  exact p1StarInrIso_starPull_baseHom B c true a.1

end P1BundleDegree

end SimplicialFan

namespace Matroid

variable {α : Type} [Finite α]

section ColoopFlats

omit [Finite α] in
lemma coloop_delete_loopless (M : Matroid α) [M.Loopless] {e : α} :
    (M ＼ {e}).Loopless := by
  rw [delete_eq_restrict]
  exact restr_is_loopless M Set.sdiff_subset

lemma coloop_delete_rank (M : Matroid α) {e : α} (he : M.IsColoop e) :
    (M ＼ {e}).rank + 1 = M.rank :=
  he.deleteElem_rank_add_one_eq

lemma coloop_delete_nonempty (M : Matroid α) {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank) :
    (M ＼ {e}).Nonempty := by
  have hrN : (M ＼ {e}).rank + 1 = M.rank := he.deleteElem_rank_add_one_eq
  refine ⟨?_⟩
  by_contra hE
  rw [Set.not_nonempty_iff_eq_empty] at hE
  have h0 : (M ＼ {e}).rank = 0 := by rw [← rk_ground, hE, rk_empty]
  omega

omit [Finite α] in
/-- For a coloop `e`, `F` is a flat of `M` iff `F ⊆ M.E` and `F \ {e}` is a flat of `M ＼ {e}`. -/
lemma coloop_isFlat_iff (M : Matroid α) {e : α} (he : M.IsColoop e) {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ (M ＼ {e}).IsFlat (F \ {e}) := by
  have hsd : (F \ {e}) \ {e} = F \ {e} := by ext x; simp
  constructor
  · intro hF
    refine ⟨hF.subset_ground, ?_⟩
    rw [isFlat_iff_closure_eq, delete_closure_eq, hsd]
    apply Set.Subset.antisymm
    · have hcl : M.closure (F \ {e}) ⊆ F :=
        (M.closure_subset_closure Set.sdiff_subset).trans hF.closure.subset
      exact Set.sdiff_subset_sdiff_left hcl
    · exact Set.subset_sdiff.mpr ⟨M.subset_closure _ (Set.sdiff_subset.trans hF.subset_ground),
        disjoint_sdiff_self_left⟩
  · rintro ⟨hFE, hN⟩
    rw [isFlat_iff_closure_eq] at hN ⊢
    rw [delete_closure_eq, hsd] at hN
    by_cases heF : e ∈ F
    · have hF_eq : F = insert e (F \ {e}) := (Set.insert_sdiff_self_of_mem heF).symm
      rw [hF_eq, closure_insert_isColoop_eq _ he]
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxcl
        · exact Set.mem_insert _ _
        · by_cases hxe : x = e
          · rw [hxe]; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem e (hN ▸ ⟨hxcl, hxe⟩)
      · exact Set.insert_subset_insert (M.subset_closure _ (Set.sdiff_subset.trans hFE))
    · have hFsdiff : F \ {e} = F := Set.sdiff_singleton_eq_self heF
      rw [hFsdiff] at hN
      have hcl : M.closure F \ {e} = M.closure F :=
        Set.sdiff_singleton_eq_self (he.notMem_closure_of_notMem heF)
      rwa [hcl] at hN

lemma coloop_singleton_isFlat (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e) :
    M.IsFlat ({e} : Set α) := by
  rw [coloop_isFlat_iff M he]
  refine ⟨Set.singleton_subset_iff.mpr he.mem_ground, ?_⟩
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  simpa using isFlat_empty_of_loopless (M ＼ {e})

omit [Finite α] in
lemma coloop_deleteGround_isFlat (M : Matroid α) {e : α} (he : M.IsColoop e) :
    M.IsFlat (M.E \ {e}) := by
  rw [coloop_isFlat_iff M he]
  refine ⟨Set.sdiff_subset, ?_⟩
  have hEq : (M.E \ {e}) \ {e} = (M ＼ {e}).E := by rw [delete_ground]; ext x; simp
  rw [hEq]
  exact (M ＼ {e}).ground_isFlat

omit [Finite α] in
lemma coloopRay_notMem (M : Matroid α) {e : α} (H : BergmanRay (M ＼ {e})) :
    e ∉ H.val := by
  have hHE : (H.val : Set α) ⊆ M.E \ {e} := by simpa [delete_ground] using H.subset_ground
  exact fun h ↦ (hHE h).2 rfl

end ColoopFlats

section ColoopPullback

variable [DecidableEq α]

private lemma coloop_groundFinset_eq (M : Matroid α) {e : α} (he : M.IsColoop e) :
    groundFinset M = insert e (groundFinset (M ＼ {e})) := by
  ext i
  simp only [mem_groundFinset, Finset.mem_insert, delete_ground, Set.mem_sdiff,
    Set.mem_singleton_iff]
  exact ⟨fun hi ↦ by by_cases hie : i = e <;> [exact Or.inl hie; exact Or.inr ⟨hi, hie⟩],
    fun h ↦ h.elim (fun hi ↦ hi ▸ he.mem_ground) And.left⟩

private def coloopRayOfSdiff (M : Matroid α) {e : α} (he : M.IsColoop e)
    (F : BergmanRay M) (h1 : F.val ≠ {e}) (h2 : F.val ≠ groundFinset (M ＼ {e})) :
    BergmanRay (M ＼ {e}) where
  val := F.val \ {e}
  isFlat := by
    have h := ((coloop_isFlat_iff M he).mp F.isFlat).2
    simpa [Finset.coe_sdiff] using h
  nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsube : F.val ⊆ {e} := Finset.sdiff_eq_empty_iff_subset.mp hne
    obtain ⟨x, hx⟩ := F.nonempty
    exact h1 (Finset.Subset.antisymm hsube
      (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsube hx) ▸ hx)))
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
    · refine h2 (Finset.coe_injective ?_)
      rw [coe_groundFinset, delete_ground, ← hEqS, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem heF]

/-- Lift a ray `H` of `M ＼ {e}` to the ray `H` of `M` when `e` is a coloop. -/
def coloopRayLeft (M : Matroid α) {e : α} (he : M.IsColoop e) (H : BergmanRay (M ＼ {e})) :
    BergmanRay M where
  val := H.val
  isFlat := by
    rw [coloop_isFlat_iff M he]
    have hHE : (H.val : Set α) ⊆ M.E \ {e} := by simpa [delete_ground] using H.subset_ground
    refine ⟨hHE.trans Set.sdiff_subset, ?_⟩
    rw [Set.sdiff_singleton_eq_self (fun h ↦ coloopRay_notMem M H h)]
    exact H.isFlat
  nonempty := H.nonempty
  ssubset_ground := by
    have hHE : (H.val : Set α) ⊆ M.E \ {e} := by simpa [delete_ground] using H.subset_ground
    exact ⟨hHE.trans Set.sdiff_subset, fun hsub ↦ (hHE (hsub he.mem_ground)).2 rfl⟩

/-- Lift a ray `H` of `M ＼ {e}` to the ray `insert e H` of `M` when `e` is a coloop. -/
def coloopRayRight (M : Matroid α) {e : α} (he : M.IsColoop e) (H : BergmanRay (M ＼ {e})) :
    BergmanRay M where
  val := insert e H.val
  isFlat := by
    rw [coloop_isFlat_iff M he]
    have hHE : (H.val : Set α) ⊆ M.E \ {e} := by simpa [delete_ground] using H.subset_ground
    refine ⟨by simpa [Finset.coe_insert] using
        Set.insert_subset he.mem_ground (hHE.trans Set.sdiff_subset), ?_⟩
    rw [Finset.coe_insert, Set.insert_sdiff_self_of_notMem (fun h ↦ coloopRay_notMem M H h)]
    exact H.isFlat
  nonempty := Finset.insert_nonempty e H.val
  ssubset_ground := by
    have hHE : (H.val : Set α) ⊆ M.E \ {e} := by simpa [delete_ground] using H.subset_ground
    refine ⟨by simpa [Finset.coe_insert] using
        Set.insert_subset he.mem_ground (hHE.trans Set.sdiff_subset), fun hsub ↦ ?_⟩
    obtain ⟨x, hxN, hxH⟩ := Set.exists_of_ssubset H.ssubset_ground
    rw [delete_ground] at hxN
    have hxins : x ∈ ((insert e H.val : Finset α) : Set α) := hsub hxN.1
    rw [Finset.coe_insert] at hxins
    rcases Set.mem_insert_iff.mp hxins with rfl | hx'
    · exact hxN.2 rfl
    · exact hxH hx'

/-- The singleton ray `{e}` of `M` when `e` is a coloop and `2 ≤ M.rank`. -/
def coloopRaySingleton (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e)
    (hr2 : 2 ≤ M.rank) : BergmanRay M where
  val := {e}
  isFlat := by simpa using coloop_singleton_isFlat M he
  nonempty := Finset.singleton_nonempty e
  ssubset_ground := by
    let _ := coloop_delete_nonempty M he hr2
    obtain ⟨x, hx⟩ := (M ＼ {e}).ground_nonempty
    rw [delete_ground] at hx
    refine ⟨by simpa using he.mem_ground, fun hsub ↦ ?_⟩
    exact hx.2 (Set.mem_singleton_iff.mp (by simpa using hsub hx.1))

/-- The coatom ray `M.E \ {e}` of `M` when `e` is a coloop and `2 ≤ M.rank`. -/
noncomputable def coloopRayDeleteGround (M : Matroid α) {e : α} (he : M.IsColoop e)
    (hr2 : 2 ≤ M.rank) : BergmanRay M where
  val := groundFinset (M ＼ {e})
  isFlat := by
    rw [coe_groundFinset, delete_ground]
    exact coloop_deleteGround_isFlat M he
  nonempty := by
    let _ := coloop_delete_nonempty M he hr2
    obtain ⟨x, hx⟩ := (M ＼ {e}).ground_nonempty
    exact ⟨x, mem_groundFinset.mpr hx⟩
  ssubset_ground := by
    rw [coe_groundFinset, delete_ground]
    exact ⟨Set.sdiff_subset, fun hsub ↦ (hsub he.mem_ground).2 rfl⟩

/-- Coloop pullback `coloopPull : A^*(Σ_{M ＼ {e}}) →ₐ[ℝ] A^*(Σ_M)` sending
`x_H ↦ x_H + x_{insert e H}`. -/
noncomputable def coloopPull (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e) :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    (bergmanFan (M ＼ {e})).ChowRing →ₐ[ℝ] (bergmanFan M).ChowRing :=
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  (bergmanFan (M ＼ {e})).liftChowHom
    (fun H ↦ (bergmanFan M).rayClass (coloopRayLeft M he H) +
      (bergmanFan M).rayClass (coloopRayRight M he H))
    (fun τ hτ ↦ by
      rw [mem_bergmanFan_cones_iff] at hτ
      change ¬(∀ A ∈ τ, ∀ B ∈ τ, A.val ⊆ B.val ∨ B.val ⊆ A.val) at hτ
      push Not at hτ
      obtain ⟨H₁, hH₁, H₂, hH₂, h12, h21⟩ := hτ
      have hne : H₁ ≠ H₂ := fun h ↦ h12 (h ▸ Subset.rfl)
      have hnotPair : ∀ (A B : BergmanRay M),
          (A = coloopRayLeft M he H₁ ∨ A = coloopRayRight M he H₁) →
          (B = coloopRayLeft M he H₂ ∨ B = coloopRayRight M he H₂) →
          (bergmanFan M).rayClass A * (bergmanFan M).rayClass B = 0 := by
        intro A B hA hB
        have he1 := coloopRay_notMem M H₁
        have he2 := coloopRay_notMem M H₂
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
        have hnot2 : ({A, B} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch A (by simp) B (by simp) with hAB | hBA
          · exact h12 (hsubA ▸ hsubB ▸ Finset.sdiff_subset_sdiff hAB Subset.rfl)
          · exact h21 (hsubA ▸ hsubB ▸ Finset.sdiff_subset_sdiff hBA Subset.rfl)
        have hABne : A ≠ B := fun h ↦
          hne (BergmanRay.ext (hsubA.symm.trans ((congrArg (·.val \ {e}) h).trans hsubB)))
        have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
        rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hABne] at h0
      have hprod12 :
          ((bergmanFan M).rayClass (coloopRayLeft M he H₁) +
            (bergmanFan M).rayClass (coloopRayRight M he H₁)) *
          ((bergmanFan M).rayClass (coloopRayLeft M he H₂) +
            (bergmanFan M).rayClass (coloopRayRight M he H₂)) = 0 := by
        rw [add_mul, mul_add, mul_add,
          hnotPair _ _ (Or.inl rfl) (Or.inl rfl), hnotPair _ _ (Or.inl rfl) (Or.inr rfl),
          hnotPair _ _ (Or.inr rfl) (Or.inl rfl), hnotPair _ _ (Or.inr rfl) (Or.inr rfl)]
        ring
      have hH₂' : H₂ ∈ τ.erase H₁ := Finset.mem_erase.mpr ⟨hne.symm, hH₂⟩
      rw [← Finset.mul_prod_erase _ _ hH₁, ← Finset.mul_prod_erase _ _ hH₂', ← mul_assoc,
        hprod12, zero_mul])
    (fun f hf ↦ by
      obtain ⟨c, hc_sum, hcf⟩ := hf
      let cM : α → ℝ := fun i ↦ if i = e then 0 else c i
      have hcM_sum : ∑ i ∈ groundFinset M, cM i = 0 := by
        have he_notN : e ∉ groundFinset (M ＼ {e}) := by simp [mem_groundFinset, delete_ground]
        rw [coloop_groundFinset_eq M he, Finset.sum_insert he_notN]
        simp only [cM, ↓reduceIte, zero_add]
        have hcongr : ∑ i ∈ groundFinset (M ＼ {e}), (if i = e then 0 else c i) =
            ∑ i ∈ groundFinset (M ＼ {e}), c i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ e := (by simpa [delete_ground] using mem_groundFinset.mp hi :
              i ∈ M.E ∧ i ≠ e).2
            simp [hne]
        rw [hcongr, hc_sum]
      have hrel := (bergmanFan M).sum_smul_rayClass_eq_zero (⟨cM, hcM_sum, fun _ ↦ rfl⟩ :
        (fun F : BergmanRay M ↦ ∑ i ∈ F.val, cM i) ∈ (bergmanFan M).linForms)
      rw [← hrel]
      have hpart :
          (∑ F : BergmanRay M, (∑ i ∈ F.val, cM i) • (bergmanFan M).rayClass F) =
          (∑ H : BergmanRay (M ＼ {e}),
            (∑ i ∈ H.val, c i) • ((bergmanFan M).rayClass (coloopRayLeft M he H) +
              (bergmanFan M).rayClass (coloopRayRight M he H))) := by
        let S_L : Finset (BergmanRay M) := Finset.univ.image (coloopRayLeft M he)
        let S_R : Finset (BergmanRay M) := Finset.univ.image (coloopRayRight M he)
        have hdisj : Disjoint S_L S_R := by
          rw [Finset.disjoint_left]
          intro F hFL hFR
          obtain ⟨H₁, _, rfl⟩ := Finset.mem_image.mp hFL
          obtain ⟨H₂, _, hEq⟩ := Finset.mem_image.mp hFR
          have hEq' : insert e H₂.val = H₁.val := congrArg (fun R : BergmanRay M ↦ R.val) hEq
          exact coloopRay_notMem M H₁ (hEq' ▸ Finset.mem_insert_self e _)
        rw [← Finset.sum_subset (Finset.subset_univ (S_L ∪ S_R))]
        · rw [Finset.sum_union hdisj]
          have hinjL : Function.Injective (coloopRayLeft M he) := fun _ _ h ↦
            BergmanRay.ext (congrArg (fun R : BergmanRay M ↦ R.val) h)
          have hinjR : Function.Injective (coloopRayRight M he) := fun H₁ H₂ h ↦ by
            have hEq := congrArg (fun R : BergmanRay M ↦ R.val.erase e) h
            change (insert e H₁.val).erase e = (insert e H₂.val).erase e at hEq
            rw [Finset.erase_insert (coloopRay_notMem M H₁),
              Finset.erase_insert (coloopRay_notMem M H₂)] at hEq
            exact BergmanRay.ext hEq
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjL h),
            Finset.sum_image (fun _ _ _ _ h ↦ hinjR h), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          have heH := coloopRay_notMem M H
          have hL : ∑ i ∈ (coloopRayLeft M he H).val, cM i = ∑ i ∈ H.val, c i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [cM, show i ≠ e from fun h ↦ heH (h ▸ hi)]
          have hR : ∑ i ∈ (coloopRayRight M he H).val, cM i = ∑ i ∈ H.val, c i := by
            change ∑ i ∈ insert e H.val, cM i = _
            rw [Finset.sum_insert heH]
            simp only [cM, ↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [show i ≠ e from fun h ↦ heH (h ▸ hi)]
          rw [hL, hR, smul_add]
        · intro F _ hFnot
          rw [Finset.mem_union] at hFnot; push Not at hFnot
          have hFzero : ∑ i ∈ F.val, cM i = 0 := by
            by_cases h1 : F.val = {e}
            · simp [h1, cM]
            · by_cases h2 : F.val = groundFinset (M ＼ {e})
              · rw [h2]
                have hcongr : ∑ i ∈ groundFinset (M ＼ {e}), cM i =
                    ∑ i ∈ groundFinset (M ＼ {e}), c i :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have hne : i ≠ e := (by simpa [delete_ground] using mem_groundFinset.mp hi :
                      i ∈ M.E ∧ i ≠ e).2
                    simp [cM, hne]
                rw [hcongr, hc_sum]
              · exfalso
                let H := coloopRayOfSdiff M he F h1 h2
                by_cases heF : e ∈ F.val
                · refine hFnot.2 (Finset.mem_image.mpr ⟨H, Finset.mem_univ H, BergmanRay.ext ?_⟩)
                  change insert e (F.val \ {e}) = F.val
                  rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase heF]
                · refine hFnot.1 (Finset.mem_image.mpr ⟨H, Finset.mem_univ H, BergmanRay.ext ?_⟩)
                  change F.val \ {e} = F.val
                  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
          rw [hFzero, zero_smul]
      rw [hpart]
      exact Finset.sum_congr rfl fun H _ ↦ by rw [hcf H])

lemma coloopPull_rayClass (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e)
    (H : BergmanRay (M ＼ {e})) :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    coloopPull M he ((bergmanFan (M ＼ {e})).rayClass H) =
      (bergmanFan M).rayClass (coloopRayLeft M he H) +
        (bergmanFan M).rayClass (coloopRayRight M he H) := by
  dsimp only
  unfold coloopPull
  dsimp only
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  exact (bergmanFan (M ＼ {e})).liftChowHom_rayClass _ _ _ H

lemma coloopPull_mem_piece (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e)
    {k : ℕ} {x : let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (hx : let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
      x ∈ (bergmanFan (M ＼ {e})).piece k) :
    coloopPull M he x ∈ (bergmanFan M).piece k := by
  dsimp only at hx ⊢
  unfold coloopPull
  dsimp only
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  refine (bergmanFan (M ＼ {e})).liftChowHom_mem_piece (bergmanFan M) _ _ _ (fun H ↦ ?_) hx
  exact ((bergmanFan M).piece 1).add_mem
    ((bergmanFan M).rayClass_mem_one _) ((bergmanFan M).rayClass_mem_one _)

end ColoopPullback

section ColoopTower

variable [DecidableEq α]

/-- Vertices of the intermediate coloop blowup fan indexed by an upper set `U` of rays of
`M ＼ {e}`. -/
private def ColoopVert (M : Matroid α) (e : α) (U : Finset (BergmanRay (M ＼ {e}))) : Type :=
  {R : BergmanRay M // e ∈ R.val → R.val = {e} ∨ ∃ G ∈ U, R.val = insert e G.val}

private instance instDecidableEqColoopVert (M : Matroid α) (e : α)
    (U : Finset (BergmanRay (M ＼ {e}))) : DecidableEq (ColoopVert M e U) := by
  unfold ColoopVert; infer_instance

private noncomputable instance instFintypeColoopVert (M : Matroid α) (e : α)
    (U : Finset (BergmanRay (M ＼ {e}))) : Fintype (ColoopVert M e U) :=
  let _ : Finite (ColoopVert M e U) := Subtype.finite
  Fintype.ofFinite (ColoopVert M e U)

/-- Pairwise compatibility predicate defining the cones of the intermediate coloop blowup fan. -/
private def ColoopCompat (M : Matroid α) (e : α) (U : Finset (BergmanRay (M ＼ {e})))
    (A B : ColoopVert M e U) : Prop :=
  (A.1.val ⊆ B.1.val ∨ B.1.val ⊆ A.1.val) ∨
  (A.1.val = {e} ∧ ∃ G : BergmanRay (M ＼ {e}), G ∉ U ∧ B.1.val = G.val) ∨
  (B.1.val = {e} ∧ ∃ G : BergmanRay (M ＼ {e}), G ∉ U ∧ A.1.val = G.val)

/-- An upper set of proper nonempty flats of `M ＼ {e}` under inclusion. -/
private def IsUpperRaySet (M : Matroid α) (e : α) (U : Finset (BergmanRay (M ＼ {e}))) : Prop :=
  ∀ G ∈ U, ∀ H : BergmanRay (M ＼ {e}), G.val ⊆ H.val → H ∈ U

private lemma coloopVert_cases {M : Matroid α} {e : α} (he : M.IsColoop e)
    {U : Finset (BergmanRay (M ＼ {e}))} (A : ColoopVert M e U) :
    A.1.val = {e} ∨
    A.1.val = groundFinset (M ＼ {e}) ∨
    (∃ G : BergmanRay (M ＼ {e}), A.1.val = G.val) ∨
    (∃ G ∈ U, A.1.val = insert e G.val) := by
  by_cases heA : e ∈ A.1.val
  · rcases A.2 heA with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h2))
  · by_cases hE : A.1.val = groundFinset (M ＼ {e})
    · exact Or.inr (Or.inl hE)
    · refine Or.inr (Or.inr (Or.inl ⟨⟨A.1.val, ?_, A.1.nonempty, ?_⟩, rfl⟩))
      · have h := ((coloop_isFlat_iff M he).mp A.1.isFlat).2
        rwa [Set.sdiff_singleton_eq_self (by simpa using heA)] at h
      · have hsub : (A.1.val : Set α) ⊆ (M ＼ {e}).E := by
          rw [delete_ground]
          exact Set.subset_sdiff.mpr ⟨A.1.subset_ground,
            Set.disjoint_singleton_right.mpr (by simpa using heA)⟩
        refine ⟨hsub, fun hrev ↦ hE (Finset.coe_injective ?_)⟩
        rw [coe_groundFinset]
        exact Set.Subset.antisymm hsub hrev

private structure ColoopStage (M : Matroid α) [M.Loopless] {e : α} (he : M.IsColoop e)
    (hr2 : 2 ≤ M.rank) (U : Finset (BergmanRay (M ＼ {e}))) where
  fan : SimplicialFan (ColoopVert M e U)
  bal : fan.IsBalanced
  dim_eq : fan.dim = M.rank - 1
  cones_iff : ∀ σ, σ ∈ fan.cones ↔ ∀ A ∈ σ, ∀ B ∈ σ, ColoopCompat M e U A B
  linForms_iff : ∀ f, f ∈ fan.linForms ↔
    ∃ c : α → ℝ, (∑ i ∈ groundFinset M, c i = 0) ∧ ∀ A, f A = ∑ i ∈ A.1.val, c i
  pull :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    (bergmanFan (M ＼ {e})).ChowRing →ₐ[ℝ] fan.ChowRing
  pull_ray :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    ∀ H : BergmanRay (M ＼ {e}),
      pull ((bergmanFan (M ＼ {e})).rayClass H) =
        fan.rayClass ⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩ +
          if hU : H ∈ U then
            fan.rayClass ⟨coloopRayRight M he H, fun _ ↦ Or.inr ⟨H, hU, rfl⟩⟩
          else 0
  pull_mem :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    ∀ {k : ℕ} {a}, a ∈ (bergmanFan (M ＼ {e})).piece k → pull a ∈ fan.piece k
  deg_eq :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    ∀ (a : (bergmanFan (M ＼ {e})).piece (bergmanFan (M ＼ {e})).dim),
      let αU : fan.ChowRing :=
        ∑ A : ColoopVert M e U, (if e ∈ A.1.val then (1 : ℝ) else 0) • fan.rayClass A
      fan.balancedDeg bal ⟨αU * pull a.1, by
        have hα : αU ∈ fan.piece 1 :=
          Submodule.sum_mem _ fun A _ ↦ (fan.piece 1).smul_mem _ (fan.rayClass_mem_one A)
        have hdim : 1 + (bergmanFan (M ＼ {e})).dim = fan.dim := by
          have := he.deleteElem_rank_add_one_eq
          rw [dim_eq, bergmanFan_dim]; omega
        exact hdim ▸ SetLike.GradedMul.mul_mem hα (pull_mem a.2)⟩ =
      (bergmanFan (M ＼ {e})).balancedDeg (isBalanced_bergmanFan (M ＼ {e})) a
  fullKahler :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    (bergmanFan (M ＼ {e})).FullKahler (isBalanced_bergmanFan (M ＼ {e})) →
      fan.FullKahler bal

private noncomputable def coloopStageEmpty (M : Matroid α) [M.Loopless]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank) :
    ColoopStage M he hr2 ∅ := by
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  let _ : (M ＼ {e}).Nonempty := coloop_delete_nonempty M he hr2
  let i₀ : α := (M ＼ {e}).ground_nonempty.choose
  have hi₀N : i₀ ∈ (M ＼ {e}).E := (M ＼ {e}).ground_nonempty.choose_spec
  have hi₀_ne : i₀ ≠ e := (by simpa [delete_ground] using hi₀N : i₀ ∈ M.E ∧ i₀ ≠ e).2
  have hi₀_mem : i₀ ∈ groundFinset (M ＼ {e}) := mem_groundFinset.mpr hi₀N
  let w : BergmanRay (M ＼ {e}) → ℝ := fun H ↦ if i₀ ∈ H.val then (-1 : ℝ) else 0
  let B := bergmanFan (M ＼ {e})
  let P := B.p1Bundle w
  have hPbal : P.IsBalanced := (isBalanced_bergmanFan (M ＼ {e})).p1Bundle w
  let vSing : ColoopVert M e ∅ := ⟨coloopRaySingleton M he hr2, fun _ ↦ Or.inl rfl⟩
  let vDel : ColoopVert M e ∅ :=
    ⟨coloopRayDeleteGround M he hr2, fun h ↦ by
      have : e ∈ (M ＼ {e}).E := mem_groundFinset.mp h
      rw [delete_ground] at this
      exact absurd rfl this.2⟩
  let vRay (H : BergmanRay (M ＼ {e})) : ColoopVert M e ∅ :=
    ⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩
  let toV : BergmanRay (M ＼ {e}) ⊕ Bool → ColoopVert M e ∅ :=
    Sum.elim vRay (fun b ↦ if b then vSing else vDel)
  have htoV_bij : Function.Bijective toV := by
    constructor
    · intro x y hxy
      cases x with
      | inl H₁ =>
        cases y with
        | inl H₂ => exact congrArg Sum.inl (BergmanRay.ext (congrArg (fun v ↦ v.1.val) hxy))
        | inr b =>
          cases b with
          | true =>
            have hEq : H₁.val = {e} := congrArg (fun v ↦ v.1.val) hxy
            exact absurd (hEq ▸ Finset.mem_singleton_self e) (coloopRay_notMem M H₁)
          | false =>
            have hEq : H₁.val = groundFinset (M ＼ {e}) := congrArg (fun v ↦ v.1.val) hxy
            exact absurd hEq H₁.val_ssubset_groundFinset.ne
      | inr b₁ =>
        cases y with
        | inl H₂ =>
          cases b₁ with
          | true =>
            have hEq : ({e} : Finset α) = H₂.val := congrArg (fun v ↦ v.1.val) hxy
            exact absurd (hEq ▸ Finset.mem_singleton_self e) (coloopRay_notMem M H₂)
          | false =>
            have hEq : groundFinset (M ＼ {e}) = H₂.val := congrArg (fun v ↦ v.1.val) hxy
            exact absurd hEq.symm H₂.val_ssubset_groundFinset.ne
        | inr b₂ =>
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have hEq : groundFinset (M ＼ {e}) = {e} := congrArg (fun v ↦ v.1.val) hxy
            exact hi₀_ne (Finset.mem_singleton.mp (hEq ▸ hi₀_mem))
          · exfalso
            have hEq : ({e} : Finset α) = groundFinset (M ＼ {e}) :=
              congrArg (fun v ↦ v.1.val) hxy
            exact hi₀_ne (Finset.mem_singleton.mp (hEq.symm ▸ hi₀_mem))
          · rfl
    · intro A
      rcases coloopVert_cases he A with h1 | h2 | ⟨H, hH⟩ | ⟨G, hG, _⟩
      · exact ⟨Sum.inr true, Subtype.ext (BergmanRay.ext h1.symm)⟩
      · exact ⟨Sum.inr false, Subtype.ext (BergmanRay.ext h2.symm)⟩
      · exact ⟨Sum.inl H, Subtype.ext (BergmanRay.ext hH.symm)⟩
      · exact absurd hG (Finset.notMem_empty G)
  let eqv : (BergmanRay (M ＼ {e}) ⊕ Bool) ≃ ColoopVert M e ∅ := Equiv.ofBijective toV htoV_bij
  let S := P.equivTransport eqv
  let iso : SimplicialFan.FanIso P S := P.equivTransportIso eqv
  have hSbal : S.IsBalanced := hPbal.fanIso iso
  have hdimS : S.dim = M.rank - 1 := by
    have := he.deleteElem_rank_add_one_eq
    change (B.p1Bundle w).dim = M.rank - 1
    rw [SimplicialFan.p1Bundle_dim, bergmanFan_dim]; omega
  have hEqG := coloop_groundFinset_eq M he
  have he_notN : e ∉ groundFinset (M ＼ {e}) := by simp [mem_groundFinset, delete_ground]
  refine
    { fan := S
      bal := hSbal
      dim_eq := hdimS
      cones_iff := fun σ ↦ ?_
      linForms_iff := fun f ↦ ?_
      pull := iso.chowEquiv.toAlgHom.comp (SimplicialFan.p1BundleBaseHom B w)
      pull_ray := fun H ↦ ?_
      pull_mem := fun {k a} ha ↦
        iso.chowEquiv_mem_piece (SimplicialFan.p1BundleBaseHom_mem_piece B w ha)
      deg_eq := fun a ↦ ?_
      fullKahler := fun hFK ↦ (hFK.p1Bundle w).fanIso iso }
  · -- cones_iff
    rw [SimplicialFan.mem_equivTransport_cones_iff, SimplicialFan.mem_p1Bundle_cones_iff,
      mem_bergmanFan_cones_iff, SimplicialFan.mem_projLineFan_cones_iff]
    have hRmem : ∀ b : Bool, b ∈ SimplicialFan.rightPart (σ.map eqv.symm.toEmbedding) ↔
        (if b then vSing else vDel) ∈ σ := fun b ↦ by
      rw [SimplicialFan.mem_rightPart, Finset.mem_map]
      exact ⟨fun ⟨A, hA, hEq⟩ ↦ (by have := congrArg eqv hEq; simpa [eqv, toV] using this :
          A = if b then vSing else vDel) ▸ hA,
        fun h ↦ ⟨if b then vSing else vDel, h, eqv.symm_apply_eq.mpr rfl⟩⟩
    have hnotBoth :
        SimplicialFan.rightPart (σ.map eqv.symm.toEmbedding) = ∅ ∨
        SimplicialFan.rightPart (σ.map eqv.symm.toEmbedding) = {false} ∨
        SimplicialFan.rightPart (σ.map eqv.symm.toEmbedding) = {true} ↔
        ¬(vSing ∈ σ ∧ vDel ∈ σ) := by
      have hT := hRmem true; have hF := hRmem false
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      constructor
      · intro h ⟨hS, hD⟩
        have hTm := hT.mpr hS; have hFm := hF.mpr hD
        rcases h with h0 | h0 | h0 <;> rw [h0] at hTm hFm <;> simp at hTm hFm
      · intro hnot
        have hsub_bool : ∀ (R : Finset Bool),
            ¬(true ∈ R ∧ false ∈ R) → R = ∅ ∨ R = {false} ∨ R = {true} := fun R hR ↦ by
          by_cases ht : true ∈ R
          · have hf : false ∉ R := fun hf ↦ hR ⟨ht, hf⟩
            right; right; ext b; cases b <;> simp [ht, hf]
          · by_cases hf : false ∈ R
            · right; left; ext b; cases b <;> simp [ht, hf]
            · left; ext b; cases b <;> simp [ht, hf]
        exact hsub_bool _ fun ⟨ht, hf⟩ ↦ hnot ⟨hT.mp ht, hF.mp hf⟩
    rw [hnotBoth]
    have hLmem : ∀ H : BergmanRay (M ＼ {e}),
        H ∈ SimplicialFan.leftPart (σ.map eqv.symm.toEmbedding) ↔ vRay H ∈ σ := fun H ↦ by
      rw [SimplicialFan.mem_leftPart, Finset.mem_map]
      exact ⟨fun ⟨A, hA, hEq⟩ ↦ (by have := congrArg eqv hEq; simpa [eqv, toV] using this :
          A = vRay H) ▸ hA,
        fun h ↦ ⟨vRay H, h, eqv.symm_apply_eq.mpr rfl⟩⟩
    constructor
    · rintro ⟨hch, hnb⟩ A hA B hB
      rcases coloopVert_cases he A with hA1 | hA2 | ⟨H₁, hH₁⟩ | ⟨G, hG, _⟩
      · rcases coloopVert_cases he B with hB1 | hB2 | ⟨H₂, hH₂⟩ | ⟨G, hG, _⟩
        · exact Or.inl (Or.inl (by rw [hA1, hB1]))
        · exact absurd ⟨(show A = vSing from Subtype.ext (BergmanRay.ext hA1)) ▸ hA,
            (show B = vDel from Subtype.ext (BergmanRay.ext hB2)) ▸ hB⟩ hnb
        · exact Or.inr (Or.inl ⟨hA1, H₂, Finset.notMem_empty _, hH₂⟩)
        · exact absurd hG (Finset.notMem_empty _)
      · rcases coloopVert_cases he B with hB1 | hB2 | ⟨H₂, hH₂⟩ | ⟨G, hG, _⟩
        · exact absurd ⟨(show B = vSing from Subtype.ext (BergmanRay.ext hB1)) ▸ hB,
            (show A = vDel from Subtype.ext (BergmanRay.ext hA2)) ▸ hA⟩ hnb
        · exact Or.inl (Or.inl (by rw [hA2, hB2]))
        · exact Or.inl (Or.inr (hA2 ▸ hH₂ ▸ H₂.val_subset_groundFinset))
        · exact absurd hG (Finset.notMem_empty _)
      · rcases coloopVert_cases he B with hB1 | hB2 | ⟨H₂, hH₂⟩ | ⟨G, hG, _⟩
        · exact Or.inr (Or.inr ⟨hB1, H₁, Finset.notMem_empty _, hH₁⟩)
        · exact Or.inl (Or.inl (hB2 ▸ hH₁ ▸ H₁.val_subset_groundFinset))
        · have h1 := (hLmem H₁).mpr
            ((show A = vRay H₁ from Subtype.ext (BergmanRay.ext hH₁)) ▸ hA)
          have h2 := (hLmem H₂).mpr
            ((show B = vRay H₂ from Subtype.ext (BergmanRay.ext hH₂)) ▸ hB)
          exact Or.inl (hH₁ ▸ hH₂ ▸ hch H₁ h1 H₂ h2)
        · exact absurd hG (Finset.notMem_empty _)
      · exact absurd hG (Finset.notMem_empty _)
    · intro hcmp
      refine ⟨fun H₁ hH₁ H₂ hH₂ ↦ ?_, fun ⟨hS, hD⟩ ↦ ?_⟩
      · rcases hcmp (vRay H₁) ((hLmem H₁).mp hH₁) (vRay H₂) ((hLmem H₂).mp hH₂) with
            hsub | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hsub
        · exact absurd (h1 ▸ Finset.mem_singleton_self e) (coloopRay_notMem M H₁)
        · exact absurd (h2 ▸ Finset.mem_singleton_self e) (coloopRay_notMem M H₂)
      · rcases hcmp vSing hS vDel hD with (h1 | h2) | ⟨_, G, _, hG⟩ | ⟨h3, _⟩
        · exact he_notN (h1 (Finset.mem_singleton_self e))
        · exact hi₀_ne (Finset.mem_singleton.mp (h2 hi₀_mem))
        · exact G.val_ssubset_groundFinset.ne hG.symm
        · exact hi₀_ne (Finset.mem_singleton.mp (h3 ▸ hi₀_mem))
  · -- linForms_iff
    rw [SimplicialFan.mem_equivTransport_linForms_iff, SimplicialFan.mem_p1Bundle_linForms_iff,
      mem_bergmanFan_linForms_iff]
    constructor
    · rintro ⟨hsum0, c', hc'_sum, hc'_eq⟩
      let c : α → ℝ := fun i ↦ if i = e then f vSing else c' i - if i = i₀ then f vSing else 0
      have hN : ∑ i ∈ groundFinset (M ＼ {e}), c i =
          (∑ i ∈ groundFinset (M ＼ {e}), c' i) - f vSing := by
        have h1 : ∑ i ∈ groundFinset (M ＼ {e}), c i =
            ∑ i ∈ groundFinset (M ＼ {e}), (c' i - if i = i₀ then f vSing else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ e := (by simpa [delete_ground] using mem_groundFinset.mp hi :
              i ∈ M.E ∧ i ≠ e).2
            simp [c, hne]
        rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ i₀]
        simp [hi₀_mem]
      refine ⟨c, ?_, ?_⟩
      · rw [hEqG, Finset.sum_insert he_notN, hN, hc'_sum]
        simp only [c, ↓reduceIte]; ring
      · intro A
        rcases coloopVert_cases he A with h1 | h2 | ⟨H, hH⟩ | ⟨G, hG, _⟩
        · have hAeq : A = vSing := Subtype.ext (BergmanRay.ext h1); subst hAeq
          change f vSing = ∑ i ∈ ({e} : Finset α), c i; simp [c]
        · have hAeq : A = vDel := Subtype.ext (BergmanRay.ext h2); subst hAeq
          change f vDel = ∑ i ∈ groundFinset (M ＼ {e}), c i
          rw [hN, hc'_sum]
          have hsf : f vDel + f vSing = 0 := hsum0
          linarith
        · have hAeq : A = vRay H := Subtype.ext (BergmanRay.ext hH); subst hAeq
          have h1 : ∑ i ∈ H.val, c i =
              (∑ i ∈ H.val, c' i) - (if i₀ ∈ H.val then f vSing else 0) := by
            have h2 : ∑ i ∈ H.val, c i =
                ∑ i ∈ H.val, (c' i - if i = i₀ then f vSing else 0) :=
              Finset.sum_congr rfl fun i hi ↦ by
                simp [c, show i ≠ e from fun h ↦ coloopRay_notMem M H (h ▸ hi)]
            rw [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ i₀]
          have hHval : f (vRay H) - f vSing * w H = ∑ i ∈ H.val, c' i := hc'_eq H
          change f (vRay H) = ∑ i ∈ H.val, c i
          rw [h1, ← hHval]; simp only [w]; split_ifs <;> ring
        · exact absurd hG (Finset.notMem_empty _)
    · rintro ⟨c, hc_sum, hfc⟩
      have hvS : f (eqv (Sum.inr true)) = c e := by
        change f vSing = c e; rw [hfc vSing]; simp [vSing, coloopRaySingleton]
      have hvD : f (eqv (Sum.inr false)) = ∑ i ∈ groundFinset (M ＼ {e}), c i := by
        change f vDel = _; rw [hfc vDel]; rfl
      refine ⟨?_, ?_⟩
      · dsimp only [Function.comp_apply]; rw [hvD, hvS, add_comm]
        rwa [hEqG, Finset.sum_insert he_notN] at hc_sum
      · let c' : α → ℝ := fun i ↦ c i + if i = i₀ then c e else 0
        refine ⟨c', ?_, fun H ↦ ?_⟩
        · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ i₀]
          simp only [hi₀_mem, ↓reduceIte]
          rw [hEqG, Finset.sum_insert he_notN] at hc_sum; linarith
        · dsimp only [Function.comp_apply]; rw [hvS]
          have hL : f (eqv (Sum.inl H)) = ∑ i ∈ H.val, c i := by
            change f (vRay H) = _; rw [hfc (vRay H)]; rfl
          rw [hL, Finset.sum_add_distrib, Finset.sum_ite_eq' _ i₀]
          dsimp only [w]; split_ifs <;> ring
  · -- pull_ray
    change iso.chowEquiv (SimplicialFan.p1BundleBaseHom B w (B.rayClass H)) = _
    simp only [SimplicialFan.p1BundleBaseHom_rayClass, Finset.notMem_empty, ↓reduceDIte, add_zero]
    change iso.chowEquiv (P.rayClass (Sum.inl H)) = _
    rw [iso.chowEquiv_rayClass]
    rfl
  · -- deg_eq
    dsimp only
    have hαEq : (∑ A : ColoopVert M e ∅, (if e ∈ A.1.val then (1 : ℝ) else 0) • S.rayClass A) =
        iso.chowEquiv (P.rayClass (Sum.inr true)) := by
      rw [Finset.sum_eq_single vSing]
      · have heS : e ∈ vSing.1.val := Finset.mem_singleton_self e
        simp only [heS, ↓reduceIte, one_smul]; rw [iso.chowEquiv_rayClass]; rfl
      · intro A _ hAne
        have henot : e ∉ A.1.val := fun heA ↦ by
          rcases A.2 heA with h1 | ⟨G, hG, _⟩
          · exact hAne (Subtype.ext (BergmanRay.ext h1))
          · exact absurd hG (Finset.notMem_empty G)
        simp [henot]
      · intro h; exact absurd (Finset.mem_univ vSing) h
    have h1 := SimplicialFan.balancedDeg_fanIso iso hPbal hSbal
      ⟨P.rayClass (Sum.inr true) * SimplicialFan.p1BundleBaseHom B w a.1, by
        have hm := SetLike.GradedMul.mul_mem (P.rayClass_mem_one (Sum.inr true))
          (SimplicialFan.p1BundleBaseHom_mem_piece B w a.2)
        have hdimP : 1 + B.dim = P.dim := by rw [SimplicialFan.p1Bundle_dim]; omega
        exact hdimP ▸ hm⟩
    have h2 := SimplicialFan.balancedDeg_p1Bundle_inr_mul_baseHom
      (isBalanced_bergmanFan (M ＼ {e})) w a
    rw [← h2, ← h1]; congr 1; apply Subtype.ext
    change (∑ A : ColoopVert M e ∅, (if e ∈ A.1.val then (1 : ℝ) else 0) • S.rayClass A) *
      iso.chowEquiv (SimplicialFan.p1BundleBaseHom B w a.1) =
      iso.chowEquiv (P.rayClass (Sum.inr true) * SimplicialFan.p1BundleBaseHom B w a.1)
    rw [hαEq, map_mul]

private noncomputable def coloopStageStep (M : Matroid α) [M.Loopless]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank)
    {U : Finset (BergmanRay (M ＼ {e}))} (hU : IsUpperRaySet M e U)
    (st : ColoopStage M he hr2 U)
    (G₀ : BergmanRay (M ＼ {e})) (hG₀_not : G₀ ∉ U)
    (hG₀_max : ∀ H : BergmanRay (M ＼ {e}), G₀.val ⊂ H.val → H ∈ U) :
    ColoopStage M he hr2 (insert G₀ U) := by
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  let u : ColoopVert M e U :=
    ⟨coloopRayLeft M he G₀, fun h ↦ absurd h (coloopRay_notMem M G₀)⟩
  let v : ColoopVert M e U := ⟨coloopRaySingleton M he hr2, fun _ ↦ Or.inl rfl⟩
  have huv_ne : u ≠ v := fun h ↦
    coloopRay_notMem M G₀ (congrArg (fun x ↦ x.1.val) h ▸ Finset.mem_singleton_self e)
  have huv_cone : ({u, v} : Finset (ColoopVert M e U)) ∈ st.fan.cones := by
    rw [st.cones_iff]
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inl (Or.inl Subset.rfl)
      · rw [Finset.mem_singleton.mp hB']
        exact Or.inr (Or.inr ⟨rfl, G₀, hG₀_not, rfl⟩)
    · rw [Finset.mem_singleton.mp hA']
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inr (Or.inl ⟨rfl, G₀, hG₀_not, rfl⟩)
      · rw [Finset.mem_singleton.mp hB']
        exact Or.inl (Or.inl Subset.rfl)
  let T := st.fan.subdiv u v huv_ne huv_cone
  have hTbal : T.IsBalanced := st.bal.subdiv u v huv_ne huv_cone
  let vNew : ColoopVert M e (insert G₀ U) :=
    ⟨coloopRayRight M he G₀, fun _ ↦ Or.inr ⟨G₀, Finset.mem_insert_self G₀ U, rfl⟩⟩
  let incl : ColoopVert M e U → ColoopVert M e (insert G₀ U) := fun A ↦
    ⟨A.1, fun heA ↦ by
      rcases A.2 heA with h1 | ⟨G, hG, hEq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨G, Finset.mem_insert_of_mem hG, hEq⟩⟩
  let toW : Option (ColoopVert M e U) → ColoopVert M e (insert G₀ U) :=
    Option.elim' vNew incl
  have htoW_bij : Function.Bijective toW := by
    constructor
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some A =>
          exfalso
          have hEq : insert e G₀.val = A.1.val := congrArg (fun z ↦ z.1.val) hxy
          have heA : e ∈ A.1.val := hEq ▸ Finset.mem_insert_self e _
          rcases A.2 heA with h1 | ⟨G, hGU, hGA⟩
          · obtain ⟨x, hx⟩ := G₀.nonempty
            have hx1 : x ∈ ({e} : Finset α) := h1 ▸ hEq ▸ Finset.mem_insert_of_mem hx
            exact coloopRay_notMem M G₀ (Finset.mem_singleton.mp hx1 ▸ hx)
          · have hEq' : insert e G₀.val = insert e G.val := hEq.trans hGA
            have hGG₀ : G₀.val = G.val := by
              have h := congrArg (fun s ↦ s.erase e) hEq'
              rwa [Finset.erase_insert (coloopRay_notMem M G₀),
                Finset.erase_insert (coloopRay_notMem M G)] at h
            exact hG₀_not (BergmanRay.ext hGG₀ ▸ hGU)
      | some A =>
        cases y with
        | none =>
          exfalso
          have hEq : A.1.val = insert e G₀.val := congrArg (fun z ↦ z.1.val) hxy
          have heA : e ∈ A.1.val := hEq ▸ Finset.mem_insert_self e _
          rcases A.2 heA with h1 | ⟨G, hGU, hGA⟩
          · obtain ⟨x, hx⟩ := G₀.nonempty
            have hx1 : x ∈ ({e} : Finset α) := h1 ▸ hEq ▸ Finset.mem_insert_of_mem hx
            exact coloopRay_notMem M G₀ (Finset.mem_singleton.mp hx1 ▸ hx)
          · have hEq' : insert e G.val = insert e G₀.val := hGA.symm.trans hEq
            have hGG₀ : G.val = G₀.val := by
              have h := congrArg (fun s ↦ s.erase e) hEq'
              rwa [Finset.erase_insert (coloopRay_notMem M G),
                Finset.erase_insert (coloopRay_notMem M G₀)] at h
            exact hG₀_not (BergmanRay.ext hGG₀.symm ▸ hGU)
        | some B =>
          exact congrArg some
            (Subtype.ext (congrArg (fun z : ColoopVert M e (insert G₀ U) ↦ z.1) hxy))
    · intro A
      by_cases hAnew : A = vNew
      · exact ⟨none, hAnew.symm⟩
      · have hAold : e ∈ A.1.val → A.1.val = {e} ∨ ∃ G ∈ U, A.1.val = insert e G.val := by
          intro heA
          rcases A.2 heA with h1 | ⟨G, hG, hEq⟩
          · exact Or.inl h1
          · rcases Finset.mem_insert.mp hG with rfl | hGU
            · exact absurd (Subtype.ext (BergmanRay.ext hEq)) hAnew
            · exact Or.inr ⟨G, hGU, hEq⟩
        exact ⟨some ⟨A.1, hAold⟩, Subtype.ext rfl⟩
  let eqv : Option (ColoopVert M e U) ≃ ColoopVert M e (insert G₀ U) :=
    Equiv.ofBijective toW htoW_bij
  let S := T.equivTransport eqv
  let iso : SimplicialFan.FanIso T S := T.equivTransportIso eqv
  have hSbal : S.IsBalanced := hTbal.fanIso iso
  let pullSub := st.fan.subdivPull u v huv_ne huv_cone
  let π' := (iso.chowEquiv.toAlgHom.comp pullSub).comp st.pull
  have hcompat_old : ∀ (A B : ColoopVert M e U),
      ¬((A = u ∧ B = v) ∨ (A = v ∧ B = u)) →
      (ColoopCompat M e (insert G₀ U) (incl A) (incl B) ↔ ColoopCompat M e U A B) := by
    intro A B hnot
    unfold ColoopCompat
    constructor
    · rintro (hsub | ⟨hA, G, hGnot, hB⟩ | ⟨hB, G, hGnot, hA⟩)
      · exact Or.inl hsub
      · exact Or.inr (Or.inl ⟨hA, G, fun h ↦ hGnot (Finset.mem_insert_of_mem h), hB⟩)
      · exact Or.inr (Or.inr ⟨hB, G, fun h ↦ hGnot (Finset.mem_insert_of_mem h), hA⟩)
    · rintro (hsub | ⟨hA, G, hGnot, hB⟩ | ⟨hB, G, hGnot, hA⟩)
      · exact Or.inl hsub
      · refine Or.inr (Or.inl ⟨hA, G, ?_, hB⟩)
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hGU
        · exact hnot (Or.inr ⟨Subtype.ext (BergmanRay.ext hA), Subtype.ext (BergmanRay.ext hB)⟩)
        · exact hGnot hGU
      · refine Or.inr (Or.inr ⟨hB, G, ?_, hA⟩)
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hGU
        · exact hnot (Or.inl ⟨Subtype.ext (BergmanRay.ext hA), Subtype.ext (BergmanRay.ext hB)⟩)
        · exact hGnot hGU
  have hcompat_new : ∀ (A : ColoopVert M e U),
      (ColoopCompat M e U A u ∧ ColoopCompat M e U A v) ↔
      ColoopCompat M e (insert G₀ U) (incl A) vNew := by
    intro A
    rcases coloopVert_cases he A with h1 | h2 | ⟨H, hH⟩ | ⟨H, hHU, hH⟩
    · -- A = {e}
      constructor
      · intro _
        exact Or.inl (Or.inl (by change A.1.val ⊆ insert e G₀.val; rw [h1]; simp))
      · intro _
        exact ⟨Or.inr (Or.inl ⟨h1, G₀, hG₀_not, rfl⟩), Or.inl (Or.inl (by rw [h1]; rfl))⟩
    · -- A = groundFinset (M ＼ {e})
      have hne_both : ¬ ColoopCompat M e U A v := by
        rintro ((hsub | hsub) | ⟨hA, _⟩ | ⟨_, G, _, hG⟩)
        · let _ := coloop_delete_nonempty M he hr2
          obtain ⟨x, hx⟩ := (M ＼ {e}).ground_nonempty
          have hxN : x ∈ groundFinset (M ＼ {e}) := mem_groundFinset.mpr hx
          have hxe : x = e := Finset.mem_singleton.mp (hsub (h2 ▸ hxN))
          rw [delete_ground] at hx; exact hx.2 hxe
        · have heN : e ∈ groundFinset (M ＼ {e}) := h2 ▸ hsub (Finset.mem_singleton_self e)
          have := mem_groundFinset.mp heN; rw [delete_ground] at this; exact this.2 rfl
        · let _ := coloop_delete_nonempty M he hr2
          obtain ⟨x, hx⟩ := (M ＼ {e}).ground_nonempty
          have hxe : x = e := Finset.mem_singleton.mp (hA ▸ h2 ▸ mem_groundFinset.mpr hx)
          rw [delete_ground] at hx; exact hx.2 hxe
        · exact G.val_ssubset_groundFinset.ne (hG.symm.trans h2)
      have hne_new : ¬ ColoopCompat M e (insert G₀ U) (incl A) vNew := by
        rintro ((hsub | hsub) | ⟨hA, _⟩ | ⟨hN, _⟩)
        · obtain ⟨x, hxN, hxG₀⟩ := Finset.exists_of_ssubset G₀.val_ssubset_groundFinset
          have hxins : x ∈ insert e G₀.val := hsub (h2 ▸ hxN)
          rcases Finset.mem_insert.mp hxins with rfl | hx'
          · have := mem_groundFinset.mp hxN; rw [delete_ground] at this; exact this.2 rfl
          · exact hxG₀ hx'
        · have heN : e ∈ groundFinset (M ＼ {e}) := h2 ▸ hsub (Finset.mem_insert_self e _)
          have := mem_groundFinset.mp heN; rw [delete_ground] at this; exact this.2 rfl
        · let _ := coloop_delete_nonempty M he hr2
          obtain ⟨x, hx⟩ := (M ＼ {e}).ground_nonempty
          have hxe : x = e := Finset.mem_singleton.mp (hA ▸ h2 ▸ mem_groundFinset.mpr hx)
          rw [delete_ground] at hx; exact hx.2 hxe
        · obtain ⟨x, hx⟩ := G₀.nonempty
          have hx1 : x ∈ ({e} : Finset α) := hN ▸ Finset.mem_insert_of_mem hx
          exact coloopRay_notMem M G₀ (Finset.mem_singleton.mp hx1 ▸ hx)
      exact ⟨fun h ↦ absurd h.2 hne_both, fun h ↦ absurd h hne_new⟩
    · -- A = H (ray of N)
      have heH := coloopRay_notMem M H
      constructor
      · rintro ⟨hcU, hcV⟩
        have hHnotU : H ∉ U := by
          rcases hcV with (h1 | h2) | ⟨hA, _⟩ | ⟨_, G, hGnot, hGeq⟩
          · obtain ⟨x, hx⟩ := H.nonempty
            exact absurd (Finset.mem_singleton.mp (h1 (hH ▸ hx)) ▸ hx) heH
          · exact absurd (hH ▸ h2 (Finset.mem_singleton_self e)) heH
          · exact absurd (hA ▸ Finset.mem_singleton_self e) (hH ▸ heH)
          · exact (BergmanRay.ext (hH.symm.trans hGeq)) ▸ hGnot
        have hHG₀ : H.val ⊆ G₀.val := by
          rcases hcU with (h1 | h2) | ⟨hA, _⟩ | ⟨hB, _⟩
          · exact hH ▸ h1
          · have hsub : G₀.val ⊆ H.val := hH ▸ h2
            by_cases hEq : G₀.val = H.val
            · exact hEq.symm.subset
            · exact absurd (hG₀_max H (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)) hHnotU
          · exact absurd (hA ▸ Finset.mem_singleton_self e) (hH ▸ heH)
          · exact absurd (hB ▸ Finset.mem_singleton_self e) (coloopRay_notMem M G₀)
        exact Or.inl (Or.inl (hH ▸ hHG₀.trans (Finset.subset_insert e G₀.val)))
      · intro hc
        have hHG₀ : H.val ⊆ G₀.val := by
          rcases hc with (h1 | h2) | ⟨hA, _⟩ | ⟨hN, _⟩
          · intro x hx
            have hxins : x ∈ insert e G₀.val := h1 (hH ▸ hx)
            rcases Finset.mem_insert.mp hxins with rfl | hx'
            · exact absurd hx heH
            · exact hx'
          · exact absurd (hH ▸ h2 (Finset.mem_insert_self e _)) heH
          · exact absurd (hA ▸ Finset.mem_singleton_self e) (hH ▸ heH)
          · obtain ⟨x, hx⟩ := G₀.nonempty
            have hx1 : x ∈ ({e} : Finset α) := hN ▸ Finset.mem_insert_of_mem hx
            exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) (coloopRay_notMem M G₀)
        have hHnotU : H ∉ U := fun hHU ↦ hG₀_not (hU H hHU G₀ hHG₀)
        exact ⟨Or.inl (Or.inl (hH ▸ hHG₀)), Or.inr (Or.inr ⟨rfl, H, hHnotU, hH⟩)⟩
    · -- A = insert e H for H ∈ U
      have heH := coloopRay_notMem M H
      have heG₀ := coloopRay_notMem M G₀
      have hHnotSub : ¬ H.val ⊆ G₀.val := fun hsub ↦ hG₀_not (hU H hHU G₀ hsub)
      constructor
      · rintro ⟨hcU, _⟩
        have hG₀H : G₀.val ⊆ H.val := by
          rcases hcU with (h1 | h2) | ⟨hA, _⟩ | ⟨hB, _⟩
          · exact absurd (h1 (hH ▸ Finset.mem_insert_self e _)) heG₀
          · intro x hx
            have hxins : x ∈ insert e H.val := hH ▸ h2 hx
            rcases Finset.mem_insert.mp hxins with rfl | hx'
            · exact absurd hx heG₀
            · exact hx'
          · obtain ⟨x, hx⟩ := H.nonempty
            have hx1 : x ∈ ({e} : Finset α) := hA ▸ hH ▸ Finset.mem_insert_of_mem hx
            exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) heH
          · exact absurd (hB ▸ Finset.mem_singleton_self e) heG₀
        exact Or.inl (Or.inr (hH ▸ Finset.insert_subset_insert e hG₀H))
      · intro hc
        have hG₀H : G₀.val ⊆ H.val := by
          rcases hc with (h1 | h2) | ⟨hA, _⟩ | ⟨hN, _⟩
          · exfalso; apply hHnotSub
            intro x hx
            have hxins : x ∈ insert e G₀.val := h1 (hH ▸ Finset.mem_insert_of_mem hx)
            rcases Finset.mem_insert.mp hxins with rfl | hx'
            · exact absurd hx heH
            · exact hx'
          · intro x hx
            have hxins : x ∈ insert e H.val := hH ▸ h2 (Finset.mem_insert_of_mem hx)
            rcases Finset.mem_insert.mp hxins with rfl | hx'
            · exact absurd hx heG₀
            · exact hx'
          · obtain ⟨x, hx⟩ := H.nonempty
            have hx1 : x ∈ ({e} : Finset α) := hA ▸ hH ▸ Finset.mem_insert_of_mem hx
            exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) heH
          · obtain ⟨x, hx⟩ := G₀.nonempty
            have hx1 : x ∈ ({e} : Finset α) := hN ▸ Finset.mem_insert_of_mem hx
            exact absurd (Finset.mem_singleton.mp hx1 ▸ hx) heG₀
        exact ⟨Or.inl (Or.inr (hH ▸ hG₀H.trans (Finset.subset_insert e H.val))),
          Or.inl (Or.inr (hH ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e _)))⟩
  refine
    { fan := S
      bal := hSbal
      dim_eq := st.dim_eq
      cones_iff := fun σ ↦ ?_
      linForms_iff := fun f ↦ ?_
      pull := π'
      pull_ray := fun H ↦ ?_
      pull_mem := fun {k a} ha ↦
        iso.chowEquiv_mem_piece (st.fan.subdivPull_mem_piece u v huv_ne huv_cone (st.pull_mem ha))
      deg_eq := fun a ↦ ?_
      fullKahler := fun hFK ↦ ((st.fullKahler hFK).subdiv u v huv_ne huv_cone).fanIso iso }
  · -- cones_iff
    rw [SimplicialFan.mem_equivTransport_cones_iff, SimplicialFan.mem_subdiv_cones_iff]
    let σ' := σ.map eqv.symm.toEmbedding
    have hnone_mem : none ∈ σ' ↔ vNew ∈ σ := by
      simp only [σ', Finset.mem_map]
      constructor
      · rintro ⟨A, hA, hEq⟩
        have hAeq : A = vNew := by have := congrArg eqv hEq; simpa [eqv, toW] using this
        exact hAeq ▸ hA
      · intro h; exact ⟨vNew, h, eqv.symm_apply_eq.mpr rfl⟩
    have hold_mem : ∀ A : ColoopVert M e U, A ∈ SimplicialFan.oldPart σ' ↔ incl A ∈ σ := by
      intro A
      rw [SimplicialFan.mem_oldPart]
      simp only [σ', Finset.mem_map]
      constructor
      · rintro ⟨B, hB, hEq⟩
        have hBeq : B = incl A := by have := congrArg eqv hEq; simpa [eqv, toW] using this
        exact hBeq ▸ hB
      · intro h; exact ⟨incl A, h, eqv.symm_apply_eq.mpr rfl⟩
    have hnotUV_compat : ¬ ColoopCompat M e (insert G₀ U) (incl u) (incl v) := by
      rintro ((h1 | h2) | ⟨hA, _⟩ | ⟨_, G, hGnot, hGeq⟩)
      · obtain ⟨x, hx⟩ := G₀.nonempty
        exact coloopRay_notMem M G₀ (Finset.mem_singleton.mp (h1 hx) ▸ hx)
      · exact coloopRay_notMem M G₀ (h2 (Finset.mem_singleton_self e))
      · exact coloopRay_notMem M G₀ (hA ▸ Finset.mem_singleton_self e)
      · have hGeq' : G₀.val = G.val := hGeq
        exact hGnot (BergmanRay.ext hGeq'.symm ▸ Finset.mem_insert_self G₀ U)
    have hcases_elem : ∀ A ∈ σ, A = vNew ∨ ∃ A₀ ∈ SimplicialFan.oldPart σ', A = incl A₀ := by
      intro A hA
      obtain ⟨x, hx⟩ := htoW_bij.2 A
      cases x with
      | none => exact Or.inl hx.symm
      | some A₀ =>
        have hx' : incl A₀ = A := hx
        exact Or.inr ⟨A₀, (hold_mem A₀).mpr (hx'.symm ▸ hA), hx.symm⟩
    have hσ'eq : σ.map eqv.symm.toEmbedding = σ' := rfl
    constructor
    · rintro ⟨hnotuv, hcond⟩ A hA B hB
      rw [hσ'eq] at hcond
      by_cases hN : none ∈ σ'
      · simp only [hN, ↓reduceIte, st.cones_iff] at hcond
        rcases hcases_elem A hA with rfl | ⟨A₀, hA₀, rfl⟩
        · rcases hcases_elem B hB with rfl | ⟨B₀, hB₀, rfl⟩
          · exact Or.inl (Or.inl Subset.rfl)
          · have h1 := (hcompat_new B₀).mp
              ⟨hcond B₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB₀)) u
                  (Finset.mem_insert_self u _),
               hcond B₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB₀)) v
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))⟩
            rcases h1 with (h | h) | h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        · rcases hcases_elem B hB with rfl | ⟨B₀, hB₀, rfl⟩
          · exact (hcompat_new A₀).mp
              ⟨hcond A₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA₀)) u
                  (Finset.mem_insert_self u _),
               hcond A₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA₀)) v
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))⟩
          · have hnot : ¬((A₀ = u ∧ B₀ = v) ∨ (A₀ = v ∧ B₀ = u)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hnotuv ⟨hA₀, hB₀⟩
              · exact hnotuv ⟨hB₀, hA₀⟩
            exact (hcompat_old A₀ B₀ hnot).mpr
              (hcond A₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA₀))
                B₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB₀)))
      · simp only [hN, ↓reduceIte, st.cones_iff] at hcond
        have hvNnot : vNew ∉ σ := fun h ↦ hN (hnone_mem.mpr h)
        rcases hcases_elem A hA with rfl | ⟨A₀, hA₀, rfl⟩
        · exact absurd hA hvNnot
        · rcases hcases_elem B hB with rfl | ⟨B₀, hB₀, rfl⟩
          · exact absurd hB hvNnot
          · have hnot : ¬((A₀ = u ∧ B₀ = v) ∨ (A₀ = v ∧ B₀ = u)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hnotuv ⟨hA₀, hB₀⟩
              · exact hnotuv ⟨hB₀, hA₀⟩
            exact (hcompat_old A₀ B₀ hnot).mpr (hcond A₀ hA₀ B₀ hB₀)
    · intro hcmp
      have hnotuv : ¬(u ∈ SimplicialFan.oldPart σ' ∧ v ∈ SimplicialFan.oldPart σ') := by
        rintro ⟨hu, hv⟩
        exact hnotUV_compat (hcmp (incl u) ((hold_mem u).mp hu) (incl v) ((hold_mem v).mp hv))
      refine ⟨hnotuv, ?_⟩
      rw [hσ'eq]
      by_cases hN : none ∈ σ'
      · simp only [hN, ↓reduceIte, st.cones_iff]
        have hvN : vNew ∈ σ := hnone_mem.mp hN
        intro A hA B hB
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact Or.inl (Or.inl Subset.rfl)
          · rcases Finset.mem_insert.mp hB' with rfl | hB''
            · exact Or.inr (Or.inr ⟨rfl, G₀, hG₀_not, rfl⟩)
            · have h1 := ((hcompat_new B).mpr (hcmp (incl B) ((hold_mem B).mp hB'') vNew hvN)).1
              rcases h1 with (h | h) | h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
        · rcases Finset.mem_insert.mp hA' with rfl | hA''
          · rcases Finset.mem_insert.mp hB with rfl | hB'
            · exact Or.inr (Or.inl ⟨rfl, G₀, hG₀_not, rfl⟩)
            · rcases Finset.mem_insert.mp hB' with rfl | hB''
              · exact Or.inl (Or.inl Subset.rfl)
              · have h1 := ((hcompat_new B).mpr (hcmp (incl B) ((hold_mem B).mp hB'') vNew hvN)).2
                rcases h1 with (h | h) | h | h
                · exact Or.inl (Or.inr h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
          · rcases Finset.mem_insert.mp hB with rfl | hB'
            · exact ((hcompat_new A).mpr (hcmp (incl A) ((hold_mem A).mp hA'') vNew hvN)).1
            · rcases Finset.mem_insert.mp hB' with rfl | hB''
              · exact ((hcompat_new A).mpr (hcmp (incl A) ((hold_mem A).mp hA'') vNew hvN)).2
              · have hnot : ¬((A = u ∧ B = v) ∨ (A = v ∧ B = u)) := by
                  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact hnotuv ⟨hA'', hB''⟩
                  · exact hnotuv ⟨hB'', hA''⟩
                exact (hcompat_old A B hnot).mp
                  (hcmp (incl A) ((hold_mem A).mp hA'') (incl B) ((hold_mem B).mp hB''))
      · simp only [hN, ↓reduceIte, st.cones_iff]
        intro A hA B hB
        have hnot : ¬((A = u ∧ B = v) ∨ (A = v ∧ B = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnotuv ⟨hA, hB⟩
          · exact hnotuv ⟨hB, hA⟩
        exact (hcompat_old A B hnot).mp
          (hcmp (incl A) ((hold_mem A).mp hA) (incl B) ((hold_mem B).mp hB))
  · -- linForms_iff
    rw [SimplicialFan.mem_equivTransport_linForms_iff, SimplicialFan.mem_subdiv_linForms_iff,
      st.linForms_iff]
    constructor
    · rintro ⟨hfnone, c, hc_sum, hfc⟩
      refine ⟨c, hc_sum, fun A ↦ ?_⟩
      obtain ⟨x, rfl⟩ := htoW_bij.2 A
      cases x with
      | none =>
        have h1 : f vNew = f (incl u) + f (incl v) := hfnone
        have hu : f (incl u) = ∑ i ∈ G₀.val, c i := hfc u
        have hv : f (incl v) = c e := by
          have hv' : f (incl v) = ∑ i ∈ v.1.val, c i := hfc v
          simpa [v, coloopRaySingleton] using hv'
        change f vNew = ∑ i ∈ insert e G₀.val, c i
        rw [Finset.sum_insert (coloopRay_notMem M G₀), add_comm, ← hu, ← hv, h1]
      | some A₀ => exact hfc A₀
    · rintro ⟨c, hc_sum, hfc⟩
      refine ⟨?_, c, hc_sum, fun A₀ ↦ hfc (incl A₀)⟩
      change f vNew = f (incl u) + f (incl v)
      rw [hfc vNew, hfc (incl u), hfc (incl v)]
      change ∑ i ∈ insert e G₀.val, c i = (∑ i ∈ G₀.val, c i) + ∑ i ∈ ({e} : Finset α), c i
      rw [Finset.sum_insert (coloopRay_notMem M G₀), Finset.sum_singleton, add_comm]
  · -- pull_ray
    dsimp only [π']
    rw [AlgHom.comp_apply, AlgHom.comp_apply, st.pull_ray H, map_add, map_add]
    have hL_pull : iso.chowEquiv (pullSub (st.fan.rayClass
        ⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩)) =
        S.rayClass ⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩ +
          if hEq : H = G₀ then S.rayClass vNew else 0 := by
      by_cases hEq : H = G₀
      · subst hEq
        simp only [↓reduceDIte]
        change iso.chowEquiv (pullSub (st.fan.rayClass u)) = _
        rw [SimplicialFan.subdivPull_rayClass_u, map_add, iso.chowEquiv_rayClass,
          iso.chowEquiv_rayClass]
        rfl
      · simp only [hEq, ↓reduceDIte, add_zero]
        have hneU : (⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩ :
            ColoopVert M e U) ≠ u := fun h ↦
          hEq (BergmanRay.ext (congrArg (fun z ↦ z.1.val) h))
        have hneV : (⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩ :
            ColoopVert M e U) ≠ v := fun h ↦
          coloopRay_notMem M H (congrArg (fun z ↦ z.1.val) h ▸ Finset.mem_singleton_self e)
        rw [st.fan.subdivPull_rayClass_of_ne u v huv_ne huv_cone hneU hneV, iso.chowEquiv_rayClass]
        rfl
    change iso.chowEquiv (pullSub (st.fan.rayClass _)) + iso.chowEquiv (pullSub _) = _
    rw [hL_pull]
    by_cases hHU : H ∈ U
    · have hneG₀ : H ≠ G₀ := fun h ↦ hG₀_not (h ▸ hHU)
      have hHins : H ∈ insert G₀ U := Finset.mem_insert_of_mem hHU
      simp only [hHU, hneG₀, hHins, ↓reduceDIte, add_zero]
      have hneU : (⟨coloopRayRight M he H, fun _ ↦ Or.inr ⟨H, hHU, rfl⟩⟩ :
          ColoopVert M e U) ≠ u := fun h ↦
        coloopRay_notMem M G₀ (congrArg (fun z ↦ z.1.val) h ▸ Finset.mem_insert_self e _)
      have hneV : (⟨coloopRayRight M he H, fun _ ↦ Or.inr ⟨H, hHU, rfl⟩⟩ :
          ColoopVert M e U) ≠ v := fun h ↦ by
        obtain ⟨x, hx⟩ := H.nonempty
        have hval : insert e H.val = {e} := congrArg (fun z ↦ z.1.val) h
        have hx1 : x ∈ ({e} : Finset α) := hval ▸ Finset.mem_insert_of_mem hx
        exact coloopRay_notMem M H (Finset.mem_singleton.mp hx1 ▸ hx)
      rw [st.fan.subdivPull_rayClass_of_ne u v huv_ne huv_cone hneU hneV, iso.chowEquiv_rayClass]
      rfl
    · by_cases hEq : H = G₀
      · subst hEq
        simp only [hHU, ↓reduceDIte, Finset.mem_insert_self, map_zero, add_zero]
        rfl
      · have hnotIns : H ∉ insert G₀ U := by
          simp only [Finset.mem_insert, hEq, hHU, or_self, not_false_eq_true]
        simp only [hHU, hEq, hnotIns, ↓reduceDIte, map_zero, add_zero]
  · -- deg_eq
    dsimp only
    let αU : st.fan.ChowRing :=
      ∑ A : ColoopVert M e U, (if e ∈ A.1.val then (1 : ℝ) else 0) • st.fan.rayClass A
    let αS : S.ChowRing :=
      ∑ A : ColoopVert M e (insert G₀ U), (if e ∈ A.1.val then (1 : ℝ) else 0) • S.rayClass A
    have hα_pull : iso.chowEquiv (pullSub αU) = αS := by
      have h1 : iso.chowEquiv (pullSub αU) =
          ∑ A : ColoopVert M e U,
            (if e ∈ A.1.val then (1 : ℝ) else 0) • iso.chowEquiv (pullSub (st.fan.rayClass A)) := by
        simp only [αU, map_sum, map_smul]
      rw [h1]
      have h2 : ∑ A : ColoopVert M e U,
            (if e ∈ A.1.val then (1 : ℝ) else 0) • iso.chowEquiv (pullSub (st.fan.rayClass A)) =
          S.rayClass vNew + ∑ A : ColoopVert M e U,
            (if e ∈ A.1.val then (1 : ℝ) else 0) • S.rayClass (incl A) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hv_mem : e ∈ v.1.val := Finset.mem_singleton_self e
        have hv_pull : iso.chowEquiv (pullSub (st.fan.rayClass v)) =
            S.rayClass (incl v) + S.rayClass vNew := by
          rw [SimplicialFan.subdivPull_rayClass_v, map_add, iso.chowEquiv_rayClass,
            iso.chowEquiv_rayClass]
          rfl
        have hrest : ∑ A ∈ Finset.univ.erase v,
              (if e ∈ A.1.val then (1 : ℝ) else 0) • iso.chowEquiv (pullSub (st.fan.rayClass A)) =
            ∑ A ∈ Finset.univ.erase v,
              (if e ∈ A.1.val then (1 : ℝ) else 0) • S.rayClass (incl A) := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hAv : A ≠ v := (Finset.mem_erase.mp hA).1
          by_cases hAu : A = u
          · subst hAu
            have heu : e ∉ u.1.val := coloopRay_notMem M G₀
            simp [heu]
          · rw [st.fan.subdivPull_rayClass_of_ne u v huv_ne huv_cone hAu hAv,
              iso.chowEquiv_rayClass]
            rfl
        simp only [hv_mem, ↓reduceIte, one_smul, hv_pull, hrest]
        ring
      rw [h2]
      have hsum_eqv : αS = ∑ x : Option (ColoopVert M e U),
          (if e ∈ (eqv x).1.val then (1 : ℝ) else 0) • S.rayClass (eqv x) :=
        (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm
      rw [hsum_eqv, Fintype.sum_option]
      have heNew : e ∈ (eqv none).1.val := Finset.mem_insert_self e _
      simp only [heNew, ↓reduceIte, one_smul]
      rfl
    have hαU_mem : αU ∈ st.fan.piece 1 :=
      Submodule.sum_mem _ fun A _ ↦ (st.fan.piece 1).smul_mem _ (st.fan.rayClass_mem_one A)
    have hdimU : 1 + (bergmanFan (M ＼ {e})).dim = st.fan.dim := by
      have := coloop_delete_rank M he
      rw [st.dim_eq, bergmanFan_dim]; omega
    have hprod_mem : αU * st.pull a.1 ∈ st.fan.piece st.fan.dim :=
      hdimU ▸ SetLike.GradedMul.mul_mem hαU_mem (st.pull_mem a.2)
    have h1 := SimplicialFan.balancedDeg_fanIso iso hTbal hSbal
      ⟨pullSub (αU * st.pull a.1), st.fan.subdivPull_mem_piece u v huv_ne huv_cone hprod_mem⟩
    have h2 := SimplicialFan.balancedDeg_subdivPull st.bal u v huv_ne huv_cone
      ⟨αU * st.pull a.1, hprod_mem⟩
    have h3 := st.deg_eq a
    have hLHS : S.balancedDeg hSbal ⟨αS * π' a.1,
        hdimU ▸ SetLike.GradedMul.mul_mem
          (Submodule.sum_mem _ fun A _ ↦ (S.piece 1).smul_mem _ (S.rayClass_mem_one A))
          (iso.chowEquiv_mem_piece
            (st.fan.subdivPull_mem_piece u v huv_ne huv_cone (st.pull_mem a.2)))⟩ =
        T.balancedDeg hTbal
          ⟨pullSub (αU * st.pull a.1),
            st.fan.subdivPull_mem_piece u v huv_ne huv_cone hprod_mem⟩ := by
      rw [← h1]
      congr 1; apply Subtype.ext
      change αS * iso.chowEquiv (pullSub (st.pull a.1)) =
        iso.chowEquiv (pullSub (αU * st.pull a.1))
      rw [map_mul, map_mul, hα_pull]
    exact hLHS.trans (h2.trans h3)

private lemma exists_coloopStage (M : Matroid α) [M.Loopless]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank) :
    ∀ n (U : Finset (BergmanRay (M ＼ {e}))), IsUpperRaySet M e U → U.card = n →
      Nonempty (ColoopStage M he hr2 U) := by
  intro n
  induction n with
  | zero =>
    intro U _ hcard
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    exact ⟨coloopStageEmpty M he hr2⟩
  | succ k ih =>
    intro U hU hcard
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨G₀, hG₀U, hmin⟩ := Finset.exists_min_image U (fun G ↦ G.val.card) hne
    let U' := U.erase G₀
    have hU'_upper : IsUpperRaySet M e U' := by
      intro G hG H hsub
      obtain ⟨hGne, hGU⟩ := Finset.mem_erase.mp hG
      have hHU : H ∈ U := hU G hGU H hsub
      refine Finset.mem_erase.mpr ⟨fun hHG₀ ↦ hGne ?_, hHU⟩
      subst hHG₀
      have hle := hmin G hGU
      exact BergmanRay.ext (Finset.eq_of_subset_of_card_le hsub hle)
    have hU'_card : U'.card = k := by
      rw [Finset.card_erase_of_mem hG₀U, hcard]; omega
    obtain ⟨st'⟩ := ih U' hU'_upper hU'_card
    have hG₀_not : G₀ ∉ U' := Finset.notMem_erase G₀ U
    have hG₀_max : ∀ H : BergmanRay (M ＼ {e}), G₀.val ⊂ H.val → H ∈ U' := by
      intro H hss
      exact Finset.mem_erase.mpr
        ⟨fun hEq ↦ hss.ne (congrArg BergmanRay.val hEq.symm), hU G₀ hG₀U H hss.subset⟩
    have hEqU : insert G₀ U' = U := Finset.insert_erase hG₀U
    rw [← hEqU]
    exact ⟨coloopStageStep M he hr2 hU'_upper st' G₀ hG₀_not hG₀_max⟩

private noncomputable def coloopUnivIso (M : Matroid α) [M.Loopless]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank)
    (st : ColoopStage M he hr2 Finset.univ) :
    SimplicialFan.FanIso st.fan (bergmanFan M) := by
  have hbij : Function.Bijective (Subtype.val : ColoopVert M e Finset.univ → BergmanRay M) := by
    constructor
    · exact Subtype.val_injective
    · intro R
      refine ⟨⟨R, fun heR ↦ ?_⟩, rfl⟩
      by_cases h1 : R.val = {e}
      · exact Or.inl h1
      · right
        have h2 : R.val ≠ groundFinset (M ＼ {e}) := fun h ↦
          (by simp [mem_groundFinset, delete_ground] : e ∉ groundFinset (M ＼ {e})) (h ▸ heR)
        refine ⟨coloopRayOfSdiff M he R h1 h2, Finset.mem_univ _, ?_⟩
        change R.val = insert e (R.val \ {e})
        rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase heR]
  let eqv : ColoopVert M e Finset.univ ≃ BergmanRay M := Equiv.ofBijective Subtype.val hbij
  refine
    { toEquiv := eqv
      dim_eq := st.dim_eq
      cones_iff := fun σ ↦ ?_
      linForms_iff := fun f ↦ ?_ }
  · rw [st.cones_iff, mem_bergmanFan_cones_iff]
    constructor
    · intro hcmp F hF G hG
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hF
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hG
      rcases hcmp A hA B hB with hsub | ⟨_, G', hG', _⟩ | ⟨_, G', hG', _⟩
      · exact hsub
      · exact absurd (Finset.mem_univ G') hG'
      · exact absurd (Finset.mem_univ G') hG'
    · intro hch A hA B hB
      exact Or.inl (hch (eqv A) (Finset.mem_map.mpr ⟨A, hA, rfl⟩)
        (eqv B) (Finset.mem_map.mpr ⟨B, hB, rfl⟩))
  · rw [st.linForms_iff, mem_bergmanFan_linForms_iff]
    constructor
    · rintro ⟨c, hc_sum, hfc⟩
      exact ⟨c, hc_sum, fun A ↦ hfc A.1⟩
    · rintro ⟨c, hc_sum, hfc⟩
      refine ⟨c, hc_sum, fun R ↦ ?_⟩
      obtain ⟨A, rfl⟩ := hbij.2 R
      exact hfc A

/-- **Coloop Kähler Closure**: if `e` is a coloop of `M`, `2 ≤ M.rank`, and `Σ_{M ＼ {e}}`
satisfies `FullKahler`, then `Σ_M` satisfies `FullKahler`. -/
theorem fullKahler_bergmanFan_of_isColoop (M : Matroid α) [M.Loopless]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank)
    (hFK : let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
      (bergmanFan (M ＼ {e})).FullKahler (isBalanced_bergmanFan (M ＼ {e}))) :
    (bergmanFan M).FullKahler (isBalanced_bergmanFan M) := by
  obtain ⟨st⟩ := exists_coloopStage M he hr2 (Finset.univ : Finset (BergmanRay (M ＼ {e}))).card
    Finset.univ (fun _ _ H _ ↦ Finset.mem_univ H) rfl
  exact (st.fullKahler hFK).fanIso (coloopUnivIso M he hr2 st)

/-- **Coloop Projection Formula**: for a coloop `e` of `M` with `2 ≤ M.rank`,
`deg_{Σ_M}(α_M · coloopPull(a)) = deg_{Σ_{M ＼ {e}}}(a)`. -/
theorem balancedDeg_bergmanAlpha_mul_coloopPull (M : Matroid α) [M.Loopless] [M.Nonempty]
    {e : α} (he : M.IsColoop e) (hr2 : 2 ≤ M.rank)
    (a : let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
      (bergmanFan (M ＼ {e})).piece (bergmanFan (M ＼ {e})).dim) :
    let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨(bergmanAlpha M).1 * coloopPull M he a.1, by
        have hdim : 1 + (bergmanFan (M ＼ {e})).dim = (bergmanFan M).dim := by
          have := coloop_delete_rank M he
          rw [bergmanFan_dim, bergmanFan_dim]; omega
        exact hdim ▸ SetLike.GradedMul.mul_mem (bergmanAlpha M).2 (coloopPull_mem_piece M he a.2)⟩ =
      (bergmanFan (M ＼ {e})).balancedDeg (isBalanced_bergmanFan (M ＼ {e})) a := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := coloop_delete_loopless M
  obtain ⟨st⟩ := exists_coloopStage M he hr2 (Finset.univ : Finset (BergmanRay (M ＼ {e}))).card
    Finset.univ (fun _ _ H _ ↦ Finset.mem_univ H) rfl
  let iso := coloopUnivIso M he hr2 st
  have hpull_eq : iso.chowEquiv.toAlgHom.comp st.pull = coloopPull M he := by
    apply (bergmanFan (M ＼ {e})).chowRing_algHom_ext
    intro H
    change iso.chowEquiv (st.pull ((bergmanFan (M ＼ {e})).rayClass H)) = _
    rw [st.pull_ray H, coloopPull_rayClass M he H]
    simp only [Finset.mem_univ, ↓reduceDIte, map_add]
    exact congrArg₂ (· + ·)
      (iso.chowEquiv_rayClass
        ⟨coloopRayLeft M he H, fun h ↦ absurd h (coloopRay_notMem M H)⟩)
      (iso.chowEquiv_rayClass
        ⟨coloopRayRight M he H, fun _ ↦ Or.inr ⟨H, Finset.mem_univ H, rfl⟩⟩)
  let αU : st.fan.ChowRing :=
    ∑ A : ColoopVert M e Finset.univ, (if e ∈ A.1.val then (1 : ℝ) else 0) • st.fan.rayClass A
  have hα_eq : iso.chowEquiv αU = (bergmanAlpha M).1 := by
    rw [bergmanAlpha_eq_at M he.mem_ground, bergmanAlphaAt_val]
    simp only [αU, map_sum, map_smul, iso.chowEquiv_rayClass]
    exact Fintype.sum_equiv iso.toEquiv _ _ fun _ ↦ rfl
  have hdimU : 1 + (bergmanFan (M ＼ {e})).dim = st.fan.dim := by
    have := coloop_delete_rank M he
    rw [st.dim_eq, bergmanFan_dim]; omega
  have hαU_mem : αU ∈ st.fan.piece 1 :=
    Submodule.sum_mem _ fun A _ ↦ (st.fan.piece 1).smul_mem _ (st.fan.rayClass_mem_one A)
  have h1 := SimplicialFan.balancedDeg_fanIso iso st.bal (isBalanced_bergmanFan M)
    ⟨αU * st.pull a.1, hdimU ▸ SetLike.GradedMul.mul_mem hαU_mem (st.pull_mem a.2)⟩
  have h2 := st.deg_eq a
  rw [← h2, ← h1]
  congr 1
  apply Subtype.ext
  change (bergmanAlpha M).1 * coloopPull M he a.1 = iso.chowEquiv (αU * st.pull a.1)
  rw [map_mul, hα_eq, ← hpull_eq]
  rfl

end ColoopTower

end Matroid
