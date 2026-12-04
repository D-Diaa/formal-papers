module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Outerplane
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.EdgeSubdivision

import PaperLib.Combinatorics.RibbonGraph.CleanMap.OuterplaneSubdivision
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Degeneracy

/-!
# Outerplane 5-Coupled-Choosability (`IsOuterplane.isCoupledChoosable_five`)

This module proves Wang–Lih's theorem that every outerplane finite ribbon graph is coupled
`5`-choosable (`M.IsCoupledChoosable 5`, hence `M.coupledChromaticNumber ≤ 5`), together with its
consequence for connected edge-restrictions (`IsOuterplane.isCoupledChoosable_restrictEdges_five`)
and non-vacuity witnesses on `planarBouquet` and `planarSquareCycle`.
-/

public section

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### Private Algebraic and Coloring Helpers -/

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private theorem rot_inv_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.rot⁻¹ (M.edgeRev d) = M.facePerm d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]

private theorem facePerm_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
  rw [← rot_inv_edgeRev, M.edgeRev_apply_apply]

private theorem vertexOf_rot_inv (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexOf (M.rot⁻¹ d) = M.vertexOf d := by
  have h := M.vertexOf_rot (M.rot⁻¹ d); rw [perm_apply_inv] at h; exact h.symm

private theorem vertexOf_deleteEdge_eq_iff (M : RibbonGraph.{u}) (d : M.D)
    (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).vertexOf x = (M.deleteEdge d).vertexOf y ↔
      M.vertexOf x.1 = M.vertexOf y.1 :=
  ((M.deleteEdge d).vertexOf_eq_vertexOf_iff.trans
    (sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y)).trans M.vertexOf_eq_vertexOf_iff.symm

private theorem not_rot_stabilize_edge_aux {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    (d : M.D) (hE : 2 ≤ M.edgeCount) (hd : M.rot d = d) :
    M.rot (M.edgeRev d) ≠ M.edgeRev d := fun hd' ↦ by
  have hf_rev : M.facePerm (M.edgeRev d) = d :=
    (facePerm_edgeRev M d).trans (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)
  have hface : M.faceOf d = M.faceOf (M.edgeRev d) :=
    ((M.faceOf_facePerm (M.edgeRev d)).symm.trans (congrArg M.faceOf hf_rev)).symm
  have hχ := M.eulerChar_deleteEdge_add_of_faceOf_eq hface
  have hdrop : droppedCycles M.rot d (M.edgeRev d) = 2 := by
    rw [droppedCycles_def]; split_ifs <;> simp_all
  have hχ2 := (M.isPlanar_iff_eulerChar_eq_two.mp hM).2
  have hχ' := ((M.deleteEdge d).isPlanar_iff_eulerChar_eq_two.mp
    (hM.isPlanar_deleteEdge_of_rot_eq hE hd)).2
  rw [hdrop, hχ2, hχ'] at hχ; omega

private theorem sameCycle_mul_swap_iff_of_ne {α : Type*} [DecidableEq α] [Finite α]
    (σ : Equiv.Perm α) {a b x y : α} (hab : ¬ σ.SameCycle a b)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  let sw := Equiv.swap a b; have hsw_inv : sw⁻¹ = sw := Equiv.symm_swap a b
  have hconj : sw * (sw * σ) * sw⁻¹ = σ * sw := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul, hsw_inv]
  have hswap_sc : (σ * sw).SameCycle x y ↔ (sw * σ).SameCycle x y := by
    rw [← hconj, Equiv.Perm.sameCycle_conj, hsw_inv,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
  have hsw_ab : (sw * σ).SameCycle a b :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ.injective.mem_periodicPts b) hab
  rw [hswap_sc]
  refine ⟨fun h ↦ h.sameCycle_or_of_swap_mul, fun h ↦ h.elim
    (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab) fun ⟨hu, hv⟩ ↦ ?_⟩
  have hto (z : α) (hz : σ.SameCycle z a ∨ σ.SameCycle z b) : (sw * σ).SameCycle z a :=
    hz.elim (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab)
      fun h' ↦ (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab h').trans hsw_ab.symm
  exact (hto x hu).trans (hto y hv).symm

/-! ### Part 1: Outerplane `5`-Coupled-Choosability (`IsOuterplane.isCoupledChoosable_five`) -/

section OuterplaneFiveChoosable

private theorem hasListColoring_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset ℕ) (hL : ∀ v, Fintype.card V ≤ (L v).card) : G.HasListColoring L := by
  classical
  have aux : ∀ s : Finset V, ∃ c : V → ℕ,
      (∀ v ∈ s, c v ∈ L v) ∧ (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c₀, hc₀, hval₀⟩ := ih
      have hlt : (s.image c₀).card < (L a).card := by
        refine Finset.card_image_le.trans_lt
          (lt_of_lt_of_le ?_ ((insert a s).card_le_univ.trans (hL a)))
        rw [Finset.card_insert_of_notMem ha]; omega
      obtain ⟨ca, hca, hca_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨fun v ↦ if v = a then ca else c₀ v, fun v hv ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [hca]
        · have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
          simp [hva, hc₀ v hv]
      · rcases Finset.mem_insert.mp hu with hua | hu <;>
          rcases Finset.mem_insert.mp hv with hva | hv
        · exact absurd (hua.trans hva.symm) hadj.ne
        · have hvne : v ≠ a := fun h ↦ ha (h ▸ hv)
          simp only [hua, ↓reduceIte, hvne]
          exact fun h ↦ hca_not (Finset.mem_image.mpr ⟨v, hv, h.symm⟩)
        · have hune : u ≠ a := fun h ↦ ha (h ▸ hu)
          simp only [hva, ↓reduceIte, hune]
          exact fun h ↦ hca_not (Finset.mem_image.mpr ⟨u, hu, h⟩)
        · have hune : u ≠ a := fun h ↦ ha (h ▸ hu)
          have hvne : v ≠ a := fun h ↦ ha (h ▸ hv)
          simp only [hune, hvne, ↓reduceIte]; exact hval₀ u hu v hv hadj
  obtain ⟨c, hc, hval⟩ := aux Finset.univ
  exact (SimpleGraph.hasListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk c fun hadj ↦ hval _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj,
      fun v ↦ hc v (Finset.mem_univ v)⟩

private theorem isCoupledChoosable_of_card_le {M : RibbonGraph.{u}} {k : ℕ}
    (hk : M.vertexCount + M.faceCount ≤ k) : M.IsCoupledChoosable k := by
  rw [M.isCoupledChoosable_iff]; intro L hL
  refine (M.hasCoupledListColoring_iff).mpr (hasListColoring_of_card_le M.coupledGraph L fun x ↦ ?_)
  rw [Fintype.card_sum, ← M.vertexCount_def, ← M.faceCount_def]; exact hk.trans (hL x)

private noncomputable def equivOfInjCard {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (hc : Fintype.card α = Fintype.card β) : α ≃ β :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩)

private theorem card_subtype_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have h1 := Fintype.card_subtype_compl (fun x : α ↦ x = a)
  have h2 : Fintype.card {x : α // x ≠ a} = Fintype.card {x : α // ¬ x = a} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [Fintype.card_subtype_eq] at h1; omega

private def sumInlComplEquiv {α β γ : Type*} (a : α) (e₁ : γ ≃ {x : α // x ≠ a}) :
    γ ⊕ β ≃ {x : α ⊕ β // x ≠ .inl a} :=
  (Equiv.sumCongr e₁ (Equiv.refl β)).trans
    { toFun := fun | .inl u => ⟨.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩ | .inr f => ⟨.inr f, by simp⟩
      invFun := fun
        | ⟨.inl u, h⟩ => .inl ⟨u, fun h' ↦ h (congrArg Sum.inl h')⟩ | ⟨.inr f, _⟩ => .inr f
      left_inv := by rintro (⟨_, _⟩ | _) <;> rfl
      right_inv := by rintro ⟨u | f, _⟩ <;> rfl }

private def sumInrComplEquiv {α β γ : Type*} (b : β) (e₂ : γ ≃ {y : β // y ≠ b}) :
    α ⊕ γ ≃ {x : α ⊕ β // x ≠ .inr b} :=
  (Equiv.sumCongr (Equiv.refl α) e₂).trans
    { toFun := fun | .inl u => ⟨.inl u, by simp⟩ | .inr g => ⟨.inr g.1, fun h ↦ g.2 (Sum.inr.inj h)⟩
      invFun := fun
        | ⟨.inl u, _⟩ => .inl u | ⟨.inr g, h⟩ => .inr ⟨g, fun h' ↦ h (congrArg Sum.inr h')⟩
      left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro ⟨u | g, _⟩ <;> rfl }

private theorem isCoupledChoosable_five_of_erase {M N : RibbonGraph.{u}}
    (hN : N.IsCoupledChoosable 5) (x₀ : M.Vertex ⊕ M.Face)
    (e : N.Vertex ⊕ N.Face ≃ {x : M.Vertex ⊕ M.Face // x ≠ x₀})
    (hadj : ∀ a b, M.coupledGraph.Adj (e a).1 (e b).1 → N.coupledGraph.Adj a b)
    (S : Finset (M.Vertex ⊕ M.Face)) (hS : S.card ≤ 4)
    (hS_cov : ∀ y, M.coupledGraph.Adj x₀ y → y ∈ S) : M.IsCoupledChoosable 5 := by
  classical
  rw [M.isCoupledChoosable_iff]; intro L hL
  obtain ⟨cN, hcN⟩ := (N.hasCoupledListColoring_iff).mp
    (((N.isCoupledChoosable_iff 5).mp hN) (fun a ↦ L (e a).1) fun a ↦ hL _)
  let colN : M.Vertex ⊕ M.Face → ℕ := fun y ↦ if h : y = x₀ then 0 else cN (e.symm ⟨y, h⟩)
  have hlt : (S.image colN).card < (L x₀).card :=
    lt_of_le_of_lt (Finset.card_image_le.trans hS) (lt_of_lt_of_le (by decide) (hL x₀))
  obtain ⟨cx₀, hcx₀_mem, hcx₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let col : M.Vertex ⊕ M.Face → ℕ := fun x ↦ if h : x = x₀ then cx₀ else cN (e.symm ⟨x, h⟩)
  refine (M.hasCoupledListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk col fun {x y} hxy ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = x₀
    · subst hx; have hy : y ≠ x := hxy.ne'
      simp only [col, ↓reduceDIte, hy]
      exact fun h ↦ hcx₀_not (Finset.mem_image.mpr ⟨y, hS_cov y hxy, by simp [colN, hy, h.symm]⟩)
    · by_cases hy : y = x₀
      · subst hy; simp only [col, hx, ↓reduceDIte]
        exact fun h ↦ hcx₀_not (Finset.mem_image.mpr ⟨x, hS_cov x hxy.symm, by simp [colN, hx, h]⟩)
      · simp only [col, hx, hy, ↓reduceDIte]; exact cN.valid (hadj _ _ (by simpa using hxy))
  · change col x ∈ L x; dsimp only [col]
    split_ifs with hx
    · exact hx ▸ hcx₀_mem
    · have h := hcN (e.symm ⟨x, hx⟩)
      rwa [congrArg Subtype.val (e.apply_symm_apply _)] at h

private theorem deleteEdge_faceOf_eq_iff_of_faceOf_ne {M : RibbonGraph.{u}} {d : M.D}
    (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).faceOf x = (M.deleteEdge d).faceOf y ↔
      M.faceOf x.1 = M.faceOf y.1 ∨
        ((M.faceOf x.1 = M.faceOf d ∨ M.faceOf x.1 = M.faceOf (M.edgeRev d)) ∧
         (M.faceOf y.1 = M.faceOf d ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d))) := by
  classical
  have hns : ¬ M.facePerm.SameCycle d (M.edgeRev d) := fun h ↦ hface (M.faceOf_eq_faceOf_iff.mpr h)
  rw [(M.deleteEdge d).faceOf_eq_faceOf_iff, M.facePerm_deleteEdge d]
  change (skipPerm (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d)).SameCycle
    (x : M.DeleteDart d) y ↔ _
  rw [sameCycle_skipPerm_iff _ d (M.edgeRev d) (x : M.DeleteDart d) y,
    sameCycle_mul_swap_iff_of_ne M.facePerm hns x.2 y.2]
  simp only [← M.faceOf_eq_faceOf_iff]

private theorem deleteEdge_faceOf_eq_iff_of_rot_eq {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    (hE : 2 ≤ M.edgeCount) {d : M.D} (hd : M.rot d = d) (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).faceOf x = (M.deleteEdge d).faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
  classical
  have hnd' : M.rot (M.edgeRev d) ≠ M.edgeRev d := not_rot_stabilize_edge_aux hM d hE hd
  have hf_rev : M.facePerm (M.edgeRev d) = d :=
    (facePerm_edgeRev M d).trans (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)
  let p := M.facePerm d
  have hfp_eq : (M.deleteEdge d).facePerm = skipPerm M.facePerm d (M.edgeRev d) := by
    ext z; apply Subtype.ext
    have hfp : ((M.deleteEdge d).facePerm z).1 =
        skipStep (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) z.1 :=
      congrArg (fun σ : Equiv.Perm (M.DeleteDart d) ↦ (σ z).1) (M.facePerm_deleteEdge d)
    change ((M.deleteEdge d).facePerm z).1 = skipStep M.facePerm d (M.edgeRev d) z.1
    rw [hfp, skipStep_def, skipStep_def, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
    have hfx_ne_d : M.facePerm z.1 ≠ d := fun h ↦ z.2.2 (M.facePerm.injective (h.trans hf_rev.symm))
    by_cases hfx_eq : M.facePerm z.1 = M.edgeRev d
    · have hp_ne_d' : p ≠ M.edgeRev d :=
        fun h ↦ hnd' (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans h)).symm
      have hp_ne_d : p ≠ d := fun h ↦ M.edgeRev_ne d <|
        (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans h)).trans hd
      have hsw2 : (M.facePerm * Equiv.swap d (M.edgeRev d)) (M.facePerm z.1) = p := by
        rw [hfx_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hffx : M.facePerm (M.facePerm z.1) = d := by rw [hfx_eq, hf_rev]
      rw [hsw2]; split_ifs <;> simp_all [p]
    · split_ifs <;> simp_all
  rw [(M.deleteEdge d).faceOf_eq_faceOf_iff, hfp_eq, M.faceOf_eq_faceOf_iff]
  exact sameCycle_skipPerm_iff M.facePerm d (M.edgeRev d) (x : M.DeleteDart d) y

private noncomputable def deleteEdgeVertexEquiv {M : RibbonGraph.{u}} (d : M.D)
    (hV : (M.deleteEdge d).vertexCount = M.vertexCount) : (M.deleteEdge d).Vertex ≃ M.Vertex :=
  equivOfInjCard
    (Quotient.lift (fun x : (M.deleteEdge d).D ↦ M.vertexOf x.1) fun _ _ hab ↦
      (vertexOf_deleteEdge_eq_iff M d _ _).mp (Quotient.sound hab))
    (fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := (M.deleteEdge d).vertexOf_surjective a
      obtain ⟨y, rfl⟩ := (M.deleteEdge d).vertexOf_surjective b
      exact (vertexOf_deleteEdge_eq_iff M d x y).mpr hab)
    (by rw [← (M.deleteEdge d).vertexCount_def, ← M.vertexCount_def, hV])

private theorem deleteEdge_counts_of_faceOf_ne {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    (hE : 2 ≤ M.edgeCount) {d : M.D}
    (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d)) :
    (M.deleteEdge d).vertexCount = M.vertexCount ∧
      (M.deleteEdge d).faceCount + 1 = M.faceCount := by
  have hdrop := (M.isPlanar_iff.mp hM).1.droppedCycles_eq_zero_of_faceOf_ne hE hface
  have hV : (M.deleteEdge d).vertexCount = M.vertexCount := by
    have := M.vertexCount_deleteEdge_add_dropped d; omega
  have hχM := (M.isPlanar_iff_eulerChar_eq_two.mp hM).2
  have hχN := ((M.isPlanar_iff.mp hM).1.isPlanar_deleteEdge_iff_of_faceOf_ne hE hface).mpr hM
  have hχ2 := ((M.deleteEdge d).isPlanar_iff_eulerChar_eq_two.mp hχN).2
  have hE1 := M.edgeCount_deleteEdge_add_one d
  rw [M.eulerChar_def] at hχM; rw [(M.deleteEdge d).eulerChar_def] at hχ2
  exact ⟨hV, by omega⟩

private theorem monogon_dart_spec {M : RibbonGraph.{u}} {f : M.Face} (hdeg : M.faceDegree f = 1)
    {d : M.D} (hd : M.faceOf d = f) :
    M.facePerm d = d ∧ (∀ z : M.D, M.faceOf z = f ↔ z = d) ∧
      M.faceOf d ≠ M.faceOf (M.edgeRev d) ∧ M.rot d ≠ d ∧ M.rot (M.edgeRev d) ≠ M.edgeRev d := by
  have hfp_d : M.facePerm d = d := Function.minimalPeriod_eq_one_iff_isFixedPt.mp
    ((M.faceDegree_faceOf_eq_minimalPeriod d).symm.trans (hd ▸ hdeg))
  have hfeq : ∀ z : M.D, M.faceOf z = f ↔ z = d := fun z ↦
    ⟨fun h ↦ ((M.faceOf_eq_faceOf_iff.mp (hd.trans h.symm)).eq_of_left hfp_d).symm, fun h ↦ h ▸ hd⟩
  have hface : M.faceOf d ≠ M.faceOf (M.edgeRev d) :=
    fun h ↦ M.edgeRev_ne d ((hfeq (M.edgeRev d)).mp (hd ▸ h.symm))
  have hrev_rot : M.edgeRev d = M.rot d :=
    Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans hfp_d)
  have hrot1 : M.rot d ≠ d := fun h ↦ M.edgeRev_ne d (hrev_rot.trans h)
  have hrot2 : M.rot (M.edgeRev d) ≠ M.edgeRev d :=
    fun h ↦ hrot1 (M.rot.injective (hrev_rot.symm ▸ h))
  exact ⟨hfp_d, hfeq, hface, hrot1, hrot2⟩

private theorem inner_bigon_dart_spec {M : RibbonGraph.{u}} {f₀ f : M.Face}
    (hM : M.IsOuterplaneAt f₀) (hf0 : f ≠ f₀) (hdeg : M.faceDegree f = 2)
    {d₁ : M.D} (hd1 : M.faceOf d₁ = f) :
    (∀ z : M.D, M.faceOf z = f → z = d₁ ∨ z = M.facePerm d₁) ∧
      M.facePerm (M.facePerm d₁) = d₁ ∧ M.facePerm d₁ ≠ d₁ ∧
      M.rot d₁ ≠ d₁ ∧ M.rot (M.edgeRev d₁) ≠ M.edgeRev d₁ ∧
      M.faceOf (M.edgeRev d₁) ≠ f ∧ M.faceOf (M.edgeRev (M.facePerm d₁)) ≠ f := by
  let d₂ := M.facePerm d₁
  have hd2_f : M.faceOf d₂ = f := (M.faceOf_facePerm d₁).trans hd1
  have hcov : ∀ z : M.D, M.faceOf z = f → z = d₁ ∨ z = d₂ := fun z hz ↦ by
    let e := M.faceCycleEquiv d₁; let k := e.symm ⟨z, hz.trans hd1.symm⟩
    have hk_lt : k.val < 2 := lt_of_lt_of_eq k.isLt ((congrArg M.faceDegree hd1).trans hdeg)
    have hk_eq : (M.facePerm ^ k.val) d₁ = z :=
      (M.faceCycleEquiv_apply_val d₁ k).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · left; rw [h0, pow_zero] at hk_eq; exact hk_eq.symm
    · right; rw [h1, pow_one] at hk_eq; exact hk_eq.symm
  have hfp2 : M.facePerm d₂ = d₁ := by
    have := M.facePerm_pow_faceDegree d₁; rwa [hd1, hdeg, pow_two, Equiv.Perm.mul_apply] at this
  have hd2_ne : d₂ ≠ d₁ := fun h ↦ by
    have := (M.faceDegree_faceOf_eq_minimalPeriod d₁).trans
      (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h)
    rw [hd1, hdeg] at this; omega
  have hrot1 : M.rot d₁ ≠ d₁ := fun h ↦ hf0 (hd1.symm.trans (hM.faceOf_eq_of_rot_eq h))
  have hd1_rev : M.faceOf (M.edgeRev d₁) ≠ f := fun h ↦ by
    rcases hcov (M.edgeRev d₁) h with h1 | h2
    · exact M.edgeRev_ne d₁ h1
    · have : M.rot⁻¹ d₁ = d₁ := (facePerm_edgeRev M d₁).symm.trans (h2 ▸ hfp2)
      exact hrot1 (Equiv.Perm.inv_eq_iff_eq.mp this).symm
  have hd2_rev : M.faceOf (M.edgeRev d₂) ≠ f := fun h ↦ by
    rcases hcov (M.edgeRev d₂) h with h1 | h2
    · have : M.rot⁻¹ d₂ = d₂ := (facePerm_edgeRev M d₂).symm.trans (congrArg M.facePerm h1)
      exact hf0 (hd2_f.symm.trans (hM.faceOf_eq_of_rot_eq (Equiv.Perm.inv_eq_iff_eq.mp this).symm))
    · exact M.edgeRev_ne d₂ h2
  have hrot2 : M.rot (M.edgeRev d₁) ≠ M.edgeRev d₁ := fun h ↦ hd1_rev <| by
    have hd2_eq : d₂ = M.edgeRev d₁ :=
      (rot_inv_edgeRev M d₁).symm.trans (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)
    exact hd2_eq ▸ hd2_f
  exact ⟨hcov, hfp2, hd2_ne, hrot1, hrot2, hd1_rev, hd2_rev⟩

private theorem isCoupledChoosable_five_of_rot_eq {M N : RibbonGraph.{u}} (hM : M.IsPlanar)
    (hE : 4 ≤ M.edgeCount) {d₁ : M.D} (hd₁ : M.rot d₁ = d₁)
    (hN_def : N = M.deleteEdge d₁) (hN : N.IsCoupledChoosable 5) : M.IsCoupledChoosable 5 := by
  classical
  subst hN_def
  let N := M.deleteEdge d₁; have hE2 : 2 ≤ M.edgeCount := by omega
  have hnd' := not_rot_stabilize_edge_aux hM d₁ hE2 hd₁
  have ⟨hV1, hF0⟩ := M.vertexCount_and_faceCount_deleteEdge_of_leaf hd₁ hnd'
  let v₀ := M.vertexOf d₁; let f₁ := M.faceOf d₁
  have hf_rev : M.faceOf (M.edgeRev d₁) = f₁ :=
    (M.faceOf_facePerm (M.edgeRev d₁)).symm.trans
      (congrArg M.faceOf ((facePerm_edgeRev M d₁).trans (Equiv.Perm.inv_eq_iff_eq.mpr hd₁.symm)))
  have hveq : ∀ z : M.D, M.vertexOf z = v₀ ↔ z = d₁ :=
    fun z ↦ ⟨fun h ↦ (M.vertexOf_eq_vertexOf_iff.mp h).symm.eq_of_left hd₁ |>.symm,
      fun h ↦ h ▸ rfl⟩
  let eV : N.Vertex ≃ {u : M.Vertex // u ≠ v₀} := equivOfInjCard
    (Quotient.lift (fun x : N.D ↦ ⟨M.vertexOf x.1, fun h ↦ x.2.1 ((hveq x.1).mp h)⟩)
      fun _ _ hab ↦ Subtype.ext ((vertexOf_deleteEdge_eq_iff M d₁ _ _).mp (Quotient.sound hab)))
    (fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := N.vertexOf_surjective a; obtain ⟨y, rfl⟩ := N.vertexOf_surjective b
      exact (vertexOf_deleteEdge_eq_iff M d₁ x y).mpr (congrArg Subtype.val hab))
    (by
      have h1 := card_subtype_ne_add_one v₀
      rw [← M.vertexCount_def, ← hV1, N.vertexCount_def] at h1
      exact (Nat.add_right_cancel h1).symm)
  let eF : N.Face ≃ M.Face := equivOfInjCard
    (Quotient.lift (fun x : N.D ↦ M.faceOf x.1) fun _ _ hab ↦
      (deleteEdge_faceOf_eq_iff_of_rot_eq hM hE2 hd₁ _ _).mp (Quotient.sound hab))
    (fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := N.faceOf_surjective a; obtain ⟨y, rfl⟩ := N.faceOf_surjective b
      exact (deleteEdge_faceOf_eq_iff_of_rot_eq hM hE2 hd₁ x y).mpr hab)
    (by rw [← N.faceCount_def, ← M.faceCount_def, hF0])
  have hp_ok : M.facePerm d₁ ≠ d₁ ∧ M.facePerm d₁ ≠ M.edgeRev d₁ :=
    ⟨fun h ↦ M.edgeRev_ne d₁ <|
        (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d₁).trans h)).trans hd₁,
     fun h ↦ hnd' (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d₁).trans h)).symm⟩
  let S : Finset (M.Vertex ⊕ M.Face) := {.inl (M.vertexOf (M.edgeRev d₁)), .inr f₁}
  have hadj_ir : ∀ u g, M.coupledGraph.Adj (.inl (eV u).1) (.inr (eF g)) →
      N.coupledGraph.Adj (.inl u) (.inr g) := fun u g h ↦ by
    rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at h ⊢
    obtain ⟨z, hz1, hz2⟩ := h; have hz1_ne : z ≠ d₁ := fun h ↦ (eV u).2 (hz1 ▸ h ▸ rfl)
    by_cases hz2_ne : z = M.edgeRev d₁
    · refine ⟨⟨M.facePerm d₁, hp_ok⟩, eV.injective (Subtype.ext ?_), eF.injective ?_⟩
      · change M.vertexOf (M.facePerm d₁) = (eV u).1
        rw [← rot_inv_edgeRev, vertexOf_rot_inv, ← hz2_ne]; exact hz1
      · change M.faceOf (M.facePerm d₁) = eF g
        exact (M.faceOf_facePerm d₁).trans (hf_rev.symm.trans (hz2_ne ▸ hz2))
    · exact ⟨⟨z, hz1_ne, hz2_ne⟩, eV.injective (Subtype.ext hz1), eF.injective hz2⟩
  let eSum := (Equiv.sumCongr (Equiv.refl N.Vertex) eF).trans (sumInlComplEquiv v₀ eV)
  have h_inl (u : N.Vertex) : (eSum (.inl u)).1 = .inl (eV u).1 := rfl
  have h_inr (g : N.Face) : (eSum (.inr g)).1 = .inr (eF g) := rfl
  refine isCoupledChoosable_five_of_erase hN (.inl v₀) eSum
    ?_ S (Finset.card_le_two.trans (by decide : 2 ≤ 4)) ?_
  · intro a b hadj
    rcases a with u | f <;> rcases b with w | g <;> simp only [h_inl, h_inr] at hadj
    · rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      have hz_ok : z ≠ d₁ ∧ z ≠ M.edgeRev d₁ :=
        ⟨fun h ↦ (eV u).2 (hz1 ▸ h ▸ rfl),
         fun h ↦ (eV w).2 (by rw [← hz2, h, M.edgeRev_apply_apply])⟩
      exact ⟨fun h ↦ hne (congrArg Subtype.val (congrArg eV h)),
        ⟨z, hz_ok⟩, eV.injective (Subtype.ext hz1), eV.injective (Subtype.ext hz2)⟩
    · exact hadj_ir u g hadj
    · rw [SimpleGraph.adj_comm]; exact hadj_ir w f hadj.symm
    · rw [coupledGraph_adj_inr_inr] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      have hz_ok : z ≠ d₁ ∧ z ≠ M.edgeRev d₁ :=
        ⟨fun h ↦ hne (by rw [← hz1, ← hz2, h]; exact hf_rev.symm),
         fun h ↦ hne (by rw [← hz1, ← hz2, h, M.edgeRev_apply_apply]; exact hf_rev)⟩
      exact ⟨fun h ↦ hne (congrArg eF h), ⟨z, hz_ok⟩, eF.injective hz1, eF.injective hz2⟩
  · intro y hy; rcases y with w | g
    · rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hy
      obtain ⟨_, z, hz1, hz2⟩ := hy; obtain rfl : z = d₁ := (hveq z).mp hz1; simp [S, hz2]
    · rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at hy
      obtain ⟨z, hz1, hz2⟩ := hy; obtain rfl : z = d₁ := (hveq z).mp hz1; simp [S, f₁, hz2]

private theorem monogon_edgeRev_facePerm_ne {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    (hE : 4 ≤ M.edgeCount) {d : M.D} (hfp_d : M.facePerm d = d) :
    M.facePerm (M.edgeRev d) ≠ M.edgeRev d := fun h ↦ by
  have hrot_d : M.rot d = M.edgeRev d :=
    (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans hfp_d)).symm
  have hrot_rev : M.rot (M.edgeRev d) = d :=
    (Equiv.Perm.inv_eq_iff_eq.mp ((facePerm_edgeRev M d).symm.trans h)).symm
  let H : Subgroup (Equiv.Perm M.D) :=
    { carrier := {τ | ∀ z, (z = d ∨ z = M.edgeRev d) ↔ (τ z = d ∨ τ z = M.edgeRev d)}
      one_mem' := fun _ ↦ Iff.rfl
      mul_mem' := fun h1 h2 z ↦ (h2 z).trans (h1 _)
      inv_mem' := fun h z ↦ ((h _).trans (by simp)).symm }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro ρ (rfl | rfl) z
    · exact ⟨fun hz ↦ hz.elim (fun h1 ↦ Or.inr (h1 ▸ hrot_d)) (fun h2 ↦ Or.inl (h2 ▸ hrot_rev)),
        fun hz ↦ hz.elim (fun h1 ↦ Or.inr (M.rot.injective (h1.trans hrot_rev.symm)))
          (fun h2 ↦ Or.inl (M.rot.injective (h2.trans hrot_d.symm)))⟩
    · exact ⟨fun hz ↦ hz.elim (fun h1 ↦ Or.inr (congrArg M.edgeRev h1))
          (fun h2 ↦ Or.inl (by rw [h2, M.edgeRev_apply_apply])),
        fun hz ↦ hz.elim (fun h1 ↦ Or.inr (M.edgeRev.injective
            (h1.trans (M.edgeRev_apply_apply d).symm)))
          (fun h2 ↦ Or.inl (M.edgeRev.injective h2))⟩
  have h2_lt : ({d, M.edgeRev d} : Finset M.D).card < (Finset.univ : Finset M.D).card := by
    have hle2 : ({d, M.edgeRev d} : Finset M.D).card ≤ 2 := Finset.card_le_two
    have h8 : 8 ≤ Fintype.card M.D := by have := M.two_mul_edgeCount; omega
    rw [Finset.card_univ]; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card h2_lt
  obtain ⟨g, hg⟩ := ((M.isConnected_iff.mp (M.isPlanar_iff.mp hM).1).2).exists_smul_eq d w
  have hg' : g.1 d = w := hg
  have hmem := (hle g.2 d).mp (Or.inl rfl)
  rw [hg'] at hmem
  exact hw (hmem.elim (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2]))

private theorem isCoupledChoosable_five_of_monogon {M N : RibbonGraph.{u}} (hM : M.IsPlanar)
    (hE : 4 ≤ M.edgeCount) {f : M.Face} (hdeg : M.faceDegree f = 1) {d : M.D}
    (hd : M.faceOf d = f) (hN_def : N = M.deleteEdge d) (hN : N.IsCoupledChoosable 5) :
    M.IsCoupledChoosable 5 := by
  classical
  subst hN_def
  let N := M.deleteEdge d; have hE2 : 2 ≤ M.edgeCount := by omega
  obtain ⟨hfp_d, hfeq, hface, hrot1, _⟩ := monogon_dart_spec hdeg hd
  obtain ⟨hV, hF⟩ := deleteEdge_counts_of_faceOf_ne hM hE2 hface
  let eV : N.Vertex ≃ M.Vertex := deleteEdgeVertexEquiv d hV
  have hface_N (x y : N.D) : N.faceOf x = N.faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
    rw [deleteEdge_faceOf_eq_iff_of_faceOf_ne hface]
    have hx : M.faceOf x.1 ≠ M.faceOf d := fun h ↦ x.2.1 ((hfeq x.1).mp (h.trans hd))
    have hy : M.faceOf y.1 ≠ M.faceOf d := fun h ↦ y.2.1 ((hfeq y.1).mp (h.trans hd))
    exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ (h1.resolve_left hx).trans (h2.resolve_left hy).symm,
      Or.inl⟩
  let eF : N.Face ≃ {g : M.Face // g ≠ f} := equivOfInjCard
    (Quotient.lift (fun x : N.D ↦ ⟨M.faceOf x.1, fun h ↦ x.2.1 ((hfeq x.1).mp h)⟩)
      fun _ _ hab ↦ Subtype.ext ((hface_N _ _).mp (Quotient.sound hab)))
    (fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := N.faceOf_surjective a; obtain ⟨y, rfl⟩ := N.faceOf_surjective b
      exact (hface_N x y).mpr (congrArg Subtype.val hab))
    (by
      have h1 := card_subtype_ne_add_one f
      rw [← M.faceCount_def, ← hF, N.faceCount_def] at h1
      exact (Nat.add_right_cancel h1).symm)
  have hloop : M.vertexOf (M.edgeRev d) = M.vertexOf d := by
    have h1 : M.edgeRev d = M.rot d :=
      Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans hfp_d)
    rw [h1, M.vertexOf_rot]
  have hp_rev_ok : M.facePerm (M.edgeRev d) ≠ d ∧ M.facePerm (M.edgeRev d) ≠ M.edgeRev d :=
    ⟨fun h ↦ hrot1 (Equiv.Perm.inv_eq_iff_eq.mp ((facePerm_edgeRev M d).symm.trans h)).symm,
     monogon_edgeRev_facePerm_ne hM hE hfp_d⟩
  let S : Finset (M.Vertex ⊕ M.Face) := {.inl (M.vertexOf d), .inr (M.faceOf (M.edgeRev d))}
  have hadj_ir : ∀ u g, M.coupledGraph.Adj (.inl (eV u)) (.inr (eF g).1) →
      N.coupledGraph.Adj (.inl u) (.inr g) := fun u g h ↦ by
    rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at h ⊢
    obtain ⟨z, hz1, hz2⟩ := h; have hz_ne1 : z ≠ d := fun h ↦ (eF g).2 (hz2 ▸ h ▸ hd)
    by_cases hz_ne2 : z = M.edgeRev d
    · refine ⟨⟨M.facePerm (M.edgeRev d), hp_rev_ok⟩, eV.injective ?_, eF.injective (Subtype.ext ?_)⟩
      · change M.vertexOf (M.facePerm (M.edgeRev d)) = eV u
        rw [facePerm_edgeRev, vertexOf_rot_inv, ← hloop, ← hz_ne2]; exact hz1
      · change M.faceOf (M.facePerm (M.edgeRev d)) = (eF g).1
        rw [M.faceOf_facePerm, ← hz_ne2]; exact hz2
    · exact ⟨⟨z, hz_ne1, hz_ne2⟩, eV.injective hz1, eF.injective (Subtype.ext hz2)⟩
  let eSum := (Equiv.sumCongr eV (Equiv.refl N.Face)).trans (sumInrComplEquiv f eF)
  have h_inl (u : N.Vertex) : (eSum (.inl u)).1 = .inl (eV u) := rfl
  have h_inr (g : N.Face) : (eSum (.inr g)).1 = .inr (eF g).1 := rfl
  refine isCoupledChoosable_five_of_erase hN (.inr f) eSum ?_ S
    (Finset.card_le_two.trans (by decide : 2 ≤ 4)) ?_
  · intro a b hadj
    rcases a with u | g₁ <;> rcases b with w | g₂ <;> simp only [h_inl, h_inr] at hadj
    · rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      have hz_ok : z ≠ d ∧ z ≠ M.edgeRev d :=
        ⟨fun h ↦ hne (hz1 ▸ hz2 ▸ h ▸ hloop.symm),
         fun h ↦ hne (by rw [← hz1, ← hz2, h, M.edgeRev_apply_apply]; exact hloop)⟩
      exact ⟨fun h ↦ hne (congrArg eV h), ⟨z, hz_ok⟩, eV.injective hz1, eV.injective hz2⟩
    · exact hadj_ir u g₂ hadj
    · rw [SimpleGraph.adj_comm]; exact hadj_ir w g₁ hadj.symm
    · rw [coupledGraph_adj_inr_inr] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      have hz_ok : z ≠ d ∧ z ≠ M.edgeRev d :=
        ⟨fun h ↦ (eF g₁).2 (hz1 ▸ h ▸ hd),
         fun h ↦ (eF g₂).2 (by rw [← hz2, h, M.edgeRev_apply_apply]; exact hd)⟩
      exact ⟨fun h ↦ hne (congrArg (fun x ↦ (eF x).1) h), ⟨z, hz_ok⟩,
        eF.injective (Subtype.ext hz1), eF.injective (Subtype.ext hz2)⟩
  · intro y hy; rcases y with u | g
    · rw [coupledGraph_adj_inr_inl, incidentVertexFace_iff] at hy
      obtain ⟨z, hz1, hz2⟩ := hy; obtain rfl : z = d := (hfeq z).mp hz2; simp [S, hz1]
    · rw [coupledGraph_adj_inr_inr] at hy
      obtain ⟨_, z, hz1, hz2⟩ := hy; obtain rfl : z = d := (hfeq z).mp hz1; simp [S, hz2]

private theorem isCoupledChoosable_five_of_inner_bigon {M N : RibbonGraph.{u}}
    {f₀ f : M.Face} (hM : M.IsOuterplaneAt f₀) (hE : 4 ≤ M.edgeCount) (hf0 : f ≠ f₀)
    (hdeg : M.faceDegree f = 2) {d₁ : M.D}
    (hd1 : M.faceOf d₁ = f) (hN_def : N = M.deleteEdge d₁) (hN : N.IsCoupledChoosable 5) :
    M.IsCoupledChoosable 5 := by
  classical
  subst hN_def
  let N := M.deleteEdge d₁; have hE2 : 2 ≤ M.edgeCount := by omega
  let d₂ := M.facePerm d₁
  have hd2_f : M.faceOf d₂ = f := (M.faceOf_facePerm d₁).trans hd1
  obtain ⟨hface_cov, hfp2, hd2_ne, _, _, hd1_rev_ne_f, hd2_rev_ne_f⟩ :=
    inner_bigon_dart_spec hM hf0 hdeg hd1
  have hface : M.faceOf d₁ ≠ M.faceOf (M.edgeRev d₁) := hd1.symm ▸ hd1_rev_ne_f.symm
  obtain ⟨hV, hF⟩ := deleteEdge_counts_of_faceOf_ne ((M.isOuterplaneAt_iff f₀).mp hM).1 hE2 hface
  let eV : N.Vertex ≃ M.Vertex := deleteEdgeVertexEquiv d₁ hV
  let f₁' := M.faceOf (M.edgeRev d₁); let f₂' := M.faceOf (M.edgeRev d₂)
  let mapFace (z : M.D) : {g : M.Face // g ≠ f} :=
    if h : M.faceOf z = f then ⟨f₁', hd1_rev_ne_f⟩ else ⟨M.faceOf z, h⟩
  have hmap_eq (x y : N.D) : N.faceOf x = N.faceOf y ↔ mapFace x.1 = mapFace y.1 := by
    rw [deleteEdge_faceOf_eq_iff_of_faceOf_ne hface]; dsimp only [mapFace]
    by_cases hx : M.faceOf x.1 = f <;> by_cases hy : M.faceOf y.1 = f
    · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)]
      simp [hx, hy, hd1]
    · have hy' : M.faceOf y.1 ≠ M.faceOf d₁ := fun h ↦ hy (h.trans hd1)
      rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy),
        Subtype.mk.injEq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (h1.symm.trans hx) hy)
          fun ⟨_, h2⟩ ↦ (h2.resolve_left hy').symm,
        fun h ↦ Or.inr ⟨Or.inl (hx.trans hd1.symm), Or.inr h.symm⟩⟩
    · have hx' : M.faceOf x.1 ≠ M.faceOf d₁ := fun h ↦ hx (h.trans hd1)
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy),
        Subtype.mk.injEq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (h1.trans hy) hx)
          fun ⟨h1, _⟩ ↦ h1.resolve_left hx',
        fun h ↦ Or.inr ⟨Or.inr h, Or.inl (hy.trans hd1.symm)⟩⟩
    · have hx' : M.faceOf x.1 ≠ M.faceOf d₁ := fun h ↦ hx (h.trans hd1)
      have hy' : M.faceOf y.1 ≠ M.faceOf d₁ := fun h ↦ hy (h.trans hd1)
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy),
        Subtype.mk.injEq]
      exact ⟨fun h ↦ h.elim id
          fun ⟨h1, h2⟩ ↦ (h1.resolve_left hx').trans (h2.resolve_left hy').symm,
        Or.inl⟩
  let eF : N.Face ≃ {g : M.Face // g ≠ f} := equivOfInjCard
    (Quotient.lift (fun x : N.D ↦ mapFace x.1) fun _ _ hab ↦ (hmap_eq _ _).mp (Quotient.sound hab))
    (fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := N.faceOf_surjective a; obtain ⟨y, rfl⟩ := N.faceOf_surjective b
      exact (hmap_eq x y).mpr hab)
    (by
      have h1 := card_subtype_ne_add_one f
      rw [← M.faceCount_def, ← hF, N.faceCount_def] at h1
      exact (Nat.add_right_cancel h1).symm)
  have heF_apply (x : N.D) : eF (N.faceOf x) = mapFace x.1 := rfl
  have hd2_ok : d₂ ≠ d₁ ∧ d₂ ≠ M.edgeRev d₁ := ⟨hd2_ne, fun h ↦ hd1_rev_ne_f (h ▸ hd2_f)⟩
  have hd2_rev_ok : M.edgeRev d₂ ≠ d₁ ∧ M.edgeRev d₂ ≠ M.edgeRev d₁ :=
    ⟨fun h ↦ hd2_rev_ne_f (h.symm ▸ hd1), fun h ↦ hd2_ne (M.edgeRev.injective h)⟩
  have hvd2_eq : M.vertexOf d₂ = M.vertexOf (M.edgeRev d₁) := by
    change M.vertexOf (M.facePerm d₁) = M.vertexOf (M.edgeRev d₁)
    rw [← rot_inv_edgeRev, vertexOf_rot_inv]
  have hvd2_rev_eq : M.vertexOf (M.edgeRev d₂) = M.vertexOf d₁ := by
    rw [← hfp2]
    change M.vertexOf (M.edgeRev d₂) = M.vertexOf (M.facePerm d₂)
    rw [← rot_inv_edgeRev, vertexOf_rot_inv]
  let S : Finset (M.Vertex ⊕ M.Face) :=
    {.inl (M.vertexOf d₁), .inl (M.vertexOf d₂), .inr f₁', .inr f₂'}
  have hS_card : S.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans (by simp)
  have hadj_ir : ∀ u g, M.coupledGraph.Adj (.inl (eV u)) (.inr (eF g).1) →
      N.coupledGraph.Adj (.inl u) (.inr g) := fun u g h ↦ by
    rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at h ⊢
    obtain ⟨z, hz1, hz2⟩ := h; have hz_ne1 : z ≠ d₁ := fun h ↦ (eF g).2 (hz2 ▸ h ▸ hd1)
    by_cases hz_ne2 : z = M.edgeRev d₁
    · let d₂' : N.D := ⟨d₂, hd2_ok⟩
      refine ⟨d₂', eV.injective (hvd2_eq.trans (hz_ne2 ▸ hz1)), eF.injective ?_⟩
      change eF (N.faceOf d₂') = eF g
      rw [heF_apply]; apply Subtype.ext; dsimp only [mapFace]
      rw [dite_eq_left_of_eq_true (eq_true hd2_f)]
      change f₁' = (eF g).1; rw [← hz2, hz_ne2]
    · let z' : N.D := ⟨z, hz_ne1, hz_ne2⟩
      refine ⟨z', eV.injective hz1, eF.injective ?_⟩
      change eF (N.faceOf z') = eF g
      rw [heF_apply]; apply Subtype.ext; dsimp only [mapFace]
      rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ (eF g).2 (hz2 ▸ h)))]; exact hz2
  let eSum := (Equiv.sumCongr eV (Equiv.refl N.Face)).trans (sumInrComplEquiv f eF)
  have h_inl (u : N.Vertex) : (eSum (.inl u)).1 = .inl (eV u) := rfl
  have h_inr (g : N.Face) : (eSum (.inr g)).1 = .inr (eF g).1 := rfl
  refine isCoupledChoosable_five_of_erase hN (.inr f) eSum ?_ S hS_card ?_
  · intro a b hadj
    rcases a with u | g₁ <;> rcases b with w | g₂ <;> simp only [h_inl, h_inr] at hadj
    · rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      by_cases hz_d1 : z = d₁
      · let d₂r' : (M.deleteEdge d₁).D := ⟨M.edgeRev d₂, hd2_rev_ok⟩
        refine ⟨fun h ↦ hne (congrArg eV h), d₂r',
          eV.injective (hvd2_rev_eq.trans (hz_d1 ▸ hz1)), eV.injective ?_⟩
        change M.vertexOf ((M.deleteEdge d₁).edgeRev d₂r').1 = eV w
        rw [M.deleteEdge_edgeRev_apply d₁ d₂r', M.edgeRev_apply_apply]
        exact hvd2_eq.trans (hz_d1 ▸ hz2)
      · by_cases hz_rev : z = M.edgeRev d₁
        · let d₂' : (M.deleteEdge d₁).D := ⟨d₂, hd2_ok⟩
          refine ⟨fun h ↦ hne (congrArg eV h), d₂',
            eV.injective (hvd2_eq.trans (hz_rev ▸ hz1)), eV.injective ?_⟩
          change M.vertexOf ((M.deleteEdge d₁).edgeRev d₂').1 = eV w
          rw [M.deleteEdge_edgeRev_apply d₁ d₂']
          exact hvd2_rev_eq.trans (by rw [← hz2, hz_rev, M.edgeRev_apply_apply])
        · exact ⟨fun h ↦ hne (congrArg eV h), ⟨z, hz_d1, hz_rev⟩,
            eV.injective hz1, eV.injective hz2⟩
    · exact hadj_ir u g₂ hadj
    · rw [SimpleGraph.adj_comm]; exact hadj_ir w g₁ hadj.symm
    · rw [coupledGraph_adj_inr_inr] at hadj ⊢
      obtain ⟨hne, z, hz1, hz2⟩ := hadj
      have hz_ok : z ≠ d₁ ∧ z ≠ M.edgeRev d₁ :=
        ⟨fun h ↦ (eF g₁).2 (hz1 ▸ h ▸ hd1),
         fun h ↦ (eF g₂).2 (by rw [← hz2, h, M.edgeRev_apply_apply]; exact hd1)⟩
      let z' : (M.deleteEdge d₁).D := ⟨z, hz_ok⟩
      refine ⟨fun h ↦ hne (congrArg (fun x ↦ (eF x).1) h), z',
        eF.injective ?_, eF.injective ?_⟩
      · change eF (N.faceOf z') = eF g₁
        rw [heF_apply]; apply Subtype.ext; dsimp only [mapFace]
        rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ (eF g₁).2 (hz1 ▸ h)))]; exact hz1
      · change eF (N.faceOf (N.edgeRev z')) = eF g₂
        rw [heF_apply]; apply Subtype.ext
        change (mapFace ((M.deleteEdge d₁).edgeRev z').1).1 = (eF g₂).1
        rw [M.deleteEdge_edgeRev_apply d₁ z']; dsimp only [mapFace]
        rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ (eF g₂).2 (hz2 ▸ h)))]; exact hz2
  · intro y hy; rcases y with u | g
    · rw [coupledGraph_adj_inr_inl, incidentVertexFace_iff] at hy
      obtain ⟨z, hz1, hz2⟩ := hy
      rcases hface_cov z hz2 with rfl | rfl
      · simp [S, hz1]
      · have hz1' : M.vertexOf d₂ = u := hz1
        simp [S, hz1']
    · rw [coupledGraph_adj_inr_inr] at hy
      obtain ⟨_, z, hz1, hz2⟩ := hy
      rcases hface_cov z hz1 with rfl | rfl
      · simp [S, f₁', f₂', hz2]
      · have hz2' : M.faceOf (M.edgeRev d₂) = g := hz2
        simp [S, f₁', f₂', hz2']

private theorem isCoupledChoosable_five_aux :
    ∀ n : ℕ, ∀ (M : RibbonGraph.{u}) (f₀ : M.Face),
      M.edgeCount = n → M.IsOuterplaneAt f₀ → M.IsCoupledChoosable 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M f₀ hE_eq hM; classical
    have hMpl := ((M.isOuterplaneAt_iff f₀).mp hM).1
    by_cases hE3 : M.edgeCount ≤ 3
    · have hχ := (M.isPlanar_iff_eulerChar_eq_two.mp hMpl).2; rw [M.eulerChar_def] at hχ
      exact isCoupledChoosable_of_card_le (by omega)
    · have hE4 : 4 ≤ M.edgeCount := by omega
      by_cases hsi : M.IsSimple
      · obtain ⟨z₀⟩ := (M.isConnected_iff.mp (M.isPlanar_iff.mp hMpl).1).1
        have : Nonempty M.Vertex := ⟨M.vertexOf z₀⟩
        obtain ⟨v, hv⟩ := hM.isOuterplane.isOuterplanar_toSimpleGraph.exists_degree_le_two
        rw [hsi.degree_toSimpleGraph] at hv; have hv1 := M.one_le_vertexDegree v
        obtain ⟨d₁, hd₁⟩ := M.vertexOf_surjective v
        by_cases hdeg1 : M.vertexDegree v = 1
        · have hrot1 : M.rot d₁ = d₁ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp
            ((M.vertexDegree_vertexOf_eq_minimalPeriod d₁).symm.trans (hd₁ ▸ hdeg1))
          obtain ⟨f₀', hN, _⟩ := hM.isOuterplaneAt_deleteEdge_of_rot_eq (by omega) hrot1
          have := M.edgeCount_deleteEdge_add_one d₁
          exact isCoupledChoosable_five_of_rot_eq hMpl hE4 hrot1 rfl
            (ih (M.deleteEdge d₁).edgeCount (by omega) (M.deleteEdge d₁) f₀' rfl hN)
        · have hdeg2 : M.vertexDegree (M.vertexOf d₁) = 2 := by rw [hd₁]; omega
          have hne : M.edgeRev d₁ ≠ M.rot d₁ :=
            fun h ↦ (M.isSimple_iff.mp hsi).1 d₁ (h ▸ (M.vertexOf_rot d₁).symm)
          obtain ⟨f₀', hM'⟩ := hM.isOuterplaneAt_suppressDegreeTwo d₁ hdeg2 hne
          have := M.suppressDegreeTwo_edgeCount d₁ hdeg2 hne
          have hM'5 := ih (M.suppressDegreeTwo d₁ hdeg2 hne).edgeCount (by omega)
            (M.suppressDegreeTwo d₁ hdeg2 hne) f₀' rfl hM'
          let d' : (M.suppressDegreeTwo d₁ hdeg2 hne).D := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
          have hsub := (M.suppressDegreeTwo d₁ hdeg2 hne).isCoupledChoosable_subdivideEdge hM'5 d'
          rw [show max 5 5 = 5 from by decide] at hsub
          exact ((M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg2 hne).isCoupledChoosable_iff 5).mpr
            hsub
      · by_cases hmon : ∃ f : M.Face, M.faceDegree f = 1
        · obtain ⟨f, hdeg⟩ := hmon; obtain ⟨d, hd⟩ := M.faceOf_surjective f
          obtain ⟨_, _, hface, hrot1, hrot2⟩ := monogon_dart_spec hdeg hd
          obtain ⟨f₀', hN, _⟩ :=
            hM.isOuterplaneAt_deleteEdge_of_faceOf_ne (by omega) hface hrot1 hrot2
          have := M.edgeCount_deleteEdge_add_one d
          exact isCoupledChoosable_five_of_monogon hMpl hE4 hdeg hd rfl
            (ih (M.deleteEdge d).edgeCount (by omega) (M.deleteEdge d) f₀' rfl hN)
        · push Not at hmon
          have hno1 : ∀ g : M.Face, 2 ≤ M.faceDegree g := fun g ↦ by
            have := M.one_le_faceDegree g; have := hmon g; omega
          rcases hM.exists_inner_bigon_or_monogon_of_not_isSimple hsi with ⟨f, h1⟩ | ⟨f, hf0, h2⟩
          · exact absurd h1 (by have := hno1 f; omega)
          · obtain ⟨d₁, hd₁⟩ := M.faceOf_surjective f
            obtain ⟨_, _, _, hrot1, hrot2, hd1_rev, _⟩ :=
              inner_bigon_dart_spec hM hf0 h2 hd₁
            have hface : M.faceOf d₁ ≠ M.faceOf (M.edgeRev d₁) := hd₁.symm ▸ hd1_rev.symm
            obtain ⟨f₀', hN, _⟩ :=
              hM.isOuterplaneAt_deleteEdge_of_faceOf_ne (by omega) hface hrot1 hrot2
            have := M.edgeCount_deleteEdge_add_one d₁
            exact isCoupledChoosable_five_of_inner_bigon hM hE4 hf0 h2 hd₁ rfl
              (ih (M.deleteEdge d₁).edgeCount (by omega) (M.deleteEdge d₁) f₀' rfl hN)

/-- **Wang–Lih outerplane `5`-coupled-choosability**: every ribbon graph outerplane at a face `f₀`
is coupled `5`-choosable. -/
theorem IsOuterplaneAt.isCoupledChoosable_five {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) : M.IsCoupledChoosable 5 :=
  isCoupledChoosable_five_aux M.edgeCount M f₀ rfl hM

/-- **Wang–Lih outerplane `5`-coupled-choosability**: every outerplane ribbon graph `M` is coupled
`5`-choosable. -/
theorem IsOuterplane.isCoupledChoosable_five {M : RibbonGraph.{u}}
    (hM : M.IsOuterplane) : M.IsCoupledChoosable 5 :=
  let ⟨_, hf₀⟩ := M.isOuterplane_iff_exists_isOuterplaneAt.mp hM
  hf₀.isCoupledChoosable_five

/-- Every outerplane ribbon graph has list coupled chromatic number at most `5`. -/
theorem IsOuterplane.coupledChromaticNumber_le_five {M : RibbonGraph.{u}}
    (hM : M.IsOuterplane) : M.coupledChromaticNumber ≤ 5 :=
  M.coupledChromaticNumber_le_iff.mpr hM.isCoupledChoosable_five

/-- Every connected edge-restriction of an outerplane ribbon graph is coupled `5`-choosable. -/
theorem IsOuterplane.isCoupledChoosable_restrictEdges_five {M : RibbonGraph.{u}}
    (hM : M.IsOuterplane) (P : M.Edge → Prop) [DecidablePred P]
    (hconn : (M.restrictEdges P).IsConnected) : (M.restrictEdges P).IsCoupledChoosable 5 :=
  (hM.isOuterplane_restrictEdges P hconn).isCoupledChoosable_five

end OuterplaneFiveChoosable

/-! ### Part 2: Non-Vacuity Witnesses on `planarBouquet` and `planarSquareCycle` -/

section Witnesses

/-- `planarBouquet` is coupled `5`-choosable (consistent with `coupledChromaticNumber = 3`). -/
theorem isCoupledChoosable_planarBouquet_five : planarBouquet.IsCoupledChoosable 5 :=
  isOuterplane_planarBouquet.isCoupledChoosable_five

/-- `planarSquareCycle` is simple. -/
theorem isSimple_planarSquareCycle : planarSquareCycle.IsSimple := by
  rw [planarSquareCycle.isSimple_iff]; exact ⟨by decide, by decide⟩

/-- `planarSquareCycle` is outerplane at `planarSquareCycle.faceOf 0`. -/
theorem isOuterplaneAt_planarSquareCycle :
    planarSquareCycle.IsOuterplaneAt (planarSquareCycle.faceOf (0 : Fin 8)) := by
  have hrot_orb : ∀ v : Fin 8, ∃ k : Fin 2,
      (planarSquareCycle.rot ^ k.val) v = ⟨2 * (v.val / 2), by omega⟩ := fun v ↦ by
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  have hfp_orb : ∀ d : Fin 8, ∃ k : Fin 4,
      (planarSquareCycle.facePerm ^ k.val) d = ⟨d.val % 2, by omega⟩ :=
    fun d ↦ by
      fin_cases d <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hconn : planarSquareCycle.IsConnected := by
    rw [planarSquareCycle.isConnected_iff]
    let d₀ : planarSquareCycle.D := (0 : Fin 8)
    refine ⟨⟨d₀⟩, ?_⟩
    let r : planarSquareCycle.monodromyGroup :=
      ⟨planarSquareCycle.rot, planarSquareCycle.rot_mem_monodromyGroup⟩
    let e : planarSquareCycle.monodromyGroup :=
      ⟨planarSquareCycle.edgeRev, planarSquareCycle.edgeRev_mem_monodromyGroup⟩
    have reach : ∀ d : Fin 8, ∃ g : planarSquareCycle.monodromyGroup,
        g • d₀ = d := fun d ↦ by
      fin_cases d; exacts [⟨1, rfl⟩, ⟨r, rfl⟩, ⟨r * e, rfl⟩, ⟨e, rfl⟩,
        ⟨r * e * r * e, rfl⟩, ⟨e * r * e, rfl⟩, ⟨e * r, rfl⟩, ⟨r * e * r, rfl⟩]
    exact MulAction.IsPretransitive.mk fun x y ↦
      let ⟨gx, hgx⟩ := reach x; let ⟨gy, hgy⟩ := reach y
      ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩
  have hpl : planarSquareCycle.IsPlanar := by
    rw [planarSquareCycle.isPlanar_iff_eulerChar_eq_two]; refine ⟨hconn, ?_⟩
    let fV : Fin 8 → Fin 4 := fun d ↦ ⟨d.val / 2, by omega⟩
    let eV : planarSquareCycle.Vertex ≃ Fin 4 :=
      { toFun := Quotient.lift fV fun _ _ hab ↦ hab.apply_eq_of_apply_eq
          (by decide : ∀ x : Fin 8, fV (planarSquareCycle.rot x) = fV x)
        invFun i := planarSquareCycle.vertexOf (⟨2 * i.val, by omega⟩ : Fin 8)
        left_inv v := by
          induction v using Quotient.inductionOn with
          | h d =>
            obtain ⟨k, hk⟩ := hrot_orb d
            change planarSquareCycle.vertexOf ⟨2 * (d.val / 2), by omega⟩ =
              planarSquareCycle.vertexOf d
            exact (planarSquareCycle.vertexOf_eq_vertexOf_iff.mpr
              ⟨(k.val : ℤ), (zpow_natCast planarSquareCycle.rot k.val).symm ▸ hk⟩).symm
        right_inv i := by fin_cases i <;> rfl }
    have hV : planarSquareCycle.vertexCount = 4 := by
      rw [planarSquareCycle.vertexCount_def, Fintype.card_congr eV, Fintype.card_fin]
    have hE : planarSquareCycle.edgeCount = 4 := by
      have := planarSquareCycle.two_mul_edgeCount
      have : Fintype.card planarSquareCycle.D = 8 := Fintype.card_fin 8; omega
    let fF : Fin 8 → Fin 2 := fun d ↦ ⟨d.val % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩
    let eF : planarSquareCycle.Face ≃ Fin 2 :=
      { toFun := Quotient.lift fF fun _ _ hab ↦ hab.apply_eq_of_apply_eq
          (by decide : ∀ x : Fin 8, fF (planarSquareCycle.facePerm x) = fF x)
        invFun i := planarSquareCycle.faceOf (⟨i.val, by omega⟩ : Fin 8)
        left_inv w := by
          induction w using Quotient.inductionOn with
          | h d =>
            obtain ⟨k, hk⟩ := hfp_orb d
            change planarSquareCycle.faceOf ⟨d.val % 2, by omega⟩ =
              planarSquareCycle.faceOf d
            exact (planarSquareCycle.faceOf_eq_faceOf_iff.mpr
              ⟨(k.val : ℤ), (zpow_natCast planarSquareCycle.facePerm k.val).symm ▸ hk⟩).symm
        right_inv i := by fin_cases i <;> rfl }
    have hF : planarSquareCycle.faceCount = 2 := by
      rw [planarSquareCycle.faceCount_def, Fintype.card_congr eF, Fintype.card_fin]
    rw [planarSquareCycle.eulerChar_def, hV, hE, hF]; decide
  refine (planarSquareCycle.isOuterplaneAt_iff _).mpr ⟨hpl, fun v ↦ ?_⟩
  obtain ⟨d, rfl⟩ := planarSquareCycle.vertexOf_surjective v
  obtain ⟨k, hk⟩ := hrot_orb d
  have hface_ev : ∀ i : Fin 4, planarSquareCycle.faceOf (⟨2 * i.val, by omega⟩ : Fin 8) =
      planarSquareCycle.faceOf (0 : Fin 8) := fun i ↦ by
    obtain ⟨m, hm⟩ := hfp_orb ⟨2 * i.val, by omega⟩
    have hm' : (planarSquareCycle.facePerm ^ m.val) (⟨2 * i.val, by omega⟩ : Fin 8) =
        (0 : Fin 8) :=
      hm.trans (Fin.ext (by dsimp only; omega))
    exact planarSquareCycle.faceOf_eq_faceOf_iff.mpr
      ⟨(m.val : ℤ), (zpow_natCast planarSquareCycle.facePerm m.val).symm ▸ hm'⟩
  let i : Fin 4 := ⟨(d : Fin 8).val / 2, by omega⟩
  exact planarSquareCycle.incidentVertexFace_iff.mpr
    ⟨(⟨2 * i.val, by omega⟩ : Fin 8),
      (planarSquareCycle.vertexOf_eq_vertexOf_iff.mpr
        ⟨(k.val : ℤ), (zpow_natCast planarSquareCycle.rot k.val).symm ▸ hk⟩).symm, hface_ev i⟩

/-- `planarSquareCycle` is outerplane. -/
theorem isOuterplane_planarSquareCycle : planarSquareCycle.IsOuterplane :=
  isOuterplaneAt_planarSquareCycle.isOuterplane

/-- `planarSquareCycle` is coupled `5`-choosable. -/
theorem isCoupledChoosable_planarSquareCycle_five : planarSquareCycle.IsCoupledChoosable 5 :=
  isOuterplane_planarSquareCycle.isCoupledChoosable_five

/-- The list coupled chromatic number of `planarSquareCycle` is at most `5`. -/
theorem coupledChromaticNumber_planarSquareCycle_le_five :
    planarSquareCycle.coupledChromaticNumber ≤ 5 :=
  isOuterplane_planarSquareCycle.coupledChromaticNumber_le_five

/-- Deleting edge `{0, 3}` from `planarSquareCycle` yields a connected outerplane path that is
coupled `5`-choosable. -/
theorem isCoupledChoosable_restrictEdges_planarSquareCycle_five :
    (planarSquareCycle.restrictEdges (· ≠ planarSquareCycle.edgeOf (0 : Fin 8))).IsCoupledChoosable
      5 := by
  let P : planarSquareCycle.Edge → Prop := (· ≠ planarSquareCycle.edgeOf (0 : Fin 8))
  let M₁ := planarSquareCycle.restrictEdges P
  have hconn : M₁.IsConnected := by
    rw [M₁.isConnected_iff]
    let d₁ : M₁.D := ⟨(1 : Fin 8), by decide⟩
    refine ⟨⟨d₁⟩, ?_⟩
    let r : M₁.monodromyGroup := ⟨M₁.rot, M₁.rot_mem_monodromyGroup⟩
    let e : M₁.monodromyGroup := ⟨M₁.edgeRev, M₁.edgeRev_mem_monodromyGroup⟩
    have hne0 (y : Fin 8) :
        P (planarSquareCycle.edgeOf y) ↔ y ≠ 0 ∧ y ≠ 3 :=
      planarSquareCycle.edgeOf_eq_edgeOf_iff.not.trans not_or
    let d6 : M₁.D := ⟨(6 : Fin 8), (hne0 6).mpr (by decide)⟩
    let d7 : M₁.D := ⟨(7 : Fin 8), (hne0 7).mpr (by decide)⟩
    let d4 : M₁.D := ⟨(4 : Fin 8), (hne0 4).mpr (by decide)⟩
    let d5 : M₁.D := ⟨(5 : Fin 8), (hne0 5).mpr (by decide)⟩
    let d2 : M₁.D := ⟨(2 : Fin 8), (hne0 2).mpr (by decide)⟩
    have hrot_ret (x y : M₁.D) (hab : planarSquareCycle.rot x.1 = y.1) : r • x = y := by
      apply Subtype.ext
      let p : planarSquareCycle.D → Prop := fun z ↦ P (planarSquareCycle.edgeOf z)
      let x' : {z : planarSquareCycle.D // p z} := ⟨x.1, x.2⟩
      change (planarSquareCycle.rot.firstReturn p x').1 = y.1
      rw [Equiv.Perm.coe_firstReturn_apply,
        Equiv.Perm.firstReturnTime_eq_one_of_apply planarSquareCycle.rot p (hab ▸ y.2), pow_one]
      exact hab
    have h_e1 : e • d₁ = d6 := rfl
    have h_r6 : r • d6 = d7 := hrot_ret d6 d7 rfl
    have h_e7 : e • d7 = d4 := rfl
    have h_r4 : r • d4 = d5 := hrot_ret d4 d5 rfl
    have h_e5 : e • d5 = d2 := rfl
    have hd_all : ∀ x : Fin 8, (hx : P (planarSquareCycle.edgeOf x)) →
        ∃ g : M₁.monodromyGroup, g • d₁ = ⟨x, hx⟩ := fun x hx ↦ by
      fin_cases x
      · exact absurd hx (by decide)
      · exact ⟨1, rfl⟩
      · exact ⟨e * r * e * r * e, by simp only [mul_smul, h_e1, h_r6, h_e7, h_r4, h_e5]; rfl⟩
      · exact absurd hx (by decide)
      · exact ⟨e * r * e, by simp only [mul_smul, h_e1, h_r6, h_e7]; rfl⟩
      · exact ⟨r * e * r * e, by simp only [mul_smul, h_e1, h_r6, h_e7, h_r4]; rfl⟩
      · exact ⟨e, h_e1⟩
      · exact ⟨r * e, by simp only [mul_smul, h_e1, h_r6]; rfl⟩
    exact MulAction.IsPretransitive.mk fun x y ↦
      let ⟨gx, hgx⟩ := hd_all x.1 x.2; let ⟨gy, hgy⟩ := hd_all y.1 y.2
      have hx_eq : (⟨x.1, x.2⟩ : M₁.D) = x := rfl
      have hy_eq : (⟨y.1, y.2⟩ : M₁.D) = y := rfl
      ⟨gy * gx⁻¹, by rw [mul_smul, ← hx_eq, ← hgx, inv_smul_smul, hgy, hy_eq]⟩
  exact isOuterplane_planarSquareCycle.isCoupledChoosable_restrictEdges_five P hconn

end Witnesses

end PaperLib.RibbonGraph
