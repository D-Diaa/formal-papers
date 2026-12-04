module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Outerplane
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.EdgeSubdivision

/-!
# Outerplane Submaps, Degree-2 Suppression, and Connected Edge-Restrictions

This module develops structural reductions for outerplane finite ribbon graphs that preserve
simplicity, planarity, and outerplanarity:

1. **Simplicity under edge restriction** (`IsSimple.restrictEdges`).
2. **Degree-`2` non-loop vertex suppression** (`suppressDegreeTwo`,
   `suppressDegreeTwo_rot_apply`, `suppressDegreeTwo_edgeRev_left`,
   `suppressDegreeTwo_edgeRev_right`, `suppressDegreeTwo_edgeRev_of_ne`,
   `subdivideEdgeSuppressDegreeTwoIso`, `subdivideEdgeSuppressDegreeTwoIso_symm_dart_inl`,
   `subdivideEdgeSuppressDegreeTwoIso_symm_dart_inr_false`,
   `subdivideEdgeSuppressDegreeTwoIso_symm_dart_inr_true`,
   `isSubdivisionStep_suppressDegreeTwo`, `suppressDegreeTwo_edgeCount`,
   `isPlanar_suppressDegreeTwo_iff`, `IsOuterplaneAt.isOuterplaneAt_suppressDegreeTwo`).
3. **Connected edge-restrictions of outerplane maps**
   (`IsOuterplaneAt.isOuterplane_restrictEdges`, `IsOuterplane.isOuterplane_restrictEdges`).
-/

public section

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### Private Algebraic and Connected-Component Helpers -/

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private theorem rot_inv_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.rot⁻¹ (M.edgeRev d) = M.facePerm d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]

private theorem rot_facePerm (M : RibbonGraph.{u}) (d : M.D) :
    M.rot (M.facePerm d) = M.edgeRev d := by
  rw [← rot_inv_edgeRev, perm_apply_inv]

private theorem facePerm_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
  rw [← rot_inv_edgeRev, M.edgeRev_apply_apply]

private theorem vertexOf_rot_inv (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexOf (M.rot⁻¹ d) = M.vertexOf d := by
  have h := M.vertexOf_rot (M.rot⁻¹ d); rw [perm_apply_inv] at h; exact h.symm

private theorem exists_univ_pair_of_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) (a : α) :
    ∃ b, b ≠ a ∧ ({a, b} : Finset α) = Finset.univ := by
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
  exact ⟨b, hb, Finset.eq_univ_of_card _ (by rw [Finset.card_pair hb.symm, hcard])⟩

private theorem subtypePerm_zpow_val {α : Type*} (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (x : {a : α // P a}) (m : ℤ) :
    ((σ.subtypePerm hP ^ m) x).1 = (σ ^ m) x.1 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1]
    simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact congrArg σ ih
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1)]
    simp only [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact congrArg (⇑σ⁻¹) ih

private theorem sameCycle_subtypePerm {α : Type*} (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) {x y : {a : α // P a}} :
    (σ.subtypePerm hP).SameCycle x y ↔ σ.SameCycle x.1 y.1 :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (subtypePerm_zpow_val σ _ x k).symm.trans (congrArg Subtype.val hk)⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((subtypePerm_zpow_val σ _ x k).trans hk)⟩⟩

private theorem vertexOf_deleteEdge_eq_iff (M : RibbonGraph.{u}) (d : M.D)
    (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).vertexOf x = (M.deleteEdge d).vertexOf y ↔
      M.vertexOf x.1 = M.vertexOf y.1 :=
  ((M.deleteEdge d).vertexOf_eq_vertexOf_iff.trans
    (sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y)).trans M.vertexOf_eq_vertexOf_iff.symm

private noncomputable def compRG (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    RibbonGraph.{u} :=
  N.restrict (fun d ↦ N.componentOf d = c)
    (fun d ↦ by rw [N.componentOf_rot]) (fun d ↦ by rw [N.componentOf_edgeRev])

private theorem compRG_facePerm_eq (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    (compRG N c).facePerm = N.facePerm.subtypePerm (p := fun d ↦ N.componentOf d = c)
      (fun d ↦ by rw [N.componentOf_facePerm]) :=
  Equiv.ext fun d ↦ Subtype.ext (N.restrict_facePerm_apply _ _ _ d)

private theorem isConnected_compRG (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    (compRG N c).IsConnected := by
  rw [(compRG N c).isConnected_iff]
  obtain ⟨d₀, hd₀⟩ := N.componentOf_surjective c
  refine ⟨⟨⟨d₀, hd₀⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := N.componentOf_eq_componentOf_iff.mp (y.2.trans x.2.symm)
  have hreach : ∀ τ ∈ Subgroup.closure ({N.rot, N.edgeRev} : Set (Equiv.Perm N.D)),
      ∀ (a : (compRG N c).D) (ha : N.componentOf (τ a.1) = c),
      ∃ h : (compRG N c).monodromyGroup, (h : Equiv.Perm _) a = ⟨τ a.1, ha⟩ := by
    intro τ hτ
    refine Subgroup.closure_induction ?_ (fun _ _ ↦ ⟨1, Subtype.ext rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ a ha ↦ ?_) (fun ρ _ ih a ha ↦ ?_) hτ
    · rintro ρ (rfl | rfl) a _
      · exact ⟨⟨(compRG N c).rot, (compRG N c).rot_mem_monodromyGroup⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(compRG N c).edgeRev, (compRG N c).edgeRev_mem_monodromyGroup⟩, Subtype.ext rfl⟩
    · have ha₂ : N.componentOf (ρ₂ a.1) = c :=
        (N.componentOf_eq_componentOf_iff.mpr ⟨⟨ρ₂, by rwa [N.monodromyGroup_def]⟩, rfl⟩).trans
          a.2
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂; obtain ⟨h₁, hh₁⟩ := ih₁ ⟨ρ₂ a.1, ha₂⟩ ha
      exact ⟨h₁ * h₂, by
        change (h₁ : Equiv.Perm _) ((h₂ : Equiv.Perm _) a) = _; rw [hh₂, hh₁]; rfl⟩
    · obtain ⟨h, hh⟩ := ih ⟨ρ⁻¹ a.1, ha⟩ (by simp [a.2])
      let p : Equiv.Perm (compRG N c).D := h
      exact ⟨h⁻¹, (congrArg (⇑p⁻¹) (hh.trans (Subtype.ext (by simp))).symm).trans
        (p.symm_apply_apply _)⟩
  obtain ⟨h, hh⟩ :=
    hreach g.1 (by rw [← N.monodromyGroup_def]; exact g.2) x (by rw [hg]; exact y.2)
  exact ⟨h, hh.trans (Subtype.ext hg)⟩

private theorem orbitCount_eq_sum_fiber {α ι : Type*} [Finite α] [Fintype ι]
    (σ : Equiv.Perm α) (p : α → ι) (hp : ∀ x, p (σ x) = p x) :
    orbitCount σ =
      ∑ i : ι, orbitCount (σ.subtypePerm (p := fun x ↦ p x = i) fun x ↦ by rw [hp x]) := by
  classical
  let τ (i : ι) := σ.subtypePerm (p := fun a ↦ p a = i) fun a ↦ by rw [hp a]
  let _ (i : ι) : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (τ i))) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let φ : (Σ i : ι, Quotient (Equiv.Perm.SameCycle.setoid (τ i))) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    fun ⟨_, q⟩ ↦ Quotient.map Subtype.val (fun _ _ h ↦ (sameCycle_subtypePerm σ _).mp h) q
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h ↦ ?_, fun q ↦
      let ⟨x, hx⟩ := Quotient.exists_rep q; ⟨⟨p x, Quotient.mk _ ⟨x, rfl⟩⟩, hx ▸ rfl⟩⟩
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    have hxy : σ.SameCycle x.1 y.1 := Quotient.exact h
    obtain rfl : i₁ = i₂ := x.2.symm.trans ((hxy.apply_eq_of_apply_eq hp).trans y.2)
    exact congrArg (Sigma.mk i₁) (Quotient.sound ((sameCycle_subtypePerm σ _).mpr hxy))
  have hcard := Fintype.card_congr (Equiv.ofBijective φ hbij)
  rw [Fintype.card_sigma] at hcard; simp only [orbitCount_def, Nat.card_eq_fintype_card]
  exact hcard.symm

private theorem isPlanar_compRG_bridge {N : RibbonGraph.{u}} (hN : N.IsPlanar)
    {d : N.D} (hE : 2 ≤ N.edgeCount) (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d)
    (c : (N.deleteEdge d).ConnectedComponent) : (compRG (N.deleteEdge d) c).IsPlanar := by
  let N₁ := N.deleteEdge d
  have hχ4 := hN.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hcc2 := hN.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hV : N₁.vertexCount = ∑ c' : N₁.ConnectedComponent, (compRG N₁ c').vertexCount := by
    simp_rw [vertexCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber N₁.rot N₁.componentOf N₁.componentOf_rot
  have hE' : N₁.edgeCount = ∑ c' : N₁.ConnectedComponent, (compRG N₁ c').edgeCount := by
    simp_rw [edgeCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber N₁.edgeRev N₁.componentOf N₁.componentOf_edgeRev
  have hF : N₁.faceCount = ∑ c' : N₁.ConnectedComponent, (compRG N₁ c').faceCount := by
    simp_rw [faceCount_eq_orbitCount, compRG_facePerm_eq]
    exact orbitCount_eq_sum_fiber N₁.facePerm N₁.componentOf N₁.componentOf_facePerm
  have hsum : N₁.eulerChar = ∑ c' : N₁.ConnectedComponent, (compRG N₁ c').eulerChar := by
    simp_rw [eulerChar_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum]
    rw [← hV, ← hE', ← hF]
  have hle (c' : N₁.ConnectedComponent) : (compRG N₁ c').eulerChar ≤ 2 :=
    (isConnected_compRG N₁ c').eulerChar_le_two
  obtain ⟨c', hc', hpair⟩ :=
    exists_univ_pair_of_card_two (by rw [← N₁.componentCount_def, hcc2]) c
  have h4 : (4 : ℤ) = (compRG N₁ c).eulerChar + (compRG N₁ c').eulerChar := by
    rw [← hχ4]; change N₁.eulerChar = _; rw [hsum, ← hpair, Finset.sum_pair hc'.symm]
  have hc_le := hle c; have hc'_le := hle c'
  exact (compRG N₁ c).isPlanar_iff_eulerChar_eq_two.mpr ⟨isConnected_compRG N₁ c, by omega⟩

private theorem vertexOf_compRG_eq_iff (N : RibbonGraph.{u}) (c : N.ConnectedComponent)
    (x y : (compRG N c).D) :
    (compRG N c).vertexOf x = (compRG N c).vertexOf y ↔ N.vertexOf x.1 = N.vertexOf y.1 :=
  ((compRG N c).vertexOf_eq_vertexOf_iff.trans
    (sameCycle_subtypePerm N.rot (fun d ↦ by rw [N.componentOf_rot]))).trans
    N.vertexOf_eq_vertexOf_iff.symm

private theorem faceOf_compRG_of_faceOf_eq (N : RibbonGraph.{u}) (c : N.ConnectedComponent)
    {x y : (compRG N c).D} (h : N.faceOf x.1 = N.faceOf y.1) :
    (compRG N c).faceOf x = (compRG N c).faceOf y := by
  rw [(compRG N c).faceOf_eq_faceOf_iff, compRG_facePerm_eq]
  exact (sameCycle_subtypePerm N.facePerm _).mpr (N.faceOf_eq_faceOf_iff.mp h)

private theorem componentOf_deleteEdge_eq_of_sameCycle_rot_aux (M : RibbonGraph.{u}) (d : M.D)
    {x y : (M.deleteEdge d).D} (h : M.rot.SameCycle x.1 y.1) :
    (M.deleteEdge d).componentOf x = (M.deleteEdge d).componentOf y := by
  obtain ⟨k, hk⟩ := (sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y).mpr h
  exact ((M.deleteEdge d).componentOf_eq_componentOf_iff.mpr
    ⟨⟨(M.deleteEdge d).rot ^ k, zpow_mem (M.deleteEdge d).rot_mem_monodromyGroup k⟩, hk⟩).symm

private theorem exists_rot_neighbor_componentOf_eq_aux {M : RibbonGraph.{u}}
    (hM : M.IsConnected) (d : M.D) (y : (M.deleteEdge d).D) :
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.1 d ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.1 (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf b) := by
  let P (z : (M.deleteEdge d).D) : Prop :=
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.1 d ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.1 (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf b)
  let R (w : M.D) (z : (M.deleteEdge d).D) : Prop :=
    (∃ h : w ≠ d ∧ w ≠ M.edgeRev d,
      (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf ⟨w, h⟩) ∨ P z
  let Q (τ : Equiv.Perm M.D) : Prop := ∀ z, R (τ z.1) z
  have hstep (k : ℤ) (z : (M.deleteEdge d).D) : R ((M.rot ^ k) z.1) z :=
    if h1 : (M.rot ^ k) z.1 = d then Or.inr (Or.inl ⟨z, ⟨k, h1⟩, rfl⟩)
    else if h2 : (M.rot ^ k) z.1 = M.edgeRev d then Or.inr (Or.inr ⟨z, ⟨k, h2⟩, rfl⟩)
    else Or.inl ⟨⟨h1, h2⟩, componentOf_deleteEdge_eq_of_sameCycle_rot_aux M d ⟨k, rfl⟩⟩
  have hQ_mul {τ₁ τ₂} (h₁ : Q τ₁) (h₂ : Q τ₂) : Q (τ₁ * τ₂) := fun z ↦ by
    rcases h₂ z with ⟨h₂z, hc₂⟩ | hPz
    · rcases h₁ ⟨τ₂ z.1, h₂z⟩ with ⟨h₁z, hc₁⟩ | hP₂
      · exact Or.inl ⟨h₁z, hc₂.trans hc₁⟩
      · exact Or.inr (hP₂.elim (fun ⟨a, ha, h⟩ ↦ Or.inl ⟨a, ha, hc₂.trans h⟩)
          (fun ⟨b, hb, h⟩ ↦ Or.inr ⟨b, hb, hc₂.trans h⟩))
    · exact Or.inr hPz
  let H : Subgroup (Equiv.Perm M.D) :=
    { carrier := {τ | Q τ ∧ Q τ⁻¹}
      one_mem' := ⟨fun z ↦ Or.inl ⟨z.2, rfl⟩, fun z ↦ Or.inl ⟨z.2, rfl⟩⟩
      mul_mem' := fun ⟨h1, h1i⟩ ⟨h2, h2i⟩ ↦
        ⟨hQ_mul h1 h2, by rw [mul_inv_rev]; exact hQ_mul h2i h1i⟩
      inv_mem' := fun ⟨h, hi⟩ ↦ ⟨hi, by simpa using h⟩ }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro ρ (rfl | rfl)
    · exact ⟨by simpa only [zpow_one] using hstep 1, by simpa only [zpow_neg_one] using hstep (-1)⟩
    · have hse : Q M.edgeRev := fun z ↦
        Or.inl ⟨((M.deleteEdge d).edgeRev z).2, ((M.deleteEdge d).componentOf_edgeRev z).symm⟩
      exact ⟨hse, by rw [M.edgeRev_inv]; exact hse⟩
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq y.1 d
  exact ((hle g.2).1 y).elim (fun ⟨hgd, _⟩ ↦ absurd hg hgd.1) id

private theorem not_componentOf_deleteEdge_eq_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) (hE : 2 ≤ N.edgeCount) {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d)) (hd : N.rot d ≠ d)
    (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d) {a b : (N.deleteEdge d).D}
    (ha : N.rot.SameCycle a.1 d) (hb : N.rot.SameCycle b.1 (N.edgeRev d)) :
    (N.deleteEdge d).componentOf a ≠ (N.deleteEdge d).componentOf b := fun hab ↦ by
  have hcc2 := hN.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hall (y : (N.deleteEdge d).D) :
      (N.deleteEdge d).componentOf y = (N.deleteEdge d).componentOf a :=
    (exists_rot_neighbor_componentOf_eq_aux (N.isPlanar_iff.mp hN).1 d y).elim
      (fun ⟨_, ha', hya⟩ ↦ hya.trans (componentOf_deleteEdge_eq_of_sameCycle_rot_aux N d
        (ha'.trans ha.symm)))
      (fun ⟨_, hb', hyb⟩ ↦ hyb.trans ((componentOf_deleteEdge_eq_of_sameCycle_rot_aux N d
        (hb'.trans hb.symm)).trans hab.symm))
  have h1 : (N.deleteEdge d).componentCount = 1 := by
    rw [(N.deleteEdge d).componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun c₁ c₂ ↦ let ⟨y₁, h1⟩ := (N.deleteEdge d).componentOf_surjective c₁
      let ⟨y₂, h2⟩ := (N.deleteEdge d).componentOf_surjective c₂
      h1 ▸ h2 ▸ (hall y₁).trans (hall y₂).symm⟩, ⟨(N.deleteEdge d).componentOf a⟩⟩
  omega

private theorem faceCount_and_not_vertexOf_edgeRev_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) (hE : 2 ≤ N.edgeCount) {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d) :
    N.vertexOf d ≠ N.vertexOf (N.edgeRev d) ∧ (N.deleteEdge d).faceCount = N.faceCount + 1 := by
  have hdrop := (N.isPlanar_iff.mp hN).1.droppedCycles_eq_zero_of_not_leaf hE hd hd'
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hne_pair : ¬ (N.rot d = N.edgeRev d ∧ N.rot (N.edgeRev d) = d) := fun h2 ↦ by
      rw [droppedCycles_def] at hdrop; simp [h2] at hdrop
    have hsc : N.rot.SameCycle d (N.edgeRev d) := N.vertexOf_eq_vertexOf_iff.mp heq
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : (N.deleteEdge d).D, N.rot.SameCycle a₀.1 d := by
      by_cases h1 : N.rot d = N.edgeRev d
      · exact ⟨⟨N.rot (N.edgeRev d), fun h ↦ hne_pair ⟨h1, h⟩, hd'⟩,
          (Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl N.rot _)).trans hsc.symm⟩
      · exact ⟨⟨N.rot d, hd, h1⟩,
          Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl N.rot d)⟩
    exact not_componentOf_deleteEdge_eq_of_bridge hN hE hface hd hd' ha₀ (ha₀.trans hsc) rfl
  · have hχ4 := hN.eulerChar_deleteEdge_of_bridge hE hface hd hd'
    have hχ2 := (N.isPlanar_iff_eulerChar_eq_two.mp hN).2
    have hV := N.vertexCount_deleteEdge_add_dropped d; rw [hdrop, add_zero] at hV
    have hE1 := N.edgeCount_deleteEdge_add_one d
    rw [(N.deleteEdge d).eulerChar_def] at hχ4; rw [N.eulerChar_def] at hχ2; omega

private theorem faceOf_deleteEdge_facePerm_of_bridge {N : RibbonGraph.{u}} {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d)) (x : (N.deleteEdge d).D) :
    N.faceOf ((N.deleteEdge d).facePerm x).1 = N.faceOf x.1 := by
  have hstep (z : N.D) : N.faceOf ((N.facePerm * Equiv.swap d (N.edgeRev d)) z) = N.faceOf z := by
    rw [Equiv.Perm.mul_apply]
    by_cases hzd : z = d
    · rw [hzd, Equiv.swap_apply_left, N.faceOf_facePerm, hface]
    · by_cases hzd' : z = N.edgeRev d
      · rw [hzd', Equiv.swap_apply_right, N.faceOf_facePerm, hface]
      · rw [Equiv.swap_apply_of_ne_of_ne hzd hzd', N.faceOf_facePerm]
  have hfp : ((N.deleteEdge d).facePerm x).1 =
      skipStep (N.facePerm * Equiv.swap d (N.edgeRev d)) d (N.edgeRev d) x.1 :=
    congrArg (fun σ : Equiv.Perm (N.DeleteDart d) ↦ (σ x).1) (N.facePerm_deleteEdge d)
  rw [hfp, skipStep_def]; split_ifs <;> simp only [hstep]

private theorem fiber_pigeonhole_add_one {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → β) (hsurj : Function.Surjective φ)
    (hcard : Fintype.card α = Fintype.card β + 1) {a b : α} (hab : a ≠ b) (hφab : φ a = φ b)
    {u v : α} (huv : φ u = φ v) : u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  classical
  let φ' : {x : α // x ≠ a} → β := fun x ↦ φ x.1
  have hsurj' : Function.Surjective φ' := fun y ↦ let ⟨z, hz⟩ := hsurj y
    if hza : z = a then ⟨⟨b, hab.symm⟩, hφab.symm.trans (hza ▸ hz)⟩ else ⟨⟨z, hza⟩, hz⟩
  have hcard' : Fintype.card {x : α // x ≠ a} = Fintype.card β := by
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    have h1 := Fintype.card_subtype_compl (fun x : α ↦ x = a)
    have h2 : Fintype.card {x : α // x ≠ a} = Fintype.card {x : α // ¬ x = a} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
    rw [Fintype.card_subtype_eq] at h1; omega
  have hinj' := ((Fintype.bijective_iff_surjective_and_card φ').mpr ⟨hsurj', hcard'⟩).1
  by_cases hua : u = a <;> by_cases hva : v = a
  · exact Or.inl (hua.trans hva.symm)
  · exact Or.inr (Or.inl ⟨hua, congrArg Subtype.val
      (hinj' (show φ' ⟨v, hva⟩ = φ' ⟨b, hab.symm⟩ from huv.symm.trans (hua ▸ hφab)))⟩)
  · exact Or.inr (Or.inr ⟨congrArg Subtype.val
      (hinj' (show φ' ⟨u, hua⟩ = φ' ⟨b, hab.symm⟩ from huv.trans (hva ▸ hφab))), hva⟩)
  · exact Or.inl (congrArg Subtype.val (hinj' (show φ' ⟨u, hua⟩ = φ' ⟨v, hva⟩ from huv)))

/-! ### Part 1: Simplicity Preservation Under `restrictEdges` -/

private theorem vertexOf_restrictEdges_eq_iff (M : RibbonGraph.{u}) (P : M.Edge → Prop)
    [DecidablePred P] (x y : (M.restrictEdges P).D) :
    (M.restrictEdges P).vertexOf x = (M.restrictEdges P).vertexOf y ↔
      M.vertexOf x.1 = M.vertexOf y.1 := by
  rw [(M.restrictEdges P).vertexOf_eq_vertexOf_iff, M.vertexOf_eq_vertexOf_iff, restrictEdges_rot]
  exact M.rot.sameCycle_firstReturn_iff (fun d ↦ P (M.edgeOf d))

/-- **Simplicity preservation under edge-subset restriction**: restricting a simple ribbon graph
`M` to any decidable predicate `P : M.Edge → Prop` yields a simple ribbon graph. -/
theorem IsSimple.restrictEdges {M : RibbonGraph.{u}} (hM : M.IsSimple)
    (P : M.Edge → Prop) [DecidablePred P] : (M.restrictEdges P).IsSimple := by
  rw [(M.restrictEdges P).isSimple_iff]
  obtain ⟨hloop, hpar⟩ := M.isSimple_iff.mp hM
  refine ⟨fun d hd ↦ hloop d.1 ((vertexOf_restrictEdges_eq_iff M P d _).mp hd),
    fun d₁ d₂ h1 h2 ↦ Subtype.ext (hpar d₁.1 d₂.1
      ((vertexOf_restrictEdges_eq_iff M P d₁ d₂).mp h1)
      ((vertexOf_restrictEdges_eq_iff M P _ _).mp h2))⟩

/-! ### Part 2: Degree-2 Non-Loop Vertex Suppression -/

section SuppressDegreeTwo

private theorem rot_rot_of_vertexDegree_two {M : RibbonGraph.{u}} {d₁ : M.D}
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) : M.rot (M.rot d₁) = d₁ := by
  have h := M.rot_pow_vertexDegree d₁; rwa [hdeg, pow_two, Equiv.Perm.mul_apply] at h

private theorem rot_ne_of_vertexDegree_two {M : RibbonGraph.{u}} {d₁ : M.D}
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) : M.rot d₁ ≠ d₁ := fun hfix ↦ by
  have h := M.vertexDegree_vertexOf_eq_minimalPeriod d₁
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at h; omega

/-- **Degree-`2` non-loop vertex suppression** `M.suppressDegreeTwo d₁ hdeg hne`: given a dart
`d₁` at a degree-`2` vertex (`M.vertexDegree (M.vertexOf d₁) = 2`) whose two incident darts
belong to distinct edges (`M.edgeRev d₁ ≠ M.rot d₁`), removes `{d₁, M.rot d₁}`, restricts `M.rot`
to the remaining darts, and splices `M.edgeRev` by pairing `M.edgeRev d₁` with
`M.edgeRev (M.rot d₁)`. -/
@[expose] def suppressDegreeTwo (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    RibbonGraph.{u} :=
  let D' := {d : M.D // d ≠ d₁ ∧ d ≠ M.rot d₁}
  have hrot_ne : M.rot d₁ ≠ d₁ := fun hfix ↦ by
    have h := M.vertexDegree_vertexOf_eq_minimalPeriod d₁
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at h; omega
  have hrr : M.rot (M.rot d₁) = d₁ := by
    have h := M.rot_pow_vertexDegree d₁; rwa [hdeg, pow_two, Equiv.Perm.mul_apply] at h
  let a : D' := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  let b : D' := ⟨M.edgeRev (M.rot d₁),
    fun h ↦ hne ((congrArg M.edgeRev h).symm.trans (M.edgeRev_apply_apply (M.rot d₁))),
    M.edgeRev_ne (M.rot d₁)⟩
  let f : D' → D' := fun x ↦
    if h1 : x.1 = M.edgeRev d₁ then b
    else if h2 : x.1 = M.edgeRev (M.rot d₁) then a
    else ⟨M.edgeRev x.1,
      fun h ↦ h1 ((M.edgeRev_apply_apply x.1).symm.trans (congrArg M.edgeRev h)),
      fun h ↦ h2 ((M.edgeRev_apply_apply x.1).symm.trans (congrArg M.edgeRev h))⟩
  have ha_ne_b : a.1 ≠ b.1 := fun h ↦ hrot_ne.symm (M.edgeRev.injective h)
  have hinvol : ∀ x : D', f (f x) = x := fun x ↦ by
    dsimp only [f]
    by_cases h1 : x.1 = M.edgeRev d₁
    · rw [dite_eq_left h1]; dsimp only [b]
      rw [dite_eq_right ha_ne_b.symm, dite_eq_left rfl]; exact Subtype.ext h1.symm
    · by_cases h2 : x.1 = M.edgeRev (M.rot d₁)
      · rw [dite_eq_right h1, dite_eq_left h2]; dsimp only [a]
        rw [dite_eq_left rfl]; exact Subtype.ext h2.symm
      · have h3 : M.edgeRev x.1 ≠ M.edgeRev d₁ := fun h ↦ x.2.1 (M.edgeRev.injective h)
        have h4 : M.edgeRev x.1 ≠ M.edgeRev (M.rot d₁) := fun h ↦ x.2.2 (M.edgeRev.injective h)
        rw [dite_eq_right h1, dite_eq_right h2]
        dsimp only; rw [dite_eq_right h3, dite_eq_right h4]
        exact Subtype.ext (M.edgeRev_apply_apply x.1)
  { D := D'
    fintypeD := inferInstance
    decidableEqD := inferInstance
    rot := M.rot.subtypePerm fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (congrArg M.rot h), fun h ↦ h1 ((congrArg M.rot h).trans hrr)⟩,
       fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (M.rot.injective (h.trans hrr.symm)),
         fun h ↦ h1 (M.rot.injective h)⟩⟩
    edgeRev := ⟨f, f, hinvol, hinvol⟩
    isPerfectMatching_edgeRev := by
      rw [isPerfectMatching_iff]
      refine ⟨hinvol, fun x hx ↦ ?_⟩
      change f x = x at hx; dsimp only [f] at hx
      split_ifs at hx with h1 h2
      · exact ha_ne_b (h1.symm.trans (congrArg Subtype.val hx.symm))
      · exact ha_ne_b ((congrArg Subtype.val hx).trans h2)
      · exact M.edgeRev_ne x.1 (congrArg Subtype.val hx) }

private theorem suppressDegreeTwo_edgeRev_val (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁)
    (x : (M.suppressDegreeTwo d₁ hdeg hne).D) :
    ((M.suppressDegreeTwo d₁ hdeg hne).edgeRev x).1 =
      if x.1 = M.edgeRev d₁ then M.edgeRev (M.rot d₁)
      else if x.1 = M.edgeRev (M.rot d₁) then M.edgeRev d₁
      else M.edgeRev x.1 := by
  change (if h1 : x.1 = M.edgeRev d₁ then
      (⟨M.edgeRev (M.rot d₁),
        fun h ↦ hne ((congrArg M.edgeRev h).symm.trans (M.edgeRev_apply_apply (M.rot d₁))),
        M.edgeRev_ne (M.rot d₁)⟩ : {d : M.D // d ≠ d₁ ∧ d ≠ M.rot d₁})
    else if h2 : x.1 = M.edgeRev (M.rot d₁) then
      (⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩ : {d : M.D // d ≠ d₁ ∧ d ≠ M.rot d₁})
    else
      (⟨M.edgeRev x.1,
        fun h ↦ h1 ((M.edgeRev_apply_apply x.1).symm.trans (congrArg M.edgeRev h)),
        fun h ↦ h2 ((M.edgeRev_apply_apply x.1).symm.trans (congrArg M.edgeRev h))⟩ :
        {d : M.D // d ≠ d₁ ∧ d ≠ M.rot d₁})).1 = _
  split_ifs <;> rfl

/-- Vertex rotation of `M.suppressDegreeTwo` restricts `M.rot`. -/
@[simp, grind =]
theorem suppressDegreeTwo_rot_apply (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁)
    (x : (M.suppressDegreeTwo d₁ hdeg hne).D) :
    ((M.suppressDegreeTwo d₁ hdeg hne).rot x).1 = M.rot x.1 := (rfl)

/-- Edge reversal of `M.suppressDegreeTwo` sends `M.edgeRev d₁` to `M.edgeRev (M.rot d₁)`. -/
@[simp, grind =]
theorem suppressDegreeTwo_edgeRev_left (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    ((M.suppressDegreeTwo d₁ hdeg hne).edgeRev
      ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩).1 = M.edgeRev (M.rot d₁) := by
  have h := suppressDegreeTwo_edgeRev_val M d₁ hdeg hne ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  simpa using h

/-- Edge reversal of `M.suppressDegreeTwo` sends `M.edgeRev (M.rot d₁)` to `M.edgeRev d₁`. -/
@[simp, grind =]
theorem suppressDegreeTwo_edgeRev_right (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    ((M.suppressDegreeTwo d₁ hdeg hne).edgeRev
      ⟨M.edgeRev (M.rot d₁),
        fun h ↦ hne ((congrArg M.edgeRev h).symm.trans (M.edgeRev_apply_apply (M.rot d₁))),
        M.edgeRev_ne (M.rot d₁)⟩).1 = M.edgeRev d₁ := by
  have hne_ab : M.edgeRev (M.rot d₁) ≠ M.edgeRev d₁ :=
    fun h ↦ rot_ne_of_vertexDegree_two hdeg (M.edgeRev.injective h)
  have h := suppressDegreeTwo_edgeRev_val M d₁ hdeg hne
    ⟨M.edgeRev (M.rot d₁),
      fun h ↦ hne ((congrArg M.edgeRev h).symm.trans (M.edgeRev_apply_apply (M.rot d₁))),
      M.edgeRev_ne (M.rot d₁)⟩
  simpa [hne_ab] using h

/-- Outside `{M.edgeRev d₁, M.edgeRev (M.rot d₁)}`, edge reversal of `M.suppressDegreeTwo`
agrees with `M.edgeRev`. -/
@[simp, grind =]
theorem suppressDegreeTwo_edgeRev_of_ne (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁)
    {x : (M.suppressDegreeTwo d₁ hdeg hne).D}
    (hx1 : x.1 ≠ M.edgeRev d₁) (hx2 : x.1 ≠ M.edgeRev (M.rot d₁)) :
    ((M.suppressDegreeTwo d₁ hdeg hne).edgeRev x).1 = M.edgeRev x.1 := by
  rw [suppressDegreeTwo_edgeRev_val]; simp [hx1, hx2]

/-- **Subdivision-suppression isomorphism**: `M` is canonically isomorphic to subdividing the
newly spliced edge `⟨M.edgeRev d₁, ...⟩` of `M.suppressDegreeTwo d₁ hdeg hne` (mapping `.inl x`
to `x.1`, `.inr false` to `d₁`, and `.inr true` to `M.rot d₁` in the inverse direction). -/
def subdivideEdgeSuppressDegreeTwoIso (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    M.Iso ((M.suppressDegreeTwo d₁ hdeg hne).subdivideEdge
      ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩) := by
  let M' := M.suppressDegreeTwo d₁ hdeg hne
  let d' : M'.D := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  let S := M'.subdivideEdge d'
  have hrr := rot_rot_of_vertexDegree_two hdeg
  have hrot_ne := rot_ne_of_vertexDegree_two hdeg
  let f : M'.D ⊕ Bool → M.D
    | .inl x => x.1 | .inr false => d₁ | .inr true => M.rot d₁
  let g : M.D → M'.D ⊕ Bool := fun d ↦
    if h1 : d = d₁ then .inr false else if h2 : d = M.rot d₁ then .inr true else .inl ⟨d, h1, h2⟩
  have hleft : Function.LeftInverse g f := by
    rintro (x | ⟨_ | _⟩) <;> dsimp only [f, g]
    · rw [dite_eq_right_of_eq_false (eq_false x.2.1),
        dite_eq_right_of_eq_false (eq_false x.2.2)]; rfl
    · rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · rw [dite_eq_right_of_eq_false (eq_false hrot_ne),
        dite_eq_left_of_eq_true (eq_true rfl)]
  have hright : Function.RightInverse g f := fun d ↦ by
    dsimp only [f, g]
    by_cases h1 : d = d₁
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact h1.symm
    · by_cases h2 : d = M.rot d₁
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        exact h2.symm
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  have h_rot : ∀ x : S.D, f (S.rot x) = M.rot (f x) := by
    rintro (x | ⟨_ | _⟩) <;> [rfl; rfl; exact hrr.symm]
  have h_rev : ∀ x : S.D, f (S.edgeRev x) = M.edgeRev (f x) := by
    rintro (x | ⟨_ | _⟩)
    · by_cases h1 : x = d'
      · subst h1; rw [subdivideEdge_edgeRev_inl_left]
        exact (M.edgeRev_apply_apply d₁).symm
      · by_cases h2 : x = M'.edgeRev d'
        · subst h2; rw [subdivideEdge_edgeRev_inl_right]
          change M.rot d₁ = M.edgeRev (M'.edgeRev d').1
          rw [suppressDegreeTwo_edgeRev_left, M.edgeRev_apply_apply]
        · rw [subdivideEdge_edgeRev_inl_of_ne M' d' h1 h2]
          exact suppressDegreeTwo_edgeRev_of_ne M d₁ hdeg hne (fun h ↦ h1 (Subtype.ext h))
            (fun h ↦ h2 (Subtype.ext (by rw [suppressDegreeTwo_edgeRev_left]; exact h)))
    · rw [subdivideEdge_edgeRev_inr_false]
    · rw [subdivideEdge_edgeRev_inr_true]
      exact suppressDegreeTwo_edgeRev_left M d₁ hdeg hne
  exact
    { dart := ⟨g, f, hright, hleft⟩
      map_rot d := ((congrArg (fun z ↦ g (M.rot z)) (hright d)).symm.trans
        (congrArg g (h_rot (g d)).symm)).trans (hleft (S.rot (g d)))
      map_edgeRev d := ((congrArg (fun z ↦ g (M.edgeRev z)) (hright d)).symm.trans
        (congrArg g (h_rev (g d)).symm)).trans (hleft (S.edgeRev (g d))) }

/-- Evaluation of `(subdivideEdgeSuppressDegreeTwoIso M d₁ hdeg hne).symm.dart` on `.inl x`. -/
@[simp, grind =]
theorem subdivideEdgeSuppressDegreeTwoIso_symm_dart_inl (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁)
    (x : (M.suppressDegreeTwo d₁ hdeg hne).D) :
    (M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm.dart (.inl x) = x.1 :=
  ((M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm_dart_apply _).trans rfl

/-- Evaluation of `(subdivideEdgeSuppressDegreeTwoIso M d₁ hdeg hne).symm.dart` on
`.inr false`. -/
@[simp, grind =]
theorem subdivideEdgeSuppressDegreeTwoIso_symm_dart_inr_false (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    (M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm.dart (.inr false) = d₁ :=
  ((M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm_dart_apply _).trans rfl

/-- Evaluation of `(subdivideEdgeSuppressDegreeTwoIso M d₁ hdeg hne).symm.dart` on
`.inr true`. -/
@[simp, grind =]
theorem subdivideEdgeSuppressDegreeTwoIso_symm_dart_inr_true (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    (M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm.dart (.inr true) = M.rot d₁ :=
  ((M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).symm_dart_apply _).trans rfl

/-- `M` is a single-edge subdivision of `M.suppressDegreeTwo d₁ hdeg hne`. -/
theorem isSubdivisionStep_suppressDegreeTwo (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    M.IsSubdivisionStep (M.suppressDegreeTwo d₁ hdeg hne) :=
  (isSubdivisionStep_iff M _).mpr
    ⟨⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩, ⟨M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne⟩⟩

/-- Suppressing a non-loop degree-`2` vertex decreases `edgeCount` by `1`. -/
theorem suppressDegreeTwo_edgeCount (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    (M.suppressDegreeTwo d₁ hdeg hne).edgeCount + 1 = M.edgeCount := by
  let M' := M.suppressDegreeTwo d₁ hdeg hne
  let d' : M'.D := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  have h1 := (M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).edgeCount_eq
  rw [M'.edgeCount_subdivideEdge d'] at h1; exact h1.symm

/-- Suppressing a non-loop degree-`2` vertex preserves and reflects planarity. -/
theorem isPlanar_suppressDegreeTwo_iff (M : RibbonGraph.{u}) (d₁ : M.D)
    (hdeg : M.vertexDegree (M.vertexOf d₁) = 2) (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    (M.suppressDegreeTwo d₁ hdeg hne).IsPlanar ↔ M.IsPlanar := by
  let M' := M.suppressDegreeTwo d₁ hdeg hne
  let d' : M'.D := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  rw [(M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne).isPlanar_iff,
    M'.isPlanar_subdivideEdge_iff d']

/-- Suppressing a non-loop degree-`2` vertex preserves outerplanarity. -/
theorem IsOuterplaneAt.isOuterplaneAt_suppressDegreeTwo {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) (d₁ : M.D) (hdeg : M.vertexDegree (M.vertexOf d₁) = 2)
    (hne : M.edgeRev d₁ ≠ M.rot d₁) :
    ∃ f₀' : (M.suppressDegreeTwo d₁ hdeg hne).Face,
      (M.suppressDegreeTwo d₁ hdeg hne).IsOuterplaneAt f₀' := by
  let M' := M.suppressDegreeTwo d₁ hdeg hne
  let d' : M'.D := ⟨M.edgeRev d₁, M.edgeRev_ne d₁, hne⟩
  let e := M.subdivideEdgeSuppressDegreeTwoIso d₁ hdeg hne
  have ⟨hSpl, hSinc⟩ := ((M'.subdivideEdge d').isOuterplaneAt_iff (e.faceEquiv f₀)).mp
    ((e.isOuterplaneAt_iff f₀).mp hM)
  let f₀' : M'.Face := M'.subdivideEdgeFaceEquiv d' (e.faceEquiv f₀)
  refine ⟨f₀', (M'.isOuterplaneAt_iff f₀').mpr
    ⟨(M'.isPlanar_subdivideEdge_iff d').mp hSpl, fun v ↦ ?_⟩⟩
  let vS : (M'.subdivideEdge d').Vertex := (M'.subdivideEdgeVertexEquiv d').symm (some v)
  obtain ⟨z, hzv, hzf⟩ := (M'.subdivideEdge d').incidentVertexFace_iff.mp (hSinc vS)
  rcases z with x | b
  · have hvx : M'.vertexOf x = v := by
      have h1 := congrArg (M'.subdivideEdgeVertexEquiv d') hzv
      rw [subdivideEdgeVertexEquiv_vertexOf_inl] at h1
      dsimp only [vS] at h1; rw [Equiv.apply_symm_apply] at h1
      exact Option.some.inj h1
    have hfx : M'.faceOf x = f₀' := by
      have h1 := congrArg (M'.subdivideEdgeFaceEquiv d') hzf
      rwa [subdivideEdgeFaceEquiv_faceOf_inl] at h1
    exact M'.incidentVertexFace_iff.mpr ⟨x, hvx, hfx⟩
  · have h1 := congrArg (M'.subdivideEdgeVertexEquiv d') hzv
    rw [subdivideEdgeVertexEquiv_vertexOf_inr] at h1
    dsimp only [vS] at h1; rw [Equiv.apply_symm_apply] at h1; cases h1

end SuppressDegreeTwo

/-! ### Part 3: Connected Edge-Restrictions of Outerplane Ribbon Graphs -/

section OuterplaneRestrictEdges

private theorem isOuterplane_restrictEdges_all {M : RibbonGraph.{u}} (hM : M.IsOuterplane)
    {P : M.Edge → Prop} [DecidablePred P] (hP : ∀ e : M.Edge, P e) :
    (M.restrictEdges P).IsOuterplane := by
  let e : (M.restrictEdges P).Iso M :=
    { dart := ⟨Subtype.val, fun d ↦ ⟨d, hP _⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      map_rot x := by
        let x' : {d : M.D // P (M.edgeOf d)} := ⟨x.1, x.2⟩
        change ((M.rot.firstReturn (fun d ↦ P (M.edgeOf d)) x').1) = M.rot x'.1
        rw [Equiv.Perm.coe_firstReturn_apply,
          Equiv.Perm.firstReturnTime_eq_one_of_apply M.rot (fun d ↦ P (M.edgeOf d)) (hP _),
          pow_one]
      map_edgeRev _ := rfl }
  exact e.isOuterplane_iff.mpr hM

private noncomputable def restrictDeleteIso {M : RibbonGraph.{u}} (d : M.D)
    (P : M.Edge → Prop) [DecidablePred P] (hnot : ¬ P (M.edgeOf d))
    (P₁ : (M.deleteEdge d).Edge → Prop) [DecidablePred P₁]
    (hP₁ : ∀ x : (M.deleteEdge d).D, P₁ ((M.deleteEdge d).edgeOf x) ↔ P (M.edgeOf x.1)) :
    (M.restrictEdges P).Iso ((M.deleteEdge d).restrictEdges P₁) := by
  let p : M.D → Prop := fun z ↦ M.edgeOf z ≠ M.edgeOf d
  let q : M.D → Prop := fun z ↦ P (M.edgeOf z)
  have hle : q ≤ p := fun _ hz h ↦ hnot (h ▸ hz)
  let R₀ := M.restrictEdges (· ≠ M.edgeOf d)
  let eIso := M.restrictEdgesDeleteEdgeIso d
  let e₁ : {z : M.D // q z} ≃ {x : {z : M.D // p z} // q x.1} :=
    (Equiv.subtypeSubtypeEquivSubtype (fun {a} ha ↦ hle a ha)).symm
  let e₂ : {x : R₀.D // P (M.edgeOf x.1)} ≃
      {y : (M.deleteEdge d).D // P₁ ((M.deleteEdge d).edgeOf y)} :=
    eIso.dart.subtypeEquiv fun x ↦ by rw [hP₁, M.restrictEdgesDeleteEdgeIso_dart_apply d x]
  have hrot1 : e₁.symm.permCongr
      ((M.rot.firstReturn p).firstReturn fun x ↦ q x.1) = M.rot.firstReturn q :=
    Equiv.Perm.permCongr_firstReturn_firstReturn_of_le M.rot hle
  have hrot2 : e₂.permCongr
      (R₀.rot.firstReturn fun x ↦ P (M.edgeOf x.1)) =
      (M.deleteEdge d).rot.firstReturn fun y ↦ P₁ ((M.deleteEdge d).edgeOf y) := by
    have h := Equiv.Perm.permCongr_firstReturn eIso.dart R₀.rot
      (fun x ↦ P (M.edgeOf x.1)) (fun y ↦ P₁ ((M.deleteEdge d).edgeOf y))
      (fun x ↦ by rw [hP₁, M.restrictEdgesDeleteEdgeIso_dart_apply d x])
    rwa [eIso.permCongr_rot] at h
  exact
    { dart := e₁.trans e₂
      map_rot x := by
        let x' : {z : M.D // q z} := ⟨x.1, x.2⟩
        change e₂ (e₁ ((M.rot.firstReturn q) x')) =
          ((M.deleteEdge d).rot.firstReturn fun y ↦ P₁ ((M.deleteEdge d).edgeOf y)) (e₂ (e₁ x'))
        have h0 := congrArg (fun τ : Equiv.Perm _ ↦ τ x') hrot1
        rw [Equiv.permCongr_apply, Equiv.symm_symm] at h0
        have h1 : (((M.rot.firstReturn p).firstReturn fun x ↦ q x.1) (e₁ x')) =
            e₁ ((M.rot.firstReturn q) x') := (Equiv.symm_apply_eq e₁).mp h0
        let xe : {x : R₀.D // P (M.edgeOf x.1)} := e₁ x'
        have h1' : (R₀.rot.firstReturn fun x ↦ P (M.edgeOf x.1)) xe =
            e₁ ((M.rot.firstReturn q) x') := by
          change (((M.rot.firstReturn p).firstReturn fun x ↦ q x.1) (e₁ x')) = _; exact h1
        have h2 := congrArg (fun τ : Equiv.Perm _ ↦ τ (e₂ xe)) hrot2
        rw [Equiv.permCongr_apply, e₂.symm_apply_apply] at h2
        exact (congrArg e₂ h1'.symm).trans h2
      map_edgeRev x := by
        apply Subtype.ext; apply Subtype.ext
        let x₀ : (M.restrictEdges (· ≠ M.edgeOf d)).D := ⟨x.1, hle x.1 x.2⟩
        have hxe : ((M.restrictEdges P).edgeRev x).1 = M.edgeRev x.1 :=
          M.restrictEdges_edgeRev_apply P x
        have hx0 : ((M.restrictEdges (· ≠ M.edgeOf d)).edgeRev x₀).1 = M.edgeRev x.1 :=
          M.restrictEdges_edgeRev_apply (· ≠ M.edgeOf d) x₀
        have hqr : q ((M.restrictEdges P).edgeRev x).1 := by
          change P (M.edgeOf ((M.restrictEdges P).edgeRev x).1)
          rw [hxe, M.edgeOf_edgeRev]; exact x.2
        let xr : (M.restrictEdges (· ≠ M.edgeOf d)).D :=
          ⟨((M.restrictEdges P).edgeRev x).1, hle _ hqr⟩
        have hxr : xr = (M.restrictEdges (· ≠ M.edgeOf d)).edgeRev x₀ :=
          Subtype.ext (hxe.trans hx0.symm)
        have h1 := congrArg Subtype.val ((congrArg eIso.dart hxr).trans (eIso.map_edgeRev x₀))
        have h2 : (((M.deleteEdge d).restrictEdges P₁).edgeRev (e₂ (e₁ x))).1 =
            (M.deleteEdge d).edgeRev (eIso.dart x₀) :=
          (M.deleteEdge d).restrictEdges_edgeRev_apply P₁ (e₂ (e₁ x))
        exact h1.trans (congrArg Subtype.val h2.symm) }

private theorem compRG_pow_rot_val (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    ∀ (k : ℕ) (x : (compRG N c).D), (((compRG N c).rot ^ k) x).1 = (N.rot ^ k) x.1
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    exact congrArg N.rot (compRG_pow_rot_val N c k x)

private theorem componentOf_pow_rot (N : RibbonGraph.{u}) :
    ∀ (k : ℕ) (x : N.D), N.componentOf ((N.rot ^ k) x) = N.componentOf x
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, N.componentOf_rot]; exact componentOf_pow_rot N k x

private noncomputable def restrictCompIso {N : RibbonGraph.{u}} {P : N.Edge → Prop}
    [DecidablePred P] (c : N.ConnectedComponent)
    (hc : ∀ x : (N.restrictEdges P).D, N.componentOf x.1 = c)
    (PK : (compRG N c).Edge → Prop) [DecidablePred PK]
    (hPK : ∀ y : (compRG N c).D, PK ((compRG N c).edgeOf y) ↔ P (N.edgeOf y.1)) :
    (N.restrictEdges P).Iso ((compRG N c).restrictEdges PK) := by
  let K := compRG N c
  let f : (N.restrictEdges P).D → (K.restrictEdges PK).D :=
    fun x ↦ ⟨⟨x.1, hc x⟩, (hPK ⟨x.1, hc x⟩).mpr x.2⟩
  let g : (K.restrictEdges PK).D → (N.restrictEdges P).D :=
    fun y ↦ ⟨y.1.1, (hPK y.1).mp y.2⟩
  exact
    { dart := ⟨f, g, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
      map_rot x := by
        apply Subtype.ext; apply Subtype.ext
        let x' : {d : N.D // P (N.edgeOf d)} := ⟨x.1, x.2⟩
        let fx' : {y : K.D // PK (K.edgeOf y)} := ⟨⟨x.1, hc x⟩, (hPK ⟨x.1, hc x⟩).mpr x.2⟩
        change (N.rot.firstReturn (fun d ↦ P (N.edgeOf d)) x').1 =
          ((K.rot.firstReturn (fun y ↦ PK (K.edgeOf y)) fx').1).1
        rw [Equiv.Perm.coe_firstReturn_apply, Equiv.Perm.coe_firstReturn_apply,
          compRG_pow_rot_val N c]
        have ht : K.rot.firstReturnTime (fun y ↦ PK (K.edgeOf y)) fx' =
            N.rot.firstReturnTime (fun d ↦ P (N.edgeOf d)) x' := by
          rw [Equiv.Perm.firstReturnTime_eq_iff]
          refine ⟨N.rot.firstReturnTime_pos _ x', ?_, fun k hk0 hk ↦ ?_⟩
          · change PK ((compRG N c).edgeOf _)
            rw [hPK, compRG_pow_rot_val N c]
            exact N.rot.pow_firstReturnTime_apply_prop _ x'
          · change ¬ PK ((compRG N c).edgeOf _)
            rw [hPK, compRG_pow_rot_val N c]
            exact N.rot.not_prop_pow_apply_of_lt_firstReturnTime _ x' hk0 hk
        rw [ht]
      map_edgeRev _ := Subtype.ext (Subtype.ext rfl) }

private theorem componentOf_const_of_isConnected_restrictEdges {N : RibbonGraph.{u}}
    {P : N.Edge → Prop} [DecidablePred P] (hconn : (N.restrictEdges P).IsConnected)
    (z₀ x : (N.restrictEdges P).D) : N.componentOf x.1 = N.componentOf z₀.1 := by
  obtain ⟨g, hg⟩ := ((N.restrictEdges P).isConnected_iff.mp hconn).2.exists_smul_eq z₀ x
  let H : Subgroup (Equiv.Perm (N.restrictEdges P).D) :=
    { carrier := {τ | ∀ a, N.componentOf (τ a).1 = N.componentOf a.1}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun h1 h2 a ↦ (h1 _).trans (h2 a)
      inv_mem' := fun h a ↦ (h _).symm.trans (by simp) }
  have hle : (N.restrictEdges P).monodromyGroup ≤ H := by
    rw [(N.restrictEdges P).monodromyGroup_def, Subgroup.closure_le]
    rintro ρ (rfl | rfl) a
    · let a' : {d : N.D // P (N.edgeOf d)} := ⟨a.1, a.2⟩
      change N.componentOf (N.rot.firstReturn (fun d ↦ P (N.edgeOf d)) a').1 = N.componentOf a'.1
      rw [Equiv.Perm.coe_firstReturn_apply, componentOf_pow_rot]
    · rw [restrictEdges_edgeRev_apply, N.componentOf_edgeRev]
  have hgx : g.1 z₀ = x := hg
  rw [← hgx]; exact hle g.2 z₀

private theorem exists_isOuterplaneAt_compRG_bridge {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) (hE : 2 ≤ M.edgeCount) {d : M.D}
    (hface : M.faceOf d = M.faceOf (M.edgeRev d))
    (hd : M.rot d ≠ d) (hd' : M.rot (M.edgeRev d) ≠ M.edgeRev d)
    (c : (M.deleteEdge d).ConnectedComponent) :
    ∃ fK : (compRG (M.deleteEdge d) c).Face,
      (compRG (M.deleteEdge d) c).IsOuterplaneAt fK := by
  classical
  have ⟨hMpl, hMinc⟩ := (M.isOuterplaneAt_iff f₀).mp hM
  let N := M.deleteEdge d; let K := compRG N c
  have hKpl : K.IsPlanar := isPlanar_compRG_bridge hMpl hE hface hd hd' c
  have hcc2 := hMpl.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hfd0 : M.faceOf d = f₀ := by
    by_contra hne_f0
    have hfd'_ne : M.faceOf (M.edgeRev d) ≠ f₀ := fun h ↦ hne_f0 (hface.trans h)
    obtain ⟨w₀, hw₀⟩ := M.faceOf_surjective f₀
    let w₀' : N.D := ⟨w₀, fun h ↦ hne_f0 (h ▸ hw₀), fun h ↦ hfd'_ne (h ▸ hw₀)⟩
    obtain ⟨c', hc'ne, _⟩ := exists_univ_pair_of_card_two
      (by rw [← N.componentCount_def, hcc2]) (N.componentOf w₀')
    obtain ⟨x, hx⟩ := N.componentOf_surjective c'
    obtain ⟨y, hy1, hy2⟩ := M.incidentVertexFace_iff.mp (hMinc (M.vertexOf x.1))
    let y' : N.D := ⟨y, fun h ↦ hne_f0 (h ▸ hy2), fun h ↦ hfd'_ne (h ▸ hy2)⟩
    have hcomp1 : N.componentOf y' = c' :=
      (componentOf_deleteEdge_eq_of_sameCycle_rot_aux M d
        (M.vertexOf_eq_vertexOf_iff.mp hy1)).trans hx
    have hfp_step : ∀ z : N.D, M.faceOf z.1 = f₀ → (N.facePerm z).1 = M.facePerm z.1 :=
      fun z hz ↦ by
        have h1 := congrArg (fun σ : Equiv.Perm (M.DeleteDart d) ↦ (σ z).1)
          (M.facePerm_deleteEdge d)
        change (N.facePerm z).1 =
          skipStep (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) z.1 at h1
        rw [h1, skipStep_def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
        have hf_fp : M.faceOf (M.facePerm z.1) = f₀ := (M.faceOf_facePerm z.1).trans hz
        exact ite_eq_left_iff.mpr fun hnp ↦
          absurd ⟨fun h ↦ hne_f0 (h ▸ hf_fp), fun h ↦ hfd'_ne (h ▸ hf_fp)⟩ hnp
    have hpow : ∀ k : ℕ, ((N.facePerm ^ k) w₀').1 = (M.facePerm ^ k) w₀ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        refine hfp_step ((N.facePerm ^ k) w₀') ?_
        rw [ih, ← hw₀, M.faceOf_eq_faceOf_iff]; exact ⟨-(k : ℤ), by simp⟩
    obtain ⟨k, hk⟩ := (M.faceOf_eq_faceOf_iff.mp (hw₀.trans hy2.symm)).exists_nat_pow_eq
    have hf_eq : N.faceOf w₀' = N.faceOf y' :=
      N.faceOf_eq_faceOf_iff.mpr
        ⟨(k : ℤ), (zpow_natCast N.facePerm k).symm ▸ Subtype.ext ((hpow k).trans hk)⟩
    exact hc'ne (hcomp1.symm.trans
      ((N.faceOf_eq_faceOf_iff.mp hf_eq).apply_eq_of_apply_eq N.componentOf_facePerm).symm)
  have hfp_ne1 : M.facePerm d ≠ d :=
    fun h ↦ M.edgeRev_ne d ((M.faceOf_eq_faceOf_iff.mp hface).eq_of_left h).symm
  have hfp_ne2 : M.facePerm d ≠ M.edgeRev d := fun h ↦ hd'
    (Equiv.Perm.inv_eq_iff_eq.mp ((rot_inv_edgeRev M d).trans h)).symm
  have hfp_ne3 : M.facePerm (M.edgeRev d) ≠ d := fun h ↦ hd
    (Equiv.Perm.inv_eq_iff_eq.mp ((facePerm_edgeRev M d).symm.trans h)).symm
  have hfp_ne4 : M.facePerm (M.edgeRev d) ≠ M.edgeRev d :=
    fun h ↦ (M.edgeRev_ne d).symm ((M.faceOf_eq_faceOf_iff.mp hface.symm).eq_of_left h).symm
  let a₁ : N.D := ⟨M.facePerm d, hfp_ne1, hfp_ne2⟩
  let b₁ : N.D := ⟨M.facePerm (M.edgeRev d), hfp_ne3, hfp_ne4⟩
  have hcomp_ab : N.componentOf b₁ ≠ N.componentOf a₁ :=
    not_componentOf_deleteEdge_eq_of_bridge hMpl hE hface hd hd'
      ⟨1, by simpa using (rot_facePerm M (M.edgeRev d)).trans (M.edgeRev_apply_apply d)⟩
      ⟨1, by simpa using rot_facePerm M d⟩
  obtain ⟨z_c, hzc_mem, hzc⟩ : ∃ z_c : N.D, (z_c = a₁ ∨ z_c = b₁) ∧ N.componentOf z_c = c := by
    by_cases ha : N.componentOf a₁ = c
    · exact ⟨a₁, Or.inl rfl, ha⟩
    · obtain ⟨c₂, _, hpair⟩ := exists_univ_pair_of_card_two
        (by rw [← N.componentCount_def, hcc2]) c
      have hcov (u : N.ConnectedComponent) : u = c ∨ u = c₂ := by
        have := hpair ▸ Finset.mem_univ u; simpa using this
      rcases hcov (N.componentOf a₁) with h | ha₂
      · exact absurd h ha
      · rcases hcov (N.componentOf b₁) with hb | hb₂
        · exact ⟨b₁, Or.inr rfl, hb⟩
        · exact absurd (hb₂.trans ha₂.symm) hcomp_ab
  let fK : K.Face := K.faceOf ⟨z_c, hzc⟩
  refine ⟨fK, (K.isOuterplaneAt_iff fK).mpr ⟨hKpl, fun v ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := K.vertexOf_surjective v
  obtain ⟨w, hwv, hwf⟩ := M.incidentVertexFace_iff.mp (hMinc (M.vertexOf x.1.1))
  have hy_ex : ∃ y : N.D, M.vertexOf y.1 = M.vertexOf x.1.1 ∧ M.faceOf y.1 = f₀ := by
    by_cases h1 : w = d
    · refine ⟨b₁, ?_, (M.faceOf_facePerm (M.edgeRev d)).trans (hface.symm.trans hfd0)⟩
      change M.vertexOf (M.facePerm (M.edgeRev d)) = M.vertexOf x.1.1
      rw [facePerm_edgeRev, vertexOf_rot_inv, ← hwv]; exact congrArg M.vertexOf h1.symm
    · by_cases h2 : w = M.edgeRev d
      · refine ⟨a₁, ?_, (M.faceOf_facePerm d).trans hfd0⟩
        change M.vertexOf (M.facePerm d) = M.vertexOf x.1.1
        rw [← rot_inv_edgeRev, vertexOf_rot_inv, ← hwv]; exact congrArg M.vertexOf h2.symm
      · exact ⟨⟨w, h1, h2⟩, hwv, hwf⟩
  obtain ⟨y, hyv, hyf⟩ := hy_ex
  have hcy : N.componentOf y = c :=
    (componentOf_deleteEdge_eq_of_sameCycle_rot_aux M d
      (M.vertexOf_eq_vertexOf_iff.mp hyv)).trans x.2
  have hF1 := (faceCount_and_not_vertexOf_edgeRev_of_bridge hMpl hE hface hd hd').2
  have hF1_card : Fintype.card N.Face = Fintype.card M.Face + 1 := by
    rw [← N.faceCount_def, ← M.faceCount_def, hF1]
  let φ : N.Face → M.Face := Quotient.lift (fun u : N.D ↦ M.faceOf u.1) fun _ _ huv ↦
    Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fun u : N.D ↦ M.faceOf u.1)
      huv (faceOf_deleteEdge_facePerm_of_bridge hface)
  have hφ_surj : Function.Surjective φ := fun f ↦ by
    by_cases hf : f = M.faceOf d
    · exact ⟨N.faceOf a₁, hf ▸ (M.faceOf_facePerm d)⟩
    · obtain ⟨z, rfl⟩ := M.faceOf_surjective f
      exact ⟨N.faceOf ⟨z, fun h ↦ hf (congrArg M.faceOf h),
        fun h ↦ hf ((congrArg M.faceOf h).trans hface.symm)⟩, rfl⟩
  have hcomp_pres {u₁ u₂ : N.D} (huv : N.faceOf u₁ = N.faceOf u₂) :
      N.componentOf u₁ = N.componentOf u₂ :=
    (N.faceOf_eq_faceOf_iff.mp huv).apply_eq_of_apply_eq N.componentOf_facePerm
  have hfab_ne : N.faceOf a₁ ≠ N.faceOf b₁ := fun h ↦ hcomp_ab (hcomp_pres h).symm
  have hφ_ab : φ (N.faceOf a₁) = φ (N.faceOf b₁) :=
    ((M.faceOf_facePerm d).trans hface).trans (M.faceOf_facePerm (M.edgeRev d)).symm
  have hφ_y : φ (N.faceOf y) = φ (N.faceOf a₁) :=
    hyf.trans (hfd0.symm.trans (M.faceOf_facePerm d).symm)
  have hy_face : N.faceOf y = N.faceOf z_c := by
    rcases fiber_pigeonhole_add_one φ hφ_surj hF1_card hfab_ne hφ_ab hφ_y with
      h | ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases hzc_mem with rfl | rfl
      · exact h
      · exact absurd (hzc.trans (hcy.symm.trans (hcomp_pres h))) hcomp_ab
    · exact absurd h2 hfab_ne
    · rcases hzc_mem with rfl | rfl
      · exact absurd ((hcomp_pres h1).symm.trans (hcy.trans hzc.symm)) hcomp_ab
      · exact h1
  refine K.incidentVertexFace_iff.mpr ⟨⟨y, hcy⟩, ?_, faceOf_compRG_of_faceOf_eq N c hy_face⟩
  exact (vertexOf_compRG_eq_iff N c ⟨y, hcy⟩ x).mpr ((vertexOf_deleteEdge_eq_iff M d y x.1).mpr hyv)

private def liftDeleteEdgePred {M : RibbonGraph.{u}} (d : M.D)
    (P : M.Edge → Prop) : (M.deleteEdge d).Edge → Prop :=
  Quotient.lift (fun x : (M.deleteEdge d).D ↦ P (M.edgeOf x.1)) fun _ _ hab ↦ by
    rcases (M.deleteEdge d).edgeOf_eq_edgeOf_iff.mp (Quotient.sound hab) with h | h
    · rw [h]
    · rw [h, M.deleteEdge_edgeRev_apply, M.edgeOf_edgeRev]

private theorem compRG_edgeRev_apply (N : RibbonGraph.{u}) (c : N.ConnectedComponent)
    (y : (compRG N c).D) : ((compRG N c).edgeRev y).1 = N.edgeRev y.1 :=
  N.restrict_edgeRev_apply _ _ _ y

private def liftCompRGPred {N : RibbonGraph.{u}} (c : N.ConnectedComponent)
    (P : N.Edge → Prop) : (compRG N c).Edge → Prop :=
  Quotient.lift (fun y : (compRG N c).D ↦ P (N.edgeOf y.1)) fun _ x₂ hab ↦ by
    rcases (compRG N c).edgeOf_eq_edgeOf_iff.mp (Quotient.sound hab) with h | h
    · rw [h]
    · rw [h, compRG_edgeRev_apply, N.edgeOf_edgeRev]

private theorem isOuterplane_restrictEdges_aux :
    ∀ n : ℕ, ∀ (M : RibbonGraph.{u}) (f₀ : M.Face) (P : M.Edge → Prop) [DecidablePred P],
      M.edgeCount = n → M.IsOuterplaneAt f₀ → (M.restrictEdges P).IsConnected →
      (M.restrictEdges P).IsOuterplane := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M f₀ P _ hE_eq hM hconn
    classical
    by_cases hP : ∀ e : M.Edge, P e
    · exact isOuterplane_restrictEdges_all hM.isOuterplane hP
    · push Not at hP
      obtain ⟨e₀, he₀⟩ := hP
      obtain ⟨d₀', rfl⟩ := M.edgeOf_surjective e₀
      obtain ⟨z₀⟩ := ((M.restrictEdges P).isConnected_iff.mp hconn).1
      have hz_ne1 : z₀.1 ≠ d₀' := fun h ↦ he₀ (h ▸ z₀.2)
      have hz_ne2 : z₀.1 ≠ M.edgeRev d₀' := fun h ↦ he₀ (M.edgeOf_edgeRev d₀' ▸ h ▸ z₀.2)
      have hzr_ne1 : M.edgeRev z₀.1 ≠ d₀' :=
        fun h ↦ he₀ (by rw [← h, M.edgeOf_edgeRev]; exact z₀.2)
      have hzr_ne2 : M.edgeRev z₀.1 ≠ M.edgeRev d₀' :=
        fun h ↦ hz_ne1 (M.edgeRev.injective h)
      have h4 : ({z₀.1, M.edgeRev z₀.1, d₀', M.edgeRev d₀'} : Finset M.D).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [(M.edgeRev_ne z₀.1).symm, (M.edgeRev_ne d₀').symm, hz_ne1, hz_ne2,
            hzr_ne1, hzr_ne2]
      have hE2 : 2 ≤ M.edgeCount := by
        have hle : 4 ≤ Fintype.card M.D := h4 ▸ Finset.card_le_univ _
        have := M.two_mul_edgeCount; omega
      let d₀ : M.D :=
        if M.rot d₀' = d₀' then d₀'
        else if M.rot (M.edgeRev d₀') = M.edgeRev d₀' then M.edgeRev d₀'
        else d₀'
      have hd₀_not : ¬ P (M.edgeOf d₀) := by
        dsimp only [d₀]; split_ifs
        · exact he₀
        · rwa [M.edgeOf_edgeRev]
        · exact he₀
      let N := M.deleteEdge d₀
      have hN_lt : N.edgeCount < n := by
        have := M.edgeCount_deleteEdge_add_one d₀; dsimp only [N]; omega
      let P₁ := liftDeleteEdgePred d₀ P
      let e₁ : (M.restrictEdges P).Iso (N.restrictEdges P₁) :=
        restrictDeleteIso d₀ P hd₀_not P₁ fun _ ↦ Iff.rfl
      have hconn1 : (N.restrictEdges P₁).IsConnected := e₁.isConnected_iff.mp hconn
      by_cases hrot1 : M.rot d₀ = d₀
      · obtain ⟨f₀', hN, _⟩ := hM.isOuterplaneAt_deleteEdge_of_rot_eq hE2 hrot1
        exact e₁.isOuterplane_iff.mpr (ih N.edgeCount hN_lt N f₀' P₁ rfl hN hconn1)
      · have hrot2 : M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀ := by
          dsimp only [d₀] at hrot1 ⊢; split_ifs at hrot1 ⊢ with h1 h2
          · exact absurd h1 hrot1
          · rw [M.edgeRev_apply_apply]; exact h1
          · exact h2
        by_cases hface : M.faceOf d₀ = M.faceOf (M.edgeRev d₀)
        · obtain ⟨z₁⟩ := ((N.restrictEdges P₁).isConnected_iff.mp hconn1).1
          let c := N.componentOf z₁.1
          have hc : ∀ x : (N.restrictEdges P₁).D, N.componentOf x.1 = c :=
            fun x ↦ componentOf_const_of_isConnected_restrictEdges hconn1 z₁ x
          let K := compRG N c; let PK := liftCompRGPred c P₁
          let e₂ : (N.restrictEdges P₁).Iso (K.restrictEdges PK) :=
            restrictCompIso c hc PK fun _ ↦ Iff.rfl
          have hconnK : (K.restrictEdges PK).IsConnected := e₂.isConnected_iff.mp hconn1
          obtain ⟨fK, hK⟩ := exists_isOuterplaneAt_compRG_bridge hM hE2 hface hrot1 hrot2 c
          have hK_lt : K.edgeCount < n := by
            have hle : Fintype.card K.D ≤ Fintype.card N.D :=
              Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            have := K.two_mul_edgeCount; have := N.two_mul_edgeCount; omega
          exact e₁.isOuterplane_iff.mpr (e₂.isOuterplane_iff.mpr
            (ih K.edgeCount hK_lt K fK PK rfl hK hconnK))
        · obtain ⟨f₀', hN, _⟩ := hM.isOuterplaneAt_deleteEdge_of_faceOf_ne hE2 hface hrot1 hrot2
          exact e₁.isOuterplane_iff.mpr (ih N.edgeCount hN_lt N f₀' P₁ rfl hN hconn1)

/-- **Outerplanarity of connected edge-restrictions**: every connected edge-restriction
`M.restrictEdges P` of an outerplane ribbon graph `(M, f₀)` is itself outerplane. -/
theorem IsOuterplaneAt.isOuterplane_restrictEdges {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) (P : M.Edge → Prop) [DecidablePred P]
    (hconn : (M.restrictEdges P).IsConnected) : (M.restrictEdges P).IsOuterplane :=
  isOuterplane_restrictEdges_aux M.edgeCount M f₀ P rfl hM hconn

/-- **Outerplanarity of connected edge-restrictions**: every connected edge-restriction
`M.restrictEdges P` of an outerplane ribbon graph `M` is itself outerplane. -/
theorem IsOuterplane.isOuterplane_restrictEdges {M : RibbonGraph.{u}}
    (hM : M.IsOuterplane) (P : M.Edge → Prop) [DecidablePred P]
    (hconn : (M.restrictEdges P).IsConnected) : (M.restrictEdges P).IsOuterplane :=
  let ⟨_, hf₀⟩ := M.isOuterplane_iff_exists_isOuterplaneAt.mp hM
  hf₀.isOuterplane_restrictEdges P hconn

end OuterplaneRestrictEdges

end PaperLib.RibbonGraph
