module

public import PaperLib.Geometry.Incidence.CosetGeometry.CGroup

/-!
# From Regular Hypertopes to C-Groups

This module establishes the converse of Tits's theorem (`thm:regular-hypertope-cgroup`): every
residually connected incidence geometry of finite rank is gallery-connected, the automorphism group
of a finite-rank regular hypertope acts sharply transitively on chambers, the distinguished
involutions `(ρ_i)_{i ∈ I}` fixing `C₀ \ {c_i}` form a C-group satisfying `SatisfiesFT`,
and left multiplication induces `G ≃* Aut(Γ(C))`.

## Main declarations

* `IncidenceGeometry.ChamberAdj`, `IncidenceGeometry.IsGalleryConnected`,
  `IncidenceGeometry.IsResiduallyConnected.isGalleryConnected`: chamber adjacency and gallery
  connectivity from residual connectivity in finite rank.
* `IncidenceGeometry.IsRegularHypertope.aut_mulAction_regular`: sharp transitivity of `Γ.Aut`
  on chambers.
* `IncidenceGeometry.IsRegularHypertope.distinguishedInvolution`: distinguished involutions
  `ρ_i` of a regular hypertope with respect to a base chamber `C₀`.
* `IncidenceGeometry.IsRegularHypertope.toCGroup`,
  `IncidenceGeometry.IsRegularHypertope.toCGroup_parabolic_compl`,
  `IncidenceGeometry.IsRegularHypertope.toCGroupEquiv`,
  `IncidenceGeometry.IsRegularHypertope.toCGroup_satisfiesFT`: the C-group `(Γ.Aut, (ρ_i))`,
  its parabolic stabilizer characterization, canonical isomorphism `Γ(Γ.Aut) ≃ Γ`, and
  verification of `SatisfiesFT`.
* `CGroup.leftActionMulEquiv`: canonical isomorphism `G ≃* Γ(C).Aut` for any C-group
  satisfying `SatisfiesFT`.

## Source correspondence

* Chamber adjacency, gallery connectivity, sharp transitivity, and distinguished involutions
  (`prop:cg-sharp-transitivity`): `IncidenceGeometry.ChamberAdj`,
  `IncidenceGeometry.IsResiduallyConnected.isGalleryConnected`,
  `IncidenceGeometry.IsRegularHypertope.aut_mulAction_regular`,
  `IncidenceGeometry.IsRegularHypertope.distinguishedInvolution`.
* From regular hypertopes to C-groups (`thm:regular-hypertope-cgroup`):
  `IncidenceGeometry.IsRegularHypertope.toCGroup`,
  `IncidenceGeometry.IsRegularHypertope.toCGroup_parabolic_compl`,
  `IncidenceGeometry.IsRegularHypertope.toCGroupEquiv`,
  `IncidenceGeometry.IsRegularHypertope.toCGroup_satisfiesFT`, `CGroup.leftActionMulEquiv`.
-/

public section

open scoped Pointwise

namespace PaperLib.DiagramGeometry

section HypertopeToCGroup

namespace IncidenceGeometry

variable (Γ : IncidenceGeometry)

/-- Two chambers `C₁` and `C₂` of `Γ` are **adjacent** if they coincide outside a single
type `i`. -/
@[expose] def ChamberAdj (C₁ C₂ : Set Γ.Element) : Prop :=
  Γ.IsChamber C₁ ∧ Γ.IsChamber C₂ ∧
    ∃ i : Γ.TypeIdx, {x ∈ C₁ | Γ.type x ≠ i} = {x ∈ C₂ | Γ.type x ≠ i}

/-- Unfolding characterization of `Γ.ChamberAdj`. -/
theorem chamberAdj_iff (C₁ C₂ : Set Γ.Element) :
    Γ.ChamberAdj C₁ C₂ ↔
      Γ.IsChamber C₁ ∧ Γ.IsChamber C₂ ∧
        ∃ i : Γ.TypeIdx, {x ∈ C₁ | Γ.type x ≠ i} = {x ∈ C₂ | Γ.type x ≠ i} :=
  Iff.rfl

/-- `Γ.ChamberAdj` is symmetric. -/
theorem chamberAdj_symm : Std.Symm Γ.ChamberAdj where
  symm _ _ := fun ⟨h₁, h₂, i, hi⟩ ↦ ⟨h₂, h₁, i, hi.symm⟩

/-- `Γ` is **gallery-connected** if it possesses at least one chamber and any two chambers are
joined by a finite sequence of adjacent chambers. -/
@[expose] def IsGalleryConnected : Prop :=
  (∃ C : Set Γ.Element, Γ.IsChamber C) ∧
    ∀ C₁ C₂ : Set Γ.Element, Γ.IsChamber C₁ → Γ.IsChamber C₂ →
      Relation.ReflTransGen Γ.ChamberAdj C₁ C₂

/-- Unfolding characterization of `Γ.IsGalleryConnected`. -/
theorem isGalleryConnected_iff :
    Γ.IsGalleryConnected ↔
      (∃ C : Set Γ.Element, Γ.IsChamber C) ∧
        ∀ C₁ C₂ : Set Γ.Element, Γ.IsChamber C₁ → Γ.IsChamber C₂ →
          Relation.ReflTransGen Γ.ChamberAdj C₁ C₂ :=
  Iff.rfl

private lemma isResiduallyConnected_residue {Γ : IncidenceGeometry}
    (hrc : Γ.IsResiduallyConnected) {F : Set Γ.Element} (hF : Γ.IsFlag F) :
    (Γ.residue F).IsResiduallyConnected := by
  intro G hG
  set F' : Set Γ.Element := F ∪ Subtype.val '' G
  have hF' : Γ.IsFlag F' := by
    intro x hx y hy hne
    rcases hx with hxF | ⟨x', hx', hxx⟩ <;> rcases hy with hyF | ⟨y', hy', hyy⟩
    · exact hF hxF hyF hne
    · subst hyy
      exact Γ.inc_symm (y'.2.2 x hxF)
    · subst hxx
      exact x'.2.2 y hyF
    · subst hxx hyy
      exact hG ‹_› ‹_› (fun h ↦ hne (congrArg Subtype.val h))
  let e : (Γ.residue F').Equiv ((Γ.residue F).residue G) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, fun hxF ↦ x.2.1 (Or.inl hxF),
            fun y hyF ↦ x.2.2 y (Or.inl hyF)⟩,
            fun hxG ↦ x.2.1 (Or.inr ⟨_, hxG, rfl⟩),
            fun y hyG ↦ x.2.2 y.1 (Or.inr ⟨y, hyG, rfl⟩)⟩
          invFun := fun y ↦ ⟨y.1.1, by
            rintro (hxF | ⟨x', hxG, hxx⟩)
            · exact y.1.2.1 hxF
            · exact y.2.1 ((Subtype.ext hxx) ▸ hxG), by
            rintro z (hzF | ⟨z', hzG, hzz⟩)
            · exact y.1.2.2 z hzF
            · exact hzz ▸ y.2.2 z' hzG⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      typeEquiv :=
        { toFun := fun i ↦ ⟨⟨i.1, fun ⟨y, hyF, hyi⟩ ↦ i.2 ⟨y, Or.inl hyF, hyi⟩⟩,
            fun ⟨y, hyG, hyi⟩ ↦ i.2 ⟨y.1, Or.inr ⟨y, hyG, rfl⟩, Subtype.ext_iff.mp hyi⟩⟩
          invFun := fun j ↦ ⟨j.1.1, by
            rintro ⟨z, (hzF | ⟨z', hzG, rfl⟩), hzj⟩
            · exact j.1.2 ⟨z, hzF, hzj⟩
            · exact j.2 ⟨z', hzG, Subtype.ext hzj⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      type_apply := fun _ ↦ rfl
      inc_iff := Iff.rfl }
  have h1 := hrc F' hF'
  refine ⟨fun ⟨i⟩ ↦ ⟨e (h1.1 ⟨e.typeEquiv.symm i⟩).some⟩, fun hnt ↦ fun u v ↦ ?_⟩
  have hnt' : Nontrivial (Γ.residue F').TypeIdx := e.typeEquiv.symm.injective.nontrivial
  obtain ⟨w⟩ := h1.2 hnt' (e.symm u) (e.symm v)
  exact ⟨(w.map e.incidenceGraphIso.toHom).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

private lemma residue_singleton_chamber {Γ : IncidenceGeometry} {C : Set Γ.Element}
    (hC : Γ.IsChamber C) {z : Γ.Element} (hzC : z ∈ C) :
    (Γ.residue {z}).IsChamber
      {x : (Γ.residue {z}).Element | x.1 ∈ C} := by
  rw [isChamber_iff]
  refine ⟨fun x hx y hy hne ↦ hC.isFlag hx hy (Subtype.coe_ne_coe.mpr hne),
    Set.eq_univ_of_forall fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨y, hyC, hty⟩ := hC.exists_mem_type i
  have hyz : y ≠ z := fun h ↦ hi ⟨z, rfl, h ▸ hty⟩
  exact ⟨⟨y, hyz, fun w hw ↦ hw ▸ hC.isFlag hyC hzC hyz⟩, hyC, Subtype.ext hty⟩

private lemma chamberReachable_of_isResiduallyConnected :
    ∀ (n : ℕ) (Γ : IncidenceGeometry) [Fintype Γ.TypeIdx],
      Fintype.card Γ.TypeIdx = n → Γ.IsResiduallyConnected →
        ∀ C₁ C₂ : Set Γ.Element, Γ.IsChamber C₁ → Γ.IsChamber C₂ →
          Relation.ReflTransGen Γ.ChamberAdj C₁ C₂ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ _ hcard hrc C₁ C₂ hC₁ hC₂
    by_cases hn0 : n = 0
    · subst hn0
      have hEmpty : IsEmpty Γ.TypeIdx := Fintype.card_eq_zero_iff.mp hcard
      have h12 : C₁ = C₂ := by
        ext x
        exact hEmpty.elim (Γ.type x)
      subst h12
      exact Relation.ReflTransGen.refl
    · have hne_ty : Nonempty Γ.TypeIdx := Fintype.card_pos_iff.mp (hcard ▸ Nat.pos_of_ne_zero hn0)
      by_cases hn1 : n = 1
      · obtain ⟨i₀⟩ := hne_ty
        have hUniq : Unique Γ.TypeIdx :=
          (Fintype.card_eq_one_iff_nonempty_unique.mp (hcard ▸ hn1)).some
        refine Relation.ReflTransGen.single ⟨hC₁, hC₂, i₀, ?_⟩
        ext x
        simp [hUniq.uniq (Γ.type x), hUniq.uniq i₀]
      · have hnt : Nontrivial Γ.TypeIdx :=
          Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hlift : ∀ {z : Γ.Element} {D₁ D₂ : Set Γ.Element},
            Γ.IsChamber D₁ → Γ.IsChamber D₂ → z ∈ D₁ → z ∈ D₂ →
              Relation.ReflTransGen Γ.ChamberAdj D₁ D₂ := by
          intro z D₁ D₂ hD₁ hD₂ hz₁ hz₂
          have hsub_eq : (Γ.residue {z}).TypeIdx ≃ {i : Γ.TypeIdx // i ≠ Γ.type z} :=
            { toFun := fun ⟨i, hi⟩ ↦ ⟨i, fun h ↦ hi ⟨z, rfl, h.symm⟩⟩
              invFun := fun ⟨i, hi⟩ ↦ ⟨i, fun ⟨w, hw, hwi⟩ ↦ hi (hw ▸ hwi.symm)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let hfin_res : Fintype (Γ.residue {z}).TypeIdx :=
            Fintype.ofEquiv {i : Γ.TypeIdx // i ≠ Γ.type z} hsub_eq.symm
          have hcard_ne : Fintype.card {i : Γ.TypeIdx // i ≠ Γ.type z} = n - 1 := by
            have heq_erase : {i : Γ.TypeIdx // i ≠ Γ.type z} ≃
                (Finset.univ.erase (Γ.type z) : Finset Γ.TypeIdx) :=
              { toFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [Fintype.card_congr heq_erase, Fintype.card_coe,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
          have hcard_res : Fintype.card (Γ.residue {z}).TypeIdx = n - 1 := by
            rw [Fintype.card_congr hsub_eq, hcard_ne]
          have hrc_res := IncidenceGeometry.isResiduallyConnected_residue hrc (Γ.isFlag_singleton z)
          have hreach := @ih (n - 1) (by omega) (Γ.residue {z}) hfin_res hcard_res hrc_res
            {x | x.1 ∈ D₁} {x | x.1 ∈ D₂}
            (IncidenceGeometry.residue_singleton_chamber hD₁ hz₁)
            (IncidenceGeometry.residue_singleton_chamber hD₂ hz₂)
          have hinj : ∀ {A : Set (Γ.residue {z}).Element},
              (Γ.residue {z}).IsChamber A →
                Γ.IsChamber (insert z (Subtype.val '' A)) := by
            intro A hA
            rw [isChamber_iff]
            refine ⟨isFlag_insert.mpr ⟨fun x hx y hy hne ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
            · obtain ⟨x', hx', rfl⟩ := hx
              obtain ⟨y', hy', rfl⟩ := hy
              exact hA.isFlag hx' hy' (fun h ↦ hne (congrArg Subtype.val h))
            · obtain ⟨y', hy', rfl⟩ := hy
              exact Γ.inc_symm (y'.2.2 z rfl)
            · rw [Set.image_insert_eq]
              refine Set.eq_univ_of_forall fun i ↦ ?_
              rcases eq_or_ne i (Γ.type z) with rfl | hne
              · exact Set.mem_insert _ _
              · have hi : i ∉ Γ.type '' ({z} : Set Γ.Element) :=
                  fun ⟨w, hw, hwi⟩ ↦ hne (hw ▸ hwi.symm)
                obtain ⟨x, hxA, hxi⟩ := hA.exists_mem_type ⟨i, hi⟩
                exact Set.mem_insert_of_mem _ ⟨x.1, ⟨x, hxA, rfl⟩, Subtype.ext_iff.mp hxi⟩
          have heq_ins : ∀ {D : Set Γ.Element}, Γ.IsChamber D → z ∈ D →
              insert z (Subtype.val '' {x : (Γ.residue {z}).Element | x.1 ∈ D}) = D := by
            intro D hD hzD
            refine Set.Subset.antisymm (Set.insert_subset hzD ?_) (fun y hyD ↦ ?_)
            · rintro _ ⟨x, hxD, rfl⟩
              exact hxD
            · rcases eq_or_ne y z with rfl | hyz
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _
                  ⟨⟨y, hyz, fun w hw ↦ hw ▸ hD.isFlag hyD hzD hyz⟩, hyD, rfl⟩
          have hadj_step : ∀ {B₁ B₂ : Set (Γ.residue {z}).Element},
              (Γ.residue {z}).ChamberAdj B₁ B₂ →
                Γ.ChamberAdj (insert z (Subtype.val '' B₁)) (insert z (Subtype.val '' B₂)) := by
            rintro B₁ B₂ ⟨hB₁, hB₂, ⟨i, hi⟩, hBi⟩
            refine ⟨hinj hB₁, hinj hB₂, i, ?_⟩
            ext y
            simp only [Set.mem_insert_iff, Set.mem_image]
            constructor
            · rintro ⟨rfl | ⟨y', hy', rfl⟩, hyi⟩
              · exact ⟨Or.inl rfl, hyi⟩
              · have hy2 : y' ∈ {x ∈ B₂ | (Γ.residue {z}).type x ≠ ⟨i, hi⟩} :=
                  hBi ▸ ⟨hy', fun h ↦ hyi (Subtype.ext_iff.mp h)⟩
                exact ⟨Or.inr ⟨y', hy2.1, rfl⟩, hyi⟩
            · rintro ⟨rfl | ⟨y', hy', rfl⟩, hyi⟩
              · exact ⟨Or.inl rfl, hyi⟩
              · have hy1 : y' ∈ {x ∈ B₁ | (Γ.residue {z}).type x ≠ ⟨i, hi⟩} :=
                  hBi.symm ▸ ⟨hy', fun h ↦ hyi (Subtype.ext_iff.mp h)⟩
                exact ⟨Or.inr ⟨y', hy1.1, rfl⟩, hyi⟩
          have hwalk : ∀ {A₁ A₂ : Set (Γ.residue {z}).Element},
              Relation.ReflTransGen (Γ.residue {z}).ChamberAdj A₁ A₂ →
                Relation.ReflTransGen Γ.ChamberAdj
                  (insert z (Subtype.val '' A₁)) (insert z (Subtype.val '' A₂)) := by
            intro A₁ A₂ hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hadj2 ih2 =>
              exact ih2.trans (Relation.ReflTransGen.single (hadj_step hadj2))
          have hres := hwalk hreach
          rwa [heq_ins hD₁ hz₁, heq_ins hD₂ hz₂] at hres
        obtain ⟨i₀⟩ := hne_ty
        obtain ⟨x₁, hx₁, _⟩ := hC₁.exists_mem_type i₀
        obtain ⟨x₂, hx₂, _⟩ := hC₂.exists_mem_type i₀
        have hnt0 : Nontrivial (Γ.residue ∅).TypeIdx :=
          ⟨⟨⟨i₀, by simp⟩, ⟨Classical.choose (exists_ne i₀), by simp⟩,
            fun h ↦ (Classical.choose_spec (exists_ne i₀)) (Subtype.ext_iff.mp h).symm⟩⟩
        obtain ⟨w⟩ := (hrc ∅ Γ.isFlag_empty).2 hnt0
          ⟨x₁, by simp, by simp⟩ ⟨x₂, by simp, by simp⟩
        have hwalk_empty : ∀ {u v : (Γ.residue ∅).Element}
            (p : (Γ.residue ∅).incidenceGraph.Walk u v)
            {D₁ D₂ : Set Γ.Element}, Γ.IsChamber D₁ → Γ.IsChamber D₂ → u.1 ∈ D₁ → v.1 ∈ D₂ →
              Relation.ReflTransGen Γ.ChamberAdj D₁ D₂ := by
          intro u v p
          induction p with
          | nil =>
            intro D₁ D₂ hD₁ hD₂ hu vd
            exact hlift hD₁ hD₂ hu vd
          | @cons u v w hadj p ih =>
            intro D₁ D₂ hD₁ hD₂ hu hw
            have hflag2 : Γ.IsFlag {u.1, v.1} := by
              intro a ha b hb hab
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · exact hadj.2
              · exact Γ.inc_symm hadj.2
              · exact absurd rfl hab
            obtain ⟨D, hD, hsubD⟩ :=
              (Γ.isChamberComplete_iff_exists_chamber.mp hrc.isChamberComplete) {u.1, v.1} hflag2
            have huD : u.1 ∈ D := hsubD (Set.mem_insert _ _)
            have hvD : v.1 ∈ D := hsubD (Set.mem_insert_of_mem _ rfl)
            exact (hlift hD₁ hD hu huD).trans (ih hD hD₂ hvD hw)
        exact hwalk_empty w hC₁ hC₂ hx₁ hx₂

/-- Every residually connected incidence geometry over a finite type set is gallery-connected
(`prop:cg-residual-connectivity`(3)). -/
theorem IsResiduallyConnected.isGalleryConnected [Finite Γ.TypeIdx]
    (hrc : Γ.IsResiduallyConnected) : Γ.IsGalleryConnected := by
  classical
  let hfin := Fintype.ofFinite Γ.TypeIdx
  refine ⟨?_, IncidenceGeometry.chamberReachable_of_isResiduallyConnected
    (Fintype.card Γ.TypeIdx) Γ rfl hrc⟩
  exact (Γ.isChamberComplete_iff_exists_chamber.mp hrc.isChamberComplete) ∅ Γ.isFlag_empty |>.imp
    fun C hC ↦ hC.1

variable {Γ}

/-- In a regular hypertope over a finite type set, `Γ.Aut` acts sharply transitively on chambers
(`prop:cg-sharp-transitivity`(1)). -/
theorem IsRegularHypertope.aut_mulAction_regular [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₁ C₂ : Set Γ.Element)
    (hC₁ : Γ.IsChamber C₁) (hC₂ : Γ.IsChamber C₂) :
    ∃! φ : Γ.Aut, φ '' C₁ = C₂ := by
  have hty : Γ.type '' C₁ = Γ.type '' C₂ := hC₁.2.trans hC₂.2.symm
  obtain ⟨φ₀, hφ₀⟩ := h.2.2.2 C₁ C₂ hC₁.isFlag hC₂.isFlag hty
  refine ⟨φ₀, hφ₀, fun φ₁ hφ₁ ↦ ?_⟩
  set ψ : Γ.Aut := φ₀⁻¹ * φ₁
  have hψC₁ : ψ '' C₁ = C₁ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 : φ₁ y ∈ C₂ := hφ₁ ▸ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hz1⟩ := (hφ₀ ▸ hy1 : φ₁ y ∈ φ₀ '' C₁)
      have hxz : φ₀⁻¹ (φ₁ y) = z := (φ₀.toEquiv.symm_apply_eq).mpr hz1.symm
      exact hxz ▸ hz
    · intro hx
      have hx2 : φ₀ x ∈ C₂ := hφ₀ ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hy0⟩ := (hφ₁ ▸ hx2 : φ₀ x ∈ φ₁ '' C₁)
      refine ⟨y, hy, ?_⟩
      change φ₀⁻¹ (φ₁ y) = x
      exact (φ₀.toEquiv.symm_apply_eq).mpr hy0
  have hfix_on : ∀ C : Set Γ.Element, Γ.IsChamber C → ψ '' C = C → ∀ x ∈ C, ψ x = x := by
    intro C hC hψC x hx
    exact hC.isFlag.injOn_type (hψC ▸ ⟨x, hx, rfl⟩) hx (ψ.type_apply x)
  have hfix_all : ∀ C : Set Γ.Element, Γ.IsChamber C → ψ '' C = C := by
    intro C hC
    have hgal := h.2.2.1.isGalleryConnected.2 C₁ C hC₁ hC
    induction hgal with
    | refl => exact hψC₁
    | @tail D₁ D₂ _ hadj ih =>
      rcases hadj with ⟨hD₁, hD₂, i, hDi⟩
      have hψD₁ : ψ '' D₁ = D₁ := ih hD₁
      rcases eq_or_ne D₁ D₂ with rfl | hne
      · exact hψD₁
      · set P : Set Γ.Element := {x ∈ D₁ | Γ.type x ≠ i}
        have hP : Γ.IsPanel P := by
          rw [isPanel_iff]
          refine ⟨hD₁.isFlag.subset (Set.sep_subset _ _), i, ?_⟩
          ext j
          simp only [Set.mem_image, Set.mem_sep_iff, Set.mem_compl_iff, Set.mem_singleton_iff, P]
          constructor
          · rintro ⟨x, ⟨_, hxi⟩, rfl⟩
            exact hxi
          · intro hj
            obtain ⟨x, hxD, rfl⟩ := hD₁.exists_mem_type j
            exact ⟨x, ⟨hxD, hj⟩, rfl⟩
        have hPD₁ : P ⊆ D₁ := Set.sep_subset _ _
        have hPD₂ : P ⊆ D₂ := by
          intro x hx
          have hx2 : x ∈ {x ∈ D₂ | Γ.type x ≠ i} := hDi ▸ hx
          exact hx2.1
        have hψP : ψ '' P = P := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨hψD₁ ▸ ⟨y, hy.1, rfl⟩, by simpa using hy.2⟩
          · intro hx
            exact ⟨x, hx, hfix_on D₁ hD₁ hψD₁ x hx.1⟩
        have hψD₂_mem : ψ '' D₂ ∈ {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} :=
          ⟨ψ.isChamber_image.mpr hD₂, hψP ▸ Set.image_mono hPD₂⟩
        have hthin := h.2.1 P hP
        by_contra hne_img
        have hne_img1 : ψ '' D₂ ≠ D₁ := by
          intro heq
          have hinj : D₂ = D₁ := by
            ext x
            constructor
            · intro hx2
              have hx1 : ψ x ∈ D₁ := heq ▸ ⟨x, hx2, rfl⟩
              have hfx := hfix_on D₁ hD₁ hψD₁ (ψ x) hx1
              exact (ψ.toEquiv.injective hfx) ▸ hx1
            · intro hx1
              have hfx := hfix_on D₁ hD₁ hψD₁ x hx1
              have hx_img : ψ x ∈ ψ '' D₂ := by
                rw [heq, hfx]
                exact hx1
              obtain ⟨y, hy2, hyx⟩ := hx_img
              exact (ψ.toEquiv.injective hyx) ▸ hy2
          exact hne hinj.symm
        have hsub3 : {D₁, D₂, ψ '' D₂} ⊆ {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} := by
          rintro C (rfl | rfl | rfl)
          · exact ⟨hD₁, hPD₁⟩
          · exact ⟨hD₂, hPD₂⟩
          · exact hψD₂_mem
        have hle3 : ({D₁, D₂, ψ '' D₂} : Set (Set Γ.Element)).encard ≤ 2 :=
          hthin ▸ Set.encard_le_encard hsub3
        have hcard3 : ({D₁, D₂, ψ '' D₂} : Set (Set Γ.Element)).encard = 3 := by
          rw [Set.encard_insert_of_notMem, Set.encard_pair (Ne.symm hne_img)]
          · exact (by decide : (2 : ℕ∞) + 1 = 3)
          · rintro (h1 | h1)
            · exact hne h1
            · exact hne_img1.symm h1
        have hbad : (3 : ℕ∞) ≤ 2 := hcard3 ▸ hle3
        exact absurd hbad (by decide)
  have hψ_one : ψ = 1 := by
    ext x
    obtain ⟨C, hC, hxC⟩ :=
      (Γ.isChamberComplete_iff_exists_chamber.mp h.1) {x} (Γ.isFlag_singleton x)
    exact hfix_on C hC (hfix_all C hC) x (hxC rfl)
  exact (inv_mul_eq_one.mp hψ_one).symm

/-- For a regular hypertope `Γ` with base chamber `C₀` and type `i`,
`h.distinguishedInvolution C₀ hC₀ i` is the unique automorphism mapping `C₀` to its unique
`i`-adjacent partner chamber `C₀^i ≠ C₀` (`prop:cg-sharp-transitivity`(2)). -/
@[expose] noncomputable def IsRegularHypertope.distinguishedInvolution [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (i : Γ.TypeIdx) : Γ.Aut := by
  classical
  set P : Set Γ.Element := {x ∈ C₀ | Γ.type x ≠ i}
  have hP : Γ.IsPanel P := by
    rw [isPanel_iff]
    refine ⟨hC₀.isFlag.subset (Set.sep_subset _ _), i, ?_⟩
    ext j
    simp only [Set.mem_image, Set.mem_sep_iff, Set.mem_compl_iff, Set.mem_singleton_iff, P]
    refine ⟨fun ⟨x, ⟨_, hxi⟩, hxj⟩ ↦ hxj ▸ hxi, fun hj ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hC₀.exists_mem_type j
    exact ⟨x, ⟨hx, hj⟩, rfl⟩
  have hcard1 : ({C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} \ {C₀}).encard = 1 := by
    have hmem0 : C₀ ∈ {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} := ⟨hC₀, Set.sep_subset _ _⟩
    have hdiff := Set.encard_sdiff_singleton_add_one hmem0
    rw [h.2.1 P hP] at hdiff
    exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) hdiff
  have hex := Set.encard_eq_one.mp hcard1
  set C' : Set Γ.Element := hex.choose
  have hC'_chamber : Γ.IsChamber C' :=
    (hex.choose_spec ▸ (Set.mem_singleton C' : C' ∈ ({C'} : Set _))).1.1
  exact (h.aut_mulAction_regular C₀ C' hC₀ hC'_chamber).choose

private lemma distinguishedInvolution_spec [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (i : Γ.TypeIdx) :
    ∃ C' : Set Γ.Element, Γ.IsChamber C' ∧ C' ≠ C₀ ∧
      {x ∈ C₀ | Γ.type x ≠ i} ⊆ C' ∧
      (∀ D : Set Γ.Element, Γ.IsChamber D → {x ∈ C₀ | Γ.type x ≠ i} ⊆ D → D = C₀ ∨ D = C') ∧
      h.distinguishedInvolution C₀ hC₀ i '' C₀ = C' := by
  classical
  set P : Set Γ.Element := {x ∈ C₀ | Γ.type x ≠ i}
  have hP : Γ.IsPanel P := by
    rw [isPanel_iff]
    refine ⟨hC₀.isFlag.subset (Set.sep_subset _ _), i, ?_⟩
    ext j
    simp only [Set.mem_image, Set.mem_sep_iff, Set.mem_compl_iff, Set.mem_singleton_iff, P]
    refine ⟨fun ⟨x, ⟨_, hxi⟩, hxj⟩ ↦ hxj ▸ hxi, fun hj ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hC₀.exists_mem_type j
    exact ⟨x, ⟨hx, hj⟩, rfl⟩
  have hcard1 : ({C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} \ {C₀}).encard = 1 := by
    have hmem0 : C₀ ∈ {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} := ⟨hC₀, Set.sep_subset _ _⟩
    have hdiff := Set.encard_sdiff_singleton_add_one hmem0
    rw [h.2.1 P hP] at hdiff
    exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) hdiff
  have hex := Set.encard_eq_one.mp hcard1
  set C' : Set Γ.Element := hex.choose
  have hmem' : C' ∈ {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C} \ {C₀} :=
    hex.choose_spec ▸ Set.mem_singleton C'
  refine ⟨C', hmem'.1.1, hmem'.2, hmem'.1.2, fun D hD hPD ↦ ?_, ?_⟩
  · by_cases hDC₀ : D = C₀
    · exact Or.inl hDC₀
    · have hDmem : D ∈ ({C'} : Set (Set Γ.Element)) := hex.choose_spec ▸ ⟨⟨hD, hPD⟩, hDC₀⟩
      exact Or.inr hDmem
  · exact (h.aut_mulAction_regular C₀ C' hC₀ hmem'.1.1).choose_spec.1

/-- Every distinguished involution is nontrivial (`prop:cg-sharp-transitivity`(2)). -/
theorem IsRegularHypertope.distinguishedInvolution_ne_one [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (i : Γ.TypeIdx) : h.distinguishedInvolution C₀ hC₀ i ≠ 1 := by
  obtain ⟨C', _, hne, _, _, himg⟩ :=
    IncidenceGeometry.distinguishedInvolution_spec h C₀ hC₀ i
  intro h1
  rw [h1] at himg
  have himg1 : (1 : Γ.Aut) '' C₀ = C₀ := by ext x; simp [Aut.one_apply]
  exact hne (himg.symm.trans himg1)

/-- Every distinguished involution fixes all elements of `C₀` of type `≠ i`
(`prop:cg-sharp-transitivity`(2)). -/
theorem IsRegularHypertope.distinguishedInvolution_fix [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (i : Γ.TypeIdx) {x : Γ.Element} (hx : x ∈ C₀) (hxi : Γ.type x ≠ i) :
    h.distinguishedInvolution C₀ hC₀ i x = x := by
  obtain ⟨C', hC', _, hPC', _, himg⟩ :=
    IncidenceGeometry.distinguishedInvolution_spec h C₀ hC₀ i
  have hxC' : x ∈ C' := hPC' ⟨hx, hxi⟩
  have hrxC' : h.distinguishedInvolution C₀ hC₀ i x ∈ C' := himg ▸ ⟨x, hx, rfl⟩
  exact hC'.isFlag.injOn_type hrxC' hxC' ((h.distinguishedInvolution C₀ hC₀ i).type_apply x)

/-- Every distinguished involution has order `2` (`prop:cg-sharp-transitivity`(2)). -/
theorem IsRegularHypertope.distinguishedInvolution_sq [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (i : Γ.TypeIdx) :
    h.distinguishedInvolution C₀ hC₀ i * h.distinguishedInvolution C₀ hC₀ i = 1 := by
  set ρ := h.distinguishedInvolution C₀ hC₀ i
  obtain ⟨C', hC', hne, hPC', huniv, himg⟩ :=
    IncidenceGeometry.distinguishedInvolution_spec h C₀ hC₀ i
  have hP_img : {x ∈ C₀ | Γ.type x ≠ i} ⊆ ρ '' C' := by
    intro x hx
    refine ⟨x, hPC' hx, h.distinguishedInvolution_fix C₀ hC₀ i hx.1 hx.2⟩
  rcases huniv (ρ '' C') (ρ.isChamber_image.mpr hC') hP_img with h0 | h1
  · have hcomp : (ρ * ρ) '' C₀ = C₀ := by
      ext y
      simp only [Set.mem_image, Aut.mul_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact h0 ▸ ⟨ρ x, himg ▸ ⟨x, hx, rfl⟩, rfl⟩
      · intro hy
        obtain ⟨z, hzC', rfl⟩ := h0 ▸ hy
        obtain ⟨x, hxC₀, rfl⟩ := himg ▸ hzC'
        exact ⟨x, hxC₀, rfl⟩
    have hid : (1 : Γ.Aut) '' C₀ = C₀ := by ext x; simp [Aut.one_apply]
    exact (h.aut_mulAction_regular C₀ C₀ hC₀ hC₀).unique hcomp hid
  · exact absurd (ρ.toEquiv.injective.image_injective (h1.trans himg.symm)) hne

private lemma stabilizer_eq_closure_compl [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (J : Set Γ.TypeIdx) :
    ({φ : Γ.Aut | ∀ x ∈ C₀, Γ.type x ∈ J → φ x = x} : Set Γ.Aut) =
      Subgroup.closure (h.distinguishedInvolution C₀ hC₀ '' Jᶜ) := by
  set ρ := h.distinguishedInvolution C₀ hC₀
  set H : Subgroup Γ.Aut := Subgroup.closure (ρ '' Jᶜ)
  have hmpr : ∀ ψ : Γ.Aut, ψ ∈ H → ∀ x ∈ C₀, Γ.type x ∈ J → ψ x = x := by
    intro ψ hψ
    induction hψ using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨k, hkJ, rfl⟩ := hg
      intro x hxC₀ hxJ
      exact h.distinguishedInvolution_fix C₀ hC₀ k hxC₀ (fun hxk ↦ hkJ (hxk ▸ hxJ))
    | one =>
      intro x _ _
      simp
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      intro x hxC₀ hxJ
      simp only [Aut.mul_apply]
      rw [ih₂ x hxC₀ hxJ, ih₁ x hxC₀ hxJ]
    | inv g hg ih =>
      intro x hxC₀ hxJ
      exact (g.toEquiv.symm_apply_eq).mpr (ih x hxC₀ hxJ).symm
  refine Set.Subset.antisymm (fun φ hφ ↦ ?_) hmpr
  set F : Set Γ.Element := {x ∈ C₀ | Γ.type x ∈ J}
  have hF : Γ.IsFlag F := hC₀.isFlag.subset (Set.sep_subset _ _)
  have hres_chamber : ∀ {D : Set Γ.Element}, Γ.IsChamber D → F ⊆ D →
      (Γ.residue F).IsChamber {x : (Γ.residue F).Element | x.1 ∈ D} := by
    intro D hD hFD
    rw [isChamber_iff]
    refine ⟨fun x hx y hy hne ↦ hD.isFlag hx hy (Subtype.coe_ne_coe.mpr hne),
      Set.eq_univ_of_forall fun ⟨i, hi⟩ ↦ ?_⟩
    obtain ⟨x, hxD, rfl⟩ := hD.exists_mem_type i
    have hxF : x ∉ F := fun hF' ↦ hi ⟨x, hF', rfl⟩
    exact ⟨⟨x, hxF, fun y hyF ↦ hD.isFlag hxD (hFD hyF) (fun hxy ↦ hxF (hxy ▸ hyF))⟩, hxD, rfl⟩
  have hφC₀ : Γ.IsChamber (φ '' C₀) := φ.isChamber_image.mpr hC₀
  have hφF : F ⊆ φ '' C₀ := fun x hx ↦ ⟨x, hx.1, hφ x hx.1 hx.2⟩
  have hres_rc : (Γ.residue F).IsResiduallyConnected :=
    IncidenceGeometry.isResiduallyConnected_residue h.2.2.1 hF
  have hgal := hres_rc.isGalleryConnected.2 _ _
    (hres_chamber hC₀ (Set.sep_subset _ _)) (hres_chamber hφC₀ hφF)
  have hwalk : ∀ {A : Set (Γ.residue F).Element},
      Relation.ReflTransGen (Γ.residue F).ChamberAdj
        {x : (Γ.residue F).Element | x.1 ∈ C₀} A →
        (Γ.residue F).IsChamber A →
          ∃ g ∈ H, A = {x : (Γ.residue F).Element | x.1 ∈ g '' C₀} := by
    intro A hr hA
    induction hr with
    | refl => exact ⟨1, H.one_mem, by simp⟩
    | @tail B₁ B₂ hr1 hadj ih =>
      rcases hadj with ⟨hB₁, hB₂, ⟨i, hi⟩, hBi⟩
      obtain ⟨g, hgH, hgB₁⟩ := ih hB₁
      let ginv : Γ.Aut := g⁻¹
      have hginv_g : ∀ y, ginv (g y) = y := g.inv_apply_self
      have hg_ginv : ∀ y, g (ginv y) = y := g.apply_inv_self
      by_cases hB12 : B₁ = B₂
      · exact ⟨g, hgH, hB12 ▸ hgB₁⟩
      · set D₂ : Set Γ.Element := F ∪ Subtype.val '' B₂
        have hD₂ : Γ.IsChamber D₂ := by
          rw [isChamber_iff]
          refine ⟨fun x hx y hy hne ↦ ?_, Set.eq_univ_of_forall fun j ↦ ?_⟩
          · rcases hx with hxF | ⟨x', hxB, hxx⟩ <;> rcases hy with hyF | ⟨y', hyB, hyy⟩
            · exact hF hxF hyF hne
            · subst hyy
              exact Γ.inc_symm (y'.2.2 x hxF)
            · subst hxx
              exact x'.2.2 y hyF
            · subst hxx hyy
              exact hB₂.isFlag hxB hyB (fun h ↦ hne (congrArg Subtype.val h))
          · by_cases hjJ : j ∈ J
            · obtain ⟨x, hxC₀, rfl⟩ := hC₀.exists_mem_type j
              exact ⟨x, Or.inl ⟨hxC₀, hjJ⟩, rfl⟩
            · have hj : j ∉ Γ.type '' F := fun ⟨y, hyF, hyj⟩ ↦ hjJ (hyj ▸ hyF.2)
              obtain ⟨x, hxB, hxj⟩ := hB₂.exists_mem_type ⟨j, hj⟩
              exact ⟨x.1, Or.inr ⟨x, hxB, rfl⟩, Subtype.ext_iff.mp hxj⟩
        have hiJ : i ∈ Jᶜ := fun hiJ ↦ by
          obtain ⟨x, hxC₀, rfl⟩ := hC₀.exists_mem_type i
          exact hi ⟨x, ⟨hxC₀, hiJ⟩, rfl⟩
        have hneD : ginv '' D₂ ≠ C₀ := by
          intro heq
          have hB21 : B₂ = B₁ := by
            ext x
            rw [hgB₁]
            constructor
            · intro hxB
              have hgx : ginv x.1 ∈ ginv '' D₂ := ⟨x.1, Or.inr ⟨x, hxB, rfl⟩, rfl⟩
              rw [heq] at hgx
              exact ⟨ginv x.1, hgx, hg_ginv x.1⟩
            · rintro ⟨y, hyC₀, hyx⟩
              have hgy : g y ∈ D₂ := by
                have hmem : y ∈ ginv '' D₂ := heq ▸ hyC₀
                obtain ⟨z, hzD, hzg⟩ := hmem
                have hgz : g y = z := by
                  calc
                    g y = g (ginv z) := by rw [hzg]
                    _ = z := hg_ginv z
                exact hgz ▸ hzD
              rcases hgy with hxF | ⟨z, hzB, hzx⟩
              · exact False.elim (x.2.1 (hyx ▸ hxF))
              · have hxz : x = z := Subtype.ext (hyx ▸ hzx.symm)
                exact hxz ▸ hzB
          exact hB12 hB21.symm
        have hPsub : {x ∈ C₀ | Γ.type x ≠ i} ⊆ ginv '' D₂ := by
          intro x ⟨hxC₀, hxi⟩
          refine ⟨g x, ?_, hginv_g x⟩
          by_cases hxJ : Γ.type x ∈ J
          · have hfix := hmpr g hgH x hxC₀ hxJ
            exact Or.inl ⟨hfix.symm ▸ hxC₀, hfix.symm ▸ hxJ⟩
          · have hgxF : g x ∉ F := by
              rintro ⟨_, hgxJ⟩
              exact hxJ (by simpa using hgxJ)
            have hgx_inc : ∀ y ∈ F, Γ.inc (g x) y := by
              intro y hyF
              rw [← hmpr g hgH y hyF.1 hyF.2, Aut.inc_coe_iff]
              exact hC₀.isFlag hxC₀ hyF.1 (fun hxy ↦ hxJ (hxy ▸ hyF.2))
            set z : (Γ.residue F).Element := ⟨g x, hgxF, hgx_inc⟩
            have hzB₁ : z ∈ B₁ := hgB₁ ▸ ⟨x, hxC₀, rfl⟩
            have hzty : (Γ.residue F).type z ≠ ⟨i, hi⟩ := fun h ↦
              hxi (by simpa [z] using Subtype.ext_iff.mp h)
            have hzB₂ : z ∈ {w ∈ B₂ | (Γ.residue F).type w ≠ ⟨i, hi⟩} :=
              hBi ▸ ⟨hzB₁, hzty⟩
            exact Or.inr ⟨z, hzB₂.1, rfl⟩
        obtain ⟨C', _, _, _, huniv, himg⟩ :=
          IncidenceGeometry.distinguishedInvolution_spec h C₀ hC₀ i
        have hD₂_eq : ginv '' D₂ = ρ i '' C₀ :=
          himg ▸ (huniv (ginv '' D₂) (ginv.isChamber_image.mpr hD₂) hPsub).resolve_left hneD
        refine ⟨g * ρ i, H.mul_mem hgH (Subgroup.subset_closure ⟨i, hiJ, rfl⟩), ?_⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_image, Aut.mul_apply]
        constructor
        · intro hxB₂
          have hxD₂ : x.1 ∈ D₂ := Or.inr ⟨x, hxB₂, rfl⟩
          have hgx : ginv x.1 ∈ ρ i '' C₀ := hD₂_eq ▸ ⟨x.1, hxD₂, rfl⟩
          obtain ⟨y, hyC₀, hy⟩ := hgx
          have hgy := congrArg g hy
          rw [hg_ginv] at hgy
          exact ⟨y, hyC₀, hgy⟩
        · rintro ⟨y, hyC₀, hyx⟩
          have hgy : ginv x.1 ∈ ginv '' D₂ := by
            rw [hD₂_eq]
            refine ⟨y, hyC₀, ?_⟩
            rw [← hyx, hginv_g]
          obtain ⟨z, hzD₂, hzx⟩ := hgy
          have hxz : x.1 = z := ginv.toEquiv.injective hzx.symm
          rcases hxz ▸ hzD₂ with hxF | ⟨w, hwB₂, hwx⟩
          · exact False.elim (x.2.1 hxF)
          · exact (Subtype.ext hwx.symm) ▸ hwB₂
  obtain ⟨g, hgH, hgA⟩ := hwalk hgal (hres_chamber hφC₀ hφF)
  have hchamber_eq : φ '' C₀ = g '' C₀ := by
    have hgF : F ⊆ g '' C₀ := fun x hx ↦ ⟨x, hx.1, hmpr g hgH x hx.1 hx.2⟩
    ext x
    by_cases hxJ : Γ.type x ∈ J
    · constructor
      · rintro ⟨y, hyC₀, rfl⟩
        have hyJ : Γ.type y ∈ J := by simpa using hxJ
        rw [hφ y hyC₀ hyJ]
        exact hgF ⟨hyC₀, hyJ⟩
      · rintro ⟨y, hyC₀, rfl⟩
        have hyJ : Γ.type y ∈ J := by simpa using hxJ
        rw [hmpr g hgH y hyC₀ hyJ]
        exact hφF ⟨hyC₀, hyJ⟩
    · have hxF : x ∉ F := fun h' ↦ hxJ h'.2
      constructor
      · intro hxφ
        have hinc : ∀ y ∈ F, Γ.inc x y := fun y hy ↦
          hφC₀.isFlag hxφ (hφF hy) (fun h' ↦ hxF (h' ▸ hy))
        have hz : (⟨x, hxF, hinc⟩ : (Γ.residue F).Element) ∈
            {w : (Γ.residue F).Element | w.1 ∈ g '' C₀} := hgA ▸ hxφ
        exact hz
      · intro hxg
        have hinc : ∀ y ∈ F, Γ.inc x y := fun y hy ↦
          (g.isChamber_image.mpr hC₀).isFlag hxg (hgF hy) (fun h' ↦ hxF (h' ▸ hy))
        have hz : (⟨x, hxF, hinc⟩ : (Γ.residue F).Element) ∈
            {w : (Γ.residue F).Element | w.1 ∈ φ '' C₀} := hgA.symm ▸ hxg
        exact hz
  have hφg := (h.aut_mulAction_regular C₀ (φ '' C₀) hC₀ hφC₀).unique rfl hchamber_eq.symm
  exact hφg ▸ hgH

private lemma closure_distinguishedInvolution_eq [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (S : Set Γ.TypeIdx) :
    (Subgroup.closure (h.distinguishedInvolution C₀ hC₀ '' S) : Set Γ.Aut) =
      {φ : Γ.Aut | ∀ x ∈ C₀, Γ.type x ∈ Sᶜ → φ x = x} := by
  have h1 := IncidenceGeometry.stabilizer_eq_closure_compl h C₀ hC₀ Sᶜ
  rw [compl_compl] at h1
  exact h1.symm

/-- The **C-group of automorphisms** attached to a regular hypertope `Γ` over a finite type set
with base chamber `C₀` (`thm:regular-hypertope-cgroup`(1)). -/
@[expose] noncomputable def IsRegularHypertope.toCGroup [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀) :
    CGroup Γ.Aut Γ.TypeIdx where
  gen := h.distinguishedInvolution C₀ hC₀
  gen_sq := h.distinguishedInvolution_sq C₀ hC₀
  gen_ne_one := h.distinguishedInvolution_ne_one C₀ hC₀
  closure_gen := by
    ext φ
    rw [← Set.image_univ, ← SetLike.mem_coe,
      IncidenceGeometry.closure_distinguishedInvolution_eq, Set.mem_ofPred_eq]
    simp
  parabolic_inf J K := by
    ext φ
    rw [Subgroup.mem_inf, ← SetLike.mem_coe, ← SetLike.mem_coe, ← SetLike.mem_coe,
      IncidenceGeometry.closure_distinguishedInvolution_eq,
      IncidenceGeometry.closure_distinguishedInvolution_eq,
      IncidenceGeometry.closure_distinguishedInvolution_eq,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [Set.mem_compl_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨h1, h2⟩ x hx hxJK ↦ ?_, fun h12 ↦ ⟨fun x hx hxJ ↦ ?_, fun x hx hxK ↦ ?_⟩⟩
    · by_cases hxJ : Γ.type x ∈ J
      · exact h2 x hx fun hxK ↦ hxJK ⟨hxJ, hxK⟩
      · exact h1 x hx hxJ
    · exact h12 x hx fun ⟨hxJ', _⟩ ↦ hxJ hxJ'
    · exact h12 x hx fun ⟨_, hxK'⟩ ↦ hxK hxK'

/-- The standard parabolic subgroup of `h.toCGroup C₀ hC₀` on `Sᶜ` is the pointwise stabilizer
of `{x ∈ C₀ | Γ.type x ∈ S}`. -/
theorem IsRegularHypertope.toCGroup_parabolic_compl [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀)
    (S : Set Γ.TypeIdx) :
    ((h.toCGroup C₀ hC₀).parabolic Sᶜ : Set Γ.Aut) =
      {φ : Γ.Aut | ∀ x ∈ C₀, Γ.type x ∈ S → φ x = x} :=
  (IncidenceGeometry.stabilizer_eq_closure_compl h C₀ hC₀ S).symm

/-- Canonical equivalence between the coset geometry `(h.toCGroup C₀ hC₀).toCosetGeometry` of a
regular hypertope and `Γ` (`thm:regular-hypertope-cgroup`(1)). -/
@[expose] noncomputable def IsRegularHypertope.toCGroupEquiv [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀) :
    (h.toCGroup C₀ hC₀).toCosetGeometry.toIncidenceGeometry.Equiv Γ := by
  classical
  set β := (h.toCGroup C₀ hC₀).toCosetGeometry
  let c : Γ.TypeIdx → Γ.Element := fun i ↦ Classical.choose (hC₀.exists_mem_type i)
  have hc : ∀ i, c i ∈ C₀ ∧ Γ.type (c i) = i :=
    fun i ↦ Classical.choose_spec (hC₀.exists_mem_type i)
  have hmem_compl : ∀ (i : Γ.TypeIdx) (φ : Γ.Aut),
      φ ∈ β.parabolic i ↔ φ (c i) = c i := by
    intro i φ
    change (φ : Γ.Aut) ∈ ((h.toCGroup C₀ hC₀).parabolic {i}ᶜ : Set Γ.Aut) ↔ φ (c i) = c i
    rw [h.toCGroup_parabolic_compl C₀ hC₀ {i}, Set.mem_ofPred_eq]
    refine ⟨fun h1 ↦ h1 _ (hc i).1 (Set.mem_singleton_iff.mpr (hc i).2), fun h1 x hx hxi ↦ ?_⟩
    have hxi' : Γ.type x = i := by simpa using hxi
    exact (hC₀.isFlag.injOn_type hx (hc i).1 (hxi'.trans (hc i).2.symm)) ▸ h1
  have hcoset_eq : ∀ (i : Γ.TypeIdx) (φ ψ : Γ.Aut),
      (φ : Γ.Aut ⧸ β.parabolic i) = ψ ↔ φ (c i) = ψ (c i) := by
    intro i φ ψ
    rw [QuotientGroup.eq, hmem_compl]
    simp only [Aut.mul_apply, Aut.inv_apply]
    exact (Equiv.symm_apply_eq φ.toEquiv).trans eq_comm
  have hrep : ∀ y : Γ.Element, ∃ φ : Γ.Aut, φ (c (Γ.type y)) = y := by
    intro y
    obtain ⟨D, hD, hyD⟩ :=
      (Γ.isChamberComplete_iff_exists_chamber.mp h.1) {y} (Γ.isFlag_singleton y)
    obtain ⟨φ, hφ, _⟩ := h.aut_mulAction_regular C₀ D hC₀ hD
    refine ⟨φ, hD.isFlag.injOn_type (hφ ▸ ⟨c (Γ.type y), (hc _).1, rfl⟩) (hyD rfl) ?_⟩
    simp [(hc _).2]
  have hsigma : ∀ {j i : Γ.TypeIdx} (hj : j = i) (ψ φ : Γ.Aut),
      ψ (c j) = φ (c i) →
        (⟨j, (ψ : Γ.Aut ⧸ β.parabolic j)⟩ : β.Element) =
          ⟨i, (φ : Γ.Aut ⧸ β.parabolic i)⟩ := by
    rintro j i rfl ψ φ hψ
    exact Sigma.ext rfl (heq_of_eq ((hcoset_eq j ψ φ).mpr hψ))
  let toFun : β.Element → Γ.Element := fun x ↦
    Quotient.liftOn x.2 (fun φ ↦ φ (c x.1))
      fun φ ψ hab ↦ (hcoset_eq x.1 φ ψ).mp (Quotient.sound hab)
  let eEquiv : β.Element ≃ Γ.Element :=
    { toFun := toFun
      invFun := fun y ↦ ⟨Γ.type y, ((hrep y).choose : Γ.Aut ⧸ β.parabolic (Γ.type y))⟩
      left_inv := fun ⟨i, q⟩ ↦ Quotient.inductionOn' q fun φ ↦
        hsigma ((φ.type_apply _).trans (hc i).2) _ φ (hrep (φ (c i))).choose_spec
      right_inv := fun y ↦ (hrep y).choose_spec }
  have he_mk : ∀ (i : Γ.TypeIdx) (φ : Γ.Aut),
      eEquiv ⟨i, (φ : Γ.Aut ⧸ β.parabolic i)⟩ = φ (c i) := fun _ _ ↦ rfl
  refine
    { toEquiv := eEquiv
      typeEquiv := _root_.Equiv.refl Γ.TypeIdx
      type_apply := fun ⟨i, q⟩ ↦ Quotient.inductionOn' q fun φ ↦ by
        rw [he_mk]
        exact (φ.type_apply _).trans (hc i).2
      inc_iff := fun {x y} ↦ by
        rcases x with ⟨i, q₁⟩
        rcases y with ⟨j, q₂⟩
        induction q₁ using Quotient.inductionOn' with
        | _ φ₁ =>
          induction q₂ using Quotient.inductionOn' with
          | _ φ₂ =>
            rw [he_mk, he_mk, CosetGeometry.toIncidenceGeometry_inc_iff]
            simp only
            constructor
            · intro hinc
              have hflag2 : Γ.IsFlag {φ₁ (c i), φ₂ (c j)} := by
                intro a ha b hb hab
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact hinc
                · exact Γ.inc_symm hinc
                · exact absurd rfl hab
              obtain ⟨D, hD, hsub⟩ :=
                (Γ.isChamberComplete_iff_exists_chamber.mp h.1) {φ₁ (c i), φ₂ (c j)} hflag2
              obtain ⟨η, hη, _⟩ := h.aut_mulAction_regular C₀ D hC₀ hD
              refine ⟨η, (hcoset_eq i η φ₁).mpr ?_, (hcoset_eq j η φ₂).mpr ?_⟩
              · exact hD.isFlag.injOn_type (hη ▸ ⟨c i, (hc i).1, rfl⟩)
                  (hsub (Set.mem_insert _ _))
                  ((η.type_apply _).trans ((hc i).2.trans
                    ((φ₁.type_apply _).trans (hc i).2).symm))
              · exact hD.isFlag.injOn_type (hη ▸ ⟨c j, (hc j).1, rfl⟩)
                  (hsub (Set.mem_insert_of_mem _ rfl))
                  ((η.type_apply _).trans ((hc j).2.trans
                    ((φ₂.type_apply _).trans (hc j).2).symm))
            · rintro ⟨η, hη₁, hη₂⟩
              have h1 : η (c i) = φ₁ (c i) := (hcoset_eq i η φ₁).mp hη₁
              have h2 : η (c j) = φ₂ (c j) := (hcoset_eq j η φ₂).mp hη₂
              rw [← h1, ← h2]
              change Γ.inc (η.toEquiv (c i)) (η.toEquiv (c j))
              rw [η.inc_iff]
              rcases eq_or_ne (c i) (c j) with hcc | hne
              · rw [hcc]
                exact Γ.inc_refl (c j)
              · exact hC₀.isFlag (hc i).1 (hc j).1 hne }

@[simp] theorem IsRegularHypertope.toCGroupEquiv_typeEquiv [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀) :
    (h.toCGroupEquiv C₀ hC₀).typeEquiv = _root_.Equiv.refl Γ.TypeIdx := rfl

/-- The C-group `(h.toCGroup C₀ hC₀)` of a regular hypertope satisfies `SatisfiesFT`
(`thm:regular-hypertope-cgroup`(1)). -/
theorem IsRegularHypertope.toCGroup_satisfiesFT [Finite Γ.TypeIdx]
    (h : Γ.IsRegularHypertope) (C₀ : Set Γ.Element) (hC₀ : Γ.IsChamber C₀) :
    (h.toCGroup C₀ hC₀).SatisfiesFT := by
  set C := h.toCGroup C₀ hC₀
  rw [← C.isFlagTransitive_toCosetGeometry_iff]
  let e := h.toCGroupEquiv C₀ hC₀
  intro F hF
  obtain ⟨D, hD, hFD⟩ := (Γ.isChamberComplete_iff_exists_chamber.mp h.1) (e '' F)
    (e.isFlag_image.mpr hF)
  obtain ⟨b, hb, _⟩ := h.aut_mulAction_regular C₀ D hC₀ hD
  refine ⟨b, fun x hxF ↦ ?_⟩
  rcases x with ⟨i, q⟩
  induction q using Quotient.inductionOn' with
  | _ φ =>
    have hex : e ⟨i, φ⟩ ∈ e '' F := ⟨_, hxF, rfl⟩
    have hexD : e ⟨i, φ⟩ ∈ D := hFD hex
    obtain ⟨y, hyC₀, hy⟩ := hb ▸ hexD
    have hci : Classical.choose (hC₀.exists_mem_type i) ∈ C₀ ∧
        Γ.type (Classical.choose (hC₀.exists_mem_type i)) = i :=
      Classical.choose_spec (hC₀.exists_mem_type i)
    have hty_y : Γ.type y = i := by
      have hb_ty : Γ.type (b y) = Γ.type y := b.type_apply y
      have he_ty : Γ.type (e ⟨i, φ⟩) = i := e.type_apply ⟨i, φ⟩
      exact hb_ty.symm.trans ((congrArg Γ.type hy).trans he_ty)
    have hy_eq : y = Classical.choose (hC₀.exists_mem_type i) :=
      hC₀.isFlag.injOn_type hyC₀ hci.1 (hty_y.trans hci.2.symm)
    have hφb : φ (Classical.choose (hC₀.exists_mem_type i)) =
        b (Classical.choose (hC₀.exists_mem_type i)) := by
      change e ⟨i, φ⟩ = b (Classical.choose (hC₀.exists_mem_type i))
      rw [← hy, hy_eq]
    have hmem_compl : (φ⁻¹ * b) (Classical.choose (hC₀.exists_mem_type i)) =
        Classical.choose (hC₀.exists_mem_type i) := by
      simp only [Aut.mul_apply, Aut.inv_apply]
      exact (φ.toEquiv.symm_apply_eq).mpr hφb.symm
    have hmemP : φ⁻¹ * b ∈ C.toCosetGeometry.parabolic i := by
      change (φ⁻¹ * b : Γ.Aut) ∈ (C.parabolic {i}ᶜ : Set Γ.Aut)
      rw [h.toCGroup_parabolic_compl C₀ hC₀ {i}, Set.mem_ofPred_eq]
      intro x hx hxi
      have hxi' : Γ.type x = i := by simpa using hxi
      exact (hC₀.isFlag.injOn_type hx hci.1 (hxi'.trans hci.2.symm)) ▸ hmem_compl
    exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr hmemP))

end IncidenceGeometry

namespace CGroup

/-- For a C-group `C` over a finite type set satisfying `SatisfiesFT`, left multiplication induces
a group isomorphism `G ≃* C.toCosetGeometry.toIncidenceGeometry.Aut`
(`thm:regular-hypertope-cgroup`(2)). -/
@[expose] noncomputable def leftActionMulEquiv {G : Type*} [Group G] {I : Type*} [Finite I]
    (C : CGroup G I) (hft : C.SatisfiesFT) :
    G ≃* C.toCosetGeometry.toIncidenceGeometry.Aut := by
  have hrh : C.toCosetGeometry.toIncidenceGeometry.IsRegularHypertope :=
    (C.isRegularHypertope_iff.mpr hft).toIncidenceGeometry
  refine MulEquiv.ofBijective C.toCosetGeometry.leftActionHom
    ⟨C.isFaithful_toCosetGeometry, fun φ ↦ ?_⟩
  have hch : C.toCosetGeometry.toIncidenceGeometry.IsChamber
      (φ '' C.toCosetGeometry.baseChamber) :=
    φ.isChamber_image.mpr C.toCosetGeometry.isChamber_baseChamber
  have hft_coset : C.toCosetGeometry.IsFlagTransitive :=
    C.isFlagTransitive_toCosetGeometry_iff.mpr hft
  obtain ⟨g, hg⟩ := (C.toCosetGeometry.isFlagTransitive_iff_forall_type_flag).mp hft_coset
    Set.univ (φ '' C.toCosetGeometry.baseChamber) hch.isFlag (by simp [hch.2])
  rw [← C.toCosetGeometry.baseChamber_eq_baseFlag_univ] at hg
  exact ⟨g, (hrh.aut_mulAction_regular C.toCosetGeometry.baseChamber
    (φ '' C.toCosetGeometry.baseChamber) C.toCosetGeometry.isChamber_baseChamber hch).unique hg rfl⟩

@[simp] theorem leftActionMulEquiv_apply {G : Type*} [Group G] {I : Type*} [Finite I]
    (C : CGroup G I) (hft : C.SatisfiesFT) (g : G) :
    C.leftActionMulEquiv hft g = C.toCosetGeometry.leftActionHom g := rfl

end CGroup

namespace CosetGeometry

variable {G : Type*} [Group G] {I : Type*} (α : CosetGeometry G I)

/-- For any regular hypertope `α` of finite rank, the chamber stabilizer `α.subParabolic Set.univ`
equals the kernel of the left action `α.leftActionHom`. -/
theorem subParabolic_univ_eq_ker [Finite I] (hα : α.IsRegularHypertope) :
    α.subParabolic Set.univ = α.leftActionHom.ker := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [MonoidHom.mem_ker]
    have hfix : α.leftActionHom g '' α.baseChamber = α.baseChamber := by
      ext x
      simp only [Set.mem_image, α.mem_baseChamber_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hgy : g ∈ α.parabolic y.1 := (α.mem_subParabolic_iff.mp hg) y.1 (Set.mem_univ _)
        change g • y.2 = ((1 : G) : G ⧸ α.parabolic y.1)
        rw [hy]
        simpa [mul_one] using mk_eq_one_iff.mpr hgy
      · intro hx
        refine ⟨x, hx, ?_⟩
        have hgx : g ∈ α.parabolic x.1 := (α.mem_subParabolic_iff.mp hg) x.1 (Set.mem_univ _)
        refine Sigma.ext rfl (heq_of_eq ?_)
        change g • x.2 = x.2
        rw [hx]
        simpa [mul_one] using mk_eq_one_iff.mpr hgx
    exact (hα.toIncidenceGeometry.aut_mulAction_regular α.baseChamber α.baseChamber
      α.isChamber_baseChamber α.isChamber_baseChamber).unique hfix (by
        ext x
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [IncidenceGeometry.Aut.one_apply] using hyx ▸ hy,
          fun hx ↦ ⟨x, hx, rfl⟩⟩)
  · intro g hg
    exact α.mem_subParabolic_iff.mpr fun i _ ↦ α.ker_leftActionHom_le_parabolic i hg

/-- A finite-rank regular hypertope `α` is faithful if and only if its chamber stabilizer
`α.subParabolic Set.univ` is trivial. -/
theorem isFaithful_iff_subParabolic_univ_eq_bot [Finite I] (hα : α.IsRegularHypertope) :
    α.IsFaithful ↔ α.subParabolic Set.univ = ⊥ := by
  rw [α.isFaithful_iff_ker_eq_bot, α.subParabolic_univ_eq_ker hα]

/-- For a faithful finite-rank regular hypertope `α`, left multiplication yields an isomorphism
`G ≃* α.toIncidenceGeometry.Aut`. -/
@[expose] noncomputable def leftActionMulEquiv [Finite I] (hα : α.IsRegularHypertope)
    (hfaith : α.IsFaithful) : G ≃* α.toIncidenceGeometry.Aut := by
  refine MulEquiv.ofBijective α.leftActionHom ⟨α.isFaithful_iff.mp hfaith, fun ψ ↦ ?_⟩
  have hch : α.toIncidenceGeometry.IsChamber (ψ '' α.baseChamber) :=
    ψ.isChamber_image.mpr α.isChamber_baseChamber
  obtain ⟨g, hg⟩ := (α.isFlagTransitive_iff_forall_type_flag).mp hα.1 Set.univ
    (ψ '' α.baseChamber) hch.isFlag (by simp [hch.2])
  rw [← α.baseChamber_eq_baseFlag_univ] at hg
  exact ⟨g, (hα.toIncidenceGeometry.aut_mulAction_regular α.baseChamber
    (ψ '' α.baseChamber) α.isChamber_baseChamber hch).unique hg rfl⟩

@[simp] theorem leftActionMulEquiv_apply [Finite I] (hα : α.IsRegularHypertope)
    (hfaith : α.IsFaithful) (g : G) :
    α.leftActionMulEquiv hα hfaith g = α.leftActionHom g := rfl

/-- The canonical C-group structure on the ambient group `G` of a faithful finite-rank regular
hypertope `α`. -/
@[expose] noncomputable def toCGroup [Finite I] (hα : α.IsRegularHypertope)
    (hfaith : α.IsFaithful) : CGroup G I where
  gen i := (α.leftActionMulEquiv hα hfaith).symm
    ((hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber).gen i)
  gen_sq i := by
    simp [← map_mul,
      (hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber).gen_sq i]
  gen_ne_one i h :=
    (hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber).gen_ne_one i
      ((α.leftActionMulEquiv hα hfaith).symm.injective (by simpa using h))
  closure_gen := by
    let e := α.leftActionMulEquiv hα hfaith
    let C₀ := hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber
    have hmap : Subgroup.closure (Set.range fun i ↦ e.symm (C₀.gen i)) =
        (C₀.parabolic Set.univ).map e.symm.toMonoidHom := by
      rw [← Set.image_univ, CGroup.parabolic_def, MonoidHom.map_closure, Set.image_image]
      rfl
    rw [hmap, C₀.parabolic_univ, Subgroup.map_top_of_surjective _ e.symm.surjective]
  parabolic_inf J K := by
    let e := α.leftActionMulEquiv hα hfaith
    let C₀ := hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber
    have hmap : ∀ M : Set I, Subgroup.closure ((fun i ↦ e.symm (C₀.gen i)) '' M) =
        (C₀.parabolic M).map e.symm.toMonoidHom := fun M ↦ by
      rw [CGroup.parabolic_def, MonoidHom.map_closure, Set.image_image]
      rfl
    rw [hmap J, hmap K, hmap (J ∩ K)]
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      ← C₀.parabolic_inf_eq]

/-- Distinguished generators of `α.toCGroup hα hfaith`. -/
@[simp] theorem toCGroup_gen [Finite I] (hα : α.IsRegularHypertope) (hfaith : α.IsFaithful)
    (i : I) :
    (α.toCGroup hα hfaith).gen i =
      (α.leftActionMulEquiv hα hfaith).symm
        ((hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber).gen i) :=
  rfl

/-- Parabolic subgroups of `α.toCGroup hα hfaith` on complements recover `α.subParabolic`. -/
theorem toCGroup_parabolic_compl [Finite I] (hα : α.IsRegularHypertope) (hfaith : α.IsFaithful)
    (S : Set I) : (α.toCGroup hα hfaith).parabolic Sᶜ = α.subParabolic S := by
  let e : G ≃* α.toIncidenceGeometry.Aut := α.leftActionMulEquiv hα hfaith
  let C₀ := hα.toIncidenceGeometry.toCGroup α.baseChamber α.isChamber_baseChamber
  have hmap : (α.toCGroup hα hfaith).parabolic Sᶜ = (C₀.parabolic Sᶜ).map e.symm.toMonoidHom := by
    rw [CGroup.parabolic_def, CGroup.parabolic_def, MonoidHom.map_closure, Set.image_image]
    rfl
  ext g
  rw [hmap, Subgroup.mem_map_equiv, MulEquiv.symm_symm, ← SetLike.mem_coe,
    hα.toIncidenceGeometry.toCGroup_parabolic_compl α.baseChamber α.isChamber_baseChamber S,
    Set.mem_ofPred_eq, α.mem_subParabolic_iff]
  constructor
  · intro hg i hiS
    have hmem : (⟨i, ((1 : G) : G ⧸ α.parabolic i)⟩ : α.Element) ∈ α.baseChamber := by
      simp [α.mem_baseChamber_iff]
    have hfix := hg ⟨i, ((1 : G) : G ⧸ α.parabolic i)⟩ hmem hiS
    have h2 : g • ((1 : G) : G ⧸ α.parabolic i) = ((1 : G) : G ⧸ α.parabolic i) :=
      eq_of_heq (Sigma.ext_iff.mp hfix).2
    have h3 : (g : G ⧸ α.parabolic i) = ((1 : G) : G ⧸ α.parabolic i) := by
      simpa [mul_one] using h2
    exact mk_eq_one_iff.mp h3
  · intro hg x hx hxS
    have hx1 : x.2 = ((1 : G) : G ⧸ α.parabolic x.1) := (α.mem_baseChamber_iff.mp hx)
    refine Sigma.ext rfl (heq_of_eq ?_)
    change g • x.2 = x.2
    rw [hx1]
    simpa [mul_one] using mk_eq_one_iff.mpr (hg x.1 hxS)

/-- The coset geometry attached to `α.toCGroup hα hfaith` is identically `α`. -/
theorem toCGroup_toCosetGeometry_eq [Finite I] (hα : α.IsRegularHypertope)
    (hfaith : α.IsFaithful) : (α.toCGroup hα hfaith).toCosetGeometry = α := by
  cases α with
  | mk P =>
    change CosetGeometry.mk ((CosetGeometry.mk P).toCGroup hα hfaith).toCosetGeometry.parabolic =
      CosetGeometry.mk P
    congr 1
    funext i
    rw [CGroup.toCosetGeometry_parabolic, toCGroup_parabolic_compl, subParabolic_singleton]

/-- `α.toCGroup hα hfaith` satisfies Tits's flag-transitivity condition. -/
theorem toCGroup_satisfiesFT [Finite I] (hα : α.IsRegularHypertope) (hfaith : α.IsFaithful) :
    (α.toCGroup hα hfaith).SatisfiesFT := by
  rw [← CGroup.isRegularHypertope_iff, toCGroup_toCosetGeometry_eq]
  exact hα

/-- A finite-rank coset geometry has finitely many elements if and only if its automorphism
group is finite. -/
theorem finite_element_iff_finite_aut [Finite I] :
    Finite α.Element ↔ Finite α.toIncidenceGeometry.Aut := by
  constructor
  · intro _
    exact Finite.of_injective (fun φ : α.toIncidenceGeometry.Aut ↦ (φ : α.Element → α.Element))
      DFunLike.coe_injective
  · intro _
    let f : I × α.toIncidenceGeometry.Aut → α.Element :=
      fun p ↦ p.2 ⟨p.1, ((1 : G) : G ⧸ α.parabolic p.1)⟩
    refine Finite.of_surjective f fun x ↦ ?_
    rcases x with ⟨i, q⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(i, α.leftActionHom g), ?_⟩
    dsimp only [f]
    rw [α.leftActionHom_apply]
    exact Sigma.ext rfl (heq_of_eq (by
      change ((g * 1 : G) : G ⧸ α.parabolic i) = _
      rw [mul_one]))

/-- For every type `i` of a regular hypertope `α`, the set of `i`-elements
`G ⧸ α.parabolic i` has at least two elements. -/
theorem nontrivial_coset_of_isRegularHypertope (hα : α.IsRegularHypertope) (i : I) :
    Nontrivial (G ⧸ α.parabolic i) := by
  have hrel : (α.parabolic i).relIndex (α.subParabolic {i}ᶜ) = 2 :=
    (α.isThin_iff_relIndex_eq_two hα.1).mp hα.2.1 i
  have hnotle : ¬ α.subParabolic {i}ᶜ ≤ α.parabolic i := by
    intro hle
    have h1 : (α.parabolic i).relIndex (α.subParabolic {i}ᶜ) = 1 :=
      Subgroup.relIndex_eq_one.mpr hle
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  obtain ⟨g, _, hg⟩ := hnotle
  exact ⟨⟨(g : G ⧸ α.parabolic i), ((1 : G) : G ⧸ α.parabolic i),
    fun heq ↦ hg (mk_eq_one_iff.mp heq)⟩⟩

end CosetGeometry

end HypertopeToCGroup

end PaperLib.DiagramGeometry
