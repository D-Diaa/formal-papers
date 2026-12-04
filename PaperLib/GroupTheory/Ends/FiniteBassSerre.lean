module

public import PaperLib.GroupTheory.BassSerre.EulerCharacteristic
public import PaperLib.GroupTheory.BassSerre.MinimalSubtree
public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import PaperLib.GroupTheory.Ends.BarycentricDunwoody
public import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
public import PaperLib.GroupTheory.GraphOfGroups.QuotientTree

/-!
# Finite Graphs of Finite Groups

This module proves that the fundamental group of any graph of groups `𝔸` over a finite connected
Serre graph `Γ` with finite vertex groups and spanning tree `T` is finitely presented, finitely
generated, and virtually free (`TauCeti.GraphOfGroups.pi1Tree_fg_and_isVirtuallyFree_of_finite`).

## Main declarations

* `TauCeti.GraphOfGroups.pi1Tree_fg_and_isVirtuallyFree_of_finite`
-/

public section
open TauCeti
universe u v w x
namespace TauCeti.GraphOfGroups

section FiniteGraphOfFiniteGroups
private theorem fg_coprodI_of_finite {J : Type*} [Finite J] (M : J → Type*)
    [∀ j, Group (M j)] [∀ j, Finite (M j)] : Group.FG (Monoid.CoprodI M) := by
  classical
  have := Fintype.ofFinite J
  have : ∀ j, Fintype (M j) := fun j ↦ Fintype.ofFinite (M j)
  let S : Set (Monoid.CoprodI M) :=
    Set.range fun p : Σ j : J, M j ↦ Monoid.CoprodI.of (M := M) (i := p.1) p.2
  refine Group.fg_iff.mpr ⟨S, ?_, Set.finite_range _⟩
  rw [eq_top_iff]
  intro x _
  induction x using Monoid.CoprodI.induction_on with
  | one => exact one_mem _
  | of i g => exact Subgroup.subset_closure ⟨⟨i, g⟩, rfl⟩
  | mul _ _ hx hy => exact mul_mem (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))

private theorem fg_pi1Tree_of_finite {Γ : SerreGraph.{u, v}} [Finite Γ.V] [Finite Γ.E]
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) [∀ v : Γ.V, Finite (𝔸.vertexGroup v)] (T : Set Γ.E) :
    Group.FG (π₁Tree 𝔸 T) := by
  have : Group.FG (Monoid.CoprodI 𝔸.vertexGroup) := fg_coprodI_of_finite 𝔸.vertexGroup
  have : Group.FG (FreeGroup Γ.E) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, eq_top_iff.mpr fun w _ ↦
      FreeGroup.induction_on w (one_mem _) (fun x ↦ Subgroup.subset_closure ⟨x, rfl⟩)
        (fun x _ ↦ inv_mem (Subgroup.subset_closure ⟨x, rfl⟩))
        (fun _ _ hu hv ↦ mul_mem hu hv), Set.finite_range _⟩
  have : Group.FG 𝔸.π₁TreeCover := by
    obtain ⟨S₁, hS₁⟩ := Group.fg_iff.mp ‹Group.FG (Monoid.CoprodI 𝔸.vertexGroup)›
    obtain ⟨S₂, hS₂⟩ := Group.fg_iff.mp ‹Group.FG (FreeGroup Γ.E)›
    refine Group.fg_iff.mpr ⟨(Monoid.Coprod.inl '' S₁) ∪ (Monoid.Coprod.inr '' S₂), ?_,
      (hS₁.2.image _).union (hS₂.2.image _)⟩
    rw [eq_top_iff]
    intro z _
    induction z using Monoid.Coprod.induction_on with
    | inl a =>
      have ha : a ∈ Subgroup.closure S₁ := hS₁.1 ▸ Subgroup.mem_top a
      refine Subgroup.closure_induction
        (fun s hs ↦ Subgroup.subset_closure (.inl ⟨s, hs, rfl⟩))
        (by rw [map_one]; exact one_mem _)
        (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
        (fun _ _ hx ↦ by rw [map_inv]; exact inv_mem hx) ha
    | inr b =>
      have hb : b ∈ Subgroup.closure S₂ := hS₂.1 ▸ Subgroup.mem_top b
      refine Subgroup.closure_induction
        (fun s hs ↦ Subgroup.subset_closure (.inr ⟨s, hs, rfl⟩))
        (by rw [map_one]; exact one_mem _)
        (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
        (fun _ _ hx ↦ by rw [map_inv]; exact inv_mem hx) hb
    | mul _ _ hx hy => exact mul_mem (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))
  exact Group.fg_of_surjective π₁Tree.mk_surjective

private theorem isFinitelyPresented_pi1Tree_of_finite {Γ : SerreGraph.{u, v}}
    [Finite Γ.V] [Finite Γ.E] (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    [∀ v : Γ.V, Finite (𝔸.vertexGroup v)] [∀ y : Γ.GeomEdge, Finite (𝔸.edgeGroup y)]
    (T : Set Γ.E) :
    Group.IsFinitelyPresented (π₁Tree 𝔸 T) := by
  classical
  have := Fintype.ofFinite Γ.V
  have := Fintype.ofFinite Γ.E
  have : ∀ v : Γ.V, Fintype (𝔸.vertexGroup v) := fun v ↦ Fintype.ofFinite (𝔸.vertexGroup v)
  have : ∀ y : Γ.GeomEdge, Fintype (𝔸.edgeGroup y) := fun y ↦ Fintype.ofFinite (𝔸.edgeGroup y)
  let α := (Σ v : Γ.V, 𝔸.vertexGroup v) ⊕ Γ.E
  let evalGen : α → π₁Tree 𝔸 T :=
    Sum.elim (fun p ↦ π₁Tree.of T p.1 p.2) (fun e ↦ π₁Tree.edge T e)
  let R_v : Finset (FreeGroup α) :=
    (Finset.univ : Finset (Σ v : Γ.V, 𝔸.vertexGroup v × 𝔸.vertexGroup v)).image fun q ↦
      FreeGroup.of (.inl ⟨q.1, q.2.1⟩) * FreeGroup.of (.inl ⟨q.1, q.2.2⟩) *
        (FreeGroup.of (.inl ⟨q.1, q.2.1 * q.2.2⟩))⁻¹
  let R_rev : Finset (FreeGroup α) :=
    (Finset.univ : Finset Γ.E).image fun e ↦
      FreeGroup.of (.inr (Γ.rev e)) * FreeGroup.of (.inr e)
  let R_rel : Finset (FreeGroup α) :=
    (Finset.univ : Finset (Σ e : Γ.E, 𝔸.edgeGroup (Γ.toGeomEdge e))).image fun q ↦
      FreeGroup.of (.inr q.1) * FreeGroup.of (.inl ⟨Γ.tgt q.1, 𝔸.ω q.1 q.2⟩) *
        (FreeGroup.of (.inr q.1))⁻¹ *
        (FreeGroup.of (.inl ⟨Γ.src q.1, 𝔸.α q.1 q.2⟩))⁻¹
  let R_tree : Finset (FreeGroup α) :=
    (Finset.univ.filter fun e : Γ.E ↦ e ∈ T).image fun e ↦ FreeGroup.of (.inr e)
  let R : Set (FreeGroup α) := ((R_v ∪ R_rev ∪ R_rel ∪ R_tree : Finset (FreeGroup α)) : Set _)
  have hR1 : ∀ r ∈ R, FreeGroup.lift evalGen r = 1 := by
    intro r hr
    simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_v, R_rev, R_rel, R_tree,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hr
    rcases hr with (((⟨⟨v, g₁, g₂⟩, rfl⟩ | ⟨e, rfl⟩) | ⟨⟨e, c⟩, rfl⟩) | ⟨e, heT, rfl⟩)
    · simp [evalGen, map_mul]
    · simp [evalGen, π₁Tree.edge_rev]
    · simp [evalGen, π₁Tree.edge_mul_of_ω_mul_edge_inv]
    · simp [evalGen, π₁Tree.edge_eq_one heT]
  let P := PresentedGroup R
  let toP_v : ∀ v : Γ.V, 𝔸.vertexGroup v →* P := fun v ↦
    { toFun := fun g ↦ PresentedGroup.of (.inl ⟨v, g⟩)
      map_one' := by
        have hmem : FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v)⟩) *
            FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v)⟩) *
            (FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v) * 1⟩))⁻¹ ∈ R := by
          simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_v, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact .inl (.inl (.inl ⟨⟨v, 1, 1⟩, rfl⟩))
        have h1 : PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v)⟩)) *
            PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v)⟩)) *
            (PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, (1 : 𝔸.vertexGroup v) * 1⟩)))⁻¹ = 1 := by
          simpa only [map_mul, map_inv] using PresentedGroup.one_of_mem hmem
        rw [mul_one] at h1
        exact mul_left_cancel (a := PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, 1⟩)))
          (by simpa [mul_assoc, PresentedGroup.of] using eq_of_mul_inv_eq_one h1)
      map_mul' := fun g₁ g₂ ↦ by
        have hmem : FreeGroup.of (.inl ⟨v, g₁⟩) * FreeGroup.of (.inl ⟨v, g₂⟩) *
            (FreeGroup.of (.inl ⟨v, g₁ * g₂⟩))⁻¹ ∈ R := by
          simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_v, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact .inl (.inl (.inl ⟨⟨v, g₁, g₂⟩, rfl⟩))
        have h1 : PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, g₁⟩)) *
            PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, g₂⟩)) *
            (PresentedGroup.mk R (FreeGroup.of (.inl ⟨v, g₁ * g₂⟩)))⁻¹ = 1 := by
          simpa only [map_mul, map_inv] using PresentedGroup.one_of_mem hmem
        exact (eq_of_mul_inv_eq_one h1).symm }
  let toP : π₁Tree 𝔸 T →* P :=
    π₁Tree.lift toP_v (fun e ↦ PresentedGroup.of (.inr e))
      (fun e he ↦ PresentedGroup.one_of_mem (by
        simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_tree, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact .inr ⟨e, he, rfl⟩))
      (fun e ↦ eq_inv_of_mul_eq_one_left <| by
        have hmem : FreeGroup.of (.inr (Γ.rev e)) * FreeGroup.of (.inr e) ∈ R := by
          simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_rev, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact .inl (.inl (.inr ⟨e, rfl⟩))
        have h1 : PresentedGroup.mk R (FreeGroup.of (.inr (Γ.rev e))) *
            PresentedGroup.mk R (FreeGroup.of (.inr e)) = 1 := by
          simpa only [map_mul] using PresentedGroup.one_of_mem hmem
        exact h1)
      (fun e c ↦ mul_inv_eq_one.mp <| by
        have hmem : FreeGroup.of (.inr e) * FreeGroup.of (.inl ⟨Γ.tgt e, 𝔸.ω e c⟩) *
            (FreeGroup.of (.inr e))⁻¹ *
            (FreeGroup.of (.inl ⟨Γ.src e, 𝔸.α e c⟩))⁻¹ ∈ R := by
          simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, R_rel, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact .inl (.inr ⟨⟨e, c⟩, rfl⟩)
        have h1 : PresentedGroup.mk R (FreeGroup.of (.inr e)) *
            PresentedGroup.mk R (FreeGroup.of (.inl ⟨Γ.tgt e, 𝔸.ω e c⟩)) *
            (PresentedGroup.mk R (FreeGroup.of (.inr e)))⁻¹ *
            (PresentedGroup.mk R (FreeGroup.of (.inl ⟨Γ.src e, 𝔸.α e c⟩)))⁻¹ = 1 := by
          simpa only [map_mul, map_inv] using PresentedGroup.one_of_mem hmem
        exact h1)
  let iso : P ≃* π₁Tree 𝔸 T :=
    MonoidHom.toMulEquiv (PresentedGroup.toGroup hR1) toP
      (PresentedGroup.ext fun a ↦ by
        rcases a with ⟨v, g⟩ | e
        · dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [PresentedGroup.toGroup.of]
          exact π₁Tree.lift_of _ _ _ _ _ v g
        · dsimp [MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [PresentedGroup.toGroup.of]
          exact π₁Tree.lift_edge _ _ _ _ _ e)
      (π₁Tree.hom_ext
        (fun v ↦ MonoidHom.ext fun g ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
          have h1 : toP (π₁Tree.of T v g) = PresentedGroup.of (.inl ⟨v, g⟩) :=
            π₁Tree.lift_of _ _ _ _ _ v g
          rw [h1, PresentedGroup.toGroup.of]; rfl)
        (fun e ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
          have h1 : toP (π₁Tree.edge T e) = PresentedGroup.of (.inr e) :=
            π₁Tree.lift_edge _ _ _ _ _ e
          rw [h1, PresentedGroup.toGroup.of]; rfl))
  exact Group.IsFinitelyPresented.equiv iso

private theorem exists_triv_of_free_perm_action {H X : Type*} [Group H] [Finite H] [Finite X]
    (ρ : H →* Equiv.Perm X) (hfree : ∀ h : H, h ≠ 1 → ∀ x : X, ρ h x ≠ x) :
    ∃ (k : ℕ) (e : Fin k × H ≃ X),
      ∀ (h : H) (i : Fin k) (g : H), ρ h (e (i, g)) = e (i, h * g) := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite X
  let s : Setoid X :=
    { r := fun x y ↦ ∃ h : H, ρ h x = y
      iseqv :=
        { refl := fun x ↦ ⟨1, by simp⟩
          symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by simp [← hh]⟩
          trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by simp [map_mul, hh₁, hh₂]⟩ } }
  let Q := Quotient s
  have : Finite Q := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  have : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  let eQ : Fin k ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin k → X := fun i ↦ (eQ i).out
  have hrep_mk : ∀ i : Fin k, Quotient.mk s (rep i) = eQ i := fun i ↦ Quotient.out_eq' (eQ i)
  let fwd : Fin k × H → X := fun p ↦ ρ p.2 (rep p.1)
  have hfwd_bijective : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ heq
      have hrel : s.r (rep i₁) (rep i₂) := ⟨g₂⁻¹ * g₁, by
        simp only [fwd] at heq
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, heq]
        simp⟩
      have hi : i₁ = i₂ := eQ.injective ((hrep_mk i₁).symm.trans
        ((Quotient.sound hrel).trans (hrep_mk i₂)))
      subst hi
      have hg : g₁ = g₂ := by
        by_contra hne
        have hne1 : g₂⁻¹ * g₁ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h).symm
        simp only [fwd] at heq
        exact hfree (g₂⁻¹ * g₁) hne1 (rep i₁)
          (by rw [map_mul, map_inv, Equiv.Perm.mul_apply, heq]; simp)
      exact Prod.ext rfl hg
    · intro x
      let i : Fin k := eQ.symm (Quotient.mk s x)
      have hmk : Quotient.mk s (rep i) = Quotient.mk s x := by
        rw [hrep_mk, eQ.apply_symm_apply]
      obtain ⟨h, hh⟩ := Quotient.exact hmk
      exact ⟨(i, h), hh⟩
  let e : Fin k × H ≃ X := Equiv.ofBijective fwd hfwd_bijective
  refine ⟨k, e, fun h i g ↦ ?_⟩
  change ρ h (ρ g (rep i)) = ρ (h * g) (rep i)
  rw [map_mul, Equiv.Perm.mul_apply]

private theorem exists_conj_free_perm_actions {H X : Type*} [Group H] [Finite H] [Finite X]
    (ρ₁ ρ₂ : H →* Equiv.Perm X)
    (hfree₁ : ∀ h : H, h ≠ 1 → ∀ x : X, ρ₁ h x ≠ x)
    (hfree₂ : ∀ h : H, h ≠ 1 → ∀ x : X, ρ₂ h x ≠ x) :
    ∃ σ : Equiv.Perm X, ∀ h : H, σ * ρ₁ h * σ⁻¹ = ρ₂ h := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite X
  obtain ⟨k₁, e₁, he₁⟩ := exists_triv_of_free_perm_action ρ₁ hfree₁
  obtain ⟨k₂, e₂, he₂⟩ := exists_triv_of_free_perm_action ρ₂ hfree₂
  have hc₁ : k₁ * Fintype.card H = Fintype.card X := by
    simpa [Fintype.card_prod] using Fintype.card_congr e₁
  have hc₂ : k₂ * Fintype.card H = Fintype.card X := by
    simpa [Fintype.card_prod] using Fintype.card_congr e₂
  have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hc₁.trans hc₂.symm)
  subst hk
  let σ : Equiv.Perm X := e₁.symm.trans e₂
  refine ⟨σ, fun h ↦ ?_⟩
  ext x
  obtain ⟨⟨i, g⟩, rfl⟩ := e₁.surjective x
  simp [σ, Equiv.Perm.mul_apply, he₁, ← he₂]

/-- Along any edge `e` in a spanning tree `T`, either the unique tree path from `v₀` to `Γ.tgt e`
extends the path to `Γ.src e` by `e`, or the path to `Γ.src e` extends the path to `Γ.tgt e` by
`Γ.rev e`. -/
theorem spanningTree_path_step {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    (v₀ : Γ.V) {e : Γ.E} (heT : e ∈ T.darts) :
    T.path v₀ (Γ.tgt e) = (T.path v₀ (Γ.src e)).cons (Γ.dart e) ∨
      T.path v₀ (Γ.src e) =
        (T.path v₀ (Γ.tgt e)).cons ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩ := by
  by_cases hred : SerreGraph.Path.IsReduced Γ ((T.path v₀ (Γ.src e)).cons (Γ.dart e))
  · left
    refine (T.eq_path hred ?_).symm
    simp only [SerreGraph.Path.darts_cons, SerreGraph.dart_val, List.mem_append,
      List.mem_singleton]
    rintro d (hd | rfl)
    · exact T.mem_of_mem_darts_path hd
    · exact heT
  · right
    rcases hp_eq : T.path v₀ (Γ.src e) with _ | @⟨u', _, p', f⟩
    · exfalso; apply hred
      rw [hp_eq]
      exact SerreGraph.Path.isReduced_toPath Γ (Γ.dart e)
    · have hred_pf : SerreGraph.Path.IsReduced Γ (p'.cons f) := by
        rw [← hp_eq]; exact T.isReduced_path v₀ (Γ.src e)
      rw [hp_eq, SerreGraph.Path.isReduced_cons_cons, SerreGraph.dart_val] at hred
      push Not at hred
      have hf_rev : f.1 = Γ.rev e :=
        (Γ.rev_rev f.1).symm.trans (congrArg Γ.rev (hred hred_pf)).symm
      have hu' : u' = Γ.tgt e := f.2.1.symm.trans (by rw [hf_rev, Γ.src_rev])
      subst hu'
      have hp'_eq : p' = T.path v₀ (Γ.tgt e) :=
        T.eq_path (hred_pf.of_cons Γ) fun d hd ↦
          T.mem_of_mem_darts_path (by rw [hp_eq]; simp [hd])
      have hf_eq : f = ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩ := Subtype.ext hf_rev
      rw [← hp'_eq, ← hf_eq]

/-- **Virtual Freeness and Finite Presentation of Finite Graphs of Finite Groups**:
for a graph of groups `𝔸` over a finite connected Serre graph `Γ` with finite vertex groups and
spanning tree `T`, `π₁Tree 𝔸 T.darts` is finitely presented, finitely generated, and virtually
free. -/
theorem pi1Tree_fg_and_isVirtuallyFree_of_finite {Γ : SerreGraph.{u, v}} [Finite Γ.V] [Finite Γ.E]
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) [∀ v : Γ.V, Finite (𝔸.vertexGroup v)]
    (T : Γ.SpanningTree) :
    Group.IsFinitelyPresented (π₁Tree 𝔸 T.darts) ∧ Group.FG (π₁Tree 𝔸 T.darts) ∧
      Group.IsVirtuallyFree (π₁Tree 𝔸 T.darts) := by
  classical
  have : ∀ y : Γ.GeomEdge, Finite (𝔸.edgeGroup y) := fun y ↦ by
    obtain ⟨e, rfl⟩ := Γ.toGeomEdge_surjective y
    exact Finite.of_injective (𝔸.ω e) (𝔸.ω_injective e)
  refine ⟨isFinitelyPresented_pi1Tree_of_finite 𝔸 T.darts, fg_pi1Tree_of_finite 𝔸 T.darts, ?_⟩
  have := Fintype.ofFinite Γ.V
  have := Fintype.ofFinite Γ.E
  have : ∀ v : Γ.V, Fintype (𝔸.vertexGroup v) := fun v ↦ Fintype.ofFinite (𝔸.vertexGroup v)
  let X := ∀ v : Γ.V, 𝔸.vertexGroup v
  let ρ₀ : ∀ v : Γ.V, 𝔸.vertexGroup v →* Equiv.Perm X := fun v ↦
    { toFun := fun g ↦
        { toFun := fun x w ↦ if h : w = v then h ▸ (g * (h.symm ▸ x w)) else x w
          invFun := fun x w ↦ if h : w = v then h ▸ (g⁻¹ * (h.symm ▸ x w)) else x w
          left_inv := fun x ↦ by
            ext w; by_cases h : w = v
            · subst h; simp
            · simp [h]
          right_inv := fun x ↦ by
            ext w; by_cases h : w = v
            · subst h; simp
            · simp [h] }
      map_one' := by
        ext x w; by_cases h : w = v
        · subst h; simp
        · simp [h]
      map_mul' := fun g₁ g₂ ↦ by
        ext x w; by_cases h : w = v
        · subst h; simp [mul_assoc]
        · simp [h] }
  have hρ₀_free : ∀ (v : Γ.V) (g : 𝔸.vertexGroup v), g ≠ 1 → ∀ x : X, ρ₀ v g x ≠ x := by
    intro v g hg x hfix
    have hv := congrFun hfix v
    simp only [ρ₀, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, ↓reduceDIte] at hv
    exact hg (mul_left_cancel (a := x v) (by simpa [mul_comm] using hv.trans (one_mul (x v)).symm))
  obtain ⟨⟨v₀⟩, _⟩ := Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)
  let stepConj : ∀ {u w : Γ.V} (d : Γ.toQuiver.Hom u w) (ρ_u : 𝔸.vertexGroup u →* Equiv.Perm X),
      (∀ g : 𝔸.vertexGroup u, g ≠ 1 → ∀ x : X, ρ_u g x ≠ x) →
      { ρ_w : 𝔸.vertexGroup w →* Equiv.Perm X //
        (∀ g : 𝔸.vertexGroup w, g ≠ 1 → ∀ x : X, ρ_w g x ≠ x) ∧
        ∀ c : 𝔸.edgeGroup (Γ.toGeomEdge d.1),
          ρ_w (MulEquiv.cast (M := 𝔸.vertexGroup) d.2.2 (𝔸.ω d.1 c)) =
            ρ_u (MulEquiv.cast (M := 𝔸.vertexGroup) d.2.1 (𝔸.α d.1 c)) } := by
    intro u w d ρ_u hfree_u
    let e := d.1
    have hsrc : Γ.src e = u := d.2.1
    have htgt : Γ.tgt e = w := d.2.2
    let f₁ : 𝔸.edgeGroup (Γ.toGeomEdge e) →* Equiv.Perm X :=
      ((ρ₀ w).comp (MulEquiv.cast (M := 𝔸.vertexGroup) htgt).toMonoidHom).comp (𝔸.ω e)
    let f₂ : 𝔸.edgeGroup (Γ.toGeomEdge e) →* Equiv.Perm X :=
      (ρ_u.comp (MulEquiv.cast (M := 𝔸.vertexGroup) hsrc).toMonoidHom).comp (𝔸.α e)
    have hf₁ : ∀ c, c ≠ 1 → ∀ x : X, f₁ c x ≠ x := by
      intro c hc x
      have hωne : 𝔸.ω e c ≠ 1 := fun h ↦ hc (𝔸.ω_injective e (h.trans (map_one _).symm))
      have hcastne : MulEquiv.cast (M := 𝔸.vertexGroup) htgt (𝔸.ω e c) ≠ 1 := by
        intro h; apply hωne; exact (MulEquiv.cast (M := 𝔸.vertexGroup) htgt).injective
          (h.trans (map_one _).symm)
      exact hρ₀_free w _ hcastne x
    have hf₂ : ∀ c, c ≠ 1 → ∀ x : X, f₂ c x ≠ x := by
      intro c hc x
      have hαne : 𝔸.α e c ≠ 1 := fun h ↦ hc (𝔸.α_injective e (h.trans (map_one _).symm))
      have hcastne : MulEquiv.cast (M := 𝔸.vertexGroup) hsrc (𝔸.α e c) ≠ 1 := by
        intro h; apply hαne; exact (MulEquiv.cast (M := 𝔸.vertexGroup) hsrc).injective
          (h.trans (map_one _).symm)
      exact hfree_u _ hcastne x
    let σ := (exists_conj_free_perm_actions f₁ f₂ hf₁ hf₂).choose
    have hσ := (exists_conj_free_perm_actions f₁ f₂ hf₁ hf₂).choose_spec
    let ρ_w : 𝔸.vertexGroup w →* Equiv.Perm X :=
      (MulAut.conj σ).toMonoidHom.comp (ρ₀ w)
    refine ⟨ρ_w, fun g hg x hfix ↦ ?_, fun c ↦ ?_⟩
    · have hfix' : ρ₀ w g (σ⁻¹ x) = σ⁻¹ x :=
        σ.injective ((show σ (ρ₀ w g (σ⁻¹ x)) = x from hfix).trans (σ.apply_symm_apply x).symm)
      exact hρ₀_free w g hg (σ⁻¹ x) hfix'
    · exact hσ c
  let buildTree : ∀ {w : Γ.V} (p : Γ.Path v₀ w),
      { ρ_w : 𝔸.vertexGroup w →* Equiv.Perm X //
        ∀ g : 𝔸.vertexGroup w, g ≠ 1 → ∀ x : X, ρ_w g x ≠ x } :=
    @Quiver.Path.rec Γ.V Γ.toQuiver v₀
      (fun w _ ↦ { ρ_w : 𝔸.vertexGroup w →* Equiv.Perm X //
        ∀ g : 𝔸.vertexGroup w, g ≠ 1 → ∀ x : X, ρ_w g x ≠ x })
      ⟨ρ₀ v₀, hρ₀_free v₀⟩
      fun {u w} _ d prev ↦
        let next := stepConj d prev.1 prev.2
        ⟨next.1, next.2.1⟩
  let ρ : ∀ v : Γ.V, 𝔸.vertexGroup v →* Equiv.Perm X := fun v ↦ (buildTree (T.path v₀ v)).1
  have hρ_free : ∀ (v : Γ.V) (g : 𝔸.vertexGroup v), g ≠ 1 → ∀ x : X, ρ v g x ≠ x :=
    fun v ↦ (buildTree (T.path v₀ v)).2
  have hρ_congr : ∀ {v₁ v₂ : Γ.V} (hv : v₁ = v₂) (g : 𝔸.vertexGroup v₁),
      ρ v₁ g = ρ v₂ (MulEquiv.cast (M := 𝔸.vertexGroup) hv g) := by
    rintro v₁ v₂ rfl g; rfl
  have hρ_tree : ∀ e ∈ T.darts, ∀ c : 𝔸.edgeGroup (Γ.toGeomEdge e),
      ρ (Γ.tgt e) (𝔸.ω e c) = ρ (Γ.src e) (𝔸.α e c) := by
    intro e heT c
    rcases spanningTree_path_step T v₀ heT with h1 | h2
    · let d : Γ.toQuiver.Hom (Γ.src e) (Γ.tgt e) := Γ.dart e
      have h_step_fwd : ∀ (d' : Γ.toQuiver.Hom (Γ.src e) (Γ.tgt e)),
          d' = ⟨e, rfl, rfl⟩ →
          (buildTree ((T.path v₀ (Γ.src e)).cons d')).1 (𝔸.ω e c) =
          (buildTree (T.path v₀ (Γ.src e))).1 (𝔸.α e c) := by
        rintro _ rfl
        exact (stepConj ⟨e, rfl, rfl⟩ (buildTree (T.path v₀ (Γ.src e))).1
          (buildTree (T.path v₀ (Γ.src e))).2).2.2 c
      dsimp [ρ]
      rw [h1]
      exact h_step_fwd d (Subtype.ext (SerreGraph.dart_val Γ e))
    · let d : Γ.toQuiver.Hom (Γ.tgt e) (Γ.src e) := ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩
      let c' : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e)) :=
        MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c
      have hspec := (stepConj d (buildTree (T.path v₀ (Γ.tgt e))).1
        (buildTree (T.path v₀ (Γ.tgt e))).2).2.2 c'
      have hα_e : 𝔸.α e c =
          MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e) (𝔸.ω (Γ.rev e) c') :=
        𝔸.α_apply e c
      have hω_e : 𝔸.α (Γ.rev e) c' =
          MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.src_rev e).symm (𝔸.ω e c) := by
        rw [𝔸.α_apply]
        have hc' : MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev (Γ.rev e)).symm c' =
            MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge (Γ.rev_rev e)).symm c := by
          simp only [c', MulEquiv.cast_apply, cast_cast]
        rw [hc']
        have h_ω_cast : ∀ {e₁ e₂ : Γ.E} (he : e₁ = e₂) (ht : Γ.tgt e₁ = Γ.src (Γ.rev e₂))
            (x : 𝔸.edgeGroup (Γ.toGeomEdge e₂)),
            MulEquiv.cast (M := 𝔸.vertexGroup) ht
              (𝔸.ω e₁ (MulEquiv.cast (M := 𝔸.edgeGroup) (congrArg Γ.toGeomEdge he).symm x)) =
              MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.src_rev e₂).symm (𝔸.ω e₂ x) := by
          rintro e₁ e₂ rfl ht x; rfl
        exact h_ω_cast (Γ.rev_rev e) (Γ.tgt_rev (Γ.rev e)) c
      have h_step_bwd : ∀ (d' : Γ.toQuiver.Hom (Γ.tgt e) (Γ.src e)),
          d' = ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩ →
          (buildTree ((T.path v₀ (Γ.tgt e)).cons d')).1
            (MulEquiv.cast (M := 𝔸.vertexGroup) (Γ.tgt_rev e) (𝔸.ω (Γ.rev e) c')) =
          (buildTree (T.path v₀ (Γ.tgt e))).1 (𝔸.α (Γ.rev e) c') := by
        rintro _ rfl
        exact hspec
      have hspec' : (buildTree ((T.path v₀ (Γ.tgt e)).cons d)).1 (𝔸.α e c) =
          (buildTree (T.path v₀ (Γ.tgt e))).1 (𝔸.ω e c) := by
        rw [hα_e, h_step_bwd d rfl, hω_e]
        simp only [MulEquiv.cast_apply]
        rfl
      dsimp [ρ]
      rw [h2]
      exact hspec'.symm
  obtain ⟨O, hO⟩ := SerreGraph.exists_isOrientation Γ
  let h_off : ∀ e : Γ.E, e ∈ O \ T.darts → Equiv.Perm X := fun e _ ↦
    (exists_conj_free_perm_actions ((ρ (Γ.tgt e)).comp (𝔸.ω e)) ((ρ (Γ.src e)).comp (𝔸.α e))
      (fun c hc x ↦ hρ_free (Γ.tgt e) (𝔸.ω e c)
        (fun h ↦ hc (𝔸.ω_injective e (h.trans (map_one _).symm))) x)
      (fun c hc x ↦ hρ_free (Γ.src e) (𝔸.α e c)
        (fun h ↦ hc (𝔸.α_injective e (h.trans (map_one _).symm))) x)).choose
  have hh_off : ∀ (e : Γ.E) (he : e ∈ O \ T.darts) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      h_off e he * ρ (Γ.tgt e) (𝔸.ω e c) * (h_off e he)⁻¹ = ρ (Γ.src e) (𝔸.α e c) := fun e he c ↦
    (exists_conj_free_perm_actions ((ρ (Γ.tgt e)).comp (𝔸.ω e)) ((ρ (Γ.src e)).comp (𝔸.α e))
      (fun c hc x ↦ hρ_free (Γ.tgt e) (𝔸.ω e c)
        (fun h ↦ hc (𝔸.ω_injective e (h.trans (map_one _).symm))) x)
      (fun c hc x ↦ hρ_free (Γ.src e) (𝔸.α e c)
        (fun h ↦ hc (𝔸.α_injective e (h.trans (map_one _).symm))) x)).choose_spec c
  let h_edge : Γ.E → Equiv.Perm X := fun e ↦
    if h₁ : e ∈ O \ T.darts then h_off e h₁
    else if h₂ : Γ.rev e ∈ O \ T.darts then (h_off (Γ.rev e) h₂)⁻¹
    else 1
  have hhT : ∀ e ∈ T.darts, h_edge e = 1 := by
    intro e he
    have h1 : e ∉ O \ T.darts := fun h ↦ h.2 he
    have h2 : Γ.rev e ∉ O \ T.darts := fun h ↦ h.2 (T.rev_mem e he)
    dsimp only [h_edge]
    split_ifs
    rfl
  have hhrev : ∀ e : Γ.E, h_edge (Γ.rev e) = (h_edge e)⁻¹ := by
    intro e
    by_cases h1 : e ∈ O \ T.darts
    · have h2 : Γ.rev e ∉ O \ T.darts := fun h ↦
        SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e h1.1 h.1
      have h1' : Γ.rev (Γ.rev e) ∈ O \ T.darts := by rwa [Γ.rev_rev]
      dsimp only [h_edge]
      split_ifs
      refine congrArg Inv.inv ?_
      congr 1
      exact Γ.rev_rev e
    · by_cases h2 : Γ.rev e ∈ O \ T.darts
      · have h1' : Γ.rev (Γ.rev e) ∉ O \ T.darts := fun h ↦ h1 (by rwa [Γ.rev_rev] at h)
        dsimp only [h_edge]
        split_ifs
        congr 2
      · have h1' : Γ.rev (Γ.rev e) ∉ O \ T.darts := fun h ↦ h1 (by rwa [Γ.rev_rev] at h)
        dsimp only [h_edge]
        split_ifs
        exact inv_one.symm
  have hhrel : ∀ (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      h_edge e * ρ (Γ.tgt e) (𝔸.ω e c) * (h_edge e)⁻¹ = ρ (Γ.src e) (𝔸.α e c) := by
    intro e c
    by_cases h1 : e ∈ O \ T.darts
    · dsimp only [h_edge]
      split_ifs
      exact hh_off e h1 c
    · by_cases h2 : Γ.rev e ∈ O \ T.darts
      · dsimp only [h_edge]
        split_ifs
        rw [inv_inv]
        let c' : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e)) :=
          MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c
        have hspec := hh_off (Γ.rev e) h2 c'
        have hω_rev : ρ (Γ.tgt (Γ.rev e)) (𝔸.ω (Γ.rev e) c') = ρ (Γ.src e) (𝔸.α e c) := by
          rw [𝔸.α_apply]
          exact hρ_congr (Γ.tgt_rev e) (𝔸.ω (Γ.rev e) c')
        have hα_rev : ρ (Γ.src (Γ.rev e)) (𝔸.α (Γ.rev e) c') = ρ (Γ.tgt e) (𝔸.ω e c) := by
          rw [𝔸.α_rev_apply]
          have hc' : MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c' = c := by
            simp [c']
          rw [hc']
          exact hρ_congr (Γ.src_rev e) _
        rw [hω_rev, hα_rev] at hspec
        have hconj := congrArg (fun z : Equiv.Perm X ↦ (h_off (Γ.rev e) h2)⁻¹ * z *
          h_off (Γ.rev e) h2) hspec
        simpa [mul_assoc] using hconj.symm
      · have heT : e ∈ T.darts := by
          by_cases heO : e ∈ O
          · exact Classical.not_not.mp fun h ↦ h1 ⟨heO, h⟩
          · have hrO := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr heO
            have hrT := Classical.not_not.mp fun h ↦ h2 ⟨hrO, h⟩
            simpa [Γ.rev_rev] using T.rev_mem (Γ.rev e) hrT
        simp only [hhT e heT, one_mul, inv_one, mul_one]
        exact hρ_tree e heT c
  let Φ : π₁Tree 𝔸 T.darts →* Equiv.Perm X :=
    π₁Tree.lift ρ h_edge hhT hhrev hhrel
  let K : Subgroup (π₁Tree 𝔸 T.darts) := MonoidHom.ker Φ
  have hK_fin : K.FiniteIndex := Subgroup.finiteIndex_ker Φ
  have hK_tf : IsMulTorsionFree K := by
    refine IsMulTorsionFree.of_not_isOfFinOrder fun γ hne hfin ↦ ?_
    have hfinG : IsOfFinOrder (γ : π₁Tree 𝔸 T.darts) := Submonoid.isOfFinOrder_coe.mpr hfin
    obtain ⟨v, g, hg, hconj⟩ := (π₁Tree.isOfFinOrder_iff T).mp hfinG
    have hΦγ : Φ (γ : π₁Tree 𝔸 T.darts) = 1 := γ.2
    obtain ⟨w, hw⟩ := isConj_iff.mp hconj
    have hΦof : Φ (π₁Tree.of T.darts v g) = 1 := by
      have h1 := congrArg Φ hw
      rw [map_mul, map_mul, map_inv, hΦγ] at h1
      have h2 := congrArg (· * Φ w) h1
      exact mul_left_cancel (a := Φ w) (by simpa [mul_assoc] using h2)
    rw [π₁Tree.lift_of] at hΦof
    have hg1 : g = 1 := by
      by_contra hgne
      exact hρ_free v g hgne (fun _ ↦ 1) (by rw [hΦof]; rfl)
    rw [hg1, map_one, isConj_iff] at hconj
    obtain ⟨u, hu⟩ := hconj
    exact hne (Subtype.ext (by simpa using hu.symm))
  obtain ⟨hFreeK, _, _⟩ := π₁Tree.one_sub_rank_eq_index_mul_eulerChar T 𝔸 K
  exact ⟨K, hK_fin, hFreeK⟩

end FiniteGraphOfFiniteGroups

end TauCeti.GraphOfGroups
end
