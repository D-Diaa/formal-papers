module

public import PaperLib.GroupTheory.Ends.DunwoodyTree
public import Mathlib.GroupTheory.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grushko's Rank Theorem for Binary Free Products

This module proves Grushko's finiteness and rank additivity theorem for binary free products
`Monoid.Coprod A B` (`Group.rank (Monoid.Coprod A B) = Group.rank A + Group.rank B`) via
combinatorial Stallings folding on finite bipartite subgroup carriers.

## Main declarations

* `Group.fg_of_fg_coprod`: if `Monoid.Coprod A B` is finitely generated, then so are `A` and `B`.
* `Group.fg_coprod_iff`: `Monoid.Coprod A B` is finitely generated iff `A` and `B` are.
* `Group.rank_coprod_eq`: Grushko's rank theorem
  `Group.rank (Monoid.Coprod A B) = Group.rank A + Group.rank B`.
* `Group.rank_lt_of_mulEquiv_coprod`: nontrivial free-product factors of a finitely generated group
  are finitely generated of strictly smaller rank.
-/

public section

open scoped Pointwise Cardinal Function

universe u

namespace Group

section GrushkoRank

private structure BipartiteCarrier (A B : Type u) [Group A] [Group B] where
  nU : ℕ
  nW : ℕ
  nE : ℕ
  src : Fin nE → Fin (nU + 1)
  tgt : Fin nE → Fin nW
  α : Fin nE → A
  β : Fin nE → B
  X : Fin (nU + 1) → Finset A
  Y : Fin nW → Finset B

private def BipartiteCarrier.Adj {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : Fin (C.nU + 1) ⊕ Fin C.nW → Fin (C.nU + 1) ⊕ Fin C.nW → Prop
  | .inl u, .inr w => ∃ e, C.src e = u ∧ C.tgt e = w
  | .inr w, .inl u => ∃ e, C.src e = u ∧ C.tgt e = w
  | _, _ => False

private def BipartiteCarrier.IsConnected {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : Prop :=
  ∀ v : Fin (C.nU + 1) ⊕ Fin C.nW, Relation.ReflTransGen C.Adj (.inl 0) v

private def BipartiteCarrier.genSum {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : ℕ :=
  (∑ u : Fin (C.nU + 1), (C.X u).card) + (∑ w : Fin C.nW, (C.Y w).card)

private theorem BipartiteCarrier.vertices_le_edges {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} (hconn : C.IsConnected) :
    C.nU + C.nW ≤ C.nE := by
  classical
  let V := Fin (C.nU + 1) ⊕ Fin C.nW
  have hcardV : Fintype.card V = C.nU + 1 + C.nW := by simp [V, Fintype.card_sum]
  suffices hstep : ∀ (S : Finset V) (E' : Finset (Fin C.nE)),
      (.inl 0 : V) ∈ S → (∀ f ∈ E', (.inl (C.src f) : V) ∈ S ∧ (.inr (C.tgt f) : V) ∈ S) →
      S.card ≤ E'.card + 1 →
      ∃ S' E'', S ⊆ S' ∧ E' ⊆ E'' ∧
        (∀ f ∈ E'', (.inl (C.src f) : V) ∈ S' ∧ (.inr (C.tgt f) : V) ∈ S') ∧
        S'.card ≤ E''.card + 1 ∧ (S = Finset.univ ∨ S.card < S'.card) by
    have hreach : ∀ k : ℕ, ∃ (S : Finset V) (E' : Finset (Fin C.nE)),
        (.inl 0 : V) ∈ S ∧ (∀ f ∈ E', (.inl (C.src f) : V) ∈ S ∧ (.inr (C.tgt f) : V) ∈ S) ∧
        S.card ≤ E'.card + 1 ∧ (S = Finset.univ ∨ k + 1 ≤ S.card) := by
      intro k; induction k with
      | zero => exact ⟨{.inl 0}, ∅, Finset.mem_singleton_self _, by simp, by simp, .inr (by simp)⟩
      | succ k ih =>
        rcases ih with ⟨S, E', h0, hend, hle, rfl | hcard⟩
        · exact ⟨Finset.univ, E', h0, hend, hle, .inl rfl⟩
        · obtain ⟨S', E'', hSS', _, hend', hle', hlt⟩ := hstep S E' h0 hend hle
          refine ⟨S', E'', hSS' h0, hend', hle', ?_⟩
          rcases hlt with hSu | hlt'
          · rw [hSu] at hSS'; exact .inl (Finset.eq_univ_of_forall fun x ↦ hSS' (Finset.mem_univ x))
          · exact .inr (by omega)
    obtain ⟨S, E', _, _, hle, hfull⟩ := hreach (C.nU + C.nW)
    have hS_univ : S = Finset.univ := by
      rcases hfull with rfl | hge
      · rfl
      · exact Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    have hE_le : E'.card ≤ C.nE := (Finset.card_le_univ E').trans_eq (Fintype.card_fin C.nE)
    rw [hS_univ, Finset.card_univ, hcardV] at hle; omega
  intro S E' h0 hend hle
  by_cases hS : S = Finset.univ
  · exact ⟨S, E', Finset.Subset.refl S, Finset.Subset.refl E', hend, hle, .inl hS⟩
  · have hlt_univ : S.card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
    obtain ⟨v, _, hv_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hex_cross : ∀ z : V, Relation.ReflTransGen C.Adj (.inl 0) z → z ∉ S →
        ∃ a ∈ S, ∃ b ∉ S, C.Adj a b := fun z hz ↦ by
      induction hz with
      | refl => exact fun hz0 ↦ absurd h0 hz0
      | @tail x y _ hxy ih =>
        exact fun hy_notS ↦ if hxS : x ∈ S then ⟨x, hxS, y, hy_notS, hxy⟩ else ih hxS
    obtain ⟨a, haS, b, hb_notS, hab⟩ := hex_cross v (hconn v) hv_notS
    obtain ⟨e, he_end⟩ : ∃ e : Fin C.nE,
        (a = .inl (C.src e) ∧ b = .inr (C.tgt e)) ∨
        (a = .inr (C.tgt e) ∧ b = .inl (C.src e)) := by
      rcases a with u | w <;> rcases b with u' | w'
      · exact False.elim hab
      · rcases hab with ⟨e, rfl, rfl⟩; exact ⟨e, .inl ⟨rfl, rfl⟩⟩
      · rcases hab with ⟨e, rfl, rfl⟩; exact ⟨e, .inr ⟨rfl, rfl⟩⟩
      · exact False.elim hab
    have he_notE' : e ∉ E' := fun he ↦ by
      rcases he_end with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hb_notS (hend e he).2
      · exact hb_notS (hend e he).1
    refine ⟨insert b S, insert e E', Finset.subset_insert _ _, Finset.subset_insert _ _, ?_, ?_,
      .inr (by rw [Finset.card_insert_of_notMem hb_notS]; omega)⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hfE'
      · rcases he_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_of_mem haS, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem haS⟩
      · exact ⟨Finset.mem_insert_of_mem (hend f hfE').1, Finset.mem_insert_of_mem (hend f hfE').2⟩
    · rw [Finset.card_insert_of_notMem hb_notS, Finset.card_insert_of_notMem he_notE']; omega

private inductive CarrierWalk {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : Fin (C.nU + 1) → Fin (C.nU + 1) → Type u
  | base (u : Fin (C.nU + 1)) (x : A) (hx : x ∈ Subgroup.closure (C.X u : Set A)) :
      CarrierWalk C u u
  | step {u₁ u₂ u₃ : Fin (C.nU + 1)} (x₀ : A) (hx₀ : x₀ ∈ Subgroup.closure (C.X u₁ : Set A))
      (e f : Fin C.nE) (he : C.src e = u₁) (hf : C.src f = u₂) (ht : C.tgt e = C.tgt f)
      (y : B) (hy : y ∈ Subgroup.closure (C.Y (C.tgt e) : Set B))
      (rest : CarrierWalk C u₂ u₃) : CarrierWalk C u₁ u₃

private def CarrierWalk.halfLen {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B}
    {u₁ u₂ : Fin (C.nU + 1)} : CarrierWalk C u₁ u₂ → ℕ
  | .base _ _ _ => 0
  | .step _ _ _ _ _ _ _ _ _ rest => rest.halfLen + 1

private def CarrierWalk.hol {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B}
    {u₁ u₂ : Fin (C.nU + 1)} : CarrierWalk C u₁ u₂ → Monoid.Coprod A B
  | .base _ x _ => Monoid.Coprod.inl x
  | .step x₀ _ e f _ _ _ y _ rest =>
      Monoid.Coprod.inl (x₀ * C.α e) *
        Monoid.Coprod.inr ((C.β e)⁻¹ * y * C.β f) *
        Monoid.Coprod.inl (C.α f)⁻¹ * rest.hol

private def CarrierWalk.append {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B} :
    ∀ {u₁ u₂ u₃ : Fin (C.nU + 1)},
      CarrierWalk C u₁ u₂ → CarrierWalk C u₂ u₃ → CarrierWalk C u₁ u₃
  | _, _, _, .base u x hx, .base _ x' hx' => .base u (x * x') (mul_mem hx hx')
  | _, _, _, .base _ x hx, .step x₀ hx₀ e f he hf ht y hy rest =>
      .step (x * x₀) (mul_mem hx hx₀) e f he hf ht y hy rest
  | _, _, _, .step x₀ hx₀ e f he hf ht y hy rest, ω₂ =>
      .step x₀ hx₀ e f he hf ht y hy (rest.append ω₂)

private theorem CarrierWalk.hol_append {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B}
    {u₁ u₂ u₃ : Fin (C.nU + 1)} (ω₁ : CarrierWalk C u₁ u₂) (ω₂ : CarrierWalk C u₂ u₃) :
    (ω₁.append ω₂).hol = ω₁.hol * ω₂.hol := by
  induction ω₁ with
  | base _ x hx =>
    cases ω₂ with
    | base _ x' hx' => simp [CarrierWalk.append, CarrierWalk.hol]
    | step x₀ hx₀ e f he hf ht y hy rest =>
      simp only [CarrierWalk.append, CarrierWalk.hol, map_mul, mul_assoc]
  | step x₀ hx₀ e f he hf ht y hy rest ih =>
    rw [CarrierWalk.append, CarrierWalk.hol, CarrierWalk.hol, ih]
    simp only [mul_assoc]

private theorem CarrierWalk.exists_inv {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B}
    {u₁ u₂ : Fin (C.nU + 1)} (ω : CarrierWalk C u₁ u₂) :
    ∃ ω' : CarrierWalk C u₂ u₁, ω'.hol = ω.hol⁻¹ := by
  induction ω with
  | base u x hx =>
    exact ⟨.base u x⁻¹ (inv_mem hx), by simp [CarrierWalk.hol]⟩
  | step x₀ hx₀ e f he hf ht y hy rest ih =>
    obtain ⟨r', hr'⟩ := ih
    have hy' : y⁻¹ ∈ Subgroup.closure (C.Y (C.tgt f) : Set B) := ht ▸ inv_mem hy
    let s1 : CarrierWalk C _ _ := .step 1 (one_mem _) f e hf he ht.symm y⁻¹ hy'
      (.base _ x₀⁻¹ (inv_mem hx₀))
    refine ⟨r'.append s1, ?_⟩
    rw [CarrierWalk.hol_append, hr']
    simp only [s1, CarrierWalk.hol, one_mul, mul_inv_rev, inv_inv, ← map_inv, map_mul, mul_assoc]

private def BipartiteCarrier.holSubgroup {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : Subgroup (Monoid.Coprod A B) where
  carrier := {g | ∃ ω : CarrierWalk C 0 0, ω.hol = g}
  one_mem' := ⟨.base 0 1 (one_mem _), by simp [CarrierWalk.hol]⟩
  mul_mem' := fun ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ ↦ ⟨ω₁.append ω₂, by rw [CarrierWalk.hol_append, h₁, h₂]⟩
  inv_mem' := fun ⟨ω, h⟩ ↦ by
    obtain ⟨ω', hω'⟩ := ω.exists_inv
    exact ⟨ω', h ▸ hω'⟩

private def BipartiteCarrier.IsFolded {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) : Prop :=
  (∀ e₁ e₂ : Fin C.nE, C.src e₁ = C.src e₂ →
    C.α e₂ * (C.α e₁)⁻¹ ∈ Subgroup.closure (C.X (C.src e₁) : Set A) → e₁ = e₂) ∧
  (∀ e₁ e₂ : Fin C.nE, C.tgt e₁ = C.tgt e₂ →
    C.β e₂ * (C.β e₁)⁻¹ ∈ Subgroup.closure (C.Y (C.tgt e₁) : Set B) → e₁ = e₂)

private theorem BipartiteCarrier.isConnected_of_hom {A B : Type u} [Group A] [Group B]
    {C C' : BipartiteCarrier A B} (hconn : C.IsConnected)
    (fU : Fin (C.nU + 1) → Fin (C'.nU + 1)) (hf0 : fU 0 = 0)
    (hU_surj : Function.Surjective fU)
    (fW : Fin C.nW → Fin C'.nW) (hW_surj : Function.Surjective fW)
    (hadj : ∀ e : Fin C.nE, ∃ e' : Fin C'.nE,
      C'.src e' = fU (C.src e) ∧ C'.tgt e' = fW (C.tgt e)) :
    C'.IsConnected := by
  let φ : Fin (C.nU + 1) ⊕ Fin C.nW → Fin (C'.nU + 1) ⊕ Fin C'.nW := Sum.map fU fW
  have hφ_adj : ∀ v₁ v₂, C.Adj v₁ v₂ → C'.Adj (φ v₁) (φ v₂) := by
    rintro (u | w) (u' | w') h
    · exact False.elim h
    · rcases h with ⟨e, rfl, rfl⟩; exact hadj e
    · rcases h with ⟨e, rfl, rfl⟩; exact hadj e
    · exact False.elim h
  have hφ_rtg : ∀ v, Relation.ReflTransGen C.Adj (.inl 0) v →
      Relation.ReflTransGen C'.Adj (.inl 0) (φ v) := by
    intro v hv; induction hv with
    | refl =>
      have h0 : φ (.inl 0) = .inl 0 := congrArg Sum.inl hf0
      rw [h0]
    | @tail x y _ hxy ih => exact ih.tail (hφ_adj x y hxy)
  rintro (u' | w')
  · obtain ⟨u, rfl⟩ := hU_surj u'
    exact hφ_rtg (.inl u) (hconn (.inl u))
  · obtain ⟨w, rfl⟩ := hW_surj w'
    exact hφ_rtg (.inr w) (hconn (.inr w))

private def CarrierWalk.castEndpoints {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ u₁' u₂' : Fin (C.nU + 1)}
    (h₁ : u₁ = u₁') (h₂ : u₂ = u₂') (ω : CarrierWalk C u₁ u₂) : CarrierWalk C u₁' u₂' :=
  h₁ ▸ h₂ ▸ ω

private theorem CarrierWalk.hol_castEndpoints {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ u₁' u₂' : Fin (C.nU + 1)}
    (h₁ : u₁ = u₁') (h₂ : u₂ = u₂') (ω : CarrierWalk C u₁ u₂) :
    (ω.castEndpoints h₁ h₂).hol = ω.hol := by
  subst h₁; subst h₂; rfl

private theorem conj_mul_eq {G : Type*} [Group G] (g a b : G) :
    (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by
  simp only [mul_assoc, inv_mul_cancel_left]

private theorem CarrierWalk.map_of_gaugedHom {A B : Type u} [Group A] [Group B]
    (C C' : BipartiteCarrier A B) (fU : Fin (C.nU + 1) → Fin (C'.nU + 1))
    (gU : Fin (C.nU + 1) → A)
    (fW : Fin C.nW → Fin C'.nW) (gW : Fin C.nW → B)
    (fE : Fin C.nE → Fin C'.nE)
    (hsrc : ∀ e, C'.src (fE e) = fU (C.src e))
    (htgt : ∀ e, C'.tgt (fE e) = fW (C.tgt e))
    (hX : ∀ u x, x ∈ C.X u → gU u * x * (gU u)⁻¹ ∈ Subgroup.closure (C'.X (fU u) : Set A))
    (hY : ∀ w y, y ∈ C.Y w → gW w * y * (gW w)⁻¹ ∈ Subgroup.closure (C'.Y (fW w) : Set B))
    (hα : ∀ e, (gU (C.src e) * C.α e) * (C'.α (fE e))⁻¹ ∈
      Subgroup.closure (C'.X (fU (C.src e)) : Set A))
    (hβ : ∀ e, C'.β (fE e) * (gW (C.tgt e) * C.β e)⁻¹ ∈
      Subgroup.closure (C'.Y (fW (C.tgt e)) : Set B))
    {u₁ u₂ : Fin (C.nU + 1)} (ω : CarrierWalk C u₁ u₂) :
    ∃ ω' : CarrierWalk C' (fU u₁) (fU u₂),
      ω'.hol = .inl (gU u₁) * ω.hol * .inl (gU u₂)⁻¹ := by
  have hX_cl : ∀ u x, x ∈ Subgroup.closure (C.X u : Set A) →
      gU u * x * (gU u)⁻¹ ∈ Subgroup.closure (C'.X (fU u) : Set A) := fun u _ hx ↦
    Subgroup.closure_induction (fun z hz ↦ hX u z (Finset.mem_coe.mp hz)) (by simp)
      (fun a b _ _ ha hb ↦ conj_mul_eq (gU u) a b ▸ mul_mem ha hb)
      (fun a _ ha ↦ by
        have hi := inv_mem ha
        rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at hi) hx
  have hY_cl : ∀ w y, y ∈ Subgroup.closure (C.Y w : Set B) →
      gW w * y * (gW w)⁻¹ ∈ Subgroup.closure (C'.Y (fW w) : Set B) := fun w _ hy ↦
    Subgroup.closure_induction (fun z hz ↦ hY w z (Finset.mem_coe.mp hz)) (by simp)
      (fun a b _ _ ha hb ↦ conj_mul_eq (gW w) a b ▸ mul_mem ha hb)
      (fun a _ ha ↦ by
        have hi := inv_mem ha
        rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at hi) hy
  induction ω with
  | base u x hx =>
    exact ⟨.base (fU u) (gU u * x * (gU u)⁻¹) (hX_cl u x hx), by
      simp [CarrierWalk.hol, mul_assoc]⟩
  | @step u₁ u₂ u₃ x₀ hx₀ e f he hf ht y hy rest ih =>
    obtain ⟨rest', hrest'⟩ := ih
    have hx_pre : (gU u₁ * x₀ * (gU u₁)⁻¹) * ((gU (C.src e) * C.α e) * (C'.α (fE e))⁻¹) ∈
        Subgroup.closure (C'.X (fU u₁) : Set A) :=
      mul_mem (hX_cl u₁ x₀ hx₀) (he ▸ hα e)
    have hβf : C'.β (fE f) * (gW (C.tgt e) * C.β f)⁻¹ ∈
        Subgroup.closure (C'.Y (fW (C.tgt e)) : Set B) := by
      have hf0 := hβ f; rwa [← ht] at hf0
    have hy_mid : (C'.β (fE e) * (gW (C.tgt e) * C.β e)⁻¹) *
        (gW (C.tgt e) * y * (gW (C.tgt e))⁻¹) *
        (C'.β (fE f) * (gW (C.tgt e) * C.β f)⁻¹)⁻¹ ∈
        Subgroup.closure (C'.Y (C'.tgt (fE e)) : Set B) := by
      rw [htgt e]; exact mul_mem (mul_mem (hβ e) (hY_cl _ y hy)) (inv_mem hβf)
    have hx_post : ((gU (C.src f) * C.α f) * (C'.α (fE f))⁻¹)⁻¹ ∈
        Subgroup.closure (C'.X (fU u₂) : Set A) := hf ▸ inv_mem (hα f)
    have ht' : C'.tgt (fE e) = C'.tgt (fE f) := by rw [htgt e, htgt f, ht]
    let ω_post : CarrierWalk C' (fU u₂) (fU u₃) :=
      (CarrierWalk.base (C := C') (fU u₂) _ hx_post).append rest'
    refine ⟨.step _ hx_pre (fE e) (fE f) (by rw [hsrc, he]) (by rw [hsrc, hf]) ht' _ hy_mid
      ω_post, ?_⟩
    subst he; subst hf
    dsimp only [ω_post]
    rw [CarrierWalk.hol, CarrierWalk.hol_append, hrest', CarrierWalk.hol, CarrierWalk.hol]
    have hA1 : Monoid.Coprod.inl (gU (C.src e) * x₀ * (gU (C.src e))⁻¹ *
        (gU (C.src e) * C.α e * (C'.α (fE e))⁻¹) * C'.α (fE e)) =
        (Monoid.Coprod.inl (gU (C.src e)) : Monoid.Coprod A B) *
          Monoid.Coprod.inl (x₀ * C.α e) := by
      rw [← map_mul]; congr 1
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    have hB1 : Monoid.Coprod.inr ((C'.β (fE e))⁻¹ *
        (C'.β (fE e) * (gW (C.tgt e) * C.β e)⁻¹ * (gW (C.tgt e) * y * (gW (C.tgt e))⁻¹) *
          (C'.β (fE f) * (gW (C.tgt e) * C.β f)⁻¹)⁻¹) * C'.β (fE f)) =
        (Monoid.Coprod.inr ((C.β e)⁻¹ * y * C.β f) : Monoid.Coprod A B) := by
      congr 1
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    have hA2 : Monoid.Coprod.inl (C'.α (fE f))⁻¹ *
        (Monoid.Coprod.inl (gU (C.src f) * C.α f * (C'.α (fE f))⁻¹)⁻¹ *
          (Monoid.Coprod.inl (gU (C.src f)) * (rest.hol * Monoid.Coprod.inl (gU u₃)⁻¹))) =
        Monoid.Coprod.inl (C.α f)⁻¹ * (rest.hol * Monoid.Coprod.inl (gU u₃)⁻¹) := by
      have hleft : Monoid.Coprod.inl (C'.α (fE f))⁻¹ *
          Monoid.Coprod.inl (gU (C.src f) * C.α f * (C'.α (fE f))⁻¹)⁻¹ *
          Monoid.Coprod.inl (gU (C.src f)) = (Monoid.Coprod.inl (C.α f)⁻¹ : Monoid.Coprod A B) := by
        rw [← map_mul, ← map_mul]; congr 1
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      simp only [← mul_assoc, hleft]
    simp only [mul_assoc] at hA2
    rw [hA1, hB1]; simp only [mul_assoc]; rw [hA2]

private theorem BipartiteCarrier.holSubgroup_le_of_gaugedHom {A B : Type u} [Group A] [Group B]
    (C C' : BipartiteCarrier A B) (fU : Fin (C.nU + 1) → Fin (C'.nU + 1)) (hf0 : fU 0 = 0)
    (gU : Fin (C.nU + 1) → A) (hg0 : gU 0 = 1)
    (fW : Fin C.nW → Fin C'.nW) (gW : Fin C.nW → B)
    (fE : Fin C.nE → Fin C'.nE)
    (hsrc : ∀ e, C'.src (fE e) = fU (C.src e))
    (htgt : ∀ e, C'.tgt (fE e) = fW (C.tgt e))
    (hX : ∀ u x, x ∈ C.X u → gU u * x * (gU u)⁻¹ ∈ Subgroup.closure (C'.X (fU u) : Set A))
    (hY : ∀ w y, y ∈ C.Y w → gW w * y * (gW w)⁻¹ ∈ Subgroup.closure (C'.Y (fW w) : Set B))
    (hα : ∀ e, (gU (C.src e) * C.α e) * (C'.α (fE e))⁻¹ ∈
      Subgroup.closure (C'.X (fU (C.src e)) : Set A))
    (hβ : ∀ e, C'.β (fE e) * (gW (C.tgt e) * C.β e)⁻¹ ∈
      Subgroup.closure (C'.Y (fW (C.tgt e)) : Set B)) :
    C.holSubgroup ≤ C'.holSubgroup := by
  rintro g ⟨ω, rfl⟩
  obtain ⟨ω', hω'⟩ := ω.map_of_gaugedHom C C' fU gU fW gW fE hsrc htgt hX hY hα hβ
  refine ⟨ω'.castEndpoints hf0 hf0, ?_⟩
  rw [CarrierWalk.hol_castEndpoints, hω', hg0]
  simp

private def BipartiteCarrier.addBridge {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) (u₁ u₂ : Fin (C.nU + 1)) (a₁ : A) (b₂ : B) :
    BipartiteCarrier A B where
  nU := C.nU
  nW := C.nW + 1
  nE := C.nE + 2
  src := Fin.snoc (Fin.snoc C.src u₁) u₂
  tgt := Fin.snoc (Fin.snoc (fun e ↦ (C.tgt e).castSucc) (Fin.last C.nW)) (Fin.last C.nW)
  α := Fin.snoc (Fin.snoc C.α a₁) 1
  β := Fin.snoc (Fin.snoc C.β 1) b₂
  X := C.X
  Y := Fin.snoc C.Y ∅

private theorem BipartiteCarrier.addBridge_props {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) (hc : C.IsConnected) (u₁ u₂ : Fin (C.nU + 1)) (a₁ : A) (b₂ : B) :
    (C.addBridge u₁ u₂ a₁ b₂).IsConnected ∧
      C.holSubgroup ≤ (C.addBridge u₁ u₂ a₁ b₂).holSubgroup ∧
      (C.addBridge u₁ u₂ a₁ b₂).genSum = C.genSum ∧
      (∀ {x y} (ω : CarrierWalk C x y),
        ∃ ω' : CarrierWalk (C.addBridge u₁ u₂ a₁ b₂) x y, ω'.hol = ω.hol) ∧
      (∃ ω_b : CarrierWalk (C.addBridge u₁ u₂ a₁ b₂) u₁ u₂,
        ω_b.hol = .inl a₁ * .inr b₂) := by
  let C' := C.addBridge u₁ u₂ a₁ b₂
  let embE : Fin C.nE → Fin (C.nE + 2) := fun e ↦ e.castSucc.castSucc
  let e₁ : Fin (C.nE + 2) := (Fin.last C.nE).castSucc
  let e₂ : Fin (C.nE + 2) := Fin.last (C.nE + 1)
  have hsrc_emb : ∀ e, C'.src (embE e) = C.src e := fun e ↦ by simp [C', addBridge, embE]
  have htgt_emb : ∀ e, C'.tgt (embE e) = (C.tgt e).castSucc := fun e ↦ by simp [C', addBridge, embE]
  have hα_emb : ∀ e, C'.α (embE e) = C.α e := fun e ↦ by simp [C', addBridge, embE]
  have hβ_emb : ∀ e, C'.β (embE e) = C.β e := fun e ↦ by simp [C', addBridge, embE]
  have he₁_src : C'.src e₁ = u₁ := by simp [C', addBridge, e₁]
  have he₂_src : C'.src e₂ = u₂ := by simp [C', addBridge, e₂]
  have he₁_tgt : C'.tgt e₁ = Fin.last C.nW := by simp [C', addBridge, e₁]
  have he₂_tgt : C'.tgt e₂ = Fin.last C.nW := by simp [C', addBridge, e₂]
  have he₁_α : C'.α e₁ = a₁ := by simp [C', addBridge, e₁]
  have he₂_α : C'.α e₂ = 1 := by simp [C', addBridge, e₂]
  have he₁_β : C'.β e₁ = 1 := by simp [C', addBridge, e₁]
  have he₂_β : C'.β e₂ = b₂ := by simp [C', addBridge, e₂]
  have hc' : C'.IsConnected := by
    have hadj_old : ∀ v₁ v₂, C.Adj v₁ v₂ →
        C'.Adj (Sum.map id Fin.castSucc v₁) (Sum.map id Fin.castSucc v₂) := by
      rintro (u | w) (u' | w') h
      · exact False.elim h
      · rcases h with ⟨e, rfl, rfl⟩; exact ⟨embE e, hsrc_emb e, htgt_emb e⟩
      · rcases h with ⟨e, rfl, rfl⟩; exact ⟨embE e, hsrc_emb e, htgt_emb e⟩
      · exact False.elim h
    have hrtg : ∀ v, Relation.ReflTransGen C.Adj (.inl 0) v →
        Relation.ReflTransGen C'.Adj (.inl 0) (Sum.map id Fin.castSucc v) := by
      intro v hv; induction hv with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail (hadj_old x y hxy)
    rintro (u | w)
    · exact hrtg (.inl u) (hc (.inl u))
    · refine Fin.lastCases ?_ (fun w₀ ↦ hrtg (.inr w₀) (hc (.inr w₀))) w
      exact (hrtg (.inl u₁) (hc (.inl u₁))).tail ⟨e₁, he₁_src, he₁_tgt⟩
  have hmap : ∀ {x y} (ω : CarrierWalk C x y), ∃ ω' : CarrierWalk C' x y, ω'.hol = ω.hol := by
    intro x y ω
    obtain ⟨ω', hω'⟩ := ω.map_of_gaugedHom C C' id (fun _ ↦ 1) Fin.castSucc (fun _ ↦ 1) embE
      hsrc_emb htgt_emb
      (fun u z hz ↦ by
        simp only [one_mul, inv_one, mul_one, id]
        exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
      (fun w z hz ↦ by
        simp only [one_mul, inv_one, mul_one, C', addBridge, Fin.snoc_castSucc]
        exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
      (fun e ↦ by simp [hα_emb]) (fun e ↦ by simp [hβ_emb])
    exact ⟨ω', by simpa using hω'⟩
  have hhol : C.holSubgroup ≤ C'.holSubgroup := by
    rintro g ⟨ω, rfl⟩
    exact hmap ω
  have hgen : C'.genSum = C.genSum := by
    dsimp only [BipartiteCarrier.genSum, C', addBridge]
    rw [Fin.sum_univ_castSucc (n := C.nW)]
    simp
  have hbridge : ∃ ω_b : CarrierWalk C' u₁ u₂, ω_b.hol = .inl a₁ * .inr b₂ :=
    ⟨CarrierWalk.step (C := C') 1 (one_mem _) e₁ e₂ he₁_src he₂_src (he₁_tgt.trans he₂_tgt.symm)
      1 (one_mem _) (CarrierWalk.base (C := C') u₂ 1 (one_mem _)), by
      simp [CarrierWalk.hol, he₁_α, he₂_α, he₁_β, he₂_β]⟩
  exact ⟨hc', hhol, hgen, hmap, hbridge⟩

private def BipartiteCarrier.addSprout {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) (u₁ : Fin (C.nU + 1)) (a₁ : A) (b₂ : B) :
    BipartiteCarrier A B where
  nU := C.nU + 1
  nW := C.nW + 1
  nE := C.nE + 2
  src := Fin.snoc (Fin.snoc (fun e ↦ (C.src e).castSucc) u₁.castSucc) (Fin.last (C.nU + 1))
  tgt := Fin.snoc (Fin.snoc (fun e ↦ (C.tgt e).castSucc) (Fin.last C.nW)) (Fin.last C.nW)
  α := Fin.snoc (Fin.snoc C.α a₁) 1
  β := Fin.snoc (Fin.snoc C.β 1) b₂
  X := Fin.snoc C.X ∅
  Y := Fin.snoc C.Y ∅

private theorem BipartiteCarrier.addSprout_props {A B : Type u} [Group A] [Group B]
    (C : BipartiteCarrier A B) (hc : C.IsConnected) (u₁ : Fin (C.nU + 1)) (a₁ : A) (b₂ : B) :
    (C.addSprout u₁ a₁ b₂).IsConnected ∧
      C.holSubgroup ≤ (C.addSprout u₁ a₁ b₂).holSubgroup ∧
      (C.addSprout u₁ a₁ b₂).genSum = C.genSum ∧
      (∀ {x y} (ω : CarrierWalk C x y),
        ∃ ω' : CarrierWalk (C.addSprout u₁ a₁ b₂) x.castSucc y.castSucc, ω'.hol = ω.hol) ∧
      (∃ ω_s : CarrierWalk (C.addSprout u₁ a₁ b₂) u₁.castSucc (Fin.last (C.nU + 1)),
        ω_s.hol = .inl a₁ * .inr b₂) := by
  let C' := C.addSprout u₁ a₁ b₂
  let embE : Fin C.nE → Fin (C.nE + 2) := fun e ↦ e.castSucc.castSucc
  let e₁ : Fin (C.nE + 2) := (Fin.last C.nE).castSucc
  let e₂ : Fin (C.nE + 2) := Fin.last (C.nE + 1)
  have hsrc_emb : ∀ e, C'.src (embE e) = (C.src e).castSucc := fun e ↦ by
    simp [C', addSprout, embE]
  have htgt_emb : ∀ e, C'.tgt (embE e) = (C.tgt e).castSucc := fun e ↦ by
    simp [C', addSprout, embE]
  have hα_emb : ∀ e, C'.α (embE e) = C.α e := fun e ↦ by simp [C', addSprout, embE]
  have hβ_emb : ∀ e, C'.β (embE e) = C.β e := fun e ↦ by simp [C', addSprout, embE]
  have he₁_src : C'.src e₁ = u₁.castSucc := by simp [C', addSprout, e₁]
  have he₂_src : C'.src e₂ = Fin.last (C.nU + 1) := by simp [C', addSprout, e₂]
  have he₁_tgt : C'.tgt e₁ = Fin.last C.nW := by simp [C', addSprout, e₁]
  have he₂_tgt : C'.tgt e₂ = Fin.last C.nW := by simp [C', addSprout, e₂]
  have he₁_α : C'.α e₁ = a₁ := by simp [C', addSprout, e₁]
  have he₂_α : C'.α e₂ = 1 := by simp [C', addSprout, e₂]
  have he₁_β : C'.β e₁ = 1 := by simp [C', addSprout, e₁]
  have he₂_β : C'.β e₂ = b₂ := by simp [C', addSprout, e₂]
  have hc' : C'.IsConnected := by
    have hadj_old : ∀ v₁ v₂, C.Adj v₁ v₂ →
        C'.Adj (Sum.map Fin.castSucc Fin.castSucc v₁) (Sum.map Fin.castSucc Fin.castSucc v₂) := by
      rintro (u | w) (u' | w') h
      · exact False.elim h
      · rcases h with ⟨e, rfl, rfl⟩; exact ⟨embE e, hsrc_emb e, htgt_emb e⟩
      · rcases h with ⟨e, rfl, rfl⟩; exact ⟨embE e, hsrc_emb e, htgt_emb e⟩
      · exact False.elim h
    have hrtg : ∀ v, Relation.ReflTransGen C.Adj (.inl 0) v →
        Relation.ReflTransGen C'.Adj (.inl 0) (Sum.map Fin.castSucc Fin.castSucc v) := by
      intro v hv; induction hv with
      | refl => exact .refl
      | @tail x y _ hxy ih => exact ih.tail (hadj_old x y hxy)
    have hw_last : Relation.ReflTransGen C'.Adj (.inl 0) (.inr (Fin.last C.nW)) :=
      (hrtg (.inl u₁) (hc (.inl u₁))).tail ⟨e₁, he₁_src, he₁_tgt⟩
    rintro (u | w)
    · refine Fin.lastCases ?_ (fun u₀ ↦ hrtg (.inl u₀) (hc (.inl u₀))) u
      exact hw_last.tail ⟨e₂, he₂_src, he₂_tgt⟩
    · refine Fin.lastCases hw_last (fun w₀ ↦ hrtg (.inr w₀) (hc (.inr w₀))) w
  have hmap : ∀ {x y} (ω : CarrierWalk C x y),
      ∃ ω' : CarrierWalk C' x.castSucc y.castSucc, ω'.hol = ω.hol := by
    intro x y ω
    obtain ⟨ω', hω'⟩ := ω.map_of_gaugedHom C C' Fin.castSucc (fun _ ↦ 1) Fin.castSucc
      (fun _ ↦ 1) embE hsrc_emb htgt_emb
      (fun u z hz ↦ by
        simp only [one_mul, inv_one, mul_one, C', addSprout, Fin.snoc_castSucc]
        exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
      (fun w z hz ↦ by
        simp only [one_mul, inv_one, mul_one, C', addSprout, Fin.snoc_castSucc]
        exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
      (fun e ↦ by simp [hα_emb]) (fun e ↦ by simp [hβ_emb])
    exact ⟨ω', by simpa using hω'⟩
  have hhol : C.holSubgroup ≤ C'.holSubgroup := by
    rintro g ⟨ω, rfl⟩
    exact hmap ω
  have hgen : C'.genSum = C.genSum := by
    dsimp only [BipartiteCarrier.genSum, C', addSprout]
    rw [Fin.sum_univ_castSucc (n := C.nU + 1), Fin.sum_univ_castSucc (n := C.nW)]
    simp
  have hsprout : ∃ ω_s : CarrierWalk C' u₁.castSucc (Fin.last (C.nU + 1)),
      ω_s.hol = .inl a₁ * .inr b₂ :=
    ⟨CarrierWalk.step (C := C') 1 (one_mem _) e₁ e₂ he₁_src he₂_src (he₁_tgt.trans he₂_tgt.symm)
      1 (one_mem _) (CarrierWalk.base (C := C') (Fin.last (C.nU + 1)) 1 (one_mem _)), by
      simp [CarrierWalk.hol, he₁_α, he₂_α, he₁_β, he₂_β]⟩
  exact ⟨hc', hhol, hgen, hmap, hsprout⟩

private theorem exists_initial_carrier {A B : Type u} [Group A] [Group B]
    (S : Finset (Monoid.Coprod A B)) (hS : Subgroup.closure (S : Set (Monoid.Coprod A B)) = ⊤) :
    ∃ C : BipartiteCarrier A B, C.IsConnected ∧ C.holSubgroup = ⊤ ∧
      C.nE + C.genSum ≤ C.nU + C.nW + S.card := by
  classical
  have hopen : ∀ (g : Monoid.Coprod A B) (C : BipartiteCarrier A B) (u₀ : Fin (C.nU + 1)),
      C.IsConnected →
      ∃ (C' : BipartiteCarrier A B) (iU : Fin (C.nU + 1) → Fin (C'.nU + 1))
        (u_end : Fin (C'.nU + 1)),
        iU 0 = 0 ∧ C'.IsConnected ∧ C.holSubgroup ≤ C'.holSubgroup ∧ C'.genSum = C.genSum ∧
        C'.nE + C.nU + C.nW = C.nE + C'.nU + C'.nW ∧
        (∀ {x y} (ω : CarrierWalk C x y), ∃ ω' : CarrierWalk C' (iU x) (iU y), ω'.hol = ω.hol) ∧
        (∃ ω_g : CarrierWalk C' (iU u₀) u_end, ω_g.hol = g) := by
    intro g
    refine Monoid.Coprod.induction_on g ?_ ?_ ?_
    · intro a C u₀ hc
      obtain ⟨hc', hhol, hgen, hmap, ⟨ω_s, hω_s⟩⟩ := C.addSprout_props hc u₀ a 1
      exact ⟨C.addSprout u₀ a 1, Fin.castSucc, Fin.last (C.nU + 1), rfl, hc', hhol, hgen,
        by dsimp only [BipartiteCarrier.addSprout]; omega, hmap,
        ⟨ω_s, by simpa using hω_s⟩⟩
    · intro b C u₀ hc
      obtain ⟨hc', hhol, hgen, hmap, ⟨ω_s, hω_s⟩⟩ := C.addSprout_props hc u₀ 1 b
      exact ⟨C.addSprout u₀ 1 b, Fin.castSucc, Fin.last (C.nU + 1), rfl, hc', hhol, hgen,
        by dsimp only [BipartiteCarrier.addSprout]; omega, hmap,
        ⟨ω_s, by simpa using hω_s⟩⟩
    · intro g₁ g₂ ih₁ ih₂ C u₀ hc
      obtain ⟨C₁, i₁, u₁, hi₁0, hc₁, hhol₁, hgen₁, hbal₁, hmap₁, ⟨ω₁, hω₁⟩⟩ := ih₁ C u₀ hc
      obtain ⟨C₂, i₂, u₂, hi₂0, hc₂, hhol₂, hgen₂, hbal₂, hmap₂, ⟨ω₂, hω₂⟩⟩ := ih₂ C₁ u₁ hc₁
      obtain ⟨ω₁', hω₁'⟩ := hmap₂ ω₁
      refine ⟨C₂, i₂ ∘ i₁, u₂, by simp [hi₁0, hi₂0], hc₂, hhol₁.trans hhol₂, hgen₂.trans hgen₁,
        by omega, fun ω ↦ let ⟨ω', h'⟩ := hmap₁ ω; let ⟨ω'', h''⟩ := hmap₂ ω';
          ⟨ω'', h''.trans h'⟩,
        ⟨ω₁'.append ω₂, by rw [CarrierWalk.hol_append, hω₁', hω₁, hω₂]⟩⟩
  have hclose : ∀ (g : Monoid.Coprod A B) (C : BipartiteCarrier A B),
      C.IsConnected →
      ∃ C' : BipartiteCarrier A B, C'.IsConnected ∧
        C.holSubgroup ⊔ Subgroup.zpowers g ≤ C'.holSubgroup ∧ C'.genSum = C.genSum ∧
        C'.nE + C.nU + C.nW ≤ C.nE + C'.nU + C'.nW + 1 := by
    intro g C hc
    obtain ⟨C₁, i₁, u_end, hi₁0, hc₁, hhol₁, hgen₁, hbal₁, _, ⟨ω_g, hω_g⟩⟩ := hopen g C 0 hc
    obtain ⟨hc₂, hhol₂, hgen₂, hmap₂, ⟨ω_b, hω_b⟩⟩ := C₁.addBridge_props hc₁ u_end 0 1 1
    obtain ⟨ω_g', hω_g'⟩ := hmap₂ ω_g
    have hg_mem : g ∈ (C₁.addBridge u_end 0 1 1).holSubgroup := by
      let ω₀ := ω_g'.castEndpoints (C := C₁.addBridge u_end 0 1 1) hi₁0 rfl
      have h0 : ω₀.hol = ω_g'.hol := CarrierWalk.hol_castEndpoints _ _ ω_g'
      refine ⟨ω₀.append ω_b, (CarrierWalk.hol_append ω₀ ω_b).trans ?_⟩
      rw [h0, hω_g', hω_g, hω_b]
      simp
    exact ⟨C₁.addBridge u_end 0 1 1, hc₂,
      sup_le (hhol₁.trans hhol₂) (Subgroup.zpowers_le.mpr hg_mem),
      hgen₂.trans hgen₁, by dsimp only [BipartiteCarrier.addBridge]; omega⟩
  let C₀ : BipartiteCarrier A B :=
    { nU := 0, nW := 0, nE := 0, src := Fin.elim0, tgt := Fin.elim0,
      α := Fin.elim0, β := Fin.elim0, X := fun _ ↦ ∅, Y := Fin.elim0 }
  have hbase : C₀.IsConnected ∧ C₀.genSum = 0 ∧ C₀.nE = C₀.nU + C₀.nW :=
    ⟨fun v ↦ by
       rcases v with u | w
       · rw [Fin.eq_zero u]
       · exact Fin.elim0 w,
     by simp [BipartiteCarrier.genSum, C₀], rfl⟩
  have hfin : ∀ T : Finset (Monoid.Coprod A B),
      ∃ C : BipartiteCarrier A B, C.IsConnected ∧
        Subgroup.closure (T : Set (Monoid.Coprod A B)) ≤ C.holSubgroup ∧
        C.nE + C.genSum ≤ C.nU + C.nW + T.card := by
    intro T; refine Finset.induction_on T ?_ ?_
    · rcases hbase with ⟨hc, hgen, hbal⟩
      exact ⟨C₀, hc, by simp, by omega⟩
    · intro g T hgnot ⟨C, hc, hcl, hle⟩
      obtain ⟨C', hc', hsup, hgen, hbal⟩ := hclose g C hc
      refine ⟨C', hc', ?_, ?_⟩
      · rw [Finset.coe_insert, Subgroup.closure_le]
        rintro z (rfl | hz)
        · exact hsup (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
        · exact hsup (Subgroup.mem_sup_left (hcl (Subgroup.subset_closure hz)))
      · rw [Finset.card_insert_of_notMem hgnot]; omega
  obtain ⟨C, hc, htop, hle⟩ := hfin S
  exact ⟨C, hc, top_unique (hS ▸ htop), hle⟩

private noncomputable def collapseFin {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    Fin (n + 1) → Fin n :=
  have hqp : q ≠ p := hpq.symm
  let q' : Fin n := Classical.choose (Fin.exists_succAbove_eq hqp)
  fun x ↦ if hx : x = p then q' else Classical.choose (Fin.exists_succAbove_eq hx)

private theorem collapseFin_eq_of_eq {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    collapseFin p q hpq p = collapseFin p q hpq q := by
  simp [collapseFin, hpq.symm]

private theorem collapseFin_succAbove {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) (i : Fin n) :
    collapseFin p q hpq (p.succAbove i) = i := by
  have hne : p.succAbove i ≠ p := Fin.succAbove_ne p i
  simp only [collapseFin, dite_eq_right hne]
  exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))

private theorem succAbove_collapseFin {n : ℕ} {p q x : Fin (n + 1)} (hpq : p ≠ q) (hx : x ≠ p) :
    p.succAbove (collapseFin p q hpq x) = x := by
  simp only [collapseFin, dite_eq_right hx]
  exact Classical.choose_spec (Fin.exists_succAbove_eq hx)

private theorem collapseFin_surjective {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≠ q) :
    Function.Surjective (collapseFin p q hpq) := fun i ↦
  ⟨p.succAbove i, collapseFin_succAbove p q hpq i⟩

private theorem sum_card_collapse {α : Type*} [DecidableEq α] {n : ℕ}
    (p q : Fin (n + 1)) (hpq : p ≠ q) (Z : Fin (n + 1) → Finset α) :
    (∑ i : Fin n,
      (if i = collapseFin p q hpq q then Z (p.succAbove i) ∪ Z p
       else Z (p.succAbove i)).card) ≤
      ∑ j : Fin (n + 1), (Z j).card := by
  have hqp : q ≠ p := hpq.symm
  set q' : Fin n := Classical.choose (Fin.exists_succAbove_eq hqp)
  have hq_eq : collapseFin p q hpq q = q' := by simp [collapseFin, hqp, q']
  rw [Fin.sum_univ_succAbove _ p]
  calc ∑ i : Fin n,
        (if i = collapseFin p q hpq q then Z (p.succAbove i) ∪ Z p
         else Z (p.succAbove i)).card
      ≤ ∑ i : Fin n, ((Z (p.succAbove i)).card + if i = q' then (Z p).card else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hq_eq]; split_ifs
        · exact Finset.card_union_le _ _
        · exact le_rfl
    _ = (Z p).card + ∑ i : Fin n, (Z (p.succAbove i)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q'), add_comm]

private theorem sum_card_collapse_image {α : Type*} [DecidableEq α] {n : ℕ}
    (p q : Fin (n + 1)) (hpq : p ≠ q) (Z : Fin (n + 1) → Finset α) (f : α → α) :
    (∑ i : Fin n,
      (if i = collapseFin p q hpq q then Z (p.succAbove i) ∪ (Z p).image f
       else Z (p.succAbove i)).card) ≤
      ∑ j : Fin (n + 1), (Z j).card := by
  let Z' : Fin (n + 1) → Finset α := fun j ↦ if j = p then (Z p).image f else Z j
  calc (∑ i : Fin n,
        (if i = collapseFin p q hpq q then Z (p.succAbove i) ∪ (Z p).image f
         else Z (p.succAbove i)).card)
      = ∑ i : Fin n,
          (if i = collapseFin p q hpq q then Z' (p.succAbove i) ∪ Z' p
           else Z' (p.succAbove i)).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : p.succAbove i ≠ p := Fin.succAbove_ne p i
        simp [Z', hne]
    _ ≤ ∑ j : Fin (n + 1), (Z' j).card := sum_card_collapse p q hpq Z'
    _ ≤ ∑ j : Fin (n + 1), (Z j).card := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [Z']; split_ifs with hj
        · subst hj; exact Finset.card_image_le
        · exact le_rfl

private theorem sum_card_insert_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (Z : ι → Finset α) (i₀ : ι) (x : α) :
    ∑ i : ι, (if i = i₀ then insert x (Z i₀) else Z i).card ≤ (∑ i : ι, (Z i).card) + 1 := by
  calc ∑ i : ι, (if i = i₀ then insert x (Z i₀) else Z i).card
      ≤ ∑ i : ι, ((Z i).card + if i = i₀ then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · subst hi; exact Finset.card_insert_le _ _
        · exact le_rfl
    _ = (∑ i : ι, (Z i).card) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]

private theorem BipartiteCarrier.exists_step_of_not_isFolded {A B : Type u} [Group A] [Group B]
    {C₀ : BipartiteCarrier A B} (hc : C₀.IsConnected) (hnot : ¬ C₀.IsFolded) :
    ∃ C' : BipartiteCarrier A B, C'.IsConnected ∧ C₀.holSubgroup ≤ C'.holSubgroup ∧
      C'.nE < C₀.nE ∧ C'.nE + C'.genSum + C₀.nU + C₀.nW ≤ C₀.nE + C₀.genSum + C'.nU + C'.nW := by
  classical
  have hex_fold :
      (∃ e₁ e₂ : Fin C₀.nE, e₁ ≠ e₂ ∧ C₀.src e₁ = C₀.src e₂ ∧
        C₀.α e₂ * (C₀.α e₁)⁻¹ ∈ Subgroup.closure (C₀.X (C₀.src e₁) : Set A)) ∨
      (∃ e₁ e₂ : Fin C₀.nE, e₁ ≠ e₂ ∧ C₀.tgt e₁ = C₀.tgt e₂ ∧
        C₀.β e₂ * (C₀.β e₁)⁻¹ ∈ Subgroup.closure (C₀.Y (C₀.tgt e₁) : Set B)) := by
    by_contra hnone; rw [not_or] at hnone
    exact hnot ⟨fun e₁ e₂ hs hα ↦ by_contra fun hne ↦ hnone.1 ⟨e₁, e₂, hne, hs, hα⟩,
      fun e₁ e₂ ht hβ ↦ by_contra fun hne ↦ hnone.2 ⟨e₁, e₂, hne, ht, hβ⟩⟩
  rcases hex_fold with ⟨e₁, e₂, hne_e, hsrc_eq, hα_mem⟩ | ⟨e₁, e₂, hne_e, htgt_eq, hβ_mem⟩
  · -- Left fold at `u₀ = C₀.src e₁ = C₀.src e₂`
    obtain ⟨nE', hnE'⟩ : ∃ nE', C₀.nE = nE' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ e₁)
    rcases C₀ with ⟨nU, nW, _, src, tgt, α, β, X, Y⟩
    subst hnE'; dsimp only at e₁ e₂ hne_e hsrc_eq hα_mem
    let C : BipartiteCarrier A B := ⟨nU, nW, nE' + 1, src, tgt, α, β, X, Y⟩
    let fE : Fin (nE' + 1) → Fin nE' := collapseFin e₂ e₁ hne_e.symm
    by_cases htgt_eq : tgt e₁ = tgt e₂
    · -- Subcase 1a: `tgt e₁ = tgt e₂ = w₀`
      let w₀ := tgt e₁
      let C' : BipartiteCarrier A B :=
        { nU := nU, nW := nW, nE := nE', src := fun i ↦ src (e₂.succAbove i),
          tgt := fun i ↦ tgt (e₂.succAbove i), α := fun i ↦ α (e₂.succAbove i),
          β := fun i ↦ β (e₂.succAbove i), X := X,
          Y := fun w ↦ if w = w₀ then insert (β e₁ * (β e₂)⁻¹) (Y w₀) else Y w }
      have hsrc' : ∀ e, C'.src (fE e) = src e := fun e ↦ by
        by_cases he : e = e₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_e.symm hne_e, hsrc_eq]
        · simp only [C', fE, succAbove_collapseFin hne_e.symm he]
      have htgt' : ∀ e, C'.tgt (fE e) = tgt e := fun e ↦ by
        by_cases he : e = e₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_e.symm hne_e, htgt_eq]
        · simp only [C', fE, succAbove_collapseFin hne_e.symm he]
      have hc' : C'.IsConnected :=
        BipartiteCarrier.isConnected_of_hom hc id rfl Function.surjective_id id
          Function.surjective_id fun e ↦ ⟨fE e, hsrc' e, htgt' e⟩
      have hhol : C.holSubgroup ≤ C'.holSubgroup :=
        BipartiteCarrier.holSubgroup_le_of_gaugedHom C C' id rfl (fun _ ↦ 1) rfl id (fun _ ↦ 1) fE
          hsrc' htgt'
          (fun u z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id]
            exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun w z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id, C']
            split_ifs with hw
            · subst hw
              exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
            · exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun e ↦ by
            simp only [one_mul, id, C', fE, C]
            by_cases he : e = e₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_e.symm hne_e, ← hsrc_eq]
              exact hα_mem
            · rw [succAbove_collapseFin hne_e.symm he, mul_inv_cancel]; exact one_mem _)
          (fun e ↦ by
            simp only [one_mul, id, C', fE]
            by_cases he : e = e₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_e.symm hne_e]
              have hw_eq : tgt e₂ = w₀ := htgt_eq.symm
              rw [ite_eq_left hw_eq]
              exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            · rw [succAbove_collapseFin hne_e.symm he, mul_inv_cancel]; exact one_mem _)
      have hgen : C'.genSum ≤ C.genSum + 1 := by
        dsimp only [BipartiteCarrier.genSum, C', C]
        exact Nat.le_trans (Nat.add_le_add_left (sum_card_insert_le Y w₀ _) _) (by omega)
      refine ⟨C', hc', hhol, Nat.lt_succ_self nE', ?_⟩
      change nE' + C'.genSum + nU + nW ≤ (nE' + 1) + C.genSum + nU + nW; omega
    · -- Subcase 1b: `tgt e₁ ≠ tgt e₂`
      obtain ⟨nW', hnW'⟩ : ∃ nW', nW = nW' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ tgt e₁)
      subst hnW'
      have hne_w : tgt e₂ ≠ tgt e₁ := Ne.symm htgt_eq
      let fW : Fin (nW' + 1) → Fin nW' := collapseFin (tgt e₂) (tgt e₁) hne_w
      let b₀ : B := β e₁ * (β e₂)⁻¹
      let gW : Fin (nW' + 1) → B := fun w ↦ if w = tgt e₂ then b₀ else 1
      let C' : BipartiteCarrier A B :=
        { nU := nU, nW := nW', nE := nE',
          src := fun i ↦ src (e₂.succAbove i), tgt := fun i ↦ fW (tgt (e₂.succAbove i)),
          α := fun i ↦ α (e₂.succAbove i),
          β := fun i ↦ gW (tgt (e₂.succAbove i)) * β (e₂.succAbove i), X := X,
          Y := fun j ↦ if j = fW (tgt e₁)
            then Y ((tgt e₂).succAbove j) ∪ (Y (tgt e₂)).image (fun y ↦ b₀ * y * b₀⁻¹)
            else Y ((tgt e₂).succAbove j) }
      have hsrc' : ∀ e, C'.src (fE e) = src e := fun e ↦ by
        by_cases he : e = e₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_e.symm hne_e, hsrc_eq]
        · simp only [C', fE, succAbove_collapseFin hne_e.symm he]
      have htgt' : ∀ e, C'.tgt (fE e) = fW (tgt e) := fun e ↦ by
        by_cases he : e = e₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq, succAbove_collapseFin hne_e.symm hne_e]
          exact (collapseFin_eq_of_eq (tgt e₂) (tgt e₁) hne_w).symm
        · simp only [C', fE, succAbove_collapseFin hne_e.symm he]
      have hc' : C'.IsConnected :=
        BipartiteCarrier.isConnected_of_hom hc id rfl Function.surjective_id fW
          (collapseFin_surjective _ _ hne_w) fun e ↦ ⟨fE e, hsrc' e, htgt' e⟩
      have hhol : C.holSubgroup ≤ C'.holSubgroup :=
        BipartiteCarrier.holSubgroup_le_of_gaugedHom C C' id rfl (fun _ ↦ 1) rfl fW gW fE
          hsrc' htgt'
          (fun u z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id]
            exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun w z hz ↦ by
            by_cases hw : w = tgt e₂
            · subst hw
              have hfW_eq : fW (tgt e₂) = fW (tgt e₁) := collapseFin_eq_of_eq _ _ hne_w
              simp only [gW, C', ↓reduceIte, hfW_eq]
              exact Subgroup.subset_closure (Finset.mem_coe.mpr
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))
            · simp only [gW, ite_eq_right hw, one_mul, inv_one, mul_one, C', fW]
              have hsucc : (tgt e₂).succAbove (collapseFin (tgt e₂) (tgt e₁) hne_w w) = w :=
                succAbove_collapseFin hne_w hw
              split_ifs
              · exact Subgroup.subset_closure (Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (hsucc.symm ▸ hz)))
              · exact Subgroup.subset_closure (Finset.mem_coe.mpr (hsucc.symm ▸ hz)))
          (fun e ↦ by
            simp only [one_mul, id, C', fE, C]
            by_cases he : e = e₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_e.symm hne_e, ← hsrc_eq]
              exact hα_mem
            · rw [succAbove_collapseFin hne_e.symm he, mul_inv_cancel]; exact one_mem _)
          (fun e ↦ by
            simp only [C', fE, C]
            by_cases he : e = e₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_e.symm hne_e]
              simp only [gW, ite_eq_right htgt_eq, ↓reduceIte, one_mul, b₀]
              have h1 : β e₁ * (β e₁ * (β e₂)⁻¹ * β e₂)⁻¹ = 1 := by
                rw [inv_mul_cancel_right, mul_inv_cancel]
              rw [h1]; exact one_mem _
            · rw [succAbove_collapseFin hne_e.symm he, mul_inv_cancel]; exact one_mem _)
      have hgen : C'.genSum ≤ C.genSum :=
        Nat.add_le_add_left (sum_card_collapse_image (tgt e₂) (tgt e₁) hne_w Y
          (fun y ↦ b₀ * y * b₀⁻¹)) _
      refine ⟨C', hc', hhol, Nat.lt_succ_self nE', ?_⟩
      change nE' + C'.genSum + nU + (nW' + 1) ≤ (nE' + 1) + C.genSum + nU + nW'; omega
  · -- Right fold at `w₀ = C₀.tgt e₁ = C₀.tgt e₂`
    obtain ⟨f₁, f₂, hne_f, htgt_f, hβ_f, hne0_or_eq⟩ :
        ∃ f₁ f₂ : Fin C₀.nE, f₁ ≠ f₂ ∧ C₀.tgt f₁ = C₀.tgt f₂ ∧
          C₀.β f₂ * (C₀.β f₁)⁻¹ ∈ Subgroup.closure (C₀.Y (C₀.tgt f₁) : Set B) ∧
          (C₀.src f₁ = C₀.src f₂ ∨ (C₀.src f₁ ≠ C₀.src f₂ ∧ C₀.src f₂ ≠ 0)) := by
      by_cases hs : C₀.src e₁ = C₀.src e₂
      · exact ⟨e₁, e₂, hne_e, htgt_eq, hβ_mem, .inl hs⟩
      · by_cases h20 : C₀.src e₂ = 0
        · refine ⟨e₂, e₁, hne_e.symm, htgt_eq.symm, ?_,
            .inr ⟨Ne.symm hs, fun h10 ↦ hs (h10.trans h20.symm)⟩⟩
          rw [← htgt_eq]; have hi := inv_mem hβ_mem; rwa [mul_inv_rev, inv_inv] at hi
        · exact ⟨e₁, e₂, hne_e, htgt_eq, hβ_mem, .inr ⟨hs, h20⟩⟩
    obtain ⟨nE', hnE'⟩ : ∃ nE', C₀.nE = nE' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ f₁)
    rcases C₀ with ⟨nU, nW, _, src, tgt, α, β, X, Y⟩
    subst hnE'; dsimp only at f₁ f₂ hne_f htgt_f hβ_f hne0_or_eq
    let C : BipartiteCarrier A B := ⟨nU, nW, nE' + 1, src, tgt, α, β, X, Y⟩
    let fE : Fin (nE' + 1) → Fin nE' := collapseFin f₂ f₁ hne_f.symm
    rcases hne0_or_eq with hsrc_eq | ⟨hsrc_ne, hsrc2_ne0⟩
    · -- Subcase 2a: `src f₁ = src f₂ = u₀`
      let u₀ := src f₁
      let C' : BipartiteCarrier A B :=
        { nU := nU, nW := nW, nE := nE', src := fun i ↦ src (f₂.succAbove i),
          tgt := fun i ↦ tgt (f₂.succAbove i), α := fun i ↦ α (f₂.succAbove i),
          β := fun i ↦ β (f₂.succAbove i),
          X := fun u ↦ if u = u₀ then insert (α f₂ * (α f₁)⁻¹) (X u₀) else X u, Y := Y }
      have hsrc' : ∀ e, C'.src (fE e) = src e := fun e ↦ by
        by_cases he : e = f₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_f.symm hne_f, hsrc_eq]
        · simp only [C', fE, succAbove_collapseFin hne_f.symm he]
      have htgt' : ∀ e, C'.tgt (fE e) = tgt e := fun e ↦ by
        by_cases he : e = f₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_f.symm hne_f, htgt_f]
        · simp only [C', fE, succAbove_collapseFin hne_f.symm he]
      have hc' : C'.IsConnected :=
        BipartiteCarrier.isConnected_of_hom hc id rfl Function.surjective_id id
          Function.surjective_id fun e ↦ ⟨fE e, hsrc' e, htgt' e⟩
      have hhol : C.holSubgroup ≤ C'.holSubgroup :=
        BipartiteCarrier.holSubgroup_le_of_gaugedHom C C' id rfl (fun _ ↦ 1) rfl id (fun _ ↦ 1) fE
          hsrc' htgt'
          (fun u z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id, C']
            split_ifs with hu
            · subst hu
              exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
            · exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun w z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id]
            exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun e ↦ by
            simp only [one_mul, id, C', fE]
            by_cases he : e = f₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_f.symm hne_f]
              have hu_eq : src f₂ = u₀ := hsrc_eq.symm
              rw [ite_eq_left hu_eq]
              exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            · rw [succAbove_collapseFin hne_f.symm he, mul_inv_cancel]; exact one_mem _)
          (fun e ↦ by
            simp only [one_mul, id, C', fE]
            by_cases he : e = f₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_f.symm hne_f]
              change β f₁ * (β f₂)⁻¹ ∈ Subgroup.closure (Y (tgt f₂) : Set B)
              rw [← htgt_f]; have hi := inv_mem hβ_f; rwa [mul_inv_rev, inv_inv] at hi
            · rw [succAbove_collapseFin hne_f.symm he, mul_inv_cancel]; exact one_mem _)
      have hgen : C'.genSum ≤ C.genSum + 1 := by
        dsimp only [BipartiteCarrier.genSum, C', C]
        exact Nat.le_trans (Nat.add_le_add_right (sum_card_insert_le X u₀ _) _) (by omega)
      refine ⟨C', hc', hhol, Nat.lt_succ_self nE', ?_⟩
      change nE' + C'.genSum + nU + nW ≤ (nE' + 1) + C.genSum + nU + nW; omega
    · -- Subcase 2b: `src f₁ ≠ src f₂` and `src f₂ ≠ 0`
      obtain ⟨nU', hnU'⟩ : ∃ nU', nU = nU' + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by subst h0; exact hsrc2_ne0 (Fin.eq_zero (src f₂))
      subst hnU'
      have hne_u : src f₂ ≠ src f₁ := Ne.symm hsrc_ne
      let fU : Fin (nU' + 2) → Fin (nU' + 1) := collapseFin (src f₂) (src f₁) hne_u
      have hfU_zero : fU 0 = 0 := by
        have h0_ne : (0 : Fin (nU' + 2)) ≠ src f₂ := Ne.symm hsrc2_ne0
        have hsucc0 : (src f₂).succAbove 0 = 0 := by
          rcases Fin.exists_succ_eq.mpr hsrc2_ne0 with ⟨k, hk⟩
          rw [← hk]; exact Fin.succ_succAbove_zero k
        exact Fin.succAbove_right_injective
          ((succAbove_collapseFin hne_u h0_ne).trans hsucc0.symm)
      let a₀ : A := α f₁ * (α f₂)⁻¹
      let gU : Fin (nU' + 2) → A := fun u ↦ if u = src f₂ then a₀ else 1
      have hgU_zero : gU 0 = 1 := ite_eq_right (Ne.symm hsrc2_ne0)
      let C' : BipartiteCarrier A B :=
        { nU := nU', nW := nW, nE := nE',
          src := fun i ↦ fU (src (f₂.succAbove i)), tgt := fun i ↦ tgt (f₂.succAbove i),
          α := fun i ↦ gU (src (f₂.succAbove i)) * α (f₂.succAbove i),
          β := fun i ↦ β (f₂.succAbove i),
          X := fun j ↦ if j = fU (src f₁)
            then X ((src f₂).succAbove j) ∪ (X (src f₂)).image (fun x ↦ a₀ * x * a₀⁻¹)
            else X ((src f₂).succAbove j), Y := Y }
      have hsrc' : ∀ e, C'.src (fE e) = fU (src e) := fun e ↦ by
        by_cases he : e = f₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq, succAbove_collapseFin hne_f.symm hne_f]
          exact (collapseFin_eq_of_eq (src f₂) (src f₁) hne_u).symm
        · simp only [C', fE, succAbove_collapseFin hne_f.symm he]
      have htgt' : ∀ e, C'.tgt (fE e) = tgt e := fun e ↦ by
        by_cases he : e = f₂
        · rw [he]; simp only [C', fE, collapseFin_eq_of_eq,
            succAbove_collapseFin hne_f.symm hne_f, htgt_f]
        · simp only [C', fE, succAbove_collapseFin hne_f.symm he]
      have hc' : C'.IsConnected :=
        BipartiteCarrier.isConnected_of_hom hc fU hfU_zero (collapseFin_surjective _ _ hne_u) id
          Function.surjective_id fun e ↦ ⟨fE e, hsrc' e, htgt' e⟩
      have hhol : C.holSubgroup ≤ C'.holSubgroup :=
        BipartiteCarrier.holSubgroup_le_of_gaugedHom C C' fU hfU_zero gU hgU_zero id (fun _ ↦ 1) fE
          hsrc' htgt'
          (fun u z hz ↦ by
            by_cases hu : u = src f₂
            · subst hu
              have hfU_eq : fU (src f₂) = fU (src f₁) := collapseFin_eq_of_eq _ _ hne_u
              simp only [gU, C', ↓reduceIte, hfU_eq]
              exact Subgroup.subset_closure (Finset.mem_coe.mpr
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))
            · simp only [gU, ite_eq_right hu, one_mul, inv_one, mul_one, C', fU]
              have hsucc : (src f₂).succAbove (collapseFin (src f₂) (src f₁) hne_u u) = u :=
                succAbove_collapseFin hne_u hu
              split_ifs
              · exact Subgroup.subset_closure (Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (hsucc.symm ▸ hz)))
              · exact Subgroup.subset_closure (Finset.mem_coe.mpr (hsucc.symm ▸ hz)))
          (fun w z hz ↦ by
            simp only [one_mul, inv_one, mul_one, id]
            exact Subgroup.subset_closure (Finset.mem_coe.mpr hz))
          (fun e ↦ by
            simp only [C', fE]
            by_cases he : e = f₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_f.symm hne_f]
              change (gU (src f₂) * α f₂) * (gU (src f₁) * α f₁)⁻¹ ∈ _
              simp only [gU, ↓reduceIte, ite_eq_right hsrc_ne, one_mul, a₀]
              have h1 : α f₁ * (α f₂)⁻¹ * α f₂ * (α f₁)⁻¹ = 1 := by
                rw [inv_mul_cancel_right, mul_inv_cancel]
              rw [h1]; exact one_mem _
            · rw [succAbove_collapseFin hne_f.symm he, mul_inv_cancel]; exact one_mem _)
          (fun e ↦ by
            simp only [one_mul, id, C', fE]
            by_cases he : e = f₂
            · rw [he, collapseFin_eq_of_eq, succAbove_collapseFin hne_f.symm hne_f]
              change β f₁ * (β f₂)⁻¹ ∈ Subgroup.closure (Y (tgt f₂) : Set B)
              rw [← htgt_f]; have hi := inv_mem hβ_f; rwa [mul_inv_rev, inv_inv] at hi
            · rw [succAbove_collapseFin hne_f.symm he, mul_inv_cancel]; exact one_mem _)
      have hgen : C'.genSum ≤ C.genSum :=
        Nat.add_le_add_right (sum_card_collapse_image (src f₂) (src f₁) hne_u X
          (fun x ↦ a₀ * x * a₀⁻¹)) _
      refine ⟨C', hc', hhol, Nat.lt_succ_self nE', ?_⟩
      change nE' + C'.genSum + (nU' + 1) + nW ≤ (nE' + 1) + C.genSum + nU' + nW; omega

private theorem exists_folded_carrier {A B : Type u} [Group A] [Group B]
    (S : Finset (Monoid.Coprod A B)) (hS : Subgroup.closure (S : Set (Monoid.Coprod A B)) = ⊤) :
    ∃ C : BipartiteCarrier A B, C.IsConnected ∧ C.IsFolded ∧ C.holSubgroup = ⊤ ∧
      C.nE + C.genSum ≤ C.nU + C.nW + S.card := by
  obtain ⟨C₀, hc₀, htop₀, hle₀⟩ := exists_initial_carrier S hS
  suffices hfold : ∀ (m : ℕ) (C : BipartiteCarrier A B), C.nE = m →
      C.IsConnected → C.holSubgroup = ⊤ → C.nE + C.genSum ≤ C.nU + C.nW + S.card →
      ∃ C' : BipartiteCarrier A B, C'.IsConnected ∧ C'.IsFolded ∧ C'.holSubgroup = ⊤ ∧
        C'.nE + C'.genSum ≤ C'.nU + C'.nW + S.card from
    hfold C₀.nE C₀ rfl hc₀ htop₀ hle₀
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro C hm hc htop hle
    by_cases hf : C.IsFolded
    · exact ⟨C, hc, hf, htop, hle⟩
    · obtain ⟨C₁, hc₁, hsub₁, hlt₁, hbal₁⟩ := C.exists_step_of_not_isFolded hc hf
      have htop₁ : C₁.holSubgroup = ⊤ := top_unique (htop ▸ hsub₁)
      exact ih C₁.nE (hm ▸ hlt₁) C₁ rfl hc₁ htop₁ (by omega)

private def CarrierWalk.firstA {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B} :
    ∀ {u₁ u₂ : Fin (C.nU + 1)}, CarrierWalk C u₁ u₂ → Option A
  | _, _, .base _ _ _ => none
  | _, _, .step x₀ _ e _ _ _ _ _ _ _ => some (x₀ * C.α e)

private theorem CarrierWalk.halfLen_castEndpoints {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ u₁' u₂' : Fin (C.nU + 1)}
    (h₁ : u₁ = u₁') (h₂ : u₂ = u₂') (ω : CarrierWalk C u₁ u₂) :
    (ω.castEndpoints h₁ h₂).halfLen = ω.halfLen := by
  subst h₁; subst h₂; rfl

private abbrev CarrierWalk.IsReduced {A B : Type u} [Group A] [Group B] {C : BipartiteCarrier A B} :
    ∀ {u₁ u₂ : Fin (C.nU + 1)}, CarrierWalk C u₁ u₂ → Prop
  | _, _, .base _ _ _ => True
  | _, _, .step _ _ e f _ _ _ y _ rest =>
      (C.β e)⁻¹ * y * C.β f ≠ 1 ∧
      (∀ z ∈ rest.firstA, (C.α f)⁻¹ * z ≠ 1) ∧
      rest.IsReduced

private theorem CarrierWalk.isReduced_castEndpoints {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ u₁' u₂' : Fin (C.nU + 1)}
    (h₁ : u₁ = u₁') (h₂ : u₂ = u₂') (ω : CarrierWalk C u₁ u₂) :
    (ω.castEndpoints h₁ h₂).IsReduced ↔ ω.IsReduced := by
  subst h₁; subst h₂; rfl

private theorem CarrierWalk.isReduced_base_append {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ : Fin (C.nU + 1)} (x : A)
    (hx : x ∈ Subgroup.closure (C.X u₁ : Set A)) (ω : CarrierWalk C u₁ u₂) :
    ((CarrierWalk.base (C := C) u₁ x hx).append ω).IsReduced ↔ ω.IsReduced := by
  cases ω <;> rfl

private theorem CarrierWalk.halfLen_base_append {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} {u₁ u₂ : Fin (C.nU + 1)} (x : A)
    (hx : x ∈ Subgroup.closure (C.X u₁ : Set A)) (ω : CarrierWalk C u₁ u₂) :
    ((CarrierWalk.base (C := C) u₁ x hx).append ω).halfLen = ω.halfLen := by
  cases ω <;> rfl

private theorem CarrierWalk.exists_reduced {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} (hfold : C.IsFolded) :
    ∀ (n : ℕ) {u₁ u₂ : Fin (C.nU + 1)} (ω : CarrierWalk C u₁ u₂), ω.halfLen ≤ n →
      ∃ ω' : CarrierWalk C u₁ u₂, ω'.IsReduced ∧ ω'.halfLen ≤ ω.halfLen ∧ ω'.hol = ω.hol := by
  intro n; induction n with
  | zero =>
    intro u₁ u₂ ω hlen
    cases ω with
    | base _ x hx => exact ⟨.base u₁ x hx, trivial, le_rfl, rfl⟩
    | step _ _ _ _ _ _ _ _ _ _ => simp [CarrierWalk.halfLen] at hlen
  | succ k ih =>
    intro u₁ u₂ ω hlen
    cases ω with
    | base _ x hx => exact ⟨.base u₁ x hx, trivial, le_rfl, rfl⟩
    | @step u₁ u_mid u₂ x₀ hx₀ e f he hf ht y hy rest =>
      simp only [CarrierWalk.halfLen, Nat.add_le_add_iff_right] at hlen
      obtain ⟨rest', hred_r, hlen_r, hhol_r⟩ := ih rest hlen
      by_cases hb1 : (C.β e)⁻¹ * y * C.β f = 1
      · have hy_eq : C.β f * (C.β e)⁻¹ ∈ Subgroup.closure (C.Y (C.tgt e) : Set B) := by
          have h1 : C.β f * (C.β e)⁻¹ = y⁻¹ := by
            apply mul_left_cancel (a := (C.β e)⁻¹ * y)
            rw [← mul_assoc, hb1, one_mul, mul_assoc, mul_inv_cancel, mul_one]
          rw [h1]; exact inv_mem hy
        have hef : e = f := hfold.2 e f ht hy_eq
        have hu_eq : u_mid = u₁ := hf.symm.trans (congrArg C.src hef.symm |>.trans he)
        let rest'' : CarrierWalk C u₁ u₂ := rest'.castEndpoints hu_eq rfl
        let ω_merged : CarrierWalk C u₁ u₂ := (CarrierWalk.base (C := C) u₁ x₀ hx₀).append rest''
        have hhol_m : ω_merged.hol =
            (CarrierWalk.step x₀ hx₀ e f he hf ht y hy rest).hol := by
          rw [CarrierWalk.hol_append, CarrierWalk.hol_castEndpoints, hhol_r, CarrierWalk.hol,
            CarrierWalk.hol, hb1, hef]
          simp [mul_assoc]
        have hred_m : ω_merged.IsReduced :=
          (CarrierWalk.isReduced_base_append x₀ hx₀ rest'').mpr
            ((CarrierWalk.isReduced_castEndpoints hu_eq rfl rest').mpr hred_r)
        have hlen_m : ω_merged.halfLen ≤
            (CarrierWalk.step x₀ hx₀ e f he hf ht y hy rest).halfLen := by
          rw [CarrierWalk.halfLen_base_append, CarrierWalk.halfLen_castEndpoints,
            CarrierWalk.halfLen]
          omega
        exact ⟨ω_merged, hred_m, hlen_m, hhol_m⟩
      · cases rest' with
        | base _ x' hx' =>
          refine ⟨.step x₀ hx₀ e f he hf ht y hy (.base _ x' hx'),
            ⟨hb1, fun _ hz ↦ by simp [CarrierWalk.firstA] at hz, trivial⟩,
            by simp only [CarrierWalk.halfLen]; omega, ?_⟩
          simp only [CarrierWalk.hol] at hhol_r ⊢; rw [← hhol_r]
        | @step _ u_next _ x₁ hx₁ e' f' he' hf' ht' y' hy' r'' =>
          by_cases ha1 : (C.α f)⁻¹ * (x₁ * C.α e') = 1
          · have hx_eq : C.α e' * (C.α f)⁻¹ ∈ Subgroup.closure (C.X (C.src f) : Set A) := by
              have h1 : C.α e' * (C.α f)⁻¹ = x₁⁻¹ := by
                calc C.α e' * (C.α f)⁻¹
                    = x₁⁻¹ * (C.α f * ((C.α f)⁻¹ * (x₁ * C.α e'))) * (C.α f)⁻¹ := by
                      simp
                  _ = x₁⁻¹ := by rw [ha1, mul_one, mul_assoc, mul_inv_cancel, mul_one]
              rw [h1, hf]; exact inv_mem hx₁
            have hfe' : f = e' := hfold.1 f e' (hf.trans he'.symm) hx_eq
            have htgte' : C.tgt e = C.tgt e' := ht.trans (congrArg C.tgt hfe')
            have hy_prod : y * y' ∈ Subgroup.closure (C.Y (C.tgt e) : Set B) :=
              mul_mem hy (htgte'.symm ▸ hy')
            let ω_one : CarrierWalk C u₁ u₂ :=
              .step x₀ hx₀ e f' he hf' (htgte'.trans ht') (y * y') hy_prod r''
            have hlen_one : ω_one.halfLen ≤ k := by
              change r''.halfLen + 1 ≤ k
              change r''.halfLen + 1 ≤ rest.halfLen at hlen_r
              omega
            obtain ⟨ω_red, hred_o, hlen_o, hhol_o⟩ := ih ω_one hlen_one
            refine ⟨ω_red, hred_o, ?_, ?_⟩
            · change ω_red.halfLen ≤ r''.halfLen + 1 at hlen_o
              change r''.halfLen + 1 ≤ rest.halfLen at hlen_r
              change ω_red.halfLen ≤ rest.halfLen + 1
              omega
            · rw [hhol_o]
              dsimp only [ω_one]
              rw [CarrierWalk.hol, CarrierWalk.hol, ← hhol_r, CarrierWalk.hol]
              have hmid_cancel :
                  (Monoid.Coprod.inl (C.α f)⁻¹ : Monoid.Coprod A B) *
                    Monoid.Coprod.inl (x₁ * C.α e') = 1 := by
                rw [← map_mul, ha1, map_one]
              have hBf : C.β f = C.β e' := congrArg C.β hfe'
              calc Monoid.Coprod.inl (x₀ * C.α e) *
                      Monoid.Coprod.inr ((C.β e)⁻¹ * (y * y') * C.β f') *
                      Monoid.Coprod.inl (C.α f')⁻¹ * r''.hol
                  = Monoid.Coprod.inl (x₀ * C.α e) *
                      (Monoid.Coprod.inr ((C.β e)⁻¹ * y * C.β f) * 1 *
                        Monoid.Coprod.inr ((C.β e')⁻¹ * y' * C.β f')) *
                      Monoid.Coprod.inl (C.α f')⁻¹ * r''.hol := by
                    simp only [hBf, mul_one, ← map_mul, mul_assoc, mul_inv_cancel_left]
                _ = Monoid.Coprod.inl (x₀ * C.α e) *
                      (Monoid.Coprod.inr ((C.β e)⁻¹ * y * C.β f) *
                        (Monoid.Coprod.inl (C.α f)⁻¹ * Monoid.Coprod.inl (x₁ * C.α e')) *
                        Monoid.Coprod.inr ((C.β e')⁻¹ * y' * C.β f')) *
                      Monoid.Coprod.inl (C.α f')⁻¹ * r''.hol := by
                    rw [hmid_cancel]
                _ = _ := by simp only [mul_assoc]
          · refine ⟨.step x₀ hx₀ e f he hf ht y hy
              (.step x₁ hx₁ e' f' he' hf' ht' y' hy' r''),
              ⟨hb1, fun z hz ↦ by simp only [CarrierWalk.firstA, Option.mem_def,
                Option.some.injEq] at hz; rwa [← hz], hred_r⟩,
              by simp only [CarrierWalk.halfLen] at hlen_r ⊢; omega, ?_⟩
            conv_lhs => rw [CarrierWalk.hol, hhol_r]
            conv_rhs => rw [CarrierWalk.hol]

private noncomputable def CarrierWalk.toCoprodWordTail {A B : Type u} [Group A] [Group B]
    [DecidableEq A] [DecidableEq B] {C : BipartiteCarrier A B} :
    ∀ {u₁ u₂ : Fin (C.nU + 1)} (a_prev : A) (ω : CarrierWalk C u₁ u₂),
      (∀ z ∈ ω.firstA, a_prev * z ≠ 1) →
      ω.IsReduced →
      { w : Monoid.CoprodI.Word (fun b : Bool ↦ cond b B A) //
        w.fstIdx ≠ some true ∧
        w.prod = coprodEquivCoprodIBool A B (.inl a_prev * ω.hol) }
  | _, _, a_prev, .base _ x _, _, _ =>
    if hax : a_prev * x = 1 then
      ⟨.empty, by simp [Monoid.CoprodI.Word.fstIdx], by simp [CarrierWalk.hol, ← map_mul, hax]⟩
    else
      ⟨.cons (i := false) (a_prev * x) .empty (by simp [Monoid.CoprodI.Word.fstIdx]) hax,
       by simp, by rw [Monoid.CoprodI.Word.prod_cons]; simp [CarrierWalk.hol, ← map_mul]⟩
  | _, _, a_prev, .step x₀ _ e f _ _ _ y _ rest, ha_ne_opt, hred =>
    have ⟨hb_ne, hjunc, hred_r⟩ := hred
    have ha_ne : a_prev * (x₀ * C.α e) ≠ 1 := ha_ne_opt (x₀ * C.α e) rfl
    let ⟨w_r, hfst_r, hprod_r⟩ := rest.toCoprodWordTail (C.α f)⁻¹ hjunc hred_r
    let b_mid : cond true B A := (C.β e)⁻¹ * y * C.β f
    let w_b := Monoid.CoprodI.Word.cons (i := true) b_mid w_r hfst_r hb_ne
    let a_head : cond false B A := a_prev * (x₀ * C.α e)
    ⟨Monoid.CoprodI.Word.cons (i := false) a_head w_b (by simp [w_b]) ha_ne, by simp, by
       rw [Monoid.CoprodI.Word.prod_cons, Monoid.CoprodI.Word.prod_cons, hprod_r]
       simp [CarrierWalk.hol, a_head, b_mid, mul_assoc]⟩

private noncomputable def CarrierWalk.toCoprodWord {A B : Type u} [Group A] [Group B]
    [DecidableEq A] [DecidableEq B] {C : BipartiteCarrier A B} {u₁ u₂ : Fin (C.nU + 1)}
    (ω : CarrierWalk C u₁ u₂) (hred : ω.IsReduced) :
    { w : Monoid.CoprodI.Word (fun b : Bool ↦ cond b B A) //
      w.prod = coprodEquivCoprodIBool A B ω.hol } := by
  cases ω with
  | base _ x hx =>
    let ⟨w, _, hw⟩ :=
      (CarrierWalk.base (C := C) u₁ x hx).toCoprodWordTail 1
        (fun _ hz ↦ by simp [CarrierWalk.firstA] at hz) trivial
    exact ⟨w, by simpa using hw⟩
  | step x₀ hx₀ e f he hf ht y hy rest =>
    rcases hred with ⟨hb_ne, hjunc, hred_r⟩
    let ⟨w_r, hfst_r, hprod_r⟩ := rest.toCoprodWordTail (C.α f)⁻¹ hjunc hred_r
    let b_mid : cond true B A := (C.β e)⁻¹ * y * C.β f
    let w_b := Monoid.CoprodI.Word.cons (i := true) b_mid w_r hfst_r hb_ne
    by_cases ha_eq : x₀ * C.α e = 1
    · refine ⟨w_b, ?_⟩
      dsimp only [w_b]; rw [Monoid.CoprodI.Word.prod_cons, hprod_r]
      simp [CarrierWalk.hol, ha_eq, b_mid, mul_assoc]
    · let a_head : cond false B A := x₀ * C.α e
      refine ⟨Monoid.CoprodI.Word.cons (i := false) a_head w_b (by simp [w_b]) ha_eq, ?_⟩
      rw [Monoid.CoprodI.Word.prod_cons, Monoid.CoprodI.Word.prod_cons, hprod_r]
      simp [CarrierWalk.hol, a_head, b_mid, mul_assoc]

private theorem isFolded_surjective_fg_and_ranks {A B : Type u} [Group A] [Group B]
    {C : BipartiteCarrier A B} (hfold : C.IsFolded) (htop : C.holSubgroup = ⊤) :
    Subgroup.closure (C.X 0 : Set A) = ⊤ ∧
      (Nontrivial B → ∃ w₀ : Fin C.nW, ∃ S_B : Finset B,
        S_B.card ≤ (C.Y w₀).card ∧ Subgroup.closure (S_B : Set B) = ⊤) := by
  classical
  let M : Bool → Type u := fun b ↦ cond b B A
  let eAB := coprodEquivCoprodIBool A B
  have word_eq : ∀ {ω : CarrierWalk C 0 0} (hred : ω.IsReduced),
      (ω.toCoprodWord hred).val = Monoid.CoprodI.Word.equiv (eAB ω.hol) := fun {ω} hred ↦
    Monoid.CoprodI.Word.equiv.symm.injective
      ((ω.toCoprodWord hred).property.trans (Monoid.CoprodI.Word.equiv.symm_apply_apply _).symm)
  have hX0_top : Subgroup.closure (C.X 0 : Set A) = ⊤ := by
    rw [eq_top_iff]; intro a _
    by_cases ha1 : a = 1
    · subst ha1; exact one_mem _
    · have hmem : Monoid.Coprod.inl a ∈ C.holSubgroup := htop ▸ Subgroup.mem_top _
      rcases hmem with ⟨ω₀, hω₀⟩
      obtain ⟨ω, hred, _, hhol⟩ := ω₀.exists_reduced hfold ω₀.halfLen le_rfl
      have hω : ω.hol = Monoid.Coprod.inl a := hhol.trans hω₀
      have hlen_w : (ω.toCoprodWord hred).val.toList = [⟨false, a⟩] := by
        rw [word_eq hred, hω]
        have heAB : eAB (.inl a) = @Monoid.CoprodI.of Bool M _ false a := by simp [eAB]
        rw [heAB]
        have hw1 : (Monoid.CoprodI.Word.cons (M := M) (i := false) a .empty
            (by simp [Monoid.CoprodI.Word.fstIdx]) ha1).prod =
            @Monoid.CoprodI.of Bool M _ false a := by simp
        have heq_w : Monoid.CoprodI.Word.equiv (@Monoid.CoprodI.of Bool M _ false a) =
            Monoid.CoprodI.Word.cons (M := M) (i := false) a .empty
              (by simp [Monoid.CoprodI.Word.fstIdx]) ha1 :=
          Monoid.CoprodI.Word.equiv.symm.injective
            ((Monoid.CoprodI.Word.equiv.symm_apply_apply _).trans hw1.symm)
        rw [heq_w]; rfl
      cases ω with
      | base _ x hx =>
        have hxa : x = a := by
          have hfst := congrArg (Monoid.Coprod.fst : Monoid.Coprod A B →* A) hω
          simpa [CarrierWalk.hol] using hfst
        exact hxa ▸ hx
      | step x₀ hx₀ e f he hf ht y hy rest =>
        exfalso
        have hmem_true : (⟨true, (C.β e)⁻¹ * y * C.β f⟩ : Σ i, M i) ∈
            ((CarrierWalk.step x₀ hx₀ e f he hf ht y hy rest).toCoprodWord hred).val.toList := by
          dsimp only [CarrierWalk.toCoprodWord]; split_ifs with ha_eq <;> simp
        rw [hlen_w, List.mem_singleton] at hmem_true
        exact Bool.noConfusion (congrArg Sigma.fst hmem_true)
  refine ⟨hX0_top, fun hntB ↦ ?_⟩
  obtain ⟨b₁, hb₁_ne⟩ := exists_ne (1 : B)
  have hex_edge : ∀ b : B, b ≠ 1 →
      ∃ e f : Fin C.nE, C.src e = 0 ∧ C.src f = 0 ∧ C.tgt e = C.tgt f ∧
        C.α e ∈ Subgroup.closure (C.X 0 : Set A) ∧
        C.α f ∈ Subgroup.closure (C.X 0 : Set A) ∧
        ∃ y ∈ Subgroup.closure (C.Y (C.tgt e) : Set B), (C.β e)⁻¹ * y * C.β f = b := by
    intro b hb_ne
    have hmem : Monoid.Coprod.inr b ∈ C.holSubgroup := htop ▸ Subgroup.mem_top _
    rcases hmem with ⟨ω₀, hω₀⟩
    obtain ⟨ω, hred, _, hhol⟩ := ω₀.exists_reduced hfold ω₀.halfLen le_rfl
    have hω : ω.hol = Monoid.Coprod.inr b := hhol.trans hω₀
    have hlen_w : (ω.toCoprodWord hred).val.toList = [⟨true, b⟩] := by
      rw [word_eq hred, hω]
      have heAB : eAB (.inr b) = @Monoid.CoprodI.of Bool M _ true b := by simp [eAB]
      rw [heAB]
      have hw1 : (Monoid.CoprodI.Word.cons (M := M) (i := true) b .empty
          (by simp [Monoid.CoprodI.Word.fstIdx]) hb_ne).prod =
          @Monoid.CoprodI.of Bool M _ true b := by simp
      have heq_w : Monoid.CoprodI.Word.equiv (@Monoid.CoprodI.of Bool M _ true b) =
          Monoid.CoprodI.Word.cons (M := M) (i := true) b .empty
            (by simp [Monoid.CoprodI.Word.fstIdx]) hb_ne :=
        Monoid.CoprodI.Word.equiv.symm.injective
          ((Monoid.CoprodI.Word.equiv.symm_apply_apply _).trans hw1.symm)
      rw [heq_w]; rfl
    cases ω with
    | base _ x hx =>
      exfalso
      have hsnd := congrArg (Monoid.Coprod.snd : Monoid.Coprod A B →* B) hω
      simp only [CarrierWalk.hol, Monoid.Coprod.snd_apply_inl, Monoid.Coprod.snd_apply_inr] at hsnd
      exact hb_ne hsnd.symm
    | @step _ u_mid _ x₀ hx₀ e f he hf ht y hy rest =>
      have ha_eq1 : x₀ * C.α e = 1 := by
        by_contra ha_ne
        dsimp only [CarrierWalk.toCoprodWord] at hlen_w
        rw [dite_eq_right ha_ne] at hlen_w; simp at hlen_w
      have hαe_mem : C.α e ∈ Subgroup.closure (C.X 0 : Set A) := by
        have h1 : C.α e = x₀⁻¹ := eq_inv_of_mul_eq_one_right ha_eq1
        rw [h1]; exact inv_mem hx₀
      dsimp only [CarrierWalk.toCoprodWord] at hlen_w
      rw [dite_eq_left ha_eq1] at hlen_w
      simp only [Monoid.CoprodI.Word.cons_toList, List.cons.injEq] at hlen_w
      rcases hlen_w with ⟨hb_eq, hwr_nil⟩
      have hb_val : (C.β e)⁻¹ * y * C.β f = b := eq_of_heq (Sigma.ext_iff.mp hb_eq).2
      cases rest with
      | base _ x' hx' =>
        have hαf_eq : (C.α f)⁻¹ * x' = 1 := by
          by_contra hfx_ne
          dsimp only [CarrierWalk.toCoprodWordTail] at hwr_nil
          rw [dite_eq_right hfx_ne] at hwr_nil; simp at hwr_nil
        have hαf_mem : C.α f ∈ Subgroup.closure (C.X 0 : Set A) := by
          have h1 : C.α f = x' := inv_mul_eq_one.mp hαf_eq
          rw [h1]; exact hx'
        exact ⟨e, f, he, hf, ht, hαe_mem, hαf_mem, y, hy, hb_val⟩
      | step x₁ hx₁ e' f' he' hf' ht' y' hy' r'' =>
        exfalso; dsimp only [CarrierWalk.toCoprodWordTail] at hwr_nil; simp at hwr_nil
  have hedge_unique : ∀ e₁ e₂ : Fin C.nE, C.src e₁ = 0 → C.src e₂ = 0 →
      C.α e₁ ∈ Subgroup.closure (C.X 0 : Set A) →
      C.α e₂ ∈ Subgroup.closure (C.X 0 : Set A) → e₁ = e₂ := by
    intro e₁ e₂ hs₁ hs₂ hα₁ hα₂
    refine hfold.1 e₁ e₂ (hs₁.trans hs₂.symm) ?_
    rw [hs₁]; exact mul_mem hα₂ (inv_mem hα₁)
  obtain ⟨e₀, _, he₀_src, _, _, hα₀_mem, _, _, _, _⟩ := hex_edge b₁ hb₁_ne
  let w₀ : Fin C.nW := C.tgt e₀
  let S_B : Finset B := (C.Y w₀).image (fun y ↦ (C.β e₀)⁻¹ * y * C.β e₀)
  refine ⟨w₀, S_B, Finset.card_image_le, ?_⟩
  rw [eq_top_iff]; intro b _
  by_cases hb1 : b = 1
  · subst hb1; exact one_mem _
  · obtain ⟨e, f, he_src, hf_src, _, hαe, hαf, y, hy, hby⟩ := hex_edge b hb1
    have hee₀ : e = e₀ := hedge_unique e e₀ he_src he₀_src hαe hα₀_mem
    have hfe₀ : f = e₀ := hedge_unique f e₀ hf_src he₀_src hαf hα₀_mem
    have htgt_e : C.tgt e = w₀ := congrArg C.tgt hee₀
    rw [htgt_e] at hy
    rw [← hby, hee₀, hfe₀]
    refine Subgroup.closure_induction (fun z hz ↦ ?_) (by simp)
      (fun z₁ z₂ _ _ hz₁ hz₂ ↦ by
        have hm := mul_mem hz₁ hz₂
        have heq_z : ((C.β e₀)⁻¹ * z₁ * C.β e₀) * ((C.β e₀)⁻¹ * z₂ * C.β e₀) =
            (C.β e₀)⁻¹ * (z₁ * z₂) * C.β e₀ := by
          simp only [mul_assoc, mul_inv_cancel_left]
        rwa [heq_z] at hm)
      (fun z _ hz ↦ by
        have hi := inv_mem hz
        rwa [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at hi) hy
    exact Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩))

private theorem closure_coprod_union_eq_top {A B : Type u} [Group A] [Group B]
    {SA : Set A} {SB : Set B} (hSA : Subgroup.closure SA = ⊤) (hSB : Subgroup.closure SB = ⊤) :
    Subgroup.closure (Monoid.Coprod.inl '' SA ∪ Monoid.Coprod.inr '' SB :
      Set (Monoid.Coprod A B)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  refine Monoid.Coprod.induction_on g (fun a ↦ ?_) (fun b ↦ ?_) (fun _ _ h₁ h₂ ↦ mul_mem h₁ h₂)
  · have ha : a ∈ Subgroup.closure SA := hSA ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction (fun x hx ↦ Subgroup.subset_closure (.inl ⟨x, hx, rfl⟩))
      (by rw [map_one]; exact one_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
      (fun _ _ hx ↦ by rw [map_inv]; exact inv_mem hx) ha
  · have hb : b ∈ Subgroup.closure SB := hSB ▸ Subgroup.mem_top b
    refine Subgroup.closure_induction (fun y hy ↦ Subgroup.subset_closure (.inr ⟨y, hy, rfl⟩))
      (by rw [map_one]; exact one_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
      (fun _ _ hx ↦ by rw [map_inv]; exact inv_mem hx) hb

/-- If the free product `Monoid.Coprod A B` is finitely generated, then both free factors `A` and
`B` are finitely generated. -/
theorem fg_of_fg_coprod (A B : Type u) [Group A] [Group B] [Group.FG (Monoid.Coprod A B)] :
    Group.FG A ∧ Group.FG B := by
  obtain ⟨S, _, hS⟩ := Group.rank_spec (Monoid.Coprod A B)
  obtain ⟨C, _, hfold, htop, _⟩ := exists_folded_carrier S hS
  obtain ⟨hX0, hB_gen⟩ := isFolded_surjective_fg_and_ranks hfold htop
  refine ⟨Group.fg_iff'.mpr ⟨_, C.X 0, rfl, hX0⟩, ?_⟩
  by_cases hntB : Nontrivial B
  · obtain ⟨_, S_B, _, hSB_top⟩ := hB_gen hntB
    exact Group.fg_iff'.mpr ⟨_, S_B, rfl, hSB_top⟩
  · rw [not_nontrivial_iff_subsingleton] at hntB
    exact Group.fg_iff'.mpr ⟨_, ∅, rfl, Subsingleton.elim _ _⟩

/-- A binary free product `Monoid.Coprod A B` is finitely generated if and only if both `A` and `B`
are finitely generated. -/
theorem fg_coprod_iff (A B : Type u) [Group A] [Group B] :
    Group.FG (Monoid.Coprod A B) ↔ Group.FG A ∧ Group.FG B := by
  refine ⟨fun h ↦ @fg_of_fg_coprod A B _ _ h, fun ⟨hA, hB⟩ ↦ ?_⟩
  classical
  obtain ⟨_, SA, _, hSA⟩ := Group.fg_iff'.mp hA
  obtain ⟨_, SB, _, hSB⟩ := Group.fg_iff'.mp hB
  refine Group.fg_iff'.mpr ⟨_, SA.image Monoid.Coprod.inl ∪ SB.image Monoid.Coprod.inr, rfl, ?_⟩
  simpa only [Finset.coe_union, Finset.coe_image] using closure_coprod_union_eq_top hSA hSB

/-- **Grushko's Rank Theorem**: for any finitely generated groups `A` and `B`,
`Group.rank (Monoid.Coprod A B) = Group.rank A + Group.rank B`. -/
theorem rank_coprod_eq (A B : Type u) [Group A] [Group B] [Group.FG A] [Group.FG B]
    [Group.FG (Monoid.Coprod A B)] :
    Group.rank (Monoid.Coprod A B) = Group.rank A + Group.rank B := by
  classical
  apply le_antisymm
  · obtain ⟨SA, hcardA, hSA⟩ := Group.rank_spec A
    obtain ⟨SB, hcardB, hSB⟩ := Group.rank_spec B
    have hS_top : Subgroup.closure ((SA.image Monoid.Coprod.inl ∪ SB.image Monoid.Coprod.inr :
        Finset (Monoid.Coprod A B)) : Set (Monoid.Coprod A B)) = ⊤ := by
      simpa only [Finset.coe_union, Finset.coe_image] using closure_coprod_union_eq_top hSA hSB
    calc Group.rank (Monoid.Coprod A B)
        ≤ (SA.image Monoid.Coprod.inl ∪ SB.image Monoid.Coprod.inr).card := Group.rank_le hS_top
      _ ≤ (SA.image Monoid.Coprod.inl).card + (SB.image Monoid.Coprod.inr).card :=
          Finset.card_union_le _ _
      _ ≤ SA.card + SB.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Group.rank A + Group.rank B := by rw [hcardA, hcardB]
  · obtain ⟨S, hcardS, hS⟩ := Group.rank_spec (Monoid.Coprod A B)
    obtain ⟨C, hconn, hfold, htop, hbal⟩ := exists_folded_carrier S hS
    have hv_le_e : C.nU + C.nW ≤ C.nE := C.vertices_le_edges hconn
    have hgen_le : C.genSum ≤ S.card := by omega
    obtain ⟨hX0_top, hB_gen⟩ := isFolded_surjective_fg_and_ranks hfold htop
    have hrA : Group.rank A ≤ (C.X 0).card := Group.rank_le hX0_top
    have hcardX0 : (C.X 0).card ≤ ∑ u : Fin (C.nU + 1), (C.X u).card :=
      Finset.single_le_sum (f := fun u : Fin (C.nU + 1) ↦ (C.X u).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    by_cases hntB : Nontrivial B
    · obtain ⟨w₀, S_B, hcardSB, hSB_top⟩ := hB_gen hntB
      have hrB : Group.rank B ≤ (C.Y w₀).card := (Group.rank_le hSB_top).trans hcardSB
      have hcardYw0 : (C.Y w₀).card ≤ ∑ w : Fin C.nW, (C.Y w).card :=
        Finset.single_le_sum (f := fun w : Fin C.nW ↦ (C.Y w).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w₀)
      dsimp only [BipartiteCarrier.genSum] at hgen_le; omega
    · rw [not_nontrivial_iff_subsingleton] at hntB
      have hrB : Group.rank B = 0 := Group.rank_eq_zero B
      dsimp only [BipartiteCarrier.genSum] at hgen_le; omega

/-- If a finitely generated group `G` splits as a free product `H₁ ∗ H₂` with `H₁` and `H₂`
nontrivial, then both factors are finitely generated and have strictly smaller rank than `G`. -/
theorem rank_lt_of_mulEquiv_coprod {G H₁ H₂ : Type u} [Group G] [Group H₁] [Group H₂]
    [Group.FG G] [Nontrivial H₁] [Nontrivial H₂] (e : G ≃* Monoid.Coprod H₁ H₂) :
    ∃ (_ : Group.FG H₁) (_ : Group.FG H₂),
      Group.rank H₁ < Group.rank G ∧ Group.rank H₂ < Group.rank G := by
  have hfgC : Group.FG (Monoid.Coprod H₁ H₂) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨h1, h2⟩ := fg_of_fg_coprod H₁ H₂
  refine ⟨h1, h2, ?_⟩
  have hrank_eq : Group.rank G = Group.rank H₁ + Group.rank H₂ :=
    (Group.rank_congr e).trans (rank_coprod_eq H₁ H₂)
  have hpos₁ : 0 < Group.rank H₁ := Group.rank_pos H₁
  have hpos₂ : 0 < Group.rank H₂ := Group.rank_pos H₂
  omega

end GrushkoRank

end Group
end
