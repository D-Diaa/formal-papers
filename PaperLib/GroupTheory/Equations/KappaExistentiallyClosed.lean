module

public import PaperLib.GroupTheory.Equations.AlgebraicallyClosed
public import PaperLib.SetTheory.Cardinal.WeakPower
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.PushoutI
public import TauCeti.GroupTheory.HNNExtension

import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Free

/-!
# `κ`-Existentially Closed Groups, Multiple HNN Extensions, and Kaya–Kegel–Kuzucuoğlu Embedding

This module develops `κ`-existentially closed groups for an infinite cardinal `κ`, multiple
identity HNN extensions, directed chain colimits over linear orders, the Kaya–Kegel–Kuzucuoğlu
embedding theorem into `κ`-existentially closed groups of prescribed cardinality, and the
exponential lower bound $2^{<\kappa} \le \#G$:

1. **Systems of equations and inequations & `κ`-existentially closed groups**:
   Over `TauCeti.GroupAlgGeom.GX G X` and `TauCeti.GroupAlgGeom.eval`, we define
   `Group.IsEqIneqSolution`, `Group.IsEqIneqConsistentOver`, and `Group.IsKappaExistentiallyClosed`,
   proving isomorphism invariance, monotonicity, equivalence with `Group.IsExistentiallyClosed` at
   `κ = ℵ₀`, trivial center, `#G ≤ #(MulAut G)`, non-existence of finite `κ`-existentially closed
   groups for `ℵ₀ ≤ κ`, and simultaneous conjugation of `< κ`-sized subsets along subgroup
   isomorphisms via HNN extensions.
2. **Multiple identity HNN extensions (`Group.MultiHNN`)**:
   Given `A : I → Subgroup G`, `Group.MultiHNN G A` amalgamates the single identity HNN extensions
   `HNNExtension G (A i) (A i) (MulEquiv.refl (A i))` over `G` via `Monoid.PushoutI`, providing
   injective base embedding, `Commute (base g) (t i) ↔ g ∈ A i`, generation by base and stable
   letters, and `#(MultiHNN G A) ≤ max (max #G #I) ℵ₀`.
3. **Directed chain colimits (`Group.ChainColimit`)**:
   Specializing Mathlib's `DirectLimit` to linear-order-indexed `DirectedSystem`s of groups, we
   expose `Group.ChainColimit`, `iota`, `lift`, cardinality bounds, lifting of `< κ`-sized subsets
   below cofinality, and preservation of `IsKappaExistentiallyClosed` along cofinal families.
4. **Kaya–Kegel–Kuzucuoğlu embedding and exponential lower bound**:
   For `ℵ₁ ≤ κ`, `ℵ₀ ≤ λ`, `λ ^< κ = λ`, and `#L ≤ λ`, every group `L` embeds into a
   `κ`-existentially closed group `G` of cardinality `#G = λ`
   (`Group.exists_embedding_isKappaExistentiallyClosed_card_eq`). Conversely, every
   `κ`-existentially closed group with `ℵ₀ ≤ κ` satisfies `2 ^< κ ≤ #G`
   (`Group.two_powerlt_le_of_isKappaExistentiallyClosed`).

## Main declarations

* `Group.IsEqIneqSolution`, `Group.IsEqIneqConsistentOver`, `Group.IsKappaExistentiallyClosed`
* `Group.isKappaExistentiallyClosed_aleph0_iff_isExistentiallyClosed`,
  `Group.IsKappaExistentiallyClosed.isExistentiallyClosed`,
  `Group.IsKappaExistentiallyClosed.isAlgebraicallyClosed`,
  `Group.IsKappaExistentiallyClosed.center_eq_bot`,
  `Group.IsKappaExistentiallyClosed.card_le_card_mulAut`,
  `Group.not_isKappaExistentiallyClosed_of_finite`,
  `Group.IsKappaExistentiallyClosed.exists_conj_eq_of_mulEquiv`
* `Group.MultiHNN`, `Group.MultiHNN.base`, `Group.MultiHNN.t`,
  `Group.MultiHNN.base_injective`, `Group.MultiHNN.commute_base_t_iff`,
  `Group.MultiHNN.closure_base_union_t`, `Group.MultiHNN.mk_le`
* `Group.ChainColimit`, `Group.ChainColimit.iota`, `Group.ChainColimit.iota_injective`,
  `Group.ChainColimit.lift`, `Group.ChainColimit.exists_lift_set`,
  `Group.ChainColimit.isKappaExistentiallyClosed_of_cofinal`
* `Group.exists_embedding_isKappaExistentiallyClosed_card_eq`,
  `Group.two_powerlt_le_of_isKappaExistentiallyClosed`,
  `Group.exists_isKappaExistentiallyClosed_aleph_one`,
  `Group.not_isKappaExistentiallyClosed_zmod2`
-/

@[expose] public section

open Cardinal Monoid.Coprod Subgroup TauCeti TauCeti.GroupAlgGeom
open scoped Cardinal Ordinal

universe u v

namespace Group

/-! ### 0. Internal Cardinality and Word-Support Helpers -/

private theorem add_le_max_aleph0 (a b : Cardinal.{u}) : a + b ≤ max (max a b) ℵ₀ :=
  (add_le_add ((le_max_left a b).trans (le_max_left _ _))
    ((le_max_right a b).trans (le_max_left _ _))).trans_eq (Cardinal.add_eq_self (le_max_right _ _))

private theorem mk_freeGroup_le (α : Type u) : #(FreeGroup α) ≤ max #α ℵ₀ := by
  by_cases hα : Nonempty α
  · exact (Cardinal.mk_freeGroup α).le
  · rw [not_nonempty_iff] at hα
    have h1 : ∀ z : FreeGroup α, z = 1 := fun z ↦ by
      induction z using FreeGroup.induction_on with
      | one => rfl | of a => exact isEmptyElim a | inv_of a => exact isEmptyElim a
      | mul _ _ hx hy => rw [hx, hy, mul_one]
    exact ((Cardinal.mk_le_of_injective (f := fun _ : FreeGroup α ↦ PUnit.unit)
      fun x y _ ↦ (h1 x).trans (h1 y).symm).trans_eq Cardinal.mk_punit).trans
      (Cardinal.one_lt_aleph0.le.trans (le_max_right _ _))

private theorem mk_subgroup_closure_le {G : Type u} [Group G] (S : Set G) :
    #(Subgroup.closure S) ≤ max #S ℵ₀ := by
  let f : FreeGroup S →* Subgroup.closure S :=
    (FreeGroup.lift (fun s : S ↦ s.1)).codRestrict (Subgroup.closure S) fun w ↦ by
      have h : FreeGroup.lift (fun s : S ↦ s.1) w ∈ (FreeGroup.lift (fun s : S ↦ s.1)).range :=
        ⟨w, rfl⟩
      rwa [FreeGroup.range_lift_eq_closure, Subtype.range_coe] at h
  refine (Cardinal.mk_le_of_surjective (f := f) fun ⟨g, hg⟩ ↦ ?_).trans (mk_freeGroup_le S)
  rw [← Subtype.range_coe (s := S), ← FreeGroup.range_lift_eq_closure] at hg
  obtain ⟨w, hw⟩ := hg; exact ⟨w, Subtype.ext hw⟩

private theorem mk_le_of_closure_eq_top {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) : #G ≤ max #S ℵ₀ := by
  rw [show #G = #(Subgroup.closure S) by
    rw [hS]; exact (Cardinal.mk_congr Subgroup.topEquiv.toEquiv).symm]
  exact mk_subgroup_closure_le S

private theorem mk_gx_le (G X : Type u) [Group G] : #(GX G X) ≤ max (max #G #X) ℵ₀ := by
  have hgen : Subgroup.closure (Set.range (inl : G →* GX G X) ∪
      Set.range (inr : FreeGroup X →* GX G X)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    induction x using Monoid.Coprod.induction_on with
    | inl g => exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
    | inr h => exact Subgroup.subset_closure (Or.inr ⟨h, rfl⟩)
    | mul _ _ hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)
  refine (mk_le_of_closure_eq_top hgen).trans (max_le ((Cardinal.mk_union_le _ _).trans <|
    (add_le_add Cardinal.mk_range_le (Cardinal.mk_range_le.trans (mk_freeGroup_le X))).trans ?_)
    (le_max_right _ _))
  exact (add_le_max_aleph0 #G (max #X ℵ₀)).trans (max_le (max_le
    ((le_max_left _ _).trans (le_max_left _ _))
    (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))) (le_max_right _ _))

private theorem mk_pushoutI_le {I H : Type u} {F : I → Type u}
    [Group H] [∀ i, Group (F i)] (φ : ∀ i, H →* F i) :
    #(Monoid.PushoutI φ) ≤ max (max #H (Cardinal.sum fun i ↦ #(F i))) ℵ₀ := by
  let S : Set (Monoid.PushoutI φ) :=
    Set.range (Monoid.PushoutI.base φ) ∪ ⋃ i : I, Set.range (Monoid.PushoutI.of (φ := φ) i)
  have hgen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]; intro x _
    induction x using Monoid.PushoutI.induction_on with
    | of i g => exact Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, g, rfl⟩))
    | base h => exact Subgroup.subset_closure (Or.inl ⟨h, rfl⟩)
    | mul _ _ hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)
  refine (mk_le_of_closure_eq_top hgen).trans (max_le ((Cardinal.mk_union_le _ _).trans
    ((add_le_add Cardinal.mk_range_le ?_).trans (add_le_max_aleph0 _ _))) (le_max_right _ _))
  exact Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_sum _ _ fun _ ↦ Cardinal.mk_range_le)

private theorem exists_finset_vars_gx {G : Type u} [Group G] {X : Type u} (w : GX G X) :
    ∃ s : Finset X, ∀ {H : Type u} [Group H] (ι : G →* H) (v₁ v₂ : X → H),
      (∀ x ∈ s, v₁ x = v₂ x) → eval ι v₁ w = eval ι v₂ w := by
  classical
  induction w using Monoid.Coprod.induction_on with
  | inl _ => exact ⟨∅, fun _ _ _ _ ↦ by simp⟩
  | inr fw =>
    induction fw using FreeGroup.induction_on with
    | one => exact ⟨∅, fun _ _ _ _ ↦ by simp⟩
    | of x => exact ⟨{x}, fun _ _ _ h ↦ by simp [h x (Finset.mem_singleton_self x)]⟩
    | inv_of x => exact ⟨{x}, fun _ _ _ h ↦ by simp [h x (Finset.mem_singleton_self x)]⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁⟩ := ih₁; obtain ⟨s₂, hs₂⟩ := ih₂
      exact ⟨s₁ ∪ s₂, fun ι v₁ v₂ h ↦ by
        rw [map_mul, map_mul, map_mul,
          hs₁ ι v₁ v₂ fun x hx ↦ h x (Finset.mem_union_left _ hx),
          hs₂ ι v₁ v₂ fun x hx ↦ h x (Finset.mem_union_right _ hx)]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁; obtain ⟨s₂, hs₂⟩ := ih₂
    exact ⟨s₁ ∪ s₂, fun ι v₁ v₂ h ↦ by
      rw [map_mul, map_mul,
        hs₁ ι v₁ v₂ fun x hx ↦ h x (Finset.mem_union_left _ hx),
        hs₂ ι v₁ v₂ fun x hx ↦ h x (Finset.mem_union_right _ hx)]⟩

private theorem exists_finset_coeffs_gx {H : Type u} [Group H] {X : Type u} (w : GX H X) :
    ∃ s : Finset H, ∀ {K : Type u} [Group K] (j : K →* H),
      (∀ g ∈ s, g ∈ Set.range j) → ∃ w₀ : GX K X, Monoid.Coprod.map j (.id _) w₀ = w := by
  classical
  induction w using Monoid.Coprod.induction_on with
  | inl g =>
    refine ⟨{g}, fun j hj ↦ ?_⟩
    obtain ⟨k, hk⟩ := hj g (Finset.mem_singleton_self g); exact ⟨inl k, by simp [hk]⟩
  | inr fw => exact ⟨∅, fun _ _ ↦ ⟨inr fw, by simp⟩⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁; obtain ⟨s₂, hs₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, fun j hj ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := hs₁ j fun g hg ↦ hj g (Finset.mem_union_left _ hg)
    obtain ⟨u₂, hu₂⟩ := hs₂ j fun g hg ↦ hj g (Finset.mem_union_right _ hg)
    exact ⟨u₁ * u₂, by rw [map_mul, hu₁, hu₂]⟩

private theorem mk_iUnion_finset_lt {α β : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {S : Set α} (hS : #S < κ) (f : α → Finset β) : #(⋃ w : S, (f w.1 : Set β)) < κ := by
  by_cases hκ_eq : κ = ℵ₀
  · subst hκ_eq
    have : Finite S := (Cardinal.lt_aleph0_iff_set_finite.mp hS).to_subtype
    exact Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_iUnion fun w : S ↦ (f w.1).finite_toSet)
  · have hsup : (⨆ w : S, #((f w.1 : Set β))) ≤ ℵ₀ :=
      ciSup_le' fun w ↦ (Cardinal.lt_aleph0_iff_set_finite.mpr (f w.1).finite_toSet).le
    exact Cardinal.mk_iUnion_le_sum_mk.trans_lt <| (Cardinal.sum_le_mk_mul_iSup _).trans_lt <|
      ((mul_le_mul' le_rfl hsup).trans
        (Cardinal.mul_le_of_le (le_max_right _ _) (le_max_left _ _) (le_max_right _ _))).trans_lt
        (max_lt hS (lt_of_le_of_ne hκ (Ne.symm hκ_eq)))

/-! ### 1. Systems of Equations and Inequations and `κ`-Existentially Closed Groups -/

section KappaExistentiallyClosed

/-- A valuation `v : X → H` is a solution of `(eqs, ineqs)` over `G` along `ι : G →* H` if every
word in `eqs` evaluates to `1` and every word in `ineqs` evaluates to a non-identity element. -/
def IsEqIneqSolution {G : Type u} [Group G] {H : Type v} [Group H] {X : Type*}
    (ι : G →* H) (eqs ineqs : Set (GX G X)) (v : X → H) : Prop :=
  (∀ w ∈ eqs, eval ι v w = 1) ∧ (∀ w ∈ ineqs, eval ι v w ≠ 1)

/-- Definitional unfolding of `Group.IsEqIneqSolution`. -/
theorem isEqIneqSolution_def {G : Type u} [Group G] {H : Type v} [Group H] {X : Type*}
    (ι : G →* H) (eqs ineqs : Set (GX G X)) (v : X → H) :
    IsEqIneqSolution ι eqs ineqs v =
      ((∀ w ∈ eqs, eval ι v w = 1) ∧ (∀ w ∈ ineqs, eval ι v w ≠ 1)) := by rfl

@[simp, grind =]
theorem isEqIneqSolution_iff {G : Type u} [Group G] {H : Type v} [Group H] {X : Type*}
    {ι : G →* H} {eqs ineqs : Set (GX G X)} {v : X → H} :
    IsEqIneqSolution ι eqs ineqs v ↔
      (∀ w ∈ eqs, eval ι v w = 1) ∧ (∀ w ∈ ineqs, eval ι v w ≠ 1) := by rfl

/-- Postcomposing a solution with an injective group homomorphism preserves and reflects
solutions. -/
theorem isEqIneqSolution_comp_iff {G : Type u} [Group G] {H K : Type*} [Group H] [Group K]
    {X : Type*} {ι : G →* H} {eqs ineqs : Set (GX G X)} {v : X → H}
    {f : H →* K} (hf : Function.Injective f) :
    IsEqIneqSolution (f.comp ι) eqs ineqs (f ∘ v) ↔ IsEqIneqSolution ι eqs ineqs v := by
  have hev : ∀ w : GX G X, eval (f.comp ι) (f ∘ v) w = f (eval ι v w) := fun w ↦
    (DFunLike.congr_fun (MonoidHom.comp_eval f) w).symm
  simp only [isEqIneqSolution_iff, hev, ne_eq, map_eq_one_iff f hf]

/-- A system `(eqs, ineqs)` of equations and inequations in `GX G X` is consistent over `G` if
there exists an overgroup `H : Type u` with an injective homomorphism `ι : G →* H` carrying a
solution `v : X → H`. -/
def IsEqIneqConsistentOver {G : Type u} [Group G] {X : Type u}
    (eqs ineqs : Set (GX G X)) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
    Function.Injective ι ∧ IsEqIneqSolution ι eqs ineqs v

/-- Definitional unfolding of `Group.IsEqIneqConsistentOver`. -/
theorem isEqIneqConsistentOver_def {G : Type u} [Group G] {X : Type u}
    (eqs ineqs : Set (GX G X)) :
    IsEqIneqConsistentOver eqs ineqs =
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ IsEqIneqSolution ι eqs ineqs v := by rfl

@[simp, grind =]
theorem isEqIneqConsistentOver_iff {G : Type u} [Group G] {X : Type u}
    {eqs ineqs : Set (GX G X)} :
    IsEqIneqConsistentOver eqs ineqs ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ IsEqIneqSolution ι eqs ineqs v := by rfl

/-- Any solution in `G` itself witnesses consistency over `G`. -/
theorem IsEqIneqSolution.isEqIneqConsistentOver {G : Type u} [Group G] {X : Type u}
    {eqs ineqs : Set (GX G X)} {v : X → G} (hv : IsEqIneqSolution (.id G) eqs ineqs v) :
    IsEqIneqConsistentOver eqs ineqs :=
  ⟨G, inferInstance, .id G, v, Function.injective_id, hv⟩

/-- The empty system of equations and inequations is always consistent over `G`. -/
theorem isEqIneqConsistentOver_empty (G X : Type u) [Group G] :
    IsEqIneqConsistentOver (∅ : Set (GX G X)) ∅ :=
  ⟨G, inferInstance, .id G, fun _ ↦ 1, Function.injective_id, by simp⟩

/-- The contradictory inequation `1 ≠ 1` is inconsistent over every group `G`. -/
theorem not_isEqIneqConsistentOver_singleton_one_ineq (G X : Type u) [Group G] :
    ¬ IsEqIneqConsistentOver (∅ : Set (GX G X)) {1} := fun ⟨_, _, _, _, _, _, hineq⟩ ↦
  hineq 1 rfl (map_one _)

/-- A group `G : Type u` is **`κ`-existentially closed** if every system `(eqs, ineqs)` over `G`
of total cardinality `#eqs + #ineqs < κ` consistent over `G` already has a solution in `G`. -/
def IsKappaExistentiallyClosed (G : Type u) [Group G] (κ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) (eqs ineqs : Set (GX G X)),
    #eqs + #ineqs < κ → IsEqIneqConsistentOver eqs ineqs →
      ∃ v : X → G, IsEqIneqSolution (.id G) eqs ineqs v

/-- Definitional unfolding of `Group.IsKappaExistentiallyClosed`. -/
theorem isKappaExistentiallyClosed_def (G : Type u) [Group G] (κ : Cardinal.{u}) :
    IsKappaExistentiallyClosed G κ =
      ∀ (X : Type u) (eqs ineqs : Set (GX G X)),
        #eqs + #ineqs < κ → IsEqIneqConsistentOver eqs ineqs →
          ∃ v : X → G, IsEqIneqSolution (.id G) eqs ineqs v := by rfl

@[simp, grind =]
theorem isKappaExistentiallyClosed_iff {G : Type u} [Group G] {κ : Cardinal.{u}} :
    IsKappaExistentiallyClosed G κ ↔
      ∀ (X : Type u) (eqs ineqs : Set (GX G X)),
        #eqs + #ineqs < κ → IsEqIneqConsistentOver eqs ineqs →
          ∃ v : X → G, IsEqIneqSolution (.id G) eqs ineqs v := by rfl

/-- `κ`-existential closedness is antitone in the cardinal parameter `κ`. -/
theorem IsKappaExistentiallyClosed.mono {G : Type u} [Group G] {κ₁ κ₂ : Cardinal.{u}}
    (hκ : κ₁ ≤ κ₂) (hG : IsKappaExistentiallyClosed G κ₂) :
    IsKappaExistentiallyClosed G κ₁ :=
  fun X eqs ineqs hcard hcons ↦ hG X eqs ineqs (hcard.trans_le hκ) hcons

/-- Transport of `Group.IsKappaExistentiallyClosed` across a group isomorphism `e : G ≃* H`. -/
theorem IsKappaExistentiallyClosed.of_mulEquiv {G H : Type u} [Group G] [Group H]
    {κ : Cardinal.{u}} (hG : IsKappaExistentiallyClosed G κ) (e : G ≃* H) :
    IsKappaExistentiallyClosed H κ := by
  intro X eqs ineqs hcard hcons
  let σ : GX H X →* GX G X := Monoid.Coprod.map e.symm.toMonoidHom (.id _)
  have hconsG : IsEqIneqConsistentOver (σ '' eqs) (σ '' ineqs) := by
    obtain ⟨K, instK, ι, v, hι, heq, hineq⟩ := hcons
    have hhom : (eval (ι.comp e.toMonoidHom) v).comp σ = eval ι v :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [σ])
        (FreeGroup.ext_hom _ _ fun _ ↦ by simp [σ])
    refine ⟨K, instK, ι.comp e.toMonoidHom, v, hι.comp e.injective, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; rw [← MonoidHom.comp_apply, hhom]; exact heq w hw
    · rintro _ ⟨w, hw, rfl⟩; rw [← MonoidHom.comp_apply, hhom]; exact hineq w hw
  obtain ⟨vG, hvG_eq, hvG_ineq⟩ := hG X (σ '' eqs) (σ '' ineqs)
    ((add_le_add Cardinal.mk_image_le Cardinal.mk_image_le).trans_lt hcard) hconsG
  have hhom : e.toMonoidHom.comp ((eval (.id G) vG).comp σ) = eval (.id H) (e ∘ vG) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [σ])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [σ])
  refine ⟨e ∘ vG, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← DFunLike.congr_fun hhom w, MonoidHom.comp_apply, MonoidHom.comp_apply,
      hvG_eq (σ w) ⟨w, hw, rfl⟩, map_one]
  · rw [← DFunLike.congr_fun hhom w, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, ne_eq, map_eq_one_iff e e.injective]
    exact hvG_ineq (σ w) ⟨w, hw, rfl⟩

/-- A group `G` is `ℵ₀`-existentially closed if and only if `G` is existentially closed
(`Group.IsExistentiallyClosed`). -/
theorem isKappaExistentiallyClosed_aleph0_iff_isExistentiallyClosed {G : Type u} [Group G] :
    IsKappaExistentiallyClosed G ℵ₀ ↔ IsExistentiallyClosed G := by
  classical
  constructor
  · intro hK; rw [isExistentiallyClosed_iff]; intro n m S c hcons
    let Z : Type u := ULift.{u} (Fin n)
    let tr : FreeGroup (Fin n ⊕ Fin m) →* GX G Z :=
      FreeGroup.lift (Sum.elim (fun i ↦ inr (FreeGroup.of (ULift.up i))) (fun a ↦ inl (c a)))
    have htr : ∀ {H : Type u} [Group H] (ι : G →* H) (v : Z → H) (w : FreeGroup (Fin n ⊕ Fin m)),
        eval ι v (tr w) = EqIneqSystem.eval (fun i ↦ v (ULift.up i)) (ι ∘ c) w := by
      intro H _ ι v w; rw [← MonoidHom.comp_apply]; congr 1
      exact FreeGroup.ext_hom _ _ (by rintro (_ | _) <;> simp [tr])
    let eqs : Set (GX G Z) := {w | w ∈ S.eqs.map tr}
    let ineqs : Set (GX G Z) := {w | w ∈ S.ineqs.map tr}
    have hcard : #eqs + #ineqs < ℵ₀ :=
      Cardinal.add_lt_aleph0 (Cardinal.lt_aleph0_iff_set_finite.mpr (S.eqs.map tr).finite_toSet)
        (Cardinal.lt_aleph0_iff_set_finite.mpr (S.ineqs.map tr).finite_toSet)
    have hcons' : IsEqIneqConsistentOver eqs ineqs := by
      obtain ⟨H, instH, ι, v, hι, hsol⟩ := EqIneqSystem.isConsistentOver_iff.mp hcons
      obtain ⟨heq, hineq⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hsol
      refine ⟨H, instH, ι, fun z ↦ v z.down, hι, ?_, ?_⟩
      · intro w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; rw [htr]; exact heq u hu
      · intro w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; rw [htr]; exact hineq u hu
    obtain ⟨v, hv_eq, hv_ineq⟩ := hK Z eqs ineqs hcard hcons'
    exact ⟨fun i ↦ v (ULift.up i), EqIneqSystem.isSolution_of_forall _ _ _
      (fun u hu ↦ by simpa [htr] using hv_eq (tr u) (List.mem_map_of_mem hu))
      (fun u hu ↦ by simpa [htr] using hv_ineq (tr u) (List.mem_map_of_mem hu))⟩
  · intro hEC X eqs ineqs hcard hcons
    have heqs_fin : eqs.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (le_self_add.trans_lt hcard)
    have hineqs_fin : ineqs.Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (le_add_self.trans_lt hcard)
    choose supp hsupp using fun w : GX G X ↦ exists_finset_vars_gx w
    let vars : Finset X := (heqs_fin.toFinset ∪ hineqs_fin.toFinset).biUnion supp
    have htoF_ex : ∀ w : GX G X, ∃ u : FreeGroup (vars ⊕ G),
        ∀ {H : Type u} [Group H] (ι : G →* H) (v : X → H),
          EqIneqSystem.eval (fun y : vars ↦ v y.1) ι u =
            eval ι (fun x ↦ if hx : x ∈ vars then v x else 1) w := by
      intro w
      induction w using Monoid.Coprod.induction_on with
      | inl g => exact ⟨FreeGroup.of (Sum.inr g), fun _ _ ↦ by simp⟩
      | inr fw =>
        refine ⟨FreeGroup.lift (fun x : X ↦
          if hx : x ∈ vars then FreeGroup.of (Sum.inl ⟨x, hx⟩) else 1) fw, fun ι v ↦ ?_⟩
        rw [eval_inr, ← MonoidHom.comp_apply]; congr 1
        exact FreeGroup.ext_hom _ _ fun x ↦ by by_cases hx : x ∈ vars <;> simp [hx]
      | mul _ _ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁; obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ * u₂, fun ι v ↦ by rw [map_mul, map_mul, hu₁ ι v, hu₂ ι v]⟩
    choose toF htoF using htoF_ex
    have htoF_mem : ∀ {w : GX G X}, (w ∈ eqs ∨ w ∈ ineqs) →
        ∀ {H : Type u} [Group H] (ι : G →* H) (v : X → H),
          EqIneqSystem.eval (fun y : vars ↦ v y.1) ι (toF w) = eval ι v w := by
      intro w hw H _ ι v
      rw [htoF w ι v]
      refine hsupp w ι _ _ fun x hx ↦ ?_
      have hxv : x ∈ vars := Finset.mem_biUnion.mpr ⟨w, Finset.mem_union.mpr
        (hw.imp heqs_fin.mem_toFinset.mpr hineqs_fin.mem_toFinset.mpr), hx⟩
      simp [hxv]
    let sys : EqIneqSystem vars G :=
      ⟨heqs_fin.toFinset.toList.map toF, hineqs_fin.toFinset.toList.map toF⟩
    have hcons_sys : sys.IsConsistentOver (id : G → G) := by
      obtain ⟨H, instH, ι, v, hι, heq, hineq⟩ := hcons
      refine EqIneqSystem.isConsistentOver_iff.mpr ⟨H, instH, ι, fun y : vars ↦ v y.1, hι,
        EqIneqSystem.isSolution_of_forall _ _ _ ?_ ?_⟩ <;>
        simp only [sys, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset] <;>
        rintro _ ⟨w, hw, rfl⟩
      · rw [show ι ∘ (id : G → G) = ι from rfl, htoF_mem (Or.inl hw)]; exact heq w hw
      · rw [show ι ∘ (id : G → G) = ι from rfl, htoF_mem (Or.inr hw)]; exact hineq w hw
    obtain ⟨v₀, hv₀⟩ := (isExistentiallyClosed_iff_forall_finite.mp hEC) vars G sys id hcons_sys
    obtain ⟨hv₀_eq, hv₀_ineq⟩ := (EqIneqSystem.isSolution_iff _ _ _).mp hv₀
    let v : X → G := fun x ↦ if hx : x ∈ vars then v₀ ⟨x, hx⟩ else 1
    have hv_rest : (fun y : vars ↦ v y.1) = v₀ := funext fun y ↦ by simp [v, y.2]
    refine ⟨v, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [← htoF_mem (Or.inl hw) (.id G) v, hv_rest]
      exact hv₀_eq (toF w)
        (List.mem_map_of_mem (Finset.mem_toList.mpr (heqs_fin.mem_toFinset.mpr hw)))
    · rw [← htoF_mem (Or.inr hw) (.id G) v, hv_rest]
      exact hv₀_ineq (toF w)
        (List.mem_map_of_mem (Finset.mem_toList.mpr (hineqs_fin.mem_toFinset.mpr hw)))

/-- Every `κ`-existentially closed group with `ℵ₀ ≤ κ` is existentially closed. -/
theorem IsKappaExistentiallyClosed.isExistentiallyClosed {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed G κ) :
    IsExistentiallyClosed G :=
  isKappaExistentiallyClosed_aleph0_iff_isExistentiallyClosed.mp (hG.mono hκ)

/-- Every `κ`-existentially closed group with `ℵ₀ ≤ κ` is algebraically closed. -/
theorem IsKappaExistentiallyClosed.isAlgebraicallyClosed {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed G κ) :
    IsAlgebraicallyClosed G :=
  isExistentiallyClosed_iff_isAlgebraicallyClosed.mp (hG.isExistentiallyClosed hκ)

/-- Every `κ`-existentially closed group with `ℵ₀ ≤ κ` has trivial center. -/
theorem IsKappaExistentiallyClosed.center_eq_bot {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed G κ) :
    Subgroup.center G = ⊥ :=
  (hG.isAlgebraicallyClosed hκ).center_eq_bot

/-- Every `κ`-existentially closed group with `ℵ₀ ≤ κ` satisfies `#G ≤ #(MulAut G)`, since the
conjugation homomorphism `MulAut.conj : G →* MulAut G` is injective when the center is trivial. -/
theorem IsKappaExistentiallyClosed.card_le_card_mulAut {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed G κ) :
    #G ≤ #(MulAut G) := by
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hcenter : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun x ↦ by
      have hx := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
      simp only [MulAut.conj_apply, MulAut.one_apply] at hx
      exact eq_mul_inv_iff_mul_eq.mp hx.symm
    rwa [hG.center_eq_bot hκ, Subgroup.mem_bot] at hcenter
  exact Cardinal.mk_le_of_injective hinj

/-- No finite group is `κ`-existentially closed for any infinite cardinal `κ ≥ ℵ₀`. -/
theorem not_isKappaExistentiallyClosed_of_finite (G : Type u) [Group G] [Finite G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ¬ IsKappaExistentiallyClosed G κ := fun hG ↦
  not_isAlgebraicallyClosed_of_finite G (hG.isAlgebraicallyClosed hκ)

/-- **Simultaneous conjugation of `< κ`-sized subsets**: in a `κ`-existentially closed group `G`,
any subgroup isomorphism `e : A ≃* B` is realized on every subset `S ⊆ A` of cardinality `#S < κ`
by inner conjugation `h * a * h⁻¹ = e a` for some `h : G`. -/
theorem IsKappaExistentiallyClosed.exists_conj_eq_of_mulEquiv {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hG : IsKappaExistentiallyClosed G κ)
    {A B : Subgroup G} (e : A ≃* B) {S : Set A} (hS : #S < κ) :
    ∃ h : G, ∀ a ∈ S, h * (a : G) * h⁻¹ = (e a : G) := by
  let X : Type u := PUnit.{u + 1}
  let xVar : GX G X := inr (FreeGroup.of PUnit.unit)
  let eqs : Set (GX G X) := (fun a : A ↦ xVar * inl (a : G) * xVar⁻¹ * (inl (e a : G))⁻¹) '' S
  have hcard : #eqs + #(∅ : Set (GX G X)) < κ := by
    rw [Cardinal.mk_eq_zero (∅ : Set (GX G X)), add_zero]; exact Cardinal.mk_image_le.trans_lt hS
  have hcons : IsEqIneqConsistentOver eqs (∅ : Set (GX G X)) := by
    refine ⟨HNNExtension G A B e, inferInstance, HNNExtension.of, fun _ ↦ HNNExtension.t,
      HNNExtension.of_injective e, ?_, fun _ h ↦ h.elim⟩
    rintro _ ⟨a, _, rfl⟩
    simp only [xVar, map_mul, map_inv, eval_inr_of, eval_inl, mul_inv_eq_one]
    exact (HNNExtension.equiv_eq_conj (φ := e) a).symm
  obtain ⟨v, hv_eq, _⟩ := hG X eqs ∅ hcard hcons
  refine ⟨v PUnit.unit, fun a ha ↦ ?_⟩
  simpa only [xVar, map_mul, map_inv, eval_inr_of, eval_inl, MonoidHom.id_apply,
    mul_inv_eq_one] using hv_eq _ ⟨a, ha, rfl⟩

end KappaExistentiallyClosed

/-! ### 2. Multiple Identity HNN Extensions (`Group.MultiHNN`) -/

section MultiHNN

/-- The **multiple identity HNN extension** of `G` along `A : I → Subgroup G`, constructed as the
wide amalgamated product (`Monoid.PushoutI`) over `G` of `HNNExtension G (A i) (A i) (.refl _)`. -/
abbrev MultiHNN (G : Type u) [Group G] {I : Type u} (A : I → Subgroup G) : Type u :=
  Monoid.PushoutI (fun i : I ↦
    (HNNExtension.of : G →* HNNExtension G (A i) (A i) (MulEquiv.refl (A i))))

namespace MultiHNN

variable (G : Type u) [Group G] {I : Type u} (A : I → Subgroup G)

/-- The canonical embedding of the base group `G` into `MultiHNN G A`. -/
noncomputable def base : G →* MultiHNN G A :=
  Monoid.PushoutI.base (fun i : I ↦
    (HNNExtension.of : G →* HNNExtension G (A i) (A i) (MulEquiv.refl (A i))))

/-- The `i`-th stable letter `t_i ∈ MultiHNN G A` centralizing `A i`. -/
noncomputable def t (i : I) : MultiHNN G A :=
  Monoid.PushoutI.of
    (φ := fun j : I ↦ (HNNExtension.of : G →* HNNExtension G (A j) (A j) (MulEquiv.refl (A j))))
    i HNNExtension.t

/-- Definitional unfolding of `Group.MultiHNN.base`. -/
theorem base_def :
    base G A = Monoid.PushoutI.base (fun i : I ↦
      (HNNExtension.of : G →* HNNExtension G (A i) (A i) (MulEquiv.refl (A i)))) := by rfl

/-- Definitional unfolding of `Group.MultiHNN.t`. -/
theorem t_def (i : I) :
    t G A i = Monoid.PushoutI.of
      (φ := fun j : I ↦ (HNNExtension.of : G →* HNNExtension G (A j) (A j) (MulEquiv.refl (A j))))
      i HNNExtension.t := by rfl

/-- The base homomorphism `MultiHNN.base G A : G →* MultiHNN G A` is injective. -/
theorem base_injective : Function.Injective (base G A) :=
  Monoid.PushoutI.base_injective fun i ↦ HNNExtension.of_injective (MulEquiv.refl (A i))

/-- An element `base G A g` commutes with the `i`-th stable letter `t G A i` iff `g ∈ A i`. -/
@[simp, grind =]
theorem commute_base_t_iff (g : G) (i : I) : Commute (base G A g) (t G A i) ↔ g ∈ A i := by
  let φ := fun j : I ↦ (HNNExtension.of : G →* HNNExtension G (A j) (A j) (MulEquiv.refl (A j)))
  have hof_inj : Function.Injective (Monoid.PushoutI.of (φ := φ) i) :=
    Monoid.PushoutI.of_injective (fun j ↦ HNNExtension.of_injective (MulEquiv.refl (A j))) i
  rw [show base G A g = Monoid.PushoutI.of (φ := φ) i (HNNExtension.of g) from
    (Monoid.PushoutI.of_apply_eq_base φ i g).symm, t_def, commute_iff_eq, ← map_mul, ← map_mul,
    hof_inj.eq_iff, ← commute_iff_eq]
  exact HNNExtension.commute_of_t_iff_mem

/-- `MultiHNN G A` is generated by the image of `G` and the family of stable letters `{t i}`. -/
theorem closure_base_union_t : Subgroup.closure (Set.range (base G A) ∪ Set.range (t G A)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  induction x using Monoid.PushoutI.induction_on with
  | base g => exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  | mul _ _ hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)
  | of i w =>
    induction w using HNNExtension.induction_on with
    | of g => rw [Monoid.PushoutI.of_apply_eq_base]; exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
    | t => exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
    | mul _ _ hw₁ hw₂ => rw [map_mul]; exact Subgroup.mul_mem _ (hw₁ trivial) (hw₂ trivial)
    | inv _ hw => rw [map_inv]; exact Subgroup.inv_mem _ (hw trivial)

/-- Cardinality upper bound: `#(MultiHNN G A) ≤ max (max #G #I) ℵ₀`. -/
theorem mk_le : #(MultiHNN G A) ≤ max (max #G #I) ℵ₀ :=
  (mk_le_of_closure_eq_top (closure_base_union_t G A)).trans
    (max_le ((Cardinal.mk_union_le _ _).trans
      ((add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans (add_le_max_aleph0 #G #I)))
      (le_max_right _ _))

end MultiHNN

end MultiHNN

/-! ### 3. Directed Chain Colimits over Linear Orders (`Group.ChainColimit`) -/

section ChainColimit

variable {ι : Type u} [LinearOrder ι] {G : ι → Type u} [∀ i, Group (G i)]

/-- The directed chain colimit of a linear-order-indexed `DirectedSystem` of groups `G : ι → Type u`
with transition homomorphisms `tr : ∀ i j, i ≤ j → G i →* G j`, reusing Mathlib's `DirectLimit`
(equipped automatically with `Group (ChainColimit tr)` when `[Nonempty ι]`). -/
abbrev ChainColimit (tr : ∀ (i j : ι), i ≤ j → G i →* G j)
    [DirectedSystem G (tr · · ·)] : Type u :=
  DirectLimit G tr

namespace ChainColimit

variable {tr : ∀ (i j : ι), i ≤ j → G i →* G j} [DirectedSystem G (tr · · ·)]

/-- The canonical group homomorphism `G i →* ChainColimit tr`. -/
noncomputable def iota [Nonempty ι] (i : ι) : G i →* ChainColimit tr where
  toFun g := ⟦⟨i, g⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' _ _ := (DirectLimit.mul_def i _ _).symm

/-- Compatibility of `iota` with the transition homomorphisms `tr`. -/
theorem iota_comp_tr [Nonempty ι] {i j : ι} (hij : i ≤ j) :
    (iota (tr := tr) j).comp (tr i j hij) = iota (tr := tr) i := by
  ext x; exact DirectLimit.mk_apply i j x hij

/-- Pointwise compatibility `iota j (tr i j hij x) = iota i x`. -/
@[simp, grind =]
theorem iota_tr [Nonempty ι] {i j : ι} (hij : i ≤ j) (x : G i) :
    iota (tr := tr) j (tr i j hij x) = iota (tr := tr) i x :=
  DFunLike.congr_fun (iota_comp_tr hij) x

/-- Every element of `ChainColimit tr` lies in the image of `iota i` for some stage `i : ι`. -/
theorem exists_iota_eq [Nonempty ι] (x : ChainColimit tr) :
    ∃ (i : ι) (g : G i), iota (tr := tr) i g = x :=
  let ⟨i, g, hx⟩ := DirectLimit.exists_eq_mk tr x; ⟨i, g, hx.symm⟩

/-- If every transition homomorphism `tr i j hij` is injective, then `iota i` is injective. -/
theorem iota_injective [Nonempty ι]
    (hinj : ∀ {i j : ι} (hij : i ≤ j), Function.Injective (tr i j hij)) (i : ι) :
    Function.Injective (iota (tr := tr) i) :=
  DirectLimit.mk_injective tr (fun _ _ hij ↦ hinj hij) i

/-- Universal property of `Group.ChainColimit`: any compatible family `f i : G i →* H` induces a
group homomorphism `ChainColimit tr →* H`. -/
noncomputable def lift [Nonempty ι] {H : Type*} [Group H] (f : ∀ i : ι, G i →* H)
    (hf : ∀ {i j : ι} (hij : i ≤ j) (x : G i), f j (tr i j hij x) = f i x) :
    ChainColimit tr →* H where
  toFun := DirectLimit.lift tr (f · ·) fun _ _ h x ↦ (hf h x).symm
  map_one' := DirectLimit.lift_one f _
  map_mul' := DirectLimit.lift_mul f _

@[simp, grind =]
theorem lift_iota [Nonempty ι] {H : Type*} [Group H] (f : ∀ i : ι, G i →* H)
    (hf : ∀ {i j : ι} (hij : i ≤ j) (x : G i), f j (tr i j hij x) = f i x) (i : ι) (x : G i) :
    lift (tr := tr) f hf (iota (tr := tr) i x) = f i x := rfl

/-- Cardinality upper bound: `#(ChainColimit tr) ≤ sum (fun i ↦ #(G i))`. -/
theorem mk_le_sum : #(ChainColimit tr) ≤ Cardinal.sum fun i : ι ↦ #(G i) := by
  rw [← Cardinal.mk_sigma]; exact Cardinal.mk_le_of_surjective Quotient.mk_surjective

/-- Cardinality upper bound: `#(ChainColimit tr) ≤ #ι * ⨆ i, #(G i)`. -/
theorem mk_le_mul_iSup : #(ChainColimit tr) ≤ #ι * ⨆ i : ι, #(G i) :=
  mk_le_sum.trans (Cardinal.sum_le_mk_mul_iSup _)

/-- Lifting `< κ`-sized subsets into a single stage of a well-ordered directed chain whose
cofinality is at least `κ`. -/
theorem exists_lift_set [Nonempty ι] [WellFoundedLT ι] {κ : Cardinal.{u}}
    (hcof : κ ≤ (Ordinal.type ((· < ·) : ι → ι → Prop)).cof)
    {S : Set (ChainColimit tr)} (hS : #S < κ) :
    ∃ i : ι, S ⊆ Set.range (iota (tr := tr) i) := by
  choose stage pre hpre using fun x : ChainColimit tr ↦ exists_iota_eq (tr := tr) x
  let T : Set ι := Set.range (fun s : S ↦ stage s.1)
  have hT_lt : #T < Order.cof ι := by
    rw [← Ordinal.cof_type]; exact (Cardinal.mk_range_le.trans_lt hS).trans_le hcof
  have hnotcof : ¬ IsCofinal T := fun hc ↦ (Order.cof_le hc).not_gt hT_lt
  simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hnotcof
  obtain ⟨i, hi⟩ := hnotcof
  exact ⟨i, fun x hx ↦ ⟨tr _ _ (hi (stage x) ⟨⟨x, hx⟩, rfl⟩).le (pre x), by rw [iota_tr, hpre x]⟩⟩

/-- Lifting a consistent system `(eqs, ineqs)` over `G` along an injective homomorphism `ι : K →* G`
whose range contains all group coefficients appearing in `eqs ∪ ineqs`. -/
private theorem exists_lift_eqIneq_system {K G X : Type u} [Group K] [Group G]
    (ι : K →* G) (hι : Function.Injective ι) {κ : Cardinal.{u}}
    {eqs ineqs : Set (GX G X)} (hcard : #eqs + #ineqs < κ)
    (hcons : IsEqIneqConsistentOver eqs ineqs)
    (hcov : ∀ w ∈ eqs ∪ ineqs, ∃ w₀ : GX K X, Monoid.Coprod.map ι (.id _) w₀ = w) :
    ∃ (eqs₀ ineqs₀ : Set (GX K X)), #eqs₀ + #ineqs₀ < κ ∧
      IsEqIneqConsistentOver eqs₀ ineqs₀ ∧
      ∀ v : X → G, IsEqIneqSolution ι eqs₀ ineqs₀ v → IsEqIneqSolution (.id G) eqs ineqs v := by
  classical
  let mapK : GX K X →* GX G X := Monoid.Coprod.map ι (.id _)
  choose liftW hliftW using fun w : (eqs ∪ ineqs : Set (GX G X)) ↦ hcov w.1 w.2
  let eqs₀ : Set (GX K X) := Set.range fun w : eqs ↦ liftW ⟨w.1, Or.inl w.2⟩
  let ineqs₀ : Set (GX K X) := Set.range fun w : ineqs ↦ liftW ⟨w.1, Or.inr w.2⟩
  have hhom : ∀ {H : Type u} [Group H] (k : G →* H) (v : X → H),
      (eval k v).comp mapK = eval (k.comp ι) v := fun k v ↦
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [mapK])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [mapK])
  refine ⟨eqs₀, ineqs₀, (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans_lt hcard, ?_,
    fun v ⟨heq, hineq⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · obtain ⟨H, instH, k, v, hk, heq, hineq⟩ := hcons
    refine ⟨H, instH, k.comp ι, v, hk.comp hι, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      rw [← hhom, MonoidHom.comp_apply, hliftW ⟨w.1, Or.inl w.2⟩]; exact heq w.1 w.2
    · rintro _ ⟨w, rfl⟩
      rw [← hhom, MonoidHom.comp_apply, hliftW ⟨w.1, Or.inr w.2⟩]; exact hineq w.1 w.2
  · have hlw : mapK (liftW ⟨w, Or.inl hw⟩) = w := hliftW ⟨w, Or.inl hw⟩
    rw [← hlw, ← MonoidHom.comp_apply, hhom (.id G) v, MonoidHom.id_comp]
    exact heq _ ⟨⟨w, hw⟩, rfl⟩
  · have hlw : mapK (liftW ⟨w, Or.inr hw⟩) = w := hliftW ⟨w, Or.inr hw⟩
    rw [← hlw, ← MonoidHom.comp_apply, hhom (.id G) v, MonoidHom.id_comp]
    exact hineq _ ⟨⟨w, hw⟩, rfl⟩

/-- **Cofinal preservation of `κ`-existential closedness**: if `ι` is a nonempty well-ordered
linear order of cofinality `≥ κ ≥ ℵ₀`, all transition homomorphisms `tr` are injective, and
`κ`-existentially closed stages are cofinal in `ι`, then `ChainColimit tr` is `κ`-existentially
closed. -/
theorem isKappaExistentiallyClosed_of_cofinal [Nonempty ι] [WellFoundedLT ι]
    (hinj : ∀ {i j : ι} (hij : i ≤ j), Function.Injective (tr i j hij))
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcof : κ ≤ (Ordinal.type ((· < ·) : ι → ι → Prop)).cof)
    (hEC : ∀ i : ι, ∃ j : ι, i ≤ j ∧ IsKappaExistentiallyClosed (G j) κ) :
    IsKappaExistentiallyClosed (ChainColimit tr) κ := by
  classical
  intro X eqs ineqs hcard hcons
  choose coeffSet hcoeffSet using fun w : GX (ChainColimit tr) X ↦ exists_finset_coeffs_gx w
  have hC_lt : #(⋃ w : (eqs ∪ ineqs : Set _), (coeffSet w.1 : Set (ChainColimit tr))) < κ :=
    mk_iUnion_finset_lt hκ ((Cardinal.mk_union_le eqs ineqs).trans_lt hcard) coeffSet
  obtain ⟨i₀, hi₀⟩ := exists_lift_set (tr := tr) hcof hC_lt
  obtain ⟨j, hij, hjEC⟩ := hEC i₀
  let ιj : G j →* ChainColimit tr := iota (tr := tr) j
  have hιj : Function.Injective ιj := iota_injective hinj j
  obtain ⟨eqs₀, ineqs₀, hcard₀, hcons₀, hback⟩ :=
    exists_lift_eqIneq_system ιj hιj hcard hcons fun w hw ↦ hcoeffSet w ιj fun g hg ↦ by
      obtain ⟨k, hk⟩ := hi₀ (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hg⟩)
      exact ⟨tr i₀ j hij k, (iota_tr hij k).trans hk⟩
  obtain ⟨v₀, hv₀⟩ := hjEC X eqs₀ ineqs₀ hcard₀ hcons₀
  exact ⟨ιj ∘ v₀, hback _ (by simpa using (isEqIneqSolution_comp_iff hιj).mpr hv₀)⟩

end ChainColimit

end ChainColimit

/-! ### 4. Kaya–Kegel–Kuzucuoğlu Embedding Theorem -/

section EmbeddingTheorem

private abbrev ThetaIdx (κ : Cardinal.{u}) : Type u := Shrink.{u} (Set.Iio κ)

private noncomputable def thetaVal {κ : Cardinal.{u}} (t : ThetaIdx κ) : Cardinal.{u} :=
  ((equivShrink.{u} (Set.Iio κ)).symm t).1

private theorem mk_thetaIdx_le (κ : Cardinal.{u}) : #(ThetaIdx κ) ≤ κ := by
  let e := (equivShrink.{u} (Set.Iio κ)).symm
  have htype : ∀ x : ThetaIdx κ,
      (e x).1.ord < Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) := fun x ↦ by
    rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr (e x).2
  choose g hg using fun x ↦
    Ordinal.typein_surj ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (htype x)
  have hinj : Function.Injective g := fun x y hxy ↦
    e.injective (Subtype.ext (Cardinal.ord_injective (by rw [← hg x, ← hg y, hxy])))
  exact (Cardinal.mk_le_of_injective hinj).trans_eq (Cardinal.mk_ord_toType κ)

private abbrev KappaSysIdx (G : Type u) [Group G] (κ : Cardinal.{u}) : Type u :=
  { p : Σ t : ThetaIdx κ,
      Set (GX G (thetaVal t).ord.ToType) × Set (GX G (thetaVal t).ord.ToType) //
    #p.2.1 + #p.2.2 < κ ∧ IsEqIneqConsistentOver p.2.1 p.2.2 }

private noncomputable def kappaWitnessOver {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : Type u := Classical.choose idx.2.2

private noncomputable instance instGroupKappaWitnessOver {G : Type u} [Group G]
    {κ : Cardinal.{u}} (idx : KappaSysIdx G κ) : Group (kappaWitnessOver idx) :=
  idx.2.2.choose_spec.choose

private noncomputable def kappaWitnessOverHom {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : G →* kappaWitnessOver idx :=
  idx.2.2.choose_spec.choose_spec.choose

private noncomputable def kappaWitnessOverSol {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : (thetaVal idx.1.1).ord.ToType → kappaWitnessOver idx :=
  idx.2.2.choose_spec.choose_spec.choose_spec.choose

private noncomputable abbrev kappaWitnessSubgroup {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : Subgroup (kappaWitnessOver idx) :=
  Subgroup.closure (Set.range (kappaWitnessOverHom idx) ∪ Set.range (kappaWitnessOverSol idx))

private noncomputable def kappaWitnessHom {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : G →* kappaWitnessSubgroup idx :=
  (kappaWitnessOverHom idx).codRestrict (kappaWitnessSubgroup idx) fun g ↦
    Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)

private noncomputable def kappaWitnessSol {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) : (thetaVal idx.1.1).ord.ToType → kappaWitnessSubgroup idx :=
  fun x ↦ ⟨kappaWitnessOverSol idx x, Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)⟩

private theorem kappaWitness_spec {G : Type u} [Group G] {κ : Cardinal.{u}}
    (idx : KappaSysIdx G κ) :
    Function.Injective (kappaWitnessHom idx) ∧
      IsEqIneqSolution (kappaWitnessHom idx) idx.1.2.1 idx.1.2.2 (kappaWitnessSol idx) := by
  have hspec := idx.2.2.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨fun _ _ h ↦ hspec.1 (congrArg Subtype.val h), ?_⟩
  rw [← isEqIneqSolution_comp_iff (kappaWitnessSubgroup idx).subtype_injective]; exact hspec.2

private noncomputable abbrev ecStepκ (G : Type u) [Group G] (κ : Cardinal.{u}) : Type u :=
  Monoid.PushoutI (kappaWitnessHom (G := G) (κ := κ))

private noncomputable def ecStepκHom (G : Type u) [Group G] (κ : Cardinal.{u}) :
    G →* ecStepκ G κ := Monoid.PushoutI.base (kappaWitnessHom (G := G) (κ := κ))

private theorem ecStepκ_solves {G : Type u} [Group G] {κ : Cardinal.{u}} (hκ : ℵ₁ ≤ κ)
    {X : Type u} {eqs ineqs : Set (GX G X)} (hcard : #eqs + #ineqs < κ)
    (hcons : IsEqIneqConsistentOver eqs ineqs) :
    ∃ v : X → ecStepκ G κ, IsEqIneqSolution (ecStepκHom G κ) eqs ineqs v := by
  classical
  choose supp hsupp using fun w : GX G X ↦ exists_finset_vars_gx w
  let S_all : Set (GX G X) := eqs ∪ ineqs
  let V : Set X := ⋃ w : S_all, (supp w.1 : Set X)
  have hV_lt : #V < κ := mk_iUnion_finset_lt (Cardinal.aleph0_lt_aleph_one.le.trans hκ)
    ((Cardinal.mk_union_le eqs ineqs).trans_lt hcard) supp
  let t : ThetaIdx κ := equivShrink.{u} (Set.Iio κ) ⟨#V, hV_lt⟩
  let Y : Type u := (thetaVal t).ord.ToType
  let eYV : Y ≃ V := Classical.choice (Cardinal.eq.mp (by simp [Y, thetaVal, t]))
  let projVar : X → GX G Y := fun x ↦
    if hx : x ∈ V then inr (FreeGroup.of (eYV.symm ⟨x, hx⟩)) else 1
  let proj : GX G X →* GX G Y := eval inl projVar
  have hproj_eval : ∀ {H : Type u} [Group H] (ι : G →* H) (v : X → H) (w : GX G X),
      w ∈ eqs ∪ ineqs → eval ι (fun y : Y ↦ v (eYV y).1) (proj w) = eval ι v w := by
    intro H _ ι v w hw; rw [← MonoidHom.comp_apply, eval_comp_eval]
    exact hsupp w ι _ _ fun x hx ↦ by
      have hxv : x ∈ V := Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hx⟩; simp [projVar, hxv]
  have hconsY : IsEqIneqConsistentOver (proj '' eqs) (proj '' ineqs) := by
    obtain ⟨H, instH, ι, v, hι, heq, hineq⟩ := hcons
    refine ⟨H, instH, ι, fun y : Y ↦ v (eYV y).1, hι, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; rw [hproj_eval ι v w (Or.inl hw)]; exact heq w hw
    · rintro _ ⟨w, hw, rfl⟩; rw [hproj_eval ι v w (Or.inr hw)]; exact hineq w hw
  let idx : KappaSysIdx G κ :=
    ⟨⟨t, proj '' eqs, proj '' ineqs⟩,
      (add_le_add Cardinal.mk_image_le Cardinal.mk_image_le).trans_lt hcard, hconsY⟩
  let η : kappaWitnessSubgroup idx →* ecStepκ G κ :=
    Monoid.PushoutI.of (φ := kappaWitnessHom (G := G) (κ := κ)) idx
  have hη_comp : η.comp (kappaWitnessHom idx) = ecStepκHom G κ :=
    Monoid.PushoutI.of_comp_eq_base idx
  have hsolY : IsEqIneqSolution (ecStepκHom G κ) (proj '' eqs) (proj '' ineqs)
      (η ∘ kappaWitnessSol idx) := by
    rw [← hη_comp]
    exact (isEqIneqSolution_comp_iff
      (Monoid.PushoutI.of_injective (fun j ↦ (kappaWitness_spec j).1) idx)).mpr
      (kappaWitness_spec idx).2
  let vX : X → ecStepκ G κ := fun x ↦
    if hx : x ∈ V then (η ∘ kappaWitnessSol idx) (eYV.symm ⟨x, hx⟩) else 1
  have hvX_eq : (fun y : Y ↦ vX (eYV y).1) = η ∘ kappaWitnessSol idx := funext fun _ ↦ by simp [vX]
  refine ⟨vX, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← hproj_eval (ecStepκHom G κ) vX w (Or.inl hw), hvX_eq]; exact hsolY.1 _ ⟨w, hw, rfl⟩
  · rw [← hproj_eval (ecStepκHom G κ) vX w (Or.inr hw), hvX_eq]; exact hsolY.2 _ ⟨w, hw, rfl⟩

private theorem mk_ecStepκ_le {G : Type u} [Group G] {κ lam : Cardinal.{u}}
    (hκ : ℵ₁ ≤ κ) (hlam : ℵ₀ ≤ lam) (hpow : lam ^< κ = lam) (hG : #G ≤ lam) :
    #(ecStepκ G κ) ≤ lam := by
  have hκ_le : κ ≤ lam :=
    (Cardinal.self_le_two_powerlt κ).trans
      ((Cardinal.powerlt_le_powerlt_right (Cardinal.natCast_lt_aleph0.le.trans hlam)).trans_eq hpow)
  have hidx_le : #(KappaSysIdx G κ) ≤ lam := by
    let Φ : KappaSysIdx G κ → Σ t : ThetaIdx κ,
        {S : Set (GX G (thetaVal t).ord.ToType) | #S < κ} ×
        {S : Set (GX G (thetaVal t).ord.ToType) | #S < κ} := fun idx ↦
      ⟨idx.1.1, ⟨idx.1.2.1, le_self_add.trans_lt idx.2.1⟩,
        ⟨idx.1.2.2, le_add_self.trans_lt idx.2.1⟩⟩
    have hΦ : Function.Injective Φ := by
      rintro ⟨⟨t₁, e₁, i₁⟩, _⟩ ⟨⟨t₂, e₂, i₂⟩, _⟩ hab
      apply Subtype.ext; have ht : t₁ = t₂ := congrArg Sigma.fst hab; subst ht
      have h2 := eq_of_heq (Sigma.ext_iff.mp hab).2
      have he : e₁ = e₂ := congrArg (fun p ↦ p.1.1) h2
      have hi : i₁ = i₂ := congrArg (fun p ↦ p.2.1) h2; subst he; subst hi; rfl
    refine (Cardinal.mk_le_of_injective hΦ).trans ?_; rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans <|
      (mul_le_mul' ((mk_thetaIdx_le κ).trans hκ_le) (ciSup_le' fun t ↦ ?_)).trans_eq
        (Cardinal.mul_eq_self hlam)
    have ht_lt : thetaVal t < κ := ((equivShrink.{u} (Set.Iio κ)).symm t).2
    have hgx_le : #(GX G (thetaVal t).ord.ToType) ≤ lam :=
      (mk_gx_le G _).trans (max_le (max_le hG ((Cardinal.mk_ord_toType _).le.trans
        (ht_lt.le.trans hκ_le))) hlam)
    have hgx_sub : #{S : Set (GX G (thetaVal t).ord.ToType) | #S < κ} ≤ lam := by
      by_cases hinf : ℵ₀ ≤ #(GX G (thetaVal t).ord.ToType)
      · exact (Cardinal.mk_setOf_card_lt_le hinf κ).trans
          ((Cardinal.powerlt_le_powerlt_right hgx_le).trans_eq hpow)
      · rw [not_le] at hinf
        have h1 : #{S : Set (GX G (thetaVal t).ord.ToType) | #S < κ} ≤
            (2 : Cardinal.{u}) ^ #(GX G (thetaVal t).ord.ToType) :=
          (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_set
        exact h1.trans <|
          ((Cardinal.power_le_power_right (Cardinal.natCast_lt_aleph0.le.trans hlam)).trans
            (Cardinal.le_powerlt lam
              (hinf.trans (Cardinal.aleph0_lt_aleph_one.trans_le hκ)))).trans_eq hpow
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hgx_sub hgx_sub).trans_eq (Cardinal.mul_eq_self hlam)
  refine (mk_pushoutI_le (kappaWitnessHom (G := G) (κ := κ))).trans (max_le (max_le hG ?_) hlam)
  refine (Cardinal.sum_le_mk_mul_iSup _).trans <|
    (mul_le_mul' hidx_le (ciSup_le' fun idx ↦ ?_)).trans_eq (Cardinal.mul_eq_self hlam)
  refine (mk_subgroup_closure_le _).trans (max_le ((Cardinal.mk_union_le _ _).trans ?_) hlam)
  have ht_lt : thetaVal idx.1.1 < κ := ((equivShrink.{u} (Set.Iio κ)).symm idx.1.1).2
  have h2 : #(Set.range (kappaWitnessOverSol idx)) ≤ lam :=
    Cardinal.mk_range_le.trans ((Cardinal.mk_ord_toType _).le.trans (ht_lt.le.trans hκ_le))
  exact (add_le_add (Cardinal.mk_range_le.trans hG) h2).trans_eq (Cardinal.add_eq_self hlam)

private structure SubGroupOn (U : Type u) where
  carrier : Set U
  one : U
  mul : U → U → U
  inv : U → U
  one_mem : one ∈ carrier
  mul_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → mul x y ∈ carrier
  inv_mem : ∀ {x}, x ∈ carrier → inv x ∈ carrier
  mul_assoc : ∀ {x y z}, x ∈ carrier → y ∈ carrier → z ∈ carrier →
    mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ {x}, x ∈ carrier → mul one x = x
  mul_one : ∀ {x}, x ∈ carrier → mul x one = x
  inv_mul_cancel : ∀ {x}, x ∈ carrier → mul (inv x) x = one

@[instance_reducible]
private def SubGroupOn.group {U : Type u} (P : SubGroupOn U) : Group P.carrier where
  one := ⟨P.one, P.one_mem⟩
  mul x y := ⟨P.mul x.1 y.1, P.mul_mem x.2 y.2⟩
  inv x := ⟨P.inv x.1, P.inv_mem x.2⟩
  mul_assoc x y z := Subtype.ext (P.mul_assoc x.2 y.2 z.2)
  one_mul x := Subtype.ext (P.one_mul x.2)
  mul_one x := Subtype.ext (P.mul_one x.2)
  inv_mul_cancel x := Subtype.ext (P.inv_mul_cancel x.2)

private def SubGroupOn.Extends {U : Type u} (P Q : SubGroupOn U) : Prop :=
  P.carrier ⊆ Q.carrier ∧ Q.one = P.one ∧
  (∀ x ∈ P.carrier, ∀ y ∈ P.carrier, Q.mul x y = P.mul x y) ∧
  (∀ x ∈ P.carrier, Q.inv x = P.inv x)

private theorem SubGroupOn.Extends.refl {U : Type u} (P : SubGroupOn U) : P.Extends P :=
  ⟨Set.Subset.rfl, rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem SubGroupOn.Extends.trans {U : Type u} {P Q R : SubGroupOn U}
    (h1 : P.Extends Q) (h2 : Q.Extends R) : P.Extends R :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1,
    fun x hx y hy ↦ (h2.2.2.1 x (h1.1 hx) y (h1.1 hy)).trans (h1.2.2.1 x hx y hy),
    fun x hx ↦ (h2.2.2.2 x (h1.1 hx)).trans (h1.2.2.2 x hx)⟩

private def SubGroupOn.incl {U : Type u} {P Q : SubGroupOn U} (h : P.Extends Q) :
    let _ := P.group; let _ := Q.group; P.carrier →* Q.carrier :=
  let _ := P.group; let _ := Q.group
  { toFun := fun x ↦ ⟨x.1, h.1 x.2⟩, map_one' := Subtype.ext h.2.1.symm
    map_mul' := fun x y ↦ Subtype.ext (h.2.2.1 x.1 x.2 y.1 y.2).symm }

private theorem SubGroupOn.incl_injective {U : Type u} {P Q : SubGroupOn U} (h : P.Extends Q) :
    Function.Injective (SubGroupOn.incl h) :=
  fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : Q.carrier ↦ z.1) hxy)

private noncomputable def SubGroupOn.ofInjective {U H : Type u} [Group H]
    (f : H → U) (hf : Function.Injective f) :
    { Q : SubGroupOn U // Q.carrier = Set.range f ∧
      ∃ e : let _ := Q.group; H ≃* Q.carrier, ∀ h : H, (e h).1 = f h } := by
  classical
  let A : Set U := Set.range f; let ef : H ≃ A := Equiv.ofInjective f hf
  let mulQ (u v : U) : U :=
    if hu : u ∈ A then if hv : v ∈ A then f (ef.symm ⟨u, hu⟩ * ef.symm ⟨v, hv⟩) else f 1 else f 1
  let invQ (u : U) : U := if hu : u ∈ A then f (ef.symm ⟨u, hu⟩)⁻¹ else f 1
  have hm : ∀ a b : H, mulQ (f a) (f b) = f (a * b) := fun a b ↦ by
    simp [mulQ, A, show ef.symm ⟨f a, ⟨a, rfl⟩⟩ = a from ef.symm_apply_apply a,
      show ef.symm ⟨f b, ⟨b, rfl⟩⟩ = b from ef.symm_apply_apply b]
  have hi : ∀ a : H, invQ (f a) = f a⁻¹ := fun a ↦ by
    simp [invQ, A, show ef.symm ⟨f a, ⟨a, rfl⟩⟩ = a from ef.symm_apply_apply a]
  let Q : SubGroupOn U :=
    { carrier := A, one := f 1, mul := mulQ, inv := invQ, one_mem := ⟨1, rfl⟩
      mul_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; rw [hm]; exact ⟨_, rfl⟩
      inv_mem := by rintro _ ⟨a, rfl⟩; rw [hi]; exact ⟨_, rfl⟩
      mul_assoc := by rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩; simp [hm, _root_.mul_assoc]
      one_mul := by rintro _ ⟨a, rfl⟩; simp [hm]
      mul_one := by rintro _ ⟨a, rfl⟩; simp [hm]
      inv_mul_cancel := by rintro _ ⟨a, rfl⟩; simp [hi, hm] }
  let _ : Group Q.carrier := Q.group
  exact ⟨Q, rfl, { toEquiv := ef, map_mul' := fun a b ↦ Subtype.ext (hm a b).symm }, fun _ ↦ rfl⟩

private theorem SubGroupOn.exists_extendByOvergroup {U H : Type u} [Group H] (P : SubGroupOn U)
    (ι : let _ := P.group; P.carrier →* H) (hι : Function.Injective ι)
    (j : ↥(Set.range ι)ᶜ → U) (hj_inj : Function.Injective j) (hj_disj : ∀ z, j z ∉ P.carrier) :
    ∃ (Q : SubGroupOn U), P.Extends Q ∧ Q.carrier ⊆ P.carrier ∪ Set.range j ∧
      ∃ e : let _ := Q.group; H ≃* Q.carrier, ∀ x : P.carrier, (e (ι x)).1 = x.1 := by
  classical
  let _ : Group P.carrier := P.group
  let φ (h : H) : U := if hh : h ∈ Set.range ι then (Classical.choose hh).1 else j ⟨h, hh⟩
  have hφ_ι : ∀ x : P.carrier, φ (ι x) = x.1 := fun x ↦ by
    have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
    rw [show φ (ι x) = (Classical.choose hx).1 from dite_eq_left hx]
    exact congrArg Subtype.val (hι (Classical.choose_spec hx))
  have hφ_inj : Function.Injective φ := fun h₁ h₂ heq ↦ by
    by_cases hh₁ : h₁ ∈ Set.range ι <;> by_cases hh₂ : h₂ ∈ Set.range ι <;>
      simp only [φ, hh₁, hh₂, dite_true, dite_false] at heq
    · rw [← Classical.choose_spec hh₁, ← Classical.choose_spec hh₂, Subtype.ext heq]
    · exact (hj_disj ⟨h₂, hh₂⟩ (heq ▸ (Classical.choose hh₁).2)).elim
    · exact (hj_disj ⟨h₁, hh₁⟩ (heq.symm ▸ (Classical.choose hh₂).2)).elim
    · exact congrArg Subtype.val (hj_inj heq)
  obtain ⟨Q, hQ_carr, eMul, heMul⟩ := SubGroupOn.ofInjective φ hφ_inj
  let _ : Group Q.carrier := Q.group
  have he_ι : ∀ x : P.carrier, (eMul (ι x)).1 = x.1 := fun x ↦ (heMul (ι x)).trans (hφ_ι x)
  refine ⟨Q, ⟨fun u hu ↦ hQ_carr ▸ ⟨ι ⟨u, hu⟩, hφ_ι ⟨u, hu⟩⟩, ?_, fun x hx y hy ↦ ?_,
    fun x hx ↦ ?_⟩, ?_, eMul, he_ι⟩
  · have h1 : (eMul (ι 1)).1 = Q.one := by rw [map_one, map_one]; rfl
    exact h1.symm.trans (he_ι 1)
  · have h2 := congrArg Subtype.val (map_mul eMul (ι ⟨x, hx⟩) (ι ⟨y, hy⟩))
    change (eMul (ι ⟨x, hx⟩ * ι ⟨y, hy⟩)).1 = Q.mul (eMul (ι ⟨x, hx⟩)).1 (eMul (ι ⟨y, hy⟩)).1 at h2
    rw [← map_mul, he_ι, he_ι, he_ι] at h2; exact h2.symm
  · have h3 := congrArg Subtype.val (map_inv eMul (ι ⟨x, hx⟩))
    change (eMul (ι ⟨x, hx⟩)⁻¹).1 = Q.inv (eMul (ι ⟨x, hx⟩)).1 at h3
    rw [← map_inv, he_ι, he_ι] at h3; exact h3.symm
  · rw [hQ_carr]; rintro _ ⟨h, rfl⟩
    by_cases hh : h ∈ Set.range ι
    · exact Or.inl (by simp only [φ, hh, dite_true]; exact (Classical.choose hh).2)
    · exact Or.inr ⟨⟨h, hh⟩, by simp only [φ, hh, dite_false]⟩

private noncomputable def SubGroupOn.chainUnion {U : Type u} {J : Type*} [LinearOrder J]
    [Nonempty J] (F : J → SubGroupOn U) (hExt : ∀ {a b : J}, a ≤ b → (F a).Extends (F b)) :
    { Q : SubGroupOn U // Q.carrier = ⋃ j : J, (F j).carrier ∧ ∀ j : J, (F j).Extends Q } := by
  classical
  let j₀ : J := Classical.arbitrary J
  have h1 : ∀ j : J, (F j).one = (F j₀).one := fun j ↦
    (le_total j j₀).elim (fun h ↦ (hExt h).2.1.symm) (fun h ↦ (hExt h).2.1)
  let mulU (x y : U) : U :=
    if h : ∃ j : J, x ∈ (F j).carrier ∧ y ∈ (F j).carrier then (F (Classical.choose h)).mul x y
    else (F j₀).one
  let invU (x : U) : U :=
    if h : ∃ j : J, x ∈ (F j).carrier then (F (Classical.choose h)).inv x else (F j₀).one
  have hmul_at : ∀ {j : J} {x y : U}, x ∈ (F j).carrier → y ∈ (F j).carrier →
      mulU x y = (F j).mul x y := fun {j x y} hx hy ↦ by
    have hex : ∃ k : J, x ∈ (F k).carrier ∧ y ∈ (F k).carrier := ⟨j, hx, hy⟩
    rw [show mulU x y = (F (Classical.choose hex)).mul x y from dite_eq_left hex]
    exact (le_total (Classical.choose hex) j).elim
      (fun h ↦ ((hExt h).2.2.1 x (Classical.choose_spec hex).1
        y (Classical.choose_spec hex).2).symm)
      (fun h ↦ (hExt h).2.2.1 x hx y hy)
  have hinv_at : ∀ {j : J} {x : U}, x ∈ (F j).carrier → invU x = (F j).inv x := fun {j x} hx ↦ by
    have hex : ∃ k : J, x ∈ (F k).carrier := ⟨j, hx⟩
    rw [show invU x = (F (Classical.choose hex)).inv x from dite_eq_left hex]
    exact (le_total (Classical.choose hex) j).elim
      (fun h ↦ ((hExt h).2.2.2 x (Classical.choose_spec hex)).symm)
      (fun h ↦ (hExt h).2.2.2 x hx)
  refine ⟨
    { carrier := ⋃ j : J, (F j).carrier, one := (F j₀).one, mul := mulU, inv := invU
      one_mem := Set.mem_iUnion.mpr ⟨j₀, (F j₀).one_mem⟩
      mul_mem := fun {x y} hx hy ↦ by
        obtain ⟨j₁, hx₁⟩ := Set.mem_iUnion.mp hx; obtain ⟨j₂, hy₂⟩ := Set.mem_iUnion.mp hy
        have hxj := (hExt (le_max_left j₁ j₂)).1 hx₁; have hyj := (hExt (le_max_right j₁ j₂)).1 hy₂
        rw [hmul_at hxj hyj]; exact Set.mem_iUnion.mpr ⟨max j₁ j₂, (F _).mul_mem hxj hyj⟩
      inv_mem := fun {x} hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        rw [hinv_at hxj]; exact Set.mem_iUnion.mpr ⟨j, (F j).inv_mem hxj⟩
      mul_assoc := fun {x y z} hx hy hz ↦ by
        obtain ⟨j₁, hx₁⟩ := Set.mem_iUnion.mp hx; obtain ⟨j₂, hy₂⟩ := Set.mem_iUnion.mp hy
        obtain ⟨j₃, hz₃⟩ := Set.mem_iUnion.mp hz; let j := max (max j₁ j₂) j₃
        have hxj := (hExt ((le_max_left j₁ j₂).trans (le_max_left _ j₃))).1 hx₁
        have hyj := (hExt ((le_max_right j₁ j₂).trans (le_max_left _ j₃))).1 hy₂
        have hzj := (hExt (le_max_right (max j₁ j₂) j₃)).1 hz₃
        rw [hmul_at hxj hyj, hmul_at ((F j).mul_mem hxj hyj) hzj,
          hmul_at hyj hzj, hmul_at hxj ((F j).mul_mem hyj hzj), (F j).mul_assoc hxj hyj hzj]
      one_mul := fun {x} hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        rw [← h1 j, hmul_at (F j).one_mem hxj, (F j).one_mul hxj]
      mul_one := fun {x} hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        rw [← h1 j, hmul_at hxj (F j).one_mem, (F j).mul_one hxj]
      inv_mul_cancel := fun {x} hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        rw [hinv_at hxj, hmul_at ((F j).inv_mem hxj) hxj, (F j).inv_mul_cancel hxj, h1 j] },
    rfl, fun j ↦ ⟨fun _ hx ↦ Set.mem_iUnion.mpr ⟨j, hx⟩, (h1 j).symm,
      fun _ hx _ hy ↦ hmul_at hx hy, fun _ hx ↦ hinv_at hx⟩⟩

private theorem exists_ecStep_tower {L : Type u} [Group L] {κ lam : Cardinal.{u}}
    (hκ : ℵ₁ ≤ κ) (hlam : ℵ₀ ≤ lam) (hpow : lam ^< κ = lam) (hL : #L ≤ lam) :
    let μ := lam.ord.cof
    let _ : SuccOrder μ.ord.ToType := SuccOrder.ofLinearWellFoundedLT μ.ord.ToType
    κ ≤ μ ∧ Nonempty μ.ord.ToType ∧ #(μ.ord.ToType × lam.ord.ToType) = lam ∧
    ∃ (tower : μ.ord.ToType → SubGroupOn (μ.ord.ToType × lam.ord.ToType)),
      (∀ {a b : μ.ord.ToType}, a ≤ b → (tower a).Extends (tower b)) ∧
      (∃ a₀ : μ.ord.ToType, #(tower a₀).carrier = lam ∧
        ∃ ι₀ : let _ := (tower a₀).group; L →* (tower a₀).carrier, Function.Injective ι₀) ∧
      (∀ a : μ.ord.ToType,
        ∃ e : let _ := (tower a).group; let _ := (tower (Order.succ a)).group;
            ecStepκ (tower a).carrier κ ≃* (tower (Order.succ a)).carrier,
          ∀ x : (tower a).carrier,
            (e (@ecStepκHom (tower a).carrier (tower a).group κ x)).1 = x.1) := by
  classical
  have hκ_le_cof : κ ≤ lam.ord.cof := by
    by_contra hnot; rw [not_le] at hnot
    exact (Cardinal.lt_power_cof_ord hlam).not_ge ((Cardinal.le_powerlt lam hnot).trans_eq hpow)
  let μ : Cardinal.{u} := lam.ord.cof
  have hμ_inf : ℵ₀ ≤ μ := (Cardinal.aleph0_lt_aleph_one.le.trans hκ).trans hκ_le_cof
  let ιT : Type u := μ.ord.ToType
  have hιT_card : #ιT = μ := Cardinal.mk_ord_toType μ
  have hιT_ne : Nonempty ιT := Cardinal.mk_ne_zero_iff.mp (by
    rw [hιT_card]; exact (Cardinal.aleph0_pos.trans_le hμ_inf).ne')
  let _ : SuccOrder ιT := SuccOrder.ofLinearWellFoundedLT ιT
  have hιT_nomax : NoMaxOrder ιT := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (Cardinal.isSuccLimit_ord hμ_inf).isSuccPrelimit
  let U : Type u := ιT × lam.ord.ToType
  have hU_card : #U = lam := by
    simp only [U, Cardinal.mk_prod, Cardinal.lift_id, hιT_card, Cardinal.mk_ord_toType]
    exact le_antisymm
      ((mul_le_mul' (Ordinal.cof_ord_le lam) le_rfl).trans_eq (Cardinal.mul_eq_self hlam))
      (by simpa using mul_le_mul' (Cardinal.one_lt_aleph0.le.trans hμ_inf) (le_refl lam))
  let L₀ : Type u := L × Multiplicative (lam.ord.ToType →₀ ULift.{u} (ZMod 2))
  have hL₀_inf : Infinite lam.ord.ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_ord_toType]; exact hlam
  have hL₀_card : #L₀ = lam := by
    simp only [L₀, Cardinal.mk_prod, Cardinal.lift_id]
    rw [Cardinal.mk_congr Multiplicative.toAdd,
      Cardinal.mk_finsupp_of_infinite lam.ord.ToType (ULift.{u} (ZMod 2)), Cardinal.mk_ord_toType,
      max_eq_left (by
        rw [Cardinal.mk_uLift, show #(ZMod 2) = 2 by simp, Cardinal.lift_ofNat]
        exact Cardinal.natCast_lt_aleph0.le.trans hlam)]
    have hLne : (1 : Cardinal.{u}) ≤ #L :=
      Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨(1 : L)⟩)
    exact le_antisymm ((mul_le_mul' hL le_rfl).trans_eq (Cardinal.mul_eq_self hlam))
      (by simpa using mul_le_mul' hLne (le_refl lam))
  let a₀ : ιT := WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty
  have ha₀_le : ∀ b : ιT, a₀ ≤ b :=
    fun b ↦ not_lt.mp (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ b))
  have ha₀_min : IsMin a₀ := fun b _ ↦ ha₀_le b
  let eL₀ : L₀ ≃ lam.ord.ToType :=
    Classical.choice (Cardinal.eq.mp (hL₀_card.trans (Cardinal.mk_ord_toType lam).symm))
  have hf₀_inj : Function.Injective (fun g : L₀ ↦ ((a₀, eL₀ g) : U)) :=
    fun _ _ h ↦ eL₀.injective (Prod.mk.inj h).2
  obtain ⟨baseStage, hbase_carr, baseMulEquiv, _⟩ :=
    SubGroupOn.ofInjective (fun g : L₀ ↦ ((a₀, eL₀ g) : U)) hf₀_inj
  have hbase_le : ∀ u ∈ baseStage.carrier, u.1 ≤ a₀ := by
    rw [hbase_carr]; rintro _ ⟨g, rfl⟩; exact le_rfl
  have hsuccStep : ∀ (a : ιT) (P : SubGroupOn U), (∀ u ∈ P.carrier, u.1 ≤ a) →
      ∃ Q : SubGroupOn U, P.Extends Q ∧ (∀ u ∈ Q.carrier, u.1 ≤ Order.succ a) ∧
        ∃ e : let _ := P.group; let _ := Q.group; ecStepκ P.carrier κ ≃* Q.carrier,
          ∀ x : P.carrier, (e (@ecStepκHom P.carrier P.group κ x)).1 = x.1 := by
    intro a P hPa; let _ : Group P.carrier := P.group
    have hcomp_le : #(↥(Set.range (ecStepκHom P.carrier κ))ᶜ) ≤ #lam.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans (mk_ecStepκ_le hκ hlam hpow
        ((Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq hU_card))
    obtain ⟨j₀⟩ := (Cardinal.le_def _ _).mp hcomp_le
    obtain ⟨Q, hExt, hQsub, eQ, heQ⟩ := SubGroupOn.exists_extendByOvergroup P
      (ecStepκHom P.carrier κ)
      (Monoid.PushoutI.base_injective fun idx ↦ (kappaWitness_spec idx).1)
      (fun z ↦ (Order.succ a, j₀ z)) (fun _ _ h ↦ j₀.injective (Prod.mk.inj h).2)
      (fun z hz ↦ (Order.lt_succ a).not_ge (hPa _ hz))
    exact ⟨Q, hExt, fun u hu ↦ (hQsub hu).elim (fun h ↦ (hPa u h).trans (Order.le_succ a))
      (fun ⟨_, hr⟩ ↦ hr ▸ le_rfl), eQ, heQ⟩
  let nextStage (a : ιT) (P : SubGroupOn U) : SubGroupOn U :=
    if h : ∀ u ∈ P.carrier, u.1 ≤ a then Classical.choose (hsuccStep a P h) else P
  let limStage (a : ιT) (ha : Order.IsSuccLimit a) (prev : ∀ b < a, SubGroupOn U) : SubGroupOn U :=
    have : Nonempty (Set.Iio a) :=
      ⟨⟨a₀, lt_of_le_of_ne (ha₀_le a) fun heq ↦ ha.not_isMin (heq ▸ ha₀_min)⟩⟩
    if h : ∀ (x y : Set.Iio a), x ≤ y → (prev x.1 x.2).Extends (prev y.1 y.2) then
      (SubGroupOn.chainUnion (fun b : Set.Iio a ↦ prev b.1 b.2) (fun {x y} hxy ↦ h x y hxy)).1
    else baseStage
  let tower (a : ιT) : SubGroupOn U :=
    SuccOrder.limitRecOn a (fun _ _ ↦ baseStage) (fun b _ P ↦ nextStage b P) limStage
  have htower_min : tower a₀ = baseStage := SuccOrder.limitRecOn_isMin _ _ _ ha₀_min
  have htower_succ : ∀ b : ιT, tower (Order.succ b) = nextStage b (tower b) :=
    SuccOrder.limitRecOn_succ _ _ _
  have htower_lim : ∀ (a : ιT) (ha : Order.IsSuccLimit a),
      tower a = limStage a ha (fun b _ ↦ tower b) :=
    fun a ha ↦ SuccOrder.limitRecOn_of_isSuccLimit _ _ _ ha
  have htower_inv : ∀ a : ιT,
      (∀ u ∈ (tower a).carrier, u.1 ≤ a) ∧ (∀ b ≤ a, (tower b).Extends (tower a)) := fun a ↦ by
    induction a using WellFoundedLT.induction with
    | ind a IH =>
      rcases Order.isMin_or_mem_range_succ_or_isSuccLimit a with ha_min | ⟨b, rfl⟩ | ha_lim
      · obtain rfl : a = a₀ := le_antisymm (ha_min (ha₀_le a)) (ha₀_le a)
        refine ⟨htower_min ▸ hbase_le, fun b hb ↦ ?_⟩
        obtain rfl : b = a₀ := le_antisymm hb (ha₀_le b); exact SubGroupOn.Extends.refl _
      · obtain ⟨hb_supp, hb_ext⟩ := IH b (Order.lt_succ b)
        have hstep := (htower_succ b).trans (dite_eq_left hb_supp)
        have hspec := Classical.choose_spec (hsuccStep b (tower b) hb_supp)
        refine ⟨hstep ▸ hspec.2.1, fun c hc ↦ (eq_or_lt_of_le hc).elim (fun h ↦ h ▸ .refl _)
          fun hlt ↦ hstep.symm ▸ (hb_ext c (Order.lt_succ_iff.mp hlt)).trans hspec.1⟩
      · have hprev_ext : ∀ (x y : Set.Iio a), x ≤ y → (tower x.1).Extends (tower y.1) :=
          fun x y hxy ↦ (IH y.1 y.2).2 x.1 hxy
        have : Nonempty (Set.Iio a) :=
          ⟨⟨a₀, lt_of_le_of_ne (ha₀_le a) fun heq ↦ ha_lim.not_isMin (heq ▸ ha₀_min)⟩⟩
        let cu := SubGroupOn.chainUnion (fun x : Set.Iio a ↦ tower x.1)
          (fun {x y} hxy ↦ hprev_ext x y hxy)
        have hlim_eq : tower a = cu.1 := (htower_lim a ha_lim).trans (dite_eq_left hprev_ext)
        refine ⟨fun u hu ↦ ?_, fun b hb ↦ (eq_or_lt_of_le hb).elim (fun h ↦ h ▸ .refl _)
          fun hba ↦ hlim_eq.symm ▸ cu.2.2 ⟨b, hba⟩⟩
        rw [hlim_eq, cu.2.1] at hu
        obtain ⟨⟨c, hca⟩, huc⟩ := Set.mem_iUnion.mp hu; exact ((IH c hca).1 u huc).trans hca.le
  refine ⟨hκ_le_cof, hιT_ne, hU_card, tower, fun {a b} hab ↦ (htower_inv b).2 a hab,
    ⟨a₀, htower_min ▸ by rw [hbase_carr, Cardinal.mk_range_eq _ hf₀_inj, hL₀_card], ?_⟩, ?_⟩
  · let _ : Group baseStage.carrier := baseStage.group
    have hemb : ∃ ι₀ : let _ := baseStage.group; L →* baseStage.carrier, Function.Injective ι₀ :=
      ⟨baseMulEquiv.toMonoidHom.comp (MonoidHom.inl L _),
        baseMulEquiv.injective.comp (Prod.mk_left_injective 1)⟩
    exact htower_min.symm ▸ hemb
  · intro a
    have hstep := (htower_succ a).trans (dite_eq_left (htower_inv a).1)
    exact hstep.symm ▸ (Classical.choose_spec (hsuccStep a (tower a) (htower_inv a).1)).2.2

/-- **Kaya–Kegel–Kuzucuoğlu Embedding Theorem**: if `ℵ₁ ≤ κ`, `ℵ₀ ≤ λ`, `λ ^< κ = λ`, and
`L : Type u` is a group with `#L ≤ λ`, then `L` embeds via an injective group homomorphism into a
`κ`-existentially closed group `G : Type u` of cardinality `#G = λ`. -/
theorem exists_embedding_isKappaExistentiallyClosed_card_eq {L : Type u} [Group L]
    {κ lam : Cardinal.{u}} (hκ : ℵ₁ ≤ κ) (hlam : ℵ₀ ≤ lam) (hpow : lam ^< κ = lam)
    (hL : #L ≤ lam) :
    ∃ (G : Type u) (_ : Group G) (ι : L →* G),
      Function.Injective ι ∧ IsKappaExistentiallyClosed G κ ∧ #G = lam := by
  classical
  let μ := lam.ord.cof; let ιT := μ.ord.ToType
  let _ : SuccOrder ιT := SuccOrder.ofLinearWellFoundedLT ιT
  obtain ⟨hκ_le_cof, hιT_ne, hU_card, tower, htower_ext, ⟨a₀, ha₀_card, ι₀, hι₀⟩, htower_step⟩ :=
    exists_ecStep_tower (L := L) hκ hlam hpow hL
  obtain ⟨G_str, hG_carr, hG_ext⟩ := SubGroupOn.chainUnion tower htower_ext
  let G : Type u := G_str.carrier; let _ : Group G := G_str.group
  have hG_card : #G = lam := le_antisymm
    ((Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq hU_card)
    (ha₀_card ▸ Cardinal.mk_le_of_injective (SubGroupOn.incl_injective (hG_ext a₀)))
  let _ : Group (tower a₀).carrier := (tower a₀).group
  refine ⟨G, inferInstance, (SubGroupOn.incl (hG_ext a₀)).comp ι₀,
    (SubGroupOn.incl_injective (hG_ext a₀)).comp hι₀, fun X eqs ineqs hcard hcons ↦ ?_, hG_card⟩
  choose coeffSet hcoeffSet using fun w : GX G X ↦ exists_finset_coeffs_gx w
  let C : Set G := ⋃ w : (eqs ∪ ineqs : Set _), (coeffSet w.1 : Set G)
  have hC_lt : #C < κ := mk_iUnion_finset_lt
    (Cardinal.aleph0_lt_aleph_one.le.trans hκ) ((Cardinal.mk_union_le eqs ineqs).trans_lt hcard)
    coeffSet
  have hmemU : ∀ g : G, g.1 ∈ ⋃ j : ιT, (tower j).carrier := fun g ↦ hG_carr ▸ g.2
  choose stage hstage using fun g : G ↦ Set.mem_iUnion.mp (hmemU g)
  have hT_lt : #(Set.range fun g : C ↦ stage g.1) < Order.cof ιT := by
    rw [Ordinal.cof_toType, (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hlam)).cof_ord]
    exact (Cardinal.mk_range_le.trans_lt hC_lt).trans_le hκ_le_cof
  have hnotcof : ¬ IsCofinal (Set.range fun g : C ↦ stage g.1) :=
    fun hc ↦ (Order.cof_le hc).not_gt hT_lt
  simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hnotcof
  obtain ⟨a, ha⟩ := hnotcof
  let _ : Group (tower a).carrier := (tower a).group
  let ιa : (tower a).carrier →* G := SubGroupOn.incl (hG_ext a)
  obtain ⟨eqs₀, ineqs₀, hcard₀, hcons₀, hback⟩ :=
    ChainColimit.exists_lift_eqIneq_system ιa (SubGroupOn.incl_injective (hG_ext a)) hcard hcons
      fun w hw ↦ hcoeffSet w ιa fun g hg ↦
        ⟨⟨g.1, (htower_ext (ha (stage g) ⟨⟨g, Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hg⟩⟩, rfl⟩).le).1
          (hstage g)⟩, Subtype.ext rfl⟩
  obtain ⟨v_ec, hv_ec⟩ := ecStepκ_solves hκ hcard₀ hcons₀
  let _ : Group (tower (Order.succ a)).carrier := (tower (Order.succ a)).group
  obtain ⟨eStep, heStep⟩ := htower_step a
  let φ : ecStepκ (tower a).carrier κ →* G :=
    (SubGroupOn.incl (hG_ext (Order.succ a))).comp eStep.toMonoidHom
  have hφ_comp : φ.comp (ecStepκHom (tower a).carrier κ) = ιa :=
    MonoidHom.ext fun x ↦ Subtype.ext (heStep x)
  have hφ_inj : Function.Injective φ :=
    (SubGroupOn.incl_injective (hG_ext (Order.succ a))).comp eStep.injective
  refine ⟨φ ∘ v_ec, hback _ ?_⟩
  rw [← hφ_comp]; exact (isEqIneqSolution_comp_iff hφ_inj).mpr hv_ec

end EmbeddingTheorem

/-! ### 5. Kaya–Kegel–Kuzucuoğlu Exponential Lower Bound -/

section ExponentialLowerBound

private theorem exists_indep_involutions {G : Type u} [Group G] {κ : Cardinal.{u}}
    (hG : IsKappaExistentiallyClosed G κ) {θ : Cardinal.{u}} (hθ : θ < κ) (hθ_inf : ℵ₀ ≤ θ) :
    ∃ g : θ.ord.ToType → G,
      (∀ t, g t ^ 2 = 1) ∧ (∀ s t, Commute (g s) (g t)) ∧
      (∀ F : Finset θ.ord.ToType, F.Nonempty → (F.toList.map g).prod ≠ 1) := by
  classical
  let T : Type u := θ.ord.ToType
  have hT : #T = θ := Cardinal.mk_ord_toType θ
  have hT_inf : Infinite T := Cardinal.aleph0_le_mk_iff.mp (hT.symm ▸ hθ_inf)
  let H₀ : Type u := Monoid.Coprod G (Multiplicative (T →₀ ZMod 2))
  let gen (t : T) : H₀ := inr (Multiplicative.ofAdd (Finsupp.single t (1 : ZMod 2)))
  let xVar (t : T) : GX G T := inr (FreeGroup.of t)
  let eqs₁ : Set (GX G T) :=
    (Set.range fun t : T ↦ xVar t ^ 2) ∪
      (Set.range fun p : T × T ↦ xVar p.1 * xVar p.2 * (xVar p.1)⁻¹ * (xVar p.2)⁻¹)
  let ineqs₁ : Set (GX G T) :=
    Set.range fun F : {F : Finset T // F.Nonempty} ↦ (F.1.toList.map xVar).prod
  have hcard_eqs₁ : #eqs₁ ≤ θ := (Cardinal.mk_union_le _ _).trans <|
    (add_le_add (Cardinal.mk_range_le.trans_eq hT) (Cardinal.mk_range_le.trans <| by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, hT]; exact (Cardinal.mul_eq_self hθ_inf).le
    )).trans_eq (Cardinal.add_eq_self hθ_inf)
  have hcard_ineqs₁ : #ineqs₁ ≤ θ := Cardinal.mk_range_le.trans <|
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans (by
      rw [Cardinal.mk_finset_of_infinite T, hT])
  have hcons₁ : IsEqIneqConsistentOver eqs₁ ineqs₁ := by
    refine ⟨H₀, inferInstance, inl, gen, inl_injective, ?_, ?_⟩
    · rintro _ (⟨t, rfl⟩ | ⟨⟨s, t⟩, rfl⟩)
      · have h1 : (Multiplicative.ofAdd (Finsupp.single t (1 : ZMod 2))) ^ 2 = 1 := by
          rw [sq, ← ofAdd_add, ← Finsupp.single_add, show (1 : ZMod 2) + 1 = 0 by decide,
            Finsupp.single_zero, ofAdd_zero]
        rw [map_pow, eval_inr_of]
        dsimp only [gen]
        rw [← map_pow, h1, map_one]
      · simp only [xVar, map_mul, map_inv, eval_inr_of]
        have hcomm : Commute (gen s) (gen t) := (Commute.all _ _).map inr
        rw [hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]
    · rintro _ ⟨⟨F, ⟨t₀, ht₀⟩⟩, rfl⟩
      have hprod : eval (inl : G →* H₀) gen (F.toList.map xVar).prod =
          inr (Multiplicative.ofAdd
            (F.toList.map (fun t ↦ Finsupp.single t (1 : ZMod 2))).sum) := by
        induction F.toList with
        | nil => simp
        | cons _ _ ih => simp [ih, xVar, gen, ofAdd_add]
      rw [hprod, ne_eq, map_eq_one_iff inr inr_injective]
      intro h1
      have hsum0 := congrArg (fun f : T →₀ ZMod 2 ↦ f t₀)
        (Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm))
      have heval_sum : ∀ (l : List T), l.Nodup →
          (l.map (fun t ↦ Finsupp.single t (1 : ZMod 2))).sum t₀ = if t₀ ∈ l then 1 else 0 := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          intro hnd; obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
          by_cases hta : t₀ = a
          · subst hta
            have hih := ih hndl
            simp only [ha, ↓reduceIte] at hih
            simp [hih]
          · simp [ih hndl, hta]
      rw [heval_sum F.toList (Finset.nodup_toList F)] at hsum0
      simp only [Finset.mem_toList.mpr ht₀, ↓reduceIte, Finsupp.zero_apply] at hsum0
      exact absurd hsum0 (by decide)
  obtain ⟨g, hg_eq, hg_ineq⟩ := hG T eqs₁ ineqs₁
    (((add_le_add hcard_eqs₁ hcard_ineqs₁).trans_eq (Cardinal.add_eq_self hθ_inf)).trans_lt hθ)
    hcons₁
  refine ⟨g, fun t ↦ by simpa [xVar] using hg_eq _ (Or.inl ⟨t, rfl⟩), fun s t ↦ ?_,
    fun F hFne ↦ ?_⟩
  · have hst := hg_eq _ (Or.inr ⟨(s, t), rfl⟩)
    simp only [xVar, map_mul, map_inv, eval_inr_of] at hst
    have hmul := congrArg (· * g s) (mul_inv_eq_one.mp hst)
    simpa [Commute, SemiconjBy, mul_assoc] using hmul
  have hev : ∀ l : List T, eval (.id G) g (l.map xVar).prod = (l.map g).prod := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [xVar, ih]
  simpa [hev] using hg_ineq _ ⟨⟨F, hFne⟩, rfl⟩

private theorem not_mem_closure_of_indep_involutions {G T : Type u} [Group G] {g : T → G}
    (hg_sq : ∀ t, g t ^ 2 = 1) (hg_comm : ∀ s t, Commute (g s) (g t))
    (hg_indep : ∀ F : Finset T, F.Nonempty → (F.toList.map g).prod ≠ 1)
    {S : Set T} {t : T} (htS : t ∉ S) : g t ∉ Subgroup.closure (g '' S) := by
  classical
  have hcomm_cl : ∀ {x y : G}, x ∈ Subgroup.closure (Set.range g) →
      y ∈ Subgroup.closure (Set.range g) → x * y = y * x := by
    intro x y hx hy
    have hgen : ∀ a ∈ Subgroup.closure (Set.range g), ∀ u : T, Commute a (g u) := fun a ha u ↦ by
      induction ha using Subgroup.closure_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact hg_comm s u
      | one => exact .one_left _
      | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
      | inv _ _ ih => exact ih.inv_left
    induction hy using Subgroup.closure_induction with
    | mem _ h => obtain ⟨u, rfl⟩ := h; exact (hgen x hx u).eq
    | one => simp
    | mul u v _ _ ih1 ih2 => rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc]
    | inv u _ ih => simpa [mul_assoc] using congrArg (fun z ↦ u⁻¹ * z * u⁻¹) ih.symm
  let B : Subgroup G := Subgroup.closure (Set.range g)
  let _ : CommGroup B :=
    { (inferInstance : Group B) with mul_comm := fun x y ↦ Subtype.ext (hcomm_cl x.2 y.2) }
  let gB (u : T) : B := ⟨g u, Subgroup.subset_closure ⟨u, rfl⟩⟩
  have hsq_prod : ∀ F : Finset T, (∏ u ∈ F, gB u) * (∏ u ∈ F, gB u) = 1 := fun F ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun u _ ↦ Subtype.ext (by simpa [gB, sq] using hg_sq u)
  have hmem_ind : ∀ x ∈ Subgroup.closure (g '' S),
      ∃ F : Finset T, (↑F : Set T) ⊆ S ∧ x = (∏ u ∈ F, gB u : B).1 := fun x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact ⟨{s}, by simpa using hs, by simp [gB]⟩
    | one => exact ⟨∅, by simp, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨Fx, hFx, rfl⟩ := ihx; obtain ⟨Fy, hFy, rfl⟩ := ihy
      refine ⟨(Fx \ Fy) ∪ (Fy \ Fx), fun u hu ↦ (Finset.mem_union.mp hu).elim
        (fun h ↦ hFx (Finset.mem_sdiff.mp h).1) (fun h ↦ hFy (Finset.mem_sdiff.mp h).1), ?_⟩
      have hd1 : Disjoint (Fx \ Fy) (Fx ∩ Fy) := Finset.disjoint_sdiff_inter _ _
      have hd2 : Disjoint (Fy \ Fx) (Fx ∩ Fy) := by
        rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter _ _
      have hd3 : Disjoint (Fx \ Fy) (Fy \ Fx) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hprod : (∏ u ∈ Fx, gB u) * (∏ u ∈ Fy, gB u) = ∏ u ∈ (Fx \ Fy) ∪ (Fy \ Fx), gB u := by
        rw [Finset.prod_union hd3,
          show ∏ u ∈ Fx, gB u = (∏ u ∈ Fx \ Fy, gB u) * (∏ u ∈ Fx ∩ Fy, gB u) by
            rw [← Finset.prod_union hd1, Finset.sdiff_union_inter],
          show ∏ u ∈ Fy, gB u = (∏ u ∈ Fy \ Fx, gB u) * (∏ u ∈ Fx ∩ Fy, gB u) by
            rw [← Finset.prod_union hd2, Finset.inter_comm, Finset.sdiff_union_inter]]
        calc _ = (∏ u ∈ Fx \ Fy, gB u) * (∏ u ∈ Fy \ Fx, gB u) *
              ((∏ u ∈ Fx ∩ Fy, gB u) * (∏ u ∈ Fx ∩ Fy, gB u)) := by ac_rfl
          _ = _ := by rw [hsq_prod, mul_one]
      exact congrArg Subtype.val hprod
    | inv x _ ihx =>
      obtain ⟨Fx, hFx, rfl⟩ := ihx
      exact ⟨Fx, hFx, congrArg Subtype.val (inv_eq_of_mul_eq_one_left (hsq_prod Fx))⟩
  intro hmem
  obtain ⟨F, hFS, hFeq⟩ := hmem_ind _ hmem
  have h1 : (∏ u ∈ insert t F, gB u : B).1 = 1 := by
    rw [Finset.prod_insert (fun ht ↦ htS (hFS ht)), Subgroup.coe_mul, ← hFeq]
    simpa [gB, sq] using hg_sq t
  have hprod_list : ∀ (l : List T), l.Nodup → (∏ u ∈ l.toFinset, gB u : B).1 = (l.map g).prod := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro hnd; obtain ⟨ha, hndl⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using ha), Subgroup.coe_mul, ih hndl,
        List.map_cons, List.prod_cons]
  have hval := hprod_list (insert t F).toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset] at hval
  exact hg_indep (insert t F) (Finset.insert_nonempty t F) (hval.symm.trans h1)

/-- **Kaya–Kegel–Kuzucuoğlu Exponential Lower Bound**: every `κ`-existentially closed group `G`
with `ℵ₀ ≤ κ` has cardinality at least `2 ^< κ`. -/
theorem two_powerlt_le_of_isKappaExistentiallyClosed {G : Type u} [Group G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed G κ) :
    (2 : Cardinal.{u}) ^< κ ≤ #G := by
  classical
  rw [Cardinal.powerlt_le]; intro θ hθ
  let T : Type u := θ.ord.ToType; have hT : #T = θ := Cardinal.mk_ord_toType θ
  by_cases hθ_fin : θ < ℵ₀
  · have : Infinite G := (hG.isAlgebraicallyClosed hκ).infinite
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hθ_fin
    exact (show (2 : Cardinal.{u}) ^ (n : Cardinal.{u}) < ℵ₀ by
      rw [Cardinal.power_natCast]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2 ^ n)
    ).le.trans (Cardinal.aleph0_le_mk G)
  · rw [not_lt] at hθ_fin
    obtain ⟨g, hg_sq, hg_comm, hg_indep⟩ := exists_indep_involutions hG hθ hθ_fin
    have hex_y : ∀ S : Set T, ∃ y : G, ∀ t : T, Commute (g t) y ↔ t ∈ S := fun S ↦ by
      let X : Type u := PUnit.{u + 1}; let yVar : GX G X := inr (FreeGroup.of PUnit.unit)
      let commW (t : T) : GX G X := inl (g t) * yVar * (inl (g t))⁻¹ * yVar⁻¹
      let AS : Subgroup G := Subgroup.closure (g '' S)
      have hcardS : #(commW '' S) + #(commW '' Sᶜ) < κ :=
        ((add_le_add ((Cardinal.mk_image_le.trans (Cardinal.mk_set_le S)).trans_eq hT)
          ((Cardinal.mk_image_le.trans (Cardinal.mk_set_le Sᶜ)).trans_eq hT)).trans_eq
          (Cardinal.add_eq_self hθ_fin)).trans_lt hθ
      have hconsS : IsEqIneqConsistentOver (commW '' S) (commW '' Sᶜ) := by
        refine ⟨HNNExtension G AS AS (MulEquiv.refl AS), inferInstance,
          HNNExtension.of, fun _ ↦ HNNExtension.t, HNNExtension.of_injective _, ?_, ?_⟩
        · rintro _ ⟨t, htS, rfl⟩
          simp only [commW, yVar, map_mul, map_inv, eval_inl, eval_inr_of]
          have hcomm : Commute (HNNExtension.of (g t) : HNNExtension G AS AS (MulEquiv.refl AS))
              HNNExtension.t :=
            HNNExtension.commute_of_t_iff_mem.mpr (Subgroup.subset_closure ⟨t, htS, rfl⟩)
          rw [hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]
        · rintro _ ⟨t, htS, rfl⟩
          simp only [commW, yVar, map_mul, map_inv, eval_inl, eval_inr_of, ne_eq]
          intro h1
          have hcomm : Commute (HNNExtension.of (g t) : HNNExtension G AS AS (MulEquiv.refl AS))
              HNNExtension.t := by
            have hmul : HNNExtension.of (g t) * HNNExtension.t * (HNNExtension.of (g t))⁻¹ =
                HNNExtension.t := mul_inv_eq_one.mp h1
            have hmul2 := congrArg (· * HNNExtension.of (g t)) hmul
            simpa [Commute, SemiconjBy, mul_assoc] using hmul2
          exact not_mem_closure_of_indep_involutions hg_sq hg_comm hg_indep htS
            (HNNExtension.commute_of_t_iff_mem.mp hcomm)
      obtain ⟨v, hv_eq, hv_ineq⟩ := hG X (commW '' S) (commW '' Sᶜ) hcardS hconsS
      refine ⟨v PUnit.unit, fun t ↦ ⟨fun hc ↦ ?_, fun htS ↦ ?_⟩⟩
      · by_contra htS
        have hne := hv_ineq (commW t) ⟨t, htS, rfl⟩
        simp only [commW, yVar, map_mul, map_inv, eval_inl, eval_inr_of, MonoidHom.id_apply,
          ne_eq] at hne
        exact hne (by rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel])
      · have h1 := hv_eq (commW t) ⟨t, htS, rfl⟩
        simp only [commW, yVar, map_mul, map_inv, eval_inl, eval_inr_of, MonoidHom.id_apply] at h1
        have hmul := congrArg (· * g t) (mul_inv_eq_one.mp h1)
        simpa [Commute, SemiconjBy, mul_assoc] using hmul
    choose y hy using hex_y
    calc (2 : Cardinal.{u}) ^ θ = #(Set T) := by rw [Cardinal.mk_set, hT]
      _ ≤ #G := Cardinal.mk_le_of_injective (f := y) fun S₁ S₂ heq ↦ by
        ext t; rw [← hy S₁ t, ← hy S₂ t, heq]

/-- Unconditional positive witness: there exists an `ℵ₁`-existentially closed group of cardinality
`2 ^ ℵ₀` (which is nontrivial since `2 ≤ 2 ^ ℵ₀`). -/
theorem exists_isKappaExistentiallyClosed_aleph_one :
    ∃ (G : Type u) (_ : Group G),
      IsKappaExistentiallyClosed G ℵ₁ ∧ #G = (2 : Cardinal.{u}) ^ ℵ₀ := by
  have h2_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
  have h2_ne : (2 : Cardinal.{u}) ^ ℵ₀ ≠ 0 := (Cardinal.aleph0_pos.trans_le h2_inf).ne'
  have hpow : ((2 : Cardinal.{u}) ^ ℵ₀) ^< ℵ₁ = (2 : Cardinal.{u}) ^ ℵ₀ := by
    rw [← Cardinal.succ_aleph0, Cardinal.powerlt_succ h2_ne, ← Cardinal.power_mul,
      Cardinal.mul_eq_self le_rfl]
  have hunit : #(PUnit.{u + 1}) ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
    rw [Cardinal.mk_punit]; exact Cardinal.one_lt_aleph0.le.trans h2_inf
  obtain ⟨G, instG, _, _, hG, hcard⟩ :=
    exists_embedding_isKappaExistentiallyClosed_card_eq (L := PUnit.{u + 1})
      le_rfl h2_inf hpow hunit
  exact ⟨G, instG, hG, hcard⟩

/-- Concrete nontrivial negative witness: the cyclic group `Multiplicative (ZMod 2)` of order `2`
is not `ℵ₀`-existentially closed (and hence not `κ`-existentially closed for any `ℵ₀ ≤ κ`). -/
theorem not_isKappaExistentiallyClosed_zmod2 :
    ¬ IsKappaExistentiallyClosed (Multiplicative (ZMod 2)) ℵ₀ :=
  not_isKappaExistentiallyClosed_of_finite (Multiplicative (ZMod 2)) le_rfl

end ExponentialLowerBound

end Group
