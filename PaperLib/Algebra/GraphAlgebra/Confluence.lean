module

public import PaperLib.Algebra.GraphAlgebra.GraphMonoid
public import Mathlib.Logic.Relation

/-!
# Confluence, Refinement, Covering Quivers, and Cancellativity of Graph and Talented Monoids

This module develops the Ara–Moreno–Pardo rewriting theory of graph monoids $M_Q$ and talented
monoids $T_Q$ over arbitrary quivers $Q = (V, E)$ (with zero finiteness assumptions on $V$):

1. **Refinement monoids (`namespace AddCommMonoid`)**: `AddCommMonoid.IsRefinement`, equivalence
   transfer `IsRefinement.of_addEquiv`, coordinatewise refinement of `ℕ` and `(α →₀ ℕ)`, and a
   nontrivial separation witness on $\{n \in \mathbb{N} \mid n \ne 1\}$.
2. **Rewriting, splitting, confluence, and refinement for $M_Q$ (`namespace Quiver.GraphMonoid`)**:
   `starSum`, `Step1`, `Step`, the Ara–Moreno–Pardo Splitting Lemma (`step1_add_iff`,
   `step_add_iff`, `step_finset_sum`), the Strong Diamond Property and Confluence Lemma
   (`step1_diamond`, `step_diamond`, `mk_eq_mk_iff_exists_step`), and `GraphMonoid.isRefinement`.
3. **Covering quivers and covering presentation of $T_Q$ (`namespace Quiver`)**:
   `Quiver.CoveringQuiver`, `CoveringQuiver.starEquiv`, regularity/sink/row-finiteness
   preservation, universal acyclicity `CoveringQuiver.isAcyclic`, and
   `TalentedMonoid.equivGraphMonoidCovering : TalentedMonoid V ≃+ GraphMonoid (CoveringQuiver V)`.
4. **Confluence, shifts, weight growth, refinement, and cancellativity for $T_Q$
   (`namespace Quiver.TalentedMonoid`)**: `starSum`, `Step1`, `Step`, splitting, diamond,
   confluence, `shiftFinsupp` / `step_shift`, weight monotonicity and strict branching growth
   (`step_sum_le`, `step_sum_lt_of_two_le_card`), `TalentedMonoid.isRefinement`, level-bounded
   normal forms `pushToLevel`, universal additive cancellativity `TalentedMonoid.instIsCancelAdd`,
   and cancellativity separation witnesses between $M_Q$ and $T_Q$.

## Main declarations

* `AddCommMonoid.IsRefinement`, `AddCommMonoid.IsRefinement.of_addEquiv`,
  `AddCommMonoid.isRefinement_nat`, `AddCommMonoid.isRefinement_finsupp_nat`,
  `AddCommMonoid.exists_nontrivial_isRefinement_and_not`.
* `Quiver.GraphMonoid.starSum`, `Quiver.GraphMonoid.Step1`, `Quiver.GraphMonoid.Step`,
  `Quiver.GraphMonoid.step1_add_iff`, `Quiver.GraphMonoid.step_add_iff`,
  `Quiver.GraphMonoid.step_finset_sum`, `Quiver.GraphMonoid.step1_diamond`,
  `Quiver.GraphMonoid.step_diamond`, `Quiver.GraphMonoid.mk_eq_mk_iff_exists_step`,
  `Quiver.GraphMonoid.isRefinement`.
* `Quiver.CoveringQuiver`, `Quiver.CoveringQuiver.instQuiver`, `Quiver.CoveringQuiver.equivProd`,
  `Quiver.CoveringQuiver.starEquiv`, `Quiver.CoveringQuiver.isRegularVertex_iff`,
  `Quiver.CoveringQuiver.isSink_iff`, `Quiver.IsRowFinite.coveringQuiver`,
  `Quiver.CoveringQuiver.isAcyclic`, `Quiver.TalentedMonoid.equivGraphMonoidCovering`.
* `Quiver.TalentedMonoid.starSum`, `Quiver.TalentedMonoid.Step1`, `Quiver.TalentedMonoid.Step`,
  `Quiver.TalentedMonoid.step1_add_iff`, `Quiver.TalentedMonoid.step_add_iff`,
  `Quiver.TalentedMonoid.step_finset_sum`, `Quiver.TalentedMonoid.step1_diamond`,
  `Quiver.TalentedMonoid.step_diamond`, `Quiver.TalentedMonoid.mk_eq_mk_iff_exists_step`,
  `Quiver.TalentedMonoid.shiftFinsupp`, `Quiver.TalentedMonoid.step_shift`,
  `Quiver.TalentedMonoid.step_sum_le`, `Quiver.TalentedMonoid.step_sum_lt_of_two_le_card`,
  `Quiver.TalentedMonoid.isRefinement`, `Quiver.TalentedMonoid.pushToLevel`,
  `Quiver.TalentedMonoid.step_pushToLevel`, `Quiver.TalentedMonoid.pushToLevel_eq_of_step`,
  `Quiver.TalentedMonoid.instIsCancelAdd`,
  `Quiver.exists_not_isCancelAdd_graphMonoid_and_isCancelAdd_talentedMonoid`,
  `Quiver.not_isCancelAdd_graphMonoid_completeTwoQuiver`.
-/

public section

universe u v

/-! ### 1. Refinement monoids -/

namespace AddCommMonoid
section Refinement
variable {M : Type*} [AddCommMonoid M]

variable (M) in
/-- An additive commutative monoid `M` is a *refinement monoid* if every identity `a + b = c + d`
admits a $2 \times 2$ refinement matrix `e₁, e₂, e₃, e₄ : M`. -/
@[expose] def IsRefinement : Prop :=
  ∀ ⦃a b c d : M⦄, a + b = c + d →
    ∃ e₁ e₂ e₃ e₄ : M, a = e₁ + e₂ ∧ b = e₃ + e₄ ∧ c = e₁ + e₃ ∧ d = e₂ + e₄

variable (M) in
/-- Definitional unfolding of `AddCommMonoid.IsRefinement`. -/
lemma isRefinement_def :
    IsRefinement M = ∀ ⦃a b c d : M⦄, a + b = c + d →
      ∃ e₁ e₂ e₃ e₄ : M, a = e₁ + e₂ ∧ b = e₃ + e₄ ∧ c = e₁ + e₃ ∧ d = e₂ + e₄ := (rfl)

/-- An additive commutative monoid `M` is a refinement monoid iff every identity `a + b = c + d`
admits a $2 \times 2$ refinement matrix in `M`. -/
@[simp, grind =] theorem isRefinement_iff :
    IsRefinement M ↔ ∀ ⦃a b c d : M⦄, a + b = c + d →
      ∃ e₁ e₂ e₃ e₄ : M, a = e₁ + e₂ ∧ b = e₃ + e₄ ∧ c = e₁ + e₃ ∧ d = e₂ + e₄ := Iff.rfl

/-- Refinement is preserved under additive monoid isomorphisms `M ≃+ N`. -/
theorem IsRefinement.of_addEquiv {N : Type*} [AddCommMonoid N]
    (hM : IsRefinement M) (e : M ≃+ N) : IsRefinement N := by
  intro a b c d habcd
  have hpre : e.symm a + e.symm b = e.symm c + e.symm d := by rw [← map_add, ← map_add, habcd]
  obtain ⟨e₁, e₂, e₃, e₄, ha, hb, hc, hd⟩ := hM hpre
  exact ⟨e e₁, e e₂, e e₃, e e₄,
    by rw [← map_add, ← ha, e.apply_symm_apply], by rw [← map_add, ← hb, e.apply_symm_apply],
    by rw [← map_add, ← hc, e.apply_symm_apply], by rw [← map_add, ← hd, e.apply_symm_apply]⟩

/-- Refinement is invariant under additive monoid isomorphisms `M ≃+ N`. -/
theorem isRefinement_iff_of_addEquiv {N : Type*} [AddCommMonoid N] (e : M ≃+ N) :
    IsRefinement M ↔ IsRefinement N :=
  ⟨fun h ↦ h.of_addEquiv e, fun h ↦ h.of_addEquiv e.symm⟩

/-- The natural numbers `ℕ` form a refinement monoid. -/
theorem isRefinement_nat : IsRefinement ℕ := fun a b c d h ↦ by
  refine ⟨min a c, a - min a c, c - min a c, b - (c - min a c), ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every free additive commutative monoid `α →₀ ℕ` is a refinement monoid. -/
theorem isRefinement_finsupp_nat {α : Type*} : IsRefinement (α →₀ ℕ) := by
  intro a b c d h
  let e₁ : α →₀ ℕ := Finsupp.onFinset a.support (fun i ↦ min (a i) (c i)) fun i hi ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  let e₂ : α →₀ ℕ := Finsupp.onFinset a.support (fun i ↦ a i - min (a i) (c i)) fun i hi ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  let e₃ : α →₀ ℕ := Finsupp.onFinset c.support (fun i ↦ c i - min (a i) (c i)) fun i hi ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  let e₄ : α →₀ ℕ := Finsupp.onFinset b.support (fun i ↦ b i - (c i - min (a i) (c i))) fun i hi ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  refine ⟨e₁, e₂, e₃, e₄, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; simp only [e₁, e₂, e₃, e₄, Finsupp.add_apply, Finsupp.onFinset_apply];
      have hi := DFunLike.congr_fun h i; simp only [Finsupp.add_apply] at hi; omega)

/-- **Nontrivial positive and negative witnesses for `AddCommMonoid.IsRefinement`**: `ℕ` is a
nontrivial refinement monoid, whereas $\{n \in \mathbb{N} \mid n \ne 1\}$ fails refinement on
$3 + 3 = 2 + 4$. -/
theorem exists_nontrivial_isRefinement_and_not :
    (∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M), IsRefinement M) ∧
    (∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M), ¬ IsRefinement M) := by
  refine ⟨⟨ℕ, inferInstance, inferInstance, isRefinement_nat⟩, ?_⟩
  let S : Type := {n : ℕ // n ≠ 1}
  let instMon : AddCommMonoid S :=
    { add := fun x y ↦ ⟨x.1 + y.1, by have := x.2; have := y.2; omega⟩
      add_assoc := fun x y z ↦ Subtype.ext (Nat.add_assoc x.1 y.1 z.1)
      zero := ⟨0, by decide⟩
      zero_add := fun x ↦ Subtype.ext (Nat.zero_add x.1)
      add_zero := fun x ↦ Subtype.ext (Nat.add_zero x.1)
      nsmul := fun k x ↦ ⟨k * x.1, by
        have hx := x.2
        rcases k with _ | _ | k <;> rcases hxv : x.1 with _ | _ | m <;> simp_all⟩
      nsmul_zero := fun _ ↦ Subtype.ext (Nat.zero_mul _)
      nsmul_succ := fun k x ↦ Subtype.ext (Nat.succ_mul k x.1)
      add_comm := fun x y ↦ Subtype.ext (Nat.add_comm x.1 y.1) }
  refine ⟨S, instMon, ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, fun href ↦ ?_⟩
  let a : S := ⟨3, by decide⟩; let c : S := ⟨2, by decide⟩; let d : S := ⟨4, by decide⟩
  have heq : @HAdd.hAdd S S S _ a a = @HAdd.hAdd S S S _ c d := Subtype.ext rfl
  obtain ⟨e₁, e₂, e₃, e₄, ha, hb, hc, hd⟩ := href heq
  have h1 : 3 = e₁.1 + e₂.1 := congrArg Subtype.val ha
  have h2 : 3 = e₃.1 + e₄.1 := congrArg Subtype.val hb
  have h3 : 2 = e₁.1 + e₃.1 := congrArg Subtype.val hc
  have h4 : 4 = e₂.1 + e₄.1 := congrArg Subtype.val hd
  have ne1 := e₁.2; have ne2 := e₂.2; have ne3 := e₃.2; have ne4 := e₄.2; omega

end Refinement
end AddCommMonoid

/-! ### 2. Single-step and multi-step rewrites, confluence, and refinement for `GraphMonoid V` -/

namespace Quiver

section FinsuppHelpers

private lemma finsupp_add_left_cancel {α : Type*} {a b c : α →₀ ℕ} (h : a + b = a + c) :
    b = c := by
  ext x; have hx := DFunLike.congr_fun h x; simp only [Finsupp.add_apply] at hx; omega

private lemma finsupp_exists_single_add {α : Type*} {x : α →₀ ℕ} {u : α} (hu : 0 < x u) :
    ∃ y : α →₀ ℕ, x = Finsupp.single u 1 + y := by
  classical
  refine ⟨Finsupp.onFinset x.support (fun v ↦ if v = u then x v - 1 else x v) fun v hv ↦ ?_, ?_⟩
  · rw [Finsupp.mem_support_iff]; intro h0; apply hv; split_ifs <;> omega
  · ext v; simp only [Finsupp.add_apply, Finsupp.onFinset_apply]
    by_cases hv : v = u
    · subst hv; simp only [Finsupp.single_eq_same, ↓reduceIte]; omega
    · simp only [Finsupp.single_eq_of_ne hv, hv, ↓reduceIte, zero_add]

private lemma finsupp_sum_add_val {α : Type*} (a b : α →₀ ℕ) :
    (a + b).sum (fun _ k ↦ k) = a.sum (fun _ k ↦ k) + b.sum (fun _ k ↦ k) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma finsupp_sum_finsum_single_one {α ι : Type*} [Finite ι] (f : ι → α) :
    (∑ᶠ i : ι, Finsupp.single (f i) (1 : ℕ)).sum (fun _ k ↦ k) = Nat.card ι := by
  cases nonempty_fintype ι
  let W : (α →₀ ℕ) →+ ℕ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℕ
  have hW : ∀ x : α →₀ ℕ, W x = x.sum (fun _ k ↦ k) := fun _ ↦ rfl
  rw [← hW, W.map_finsum (Set.toFinite _), finsum_eq_sum_of_fintype]
  simp only [hW, Finsupp.sum_single_index, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

private lemma mem_support_finsum_single_one {α ι : Type*} [Finite ι] (f : ι → α) (i₀ : ι) :
    f i₀ ∈ (∑ᶠ i : ι, Finsupp.single (f i) (1 : ℕ)).support := by
  classical
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype, Finsupp.mem_support_iff]
  let ev : (α →₀ ℕ) →+ ℕ :=
    ⟨⟨fun g ↦ g (f i₀), Finsupp.zero_apply⟩, fun g₁ g₂ ↦ Finsupp.add_apply g₁ g₂ (f i₀)⟩
  have hev : (∑ i : ι, Finsupp.single (f i) (1 : ℕ)) (f i₀) =
      ∑ i : ι, Finsupp.single (f i) (1 : ℕ) (f i₀) := map_sum ev _ _
  rw [hev, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Finsupp.single_eq_same]
  omega

end FinsuppHelpers

namespace GraphMonoid
section Rewriting
variable {V : Type u} [Quiver.{v} V]

/-- The outgoing star sum $\sum_{(v, e) \in \mathrm{Star}_Q(u)} a_v \in \mathbb{N}^{(V)}$. -/
noncomputable def starSum (u : V) : V →₀ ℕ := ∑ᶠ s : Star u, Finsupp.single s.1 1

/-- Definitional unfolding of `GraphMonoid.starSum`. -/
lemma starSum_def (u : V) : starSum u = ∑ᶠ s : Star u, Finsupp.single s.1 1 := (rfl)

/-- In `GraphMonoid V`, the image of `starSum u` at a regular vertex `u` equals `of u`. -/
theorem mk_starSum_eq_of {u : V} (hu : IsRegularVertex u) : mk (starSum u) = of u := by
  have _ : Finite (Star u) := hu.2
  rw [starSum_def, (mk (V := V)).map_finsum (Set.toFinite _)]
  exact (finsum_congr fun s : Star u ↦ mk_single_one s.1).trans (of_eq_sum_star hu).symm

/-- Single-step Cuntz–Krieger rewrite on `V →₀ ℕ`, replacing `single u 1` by `starSum u` at a
regular vertex `u`. -/
@[expose] def Step1 (a b : V →₀ ℕ) : Prop :=
  ∃ (u : V) (r : V →₀ ℕ), IsRegularVertex u ∧ a = Finsupp.single u 1 + r ∧ b = starSum u + r

/-- Definitional unfolding of `GraphMonoid.Step1`. -/
lemma step1_def (a b : V →₀ ℕ) :
    Step1 a b = ∃ (u : V) (r : V →₀ ℕ), IsRegularVertex u ∧
      a = Finsupp.single u 1 + r ∧ b = starSum u + r := (rfl)

/-- Multi-step Cuntz–Krieger rewrite `Relation.ReflTransGen Step1` on `V →₀ ℕ`. -/
@[expose] def Step (a b : V →₀ ℕ) : Prop := Relation.ReflTransGen Step1 a b

/-- Definitional unfolding of `GraphMonoid.Step`. -/
lemma step_def (a b : V →₀ ℕ) : Step a b = Relation.ReflTransGen Step1 a b := (rfl)

/-- A single rewrite step induces a multi-step rewrite. -/
theorem Step1.step {a b : V →₀ ℕ} (h : Step1 a b) : Step a b := Relation.ReflTransGen.single h

/-- Reflexivity of `GraphMonoid.Step`. -/
@[refl] theorem Step.refl (a : V →₀ ℕ) : Step a a := Relation.ReflTransGen.refl

/-- Transitivity of `GraphMonoid.Step`. -/
@[trans] theorem Step.trans {a b c : V →₀ ℕ} (hab : Step a b) (hbc : Step b c) : Step a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Single-step rewrites are preserved under adding a term on the right. -/
theorem Step1.add_right {a b : V →₀ ℕ} (h : Step1 a b) (c : V →₀ ℕ) : Step1 (a + c) (b + c) := by
  obtain ⟨u, r, hu, rfl, rfl⟩ := h; exact ⟨u, r + c, hu, add_assoc _ _ _, add_assoc _ _ _⟩

/-- Single-step rewrites are preserved under adding a term on the left. -/
theorem Step1.add_left (c : V →₀ ℕ) {a b : V →₀ ℕ} (h : Step1 a b) : Step1 (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact h.add_right c

/-- Multi-step rewrites are preserved under adding a term on the right. -/
theorem Step.add_right {a b : V →₀ ℕ} (h : Step a b) (c : V →₀ ℕ) : Step (a + c) (b + c) := by
  induction h with
  | refl => exact Step.refl _
  | tail _ hbc ih => exact ih.trans (hbc.add_right c).step

/-- Multi-step rewrites are preserved under adding a term on the left. -/
theorem Step.add_left (c : V →₀ ℕ) {a b : V →₀ ℕ} (h : Step a b) : Step (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact h.add_right c

/-- Multi-step rewrites are compatible with componentwise addition. -/
theorem Step.add {a₁ b₁ a₂ b₂ : V →₀ ℕ} (h₁ : Step a₁ b₁) (h₂ : Step a₂ b₂) :
    Step (a₁ + a₂) (b₁ + b₂) :=
  (h₁.add_right a₂).trans (h₂.add_left b₁)

/-- Single-step rewrites preserve quotient classes in `GraphMonoid V`. -/
theorem Step1.mk_eq {a b : V →₀ ℕ} (h : Step1 a b) : mk a = mk b := by
  obtain ⟨u, r, hu, rfl, rfl⟩ := h; rw [map_add, map_add, mk_single_one, mk_starSum_eq_of hu]

/-- Multi-step rewrites preserve quotient classes in `GraphMonoid V`. -/
theorem Step.mk_eq {a b : V →₀ ℕ} (h : Step a b) : mk a = mk b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.mk_eq

/-- No single-step rewrite originates from `0`. -/
theorem not_step1_zero (b : V →₀ ℕ) : ¬ Step1 (0 : V →₀ ℕ) b := by
  rintro ⟨u, r, _, ha, _⟩
  have hu := DFunLike.congr_fun ha u
  simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hu; omega

/-- The only multi-step rewrite originating from `0` is `0` itself. -/
@[simp, grind =] theorem step_zero_iff {b : V →₀ ℕ} : Step (0 : V →₀ ℕ) b ↔ b = 0 := by
  rw [step_def, Relation.reflTransGen_iff_eq not_step1_zero]

/-- **Single-step splitting**: a single rewrite from `a₁ + a₂` rewrites either `a₁` or `a₂`. -/
theorem step1_add_iff {a₁ a₂ b : V →₀ ℕ} :
    Step1 (a₁ + a₂) b ↔
      (∃ b₁, b = b₁ + a₂ ∧ Step1 a₁ b₁) ∨ (∃ b₂, b = a₁ + b₂ ∧ Step1 a₂ b₂) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, r, hu, ha, rfl⟩ := h
    have hu_eq := DFunLike.congr_fun ha u
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hu_eq
    rcases (by omega : 0 < a₁ u ∨ 0 < a₂ u) with h1 | h2
    · obtain ⟨r₁, hr₁⟩ := finsupp_exists_single_add h1
      have hr : r₁ + a₂ = r := finsupp_add_left_cancel (by rw [← add_assoc, ← hr₁, ha])
      exact Or.inl ⟨starSum u + r₁, by rw [← hr, add_assoc], ⟨u, r₁, hu, hr₁, rfl⟩⟩
    · obtain ⟨r₂, hr₂⟩ := finsupp_exists_single_add h2
      have hr : a₁ + r₂ = r := finsupp_add_left_cancel <| by
        calc Finsupp.single u 1 + (a₁ + r₂) = a₁ + (Finsupp.single u 1 + r₂) := add_left_comm _ _ _
          _ = a₁ + a₂ := by rw [← hr₂]
          _ = Finsupp.single u 1 + r := ha
      exact Or.inr ⟨starSum u + r₂, by rw [← hr, add_left_comm], ⟨u, r₂, hu, hr₂, rfl⟩⟩
  · rintro (⟨b₁, rfl, h₁⟩ | ⟨b₂, rfl, h₂⟩)
    · exact h₁.add_right a₂
    · exact h₂.add_left a₁

/-- **Ara–Moreno–Pardo Splitting Lemma (binary form)**: a multi-step rewrite from `a₁ + a₂`
splits into independent multi-step rewrites from `a₁` and `a₂`. -/
theorem step_add_iff {a₁ a₂ b : V →₀ ℕ} :
    Step (a₁ + a₂) b ↔ ∃ b₁ b₂, b = b₁ + b₂ ∧ Step a₁ b₁ ∧ Step a₂ b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨b₁, b₂, hb, h₁, h₂⟩ ↦ hb ▸ h₁.add h₂⟩
  generalize hx : a₁ + a₂ = x at h
  induction h with
  | refl => exact ⟨a₁, a₂, hx.symm, Step.refl a₁, Step.refl a₂⟩
  | tail _ hbc ih =>
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := ih
    rcases step1_add_iff.mp hbc with ⟨c₁, rfl, hc₁⟩ | ⟨c₂, rfl, hc₂⟩
    · exact ⟨c₁, b₂, rfl, h₁.trans hc₁.step, h₂⟩
    · exact ⟨b₁, c₂, rfl, h₁, h₂.trans hc₂.step⟩

/-- Multi-step rewrites are preserved under finite sums. -/
theorem Step.finset_sum {ι : Type*} {s : Finset ι} {f g : ι → (V →₀ ℕ)}
    (h : ∀ i ∈ s, Step (f i) (g i)) : Step (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Ara–Moreno–Pardo Splitting Lemma (`Finset.sum` form)**: a multi-step rewrite from a finite
sum splits summandwise. -/
theorem step_finset_sum {ι : Type*} {s : Finset ι} {f : ι → (V →₀ ℕ)} {b : V →₀ ℕ}
    (h : Step (∑ i ∈ s, f i) b) :
    ∃ g : ι → (V →₀ ℕ), b = ∑ i ∈ s, g i ∧ ∀ i ∈ s, Step (f i) (g i) := by
  classical
  induction s using Finset.induction generalizing b with
  | empty =>
    rw [Finset.sum_empty, step_zero_iff] at h
    exact ⟨f, by rw [h, Finset.sum_empty], fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := step_add_iff.mp h
    obtain ⟨g', rfl, hg'⟩ := ih h₂
    refine ⟨fun i ↦ if i = a then b₁ else g' i, ?_, ?_⟩
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun hia ↦ ha (hia ▸ hi)
      simp only [hne, ↓reduceIte]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using h₁
      · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
        simp only [hne, ↓reduceIte]; exact hg' i his

/-- **Strong Diamond Property**: any two single-step rewrites from the same element either
coincide or join in one step. -/
theorem step1_diamond {a b c : V →₀ ℕ} (hab : Step1 a b) (hac : Step1 a c) :
    b = c ∨ ∃ d : V →₀ ℕ, Step1 b d ∧ Step1 c d := by
  obtain ⟨u, r₁, hu, ha₁, rfl⟩ := hab
  obtain ⟨w, r₂, hw, ha₂, rfl⟩ := hac
  by_cases huw : u = w
  · subst huw; exact Or.inl (by rw [finsupp_add_left_cancel (ha₁.symm.trans ha₂)])
  · have hpos : 0 < r₁ w := by
      have hw_eq := DFunLike.congr_fun (ha₁.symm.trans ha₂) w
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm huw)] at hw_eq; omega
    obtain ⟨r, hr₁⟩ := finsupp_exists_single_add hpos
    have hr₂ : Finsupp.single u 1 + r = r₂ := finsupp_add_left_cancel <| by
      calc Finsupp.single w 1 + (Finsupp.single u 1 + r)
          = Finsupp.single u 1 + (Finsupp.single w 1 + r) := add_left_comm _ _ _
        _ = Finsupp.single u 1 + r₁ := by rw [← hr₁]
        _ = a := ha₁.symm
        _ = Finsupp.single w 1 + r₂ := ha₂
    refine Or.inr ⟨starSum u + starSum w + r,
      ⟨w, starSum u + r, hw, by rw [hr₁, add_left_comm],
        by rw [add_assoc, add_left_comm (starSum w)]⟩,
      ⟨u, starSum w + r, hu, by rw [← hr₂, add_left_comm], add_assoc _ _ _⟩⟩

/-- **Diamond Property for `GraphMonoid.Step`**: any two multi-step rewrites from the same
element admit a common multi-step descendant. -/
theorem step_diamond {a b c : V →₀ ℕ} (hab : Step a b) (hac : Step a c) :
    ∃ d : V →₀ ℕ, Step b d ∧ Step c d :=
  Relation.church_rosser (fun _ _ _ h₁ h₂ ↦
    (step1_diamond h₁ h₂).elim
      (fun heq ↦ ⟨_, heq ▸ Relation.ReflGen.refl, Relation.ReflTransGen.refl⟩)
      fun ⟨d, hbd, hcd⟩ ↦ ⟨d, Relation.ReflGen.single hbd, Relation.ReflTransGen.single hcd⟩)
    hab hac

/-- **Ara–Moreno–Pardo Confluence Lemma for $M_Q$**: two elements of `V →₀ ℕ` represent the same
class in `GraphMonoid V` iff they have a common multi-step rewrite. -/
theorem mk_eq_mk_iff_exists_step {a b : V →₀ ℕ} :
    mk a = mk b ↔ ∃ c : V →₀ ℕ, Step a c ∧ Step b c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hac, hbc⟩ ↦ hac.mk_eq.trans hbc.mk_eq.symm⟩
  let R : AddCon (V →₀ ℕ) :=
    { r := Relation.Join (Relation.ReflTransGen Step1)
      iseqv := Relation.equivalence_join (r := Relation.ReflTransGen Step1)
        fun _ _ _ ↦ step_diamond
      add' := fun ⟨c₁, h₁, h₂⟩ ⟨c₂, h₃, h₄⟩ ↦ ⟨c₁ + c₂, Step.add h₁ h₃, Step.add h₂ h₄⟩ }
  have hle : graphMonoidAddCon V ≤ R := by
    rw [graphMonoidAddCon_def]
    exact AddCon.addConGen_le.mpr fun x y hxy ↦ by
      obtain ⟨u, hu, rfl, rfl⟩ := hxy
      exact ⟨starSum u, Step1.step ⟨u, 0, hu, (add_zero _).symm, (add_zero _).symm⟩, Step.refl _⟩
  exact hle (mk_eq_mk_iff.mp h)

/-- **Refinement property of graph monoids**: `GraphMonoid V` is a refinement monoid for every
quiver `V` (with zero finiteness assumptions). -/
theorem isRefinement : AddCommMonoid.IsRefinement (GraphMonoid V) := by
  intro x₁ x₂ y₁ y₂ hxy
  obtain ⟨a₁, rfl⟩ := mk_surjective x₁; obtain ⟨a₂, rfl⟩ := mk_surjective x₂
  obtain ⟨b₁, rfl⟩ := mk_surjective y₁; obtain ⟨b₂, rfl⟩ := mk_surjective y₂
  rw [← map_add, ← map_add, mk_eq_mk_iff_exists_step] at hxy
  obtain ⟨c, ha, hb⟩ := hxy
  obtain ⟨a₁', a₂', rfl, ha₁, ha₂⟩ := step_add_iff.mp ha
  obtain ⟨b₁', b₂', hEq, hb₁, hb₂⟩ := step_add_iff.mp hb
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄⟩ := AddCommMonoid.isRefinement_finsupp_nat hEq
  exact ⟨mk e₁, mk e₂, mk e₃, mk e₄,
    by rw [ha₁.mk_eq, he₁, map_add], by rw [ha₂.mk_eq, he₂, map_add],
    by rw [hb₁.mk_eq, he₃, map_add], by rw [hb₂.mk_eq, he₄, map_add]⟩

end Rewriting
end GraphMonoid

/-! ### 3. Covering quiver and covering presentation of `TalentedMonoid V` -/

section CoveringQuiver

/-- The $\mathbb{Z}$-graded *covering quiver* $\overline{Q}$ of a quiver `V`, with vertex set
$V \times \mathbb{Z}$ and arrows $(u, n) \to (v, n + 1)$ lifting each arrow $u \to v$ in `V`. -/
@[ext]
structure CoveringQuiver (V : Type u) where
  /-- Underlying vertex in `V`. -/
  vertex : V
  /-- Integer level in `ℤ`. -/
  level : ℤ

namespace CoveringQuiver
section EquivProd
variable {V : Type u}

variable (V) in
/-- Canonical bijection `CoveringQuiver V ≃ V × ℤ`. -/
@[expose] def equivProd : CoveringQuiver V ≃ V × ℤ where
  toFun x := (x.vertex, x.level)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `equivProd V` on `x` returns `(x.vertex, x.level)`. -/
@[simp, grind =] theorem equivProd_apply (x : CoveringQuiver V) :
    equivProd V x = (x.vertex, x.level) := (rfl)

/-- Evaluating `(equivProd V).symm` on `(v, n)` returns `⟨v, n⟩`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : V × ℤ) :
    (equivProd V).symm p = ⟨p.1, p.2⟩ := (rfl)

end EquivProd

section QuiverStructure
variable {V : Type u} [Quiver.{v} V]

/-- Canonical quiver structure on `CoveringQuiver V`: arrows `(u, n) ⟶ (v, m)` are arrows
`u ⟶ v` witnessed by `m = n + 1`. -/
instance instQuiver : Quiver.{v} (CoveringQuiver V) where
  Hom x y := Subtype fun (_ : x.vertex ⟶ y.vertex) ↦ y.level = x.level + 1

/-- Canonical outgoing-star equivalence `Star x ≃ Star x.vertex`. -/
def starEquiv (x : CoveringQuiver V) : Star x ≃ Star x.vertex where
  toFun s := ⟨s.1.vertex, s.2.1⟩
  invFun s := ⟨⟨s.1, x.level + 1⟩, ⟨s.2, rfl⟩⟩
  left_inv := by rintro ⟨⟨v, l⟩, ⟨_, hl⟩⟩; dsimp only at hl; subst hl; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Evaluating `starEquiv x` extracts the base target vertex and underlying arrow. -/
@[simp, grind =] theorem starEquiv_apply (x : CoveringQuiver V) (s : Star x) :
    starEquiv x s = ⟨s.1.vertex, s.2.1⟩ := (rfl)

/-- The inverse of `starEquiv x` lifts a base outgoing arrow to level `x.level + 1`. -/
@[simp, grind =] theorem starEquiv_symm_apply (x : CoveringQuiver V) (s : Star x.vertex) :
    (starEquiv x).symm s = ⟨⟨s.1, x.level + 1⟩, ⟨s.2, rfl⟩⟩ := (rfl)

/-- A vertex `x` of `CoveringQuiver V` is regular iff `x.vertex` is regular. -/
theorem isRegularVertex_iff {x : CoveringQuiver V} :
    IsRegularVertex x ↔ IsRegularVertex x.vertex := by
  rw [isRegularVertex_iff_nonempty_star, isRegularVertex_iff_nonempty_star]
  exact and_congr (starEquiv x).nonempty_congr (starEquiv x).finite_iff

/-- A vertex `x` of `CoveringQuiver V` is a sink iff `x.vertex` is a sink. -/
@[simp, grind =] theorem isSink_iff {x : CoveringQuiver V} :
    TauCeti.Quiver.IsSink x ↔ TauCeti.Quiver.IsSink x.vertex := by
  rw [isSink_iff_isEmpty_star, isSink_iff_isEmpty_star]
  exact (starEquiv x).isEmpty_congr

/-- Every directed path in `CoveringQuiver V` increases the integer level by its length. -/
theorem level_path {x y : CoveringQuiver V} (p : Path x y) :
    y.level = x.level + p.length := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [e.2, ih, Path.length_cons]; omega

/-- **Universal acyclicity of covering quivers**: `CoveringQuiver V` is acyclic for every `V`. -/
theorem isAcyclic : TauCeti.Quiver.IsAcyclic (CoveringQuiver V) :=
  TauCeti.Quiver.isAcyclic_def.mpr fun _ p ↦
    (Path.length_eq_zero_iff p).mp (by have := level_path p; omega)

end QuiverStructure
end CoveringQuiver

/-- The covering quiver of a row-finite quiver is row-finite. -/
theorem IsRowFinite.coveringQuiver {V : Type u} [Quiver.{v} V] (hrow : IsRowFinite V) :
    IsRowFinite (CoveringQuiver V) :=
  fun x ↦ (CoveringQuiver.starEquiv x).finite_iff.mpr (hrow x.vertex)

end CoveringQuiver

namespace TalentedMonoid
section CoveringEquiv
variable {V : Type u} [Quiver.{v} V]

private noncomputable def toCoveringHom :
    TalentedMonoid V →+ GraphMonoid (CoveringQuiver V) :=
  (talentedMonoidAddCon V).lift
    (Finsupp.liftAddHom fun p : V × ℤ ↦
      multiplesHom (GraphMonoid (CoveringQuiver V)) (GraphMonoid.of ⟨p.1, p.2⟩))
    (by
      rw [talentedMonoidAddCon_def]
      exact AddCon.addConGen_le.mpr fun _ _ hxy ↦ by
        obtain ⟨u, n, hu, rfl, rfl⟩ := hxy
        have _ : Finite (Star u) := hu.2
        let F := Finsupp.liftAddHom fun p : V × ℤ ↦
          multiplesHom (GraphMonoid (CoveringQuiver V)) (GraphMonoid.of ⟨p.1, p.2⟩)
        change F (Finsupp.single (u, n) 1) = F (∑ᶠ s : Star u, Finsupp.single (s.1, n + 1) 1)
        rw [F.map_finsum (Set.toFinite _)]
        simp only [F, Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul]
        rw [GraphMonoid.of_eq_sum_star (CoveringQuiver.isRegularVertex_iff.mpr hu),
          ← finsum_comp_equiv (CoveringQuiver.starEquiv ⟨u, n⟩).symm]
        rfl)

private lemma toCoveringHom_of (v : V) (n : ℤ) :
    toCoveringHom (of v n) = GraphMonoid.of ⟨v, n⟩ := by
  rw [of_def, mk_def]
  exact (Finsupp.liftAddHom_apply_single _ (v, n) 1).trans (by simp)

private noncomputable def fromCoveringHom :
    GraphMonoid (CoveringQuiver V) →+ TalentedMonoid V :=
  GraphMonoid.lift (fun x ↦ of x.vertex x.level) fun x hx ↦ by
    rw [of_eq_sum_star_succ (CoveringQuiver.isRegularVertex_iff.mp hx) x.level,
      ← finsum_comp_equiv (CoveringQuiver.starEquiv x)]
    exact finsum_congr fun s ↦ by simp only [CoveringQuiver.starEquiv_apply, s.2.2]

private lemma fromCoveringHom_of (x : CoveringQuiver V) :
    fromCoveringHom (GraphMonoid.of x) = of x.vertex x.level := by
  rw [fromCoveringHom, GraphMonoid.lift_of]

/-- **Covering-quiver presentation of $T_Q$**: canonical additive monoid isomorphism
`TalentedMonoid V ≃+ GraphMonoid (CoveringQuiver V)` sending `of v n` to `GraphMonoid.of ⟨v, n⟩`. -/
noncomputable def equivGraphMonoidCovering :
    TalentedMonoid V ≃+ GraphMonoid (CoveringQuiver V) :=
  AddMonoidHom.toAddEquiv toCoveringHom fromCoveringHom
    (hom_ext fun v n ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toCoveringHom_of,
        fromCoveringHom_of])
    (GraphMonoid.hom_ext fun x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, fromCoveringHom_of,
        toCoveringHom_of])

/-- Evaluating `equivGraphMonoidCovering` on `of v n` gives `GraphMonoid.of ⟨v, n⟩`. -/
@[simp, grind =] theorem equivGraphMonoidCovering_of (v : V) (n : ℤ) :
    equivGraphMonoidCovering (of v n) = GraphMonoid.of ⟨v, n⟩ := toCoveringHom_of v n

/-- Evaluating `equivGraphMonoidCovering.symm` on `GraphMonoid.of x` gives
`of x.vertex x.level`. -/
@[simp, grind =] theorem equivGraphMonoidCovering_symm_of (x : CoveringQuiver V) :
    (equivGraphMonoidCovering (V := V)).symm (GraphMonoid.of x) = of x.vertex x.level :=
  fromCoveringHom_of x

end CoveringEquiv

/-! ### 4. Confluence, shifts, weight growth, refinement, and cancellativity of $T_Q$ -/

section FinsuppEquivs
variable {V : Type u}

private def toCoveringFinsupp : ((V × ℤ) →₀ ℕ) ≃+ (CoveringQuiver V →₀ ℕ) :=
  Finsupp.domCongr (CoveringQuiver.equivProd V).symm

private lemma toCoveringFinsupp_single (v : V) (n : ℤ) (k : ℕ) :
    toCoveringFinsupp (Finsupp.single (v, n) k) = Finsupp.single (⟨v, n⟩ : CoveringQuiver V) k := by
  simp [toCoveringFinsupp, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Shift automorphism of `(V × ℤ) →₀ ℕ` translating the integer level coordinate by `m : ℤ`. -/
def shiftFinsupp (m : ℤ) : ((V × ℤ) →₀ ℕ) ≃+ ((V × ℤ) →₀ ℕ) :=
  Finsupp.domCongr (Equiv.prodCongrRight fun _ ↦ Equiv.addRight m)

/-- Definitional unfolding of `TalentedMonoid.shiftFinsupp`. -/
lemma shiftFinsupp_def (m : ℤ) :
    shiftFinsupp (V := V) m =
      Finsupp.domCongr (Equiv.prodCongrRight fun _ ↦ Equiv.addRight m) := (rfl)

/-- Evaluating `shiftFinsupp m` on a single generator shifts its integer level by `m`. -/
@[simp, grind =] theorem shiftFinsupp_single (m : ℤ) (v : V) (n : ℤ) (k : ℕ) :
    shiftFinsupp m (Finsupp.single (v, n) k) = Finsupp.single (v, n + m) k := by
  simp [shiftFinsupp_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Pointwise evaluation of `shiftFinsupp m`. -/
@[simp, grind =] theorem shiftFinsupp_apply (m : ℤ) (a : (V × ℤ) →₀ ℕ) (v : V) (n : ℤ) :
    shiftFinsupp m a (v, n) = a (v, n - m) := by
  simp [shiftFinsupp_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

/-- The inverse of `shiftFinsupp m` is `shiftFinsupp (-m)`. -/
@[simp] theorem shiftFinsupp_symm (m : ℤ) :
    (shiftFinsupp (V := V) m).symm = shiftFinsupp (-m) := by
  ext a ⟨v, n⟩; simp [shiftFinsupp_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

end FinsuppEquivs

section RewritingAndCancel
variable {V : Type u} [Quiver.{v} V]

/-- The shifted outgoing star sum $\sum_{(w, e) \in \mathrm{Star}_Q(v)} a_w(n + 1)$. -/
noncomputable def starSum (v : V) (n : ℤ) : (V × ℤ) →₀ ℕ :=
  ∑ᶠ s : Star v, Finsupp.single (s.1, n + 1) 1

/-- Definitional unfolding of `TalentedMonoid.starSum`. -/
lemma starSum_def (v : V) (n : ℤ) :
    starSum v n = ∑ᶠ s : Star v, Finsupp.single (s.1, n + 1) 1 := (rfl)

/-- In `TalentedMonoid V`, the quotient image of `starSum v n` at a regular `v` is `of v n`. -/
theorem mk_starSum_eq_of {v : V} (hv : IsRegularVertex v) (n : ℤ) :
    mk (starSum v n) = of v n := by
  have _ : Finite (Star v) := hv.2
  rw [starSum_def, (mk (V := V)).map_finsum (Set.toFinite _)]
  exact (finsum_congr fun s : Star v ↦ mk_single_one s.1 (n + 1)).trans
    (of_eq_sum_star_succ hv n).symm

/-- Single-step shifted Cuntz–Krieger rewrite on `(V × ℤ) →₀ ℕ`. -/
@[expose] def Step1 (a b : (V × ℤ) →₀ ℕ) : Prop :=
  ∃ (v : V) (n : ℤ) (r : (V × ℤ) →₀ ℕ), IsRegularVertex v ∧
    a = Finsupp.single (v, n) 1 + r ∧ b = starSum v n + r

/-- Definitional unfolding of `TalentedMonoid.Step1`. -/
lemma step1_def (a b : (V × ℤ) →₀ ℕ) :
    Step1 a b = ∃ (v : V) (n : ℤ) (r : (V × ℤ) →₀ ℕ), IsRegularVertex v ∧
      a = Finsupp.single (v, n) 1 + r ∧ b = starSum v n + r := (rfl)

/-- Multi-step shifted Cuntz–Krieger rewrite `Relation.ReflTransGen Step1` on `(V × ℤ) →₀ ℕ`. -/
@[expose] def Step (a b : (V × ℤ) →₀ ℕ) : Prop := Relation.ReflTransGen Step1 a b

/-- Definitional unfolding of `TalentedMonoid.Step`. -/
lemma step_def (a b : (V × ℤ) →₀ ℕ) : Step a b = Relation.ReflTransGen Step1 a b := (rfl)

/-- A single rewrite step induces a multi-step rewrite. -/
theorem Step1.step {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) : Step a b := Relation.ReflTransGen.single h

/-- Reflexivity of `TalentedMonoid.Step`. -/
@[refl] theorem Step.refl (a : (V × ℤ) →₀ ℕ) : Step a a := Relation.ReflTransGen.refl

/-- Transitivity of `TalentedMonoid.Step`. -/
@[trans] theorem Step.trans {a b c : (V × ℤ) →₀ ℕ} (hab : Step a b) (hbc : Step b c) : Step a c :=
  Relation.ReflTransGen.trans hab hbc

private lemma toCoveringFinsupp_starSum {v : V} (hv : IsRegularVertex v) (n : ℤ) :
    toCoveringFinsupp (starSum v n) = GraphMonoid.starSum (⟨v, n⟩ : CoveringQuiver V) := by
  have _ : Finite (Star v) := hv.2
  rw [starSum_def, GraphMonoid.starSum_def,
    map_finsum (toCoveringFinsupp (V := V)) (Set.toFinite _),
    ← finsum_comp_equiv (CoveringQuiver.starEquiv ⟨v, n⟩).symm]
  exact finsum_congr fun s ↦ toCoveringFinsupp_single s.1 (n + 1) 1

private lemma step1_iff_covering {a b : (V × ℤ) →₀ ℕ} :
    Step1 a b ↔ GraphMonoid.Step1 (toCoveringFinsupp a) (toCoveringFinsupp b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, n, r, hv, rfl, rfl⟩
    exact ⟨⟨v, n⟩, toCoveringFinsupp r, CoveringQuiver.isRegularVertex_iff.mpr hv,
      by rw [map_add, toCoveringFinsupp_single], by rw [map_add, toCoveringFinsupp_starSum hv n]⟩
  · rintro ⟨⟨v, n⟩, r', hx, ha, hb⟩
    have hv : IsRegularVertex v := CoveringQuiver.isRegularVertex_iff.mp hx
    exact ⟨v, n, toCoveringFinsupp.symm r', hv,
      toCoveringFinsupp.injective
        (by rw [map_add, toCoveringFinsupp_single, toCoveringFinsupp.apply_symm_apply, ha]),
      toCoveringFinsupp.injective
        (by rw [map_add, toCoveringFinsupp_starSum hv n, toCoveringFinsupp.apply_symm_apply, hb])⟩

private lemma step_iff_covering {a b : (V × ℤ) →₀ ℕ} :
    Step a b ↔ GraphMonoid.Step (toCoveringFinsupp a) (toCoveringFinsupp b) := by
  refine ⟨fun h ↦ Relation.ReflTransGen.lift toCoveringFinsupp
      (fun _ _ h1 ↦ step1_iff_covering.mp h1) _ _ h, fun h ↦ ?_⟩
  have h' := Relation.ReflTransGen.lift (toCoveringFinsupp (V := V)).symm
    (fun _ _ h1 ↦ step1_iff_covering.mpr (by simpa using h1)) _ _ h
  dsimp only [Function.onFun] at h'
  rwa [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at h'

private lemma equivGraphMonoidCovering_mk (a : (V × ℤ) →₀ ℕ) :
    equivGraphMonoidCovering (mk a) = GraphMonoid.mk (toCoveringFinsupp a) := by
  have hhom : equivGraphMonoidCovering.toAddMonoidHom.comp (mk (V := V)) =
      (GraphMonoid.mk (V := CoveringQuiver V)).comp toCoveringFinsupp.toAddMonoidHom :=
    Finsupp.addHom_ext' fun ⟨v, n⟩ ↦ AddMonoidHom.ext_nat <| by
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddEquiv.coe_toAddMonoidHom,
        mk_single_one, equivGraphMonoidCovering_of, toCoveringFinsupp_single,
        GraphMonoid.mk_single_one]
  exact DFunLike.congr_fun hhom a

/-- Single-step rewrites on `(V × ℤ) →₀ ℕ` are preserved under right addition. -/
theorem Step1.add_right {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) (c : (V × ℤ) →₀ ℕ) :
    Step1 (a + c) (b + c) := by
  rw [step1_iff_covering, map_add, map_add]
  exact (step1_iff_covering.mp h).add_right (toCoveringFinsupp c)

/-- Single-step rewrites on `(V × ℤ) →₀ ℕ` are preserved under left addition. -/
theorem Step1.add_left (c : (V × ℤ) →₀ ℕ) {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) :
    Step1 (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact h.add_right c

/-- Multi-step rewrites on `(V × ℤ) →₀ ℕ` are preserved under right addition. -/
theorem Step.add_right {a b : (V × ℤ) →₀ ℕ} (h : Step a b) (c : (V × ℤ) →₀ ℕ) :
    Step (a + c) (b + c) := by
  rw [step_iff_covering, map_add, map_add]
  exact (step_iff_covering.mp h).add_right (toCoveringFinsupp c)

/-- Multi-step rewrites on `(V × ℤ) →₀ ℕ` are preserved under left addition. -/
theorem Step.add_left (c : (V × ℤ) →₀ ℕ) {a b : (V × ℤ) →₀ ℕ} (h : Step a b) :
    Step (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact h.add_right c

/-- Multi-step rewrites on `(V × ℤ) →₀ ℕ` are compatible with addition. -/
theorem Step.add {a₁ b₁ a₂ b₂ : (V × ℤ) →₀ ℕ} (h₁ : Step a₁ b₁) (h₂ : Step a₂ b₂) :
    Step (a₁ + a₂) (b₁ + b₂) :=
  (h₁.add_right a₂).trans (h₂.add_left b₁)

/-- Single-step rewrites preserve quotient classes in `TalentedMonoid V`. -/
theorem Step1.mk_eq {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) : mk a = mk b :=
  equivGraphMonoidCovering.injective <| by
    rw [equivGraphMonoidCovering_mk, equivGraphMonoidCovering_mk]
    exact (step1_iff_covering.mp h).mk_eq

/-- Multi-step rewrites preserve quotient classes in `TalentedMonoid V`. -/
theorem Step.mk_eq {a b : (V × ℤ) →₀ ℕ} (h : Step a b) : mk a = mk b :=
  equivGraphMonoidCovering.injective <| by
    rw [equivGraphMonoidCovering_mk, equivGraphMonoidCovering_mk]
    exact (step_iff_covering.mp h).mk_eq

/-- Multi-step rewrites on `(V × ℤ) →₀ ℕ` are preserved under finite sums. -/
theorem Step.finset_sum {ι : Type*} {s : Finset ι} {f g : ι → ((V × ℤ) →₀ ℕ)}
    (h : ∀ i ∈ s, Step (f i) (g i)) : Step (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [step_iff_covering, map_sum, map_sum]
  exact GraphMonoid.Step.finset_sum fun i hi ↦ step_iff_covering.mp (h i hi)

/-- **Single-step splitting for `TalentedMonoid V`**. -/
theorem step1_add_iff {a₁ a₂ b : (V × ℤ) →₀ ℕ} :
    Step1 (a₁ + a₂) b ↔
      (∃ b₁, b = b₁ + a₂ ∧ Step1 a₁ b₁) ∨ (∃ b₂, b = a₁ + b₂ ∧ Step1 a₂ b₂) := by
  rw [step1_iff_covering, map_add, GraphMonoid.step1_add_iff]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨c₁, hc, h₁⟩
    exact ⟨toCoveringFinsupp.symm c₁, toCoveringFinsupp.injective (by simpa [map_add] using hc),
      step1_iff_covering.mpr (by simpa using h₁)⟩
  · rintro ⟨b₁, rfl, h₁⟩
    exact ⟨toCoveringFinsupp b₁, map_add _ _ _, step1_iff_covering.mp h₁⟩
  · rintro ⟨c₂, hc, h₂⟩
    exact ⟨toCoveringFinsupp.symm c₂, toCoveringFinsupp.injective (by simpa [map_add] using hc),
      step1_iff_covering.mpr (by simpa using h₂)⟩
  · rintro ⟨b₂, rfl, h₂⟩
    exact ⟨toCoveringFinsupp b₂, map_add _ _ _, step1_iff_covering.mp h₂⟩

/-- **Splitting Lemma for `TalentedMonoid V`**: a multi-step rewrite from `a₁ + a₂` splits into
independent multi-step rewrites from `a₁` and `a₂`. -/
theorem step_add_iff {a₁ a₂ b : (V × ℤ) →₀ ℕ} :
    Step (a₁ + a₂) b ↔ ∃ b₁ b₂, b = b₁ + b₂ ∧ Step a₁ b₁ ∧ Step a₂ b₂ := by
  rw [step_iff_covering, map_add, GraphMonoid.step_add_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, hc, h₁, h₂⟩
    exact ⟨toCoveringFinsupp.symm c₁, toCoveringFinsupp.symm c₂,
      toCoveringFinsupp.injective (by simpa [map_add] using hc),
      step_iff_covering.mpr (by simpa using h₁), step_iff_covering.mpr (by simpa using h₂)⟩
  · rintro ⟨b₁, b₂, rfl, h₁, h₂⟩
    exact ⟨toCoveringFinsupp b₁, toCoveringFinsupp b₂, map_add _ _ _,
      step_iff_covering.mp h₁, step_iff_covering.mp h₂⟩

/-- **Splitting Lemma (`Finset.sum` form) for `TalentedMonoid V`**. -/
theorem step_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ((V × ℤ) →₀ ℕ)} {b : (V × ℤ) →₀ ℕ}
    (h : Step (∑ i ∈ s, f i) b) :
    ∃ g : ι → ((V × ℤ) →₀ ℕ), b = ∑ i ∈ s, g i ∧ ∀ i ∈ s, Step (f i) (g i) := by
  rw [step_iff_covering, map_sum] at h
  obtain ⟨g', hg', hstep⟩ := GraphMonoid.step_finset_sum h
  exact ⟨fun i ↦ toCoveringFinsupp.symm (g' i),
    toCoveringFinsupp.injective (by simpa [map_sum] using hg'),
    fun i hi ↦ step_iff_covering.mpr (by simpa using hstep i hi)⟩

/-- **Strong Diamond Property for `TalentedMonoid V`**. -/
theorem step1_diamond {a b c : (V × ℤ) →₀ ℕ} (hab : Step1 a b) (hac : Step1 a c) :
    b = c ∨ ∃ d : (V × ℤ) →₀ ℕ, Step1 b d ∧ Step1 c d := by
  rcases GraphMonoid.step1_diamond (step1_iff_covering.mp hab) (step1_iff_covering.mp hac) with
    heq | ⟨d', hbd, hcd⟩
  · exact Or.inl (toCoveringFinsupp.injective heq)
  · exact Or.inr ⟨toCoveringFinsupp.symm d',
      step1_iff_covering.mpr (by simpa using hbd), step1_iff_covering.mpr (by simpa using hcd)⟩

/-- **Diamond Property for `TalentedMonoid.Step`**. -/
theorem step_diamond {a b c : (V × ℤ) →₀ ℕ} (hab : Step a b) (hac : Step a c) :
    ∃ d : (V × ℤ) →₀ ℕ, Step b d ∧ Step c d := by
  obtain ⟨d', hbd, hcd⟩ :=
    GraphMonoid.step_diamond (step_iff_covering.mp hab) (step_iff_covering.mp hac)
  exact ⟨toCoveringFinsupp.symm d',
    step_iff_covering.mpr (by simpa using hbd), step_iff_covering.mpr (by simpa using hcd)⟩

/-- **Confluence Lemma for `TalentedMonoid V`**: two elements of `(V × ℤ) →₀ ℕ` represent the
same class in `TalentedMonoid V` iff they admit a common multi-step rewrite. -/
theorem mk_eq_mk_iff_exists_step {a b : (V × ℤ) →₀ ℕ} :
    mk a = mk b ↔ ∃ c : (V × ℤ) →₀ ℕ, Step a c ∧ Step b c := by
  rw [← equivGraphMonoidCovering.injective.eq_iff, equivGraphMonoidCovering_mk,
    equivGraphMonoidCovering_mk, GraphMonoid.mk_eq_mk_iff_exists_step]
  refine ⟨?_, ?_⟩
  · rintro ⟨c', ha, hb⟩
    exact ⟨toCoveringFinsupp.symm c',
      step_iff_covering.mpr (by simpa using ha), step_iff_covering.mpr (by simpa using hb)⟩
  · rintro ⟨c, ha, hb⟩
    exact ⟨toCoveringFinsupp c, step_iff_covering.mp ha, step_iff_covering.mp hb⟩

/-- **Refinement property of talented monoids**: `TalentedMonoid V` is a refinement monoid for
every quiver `V` (with zero finiteness assumptions). -/
theorem isRefinement : AddCommMonoid.IsRefinement (TalentedMonoid V) :=
  GraphMonoid.isRefinement.of_addEquiv equivGraphMonoidCovering.symm

/-- `shiftFinsupp m` descends along `mk` to `TalentedMonoid.shift m`. -/
@[simp, grind =] theorem mk_shiftFinsupp (m : ℤ) (a : (V × ℤ) →₀ ℕ) :
    mk (shiftFinsupp m a) = shift m (mk a) := by
  have hhom : (mk (V := V)).comp (shiftFinsupp m).toAddMonoidHom =
      (shift m).toAddMonoidHom.comp (mk (V := V)) :=
    Finsupp.addHom_ext' fun ⟨v, n⟩ ↦ AddMonoidHom.ext_nat <| by
      simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddEquiv.coe_toAddMonoidHom,
        shiftFinsupp_single, mk_single_one, shift_of]
  exact DFunLike.congr_fun hhom a

/-- Shifting `starSum v n` by `m` at a regular vertex `v` yields `starSum v (n + m)`. -/
theorem shiftFinsupp_starSum (m : ℤ) {v : V} (hv : IsRegularVertex v) (n : ℤ) :
    shiftFinsupp m (starSum v n) = starSum v (n + m) := by
  have _ : Finite (Star v) := hv.2
  rw [starSum_def, starSum_def, map_finsum (shiftFinsupp (V := V) m) (Set.toFinite _)]
  exact finsum_congr fun s ↦ by rw [shiftFinsupp_single, add_right_comm]

/-- Single-step rewrites on `(V × ℤ) →₀ ℕ` are equivariant under `shiftFinsupp m`. -/
theorem step1_shift (m : ℤ) {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) :
    Step1 (shiftFinsupp m a) (shiftFinsupp m b) := by
  obtain ⟨v, n, r, hv, rfl, rfl⟩ := h
  exact ⟨v, n + m, shiftFinsupp m r, hv,
    by rw [map_add, shiftFinsupp_single], by rw [map_add, shiftFinsupp_starSum m hv n]⟩

/-- Multi-step rewrites on `(V × ℤ) →₀ ℕ` are equivariant under `shiftFinsupp m`. -/
theorem step_shift (m : ℤ) {a b : (V × ℤ) →₀ ℕ} (h : Step a b) :
    Step (shiftFinsupp m a) (shiftFinsupp m b) :=
  Relation.ReflTransGen.lift (shiftFinsupp m) (fun _ _ h1 ↦ step1_shift m h1) _ _ h

/-- Multi-step rewrite equivalence under `shiftFinsupp m`. -/
@[simp, grind =] theorem step_shift_iff (m : ℤ) {a b : (V × ℤ) →₀ ℕ} :
    Step (shiftFinsupp m a) (shiftFinsupp m b) ↔ Step a b :=
  ⟨fun h ↦ by
     have h' := step_shift (-m) h
     rwa [← shiftFinsupp_symm, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at h',
   step_shift m⟩

/-- The total coefficient weight of `starSum u n` at a regular `u` is `Nat.card (Star u)`. -/
theorem starSum_sum {u : V} (hu : IsRegularVertex u) (n : ℤ) :
    (starSum u n).sum (fun _ k ↦ k) = Nat.card (Star u) := by
  have _ : Finite (Star u) := hu.2
  exact finsupp_sum_finsum_single_one fun s : Star u ↦ (s.1, n + 1)

/-- Single-step rewrites cannot decrease total coefficient weight. -/
theorem step1_sum_le {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b) :
    a.sum (fun _ k ↦ k) ≤ b.sum (fun _ k ↦ k) := by
  obtain ⟨u, n, r, hu, rfl, rfl⟩ := h
  have _ : Nonempty (Star u) := hu.1; have _ : Finite (Star u) := hu.2
  have hpos : 1 ≤ Nat.card (Star u) := Nat.card_pos
  rw [finsupp_sum_add_val, finsupp_sum_add_val, Finsupp.sum_single_index rfl, starSum_sum hu n]
  omega

/-- Multi-step rewrites cannot decrease total coefficient weight. -/
theorem step_sum_le {a b : (V × ℤ) →₀ ℕ} (h : Step a b) :
    a.sum (fun _ k ↦ k) ≤ b.sum (fun _ k ↦ k) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (step1_sum_le hbc)

/-- Rewriting a regular vertex `u` with at least two outgoing arrows strictly increases weight. -/
theorem step1_sum_lt_of_two_le_card {u : V} (hu : IsRegularVertex u)
    (hcard : 2 ≤ Nat.card (Star u)) (n : ℤ) (r : (V × ℤ) →₀ ℕ) :
    (Finsupp.single (u, n) 1 + r).sum (fun _ k ↦ k) < (starSum u n + r).sum (fun _ k ↦ k) := by
  rw [finsupp_sum_add_val, finsupp_sum_add_val, Finsupp.sum_single_index rfl, starSum_sum hu n]
  omega

/-- Any multi-step rewrite passing through a regular vertex `u` with `2 ≤ Nat.card (Star u)`
strictly increases total coefficient weight. -/
theorem step_sum_lt_of_two_le_card {a b : (V × ℤ) →₀ ℕ} {u : V} (hu : IsRegularVertex u)
    (hcard : 2 ≤ Nat.card (Star u)) (n : ℤ) (r : (V × ℤ) →₀ ℕ)
    (h₁ : Step a (Finsupp.single (u, n) 1 + r)) (h₂ : Step (starSum u n + r) b) :
    a.sum (fun _ k ↦ k) < b.sum (fun _ k ↦ k) :=
  (step_sum_le h₁).trans_lt ((step1_sum_lt_of_two_le_card hu hcard n r).trans_le (step_sum_le h₂))

private noncomputable def pushGenAux : ℕ → V → ℤ → ((V × ℤ) →₀ ℕ)
  | 0, v, i => Finsupp.single (v, i) 1
  | k + 1, v, i => by
    classical
    exact if IsRegularVertex v then ∑ᶠ s : Star v, pushGenAux k s.1 (i + 1)
      else Finsupp.single (v, i) 1

private lemma pushGenAux_succ_of_regular (k : ℕ) {v : V} (hv : IsRegularVertex v) (i : ℤ) :
    pushGenAux (k + 1) v i = ∑ᶠ s : Star v, pushGenAux k s.1 (i + 1) := by
  classical simp only [pushGenAux, hv, ↓reduceIte]

private lemma pushGenAux_succ_of_not_regular (k : ℕ) {v : V} (hv : ¬ IsRegularVertex v) (i : ℤ) :
    pushGenAux (k + 1) v i = Finsupp.single (v, i) 1 := by
  classical simp only [pushGenAux, hv, ↓reduceIte]

private lemma step_pushGenAux (k : ℕ) (v : V) (i : ℤ) :
    Step (Finsupp.single (v, i) 1) (pushGenAux k v i) := by
  induction k generalizing v i with
  | zero => exact Step.refl _
  | succ k ih =>
    by_cases hv : IsRegularVertex v
    · rw [pushGenAux_succ_of_regular k hv i]
      have _ : Finite (Star v) := hv.2; cases nonempty_fintype (Star v)
      have h1 : Step (Finsupp.single (v, i) 1) (starSum v i) :=
        Step1.step ⟨v, i, 0, hv, (add_zero _).symm, (add_zero _).symm⟩
      have h2 : Step (starSum v i) (∑ᶠ s : Star v, pushGenAux k s.1 (i + 1)) := by
        rw [starSum_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        exact Step.finset_sum fun s _ ↦ ih s.1 (i + 1)
      exact h1.trans h2
    · rw [pushGenAux_succ_of_not_regular k hv i]

/-- Level-bounded normal-form homomorphism `pushToLevel M : ((V × ℤ) →₀ ℕ) →+ ((V × ℤ) →₀ ℕ)`,
expanding every regular generator `(v, i)` with `i < M` down to level `M`. -/
noncomputable def pushToLevel (M : ℤ) : ((V × ℤ) →₀ ℕ) →+ ((V × ℤ) →₀ ℕ) :=
  Finsupp.liftAddHom fun p : V × ℤ ↦
    multiplesHom ((V × ℤ) →₀ ℕ) (pushGenAux (M - p.2).toNat p.1 p.2)

/-- Generators at level `i ≥ M` are fixed by `pushToLevel M`. -/
theorem pushToLevel_single_of_ge {M : ℤ} {v : V} {i : ℤ} (h : M ≤ i) :
    pushToLevel M (Finsupp.single (v, i) 1) = Finsupp.single (v, i) 1 := by
  have hzero : (M - i).toNat = 0 := by omega
  simp [pushToLevel, hzero, pushGenAux]

/-- Generators at a singular (non-regular) vertex `v` are fixed by `pushToLevel M`. -/
theorem pushToLevel_single_of_not_regular {M : ℤ} {v : V} (hv : ¬ IsRegularVertex v) (i : ℤ) :
    pushToLevel M (Finsupp.single (v, i) 1) = Finsupp.single (v, i) 1 := by
  simp only [pushToLevel, Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul]
  cases hk : (M - i).toNat with
  | zero => rfl
  | succ k => exact pushGenAux_succ_of_not_regular k hv i

/-- At any regular vertex `v` and level `i < M`, `pushToLevel M` identifies `single (v, i) 1`
with `starSum v i`. -/
theorem pushToLevel_single_of_lt {M : ℤ} {v : V} (hv : IsRegularVertex v) {i : ℤ} (hi : i < M) :
    pushToLevel M (Finsupp.single (v, i) 1) = pushToLevel M (starSum v i) := by
  have _ : Finite (Star v) := hv.2
  have hsucc : (M - i).toNat = (M - (i + 1)).toNat + 1 := by omega
  rw [starSum_def, (pushToLevel (V := V) M).map_finsum (Set.toFinite _)]
  simp only [pushToLevel, Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul, hsucc]
  exact pushGenAux_succ_of_regular _ hv i

/-- Every element `a : (V × ℤ) →₀ ℕ` rewrites in finitely many steps to `pushToLevel M a`. -/
theorem step_pushToLevel (M : ℤ) (a : (V × ℤ) →₀ ℕ) : Step a (pushToLevel M a) := by
  refine Finsupp.induction_linear a (by rw [map_zero])
    (fun x y hx hy ↦ by rw [map_add]; exact hx.add hy) fun ⟨v, i⟩ k ↦ ?_
  induction k with
  | zero => rw [Finsupp.single_zero, map_zero]
  | succ k ih =>
    rw [Finsupp.single_add, map_add]
    refine ih.add ?_
    simp only [pushToLevel, Finsupp.liftAddHom_apply_single, multiplesHom_apply, one_smul]
    exact step_pushGenAux (M - i).toNat v i

/-- `pushToLevel M` preserves quotient classes in `TalentedMonoid V`. -/
@[simp, grind =] theorem mk_pushToLevel (M : ℤ) (a : (V × ℤ) →₀ ℕ) :
    mk (pushToLevel M a) = mk a :=
  (step_pushToLevel M a).mk_eq.symm

private lemma exists_mem_support_le_of_step1 {a b : (V × ℤ) →₀ ℕ} (h : Step1 a b)
    {p : V × ℤ} (hp : p ∈ a.support) : ∃ q ∈ b.support, p.2 ≤ q.2 := by
  obtain ⟨u, n, r, hu, rfl, rfl⟩ := h
  have hpos : 0 < (Finsupp.single (u, n) 1 + r : (V × ℤ) →₀ ℕ) p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  simp only [Finsupp.add_apply] at hpos
  by_cases hr : 0 < r p
  · exact ⟨p, Finsupp.mem_support_iff.mpr (by simp only [Finsupp.add_apply]; omega), le_rfl⟩
  · have hpu : p = (u, n) := by
      by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hpos; omega
    obtain ⟨s₀⟩ := hu.1; have _ : Finite (Star u) := hu.2
    have hne : (starSum u n) (s₀.1, n + 1) ≠ 0 :=
      Finsupp.mem_support_iff.mp (mem_support_finsum_single_one (fun s : Star u ↦ (s.1, n + 1)) s₀)
    exact ⟨(s₀.1, n + 1),
      Finsupp.mem_support_iff.mpr (by simp only [Finsupp.add_apply]; omega), by rw [hpu]; omega⟩

private lemma exists_mem_support_le_of_step {a c : (V × ℤ) →₀ ℕ} (h : Step a c)
    {p : V × ℤ} (hp : p ∈ a.support) : ∃ q ∈ c.support, p.2 ≤ q.2 := by
  induction h with
  | refl => exact ⟨p, hp, le_rfl⟩
  | tail _ hbc ih =>
    obtain ⟨q₁, hq₁, hpq₁⟩ := ih
    obtain ⟨q₂, hq₂, hq₁₂⟩ := exists_mem_support_le_of_step1 hbc hq₁
    exact ⟨q₂, hq₂, hpq₁.trans hq₁₂⟩

/-- If `Step a c` and every element of `c.support` has level `≤ M`, then
`pushToLevel M a = pushToLevel M c`. -/
theorem pushToLevel_eq_of_step {M : ℤ} {a c : (V × ℤ) →₀ ℕ} (h : Step a c)
    (hc : ∀ p ∈ c.support, p.2 ≤ M) : pushToLevel M a = pushToLevel M c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hxy hyc ih =>
    have heq : pushToLevel M x = pushToLevel M y := by
      obtain ⟨u, n, r, hu, rfl, rfl⟩ := hxy
      obtain ⟨s₀⟩ := hu.1; have _ : Finite (Star u) := hu.2
      have hne : (starSum u n) (s₀.1, n + 1) ≠ 0 :=
        Finsupp.mem_support_iff.mp
          (mem_support_finsum_single_one (fun s : Star u ↦ (s.1, n + 1)) s₀)
      have hmem : (s₀.1, n + 1) ∈ (starSum u n + r).support :=
        Finsupp.mem_support_iff.mpr (by simp only [Finsupp.add_apply]; omega)
      obtain ⟨q, hqc, hnq⟩ := exists_mem_support_le_of_step hyc hmem
      have hlt : n < M := by have := hc q hqc; dsimp only at hnq; omega
      rw [map_add, map_add, pushToLevel_single_of_lt hu hlt]
    exact heq.trans ih

/-- **Universal cancellativity of talented monoids**: `TalentedMonoid V` is additively
cancellative for every quiver `V` (with zero finiteness assumptions). -/
instance instIsCancelAdd : IsCancelAdd (TalentedMonoid V) := by
  have hleft : ∀ x y z : TalentedMonoid V, x + y = x + z → y = z := by
    classical
    intro x y z hxyz
    obtain ⟨a, rfl⟩ := mk_surjective x; obtain ⟨b, rfl⟩ := mk_surjective y
    obtain ⟨c, rfl⟩ := mk_surjective z
    rw [← map_add, ← map_add, mk_eq_mk_iff_exists_step] at hxyz
    obtain ⟨w, hab, hac⟩ := hxyz
    let M : ℤ := (insert (0 : ℤ) (w.support.image Prod.snd)).max' (Finset.insert_nonempty _ _)
    have hM : ∀ p ∈ w.support, p.2 ≤ M := fun p hp ↦
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp))
    have hEq : pushToLevel M (a + b) = pushToLevel M (a + c) :=
      (pushToLevel_eq_of_step hab hM).trans (pushToLevel_eq_of_step hac hM).symm
    rw [map_add, map_add] at hEq
    rw [← mk_pushToLevel M b, finsupp_add_left_cancel hEq, mk_pushToLevel M c]
  exact
    { add_left_cancel := hleft
      add_right_cancel := fun x y z h ↦ hleft x y z (by
        change y + x = z + x at h; rwa [add_comm y x, add_comm z x] at h) }

end RewritingAndCancel
end TalentedMonoid

/-! ### 5. Cancellativity separation witnesses between `GraphMonoid` and `TalentedMonoid` -/

section CancelWitnesses

/-- **Separation witness on the 1-vertex 2-loop quiver**: on `Unit` with two self-loops indexed
by `Bool`, `GraphMonoid` satisfies `of () + of () = of ()` with `of () ≠ 0` and is not
cancellative, whereas `TalentedMonoid` is cancellative. -/
theorem exists_not_isCancelAdd_graphMonoid_and_isCancelAdd_talentedMonoid :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Nonempty V),
      Nontrivial (GraphMonoid V) ∧ ¬ IsCancelAdd (GraphMonoid V) ∧
      Nontrivial (TalentedMonoid V) ∧ IsCancelAdd (TalentedMonoid V) := by
  let q : Quiver.{0} Unit := ⟨fun _ _ ↦ Bool⟩
  refine ⟨Unit, q, ⟨()⟩, inferInstance, ?_, inferInstance, inferInstance⟩
  let eqv : @Star Unit q () ≃ Bool :=
    ⟨fun s ↦ s.2, fun b ↦ ⟨(), b⟩, fun ⟨⟨⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hreg : @IsRegularVertex Unit q () := ⟨⟨⟨(), false⟩⟩, Finite.of_equiv Bool eqv.symm⟩
  have hsum : @GraphMonoid.of Unit q () =
      @GraphMonoid.of Unit q () + @GraphMonoid.of Unit q () :=
    calc @GraphMonoid.of Unit q ()
        = ∑ᶠ s : @Star Unit q (), @GraphMonoid.of Unit q s.1 :=
          @GraphMonoid.of_eq_sum_star Unit q () hreg
      _ = ∑ᶠ b : Bool, @GraphMonoid.of Unit q (eqv.symm b).1 :=
          (finsum_comp_equiv eqv.symm).symm
      _ = ∑ b : Bool, @GraphMonoid.of Unit q (eqv.symm b).1 := finsum_eq_sum_of_fintype _
      _ = @GraphMonoid.of Unit q () + @GraphMonoid.of Unit q () := Fintype.sum_bool _
  intro hcancel
  have h : @GraphMonoid.of Unit q () + @GraphMonoid.of Unit q () =
      @GraphMonoid.of Unit q () + 0 := by rw [add_zero, ← hsum]
  exact @GraphMonoid.of_ne_zero Unit q ()
    (@add_left_cancel (@GraphMonoid Unit q) _ hcancel.toIsLeftCancelAdd _ _ _ h)

/-- **2-vertex `[Nontrivial]` separation witness**: on `CompleteTwoQuiver`, `GraphMonoid`
satisfies `of false = of false + of true` with `of true ≠ 0` and is not cancellative. -/
theorem not_isCancelAdd_graphMonoid_completeTwoQuiver :
    ¬ IsCancelAdd (GraphMonoid CompleteTwoQuiver) := by
  let u : CompleteTwoQuiver := false; let w : CompleteTwoQuiver := true
  let eqv : Star u ≃ Bool := ⟨fun s ↦ s.1, fun b ↦ ⟨b, ()⟩, fun ⟨_, ()⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hreg : IsRegularVertex u := ⟨⟨⟨u, ()⟩⟩, isRowFinite_completeTwoQuiver u⟩
  have hsum : GraphMonoid.of u = GraphMonoid.of u + GraphMonoid.of w :=
    calc GraphMonoid.of u
        = ∑ᶠ s : Star u, GraphMonoid.of s.1 := GraphMonoid.of_eq_sum_star hreg
      _ = ∑ᶠ b : Bool, GraphMonoid.of (eqv.symm b).1 := (finsum_comp_equiv eqv.symm).symm
      _ = ∑ b : Bool, GraphMonoid.of (eqv.symm b).1 := finsum_eq_sum_of_fintype _
      _ = GraphMonoid.of w + GraphMonoid.of u := Fintype.sum_bool _
      _ = GraphMonoid.of u + GraphMonoid.of w := add_comm _ _
  intro hcancel
  have h : GraphMonoid.of u + GraphMonoid.of w = GraphMonoid.of u + 0 := by rw [add_zero, ← hsum]
  exact GraphMonoid.of_ne_zero w
    (@add_left_cancel (GraphMonoid CompleteTwoQuiver) _ hcancel.toIsLeftCancelAdd _ _ _ h)

end CancelWitnesses
end Quiver
