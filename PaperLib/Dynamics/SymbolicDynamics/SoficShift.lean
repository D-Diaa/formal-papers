/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Algebraic.Surjunctivity
public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.GroupTheory.Finiteness

/-!
# Sofic Shifts, the Gromov–Weiss Theorem, and Gottschalk's Conjecture

Weiss's combinatorial proof of the Gromov–Weiss surjunctivity theorem for full shifts over sofic
groups, the canonical formulation of Gottschalk's open conjecture, and the
Curtis–Hedlund–Lyndon left-coset reduction of Gottschalk's conjecture to finitely generated
(countable) groups across arbitrary universes. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.ShiftSpace.isSurjunctive_of_isSofic`: the Gromov–Weiss theorem asserting that
  $(S^\Gamma, \Gamma)$ is surjunctive for every sofic group $\Gamma$ and finite discrete space $S$.
- `PaperLib.Dynamics.ShiftSpace.isSurjunctive_subgroup`,
  `PaperLib.Dynamics.ShiftSpace.isSurjunctive_of_forall_fg_subgroup`: subgroup monotonicity and
  finitely generated subgroup reduction for shift-space surjunctivity.
- `PaperLib.Dynamics.GottschalkConjectureFor`, `PaperLib.Dynamics.GottschalkConjecture`,
  `PaperLib.Dynamics.gottschalkConjecture_iff_shiftSpace`,
  `PaperLib.Dynamics.gottschalkConjecture_iff_forall_gottschalkConjectureFor`,
  `PaperLib.Dynamics.gottschalkConjecture_iff_fg`: canonical statement of Gottschalk's open
  conjecture and equivalent characterizations.
- `PaperLib.Dynamics.IsSurjunctive.of_gottschalkConjecture`,
  `PaperLib.Dynamics.gottschalkConjectureFor_of_isSofic`: universe-polymorphic conditional
  instantiation of `GottschalkConjecture` and unconditional validity on all sofic groups.

## References

- W. Gottschalk, *Some general dynamical notions*, in *Recent Advances in Topological Dynamics*,
  Lecture Notes in Math. **318**, Springer, 1973, 120–125, doi:10.1007/bfb0061728.
- M. Gromov, *Endomorphisms of symbolic algebraic varieties*, J. Eur. Math. Soc. **1** (1999),
  109–197, doi:10.1007/pl00011162.
- B. Weiss, *Sofic groups and dynamical systems*, Sankhyā Ser. A **62** (2000), 350–359.
- T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer, 2010,
  doi:10.1007/978-3-642-14034-1.
-/

public section

open Filter Function Set TopologicalSpace
open _root_.Dynamics
open scoped Pointwise Topology

namespace PaperLib.Dynamics

namespace ShiftSpace

open _root_.Dynamics.ShiftSpace

private lemma exists_finset_const_on_compact {Γ S B : Type*} [TopologicalSpace S]
    [TopologicalSpace B] [DiscreteTopology B] {K : Set (ShiftSpace Γ S)} (hK : IsCompact K)
    {ψ : K → B} (hψ : Continuous ψ) :
    ∃ F : Finset Γ, ∀ x₁ x₂ : K, (∀ g ∈ F, x₁.1 g = x₂.1 g) → ψ x₁ = ψ x₂ := by
  classical
  rcases isEmpty_or_nonempty K with hKe | hKne
  · exact ⟨∅, fun x₁ ↦ isEmptyElim x₁⟩
  have hpt : ∀ x : K, ∃ (Ux : Finset Γ) (ux : Γ → Set S),
      (∀ g ∈ Ux, IsOpen (ux g) ∧ x.1 g ∈ ux g) ∧
        ∀ x' : K, (∀ g ∈ Ux, x'.1 g ∈ ux g) → ψ x' = ψ x := fun x ↦ by
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp ((isOpen_discrete {ψ x}).preimage hψ)
    obtain ⟨Ux, ux, hux, hpi⟩ := isOpen_pi_iff.mp hV_open x.1
      (show x ∈ Subtype.val ⁻¹' V from hV_eq.symm ▸ mem_singleton _)
    refine ⟨Ux, ux, hux, fun x' hx' ↦ mem_singleton_iff.mp ?_⟩
    exact show x' ∈ ψ ⁻¹' {ψ x} from hV_eq ▸ (hpi (fun g hg ↦ hx' g hg) : x' ∈ Subtype.val ⁻¹' V)
  choose Ux ux hux hconst using hpt
  let O : K → Set K := fun x ↦ {x' : K | ∀ g ∈ Ux x, x'.1 g ∈ ux x g}
  have hO_open : ∀ x : K, IsOpen (O x) := fun x ↦
    (@isOpen_set_pi Γ (fun _ ↦ S) _ (Ux x : Set Γ) (ux x) (Ux x).finite_toSet
      fun g hg ↦ (hux x g hg).1).preimage continuous_subtype_val
  have hKuniv : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  obtain ⟨t, ht⟩ := hKuniv.elim_finite_subcover O hO_open fun x _ ↦
    mem_iUnion.mpr ⟨x, fun g hg ↦ (hux x g hg).2⟩
  refine ⟨t.biUnion Ux, fun x₁ x₂ heq ↦ ?_⟩
  obtain ⟨z, hzt, hx₁⟩ := mem_iUnion₂.mp (ht (mem_univ x₁))
  refine (hconst z x₁ hx₁).trans (hconst z x₂ fun g hg ↦ ?_).symm
  rw [← heq g (Finset.subset_biUnion_of_mem Ux hzt hg)]
  exact hx₁ g hg

private lemma exists_localRule_of_continuous_isEquivariant {Γ S : Type*} [Group Γ] [Nonempty S]
    [Finite S] [TopologicalSpace S] [DiscreteTopology S] {τ : ShiftSpace Γ S → ShiftSpace Γ S}
    (hcont : Continuous τ) (hequiv : IsEquivariant Γ τ) :
    ∃ (W : Finset Γ) (Φ : (W → S) → S),
      ∀ (x : ShiftSpace Γ S) (g : Γ), τ x g = Φ (fun w ↦ x (g * w.1)) := by
  classical
  obtain ⟨W, hW⟩ := exists_finset_const_on_compact (K := Set.univ) isCompact_univ
    (ψ := fun x : (Set.univ : Set (ShiftSpace Γ S)) ↦ τ x.1 1)
    ((continuous_eval 1).comp (hcont.comp continuous_subtype_val))
  let s₀ : S := Classical.arbitrary S
  let extendBlock : (W → S) → ShiftSpace Γ S :=
    fun p ↦ ofFun fun g ↦ if hg : g ∈ W then p ⟨g, hg⟩ else s₀
  refine ⟨W, fun p ↦ τ (extendBlock p) 1, fun x g ↦ ?_⟩
  have hsh : τ (g⁻¹ • x) 1 = τ x g := by
    have h := congrArg (fun z : ShiftSpace Γ S ↦ z 1) (hequiv g⁻¹ x)
    simpa [ShiftSpace.smul_apply] using h
  rw [← hsh]
  exact hW ⟨g⁻¹ • x, trivial⟩ ⟨extendBlock fun w ↦ x (g * w.1), trivial⟩ fun w hw ↦ by
    simp [extendBlock, ShiftSpace.smul_apply, hw]

private lemma exists_pairwiseDisjoint_maximal {α β : Type*}
    (V₀ : Finset α) (P : α → Finset β) (hPne : ∀ u ∈ V₀, (P u).Nonempty) :
    ∃ I ⊆ V₀, (I : Set α).PairwiseDisjoint P ∧
      ∀ u ∈ V₀, ∃ v ∈ I, ¬ Disjoint (P u) (P v) := by
  classical
  induction V₀ using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h ↦ absurd h (by simp)⟩
  | insert x₀ s hx₀ ih =>
    obtain ⟨I, hIs, hdisj, hmax⟩ := ih fun u hu ↦ hPne u (Finset.mem_insert_of_mem hu)
    by_cases hex : ∃ v ∈ I, ¬ Disjoint (P x₀) (P v)
    · refine ⟨I, Finset.Subset.trans hIs (Finset.subset_insert x₀ s), hdisj, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with hux₀ | hus
      · rw [hux₀]; exact hex
      · exact hmax u hus
    · have hdisj_x₀ : ∀ v ∈ I, Disjoint (P x₀) (P v) := fun v hv ↦
        Classical.not_not.mp fun hnd ↦ hex ⟨v, hv, hnd⟩
      refine ⟨insert x₀ I, Finset.insert_subset_insert x₀ hIs, ?_, fun u hu ↦ ?_⟩
      · rw [Finset.coe_insert]
        exact hdisj.insert fun v hv _ ↦ hdisj_x₀ v hv
      · rcases Finset.mem_insert.mp hu with hux₀ | hus
        · rw [hux₀]
          obtain ⟨b, hb⟩ := hPne x₀ (Finset.mem_insert_self x₀ s)
          exact ⟨x₀, Finset.mem_insert_self x₀ I, Finset.not_disjoint_iff.mpr ⟨b, hb, hb⟩⟩
        · obtain ⟨v, hvI, hnd⟩ := hmax u hus
          exact ⟨v, Finset.mem_insert_of_mem hvI, hnd⟩

private lemma card_avoiding_blocks {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S]
    [DecidableEq S] {I : Finset α} {P : α → Finset α} (hdisj : (I : Set α).PairwiseDisjoint P)
    {m : ℕ} (hcard : ∀ i ∈ I, (P i).card = m) (forb : ∀ i ∈ I, P i → S) :
    (Finset.univ.filter fun c : α → S ↦
      ∀ (i : α) (hi : i ∈ I), (fun u : P i ↦ c u.1) ≠ forb i hi).card =
        (Fintype.card S ^ m - 1) ^ I.card * Fintype.card S ^ (Fintype.card α - m * I.card) := by
  let U : Finset α := I.biUnion P
  have hU_card : U.card = m * I.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hcard, mul_comm]
  let eSplit : (α → S) ≃ (U → S) × ({x : α // x ∉ U} → S) :=
    { toFun := fun c ↦ (fun u ↦ c u.1, fun u ↦ c u.1)
      invFun := fun p x ↦ if hx : x ∈ U then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun c ↦ funext fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (funext fun ⟨x, hx⟩ ↦ by simp [hx]) (funext fun ⟨x, hx⟩ ↦ by simp [hx]) }
  have hsub : ∀ {i : α} (hi : i ∈ I), P i ⊆ U := fun hi ↦ Finset.subset_biUnion_of_mem P hi
  have hfilter_eq : (Finset.univ.filter fun c : α → S ↦
      ∀ (i : α) (hi : i ∈ I), (fun u : P i ↦ c u.1) ≠ forb i hi).card =
      (Finset.univ.filter fun cU : U → S ↦
        ∀ (i : α) (hi : i ∈ I), (fun u : P i ↦ cU ⟨u.1, hsub hi u.2⟩) ≠ forb i hi).card *
        Fintype.card ({x : α // x ∉ U} → S) := by
    let S₁ : Finset (U → S) := Finset.univ.filter fun cU : U → S ↦
      ∀ (i : α) (hi : i ∈ I), (fun u : P i ↦ cU ⟨u.1, hsub hi u.2⟩) ≠ forb i hi
    let S₂ : Finset ({x : α // x ∉ U} → S) := Finset.univ
    rw [← Finset.card_univ (α := {x : α // x ∉ U} → S)]
    change _ = S₁.card * S₂.card
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ ↦ eSplit c)
      (fun c hc ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hi ↦ (Finset.mem_filter.mp hc).2 i hi⟩, Finset.mem_univ _⟩)
      (fun c₁ _ c₂ _ h ↦ eSplit.injective h)
      (fun p hp ↦ ⟨eSplit.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
        have hp₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 i hi
        convert hp₁ using 1; ext u; simp [eSplit, hsub hi u.2]⟩, eSplit.apply_symm_apply p⟩)
  rw [hfilter_eq]
  have hcard_compl :
      Fintype.card ({x : α // x ∉ U} → S) = Fintype.card S ^ (Fintype.card α - m * I.card) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, hU_card]
  rw [hcard_compl]
  congr 1
  have hbij_U : ∃ eU : (U → S) ≃ (∀ i : I, P i.1 → S),
      ∀ (cU : U → S) (i : I) (u : P i.1), eU cU i u = cU ⟨u.1, hsub i.2 u.2⟩ := by
    have huniq : ∀ (u : U) (i₁ i₂ : α), i₁ ∈ I → i₂ ∈ I → u.1 ∈ P i₁ → u.1 ∈ P i₂ → i₁ = i₂ :=
      fun _ i₁ i₂ hi₁ hi₂ hu₁ hu₂ ↦ by_contra fun hne ↦
        Finset.disjoint_left.mp (@hdisj i₁ hi₁ i₂ hi₂ hne) hu₁ hu₂
    have hdep : ∀ (f : ∀ i : I, P i.1 → S) {i₁ i₂ : α} (h₁ : i₁ ∈ I) (h₂ : i₂ ∈ I)
        {x : α} (hx₁ : x ∈ P i₁) (hx₂ : x ∈ P i₂), i₁ = i₂ →
        f ⟨i₁, h₁⟩ ⟨x, hx₁⟩ = f ⟨i₂, h₂⟩ ⟨x, hx₂⟩ := by
      rintro f i₁ _ h₁ h₂ x hx₁ hx₂ rfl; rfl
    refine ⟨{
      toFun := fun cU i u ↦ cU ⟨u.1, hsub i.2 u.2⟩
      invFun := fun f u ↦
        let i₀ := (Finset.mem_biUnion.mp u.2).choose
        have hi₀ := (Finset.mem_biUnion.mp u.2).choose_spec
        f ⟨i₀, hi₀.1⟩ ⟨u.1, hi₀.2⟩
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ funext fun ⟨x, hx⟩ ↦ by
        dsimp only
        have hi₀ := (Finset.mem_biUnion.mp (hsub hi hx)).choose_spec
        exact hdep f hi₀.1 hi hi₀.2 hx (huniq ⟨x, hsub hi hx⟩ _ i hi₀.1 hi hi₀.2 hx) },
      fun _ _ _ ↦ rfl⟩
  obtain ⟨eU, heU⟩ := hbij_U
  let T : ∀ i : I, Finset (P i.1 → S) := fun i ↦ Finset.univ.filter fun w ↦ w ≠ forb i.1 i.2
  have hT_card : ∀ i : I, (T i).card = Fintype.card S ^ m - 1 := fun i ↦ by
    have h1 : (T i).card + 1 = Fintype.card (P i.1 → S) := by
      have hmem : forb i.1 i.2 ∈ (Finset.univ : Finset (P i.1 → S)) := Finset.mem_univ _
      simpa [T, Finset.filter_ne'] using Finset.card_erase_add_one hmem
    rw [Fintype.card_fun, Fintype.card_coe, hcard i.1 i.2] at h1
    omega
  have hcard_eq_pi : (Finset.univ.filter fun cU : U → S ↦
      ∀ (i : α) (hi : i ∈ I), (fun u : P i ↦ cU ⟨u.1, hsub hi u.2⟩) ≠ forb i hi).card =
      (Fintype.piFinset T).card := by
    refine Finset.card_bij (fun cU _ ↦ eU cU)
      (fun cU hcU ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          have heq_fn : eU cU i = fun u : P i.1 ↦ cU ⟨u.1, hsub i.2 u.2⟩ := funext (heU cU i)
          rw [heq_fn]
          exact (Finset.mem_filter.mp hcU).2 i.1 i.2⟩)
      (fun _ _ _ _ h ↦ eU.injective h)
      (fun f hf ↦ ⟨eU.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
        have hfi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf ⟨i, hi⟩)).2
        convert hfi using 1; ext u; rw [← heU (eU.symm f) ⟨i, hi⟩ u, eU.apply_symm_apply]⟩,
        eU.apply_symm_apply f⟩)
  rw [hcard_eq_pi, Fintype.card_piFinset]
  simp_rw [hT_card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **Gromov–Weiss Surjunctivity Theorem** (Gromov 1999; Weiss 2000): for every sofic group
$\Gamma$ and every finite discrete space $S$, the full shift `ShiftSpace Γ S` is surjunctive. -/
theorem isSurjunctive_of_isSofic {Γ S : Type*} [Group Γ] [Group.IsSofic Γ] [TopologicalSpace S]
    [DiscreteTopology S] [Finite S] :
    IsSurjunctive Γ (ShiftSpace Γ S) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  by_cases hcardS : Fintype.card S ≤ 1
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcardS
    have : Subsingleton (ShiftSpace Γ S) := ⟨fun x y ↦ ext fun γ ↦ Subsingleton.elim _ _⟩
    exact IsSurjunctive.of_finite Γ (ShiftSpace Γ S)
  have hq2 : 2 ≤ Fintype.card S := by omega
  set q : ℕ := Fintype.card S
  intro τ hcont hequiv hinj
  by_contra hnsurj
  have hne_compl : (Set.range τ)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]; exact fun hr ↦ hnsurj (Set.range_eq_univ.mp hr)
  obtain ⟨y₀, hy₀_not⟩ := hne_compl
  have hcl_range : IsClosed (Set.range τ) := (isCompact_range hcont).isClosed
  obtain ⟨E₀, uE, huE, hE₀_disj⟩ := isOpen_pi_iff.mp hcl_range.isOpen_compl y₀ hy₀_not
  let E : Finset Γ := insert 1 E₀
  have h1E : (1 : Γ) ∈ E := Finset.mem_insert_self 1 E₀
  have hE_ne : E.Nonempty := ⟨1, h1E⟩
  set m : ℕ := E.card
  have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hE_ne
  have hy₀_forb : ∀ x : ShiftSpace Γ S, ∃ e ∈ E, τ x e ≠ y₀ e := fun x ↦ by
    by_contra hall; push Not at hall
    have hx_compl : τ x ∈ (Set.range τ)ᶜ :=
      hE₀_disj fun e he ↦ by rw [hall e (Finset.mem_insert_of_mem he)]; exact (huE e he).2
    exact hx_compl ⟨x, rfl⟩
  obtain ⟨F₀, hF₀⟩ := exists_finset_const_on_compact (K := Set.univ) isCompact_univ
    (ψ := fun x : (Set.univ : Set (ShiftSpace Γ S)) ↦ τ x.1 1)
    ((continuous_eval 1).comp (hcont.comp continuous_subtype_val))
  have emb : Topology.IsClosedEmbedding τ := hcont.isClosedEmbedding hinj
  let ψinv : Set.range τ → ShiftSpace Γ S := emb.isEmbedding.toHomeomorph.symm
  have hψinv_cont : Continuous ψinv := emb.isEmbedding.toHomeomorph.symm.continuous
  have hψinv_apply : ∀ x : ShiftSpace Γ S, ψinv ⟨τ x, ⟨x, rfl⟩⟩ = x :=
    fun x ↦ emb.isEmbedding.toHomeomorph.symm_apply_apply x
  obtain ⟨K₀, hK₀⟩ := exists_finset_const_on_compact (isCompact_range hcont)
    ((continuous_eval 1).comp hψinv_cont)
  let W : Finset Γ := E ∪ F₀ ∪ K₀
  have hEW : E ⊆ W := Finset.subset_union_left.trans Finset.subset_union_left
  have hF₀W : F₀ ⊆ W := Finset.subset_union_right.trans Finset.subset_union_left
  have hK₀W : K₀ ⊆ W := Finset.subset_union_right
  have hτ_one_congr : ∀ x₁ x₂ : ShiftSpace Γ S, (∀ w ∈ W, x₁ w = x₂ w) → τ x₁ 1 = τ x₂ 1 :=
    fun x₁ x₂ hw ↦ hF₀ ⟨x₁, trivial⟩ ⟨x₂, trivial⟩ fun g hg ↦ hw g (hF₀W hg)
  have hτ_inv_one : ∀ x₁ x₂ : ShiftSpace Γ S, (∀ w ∈ W, τ x₁ w = τ x₂ w) → x₁ 1 = x₂ 1 :=
    fun x₁ x₂ hw ↦ by
      have h := hK₀ ⟨τ x₁, ⟨x₁, rfl⟩⟩ ⟨τ x₂, ⟨x₂, rfl⟩⟩ fun g hg ↦ hw g (hK₀W hg)
      simpa [hψinv_apply] using h
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let s₀ : S := Classical.arbitrary S
  let extendBlock : (W → S) → ShiftSpace Γ S :=
    fun p ↦ ofFun fun g ↦ if hg : g ∈ W then p ⟨g, hg⟩ else s₀
  let Φ : (W → S) → S := fun p ↦ τ (extendBlock p) 1
  have hτ_eq_Φ : ∀ (x : ShiftSpace Γ S) (g : Γ),
      τ x g = Φ (fun w : W ↦ x (g * w.1)) := fun x g ↦ by
    have hsh : τ (g⁻¹ • x) 1 = τ x g := by
      have h := congrArg (fun z : ShiftSpace Γ S ↦ z 1) (hequiv g⁻¹ x)
      simpa [ShiftSpace.smul_apply] using h
    rw [← hsh]
    exact hτ_one_congr (g⁻¹ • x) (extendBlock fun w : W ↦ x (g * w.1)) fun w hw ↦ by
      simp [extendBlock, ShiftSpace.smul_apply, hw]
  let Winv : Finset Γ := W.image Inv.inv
  let Q : Finset Γ := insert 1 (W ∪ Winv ∪ (Winv * W) ∪ (W * Winv) ∪ (Winv * Winv))
  have h1Q : (1 : Γ) ∈ Q := Finset.mem_insert_self _ _
  have hWinvQ : Winv ⊆ Q := fun g hg ↦ Finset.mem_insert_of_mem <|
    Finset.subset_union_left (Finset.subset_union_left
      (Finset.subset_union_left (Finset.subset_union_right hg)))
  have hWWinvQ : W * Winv ⊆ Q := fun g hg ↦ Finset.mem_insert_of_mem <|
    Finset.subset_union_left (Finset.subset_union_right hg)
  have hQ_pos : 1 ≤ Q.card := Finset.one_le_card.mpr ⟨1, h1Q⟩
  set K : ℕ := q ^ m
  have hK2 : 2 ≤ K := le_trans hq2 (Nat.le_self_pow (by omega : m ≠ 0) q)
  set L : ℕ := K * q
  have hL_pos : 1 ≤ L := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < q)
  have hpow_strict : q * (K - 1) ^ L < K ^ L := by
    have hK1_pos : (0 : ℝ) < (K - 1 : ℕ) := by exact_mod_cast (by omega : 0 < K - 1)
    have hbern : (q : ℝ) < (1 + 1 / ((K - 1 : ℕ) : ℝ)) ^ L := by
      have h1 : 1 + (L : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) ≤ (1 + 1 / ((K - 1 : ℕ) : ℝ)) ^ L :=
        one_add_mul_le_pow (by linarith [one_div_nonneg.mpr hK1_pos.le] :
          (-2 : ℝ) ≤ 1 / ((K - 1 : ℕ) : ℝ)) L
      have h2 : (q : ℝ) < 1 + (L : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) := by
        have hKL : (L : ℝ) = (K : ℝ) * (q : ℝ) := by exact_mod_cast rfl
        have hKgt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : K - 1 < K)
        have hdiv : (1 : ℝ) < (K : ℝ) / ((K - 1 : ℕ) : ℝ) := (one_lt_div hK1_pos).mpr hKgt
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hmul_q : (q : ℝ) < ((K : ℝ) / ((K - 1 : ℕ) : ℝ)) * (q : ℝ) := by
          simpa using mul_lt_mul_of_pos_right hdiv hq_pos
        have hrew : (L : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) =
            ((K : ℝ) / ((K - 1 : ℕ) : ℝ)) * (q : ℝ) := by
          rw [hKL]; ring
        linarith
      exact h2.trans_le h1
    have hident : 1 + 1 / ((K - 1 : ℕ) : ℝ) = (K : ℝ) / ((K - 1 : ℕ) : ℝ) := by
      rw [one_add_div hK1_pos.ne']
      congr 1
      exact_mod_cast (by omega : (K - 1) + 1 = K)
    rw [hident, div_pow] at hbern
    have hmul := mul_lt_mul_of_pos_right hbern (pow_pos hK1_pos L)
    rw [div_mul_cancel₀ _ (pow_ne_zero L hK1_pos.ne')] at hmul
    exact_mod_cast hmul
  let denom : ℕ := 4 * Q.card ^ 2 * m ^ 2 * L
  have hdenom_pos : 0 < denom := by positivity
  have hε_pos : (0 : ℝ) < 1 / (denom : ℝ) := by positivity
  obtain ⟨n, σ, hn_pos, hσ1, hσ_mul_tr, hσ_free⟩ :=
    (Group.isSofic_iff Γ).mp ‹Group.IsSofic Γ› Q hε_pos
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hσ_mul : ∀ g₁ ∈ Q, ∀ g₂ ∈ Q,
      ((Finset.univ.filter fun v : Fin n ↦ (σ g₁ * σ g₂) v ≠ σ (g₁ * g₂) v).card : ℝ) <
        (n : ℝ) / (denom : ℝ) := fun g₁ hg₁ g₂ hg₂ ↦ by
    have hlt := hσ_mul_tr g₁ hg₁ g₂ hg₂
    rw [Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist,
      Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin] at hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    exact ((div_lt_iff₀ hnR).mp hlt).trans_eq (by ring)
  have hσ_fix : ∀ g ∈ Q, g ≠ 1 →
      ((Finset.univ.filter fun v : Fin n ↦ σ g v = v).card : ℝ) <
        (n : ℝ) / (denom : ℝ) := fun g hg hne ↦ by
    have hlt := hσ_free g hg hne
    rw [Equiv.Perm.permTrace_eq_card_fixed_div, Fintype.card_fin] at hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    exact ((div_lt_iff₀ hnR).mp hlt).trans_eq (by ring)
  let Bmul : Finset (Fin n) := (Q ×ˢ Q).biUnion fun p ↦
    Finset.univ.filter fun v : Fin n ↦ (σ p.1 * σ p.2) v ≠ σ (p.1 * p.2) v
  let Bfix : Finset (Fin n) := (Q.erase 1).biUnion fun g ↦
    Finset.univ.filter fun v : Fin n ↦ σ g v = v
  let B : Finset (Fin n) := Bmul ∪ Bfix
  let V₀ : Finset (Fin n) := Finset.univ \ B
  have hV₀_mul : ∀ v ∈ V₀, ∀ g₁ ∈ Q, ∀ g₂ ∈ Q, σ g₁ (σ g₂ v) = σ (g₁ * g₂) v := by
    intro v hv g₁ hg₁ g₂ hg₂
    have hvnot : v ∉ Bmul := fun hm ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left Bfix hm)
    by_contra hne
    exact hvnot (Finset.mem_biUnion.mpr ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩⟩)
  have hV₀_free : ∀ v ∈ V₀, ∀ g ∈ Q, g ≠ 1 → σ g v ≠ v := by
    intro v hv g hg hne heq
    have hvnot : v ∉ Bfix := fun hm ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right Bmul hm)
    exact hvnot (Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩⟩)
  have hB_card_lt : (B.card : ℝ) < (2 * Q.card ^ 2 : ℝ) * ((n : ℝ) / (denom : ℝ)) := by
    have hBm : (Bmul.card : ℝ) ≤ (Q.card ^ 2 : ℝ) * ((n : ℝ) / (denom : ℝ)) := by
      have h1 : (Bmul.card : ℝ) ≤ ∑ p ∈ Q ×ˢ Q,
          ((Finset.univ.filter fun v : Fin n ↦ (σ p.1 * σ p.2) v ≠ σ (p.1 * p.2) v).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ p ∈ Q ×ˢ Q,
          ((Finset.univ.filter fun v : Fin n ↦ (σ p.1 * σ p.2) v ≠ σ (p.1 * p.2) v).card : ℝ) ≤
          ∑ _p ∈ Q ×ˢ Q, ((n : ℝ) / (denom : ℝ)) :=
        Finset.sum_le_sum fun p hp ↦
          (hσ_mul p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2).le
      refine (h1.trans h2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    have hBf : (Bfix.card : ℝ) < (Q.card ^ 2 : ℝ) * ((n : ℝ) / (denom : ℝ)) := by
      rcases (Q.erase 1).eq_empty_or_nonempty with hem | hneQ
      · have hBf0 : Bfix = ∅ := by simp [Bfix, hem]
        rw [hBf0, Finset.card_empty, Nat.cast_zero]
        have : 0 < Q.card := hQ_pos
        have : 0 < n := hn_pos
        positivity
      · have h1 : (Bfix.card : ℝ) ≤ ∑ g ∈ Q.erase 1,
            ((Finset.univ.filter fun v : Fin n ↦ σ g v = v).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ g ∈ Q.erase 1, ((Finset.univ.filter fun v : Fin n ↦ σ g v = v).card : ℝ) <
            ∑ _g ∈ Q.erase 1, ((n : ℝ) / (denom : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hneQ fun g hg ↦
            hσ_fix g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)
        refine (h1.trans_lt h2).trans_le ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hle : ((Q.erase 1).card : ℝ) ≤ (Q.card ^ 2 : ℝ) := by
          have : (Q.erase 1).card ≤ Q.card := Finset.card_erase_le
          have : Q.card ≤ Q.card ^ 2 := Nat.le_self_pow (by decide) Q.card
          exact_mod_cast le_trans ‹_› ‹_›
        have hnn : (0 : ℝ) ≤ (n : ℝ) / (denom : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hle hnn
    have hBu : (B.card : ℝ) ≤ (Bmul.card : ℝ) + (Bfix.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bmul Bfix
    linarith
  have hB_half : 2 * B.card < n := by
    have hR : (2 : ℝ) * (B.card : ℝ) < (n : ℝ) := by
      have hle : (4 * Q.card ^ 2 : ℝ) ≤ (denom : ℝ) := by
        have : 1 ≤ m ^ 2 * L := Nat.mul_pos (Nat.pow_pos hm_pos) hL_pos
        dsimp only [denom]; push_cast
        nlinarith [show (1 : ℝ) ≤ (m : ℝ) ^ 2 * (L : ℝ) by exact_mod_cast this]
      have hdiv_le : (2 * Q.card ^ 2 : ℝ) * ((n : ℝ) / (denom : ℝ)) ≤ (n : ℝ) / 2 := by
        have hd_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hdenom_pos
        rw [mul_div_assoc', div_le_div_iff₀ hd_pos two_pos]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      linarith
    exact_mod_cast hR
  have hV₀_add_B : V₀.card + B.card = n := by
    have hsub : B ⊆ Finset.univ := Finset.subset_univ B
    simpa [V₀] using Finset.card_sdiff_add_card_eq_card hsub
  have hV₀_pos : 1 ≤ V₀.card := by omega
  let T : (Fin n → S) → (Fin n → S) := fun c u ↦ Φ fun w ↦ c (σ w.1⁻¹ u)
  have hT_pullback : ∀ (c : Fin n → S) (v : Fin n), v ∈ V₀ →
      ∀ w ∈ W, τ (ofFun fun g ↦ c (σ g⁻¹ v)) w = T c (σ w⁻¹ v) := by
    intro c v hv w hw
    rw [hτ_eq_Φ]
    dsimp only [T]
    have harg : (fun w' : W ↦ (ofFun fun g ↦ c (σ g⁻¹ v)) (w * w'.1)) =
        (fun w' : W ↦ c (σ w'.1⁻¹ (σ w⁻¹ v))) := funext fun w' ↦ by
      have hw_inv : w⁻¹ ∈ Q := hWinvQ (Finset.mem_image_of_mem _ hw)
      have hw'_inv : w'.1⁻¹ ∈ Q := hWinvQ (Finset.mem_image_of_mem _ w'.2)
      have hmul_eq : σ w'.1⁻¹ (σ w⁻¹ v) = σ (w'.1⁻¹ * w⁻¹) v :=
        hV₀_mul v hv w'.1⁻¹ hw'_inv w⁻¹ hw_inv
      simp [ShiftSpace.ofFun_apply, mul_inv_rev, hmul_eq]
    rw [harg]
  have hT_fiber_inj : Function.Injective (fun c : Fin n → S ↦ (T c, fun b : B ↦ c b.1)) := by
    intro c₁ c₂ heq
    have hTeq : T c₁ = T c₂ := congrArg Prod.fst heq
    have hBeq : (fun b : B ↦ c₁ b.1) = (fun b : B ↦ c₂ b.1) := congrArg Prod.snd heq
    funext u
    by_cases huB : u ∈ B
    · exact congrFun hBeq ⟨u, huB⟩
    · have huV₀ : u ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩
      let x₁ : ShiftSpace Γ S := ofFun fun g ↦ c₁ (σ g⁻¹ u)
      let x₂ : ShiftSpace Γ S := ofFun fun g ↦ c₂ (σ g⁻¹ u)
      have hx1 : x₁ 1 = x₂ 1 := hτ_inv_one x₁ x₂ fun w hw ↦ by
        rw [hT_pullback c₁ u huV₀ w hw, hT_pullback c₂ u huV₀ w hw, hTeq]
      simpa [x₁, x₂, hσ1] using hx1
  have hrange_lower : q ^ n ≤ (Finset.univ.image T).card * q ^ B.card := by
    have hcard_dom : Fintype.card (Fin n → S) = q ^ n := by simp [q]
    have hcard_B : Fintype.card (B → S) = q ^ B.card := by simp [q]
    have hinj_mem : ∀ c : Fin n → S,
        (T c, fun b : B ↦ c b.1) ∈ (Finset.univ.image T) ×ˢ (Finset.univ : Finset (B → S)) :=
      fun c ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem T (Finset.mem_univ c),
        Finset.mem_univ _⟩
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n → S)))
      (fun c : Fin n → S ↦ (T c, fun b : B ↦ c b.1))
      (fun c _ ↦ hinj_mem c) (fun _ _ _ _ h ↦ hT_fiber_inj h)
    simpa [Finset.card_product, hcard_dom, hcard_B] using hle
  let P : Fin n → Finset (Fin n) := fun v ↦ E.image fun e ↦ σ e⁻¹ v
  have hP_inj : ∀ v ∈ V₀, Set.InjOn (fun e : Γ ↦ σ e⁻¹ v) (E : Set Γ) := by
    intro v hv e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    by_contra hne
    have he₁W : e₁ ∈ W := hEW he₁
    have he₂W : e₂ ∈ W := hEW he₂
    have he₂inv : e₂⁻¹ ∈ Winv := Finset.mem_image_of_mem _ he₂W
    have hprodQ : e₁ * e₂⁻¹ ∈ Q := hWWinvQ (Finset.mul_mem_mul he₁W he₂inv)
    have hprod_ne : e₁ * e₂⁻¹ ≠ 1 := fun h1 ↦ hne (eq_of_mul_inv_eq_one h1)
    have he₁Q : e₁ ∈ Q := Finset.mem_insert_of_mem <|
      Finset.subset_union_left (Finset.subset_union_left
        (Finset.subset_union_left (Finset.subset_union_left he₁W)))
    have he₁invQ : e₁⁻¹ ∈ Q := hWinvQ (Finset.mem_image_of_mem _ he₁W)
    have he₂invQ : e₂⁻¹ ∈ Q := hWinvQ he₂inv
    have h1 : σ e₁ (σ e₁⁻¹ v) = v := by
      rw [hV₀_mul v hv e₁ he₁Q e₁⁻¹ he₁invQ, mul_inv_cancel, hσ1]; rfl
    have h2 : σ e₁ (σ e₂⁻¹ v) = σ (e₁ * e₂⁻¹) v := hV₀_mul v hv e₁ he₁Q e₂⁻¹ he₂invQ
    rw [← heq, h1] at h2
    exact hV₀_free v hv (e₁ * e₂⁻¹) hprodQ hprod_ne h2.symm
  have hP_card : ∀ v ∈ V₀, (P v).card = m :=
    fun v hv ↦ Finset.card_image_of_injOn (hP_inj v hv)
  have hP_ne : ∀ v ∈ V₀, (P v).Nonempty :=
    fun v hv ↦ Finset.card_pos.mp (by rw [hP_card v hv]; exact hm_pos)
  obtain ⟨I, hIV₀, hI_disj, hI_max⟩ := exists_pairwiseDisjoint_maximal V₀ P hP_ne
  have hI_card_pos : 1 ≤ I.card := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hV₀_pos
    obtain ⟨v, hvI, _⟩ := hI_max u₀ hu₀
    exact Finset.one_le_card.mpr ⟨v, hvI⟩
  have hV₀_le_I : V₀.card ≤ m ^ 2 * I.card := by
    let hitMap : I × E × E → Fin n := fun p ↦ (σ p.2.1⁻¹).symm (σ p.2.2⁻¹ p.1.1)
    have hsub_img : V₀ ⊆ Finset.univ.image hitMap := fun u hu ↦ by
      obtain ⟨v, hvI, hnd⟩ := hI_max u hu
      obtain ⟨z, hzPu, hzPv⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hzPu
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hzPv
      refine Finset.mem_image.mpr ⟨(⟨v, hvI⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩), Finset.mem_univ _, ?_⟩
      dsimp only [hitMap]
      rw [heq, Equiv.symm_apply_apply]
    have hcard_prod : (Finset.univ : Finset (I × E × E)).card = m ^ 2 * I.card := by
      simp [m]; ring
    exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans_eq hcard_prod)
  let forb : ∀ i ∈ I, P i → S := fun i _ u ↦
    y₀ (Finset.mem_image.mp u.2).choose
  have hT_avoids : ∀ (c : Fin n → S) (i : Fin n) (hi : i ∈ I),
      (fun u : P i ↦ T c u.1) ≠ forb i hi := by
    intro c i hi heq_f
    have hiV₀ : i ∈ V₀ := hIV₀ hi
    let x : ShiftSpace Γ S := ofFun fun g ↦ c (σ g⁻¹ i)
    obtain ⟨e, heE, hne_y₀⟩ := hy₀_forb x
    have hu_mem : σ e⁻¹ i ∈ P i := Finset.mem_image_of_mem _ heE
    have hval := congrFun heq_f ⟨σ e⁻¹ i, hu_mem⟩
    dsimp only [forb] at hval
    have he_choose : (Finset.mem_image.mp hu_mem).choose = e :=
      hP_inj i hiV₀ (Finset.mem_image.mp hu_mem).choose_spec.1 heE
        (Finset.mem_image.mp hu_mem).choose_spec.2
    rw [he_choose, ← hT_pullback c i hiV₀ e (hEW heE)] at hval
    exact hne_y₀ hval
  have hrange_upper : (Finset.univ.image T).card ≤ (K - 1) ^ I.card * q ^ (n - m * I.card) := by
    have hsub_av : Finset.univ.image T ⊆
        Finset.univ.filter fun d : Fin n → S ↦
          ∀ (i : Fin n) (hi : i ∈ I), (fun u : P i ↦ d u.1) ≠ forb i hi := by
      intro d hd
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_avoids c⟩
    exact (Finset.card_le_card hsub_av).trans_eq <| by
      simpa [Fintype.card_fin, q, K] using
        card_avoiding_blocks (S := S) hI_disj (fun i hi ↦ hP_card i (hIV₀ hi)) forb
  have hmI_le_n : m * I.card ≤ n := by
    have hdisj_card : m * I.card = (I.biUnion P).card := by
      rw [Finset.card_biUnion hI_disj, Finset.sum_const_nat (fun i hi ↦ hP_card i (hIV₀ hi)),
        mul_comm]
    exact hdisj_card ▸ (Finset.card_le_univ (I.biUnion P)).trans_eq (Fintype.card_fin n)
  by_cases hB0 : B.card = 0
  · rw [hB0, pow_zero, mul_one] at hrange_lower
    have hcomb : K ^ I.card * q ^ (n - m * I.card) ≤ (K - 1) ^ I.card * q ^ (n - m * I.card) := by
      calc K ^ I.card * q ^ (n - m * I.card)
          = q ^ (m * I.card) * q ^ (n - m * I.card) := by rw [← pow_mul]
        _ = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hmI_le_n]
        _ ≤ (Finset.univ.image T).card := hrange_lower
        _ ≤ (K - 1) ^ I.card * q ^ (n - m * I.card) := hrange_upper
    have hpow_lt : (K - 1) ^ I.card < K ^ I.card :=
      Nat.pow_lt_pow_left (by omega : K - 1 < K) (by omega : I.card ≠ 0)
    have hqpow_pos : 0 < q ^ (n - m * I.card) := Nat.pow_pos (by omega : 0 < q)
    exact absurd hcomb (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hpow_lt hqpow_pos))
  · have hLB_le_I : L * B.card ≤ I.card := by
      have hB_lt_R : (B.card : ℝ) * (2 * (m : ℝ) ^ 2 * (L : ℝ)) < (n : ℝ) := by
        have hd_eq : (denom : ℝ) = (2 * (Q.card : ℝ) ^ 2) * (2 * (m : ℝ) ^ 2 * (L : ℝ)) := by
          dsimp only [denom]; push_cast; ring
        have hpos_f : (0 : ℝ) < 2 * (m : ℝ) ^ 2 * (L : ℝ) := by positivity
        have hpos_Q : (0 : ℝ) < 2 * (Q.card : ℝ) ^ 2 := by positivity
        have h1 := mul_lt_mul_of_pos_right hB_card_lt hpos_f
        rw [hd_eq] at h1
        have hcancel : (2 * (Q.card : ℝ) ^ 2) *
            ((n : ℝ) / ((2 * (Q.card : ℝ) ^ 2) * (2 * (m : ℝ) ^ 2 * (L : ℝ)))) *
            (2 * (m : ℝ) ^ 2 * (L : ℝ)) = (n : ℝ) := by
          field_simp [hpos_Q.ne', hpos_f.ne']
        linarith
      have hB_nat : B.card * (2 * m ^ 2 * L) < n := by exact_mod_cast hB_lt_R
      have hn_le_2V₀ : n < 2 * V₀.card := by omega
      have h1 : 2 * m ^ 2 * (L * B.card) < 2 * (m ^ 2 * I.card) := by
        calc 2 * m ^ 2 * (L * B.card) = B.card * (2 * m ^ 2 * L) := by ring
          _ < n := hB_nat
          _ < 2 * V₀.card := hn_le_2V₀
          _ ≤ 2 * (m ^ 2 * I.card) := Nat.mul_le_mul_left 2 hV₀_le_I
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left
        (by linarith : 2 * m ^ 2 * (L * B.card) < 2 * m ^ 2 * I.card))
    have hstrict_B : q ^ B.card * (K - 1) ^ I.card < K ^ I.card := by
      set r : ℕ := I.card - L * B.card
      have hI_split : I.card = L * B.card + r := (Nat.add_sub_of_le hLB_le_I).symm
      have h1 : (q * (K - 1) ^ L) ^ B.card < (K ^ L) ^ B.card :=
        Nat.pow_lt_pow_left hpow_strict hB0
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      have h2 : (K - 1) ^ r ≤ K ^ r := Nat.pow_le_pow_left (by omega) r
      have hKr_pos : 0 < K ^ r := Nat.pow_pos (by omega)
      calc q ^ B.card * (K - 1) ^ I.card
          = (q ^ B.card * (K - 1) ^ (L * B.card)) * (K - 1) ^ r := by
            rw [hI_split, pow_add]; ring
        _ ≤ (q ^ B.card * (K - 1) ^ (L * B.card)) * K ^ r := Nat.mul_le_mul_left _ h2
        _ < K ^ (L * B.card) * K ^ r := Nat.mul_lt_mul_of_pos_right h1 hKr_pos
        _ = K ^ I.card := by rw [← pow_add, ← hI_split]
    have hcomb : K ^ I.card * q ^ (n - m * I.card) ≤
        (q ^ B.card * (K - 1) ^ I.card) * q ^ (n - m * I.card) := by
      calc K ^ I.card * q ^ (n - m * I.card)
          = q ^ (m * I.card) * q ^ (n - m * I.card) := by rw [← pow_mul]
        _ = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hmI_le_n]
        _ ≤ (Finset.univ.image T).card * q ^ B.card := hrange_lower
        _ ≤ ((K - 1) ^ I.card * q ^ (n - m * I.card)) * q ^ B.card :=
            Nat.mul_le_mul_right _ hrange_upper
        _ = (q ^ B.card * (K - 1) ^ I.card) * q ^ (n - m * I.card) := by ring
    have hqpow_pos : 0 < q ^ (n - m * I.card) := Nat.pow_pos (by omega : 0 < q)
    exact absurd hcomb (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hstrict_B hqpow_pos))

/-- **Subgroup monotonicity for finite-alphabet shifts**: if `ShiftSpace Γ S` is surjunctive for a
finite discrete alphabet $S$, then `ShiftSpace H S` is surjunctive for every subgroup
$H \le \Gamma$. -/
theorem isSurjunctive_subgroup {Γ S : Type*} [Group Γ] [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] (H : Subgroup Γ) (hΓ : IsSurjunctive Γ (ShiftSpace Γ S)) :
    IsSurjunctive H (ShiftSpace H S) := by
  classical
  rcases isEmpty_or_nonempty S with hSe | hSne
  · have : IsEmpty (ShiftSpace H S) := ⟨fun x ↦ isEmptyElim (x 1)⟩
    exact IsSurjunctive.of_finite H (ShiftSpace H S)
  intro τH hcontH hequivH hinjH
  obtain ⟨W, Φ, hτH_eq⟩ := exists_localRule_of_continuous_isEquivariant hcontH hequivH
  -- Choose left coset representatives `rep : Γ ⧸ H → Γ` with `rep 1 = 1`.
  let rep : Γ ⧸ H → Γ := fun q ↦
    if q = QuotientGroup.mk 1 then 1 else Quotient.out q
  have hmk_rep : ∀ q : Γ ⧸ H, QuotientGroup.mk (s := H) (rep q) = q := fun q ↦ by
    dsimp only [rep]
    split_ifs with hq
    · exact hq.symm
    · exact QuotientGroup.out_eq' q
  have hrep_one : rep (QuotientGroup.mk 1) = 1 := by simp [rep]
  have hpart_mem : ∀ g : Γ, (rep (QuotientGroup.mk g))⁻¹ * g ∈ H := fun g ↦
    QuotientGroup.eq.mp (hmk_rep (QuotientGroup.mk g))
  let hpart : Γ → H := fun g ↦ ⟨(rep (QuotientGroup.mk g))⁻¹ * g, hpart_mem g⟩
  have hmk_mul_H : ∀ (g : Γ) (u : H),
      QuotientGroup.mk (s := H) (g * u.1) = QuotientGroup.mk g :=
    fun g u ↦ QuotientGroup.eq.mpr (by simp [mul_assoc])
  have hhpart_mul_H : ∀ (g : Γ) (u : H), hpart (g * u.1) = hpart g * u := fun g u ↦ by
    ext; dsimp only [hpart]
    rw [hmk_mul_H g u, Subgroup.coe_mul, mul_assoc]
  have hhpart_coe : ∀ u : H, hpart u.1 = u := fun u ↦ by
    have hq : QuotientGroup.mk (s := H) u.1 = QuotientGroup.mk 1 :=
      QuotientGroup.eq.mpr (by simp)
    ext; dsimp only [hpart]; rw [hq, hrep_one, inv_one, one_mul]
  let τ : ShiftSpace Γ S → ShiftSpace Γ S := fun x ↦ ofFun fun g ↦ Φ fun w ↦ x (g * w.1.1)
  have hτ_cont : Continuous τ := continuous_pi fun g ↦
    continuous_of_discreteTopology.comp
      (continuous_pi fun w ↦ continuous_eval (g * w.1.1))
  have hτ_equiv : IsEquivariant Γ τ := fun γ x ↦ ext fun g ↦ by
    simp [τ, ShiftSpace.smul_apply, mul_assoc]
  have hτ_coset : ∀ (x : ShiftSpace Γ S) (q : Γ ⧸ H) (u : H),
      τ x (rep q * u.1) = τH (ofFun fun v : H ↦ x (rep q * v.1)) u := fun x q u ↦ by
    rw [hτH_eq]
    dsimp only [τ, ShiftSpace.ofFun_apply]
    exact congrArg Φ (funext fun w ↦ by simp [Subgroup.coe_mul, mul_assoc])
  have hτ_inj : Function.Injective τ := by
    intro x₁ x₂ hτeq
    ext g
    let q : Γ ⧸ H := QuotientGroup.mk g
    have hz_eq : (ofFun fun v : H ↦ x₁ (rep q * v.1)) = (ofFun fun v : H ↦ x₂ (rep q * v.1)) := by
      apply hinjH
      ext u
      rw [← hτ_coset x₁ q u, ← hτ_coset x₂ q u, hτeq]
    have hval := congrArg (fun z : ShiftSpace H S ↦ z (hpart g)) hz_eq
    dsimp only [ShiftSpace.ofFun_apply, hpart, q] at hval
    simpa [mul_assoc] using hval
  have hτ_surj : Function.Surjective τ := hΓ τ hτ_cont hτ_equiv hτ_inj
  intro yH
  let s₀ : S := Classical.arbitrary S
  let y : ShiftSpace Γ S := ofFun fun g ↦
    if g ∈ H then yH (hpart g) else τH (const s₀) (hpart g)
  obtain ⟨x, hx⟩ := hτ_surj y
  refine ⟨ofFun fun u : H ↦ x u.1, ext fun u ↦ ?_⟩
  have h1 := hτ_coset x (QuotientGroup.mk 1) u
  rw [hrep_one] at h1
  simp only [one_mul] at h1
  rw [← h1, hx]
  simp [y, u.2, hhpart_coe u]

/-- **Finitely generated subgroup reduction for finite-alphabet shifts**: if `ShiftSpace H S` is
surjunctive for every finitely generated subgroup $H \le \Gamma$, then `ShiftSpace Γ S` is
surjunctive. -/
theorem isSurjunctive_of_forall_fg_subgroup {Γ S : Type*} [Group Γ] [Finite S]
    [TopologicalSpace S] [DiscreteTopology S]
    (hfg : ∀ (H : Subgroup Γ), H.FG → IsSurjunctive H (ShiftSpace H S)) :
    IsSurjunctive Γ (ShiftSpace Γ S) := by
  classical
  rcases isEmpty_or_nonempty S with hSe | hSne
  · have : IsEmpty (ShiftSpace Γ S) := ⟨fun x ↦ isEmptyElim (x 1)⟩
    exact IsSurjunctive.of_finite Γ (ShiftSpace Γ S)
  intro τ hcont hequiv hinj
  obtain ⟨W, Φ, hτ_eq⟩ := exists_localRule_of_continuous_isEquivariant hcont hequiv
  let H : Subgroup Γ := Subgroup.closure (W : Set Γ)
  have hH_fg : H.FG := Subgroup.isMulFG_iff.mpr ⟨W, rfl⟩
  have hWH : ∀ w : W, w.1 ∈ H := fun w ↦ Subgroup.subset_closure w.2
  let WH : W → H := fun w ↦ ⟨w.1, hWH w⟩
  let τH : ShiftSpace H S → ShiftSpace H S :=
    fun z ↦ ofFun fun u ↦ Φ fun w ↦ z (u * WH w)
  have hτH_cont : Continuous τH := continuous_pi fun u ↦
    continuous_of_discreteTopology.comp
      (continuous_pi fun w ↦ continuous_eval (u * WH w))
  have hτH_equiv : IsEquivariant H τH := fun h z ↦ ext fun u ↦ by
    simp [τH, ShiftSpace.smul_apply, mul_assoc]
  let s₀ : S := Classical.arbitrary S
  let embedH : ShiftSpace H S → ShiftSpace Γ S :=
    fun z ↦ ofFun fun g ↦ if hg : g ∈ H then z ⟨g, hg⟩ else s₀
  have hτ_embed : ∀ z : ShiftSpace H S,
      τ (embedH z) = ofFun fun g ↦ if hg : g ∈ H then τH z ⟨g, hg⟩ else Φ (fun _ ↦ s₀) := by
    intro z; ext g
    rw [hτ_eq]
    by_cases hg : g ∈ H
    · simp only [embedH, τH, ShiftSpace.ofFun_apply, hg, ↓reduceDIte]
      exact congrArg Φ (funext fun w ↦ by
        have hgw : g * w.1 ∈ H := H.mul_mem hg (hWH w)
        simp [hgw, WH])
    · simp only [embedH, ShiftSpace.ofFun_apply, hg, ↓reduceDIte]
      exact congrArg Φ (funext fun w ↦ by
        have hgw : g * w.1 ∉ H := fun hmem ↦
          hg (by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem (hWH w)))
        simp [hgw])
  have hτH_inj : Function.Injective τH := by
    intro z₁ z₂ hz
    have hemb_eq : embedH z₁ = embedH z₂ := hinj <| by
      rw [hτ_embed z₁, hτ_embed z₂, hz]
    ext u
    have hval := congrArg (fun x : ShiftSpace Γ S ↦ x u.1) hemb_eq
    simpa [embedH, u.2] using hval
  have hτH_surj : Function.Surjective τH := hfg H hH_fg τH hτH_cont hτH_equiv hτH_inj
  let rep : Γ ⧸ H → Γ := Quotient.out
  have hmk_rep : ∀ q : Γ ⧸ H, QuotientGroup.mk (s := H) (rep q) = q := QuotientGroup.out_eq'
  have hpart_mem : ∀ g : Γ, (rep (QuotientGroup.mk g))⁻¹ * g ∈ H := fun g ↦
    QuotientGroup.eq.mp (hmk_rep (QuotientGroup.mk g))
  let hpart : Γ → H := fun g ↦ ⟨(rep (QuotientGroup.mk g))⁻¹ * g, hpart_mem g⟩
  have hmk_mul_H : ∀ (g : Γ) (u : H),
      QuotientGroup.mk (s := H) (g * u.1) = QuotientGroup.mk g :=
    fun g u ↦ QuotientGroup.eq.mpr (by simp [mul_assoc])
  have hhpart_mul_H : ∀ (g : Γ) (u : H), hpart (g * u.1) = hpart g * u := fun g u ↦ by
    ext; dsimp only [hpart]
    rw [hmk_mul_H g u, Subgroup.coe_mul, mul_assoc]
  intro y
  choose zCoset hzCoset using fun q : Γ ⧸ H ↦
    hτH_surj (ofFun fun u : H ↦ y (rep q * u.1))
  refine ⟨ofFun fun g ↦ zCoset (QuotientGroup.mk g) (hpart g), ext fun g ↦ ?_⟩
  rw [hτ_eq]
  simp only [ShiftSpace.ofFun_apply]
  have hcos : Φ (fun w : W ↦ zCoset (QuotientGroup.mk (g * w.1)) (hpart (g * w.1))) =
      τH (zCoset (QuotientGroup.mk g)) (hpart g) := by
    dsimp only [τH, ShiftSpace.ofFun_apply]
    exact congrArg Φ (funext fun w ↦ by rw [hmk_mul_H g (WH w), hhpart_mul_H g (WH w)])
  rw [hcos, hzCoset (QuotientGroup.mk g)]
  simp [ShiftSpace.ofFun_apply, hpart]

/-- Equivariant transport of `ShiftSpace` along a group isomorphism $e_\Gamma : \Gamma_1 \simeq*
\Gamma_2$ and a homeomorphism $e_S : S_1 \simeqₜ S_2$. -/
lemma isSurjunctive_congr {Γ₁ Γ₂ S₁ S₂ : Type*} [Group Γ₁] [Group Γ₂]
    [TopologicalSpace S₁] [TopologicalSpace S₂] (eΓ : Γ₁ ≃* Γ₂) (eS : S₁ ≃ₜ S₂)
    (h₁ : IsSurjunctive Γ₁ (ShiftSpace Γ₁ S₁)) :
    IsSurjunctive Γ₂ (ShiftSpace Γ₂ S₂) := by
  let E : ShiftSpace Γ₁ S₁ ≃ₜ ShiftSpace Γ₂ S₂ :=
    { toFun := fun x ↦ ofFun fun g₂ ↦ eS (x (eΓ.symm g₂))
      invFun := fun y ↦ ofFun fun g₁ ↦ eS.symm (y (eΓ g₁))
      left_inv := fun x ↦ ext fun g₁ ↦ by simp
      right_inv := fun y ↦ ext fun g₂ ↦ by simp
      continuous_toFun := continuous_pi fun g₂ ↦
        eS.continuous.comp (continuous_eval (eΓ.symm g₂))
      continuous_invFun := continuous_pi fun g₁ ↦
        eS.symm.continuous.comp (continuous_eval (eΓ g₁)) }
  intro τ hcont hequiv hinj
  let τ₁ : ShiftSpace Γ₁ S₁ → ShiftSpace Γ₁ S₁ := E.symm ∘ τ ∘ E
  have hτ₁_cont : Continuous τ₁ := E.symm.continuous.comp (hcont.comp E.continuous)
  have hτ₁_inj : Function.Injective τ₁ := E.symm.injective.comp (hinj.comp E.injective)
  have hτ₁_equiv : IsEquivariant Γ₁ τ₁ := fun γ₁ x ↦ by
    have hEx : E (γ₁ • x) = (eΓ γ₁) • E x := ext fun g₂ ↦ by
      change eS ((γ₁ • x) (eΓ.symm g₂)) = ((eΓ γ₁) • E x) g₂
      change eS (x (γ₁⁻¹ * eΓ.symm g₂)) = eS (x (eΓ.symm ((eΓ γ₁)⁻¹ * g₂)))
      rw [map_mul, map_inv, MulEquiv.symm_apply_apply]
    change E.symm (τ (E (γ₁ • x))) = γ₁ • E.symm (τ (E x))
    rw [hEx, hequiv (eΓ γ₁) (E x)]
    ext g₁
    change eS.symm (((eΓ γ₁) • τ (E x)) (eΓ g₁)) = eS.symm (τ (E x) (eΓ (γ₁⁻¹ * g₁)))
    change eS.symm (τ (E x) ((eΓ γ₁)⁻¹ * eΓ g₁)) = eS.symm (τ (E x) (eΓ (γ₁⁻¹ * g₁)))
    rw [map_mul, map_inv]
  have hτ₁_surj : Function.Surjective τ₁ := h₁ τ₁ hτ₁_cont hτ₁_equiv hτ₁_inj
  intro y
  obtain ⟨x, hx⟩ := hτ₁_surj (E.symm y)
  exact ⟨E x, by simpa [τ₁] using congrArg E hx⟩

end ShiftSpace

/-- Object-wise **Gottschalk conjecture** predicate for a fixed group $\Gamma$: for every finite
discrete space $S$, the full shift `ShiftSpace Γ S` is surjunctive. -/
@[expose] def GottschalkConjectureFor (Γ : Type*) [Group Γ] : Prop :=
  ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
    IsSurjunctive Γ (ShiftSpace Γ S)

/-- Definitional unfolding of `PaperLib.Dynamics.GottschalkConjectureFor`. -/
theorem gottschalkConjectureFor_def (Γ : Type*) [Group Γ] :
    GottschalkConjectureFor Γ =
      ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
        IsSurjunctive Γ (ShiftSpace Γ S) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.GottschalkConjectureFor`. -/
@[grind =]
lemma gottschalkConjectureFor_iff {Γ : Type*} [Group Γ] :
    GottschalkConjectureFor Γ ↔
      ∀ (S : Type) [Finite S] [TopologicalSpace S] [DiscreteTopology S],
        IsSurjunctive Γ (ShiftSpace Γ S) := Iff.rfl

/-- **Gottschalk's conjecture** (open): for every group $\Gamma$ and every finite discrete alphabet
$S$, every continuous injective self-map of the shift space $S^\Gamma$ commuting with the left
shift $(\gamma, x) \mapsto (\gamma' \mapsto x(\gamma^{-1} \gamma'))$ is surjective. -/
@[expose] def GottschalkConjecture : Prop :=
  ∀ (Γ S : Type) [Group Γ] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (τ : (Γ → S) → (Γ → S)), Continuous τ →
    (∀ (γ : Γ) (x : Γ → S), τ (fun γ' ↦ x (γ⁻¹ * γ')) = fun γ' ↦ τ x (γ⁻¹ * γ')) →
    Function.Injective τ → Function.Surjective τ

/-- Definitional unfolding of `PaperLib.Dynamics.GottschalkConjecture`. -/
theorem gottschalkConjecture_def :
    GottschalkConjecture =
      ∀ (Γ S : Type) [Group Γ] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
        (τ : (Γ → S) → (Γ → S)), Continuous τ →
        (∀ (γ : Γ) (x : Γ → S), τ (fun γ' ↦ x (γ⁻¹ * γ')) = fun γ' ↦ τ x (γ⁻¹ * γ')) →
        Function.Injective τ → Function.Surjective τ := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.GottschalkConjecture`. -/
@[grind =]
lemma gottschalkConjecture_iff :
    GottschalkConjecture ↔
      ∀ (Γ S : Type) [Group Γ] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
        (τ : (Γ → S) → (Γ → S)), Continuous τ →
        (∀ (γ : Γ) (x : Γ → S), τ (fun γ' ↦ x (γ⁻¹ * γ')) = fun γ' ↦ τ x (γ⁻¹ * γ')) →
        Function.Injective τ → Function.Surjective τ := Iff.rfl

/-- `GottschalkConjecture` is equivalent to surjunctivity of `ShiftSpace Γ S` for all groups
$\Gamma$ and finite discrete alphabets $S$. -/
theorem gottschalkConjecture_iff_shiftSpace :
    GottschalkConjecture ↔
      ∀ (Γ S : Type) [Group Γ] [Finite S] [TopologicalSpace S] [DiscreteTopology S],
        IsSurjunctive Γ (ShiftSpace Γ S) := by rw [gottschalkConjecture_iff]; rfl

/-- `GottschalkConjecture` is equivalent to `GottschalkConjectureFor Γ` holding for all groups
$\Gamma$. -/
theorem gottschalkConjecture_iff_forall_gottschalkConjectureFor :
    GottschalkConjecture ↔ ∀ (Γ : Type) [Group Γ], GottschalkConjectureFor Γ := by
  rw [gottschalkConjecture_iff_shiftSpace]
  exact ⟨fun h Γ _ S _ _ _ ↦ h Γ S, fun h Γ S _ _ _ _ ↦ h Γ S⟩

private lemma countable_of_group_fg (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨S, hS⟩ := Group.fg_def.mp ‹Group.FG G›
  let wordProd : (Σ n : ℕ, Fin n → S) → G := fun p ↦ (List.ofFn fun i ↦ (p.2 i).1.1).prod
  have hsurj : Function.Surjective wordProd := fun g ↦ by
    have hmem : (⟨g, trivial⟩ : (⊤ : Subgroup G)) ∈ Subsemigroup.closure (S : Set _) := by
      rw [hS]; trivial
    exact Subsemigroup.closure_induction (p := fun (z : (⊤ : Subgroup G)) _ ↦ ∃ a, wordProd a = z.1)
      (fun x hx ↦ ⟨⟨1, fun _ ↦ ⟨x, hx⟩⟩, by simp [wordProd]⟩)
      (fun x y _ _ ⟨⟨n₁, f₁⟩, h₁⟩ ⟨⟨n₂, f₂⟩, h₂⟩ ↦
        ⟨⟨n₁ + n₂, Fin.append f₁ f₂⟩, by
          dsimp only [wordProd] at h₁ h₂ ⊢
          rw [List.ofFn_add, List.prod_append]
          have hL : (List.ofFn fun i : Fin n₁ ↦
              (Fin.append f₁ f₂ (Fin.castLE (Nat.le_add_right n₁ n₂) i)).1.1) =
              List.ofFn fun i : Fin n₁ ↦ (f₁ i).1.1 := by
            ext k; simp
          have hR : (List.ofFn fun j : Fin n₂ ↦ (Fin.append f₁ f₂ (Fin.natAdd n₁ j)).1.1) =
              List.ofFn fun j : Fin n₂ ↦ (f₂ j).1.1 := by simp
          rw [hL, hR, h₁, h₂]; rfl⟩)
      hmem
  exact hsurj.countable

private lemma exists_small_mulEquiv_of_fg (G : Type*) [Group G] [Group.FG G] :
    ∃ (G₀ : Type) (_ : Group G₀) (_ : Group.FG G₀), Nonempty (G₀ ≃* G) := by
  have hG_cnt : Countable G := countable_of_group_fg G
  have : Nonempty G := ⟨1⟩
  obtain ⟨f, hf_surj⟩ := countable_iff_exists_surjective.mp hG_cnt
  let G₀ : Type := Quotient (Setoid.ker f)
  let e : G₀ ≃ G := Equiv.ofBijective
    (fun q ↦ Quotient.lift f (fun _ _ h ↦ h) q)
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨n₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨n₂, rfl⟩ := Quotient.exists_rep q₂
      exact Quotient.sound h,
     fun g ↦ let ⟨n, hn⟩ := hf_surj g; ⟨Quotient.mk _ n, hn⟩⟩
  let grp₀ : Group G₀ := e.group
  let mulEquiv₀ : G₀ ≃* G := e.mulEquiv
  have hfg₀ : Group.FG G₀ :=
    Group.fg_of_surjective (f := mulEquiv₀.symm.toMonoidHom) mulEquiv₀.symm.surjective
  exact ⟨G₀, grp₀, hfg₀, ⟨mulEquiv₀⟩⟩

/-- Conditional instantiation of `GottschalkConjecture` at any universe-polymorphic group $\Gamma$
and finite discrete alphabet $S$. -/
theorem IsSurjunctive.of_gottschalkConjecture (hG : GottschalkConjecture)
    {Γ S : Type*} [Group Γ] [Finite S] [TopologicalSpace S] [DiscreteTopology S] :
    IsSurjunctive Γ (ShiftSpace Γ S) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  let eS : Fin (Fintype.card S) ≃ₜ S :=
    { toEquiv := (Fintype.equivFin S).symm
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ShiftSpace.isSurjunctive_of_forall_fg_subgroup fun H hH_fg ↦ ?_
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH_fg
  obtain ⟨H₀, grpH₀, _, ⟨eH⟩⟩ := exists_small_mulEquiv_of_fg H
  exact ShiftSpace.isSurjunctive_congr eH eS
    (gottschalkConjecture_iff_shiftSpace.mp hG H₀ (Fin (Fintype.card S)))

/-- **Finitely generated reduction of Gottschalk's conjecture**: `GottschalkConjecture` holds for
all groups iff `GottschalkConjectureFor Γ` holds for all finitely generated groups $\Gamma$. -/
theorem gottschalkConjecture_iff_fg :
    GottschalkConjecture ↔ ∀ (Γ : Type) [Group Γ] [Group.FG Γ], GottschalkConjectureFor Γ := by
  rw [gottschalkConjecture_iff_shiftSpace]
  refine ⟨fun h Γ _ _ S _ _ _ ↦ h Γ S, fun h Γ S _ _ _ _ ↦ ?_⟩
  refine ShiftSpace.isSurjunctive_of_forall_fg_subgroup fun H hH_fg ↦ ?_
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH_fg
  obtain ⟨H₀, grpH₀, hH₀_fg, ⟨eH⟩⟩ := exists_small_mulEquiv_of_fg H
  exact ShiftSpace.isSurjunctive_congr eH (Homeomorph.refl S) (h H₀ S)

/-- **Unconditional validity of Gottschalk's conjecture for all sofic groups** (Gromov–Weiss):
every sofic group $\Gamma$ satisfies `GottschalkConjectureFor Γ`. -/
theorem gottschalkConjectureFor_of_isSofic (Γ : Type*) [Group Γ] [Group.IsSofic Γ] :
    GottschalkConjectureFor Γ :=
  fun _ _ _ _ ↦ ShiftSpace.isSurjunctive_of_isSofic

end PaperLib.Dynamics
