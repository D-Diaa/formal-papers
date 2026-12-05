module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Induced Subdivisions, Bounded-Length, and Relative Induced Subdivisions

Develops induced, `(p, q)`-bounded, and `T`-relative induced subdivisions on `SimpleGraph`:
models (`SimpleGraph.IsInducedSubdivisionModelWith`, `.of_unsymmetrized`), variants
(`IsInducedSubdivisionWith`, `IsInducedSubdivision`, `IsBoundedInducedSubdivision`,
`IsRelInducedSubdivision`, and `Free` counterparts), host transport (`↪g`, `induce`, `≃g`),
pattern pullback (`Copy` at `2 ≤ p`, `↪g`, `⊴`, `≃g`, `IsEmpty`, `Subsingleton`), and
walk-expansion transitivity (`.comp_with`, `.comp_with_nodup`, `.trans`).

## Main declarations
* `SimpleGraph.IsInducedSubdivisionModelWith`, `.of_unsymmetrized`, `.of_embedding`, `.of_copy`,
  `.comp_with`, `.comp_with_nodup`, `.comp`.
* `SimpleGraph.IsInducedSubdivisionWith`, `SimpleGraph.IsInducedSubdivision`,
  `SimpleGraph.IsBoundedInducedSubdivision`, `SimpleGraph.IsRelInducedSubdivision`, and `Free`
  counterparts; `.of_copy`, `.of_isEmpty`, `.of_subsingleton`, `.trans`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced Subdivision Models and Variants -/

section Definitions

variable {U W V : Type*}

/-- An injective map `f : W → V` extends to an **induced subdivision model** of `H` in `G` with
edge-length constraint `L`. -/
def IsInducedSubdivisionModelWith (H : SimpleGraph W) (G : SimpleGraph V)
    (L : Sym2 W → ℕ → Prop) (f : W → V) : Prop :=
  Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
    (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v), L s(u, v) (P h).length) ∧
    (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (P h₁).support, z ∈ (P h₂).support → (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
    (∀ ⦃x y : V⦄, (x ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, x ∈ (P h).support) →
      (y ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, y ∈ (P h).support) →
      G.Adj x y → ∃ u v, ∃ h : H.Adj u v, s(x, y) ∈ (P h).edges)

/-- Definitional expansion of `SimpleGraph.IsInducedSubdivisionModelWith`. -/
lemma isInducedSubdivisionModelWith_def (H : SimpleGraph W) (G : SimpleGraph V)
    (L : Sym2 W → ℕ → Prop) (f : W → V) : IsInducedSubdivisionModelWith H G L f =
      (Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), L s(u, v) (P h).length) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
          ∀ z ∈ (P h₁).support, z ∈ (P h₂).support →
            (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
        (∀ ⦃x y : V⦄, (x ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, x ∈ (P h).support) →
          (y ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, y ∈ (P h).support) →
          G.Adj x y → ∃ u v, ∃ h : H.Adj u v, s(x, y) ∈ (P h).edges)) := rfl

/-- Characterization of `SimpleGraph.IsInducedSubdivisionModelWith`. -/
@[grind =] lemma isInducedSubdivisionModelWith_iff (H : SimpleGraph W) (G : SimpleGraph V)
    (L : Sym2 W → ℕ → Prop) (f : W → V) : IsInducedSubdivisionModelWith H G L f ↔
      Function.Injective f ∧ ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
        (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v), L s(u, v) (P h).length) ∧
        (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
          ∀ z ∈ (P h₁).support, z ∈ (P h₂).support →
            (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
        (∀ ⦃x y : V⦄, (x ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, x ∈ (P h).support) →
          (y ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, y ∈ (P h).support) →
          G.Adj x y → ∃ u v, ∃ h : H.Adj u v, s(x, y) ∈ (P h).edges) := Iff.rfl

/-- The branch-vertex map of an induced subdivision model is injective. -/
theorem IsInducedSubdivisionModelWith.injective {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} {f : W → V} (hf : IsInducedSubdivisionModelWith H G L f) :
    Function.Injective f := hf.1

/-- Every induced subdivision model forgets to a topological minor model. -/
theorem IsInducedSubdivisionModelWith.isTopologicalMinorModel {H : SimpleGraph W}
    {G : SimpleGraph V} {L : Sym2 W → ℕ → Prop} {f : W → V}
    (hf : IsInducedSubdivisionModelWith H G L f) : IsTopologicalMinorModel H G f := by
  rw [isTopologicalMinorModel_iff]; rcases hf with ⟨hinj, P, h1, h2, _, h3, h4, _⟩
  exact ⟨hinj, P, h1, h2, h3, h4⟩

/-- Weakening `L` preserves `SimpleGraph.IsInducedSubdivisionModelWith`. -/
theorem IsInducedSubdivisionModelWith.mono_len {H : SimpleGraph W} {G : SimpleGraph V}
    {L₁ L₂ : Sym2 W → ℕ → Prop} {f : W → V} (hf : IsInducedSubdivisionModelWith H G L₁ f)
    (hL : ∀ e n, L₁ e n → L₂ e n) : IsInducedSubdivisionModelWith H G L₂ f := by
  rcases hf with ⟨hinj, P, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hinj, P, h1, h2, fun _ _ h ↦ hL _ _ (h3 h), h4, h5, h6⟩

private lemma pos_length_of_ne {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (hne : u ≠ v) :
    1 ≤ w.length :=
  Nat.eq_zero_or_pos w.length |>.elim (fun h ↦ absurd (Walk.length_eq_zero_iff.mp h).eq hne) id

private lemma length_eq_one_of_mem_edges_endpoints {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) (he : s(x, y) ∈ p.edges) : p.length = 1 := by
  cases p with | nil => simp at he | cons hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at he; rw [Walk.cons_isPath_iff] at hp
    rcases he with hxy | hq
    · rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨hxz, _⟩
      exacts [by cases Walk.isPath_iff_nil.mp hp.1; rfl, absurd hxz hadj.ne]
    · exact absurd (q.fst_mem_support_of_mem_edges hq) hp.2

/-- Non-adjacent vertices of `H` cannot map to adjacent vertices of `G`. -/
theorem IsInducedSubdivisionModelWith.not_adj_of_not_adj {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} {f : W → V} (hf : IsInducedSubdivisionModelWith H G L f)
    {u v : W} (hnot : ¬ H.Adj u v) : ¬ G.Adj (f u) (f v) := by
  intro hadjG; rcases hf with ⟨_, P, _, _, _, havoid, _, hind⟩
  obtain ⟨a, b, hab, hmem⟩ := hind (Or.inl ⟨u, rfl⟩) (Or.inl ⟨v, rfl⟩) hadjG
  rcases havoid hab u ((P hab).fst_mem_support_of_mem_edges hmem) with rfl | rfl <;>
    rcases havoid hab v ((P hab).snd_mem_support_of_mem_edges hmem) with rfl | rfl
  exacts [hadjG.ne rfl, hnot hab, hnot hab.symm, hadjG.ne rfl]

/-- If `{u, v}` has forced length `≥ 2`, then `f u` and `f v` cannot be adjacent in `G`. -/
theorem IsInducedSubdivisionModelWith.not_adj_of_two_le_length {H : SimpleGraph W}
    {G : SimpleGraph V} {L : Sym2 W → ℕ → Prop} {f : W → V}
    (hf : IsInducedSubdivisionModelWith H G L f) {u v : W} (huv : H.Adj u v)
    (hL : ∀ n, L s(u, v) n → 2 ≤ n) : ¬ G.Adj (f u) (f v) := by
  intro hadjG; rcases hf with ⟨_, P, _, hpath, hlen, havoid, _, hind⟩
  obtain ⟨a, b, hab, hmem⟩ := hind (Or.inl ⟨u, rfl⟩) (Or.inl ⟨v, rfl⟩) hadjG
  rcases havoid hab u ((P hab).fst_mem_support_of_mem_edges hmem) with rfl | rfl <;>
    rcases havoid hab v ((P hab).snd_mem_support_of_mem_edges hmem) with rfl | rfl
  · exact hadjG.ne rfl
  · have := hL _ (hlen hab); have := length_eq_one_of_mem_edges_endpoints (hpath hab) hmem; omega
  · have := hL _ (by simpa [Sym2.eq_swap] using hlen hab)
    have := length_eq_one_of_mem_edges_endpoints (hpath hab) (Sym2.eq_swap ▸ hmem); omega
  · exact hadjG.ne rfl

/-- Symmetrizing an unsymmetrized family of induced simple paths yields a genuine
`SimpleGraph.IsInducedSubdivisionModelWith`. -/
theorem IsInducedSubdivisionModelWith.of_unsymmetrized {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} {f : W → V} (hf : Function.Injective f)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hL : ∀ ⦃u v : W⦄ (h : H.Adj u v), L s(u, v) (P h).length)
    (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (P h₁).support, z ∈ (P h₂).support → (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
    (hind : ∀ ⦃x y : V⦄, (x ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, x ∈ (P h).support) →
      (y ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, y ∈ (P h).support) →
      G.Adj x y → ∃ u v, ∃ h : H.Adj u v, s(x, y) ∈ (P h).edges)
    (hind_path : ∀ ⦃u v : W⦄ (h : H.Adj u v) ⦃x y : V⦄,
      x ∈ (P h).support → y ∈ (P h).support → G.Adj x y → s(x, y) ∈ (P h).edges) :
    IsInducedSubdivisionModelWith H G L f := by
  classical
  let Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v) :=
    fun u v h ↦ if (Quot.out s(u, v)).1 = u then P h else (P h.symm).reverse
  have hQ : ∀ ⦃u v : W⦄ (h : H.Adj u v) {z : V}, z ∈ (Q h).support →
      z ∈ (P h).support ∨ z ∈ (P h.symm).support := fun _ _ h _ hz ↦ by
    dsimp only [Q] at hz; split_ifs at hz
    exacts [.inl hz, .inr (by rwa [Walk.support_reverse, List.mem_reverse] at hz)]
  refine ⟨hf, Q, fun u v h ↦ ?_,
    fun _ _ h ↦ by dsimp [Q]; split_ifs; exacts [hpath h, (hpath h.symm).reverse],
    fun _ _ h ↦ by dsimp [Q]; split_ifs; exacts [hL h, by simpa [Sym2.eq_swap] using hL h.symm],
    fun _ _ h w hw ↦ (hQ h hw).elim (havoid h w) (fun h2 ↦ (havoid h.symm w h2).symm),
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_, fun x y hxQ hyQ hadjG ↦ ?_⟩
  · dsimp only [Q]; rw [show s(v, u) = s(u, v) from Sym2.eq_swap]
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v)) with h1 | h1
    exacts [by rw [ite_eq_left h1, ite_eq_right (h1.trans_ne h.ne)],
      by rw [ite_eq_left h1, ite_eq_right (h1.trans_ne h.ne.symm), Walk.reverse_reverse]]
  · rcases hQ h₁ hz₁ with h₁' | h₁' <;> rcases hQ h₂ hz₂ with h₂' | h₂'
    · exact hdisj h₁ h₂ hne z h₁' h₂'
    · have d := hdisj h₁ h₂.symm (by simpa [Sym2.eq_swap] using hne) z h₁' h₂'
      exact ⟨d.1, d.2.symm⟩
    · have d := hdisj h₁.symm h₂ (by simpa [Sym2.eq_swap] using hne) z h₁' h₂'
      exact ⟨d.1.symm, d.2⟩
    · have d := hdisj h₁.symm h₂.symm (by simpa [Sym2.eq_swap] using hne) z h₁' h₂'
      exact ⟨d.1.symm, d.2.symm⟩
  · obtain ⟨a, b, hab, hmem⟩ := hind
      (hxQ.elim .inl fun ⟨u, v, h, h1⟩ ↦ (hQ h h1).elim (fun t ↦ .inr ⟨u, v, h, t⟩)
        fun t ↦ .inr ⟨v, u, h.symm, t⟩)
      (hyQ.elim .inl fun ⟨u, v, h, h1⟩ ↦ (hQ h h1).elim (fun t ↦ .inr ⟨u, v, h, t⟩)
        fun t ↦ .inr ⟨v, u, h.symm, t⟩) hadjG
    by_cases hqa : (Quot.out s(a, b)).1 = a
    · exact ⟨a, b, hab, by dsimp only [Q]; rwa [ite_eq_left hqa]⟩
    have hqb : (Quot.out s(a, b)).1 = b :=
      (Sym2.mem_iff.mp (Sym2.out_fst_mem s(a, b))).elim (absurd · hqa) id
    have mem_rev : ∀ z ∈ (P hab).support, (z ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v,
        z ∈ (Q h).support) → z ∈ (P hab.symm).support := fun z hzP hz ↦ hz.elim
      (fun ⟨w, hw⟩ ↦ by
        subst hw
        exact (havoid hab w hzP).elim (· ▸ (P hab.symm).end_mem_support)
          (· ▸ (P hab.symm).start_mem_support))
      fun ⟨u, v, h, hzQ⟩ ↦ by
        have lift_ab : ∀ {u' v' : W} (h' : H.Adj u' v'), (Quot.out s(u', v')).1 = u' →
            z ∈ (P h').support → z ∈ (P hab.symm).support := fun {u' v'} h' hq' hz' ↦ by
          by_cases heq : s(u', v') = s(a, b)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd hq' hqa, hz']
          · exact ((hdisj h' hab heq z hz' hzP).2).elim (· ▸ (P hab.symm).end_mem_support)
              (· ▸ (P hab.symm).start_mem_support)
        dsimp only [Q] at hzQ; split_ifs at hzQ with hqu; · exact lift_ab h hqu hzQ
        have hqv : (Quot.out s(v, u)).1 = v := by rw [Sym2.eq_swap]; exact
          (Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v))).elim (absurd · hqu) id
        rw [Walk.support_reverse, List.mem_reverse] at hzQ; exact lift_ab h.symm hqv hzQ
    refine ⟨b, a, hab.symm, ?_⟩; dsimp only [Q]
    rw [ite_eq_left (by simpa only [Sym2.eq_swap] using hqb : (Quot.out s(b, a)).1 = b)]
    exact hind_path hab.symm (mem_rev x ((P hab).fst_mem_support_of_mem_edges hmem) hxQ)
      (mem_rev y ((P hab).snd_mem_support_of_mem_edges hmem) hyQ) hadjG

/-- `H` embeds as an **induced subdivision** of `G` with edge-length constraint `L`. -/
def IsInducedSubdivisionWith (H : SimpleGraph W) (G : SimpleGraph V) (L : Sym2 W → ℕ → Prop) :
    Prop := ∃ f : W → V, IsInducedSubdivisionModelWith H G L f

/-- Definitional expansion of `SimpleGraph.IsInducedSubdivisionWith`. -/
lemma isInducedSubdivisionWith_def (H : SimpleGraph W) (G : SimpleGraph V) (L : Sym2 W → ℕ → Prop) :
    IsInducedSubdivisionWith H G L = ∃ f : W → V, IsInducedSubdivisionModelWith H G L f := rfl

/-- Characterization of `SimpleGraph.IsInducedSubdivisionWith`. -/
@[simp, grind =] lemma isInducedSubdivisionWith_iff (H : SimpleGraph W) (G : SimpleGraph V)
    (L : Sym2 W → ℕ → Prop) :
    IsInducedSubdivisionWith H G L ↔ ∃ f : W → V, IsInducedSubdivisionModelWith H G L f := Iff.rfl

/-- Any constrained induced subdivision is a topological minor. -/
theorem IsInducedSubdivisionWith.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} (h : IsInducedSubdivisionWith H G L) : IsTopologicalMinor H G :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isTopologicalMinorModel⟩

/-- Weakening `L` preserves `SimpleGraph.IsInducedSubdivisionWith`. -/
theorem IsInducedSubdivisionWith.mono_len {H : SimpleGraph W} {G : SimpleGraph V}
    {L₁ L₂ : Sym2 W → ℕ → Prop} (h : IsInducedSubdivisionWith H G L₁)
    (hL : ∀ e n, L₁ e n → L₂ e n) : IsInducedSubdivisionWith H G L₂ :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_len hL⟩

/-- `H` is an **induced subdivision** of `G`. -/
def IsInducedSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsInducedSubdivisionWith H G (fun _ _ ↦ True)

/-- Definitional expansion of `SimpleGraph.IsInducedSubdivision`. -/
lemma isInducedSubdivision_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedSubdivision H G = IsInducedSubdivisionWith H G (fun _ _ ↦ True) := rfl

/-- Characterization of `SimpleGraph.IsInducedSubdivision`. -/
@[grind =] lemma isInducedSubdivision_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedSubdivision H G ↔ IsInducedSubdivisionWith H G (fun _ _ ↦ True) := Iff.rfl

/-- Every induced subdivision is a topological minor. -/
theorem IsInducedSubdivision.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsInducedSubdivision H G) : IsTopologicalMinor H G :=
  IsInducedSubdivisionWith.isTopologicalMinor h

/-- Every induced subdivision is a graph minor. -/
theorem IsInducedSubdivision.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsInducedSubdivision H G) : IsMinor H G := h.isTopologicalMinor.isMinor

/-- `G` is **induced-`H`-subdivision-free** if `H` is not an induced subdivision of `G`. -/
def IsInducedSubdivisionFree (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ IsInducedSubdivision H G

/-- Definitional expansion of `SimpleGraph.IsInducedSubdivisionFree`. -/
lemma isInducedSubdivisionFree_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedSubdivisionFree H = ¬ IsInducedSubdivision H G := rfl

/-- Characterization of `SimpleGraph.IsInducedSubdivisionFree`. -/
@[simp, grind =] lemma isInducedSubdivisionFree_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedSubdivisionFree H ↔ ¬ IsInducedSubdivision H G := Iff.rfl

/-- `H` embeds as a **`(p, q)`-bounded induced subdivision** of `G` (`p ≤ len ≤ q`). -/
def IsBoundedInducedSubdivision (H : SimpleGraph W) (G : SimpleGraph V) (p q : ℝ) : Prop :=
  IsInducedSubdivisionWith H G (fun _ n ↦ p ≤ (n : ℝ) ∧ (n : ℝ) ≤ q)

/-- Definitional expansion of `SimpleGraph.IsBoundedInducedSubdivision`. -/
lemma isBoundedInducedSubdivision_def (H : SimpleGraph W) (G : SimpleGraph V) (p q : ℝ) :
    IsBoundedInducedSubdivision H G p q =
      IsInducedSubdivisionWith H G (fun _ n ↦ p ≤ (n : ℝ) ∧ (n : ℝ) ≤ q) := rfl

/-- Characterization of `SimpleGraph.IsBoundedInducedSubdivision`. -/
@[grind =] lemma isBoundedInducedSubdivision_iff (H : SimpleGraph W) (G : SimpleGraph V)
    (p q : ℝ) : IsBoundedInducedSubdivision H G p q ↔
      IsInducedSubdivisionWith H G (fun _ n ↦ p ≤ (n : ℝ) ∧ (n : ℝ) ≤ q) := Iff.rfl

/-- Every bounded induced subdivision forgets to an unrestricted induced subdivision. -/
theorem IsBoundedInducedSubdivision.isInducedSubdivision {H : SimpleGraph W} {G : SimpleGraph V}
    {p q : ℝ} (h : IsBoundedInducedSubdivision H G p q) : IsInducedSubdivision H G :=
  IsInducedSubdivisionWith.mono_len h fun _ _ _ ↦ trivial

/-- Every bounded induced subdivision is a topological minor. -/
theorem IsBoundedInducedSubdivision.isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    {p q : ℝ} (h : IsBoundedInducedSubdivision H G p q) : IsTopologicalMinor H G :=
  h.isInducedSubdivision.isTopologicalMinor

/-- Every bounded induced subdivision is a graph minor. -/
theorem IsBoundedInducedSubdivision.isMinor {H : SimpleGraph W} {G : SimpleGraph V} {p q : ℝ}
    (h : IsBoundedInducedSubdivision H G p q) : IsMinor H G := h.isInducedSubdivision.isMinor

/-- Widening `[p₁, q₁] ⊆ [p₂, q₂]` preserves `SimpleGraph.IsBoundedInducedSubdivision`. -/
theorem IsBoundedInducedSubdivision.mono {H : SimpleGraph W} {G : SimpleGraph V} {p₁ p₂ q₁ q₂ : ℝ}
    (h : IsBoundedInducedSubdivision H G p₁ q₁) (hp : p₂ ≤ p₁) (hq : q₁ ≤ q₂) :
    IsBoundedInducedSubdivision H G p₂ q₂ :=
  IsInducedSubdivisionWith.mono_len h fun _ _ ⟨h1, h2⟩ ↦ ⟨hp.trans h1, h2.trans hq⟩

/-- `G` is **`(p, q)`-bounded induced-`H`-subdivision-free**. -/
def IsBoundedInducedSubdivisionFree (G : SimpleGraph V) (H : SimpleGraph W) (p q : ℝ) : Prop :=
  ¬ IsBoundedInducedSubdivision H G p q

/-- Definitional expansion of `SimpleGraph.IsBoundedInducedSubdivisionFree`. -/
lemma isBoundedInducedSubdivisionFree_def (G : SimpleGraph V) (H : SimpleGraph W) (p q : ℝ) :
    G.IsBoundedInducedSubdivisionFree H p q = ¬ IsBoundedInducedSubdivision H G p q := rfl

/-- Characterization of `SimpleGraph.IsBoundedInducedSubdivisionFree`. -/
@[simp, grind =] lemma isBoundedInducedSubdivisionFree_iff (G : SimpleGraph V)
    (H : SimpleGraph W) (p q : ℝ) :
    G.IsBoundedInducedSubdivisionFree H p q ↔ ¬ IsBoundedInducedSubdivision H G p q := Iff.rfl

/-- Excluding induced subdivisions excludes `(p, q)`-bounded induced subdivisions. -/
theorem IsInducedSubdivisionFree.isBoundedInducedSubdivisionFree {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.IsInducedSubdivisionFree H) (p q : ℝ) :
    G.IsBoundedInducedSubdivisionFree H p q := fun hbd ↦ h hbd.isInducedSubdivision

/-- Shrinking `[p₁, q₁] ⊆ [p₂, q₂]` preserves `SimpleGraph.IsBoundedInducedSubdivisionFree`. -/
theorem IsBoundedInducedSubdivisionFree.mono {G : SimpleGraph V} {H : SimpleGraph W}
    {p₁ p₂ q₁ q₂ : ℝ} (h : G.IsBoundedInducedSubdivisionFree H p₂ q₂) (hp : p₂ ≤ p₁)
    (hq : q₁ ≤ q₂) : G.IsBoundedInducedSubdivisionFree H p₁ q₁ := fun hbd ↦ h (hbd.mono hp hq)

/-- `H` embeds as a **`T`-relative induced subdivision** (`(H, T)`-induced subdivision) of `G`. -/
def IsRelInducedSubdivision (H T : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsInducedSubdivisionWith H G (fun e n ↦ e ∈ T.edgeSet → n = 1)

/-- Definitional expansion of `SimpleGraph.IsRelInducedSubdivision`. -/
lemma isRelInducedSubdivision_def (H T : SimpleGraph W) (G : SimpleGraph V) :
    IsRelInducedSubdivision H T G =
      IsInducedSubdivisionWith H G (fun e n ↦ e ∈ T.edgeSet → n = 1) := rfl

/-- Characterization of `SimpleGraph.IsRelInducedSubdivision`. -/
@[grind =] lemma isRelInducedSubdivision_iff (H T : SimpleGraph W) (G : SimpleGraph V) :
    IsRelInducedSubdivision H T G ↔
      IsInducedSubdivisionWith H G (fun e n ↦ e ∈ T.edgeSet → n = 1) := Iff.rfl

/-- Every relative induced subdivision forgets to an unrestricted induced subdivision. -/
theorem IsRelInducedSubdivision.isInducedSubdivision {H T : SimpleGraph W} {G : SimpleGraph V}
    (h : IsRelInducedSubdivision H T G) : IsInducedSubdivision H G :=
  IsInducedSubdivisionWith.mono_len h fun _ _ _ ↦ trivial

/-- Every relative induced subdivision is a topological minor. -/
theorem IsRelInducedSubdivision.isTopologicalMinor {H T : SimpleGraph W} {G : SimpleGraph V}
    (h : IsRelInducedSubdivision H T G) : IsTopologicalMinor H G :=
  h.isInducedSubdivision.isTopologicalMinor

/-- Every relative induced subdivision is a graph minor. -/
theorem IsRelInducedSubdivision.isMinor {H T : SimpleGraph W} {G : SimpleGraph V}
    (h : IsRelInducedSubdivision H T G) : IsMinor H G := h.isInducedSubdivision.isMinor

/-- Weakening `T₂ ≤ T₁` preserves `SimpleGraph.IsRelInducedSubdivision`. -/
theorem IsRelInducedSubdivision.mono_rel {H T₁ T₂ : SimpleGraph W} {G : SimpleGraph V}
    (h : IsRelInducedSubdivision H T₁ G) (hT : T₂ ≤ T₁) : IsRelInducedSubdivision H T₂ G :=
  IsInducedSubdivisionWith.mono_len h fun _ _ hn he ↦ hn (edgeSet_mono hT he)

/-- `G` is **relative induced-`(H, T)`-subdivision-free**. -/
def IsRelInducedSubdivisionFree (G : SimpleGraph V) (H T : SimpleGraph W) : Prop :=
  ¬ IsRelInducedSubdivision H T G

/-- Definitional expansion of `SimpleGraph.IsRelInducedSubdivisionFree`. -/
lemma isRelInducedSubdivisionFree_def (G : SimpleGraph V) (H T : SimpleGraph W) :
    G.IsRelInducedSubdivisionFree H T = ¬ IsRelInducedSubdivision H T G := rfl

/-- Characterization of `SimpleGraph.IsRelInducedSubdivisionFree`. -/
@[simp, grind =] lemma isRelInducedSubdivisionFree_iff (G : SimpleGraph V) (H T : SimpleGraph W) :
    G.IsRelInducedSubdivisionFree H T ↔ ¬ IsRelInducedSubdivision H T G := Iff.rfl

/-- Excluding induced subdivisions excludes relative induced subdivisions. -/
theorem IsInducedSubdivisionFree.isRelInducedSubdivisionFree {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.IsInducedSubdivisionFree H) (T : SimpleGraph W) :
    G.IsRelInducedSubdivisionFree H T := fun hrel ↦ h hrel.isInducedSubdivision

/-- Relative induced subdivision with `T = ⊥` coincides with `SimpleGraph.IsInducedSubdivision`. -/
theorem isInducedSubdivision_iff_isRelInducedSubdivision_bot (H : SimpleGraph W)
    (G : SimpleGraph V) : IsInducedSubdivision H G ↔ IsRelInducedSubdivision H ⊥ G :=
  ⟨fun h ↦ IsInducedSubdivisionWith.mono_len h fun _ _ _ he ↦ by simp at he,
    IsRelInducedSubdivision.isInducedSubdivision⟩

/-- `IsInducedSubdivisionFree` coincides with `⊥`-relative induced subdivision freeness. -/
theorem isInducedSubdivisionFree_iff_isRelInducedSubdivisionFree_bot (G : SimpleGraph V)
    (H : SimpleGraph W) : G.IsInducedSubdivisionFree H ↔ G.IsRelInducedSubdivisionFree H ⊥ := by
  rw [isInducedSubdivisionFree_iff, isRelInducedSubdivisionFree_iff,
    isInducedSubdivision_iff_isRelInducedSubdivision_bot]

end Definitions

/-! ### 2. Host Transport along Induced Embeddings, Induced Subgraphs, and Isomorphisms -/

section HostTransport

variable {W V V₁ V₂ : Type*}

/-- Pushing an induced subdivision model forward along an induced host embedding `e : G₁ ↪g G₂`. -/
theorem IsInducedSubdivisionModelWith.of_embedding {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {L : Sym2 W → ℕ → Prop} {f : W → V₁}
    (hf : IsInducedSubdivisionModelWith H G₁ L f) (e : G₁ ↪g G₂) :
    IsInducedSubdivisionModelWith H G₂ L (e ∘ f) := by
  rcases hf with ⟨hinj, P, hsymm, hpath, hlen, havoid, hdisj, hind⟩
  let Q : ∀ ⦃u v : W⦄, H.Adj u v → G₂.Walk (e (f u)) (e (f v)) := fun _ _ h ↦ (P h).map e.toHom
  have hQ : ∀ ⦃u v : W⦄ (h : H.Adj u v) {z : V₂}, z ∈ (Q h).support →
      ∃ x ∈ (P h).support, e x = z := fun _ _ _ _ hz ↦ by
    dsimp only [Q] at hz; rwa [Walk.support_map, List.mem_map] at hz
  refine ⟨e.injective.comp hinj, Q, fun _ _ h ↦ by simp [Q, hsymm h, Walk.reverse_map],
    fun _ _ h ↦ (hpath h).map e.injective, fun _ _ h ↦ by simp [Q, hlen h],
    fun _ _ h w hw ↦ (hQ h hw).elim fun x ⟨hx, hxeq⟩ ↦ havoid h w (e.injective hxeq ▸ hx),
    fun _ _ _ _ h₁ h₂ hne z hz₁ hz₂ ↦ by
      obtain ⟨x₁, hx₁, h₁eq⟩ := hQ h₁ hz₁; obtain ⟨x₂, hx₂, h₂eq⟩ := hQ h₂ hz₂
      obtain rfl := e.injective (h₁eq.trans h₂eq.symm); subst h₁eq
      obtain ⟨d₁, d₂⟩ := hdisj h₁ h₂ hne x₁ hx₁ hx₂
      exact ⟨d₁.imp (congrArg e) (congrArg e), d₂.imp (congrArg e) (congrArg e)⟩,
    fun x y hx hy hadjG ↦ ?_⟩
  have pre : ∀ z, (z ∈ Set.range (e ∘ f) ∨ ∃ u v, ∃ h : H.Adj u v, z ∈ (Q h).support) →
      ∃ x₀, (x₀ ∈ Set.range f ∨ ∃ u v, ∃ h : H.Adj u v, x₀ ∈ (P h).support) ∧ e x₀ = z :=
    fun z hz ↦ hz.elim (fun ⟨w, hw⟩ ↦ ⟨f w, .inl ⟨w, rfl⟩, hw⟩)
      fun ⟨u, v, h, h1⟩ ↦ (hQ h h1).elim fun x₀ ⟨hx₀, eq⟩ ↦ ⟨x₀, .inr ⟨u, v, h, hx₀⟩, eq⟩
  obtain ⟨x₀, hx₀, rfl⟩ := pre x hx; obtain ⟨y₀, hy₀, rfl⟩ := pre y hy
  obtain ⟨u, v, h, hmem⟩ := hind hx₀ hy₀ (e.map_adj_iff.mp hadjG)
  exact ⟨u, v, h, by dsimp only [Q]; rw [Walk.edges_map]; exact List.mem_map_of_mem hmem⟩

/-- Transporting `IsInducedSubdivisionWith` along `G₁ ↪g G₂`. -/
theorem IsInducedSubdivisionWith.of_embedding {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {L : Sym2 W → ℕ → Prop} (h : IsInducedSubdivisionWith H G₁ L)
    (e : G₁ ↪g G₂) : IsInducedSubdivisionWith H G₂ L := let ⟨f, hf⟩ := h; ⟨e ∘ f, hf.of_embedding e⟩

/-- Lifting `IsInducedSubdivisionWith` from `G.induce s` to `G`. -/
theorem IsInducedSubdivisionWith.induce {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} {s : Set V} (h : IsInducedSubdivisionWith H (G.induce s) L) :
    IsInducedSubdivisionWith H G L := h.of_embedding (Embedding.induce s)

/-- Host-isomorphism invariance of `IsInducedSubdivisionWith`. -/
theorem Iso.isInducedSubdivisionWith_congr_right {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {L : Sym2 W → ℕ → Prop} (e : G₁ ≃g G₂) :
    IsInducedSubdivisionWith H G₁ L ↔ IsInducedSubdivisionWith H G₂ L :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- Transporting `IsInducedSubdivision` along `G₁ ↪g G₂`. -/
theorem IsInducedSubdivision.of_embedding {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : IsInducedSubdivision H G₁) (e : G₁ ↪g G₂) :
    IsInducedSubdivision H G₂ := IsInducedSubdivisionWith.of_embedding h e

/-- Lifting `IsInducedSubdivision` from `G.induce s` to `G`. -/
theorem IsInducedSubdivision.induce {H : SimpleGraph W} {G : SimpleGraph V} {s : Set V}
    (h : IsInducedSubdivision H (G.induce s)) : IsInducedSubdivision H G :=
  h.of_embedding (Embedding.induce s)

/-- Hereditary closure of `IsInducedSubdivisionFree` along `G₁ ↪g G₂`. -/
theorem IsInducedSubdivisionFree.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (hG₂ : G₂.IsInducedSubdivisionFree H) (e : G₁ ↪g G₂) :
    G₁.IsInducedSubdivisionFree H := fun h ↦ hG₂ (h.of_embedding e)

/-- Hereditary closure of `IsInducedSubdivisionFree` to induced subgraphs. -/
theorem IsInducedSubdivisionFree.induce {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsInducedSubdivisionFree H) (s : Set V) : (G.induce s).IsInducedSubdivisionFree H :=
  hG.of_embedding (Embedding.induce s)

/-- Host-isomorphism invariance of `IsInducedSubdivision`. -/
theorem Iso.isInducedSubdivision_congr_right {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) : IsInducedSubdivision H G₁ ↔ IsInducedSubdivision H G₂ :=
  Iso.isInducedSubdivisionWith_congr_right e

/-- Host-isomorphism invariance of `IsInducedSubdivisionFree`. -/
theorem Iso.isInducedSubdivisionFree_congr_right {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.IsInducedSubdivisionFree H ↔ G₂.IsInducedSubdivisionFree H :=
  (Iso.isInducedSubdivision_congr_right e).not

/-- Transporting `IsBoundedInducedSubdivision` along `G₁ ↪g G₂`. -/
theorem IsBoundedInducedSubdivision.of_embedding {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {p q : ℝ} (h : IsBoundedInducedSubdivision H G₁ p q) (e : G₁ ↪g G₂) :
    IsBoundedInducedSubdivision H G₂ p q := IsInducedSubdivisionWith.of_embedding h e

/-- Lifting `IsBoundedInducedSubdivision` from `G.induce s` to `G`. -/
theorem IsBoundedInducedSubdivision.induce {H : SimpleGraph W} {G : SimpleGraph V} {s : Set V}
    {p q : ℝ} (h : IsBoundedInducedSubdivision H (G.induce s) p q) :
    IsBoundedInducedSubdivision H G p q := h.of_embedding (Embedding.induce s)

/-- Hereditary closure of `IsBoundedInducedSubdivisionFree` along `G₁ ↪g G₂`. -/
theorem IsBoundedInducedSubdivisionFree.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} {p q : ℝ} (hG₂ : G₂.IsBoundedInducedSubdivisionFree H p q) (e : G₁ ↪g G₂) :
    G₁.IsBoundedInducedSubdivisionFree H p q := fun h ↦ hG₂ (h.of_embedding e)

/-- Hereditary closure of `IsBoundedInducedSubdivisionFree` to induced subgraphs. -/
theorem IsBoundedInducedSubdivisionFree.induce {G : SimpleGraph V} {H : SimpleGraph W} {p q : ℝ}
    (hG : G.IsBoundedInducedSubdivisionFree H p q) (s : Set V) :
    (G.induce s).IsBoundedInducedSubdivisionFree H p q := hG.of_embedding (Embedding.induce s)

/-- Host-isomorphism invariance of `IsBoundedInducedSubdivision`. -/
theorem Iso.isBoundedInducedSubdivision_congr_right {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {p q : ℝ} (e : G₁ ≃g G₂) :
    IsBoundedInducedSubdivision H G₁ p q ↔ IsBoundedInducedSubdivision H G₂ p q :=
  Iso.isInducedSubdivisionWith_congr_right e

/-- Host-isomorphism invariance of `IsBoundedInducedSubdivisionFree`. -/
theorem Iso.isBoundedInducedSubdivisionFree_congr_right {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H : SimpleGraph W} {p q : ℝ} (e : G₁ ≃g G₂) :
    G₁.IsBoundedInducedSubdivisionFree H p q ↔ G₂.IsBoundedInducedSubdivisionFree H p q :=
  (Iso.isBoundedInducedSubdivision_congr_right e).not

/-- Transporting `IsRelInducedSubdivision` along `G₁ ↪g G₂`. -/
theorem IsRelInducedSubdivision.of_embedding {H T : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : IsRelInducedSubdivision H T G₁) (e : G₁ ↪g G₂) :
    IsRelInducedSubdivision H T G₂ := IsInducedSubdivisionWith.of_embedding h e

/-- Lifting `IsRelInducedSubdivision` from `G.induce s` to `G`. -/
theorem IsRelInducedSubdivision.induce {H T : SimpleGraph W} {G : SimpleGraph V} {s : Set V}
    (h : IsRelInducedSubdivision H T (G.induce s)) : IsRelInducedSubdivision H T G :=
  h.of_embedding (Embedding.induce s)

/-- Hereditary closure of `IsRelInducedSubdivisionFree` along `G₁ ↪g G₂`. -/
theorem IsRelInducedSubdivisionFree.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H T : SimpleGraph W} (hG₂ : G₂.IsRelInducedSubdivisionFree H T) (e : G₁ ↪g G₂) :
    G₁.IsRelInducedSubdivisionFree H T := fun h ↦ hG₂ (h.of_embedding e)

/-- Hereditary closure of `IsRelInducedSubdivisionFree` to induced subgraphs. -/
theorem IsRelInducedSubdivisionFree.induce {G : SimpleGraph V} {H T : SimpleGraph W}
    (hG : G.IsRelInducedSubdivisionFree H T) (s : Set V) :
    (G.induce s).IsRelInducedSubdivisionFree H T := hG.of_embedding (Embedding.induce s)

/-- Host-isomorphism invariance of `IsRelInducedSubdivision`. -/
theorem Iso.isRelInducedSubdivision_congr_right {H T : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsRelInducedSubdivision H T G₁ ↔ IsRelInducedSubdivision H T G₂ :=
  Iso.isInducedSubdivisionWith_congr_right e

/-- Host-isomorphism invariance of `IsRelInducedSubdivisionFree`. -/
theorem Iso.isRelInducedSubdivisionFree_congr_right {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H T : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.IsRelInducedSubdivisionFree H T ↔ G₂.IsRelInducedSubdivisionFree H T :=
  (Iso.isRelInducedSubdivision_congr_right e).not

end HostTransport

/-! ### 3. Pattern Transport, Copies, Induced Subgraphs, and Transitivity -/

section PatternAndTransitivity

variable {U W W₁ W₂ V : Type*}

/-- Pulling an induced subdivision model back along `c : Copy H₁ H₂` when every extra edge of
`H₂` has forced path length `≥ 2`. -/
theorem IsInducedSubdivisionModelWith.of_copy {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {L : Sym2 W₂ → ℕ → Prop} {f : W₂ → V}
    (hf : IsInducedSubdivisionModelWith H₂ G L f) (c : Copy H₁ H₂)
    (hL : ∀ ⦃u v : W₁⦄, H₂.Adj (c u) (c v) → ¬ H₁.Adj u v →
      ∀ n : ℕ, L s(c u, c v) n → 2 ≤ n) :
    IsInducedSubdivisionModelWith H₁ G (fun e n ↦ L (Sym2.map c e) n) (f ∘ c) := by
  have hf_copy := hf; rcases hf with ⟨hinj, P, hsymm, hpath, hlen, havoid, hdisj, hind⟩
  let Q : ∀ ⦃u v : W₁⦄, H₁.Adj u v → G.Walk (f (c u)) (f (c v)) :=
    fun _ _ h ↦ P (c.toHom.map_adj h)
  refine ⟨hinj.comp c.injective, Q, fun _ _ h ↦ hsymm (c.toHom.map_adj h),
    fun _ _ h ↦ hpath (c.toHom.map_adj h), fun _ _ h ↦ hlen (c.toHom.map_adj h),
    fun _ _ h w hw ↦ (havoid (c.toHom.map_adj h) (c w) hw).imp (c.injective ·) (c.injective ·),
    fun _ _ _ _ h₁ h₂ hne z hz₁ hz₂ ↦ hdisj (c.toHom.map_adj h₁) (c.toHom.map_adj h₂)
      (fun heq ↦ hne (Sym2.map.injective c.injective (by simpa [Sym2.map_mk] using heq)))
      z hz₁ hz₂, fun x y hxQ hyQ hadjG ↦ ?_⟩
  obtain ⟨a, b, hab, hmem⟩ := hind
    (hxQ.elim (fun ⟨w, hw⟩ ↦ .inl ⟨c w, hw⟩)
      fun ⟨u, v, h, h1⟩ ↦ .inr ⟨c u, c v, c.toHom.map_adj h, h1⟩)
    (hyQ.elim (fun ⟨w, hw⟩ ↦ .inl ⟨c w, hw⟩)
      fun ⟨u, v, h, h1⟩ ↦ .inr ⟨c u, c v, c.toHom.map_adj h, h1⟩) hadjG
  have edge_nr : ∀ z ∉ Set.range f, z ∈ (P hab).support →
      (z ∈ Set.range (f ∘ c) ∨ ∃ u v, ∃ h : H₁.Adj u v, z ∈ (Q h).support) →
      ∃ u v, ∃ h : H₁.Adj u v, s(x, y) ∈ (Q h).edges := fun z hzn hz_ab hzQ ↦ by
    obtain ⟨u, v, h, hzQ'⟩ := hzQ.resolve_left fun ⟨w, hw⟩ ↦ hzn ⟨c w, hw⟩
    have hs : s(c u, c v) = s(a, b) := by
      by_contra hne'
      obtain ⟨_, h'⟩ := hdisj (c.toHom.map_adj h) hab hne' z hzQ' hz_ab
      rcases h' with rfl | rfl <;> exact hzn ⟨_, rfl⟩
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, h, hmem⟩
    · refine ⟨u, v, h, ?_⟩
      rw [show Q h = (P hab).reverse from hsymm hab, Walk.edges_reverse, List.mem_reverse]
      exact hmem
  by_cases hxr : x ∈ Set.range f
  swap; · exact edge_nr x hxr ((P hab).fst_mem_support_of_mem_edges hmem) hxQ
  by_cases hyr : y ∈ Set.range f
  swap; · exact edge_nr y hyr ((P hab).snd_mem_support_of_mem_edges hmem) hyQ
  have lift_v : ∀ z ∈ Set.range f,
      (z ∈ Set.range (f ∘ c) ∨ ∃ u v, ∃ h : H₁.Adj u v, z ∈ (Q h).support) →
      ∃ u : W₁, z = f (c u) := by
    rintro z ⟨w, rfl⟩ (⟨u, hwu⟩ | ⟨u, v, h, hz⟩); exacts [⟨u, hwu.symm⟩,
      (havoid (c.toHom.map_adj h) w hz).elim (· ▸ ⟨u, rfl⟩) (· ▸ ⟨v, rfl⟩)]
  obtain ⟨u, rfl⟩ := lift_v x hxr hxQ; obtain ⟨v, rfl⟩ := lift_v y hyr hyQ
  have huv_ne : u ≠ v := fun heq ↦ hadjG.ne (by rw [heq])
  rcases havoid hab (c u) ((P hab).fst_mem_support_of_mem_edges hmem) with hua | hub <;>
    rcases havoid hab (c v) ((P hab).snd_mem_support_of_mem_edges hmem) with hva | hvb
  · exact absurd (c.injective (hua.trans hva.symm)) huv_ne
  · obtain rfl := hua.symm; obtain rfl := hvb.symm
    exact ⟨u, v, by by_contra hn; exact hf_copy.not_adj_of_two_le_length hab (hL hab hn) hadjG,
      hmem⟩
  · obtain rfl := hub.symm; obtain rfl := hva.symm
    have h1 : H₁.Adj u v := by
      by_contra hn; exact hf_copy.not_adj_of_two_le_length hab.symm
        (fun n hn' ↦ hL hab.symm hn n (by simpa [Sym2.eq_swap] using hn')) hadjG
    refine ⟨u, v, h1, ?_⟩
    rw [show Q h1 = (P hab).reverse from hsymm hab, Walk.edges_reverse, List.mem_reverse]
    exact hmem
  · exact absurd (c.injective (hub.trans hvb.symm)) huv_ne

/-- Pulling `IsInducedSubdivisionWith` back along `c : Copy H₁ H₂` when extra edges force `≥ 2`. -/
theorem IsInducedSubdivisionWith.of_copy {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {L : Sym2 W₂ → ℕ → Prop} (h : IsInducedSubdivisionWith H₂ G L)
    (c : Copy H₁ H₂) (hL : ∀ ⦃u v : W₁⦄, H₂.Adj (c u) (c v) → ¬ H₁.Adj u v →
      ∀ n : ℕ, L s(c u, c v) n → 2 ≤ n) :
    IsInducedSubdivisionWith H₁ G (fun e n ↦ L (Sym2.map c e) n) :=
  let ⟨f, hf⟩ := h; ⟨f ∘ c, hf.of_copy c hL⟩

/-- Pulling `IsBoundedInducedSubdivision` back along `c : Copy H₁ H₂` whenever `2 ≤ p`. -/
theorem IsBoundedInducedSubdivision.of_copy {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {p q : ℝ} (h : IsBoundedInducedSubdivision H₂ G p q) (c : Copy H₁ H₂)
    (hp : 2 ≤ p) : IsBoundedInducedSubdivision H₁ G p q :=
  IsInducedSubdivisionWith.of_copy h c fun _ _ _ _ _ hn ↦ by exact_mod_cast hp.trans hn.1

/-- Pushing `IsBoundedInducedSubdivisionFree` forward along `c : Copy H₁ H₂` when `2 ≤ p`. -/
theorem IsBoundedInducedSubdivisionFree.of_copy {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {p q : ℝ} (h : G.IsBoundedInducedSubdivisionFree H₁ p q)
    (c : Copy H₁ H₂) (hp : 2 ≤ p) : G.IsBoundedInducedSubdivisionFree H₂ p q :=
  fun h₂ ↦ h (h₂.of_copy c hp)

/-- Pulling an induced subdivision model back along `e : H₁ ↪g H₂`. -/
theorem IsInducedSubdivisionModelWith.of_embedding_graph {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {L : Sym2 W₂ → ℕ → Prop} {f : W₂ → V}
    (hf : IsInducedSubdivisionModelWith H₂ G L f) (e : H₁ ↪g H₂) :
    IsInducedSubdivisionModelWith H₁ G (fun e₁ n ↦ L (Sym2.map e e₁) n) (f ∘ e) :=
  hf.of_copy e.toCopy fun _ _ hadj₂ hnot₁ ↦ False.elim (hnot₁ (e.map_adj_iff.mp hadj₂))

/-- Pulling `IsInducedSubdivisionWith` back along `e : H₁ ↪g H₂`. -/
theorem IsInducedSubdivisionWith.of_embedding_graph {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {L : Sym2 W₂ → ℕ → Prop} (h : IsInducedSubdivisionWith H₂ G L)
    (e : H₁ ↪g H₂) : IsInducedSubdivisionWith H₁ G (fun e₁ n ↦ L (Sym2.map e e₁) n) :=
  let ⟨f, hf⟩ := h; ⟨f ∘ e, hf.of_embedding_graph e⟩

/-- Pulling `IsInducedSubdivision` back along `e : H₁ ↪g H₂`. -/
theorem IsInducedSubdivision.of_embedding_graph {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (h : IsInducedSubdivision H₂ G) (e : H₁ ↪g H₂) :
    IsInducedSubdivision H₁ G := IsInducedSubdivisionWith.of_embedding_graph h e

/-- Monotonicity of `IsInducedSubdivision` under `⊴` in the pattern graph. -/
theorem IsInducedSubdivision.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (h₁₂ : H₁ ⊴ H₂) (h : IsInducedSubdivision H₂ G) :
    IsInducedSubdivision H₁ G := let ⟨e⟩ := h₁₂; h.of_embedding_graph e

/-- Monotonicity of `IsInducedSubdivisionFree` under `⊴` in the pattern graph. -/
theorem IsInducedSubdivisionFree.mono_right {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hG : G.IsInducedSubdivisionFree H₁) (h : H₁ ⊴ H₂) :
    G.IsInducedSubdivisionFree H₂ := fun h₂ ↦ hG (h₂.mono_left h)

/-- Pulling `IsBoundedInducedSubdivision` back along `e : H₁ ↪g H₂`. -/
theorem IsBoundedInducedSubdivision.of_embedding_graph {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {p q : ℝ}
    (h : IsBoundedInducedSubdivision H₂ G p q) (e : H₁ ↪g H₂) :
    IsBoundedInducedSubdivision H₁ G p q := IsInducedSubdivisionWith.of_embedding_graph h e

/-- Monotonicity of `IsBoundedInducedSubdivision` under `⊴` in the pattern graph. -/
theorem IsBoundedInducedSubdivision.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {p q : ℝ} (h₁₂ : H₁ ⊴ H₂) (h : IsBoundedInducedSubdivision H₂ G p q) :
    IsBoundedInducedSubdivision H₁ G p q := let ⟨e⟩ := h₁₂; h.of_embedding_graph e

/-- Monotonicity of `IsBoundedInducedSubdivisionFree` under `⊴` in the pattern graph. -/
theorem IsBoundedInducedSubdivisionFree.mono_right {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {p q : ℝ} (hG : G.IsBoundedInducedSubdivisionFree H₁ p q)
    (h : H₁ ⊴ H₂) : G.IsBoundedInducedSubdivisionFree H₂ p q := fun h₂ ↦ hG (h₂.mono_left h)

/-- Pulling `IsRelInducedSubdivision` back along `e : H₁ ↪g H₂`. -/
theorem IsRelInducedSubdivision.of_embedding_graph {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {T : SimpleGraph W₂} {G : SimpleGraph V} (h : IsRelInducedSubdivision H₂ T G)
    (e : H₁ ↪g H₂) : IsRelInducedSubdivision H₁ (T.comap e) G :=
  IsInducedSubdivisionWith.mono_len (IsInducedSubdivisionWith.of_embedding_graph h e)
    fun e₁ _ hn he₁ ↦ hn <| by induction e₁ using Sym2.ind with | _ u v => exact he₁

/-- Pattern-isomorphism invariance of `IsInducedSubdivision`. -/
theorem Iso.isInducedSubdivision_congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) : IsInducedSubdivision H₁ G ↔ IsInducedSubdivision H₂ G :=
  ⟨fun h ↦ h.of_embedding_graph e.symm.toEmbedding, fun h ↦ h.of_embedding_graph e.toEmbedding⟩

/-- Pattern-isomorphism invariance of `IsInducedSubdivisionFree`. -/
theorem Iso.isInducedSubdivisionFree_congr_left {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.IsInducedSubdivisionFree H₁ ↔ G.IsInducedSubdivisionFree H₂ :=
  (Iso.isInducedSubdivision_congr_left e).not

/-- Pattern-isomorphism invariance of `IsBoundedInducedSubdivision`. -/
theorem Iso.isBoundedInducedSubdivision_congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} {p q : ℝ} (e : H₁ ≃g H₂) :
    IsBoundedInducedSubdivision H₁ G p q ↔ IsBoundedInducedSubdivision H₂ G p q :=
  ⟨fun h ↦ h.of_embedding_graph e.symm.toEmbedding, fun h ↦ h.of_embedding_graph e.toEmbedding⟩

/-- Pattern-isomorphism invariance of `IsBoundedInducedSubdivisionFree`. -/
theorem Iso.isBoundedInducedSubdivisionFree_congr_left {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {p q : ℝ} (e : H₁ ≃g H₂) :
    G.IsBoundedInducedSubdivisionFree H₁ p q ↔ G.IsBoundedInducedSubdivisionFree H₂ p q :=
  (Iso.isBoundedInducedSubdivision_congr_left e).not

/-- Pattern-isomorphism invariance of `IsRelInducedSubdivision`. -/
theorem Iso.isRelInducedSubdivision_congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂)
    (hT : ∀ u v : W₁, T₁.Adj u v ↔ T₂.Adj (e u) (e v)) :
    IsRelInducedSubdivision H₁ T₁ G ↔ IsRelInducedSubdivision H₂ T₂ G := by
  have hT₁ : T₂.comap e.toEmbedding = T₁ := by ext u v; exact (hT u v).symm
  have hT₂ : T₁.comap e.symm.toEmbedding = T₂ := by ext u v; simpa using hT (e.symm u) (e.symm v)
  exact ⟨fun h ↦ by simpa only [hT₂] using h.of_embedding_graph e.symm.toEmbedding,
    fun h ↦ by simpa only [hT₁] using h.of_embedding_graph e.toEmbedding⟩

/-- Pattern-isomorphism invariance of `IsRelInducedSubdivisionFree`. -/
theorem Iso.isRelInducedSubdivisionFree_congr_left {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (e : H₁ ≃g H₂)
    (hT : ∀ u v : W₁, T₁.Adj u v ↔ T₂.Adj (e u) (e v)) :
    G.IsRelInducedSubdivisionFree H₁ T₁ ↔ G.IsRelInducedSubdivisionFree H₂ T₂ :=
  (Iso.isRelInducedSubdivision_congr_left e hT).not

/-- Every induced embedding `e : H ↪g G` gives an induced subdivision model if `L` accepts `1`. -/
theorem Embedding.isInducedSubdivisionModelWith {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} (e : H ↪g G) (hL : ∀ ⦃u v : W⦄, H.Adj u v → L s(u, v) 1) :
    IsInducedSubdivisionModelWith H G L e := by
  let P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (e u) (e v) := fun _ _ h ↦ (e.toHom.map_adj h).toWalk
  have supp_mem : ∀ {u v : W} (h : H.Adj u v) {z : V},
      z ∈ (e.toHom.map_adj h).toWalk.support → z = e u ∨ z = e v := fun {u v} h {z} hz ↦ by
    rw [Adj.support_toWalk] at hz; simpa using hz
  refine ⟨e.injective, P, fun _ _ _ ↦ by simp [P], fun _ _ h ↦ (e.toHom.map_adj h).isPath_toWalk,
    fun _ _ h ↦ hL h, fun _ _ h _ hw ↦ (supp_mem h hw).imp (e.injective ·) (e.injective ·),
    fun _ _ _ _ h₁ h₂ _ _ ha hb ↦ ⟨supp_mem h₁ ha, supp_mem h₂ hb⟩, fun x y hx hy hadjG ↦ ?_⟩
  have in_r : ∀ z, (z ∈ Set.range e ∨ ∃ u v, ∃ h : H.Adj u v, z ∈ (P h).support) →
      z ∈ Set.range e := fun z hz ↦ hz.elim id
    fun ⟨u, v, h, hz⟩ ↦ (supp_mem h hz).elim (· ▸ ⟨u, rfl⟩) (· ▸ ⟨v, rfl⟩)
  obtain ⟨u, rfl⟩ := in_r x hx; obtain ⟨v, rfl⟩ := in_r y hy
  exact ⟨u, v, e.map_adj_iff.mp hadjG, by simp [P]⟩

/-- Every induced embedding `e : H ↪g G` yields `IsInducedSubdivisionWith`. -/
theorem Embedding.isInducedSubdivisionWith {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} (e : H ↪g G) (hL : ∀ ⦃u v : W⦄, H.Adj u v → L s(u, v) 1) :
    IsInducedSubdivisionWith H G L := ⟨e, e.isInducedSubdivisionModelWith hL⟩

/-- `H ⊴ G` implies `IsInducedSubdivisionWith` whenever `L` accepts length `1`. -/
theorem IsIndContained.isInducedSubdivisionWith {H : SimpleGraph W} {G : SimpleGraph V}
    {L : Sym2 W → ℕ → Prop} (h : H ⊴ G) (hL : ∀ ⦃u v : W⦄, H.Adj u v → L s(u, v) 1) :
    IsInducedSubdivisionWith H G L := let ⟨e⟩ := h; e.isInducedSubdivisionWith hL

/-- Every induced embedding `e : H ↪g G` exhibits `H` as an induced subdivision of `G`. -/
theorem Embedding.isInducedSubdivision {H : SimpleGraph W} {G : SimpleGraph V} (e : H ↪g G) :
    IsInducedSubdivision H G := e.isInducedSubdivisionWith fun _ _ _ ↦ trivial

/-- Induced containment `H ⊴ G` implies `IsInducedSubdivision H G`. -/
theorem IsIndContained.isInducedSubdivision {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊴ G) :
    IsInducedSubdivision H G := let ⟨e⟩ := h; e.isInducedSubdivision

/-- Reflexivity of `SimpleGraph.IsInducedSubdivision`. -/
@[refl] theorem IsInducedSubdivision.refl (G : SimpleGraph V) : IsInducedSubdivision G G :=
  Embedding.refl.isInducedSubdivision

/-- Any empty-vertex pattern embeds as a constrained induced subdivision of any graph `G`. -/
theorem IsInducedSubdivisionWith.of_isEmpty [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V)
    (L : Sym2 W → ℕ → Prop) : IsInducedSubdivisionWith H G L :=
  ⟨isEmptyElim, isEmptyElim, fun {u} ↦ isEmptyElim u, fun {u} ↦ isEmptyElim u,
    fun {u} ↦ isEmptyElim u, fun {u} ↦ isEmptyElim u, fun {u} ↦ isEmptyElim u,
    fun {u₁} ↦ isEmptyElim u₁, fun _ _ hx _ _ ↦ hx.elim (fun ⟨w, _⟩ ↦ isEmptyElim w)
      fun ⟨u, _⟩ ↦ isEmptyElim u⟩

/-- Any subsingleton-vertex pattern embeds as a constrained induced subdivision (`Nonempty V`). -/
theorem IsInducedSubdivisionWith.of_subsingleton [Subsingleton W] [Nonempty V]
    (H : SimpleGraph W) (G : SimpleGraph V) (L : Sym2 W → ℕ → Prop) :
    IsInducedSubdivisionWith H G L := by
  let v₀ : V := Classical.arbitrary V
  have na : ∀ {u v : W}, H.Adj u v → False := fun h ↦ h.ne (Subsingleton.elim _ _)
  refine ⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ h ↦ (na h).elim,
    fun _ _ h ↦ (na h).elim, fun _ _ h ↦ (na h).elim, fun _ _ h ↦ (na h).elim,
    fun _ _ h ↦ (na h).elim, fun _ _ _ _ h ↦ (na h).elim, ?_⟩
  rintro _ _ (⟨u, rfl⟩ | ⟨_, _, h, _⟩) (⟨v, rfl⟩ | ⟨_, _, h, _⟩) hadj
  exacts [absurd rfl hadj.ne, (na h).elim, (na h).elim, (na h).elim]

/-- Any subsingleton-vertex pattern embeds as an induced subdivision when `Nonempty V`. -/
theorem IsInducedSubdivision.of_subsingleton [Subsingleton W] [Nonempty V]
    (H : SimpleGraph W) (G : SimpleGraph V) : IsInducedSubdivision H G :=
  IsInducedSubdivisionWith.of_subsingleton H G _

/-- Any subsingleton-vertex pattern embeds as a `(p, q)`-bounded induced subdivision. -/
theorem IsBoundedInducedSubdivision.of_subsingleton [Subsingleton W] [Nonempty V]
    (H : SimpleGraph W) (G : SimpleGraph V) (p q : ℝ) : IsBoundedInducedSubdivision H G p q :=
  IsInducedSubdivisionWith.of_subsingleton H G _

/-- Every induced embedding `e : H ↪g G` yields `IsRelInducedSubdivision H T G`. -/
theorem Embedding.isRelInducedSubdivision {H T : SimpleGraph W} {G : SimpleGraph V}
    (e : H ↪g G) : IsRelInducedSubdivision H T G := e.isInducedSubdivisionWith fun _ _ _ _ ↦ rfl

/-- `H ⊴ G` implies `IsRelInducedSubdivision H T G`. -/
theorem IsIndContained.isRelInducedSubdivision {H T : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊴ G) : IsRelInducedSubdivision H T G := let ⟨e⟩ := h; e.isRelInducedSubdivision

/-- Reflexivity of `SimpleGraph.IsRelInducedSubdivision`. -/
theorem IsRelInducedSubdivision.refl (G T : SimpleGraph V) : IsRelInducedSubdivision G T G :=
  Embedding.refl.isRelInducedSubdivision

/-- Every induced embedding `e : H ↪g G` yields `IsBoundedInducedSubdivision` when `p ≤ 1 ≤ q`. -/
theorem Embedding.isBoundedInducedSubdivision {H : SimpleGraph W} {G : SimpleGraph V}
    {p q : ℝ} (e : H ↪g G) (hp : p ≤ 1) (hq : 1 ≤ q) : IsBoundedInducedSubdivision H G p q :=
  e.isInducedSubdivisionWith fun _ _ _ ↦ ⟨by simpa using hp, by simpa using hq⟩

/-- `H ⊴ G` implies `IsBoundedInducedSubdivision` when `p ≤ 1 ≤ q`. -/
theorem IsIndContained.isBoundedInducedSubdivision {H : SimpleGraph W} {G : SimpleGraph V}
    {p q : ℝ} (h : H ⊴ G) (hp : p ≤ 1) (hq : 1 ≤ q) : IsBoundedInducedSubdivision H G p q :=
  let ⟨e⟩ := h; e.isBoundedInducedSubdivision hp hq

/-- Reflexivity of `SimpleGraph.IsBoundedInducedSubdivision` for `p ≤ 1 ≤ q`. -/
theorem IsBoundedInducedSubdivision.refl (G : SimpleGraph V) {p q : ℝ} (hp : p ≤ 1) (hq : 1 ≤ q) :
    IsBoundedInducedSubdivision G G p q := Embedding.refl.isBoundedInducedSubdivision hp hq

private def expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) :
    ∀ {u v : W}, H.Walk u v → G.Walk (g u) (g v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (Q h).append (expandWalk Q p)

private lemma expandWalk_append {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) : ∀ {u v w : W} (p : H.Walk u v)
      (q : H.Walk v w), expandWalk Q (p.append q) = (expandWalk Q p).append (expandWalk Q q)
  | _, _, _, .nil, _ => by simp [expandWalk]
  | _, _, _, .cons h p, q => by simp [expandWalk, expandWalk_append Q p q, Walk.append_assoc]

private lemma expandWalk_reverse {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v), expandWalk Q p.reverse = (expandWalk Q p).reverse
  | _, _, .nil => by simp [expandWalk]
  | _, _, .cons h p => by
    rw [Walk.reverse_cons, expandWalk_append, expandWalk, expandWalk, Walk.append_nil,
      hQ_symm h, expandWalk_reverse hQ_symm p, ← Walk.reverse_append, expandWalk]

private lemma mem_support_expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v) {z : V}, z ∈ (expandWalk Q p).support ↔
      z = g u ∨ ∃ (a b : W) (hab : H.Adj a b), s(a, b) ∈ p.edges ∧ z ∈ (Q hab).support
  | _, _, .nil, _ => by simp [expandWalk]
  | _, _, .cons (u := u) (v := w) h p, z => by
    rw [expandWalk, Walk.mem_support_append_iff, mem_support_expandWalk hQ_symm p, Walk.edges_cons]
    refine ⟨fun hz ↦ hz.elim (fun h1 ↦ .inr ⟨u, w, h, List.mem_cons_self, h1⟩) fun h2 ↦ h2.elim
        (· ▸ .inr ⟨u, w, h, List.mem_cons_self, (Q h).end_mem_support⟩)
        fun ⟨a, b, hab, he, hz⟩ ↦ .inr ⟨a, b, hab, List.mem_cons_of_mem _ he, hz⟩, ?_⟩
    rintro (rfl | ⟨a, b, hab, he, hz⟩); · exact .inl (Q h).start_mem_support
    rcases List.mem_cons.mp he with heq | he'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl hz,
        .inl (by rwa [hQ_symm h, Walk.support_reverse, List.mem_reverse] at hz)]
    · exact .inr (.inr ⟨a, b, hab, he', hz⟩)

private lemma mem_edges_expandWalk_of_mem {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse) :
    ∀ {u v : W} (p : H.Walk u v) {a b : W} (hab : H.Adj a b),
      s(a, b) ∈ p.edges → ∀ {e : Sym2 V}, e ∈ (Q hab).edges → e ∈ (expandWalk Q p).edges
  | _, _, .nil, _, _, _, he, _, _ => by simp at he
  | _, _, .cons _ p, a, b, hab, he, e, heQ => by
    rw [expandWalk, Walk.edges_append, List.mem_append]; rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hp
    · left; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [heQ, by rwa [hQ_symm _, Walk.edges_reverse, List.mem_reverse] at heQ]
    · exact .inr (mem_edges_expandWalk_of_mem hQ_symm p hab hp heQ)

private lemma length_expandWalk_nodup {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)) : ∀ {u v : W} (p : H.Walk u v),
      ∃ pairs : List (Sym2 W × ℕ), pairs.map Prod.fst = p.edges ∧ pairs.length = p.length ∧
        (pairs.map Prod.snd).sum = (expandWalk Q p).length ∧
        ∀ x ∈ pairs, ∃ (a b : W) (hab : H.Adj a b), x = (s(a, b), (Q hab).length)
  | _, _, .nil => ⟨[], rfl, rfl, by simp [expandWalk], fun _ h ↦ by simp at h⟩
  | u, _, .cons (v := w) h p => by
    obtain ⟨pairs, hfst, hlen, hsum, hmem⟩ := length_expandWalk_nodup Q p
    refine ⟨(s(u, w), (Q h).length) :: pairs, by simp [hfst], by simp [hlen],
      by simp [expandWalk, hsum], fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun e ↦ ⟨u, w, h, e⟩) (hmem x)⟩

private lemma isPath_expandWalk {H : SimpleGraph W} {G : SimpleGraph V} {g : W → V}
    (hg : Function.Injective g) {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse)
    (hQ_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (Q h).IsPath)
    (hQ_disj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (Q h₁).support, z ∈ (Q h₂).support → (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂)) :
    ∀ {u v : W} {p : H.Walk u v}, p.IsPath → (expandWalk Q p).IsPath
  | _, _, .nil, _ => by simp [expandWalk]
  | _, _, .cons (u := u) (v := w) h p, hp => by
    rw [Walk.cons_isPath_iff] at hp; rw [expandWalk, Walk.isPath_append']
    refine ⟨(hQ_path h).dropLast, isPath_expandWalk hg hQ_symm hQ_path hQ_disj hp.1,
      fun z h₁ h₂ ↦ ?_⟩
    have hnodup := (hQ_path h).support_nodup
    have hconc : (Q h).support.dropLast ++ [g w] = (Q h).support := by simp
    rw [← hconc, List.nodup_append'] at hnodup
    have hz_ne : z ≠ g w := fun hzw ↦ hnodup.2.2 h₁ (hzw ▸ List.mem_singleton.mpr rfl)
    rw [mem_support_expandWalk hQ_symm p] at h₂
    rcases h₂ with rfl | ⟨a, b, hab, he, h₂s⟩; · exact hz_ne rfl
    have hne : s(u, w) ≠ s(a, b) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hp.2 (p.fst_mem_support_of_mem_edges he), hp.2 (p.snd_mem_support_of_mem_edges he)]
    obtain ⟨hz_uw, hz_ab⟩ := hQ_disj h hab hne z (List.mem_of_mem_dropLast h₁) h₂s
    have hz_eq := hz_uw.resolve_right hz_ne
    rcases hz_ab with hza | hzb
    exacts [hp.2 (hg (hz_eq.symm.trans hza) ▸ p.fst_mem_support_of_mem_edges he),
      hp.2 (hg (hz_eq.symm.trans hzb) ▸ p.snd_mem_support_of_mem_edges he)]

private lemma isInducedSubdivisionModelWith_expandWalk {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {L₃ : Sym2 U → ℕ → Prop} {f : U → W} {g : W → V}
    (hf_inj : Function.Injective f) (hg_inj : Function.Injective g)
    {P : ∀ ⦃u v : U⦄, F.Adj u v → H.Walk (f u) (f v)}
    (hP_symm : ∀ ⦃u v : U⦄ (h : F.Adj u v), P h.symm = (P h).reverse)
    (hP_path : ∀ ⦃u v : U⦄ (h : F.Adj u v), (P h).IsPath)
    (hP_avoid : ∀ ⦃u v : U⦄ (h : F.Adj u v) (w : U), f w ∈ (P h).support → w = u ∨ w = v)
    (hP_disj : ∀ ⦃u₁ v₁ u₂ v₂ : U⦄ (h₁ : F.Adj u₁ v₁) (h₂ : F.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (P h₁).support, z ∈ (P h₂).support → (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
    (hP_ind : ∀ ⦃x y : W⦄, (x ∈ Set.range f ∨ ∃ u v, ∃ h : F.Adj u v, x ∈ (P h).support) →
      (y ∈ Set.range f ∨ ∃ u v, ∃ h : F.Adj u v, y ∈ (P h).support) →
      H.Adj x y → ∃ u v, ∃ h : F.Adj u v, s(x, y) ∈ (P h).edges)
    {Q : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (g u) (g v)}
    (hQ_symm : ∀ ⦃u v : W⦄ (h : H.Adj u v), Q h.symm = (Q h).reverse)
    (hQ_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (Q h).IsPath)
    (hQ_avoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), g w ∈ (Q h).support → w = u ∨ w = v)
    (hQ_disj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z ∈ (Q h₁).support, z ∈ (Q h₂).support → (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂))
    (hQ_ind : ∀ ⦃x y : V⦄, (x ∈ Set.range g ∨ ∃ u v, ∃ h : H.Adj u v, x ∈ (Q h).support) →
      (y ∈ Set.range g ∨ ∃ u v, ∃ h : H.Adj u v, y ∈ (Q h).support) →
      G.Adj x y → ∃ u v, ∃ h : H.Adj u v, s(x, y) ∈ (Q h).edges)
    (hR_len : ∀ ⦃u v : U⦄ (h : F.Adj u v), L₃ s(u, v) (expandWalk Q (P h)).length) :
    IsInducedSubdivisionModelWith F G L₃ (g ∘ f) := by
  let R : ∀ ⦃u v : U⦄, F.Adj u v → G.Walk (g (f u)) (g (f v)) := fun _ _ h ↦ expandWalk Q (P h)
  have fw_mem : ∀ ⦃u v : U⦄ (h : F.Adj u v) ⦃a b : W⦄ (hab : H.Adj a b), s(a, b) ∈ (P h).edges →
      ∀ x : U, g (f x) ∈ (Q hab).support → x = u ∨ x = v := fun _ _ h _ _ hab hed x hx ↦
    hP_avoid h x ((hQ_avoid hab (f x) hx).elim (· ▸ (P h).fst_mem_support_of_mem_edges hed)
      (· ▸ (P h).snd_mem_support_of_mem_edges hed))
  refine ⟨hg_inj.comp hf_inj, R, fun _ _ h ↦ by simp [R, hP_symm h, expandWalk_reverse hQ_symm],
    fun _ _ h ↦ isPath_expandWalk hg_inj hQ_symm hQ_path hQ_disj (hP_path h), hR_len,
    fun u v h x hx ↦ by
      dsimp only [R] at hx; rw [mem_support_expandWalk hQ_symm] at hx
      exact hx.elim (fun e ↦ .inl (hf_inj (hg_inj e)))
        fun ⟨_, _, hab, he, hm⟩ ↦ fw_mem h hab he x hm,
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_, fun x y hxR hyR hadjG ↦ ?_⟩
  · dsimp only [R] at hz₁ hz₂; rw [mem_support_expandWalk hQ_symm] at hz₁ hz₂
    rcases hz₁ with rfl | ⟨a₁, b₁, hab₁, he₁, hz₁_Q⟩
    · rcases hz₂ with heq | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩; exacts [⟨.inl rfl, .inl heq⟩,
        ⟨.inl rfl, (fw_mem h₂ hab₂ he₂ u₁ hz₂_Q).imp (congrArg (g ∘ f)) (congrArg (g ∘ f))⟩]
    · rcases hz₂ with rfl | ⟨a₂, b₂, hab₂, he₂, hz₂_Q⟩
      · exact ⟨(fw_mem h₁ hab₁ he₁ u₂ hz₁_Q).imp (congrArg (g ∘ f)) (congrArg (g ∘ f)), .inl rfl⟩
      have hedge_ne : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ by
        obtain ⟨ha₁, ha₂⟩ := hP_disj h₁ h₂ hne a₁ ((P h₁).fst_mem_support_of_mem_edges he₁)
          ((P h₂).fst_mem_support_of_mem_edges (heq ▸ he₂))
        obtain ⟨hb₁, hb₂⟩ := hP_disj h₁ h₂ hne b₁ ((P h₁).snd_mem_support_of_mem_edges he₁)
          ((P h₂).snd_mem_support_of_mem_edges (heq ▸ he₂))
        have sym_eq : ∀ {u v : U}, (a₁ = f u ∨ a₁ = f v) → (b₁ = f u ∨ b₁ = f v) →
            s(a₁, b₁) = s(f u, f v) := fun {u v} ha hb ↦ by
          rcases ha with rfl | rfl <;> rcases hb with h | h
          exacts [absurd h.symm hab₁.ne, by rw [h], by rw [h, Sym2.eq_swap], absurd h.symm hab₁.ne]
        rcases Sym2.eq_iff.mp ((sym_eq ha₁ hb₁).symm.trans (sym_eq ha₂ hb₂)) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [hne (by rw [hf_inj h1, hf_inj h2]),
          hne (by rw [hf_inj h1, hf_inj h2, Sym2.eq_swap])]
      obtain ⟨hz₁, hz₂⟩ := hQ_disj hab₁ hab₂ hedge_ne z hz₁_Q hz₂_Q
      have toP₂ : ∀ {w : W}, g w = g a₂ ∨ g w = g b₂ → w ∈ (P h₂).support := fun h ↦ h.elim
        (fun e ↦ hg_inj e ▸ (P h₂).fst_mem_support_of_mem_edges he₂)
        (fun e ↦ hg_inj e ▸ (P h₂).snd_mem_support_of_mem_edges he₂)
      obtain ⟨w, rfl, hw₁, hw₂⟩ : ∃ w : W, z = g w ∧ w ∈ (P h₁).support ∧ w ∈ (P h₂).support := by
        rcases hz₁ with rfl | rfl; exacts [⟨a₁, rfl, (P h₁).fst_mem_support_of_mem_edges he₁,
          toP₂ hz₂⟩, ⟨b₁, rfl, (P h₁).snd_mem_support_of_mem_edges he₁, toP₂ hz₂⟩]
      obtain ⟨he1, he2⟩ := hP_disj h₁ h₂ hne w hw₁ hw₂
      exact ⟨he1.imp (congrArg g) (congrArg g), he2.imp (congrArg g) (congrArg g)⟩
  · have toQ : ∀ z, (z ∈ Set.range (g ∘ f) ∨ ∃ u v, ∃ h : F.Adj u v, z ∈ (R h).support) →
        (z ∈ Set.range g ∨ ∃ a b, ∃ hab : H.Adj a b, z ∈ (Q hab).support) := fun z hz ↦ hz.elim
      (fun ⟨w, hw⟩ ↦ .inl ⟨f w, hw⟩) fun ⟨u, v, h, hz⟩ ↦ by
        dsimp only [R] at hz; rw [mem_support_expandWalk hQ_symm] at hz
        exact hz.elim (· ▸ .inl ⟨f u, rfl⟩) fun ⟨a, b, hab, _, hzQ⟩ ↦ .inr ⟨a, b, hab, hzQ⟩
    obtain ⟨a, b, hab, hmem⟩ := hQ_ind (toQ x hxR) (toQ y hyR) hadjG
    have mem_nr : ∀ z ∈ (Q hab).support, z ∉ Set.range g → (z ∈ Set.range (g ∘ f) ∨
        ∃ u v, ∃ h : F.Adj u v, z ∈ (R h).support) →
        ∃ u v, ∃ h : F.Adj u v, s(a, b) ∈ (P h).edges := fun z hzQ hzn hzR ↦ by
      obtain ⟨u, v, h, hzR'⟩ := hzR.resolve_left fun ⟨w, hw⟩ ↦ hzn ⟨f w, hw⟩
      dsimp only [R] at hzR'; rw [mem_support_expandWalk hQ_symm] at hzR'
      rcases hzR' with rfl | ⟨a', b', hab', hed, hzQ'⟩; · exact absurd ⟨f u, rfl⟩ hzn
      have hs : s(a', b') = s(a, b) := by
        by_contra hne; obtain ⟨_, h_ab⟩ := hQ_disj hab' hab hne z hzQ' hzQ
        rcases h_ab with rfl | rfl <;> exact hzn ⟨_, rfl⟩
      exact ⟨u, v, h, hs ▸ hed⟩
    by_cases hx_g : x ∈ Set.range g
    swap; · obtain ⟨u, v, h, hed⟩ := mem_nr x ((Q hab).fst_mem_support_of_mem_edges hmem) hx_g hxR
            exact ⟨u, v, h, mem_edges_expandWalk_of_mem hQ_symm (P h) hab hed hmem⟩
    by_cases hy_g : y ∈ Set.range g
    swap; · obtain ⟨u, v, h, hed⟩ := mem_nr y ((Q hab).snd_mem_support_of_mem_edges hmem) hy_g hyR
            exact ⟨u, v, h, mem_edges_expandWalk_of_mem hQ_symm (P h) hab hed hmem⟩
    have lift_g : ∀ z ∈ Set.range g, (z ∈ Set.range (g ∘ f) ∨
        ∃ u v, ∃ h : F.Adj u v, z ∈ (R h).support) → ∃ w₀, z = g w₀ ∧
        (w₀ ∈ Set.range f ∨ ∃ u v, ∃ h : F.Adj u v, w₀ ∈ (P h).support) := by
      rintro z ⟨w₀, rfl⟩ (⟨w, hw⟩ | ⟨u, v, h, hz⟩); exacts [⟨w₀, rfl, .inl ⟨w, hg_inj hw⟩⟩, by
        dsimp only [R] at hz; rw [mem_support_expandWalk hQ_symm] at hz
        rcases hz with hz_eq | ⟨a', b', hab', hed, hzQ'⟩
        exacts [⟨w₀, rfl, .inl ⟨u, (hg_inj hz_eq).symm⟩⟩,
          ⟨w₀, rfl, .inr ⟨u, v, h, (hQ_avoid hab' w₀ hzQ').elim
            (· ▸ (P h).fst_mem_support_of_mem_edges hed)
            (· ▸ (P h).snd_mem_support_of_mem_edges hed)⟩⟩]]
    obtain ⟨a₀, rfl, ha₀⟩ := lift_g x hx_g hxR; obtain ⟨b₀, rfl, hb₀⟩ := lift_g y hy_g hyR
    have hne₀ : a₀ ≠ b₀ := fun heq ↦ hadjG.ne (by rw [heq])
    rcases hQ_avoid hab a₀ ((Q hab).fst_mem_support_of_mem_edges hmem) with rfl | rfl <;>
      rcases hQ_avoid hab b₀ ((Q hab).snd_mem_support_of_mem_edges hmem) with rfl | rfl
    · exact absurd rfl hne₀
    · obtain ⟨u, v, h, hed⟩ := hP_ind ha₀ hb₀ hab
      exact ⟨u, v, h, mem_edges_expandWalk_of_mem hQ_symm (P h) hab hed hmem⟩
    · obtain ⟨u, v, h, hed⟩ := hP_ind ha₀ hb₀ hab.symm
      exact ⟨u, v, h, mem_edges_expandWalk_of_mem hQ_symm (P h) hab (Sym2.eq_swap ▸ hed) hmem⟩
    · exact absurd rfl hne₀

/-- Composition of induced subdivision models tracking distinct traversed edges
`pairs : List (Sym2 W × ℕ)` with `(pairs.map Prod.fst).Nodup`. -/
theorem IsInducedSubdivisionModelWith.comp_with_nodup {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {L₁ : Sym2 U → ℕ → Prop} {L₂ : Sym2 W → ℕ → Prop}
    {L₃ : Sym2 U → ℕ → Prop} {f : U → W} {g : W → V}
    (hf : IsInducedSubdivisionModelWith F H L₁ f) (hg : IsInducedSubdivisionModelWith H G L₂ g)
    (hL : ∀ ⦃u v : U⦄, F.Adj u v → ∀ (k : ℕ) (pairs : List (Sym2 W × ℕ)), 1 ≤ k →
      L₁ s(u, v) k → pairs.length = k → (pairs.map Prod.fst).Nodup →
      (∀ x ∈ pairs, x.1 ∈ H.edgeSet ∧ L₂ x.1 x.2) → L₃ s(u, v) (pairs.map Prod.snd).sum) :
    IsInducedSubdivisionModelWith F G L₃ (g ∘ f) := by
  rcases hf with ⟨hf_inj, P, hP_symm, hP_path, hP_len, hP_avoid, hP_disj, hP_ind⟩
  rcases hg with ⟨hg_inj, Q, hQ_symm, hQ_path, hQ_len, hQ_avoid, hQ_disj, hQ_ind⟩
  refine isInducedSubdivisionModelWith_expandWalk hf_inj hg_inj hP_symm hP_path hP_avoid hP_disj
    hP_ind hQ_symm hQ_path hQ_avoid hQ_disj hQ_ind fun u v h ↦ ?_
  obtain ⟨pairs, hfst, hlen, hsum, hmem⟩ := length_expandWalk_nodup Q (P h); rw [← hsum]
  exact hL h (P h).length pairs (pos_length_of_ne (P h) (hf_inj.ne h.ne)) (hP_len h) hlen
    (hfst ▸ (hP_path h).isTrail.edges_nodup) fun x hx ↦ by
      obtain ⟨a, b, hab, rfl⟩ := hmem x hx; exact ⟨hab, hQ_len hab⟩

/-- General composition of induced subdivision models via `expandWalk`. -/
theorem IsInducedSubdivisionModelWith.comp_with {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {L₁ : Sym2 U → ℕ → Prop} {L₂ : Sym2 W → ℕ → Prop}
    {L₃ : Sym2 U → ℕ → Prop} {f : U → W} {g : W → V}
    (hf : IsInducedSubdivisionModelWith F H L₁ f) (hg : IsInducedSubdivisionModelWith H G L₂ g)
    (hL : ∀ ⦃u v : U⦄, F.Adj u v → ∀ (k : ℕ) (ls : List ℕ), 1 ≤ k → L₁ s(u, v) k →
      ls.length = k → (∀ l ∈ ls, ∃ e ∈ H.edgeSet, L₂ e l) → L₃ s(u, v) ls.sum) :
    IsInducedSubdivisionModelWith F G L₃ (g ∘ f) :=
  hf.comp_with_nodup hg fun _ _ h k pairs hk hL₁ hlen _ hmem ↦
    hL h k (pairs.map Prod.snd) hk hL₁ (by simpa using hlen) fun l hl ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl; exact ⟨x.1, (hmem x hx).1, (hmem x hx).2⟩

/-- Composition of unrestricted induced subdivision models. -/
theorem IsInducedSubdivisionModelWith.comp {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : U → W} {g : W → V}
    (hf : IsInducedSubdivisionModelWith F H (fun _ _ ↦ True) f)
    (hg : IsInducedSubdivisionModelWith H G (fun _ _ ↦ True) g) :
    IsInducedSubdivisionModelWith F G (fun _ _ ↦ True) (g ∘ f) :=
  hf.comp_with hg fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- Transitivity of `SimpleGraph.IsInducedSubdivision`. -/
@[trans] theorem IsInducedSubdivision.trans {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (hFH : IsInducedSubdivision F H) (hHG : IsInducedSubdivision H G) :
    IsInducedSubdivision F G := let ⟨f, hf⟩ := hFH; let ⟨g, hg⟩ := hHG; ⟨g ∘ f, hf.comp hg⟩

/-- Composition of bounded induced subdivisions (`0 ≤ p₂`): `(p₁, q₁)` then `(p₂, q₂)` yields
`(p₁ * p₂, q₁ * q₂)`. -/
theorem IsBoundedInducedSubdivision.trans {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {p₁ q₁ p₂ q₂ : ℝ} (hFH : IsBoundedInducedSubdivision F H p₁ q₁)
    (hHG : IsBoundedInducedSubdivision H G p₂ q₂) (hp₂ : 0 ≤ p₂) :
    IsBoundedInducedSubdivision F G (p₁ * p₂) (q₁ * q₂) := by
  rcases hFH with ⟨f, hf⟩; rcases hHG with ⟨g, hg⟩
  refine ⟨g ∘ f, hf.comp_with hg fun _ _ _ k ls _ ⟨hk_lo, hk_hi⟩ hlen hls ↦ ?_⟩
  obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil ls (fun h ↦ by subst h; simp at hlen; omega)
  have hq₂ : 0 ≤ q₂ := let ⟨_, _, lo, hi⟩ := hls l₀ hl₀; hp₂.trans (lo.trans hi)
  have hsum : ∀ l : List ℕ, (∀ x ∈ l, p₂ ≤ (x : ℝ) ∧ (x : ℝ) ≤ q₂) →
      (l.length : ℝ) * p₂ ≤ (l.sum : ℝ) ∧ (l.sum : ℝ) ≤ (l.length : ℝ) * q₂ := fun l hl ↦ by
    induction l with | nil => simp | cons a t ih =>
      obtain ⟨_, _⟩ := hl a List.mem_cons_self
      obtain ⟨_, _⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hlo, hhi⟩ := hsum ls fun l hl ↦ let ⟨_, _, h1, h2⟩ := hls l hl; ⟨h1, h2⟩
  rw [hlen] at hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right hk_lo hp₂).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hk_hi hq₂)⟩

end PatternAndTransitivity

end SimpleGraph
