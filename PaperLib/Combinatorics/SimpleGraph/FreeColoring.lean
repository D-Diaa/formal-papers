module

public import PaperLib.Combinatorics.SimpleGraph.LovaszDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# `G`-Free Colorings and Conditional Chromatic Numbers

This module develops `G`-free vertex colorings, the `G`-free chromatic number `χ_G(H)`,
`G`-free critical subgraphs, and family `𝒢`-free colorings for finite simple graphs.

## Main definitions

- `SimpleGraph.FreeColorable G H n`: `H` admits an `n`-coloring `c : V → Fin n` whose color
  classes induce `G`-free subgraphs of `H`.
- `SimpleGraph.freeChromaticNumber G H`: the `G`-free chromatic number `χ_G(H)`.
- `SimpleGraph.IsFreeCritical G H k`: `H` has `χ_G(H) = k` and every proper subgraph `H'` of `H`
  satisfies `χ_G(H') ≤ k - 1`.
- `SimpleGraph.FamilyFreeColorable`, `SimpleGraph.familyFreeChromaticNumber`,
  `SimpleGraph.familyMinDegree`, `SimpleGraph.IsFamilyFreeCritical`: family generalizations over
  an indexed family `𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)` of finite simple graphs.

## Main results

- `SimpleGraph.freeColorable_one_iff`, `SimpleGraph.freeChromaticNumber_eq_one_iff`: a `1`-coloring
  is `G`-free iff `H` is `G`-free.
- `SimpleGraph.minDegree_mul_sub_one_le_minDegree`: for any `G`-free vertex-critical finite graph
  `H`, `δ(G) * (χ_G(H) - 1) ≤ δ(H)`.
- `SimpleGraph.IsFreeCritical.minDegree_ge`: any `G`-free `k`-critical finite graph satisfies
  `δ(G) * (k - 1) ≤ δ(H)`.
- `SimpleGraph.exists_subgraph_isFreeCritical`: every finite graph `H` with `χ_G(H) = k` contains a
  subgraph `F` that is `G`-free `k`-critical.
- `SimpleGraph.freeChromaticNumber_le_of_mul_le`: Lovász-decomposition upper bound
  `Δ(H) + 1 ≤ k * δ(G) → χ_G(H) ≤ k` (in particular `χ_G(H) ≤ ⌈(Δ(H) + 1) / δ(G)⌉`), with
  family version `SimpleGraph.familyFreeChromaticNumber_le_of_mul_le`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section FreeColoring

variable {W V W' V' : Type*}

private lemma sum_pred_add_one_eq {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) :
    (∑ _ : ι, ((m - 1) + 1)) = Fintype.card ι * m := by
  rw [Nat.sub_add_cancel hm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A graph `H` is **`G`-free `n`-colorable** if there is a vertex coloring `c : V → Fin n` such
that every color class induces a `G`-free subgraph of `H`. -/
def FreeColorable (G : SimpleGraph W) (H : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, ∀ i : Fin n, G.Free (H.induce {v : V | c v = i})

/-- The **`G`-free chromatic number** `χ_G(H)` is the minimum number of colors in a `G`-free vertex
coloring of `H`. -/
noncomputable def freeChromaticNumber (G : SimpleGraph W) (H : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | G.FreeColorable H n}

theorem freeColorable_iff (G : SimpleGraph W) (H : SimpleGraph V) (n : ℕ) :
    G.FreeColorable H n ↔ ∃ c : V → Fin n, ∀ i : Fin n, G.Free (H.induce {v : V | c v = i}) :=
  Iff.rfl

theorem freeChromaticNumber_eq_sInf (G : SimpleGraph W) (H : SimpleGraph V) :
    G.freeChromaticNumber H = sInf {n : ℕ | G.FreeColorable H n} :=
  rfl

/-- An induced subgraph along an injective graph homomorphism inherits `G`-freeness. -/
theorem Free.of_hom {G : SimpleGraph W} {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'}
    (f : H₁ →g H₂) (hinj : Function.Injective f) (hfree : G.Free H₂) : G.Free H₁ :=
  fun ⟨g⟩ ↦ hfree ⟨(f.comp g.toHom).toCopy (hinj.comp g.injective)⟩

/-- `H` has a `G`-free `0`-coloring iff its vertex type is empty. -/
@[simp]
theorem freeColorable_zero_iff (G : SimpleGraph W) (H : SimpleGraph V) :
    G.FreeColorable H 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨c, _⟩
    exact ⟨fun v ↦ Fin.elim0 (c v)⟩
  · intro hempty
    exact ⟨fun v ↦ False.elim (hempty.false v), fun i ↦ Fin.elim0 i⟩

/-- `H` has a `G`-free `1`-coloring iff `H` is `G`-free. -/
@[simp]
theorem freeColorable_one_iff (G : SimpleGraph W) (H : SimpleGraph V) :
    G.FreeColorable H 1 ↔ G.Free H := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have heq : {v : V | c v = 0} = Set.univ := by
      ext v
      exact ⟨fun _ ↦ trivial, fun _ ↦ Fin.eq_zero (c v)⟩
    have e : H.induce {v : V | c v = 0} ≃g H :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, heq ▸ trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (free_congr_right e).mp h0
  · intro hfree
    refine ⟨fun _ ↦ 0, fun _ ↦ ?_⟩
    exact hfree.of_hom (G := G)
      { toFun := Subtype.val, map_rel' := fun h ↦ h } Subtype.coe_injective

theorem FreeColorable.mono [Nonempty W] {G : SimpleGraph W} {H : SimpleGraph V} {n m : ℕ}
    (hnm : n ≤ m) (hc : G.FreeColorable H n) : G.FreeColorable H m := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun v ↦ Fin.castLE hnm (c v), fun i ↦ ?_⟩
  by_cases hi : i.1 < n
  · have hfib : {v : V | Fin.castLE hnm (c v) = i} = {v : V | c v = ⟨i.1, hi⟩} := by
      ext v
      simp [Fin.ext_iff]
    rw [hfib]
    exact hc ⟨i.1, hi⟩
  · have hempty : IsEmpty {v : V | Fin.castLE hnm (c v) = i} := by
      refine ⟨fun ⟨v, hv⟩ ↦ hi ?_⟩
      have hval : (c v).1 = i.1 := by simpa [Fin.ext_iff] using hv
      rw [← hval]
      exact (c v).2
    intro ⟨g⟩
    exact False.elim (hempty.false (g (Classical.arbitrary W)))

theorem FreeColorable.mono_left {G : SimpleGraph W} {H₁ H₂ : SimpleGraph V} {n : ℕ}
    (hle : H₁ ≤ H₂) (hc : G.FreeColorable H₂ n) : G.FreeColorable H₁ n := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, fun i ⟨g⟩ ↦ hc i
    ⟨{ toHom := { toFun := fun w ↦ g w, map_rel' := fun hadj ↦ hle (g.toHom.map_rel hadj) }
       injective' := g.injective }⟩⟩

theorem FreeColorable.mono_pattern {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    {H : SimpleGraph V} {n : ℕ} (hsub : G₁ ⊑ G₂) (hc : G₁.FreeColorable H n) :
    G₂.FreeColorable H n := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, fun i h2 ↦ hc i (hsub.trans h2)⟩

theorem FreeColorable.induce {G : SimpleGraph W} {H : SimpleGraph V} {n : ℕ}
    (hc : G.FreeColorable H n) (s : Set V) : G.FreeColorable (H.induce s) n := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨fun v ↦ c v.1, fun i ↦
    (hc i).of_hom (G := G) (H₁ := (H.induce s).induce {v : s | c v.1 = i})
      (H₂ := H.induce {v : V | c v = i})
      { toFun := fun w ↦ ⟨w.1.1, w.2⟩, map_rel' := fun h ↦ h }
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by injection h with h'; subst h'; rfl⟩

theorem FreeColorable.of_hom_right {G : SimpleGraph W} {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'}
    {n : ℕ} (f : H₁ →g H₂) (hinj : Function.Injective f) (hc : G.FreeColorable H₂ n) :
    G.FreeColorable H₁ n := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c ∘ f, fun i ↦
    (hc i).of_hom (G := G) (H₁ := H₁.induce {v : V | (c ∘ f) v = i})
      (H₂ := H₂.induce {v : V' | c v = i})
      { toFun := fun w ↦ ⟨f w.1, w.2⟩, map_rel' := fun h ↦ f.map_rel h }
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        injection h with h'
        obtain rfl := hinj h'
        rfl⟩

theorem FreeColorable.congr_left {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    {H : SimpleGraph V} {n : ℕ} (e : G₁ ≃g G₂) :
    G₁.FreeColorable H n ↔ G₂.FreeColorable H n :=
  ⟨fun h ↦ h.mono_pattern ⟨e.toHom, e.injective⟩,
   fun h ↦ h.mono_pattern ⟨e.symm.toHom, e.symm.injective⟩⟩

theorem FreeColorable.congr_right {G : SimpleGraph W} {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph V'} {n : ℕ} (e : H₁ ≃g H₂) :
    G.FreeColorable H₁ n ↔ G.FreeColorable H₂ n :=
  ⟨fun h ↦ h.of_hom_right e.symm.toHom e.symm.injective,
   fun h ↦ h.of_hom_right e.toHom e.injective⟩

/-- A finite graph with fewer vertices than `G` is automatically `G`-free. -/
theorem free_of_card_lt [Fintype W] [Fintype V] {G : SimpleGraph W} {H : SimpleGraph V}
    (hlt : Fintype.card V < Fintype.card W) : G.Free H := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  omega

/-- A finite graph whose maximum degree is strictly less than `G.minDegree` is `G`-free
(provided `W` is nonempty so `G.minDegree` is realized by a vertex). -/
theorem free_of_maxDegree_lt_minDegree [Fintype W] [Nonempty W] [Fintype V]
    {G : SimpleGraph W} {H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hlt : H.maxDegree < G.minDegree) : G.Free H := by
  rintro ⟨f⟩
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  have hdeg : G.degree w ≤ H.degree (f w) := f.degree_le w
  have hmax : H.degree (f w) ≤ H.maxDegree := H.degree_le_maxDegree (f w)
  omega

/-- Any finite graph `H` is `G`-free `|V(H)|`-colorable whenever `|V(G)| ≥ 2`. -/
theorem freeColorable_of_card_le [Fintype W] [Fintype V] {G : SimpleGraph W}
    (H : SimpleGraph V) (hW : 2 ≤ Fintype.card W) : G.FreeColorable H (Fintype.card V) := by
  refine ⟨Fintype.equivFin V, fun i ⟨f⟩ ↦ ?_⟩
  have hsub : Subsingleton {v : V | (Fintype.equivFin V v) = i} :=
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ((Fintype.equivFin V).injective (hu.trans hv.symm))⟩
  have hle := Fintype.card_le_of_injective f f.injective
  have hcard : Fintype.card {v : V | (Fintype.equivFin V v) = i} ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Any finite graph `H` is `G`-free `|V(H)|`-colorable whenever `G ≠ ⊥`. -/
theorem freeColorable_of_ne_bot [Fintype V] {G : SimpleGraph W} (H : SimpleGraph V)
    (hG : G ≠ ⊥) : G.FreeColorable H (Fintype.card V) := by
  have hex : ∃ u v : W, G.Adj u v := by
    by_contra hno
    push Not at hno
    exact hG (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
      propext ⟨fun h ↦ absurd h (hno u v), False.elim⟩))
  obtain ⟨u, v, hadj⟩ := hex
  refine ⟨Fintype.equivFin V, fun i ⟨f⟩ ↦ ?_⟩
  have heq : f u = f v :=
    Subtype.ext ((Fintype.equivFin V).injective ((f u).2.trans (f v).2.symm))
  have hadj_ind : (H.induce {x : V | Fintype.equivFin V x = i}).Adj (f u) (f v) :=
    f.toHom.map_rel hadj
  rw [heq] at hadj_ind
  exact (H.induce {x : V | Fintype.equivFin V x = i}).irrefl hadj_ind

/-- Combining `G`-free colorings of two covering vertex subsets adds the numbers of colors. -/
theorem FreeColorable.union_add {G : SimpleGraph W} {H : SimpleGraph V}
    {s t : Set V} {m n : ℕ} (hcov : ∀ v : V, v ∈ s ∨ v ∈ t)
    (hs : G.FreeColorable (H.induce s) m) (ht : G.FreeColorable (H.induce t) n) :
    G.FreeColorable H (m + n) := by
  classical
  obtain ⟨cs, hcs⟩ := hs
  obtain ⟨ct, hct⟩ := ht
  let col : V → Fin (m + n) := fun v ↦
    if hv : v ∈ s then Fin.castAdd n (cs ⟨v, hv⟩)
    else Fin.natAdd m (ct ⟨v, (hcov v).resolve_left hv⟩)
  refine ⟨col, fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left j =>
    have hmem : ∀ (v : V), col v = Fin.castAdd n j → v ∈ s := fun v hv ↦ by
      by_contra hvs
      have hval : m + (ct ⟨v, (hcov v).resolve_left hvs⟩).1 = j.1 := by
        simpa [col, hvs, Fin.ext_iff] using hv
      have hj := j.isLt
      omega
    have hcol : ∀ (v : V) (hv : col v = Fin.castAdd n j), cs ⟨v, hmem v hv⟩ = j := fun v hv ↦ by
      have hval : (cs ⟨v, hmem v hv⟩).1 = j.1 := by
        simpa [col, hmem v hv, Fin.ext_iff] using hv
      exact Fin.ext hval
    exact (hcs j).of_hom (G := G)
      (H₁ := H.induce {v : V | col v = Fin.castAdd n j})
      (H₂ := (H.induce s).induce {w : s | cs w = j})
      { toFun := fun v ↦ ⟨⟨v.1, hmem v.1 v.2⟩, hcol v.1 v.2⟩
        map_rel' := fun h ↦ h }
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; injection h' with h''; subst h''; rfl
  | right j =>
    have hnmem : ∀ (v : V), col v = Fin.natAdd m j → v ∉ s := fun v hv hvs ↦ by
      have hval : (cs ⟨v, hvs⟩).1 = m + j.1 := by
        simpa [col, hvs, Fin.ext_iff] using hv
      have hlt := (cs ⟨v, hvs⟩).isLt
      omega
    have hcol : ∀ (v : V) (hv : col v = Fin.natAdd m j),
        ct ⟨v, (hcov v).resolve_left (hnmem v hv)⟩ = j := fun v hv ↦ by
      have hval : m + (ct ⟨v, (hcov v).resolve_left (hnmem v hv)⟩).1 = m + j.1 := by
        simpa [col, hnmem v hv, Fin.ext_iff] using hv
      exact Fin.ext (by omega)
    exact (hct j).of_hom (G := G)
      (H₁ := H.induce {v : V | col v = Fin.natAdd m j})
      (H₂ := (H.induce t).induce {w : t | ct w = j})
      { toFun := fun v ↦ ⟨⟨v.1, (hcov v.1).resolve_left (hnmem v.1 v.2)⟩, hcol v.1 v.2⟩
        map_rel' := fun h ↦ h }
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; injection h' with h''; subst h''; rfl

/-- Adding a single vertex to a `G`-free `n`-colorable induced subgraph requires at most `1` extra
color whenever `|V(G)| ≥ 2`. -/
theorem FreeColorable.singleton_add [Fintype W] {G : SimpleGraph W} {H : SimpleGraph V}
    (hW : 2 ≤ Fintype.card W) (v : V) {n : ℕ}
    (hc : G.FreeColorable (H.induce {w : V | w ≠ v}) n) :
    G.FreeColorable H (n + 1) := by
  have hsing : G.FreeColorable (H.induce ({v} : Set V)) 1 := by
    rw [freeColorable_one_iff]
    exact free_of_card_lt (G := G) (H := H.induce ({v} : Set V))
      (by rw [Fintype.card_unique]; omega)
  simpa [add_comm] using FreeColorable.union_add
    (s := ({v} : Set V)) (t := {w : V | w ≠ v}) (fun w ↦ by by_cases hw : w = v <;> simp [hw])
    hsing hc

theorem freeColorable_freeChromaticNumber_of_nonempty {G : SimpleGraph W} {H : SimpleGraph V}
    (hne : {n : ℕ | G.FreeColorable H n}.Nonempty) :
    G.FreeColorable H (G.freeChromaticNumber H) :=
  Nat.sInf_mem hne

theorem freeColorable_freeChromaticNumber [Fintype W] [Finite V] {G : SimpleGraph W}
    (H : SimpleGraph V) (hW : 2 ≤ Fintype.card W) :
    G.FreeColorable H (G.freeChromaticNumber H) := by
  cases nonempty_fintype V
  exact freeColorable_freeChromaticNumber_of_nonempty
    ⟨Fintype.card V, freeColorable_of_card_le H hW⟩

theorem freeColorable_freeChromaticNumber_of_ne_bot [Finite V] {G : SimpleGraph W}
    (H : SimpleGraph V) (hG : G ≠ ⊥) :
    G.FreeColorable H (G.freeChromaticNumber H) := by
  cases nonempty_fintype V
  exact freeColorable_freeChromaticNumber_of_nonempty
    ⟨Fintype.card V, freeColorable_of_ne_bot H hG⟩

theorem freeChromaticNumber_le {G : SimpleGraph W} {H : SimpleGraph V} {n : ℕ}
    (hc : G.FreeColorable H n) : G.freeChromaticNumber H ≤ n :=
  Nat.sInf_le hc

theorem freeChromaticNumber_pos_of_nonempty [Nonempty V] (G : SimpleGraph W) (H : SimpleGraph V)
    (hne : {n : ℕ | G.FreeColorable H n}.Nonempty) :
    1 ≤ G.freeChromaticNumber H := by
  by_contra hlt
  have hzero : G.freeChromaticNumber H = 0 := by omega
  have hc := freeColorable_freeChromaticNumber_of_nonempty hne
  rw [hzero, freeColorable_zero_iff] at hc
  exact hc.false (Classical.arbitrary V)

theorem freeChromaticNumber_pos [Fintype W] [Finite V] [Nonempty V]
    {G : SimpleGraph W} (H : SimpleGraph V) (hW : 2 ≤ Fintype.card W) :
    1 ≤ G.freeChromaticNumber H := by
  cases nonempty_fintype V
  exact freeChromaticNumber_pos_of_nonempty G H ⟨Fintype.card V, freeColorable_of_card_le H hW⟩

theorem freeChromaticNumber_eq_one_iff [Fintype W] [Finite V] [Nonempty V]
    {G : SimpleGraph W} (H : SimpleGraph V) (hW : 2 ≤ Fintype.card W) :
    G.freeChromaticNumber H = 1 ↔ G.Free H := by
  constructor
  · intro h1
    have hc := freeColorable_freeChromaticNumber (G := G) H hW
    rwa [h1, freeColorable_one_iff] at hc
  · intro hfree
    exact le_antisymm (freeChromaticNumber_le ((freeColorable_one_iff G H).mpr hfree))
      (freeChromaticNumber_pos H hW)

theorem freeChromaticNumber_mono_left [Fintype W] [Finite V] {G : SimpleGraph W}
    (hW : 2 ≤ Fintype.card W) {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    G.freeChromaticNumber H₁ ≤ G.freeChromaticNumber H₂ :=
  freeChromaticNumber_le ((freeColorable_freeChromaticNumber (G := G) H₂ hW).mono_left hle)

theorem freeChromaticNumber_induce_le [Fintype W] [Finite V] {G : SimpleGraph W}
    (hW : 2 ≤ Fintype.card W) (H : SimpleGraph V) (s : Set V) :
    G.freeChromaticNumber (H.induce s) ≤ G.freeChromaticNumber H :=
  freeChromaticNumber_le ((freeColorable_freeChromaticNumber (G := G) H hW).induce s)

theorem freeChromaticNumber_congr_left {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'}
    (H : SimpleGraph V) (e : G₁ ≃g G₂) :
    G₁.freeChromaticNumber H = G₂.freeChromaticNumber H := by
  simp only [freeChromaticNumber]
  congr 1
  ext n
  exact FreeColorable.congr_left e

theorem freeChromaticNumber_congr_right (G : SimpleGraph W) {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph V'} (e : H₁ ≃g H₂) :
    G.freeChromaticNumber H₁ = G.freeChromaticNumber H₂ := by
  simp only [freeChromaticNumber]
  congr 1
  ext n
  exact FreeColorable.congr_right e

theorem freeChromaticNumber_union_le [Fintype W] [Finite V] {G : SimpleGraph W}
    (hW : 2 ≤ Fintype.card W) (H : SimpleGraph V) (s : Set V) :
    G.freeChromaticNumber H ≤
      G.freeChromaticNumber (H.induce s) + G.freeChromaticNumber (H.induce sᶜ) :=
  freeChromaticNumber_le (FreeColorable.union_add (s := s) (t := sᶜ)
    (fun v ↦ by by_cases hv : v ∈ s <;> simp [hv])
    (freeColorable_freeChromaticNumber (H.induce s) hW)
    (freeColorable_freeChromaticNumber (H.induce sᶜ) hW))

theorem freeChromaticNumber_le_add_one_deleteVert [Fintype W] [Finite V]
    {G : SimpleGraph W} (hW : 2 ≤ Fintype.card W) (H : SimpleGraph V) (v : V) :
    G.freeChromaticNumber H ≤ G.freeChromaticNumber (H.induce {w : V | w ≠ v}) + 1 :=
  freeChromaticNumber_le (FreeColorable.singleton_add hW v
    (freeColorable_freeChromaticNumber (H.induce {w : V | w ≠ v}) hW))

/-- **Lovász's decomposition upper bound (`χ_G(H) ≤ k` whenever `Δ(H) + 1 ≤ k * δ(G)`)**:
since `δ(G) ≥ 1`, any graph with `|V(G)| ≥ 2` and `Δ(H) + 1 ≤ k * δ(G)` partitions into `k`
color classes of maximum degree at most `δ(G) - 1 < δ(G)`, each of which is `G`-free. -/
theorem freeChromaticNumber_le_of_mul_le [Fintype W] [Nonempty W] [Fintype V]
    {G : SimpleGraph W} (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hδ : 1 ≤ G.minDegree) (k : ℕ) (hk_mul : H.maxDegree + 1 ≤ k * G.minDegree) :
    G.freeChromaticNumber H ≤ k := by
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hk_mul
    omega
  have hlt : H.maxDegree < ∑ _ : Fin k, ((G.minDegree - 1) + 1) := by
    rw [sum_pred_add_one_eq hδ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := exists_coloring_maxDegree_induce_le H hk_pos
    (fun _ : Fin k ↦ G.minDegree - 1) hlt
  refine freeChromaticNumber_le ⟨c, fun i ↦ free_of_maxDegree_lt_minDegree ?_⟩
  have hle := hc i
  omega

/-- Ceiling form of the maximum-degree upper bound:
`χ_G(H) ≤ (Δ(H) + δ(G)) / δ(G)` (`= ⌈(Δ(H) + 1) / δ(G)⌉`) for `1 ≤ δ(G)`. -/
theorem freeChromaticNumber_le_div [Fintype W] [Nonempty W] [Fintype V]
    {G : SimpleGraph W} (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hδ : 1 ≤ G.minDegree) :
    G.freeChromaticNumber H ≤ (H.maxDegree + G.minDegree) / G.minDegree := by
  refine freeChromaticNumber_le_of_mul_le H hδ ((H.maxDegree + G.minDegree) / G.minDegree) ?_
  have hmod := Nat.div_add_mod (H.maxDegree + G.minDegree) G.minDegree
  have hlt : (H.maxDegree + G.minDegree) % G.minDegree < G.minDegree := Nat.mod_lt _ hδ
  rw [Nat.mul_comm]
  omega

/-- A vertex-critical finite graph satisfies the minimum-degree bound
`δ(G) * (χ_G(H) - 1) ≤ δ(H)`. -/
theorem minDegree_mul_sub_one_le_minDegree [Fintype W] [Nonempty W] [Fintype V]
    {G : SimpleGraph W} (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hW : 2 ≤ Fintype.card W)
    (hcrit : ∀ v : V, G.freeChromaticNumber (H.induce {w : V | w ≠ v}) ≤
      G.freeChromaticNumber H - 1) :
    G.minDegree * (G.freeChromaticNumber H - 1) ≤ H.minDegree := by
  classical
  set k := G.freeChromaticNumber H
  rcases le_or_gt k 1 with hk1 | hk2
  · have hsub : k - 1 = 0 := by omega
    rw [hsub, mul_zero]
    exact Nat.zero_le _
  · have hne_V : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hk0 : k ≤ 0 := freeChromaticNumber_le ((freeColorable_zero_iff G H).mpr hempty)
      omega
    obtain ⟨v, hv_deg⟩ := H.exists_minimal_degree_vertex
    rw [hv_deg]
    by_contra! hlt
    have hk_sub : G.freeChromaticNumber (H.induce {w : V | w ≠ v}) ≤ k - 1 := hcrit v
    obtain ⟨c, hc⟩ :=
      (freeColorable_freeChromaticNumber (G := G) (H.induce {w : V | w ≠ v}) hW).mono hk_sub
    let colCount : Fin (k - 1) → ℕ := fun j ↦
      #((H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j)
    have hex_j : ∃ j : Fin (k - 1), colCount j < G.minDegree := by
      by_contra! hge
      have hdisj : ((Finset.univ : Finset (Fin (k - 1))) : Set (Fin (k - 1))).PairwiseDisjoint
          fun j ↦ (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j := by
        intro j₁ _ j₂ _ hne
        refine Finset.disjoint_filter.mpr fun w _ ⟨h1, hc1⟩ ⟨h2, hc2⟩ ↦ ?_
        have h12 : h1 = h2 := Subsingleton.elim h1 h2
        rw [h12] at hc1
        exact hne (hc1.symm.trans hc2)
      have hsum : G.minDegree * (k - 1) ≤ H.degree v := calc
        G.minDegree * (k - 1)
            = ∑ _ : Fin (k - 1), G.minDegree := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin (k - 1), colCount j :=
            Finset.sum_le_sum fun j _ ↦ hge j
        _ = #((Finset.univ : Finset (Fin (k - 1))).biUnion fun j ↦
              (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j) :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ #(H.neighborFinset v) :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
        _ = H.degree v := H.card_neighborFinset_eq_degree v
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j
    let c' : V → Fin (k - 1) := fun w ↦
      if h : w = v then j₀ else c ⟨w, h⟩
    have hc' : G.FreeColorable H (k - 1) := by
      refine ⟨c', fun j ⟨f⟩ ↦ ?_⟩
      by_cases hj : j = j₀
      · rw [hj] at f
        by_cases hv_img : ∃ w₀ : W, (f w₀).1 = v
        · obtain ⟨w₀, hw₀⟩ := hv_img
          have hdeg_f : G.degree w₀ ≤ (H.induce {w : V | c' w = j₀}).degree (f w₀) :=
            f.degree_le w₀
          have hdeg_le : (H.induce {w : V | c' w = j₀}).degree (f w₀) ≤ colCount j₀ := by
            refine Finset.card_le_card_of_injOn (fun z ↦ z.1) ?_ ?_
            · intro z hz
              rw [Finset.mem_coe, mem_neighborFinset (H.induce {w : V | c' w = j₀}), induce_adj]
                at hz
              have hzv : z.1 ≠ v := by
                intro eq
                have hzz : z = f w₀ := Subtype.ext (eq.trans hw₀.symm)
                have hloop : (H.induce {w : V | c' w = j₀}).Adj (f w₀) (f w₀) := hzz ▸ hz.symm
                exact (H.induce {w : V | c' w = j₀}).irrefl hloop
              have hadj : H.Adj v z.1 := by simpa only [hw₀] using hz
              have hcz : c ⟨z.1, hzv⟩ = j₀ := by
                have hc'z : c' z.1 = j₀ := z.2
                simpa [c', hzv] using hc'z
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨(H.mem_neighborFinset v z.1).mpr hadj, hzv, hcz⟩)
            · intro z₁ _ z₂ _ h
              exact Subtype.ext h
          have hmin_le : G.minDegree ≤ G.degree w₀ := G.minDegree_le_degree w₀
          omega
        · push Not at hv_img
          exact hc j₀ ⟨⟨
            { toFun := fun w ↦ ⟨⟨(f w).1, hv_img w⟩, by
                have hc'w : c' (f w).1 = j₀ := (f w).2
                simpa [c', hv_img w] using hc'w⟩
              map_rel' := fun hadj ↦ f.toHom.map_rel hadj },
            fun x y hxy ↦ f.injective (by
              injection hxy with hxy'
              injection hxy' with hxy''
              exact Subtype.ext hxy'')⟩⟩
      · exact hc j ⟨⟨
          { toFun := fun w ↦
              have hwv : (f w).1 ≠ v := fun h ↦ hj (by
                have hp : c' (f w).1 = j := (f w).2
                simp only [c', h] at hp
                exact hp.symm)
              ⟨⟨(f w).1, hwv⟩, by
                have hc'w : c' (f w).1 = j := (f w).2
                simpa [c', hwv] using hc'w⟩
            map_rel' := fun hadj ↦ f.toHom.map_rel hadj },
          fun x y hxy ↦ f.injective (by
            injection hxy with hxy'
            injection hxy' with hxy''
            exact Subtype.ext hxy'')⟩⟩
    have hle_k := freeChromaticNumber_le hc'
    omega

end FreeColoring

section Criticality

variable {W V : Type*}

/-- A graph `H` with `χ_G(H) = k` is **`G`-free `k`-critical** if every proper subgraph `H'` of `H`
satisfies `χ_G(H') ≤ k - 1`. -/
def IsFreeCritical (G : SimpleGraph W) (H : SimpleGraph V) (k : ℕ) : Prop :=
  G.freeChromaticNumber H = k ∧
    ∀ H' : H.Subgraph, H' ≠ ⊤ → G.freeChromaticNumber H'.coe ≤ k - 1

theorem isFreeCritical_iff (G : SimpleGraph W) (H : SimpleGraph V) (k : ℕ) :
    IsFreeCritical G H k ↔
      G.freeChromaticNumber H = k ∧
        ∀ H' : H.Subgraph, H' ≠ ⊤ → G.freeChromaticNumber H'.coe ≤ k - 1 :=
  Iff.rfl

/-- Every `G`-free `k`-critical finite graph satisfies `δ(G) * (k - 1) ≤ δ(H)`. -/
theorem IsFreeCritical.minDegree_ge [Fintype W] [Nonempty W] [Fintype V]
    {G : SimpleGraph W} {H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hW : 2 ≤ Fintype.card W) {k : ℕ} (hcrit : IsFreeCritical G H k) :
    G.minDegree * (k - 1) ≤ H.minDegree := by
  have hk_eq : G.freeChromaticNumber H = k := hcrit.1
  rw [← hk_eq]
  refine minDegree_mul_sub_one_le_minDegree H hW fun v ↦ ?_
  classical
  let H' : H.Subgraph := (⊤ : H.Subgraph).induce {w : V | w ≠ v}
  have hne_top : H' ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ H'.verts := htop ▸ trivial
    exact hv_mem rfl
  have e : H.induce {w : V | w ≠ v} ≃g H'.coe :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, hw⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨w, hw⟩
        change (u ≠ v ∧ w ≠ v ∧ H.Adj u w) ↔ H.Adj u w
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hw, h⟩⟩ }
  rw [freeChromaticNumber_congr_right G e, hk_eq]
  exact hcrit.2 H' hne_top

private lemma subgraph_strict_size_lt [Fintype V] {H : SimpleGraph V}
    {H' H'' : H.Subgraph} [DecidablePred (· ∈ H''.verts)] [DecidablePred (· ∈ H'.verts)]
    [DecidablePred (· ∈ H''.edgeSet)] [DecidablePred (· ∈ H'.edgeSet)]
    (hle : H'' ≤ H') (hne : H'' ≠ H') :
    (Finset.univ.filter (· ∈ H''.verts)).card +
        (Finset.univ.filter (· ∈ H''.edgeSet)).card <
      (Finset.univ.filter (· ∈ H'.verts)).card +
        (Finset.univ.filter (· ∈ H'.edgeSet)).card := by
  classical
  have hv_sub : Finset.univ.filter (· ∈ H''.verts) ⊆ Finset.univ.filter (· ∈ H'.verts) :=
    fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.1 (Finset.mem_filter.mp hx).2⟩
  have he_sub : Finset.univ.filter (· ∈ H''.edgeSet) ⊆ Finset.univ.filter (· ∈ H'.edgeSet) :=
    fun _ hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subgraph.edgeSet_mono hle (Finset.mem_filter.mp hx).2⟩
  have hv_le : (Finset.univ.filter (· ∈ H''.verts)).card ≤
      (Finset.univ.filter (· ∈ H'.verts)).card := Finset.card_le_card hv_sub
  have he_le : (Finset.univ.filter (· ∈ H''.edgeSet)).card ≤
      (Finset.univ.filter (· ∈ H'.edgeSet)).card := Finset.card_le_card he_sub
  by_cases hveq : H''.verts = H'.verts
  · have hee : H''.edgeSet ≠ H'.edgeSet := by
      intro heq
      apply hne
      ext u w
      · rw [hveq]
      · have h1 : H''.Adj u w ↔ s(u, w) ∈ H''.edgeSet := Iff.rfl
        have h2 : H'.Adj u w ↔ s(u, w) ∈ H'.edgeSet := Iff.rfl
        rw [h1, h2, heq]
    have hss : Finset.univ.filter (· ∈ H''.edgeSet) ⊂ Finset.univ.filter (· ∈ H'.edgeSet) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨he_sub, fun heq ↦ hee ?_⟩
      ext e
      have h := Finset.ext_iff.mp heq e
      simpa using h
    have hlt := Finset.card_lt_card hss
    omega
  · have hss : Finset.univ.filter (· ∈ H''.verts) ⊂ Finset.univ.filter (· ∈ H'.verts) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hv_sub, fun heq ↦ hveq ?_⟩
      ext v
      have h := Finset.ext_iff.mp heq v
      simpa using h
    have hlt := Finset.card_lt_card hss
    omega

/-- **Existence of a `G`-free `k`-critical subgraph**: every finite graph `H` with `χ_G(H) = k`
contains a subgraph `F` that is `G`-free `k`-critical. -/
theorem exists_subgraph_isFreeCritical [Fintype W] [Finite V] {G : SimpleGraph W}
    (H : SimpleGraph V) (hW : 2 ≤ Fintype.card W) :
    ∃ F : H.Subgraph, IsFreeCritical G F.coe (G.freeChromaticNumber H) := by
  cases nonempty_fintype V
  classical
  set k := G.freeChromaticNumber H
  let size : H.Subgraph → ℕ := fun F ↦
    (Finset.univ.filter (· ∈ F.verts)).card +
      (Finset.univ.filter (· ∈ F.edgeSet)).card
  have map_lt : ∀ (F : H.Subgraph) (F' : F.coe.Subgraph), F' ≠ ⊤ →
      size (F'.map F.hom) < size F := fun F F' hne ↦ by
    have hle : F'.map F.hom ≤ F :=
      ⟨by rintro y ⟨y', _, rfl⟩; exact y'.2,
       by rintro y₁ y₂ ⟨y₁', y₂', hadj, rfl, rfl⟩; exact F'.adj_sub hadj⟩
    have hne_M : F'.map F.hom ≠ F := by
      intro heq
      apply hne
      ext x w
      · constructor
        · intro _; trivial
        · intro _
          have hmem : x.1 ∈ (F'.map F.hom).verts := heq.symm ▸ x.2
          obtain ⟨y, hy', hyx⟩ := hmem
          exact (Subtype.ext hyx.symm) ▸ hy'
      · constructor
        · intro hadj
          exact F'.adj_sub hadj
        · intro hadj
          have hadj_M : (F'.map F.hom).Adj x.1 w.1 := heq.symm ▸ hadj
          obtain ⟨y₁, y₂, hadj', hx₁, hw₂⟩ := hadj_M
          exact (Subtype.ext hx₁.symm) ▸ (Subtype.ext hw₂.symm) ▸ hadj'
    exact subgraph_strict_size_lt hle hne_M
  have hex_lt : ∀ m : ℕ, ∀ F : H.Subgraph, size F ≤ m →
      G.freeChromaticNumber F.coe = k →
      ∃ F₀ : H.Subgraph, F₀ ≤ F ∧ IsFreeCritical G F₀.coe k := by
    intro m
    induction m with
    | zero =>
      intro F hsz hχ
      refine ⟨F, le_rfl, hχ, fun F' hne ↦ ?_⟩
      have hlt := map_lt F F' hne
      omega
    | succ m ih =>
      intro F hsz hχ
      by_cases hcrit : ∀ F' : F.coe.Subgraph, F' ≠ ⊤ →
          G.freeChromaticNumber F'.coe ≤ k - 1
      · exact ⟨F, le_rfl, hχ, hcrit⟩
      · push Not at hcrit
        obtain ⟨F', hne, hgt⟩ := hcrit
        let M : H.Subgraph := F'.map F.hom
        have hle : M ≤ F :=
          ⟨by rintro y ⟨y', _, rfl⟩; exact y'.2,
           by rintro y₁ y₂ ⟨y₁', y₂', hadj, rfl, rfl⟩; exact F'.adj_sub hadj⟩
        have hlt : size M < size F := map_lt F F' hne
        have hM_le_F : G.freeChromaticNumber M.coe ≤ G.freeChromaticNumber F.coe :=
          freeChromaticNumber_le ((freeColorable_freeChromaticNumber (G := G) F.coe hW).of_hom_right
            (Subgraph.inclusion hle) (Subgraph.inclusion.injective hle))
        let φ : F'.coe →g M.coe :=
          { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_rel' := @fun x y hadj ↦ ⟨x.1, y.1, hadj, rfl, rfl⟩ }
        have hφ_inj : Function.Injective φ :=
          fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by injection h with h'; subst h'; rfl
        have hF'_le_M : G.freeChromaticNumber F'.coe ≤ G.freeChromaticNumber M.coe :=
          freeChromaticNumber_le
            ((freeColorable_freeChromaticNumber (G := G) M.coe hW).of_hom_right φ hφ_inj)
        have hM_eq : G.freeChromaticNumber M.coe = k := by omega
        obtain ⟨F₀, hF₀_le, hF₀⟩ := ih M (by omega) hM_eq
        exact ⟨F₀, hF₀_le.trans hle, hF₀⟩
  obtain ⟨F₀, _, hF₀⟩ := hex_lt (size ⊤) ⊤ le_rfl
    (freeChromaticNumber_congr_right G Subgraph.topIso)
  exact ⟨F₀, hF₀⟩

end Criticality

section FamilyFreeColoring

variable {ι V : Type*}

/-- A graph `H` is **`𝒢`-free `k`-colorable** for an indexed family of finite simple graphs
`𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)` if there exists `c : V → Fin k` whose color classes
contain no copy of `(𝒢 i).2` for any `i : ι`. -/
def FamilyFreeColorable (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V)
    (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ j : Fin k, ∀ i : ι, (𝒢 i).2.Free (H.induce {v : V | c v = j})

/-- The **family `𝒢`-free chromatic number** `χ_𝒢(H)`. -/
noncomputable def familyFreeChromaticNumber (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    (H : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | FamilyFreeColorable 𝒢 H k}

/-- The **minimum degree `δ(𝒢)`** of a family `𝒢` of finite graphs. -/
noncomputable def familyMinDegree (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) : ℕ := by
  classical
  exact sInf (Set.range fun i : ι ↦ (𝒢 i).2.minDegree)

/-- `H` is **`𝒢`-free `k`-critical** if `χ_𝒢(H) = k` and every proper subgraph `H'` of `H`
satisfies `χ_𝒢(H') ≤ k - 1`. -/
def IsFamilyFreeCritical (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V)
    (k : ℕ) : Prop :=
  familyFreeChromaticNumber 𝒢 H = k ∧
    ∀ H' : H.Subgraph, H' ≠ ⊤ → familyFreeChromaticNumber 𝒢 H'.coe ≤ k - 1

theorem familyFreeColorable_iff (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V)
    (k : ℕ) :
    FamilyFreeColorable 𝒢 H k ↔
      ∃ c : V → Fin k, ∀ j : Fin k, ∀ i : ι, (𝒢 i).2.Free (H.induce {v : V | c v = j}) :=
  Iff.rfl

theorem familyFreeChromaticNumber_eq_sInf (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    (H : SimpleGraph V) :
    familyFreeChromaticNumber 𝒢 H = sInf {k : ℕ | FamilyFreeColorable 𝒢 H k} :=
  rfl

theorem isFamilyFreeCritical_iff (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V)
    (k : ℕ) :
    IsFamilyFreeCritical 𝒢 H k ↔
      familyFreeChromaticNumber 𝒢 H = k ∧
        ∀ H' : H.Subgraph, H' ≠ ⊤ → familyFreeChromaticNumber 𝒢 H'.coe ≤ k - 1 :=
  Iff.rfl

theorem familyMinDegree_le (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    (i : ι) [DecidableRel (𝒢 i).2.Adj] :
    familyMinDegree 𝒢 ≤ (𝒢 i).2.minDegree := by
  classical
  have hle : familyMinDegree 𝒢 ≤
      @SimpleGraph.minDegree (Fin (𝒢 i).1) (𝒢 i).2 _ (Classical.decRel _) :=
    Nat.sInf_le ⟨i, rfl⟩
  have hcongr : @SimpleGraph.minDegree (Fin (𝒢 i).1) (𝒢 i).2 _ (Classical.decRel _) =
      (𝒢 i).2.minDegree := by
    congr!
  omega

theorem exists_mem_familyMinDegree_eq [Nonempty ι] (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    [∀ i, DecidableRel (𝒢 i).2.Adj] :
    ∃ i : ι, (𝒢 i).2.minDegree = familyMinDegree 𝒢 := by
  classical
  obtain ⟨i, hi⟩ := Nat.sInf_mem
    (Set.range_nonempty fun i : ι ↦
      @SimpleGraph.minDegree (Fin (𝒢 i).1) (𝒢 i).2 _ (Classical.decRel _))
  refine ⟨i, ?_⟩
  have hcongr : (𝒢 i).2.minDegree =
      @SimpleGraph.minDegree (Fin (𝒢 i).1) (𝒢 i).2 _ (Classical.decRel _) := by
    congr!
  exact hcongr.trans hi

theorem familyFreeColorable_of_finite [Finite V]
    (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V) (h2 : ∀ i : ι, 2 ≤ (𝒢 i).1) :
    {k : ℕ | FamilyFreeColorable 𝒢 H k}.Nonempty := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, Fintype.equivFin V, fun j i ⟨f⟩ ↦ ?_⟩
  have hle : Fintype.card (Fin (𝒢 i).1) ≤
      Fintype.card {v : V | (Fintype.equivFin V v) = j} :=
    Fintype.card_le_of_injective f f.injective
  have hsub : Subsingleton {v : V | (Fintype.equivFin V v) = j} :=
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ((Fintype.equivFin V).injective (hu.trans hv.symm))⟩
  have hcard : Fintype.card {v : V | (Fintype.equivFin V v) = j} ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  have h2i : 2 ≤ Fintype.card (Fin (𝒢 i).1) := by simpa using h2 i
  omega

theorem familyFreeColorable_familyFreeChromaticNumber [Finite V]
    (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V) (h2 : ∀ i : ι, 2 ≤ (𝒢 i).1) :
    FamilyFreeColorable 𝒢 H (familyFreeChromaticNumber 𝒢 H) :=
  Nat.sInf_mem (familyFreeColorable_of_finite 𝒢 H h2)

theorem familyFreeChromaticNumber_le (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    (H : SimpleGraph V) {k : ℕ} (hc : FamilyFreeColorable 𝒢 H k) :
    familyFreeChromaticNumber 𝒢 H ≤ k :=
  Nat.sInf_le hc

theorem freeChromaticNumber_le_familyFreeChromaticNumber [Finite V]
    (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n)) (H : SimpleGraph V)
    (h2 : ∀ i : ι, 2 ≤ (𝒢 i).1) (i : ι) :
    (𝒢 i).2.freeChromaticNumber H ≤ familyFreeChromaticNumber 𝒢 H := by
  obtain ⟨c, hc⟩ := familyFreeColorable_familyFreeChromaticNumber 𝒢 H h2
  exact freeChromaticNumber_le ⟨c, fun j ↦ hc j i⟩

/-- **Lovász's decomposition upper bound for a family `𝒢`**: if `1 ≤ δ(𝒢)` and
`Δ(H) + 1 ≤ k * δ(𝒢)`, then `χ_𝒢(H) ≤ k`. -/
theorem familyFreeChromaticNumber_le_of_mul_le [Fintype V]
    (𝒢 : ι → Σ n : ℕ, SimpleGraph (Fin n))
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hδ : 1 ≤ familyMinDegree 𝒢) (k : ℕ) (hk_mul : H.maxDegree + 1 ≤ k * familyMinDegree 𝒢) :
    familyFreeChromaticNumber 𝒢 H ≤ k := by
  classical
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hk_mul
    omega
  have hlt : H.maxDegree < ∑ _ : Fin k, ((familyMinDegree 𝒢 - 1) + 1) := by
    rw [sum_pred_add_one_eq hδ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := exists_coloring_maxDegree_induce_le H hk_pos
    (fun _ : Fin k ↦ familyMinDegree 𝒢 - 1) hlt
  refine familyFreeChromaticNumber_le 𝒢 H ⟨c, fun j i ↦ ?_⟩
  have hmin_le : familyMinDegree 𝒢 ≤ (𝒢 i).2.minDegree := familyMinDegree_le 𝒢 i
  have hne : Nonempty (Fin (𝒢 i).1) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hmin0 : (𝒢 i).2.minDegree = 0 := minDegree_of_subsingleton _
    omega
  have hmax : (H.induce {v : V | c v = j}).maxDegree < (𝒢 i).2.minDegree :=
    lt_of_le_of_lt (hc j) (by omega)
  exact free_of_maxDegree_lt_minDegree hmax

end FamilyFreeColoring

end SimpleGraph
