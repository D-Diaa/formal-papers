module

public import PaperLib.Combinatorics.MatroidHodge.FanBundle

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Cone Stellar Subdivisions of Simplicial Fans

Develops the stellar subdivision `SimplicialFan.subdiv S u v huv_ne huv_cone` along a
2-dimensional cone `{u, v} ∈ S.cones`, establishing:

- Balancing preservation `IsBalanced.subdiv`.
- The pullback algebra homomorphism `subdivPull`, quadratic relation `subdiv_quad_rel`,
  top-degree invariance `balancedDeg_subdivPull`, and nef/ample pullbacks
  `IsNef.subdivPull` and `IsAmple.subdivPull_sub_eps`.

Star classifications and the Gysin pushforward decomposition live in `FanGysin.lean`.
-/

@[expose] public section

namespace SimplicialFan

section SomeEmb
variable {V : Type}

/-- Embedding `Option.some` as a `Function.Embedding`. -/
def someEmb : V ↪ Option V := ⟨some, Option.some_injective V⟩

@[simp] lemma someEmb_apply (w : V) : (someEmb w : Option V) = some w := rfl

lemma none_notMem_map_some (τ : Finset V) : (none : Option V) ∉ τ.map someEmb := by
  simp [someEmb]

end SomeEmb

section SubdivHelpers
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Old-ray projection of a finset of vertices in `Option V`. -/
def oldPart (σ : Finset (Option V)) : Finset V :=
  Finset.univ.filter fun w ↦ some w ∈ σ

@[simp] lemma mem_oldPart {σ : Finset (Option V)} {w : V} :
    w ∈ oldPart σ ↔ some w ∈ σ := by
  simp [oldPart]

@[simp] lemma oldPart_empty : oldPart (∅ : Finset (Option V)) = ∅ := by
  ext; simp

@[simp] lemma oldPart_insert_none (σ : Finset (Option V)) :
    oldPart (insert none σ) = oldPart σ := by
  ext w; simp

@[simp] lemma oldPart_insert_some (w : V) (σ : Finset (Option V)) :
    oldPart (insert (some w) σ) = insert w (oldPart σ) := by
  ext x; simp

@[simp] lemma oldPart_map_some (τ : Finset V) :
    oldPart (τ.map someEmb) = τ := by
  ext w; simp [someEmb]

lemma oldPart_mono {τ σ : Finset (Option V)} (h : τ ⊆ σ) :
    oldPart τ ⊆ oldPart σ :=
  fun _ hw ↦ mem_oldPart.mpr (h (mem_oldPart.mp hw))

lemma eq_map_some_of_notMem {σ : Finset (Option V)} (h : none ∉ σ) :
    σ = (oldPart σ).map someEmb := by
  ext x
  cases x with
  | none => simp [h, someEmb]
  | some w => simp [someEmb]

lemma eq_insert_none_map_some_of_mem {σ : Finset (Option V)} (h : none ∈ σ) :
    σ = insert none ((oldPart σ).map someEmb) := by
  ext x
  cases x with
  | none => simp [h]
  | some w => simp [someEmb]

lemma card_eq_card_oldPart_of_notMem {σ : Finset (Option V)} (h : none ∉ σ) :
    σ.card = (oldPart σ).card := by
  conv_lhs => rw [eq_map_some_of_notMem h]
  exact Finset.card_map _

lemma card_eq_card_oldPart_add_one_of_mem {σ : Finset (Option V)} (h : none ∈ σ) :
    σ.card = (oldPart σ).card + 1 := by
  conv_lhs => rw [eq_insert_none_map_some_of_mem h]
  rw [Finset.card_insert_of_notMem (none_notMem_map_some _), Finset.card_map]

end SubdivHelpers

section SubdivDef
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two-cone stellar subdivision of `S` along a 2-cone `{u, v} ∈ S.cones` (`u ≠ v`).
The new ray `none` represents `e_u + e_v`, while `some w` represents the old ray `e_w`. -/
def subdiv (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) : SimplicialFan (Option V) where
  dim := S.dim
  cones := Finset.univ.filter fun σ ↦
    ¬(u ∈ oldPart σ ∧ v ∈ oldPart σ) ∧
    (if none ∈ σ then insert u (insert v (oldPart σ)) ∈ S.cones else oldPart σ ∈ S.cones)
  empty_mem := by
    simp [S.empty_mem]
  singleton_mem x := by
    cases x with
    | none =>
      have h1 : oldPart ({none} : Finset (Option V)) = ∅ := by ext w; simp
      simp [h1, huv_cone]
    | some w =>
      have h1 : oldPart ({some w} : Finset (Option V)) = {w} := by ext z; simp
      have hne : none ∉ ({some w} : Finset (Option V)) := by simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, hne, ↓reduceIte,
        Finset.mem_singleton]
      refine ⟨fun ⟨hu, hv⟩ ↦ huv_ne (hu.trans hv.symm), S.singleton_mem w⟩
  down_closed {σ τ} hσ hτσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hsub := oldPart_mono hτσ
    refine ⟨fun ⟨hu, hv⟩ ↦ hσ.1 ⟨hsub hu, hsub hv⟩, ?_⟩
    by_cases hτn : none ∈ τ
    · have hσn : none ∈ σ := hτσ hτn
      simp only [hτn, hσn, ↓reduceIte] at hσ ⊢
      exact S.down_closed hσ.2
        (Finset.insert_subset_insert u (Finset.insert_subset_insert v hsub))
    · by_cases hσn : none ∈ σ
      · simp only [hτn, hσn, ↓reduceIte] at hσ ⊢
        exact S.down_closed hσ.2 (hsub.trans (Finset.subset_insert v _ |>.trans
          (Finset.subset_insert u _)))
      · simp only [hτn, hσn, ↓reduceIte] at hσ ⊢
        exact S.down_closed hσ.2 hsub
  card_le_dim {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    by_cases hn : none ∈ σ
    · simp only [hn, ↓reduceIte] at hσ
      rw [card_eq_card_oldPart_add_one_of_mem hn]
      by_cases hu : u ∈ oldPart σ
      · have hv : v ∉ oldPart σ := fun hv ↦ hσ.1 ⟨hu, hv⟩
        have hsub : insert v (oldPart σ) ⊆ insert u (insert v (oldPart σ)) :=
          Finset.subset_insert u _
        have hle := S.card_le_dim (S.down_closed hσ.2 hsub)
        rwa [Finset.card_insert_of_notMem hv] at hle
      · have hsub : insert u (oldPart σ) ⊆ insert u (insert v (oldPart σ)) :=
          Finset.insert_subset_insert u (Finset.subset_insert v _)
        have hle := S.card_le_dim (S.down_closed hσ.2 hsub)
        rwa [Finset.card_insert_of_notMem hu] at hle
    · simp only [hn, ↓reduceIte] at hσ
      rw [card_eq_card_oldPart_of_notMem hn]
      exact S.card_le_dim hσ.2
  pure {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    by_cases hn : none ∈ σ
    · simp only [hn, ↓reduceIte] at hσ
      obtain ⟨τ, hτ, hsub, hcard⟩ := S.pure hσ.2
      by_cases hu : u ∈ oldPart σ
      · have hv : v ∉ oldPart σ := fun hv ↦ hσ.1 ⟨hu, hv⟩
        have hvτ : v ∈ τ := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        have huτ : u ∈ τ := hsub (Finset.mem_insert_self u _)
        refine ⟨insert none ((τ.erase v).map someEmb), ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oldPart_insert_none,
            oldPart_map_some, Finset.mem_insert_self, ↓reduceIte]
          refine ⟨fun ⟨_, h⟩ ↦ (Finset.mem_erase.mp h).1 rfl, ?_⟩
          have hEq : insert u (insert v (τ.erase v)) = τ := by
            rw [Finset.insert_erase hvτ, Finset.insert_eq_of_mem huτ]
          rw [hEq]; exact hτ
        · intro x hx
          cases x with
          | none => exact Finset.mem_insert_self _ _
          | some w =>
            have hw : w ∈ oldPart σ := mem_oldPart.mpr hx
            have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
            have hwτ : w ∈ τ :=
              hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
            exact Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hwτ⟩, rfl⟩)
        · rw [Finset.card_insert_of_notMem (none_notMem_map_some _), Finset.card_map,
            Finset.card_erase_of_mem hvτ]
          have hpos : 1 ≤ τ.card := Finset.card_pos.mpr ⟨v, hvτ⟩
          omega
      · have huτ : u ∈ τ := hsub (Finset.mem_insert_self u _)
        have hvτ : v ∈ τ := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        refine ⟨insert none ((τ.erase u).map someEmb), ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oldPart_insert_none,
            oldPart_map_some, Finset.mem_insert_self, ↓reduceIte]
          refine ⟨fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp h).1 rfl, ?_⟩
          have hEq : insert u (insert v (τ.erase u)) = τ := by
            rw [Finset.insert_comm, Finset.insert_erase huτ, Finset.insert_eq_of_mem hvτ]
          rw [hEq]; exact hτ
        · intro x hx
          cases x with
          | none => exact Finset.mem_insert_self _ _
          | some w =>
            have hw : w ∈ oldPart σ := mem_oldPart.mpr hx
            have hne : w ≠ u := fun h ↦ hu (h ▸ hw)
            have hwτ : w ∈ τ :=
              hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
            exact Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hwτ⟩, rfl⟩)
        · rw [Finset.card_insert_of_notMem (none_notMem_map_some _), Finset.card_map,
            Finset.card_erase_of_mem huτ]
          have hpos : 1 ≤ τ.card := Finset.card_pos.mpr ⟨u, huτ⟩
          omega
    · simp only [hn, ↓reduceIte] at hσ
      obtain ⟨τ, hτ, hsub, hcard⟩ := S.pure hσ.2
      by_cases huvτ : u ∈ τ ∧ v ∈ τ
      · by_cases hu : u ∈ oldPart σ
        · have hv : v ∉ oldPart σ := fun hv ↦ hσ.1 ⟨hu, hv⟩
          refine ⟨insert none ((τ.erase v).map someEmb), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oldPart_insert_none,
              oldPart_map_some, Finset.mem_insert_self, ↓reduceIte]
            refine ⟨fun ⟨_, h⟩ ↦ (Finset.mem_erase.mp h).1 rfl, ?_⟩
            have hEq : insert u (insert v (τ.erase v)) = τ := by
              rw [Finset.insert_erase huvτ.2, Finset.insert_eq_of_mem huvτ.1]
            rw [hEq]; exact hτ
          · intro x hx
            cases x with
            | none => exact absurd hx hn
            | some w =>
              have hw : w ∈ oldPart σ := mem_oldPart.mpr hx
              have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
              exact Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hsub hw⟩, rfl⟩)
          · rw [Finset.card_insert_of_notMem (none_notMem_map_some _), Finset.card_map,
              Finset.card_erase_of_mem huvτ.2]
            have hpos : 1 ≤ τ.card := Finset.card_pos.mpr ⟨v, huvτ.2⟩
            omega
        · refine ⟨insert none ((τ.erase u).map someEmb), ?_, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oldPart_insert_none,
              oldPart_map_some, Finset.mem_insert_self, ↓reduceIte]
            refine ⟨fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp h).1 rfl, ?_⟩
            have hEq : insert u (insert v (τ.erase u)) = τ := by
              rw [Finset.insert_comm, Finset.insert_erase huvτ.1, Finset.insert_eq_of_mem huvτ.2]
            rw [hEq]; exact hτ
          · intro x hx
            cases x with
            | none => exact absurd hx hn
            | some w =>
              have hw : w ∈ oldPart σ := mem_oldPart.mpr hx
              have hne : w ≠ u := fun h ↦ hu (h ▸ hw)
              exact Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hsub hw⟩, rfl⟩)
          · rw [Finset.card_insert_of_notMem (none_notMem_map_some _), Finset.card_map,
              Finset.card_erase_of_mem huvτ.1]
            have hpos : 1 ≤ τ.card := Finset.card_pos.mpr ⟨u, huvτ.1⟩
            omega
      · refine ⟨τ.map someEmb, ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, oldPart_map_some,
            none_notMem_map_some, ↓reduceIte]
          exact ⟨huvτ, hτ⟩
        · intro x hx
          cases x with
          | none => exact absurd hx hn
          | some w => exact Finset.mem_map.mpr ⟨w, hsub (mem_oldPart.mpr hx), rfl⟩
        · rw [Finset.card_map, hcard]
  linForms :=
    { carrier := {f : Option V → ℝ |
        f none = f (some u) + f (some v) ∧ (f ∘ some) ∈ S.linForms}
      add_mem' := fun {f g} hf hg ↦
        ⟨by simp only [Pi.add_apply]; linarith [hf.1, hg.1], S.linForms.add_mem hf.2 hg.2⟩
      zero_mem' := ⟨by simp, S.linForms.zero_mem⟩
      smul_mem' := fun r {f} hf ↦
        ⟨by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * hf.1,
          S.linForms.smul_mem r hf.2⟩ }
  simplicial {σ} hσ w := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    by_cases hn : none ∈ σ
    · simp only [hn, ↓reduceIte] at hσ
      by_cases hu : u ∈ oldPart σ
      · have hv : v ∉ oldPart σ := fun hv ↦ hσ.1 ⟨hu, hv⟩
        let c : V → ℝ := fun x ↦
          if x = v then w none - w (some u)
          else if x ∈ oldPart σ then w (some x) else 0
        obtain ⟨g, hg, hgc⟩ := S.simplicial hσ.2 c
        refine ⟨Option.elim' (g u + g v) g, ⟨rfl, hg⟩, fun x hx ↦ ?_⟩
        cases x with
        | none =>
          have hgu : g u = w (some u) := by
            rw [hgc u (Finset.mem_insert_self u _)]
            simp [c, huv_ne, mem_oldPart.mp hu]
          have hgv : g v = w none - w (some u) := by
            rw [hgc v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))]
            simp [c]
          simp only [Option.elim'_none, hgu, hgv]; ring
        | some z =>
          have hz : z ∈ oldPart σ := mem_oldPart.mpr hx
          have hzv : z ≠ v := fun h ↦ hv (h ▸ hz)
          rw [Option.elim'_some,
            hgc z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))]
          simp [c, hzv, hx]
      · let c : V → ℝ := fun x ↦
          if x = u then w none - (if v ∈ oldPart σ then w (some v) else 0)
          else if x ∈ oldPart σ then w (some x) else 0
        obtain ⟨g, hg, hgc⟩ := S.simplicial hσ.2 c
        refine ⟨Option.elim' (g u + g v) g, ⟨rfl, hg⟩, fun x hx ↦ ?_⟩
        cases x with
        | none =>
          have hgu : g u = w none - (if v ∈ oldPart σ then w (some v) else 0) := by
            rw [hgc u (Finset.mem_insert_self u _)]
            simp [c]
          have hgv : g v = if v ∈ oldPart σ then w (some v) else 0 := by
            rw [hgc v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))]
            simp [c, huv_ne.symm]
          simp only [Option.elim'_none, hgu, hgv]; ring
        | some z =>
          have hz : z ∈ oldPart σ := mem_oldPart.mpr hx
          have hzu : z ≠ u := fun h ↦ hu (h ▸ hz)
          rw [Option.elim'_some,
            hgc z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))]
          simp [c, hzu, hx]
    · simp only [hn, ↓reduceIte] at hσ
      obtain ⟨g, hg, hgw⟩ := S.simplicial hσ.2 (w ∘ some)
      refine ⟨Option.elim' (g u + g v) g, ⟨rfl, hg⟩, fun x hx ↦ ?_⟩
      cases x with
      | none => exact absurd hx hn
      | some z => exact hgw z (mem_oldPart.mpr hx)

@[simp] lemma subdiv_dim (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).dim = S.dim := rfl

lemma mem_subdiv_cones_iff (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {σ : Finset (Option V)} :
    σ ∈ (S.subdiv u v huv_ne huv_cone).cones ↔
      ¬(u ∈ oldPart σ ∧ v ∈ oldPart σ) ∧
      (if none ∈ σ then insert u (insert v (oldPart σ)) ∈ S.cones
        else oldPart σ ∈ S.cones) := by
  simp [subdiv]

lemma mem_subdiv_cones_of_mem_none (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {σ : Finset (Option V)} (hn : none ∈ σ) :
    σ ∈ (S.subdiv u v huv_ne huv_cone).cones ↔
      ¬(u ∈ oldPart σ ∧ v ∈ oldPart σ) ∧ insert u (insert v (oldPart σ)) ∈ S.cones := by
  rw [mem_subdiv_cones_iff]; simp only [hn, ↓reduceIte]

lemma mem_subdiv_cones_of_notMem_none (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {σ : Finset (Option V)} (hn : none ∉ σ) :
    σ ∈ (S.subdiv u v huv_ne huv_cone).cones ↔
      ¬(u ∈ oldPart σ ∧ v ∈ oldPart σ) ∧ oldPart σ ∈ S.cones := by
  rw [mem_subdiv_cones_iff]; simp only [hn, ↓reduceIte]

@[simp] lemma mem_subdiv_linForms_iff (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {f : Option V → ℝ} :
    f ∈ (S.subdiv u v huv_ne huv_cone).linForms ↔
      f none = f (some u) + f (some v) ∧ (f ∘ some) ∈ S.linForms :=
  Iff.rfl

/-- Symmetry isomorphism `S.subdiv u v ≅ S.subdiv v u`. -/
def subdivSwapIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    FanIso (S.subdiv u v huv_ne huv_cone)
      (S.subdiv v u huv_ne.symm (by rwa [Finset.pair_comm])) where
  toEquiv := Equiv.refl (Option V)
  dim_eq := rfl
  cones_iff σ := by
    have hmap : σ.map (Equiv.refl (Option V)).toEmbedding = σ := by ext x; simp
    rw [hmap, mem_subdiv_cones_iff, mem_subdiv_cones_iff, and_comm (a := u ∈ oldPart σ),
      Finset.insert_comm u v]
  linForms_iff f := by
    rw [mem_subdiv_linForms_iff, mem_subdiv_linForms_iff]
    simp only [Equiv.coe_refl, Function.comp_id, add_comm]

private lemma subdiv_bal_none_in_one_missing {S : SimplicialFan V} (hS : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    {τ : Finset (Option V)} (hτ : τ ∈ (S.subdiv u v huv_ne huv_cone).cones)
    (hcard : τ.card + 1 = S.dim) (hn : none ∈ τ)
    (hv : v ∈ oldPart τ) (hu : u ∉ oldPart τ)
    {f : Option V → ℝ} (hf : f ∈ (S.subdiv u v huv_ne huv_cone).linForms)
    (hfz : ∀ x ∈ τ, f x = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Option V ↦
      x ∉ τ ∧ insert x τ ∈ (S.subdiv u v huv_ne huv_cone).cones), f x = 0 := by
  rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ hn] at hτ
  rw [mem_subdiv_linForms_iff] at hf
  let α : Finset V := insert u (oldPart τ)
  have hα_eq : insert u (insert v (oldPart τ)) = α := by
    rw [Finset.insert_eq_of_mem hv]
  have hα_mem : α ∈ S.cones := hα_eq ▸ hτ.2
  have hα_card : α.card + 1 = S.dim := by
    have h1 := card_eq_card_oldPart_add_one_of_mem hn
    rw [Finset.card_insert_of_notMem hu]; omega
  have hfu : f (some u) = 0 := by
    have hfn : f none = 0 := hfz none hn
    have hfv : f (some v) = 0 := hfz (some v) (mem_oldPart.mp hv)
    linarith [hf.1]
  have hg_zero : ∀ w ∈ α, (f ∘ some) w = 0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hfu
    · exact hfz (some w) (mem_oldPart.mp hw')
  have hbal := hS α hα_mem hα_card (f ∘ some) hf.2 hg_zero
  rw [← hbal]
  refine (Finset.sum_nbij some ?_ (fun _ _ _ _ h ↦ Option.some.inj h) ?_ (fun _ _ ↦ rfl)).symm
  · intro w hw
    obtain ⟨hw_not, hw_ins⟩ := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := fun h ↦ hw_not (h ▸ Finset.mem_insert_self u _)
    have hwo : w ∉ oldPart τ := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hwo (mem_oldPart.mpr h), ?_⟩
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn), oldPart_insert_some]
    refine ⟨fun ⟨hu', _⟩ ↦ by
      rcases Finset.mem_insert.mp hu' with h1 | h2
      · exact hwu h1.symm
      · exact hu h2, ?_⟩
    have hEq : insert u (insert v (insert w (oldPart τ))) = insert w α := by
      dsimp only [α]
      rw [Finset.insert_comm v w, Finset.insert_eq_of_mem hv, Finset.insert_comm u w]
    rw [hEq]; exact hw_ins
  · intro x hx
    obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
    cases x with
    | none => exact absurd hn hx_not
    | some w =>
      rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
        oldPart_insert_some] at hx_ins
      have hwu : w ≠ u := fun h ↦ hx_ins.1 ⟨h ▸ Finset.mem_insert_self w _,
        Finset.mem_insert_of_mem hv⟩
      have hwo : w ∉ oldPart τ := fun h ↦ hx_not (mem_oldPart.mp h)
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_, ?_⟩, rfl⟩
      · rcases Finset.mem_insert.mp h with rfl | h2
        · exact hwu rfl
        · exact hwo h2
      · have hEq : insert u (insert v (insert w (oldPart τ))) = insert w α := by
          dsimp only [α]
          rw [Finset.insert_comm v w, Finset.insert_eq_of_mem hv, Finset.insert_comm u w]
        rw [hEq] at hx_ins
        exact hx_ins.2

private lemma subdiv_bal_none_out_one_in {S : SimplicialFan V} (hS : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    {τ : Finset (Option V)} (hτ : τ ∈ (S.subdiv u v huv_ne huv_cone).cones)
    (hcard : τ.card + 1 = S.dim) (hn : none ∉ τ)
    (hv : v ∈ oldPart τ) (hu : u ∉ oldPart τ)
    {f : Option V → ℝ} (hf : f ∈ (S.subdiv u v huv_ne huv_cone).linForms)
    (hfz : ∀ x ∈ τ, f x = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Option V ↦
      x ∉ τ ∧ insert x τ ∈ (S.subdiv u v huv_ne huv_cone).cones), f x = 0 := by
  rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ hn] at hτ
  rw [mem_subdiv_linForms_iff] at hf
  let α : Finset V := oldPart τ
  have hα_card : α.card + 1 = S.dim := by
    rw [← card_eq_card_oldPart_of_notMem hn]; exact hcard
  have hfv : f (some v) = 0 := hfz (some v) (mem_oldPart.mp hv)
  have hfnone : f none = f (some u) := by linarith [hf.1]
  have hbal := hS α hτ.2 hα_card (f ∘ some) hf.2
    (fun w hw ↦ hfz (some w) (mem_oldPart.mp hw))
  rw [← hbal]
  let φ : V → Option V := fun w ↦ if w = u then none else some w
  refine (Finset.sum_nbij φ ?_ ?_ ?_ ?_).symm
  · intro w hw
    obtain ⟨hw_not, hw_ins⟩ := (Finset.mem_filter.mp hw).2
    by_cases hwu : w = u
    · subst hwu
      simp only [φ, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hn, ?_⟩
      rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none τ),
        oldPart_insert_none]
      refine ⟨hτ.1, ?_⟩
      rwa [Finset.insert_eq_of_mem hv]
    · simp only [φ, hwu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ hw_not (mem_oldPart.mpr h), ?_⟩
      rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]), oldPart_insert_some]
      refine ⟨fun ⟨hu', _⟩ ↦ by
        rcases Finset.mem_insert.mp hu' with h1 | h2
        · exact hwu h1.symm
        · exact hu h2, hw_ins⟩
  · intro w₁ _ w₂ _ hEq
    dsimp only [φ] at hEq
    by_cases h1 : w₁ = u <;> by_cases h2 : w₂ = u <;> simp_all
  · intro x hx
    obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
    cases x with
    | none =>
      rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none τ),
        oldPart_insert_none, Finset.insert_eq_of_mem hv] at hx_ins
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hx_ins.2⟩, by simp [φ]⟩
    | some w =>
      rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]), oldPart_insert_some] at hx_ins
      have hwu : w ≠ u := fun h ↦ hx_ins.1 ⟨h ▸ Finset.mem_insert_self w _,
        Finset.mem_insert_of_mem hv⟩
      refine ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ hx_not (mem_oldPart.mp h), hx_ins.2⟩, by simp [φ, hwu]⟩
  · intro w _
    dsimp only [φ]
    split_ifs with hwu
    · subst hwu; exact hfnone.symm
    · rfl

private lemma mem_subdiv_cones_swap (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) (σ : Finset (Option V)) :
    σ ∈ (S.subdiv u v huv_ne huv_cone).cones ↔
      σ ∈ (S.subdiv v u huv_ne.symm (by rwa [Finset.pair_comm])).cones := by
  rw [mem_subdiv_cones_iff, mem_subdiv_cones_iff, and_comm (a := u ∈ oldPart σ),
    Finset.insert_comm u v]

private lemma subdiv_bal_none_in_both_out {S : SimplicialFan V}
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    {τ : Finset (Option V)} (hτ : τ ∈ (S.subdiv u v huv_ne huv_cone).cones)
    (hcard : τ.card + 1 = S.dim) (hn : none ∈ τ)
    (hu : u ∉ oldPart τ) (hv : v ∉ oldPart τ)
    {f : Option V → ℝ} (hf : f ∈ (S.subdiv u v huv_ne huv_cone).linForms)
    (hfz : ∀ x ∈ τ, f x = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Option V ↦
      x ∉ τ ∧ insert x τ ∈ (S.subdiv u v huv_ne huv_cone).cones), f x = 0 := by
  have hτ' := (mem_subdiv_cones_of_mem_none _ _ _ _ _ hn).mp hτ
  have hfn : f none = 0 := hfz none hn
  have hcard_uv : (insert u (insert v (oldPart τ))).card = S.dim := by
    have h1 := card_eq_card_oldPart_add_one_of_mem hn
    rw [Finset.card_insert_of_notMem (by simp [huv_ne, hu]), Finset.card_insert_of_notMem hv]
    omega
  have hfilt : (Finset.univ.filter fun x : Option V ↦
        x ∉ τ ∧ insert x τ ∈ (S.subdiv u v huv_ne huv_cone).cones) =
      {some u, some v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx_not, hx_ins⟩
      cases x with
      | none => exact absurd hn hx_not
      | some w =>
        by_cases hwu : w = u
        · exact Or.inl (congrArg some hwu)
        · by_cases hwv : w = v
          · exact Or.inr (congrArg some hwv)
          · exfalso
            rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
              oldPart_insert_some] at hx_ins
            have hwo : w ∉ oldPart τ := fun h ↦ hx_not (mem_oldPart.mp h)
            rw [Finset.insert_comm v w, Finset.insert_comm u w] at hx_ins
            have hle := S.card_le_dim hx_ins.2
            rw [Finset.card_insert_of_notMem (by simp [hwu, hwv, hwo]), hcard_uv] at hle
            omega
    · rintro (rfl | rfl)
      · refine ⟨fun h ↦ hu (mem_oldPart.mpr h), ?_⟩
        rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
          oldPart_insert_some]
        refine ⟨fun ⟨_, h⟩ ↦ by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact huv_ne h1.symm
          · exact hv h2, ?_⟩
        rw [Finset.insert_comm v u, Finset.insert_idem]
        exact hτ'.2
      · refine ⟨fun h ↦ hv (mem_oldPart.mpr h), ?_⟩
        rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
          oldPart_insert_some]
        refine ⟨fun ⟨h, _⟩ ↦ by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact huv_ne h1
          · exact hu h2, ?_⟩
        rw [Finset.insert_idem]
        exact hτ'.2
  rw [hfilt, Finset.sum_pair (fun h ↦ huv_ne (Option.some.inj h))]
  rw [mem_subdiv_linForms_iff] at hf
  linarith [hf.1, hfn]

private lemma subdiv_bal_none_out_both_out {S : SimplicialFan V} (hS : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    {τ : Finset (Option V)} (hτ : τ ∈ (S.subdiv u v huv_ne huv_cone).cones)
    (hcard : τ.card + 1 = S.dim) (hn : none ∉ τ)
    (hu : u ∉ oldPart τ) (hv : v ∉ oldPart τ)
    {f : Option V → ℝ} (hf : f ∈ (S.subdiv u v huv_ne huv_cone).linForms)
    (hfz : ∀ x ∈ τ, f x = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Option V ↦
      x ∉ τ ∧ insert x τ ∈ (S.subdiv u v huv_ne huv_cone).cones), f x = 0 := by
  have hτ' := (mem_subdiv_cones_of_notMem_none _ _ _ _ _ hn).mp hτ
  rw [mem_subdiv_linForms_iff] at hf
  have hα_card : (oldPart τ).card + 1 = S.dim := by
    rw [← card_eq_card_oldPart_of_notMem hn]; exact hcard
  have hbal := hS (oldPart τ) hτ'.2 hα_card (f ∘ some) hf.2
    (fun w hw ↦ hfz (some w) (mem_oldPart.mp hw))
  rw [← hbal]
  refine (Finset.sum_nbij some ?_ (fun _ _ _ _ h ↦ Option.some.inj h) ?_
    (fun _ _ ↦ rfl)).symm
  · intro w hw
    obtain ⟨hw_not, hw_ins⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ hw_not (mem_oldPart.mpr h), ?_⟩
    rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]), oldPart_insert_some]
    refine ⟨fun ⟨hu', hv'⟩ ↦ ?_, hw_ins⟩
    rcases Finset.mem_insert.mp hu' with rfl | h1
    · rcases Finset.mem_insert.mp hv' with h2 | h2
      · exact huv_ne h2.symm
      · exact hv h2
    · exact hu h1
  · intro x hx
    obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
    cases x with
    | none =>
      exfalso
      rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none τ),
        oldPart_insert_none] at hx_ins
      have hle := S.card_le_dim hx_ins.2
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, hu]),
        Finset.card_insert_of_notMem hv] at hle
      omega
    | some w =>
      rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]),
        oldPart_insert_some] at hx_ins
      exact ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ hx_not (mem_oldPart.mp h), hx_ins.2⟩, rfl⟩

/-- Balancing is preserved under 2-cone stellar subdivision. -/
lemma IsBalanced.subdiv {S : SimplicialFan V} (hS : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).IsBalanced := by
  intro τ hτ hcard f hf hfz
  rw [subdiv_dim] at hcard
  by_cases hn : none ∈ τ
  · by_cases hv : v ∈ oldPart τ
    · have hu : u ∉ oldPart τ :=
        fun hu ↦ ((mem_subdiv_cones_iff _ _ _ _ _).mp hτ).1 ⟨hu, hv⟩
      exact subdiv_bal_none_in_one_missing hS u v huv_ne huv_cone hτ hcard hn hv hu hf hfz
    · by_cases hu : u ∈ oldPart τ
      · have hswap := subdiv_bal_none_in_one_missing hS v u huv_ne.symm
          (by rwa [Finset.pair_comm])
          ((mem_subdiv_cones_swap S u v huv_ne huv_cone τ).mp hτ) hcard hn hu hv
          (by
            rw [mem_subdiv_linForms_iff] at hf ⊢
            exact ⟨by linarith [hf.1], hf.2⟩)
          hfz
        rw [← hswap]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_subdiv_cones_swap S u v huv_ne huv_cone (insert x τ)]
      · exact subdiv_bal_none_in_both_out u v huv_ne huv_cone hτ hcard hn hu hv hf hfz
  · by_cases hv : v ∈ oldPart τ
    · have hu : u ∉ oldPart τ :=
        fun hu ↦ ((mem_subdiv_cones_iff _ _ _ _ _).mp hτ).1 ⟨hu, hv⟩
      exact subdiv_bal_none_out_one_in hS u v huv_ne huv_cone hτ hcard hn hv hu hf hfz
    · by_cases hu : u ∈ oldPart τ
      · have hswap := subdiv_bal_none_out_one_in hS v u huv_ne.symm
          (by rwa [Finset.pair_comm])
          ((mem_subdiv_cones_swap S u v huv_ne huv_cone τ).mp hτ) hcard hn hu hv
          (by
            rw [mem_subdiv_linForms_iff] at hf ⊢
            exact ⟨by linarith [hf.1], hf.2⟩)
          hfz
        rw [← hswap]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_subdiv_cones_swap S u v huv_ne huv_cone (insert x τ)]
      · exact subdiv_bal_none_out_both_out hS u v huv_ne huv_cone hτ hcard hn hu hv hf hfz

/-! ### 2. Pullback Homomorphism, Quadratic Relation, and Top-Degree Invariance -/

/-- Pullback algebra homomorphism `π^* : S.ChowRing →ₐ[ℝ] (S.subdiv u v).ChowRing`,
sending `x_u ↦ x_{some u} + x_{none}`, `x_v ↦ x_{some v} + x_{none}`, and `x_w ↦ x_{some w}`
for `w ≠ u, v`. -/
noncomputable def subdivPull (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    S.ChowRing →ₐ[ℝ] (S.subdiv u v huv_ne huv_cone).ChowRing :=
  let S' := S.subdiv u v huv_ne huv_cone
  let φ : V → S'.ChowRing := fun w ↦
    if w = u ∨ w = v then S'.rayClass (some w) + S'.rayClass none
    else S'.rayClass (some w)
  have hprod_other : ∀ (τ : Finset V), u ∉ τ → v ∉ τ →
      ∏ w ∈ τ, φ w = S'.coneMonomial (τ.map someEmb) := by
    intro τ hu hv
    rw [coneMonomial_def, Finset.prod_map]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
    have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [φ, hwu, hwv]
  S.liftChowHom φ
    (fun τ hτ ↦ by
      have huv_zero : S'.rayClass (some u) * S'.rayClass (some v) = 0 := by
        have hnot : ({some u, some v} : Finset (Option V)) ∉ S'.cones := by
          rw [mem_subdiv_cones_iff]
          intro h; exact h.1 ⟨by simp, by simp⟩
        have h0 := S'.coneMonomial_eq_zero_of_notMem hnot
        rw [coneMonomial_def, Finset.prod_pair (fun h ↦ huv_ne (Option.some.inj h))] at h0
        exact h0
      have hnone_van : ∀ (σ : Finset V), u ∉ σ → v ∉ σ →
          insert u (insert v σ) ∉ S.cones →
          S'.rayClass none * S'.coneMonomial (σ.map someEmb) = 0 := by
        intro σ hu hv hnot
        have hnot' : insert none (σ.map someEmb) ∉ S'.cones := by
          rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self _ _),
            oldPart_insert_none, oldPart_map_some]
          exact fun h ↦ hnot h.2
        have h0 := S'.coneMonomial_eq_zero_of_notMem hnot'
        rw [coneMonomial_def, Finset.prod_insert (none_notMem_map_some _), ← coneMonomial_def]
          at h0
        exact h0
      by_cases hu : u ∈ τ
      · by_cases hv : v ∈ τ
        · let σ := (τ.erase u).erase v
          have huσ : u ∉ σ := by simp [σ]
          have hvσ : v ∉ σ := by simp [σ]
          have hτ_eq : τ = insert u (insert v σ) := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨huv_ne.symm, hv⟩),
              Finset.insert_erase hu]
          have hprod : ∏ w ∈ τ, φ w =
              (S'.rayClass (some u) + S'.rayClass none) *
                (S'.rayClass (some v) + S'.rayClass none) *
                S'.coneMonomial (σ.map someEmb) := by
            conv_lhs => rw [hτ_eq]
            rw [Finset.prod_insert (by simp [σ, huv_ne]),
              Finset.prod_insert (by simp [σ]), hprod_other σ huσ hvσ, mul_assoc]
            simp [φ]
          rw [hprod]
          have h0 := hnone_van σ huσ hvσ (hτ_eq ▸ hτ)
          calc (S'.rayClass (some u) + S'.rayClass none) *
                  (S'.rayClass (some v) + S'.rayClass none) *
                  S'.coneMonomial (σ.map someEmb)
              = (S'.rayClass (some u) * S'.rayClass (some v)) *
                    S'.coneMonomial (σ.map someEmb) +
                  (S'.rayClass (some u) + S'.rayClass (some v) + S'.rayClass none) *
                    (S'.rayClass none * S'.coneMonomial (σ.map someEmb)) := by ring
            _ = 0 := by rw [huv_zero, h0, zero_mul, mul_zero, add_zero]
        · let σ := τ.erase u
          have huσ : u ∉ σ := Finset.notMem_erase u τ
          have hvσ : v ∉ σ := fun h ↦ hv (Finset.mem_of_mem_erase h)
          have hτ_eq : τ = insert u σ := (Finset.insert_erase hu).symm
          have hprod : ∏ w ∈ τ, φ w =
              S'.coneMonomial (τ.map someEmb) +
                S'.rayClass none * S'.coneMonomial (σ.map someEmb) := by
            conv_lhs => rw [hτ_eq]
            rw [Finset.prod_insert huσ, hprod_other σ huσ hvσ]
            simp only [φ, true_or, ↓reduceIte, add_mul]
            congr 1
            rw [hτ_eq, Finset.map_insert, coneMonomial_def, coneMonomial_def,
              Finset.prod_insert (by simp [someEmb, huσ])]; rfl
          have hnot1 : τ.map someEmb ∉ S'.cones := by
            rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _),
              oldPart_map_some]
            exact fun h ↦ hτ h.2
          have hnot2 : insert u (insert v σ) ∉ S.cones := fun h ↦
            hτ (S.down_closed h (by
              rw [hτ_eq]
              exact Finset.insert_subset_insert u (Finset.subset_insert v _)))
          rw [hprod, S'.coneMonomial_eq_zero_of_notMem hnot1,
            hnone_van σ huσ hvσ hnot2, add_zero]
      · by_cases hv : v ∈ τ
        · let σ := τ.erase v
          have huσ : u ∉ σ := fun h ↦ hu (Finset.mem_of_mem_erase h)
          have hvσ : v ∉ σ := Finset.notMem_erase v τ
          have hτ_eq : τ = insert v σ := (Finset.insert_erase hv).symm
          have hprod : ∏ w ∈ τ, φ w =
              S'.coneMonomial (τ.map someEmb) +
                S'.rayClass none * S'.coneMonomial (σ.map someEmb) := by
            conv_lhs => rw [hτ_eq]
            rw [Finset.prod_insert hvσ, hprod_other σ huσ hvσ]
            simp only [φ, or_true, ↓reduceIte, add_mul]
            congr 1
            rw [hτ_eq, Finset.map_insert, coneMonomial_def, coneMonomial_def,
              Finset.prod_insert (by simp [someEmb, hvσ])]; rfl
          have hnot1 : τ.map someEmb ∉ S'.cones := by
            rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _),
              oldPart_map_some]
            exact fun h ↦ hτ h.2
          have hnot2 : insert u (insert v σ) ∉ S.cones := fun h ↦
            hτ (S.down_closed h (by rw [hτ_eq]; exact Finset.subset_insert u _))
          rw [hprod, S'.coneMonomial_eq_zero_of_notMem hnot1,
            hnone_van σ huσ hvσ hnot2, add_zero]
        · rw [hprod_other τ hu hv]
          have hnot1 : τ.map someEmb ∉ S'.cones := by
            rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _),
              oldPart_map_some]
            exact fun h ↦ hτ h.2
          exact S'.coneMonomial_eq_zero_of_notMem hnot1)
    (fun g hg ↦ by
      let g' : Option V → ℝ := Option.elim' (g u + g v) g
      have hg' : g' ∈ S'.linForms := by
        rw [mem_subdiv_linForms_iff]
        exact ⟨rfl, hg⟩
      have hrel := S'.sum_smul_rayClass_eq_zero hg'
      rw [Fintype.sum_option] at hrel
      simp only [g', Option.elim'_none, Option.elim'_some] at hrel
      have hsum : ∑ w : V, g w • φ w =
          (g u + g v) • S'.rayClass none + ∑ w : V, g w • S'.rayClass (some w) := by
        have hdiff : ∑ w : V, g w • φ w - ∑ w : V, g w • S'.rayClass (some w) =
            (g u + g v) • S'.rayClass none := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ w : V, g w • φ w - g w • S'.rayClass (some w) =
              if w = u ∨ w = v then g w • S'.rayClass none else 0 := by
            intro w
            dsimp only [φ]
            split_ifs
            · rw [smul_add, add_sub_cancel_left]
            · exact sub_self _
          simp_rw [hterm, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun w : V ↦ w = u ∨ w = v) = {u, v} := by
            ext w; simp
          rw [hfilt, Finset.sum_pair huv_ne, ← add_smul]
        exact eq_add_of_sub_eq hdiff
      rw [hsum, hrel])

@[simp] lemma subdivPull_rayClass_u (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    S.subdivPull u v huv_ne huv_cone (S.rayClass u) =
      (S.subdiv u v huv_ne huv_cone).rayClass (some u) +
        (S.subdiv u v huv_ne huv_cone).rayClass none := by
  simp [subdivPull]

@[simp] lemma subdivPull_rayClass_v (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    S.subdivPull u v huv_ne huv_cone (S.rayClass v) =
      (S.subdiv u v huv_ne huv_cone).rayClass (some v) +
        (S.subdiv u v huv_ne huv_cone).rayClass none := by
  simp [subdivPull]

lemma subdivPull_rayClass_of_ne (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    S.subdivPull u v huv_ne huv_cone (S.rayClass w) =
      (S.subdiv u v huv_ne huv_cone).rayClass (some w) := by
  simp [subdivPull, hwu, hwv]

lemma subdivPull_coneMonomial_of_notMem (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {σ : Finset V} (hu : u ∉ σ) (hv : v ∉ σ) :
    S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ) =
      (S.subdiv u v huv_ne huv_cone).coneMonomial (σ.map someEmb) := by
  rw [coneMonomial_def, map_prod, coneMonomial_def, Finset.prod_map]
  refine Finset.prod_congr rfl fun w hw ↦
    S.subdivPull_rayClass_of_ne u v huv_ne huv_cone
      (fun h ↦ hu (h ▸ hw)) (fun h ↦ hv (h ▸ hw))

lemma subdivPull_mem_piece (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {k : ℕ} {x : S.ChowRing}
    (hx : x ∈ S.piece k) :
    S.subdivPull u v huv_ne huv_cone x ∈ (S.subdiv u v huv_ne huv_cone).piece k := by
  let S' := S.subdiv u v huv_ne huv_cone
  rw [S.piece_eq_span_coneMonomial k] at hx
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact (S'.piece k).add_mem ih₁ ih₂)
    (fun r _ _ ih ↦ by rw [map_smul]; exact (S'.piece k).smul_mem r ih) hx
  obtain ⟨σ, _, hcard, rfl⟩ := hy
  rw [coneMonomial_def, map_prod]
  suffices hprod : ∀ s : Finset V,
      ∏ w ∈ s, S.subdivPull u v huv_ne huv_cone (S.rayClass w) ∈ S'.piece s.card by
    rw [← hcard]; exact hprod σ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    exact SetLike.GradedOne.one_mem
  | insert w t hw ih =>
    rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw, add_comm]
    have h1 : S.subdivPull u v huv_ne huv_cone (S.rayClass w) ∈ S'.piece 1 := by
      by_cases hwu : w = u
      · subst hwu; rw [subdivPull_rayClass_u]
        exact (S'.piece 1).add_mem (S'.rayClass_mem_one _) (S'.rayClass_mem_one _)
      · by_cases hwv : w = v
        · subst hwv; rw [subdivPull_rayClass_v]
          exact (S'.piece 1).add_mem (S'.rayClass_mem_one _) (S'.rayClass_mem_one _)
        · rw [S.subdivPull_rayClass_of_ne u v huv_ne huv_cone hwu hwv]
          exact S'.rayClass_mem_one _
    exact SetLike.GradedMul.mul_mem h1 ih

/-- Degree-`k` graded piece map induced by `subdivPull`. -/
noncomputable def subdivPullPiece (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) (k : ℕ) :
    S.piece k →ₗ[ℝ] (S.subdiv u v huv_ne huv_cone).piece k where
  toFun x := ⟨S.subdivPull u v huv_ne huv_cone x.1,
    S.subdivPull_mem_piece u v huv_ne huv_cone x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

lemma subdiv_rayClass_some_u_mul_some_v (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).rayClass (some u) *
      (S.subdiv u v huv_ne huv_cone).rayClass (some v) = 0 := by
  have hnot : ({some u, some v} : Finset (Option V)) ∉
      (S.subdiv u v huv_ne huv_cone).cones := by
    rw [mem_subdiv_cones_iff]; intro h; exact h.1 ⟨by simp, by simp⟩
  have h0 := (S.subdiv u v huv_ne huv_cone).coneMonomial_eq_zero_of_notMem hnot
  rw [coneMonomial_def, Finset.prod_pair (fun h ↦ huv_ne (Option.some.inj h))] at h0
  exact h0

/-- The fundamental quadratic relation `(x_{none} - π^* x_u)(x_{none} - π^* x_v) = 0`. -/
lemma subdiv_quad_rel (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    ((S.subdiv u v huv_ne huv_cone).rayClass none -
        S.subdivPull u v huv_ne huv_cone (S.rayClass u)) *
      ((S.subdiv u v huv_ne huv_cone).rayClass none -
        S.subdivPull u v huv_ne huv_cone (S.rayClass v)) = 0 := by
  rw [subdivPull_rayClass_u, subdivPull_rayClass_v]
  have h1 : (S.subdiv u v huv_ne huv_cone).rayClass none -
      ((S.subdiv u v huv_ne huv_cone).rayClass (some u) +
        (S.subdiv u v huv_ne huv_cone).rayClass none) =
      -(S.subdiv u v huv_ne huv_cone).rayClass (some u) := by ring
  have h2 : (S.subdiv u v huv_ne huv_cone).rayClass none -
      ((S.subdiv u v huv_ne huv_cone).rayClass (some v) +
        (S.subdiv u v huv_ne huv_cone).rayClass none) =
      -(S.subdiv u v huv_ne huv_cone).rayClass (some v) := by ring
  rw [h1, h2, neg_mul_neg]
  exact S.subdiv_rayClass_some_u_mul_some_v u v huv_ne huv_cone

/-- Elimination of `x_{some u} * x_{none}` via `π^*(x_u x_v)` and `π^*(x_v) * x_{none}`. -/
lemma subdiv_rayClass_some_u_mul_none (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).rayClass (some u) *
        (S.subdiv u v huv_ne huv_cone).rayClass none =
      S.subdivPull u v huv_ne huv_cone (S.rayClass u * S.rayClass v) -
        S.subdivPull u v huv_ne huv_cone (S.rayClass v) *
          (S.subdiv u v huv_ne huv_cone).rayClass none := by
  rw [map_mul, subdivPull_rayClass_u, subdivPull_rayClass_v]
  have h0 := S.subdiv_rayClass_some_u_mul_some_v u v huv_ne huv_cone
  linear_combination -h0

/-- Elimination of `x_{some v} * x_{none}` via `π^*(x_u x_v)` and `π^*(x_u) * x_{none}`. -/
lemma subdiv_rayClass_some_v_mul_none (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).rayClass (some v) *
        (S.subdiv u v huv_ne huv_cone).rayClass none =
      S.subdivPull u v huv_ne huv_cone (S.rayClass u * S.rayClass v) -
        S.subdivPull u v huv_ne huv_cone (S.rayClass u) *
          (S.subdiv u v huv_ne huv_cone).rayClass none := by
  rw [map_mul, subdivPull_rayClass_u, subdivPull_rayClass_v]
  have h0 := S.subdiv_rayClass_some_u_mul_some_v u v huv_ne huv_cone
  linear_combination -h0

/-- Top-degree invariance under 2-cone stellar subdivision: `deg_{S'}(π^*(x)) = deg_S(x)`. -/
theorem balancedDeg_subdivPull {S : SimplicialFan V} (hS : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (x : S.piece S.dim) :
    (S.subdiv u v huv_ne huv_cone).balancedDeg (hS.subdiv u v huv_ne huv_cone)
        (S.subdivPullPiece u v huv_ne huv_cone S.dim x) =
      S.balancedDeg hS x := by
  let S' := S.subdiv u v huv_ne huv_cone
  let φ : S.piece S.dim →ₗ[ℝ] ℝ :=
    (S'.balancedDeg (hS.subdiv u v huv_ne huv_cone)).comp
      (S.subdivPullPiece u v huv_ne huv_cone S.dim)
  have hφ : φ = S.balancedDeg hS := by
    refine S.balancedDeg_eq_of_coneMonomial hS φ fun σ hσ hc ↦ ?_
    change S'.balancedDeg (hS.subdiv u v huv_ne huv_cone)
      ⟨S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ), _⟩ = 1
    by_cases hu : u ∈ σ
    · by_cases hv : v ∈ σ
      · let σ' := (σ.erase u).erase v
        have huσ' : u ∉ σ' := by simp [σ']
        have hvσ' : v ∉ σ' := by simp [σ']
        have hσ_eq : σ = insert u (insert v σ') := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨huv_ne.symm, hv⟩),
            Finset.insert_erase hu]
        obtain ⟨g, hg_mem, hg_eq⟩ := S.simplicial hσ (fun w ↦ if w = u then 1 else 0)
        have hgu : g u = 1 := by simpa using hg_eq u hu
        have hgv : g v = 0 := by simpa [huv_ne.symm] using hg_eq v hv
        have hg_σ' : ∀ w ∈ σ', g w = 0 := fun w hw ↦ by
          have hwu : w ≠ u := fun h ↦ huσ' (h ▸ hw)
          have hwσ : w ∈ σ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          simpa [hwu] using hg_eq w hwσ
        let g' : Option V → ℝ := Option.elim' (g u + g v) g
        have hg' : g' ∈ S'.linForms := by
          rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hg_mem⟩
        have hrel := S'.sum_smul_rayClass_eq_zero hg'
        rw [Fintype.sum_option] at hrel
        simp only [g', Option.elim'_none, Option.elim'_some, hgu, hgv, add_zero, one_smul]
          at hrel
        have hsum_split : ∑ w : V, g w • S'.rayClass (some w) =
            S'.rayClass (some u) +
              ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ∉ σ),
                g w • S'.rayClass (some w) := by
          have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : V ↦ w ∈ σ)
            (fun w ↦ g w • S'.rayClass (some w))).symm
          rw [hsplit]
          congr 1
          have hfilt : Finset.univ.filter (fun w : V ↦ w ∈ σ) = σ := by ext w; simp
          rw [hfilt, hσ_eq, Finset.sum_insert (by simp [σ', huv_ne]),
            Finset.sum_insert hvσ', hgu, hgv, one_smul, zero_smul, zero_add]
          have h0 : ∑ w ∈ σ', g w • S'.rayClass (some w) = 0 :=
            Finset.sum_eq_zero fun w hw ↦ by rw [hg_σ' w hw, zero_smul]
          rw [h0, add_zero]
        rw [hsum_split] at hrel
        have hnone_add_u : S'.rayClass none + S'.rayClass (some u) =
            -(∑ w ∈ Finset.univ.filter (fun w : V ↦ w ∉ σ),
                g w • S'.rayClass (some w)) :=
          eq_neg_of_add_eq_zero_left (by linear_combination hrel)
        have hkill : (S'.rayClass none + S'.rayClass (some u)) *
            (S'.rayClass none * S'.coneMonomial (σ'.map someEmb)) = 0 := by
          rw [hnone_add_u, neg_mul, Finset.sum_mul, neg_eq_zero]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hw_not : w ∉ σ := (Finset.mem_filter.mp hw).2
          have hwσ' : w ∉ σ' := fun h ↦ hw_not (by
            rw [hσ_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          rw [smul_mul_assoc]
          have hmon0 : S'.rayClass (some w) *
              (S'.rayClass none * S'.coneMonomial (σ'.map someEmb)) = 0 := by
            have hnot : insert (some w) (insert none (σ'.map someEmb)) ∉ S'.cones := by
              rw [mem_subdiv_cones_of_mem_none _ _ _ _ _
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self none _)),
                oldPart_insert_some, oldPart_insert_none, oldPart_map_some]
              intro h
              have hEq : insert u (insert v (insert w σ')) = insert w σ := by
                rw [hσ_eq]; ext z; simp only [Finset.mem_insert]; tauto
              rw [hEq] at h
              have hle := S.card_le_dim h.2
              rw [Finset.card_insert_of_notMem hw_not, hc] at hle; omega
            have h0 := S'.coneMonomial_eq_zero_of_notMem hnot
            rw [coneMonomial_def, Finset.prod_insert (by simp [someEmb, hwσ']),
              Finset.prod_insert (none_notMem_map_some _), ← coneMonomial_def] at h0
            exact h0
          rw [hmon0, smul_zero]
        let τ' : Finset (Option V) := insert none (insert (some v) (σ'.map someEmb))
        have hτ'_mem : τ' ∈ S'.cones := by
          rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
            oldPart_insert_none, oldPart_insert_some, oldPart_map_some]
          refine ⟨fun ⟨hu', _⟩ ↦ by
            rcases Finset.mem_insert.mp hu' with h1 | h2
            · exact huv_ne h1
            · exact huσ' h2, ?_⟩
          have hEq : insert u (insert v (insert v σ')) = σ := by
            rw [hσ_eq]; ext z; simp only [Finset.mem_insert]; tauto
          rw [hEq]; exact hσ
        have hτ'_card : τ'.card = S'.dim := by
          rw [subdiv_dim, ← hc, hσ_eq,
            Finset.card_insert_of_notMem (by simp [someEmb]),
            Finset.card_insert_of_notMem (by simp [someEmb, hvσ']), Finset.card_map,
            Finset.card_insert_of_notMem (by simp [σ', huv_ne]),
            Finset.card_insert_of_notMem hvσ']
        have hpull_eq : S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ) =
            S'.coneMonomial τ' := by
          have h1 : S.coneMonomial σ =
              S.rayClass u * (S.rayClass v * S.coneMonomial σ') := by
            conv_lhs => rw [hσ_eq]
            rw [coneMonomial_def, Finset.prod_insert (by simp [σ', huv_ne]),
              Finset.prod_insert hvσ', ← coneMonomial_def]
          rw [h1, map_mul, map_mul, subdivPull_rayClass_u, subdivPull_rayClass_v,
            S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone huσ' hvσ']
          have hτ'_mon : S'.coneMonomial τ' =
              S'.rayClass none * (S'.rayClass (some v) * S'.coneMonomial (σ'.map someEmb)) := by
            rw [coneMonomial_def, Finset.prod_insert (by simp [someEmb]),
              Finset.prod_insert (by simp [someEmb, hvσ']), ← coneMonomial_def]
          rw [hτ'_mon]
          have huv0 := S.subdiv_rayClass_some_u_mul_some_v u v huv_ne huv_cone
          linear_combination huv0 * S'.coneMonomial (σ'.map someEmb) + hkill
        have hsub : (⟨S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ),
            S.subdivPull_mem_piece u v huv_ne huv_cone (hc ▸ S.coneMonomial_mem_piece σ)⟩ :
            S'.piece S'.dim) =
            ⟨S'.coneMonomial τ', hτ'_card ▸ S'.coneMonomial_mem_piece τ'⟩ :=
          Subtype.ext hpull_eq
        rw [hsub]
        exact S'.balancedDeg_coneMonomial (hS.subdiv u v huv_ne huv_cone) hτ'_mem hτ'_card
      · let σ' := σ.erase u
        have huσ' : u ∉ σ' := Finset.notMem_erase u σ
        have hvσ' : v ∉ σ' := fun h ↦ hv (Finset.mem_of_mem_erase h)
        have hσ_eq : σ = insert u σ' := (Finset.insert_erase hu).symm
        have hnot_none : insert none (σ'.map someEmb) ∉ S'.cones := by
          rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
            oldPart_insert_none, oldPart_map_some]
          intro h
          have hEq : insert u (insert v σ') = insert v σ := by
            rw [hσ_eq, Finset.insert_comm]
          rw [hEq] at h
          have hle := S.card_le_dim h.2
          rw [Finset.card_insert_of_notMem hv, hc] at hle; omega
        have hnone0 : S'.rayClass none * S'.coneMonomial (σ'.map someEmb) = 0 := by
          have h0 := S'.coneMonomial_eq_zero_of_notMem hnot_none
          rw [coneMonomial_def, Finset.prod_insert (none_notMem_map_some _), ← coneMonomial_def]
            at h0
          exact h0
        have hpull_eq : S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ) =
            S'.coneMonomial (σ.map someEmb) := by
          have h1 : S.coneMonomial σ = S.rayClass u * S.coneMonomial σ' := by
            conv_lhs => rw [hσ_eq]
            rw [coneMonomial_def, Finset.prod_insert huσ', ← coneMonomial_def]
          rw [h1, map_mul, subdivPull_rayClass_u,
            S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone huσ' hvσ',
            add_mul, hnone0, add_zero, hσ_eq, Finset.map_insert, coneMonomial_def,
            coneMonomial_def, Finset.prod_insert (by simp [someEmb, huσ'])]; rfl
        have hσm : σ.map someEmb ∈ S'.cones := by
          rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _), oldPart_map_some]
          exact ⟨fun ⟨_, h⟩ ↦ hv h, hσ⟩
        have hσc : (σ.map someEmb).card = S'.dim := by rw [Finset.card_map, subdiv_dim, hc]
        have hsub : (⟨S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ),
            S.subdivPull_mem_piece u v huv_ne huv_cone (hc ▸ S.coneMonomial_mem_piece σ)⟩ :
            S'.piece S'.dim) =
            ⟨S'.coneMonomial (σ.map someEmb), hσc ▸ S'.coneMonomial_mem_piece _⟩ :=
          Subtype.ext hpull_eq
        rw [hsub]
        exact S'.balancedDeg_coneMonomial (hS.subdiv u v huv_ne huv_cone) hσm hσc
    · by_cases hv : v ∈ σ
      · let σ' := σ.erase v
        have huσ' : u ∉ σ' := fun h ↦ hu (Finset.mem_of_mem_erase h)
        have hvσ' : v ∉ σ' := Finset.notMem_erase v σ
        have hσ_eq : σ = insert v σ' := (Finset.insert_erase hv).symm
        have hnot_none : insert none (σ'.map someEmb) ∉ S'.cones := by
          rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
            oldPart_insert_none, oldPart_map_some]
          intro h
          have hEq : insert u (insert v σ') = insert u σ := by rw [hσ_eq]
          rw [hEq] at h
          have hle := S.card_le_dim h.2
          rw [Finset.card_insert_of_notMem hu, hc] at hle; omega
        have hnone0 : S'.rayClass none * S'.coneMonomial (σ'.map someEmb) = 0 := by
          have h0 := S'.coneMonomial_eq_zero_of_notMem hnot_none
          rw [coneMonomial_def, Finset.prod_insert (none_notMem_map_some _), ← coneMonomial_def]
            at h0
          exact h0
        have hpull_eq : S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ) =
            S'.coneMonomial (σ.map someEmb) := by
          have h1 : S.coneMonomial σ = S.rayClass v * S.coneMonomial σ' := by
            conv_lhs => rw [hσ_eq]
            rw [coneMonomial_def, Finset.prod_insert hvσ', ← coneMonomial_def]
          rw [h1, map_mul, subdivPull_rayClass_v,
            S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone huσ' hvσ',
            add_mul, hnone0, add_zero, hσ_eq, Finset.map_insert, coneMonomial_def,
            coneMonomial_def, Finset.prod_insert (by simp [someEmb, hvσ'])]; rfl
        have hσm : σ.map someEmb ∈ S'.cones := by
          rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _), oldPart_map_some]
          exact ⟨fun ⟨h, _⟩ ↦ hu h, hσ⟩
        have hσc : (σ.map someEmb).card = S'.dim := by rw [Finset.card_map, subdiv_dim, hc]
        have hsub : (⟨S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ),
            S.subdivPull_mem_piece u v huv_ne huv_cone (hc ▸ S.coneMonomial_mem_piece σ)⟩ :
            S'.piece S'.dim) =
            ⟨S'.coneMonomial (σ.map someEmb), hσc ▸ S'.coneMonomial_mem_piece _⟩ :=
          Subtype.ext hpull_eq
        rw [hsub]
        exact S'.balancedDeg_coneMonomial (hS.subdiv u v huv_ne huv_cone) hσm hσc
      · have hpull_eq := S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu hv
        have hσm : σ.map someEmb ∈ S'.cones := by
          rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (none_notMem_map_some _), oldPart_map_some]
          exact ⟨fun ⟨h, _⟩ ↦ hu h, hσ⟩
        have hσc : (σ.map someEmb).card = S'.dim := by rw [Finset.card_map, subdiv_dim, hc]
        have hsub : (⟨S.subdivPull u v huv_ne huv_cone (S.coneMonomial σ),
            S.subdivPull_mem_piece u v huv_ne huv_cone (hc ▸ S.coneMonomial_mem_piece σ)⟩ :
            S'.piece S'.dim) =
            ⟨S'.coneMonomial (σ.map someEmb), hσc ▸ S'.coneMonomial_mem_piece _⟩ :=
          Subtype.ext hpull_eq
        rw [hsub]
        exact S'.balancedDeg_coneMonomial (hS.subdiv u v huv_ne huv_cone) hσm hσc
  exact congrArg (fun f : S.piece S.dim →ₗ[ℝ] ℝ ↦ f x) hφ

/-! ### 3. Nef and Ample Pullbacks under Subdivision -/

/-- Pullback of a nef class under a 2-cone stellar subdivision is nef. -/
lemma IsNef.subdivPull {S : SimplicialFan V} {h : S.piece 1} (hh : S.IsNef h)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).IsNef (S.subdivPullPiece u v huv_ne huv_cone 1 h) := by
  let S' := S.subdiv u v huv_ne huv_cone
  have hrep : ∀ c : V → ℝ, (h : S.ChowRing) = ∑ w : V, c w • S.rayClass w →
      S.subdivPull u v huv_ne huv_cone h.1 =
        ∑ x : Option V, Option.elim' (c u + c v) c x • S'.rayClass x := by
    intro c hc
    rw [hc, map_sum, Fintype.sum_option]
    simp only [Option.elim'_none, Option.elim'_some]
    have hdiff : ∑ w : V, S.subdivPull u v huv_ne huv_cone (c w • S.rayClass w) -
        ∑ w : V, c w • S'.rayClass (some w) = (c u + c v) • S'.rayClass none := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ w : V,
          S.subdivPull u v huv_ne huv_cone (c w • S.rayClass w) -
            c w • S'.rayClass (some w) =
          if w = u ∨ w = v then c w • S'.rayClass none else 0 := by
        intro w
        rw [map_smul]
        by_cases hwu : w = u
        · subst hwu; simp [S', smul_add]
        · by_cases hwv : w = v
          · subst hwv; simp [S', smul_add]
          · rw [S.subdivPull_rayClass_of_ne u v huv_ne huv_cone hwu hwv]
            simp [S', hwu, hwv]
      simp_rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun w : V ↦ w = u ∨ w = v) = {u, v} := by ext w; simp
      rw [hfilt, Finset.sum_pair huv_ne, ← add_smul]
    exact eq_add_of_sub_eq hdiff
  intro τ hτ
  by_cases hn : none ∈ τ
  · rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ hn] at hτ
    let α := insert u (insert v (oldPart τ))
    obtain ⟨c, hc_eq, hc_zero, hc_nn⟩ := hh α hτ.2
    have hcu : c u = 0 := hc_zero u (Finset.mem_insert_self u _)
    have hcv : c v = 0 := hc_zero v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
    refine ⟨Option.elim' (c u + c v) c, hrep c hc_eq, ?_, ?_⟩
    · intro x hx
      cases x with
      | none => simp [hcu, hcv]
      | some w =>
        exact hc_zero w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_oldPart.mpr hx)))
    · intro x hx hi
      cases x with
      | none => exact absurd hn hx
      | some w =>
        by_cases hwα : w ∈ α
        · simp [hc_zero w hwα]
        · rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
            oldPart_insert_some] at hi
          have hEq : insert u (insert v (insert w (oldPart τ))) = insert w α := by
            ext z; simp only [α, Finset.mem_insert]; tauto
          rw [hEq] at hi
          exact hc_nn w hwα hi.2
  · rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ hn] at hτ
    obtain ⟨c, hc_eq, hc_zero, hc_nn⟩ := hh (oldPart τ) hτ.2
    refine ⟨Option.elim' (c u + c v) c, hrep c hc_eq, ?_, ?_⟩
    · intro x hx
      cases x with
      | none => exact absurd hx hn
      | some w => exact hc_zero w (mem_oldPart.mpr hx)
    · intro x hx hi
      cases x with
      | none =>
        rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none τ),
          oldPart_insert_none] at hi
        have hcu_nn : 0 ≤ c u := by
          by_cases hu : u ∈ oldPart τ
          · rw [hc_zero u hu]
          · exact hc_nn u hu (S.down_closed hi.2
              (Finset.insert_subset_insert u (Finset.subset_insert v _)))
        have hcv_nn : 0 ≤ c v := by
          by_cases hv : v ∈ oldPart τ
          · rw [hc_zero v hv]
          · exact hc_nn v hv (S.down_closed hi.2 (Finset.subset_insert u _))
        simp only [Option.elim'_none]; linarith
      | some w =>
        rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]), oldPart_insert_some] at hi
        exact hc_nn w (fun h ↦ hx (mem_oldPart.mp h)) hi.2

/-- Pullback of an ample class minus a small positive multiple of the exceptional divisor
`x_{none}` is ample on `S.subdiv u v`. -/
lemma IsAmple.subdivPull_sub_eps {S : SimplicialFan V} {h : S.piece 1} (hh : S.IsAmple h)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (S.subdiv u v huv_ne huv_cone).IsAmple
        ⟨S.subdivPull u v huv_ne huv_cone h.1 -
            ε • (S.subdiv u v huv_ne huv_cone).rayClass none,
          ((S.subdiv u v huv_ne huv_cone).piece 1).sub_mem
            (S.subdivPull_mem_piece u v huv_ne huv_cone h.2)
            (((S.subdiv u v huv_ne huv_cone).piece 1).smul_mem ε
              ((S.subdiv u v huv_ne huv_cone).rayClass_mem_one none))⟩ := by
  let S' := S.subdiv u v huv_ne huv_cone
  have hrep : ∀ c : V → ℝ, (h : S.ChowRing) = ∑ w : V, c w • S.rayClass w →
      S.subdivPull u v huv_ne huv_cone h.1 =
        (c u + c v) • S'.rayClass none + ∑ w : V, c w • S'.rayClass (some w) := by
    intro c hc
    rw [hc, map_sum]
    have hdiff : ∑ w : V, S.subdivPull u v huv_ne huv_cone (c w • S.rayClass w) -
        ∑ w : V, c w • S'.rayClass (some w) = (c u + c v) • S'.rayClass none := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ w : V,
          S.subdivPull u v huv_ne huv_cone (c w • S.rayClass w) -
            c w • S'.rayClass (some w) =
          if w = u ∨ w = v then c w • S'.rayClass none else 0 := by
        intro w
        rw [map_smul]
        by_cases hwu : w = u
        · subst hwu; simp [S', smul_add]
        · by_cases hwv : w = v
          · subst hwv; simp [S', smul_add]
          · rw [S.subdivPull_rayClass_of_ne u v huv_ne huv_cone hwu hwv]
            simp [S', hwu, hwv]
      simp_rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun w : V ↦ w = u ∨ w = v) = {u, v} := by ext w; simp
      rw [hfilt, Finset.sum_pair huv_ne, ← add_smul]
    exact eq_add_of_sub_eq hdiff
  have hbound : ∀ τ : Finset (Option V), τ ∈ S'.cones →
      ∃ ε_τ : ℝ, 0 < ε_τ ∧ ∀ ε : ℝ, 0 < ε → ε < ε_τ →
        ∃ d : Option V → ℝ,
          S.subdivPull u v huv_ne huv_cone h.1 - ε • S'.rayClass none =
            ∑ x : Option V, d x • S'.rayClass x ∧
          (∀ x ∈ τ, d x = 0) ∧
          (∀ x : Option V, x ∉ τ → insert x τ ∈ S'.cones → 0 < d x) := by
    intro τ hτ
    by_cases hn : none ∈ τ
    · rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ hn] at hτ
      let α := insert u (insert v (oldPart τ))
      obtain ⟨c, hc_eq, hc_zero, hc_pos⟩ := hh α hτ.2
      have hcu : c u = 0 := hc_zero u (Finset.mem_insert_self u _)
      have hcv : c v = 0 := hc_zero v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
      let target : V → ℝ := fun w ↦ if w ∈ oldPart τ then 0 else 1
      obtain ⟨g, hg_mem, hg_eq⟩ := S.simplicial hτ.2 target
      let m : ℝ := g u + g v
      have hm_pos : 0 < m := by
        have hgu : g u = if u ∈ oldPart τ then 0 else 1 := hg_eq u (Finset.mem_insert_self u _)
        have hgv : g v = if v ∈ oldPart τ then 0 else 1 :=
          hg_eq v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        dsimp only [m]
        by_cases hu : u ∈ oldPart τ
        · have hv : v ∉ oldPart τ := fun hv ↦ hτ.1 ⟨hu, hv⟩
          simp [hgu, hgv, hu, hv]
        · by_cases hv : v ∈ oldPart τ <;> simp [hgu, hgv, hu, hv]
      let g' : V → ℝ := fun w ↦ m⁻¹ * g w
      have hg'_mem : g' ∈ S.linForms := S.linForms.smul_mem m⁻¹ hg_mem
      have hg'_sum : g' u + g' v = 1 := by
        dsimp only [g', m]
        rw [← mul_add, inv_mul_cancel₀ (ne_of_gt hm_pos)]
      have hnone_eq : -S'.rayClass none = ∑ w : V, g' w • S'.rayClass (some w) := by
        have hg'_opt : Option.elim' (g' u + g' v) g' ∈ S'.linForms := by
          rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hg'_mem⟩
        have hrel := S'.sum_smul_rayClass_eq_zero hg'_opt
        rw [Fintype.sum_option] at hrel
        simp only [Option.elim'_none, Option.elim'_some, hg'_sum, one_smul] at hrel
        exact (eq_neg_of_add_eq_zero_right hrel).symm
      let extV : Finset V := Finset.univ.filter fun w ↦ w ∉ α ∧ insert w α ∈ S.cones
      let ratios : Finset ℝ := insert 1 (extV.image fun w ↦ c w / (|g' w| + 1))
      have hratios_ne : ratios.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
      let ε_τ : ℝ := ratios.min' hratios_ne
      have hε_pos : 0 < ε_τ := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact one_pos
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr'
          obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
          have hcw : 0 < c w := hc_pos w hw1 hw2
          have hden : 0 < |g' w| + 1 := by positivity
          exact div_pos hcw hden
      refine ⟨ε_τ, hε_pos, fun ε hε hlt ↦
        ⟨Option.elim' 0 (fun w ↦ c w + ε * g' w), ?_, ?_, ?_⟩⟩
      · rw [hrep c hc_eq, hcu, hcv, add_zero, zero_smul, zero_add, sub_eq_add_neg,
          ← smul_neg, hnone_eq, Finset.smul_sum, ← Finset.sum_add_distrib, Fintype.sum_option]
        simp only [Option.elim'_none, Option.elim'_some, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [smul_smul, ← add_smul]
      · intro x hx
        cases x with
        | none => rfl
        | some w =>
          have hw : w ∈ oldPart τ := mem_oldPart.mpr hx
          have hwα : w ∈ α := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
          have hgw : g' w = 0 := by
            dsimp only [g']
            rw [hg_eq w hwα]; simp [target, hx]
          simp [hc_zero w hwα, hgw]
      · intro x hx hi
        cases x with
        | none => exact absurd hn hx
        | some w =>
          by_cases hwα : w ∈ α
          · have hcw : c w = 0 := hc_zero w hwα
            have hgw : g' w = m⁻¹ := by
              dsimp only [g']
              rw [hg_eq w hwα]; simp [target, hx]
            simp only [Option.elim'_some, hcw, zero_add, hgw]
            exact mul_pos hε (inv_pos.mpr hm_pos)
          · rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_of_mem hn),
              oldPart_insert_some] at hi
            have hEq : insert u (insert v (insert w (oldPart τ))) = insert w α := by
              ext z; simp only [α, Finset.mem_insert]; tauto
            rw [hEq] at hi
            have hw_mem : w ∈ extV :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwα, hi.2⟩
            have hle : ε_τ ≤ c w / (|g' w| + 1) :=
              Finset.min'_le ratios _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw_mem))
            have hden : 0 < |g' w| + 1 := by positivity
            have hmul : ε * (|g' w| + 1) < c w := (lt_div_iff₀ hden).mp (lt_of_lt_of_le hlt hle)
            have hneg : -(ε * |g' w|) ≤ ε * g' w := by
              have h1 := neg_abs_le (g' w)
              nlinarith
            simp only [Option.elim'_some]
            nlinarith
    · rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ hn] at hτ
      obtain ⟨c, hc_eq, hc_zero, hc_pos⟩ := hh (oldPart τ) hτ.2
      by_cases hnone_ext : insert none τ ∈ S'.cones
      · have hnone_ext' :=
          (mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none τ)).mp hnone_ext
        rw [oldPart_insert_none] at hnone_ext'
        have hsum_pos : 0 < c u + c v := by
          by_cases hu : u ∈ oldPart τ
          · have hv : v ∉ oldPart τ := fun hv ↦ hτ.1 ⟨hu, hv⟩
            have hcu0 : c u = 0 := hc_zero u hu
            have hcvp : 0 < c v := hc_pos v hv
              (S.down_closed hnone_ext'.2 (Finset.subset_insert u _))
            linarith
          · have hcup : 0 < c u := hc_pos u hu
              (S.down_closed hnone_ext'.2
                (Finset.insert_subset_insert u (Finset.subset_insert v _)))
            have hcvnn : 0 ≤ c v := by
              by_cases hv : v ∈ oldPart τ
              · rw [hc_zero v hv]
              · exact (hc_pos v hv (S.down_closed hnone_ext'.2 (Finset.subset_insert u _))).le
            linarith
        refine ⟨c u + c v, hsum_pos, fun ε _ hlt ↦
          ⟨Option.elim' (c u + c v - ε) c, ?_, ?_, ?_⟩⟩
        · rw [hrep c hc_eq, Fintype.sum_option]
          simp only [Option.elim'_none, Option.elim'_some, sub_smul]
          abel
        · intro x hx
          cases x with
          | none => exact absurd hx hn
          | some w => exact hc_zero w (mem_oldPart.mpr hx)
        · intro x hx hi
          cases x with
          | none => simp only [Option.elim'_none]; linarith
          | some w =>
            rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]),
              oldPart_insert_some] at hi
            exact hc_pos w (fun h ↦ hx (mem_oldPart.mp h)) hi.2
      · refine ⟨1, one_pos, fun ε _ _ ↦ ⟨Option.elim' (c u + c v - ε) c, ?_, ?_, ?_⟩⟩
        · rw [hrep c hc_eq, Fintype.sum_option]
          simp only [Option.elim'_none, Option.elim'_some, sub_smul]
          abel
        · intro x hx
          cases x with
          | none => exact absurd hx hn
          | some w => exact hc_zero w (mem_oldPart.mpr hx)
        · intro x hx hi
          cases x with
          | none => exact absurd hi hnone_ext
          | some w =>
            rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp [hn]),
              oldPart_insert_some] at hi
            exact hc_pos w (fun h ↦ hx (mem_oldPart.mp h)) hi.2
  choose εfn hεfn_pos hεfn_rep using hbound
  let allε : Finset ℝ := insert 1 (S'.cones.attach.image fun τ ↦ εfn τ.1 τ.2)
  have hallε_ne : allε.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨allε.min' hallε_ne, ?_, fun ε hε hlt τ hτ ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact one_pos
    · obtain ⟨⟨τ, hτ⟩, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hεfn_pos τ hτ
  · have hle : allε.min' hallε_ne ≤ εfn τ hτ :=
      Finset.min'_le allε _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨τ, hτ⟩, Finset.mem_attach _ _, rfl⟩))
    exact hεfn_rep τ hτ ε hε (lt_of_lt_of_le hlt hle)

end SubdivDef

end SimplicialFan
