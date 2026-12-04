/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphVizing

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Defective Edge Coloring and the Defective Chromatic Index of Multigraphs

This module develops the theory of $d$-defective (improper / frugal) edge colorings and the
$d$-defective chromatic index $\chi'_d(G)$ on Mathlib's canonical multigraph carrier `Graph α β`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Defective edge colorings and the defective chromatic index (`Graph.IsDefectiveEdgeColoring`,
   `Graph.DefectiveEdgeColorable`, `Graph.edefectiveChromaticIndex`,
   `Graph.defectiveChromaticIndex`)**: vertex-color incidence-multiplicity definition
   `{e : E(G) | G.Inc e.1 v ∧ c e = a}.ncard ≤ d` on `c : E(G) → κ`, color/defect/subgraph
   monotonicity, finite-edge finiteness of `edefectiveChromaticIndex` (`d ≥ 1`), and exact
   equivalence at defect `d = 1` with proper `Graph.EdgeColoring`
   (`Graph.defectiveEdgeColorable_one_iff`).
2. **Degree lower bound and color-grouping reduction (`Graph.incidenceCount_le_mul_of_defective`,
   `Graph.ceil_div_le_defectiveChromaticIndex`, `Graph.DefectiveEdgeColorable.group_colors`)**:
   pigeonhole proof that `G.incidenceCount v ≤ k * d` at every vertex `v ∈ V(G)` under any
   `(k, d)`-edge coloring (yielding $\lceil \Delta / d \rceil \le \chi'_d(G)$ for $d \ge 1$), and
   grouping every `d` proper edge colors into one defective color class (`i ↦ i / d`) to convert an
   `(m, 1)`-edge coloring into an `((m + d - 1) / d, d)`-edge coloring.
3. **Vizing's theorem for defective edge coloring of multigraphs and simple graphs
   (`Graph.defectiveEdgeColorable_vizing`, `Graph.defectiveEdgeColorable_vizing_simple`,
   `Graph.defectiveChromaticIndex_mem_pair_of_simple`)**: for every loopless multigraph with
   `[Finite E(G)]`, maximum incidence count `Δ`, edge multiplicity `μ`, and `d ≥ 1`, `G` is
   `((Δ + μ + d - 1) / d, d)`-edge colorable; in particular, for `[G.Simple]` attaining maximum
   degree `Δ`, $\chi'_d(G) \in \{\lceil \Delta / d \rceil, \lceil (\Delta + 1) / d \rceil\}$,
   alongside an exact computation on `Graph.fatTriangle` at defect `d = 2`
   (`χ'_2(fatTriangle) = 2`).

## Main definitions

- `Graph.IsDefectiveEdgeColoring`: predicate asserting at most `d` edges of any color are incident
  to each vertex `v ∈ V(G)`.
- `Graph.DefectiveEdgeColorable`: existence of a `d`-defective edge coloring with `Fin k`.
- `Graph.edefectiveChromaticIndex`: `ℕ∞`-valued `d`-defective chromatic index `χ'_d(G)`.
- `Graph.defectiveChromaticIndex`: `ℕ`-valued `d`-defective chromatic index `χ'_d(G)`.

## Main results

- `Graph.IsDefectiveEdgeColoring.comp_injective`, `Graph.DefectiveEdgeColorable.mono_colors`,
  `Graph.DefectiveEdgeColorable.mono_defect`, `Graph.DefectiveEdgeColorable.anti_graph`,
  `Graph.defectiveEdgeColorable_card_edges`, `Graph.defectiveChromaticIndex_le_iff`,
  `Graph.defectiveEdgeColorable_one_iff`: monotonicity, finiteness for finite-edge graphs with
  `d ≥ 1`, threshold characterization, and equivalence with proper edge coloring at `d = 1`.
- `Graph.incidenceCount_le_mul_of_defective`, `Graph.ceil_div_le_defectiveChromaticIndex`,
  `Graph.DefectiveEdgeColorable.group_colors`: incidence-count lower bound and color-grouping
  reduction from proper to `d`-defective edge colorings.
- `Graph.defectiveEdgeColorable_vizing`, `Graph.defectiveEdgeColorable_vizing_simple`,
  `Graph.defectiveChromaticIndex_mem_pair_of_simple`,
  `Graph.defectiveChromaticIndex_fatTriangle_two`: Vizing's multigraph and simple-graph defective
  bounds and exact sharpness on `Graph.fatTriangle` at `d = 2`.

## References

- P. Aboulker, G. Aubian, and C.-C. Huang, *Vizing's and Shannon's Theorems for Defective Edge
  Colouring*, Electron. J. Combin. **29** (2022), no. 4, Paper No. 4.19, `doi:10.37236/11049`.
- H. Hind, M. Molloy, and B. Reed, *Colouring a graph frugally*, Combinatorica **17** (1997),
  469–482, `doi:10.1007/bf01195001`.
- M. Molloy and B. Reed, *Asymptotically optimal frugal colouring*, J. Combin. Theory Ser. B **99**
  (2009), no. 6, 875–885, `doi:10.1016/j.jctb.2009.07.002`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  London, 2007, `doi:10.1007/978-1-84628-970-5`.

## Tags

defective edge coloring, frugal edge coloring, chromatic index, Vizing's theorem, multigraph
-/

public section

open Set Finset Function

namespace Graph
section DefinitionsAndMonotonicity
variable {α β κ : Type*}

/-- An edge map `c : E(G) → κ` is a **`d`-defective edge coloring** of a multigraph `G : Graph α β`
if at every vertex `v ∈ V(G)` and for every color `a : κ`, at most `d` edges of color `a` are
incident with `v` (`{e : E(G) | G.Inc e.1 v ∧ c e = a}.ncard ≤ d`). -/
@[expose] def IsDefectiveEdgeColoring (G : Graph α β) (d : ℕ) (c : E(G) → κ) : Prop :=
  ∀ v ∈ V(G), ∀ a : κ, {e : E(G) | G.Inc e.1 v ∧ c e = a}.ncard ≤ d

/-- Definitional unfolding of `Graph.IsDefectiveEdgeColoring`. -/
lemma isDefectiveEdgeColoring_def (G : Graph α β) (d : ℕ) (c : E(G) → κ) :
    G.IsDefectiveEdgeColoring d c =
      ∀ v ∈ V(G), ∀ a : κ, {e : E(G) | G.Inc e.1 v ∧ c e = a}.ncard ≤ d := rfl

/-- Characterization of `Graph.IsDefectiveEdgeColoring`. -/
@[simp, grind =]
theorem isDefectiveEdgeColoring_iff {G : Graph α β} {d : ℕ} {c : E(G) → κ} :
    G.IsDefectiveEdgeColoring d c ↔
      ∀ v ∈ V(G), ∀ a : κ, {e : E(G) | G.Inc e.1 v ∧ c e = a}.ncard ≤ d := .rfl

/-- Post-composing a `d`-defective edge coloring with an injective color map preserves
defect `d`. -/
theorem IsDefectiveEdgeColoring.comp_injective {G : Graph α β} {d : ℕ} {κ' : Type*} {c : E(G) → κ}
    (hc : G.IsDefectiveEdgeColoring d c) {f : κ → κ'} (hf : Injective f) :
    G.IsDefectiveEdgeColoring d (f ∘ c) := by
  intro v hv b
  by_cases hb : ∃ a : κ, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have heq : {e : E(G) | G.Inc e.1 v ∧ (f ∘ c) e = f a} =
        {e : E(G) | G.Inc e.1 v ∧ c e = a} := by ext e; simp [hf.eq_iff]
    rw [heq]; exact hc v hv a
  · push Not at hb
    have hempty : {e : E(G) | G.Inc e.1 v ∧ (f ∘ c) e = b} = ∅ := by
      ext e; simp [hb (c e)]
    rw [hempty, Set.ncard_empty]; exact Nat.zero_le d

/-- A multigraph `G` is **`(k, d)`-edge colorable** (`k`-edge colorable with defect `d`) if it
admits a `d`-defective edge coloring with `Fin k`. -/
@[expose] def DefectiveEdgeColorable (G : Graph α β) (k d : ℕ) : Prop :=
  ∃ c : E(G) → Fin k, G.IsDefectiveEdgeColoring d c

/-- Definitional unfolding of `Graph.DefectiveEdgeColorable`. -/
lemma defectiveEdgeColorable_def (G : Graph α β) (k d : ℕ) :
    G.DefectiveEdgeColorable k d = ∃ c : E(G) → Fin k, G.IsDefectiveEdgeColoring d c := rfl

/-- Characterization of `Graph.DefectiveEdgeColorable`. -/
@[simp, grind =]
theorem defectiveEdgeColorable_iff {G : Graph α β} {k d : ℕ} :
    G.DefectiveEdgeColorable k d ↔ ∃ c : E(G) → Fin k, G.IsDefectiveEdgeColoring d c := .rfl

/-- Monotonicity of `DefectiveEdgeColorable` in the number of colors `k`. -/
theorem DefectiveEdgeColorable.mono_colors {G : Graph α β} {k₁ k₂ d : ℕ}
    (h : G.DefectiveEdgeColorable k₁ d) (hk : k₁ ≤ k₂) : G.DefectiveEdgeColorable k₂ d :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hk ∘ c, hc.comp_injective (Fin.castLE_injective hk)⟩

/-- Monotonicity of `DefectiveEdgeColorable` in the defect `d`. -/
theorem DefectiveEdgeColorable.mono_defect {G : Graph α β} {k d₁ d₂ : ℕ}
    (h : G.DefectiveEdgeColorable k d₁) (hd : d₁ ≤ d₂) : G.DefectiveEdgeColorable k d₂ :=
  let ⟨c, hc⟩ := h; ⟨c, fun v hv a ↦ (hc v hv a).trans hd⟩

/-- Submultigraph inheritance of `(k, d)`-edge colorability on finite-edge multigraphs. -/
theorem DefectiveEdgeColorable.anti_graph {H G : Graph α β} [Finite E(G)] (hle : H ≤ G) {k d : ℕ}
    (hG : G.DefectiveEdgeColorable k d) : H.DefectiveEdgeColorable k d := by
  obtain ⟨c, hc⟩ := hG
  let incl : E(H) → E(G) := Set.inclusion hle.edgeSet_mono
  have hinj : Injective incl := Set.inclusion_injective hle.edgeSet_mono
  refine ⟨c ∘ incl, fun v hv a ↦ ?_⟩
  have hvG : v ∈ V(G) := hle.vertexSet_mono hv
  rw [← Set.ncard_image_of_injective _ hinj]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hc v hvG a)
  rintro _ ⟨e, ⟨hinc, hca⟩, rfl⟩
  exact ⟨(hle.inc_congr e.2).mp hinc, hca⟩

/-- Extended (`ℕ∞`) `d`-defective chromatic index `χ'_d(G)`. -/
@[expose] noncomputable def edefectiveChromaticIndex (G : Graph α β) (d : ℕ) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | G.DefectiveEdgeColorable k d}, (k : ℕ∞)

/-- Definitional unfolding of `Graph.edefectiveChromaticIndex`. -/
lemma edefectiveChromaticIndex_def (G : Graph α β) (d : ℕ) :
    G.edefectiveChromaticIndex d = ⨅ k ∈ {k : ℕ | G.DefectiveEdgeColorable k d}, (k : ℕ∞) := rfl

/-- `ℕ`-valued `d`-defective chromatic index `χ'_d(G)` (defaults to `0` via `ENat.toNat` when
`G.edefectiveChromaticIndex d = ⊤`). -/
@[expose] noncomputable def defectiveChromaticIndex (G : Graph α β) (d : ℕ) : ℕ :=
  (G.edefectiveChromaticIndex d).toNat

/-- Definitional unfolding of `Graph.defectiveChromaticIndex`. -/
lemma defectiveChromaticIndex_def (G : Graph α β) (d : ℕ) :
    G.defectiveChromaticIndex d = (G.edefectiveChromaticIndex d).toNat := rfl

/-- Any `(k, d)`-edge coloring witnesses `G.edefectiveChromaticIndex d ≤ k`. -/
theorem DefectiveEdgeColorable.edefectiveChromaticIndex_le {G : Graph α β} {k d : ℕ}
    (h : G.DefectiveEdgeColorable k d) : G.edefectiveChromaticIndex d ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- Threshold characterization of `Graph.edefectiveChromaticIndex`. -/
theorem edefectiveChromaticIndex_le_iff {G : Graph α β} {k d : ℕ} :
    G.edefectiveChromaticIndex d ≤ k ↔ G.DefectiveEdgeColorable k d := by
  refine ⟨fun h ↦ ?_, DefectiveEdgeColorable.edefectiveChromaticIndex_le⟩
  have hne : G.edefectiveChromaticIndex d ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  have hex : ∃ m : ℕ, G.DefectiveEdgeColorable m d := by
    by_contra hnone
    have hempty : {r : ℕ | G.DefectiveEdgeColorable r d} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ hnone ⟨r, hr⟩
    rw [edefectiveChromaticIndex, hempty] at hne
    simp at hne
  obtain ⟨m, hm⟩ := hex
  have heq : G.edefectiveChromaticIndex d = (sInf {r : ℕ | G.DefectiveEdgeColorable r d} : ℕ) := by
    rw [ENat.natCast_sInf ⟨m, hm⟩, edefectiveChromaticIndex]
  rw [heq, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {r : ℕ | G.DefectiveEdgeColorable r d}) ⟨m, hm⟩).mono_colors h

/-- Every finite-edge multigraph with `d ≥ 1` is `(Nat.card E(G), d)`-edge colorable (giving each
edge its own distinct color). -/
theorem defectiveEdgeColorable_card_edges (G : Graph α β) [Finite E(G)] {d : ℕ} (hd : 1 ≤ d) :
    G.DefectiveEdgeColorable (Nat.card E(G)) d := by
  classical
  cases nonempty_fintype E(G)
  let e : E(G) ≃ Fin (Nat.card E(G)) :=
    (Fintype.equivFin E(G)).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨e, fun v _ a ↦ ?_⟩
  refine ((Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx₁ hx₂ ↦ ?_).trans hd
  exact e.injective (hx₁.2.trans hx₂.2.symm)

/-- For `d ≥ 1` and `[Finite E(G)]`, `G.edefectiveChromaticIndex d ≠ ⊤`. -/
theorem edefectiveChromaticIndex_ne_top (G : Graph α β) [Finite E(G)] {d : ℕ} (hd : 1 ≤ d) :
    G.edefectiveChromaticIndex d ≠ ⊤ :=
  (lt_of_le_of_lt (G.defectiveEdgeColorable_card_edges hd).edefectiveChromaticIndex_le
    (ENat.natCast_lt_top _)).ne

/-- On finite-edge multigraphs with `d ≥ 1`, `G.defectiveChromaticIndex d` coerces to
`G.edefectiveChromaticIndex d`. -/
theorem natCast_defectiveChromaticIndex (G : Graph α β) [Finite E(G)] {d : ℕ} (hd : 1 ≤ d) :
    (G.defectiveChromaticIndex d : ℕ∞) = G.edefectiveChromaticIndex d :=
  ENat.natCast_toNat (G.edefectiveChromaticIndex_ne_top hd)

/-- Threshold characterization of `defectiveChromaticIndex` on finite-edge multigraphs (`d ≥ 1`). -/
theorem defectiveChromaticIndex_le_iff (G : Graph α β) [Finite E(G)] {k d : ℕ} (hd : 1 ≤ d) :
    G.defectiveChromaticIndex d ≤ k ↔ G.DefectiveEdgeColorable k d := by
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_defectiveChromaticIndex hd,
    edefectiveChromaticIndex_le_iff]

/-- At defect `d = 1`, `(k, 1)`-defective edge colorings of a finite-edge multigraph coincide
exactly with proper `Fin k`-edge colorings (`Nonempty (G.EdgeColoring (Fin k))`). -/
theorem defectiveEdgeColorable_one_iff (G : Graph α β) [Finite E(G)] (k : ℕ) :
    G.DefectiveEdgeColorable k 1 ↔ Nonempty (G.EdgeColoring (Fin k)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨EdgeColoring.mk c fun e f x hne he hf hce ↦ ?_⟩
    have hv : x ∈ V(G) := he.vertex_mem
    have hle := hc x hv (c e)
    have hsub : ({e, f} : Set E(G)) ⊆ {z : E(G) | G.Inc z.1 x ∧ c z = c e} := by
      rintro z (rfl | rfl)
      · exact ⟨he, rfl⟩
      · exact ⟨hf, hce.symm⟩
    have hpair : ({e, f} : Set E(G)).ncard = 2 := Set.ncard_pair hne
    have h2 : 2 ≤ {z : E(G) | G.Inc z.1 x ∧ c z = c e}.ncard :=
      hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · rintro ⟨col⟩
    refine ⟨col, fun v _ a ↦ ?_⟩
    refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {e₁ e₂} he₁ he₂ ↦ ?_
    by_contra hne
    exact EdgeColoring.ne_of_inc col hne he₁.1 he₂.1 (he₁.2.trans he₂.2.symm)

end DefinitionsAndMonotonicity

section DegreeBoundsAndVizing
variable {α β : Type*}

/-- **Vertex incidence pigeonhole bound**: in any `(k, d)`-edge coloring of a finite-edge
multigraph `G`, every vertex `v ∈ V(G)` satisfies `G.incidenceCount v ≤ k * d`. -/
theorem incidenceCount_le_mul_of_defective (G : Graph α β) [Finite E(G)] {k d : ℕ}
    (hcol : G.DefectiveEdgeColorable k d) {v : α} (hv : v ∈ V(G)) :
    G.incidenceCount v ≤ k * d := by
  classical
  cases nonempty_fintype E(G)
  obtain ⟨c, hc⟩ := hcol
  let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v
  have hinc_eq : G.incidenceCount v = S.card := by
    rw [G.incidenceCount_def]
    have himg : Subtype.val '' (S : Set E(G)) = G.incidenceSet v := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hx, hval⟩ ↦ hval ▸ hx, fun hx ↦ ⟨⟨e, hx.edge_mem⟩, hx, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hsum : S.card = ∑ a : Fin k, (S.filter fun e ↦ c e = a).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hfiber : ∀ a : Fin k, (S.filter fun e ↦ c e = a).card ≤ d := by
    intro a
    rw [← Set.ncard_coe_finset]
    have hcoe : ((S.filter fun e ↦ c e = a) : Set E(G)) = {e : E(G) | G.Inc e.1 v ∧ c e = a} := by
      ext e; simp [S]
    rw [hcoe]; exact hc v hv a
  calc
    G.incidenceCount v = ∑ a : Fin k, (S.filter fun e ↦ c e = a).card := hinc_eq.trans hsum
    _ ≤ ∑ _a : Fin k, d := Finset.sum_le_sum fun a _ ↦ hfiber a
    _ = k * d := by simp

/-- **Trivial ceiling lower bound** (`⌈Δ / d⌉ ≤ χ'_d(G)`): for `d ≥ 1`, `[Finite E(G)]`, and any
vertex `v ∈ V(G)` with `Δ ≤ G.incidenceCount v`,
`(Δ + d - 1) / d ≤ G.defectiveChromaticIndex d`. -/
theorem ceil_div_le_defectiveChromaticIndex (G : Graph α β) [Finite E(G)] {Δ d : ℕ} (hd : 1 ≤ d)
    {v : α} (hv : v ∈ V(G)) (hΔ : Δ ≤ G.incidenceCount v) :
    (Δ + d - 1) / d ≤ G.defectiveChromaticIndex d := by
  have hcol : G.DefectiveEdgeColorable (G.defectiveChromaticIndex d) d :=
    (G.defectiveChromaticIndex_le_iff hd).mp le_rfl
  have hmul : Δ ≤ G.defectiveChromaticIndex d * d :=
    hΔ.trans (G.incidenceCount_le_mul_of_defective hcol hv)
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · simp [Nat.div_eq_of_lt (by omega : d - 1 < d)]
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    rw [mul_comm] at hmul
    omega

/-- **Color-grouping reduction**: grouping colors in blocks of size `d ≥ 1` (`i ↦ i / d`) converts
any `(m, 1)`-edge coloring of a finite-edge multigraph `G` into an `((m + d - 1) / d, d)`-edge
coloring of `G`. -/
theorem DefectiveEdgeColorable.group_colors {G : Graph α β} [Finite E(G)] {m d : ℕ} (hd : 1 ≤ d)
    (hm : G.DefectiveEdgeColorable m 1) :
    G.DefectiveEdgeColorable ((m + d - 1) / d) d := by
  classical
  cases nonempty_fintype E(G)
  obtain ⟨c, hc⟩ := hm
  let f : Fin m → Fin ((m + d - 1) / d) := fun i ↦
    ⟨i.1 / d, by
      have hi := i.2
      rw [Nat.div_lt_iff_lt_mul hd, mul_comm]
      have hdiv := Nat.div_add_mod (m + d - 1) d
      have hmod := Nat.mod_lt (m + d - 1) hd
      omega⟩
  refine ⟨f ∘ c, fun v hv b ↦ ?_⟩
  -- Step 1: Partition incident edges of color class `b` across preimage proper colors `i ∈ B`.
  let T : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v ∧ (f ∘ c) e = b
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ f i = b
  have hT_eq : (T : Set E(G)) = {e : E(G) | G.Inc e.1 v ∧ (f ∘ c) e = b} := by ext e; simp [T]
  rw [← hT_eq, Set.ncard_coe_finset]
  have hsum : T.card = ∑ i ∈ B, (T.filter fun e ↦ c e = i).card :=
    Finset.card_eq_sum_card_fiberwise fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
  have hfiber : ∀ i ∈ B, (T.filter fun e ↦ c e = i).card ≤ 1 := by
    intro i _
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hc v hv i)
    intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, T] at he
    exact ⟨he.1.2.1, he.2⟩
  -- Step 2: Bound `|B| ≤ d` via injectivity of `i ↦ i % d` on the quotient block `B`.
  have hB_le : B.card ≤ d := by
    have hinj : InjOn (fun i : Fin m ↦ i.1 % d) (B : Set (Fin m)) := by
      intro i₁ hi₁ i₂ hi₂ hmod
      dsimp only at hmod
      have hf₁ : i₁.1 / d = b.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hf₂ : i₂.1 / d = b.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hd₁ := Nat.div_add_mod i₁.1 d
      have hd₂ := Nat.div_add_mod i₂.1 d
      rw [hf₁] at hd₁
      rw [hf₂] at hd₂
      exact Fin.ext (by omega)
    have hcard_img : (B.image fun i : Fin m ↦ i.1 % d).card = B.card :=
      Finset.card_image_of_injOn hinj
    rw [← hcard_img]
    have hsub_range : (B.image fun i : Fin m ↦ i.1 % d) ⊆ Finset.range d := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt i.1 hd)
    exact (Finset.card_le_card hsub_range).trans_eq (Finset.card_range d)
  -- Step 3: Sum the `≤ 1` proper-color fibers over `B`.
  calc
    T.card = ∑ i ∈ B, (T.filter fun e ↦ c e = i).card := hsum
    _ ≤ ∑ _i ∈ B, 1 := Finset.sum_le_sum hfiber
    _ = B.card := by simp
    _ ≤ d := hB_le

/-- **Vizing's defective edge-coloring bound for loopless multigraphs**: every loopless multigraph
`G` with `[Finite E(G)]`, vertex incidence counts at most `Δ`, edge multiplicities at most `μ`,
and defect `d ≥ 1` is `((Δ + μ + d - 1) / d, d)`-edge colorable. -/
theorem defectiveEdgeColorable_vizing (G : Graph α β) [G.Loopless] [Finite E(G)] {Δ μ d : ℕ}
    (hd : 1 ≤ d) (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hmult : ∀ x y : α, {e : β | G.IsLink e x y}.ncard ≤ μ) :
    G.DefectiveEdgeColorable ((Δ + μ + d - 1) / d) d :=
  ((G.defectiveEdgeColorable_one_iff (Δ + μ)).mpr
    (G.nonempty_edgeColoring_vizing hdeg hmult)).group_colors hd

/-- **Vizing's defective edge-coloring bound for simple multigraphs**: every simple multigraph `G`
(`[G.Simple]`) with `[Finite E(G)]`, vertex incidence counts at most `Δ`, and defect `d ≥ 1` is
`((Δ + d) / d, d)`-edge colorable (`⌈(Δ + 1) / d⌉`). -/
theorem defectiveEdgeColorable_vizing_simple (G : Graph α β) [G.Simple] [Finite E(G)] {Δ d : ℕ}
    (hd : 1 ≤ d) (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    G.DefectiveEdgeColorable ((Δ + d) / d) d := by
  have h1 : G.DefectiveEdgeColorable (Δ + 1) 1 :=
    (G.defectiveEdgeColorable_one_iff (Δ + 1)).mpr (G.nonempty_edgeColoring_vizing_simple hdeg)
  have hgrp := h1.group_colors hd
  have heq : Δ + 1 + d - 1 = Δ + d := by omega
  rwa [heq] at hgrp

/-- **Vizing's two-value theorem for the defective chromatic index of simple graphs**: if `G` is a
simple finite-edge multigraph with maximum vertex incidence count `Δ` (attained at some vertex
`v₀ ∈ V(G)`) and `d ≥ 1`, then `χ'_d(G) ∈ {⌈Δ / d⌉, ⌈(Δ + 1) / d⌉}`. -/
theorem defectiveChromaticIndex_mem_pair_of_simple (G : Graph α β) [G.Simple] [Finite E(G)]
    {Δ d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    {v₀ : α} (hv₀ : v₀ ∈ V(G)) (hatt : G.incidenceCount v₀ = Δ) :
    G.defectiveChromaticIndex d = (Δ + d - 1) / d ∨
      G.defectiveChromaticIndex d = (Δ + d) / d := by
  have hlo : (Δ + d - 1) / d ≤ G.defectiveChromaticIndex d :=
    G.ceil_div_le_defectiveChromaticIndex hd hv₀ hatt.ge
  have hhi : G.defectiveChromaticIndex d ≤ (Δ + d) / d :=
    (G.defectiveChromaticIndex_le_iff hd).mpr (G.defectiveEdgeColorable_vizing_simple hd hdeg)
  have hgap : (Δ + d) / d ≤ (Δ + d - 1) / d + 1 := by
    have hle : Δ + d ≤ (Δ + d - 1) + d := by omega
    calc
      (Δ + d) / d ≤ (Δ + d - 1 + d) / d := Nat.div_le_div_right hle
      _ = (Δ + d - 1) / d + 1 := Nat.add_div_right (Δ + d - 1) hd
  omega

/-- Concrete tightness witness: on `Graph.fatTriangle` (`Δ = 4`, `μ = 2`, `χ'_1 = 6`), the
`2`-defective chromatic index is exactly `2 = 4 / 2` (strictly below `⌈6 / 2⌉ = 3`, achieved by
giving each parallel pair of edges between `{i, j}` distinct colors `0` and `1`). -/
theorem defectiveChromaticIndex_fatTriangle_two :
    fatTriangle.defectiveChromaticIndex 2 = 2 := by
  apply le_antisymm
  · -- Step 1: Upper bound via coloring each edge `(i, a)` by its copy index `a : Fin 2`.
    rw [fatTriangle.defectiveChromaticIndex_le_iff (by decide : 1 ≤ 2)]
    refine ⟨fun e ↦ e.1.2, fun v _ a ↦ ?_⟩
    have hsub : {e : E(fatTriangle) | fatTriangle.Inc e.1 v ∧ e.1.2 = a} ⊆
        {e : E(fatTriangle) | e.1.1 ≠ v ∧ e.1.2 = a} :=
      fun e ⟨hinc, ha⟩ ↦ ⟨((fatTriangle_inc e.1 v).mp hinc).symm, ha⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    let f : Fin 3 → E(fatTriangle) := fun i ↦ ⟨(i, a), by simp [fatTriangle_edgeSet]⟩
    have hsub2 : {e : E(fatTriangle) | e.1.1 ≠ v ∧ e.1.2 = a} ⊆
        f '' ({v}ᶜ : Set (Fin 3)) := by
      rintro ⟨⟨i, b⟩, _⟩ ⟨hne, rfl⟩
      exact ⟨i, hne, rfl⟩
    refine (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    have hcard_compl : ({v}ᶜ : Set (Fin 3)).ncard = 2 := by
      have hsum := Set.ncard_add_ncard_compl ({v} : Set (Fin 3))
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
      omega
    exact hcard_compl.le
  · -- Step 2: Lower bound from `Δ = 4` at vertex `0`.
    have hlo := fatTriangle.ceil_div_le_defectiveChromaticIndex (Δ := 4) (d := 2) (by decide)
      (v := (0 : Fin 3)) (Set.mem_univ _) (fatTriangle_incidenceCount 0).ge
    omega

end DegreeBoundsAndVizing
end Graph
