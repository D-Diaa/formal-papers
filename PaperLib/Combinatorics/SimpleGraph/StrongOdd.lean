module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Strong Odd Colorings: Chromatic Bounds, Pendant Extensions, 2-Distance Equivalence,
  and Planar Bounds

General theory of strong odd vertex colorings (`SimpleGraph.IsStrongOddColoring`) and the
strong odd chromatic number $\chi_{\mathrm{so}}(G)$ on canonical `SimpleGraph` carriers (finite and
infinite), including:

1. **Coloring bridge, chromatic bounds, and neighborhood oddness**: conversion to Mathlib
   `SimpleGraph.Coloring`, the lower bound $\chi(G) \le \chi_{\mathrm{so}}(G)$, exact attainment
   equivalences $\chi_{\mathrm{so}}(G) \le k$, induced-subgraph restriction on neighbor-closed sets,
   and oddness of color classes in graph joins `SimpleGraph.join`.
2. **Pendant odd-parity extension theorem**: the canonical construction
   `PaperLib.SimpleGraph.PendantOddExtensionVertex` and
   `PaperLib.SimpleGraph.pendantOddExtension`, showing every locally finite $k$-colorable graph
   embeds as an induced subgraph of a locally finite (and finite, when $V$ is finite) graph $H$
   with $\chi_{\mathrm{so}}(H) = \chi(G)$, together with the non-locally-finite sharpness
   counterexample $K_{1,\infty}$.
3. **2-distance coloring equivalence and claw-free bound**: coincidence of `G.graphPower 2` with
   `G.square`, `PaperLib.SimpleGraph.IsTwoDistanceColoring` and $\chi_2(G)$, the universal
   inequality $\chi_{\mathrm{so}}(G) \le \chi_2(G)$, exact coincidence
   $\chi_{\mathrm{so}}(G) = \chi_2(G)$ on claw-free graphs, and complete evaluation of
   $\chi_{\mathrm{so}}(C_n)$ for all $n \in \mathbb{N}$.
4. **Planar strong odd chromatic conjecture and witnesses**: the parameterized planar bound
   `PaperLib.SimpleGraph.StrongOddPlanarBound` ($\chi_{\mathrm{so}}(G) \le c$ for finite
   topologically planar graphs), universe-polymorphic lifting and monotonicity in `c`, the open
   `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture` (`StrongOddPlanarBound 13`, 2026),
   refutations of `StrongOddPlanarBound 3` (via $K_4$) and `StrongOddPlanarBound 4` (via $C_5$),
   non-planar separations on $K_5$ and $K_{3,3}$, and claw separation on $K_{1,3}$.

## Main declarations

- **Coloring bridge & neighborhood oddness**: `PaperLib.SimpleGraph.IsStrongOddColoring.toColoring`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.colorable`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.comp_injective`,
  `PaperLib.SimpleGraph.chromaticNumber_le_strongOddChromaticNumberENat`,
  `PaperLib.SimpleGraph.toNat_chromaticNumber_le_strongOddChromaticNumber`,
  `PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_iff_exists_coloring`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_le_iff_exists_coloring`,
  `PaperLib.SimpleGraph.strongOddChromaticNumberENat_eq_zero_iff`,
  `PaperLib.SimpleGraph.one_le_strongOddChromaticNumberENat`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_top`,
  `PaperLib.SimpleGraph.strongOddChromaticNumberENat_eq_top_of_infinite_neighborSet`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.induce_of_neighborSet_subset`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.odd_ncard_inter_of_neighborSet_eq`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.ne_of_mem_of_neighborSet_eq`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.join_ne`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.odd_ncard_inl_of_join`,
  `PaperLib.SimpleGraph.IsStrongOddColoring.odd_ncard_inr_of_join`.
- **Pendant odd-parity extension**: `PaperLib.SimpleGraph.PendantOddExtensionVertex`,
  `PaperLib.SimpleGraph.pendantOddExtension`, `PaperLib.SimpleGraph.pendantOddExtensionInlEmb`,
  `PaperLib.SimpleGraph.pendantOddExtensionColoring`,
  `PaperLib.SimpleGraph.instLocallyFinitePendantOddExtension`,
  `PaperLib.SimpleGraph.isStrongOddColoring_pendantOddExtension`,
  `PaperLib.SimpleGraph.exists_isStrongOddColoring_pendantOddExtension_of_locallyFinite`,
  `PaperLib.SimpleGraph.exists_strongOddChromaticNumber_eq_chromaticNumber_of_locallyFinite`,
  `PaperLib.SimpleGraph.exists_finite_strongOddChromaticNumber_eq_chromaticNumber`,
  `PaperLib.SimpleGraph.chromaticNumber_completeBipartiteGraph_unit_nat`,
  `PaperLib.SimpleGraph.strongOddChromaticNumberENat_eq_top_of_embedding_k1_nat`.
- **2-distance colorings, claw-free graphs & cycles**:
  `PaperLib.SimpleGraph.graphPower_two_eq_square`, `PaperLib.SimpleGraph.IsTwoDistanceColoring`,
  `PaperLib.SimpleGraph.twoDistanceChromaticNumberENat`,
  `PaperLib.SimpleGraph.twoDistanceChromaticNumber`,
  `PaperLib.SimpleGraph.IsTwoDistanceColoring.isStrongOddColoring`,
  `PaperLib.SimpleGraph.strongOddChromaticNumberENat_le_twoDistanceChromaticNumberENat`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_le_twoDistanceChromaticNumber`,
  `PaperLib.SimpleGraph.IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring`,
  `PaperLib.SimpleGraph.IsClawFree.strongOddChromaticNumberENat_eq_square_chromaticNumber`,
  `PaperLib.SimpleGraph.IsClawFree.strongOddChromaticNumber_eq_twoDistanceChromaticNumber`,
  `PaperLib.SimpleGraph.isClawFree_cycleGraph`,
  `PaperLib.SimpleGraph.cycleGraph_square_adj_add_one`,
  `PaperLib.SimpleGraph.cycleGraph_square_adj_add_two`,
  `PaperLib.SimpleGraph.three_mul_card_le_of_isIndepSet_cycleGraph_square`,
  `PaperLib.SimpleGraph.three_mul_ncard_le_of_isIndepSet_cycleGraph_square`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_cycleGraph`.
- **Planar conjecture & witnesses**: `PaperLib.SimpleGraph.StrongOddPlanarBound`,
  `PaperLib.SimpleGraph.StrongOddPlanarBound.le`,
  `PaperLib.SimpleGraph.strongOddPlanarBound_iff_forall`,
  `PaperLib.SimpleGraph.StrongOddPlanarBound.mono`,
  `PaperLib.SimpleGraph.StrongOddPlanarBound.chromaticNumber_le`,
  `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture`,
  `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture.le`,
  `PaperLib.SimpleGraph.not_strongOddPlanarBound_three`,
  `PaperLib.SimpleGraph.not_strongOddPlanarBound_four`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_top_fin_four`,
  `PaperLib.SimpleGraph.exists_isTopologicallyPlanar_strongOddChromaticNumber_eq_four`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_top_fin_five`,
  `PaperLib.SimpleGraph.exists_not_isTopologicallyPlanar_strongOddChromaticNumber_gt_four`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.strongOddChromaticNumber_completeBipartiteGraph_unit_fin_three`,
  `PaperLib.SimpleGraph.twoDistanceChromaticNumber_completeBipartiteGraph_unit_fin_three`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Coloring Bridge, Chromatic Bounds, and Neighborhood Oddness -/

section BridgeAndJoin

universe u
variable {V W α : Type*}

/-- Every strong odd coloring `c : V → α` of `G` yields a proper coloring `G.Coloring α`. -/
@[expose] def IsStrongOddColoring.toColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) : G.Coloring α :=
  Coloring.mk c fun hadj ↦ hc.adj_ne hadj

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsStrongOddColoring.toColoring`. -/
theorem IsStrongOddColoring.toColoring_def {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) :
    IsStrongOddColoring.toColoring hc = Coloring.mk c fun hadj ↦ hc.adj_ne hadj := rfl

@[simp, grind =]
lemma IsStrongOddColoring.toColoring_apply {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) (v : V) : IsStrongOddColoring.toColoring hc v = c v := rfl

/-- Any strong odd coloring using `Fin n` witnesses `n`-colorability of `G`. -/
theorem IsStrongOddColoring.colorable {G : SimpleGraph V} {n : ℕ} {c : V → Fin n}
    (hc : G.IsStrongOddColoring c) : G.Colorable n :=
  ⟨IsStrongOddColoring.toColoring hc⟩

/-- Post-composing a strong odd coloring with an injective map yields a strong odd coloring. -/
theorem IsStrongOddColoring.comp_injective {G : SimpleGraph V} {β : Type*} {c : V → α}
    (hc : G.IsStrongOddColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsStrongOddColoring (f ∘ c) := by
  refine (G.isStrongOddColoring_iff (f ∘ c)).mpr
    ⟨fun u v hadj ↦ hf.ne (hc.adj_ne hadj), fun v b hne ↦ ?_⟩
  obtain ⟨u, huN, hfu⟩ := hne
  have hpre : (f ∘ c) ⁻¹' {b} = c ⁻¹' {c u} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
    rw [← hfu]
    exact hf.eq_iff
  rw [hpre]
  exact ((G.isStrongOddColoring_iff c).mp hc).2 v (c u) ⟨u, huN, rfl⟩

/-- The chromatic number never exceeds the extended strong odd chromatic number:
$\chi(G) \le \chi_{\mathrm{so}}(G)$. -/
theorem chromaticNumber_le_strongOddChromaticNumberENat (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.strongOddChromaticNumberENat := by
  rw [strongOddChromaticNumberENat_def]
  exact le_iInf₂ fun _ ⟨_, hc⟩ ↦ (IsStrongOddColoring.colorable hc).chromaticNumber_le

/-- For every finite graph `G`, `G.chromaticNumber.toNat ≤ G.strongOddChromaticNumber`. -/
theorem toNat_chromaticNumber_le_strongOddChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.strongOddChromaticNumber := by
  rw [strongOddChromaticNumber_def]
  exact ENat.toNat_le_toNat (chromaticNumber_le_strongOddChromaticNumberENat G)
    G.strongOddChromaticNumberENat_ne_top

/-- Exact characterization of `G.strongOddChromaticNumberENat ≤ k` via existence of a `Fin k`
strong odd coloring, valid for arbitrary (finite or infinite) graphs and all `k : ℕ` (including
`k = 0`). -/
theorem strongOddChromaticNumberENat_le_iff_exists_coloring (G : SimpleGraph V) (k : ℕ) :
    G.strongOddChromaticNumberENat ≤ (k : ℕ∞) ↔ ∃ c : V → Fin k, G.IsStrongOddColoring c := by
  refine ⟨fun hk ↦ ?_, fun ⟨c, hc⟩ ↦ G.strongOddChromaticNumberENat_le_of_isStrongOddColoring hc⟩
  let S : Set ℕ := {n | ∃ c : V → Fin n, G.IsStrongOddColoring c}
  have hne : S.Nonempty := by
    by_contra hempty
    have htop : G.strongOddChromaticNumberENat = ⊤ := by
      simp only [strongOddChromaticNumberENat_def, iInf_eq_top]
      intro n hn
      exact False.elim (hempty ⟨n, hn⟩)
    rw [htop] at hk
    exact ENat.natCast_ne_top k (top_le_iff.mp hk)
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have heq : G.strongOddChromaticNumberENat = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (let ⟨_, hc⟩ := hmem; G.strongOddChromaticNumberENat_le_of_isStrongOddColoring hc)
    (by
      rw [strongOddChromaticNumberENat_def]
      exact le_iInf₂ fun n hn ↦ ENat.natCast_le_natCast.mpr (Nat.sInf_le hn))
  rw [heq, ENat.natCast_le_natCast] at hk
  obtain ⟨c, hc⟩ := hmem
  exact ⟨Fin.castLE hk ∘ c, IsStrongOddColoring.comp_injective hc (Fin.castLE_injective hk)⟩

/-- Exact characterization of `G.strongOddChromaticNumber ≤ k` for finite graphs. -/
theorem strongOddChromaticNumber_le_iff_exists_coloring [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.strongOddChromaticNumber ≤ k ↔ ∃ c : V → Fin k, G.IsStrongOddColoring c := by
  rw [← ENat.natCast_le_natCast, G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    strongOddChromaticNumberENat_le_iff_exists_coloring G]

/-- `G.strongOddChromaticNumberENat = 0` if and only if the vertex type `V` is empty. -/
@[simp]
theorem strongOddChromaticNumberENat_eq_zero_iff (G : SimpleGraph V) :
    G.strongOddChromaticNumberENat = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    strongOddChromaticNumberENat_le_iff_exists_coloring G]
  refine ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun _ ↦ ⟨isEmptyElim, ?_⟩⟩
  exact (G.isStrongOddColoring_iff isEmptyElim).mpr ⟨fun u ↦ isEmptyElim u, fun v ↦ isEmptyElim v⟩

/-- Every nonempty graph has `1 ≤ G.strongOddChromaticNumberENat`. -/
theorem one_le_strongOddChromaticNumberENat [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.strongOddChromaticNumberENat := by
  by_contra hlt
  have h0 : G.strongOddChromaticNumberENat = 0 := by
    have hlt' : G.strongOddChromaticNumberENat < 0 + 1 := by simpa using not_le.mp hlt
    exact nonpos_iff_eq_zero.mp (Order.le_of_lt_add_one hlt')
  exact not_isEmpty_of_nonempty V ((strongOddChromaticNumberENat_eq_zero_iff G).mp h0)

/-- For a finite graph, `G.strongOddChromaticNumber = 0` if and only if `V` is empty. -/
@[simp]
theorem strongOddChromaticNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.strongOddChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← ENat.natCast_inj (b := 0), Nat.cast_zero,
    G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat,
    strongOddChromaticNumberENat_eq_zero_iff G]

/-- Every finite nonempty graph satisfies `1 ≤ G.strongOddChromaticNumber`. -/
theorem one_le_strongOddChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.strongOddChromaticNumber := by
  rw [← ENat.natCast_le_natCast, Nat.cast_one,
    G.coe_strongOddChromaticNumber_eq_strongOddChromaticNumberENat]
  exact one_le_strongOddChromaticNumberENat G

/-- The strong odd chromatic number of the complete graph `⊤` on a finite type `V` equals
`Fintype.card V`. -/
@[simp]
theorem strongOddChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).strongOddChromaticNumber = Fintype.card V := by
  refine le_antisymm (⊤ : SimpleGraph V).strongOddChromaticNumber_le_card ?_
  calc Fintype.card V = (⊤ : SimpleGraph V).chromaticNumber.toNat := by simp
    _ ≤ (⊤ : SimpleGraph V).strongOddChromaticNumber :=
        toNat_chromaticNumber_le_strongOddChromaticNumber (⊤ : SimpleGraph V)

/-- Any graph possessing a vertex of infinite degree has `strongOddChromaticNumberENat = ⊤`. -/
theorem strongOddChromaticNumberENat_eq_top_of_infinite_neighborSet {G : SimpleGraph V} {v : V}
    (hv : (G.neighborSet v).Infinite) : G.strongOddChromaticNumberENat = ⊤ := by
  rw [strongOddChromaticNumberENat_def, iInf_eq_top]
  intro n
  rw [iInf_eq_top]
  rintro ⟨c, hc⟩
  have hex : ∃ a : Fin n, (G.neighborSet v ∩ c ⁻¹' {a}).Infinite := by
    by_contra hall
    push Not at hall
    have hfin : (⋃ a : Fin n, G.neighborSet v ∩ c ⁻¹' {a}).Finite :=
      Set.finite_iUnion fun a ↦ hall a
    have heq : (⋃ a : Fin n, G.neighborSet v ∩ c ⁻¹' {a}) = G.neighborSet v := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨c u, hu, rfl⟩⟩
    exact hv (heq ▸ hfin)
  obtain ⟨a, ha_inf⟩ := hex
  have hodd := ((G.isStrongOddColoring_iff c).mp hc).2 v a ha_inf.nonempty
  rw [ha_inf.ncard] at hodd
  exact False.elim (Nat.not_odd_zero hodd)

/-- Restricting a strong odd coloring to a subset `S` closed under `G`-neighborhoods yields a
strong odd coloring of the induced subgraph `G.induce S`. -/
theorem IsStrongOddColoring.induce_of_neighborSet_subset {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) {S : Set V} (hS : ∀ v ∈ S, G.neighborSet v ⊆ S) :
    (G.induce S).IsStrongOddColoring (c ∘ Subtype.val) := by
  refine ((G.induce S).isStrongOddColoring_iff (c ∘ Subtype.val)).mpr
    ⟨fun u v hadj ↦ hc.adj_ne hadj, fun v a hne ↦ ?_⟩
  have him : Subtype.val '' ((G.induce S).neighborSet v ∩ (c ∘ Subtype.val) ⁻¹' {a}) =
      G.neighborSet v.1 ∩ c ⁻¹' {a} := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, induce_adj, Set.mem_preimage,
      Set.mem_singleton_iff, Function.comp_apply, Subtype.exists]
    exact ⟨fun ⟨u, _, ⟨hadj, hcu⟩, hwu⟩ ↦ hwu ▸ ⟨hadj, hcu⟩,
      fun ⟨hadj, hcw⟩ ↦ ⟨w, hS v.1 v.2 hadj, ⟨hadj, hcw⟩, rfl⟩⟩
  have hodd := ((G.isStrongOddColoring_iff c).mp hc).2 v.1 a
    (by rw [← him]; exact hne.image Subtype.val)
  rwa [← him, Set.ncard_image_of_injective _ Subtype.val_injective] at hodd

/-- If `G.neighborSet v = S` and `c` is a strong odd coloring of `G`, then every color appearing in
`S` occurs an odd number of times in `S`. -/
theorem IsStrongOddColoring.odd_ncard_inter_of_neighborSet_eq {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) {v : V} {S : Set V} (hS : G.neighborSet v = S) {a : α}
    (hne : (S ∩ c ⁻¹' {a}).Nonempty) : Odd (S ∩ c ⁻¹' {a}).ncard := by
  rw [← hS] at hne ⊢
  exact ((G.isStrongOddColoring_iff c).mp hc).2 v a hne

/-- If `G.neighborSet v = S` and `c` is a strong odd coloring of `G`, then no vertex of `S` shares
the color of `v`. -/
theorem IsStrongOddColoring.ne_of_mem_of_neighborSet_eq {G : SimpleGraph V} {c : V → α}
    (hc : G.IsStrongOddColoring c) {v : V} {S : Set V} (hS : G.neighborSet v = S) {u : V}
    (hu : u ∈ S) : c u ≠ c v :=
  hc.adj_ne ((mem_neighborSet G v u).mp (hS ▸ hu)).symm

/-- In a strong odd coloring of a graph join `G.join H`, colors assigned on `V` are disjoint from
colors assigned on `W`. -/
theorem IsStrongOddColoring.join_ne {G : SimpleGraph V} {H : SimpleGraph W} {c : V ⊕ W → α}
    (hc : (G.join H).IsStrongOddColoring c) (u : V) (w : W) : c (.inl u) ≠ c (.inr w) :=
  hc.adj_ne (join_adj_inl_inr u w)

/-- In any strong odd coloring of `G.join H` with `W` nonempty (`w : W`), every color occurring in
`V` appears an odd (hence finite) number of times in `V`. -/
theorem IsStrongOddColoring.odd_ncard_inl_of_join {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V ⊕ W → α} (hc : (G.join H).IsStrongOddColoring c) (w : W) {a : α}
    (hne : {u : V | c (.inl u) = a}.Nonempty) : Odd {u : V | c (.inl u) = a}.ncard := by
  obtain ⟨u₀, hu₀⟩ := hne
  have him : (G.join H).neighborSet (.inr w) ∩ c ⁻¹' {a} =
      Sum.inl '' {u : V | c (.inl u) = a} := by
    ext x
    cases x with
    | inl u => simp [mem_neighborSet]
    | inr w' =>
      simp only [Set.mem_inter_iff, mem_neighborSet, join_adj_inr, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false,
        not_and]
      intro _ hcw'
      exact IsStrongOddColoring.join_ne hc u₀ w' (hu₀.trans hcw'.symm)
  have hne' : ((G.join H).neighborSet (.inr w) ∩ c ⁻¹' {a}).Nonempty :=
    ⟨.inl u₀, (G.join_adj_inr_inl (H := H) w u₀ : _), hu₀⟩
  have hodd := ((G.join H).isStrongOddColoring_iff c).mp hc |>.2 (.inr w) a hne'
  rwa [him, Set.ncard_image_of_injective _ Sum.inl_injective] at hodd

/-- In any strong odd coloring of `G.join H` with `V` nonempty (`v : V`), every color occurring in
`W` appears an odd (hence finite) number of times in `W`. -/
theorem IsStrongOddColoring.odd_ncard_inr_of_join {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V ⊕ W → α} (hc : (G.join H).IsStrongOddColoring c) (v : V) {a : α}
    (hne : {w : W | c (.inr w) = a}.Nonempty) : Odd {w : W | c (.inr w) = a}.ncard := by
  obtain ⟨w₀, hw₀⟩ := hne
  have him : (G.join H).neighborSet (.inl v) ∩ c ⁻¹' {a} =
      Sum.inr '' {w : W | c (.inr w) = a} := by
    ext x
    cases x with
    | inl u =>
      simp only [Set.mem_inter_iff, mem_neighborSet, join_adj_inl, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false,
        not_and]
      intro _ hcu
      exact (IsStrongOddColoring.join_ne hc u w₀).symm (hw₀.trans hcu.symm)
    | inr w => simp [mem_neighborSet]
  have hne' : ((G.join H).neighborSet (.inl v) ∩ c ⁻¹' {a}).Nonempty :=
    ⟨.inr w₀, (G.join_adj_inl_inr (H := H) v w₀ : _), hw₀⟩
  have hodd := ((G.join H).isStrongOddColoring_iff c).mp hc |>.2 (.inl v) a hne'
  rwa [him, Set.ncard_image_of_injective _ Sum.inr_injective] at hodd

end BridgeAndJoin

/-! ### 2. Pendant Odd-Parity Extension Theorem -/

section PendantExtension

universe u v
variable {V : Type u} {α : Type v}

/-- Vertex type of the pendant odd-parity extension of `G` with respect to `c : V → α`: alongside
every original vertex `.inl v`, we attach one pendant leaf `.inr p` for each pair `(v, a)` such
that color `a` appears a positive even (hence finite) number of times in `G.neighborSet v`. -/
abbrev PendantOddExtensionVertex (G : SimpleGraph V) (c : V → α) : Type (max u v) :=
  V ⊕ {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
    Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}

/-- The **pendant odd-parity extension** of `G` with respect to `c : V → α`: original vertices
retain their `G`-adjacencies, each pendant `p` is adjacent solely to `p.1.1`, and no two pendants
are adjacent. -/
@[expose] def pendantOddExtension (G : SimpleGraph V) (c : V → α) :
    SimpleGraph (PendantOddExtensionVertex G c) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr p => p.1.1 = v
    | .inr p, .inl v => p.1.1 = v
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => id

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.pendantOddExtension`. -/
theorem pendantOddExtension_def (G : SimpleGraph V) (c : V → α) :
    (pendantOddExtension G c).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inr p => p.1.1 = v
      | .inr p, .inl v => p.1.1 = v
      | .inr _, .inr _ => False := rfl

@[simp, grind =]
lemma pendantOddExtension_adj_inl_inl {G : SimpleGraph V} {c : V → α} {u v : V} :
    (pendantOddExtension G c).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
lemma pendantOddExtension_adj_inl_inr {G : SimpleGraph V} {c : V → α} {v : V}
    {p : {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
      Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}} :
    (pendantOddExtension G c).Adj (.inl v) (.inr p) ↔ p.1.1 = v := Iff.rfl

@[simp, grind =]
lemma pendantOddExtension_adj_inr_inl {G : SimpleGraph V} {c : V → α}
    {p : {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
      Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}} {v : V} :
    (pendantOddExtension G c).Adj (.inr p) (.inl v) ↔ p.1.1 = v := Iff.rfl

@[simp, grind =]
lemma pendantOddExtension_adj_inr_inr {G : SimpleGraph V} {c : V → α}
    {p q : {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
      Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}} :
    (pendantOddExtension G c).Adj (.inr p) (.inr q) ↔ False := Iff.rfl

/-- Full case-split characterization of adjacency in
`PaperLib.SimpleGraph.pendantOddExtension`. -/
@[grind =]
theorem pendantOddExtension_adj {G : SimpleGraph V} {c : V → α}
    {x y : PendantOddExtensionVertex G c} :
    (pendantOddExtension G c).Adj x y ↔
      (∃ u v, x = .inl u ∧ y = .inl v ∧ G.Adj u v) ∨
      (∃ v p, x = .inl v ∧ y = .inr p ∧ p.1.1 = v) ∨
      (∃ p v, x = .inr p ∧ y = .inl v ∧ p.1.1 = v) := by
  cases x <;> cases y <;> simp [eq_comm]

/-- Canonical induced-subgraph embedding of `G` into `pendantOddExtension G c`. -/
@[expose] def pendantOddExtensionInlEmb (G : SimpleGraph V) (c : V → α) :
    G ↪g pendantOddExtension G c where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.pendantOddExtensionInlEmb`. -/
theorem pendantOddExtensionInlEmb_def (G : SimpleGraph V) (c : V → α) :
    (pendantOddExtensionInlEmb G c : V → PendantOddExtensionVertex G c) = Sum.inl := rfl

@[simp, grind =]
lemma pendantOddExtensionInlEmb_apply (G : SimpleGraph V) (c : V → α) (v : V) :
    pendantOddExtensionInlEmb G c v = Sum.inl v := rfl

/-- Canonical coloring of `PendantOddExtensionVertex G c` extending `c : V → α` by giving each
pendant leaf `p` its recorded target color `p.1.2`. -/
@[expose] def pendantOddExtensionColoring {G : SimpleGraph V} (c : V → α) :
    PendantOddExtensionVertex G c → α
  | .inl v => c v
  | .inr p => p.1.2

/-- Definitional unfolding of `PaperLib.SimpleGraph.pendantOddExtensionColoring`. -/
theorem pendantOddExtensionColoring_def {G : SimpleGraph V} (c : V → α) :
    pendantOddExtensionColoring (G := G) c = fun x ↦ match x with
      | .inl v => c v
      | .inr p => p.1.2 := rfl

@[simp, grind =]
lemma pendantOddExtensionColoring_inl {G : SimpleGraph V} (c : V → α) (v : V) :
    pendantOddExtensionColoring (G := G) c (.inl v) = c v := rfl

@[simp, grind =]
lemma pendantOddExtensionColoring_inr {G : SimpleGraph V} (c : V → α)
    (p : {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
      Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}) :
    pendantOddExtensionColoring (G := G) c (.inr p) = p.1.2 := rfl

/-- The pendant odd-parity extension of any locally finite simple graph is locally finite. -/
noncomputable instance instLocallyFinitePendantOddExtension (G : SimpleGraph V) [G.LocallyFinite]
    (c : V → α) : (pendantOddExtension G c).LocallyFinite := fun x ↦ by
  cases x with
  | inl v =>
    have hfinN : (G.neighborSet v).Finite := Set.toFinite _
    have hfinP : (Subtype.val ⁻¹' ({v} ×ˢ (c '' G.neighborSet v)) :
        Set {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
          Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard}).Finite :=
      ((Set.finite_singleton v).prod (hfinN.image c)).preimage Subtype.val_injective.injOn
    have hfin : (Sum.inl '' G.neighborSet v ∪
        Sum.inr '' (Subtype.val ⁻¹' ({v} ×ˢ (c '' G.neighborSet v)))).Finite :=
      (hfinN.image Sum.inl).union (hfinP.image Sum.inr)
    refine (hfin.subset fun y hy ↦ ?_).fintype
    cases y with
    | inl u => exact Or.inl ⟨u, hy, rfl⟩
    | inr p =>
      have hpv : p.1.1 = v := hy
      obtain ⟨u, huN, hcu⟩ := p.2.1
      refine Or.inr ⟨p, ⟨hpv, u, ?_, hcu⟩, rfl⟩
      rwa [← hpv]
  | inr p =>
    refine ((Set.finite_singleton (.inl p.1.1)).subset fun y hy ↦ ?_).fintype
    cases y with
    | inl v => exact congrArg Sum.inl (pendantOddExtension_adj_inr_inl.mp hy).symm
    | inr q => exact False.elim hy

/-- Extending a proper coloring `c : V → α` of a locally finite graph `G` to
`pendantOddExtension G c` produces a strong odd coloring. -/
theorem isStrongOddColoring_pendantOddExtension_of_adj_ne {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → α} (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) :
    (pendantOddExtension G c).IsStrongOddColoring (pendantOddExtensionColoring (G := G) c) := by
  refine ((pendantOddExtension G c).isStrongOddColoring_iff
    (pendantOddExtensionColoring (G := G) c)).mpr ⟨fun x y hxy ↦ ?_, fun x a hne ↦ ?_⟩
  · cases x with
    | inl u =>
      cases y with
      | inl v => exact hc hxy
      | inr p =>
        obtain ⟨w, hwN, hcw⟩ := p.2.1
        have huw : G.Adj u w := (hxy : p.1.1 = u) ▸ hwN
        intro hceq
        exact hc huw (hceq.trans hcw.symm)
    | inr p =>
      cases y with
      | inl v =>
        obtain ⟨w, hwN, hcw⟩ := p.2.1
        have hvw : G.Adj v w := (hxy : p.1.1 = v) ▸ hwN
        intro hceq
        exact hc hvw (hceq.symm.trans hcw.symm)
      | inr q => exact False.elim hxy
  · cases x with
    | inr p =>
      have heq : (pendantOddExtension G c).neighborSet (.inr p) ∩
          pendantOddExtensionColoring (G := G) c ⁻¹' {a} = {.inl p.1.1} := by
        obtain ⟨y, hyN, hya⟩ := hne
        cases y with
        | inl v =>
          have hpv : p.1.1 = v := hyN
          ext z
          cases z with
          | inl w =>
            simp only [Set.mem_inter_iff, mem_neighborSet, pendantOddExtension_adj_inr_inl,
              Set.mem_preimage, pendantOddExtensionColoring_inl, Set.mem_singleton_iff,
              Sum.inl.injEq]
            exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, by rw [h, hpv]; exact hya⟩⟩
          | inr q => simp
        | inr q => exact False.elim hyN
      rw [heq, Set.ncard_singleton]
      exact odd_one
    | inl v =>
      let S : Set V := G.neighborSet v ∩ c ⁻¹' {a}
      have hSne : S.Nonempty := by
        obtain ⟨y, hyN, hya⟩ := hne
        cases y with
        | inl u => exact ⟨u, hyN, hya⟩
        | inr p =>
          have hpv : p.1.1 = v := hyN
          have hpa : p.1.2 = a := hya
          simpa [S, hpv, hpa] using p.2.1
      have hSfin : S.Finite := (Set.toFinite (G.neighborSet v)).inter_of_left _
      rcases Nat.even_or_odd S.ncard with hEven | hOdd
      · let p₀ : {p : V × α // (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).Nonempty ∧
            Even (G.neighborSet p.1 ∩ c ⁻¹' {p.2}).ncard} := ⟨(v, a), hSne, hEven⟩
        have heq : (pendantOddExtension G c).neighborSet (.inl v) ∩
            pendantOddExtensionColoring (G := G) c ⁻¹' {a} =
            insert (.inr p₀) (Sum.inl '' S) := by
          ext y
          cases y with
          | inl u =>
            simp only [Set.mem_inter_iff, mem_neighborSet, pendantOddExtension_adj_inl_inl,
              Set.mem_preimage, pendantOddExtensionColoring_inl, Set.mem_singleton_iff,
              Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Sum.inl.injEq,
              exists_eq_right, false_or, S]
          | inr p =>
            simp only [Set.mem_inter_iff, mem_neighborSet, pendantOddExtension_adj_inl_inr,
              Set.mem_preimage, pendantOddExtensionColoring_inr, Set.mem_singleton_iff,
              Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image, reduceCtorEq, and_false,
              exists_false, or_false]
            exact ⟨fun ⟨hpv, hpa⟩ ↦ Subtype.ext (Prod.ext hpv hpa),
              fun h ↦ ⟨congrArg (fun q ↦ q.1.1) h, congrArg (fun q ↦ q.1.2) h⟩⟩
        have hnotMem : (.inr p₀ : PendantOddExtensionVertex G c) ∉ Sum.inl '' S := by
          rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h
        rw [heq, Set.ncard_insert_of_notMem hnotMem (hSfin.image Sum.inl),
          Set.ncard_image_of_injective _ Sum.inl_injective]
        exact hEven.add_one
      · have heq : (pendantOddExtension G c).neighborSet (.inl v) ∩
            pendantOddExtensionColoring (G := G) c ⁻¹' {a} = Sum.inl '' S := by
          ext y
          cases y with
          | inl u =>
            simp only [Set.mem_inter_iff, mem_neighborSet, pendantOddExtension_adj_inl_inl,
              Set.mem_preimage, pendantOddExtensionColoring_inl, Set.mem_singleton_iff,
              Set.mem_image, Sum.inl.injEq, exists_eq_right, S]
          | inr p =>
            simp only [Set.mem_inter_iff, mem_neighborSet, pendantOddExtension_adj_inl_inr,
              Set.mem_preimage, pendantOddExtensionColoring_inr, Set.mem_singleton_iff,
              Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false, not_and]
            intro hpv hpa
            have hpeven : Even S.ncard := by simpa [S, hpv, hpa] using p.2.2
            exact Nat.not_odd_iff_even.mpr hpeven hOdd
        rwa [heq, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Every `G.Coloring α` on a locally finite graph `G` extends to a strong odd coloring of
`pendantOddExtension G c`. -/
theorem isStrongOddColoring_pendantOddExtension {G : SimpleGraph V} [G.LocallyFinite]
    (c : G.Coloring α) :
    (pendantOddExtension G c).IsStrongOddColoring (pendantOddExtensionColoring (G := G) c) :=
  isStrongOddColoring_pendantOddExtension_of_adj_ne fun _ _ h ↦ c.valid h

/-- For a locally finite graph `G` and any `c : G.Coloring (Fin k)`, the pendant odd-parity
extension satisfies `(pendantOddExtension G c).strongOddChromaticNumberENat ≤ k`. -/
theorem exists_isStrongOddColoring_pendantOddExtension_of_locallyFinite {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (c : G.Coloring (Fin k)) :
    (pendantOddExtension G c).strongOddChromaticNumberENat ≤ k :=
  strongOddChromaticNumberENat_le_of_isStrongOddColoring (isStrongOddColoring_pendantOddExtension c)

/-- **Pendant odd-parity extension theorem (locally finite / possibly infinite graphs)**: every
locally finite simple graph `G` on `V : Type u` embeds as an induced subgraph into a locally finite
simple graph `H` on `W : Type u` with `H.strongOddChromaticNumberENat = G.chromaticNumber`. -/
theorem exists_strongOddChromaticNumber_eq_chromaticNumber_of_locallyFinite
    (G : SimpleGraph V) [G.LocallyFinite] :
    ∃ (W : Type u) (H : SimpleGraph W) (_ : H.LocallyFinite) (_ : G ↪g H),
      H.strongOddChromaticNumberENat = G.chromaticNumber := by
  by_cases htop : G.chromaticNumber = ⊤
  · refine ⟨V, G, ‹G.LocallyFinite›, .refl, ?_⟩
    exact (top_le_iff.mp (htop ▸ chromaticNumber_le_strongOddChromaticNumberENat G)).trans htop.symm
  · have hcol : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top htop
    let c : G.Coloring (Fin G.chromaticNumber.toNat) := hcol.some
    refine ⟨PendantOddExtensionVertex G c, pendantOddExtension G c,
      instLocallyFinitePendantOddExtension G c, pendantOddExtensionInlEmb G c, le_antisymm ?_ ?_⟩
    · refine (exists_isStrongOddColoring_pendantOddExtension_of_locallyFinite c).trans ?_
      rw [ENat.natCast_toNat htop]
    · exact (chromaticNumber_mono_of_hom (pendantOddExtensionInlEmb G c).toHom).trans
        (chromaticNumber_le_strongOddChromaticNumberENat (pendantOddExtension G c))

/-- **Finite pendant odd-parity extension theorem**: every finite simple graph `G` on `V : Type u`
embeds as an induced subgraph into a finite simple graph `H` on `W : Type u` satisfying
`H.strongOddChromaticNumber = G.chromaticNumber.toNat`. -/
theorem exists_finite_strongOddChromaticNumber_eq_chromaticNumber [Finite V] (G : SimpleGraph V) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (_ : G ↪g H),
      H.strongOddChromaticNumber = G.chromaticNumber.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  let c : G.Coloring (Fin G.chromaticNumber.toNat) :=
    (colorable_chromaticNumber_of_fintype G).some
  let W : Type u := PendantOddExtensionVertex G c
  have hfinW : Finite W := inferInstanceAs (Finite (PendantOddExtensionVertex G c))
  refine ⟨W, hfinW, pendantOddExtension G c, pendantOddExtensionInlEmb G c, ?_⟩
  have hle : (pendantOddExtension G c).strongOddChromaticNumberENat ≤ G.chromaticNumber := by
    refine (exists_isStrongOddColoring_pendantOddExtension_of_locallyFinite c).trans ?_
    rw [ENat.natCast_toNat hne]
  have heqENat : (pendantOddExtension G c).strongOddChromaticNumberENat = G.chromaticNumber :=
    le_antisymm hle
      ((chromaticNumber_mono_of_hom (pendantOddExtensionInlEmb G c).toHom).trans
        (chromaticNumber_le_strongOddChromaticNumberENat (pendantOddExtension G c)))
  rw [strongOddChromaticNumber_def, heqENat]

/-- The countably infinite star $K_{1, \infty}$ (`completeBipartiteGraph Unit ℕ`) has chromatic
number `2`. -/
theorem chromaticNumber_completeBipartiteGraph_unit_nat :
    (completeBipartiteGraph Unit ℕ).chromaticNumber = 2 :=
  CompleteBipartiteGraph.chromaticNumber

/-- **Sharpness of local finiteness in the pendant extension theorem**: any graph `H` containing an
induced copy of $K_{1,\infty}$ (`completeBipartiteGraph Unit ℕ`) satisfies
`H.strongOddChromaticNumberENat = ⊤`. -/
theorem strongOddChromaticNumberENat_eq_top_of_embedding_k1_nat {W : Type*} {H : SimpleGraph W}
    (e : completeBipartiteGraph Unit ℕ ↪g H) : H.strongOddChromaticNumberENat = ⊤ := by
  refine strongOddChromaticNumberENat_eq_top_of_infinite_neighborSet
    (v := e (.inl ())) ?_
  have hsub : Set.range (fun k : ℕ ↦ e (.inr k)) ⊆ H.neighborSet (e (.inl ())) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_neighborSet, e.map_rel_iff]
    simp
  have hinf : (Set.range (fun k : ℕ ↦ e (.inr k))).Infinite :=
    Set.infinite_range_of_injective (e.injective.comp Sum.inr_injective)
  exact hinf.mono hsub

end PendantExtension

/-! ### 3. Two-Distance Colorings, Claw-Free Equivalence, and Cycles -/

section TwoDistanceAndClawFree

variable {V W α : Type*}

/-- The $2$-nd distance power `G.graphPower 2` coincides with `G.square`. -/
@[simp]
theorem graphPower_two_eq_square (G : SimpleGraph V) : G.graphPower 2 = G.square := by
  ext u v
  rw [graphPower_adj, square_adj_iff]
  refine and_congr_right fun hne ↦ ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have hle1 : G.edist u v ≤ 1 := by
        rw [show ((2 : ℕ) : ℕ∞) = 1 + 1 from by norm_num] at hlt
        exact (ENat.lt_add_one_iff ENat.one_ne_top).mp hlt
      exact Or.inl ((edist_le_one_iff_adj_or_eq.mp hle1).resolve_right hne)
    · obtain ⟨w, hw⟩ := (edist_eq_two_iff.mp heq).2.2
      rw [mem_commonNeighbors] at hw
      exact Or.inr ⟨w, hw.1, hw.2.symm⟩
  · rcases h with hadj | ⟨w, huw, hwv⟩
    · rw [edist_eq_one_iff_adj.mpr hadj]
      exact one_le_two
    · exact (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le

/-- A coloring `c : V → α` of `G` is a **2-distance coloring** if vertices adjacent in `G.square`
receive distinct colors. -/
@[expose] def IsTwoDistanceColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwoDistanceColoring`. -/
theorem isTwoDistanceColoring_def (G : SimpleGraph V) (c : V → α) :
    IsTwoDistanceColoring G c = ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v := rfl

@[grind =]
lemma isTwoDistanceColoring_iff {G : SimpleGraph V} {c : V → α} :
    IsTwoDistanceColoring G c ↔ ∀ ⦃u v : V⦄, G.square.Adj u v → c u ≠ c v := Iff.rfl

/-- Characterization of `IsTwoDistanceColoring` via adjacency in `G.graphPower 2`. -/
theorem isTwoDistanceColoring_iff_graphPower {G : SimpleGraph V} {c : V → α} :
    IsTwoDistanceColoring G c ↔ ∀ ⦃u v : V⦄, (G.graphPower 2).Adj u v → c u ≠ c v := by
  rw [isTwoDistanceColoring_iff, graphPower_two_eq_square G]

/-- Extended-distance characterization of `IsTwoDistanceColoring`: pairs with
`1 ≤ G.edist u v ≤ 2` receive distinct colors. -/
theorem isTwoDistanceColoring_iff_edist {G : SimpleGraph V} {c : V → α} :
    IsTwoDistanceColoring G c ↔
      ∀ ⦃u v : V⦄, 1 ≤ G.edist u v → G.edist u v ≤ 2 → c u ≠ c v := by
  rw [isTwoDistanceColoring_iff_graphPower]
  refine forall₂_congr fun u v ↦ ⟨fun h h1 h2 ↦ h ?_, fun h hadj ↦ ?_⟩
  · rw [graphPower_adj]
    refine ⟨fun heq ↦ ?_, h2⟩
    subst heq
    simp at h1
  · rw [graphPower_adj] at hadj
    exact h (Order.one_le_iff_pos.mpr (edist_pos_of_ne hadj.1)) hadj.2

/-- Every 2-distance coloring `c : V → α` of `G` yields a proper coloring `G.square.Coloring α`. -/
@[expose] def IsTwoDistanceColoring.toSquareColoring {G : SimpleGraph V} {c : V → α}
    (hc : IsTwoDistanceColoring G c) : G.square.Coloring α :=
  Coloring.mk c fun hadj ↦ hc hadj

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwoDistanceColoring.toSquareColoring`. -/
theorem IsTwoDistanceColoring.toSquareColoring_def {G : SimpleGraph V} {c : V → α}
    (hc : IsTwoDistanceColoring G c) :
    hc.toSquareColoring = Coloring.mk c fun hadj ↦ hc hadj := rfl

@[simp, grind =]
lemma IsTwoDistanceColoring.toSquareColoring_apply {G : SimpleGraph V} {c : V → α}
    (hc : IsTwoDistanceColoring G c) (v : V) : hc.toSquareColoring v = c v := rfl

/-- Any proper coloring of `G.square` is a 2-distance coloring of `G`. -/
theorem Coloring.isTwoDistanceColoring {G : SimpleGraph V} (c : G.square.Coloring α) :
    IsTwoDistanceColoring G c :=
  fun _ _ hadj ↦ c.valid hadj

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTwoDistanceColoring`. -/
theorem Iso.isTwoDistanceColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → α) :
    IsTwoDistanceColoring G (c ∘ e) ↔ IsTwoDistanceColoring H c := by
  refine ⟨fun hc u v hadj ↦ ?_, fun hc u v hadj ↦ hc (e.square.map_adj_iff.mpr hadj)⟩
  have h' : G.square.Adj (e.symm u) (e.symm v) :=
    e.square.map_adj_iff.mp (by simpa [e.square_apply] using hadj)
  simpa using hc h'

/-- The extended-natural **2-distance chromatic number** $\chi_2(G) := \chi(G^2)$ in
`ℕ∞`. -/
@[expose] noncomputable def twoDistanceChromaticNumberENat (G : SimpleGraph V) : ℕ∞ :=
  G.square.chromaticNumber

/-- Definitional unfolding of `PaperLib.SimpleGraph.twoDistanceChromaticNumberENat`. -/
theorem twoDistanceChromaticNumberENat_def (G : SimpleGraph V) :
    twoDistanceChromaticNumberENat G = G.square.chromaticNumber := rfl

/-- The natural-valued **2-distance chromatic number** $\chi_2(G) \in \mathbb{N}$. -/
@[expose] noncomputable def twoDistanceChromaticNumber (G : SimpleGraph V) : ℕ :=
  (twoDistanceChromaticNumberENat G).toNat

/-- Definitional unfolding of `PaperLib.SimpleGraph.twoDistanceChromaticNumber`. -/
theorem twoDistanceChromaticNumber_def (G : SimpleGraph V) :
    twoDistanceChromaticNumber G = (twoDistanceChromaticNumberENat G).toNat := rfl

/-- `twoDistanceChromaticNumberENat` is the infimum of `n` admitting a `Fin n` 2-distance
coloring. -/
theorem twoDistanceChromaticNumberENat_eq_iInf (G : SimpleGraph V) :
    twoDistanceChromaticNumberENat G =
      ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, IsTwoDistanceColoring G c), (n : ℕ∞) := by
  refine le_antisymm
    (le_iInf₂ fun n ⟨c, hc⟩ ↦ Colorable.chromaticNumber_le ⟨hc.toSquareColoring⟩)
    (le_iInf₂ fun n ⟨c⟩ ↦ iInf₂_le n ⟨c, Coloring.isTwoDistanceColoring c⟩)

/-- Upper bound on `twoDistanceChromaticNumberENat G` from an explicit `Fin n` 2-distance
coloring. -/
theorem twoDistanceChromaticNumberENat_le_of_isTwoDistanceColoring {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} (hc : IsTwoDistanceColoring G c) : twoDistanceChromaticNumberENat G ≤ n :=
  Colorable.chromaticNumber_le ⟨hc.toSquareColoring⟩

/-- Exact characterization of `twoDistanceChromaticNumberENat G ≤ k` via existence of a `Fin k`
2-distance coloring. -/
theorem twoDistanceChromaticNumberENat_le_iff_exists_coloring (G : SimpleGraph V) (k : ℕ) :
    twoDistanceChromaticNumberENat G ≤ (k : ℕ∞) ↔
      ∃ c : V → Fin k, IsTwoDistanceColoring G c := by
  rw [twoDistanceChromaticNumberENat_def, chromaticNumber_le_iff_colorable]
  exact ⟨fun ⟨c⟩ ↦ ⟨c, Coloring.isTwoDistanceColoring c⟩, fun ⟨_, hc⟩ ↦ ⟨hc.toSquareColoring⟩⟩

/-- Every finite graph has finite `twoDistanceChromaticNumberENat`. -/
theorem twoDistanceChromaticNumberENat_ne_top [Finite V] (G : SimpleGraph V) :
    twoDistanceChromaticNumberENat G ≠ ⊤ := by
  cases nonempty_fintype V
  exact (G.square.colorable_of_fintype.chromaticNumber_le.trans_lt
    (ENat.natCast_lt_top _)).ne

/-- Coercion from `twoDistanceChromaticNumber` to `twoDistanceChromaticNumberENat` on finite
graphs. -/
theorem coe_twoDistanceChromaticNumber_eq_twoDistanceChromaticNumberENat [Finite V]
    (G : SimpleGraph V) :
    (twoDistanceChromaticNumber G : ℕ∞) = twoDistanceChromaticNumberENat G :=
  ENat.natCast_toNat (twoDistanceChromaticNumberENat_ne_top G)

/-- Exact characterization of `twoDistanceChromaticNumber G ≤ k` for finite graphs. -/
theorem twoDistanceChromaticNumber_le_iff_exists_coloring [Finite V] (G : SimpleGraph V) (k : ℕ) :
    twoDistanceChromaticNumber G ≤ k ↔ ∃ c : V → Fin k, IsTwoDistanceColoring G c := by
  rw [← ENat.natCast_le_natCast,
    coe_twoDistanceChromaticNumber_eq_twoDistanceChromaticNumberENat G,
    twoDistanceChromaticNumberENat_le_iff_exists_coloring G]

/-- Every 2-distance coloring is a strong odd coloring (every color appears at most once in each
open neighborhood). -/
theorem IsTwoDistanceColoring.isStrongOddColoring {G : SimpleGraph V} {c : V → α}
    (hc : IsTwoDistanceColoring G c) : G.IsStrongOddColoring c := by
  refine (G.isStrongOddColoring_iff c).mpr
    ⟨fun _ _ hadj ↦ hc (G.le_square hadj), fun v a ⟨u, huN, hua⟩ ↦ ?_⟩
  have heq : G.neighborSet v ∩ c ⁻¹' {a} = {u} := by
    refine Set.ext fun w ↦ ⟨fun ⟨hwN, hwa⟩ ↦ by_contra fun hwu ↦ ?_, fun h ↦ h ▸ ⟨huN, hua⟩⟩
    have hadj2 : G.square.Adj w u :=
      (square_adj_iff G w u).mpr ⟨hwu, Or.inr ⟨v, hwN.symm, huN⟩⟩
    exact hc hadj2 (hwa.trans hua.symm)
  rw [heq, Set.ncard_singleton]
  exact odd_one

/-- Universal lower bound $\chi_{\mathrm{so}}(G) \le \chi_2(G)$ in `ℕ∞`. -/
theorem strongOddChromaticNumberENat_le_twoDistanceChromaticNumberENat (G : SimpleGraph V) :
    G.strongOddChromaticNumberENat ≤ twoDistanceChromaticNumberENat G := by
  rw [twoDistanceChromaticNumberENat_eq_iInf]
  exact le_iInf₂ fun _ ⟨_, hc⟩ ↦ G.strongOddChromaticNumberENat_le_of_isStrongOddColoring
    hc.isStrongOddColoring

/-- Universal lower bound $\chi_{\mathrm{so}}(G) \le \chi_2(G)$ in `ℕ` for finite graphs. -/
theorem strongOddChromaticNumber_le_twoDistanceChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.strongOddChromaticNumber ≤ twoDistanceChromaticNumber G := by
  rw [strongOddChromaticNumber_def, twoDistanceChromaticNumber_def]
  exact ENat.toNat_le_toNat (strongOddChromaticNumberENat_le_twoDistanceChromaticNumberENat G)
    (twoDistanceChromaticNumberENat_ne_top G)

/-- **Claw-free characterization of strong odd colorings**: in any claw-free graph, a coloring is a
strong odd coloring if and only if it is a 2-distance coloring. -/
theorem IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring {G : SimpleGraph V}
    (hG : G.IsClawFree) (c : V → α) :
    G.IsStrongOddColoring c ↔ IsTwoDistanceColoring G c := by
  refine ⟨fun hc u v hadj ↦ ?_, IsTwoDistanceColoring.isStrongOddColoring⟩
  intro hceq
  have hS : G.square.IsIndepSet (c ⁻¹' {c u}) :=
    (hG.isOddIndepSet_iff_square_isIndepSet (c ⁻¹' {c u})).mp
      (hc.isOddIndepSet_preimage_singleton (c u))
  exact hS (by simp) (by simp [hceq]) hadj.ne hadj

/-- In a claw-free graph, $\chi_{\mathrm{so}}(G) = \chi(G^2)$ in `ℕ∞`. -/
theorem IsClawFree.strongOddChromaticNumberENat_eq_square_chromaticNumber {G : SimpleGraph V}
    (hG : G.IsClawFree) : G.strongOddChromaticNumberENat = G.square.chromaticNumber := by
  rw [← twoDistanceChromaticNumberENat_def, strongOddChromaticNumberENat_def,
    twoDistanceChromaticNumberENat_eq_iInf]
  simp_rw [IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring hG]

/-- In a claw-free graph,
`G.strongOddChromaticNumberENat = twoDistanceChromaticNumberENat G`. -/
theorem IsClawFree.strongOddChromaticNumberENat_eq_twoDistanceChromaticNumberENat
    {G : SimpleGraph V} (hG : G.IsClawFree) :
    G.strongOddChromaticNumberENat = twoDistanceChromaticNumberENat G :=
  IsClawFree.strongOddChromaticNumberENat_eq_square_chromaticNumber hG

/-- In a claw-free graph, `G.strongOddChromaticNumber = twoDistanceChromaticNumber G`. -/
theorem IsClawFree.strongOddChromaticNumber_eq_twoDistanceChromaticNumber {G : SimpleGraph V}
    (hG : G.IsClawFree) :
    G.strongOddChromaticNumber = twoDistanceChromaticNumber G := by
  rw [strongOddChromaticNumber_def, twoDistanceChromaticNumber_def,
    IsClawFree.strongOddChromaticNumberENat_eq_twoDistanceChromaticNumberENat hG]

/-- Every cycle graph `cycleGraph n` is claw-free. -/
theorem isClawFree_cycleGraph (n : ℕ) : (cycleGraph n).IsClawFree := by
  rw [isClawFree_iff]
  intro v t ht hnt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (by rw [hnt.2]; omega)
  have hadj := TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (ht ha) (ht hb) (ht hc)
  rcases hadj with h | h | h
  · exact hab h
  · exact hbc h
  · exact hac h.symm

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    (u + 1).val = if u.val + 1 < n then u.val + 1 else 0 := by
  have hu := u.isLt
  change (u.val + (1 : Fin n).val) % n = _
  have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hEq : u.val + 1 = n := by omega
    rw [hEq, Nat.mod_self]

private lemma fin_add_two_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (u + 2).val = if u.val + 2 < n then u.val + 2 else u.val + 2 - n := by
  have hu := u.isLt
  change (u.val + (2 : Fin n).val) % n = _
  have h2 : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  rw [h2]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hlt2 : u.val + 2 - n < n := by omega
    conv_lhs => rw [show u.val + 2 = (u.val + 2 - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]

private lemma fin_add_one_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    u + 1 + 1 = u + 2 := by
  refine Fin.ext ?_
  have hu := u.isLt
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega), fin_add_two_val hn]
  split_ifs <;> omega

/-- Consecutive vertices `u` and `u + 1` in `cycleGraph n` (`3 ≤ n`) are adjacent in
`(cycleGraph n).square`. -/
theorem cycleGraph_square_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).square.Adj u (u + 1) :=
  (cycleGraph n).le_square (TauCeti.cycleGraph_adj_add_one hn u)

/-- Vertices `u` and `u + 2` at cyclic step `2` in `cycleGraph n` (`3 ≤ n`) are adjacent in
`(cycleGraph n).square`. -/
theorem cycleGraph_square_adj_add_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).square.Adj u (u + 2) := by
  have hu := u.isLt
  have hne : u ≠ u + 2 := by
    intro h
    have hv := congrArg Fin.val h
    rw [fin_add_two_val hn] at hv
    split_ifs at hv <;> omega
  refine (square_adj_iff (cycleGraph n) u (u + 2)).mpr ⟨hne, Or.inr ⟨u + 1, ?_, ?_⟩⟩
  · exact TauCeti.cycleGraph_adj_add_one hn u
  · rw [← fin_add_one_add_one hn u]
    exact TauCeti.cycleGraph_adj_add_one hn (u + 1)

/-- Any independent set `S` in `(cycleGraph n).square` (`3 ≤ n`) satisfies `3 * S.card ≤ n`. -/
theorem three_mul_card_le_of_isIndepSet_cycleGraph_square {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin n)} (hS : (cycleGraph n).square.IsIndepSet (S : Set (Fin n))) :
    3 * S.card ≤ n := by
  have : NeZero n := ⟨by omega⟩
  let f : S × Fin 3 → Fin n := fun p ↦ p.1.1 + ⟨p.2.val, by omega⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ hij
    have huS : u ∈ (S : Set (Fin n)) := hu
    have hvS : v ∈ (S : Set (Fin n)) := hv
    have hadj : ∀ {a b : Fin n}, a ∈ (S : Set (Fin n)) → b ∈ (S : Set (Fin n)) →
        b = a + 1 ∨ b = a + 2 → False := by
      rintro a b ha hb (rfl | rfl)
      · exact hS ha hb (cycleGraph_square_adj_add_one hn a).ne
          (cycleGraph_square_adj_add_one hn a)
      · exact hS ha hb (cycleGraph_square_adj_add_two hn a).ne
          (cycleGraph_square_adj_add_two hn a)
    have h1 : (⟨1, by omega⟩ : Fin n) = 1 :=
      Fin.ext (by change 1 = 1 % n; rw [Nat.mod_eq_of_lt (by omega)])
    have h2 : (⟨2, by omega⟩ : Fin n) = 2 :=
      Fin.ext (by change 2 = 2 % n; rw [Nat.mod_eq_of_lt (by omega)])
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rw [add_zero, add_zero] at hij; subst hij; rfl
    · rw [add_zero, h1] at hij; exact False.elim (hadj hvS huS (Or.inl hij))
    · rw [add_zero, h2] at hij; exact False.elim (hadj hvS huS (Or.inr hij))
    · rw [add_zero, h1] at hij; exact False.elim (hadj huS hvS (Or.inl hij.symm))
    · rw [h1] at hij; have heq := add_right_cancel hij; subst heq; rfl
    · rw [h1, h2, ← fin_add_one_add_one hn v] at hij
      exact False.elim (hadj hvS huS (Or.inl (add_right_cancel hij)))
    · rw [add_zero, h2] at hij; exact False.elim (hadj huS hvS (Or.inr hij.symm))
    · rw [h1, h2, ← fin_add_one_add_one hn u] at hij
      exact False.elim (hadj huS hvS (Or.inl (add_right_cancel hij.symm)))
    · rw [h2] at hij; have heq := add_right_cancel hij; subst heq; rfl
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Set-`ncard` form of `PaperLib.SimpleGraph.three_mul_card_le_of_isIndepSet_cycleGraph_square`:
every independent set `S` in `(cycleGraph n).square` (`3 ≤ n`) satisfies `3 * S.ncard ≤ n`. -/
theorem three_mul_ncard_le_of_isIndepSet_cycleGraph_square {n : ℕ} (hn : 3 ≤ n)
    {S : Set (Fin n)} (hS : (cycleGraph n).square.IsIndepSet S) : 3 * S.ncard ≤ n := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite S)]
  exact three_mul_card_le_of_isIndepSet_cycleGraph_square hn (by simpa using hS)

private lemma isTwoDistanceColoring_cycleGraph_of_add_one_add_two {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {c : Fin n → α}
    (h1 : ∀ u : Fin n, c u ≠ c (u + 1)) (h2 : ∀ u : Fin n, c u ≠ c (u + 2)) :
    IsTwoDistanceColoring (cycleGraph n) c := by
  rw [isTwoDistanceColoring_iff]
  intro u v hadj
  obtain ⟨hne, h⟩ := (square_adj_iff (cycleGraph n) u v).mp hadj
  rcases h with hadj1 | ⟨w, huw, hwv⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj1 with rfl | rfl
    · exact h1 u
    · exact (h1 v).symm
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huw with hw1 | hu1 <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hwv with hv1 | hw2
    · rw [hv1, hw1, fin_add_one_add_one hn u]
      exact h2 u
    · exact False.elim (hne (add_right_cancel (hw1.symm.trans hw2)))
    · exact False.elim (hne (by rw [hu1, hv1]))
    · rw [hu1, hw2, fin_add_one_add_one hn v]
      exact (h2 v).symm

private lemma not_isTwoDistanceColoring_fin_three_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (hd : ¬ 3 ∣ n) (c : Fin n → Fin 3) : ¬ IsTwoDistanceColoring (cycleGraph n) c := by
  intro hc
  have : NeZero n := ⟨by omega⟩
  let f : ℕ → Fin 3 := fun k ↦ c ⟨k % n, Nat.mod_lt k (by omega)⟩
  have hstep : ∀ k : ℕ, f k ≠ f (k + 1) ∧ f k ≠ f (k + 2) := fun k ↦ by
    let u : Fin n := ⟨k % n, Nat.mod_lt k (by omega)⟩
    have hu1 : u + 1 = ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      change (k % n + (1 : Fin n).val) % n = (k + 1) % n
      rw [show (1 : Fin n).val = 1 % n from rfl, ← Nat.add_mod])
    have hu2 : u + 2 = ⟨(k + 2) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
      change (k % n + (2 : Fin n).val) % n = (k + 2) % n
      rw [show (2 : Fin n).val = 2 % n from rfl, ← Nat.add_mod])
    refine ⟨?_, ?_⟩
    · simpa [f, u, hu1] using hc (cycleGraph_square_adj_add_one hn u)
    · simpa [f, u, hu2] using hc (cycleGraph_square_adj_add_two hn u)
  have hfin3 : ∀ a b d x : Fin 3, a ≠ b → b ≠ d → a ≠ d → b ≠ x → d ≠ x → x = a := by
    intro a b d x hab hbd had hbx hdx
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases x <;> simp_all
  have hper3 : ∀ k : ℕ, f (k + 3) = f k := fun k ↦
    hfin3 (f k) (f (k + 1)) (f (k + 2)) (f (k + 3))
      (hstep k).1 (hstep (k + 1)).1 (hstep k).2
      (hstep (k + 1)).2 (hstep (k + 2)).1
  have hmul : ∀ q r : ℕ, f (3 * q + r) = f r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show 3 * (q + 1) + r = (3 * q + r) + 3 from by omega, hper3, ih]
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : f (n % 3) = f 0 := by
    rw [← hmul (n / 3) (n % 3), hdiv]
    simp [f]
  have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · exact (hstep 0).1 (h1 ▸ hmod).symm
  · exact (hstep 0).2 (h2 ▸ hmod).symm

/-- `cycleGraph 0` has strong odd chromatic number `0`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_zero :
    (cycleGraph 0).strongOddChromaticNumber = 0 :=
  (strongOddChromaticNumber_eq_zero_iff (cycleGraph 0)).mpr inferInstance

/-- `cycleGraph 1` has strong odd chromatic number `1`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_one :
    (cycleGraph 1).strongOddChromaticNumber = 1 :=
  le_antisymm
    ((cycleGraph 1).strongOddChromaticNumber_le_card.trans_eq (Fintype.card_fin 1))
    (one_le_strongOddChromaticNumber (cycleGraph 1))

/-- `cycleGraph 2` has strong odd chromatic number `2`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_two :
    (cycleGraph 2).strongOddChromaticNumber = 2 := by
  rw [cycleGraph_two_eq_top, strongOddChromaticNumber_top, Fintype.card_fin]

/-- `cycleGraph 3` has strong odd chromatic number `3`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_three :
    (cycleGraph 3).strongOddChromaticNumber = 3 := by
  rw [cycleGraph_three_eq_top, strongOddChromaticNumber_top, Fintype.card_fin]

/-- `cycleGraph 4` has strong odd chromatic number `4`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_four :
    (cycleGraph 4).strongOddChromaticNumber = 4 := by
  refine le_antisymm
    ((cycleGraph 4).strongOddChromaticNumber_le_card.trans_eq (Fintype.card_fin 4)) ?_
  by_contra hlt
  have hle : (cycleGraph 4).strongOddChromaticNumber ≤ 3 := by omega
  obtain ⟨c, hc⟩ := (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph 4) 3).mp hle
  exact not_isTwoDistanceColoring_fin_three_cycleGraph (by decide) (by decide) c
    ((IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring (isClawFree_cycleGraph 4) c).mp hc)

/-- `cycleGraph 5` has strong odd chromatic number `5`. -/
@[simp]
theorem strongOddChromaticNumber_cycleGraph_five :
    (cycleGraph 5).strongOddChromaticNumber = 5 := by
  refine le_antisymm
    ((cycleGraph 5).strongOddChromaticNumber_le_card.trans_eq (Fintype.card_fin 5)) ?_
  by_contra hlt
  have hle : (cycleGraph 5).strongOddChromaticNumber ≤ 4 := by omega
  obtain ⟨c, hc⟩ := (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph 5) 4).mp hle
  have h2 : IsTwoDistanceColoring (cycleGraph 5) c :=
    (IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring (isClawFree_cycleGraph 5) c).mp hc
  have h3' : ∀ u v : Fin 5, (v - u).val = 3 → u = v + 2 := by decide
  have h4' : ∀ u v : Fin 5, (v - u).val = 4 → u = v + 1 := by decide
  have hinj : Function.Injective c := by
    intro u v hceq
    by_contra huv
    have hdiff : (v - u).val = 1 ∨ (v - u).val = 2 ∨ (v - u).val = 3 ∨ (v - u).val = 4 := by
      have hne0 : (v - u).val ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext h0)).symm
      omega
    rcases hdiff with h1 | h2' | h3 | h4
    · have hv : v = u + 1 := eq_add_of_sub_eq' (Fin.ext h1)
      exact h2 (hv ▸ cycleGraph_square_adj_add_one (by decide) u) hceq
    · have hv : v = u + 2 := eq_add_of_sub_eq' (Fin.ext h2')
      exact h2 (hv ▸ cycleGraph_square_adj_add_two (by decide) u) hceq
    · exact h2 (h3' u v h3 ▸ cycleGraph_square_adj_add_two (by decide) v) hceq.symm
    · exact h2 (h4' u v h4 ▸ cycleGraph_square_adj_add_one (by decide) v) hceq.symm
  have hcard := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every cycle graph `cycleGraph n` of length `3 ≤ n` divisible by `3` has strong odd chromatic
number `3`. -/
theorem strongOddChromaticNumber_cycleGraph_of_dvd {n : ℕ} (hn : 3 ≤ n) (hd : 3 ∣ n) :
    (cycleGraph n).strongOddChromaticNumber = 3 := by
  have : NeZero n := ⟨by omega⟩
  let c : Fin n → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have h2 : IsTwoDistanceColoring (cycleGraph n) c := by
    refine isTwoDistanceColoring_cycleGraph_of_add_one_add_two hn (fun u ↦ ?_) (fun u ↦ ?_)
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      simp only [c] at hv
      rw [fin_add_one_val (by omega)] at hv
      have hmod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      split_ifs at hv <;> omega
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      simp only [c] at hv
      rw [fin_add_two_val hn] at hv
      have hmod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      split_ifs at hv <;> omega
  have hle : (cycleGraph n).strongOddChromaticNumber ≤ 3 :=
    (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph n) 3).mpr
      ⟨c, h2.isStrongOddColoring⟩
  have hge : 3 ≤ (cycleGraph n).strongOddChromaticNumber := by
    by_contra hlt
    have hle2 : (cycleGraph n).strongOddChromaticNumber ≤ 2 := by omega
    obtain ⟨c2, hc2⟩ := (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph n) 2).mp hle2
    have h2' :=
      (IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring (isClawFree_cycleGraph n) c2).mp hc2
    have h01 : c2 ⟨0, by omega⟩ ≠ c2 ⟨1, by omega⟩ := by
      have hv : (⟨0, by omega⟩ + 1 : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (by rw [fin_add_one_val (by omega)]; simp; omega)
      exact hv ▸ h2' (cycleGraph_square_adj_add_one hn ⟨0, by omega⟩)
    have h02 : c2 ⟨0, by omega⟩ ≠ c2 ⟨2, by omega⟩ := by
      have hv : (⟨0, by omega⟩ + 2 : Fin n) = ⟨2, by omega⟩ :=
        Fin.ext (by rw [fin_add_two_val hn]; simp; omega)
      exact hv ▸ h2' (cycleGraph_square_adj_add_two hn ⟨0, by omega⟩)
    have h12 : c2 ⟨1, by omega⟩ ≠ c2 ⟨2, by omega⟩ := by
      have hv : (⟨1, by omega⟩ + 1 : Fin n) = ⟨2, by omega⟩ :=
        Fin.ext (by rw [fin_add_one_val (by omega)]; simp; omega)
      exact hv ▸ h2' (cycleGraph_square_adj_add_one hn ⟨1, by omega⟩)
    have hfin2 : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by
      intro x y z hxy hxz hyz
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    exact hfin2 _ _ _ h01 h02 h12
  omega

private lemma exists_isTwoDistanceColoring_fin_four_cycleGraph {n : ℕ} (hn : 6 ≤ n)
    (hd : ¬ 3 ∣ n) : ∃ c : Fin n → Fin 4, IsTwoDistanceColoring (cycleGraph n) c := by
  have : NeZero n := ⟨by omega⟩
  have hrem : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · let f : ℕ → ℕ := fun i ↦ if i = n - 1 then 3 else i % 3
    let c : Fin n → Fin 4 := fun i ↦ ⟨f i.val, by dsimp [f]; split_ifs <;> omega⟩
    refine ⟨c, isTwoDistanceColoring_cycleGraph_of_add_one_add_two (by omega)
      (fun u ↦ ?_) (fun u ↦ ?_)⟩
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      dsimp [c, f] at hv
      rw [fin_add_one_val (by omega)] at hv
      split_ifs at hv <;> omega
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      dsimp [c, f] at hv
      rw [fin_add_two_val (by omega)] at hv
      split_ifs at hv <;> omega
  · have hn8 : 8 ≤ n := by omega
    let f : ℕ → ℕ := fun i ↦
      if i < n - 5 then i % 3 else if i = n - 5 then 3 else i - (n - 4)
    let c : Fin n → Fin 4 := fun i ↦
      ⟨f i.val, by have hi := i.isLt; dsimp [f]; split_ifs <;> omega⟩
    refine ⟨c, isTwoDistanceColoring_cycleGraph_of_add_one_add_two (by omega)
      (fun u ↦ ?_) (fun u ↦ ?_)⟩
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      dsimp [c, f] at hv
      rw [fin_add_one_val (by omega)] at hv
      split_ifs at hv <;> omega
    · intro h
      have hu := u.isLt
      have hv := congrArg Fin.val h
      dsimp [c, f] at hv
      rw [fin_add_two_val (by omega)] at hv
      split_ifs at hv <;> omega

/-- Every cycle graph `cycleGraph n` of length `6 ≤ n` not divisible by `3` has strong odd
chromatic number `4`. -/
theorem strongOddChromaticNumber_cycleGraph_of_not_dvd {n : ℕ} (hn : 6 ≤ n) (hd : ¬ 3 ∣ n) :
    (cycleGraph n).strongOddChromaticNumber = 4 := by
  obtain ⟨c, hc⟩ := exists_isTwoDistanceColoring_fin_four_cycleGraph hn hd
  have hle : (cycleGraph n).strongOddChromaticNumber ≤ 4 :=
    (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph n) 4).mpr
      ⟨c, hc.isStrongOddColoring⟩
  have hge : 4 ≤ (cycleGraph n).strongOddChromaticNumber := by
    by_contra hlt
    have hle3 : (cycleGraph n).strongOddChromaticNumber ≤ 3 := by omega
    obtain ⟨c3, hc3⟩ := (strongOddChromaticNumber_le_iff_exists_coloring (cycleGraph n) 3).mp hle3
    exact not_isTwoDistanceColoring_fin_three_cycleGraph (by omega) hd c3
      ((IsClawFree.isStrongOddColoring_iff_isTwoDistanceColoring (isClawFree_cycleGraph n) c3).mp
        hc3)
  omega

/-- Complete evaluation of `(cycleGraph n).strongOddChromaticNumber` for every `n : ℕ`. -/
theorem strongOddChromaticNumber_cycleGraph (n : ℕ) :
    (cycleGraph n).strongOddChromaticNumber =
      if n ≤ 5 then n else if 3 ∣ n then 3 else 4 := by
  split_ifs with hle hd
  · interval_cases n
    · exact strongOddChromaticNumber_cycleGraph_zero
    · exact strongOddChromaticNumber_cycleGraph_one
    · exact strongOddChromaticNumber_cycleGraph_two
    · exact strongOddChromaticNumber_cycleGraph_three
    · exact strongOddChromaticNumber_cycleGraph_four
    · exact strongOddChromaticNumber_cycleGraph_five
  · exact strongOddChromaticNumber_cycleGraph_of_dvd (by omega) hd
  · exact strongOddChromaticNumber_cycleGraph_of_not_dvd (by omega) hd

end TwoDistanceAndClawFree

/-! ### 4. Planar Strong Odd Chromatic Conjecture and Witnesses -/

section PlanarAndWitnesses

universe u

/-- Uniform planar strong odd `c`-coloring bound: every finite topologically planar simple
graph admits a strong odd coloring with at most `c` colors. -/
@[expose] def StrongOddPlanarBound (c : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.IsTopologicallyPlanar →
    G.strongOddChromaticNumber ≤ c

/-- Definitional unfolding of `PaperLib.SimpleGraph.StrongOddPlanarBound`. -/
theorem strongOddPlanarBound_def (c : ℕ) :
    StrongOddPlanarBound c =
      ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.IsTopologicallyPlanar →
        G.strongOddChromaticNumber ≤ c := rfl

/-- Explicit characterization of `PaperLib.SimpleGraph.StrongOddPlanarBound`. -/
theorem strongOddPlanarBound_iff (c : ℕ) :
    StrongOddPlanarBound c ↔
      ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.IsTopologicallyPlanar →
        G.strongOddChromaticNumber ≤ c := Iff.rfl

/-- Universe-polymorphic implication of `PaperLib.SimpleGraph.StrongOddPlanarBound`: assuming
`StrongOddPlanarBound c`, every finite topologically planar graph in any universe `Type u` has
`strongOddChromaticNumber ≤ c`. -/
theorem StrongOddPlanarBound.le {c : ℕ} (h : StrongOddPlanarBound c) {V : Type u} [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) : G.strongOddChromaticNumber ≤ c := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G ≃g G.map e := Iso.map e G
  have hP' : (G.map e).IsTopologicallyPlanar := iso.isTopologicallyPlanar_iff.mp hP
  rw [iso.strongOddChromaticNumber_eq]
  exact h (G.map e) hP'

/-- Universe-polymorphic equivalence for `PaperLib.SimpleGraph.StrongOddPlanarBound`. -/
theorem strongOddPlanarBound_iff_forall (c : ℕ) :
    StrongOddPlanarBound c ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V), G.IsTopologicallyPlanar →
        G.strongOddChromaticNumber ≤ c := by
  refine ⟨fun h {V} _ G hP ↦ h.le hP, fun h {V} _ G hP ↦ ?_⟩
  let iso : G.comap (ULift.down : ULift.{u} V → V) ≃g G := Iso.comap Equiv.ulift G
  have hP' : (G.comap (ULift.down : ULift.{u} V → V)).IsTopologicallyPlanar :=
    iso.isTopologicallyPlanar_iff.mpr hP
  rw [← iso.strongOddChromaticNumber_eq]
  exact h _ hP'

/-- Monotonicity of `PaperLib.SimpleGraph.StrongOddPlanarBound` in the color bound `c`. -/
theorem StrongOddPlanarBound.mono {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (h : StrongOddPlanarBound c₁) :
    StrongOddPlanarBound c₂ :=
  fun G hP ↦ (h G hP).trans hc

/-- Conditional chromatic-number bound: `StrongOddPlanarBound c` implies every finite topologically
planar graph is `c`-colorable (`G.chromaticNumber ≤ c`). -/
theorem StrongOddPlanarBound.chromaticNumber_le {c : ℕ} (h : StrongOddPlanarBound c) {V : Type*}
    [Finite V] {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) : G.chromaticNumber ≤ c := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  rw [← ENat.natCast_toNat hne]
  exact ENat.natCast_le_natCast.mpr
    ((toNat_chromaticNumber_le_strongOddChromaticNumber G).trans (h.le hP))

/-- **Pang–Miao–Fan planar strong odd 13-coloring conjecture** (2026): every finite topologically
planar simple graph has `strongOddChromaticNumber ≤ 13` (`StrongOddPlanarBound 13`). -/
@[expose] def PangMiaoFanStrongOddConjecture : Prop :=
  StrongOddPlanarBound 13

/-- Definitional unfolding of `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture`. -/
theorem pangMiaoFanStrongOddConjecture_def :
    PangMiaoFanStrongOddConjecture = StrongOddPlanarBound 13 := rfl

/-- Explicit characterization of `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture`. -/
theorem pangMiaoFanStrongOddConjecture_iff :
    PangMiaoFanStrongOddConjecture ↔ StrongOddPlanarBound 13 := Iff.rfl

/-- Universe-polymorphic consequence of `PaperLib.SimpleGraph.PangMiaoFanStrongOddConjecture`. -/
theorem PangMiaoFanStrongOddConjecture.le (h : PangMiaoFanStrongOddConjecture) {V : Type u}
    [Finite V] {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    G.strongOddChromaticNumber ≤ 13 :=
  StrongOddPlanarBound.le h hP

/-- The planar complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has strong odd chromatic number
`4`. -/
theorem strongOddChromaticNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).strongOddChromaticNumber = 4 := by
  rw [strongOddChromaticNumber_top, Fintype.card_fin]

/-- **Sharpness witness for `StrongOddPlanarBound`**: $K_4$ is topologically planar and achieves
`strongOddChromaticNumber = 4`. -/
theorem exists_isTopologicallyPlanar_strongOddChromaticNumber_eq_four :
    ∃ G : SimpleGraph (Fin 4), G.IsTopologicallyPlanar ∧ G.strongOddChromaticNumber = 4 :=
  ⟨⊤, isTopologicallyPlanar_completeGraph_fin4, strongOddChromaticNumber_top_fin_four⟩

/-- Refutation of `StrongOddPlanarBound 3`: $K_4$ is topologically planar yet has
`strongOddChromaticNumber = 4`. -/
theorem not_strongOddPlanarBound_three : ¬ StrongOddPlanarBound 3 := by
  intro h
  have hle := h (⊤ : SimpleGraph (Fin 4)) isTopologicallyPlanar_completeGraph_fin4
  rw [strongOddChromaticNumber_top_fin_four] at hle
  omega

/-- Refutation of `StrongOddPlanarBound 4`: the $5$-cycle $C_5$ is topologically planar yet has
`strongOddChromaticNumber = 5`. -/
theorem not_strongOddPlanarBound_four : ¬ StrongOddPlanarBound 4 := by
  intro h
  have hle := h (cycleGraph 5) (isTopologicallyPlanar_cycleGraph 5)
  rw [strongOddChromaticNumber_cycleGraph_five] at hle
  omega

/-- The non-planar complete graph $K_5$ (`⊤ : SimpleGraph (Fin 5)`) has strong odd chromatic
number `5`. -/
theorem strongOddChromaticNumber_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).strongOddChromaticNumber = 5 := by
  rw [strongOddChromaticNumber_top, Fintype.card_fin]

/-- **Planarity-sharpness witness**: $K_5$ is not topologically planar and satisfies
`4 < strongOddChromaticNumber`. -/
theorem exists_not_isTopologicallyPlanar_strongOddChromaticNumber_gt_four :
    ∃ G : SimpleGraph (Fin 5), ¬ G.IsTopologicallyPlanar ∧ 4 < G.strongOddChromaticNumber :=
  ⟨⊤, not_isTopologicallyPlanar_completeGraph_fin5,
    by rw [strongOddChromaticNumber_top_fin_five]; decide⟩

private lemma isStrongOddColoring_completeBipartiteGraph_elim {A B : Type*} [Fintype A]
    [Fintype B] (hA : Odd (Fintype.card A)) (hB : Odd (Fintype.card B)) :
    (completeBipartiteGraph A B).IsStrongOddColoring
      (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) := by
  let G := completeBipartiteGraph A B
  let c : A ⊕ B → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  refine (G.isStrongOddColoring_iff c).mpr ⟨fun u v hadj ↦ ?_, fun v a hne ↦ ?_⟩
  · cases u <;> cases v <;> simp [G] at hadj <;> simp [c]
  · cases v with
    | inl _ =>
      have ha1 : a = 1 := by
        obtain ⟨w, hwN, hwa⟩ := hne
        cases w with
        | inl _ => simp [G] at hwN
        | inr _ => simpa [c] using hwa.symm
      have heq : G.neighborSet (.inl ‹_›) ∩ c ⁻¹' {a} = Sum.inr '' Set.univ := by
        ext w; cases w <;> simp [G, c, ha1]
      rwa [heq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    | inr _ =>
      have ha0 : a = 0 := by
        obtain ⟨w, hwN, hwa⟩ := hne
        cases w with
        | inl _ => simpa [c] using hwa.symm
        | inr _ => simp [G] at hwN
      have heq : G.neighborSet (.inr ‹_›) ∩ c ⁻¹' {a} = Sum.inl '' Set.univ := by
        ext w; cases w <;> simp [G, c, ha0]
      rwa [heq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card]

/-- The non-planar graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) satisfies
`¬ IsTopologicallyPlanar` yet has `strongOddChromaticNumber = 2`. -/
theorem strongOddChromaticNumber_completeBipartiteGraph_fin_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).strongOddChromaticNumber = 2 := by
  refine ⟨not_isTopologicallyPlanar_completeBipartiteGraph_fin3, le_antisymm ?_ ?_⟩
  · exact (strongOddChromaticNumber_le_iff_exists_coloring (completeBipartiteGraph (Fin 3) (Fin 3))
      2).mpr ⟨_, isStrongOddColoring_completeBipartiteGraph_elim
        (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; decide)⟩
  · have h2 : (completeBipartiteGraph (Fin 3) (Fin 3)).chromaticNumber.toNat = 2 := by
      rw [CompleteBipartiteGraph.chromaticNumber]; rfl
    exact h2 ▸
      toNat_chromaticNumber_le_strongOddChromaticNumber (completeBipartiteGraph (Fin 3) (Fin 3))

/-- **Claw-freeness sharpness witness**: the planar star $K_{1,3}$
(`completeBipartiteGraph Unit (Fin 3)`) has `strongOddChromaticNumber = 2`, realized by a strong
odd 2-coloring that is not a 2-distance coloring. -/
theorem strongOddChromaticNumber_completeBipartiteGraph_unit_fin_three :
    (completeBipartiteGraph Unit (Fin 3)).IsTopologicallyPlanar ∧
      (completeBipartiteGraph Unit (Fin 3)).strongOddChromaticNumber = 2 ∧
      ∃ c : Unit ⊕ Fin 3 → Fin 2,
        (completeBipartiteGraph Unit (Fin 3)).IsStrongOddColoring c ∧
          ¬ IsTwoDistanceColoring (completeBipartiteGraph Unit (Fin 3)) c := by
  let G := completeBipartiteGraph Unit (Fin 3)
  let c : Unit ⊕ Fin 3 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hc : G.IsStrongOddColoring c :=
    isStrongOddColoring_completeBipartiteGraph_elim
      (by rw [Fintype.card_unit]; exact odd_one) (by rw [Fintype.card_fin]; decide)
  have hnot2 : ¬ IsTwoDistanceColoring G c := fun h2 ↦
    h2 ((square_adj_iff G (.inr 0) (.inr 1)).mpr
      ⟨by decide, Or.inr ⟨.inl (), by simp [G], by simp [G]⟩⟩) (by simp [c])
  have hplan : G.IsTopologicallyPlanar := isTopologicallyPlanar_of_card_le_four G (by simp)
  have hso : G.strongOddChromaticNumber = 2 := by
    refine le_antisymm ((strongOddChromaticNumber_le_iff_exists_coloring G 2).mpr ⟨c, hc⟩) ?_
    have h2 : G.chromaticNumber.toNat = 2 := by
      rw [show G = completeBipartiteGraph Unit (Fin 3) from rfl,
        CompleteBipartiteGraph.chromaticNumber]
      rfl
    exact h2 ▸ toNat_chromaticNumber_le_strongOddChromaticNumber G
  exact ⟨hplan, hso, c, hc, hnot2⟩

/-- The star $K_{1,3}$ (`completeBipartiteGraph Unit (Fin 3)`) has `twoDistanceChromaticNumber = 4`,
strictly separating $\chi_{\mathrm{so}}(K_{1,3}) = 2$ from $\chi_2(K_{1,3}) = 4$. -/
theorem twoDistanceChromaticNumber_completeBipartiteGraph_unit_fin_three :
    twoDistanceChromaticNumber (completeBipartiteGraph Unit (Fin 3)) = 4 := by
  let G := completeBipartiteGraph Unit (Fin 3)
  have hsq : G.square = ⊤ := by
    ext u v
    cases u with
    | inl _ => cases v with
      | inl _ => simp
      | inr j => simp [G]
    | inr i => cases v with
      | inl _ => simp [G]
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp
        · simp [G, hij, square_adj_iff]
  rw [twoDistanceChromaticNumber_def, twoDistanceChromaticNumberENat_def, hsq, chromaticNumber_top]
  simp

end PlanarAndWitnesses

end PaperLib.SimpleGraph
