module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Network.Walk

import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Finite Acyclic Capacitated Networks, Cuts, Local Encoding Schemes, and Cut-Set Bounds

This module develops finite acyclic capacitated directed networks (`IsAcyclicCapacity`), ancestor
topological depth (`ancestorDepth`), directed edge cuts (`IsDirectedEdgeCut`, `edgeCutCapacity`,
`minEdgeCut`, `multicastMinCut`), vertex-partition cut duality, unit-wire bundle Menger path
packing (`UnitCapHom`, `le_minEdgeCut_iff_exists_unitCapPaths`), deterministic/nonlinear local
network coding schemes (`LocalEncodingScheme`, `evalEdgeMsg`, `receivedAt`, `DecodesAt`,
`IsMulticastScheme`), conditional Shannon entropy characterization of decodability, and the
information-theoretic cut-set upper bound.

## Main definitions

* `PaperLib.InformationTheory.IsAcyclicCapacity`, `PaperLib.InformationTheory.ancestorDepth`:
  acyclicity of non-negative integer edge capacities and strict ancestor topological ranking.
* `PaperLib.InformationTheory.IsDirectedEdgeCut`, `PaperLib.InformationTheory.edgeCutCapacity`,
  `PaperLib.InformationTheory.minEdgeCut`, `PaperLib.InformationTheory.multicastMinCut`:
  directed edge cuts and single-sink / multicast minimum-cut capacities.
* `PaperLib.InformationTheory.UnitCapHom`: unit-wire quiver expansion of an integer capacity
  assignment.
* `PaperLib.InformationTheory.LocalEncodingScheme`, `PaperLib.InformationTheory.evalEdgeMsg`,
  `PaperLib.InformationTheory.receivedAt`, `PaperLib.InformationTheory.DecodesAt`,
  `PaperLib.InformationTheory.IsMulticastScheme`: local encoding schemes, well-founded global edge
  evaluation, and single-receiver / multicast decodability.

## Main results

* `PaperLib.InformationTheory.isAcyclicCapacity_iff_exists_lt_map`,
  `PaperLib.InformationTheory.IsAcyclicCapacity.wellFounded`: topological ranking equivalence and
  well-foundedness of acyclic networks.
* `PaperLib.InformationTheory.minEdgeCut_eq_sInf_vertexCut`: vertex-partition cut duality.
* `PaperLib.InformationTheory.le_minEdgeCut_iff_exists_unitCapPaths`,
  `PaperLib.InformationTheory.exists_unitCapPaths_and_lastWires`: equivalence between minimum cut
  capacity and pairwise arrow-disjoint simple directed paths.
* `PaperLib.InformationTheory.decodesAt_iff_condEntropyRVReal_eq_zero`,
  `PaperLib.InformationTheory.le_edgeCutCapacity_of_decodesAt`,
  `PaperLib.InformationTheory.le_minEdgeCut_of_decodesAt`,
  `PaperLib.InformationTheory.le_multicastMinCut_of_isMulticastScheme`: conditional Shannon entropy
  criterion for decodability and information-theoretic cut-set upper bounds.

## References

* R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, *Network Information Flow* (2000),
  IEEE Transactions on Information Theory 46(4), 1204–1216, doi:10.1109/18.850663.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
* Y. Li, E. Soljanin, and P. Spasojević, *Effects of the Generation Size and Overlap on Throughput
  and Complexity in Randomized Linear Network Coding* (2011), IEEE Transactions on Information
  Theory 57(2), 1111–1123, doi:10.1109/tit.2010.2095111.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Relation InformationTheory

namespace PaperLib.InformationTheory

/-! ### Acyclic capacity assignments and ancestor topological ranking -/

section AcyclicCapacity

variable {V : Type*}

/-- A capacity assignment `c : V → V → ℕ` is *acyclic* if no vertex reaches itself via a nonempty
chain of positive-capacity directed edges. -/
def IsAcyclicCapacity (c : V → V → ℕ) : Prop :=
  ∀ v : V, ¬ TransGen (fun u w ↦ 0 < c u w) v v

/-- Definitional unfolding of `IsAcyclicCapacity`. -/
theorem isAcyclicCapacity_def (c : V → V → ℕ) :
    IsAcyclicCapacity c = ∀ v : V, ¬ TransGen (fun u w ↦ 0 < c u w) v v := by rfl

/-- Logical characterization of `IsAcyclicCapacity`. -/
@[grind =]
theorem isAcyclicCapacity_iff {c : V → V → ℕ} :
    IsAcyclicCapacity c ↔ ∀ v : V, ¬ TransGen (fun u w ↦ 0 < c u w) v v := Iff.rfl

/-- An acyclic capacity assignment vanishes on every self-loop `(v, v)`. -/
theorem IsAcyclicCapacity.diag_eq_zero {c : V → V → ℕ} (hc : IsAcyclicCapacity c) (v : V) :
    c v v = 0 := by
  by_contra hne
  exact hc v (.single (Nat.pos_of_ne_zero hne))

/-- Any strict numerical ranking on positive-capacity edges certifies `IsAcyclicCapacity`. -/
theorem isAcyclicCapacity_of_lt_map {c : V → V → ℕ} (f : V → ℕ)
    (hf : ∀ u v : V, 0 < c u v → f u < f v) : IsAcyclicCapacity c := by
  intro v hvv
  have hlt : ∀ {a b : V}, TransGen (fun u w ↦ 0 < c u w) a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h => exact hf _ _ h
    | tail _ h ih => exact ih.trans (hf _ _ h)
  exact Nat.lt_irrefl (f v) (hlt hvv)

/-- Number of strict positive-capacity ancestors of `v` in a finite vertex set `V`. -/
def ancestorDepth [Fintype V] (c : V → V → ℕ) (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun u : V ↦ TransGen (fun a b ↦ 0 < c a b) u v).card

/-- Definitional unfolding of `ancestorDepth`. -/
theorem ancestorDepth_def [Fintype V] (c : V → V → ℕ) (v : V) :
    ancestorDepth c v = by
      classical exact (Finset.univ.filter fun u : V ↦ TransGen (fun a b ↦ 0 < c a b) u v).card := by
  rfl

/-- Along any positive-capacity edge `0 < c u v` in an acyclic network, `ancestorDepth` strictly
increases by at least `1`. -/
theorem IsAcyclicCapacity.ancestorDepth_add_one_le [Fintype V] {c : V → V → ℕ}
    (hc : IsAcyclicCapacity c) {u v : V} (huv : 0 < c u v) :
    ancestorDepth c u + 1 ≤ ancestorDepth c v := by
  classical
  let Au := Finset.univ.filter fun w : V ↦ TransGen (fun a b ↦ 0 < c a b) w u
  let Av := Finset.univ.filter fun w : V ↦ TransGen (fun a b ↦ 0 < c a b) w v
  have hu_not : u ∉ Au := by
    simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc u
  have hsub : insert u Au ⊆ Av := by
    intro w hw
    simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact .single huv
    · simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      exact hw'.tail huv
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu_not] at hcard
  simpa [ancestorDepth_def, Au, Av, add_comm] using hcard

/-- In an acyclic finite network, every vertex has `ancestorDepth` strictly less than `|V|`. -/
theorem IsAcyclicCapacity.ancestorDepth_lt_card [Fintype V] {c : V → V → ℕ}
    (hc : IsAcyclicCapacity c) (v : V) :
    ancestorDepth c v < Fintype.card V := by
  classical
  let Av := Finset.univ.filter fun w : V ↦ TransGen (fun a b ↦ 0 < c a b) w v
  have hv_not : v ∉ Av := by
    simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc v
  have hssub : Av ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
      fun heq ↦ hv_not (heq ▸ Finset.mem_univ v)⟩
  simpa [ancestorDepth_def, Av] using Finset.card_lt_card hssub

/-- On a finite vertex set, `IsAcyclicCapacity c` holds if and only if `c` admits a strict
`ℕ`-valued topological ranking on positive-capacity edges. -/
theorem isAcyclicCapacity_iff_exists_lt_map [Finite V] {c : V → V → ℕ} :
    IsAcyclicCapacity c ↔ ∃ f : V → ℕ, ∀ u v : V, 0 < c u v → f u < f v := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨fun hc ↦ ⟨ancestorDepth c, fun _ _ huv ↦ hc.ancestorDepth_add_one_le huv⟩,
    fun ⟨f, hf⟩ ↦ isAcyclicCapacity_of_lt_map f hf⟩

/-- On any finite vertex type, an acyclic capacity relation `(fun u v ↦ 0 < c u v)` is
well-founded. -/
theorem IsAcyclicCapacity.wellFounded [Finite V] {c : V → V → ℕ}
    (hc : IsAcyclicCapacity c) : WellFounded (fun u v : V ↦ 0 < c u v) := by
  have : Fintype V := Fintype.ofFinite V
  exact Subrelation.wf (r := InvImage (· < ·) (ancestorDepth c))
    (fun {u v} huv ↦ hc.ancestorDepth_add_one_le huv) (InvImage.wf _ Nat.lt_wfRel.wf)

end AcyclicCapacity

/-! ### Directed edge cuts, vertex-cut duality, and unit-wire Menger path packing -/

section CutsAndMenger

variable {V : Type*}

/-- A finite set of directed pairs `E : Finset (V × V)` is a *directed edge cut* from `s` to `t`
under capacities `c` if no positive-capacity walk from `s` to `t` avoids `E`. -/
def IsDirectedEdgeCut (c : V → V → ℕ) (s t : V) (E : Finset (V × V)) : Prop :=
  ¬ ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s t

/-- Definitional unfolding of `IsDirectedEdgeCut`. -/
theorem isDirectedEdgeCut_def (c : V → V → ℕ) (s t : V) (E : Finset (V × V)) :
    IsDirectedEdgeCut c s t E = ¬ ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s t := by rfl

/-- Logical characterization of `IsDirectedEdgeCut`. -/
@[simp, grind =]
theorem isDirectedEdgeCut_iff {c : V → V → ℕ} {s t : V} {E : Finset (V × V)} :
    IsDirectedEdgeCut c s t E ↔ ¬ ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s t := Iff.rfl

/-- Total capacity `∑_{(u, v) ∈ E} c u v` of a finite edge set `E`. -/
def edgeCutCapacity (c : V → V → ℕ) (E : Finset (V × V)) : ℕ :=
  ∑ e ∈ E, c e.1 e.2

/-- Definitional unfolding of `edgeCutCapacity`. -/
theorem edgeCutCapacity_def (c : V → V → ℕ) (E : Finset (V × V)) :
    edgeCutCapacity c E = ∑ e ∈ E, c e.1 e.2 := by rfl

/-- The empty edge set has zero cut capacity. -/
@[simp, grind =]
theorem edgeCutCapacity_empty (c : V → V → ℕ) :
    edgeCutCapacity c (∅ : Finset (V × V)) = 0 := by
  simp [edgeCutCapacity_def]

/-- Minimum directed edge-cut capacity between `s` and `t`. -/
def minEdgeCut (c : V → V → ℕ) (s t : V) : ℕ :=
  sInf (edgeCutCapacity c '' {E : Finset (V × V) | IsDirectedEdgeCut c s t E})

/-- Definitional unfolding of `minEdgeCut`. -/
theorem minEdgeCut_def (c : V → V → ℕ) (s t : V) :
    minEdgeCut c s t =
      sInf (edgeCutCapacity c '' {E : Finset (V × V) | IsDirectedEdgeCut c s t E}) := by rfl

/-- Multicast minimum-cut capacity `min_{t ∈ T} minEdgeCut c s t` for a nonempty destination set
`T`. -/
def multicastMinCut (c : V → V → ℕ) (s : V) (T : Finset V)
    (hT : T.Nonempty) : ℕ :=
  T.inf' hT (minEdgeCut c s)

/-- Definitional unfolding of `multicastMinCut`. -/
theorem multicastMinCut_def (c : V → V → ℕ) (s : V) (T : Finset V)
    (hT : T.Nonempty) :
    multicastMinCut c s T hT = T.inf' hT (minEdgeCut c s) := by rfl

/-- For every destination `t ∈ T`, `multicastMinCut c s T hT ≤ minEdgeCut c s t`. -/
theorem multicastMinCut_le (c : V → V → ℕ) (s : V) {T : Finset V}
    (hT : T.Nonempty) {t : V} (ht : t ∈ T) :
    multicastMinCut c s T hT ≤ minEdgeCut c s t :=
  Finset.inf'_le (minEdgeCut c s) ht

/-- Whenever `s ≠ t`, the full pair set `Finset.univ` is a directed edge cut from `s` to `t`. -/
theorem isDirectedEdgeCut_univ [Fintype V] {c : V → V → ℕ} {s t : V} (hst : s ≠ t) :
    IsDirectedEdgeCut c s t Finset.univ := by
  intro hreach
  cases hreach with
  | refl => exact hst rfl
  | tail _ hstep => exact hstep.2 (Finset.mem_univ _)

/-- Every directed edge cut `E` from `s` to `t` upper-bounds `minEdgeCut c s t`. -/
theorem minEdgeCut_le_of_isDirectedEdgeCut {c : V → V → ℕ} {s t : V}
    {E : Finset (V × V)} (hE : IsDirectedEdgeCut c s t E) :
    minEdgeCut c s t ≤ edgeCutCapacity c E :=
  Nat.sInf_le ⟨E, hE, rfl⟩

/-- When `s ≠ t`, there exists a directed edge cut attaining `minEdgeCut c s t`. -/
theorem exists_isDirectedEdgeCut_eq_minEdgeCut [Finite V] (c : V → V → ℕ)
    {s t : V} (hst : s ≠ t) :
    ∃ E : Finset (V × V), IsDirectedEdgeCut c s t E ∧ edgeCutCapacity c E = minEdgeCut c s t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : ({E : Finset (V × V) | IsDirectedEdgeCut c s t E}).Nonempty :=
    ⟨Finset.univ, isDirectedEdgeCut_univ hst⟩
  rcases Nat.sInf_mem (hne.image (edgeCutCapacity c)) with ⟨E, hE, hcap⟩
  exact ⟨E, hE, hcap⟩

/-- For any vertex subset `S` with `s ∈ S` and `t ∉ S`, the cross-edge set `S ×ˢ Sᶜ` is a
directed edge cut from `s` to `t`. -/
theorem isDirectedEdgeCut_product_compl [Fintype V] [DecidableEq V] (c : V → V → ℕ) {s t : V}
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    IsDirectedEdgeCut c s t (S ×ˢ Sᶜ) := by
  intro hreach
  have hmem : ∀ {x : V},
      ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ S ×ˢ Sᶜ) s x → x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact hs
    | @tail u v _ hstep ih =>
      by_contra hv
      exact hstep.2 (Finset.mem_product.mpr ⟨ih, Finset.mem_compl.mpr hv⟩)
  exact ht (hmem hreach)

/-- The edge-cut capacity of `S ×ˢ Sᶜ` equals `∑ u ∈ S, ∑ v ∈ Sᶜ, c u v`. -/
@[simp]
theorem edgeCutCapacity_product_compl [Fintype V] [DecidableEq V] (c : V → V → ℕ) (S : Finset V) :
    edgeCutCapacity c (S ×ˢ Sᶜ) = ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := by
  rw [edgeCutCapacity_def, Finset.sum_product]

/-- Every directed edge cut `E` from `s` to `t` induces a residual reachable vertex cut `S`
(`s ∈ S`, `t ∉ S`) with cross-edge capacity at most `edgeCutCapacity c E`. -/
theorem exists_vertex_cut_le_edgeCutCapacity [Fintype V] [DecidableEq V] {c : V → V → ℕ}
    {s t : V} {E : Finset (V × V)} (hE : IsDirectedEdgeCut c s t E) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v ≤ edgeCutCapacity c E := by
  classical
  let S : Finset V :=
    Finset.univ.filter fun x : V ↦ ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s x
  have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
  have ht : t ∉ S := fun h ↦ hE (Finset.mem_filter.mp h).2
  refine ⟨S, hs, ht, ?_⟩
  rw [← edgeCutCapacity_product_compl, edgeCutCapacity_def, edgeCutCapacity_def]
  have hsub : (S ×ˢ Sᶜ).filter (fun e ↦ 0 < c e.1 e.2) ⊆ E := by
    intro ⟨u, v⟩ huv
    rcases Finset.mem_filter.mp huv with ⟨hprod, hpos⟩
    rcases Finset.mem_product.mp hprod with ⟨huS, hvSc⟩
    by_contra hnotE
    have hvS : v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, (Finset.mem_filter.mp huS).2.tail ⟨hpos, hnotE⟩⟩
    exact Finset.mem_compl.mp hvSc hvS
  calc
    ∑ e ∈ S ×ˢ Sᶜ, c e.1 e.2
        = ∑ e ∈ (S ×ˢ Sᶜ).filter (fun e ↦ 0 < c e.1 e.2), c e.1 e.2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with hp
          · rfl
          · omega
    _ ≤ ∑ e ∈ E, c e.1 e.2 := Finset.sum_le_sum_of_subset hsub

/-- Vertex-partition characterization of `minEdgeCut`: for `s ≠ t`, `minEdgeCut c s t` equals the
minimum of `∑ u ∈ S, ∑ v ∈ Sᶜ, c u v` over vertex subsets `S` with `s ∈ S` and `t ∉ S`. -/
theorem minEdgeCut_eq_sInf_vertexCut [Fintype V] [DecidableEq V] (c : V → V → ℕ) {s t : V}
    (hst : s ≠ t) :
    minEdgeCut c s t =
      sInf ((fun S : Finset V ↦ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v) '' {S : Finset V | s ∈ S ∧ t ∉ S}) := by
  refine le_antisymm ?_ ?_
  · have hne : ({S : Finset V | s ∈ S ∧ t ∉ S}).Nonempty :=
      ⟨{s}, Finset.mem_singleton_self s, fun h ↦ hst (Finset.mem_singleton.mp h).symm⟩
    rcases Nat.sInf_mem (hne.image (fun S : Finset V ↦ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v)) with
      ⟨S, ⟨hs, ht⟩, hval⟩
    rw [← hval]
    dsimp only
    rw [← edgeCutCapacity_product_compl]
    exact minEdgeCut_le_of_isDirectedEdgeCut (isDirectedEdgeCut_product_compl c hs ht)
  · obtain ⟨E, hE, hcap⟩ := exists_isDirectedEdgeCut_eq_minEdgeCut c hst
    obtain ⟨S, hs, ht, hle⟩ := exists_vertex_cut_le_edgeCutCapacity hE
    rw [← hcap]
    exact le_trans (Nat.sInf_le ⟨S, ⟨hs, ht⟩, rfl⟩) hle

/-- Unit-wire arrow family expanding each edge `(u, v)` into `c u v` parallel unit wires. -/
abbrev UnitCapHom (c : V → V → ℕ) (u v : V) : Type := Fin (c u v)

private lemma exists_crossing_arrow_of_walk [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    {S : Finset V} {x y : V} (p : TauCeti.ArrowWalk Q x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ p.arrows, a.1 ∈ S ∧ a.2.1 ∈ Sᶜ := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u w p₀ e ih =>
    by_cases hu : u ∈ S
    · refine ⟨⟨u, w, e⟩, ?_, hu, Finset.mem_compl.mpr hy⟩
      rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨a, ha, ha1, ha2⟩ := ih hu
      refine ⟨a, ?_, ha1, ha2⟩
      rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_left _ ha

/-- **Unit-wire Menger path-packing equivalence.** For distinct vertices `s ≠ t` in a finite
capacitated network `(V, c)`, `k ≤ minEdgeCut c s t` if and only if there exist `k` pairwise
arrow-disjoint simple directed paths from `s` to `t` in `UnitCapHom c`. -/
theorem le_minEdgeCut_iff_exists_unitCapPaths [Finite V] (c : V → V → ℕ)
    {s t : V} (hst : s ≠ t) (k : ℕ) :
    k ≤ minEdgeCut c s t ↔
      ∃ P : Fin k → TauCeti.ArrowWalk (UnitCapHom c) s t,
        (∀ m, (P m).IsPath) ∧ Pairwise fun m₁ m₂ ↦ (P m₁).arrows.Disjoint (P m₂).arrows := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hk
    let cap1 : TauCeti.Assignment (UnitCapHom c) ℤ := fun _ _ _ ↦ 1
    obtain ⟨f, S, hs, ht, hval⟩ :=
      TauCeti.Flow.exists_val_eq_arrowSum (cap := cap1) hst (fun _ _ _ ↦ zero_le_one)
    obtain ⟨kStar, PStar, hkStar, hPPath, -, hPDisj⟩ :=
      f.exists_paths_card_eq_val (fun _ _ e ↦ f.le_upper e)
    have hsum : TauCeti.arrowSum cap1 S Sᶜ = ((∑ u ∈ S, ∑ v ∈ Sᶜ, c u v : ℕ) : ℤ) := by
      simp [TauCeti.arrowSum_def, cap1]
    have hcut_ge : minEdgeCut c s t ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := by
      rw [← edgeCutCapacity_product_compl]
      exact minEdgeCut_le_of_isDirectedEdgeCut (isDirectedEdgeCut_product_compl c hs ht)
    have hkle : k ≤ kStar := by
      have heqZ : (kStar : ℤ) = ((∑ u ∈ S, ∑ v ∈ Sᶜ, c u v : ℕ) : ℤ) :=
        hkStar.trans (hval.trans hsum)
      have heqN : kStar = ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := Int.ofNat.inj heqZ
      omega
    refine ⟨fun m ↦ PStar (Fin.castLE hkle m), fun m ↦ hPPath _, fun m₁ m₂ hne ↦ ?_⟩
    exact hPDisj fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq))
  · rintro ⟨P, -, hPDisj⟩
    rw [minEdgeCut_eq_sInf_vertexCut c hst]
    have hne : ({S : Finset V | s ∈ S ∧ t ∉ S}).Nonempty :=
      ⟨{s}, Finset.mem_singleton_self s, fun h ↦ hst (Finset.mem_singleton.mp h).symm⟩
    rcases Nat.sInf_mem (hne.image (fun S : Finset V ↦ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v)) with
      ⟨S, ⟨hs, ht⟩, hval⟩
    rw [← hval]
    dsimp only
    choose a ha_mem haS haSc using fun m : Fin k ↦ exists_crossing_arrow_of_walk (P m) hs ht
    let crossSet : Finset (Σ x y : V, UnitCapHom c x y) :=
      Finset.univ.filter fun e ↦ e.1 ∈ S ∧ e.2.1 ∈ Sᶜ
    have hinj : Function.Injective a := by
      intro m₁ m₂ heq
      by_contra hne'
      exact List.disjoint_left.mp (hPDisj hne') (ha_mem m₁) (heq ▸ ha_mem m₂)
    have hmem_cross : ∀ m : Fin k, a m ∈ crossSet := fun m ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS m, haSc m⟩
    have hcard_le : k ≤ crossSet.card := by
      simpa using Finset.card_le_card_of_injOn (s := Finset.univ) a (fun m _ ↦ hmem_cross m)
        (fun _ _ _ _ h ↦ hinj h)
    have hcross_eq : crossSet.card = ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := by
      let equivCross :
          {e : Σ x y : V, Fin (c x y) // e.1 ∈ S ∧ e.2.1 ∈ Sᶜ} ≃
            Σ (u : ↥S) (v : ↥Sᶜ), Fin (c u.1 v.1) :=
        { toFun := fun ⟨⟨u, v, j⟩, hu, hv⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, j⟩
          invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩, j⟩ ↦ ⟨⟨u, v, j⟩, hu, hv⟩
          left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl }
      calc
        crossSet.card = Fintype.card {e : Σ x y : V, Fin (c x y) // e.1 ∈ S ∧ e.2.1 ∈ Sᶜ} := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter.trans (and_iff_right (mem_univ _)))
        _ = Fintype.card (Σ (u : ↥S) (v : ↥Sᶜ), Fin (c u.1 v.1)) := Fintype.card_congr equivCross
        _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := by
          simp only [Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach]
          calc
            ∑ u ∈ S.attach, ∑ v ∈ Sᶜ.attach, c u.1 v.1
                = ∑ u ∈ S.attach, ∑ v ∈ Sᶜ, c u.1 v :=
                  Finset.sum_congr rfl fun u _ ↦ Finset.sum_attach Sᶜ (fun v ↦ c u.1 v)
            _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v :=
                  Finset.sum_attach S (fun u ↦ ∑ v ∈ Sᶜ, c u v)
    exact hcard_le.trans_eq hcross_eq

/-- Every walk from `s` to `t` with `s ≠ t` decomposes at its final incoming arrow into `t`. -/
theorem exists_init_and_last_unitCapArrow {c : V → V → ℕ} {s t : V} (hst : s ≠ t)
    (p : TauCeti.ArrowWalk (UnitCapHom c) s t) :
    ∃ (w : V) (j : Fin (c w t)) (p₀ : TauCeti.ArrowWalk (UnitCapHom c) s w),
      p = p₀.cons j := by
  cases p with
  | nil => exact absurd rfl hst
  | @cons w _ p₀ j => exact ⟨w, j, p₀, rfl⟩

/-- When `k ≤ minEdgeCut c s t` (`s ≠ t`), there exist `k` pairwise arrow-disjoint simple `s`–`t`
paths in `UnitCapHom c` whose final incoming unit wires `(w_m, j_m)` into `t` are pairwise
distinct. -/
theorem exists_unitCapPaths_and_lastWires [Finite V] (c : V → V → ℕ)
    {s t : V} (hst : s ≠ t) {k : ℕ} (hk : k ≤ minEdgeCut c s t) :
    ∃ (P : Fin k → TauCeti.ArrowWalk (UnitCapHom c) s t)
      (lastWire : Fin k → Σ w : V, Fin (c w t)),
      (∀ m, (P m).IsPath) ∧
      (Pairwise fun m₁ m₂ ↦ (P m₁).arrows.Disjoint (P m₂).arrows) ∧
      (∀ m, (⟨(lastWire m).1, t, (lastWire m).2⟩ : Σ x y : V, UnitCapHom c x y) ∈ (P m).arrows) ∧
      Function.Injective lastWire := by
  obtain ⟨P, hPath, hDisj⟩ := (le_minEdgeCut_iff_exists_unitCapPaths c hst k).mp hk
  choose w j p₀ hp_eq using fun m : Fin k ↦ exists_init_and_last_unitCapArrow hst (P m)
  let lastWire : Fin k → Σ w : V, Fin (c w t) := fun m ↦ ⟨w m, j m⟩
  let toArrow : (Σ w : V, Fin (c w t)) → Σ x y : V, UnitCapHom c x y :=
    fun p ↦ ⟨p.1, t, p.2⟩
  have hmem : ∀ m : Fin k, toArrow (lastWire m) ∈ (P m).arrows := by
    intro m
    dsimp only [toArrow, lastWire]
    rw [hp_eq m, TauCeti.ArrowWalk.arrows_cons]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨P, lastWire, hPath, hDisj, hmem, fun m₁ m₂ heq ↦ ?_⟩
  by_contra hne
  have hm₂ : toArrow (lastWire m₁) ∈ (P m₂).arrows := by
    rw [heq]
    exact hmem m₂
  exact List.disjoint_left.mp (hDisj hne) (hmem m₁) hm₂

end CutsAndMenger

/-! ### Local encoding schemes, global evaluation, entropy criterion, and cut-set bound -/

section LocalEncodingSchemes

variable {V A : Type*}

/-- A *local encoding scheme* on `(V, c, s)` of message length `M` over alphabet `A`, specifying
source-edge encoders `srcOut` leaving `s` and intermediate node encoders `localOut` mapping
incoming edge bundles to outgoing edge bundles. -/
@[ext]
structure LocalEncodingScheme (c : V → V → ℕ) (s : V) (M : ℕ) (A : Type*) where
  /-- Source-edge encoding function on `(s, v)`. -/
  srcOut : ∀ v : V, (Fin M → A) → Fin (c s v) → A
  /-- Intermediate local encoding function on `(u, v)` from all incoming edge messages at `u`. -/
  localOut : ∀ u v : V, (∀ w : V, Fin (c w u) → A) → Fin (c u v) → A

/-- Over a nontrivial alphabet `A` with at least one positive-capacity edge `(u₀, v₀)`, the type of
local encoding schemes `LocalEncodingScheme c s M A` is nontrivial. -/
instance instNontrivialLocalEncodingScheme {c : V → V → ℕ} {s : V} {M : ℕ} [Nontrivial A]
    [Nonempty {p : V × V // 0 < c p.1 p.2}] :
    Nontrivial (LocalEncodingScheme c s M A) := by
  classical
  obtain ⟨⟨⟨u₀, v₀⟩, hpos⟩⟩ := ‹Nonempty {p : V × V // 0 < c p.1 p.2}›
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let Φ₀ : LocalEncodingScheme c s M A :=
    { srcOut := fun _ _ _ ↦ a₀
      localOut := fun _ _ _ _ ↦ a₀ }
  let Φ₁ : LocalEncodingScheme c s M A :=
    { srcOut := fun _ _ _ ↦ a₁
      localOut := fun _ _ _ _ ↦ a₁ }
  refine ⟨Φ₀, Φ₁, fun heq ↦ ?_⟩
  let j₀ : Fin (c u₀ v₀) := ⟨0, hpos⟩
  by_cases hu : u₀ = s
  · subst hu
    have h := congrFun (congrFun (congrFun (congrArg LocalEncodingScheme.srcOut heq) v₀)
      (fun _ ↦ a₀)) j₀
    exact hne h
  · have h := congrFun (congrFun (congrFun (congrArg LocalEncodingScheme.localOut heq) u₀) v₀)
      (fun _ _ ↦ a₀)
    exact hne (congrFun h j₀)

/-- Global message transmitted on edge `(u, v)` under acyclic capacity `hc`, local encoding scheme
`Φ`, and source vector `x : Fin M → A`. -/
def evalEdgeMsg [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (x : Fin M → A)
    (u v : V) : Fin (c u v) → A := by
  classical
  exact hc.wellFounded.fix (C := fun u' ↦ ∀ v' : V, Fin (c u' v') → A) (fun u' rec v' ↦
    if hu : u' = s then
      hu ▸ Φ.srcOut v' x
    else
      Φ.localOut u' v' (fun w ↦
        if hw : 0 < c w u' then rec w hw u' else fun j ↦ absurd j.isLt (by omega))) u v

/-- At the source vertex `s`, `evalEdgeMsg` equals `Φ.srcOut v x`. -/
@[simp, grind =]
theorem evalEdgeMsg_source [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (x : Fin M → A) (v : V) :
    evalEdgeMsg hc Φ x s v = Φ.srcOut v x := by
  classical
  unfold evalEdgeMsg
  rw [WellFounded.fix_eq]
  simp

/-- At any non-source vertex `u ≠ s`, `evalEdgeMsg` applies `Φ.localOut u v` to the incoming
global edge messages at `u`. -/
@[simp, grind =]
theorem evalEdgeMsg_of_ne_source [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (x : Fin M → A)
    {u : V} (hu : u ≠ s) (v : V) :
    evalEdgeMsg hc Φ x u v = Φ.localOut u v (fun w ↦ evalEdgeMsg hc Φ x w u) := by
  classical
  unfold evalEdgeMsg
  conv_lhs => rw [WellFounded.fix_eq]
  simp only [hu, ↓reduceDIte]
  congr 1
  funext w j
  by_cases hw : 0 < c w u
  · simp [hw]
  · exact absurd j.isLt (by omega)

/-- Bundle of messages received at vertex `t` across all incoming links `(w, t)`. -/
def receivedAt [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (t : V)
    (x : Fin M → A) : ∀ w : V, Fin (c w t) → A :=
  fun w ↦ evalEdgeMsg hc Φ x w t

/-- Definitional unfolding of `receivedAt`. -/
theorem receivedAt_def [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (t : V) (x : Fin M → A) :
    receivedAt hc Φ t x = fun w ↦ evalEdgeMsg hc Φ x w t := by rfl

/-- Pointwise evaluation of `receivedAt` on predecessor vertex `w`. -/
@[simp, grind =]
theorem receivedAt_apply [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (t : V)
    (x : Fin M → A) (w : V) :
    receivedAt hc Φ t x w = evalEdgeMsg hc Φ x w t := by rfl

/-- Scheme `Φ` *decodes at* destination `t` if the received message bundle uniquely determines the
source message `x : Fin M → A`. -/
def DecodesAt [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (t : V) : Prop :=
  Function.Injective (receivedAt hc Φ t)

/-- Definitional unfolding of `DecodesAt`. -/
theorem decodesAt_def [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (t : V) :
    DecodesAt hc Φ t = Function.Injective (receivedAt hc Φ t) := by rfl

/-- Logical characterization of `DecodesAt`. -/
@[simp, grind =]
theorem decodesAt_iff [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    {hc : IsAcyclicCapacity c} {Φ : LocalEncodingScheme c s M A} {t : V} :
    DecodesAt hc Φ t ↔ Function.Injective (receivedAt hc Φ t) := Iff.rfl

/-- Scheme `Φ` is a valid *multicast scheme* for destination set `T` if it decodes at every
`t ∈ T`. -/
def IsMulticastScheme [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (T : Finset V) : Prop :=
  ∀ t ∈ T, DecodesAt hc Φ t

/-- Definitional unfolding of `IsMulticastScheme`. -/
theorem isMulticastScheme_def [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) (Φ : LocalEncodingScheme c s M A) (T : Finset V) :
    IsMulticastScheme hc Φ T = ∀ t ∈ T, DecodesAt hc Φ t := by rfl

/-- Logical characterization of `IsMulticastScheme`. -/
@[grind =]
theorem isMulticastScheme_iff [Finite V] {c : V → V → ℕ} {s : V} {M : ℕ}
    {hc : IsAcyclicCapacity c} {Φ : LocalEncodingScheme c s M A} {T : Finset V} :
    IsMulticastScheme hc Φ T ↔ ∀ t ∈ T, DecodesAt hc Φ t := Iff.rfl

/-- `PMF` Shannon-entropy characterization of decodability: under the uniform distribution on
`Fin M → A`, `DecodesAt hc Φ t` holds if and only if the Shannon entropy of `receivedAt hc Φ t`
equals the full source entropy. -/
theorem decodesAt_iff_pmfShannonEntropyReal_eq [Fintype V] [DecidableEq V] [Fintype A]
    [Nonempty A] {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (Φ : LocalEncodingScheme c s M A) (t : V) :
    DecodesAt hc Φ t ↔
      pmfShannonEntropyReal ((PMF.uniformFintype (Fin M → A)).map (receivedAt hc Φ t)) =
        pmfShannonEntropyReal (PMF.uniformFintype (Fin M → A)) := by
  rw [decodesAt_iff, pmfShannonEntropyReal_map_eq_iff, PMF.support_uniformFintype, Set.injOn_univ]

/-- **Conditional Shannon entropy characterization of decodability**: under the uniform source
measure `μ = (PMF.uniformFintype (Fin M → A)).toMeasure`, `DecodesAt hc Φ t` holds if and only if
`condEntropyRVReal id (receivedAt hc Φ t) μ = 0`. -/
theorem decodesAt_iff_condEntropyRVReal_eq_zero [Fintype V] [DecidableEq V] [Fintype A]
    [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (Φ : LocalEncodingScheme c s M A) (t : V) :
    DecodesAt hc Φ t ↔
      condEntropyRVReal (id : (Fin M → A) → Fin M → A) (receivedAt hc Φ t)
        (PMF.uniformFintype (Fin M → A)).toMeasure = 0 := by
  classical
  let p := PMF.uniformFintype (Fin M → A)
  have hId : AEMeasurable (id : (Fin M → A) → Fin M → A) p.toMeasure :=
    measurable_id.aemeasurable
  have hRec : AEMeasurable (receivedAt hc Φ t) p.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hprod := shannonEntropyRVReal_prod_eq_right hId hRec
  have hinj_pair : Function.Injective (fun ω : Fin M → A ↦ (id ω, receivedAt hc Φ t ω)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hjoint :
      shannonEntropyRVReal (fun ω : Fin M → A ↦ (id ω, receivedAt hc Φ t ω)) p.toMeasure =
        pmfShannonEntropyReal p := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hinj_pair]
  have hrec_ent : shannonEntropyRVReal (receivedAt hc Φ t) p.toMeasure =
      pmfShannonEntropyReal (p.map (receivedAt hc Φ t)) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
      shannonEntropyReal_toMeasure]
  rw [hjoint, hrec_ent] at hprod
  rw [decodesAt_iff_pmfShannonEntropyReal_eq]
  change pmfShannonEntropyReal (p.map (receivedAt hc Φ t)) = pmfShannonEntropyReal p ↔
    condEntropyRVReal (id : (Fin M → A) → Fin M → A) (receivedAt hc Φ t) p.toMeasure = 0
  constructor
  · intro heq
    linarith
  · intro h0
    linarith

/-- **Information-theoretic cut-set upper bound (per cut)**: over a finite nontrivial alphabet `A`,
if `Φ` decodes at `t ≠ s`, then `M ≤ edgeCutCapacity c E` for every directed edge cut `E` from `s`
to `t`. -/
theorem le_edgeCutCapacity_of_decodesAt [Finite V] [Finite A] [Nontrivial A]
    {c : V → V → ℕ} {s t : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} (hdec : DecodesAt hc Φ t)
    {E : Finset (V × V)} (hE : IsDirectedEdgeCut c s t E) :
    M ≤ edgeCutCapacity c E := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A := Fintype.ofFinite A
  let S : Finset V :=
    Finset.univ.filter fun x : V ↦ ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s x
  have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
  have ht : t ∉ S := fun h ↦ hE (Finset.mem_filter.mp h).2
  let cutEval (x : Fin M → A) : ∀ e : ↥E, Fin (c e.1.1 e.1.2) → A :=
    fun e ↦ evalEdgeMsg hc Φ x e.1.1 e.1.2
  have hdet : ∀ x₁ x₂ : Fin M → A, cutEval x₁ = cutEval x₂ →
      ∀ v : V, v ∉ S → ∀ w : V, evalEdgeMsg hc Φ x₁ w v = evalEdgeMsg hc Φ x₂ w v := by
    intro x₁ x₂ hcut v
    refine hc.wellFounded.induction
      (C := fun v ↦ v ∉ S → ∀ w : V, evalEdgeMsg hc Φ x₁ w v = evalEdgeMsg hc Φ x₂ w v)
      v fun v ih hvS w ↦ ?_
    by_cases hw0 : 0 < c w v
    · by_cases hwE : (w, v) ∈ E
      · exact congrFun hcut ⟨(w, v), hwE⟩
      · have hwS : w ∉ S := fun hw_in ↦
          hvS (Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, (Finset.mem_filter.mp hw_in).2.tail ⟨hw0, hwE⟩⟩)
        have hws : w ≠ s := fun h ↦ hwS (h ▸ hs)
        rw [evalEdgeMsg_of_ne_source hc Φ x₁ hws v, evalEdgeMsg_of_ne_source hc Φ x₂ hws v]
        congr 1
        funext u
        exact ih w hw0 hwS u
    · funext j
      exact absurd j.isLt (by omega)
  have hinj : Function.Injective cutEval := by
    intro x₁ x₂ hcut
    apply hdec
    funext w
    exact hdet x₁ x₂ hcut t ht w
  have hcard := Fintype.card_le_of_injective cutEval hinj
  have hdom : Fintype.card (Fin M → A) = Fintype.card A ^ M := by simp
  have hcod : Fintype.card (∀ e : ↥E, Fin (c e.1.1 e.1.2) → A) =
      Fintype.card A ^ edgeCutCapacity c E := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      Finset.univ_eq_attach, edgeCutCapacity_def]
    rw [Finset.sum_attach E (fun e ↦ c e.1 e.2)]
  rw [hdom, hcod] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard

/-- **Information-theoretic min-cut upper bound**: over a finite nontrivial alphabet `A`, if `Φ`
decodes at `t ≠ s`, then `M ≤ minEdgeCut c s t`. -/
theorem le_minEdgeCut_of_decodesAt [Finite V] [Finite A] [Nontrivial A]
    {c : V → V → ℕ} {s t : V} {M : ℕ} (hst : s ≠ t) (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} (hdec : DecodesAt hc Φ t) :
    M ≤ minEdgeCut c s t := by
  obtain ⟨E, hE, hcap⟩ := exists_isDirectedEdgeCut_eq_minEdgeCut c hst
  rw [← hcap]
  exact le_edgeCutCapacity_of_decodesAt hc hdec hE

/-- **Multicast cut-set upper bound**: over a finite nontrivial alphabet `A`, if `Φ` is a multicast
scheme for a nonempty destination set `T` avoiding `s`, then `M ≤ multicastMinCut c s T hT`. -/
theorem le_multicastMinCut_of_isMulticastScheme [Finite V] [Finite A]
    [Nontrivial A] {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V} (hT : T.Nonempty)
    (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} (hM : IsMulticastScheme hc Φ T) :
    M ≤ multicastMinCut c s T hT := by
  rw [multicastMinCut_def, Finset.le_inf'_iff]
  intro t ht
  exact le_minEdgeCut_of_decodesAt (hsT t ht) hc (hM t ht)

end LocalEncodingSchemes

end PaperLib.InformationTheory
