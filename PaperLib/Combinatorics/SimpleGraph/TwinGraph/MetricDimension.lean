module

public import PaperLib.Combinatorics.SimpleGraph.TwinGraph.Quotient
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Metric Dimension under Twins, Twin Deletion, and Diameter Extremal Bounds

This module develops the interaction between `SimpleGraph.IsMetricGenerator` /
`SimpleGraph.metricDim`, twin classes, induced twin deletion, paths, complete graphs, and graph
diameter under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.Resolves`: Relative resolution predicate `Resolves G S T` that `S`
  distinguishes every pair of distinct vertices in `T` by `G.edist`.
* `PaperLib.SimpleGraph.IsMetricBasis`: Predicate that `S` is a finite resolving set of minimum
  cardinality `G.metricDim`.
* `PaperLib.SimpleGraph.maxOrderBound`: Exact maximum order bound `M(β, D)` for a connected graph
  of metric dimension `β` and diameter `D`.

## Main results

* `PaperLib.SimpleGraph.isMetricGenerator_compl_iff_resolves` and
  `PaperLib.SimpleGraph.metricDim_le_card_sub_of_resolves`: Complement-resolving criterion and the
  relative-resolution metric dimension upper bound.
* `PaperLib.SimpleGraph.IsTwin.mem_or_mem_of_isMetricGenerator`,
  `PaperLib.SimpleGraph.IsTwin.isMetricGenerator_diff_singleton_union`, and
  `PaperLib.SimpleGraph.card_sub_card_twinClass_le_ncard_of_isMetricGenerator`: Twin resolving-set
  pigeonhole, swap exchange, and global twin-class lower bound `|V| - |V*| ≤ |S|`.
* `PaperLib.SimpleGraph.metricDim_induce_compl_singleton_of_isTwinSet` and
  `PaperLib.SimpleGraph.Connected.metricDim_induce_compl_of_isTwinSet`: Exact twin-set vertex
  deletion formulas for metric dimension.
* `PaperLib.SimpleGraph.Connected.metricDim_add_diam_le_card`,
  `PaperLib.SimpleGraph.Connected.metricDim_eq_one_iff_iso_pathGraph`,
  `PaperLib.SimpleGraph.Connected.metricDim_eq_card_sub_one_iff_eq_top`, and
  `PaperLib.SimpleGraph.Connected.card_le_maxOrderBound`: Minimum order bound `β + D ≤ n`, exact
  characterizations of `β = 1` (paths) and `β = n - 1` (complete graphs), and the sharp
  diameter--metric-dimension order upper bound.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, London,
  2008, doi:10.1007/978-1-84628-970-5.
* A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, Society for Industrial and
  Applied Mathematics, 1999, doi:10.1137/1.9780898719796.
* G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann, *Resolvability in graphs and the
  metric dimension of a graph*, Discrete Appl. Math. (2000), doi:10.1016/s0166-218x(00)00198-0.
* J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood,
  *On the Metric Dimension of Cartesian Products of Graphs*, SIAM J. Discrete Math. (2007),
  doi:10.1137/050641867.
* O. R. Oellermann and J. Peters-Fransen, *The strong metric dimension of graphs and digraphs*,
  Discrete Appl. Math. (2007), doi:10.1016/j.dam.2006.06.009.
-/

public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section RelativeResolution

variable {V : Type*}

private lemma ncard_compl_add_ncard [Fintype V] (S : Set V) :
    (Sᶜ).ncard + S.ncard = Fintype.card V := by
  rw [add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

private lemma ncard_biUnion_finset_le [Finite V] {ι : Type*} (s : Finset ι) (f : ι → Set V) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  cases nonempty_fintype V
  have h1 : (⋃ i ∈ s, f i).ncard = (s.biUnion fun i ↦ (f i).toFinset).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x; simp
  rw [h1]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Set.ncard_eq_toFinset_card']

private lemma ncard_iUnion_fintype_le [Finite V] {ι : Type*} [Fintype ι] (f : ι → Set V) :
    (⋃ i : ι, f i).ncard ≤ ∑ i : ι, (f i).ncard := by
  have heq : (⋃ i : ι, f i) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by simp
  rw [heq]
  exact ncard_biUnion_finset_le Finset.univ f

/-- A vertex subset `S : Set V` *resolves* a target subset `T : Set V` in `G` if every pair of
distinct vertices in `T` is distinguished by `G.edist` to some vertex in `S`. -/
def Resolves (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → u ≠ v → ∃ x ∈ S, G.edist x u ≠ G.edist x v

/-- Definitional unfolding of `PaperLib.SimpleGraph.Resolves`. -/
theorem resolves_def (G : SimpleGraph V) (S T : Set V) :
    Resolves G S T ↔ ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → u ≠ v → ∃ x ∈ S, G.edist x u ≠ G.edist x v :=
  Iff.rfl

/-- On a connected graph, `PaperLib.SimpleGraph.Resolves` is equivalent to resolution by
`G.dist`. -/
theorem Connected.resolves_iff_dist {G : SimpleGraph V} (hconn : G.Connected) (S T : Set V) :
    Resolves G S T ↔ ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → u ≠ v → ∃ x ∈ S, G.dist x u ≠ G.dist x v := by
  rw [resolves_def]
  refine forall₃_congr fun u v _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn x u).coe_dist_eq_edist, ← (hconn x v).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- Resolving `Set.univ` is equivalent to `SimpleGraph.IsMetricGenerator`. -/
@[simp]
theorem resolves_univ_iff_isMetricGenerator (G : SimpleGraph V) (S : Set V) :
    Resolves G S Set.univ ↔ G.IsMetricGenerator S := by
  simp [resolves_def, isMetricGenerator_def]

/-- Left-hand monotonicity of `PaperLib.SimpleGraph.Resolves`. -/
theorem Resolves.mono_left {G : SimpleGraph V} {S S' T : Set V} (h : Resolves G S T)
    (hSS' : S ⊆ S') : Resolves G S' T :=
  fun _ _ hu hv huv ↦ let ⟨x, hx, hd⟩ := h hu hv huv; ⟨x, hSS' hx, hd⟩

/-- Right-hand antimonotonicity of `PaperLib.SimpleGraph.Resolves`. -/
theorem Resolves.mono_right {G : SimpleGraph V} {S T' T : Set V} (h : Resolves G S T)
    (hT'T : T' ⊆ T) : Resolves G S T' :=
  fun _ _ hu hv huv ↦ h (hT'T hu) (hT'T hv) huv

/-- **Complement-resolving criterion**: `Sᶜ` resolves `G` if and only if `Sᶜ` resolves `S`. -/
theorem isMetricGenerator_compl_iff_resolves (G : SimpleGraph V) (S : Set V) :
    G.IsMetricGenerator (Sᶜ) ↔ Resolves G (Sᶜ) S := by
  refine ⟨fun h u v _ _ huv ↦ h huv, fun h u v huv ↦ ?_⟩
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · exact h hu hv huv
    · refine ⟨v, hv, ?_⟩
      rw [edist_self]
      exact fun h0 ↦ huv (G.edist_eq_zero_iff.mp h0).symm
  · refine ⟨u, hu, ?_⟩
    rw [edist_self]
    exact fun h0 ↦ huv (G.edist_eq_zero_iff.mp h0.symm)

/-- If a subset `W ⊆ Sᶜ` resolves `S` in a finite graph `G`, then
`G.metricDim ≤ Fintype.card V - S.ncard`. -/
theorem metricDim_le_card_sub_of_resolves [Fintype V] {G : SimpleGraph V} {W S : Set V}
    (hWS : W ⊆ Sᶜ) (hres : Resolves G W S) :
    G.metricDim ≤ Fintype.card V - S.ncard := by
  classical
  have hgen : G.IsMetricGenerator (Sᶜ) :=
    (isMetricGenerator_compl_iff_resolves G S).mpr (Resolves.mono_left hres hWS)
  let F : Finset V := (Sᶜ).toFinset
  have hF_gen : G.IsMetricGenerator (F : Set V) := by simpa [F] using hgen
  have hle := metricDim_le_of_isMetricGenerator hF_gen
  have h1 : F.card = (Sᶜ).ncard := (Set.ncard_eq_toFinset_card' (Sᶜ)).symm
  have h2 := ncard_compl_add_ncard S
  omega

/-- A subset `S : Set V` is a *metric basis* of `G` if it is a finite resolving set of minimum
cardinality `G.metricDim`. -/
def IsMetricBasis (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ G.IsMetricGenerator S ∧ S.ncard = G.metricDim

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMetricBasis`. -/
theorem isMetricBasis_def (G : SimpleGraph V) (S : Set V) :
    IsMetricBasis G S ↔ S.Finite ∧ G.IsMetricGenerator S ∧ S.ncard = G.metricDim := Iff.rfl

/-- Every finite graph admits at least one metric basis. -/
theorem exists_isMetricBasis [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMetricBasis G S := by
  obtain ⟨F, hcard, hgen⟩ := G.exists_finset_card_eq_metricDim
  exact ⟨(F : Set V), F.finite_toSet, hgen, by rw [Set.ncard_coe_finset, hcard]⟩

end RelativeResolution

section TwinMetricReduction

variable {V : Type*}

/-- **Twin resolving-set pigeonhole**: if `u, v` are twins in `G` and `S` resolves `G`, then
`u ∈ S ∨ v ∈ S`. -/
theorem IsTwin.mem_or_mem_of_isMetricGenerator {G : SimpleGraph V} {u v : V} (htw : IsTwin G u v)
    {S : Set V} (hS : G.IsMetricGenerator S) : u ∈ S ∨ v ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxS, hne_ed⟩ := hS htw.ne
  have hxu : x ≠ u := fun e ↦ hnot.1 (e ▸ hxS)
  have hxv : x ≠ v := fun e ↦ hnot.2 (e ▸ hxS)
  exact hne_ed (htw.edist_eq_right hxu hxv)

/-- **Twin resolving-set exchange**: if `u, v` are twins in `G`, `S` resolves `G`, `u ∈ S`, and
`v ∉ S`, then `(S \ {u}) ∪ {v}` also resolves `G`. -/
theorem IsTwin.isMetricGenerator_diff_singleton_union {G : SimpleGraph V} {u v : V}
    (htw : IsTwin G u v) {S : Set V} (hS : G.IsMetricGenerator S) (hu : u ∈ S) (hv : v ∉ S) :
    G.IsMetricGenerator ((S \ {u}) ∪ {v}) := by
  classical
  have himg : (htw.swapIso : V → V) '' S = (S \ {u}) ∪ {v} := by
    ext x
    simp only [Set.mem_image, IsTwin.swapIso_apply, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      rcases eq_or_ne y u with rfl | hyu
      · simp
      · have hyv : y ≠ v := fun e ↦ hv (e ▸ hyS)
        rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact Or.inl ⟨hyS, hyu⟩
    · rintro (⟨hxS, hxu⟩ | rfl)
      · have hxv : x ≠ v := fun e ↦ hv (e ▸ hxS)
        exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
      · exact ⟨u, hu, Equiv.swap_apply_left u x⟩
  rw [← himg]
  exact htw.swapIso.isMetricGenerator_iff.mpr hS

/-- A resolving set of `G` omits at most one vertex from each twin class `c : TwinClass G`. -/
theorem TwinClass.ncard_diff_le_one_of_isMetricGenerator [Finite V] {G : SimpleGraph V}
    (c : TwinClass G) {S : Set V} (hS : G.IsMetricGenerator S) :
    (TwinClass.carrier c \ S).ncard ≤ 1 := by
  by_contra hgt
  have hlt : 1 < (TwinClass.carrier c \ S).ncard := by omega
  obtain ⟨u, ⟨hu_c, hu_nS⟩, v, ⟨hv_c, hv_nS⟩, huv⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp hlt
  have htw : IsTwin G u v :=
    (isTwinSet_def G (TwinClass.carrier c)).mp (TwinClass.isTwinSet_carrier c) hu_c hv_c huv
  rcases htw.mem_or_mem_of_isMetricGenerator hS with huS | hvS
  · exact hu_nS huS
  · exact hv_nS hvS

/-- **Global twin-class resolving lower bound**: every resolving set `S` of a finite graph `G`
satisfies `Fintype.card V - Nat.card (TwinClass G) ≤ S.ncard`. -/
theorem card_sub_card_twinClass_le_ncard_of_isMetricGenerator [Fintype V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMetricGenerator S) :
    Fintype.card V - Nat.card (TwinClass G) ≤ S.ncard := by
  classical
  cases nonempty_fintype (TwinClass G)
  have hcompl_sub : Sᶜ ⊆ ⋃ c : TwinClass G, TwinClass.carrier c \ S := fun x hx ↦
    Set.mem_iUnion.mpr ⟨toTwinClass G x, self_mem_toTwinClass_carrier G x, hx⟩
  have hcompl_le : (Sᶜ).ncard ≤ Fintype.card (TwinClass G) := by
    calc (Sᶜ).ncard
        ≤ (⋃ c : TwinClass G, TwinClass.carrier c \ S).ncard := Set.ncard_le_ncard hcompl_sub
      _ ≤ ∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard := ncard_iUnion_fintype_le _
      _ ≤ ∑ _c : TwinClass G, 1 :=
          Finset.sum_le_sum fun c _ ↦ TwinClass.ncard_diff_le_one_of_isMetricGenerator c hS
      _ = Fintype.card (TwinClass G) := by simp
  have hpart := ncard_compl_add_ncard S
  rw [Nat.card_eq_fintype_card]
  omega

/-- If a resolving set `S` has `S.ncard ≤ Fintype.card V - Nat.card (TwinClass G)`, then `S` omits
exactly one representative from every twin class `c : TwinClass G`. -/
theorem forall_exists_unique_not_mem_of_ncard_le [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S) (hle : S.ncard ≤ Fintype.card V - Nat.card (TwinClass G)) :
    ∀ c : TwinClass G, ∃! v : V, v ∈ TwinClass.carrier c \ S := by
  classical
  cases nonempty_fintype (TwinClass G)
  have htc_le : Fintype.card (TwinClass G) ≤ Fintype.card V :=
    Fintype.card_le_of_surjective _ (toTwinClass_surjective G)
  have hpart := ncard_compl_add_ncard S
  have hcompl_eq_union : (Sᶜ : Set V) = ⋃ c : TwinClass G, TwinClass.carrier c \ S := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, TwinClass.mem_carrier_iff]
    exact ⟨fun hx ↦ ⟨toTwinClass G x, rfl, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  have hcard_ge : Fintype.card (TwinClass G) ≤ (Sᶜ).ncard := by
    rw [Nat.card_eq_fintype_card] at hle; omega
  have hsum_ge :
      Fintype.card (TwinClass G) ≤ ∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard := by
    calc Fintype.card (TwinClass G)
        ≤ (Sᶜ).ncard := hcard_ge
      _ = (⋃ c : TwinClass G, TwinClass.carrier c \ S).ncard := by rw [hcompl_eq_union]
      _ ≤ ∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard := ncard_iUnion_fintype_le _
  have hall_eq1 : ∀ c : TwinClass G, (TwinClass.carrier c \ S).ncard = 1 := by
    by_contra hnot; push Not at hnot
    obtain ⟨c₀, hc₀⟩ := hnot
    have hc₀_le := TwinClass.ncard_diff_le_one_of_isMetricGenerator c₀ hS
    have hlt : ∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard < ∑ _c : TwinClass G, 1 :=
      Finset.sum_lt_sum (fun c _ ↦ TwinClass.ncard_diff_le_one_of_isMetricGenerator c hS)
        ⟨c₀, Finset.mem_univ c₀, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
    omega
  intro c
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (hall_eq1 c)
  exact ⟨v, hv ▸ Set.mem_singleton v, fun y hy ↦ Set.mem_singleton_iff.mp (hv ▸ hy)⟩

/-- If a resolving set `S` has `S.ncard ≤ (Fintype.card V - Nat.card (TwinClass G)) + 1`, then at
most one twin class `c` is contained entirely in `S`. -/
theorem ncard_twinClass_subset_le_one_of_ncard_le [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S)
    (hle : S.ncard ≤ (Fintype.card V - Nat.card (TwinClass G)) + 1) :
    {c : TwinClass G | TwinClass.carrier c ⊆ S}.ncard ≤ 1 := by
  classical
  cases nonempty_fintype (TwinClass G)
  have htc_le : Fintype.card (TwinClass G) ≤ Fintype.card V :=
    Fintype.card_le_of_surjective _ (toTwinClass_surjective G)
  by_contra hgt
  have hlt2 : 1 < {c : TwinClass G | TwinClass.carrier c ⊆ S}.ncard := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hlt2
  have hd1 : (TwinClass.carrier c₁ \ S).ncard = 0 := by
    have he : TwinClass.carrier c₁ \ S = ∅ :=
      Set.ext fun x ↦ ⟨fun hx ↦ hx.2 (hc₁ hx.1), False.elim⟩
    rw [he, Set.ncard_empty]
  have hd2 : (TwinClass.carrier c₂ \ S).ncard = 0 := by
    have he : TwinClass.carrier c₂ \ S = ∅ :=
      Set.ext fun x ↦ ⟨fun hx ↦ hx.2 (hc₂ hx.1), False.elim⟩
    rw [he, Set.ncard_empty]
  have hcompl_le : (Sᶜ).ncard ≤ ∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard := by
    have heq : (Sᶜ : Set V) = ⋃ c : TwinClass G, TwinClass.carrier c \ S := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, TwinClass.mem_carrier_iff]
      exact ⟨fun hx ↦ ⟨toTwinClass G x, rfl, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [heq]; exact ncard_iUnion_fintype_le _
  have hsum_le :
      (∑ c : TwinClass G, (TwinClass.carrier c \ S).ncard) + 2 ≤ Fintype.card (TwinClass G) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : TwinClass G ↦ (TwinClass.carrier c \ S).ncard) (Finset.mem_univ c₁)
    have hc2_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ _⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase c₁)
      (fun c : TwinClass G ↦ (TwinClass.carrier c \ S).ncard) hc2_mem
    have hrem : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (TwinClass.carrier c \ S).ncard ≤
        ((Finset.univ.erase c₁).erase c₂).card := by
      calc ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (TwinClass.carrier c \ S).ncard
          ≤ ∑ _c ∈ (Finset.univ.erase c₁).erase c₂, 1 :=
            Finset.sum_le_sum fun c _ ↦ TwinClass.ncard_diff_le_one_of_isMetricGenerator c hS
        _ = ((Finset.univ.erase c₁).erase c₂).card := by simp
    have hcard_er :
        ((Finset.univ.erase c₁).erase c₂).card + 2 = Fintype.card (TwinClass G) := by
      rw [Finset.card_erase_of_mem hc2_mem, Finset.card_erase_of_mem (Finset.mem_univ c₁),
        Finset.card_univ]
      have h2 : 2 ≤ Fintype.card (TwinClass G) :=
        Fintype.one_lt_card_iff.mpr ⟨c₁, c₂, hc12⟩
      omega
    omega
  have hpart := ncard_compl_add_ncard S
  rw [Nat.card_eq_fintype_card] at hle
  omega

/-! ### Twin deletion formula (`DeleteTwin` and `quitarTwins`) -/

private lemma exists_retract_twin_walk [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (htw : IsTwin G u v) {a b : V} (p : G.Walk a b) :
    let r : V → ({u}ᶜ : Set V) := fun z ↦ if hz : z = u then ⟨v, htw.ne.symm⟩ else ⟨z, hz⟩
    ∃ q : (G.induce ({u}ᶜ)).Walk (r a) (r b), q.length ≤ p.length := by
  intro r
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | @cons x y z hadj_xy p' ih =>
    obtain ⟨q', hq'⟩ := ih
    by_cases hreq : r x = r y
    · exact ⟨q'.copy hreq.symm rfl, by simp [hq', Nat.le_succ_of_le]⟩
    · have hadj_ind : (G.induce ({u}ᶜ)).Adj (r x) (r y) := by
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exfalso; apply hreq; simp [r, hxu, hyu]
        · simp only [r, dite_eq_left hxu, dite_eq_right hyu] at hreq ⊢
          rw [hxu] at hadj_xy
          have hyv : y ≠ v := fun e ↦ hreq (Subtype.ext e.symm)
          exact (htw.adj_iff_of_ne hyu hyv).mp hadj_xy
        · simp only [r, dite_eq_right hxu, dite_eq_left hyu] at hreq ⊢
          rw [hyu] at hadj_xy
          have hxv : x ≠ v := fun e ↦ hreq (Subtype.ext e)
          exact (htw.adj_iff_of_ne_left hxu hxv).mp hadj_xy
        · simp only [r, dite_eq_right hxu, dite_eq_right hyu]
          exact hadj_xy
      exact ⟨Walk.cons hadj_ind q', Nat.succ_le_succ hq'⟩

/-- Deleting one vertex `u` of a twin pair `(u, v)` is an isometric induced subgraph on
`{u}ᶜ`. -/
theorem edist_induce_compl_singleton_of_isTwin {G : SimpleGraph V} {u v : V}
    (htw : IsTwin G u v) (x y : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ)).edist x y = G.edist x.1 y.1 := by
  classical
  refine le_antisymm ?_ ((Embedding.induce ({u}ᶜ : Set V)).toHom.edist_le x y)
  by_cases hr : G.Reachable x.1 y.1
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨q, hq⟩ := exists_retract_twin_walk htw p
    let r : V → ({u}ᶜ : Set V) := fun z ↦ if hz : z = u then ⟨v, htw.ne.symm⟩ else ⟨z, hz⟩
    have hrx : r x.1 = x := by
      apply Subtype.ext; dsimp only [r]; split_ifs with h
      · exact absurd h x.2
      · rfl
    have hry : r y.1 = y := by
      apply Subtype.ext; dsimp only [r]; split_ifs with h
      · exact absurd h y.2
      · rfl
    have hq_ed : (G.induce ({u}ᶜ)).edist x y ≤ q.length := by
      simpa using edist_le (q.copy hrx hry)
    exact hq_ed.trans ((Nat.cast_le.mpr hq).trans_eq hp)
  · rw [edist_eq_top_of_not_reachable hr]; exact le_top

/-- Deleting one vertex `u` of a twin pair `(u, v)` from a connected graph leaves a connected
induced subgraph. -/
theorem Connected.induce_compl_singleton_of_isTwin {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (htw : IsTwin G u v) : (G.induce ({u}ᶜ)).Connected := by
  refine ((G.induce ({u}ᶜ)).connected_iff_exists_forall_reachable).mpr ⟨⟨v, htw.ne.symm⟩, ?_⟩
  intro y
  rw [← edist_ne_top_iff_reachable, edist_induce_compl_singleton_of_isTwin htw]
  exact edist_ne_top_iff_reachable.mpr (hconn v y.1)

private lemma metricDim_le_induce_compl_add_one [Finite V] {G : SimpleGraph V} {u v : V}
    (htw : IsTwin G u v) :
    G.metricDim ≤ (G.induce ({u}ᶜ)).metricDim + 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨F', hcard', hgen'⟩ := (G.induce ({u}ᶜ)).exists_finset_card_eq_metricDim
  let F : Finset V := insert u (F'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hu_nmem : u ∉ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro z _; exact z.2
  have hF_card : F.card = (G.induce ({u}ᶜ)).metricDim + 1 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_map, hcard']
  have hF_gen : G.IsMetricGenerator (F : Set V) := by
    intro x y hxy
    rcases eq_or_ne u x with rfl | hux
    · refine ⟨u, by simp [F], ?_⟩
      rw [edist_self]
      exact (edist_pos_of_ne hxy).ne
    · rcases eq_or_ne u y with rfl | huy
      · refine ⟨u, by simp [F], ?_⟩
        rw [edist_self]
        exact (edist_pos_of_ne hxy.symm).ne'
      · have hxy' : (⟨x, hux.symm⟩ : ({u}ᶜ : Set V)) ≠ ⟨y, huy.symm⟩ :=
          fun e ↦ hxy (congrArg Subtype.val e)
        obtain ⟨s, hsF', hne_ed⟩ := hgen' hxy'
        refine ⟨s.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨s, hsF', rfl⟩), ?_⟩
        rwa [edist_induce_compl_singleton_of_isTwin htw,
          edist_induce_compl_singleton_of_isTwin htw] at hne_ed
  exact hF_card ▸ metricDim_le_of_isMetricGenerator hF_gen

private lemma exists_metricBasis_with_two_twins [Finite V] {G : SimpleGraph V} {u v w : V}
    (huv : IsTwin G u v) (huw : IsTwin G u w) (hvw : IsTwin G v w) :
    ∃ W : Set V, G.IsMetricGenerator W ∧ W.ncard = G.metricDim ∧ u ∈ W ∧ v ∈ W := by
  obtain ⟨W₀, _, hW₀_gen, hW₀_card⟩ := exists_isMetricBasis G
  by_cases huW : u ∈ W₀
  · by_cases hvW : v ∈ W₀
    · exact ⟨W₀, hW₀_gen, hW₀_card, huW, hvW⟩
    · have hwW : w ∈ W₀ := (hvw.mem_or_mem_of_isMetricGenerator hW₀_gen).resolve_left hvW
      let W₁ : Set V := (W₀ \ {w}) ∪ {v}
      have hgen₁ := hvw.symm.isMetricGenerator_diff_singleton_union hW₀_gen hwW hvW
      have hdisj₁ : Disjoint (W₀ \ {w}) ({v} : Set V) :=
        Set.disjoint_singleton_right.mpr fun h ↦ hvW h.1
      have hcard₁ : W₁.ncard = W₀.ncard := by
        dsimp only [W₁]
        rw [Set.ncard_union_eq hdisj₁, Set.ncard_singleton, Set.ncard_sdiff_singleton_of_mem hwW]
        have : 1 ≤ W₀.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwW⟩
        omega
      exact ⟨W₁, hgen₁, hcard₁.trans hW₀_card, Or.inl ⟨huW, huw.ne⟩, Or.inr rfl⟩
  · have hvW : v ∈ W₀ := (huv.mem_or_mem_of_isMetricGenerator hW₀_gen).resolve_left huW
    have hwW : w ∈ W₀ := (huw.mem_or_mem_of_isMetricGenerator hW₀_gen).resolve_left huW
    let W₁ : Set V := (W₀ \ {w}) ∪ {u}
    have hgen₁ := huw.symm.isMetricGenerator_diff_singleton_union hW₀_gen hwW huW
    have hdisj₁ : Disjoint (W₀ \ {w}) ({u} : Set V) :=
      Set.disjoint_singleton_right.mpr fun h ↦ huW h.1
    have hcard₁ : W₁.ncard = W₀.ncard := by
      dsimp only [W₁]
      rw [Set.ncard_union_eq hdisj₁, Set.ncard_singleton, Set.ncard_sdiff_singleton_of_mem hwW]
      have : 1 ≤ W₀.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwW⟩
      omega
    exact ⟨W₁, hgen₁, hcard₁.trans hW₀_card, Or.inr rfl, Or.inl ⟨hvW, hvw.ne⟩⟩

private lemma induce_compl_metricDim_add_one_le [Finite V] {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinSet G T) (h3 : 3 ≤ T.ncard) {u : V} (hu : u ∈ T) :
    (G.induce ({u}ᶜ)).metricDim + 1 ≤ G.metricDim := by
  classical
  cases nonempty_fintype V
  have hdiff_ge2 : 1 < (T \ {u}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hu]; omega
  obtain ⟨v, ⟨hvT, hvu_mem⟩, w, ⟨hwT, hwu_mem⟩, hvw⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp hdiff_ge2
  have hvu : v ≠ u := Set.notMem_singleton_iff.mp hvu_mem
  have hwu : w ≠ u := Set.notMem_singleton_iff.mp hwu_mem
  have hT' := (isTwinSet_def G T).mp hT
  have huv : IsTwin G u v := hT' hu hvT hvu.symm
  have huw : IsTwin G u w := hT' hu hwT hwu.symm
  have htw_vw : IsTwin G v w := hT' hvT hwT hvw
  obtain ⟨W, hW_gen, hW_card, huW, hvW⟩ := exists_metricBasis_with_two_twins huv huw htw_vw
  let F' : Finset ({u}ᶜ : Set V) := {z : ({u}ᶜ : Set V) | z.1 ∈ W \ {u}}.toFinset
  have hv_mem' : (⟨v, hvu⟩ : ({u}ᶜ : Set V)) ∈ (F' : Set ({u}ᶜ : Set V)) := by
    simp [F', hvW, hvu]
  have hF'_gen : (G.induce ({u}ᶜ)).IsMetricGenerator (F' : Set ({u}ᶜ : Set V)) := by
    intro x y hxy
    have hxy_val : x.1 ≠ y.1 := fun e ↦ hxy (Subtype.ext e)
    obtain ⟨s, hsW, hne_ed⟩ := hW_gen hxy_val
    rcases eq_or_ne s u with rfl | hsu
    · by_cases hxv : x.1 = v
      · refine ⟨⟨v, hvu⟩, hv_mem', ?_⟩
        rw [edist_induce_compl_singleton_of_isTwin huv, edist_induce_compl_singleton_of_isTwin huv,
          hxv, edist_self]
        exact (edist_pos_of_ne (hxv ▸ hxy_val)).ne
      · by_cases hyv : y.1 = v
        · refine ⟨⟨v, hvu⟩, hv_mem', ?_⟩
          rw [edist_induce_compl_singleton_of_isTwin huv,
            edist_induce_compl_singleton_of_isTwin huv, hyv, edist_self]
          exact (edist_pos_of_ne (hyv ▸ hxy_val.symm)).ne'
        · refine ⟨⟨v, hvu⟩, hv_mem', ?_⟩
          rw [edist_induce_compl_singleton_of_isTwin huv,
            edist_induce_compl_singleton_of_isTwin huv,
            ← huv.edist_eq x.2 hxv, ← huv.edist_eq y.2 hyv]
          exact hne_ed
    · refine ⟨⟨s, hsu⟩, by simp [F', hsW, hsu], ?_⟩
      rwa [edist_induce_compl_singleton_of_isTwin huv, edist_induce_compl_singleton_of_isTwin huv]
  have hle_dim := metricDim_le_of_isMetricGenerator hF'_gen
  have hF'_card : F'.card + 1 = G.metricDim := by
    have himg : (Subtype.val '' (F' : Set ({u}ᶜ : Set V))) = W \ {u} := by
      ext z
      simp only [Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, F',
        Set.coe_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun hz ↦ ⟨z, hz.2, hz, rfl⟩⟩
    have hnc : F'.card = (W \ {u}).ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    rw [hnc, Set.ncard_sdiff_singleton_of_mem huW]
    have hpos : 1 ≤ W.ncard := (Set.ncard_pos (Set.toFinite W)).mpr ⟨u, huW⟩
    omega
  omega

/-- **Single-vertex twin deletion formula**: if `T` is a twin-set of a finite graph `G` with
`3 ≤ T.ncard`, then `G.metricDim = (G.induce ({u}ᶜ)).metricDim + 1` for every `u ∈ T`. -/
theorem metricDim_induce_compl_singleton_of_isTwinSet [Finite V] {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinSet G T) (h3 : 3 ≤ T.ncard) {u : V} (hu : u ∈ T) :
    G.metricDim = (G.induce ({u}ᶜ)).metricDim + 1 := by
  have hdiff : 0 < (T \ {u}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hu]; omega
  obtain ⟨v, hvT, hvu_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff
  have hvu : v ≠ u := Set.notMem_singleton_iff.mp hvu_mem
  exact le_antisymm
    (metricDim_le_induce_compl_add_one ((isTwinSet_def G T).mp hT hu hvT hvu.symm))
    (induce_compl_metricDim_add_one_le hT h3 hu)

/-- **Subset twin deletion formula**: if `T` is a twin-set of a finite connected graph `G` with
`3 ≤ T.ncard` and `S ⊆ T` satisfies `S.ncard + 2 ≤ T.ncard`, then `G.induce (Sᶜ)` is connected and
`G.metricDim = (G.induce (Sᶜ)).metricDim + S.ncard`. -/
theorem Connected.metricDim_induce_compl_of_isTwinSet [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {T S : Set V} (hT : IsTwinSet G T) (h3 : 3 ≤ T.ncard)
    (hST : S ⊆ T) (hS_le : S.ncard + 2 ≤ T.ncard) :
    (G.induce (Sᶜ)).Connected ∧ G.metricDim = (G.induce (Sᶜ)).metricDim + S.ncard := by
  generalize hk : S.ncard = k
  induction k generalizing V G T S with
  | zero =>
    have hS_emp : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hk
    subst hS_emp
    let U₀ : Set V := (∅ : Set V)ᶜ
    let e : U₀ ≃ V :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by simp [U₀]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let iso : G.induce U₀ ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    refine ⟨(iso.symm.connected_iff).mp hconn, ?_⟩
    rw [add_zero, iso.metricDim_eq]
  | succ m ih =>
    have hS_pos : 0 < S.ncard := by omega
    obtain ⟨u, huS⟩ := (Set.ncard_pos (Set.toFinite S)).mp hS_pos
    have huT : u ∈ T := hST huS
    let S₀ : Set V := S \ {u}
    have hS_eq : S = insert u S₀ := by
      ext x; by_cases hx : x = u <;> simp [S₀, hx, huS]
    have hS₀_nc : S₀.ncard = m := by
      have := Set.ncard_sdiff_singleton_of_mem huS
      dsimp only [S₀]; omega
    have hdiff_pos : 0 < (T \ {u}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem huT]; omega
    obtain ⟨v, hvT, hvu_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
    have hvu : v ≠ u := Set.notMem_singleton_iff.mp hvu_mem
    have htw_uv : IsTwin G u v := (isTwinSet_def G T).mp hT huT hvT hvu.symm
    have hconn1 : (G.induce ({u}ᶜ)).Connected :=
      Connected.induce_compl_singleton_of_isTwin hconn htw_uv
    have hdim1 : G.metricDim = (G.induce ({u}ᶜ)).metricDim + 1 :=
      metricDim_induce_compl_singleton_of_isTwinSet hT h3 huT
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hS₀_emp : S₀ = ∅ := (Set.ncard_eq_zero (s := S₀)).mp hS₀_nc
      have hS_sing : S = {u} := by ext x; simp [hS_eq, hS₀_emp]
      subst hS_sing
      exact ⟨hconn1, hdim1⟩
    · let T' : Set ({u}ᶜ : Set V) := {z | z.1 ∈ T \ {u}}
      let S' : Set ({u}ᶜ : Set V) := {z | z.1 ∈ S₀}
      have hT'_tw : IsTwinSet (G.induce ({u}ᶜ)) T' := by
        rw [isTwinSet_def]
        intro a ha b hb hab
        exact IsTwin.induce ((isTwinSet_def G T).mp hT ha.1 hb.1 fun e ↦ hab (Subtype.ext e))
      have hT'_nc : T'.ncard = T.ncard - 1 := by
        have himg : Subtype.val '' T' = T \ {u} := by ext z; simp [T']
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
          Set.ncard_sdiff_singleton_of_mem huT]
      have hS'_nc : S'.ncard = m := by
        have himg : Subtype.val '' S' = S₀ := by
          ext z
          simp only [Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, S',
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, _, hz, rfl⟩ ↦ hz, fun hz ↦ ⟨z, hz.2, hz, rfl⟩⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hS₀_nc]
      have h3' : 3 ≤ T'.ncard := by omega
      have hS'T' : S' ⊆ T' := fun z hz ↦ ⟨hST hz.1, z.2⟩
      have hS'_le : S'.ncard + 2 ≤ T'.ncard := by omega
      obtain ⟨hconn2, hdim2⟩ := ih hconn1 hT'_tw h3' hS'T' hS'_le hS'_nc
      let eSub : (S'ᶜ : Set ({u}ᶜ : Set V)) ≃ (Sᶜ : Set V) :=
        { toFun := fun z ↦ ⟨z.1.1, fun hm ↦ by
            rcases eq_or_ne z.1.1 u with heq | hne
            · exact z.1.2 heq
            · exact z.2 ⟨hm, hne⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, fun e ↦ y.2 (e ▸ huS)⟩, fun hs ↦ y.2 hs.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let isoSub : (G.induce ({u}ᶜ)).induce (S'ᶜ) ≃g G.induce (Sᶜ) :=
        { toEquiv := eSub, map_rel_iff' := Iff.rfl }
      refine ⟨(isoSub.connected_iff).mp hconn2, ?_⟩
      rw [hdim1, hdim2, isoSub.metricDim_eq]
      omega

end TwinMetricReduction

section ExtremalCharacterizationsAndBounds

variable {V : Type*}

/-- Along any shortest-distance pair `(v₀, w)` in a connected graph, every intermediate integer
distance `i ≤ G.dist v₀ w` is attained by some vertex `y`. -/
theorem Connected.exists_dist_eq_of_le_dist {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ w : V) : ∀ {i : ℕ}, i ≤ G.dist v₀ w → ∃ y : V, G.dist v₀ y = i := by
  generalize hd : G.dist v₀ w = d
  induction d generalizing w with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨v₀, dist_self⟩
  | succ m ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨w, hd⟩
    · obtain ⟨p, hp⟩ := (hconn w v₀).exists_walk_length_eq_dist
      rw [dist_comm, hd] at hp
      cases p with
      | nil => cases hp
      | @cons _ w' _ hadj p' =>
        have hw'_le : G.dist v₀ w' ≤ m := by
          rw [dist_comm]
          exact (G.dist_le p').trans_eq (Nat.succ.inj hp)
        have hw'_ge : m ≤ G.dist v₀ w' := by
          have htri := hconn.dist_triangle (u := v₀) (v := w') (w := w)
          have hadj1 : G.dist w' w = 1 := dist_eq_one_iff_adj.mpr hadj.symm
          omega
        exact ih w' (le_antisymm hw'_le hw'_ge) (Nat.lt_succ_iff.mp hlt)

/-- In a finite connected graph, `G.dist u v + 1 ≤ Fintype.card V` for all `u, v : V`. -/
theorem Connected.dist_add_one_le_card [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : G.dist u v + 1 ≤ Fintype.card V := by
  let d := G.dist u v
  have hex : ∀ i : Fin (d + 1), ∃ y : V, G.dist u y = i.1 :=
    fun i ↦ Connected.exists_dist_eq_of_le_dist hconn u v (Nat.lt_succ_iff.mp i.2)
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext ((hf i).symm.trans ((congrArg (G.dist u) hij).trans (hf j)))
  simpa using Fintype.card_le_of_injective f hinj

/-- **Minimum order bound (`β + D ≤ n`)**: for every finite connected graph `G`,
`G.metricDim + G.diam ≤ Fintype.card V`. -/
theorem Connected.metricDim_add_diam_le_card [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.metricDim + G.diam ≤ Fintype.card V := by
  obtain ⟨v₀, w, hvw⟩ := Connected.exists_dist_eq_diam hconn
  let D := G.diam
  have hD_lt : D < Fintype.card V := by
    have := Connected.dist_add_one_le_card hconn v₀ w
    omega
  have hex : ∀ i : Fin D, ∃ y : V, G.dist v₀ y = i.1 + 1 := fun i ↦
    Connected.exists_dist_eq_of_le_dist hconn v₀ w (by omega)
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij ↦ by
    have heq := (hf i).symm.trans ((congrArg (G.dist v₀) hij).trans (hf j))
    exact Fin.ext (by omega)
  let S : Set V := Set.range f
  have hS_nc : S.ncard = D := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]
  have hv₀_not_S : ({v₀} : Set V) ⊆ Sᶜ := by
    rintro x rfl ⟨i, hi⟩
    have h0 := hf i
    rw [hi, dist_self] at h0
    omega
  have hres : Resolves G {v₀} S := by
    rw [Connected.resolves_iff_dist hconn]
    rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩ hab
    refine ⟨v₀, rfl, ?_⟩
    rw [hf i, hf j]
    intro heq
    exact hab (congrArg f (Fin.ext (by omega)))
  have hdim_le := metricDim_le_card_sub_of_resolves hv₀_not_S hres
  rw [hS_nc] at hdim_le
  omega

/-- For `2 ≤ n`, the path graph `pathGraph n` has metric dimension `1`. -/
theorem metricDim_pathGraph {n : ℕ} (hn : 2 ≤ n) : (pathGraph n).metricDim = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hge : 1 ≤ (pathGraph n).metricDim := one_le_metricDim_of_nontrivial (pathGraph n)
  have hconn : (pathGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    exact connected_pathGraph_add_one m
  let F : Finset (Fin n) := {⟨0, by omega⟩}
  have hgen : (pathGraph n).IsMetricGenerator (F : Set (Fin n)) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    refine ⟨⟨0, by omega⟩, by simp [F], ?_⟩
    rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
    simp only [Nat.dist_zero_left]
    exact Fin.val_ne_of_ne hxy
  have hle : (pathGraph n).metricDim ≤ 1 := by
    simpa [F] using metricDim_le_of_isMetricGenerator hgen
  exact le_antisymm hle hge

private lemma iso_pathGraph_of_singleton_generator [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x₀ : V} (hgen : G.IsMetricGenerator ({x₀} : Set V)) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have hinj_d : Function.Injective (G.dist x₀) := by
    intro u v huv
    by_contra hne
    obtain ⟨z, hz, hne_d⟩ := (hconn.isMetricGenerator_iff_dist _).mp hgen hne
    rw [Set.mem_singleton_iff.mp hz] at hne_d
    exact hne_d huv
  let D := (G.eccent x₀).toNat
  obtain ⟨w, hw⟩ := hconn.exists_dist_eq_toNat_eccent x₀
  let toFin : V → Fin (D + 1) := fun v ↦
    ⟨G.dist x₀ v, Nat.lt_succ_of_le (hconn.dist_le_toNat_eccent x₀ v)⟩
  have hinj_f : Function.Injective toFin := fun u v h ↦ hinj_d (congrArg Fin.val h)
  have hsurj_f : Function.Surjective toFin := fun i ↦ by
    obtain ⟨y, hy⟩ := Connected.exists_dist_eq_of_le_dist hconn x₀ w
      (by omega : i.1 ≤ G.dist x₀ w)
    exact ⟨y, Fin.ext hy⟩
  let e₀ : V ≃ Fin (D + 1) := Equiv.ofBijective toFin ⟨hinj_f, hsurj_f⟩
  have hcard : Fintype.card V = D + 1 := by
    simpa using Fintype.card_congr e₀
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (finCongr hcard.symm)
  have he_val : ∀ v : V, (e v).1 = G.dist x₀ v := fun _ ↦ rfl
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  have hsucc_adj : ∀ k : ℕ, (hk : k + 1 < Fintype.card V) →
      G.Adj (e.symm ⟨k, by omega⟩) (e.symm ⟨k + 1, hk⟩) := by
    intro k hk
    generalize hy_def : e.symm ⟨k + 1, hk⟩ = y
    have hy_d : G.dist x₀ y = k + 1 := by
      rw [← hy_def, ← he_val]; simp
    obtain ⟨p, hp_len⟩ := (hconn y x₀).exists_walk_length_eq_dist
    rw [dist_comm, hy_d] at hp_len
    cases p with
    | nil => cases hp_len
    | @cons _ y' _ hadj_yy' p' =>
      have hy'_le : G.dist x₀ y' ≤ k := by
        rw [dist_comm]
        exact (G.dist_le p').trans_eq (Nat.succ.inj hp_len)
      have hy'_ge : k ≤ G.dist x₀ y' := by
        have htri := hconn.dist_triangle (u := x₀) (v := y') (w := y)
        have hadj1 : G.dist y' y = 1 := dist_eq_one_iff_adj.mpr hadj_yy'.symm
        omega
      have hy'_eq : y' = e.symm ⟨k, by omega⟩ := by
        apply e.injective; apply Fin.ext
        rw [he_val, le_antisymm hy'_le hy'_ge]; simp
      rw [← hy'_eq]
      exact hadj_yy'.symm
  rw [pathGraph_adj]
  refine ⟨fun hp ↦ ?_, fun hadj ↦ ?_⟩
  · rcases hp with h1 | h2
    · have hk : (e u).1 + 1 < Fintype.card V := by rw [h1]; exact (e v).2
      have hu_eq : e.symm ⟨(e u).1, (e u).2⟩ = u := e.symm_apply_apply u
      have hv_eq : e.symm ⟨(e u).1 + 1, hk⟩ = v := by
        rw [← e.symm_apply_apply v]; congr 1; exact Fin.ext h1
      simpa [hu_eq, hv_eq] using hsucc_adj (e u).1 hk
    · have hk : (e v).1 + 1 < Fintype.card V := by rw [h2]; exact (e u).2
      have hv_eq : e.symm ⟨(e v).1, (e v).2⟩ = v := e.symm_apply_apply v
      have hu_eq : e.symm ⟨(e v).1 + 1, hk⟩ = u := by
        rw [← e.symm_apply_apply u]; congr 1; exact Fin.ext h2
      have hadj' : G.Adj v u := by simpa [hv_eq, hu_eq] using hsucc_adj (e v).1 hk
      exact hadj'.symm
  · rw [he_val, he_val]
    have hne : G.dist x₀ u ≠ G.dist x₀ v := fun hd ↦ hadj.ne (hinj_d hd)
    have h1 := hconn.dist_triangle (u := x₀) (v := u) (w := v)
    have h2 := hconn.dist_triangle (u := x₀) (v := v) (w := u)
    have hadj_uv : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
    have hadj_vu : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega

/-- **Path characterization of metric dimension `1`**: a finite connected graph `G` has
`G.metricDim = 1` if and only if `2 ≤ Fintype.card V` and `G` is isomorphic to
`pathGraph (Fintype.card V)`. -/
theorem Connected.metricDim_eq_one_iff_iso_pathGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.metricDim = 1 ↔ 2 ≤ Fintype.card V ∧ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hn, ⟨f⟩⟩ ↦ ?_⟩
  · obtain ⟨S, _, hS_gen, hS_nc⟩ := exists_isMetricBasis G
    rw [h1] at hS_nc
    obtain ⟨x₀, rfl⟩ := Set.ncard_eq_one.mp hS_nc
    have h2 : 2 ≤ Fintype.card V := by
      by_contra hlt
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hemp : G.IsMetricGenerator (∅ : Set V) := fun x y hxy ↦
        False.elim (hxy (Subsingleton.elim x y))
      have h0 : G.metricDim ≤ 0 :=
        metricDim_le_of_isMetricGenerator (S := ∅) (by simpa using hemp)
      omega
    exact ⟨h2, iso_pathGraph_of_singleton_generator hconn hS_gen⟩
  · rw [f.metricDim_eq, metricDim_pathGraph hn]

/-- Exact metric dimension of the complete graph `⊤ : SimpleGraph V` on any finite type `V`. -/
theorem metricDim_top [Fintype V] : (⊤ : SimpleGraph V).metricDim = Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hemp | hne
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := metricDim_le_card (⊤ : SimpleGraph V)
    omega
  · have : Nonempty V := hne
    obtain ⟨v₀⟩ := hne
    let F : Finset V := Finset.univ.erase v₀
    have hF_gen : (⊤ : SimpleGraph V).IsMetricGenerator (F : Set V) := by
      intro x y hxy
      rcases eq_or_ne v₀ x with rfl | hvx
      · have hyF : y ∈ F := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
        refine ⟨y, hyF, ?_⟩
        rw [edist_self, edist_top_of_ne hxy.symm]
        decide
      · have hxF : x ∈ F := Finset.mem_erase.mpr ⟨hvx.symm, Finset.mem_univ x⟩
        refine ⟨x, hxF, ?_⟩
        rw [edist_self, edist_top_of_ne hxy]
        decide
    have hle : (⊤ : SimpleGraph V).metricDim ≤ Fintype.card V - 1 := by
      have h := metricDim_le_of_isMetricGenerator hF_gen
      have hc : F.card = Fintype.card V - 1 := by
        dsimp only [F]
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      exact hc ▸ h
    obtain ⟨S, _, hS_gen, hS_nc⟩ := exists_isMetricBasis (⊤ : SimpleGraph V)
    have hsub : Subsingleton (TwinClass (⊤ : SimpleGraph V)) := ⟨by
      intro c₁ c₂
      obtain ⟨a, rfl⟩ := toTwinClass_surjective (⊤ : SimpleGraph V) c₁
      obtain ⟨b, rfl⟩ := toTwinClass_surjective (⊤ : SimpleGraph V) c₂
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · exact toTwinClass_eq_iff.mpr (Or.inr ((isTwin_def _ _ _).mpr (Or.inl (isAdjTwin_iff.mpr
          ⟨by simp [hab], fun z hza hzb ↦ by simp [hza.symm, hzb.symm]⟩))))⟩
    have : Nonempty (TwinClass (⊤ : SimpleGraph V)) := ⟨toTwinClass (⊤ : SimpleGraph V) v₀⟩
    have hcard_tc : Nat.card (TwinClass (⊤ : SimpleGraph V)) = 1 := Nat.card_unique
    have hge := card_sub_card_twinClass_le_ncard_of_isMetricGenerator hS_gen
    rw [hcard_tc, hS_nc] at hge
    exact le_antisymm hle hge

/-- **Complete-graph characterization of `metricDim = n - 1`**: for every finite connected
graph `G`, `G.metricDim = Fintype.card V - 1` if and only if `G = ⊤`. -/
theorem Connected.metricDim_eq_card_sub_one_iff_eq_top [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.metricDim = Fintype.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun hdim ↦ ?_, fun htop ↦ htop ▸ metricDim_top⟩
  by_contra hne_top
  have hex_nonadj : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w := by
    by_contra hall; push Not at hall
    apply hne_top
    ext u w
    exact ⟨fun h ↦ h.ne, fun h ↦ hall u w h⟩
  obtain ⟨u₀, w₀, hne₀, hnadj₀⟩ := hex_nonadj
  have hd_ge2 : 2 ≤ G.dist u₀ w₀ := hconn.one_lt_dist_of_ne_of_not_adj hne₀ hnadj₀
  obtain ⟨w, hw⟩ := Connected.exists_dist_eq_of_le_dist hconn u₀ w₀ hd_ge2
  obtain ⟨p, hp⟩ := (hconn u₀ w).exists_walk_length_eq_dist
  rw [hw] at hp
  cases p with
  | nil => cases hp
  | @cons _ v _ hadj_uv p' =>
    cases p' with
    | nil => cases hp
    | @cons _ w' _ hadj_vw p'' =>
      have hp''0 : p''.length = 0 := by simpa using hp
      have hvw_eq : w' = w := Walk.eq_of_length_eq_zero hp''0
      subst w'
      have hvw_ne : v ≠ w := hadj_vw.ne
      have huv_ne : u₀ ≠ v := hadj_uv.ne
      have huw_ne : u₀ ≠ w := fun e ↦ by rw [e, dist_self] at hw; omega
      let S : Set V := {v, w}
      have hS_nc : S.ncard = 2 := Set.ncard_pair hvw_ne
      have hu_sub : ({u₀} : Set V) ⊆ Sᶜ := by
        intro x hx hm
        rw [Set.mem_singleton_iff.mp hx] at hm
        rcases hm with rfl | rfl
        · exact huv_ne rfl
        · exact huw_ne rfl
      have hres : Resolves G {u₀} S := by
        rw [Connected.resolves_iff_dist hconn]
        intro a b ha hb hab
        refine ⟨u₀, rfl, ?_⟩
        have had1 : G.dist u₀ v = 1 := dist_eq_one_iff_adj.mpr hadj_uv
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rw [had1, hw]; decide
        · rw [hw, had1]; decide
        · exact absurd rfl hab
      have hle2 := metricDim_le_card_sub_of_resolves hu_sub hres
      rw [hS_nc] at hle2
      have hcard3 : 3 ≤ Fintype.card V := by
        have := Connected.dist_add_one_le_card hconn u₀ w
        omega
      omega

/-! ### Maximum-order upper bound for given metric dimension and diameter -/

/-- Exact maximum order formula
`((2 * D) / 3 + 1) ^ β + β * ∑ i ∈ Finset.Icc 1 ((D + 2) / 3), (2 * i - 1) ^ (β - 1)` for a
connected graph of metric dimension `β` and diameter `D`. -/
def maxOrderBound (β D : ℕ) : ℕ :=
  ((2 * D) / 3 + 1) ^ β + β * ∑ i ∈ Finset.Icc 1 ((D + 2) / 3), (2 * i - 1) ^ (β - 1)

/-- Explicit formula for `PaperLib.SimpleGraph.maxOrderBound`. -/
theorem maxOrderBound_def (β D : ℕ) :
    maxOrderBound β D =
      ((2 * D) / 3 + 1) ^ β +
        β * ∑ i ∈ Finset.Icc 1 ((D + 2) / 3), (2 * i - 1) ^ (β - 1) := by rfl

private lemma ncard_sphere_le_of_isMetricGenerator [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {F : Finset V} (hgen : G.IsMetricGenerator (F : Set V))
    {v : V} (hv : v ∈ F) (i : ℕ) :
    {x : V | G.dist v x = i}.ncard ≤ (2 * i + 1) ^ (F.card - 1) := by
  classical
  cases nonempty_fintype V
  let F' : Finset V := F.erase v
  have hcard_F' : F'.card = F.card - 1 := Finset.card_erase_of_mem hv
  let S_i : Set V := {x : V | G.dist v x = i}
  let φ : S_i → (F' → Fin (2 * i + 1)) := fun x u ↦
    ⟨G.dist u.1 x.1 + i - G.dist u.1 v, by
      have htri := hconn.dist_triangle (u := u.1) (v := v) (w := x.1)
      have hvx : G.dist v x.1 = i := x.2
      omega⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    obtain ⟨w, hwF, hne_d⟩ := (hconn.isMetricGenerator_iff_dist _).mp hgen hne
    rcases eq_or_ne w v with rfl | hwv
    · exact hne_d (x.2.trans y.2.symm)
    · have hwF' : w ∈ F' := Finset.mem_erase.mpr ⟨hwv, hwF⟩
      have heq_c := congrArg (fun f : F' → Fin (2 * i + 1) ↦ (f ⟨w, hwF'⟩).1) hxy
      dsimp only [φ] at heq_c
      have hx_ge : G.dist w v ≤ G.dist w x.1 + i := by
        have htri := hconn.dist_triangle (u := w) (v := x.1) (w := v)
        have hxv : G.dist x.1 v = i := by rw [dist_comm]; exact x.2
        omega
      have hy_ge : G.dist w v ≤ G.dist w y.1 + i := by
        have htri := hconn.dist_triangle (u := w) (v := y.1) (w := v)
        have hyv : G.dist y.1 v = i := by rw [dist_comm]; exact y.2
        omega
      exact hne_d (by omega)
  have hle : Nat.card S_i ≤ Nat.card (F' → Fin (2 * i + 1)) := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hcard_F'] at hle
  exact hle

/-- **Parameterized metric-ball upper bound**: for any finite connected graph `G` with
`1 ≤ G.metricDim` and any integer `k ≤ G.diam`,
`Fintype.card V ≤ (G.diam - k) ^ G.metricDim + G.metricDim * ∑ i ∈ Finset.range (k + 1),
(2 * i + 1) ^ (G.metricDim - 1)`. -/
theorem Connected.card_le_param_metricDim_diam [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hβ : 1 ≤ G.metricDim) {k : ℕ} (hk : k ≤ G.diam) :
    Fintype.card V ≤ (G.diam - k) ^ G.metricDim +
      G.metricDim * ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (G.metricDim - 1) := by
  classical
  obtain ⟨F, hF_card, hF_gen⟩ := G.exists_finset_card_eq_metricDim
  let Near : Set V := ⋃ v ∈ F, ⋃ i ∈ Finset.range (k + 1), {x : V | G.dist v x = i}
  let Far : Set V := {x : V | ∀ v ∈ F, k < G.dist v x}
  have hcov : (Set.univ : Set V) ⊆ Far ∪ Near := fun x _ ↦ by
    by_cases hfar : ∀ v ∈ F, k < G.dist v x
    · exact Or.inl hfar
    · push Not at hfar
      obtain ⟨v, hvF, hle_k⟩ := hfar
      exact Or.inr (Set.mem_biUnion hvF (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) rfl))
  have hNear_le : Near.ncard ≤
      G.metricDim * ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (G.metricDim - 1) := by
    calc Near.ncard
        ≤ ∑ v ∈ F, (⋃ i ∈ Finset.range (k + 1), {x : V | G.dist v x = i}).ncard :=
          ncard_biUnion_finset_le F _
      _ ≤ ∑ v ∈ F, ∑ i ∈ Finset.range (k + 1), {x : V | G.dist v x = i}.ncard :=
          Finset.sum_le_sum fun v _ ↦ ncard_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ F, ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (F.card - 1) :=
          Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun i _ ↦
            ncard_sphere_le_of_isMetricGenerator hconn hF_gen hv i
      _ = G.metricDim * ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (G.metricDim - 1) := by
          simp [hF_card]
  have hFar_le : Far.ncard ≤ (G.diam - k) ^ G.metricDim := by
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hemp : Far = ∅ := by
        ext x
        simp only [Far, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨v, hvF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        exact ⟨v, hvF, not_lt.mpr (Connected.dist_le_diam hconn v x)⟩
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · let ψ : Far → (F → Fin (G.diam - k)) := fun x v ↦
        ⟨G.dist v.1 x.1 - (k + 1), by
          have hgt := x.2 v.1 v.2
          have hle := Connected.dist_le_diam hconn v.1 x.1
          omega⟩
      have hinj : Function.Injective ψ := by
        intro x y hxy
        apply Subtype.ext
        by_contra hne
        obtain ⟨v, hvF, hne_d⟩ := (hconn.isMetricGenerator_iff_dist _).mp hF_gen hne
        have heq_c := congrArg (fun f : F → Fin (G.diam - k) ↦ (f ⟨v, hvF⟩).1) hxy
        dsimp only [ψ] at heq_c
        have hx_gt := x.2 v hvF
        have hy_gt := y.2 v hvF
        exact hne_d (by omega)
      have hle := Nat.card_le_card_of_injective ψ hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, hF_card] at hle
      exact hle
  calc Fintype.card V
      = (Set.univ : Set V).ncard := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ (Far ∪ Near).ncard := Set.ncard_le_ncard hcov
    _ ≤ Far.ncard + Near.ncard := Set.ncard_union_le Far Near
    _ ≤ (G.diam - k) ^ G.metricDim +
          G.metricDim * ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (G.metricDim - 1) :=
        Nat.add_le_add hFar_le hNear_le

/-- **Optimal maximum-order upper bound**: for any finite connected graph `G` with
`1 ≤ G.metricDim` and `1 ≤ G.diam`, `Fintype.card V ≤ maxOrderBound G.metricDim G.diam`. -/
theorem Connected.card_le_maxOrderBound [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hβ : 1 ≤ G.metricDim) (hD : 1 ≤ G.diam) :
    Fintype.card V ≤ maxOrderBound G.metricDim G.diam := by
  let D := G.diam
  let k : ℕ := (D + 2) / 3 - 1
  have hk_le : k ≤ D := by dsimp only [k]; omega
  have hbound := Connected.card_le_param_metricDim_diam hconn hβ hk_le
  have hsub_eq : D - k = (2 * D) / 3 + 1 := by dsimp only [k, D]; omega
  have hk1 : k + 1 = (D + 2) / 3 := by dsimp only [k]; omega
  have hsum_eq : ∑ i ∈ Finset.range (k + 1), (2 * i + 1) ^ (G.metricDim - 1) =
      ∑ j ∈ Finset.Icc 1 ((D + 2) / 3), (2 * j - 1) ^ (G.metricDim - 1) := by
    rw [hk1]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      congr 1
  rw [maxOrderBound_def, ← hsub_eq, ← hsum_eq]
  exact hbound

end ExtremalCharacterizationsAndBounds

end PaperLib.SimpleGraph
