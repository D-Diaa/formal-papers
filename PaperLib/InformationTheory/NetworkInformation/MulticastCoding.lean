/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.NetworkInformation.SlepianWolfMac
public import PaperLib.InformationTheory.NetworkInformation.RandomLinearMulticast

import PaperLib.InformationTheory.Entropy.SlepianWolf
import PaperLib.InformationTheory.NetworkInformation.LinearNetworkCoding
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Max-Flow Min-Cut, Linear Network Coding, Butterfly Gap, and Slepian–Wolf Coding

This module unifies the information-theoretic cut-set upper bound, Koetter–Médard algebraic
transfer-matrix / Schwartz–Zippel polynomial framework, the Ahlswede–Cai–Li–Yeung / Li–Yeung–Cai
multicast capacity theorem, the strict coding-over-routing gap on the 7-vertex butterfly network,
and the Slepian–Wolf distributed source-coding random-binning error bound and rate region.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.NetworkInformation.IsRoutingScheme`: store-and-forward routing
  predicate on local encoding schemes over an arbitrary alphabet.

## Main results

All results below live in `PaperLib.InformationTheory.NetworkInformation`:

* **Cut-Set Bounds & Min-Cut Calculus**:
  `cutSetBound_le_edgeCutCapacity`, `cutSetBound_singleSink_le_minEdgeCut`,
  `cutSetBound_multicastRate_le_minCut`, `cutSetBound_le_vertexCut`,
  `receivedEntropy_le_edgeCutCapacity_mul_log_card`, `multicastMinCut_singleton`,
  `multicastMinCut_antitone_sinks`, `minEdgeCut_mono_capacity`, `multicastMinCut_mono_capacity`,
  `add_minEdgeCut_le_minEdgeCut_add`, `add_multicastMinCut_le_multicastMinCut_add`.
* **Koetter–Médard, Schwartz–Zippel, & Linear Multicast Capacity**:
  `koetterMedard_transferDet_poly_schwartzZippel`,
  `exists_koetterMedard_nonsingular_transferMatrix`,
  `acyclicMulticast_linearCoding_jagatPolynomial`, `multicastLinearCapacity_eq_minCut`,
  `exists_linearDecoder_of_decodesAt_rlncLocalScheme`.
* **Routing Schemes & Butterfly Coding-vs.-Routing Gap**:
  `isRoutingScheme_def`, `isRoutingScheme_iff`, `evalEdgeMsg_of_isRoutingScheme`,
  `not_isMulticastScheme_butterflyCap_of_isRoutingScheme`,
  `butterflyCap_routing_rate_le_one`, `exists_butterflyCap_routing_rate_one`,
  `butterflyCap_routingCapacity_eq_one`, `exists_rlnc_eq_butterflyXORScheme`,
  `butterflyCap_linearCoding_strictly_beats_routing`.
* **Slepian–Wolf Random Binning & Rate Region**:
  `slepianWolf_randomBinning_errorBound`, `exists_slepianWolfCode_randomBinning_errorBound`,
  `slepianWolf_achievable_iff_mem_rateRegion`,
  `slepianWolf_rateRegion_convex_and_upwardClosed`,
  `slepianWolfRateRegion_prod_eq`, `slepianWolfRateRegion_diag_eq`.

## References

* R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, *Network Information Flow* (2000),
  IEEE Transactions on Information Theory 46(4), 1204–1216.
* S.-Y. R. Li, R. W. Yeung, and N. Cai, *Linear Network Coding* (2003),
  IEEE Transactions on Information Theory 49(2), 371–381.
* R. Koetter and M. Médard, *An Algebraic Approach to Network Coding* (2003),
  IEEE/ACM Transactions on Networking 11(5), 782–795.
* D. Slepian and J. K. Wolf, *Noiseless Coding of Correlated Information Sources* (1973),
  IEEE Transactions on Information Theory 19(4), 471–480.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Ch. 15, ISBN 978-0-471-24195-9.
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][schwartz_1980] (1980), Journal of the ACM 27(4), 701–717,
  doi:10.1145/322217.322225.
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][zippel_1979] (1979),
  EUROSAM '79, Lecture Notes in Computer Science 72, 216–226,
  doi:10.1007/3-540-09519-5_73, ISBN 978-3-540-09519-4.

## Tags

network coding, max-flow min-cut, Koetter-Medard, butterfly network, Slepian-Wolf,
random binning, information theory
-/

open scoped BigOperators
open InformationTheory

public section

noncomputable section

namespace PaperLib.InformationTheory.NetworkInformation

/-! ### Section 1: Information-Theoretic Cut-Set Bounds and Min-Cut Calculus -/

section CutSetBounds

/-- **Per-cut information-theoretic upper bound**: over any finite nontrivial alphabet `A`, if a
local encoding scheme `Φ` decodes at destination `t`, then the source rate `M` cannot exceed the
capacity `edgeCutCapacity c E` of any directed edge cut `E` separating `s` from `t`. -/
theorem cutSetBound_le_edgeCutCapacity {V A : Type*} [Finite V] [Finite A] [Nontrivial A]
    {c : V → V → ℕ} {s t : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} {E : Finset (V × V)}
    (hdec : DecodesAt hc Φ t) (hE : IsDirectedEdgeCut c s t E) :
    M ≤ edgeCutCapacity c E :=
  le_edgeCutCapacity_of_decodesAt hc hdec hE

/-- **Single-sink cut-set upper bound**: for `s ≠ t` over a finite nontrivial alphabet `A`, any
local encoding scheme decoding at `t` has rate `M ≤ minEdgeCut c s t`. -/
theorem cutSetBound_singleSink_le_minEdgeCut {V A : Type*} [Finite V] [Finite A] [Nontrivial A]
    {c : V → V → ℕ} {s t : V} {M : ℕ} (hst : s ≠ t) (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} (hdec : DecodesAt hc Φ t) :
    M ≤ minEdgeCut c s t :=
  le_minEdgeCut_of_decodesAt hst hc hdec

/-- **Multicast cut-set upper bound**: over a finite nontrivial alphabet `A`, every multicast scheme
on an acyclic network `(V, c)` from source `s` to a nonempty terminal set `T` (`s ∉ T`) has rate
`M ≤ multicastMinCut c s T hT`. -/
theorem cutSetBound_multicastRate_le_minCut {V A : Type*} [Finite V] [Finite A] [Nontrivial A]
    {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V} (hT : T.Nonempty)
    (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c)
    {Φ : LocalEncodingScheme c s M A} (hM : IsMulticastScheme hc Φ T) :
    M ≤ multicastMinCut c s T hT :=
  le_multicastMinCut_of_isMulticastScheme hT hsT hc hM

/-- **Vertex-cut information-theoretic upper bound**: for any vertex bipartition `S` with
`s ∈ S` and `t ∉ S`, any scheme decoding at `t` over a finite nontrivial alphabet `A` satisfies
`M ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v`. -/
theorem cutSetBound_le_vertexCut {V A : Type*} [Fintype V] [DecidableEq V]
    [Finite A] [Nontrivial A] {c : V → V → ℕ} {s t : V} {M : ℕ}
    (hc : IsAcyclicCapacity c) {Φ : LocalEncodingScheme c s M A}
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) (hdec : DecodesAt hc Φ t) :
    M ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, c u v := by
  have hE := isDirectedEdgeCut_product_compl c hs ht
  simpa [edgeCutCapacity_product_compl] using cutSetBound_le_edgeCutCapacity hc hdec hE

/-- **Shannon entropy bottleneck across a directed edge cut**: under a uniform `M`-symbol source
over a finite nonempty alphabet `A`, the Shannon entropy of the received bundle `receivedAt hc Φ t`
is at most `edgeCutCapacity c E * log |A|` for every directed `s`-`t` cut `E`. -/
theorem receivedEntropy_le_edgeCutCapacity_mul_log_card {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] {c : V → V → ℕ} {s t : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (Φ : LocalEncodingScheme c s M A) {E : Finset (V × V)}
    (hE : IsDirectedEdgeCut c s t E) :
    pmfShannonEntropyReal ((PMF.uniformFintype (Fin M → A)).map (receivedAt hc Φ t)) ≤
      (edgeCutCapacity c E : ℝ) * Real.log (Fintype.card A : ℝ) := by
  classical
  -- Step 1: Partition vertices avoiding `E` and prove cut-determination.
  let S : Finset V :=
    Finset.univ.filter fun x : V ↦
      Relation.ReflTransGen (fun u v ↦ 0 < c u v ∧ (u, v) ∉ E) s x
  have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
  have ht : t ∉ S := fun h ↦ (isDirectedEdgeCut_iff.mp hE) (Finset.mem_filter.mp h).2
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
  -- Step 2: Factor `receivedAt hc Φ t` through `cutEval`.
  let g : (∀ e : ↥E, Fin (c e.1.1 e.1.2) → A) → (∀ w : V, Fin (c w t) → A) :=
    fun y ↦ if h : ∃ x, cutEval x = y then receivedAt hc Φ t h.choose
      else receivedAt hc Φ t (fun _ ↦ Classical.arbitrary A)
  have hcomp : g ∘ cutEval = receivedAt hc Φ t := by
    funext x
    have hx : ∃ x', cutEval x' = cutEval x := ⟨x, rfl⟩
    dsimp only [Function.comp_apply, g]
    rw [dite_eq_left hx]
    funext w
    rw [receivedAt_apply, receivedAt_apply]
    exact hdet hx.choose x hx.choose_spec t ht w
  -- Step 3: Apply data-processing inequality and maximum-entropy bound on the cut bundle.
  let p := PMF.uniformFintype (Fin M → A)
  have hmap : p.map (receivedAt hc Φ t) = (p.map cutEval).map g := by
    rw [PMF.map_comp, hcomp]
  have hle_map := hmap ▸ pmfShannonEntropyReal_map_le (p.map cutEval) g
  have hle_card := pmfShannonEntropyReal_le_log_card (p.map cutEval)
  have hcard_cod : Fintype.card (∀ e : ↥E, Fin (c e.1.1 e.1.2) → A) =
      Fintype.card A ^ edgeCutCapacity c E := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      Finset.univ_eq_attach, edgeCutCapacity_def]
    rw [Finset.sum_attach E (fun e ↦ c e.1 e.2)]
  rw [hcard_cod, Nat.cast_pow, Real.log_pow] at hle_card
  exact hle_map.trans hle_card

/-- Multicast minimum cut to a singleton sink equals the single-sink minimum edge cut. -/
@[scoped simp, scoped grind =]
theorem multicastMinCut_singleton {V : Type*} (c : V → V → ℕ) (s t : V) :
    multicastMinCut c s {t} (Finset.singleton_nonempty t) = minEdgeCut c s t := by
  rw [multicastMinCut_def, Finset.inf'_singleton]

/-- Multicast minimum cut is antitone in the destination set `T`: enlarging `T` can only lower
the bottleneck capacity. -/
theorem multicastMinCut_antitone_sinks {V : Type*} (c : V → V → ℕ) (s : V)
    {T₁ T₂ : Finset V} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hsub : T₁ ⊆ T₂) :
    multicastMinCut c s T₂ hT₂ ≤ multicastMinCut c s T₁ hT₁ := by
  rw [multicastMinCut_def, multicastMinCut_def, Finset.le_inf'_iff]
  intro t ht
  exact Finset.inf'_le (minEdgeCut c s) (hsub ht)

/-- Single-sink minimum cut is monotone with respect to pointwise edge capacities. -/
theorem minEdgeCut_mono_capacity {V : Type*} [Finite V] {c₁ c₂ : V → V → ℕ}
    (hle : ∀ u v : V, c₁ u v ≤ c₂ u v) (s t : V) :
    minEdgeCut c₁ s t ≤ minEdgeCut c₂ s t := by
  by_cases hst : s = t
  · subst hst
    have hzero : ∀ c : V → V → ℕ, minEdgeCut c s s = 0 := fun c ↦ by
      rw [minEdgeCut_def, show {E : Finset (V × V) | IsDirectedEdgeCut c s s E} = ∅ from by
        ext E; simp [isDirectedEdgeCut_iff, Relation.ReflTransGen.refl]]
      simp
    rw [hzero c₁, hzero c₂]
  · obtain ⟨E, hE₂, hcap₂⟩ := exists_isDirectedEdgeCut_eq_minEdgeCut c₂ hst
    have hE₁ : IsDirectedEdgeCut c₁ s t E := by
      rw [isDirectedEdgeCut_iff]
      intro hreach
      apply isDirectedEdgeCut_iff.mp hE₂
      clear hst hE₂ hcap₂
      induction hreach with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        exact ih.tail ⟨Nat.lt_of_lt_of_le hab.1 (hle a b), hab.2⟩
    have hcap_le : edgeCutCapacity c₁ E ≤ edgeCutCapacity c₂ E := by
      rw [edgeCutCapacity_def, edgeCutCapacity_def]
      exact Finset.sum_le_sum fun e _ ↦ hle e.1 e.2
    exact (minEdgeCut_le_of_isDirectedEdgeCut hE₁).trans (hcap_le.trans_eq hcap₂)

/-- Multicast minimum cut is monotone with respect to pointwise edge capacities. -/
theorem multicastMinCut_mono_capacity {V : Type*} [Finite V] {c₁ c₂ : V → V → ℕ}
    (hle : ∀ u v : V, c₁ u v ≤ c₂ u v) (s : V) {T : Finset V} (hT : T.Nonempty) :
    multicastMinCut c₁ s T hT ≤ multicastMinCut c₂ s T hT := by
  rw [multicastMinCut_def c₂, Finset.le_inf'_iff]
  intro t ht
  exact (multicastMinCut_le c₁ s hT ht).trans (minEdgeCut_mono_capacity hle s t)

/-- Superadditivity of single-sink minimum edge cuts under pointwise addition of capacities. -/
theorem add_minEdgeCut_le_minEdgeCut_add {V : Type*} [Finite V]
    (c₁ c₂ : V → V → ℕ) {s t : V} (hst : s ≠ t) :
    minEdgeCut c₁ s t + minEdgeCut c₂ s t ≤ minEdgeCut (fun u v ↦ c₁ u v + c₂ u v) s t := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨E, hE, hcap⟩ :=
    exists_isDirectedEdgeCut_eq_minEdgeCut (fun u v ↦ c₁ u v + c₂ u v) hst
  obtain ⟨S, hs, ht, hS_le⟩ := exists_vertex_cut_le_edgeCutCapacity hE
  have h1 : minEdgeCut c₁ s t ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, c₁ u v := by
    rw [← edgeCutCapacity_product_compl]
    exact minEdgeCut_le_of_isDirectedEdgeCut (isDirectedEdgeCut_product_compl c₁ hs ht)
  have h2 : minEdgeCut c₂ s t ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, c₂ u v := by
    rw [← edgeCutCapacity_product_compl]
    exact minEdgeCut_le_of_isDirectedEdgeCut (isDirectedEdgeCut_product_compl c₂ hs ht)
  have hsum : (∑ u ∈ S, ∑ v ∈ Sᶜ, (c₁ u v + c₂ u v)) =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, c₁ u v) + ∑ u ∈ S, ∑ v ∈ Sᶜ, c₂ u v := by
    simp only [Finset.sum_add_distrib]
  omega

/-- Superadditivity of multicast minimum cuts under pointwise addition of capacities. -/
theorem add_multicastMinCut_le_multicastMinCut_add {V : Type*} [Finite V]
    (c₁ c₂ : V → V → ℕ) {s : V} {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t) :
    multicastMinCut c₁ s T hT + multicastMinCut c₂ s T hT ≤
      multicastMinCut (fun u v ↦ c₁ u v + c₂ u v) s T hT := by
  rw [multicastMinCut_def (fun u v ↦ c₁ u v + c₂ u v), Finset.le_inf'_iff]
  intro t ht
  have h1 : multicastMinCut c₁ s T hT ≤ minEdgeCut c₁ s t := multicastMinCut_le c₁ s hT ht
  have h2 : multicastMinCut c₂ s T hT ≤ minEdgeCut c₂ s t := multicastMinCut_le c₂ s hT ht
  exact (Nat.add_le_add h1 h2).trans (add_minEdgeCut_le_minEdgeCut_add c₁ c₂ (hsT t ht))

end CutSetBounds

/-! ### Section 2: Koetter–Médard Transfer Matrices, Schwartz–Zippel, and Linear Multicast -/

section KoetterMedardAndLiYeungCai

/-- **Koetter–Médard / Schwartz–Zippel RLNC failure-probability bound**: under uniform random
linear coefficients over a finite field `F`, whenever `M ≤ multicastMinCut c s T hT`, the
fraction of coefficient assignments failing multicast decodability on `T` is at most
`|T| * M * |V| / |F|`. -/
theorem koetterMedard_transferDet_poly_schwartzZippel {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V}
    (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c)
    (hM : M ≤ multicastMinCut c s T hT) :
    ((Nat.card {θ : RLNCVar c s M → F // ¬ IsMulticastScheme hc (rlncLocalScheme θ) T} : ℝ) /
        (Fintype.card F : ℝ) ^ Fintype.card (RLNCVar c s M)) ≤
      (T.card * M * Fintype.card V : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hprob := prob_not_isMulticastScheme_rlnc_le (F := F) hT hsT hc hM
  have hcard : (Nat.card (RLNCVar c s M → F) : ℝ) =
      (Fintype.card F : ℝ) ^ Fintype.card (RLNCVar c s M) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.cast_pow]
  rwa [hcard] at hprob

/-- **Simultaneous nonsingular Koetter–Médard transfer matrices via Schwartz–Zippel**: whenever
`M ≤ multicastMinCut c s T hT` and `|T| * M * |V| < |F|`, there exist `M` incoming sink wires per
terminal `t ∈ T` and a single coefficient assignment `θ : RLNCVar c s M → F` making every sink's
`M × M` Koetter–Médard transfer matrix invertible simultaneously (and hence yielding a multicast
scheme). -/
theorem exists_koetterMedard_nonsingular_transferMatrix {V F : Type*} [Fintype V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V}
    (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c)
    (hM : M ≤ multicastMinCut c s T hT)
    (hcard : T.card * M * Fintype.card V < Fintype.card F) :
    ∃ (wires : (t : V) → t ∈ T → Fin M → Σ w : V, Fin (c w t))
      (θ : RLNCVar c s M → F),
      (∀ (t : V) (ht : t ∈ T),
        IsUnit (Matrix.of fun m k ↦
          rlncTransfer hc θ (wires t ht k).1 t m (wires t ht k).2).det) ∧
      IsMulticastScheme hc (rlncLocalScheme θ) T := by
  classical
  -- Step 1: Collect nonzero polynomial transfer determinants per terminal and form their product.
  have hM_each : ∀ t : ↥T, M ≤ minEdgeCut c s t.1 := fun t ↦
    hM.trans (multicastMinCut_le c s hT t.2)
  choose wires0 hpoly using fun t : ↥T ↦
    exists_wires_and_det_poly_ne_zero (R := F) hc (hsT t.1 t.2) (hM_each t)
  let wires : (t : V) → t ∈ T → Fin M → Σ w : V, Fin (c w t) :=
    fun t ht ↦ wires0 ⟨t, ht⟩
  let Δ : ↥T → MvPolynomial (RLNCVar c s M) F := fun t ↦
    (Matrix.of fun m k ↦
      rlncTransfer hc (MvPolynomial.X : RLNCVar c s M → MvPolynomial (RLNCVar c s M) F)
        (wires0 t k).1 t.1 m (wires0 t k).2).det
  let P_all : MvPolynomial (RLNCVar c s M) F := ∏ t ∈ T.attach, Δ t
  have hP_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hpoly t).1
  have hP_deg : P_all.totalDegree ≤ T.card * M * Fintype.card V := by
    refine (MvPolynomial.totalDegree_finsetProd T.attach Δ).trans ?_
    calc
      ∑ t ∈ T.attach, (Δ t).totalDegree
          ≤ ∑ _t ∈ T.attach, M * Fintype.card V :=
            Finset.sum_le_sum fun t _ ↦ (hpoly t).2
      _ = T.card * M * Fintype.card V := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_assoc]
  -- Step 2: Find a nonvanishing assignment `θ` via Schwartz–Zippel (handling zero variables).
  have hex_eval : ∃ θ : RLNCVar c s M → F, MvPolynomial.eval θ P_all ≠ 0 := by
    set N := Fintype.card (RLNCVar c s M)
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · have hEmpty : IsEmpty (RLNCVar c s M) := Fintype.card_eq_zero_iff.mp hN0
      refine ⟨fun x ↦ hEmpty.elim x, ?_⟩
      have hC := MvPolynomial.eq_C_of_isEmpty P_all
      rw [hC, MvPolynomial.eval_C]
      exact fun h ↦ hP_ne (by rw [hC, h, map_zero])
    · have hsz := natCard_eval_zero_le hP_ne
      have hpow_pos : 0 < Fintype.card F ^ (N - 1) := pow_pos Fintype.card_pos _
      have hlt_pow : P_all.totalDegree * Fintype.card F ^ (N - 1) < Fintype.card F ^ N := by
        calc P_all.totalDegree * Fintype.card F ^ (N - 1)
            < Fintype.card F * Fintype.card F ^ (N - 1) :=
              Nat.mul_lt_mul_of_pos_right (hP_deg.trans_lt hcard) hpow_pos
          _ = Fintype.card F ^ N := by conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
      have hcard_lt :
          (Finset.univ.filter fun θ : RLNCVar c s M → F ↦ MvPolynomial.eval θ P_all = 0).card <
            (Finset.univ : Finset (RLNCVar c s M → F)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Nat.card_eq_fintype_card, Fintype.card_subtype] at *
        exact hsz.trans_lt hlt_pow
      obtain ⟨θ, _, hθ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨θ, fun h ↦ hθ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  -- Step 3: Specialize `θ` to unit transfer-matrix determinants and multicast decodability.
  obtain ⟨θ, hθ⟩ := hex_eval
  have hunit : ∀ (t : V) (ht : t ∈ T),
      IsUnit (Matrix.of fun m k ↦
        rlncTransfer hc θ (wires t ht k).1 t m (wires t ht k).2).det := by
    intro t ht
    have hΔ_ne : MvPolynomial.eval θ (Δ ⟨t, ht⟩) ≠ 0 := by
      intro h0
      apply hθ
      simp only [P_all, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach T ⟨t, ht⟩) h0
    have heval_det : MvPolynomial.eval θ (Δ ⟨t, ht⟩) =
        (Matrix.of fun m k ↦
          rlncTransfer hc θ (wires t ht k).1 t m (wires t ht k).2).det := by
      dsimp only [Δ]; rw [(MvPolynomial.eval θ).map_det]; congr 1; ext m k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_rlncTransfer hc (MvPolynomial.eval θ) MvPolynomial.X]
      rw [show ((MvPolynomial.eval θ : MvPolynomial (RLNCVar c s M) F →+* F) ∘
        MvPolynomial.X) = θ by ext v; simp]
    rw [heval_det] at hΔ_ne
    exact Ne.isUnit hΔ_ne
  refine ⟨wires, θ, hunit, isMulticastScheme_iff.mpr fun t ht ↦ ?_⟩
  exact decodesAt_rlncLocalScheme_of_isUnit_det hc θ (wires t ht) (hunit t ht)

/-- **Ahlswede–Cai–Li–Yeung / Li–Yeung–Cai Linear Network Coding Theorem (sharp field-size bound)**:
over any finite field `F` with `T.card < Fintype.card F`, a multicast rate `M` is achievable by an
`F`-linear local encoding scheme `rlncLocalScheme θ` if and only if
`M ≤ multicastMinCut c s T hT`. -/
theorem acyclicMulticast_linearCoding_jagatPolynomial {V F : Type*} [Fintype V]
    [Field F] [Fintype F] {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V}
    (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c)
    (hF : T.card < Fintype.card F) :
    (∃ θ : RLNCVar c s M → F, IsMulticastScheme hc (rlncLocalScheme θ) T) ↔
      M ≤ multicastMinCut c s T hT :=
  linearNetworkCoding_multicast_minCut hT hsT hc hF

/-- **Multicast linear capacity equals min-cut**: over any finite field `F` with
`T.card < Fintype.card F`, a multicast rate `M` is linearly achievable if and only if it is
achievable by an arbitrary (possibly nonlinear) `LocalEncodingScheme` over `F`, if and only if
`M ≤ multicastMinCut c s T hT`. -/
theorem multicastLinearCapacity_eq_minCut {V F : Type*} [Fintype V] [Field F] [Fintype F]
    {c : V → V → ℕ} {s : V} {T : Finset V} (hT : T.Nonempty) (hsT : ∀ t ∈ T, s ≠ t)
    (hc : IsAcyclicCapacity c) (hF : T.card < Fintype.card F) (M : ℕ) :
    ((∃ θ : RLNCVar c s M → F, IsMulticastScheme hc (rlncLocalScheme θ) T) ↔
      (∃ Φ : LocalEncodingScheme c s M F, IsMulticastScheme hc Φ T)) ∧
    ((∃ Φ : LocalEncodingScheme c s M F, IsMulticastScheme hc Φ T) ↔
      M ≤ multicastMinCut c s T hT) := by
  have hlin := acyclicMulticast_linearCoding_jagatPolynomial (F := F) (M := M) hT hsT hc hF
  refine ⟨⟨fun ⟨θ, hθ⟩ ↦ ⟨rlncLocalScheme θ, hθ⟩, fun ⟨Φ, hΦ⟩ ↦
      hlin.mpr (cutSetBound_multicastRate_le_minCut hT hsT hc hΦ)⟩,
    ⟨fun ⟨Φ, hΦ⟩ ↦ cutSetBound_multicastRate_le_minCut hT hsT hc hΦ,
      fun hM ↦ let ⟨θ, hθ⟩ := hlin.mpr hM; ⟨rlncLocalScheme θ, hθ⟩⟩⟩

/-- **Linear decodability**: whenever a linear scheme `rlncLocalScheme θ` over a field `F` decodes
at destination `t`, there exists an `F`-linear decoder recovering `x : Fin M → F` from
`receivedAt hc (rlncLocalScheme θ) t x`. -/
theorem exists_linearDecoder_of_decodesAt_rlncLocalScheme {V F : Type*} [Fintype V]
    [Field F] {c : V → V → ℕ} {s t : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → F) (hdec : DecodesAt hc (rlncLocalScheme θ) t) :
    ∃ D : (∀ w : V, Fin (c w t) → F) →ₗ[F] (Fin M → F),
      ∀ x : Fin M → F, D (receivedAt hc (rlncLocalScheme θ) t x) = x := by
  let L : (Fin M → F) →ₗ[F] (∀ w : V, Fin (c w t) → F) :=
    { toFun := receivedAt hc (rlncLocalScheme θ) t
      map_add' := fun x₁ x₂ ↦ by
        funext w j
        simp only [receivedAt_apply, evalEdgeMsg_rlncLocalScheme_eq, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        funext w j
        simp only [receivedAt_apply, evalEdgeMsg_rlncLocalScheme_eq, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot_of_injective (decodesAt_iff.mp hdec)
  obtain ⟨D, hD⟩ := LinearMap.exists_leftInverse_of_injective L hker
  exact ⟨D, fun x ↦ DFunLike.congr_fun hD x⟩

end KoetterMedardAndLiYeungCai

/-! ### Section 3: Routing Schemes and Strict Coding-over-Routing Gap on the Butterfly Network -/

section ButterflyRoutingGap

/-- A local encoding scheme `Φ` is a **routing scheme** (store-and-forward without coding) if every
wire outgoing from `s` either forwards a single source coordinate `x m` or emits a constant symbol,
and every intermediate wire outgoing from `u` either forwards a single incoming wire `inp w i` or
emits a constant symbol. -/
def IsRoutingScheme {V A : Type*} {c : V → V → ℕ} {s : V} {M : ℕ}
    (Φ : LocalEncodingScheme c s M A) : Prop :=
  (∀ v j, (∃ m : Fin M, ∀ x, Φ.srcOut v x j = x m) ∨
    (∃ a : A, ∀ x, Φ.srcOut v x j = a)) ∧
  (∀ u v j, (∃ w i, ∀ inp, Φ.localOut u v inp j = inp w i) ∨
    (∃ a : A, ∀ inp, Φ.localOut u v inp j = a))

/-- Definitional unfolding of `IsRoutingScheme`. -/
theorem isRoutingScheme_def {V A : Type*} {c : V → V → ℕ} {s : V} {M : ℕ}
    (Φ : LocalEncodingScheme c s M A) :
    IsRoutingScheme Φ =
      ((∀ v j, (∃ m : Fin M, ∀ x, Φ.srcOut v x j = x m) ∨
        (∃ a : A, ∀ x, Φ.srcOut v x j = a)) ∧
      (∀ u v j, (∃ w i, ∀ inp, Φ.localOut u v inp j = inp w i) ∨
        (∃ a : A, ∀ inp, Φ.localOut u v inp j = a))) := by
  rw [IsRoutingScheme]

/-- Logical characterization of `IsRoutingScheme`. -/
theorem isRoutingScheme_iff {V A : Type*} {c : V → V → ℕ} {s : V} {M : ℕ}
    {Φ : LocalEncodingScheme c s M A} :
    IsRoutingScheme Φ ↔
      (∀ v j, (∃ m : Fin M, ∀ x, Φ.srcOut v x j = x m) ∨
        (∃ a : A, ∀ x, Φ.srcOut v x j = a)) ∧
      (∀ u v j, (∃ w i, ∀ inp, Φ.localOut u v inp j = inp w i) ∨
        (∃ a : A, ∀ inp, Φ.localOut u v inp j = a)) := by
  rw [isRoutingScheme_def]

/-- Under any routing scheme `Φ` on a finite acyclic network, every wire `(u, v, j)` globally
carries either a single source coordinate `x m` or a constant symbol `a : A`. -/
theorem evalEdgeMsg_of_isRoutingScheme {V A : Type*} [Finite V] {c : V → V → ℕ} {s : V}
    {M : ℕ} (hc : IsAcyclicCapacity c) {Φ : LocalEncodingScheme c s M A}
    (hΦ : IsRoutingScheme Φ) (u v : V) (j : Fin (c u v)) :
    (∃ m : Fin M, ∀ x, evalEdgeMsg hc Φ x u v j = x m) ∨
      (∃ a : A, ∀ x, evalEdgeMsg hc Φ x u v j = a) := by
  rw [isRoutingScheme_iff] at hΦ
  revert v j
  refine hc.wellFounded.induction
    (C := fun u' ↦ ∀ (v' : V) (j' : Fin (c u' v')),
      (∃ m : Fin M, ∀ x, evalEdgeMsg hc Φ x u' v' j' = x m) ∨
        (∃ a : A, ∀ x, evalEdgeMsg hc Φ x u' v' j' = a))
    u fun u' ih v' j' ↦ ?_
  by_cases hu : u' = s
  · subst hu
    simpa only [evalEdgeMsg_source] using hΦ.1 v' j'
  · simp_rw [evalEdgeMsg_of_ne_source hc Φ _ hu v']
    rcases hΦ.2 u' v' j' with ⟨w, i, hwi⟩ | ⟨a, ha⟩
    · simpa only [hwi] using ih w (Fin.pos i) u' i
    · exact Or.inr ⟨a, fun _ ↦ ha _⟩

private lemma not_injective_pair_of_routing {A : Type*} [Nontrivial A]
    {g₁ g₂ : (Fin 2 → A) → A}
    (hg₁ : (∃ m : Fin 2, ∀ x, g₁ x = x m) ∨ (∃ a : A, ∀ x, g₁ x = a))
    (hg₂ : (∃ m : Fin 2, ∀ x, g₂ x = x m) ∨ (∃ a : A, ∀ x, g₂ x = a))
    (hinj : Function.Injective fun x ↦ (g₁ x, g₂ x)) :
    ∃ m₁ m₂ : Fin 2, m₁ ≠ m₂ ∧ (∀ x, g₁ x = x m₁) ∧ (∀ x, g₂ x = x m₂) := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let x₀ : Fin 2 → A := fun _ ↦ a₀
  have hnot_const : ∀ {f₁ f₂ : (Fin 2 → A) → A} {c : A}, (∀ x, f₁ x = c) →
      ((∃ m : Fin 2, ∀ x, f₂ x = x m) ∨ (∃ b : A, ∀ x, f₂ x = b)) →
      ¬ Function.Injective fun x ↦ (f₁ x, f₂ x) := by
    intro f₁ f₂ c hc hf₂ hinjf
    rcases hf₂ with ⟨m, hm⟩ | ⟨b, hb⟩
    · let m' : Fin 2 := if m = 0 then 1 else 0
      have hm' : m' ≠ m := by fin_cases m <;> decide
      let x₁ : Fin 2 → A := Function.update x₀ m' a₁
      have heq : (f₁ x₀, f₂ x₀) = (f₁ x₁, f₂ x₁) := Prod.ext ((hc x₀).trans (hc x₁).symm)
        (by rw [hm x₀, hm x₁]; simp [x₀, x₁, Function.update_of_ne hm'.symm])
      exact hne (by simpa [x₀, x₁] using congrFun (hinjf heq) m')
    · have hx := hinjf (Prod.ext ((hc x₀).trans (hc (Function.update x₀ 0 a₁)).symm)
        ((hb x₀).trans (hb _).symm))
      exact hne (by simpa [x₀] using congrFun hx 0)
  rcases hg₁ with ⟨m₁, hm₁⟩ | ⟨a, ha⟩
  · rcases hg₂ with ⟨m₂, hm₂⟩ | ⟨b, hb⟩
    · refine ⟨m₁, m₂, fun heq ↦ ?_, hm₁, hm₂⟩
      subst heq
      let m' : Fin 2 := if m₁ = 0 then 1 else 0
      have hm' : m' ≠ m₁ := by fin_cases m₁ <;> decide
      let x₁ : Fin 2 → A := Function.update x₀ m' a₁
      have heq' : (g₁ x₀, g₂ x₀) = (g₁ x₁, g₂ x₁) := Prod.ext
        (by rw [hm₁ x₀, hm₁ x₁]; simp [x₀, x₁, Function.update_of_ne hm'.symm])
        (by rw [hm₂ x₀, hm₂ x₁]; simp [x₀, x₁, Function.update_of_ne hm'.symm])
      exact hne (by simpa [x₀, x₁] using congrFun (hinj heq') m')
    · exact False.elim (hnot_const hb (Or.inl ⟨m₁, hm₁⟩)
        (fun x₁ x₂ hx ↦ hinj (Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hx).1)))
  · exact False.elim (hnot_const ha hg₂ hinj)

private lemma fin_one_eq_zero {n : ℕ} (hn : n = 1) (j : Fin n) :
    j = ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn
  exact Fin.eq_zero j

private lemma butterflyCap_in_one (w : Fin 7) : 0 < butterflyCap w 1 ↔ w = 0 := by
  fin_cases w <;> decide

private lemma butterflyCap_in_two (w : Fin 7) : 0 < butterflyCap w 2 ↔ w = 0 := by
  fin_cases w <;> decide

private lemma butterflyCap_in_three (w : Fin 7) :
    0 < butterflyCap w 3 ↔ w = 1 ∨ w = 2 := by
  fin_cases w <;> decide

private lemma butterflyCap_in_four (w : Fin 7) : 0 < butterflyCap w 4 ↔ w = 3 := by
  fin_cases w <;> decide

private lemma butterflyCap_in_five (w : Fin 7) :
    0 < butterflyCap w 5 ↔ w = 1 ∨ w = 4 := by
  fin_cases w <;> decide

private lemma butterflyCap_in_six (w : Fin 7) :
    0 < butterflyCap w 6 ↔ w = 2 ∨ w = 4 := by
  fin_cases w <;> decide

private lemma not_coord_eq_coord_of_ne {A : Type*} [Nontrivial A] {m₁ m₂ : Fin 2}
    (hm : m₁ ≠ m₂) : ¬ ∀ x : Fin 2 → A, x m₁ = x m₂ := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  intro h
  exact hne (by
    simpa [Function.update_of_ne hm.symm] using
      (h (Function.update (fun _ ↦ a₀) m₁ a₁)).symm)

private lemma not_coord_eq_const {A : Type*} [Nontrivial A] (m : Fin 2) (a : A) :
    ¬ ∀ x : Fin 2 → A, x m = a := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  intro h
  exact hne ((h (fun _ ↦ a₀)).trans (h (fun _ ↦ a₁)).symm)

/-- **Rate-2 routing impossibility on the butterfly network**: over any nontrivial alphabet `A`,
no routing scheme can achieve multicast rate `2` from source `0` to terminals `{5, 6}` on the
butterfly network `butterflyCap`. -/
theorem not_isMulticastScheme_butterflyCap_of_isRoutingScheme {A : Type*} [Nontrivial A]
    {Φ : LocalEncodingScheme butterflyCap 0 2 A} (hΦ : IsRoutingScheme Φ) :
    ¬ IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7)) := by
  intro hM
  have hc := isAcyclicCapacity_butterflyCap
  -- Step 1: Extract distinct routed coordinates at terminals `5` and `6`.
  have hinj_pair : ∀ (t w₁ : Fin 7), (∀ w, 0 < butterflyCap w t ↔ w = w₁ ∨ w = 4) →
      (h1 : 0 < butterflyCap w₁ t) → (h4 : 0 < butterflyCap 4 t) →
      (hw1 : butterflyCap w₁ t = 1) → (hw4 : butterflyCap 4 t = 1) →
      t ∈ ({5, 6} : Finset (Fin 7)) →
      Function.Injective fun x : Fin 2 → A ↦
        (evalEdgeMsg hc Φ x w₁ t ⟨0, h1⟩, evalEdgeMsg hc Φ x 4 t ⟨0, h4⟩) := by
    intro t w₁ hw h1 h4 hw1 hw4 ht x₁ x₂ hpair
    apply decodesAt_iff.mp (isMulticastScheme_iff.mp hM t ht)
    funext w j
    rw [receivedAt_apply, receivedAt_apply]
    rcases (hw w).mp (Fin.pos j) with rfl | rfl
    · rw [fin_one_eq_zero hw1 j]; exact (Prod.mk.inj hpair).1
    · rw [fin_one_eq_zero hw4 j]; exact (Prod.mk.inj hpair).2
  have hinj5 := hinj_pair 5 1 butterflyCap_in_five (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hinj6 := hinj_pair 6 2 butterflyCap_in_six (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨m₁₅, m₄₅, hm5_ne, hm15, hm45⟩ := not_injective_pair_of_routing
    (evalEdgeMsg_of_isRoutingScheme hc hΦ 1 5 ⟨0, by decide⟩)
    (evalEdgeMsg_of_isRoutingScheme hc hΦ 4 5 ⟨0, by decide⟩) hinj5
  obtain ⟨m₂₆, m₄₆, hm6_ne, hm26, hm46⟩ := not_injective_pair_of_routing
    (evalEdgeMsg_of_isRoutingScheme hc hΦ 2 6 ⟨0, by decide⟩)
    (evalEdgeMsg_of_isRoutingScheme hc hΦ 4 6 ⟨0, by decide⟩) hinj6
  -- Step 2: Propagate the shared bottleneck wire `(3, 4)` back from node `4`.
  have hΦ_raw := isRoutingScheme_iff.mp hΦ
  have h4_eq : ∀ (v : Fin 7) (hv : 0 < butterflyCap 4 v) (m : Fin 2),
      (∀ x, evalEdgeMsg hc Φ x 4 v ⟨0, hv⟩ = x m) →
      ∀ x, evalEdgeMsg hc Φ x 4 v ⟨0, hv⟩ = evalEdgeMsg hc Φ x 3 4 ⟨0, by decide⟩ := by
    intro v hv m hm x
    rcases hΦ_raw.2 4 v ⟨0, hv⟩ with ⟨w, i, hwi⟩ | ⟨a, ha⟩
    · have hw3 : w = 3 := (butterflyCap_in_four w).mp (Fin.pos i)
      subst hw3
      rw [evalEdgeMsg_of_ne_source hc Φ x (by decide) v, hwi, fin_one_eq_zero (by decide) i]
    · exact False.elim (not_coord_eq_const m a fun y ↦ by
        rw [← hm y, evalEdgeMsg_of_ne_source hc Φ y (by decide) v, ha])
  have h45_eq := h4_eq 5 (by decide) m₄₅ hm45
  have h46_eq := h4_eq 6 (by decide) m₄₆ hm46
  have hm4_eq : m₄₅ = m₄₆ := by
    by_contra hne
    exact not_coord_eq_coord_of_ne hne fun x ↦ by
      rw [← hm45 x, h45_eq x, ← h46_eq x, hm46 x]
  subst hm4_eq
  have hm12_eq : m₁₅ = m₂₆ := by
    fin_cases m₁₅ <;> fin_cases m₂₆ <;> fin_cases m₄₅ <;> simp_all
  subst hm12_eq
  have h34_eq : ∀ x, evalEdgeMsg hc Φ x 3 4 ⟨0, by decide⟩ = x m₄₅ := fun x ↦
    (h45_eq x).symm.trans (hm45 x)
  -- Step 3: Rule out routing the distinct coordinate `m₄₅` through node `3`.
  have hbranch : ∀ (u s₀ : Fin 7), u ≠ 0 → ∀ (hs0 : 0 < butterflyCap u s₀),
      0 < butterflyCap 0 u → butterflyCap 0 u = 1 →
      (∀ w, 0 < butterflyCap w u ↔ w = 0) → ∀ (hu3 : 0 < butterflyCap u 3),
      (∀ x, evalEdgeMsg hc Φ x u s₀ ⟨0, hs0⟩ = x m₁₅) →
      (∀ x, evalEdgeMsg hc Φ x u 3 ⟨0, hu3⟩ = x m₁₅) ∨
        (∃ a : A, ∀ x, evalEdgeMsg hc Φ x u 3 ⟨0, hu3⟩ = a) := by
    intro u s₀ hu0 hs0 h0u h0u1 hw0 hu3 hus
    have h0_eq : ∀ x, evalEdgeMsg hc Φ x 0 u ⟨0, h0u⟩ = x m₁₅ := by
      rcases hΦ_raw.2 u s₀ ⟨0, hs0⟩ with ⟨w, i, hwi⟩ | ⟨a, ha⟩
      · have hw : w = 0 := (hw0 w).mp (Fin.pos i)
        subst hw
        intro x
        have h1 := hus x
        rw [evalEdgeMsg_of_ne_source hc Φ x hu0 s₀, hwi, fin_one_eq_zero h0u1 i] at h1
        exact h1
      · exact False.elim (not_coord_eq_const m₁₅ a fun y ↦ by
          rw [← hus y, evalEdgeMsg_of_ne_source hc Φ y hu0 s₀, ha])
    rcases hΦ_raw.2 u 3 ⟨0, hu3⟩ with ⟨w, i, hwi⟩ | ⟨a, ha⟩
    · have hw : w = 0 := (hw0 w).mp (Fin.pos i)
      subst hw
      exact Or.inl fun x ↦ by
        rw [evalEdgeMsg_of_ne_source hc Φ x hu0 3, hwi, fin_one_eq_zero h0u1 i, h0_eq x]
    · exact Or.inr ⟨a, fun x ↦ by rw [evalEdgeMsg_of_ne_source hc Φ x hu0 3, ha]⟩
  have h13_opt := hbranch 1 5 (by decide) (by decide) (by decide) (by decide) butterflyCap_in_one
    (by decide) hm15
  have h23_opt := hbranch 2 6 (by decide) (by decide) (by decide) (by decide) butterflyCap_in_two
    (by decide) hm26
  rcases hΦ_raw.2 3 4 ⟨0, by decide⟩ with ⟨w, i, hwi⟩ | ⟨a, ha⟩
  · have h34_step : ∀ x, evalEdgeMsg hc Φ x w 3 i = x m₄₅ := fun x ↦ by
      rw [← hwi (fun u ↦ evalEdgeMsg hc Φ x u 3),
        ← evalEdgeMsg_of_ne_source hc Φ x (by decide) 4, h34_eq x]
    rcases (butterflyCap_in_three w).mp (Fin.pos i) with rfl | rfl
    · rw [fin_one_eq_zero (by decide) i] at h34_step
      rcases h13_opt with h13 | ⟨a, ha⟩
      · exact not_coord_eq_coord_of_ne hm5_ne fun x ↦ (h13 x).symm.trans (h34_step x)
      · exact not_coord_eq_const m₄₅ a fun x ↦ (h34_step x).symm.trans (ha x)
    · rw [fin_one_eq_zero (by decide) i] at h34_step
      rcases h23_opt with h23 | ⟨a, ha⟩
      · exact not_coord_eq_coord_of_ne hm5_ne fun x ↦ (h23 x).symm.trans (h34_step x)
      · exact not_coord_eq_const m₄₅ a fun x ↦ (h34_step x).symm.trans (ha x)
  · exact not_coord_eq_const m₄₅ a fun x ↦ by
      rw [← h34_eq x, evalEdgeMsg_of_ne_source hc Φ x (by decide) 4, ha]

/-- **Routing capacity upper bound on the butterfly network**: for EVERY nontrivial alphabet `A`
(finite or infinite) and every message rate `M`, any routing multicast scheme to `{5, 6}` on the
butterfly network satisfies `M ≤ 1`. -/
theorem butterflyCap_routing_rate_le_one {A : Type*} [Nontrivial A] {M : ℕ}
    {Φ : LocalEncodingScheme butterflyCap 0 M A} (hΦ : IsRoutingScheme Φ)
    (hM : IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7))) :
    M ≤ 1 := by
  by_contra hgt
  have h2M : 2 ≤ M := by omega
  obtain ⟨a₀, _, _⟩ := exists_pair_ne A
  let embed : (Fin 2 → A) → (Fin M → A) :=
    fun y m ↦ if hm : m.val < 2 then y ⟨m.val, hm⟩ else a₀
  have hembed_inj : Function.Injective embed := fun y₁ y₂ h ↦ by
    funext i
    have hm : (⟨i.val, i.isLt.trans_le h2M⟩ : Fin M).val < 2 := i.isLt
    have hval := congrFun h ⟨i.val, i.isLt.trans_le h2M⟩
    dsimp only [embed] at hval
    rw [dite_eq_left hm, dite_eq_left hm] at hval
    simpa only [Fin.eta] using hval
  have hΦ_raw := isRoutingScheme_iff.mp hΦ
  let Φ₂ : LocalEncodingScheme butterflyCap 0 2 A :=
    { srcOut := fun v y j ↦ Φ.srcOut v (embed y) j
      localOut := Φ.localOut }
  have hΦ₂_routing : IsRoutingScheme Φ₂ := by
    rw [isRoutingScheme_iff]
    refine ⟨fun v j ↦ ?_, hΦ_raw.2⟩
    rcases hΦ_raw.1 v j with ⟨m, hm⟩ | ⟨a, ha⟩
    · by_cases hm2 : m.val < 2
      · refine Or.inl ⟨⟨m.val, hm2⟩, fun y ↦ ?_⟩
        dsimp only [Φ₂]
        rw [hm (embed y)]
        dsimp only [embed]
        exact dite_eq_left hm2
      · refine Or.inr ⟨a₀, fun y ↦ ?_⟩
        dsimp only [Φ₂]
        rw [hm (embed y)]
        dsimp only [embed]
        exact dite_eq_right hm2
    · exact Or.inr ⟨a, fun y ↦ ha (embed y)⟩
  have heval_eq : ∀ (y : Fin 2 → A) (u v : Fin 7),
      evalEdgeMsg isAcyclicCapacity_butterflyCap Φ₂ y u v =
        evalEdgeMsg isAcyclicCapacity_butterflyCap Φ (embed y) u v := by
    intro y u
    refine isAcyclicCapacity_butterflyCap.wellFounded.induction
      (C := fun u' ↦ ∀ v',
        evalEdgeMsg isAcyclicCapacity_butterflyCap Φ₂ y u' v' =
          evalEdgeMsg isAcyclicCapacity_butterflyCap Φ (embed y) u' v')
      u fun u' ih v' ↦ ?_
    by_cases hu : u' = 0
    · subst hu
      simp only [evalEdgeMsg_source, Φ₂]
    · simp only [evalEdgeMsg_of_ne_source isAcyclicCapacity_butterflyCap Φ₂ y hu v',
        evalEdgeMsg_of_ne_source isAcyclicCapacity_butterflyCap Φ (embed y) hu v', Φ₂]
      exact congrArg (Φ.localOut u' v')
        (funext fun w ↦ funext fun j ↦ congrFun (ih w (Fin.pos j) u') j)
  have hM₂ : IsMulticastScheme isAcyclicCapacity_butterflyCap Φ₂ ({5, 6} : Finset (Fin 7)) := by
    rw [isMulticastScheme_iff]
    intro t ht
    rw [decodesAt_iff]
    intro y₁ y₂ hrec
    apply hembed_inj
    apply decodesAt_iff.mp (isMulticastScheme_iff.mp hM t ht)
    funext w j
    have h := congrFun (congrFun hrec w) j
    simpa only [receivedAt_apply, heval_eq] using h
  exact not_isMulticastScheme_butterflyCap_of_isRoutingScheme hΦ₂_routing hM₂

/-- **Rate-1 routing achievability on the butterfly network**: over any nonempty alphabet `A`,
there exists a routing scheme achieving multicast rate `1` on `butterflyCap` to `{5, 6}`. -/
theorem exists_butterflyCap_routing_rate_one (A : Type*) [Nonempty A] :
    ∃ Φ : LocalEncodingScheme butterflyCap 0 1 A,
      IsRoutingScheme Φ ∧
      IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7)) := by
  let a₀ : A := Classical.arbitrary A
  let Φ : LocalEncodingScheme butterflyCap 0 1 A :=
    { srcOut := fun _ x _ ↦ x 0
      localOut := fun u _ inp _ ↦
        if hu1 : u = 1 then inp 0 ⟨0, by subst hu1; decide⟩
        else if hu2 : u = 2 then inp 0 ⟨0, by subst hu2; decide⟩
        else if hu3 : u = 3 then inp 1 ⟨0, by subst hu3; decide⟩
        else if hu4 : u = 4 then inp 3 ⟨0, by subst hu4; decide⟩
        else a₀ }
  refine ⟨Φ, ?_, ?_⟩
  · rw [isRoutingScheme_iff]
    refine ⟨fun _ _ ↦ Or.inl ⟨0, fun _ ↦ rfl⟩, fun u _ _ ↦ ?_⟩
    fin_cases u
    · exact Or.inr ⟨a₀, fun _ ↦ rfl⟩
    · exact Or.inl ⟨0, ⟨0, by decide⟩, fun inp ↦ by simp [Φ]⟩
    · exact Or.inl ⟨0, ⟨0, by decide⟩, fun inp ↦ by simp [Φ]⟩
    · exact Or.inl ⟨1, ⟨0, by decide⟩, fun inp ↦ by simp [Φ]⟩
    · exact Or.inl ⟨3, ⟨0, by decide⟩, fun inp ↦ by simp [Φ]⟩
    · exact Or.inr ⟨a₀, fun _ ↦ rfl⟩
    · exact Or.inr ⟨a₀, fun _ ↦ rfl⟩
  · rw [isMulticastScheme_iff]
    intro t ht
    rw [decodesAt_iff]
    intro x₁ x₂ hrec
    rw [receivedAt_def, receivedAt_def] at hrec
    have hc := isAcyclicCapacity_butterflyCap
    have h15 : ∀ x : Fin 1 → A, evalEdgeMsg hc Φ x 1 5 ⟨0, by decide⟩ = x 0 := fun x ↦
      (congrFun (evalEdgeMsg_of_ne_source hc Φ x (by decide) 5) ⟨0, by decide⟩).trans
        (congrFun (evalEdgeMsg_source hc Φ x 1) ⟨0, by decide⟩)
    have h26 : ∀ x : Fin 1 → A, evalEdgeMsg hc Φ x 2 6 ⟨0, by decide⟩ = x 0 := fun x ↦
      (congrFun (evalEdgeMsg_of_ne_source hc Φ x (by decide) 6) ⟨0, by decide⟩).trans
        (congrFun (evalEdgeMsg_source hc Φ x 2) ⟨0, by decide⟩)
    rcases Finset.mem_insert.mp ht with rfl | ht6
    · have hx : x₁ 0 = x₂ 0 :=
        (h15 x₁).symm.trans ((congrFun (congrFun hrec 1) ⟨0, by decide⟩).trans (h15 x₂))
      funext m; fin_cases m; exact hx
    · rw [Finset.mem_singleton] at ht6; subst ht6
      have hx : x₁ 0 = x₂ 0 :=
        (h26 x₁).symm.trans ((congrFun (congrFun hrec 2) ⟨0, by decide⟩).trans (h26 x₂))
      funext m; fin_cases m; exact hx

/-- **Exact routing capacity of the butterfly network**: over any nontrivial alphabet `A`, a
multicast rate `M` is achievable by a routing scheme on `butterflyCap` to `{5, 6}` if and only
if `M ≤ 1`. -/
theorem butterflyCap_routingCapacity_eq_one (A : Type*) [Nontrivial A] (M : ℕ) :
    (∃ Φ : LocalEncodingScheme butterflyCap 0 M A,
      IsRoutingScheme Φ ∧
      IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7))) ↔
      M ≤ 1 := by
  constructor
  · rintro ⟨Φ, hΦ, hM⟩
    exact butterflyCap_routing_rate_le_one hΦ hM
  · intro hM
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM with rfl | rfl
    · obtain ⟨a₀, _, _⟩ := exists_pair_ne A
      let Φ₀ : LocalEncodingScheme butterflyCap 0 0 A :=
        { srcOut := fun _ _ _ ↦ a₀
          localOut := fun _ _ _ _ ↦ a₀ }
      refine ⟨Φ₀, ?_, ?_⟩
      · rw [isRoutingScheme_iff]
        exact ⟨fun _ _ ↦ Or.inr ⟨a₀, fun _ ↦ rfl⟩, fun _ _ _ ↦ Or.inr ⟨a₀, fun _ ↦ rfl⟩⟩
      · rw [isMulticastScheme_iff]
        intro _ _
        rw [decodesAt_iff]
        intro x₁ x₂ _
        exact Subsingleton.elim x₁ x₂
    · exact exists_butterflyCap_routing_rate_one A

/-- **Explicit RLNC representation of `butterflyXORScheme`**: there exists a binary linear
coefficient vector `θ : RLNCVar butterflyCap 0 2 → ZMod 2` whose induced scheme
`rlncLocalScheme θ` equals `butterflyXORScheme`. -/
theorem exists_rlnc_eq_butterflyXORScheme :
    ∃ θ : RLNCVar butterflyCap 0 2 → ZMod 2, rlncLocalScheme θ = butterflyXORScheme := by
  let θ : RLNCVar butterflyCap 0 2 → ZMod 2 := fun var ↦
    match var with
    | .inl (m, ⟨v, _⟩) =>
      if (m = 0 ∧ v = 1) ∨ (m = 1 ∧ v = 2) then 1 else 0
    | .inr ⟨⟨u, _⟩, w, _, _, _⟩ =>
      if (u = 1 ∧ w = 0) ∨ (u = 2 ∧ w = 0) ∨ (u = 3 ∧ (w = 1 ∨ w = 2)) ∨ (u = 4 ∧ w = 3)
      then 1 else 0
  refine ⟨θ, ?_⟩
  have hbx_src : ∀ v x j, butterflyXORScheme.srcOut v x j =
      if v = 1 then x 0 else if v = 2 then x 1 else 0 := fun _ _ _ ↦ rfl
  have hbx_loc : ∀ u v ξ j, butterflyXORScheme.localOut u v ξ j =
      if hu1 : u = 1 then ξ 0 ⟨0, by subst hu1; decide⟩
      else if hu2 : u = 2 then ξ 0 ⟨0, by subst hu2; decide⟩
      else if hu3 : u = 3 then ξ 1 ⟨0, by subst hu3; decide⟩ + ξ 2 ⟨0, by subst hu3; decide⟩
      else if hu4 : u = 4 then ξ 3 ⟨0, by subst hu4; decide⟩
      else 0 := fun _ _ _ _ ↦ rfl
  apply LocalEncodingScheme.ext
  · -- Step 1: Match source outputs on all outgoing wires from `0`.
    funext v x j
    rw [rlncLocalScheme_def, hbx_src]
    fin_cases v <;> simp [θ]
  · -- Step 2: Match local linear combinations at nodes `1` through `4`.
    funext u v ξ j'
    rw [rlncLocalScheme_def, hbx_loc]
    dsimp only
    have hsingle : ∀ (u₀ w₀ : Fin 7) (hu₀ : u₀ ≠ 0) (j'' : Fin (butterflyCap u₀ v)),
        (∀ w, 0 < butterflyCap w u₀ ↔ w = w₀) → ∀ (hcap1 : butterflyCap w₀ u₀ = 1),
        θ (.inr ⟨⟨u₀, hu₀⟩, w₀, ⟨0, hcap1 ▸ Nat.zero_lt_one⟩, v, j''⟩) = 1 →
        ∀ (ξ₀ : ∀ w : Fin 7, Fin (butterflyCap w u₀) → ZMod 2),
        (∑ w : Fin 7, ∑ i : Fin (butterflyCap w u₀),
          ξ₀ w i * θ (.inr ⟨⟨u₀, hu₀⟩, w, i, v, j''⟩)) =
          ξ₀ w₀ ⟨0, hcap1 ▸ Nat.zero_lt_one⟩ := by
      intro u₀ w₀ hu₀ j'' hw hcap1 hθ ξ₀
      rw [Finset.sum_eq_single w₀]
      · rw [Finset.sum_eq_single ⟨0, hcap1 ▸ Nat.zero_lt_one⟩]
        · rw [hθ, mul_one]
        · intro i _ hi; exact absurd (fin_one_eq_zero hcap1 i) hi
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro w _ hne; exact Finset.sum_eq_zero fun i _ ↦ absurd ((hw w).mp (Fin.pos i)) hne
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hpos : 0 < butterflyCap u v := Fin.pos j'
    fin_cases u
    · simp
    · simpa [show (1 : Fin 7) ≠ 0 by decide] using
        hsingle 1 0 (by decide) j' butterflyCap_in_one (by decide) (by simp [θ]) ξ
    · simpa [show (2 : Fin 7) ≠ 0 by decide] using
        hsingle 2 0 (by decide) j' butterflyCap_in_two (by decide) (by simp [θ]) ξ
    · have hsum : (∑ w : Fin 7, ∑ i : Fin (butterflyCap w 3),
          ξ w i * θ (.inr ⟨⟨3, by decide⟩, w, i, v, j'⟩)) =
          ξ 1 ⟨0, by decide⟩ + ξ 2 ⟨0, by decide⟩ := by
        rw [Fin.sum_univ_seven]
        have hz : ∀ w : Fin 7, w ≠ 1 → w ≠ 2 → (∑ i : Fin (butterflyCap w 3),
            ξ w i * θ (.inr ⟨⟨3, by decide⟩, w, i, v, j'⟩)) = 0 := fun w h1 h2 ↦
          Finset.sum_eq_zero fun i _ ↦ by
            rcases (butterflyCap_in_three w).mp (Fin.pos i) with rfl | rfl <;> contradiction
        have h12 : ∀ w₀ : Fin 7, w₀ = 1 ∨ w₀ = 2 → (hcap : butterflyCap w₀ 3 = 1) →
            (∑ i : Fin (butterflyCap w₀ 3),
              ξ w₀ i * θ (.inr ⟨⟨3, by decide⟩, w₀, i, v, j'⟩)) =
              ξ w₀ ⟨0, hcap ▸ Nat.zero_lt_one⟩ := fun w₀ hw₀ hcap ↦ by
          rw [Finset.sum_eq_single ⟨0, hcap ▸ Nat.zero_lt_one⟩]
          · rcases hw₀ with rfl | rfl <;> simp [θ]
          · intro i _ hi; exact absurd (fin_one_eq_zero hcap i) hi
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [hz 0 (by decide) (by decide), h12 1 (Or.inl rfl) (by decide),
          h12 2 (Or.inr rfl) (by decide), hz 3 (by decide) (by decide),
          hz 4 (by decide) (by decide), hz 5 (by decide) (by decide), hz 6 (by decide) (by decide)]
        simp
      simpa [show (3 : Fin 7) ≠ 0 by decide] using hsum
    · simpa [show (4 : Fin 7) ≠ 0 by decide] using
        hsingle 4 3 (by decide) j' butterflyCap_in_four (by decide) (by simp [θ]) ξ
    · exfalso; fin_cases v <;> revert hpos <;> decide
    · exfalso; fin_cases v <;> revert hpos <;> decide

/-- **Strict linear network coding vs. routing gap on the butterfly network**: over `ZMod 2`,
binary linear network coding (`butterflyXORScheme`) achieves the multicast min-cut rate `2` to
`{5, 6}`, whereas every routing scheme over `ZMod 2` achieves at most multicast rate `1`. -/
theorem butterflyCap_linearCoding_strictly_beats_routing :
    multicastMinCut butterflyCap 0 ({5, 6} : Finset (Fin 7)) (by decide) = 2 ∧
      IsMulticastScheme isAcyclicCapacity_butterflyCap butterflyXORScheme
        ({5, 6} : Finset (Fin 7)) ∧
      (∃ θ : RLNCVar butterflyCap 0 2 → ZMod 2, rlncLocalScheme θ = butterflyXORScheme) ∧
      (∀ {M : ℕ} (Φ : LocalEncodingScheme butterflyCap 0 M (ZMod 2)),
        IsRoutingScheme Φ →
        IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7)) →
        M ≤ 1) :=
  ⟨multicastMinCut_butterflyCap_eq_two, isMulticastScheme_butterflyXORScheme,
    exists_rlnc_eq_butterflyXORScheme, fun _ hΦ hM ↦ butterflyCap_routing_rate_le_one hΦ hM⟩

end ButterflyRoutingGap

/-! ### Section 4: Slepian–Wolf Random-Binning Error Bound and Rate Region -/

section SlepianWolfCoding

private lemma sum_ite_map_eq {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (P : β → Prop) [DecidablePred P] :
    (∑ a : α, if P (f a) then (p a).toReal else 0) =
      ∑ b : β, if P b then (p.map f b).toReal else 0 := by
  classical
  have hterm : ∀ b : β, (if P b then (p.map f b).toReal else 0) =
      ∑ a : α, if b = f a ∧ P (f a) then (p a).toReal else 0 := fun b ↦ by
    by_cases hP : P b
    · rw [ite_eq_left hP, show p.map f b = ∑ a : α, if b = f a then p a else 0 by
          rw [PMF.map_apply, tsum_fintype],
        ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : b = f a <;> [subst ha; skip] <;> simp_all
    · rw [ite_eq_right hP]
      exact (Finset.sum_eq_zero fun a _ ↦ by
        by_cases ha : b = f a <;> [subst ha; skip] <;> simp_all).symm
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)] <;> simp +contextual

private lemma pmf_pi_map_proj {α β : Type*} [Finite α] {n : ℕ}
    (p : PMF α) (f : α → β) :
    (PMF.pi (fun _ : Fin n ↦ p)).map (fun w t ↦ f (w t)) =
      PMF.pi (fun _ : Fin n ↦ p.map f) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  ext v
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  trans ∑ w : Fin n → α, ∏ t : Fin n, if v t = f (w t) then p (w t) else 0
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : v = fun t ↦ f (w t)
    · subst h; simp [PMF.pi_apply]
    · obtain ⟨t, ht⟩ := not_forall.mp fun hall ↦ h (funext hall)
      simp only [h, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
  · rw [← Fintype.prod_sum (fun (t : Fin n) (a : α) ↦ if v t = f a then p a else 0)]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [PMF.map_apply, tsum_fintype]

/-- **Finite-blocklength Slepian–Wolf random-binning error bound**: for any correlated discrete
source `q : PMF (X × Y)`, blocklength `n ≥ 1`, bin count `M ≥ 1`, and typicality slack `δ > 0`,
there exist a deterministic bin encoder `φ : (Fin n → X) → Fin M` and side-information decoder
`d : ((Fin n → Y) × Fin M) → (Fin n → X)` whose decoding error probability is bounded above by the
sum of the Chebyshev conditional-surprisal typicality tail and `exp(n * (H(X | Y) + δ)) / M`. -/
theorem slepianWolf_randomBinning_errorBound {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (q : PMF (X × Y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : (Fin n → X) → Fin M) (d : ((Fin n → Y) × Fin M) → (Fin n → X)),
      (∑ w : Fin n → X × Y,
        if d (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) ≠ fun t ↦ (w t).1 then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) ≤
        (∑ z : X × Y,
          (q z).toReal *
            ((if (q z).toReal = 0 then 0 else
              -Real.log ((q z).toReal / (q.map Prod.snd z.2).toReal)) -
              (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2) /
          ((n : ℝ) * δ ^ 2) +
        Real.exp ((n : ℝ) *
          (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) /
          (M : ℝ) := by
  classical
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩
  obtain ⟨φ, d, herr⟩ := exists_slepianWolf_binning hn hM q hδ
  refine ⟨φ, d, ?_⟩
  have heq_err :
      (∑ w : Fin n → X × Y,
        if d (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) ≠ fun t ↦ (w t).1 then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) =
      ∑ w : Fin n → X × Y,
        if (fun t ↦ (w t).1) ≠ d (fun t ↦ (w t).2, φ (fun t ↦ (w t).1)) then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ if_congr ne_comm rfl rfl
  rw [heq_err]
  simpa only [condSurprisal_def] using herr

/-- **Two-encoder finite-blocklength Slepian–Wolf error bound**: for any correlated source
`q : PMF (X × Y)`, blocklength `n ≥ 1`, bin counts `M₁, M₂ ≥ 1`, and typicality slack `δ > 0`,
there exists a `SlepianWolfCode X Y n M₁ M₂` whose joint decoding error probability
`slepianWolfErrorProb q C` is bounded above by the two Chebyshev typicality tails plus
`exp(n * (H(X | Y) + δ)) / M₁ + exp(n * (H(Y) + δ)) / M₂`. -/
theorem exists_slepianWolfCode_randomBinning_errorBound {X Y : Type*} [Fintype X] [Fintype Y]
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (q : PMF (X × Y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : SlepianWolfCode X Y n M₁ M₂,
      slepianWolfErrorProb q C ≤
        ((∑ z : X × Y,
          (q z).toReal *
            ((if (q z).toReal = 0 then 0 else
              -Real.log ((q z).toReal / (q.map Prod.snd z.2).toReal)) -
              (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd))) ^ 2) /
          ((n : ℝ) * δ ^ 2) +
          Real.exp ((n : ℝ) *
            (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) + δ)) /
            (M₁ : ℝ)) +
        ((∑ y : Y,
          (q.map Prod.snd y).toReal *
            ((if (q.map Prod.snd y).toReal = 0 then 0 else
              -Real.log (q.map Prod.snd y).toReal) -
              pmfShannonEntropyReal (q.map Prod.snd)) ^ 2) /
          ((n : ℝ) * δ ^ 2) +
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal (q.map Prod.snd) + δ)) / (M₂ : ℝ)) := by
  classical
  have : Nonempty X := ⟨q.support_nonempty.some.1⟩
  have : Nonempty Y := ⟨q.support_nonempty.some.2⟩
  -- Step 1: Apply single-encoder random binning to `q` and its degenerate `Y`-marginal source `qY`.
  let qY : PMF (Y × Unit) := q.map fun z ↦ (z.2, ())
  obtain ⟨φ₁, d₁, herr₁⟩ := slepianWolf_randomBinning_errorBound hn hM₁ q hδ
  obtain ⟨φ₂, d₂, herr₂⟩ := slepianWolf_randomBinning_errorBound hn hM₂ qY hδ
  -- Step 2: Identify the marginal entropy, surprisal variance, and projected block error of `qY`.
  have hqY_snd : qY.map Prod.snd = PMF.pure () := by
    rw [show qY = q.map (fun z ↦ (z.2, ())) from rfl, PMF.map_comp]
    exact PMF.map_const q ()
  have hqY_fst : qY.map Prod.fst = q.map Prod.snd := by
    rw [show qY = q.map (fun z ↦ (z.2, ())) from rfl, PMF.map_comp]
    rfl
  have hqY_eq : qY = (q.map Prod.snd).map (·, ()) := by
    rw [show qY = q.map (fun z ↦ (z.2, ())) from rfl, PMF.map_comp]
    rfl
  have hqY_ent : pmfShannonEntropyReal qY = pmfShannonEntropyReal (q.map Prod.snd) := by
    rw [hqY_eq]
    exact pmfShannonEntropyReal_map_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  have hqY_snd_ent : pmfShannonEntropyReal (qY.map Prod.snd) = 0 := by
    rw [hqY_snd, pmfShannonEntropyReal_pure]
  have hvar_eq :
      (∑ z : Y × Unit,
        (qY z).toReal *
          ((if (qY z).toReal = 0 then 0 else
            -Real.log ((qY z).toReal / (qY.map Prod.snd z.2).toReal)) -
            (pmfShannonEntropyReal qY - pmfShannonEntropyReal (qY.map Prod.snd))) ^ 2) =
      ∑ y : Y,
        (q.map Prod.snd y).toReal *
          ((if (q.map Prod.snd y).toReal = 0 then 0 else
            -Real.log (q.map Prod.snd y).toReal) -
            pmfShannonEntropyReal (q.map Prod.snd)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hqY_y : qY (y, ()) = q.map Prod.snd y := by
      rw [hqY_eq, PMF.map_apply, tsum_eq_single y (fun y' hy' ↦ by simp [Ne.symm hy'])]
      simp
    simp [hqY_y, hqY_snd, hqY_ent]
  have hpi_comp :
      (PMF.pi (fun _ : Fin n ↦ q)).map (fun w t ↦ (w t).2) =
        (PMF.pi (fun _ : Fin n ↦ qY)).map (fun w t ↦ (w t).1) := by
    rw [pmf_pi_map_proj q Prod.snd, pmf_pi_map_proj qY Prod.fst, hqY_fst]
  have herr₂_q :
      (∑ w : Fin n → X × Y,
        if d₂ (fun _ ↦ (), φ₂ (fun t ↦ (w t).2)) ≠ fun t ↦ (w t).2 then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) =
      ∑ w : Fin n → Y × Unit,
        if d₂ (fun t ↦ (w t).2, φ₂ (fun t ↦ (w t).1)) ≠ fun t ↦ (w t).1 then
          (PMF.pi (fun _ : Fin n ↦ qY) w).toReal
        else 0 := by
    rw [sum_ite_map_eq (PMF.pi fun _ : Fin n ↦ q) (fun w t ↦ (w t).2)
        (fun u ↦ d₂ (fun _ ↦ (), φ₂ u) ≠ u),
      sum_ite_map_eq (PMF.pi fun _ : Fin n ↦ qY) (fun w t ↦ (w t).1)
        (fun u ↦ d₂ (fun _ ↦ (), φ₂ u) ≠ u),
      hpi_comp]
  -- Step 3: Compose the two encoders/decoders and bound the joint error via union bound.
  let C : SlepianWolfCode X Y n M₁ M₂ :=
    ⟨φ₁, φ₂, fun b ↦ let y := d₂ (fun _ ↦ (), b.2); (d₁ (y, b.1), y)⟩
  refine ⟨C, ?_⟩
  rw [slepianWolfErrorProb_def]
  have hsum_union :
      (∑ w : Fin n → X × Y,
        if C.dec (C.enc₁ (fun t ↦ (w t).1), C.enc₂ (fun t ↦ (w t).2)) ≠
          (fun t ↦ (w t).1, fun t ↦ (w t).2) then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) ≤
      (∑ w : Fin n → X × Y,
        if d₁ (fun t ↦ (w t).2, φ₁ (fun t ↦ (w t).1)) ≠ fun t ↦ (w t).1 then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0) +
      ∑ w : Fin n → X × Y,
        if d₂ (fun _ ↦ (), φ₂ (fun t ↦ (w t).2)) ≠ fun t ↦ (w t).2 then
          (PMF.pi (fun _ : Fin n ↦ q) w).toReal
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hnn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ q) w).toReal := ENNReal.toReal_nonneg
    split_ifs with hc h1 h2 h2' <;> try linarith
    push Not at h1 h2'
    exact absurd (show C.dec (C.enc₁ (fun t ↦ (w t).1), C.enc₂ (fun t ↦ (w t).2)) =
      (fun t ↦ (w t).1, fun t ↦ (w t).2) by dsimp only [C]; rw [h2', h1]) hc
  rw [← herr₂_q, hvar_eq, hqY_ent, hqY_snd_ent] at herr₂
  simp only [sub_zero] at herr₂
  linarith

/-- **Slepian–Wolf coding theorem**: a rate pair `R = (R₁, R₂)` (in nats) is achievable for a
discrete memoryless correlated source `q : PMF (X × Y)` iff `R ∈ slepianWolfRateRegion q`. -/
theorem slepianWolf_achievable_iff_mem_rateRegion {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) (R : ℝ × ℝ) :
    IsSlepianWolfAchievable q R ↔ R ∈ slepianWolfRateRegion q :=
  isSlepianWolfAchievable_iff q R

/-- **Geometry and corner-point achievability of the Slepian–Wolf rate region**:
`slepianWolfRateRegion q` is convex, upward-monotone in `(R₁, R₂)`, and both corner points
`(H(X | Y), H(Y))` and `(H(X), H(Y | X))` are achievable. -/
theorem slepianWolf_rateRegion_convex_and_upwardClosed {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) :
    Convex ℝ (slepianWolfRateRegion q) ∧
    (∀ {R R' : ℝ × ℝ}, R ∈ slepianWolfRateRegion q → R.1 ≤ R'.1 → R.2 ≤ R'.2 →
      R' ∈ slepianWolfRateRegion q) ∧
    IsSlepianWolfAchievable q
      (pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd),
        pmfShannonEntropyReal (q.map Prod.snd)) ∧
    IsSlepianWolfAchievable q
      (pmfShannonEntropyReal (q.map Prod.fst),
        pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.fst)) :=
  ⟨convex_slepianWolfRateRegion q,
    fun hR h1 h2 ↦ slepianWolfRateRegion_mono q hR h1 h2,
    (isSlepianWolfAchievable_iff q _).mpr (corner_fst_mem_slepianWolfRateRegion q),
    (isSlepianWolfAchievable_iff q _).mpr (corner_snd_mem_slepianWolfRateRegion q)⟩

/-- For independent sources `p₁.prod p₂`, the Slepian–Wolf rate region reduces to the Shannon
single-source rectangle `R₁ ≥ H(p₁)` and `R₂ ≥ H(p₂)`. -/
theorem slepianWolfRateRegion_prod_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (p₁ : PMF X) (p₂ : PMF Y) (R : ℝ × ℝ) :
    R ∈ slepianWolfRateRegion (p₁.prod p₂) ↔
      pmfShannonEntropyReal p₁ ≤ R.1 ∧ pmfShannonEntropyReal p₂ ≤ R.2 := by
  have hfst : (p₁.prod p₂).map Prod.fst = p₁ := by
    ext x
    rw [PMF.map_fst_apply_fintype]
    simp_rw [PMF.prod_apply, ← Finset.mul_sum]
    rw [show ∑ y : Y, p₂ y = 1 by simpa [tsum_fintype] using PMF.tsum_coe p₂, mul_one]
  have hsnd : (p₁.prod p₂).map Prod.snd = p₂ := by
    ext y
    rw [PMF.map_snd_apply_fintype]
    simp_rw [PMF.prod_apply, ← Finset.sum_mul]
    rw [show ∑ x : X, p₁ x = 1 by simpa [tsum_fintype] using PMF.tsum_coe p₁, one_mul]
  have hent : pmfShannonEntropyReal (p₁.prod p₂) =
      pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      Fintype.sum_prod_type]
    have hterm (x : X) (y : Y) :
        Real.negMulLog ((p₁.prod p₂) (x, y)).toReal =
          (p₂ y).toReal * Real.negMulLog (p₁ x).toReal +
            (p₁ x).toReal * Real.negMulLog (p₂ y).toReal := by
      rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm]
    calc
      ∑ x : X, ∑ y : Y,
          ((p₂ y).toReal * Real.negMulLog (p₁ x).toReal +
            (p₁ x).toReal * Real.negMulLog (p₂ y).toReal)
        = (∑ x : X, ∑ y : Y, (p₂ y).toReal * Real.negMulLog (p₁ x).toReal) +
            ∑ x : X, ∑ y : Y, (p₁ x).toReal * Real.negMulLog (p₂ y).toReal := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ x : X, (∑ y : Y, (p₂ y).toReal) * Real.negMulLog (p₁ x).toReal) +
            ∑ x : X, (p₁ x).toReal * ∑ y : Y, Real.negMulLog (p₂ y).toReal := by
            congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ x : X, Real.negMulLog (p₁ x).toReal) +
            (∑ x : X, (p₁ x).toReal) * ∑ y : Y, Real.negMulLog (p₂ y).toReal := by
            simp_rw [p₂.sum_toReal_eq_one, one_mul, ← Finset.sum_mul]
      _ = (∑ x : X, Real.negMulLog (p₁ x).toReal) + ∑ y : Y, Real.negMulLog (p₂ y).toReal := by
            rw [p₁.sum_toReal_eq_one, one_mul]
  rw [mem_slepianWolfRateRegion_iff, hfst, hsnd, hent]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2], by linarith [h1, h2]⟩⟩

/-- For identical fully correlated sources `p.map (fun x ↦ (x, x))`, the Slepian–Wolf rate region
reduces to `0 ≤ R₁`, `0 ≤ R₂`, and `H(p) ≤ R₁ + R₂`. -/
theorem slepianWolfRateRegion_diag_eq {X : Type*} [Fintype X] (p : PMF X) (R : ℝ × ℝ) :
    R ∈ slepianWolfRateRegion (p.map fun x ↦ (x, x)) ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧ pmfShannonEntropyReal p ≤ R.1 + R.2 := by
  have hfst : (p.map fun x ↦ (x, x)).map Prod.fst = p := by
    rw [PMF.map_comp]; exact PMF.map_id p
  have hsnd : (p.map fun x ↦ (x, x)).map Prod.snd = p := by
    rw [PMF.map_comp]; exact PMF.map_id p
  have hent : pmfShannonEntropyReal (p.map fun x ↦ (x, x)) = pmfShannonEntropyReal p :=
    pmfShannonEntropyReal_map_of_injective p fun _ _ h ↦ (Prod.mk.inj h).1
  rw [mem_slepianWolfRateRegion_iff, hfst, hsnd, hent, sub_self]

end SlepianWolfCoding

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pmf_bind_pair_apply {α β : Type*} (p : PMF α) (K : α → PMF β) (a : α) (b : β) :
    (p.bind fun x ↦ (K x).map fun y ↦ (x, y)) (a, b) = p a * K a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b (fun _ hb' ↦ by simp [hb'.symm])]; simp
  · intro a' ha'; rw [PMF.map_apply]
    simp [show ∀ y, ¬ (a, b) = (a', y) from fun _ h ↦ ha' (Prod.mk.inj h).1.symm]

private lemma pmf_bind_pair_map_fst {α β : Type*} (p : PMF α) (K : α → PMF β) :
    (p.bind fun x ↦ (K x).map fun y ↦ (x, y)).map Prod.fst = p := by
  rw [PMF.map_bind, show (fun x : α ↦ ((K x).map fun y ↦ (x, y)).map Prod.fst) = PMF.pure from
    funext fun x ↦ by rw [PMF.map_comp]; exact PMF.map_const (K x) x, PMF.bind_pure]

private lemma pmfShannonEntropyReal_bind_pair {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (K : α → PMF β) :
    pmfShannonEntropyReal (p.bind fun x ↦ (K x).map fun y ↦ (x, y)) =
      pmfShannonEntropyReal p + ∑ a : α, (p a).toReal * pmfShannonEntropyReal (K a) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [show ∀ (a : α) (b : β),
      Real.negMulLog ((p.bind fun x ↦ (K x).map fun y ↦ (x, y)) (a, b)).toReal =
        (K a b).toReal * Real.negMulLog (p a).toReal +
          (p a).toReal * Real.negMulLog (K a b).toReal from fun a b ↦ by
    rw [pmf_bind_pair_apply, ENNReal.toReal_mul, Real.negMulLog_mul],
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    fun a ↦ (K a).sum_toReal_eq_one, one_mul, pmfShannonEntropyReal_def]

-- Joint concrete non-vacuity and sharpness witness on the butterfly network over `ZMod 3` and
-- a correlated binary source `q : PMF (Bool × Bool)`.
example :
    ((∃ θ : RLNCVar butterflyCap 0 2 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7))) ∧
     (∀ Φ : LocalEncodingScheme butterflyCap 0 2 (ZMod 3),
      IsRoutingScheme Φ →
      ¬ IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7))) ∧
     ¬ ∃ Φ : LocalEncodingScheme butterflyCap 0 3 (ZMod 3),
      IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7))) ∧
    ∃ (q : PMF (Bool × Bool)) (R_in R_out : ℝ × ℝ),
      0 < pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) ∧
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) <
        pmfShannonEntropyReal (q.map Prod.fst) ∧
      IsSlepianWolfAchievable q R_in ∧
      R_in.1 < pmfShannonEntropyReal (q.map Prod.fst) ∧
      ¬ IsSlepianWolfAchievable q R_out := by
  have hT : ({5, 6} : Finset (Fin 7)).Nonempty := by decide
  have hsT : ∀ t ∈ ({5, 6} : Finset (Fin 7)), (0 : Fin 7) ≠ t := by decide
  have hF : ({5, 6} : Finset (Fin 7)).card < Fintype.card (ZMod 3) := by decide
  have hlin2 : ∃ θ : RLNCVar butterflyCap 0 2 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7)) := by
    rw [acyclicMulticast_linearCoding_jagatPolynomial hT hsT isAcyclicCapacity_butterflyCap hF,
      multicastMinCut_butterflyCap_eq_two]
  have hno_route2 : ∀ Φ : LocalEncodingScheme butterflyCap 0 2 (ZMod 3),
      IsRoutingScheme Φ →
      ¬ IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7)) :=
    fun _ hΦ ↦ not_isMulticastScheme_butterflyCap_of_isRoutingScheme hΦ
  have hno_3 : ¬ ∃ Φ : LocalEncodingScheme butterflyCap 0 3 (ZMod 3),
      IsMulticastScheme isAcyclicCapacity_butterflyCap Φ ({5, 6} : Finset (Fin 7)) := by
    rintro ⟨Φ, hΦ⟩
    have hle := cutSetBound_multicastRate_le_minCut hT hsT isAcyclicCapacity_butterflyCap hΦ
    rw [multicastMinCut_butterflyCap_eq_two] at hle
    omega
  have hsw : ∃ (q : PMF (Bool × Bool)) (R_in R_out : ℝ × ℝ),
      0 < pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) ∧
      pmfShannonEntropyReal q - pmfShannonEntropyReal (q.map Prod.snd) <
        pmfShannonEntropyReal (q.map Prod.fst) ∧ IsSlepianWolfAchievable q R_in ∧
      R_in.1 < pmfShannonEntropyReal (q.map Prod.fst) ∧ ¬ IsSlepianWolfAchievable q R_out := by
    let K : Bool → PMF Bool := fun x ↦ PMF.ofFintype
      (fun y ↦ if y = x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) (by
        cases x <;> (
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
    let u := PMF.uniformFintype Bool
    let q : PMF (Bool × Bool) := u.bind fun x ↦ (K x).map (x, ·)
    have hfst : q.map Prod.fst = u := pmf_bind_pair_map_fst u K
    have hsnd : q.map Prod.snd = u := by
      ext y; rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, PMF.uniformFintype_apply]
      simp only [q, pmf_bind_pair_apply, u, K, PMF.uniformFintype_apply, PMF.ofFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, ← mul_add]
      cases y <;> (simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
                   rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    have hHu : pmfShannonEntropyReal u = Real.log 2 := by
      simpa [Fintype.card_bool] using (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl
    have hHK : ∀ x, pmfShannonEntropyReal (K x) = Real.binEntropy (1 / 4 : ℝ) := fun x ↦ by
      rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      cases x <;> (simp only [K, PMF.ofFintype_apply, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num [add_comm])
    have hHq : pmfShannonEntropyReal q = Real.log 2 + Real.binEntropy (1 / 4 : ℝ) := by
      rw [show q = _ from rfl, pmfShannonEntropyReal_bind_pair, hHu]
      simp_rw [hHK, ← Finset.sum_mul, u.sum_toReal_eq_one, one_mul]
    have hbin_pos : 0 < Real.binEntropy (1 / 4 : ℝ) :=
      Real.binEntropy_pos (by norm_num) (by norm_num)
    have hbin_lt : Real.binEntropy (1 / 4 : ℝ) < Real.log 2 :=
      Real.binEntropy_lt_log_two.mpr (by norm_num)
    refine ⟨q, (Real.binEntropy (1 / 4 : ℝ), Real.log 2), (0, Real.log 2),
      by rw [hHq, hsnd, hHu]; linarith, by rw [hHq, hfst, hsnd, hHu]; linarith,
      (isSlepianWolfAchievable_iff _ _).mpr ((mem_slepianWolfRateRegion_iff _ _).mpr
        (by rw [hHq, hfst, hsnd, hHu]; exact ⟨by linarith, by linarith, by linarith⟩)),
      by rw [hfst, hHu]; exact hbin_lt, fun h ↦ by
        have := ((mem_slepianWolfRateRegion_iff _ _).mp ((isSlepianWolfAchievable_iff _ _).mp h)).1
        rw [hHq, hsnd, hHu] at this; linarith⟩
  exact ⟨⟨hlin2, hno_route2, hno_3⟩, hsw⟩

end Witnesses

end PaperLib.InformationTheory.NetworkInformation

end
