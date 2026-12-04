module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BowenCodingBridge
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiamondFiberBound
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowAdaptedMetric
import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovCells
import PaperLib.Dynamics.HyperbolicMarkovCoding.PrimitiveReduction
import PaperLib.Dynamics.HyperbolicMarkovCoding.SymbolicCoding

/-!
# Irreducibility, Surjectivity, and Bowen's Markov Suspension Coding Theorem

Completes Bowen's Markov suspension coding theorem on any hyperbolic flow basic set `Λ`:

1. **Irreducibility and surjectivity** (`isIrreducible_markov_trans`,
   `image_specialPhaseSpace_symFlowProj`): forward topological transitivity on local flow tubes over
   open Markov rectangles yields irreducibility of `ℳ.trans`, while compactness of the closed
   suspension slab and density of full-orbit core points yield surjectivity onto `Λ`.
2. **Assembly** (`bowen_markovSuspensionCoding_proof`): combines the symbolic coding of
   `SymbolicCoding.lean`, the uniform fiber bound of `DiamondFiberBound.lean`, the Frobenius
   cyclic-class primitive reduction of `PrimitiveReduction.lean`, and the measure-theoretic lift of
   `MeasureLifting.lean` to prove `IsBowenMarkovCoding` under standard Lean axioms.
-/

open Bundle Filter Manifold Metric Set Topology
open PaperLib.Dynamics
open scoped BigOperators Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Irreducibility and Surjectivity of the Symbolic Suspension Coding -/

section IrreducibilityAndSurjectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

private lemma core_itinerary (ℳ : BowenMarkovPartition 𝒟) {x : M}
    (hxS : x ∈ ℳ.secSet) (hcore : ∀ t : ℝ, φ t x ∉ ℳ.badSet) :
    ∃ w : TwoSidedMarkovSpace ℳ.trans,
      (∀ j : ℤ, ℳ.retIter j x ∈ ℳ.openRect (w.1 j)) ∧
      (∀ N : ℕ, x ∈ ℳ.openCyl w N) ∧
      x = ℳ.symProj w ∧ ℳ.retTime x = ℳ.symRoof w := by
  have hmem_open : ∀ j : ℤ, ∃ a : Fin ℳ.count, ℳ.retIter j x ∈ ℳ.openRect a := by
    intro j
    have hjS := ℳ.retIter_mem_secSet hxS j
    have hj_nb : ℳ.retIter j x ∉ ℳ.badSet := by
      rw [← ℳ.flow_retOrbTime hxS j]; exact hcore _
    have hj_ou : ℳ.retIter j x ∈ ℳ.openUnion := by
      rw [← ℳ.secSet_diff_badSet]; exact ⟨hjS, hj_nb⟩
    rw [ℳ.openUnion_eq] at hj_ou
    exact Set.mem_iUnion.mp hj_ou
  let wSeq : ℤ → Fin ℳ.count := fun j ↦ Classical.choose (hmem_open j)
  have hwSeq : ∀ j : ℤ, ℳ.retIter j x ∈ ℳ.openRect (wSeq j) :=
    fun j ↦ Classical.choose_spec (hmem_open j)
  have hw_adm : ∀ j : ℤ, ℳ.trans (wSeq j) (wSeq (j + 1)) := fun j ↦ by
    rw [ℳ.trans_iff]
    refine ⟨ℳ.retIter j x, hwSeq j, ?_⟩
    rw [← BowenMarkovPartition.retMap_eq, ← ℳ.retIter_succ hxS j]
    exact hwSeq (j + 1)
  let w : TwoSidedMarkovSpace ℳ.trans := ⟨wSeq, hw_adm⟩
  have hcyl : ∀ N : ℕ, x ∈ ℳ.openCyl w N := fun N ↦
    ⟨hxS, fun j _ ↦ hwSeq j⟩
  have heq := ℳ.symProj_and_symRoof_eq_of_openCyl_all hcyl
  exact ⟨w, hwSeq, hcyl, heq.1, heq.2⟩

private lemma retOrbTime_nat_ge (ℳ : BowenMarkovPartition 𝒟) {x : M}
    (hxS : x ∈ ℳ.secSet) (n : ℕ) : (n : ℝ) * 𝒟.τD ≤ ℳ.retOrbTime x (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := (ℳ.retOrbTime_step_mem hxS (n : ℤ)).1
    push_cast at hstep ⊢
    linarith

private lemma openRect_flowTube_open (ℳ : BowenMarkovPartition 𝒟) (a : Fin ℳ.count) :
    ∃ W : Set M, IsOpen W ∧
      (⋃ s ∈ Set.Ioo (-(𝒟.τD / 4)) (𝒟.τD / 4), (fun y ↦ φ s y) '' ℳ.openRect a) =
        W ∩ Λ := by
  let k := ℳ.diskOf a
  obtain ⟨U, hUo, hUeq⟩ := ℳ.openRect_isOpen_in_disk a
  have hrect_eq :
      U ∩ transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / 2) ∩ Λ =
        ℳ.openRect a := by
    ext x; constructor
    · rintro ⟨⟨hxU, hxT⟩, hxΛ⟩
      rw [hUeq]
      refine ⟨hxU, ?_, hxΛ⟩
      obtain ⟨v, ⟨hv0, hvn⟩, rfl⟩ := hxT
      exact ⟨v, ⟨hv0, hvn.le.trans (by linarith [𝒟.rad_pos k])⟩, rfl⟩
    · intro hx
      have hxU : x ∈ U := (hUeq ▸ hx).1
      have hxM := ℳ.openRect_subset_mid a hx
      exact ⟨⟨hxU, midDisk_subset_halfOpen 𝒟 k hxM.1⟩, hxM.2⟩
  have hρ : 𝒟.rad k / 2 ≤ P.rBox / (4 * max P.BCh 1) :=
    (by linarith [𝒟.rad_pos k] : 𝒟.rad k / 2 ≤ 𝒟.rad k).trans (𝒟.rad_le_rBox k)
  have hε : 𝒟.τD / 4 ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) := by
    have h1 : 𝒟.τD / 4 ≤ 𝒟.α := by linarith [𝒟.τD_le, 𝒟.α_pos]
    exact h1.trans (𝒟.α_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [← hrect_eq]
  exact isOpen_flowTube_in_Lambda P (𝒟.center_mem k) (𝒟.chart_cover k) hρ hε hUo

private lemma isIrreducible_markov_trans (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    (ℳ : BowenMarkovPartition 𝒟) :
    (Matrix.transitionMatrix ℝ ℳ.trans).IsIrreducible := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ ℳ.trans)]
  intro a b
  obtain ⟨Wa, hWao, hWa_eq⟩ := openRect_flowTube_open ℳ a
  obtain ⟨Wb, hWbo, hWb_eq⟩ := openRect_flowTube_open ℳ b
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(𝒟.τD / 4)) (𝒟.τD / 4) :=
    ⟨by linarith [𝒟.τD_pos], by linarith [𝒟.τD_pos]⟩
  have hWa_ne : (Wa ∩ Λ).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := ℳ.openRect_nonempty a
    rw [← hWa_eq]
    exact ⟨x₀, Set.mem_iUnion₂.mpr ⟨0, h0_mem, x₀, hx₀, h.1.zero_apply x₀⟩⟩
  have hWb_ne : (Wb ∩ Λ).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := ℳ.openRect_nonempty b
    rw [← hWb_eq]
    exact ⟨x₀, Set.mem_iUnion₂.mpr ⟨0, h0_mem, x₀, hx₀, h.1.zero_apply x₀⟩⟩
  obtain ⟨t, ht_ge, _, ⟨z, ⟨hzWa, hzΛ⟩, rfl⟩, hφzWb, _⟩ :=
    hΛ.forward_transitive hWao hWbo hWa_ne hWb_ne 𝒟.τD
  let W : Set M := Wa ∩ (⇑(φ t)) ⁻¹' Wb
  have hWo : IsOpen W := hWao.inter (hWbo.preimage (φ t).continuous)
  have hW_sub_open : IsOpen ((Subtype.val : Λ → M) ⁻¹' W) :=
    hWo.preimage continuous_subtype_val
  have hW_sub_ne : ((Subtype.val : Λ → M) ⁻¹' W).Nonempty := ⟨⟨z, hzΛ⟩, hzWa, hφzWb⟩
  obtain ⟨⟨y, hyΛ⟩, hyW, hy_core⟩ :=
    ℳ.dense_full_orbit_core.inter_open_nonempty _ hW_sub_open hW_sub_ne
  have hy_tube_a : y ∈ ⋃ s ∈ Set.Ioo (-(𝒟.τD / 4)) (𝒟.τD / 4),
      (fun u ↦ φ s u) '' ℳ.openRect a := hWa_eq ▸ ⟨hyW.1, hyΛ⟩
  have hφy_tube_b : φ t y ∈ ⋃ s ∈ Set.Ioo (-(𝒟.τD / 4)) (𝒟.τD / 4),
      (fun u ↦ φ s u) '' ℳ.openRect b := hWb_eq ▸ ⟨hyW.2, h.mem_of_flow t hyΛ⟩
  obtain ⟨sa, hsa, x, hxa, hsax⟩ := Set.mem_iUnion₂.mp hy_tube_a
  obtain ⟨sb, hsb, x', hx'b, hsbx'⟩ := Set.mem_iUnion₂.mp hφy_tube_b
  dsimp only at hsax hsbx'
  let T : ℝ := t + sa - sb
  have hT_pos : 0 < T := by dsimp only [T]; linarith [hsa.1, hsb.2, 𝒟.τD_pos]
  have hφTx : φ T x = x' := by
    have h1 : φ (t + sa) x = φ sb x' := by rw [h.1.add_apply, hsax, hsbx']
    have h2 := congrArg (φ (-sb)) h1
    rw [← h.1.add_apply, ← h.1.add_apply, neg_add_cancel, h.1.zero_apply] at h2
    simpa only [T, sub_eq_add_neg, add_comm (-sb)] using h2
  have hxS : x ∈ ℳ.secSet := ℳ.openRect_subset_secSet a hxa
  have hx_core : ∀ s : ℝ, φ s x ∉ ℳ.badSet := fun s ↦ by
    have heq : φ s x = φ (s - sa) y := by
      rw [← hsax, ← h.1.add_apply, sub_add_cancel]
    rw [heq]; exact hy_core (s - sa)
  obtain ⟨w, hw_rect, _, _, _⟩ := core_itinerary ℳ hxS hx_core
  have hex_n : ∃ n : ℕ, T ≤ ℳ.retOrbTime x (n : ℤ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T / 𝒟.τD)
    refine ⟨n, ?_⟩
    have h1 : T < (n : ℝ) * 𝒟.τD := (div_lt_iff₀ 𝒟.τD_pos).mp hn
    exact h1.le.trans (retOrbTime_nat_ge ℳ hxS n)
  let n : ℕ := Nat.find hex_n
  have hn_ge : T ≤ ℳ.retOrbTime x (n : ℤ) := Nat.find_spec hex_n
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, Nat.cast_zero, ℳ.retOrbTime_zero] at hn_ge
    linarith
  have hT_eq : T = ℳ.retOrbTime x (n : ℤ) := by
    by_contra hne
    have hlt : T < ℳ.retOrbTime x (n : ℤ) := lt_of_le_of_ne hn_ge hne
    let m : ℕ := n - 1
    have hnm : n = m + 1 := (Nat.sub_add_cancel hn_pos).symm
    have hm_lt : ℳ.retOrbTime x (m : ℤ) < T :=
      lt_of_not_ge (Nat.find_min hex_n (by omega : m < n))
    have hsucc : ℳ.retOrbTime x (n : ℤ) =
        ℳ.retOrbTime x (m : ℤ) + ℳ.retTime (ℳ.retIter (m : ℤ) x) := by
      rw [hnm, Nat.cast_add, Nat.cast_one, ℳ.retOrbTime_succ]
    let s : ℝ := T - ℳ.retOrbTime x (m : ℤ)
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) (ℳ.retTime (ℳ.retIter (m : ℤ) x)) :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hφs : φ s (ℳ.retIter (m : ℤ) x) ∈ ℳ.secSet := by
      rw [← ℳ.flow_retOrbTime hxS (m : ℤ), ← h.1.add_apply,
        show s + ℳ.retOrbTime x (m : ℤ) = T by dsimp only [s]; ring, hφTx]
      exact ℳ.openRect_subset_secSet b hx'b
    exact (ℳ.retTime_spec (ℳ.retIter_mem_secSet hxS (m : ℤ))).2.2 s hs_ioo hφs
  have hwa : w.1 0 = a := by
    by_contra hne
    have h0 : x ∈ ℳ.openRect (w.1 0) := by simpa using hw_rect 0
    exact Set.disjoint_left.mp (ℳ.openRect_pairwise_disjoint _ _ hne) h0 hxa
  have hwb : w.1 (n : ℤ) = b := by
    by_contra hne
    have hn_it : ℳ.retIter (n : ℤ) x = x' := by
      rw [← ℳ.flow_retOrbTime hxS (n : ℤ), ← hT_eq, hφTx]
    exact Set.disjoint_left.mp (ℳ.openRect_pairwise_disjoint _ _ hne)
      (hn_it ▸ hw_rect (n : ℤ)) hx'b
  let v : Fin (n + 1) → Fin ℳ.count := fun i ↦ w.1 (i.1 : ℤ)
  have hv_word : IsMarkovWord ℳ.trans v := fun i ↦ by
    dsimp only [v]
    simpa [Nat.cast_add, Nat.cast_one] using twoSidedMarkovSpace_step w (i.1 : ℤ)
  have hv0 : v 0 = a := by simpa [v] using hwa
  have hvn : v (Fin.last n) = b := by simpa [v] using hwb
  refine ⟨n, hn_pos, ?_⟩
  have hcast : (((Matrix.transitionMatrix ℕ ℳ.trans ^ n) a b : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ ℳ.trans ^ n) a b := by
    have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ ℳ.trans ^ n) =
        Matrix.transitionMatrix ℝ ℳ.trans ^ n := by
      rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
    exact congrFun (congrFun hmap a) b
  rw [← hcast, pow_transitionMatrix_nat_apply_eq_card, Nat.cast_pos]
  have _ : Nonempty {u : Fin (n + 1) → Fin ℳ.count |
      IsMarkovWord ℳ.trans u ∧ u 0 = a ∧ u (Fin.last n) = b} :=
    ⟨⟨v, hv_word, hv0, hvn⟩⟩
  exact Nat.card_pos

private lemma nonempty_twoSidedMarkovSpace_trans (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    (ℳ : BowenMarkovPartition 𝒟) : Nonempty (TwoSidedMarkovSpace ℳ.trans) := by
  let a₀ : Fin ℳ.count := ⟨0, bowenMarkovPartition_count_pos ℳ hΛ.2.2.1.1⟩
  obtain ⟨x₀, hx₀⟩ := ℳ.openRect_nonempty a₀
  obtain ⟨x, ⟨_, hx_rect⟩, hx_core⟩ :=
    ℳ.exists_core_mem_of_open_in_openRect isOpen_univ ⟨x₀, trivial, hx₀⟩
  obtain ⟨w, _, _, _, _⟩ := core_itinerary ℳ (ℳ.openRect_subset_secSet a₀ hx_rect) hx_core
  exact ⟨w⟩

private lemma image_specialPhaseSpace_symFlowProj (ℳ : BowenMarkovPartition 𝒟) :
    ℳ.symFlowProj '' specialPhaseSpace ℳ.symRoof = Λ := by
  let Scl : Set (TwoSidedMarkovSpace ℳ.trans × ℝ) :=
    {p | 0 ≤ p.2 ∧ p.2 ≤ ℳ.symRoof p.1}
  have him_eq : ℳ.symFlowProj '' specialPhaseSpace ℳ.symRoof = ℳ.symFlowProj '' Scl := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩
    · rintro ⟨⟨w, s⟩, ⟨hs0, hsle⟩, rfl⟩
      rcases lt_or_eq_of_le hsle with hlt | heq
      · exact ⟨(w, s), ⟨hs0, hlt⟩, rfl⟩
      · refine ⟨(twoSidedMarkovShift ℳ.trans w, 0),
          ⟨le_rfl, 𝒟.τD_pos.trans_le (ℳ.symRoof_bounds _).1⟩, ?_⟩
        dsimp only at heq
        rw [heq, ℳ.symFlowProj_apply, ℳ.symFlowProj_apply, h.1.zero_apply,
          ℳ.flow_symRoof_symProj]
  have hScl_closed : IsClosed Scl :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (ℳ.continuous_symRoof.comp continuous_fst))
  have hScl_sub : Scl ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) (3 * 𝒟.α / 8) := fun p hp ↦
    ⟨trivial, hp.1, hp.2.trans (ℳ.symRoof_bounds p.1).2⟩
  have hScl_compact : IsCompact Scl :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hScl_closed hScl_sub
  have him_closed : IsClosed (ℳ.symFlowProj '' Scl) :=
    (hScl_compact.image ℳ.continuous_symFlowProj).isClosed
  have hcore_mem : ∀ y ∈ Λ, (∀ t : ℝ, φ t y ∉ ℳ.badSet) →
      y ∈ ℳ.symFlowProj '' specialPhaseSpace ℳ.symRoof := by
    intro y hy hcore
    obtain ⟨t₁, ht₁, hhit⟩ := 𝒟.exists_backward_hit_coreOpen hy
    let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | φ (-t) y ∈ ℳ.secSet}
    have hA_closed : IsClosed A :=
      isClosed_Icc.inter (ℳ.isCompact_secSet.isClosed.preimage
        (h.1.contMDiff.continuous.comp (continuous_neg.prodMk continuous_const)))
    have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hA_ne : A.Nonempty := ⟨t₁, ⟨by linarith [ht₁.1, 𝒟.α_pos], le_rfl⟩,
      ℳ.coreOpen_subset_secSet hhit⟩
    let s : ℝ := sInf A
    have hsA : s ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    let x : M := φ (-s) y
    have hxS : x ∈ ℳ.secSet := hsA.2
    have hx_core : ∀ t : ℝ, φ t x ∉ ℳ.badSet := fun t ↦ by
      have heq : φ t x = φ (t - s) y := by
        dsimp only [x]; rw [← h.1.add_apply, sub_eq_add_neg]
      rw [heq]; exact hcore (t - s)
    have hs_lt : s < ℳ.retTime x := by
      by_contra hge
      have hle : ℳ.retTime x ≤ s := le_of_not_gt hge
      have hsp := ℳ.retTime_spec hxS
      let u : ℝ := s - ℳ.retTime x
      have hu_lt : u < s := by dsimp only [u]; linarith [hsp.1.1, 𝒟.τD_pos]
      have huA : u ∈ A := by
        refine ⟨⟨by dsimp only [u]; linarith, by linarith [hsA.1.2]⟩, ?_⟩
        have heq : φ (-u) y = ℳ.retMap x := by
          rw [BowenMarkovPartition.retMap_eq, firstRetMap_eq, ← BowenMarkovPartition.retTime_eq]
          dsimp only [u, x]
          rw [← h.1.add_apply, show -(s - ℳ.retTime x) = ℳ.retTime x + -s by ring]
        rw [heq]; exact hsp.2.1
      have hle_u : s ≤ u := csInf_le hA_bdd huA
      linarith
    obtain ⟨w, _, _, hxw, htw⟩ := core_itinerary ℳ hxS hx_core
    refine ⟨(w, s), ⟨hsA.1.1, htw ▸ hs_lt⟩, ?_⟩
    rw [ℳ.symFlowProj_apply, ← hxw]
    dsimp only [x]
    rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, _, rfl⟩; exact ℳ.symFlowProj_mem_Lambda p
  · intro y hy
    rw [him_eq]
    have hcl : y ∈ closure (ℳ.symFlowProj '' Scl) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hU_open : IsOpen ((Subtype.val : Λ → M) ⁻¹' Metric.ball y ε) :=
        Metric.isOpen_ball.preimage continuous_subtype_val
      have hU_ne : ((Subtype.val : Λ → M) ⁻¹' Metric.ball y ε).Nonempty :=
        ⟨⟨y, hy⟩, Metric.mem_ball_self hε⟩
      obtain ⟨⟨z, hzΛ⟩, hz_ball, hz_core⟩ :=
        ℳ.dense_full_orbit_core.inter_open_nonempty _ hU_open hU_ne
      exact ⟨z, him_eq ▸ hcore_mem z hzΛ hz_core, by rwa [dist_comm]⟩
    exact him_closed.closure_eq ▸ hcl

end IrreducibilityAndSurjectivity

/-! ### 2. Assembly of Bowen's Markov Suspension Coding Theorem -/

section MainTheorem

/-- Pure-proof under standard Lean axioms of Bowen's Markov Suspension Coding Theorem for any
hyperbolic flow basic set. -/
public theorem bowen_markovSuspensionCoding_proof.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] {r : ℕ∞ω}
    {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hgRiem : gRiem.InducesRiemannianDistance)
    {Λ : Set M} (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (roof : TwoSidedMarkovSpace T → ℝ)
      (τMin τMax ρ₀ Cπ Lf : ℝ) (K : ℕ) (proj : TwoSidedMarkovSpace T × ℝ → M),
      IsBowenMarkovCoding (fun t x ↦ φ t x) Λ T roof τMin τMax ρ₀ Cπ Lf K proj := by
  obtain ⟨Es, Eu, C, lam, h⟩ := hΛ.1
  obtain ⟨𝒜⟩ := exists_flowAtlas gRiem hgRiem h.2.1 hΛ.2.2.1.1
  obtain ⟨P⟩ := exists_flowShadowing_params hΛ h 𝒜 zero_lt_one le_rfl
  obtain ⟨B⟩ := exists_flowBracket_params P
  obtain ⟨𝒟⟩ := exists_crossSectionFamily B
  obtain ⟨ℳ⟩ := exists_bowenMarkovPartition hΛ 𝒟
  obtain ⟨hK_pos, hfib⟩ := fiber_encard_le_symFlowProj ℳ hΛ.2.2.1.1
  let K : ℕ := ((⌊(3 * 𝒟.α / 8) / 𝒟.τD⌋₊ + 1) * ℳ.count) ^ 2
  let hirr : IrreducibleBowenCoding (fun t x ↦ φ t x) Λ ℳ.trans ℳ.symRoof
      𝒟.τD (3 * 𝒟.α / 8) (bowenSepRatio 𝒟) (bowenSepConst P) B.Lsp K ℳ.symFlowProj := {
    isIrreducible := isIrreducible_markov_trans hΛ ℳ
    nonempty := nonempty_twoSidedMarkovSpace_trans hΛ ℳ
    τMin_pos := 𝒟.τD_pos
    τMin_le_τMax := 𝒟.τD_le.trans (by linarith [𝒟.α_pos])
    roof_bounds := ℳ.symRoof_bounds
    ρ₀_pos := bowenSepRatio_pos 𝒟
    ρ₀_lt_one := bowenSepRatio_lt_one 𝒟
    isTwoSidedHolder_roof := ℳ.isTwoSidedHolder_symRoof
    continuous_proj := ℳ.continuous_symFlowProj
    image_specialPhaseSpace := image_specialPhaseSpace_symFlowProj ℳ
    K_pos := hK_pos
    fiber_encard_le := hfib
    semiconj_specialSemiflow := fun _ _ _ _ ↦ ℳ.semiconj_specialSemiflow_symFlowProj
    proj_eq_flow := fun w s _ ↦ by
      rw [ℳ.symFlowProj_apply, ℳ.symFlowProj_apply, h.1.zero_apply]
    Cπ_pos := bowenSepConst_pos P
    dist_proj_zero_le := fun n w₁ w₂ hagree ↦ by
      rw [ℳ.symFlowProj_apply, ℳ.symFlowProj_apply, h.1.zero_apply, h.1.zero_apply]
      exact ℳ.dist_symProj_le n w₁ w₂ hagree
    Lf_pos := B.Lsp_pos
    dist_flow_le := fun s hs x hx y hy ↦
      B.flow_space_lip s ⟨by linarith [hs.1], hs.2.trans (three_alpha_div_eight_le_one 𝒟)⟩
        x hx y hy
  }
  obtain ⟨m, T, roof, τMin, τMax, ρ₀, Cπ, Lf, K', proj, hgeom⟩ :=
    exists_primitive_geometricBowenCoding_of_irreducible hirr
      h.1.contMDiff.continuous h.1.zero_apply h.1.add_apply
  exact ⟨m, T, roof, τMin, τMax, ρ₀, Cπ, Lf, K', proj,
    isBowenMarkovCoding_of_geometric hgeom (fun t ↦ (φ t).continuous)
      h.1.zero_apply h.1.add_apply⟩

end MainTheorem

end Dynamics
