/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.MaximalArcs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Order.Basic

/-!
# Compact $C^1$ Trichotomy Sets Are Finite $C^1$ Curve Networks

Standard Lean axioms topological and differential-geometric proof that every compact planar set `K ⊆
ℂ`
whose points satisfy the local $C^1$ trichotomy (every `x ∈ K` is a $C^1$ regular arc point,
a $C^1$ loose end, or a $C^1$ triple junction) decomposes as a finite $C^1$ curve network
(`MeasureTheory.IsMSC1Network K`).

## Proof outline

1. **Isolated singularities and global arc-length bound**: singular points
   `V = {x ∈ K | ¬ IsC1RegularArcPoint K x}` are closed and discrete in compact `K`, hence finite.
   By `MeasureTheory.exists_unitSpeed_compact_length_bound`, every injective unit-speed $C^1$
   curve in `M = K \ V` has parameter length bounded by a finite constant `Ltot`.
2. **Vertex germ pairing**: the finitely many local half-arc germs leaving `V` extend maximally in
   `M` via `MeasureTheory.exists_maximal_unitSpeed` and pair via a fixed-point-free involution
   `opp`, yielding finitely many $C^1$ arcs `γ i : [0, 1] → ℂ` with nonvanishing derivative whose
   endpoints lie in `V` and such that every triple junction has incidence degree `3 ≥ 2`.
3. **Remaining closed Jordan loops**: the union `K₀` of `V` and the finite arc family is clopen in
   `K`, so compact `K \ K₀ ⊆ M` is covered by finitely many periodic $C^1$ Jordan curves `L j`
   produced by `MeasureTheory.periodic_jordanCurve_of_noninj`.

## Main declarations

- `MeasureTheory.isMSC1Network_of_isCompact_c1_trichotomy`: main compactness theorem deriving
  `MeasureTheory.IsMSC1Network K` from `IsCompact K` and pointwise $C^1$ trichotomy.
- `MeasureTheory.isMSC1Network_unitSegment_via_compact_trichotomy`,
  `MeasureTheory.isMSC1Network_unitSphere_via_compact_trichotomy`: standard Lean axioms positive
  witnesses on
  the unit segment and unit circle.
-/

public section

namespace MeasureTheory

open Filter Metric Set Topology

/-! ### Private helpers for the compact $C^1$ trichotomy decomposition -/

private noncomputable def germDeg (K : Set ℂ) (v : ℂ) : ℕ :=
  let _ := Classical.propDecidable (IsC1LooseEnd K v)
  if IsC1LooseEnd K v then 1 else 3

private abbrev Germ (K : Set ℂ) (V : Finset ℂ) :=
  Σ v : V, Fin (germDeg K v.1)

private noncomputable def glueGermArc {M : Set ℂ} {v₁ v₂ : ℂ}
    (h₁ : LocalHalfArc M v₁) (h₂ : LocalHalfArc M v₂) (Φ : ℝ → ℂ) (a b : ℝ) (t : ℝ) : ℂ :=
  let ℓ := b - a
  if t ≤ 0 then h₁.η (ℓ * t)
  else if t < 1 then Φ (a + ℓ * t)
  else h₂.η (ℓ * (1 - t))

private lemma exists_finite_singular_vertices {K : Set ℂ} (hKcomp : IsCompact K)
    (htri : ∀ x ∈ K, IsC1RegularArcPoint K x ∨ IsC1LooseEnd K x ∨ IsC1TripleJunction K x) :
    let Vset : Set ℂ := {x ∈ K | ¬ IsC1RegularArcPoint K x}
    let M : Set ℂ := K \ Vset
    (∀ x ∈ M, IsC1RegularArcPoint K x) ∧
    (∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M) ∧
    (∀ v ∈ Vset, ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M) ∧
    Vset.Finite := by
  classical
  dsimp only
  set Vset : Set ℂ := {x ∈ K | ¬ IsC1RegularArcPoint K x}
  set M : Set ℂ := K \ Vset
  have hregM : ∀ x ∈ M, IsC1RegularArcPoint K x := fun x ⟨hxK, hxV⟩ ↦
    by_contra fun hnr ↦ hxV ⟨hxK, hnr⟩
  have hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M := fun x hxM ↦ by
    obtain ⟨r₁, hr₁, hball⟩ := (hregM x hxM).exists_ball_isC1RegularArcPoint
    exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
  have hVpunc : ∀ v ∈ Vset, ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M := fun v ⟨hvK, hvnr⟩ ↦ by
    rcases (htri v hvK).resolve_left hvnr with hloose | htrip
    · obtain ⟨r₁, hr₁, hball⟩ := hloose.exists_punctured_ball_isC1RegularArcPoint
      exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
    · obtain ⟨r₁, hr₁, hball⟩ := htrip.exists_punctured_ball_isC1RegularArcPoint
      exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
  have hVcl : IsClosed Vset := by
    rw [← isOpen_compl_iff]
    refine Metric.isOpen_iff.2 fun z hz ↦ ?_
    by_cases hzK : z ∈ K
    · obtain ⟨r₁, hr₁, hball⟩ := hopenM z ⟨hzK, hz⟩
      exact ⟨r₁, hr₁, fun w hwb hwV ↦ (hball ⟨hwV.1, hwb⟩).2 hwV⟩
    · obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hKcomp.isClosed.isOpen_compl z hzK
      exact ⟨r₁, hr₁, fun w hwb hwV ↦ hball hwb hwV.1⟩
  refine ⟨hregM, hopenM, hVpunc, ?_⟩
  choose rv hrv_pos hrv_punc using fun v : Vset ↦ hVpunc v.1 v.2
  obtain ⟨F, hFcov⟩ := (hKcomp.of_isClosed_subset hVcl fun _ h ↦ h.1).elim_finite_subcover
    (fun v : Vset ↦ ball v.1 (rv v)) (fun _ ↦ isOpen_ball)
    fun v hv ↦ mem_iUnion.2 ⟨⟨v, hv⟩, mem_ball_self (hrv_pos ⟨v, hv⟩)⟩
  refine (F.image Subtype.val).finite_toSet.subset fun z hzV ↦ ?_
  obtain ⟨_, ⟨v, rfl⟩, ⟨_, ⟨hvF, rfl⟩, hzb⟩⟩ := hFcov hzV
  have hzv : z = v.1 := by
    by_contra hne; exact (hrv_punc v ⟨⟨hzV.1, hzb⟩, hne⟩).2 hzV
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, hvF, hzv.symm⟩)

private lemma exists_vertex_germ_charts {K M : Set ℂ} {V : Finset ℂ}
    (htri : ∀ x ∈ K, IsC1RegularArcPoint K x ∨ IsC1LooseEnd K x ∨ IsC1TripleJunction K x)
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hVpunc : ∀ v ∈ K, ¬ IsC1RegularArcPoint K v → ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M)
    (v : V) :
    ∃ r > 0, ∃ r' > 0, r' ≤ r ∧ ∃ H : Fin (germDeg K v.1) → LocalHalfArc M v.1,
      (∀ i j, i ≠ j → Disjoint ((H i).η '' Ioc 0 (H i).L) ((H j).η '' Ioc 0 (H j).L)) ∧
      K ∩ ball v.1 r ⊆ ⋃ i, (H i).η '' Ico 0 (H i).L ∧
      ∀ i, (H i).η (H i).L ∉ ball v.1 r' := by
  classical
  have hvV := (hVmem v.1).1 v.2
  have hbase : ∃ r > 0, ∃ H : Fin (germDeg K v.1) → LocalHalfArc M v.1,
      (∀ i j, i ≠ j → Disjoint ((H i).η '' Ioc 0 (H i).L) ((H j).η '' Ioc 0 (H j).L)) ∧
      K ∩ ball v.1 r ⊆ ⋃ i, (H i).η '' Ico 0 (H i).L := by
    by_cases hloose : IsC1LooseEnd K v.1
    · obtain ⟨r, hr, h, hloc⟩ := exists_localHalfArc_of_looseEnd hloose (hVpunc v.1 hvV.1 hvV.2)
      have hdeg : germDeg K v.1 = 1 := by simp [germDeg, hloose]
      refine ⟨r, hr, fun _ ↦ h, fun i j hij ↦ False.elim (hij (Fin.ext (by omega))),
        fun z hz ↦ mem_iUnion.2 ⟨⟨0, by omega⟩, hloc hz⟩⟩
    · have htrip : IsC1TripleJunction K v.1 :=
        ((htri v.1 hvV.1).resolve_left hvV.2).resolve_left hloose
      obtain ⟨r, hr, h, hdisj, hloc⟩ :=
        exists_localHalfArc_of_tripleJunction htrip (hVpunc v.1 hvV.1 hvV.2)
      have hdeg : germDeg K v.1 = 3 := by simp [germDeg, hloose]
      let cast3 : Fin (germDeg K v.1) ≃ Fin 3 := finCongr hdeg
      refine ⟨r, hr, fun i ↦ h (cast3 i), fun i j hij ↦ hdisj _ _ (cast3.injective.ne hij),
        fun z hz ↦ ?_⟩
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hloc hz
      exact mem_iUnion.2 ⟨cast3.symm j, by simpa using hj⟩
  obtain ⟨r, hr, H, hdisj, hloc⟩ := hbase
  let Far : Set ℂ := (Finset.univ.image fun i : Fin (germDeg K v.1) ↦ (H i).η (H i).L : Set ℂ)
  have hFcl : IsClosed Far := (Finset.finite_toSet _).isClosed
  have hnot : v.1 ∉ Far := by
    simp only [Far, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hEq
    have := (H i).hinj ⟨(H i).hL.le, le_rfl⟩ ⟨le_rfl, (H i).hL.le⟩ (hEq.trans (H i).h0.symm)
    linarith [(H i).hL]
  obtain ⟨r₁, hr₁, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) v.1 ⟨mem_ball_self hr, hnot⟩
  refine ⟨r, hr, min r₁ r, lt_min hr₁ hr, min_le_right _ _, H, hdisj, hloc, fun i hmem ↦
    (hball (ball_subset_ball (min_le_left _ _) hmem)).2
      (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))⟩

private lemma germ_tail_branch {K M : Set ℂ} {V : Finset ℂ}
    (hMsub : M ⊆ K) {wV : V} {rV rV' : ℝ}
    {HV : Fin (germDeg K wV.1) → LocalHalfArc M wV.1}
    (hrV'_pos : 0 < rV') (hrV'_le : rV' ≤ rV)
    (hHV_disj : ∀ i j, i ≠ j → Disjoint ((HV i).η '' Ioc 0 (HV i).L) ((HV j).η '' Ioc 0 (HV j).L))
    (hHV_loc : K ∩ ball wV.1 rV ⊆ ⋃ i, (HV i).η '' Ico 0 (HV i).L)
    (hrV'_far : ∀ i, (HV i).η (HV i).L ∉ ball wV.1 rV')
    {a b : ℝ} {Φ : ℝ → ℂ} (hab : a < b) (hC1 : ContDiffOn ℝ 1 Φ (Ioo a b))
    (hM : ∀ t ∈ Ioo a b, Φ t ∈ M) (hwM : wV.1 ∉ M)
    (hwtend : Tendsto Φ (𝓝[<] b) (𝓝 wV.1)) :
    ∃ ε > 0, Ioo (b - ε) b ⊆ Ioo a b ∧ ∃ i₀ : Fin (germDeg K wV.1),
      ∀ t ∈ Ioo (b - ε) b, Φ t ∈ (HV i₀).η '' Ioo 0 (HV i₀).L := by
  classical
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhdsWithin_iff.1
    (hwtend.eventually (ball_mem_nhds wV.1 hrV'_pos))
  set ε : ℝ := min ((b - a) / 2) (η / 2)
  have hε : 0 < ε := lt_min (half_pos (sub_pos.2 hab)) (half_pos hη)
  have hεsub : Ioo (b - ε) b ⊆ Ioo a b := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left ((b - a) / 2) (η / 2)], ht.2⟩
  have hΦ_near_w : ∀ t ∈ Ioo (b - ε) b,
      ∃ i : Fin (germDeg K wV.1), Φ t ∈ (HV i).η '' Ioo 0 (HV i).L := fun t ht ↦ by
    have htb : Φ t ∈ ball wV.1 rV' := hηball ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ((b - a) / 2) (η / 2)], by linarith [ht.2]⟩, ht.2⟩
    obtain ⟨_, ⟨i, rfl⟩, u, hu, huEq⟩ := hHV_loc
      ⟨hMsub (hM t (hεsub ht)), ball_subset_ball hrV'_le htb⟩
    have hupos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ hwM (by
      rw [show wV.1 = (HV i).η 0 from (HV i).h0.symm, h0, huEq]; exact hM t (hεsub ht))
    exact ⟨i, u, ⟨hupos, hu.2⟩, huEq⟩
  obtain ⟨i₀, hi₀_mid⟩ := hΦ_near_w (b - ε / 2) ⟨by linarith, by linarith⟩
  let U₁ : Set ℝ := Ioo (b - ε) b ∩ Φ ⁻¹' ((HV i₀).η '' Icc 0 (HV i₀).L)
  let U₂ : Set ℝ := Ioo (b - ε) b ∩
    Φ ⁻¹' (⋃ j : Fin (germDeg K wV.1), if j = i₀ then ∅ else (HV j).η '' Icc 0 (HV j).L)
  have hC1_cl : IsClosed ((HV i₀).η '' Icc 0 (HV i₀).L) :=
    (isCompact_Icc.image_of_continuousOn (HV i₀).hC1.continuous.continuousOn).isClosed
  have hC2_cl : IsClosed
      (⋃ j : Fin (germDeg K wV.1), if j = i₀ then ∅ else (HV j).η '' Icc 0 (HV j).L) :=
    isClosed_iUnion_of_finite fun j ↦ by
      split_ifs
      · exact isClosed_empty
      · exact (isCompact_Icc.image_of_continuousOn (HV j).hC1.continuous.continuousOn).isClosed
  have hdisj12 : Disjoint U₁ U₂ := disjoint_left.2 fun t ht1 ht2 ↦ by
    obtain ⟨u, hu, huEq⟩ := ht1.2; obtain ⟨_, ⟨j, rfl⟩, hj⟩ := ht2.2
    dsimp only at hj; split_ifs at hj with hji
    · exact hj
    · obtain ⟨s, hs, hsEq⟩ := hj
      have hupos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ hwM <| by
        rw [show wV.1 = (HV i₀).η 0 from (HV i₀).h0.symm, h0, huEq]; exact hM t (hεsub ht1.1)
      have hspos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ hwM <| by
        rw [show wV.1 = (HV j).η 0 from (HV j).h0.symm, h0, hsEq]; exact hM t (hεsub ht1.1)
      exact disjoint_left.1 (hHV_disj i₀ j (Ne.symm hji))
        ⟨u, ⟨hupos, hu.2⟩, huEq⟩ ⟨s, ⟨hspos, hs.2⟩, hsEq⟩
  have hcov12 : Ioo (b - ε) b ⊆ U₁ ∪ U₂ := fun t ht ↦ by
    obtain ⟨j, u, hu, huEq⟩ := hΦ_near_w t ht
    by_cases hji : j = i₀
    · subst hji; exact Or.inl ⟨ht, u, Ioo_subset_Icc_self hu, huEq⟩
    · exact Or.inr ⟨ht, mem_iUnion.2 ⟨j, by
        simp only [hji, ↓reduceIte]; exact ⟨u, Ioo_subset_Icc_self hu, huEq⟩⟩⟩
  have hU₁_open : IsOpen U₁ := by
    have heq : U₁ = Ioo (b - ε) b ∩ Φ ⁻¹' (⋃ j : Fin (germDeg K wV.1),
        if j = i₀ then ∅ else (HV j).η '' Icc 0 (HV j).L)ᶜ := by
      ext t; constructor
      · intro ht1; exact ⟨ht1.1, fun h2 ↦ disjoint_left.1 hdisj12 ht1 ⟨ht1.1, h2⟩⟩
      · rintro ⟨ht, hnot2⟩; exact (hcov12 ht).resolve_right fun h2 ↦ hnot2 h2.2
    rw [heq]
    exact (hC1.continuousOn.mono hεsub).isOpen_inter_preimage isOpen_Ioo hC2_cl.isOpen_compl
  have hU₂_open : IsOpen U₂ := by
    have heq : U₂ = Ioo (b - ε) b ∩ Φ ⁻¹' ((HV i₀).η '' Icc 0 (HV i₀).L)ᶜ := by
      ext t; constructor
      · intro ht2; exact ⟨ht2.1, fun h1 ↦ disjoint_left.1 hdisj12 ⟨ht2.1, h1⟩ ht2⟩
      · rintro ⟨ht, hnot1⟩; exact (hcov12 ht).resolve_left fun h1 ↦ hnot1 h1.2
    rw [heq]
    exact (hC1.continuousOn.mono hεsub).isOpen_inter_preimage isOpen_Ioo hC1_cl.isOpen_compl
  refine ⟨ε, hε, hεsub, i₀, fun t ht ↦ ?_⟩
  have ht1 : t ∈ U₁ := by
    by_contra hnt1
    obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_Ioo U₁ U₂ hU₁_open hU₂_open hcov12
      ⟨b - ε / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        image_mono Ioo_subset_Icc_self hi₀_mid⟩ ⟨t, ht, (hcov12 ht).resolve_left hnt1⟩
    exact disjoint_left.1 hdisj12 hz1 hz2
  obtain ⟨u, hu, huEq⟩ := ht1.2
  have hupos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ hwM (by
    rw [show wV.1 = (HV i₀).η 0 from (HV i₀).h0.symm, h0, huEq]; exact hM t (hεsub ht))
  have hult : u < (HV i₀).L := lt_of_le_of_ne hu.2 fun hL ↦
    hrV'_far i₀ <| hL ▸ huEq ▸ hηball ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right ((b - a) / 2) (η / 2)], by linarith [ht.2]⟩, ht.2⟩
  exact ⟨u, ⟨hupos, hult⟩, huEq⟩

private lemma exists_germ_maximal_extension {K M : Set ℂ} {V : Finset ℂ}
    (hKcomp : IsCompact K) (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x})
    {Ltot : ℝ}
    (hlen_open : ∀ {D : Set ℝ} {Φ : ℝ → ℂ}, IsOpen D → Convex ℝ D → (0 : ℝ) ∈ D →
      ContDiffOn ℝ 1 Φ D → (∀ t ∈ D, ‖deriv Φ t‖ = 1) → (∀ t ∈ D, Φ t ∈ M) → InjOn Φ D →
      ∀ t ∈ D, |t| ≤ Ltot)
    {rV rV' : V → ℝ} {HV : (v : V) → Fin (germDeg K v.1) → LocalHalfArc M v.1}
    (hrV'_pos : ∀ v, 0 < rV' v) (hrV'_le : ∀ v, rV' v ≤ rV v)
    (hHV_disj : ∀ v i j, i ≠ j →
      Disjoint ((HV v i).η '' Ioc 0 (HV v i).L) ((HV v j).η '' Ioc 0 (HV v j).L))
    (hHV_loc : ∀ v, K ∩ ball v.1 (rV v) ⊆ ⋃ i, (HV v i).η '' Ico 0 (HV v i).L)
    (hrV'_far : ∀ v i, (HV v i).η (HV v i).L ∉ ball v.1 (rV' v))
    (g : Germ K V) :
    let H : (g : Germ K V) → LocalHalfArc M g.1.1 := fun g ↦ HV g.1 g.2
    ∃ (D : Set ℝ) (Φ : ℝ → ℂ),
      IsOpen D ∧ Convex ℝ D ∧ (0 : ℝ) ∈ D ∧
      ContDiffOn ℝ 1 Φ D ∧ (∀ t ∈ D, ‖deriv Φ t‖ = 1) ∧ (∀ t ∈ D, Φ t ∈ M) ∧
      (∀ a b β, a < 0 → 0 < b → UnitSpeedIn M a b β →
        β 0 = (H g).η ((H g).L / 2) → deriv β 0 = deriv (H g).η ((H g).L / 2) →
        Ioo a b ⊆ D ∧ EqOn Φ β (Ioo a b)) ∧
      (∃ a b : ℝ, a = -(H g).L / 2 ∧ (H g).L / 2 ≤ b ∧ D = Ioo a b ∧ InjOn Φ D ∧
        (∀ u ∈ Ioo 0 (H g).L, Φ (a + u) = (H g).η u) ∧
        ∃ g' : Germ K V, (H g').L ≤ b - a ∧
          ∀ u ∈ Ioo 0 (H g').L, Φ (b - u) = (H g').η u) := by
  dsimp only
  let H : (g : Germ K V) → LocalHalfArc M g.1.1 := fun g ↦ HV g.1 g.2
  let α₀ : ℝ → ℂ := fun u ↦ (H g).η ((H g).L / 2 + u)
  have hα₀_d : ∀ u, deriv α₀ u = deriv (H g).η ((H g).L / 2 + u) := fun u ↦ by
    have hadd : HasDerivAt (fun s : ℝ ↦ (H g).L / 2 + s) 1 u := by
      simpa using (hasDerivAt_id u).const_add ((H g).L / 2)
    exact (show HasDerivAt α₀ (deriv (H g).η ((H g).L / 2 + u)) u by
      simpa [α₀, Function.comp_def] using
        ((H g).hC1.differentiable one_ne_zero _).hasDerivAt.scomp u hadd).deriv
  have hα₀_us : UnitSpeedIn M (-(H g).L / 2) ((H g).L / 2) α₀ :=
    ⟨by linarith [(H g).hL], ((H g).hC1.comp (contDiff_const.add contDiff_id)).contDiffOn,
      fun u _ ↦ by rw [hα₀_d]; exact (H g).hunit _,
      fun u hu ↦ (H g).hM ⟨(H g).L / 2 + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩⟩
  obtain ⟨D, Φ, hDo, hDc, h0D, hC1, hU, hM, hΦ0, hΦd0, hmax, hright, _⟩ :=
    exists_maximal_unitSpeed (x := (H g).η ((H g).L / 2)) (v := deriv (H g).η ((H g).L / 2))
      hKcomp hMsub hregM hopenM ⟨(H g).L / 2, half_pos (H g).hL, α₀,
        by simpa [neg_div] using hα₀_us, by simp [α₀], by rw [hα₀_d, add_zero]⟩
  have hinit := hmax _ _ α₀ (by linarith [(H g).hL]) (half_pos (H g).hL) hα₀_us
    (by simp [α₀]) (by rw [hα₀_d, add_zero])
  have hα₀_tend : Tendsto α₀ (𝓝[>] (-(H g).L / 2)) (𝓝 g.1.1) := by
    have hc : ContinuousAt α₀ (-(H g).L / 2) :=
      ((H g).hC1.continuous.comp (continuous_const.add continuous_id)).continuousAt
    simpa [α₀, show (H g).L / 2 + -(H g).L / 2 = 0 by ring, (H g).h0] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have ha_notD : -(H g).L / 2 ∉ D := fun haD ↦ by
    have ht1 : Tendsto Φ (𝓝[>] (-(H g).L / 2)) (𝓝 (Φ (-(H g).L / 2))) :=
      ((hC1.continuousOn.continuousAt (hDo.mem_nhds haD)).tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto Φ (𝓝[>] (-(H g).L / 2)) (𝓝 g.1.1) := hα₀_tend.congr' <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith [(H g).hL]))
        fun u hu ↦ (hinit.2 hu).symm
    exact (hM_eq.subset (hM _ haD)).2
      ((tendsto_nhds_unique ht1 ht2).symm ▸ (hVmem g.1.1).1 g.1.2)
  have hD_inj : InjOn Φ D := by
    by_contra hni
    exact ha_notD ((periodic_jordanCurve_of_noninj hMsub hregM hopenM hDo hDc h0D hC1 hU hM
      (fun a b β ha hb hβ h0 hd ↦ hmax a b β ha hb hβ (h0.trans hΦ0) (hd.trans hΦd0)) hni).1 ▸
      mem_univ _)
  have hbdd_below : ∀ t ∈ D, -(H g).L / 2 < t := fun t htD ↦ by
    by_contra hle; push Not at hle
    exact ha_notD (hDc.ordConnected.out htD h0D ⟨hle, by linarith [(H g).hL]⟩)
  have hbdd_above : BddAbove D := ⟨Ltot, fun t htD ↦
    le_trans (le_abs_self t) (hlen_open hDo hDc h0D hC1 hU hM hD_inj t htD)⟩
  set a : ℝ := -(H g).L / 2 with ha_def; set b : ℝ := sSup D
  have hb_ge : (H g).L / 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have ht : (b + (H g).L / 2) / 2 ∈ Ioo a ((H g).L / 2) :=
      ⟨by linarith [le_csSup hbdd_above h0D, ha_def, (H g).hL], by linarith⟩
    linarith [le_csSup hbdd_above (hinit.1 ht)]
  have hab_pos : 0 < b - a := by linarith [hb_ge, ha_def, (H g).hL]
  have hD_eq : D = Ioo a b := by
    refine Subset.antisymm (fun t htD ↦ ⟨hbdd_below t htD, ?_⟩) (fun t ht ↦ ?_)
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hDo t htD
      have ht1 : t + δ / 2 ∈ D := hball (by
        rw [mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring, abs_of_pos (half_pos hδ)]
        linarith)
      linarith [le_csSup hbdd_above ht1]
    · rcases le_or_gt t 0 with hle | hgt
      · exact hinit.1 ⟨ht.1, lt_of_le_of_lt hle (half_pos (H g).hL)⟩
      · obtain ⟨t', ht'D, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0D⟩ ht.2
        exact hDc.ordConnected.out h0D ht'D ⟨hgt.le, htt'.le⟩
  obtain ⟨w, hwKM, hwtend⟩ := hright hbdd_above
  have hwV : w ∈ V :=
    (hVmem w).2 ⟨hwKM.1, fun hreg ↦ hwKM.2 (hM_eq ▸ ⟨hwKM.1, fun hv ↦ hv.2 hreg⟩)⟩
  let wV : V := ⟨w, hwV⟩
  obtain ⟨ε, hε, hεsub, i₀, hbranch⟩ := germ_tail_branch hMsub (hrV'_pos wV) (hrV'_le wV)
    (hHV_disj wV) (hHV_loc wV) (hrV'_far wV) (by linarith) (hC1.mono (hD_eq ▸ subset_rfl))
    (fun t ht ↦ hM t (hD_eq ▸ ht)) hwKM.2 hwtend
  let g' : Germ K V := ⟨wV, i₀⟩
  obtain ⟨σ, c, hσ, htr⟩ := unitSpeed_transition_on_Ioo (H g').hC1 (H g').hunit (H g').hinj
    (hC1.mono (hD_eq ▸ hεsub)) (fun t ht ↦ hU t (hD_eq ▸ hεsub ht)) hbranch
  have hσb0 : σ * b + c = 0 := by
    have hcont_t : Tendsto (fun t ↦ (H g').η (σ * t + c)) (𝓝[<] b) (𝓝 ((H g').η (σ * b + c))) :=
      ((H g').hC1.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hΦ_eq : Φ =ᶠ[𝓝[<] b] fun t ↦ (H g').η (σ * t + c) :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self b hε)) fun t ht ↦ (htr t ht).2.1
    have hlin : Tendsto (fun t : ℝ ↦ σ * t + c) (𝓝[<] b) (𝓝 (σ * b + c)) :=
      (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hcl : σ * b + c ∈ Icc 0 (H g').L := isClosed_Icc.mem_of_tendsto hlin
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self b hε)) fun t ht ↦
        Ioo_subset_Icc_self (htr t ht).1)
    exact (H g').hinj hcl ⟨le_rfl, (H g').hL.le⟩
      ((tendsto_nhds_unique hcont_t (hwtend.congr' hΦ_eq)).trans (H g').h0.symm)
  have hσm1 : σ = -1 :=
    hσ.elim (fun h ↦ by subst h; linarith [(htr (b - ε / 2) ⟨by linarith, by linarith⟩).1.1]) id
  have hc_eq : c = b := by rw [hσm1] at hσb0; linarith
  let ψ : ℝ → ℂ := fun t ↦ (H g').η (b - t)
  have hψ_d : ∀ t, deriv ψ t = -deriv (H g').η (b - t) := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub b
    exact (show HasDerivAt ψ (-deriv (H g').η (b - t)) t by
      simpa [ψ, Function.comp_def] using
        ((H g').hC1.differentiable one_ne_zero (b - t)).hasDerivAt.scomp t hsub).deriv
  have hψ_us : UnitSpeedIn M (b - (H g').L) b ψ :=
    ⟨by linarith [(H g').hL], ((H g').hC1.comp (contDiff_const.sub contDiff_id)).contDiffOn,
      fun t _ ↦ by rw [hψ_d, norm_neg]; exact (H g').hunit _,
      fun t ht ↦ (H g').hM ⟨b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩⟩
  have hΦ_us : UnitSpeedIn M a b Φ :=
    ⟨by linarith, hC1.mono (hD_eq ▸ subset_rfl),
      fun t ht ↦ hU t (hD_eq ▸ ht), fun t ht ↦ hM t (hD_eq ▸ ht)⟩
  set t_m : ℝ := b - min (ε / 2) ((H g').L / 2)
  have htm_ε : t_m ∈ Ioo (b - ε) b :=
    ⟨by linarith [min_le_left (ε / 2) ((H g').L / 2)],
      by linarith [lt_min (half_pos hε) (half_pos (H g').hL)]⟩
  have htm_ψ : t_m ∈ Ioo (b - (H g').L) b :=
    ⟨by linarith [min_le_right (ε / 2) ((H g').L / 2), (H g').hL],
      by linarith [lt_min (half_pos hε) (half_pos (H g').hL)]⟩
  have hmatch_ov : ∀ t ∈ Ioo (max a (b - (H g').L)) b, Φ t = ψ t := fun t ht ↦
    (unitSpeed_unique hMsub hregM hopenM hΦ_us hψ_us (hεsub htm_ε) htm_ψ
      (by simpa [ψ, hσm1, hc_eq, sub_eq_add_neg, add_comm] using (htr t_m htm_ε).2.1)
      (by rw [hψ_d]; simpa [hσm1, hc_eq, sub_eq_add_neg, add_comm] using (htr t_m htm_ε).2.2)
      t ⟨ht.1, lt_min ht.2 ht.2⟩).1
  have hLg'_le : (H g').L ≤ b - a := by
    by_contra hgt; push Not at hgt
    have hlim_M : Tendsto Φ (𝓝[>] a) (𝓝 ((H g').η (b - a))) :=
      (((H g').hC1.continuous.comp (continuous_const.sub continuous_id)
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' <|
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith)) fun t ht ↦
          (hmatch_ov t ⟨max_lt ht.1 (by linarith [ht.1]), ht.2⟩).symm
    have hlim_g : Tendsto Φ (𝓝[>] a) (𝓝 g.1.1) := (ha_def.symm ▸ hα₀_tend).congr' <|
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith [ha_def, (H g).hL]))
        fun t ht ↦ (hinit.2 ht).symm
    exact (hM_eq.subset ((H g').hM ⟨b - a, ⟨hab_pos, hgt.le⟩, rfl⟩)).2
      ((tendsto_nhds_unique hlim_M hlim_g).symm ▸ (hVmem g.1.1).1 g.1.2)
  refine ⟨D, Φ, hDo, hDc, h0D, hC1, hU, hM, hmax, a, b, rfl, hb_ge, hD_eq, hD_inj, fun u hu ↦ ?_,
    g', hLg'_le, fun u hu ↦ ?_⟩
  · rw [hinit.2 ⟨by linarith [hu.1], by linarith [ha_def, hu.2]⟩]; dsimp [α₀, a]; congr 1; ring
  · exact (hmatch_ov (b - u)
      ⟨max_lt (by linarith [hu.2]) (by linarith [hu.2]), by linarith [hu.1]⟩).trans
        (by dsimp [ψ]; congr 1; ring)

private lemma germ_rev_eq {K M : Set ℂ} {V : Finset ℂ}
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x})
    {H : (g : Germ K V) → LocalHalfArc M g.1.1}
    {Dg : Germ K V → Set ℝ} {Φg : Germ K V → ℝ → ℂ} {ag bg : Germ K V → ℝ}
    {opp : Germ K V → Germ K V}
    (hDg_o : ∀ g, IsOpen (Dg g)) (hΦg_C1 : ∀ g, ContDiffOn ℝ 1 (Φg g) (Dg g))
    (hΦg_U : ∀ g, ∀ t ∈ Dg g, ‖deriv (Φg g) t‖ = 1) (hΦg_M : ∀ g, ∀ t ∈ Dg g, Φg g t ∈ M)
    (hΦg_max : ∀ g a b β, a < 0 → 0 < b → UnitSpeedIn M a b β →
      β 0 = (H g).η ((H g).L / 2) → deriv β 0 = deriv (H g).η ((H g).L / 2) →
      Ioo a b ⊆ Dg g ∧ EqOn (Φg g) β (Ioo a b))
    (hag : ∀ g, ag g = -(H g).L / 2) (hbg : ∀ g, (H g).L / 2 ≤ bg g)
    (hDg_eq : ∀ g, Dg g = Ioo (ag g) (bg g))
    (hΦg_start : ∀ g, ∀ u ∈ Ioo 0 (H g).L, Φg g (ag g + u) = (H g).η u)
    (hopp_le : ∀ g, (H (opp g)).L ≤ bg g - ag g)
    (hΦg_end : ∀ g, ∀ u ∈ Ioo 0 (H (opp g)).L, Φg g (bg g - u) = (H (opp g)).η u)
    (g : Germ K V) :
    bg (opp g) - ag (opp g) = bg g - ag g ∧
      ∀ s ∈ Ioo 0 (bg g - ag g), Φg (opp g) (ag (opp g) + s) = Φg g (bg g - s) := by
  set g' := opp g; set ℓ : ℝ := bg g - ag g
  let ψ : ℝ → ℂ := fun u ↦ Φg g (bg g - (H g').L / 2 - u)
  have hψ_maps : ∀ u ∈ Ioo (-(H g').L / 2) (ℓ - (H g').L / 2),
      bg g - (H g').L / 2 - u ∈ Ioo (ag g) (bg g) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hψ_d : ∀ u ∈ Ioo (-(H g').L / 2) (ℓ - (H g').L / 2),
      deriv ψ u = -deriv (Φg g) (bg g - (H g').L / 2 - u) := fun u hu ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ bg g - (H g').L / 2 - s) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (bg g - (H g').L / 2)
    have hΦd := ((hΦg_C1 g).contDiffAt ((hDg_o g).mem_nhds (hDg_eq g ▸ hψ_maps u hu))
      |>.differentiableAt one_ne_zero).hasDerivAt
    exact (show HasDerivAt ψ (-deriv (Φg g) (bg g - (H g').L / 2 - u)) u by
      simpa [ψ, Function.comp_def] using hΦd.scomp u hsub).deriv
  have hψ_us : UnitSpeedIn M (-(H g').L / 2) (ℓ - (H g').L / 2) ψ :=
    ⟨by linarith [hopp_le g, (H g').hL],
      ((hΦg_C1 g).mono (hDg_eq g ▸ subset_rfl)).comp (contDiffOn_const.sub contDiffOn_id) hψ_maps,
      fun u hu ↦ by rw [hψ_d u hu, norm_neg]; exact hΦg_U g _ (hDg_eq g ▸ hψ_maps u hu),
      fun u hu ↦ hΦg_M g _ (hDg_eq g ▸ hψ_maps u hu)⟩
  have hψ_near0 : ψ =ᶠ[𝓝 (0 : ℝ)] fun u ↦ (H g').η ((H g').L / 2 + u) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 (half_pos (H g').hL)) (half_pos (H g').hL)]
      with u hu
    dsimp [ψ]; rw [show bg g - (H g').L / 2 - u = bg g - ((H g').L / 2 + u) by ring]
    exact hΦg_end g ((H g').L / 2 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hψd0 : deriv ψ 0 = deriv (H g').η ((H g').L / 2) := by
    rw [hψ_near0.deriv_eq]
    have hadd : HasDerivAt (fun s : ℝ ↦ (H g').L / 2 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ((H g').L / 2)
    exact (show HasDerivAt (fun s : ℝ ↦ (H g').η ((H g').L / 2 + s))
      (deriv (H g').η ((H g').L / 2)) 0 by
      simpa [Function.comp_def] using
        ((H g').hC1.differentiable one_ne_zero _).hasDerivAt.scomp 0 hadd).deriv
  have hmax' := hΦg_max g' (-(H g').L / 2) (ℓ - (H g').L / 2) ψ (by linarith [(H g').hL])
    (by linarith [hopp_le g, (H g').hL]) hψ_us (by simpa using hψ_near0.eq_of_nhds) hψd0
  have hbg'_ge : ℓ - (H g').L / 2 ≤ bg g' := by
    by_contra hlt; push Not at hlt
    have hpt : (bg g' + (ℓ - (H g').L / 2)) / 2 ∈ Ioo (-(H g').L / 2) (ℓ - (H g').L / 2) :=
      ⟨by linarith [hbg g', (H g').hL], by linarith⟩
    have hin := hmax'.1 hpt
    rw [hDg_eq g'] at hin; linarith [hin.2]
  have hbg'_eq : bg g' = ℓ - (H g').L / 2 := by
    refine le_antisymm ?_ hbg'_ge
    by_contra hgt; push Not at hgt
    have hmem : ℓ - (H g').L / 2 ∈ Dg g' :=
      hDg_eq g' ▸ ⟨by linarith [hag g', hopp_le g, (H g').hL], hgt⟩
    have ht1 : Tendsto (Φg g') (𝓝[<] (ℓ - (H g').L / 2)) (𝓝 (Φg g' (ℓ - (H g').L / 2))) :=
      (((hΦg_C1 g').continuousOn.continuousAt ((hDg_o g').mem_nhds hmem)).tendsto).mono_left
        nhdsWithin_le_nhds
    have ht2 : Tendsto (Φg g') (𝓝[<] (ℓ - (H g').L / 2)) (𝓝 g.1.1) := by
      have ht : Tendsto (fun u ↦ (H g).η (ℓ - (H g').L / 2 - u))
          (𝓝[<] (ℓ - (H g').L / 2)) (𝓝 g.1.1) := by
        have hc : ContinuousAt (fun u ↦ (H g).η (ℓ - (H g').L / 2 - u)) (ℓ - (H g').L / 2) :=
          ((H g).hC1.continuous.comp (continuous_const.sub continuous_id)).continuousAt
        simpa [sub_self, (H g).h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show max (-(H g').L / 2) (ℓ - (H g').L / 2 - (H g).L) <
          ℓ - (H g').L / 2 from
        max_lt (by linarith [hopp_le g, (H g').hL]) (by linarith [(H g).hL]))] with u hu
      rw [hmax'.2 ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩]; dsimp [ψ]
      rw [show bg g - (H g').L / 2 - u = ag g + (ℓ - (H g').L / 2 - u) by dsimp [ℓ]; ring]
      exact (hΦg_start g _
        ⟨by linarith [hu.2], by linarith [lt_of_le_of_lt (le_max_right _ _) hu.1]⟩).symm
    exact (hM_eq.subset (hΦg_M g' _ hmem)).2
      ((tendsto_nhds_unique ht1 ht2).symm ▸ (hVmem g.1.1).1 g.1.2)
  refine ⟨by rw [hbg'_eq, hag g']; ring, fun s hs ↦ ?_⟩
  rw [hmax'.2 ⟨by linarith [hag g', hs.1], by linarith [hag g', hs.2]⟩]; dsimp [ψ]; congr 1
  rw [hag g']; ring

private lemma germ_opp_invol_and_ne {K M : Set ℂ} {V : Finset ℂ}
    {H : (g : Germ K V) → LocalHalfArc M g.1.1}
    (hsigma_eq : ∀ {g₁ g₂ : Germ K V} {u₀ : ℝ}, g₁.1 = g₂.1 → (H g₁).η u₀ = (H g₂).η u₀ →
      u₀ ∈ Ioc 0 (H g₁).L → u₀ ∈ Ioc 0 (H g₂).L → g₁ = g₂)
    {Dg : Germ K V → Set ℝ} {Φg : Germ K V → ℝ → ℂ} {ag bg : Germ K V → ℝ}
    {opp : Germ K V → Germ K V}
    (hag : ∀ g, ag g = -(H g).L / 2) (hbg : ∀ g, (H g).L / 2 ≤ bg g)
    (hDg_eq : ∀ g, Dg g = Ioo (ag g) (bg g)) (hΦg_inj : ∀ g, InjOn (Φg g) (Dg g))
    (hΦg_start : ∀ g, ∀ u ∈ Ioo 0 (H g).L, Φg g (ag g + u) = (H g).η u)
    (hΦg_end : ∀ g, ∀ u ∈ Ioo 0 (H (opp g)).L, Φg g (bg g - u) = (H (opp g)).η u)
    (hrev_eq : ∀ g, bg (opp g) - ag (opp g) = bg g - ag g ∧
      ∀ s ∈ Ioo 0 (bg g - ag g), Φg (opp g) (ag (opp g) + s) = Φg g (bg g - s)) :
    (∀ g, opp (opp g) = g) ∧ (∀ g, opp g ≠ g) := by
  refine ⟨fun g ↦ ?_, fun g hEq ↦ ?_⟩
  · set g' := opp g; set g'' := opp g'
    have hmatch : ∀ u ∈ Ioo 0 (min ((H g).L / 2) ((H g'').L / 2)),
        (H g'').η u = (H g).η u := fun u hu ↦ by
      have hu1 : u ∈ Ioo 0 (H g).L :=
        ⟨hu.1, lt_of_lt_of_le hu.2 ((min_le_left _ _).trans (half_lt_self (H g).hL).le)⟩
      have hu2 : u ∈ Ioo 0 (H g'').L :=
        ⟨hu.1, lt_of_lt_of_le hu.2 ((min_le_right _ _).trans (half_lt_self (H g'').hL).le)⟩
      have h2 := (hrev_eq g).2 (bg g - ag g - u)
        ⟨by linarith [hu1.2, hag g, hbg g, (H g).hL], by linarith [hu1.1]⟩
      rw [show ag g' + (bg g - ag g - u) = bg g' - u by linarith [(hrev_eq g).1],
        show bg g - (bg g - ag g - u) = ag g + u by ring, hΦg_end g' u hu2, hΦg_start g u hu1] at h2
      exact h2
    have hlim : g''.1 = g.1 := by
      have ht1 : Tendsto (H g'').η (𝓝[>] (0 : ℝ)) (𝓝 g''.1.1) :=
        ((H g'').h0 ▸ (H g'').hC1.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (H g).η (𝓝[>] (0 : ℝ)) (𝓝 g.1.1) :=
        ((H g).h0 ▸ (H g).hC1.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine Subtype.ext (tendsto_nhds_unique ht1 (ht2.congr' ?_))
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos (H g).hL) (half_pos (H g'').hL))] with u hu
      exact (hmatch u hu).symm
    set u₀ := min ((H g).L / 2) ((H g'').L / 2) / 2
    have hu₀ : u₀ ∈ Ioo 0 (min ((H g).L / 2) ((H g'').L / 2)) :=
      ⟨half_pos (lt_min (half_pos (H g).hL) (half_pos (H g'').hL)),
        half_lt_self (lt_min (half_pos (H g).hL) (half_pos (H g'').hL))⟩
    exact hsigma_eq hlim (hmatch u₀ hu₀)
      ⟨hu₀.1, (lt_of_lt_of_le hu₀.2 ((min_le_right _ _).trans (half_lt_self (H g'').hL).le)).le⟩
      ⟨hu₀.1, (lt_of_lt_of_le hu₀.2 ((min_le_left _ _).trans (half_lt_self (H g).hL).le)).le⟩
  · set ℓ := bg g - ag g
    have hℓpos : 0 < ℓ := by linarith [hag g, hbg g, (H g).hL]
    have h1 := (hrev_eq g).2 (ℓ / 3) ⟨by linarith, by linarith⟩
    rw [hEq] at h1
    have h2 := hΦg_inj g (hDg_eq g ▸ ⟨by linarith, by linarith⟩)
      (hDg_eq g ▸ ⟨by linarith, by linarith⟩) h1
    linarith

private lemma germ_same_dir_eq {K M : Set ℂ} {V : Finset ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x})
    {H : (g : Germ K V) → LocalHalfArc M g.1.1}
    (hsigma_eq : ∀ {g₁ g₂ : Germ K V} {u₀ : ℝ}, g₁.1 = g₂.1 → (H g₁).η u₀ = (H g₂).η u₀ →
      u₀ ∈ Ioc 0 (H g₁).L → u₀ ∈ Ioc 0 (H g₂).L → g₁ = g₂)
    {Dg : Germ K V → Set ℝ} {Φg : Germ K V → ℝ → ℂ} {ag bg : Germ K V → ℝ}
    (hag : ∀ g, ag g = -(H g).L / 2) (hbg : ∀ g, (H g).L / 2 ≤ bg g)
    (hDg_eq : ∀ g, Dg g = Ioo (ag g) (bg g))
    (hΦg_us : ∀ g, UnitSpeedIn M (ag g) (bg g) (Φg g))
    (hΦg_start : ∀ g, ∀ u ∈ Ioo 0 (H g).L, Φg g (ag g + u) = (H g).η u)
    {ga gb : Germ K V} {ta tb : ℝ} (hta : ta ∈ Dg ga) (htb : tb ∈ Dg gb)
    (hv : Φg ga ta = Φg gb tb) (hd : deriv (Φg ga) ta = deriv (Φg gb) tb) : ga = gb := by
  let δ := tb - ta; let β : ℝ → ℂ := fun u ↦ Φg gb (u + δ)
  have hβ_d : ∀ u ∈ Ioo (ag gb - δ) (bg gb - δ), deriv β u = deriv (Φg gb) (u + δ) := fun u hu ↦ by
    have hadd : HasDerivAt (fun s : ℝ ↦ s + δ) 1 u := by simpa using (hasDerivAt_id u).add_const δ
    exact (show HasDerivAt β (deriv (Φg gb) (u + δ)) u by
      simpa [β, Function.comp_def] using
        ((hΦg_us gb).hasDerivAt ⟨by linarith [hu.1], by linarith [hu.2]⟩).scomp u hadd).deriv
  have hβ_us : UnitSpeedIn M (ag gb - δ) (bg gb - δ) β :=
    ⟨by linarith [(hΦg_us gb).1],
      (hΦg_us gb).2.1.comp (contDiffOn_id.add contDiffOn_const)
        (fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩),
      fun u hu ↦ by
        rw [hβ_d u hu]; exact (hΦg_us gb).2.2.1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      fun u hu ↦ (hΦg_us gb).2.2.2 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hta_a : ta ∈ Ioo (ag ga) (bg ga) := hDg_eq ga ▸ hta
  have htb_b : tb ∈ Ioo (ag gb) (bg gb) := hDg_eq gb ▸ htb
  have hta_β : ta ∈ Ioo (ag gb - δ) (bg gb - δ) := ⟨by linarith [htb_b.1], by linarith [htb_b.2]⟩
  have huniq := unitSpeed_unique hMsub hregM hopenM (hΦg_us ga) hβ_us hta_a hta_β
    (by simpa [β, δ] using hv) (by rw [hβ_d ta hta_β]; simpa [δ] using hd)
  have ha_eq : ag ga = ag gb - δ := by
    rcases lt_trichotomy (ag ga) (ag gb - δ) with hlt | hEq | hgt
    · exfalso
      have hin : ag gb - δ ∈ Ioo (ag ga) (bg ga) := ⟨hlt, by linarith [hta_β.1, hta_a.2]⟩
      have ht1 : Tendsto (Φg ga) (𝓝[>] (ag gb - δ)) (𝓝 (Φg ga (ag gb - δ))) :=
        (((hΦg_us ga).hasDerivAt hin).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (Φg ga) (𝓝[>] (ag gb - δ)) (𝓝 gb.1.1) := by
        have h0 : Tendsto (fun u ↦ (H gb).η (u - (ag gb - δ))) (𝓝[>] (ag gb - δ)) (𝓝 gb.1.1) := by
          have hc : ContinuousAt (fun u ↦ (H gb).η (u - (ag gb - δ))) (ag gb - δ) :=
            ((H gb).hC1.continuous.comp (continuous_id.sub continuous_const)).continuousAt
          simpa [sub_self, (H gb).h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
        refine h0.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT
          (lt_min hin.2 (by linarith [(H gb).hL] : ag gb - δ < ag gb - δ + (H gb).L))] with u hu
        have hu1 : u ∈ Ioo (max (ag ga) (ag gb - δ)) (min (bg ga) (bg gb - δ)) :=
          ⟨max_lt (lt_trans hlt hu.1) hu.1, lt_min (lt_of_lt_of_le hu.2 (min_le_left _ _))
            (by linarith [lt_of_lt_of_le hu.2 (min_le_right _ _), hag gb, hbg gb, (H gb).hL])⟩
        rw [(huniq u hu1).1]; dsimp [β]; rw [show u + δ = ag gb + (u - (ag gb - δ)) by ring]
        exact (hΦg_start gb _
          ⟨by linarith [hu.1], by linarith [lt_of_lt_of_le hu.2 (min_le_right _ _)]⟩).symm
      have hma := (hΦg_us ga).2.2.2 _ hin; rw [hM_eq] at hma
      exact hma.2 ((tendsto_nhds_unique ht1 ht2).symm ▸ (hVmem gb.1.1).1 gb.1.2)
    · exact hEq
    · exfalso
      have hin : ag ga + δ ∈ Ioo (ag gb) (bg gb) := ⟨by linarith, by linarith [hta_a.1, htb_b.2]⟩
      have ht1 : Tendsto β (𝓝[>] (ag ga)) (𝓝 (Φg gb (ag ga + δ))) :=
        (ContinuousAt.comp (f := fun u : ℝ ↦ u + δ) ((hΦg_us gb).hasDerivAt hin).continuousAt
          (continuous_id.add continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto β (𝓝[>] (ag ga)) (𝓝 ga.1.1) := by
        have h0 : Tendsto (fun u ↦ (H ga).η (u - ag ga)) (𝓝[>] (ag ga)) (𝓝 ga.1.1) := by
          have hc : ContinuousAt (fun u ↦ (H ga).η (u - ag ga)) (ag ga) :=
            ((H ga).hC1.continuous.comp (continuous_id.sub continuous_const)).continuousAt
          simpa [sub_self, (H ga).h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
        refine h0.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show ag ga < min (bg gb - δ) (ag ga + (H ga).L) from
          lt_min (by linarith [hta_a.1, hta_β.2]) (by linarith [(H ga).hL]))] with u hu
        have hu1 : u ∈ Ioo (max (ag ga) (ag gb - δ)) (min (bg ga) (bg gb - δ)) :=
          ⟨max_lt hu.1 (lt_trans hgt hu.1), lt_min
            (by linarith [lt_of_lt_of_le hu.2 (min_le_right _ _), hag ga, hbg ga, (H ga).hL])
            (lt_of_lt_of_le hu.2 (min_le_left _ _))⟩
        rw [← (huniq u hu1).1, ← hΦg_start ga (u - ag ga)
          ⟨by linarith [hu.1], by linarith [lt_of_lt_of_le hu.2 (min_le_right _ _)]⟩,
          add_sub_cancel]
      have hma := (hΦg_us gb).2.2.2 _ hin; rw [hM_eq] at hma
      exact hma.2 ((tendsto_nhds_unique ht1 ht2).symm ▸ (hVmem ga.1.1).1 ga.1.2)
  have heq_start : ∀ u ∈ Ioo 0 (min (H ga).L (H gb).L), (H ga).η u = (H gb).η u := fun u hu ↦ by
    have h1 := (huniq (ag ga + u) ⟨max_lt (by linarith [hu.1]) (by linarith [ha_eq, hu.1]),
      lt_min (by linarith [lt_of_lt_of_le hu.2 (min_le_left _ _), hag ga, hbg ga, (H ga).hL])
        (by linarith [ha_eq, lt_of_lt_of_le hu.2 (min_le_right _ _), hag gb, hbg gb, (H gb).hL])⟩).1
    rw [hΦg_start ga u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩] at h1
    dsimp [β] at h1
    rwa [show ag ga + u + δ = ag gb + u by linarith [ha_eq],
      hΦg_start gb u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩] at h1
  have hv_eq : ga.1 = gb.1 := by
    have ht1 : Tendsto (H ga).η (𝓝[>] (0 : ℝ)) (𝓝 ga.1.1) :=
      ((H ga).h0 ▸ (H ga).hC1.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (H gb).η (𝓝[>] (0 : ℝ)) (𝓝 gb.1.1) :=
      ((H gb).h0 ▸ (H gb).hC1.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine Subtype.ext (tendsto_nhds_unique ht1 (ht2.congr' ?_))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (H ga).hL (H gb).hL)] with u hu
    exact (heq_start u hu).symm
  set u₀ := min ((H ga).L / 2) ((H gb).L / 2)
  have hu₀ : u₀ ∈ Ioo 0 (min (H ga).L (H gb).L) :=
    ⟨lt_min (half_pos (H ga).hL) (half_pos (H gb).hL),
      lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (H ga).hL))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (H gb).hL))⟩
  exact hsigma_eq hv_eq (heq_start u₀ hu₀) ⟨hu₀.1, (lt_of_lt_of_le hu₀.2 (min_le_left _ _)).le⟩
    ⟨hu₀.1, (lt_of_lt_of_le hu₀.2 (min_le_right _ _)).le⟩

private lemma germ_image_disjoint {K M : Set ℂ} {V : Finset ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x})
    {H : (g : Germ K V) → LocalHalfArc M g.1.1}
    (hsigma_eq : ∀ {g₁ g₂ : Germ K V} {u₀ : ℝ}, g₁.1 = g₂.1 → (H g₁).η u₀ = (H g₂).η u₀ →
      u₀ ∈ Ioc 0 (H g₁).L → u₀ ∈ Ioc 0 (H g₂).L → g₁ = g₂)
    {Dg : Germ K V → Set ℝ} {Φg : Germ K V → ℝ → ℂ} {ag bg : Germ K V → ℝ}
    {opp : Germ K V → Germ K V}
    (hDg_o : ∀ g, IsOpen (Dg g)) (hag : ∀ g, ag g = -(H g).L / 2) (hbg : ∀ g, (H g).L / 2 ≤ bg g)
    (hDg_eq : ∀ g, Dg g = Ioo (ag g) (bg g)) (hΦg_us : ∀ g, UnitSpeedIn M (ag g) (bg g) (Φg g))
    (hΦg_start : ∀ g, ∀ u ∈ Ioo 0 (H g).L, Φg g (ag g + u) = (H g).η u)
    (hrev_eq : ∀ g, bg (opp g) - ag (opp g) = bg g - ag g ∧
      ∀ s ∈ Ioo 0 (bg g - ag g), Φg (opp g) (ag (opp g) + s) = Φg g (bg g - s))
    {g₁ g₂ : Germ K V} (hne1 : g₂ ≠ g₁) (hne2 : g₂ ≠ opp g₁) :
    Disjoint (Φg g₁ '' Dg g₁) (Φg g₂ '' Dg g₂) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
  have hdir : deriv (Φg g₁) t₁ = deriv (Φg g₂) t₂ ∨ deriv (Φg g₁) t₁ = -deriv (Φg g₂) t₂ := by
    obtain ⟨δ, r, hδ, hr, α, hαC1, hαu, hαinj, hα0, _, hαloc⟩ :=
      exists_unitSpeed_chart_of_regular (hregM _ ((hΦg_us g₁).2.2.2 t₁ (hDg_eq g₁ ▸ ht₁)))
        (hopenM _ ((hΦg_us g₁).2.2.2 t₁ (hDg_eq g₁ ▸ ht₁)))
    have get_s : ∀ (g : Germ K V) (t : ℝ) (ht : t ∈ Ioo (ag g) (bg g)), Φg g t = Φg g₁ t₁ →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ deriv (Φg g) t = σ • deriv α 0 := fun g t ht hvt ↦ by
      obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.1 <|
        ((hΦg_us g).hasDerivAt ht).continuousAt.preimage_mem_nhds
          (by rw [hvt]; exact ball_mem_nhds _ hr)
      set η := min (min (t - ag g) (bg g - t)) η₁
      have hη : 0 < η := lt_min (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)) hη₁
      have hηa : η ≤ t - ag g := (min_le_left _ _).trans (min_le_left _ _)
      have hηb : η ≤ bg g - t := (min_le_left _ _).trans (min_le_right _ _)
      have hη1 : η ≤ η₁ := min_le_right _ _
      have hηsub : Ioo (t - η) (t + η) ⊆ Ioo (ag g) (bg g) :=
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨σ, c, hσ, htr⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
        ((hΦg_us g).2.1.mono hηsub) (fun u hu ↦ (hΦg_us g).2.2.1 u (hηsub hu)) fun u hu ↦
          hαloc ⟨hMsub ((hΦg_us g).2.2.2 u (hηsub hu)), hball₁ <| by
            rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
      have ht_η : t ∈ Ioo (t - η) (t + η) := ⟨by linarith, by linarith⟩
      have h0eq : σ * t + c = 0 := hαinj (Ioo_subset_Icc_self (htr t ht_η).1)
        ⟨by linarith, by linarith⟩ ((htr t ht_η).2.1.symm.trans (hvt.trans hα0.symm))
      exact ⟨σ, hσ, by rw [(htr t ht_η).2.2, h0eq]⟩
    obtain ⟨σ₁, hσ₁, hd₁⟩ := get_s g₁ t₁ (hDg_eq g₁ ▸ ht₁) rfl
    obtain ⟨σ₂, hσ₂, hd₂⟩ := get_s g₂ t₂ (hDg_eq g₂ ▸ ht₂) hEq
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
    · exact Or.inl (by simp [hd₁, hd₂])
    · exact Or.inr (by simp [hd₁, hd₂])
    · exact Or.inr (by simp [hd₁, hd₂])
    · exact Or.inl (by simp [hd₁, hd₂])
  rcases hdir with hpos | hneg
  · exact hne1 (germ_same_dir_eq hMsub hregM hopenM hVmem hM_eq hsigma_eq hag hbg hDg_eq hΦg_us
      hΦg_start ht₂ ht₁ hEq hpos.symm)
  · have ht₁_ab : t₁ ∈ Ioo (ag g₁) (bg g₁) := hDg_eq g₁ ▸ ht₁
    set t₁' := ag (opp g₁) + (bg g₁ - t₁)
    have ht₁'_in : t₁' ∈ Dg (opp g₁) := hDg_eq (opp g₁) ▸
      ⟨by linarith [ht₁_ab.2], by linarith [(hrev_eq g₁).1, ht₁_ab.1]⟩
    have hfeq : Φg (opp g₁) =ᶠ[𝓝 t₁'] fun u ↦ Φg g₁ (bg g₁ - (u - ag (opp g₁))) := by
      filter_upwards [(hDg_o (opp g₁)).mem_nhds ht₁'_in] with u hu
      rw [hDg_eq (opp g₁)] at hu
      simpa using (hrev_eq g₁).2 (u - ag (opp g₁))
        ⟨by linarith [hu.1], by linarith [(hrev_eq g₁).1, hu.2]⟩
    have hv' : Φg (opp g₁) t₁' = Φg g₁ t₁ := by simpa [t₁'] using hfeq.eq_of_nhds
    have hd' : deriv (Φg (opp g₁)) t₁' = -deriv (Φg g₁) t₁ := by
      rw [hfeq.deriv_eq]
      have hsub : HasDerivAt (fun u : ℝ ↦ bg g₁ - (u - ag (opp g₁))) (-1) t₁' := by
        simpa using ((hasDerivAt_id t₁').sub_const (ag (opp g₁))).const_sub (bg g₁)
      have harg : bg g₁ - (t₁' - ag (opp g₁)) = t₁ := by dsimp [t₁']; ring
      have hΦd : HasDerivAt (Φg g₁) (deriv (Φg g₁) t₁) (bg g₁ - (t₁' - ag (opp g₁))) :=
        harg.symm ▸ (hΦg_us g₁).hasDerivAt ht₁_ab
      have hd0 : HasDerivAt (fun u ↦ Φg g₁ (bg g₁ - (u - ag (opp g₁))))
          ((-1 : ℝ) • deriv (Φg g₁) t₁) t₁' := by
        simpa [Function.comp_def] using hΦd.scomp t₁' hsub
      rw [hd0.deriv, neg_one_smul]
    exact hne2 (germ_same_dir_eq hMsub hregM hopenM hVmem hM_eq hsigma_eq hag hbg hDg_eq hΦg_us
      hΦg_start ht₂ ht₁'_in (hEq.trans hv'.symm) (by rw [hd', hneg, neg_neg]))

private lemma glued_germ_arc_props {M : Set ℂ} {v₁ v₂ : ℂ}
    {h₁ : LocalHalfArc M v₁} {h₂ : LocalHalfArc M v₂} {D : Set ℝ} {Φ : ℝ → ℂ} {a b : ℝ}
    (hDo : IsOpen D) (hC1 : ContDiffOn ℝ 1 Φ D) (hU : ∀ t ∈ D, ‖deriv Φ t‖ = 1)
    (ha : a = -h₁.L / 2) (hb : h₁.L / 2 ≤ b) (hD_eq : D = Ioo a b) (hinj : InjOn Φ D)
    (hstart : ∀ u ∈ Ioo 0 h₁.L, Φ (a + u) = h₁.η u) (hL₂ : h₂.L ≤ b - a)
    (hend : ∀ u ∈ Ioo 0 h₂.L, Φ (b - u) = h₂.η u) :
    let γ := glueGermArc h₁ h₂ Φ a b
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, deriv γ t ≠ 0) ∧ InjOn γ (Ioo 0 1) ∧
      γ 0 = v₁ ∧ γ 1 = v₂ ∧ γ '' Ioo 0 1 = Φ '' D := by
  dsimp only
  set γ := glueGermArc h₁ h₂ Φ a b; set ℓ := b - a
  have hℓpos : 0 < ℓ := by linarith [ha, hb, h₁.hL]
  have hst : γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ h₁.η (ℓ * t) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (div_pos h₁.hL hℓpos)] with t ht
    dsimp only [γ, glueGermArc]; split_ifs with hle hlt
    · rfl
    · exact hstart (ℓ * t) ⟨mul_pos hℓpos (not_le.1 hle), (lt_div_iff₀' hℓpos).1 ht.2⟩
    · exfalso
      have : h₁.L / ℓ ≤ 1 := (div_le_one hℓpos).2 (by linarith [ha, hb, h₁.hL])
      linarith [ht.2, not_lt.1 hlt]
  have hen : γ =ᶠ[𝓝 (1 : ℝ)] fun t ↦ h₂.η (ℓ * (1 - t)) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self 1 (div_pos h₂.hL hℓpos))
      (show (1 : ℝ) < 2 by norm_num)] with t ht
    dsimp only [γ, glueGermArc]; split_ifs with hle hlt
    · exfalso; have : h₂.L / ℓ ≤ 1 := (div_le_one hℓpos).2 hL₂; linarith [ht.1]
    · rw [show a + ℓ * t = b - ℓ * (1 - t) by dsimp [ℓ]; ring]
      exact hend (ℓ * (1 - t)) ⟨mul_pos hℓpos (sub_pos.2 hlt),
        (lt_div_iff₀' hℓpos).1 (by linarith [ht.1])⟩
    · rfl
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, γ =ᶠ[𝓝 t] fun u ↦ Φ (a + ℓ * u) := fun t ht ↦ by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    dsimp only [γ, glueGermArc, ℓ]; simp only [not_le.2 hu.1, hu.2, ↓reduceIte]
  have hC1_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t ∧ deriv γ t ≠ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt0
    · have hmul : HasDerivAt (fun u : ℝ ↦ ℓ * u) ℓ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ℓ
      have hd : HasDerivAt (fun u ↦ h₁.η (ℓ * u)) (ℓ • deriv h₁.η 0) 0 := by
        have hη0 := (h₁.hC1.differentiable one_ne_zero (ℓ * 0)).hasDerivAt
        simpa [Function.comp_def, mul_zero] using hη0.scomp 0 hmul
      refine ⟨((h₁.hC1.comp (contDiff_const.mul contDiff_id)).contDiffAt).congr_of_eventuallyEq
        hst, ?_⟩
      rw [hst.deriv_eq, hd.deriv]
      exact smul_ne_zero hℓpos.ne' (norm_ne_zero_iff.1 (by rw [h₁.hunit]; exact one_ne_zero))
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · have haff : HasDerivAt (fun u : ℝ ↦ ℓ * (1 - u)) (-ℓ) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul ℓ
        have hd : HasDerivAt (fun u ↦ h₂.η (ℓ * (1 - u))) ((-ℓ) • deriv h₂.η 0) 1 := by
          simpa [Function.comp_def, sub_self, mul_zero] using
            (h₂.hC1.differentiable one_ne_zero (ℓ * (1 - 1))).hasDerivAt.scomp 1 haff
        refine ⟨((h₂.hC1.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
          |>.contDiffAt).congr_of_eventuallyEq hen, ?_⟩
        rw [hen.deriv_eq, hd.deriv]
        exact smul_ne_zero (neg_ne_zero.2 hℓpos.ne')
          (norm_ne_zero_iff.1 (by rw [h₂.hunit]; exact one_ne_zero))
      · have huD : a + ℓ * t ∈ D := hD_eq ▸ ⟨by nlinarith, by dsimp [ℓ]; nlinarith⟩
        have haff : HasDerivAt (fun u : ℝ ↦ a + ℓ * u) ℓ t := by
          simpa using ((hasDerivAt_id t).const_mul ℓ).const_add a
        have hd : HasDerivAt (fun u ↦ Φ (a + ℓ * u)) (ℓ • deriv Φ (a + ℓ * t)) t := by
          have hΦd := ((hC1.contDiffAt (hDo.mem_nhds huD)).differentiableAt one_ne_zero).hasDerivAt
          simpa [Function.comp_def] using hΦd.scomp t haff
        refine ⟨(((hC1.contDiffAt (hDo.mem_nhds huD)).comp t
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).congr_of_eventuallyEq
            (hmid t ⟨hgt0, hlt1⟩)), ?_⟩
        rw [(hmid t ⟨hgt0, hlt1⟩).deriv_eq, hd.deriv]
        exact smul_ne_zero hℓpos.ne' (norm_ne_zero_iff.1 (by rw [hU _ huD]; exact one_ne_zero))
  have himg : γ '' Ioo 0 1 = Φ '' D := by
    ext z; simp only [mem_image, hD_eq, mem_Ioo]; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨a + ℓ * t, ⟨by nlinarith, by dsimp [ℓ]; nlinarith⟩, ?_⟩
      dsimp only [γ, glueGermArc, ℓ]; simp only [not_le.2 h0, h1, ↓reduceIte]
    · rintro ⟨u, ⟨hau, hbu⟩, rfl⟩
      have h0 : 0 < (u - a) / ℓ := div_pos (sub_pos.2 hau) hℓpos
      have h1 : (u - a) / ℓ < 1 := (div_lt_one hℓpos).2 (by dsimp [ℓ]; linarith)
      refine ⟨(u - a) / ℓ, ⟨h0, h1⟩, ?_⟩
      dsimp only [γ, glueGermArc]; simp only [not_le.2 h0, h1, ↓reduceIte]
      change Φ (a + ℓ * ((u - a) / ℓ)) = Φ u
      rw [mul_div_cancel₀ _ hℓpos.ne', add_sub_cancel]
  refine ⟨fun t ht ↦ (hC1_at t ht).1.contDiffWithinAt, fun t ht ↦ (hC1_at t ht).2,
    fun s hs t ht hst ↦ ?_,
    by dsimp only [γ, glueGermArc, ℓ]; simp only [le_refl, ↓reduceIte, mul_zero]; exact h₁.h0,
    by dsimp only [γ, glueGermArc, ℓ]
       simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte, sub_self, mul_zero]
       exact h₂.h0,
    himg⟩
  dsimp only [γ, glueGermArc, ℓ] at hst
  simp only [not_le.2 hs.1, hs.2, not_le.2 ht.1, ht.2, ↓reduceIte] at hst
  exact mul_left_cancel₀ hℓpos.ne' (add_left_cancel (hinj
    (hD_eq ▸ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    (hD_eq ▸ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) hst))

private lemma exists_jordanLoop_of_rem {K M K₀ : Set ℂ} {V : Finset ℂ}
    (hKcomp : IsCompact K) (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x})
    {Ltot : ℝ}
    (hlen_open : ∀ {D : Set ℝ} {Φ : ℝ → ℂ}, IsOpen D → Convex ℝ D → (0 : ℝ) ∈ D →
      ContDiffOn ℝ 1 Φ D → (∀ t ∈ D, ‖deriv Φ t‖ = 1) → (∀ t ∈ D, Φ t ∈ M) → InjOn Φ D →
      ∀ t ∈ D, |t| ≤ Ltot)
    (hV_sub_K₀ : (V : Set ℂ) ⊆ K₀) (hK₀_cl : IsClosed K₀)
    (hK₀_open_in_K : ∀ z ∈ K₀, ∃ r > 0, K ∩ ball z r ⊆ K₀)
    {x : ℂ} (hx : x ∈ K \ K₀) :
    ∃ Lx : Set ℂ, x ∈ Lx ∧ Lx ⊆ K \ K₀ ∧ TauCeti.IsJordanCurve Lx ∧
      (∀ z ∈ Lx, IsC1RegularArcPoint Lx z) ∧ ∃ r > 0, K ∩ ball x r ⊆ Lx := by
  have hxM : x ∈ M :=
    hM_eq ▸ ⟨hx.1, fun hxV ↦ hx.2 (hV_sub_K₀ (Finset.mem_coe.2 ((hVmem x).2 hxV)))⟩
  obtain ⟨δ, _, hδ, _, α, hαC1, hαu, _, hα0, hαM, _⟩ :=
    exists_unitSpeed_chart_of_regular (hregM x hxM) (hopenM x hxM)
  obtain ⟨Dx, Φx, hDo, hDc, h0D, hC1, hU, hM, hΦ0, hΦd0, hmax, hright, _⟩ :=
    exists_maximal_unitSpeed hKcomp hMsub hregM hopenM
      ⟨δ, hδ, α, ⟨by linarith, hαC1.contDiffOn, fun u _ ↦ hαu u,
        fun u hu ↦ hαM ⟨u, Ioo_subset_Icc_self hu, rfl⟩⟩, hα0, rfl⟩
  have hdisj_K₀ : ∀ t ∈ Dx, Φx t ∉ K₀ := fun t htD htK₀ ↦ by
    let Shit : Set ℝ := {r ∈ Dx | Φx r ∈ K₀}
    have hSo : IsOpen Shit := Metric.isOpen_iff.2 fun r ⟨hrD, hrK₀⟩ ↦ by
      obtain ⟨ρ, hρ, hρK₀⟩ := hK₀_open_in_K (Φx r) hrK₀
      obtain ⟨η₁, hη₁, hb₁⟩ := Metric.mem_nhds_iff.1 <|
        (hC1.continuousOn.continuousAt (hDo.mem_nhds hrD)).preimage_mem_nhds (ball_mem_nhds _ hρ)
      obtain ⟨η₂, hη₂, hb₂⟩ := Metric.isOpen_iff.1 hDo r hrD
      exact ⟨min η₁ η₂, lt_min hη₁ hη₂, fun w hw ↦
        ⟨hb₂ (ball_subset_ball (min_le_right _ _) hw),
          hρK₀ ⟨hMsub (hM w (hb₂ (ball_subset_ball (min_le_right _ _) hw))),
            hb₁ (ball_subset_ball (min_le_left _ _) hw)⟩⟩⟩
    have hSc : IsOpen (Dx \ Shit) := by
      have heq : Dx \ Shit = Dx ∩ Φx ⁻¹' K₀ᶜ := by
        ext r; simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff, Shit]
        exact ⟨fun ⟨hr, hn⟩ ↦ ⟨hr, fun h0 ↦ hn ⟨hr, h0⟩⟩, fun ⟨hr, hn⟩ ↦ ⟨hr, fun h ↦ hn h.2⟩⟩
      rw [heq]; exact hC1.continuousOn.isOpen_inter_preimage hDo hK₀_cl.isOpen_compl
    obtain ⟨z, _, hz1, hz2⟩ := hDc.isPreconnected Shit (Dx \ Shit) hSo hSc
      (fun r hr ↦ (em (r ∈ Shit)).imp id fun h ↦ ⟨hr, h⟩)
      ⟨t, htD, htD, htK₀⟩ ⟨0, h0D, h0D, fun h ↦ hx.2 (hΦ0 ▸ h.2)⟩
    exact hz2.2 hz1
  have hnotinj : ¬ InjOn Φx Dx := fun hinj ↦ by
    have hbdd : BddAbove Dx := ⟨Ltot, fun t htD ↦
      le_trans (le_abs_self t) (hlen_open hDo hDc h0D hC1 hU hM hinj t htD)⟩
    obtain ⟨w, hwKM, hwtend⟩ := hright hbdd
    have hwV : w ∈ V :=
      (hVmem w).2 ⟨hwKM.1, fun hreg ↦ hwKM.2 (hM_eq ▸ ⟨hwKM.1, fun hv ↦ hv.2 hreg⟩)⟩
    obtain ⟨r₀, hr₀, hr₀K₀⟩ := hK₀_open_in_K w (hV_sub_K₀ (Finset.mem_coe.2 hwV))
    obtain ⟨η, hη, hηball⟩ := Metric.mem_nhdsWithin_iff.1 (hwtend.eventually (ball_mem_nhds w hr₀))
    obtain ⟨t, htD, htt⟩ := exists_lt_of_lt_csSup ⟨0, h0D⟩ (sub_lt_self (sSup Dx) hη)
    have htlt : t < sSup Dx := by
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hDo t htD
      have ht1 : t + δ₁ / 2 ∈ Dx := hball (by
        rw [mem_ball, Real.dist_eq, show t + δ₁ / 2 - t = δ₁ / 2 by ring, abs_of_pos (half_pos hδ₁)]
        linarith)
      linarith [le_csSup hbdd ht1]
    exact hdisj_K₀ t htD (hr₀K₀ ⟨hMsub (hM t htD), hηball ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩, htlt⟩⟩)
  obtain ⟨hDu, P, hPpos, _, _, _, hJC, hregL, hopenL⟩ :=
    periodic_jordanCurve_of_noninj hMsub hregM hopenM hDo hDc h0D hC1 hU hM
      (fun a b β ha hb hβ h0 hd ↦ hmax a b β ha hb hβ (h0.trans hΦ0) (hd.trans hΦd0)) hnotinj
  have hxL : x ∈ Φx '' Icc 0 P := ⟨0, ⟨le_rfl, hPpos.le⟩, hΦ0⟩
  obtain ⟨r, hr, hloc⟩ := hopenL x hxL
  exact ⟨Φx '' Icc 0 P, hxL, fun _ ⟨t, _, h⟩ ↦ h ▸
    ⟨hMsub (hM t (hDu ▸ mem_univ t)), hdisj_K₀ t (hDu ▸ mem_univ t)⟩, hJC, hregL, r, hr, hloc⟩

/-! ### Main compactness theorem: compact $C^1$ trichotomy implies finite $C^1$ curve network -/

/-- **Compact $C^1$ Curve-Network Decomposition.** Every compact planar set `K ⊆ ℂ` whose points
each satisfy the local $C^1$ trichotomy (regular arc point, loose end, or triple junction) is a
finite $C^1$ curve network (`MeasureTheory.IsMSC1Network K`). -/
theorem isMSC1Network_of_isCompact_c1_trichotomy {K : Set ℂ} (hKcomp : IsCompact K)
    (htri : ∀ x ∈ K, IsC1RegularArcPoint K x ∨ IsC1LooseEnd K x ∨ IsC1TripleJunction K x) :
    IsMSC1Network K := by
  classical
  set Vset : Set ℂ := {x ∈ K | ¬ IsC1RegularArcPoint K x}; set M : Set ℂ := K \ Vset
  have hMsub : M ⊆ K := sdiff_subset
  obtain ⟨hregM, hopenM, hVpunc, hVfin⟩ := exists_finite_singular_vertices hKcomp htri
  let V : Finset ℂ := hVfin.toFinset
  have hVmem : ∀ z, z ∈ V ↔ z ∈ K ∧ ¬ IsC1RegularArcPoint K z := fun z ↦ hVfin.mem_toFinset
  obtain ⟨Ltot, hlen_open⟩ := exists_unitSpeed_compact_length_bound hKcomp htri rfl
  choose rV hrV_pos rV' hrV'_pos hrV'_le HV hHV_disj hHV_loc hrV'_far using
    fun v : V ↦ exists_vertex_germ_charts htri hVmem (fun w hw hnr ↦ hVpunc w ⟨hw, hnr⟩) v
  let H : (g : Germ K V) → LocalHalfArc M g.1.1 := fun g ↦ HV g.1 g.2
  choose Dg Φg hDg_o hDg_c hDg_0 hΦg_C1 hΦg_U hΦg_M hΦg_max ag bg hag hbg hDg_eq hΦg_inj
    hΦg_start opp hopp_le hΦg_end using fun g : Germ K V ↦
      exists_germ_maximal_extension hKcomp hMsub hregM hopenM hVmem rfl hlen_open
        hrV'_pos hrV'_le hHV_disj hHV_loc hrV'_far g
  have hΦg_us : ∀ g : Germ K V, UnitSpeedIn M (ag g) (bg g) (Φg g) := fun g ↦
    ⟨by linarith [hag g, hbg g, (H g).hL], (hΦg_C1 g).mono (hDg_eq g ▸ subset_rfl),
      fun t ht ↦ hΦg_U g t (hDg_eq g ▸ ht), fun t ht ↦ hΦg_M g t (hDg_eq g ▸ ht)⟩
  have hsigma_eq : ∀ {g₁ g₂ : Germ K V} {u₀ : ℝ}, g₁.1 = g₂.1 → (H g₁).η u₀ = (H g₂).η u₀ →
      u₀ ∈ Ioc 0 (H g₁).L → u₀ ∈ Ioc 0 (H g₂).L → g₁ = g₂ := by
    rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ u₀ hv hEq hu₁ hu₂
    dsimp only at hv; subst hv; congr 1; by_contra hne
    exact disjoint_left.1 (hHV_disj v₁ i₁ i₂ hne) ⟨u₀, hu₁, rfl⟩ ⟨u₀, hu₂, hEq.symm⟩
  have hrev_eq := fun g ↦ germ_rev_eq hVmem rfl hDg_o hΦg_C1 hΦg_U hΦg_M hΦg_max
    hag hbg hDg_eq hΦg_start hopp_le hΦg_end g
  obtain ⟨hopp_invol, hopp_ne⟩ :=
    germ_opp_invol_and_ne hsigma_eq hag hbg hDg_eq hΦg_inj hΦg_start hΦg_end hrev_eq
  have hgerm_disj : ∀ g₁ g₂ : Germ K V, g₂ ≠ g₁ → g₂ ≠ opp g₁ →
      Disjoint (Φg g₁ '' Dg g₁) (Φg g₂ '' Dg g₂) := fun _ _ hne1 hne2 ↦
    germ_image_disjoint hMsub hregM hopenM hVmem rfl hsigma_eq hDg_o hag hbg hDg_eq hΦg_us
      hΦg_start hrev_eq hne1 hne2
  let eGerm : Germ K V ≃ Fin (Fintype.card (Germ K V)) := Fintype.equivFin (Germ K V)
  let PosGerm := {g : Germ K V // (eGerm g).1 < (eGerm (opp g)).1}
  let m : ℕ := Fintype.card PosGerm
  let eArc : Fin m ≃ PosGerm := (Fintype.equivFin PosGerm).symm
  let γ : Fin m → ℝ → ℂ := fun i ↦
    glueGermArc (H (eArc i).1) (H (opp (eArc i).1)) (Φg (eArc i).1) (ag (eArc i).1) (bg (eArc i).1)
  have hγ_props : ∀ i : Fin m,
      ContDiffOn ℝ 1 (γ i) (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, deriv (γ i) t ≠ 0) ∧
      InjOn (γ i) (Ioo 0 1) ∧ γ i 0 = (eArc i).1.1.1 ∧ γ i 1 = (opp (eArc i).1).1.1 ∧
      γ i '' Ioo 0 1 = Φg (eArc i).1 '' Dg (eArc i).1 := fun i ↦
    glued_germ_arc_props (hDg_o (eArc i).1) (hΦg_C1 (eArc i).1) (hΦg_U (eArc i).1)
      (hag (eArc i).1) (hbg (eArc i).1) (hDg_eq (eArc i).1) (hΦg_inj (eArc i).1)
      (hΦg_start (eArc i).1) (hopp_le (eArc i).1) (hΦg_end (eArc i).1)
  let K₀ : Set ℂ := (V : Set ℂ) ∪ ⋃ i : Fin m, γ i '' Icc 0 1
  have hgerm_in_K₀ : ∀ g : Germ K V, Φg g '' Dg g ⊆ K₀ := fun g ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (eGerm.injective.ne (hopp_ne g).symm)) with hlt | hgt
    · let i : Fin m := eArc.symm ⟨g, hlt⟩
      exact fun z hz ↦ Or.inr (mem_iUnion.2 ⟨i, image_mono Ioo_subset_Icc_self
        (by rw [(hγ_props i).2.2.2.2.2]; simpa [i] using hz)⟩)
    · let i : Fin m := eArc.symm ⟨opp g, by simpa [hopp_invol] using hgt⟩
      rintro z ⟨u, hu, rfl⟩; rw [hDg_eq g] at hu
      have hs : bg g - u ∈ Ioo 0 (bg g - ag g) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hz' : Φg g u ∈ Φg (opp g) '' Dg (opp g) :=
        ⟨ag (opp g) + (bg g - u),
          hDg_eq (opp g) ▸ ⟨by linarith [hs.1], by linarith [(hrev_eq g).1, hs.2]⟩,
          by simpa using (hrev_eq g).2 (bg g - u) hs⟩
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono Ioo_subset_Icc_self
        (by rw [(hγ_props i).2.2.2.2.2]; simpa [i] using hz')⟩)
  have hK₀_sub : K₀ ⊆ K := union_subset (fun z hz ↦ ((hVmem z).1 hz).1) <|
    iUnion_subset fun i _ ⟨t, ht, h⟩ ↦ h ▸ by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [(hγ_props i).2.2.2.1]; exact ((hVmem _).1 (eArc i).1.1.2).1
      · rcases eq_or_lt_of_le ht.2 with rfl | h1
        · rw [(hγ_props i).2.2.2.2.1]; exact ((hVmem _).1 (opp (eArc i).1).1.2).1
        · have hz : γ i t ∈ Φg (eArc i).1 '' Dg (eArc i).1 :=
            (hγ_props i).2.2.2.2.2 ▸ ⟨t, ⟨h0, h1⟩, rfl⟩
          obtain ⟨u, hu, huEq⟩ := hz; exact huEq ▸ hMsub (hΦg_M _ u hu)
  have hV_open_K₀ : ∀ v : V, ∃ r > 0, K ∩ ball v.1 r ⊆ K₀ := fun v ↦
    ⟨rV v, hrV_pos v, fun w hw ↦ by
      obtain ⟨_, ⟨j, rfl⟩, u, hu, rfl⟩ := hHV_loc v hw
      rcases eq_or_lt_of_le hu.1 with rfl | hupos
      · rw [(HV v j).h0]; exact Or.inl (Finset.mem_coe.2 v.2)
      · exact hgerm_in_K₀ ⟨v, j⟩ ⟨ag ⟨v, j⟩ + u,
          hDg_eq _ ▸ ⟨by linarith, by linarith [hag ⟨v, j⟩, hbg ⟨v, j⟩, hu.2]⟩,
          hΦg_start ⟨v, j⟩ u ⟨hupos, hu.2⟩⟩⟩
  have hK₀_open_in_K : ∀ z ∈ K₀, ∃ r > 0, K ∩ ball z r ⊆ K₀ := fun z hz ↦ by
    rcases hz with hzV | ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    · exact hV_open_K₀ ⟨z, Finset.mem_coe.1 hzV⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact hV_open_K₀ ⟨γ i 0, (hγ_props i).2.2.2.1 ▸ (eArc i).1.1.2⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | h1
        · exact hV_open_K₀ ⟨γ i 1, (hγ_props i).2.2.2.2.1 ▸ (opp (eArc i).1).1.2⟩
        · have hz : γ i t ∈ Φg (eArc i).1 '' Dg (eArc i).1 :=
            (hγ_props i).2.2.2.2.2 ▸ ⟨t, ⟨h0, h1⟩, rfl⟩
          obtain ⟨u, hu, huEq⟩ := hz
          obtain ⟨r, hr, hloc, _⟩ := open_in_K_of_unitSpeed_image hMsub hregM hopenM
            (hΦg_us (eArc i).1) (hDg_eq _ ▸ hu)
          exact ⟨r, hr, fun w hw ↦ hgerm_in_K₀ (eArc i).1 (hDg_eq _ ▸ hloc (huEq ▸ hw))⟩
  have hK₀_cl : IsClosed K₀ := (V.finite_toSet.isClosed).union <| isClosed_iUnion_of_finite fun j ↦
    (isCompact_Icc.image_of_continuousOn (hγ_props j).1.continuousOn).isClosed
  have hKrem_comp : IsCompact (K \ K₀) := by
    choose r0 hr0 hr0_sub using fun z : K₀ ↦ hK₀_open_in_K z.1 z.2
    have heq : K \ K₀ = K \ ⋃ z : K₀, ball z.1 (r0 z) := by
      ext z; simp only [Set.mem_sdiff, mem_iUnion]
      exact ⟨fun ⟨hzK, hz0⟩ ↦ ⟨hzK, fun ⟨w, hwb⟩ ↦ hz0 (hr0_sub w ⟨hzK, hwb⟩)⟩,
        fun ⟨hzK, hzU⟩ ↦ ⟨hzK, fun hz0 ↦ hzU ⟨⟨z, hz0⟩, mem_ball_self (hr0 ⟨z, hz0⟩)⟩⟩⟩
    rw [heq]; exact hKcomp.diff (isOpen_iUnion fun _ ↦ isOpen_ball)
  choose Lx hxLx hLx_sub hLx_JC hLx_reg rLx hrLx hLx_loc using fun x : ↑(K \ K₀) ↦
    exists_jordanLoop_of_rem hKcomp hMsub hregM hopenM hVmem rfl hlen_open subset_union_left
      hK₀_cl hK₀_open_in_K x.2
  obtain ⟨T, hTcov⟩ := hKrem_comp.elim_finite_subcover (fun x : ↑(K \ K₀) ↦ ball x.1 (rLx x))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrLx ⟨x, hx⟩)⟩
  let eL : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let L : Fin (Fintype.card T) → Set ℂ := fun j ↦ Lx (eL j).1
  refine isMSC1Network_def.2 ⟨V, m, γ, Fintype.card T, L, ?_,
    fun i ↦ (hγ_props i).1, fun i ↦ (hγ_props i).2.1, fun i ↦ (hγ_props i).2.2.1,
    fun i ↦ ⟨(hγ_props i).2.2.2.1 ▸ (eArc i).1.1.2, (hγ_props i).2.2.2.2.1 ▸ (opp (eArc i).1).1.2⟩,
    fun i ↦ disjoint_left.2 fun z hz hzV ↦ by
      obtain ⟨u, hu, rfl⟩ := (hγ_props i).2.2.2.2.2 ▸ hz; exact (hΦg_M _ u hu).2 ((hVmem _).1 hzV),
    fun i j hij ↦ by
      rw [(hγ_props i).2.2.2.2.2, (hγ_props j).2.2.2.2.2]
      refine hgerm_disj (eArc i).1 (eArc j).1
        (fun hEq ↦ hij (eArc.injective (Subtype.ext hEq.symm))) (fun hEq ↦ ?_)
      have h1 := (eArc i).2; have h2 := (eArc j).2; rw [hEq, hopp_invol] at h2; omega,
    fun j ↦ ⟨hLx_JC (eL j).1, hLx_reg (eL j).1⟩, fun v hv ↦ ?_⟩
  · refine Subset.antisymm (fun z hzK ↦ ?_) (union_subset hK₀_sub <|
      iUnion_subset fun j ↦ (hLx_sub (eL j).1).trans sdiff_subset)
    by_cases hz0 : z ∈ K₀
    · exact Or.inl hz0
    · obtain ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hxT, rfl⟩, hzb⟩⟩ := hTcov ⟨hzK, hz0⟩
      exact Or.inr (mem_iUnion.2 ⟨eL.symm ⟨x, hxT⟩, by simpa [L] using hLx_loc x ⟨hzK, hzb⟩⟩)
  · by_cases hloose : IsC1LooseEnd K v
    · exact Or.inl hloose
    · right
      have hdeg : germDeg K v = 3 := by simp [germDeg, hloose]
      let inc : Fin 3 → Fin m × Bool := fun r ↦
        let g : Germ K V := ⟨⟨v, hv⟩, (finCongr hdeg).symm r⟩
        if hlt : (eGerm g).1 < (eGerm (opp g)).1 then (eArc.symm ⟨g, hlt⟩, false)
        else (eArc.symm ⟨opp g, by
          rw [hopp_invol]
          exact lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne (eGerm.injective.ne (hopp_ne g)))⟩,
          true)
      have hinc_mem : ∀ r : Fin 3, inc r ∈ Finset.univ.filter
          (fun e : Fin m × Bool ↦ cond e.2 (γ e.1 1) (γ e.1 0) = v) := fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc]
        split_ifs with hlt
        · simp only [Bool.cond_false, (hγ_props _).2.2.2.1, Equiv.apply_symm_apply]
        · simp only [Bool.cond_true, (hγ_props _).2.2.2.2.1, Equiv.apply_symm_apply, hopp_invol]
      have hinc_inj : Function.Injective inc := fun r₁ r₂ hEq ↦ by
        set g₁ : Germ K V := ⟨⟨v, hv⟩, (finCongr hdeg).symm r₁⟩
        set g₂ : Germ K V := ⟨⟨v, hv⟩, (finCongr hdeg).symm r₂⟩
        have hgeq : g₁ = g₂ := by
          dsimp only [inc] at hEq; split_ifs at hEq with h1 h2 h2
          · exact congrArg Subtype.val (eArc.symm.injective (Prod.mk.inj hEq).1)
          · exact False.elim (Bool.false_ne_true (Prod.mk.inj hEq).2)
          · exact False.elim (Bool.false_ne_true.symm (Prod.mk.inj hEq).2)
          · have := congrArg opp (congrArg Subtype.val (eArc.symm.injective (Prod.mk.inj hEq).1))
            rwa [hopp_invol, hopp_invol] at this
        exact (finCongr hdeg).symm.injective (eq_of_heq (Sigma.mk.inj_iff.1 hgeq).2)
      have hcard : 3 ≤ (Finset.univ.filter
          (fun e : Fin m × Bool ↦ cond e.2 (γ e.1 1) (γ e.1 0) = v)).card := by
        simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 3)))
          inc (fun r _ ↦ hinc_mem r) (fun _ _ _ _ h ↦ hinc_inj h)
      omega

/-! ### positive witnesses (under standard Lean axioms)-/

/-- Witness: applying `MeasureTheory.isMSC1Network_of_isCompact_c1_trichotomy` to the compact unit
segment `Complex.ofReal '' Icc 0 1` recovers `MeasureTheory.IsMSC1Network`. -/
theorem isMSC1Network_unitSegment_via_compact_trichotomy :
    IsMSC1Network (Complex.ofReal '' Icc (0 : ℝ) 1) := by
  refine isMSC1Network_of_isCompact_c1_trichotomy
    (isCompact_Icc.image Complex.continuous_ofReal) fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := hx
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact Or.inr (Or.inl (by simpa using isC1LooseEnd_unitSegment_zero))
  · rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr (Or.inl (by simpa using isC1LooseEnd_unitSegment_one))
    · left
      set δ : ℝ := min t (1 - t) / 2
      have hδ : 0 < δ := half_pos (lt_min h0 (sub_pos.2 h1))
      have hδt : δ ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left t (1 - t)) (by norm_num)
      have hδ1t : δ ≤ (1 - t) / 2 :=
        div_le_div_of_nonneg_right (min_le_right t (1 - t)) (by norm_num)
      have hbd : ∀ s : ℝ, |s| = 1 → (Complex.ofReal (t + δ * s)) ∉ ball (Complex.ofReal t) δ := by
        intro s hs; rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        simp [hs, abs_of_pos hδ]
      refine isC1RegularArcPoint_def.2 ⟨⟨t, ht, rfl⟩, δ, hδ, fun s ↦ Complex.ofReal (t + δ * s),
        ((Complex.ofRealCLM.contDiff (n := 1)).comp
          (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn,
        fun s₁ _ s₂ _ h12 ↦
          mul_left_cancel₀ hδ.ne' (add_left_cancel (Complex.ofReal_injective h12)),
        fun s _ ↦ ?_, by simp, hbd (-1) (by norm_num), hbd 1 (by norm_num),
        fun _ ⟨s, hs, h⟩ ↦ h ▸ ⟨t + δ * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩,
        fun _ ⟨⟨u, _, hEq⟩, hzb⟩ ↦ ?_⟩
      · have haff : HasDerivAt (fun u : ℝ ↦ t + δ * u) δ s := by
          simpa using ((hasDerivAt_id s).const_mul δ).const_add t
        have hd : HasDerivAt (fun u : ℝ ↦ Complex.ofReal (t + δ * u)) (Complex.ofReal δ) s := by
          simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s haff
        rw [hd.deriv]; exact Complex.ofReal_ne_zero.2 hδ.ne'
      · subst hEq
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt] at hzb
        exact ⟨(u - t) / δ, ⟨(lt_div_iff₀ hδ).2 (by linarith [hzb.1]),
          (div_lt_iff₀ hδ).2 (by linarith [hzb.2])⟩,
          by dsimp only; rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel]⟩

/-- Witness: applying `MeasureTheory.isMSC1Network_of_isCompact_c1_trichotomy` to the compact unit
circle `Metric.sphere 0 1` recovers `MeasureTheory.IsMSC1Network`. -/
theorem isMSC1Network_unitSphere_via_compact_trichotomy :
    IsMSC1Network (sphere (0 : ℂ) 1) :=
  isMSC1Network_of_isCompact_c1_trichotomy (isCompact_sphere 0 1) fun _ hx ↦
    Or.inl (isC1RegularArcPoint_unitSphere hx)

end MeasureTheory
