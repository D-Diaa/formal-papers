module

public import PaperLib.Geometry.Packing.DevelopingCirclePacking

import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Existence of Developing Circle Packings

This module proves `exists_isDevelopingPacking`: for every finite combinatorial triangulation with
boundary `(M, d_out)` and every hyperbolic radius assignment `s : V → [0, 1)` satisfying
`vertexAngleSum M s v = 2 * π` at every interior vertex, there exists a developing circle packing
`IsDevelopingPacking M d_out s c r`.

The proof proceeds by strong induction on `Nat.card V`:
- Base case `Nat.card V = 3`: `exists_isDevelopingPacking_card_three`.
- Outer chord case: split `(M, d_out)` along an outer-face chord via `PlanarMap.splitAlongChord`,
  apply the induction hypothesis to both pieces, and glue along the chord using
  `exists_diskMobius_of_tangent_pair`.
- No-chord case: delete an outer vertex `v₂ = (M.facePerm⁻¹ d_out).fst`, apply the induction
  hypothesis to `(M', d_out')`, construct the unique third disk for each triangle incident to `v₂`
  via `existsUnique_third_disk`, and prove all such disks coincide by recentering each intermediate
  (interior) neighbor to `0` and telescoping `unitDir_div_eq_exp_ccwAngle` around its rotation
  cycle using `vertexAngleSum M s u = 2 * π`.

## Main results

* `PaperLib.CirclePacking.exists_isDevelopingPacking`: existence of a developing circle packing.
-/

public section

open SimpleGraph Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

section Helpers

variable {V : Type*}

/-- Two disks externally tangent to the origin disk `B(0, r₀)` (`0 < r₀ < 1`) inside
`closedUnitDisk` with the same `diskParam` have the same Euclidean radius. -/
private lemma radius_eq_of_origin_tangent_param_eq {c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ < 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha₁ : ‖c₁‖ + r₁ ≤ 1) (ha₂ : ‖c₂‖ + r₂ ≤ 1)
    (h01 : ‖c₁‖ = r₀ + r₁) (h02 : ‖c₂‖ = r₀ + r₂)
    (hpar : diskParam c₁ r₁ = diskParam c₂ r₂) : r₁ = r₂ := by
  have hd1 : 0 < (1 + r₁) ^ 2 - (r₀ + r₁) ^ 2 := by
    have := diskParam_denom_pos hr₁ ha₁; rwa [h01] at this
  have hd2 : 0 < (1 + r₂) ^ 2 - (r₀ + r₂) ^ 2 := by
    have := diskParam_denom_pos hr₂ ha₂; rwa [h02] at this
  rw [diskParam_def, diskParam_def, h01, h02] at hpar
  have hcross :
      ((1 - r₁) ^ 2 - (r₀ + r₁) ^ 2) * ((1 + r₂) ^ 2 - (r₀ + r₂) ^ 2) =
      ((1 - r₂) ^ 2 - (r₀ + r₂) ^ 2) * ((1 + r₁) ^ 2 - (r₀ + r₁) ^ 2) :=
    (div_eq_div_iff hd1.ne' hd2.ne').mp hpar
  have hdiff : 4 * (1 - r₀ ^ 2) * (r₂ - r₁) = 0 := by linarith
  have hpos : 0 < 4 * (1 - r₀ ^ 2) := by nlinarith
  have hsub : r₂ - r₁ = 0 := (mul_eq_zero.mp hdiff).resolve_left hpos.ne'
  linarith

/-- In a `ChordSplit`, every dart on the outer face of `cs.M₁` other than the chord dart `e₁`
lifts a dart of the original outer face `b_u`. -/
private lemma chordSplit_outer_dart₁ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    ∀ d : (G.induce cs.V₁).Dart, cs.M₁.SameFace e₁ d →
      d = e₁ ∨ M.SameFace (dartIncl G cs.V₁ d) b_u := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁ d hsf
  have hbu_lift : ∃ d_bu : (G.induce cs.V₁).Dart,
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace d_bu e₁ := by
    rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
    · exact h1
    · exfalso
      have hsnd : b_u.snd = d₂.snd.1 := congrArg (fun d : G.Dart ↦ d.snd) hd₂.symm
      exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ := hbu_lift
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₁ d_bu).fst = e.fst
    rw [hd_bu_eq, hu]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₁.facePerm ^ k) e₁
    have hdk_sf : cs.M₁.SameFace e₁ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₁.facePerm dk
    have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₁ ∨ M.SameFace (dartIncl G cs.V₁ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bu.fst := by
        rw [hd_bu_fst]
        change (cs.M₁.facePerm dk).fst = _
        rw [cs.M₁.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bu :=
        cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bu_eq]
      exact M.sameFace_refl b_u
    · set d₀ := dartIncl G cs.V₁ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u :=
        (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]
        rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with
        ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
      · right
        have hfst_eq : dk1.fst = d₁'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₁'_eq]; rfl
        have hdk1_eq : dk1 = d₁' := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
          (hdk1_sf.symm.trans hd₁'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₁'_eq]
        exact hd₀'_sf
      · have hmem₂ : dk1.fst.1 ∈ cs.V₂ := by
          rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨dk1.fst.2, hmem₂⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · right
          have hfst_eq : dk1.fst = d_bu.fst := by rw [hd_bu_fst]; exact Subtype.ext hfst_ef
          have hdk1_eq : dk1 = d_bu := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
            (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bu_eq]
          exact M.sameFace_refl b_u
        · left
          have hfst_eq : dk1.fst = e₁.fst := Subtype.ext hfst_es
          exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hdk1_sf.symm hfst_eq

/-- Symmetric outer-dart characterization for the second piece `cs.M₂` of a `ChordSplit`. -/
private lemma chordSplit_outer_dart₂ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) :
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    ∀ d : (G.induce cs.V₂).Dart, cs.M₂.SameFace e₂ d →
      d = e₂ ∨ M.SameFace (dartIncl G cs.V₂ d) b_u := by
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₂ d hsf
  have hbw_lift : ∃ d_bw : (G.induce cs.V₂).Dart,
      dartIncl G cs.V₂ d_bw = b_w ∧ cs.M₂.SameFace d_bw e₂ := by
    rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
    · exfalso
      have hsnd : b_w.snd = d₁.snd.1 := congrArg (fun d : G.Dart ↦ d.snd) hd₁.symm
      exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.2)
    · exact h2
  obtain ⟨d_bw, hd_bw_eq, hd_bw_sf⟩ := hbw_lift
  have hd_bw_fst : d_bw.fst = ⟨e.snd, cs.e_snd_mem₂⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₂ d_bw).fst = e.snd
    rw [hd_bw_eq, hw]
  obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
  induction n with
  | zero => left; simp
  | succ k ih =>
    set dk := (cs.M₂.facePerm ^ k) e₂
    have hdk_sf : cs.M₂.SameFace e₂ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
    set dk1 := cs.M₂.facePerm dk
    have hdk1_sf : cs.M₂.SameFace e₂ dk1 :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
    rw [pow_succ', Perm.mul_apply]
    change dk1 = e₂ ∨ M.SameFace (dartIncl G cs.V₂ dk1) b_u
    rcases ih hdk_sf with hEq | hsf_k
    · right
      have hfst_eq : dk1.fst = d_bw.fst := by
        rw [hd_bw_fst]
        change (cs.M₂.facePerm dk).fst = _
        rw [cs.M₂.facePerm_fst, hEq]
      have hdk1_eq : dk1 = d_bw :=
        cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
      rw [hdk1_eq, hd_bw_eq]
      exact hface.symm
    · set d₀ := dartIncl G cs.V₂ dk
      set d₀' := M.facePerm d₀
      have hd₀'_sf : M.SameFace d₀' b_u :=
        (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
      have hfst_d₀' : d₀'.fst = dk1.fst.1 := by
        dsimp only [d₀', d₀, dk1]
        rw [M.facePerm_fst, cs.M₂.facePerm_fst]; rfl
      rcases cs.outer_mem_or d₀' hd₀'_sf with
        ⟨d₁', hd₁'_eq, _⟩ | ⟨d₂', hd₂'_eq, hd₂'_sf⟩
      · have hmem₁ : dk1.fst.1 ∈ cs.V₁ := by
          rw [← hfst_d₀', ← hd₁'_eq]; exact d₁'.fst.2
        have hinter : dk1.fst.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, dk1.fst.2⟩
        rw [cs.inter_eq] at hinter
        rcases hinter with hfst_ef | hfst_es
        · left
          have hfst_eq : dk1.fst = e₂.fst := Subtype.ext hfst_ef
          exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hdk1_sf.symm hfst_eq
        · right
          have hfst_eq : dk1.fst = d_bw.fst := by rw [hd_bw_fst]; exact Subtype.ext hfst_es
          have hdk1_eq : dk1 = d_bw := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
            (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bw_eq]
          exact hface.symm
      · right
        have hfst_eq : dk1.fst = d₂'.fst := by
          apply Subtype.ext; rw [← hfst_d₀', ← hd₂'_eq]; rfl
        have hdk1_eq : dk1 = d₂' := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
          (hdk1_sf.symm.trans hd₂'_sf.symm) hfst_eq
        rw [hdk1_eq, hd₂'_eq]
        exact hd₀'_sf

/-- Gluing step for a `ChordSplit`: given developing packings on both sides of an outer chord,
align them on the chord endpoints via `exists_diskMobius_of_tangent_pair` and glue into a
developing packing of `(M, d_out)`. -/
private lemma glue_chordSplit [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out b_u b_w e : G.Dart}
    (hsf_u : M.SameFace d_out b_u) (hface : M.SameFace b_u b_w)
    (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) {s : V → ℝ}
    (hT₂ : IsTriangulationWithBoundary cs.M₂
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩)
    {c₁ : cs.V₁ → ℂ} {r₁ : cs.V₁ → ℝ}
    {c₂ : cs.V₂ → ℂ} {r₂ : cs.V₂ → ℝ}
    (h1 : IsDevelopingPacking cs.M₁
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
      (s ∘ Subtype.val) c₁ r₁)
    (h2 : IsDevelopingPacking cs.M₂
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
      (s ∘ Subtype.val) c₂ r₂) :
    ∃ (c : V → ℂ) (r : V → ℝ), IsDevelopingPacking M d_out s c r := by
  classical
  set e₁ : (G.induce cs.V₁).Dart :=
    ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
  set e₂ : (G.induce cs.V₂).Dart :=
    ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
  have hadj₁ :
      (G.induce cs.V₁).Adj ⟨e.fst, cs.e_fst_mem₁⟩ ⟨e.snd, cs.e_snd_mem₁⟩ := e.adj
  have hadj₂ :
      (G.induce cs.V₂).Adj ⟨e.fst, cs.e_fst_mem₂⟩ ⟨e.snd, cs.e_snd_mem₂⟩ := e.adj
  obtain ⟨θ, w, hw_lt, hcf, hrf, hcs, hrs⟩ :=
    exists_diskMobius_of_tangent_pair
      (h2.r_pos ⟨e.fst, cs.e_fst_mem₂⟩) (h2.r_pos ⟨e.snd, cs.e_snd_mem₂⟩)
      (h2.norm_add_r_le_one ⟨e.fst, cs.e_fst_mem₂⟩)
      (h2.norm_add_r_le_one ⟨e.snd, cs.e_snd_mem₂⟩)
      (h2.tangent hadj₂)
      (h1.r_pos ⟨e.fst, cs.e_fst_mem₁⟩) (h1.r_pos ⟨e.snd, cs.e_snd_mem₁⟩)
      (h1.norm_add_r_le_one ⟨e.fst, cs.e_fst_mem₁⟩)
      (h1.norm_add_r_le_one ⟨e.snd, cs.e_snd_mem₁⟩)
      (h1.tangent hadj₁)
      ((h2.param_eq ⟨e.fst, cs.e_fst_mem₂⟩).trans
        (h1.param_eq ⟨e.fst, cs.e_fst_mem₁⟩).symm)
      ((h2.param_eq ⟨e.snd, cs.e_snd_mem₂⟩).trans
        (h1.param_eq ⟨e.snd, cs.e_snd_mem₁⟩).symm)
  set c₂' : cs.V₂ → ℂ := fun v ↦ diskMobiusCenter θ w (c₂ v) (r₂ v)
  set r₂' : cs.V₂ → ℝ := fun v ↦ diskMobiusRadius w (c₂ v) (r₂ v)
  have h2' : IsDevelopingPacking cs.M₂ e₂ (s ∘ Subtype.val) c₂' r₂' :=
    h2.diskMobius hT₂ θ hw_lt
  have hmem_or : ∀ v : V, v ∈ cs.V₁ ∨ v ∈ cs.V₂ := fun v ↦ by
    have : v ∈ cs.V₁ ∪ cs.V₂ := by rw [cs.union_eq]; trivial
    exact this
  let c : V → ℂ := fun v ↦ if hv : v ∈ cs.V₁ then c₁ ⟨v, hv⟩ else
    c₂' ⟨v, (hmem_or v).resolve_left hv⟩
  let r : V → ℝ := fun v ↦ if hv : v ∈ cs.V₁ then r₁ ⟨v, hv⟩ else
    r₂' ⟨v, (hmem_or v).resolve_left hv⟩
  have hc₁ : ∀ (v : V) (hv : v ∈ cs.V₁), c v = c₁ ⟨v, hv⟩ := fun v hv ↦ by
    simp [c, hv]
  have hr₁ : ∀ (v : V) (hv : v ∈ cs.V₁), r v = r₁ ⟨v, hv⟩ := fun v hv ↦ by
    simp [r, hv]
  have hc₂ : ∀ (v : V) (hv : v ∈ cs.V₂), c v = c₂' ⟨v, hv⟩ := by
    intro v hv
    by_cases hv1 : v ∈ cs.V₁
    · rw [hc₁ v hv1]
      have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1, hv⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with rfl | rfl
      · exact hcf.symm
      · exact hcs.symm
    · simp [c, hv1]
  have hr₂ : ∀ (v : V) (hv : v ∈ cs.V₂), r v = r₂' ⟨v, hv⟩ := by
    intro v hv
    by_cases hv1 : v ∈ cs.V₁
    · rw [hr₁ v hv1]
      have hinter : v ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1, hv⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with rfl | rfl
      · exact hrf.symm
      · exact hrs.symm
    · simp [r, hv1]
  -- Helper: in a 2-connected planar map, a dart and its reversal cannot lie on the same face
  have hnot_symm_sameFace : ∀ {S : Set V} (N : PlanarMap (G.induce S))
      (h2N : (G.induce S).IsVertexConnected 2) (d₀ : (G.induce S).Dart),
      ¬ N.SameFace d₀.symm d₀ := by
    intro S N h2N d₀ hsf
    have hfp : N.SameFace (N.facePerm d₀) d₀ := (N.sameFace_symm ⟨1, by rw [zpow_one]⟩)
    have hfst : (N.facePerm d₀).fst = d₀.symm.fst := by rw [N.facePerm_fst]; rfl
    have heq := N.eq_of_sameFace_of_fst_eq h2N (hfp.trans hsf.symm) hfst
    have hsnd : (N.facePerm d₀).snd = d₀.fst := by rw [heq]; rfl
    have hfp2 : N.SameFace (N.facePerm (N.facePerm d₀)) d₀ :=
      (N.sameFace_symm ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq,
        Perm.mul_apply]⟩)
    have hfst2 : (N.facePerm (N.facePerm d₀)).fst = d₀.fst := by rw [N.facePerm_fst, hsnd]
    have heq2 := N.eq_of_sameFace_of_fst_eq h2N hfp2 hfst2
    obtain ⟨m, hm3, _, hinj, _, _, _⟩ := N.exists_faceCycle_enum h2N d₀
    have h02 : (2 : ℕ) = 0 := hinj 2 0 (by omega) (by omega)
      (by simpa [sq, Perm.mul_apply] using heq2)
    omega
  refine ⟨c, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hmem_or v with hv | hv
    · rw [hr₁ v hv]; exact h1.r_pos _
    · rw [hr₂ v hv]; exact h2'.r_pos _
  · intro v
    rcases hmem_or v with hv | hv
    · rw [hc₁ v hv, hr₁ v hv]; exact h1.norm_add_r_le_one _
    · rw [hc₂ v hv, hr₂ v hv]; exact h2'.norm_add_r_le_one _
  · intro v
    rcases hmem_or v with hv | hv
    · rw [hc₁ v hv, hr₁ v hv]; exact h1.param_eq _
    · rw [hc₂ v hv, hr₂ v hv]; exact h2'.param_eq _
  · intro u v hadj
    rcases cs.adj_subset hadj with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · rw [hc₁ u hu1, hc₁ v hv1, hr₁ u hu1, hr₁ v hv1]; exact h1.tangent hadj
    · rw [hc₂ u hu2, hc₂ v hv2, hr₂ u hu2, hr₂ v hv2]; exact h2'.tangent hadj
  · intro d hinner
    have hinner_bu : ¬ M.SameFace d.symm b_u := fun h ↦ hinner (h.trans hsf_u.symm)
    by_cases hde : d = e.symm
    · -- d.symm = e lifts to e₁.symm, which is inner in M₁
      have hnot₁ : ¬ cs.M₁.SameFace e₁.symm e₁ :=
        hnot_symm_sameFace cs.M₁ cs.conn₁ e₁
      have hpow := (cs.inner₁_pow_eq e₁.symm hnot₁).2 1
      simp only [pow_one] at hpow
      have hrot_eq : dartIncl G cs.V₁ (cs.M₁.rot e₁) = M.rot d := by
        have h1' : cs.M₁.facePerm e₁.symm = cs.M₁.rot e₁ := by simp [PlanarMap.facePerm_def]
        have h2' : M.facePerm (dartIncl G cs.V₁ e₁.symm) = M.rot d := by
          have : dartIncl G cs.V₁ e₁.symm = d.symm := by rw [hde]; rfl
          rw [this]; simp [PlanarMap.facePerm_def]
        rw [← h1', hpow, h2']
      have hpos := h1.pos_inner e₁ hnot₁
      have hfst : d.fst = e₁.fst.1 := by rw [hde]; rfl
      have hsnd : d.snd = e₁.snd.1 := by rw [hde]; rfl
      have hrot_snd : (M.rot d).snd = (cs.M₁.rot e₁).snd.1 := by
        rw [← hrot_eq]; rfl
      rw [hfst, hsnd, hrot_snd, hc₁ _ e₁.fst.2, hc₁ _ e₁.snd.2,
        hc₁ _ (cs.M₁.rot e₁).snd.2]
      exact hpos
    · by_cases hde' : d = e
      · -- d.symm = e.symm lifts to e₂.symm, which is inner in M₂
        have hnot₂ : ¬ cs.M₂.SameFace e₂.symm e₂ :=
          hnot_symm_sameFace cs.M₂ cs.conn₂ e₂
        have hpow := (cs.inner₂_pow_eq e₂.symm hnot₂).2 1
        simp only [pow_one] at hpow
        have hrot_eq : dartIncl G cs.V₂ (cs.M₂.rot e₂) = M.rot d := by
          have h1' : cs.M₂.facePerm e₂.symm = cs.M₂.rot e₂ := by simp [PlanarMap.facePerm_def]
          have h2' : M.facePerm (dartIncl G cs.V₂ e₂.symm) = M.rot d := by
            have : dartIncl G cs.V₂ e₂.symm = d.symm := by rw [hde']; rfl
            rw [this]; simp [PlanarMap.facePerm_def]
          rw [← h1', hpow, h2']
        have hpos := h2'.pos_inner e₂ hnot₂
        have hfst : d.fst = e₂.fst.1 := by rw [hde']
        have hsnd : d.snd = e₂.snd.1 := by rw [hde']
        have hrot_snd : (M.rot d).snd = (cs.M₂.rot e₂).snd.1 := by
          rw [← hrot_eq]; rfl
        rw [hfst, hsnd, hrot_snd, hc₂ _ e₂.fst.2, hc₂ _ e₂.snd.2,
          hc₂ _ (cs.M₂.rot e₂).snd.2]
        exact hpos
      · -- d ≠ e and d ≠ e.symm, so d lifts to M₁ or M₂ and d.symm is neither e₁ nor e₂
        rcases cs.adj_subset d.adj with ⟨hf1, hs1⟩ | ⟨hf2, hs2⟩
        · let d₁ : (G.induce cs.V₁).Dart := ⟨(⟨d.fst, hf1⟩, ⟨d.snd, hs1⟩), d.adj⟩
          have hnot₁ : ¬ cs.M₁.SameFace d₁.symm e₁ := by
            intro hsf
            rcases chordSplit_outer_dart₁ hu cs d₁.symm hsf.symm with hEq | hM
            · apply hde'
              have h1 := congrArg (dartIncl G cs.V₁) hEq
              exact Dart.ext _ _ (Prod.ext
                (congrArg (fun x : G.Dart ↦ x.snd) h1)
                (congrArg (fun x : G.Dart ↦ x.fst) h1))
            · exact hinner_bu hM
          have hpow := (cs.inner₁_pow_eq d₁.symm hnot₁).2 1
          simp only [pow_one] at hpow
          have hrot_eq : dartIncl G cs.V₁ (cs.M₁.rot d₁) = M.rot d := by
            have h1' : cs.M₁.facePerm d₁.symm = cs.M₁.rot d₁ := by simp [PlanarMap.facePerm_def]
            have h2' : M.facePerm (dartIncl G cs.V₁ d₁.symm) = M.rot d := by
              have : dartIncl G cs.V₁ d₁.symm = d.symm := rfl
              rw [this]; simp [PlanarMap.facePerm_def]
            rw [← h1', hpow, h2']
          have hpos := h1.pos_inner d₁ hnot₁
          have hrot_snd : (M.rot d).snd = (cs.M₁.rot d₁).snd.1 := by rw [← hrot_eq]; rfl
          rw [hrot_snd, hc₁ _ hf1, hc₁ _ hs1, hc₁ _ (cs.M₁.rot d₁).snd.2]
          exact hpos
        · let d₂ : (G.induce cs.V₂).Dart := ⟨(⟨d.fst, hf2⟩, ⟨d.snd, hs2⟩), d.adj⟩
          have hnot₂ : ¬ cs.M₂.SameFace d₂.symm e₂ := by
            intro hsf
            rcases chordSplit_outer_dart₂ hface hw cs d₂.symm hsf.symm with hEq | hM
            · apply hde
              have h1 := congrArg (dartIncl G cs.V₂) hEq
              exact Dart.ext _ _ (Prod.ext
                (congrArg (fun x : G.Dart ↦ x.snd) h1)
                (congrArg (fun x : G.Dart ↦ x.fst) h1))
            · exact hinner_bu hM
          have hpow := (cs.inner₂_pow_eq d₂.symm hnot₂).2 1
          simp only [pow_one] at hpow
          have hrot_eq : dartIncl G cs.V₂ (cs.M₂.rot d₂) = M.rot d := by
            have h1' : cs.M₂.facePerm d₂.symm = cs.M₂.rot d₂ := by simp [PlanarMap.facePerm_def]
            have h2' : M.facePerm (dartIncl G cs.V₂ d₂.symm) = M.rot d := by
              have : dartIncl G cs.V₂ d₂.symm = d.symm := rfl
              rw [this]; simp [PlanarMap.facePerm_def]
            rw [← h1', hpow, h2']
          have hpos := h2'.pos_inner d₂ hnot₂
          have hrot_snd : (M.rot d).snd = (cs.M₂.rot d₂).snd.1 := by rw [← hrot_eq]; rfl
          rw [hrot_snd, hc₂ _ hf2, hc₂ _ hs2, hc₂ _ (cs.M₂.rot d₂).snd.2]
          exact hpos

/-- Gluing step for deleting `v₂ := (M.facePerm⁻¹ d_out).fst` in a `2`-connected triangulation
with boundary having `≥ 4` vertices and no outer-face chord: given a developing packing `(c', r')`
of `(M', d_out')`, construct the unique disk `(C, R)` for `v₂` using `existsUnique_third_disk` and
verify consistency across all incident triangles by recentering each intermediate (interior)
neighbor to `0` and telescoping `unitDir_div_eq_exp_ccwAngle` with `vertexAngleSum = 2 * π`. -/
private lemma glue_deleteVertex [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : IsTriangulationWithBoundary M d_out)
    (hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
      ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm)
    {s : V → ℝ} (hs : ∀ v, 0 ≤ s v ∧ s v < 1)
    (hsum : ∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    (hT' : IsTriangulationWithBoundary (M.deleteVertex hT.isVertexConnected_two
      (M.facePerm⁻¹ d_out).fst)
      (dartLiftCompl (M.facePerm⁻¹ d_out).fst (M.facePerm (M.facePerm⁻¹ d_out))
        (M.facePerm_disjoint_of_fst_eq hT.isVertexConnected_two
          (e := M.facePerm⁻¹ d_out) rfl).1
        (M.facePerm_disjoint_of_fst_eq hT.isVertexConnected_two
          (e := M.facePerm⁻¹ d_out) rfl).2))
    {c' : ({(M.facePerm⁻¹ d_out).fst}ᶜ : Set V) → ℂ}
    {r' : ({(M.facePerm⁻¹ d_out).fst}ᶜ : Set V) → ℝ}
    (hdev' : IsDevelopingPacking
      (M.deleteVertex hT.isVertexConnected_two (M.facePerm⁻¹ d_out).fst)
      (dartLiftCompl (M.facePerm⁻¹ d_out).fst (M.facePerm (M.facePerm⁻¹ d_out))
        (M.facePerm_disjoint_of_fst_eq hT.isVertexConnected_two
          (e := M.facePerm⁻¹ d_out) rfl).1
        (M.facePerm_disjoint_of_fst_eq hT.isVertexConnected_two
          (e := M.facePerm⁻¹ d_out) rfl).2)
      (s ∘ Subtype.val) c' r') :
    ∃ (c : V → ℂ) (r : V → ℝ), IsDevelopingPacking M d_out s c r := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let d₀ : G.Dart := M.facePerm⁻¹ d_out
  let v₂ : V := d₀.fst
  let M' := M.deleteVertex hT.isVertexConnected_two v₂
  let hdisj := M.facePerm_disjoint_of_fst_eq hT.isVertexConnected_two (e := d₀) rfl
  let d_out' := dartLiftCompl v₂ (M.facePerm d₀) hdisj.1 hdisj.2
  have hfp_d₀ : M.facePerm d₀ = d_out := Equiv.apply_symm_apply M.facePerm d_out
  have hsf_d₀ : M.SameFace d_out d₀ :=
    M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp_d₀⟩
  -- Enumerate the rotation cycle around v₂ starting at d₀
  have hper_d₀ : d₀ ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d₀
  set L := Function.minimalPeriod M.rot d₀
  have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper_d₀
  have hL_eq : (M.rot ^ L) d₀ = d₀ := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hfst_d : ∀ i : ℕ, ((M.rot ^ i) d₀).fst = v₂ := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have hsnd_ne : ∀ i : ℕ, ((M.rot ^ i) d₀).snd ≠ v₂ := fun i ↦ by
    have := ((M.rot ^ i) d₀).adj.ne.symm
    rwa [hfst_d i] at this
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    rw [hL1, pow_one] at hL_eq
    have hdeg2 : 2 ≤ (G.neighborFinset v₂).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hT.isVertexConnected_two.two_le_degree_of_two v₂
    have hcard_lt : (G.neighborFinset v₂).card ≤ 1 := by
      refine (Finset.card_le_card (s := G.neighborFinset v₂) (t := {d₀.snd}) ?_).trans (by simp)
      intro u hu
      simp only [Finset.mem_singleton]
      have hadj : G.Adj v₂ u := (G.mem_neighborFinset v₂ u).mp hu
      obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₀ ⟨(v₂, u), hadj⟩ rfl).exists_nat_pow_eq
      have hfix : ∀ n : ℕ, (M.rot ^ n) d₀ = d₀ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hL_eq]
      have : d₀ = ⟨(v₂, u), hadj⟩ := (hfix k).symm.trans hk
      exact (congrArg (fun d : G.Dart ↦ d.snd) this).symm
    exact absurd hcard_lt (by omega)
  -- Only i = L - 1 has ((M.rot ^ i) d₀).symm on d_out
  have hinner_d : ∀ i : ℕ, i < L - 1 → ¬ M.SameFace ((M.rot ^ i) d₀).symm d_out := by
    intro i hi hsf
    have hfp : M.facePerm ((M.rot ^ i) d₀).symm = (M.rot ^ (i + 1)) d₀ := by
      simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm,
        pow_succ']
    have hsf1 : M.SameFace ((M.rot ^ (i + 1)) d₀) d_out :=
      (M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp⟩).trans hsf
    have heq := M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two
      (hsf1.trans hsf_d₀) ((hfst_d (i + 1)).trans rfl)
    have hmin : i + 1 = 0 := by
      have h2 : M.rot^[i + 1] d₀ = M.rot^[0] d₀ := by simpa [Perm.coe_pow] using heq
      exact Function.iterate_injOn_Iio_minimalPeriod (by change i + 1 < L; omega)
        (by change 0 < L; omega) h2
    omega
  -- Helper: unique third disk for each triangle (v₂, w_i, w_{i+1}) with i < L - 1
  have hdisk_exists : ∀ i : ℕ, i < L - 1 →
      ∃! p : ℂ × ℝ,
        0 < p.2 ∧ ‖p.1‖ + p.2 ≤ 1 ∧ diskParam p.1 p.2 = s v₂ ∧
        dist (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩) p.1 =
          r' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩ + p.2 ∧
        dist (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) p.1 =
          r' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩ + p.2 ∧
        IsPosOrientedTriple (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩)
          (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) p.1 := by
    intro i hi
    have hadj : G.Adj ((M.rot ^ i) d₀).snd ((M.rot ^ (i + 1)) d₀).snd := by
      have h := (inner_adj_rot_snd hT (hinner_d i hi)).1
      simpa [pow_succ', Perm.mul_apply] using h
    exact existsUnique_third_disk
      (hdev'.r_pos ⟨_, hsnd_ne i⟩) (hdev'.r_pos ⟨_, hsnd_ne (i + 1)⟩)
      (hdev'.norm_add_r_le_one ⟨_, hsnd_ne i⟩)
      (hdev'.norm_add_r_le_one ⟨_, hsnd_ne (i + 1)⟩)
      (hdev'.tangent (show (G.induce ({v₂}ᶜ : Set V)).Adj _ _ from hadj))
      (hs v₂).1 (hs v₂).2
  let P : (i : ℕ) → i < L - 1 → ℂ × ℝ :=
    fun i hi ↦ Classical.choose (hdisk_exists i hi)
  have hP_spec : ∀ (i : ℕ) (hi : i < L - 1),
      0 < (P i hi).2 ∧ ‖(P i hi).1‖ + (P i hi).2 ≤ 1 ∧
      diskParam (P i hi).1 (P i hi).2 = s v₂ ∧
      dist (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩) (P i hi).1 =
        r' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩ + (P i hi).2 ∧
      dist (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) (P i hi).1 =
        r' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩ + (P i hi).2 ∧
      IsPosOrientedTriple (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩)
        (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) (P i hi).1 :=
    fun i hi ↦ (Classical.choose_spec (hdisk_exists i hi)).1
  -- Key gluing lemma: consecutive triangles produce the EXACT SAME disk P i = P (i + 1)
  have hP_step : ∀ (i : ℕ) (hi : i + 1 < L - 1), P i (by omega) = P (i + 1) hi := by
    intro i hi
    have hi0 : i < L - 1 := by omega
    set d_mid : G.Dart := (M.rot ^ (i + 1)) d₀
    set u : V := d_mid.snd
    have hu_ne : u ≠ v₂ := hsnd_ne (i + 1)
    set u' : ({v₂}ᶜ : Set V) := ⟨u, hu_ne⟩
    -- u is an interior vertex of (M, d_out) since M has no outer-face chord
    have hu_int : ¬ onOuter M d_out u := by
      rintro ⟨b, hsb, hbu⟩
      rcases hnochord d₀ b hsf_d₀ hsb d_mid (hfst_d (i + 1)) hbu.symm with hsf_m | hsf_ms
      · have heq := M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two
          (hsf_m.symm.trans hsf_d₀) (hfst_d (i + 1))
        have hmin : i + 1 = 0 := by
          have h2 : M.rot^[i + 1] d₀ = M.rot^[0] d₀ := by
            simpa [d_mid, Perm.coe_pow] using heq
          exact Function.iterate_injOn_Iio_minimalPeriod (by change i + 1 < L; omega)
            (by change 0 < L; omega) h2
        omega
      · exact hinner_d (i + 1) hi hsf_ms.symm
    have hsum_u : vertexAngleSum M s u = 2 * Real.pi := hsum u hu_int
    have hsu_pos : 0 < s u := by
      refine lt_of_le_of_ne (hs u).1 fun h0 ↦ ?_
      have hz : vertexAngleSum M s u = 0 := by
        rw [vertexAngleSum_def, ← h0]
        simp [hypAngle_zero_left]
      linarith [Real.pi_pos]
    have hu_lt1 : ‖c' u'‖ + r' u' < 1 :=
      (diskParam_pos_iff (hdev'.r_pos u') (hdev'.norm_add_r_le_one u')).mp
        ((hdev'.param_eq u').symm ▸ hsu_pos)
    -- Recenter c' u' to 0 via diskMobius 0 (-recenterParam (c' u') (r' u'))
    set w₀ : ℂ := -recenterParam (c' u') (r' u')
    have hw₀ : ‖w₀‖ < 1 := by
      simpa [w₀] using norm_recenterParam_lt_one (hdev'.r_pos u') hu_lt1
    set c'' : ({v₂}ᶜ : Set V) → ℂ := fun v ↦ diskMobiusCenter 0 w₀ (c' v) (r' v)
    set r'' : ({v₂}ᶜ : Set V) → ℝ := fun v ↦ diskMobiusRadius w₀ (c' v) (r' v)
    have hdev'' : IsDevelopingPacking M' d_out' (s ∘ Subtype.val) c'' r'' :=
      hdev'.diskMobius hT' 0 hw₀
    have hc''_u : c'' u' = 0 := diskMobiusCenter_neg_recenterParam (hdev'.r_pos u') hu_lt1
    have hr''_u_pos : 0 < r'' u' := hdev''.r_pos u'
    have hr''_u_lt1 : r'' u' < 1 := by
      have h := (diskMobiusCenter_norm_add_radius_lt_one_iff 0 hw₀
        (hdev'.r_pos u').le (hdev'.norm_add_r_le_one u')).mpr hu_lt1
      change ‖c'' u'‖ + r'' u' < 1 at h
      rwa [hc''_u, norm_zero, zero_add] at h
    set C₁'' : ℂ := diskMobiusCenter 0 w₀ (P i hi0).1 (P i hi0).2
    set R₁'' : ℝ := diskMobiusRadius w₀ (P i hi0).1 (P i hi0).2
    set C₂'' : ℂ := diskMobiusCenter 0 w₀ (P (i + 1) hi).1 (P (i + 1) hi).2
    set R₂'' : ℝ := diskMobiusRadius w₀ (P (i + 1) hi).1 (P (i + 1) hi).2
    have hP1 := hP_spec i hi0
    have hP2 := hP_spec (i + 1) hi
    have hR1''_pos : 0 < R₁'' := diskMobiusRadius_pos hw₀ hP1.1 hP1.2.1
    have hR2''_pos : 0 < R₂'' := diskMobiusRadius_pos hw₀ hP2.1 hP2.2.1
    have hC1''_le : ‖C₁''‖ + R₁'' ≤ 1 :=
      diskMobiusCenter_norm_add_radius_le_one 0 hw₀ hP1.1.le hP1.2.1
    have hC2''_le : ‖C₂''‖ + R₂'' ≤ 1 :=
      diskMobiusCenter_norm_add_radius_le_one 0 hw₀ hP2.1.le hP2.2.1
    have hpar1'' : diskParam C₁'' R₁'' = s v₂ := by
      rw [diskParam_diskMobius 0 hw₀ hP1.1 hP1.2.1, hP1.2.2.1]
    have hpar2'' : diskParam C₂'' R₂'' = s v₂ := by
      rw [diskParam_diskMobius 0 hw₀ hP2.1 hP2.2.1, hP2.2.2.1]
    have h01_norm : ‖C₁''‖ = r'' u' + R₁'' := by
      have ht := diskMobius_extTangent 0 hw₀ (hdev'.r_pos u') hP1.1
        (hdev'.norm_add_r_le_one u') hP1.2.1 hP1.2.2.2.2.1
      change dist (c'' u') C₁'' = r'' u' + R₁'' at ht
      simpa [hc''_u, dist_eq_norm] using ht
    have h02_norm : ‖C₂''‖ = r'' u' + R₂'' := by
      have ht := diskMobius_extTangent 0 hw₀ (hdev'.r_pos u') hP2.1
        (hdev'.norm_add_r_le_one u') hP2.2.1 hP2.2.2.2.1
      change dist (c'' u') C₂'' = r'' u' + R₂'' at ht
      simpa [hc''_u, dist_eq_norm] using ht
    have hR_eq : R₁'' = R₂'' := radius_eq_of_origin_tangent_param_eq hr''_u_pos hr''_u_lt1
      hR1''_pos hR2''_pos hC1''_le hC2''_le h01_norm h02_norm (hpar1''.trans hpar2''.symm)
    -- Enumerate the rotation cycle around u starting at e₀ := d_mid.symm (u → v₂)
    set e₀ : G.Dart := d_mid.symm
    have he₀_fst : e₀.fst = u := rfl
    have he₀_snd : e₀.snd = v₂ := hfst_d (i + 1)
    have hper_e₀ : e₀ ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts e₀
    set k := Function.minimalPeriod M.rot e₀
    have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper_e₀
    have hk_eq : (M.rot ^ k) e₀ = e₀ := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have hfst_e : ∀ j : ℕ, ((M.rot ^ j) e₀).fst = u := fun j ↦ by
      induction j with
      | zero => exact he₀_fst
      | succ j ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    -- Identify (M.rot e₀).snd = w_i and ((M.rot ^ (k - 1)) e₀).snd = w_{i+2}
    have he1_snd : (M.rot e₀).snd = ((M.rot ^ i) d₀).snd := by
      have h := (inner_adj_rot_snd hT (hinner_d i hi0)).2
      have hfp : M.facePerm (M.rot ((M.rot ^ i) d₀)) = M.rot e₀ := by
        simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, e₀, d_mid, pow_succ']
      rwa [hfp] at h
    have he_last_snd : ((M.rot ^ (k - 1)) e₀).snd = ((M.rot ^ (i + 2)) d₀).snd := by
      have htri : (M.facePerm ^ 3) e₀ = e₀ := hT.inner_face_triangle (hinner_d (i + 1) hi)
      have hfp0 : M.facePerm e₀ = (M.rot ^ (i + 2)) d₀ := by
        simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, e₀, Dart.symm_symm,
          d_mid, pow_succ']
      set g := M.facePerm ((M.rot ^ (i + 2)) d₀)
      have hfp_g : M.facePerm g = e₀ := by
        rw [show g = M.facePerm (M.facePerm e₀) by rw [hfp0]]
        simpa [pow_succ', Perm.mul_apply] using htri
      have hrot_g : M.rot g.symm = e₀ := by simpa [PlanarMap.facePerm_def] using hfp_g
      have hgs_eq : (M.rot ^ (k - 1)) e₀ = g.symm := by
        apply M.rot.injective
        rw [hrot_g, ← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hk_eq]
      rw [hgs_eq]
      change g.fst = _
      exact M.facePerm_fst ((M.rot ^ (i + 2)) d₀)
    have hk_ge3 : 3 ≤ k := by
      have hne_wi_v2 : ((M.rot ^ i) d₀).snd ≠ v₂ := hsnd_ne i
      have hne_wi2_v2 : ((M.rot ^ (i + 2)) d₀).snd ≠ v₂ := hsnd_ne (i + 2)
      have hne_wi_wi2 : ((M.rot ^ i) d₀).snd ≠ ((M.rot ^ (i + 2)) d₀).snd := fun h ↦ by
        have hd_eq : (M.rot ^ i) d₀ = (M.rot ^ (i + 2)) d₀ :=
          Dart.ext _ _ (Prod.ext ((hfst_d i).trans (hfst_d (i + 2)).symm) h)
        have hmin : i = i + 2 :=
          Function.iterate_injOn_Iio_minimalPeriod (by change i < L; omega)
            (by change i + 2 < L; omega) (by simpa [Perm.coe_pow] using hd_eq)
        omega
      by_contra hlt
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1 | hk2
      · rw [hk1, pow_one] at hk_eq
        have : ((M.rot ^ i) d₀).snd = v₂ := by rw [← he1_snd, hk_eq, he₀_snd]
        exact hne_wi_v2 this
      · rw [hk2, show 2 - 1 = 1 from rfl, pow_one, he1_snd] at he_last_snd
        exact hne_wi_wi2 he_last_snd
    -- Every j with 0 < j < k has ((M.rot ^ j) e₀).snd ≠ v₂
    have he_snd_ne : ∀ j : ℕ, 0 < j → j < k → ((M.rot ^ j) e₀).snd ≠ v₂ := by
      intro j hj0 hjk heq
      have hd_eq : (M.rot ^ j) e₀ = e₀ :=
        Dart.ext _ _ (Prod.ext ((hfst_e j).trans he₀_fst.symm) (heq.trans he₀_snd.symm))
      have hmin : j = 0 :=
        Function.iterate_injOn_Iio_minimalPeriod (by change j < k; omega)
          (by change 0 < k; omega) (by simpa [Perm.coe_pow] using hd_eq)
      omega
    -- Define sequence z j of centers around 0 = c'' u'
    let z : ℕ → ℂ := fun j ↦
      if hj0 : j = 0 then C₁''
      else if hj : j < k then c'' ⟨((M.rot ^ j) e₀).snd, he_snd_ne j (by omega) hj⟩
      else C₂''
    have hz0 : z 0 = C₁'' := by simp [z]
    have hzk : z k = C₂'' := by
      have hk_ne : k ≠ 0 := by omega
      simp [z, hk_ne]
    have hz_mid : ∀ j : ℕ, (hj0 : 0 < j) → (hjk : j < k) →
        z j = c'' ⟨((M.rot ^ j) e₀).snd, he_snd_ne j hj0 hjk⟩ := fun j hj0 hjk ↦ by
      simp [z, hj0.ne', hjk]
    have hz_ne : ∀ j : ℕ, j ≤ k → z j ≠ 0 := by
      intro j hj
      by_cases h0 : j = 0
      · rw [h0, hz0]; exact norm_ne_zero_iff.mp (by linarith)
      · by_cases hlt : j < k
        · rw [hz_mid j (by omega) hlt]
          have hadj : (G.induce ({v₂}ᶜ : Set V)).Adj u' ⟨((M.rot ^ j) e₀).snd,
              he_snd_ne j (by omega) hlt⟩ := by
            change G.Adj u ((M.rot ^ j) e₀).snd
            rw [← hfst_e j]; exact ((M.rot ^ j) e₀).adj
          have ht := hdev''.tangent hadj
          rw [hc''_u, dist_eq_norm, zero_sub, norm_neg] at ht
          exact norm_ne_zero_iff.mp (by linarith [hdev''.r_pos ⟨_, he_snd_ne j (by omega) hlt⟩])
        · have heqk : j = k := by omega
          rw [heqk, hzk]; exact norm_ne_zero_iff.mp (by linarith)
    -- Each step ccwAngle (z j) (z (j + 1)) equals hypAngle at u
    have hccw_step : ∀ j : ℕ, j < k →
        ccwAngle (z j) (z (j + 1)) =
          hypAngle (s u) (s ((M.rot ^ j) e₀).snd) (s ((M.rot ^ (j + 1)) e₀).snd) := by
      intro j hj
      have hs_u : diskParam 0 (r'' u') = s u := by rw [← hc''_u]; exact hdev''.param_eq u'
      by_cases hj0 : j = 0
      · subst hj0
        rw [hz0, hz_mid 1 (by omega) (by omega)]
        set w_i' : ({v₂}ᶜ : Set V) := ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩
        have hw1_eq : (⟨((M.rot ^ 1) e₀).snd, he_snd_ne 1 (by omega) (by omega)⟩ :
            ({v₂}ᶜ : Set V)) = w_i' := Subtype.ext (by simpa using he1_snd)
        rw [hw1_eq]
        have hadj_uw : G.Adj u w_i'.1 := by
          have h := (inner_adj_rot_snd hT (hinner_d i hi0)).1
          simpa [u, d_mid, w_i', pow_succ', Perm.mul_apply] using h.symm
        have h0_wi : ‖c'' w_i'‖ = r'' u' + r'' w_i' := by
          have ht := hdev''.tangent (show (G.induce ({v₂}ᶜ : Set V)).Adj u' w_i' from hadj_uw)
          simpa [hc''_u, dist_eq_norm] using ht
        have h12 : dist C₁'' (c'' w_i') = R₁'' + r'' w_i' := by
          have ht := diskMobius_extTangent 0 hw₀ hP1.1 (hdev'.r_pos w_i') hP1.2.1
            (hdev'.norm_add_r_le_one w_i') (by
              have h := hP1.2.2.2.1
              rw [_root_.dist_comm, add_comm (r' w_i')] at h
              exact h)
          exact ht
        have hor : IsPosOrientedTriple 0 C₁'' (c'' w_i') := by
          have hpos0 : IsPosOrientedTriple (c' u') (P i hi0).1 (c' w_i') :=
            (isPosOrientedTriple_cyc _ _ _).mp hP1.2.2.2.2.2
          have hpos' := diskMobius_preserves_isPosOrientedTriple 0 hw₀
            (hdev'.r_pos u') hP1.1 (hdev'.r_pos w_i')
            (hdev'.norm_add_r_le_one u') hP1.2.1 (hdev'.norm_add_r_le_one w_i')
            hP1.2.2.2.2.1 (by
              have h := hP1.2.2.2.1
              rw [_root_.dist_comm, add_comm (r' w_i')] at h
              exact h)
            (hdev'.tangent (show (G.induce ({v₂}ᶜ : Set V)).Adj w_i' u' from hadj_uw.symm))
            hpos0
          change IsPosOrientedTriple (c'' u') C₁'' (c'' w_i') at hpos'
          rwa [hc''_u] at hpos'
        rw [ccwAngle_eq_hypAngle_of_origin hr''_u_pos hr''_u_lt1 hR1''_pos (hdev''.r_pos w_i')
          hC1''_le (hdev''.norm_add_r_le_one w_i') h01_norm h0_wi h12 hor,
          hs_u, hpar1'', hdev''.param_eq w_i']
        simp [he₀_snd, he1_snd, w_i']
      · by_cases hjl : j + 1 = k
        · rw [hz_mid j (by omega) hj, hjl, hzk]
          set w_i2' : ({v₂}ᶜ : Set V) := ⟨((M.rot ^ (i + 2)) d₀).snd, hsnd_ne (i + 2)⟩
          have hwl_eq :
              (⟨((M.rot ^ j) e₀).snd, he_snd_ne j (by omega) hj⟩ : ({v₂}ᶜ : Set V)) =
              w_i2' := Subtype.ext (by
                have hj_eq : j = k - 1 := by omega
                dsimp only; rw [hj_eq]; exact he_last_snd)
          rw [hwl_eq]
          have hadj_uw : G.Adj u w_i2'.1 := by
            have h := (inner_adj_rot_snd hT (hinner_d (i + 1) hi)).1
            simpa [u, d_mid, w_i2', pow_succ', Perm.mul_apply] using h
          have h0_wi2 : ‖c'' w_i2'‖ = r'' u' + r'' w_i2' := by
            have ht := hdev''.tangent
              (show (G.induce ({v₂}ᶜ : Set V)).Adj u' w_i2' from hadj_uw)
            simpa [hc''_u, dist_eq_norm] using ht
          have h12 : dist (c'' w_i2') C₂'' = r'' w_i2' + R₂'' :=
            diskMobius_extTangent 0 hw₀ (hdev'.r_pos w_i2') hP2.1
              (hdev'.norm_add_r_le_one w_i2') hP2.2.1 hP2.2.2.2.2.1
          have hor : IsPosOrientedTriple 0 (c'' w_i2') C₂'' := by
            have hpos' := diskMobius_preserves_isPosOrientedTriple 0 hw₀
              (hdev'.r_pos u') (hdev'.r_pos w_i2') hP2.1
              (hdev'.norm_add_r_le_one u') (hdev'.norm_add_r_le_one w_i2') hP2.2.1
              (hdev'.tangent (show (G.induce ({v₂}ᶜ : Set V)).Adj u' w_i2' from hadj_uw))
              hP2.2.2.2.2.1 (by
                have h := hP2.2.2.2.1
                rw [_root_.dist_comm, add_comm (r' u')] at h
                exact h)
              hP2.2.2.2.2.2
            change IsPosOrientedTriple (c'' u') (c'' w_i2') C₂'' at hpos'
            rwa [hc''_u] at hpos'
          rw [ccwAngle_eq_hypAngle_of_origin hr''_u_pos hr''_u_lt1 (hdev''.r_pos w_i2') hR2''_pos
            (hdev''.norm_add_r_le_one w_i2') hC2''_le h0_wi2 h02_norm h12 hor,
            hs_u, hdev''.param_eq w_i2', hpar2'']
          have hj_eq : j = k - 1 := by omega
          rw [hj_eq, he_last_snd, hk_eq, he₀_snd]
          rfl
        · -- Interior step 1 ≤ j < k - 1: triangle lies completely inside M' and is inner in M'
          rw [hz_mid j (by omega) hj, hz_mid (j + 1) (by omega) (by omega)]
          set dj : G.Dart := (M.rot ^ j) e₀
          set dj1 : G.Dart := (M.rot ^ (j + 1)) e₀
          have hdj_fst : dj.fst = u := hfst_e j
          have hdj_snd : dj.snd ≠ v₂ := he_snd_ne j (by omega) hj
          have hdj1_snd : dj1.snd ≠ v₂ := he_snd_ne (j + 1) (by omega) (by omega)
          let dj' : (G.induce ({v₂}ᶜ : Set V)).Dart :=
            dartLiftCompl v₂ dj (hdj_fst ▸ hu_ne) hdj_snd
          have hrot_dj' : dartInclCompl v₂ (M'.rot dj') = dj1 := by
            have h1 := dartInclCompl_deleteVertexRot_of_snd_ne M (v := v₂) (d := dj') (by
              rw [dartInclCompl_dartLiftCompl]
              simpa [dj, dj1, pow_succ', Perm.mul_apply] using hdj1_snd)
            rw [dartInclCompl_dartLiftCompl] at h1
            simpa [M', PlanarMap.deleteVertex_rot, dj, dj1, pow_succ', Perm.mul_apply] using h1
          have hdj'_inner : ¬ M'.SameFace dj'.symm d_out' := by
            intro hsf
            obtain ⟨e_v2, he_v2_fst, hsf_e⟩ :=
              (M.deleteVertex_mem_merged_iff hT.isVertexConnected_two (e := d₀) rfl
                dj'.symm).mp hsf.symm
            have hdj_innerM : ¬ M.SameFace dj.symm d_out := by
              intro hsf_out
              have : onOuter M d_out u := by
                have hfp : M.SameFace (M.facePerm dj.symm) d_out :=
                  (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf_out
                exact ⟨M.facePerm dj.symm, hfp.symm, by rw [M.facePerm_fst]; exact hdj_fst⟩
              exact hu_int this
            have htri_dj : (M.facePerm ^ 3) dj.symm = dj.symm := hT.inner_face_triangle hdj_innerM
            have hsf_dj : M.SameFace dj.symm e_v2 := by
              have : dartInclCompl v₂ dj'.symm = dj.symm := rfl
              rwa [this] at hsf_e
            obtain ⟨t, ht⟩ := hsf_dj.exists_nat_pow_eq
            have hmod3 : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) dj.symm =
                (M.facePerm ^ r) dj.symm := fun q r ↦ by
              induction q with
              | zero => simp
              | succ q ih =>
                rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, pow_add, Perm.mul_apply,
                  htri_dj, ih]
            have hdiv := hmod3 (t / 3) (t % 3)
            rw [Nat.div_add_mod, ht] at hdiv
            have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
            rcases hcases with h0 | h1 | h2
            · rw [h0, pow_zero, Perm.one_apply] at hdiv
              exact hdj_snd ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst)
            · rw [h1, pow_one] at hdiv
              have hfp : M.facePerm dj.symm = dj1 := by
                simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply,
                  Dart.symm_symm, dj, dj1, pow_succ']
              rw [hfp] at hdiv
              exact hu_ne ((hfst_e (j + 1)).symm.trans
                ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst))
            · rw [h2] at hdiv
              have hfp : M.facePerm dj.symm = dj1 := by
                simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply,
                  Dart.symm_symm, dj, dj1, pow_succ']
              have hfp2 : (M.facePerm ^ 2) dj.symm = M.facePerm dj1 := by
                rw [sq, Perm.mul_apply, hfp]
              rw [hfp2] at hdiv
              exact hdj1_snd ((M.facePerm_fst dj1).symm.trans
                ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst))
          have hpos_m := hdev''.pos_inner dj' hdj'_inner
          have hdj'_fst : dj'.fst = u' := Subtype.ext hdj_fst
          have hdj'_snd : dj'.snd = ⟨dj.snd, hdj_snd⟩ := rfl
          have hrot_snd : (M'.rot dj').snd = ⟨dj1.snd, hdj1_snd⟩ :=
            Subtype.ext (by dsimp only; rw [← hrot_dj']; rfl)
          rw [hdj'_fst, hdj'_snd, hrot_snd, hc''_u] at hpos_m
          have hadj1 : (G.induce ({v₂}ᶜ : Set V)).Adj u' ⟨dj.snd, hdj_snd⟩ :=
            hdj'_fst ▸ dj'.adj
          have hadj2 : (G.induce ({v₂}ᶜ : Set V)).Adj u' ⟨dj1.snd, hdj1_snd⟩ := by
            have := (M'.rot dj').adj; rwa [M'.rot_fst, hdj'_fst, hrot_snd] at this
          have hadj12 :
              (G.induce ({v₂}ᶜ : Set V)).Adj ⟨dj.snd, hdj_snd⟩ ⟨dj1.snd, hdj1_snd⟩ := by
            have := (inner_adj_rot_snd hT' hdj'_inner).1
            rwa [hdj'_snd, hrot_snd] at this
          have h01 : ‖c'' ⟨dj.snd, hdj_snd⟩‖ = r'' u' + r'' ⟨dj.snd, hdj_snd⟩ := by
            simpa [hc''_u, dist_eq_norm] using hdev''.tangent hadj1
          have h02 : ‖c'' ⟨dj1.snd, hdj1_snd⟩‖ = r'' u' + r'' ⟨dj1.snd, hdj1_snd⟩ := by
            simpa [hc''_u, dist_eq_norm] using hdev''.tangent hadj2
          rw [ccwAngle_eq_hypAngle_of_origin hr''_u_pos hr''_u_lt1
            (hdev''.r_pos _) (hdev''.r_pos _) (hdev''.norm_add_r_le_one _)
            (hdev''.norm_add_r_le_one _) h01 h02 (hdev''.tangent hadj12) hpos_m,
            hs_u, hdev''.param_eq _, hdev''.param_eq _]
          rfl
    -- Telescope unitDir (z k) / unitDir (z 0) = exp (i * ∑_{j < k} ccwAngle (z j) (z (j+1)))
    have htele : ∀ m : ℕ, m ≤ k →
        unitDir (z m) / unitDir (z 0) =
          Complex.exp (((∑ j ∈ Finset.range m, ccwAngle (z j) (z (j + 1)) : ℝ) : ℂ) *
            Complex.I) := by
      intro m hm
      induction m with
      | zero => simp [div_self (unitDir_ne_zero _)]
      | succ m ih =>
        rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add, ← ih (by omega),
          ← unitDir_div_eq_exp_ccwAngle (hz_ne m (by omega)) (hz_ne (m + 1) hm)]
        have hne : unitDir (z m) ≠ 0 := unitDir_ne_zero _
        field_simp [hne, unitDir_ne_zero (z 0)]
    have hsum_eq : ∑ j ∈ Finset.range k, ccwAngle (z j) (z (j + 1)) = 2 * Real.pi := by
      have h1 : ∑ j ∈ Finset.range k, ccwAngle (z j) (z (j + 1)) =
          ∑ j : Fin k, hypAngle (s u) (s ((M.rot ^ j.1) e₀).snd)
            (s (M.rot ((M.rot ^ j.1) e₀)).snd) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hccw_step j.1 j.2, pow_succ', Perm.mul_apply]
      rw [h1, ← hsum_u, vertexAngleSum_def, tsum_fintype]
      let φ : Fin k ≃ {d : G.Dart // d.fst = u} :=
        Equiv.ofBijective (fun j : Fin k ↦ ⟨(M.rot ^ j.1) e₀, hfst_e j.1⟩) ⟨by
          intro a b hab
          have h2 : M.rot^[a.1] e₀ = M.rot^[b.1] e₀ := by
            simpa [Perm.coe_pow] using congrArg Subtype.val hab
          exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 h2), by
          rintro ⟨d, hd⟩
          obtain ⟨n_raw, hn_raw⟩ :=
            (M.sameCycle_of_fst_eq e₀ d (he₀_fst.trans hd.symm)).exists_nat_pow_eq
          refine ⟨⟨n_raw % k, Nat.mod_lt _ hk_pos⟩, Subtype.ext ?_⟩
          have hmod : ∀ q r : ℕ, (M.rot ^ (k * q + r)) e₀ = (M.rot ^ r) e₀ := fun q r ↦ by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [show k * (q + 1) + r = (k * q + r) + k by ring, pow_add, Perm.mul_apply,
                hk_eq, ih]
          have hdiv := hmod (n_raw / k) (n_raw % k)
          rw [Nat.div_add_mod, hn_raw] at hdiv
          exact hdiv.symm⟩
      exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
    have hdiv_one : unitDir C₂'' / unitDir C₁'' = 1 := by
      have ht := htele k le_rfl
      rw [hz0, hzk, hsum_eq] at ht
      simpa [Complex.exp_two_pi_mul_I] using ht
    have hu_dir_eq : unitDir C₂'' = unitDir C₁'' :=
      (div_eq_one_iff_eq (unitDir_ne_zero _)).mp hdiv_one
    have hC_eq : C₁'' = C₂'' := by
      calc C₁'' = (‖C₁''‖ : ℂ) * unitDir C₁'' := (norm_mul_unitDir C₁'').symm
        _ = (‖C₂''‖ : ℂ) * unitDir C₂'' := by rw [h01_norm, h02_norm, hR_eq, hu_dir_eq]
        _ = C₂'' := norm_mul_unitDir C₂''
    have hinv1 := diskMobiusCenter_radius_inv_left 0 hw₀ hP1.1 hP1.2.1
    have hinv2 := diskMobiusCenter_radius_inv_left 0 hw₀ hP2.1 hP2.2.1
    change diskMobiusCenter (-0) (-rotateComplex 0 w₀) C₁'' R₁'' = (P i hi0).1 ∧
      diskMobiusRadius (-rotateComplex 0 w₀) C₁'' R₁'' = (P i hi0).2 at hinv1
    change diskMobiusCenter (-0) (-rotateComplex 0 w₀) C₂'' R₂'' = (P (i + 1) hi).1 ∧
      diskMobiusRadius (-rotateComplex 0 w₀) C₂'' R₂'' = (P (i + 1) hi).2 at hinv2
    rw [hC_eq, hR_eq] at hinv1
    exact Prod.ext (hinv1.1.symm.trans hinv2.1) (hinv1.2.symm.trans hinv2.2)
  -- Therefore all P i coincide with P 0
  have hP_const : ∀ (i : ℕ) (hi : i < L - 1), P i hi = P 0 (by omega) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (hP_step i hi).symm.trans (ih (by omega))
  set C : ℂ := (P 0 (by omega)).1
  set R : ℝ := (P 0 (by omega)).2
  have hP_all : ∀ (i : ℕ) (hi : i < L - 1),
      dist (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩) C =
        r' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩ + R ∧
      dist (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) C =
        r' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩ + R ∧
      IsPosOrientedTriple (c' ⟨((M.rot ^ i) d₀).snd, hsnd_ne i⟩)
        (c' ⟨((M.rot ^ (i + 1)) d₀).snd, hsnd_ne (i + 1)⟩) C := by
    intro i hi
    have h := hP_spec i hi
    rw [hP_const i hi] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  let c : V → ℂ := fun v ↦ if hv : v = v₂ then C else c' ⟨v, hv⟩
  let r : V → ℝ := fun v ↦ if hv : v = v₂ then R else r' ⟨v, hv⟩
  have hcv2 : c v₂ = C := by simp [c]
  have hrv2 : r v₂ = R := by simp [r]
  have hc_ne : ∀ (v : V) (hv : v ≠ v₂), c v = c' ⟨v, hv⟩ := fun v hv ↦ by simp [c, hv]
  have hr_ne : ∀ (v : V) (hv : v ≠ v₂), r v = r' ⟨v, hv⟩ := fun v hv ↦ by simp [r, hv]
  have hP0 := hP_spec 0 (by omega)
  refine ⟨c, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = v₂
    · rw [hv, hrv2]; exact hP0.1
    · rw [hr_ne v hv]; exact hdev'.r_pos _
  · intro v
    by_cases hv : v = v₂
    · rw [hv, hcv2, hrv2]; exact hP0.2.1
    · rw [hc_ne v hv, hr_ne v hv]; exact hdev'.norm_add_r_le_one _
  · intro v
    by_cases hv : v = v₂
    · rw [hv, hcv2, hrv2]; exact hP0.2.2.1
    · rw [hc_ne v hv, hr_ne v hv]; exact hdev'.param_eq _
  · intro u v hadj
    by_cases hu : u = v₂
    · subst hu
      have hv : v ≠ v₂ := hadj.ne.symm
      obtain ⟨n_raw, hn_raw⟩ :=
        (M.sameCycle_of_fst_eq d₀ ⟨(v₂, v), hadj⟩ rfl).exists_nat_pow_eq
      set n := n_raw % L
      have hn_lt : n < L := Nat.mod_lt _ hL_pos
      have hn_eq : (M.rot ^ n) d₀ = ⟨(v₂, v), hadj⟩ := by
        have hmod : ∀ q r : ℕ, (M.rot ^ (L * q + r)) d₀ = (M.rot ^ r) d₀ := fun q r ↦ by
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show L * (q + 1) + r = (L * q + r) + L by ring, pow_add, Perm.mul_apply,
              hL_eq, ih]
        have hdiv := hmod (n_raw / L) (n_raw % L)
        rw [Nat.div_add_mod, hn_raw] at hdiv
        exact hdiv.symm
      have hv_eq : ((M.rot ^ n) d₀).snd = v := by rw [hn_eq]
      have hv_sub : (⟨v, hv⟩ : ({v₂}ᶜ : Set V)) = ⟨((M.rot ^ n) d₀).snd, hsnd_ne n⟩ :=
        Subtype.ext hv_eq.symm
      rw [hcv2, hrv2, hc_ne v hv, hr_ne v hv, _root_.dist_comm, add_comm, hv_sub]
      by_cases hnl : n < L - 1
      · exact (hP_all n hnl).1
      · have hn_last : n = L - 1 := by omega
        have h := (hP_all (L - 2) (by omega)).2.1
        simpa [show L - 2 + 1 = n by omega] using h
    · by_cases hv : v = v₂
      · subst hv
        obtain ⟨n_raw, hn_raw⟩ :=
          (M.sameCycle_of_fst_eq d₀ ⟨(v₂, u), hadj.symm⟩ rfl).exists_nat_pow_eq
        set n := n_raw % L
        have hn_lt : n < L := Nat.mod_lt _ hL_pos
        have hn_eq : (M.rot ^ n) d₀ = ⟨(v₂, u), hadj.symm⟩ := by
          have hmod : ∀ q r : ℕ, (M.rot ^ (L * q + r)) d₀ = (M.rot ^ r) d₀ := fun q r ↦ by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [show L * (q + 1) + r = (L * q + r) + L by ring, pow_add, Perm.mul_apply,
                hL_eq, ih]
          have hdiv := hmod (n_raw / L) (n_raw % L)
          rw [Nat.div_add_mod, hn_raw] at hdiv
          exact hdiv.symm
        have hu_eq : ((M.rot ^ n) d₀).snd = u := by rw [hn_eq]
        have hu_sub : (⟨u, hu⟩ : ({v₂}ᶜ : Set V)) = ⟨((M.rot ^ n) d₀).snd, hsnd_ne n⟩ :=
          Subtype.ext hu_eq.symm
        rw [hcv2, hrv2, hc_ne u hu, hr_ne u hu, hu_sub]
        by_cases hnl : n < L - 1
        · exact (hP_all n hnl).1
        · have hn_last : n = L - 1 := by omega
          have h := (hP_all (L - 2) (by omega)).2.1
          simpa [show L - 2 + 1 = n by omega] using h
      · rw [hc_ne u hu, hc_ne v hv, hr_ne u hu, hr_ne v hv]
        exact hdev'.tangent
          (show (G.induce ({v₂}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
  · intro d hinner
    -- Helper to identify any dart d with d.fst = v₂ and ¬ M.SameFace d.symm d_out
    have hpos_at_v2 : ∀ e : G.Dart, e.fst = v₂ → ¬ M.SameFace e.symm d_out →
        IsPosOrientedTriple (c e.fst) (c e.snd) (c (M.rot e).snd) := by
      intro e hef he_inner
      obtain ⟨n_raw, hn_raw⟩ := (M.sameCycle_of_fst_eq d₀ e hef.symm).exists_nat_pow_eq
      set n := n_raw % L
      have hn_lt : n < L := Nat.mod_lt _ hL_pos
      have hn_eq : (M.rot ^ n) d₀ = e := by
        have hmod : ∀ q r : ℕ, (M.rot ^ (L * q + r)) d₀ = (M.rot ^ r) d₀ := fun q r ↦ by
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show L * (q + 1) + r = (L * q + r) + L by ring, pow_add, Perm.mul_apply,
              hL_eq, ih]
        have hdiv := hmod (n_raw / L) (n_raw % L)
        rw [Nat.div_add_mod, hn_raw] at hdiv
        exact hdiv.symm
      have hnl : n < L - 1 := by
        by_contra hge
        have hn_last : n = L - 1 := by omega
        apply he_inner
        have hfp : M.facePerm e.symm = d₀ := by
          simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]
          rw [← hn_eq, hn_last, ← Perm.mul_apply, ← pow_succ',
            show L - 1 + 1 = L by omega, hL_eq]
        have hsf_ed : M.SameFace e.symm d₀ := ⟨1, by rw [zpow_one]; exact hfp⟩
        exact hsf_ed.trans hsf_d₀.symm
      have htri := (hP_all n hnl).2.2
      have hrot_eq : M.rot e = (M.rot ^ (n + 1)) d₀ := by
        rw [← hn_eq, pow_succ', Perm.mul_apply]
      have hesnd_ne : e.snd ≠ v₂ := by rw [← hef]; exact e.adj.ne.symm
      have hrotsnd_ne : (M.rot e).snd ≠ v₂ := by
        have h := (M.rot e).adj.ne.symm
        rwa [M.rot_fst, hef] at h
      rw [hef, hcv2, hc_ne e.snd hesnd_ne, hc_ne (M.rot e).snd hrotsnd_ne]
      have h1 : (⟨e.snd, hesnd_ne⟩ : ({v₂}ᶜ : Set V)) =
          ⟨((M.rot ^ n) d₀).snd, hsnd_ne n⟩ := Subtype.ext (by dsimp only; rw [hn_eq])
      have h2 : (⟨(M.rot e).snd, hrotsnd_ne⟩ : ({v₂}ᶜ : Set V)) =
          ⟨((M.rot ^ (n + 1)) d₀).snd, hsnd_ne (n + 1)⟩ :=
        Subtype.ext (by dsimp only; rw [hrot_eq])
      rw [h1, h2]
      exact (isPosOrientedTriple_cyc _ _ _).mpr htri
    by_cases hf : d.fst = v₂
    · exact hpos_at_v2 d hf hinner
    · by_cases hs' : d.snd = v₂
      · -- g := M.facePerm (M.rot d) has g.snd = d.snd = v₂, so g.symm.fst = v₂
        set g := M.facePerm (M.rot d)
        have hg_snd : g.snd = v₂ := (inner_adj_rot_snd hT hinner).2.trans hs'
        have hg_fst : g.fst = (M.rot d).snd := M.facePerm_fst (M.rot d)
        have hfp_g : M.facePerm g = d.symm := by
          have htri := hT.inner_face_triangle hinner
          have hfp0 : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
          rw [show g = M.facePerm (M.facePerm d.symm) by rw [hfp0]]
          simpa [pow_succ', Perm.mul_apply] using htri
        have hrot_gs : M.rot g.symm = d.symm := by simpa [PlanarMap.facePerm_def] using hfp_g
        have hgs_inner : ¬ M.SameFace g.symm.symm d_out := by
          rw [Dart.symm_symm]
          intro hsf
          have hsf_gd : M.SameFace g d.symm := ⟨1, by rw [zpow_one]; exact hfp_g⟩
          exact hinner (hsf_gd.symm.trans hsf)
        have hpos := hpos_at_v2 g.symm hg_snd hgs_inner
        rw [hrot_gs] at hpos
        change IsPosOrientedTriple (c g.snd) (c g.fst) (c d.fst) at hpos
        rw [hg_snd, hg_fst, ← hs'] at hpos
        exact (isPosOrientedTriple_cyc _ _ _).mpr hpos
      · by_cases hr' : (M.rot d).snd = v₂
        · -- e := (M.rot d).symm has e.fst = v₂, M.rot e = M.facePerm (M.rot d) has .snd = d.snd
          set e := (M.rot d).symm
          have he_fst : e.fst = v₂ := hr'
          have he_snd : e.snd = d.fst := M.rot_fst d
          have hrot_e : M.rot e = M.facePerm (M.rot d) := by simp [e, PlanarMap.facePerm_def]
          have hrot_e_snd : (M.rot e).snd = d.snd := by
            rw [hrot_e]; exact (inner_adj_rot_snd hT hinner).2
          have he_inner : ¬ M.SameFace e.symm d_out := by
            rw [Dart.symm_symm]
            intro hsf
            have hfp0 : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
            have hsf_dr : M.SameFace d.symm (M.rot d) := ⟨1, by rw [zpow_one]; exact hfp0⟩
            exact hinner (hsf_dr.trans hsf)
          have hpos := hpos_at_v2 e he_fst he_inner
          rw [he_fst, he_snd, hrot_e_snd, ← hr'] at hpos
          exact (isPosOrientedTriple_cyc _ _ _).mp hpos
        · -- None of the 3 triangle vertices is v₂: lift directly to M'!
          let d' : (G.induce ({v₂}ᶜ : Set V)).Dart := dartLiftCompl v₂ d hf hs'
          have hrot_d' : dartInclCompl v₂ (M'.rot d') = M.rot d := by
            have h := dartInclCompl_deleteVertexRot_of_snd_ne M (v := v₂) (d := d') (by
              rw [dartInclCompl_dartLiftCompl]; exact hr')
            simpa [M', PlanarMap.deleteVertex_rot, d', dartInclCompl_dartLiftCompl] using h
          have hd'_inner : ¬ M'.SameFace d'.symm d_out' := by
            intro hsf
            obtain ⟨e_v2, he_v2_fst, hsf_e⟩ :=
              (M.deleteVertex_mem_merged_iff hT.isVertexConnected_two (e := d₀) rfl
                d'.symm).mp hsf.symm
            have htri_d : (M.facePerm ^ 3) d.symm = d.symm := hT.inner_face_triangle hinner
            have hsf_d : M.SameFace d.symm e_v2 := by
              have : dartInclCompl v₂ d'.symm = d.symm := rfl
              rwa [this] at hsf_e
            obtain ⟨t, ht⟩ := hsf_d.exists_nat_pow_eq
            have hmod3 : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) d.symm =
                (M.facePerm ^ r) d.symm := fun q r ↦ by
              induction q with
              | zero => simp
              | succ q ih =>
                rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, pow_add, Perm.mul_apply,
                  htri_d, ih]
            have hdiv := hmod3 (t / 3) (t % 3)
            rw [Nat.div_add_mod, ht] at hdiv
            have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
            rcases hcases with h0 | h1 | h2
            · rw [h0, pow_zero, Perm.one_apply] at hdiv
              exact hs' ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst)
            · rw [h1, pow_one] at hdiv
              have hfp : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
              rw [hfp] at hdiv
              exact hf ((M.rot_fst d).symm.trans
                ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst))
            · rw [h2] at hdiv
              have hfp : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
              rw [sq, Perm.mul_apply, hfp] at hdiv
              exact hr' ((M.facePerm_fst (M.rot d)).symm.trans
                ((congrArg (fun x : G.Dart => x.fst) hdiv.symm).trans he_v2_fst))
          have hpos := hdev'.pos_inner d' hd'_inner
          have hrot_snd : (M'.rot d').snd = ⟨(M.rot d).snd, hr'⟩ :=
            Subtype.ext (by dsimp only; rw [← hrot_d']; rfl)
          rw [hc_ne d.fst hf, hc_ne d.snd hs', hc_ne (M.rot d).snd hr']
          rw [show d'.fst = ⟨d.fst, hf⟩ from rfl, show d'.snd = ⟨d.snd, hs'⟩ from rfl,
            hrot_snd] at hpos
          exact hpos

end Helpers

/-- **Existence of Developing Circle Packings**: for any triangulation with boundary `(M, d_out)`
and any hyperbolic radius parameters `s : V → [0, 1)` whose interior vertex angle sums all equal
`2 * π`, there exists a developing circle packing `(c, r)` realizing `s` with positively oriented
inner triangles and tangent adjacent disks. -/
theorem exists_isDevelopingPacking {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} (hs : ∀ v, 0 ≤ s v ∧ s v < 1)
    (hsum : ∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    ∃ (c : V → ℂ) (r : V → ℝ), IsDevelopingPacking M d_out s c r := by
  suffices h : ∀ (n : ℕ), ∀ {W : Type _} [Finite W] {H : SimpleGraph W}
      (N : PlanarMap H) (d₀ : H.Dart) (hTN : IsTriangulationWithBoundary N d₀)
      (hcard : Nat.card W = n) {sW : W → ℝ}
      (_ : ∀ v, 0 ≤ sW v ∧ sW v < 1)
      (_ : ∀ v, ¬ onOuter N d₀ v → vertexAngleSum N sW v = 2 * Real.pi),
      ∃ (c : W → ℂ) (r : W → ℝ), IsDevelopingPacking N d₀ sW c r from
    h (Nat.card V) M d_out hT rfl hs hsum
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H N d₀ hTN hcard sW hsW hsumW
    classical
    let _ := Fintype.ofFinite W
    let _ : Finite H.Dart := N.finite_dart
    have hcard_ge3 : 3 ≤ Nat.card W := by
      obtain ⟨m, hm3, _, _, hc_inj, _, _⟩ :=
        N.exists_faceCycle_enum hTN.isVertexConnected_two d₀
      have hle : m ≤ Fintype.card W := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hc_inj
      rw [Nat.card_eq_fintype_card]; omega
    by_cases h3 : Nat.card W = 3
    · exact exists_isDevelopingPacking_card_three N d₀ hTN h3 hsW
    · have hcard4 : 4 ≤ Nat.card W := by omega
      by_cases hchord : ∃ (a b e : H.Dart), N.SameFace d₀ a ∧ N.SameFace d₀ b ∧
          e.fst = a.fst ∧ e.snd = b.fst ∧ ¬ N.SameFace d₀ e ∧ ¬ N.SameFace d₀ e.symm
      · obtain ⟨a, b, e, ha, hb, hea, heb, hne, hnes⟩ := hchord
        have hab : N.SameFace a b := ha.symm.trans hb
        have hnot_ae : ¬ N.SameFace a e := fun h ↦ hne (ha.trans h)
        have hnot_aes : ¬ N.SameFace a e.symm := fun h ↦ hnes (ha.trans h)
        obtain ⟨cs⟩ := N.splitAlongChord hTN.isVertexConnected_two (b_u := a) (b_w := b)
          (e := e) hab hea.symm heb.symm hnot_ae hnot_aes
        set e₁ : (H.induce cs.V₁).Dart :=
          ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
        set e₂ : (H.induce cs.V₂).Dart :=
          ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
        have hT₁ : IsTriangulationWithBoundary cs.M₁ e₁ := by
          refine ⟨cs.conn₁, fun d hd ↦ ?_⟩
          obtain ⟨hnot_a, hpow⟩ := cs.inner₁_pow_eq d hd
          have hnot_d₀ : ¬ N.SameFace (dartIncl H cs.V₁ d) d₀ :=
            fun h ↦ hnot_a (h.trans ha)
          have h3N := hTN.inner_face_triangle hnot_d₀
          apply dartIncl_injective H cs.V₁
          rw [hpow 3, h3N]
        have hT₂ : IsTriangulationWithBoundary cs.M₂ e₂ := by
          refine ⟨cs.conn₂, fun d hd ↦ ?_⟩
          obtain ⟨hnot_a, hpow⟩ := cs.inner₂_pow_eq d hd
          have hnot_d₀ : ¬ N.SameFace (dartIncl H cs.V₂ d) d₀ :=
            fun h ↦ hnot_a (h.trans ha)
          have h3N := hTN.inner_face_triangle hnot_d₀
          apply dartIncl_injective H cs.V₂
          rw [hpow 3, h3N]
        have hlt₁ : Nat.card cs.V₁ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by simpa [Set.mem_range] using cs.bw_snd_mem.2)
        have hlt₂ : Nat.card cs.V₂ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by simpa [Set.mem_range] using cs.bu_snd_mem.2)
        have hsum₁ : ∀ v : cs.V₁, ¬ onOuter cs.M₁ e₁ v →
            vertexAngleSum cs.M₁ (sW ∘ Subtype.val) v = 2 * Real.pi := by
          intro v hv
          have hv_out_a : ¬ onOuter N a v.1 := by
            have hiff := chordSplit_onOuter_iff₁ hab hea.symm heb.symm cs v
            dsimp only at hiff
            rwa [hiff] at hv
          have hv_out : ¬ onOuter N d₀ v.1 := by
            rwa [onOuter_congr_sameFace ha]
          have hv_not₂ : v.1 ∉ cs.V₂ := by
            intro hv2
            have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨v.2, hv2⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with h1 | h2
            · exact hv_out_a ⟨a, N.sameFace_refl a, hea.symm.trans h1.symm⟩
            · exact hv_out_a ⟨b, hab, heb.symm.trans h2.symm⟩
          have hrot₁ : ∀ d : (H.induce cs.V₁).Dart, d.fst = v →
              dartIncl H cs.V₁ (cs.M₁.rot d) = N.rot (dartIncl H cs.V₁ d) := by
            intro d hd
            have hnot_sf : ¬ cs.M₁.SameFace d.symm e₁ := by
              intro hsf
              have hstep : cs.M₁.SameFace d.symm (cs.M₁.facePerm d.symm) :=
                ⟨1, by rw [zpow_one]⟩
              have hfp : cs.M₁.SameFace e₁ (cs.M₁.facePerm d.symm) :=
                hsf.symm.trans hstep
              exact hv ⟨cs.M₁.facePerm d.symm, hfp, by rw [cs.M₁.facePerm_fst]; exact hd⟩
            have hpow := (cs.inner₁_pow_eq d.symm hnot_sf).2 1
            rw [pow_one, pow_one] at hpow
            simpa [PlanarMap.facePerm_def, dartIncl_symm] using hpow
          let ebij : {d : (H.induce cs.V₁).Dart // d.fst = v} ≃ {d : H.Dart // d.fst = v.1} :=
            { toFun := fun d ↦ ⟨dartIncl H cs.V₁ d.1, congrArg Subtype.val d.2⟩
              invFun := fun d ↦
                have hsnd₁ : d.1.snd ∈ cs.V₁ := by
                  rcases cs.adj_subset d.1.adj with ⟨_, hs1⟩ | ⟨hf2, _⟩
                  · exact hs1
                  · exact (hv_not₂ (d.2 ▸ hf2)).elim
                ⟨⟨(v, ⟨d.1.snd, hsnd₁⟩), by simpa [d.2] using d.1.adj⟩, rfl⟩
              left_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; apply dartIncl_injective H cs.V₁
                ext <;> simp [dartIncl_fst, dartIncl_snd, hd]
              right_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; ext <;> simp [dartIncl_fst, dartIncl_snd, hd] }
          have huW := hsumW v.1 hv_out
          rw [vertexAngleSum_def] at huW ⊢
          rw [← huW, ← Equiv.tsum_eq ebij]
          congr 1; funext ⟨d, hd⟩
          have h1 : (ebij ⟨d, hd⟩).1.snd = d.snd.1 := rfl
          have h2 : (N.rot (ebij ⟨d, hd⟩).1).snd = (cs.M₁.rot d).snd.1 := by
            change (N.rot (dartIncl H cs.V₁ d)).snd = (dartIncl H cs.V₁ (cs.M₁.rot d)).snd
            rw [hrot₁ d hd]
          simp [Function.comp, h1, h2]
        have hsum₂ : ∀ v : cs.V₂, ¬ onOuter cs.M₂ e₂ v →
            vertexAngleSum cs.M₂ (sW ∘ Subtype.val) v = 2 * Real.pi := by
          intro v hv
          have hv_out_a : ¬ onOuter N a v.1 := by
            have hiff := chordSplit_onOuter_iff₂ hab hea.symm heb.symm cs v
            dsimp only at hiff
            rwa [hiff] at hv
          have hv_out : ¬ onOuter N d₀ v.1 := by
            rwa [onOuter_congr_sameFace ha]
          have hv_not₁ : v.1 ∉ cs.V₁ := by
            intro hv1
            have hinter : v.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hv1, v.2⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with h1 | h2
            · exact hv_out_a ⟨a, N.sameFace_refl a, hea.symm.trans h1.symm⟩
            · exact hv_out_a ⟨b, hab, heb.symm.trans h2.symm⟩
          have hrot₂ : ∀ d : (H.induce cs.V₂).Dart, d.fst = v →
              dartIncl H cs.V₂ (cs.M₂.rot d) = N.rot (dartIncl H cs.V₂ d) := by
            intro d hd
            have hnot_sf : ¬ cs.M₂.SameFace d.symm e₂ := by
              intro hsf
              have hstep : cs.M₂.SameFace d.symm (cs.M₂.facePerm d.symm) :=
                ⟨1, by rw [zpow_one]⟩
              have hfp : cs.M₂.SameFace e₂ (cs.M₂.facePerm d.symm) :=
                hsf.symm.trans hstep
              exact hv ⟨cs.M₂.facePerm d.symm, hfp, by rw [cs.M₂.facePerm_fst]; exact hd⟩
            have hpow := (cs.inner₂_pow_eq d.symm hnot_sf).2 1
            rw [pow_one, pow_one] at hpow
            simpa [PlanarMap.facePerm_def, dartIncl_symm] using hpow
          let ebij : {d : (H.induce cs.V₂).Dart // d.fst = v} ≃ {d : H.Dart // d.fst = v.1} :=
            { toFun := fun d ↦ ⟨dartIncl H cs.V₂ d.1, congrArg Subtype.val d.2⟩
              invFun := fun d ↦
                have hsnd₂ : d.1.snd ∈ cs.V₂ := by
                  rcases cs.adj_subset d.1.adj with ⟨hf1, _⟩ | ⟨_, hs2⟩
                  · exact (hv_not₁ (d.2 ▸ hf1)).elim
                  · exact hs2
                ⟨⟨(v, ⟨d.1.snd, hsnd₂⟩), by simpa [d.2] using d.1.adj⟩, rfl⟩
              left_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; apply dartIncl_injective H cs.V₂
                ext <;> simp [dartIncl_fst, dartIncl_snd, hd]
              right_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; ext <;> simp [dartIncl_fst, dartIncl_snd, hd] }
          have huW := hsumW v.1 hv_out
          rw [vertexAngleSum_def] at huW ⊢
          rw [← huW, ← Equiv.tsum_eq ebij]
          congr 1; funext ⟨d, hd⟩
          have h1 : (ebij ⟨d, hd⟩).1.snd = d.snd.1 := rfl
          have h2 : (N.rot (ebij ⟨d, hd⟩).1).snd = (cs.M₂.rot d).snd.1 := by
            change (N.rot (dartIncl H cs.V₂ d)).snd = (dartIncl H cs.V₂ (cs.M₂.rot d)).snd
            rw [hrot₂ d hd]
          simp [Function.comp, h1, h2]
        obtain ⟨c₁, r₁, hdev₁⟩ := ih (Nat.card cs.V₁) hlt₁ cs.M₁ e₁ hT₁ rfl
          (fun v ↦ hsW v.1) hsum₁
        obtain ⟨c₂, r₂, hdev₂⟩ := ih (Nat.card cs.V₂) hlt₂ cs.M₂ e₂ hT₂ rfl
          (fun v ↦ hsW v.1) hsum₂
        exact glue_chordSplit ha hab hea.symm heb.symm cs hT₂ hdev₁ hdev₂
      · have hnochord : ∀ a b : H.Dart, N.SameFace d₀ a → N.SameFace d₀ b →
            ∀ e : H.Dart, e.fst = a.fst → e.snd = b.fst →
              N.SameFace d₀ e ∨ N.SameFace d₀ e.symm := by
          intro a b ha hb e hea heb
          by_contra hnot
          push Not at hnot
          exact hchord ⟨a, b, e, ha, hb, hea, heb, hnot.1, hnot.2⟩
        let d_prev : H.Dart := N.facePerm⁻¹ d₀
        let v₂ : W := d_prev.fst
        let M' := N.deleteVertex hTN.isVertexConnected_two v₂
        let hdisj := N.facePerm_disjoint_of_fst_eq hTN.isVertexConnected_two (e := d_prev) rfl
        let d_out' := dartLiftCompl v₂ (N.facePerm d_prev) hdisj.1 hdisj.2
        have h2' : (H.induce ({v₂}ᶜ : Set W)).IsVertexConnected 2 :=
          deleteVertex_outer_isVertexConnected_two hTN.isVertexConnected_two hcard4 N d₀
            hTN.inner_face_triangle hnochord
        obtain ⟨_, _, houter', htri'⟩ :=
          deleteVertex_outer_char hTN.isVertexConnected_two N d₀ hTN.inner_face_triangle
        have hT' : IsTriangulationWithBoundary M' d_out' := ⟨h2', htri'⟩
        have hlt' : Nat.card ({v₂}ᶜ : Set W) < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (show v₂ ∉ Set.range (Subtype.val : ({v₂}ᶜ : Set W) → W) by simp)
        have hsum' : ∀ u : ({v₂}ᶜ : Set W), ¬ onOuter M' d_out' u →
            vertexAngleSum M' (sW ∘ Subtype.val) u = 2 * Real.pi := by
          intro u hu
          have hu_not : ¬ onOuter N d₀ u.1 ∧ ¬ H.Adj v₂ u.1 := by
            rw [houter' u] at hu; push Not at hu; exact hu
          let ebij : {d : (H.induce ({v₂}ᶜ : Set W)).Dart // d.fst = u} ≃
              {d : H.Dart // d.fst = u.1} :=
            { toFun := fun d ↦ ⟨dartInclCompl v₂ d.1, congrArg Subtype.val d.2⟩
              invFun := fun d ↦
                have hsnd_ne : d.1.snd ≠ v₂ := fun heq ↦ by
                  have hadj := d.1.adj.symm
                  rw [heq, d.2] at hadj
                  exact hu_not.2 hadj
                ⟨⟨(u, ⟨d.1.snd, hsnd_ne⟩), by simpa [d.2] using d.1.adj⟩, rfl⟩
              left_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; apply dartInclCompl_injective v₂
                ext <;> simp [dartInclCompl_fst, dartInclCompl_snd, hd]
              right_inv := fun ⟨d, hd⟩ ↦ by
                apply Subtype.ext; ext <;> simp [dartInclCompl_fst, dartInclCompl_snd, hd] }
          have huW := hsumW u.1 hu_not.1
          rw [vertexAngleSum_def] at huW ⊢
          rw [← huW, ← Equiv.tsum_eq ebij]
          congr 1; funext ⟨d, hd⟩
          have h1 : (ebij ⟨d, hd⟩).1.snd = d.snd.1 := rfl
          have hrot_snd_ne : (N.rot (dartInclCompl v₂ d)).snd ≠ v₂ := fun heq ↦ by
            have hadj := (N.rot (dartInclCompl v₂ d)).adj.symm
            have hfst : (N.rot (dartInclCompl v₂ d)).fst = u.1 := by
              rw [N.rot_fst]; exact congrArg Subtype.val hd
            rw [heq, hfst] at hadj
            exact hu_not.2 hadj
          have hrot_eq : dartInclCompl v₂ (M'.rot d) = N.rot (dartInclCompl v₂ d) := by
            simpa [M', PlanarMap.deleteVertex_rot] using
              dartInclCompl_deleteVertexRot_of_snd_ne N (v := v₂) (d := d) hrot_snd_ne
          have h2 : (N.rot (ebij ⟨d, hd⟩).1).snd = (M'.rot d).snd.1 := by
            change (N.rot (dartInclCompl v₂ d)).snd = (dartInclCompl v₂ (M'.rot d)).snd
            rw [hrot_eq]
          simp [Function.comp, h1, h2]
        obtain ⟨c', r', hdev'⟩ := ih (Nat.card ({v₂}ᶜ : Set W)) hlt' M' d_out' hT' rfl
          (fun u ↦ hsW u.1) hsum'
        exact glue_deleteVertex N d₀ hTN hnochord hsW hsumW hT' hdev'

end PaperLib.CirclePacking
