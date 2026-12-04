/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
public import PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Connected.Basic

/-!
# Equivariant Polyhedral Open Convex Subcover of Voronoï Stars

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Pointed Finite Polyhedron Decomposition and Rank-One Spanning**:
   elementary strong-induction Minkowski–Weyl vertex/extreme-ray decomposition
   (`polyhedron_decomp`) and finite rank-one spanning (`exists_rankOne_span`) on
   `hermSubspace F₀ N`.
2. **Equivariant Polyhedral Open Convex Subcover `voronoiConvCover`**:
   constructs for every `S : VoronoiFace F₀ N` a finite nonempty `voronoiOutVecs F₀ hN S`
   such that `voronoiConvCover F₀ hN S ⊆ voronoiStar F₀ S` is a `CongProdGroup F₀ N`-equivariant,
   convex, locally finite open cone cover of `archCone F₀ N`.
-/

public noncomputable section

open Filter Function Matrix Metric Module NumberField Set Submodule Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open scoped BigOperators ComplexOrder Matrix MatrixGroups NumberField Pointwise
open scoped RealInnerProductSpace
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover

/-! ### 1. Pointed Finite Polyhedra and Rank-One Spanning -/

section PolyhedronDecomp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sliceKer (V : Finset E) (qSum d : E) : Submodule ℝ E where
  carrier := { h : E | inner ℝ qSum h = 0 ∧ ∀ v ∈ V, inner ℝ v d = 0 → inner ℝ v h = 0 }
  zero_mem' := ⟨inner_zero_right _, fun _ _ _ ↦ inner_zero_right _⟩
  add_mem' ha hb := ⟨by rw [inner_add_right, ha.1, hb.1, add_zero],
    fun v hv hvd ↦ by rw [inner_add_right, ha.2 v hv hvd, hb.2 v hv hvd, add_zero]⟩
  smul_mem' c _ ha := ⟨by rw [real_inner_smul_right, ha.1, mul_zero],
    fun v hv hvd ↦ by rw [real_inner_smul_right, ha.2 v hv hvd, mul_zero]⟩

private def polyKer (V : Finset E) (z : E) : Submodule ℝ E where
  carrier := { h : E | ∀ v ∈ V, inner ℝ v z = 1 → inner ℝ v h = 0 }
  zero_mem' := fun _ _ _ ↦ inner_zero_right _
  add_mem' ha hb v hv hvz := by rw [inner_add_right, ha v hv hvz, hb v hv hvz, add_zero]
  smul_mem' c _ ha v hv hvz := by rw [real_inner_smul_right, ha v hv hvz, mul_zero]

omit [FiniteDimensional ℝ E] in
private theorem inner_eq_zero_of_span_top {V : Finset E}
    (hspan : Submodule.span ℝ (V : Set E) = ⊤) {h : E} (hh : ∀ v ∈ V, inner ℝ v h = 0) :
    h = 0 := by
  have horth : ∀ x : E, inner ℝ x h = 0 := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ (V : Set E) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ hh y hy) (inner_zero_left _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hx
  exact inner_self_eq_zero.mp (horth h)

omit [FiniteDimensional ℝ E] in
private theorem exists_pos_neg_inner {V : Finset E}
    (hspan : Submodule.span ℝ (V : Set E) = ⊤) {h : E} (hh0 : h ≠ 0)
    (hsum : inner ℝ (∑ v ∈ V, v) h = 0) :
    (∃ v ∈ V, 0 < inner ℝ v h) ∧ (∃ v ∈ V, inner ℝ v h < 0) := by
  have hex_ne : ∃ v ∈ V, inner ℝ v h ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh0 (inner_eq_zero_of_span_top hspan hall)
  rw [sum_inner] at hsum
  refine ⟨?_, ?_⟩
  · by_contra hnp; push Not at hnp
    obtain ⟨v₀, hv₀, hne⟩ := hex_ne
    have hlt : inner ℝ v₀ h < 0 := lt_of_le_of_ne (hnp v₀ hv₀) hne
    have hsum_neg : ∑ v ∈ V, inner ℝ v h < 0 := by
      have h1 := Finset.sum_lt_sum (s := V) (f := fun v ↦ inner ℝ v h) (g := fun _ ↦ (0 : ℝ))
        (fun v hv ↦ hnp v hv) ⟨v₀, hv₀, hlt⟩
      simpa using h1
    linarith
  · by_contra hnn; push Not at hnn
    obtain ⟨v₀, hv₀, hne⟩ := hex_ne
    have hgt : 0 < inner ℝ v₀ h := lt_of_le_of_ne (hnn v₀ hv₀) (Ne.symm hne)
    have hsum_pos : 0 < ∑ v ∈ V, inner ℝ v h := by
      have h1 := Finset.sum_lt_sum (s := V) (f := fun _ ↦ (0 : ℝ)) (g := fun v ↦ inner ℝ v h)
        (fun v hv ↦ hnn v hv) ⟨v₀, hv₀, hgt⟩
      simpa using h1
    linarith

omit [FiniteDimensional ℝ E] in
private theorem finite_slice_verts (V : Finset E) :
    { d : E | (∀ v ∈ V, 0 ≤ inner ℝ v d) ∧ inner ℝ (∑ v ∈ V, v) d = 1 ∧
      sliceKer V (∑ v ∈ V, v) d = ⊥ }.Finite := by
  classical
  let S : Set E := { d : E | (∀ v ∈ V, 0 ≤ inner ℝ v d) ∧ inner ℝ (∑ v ∈ V, v) d = 1 ∧
    sliceKer V (∑ v ∈ V, v) d = ⊥ }
  let tight : E → Finset E := fun d ↦ V.filter fun v ↦ inner ℝ v d = 0
  have hinj : Set.InjOn tight S := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hmem : d₁ - d₂ ∈ sliceKer V (∑ v ∈ V, v) d₁ := by
      refine ⟨by rw [inner_sub_right, hd₁.2.1, hd₂.2.1, sub_self], fun v hv hvd₁ ↦ ?_⟩
      have hmem2 : v ∈ tight d₂ := heq ▸ Finset.mem_filter.mpr ⟨hv, hvd₁⟩
      rw [inner_sub_right, hvd₁, (Finset.mem_filter.mp hmem2).2, sub_self]
    rw [hd₁.2.2, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have himg : (tight '' S).Finite :=
    V.powerset.finite_toSet.subset fun _ ⟨d, _, hd⟩ ↦
      hd ▸ Finset.mem_powerset.mpr (Finset.filter_subset _ V)
  exact himg.of_finite_image hinj

omit [FiniteDimensional ℝ E] in
private theorem finite_poly_verts (V : Finset E) :
    { z : E | (∀ v ∈ V, 1 ≤ inner ℝ v z) ∧ polyKer V z = ⊥ }.Finite := by
  classical
  let S : Set E := { z : E | (∀ v ∈ V, 1 ≤ inner ℝ v z) ∧ polyKer V z = ⊥ }
  let tight : E → Finset E := fun z ↦ V.filter fun v ↦ inner ℝ v z = 1
  have hinj : Set.InjOn tight S := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hmem : z₁ - z₂ ∈ polyKer V z₁ := fun v hv hvz₁ ↦ by
      have hmem2 : v ∈ tight z₂ := heq ▸ Finset.mem_filter.mpr ⟨hv, hvz₁⟩
      rw [inner_sub_right, hvz₁, (Finset.mem_filter.mp hmem2).2, sub_self]
    rw [hz₁.2, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have himg : (tight '' S).Finite :=
    V.powerset.finite_toSet.subset fun _ ⟨z, _, hz⟩ ↦
      hz ▸ Finset.mem_powerset.mpr (Finset.filter_subset _ V)
  exact himg.of_finite_image hinj

private theorem slice_decomp {V : Finset E} (hspan : Submodule.span ℝ (V : Set E) = ⊤) :
    let Ray : Finset E := (finite_slice_verts V).toFinset
    ∀ d : E, (∀ v ∈ V, 0 ≤ inner ℝ v d) → inner ℝ (∑ v ∈ V, v) d = 1 →
      ∃ μ : E → ℝ, (∀ r ∈ Ray, 0 ≤ μ r) ∧ (∑ r ∈ Ray, μ r = 1) ∧
        d = ∑ r ∈ Ray, μ r • r := by
  classical
  intro Ray
  let qSum : E := ∑ v ∈ V, v
  suffices hmain : ∀ (n : ℕ) (d : E),
      Module.finrank ℝ ↥(sliceKer V qSum d) ≤ n →
      (∀ v ∈ V, 0 ≤ inner ℝ v d) → inner ℝ qSum d = 1 →
      ∃ μ : E → ℝ, (∀ r ∈ Ray, 0 ≤ μ r) ∧ (∑ r ∈ Ray, μ r = 1) ∧
        d = ∑ r ∈ Ray, μ r • r by
    intro d hd hq
    exact hmain _ d le_rfl hd hq
  intro n
  induction n with
  | zero =>
      intro d hdim hd hq
      have hbot : sliceKer V qSum d = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      have hdR : d ∈ Ray := (Set.Finite.mem_toFinset _).mpr ⟨hd, hq, hbot⟩
      refine ⟨fun r ↦ if r = d then 1 else 0,
        fun r _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · rw [Finset.sum_ite_eq' Ray d]; simp [hdR]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro r _ hne; simp [hne]
        · intro hm; exact absurd hdR hm
  | succ n ih =>
      intro d hdim hd hq
      by_cases hbot : sliceKer V qSum d = ⊥
      · have hdR : d ∈ Ray := (Set.Finite.mem_toFinset _).mpr ⟨hd, hq, hbot⟩
        refine ⟨fun r ↦ if r = d then 1 else 0,
          fun r _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
        · rw [Finset.sum_ite_eq' Ray d]; simp [hdR]
        · rw [Finset.sum_eq_single d]
          · simp
          · intro r _ hne; simp [hne]
          · intro hm; exact absurd hdR hm
      · obtain ⟨h, hh_mem, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨⟨vp, hvpV, hvp_pos⟩, ⟨vm, hvmV, hvm_neg⟩⟩ :=
          exists_pos_neg_inner hspan hh0 hh_mem.1
        let Pneg : Finset E := V.filter fun v ↦ inner ℝ v h < 0
        let Ppos : Finset E := V.filter fun v ↦ 0 < inner ℝ v h
        obtain ⟨v₁, hv₁, hv₁_min⟩ := Finset.exists_min_image Pneg
          (fun v ↦ inner ℝ v d / (-inner ℝ v h)) ⟨vm, Finset.mem_filter.mpr ⟨hvmV, hvm_neg⟩⟩
        obtain ⟨v₂, hv₂, hv₂_min⟩ := Finset.exists_min_image Ppos
          (fun v ↦ inner ℝ v d / inner ℝ v h) ⟨vp, Finset.mem_filter.mpr ⟨hvpV, hvp_pos⟩⟩
        have hv₁V : v₁ ∈ V := (Finset.mem_filter.mp hv₁).1
        have hv₁h : inner ℝ v₁ h < 0 := (Finset.mem_filter.mp hv₁).2
        have hv₂V : v₂ ∈ V := (Finset.mem_filter.mp hv₂).1
        have hv₂h : 0 < inner ℝ v₂ h := (Finset.mem_filter.mp hv₂).2
        have hv₁d : 0 < inner ℝ v₁ d := lt_of_le_of_ne (hd v₁ hv₁V) fun h0 ↦
          hv₁h.ne (hh_mem.2 v₁ hv₁V h0.symm)
        have hv₂d : 0 < inner ℝ v₂ d := lt_of_le_of_ne (hd v₂ hv₂V) fun h0 ↦
          hv₂h.ne' (hh_mem.2 v₂ hv₂V h0.symm)
        let tp : ℝ := inner ℝ v₁ d / (-inner ℝ v₁ h)
        let tm : ℝ := inner ℝ v₂ d / inner ℝ v₂ h
        have htp : 0 < tp := div_pos hv₁d (neg_pos.mpr hv₁h)
        have htm : 0 < tm := div_pos hv₂d hv₂h
        let dp : E := d + tp • h
        let dm : E := d - tm • h
        have hdp_nn : ∀ v ∈ V, 0 ≤ inner ℝ v dp := fun v hv ↦ by
          dsimp only [dp]; rw [inner_add_right, real_inner_smul_right]
          by_cases hvh : inner ℝ v h < 0
          · have hle := hv₁_min v (Finset.mem_filter.mpr ⟨hv, hvh⟩)
            have hmul := (le_div_iff₀ (neg_pos.mpr hvh)).mp hle
            dsimp only [tp]; linarith
          · linarith [hd v hv, mul_nonneg htp.le (le_of_not_gt hvh)]
        have hdm_nn : ∀ v ∈ V, 0 ≤ inner ℝ v dm := fun v hv ↦ by
          dsimp only [dm]; rw [inner_sub_right, real_inner_smul_right]
          by_cases hvh : 0 < inner ℝ v h
          · have hle := hv₂_min v (Finset.mem_filter.mpr ⟨hv, hvh⟩)
            have hmul := (le_div_iff₀ hvh).mp hle
            dsimp only [tm]; linarith
          · linarith [hd v hv, mul_nonpos_of_nonneg_of_nonpos htm.le (le_of_not_gt hvh)]
        have hdp_q : inner ℝ qSum dp = 1 := by
          dsimp only [dp]; rw [inner_add_right, real_inner_smul_right, hq, hh_mem.1, mul_zero,
            add_zero]
        have hdm_q : inner ℝ qSum dm = 1 := by
          dsimp only [dm]; rw [inner_sub_right, real_inner_smul_right, hq, hh_mem.1, mul_zero,
            sub_zero]
        have hdp_lt : sliceKer V qSum dp < sliceKer V qSum d := by
          refine lt_of_le_of_ne (fun x hx ↦ ⟨hx.1, fun v hv hvd ↦ hx.2 v hv ?_⟩) fun heq ↦ ?_
          · dsimp only [dp]
            rw [inner_add_right, real_inner_smul_right, hvd, hh_mem.2 v hv hvd, mul_zero, add_zero]
          · have hh_in : h ∈ sliceKer V qSum dp := heq.symm ▸ hh_mem
            have hv₁_0 : inner ℝ v₁ dp = 0 := by
              dsimp only [dp, tp]; rw [inner_add_right, real_inner_smul_right]
              have hne : inner ℝ v₁ h ≠ 0 := hv₁h.ne
              field_simp [hne]; ring
            exact hv₁h.ne (hh_in.2 v₁ hv₁V hv₁_0)
        have hdm_lt : sliceKer V qSum dm < sliceKer V qSum d := by
          refine lt_of_le_of_ne (fun x hx ↦ ⟨hx.1, fun v hv hvd ↦ hx.2 v hv ?_⟩) fun heq ↦ ?_
          · dsimp only [dm]
            rw [inner_sub_right, real_inner_smul_right, hvd, hh_mem.2 v hv hvd, mul_zero, sub_zero]
          · have hh_in : h ∈ sliceKer V qSum dm := heq.symm ▸ hh_mem
            have hv₂_0 : inner ℝ v₂ dm = 0 := by
              dsimp only [dm, tm]; rw [inner_sub_right, real_inner_smul_right]
              field_simp [hv₂h.ne']; ring
            exact hv₂h.ne' (hh_in.2 v₂ hv₂V hv₂_0)
        have hfp : Module.finrank ℝ ↥(sliceKer V qSum dp) ≤ n :=
          Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hdp_lt).trans_le hdim)
        have hfm : Module.finrank ℝ ↥(sliceKer V qSum dm) ≤ n :=
          Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hdm_lt).trans_le hdim)
        obtain ⟨μp, hμp_nn, hμp_sum, hdp_eq⟩ := ih dp hfp hdp_nn hdp_q
        obtain ⟨μm, hμm_nn, hμm_sum, hdm_eq⟩ := ih dm hfm hdm_nn hdm_q
        let a : ℝ := tm / (tp + tm)
        let b : ℝ := tp / (tp + tm)
        have ha : 0 ≤ a := div_nonneg htm.le (add_pos htp htm).le
        have hb : 0 ≤ b := div_nonneg htp.le (add_pos htp htm).le
        have hab : a + b = 1 := by
          dsimp only [a, b]; field_simp [(add_pos htp htm).ne']; ring
        have hd_comb : d = a • dp + b • dm := by
          dsimp only [dp, dm, a, b]
          rw [smul_add, smul_sub, smul_smul, smul_smul]
          have h1 : tm / (tp + tm) * tp - tp / (tp + tm) * tm = 0 := by ring
          have h2 : tm / (tp + tm) + tp / (tp + tm) = 1 := by
            field_simp [(add_pos htp htm).ne']; ring
          calc d = (1 : ℝ) • d + (0 : ℝ) • h := by simp
            _ = (tm / (tp + tm) + tp / (tp + tm)) • d +
                  (tm / (tp + tm) * tp - tp / (tp + tm) * tm) • h := by rw [h1, h2]
            _ = _ := by rw [add_smul, sub_smul]; abel
        refine ⟨fun r ↦ a * μp r + b * μm r,
          fun r hr ↦ add_nonneg (mul_nonneg ha (hμp_nn r hr)) (mul_nonneg hb (hμm_nn r hr)), ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμp_sum, hμm_sum,
            mul_one, mul_one, hab]
        · rw [hd_comb, hdp_eq, hdm_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [add_smul, smul_smul, smul_smul]

/-- Elementary Minkowski–Weyl vertex/extreme-ray decomposition for any pointed finite polyhedron
`{ y : E | ∀ v ∈ V, 1 ≤ ⟪v, y⟫ }` whose constraint set `V` spans `E`
(`\label{thm:br-vcc-poly}`). -/
theorem polyhedron_decomp {V : Finset E} (hspan : Submodule.span ℝ (V : Set E) = ⊤) :
    ∃ (Vert Ray : Finset E),
      (∀ u ∈ Vert, ∀ v ∈ V, 1 ≤ inner ℝ v u) ∧
      (∀ r ∈ Ray, (∀ v ∈ V, 0 ≤ inner ℝ v r) ∧ inner ℝ (∑ v ∈ V, v) r = 1) ∧
      ∀ z : E, (∀ v ∈ V, 1 ≤ inner ℝ v z) →
        ∃ (lam mu : E → ℝ),
          (∀ u ∈ Vert, 0 ≤ lam u) ∧ (∑ u ∈ Vert, lam u = 1) ∧
          (∀ r ∈ Ray, 0 ≤ mu r) ∧
          z = (∑ u ∈ Vert, lam u • u) + ∑ r ∈ Ray, mu r • r := by
  classical
  let Vert : Finset E := (finite_poly_verts V).toFinset
  let Ray : Finset E := (finite_slice_verts V).toFinset
  refine ⟨Vert, Ray, fun u hu ↦ ((Set.Finite.mem_toFinset _).mp hu).1,
    fun r hr ↦ ⟨((Set.Finite.mem_toFinset _).mp hr).1, ((Set.Finite.mem_toFinset _).mp hr).2.1⟩, ?_⟩
  suffices hmain : ∀ (n : ℕ) (z : E),
      Module.finrank ℝ ↥(polyKer V z) ≤ n →
      (∀ v ∈ V, 1 ≤ inner ℝ v z) →
      ∃ (lam mu : E → ℝ),
        (∀ u ∈ Vert, 0 ≤ lam u) ∧ (∑ u ∈ Vert, lam u = 1) ∧
        (∀ r ∈ Ray, 0 ≤ mu r) ∧
        z = (∑ u ∈ Vert, lam u • u) + ∑ r ∈ Ray, mu r • r by
    intro z hz; exact hmain _ z le_rfl hz
  intro n
  induction n with
  | zero =>
      intro z hdim hz
      have hbot : polyKer V z = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      have hzV : z ∈ Vert := (Set.Finite.mem_toFinset _).mpr ⟨hz, hbot⟩
      refine ⟨fun u ↦ if u = z then 1 else 0, fun _ ↦ 0,
        fun u _ ↦ by dsimp only; split_ifs <;> norm_num,
        by rw [Finset.sum_ite_eq' Vert z]; simp [hzV],
        fun _ _ ↦ le_rfl, ?_⟩
      rw [Finset.sum_eq_single z]
      · simp
      · intro u _ hne; simp [hne]
      · intro hm; exact absurd hzV hm
  | succ n ih =>
      intro z hdim hz
      by_cases hbot : polyKer V z = ⊥
      · have hzV : z ∈ Vert := (Set.Finite.mem_toFinset _).mpr ⟨hz, hbot⟩
        refine ⟨fun u ↦ if u = z then 1 else 0, fun _ ↦ 0,
          fun u _ ↦ by dsimp only; split_ifs <;> norm_num,
          by rw [Finset.sum_ite_eq' Vert z]; simp [hzV],
          fun _ _ ↦ le_rfl, ?_⟩
        rw [Finset.sum_eq_single z]
        · simp
        · intro u _ hne; simp [hne]
        · intro hm; exact absurd hzV hm
      · obtain ⟨h0, hh0_mem, hh0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        by_cases hboth : (∃ v ∈ V, 0 < inner ℝ v h0) ∧ (∃ v ∈ V, inner ℝ v h0 < 0)
        · obtain ⟨⟨vp, hvpV, hvp_pos⟩, ⟨vm, hvmV, hvm_neg⟩⟩ := hboth
          let Pneg : Finset E := V.filter fun v ↦ inner ℝ v h0 < 0
          let Ppos : Finset E := V.filter fun v ↦ 0 < inner ℝ v h0
          obtain ⟨v₁, hv₁, hv₁_min⟩ := Finset.exists_min_image Pneg
            (fun v ↦ (inner ℝ v z - 1) / (-inner ℝ v h0))
            ⟨vm, Finset.mem_filter.mpr ⟨hvmV, hvm_neg⟩⟩
          obtain ⟨v₂, hv₂, hv₂_min⟩ := Finset.exists_min_image Ppos
            (fun v ↦ (inner ℝ v z - 1) / inner ℝ v h0) ⟨vp, Finset.mem_filter.mpr ⟨hvpV, hvp_pos⟩⟩
          have hv₁V := (Finset.mem_filter.mp hv₁).1
          have hv₁h := (Finset.mem_filter.mp hv₁).2
          have hv₂V := (Finset.mem_filter.mp hv₂).1
          have hv₂h := (Finset.mem_filter.mp hv₂).2
          have hv₁z : 1 < inner ℝ v₁ z := lt_of_le_of_ne (hz v₁ hv₁V) fun h1 ↦
            hv₁h.ne (hh0_mem v₁ hv₁V h1.symm)
          have hv₂z : 1 < inner ℝ v₂ z := lt_of_le_of_ne (hz v₂ hv₂V) fun h1 ↦
            hv₂h.ne' (hh0_mem v₂ hv₂V h1.symm)
          let tp : ℝ := (inner ℝ v₁ z - 1) / (-inner ℝ v₁ h0)
          let tm : ℝ := (inner ℝ v₂ z - 1) / inner ℝ v₂ h0
          have htp : 0 < tp := div_pos (sub_pos.mpr hv₁z) (neg_pos.mpr hv₁h)
          have htm : 0 < tm := div_pos (sub_pos.mpr hv₂z) hv₂h
          let zp : E := z + tp • h0
          let zm : E := z - tm • h0
          have hzp_ge : ∀ v ∈ V, 1 ≤ inner ℝ v zp := fun v hv ↦ by
            dsimp only [zp]; rw [inner_add_right, real_inner_smul_right]
            by_cases hvh : inner ℝ v h0 < 0
            · have hmul := (le_div_iff₀ (neg_pos.mpr hvh)).mp
                (hv₁_min v (Finset.mem_filter.mpr ⟨hv, hvh⟩))
              dsimp only [tp]; linarith
            · linarith [hz v hv, mul_nonneg htp.le (le_of_not_gt hvh)]
          have hzm_ge : ∀ v ∈ V, 1 ≤ inner ℝ v zm := fun v hv ↦ by
            dsimp only [zm]; rw [inner_sub_right, real_inner_smul_right]
            by_cases hvh : 0 < inner ℝ v h0
            · have hmul := (le_div_iff₀ hvh).mp
                (hv₂_min v (Finset.mem_filter.mpr ⟨hv, hvh⟩))
              dsimp only [tm]; linarith
            · linarith [hz v hv, mul_nonpos_of_nonneg_of_nonpos htm.le (le_of_not_gt hvh)]
          have hzp_lt : polyKer V zp < polyKer V z := by
            refine lt_of_le_of_ne (fun x hx v hv hvz ↦ hx v hv ?_) fun heq ↦ ?_
            · dsimp only [zp]
              rw [inner_add_right, real_inner_smul_right, hvz, hh0_mem v hv hvz, mul_zero, add_zero]
            · have hh_in : h0 ∈ polyKer V zp := heq.symm ▸ hh0_mem
              have hv₁_1 : inner ℝ v₁ zp = 1 := by
                dsimp only [zp, tp]; rw [inner_add_right, real_inner_smul_right]
                have hne : inner ℝ v₁ h0 ≠ 0 := hv₁h.ne
                field_simp [hne]; ring
              exact hv₁h.ne (hh_in v₁ hv₁V hv₁_1)
          have hzm_lt : polyKer V zm < polyKer V z := by
            refine lt_of_le_of_ne (fun x hx v hv hvz ↦ hx v hv ?_) fun heq ↦ ?_
            · dsimp only [zm]
              rw [inner_sub_right, real_inner_smul_right, hvz, hh0_mem v hv hvz, mul_zero, sub_zero]
            · have hh_in : h0 ∈ polyKer V zm := heq.symm ▸ hh0_mem
              have hv₂_1 : inner ℝ v₂ zm = 1 := by
                dsimp only [zm, tm]; rw [inner_sub_right, real_inner_smul_right]
                field_simp [hv₂h.ne']; ring
              exact hv₂h.ne' (hh_in v₂ hv₂V hv₂_1)
          obtain ⟨lp, mp, hlp_nn, hlp_sum, hmp_nn, hzp_eq⟩ := ih zp
            (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hzp_lt).trans_le hdim)) hzp_ge
          obtain ⟨lm, mm, hlm_nn, hlm_sum, hmm_nn, hzm_eq⟩ := ih zm
            (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hzm_lt).trans_le hdim)) hzm_ge
          let a : ℝ := tm / (tp + tm)
          let b : ℝ := tp / (tp + tm)
          have ha : 0 ≤ a := div_nonneg htm.le (add_pos htp htm).le
          have hb : 0 ≤ b := div_nonneg htp.le (add_pos htp htm).le
          have hab : a + b = 1 := by
            dsimp only [a, b]; field_simp [(add_pos htp htm).ne']; ring
          have hz_comb : z = a • zp + b • zm := by
            dsimp only [zp, zm, a, b]
            rw [smul_add, smul_sub, smul_smul, smul_smul]
            have h1 : tm / (tp + tm) * tp - tp / (tp + tm) * tm = 0 := by ring
            calc z = (a + b) • z + (0 : ℝ) • h0 := by rw [hab]; simp
              _ = (tm / (tp + tm) + tp / (tp + tm)) • z +
                    (tm / (tp + tm) * tp - tp / (tp + tm) * tm) • h0 := by rw [h1]
              _ = _ := by rw [add_smul, sub_smul]; abel
          refine ⟨fun u ↦ a * lp u + b * lm u, fun r ↦ a * mp r + b * mm r,
            fun u hu ↦ add_nonneg (mul_nonneg ha (hlp_nn u hu)) (mul_nonneg hb (hlm_nn u hu)),
            by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlp_sum, hlm_sum,
              mul_one, mul_one, hab],
            fun r hr ↦ add_nonneg (mul_nonneg ha (hmp_nn r hr)) (mul_nonneg hb (hmm_nn r hr)), ?_⟩
          rw [hz_comb, hzp_eq, hzm_eq, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
            Finset.smul_sum, Finset.smul_sum]
          calc ((∑ u ∈ Vert, a • lp u • u) + ∑ r ∈ Ray, a • mp r • r) +
                ((∑ u ∈ Vert, b • lm u • u) + ∑ r ∈ Ray, b • mm r • r)
              = ((∑ u ∈ Vert, a • lp u • u) + ∑ u ∈ Vert, b • lm u • u) +
                ((∑ r ∈ Ray, a • mp r • r) + ∑ r ∈ Ray, b • mm r • r) := by abel
            _ = (∑ u ∈ Vert, (a * lp u + b * lm u) • u) +
                ∑ r ∈ Ray, (a * mp r + b * mm r) • r := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                congr 1
                · exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, smul_smul, smul_smul]
                · exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, smul_smul, smul_smul]
        · have hex_ne : ∃ v ∈ V, inner ℝ v h0 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hh0_ne (inner_eq_zero_of_span_top hspan hall)
          obtain ⟨h, hh_mem, hh_nn, vp, hvpV, hvp_pos⟩ :
              ∃ h ∈ polyKer V z, (∀ v ∈ V, 0 ≤ inner ℝ v h) ∧ ∃ vp ∈ V, 0 < inner ℝ vp h := by
            by_cases hp : ∃ v ∈ V, 0 < inner ℝ v h0
            · have hnn : ∀ v ∈ V, 0 ≤ inner ℝ v h0 := fun v hv ↦ by
                by_contra hlt; push Not at hlt; exact hboth ⟨hp, v, hv, hlt⟩
              exact ⟨h0, hh0_mem, hnn, hp⟩
            · push Not at hp
              obtain ⟨v₀, hv₀, hne⟩ := hex_ne
              have hlt : inner ℝ v₀ h0 < 0 := lt_of_le_of_ne (hp v₀ hv₀) hne
              refine ⟨-h0, Submodule.neg_mem _ hh0_mem, fun v hv ↦ by
                  rw [inner_neg_right]; linarith [hp v hv],
                v₀, hv₀, by rw [inner_neg_right]; linarith⟩
          let Ppos : Finset E := V.filter fun v ↦ 0 < inner ℝ v h
          obtain ⟨v₂, hv₂, hv₂_min⟩ := Finset.exists_min_image Ppos
            (fun v ↦ (inner ℝ v z - 1) / inner ℝ v h) ⟨vp, Finset.mem_filter.mpr ⟨hvpV, hvp_pos⟩⟩
          have hv₂V := (Finset.mem_filter.mp hv₂).1
          have hv₂h := (Finset.mem_filter.mp hv₂).2
          have hv₂z : 1 < inner ℝ v₂ z := lt_of_le_of_ne (hz v₂ hv₂V) fun h1 ↦
            hv₂h.ne' (hh_mem v₂ hv₂V h1.symm)
          let tm : ℝ := (inner ℝ v₂ z - 1) / inner ℝ v₂ h
          have htm : 0 < tm := div_pos (sub_pos.mpr hv₂z) hv₂h
          let zm : E := z - tm • h
          have hzm_ge : ∀ v ∈ V, 1 ≤ inner ℝ v zm := fun v hv ↦ by
            dsimp only [zm]; rw [inner_sub_right, real_inner_smul_right]
            by_cases hvh : 0 < inner ℝ v h
            · have hmul := (le_div_iff₀ hvh).mp (hv₂_min v (Finset.mem_filter.mpr ⟨hv, hvh⟩))
              linarith
            · linarith [hz v hv, mul_nonpos_of_nonneg_of_nonpos htm.le (le_of_not_gt hvh)]
          have hzm_lt : polyKer V zm < polyKer V z := by
            refine lt_of_le_of_ne (fun x hx v hv hvz ↦ hx v hv ?_) fun heq ↦ ?_
            · dsimp only [zm]
              rw [inner_sub_right, real_inner_smul_right, hvz, hh_mem v hv hvz, mul_zero, sub_zero]
            · have hh_in : h ∈ polyKer V zm := heq.symm ▸ hh_mem
              have hv₂_1 : inner ℝ v₂ zm = 1 := by
                dsimp only [zm, tm]; rw [inner_sub_right, real_inner_smul_right]
                field_simp [hv₂h.ne']; ring
              exact hv₂h.ne' (hh_in v₂ hv₂V hv₂_1)
          obtain ⟨lm, mm, hlm_nn, hlm_sum, hmm_nn, hzm_eq⟩ := ih zm
            (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hzm_lt).trans_le hdim)) hzm_ge
          let s : ℝ := inner ℝ (∑ v ∈ V, v) h
          have hs_pos : 0 < s := by
            dsimp only [s]; rw [sum_inner]
            exact lt_of_lt_of_le hvp_pos
              (Finset.single_le_sum (fun v hv ↦ hh_nn v hv) hvpV)
          obtain ⟨mr, hmr_nn, _, hr_eq⟩ := slice_decomp hspan (s⁻¹ • h)
            (fun v hv ↦ by
              rw [real_inner_smul_right]
              exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (hh_nn v hv))
            (by rw [real_inner_smul_right]; exact inv_mul_cancel₀ hs_pos.ne')
          refine ⟨lm, fun r ↦ mm r + (tm * s) * mr r, hlm_nn, hlm_sum,
            fun r hr ↦ add_nonneg (hmm_nn r hr) (mul_nonneg (mul_pos htm hs_pos).le (hmr_nn r hr)),
            ?_⟩
          have hz_split : z = zm + (tm * s) • (s⁻¹ • h) := by
            dsimp only [zm]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
            abel
          rw [hz_split, hzm_eq, hr_eq, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun r _ ↦ by rw [add_smul, smul_smul]

end PolyhedronDecomp

/-- Existence of a finite set of nonzero lattice vectors whose rank-one forms span
`hermSubspace F₀ N` (`\label{prop:br-vcc-span}`). -/
theorem exists_rankOne_span (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    ∃ V : Finset (Fin N → 𝓞 F₀), (∀ v ∈ V, v ≠ 0) ∧
      Submodule.span ℝ ((rankOneHerm F₀) '' (V : Set (Fin N → 𝓞 F₀))) = ⊤ := by
  classical
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  let S : Set ↥(hermSubspace F₀ N) := rankOneHerm F₀ '' { v : Fin N → 𝓞 F₀ | v ≠ 0 }
  have hS_top : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (archCone_open F₀ hN) (stdHerm F₀ N) (std_mem_cone F₀ N)
    let t : ℝ := r / (2 * (‖y‖ + 1))
    have ht_pos : 0 < t := div_pos hr_pos (by positivity)
    have hpert : stdHerm F₀ N + t • y ∈ archCone F₀ N := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      dsimp only [t]
      have h1 : r / (2 * (‖y‖ + 1)) * ‖y‖ < r / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg y]
      linarith
    have hmem_cone : ∀ q ∈ archCone F₀ N, q ∈ Submodule.span ℝ S := fun q hq ↦ by
      obtain ⟨c, _, hq_sum⟩ := cone_of_face F₀ hN hq
      rw [hq_sum]
      refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨v, ((mem_faceFinset F₀ hN hq v).mp hv).1, rfl⟩
    have hdiff : t • y ∈ Submodule.span ℝ S := by
      have := Submodule.sub_mem _ (hmem_cone _ hpert) (hmem_cone _ (std_mem_cone F₀ N))
      simpa using this
    have hsc := Submodule.smul_mem _ t⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsc
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℝ S
  have hB_fin : B.Finite := Set.finite_coe_iff.mp <|
    Module.Finite.finite_basis (Module.Basis.mk hB_li (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span, hS_top]))
  have hex : ∀ b : ↥hB_fin.toFinset, ∃ v : Fin N → 𝓞 F₀, v ≠ 0 ∧ rankOneHerm F₀ v = b.1 :=
    fun b ↦ hB_sub ((Set.Finite.mem_toFinset _).mp b.2)
  choose vOf hvOf_ne hvOf_eq using hex
  let V : Finset (Fin N → 𝓞 F₀) := hB_fin.toFinset.attach.image vOf
  refine ⟨V, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv; exact hvOf_ne b
  · rw [eq_top_iff, ← hS_top, ← hB_span]
    refine Submodule.span_mono fun b hb ↦ ?_
    have hbf : b ∈ hB_fin.toFinset := (Set.Finite.mem_toFinset _).mpr hb
    exact ⟨vOf ⟨b, hbf⟩, Finset.mem_image_of_mem vOf (Finset.mem_attach _ ⟨b, hbf⟩),
      hvOf_eq ⟨b, hbf⟩⟩

/-! ### 2. Equivariant Polyhedral Open Convex Subcover of Voronoï Stars -/

private theorem exists_outVecs_for_face {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    ∃ W : Finset ↥(hermSubspace F₀ N), W.Nonempty ∧
      (∀ v ∈ S.vecs, ∀ w ∈ W, 0 ≤ inner ℝ (rankOneHerm F₀ v) w) ∧
      (∀ q : ↥(hermSubspace F₀ N), q ∈ archCone F₀ N →
        (∀ hq : q ∈ archCone F₀ N, faceFinset F₀ hN hq = S.vecs) →
        ∀ w ∈ W, 0 < inner ℝ q w) ∧
      (∀ q : ↥(hermSubspace F₀ N), (hq : q ∈ archCone F₀ N) →
        (∀ w ∈ W, 0 < inner ℝ q w) → ⟨q, hq⟩ ∈ voronoiStar F₀ S) := by
  classical
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  obtain ⟨q₀, hq₀, hS_eq⟩ := face_vecs_eq F₀ hN S
  obtain ⟨hSne, y₀, hy₀_arg, hy₀_eq⟩ := exists_argmin_eq F₀ hN hq₀
  let FS : Set ↥(hermSubspace F₀ N) := ryshkovArgmin F₀ q₀
  have hFS_closed : IsClosed FS := by
    have heq : FS = ryshkovSet F₀ N ∩ { y | inner ℝ q₀ y ≤ inner ℝ q₀ y₀ } := Set.ext fun y ↦
      ⟨fun hy ↦ ⟨hy.1, hy.2 y₀ hy₀_arg.1⟩,
        fun ⟨hy, hle⟩ ↦ ⟨hy, fun z hz ↦ hle.trans (hy₀_arg.2 z hz)⟩⟩
    rw [heq]
    exact (ryshkovSet_closed F₀ hN).inter
      (isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const)
  have hFS_bdd : Bornology.IsBounded FS :=
    (ryshkov_sublevel_bdd F₀ hN isCompact_singleton (Set.singleton_subset_iff.mpr hq₀)
      (inner ℝ q₀ y₀)).subset fun y hy ↦ ⟨hy.1, q₀, rfl, hy.2 y₀ hy₀_arg.1⟩
  have hFS_cpt : IsCompact FS := Metric.isCompact_of_isClosed_isBounded hFS_closed hFS_bdd
  have hFS_cone : FS ⊆ archCone F₀ N := fun _ hy ↦ hy.1.1
  obtain ⟨δ, hδ_pos, hδ_cone⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ FS, ∀ z : ↥(hermSubspace F₀ N), dist z y ≤ δ → z ∈ archCone F₀ N := by
    have hcov : ∀ y ∈ FS, ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ archCone F₀ N := fun y hy ↦
      Metric.isOpen_iff.mp (archCone_open F₀ hN) y (hFS_cone hy)
    choose rOf hr_pos hr_sub using hcov
    have hopen : FS ⊆ ⋃ y : ↥FS, Metric.ball y.1 (rOf y.1 y.2 / 2) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos y hy))⟩
    obtain ⟨t, ht_cov⟩ := hFS_cpt.elim_finite_subcover
      (fun y : ↥FS ↦ Metric.ball y.1 (rOf y.1 y.2 / 2)) (fun _ ↦ Metric.isOpen_ball) hopen
    have ht_ne : t.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at ht_cov
      have := ht_cov hy₀_arg; simp at this
    let δ : ℝ := t.inf' ht_ne (fun y ↦ rOf y.1 y.2 / 4)
    have hδp : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ by linarith [hr_pos y.1 y.2]
    refine ⟨δ, hδp, fun y hy z hzy ↦ ?_⟩
    obtain ⟨y₁, hy₁t, hyy₁⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    have hδ_le : δ ≤ rOf y₁.1 y₁.2 / 4 := Finset.inf'_le _ hy₁t
    have hdist : dist z y₁.1 < rOf y₁.1 y₁.2 := by
      have htri := dist_triangle z y y₁.1
      have hb := Metric.mem_ball.mp hyy₁
      linarith [hr_pos y₁.1 y₁.2]
    exact hr_sub y₁.1 y₁.2 (Metric.mem_ball.mpr hdist)
  let Ncl : Set ↥(hermSubspace F₀ N) := { z | ∃ y ∈ FS, dist z y ≤ δ }
  have hNcl_cpt : IsCompact Ncl := by
    have himg : Ncl = (fun p : ↥(hermSubspace F₀ N) × ↥(hermSubspace F₀ N) ↦ p.1 + p.2) ''
        (FS ×ˢ Metric.closedBall 0 δ) := Set.ext fun z ↦
      ⟨fun ⟨y, hy, hzy⟩ ↦
        ⟨(y, z - y), ⟨hy, by simpa [Metric.mem_closedBall, dist_eq_norm] using hzy⟩,
          add_sub_cancel y z⟩,
       fun ⟨⟨y, w⟩, ⟨hy, hw⟩, hz⟩ ↦ ⟨y, hy, by
          rw [← hz]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw⟩⟩
    rw [himg]
    exact (hFS_cpt.prod (isCompact_closedBall 0 δ)).image continuous_add
  have hNcl_sub : Ncl ⊆ archCone F₀ N := fun z ⟨y, hy, hzy⟩ ↦ hδ_cone y hy z hzy
  obtain ⟨ε, hε_pos, hε_marg⟩ := cone_margin_pos F₀ hN hNcl_cpt hNcl_sub
    ⟨y₀, y₀, hy₀_arg, by simp [hδ_pos.le]⟩
  let V₁ : Finset (Fin N → 𝓞 F₀) :=
    ((sublevel_finite F₀ (isArchMetric_stdArchMetric F₀ N) ε⁻¹).toFinset).filter fun v ↦ v ≠ 0
  obtain ⟨Vspan, hVspan_ne, hVspan_top⟩ := exists_rankOne_span F₀ hN
  let VS : Finset (Fin N → 𝓞 F₀) := S.vecs ∪ V₁ ∪ Vspan
  have hVS_ne : ∀ v ∈ VS, v ≠ 0 := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_union.mp hv1 with hS | h1
      · exact ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hS)).1
      · exact (Finset.mem_filter.mp h1).2
    · exact hVspan_ne v hv2
  let Vherm : Finset ↥(hermSubspace F₀ N) := VS.image (rankOneHerm F₀)
  have hVherm_span : Submodule.span ℝ (Vherm : Set ↥(hermSubspace F₀ N)) = ⊤ := by
    rw [eq_top_iff, ← hVspan_top]
    refine Submodule.span_mono fun x hx ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hv))
  have hrysh_sub_P : ∀ z ∈ ryshkovSet F₀ N, ∀ r ∈ Vherm, 1 ≤ inner ℝ r z := by
    intro z hz r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    rw [inner_rankOne]
    exact hz.2.trans (archMin_le_archTraceEval F₀ hz.1 (hVS_ne v hv))
  have hP_inter_Ncl : ∀ z ∈ Ncl, (∀ r ∈ Vherm, 1 ≤ inner ℝ r z) → z ∈ ryshkovSet F₀ N := by
    intro z hzN hzP
    refine ⟨hNcl_sub hzN, ?_⟩
    obtain ⟨_, ⟨vz, hvz⟩, _⟩ := archMin_pos_and_finite F₀ hN (hNcl_sub hzN)
    rw [← hvz.2, ← inner_rankOne]
    by_cases hle : archTraceEval F₀ (stdArchMetric F₀ N) vz ≤ ε⁻¹
    · exact hzP (rankOneHerm F₀ vz) (Finset.mem_image_of_mem _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hle, hvz.1⟩))))
    · have hgt : ε⁻¹ < inner ℝ (rankOneHerm F₀ vz) (stdHerm F₀ N) := by
        rw [inner_rankOne, stdHerm_eval]; exact lt_of_not_ge hle
      have hmarg := hε_marg z hzN
      have hnn : 0 ≤ inner ℝ (rankOneHerm F₀ vz) (z - ε • stdHerm F₀ N) := by
        rw [inner_rankOne]
        exact (archMin_pos_and_finite F₀ hN hmarg).1.le.trans
          (archMin_le_archTraceEval F₀ hmarg hvz.1)
      rw [inner_sub_right, real_inner_smul_right] at hnn
      have h1 : 1 < ε * inner ℝ (rankOneHerm F₀ vz) (stdHerm F₀ N) := by
        have := (inv_lt_iff_one_lt_mul₀' hε_pos).mp hgt; linarith
      linarith
  have hFS_char : ∀ u : ↥(hermSubspace F₀ N),
      (∀ r ∈ Vherm, 1 ≤ inner ℝ r u) →
      (∀ v ∈ S.vecs, inner ℝ (rankOneHerm F₀ v) u = 1) → u ∈ FS := by
    intro u huP huS
    let T : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • y₀ + t • u ∈ FS }
    have hT0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hy₀_arg⟩
    have hT_closed : IsClosed T :=
      isClosed_Icc.inter (hFS_closed.preimage
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)))
    have hT_open : ∀ t ∈ T, ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < η → s ∈ T := by
      intro t ht
      refine ⟨δ / (‖u - y₀‖ + 1), div_pos hδ_pos (by positivity), fun s hs hst ↦ ⟨hs, ?_⟩⟩
      let yt := (1 - t) • y₀ + t • u
      let ys := (1 - s) • y₀ + s • u
      have hdist : dist ys yt ≤ δ := by
        rw [dist_eq_norm]
        have hdiff : ys - yt = (s - t) • (u - y₀) := by
          dsimp only [ys, yt]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have hlt := (lt_div_iff₀ (show (0 : ℝ) < ‖u - y₀‖ + 1 by positivity)).mp hst
        nlinarith [abs_nonneg (s - t), norm_nonneg (u - y₀)]
      have hysP : ∀ r ∈ Vherm, 1 ≤ inner ℝ r ys := fun r hr ↦ by
        dsimp only [ys]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1 : 1 ≤ inner ℝ r y₀ := hrysh_sub_P y₀ hy₀_arg.1 r hr
        have h2 : 1 ≤ inner ℝ r u := huP r hr
        nlinarith [hs.1, hs.2]
      have hys_rysh : ys ∈ ryshkovSet F₀ N := hP_inter_Ncl ys ⟨yt, ht.2, hdist⟩ hysP
      exact cone_mem_argmin F₀ (hS_eq hq₀ ▸ cone_of_face F₀ hN hq₀) hys_rysh fun v hv ↦ by
        refine ⟨((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv)).1, ?_⟩
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1 := ((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
          y₀ hy₀_arg
        rw [h1, huS v hv]; ring
    have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦ ht.1
    have hT_eq : T = Set.Icc (0 : ℝ) 1 := by
      by_contra hne
      have hopenT : IsOpen { s : Set.Icc (0 : ℝ) 1 | s.1 ∈ T } :=
        Metric.isOpen_iff.mpr fun s hs ↦ by
        obtain ⟨η, hη, hok⟩ := hT_open s.1 hs
        exact ⟨η, hη, fun x hx ↦ hok x.1 x.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hx)⟩
      have hclosedT : IsClosed { s : Set.Icc (0 : ℝ) 1 | s.1 ∈ T } :=
        hT_closed.preimage continuous_subtype_val
      have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
        Subtype.connectedSpace ⟨isConnected_Icc (zero_le_one (α := ℝ)) |>.nonempty,
          (isConnected_Icc (zero_le_one (α := ℝ))).isPreconnected⟩
      have hall := IsClopen.eq_univ ⟨hclosedT, hopenT⟩ ⟨⟨0, le_rfl, zero_le_one⟩, hT0⟩
      apply hne
      refine Set.Subset.antisymm hT_sub fun s hs ↦ ?_
      have : (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) ∈ { x : Set.Icc (0 : ℝ) 1 | x.1 ∈ T } := by
        rw [hall]; trivial
      exact this
    have h1T : (1 : ℝ) ∈ T := hT_eq.symm ▸ ⟨zero_le_one, le_rfl⟩
    simpa using h1T.2
  obtain ⟨Vert, Ray, hVert_P, hRay_rec, hdecomp⟩ := polyhedron_decomp hVherm_span
  let VertOut : Finset ↥(hermSubspace F₀ N) := Vert.filter fun u ↦ u ∉ FS
  let W : Finset ↥(hermSubspace F₀ N) := (VertOut.image fun u ↦ u - y₀) ∪ Ray
  have h2y₀_not : (2 : ℝ) • y₀ ∉ FS := fun hmem ↦ by
    obtain ⟨v₀, hv₀⟩ := hSne
    have hv₀_eq := ((mem_faceSet F₀ q₀ v₀).mp ((mem_faceFinset F₀ hN hq₀ v₀).mp hv₀)).2
    have h1 := hv₀_eq y₀ hy₀_arg
    have h2 := hv₀_eq ((2 : ℝ) • y₀) hmem
    rw [real_inner_smul_right, h1] at h2
    linarith
  have h2y₀_P : ∀ r ∈ Vherm, 1 ≤ inner ℝ r ((2 : ℝ) • y₀) := fun r hr ↦ by
    rw [real_inner_smul_right]; linarith [hrysh_sub_P y₀ hy₀_arg.1 r hr]
  have hW_ne : W.Nonempty := by
    obtain ⟨lam, mu, hlam_nn, hlam_sum, hmu_nn, h2eq⟩ := hdecomp ((2 : ℝ) • y₀) h2y₀_P
    by_cases hexR : ∃ d ∈ Ray, 0 < mu d
    · obtain ⟨d, hdR, _⟩ := hexR; exact ⟨d, Finset.mem_union_right _ hdR⟩
    · push Not at hexR
      have hmu0 : ∀ d ∈ Ray, mu d = 0 := fun d hd ↦ le_antisymm (hexR d hd) (hmu_nn d hd)
      have hexV : ∃ u ∈ VertOut, 0 < lam u := by
        by_contra hall; push Not at hall
        have hlam_out0 : ∀ u ∈ Vert, u ∉ FS → lam u = 0 := fun u hu hnot ↦
          le_antisymm (hall u (Finset.mem_filter.mpr ⟨hu, hnot⟩)) (hlam_nn u hu)
        have h2FS : (2 : ℝ) • y₀ ∈ FS := hFS_char _ h2y₀_P fun v hv ↦ by
          have hR0 : ∑ d ∈ Ray, mu d • d = 0 :=
            Finset.sum_eq_zero fun d hd ↦ by rw [hmu0 d hd, zero_smul]
          rw [h2eq, hR0, add_zero, inner_sum]
          have hterm : ∀ u ∈ Vert, inner ℝ (rankOneHerm F₀ v) (lam u • u) = lam u := fun u hu ↦ by
            rw [real_inner_smul_right]
            by_cases huF : u ∈ FS
            · rw [((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
                u huF, mul_one]
            · rw [hlam_out0 u hu huF, zero_mul]
          rw [Finset.sum_congr rfl hterm, hlam_sum]
        exact h2y₀_not h2FS
      obtain ⟨u, huO, _⟩ := hexV
      exact ⟨u - y₀, Finset.mem_union_left _ (Finset.mem_image_of_mem _ huO)⟩
  refine ⟨W, hW_ne, ?_, ?_, ?_⟩
  · intro v hv w hw
    have hv_mem : rankOneHerm F₀ v ∈ Vherm :=
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
    rcases Finset.mem_union.mp hw with hwV | hwR
    · obtain ⟨u, huO, rfl⟩ := Finset.mem_image.mp hwV
      rw [inner_sub_right]
      have h1 := ((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
        y₀ hy₀_arg
      linarith [hVert_P u (Finset.mem_filter.mp huO).1 _ hv_mem]
    · exact (hRay_rec w hwR).1 _ hv_mem
  · intro q hq hfq w hw
    have hy₀_q : y₀ ∈ ryshkovArgmin F₀ q :=
      cone_mem_argmin F₀ (by rw [← hfq hq]; exact cone_of_face F₀ hN hq) hy₀_arg.1 fun u hu ↦
        ⟨((mem_faceFinset F₀ hN hq₀ u).mp (hS_eq hq₀ ▸ hu)).1,
          ((mem_faceSet F₀ q₀ u).mp ((mem_faceFinset F₀ hN hq₀ u).mp (hS_eq hq₀ ▸ hu))).2
            y₀ hy₀_arg⟩
    rcases Finset.mem_union.mp hw with hwV | hwR
    · obtain ⟨u, huO, rfl⟩ := Finset.mem_image.mp hwV
      have huVert := (Finset.mem_filter.mp huO).1
      have huNot := (Finset.mem_filter.mp huO).2
      let t : ℝ := min 1 (δ / (‖u - y₀‖ + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : ↥(hermSubspace F₀ N) := (1 - t) • y₀ + t • u
      have hyt_dist : dist yt y₀ ≤ δ := by
        rw [dist_eq_norm]
        have hdiff : yt - y₀ = t • (u - y₀) := by
          dsimp only [yt]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have hle : t * (‖u - y₀‖ + 1) ≤ δ :=
          (le_div_iff₀ (show (0 : ℝ) < ‖u - y₀‖ + 1 by positivity)).mp (min_le_right 1 _)
        nlinarith [norm_nonneg (u - y₀)]
      have hyt_P : ∀ r ∈ Vherm, 1 ≤ inner ℝ r yt := fun r hr ↦ by
        dsimp only [yt]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith [hrysh_sub_P y₀ hy₀_arg.1 r hr, hVert_P u huVert r hr]
      have hyt_rysh : yt ∈ ryshkovSet F₀ N := hP_inter_Ncl yt ⟨y₀, hy₀_arg, hyt_dist⟩ hyt_P
      have hge : inner ℝ q y₀ ≤ inner ℝ q yt := hy₀_q.2 yt hyt_rysh
      have hyt_eq : yt = y₀ + t • (u - y₀) := by
        dsimp only [yt]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [hyt_eq, inner_add_right, real_inner_smul_right] at hge
      have hnn : 0 ≤ inner ℝ q (u - y₀) := by nlinarith
      by_contra hle0
      have h0 : inner ℝ q (u - y₀) = 0 := le_antisymm (le_of_not_gt hle0) hnn
      have hyt_arg : yt ∈ ryshkovArgmin F₀ q := ⟨hyt_rysh, fun z hz ↦ by
        rw [hyt_eq, inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero]
        exact hy₀_q.2 z hz⟩
      have hu_FS : u ∈ FS := hFS_char u (hVert_P u huVert) fun v hv ↦ by
        have h1 := ((mem_faceSet F₀ q v).mp ((mem_faceFinset F₀ hN hq v).mp
          (hfq hq ▸ hv))).2 yt hyt_arg
        have h2 := ((mem_faceSet F₀ q v).mp ((mem_faceFinset F₀ hN hq v).mp
          (hfq hq ▸ hv))).2 y₀ hy₀_q
        rw [hyt_eq, inner_add_right, real_inner_smul_right, inner_sub_right, h2] at h1
        nlinarith
      exact huNot hu_FS
    · have hw_ne : w ≠ 0 := fun h0 ↦ by
        have h1 := (hRay_rec w hwR).2; rw [h0, inner_zero_right] at h1; norm_num at h1
      let t : ℝ := δ / (‖w‖ + 1)
      have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
      let yt : ↥(hermSubspace F₀ N) := y₀ + t • w
      have hyt_dist : dist yt y₀ ≤ δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        dsimp only [t]
        have hle : δ / (‖w‖ + 1) * ‖w‖ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
        exact hle
      have hyt_P : ∀ r ∈ Vherm, 1 ≤ inner ℝ r yt := fun r hr ↦ by
        dsimp only [yt]; rw [inner_add_right, real_inner_smul_right]
        linarith [hrysh_sub_P y₀ hy₀_arg.1 r hr, mul_nonneg ht_pos.le ((hRay_rec w hwR).1 r hr)]
      have hyt_rysh : yt ∈ ryshkovSet F₀ N := hP_inter_Ncl yt ⟨y₀, hy₀_arg, hyt_dist⟩ hyt_P
      have hge := hy₀_q.2 yt hyt_rysh
      dsimp only [yt] at hge
      rw [inner_add_right, real_inner_smul_right] at hge
      have hnn : 0 ≤ inner ℝ q w := by nlinarith
      by_contra hle0
      have h0 : inner ℝ q w = 0 := le_antisymm (le_of_not_gt hle0) hnn
      have hyt_arg : yt ∈ ryshkovArgmin F₀ q := ⟨hyt_rysh, fun z hz ↦ by
        dsimp only [yt]; rw [inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero]
        exact hy₀_q.2 z hz⟩
      have hwS0 : ∀ v ∈ S.vecs, inner ℝ (rankOneHerm F₀ v) w = 0 := fun v hv ↦ by
        have h1 := ((mem_faceSet F₀ q v).mp ((mem_faceFinset F₀ hN hq v).mp
          (hfq hq ▸ hv))).2 yt hyt_arg
        have h2 := ((mem_faceSet F₀ q v).mp ((mem_faceFinset F₀ hN hq v).mp
          (hfq hq ▸ hv))).2 y₀ hy₀_q
        dsimp only [yt] at h1
        rw [inner_add_right, real_inner_smul_right, h2] at h1
        nlinarith
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hFS_bdd
      let s : ℝ := (|B| + ‖y₀‖ + 1) / ‖w‖
      have hs_pos : 0 < s := div_pos (by positivity) (norm_pos_iff.mpr hw_ne)
      have hray_in : y₀ + s • w ∈ FS := hFS_char _
        (fun r hr ↦ by
          rw [inner_add_right, real_inner_smul_right]
          linarith [hrysh_sub_P y₀ hy₀_arg.1 r hr, mul_nonneg hs_pos.le ((hRay_rec w hwR).1 r hr)])
        (fun v hv ↦ by
          rw [inner_add_right, real_inner_smul_right, hwS0 v hv, mul_zero, add_zero]
          exact ((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
            y₀ hy₀_arg)
      have hnb := hB _ hray_in
      have htri : ‖s • w‖ - ‖y₀‖ ≤ ‖y₀ + s • w‖ := by
        have := norm_add_le (y₀ + s • w) (-y₀); simp only [add_neg_cancel_comm, norm_neg] at this
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at htri
      dsimp only [s] at htri
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)] at htri
      linarith [le_abs_self B]
  · intro q hq hpos
    obtain ⟨yStar, hyStar_FS, hyStar_min⟩ := hFS_cpt.exists_isMinOn ⟨y₀, hy₀_arg⟩
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
    have harg_sub : ∀ z ∈ ryshkovArgmin F₀ q, z ∈ FS := fun z hz ↦ by
      by_contra hzNot
      obtain ⟨lam, mu, hlam_nn, hlam_sum, hmu_nn, hzeq⟩ :=
        hdecomp z (hrysh_sub_P z hz.1)
      have hstrict : inner ℝ q yStar < inner ℝ q z := by
        have hq_u : ∀ u ∈ Vert, inner ℝ q yStar ≤ inner ℝ q u := fun u hu ↦ by
          by_cases huF : u ∈ FS
          · exact isMinOn_iff.mp hyStar_min u huF
          · have hlt : 0 < inner ℝ q (u - y₀) :=
              hpos _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, huF⟩)))
            rw [inner_sub_right] at hlt
            have hmin0 : inner ℝ q yStar ≤ inner ℝ q y₀ := isMinOn_iff.mp hyStar_min y₀ hy₀_arg
            linarith
        have hq_r : ∀ r ∈ Ray, 0 < inner ℝ q r := fun r hr ↦
          hpos r (Finset.mem_union_right _ hr)
        rw [hzeq, inner_add_right, inner_sum, inner_sum]
        have hsum1 : inner ℝ q yStar ≤ ∑ u ∈ Vert, inner ℝ q (lam u • u) := by
          calc inner ℝ q yStar = (∑ u ∈ Vert, lam u) * inner ℝ q yStar := by rw [hlam_sum, one_mul]
            _ = ∑ u ∈ Vert, lam u * inner ℝ q yStar := Finset.sum_mul ..
            _ ≤ ∑ u ∈ Vert, inner ℝ q (lam u • u) := Finset.sum_le_sum fun u hu ↦ by
                rw [real_inner_smul_right]
                exact mul_le_mul_of_nonneg_left (hq_u u hu) (hlam_nn u hu)
        have hsum2 : 0 ≤ ∑ r ∈ Ray, inner ℝ q (mu r • r) :=
          Finset.sum_nonneg fun r hr ↦ by
            rw [real_inner_smul_right]; exact mul_nonneg (hmu_nn r hr) (hq_r r hr).le
        by_cases hexR : ∃ r ∈ Ray, 0 < mu r
        · obtain ⟨r₀, hr₀, hmu₀⟩ := hexR
          have hpos2 : 0 < ∑ r ∈ Ray, inner ℝ q (mu r • r) := lt_of_lt_of_le
            (by rw [real_inner_smul_right]; exact mul_pos hmu₀ (hq_r r₀ hr₀))
            (Finset.single_le_sum (fun r hr ↦ by
              rw [real_inner_smul_right]; exact mul_nonneg (hmu_nn r hr) (hq_r r hr).le) hr₀)
          linarith
        · push Not at hexR
          have hmu0 : ∀ r ∈ Ray, mu r = 0 := fun r hr ↦ le_antisymm (hexR r hr) (hmu_nn r hr)
          have hexV : ∃ u ∈ Vert, u ∉ FS ∧ 0 < lam u := by
            by_contra hall; push Not at hall
            have hlam_out0 : ∀ u ∈ Vert, u ∉ FS → lam u = 0 := fun u hu hnot ↦
              le_antisymm (hall u hu hnot) (hlam_nn u hu)
            refine hzNot (hFS_char z (hrysh_sub_P z hz.1) fun v hv ↦ ?_)
            have hR0 : ∑ r ∈ Ray, mu r • r = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by rw [hmu0 r hr, zero_smul]
            rw [hzeq, hR0, add_zero, inner_sum]
            have hterm : ∀ u ∈ Vert, inner ℝ (rankOneHerm F₀ v) (lam u • u) = lam u := fun u hu ↦ by
              rw [real_inner_smul_right]
              by_cases huF : u ∈ FS
              · rw [((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
                  u huF, mul_one]
              · rw [hlam_out0 u hu huF, zero_mul]
            rw [Finset.sum_congr rfl hterm, hlam_sum]
          obtain ⟨u₀, hu₀V, hu₀Not, hlam₀⟩ := hexV
          have hlt_u₀ : inner ℝ q yStar < inner ℝ q u₀ := by
            have hlt : 0 < inner ℝ q (u₀ - y₀) :=
              hpos _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu₀V, hu₀Not⟩)))
            rw [inner_sub_right] at hlt
            have hmin0 : inner ℝ q yStar ≤ inner ℝ q y₀ := isMinOn_iff.mp hyStar_min y₀ hy₀_arg
            linarith
          have hlt1 : inner ℝ q yStar < ∑ u ∈ Vert, inner ℝ q (lam u • u) := by
            calc inner ℝ q yStar = ∑ u ∈ Vert, lam u * inner ℝ q yStar := by
                  rw [← Finset.sum_mul, hlam_sum, one_mul]
              _ < ∑ u ∈ Vert, inner ℝ q (lam u • u) :=
                  Finset.sum_lt_sum (fun u hu ↦ by
                    rw [real_inner_smul_right]
                    exact mul_le_mul_of_nonneg_left (hq_u u hu) (hlam_nn u hu))
                    ⟨u₀, hu₀V, by
                      rw [real_inner_smul_right]; exact mul_lt_mul_of_pos_left hlt_u₀ hlam₀⟩
          linarith
      linarith [hz.2 yStar hyStar_FS.1]
    intro v hv
    refine (mem_faceSet F₀ q v).mpr
      ⟨((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv)).1, fun z hz ↦ ?_⟩
    exact ((mem_faceSet F₀ q₀ v).mp ((mem_faceFinset F₀ hN hq₀ v).mp (hS_eq hq₀ ▸ hv))).2
      z (harg_sub z hz)

/-- Unique `CongProdGroup F₀ N` element carrying the canonical orbit representative of `S` to `S`
(`\label{def:br-vcc-cover}`). -/
def faceOrbitElem {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (S : VoronoiFace F₀ N) : CongProdGroup F₀ N :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N)
    (VoronoiFace F₀ N)) S)).symm).choose

/-- Orbit-representative identity `faceOrbitElem S • ⟦S⟧.out = S`
(`\label{prop:br-vcc-cover}`). -/
theorem faceOrbitElem_smul {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (S : VoronoiFace F₀ N) :
    faceOrbitElem S •
      (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out = S :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N)
    (VoronoiFace F₀ N)) S)).symm).choose_spec

/-- Equivariance `faceOrbitElem (p • S) = p * faceOrbitElem S` (`1 ≤ N`)
(`\label{prop:br-vcc-cover}`). -/
theorem faceOrbitElem_smul_left {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N) :
    faceOrbitElem (p • S) = p * faceOrbitElem S := by
  have hq : Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) (p • S) =
      Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S :=
    Quotient.sound ⟨p, rfl⟩
  let rep := (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out
  have h1 : faceOrbitElem (p • S) • rep = p • S := by
    dsimp only [rep]; rw [← hq]; exact faceOrbitElem_smul (p • S)
  have h2 : (p * faceOrbitElem S) • rep = p • S := by
    rw [mul_smul, faceOrbitElem_smul S]
  have hstab : ((p * faceOrbitElem S)⁻¹ * faceOrbitElem (p • S)) ∈
      MulAction.stabilizer (CongProdGroup F₀ N) rep := by
    change ((p * faceOrbitElem S)⁻¹ * faceOrbitElem (p • S)) • rep = rep
    rw [mul_smul, h1, ← h2, inv_smul_smul]
  rw [stabilizer_congProd_face F₀ hN rep, Subgroup.mem_bot] at hstab
  exact inv_mul_eq_one.mp hstab |>.symm

private def outVecsRep (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (o : MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (VoronoiFace F₀ N)) :
    Finset ↥(hermSubspace F₀ N) :=
  (exists_outVecs_for_face hN o.out).choose

/-- `CongProdGroup F₀ N`-equivariant finite family of outward cone normals `W_out(S)`
(`\label{def:br-vcc-cover}`). -/
def voronoiOutVecs (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) : Finset ↥(hermSubspace F₀ N) := by
  classical
  exact (outVecsRep F₀ hN
      (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S)).image
    (hermPrimalAct F₀ (congProdToGL F₀ N (faceOrbitElem S))⁻¹.1)

/-- Equivariant polyhedral open convex subcover `U_conv(S) ⊆ archCone F₀ N`
(`\label{def:br-vcc-cover}`). -/
@[expose]
def voronoiConvCover (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) : Set ↥(hermSubspace F₀ N) :=
  { q : ↥(hermSubspace F₀ N) | q ∈ archCone F₀ N ∧
    ∀ w ∈ voronoiOutVecs F₀ hN S, 0 < inner ℝ q w }

/-- Nonemptiness of `voronoiOutVecs F₀ hN S` (`\label{prop:br-vcc-cover}`). -/
theorem voronoiOutVecs_nonempty {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) : (voronoiOutVecs F₀ hN S).Nonempty := by
  classical
  exact ((exists_outVecs_for_face hN
    (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out).choose_spec.1
    ).image _

/-- Equivariance of `voronoiOutVecs` under `CongProdGroup F₀ N` (`1 ≤ N`)
(`\label{prop:br-vcc-cover}`). -/
@[simp]
theorem mem_voronoiOutVecs_smul_iff {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N) (w : ↥(hermSubspace F₀ N)) :
    w ∈ voronoiOutVecs F₀ hN (p • S) ↔
      hermPrimalAct F₀ (congProdToGL F₀ N p).1 w ∈ voronoiOutVecs F₀ hN S := by
  classical
  have hq : Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) (p • S) =
      Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S :=
    Quotient.sound ⟨p, rfl⟩
  unfold voronoiOutVecs
  rw [hq, faceOrbitElem_smul_left hN p S, Finset.mem_image, Finset.mem_image]
  let gp := (congProdToGL F₀ N p).1
  let gS := (congProdToGL F₀ N (faceOrbitElem S)).1
  have hinv_mul : (congProdToGL F₀ N (p * faceOrbitElem S))⁻¹.1 = gS⁻¹ * gp⁻¹ := by
    rw [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul]; rfl
  have hinv_S : (congProdToGL F₀ N (faceOrbitElem S))⁻¹.1 = gS⁻¹ := rfl
  constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    refine ⟨w₀, hw₀, ?_⟩
    rw [hinv_mul, hinv_S]
    change hermPrimalAct F₀ gS⁻¹ w₀ = hermPrimalAct F₀ gp (hermPrimalAct F₀ (gS⁻¹ * gp⁻¹) w₀)
    rw [← hermPrimalAct_mul, inv_mul_cancel_right]
  · rintro ⟨w₀, hw₀, heq⟩
    refine ⟨w₀, hw₀, ?_⟩
    rw [hinv_mul, hermPrimalAct_mul]
    have h1 := congrArg (hermPrimalAct F₀ gp⁻¹) heq
    change hermPrimalAct F₀ gp⁻¹ (hermPrimalAct F₀ gS⁻¹ w₀) =
      hermPrimalAct F₀ gp⁻¹ (hermPrimalAct F₀ gp w) at h1
    rw [← hermPrimalAct_mul F₀ gp gp⁻¹, mul_inv_cancel, hermPrimalAct_one] at h1
    exact h1

/-- Nonnegativity of `⟪rankOneHerm F₀ v, w⟫` for `v ∈ S.vecs` and `w ∈ voronoiOutVecs F₀ hN S`
(`\label{prop:br-vcc-cover}`). -/
theorem inner_rankOne_voronoiOutVecs_nonneg {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) {v : Fin N → 𝓞 F₀} (hv : v ∈ S.vecs)
    {w : ↥(hermSubspace F₀ N)} (hw : w ∈ voronoiOutVecs F₀ hN S) :
    0 ≤ inner ℝ (rankOneHerm F₀ v) w := by
  classical
  unfold voronoiOutVecs at hw
  obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
  let rep := (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out
  let g := (congProdToGL F₀ N (faceOrbitElem S)).1
  have hv_img : v ∈ vecImg F₀ g rep.vecs := by
    have heq : S.vecs = vecImg F₀ g rep.vecs :=
      (congrArg VoronoiFace.vecs (faceOrbitElem_smul S)).symm
    exact heq ▸ hv
  obtain ⟨v₀, hv₀, rfl⟩ := (mem_vecImg F₀ g _ v).mp hv_img
  rw [← hermDualAct_rankOne F₀ g v₀]
  have hinv : (congProdToGL F₀ N (faceOrbitElem S))⁻¹.1 = g⁻¹ := rfl
  rw [hinv, inner_hermDual_primal F₀ g (rankOneHerm F₀ v₀) w₀]
  exact (exists_outVecs_for_face hN rep).choose_spec.2.1 v₀ hv₀ w₀ hw₀

/-- Strict positivity on the exact face cone: if `faceFinset(q) = S.vecs`, then
`q ∈ voronoiConvCover F₀ hN S` (`\label{thm:br-vcc-cover}`). -/
theorem mem_voronoiConvCover_of_faceEq {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) {q : ↥(hermSubspace F₀ N)} (hq : q ∈ archCone F₀ N)
    (hface : faceFinset F₀ hN hq = S.vecs) :
    q ∈ voronoiConvCover F₀ hN S := by
  classical
  refine ⟨hq, fun w hw ↦ ?_⟩
  unfold voronoiOutVecs at hw
  obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
  let rep := (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out
  let g := (congProdToGL F₀ N (faceOrbitElem S)).1
  have hinv : (congProdToGL F₀ N (faceOrbitElem S))⁻¹.1 = g⁻¹ := rfl
  let q₀ := hermDualAct F₀ g⁻¹ q
  have hq₀_cone : q₀ ∈ archCone F₀ N := hermDualAct_mem_cone F₀ g⁻¹ hq
  have hq_eq : q = hermDualAct F₀ g q₀ := by
    dsimp only [q₀]; rw [← hermDualAct_mul, mul_inv_cancel, hermDualAct_one]
  rw [hq_eq, hinv, inner_hermDual_primal]
  refine (exists_outVecs_for_face hN rep).choose_spec.2.2.1 q₀ hq₀_cone
    (fun hq₀' ↦ Finset.ext fun v ↦ ?_) w₀ hw₀
  rw [mem_faceFinset, faceSet_hermDualAct]
  have hS_vecs : S.vecs = vecImg F₀ g rep.vecs :=
    (congrArg VoronoiFace.vecs (faceOrbitElem_smul S)).symm
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huS : u ∈ S.vecs := hface ▸ (mem_faceFinset F₀ hN hq u).mpr hu
    rw [hS_vecs] at huS
    obtain ⟨v₀, hv₀, rfl⟩ := (mem_vecImg F₀ g _ u).mp huS
    simpa [mulVec_mulVec] using hv₀
  · intro hv
    refine ⟨g.val *ᵥ v, ?_, by simp [mulVec_mulVec]⟩
    rw [← mem_faceFinset F₀ hN hq, hface, hS_vecs]
    exact (mem_vecImg F₀ g _ _).mpr ⟨v, hv, rfl⟩

/-- Inclusion `voronoiConvCover F₀ hN S ⊆ voronoiStar F₀ S` (`\label{thm:br-vcc-cover}`). -/
theorem voronoiConvCover_subset_star {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (S : VoronoiFace F₀ N) {q : ↥(hermSubspace F₀ N)} (hq : q ∈ voronoiConvCover F₀ hN S) :
    ⟨q, hq.1⟩ ∈ voronoiStar F₀ S := by
  classical
  let rep := (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S).out
  let g := (congProdToGL F₀ N (faceOrbitElem S)).1
  have hinv : (congProdToGL F₀ N (faceOrbitElem S))⁻¹.1 = g⁻¹ := rfl
  let q₀ := hermDualAct F₀ g⁻¹ q
  have hq₀_cone : q₀ ∈ archCone F₀ N := hermDualAct_mem_cone F₀ g⁻¹ hq.1
  have hq_eq : q = hermDualAct F₀ g q₀ := by
    dsimp only [q₀]; rw [← hermDualAct_mul, mul_inv_cancel, hermDualAct_one]
  have hpos₀ : ∀ w₀ ∈ outVecsRep F₀ hN
      (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) S),
      0 < inner ℝ q₀ w₀ := fun w₀ hw₀ ↦ by
    have hw := hq.2 (hermPrimalAct F₀ g⁻¹ w₀) (by
      unfold voronoiOutVecs; rw [hinv]; exact Finset.mem_image_of_mem _ hw₀)
    rwa [hq_eq, inner_hermDual_primal] at hw
  have hstar₀ := (exists_outVecs_for_face hN rep).choose_spec.2.2.2 q₀ hq₀_cone hpos₀
  intro v hv
  have hS_vecs : S.vecs = vecImg F₀ g rep.vecs :=
    (congrArg VoronoiFace.vecs (faceOrbitElem_smul S)).symm
  rw [hS_vecs] at hv
  obtain ⟨v₀, hv₀, rfl⟩ := (mem_vecImg F₀ g _ v).mp hv
  change g.val *ᵥ v₀ ∈ faceSet F₀ q
  rw [hq_eq, faceSet_hermDualAct]
  exact ⟨v₀, hstar₀ v₀ hv₀, rfl⟩

/-- Openness and convexity of `voronoiConvCover F₀ hN S` (`\label{prop:br-vcc-cover}`). -/
theorem voronoiConvCover_isOpen_convex {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    IsOpen (voronoiConvCover F₀ hN S) ∧ Convex ℝ (voronoiConvCover F₀ hN S) := by
  refine ⟨?_, ?_⟩
  · have heq : voronoiConvCover F₀ hN S =
        archCone F₀ N ∩ ⋂ w ∈ voronoiOutVecs F₀ hN S, { q | 0 < inner ℝ q w } := by
      ext q; simp [voronoiConvCover]
    rw [heq]
    exact (archCone_open F₀ hN).inter ((voronoiOutVecs F₀ hN S).finite_toSet.isOpen_biInter
      fun w _ ↦ isOpen_lt continuous_const
        (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const))
  · intro q₁ h₁ q₂ h₂ a b ha hb hab
    refine ⟨(archCone_convex F₀ N).1 h₁.1 h₂.1 ha hb hab, fun w hw ↦ ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact h₂.2 w hw
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (h₁.2 w hw))
        (mul_nonneg hb (h₂.2 w hw).le)

/-- `CongProdGroup`-equivariance of `voronoiConvCover` (`\label{prop:br-vcc-cover}`). -/
@[simp]
theorem mem_voronoiConvCover_smul_iff {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (p : CongProdGroup F₀ N) (S : VoronoiFace F₀ N) (q : ↥(hermSubspace F₀ N)) :
    hermDualAct F₀ (congProdToGL F₀ N p).1 q ∈ voronoiConvCover F₀ hN (p • S) ↔
      q ∈ voronoiConvCover F₀ hN S := by
  let g := (congProdToGL F₀ N p).1
  constructor
  · intro h
    have hq_cone : q ∈ archCone F₀ N := by
      have := hermDualAct_mem_cone F₀ g⁻¹ h.1
      rwa [← hermDualAct_mul, inv_mul_cancel, hermDualAct_one] at this
    refine ⟨hq_cone, fun w hw ↦ ?_⟩
    have hw' : hermPrimalAct F₀ g⁻¹ w ∈ voronoiOutVecs F₀ hN (p • S) := by
      rw [mem_voronoiOutVecs_smul_iff hN p S]
      change hermPrimalAct F₀ g (hermPrimalAct F₀ g⁻¹ w) ∈ voronoiOutVecs F₀ hN S
      rwa [← hermPrimalAct_mul, inv_mul_cancel, hermPrimalAct_one]
    have hp := h.2 _ hw'
    rwa [inner_hermDual_primal] at hp
  · intro h
    refine ⟨hermDualAct_mem_cone F₀ g h.1, fun w hw ↦ ?_⟩
    have hw' : hermPrimalAct F₀ g w ∈ voronoiOutVecs F₀ hN S :=
      (mem_voronoiOutVecs_smul_iff hN p S w).mp hw
    have hw_eq : w = hermPrimalAct F₀ g⁻¹ (hermPrimalAct F₀ g w) := by
      rw [← hermPrimalAct_mul, mul_inv_cancel, hermPrimalAct_one]
    rw [hw_eq, inner_hermDual_primal]
    exact h.2 _ hw'

/-- Local finiteness of `voronoiConvCover` on `archCone F₀ N`: every `q₀ ∈ archCone F₀ N` has an
open neighborhood intersecting only finitely many `voronoiConvCover F₀ hN S`
(`\label{prop:br-vcc-locfin}`). -/
theorem voronoiConvCover_locallyFinite {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q₀ : ↥(hermSubspace F₀ N)) (hq₀ : q₀ ∈ archCone F₀ N) :
    ∃ (U : Set ↥(hermSubspace F₀ N)) (F : Finset (VoronoiFace F₀ N)),
      IsOpen U ∧ q₀ ∈ U ∧ U ⊆ archCone F₀ N ∧
      ∀ S : VoronoiFace F₀ N, (U ∩ voronoiConvCover F₀ hN S).Nonempty → S ∈ F := by
  classical
  let S₀ : VoronoiFace F₀ N := ⟨faceFinset F₀ hN hq₀, q₀, hq₀, Set.Finite.coe_toFinset _⟩
  let U : Set ↥(hermSubspace F₀ N) := { q | ∃ hq : q ∈ archCone F₀ N, ⟨q, hq⟩ ∈ voronoiStar F₀ S₀ }
  have hU_open : IsOpen U := by
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (voronoiStar_open F₀ hN S₀)
    have hEq : U = archCone F₀ N ∩ V := Set.ext fun q ↦ by
      refine ⟨fun ⟨hq, hst⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hqV⟩ ↦ ⟨hq, ?_⟩⟩
      · have : (⟨q, hq⟩ : ↥(archCone F₀ N)) ∈ Subtype.val ⁻¹' V := hV_eq.symm ▸ hst
        exact this
      · have : (⟨q, hq⟩ : ↥(archCone F₀ N)) ∈ Subtype.val ⁻¹' V := hqV
        exact hV_eq ▸ this
    rw [hEq]
    exact (archCone_open F₀ hN).inter hV_open
  have hU_mem : q₀ ∈ U := ⟨hq₀, fun v hv ↦ (mem_faceFinset F₀ hN hq₀ v).mp hv⟩
  have hU_sub : U ⊆ archCone F₀ N := fun _ h ↦ h.1
  let Fset : Set (VoronoiFace F₀ N) :=
    { S : VoronoiFace F₀ N | (U ∩ voronoiConvCover F₀ hN S).Nonempty }
  have hF_fin : Fset.Finite := by
    have hupper := finite_upper_voronoiFaces hN S₀
    let Vfin : Finset (Fin N → 𝓞 F₀) := hupper.toFinset.biUnion VoronoiFace.vecs
    have hsub : VoronoiFace.vecs '' Fset ⊆ (Vfin.powerset : Set (Finset (Fin N → 𝓞 F₀))) := by
      rintro _ ⟨S, ⟨q, ⟨hq, hqS₀⟩, hqS⟩, rfl⟩
      refine Finset.mem_powerset.mpr fun v hv ↦ Finset.mem_biUnion.mpr ?_
      let M : VoronoiFace F₀ N := ⟨faceFinset F₀ hN hq, q, hq, Set.Finite.coe_toFinset _⟩
      have hS₀M : S₀ ≤ M := (mem_star_sub F₀ hN S₀ ⟨q, hq⟩).mp hqS₀
      have hSM : S ≤ M := (mem_star_sub F₀ hN S ⟨q, hq⟩).mp (voronoiConvCover_subset_star hN S hqS)
      exact ⟨M, (Set.Finite.mem_toFinset _).mpr hS₀M, hSM hv⟩
    exact ((Vfin.powerset.finite_toSet).subset hsub).of_finite_image
      (fun _ _ _ _ h ↦ VoronoiFace.ext h)
  exact ⟨U, hF_fin.toFinset, hU_open, hU_mem, hU_sub, fun S hS ↦ (Set.Finite.mem_toFinset _).mpr hS⟩

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `voronoiOutVecs_nonempty`,
`voronoiConvCover_isOpen_convex`, and `mem_voronoiConvCover_of_faceEq`
(`\label{prop:br-vcc-ground}`). -/
theorem ground_voronoi_convex_cover :
    let hN : (1 : ℕ) ≤ 12 := by omega
    let q₀ : ↥(hermSubspace ℚ 12) := stdHerm ℚ 12
    let hq₀ : q₀ ∈ archCone ℚ 12 := std_mem_cone ℚ 12
    let S₀ : VoronoiFace ℚ 12 := ⟨faceFinset ℚ hN hq₀, q₀, hq₀, Set.Finite.coe_toFinset _⟩
    (voronoiOutVecs ℚ hN S₀).Nonempty ∧
      IsOpen (voronoiConvCover ℚ hN S₀) ∧
      Convex ℝ (voronoiConvCover ℚ hN S₀) ∧
      q₀ ∈ voronoiConvCover ℚ hN S₀ := by
  intro hN q₀ hq₀ S₀
  exact ⟨voronoiOutVecs_nonempty hN S₀, (voronoiConvCover_isOpen_convex hN S₀).1,
    (voronoiConvCover_isOpen_convex hN S₀).2, mem_voronoiConvCover_of_faceEq hN S₀ hq₀ rfl⟩

end PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover

end
