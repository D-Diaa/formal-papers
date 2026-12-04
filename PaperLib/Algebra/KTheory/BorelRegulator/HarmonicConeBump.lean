/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gap-Clustering Lower Bound and Quartic Harmonic-Mean $C^2$ Cone Bumps

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`VoronoiConvexCover`:

1. **Combinatorial Gap-Clustering Lower Bound (`gap_cluster_lower_bound`)**:
   on any finite downward-closed family `𝒮 : Finset (VoronoiFace F₀ N)`, every `Q ∈ archCone F₀ N`
   with face in `𝒮` and eigenvalue floor `m > 0` lies uniformly deep inside `voronoiConvCover T`
   for some `T ∈ 𝒮` (`c_* * m ≤ ⟪Q, w⟫` for all `w ∈ voronoiOutVecs F₀ hN T`).
2. **Quartic Harmonic-Mean $C^2$ Bump (`harmBump`)**:
   global `ContDiff ℝ 2` regularity of `H_W(q)^4` (`H_W(q) = (∑ w ∈ W, ⟪q, w⟫⁻¹)⁻¹` on the open
   cone `openCone W`, `0` outside), with explicit first and second Fréchet derivatives and sharp
   homogeneous derivative bounds.
-/

public noncomputable section

open Filter Function Matrix Metric Module NumberField Set Submodule Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open scoped BigOperators ComplexOrder ContDiff Matrix MatrixGroups NumberField Pointwise
open scoped RealInnerProductSpace
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump

/-! ### 1. Combinatorial Gap-Clustering Lower Bound -/

private theorem exists_sorted_equiv {α : Type*} (B : Finset α) (c : α → ℝ) :
    ∃ e : Fin B.card ≃ ↥B, ∀ i j : Fin B.card, i ≤ j → c (e j).1 ≤ c (e i).1 := by
  classical
  induction hcard : B.card generalizing B with
  | zero =>
      have hB : B = ∅ := Finset.card_eq_zero.mp hcard
      subst hB
      exact ⟨⟨fun i ↦ Fin.elim0 i, fun b ↦ False.elim (Finset.notMem_empty b.1 b.2),
        fun i ↦ Fin.elim0 i, fun b ↦ False.elim (Finset.notMem_empty b.1 b.2)⟩,
        fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmB, hm_max⟩ := Finset.exists_max_image B c hne
      have hcard' : (B.erase m).card = k := by rw [Finset.card_erase_of_mem hmB]; omega
      obtain ⟨e', he'⟩ := ih (B.erase m) hcard'
      let toF : Fin (k + 1) → ↥B :=
        Fin.cases ⟨m, hmB⟩ (fun i ↦ ⟨(e' i).1, Finset.mem_of_mem_erase (e' i).2⟩)
      let invF : ↥B → Fin (k + 1) := fun b ↦
        if h : b.1 = m then 0
        else (e'.symm ⟨b.1, Finset.mem_erase.mpr ⟨h, b.2⟩⟩).succ
      refine ⟨⟨toF, invF, fun i ↦ ?_, fun b ↦ ?_⟩, fun i j hij ↦ ?_⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp [toF, invF]
        · have hne' : (e' i').1 ≠ m := (Finset.mem_erase.mp (e' i').2).1
          simp [toF, invF, hne']
      · by_cases hbm : b.1 = m
        · apply Subtype.ext; simp [toF, invF, hbm]
        · apply Subtype.ext; simp [toF, invF, hbm]
      · refine Fin.cases (fun _ ↦ ?_) (fun i' ↦ Fin.cases (fun h0 ↦ absurd h0 (by simp))
          (fun j' hle ↦ ?_) j) i hij
        · refine Fin.cases le_rfl (fun j' ↦ ?_) j
          exact hm_max _ (Finset.mem_of_mem_erase (e' j').2)
        · exact he' i' j' (Fin.succ_le_succ_iff.mp hle)

private theorem rankOne_quad_le_trace {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (v : Fin N → 𝓞 F₀) (σ : F₀ →+* ℂ) (u : Fin N → ℂ) (hu : ∑ i : Fin N, ‖u i‖ ^ 2 = 1) :
    (star u ⬝ᵥ (fromHerm (rankOneHerm F₀ v) σ *ᵥ u)).re ≤
      inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N) := by
  let w : Fin N → ℂ := fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))
  have hquad : (star u ⬝ᵥ (fromHerm (rankOneHerm F₀ v) σ *ᵥ u)).re =
      ‖∑ i : Fin N, star (u i) * w i‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (fromHerm (rankOneHerm F₀ v) σ *ᵥ u) =
        (∑ i : Fin N, star (u i) * w i) * star (∑ i : Fin N, star (u i) * w i) := by
      simp only [dotProduct, mulVec, rankOne_eval, Pi.star_apply, Finset.mul_sum, star_sum,
        star_mul', star_star, Finset.sum_mul, w]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcs : ‖∑ i : Fin N, star (u i) * w i‖ ^ 2 ≤
      (∑ i : Fin N, ‖u i‖ ^ 2) * (∑ i : Fin N, ‖w i‖ ^ 2) := by
    have hle := (norm_sum_le Finset.univ fun i ↦ star (u i) * w i).trans
      (Finset.sum_le_sum fun i _ ↦ le_of_eq (by rw [norm_mul, norm_star]))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖w i‖))
  rw [hu, one_mul] at hcs
  have htr : ∑ i : Fin N, ‖w i‖ ^ 2 ≤ inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N) := by
    rw [inner_rankOne, stdHerm_eval]
    change _ ≤ ∑ τ : F₀ →+* ℂ,
      (star (fun i ↦ τ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
        ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ fun i ↦ τ (algebraMap (𝓞 F₀) F₀ (v i)))).re
    have hτ : ∀ τ : F₀ →+* ℂ,
        (star (fun i ↦ τ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
          ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ fun i ↦ τ (algebraMap (𝓞 F₀) F₀ (v i)))).re =
        ∑ i : Fin N, ‖τ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2 := fun τ ↦ by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hτ]
    exact Finset.single_le_sum (f := fun τ : F₀ →+* ℂ ↦
      ∑ i : Fin N, ‖τ (algebraMap (𝓞 F₀) F₀ (v i))‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σ)
  rw [hquad]; exact hcs.trans htr

/-- **Combinatorial Gap-Clustering Lower Bound**: on any finite downward-closed family
`𝒮 : Finset (VoronoiFace F₀ N)`, there exists `c_* > 0` such that every `Q ∈ archCone F₀ N`
whose face belongs to `𝒮` and whose eigenvalues satisfy `m ≤ u^* Q_σ u` lies uniformly deep inside
`voronoiConvCover F₀ hN T` for some `T ∈ 𝒮` with `c_* * m ≤ ⟪Q, w⟫` for all
`w ∈ voronoiOutVecs F₀ hN T` (`\label{thm:br-hcb-gap}`). -/
theorem gap_cluster_lower_bound {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (𝒮 : Finset (VoronoiFace F₀ N))
    (hdown : ∀ S ∈ 𝒮, ∀ T : VoronoiFace F₀ N, T ≤ S → T ∈ 𝒮) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (Q : ↥(hermSubspace F₀ N)) (hQ : Q ∈ archCone F₀ N),
        (⟨faceFinset F₀ hN hQ, Q, hQ, Set.Finite.coe_toFinset _⟩ : VoronoiFace F₀ N) ∈ 𝒮 →
        ∀ m : ℝ, 0 < m →
          (∀ (σ : F₀ →+* ℂ) (u : Fin N → ℂ), (∑ i : Fin N, ‖u i‖ ^ 2 = 1) →
            m ≤ (star u ⬝ᵥ (fromHerm Q σ *ᵥ u)).re) →
          ∃ T ∈ 𝒮, Q ∈ voronoiConvCover F₀ hN T ∧
            ∀ w ∈ voronoiOutVecs F₀ hN T, c_star * m ≤ inner ℝ Q w := by
  classical
  let D : ℕ := Module.finrank ℚ F₀ * N ^ 2
  have hD_pos : 0 < (D : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Module.finrank_pos (pow_pos (by omega) 2))
  let allV : Finset (Fin N → 𝓞 F₀) := 𝒮.biUnion VoronoiFace.vecs
  let allW : Finset ↥(hermSubspace F₀ N) := 𝒮.biUnion (voronoiOutVecs F₀ hN)
  let Rmax : ℝ := 1 + ∑ v ∈ allV, |inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N)|
  have hRmax_pos : 0 < Rmax := by
    have : 0 ≤ ∑ v ∈ allV, |inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let Kmax : ℝ := 1 + ∑ v ∈ allV, ∑ w ∈ allW, |inner ℝ (rankOneHerm F₀ v) w|
  have hKmax_pos : 0 < Kmax := by
    have : 0 ≤ ∑ v ∈ allV, ∑ w ∈ allW, |inner ℝ (rankOneHerm F₀ v) w| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let PosVals : Finset ℝ :=
    ((allV ×ˢ allW).image fun p ↦ inner ℝ (rankOneHerm F₀ p.1) p.2).filter fun x ↦ 0 < x
  let δmin : ℝ := if h : PosVals.Nonempty then PosVals.inf' h id else 1
  have hδmin_pos : 0 < δmin := by
    dsimp only [δmin]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    · exact zero_lt_one
  have hδmin_le : ∀ v ∈ allV, ∀ w ∈ allW, 0 < inner ℝ (rankOneHerm F₀ v) w →
      δmin ≤ inner ℝ (rankOneHerm F₀ v) w := fun v hv w hw hpos ↦ by
    have hmem : inner ℝ (rankOneHerm F₀ v) w ∈ PosVals :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩,
        hpos⟩
    have hne : PosVals.Nonempty := ⟨_, hmem⟩
    dsimp only [δmin]; rw [dite_eq_left hne]
    exact Finset.inf'_le id hmem
  let R : ℝ := max 1 (2 * (D : ℝ) * Kmax / δmin + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_big : 2 * (D : ℝ) * Kmax / δmin < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let cStar : ℝ := (δmin / 2) * (R ^ D)⁻¹ * ((D : ℝ) * Rmax)⁻¹
  refine ⟨cStar, by positivity, fun Q hQ hSQ m hm hQeig ↦ ?_⟩
  let SQ : VoronoiFace F₀ N := ⟨faceFinset F₀ hN hQ, Q, hQ, Set.Finite.coe_toFinset _⟩
  obtain ⟨B, hB_sub, hB_li, c, hc_pos, hQ_sum⟩ := cone_linIndep _ (cone_of_face F₀ hN hQ)
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  have hB_card_le : B.card ≤ D := by
    have h1 := hB_li.fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    exact h1.trans (finrank_herm_le F₀ N)
  have hB_ne : B.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hQ_sum
    have h0 := (inner_cone_pos F₀ hQ (std_mem_cone F₀ N)).2 hN
    rw [hQ_sum, inner_zero_left] at h0
    exact lt_irrefl 0 h0
  obtain ⟨e, he_anti⟩ := exists_sorted_equiv B c
  have hB_vec : ∀ b : ↥B, ∃ v ∈ SQ.vecs, rankOneHerm F₀ v = b.1 := fun b ↦
    Finset.mem_image.mp (hB_sub b.2)
  choose vOf hvOf_mem hvOf_eq using hB_vec
  have hrk_psd : ∀ (b : ↥B) (σ : F₀ →+* ℂ) (x : Fin N → ℂ),
      0 ≤ (star x ⬝ᵥ (fromHerm b.1 σ *ᵥ x)).re := fun b σ x ↦ by
    rw [← hvOf_eq b]
    let w : Fin N → ℂ := fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (vOf b i))
    have h1 : star x ⬝ᵥ (fromHerm (rankOneHerm F₀ (vOf b)) σ *ᵥ x) =
        (∑ i, star (x i) * w i) * star (∑ i, star (x i) * w i) := by
      simp only [dotProduct, mulVec, rankOne_eval, Pi.star_apply, Finset.mul_sum, star_sum,
        star_mul', star_star, Finset.sum_mul, w]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hsum_cone_iff : ∀ (s : Finset (Fin B.card)) (a : Fin B.card → ℝ),
      (∀ j ∈ s, 0 < a j) →
      ((∑ j ∈ s, a j • (e j).1) ∈ archCone F₀ N ↔ (∑ j ∈ s, (e j).1) ∈ archCone F₀ N) := by
    intro s a ha
    have hpos_iff : ∀ (a' : Fin B.card → ℝ), (∀ j ∈ s, 0 < a' j) →
        ((∑ j ∈ s, a' j • (e j).1) ∈ archCone F₀ N ↔
          ∀ (σ : F₀ →+* ℂ) (x : Fin N → ℂ), x ≠ 0 →
            ∃ j ∈ s, 0 < (star x ⬝ᵥ (fromHerm (e j).1 σ *ᵥ x)).re) := fun a' ha' ↦ by
      have hquad : ∀ (σ : F₀ →+* ℂ) (x : Fin N → ℂ),
          (star x ⬝ᵥ (fromHerm (∑ j ∈ s, a' j • (e j).1) σ *ᵥ x)).re =
            ∑ j ∈ s, a' j * (star x ⬝ᵥ (fromHerm (e j).1 σ *ᵥ x)).re := fun σ x ↦ by
        rw [fromHerm_sum, Finset.sum_apply, sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsc : a' j • fromHerm (e j).1 σ = (a' j : ℂ) • fromHerm (e j).1 σ :=
          Matrix.ext fun _ _ ↦ Complex.real_smul
        change (star x ⬝ᵥ ((a' j • fromHerm (e j).1 σ) *ᵥ x)).re = _
        rw [hsc, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      constructor
      · intro hc σ x hx
        have hp := (Complex.lt_def.mp ((hc.1 σ).dotProduct_mulVec_pos hx)).1
        rw [Complex.zero_re, hquad] at hp
        by_contra hall; push Not at hall
        have hle0 : ∑ j ∈ s, a' j * (star x ⬝ᵥ (fromHerm (e j).1 σ *ᵥ x)).re ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos (ha' j hj).le (hall j hj)
        linarith
      · intro hex
        refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ((∑ j ∈ s, a' j • (e j).1).2.1 σ)
            fun x hx ↦ ?_, (∑ j ∈ s, a' j • (e j).1).2.2⟩
        obtain ⟨j₀, hj₀, hpos⟩ := hex σ x hx
        have hre : 0 < (star x ⬝ᵥ (fromHerm (∑ j ∈ s, a' j • (e j).1) σ *ᵥ x)).re := by
          rw [hquad]
          exact lt_of_lt_of_le (mul_pos (ha' j₀ hj₀) hpos)
            (Finset.single_le_sum (fun j hj ↦ mul_nonneg (ha' j hj).le (hrk_psd (e j) σ x)) hj₀)
        exact Complex.lt_def.mpr ⟨hre,
          (((∑ j ∈ s, a' j • (e j).1).2.1 σ).im_star_dotProduct_mulVec_self x).symm⟩
    have h1 := hpos_iff a ha
    have h2 := hpos_iff (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    simpa only [one_smul] using h1.trans h2.symm
  have hQ_eq_e : Q = ∑ j : Fin B.card, c (e j).1 • (e j).1 := by
    rw [hQ_sum, ← Finset.sum_coe_sort B (fun b ↦ c b • b), ← Fintype.sum_equiv e]
    intro _; rfl
  let coneIdx : Finset (Fin B.card) :=
    Finset.univ.filter fun k ↦ (∑ j ∈ Finset.univ.filter (· ≤ k), (e j).1) ∈ archCone F₀ N
  have hcone_last :
      (⟨B.card - 1, Nat.sub_lt (Finset.card_pos.mpr hB_ne) zero_lt_one⟩ : Fin B.card) ∈
      coneIdx := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfilt : Finset.univ.filter (fun j : Fin B.card ↦
        j ≤ ⟨B.card - 1, Nat.sub_lt (Finset.card_pos.mpr hB_ne) zero_lt_one⟩) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)
    rw [hfilt, ← hsum_cone_iff Finset.univ (fun j ↦ c (e j).1) (fun j _ ↦ hc_pos (e j).1 (e j).2),
      ← hQ_eq_e]
    exact hQ
  let k₀ : Fin B.card := coneIdx.min' ⟨_, hcone_last⟩
  have hk₀_cone : (∑ j ∈ Finset.univ.filter (· ≤ k₀), (e j).1) ∈ archCone F₀ N :=
    (Finset.mem_filter.mp (Finset.min'_mem coneIdx ⟨_, hcone_last⟩)).2
  have hck₀_ge : m ≤ ((D : ℝ) * Rmax) * c (e k₀).1 := by
    obtain ⟨σ₀, u₀, hu₀_norm, hu₀_zero⟩ : ∃ (σ₀ : F₀ →+* ℂ) (u₀ : Fin N → ℂ),
        (∑ i : Fin N, ‖u₀ i‖ ^ 2 = 1) ∧
        ∀ j : Fin B.card, j < k₀ → (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re = 0 := by
      by_cases hk0 : k₀.1 = 0
      · obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F₀ →+* ℂ))
        let u₀ : Fin N → ℂ := fun i ↦ if i = ⟨0, hN⟩ then 1 else 0
        refine ⟨σ₀, u₀, ?_, fun j hj ↦ absurd (Fin.lt_def.mp hj) (by omega)⟩
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp [u₀]
        · intro i _ hne; simp [u₀, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · let kprev : Fin B.card := ⟨k₀.1 - 1, by omega⟩
        have hnot_cone : (∑ j ∈ Finset.univ.filter (· ≤ kprev), (e j).1) ∉ archCone F₀ N := by
          intro hc
          have hmem : kprev ∈ coneIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          have hle := Finset.min'_le coneIdx kprev hmem
          have : k₀.1 ≤ kprev.1 := Fin.le_def.mp hle
          dsimp only [kprev] at this; omega
        have hnot_all : ¬ ∀ (σ : F₀ →+* ℂ) (x : Fin N → ℂ), x ≠ 0 →
            ∃ j ∈ Finset.univ.filter (· ≤ kprev),
              0 < (star x ⬝ᵥ (fromHerm (e j).1 σ *ᵥ x)).re := by
          intro hall
          apply hnot_cone
          refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
              ((∑ j ∈ Finset.univ.filter (· ≤ kprev), (e j).1).2.1 σ) fun x hx ↦ ?_,
            (∑ j ∈ Finset.univ.filter (· ≤ kprev), (e j).1).2.2⟩
          obtain ⟨j₀, hj₀, hpos⟩ := hall σ x hx
          have hquad : (star x ⬝ᵥ (fromHerm (∑ j ∈ Finset.univ.filter (· ≤ kprev), (e j).1) σ *ᵥ
                x)).re =
              ∑ j ∈ Finset.univ.filter (· ≤ kprev), (star x ⬝ᵥ (fromHerm (e j).1 σ *ᵥ x)).re := by
            have h1 := fromHerm_sum (Finset.univ.filter (· ≤ kprev)) (fun _ ↦ (1 : ℝ))
              (fun j ↦ (e j).1)
            simp only [one_smul] at h1
            rw [h1, Finset.sum_apply, sum_mulVec, dotProduct_sum, Complex.re_sum]
          exact Complex.lt_def.mpr ⟨hquad ▸ lt_of_lt_of_le hpos
              (Finset.single_le_sum (fun j _ ↦ hrk_psd (e j) σ x) hj₀),
            (((∑ j ∈ Finset.univ.filter (· ≤ kprev), (e j).1).2.1 σ).im_star_dotProduct_mulVec_self
              x).symm⟩
        push Not at hnot_all
        obtain ⟨σ₀, x₀, hx₀, hall0⟩ := hnot_all
        have hsn_pos : 0 < ∑ i : Fin N, ‖x₀ i‖ ^ 2 := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₀
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
            (Finset.single_le_sum (f := fun i : Fin N ↦ ‖x₀ i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
        let r := Real.sqrt (∑ i : Fin N, ‖x₀ i‖ ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hsn_pos
        let u₀ : Fin N → ℂ := fun i ↦ ((r⁻¹ : ℝ) : ℂ) * x₀ i
        have hu₀_norm : ∑ i : Fin N, ‖u₀ i‖ ^ 2 = 1 := by
          have h1 : ∀ i, ‖u₀ i‖ ^ 2 = (r ^ 2)⁻¹ * ‖x₀ i‖ ^ 2 := fun i ↦ by
            dsimp only [u₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr_pos), mul_pow, inv_pow]
          simp_rw [h1, ← Finset.mul_sum]
          rw [Real.sq_sqrt hsn_pos.le]
          exact inv_mul_cancel₀ hsn_pos.ne'
        refine ⟨σ₀, u₀, hu₀_norm, fun j hj ↦ ?_⟩
        have hjle : j ≤ kprev := Fin.le_def.mpr (by
          have := Fin.lt_def.mp hj; dsimp only [kprev]; omega)
        have hle0 := hall0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩)
        have h0x : (star x₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ x₀)).re = 0 :=
          le_antisymm hle0 (hrk_psd (e j) σ₀ x₀)
        have hsc : (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re =
            (r⁻¹) ^ 2 * (star x₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ x₀)).re := by
          have hu_eq : u₀ = ((r⁻¹ : ℝ) : ℂ) • x₀ := rfl
          rw [hu_eq, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
            Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
            Complex.re_ofReal_mul]
        rw [hsc, h0x, mul_zero]
    have hQ_u := hQeig σ₀ u₀ hu₀_norm
    have hquadQ : (star u₀ ⬝ᵥ (fromHerm Q σ₀ *ᵥ u₀)).re =
        ∑ j : Fin B.card, c (e j).1 * (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re := by
      rw [hQ_eq_e, fromHerm_sum, Finset.sum_apply, sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsc : c (e j).1 • fromHerm (e j).1 σ₀ = (c (e j).1 : ℂ) • fromHerm (e j).1 σ₀ :=
        Matrix.ext fun _ _ ↦ Complex.real_smul
      change (star u₀ ⬝ᵥ ((c (e j).1 • fromHerm (e j).1 σ₀) *ᵥ u₀)).re = _
      rw [hsc, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hquadQ] at hQ_u
    have hterm_le : ∀ j : Fin B.card,
        c (e j).1 * (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re ≤ Rmax * c (e k₀).1 := fun j ↦ by
      by_cases hj : j < k₀
      · rw [hu₀_zero j hj, mul_zero]
        exact mul_nonneg hRmax_pos.le (hc_pos _ (e k₀).2).le
      · have hge : k₀ ≤ j := le_of_not_gt hj
        have hcj : c (e j).1 ≤ c (e k₀).1 := he_anti k₀ j hge
        have htr_le : (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re ≤ Rmax := by
          rw [← hvOf_eq (e j)]
          have h1 := rankOne_quad_le_trace (vOf (e j)) σ₀ u₀ hu₀_norm
          have hv_all : vOf (e j) ∈ allV := Finset.mem_biUnion.mpr ⟨SQ, hSQ, hvOf_mem (e j)⟩
          have h2 : |inner ℝ (rankOneHerm F₀ (vOf (e j))) (stdHerm F₀ N)| ≤
              ∑ v ∈ allV, |inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N)| :=
            Finset.single_le_sum (f := fun v ↦ |inner ℝ (rankOneHerm F₀ v) (stdHerm F₀ N)|)
              (fun _ _ ↦ abs_nonneg _) hv_all
          dsimp only [Rmax]
          linarith [le_abs_self (inner ℝ (rankOneHerm F₀ (vOf (e j))) (stdHerm F₀ N))]
        have hnn := hrk_psd (e j) σ₀ u₀
        calc c (e j).1 * (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re
            ≤ c (e k₀).1 * Rmax := mul_le_mul hcj htr_le hnn (hc_pos _ (e k₀).2).le
          _ = Rmax * c (e k₀).1 := mul_comm _ _
    have hsum_le : ∑ j : Fin B.card, c (e j).1 * (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re ≤
        ((D : ℝ) * Rmax) * c (e k₀).1 := by
      calc ∑ j : Fin B.card, c (e j).1 * (star u₀ ⬝ᵥ (fromHerm (e j).1 σ₀ *ᵥ u₀)).re
          ≤ ∑ _j : Fin B.card, Rmax * c (e k₀).1 := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (B.card : ℝ) * (Rmax * c (e k₀).1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (Rmax * c (e k₀).1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card_le)
              (mul_nonneg hRmax_pos.le (hc_pos _ (e k₀).2).le)
        _ = ((D : ℝ) * Rmax) * c (e k₀).1 := by ring
    exact hQ_u.trans hsum_le
  let gapSet : Finset (Fin B.card) := Finset.univ.filter fun k ↦
    k₀ ≤ k ∧ ∀ hk1 : k.1 + 1 < B.card, c (e ⟨k.1 + 1, hk1⟩).1 < R⁻¹ * c (e k).1
  have hlast_gap : (⟨B.card - 1, Nat.sub_lt (Finset.card_pos.mpr hB_ne) zero_lt_one⟩ : Fin B.card) ∈
      gapSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mpr (Nat.le_sub_one_of_lt k₀.2), fun hk1 ↦ by dsimp only at hk1; omega⟩
  let k : Fin B.card := gapSet.min' ⟨_, hlast_gap⟩
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem gapSet ⟨_, hlast_gap⟩)
  have hk₀_le_k : k₀ ≤ k := hk_mem.2.1
  have hgap_at_k : ∀ hk1 : k.1 + 1 < B.card, c (e ⟨k.1 + 1, hk1⟩).1 < R⁻¹ * c (e k).1 := hk_mem.2.2
  have hck_ge : (R ^ D)⁻¹ * c (e k₀).1 ≤ c (e k).1 := by
    have hstep : ∀ s : ℕ, ∀ hs : k₀.1 + s ≤ k.1,
        (R ^ s)⁻¹ * c (e k₀).1 ≤ c (e ⟨k₀.1 + s, by omega⟩).1 := fun s ↦ by
      induction s with
      | zero => intro _; simp
      | succ s ih =>
          intro hs
          let idx : Fin B.card := ⟨k₀.1 + s, by omega⟩
          have hidx_lt : idx < k := Fin.lt_def.mpr (by dsimp only [idx]; omega)
          have hnot : idx ∉ gapSet := fun hm ↦ not_lt_of_ge (Finset.min'_le gapSet idx hm) hidx_lt
          have hstep1 : R⁻¹ * c (e idx).1 ≤ c (e ⟨k₀.1 + (s + 1), by omega⟩).1 := by
            by_contra hlt; push Not at hlt
            refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.le_def.mpr (by dsimp only [idx]; omega), fun _ ↦ hlt⟩)
          calc (R ^ (s + 1))⁻¹ * c (e k₀).1
              = R⁻¹ * ((R ^ s)⁻¹ * c (e k₀).1) := by rw [pow_succ, mul_inv]; ring
            _ ≤ R⁻¹ * c (e idx).1 :=
                mul_le_mul_of_nonneg_left (ih (by omega)) (inv_nonneg.mpr hR_pos.le)
            _ ≤ c (e ⟨k₀.1 + (s + 1), by omega⟩).1 := hstep1
    have hk_eq : (⟨k₀.1 + (k.1 - k₀.1), by omega⟩ : Fin B.card) = k :=
      Fin.ext (by dsimp only; have := Fin.le_def.mp hk₀_le_k; omega)
    have h1 := hstep (k.1 - k₀.1) (by have := Fin.le_def.mp hk₀_le_k; omega)
    rw [hk_eq] at h1
    have hpow : (R ^ D)⁻¹ ≤ (R ^ (k.1 - k₀.1))⁻¹ :=
      inv_anti₀ (pow_pos hR_pos _) (pow_le_pow_right₀ hR_ge1 (by omega))
    exact (mul_le_mul_of_nonneg_right hpow (hc_pos _ (e k₀).2).le).trans h1
  let bigSet : Finset (Fin B.card) := Finset.univ.filter (· ≤ k)
  let tailSet : Finset (Fin B.card) := Finset.univ.filter (k < ·)
  let Qbig : ↥(hermSubspace F₀ N) := ∑ j ∈ bigSet, c (e j).1 • (e j).1
  let Qtail : ↥(hermSubspace F₀ N) := ∑ j ∈ tailSet, c (e j).1 • (e j).1
  have hQ_split : Q = Qbig + Qtail := by
    rw [hQ_eq_e]; dsimp only [Qbig, Qtail, bigSet, tailSet]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ not_lt_of_ge h1 h2)]
    refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    simp [le_or_gt]
  have hQbig_cone : Qbig ∈ archCone F₀ N := by
    rw [hsum_cone_iff bigSet (fun j ↦ c (e j).1) (fun j _ ↦ hc_pos _ (e j).2)]
    have hsub0 : Finset.univ.filter (· ≤ k₀) ⊆ bigSet := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hk₀_le_k⟩
    have hrem : ∑ j ∈ bigSet, (e j).1 =
        (∑ j ∈ Finset.univ.filter (· ≤ k₀), (e j).1) +
        ∑ j ∈ bigSet \ Finset.univ.filter (· ≤ k₀), (e j).1 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub0]
    rw [hrem]
    refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
        (((∑ j ∈ Finset.univ.filter (· ≤ k₀), (e j).1) +
          ∑ j ∈ bigSet \ Finset.univ.filter (· ≤ k₀), (e j).1).2.1 σ) fun x hx ↦ ?_,
      ((∑ j ∈ Finset.univ.filter (· ≤ k₀), (e j).1) +
        ∑ j ∈ bigSet \ Finset.univ.filter (· ≤ k₀), (e j).1).2.2⟩
    have hre1 := (Complex.lt_def.mp ((hk₀_cone.1 σ).dotProduct_mulVec_pos hx)).1
    have hre2 : 0 ≤ (star x ⬝ᵥ (fromHerm (∑ j ∈ bigSet \ Finset.univ.filter (· ≤ k₀),
        (e j).1) σ *ᵥ x)).re := by
      have h1 := fromHerm_sum (bigSet \ Finset.univ.filter (· ≤ k₀)) (fun _ ↦ (1 : ℝ))
        (fun j ↦ (e j).1)
      simp only [one_smul] at h1
      rw [h1, Finset.sum_apply, sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun j _ ↦ hrk_psd (e j) σ x
    refine Complex.lt_def.mpr ⟨?_,
      (((∑ j ∈ Finset.univ.filter (· ≤ k₀), (e j).1) +
        ∑ j ∈ bigSet \ Finset.univ.filter (· ≤ k₀), (e j).1).2.1 σ).im_star_dotProduct_mulVec_self
        x |>.symm⟩
    rw [fromHerm_add, Pi.add_apply, add_mulVec, dotProduct_add, Complex.add_re]
    linarith [Complex.zero_re]
  let T : VoronoiFace F₀ N :=
    ⟨faceFinset F₀ hN hQbig_cone, Qbig, hQbig_cone, Set.Finite.coe_toFinset _⟩
  have hT_le_SQ : T ≤ SQ := by
    change faceFinset F₀ hN hQbig_cone ⊆ faceFinset F₀ hN hQ
    rw [face_sub_iff F₀ hN hQbig_cone hQ]
    refine finCone_mono hB_sub ?_
    let c' : ↥(hermSubspace F₀ N) → ℝ :=
      fun b ↦ if hb : b ∈ B then if e.symm ⟨b, hb⟩ ∈ bigSet then c b else 0 else 0
    refine ⟨c', fun b hb ↦ by
      dsimp only [c']; rw [dite_eq_left hb]; split_ifs
      · exact (hc_pos b hb).le
      · exact le_rfl, ?_⟩
    rw [← Finset.sum_coe_sort B (fun b ↦ c' b • b)]
    rw [← Fintype.sum_equiv e (fun j ↦ if j ∈ bigSet then c (e j).1 • (e j).1 else 0)
      (fun b : ↥B ↦ c' b.1 • b.1) (fun j ↦ by
        dsimp only [c']
        rw [dite_eq_left (e j).2, Equiv.symm_apply_apply]
        split_ifs <;> simp)]
    dsimp only [Qbig]
    rw [← Finset.sum_filter (p := fun j : Fin B.card ↦ j ∈ bigSet)
      (f := fun j ↦ c (e j).1 • (e j).1)]
    refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  have hT_mem : T ∈ 𝒮 := hdown SQ hSQ T hT_le_SQ
  have hv_in_T : ∀ j ∈ bigSet, vOf (e j) ∈ T.vecs := fun j hj ↦ by
    obtain ⟨⟨yQ, hyQ_arg⟩, _, _⟩ := argmin_nonempty_bdry F₀ hN hQ
    have hv_eq1 : ∀ i : Fin B.card, inner ℝ (e i).1 yQ = 1 := fun i ↦ by
      rw [← hvOf_eq (e i)]
      exact ((mem_faceSet F₀ Q (vOf (e i))).mp ((mem_faceFinset F₀ hN hQ _).mp (hvOf_mem (e i)))).2
        yQ hyQ_arg
    have hQbig_yQ : inner ℝ Qbig yQ = ∑ i ∈ bigSet, c (e i).1 := by
      dsimp only [Qbig]; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hv_eq1 i, mul_one]
    have hv_ne : ∀ i : Fin B.card, vOf (e i) ≠ 0 := fun i ↦
      ((mem_faceSet F₀ Q _).mp ((mem_faceFinset F₀ hN hQ _).mp (hvOf_mem (e i)))).1
    refine (mem_faceFinset F₀ hN hQbig_cone _).mpr
      ((mem_faceSet F₀ Qbig _).mpr ⟨hv_ne j, fun z hz ↦ ?_⟩)
    have hz_ge1 : ∀ i ∈ bigSet, 1 ≤ inner ℝ (e i).1 z := fun i _ ↦ by
      rw [← hvOf_eq (e i), inner_rankOne]
      exact hz.1.2.trans (archMin_le_archTraceEval F₀ hz.1.1 (hv_ne i))
    have hQbig_z_le : inner ℝ Qbig z ≤ ∑ i ∈ bigSet, c (e i).1 := by
      rw [← hQbig_yQ]; exact hz.2 yQ hyQ_arg.1
    by_contra hne1
    have hgt1 : 1 < inner ℝ (e j).1 z :=
      lt_of_le_of_ne (hz_ge1 j hj) (by rw [← hvOf_eq (e j)]; exact Ne.symm hne1)
    have hsum_gt : ∑ i ∈ bigSet, c (e i).1 < inner ℝ Qbig z := by
      dsimp only [Qbig]; rw [sum_inner]
      refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, hj, ?_⟩
      · rw [real_inner_smul_left]
        exact le_mul_of_one_le_right (hc_pos _ (e i).2).le (hz_ge1 i hi)
      · rw [real_inner_smul_left]
        exact lt_mul_of_one_lt_right (hc_pos _ (e j).2) hgt1
    linarith
  have hQ_w_ge : ∀ w ∈ voronoiOutVecs F₀ hN T, cStar * m ≤ inner ℝ Q w := fun w hw ↦ by
    have hw_all : w ∈ allW := Finset.mem_biUnion.mpr ⟨T, hT_mem, hw⟩
    have hQbig_pos : 0 < inner ℝ Qbig w :=
      (mem_voronoiConvCover_of_faceEq hN T hQbig_cone rfl).2 w hw
    have hbig_nn : ∀ j ∈ bigSet, 0 ≤ inner ℝ (e j).1 w := fun j hj ↦ by
      rw [← hvOf_eq (e j)]
      exact inner_rankOne_voronoiOutVecs_nonneg hN T (hv_in_T j hj) hw
    have hex_pos : ∃ j₀ ∈ bigSet, 0 < inner ℝ (e j₀).1 w := by
      by_contra hall; push Not at hall
      have hle0 : inner ℝ Qbig w ≤ 0 := by
        dsimp only [Qbig]; rw [sum_inner]
        exact Finset.sum_nonpos fun j hj ↦ by
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (hc_pos _ (e j).2).le (hall j hj)
      linarith
    obtain ⟨j₀, hj₀, hj₀_pos⟩ := hex_pos
    have hj₀_δ : δmin ≤ inner ℝ (e j₀).1 w := by
      rw [← hvOf_eq (e j₀)] at hj₀_pos ⊢
      exact hδmin_le (vOf (e j₀)) (Finset.mem_biUnion.mpr ⟨SQ, hSQ, hvOf_mem (e j₀)⟩) w hw_all
        hj₀_pos
    have hck_le_cj₀ : c (e k).1 ≤ c (e j₀).1 := he_anti j₀ k (Finset.mem_filter.mp hj₀).2
    have hQbig_ge : δmin * c (e k).1 ≤ inner ℝ Qbig w := by
      dsimp only [Qbig]; rw [sum_inner]
      have h1 : δmin * c (e k).1 ≤ c (e j₀).1 * inner ℝ (e j₀).1 w := by
        calc δmin * c (e k).1 = c (e k).1 * δmin := mul_comm _ _
          _ ≤ c (e j₀).1 * inner ℝ (e j₀).1 w :=
              mul_le_mul hck_le_cj₀ hj₀_δ hδmin_pos.le (hc_pos _ (e j₀).2).le
      exact h1.trans (by
        rw [← real_inner_smul_left]
        exact Finset.single_le_sum (f := fun j ↦ inner ℝ (c (e j).1 • (e j).1) w)
          (fun j hj ↦ by
            rw [real_inner_smul_left]
            exact mul_nonneg (hc_pos _ (e j).2).le (hbig_nn j hj)) hj₀)
    have hQtail_abs : |inner ℝ Qtail w| ≤ (δmin / 2) * c (e k).1 := by
      dsimp only [Qtail]; rw [sum_inner]
      have htri : |∑ j ∈ tailSet, inner ℝ (c (e j).1 • (e j).1) w| ≤
          ∑ j ∈ tailSet, c (e j).1 * |inner ℝ (e j).1 w| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
        rw [real_inner_smul_left, abs_mul, abs_of_pos (hc_pos _ (e j).2)]
      have hterm : ∀ j ∈ tailSet, c (e j).1 * |inner ℝ (e j).1 w| ≤
          (R⁻¹ * c (e k).1) * Kmax := fun j hj ↦ by
        have hklt : k < j := (Finset.mem_filter.mp hj).2
        have hk1 : k.1 + 1 < B.card := by have := Fin.lt_def.mp hklt; omega
        have hcle : c (e j).1 ≤ R⁻¹ * c (e k).1 :=
          (he_anti ⟨k.1 + 1, hk1⟩ j
            (Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hklt; omega))).trans
            (hgap_at_k hk1).le
        have hKle : |inner ℝ (e j).1 w| ≤ Kmax := by
          rw [← hvOf_eq (e j)]
          have hv_all : vOf (e j) ∈ allV := Finset.mem_biUnion.mpr ⟨SQ, hSQ, hvOf_mem (e j)⟩
          have h1 : |inner ℝ (rankOneHerm F₀ (vOf (e j))) w| ≤
              ∑ w' ∈ allW, |inner ℝ (rankOneHerm F₀ (vOf (e j))) w'| :=
            Finset.single_le_sum (f := fun w' ↦ |inner ℝ (rankOneHerm F₀ (vOf (e j))) w'|)
              (fun _ _ ↦ abs_nonneg _) hw_all
          have h2 : ∑ w' ∈ allW, |inner ℝ (rankOneHerm F₀ (vOf (e j))) w'| ≤
              ∑ v ∈ allV, ∑ w' ∈ allW, |inner ℝ (rankOneHerm F₀ v) w'| :=
            Finset.single_le_sum (f := fun v ↦ ∑ w' ∈ allW, |inner ℝ (rankOneHerm F₀ v) w'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv_all
          dsimp only [Kmax]; linarith
        exact mul_le_mul hcle hKle (abs_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hc_pos _ (e k).2).le)
      have hcard_tail : (tailSet.card : ℝ) ≤ (D : ℝ) := by
        have h1 : tailSet.card ≤ B.card := by
          simpa using Finset.card_le_univ tailSet
        exact_mod_cast h1.trans hB_card_le
      have hDK : (D : ℝ) * R⁻¹ * Kmax ≤ δmin / 2 := by
        have h1 := (div_lt_iff₀ hδmin_pos).mp hR_big
        have h2 : (D : ℝ) * Kmax * R⁻¹ ≤ δmin / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hR_pos]; linarith
        linarith
      calc |∑ j ∈ tailSet, inner ℝ (c (e j).1 • (e j).1) w|
          ≤ ∑ j ∈ tailSet, c (e j).1 * |inner ℝ (e j).1 w| := htri
        _ ≤ ∑ _j ∈ tailSet, (R⁻¹ * c (e k).1) * Kmax := Finset.sum_le_sum hterm
        _ = (tailSet.card : ℝ) * ((R⁻¹ * c (e k).1) * Kmax) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * ((R⁻¹ * c (e k).1) * Kmax) :=
            mul_le_mul_of_nonneg_right hcard_tail
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr hR_pos.le) (hc_pos _ (e k).2).le)
                hKmax_pos.le)
        _ = ((D : ℝ) * R⁻¹ * Kmax) * c (e k).1 := by ring
        _ ≤ (δmin / 2) * c (e k).1 :=
            mul_le_mul_of_nonneg_right hDK (hc_pos _ (e k).2).le
    have hQ_ge_half : (δmin / 2) * c (e k).1 ≤ inner ℝ Q w := by
      rw [hQ_split, inner_add_left]
      linarith [(abs_le.mp hQtail_abs).1]
    have hm_le_ck : (R ^ D)⁻¹ * ((D : ℝ) * Rmax)⁻¹ * m ≤ c (e k).1 := by
      have h1 : ((D : ℝ) * Rmax)⁻¹ * m ≤ c (e k₀).1 := by
        rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hD_pos hRmax_pos)]; linarith
      calc (R ^ D)⁻¹ * ((D : ℝ) * Rmax)⁻¹ * m
          = (R ^ D)⁻¹ * (((D : ℝ) * Rmax)⁻¹ * m) := by ring
        _ ≤ (R ^ D)⁻¹ * c (e k₀).1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ c (e k).1 := hck_ge
    calc cStar * m = (δmin / 2) * ((R ^ D)⁻¹ * ((D : ℝ) * Rmax)⁻¹ * m) := by
          dsimp only [cStar]; ring
      _ ≤ (δmin / 2) * c (e k).1 := mul_le_mul_of_nonneg_left hm_le_ck (by positivity)
      _ ≤ inner ℝ Q w := hQ_ge_half
  refine ⟨T, hT_mem, ⟨hQ, fun w hw ↦ ?_⟩, hQ_w_ge⟩
  exact lt_of_lt_of_le (mul_pos (by positivity) hm) (hQ_w_ge w hw)

/-! ### 2. Quartic Harmonic-Mean $C^2$ Bump Function -/

section HarmBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open polyhedral cone `{ q : E | ∀ w ∈ W, 0 < ⟪q, w⟫ }` (`\label{def:br-hcb-harm}`). -/
@[expose]
def openCone (W : Finset E) : Set E :=
  { q : E | ∀ w ∈ W, 0 < inner ℝ q w }

/-- Reciprocal harmonic sum `R_W(q) = ∑ w ∈ W, ⟪q, w⟫⁻¹` (`\label{def:br-hcb-harm}`). -/
@[expose]
def harmRecip (W : Finset E) (q : E) : ℝ :=
  ∑ w ∈ W, (inner ℝ q w)⁻¹

/-- Sum expansion of `harmRecip` (`\label{def:br-hcb-harm}`). -/
theorem harmRecip_eq_sum (W : Finset E) (q : E) :
    harmRecip W q = ∑ w ∈ W, (inner ℝ q w)⁻¹ := rfl

/-- Harmonic mean `H_W(q) = R_W(q)⁻¹` (`\label{def:br-hcb-harm}`). -/
@[expose]
def harmMean (W : Finset E) (q : E) : ℝ :=
  (harmRecip W q)⁻¹

/-- Reciprocal formula for `harmMean` (`\label{def:br-hcb-harm}`). -/
theorem harmMean_eq_inv (W : Finset E) (q : E) :
    harmMean W q = (harmRecip W q)⁻¹ := rfl

/-- Quartic harmonic bump `φ_W(q) = H_W(q)^4` on `openCone W` and `0` outside
(`\label{def:br-hcb-harm}`). -/
@[expose]
def harmBump (W : Finset E) (q : E) : ℝ := by
  classical
  exact if q ∈ openCone W then (harmMean W q) ^ 4 else 0

/-- Evaluation of `harmBump` inside `openCone W` (`\label{def:br-hcb-harm}`). -/
theorem harmBump_of_mem {W : Finset E} {q : E} (hq : q ∈ openCone W) :
    harmBump W q = (harmMean W q) ^ 4 := by
  classical
  unfold harmBump
  exact ite_eq_left hq

/-- Vanishing of `harmBump` outside `openCone W` (`\label{def:br-hcb-harm}`). -/
@[simp]
theorem harmBump_of_notMem {W : Finset E} {q : E} (hq : q ∉ openCone W) :
    harmBump W q = 0 := by
  classical
  unfold harmBump
  exact ite_eq_right hq

/-- Explicit first Fréchet derivative of `harmBump W` (`\label{def:br-hcb-harm}`). -/
@[expose]
def harmBumpD1 (W : Finset E) (q : E) : E →L[ℝ] ℝ := by
  classical
  exact if q ∈ openCone W then
    ∑ w ∈ W, (4 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 2) • innerSL ℝ w
  else 0

/-- Evaluation of `harmBumpD1` inside `openCone W` (`\label{def:br-hcb-harm}`). -/
theorem harmBumpD1_of_mem {W : Finset E} {q : E} (hq : q ∈ openCone W) :
    harmBumpD1 W q =
      ∑ w ∈ W, (4 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 2) • innerSL ℝ w := by
  classical
  unfold harmBumpD1
  exact ite_eq_left hq

/-- Vanishing of `harmBumpD1` outside `openCone W` (`\label{def:br-hcb-harm}`). -/
@[simp]
theorem harmBumpD1_of_notMem {W : Finset E} {q : E} (hq : q ∉ openCone W) :
    harmBumpD1 W q = 0 := by
  classical
  unfold harmBumpD1
  exact ite_eq_right hq

/-- Explicit second Fréchet derivative of `harmBump W` (`\label{def:br-hcb-harm}`). -/
@[expose]
def harmBumpD2 (W : Finset E) (q : E) : E →L[ℝ] (E →L[ℝ] ℝ) := by
  classical
  exact if q ∈ openCone W then
    ∑ w ∈ W,
      ((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2) •
          (∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) -
        (8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3) • innerSL ℝ w).smulRight (innerSL ℝ w)
  else 0

/-- Evaluation of `harmBumpD2` inside `openCone W` (`\label{def:br-hcb-harm}`). -/
theorem harmBumpD2_of_mem {W : Finset E} {q : E} (hq : q ∈ openCone W) :
    harmBumpD2 W q =
      ∑ w ∈ W,
        ((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2) •
            (∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) -
          (8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3) • innerSL ℝ w).smulRight
          (innerSL ℝ w) := by
  classical
  unfold harmBumpD2
  exact ite_eq_left hq

/-- Vanishing of `harmBumpD2` outside `openCone W` (`\label{def:br-hcb-harm}`). -/
@[simp]
theorem harmBumpD2_of_notMem {W : Finset E} {q : E} (hq : q ∉ openCone W) :
    harmBumpD2 W q = 0 := by
  classical
  unfold harmBumpD2
  exact ite_eq_right hq

theorem isOpen_openCone (W : Finset E) : IsOpen (openCone W) := by
  have heq : openCone W = ⋂ w ∈ W, { q : E | 0 < inner ℝ q w } := by ext q; simp [openCone]
  rw [heq]
  exact W.finite_toSet.isOpen_biInter fun w _ ↦
    isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)

theorem harmRecip_pos {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W) :
    0 < harmRecip W q := by
  obtain ⟨w₀, hw₀⟩ := hW
  exact lt_of_lt_of_le (inv_pos.mpr (hq w₀ hw₀))
    (Finset.single_le_sum (fun w hw ↦ (inv_pos.mpr (hq w hw)).le) hw₀)

theorem harmMean_pos {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W) :
    0 < harmMean W q :=
  inv_pos.mpr (harmRecip_pos hW hq)

theorem harmMean_le_inner {W : Finset E} {q : E} (hq : q ∈ openCone W) {w : E} (hw : w ∈ W) :
    harmMean W q ≤ inner ℝ q w := by
  have hpos : 0 < inner ℝ q w := hq w hw
  have hle : (inner ℝ q w)⁻¹ ≤ harmRecip W q :=
    Finset.single_le_sum (fun u hu ↦ (inv_pos.mpr (hq u hu)).le) hw
  have hinv := inv_anti₀ (inv_pos.mpr hpos) hle
  rwa [inv_inv] at hinv

theorem harmBump_nonneg (W : Finset E) (q : E) : 0 ≤ harmBump W q := by
  unfold harmBump; split_ifs
  · positivity
  · exact le_rfl

theorem harmBump_pos_iff {W : Finset E} (hW : W.Nonempty) (q : E) :
    0 < harmBump W q ↔ q ∈ openCone W := by
  unfold harmBump; split_ifs with hq
  · exact ⟨fun _ ↦ hq, fun _ ↦ pow_pos (harmMean_pos hW hq) 4⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hq⟩

theorem harmBumpD1_apply_bound {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W)
    (v : E) :
    |harmBumpD1 W q v| ≤ 4 * (harmMean W q) ^ 3 * ∑ w ∈ W, |inner ℝ v w| := by
  unfold harmBumpD1; rw [ite_eq_left hq, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have hH : 0 < harmMean W q := harmMean_pos hW hq
  have hw_pos : 0 < inner ℝ q w := hq w hw
  have hrat : harmMean W q * (inner ℝ q w)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hw_pos]; exact harmMean_le_inner hq hw
  have hterm : 4 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 2 ≤ 4 * (harmMean W q) ^ 3 := by
    have hsq : (harmMean W q * (inner ℝ q w)⁻¹) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) hrat 2; simpa using this
    calc 4 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 2
        = 4 * (harmMean W q) ^ 3 * (harmMean W q * (inner ℝ q w)⁻¹) ^ 2 := by ring
      _ ≤ 4 * (harmMean W q) ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 * (harmMean W q) ^ 3 := mul_one _
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, abs_mul,
    abs_of_pos (show 0 < 4 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 2 by positivity),
    real_inner_comm w v]
  exact mul_le_mul_of_nonneg_right hterm (abs_nonneg _)

theorem harmBumpD2_apply_bound {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W)
    (v₁ v₂ : E) :
    |harmBumpD2 W q v₁ v₂| ≤
      28 * (harmMean W q) ^ 2 * (∑ w ∈ W, |inner ℝ v₁ w|) * (∑ w ∈ W, |inner ℝ v₂ w|) := by
  unfold harmBumpD2; rw [ite_eq_left hq]
  have hH : 0 < harmMean W q := harmMean_pos hW hq
  have hrat : ∀ w ∈ W, harmMean W q * (inner ℝ q w)⁻¹ ≤ 1 := fun w hw ↦ by
    rw [← div_eq_mul_inv, div_le_one (hq w hw)]; exact harmMean_le_inner hq hw
  have heval : harmBumpD2 W q v₁ v₂ =
      ∑ w ∈ W,
        ((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2 *
            ∑ u ∈ W, ((inner ℝ q u)⁻¹) ^ 2 * inner ℝ v₁ u) -
          8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3 * inner ℝ v₁ w) * inner ℝ v₂ w := by
    unfold harmBumpD2; rw [ite_eq_left hq, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_comm w v₁, real_inner_comm w v₂]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by rw [real_inner_comm u v₁]
  rw [show (∑ w ∈ W,
      ((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2) •
          (∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) -
        (8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3) • innerSL ℝ w).smulRight (innerSL ℝ w))
      v₁ v₂ = harmBumpD2 W q v₁ v₂ by unfold harmBumpD2; rw [ite_eq_left hq], heval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS1_nn : 0 ≤ ∑ w ∈ W, |inner ℝ v₁ w| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hterm : ∀ w ∈ W,
      |((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2 *
            ∑ u ∈ W, ((inner ℝ q u)⁻¹) ^ 2 * inner ℝ v₁ u) -
          8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3 * inner ℝ v₁ w) * inner ℝ v₂ w| ≤
      28 * (harmMean W q) ^ 2 * (∑ u ∈ W, |inner ℝ v₁ u|) * |inner ℝ v₂ w| := fun w hw ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    have hrw := hrat w hw
    have h1 : |20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2 *
          ∑ u ∈ W, ((inner ℝ q u)⁻¹) ^ 2 * inner ℝ v₁ u| ≤
        20 * (harmMean W q) ^ 2 * ∑ u ∈ W, |inner ℝ v₁ u| := by
      rw [abs_mul, abs_of_pos (by have := hq w hw; positivity)]
      have hsu : |∑ u ∈ W, ((inner ℝ q u)⁻¹) ^ 2 * inner ℝ v₁ u| ≤
          ∑ u ∈ W, ((inner ℝ q u)⁻¹) ^ 2 * |inner ℝ v₁ u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ by
          rw [abs_mul, abs_of_pos (by have := hq u hu; positivity)])
      refine (mul_le_mul_of_nonneg_left hsu (by have := hq w hw; positivity)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hru := hrat u hu
      have hpow :
          (harmMean W q * (inner ℝ q w)⁻¹) ^ 2 * (harmMean W q * (inner ℝ q u)⁻¹) ^ 2 ≤ 1 := by
        have h1' : (harmMean W q * (inner ℝ q w)⁻¹) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (by have := hq w hw; positivity) hrw 2; simpa using this
        have h2' : (harmMean W q * (inner ℝ q u)⁻¹) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (by have := hq u hu; positivity) hru 2; simpa using this
        nlinarith [sq_nonneg (harmMean W q * (inner ℝ q w)⁻¹)]
      have heq1 : 20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2 *
            (((inner ℝ q u)⁻¹) ^ 2 * |inner ℝ v₁ u|) =
          (20 * (harmMean W q) ^ 2 * |inner ℝ v₁ u|) *
            ((harmMean W q * (inner ℝ q w)⁻¹) ^ 2 * (harmMean W q * (inner ℝ q u)⁻¹) ^ 2) := by
        ring
      rw [heq1]
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by rw [mul_one])
    have h2 : |8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3 * inner ℝ v₁ w| ≤
        8 * (harmMean W q) ^ 2 * ∑ u ∈ W, |inner ℝ v₁ u| := by
      rw [abs_mul, abs_of_pos (by have := hq w hw; positivity)]
      have hpow : (harmMean W q * (inner ℝ q w)⁻¹) ^ 3 ≤ 1 := by
        have := pow_le_pow_left₀ (by have := hq w hw; positivity) hrw 3; simpa using this
      have hvw : |inner ℝ v₁ w| ≤ ∑ u ∈ W, |inner ℝ v₁ u| :=
        Finset.single_le_sum (f := fun u ↦ |inner ℝ v₁ u|) (fun _ _ ↦ abs_nonneg _) hw
      calc 8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3 * |inner ℝ v₁ w|
          = 8 * (harmMean W q) ^ 2 * (harmMean W q * (inner ℝ q w)⁻¹) ^ 3 * |inner ℝ v₁ w| := by
            ring
        _ ≤ 8 * (harmMean W q) ^ 2 * 1 * (∑ u ∈ W, |inner ℝ v₁ u|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hvw (abs_nonneg _)
              (by positivity)
        _ = 8 * (harmMean W q) ^ 2 * ∑ u ∈ W, |inner ℝ v₁ u| := by ring
    linarith
  exact (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])

theorem harmBumpD1_norm_le {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W) :
    ‖harmBumpD1 W q‖ ≤ 4 * (harmMean W q) ^ 3 * ∑ w ∈ W, ‖w‖ := by
  have hH := harmMean_pos hW hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  refine (harmBumpD1_apply_bound hW hq v).trans ?_
  calc 4 * (harmMean W q) ^ 3 * ∑ w ∈ W, |inner ℝ v w|
      ≤ 4 * (harmMean W q) ^ 3 * ∑ w ∈ W, ‖v‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ abs_real_inner_le_norm v w)
          (by positivity)
    _ = 4 * (harmMean W q) ^ 3 * (∑ w ∈ W, ‖w‖) * ‖v‖ := by
        rw [← Finset.mul_sum]; ring

theorem harmBumpD2_norm_le {W : Finset E} (hW : W.Nonempty) {q : E} (hq : q ∈ openCone W) :
    ‖harmBumpD2 W q‖ ≤ 28 * (harmMean W q) ^ 2 * (∑ w ∈ W, ‖w‖) ^ 2 := by
  have hH := harmMean_pos hW hq
  have hS : 0 ≤ ∑ w ∈ W, ‖w‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
  rw [Real.norm_eq_abs]
  refine (harmBumpD2_apply_bound hW hq v₁ v₂).trans ?_
  have h1 : ∑ w ∈ W, |inner ℝ v₁ w| ≤ ‖v₁‖ * ∑ w ∈ W, ‖w‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ abs_real_inner_le_norm v₁ w
  have h2 : ∑ w ∈ W, |inner ℝ v₂ w| ≤ ‖v₂‖ * ∑ w ∈ W, ‖w‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ abs_real_inner_le_norm v₂ w
  calc 28 * (harmMean W q) ^ 2 * (∑ w ∈ W, |inner ℝ v₁ w|) * (∑ w ∈ W, |inner ℝ v₂ w|)
      ≤ 28 * (harmMean W q) ^ 2 * (‖v₁‖ * ∑ w ∈ W, ‖w‖) * (‖v₂‖ * ∑ w ∈ W, ‖w‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = 28 * (harmMean W q) ^ 2 * (∑ w ∈ W, ‖w‖) ^ 2 * ‖v₁‖ * ‖v₂‖ := by ring

private theorem harmMean_le_boundary {W : Finset E} {q : E} (hq : q ∉ openCone W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ openCone W, harmMean W y ≤ C * ‖y - q‖ := by
  have hex : ∃ w₀ ∈ W, inner ℝ q w₀ ≤ 0 := by
    by_contra hall; push Not at hall; exact hq hall
  obtain ⟨w₀, hw₀, hqw₀⟩ := hex
  refine ⟨‖w₀‖, norm_nonneg w₀, fun y hy ↦ ?_⟩
  have h1 : harmMean W y ≤ inner ℝ y w₀ := harmMean_le_inner hy hw₀
  have h2 : inner ℝ y w₀ ≤ inner ℝ (y - q) w₀ := by rw [inner_sub_left]; linarith
  exact (h1.trans h2).trans ((le_abs_self _).trans (by
    simpa [mul_comm] using abs_real_inner_le_norm (y - q) w₀))

private theorem hasFDerivAt_inv_inner (w q : E) (hq : inner ℝ q w ≠ 0) :
    HasFDerivAt (fun x : E ↦ (inner ℝ x w)⁻¹) ((-((inner ℝ q w)⁻¹) ^ 2) • innerSL ℝ w) q := by
  have hL : HasFDerivAt (fun x : E ↦ inner ℝ x w) (innerSL ℝ w) q := by
    have := (innerSL ℝ w).hasFDerivAt (x := q)
    simpa [innerSL_apply_apply, real_inner_comm] using this
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt q hL
  refine hinv.congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, inv_pow]

private theorem hasFDerivAt_inv_inner_sq (w q : E) (hq : inner ℝ q w ≠ 0) :
    HasFDerivAt (fun x : E ↦ ((inner ℝ x w)⁻¹) ^ 2)
      ((-2 * ((inner ℝ q w)⁻¹) ^ 3) • innerSL ℝ w) q := by
  have h1 := hasFDerivAt_inv_inner w q hq
  refine (h1.pow 2).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private theorem hasFDerivAt_harmMean_pow {W : Finset E} (hW : W.Nonempty) {q : E}
    (hq : q ∈ openCone W) (k : ℕ) :
    HasFDerivAt (fun x : E ↦ (harmMean W x) ^ k)
      (((k : ℝ) * (harmMean W q) ^ (k + 1)) •
        ∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) q := by
  have hR : HasFDerivAt (harmRecip W)
      (∑ u ∈ W, (-((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) q := by
    change HasFDerivAt (fun x ↦ ∑ u ∈ W, (inner ℝ x u)⁻¹) _ q
    exact HasFDerivAt.fun_sum fun u hu ↦ hasFDerivAt_inv_inner u q (hq u hu).ne'
  have hH : HasFDerivAt (harmMean W)
      (((harmMean W q) ^ 2) • ∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) q := by
    have hinv : HasFDerivAt (harmMean W)
        (-((harmRecip W q) ^ 2)⁻¹ • ∑ u ∈ W, (-((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) q :=
      (hasDerivAt_inv (harmRecip_pos hW hq).ne').comp_hasFDerivAt q hR
    refine hinv.congr_fderiv ?_
    ext v
    simp only [harmMean, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum, inv_pow]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  refine (hH.pow k).congr_fderiv ?_
  ext v
  cases k with
  | zero => simp
  | succ k' =>
      simp only [smul_apply, sum_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [show k' + 1 + 1 = k' + 2 by omega, pow_add]; ring

/-- Global first Fréchet derivative `HasFDerivAt (harmBump W) (harmBumpD1 W q) q`
(`\label{thm:br-hcb-harm}`). -/
theorem hasFDerivAt_harmBump {W : Finset E} (hW : W.Nonempty) (q : E) :
    HasFDerivAt (harmBump W) (harmBumpD1 W q) q := by
  by_cases hq : q ∈ openCone W
  · have hev : harmBump W =ᶠ[𝓝 q] fun x ↦ (harmMean W x) ^ 4 :=
      Filter.eventually_of_mem ((isOpen_openCone W).mem_nhds hq) fun x hx ↦ by
        unfold harmBump; exact ite_eq_left hx
    have h4 := hasFDerivAt_harmMean_pow hW hq 4
    refine (h4.congr_of_eventuallyEq hev).congr_fderiv ?_
    unfold harmBumpD1; rw [ite_eq_left hq]
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  · obtain ⟨C, hC_nn, hC⟩ := harmMean_le_boundary hq
    unfold harmBumpD1; rw [ite_eq_right hq, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < min 1 (ε / (C ^ 4 + 1)) := lt_min zero_lt_one (div_pos hε (by positivity))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun h hh ↦ ?_
    have hh_lt : ‖h‖ < min 1 (ε / (C ^ 4 + 1)) := by simpa [Metric.mem_ball] using hh
    have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh_lt (min_le_left _ _)).le
    have hh2 : ‖h‖ * (C ^ 4 + 1) ≤ ε :=
      ((le_div_iff₀ (show (0 : ℝ) < C ^ 4 + 1 by positivity)).mp
        (lt_of_lt_of_le hh_lt (min_le_right _ _)).le)
    simp only [zero_apply, sub_zero, harmBump, ite_eq_right hq]
    split_ifs with hqh
    · rw [Real.norm_eq_abs, abs_of_pos (pow_pos (harmMean_pos hW hqh) 4)]
      have hH := hC (q + h) hqh
      rw [add_sub_cancel_left] at hH
      have h4 : (harmMean W (q + h)) ^ 4 ≤ C ^ 4 * ‖h‖ ^ 4 := by
        have := pow_le_pow_left₀ (harmMean_pos hW hqh).le hH 4
        rwa [mul_pow] at this
      have hpow : ‖h‖ ^ 4 ≤ ‖h‖ ^ 2 := by
        have h1 : ‖h‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg h]
        nlinarith [sq_nonneg ‖h‖]
      calc (harmMean W (q + h)) ^ 4 ≤ C ^ 4 * ‖h‖ ^ 4 := h4
        _ ≤ C ^ 4 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (C ^ 4 * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg h]) (norm_nonneg h)
    · rw [norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)

/-- Global second Fréchet derivative `HasFDerivAt (harmBumpD1 W) (harmBumpD2 W q) q`
(`\label{thm:br-hcb-harm}`). -/
theorem hasFDerivAt_harmBumpD1 {W : Finset E} (hW : W.Nonempty) (q : E) :
    HasFDerivAt (harmBumpD1 W) (harmBumpD2 W q) q := by
  by_cases hq : q ∈ openCone W
  · have hev : harmBumpD1 W =ᶠ[𝓝 q]
        fun x ↦ ∑ w ∈ W, (4 * (harmMean W x) ^ 5 * ((inner ℝ x w)⁻¹) ^ 2) • innerSL ℝ w :=
      Filter.eventually_of_mem ((isOpen_openCone W).mem_nhds hq) fun x hx ↦ by
        unfold harmBumpD1; exact ite_eq_left hx
    have hterm : ∀ w ∈ W,
        HasFDerivAt (fun x ↦ (4 * (harmMean W x) ^ 5 * ((inner ℝ x w)⁻¹) ^ 2) • innerSL ℝ w)
          (((20 * (harmMean W q) ^ 6 * ((inner ℝ q w)⁻¹) ^ 2) •
              (∑ u ∈ W, (((inner ℝ q u)⁻¹) ^ 2) • innerSL ℝ u) -
            (8 * (harmMean W q) ^ 5 * ((inner ℝ q w)⁻¹) ^ 3) • innerSL ℝ w).smulRight (innerSL ℝ w))
          q := fun w hw ↦ by
      have h5 := (hasFDerivAt_harmMean_pow hW hq 5).const_mul 4
      have h2 := hasFDerivAt_inv_inner_sq w q (hq w hw).ne'
      have hmul := (h5.mul h2).smul_const (innerSL ℝ w)
      refine hmul.congr_fderiv ?_
      ext v₁ v₂
      simp only [ContinuousLinearMap.smulRight_apply, sub_apply, add_apply, smul_apply,
        sum_apply, smul_eq_mul, Nat.cast_ofNat]
      ring
    have hsum := HasFDerivAt.fun_sum hterm
    refine (hsum.congr_of_eventuallyEq hev).congr_fderiv ?_
    unfold harmBumpD2; rw [ite_eq_left hq]
  · obtain ⟨C, hC_nn, hC⟩ := harmMean_le_boundary hq
    unfold harmBumpD2; rw [ite_eq_right hq, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let M : ℝ := 4 * (∑ w ∈ W, ‖w‖) * C ^ 3
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _)) (pow_nonneg hC_nn 3)
    have hδ : 0 < min 1 (ε / (M + 1)) := lt_min zero_lt_one (div_pos hε (by positivity))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun h hh ↦ ?_
    have hh_lt : ‖h‖ < min 1 (ε / (M + 1)) := by simpa [Metric.mem_ball] using hh
    have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh_lt (min_le_left _ _)).le
    have hh2 : ‖h‖ * (M + 1) ≤ ε :=
      ((le_div_iff₀ (show (0 : ℝ) < M + 1 by positivity)).mp
        (lt_of_lt_of_le hh_lt (min_le_right _ _)).le)
    simp only [zero_apply, sub_zero]
    have hq0 : harmBumpD1 W q = 0 := by unfold harmBumpD1; exact ite_eq_right hq
    rw [hq0, sub_zero]
    by_cases hqh : q + h ∈ openCone W
    · have hH := hC (q + h) hqh
      rw [add_sub_cancel_left] at hH
      have h3 : (harmMean W (q + h)) ^ 3 ≤ C ^ 3 * ‖h‖ ^ 3 := by
        have := pow_le_pow_left₀ (harmMean_pos hW hqh).le hH 3
        rwa [mul_pow] at this
      have hpow : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖, norm_nonneg h]
      calc ‖harmBumpD1 W (q + h)‖
          ≤ 4 * (harmMean W (q + h)) ^ 3 * ∑ w ∈ W, ‖w‖ := harmBumpD1_norm_le hW hqh
        _ ≤ 4 * (C ^ 3 * ‖h‖ ^ 3) * ∑ w ∈ W, ‖w‖ := by gcongr
        _ = M * ‖h‖ ^ 3 := by dsimp only [M]; ring
        _ ≤ M * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hpow hM_nn
        _ = (M * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg h]) (norm_nonneg h)
    · have h0 : harmBumpD1 W (q + h) = 0 := by unfold harmBumpD1; exact ite_eq_right hqh
      rw [h0, norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)

/-- Global continuity of `harmBumpD2 W` (`\label{thm:br-hcb-harm}`). -/
theorem continuous_harmBumpD2 {W : Finset E} (hW : W.Nonempty) : Continuous (harmBumpD2 W) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q ∈ openCone W
  · have hH_cont : ContinuousAt (harmMean W) q := by
      have hR : ContinuousAt (harmRecip W) q := tendsto_finsetSum W fun w hw ↦
        (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousAt.inv₀ (hq w hw).ne'
      exact hR.inv₀ (harmRecip_pos hW hq).ne'
    have hcont : ContinuousAt (fun x ↦ ∑ w ∈ W,
        ((20 * (harmMean W x) ^ 6 * ((inner ℝ x w)⁻¹) ^ 2) •
            (∑ u ∈ W, (((inner ℝ x u)⁻¹) ^ 2) • innerSL ℝ u) -
          (8 * (harmMean W x) ^ 5 * ((inner ℝ x w)⁻¹) ^ 3) • innerSL ℝ w).smulRight (innerSL ℝ w))
        q := by
      refine tendsto_finsetSum W fun w hw ↦ ?_
      have hiw : ContinuousAt (fun x ↦ (inner ℝ x w)⁻¹) q :=
        (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousAt.inv₀ (hq w hw).ne'
      have hsum_u : ContinuousAt (fun x ↦ ∑ u ∈ W, (((inner ℝ x u)⁻¹) ^ 2) • innerSL ℝ u) q :=
        tendsto_finsetSum W fun u hu ↦
          (((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousAt.inv₀
            (hq u hu).ne').pow 2).smul continuousAt_const
      have h1 : ContinuousAt (fun x ↦
          (20 * (harmMean W x) ^ 6 * ((inner ℝ x w)⁻¹) ^ 2) •
            (∑ u ∈ W, (((inner ℝ x u)⁻¹) ^ 2) • innerSL ℝ u)) q :=
        (((continuousAt_const.mul (hH_cont.pow 6)).mul (hiw.pow 2))).smul hsum_u
      have h2 : ContinuousAt (fun x ↦
          (8 * (harmMean W x) ^ 5 * ((inner ℝ x w)⁻¹) ^ 3) • innerSL ℝ w) q :=
        (((continuousAt_const.mul (hH_cont.pow 5)).mul (hiw.pow 3))).smul continuousAt_const
      exact ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip
        (innerSL ℝ w)).continuous.continuousAt.comp (h1.sub h2)
    refine hcont.congr ?_
    exact Filter.eventually_of_mem ((isOpen_openCone W).mem_nhds hq) fun x hx ↦ by
      unfold harmBumpD2; exact (ite_eq_left hx).symm
  · obtain ⟨C, hC_nn, hC⟩ := harmMean_le_boundary hq
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := 28 * (∑ w ∈ W, ‖w‖) ^ 2 * C ^ 2
    have hM_nn : 0 ≤ M := by positivity
    refine ⟨Real.sqrt (ε / (M + 1)), Real.sqrt_pos.mpr (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
    have hq0 : harmBumpD2 W q = 0 := by unfold harmBumpD2; exact ite_eq_right hq
    rw [dist_eq_norm, hq0, sub_zero]
    by_cases hyc : y ∈ openCone W
    · have hH := hC y hyc
      have h2 : (harmMean W y) ^ 2 ≤ C ^ 2 * ‖y - q‖ ^ 2 := by
        have := pow_le_pow_left₀ (harmMean_pos hW hyc).le hH 2; rwa [mul_pow] at this
      have hdist_sq : ‖y - q‖ ^ 2 < ε / (M + 1) := by
        rw [dist_eq_norm] at hy
        have hsq := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_pos hε (by positivity)).le] at hsq
      have hMlt : M * ‖y - q‖ ^ 2 < ε := by
        have h1 := (lt_div_iff₀ (show (0 : ℝ) < M + 1 by positivity)).mp hdist_sq
        nlinarith [sq_nonneg ‖y - q‖]
      calc ‖harmBumpD2 W y‖
          ≤ 28 * (harmMean W y) ^ 2 * (∑ w ∈ W, ‖w‖) ^ 2 := harmBumpD2_norm_le hW hyc
        _ ≤ 28 * (C ^ 2 * ‖y - q‖ ^ 2) * (∑ w ∈ W, ‖w‖) ^ 2 := by gcongr
        _ = M * ‖y - q‖ ^ 2 := by dsimp only [M]; ring
        _ < ε := hMlt
    · have h0 : harmBumpD2 W y = 0 := by unfold harmBumpD2; exact ite_eq_right hyc
      rw [h0, norm_zero]; exact hε

/-- Global `ContDiff ℝ 2` regularity of `harmBump W` (`\label{thm:br-hcb-harm}`). -/
theorem contDiff_two_harmBump {W : Finset E} (hW : W.Nonempty) : ContDiff ℝ 2 (harmBump W) := by
  have hf1 : fderiv ℝ (harmBump W) = harmBumpD1 W :=
    funext fun q ↦ (hasFDerivAt_harmBump hW q).fderiv
  have hf2 : fderiv ℝ (harmBumpD1 W) = harmBumpD2 W :=
    funext fun q ↦ (hasFDerivAt_harmBumpD1 hW q).fderiv
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun q ↦ (hasFDerivAt_harmBump hW q).differentiableAt, by simp, ?_⟩
  rw [hf1, Nat.cast_one, contDiff_one_iff_fderiv]
  exact ⟨fun q ↦ (hasFDerivAt_harmBumpD1 hW q).differentiableAt, hf2 ▸ continuous_harmBumpD2 hW⟩

end HarmBump

/-! ### 3. Ground Realization over `ℝ` -/

/-- Ground witness exercising `contDiff_two_harmBump` on `ℝ` (`\label{prop:br-hcb-ground}`). -/
theorem ground_harmonic_cone_bump :
    ContDiff ℝ 2 (harmBump ({(1 : ℝ)} : Finset ℝ)) :=
  contDiff_two_harmBump (Finset.singleton_nonempty (1 : ℝ))

end PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump

end
