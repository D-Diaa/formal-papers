/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.DyninMityagin
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.Regularity
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.SchauderBasis
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.Unconditional

/-!
# Section 4.1.2: Absolute Schauder Bases, Duality, Regularity, and Nuclearity

Canonical umbrella module for Section `4.1.2` (*On Absolute Schauder Bases and duality*),
re-exporting the unconditional summability equivalences (`Sec4_1_2.Unconditional`), Schauder basis
properties and barrelled equicontinuity (`Sec4_1_2.SchauderBasis`), Kalton's regularity and
continuous-norm theory (`Sec4_1_2.Regularity`), and the Dynin–Mityagin theorem with its Fréchet,
strict LF-space, and Köthe sequence space isomorphism consequences (`Sec4_1_2.DyninMityagin`).

In addition, this module provides:
- the canonical unilateral Schauder basis on `KotheSeqSpace 𝕜 A 1` (`λ_1(A, ℕ)`), proved to be
  absolute, equicontinuous, unconditional, and boundedly complete;
- the polynomial-growth identification theorem exhibiting any Fréchet space with an absolute
  Schauder basis (and in particular any nuclear Fréchet space with a Schauder basis, via
  Dynin–Mityagin) whose basis elements satisfy two-sided polynomial seminorm bounds as linearly
  and topologically isomorphic to the space `s` of rapidly decreasing sequences
  (`KotheSeqSpace 𝕜 KoetheSpace.rapidlyDecreasingMatrix 1`);
- a complete intended-domain witness on `s` verifying joint satisfiability of equicontinuity,
  unconditionality, absoluteness, bounded completeness, shrinkingness, regularity, and existence of
  a continuous norm (alongside the non-boundedness separation witness `¬ IsNormalized`).

## Main declarations

- `LocallyConvex.SchauderBasis.kotheSeqSpace`: canonical unilateral Schauder basis `single m 1` on
  `KotheSeqSpace 𝕜 A 1`, with `isAbsolute_kotheSeqSpace`, `isEquicontinuous_kotheSeqSpace`,
  `isUnconditional_kotheSeqSpace`, and `isBoundedlyComplete_kotheSeqSpace`.
- `LocallyConvex.SchauderBasis.equivRapidlyDecreasing`: topological linear isomorphism
  `E ≃L[𝕜] KotheSeqSpace 𝕜 KoetheSpace.rapidlyDecreasingMatrix 1` for a Fréchet space `E` with an
  absolute Schauder basis satisfying two-sided polynomial seminorm growth bounds.
- `LocallyConvex.SchauderBasis.equivRapidlyDecreasingOfNuclear`: specialization to nuclear Fréchet
  spaces with an arbitrary Schauder basis (deducing absoluteness from the Dynin–Mityagin theorem).
- `LocallyConvex.SchauderBasis.rapidlyDecreasing_basis_properties`: joint intended-domain witness
  on `KotheSeqSpace ℂ KoetheSpace.rapidlyDecreasingMatrix 1`.

## Source correspondence

- Manuscript Section `4.1.2` (`On Absolute Schauder Bases and duality`):
  - Unconditional summability equivalences (`Sec4_1_2.Unconditional`).
  - Definition `4.1.2.1` (`Properties of Schauder bases`, `Sec4_1_2.SchauderBasis`).
  - Remark `4.1.2.2` (`Absolute homogeneity`, `Jarchow §14.3 No. 7`, `Kalton §2 Prop. 2.1`,
    `Sec4_1_2.SchauderBasis` and `Sec4_1_2.Regularity`).
  - Remark `4.1.2.3` (`Kalton §2 Thm. 2.3`, continuous norms and `ℕ → ℂ` obstruction,
    `Sec4_1_2.Regularity`).
  - Subsection `4.1.2.1` & Theorem `4.1.2.6` (`Dynin–Mityagin theorem`, nuclear Fréchet and strict
    LF-space corollaries, and Köthe sequence space isomorphism, `Sec4_1_2.DyninMityagin`).
  - Closing paragraph of Section `4.1.2`: growth-condition characterization of isomorphism with
    the space `s` of rapidly decreasing sequences (`equivRapidlyDecreasing`,
    `equivRapidlyDecreasingOfNuclear`).
-/

@[expose] public section

open Bornology Filter Finset Function Set Topology
open scoped BigOperators NNReal

namespace LocallyConvex

namespace SchauderBasis

/-! ### Canonical Schauder basis on Köthe sequence spaces `λ₁(A, ℕ)` -/

section KotheSeqSpaceBasis

/-- The canonical unilateral Schauder basis `m ↦ KotheSeqSpace.single m 1` with coordinate
functionals `KotheSeqSpace.coordCLM m` on `KotheSeqSpace 𝕜 A 1`. -/
noncomputable def kotheSeqSpace (𝕜 : Type*) [RCLike 𝕜] (A : ℕ → ℕ → ℝ)
    [KotheSeqSpace.ValidParams A 1] :
    SchauderBasis 𝕜 (KotheSeqSpace 𝕜 A 1) where
  basis m := KotheSeqSpace.single (𝕜 := 𝕜) (A := A) (p := 1) m 1
  coord m := KotheSeqSpace.coordCLM (𝕜 := 𝕜) (A := A) (p := 1) m
  ortho i j := by
    simp only [KotheSeqSpace.coordCLM_apply, KotheSeqSpace.single_apply]
  expansion u := by
    have hsum := KotheSeqSpace.hasSum_single (𝕜 := 𝕜) (A := A) (p := 1) u
    refine hsum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [KotheSeqSpace.coordCLM_apply, KotheSeqSpace.smul_single_one]

variable {𝕜 : Type*} [RCLike 𝕜] {A : ℕ → ℕ → ℝ} [hV : KotheSeqSpace.ValidParams A 1]

@[simp, grind =]
theorem kotheSeqSpace_apply (m : ℕ) :
    kotheSeqSpace 𝕜 A m = KotheSeqSpace.single (𝕜 := 𝕜) (A := A) (p := 1) m 1 := rfl

@[simp, grind =]
theorem kotheSeqSpace_coord (m : ℕ) :
    (kotheSeqSpace 𝕜 A).coord m = KotheSeqSpace.coordCLM (𝕜 := 𝕜) (A := A) (p := 1) m := rfl

/-- The canonical Schauder basis of `KotheSeqSpace 𝕜 A 1` is absolute. -/
theorem isAbsolute_kotheSeqSpace : (kotheSeqSpace 𝕜 A).IsAbsolute := by
  rw [isAbsolute_iff_finset_sum]
  intro q hq
  obtain ⟨s₀, C, -, hq_le⟩ :=
    Seminorm.bound_of_continuous (KotheSeqSpace.withSeminorms 𝕜 A 1) q hq
  let k : ℕ := s₀.sup id
  have hsup_le : s₀.sup (KotheSeqSpace.seminorm 𝕜 A 1) ≤ KotheSeqSpace.seminorm 𝕜 A 1 k :=
    Finset.sup_le fun i hi ↦ KotheSeqSpace.monotone_seminorm (𝕜 := 𝕜) (A := A) (p := 1)
      (Finset.le_sup (f := id) hi)
  have hq_k : q ≤ C • KotheSeqSpace.seminorm 𝕜 A 1 k :=
    hq_le.trans (fun x ↦ mul_le_mul_of_nonneg_left (hsup_le x) C.coe_nonneg)
  refine ⟨C • KotheSeqSpace.seminorm 𝕜 A 1 k,
    ((KotheSeqSpace.withSeminorms 𝕜 A 1).continuous_seminorm k).const_smul _, fun u s ↦ ?_⟩
  have hsum_k : Summable (fun m : ℕ ↦ ‖u m‖ * A m k) := by
    simpa only [Real.rpow_one] using
      (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp u.mem k
  have hsem_eq : KotheSeqSpace.seminorm 𝕜 A 1 k u = ∑' m : ℕ, ‖u m‖ * A m k := by
    simpa only [Real.rpow_one, one_div_one] using
      KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := A) (p := 1) le_rfl k u
  calc ∑ m ∈ s, q ((kotheSeqSpace 𝕜 A).coord m u • kotheSeqSpace 𝕜 A m)
      ≤ ∑ m ∈ s, (C : ℝ) * KotheSeqSpace.seminorm 𝕜 A 1 k
          (u m • KotheSeqSpace.single (𝕜 := 𝕜) (A := A) (p := 1) m 1) :=
        Finset.sum_le_sum fun m _ ↦ hq_k _
    _ = (C : ℝ) * ∑ m ∈ s, ‖u m‖ * A m k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [KotheSeqSpace.smul_single_one, KotheSeqSpace.seminorm_single]
    _ ≤ (C : ℝ) * ∑' m : ℕ, ‖u m‖ * A m k :=
        mul_le_mul_of_nonneg_left
          (hsum_k.sum_le_tsum s fun m _ ↦ mul_nonneg (norm_nonneg _) (hV.isKotheMatrix.nonneg m k))
          C.coe_nonneg
    _ = (C • KotheSeqSpace.seminorm 𝕜 A 1 k) u := by rw [← hsem_eq]; rfl

/-- The canonical Schauder basis of `KotheSeqSpace 𝕜 A 1` is equicontinuous. -/
theorem isEquicontinuous_kotheSeqSpace : (kotheSeqSpace 𝕜 A).IsEquicontinuous :=
  (isAbsolute_kotheSeqSpace (𝕜 := 𝕜) (A := A)).isEquicontinuous

/-- The canonical Schauder basis of `KotheSeqSpace 𝕜 A 1` is unconditional. -/
theorem isUnconditional_kotheSeqSpace : (kotheSeqSpace 𝕜 A).IsUnconditional :=
  (isAbsolute_kotheSeqSpace (𝕜 := 𝕜) (A := A)).isUnconditional

/-- The canonical Schauder basis of `KotheSeqSpace 𝕜 A 1` is boundedly complete. -/
theorem isBoundedlyComplete_kotheSeqSpace : (kotheSeqSpace 𝕜 A).IsBoundedlyComplete := by
  intro α hbdd
  have hmem : KotheSeqSpace.IsKotheSeq 𝕜 A 1 α := by
    rw [KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)]
    intro k
    obtain ⟨M, hM⟩ :=
      (KotheSeqSpace.withSeminorms 𝕜 A 1).isVonNBounded_iff_seminorm_bddAbove.mp hbdd k
    refine summable_of_sum_le (c := M) (fun m ↦ by
      rw [Real.rpow_one]; exact mul_nonneg (norm_nonneg _) (hV.isKotheMatrix.nonneg m k)) fun s ↦ ?_
    let N : ℕ := s.sup id + 1
    have hs_sub : s ⊆ Finset.range N := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hsum_N : KotheSeqSpace.seminorm 𝕜 A 1 k
        (∑ m ∈ Finset.range N, α m • kotheSeqSpace 𝕜 A m) =
        ∑ m ∈ Finset.range N, ‖α m‖ * A m k := by
      have hsem := KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := A) (p := 1) le_rfl k
        (∑ m ∈ Finset.range N, α m • kotheSeqSpace 𝕜 A m)
      simp only [Real.rpow_one, one_div_one] at hsem
      rw [hsem, tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcoord : (∑ m ∈ Finset.range N, α m • kotheSeqSpace 𝕜 A m) j = α j := by
          rw [KotheSeqSpace.coe_sum]
          have hterm : ∀ m ∈ Finset.range N, (α m • kotheSeqSpace 𝕜 A m) j =
              if m = j then α j else 0 := fun m _ ↦ by
            rw [KotheSeqSpace.coe_smul, kotheSeqSpace_apply, KotheSeqSpace.single_apply,
              smul_eq_mul]
            by_cases hmj : m = j
            · subst hmj; simp
            · simp [hmj, Ne.symm hmj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj]
        rw [hcoord]
      · intro j hj
        have hcoord : (∑ m ∈ Finset.range N, α m • kotheSeqSpace 𝕜 A m) j = 0 := by
          rw [KotheSeqSpace.coe_sum]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hjm : j ≠ m := fun h ↦ hj (h ▸ hm)
          rw [KotheSeqSpace.coe_smul, kotheSeqSpace_apply, KotheSeqSpace.single_apply_ne hjm,
            smul_zero]
        rw [hcoord, norm_zero, zero_mul]
    calc ∑ m ∈ s, (‖α m‖ * A m k) ^ (1 : ℝ)
        = ∑ m ∈ s, ‖α m‖ * A m k := Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _
      _ ≤ ∑ m ∈ Finset.range N, ‖α m‖ * A m k :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun m _ _ ↦
            mul_nonneg (norm_nonneg _) (hV.isKotheMatrix.nonneg m k)
      _ = KotheSeqSpace.seminorm 𝕜 A 1 k
            (∑ m ∈ Finset.range N, α m • kotheSeqSpace 𝕜 A m) := hsum_N.symm
      _ ≤ M := hM ⟨_, ⟨N, rfl⟩, rfl⟩
  let u : KotheSeqSpace 𝕜 A 1 := ⟨α, hmem⟩
  refine ⟨u, ?_⟩
  have hexp := (kotheSeqSpace 𝕜 A).expansion u
  refine hexp.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rfl

end KotheSeqSpaceBasis

/-! ### Polynomial growth characterization of isomorphism with `s` -/

section RapidlyDecreasingCharacterization

/-- Canonical `KotheSeqSpace.ValidParams` instance for the unilateral rapidly decreasing matrix
`rapidlyDecreasingMatrix m k = (m + 1) ^ k` at `p = 1`. -/
theorem validParams_rapidlyDecreasingMatrix :
    KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
  ⟨⟨fun m k ↦ (_root_.isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos m k).le,
    fun m _ _ hkm ↦ _root_.isPositiveKoetheMatrix_rapidlyDecreasingMatrix.monotone m hkm,
    fun m ↦ ⟨0, _root_.isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos m 0⟩⟩,
   Or.inr le_rfl⟩

/-- **Polynomial-growth characterization of isomorphism with `s`**: let `E` be a Fréchet space over
`[RCLike 𝕜]` with an absolute Schauder basis `b` whose basis elements satisfy two-sided polynomial
growth bounds with respect to the continuous seminorms of `E`:
1. every continuous seminorm `q` on `E` satisfies `q (b m) ≤ C * (m + 1) ^ N` for some `N, C`;
2. for every `k : ℕ`, there exist a continuous seminorm `q` on `E` and `C > 0` with
   `(m + 1) ^ k ≤ C * q (b m)`.
Then the coefficient map `u ↦ (m ↦ b.coord m u)` is a topological linear isomorphism from `E` onto
the space `s` of rapidly decreasing sequences
(`KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1`). -/
noncomputable def equivRapidlyDecreasing {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute)
    (hupper : ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m : ℕ, q (b m) ≤ C * ((m : ℝ) + 1) ^ N)
    (hlower : ∀ k : ℕ, ∃ (q : Seminorm 𝕜 E), Continuous q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ C * q (b m)) :
    let _ : KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
      validParams_rapidlyDecreasingMatrix
    E ≃L[𝕜] KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1 := by
  let _ : KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
    validParams_rapidlyDecreasingMatrix
  have _ : IsUniformAddGroup E := hF.isUniformAddGroup
  have _ : T2Space E := hF.t2Space
  have _ : CompleteSpace E := hF.completeSpace
  let hmon := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  let p : ℕ → Seminorm 𝕜 E := hmon.choose
  have hp_mono : Monotone p := hmon.choose_spec.1
  have hp : WithSeminorms p := hmon.choose_spec.2
  let _ : KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1 :=
    b.validParams_of_monotone hp hp_mono
  have hmem_s : ∀ a : KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1,
      KotheSeqSpace.IsKotheSeq 𝕜 _root_.rapidlyDecreasingMatrix 1 a := by
    intro a
    rw [KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)]
    intro k
    obtain ⟨q, hq_cont, C, hC_pos, hq_low⟩ := hlower k
    obtain ⟨s₀, D, -, hq_le⟩ := Seminorm.bound_of_continuous hp q hq_cont
    let j : ℕ := s₀.sup id
    have hsup_le : s₀.sup p ≤ p j :=
      Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)
    have hsum_j : Summable (fun m : ℕ ↦ ‖a m‖ * p j (b m)) := by
      simpa only [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem j
    refine (hsum_j.mul_left (C * (D : ℝ))).of_nonneg_of_le (fun m ↦ by
      rw [Real.rpow_one]
      exact mul_nonneg (norm_nonneg _)
        (_root_.isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos m k).le) fun m ↦ ?_
    rw [Real.rpow_one, _root_.rapidlyDecreasingMatrix_apply]
    have hq_bm : q (b m) ≤ (D : ℝ) * p j (b m) :=
      (hq_le (b m)).trans (mul_le_mul_of_nonneg_left (hsup_le (b m)) D.coe_nonneg)
    calc ‖a m‖ * ((m : ℝ) + 1) ^ k
        ≤ ‖a m‖ * (C * q (b m)) :=
          mul_le_mul_of_nonneg_left (hq_low m) (norm_nonneg _)
      _ ≤ ‖a m‖ * (C * ((D : ℝ) * p j (b m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_bm hC_pos.le) (norm_nonneg _)
      _ = C * (D : ℝ) * (‖a m‖ * p j (b m)) := by ring
  have hmem_p : ∀ a : KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1,
      KotheSeqSpace.IsKotheSeq 𝕜 (fun m k ↦ p k (b m)) 1 a := by
    intro a
    rw [KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)]
    intro k
    obtain ⟨N, C, hC_nonneg, hup⟩ := hupper (p k) (hp.continuous_seminorm k)
    have hsum_N : Summable (fun m : ℕ ↦ ‖a m‖ * ((m : ℝ) + 1) ^ N) := by
      simpa only [Real.rpow_one, _root_.rapidlyDecreasingMatrix_apply] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem N
    refine (hsum_N.mul_left C).of_nonneg_of_le (fun m ↦ by
      rw [Real.rpow_one]; exact mul_nonneg (norm_nonneg _) (apply_nonneg (p k) _)) fun m ↦ ?_
    rw [Real.rpow_one]
    calc ‖a m‖ * p k (b m)
        ≤ ‖a m‖ * (C * ((m : ℝ) + 1) ^ N) :=
          mul_le_mul_of_nonneg_left (hup m) (norm_nonneg _)
      _ = C * (‖a m‖ * ((m : ℝ) + 1) ^ N) := by ring
  let idLM : KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1 →ₗ[𝕜]
      KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1 :=
    { toFun := fun a ↦ ⟨a.toFun, hmem_s a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLM : KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1 →ₗ[𝕜]
      KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1 :=
    { toFun := fun a ↦ ⟨a.toFun, hmem_p a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hid_cont : Continuous idLM := by
    have hws_p := KotheSeqSpace.withSeminorms 𝕜 (fun m k ↦ p k (b m)) 1
    have hws_s := KotheSeqSpace.withSeminorms 𝕜 _root_.rapidlyDecreasingMatrix 1
    refine WithSeminorms.continuous_of_isBounded hws_p hws_s idLM fun k ↦ ?_
    obtain ⟨q, hq_cont, C, hC_pos, hq_low⟩ := hlower k
    obtain ⟨s₀, D, -, hq_le⟩ := Seminorm.bound_of_continuous hp q hq_cont
    let j : ℕ := s₀.sup id
    have hsup_le : s₀.sup p ≤ p j :=
      Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)
    refine ⟨{j}, (C * (D : ℝ)).toNNReal, fun a ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg hC_pos.le D.coe_nonneg)]
    have hsem_s : KotheSeqSpace.seminorm 𝕜 _root_.rapidlyDecreasingMatrix 1 k (idLM a) =
        ∑' m : ℕ, ‖a m‖ * ((m : ℝ) + 1) ^ k := by
      have h1 := KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := _root_.rapidlyDecreasingMatrix)
        (p := 1) le_rfl k (idLM a)
      simp only [Real.rpow_one, one_div_one, _root_.rapidlyDecreasingMatrix_apply] at h1
      exact h1
    have hsem_p : KotheSeqSpace.seminorm 𝕜 (fun m k ↦ p k (b m)) 1 j a =
        ∑' m : ℕ, ‖a m‖ * p j (b m) := by
      simpa only [Real.rpow_one, one_div_one] using
        KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := fun m k ↦ p k (b m)) (p := 1) le_rfl j a
    rw [hsem_s, hsem_p, ← tsum_mul_left]
    have hsum_s : Summable (fun m : ℕ ↦ ‖a m‖ * ((m : ℝ) + 1) ^ k) := by
      have h1 := (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp (idLM a).mem k
      simp only [Real.rpow_one, _root_.rapidlyDecreasingMatrix_apply] at h1
      exact h1
    have hsum_p : Summable (fun m : ℕ ↦ ‖a m‖ * p j (b m)) := by
      simpa only [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem j
    refine hsum_s.tsum_le_tsum (fun m ↦ ?_) (hsum_p.mul_left _)
    have hq_bm : q (b m) ≤ (D : ℝ) * p j (b m) :=
      (hq_le (b m)).trans (mul_le_mul_of_nonneg_left (hsup_le (b m)) D.coe_nonneg)
    calc ‖a m‖ * ((m : ℝ) + 1) ^ k
        ≤ ‖a m‖ * (C * q (b m)) :=
          mul_le_mul_of_nonneg_left (hq_low m) (norm_nonneg _)
      _ ≤ ‖a m‖ * (C * ((D : ℝ) * p j (b m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_bm hC_pos.le) (norm_nonneg _)
      _ = C * (D : ℝ) * (‖a m‖ * p j (b m)) := by ring
  have hinv_cont : Continuous invLM := by
    have hws_p := KotheSeqSpace.withSeminorms 𝕜 (fun m k ↦ p k (b m)) 1
    have hws_s := KotheSeqSpace.withSeminorms 𝕜 _root_.rapidlyDecreasingMatrix 1
    refine WithSeminorms.continuous_of_isBounded hws_s hws_p invLM fun k ↦ ?_
    obtain ⟨N, C, hC_nonneg, hup⟩ := hupper (p k) (hp.continuous_seminorm k)
    refine ⟨{N}, C.toNNReal, fun a ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal _ hC_nonneg]
    have hsem_p : KotheSeqSpace.seminorm 𝕜 (fun m k ↦ p k (b m)) 1 k (invLM a) =
        ∑' m : ℕ, ‖a m‖ * p k (b m) := by
      have h1 := KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := fun m k ↦ p k (b m)) (p := 1)
        le_rfl k (invLM a)
      simp only [Real.rpow_one, one_div_one] at h1
      exact h1
    have hsem_s : KotheSeqSpace.seminorm 𝕜 _root_.rapidlyDecreasingMatrix 1 N a =
        ∑' m : ℕ, ‖a m‖ * ((m : ℝ) + 1) ^ N := by
      simpa only [Real.rpow_one, one_div_one, _root_.rapidlyDecreasingMatrix_apply] using
        KotheSeqSpace.seminorm_eq_tsum (𝕜 := 𝕜) (A := _root_.rapidlyDecreasingMatrix)
          (p := 1) le_rfl N a
    rw [hsem_p, hsem_s, ← tsum_mul_left]
    have hsum_p : Summable (fun m : ℕ ↦ ‖a m‖ * p k (b m)) := by
      have h1 := (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp (invLM a).mem k
      simp only [Real.rpow_one] at h1
      exact h1
    have hsum_s : Summable (fun m : ℕ ↦ ‖a m‖ * ((m : ℝ) + 1) ^ N) := by
      simpa only [Real.rpow_one, _root_.rapidlyDecreasingMatrix_apply] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem N
    refine hsum_p.tsum_le_tsum (fun m ↦ ?_) (hsum_s.mul_left _)
    calc ‖a m‖ * p k (b m)
        ≤ ‖a m‖ * (C * ((m : ℝ) + 1) ^ N) :=
          mul_le_mul_of_nonneg_left (hup m) (norm_nonneg _)
      _ = C * (‖a m‖ * ((m : ℝ) + 1) ^ N) := by ring
  let eId : KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1 ≃L[𝕜]
      KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1 :=
    { toLinearMap := idLM
      invFun := invLM
      left_inv := fun _ ↦ KotheSeqSpace.ext_of_forall fun _ ↦ rfl
      right_inv := fun _ ↦ KotheSeqSpace.ext_of_forall fun _ ↦ rfl
      continuous_toFun := hid_cont
      continuous_invFun := hinv_cont }
  exact (b.kotheSeqSpaceEquiv hb hp hp_mono).trans eId

@[simp, grind =]
theorem equivRapidlyDecreasing_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute)
    (hupper : ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m : ℕ, q (b m) ≤ C * ((m : ℝ) + 1) ^ N)
    (hlower : ∀ k : ℕ, ∃ (q : Seminorm 𝕜 E), Continuous q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ C * q (b m))
    (u : E) (m : ℕ) :
    (b.equivRapidlyDecreasing hb hupper hlower u) m = b.coord m u := rfl

/-- Specialization of `equivRapidlyDecreasing` to nuclear Fréchet spaces: every nuclear Fréchet
space `E` with a Schauder basis `b` whose basis elements satisfy two-sided polynomial seminorm
growth bounds is linearly and topologically isomorphic to the space `s` of rapidly decreasing
sequences (absoluteness of `b` follows automatically from the Dynin–Mityagin theorem). -/
noncomputable def equivRapidlyDecreasingOfNuclear {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E)
    (hupper : ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m : ℕ, q (b m) ≤ C * ((m : ℝ) + 1) ^ N)
    (hlower : ∀ k : ℕ, ∃ (q : Seminorm 𝕜 E), Continuous q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ C * q (b m)) :
    let _ : KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
      validParams_rapidlyDecreasingMatrix
    E ≃L[𝕜] KotheSeqSpace 𝕜 _root_.rapidlyDecreasingMatrix 1 :=
  b.equivRapidlyDecreasing b.isAbsolute_of_isNuclearSpace_of_isFrechetSpace hupper hlower

@[simp, grind =]
theorem equivRapidlyDecreasingOfNuclear_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E)
    (hupper : ∀ q : Seminorm 𝕜 E, Continuous q →
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m : ℕ, q (b m) ≤ C * ((m : ℝ) + 1) ^ N)
    (hlower : ∀ k : ℕ, ∃ (q : Seminorm 𝕜 E), Continuous q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ C * q (b m))
    (u : E) (m : ℕ) :
    (b.equivRapidlyDecreasingOfNuclear hupper hlower u) m = b.coord m u := rfl

end RapidlyDecreasingCharacterization

/-! ### Complete intended-domain witness on the space `s` of rapidly decreasing sequences -/

section RapidlyDecreasingWitness

/-- Joint intended-domain witness on `s = KotheSeqSpace ℂ rapidlyDecreasingMatrix 1`:
the canonical Schauder basis of `s` is equicontinuous, unconditional, absolute, boundedly
complete, shrinking, and regular, yet not normalized (unbounded in the `k = 1` seminorm), and `s`
has a continuous norm and admits no continuous linear injection from `ℕ → ℂ`. -/
theorem rapidlyDecreasing_basis_properties :
    let _ : KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
      validParams_rapidlyDecreasingMatrix
    let b := kotheSeqSpace ℂ _root_.rapidlyDecreasingMatrix
    b.IsEquicontinuous ∧ b.IsUnconditional ∧ b.IsAbsolute ∧ b.IsBoundedlyComplete ∧
      b.IsShrinking ∧ b.IsRegular ∧ ¬ b.IsNormalized ∧
      HasContinuousNorm ℂ (KotheSeqSpace ℂ _root_.rapidlyDecreasingMatrix 1) ∧
      (¬ ∃ T : (ℕ → ℂ) →L[ℂ] KotheSeqSpace ℂ _root_.rapidlyDecreasingMatrix 1,
        Function.Injective T) := by
  let _ : KotheSeqSpace.ValidParams _root_.rapidlyDecreasingMatrix 1 :=
    validParams_rapidlyDecreasingMatrix
  let A := _root_.rapidlyDecreasingMatrix
  let b := kotheSeqSpace ℂ A
  have habs : b.IsAbsolute := isAbsolute_kotheSeqSpace
  have heq : b.IsEquicontinuous := isEquicontinuous_kotheSeqSpace
  have hunc : b.IsUnconditional := isUnconditional_kotheSeqSpace
  have hbc : b.IsBoundedlyComplete := isBoundedlyComplete_kotheSeqSpace
  have hreg : b.IsRegular := by
    rw [isRegular_iff_exists_seminorm]
    refine ⟨KotheSeqSpace.seminorm ℂ A 1 0,
      (KotheSeqSpace.withSeminorms ℂ A 1).continuous_seminorm 0, fun m ↦ ?_⟩
    simp [b, A, _root_.rapidlyDecreasingMatrix_apply]
  have hnotnorm : ¬ b.IsNormalized := by
    intro hnorm
    obtain ⟨M, hM⟩ :=
      (KotheSeqSpace.withSeminorms ℂ A 1).isVonNBounded_iff_seminorm_bddAbove.mp hnorm.2 1
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have hle : KotheSeqSpace.seminorm ℂ A 1 1 (b m) ≤ M := hM ⟨b m, ⟨m, rfl⟩, rfl⟩
    simp only [b, kotheSeqSpace_apply, KotheSeqSpace.seminorm_single, norm_one, one_mul,
      A, _root_.rapidlyDecreasingMatrix_apply, pow_one] at hle
    linarith
  have hshrink : b.IsShrinking := by
    intro φ
    rw [← tendsto_sub_nhds_zero_iff]
    refine (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := ℂ)
      (E := KotheSeqSpace ℂ A 1) (F := ℂ)).tendsto_right_iff.mpr ?_
    rintro ⟨B, V⟩ ⟨hB, hV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨s₀, C, -, hφ_le⟩ := Seminorm.bound_of_continuous
      (KotheSeqSpace.withSeminorms ℂ A 1) ((normSeminorm ℂ ℂ).comp φ.toLinearMap) φ.continuous.norm
    let k : ℕ := s₀.sup id
    have hφ_k : ∀ x : KotheSeqSpace ℂ A 1,
        ‖φ x‖ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ A 1 k x := fun x ↦ by
      have hsup : (s₀.sup (KotheSeqSpace.seminorm ℂ A 1)) x ≤ KotheSeqSpace.seminorm ℂ A 1 k x :=
        Finset.sup_le (fun i hi ↦
          KotheSeqSpace.monotone_seminorm (𝕜 := ℂ) (A := A) (p := 1)
            (Finset.le_sup (f := id) hi)) x
      exact (hφ_le x).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
    obtain ⟨M, hM⟩ :=
      (KotheSeqSpace.withSeminorms ℂ A 1).isVonNBounded_iff_seminorm_bddAbove.mp hB (k + 1)
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C : ℝ) * max M 0 / ε)
    refine eventually_atTop.mpr ⟨N₀, fun N hN x hxB ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hdiff : (∑ m ∈ Finset.range N, φ (b m) • b.coord m - φ) x =
        -φ (x - b.proj N x) := by
      have hsum : (∑ m ∈ Finset.range N, φ (b m) • b.coord m) x = φ (b.proj N x) := by
        rw [← b.comp_proj_eq_sum φ N]; rfl
      change (∑ m ∈ Finset.range N, φ (b m) • b.coord m) x - φ x = _
      rw [hsum, map_sub, neg_sub]
    rw [hdiff, norm_neg]
    have htail_le : KotheSeqSpace.seminorm ℂ A 1 k (x - b.proj N x) ≤
        ((N : ℝ) + 1)⁻¹ * KotheSeqSpace.seminorm ℂ A 1 (k + 1) x := by
      have hsem_tail := KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ) (A := A) (p := 1) le_rfl k
        (x - b.proj N x)
      have hsem_x := KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ) (A := A) (p := 1) le_rfl (k + 1) x
      simp only [Real.rpow_one, one_div_one] at hsem_tail hsem_x
      rw [hsem_tail, hsem_x, ← tsum_mul_left]
      have hsum_tail : Summable (fun m : ℕ ↦ ‖(x - b.proj N x) m‖ * A m k) := by
        simpa only [Real.rpow_one] using
          (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp (x - b.proj N x).mem k
      have hsum_x : Summable (fun m : ℕ ↦ ‖x m‖ * A m (k + 1)) := by
        simpa only [Real.rpow_one] using
          (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp x.mem (k + 1)
      refine hsum_tail.tsum_le_tsum (fun m ↦ ?_) (hsum_x.mul_left _)
      have hcoord : (x - b.proj N x) m = if m < N then 0 else x m := by
        rw [KotheSeqSpace.coe_sub, b.proj_apply, KotheSeqSpace.coe_sum]
        have hterm : ∀ j ∈ Finset.range N, (b.coord j x • b j) m = if j = m then x m else 0 :=
          fun j _ ↦ by
            rw [KotheSeqSpace.coe_smul, kotheSeqSpace_coord, KotheSeqSpace.coordCLM_apply,
              kotheSeqSpace_apply, KotheSeqSpace.single_apply, smul_eq_mul]
            by_cases hjm : j = m
            · subst hjm; simp
            · simp [hjm, Ne.symm hjm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hmN : m < N
        · simp [hmN]
        · simp [hmN]
      rw [hcoord]
      split_ifs with hmN
      · rw [norm_zero, zero_mul]
        exact mul_nonneg (inv_nonneg.mpr (by positivity))
          (mul_nonneg (norm_nonneg _)
            (_root_.isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos m (k + 1)).le)
      · push Not at hmN
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hle_m : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmN 1
        simp only [A, _root_.rapidlyDecreasingMatrix_apply, pow_succ]
        have hratio : (1 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) := by
          rw [inv_mul_eq_div, one_le_div hN1_pos]
          exact hle_m
        calc ‖x m‖ * ((m : ℝ) + 1) ^ k
            = 1 * (‖x m‖ * ((m : ℝ) + 1) ^ k) := (one_mul _).symm
          _ ≤ (((N : ℝ) + 1)⁻¹ * ((m : ℝ) + 1)) * (‖x m‖ * ((m : ℝ) + 1) ^ k) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = ((N : ℝ) + 1)⁻¹ * (‖x m‖ * (((m : ℝ) + 1) ^ k * ((m : ℝ) + 1))) := by ring
    have hBx : KotheSeqSpace.seminorm ℂ A 1 (k + 1) x ≤ max M 0 :=
      (hM (mem_image_of_mem _ hxB)).trans (le_max_left M 0)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN_gt : (C : ℝ) * max M 0 / ε < (N : ℝ) + 1 :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    calc ‖φ (x - b.proj N x)‖
        ≤ (C : ℝ) * KotheSeqSpace.seminorm ℂ A 1 k (x - b.proj N x) := hφ_k _
      _ ≤ (C : ℝ) * (((N : ℝ) + 1)⁻¹ * KotheSeqSpace.seminorm ℂ A 1 (k + 1) x) :=
          mul_le_mul_of_nonneg_left htail_le C.coe_nonneg
      _ ≤ (C : ℝ) * (((N : ℝ) + 1)⁻¹ * max M 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hBx (inv_nonneg.mpr hN_pos.le)) C.coe_nonneg
      _ = (C : ℝ) * max M 0 / ((N : ℝ) + 1) := by ring
      _ < ε := (div_lt_iff₀ hN_pos).mpr (by
          have h1 := (div_lt_iff₀ hε).mp hN_gt
          linarith)
  have hnorm_and_no_pi := b.hasContinuousNorm_and_no_nat_pi_of_isRegular_of_isFrechetSpace hreg
  exact ⟨heq, hunc, habs, hbc, hshrink, hreg, hnotnorm, hnorm_and_no_pi.1, hnorm_and_no_pi.2.1⟩

end RapidlyDecreasingWitness

end SchauderBasis

end LocallyConvex
