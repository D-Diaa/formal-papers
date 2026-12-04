/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
public import PaperLib.RepresentationTheory.BanachPropertyT.ShiftFF
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Block Subgroups, Commutator Triviality, and Mautner Propagation for `SL(N, 𝕜)`

This module establishes (under standard Lean axioms) the commutator triviality, Mautner
horospherical propagation, explicit five-element quantitative Kazhdan spectral gap, Banach
property `(T)`, and continuous first-cohomology vanishing for `Matrix.SpecialLinearGroup (Fin N) 𝕜`
uniformly over `[RCLike 𝕜]` (`𝕜 = ℝ` and `𝕜 = ℂ`).

## Main declarations

- `realEmbed`, `realEmbed_apply`: continuous real-entry embedding `SL(n, ℝ) →* SL(n, 𝕜)`.
- `kazhdanSet`: explicit five-element real subset `{u, v, d₁, d₂, d₃}` of `SL(N, 𝕜)` (`3 ≤ N`).
- `hom_trivial_sl`: commutator triviality of homomorphisms `SL(N, 𝕜) →* Multiplicative V` (`3 ≤ N`).
- `mautner_root_bot`: unitary Mautner propagation from the real root plane `ℝ²` to `SL(N, 𝕜)`
  (`3 ≤ N`).
- `kazhdan_set_gap`: explicit five-element Kazhdan spectral gap `‖v‖ ≤ 60 * M` (`3 ≤ N`) via
  `TauCeti.bochnerMeasure` and a three-cone slope partition on `EuclideanSpace ℝ (Fin 2)`.
- `banach_prop_sl`: `BanachPropertyT.HasBanachPropertyT (SL(N, 𝕜)) W` on real Hilbert spaces
  (`3 ≤ N`).
- `first_vanish_sl`: full `firstVanish` component of `HasFactorVanish (SL(N, 𝕜))` (`5 ≤ N`),
  combining `kazhdan_set_gap` with the de Laat–Mimura–de la Salle shift theorem.
- `ground_kazhdan_gap`: concrete `[Nontrivial]` witness on `SL(3, ℝ)` and `SL(3, ℂ)`.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped InnerProductSpace Matrix MatrixGroups

namespace PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot

open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology

/-! ### 1. Real-Entry Embedding, Block Subgroups, and Commutator Triviality -/

/-- Canonical entrywise inclusion `SL(n, ℝ) →* SL(n, 𝕜)` for `[RCLike 𝕜]`
(`\label{def:gs-mbr-embed}`). -/
@[expose]
def realEmbed {𝕜 : Type} [RCLike 𝕜] {n : ℕ} :
    Matrix.SpecialLinearGroup (Fin n) ℝ →* Matrix.SpecialLinearGroup (Fin n) 𝕜 :=
  Matrix.SpecialLinearGroup.map (algebraMap ℝ 𝕜)

/-- Entrywise evaluation of `realEmbed` (`\label{def:gs-mbr-embed}`). -/
@[scoped simp]
theorem realEmbed_apply {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) ℝ) (i j : Fin n) :
    (realEmbed (𝕜 := 𝕜) g : Matrix (Fin n) (Fin n) 𝕜) i j = algebraMap ℝ 𝕜 (g.1 i j) :=
  rfl

private theorem continuous_realEmbed {𝕜 : Type} [RCLike 𝕜] {n : ℕ} :
    Continuous (realEmbed (𝕜 := 𝕜) (n := n)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hcoord : Continuous fun g : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ g.1 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact RCLike.continuous_ofReal.comp hcoord

private theorem continuous_transvection_sl {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    Continuous (Matrix.SpecialLinearGroup.transvection hij :
      𝕜 → Matrix.SpecialLinearGroup (Fin n) 𝕜) := by
  refine continuous_induced_rng.mpr (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
  change Continuous fun c : 𝕜 ↦ ((1 : Matrix (Fin n) (Fin n) 𝕜) + Matrix.single i j c) a b
  by_cases hab : a = i ∧ b = j
  · rw [hab.1, hab.2]
    simp only [Matrix.add_apply, Matrix.single_apply_same]
    exact continuous_const.add continuous_id
  · have hconst : (fun c : 𝕜 ↦ ((1 : Matrix (Fin n) (Fin n) 𝕜) + Matrix.single i j c) a b) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) a b := funext fun c ↦ by
      simp only [Matrix.add_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hab ⟨h.1.symm, h.2.symm⟩)
      · exact add_zero _
    rw [hconst]
    exact continuous_const

/-- Commutator triviality of homomorphisms from `SL(N, 𝕜)` (`3 ≤ N`) into any abelian
`Multiplicative V` (`\label{prop:gs-mbr-hom}`). -/
theorem hom_trivial_sl {𝕜 : Type} [Field 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {V : Type} [AddCommGroup V]
    (φ : Matrix.SpecialLinearGroup (Fin N) 𝕜 →* Multiplicative V)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    φ g = 1 := by
  have htr : ∀ (i j : Fin N) (hij : i ≠ j) (t : 𝕜),
      φ (Matrix.SpecialLinearGroup.transvection hij t) = 1 := fun i j hij t ↦ by
    have hex : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
      have hcard : ({i, j} : Finset (Fin N)).card < Fintype.card (Fin N) := by
        calc ({i, j} : Finset (Fin N)).card
            ≤ 2 := Finset.card_le_two
          _ < N := by omega
          _ = Fintype.card (Fin N) := (Fintype.card_fin N).symm
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨k, fun h ↦ hk (by
          rw [h]
          exact Finset.mem_insert_self i {j}),
        fun h ↦ hk (by
          rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
    obtain ⟨k, hki, hkj⟩ := hex
    have hcomm :=
      Matrix.SpecialLinearGroup.commutatorElement_transvection hki.symm hkj hij (1 : 𝕜) t
    rw [one_mul] at hcomm
    rw [← hcomm, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_right_comm (φ _), mul_inv_cancel, one_mul, mul_inv_cancel]
  have hBG := BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroupRing_of_field N (K := 𝕜)
  obtain ⟨m, idx, hprod⟩ := (BanachPropertyT.isBoundedlyGeneratedBy_iff _).mp hBG
  obtain ⟨f, hf_mem, rfl⟩ := hprod g
  rw [map_list_prod]
  refine List.prod_eq_one fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨t, ht⟩ := BanachPropertyT.mem_elementarySubgroupRing_iff.mp (hf_mem p)
  rw [← ht]
  exact htr (idx p).1.1 (idx p).1.2 (idx p).2 t

/-- Upper-left `2 × 2` block embedding of a real `2 × 2` matrix into `N × N` matrices
(`\label{def:gs-mbr-block}`). -/
@[expose]
def blockMatrix {N : ℕ} (g : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then g ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

/-- The block embedding sends the `2 × 2` identity matrix to the `N × N` identity matrix
(`\label{def:gs-mbr-block}`). -/
theorem blockMatrix_one {N : ℕ} :
    blockMatrix (N := N) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  simp only [blockMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (⟨i.1, hi⟩ : Fin 2) ≠ ⟨j.1, hj⟩ := fun h ↦
          hij (Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

/-- The block embedding is multiplicative (`\label{def:gs-mbr-block}`). -/
theorem blockMatrix_mul {N : ℕ} (hN : 3 ≤ N) (g h : Matrix (Fin 2) (Fin 2) ℝ) :
    blockMatrix (N := N) (g * h) = blockMatrix (N := N) g * blockMatrix (N := N) h := by
  ext i j
  simp only [Matrix.mul_apply, blockMatrix, Matrix.of_apply]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte]
      let p0 : Fin N := ⟨0, by omega⟩
      let p1 : Fin N := ⟨1, by omega⟩
      have hne : p0 ≠ p1 := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [p0, p1] at hv
      have hrest : ∀ k : Fin N, k ∉ ({p0, p1} : Finset (Fin N)) →
          (if hk : k.1 < 2 then g ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
            (if hk : k.1 < 2 then h ⟨k.1, hk⟩ ⟨j.1, hj⟩ else if k = j then 1 else 0) = 0 := by
        intro k hk
        have hk2 : ¬ k.1 < 2 := fun hlt ↦ by
          have hor : k.1 = 0 ∨ k.1 = 1 := by omega
          rcases hor with h0 | h1
          · exact hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
          · exact hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1))))
        simp [hk2]
      rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin N)))
        (fun k _ hk ↦ hrest k hk),
        Finset.sum_pair hne, Fin.sum_univ_two]
      simp [p0, p1]
    · simp only [hi, hj, ↓reduceDIte]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hk : k.1 < 2
      · simp [hk]
      · simp [hk]
  · simp only [hi, ↓reduceDIte]
    have hsum : ∑ k : Fin N, (if i = k then (1 : ℝ) else 0) *
        (if hk : k.1 < 2 then if hj : j.1 < 2 then h ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0
          else if k = j then 1 else 0) =
        if hk : i.1 < 2 then if hj : j.1 < 2 then h ⟨i.1, hk⟩ ⟨j.1, hj⟩ else 0
        else if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hsum]
    simp [hi]

private theorem blockMatrix_upper {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    blockMatrix (N := N) (Dynamics.sl2UpperHorocycle s).1 =
      (Matrix.SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin N))
        (j := (⟨1, by omega⟩ : Fin N)) (by simp) s).1 := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  ext i j
  simp only [blockMatrix, Matrix.of_apply, Dynamics.sl2UpperHorocycle_apply,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte]
      have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hi01 with hi0 | hi1
      · rcases hj01 with hj0 | hj1
        · have hi' : i = p0 := Fin.ext hi0
          have hj' : j = p0 := Fin.ext hj0
          simp [hi', hj', p0]
        · have hi' : i = p0 := Fin.ext hi0
          have hj' : j = p1 := Fin.ext hj1
          simp [hi', hj', p0, p1]
      · rcases hj01 with hj0 | hj1
        · have hi' : i = p1 := Fin.ext hi1
          have hj' : j = p0 := Fin.ext hj0
          simp [hi', hj', p0, p1]
        · have hi' : i = p1 := Fin.ext hi1
          have hj' : j = p1 := Fin.ext hj1
          simp [hi', hj', p1]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hj1 : (⟨1, by omega⟩ : Fin N) ≠ j := fun h ↦ hj (h ▸ by norm_num)
      simp [hi, hj, hij, hj1]
  · have hi0 : (⟨0, by omega⟩ : Fin N) ≠ i := fun h ↦ hi (h ▸ by norm_num)
    simp [hi, hi0]

private theorem blockMatrix_lower {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    blockMatrix (N := N) (Dynamics.sl2LowerHorocycle s).1 =
      (Matrix.SpecialLinearGroup.transvection (i := (⟨1, by omega⟩ : Fin N))
        (j := (⟨0, by omega⟩ : Fin N)) (by simp) s).1 := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  ext i j
  simp only [blockMatrix, Matrix.of_apply, Dynamics.sl2LowerHorocycle_apply,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte]
      have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hi01 with hi0 | hi1
      · rcases hj01 with hj0 | hj1
        · have hi' : i = p0 := Fin.ext hi0
          have hj' : j = p0 := Fin.ext hj0
          simp [hi', hj', p0]
        · have hi' : i = p0 := Fin.ext hi0
          have hj' : j = p1 := Fin.ext hj1
          simp [hi', hj', p0, p1]
      · rcases hj01 with hj0 | hj1
        · have hi' : i = p1 := Fin.ext hi1
          have hj' : j = p0 := Fin.ext hj0
          simp [hi', hj', p0, p1]
        · have hi' : i = p1 := Fin.ext hi1
          have hj' : j = p1 := Fin.ext hj1
          simp [hi', hj', p1]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hj0 : (⟨0, by omega⟩ : Fin N) ≠ j := fun h ↦ hj (h ▸ by norm_num)
      simp [hi, hj, hij, hj0]
  · have hi1 : (⟨1, by omega⟩ : Fin N) ≠ i := fun h ↦ hi (h ▸ by norm_num)
    simp [hi, hi1]

/-- The upper-left `2 × 2` block embedding preserves determinant one
(`\label{def:gs-mbr-block}`). -/
theorem det_blockMatrix {N : ℕ} (hN : 3 ≤ N) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (blockMatrix (N := N) g.1).det = 1 := by
  let hSG : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    { carrier := { x | (blockMatrix (N := N) x.1).det = 1 }
      one_mem' := by
        change (blockMatrix (N := N) (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
        rw [blockMatrix_one, Matrix.det_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change (blockMatrix (N := N) (a.1 * b.1)).det = 1
        rw [blockMatrix_mul hN, Matrix.det_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change (blockMatrix (N := N) a⁻¹.1).det = 1
        have h1 : (blockMatrix (N := N) a.1 * blockMatrix (N := N) a⁻¹.1).det = 1 := by
          rw [← blockMatrix_mul hN, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, blockMatrix_one, Matrix.det_one]
        rw [Matrix.det_mul, ha, one_mul] at h1
        exact h1 }
  have htop : hSG = ⊤ := by
    rw [eq_top_iff, ← Dynamics.closure_range_sl2Horocycles_eq_top, Subgroup.closure_le]
    rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · change (blockMatrix (N := N) (Dynamics.sl2UpperHorocycle s).1).det = 1
      rw [blockMatrix_upper hN s]
      exact (Matrix.SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin N))
        (j := (⟨1, by omega⟩ : Fin N)) (by simp) s).2
    · change (blockMatrix (N := N) (Dynamics.sl2LowerHorocycle s).1).det = 1
      rw [blockMatrix_lower hN s]
      exact (Matrix.SpecialLinearGroup.transvection (i := (⟨1, by omega⟩ : Fin N))
        (j := (⟨0, by omega⟩ : Fin N)) (by simp) s).2
  have hg : g ∈ hSG := by
    rw [htop]
    trivial
  exact hg

/-- Upper-left `SL(2, ℝ)` block embedding into `SL(N, 𝕜)` for `3 ≤ N`
(`\label{def:gs-mbr-block}`). -/
@[expose]
def blockSL {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  (realEmbed (𝕜 := 𝕜)).comp
    { toFun := fun g ↦ ⟨blockMatrix g.1, det_blockMatrix hN g⟩
      map_one' := Subtype.ext blockMatrix_one
      map_mul' := fun a b ↦ Subtype.ext (blockMatrix_mul hN a.1 b.1) }

theorem continuous_blockSL {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Continuous (blockSL (𝕜 := 𝕜) hN) := by
  refine continuous_realEmbed.comp (continuous_induced_rng.mpr (continuous_pi fun i ↦
    continuous_pi fun j ↦ ?_))
  change Continuous fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ blockMatrix (N := N) g.1 i j
  dsimp only [blockMatrix, Matrix.of_apply]
  by_cases hi : i.1 < 2
  · by_cases hj : j.1 < 2
    · simp only [hi, hj, ↓reduceDIte]
      exact (continuous_apply (⟨j.1, hj⟩ : Fin 2)).comp
        ((continuous_apply (⟨i.1, hi⟩ : Fin 2)).comp continuous_subtype_val)
    · simp only [hi, hj, ↓reduceDIte]
      exact continuous_const
  · simp only [hi, ↓reduceDIte]
    exact continuous_const

/-- Abelian unipotent vector embedding `ℝ² → SL(N, 𝕜)` into column `2` (`3 ≤ N`)
(`\label{def:gs-mbr-block}`). -/
@[expose]
def transVec {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  Matrix.SpecialLinearGroup.transvection (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp)
      (algebraMap ℝ 𝕜 (x 0)) *
    Matrix.SpecialLinearGroup.transvection (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp)
      (algebraMap ℝ 𝕜 (x 1))

theorem continuous_transVec {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Continuous (transVec (𝕜 := 𝕜) hN) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ algebraMap ℝ 𝕜 (x 0) :=
    RCLike.continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ algebraMap ℝ 𝕜 (x 1) :=
    RCLike.continuous_ofReal.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous)
  exact ((continuous_transvection_sl _).comp hc0).mul ((continuous_transvection_sl _).comp hc1)

private theorem transVec_apply {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin N) :
    (transVec (𝕜 := 𝕜) hN x).1 i j =
      (1 : Matrix (Fin N) (Fin N) 𝕜) i j +
        (if i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 0) else 0) +
        (if i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 1) else 0) := by
  have hsingle : Matrix.single (⟨0, by omega⟩ : Fin N) (⟨2, by omega⟩ : Fin N)
      (algebraMap ℝ 𝕜 (x 0)) *
      Matrix.single (⟨1, by omega⟩ : Fin N) (⟨2, by omega⟩ : Fin N) (algebraMap ℝ 𝕜 (x 1)) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = ⟨1, by omega⟩
    · subst hk
      have hne : (⟨2, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
      simp [hne]
    · simp [Ne.symm hk]
  have hmat : (transVec (𝕜 := 𝕜) hN x).1 =
      (1 : Matrix (Fin N) (Fin N) 𝕜) +
        Matrix.single (⟨0, by omega⟩ : Fin N) (⟨2, by omega⟩ : Fin N) (algebraMap ℝ 𝕜 (x 0)) +
        Matrix.single (⟨1, by omega⟩ : Fin N) (⟨2, by omega⟩ : Fin N) (algebraMap ℝ 𝕜 (x 1)) := by
    dsimp only [transVec]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsingle, add_zero]
    abel
  rw [hmat]
  simp only [Matrix.add_apply, Matrix.single_apply]
  congr 1
  · congr 1
    by_cases h : i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1.symm, h'.2.symm⟩)
      · rfl
  · by_cases h : i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte]
      split_ifs with h'
      · exact False.elim (h ⟨h'.1.symm, h'.2.symm⟩)
      · rfl

theorem transVec_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    transVec (𝕜 := 𝕜) hN 0 = 1 := by
  ext i j
  rw [transVec_apply]
  simp

theorem transVec_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    transVec (𝕜 := 𝕜) hN (x + y) = transVec (𝕜 := 𝕜) hN x * transVec (𝕜 := 𝕜) hN y := by
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp
  have hcomm2 := Matrix.SpecialLinearGroup.commute_transvection h02 h12 h12.symm h02.symm
    (algebraMap ℝ 𝕜 (y 0)) (algebraMap ℝ 𝕜 (x 1))
  dsimp only [transVec]
  simp only [PiLp.add_apply, map_add]
  rw [Matrix.SpecialLinearGroup.transvection_add, Matrix.SpecialLinearGroup.transvection_add]
  calc Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (x 0)) *
          Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (y 0)) *
          (Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (x 1)) *
            Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (y 1)))
      = Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (x 0)) *
          (Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (y 0)) *
            Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (x 1))) *
          Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (y 1)) := by group
    _ = Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (x 0)) *
          (Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (x 1)) *
            Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (y 0))) *
          Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (y 1)) := by
          rw [hcomm2.eq]
    _ = (Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (x 0)) *
          Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (x 1))) *
          (Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (y 0)) *
            Matrix.SpecialLinearGroup.transvection h12 (algebraMap ℝ 𝕜 (y 1))) := by group

theorem transVec_neg {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    transVec (𝕜 := 𝕜) hN (-x) = (transVec (𝕜 := 𝕜) hN x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← transVec_add, neg_add_cancel, transVec_zero]

/-- Continuous linear action of a `2 × 2` real matrix on `EuclideanSpace ℝ (Fin 2)`
(`\label{def:gs-mbr-block}`). -/
@[expose]
def matAct (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M.mulVec x.ofLp)
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

@[scoped simp]
theorem matAct_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    matAct M x i = ∑ j : Fin 2, M i j * x j :=
  rfl

theorem matAct_adjoint (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ContinuousLinearMap.adjoint (matAct M) = matAct Mᵀ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    matAct_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem block_conj_trans {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (blockSL (𝕜 := 𝕜) hN g)⁻¹ * transVec (𝕜 := 𝕜) hN x * blockSL (𝕜 := 𝕜) hN g =
      transVec (𝕜 := 𝕜) hN (matAct g⁻¹.1 x) := by
  have hmul : transVec (𝕜 := 𝕜) hN x * blockSL (𝕜 := 𝕜) hN g =
      blockSL (𝕜 := 𝕜) hN g * transVec (𝕜 := 𝕜) hN (matAct g⁻¹.1 x) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    have hblock : ∀ a b : Fin N, (blockSL (𝕜 := 𝕜) hN g).1 a b =
        algebraMap ℝ 𝕜 (blockMatrix (N := N) g.1 a b) := fun _ _ ↦ rfl
    have hleft : ∑ k : Fin N, (transVec (𝕜 := 𝕜) hN x).1 i k * (blockSL (𝕜 := 𝕜) hN g).1 k j =
        (blockSL (𝕜 := 𝕜) hN g).1 i j +
          (if i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 0) else 0) +
          (if i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 1) else 0) := by
      simp_rw [transVec_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin N, (1 : Matrix (Fin N) (Fin N) 𝕜) i k *
          (blockSL (𝕜 := 𝕜) hN g).1 k j = (blockSL (𝕜 := 𝕜) hN g).1 i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [hki.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have h2 : ∑ k : Fin N,
          (if i = ⟨0, by omega⟩ ∧ k = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 0) else 0) *
            (blockSL (𝕜 := 𝕜) hN g).1 k j =
          if i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 0) else 0 := by
        rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin N)]
        · rw [hblock]
          simp only [blockMatrix, Matrix.of_apply, lt_self_iff_false, ↓reduceDIte]
          by_cases hi0 : i = ⟨0, by omega⟩
          · by_cases hj2 : j = ⟨2, by omega⟩
            · simp [hi0, hj2]
            · simp [hi0, hj2, Ne.symm hj2]
          · simp [hi0]
        · intro k _ hk
          simp [hk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have h3 : ∑ k : Fin N,
          (if i = ⟨1, by omega⟩ ∧ k = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 1) else 0) *
            (blockSL (𝕜 := 𝕜) hN g).1 k j =
          if i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (x 1) else 0 := by
        rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin N)]
        · rw [hblock]
          simp only [blockMatrix, Matrix.of_apply, lt_self_iff_false, ↓reduceDIte]
          by_cases hi1 : i = ⟨1, by omega⟩
          · by_cases hj2 : j = ⟨2, by omega⟩
            · simp [hi1, hj2]
            · simp [hi1, hj2, Ne.symm hj2]
          · simp [hi1]
        · intro k _ hk
          simp [hk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2, h3]
    have hright : ∑ k : Fin N, (blockSL (𝕜 := 𝕜) hN g).1 i k *
        (transVec (𝕜 := 𝕜) hN (matAct g⁻¹.1 x)).1 k j =
        (blockSL (𝕜 := 𝕜) hN g).1 i j +
          (if j = ⟨2, by omega⟩ then
            (blockSL (𝕜 := 𝕜) hN g).1 i ⟨0, by omega⟩ * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 0) +
            (blockSL (𝕜 := 𝕜) hN g).1 i ⟨1, by omega⟩ * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 1)
          else 0) := by
      simp_rw [transVec_apply, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin N, (blockSL (𝕜 := 𝕜) hN g).1 i k *
          (1 : Matrix (Fin N) (Fin N) 𝕜) k j = (blockSL (𝕜 := 𝕜) hN g).1 i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have h2 : ∑ k : Fin N, (blockSL (𝕜 := 𝕜) hN g).1 i k *
          (if k = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩ then
            algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 0) else 0) =
          if j = ⟨2, by omega⟩ then
            (blockSL (𝕜 := 𝕜) hN g).1 i ⟨0, by omega⟩ * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 0)
          else 0 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
        · by_cases hj2 : j = ⟨2, by omega⟩
          · simp [hj2]
          · simp [hj2]
        · intro k _ hk
          simp [hk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have h3 : ∑ k : Fin N, (blockSL (𝕜 := 𝕜) hN g).1 i k *
          (if k = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩ then
            algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 1) else 0) =
          if j = ⟨2, by omega⟩ then
            (blockSL (𝕜 := 𝕜) hN g).1 i ⟨1, by omega⟩ * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 1)
          else 0 := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin N)]
        · by_cases hj2 : j = ⟨2, by omega⟩
          · simp [hj2]
          · simp [hj2]
        · intro k _ hk
          simp [hk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2, h3]
      by_cases hj2 : j = ⟨2, by omega⟩
      · simp [hj2, add_assoc]
      · simp [hj2]
    rw [hleft, hright, add_assoc]
    congr 1
    by_cases hj2 : j = ⟨2, by omega⟩
    · subst hj2
      simp only [↓reduceIte, hblock, blockMatrix, Matrix.of_apply]
      by_cases hi : i.1 < 2
      · have hmul_id : (g.1 * g⁻¹.1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        have hvec : g.1.mulVec (g⁻¹.1.mulVec x.ofLp) = x.ofLp := by
          rw [Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec]
        have hval := congrFun hvec ⟨i.1, hi⟩
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hval
        have hrhs_eq : algebraMap ℝ 𝕜 (g.1 ⟨i.1, hi⟩ 0) * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 0) +
            algebraMap ℝ 𝕜 (g.1 ⟨i.1, hi⟩ 1) * algebraMap ℝ 𝕜 (matAct g⁻¹.1 x 1) =
            algebraMap ℝ 𝕜 (x ⟨i.1, hi⟩) := by
          rw [← map_mul, ← map_mul, ← map_add]
          simp only [matAct_apply, Fin.sum_univ_two]
          exact congrArg (algebraMap ℝ 𝕜) hval
        simp only [hi, show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ↓reduceDIte]
        have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hi01 with hi0 | hi1
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hx0 : x ⟨i.1, hi⟩ = x 0 := by simp [hi0]
          rw [← hx0, ← hrhs_eq]
          simp [hi']
        · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
          have hx1 : x ⟨i.1, hi⟩ = x 1 := by simp [hi1]
          rw [← hx1, ← hrhs_eq]
          simp [hi']
      · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (h ▸ by norm_num)
        have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi (h ▸ by norm_num)
        simp [hi, hi0, hi1]
    · simp [hj2]
  rw [mul_assoc, hmul, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ### 2. Explicit Five-Element Kazhdan Set and Unitary Mautner Propagation -/

/-- Unit upper unipotent element in `SL(2, ℝ)` (`\label{def:gs-mbr-set}`). -/
@[expose]
def slTwoU : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Dynamics.sl2UpperHorocycle 1

/-- Unit lower unipotent element in `SL(2, ℝ)` (`\label{def:gs-mbr-set}`). -/
@[expose]
def slTwoV : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Dynamics.sl2LowerHorocycle 1

/-- Dyadic diagonal element `diag(4^k, 4^{-k})` in `SL(2, ℝ)` (`\label{def:gs-mbr-set}`). -/
@[expose]
def slTwoDiag (k : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (4 : ℝ) ^ k
      else if i = 1 ∧ j = 1 then ((4 : ℝ) ^ k)⁻¹
      else 0, by
    rw [Matrix.det_fin_two]
    have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    simp [h4]⟩

/-- Explicit five-element real Kazhdan generating set `{u, v, d₁, d₂, d₃}` in `SL(N, 𝕜)` (`3 ≤ N`)
(`\label{def:gs-mbr-set}`). -/
@[expose]
def kazhdanSet {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Finset (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
  { blockSL hN slTwoU, blockSL hN slTwoV, blockSL hN (slTwoDiag 1),
    blockSL hN (slTwoDiag 2), blockSL hN (slTwoDiag 3) }

/-- Explicit membership list of `kazhdanSet` (`\label{def:gs-mbr-set}`). -/
@[scoped simp]
theorem mem_kazhdanSet {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    g ∈ kazhdanSet hN ↔
      g = blockSL hN slTwoU ∨ g = blockSL hN slTwoV ∨ g = blockSL hN (slTwoDiag 1) ∨
        g = blockSL hN (slTwoDiag 2) ∨ g = blockSL hN (slTwoDiag 3) := by
  simp only [kazhdanSet, Finset.mem_insert, Finset.mem_singleton]

private def swapZeroTwo {N : ℕ} (hN : 3 ≤ N) : Equiv.Perm (Fin N) :=
  Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩

private def swapMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  ⟨((swapZeroTwo hN).toPEquiv.toMatrix : Matrix (Fin N) (Fin N) 𝕜) *
      Matrix.diagonal (fun i : Fin N ↦ if i = ⟨0, by omega⟩ then (-1 : 𝕜) else 1), by
    have hperm : ((swapZeroTwo hN).toPEquiv.toMatrix : Matrix (Fin N) (Fin N) 𝕜).det = -1 := by
      rw [Matrix.det_permutation]
      have hne : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp
      simp [swapZeroTwo, Equiv.Perm.sign_swap hne]
    rw [Matrix.det_mul, hperm, Matrix.det_diagonal,
      Finset.prod_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin N)]
    simp⟩

private theorem swapMat_entry {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) (a b : Fin N) :
    (swapMat (𝕜 := 𝕜) hN).1 a b =
      if b = swapZeroTwo hN a then (if b = ⟨0, by omega⟩ then (-1 : 𝕜) else 1) else 0 := by
  change (((swapZeroTwo hN).toPEquiv.toMatrix : Matrix (Fin N) (Fin N) 𝕜) *
    Matrix.diagonal (fun i : Fin N ↦ if i = ⟨0, by omega⟩ then (-1 : 𝕜) else 1)) a b = _
  simp only [Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  by_cases h : swapZeroTwo hN a = b
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem swapZeroTwo_invol {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    swapZeroTwo hN (swapZeroTwo hN a) = a :=
  Equiv.swap_apply_self _ _ a

private theorem swapZeroTwo_zero {N : ℕ} (hN : 3 ≤ N) :
    swapZeroTwo hN ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private theorem swapZeroTwo_one {N : ℕ} (hN : 3 ≤ N) :
    swapZeroTwo hN ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
  Equiv.swap_apply_left _ _

private theorem swapZeroTwo_two {N : ℕ} (hN : 3 ≤ N) :
    swapZeroTwo hN ⟨2, by omega⟩ = ⟨1, by omega⟩ :=
  Equiv.swap_apply_right _ _

private theorem swapZeroTwo_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    swapZeroTwo hN a = ⟨0, by omega⟩ ↔ a = ⟨0, by omega⟩ := by
  constructor
  · intro h
    have := congrArg (swapZeroTwo hN) h
    rw [swapZeroTwo_invol hN, swapZeroTwo_zero hN] at this
    exact this
  · intro h
    rw [h, swapZeroTwo_zero hN]

private theorem swapMat_inv {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    (swapMat (𝕜 := 𝕜) hN)⁻¹ = swapMat (𝕜 := 𝕜) hN := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply]
  simp_rw [swapMat_entry]
  rw [Finset.sum_eq_single (swapZeroTwo hN a)]
  · simp only [swapZeroTwo_invol hN, swapZeroTwo_eq_zero_iff]
    by_cases hab : b = a
    · subst hab
      by_cases hb0 : b = ⟨0, by omega⟩
      · simp [hb0]
      · simp [hb0]
    · simp [hab, Ne.symm hab]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private def embedZeroTwo {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  (MulAut.conj (swapMat (𝕜 := 𝕜) hN)).toMonoidHom.comp (blockSL (𝕜 := 𝕜) hN)

private theorem continuous_embedZeroTwo {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) :
    Continuous (embedZeroTwo (𝕜 := 𝕜) hN) :=
  ((continuous_const.mul continuous_id).mul continuous_const).comp (continuous_blockSL hN)

private theorem embedZeroTwo_upper {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    embedZeroTwo (𝕜 := 𝕜) hN (Dynamics.sl2UpperHorocycle s) =
      Matrix.SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin N))
        (j := (⟨2, by omega⟩ : Fin N)) (by simp) (algebraMap ℝ 𝕜 (-s)) := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  let p2 : Fin N := ⟨2, by omega⟩
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have hbl : blockSL (𝕜 := 𝕜) hN (Dynamics.sl2UpperHorocycle s) =
      Matrix.SpecialLinearGroup.transvection h01 (algebraMap ℝ 𝕜 s) := by
    apply Subtype.ext
    ext i j
    have h1 : (blockSL (𝕜 := 𝕜) hN (Dynamics.sl2UpperHorocycle s)).1 i j =
        algebraMap ℝ 𝕜 (blockMatrix (N := N) (Dynamics.sl2UpperHorocycle s).1 i j) := rfl
    rw [h1, blockMatrix_upper hN s]
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, map_add]
    congr 1
    · split_ifs
      · exact map_one _
      · exact map_zero _
    · split_ifs
      · rfl
      · exact map_zero _
  apply Subtype.ext
  dsimp only [embedZeroTwo, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [hbl, swapMat_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hsq : (swapMat (𝕜 := 𝕜) hN).1 * (swapMat (𝕜 := 𝕜) hN).1 = 1 := by
    have h1 : (swapMat (𝕜 := 𝕜) hN)⁻¹ * swapMat (𝕜 := 𝕜) hN = 1 := inv_mul_cancel _
    rw [swapMat_inv hN] at h1
    exact congrArg Subtype.val h1
  rw [hsq]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, swapMat_entry]
  rw [Finset.sum_eq_single p1]
  · rw [Finset.sum_eq_single p0]
    · have hs0 : swapZeroTwo hN p0 = p0 := swapZeroTwo_zero hN
      have hs1 : swapZeroTwo hN p1 = p2 := swapZeroTwo_one hN
      by_cases ha : a = p0
      · subst ha
        by_cases hb : b = p2
        · subst hb
          simp [p0, p1, p2, hs0, hs1, h02.symm, map_neg]
        · have hb' : b ≠ swapZeroTwo hN p1 := by rwa [hs1]
          simp [p0, p1, p2, hs0, hb', Ne.symm hb]
      · have ha' : p0 ≠ swapZeroTwo hN a := fun h ↦ ha (by
          have := congrArg (swapZeroTwo hN) h
          rw [hs0, swapZeroTwo_invol hN] at this
          exact this.symm)
        simp [p0, ha', Ne.symm ha]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem embedZeroTwo_geodesic_apply {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N) (t : ℝ)
    (i j : Fin N) :
    (embedZeroTwo (𝕜 := 𝕜) hN (Dynamics.sl2Geodesic t)).1 i j =
      if i = j then
        if i = ⟨0, by omega⟩ then algebraMap ℝ 𝕜 (Real.exp t)
        else if i = ⟨2, by omega⟩ then algebraMap ℝ 𝕜 (Real.exp (-t))
        else 1
      else 0 := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  let p2 : Fin N := ⟨2, by omega⟩
  dsimp only [embedZeroTwo, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hdiag : ∀ a b : Fin N, (blockSL (𝕜 := 𝕜) hN (Dynamics.sl2Geodesic t)).1 a b =
      if a = b then
        if a = p0 then algebraMap ℝ 𝕜 (Real.exp t)
        else if a = p1 then algebraMap ℝ 𝕜 (Real.exp (-t))
        else 1
      else 0 := fun a b ↦ by
    have h1 : (blockSL (𝕜 := 𝕜) hN (Dynamics.sl2Geodesic t)).1 a b =
        algebraMap ℝ 𝕜 (blockMatrix (N := N) (Dynamics.sl2Geodesic t).1 a b) := rfl
    rw [h1]
    simp only [blockMatrix, Matrix.of_apply, Dynamics.sl2Geodesic_apply]
    by_cases ha : a.1 < 2
    · by_cases hb : b.1 < 2
      · simp only [ha, hb, ↓reduceDIte]
        have ha01 : a.1 = 0 ∨ a.1 = 1 := by omega
        have hb01 : b.1 = 0 ∨ b.1 = 1 := by omega
        rcases ha01 with ha0 | ha1
        · rcases hb01 with hb0 | hb1
          · have ha' : a = p0 := Fin.ext ha0
            have hb' : b = p0 := Fin.ext hb0
            simp [ha', hb', p0]
          · have ha' : a = p0 := Fin.ext ha0
            have hb' : b = p1 := Fin.ext hb1
            simp [ha', hb', p0, p1]
        · rcases hb01 with hb0 | hb1
          · have ha' : a = p1 := Fin.ext ha1
            have hb' : b = p0 := Fin.ext hb0
            simp [ha', hb', p0, p1]
          · have ha' : a = p1 := Fin.ext ha1
            have hb' : b = p1 := Fin.ext hb1
            simp [ha', hb', p0, p1]
      · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [ha, hb, hab]
    · have ha0 : a ≠ p0 := fun h ↦ ha (h ▸ by simp [p0])
      have ha1 : a ≠ p1 := fun h ↦ ha (h ▸ by simp [p1])
      by_cases hab : a = b
      · subst hab
        simp [ha, ha0, ha1]
      · simp [ha, hab]
  rw [swapMat_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, swapMat_entry, hdiag]
  rw [Finset.sum_eq_single (swapZeroTwo hN i)]
  · rw [Finset.sum_eq_single (swapZeroTwo hN i)]
    · rw [swapZeroTwo_invol hN]
      by_cases hij : i = j
      · subst hij
        have hs0 : swapZeroTwo hN i = p0 ↔ i = p0 := swapZeroTwo_eq_zero_iff hN i
        have hs1 : swapZeroTwo hN i = p1 ↔ i = p2 := by
          constructor
          · intro h
            have := congrArg (swapZeroTwo hN) h
            rw [swapZeroTwo_invol hN, swapZeroTwo_one hN] at this
            exact this
          · intro h
            rw [h]
            exact swapZeroTwo_two hN
        simp only [↓reduceIte, hs0, hs1, swapZeroTwo_eq_zero_iff]
        by_cases hi0 : i = p0
        · simp [p0, hi0]
        · simp [p0, p2, hi0]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    have hz : ∑ l : Fin N, (if l = swapZeroTwo hN i then
        (if l = p0 then (-1 : 𝕜) else 1) else 0) *
        (if l = k then
          if l = p0 then algebraMap ℝ 𝕜 (Real.exp t)
          else if l = p1 then algebraMap ℝ 𝕜 (Real.exp (-t)) else 1
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l = swapZeroTwo hN i
      · subst hl
        simp [Ne.symm hk]
      · simp [hl]
    rw [hz, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem diag_pow_conj_transvection {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (a : Matrix.SpecialLinearGroup (Fin N) 𝕜) (d : Fin N → ℝ)
    (hd : ∀ r : Fin N, 0 < d r)
    (ha : ∀ i j : Fin N, a.1 i j = if i = j then algebraMap ℝ 𝕜 (d i) else 0)
    (n : ℕ) {i j : Fin N} (hij : i ≠ j) (z : 𝕜) :
    a ^ n * Matrix.SpecialLinearGroup.transvection hij z * (a ^ n)⁻¹ =
      Matrix.SpecialLinearGroup.transvection hij (algebraMap ℝ 𝕜 ((d i / d j) ^ n) * z) := by
  have ha_pow : ∀ m : ℕ, ∀ p q : Fin N,
      (a ^ m).1 p q = if p = q then algebraMap ℝ 𝕜 ((d p) ^ m) else 0 := by
    intro m
    induction m with
    | zero =>
        intro p q
        simp [Matrix.one_apply]
    | succ k ih =>
        intro p q
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Finset.sum_eq_single p]
        · rw [ih p p, ha p q]
          by_cases hpq : p = q
          · subst hpq
            simp [pow_succ]
          · simp [hpq]
        · intro r _ hr
          rw [ih p r]
          simp [Ne.symm hr]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
  have ha_inv : ∀ p q : Fin N,
      (a ^ n)⁻¹.1 p q = if p = q then algebraMap ℝ 𝕜 (((d p) ^ n)⁻¹) else 0 := by
    have hmul : (a ^ n).1 * Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 (((d r) ^ n)⁻¹)) =
        1 := by
      ext p q
      rw [Matrix.mul_diagonal, ha_pow n p q, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, ← map_mul]
        rw [mul_inv_cancel₀ (pow_ne_zero n (hd p).ne'), map_one]
      · simp [hpq]
    have hdet : (Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 (((d r) ^ n)⁻¹))).det = 1 := by
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, (a ^ n).2, one_mul, Matrix.det_one] at h1
      exact h1
    let invA : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
      ⟨Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 (((d r) ^ n)⁻¹)), hdet⟩
    have heq : (a ^ n)⁻¹ = invA := inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
    intro p q
    rw [heq]
    change Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 (((d r) ^ n)⁻¹)) p q = _
    rw [Matrix.diagonal_apply]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe]
  ext p q
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ha_pow,
    ha_inv]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq
        have hne : ¬ (i = p ∧ j = p) := fun h ↦ hij (h.1.trans h.2.symm)
        simp only [↓reduceIte, hne, add_zero, mul_one, ← map_mul]
        rw [mul_inv_cancel₀ (pow_ne_zero n (hd p).ne'), map_one]
      · simp only [hpq, ↓reduceIte, zero_add]
        by_cases h1 : i = p ∧ j = q
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, div_eq_mul_inv, mul_pow, inv_pow, map_mul]
          ring
        · simp [h1]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Unitary Mautner root propagation for `SL(N, 𝕜)` (`3 ≤ N`)**: in any unitary jointly
continuous representation of `SL(N, 𝕜)` (`𝕜 = ℝ` or `ℂ`) with `ρ.invariants = ⊥`, no nonzero
vector is fixed by the real root plane `transVec` (`\label{prop:gs-mbr-mautner}`). -/
theorem mautner_root_bot {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hinv : ρ.invariants = ⊥) {w : W}
    (hw : ∀ x : EuclideanSpace ℝ (Fin 2), ρ (transVec (𝕜 := 𝕜) hN x) w = w) :
    w = 0 := by
  let p0 : Fin N := ⟨0, by omega⟩
  let p2 : Fin N := ⟨2, by omega⟩
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have htr02_real : ∀ s : ℝ,
      ρ (embedZeroTwo (𝕜 := 𝕜) hN (Dynamics.sl2UpperHorocycle s)) w = w := fun s ↦ by
    rw [embedZeroTwo_upper]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then -s else 0)
    have hx : transVec (𝕜 := 𝕜) hN x =
        Matrix.SpecialLinearGroup.transvection h02 (algebraMap ℝ 𝕜 (-s)) := by
      apply Subtype.ext
      ext i j
      rw [transVec_apply, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
        Matrix.single_apply]
      have hx0 : x 0 = -s := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      rw [hx0, hx1, map_zero]
      simp only [ite_self, add_zero]
      congr 1
      by_cases h : i = p0 ∧ j = p2
      · simp [p0, p2, h.1, h.2]
      · simp only [p0, p2] at h ⊢
        have h' : ¬ ((⟨0, by omega⟩ : Fin N) = i ∧ (⟨2, by omega⟩ : Fin N) = j) :=
          fun hc ↦ h ⟨hc.1.symm, hc.2.symm⟩
        simp only [h, h', ↓reduceIte]
    rw [← hx]
    exact hw x
  let ρ2 : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 2) ℝ) W :=
    ρ.restrict (embedZeroTwo (𝕜 := 𝕜) hN)
  have hsc2 : ρ2.IsJointlyContinuous :=
    hsc.restrict ⟨embedZeroTwo (𝕜 := 𝕜) hN, continuous_embedZeroTwo hN⟩
  have hfix_a : ρ (embedZeroTwo (𝕜 := 𝕜) hN (Dynamics.sl2Geodesic 1)) w = w :=
    Dynamics.sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq (hunit.restrict _) hsc2
      htr02_real (Dynamics.sl2Geodesic 1)
  let a : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    embedZeroTwo (𝕜 := 𝕜) hN (Dynamics.sl2Geodesic 1)
  let d : Fin N → ℝ := fun i ↦
    if i = p0 then Real.exp 1 else if i = p2 then Real.exp (-1) else 1
  have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦ by
    dsimp only [d]
    split_ifs
    · exact Real.exp_pos _
    · exact Real.exp_pos _
    · exact zero_lt_one
  have ha_diag : ∀ i j : Fin N, a.1 i j = if i = j then algebraMap ℝ 𝕜 (d i) else 0 :=
    fun i j ↦ by
      rw [embedZeroTwo_geodesic_apply]
      dsimp only [d]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        split_ifs
        · rfl
        · rfl
        · exact (map_one _).symm
      · simp [hij]
  have hstab_of_ratio : ∀ {i j : Fin N} (hij : i ≠ j), d i / d j ≠ 1 →
      ∀ z : 𝕜, ρ (Matrix.SpecialLinearGroup.transvection hij z) w = w := fun {i j} hij hne z ↦ by
    have hlt_or_gt : d i / d j < 1 ∨ 1 < d i / d j := lt_or_gt_of_ne hne
    have hmem : Matrix.SpecialLinearGroup.transvection hij z ∈ Dynamics.mautnerSubgroup a := by
      rcases hlt_or_gt with hlt | hgt
      · refine Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup a ?_
        rw [Dynamics.mem_forwardHorosphericalSubgroup_iff]
        simp_rw [diag_pow_conj_transvection a d hd_pos ha_diag _ hij z]
        have htend_r : Tendsto (fun n : ℕ ↦ (d i / d j) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hd_pos i).le (hd_pos j).le) hlt
        have htend_k : Tendsto (fun n : ℕ ↦ algebraMap ℝ 𝕜 ((d i / d j) ^ n) * z) atTop (𝓝 0) := by
          have h0 : algebraMap ℝ 𝕜 (0 : ℝ) * z = 0 := by simp
          rw [← h0]
          exact (RCLike.continuous_ofReal.tendsto 0 |>.comp htend_r).mul_const z
        have hone : Matrix.SpecialLinearGroup.transvection hij (0 : 𝕜) = 1 :=
          Subtype.ext (by simp)
        rw [← hone]
        exact (continuous_transvection_sl hij).tendsto 0 |>.comp htend_k
      · refine Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup a ?_
        rw [← Dynamics.forwardHorosphericalSubgroup_inv,
          Dynamics.mem_forwardHorosphericalSubgroup_iff]
        have ha_inv_diag : ∀ p q : Fin N, a⁻¹.1 p q =
            if p = q then algebraMap ℝ 𝕜 ((d p)⁻¹) else 0 := by
          have hmul : a.1 * Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 ((d r)⁻¹)) = 1 := by
            ext p q
            rw [Matrix.mul_diagonal, ha_diag p q, Matrix.one_apply]
            by_cases hpq : p = q
            · subst hpq
              simp only [↓reduceIte, ← map_mul]
              rw [mul_inv_cancel₀ (hd_pos p).ne', map_one]
            · simp [hpq]
          have hdet : (Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 ((d r)⁻¹))).det = 1 := by
            have h := congrArg Matrix.det hmul
            rw [Matrix.det_mul, a.2, one_mul, Matrix.det_one] at h
            exact h
          have heq : a⁻¹ = ⟨Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 ((d r)⁻¹)), hdet⟩ :=
            inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
          intro p q
          rw [heq]
          change Matrix.diagonal (fun r : Fin N ↦ algebraMap ℝ 𝕜 ((d r)⁻¹)) p q = _
          rw [Matrix.diagonal_apply]
        simp_rw [diag_pow_conj_transvection a⁻¹ (fun r ↦ (d r)⁻¹)
          (fun r ↦ inv_pos.mpr (hd_pos r)) ha_inv_diag _ hij z]
        have hlt' : (d i)⁻¹ / (d j)⁻¹ < 1 := by
          rw [div_eq_mul_inv, inv_inv, ← div_eq_inv_mul]
          exact (div_lt_one (hd_pos i)).mpr ((one_lt_div (hd_pos j)).mp hgt)
        have htend_r : Tendsto (fun n : ℕ ↦ ((d i)⁻¹ / (d j)⁻¹) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg (inv_nonneg.mpr (hd_pos i).le) (inv_nonneg.mpr (hd_pos j).le)) hlt'
        have htend_k : Tendsto (fun n : ℕ ↦ algebraMap ℝ 𝕜 (((d i)⁻¹ / (d j)⁻¹) ^ n) * z)
            atTop (𝓝 0) := by
          have h0 : algebraMap ℝ 𝕜 (0 : ℝ) * z = 0 := by simp
          rw [← h0]
          exact (RCLike.continuous_ofReal.tendsto 0 |>.comp htend_r).mul_const z
        have hone : Matrix.SpecialLinearGroup.transvection hij (0 : 𝕜) = 1 :=
          Subtype.ext (by simp)
        rw [← hone]
        exact (continuous_transvection_sl hij).tendsto 0 |>.comp htend_k
    exact hunit.apply_eq_self_of_mem_mautnerSubgroup hsc hmem hfix_a
  have htr_all : ∀ (i j : Fin N) (hij : i ≠ j) (z : 𝕜),
      ρ (Matrix.SpecialLinearGroup.transvection hij z) w = w := fun i j hij z ↦ by
    by_cases hi0 : i = p0
    · subst hi0
      apply hstab_of_ratio hij _ z
      dsimp only [d]
      simp only [↓reduceIte, Ne.symm hij]
      split_ifs
      · intro h
        have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        have heq := (div_eq_one_iff_eq (Real.exp_pos (-1)).ne').mp h
        linarith
      · intro h
        rw [div_one] at h
        have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        linarith
    · by_cases hj0 : j = p0
      · subst hj0
        apply hstab_of_ratio hij _ z
        dsimp only [d]
        simp only [↓reduceIte, hi0]
        split_ifs
        · intro h
          have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
          have heq := (div_eq_one_iff_eq (Real.exp_pos 1).ne').mp h
          linarith
        · intro h
          have heq := (div_eq_one_iff_eq (Real.exp_pos 1).ne').mp h
          have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
          linarith
      · have hcomm := Matrix.SpecialLinearGroup.commutatorElement_transvection hi0
          (Ne.symm hj0) hij z (1 : 𝕜)
        rw [mul_one] at hcomm
        have h1 : ∀ c : 𝕜, ρ (Matrix.SpecialLinearGroup.transvection hi0 c) w = w := fun c ↦ by
          apply hstab_of_ratio hi0 _ c
          dsimp only [d]
          simp only [↓reduceIte, hi0]
          split_ifs
          · intro h
            have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
            have heq := (div_eq_one_iff_eq (Real.exp_pos 1).ne').mp h
            linarith
          · intro h
            have heq := (div_eq_one_iff_eq (Real.exp_pos 1).ne').mp h
            have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
            linarith
        have h2 : ∀ c : 𝕜, ρ (Matrix.SpecialLinearGroup.transvection (Ne.symm hj0) c) w = w :=
          fun c ↦ by
            apply hstab_of_ratio (Ne.symm hj0) _ c
            dsimp only [d]
            simp only [↓reduceIte, hj0]
            split_ifs
            · intro h
              have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
              have heq := (div_eq_one_iff_eq (Real.exp_pos (-1)).ne').mp h
              linarith
            · intro h
              rw [div_one] at h
              have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
              linarith
        rw [← hcomm, commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv,
          Matrix.SpecialLinearGroup.transvection_inv, rep_mul_apply, rep_mul_apply, rep_mul_apply,
          h2 (-1), h1 (-z), h2 1, h1 z]
  have hw_inv : w ∈ ρ.invariants := fun g ↦ by
    have hBG := BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroupRing_of_field N (K := 𝕜)
    obtain ⟨m, idx, hprod⟩ := (BanachPropertyT.isBoundedlyGeneratedBy_iff _).mp hBG
    obtain ⟨f, hf_mem, rfl⟩ := hprod g
    have hlist : ∀ L : List (Matrix.SpecialLinearGroup (Fin N) 𝕜),
        (∀ x ∈ L, ρ x w = w) → ρ L.prod w = w := by
      intro L
      induction L with
      | nil =>
          intro _
          rw [List.prod_nil, rep_one_apply]
      | cons x xs ih =>
          intro hL
          rw [List.prod_cons, rep_mul_apply,
            ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)), hL x List.mem_cons_self]
    refine hlist _ fun x hx ↦ ?_
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨t, ht⟩ := BanachPropertyT.mem_elementarySubgroupRing_iff.mp (hf_mem p)
    rw [← ht]
    exact htr_all (idx p).1.1 (idx p).1.2 (idx p).2 t
  rw [hinv, Submodule.mem_bot] at hw_inv
  exact hw_inv

/-- Action of `(slTwoU⁻¹)ᵀ` on `EuclideanSpace ℝ (Fin 2)` (`\label{def:gs-mbr-set}`). -/
theorem act_u_inv (q : EuclideanSpace ℝ (Fin 2)) :
    matAct slTwoU⁻¹.1ᵀ q 0 = q 0 ∧ matAct slTwoU⁻¹.1ᵀ q 1 = -q 0 + q 1 := by
  have hinvU : slTwoU⁻¹ = Dynamics.sl2UpperHorocycle (-1) := Dynamics.sl2UpperHorocycle_inv 1
  constructor
  · rw [matAct_apply, Fin.sum_univ_two, hinvU]
    simp [Matrix.transpose_apply, Dynamics.sl2UpperHorocycle_apply]
  · rw [matAct_apply, Fin.sum_univ_two, hinvU]
    simp [Matrix.transpose_apply, Dynamics.sl2UpperHorocycle_apply]

/-- Action of `(slTwoV⁻¹)ᵀ` on `EuclideanSpace ℝ (Fin 2)` (`\label{def:gs-mbr-set}`). -/
theorem act_v_inv (q : EuclideanSpace ℝ (Fin 2)) :
    matAct slTwoV⁻¹.1ᵀ q 0 = q 0 - q 1 ∧ matAct slTwoV⁻¹.1ᵀ q 1 = q 1 := by
  have hinvV : slTwoV⁻¹ = Dynamics.sl2LowerHorocycle (-1) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [slTwoV]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Dynamics.sl2LowerHorocycle_apply]
      · simp [Matrix.mul_apply, Dynamics.sl2LowerHorocycle_apply]
    · fin_cases j
      · simp [Matrix.mul_apply, Dynamics.sl2LowerHorocycle_apply]
      · simp [Matrix.mul_apply, Dynamics.sl2LowerHorocycle_apply]
  constructor
  · rw [matAct_apply, Fin.sum_univ_two, hinvV]
    simp [Matrix.transpose_apply, Dynamics.sl2LowerHorocycle_apply]
    ring
  · rw [matAct_apply, Fin.sum_univ_two, hinvV]
    simp [Matrix.transpose_apply, Dynamics.sl2LowerHorocycle_apply]

/-- Action of `((slTwoDiag k)⁻¹)ᵀ` on `EuclideanSpace ℝ (Fin 2)`
(`\label{def:gs-mbr-set}`). -/
theorem act_diag_inv (k : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    matAct (slTwoDiag k)⁻¹.1ᵀ q 0 = ((4 : ℝ) ^ k)⁻¹ * q 0 ∧
      matAct (slTwoDiag k)⁻¹.1ᵀ q 1 = (4 : ℝ) ^ k * q 1 := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hinvD : (slTwoDiag k)⁻¹.1 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then ((4 : ℝ) ^ k)⁻¹
      else if i = 1 ∧ j = 1 then (4 : ℝ) ^ k else 0 := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then ((4 : ℝ) ^ k)⁻¹
      else if i = 1 ∧ j = 1 then (4 : ℝ) ^ k else 0
    have hdet : M.det = 1 := by
      dsimp only [M]
      rw [Matrix.det_fin_two]
      simp [h4pos.ne']
    let invD : Matrix.SpecialLinearGroup (Fin 2) ℝ := ⟨M, hdet⟩
    have hmul : slTwoDiag k * invD = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i
      · fin_cases j
        · simp [slTwoDiag, invD, M, Matrix.mul_apply, h4pos.ne']
        · simp [slTwoDiag, invD, M, Matrix.mul_apply]
      · fin_cases j
        · simp [slTwoDiag, invD, M, Matrix.mul_apply]
        · simp [slTwoDiag, invD, M, Matrix.mul_apply, h4pos.ne']
    have hinv : (slTwoDiag k)⁻¹ = invD := inv_eq_of_mul_eq_one_right hmul
    exact congrArg Subtype.val hinv
  constructor
  · rw [matAct_apply, Fin.sum_univ_two, hinvD]
    simp [Matrix.transpose_apply]
  · rw [matAct_apply, Fin.sum_univ_two, hinvD]
    simp [Matrix.transpose_apply]

/-- Identity action of `(slTwoDiag 0)⁻¹` (`\label{def:gs-mbr-set}`). -/
theorem act_diag_zero (q : EuclideanSpace ℝ (Fin 2)) :
    matAct (slTwoDiag 0)⁻¹.1ᵀ q = q := by
  have h := act_diag_inv 0 q
  ext i
  fin_cases i
  · simpa using h.1
  · simpa using h.2

/-- Ground witness exercising `hom_trivial_sl` on `SL(3, ℝ)` and `SL(3, ℂ)`
(`\label{prop:gs-mbr-ground}`). -/
theorem ground_mautner_block :
    (∀ (φ : Matrix.SpecialLinearGroup (Fin 3) ℝ →* Multiplicative ℝ) g, φ g = 1) ∧
      (∀ (φ : Matrix.SpecialLinearGroup (Fin 3) ℂ →* Multiplicative ℝ) g, φ g = 1) :=
  ⟨fun φ g ↦ hom_trivial_sl (by norm_num) φ g, fun φ g ↦ hom_trivial_sl (by norm_num) φ g⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
