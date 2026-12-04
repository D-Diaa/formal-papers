/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Green
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.MultilinearKakeya
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vertex Isoperimetry, Discrete $\ell^p$/$D^{1,p}$ Norms, and Discrete GNS on $\mathbb{Z}^d$

This module develops vertex isoperimetry, discrete $\ell^p$ and $D^{1,p}$ norms, Porretta's
discrete Gagliardo–Nirenberg–Sobolev inequality, its $p = \gamma = 2$ and finite-domain $\ell^4$
Dirichlet-energy consequences, the critical discrete Sobolev inequality, and exponential-decay
$\ell^p$ membership on the $d$-dimensional integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`).

## Main declarations

* **Discrete vertex isoperimetry** (`d ≥ 2`, with `d = 1` sharpness):
  `DiscreteBox.card_latticeVertexBoundary_ge_rpow`,
  `DiscreteBox.exists_isoperimetric_const`,
  `DiscreteBox.witness_isoperimetric_dim_one`.
* **Discrete $\ell^p$ norms, $\ell^p$ monotonicity, and $D^{1,p}$ seminorm**:
  `DiscreteBox.latticeLpNorm`, `DiscreteBox.latticeLpNorm_eq_lp_norm`,
  `DiscreteBox.latticeLpNorm_latticeNullExt`, `DiscreteBox.memℓp_of_le_of_memℓp`,
  `DiscreteBox.latticeLpNorm_le_of_le`, `DiscreteBox.latticeGradNorm`,
  `DiscreteBox.summable_grad_rpow_of_memℓp`,
  `DiscreteBox.latticeGradNorm_le_mul_latticeLpNorm`,
  `DiscreteBox.latticeGradNorm_two_latticeNullExt_sq`.
* **Porretta's discrete Gagliardo–Nirenberg–Sobolev inequality and consequences**:
  `DiscreteBox.lattice_gagliardoNirenbergSobolev`,
  `DiscreteBox.lattice_gagliardoNirenbergSobolev_two`,
  `DiscreteBox.sum_pow_four_le_dirichletEnergy_mul_sum_sq`,
  `DiscreteBox.lattice_sobolev_critical`.
* **Exponential decay implies $\ell^p$ membership**:
  `DiscreteBox.summable_exp_neg_mul_intL1Norm`,
  `DiscreteBox.memℓp_of_exp_decay`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Helper equivalences for coordinate insertion/removal -/

section CoordHelpers

private def insertNthEquiv {n : ℕ} (j : Fin (n + 1)) :
    ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) where
  toFun p := j.insertNth p.1 p.2
  invFun x := (x j, j.removeNth x)
  left_inv p := by
    rcases p with ⟨m, k'⟩
    ext
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℤ) j m k'
    · exact congr_fun (Fin.removeNth_insertNth (α := fun _ ↦ ℤ) j m k') _
  right_inv x := (Fin.insertNth_eq_iff (p := j)).mpr ⟨rfl, rfl⟩

private lemma insertNth_add_one {n : ℕ} (j : Fin (n + 1)) (m : ℤ) (k' : Fin n → ℤ) :
    j.insertNth (m + 1) k' = j.insertNth m k' + (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [Fin.insertNth_apply_same]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [Fin.insertNth_apply_succAbove]

private lemma insertNth_adj_add_one {n : ℕ} (j : Fin (n + 1)) (m : ℤ) (k' : Fin n → ℤ) :
    (SimpleGraph.intLatticeGraph (n + 1)).Adj (j.insertNth m k') (j.insertNth (m + 1) k') := by
  rw [insertNth_add_one, ← isLatticeEdge_iff_intLatticeGraph_adj]
  exact isLatticeEdge_add_single (j.insertNth m k') j

private lemma exists_cube_superset {d : ℕ} (Ω : Finset (Fin d → ℤ)) :
    ∃ R : ℤ, 0 ≤ R ∧ Ω ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-R) R) := by
  classical
  let R : ℕ := Ω.sup Combinatorics.Grid.intLInfNorm
  refine ⟨(R : ℤ), Nat.cast_nonneg R, fun x hx ↦ ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hle1 : (x i).natAbs ≤ Combinatorics.Grid.intLInfNorm x :=
    Combinatorics.Grid.natAbs_le_intLInfNorm x i
  have hle2 : Combinatorics.Grid.intLInfNorm x ≤ R :=
    Finset.le_sup (f := Combinatorics.Grid.intLInfNorm) hx
  have hle3 : |x i| ≤ (R : ℤ) := by
    calc |x i| = ((x i).natAbs : ℤ) := (Int.natCast_natAbs (x i)).symm
      _ ≤ (Combinatorics.Grid.intLInfNorm x : ℤ) := by exact_mod_cast hle1
      _ ≤ (R : ℤ) := by exact_mod_cast hle2
  exact abs_le.mp hle3

end CoordHelpers

/-! ### Discrete vertex isoperimetric inequality on $\mathbb{Z}^d$ -/

section VertexIsoperimetry

private lemma card_image_removeNth_le_card_boundary {n : ℕ}
    (Ω : Finset (Fin (n + 1) → ℤ)) (j : Fin (n + 1)) :
    (Ω.image j.removeNth).card ≤ (latticeVertexBoundary Ω).card := by
  classical
  have hex : ∀ k' ∈ Ω.image j.removeNth,
      ∃ m : ℤ, j.insertNth m k' ∈ Ω ∧ j.insertNth (m + 1) k' ∈ latticeVertexBoundary Ω := by
    intro k' hk'
    obtain ⟨x₀, hx₀Ω, hx₀k'⟩ := Finset.mem_image.mp hk'
    let F : Finset ℤ := (Ω.filter fun x ↦ j.removeNth x = k').image (fun x ↦ x j)
    have hFne : F.Nonempty :=
      ⟨x₀ j, Finset.mem_image.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀Ω, hx₀k'⟩, rfl⟩⟩
    obtain ⟨m, hmF, hmmax⟩ := F.exists_max_image id hFne
    obtain ⟨x, hxfilt, hxj⟩ := Finset.mem_image.mp hmF
    obtain ⟨hxΩ, hxk'⟩ := Finset.mem_filter.mp hxfilt
    have hx_eq : j.insertNth m k' = x := by
      rw [Fin.insertNth_eq_iff]
      exact ⟨hxj.symm, hxk'.symm⟩
    have hm_in : j.insertNth m k' ∈ Ω := hx_eq ▸ hxΩ
    have hnext_not : j.insertNth (m + 1) k' ∉ Ω := by
      intro hmem
      have hmemF : m + 1 ∈ F := by
        refine Finset.mem_image.mpr ⟨j.insertNth (m + 1) k', ?_, Fin.insertNth_apply_same j _ _⟩
        exact Finset.mem_filter.mpr ⟨hmem, Fin.removeNth_insertNth j _ _⟩
      have hle := hmmax (m + 1) hmemF
      dsimp at hle
      omega
    have hbdry : j.insertNth (m + 1) k' ∈ latticeVertexBoundary Ω :=
      mem_latticeVertexBoundary.mpr ⟨hnext_not, j.insertNth m k', hm_in,
        insertNth_adj_add_one j m k'⟩
    exact ⟨m, hm_in, hbdry⟩
  let f : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun k' ↦
    if hk' : k' ∈ Ω.image j.removeNth then j.insertNth ((hex k' hk').choose + 1) k' else 0
  have hmaps : ∀ k' ∈ Ω.image j.removeNth, f k' ∈ latticeVertexBoundary Ω := by
    intro k' hk'
    simp only [f, dite_eq_left hk']
    exact (hex k' hk').choose_spec.2
  have hinj : Set.InjOn f (Ω.image j.removeNth : Set (Fin n → ℤ)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ Ω.image j.removeNth := hk₁
    have hk₂' : k₂ ∈ Ω.image j.removeNth := hk₂
    simp only [f, dite_eq_left hk₁', dite_eq_left hk₂'] at heq
    have hrem := congr_arg j.removeNth heq
    simpa only [Fin.removeNth_insertNth] using hrem
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- **Discrete vertex isoperimetric inequality on $\mathbb{Z}^d$** (`d ≥ 2`): for every finite
subset `Ω ⊆ ℤ^d`, `|Ω|^((d - 1) / d) ≤ |latticeVertexBoundary Ω|`. -/
theorem card_latticeVertexBoundary_ge_rpow {d : ℕ} (hd : 2 ≤ d)
    (Ω : Finset (Fin d → ℤ)) :
    ((Ω.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) ≤ (latticeVertexBoundary Ω).card := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨R, _, hΩsub⟩ := exists_cube_superset Ω
  let I : Finset ℤ := Finset.Icc (-R) R
  let P_full := Fintype.piFinset (fun _ : Fin (n + 1) ↦ I)
  let P_proj := Fintype.piFinset (fun _ : Fin n ↦ I)
  let A : Fin (n + 1) → (Fin n → ℤ) → ℝ :=
    fun j k' ↦ if k' ∈ Ω.image j.removeNth then (1 : ℝ) else 0
  have hA_nonneg : ∀ j, ∀ k' ∈ P_proj, 0 ≤ A j k' := by
    intro j k' _
    dsimp [A]
    split_ifs <;> norm_num
  have hLW := MeasureTheory.discrete_loomis_whitney I hn A hA_nonneg
  have hΩ_le_lhs : (Ω.card : ℝ) ≤
      ∑ k ∈ P_full, ∏ j : Fin (n + 1), (A j (j.removeNth k)) ^ ((1 : ℝ) / (n : ℝ)) := by
    calc (Ω.card : ℝ)
        = ∑ _k ∈ Ω, (1 : ℝ) := by simp
      _ = ∑ k ∈ Ω, ∏ j : Fin (n + 1), (A j (j.removeNth k)) ^ ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          symm
          refine Finset.prod_eq_one fun j _ ↦ ?_
          have hmem : j.removeNth k ∈ Ω.image j.removeNth := Finset.mem_image_of_mem _ hk
          have hA1 : A j (j.removeNth k) = 1 := ite_eq_left hmem
          rw [hA1, Real.one_rpow]
      _ ≤ ∑ k ∈ P_full, ∏ j : Fin (n + 1), (A j (j.removeNth k)) ^ ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hΩsub fun k _ _ ↦ ?_
          refine Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg ?_ _
          dsimp [A]
          split_ifs <;> norm_num
  have hrhs_le :
      ∏ j : Fin (n + 1), (∑ k' ∈ P_proj, A j k') ^ ((1 : ℝ) / (n : ℝ)) ≤
        ((latticeVertexBoundary Ω).card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hproj_le : ∀ j : Fin (n + 1),
        ∑ k' ∈ P_proj, A j k' ≤ ((latticeVertexBoundary Ω).card : ℝ) := by
      intro j
      have hsub : Ω.image j.removeNth ⊆ P_proj := by
        intro k' hk'
        obtain ⟨x, hxΩ, rfl⟩ := Finset.mem_image.mp hk'
        rw [Fintype.mem_piFinset]
        intro r
        exact Fintype.mem_piFinset.mp (hΩsub hxΩ) (j.succAbove r)
      have hsum_eq : ∑ k' ∈ P_proj, A j k' = ((Ω.image j.removeNth).card : ℝ) := by
        dsimp [A]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
        simp
      rw [hsum_eq]
      exact_mod_cast card_image_removeNth_le_card_boundary Ω j
    calc ∏ j : Fin (n + 1), (∑ k' ∈ P_proj, A j k') ^ ((1 : ℝ) / (n : ℝ))
        ≤ ∏ _j : Fin (n + 1), ((latticeVertexBoundary Ω).card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun k' hk' ↦ hA_nonneg j k' hk') _) fun j _ ↦ ?_
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun k' hk' ↦ hA_nonneg j k' hk')
            (hproj_le j) (by positivity)
      _ = (((latticeVertexBoundary Ω).card : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n + 1) := by
          simp
      _ = ((latticeVertexBoundary Ω).card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  have hmain : (Ω.card : ℝ) ≤
      ((latticeVertexBoundary Ω).card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    hΩ_le_lhs.trans (hLW.trans hrhs_le)
  have hexp : (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp]
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Ω.card) hmain (by positivity :
    0 ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ))
  calc (Ω.card : ℝ) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
      ≤ (((latticeVertexBoundary Ω).card : ℝ) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))) ^
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := hpow
    _ = ((latticeVertexBoundary Ω).card : ℝ) ^
          ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = ((latticeVertexBoundary Ω).card : ℝ) := by
        have hmul : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := by
          field_simp
        rw [hmul, Real.rpow_one]

/-- Existential form of the discrete vertex isoperimetric inequality on $\mathbb{Z}^d$ (`d ≥ 2`),
witnessed with constant `C = 1`. -/
theorem exists_isoperimetric_const {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ Ω : Finset (Fin d → ℤ),
      C * (Ω.card : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ (latticeVertexBoundary Ω).card :=
  ⟨1, zero_lt_one, fun Ω ↦ by simpa using card_latticeVertexBoundary_ge_rpow hd Ω⟩

/-- Sharpness of the dimension hypothesis `2 ≤ d` in vertex isoperimetry: on `ℤ¹`, the interval
`{0, …, L}` of cardinality `L + 1` has exterior vertex boundary `{-1, L + 1}` of constant
cardinality `2` for every `L : ℕ`. -/
theorem witness_isoperimetric_dim_one (L : ℕ) :
    (latticeVertexBoundary
      (Finset.image (fun m : ℤ ↦ fun _ : Fin 1 ↦ m) (Finset.Icc 0 (L : ℤ)))).card = 2 := by
  let Ω : Finset (Fin 1 → ℤ) :=
    Finset.image (fun m : ℤ ↦ fun _ : Fin 1 ↦ m) (Finset.Icc 0 (L : ℤ))
  have hmemΩ : ∀ y : Fin 1 → ℤ, y ∈ Ω ↔ 0 ≤ y 0 ∧ y 0 ≤ (L : ℤ) := by
    intro y
    simp only [Ω, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨m, ⟨hm0, hmL⟩, rfl⟩
      exact ⟨hm0, hmL⟩
    · rintro ⟨hy0, hyL⟩
      exact ⟨y 0, ⟨hy0, hyL⟩, by ext i; fin_cases i; rfl⟩
  have hbdry : latticeVertexBoundary Ω = {(fun _ : Fin 1 ↦ (-1 : ℤ)),
      (fun _ : Fin 1 ↦ (L : ℤ) + 1)} := by
    ext y
    simp only [mem_latticeVertexBoundary, Finset.mem_insert, Finset.mem_singleton, hmemΩ,
      ← isLatticeEdge_iff_intLatticeGraph_adj, isLatticeEdge_iff_exists]
    constructor
    · rintro ⟨hy_not, x, ⟨hx0, hxL⟩, i, hxy | hxy⟩
      · fin_cases i
        have hy0 : y 0 = x 0 + 1 := by simpa using congr_fun hxy 0
        have hy_eq : y 0 = (L : ℤ) + 1 := by omega
        right
        ext j; fin_cases j; exact hy_eq
      · fin_cases i
        have hy0 : y 0 = x 0 - 1 := by simpa using congr_fun hxy 0
        have hy_eq : y 0 = -1 := by omega
        left
        ext j; fin_cases j; exact hy_eq
    · rintro (rfl | rfl)
      · refine ⟨by simp, fun _ ↦ (0 : ℤ), ⟨le_rfl, Nat.cast_nonneg L⟩, 0, Or.inr ?_⟩
        ext i; fin_cases i; simp
      · refine ⟨by simp, fun _ ↦ (L : ℤ), ⟨Nat.cast_nonneg L, le_rfl⟩, 0, Or.inl ?_⟩
        ext i; fin_cases i; simp
  rw [hbdry]
  have hne : (fun _ : Fin 1 ↦ (-1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (L : ℤ) + 1) := by
    intro h
    have h0 : (-1 : ℤ) = (L : ℤ) + 1 := congr_fun h 0
    omega
  exact Finset.card_pair hne

end VertexIsoperimetry

/-! ### Discrete $\ell^p$ norms, $\ell^p$ monotonicity, and $D^{1,p}$ seminorm -/

section LatticeLpAndGrad

variable {d : ℕ}

/-- Global discrete $\ell^p$ norm of `u : (Fin d → ℤ) → ℝ`:
`(∑' x : Fin d → ℤ, |u x| ^ p) ^ (1 / p)`. Meaningful for `0 < p` and `u ∈ ℓ^p`. -/
@[expose]
noncomputable def latticeLpNorm (p : ℝ) (u : (Fin d → ℤ) → ℝ) : ℝ :=
  (∑' x : Fin d → ℤ, |u x| ^ p) ^ (1 / p)

/-- Definitional unfolding of `DiscreteBox.latticeLpNorm`. -/
lemma latticeLpNorm_def (p : ℝ) (u : (Fin d → ℤ) → ℝ) :
    latticeLpNorm p u = (∑' x : Fin d → ℤ, |u x| ^ p) ^ (1 / p) := rfl

/-- Nonnegativity of `DiscreteBox.latticeLpNorm`. -/
@[simp]
lemma latticeLpNorm_nonneg (p : ℝ) (u : (Fin d → ℤ) → ℝ) : 0 ≤ latticeLpNorm p u :=
  Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Raising `latticeLpNorm p u` to the `p`-th power recovers `∑' x, |u x| ^ p` when `0 < p`. -/
lemma latticeLpNorm_rpow_eq {p : ℝ} (hp : 0 < p) (u : (Fin d → ℤ) → ℝ) :
    latticeLpNorm p u ^ p = ∑' x : Fin d → ℤ, |u x| ^ p := by
  have hnonneg : 0 ≤ ∑' x : Fin d → ℤ, |u x| ^ p :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [latticeLpNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- `latticeLpNorm p` vanishes on the zero function for `0 < p`. -/
@[simp]
lemma latticeLpNorm_zero {p : ℝ} (hp : 0 < p) :
    latticeLpNorm (d := d) p 0 = 0 := by
  rw [latticeLpNorm_def]
  simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne', tsum_zero]
  exact Real.zero_rpow (one_div_pos.mpr hp).ne'

/-- Negation invariance of `latticeLpNorm`. -/
@[simp]
lemma latticeLpNorm_neg (p : ℝ) (u : (Fin d → ℤ) → ℝ) :
    latticeLpNorm p (-u) = latticeLpNorm p u := by
  simp [latticeLpNorm_def]

/-- Bridge between `DiscreteBox.latticeLpNorm` and Mathlib's `lp` norm for `1 ≤ p` and
`Memℓp u (ENNReal.ofReal p)`. -/
theorem latticeLpNorm_eq_lp_norm {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℤ) → ℝ}
    (hu : Memℓp u (ENNReal.ofReal p)) :
    latticeLpNorm p u = ‖(⟨u, hu⟩ : lp (fun _ : Fin d → ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [lp.norm_eq_tsum_rpow (by rw [htoReal]; exact hp0)]
  simp only [htoReal, Real.norm_eq_abs, latticeLpNorm_def]

/-- Bridge between `latticeLpNorm p` of a null extension `latticeNullExt Ω u` and the finite
discrete norm `finLpNorm Ω p u` for `0 < p`. -/
theorem latticeLpNorm_latticeNullExt (Ω : Finset (Fin d → ℤ)) {p : ℝ} (hp : 0 < p)
    (u : (Fin d → ℤ) → ℝ) :
    latticeLpNorm p (latticeNullExt Ω u) = finLpNorm Ω p u := by
  rw [latticeLpNorm_def, finLpNorm_def]
  congr 1
  rw [tsum_eq_sum (s := Ω)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [latticeNullExt_mem hx, Real.norm_eq_abs]
  · intro x hx
    rw [latticeNullExt_notMem hx, abs_zero, Real.zero_rpow hp.ne']

/-- Every null extension `latticeNullExt Ω u` belongs to `Memℓp _ p` for every `p : ℝ≥0∞`. -/
lemma memℓp_latticeNullExt (Ω : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) (p : ℝ≥0∞) :
    Memℓp (latticeNullExt Ω u) p :=
  (memℓp_zero (finite_support_latticeNullExt Ω u)).of_exponent_ge bot_le

/-- Monotonicity of `Memℓp` in the exponent `p`: if `p ≤ q`, then `Memℓp u p → Memℓp u q`. -/
theorem memℓp_of_le_of_memℓp {p q : ℝ≥0∞} (hpq : p ≤ q) {u : (Fin d → ℤ) → ℝ}
    (hu : Memℓp u p) : Memℓp u q :=
  hu.of_exponent_ge hpq

/-- Monotonicity of discrete $\ell^p$ norms on $\mathbb{Z}^d$: for `1 ≤ p ≤ q` and
`u ∈ ℓ^p(ℤ^d)`, `latticeLpNorm q u ≤ latticeLpNorm p u`. -/
theorem latticeLpNorm_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) :
    latticeLpNorm q u ≤ latticeLpNorm p u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hu_sum : Summable fun x : Fin d → ℤ ↦ |u x| ^ p := by
    have h := hu.summable (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h
  have hM_nonneg : 0 ≤ latticeLpNorm p u := latticeLpNorm_nonneg p u
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have hsum0 : ∑' x : Fin d → ℤ, |u x| ^ p = 0 := by
      rw [← latticeLpNorm_rpow_eq hp0, ← hM0, Real.zero_rpow hp0.ne']
    have hu0 : ∀ x : Fin d → ℤ, u x = 0 := by
      intro x
      have hx0 : |u x| ^ p = 0 := by
        have hle := hu_sum.le_tsum x (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        linarith [Real.rpow_nonneg (abs_nonneg (u x)) p]
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hx0
    have hq_zero : latticeLpNorm q u = 0 := by
      have : u = 0 := funext hu0
      rw [this, latticeLpNorm_zero hq0]
    rw [hq_zero, ← hM0]
  · set M : ℝ := latticeLpNorm p u
    have hMp : M ^ p = ∑' x : Fin d → ℤ, |u x| ^ p := latticeLpNorm_rpow_eq hp0 u
    have hv_le_one : ∀ x : Fin d → ℤ, |u x| / M ≤ 1 := by
      intro x
      have hxle : |u x| ^ p ≤ M ^ p := by
        rw [hMp]
        exact hu_sum.le_tsum x (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hdiv : (|u x| / M) ^ p ≤ 1 := by
        rw [Real.div_rpow (abs_nonneg _) hMpos.le]
        exact (div_le_one (Real.rpow_pos_of_pos hMpos p)).mpr hxle
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) p)
        hdiv (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (div_nonneg (abs_nonneg _) hMpos.le), mul_one_div_cancel hp0.ne',
        Real.rpow_one, Real.one_rpow] at h1
    have hterm_le : ∀ x : Fin d → ℤ, (|u x| / M) ^ q ≤ (|u x| / M) ^ p := fun x ↦
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hMpos.le) (hv_le_one x) hp0.le
        hpq
    have hv_sum_p : Summable fun x : Fin d → ℤ ↦ (|u x| / M) ^ p := by
      have heq : (fun x : Fin d → ℤ ↦ (|u x| / M) ^ p) =
          fun x ↦ (M ^ p)⁻¹ * |u x| ^ p := by
        ext x
        rw [Real.div_rpow (abs_nonneg _) hMpos.le, div_eq_inv_mul]
      rw [heq]
      exact hu_sum.mul_left _
    have hv_sum_q : Summable fun x : Fin d → ℤ ↦ (|u x| / M) ^ q :=
      hv_sum_p.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) hMpos.le) _)
        hterm_le
    have htsum_v_le : ∑' x : Fin d → ℤ, (|u x| / M) ^ q ≤ 1 := by
      calc ∑' x : Fin d → ℤ, (|u x| / M) ^ q
          ≤ ∑' x : Fin d → ℤ, (|u x| / M) ^ p := hv_sum_q.tsum_le_tsum hterm_le hv_sum_p
        _ = (M ^ p)⁻¹ * ∑' x : Fin d → ℤ, |u x| ^ p := by
            simp_rw [Real.div_rpow (abs_nonneg _) hMpos.le, div_eq_inv_mul]
            exact tsum_mul_left
        _ = (M ^ p)⁻¹ * M ^ p := by rw [hMp]
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hMpos p).ne'
    have htsum_u : ∑' x : Fin d → ℤ, |u x| ^ q ≤ M ^ q := by
      have hfactor : ∑' x : Fin d → ℤ, (|u x| / M) ^ q =
          (M ^ q)⁻¹ * ∑' x : Fin d → ℤ, |u x| ^ q := by
        simp_rw [Real.div_rpow (abs_nonneg _) hMpos.le, div_eq_inv_mul]
        exact tsum_mul_left
      rw [hfactor] at htsum_v_le
      have hMq_pos : 0 < M ^ q := Real.rpow_pos_of_pos hMpos q
      have hmul := mul_le_mul_of_nonneg_left htsum_v_le hMq_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hMq_pos.ne', one_mul, mul_one] at hmul
    calc latticeLpNorm q u
        = (∑' x : Fin d → ℤ, |u x| ^ q) ^ (1 / q) := rfl
      _ ≤ (M ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            htsum_u (one_div_nonneg.mpr hq0.le)
      _ = M := by
          rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- The discrete $D^{1,p}(\mathbb{Z}^d)$ seminorm of `u : (Fin d → ℤ) → ℝ`:
`(∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) ^ (1 / p)`. -/
@[expose]
noncomputable def latticeGradNorm (p : ℝ) (u : (Fin d → ℤ) → ℝ) : ℝ :=
  (∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) ^ (1 / p)

/-- Definitional unfolding of `DiscreteBox.latticeGradNorm`. -/
lemma latticeGradNorm_def (p : ℝ) (u : (Fin d → ℤ) → ℝ) :
    latticeGradNorm p u =
      (∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `DiscreteBox.latticeGradNorm`. -/
@[simp]
lemma latticeGradNorm_nonneg (p : ℝ) (u : (Fin d → ℤ) → ℝ) : 0 ≤ latticeGradNorm p u :=
  Real.rpow_nonneg
    (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Raising `latticeGradNorm p u` to the `p`-th power recovers the gradient sum for `0 < p`. -/
lemma latticeGradNorm_rpow_eq {p : ℝ} (hp : 0 < p) (u : (Fin d → ℤ) → ℝ) :
    latticeGradNorm p u ^ p =
      ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p := by
  have hnonneg : 0 ≤
      ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p :=
    tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [latticeGradNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma abs_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h1 : |a - b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_sub a b) hp0
  have h2 : (|a| + |b|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨|a|, abs_nonneg a⟩ : ℝ≥0) (⟨|b|, abs_nonneg b⟩ : ℝ≥0) hp
    exact_mod_cast hnn
  exact h1.trans h2

private lemma sum_shift_le_tsum {d : ℕ} {f : (Fin d → ℤ) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf : Summable f) (t : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    ∑ x ∈ s, f (x + t) ≤ ∑' x : Fin d → ℤ, f x := by
  classical
  have hinj : Function.Injective (fun x : Fin d → ℤ ↦ x + t) := add_left_injective t
  calc ∑ x ∈ s, f (x + t)
      = ∑ y ∈ s.image (fun x : Fin d → ℤ ↦ x + t), f y :=
        (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑' x : Fin d → ℤ, f x := hf.sum_le_tsum _ fun _ _ ↦ hf_nn _

/-- Every function `u ∈ ℓ^p(ℤ^d)` with `1 ≤ p` has a summable discrete $D^{1,p}$ gradient
density `x ↦ ∑ y ∈ intLatticeNeighbors x, |u y - u x| ^ p`. -/
theorem summable_grad_rpow_of_memℓp {p : ℝ} (hp : 1 ≤ p) {u : (Fin d → ℤ) → ℝ}
    (hu : Memℓp u (ENNReal.ofReal p)) :
    Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hu_sum : Summable fun x : Fin d → ℤ ↦ |u x| ^ p := by
    have h := hu.summable (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h
  let step : Fin d → (Fin d → ℤ) := fun i ↦ Pi.single i (1 : ℤ)
  have hbound : ∀ s : Finset (Fin d → ℤ),
      ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p ≤
        (2 : ℝ) ^ (p + 1) * (d : ℝ) * ∑' x : Fin d → ℤ, |u x| ^ p := by
    intro s
    have hrew : ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p =
        ∑ i : Fin d, ∑ x ∈ s, (|u (x + step i) - u x| ^ p + |u (x - step i) - u x| ^ p) := by
      have hinner : ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p =
          ∑ x ∈ s, ∑ i : Fin d, (|u (x + step i) - u x| ^ p + |u (x - step i) - u x| ^ p) :=
        Finset.sum_congr rfl fun x _ ↦ sum_intLatticeNeighbors (fun y ↦ |u y - u x| ^ p) x
      rw [hinner, Finset.sum_comm]
    have h1 : ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p ≤
        ∑ i : Fin d,
          (2 : ℝ) ^ (p - 1) *
            ((∑ x ∈ s, |u (x + step i)| ^ p + ∑ x ∈ s, |u x| ^ p) +
              (∑ x ∈ s, |u (x - step i)| ^ p + ∑ x ∈ s, |u x| ^ p)) := by
      rw [hrew]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : ∑ x ∈ s, (|u (x + step i) - u x| ^ p + |u (x - step i) - u x| ^ p) ≤
          ∑ x ∈ s, ((2 : ℝ) ^ (p - 1) * (|u (x + step i)| ^ p + |u x| ^ p) +
            (2 : ℝ) ^ (p - 1) * (|u (x - step i)| ^ p + |u x| ^ p)) :=
        Finset.sum_le_sum fun x _ ↦
          add_le_add (abs_sub_rpow_le hp _ _) (abs_sub_rpow_le hp _ _)
      refine hterm.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have h2 : ∀ i : Fin d,
        (∑ x ∈ s, |u (x + step i)| ^ p + ∑ x ∈ s, |u x| ^ p) +
          (∑ x ∈ s, |u (x - step i)| ^ p + ∑ x ∈ s, |u x| ^ p) ≤
          4 * ∑' x : Fin d → ℤ, |u x| ^ p := by
      intro i
      have ha : ∑ x ∈ s, |u (x + step i)| ^ p ≤ ∑' x : Fin d → ℤ, |u x| ^ p :=
        sum_shift_le_tsum (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hu_sum (step i) s
      have hb : ∑ x ∈ s, |u (x - step i)| ^ p ≤ ∑' x : Fin d → ℤ, |u x| ^ p := by
        simpa only [sub_eq_add_neg] using
          sum_shift_le_tsum (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hu_sum (-step i) s
      have hc : ∑ x ∈ s, |u x| ^ p ≤ ∑' x : Fin d → ℤ, |u x| ^ p :=
        Summable.sum_le_tsum s (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hu_sum
      linarith
    have h2pow : (2 : ℝ) ^ (p - 1) * 4 = (2 : ℝ) ^ (p + 1) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hsum_le : ∑ i : Fin d,
          (2 : ℝ) ^ (p - 1) *
            ((∑ x ∈ s, |u (x + step i)| ^ p + ∑ x ∈ s, |u x| ^ p) +
              (∑ x ∈ s, |u (x - step i)| ^ p + ∑ x ∈ s, |u x| ^ p)) ≤
        (d : ℝ) * ((2 : ℝ) ^ (p - 1) * (4 * ∑' x : Fin d → ℤ, |u x| ^ p)) := by
      calc ∑ i : Fin d,
            (2 : ℝ) ^ (p - 1) *
              ((∑ x ∈ s, |u (x + step i)| ^ p + ∑ x ∈ s, |u x| ^ p) +
                (∑ x ∈ s, |u (x - step i)| ^ p + ∑ x ∈ s, |u x| ^ p))
          ≤ ∑ _i : Fin d, (2 : ℝ) ^ (p - 1) * (4 * ∑' x : Fin d → ℤ, |u x| ^ p) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (h2 i) (Real.rpow_nonneg (by norm_num) _)
        _ = (d : ℝ) * ((2 : ℝ) ^ (p - 1) * (4 * ∑' x : Fin d → ℤ, |u x| ^ p)) := by simp
    calc ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p
        ≤ (d : ℝ) * ((2 : ℝ) ^ (p - 1) * (4 * ∑' x : Fin d → ℤ, |u x| ^ p)) := h1.trans hsum_le
      _ = (2 : ℝ) ^ (p + 1) * (d : ℝ) * ∑' x : Fin d → ℤ, |u x| ^ p := by
          rw [← h2pow]
          ring
  exact summable_of_sum_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hbound

/-- For a function `v` vanishing on `latticeVertexBoundary Ω`, the squared $D^{1,2}$ seminorm of
its null extension `latticeNullExt Ω v` equals `2 * latticeDirichletEnergy Ω v`. -/
theorem latticeGradNorm_two_latticeNullExt_sq {Ω : Finset (Fin d → ℤ)}
    {v : (Fin d → ℤ) → ℝ} (hv : ∀ y ∈ latticeVertexBoundary Ω, v y = 0) :
    latticeGradNorm 2 (latticeNullExt Ω v) ^ 2 = 2 * latticeDirichletEnergy Ω v := by
  have hpow : latticeGradNorm 2 (latticeNullExt Ω v) ^ 2 =
      ∑' x : Fin d → ℤ,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          (latticeNullExt Ω v y - latticeNullExt Ω v x) ^ 2 := by
    have h1 := latticeGradNorm_rpow_eq (p := 2) (by norm_num) (latticeNullExt Ω v)
    rw [← Real.rpow_two, h1]
    refine tsum_congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rw [hpow]
  have hgreen := tsum_edgeDiff_mul_eq_neg_tsum_laplacian_of_finite_support
    (finite_support_latticeNullExt Ω v) (latticeNullExt Ω v)
  have hsq : ∑' x : Fin d → ℤ,
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        (latticeNullExt Ω v y - latticeNullExt Ω v x) ^ 2 =
      ∑' x : Fin d → ℤ,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          (latticeNullExt Ω v y - latticeNullExt Ω v x) *
            (latticeNullExt Ω v y - latticeNullExt Ω v x) := by
    simp_rw [sq]
  have htsum_lap :
      ∑' x : Fin d → ℤ, latticeNullExt Ω v x * discreteLaplacian (latticeNullExt Ω v) x =
        ∑ x ∈ Ω, v x * discreteLaplacian v x := by
    rw [tsum_eq_sum (s := Ω)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [latticeNullExt_mem hx, discreteLaplacian_latticeNullExt_eq_of_eq_zero_on_boundary hv hx]
    · intro x hx
      rw [latticeNullExt_notMem hx, zero_mul]
  have hform : latticeDirichletEnergy Ω v = -(∑ x ∈ Ω, v x * discreteLaplacian v x) :=
    latticeDirichletForm_eq_neg_sum_laplacian_of_zero_boundary hv v
  rw [← hsq, htsum_lap] at hgreen
  linarith

end LatticeLpAndGrad

/-! ### Porretta's discrete Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{Z}^d$ -/

section DiscreteGNS

private lemma abs_rpow_sub_rpow_le {γ : ℝ} (hγ : 1 ≤ γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ γ - b ^ γ| ≤ γ * (a ^ (γ - 1) + b ^ (γ - 1)) * |a - b| := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      v ^ γ - u ^ γ ≤ γ * (v ^ (γ - 1) + u ^ (γ - 1)) * (v - u) := by
    intro u v hu huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Set.Icc u v) :=
        (Real.continuous_rpow_const hγ0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * t ^ (γ - 1)) t :=
        fun t _ ↦ by
          simpa using Real.hasDerivAt_rpow_const (x := t) (p := γ) (Or.inr hγ)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
        (fun t : ℝ ↦ γ * t ^ (γ - 1)) hlt hcont hderiv
      have hvu_pos : 0 < v - u := sub_pos.mpr hlt
      have heq : v ^ γ - u ^ γ = γ * c ^ (γ - 1) * (v - u) := by
        have h1 := (eq_div_iff hvu_pos.ne').mp hslope
        linarith
      rw [heq]
      have hc_le : c ^ (γ - 1) ≤ v ^ (γ - 1) :=
        Real.rpow_le_rpow (hu.trans hc.1.le) hc.2.le (sub_nonneg.mpr hγ)
      have hu_nonneg : 0 ≤ u ^ (γ - 1) := Real.rpow_nonneg hu _
      have hle : γ * c ^ (γ - 1) ≤ γ * (v ^ (γ - 1) + u ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0.le
      exact mul_le_mul_of_nonneg_right hle hvu_pos.le
  rcases le_total a b with hab | hba
  · have hmono : a ^ γ ≤ b ^ γ := Real.rpow_le_rpow ha hab hγ0.le
    rw [abs_sub_comm (a ^ γ), abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    simpa [add_comm] using haux ha hab
  · have hmono : b ^ γ ≤ a ^ γ := Real.rpow_le_rpow hb hba hγ0.le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact haux hb hba

private lemma coord_variation_finset_le {d : ℕ} {p γ : ℝ} (hp : 1 < p) (hγ : p ≤ γ)
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) (j : Fin d)
    (s : Finset (Fin d → ℤ)) :
    ∑ x ∈ s, |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| ≤
      2 * γ * latticeGradNorm p u *
        latticeLpNorm ((γ - 1) * (p / (p - 1))) u ^ (γ - 1) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hγ1 : 1 ≤ γ := hp1.trans hγ
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ1
  have hγ_sub_pos : 0 < γ - 1 := by linarith
  set ej : Fin d → ℤ := Pi.single j (1 : ℤ)
  set p' : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p p' := Real.HolderConjugate.conjExponent hp
  have hp'_pos : 0 < p' := by positivity
  set q : ℝ := (γ - 1) * p'
  have hp_le_q : p ≤ q := by
    have h1 : p - 1 ≤ γ - 1 := by linarith
    have hdiv : (p - 1) * p' = p := by
      dsimp [p']
      field_simp [sub_ne_zero.mpr hp.ne']
    calc p = (p - 1) * p' := hdiv.symm
      _ ≤ (γ - 1) * p' := mul_le_mul_of_nonneg_right h1 hp'_pos.le
  have hq0 : 0 < q := hp0.trans_le hp_le_q
  have huq : Memℓp u (ENNReal.ofReal q) :=
    memℓp_of_le_of_memℓp (ENNReal.ofReal_le_ofReal hp_le_q) hu
  have huq_sum : Summable fun x : Fin d → ℤ ↦ |u x| ^ q := by
    have h := huq.summable (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0)
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using h
  have hgrad_sum : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p :=
    summable_grad_rpow_of_memℓp hp1 hu
  have hfwd_le_grad : ∀ x : Fin d → ℤ,
      |u (x + ej) - u x| ^ p ≤
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p := by
    intro x
    have hmem : x + ej ∈ SimpleGraph.intLatticeNeighbors x := by
      rw [SimpleGraph.mem_intLatticeNeighbors, ← isLatticeEdge_iff_intLatticeGraph_adj]
      exact isLatticeEdge_add_single x j
    exact Finset.single_le_sum (f := fun y ↦ |u y - u x| ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hmem
  have hpow_q : ∀ a : ℝ, (|a| ^ (γ - 1)) ^ p' = |a| ^ q := fun a ↦ by
    rw [← Real.rpow_mul (abs_nonneg a)]
  have hstep1 : ∑ x ∈ s, |(|u (x + ej)| ^ γ) - (|u x| ^ γ)| ≤
      γ * (∑ x ∈ s, |u (x + ej) - u x| * |u (x + ej)| ^ (γ - 1) +
        ∑ x ∈ s, |u (x + ej) - u x| * |u x| ^ (γ - 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h1 := abs_rpow_sub_rpow_le hγ1 (abs_nonneg (u (x + ej))) (abs_nonneg (u x))
    have h2 : abs (|u (x + ej)| - |u x|) ≤ |u (x + ej) - u x| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hcoef : 0 ≤ γ * (|u (x + ej)| ^ (γ - 1) + |u x| ^ (γ - 1)) :=
      mul_nonneg hγ_pos.le (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hcoef)
    linarith
  have hgrad_bound : (∑ x ∈ s, |u (x + ej) - u x| ^ p) ^ (1 / p) ≤ latticeGradNorm p u := by
    rw [latticeGradNorm_def]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ?_ (one_div_nonneg.mpr hp0.le)
    calc ∑ x ∈ s, |u (x + ej) - u x| ^ p
        ≤ ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p :=
          Finset.sum_le_sum fun x _ ↦ hfwd_le_grad x
      _ ≤ ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p :=
          Summable.sum_le_tsum s (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hgrad_sum
  have hlq_rpow : (∑' x : Fin d → ℤ, |u x| ^ q) ^ (1 / p') = latticeLpNorm q u ^ (γ - 1) := by
    rw [latticeLpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    dsimp [q]
    field_simp [hγ_sub_pos.ne', hp'_pos.ne']
  have hholder_bound : ∀ (w : (Fin d → ℤ) → ℝ),
      (∑ x ∈ s, |w x| ^ q ≤ ∑' x : Fin d → ℤ, |u x| ^ q) →
      ∑ x ∈ s, |u (x + ej) - u x| * |w x| ^ (γ - 1) ≤
        latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1) := by
    intro w hw
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj
      (f := fun x ↦ |u (x + ej) - u x|)
      (g := fun x ↦ |w x| ^ (γ - 1))
      (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hw_nn : 0 ≤ (∑ x ∈ s, (|w x| ^ (γ - 1)) ^ p') ^ (1 / p') :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) _
    have hw_le : (∑ x ∈ s, (|w x| ^ (γ - 1)) ^ p') ^ (1 / p') ≤
        latticeLpNorm q u ^ (γ - 1) := by
      rw [← hlq_rpow]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) _) ?_ (one_div_nonneg.mpr hp'_pos.le)
      simp_rw [hpow_q]
      exact hw
    exact hH.trans (mul_le_mul hgrad_bound hw_le hw_nn (latticeGradNorm_nonneg p u))
  have hh1 : ∑ x ∈ s, |u (x + ej) - u x| * |u (x + ej)| ^ (γ - 1) ≤
      latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1) :=
    hholder_bound (fun x ↦ u (x + ej))
      (sum_shift_le_tsum (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) huq_sum ej s)
  have hh2 : ∑ x ∈ s, |u (x + ej) - u x| * |u x| ^ (γ - 1) ≤
      latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1) :=
    hholder_bound u (Summable.sum_le_tsum s (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) huq_sum)
  calc ∑ x ∈ s, |(|u (x + ej)| ^ γ) - (|u x| ^ γ)|
      ≤ γ * (∑ x ∈ s, |u (x + ej) - u x| * |u (x + ej)| ^ (γ - 1) +
          ∑ x ∈ s, |u (x + ej) - u x| * |u x| ^ (γ - 1)) := hstep1
    _ ≤ γ * (latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1) +
          latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hh1 hh2) hγ_pos.le
    _ = 2 * γ * latticeGradNorm p u * latticeLpNorm q u ^ (γ - 1) := by ring

private lemma summable_coord_variation {d : ℕ} {p γ : ℝ} (hp : 1 < p) (hγ : p ≤ γ)
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) (j : Fin d) :
    Summable (fun x : Fin d → ℤ ↦
      |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)|) ∧
    ∑' x : Fin d → ℤ, |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| ≤
      2 * γ * latticeGradNorm p u *
        latticeLpNorm ((γ - 1) * (p / (p - 1))) u ^ (γ - 1) := by
  have hfin : ∀ s : Finset (Fin d → ℤ),
      ∑ x ∈ s, |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| ≤
        2 * γ * latticeGradNorm p u *
          latticeLpNorm ((γ - 1) * (p / (p - 1))) u ^ (γ - 1) :=
    coord_variation_finset_le hp hγ hu j
  have hsum : Summable fun x : Fin d → ℤ ↦
      |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma rpow_le_tsum_coord_variation {n : ℕ} {p γ : ℝ} (hp : 1 < p) (hγ : p ≤ γ)
    {u : (Fin (n + 1) → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p))
    (j : Fin (n + 1)) (x : Fin (n + 1) → ℤ)
    (hvar : Summable fun m : ℤ ↦
      |(|u (j.insertNth (m + 1) (j.removeNth x))| ^ γ) -
        (|u (j.insertNth m (j.removeNth x))| ^ γ)|) :
    |u x| ^ γ ≤ ∑' m : ℤ,
      |(|u (j.insertNth (m + 1) (j.removeNth x))| ^ γ) -
        (|u (j.insertNth m (j.removeNth x))| ^ γ)| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hγ0 : 0 < γ := hp0.trans_le hγ
  let k' : Fin n → ℤ := j.removeNth x
  let a : ℤ → ℝ := fun m ↦ |u (j.insertNth m k')| ^ γ
  have hax : a (x j) = |u x| ^ γ := by
    have hx_eq : j.insertNth (x j) k' = x := (Fin.insertNth_eq_iff (p := j)).mpr ⟨rfl, rfl⟩
    dsimp [a]
    rw [hx_eq]
  have htel : ∀ N : ℕ, a (x j) - a (x j + (N : ℤ)) ≤
      ∑' m : ℤ, |a (m + 1) - a m| := by
    intro N
    have hdiff : a (x j) - a (x j + (N : ℤ)) =
        ∑ r ∈ Finset.range N, (a (x j + (r : ℤ)) - a (x j + ((r + 1 : ℕ) : ℤ))) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        ring
    rw [hdiff]
    calc ∑ r ∈ Finset.range N, (a (x j + (r : ℤ)) - a (x j + ((r + 1 : ℕ) : ℤ)))
        ≤ ∑ r ∈ Finset.range N, |a (x j + (r : ℤ) + 1) - a (x j + (r : ℤ))| := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hadd : x j + ((r + 1 : ℕ) : ℤ) = x j + (r : ℤ) + 1 := by omega
          rw [hadd]
          have hneg : a (x j + (r : ℤ)) - a (x j + (r : ℤ) + 1) =
              -(a (x j + (r : ℤ) + 1) - a (x j + (r : ℤ))) := by ring
          rw [hneg]
          exact neg_le_abs _
      _ = ∑ m ∈ (Finset.range N).image (fun r : ℕ ↦ x j + (r : ℤ)), |a (m + 1) - a m| := by
          symm
          refine Finset.sum_image fun r₁ _ r₂ _ h ↦ ?_
          omega
      _ ≤ ∑' m : ℤ, |a (m + 1) - a m| :=
          hvar.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  have hu_sum : Summable fun z : Fin (n + 1) → ℤ ↦ |u z| ^ p := by
    have h := hu.summable (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h
  have hinj : Function.Injective (fun N : ℕ ↦ j.insertNth (α := fun _ ↦ ℤ) (x j + (N : ℤ)) k') := by
    intro N₁ N₂ h
    have h1 := congr_fun h j
    simp only [Fin.insertNth_apply_same] at h1
    omega
  have hnat_sum : Summable fun N : ℕ ↦ |u (j.insertNth (x j + (N : ℤ)) k')| ^ p :=
    hu_sum.comp_injective hinj
  have htend_p : Filter.Tendsto (fun N : ℕ ↦ |u (j.insertNth (x j + (N : ℤ)) k')| ^ p)
      Filter.atTop (nhds 0) := hnat_sum.tendsto_atTop_zero
  have htend_a : Filter.Tendsto (fun N : ℕ ↦ a (x j + (N : ℤ))) Filter.atTop (nhds 0) := by
    have hcomp : (fun N : ℕ ↦ a (x j + (N : ℤ))) =
        (fun t : ℝ ↦ t ^ (γ / p)) ∘ (fun N : ℕ ↦ |u (j.insertNth (x j + (N : ℤ)) k')| ^ p) := by
      ext N
      dsimp [a]
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ γ hp0.ne']
    rw [hcomp]
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (γ / p)) 0 :=
      (Real.continuous_rpow_const (div_nonneg hγ0.le hp0.le)).continuousAt
    have h0 : (0 : ℝ) ^ (γ / p) = 0 := Real.zero_rpow (div_pos hγ0 hp0).ne'
    simpa only [h0] using hcont.tendsto.comp htend_p
  have htend_lhs : Filter.Tendsto (fun N : ℕ ↦ a (x j) - a (x j + (N : ℤ)))
      Filter.atTop (nhds (a (x j))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_a
  rw [← hax]
  exact le_of_tendsto htend_lhs (Filter.Eventually.of_forall htel)

/-- **Porretta's discrete Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{Z}^d$** (`d ≥ 2`):
for `1 < p ≤ γ` and `u ∈ ℓ^p(ℤ^d)`,
`‖u‖_{ℓ^{γ d / (d - 1)}}^γ ≤ 2 γ ‖u‖_{D^{1,p}} ‖u‖_{ℓ^{(γ - 1) p'}}^{γ - 1}` where
`p' = p / (p - 1)`. -/
theorem lattice_gagliardoNirenbergSobolev {d : ℕ} (hd : 2 ≤ d)
    {p γ : ℝ} (hp : 1 < p) (hγ : p ≤ γ)
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) :
    latticeLpNorm (γ * (d : ℝ) / ((d : ℝ) - 1)) u ^ γ ≤
      2 * γ * latticeGradNorm p u *
        latticeLpNorm ((γ - 1) * (p / (p - 1))) u ^ (γ - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hγ0 : 0 < γ := hp0.trans_le hγ
  set B : ℝ := 2 * γ * latticeGradNorm p u *
    latticeLpNorm ((γ - 1) * (p / (p - 1))) u ^ (γ - 1)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (latticeGradNorm_nonneg p u))
      (Real.rpow_nonneg (latticeLpNorm_nonneg _ u) _)
  set A : Fin (n + 1) → (Fin n → ℤ) → ℝ := fun j k' ↦
    ∑' m : ℤ, |(|u (j.insertNth (m + 1) k')| ^ γ) - (|u (j.insertNth m k')| ^ γ)|
  have hA_info : ∀ j : Fin (n + 1),
      (∀ k' : Fin n → ℤ, Summable fun m : ℤ ↦
        |(|u (j.insertNth (m + 1) k')| ^ γ) - (|u (j.insertNth m k')| ^ γ)|) ∧
      Summable (A j) ∧ ∑' k' : Fin n → ℤ, A j k' ≤ B := by
    intro j
    obtain ⟨hsum_x, htsum_le⟩ := summable_coord_variation hp hγ hu j
    let g : ℤ × (Fin n → ℤ) → ℝ := fun pr ↦
      |(|u (j.insertNth (pr.1 + 1) pr.2)| ^ γ) - (|u (j.insertNth pr.1 pr.2)| ^ γ)|
    have hg_eq : g = (fun x : Fin (n + 1) → ℤ ↦
        |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)|) ∘ insertNthEquiv j := by
      ext ⟨m, k'⟩
      simp [g, insertNthEquiv, insertNth_add_one]
    have hg_sum : Summable g := by
      rw [hg_eq]
      exact (insertNthEquiv j).summable_iff.mpr hsum_x
    have hg_swap : Summable fun pr : (Fin n → ℤ) × ℤ ↦ g pr.swap :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff.mpr hg_sum
    have hsplit := (summable_prod_of_nonneg (f := fun pr : (Fin n → ℤ) × ℤ ↦ g pr.swap)
      (fun _ ↦ abs_nonneg _)).mp hg_swap
    refine ⟨hsplit.1, hsplit.2, ?_⟩
    have htsum_eq : ∑' k' : Fin n → ℤ, A j k' =
        ∑' x : Fin (n + 1) → ℤ, |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| := by
      calc ∑' k' : Fin n → ℤ, A j k'
          = ∑' pr : (Fin n → ℤ) × ℤ, g pr.swap := (hg_swap.tsum_prod' hsplit.1).symm
        _ = ∑' pr : ℤ × (Fin n → ℤ), g pr :=
            (Equiv.prodComm (Fin n → ℤ) ℤ).tsum_eq g
        _ = ∑' x : Fin (n + 1) → ℤ, |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)| := by
            rw [hg_eq]
            exact (insertNthEquiv j).tsum_eq
              (fun x : Fin (n + 1) → ℤ ↦ |(|u (x + Pi.single j (1 : ℤ))| ^ γ) - (|u x| ^ γ)|)
    rw [htsum_eq]
    exact htsum_le
  set r : ℝ := γ * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
  have hr_eq : r = γ * ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [r]
    congr 1
    push_cast
    ring
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hpoint : ∀ x : Fin (n + 1) → ℤ,
      |u x| ^ r ≤ ∏ j : Fin (n + 1), (A j (j.removeNth x)) ^ ((1 : ℝ) / (n : ℝ)) := by
    intro x
    have hle_j : ∀ j : Fin (n + 1), |u x| ^ γ ≤ A j (j.removeNth x) := fun j ↦
      rpow_le_tsum_coord_variation hp hγ hu j x ((hA_info j).1 (j.removeNth x))
    have hpow_j : ∀ j : Fin (n + 1),
        |u x| ^ (γ / (n : ℝ)) ≤ (A j (j.removeNth x)) ^ ((1 : ℝ) / (n : ℝ)) := by
      intro j
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (u x)) γ) (hle_j j)
        (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ))
      rwa [← Real.rpow_mul (abs_nonneg (u x)), mul_one_div] at h1
    calc |u x| ^ r
        = (|u x| ^ (γ / (n : ℝ))) ^ (n + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (u x)), hr_eq]
          congr 1
          ring
      _ = ∏ _j : Fin (n + 1), |u x| ^ (γ / (n : ℝ)) := by simp
      _ ≤ ∏ j : Fin (n + 1), (A j (j.removeNth x)) ^ ((1 : ℝ) / (n : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j _ ↦ hpow_j j
  have hfin : ∀ s : Finset (Fin (n + 1) → ℤ),
      ∑ x ∈ s, |u x| ^ r ≤ B ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro s
    obtain ⟨R, _, hs_sub⟩ := exists_cube_superset s
    let I : Finset ℤ := Finset.Icc (-R) R
    let P_full := Fintype.piFinset (fun _ : Fin (n + 1) ↦ I)
    let P_proj := Fintype.piFinset (fun _ : Fin n ↦ I)
    have hA_nn : ∀ j, ∀ k' ∈ P_proj, 0 ≤ A j k' := fun _ _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
    have hLW := MeasureTheory.discrete_loomis_whitney I hn A hA_nn
    calc ∑ x ∈ s, |u x| ^ r
        ≤ ∑ x ∈ P_full, |u x| ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) _
      _ ≤ ∑ x ∈ P_full, ∏ j : Fin (n + 1), (A j (j.removeNth x)) ^ ((1 : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun x _ ↦ hpoint x
      _ ≤ ∏ j : Fin (n + 1), (∑ k' ∈ P_proj, A j k') ^ ((1 : ℝ) / (n : ℝ)) := hLW
      _ ≤ ∏ _j : Fin (n + 1), B ^ ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun k' hk' ↦ hA_nn j k' hk') _)
            fun j _ ↦ ?_
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun k' hk' ↦ hA_nn j k' hk') ?_
            (by positivity)
          exact (((hA_info j).2.1.sum_le_tsum P_proj fun _ _ ↦
            tsum_nonneg fun _ ↦ abs_nonneg _)).trans (hA_info j).2.2
      _ = (B ^ ((1 : ℝ) / (n : ℝ))) ^ (n + 1) := by simp
      _ = B ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nonneg]
          congr 1
          ring
  have htsum_r : ∑' x : Fin (n + 1) → ℤ, |u x| ^ r ≤ B ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hfin
  have hnorm_pow : latticeLpNorm r u ^ γ =
      (∑' x : Fin (n + 1) → ℤ, |u x| ^ r) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [latticeLpNorm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    rw [hr_eq]
    field_simp [hγ0.ne', hd_pos.ne', hn_pos.ne']
  rw [hnorm_pow]
  calc (∑' x : Fin (n + 1) → ℤ, |u x| ^ r) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
      ≤ (B ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ))) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          htsum_r (by positivity)
    _ = B ^ ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_mul hB_nonneg]
    _ = B := by
        have hmul : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := by
          field_simp
        rw [hmul, Real.rpow_one]

/-- Specialization of Porretta's discrete Gagliardo–Nirenberg–Sobolev inequality at `p = γ = 2`
for `d ≥ 2`: `‖u‖_{ℓ⁴} ≤ ‖u‖_{ℓ^{2d/(d-1)}} ≤ 2 ‖u‖_{D^{1,2}}^{1/2} ‖u‖_{ℓ²}^{1/2}`. -/
theorem lattice_gagliardoNirenbergSobolev_two {d : ℕ} (hd : 2 ≤ d)
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal 2)) :
    latticeLpNorm 4 u ≤ latticeLpNorm (2 * (d : ℝ) / ((d : ℝ) - 1)) u ∧
      latticeLpNorm (2 * (d : ℝ) / ((d : ℝ) - 1)) u ≤
        2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set q : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
  have h2_le_q : (2 : ℝ) ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ hd_sub_pos]
    linarith
  have hq_le_4 : q ≤ 4 := by
    dsimp [q]
    rw [div_le_iff₀ hd_sub_pos]
    linarith
  have huq : Memℓp u (ENNReal.ofReal q) :=
    memℓp_of_le_of_memℓp (ENNReal.ofReal_le_ofReal h2_le_q) hu
  have hpart1 : latticeLpNorm 4 u ≤ latticeLpNorm q u :=
    latticeLpNorm_le_of_le (by linarith : (1 : ℝ) ≤ q) hq_le_4 huq
  have hgns := lattice_gagliardoNirenbergSobolev hd (p := 2) (γ := 2) (by norm_num) le_rfl hu
  have hsimp : (2 - 1) * (2 / (2 - 1 : ℝ)) = 2 := by norm_num
  have hsq : latticeLpNorm q u ^ (2 : ℝ) ≤
      4 * latticeGradNorm 2 u * latticeLpNorm 2 u := by
    rw [hsimp] at hgns
    norm_num at hgns ⊢
    exact hgns
  have hpart2 : latticeLpNorm q u ≤
      2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (latticeLpNorm_nonneg q u) 2) hsq
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (latticeLpNorm_nonneg q u)] at h1
    have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h1
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc latticeLpNorm q u
        ≤ (4 * latticeGradNorm 2 u * latticeLpNorm 2 u) ^ ((1 : ℝ) / 2) := h1
      _ = (4 * latticeGradNorm 2 u) ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (mul_nonneg (by norm_num) (latticeGradNorm_nonneg 2 u))
            (latticeLpNorm_nonneg 2 u)
      _ = (4 : ℝ) ^ ((1 : ℝ) / 2) * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) *
            latticeLpNorm 2 u ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (latticeGradNorm_nonneg 2 u)]
      _ = 2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2) := by
          rw [h4]
  exact ⟨hpart1, hpart2⟩

/-- Finite-domain $\ell^4$ Dirichlet-energy inequality on $\mathbb{Z}^d$ (`d ≥ 2`): if `v` vanishes
on `latticeVertexBoundary Ω`, then
`∑ x ∈ Ω, v x ^ 4 ≤ 32 * latticeDirichletEnergy Ω v * ∑ x ∈ Ω, v x ^ 2`. -/
theorem sum_pow_four_le_dirichletEnergy_mul_sum_sq {d : ℕ} (hd : 2 ≤ d)
    (Ω : Finset (Fin d → ℤ)) {v : (Fin d → ℤ) → ℝ}
    (hv : ∀ y ∈ latticeVertexBoundary Ω, v y = 0) :
    ∑ x ∈ Ω, v x ^ 4 ≤ 32 * latticeDirichletEnergy Ω v * ∑ x ∈ Ω, v x ^ 2 := by
  let u : (Fin d → ℤ) → ℝ := latticeNullExt Ω v
  have hu : Memℓp u (ENNReal.ofReal 2) := memℓp_latticeNullExt Ω v (ENNReal.ofReal 2)
  obtain ⟨h1, h2⟩ := lattice_gagliardoNirenbergSobolev_two hd hu
  have hle : latticeLpNorm 4 u ≤
      2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2) :=
    h1.trans h2
  have hpow4 : latticeLpNorm 4 u ^ (4 : ℕ) ≤
      (2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (latticeLpNorm_nonneg 4 u) hle 4
  have hlhs : latticeLpNorm 4 u ^ (4 : ℕ) = ∑ x ∈ Ω, v x ^ 4 := by
    rw [latticeLpNorm_latticeNullExt Ω (by norm_num) v, ← Real.rpow_natCast,
      show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, finLpNorm_rpow_eq (by norm_num)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : |v x| ^ 4 = (|v x| ^ 2) ^ 2 := by ring
    rw [h4, sq_abs]
    ring
  have hl2_sq : latticeLpNorm 2 u ^ (2 : ℕ) = ∑ x ∈ Ω, v x ^ 2 := by
    rw [latticeLpNorm_latticeNullExt Ω (by norm_num) v, ← Real.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, finLpNorm_rpow_eq (by norm_num)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hgrad_sq : latticeGradNorm 2 u ^ (2 : ℕ) = 2 * latticeDirichletEnergy Ω v :=
    latticeGradNorm_two_latticeNullExt_sq hv
  have hrhs :
      (2 * latticeGradNorm 2 u ^ ((1 : ℝ) / 2) * latticeLpNorm 2 u ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) =
        32 * latticeDirichletEnergy Ω v * ∑ x ∈ Ω, v x ^ 2 := by
    have hhalf_g : (latticeGradNorm 2 u ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) =
        latticeGradNorm 2 u ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (latticeGradNorm_nonneg 2 u)]
      norm_num
    have hhalf_l : (latticeLpNorm 2 u ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) =
        latticeLpNorm 2 u ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (latticeLpNorm_nonneg 2 u)]
      norm_num
    rw [mul_pow, mul_pow, hhalf_g, hhalf_l, hgrad_sq, hl2_sq]
    ring
  rw [hlhs, hrhs] at hpow4
  exact hpow4

/-- **Critical discrete Sobolev inequality on $\mathbb{Z}^d$** (`d ≥ 2`, `1 < p < d`): setting
`p* = d * p / (d - p)`, every `u ∈ ℓ^p(ℤ^d)` satisfies
`latticeLpNorm (d * p / (d - p)) u ≤ (2 * p * (d - 1) / (d - p)) * latticeGradNorm p u`. -/
theorem lattice_sobolev_critical {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : (Fin d → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) :
    latticeLpNorm ((d : ℝ) * p / ((d : ℝ) - p)) u ≤
      (2 * p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * latticeGradNorm p u := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdp_pos : (0 : ℝ) < (d : ℝ) - p := sub_pos.mpr hpd
  have hp_sub_pos : (0 : ℝ) < p - 1 := sub_pos.mpr hp
  set γ : ℝ := p * ((d : ℝ) - 1) / ((d : ℝ) - p)
  have hγ_ge : p ≤ γ := by
    dsimp [γ]
    rw [le_div_iff₀ hdp_pos]
    nlinarith
  have hγ_pos : 0 < γ := (zero_lt_one.trans hp).trans_le hγ_ge
  set pstar : ℝ := (d : ℝ) * p / ((d : ℝ) - p)
  have hexp1 : γ * (d : ℝ) / ((d : ℝ) - 1) = pstar := by
    dsimp [γ, pstar]
    field_simp [hd_sub_pos.ne', hdp_pos.ne']
  have hexp2 : (γ - 1) * (p / (p - 1)) = pstar := by
    dsimp [γ, pstar]
    field_simp [hp_sub_pos.ne', hdp_pos.ne']
    ring
  have hgns := lattice_gagliardoNirenbergSobolev hd hp hγ_ge hu
  rw [hexp1, hexp2] at hgns
  have hnorm_nn : 0 ≤ latticeLpNorm pstar u := latticeLpNorm_nonneg pstar u
  rcases hnorm_nn.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (by positivity) (latticeGradNorm_nonneg p u)
  · have hsplit : latticeLpNorm pstar u ^ γ =
        latticeLpNorm pstar u * latticeLpNorm pstar u ^ (γ - 1) := by
      rw [← Real.rpow_one_add' hnorm_nn (by linarith)]
      congr 1
      ring
    rw [hsplit] at hgns
    have hpow_pos : 0 < latticeLpNorm pstar u ^ (γ - 1) := Real.rpow_pos_of_pos hpos _
    have hdiv := le_of_mul_le_mul_right hgns hpow_pos
    have hcoef : 2 * γ = 2 * p * ((d : ℝ) - 1) / ((d : ℝ) - p) := by
      dsimp [γ]
      ring
    rwa [hcoef] at hdiv

end DiscreteGNS

/-! ### Exponential decay implies $\ell^p$ membership -/

section ExponentialDecay

private lemma summable_exp_neg_mul_natAbs {α : ℝ} (hα : 0 < α) :
    Summable fun m : ℤ ↦ Real.exp (-α * (m.natAbs : ℝ)) := by
  have hr_nonneg : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hgeom : Summable fun n : ℕ ↦ Real.exp (-α) ^ n :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hnat_pos : Summable fun n : ℕ ↦ Real.exp (-α * (((n + 1 : ℤ)).natAbs : ℝ)) := by
    have heq : (fun n : ℕ ↦ Real.exp (-α * (((n + 1 : ℤ)).natAbs : ℝ))) =
        fun n : ℕ ↦ Real.exp (-α) * Real.exp (-α) ^ n := by
      ext n
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hna : ((n + 1 : ℤ).natAbs : ℝ) = (n : ℝ) + 1 := by
        have : (n + 1 : ℤ).natAbs = n + 1 := by omega
        rw [this]
        push_cast
        rfl
      rw [hna]
      ring
    rw [heq]
    exact hgeom.mul_left _
  have hnat_neg : Summable fun n : ℕ ↦ Real.exp (-α * ((-(n + 1 : ℤ)).natAbs : ℝ)) := by
    simpa only [Int.natAbs_neg] using hnat_pos
  exact Summable.of_add_one_of_neg_add_one hnat_pos hnat_neg

/-- For every `d : ℕ` and `α > 0`, the exponential weight `x ↦ exp (-α * ‖x‖₁)` is summable
over `ℤ^d`. -/
theorem summable_exp_neg_mul_intL1Norm {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Summable fun x : Fin d → ℤ ↦ Real.exp (-α * (Combinatorics.Grid.intL1Norm x : ℝ)) := by
  induction d with
  | zero =>
    exact Summable.of_finite
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := insertNthEquiv 0
    have hfactor : ∀ p : ℤ × (Fin n → ℤ),
        Real.exp (-α * (Combinatorics.Grid.intL1Norm (e p) : ℝ)) =
          Real.exp (-α * (p.1.natAbs : ℝ)) *
            Real.exp (-α * (Combinatorics.Grid.intL1Norm p.2 : ℝ)) := by
      rintro ⟨m, k'⟩
      rw [← Real.exp_add]
      congr 1
      have hnorm : (Combinatorics.Grid.intL1Norm (e (m, k')) : ℝ) =
          (m.natAbs : ℝ) + (Combinatorics.Grid.intL1Norm k' : ℝ) := by
        have hnat : Combinatorics.Grid.intL1Norm (e (m, k')) =
            m.natAbs + Combinatorics.Grid.intL1Norm k' := by
          rw [Combinatorics.Grid.intL1Norm_def, Combinatorics.Grid.intL1Norm_def,
            Fin.sum_univ_succ]
          refine congr_arg₂ (· + ·) ?_ ?_
          · exact congr_arg Int.natAbs (Fin.insertNth_apply_same (α := fun _ ↦ ℤ) 0 m k')
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hs : (0 : Fin (n + 1)).succAbove i = i.succ := congr_fun Fin.succAbove_zero i
            have hi : e (m, k') i.succ = k' i := by
              change (0 : Fin (n + 1)).insertNth (α := fun _ ↦ ℤ) m k' i.succ = k' i
              rw [← hs]
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) 0 m k' i
            exact congr_arg Int.natAbs hi
        rw [hnat, Nat.cast_add]
      rw [hnorm]
      ring
    rw [← e.summable_iff]
    have hcomp : (fun x : Fin (n + 1) → ℤ ↦
          Real.exp (-α * (Combinatorics.Grid.intL1Norm x : ℝ))) ∘ e =
        fun p : ℤ × (Fin n → ℤ) ↦
          Real.exp (-α * (p.1.natAbs : ℝ)) *
            Real.exp (-α * (Combinatorics.Grid.intL1Norm p.2 : ℝ)) :=
      funext hfactor
    rw [hcomp]
    have hprod_bound : ∀ s : Finset (ℤ × (Fin n → ℤ)),
        ∑ p ∈ s,
          Real.exp (-α * (p.1.natAbs : ℝ)) *
            Real.exp (-α * (Combinatorics.Grid.intL1Norm p.2 : ℝ)) ≤
          (∑' m : ℤ, Real.exp (-α * (m.natAbs : ℝ))) *
            ∑' k' : Fin n → ℤ, Real.exp (-α * (Combinatorics.Grid.intL1Norm k' : ℝ)) := by
      classical
      intro s
      let s₁ : Finset ℤ := s.image Prod.fst
      let s₂ : Finset (Fin n → ℤ) := s.image Prod.snd
      have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ s,
            Real.exp (-α * (p.1.natAbs : ℝ)) *
              Real.exp (-α * (Combinatorics.Grid.intL1Norm p.2 : ℝ))
          ≤ ∑ p ∈ s₁ ×ˢ s₂,
              Real.exp (-α * (p.1.natAbs : ℝ)) *
                Real.exp (-α * (Combinatorics.Grid.intL1Norm p.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = (∑ m ∈ s₁, Real.exp (-α * (m.natAbs : ℝ))) *
              ∑ k' ∈ s₂, Real.exp (-α * (Combinatorics.Grid.intL1Norm k' : ℝ)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
        _ ≤ (∑' m : ℤ, Real.exp (-α * (m.natAbs : ℝ))) *
              ∑' k' : Fin n → ℤ, Real.exp (-α * (Combinatorics.Grid.intL1Norm k' : ℝ)) :=
            mul_le_mul
              ((summable_exp_neg_mul_natAbs hα).sum_le_tsum s₁ fun _ _ ↦ (Real.exp_pos _).le)
              (ih.sum_le_tsum s₂ fun _ _ ↦ (Real.exp_pos _).le)
              (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    exact summable_of_sum_le
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hprod_bound

/-- Exponential decay `|u x| ≤ C * exp (-α * ‖x‖₁)` with `α > 0` and `0 ≤ C` implies
`Memℓp u p` for every exponent `p : ℝ≥0∞` with `1 ≤ p`. -/
theorem memℓp_of_exp_decay {d : ℕ} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {u : (Fin d → ℤ) → ℝ}
    (hu : ∀ x : Fin d → ℤ, |u x| ≤ C * Real.exp (-α * (Combinatorics.Grid.intL1Norm x : ℝ)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Memℓp u p := by
  have hu1 : Memℓp u 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have hdom : Summable fun x : Fin d → ℤ ↦
        |C| * Real.exp (-α * (Combinatorics.Grid.intL1Norm x : ℝ)) :=
      (summable_exp_neg_mul_intL1Norm hα).mul_left |C|
    refine hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_
    simpa only [abs_of_nonneg hC] using hu x
  exact hu1.of_exponent_ge hp

end ExponentialDecay

end DiscreteBox
