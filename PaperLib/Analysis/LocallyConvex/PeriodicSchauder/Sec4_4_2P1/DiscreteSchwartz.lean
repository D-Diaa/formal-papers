/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.KoetheSpace
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete Bruhat–Schwartz Space $S(\Gamma)$ and Multipliers $O_M(\Gamma)$

Word-length geometry on finitely generated subgroups $\Lambda_S \le \Gamma$, Fréchet nuclear step
spaces $S(\Lambda_S)$ via Köthe sequence spaces, the inductive-limit Bruhat–Schwartz space
$S(\Gamma)$, and the polynomial-growth characterization of multipliers $O_M(\Gamma)$.

## Main declarations

- **Word length**: `fgSubgroup`, `wordLen`, `wordLen_one`, `wordLen_inv`, `wordLen_mul_le`,
  `wordLen_le_of_subset`, `ncard_wordLen_le`, `summable_inv_one_add_wordLen_pow`,
  `exists_one_add_wordLen_le_of_fgSubgroup_le`.
- **Step spaces $S(\Lambda_S)$ & full space $S(\Gamma)$**: `IsRapidDecayOn`, `DiscreteSchwartzStep`,
  `stepSeminorm`, `stepL1Seminorm`, `stepEquivKothe`, `stepDelta`, `stepInclCLM`,
  `IsDiscreteSchwartz`, `DiscreteSchwartz`, `DiscreteSchwartz.ofStepCLM`, `DiscreteSchwartz.delta`,
  `DiscreteSchwartz.hasSum_delta_smul`, `DiscreteSchwartz.continuous_seminorm_iff_step`.
- **Multipliers $O_M(\Gamma)$**: `IsDiscreteMultiplier`, `isDiscreteMultiplier_iff_polyGrowth`,
  `mulByMultiplierCLM`, `isDiscreteMultiplier_seminorm_delta`, `summable_norm_mul_seminorm_delta`,
  `absSeminorm`, `le_absSeminorm`, `continuous_absSeminorm`.
-/

@[expose] public section
open Filter Set Topology
open scoped BigOperators ENNReal NNReal
namespace LocallyConvex.PeriodicSchauder
/-! ### Word length on finitely generated subgroups -/

section WordLength

variable {Γ : Type*} [CommGroup Γ]

/-- The finitely generated subgroup $\Lambda_S = \langle S \rangle \le \Gamma$. -/
def fgSubgroup (S : Finset Γ) : Subgroup Γ := Subgroup.closure (S : Set Γ)
/-- Definitional unfolding of `fgSubgroup`. -/
theorem fgSubgroup_def (S : Finset Γ) : fgSubgroup S = Subgroup.closure (S : Set Γ) := rfl
@[simp] theorem mem_fgSubgroup_iff {S : Finset Γ} {γ : Γ} :
    γ ∈ fgSubgroup S ↔ γ ∈ Subgroup.closure (S : Set Γ) := Iff.rfl
/-- Every element of `S` belongs to `fgSubgroup S`. -/
theorem subset_fgSubgroup {S : Finset Γ} {s : Γ} (hs : s ∈ S) : s ∈ fgSubgroup S :=
  Subgroup.subset_closure hs
/-- Monotonicity of `fgSubgroup` with respect to subset inclusion. -/
theorem fgSubgroup_mono {S₁ S₂ : Finset Γ} (h : S₁ ⊆ S₂) : fgSubgroup S₁ ≤ fgSubgroup S₂ :=
  Subgroup.closure_mono (Finset.coe_subset.mpr h)

/-- Every element of `fgSubgroup S` is a finite product $\prod_{s \in S} s^{n(s)}$. -/
theorem exists_coeff_eq_of_mem_fgSubgroup {S : Finset Γ} {γ : Γ} (hγ : γ ∈ fgSubgroup S) :
    ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = γ := by
  classical
  refine Subgroup.closure_induction (p := fun g _ ↦ ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = g)
    (fun x hx ↦ ⟨fun s ↦ if (s : Γ) = x then 1 else 0, by
      rw [Finset.prod_eq_single ⟨x, hx⟩ (fun b _ hb ↦ by
        simp [show (b : Γ) ≠ x from fun h ↦ hb (Subtype.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨nx, hnx⟩ ⟨ny, hny⟩ ↦
      ⟨nx + ny, by simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hnx, hny]⟩)
    (fun _ _ ⟨nx, hnx⟩ ↦
      ⟨-nx, by simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, hnx]⟩) hγ

/-- The word length of `γ : Γ` with respect to `S : Finset Γ`. -/
noncomputable def wordLen (S : Finset Γ) (γ : Γ) : ℕ :=
  sInf { m : ℕ | ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = γ ∧ ∑ s : S, (n s).natAbs = m }
/-- Definitional unfolding of `wordLen`. -/
theorem wordLen_def (S : Finset Γ) (γ : Γ) :
    wordLen S γ =
      sInf { m : ℕ | ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = γ ∧ ∑ s : S, (n s).natAbs = m } := rfl
/-- Every `γ ∈ fgSubgroup S` admits a minimal exponent vector attaining `wordLen S γ`. -/
theorem exists_coeff_wordLen {S : Finset Γ} {γ : Γ} (hγ : γ ∈ fgSubgroup S) :
    ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = γ ∧ ∑ s : S, (n s).natAbs = wordLen S γ := by
  obtain ⟨n₀, hn₀⟩ := exists_coeff_eq_of_mem_fgSubgroup hγ
  exact Nat.sInf_mem
    (s := { m : ℕ | ∃ n : S → ℤ, (∏ s : S, (s : Γ) ^ n s) = γ ∧ ∑ s : S, (n s).natAbs = m })
    ⟨∑ s : S, (n₀ s).natAbs, n₀, hn₀, rfl⟩
/-- Any exponent representation of `γ` upper-bounds `wordLen S γ`. -/
theorem wordLen_le_of_eq {S : Finset Γ} {γ : Γ} (n : S → ℤ) (hn : (∏ s : S, (s : Γ) ^ n s) = γ) :
    wordLen S γ ≤ ∑ s : S, (n s).natAbs := Nat.sInf_le ⟨n, hn, rfl⟩
/-- The identity element has word length `0`. -/
@[simp] theorem wordLen_one (S : Finset Γ) : wordLen S 1 = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa using wordLen_le_of_eq (S := S) (γ := 1) 0 (by simp)
/-- Inversion preserves word length on `fgSubgroup S`. -/
theorem wordLen_inv {S : Finset Γ} {γ : Γ} (hγ : γ ∈ fgSubgroup S) :
    wordLen S γ⁻¹ = wordLen S γ := by
  have hle : ∀ g ∈ fgSubgroup S, wordLen S g⁻¹ ≤ wordLen S g := fun g hg ↦ by
    obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hg
    exact (wordLen_le_of_eq (-n) (by
      simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, hprod])).trans_eq
      (by simpa [Int.natAbs_neg] using hsum)
  exact le_antisymm (hle γ hγ) (by simpa using hle γ⁻¹ (Subgroup.inv_mem _ hγ))
/-- Word length is subadditive under multiplication on `fgSubgroup S`. -/
theorem wordLen_mul_le {S : Finset Γ} {γ₁ γ₂ : Γ}
    (h₁ : γ₁ ∈ fgSubgroup S) (h₂ : γ₂ ∈ fgSubgroup S) :
    wordLen S (γ₁ * γ₂) ≤ wordLen S γ₁ + wordLen S γ₂ := by
  obtain ⟨n₁, hprod₁, hsum₁⟩ := exists_coeff_wordLen h₁
  obtain ⟨n₂, hprod₂, hsum₂⟩ := exists_coeff_wordLen h₂
  exact (wordLen_le_of_eq (n₁ + n₂) (by
    simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hprod₁, hprod₂])).trans <|
    (Finset.sum_le_sum fun s _ ↦ Int.natAbs_add_le (n₁ s) (n₂ s)).trans_eq <| by
      rw [Finset.sum_add_distrib, hsum₁, hsum₂]

/-- Every generator in `S` has word length at most `1`. -/
theorem wordLen_mem_self {S : Finset Γ} {s : Γ} (hs : s ∈ S) : wordLen S s ≤ 1 := by
  classical
  let n : S → ℤ := fun t ↦ if (t : Γ) = s then 1 else 0
  have hne : ∀ b : S, b ≠ ⟨s, hs⟩ → (b : Γ) ≠ s := fun _ hb h ↦ hb (Subtype.ext h)
  refine (wordLen_le_of_eq n ?_).trans_eq ?_
  · rw [Finset.prod_eq_single ⟨s, hs⟩ (fun b _ hb ↦ by simp [n, hne b hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [n]
  · rw [Finset.sum_eq_single ⟨s, hs⟩ (fun b _ hb ↦ by simp [n, hne b hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [n]

/-- Enlarging the generating set cannot increase word length. -/
theorem wordLen_le_of_subset {S₁ S₂ : Finset Γ} (h : S₁ ⊆ S₂) {γ : Γ} (hγ : γ ∈ fgSubgroup S₁) :
    wordLen S₂ γ ≤ wordLen S₁ γ := by
  classical
  obtain ⟨n₁, hprod₁, hsum₁⟩ := exists_coeff_wordLen hγ
  let n₂ : S₂ → ℤ := fun s ↦ if hs : (s : Γ) ∈ S₁ then n₁ ⟨s, hs⟩ else 0
  let ι : S₁ → S₂ := fun s ↦ ⟨s.1, h s.2⟩
  have hprod₂ : (∏ s : S₂, (s : Γ) ^ n₂ s) = γ := hprod₁ ▸
    (Finset.prod_bij_ne_one (fun (s : S₁) _ _ ↦ ι s) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : S₂ → Γ) heq))
      (fun b _ hb ↦
        have hb₁ : (b : Γ) ∈ S₁ := by by_contra hnot; exact hb (by simp [n₂, hnot])
        ⟨⟨b.1, hb₁⟩, Finset.mem_univ _, by simpa [n₂, hb₁] using hb, Subtype.ext rfl⟩)
      (fun a _ _ ↦ by simp [n₂, ι, a.2])).symm
  have hsum₂ : ∑ s : S₂, (n₂ s).natAbs = ∑ s : S₁, (n₁ s).natAbs :=
    (Finset.sum_bij_ne_zero (fun (s : S₁) _ _ ↦ ι s) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : S₂ → Γ) heq))
      (fun b _ hb ↦
        have hb₁ : (b : Γ) ∈ S₁ := by by_contra hnot; exact hb (by simp [n₂, hnot])
        ⟨⟨b.1, hb₁⟩, Finset.mem_univ _, by simpa [n₂, hb₁] using hb, Subtype.ext rfl⟩)
      (fun a _ _ ↦ by simp [n₂, ι, a.2])).symm
  exact (wordLen_le_of_eq n₂ hprod₂).trans_eq (hsum₂.trans hsum₁)

private theorem wordLen_finset_prod_zpow_le {ι : Type*} {S : Finset Γ} (u : Finset ι)
    (f : ι → Γ) (hf : ∀ i ∈ u, f i ∈ fgSubgroup S) (n : ι → ℤ) :
    wordLen S (∏ i ∈ u, f i ^ n i) ≤ ∑ i ∈ u, (n i).natAbs * wordLen S (f i) := by
  classical
  have hzpow : ∀ {g : Γ}, g ∈ fgSubgroup S → ∀ k : ℤ,
      wordLen S (g ^ k) ≤ k.natAbs * wordLen S g := fun {g} hg k ↦ by
    have hnat : ∀ m : ℕ, wordLen S (g ^ m) ≤ m * wordLen S g := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.succ_mul]
        exact (wordLen_mul_le (Subgroup.pow_mem _ hg m) hg).trans (Nat.add_le_add_right ih _)
    cases k with
    | ofNat m => simpa using hnat m
    | negSucc m =>
      rw [zpow_negSucc, Int.natAbs_negSucc, wordLen_inv (Subgroup.pow_mem _ hg (m + 1))]
      exact hnat (m + 1)
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hiu ih =>
    rw [Finset.prod_insert hiu, Finset.sum_insert hiu]
    have hfi := hf i (Finset.mem_insert_self i u)
    have hfu : ∀ j ∈ u, f j ∈ fgSubgroup S := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (wordLen_mul_le (Subgroup.zpow_mem _ hfi _)
      (Subgroup.prod_mem _ fun j hj ↦ Subgroup.zpow_mem _ (hfu j hj) _)).trans
      (Nat.add_le_add (hzpow hfi (n i)) (ih hfu))

private noncomputable def coeffBox (S : Finset Γ) (R : ℕ) : Finset (S → ℤ) := by
  classical exact Fintype.piFinset fun _ : S ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private theorem wordLen_le_subset_image_coeffBox (S : Finset Γ) (R : ℕ) :
    {γ : fgSubgroup S | wordLen S (γ : Γ) ≤ R} ⊆
      (fun n : S → ℤ ↦ (⟨∏ s : S, (s : Γ) ^ n s,
        Subgroup.prod_mem _ fun s _ ↦ Subgroup.zpow_mem _ (subset_fgSubgroup s.2) _⟩ :
          fgSubgroup S)) '' (coeffBox S R : Set (S → ℤ)) := by
  classical
  intro γ hγ; obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen γ.2
  refine ⟨n, ?_, Subtype.ext hprod⟩
  rw [Finset.mem_coe, coeffBox, Fintype.mem_piFinset]; intro s; rw [Finset.mem_Icc]
  have hle : (n s).natAbs ≤ R := (Finset.single_le_sum (f := fun t : S ↦ (n t).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans (hsum.trans_le hγ)
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hle)

/-- Every word-length ball `{γ : fgSubgroup S | wordLen S γ ≤ R}` is finite. -/
theorem finite_wordLen_le (S : Finset Γ) (R : ℕ) :
    {γ : fgSubgroup S | wordLen S (γ : Γ) ≤ R}.Finite :=
  ((coeffBox S R).finite_toSet.image _).subset (wordLen_le_subset_image_coeffBox S R)
/-- Polynomial volume growth of word-length balls:
`#{γ ∈ fgSubgroup S | wordLen S γ ≤ R} ≤ (2 * R + 1) ^ S.card`. -/
theorem ncard_wordLen_le (S : Finset Γ) (R : ℕ) :
    {γ : fgSubgroup S | wordLen S (γ : Γ) ≤ R}.ncard ≤ (2 * R + 1) ^ S.card := by
  have hcard : (coeffBox S R).card = (2 * R + 1) ^ S.card := by
    classical
    rw [coeffBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Int.card_Icc]; congr 1; omega
  exact (Set.ncard_le_ncard (wordLen_le_subset_image_coeffBox S R)
      ((coeffBox S R).finite_toSet.image _)).trans <|
    (Set.ncard_image_le (coeffBox S R).finite_toSet).trans_eq <|
      (Set.ncard_coe_finset _).trans hcard

/-- Summability of `(1 + wordLen S γ) ^ (-p)` over `fgSubgroup S` for `p ≥ S.card + 2`. -/
theorem summable_inv_one_add_wordLen_pow (S : Finset Γ) {p : ℕ} (hp : S.card + 2 ≤ p) :
    Summable (fun γ : fgSubgroup S ↦ ((1 + (wordLen S (γ : Γ) : ℝ)) ^ p)⁻¹) := by
  rw [summable_partition (fun _ ↦ by positivity)
    (s := fun R : ℕ ↦ {γ : fgSubgroup S | wordLen S (γ : Γ) = R})
    fun γ ↦ ⟨wordLen S (γ : Γ), rfl, fun _ hR ↦ hR.symm⟩]
  have hfin : ∀ R : ℕ, {γ : fgSubgroup S | wordLen S (γ : Γ) = R}.Finite := fun R ↦
    (finite_wordLen_le S R).subset fun _ hγ ↦ le_of_eq hγ
  refine ⟨fun R ↦ (hfin R).summable (fun γ : fgSubgroup S ↦ ((1 + (wordLen S (γ : Γ) : ℝ)) ^ p)⁻¹),
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
      ((2 : ℝ) ^ S.card)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun R ↦ ?_⟩
  have hshell : ∑' γ : {γ : fgSubgroup S | wordLen S (γ : Γ) = R},
      ((1 + (wordLen S ((γ : fgSubgroup S) : Γ) : ℝ)) ^ p)⁻¹ =
      ({γ : fgSubgroup S | wordLen S (γ : Γ) = R}.ncard : ℝ) * ((1 + (R : ℝ)) ^ p)⁻¹ := by
    classical
    let _ : Fintype {γ : fgSubgroup S | wordLen S (γ : Γ) = R} := (hfin R).fintype
    rw [tsum_fintype]
    simp_rw [show ∀ γ : {γ : fgSubgroup S | wordLen S (γ : Γ) = R},
      ((1 + (wordLen S ((γ : fgSubgroup S) : Γ) : ℝ)) ^ p)⁻¹ = ((1 + (R : ℝ)) ^ p)⁻¹ from
      fun γ ↦ by rw [γ.2], Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1; exact_mod_cast (Nat.card_eq_fintype_card.symm :
      Fintype.card {γ : fgSubgroup S | wordLen S (γ : Γ) = R} =
        {γ : fgSubgroup S | wordLen S (γ : Γ) = R}.ncard)
  rw [hshell, show ((R + 1 : ℕ) : ℝ) = 1 + (R : ℝ) by push_cast; ring]
  have hcard : ({γ : fgSubgroup S | wordLen S (γ : Γ) = R}.ncard : ℝ) ≤
      (2 * (R : ℝ) + 1) ^ S.card := by
    exact_mod_cast (Set.ncard_le_ncard (fun _ hγ ↦ le_of_eq hγ) (finite_wordLen_le S R)).trans
      (ncard_wordLen_le S R)
  have h1R : (1 : ℝ) ≤ 1 + (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h1R_pos : (0 : ℝ) < 1 + (R : ℝ) := by positivity
  have h2R : 2 * (R : ℝ) + 1 ≤ 2 * (1 + (R : ℝ)) := by linarith
  have hpow_le : (1 + (R : ℝ)) ^ (S.card + 2) ≤ (1 + (R : ℝ)) ^ p := pow_le_pow_right₀ h1R hp
  calc ({γ : fgSubgroup S | wordLen S (γ : Γ) = R}.ncard : ℝ) * ((1 + (R : ℝ)) ^ p)⁻¹
      ≤ (2 * (R : ℝ) + 1) ^ S.card * ((1 + (R : ℝ)) ^ (S.card + 2))⁻¹ := by gcongr
    _ ≤ (2 * (1 + (R : ℝ))) ^ S.card * ((1 + (R : ℝ)) ^ (S.card + 2))⁻¹ := by gcongr
    _ = (2 : ℝ) ^ S.card * ((1 + (R : ℝ)) ^ 2)⁻¹ := by
        rw [mul_pow, pow_add, mul_inv]; field_simp [h1R_pos.ne']

private def l1NormZ {d : ℕ} (v : Fin d → ℤ) : ℝ := ∑ i : Fin d, ((v i).natAbs : ℝ)

private theorem exists_l1NormZ_le_of_injective {d₁ d₂ : ℕ}
    (A : (Fin d₁ → ℤ) →ₗ[ℤ] (Fin d₂ → ℤ)) (hA : Function.Injective A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin d₁ → ℤ, l1NormZ v ≤ C * l1NormZ (A v) := by
  classical
  let M : Matrix (Fin d₂) (Fin d₁) ℤ := LinearMap.toMatrix' A
  let AQ : (Fin d₁ → ℚ) →ₗ[ℚ] (Fin d₂ → ℚ) := Matrix.toLin' (M.map (Int.castRingHom ℚ))
  have hAQ : ∀ (v : Fin d₁ → ℤ) (j : Fin d₂), AQ (fun i ↦ (v i : ℚ)) j = ((A v j : ℤ) : ℚ) :=
    fun v j ↦ by
      have hMv : M.mulVec v = A v := by
        change Matrix.toLin' (LinearMap.toMatrix' A) v = A v; rw [Matrix.toLin'_toMatrix']
      rw [← hMv]; simp only [AQ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom]; push_cast; rfl
  have hAQ_inj : Function.Injective AQ := by
    rw [injective_iff_map_eq_zero]; intro w hw
    let D : ℕ := ∏ i : Fin d₁, (w i).den
    have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (w i).den_pos).ne'
    let v : Fin d₁ → ℤ := fun i ↦ (w i).num * ((∏ j ∈ Finset.univ.erase i, (w j).den : ℕ) : ℤ)
    have hv : ∀ i : Fin d₁, (v i : ℚ) = (D : ℚ) * w i := fun i ↦ by
      have hp : D = (w i).den * ∏ j ∈ Finset.univ.erase i, (w j).den :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ (w j).den) (Finset.mem_univ i)).symm
      have hm : ((w i).den : ℚ) * w i = ((w i).num : ℚ) :=
        (congrArg (((w i).den : ℚ) * ·) (Rat.num_div_den (w i)).symm).trans
          (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (w i).den_pos.ne'))
      calc (v i : ℚ)
          = (((w i).den : ℚ) * w i) * ((∏ j ∈ Finset.univ.erase i, (w j).den : ℕ) : ℚ) := by
            simp [v, hm]
        _ = (D : ℚ) * w i := by rw [hp, Nat.cast_mul]; ring
    have hv0 : v = 0 := hA <| (funext fun j ↦ Int.cast_eq_zero.mp (by
      rw [← hAQ v j, show (fun i ↦ (v i : ℚ)) = (D : ℚ) • w from funext hv,
        map_smul, hw, smul_zero, Pi.zero_apply])).trans (map_zero A).symm
    exact funext fun i ↦ (mul_eq_zero.mp (by
      rw [← hv i, hv0, Pi.zero_apply, Int.cast_zero])).resolve_left hD
  obtain ⟨B, hB⟩ := AQ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hAQ_inj)
  let N : Matrix (Fin d₁) (Fin d₂) ℚ := LinearMap.toMatrix' B
  refine ⟨∑ i : Fin d₁, ∑ j : Fin d₂, |((N i j : ℚ) : ℝ)|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
  have hBv : ((v i : ℤ) : ℚ) = ∑ j : Fin d₂, N i j * ((A v j : ℤ) : ℚ) := by
    have hleft := congrFun (LinearMap.congr_fun hB (fun k ↦ (v k : ℚ))) i
    have hBN : B (AQ (fun k ↦ (v k : ℚ))) = N.mulVec (AQ (fun k ↦ (v k : ℚ))) := by
      change B _ = Matrix.toLin' (LinearMap.toMatrix' B) _; rw [Matrix.toLin'_toMatrix']
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hBN] at hleft
    rw [← hleft]; change ∑ j : Fin d₂, N i j * AQ (fun k ↦ (v k : ℚ)) j = _
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hAQ]
  have hR : ((v i : ℤ) : ℝ) = ∑ j : Fin d₂, ((N i j : ℚ) : ℝ) * ((A v j : ℤ) : ℝ) := by
    simpa using congrArg (Rat.cast (K := ℝ)) hBv
  calc ((v i).natAbs : ℝ) = |((v i : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ ∑ j : Fin d₂, |((N i j : ℚ) : ℝ) * ((A v j : ℤ) : ℝ)| := hR ▸ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d₂, |((N i j : ℚ) : ℝ)| * ((A v j).natAbs : ℝ) := Finset.sum_congr rfl fun j _ ↦
        by rw [abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ ≤ ∑ j : Fin d₂, |((N i j : ℚ) : ℝ)| * l1NormZ (A v) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k : Fin d₂ ↦ ((A v k).natAbs : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j : Fin d₂, |((N i j : ℚ) : ℝ)|) * l1NormZ (A v) := (Finset.sum_mul _ _ _).symm

private theorem exists_free_prod_finite_wordLen (S : Finset Γ) :
    ∃ (d : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T)
      (e : Additive (fgSubgroup S) ≃+ (Fin d → ℤ) × T) (C₁ C₂ : ℝ),
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ g : fgSubgroup S, (wordLen S (g : Γ) : ℝ) ≤ C₁ * (l1NormZ (e (Additive.ofMul g)).1 + 1)) ∧
      (∀ g : fgSubgroup S, l1NormZ (e (Additive.ofMul g)).1 ≤ C₂ * (wordLen S (g : Γ) : ℝ)) := by
  classical
  have hfgAdd : AddGroup.FG (Additive (fgSubgroup S)) := by
    rw [AddGroup.fg_iff]
    let f : S → Additive (fgSubgroup S) := fun s ↦ Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩
    refine ⟨Set.range f, eq_top_iff.mpr fun x _ ↦ ?_, Set.finite_range f⟩
    obtain ⟨n, hprod⟩ := exists_coeff_eq_of_mem_fgSubgroup (Additive.toMul x).2
    have hx : x = ∑ s : S, n s • f s := Additive.toMul.injective <| Subtype.ext <| by
      have h1 : Additive.toMul (∑ s : S, n s • f s) =
          ∏ s : S, (⟨s.1, subset_fgSubgroup s.2⟩ : fgSubgroup S) ^ n s := by
        rw [toMul_sum]; exact Finset.prod_congr rfl fun s _ ↦ by rw [toMul_zsmul, toMul_ofMul]
      rw [h1]; simpa using hprod.symm
    exact hx ▸ AddSubgroup.sum_mem _ fun s _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self s)) _
  obtain ⟨d, ι, hι, p, hp, exp, ⟨e₀⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive (fgSubgroup S))
  let T : Type := DirectSum ι (fun i : ι ↦ ZMod (p i ^ exp i))
  have : ∀ i : ι, NeZero (p i ^ exp i) := fun i ↦ ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let e : Additive (fgSubgroup S) ≃+ (Fin d → ℤ) × T :=
    e₀.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl T))
  let basisImg : Fin d → fgSubgroup S := fun i ↦
    Additive.toMul (e.symm (Pi.single i (1 : ℤ), (0 : T)))
  let _ : Fintype T := Fintype.ofFinite T
  let cFree : ℝ := ∑ i : Fin d, (wordLen S (basisImg i : Γ) : ℝ)
  let cTors : ℝ := ∑ t : T, (wordLen S ((Additive.toMul (e.symm (0, t)) : fgSubgroup S) : Γ) : ℝ)
  let C₁ : ℝ := max cFree cTors
  let C₂ : ℝ := ∑ s : S, l1NormZ (e (Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩)).1
  refine ⟨d, T, inferInstance, inferInstance, e, C₁, C₂,
    le_trans (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (le_max_left _ _),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, fun g ↦ ?_,
    fun g ↦ ?_⟩
  · set v := (e (Additive.ofMul g)).1; set t := (e (Additive.ofMul g)).2
    have hdecomp : Additive.ofMul g =
        (∑ i : Fin d, v i • e.symm (Pi.single i (1 : ℤ), (0 : T))) + e.symm (0, t) := by
      apply e.injective; rw [map_add, map_sum, e.apply_symm_apply]
      apply Prod.ext
      · funext j; rw [Prod.fst_add, Prod.fst_sum]
        simp [map_zsmul, e.apply_symm_apply, Pi.single_apply, v]
      · rw [Prod.snd_add, Prod.snd_sum]; simp [map_zsmul, e.apply_symm_apply, t]
    have hg_sub : g = (∏ i : Fin d, basisImg i ^ v i) * Additive.toMul (e.symm (0, t)) :=
      Additive.ofMul.injective (by
        rw [ofMul_mul, ofMul_prod]; simp_rw [ofMul_zpow, basisImg, ofMul_toMul]; exact hdecomp)
    have hg_mul : (g : Γ) = (∏ i : Fin d, (basisImg i : Γ) ^ v i) *
        ((Additive.toMul (e.symm (0, t)) : fgSubgroup S) : Γ) := by
      simpa using congrArg (Subtype.val : fgSubgroup S → Γ) hg_sub
    have hmul_R : (wordLen S (g : Γ) : ℝ) ≤
        (∑ i : Fin d, ((v i).natAbs : ℝ) * (wordLen S (basisImg i : Γ) : ℝ)) +
          (wordLen S ((Additive.toMul (e.symm (0, t)) : fgSubgroup S) : Γ) : ℝ) := by
      have hm1 : (∏ i : Fin d, (basisImg i : Γ) ^ v i) ∈ fgSubgroup S :=
        Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ (basisImg i).2 _
      have hle := (wordLen_mul_le hm1 (Additive.toMul (e.symm (0, t))).2).trans
        (Nat.add_le_add_right (wordLen_finset_prod_zpow_le Finset.univ
          (fun i ↦ (basisImg i : Γ)) (fun i _ ↦ (basisImg i).2) v) _)
      rw [← hg_mul] at hle; exact_mod_cast hle
    have h1 : (∑ i : Fin d, ((v i).natAbs : ℝ) * (wordLen S (basisImg i : Γ) : ℝ)) ≤
        cFree * l1NormZ v := by
      rw [mul_comm, l1NormZ, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j : Fin d ↦ (wordLen S (basisImg j : Γ) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)) (Nat.cast_nonneg _)
    have h2 : (wordLen S ((Additive.toMul (e.symm (0, t)) : fgSubgroup S) : Γ) : ℝ) ≤ cTors :=
      Finset.single_le_sum (f := fun u : T ↦
        (wordLen S ((Additive.toMul (e.symm (0, u)) : fgSubgroup S) : Γ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ t)
    have hv_nn : 0 ≤ l1NormZ v := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc (wordLen S (g : Γ) : ℝ) ≤ cFree * l1NormZ v + cTors := by linarith
      _ ≤ C₁ * l1NormZ v + C₁ := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left cFree cTors) hv_nn) (le_max_right cFree cTors)
      _ = C₁ * (l1NormZ v + 1) := by ring
  · obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen g.2
    have hadd : (e (Additive.ofMul g)).1 =
        ∑ s : S, n s • (e (Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩)).1 := by
      have hsub : g = ∏ s : S, (⟨s.1, subset_fgSubgroup s.2⟩ : fgSubgroup S) ^ n s :=
        Subtype.ext (by simpa using hprod.symm)
      rw [hsub, ofMul_prod, map_sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [ofMul_zpow, map_zsmul, Prod.smul_fst]
    have hsum_le : ∀ (u : Finset S) (f : S → Fin d → ℤ),
        l1NormZ (∑ s ∈ u, f s) ≤ ∑ s ∈ u, l1NormZ (f s) := fun u f ↦ by
      induction u using Finset.induction_on with
      | empty => simp [l1NormZ]
      | insert s u hsu ih =>
        rw [Finset.sum_insert hsu, Finset.sum_insert hsu]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq Finset.sum_add_distrib |>.trans
          (add_le_add_right ih _)
        exact_mod_cast Int.natAbs_add_le (f s i) ((∑ x ∈ u, f x) i)
    rw [hadd]
    calc l1NormZ (∑ s : S, n s • (e (Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩)).1)
        ≤ ∑ s : S, l1NormZ (n s • (e (Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩)).1) :=
          hsum_le Finset.univ _
      _ = ∑ s : S, ((n s).natAbs : ℝ) *
            l1NormZ (e (Additive.ofMul ⟨s.1, subset_fgSubgroup s.2⟩)).1 :=
          Finset.sum_congr rfl fun s _ ↦ by
            simp only [l1NormZ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              change (((n s * _).natAbs : ℕ) : ℝ) = _; rw [Int.natAbs_mul, Nat.cast_mul]
      _ ≤ ∑ s : S, ((n s).natAbs : ℝ) * C₂ := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun t : S ↦
            l1NormZ (e (Additive.ofMul ⟨t.1, subset_fgSubgroup t.2⟩)).1)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (Finset.mem_univ s)) (Nat.cast_nonneg _)
      _ = C₂ * (wordLen S (g : Γ) : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]; congr 1; exact_mod_cast hsum

/-- **Subgroup undistortedness**: whenever `fgSubgroup S₁ ≤ fgSubgroup S₂`, `1 + wordLen S₁` is
bounded by a constant multiple of `1 + wordLen S₂` on `fgSubgroup S₁`. -/
theorem exists_one_add_wordLen_le_of_fgSubgroup_le {S₁ S₂ : Finset Γ}
    (h : fgSubgroup S₁ ≤ fgSubgroup S₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ ∈ fgSubgroup S₁,
      1 + (wordLen S₁ γ : ℝ) ≤ C * (1 + (wordLen S₂ γ : ℝ)) := by
  obtain ⟨d₁, T₁, _, hfin₁, e₁, C₁, _, hC₁, _, hlen₁_le, _⟩ := exists_free_prod_finite_wordLen S₁
  obtain ⟨d₂, T₂, _, hfin₂, e₂, _, C₂, _, hC₂, _, hnorm₂_le⟩ := exists_free_prod_finite_wordLen S₂
  let incl : Additive (fgSubgroup S₁) →+ Additive (fgSubgroup S₂) :=
    MonoidHom.toAdditive (Subgroup.inclusion h)
  have hincl_inj : Function.Injective incl := Subgroup.inclusion_injective h
  let A : (Fin d₁ → ℤ) →ₗ[ℤ] (Fin d₂ → ℤ) :=
    ((AddMonoidHom.fst (Fin d₂ → ℤ) T₂).comp (e₂.toAddMonoidHom.comp (incl.comp
      (e₁.symm.toAddMonoidHom.comp (AddMonoidHom.inl (Fin d₁ → ℤ) T₁))))).toIntLinearMap
  have hfin_kill : ∀ {G : Type} [AddCommGroup G] [Fintype G] (x : G), Fintype.card G • x = 0 :=
    fun {G} _ _ x ↦ by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := x)
      rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hT_zero : ∀ t : T₁, (e₂ (incl (e₁.symm (0, t)))).1 = 0 := fun t ↦ by
    let _ : Fintype T₁ := Fintype.ofFinite T₁
    have hN0 : Fintype.card T₁ • (e₂ (incl (e₁.symm (0, t)))).1 = 0 := by
      have h2 := congrArg (fun x ↦ (e₂ (incl (e₁.symm x))).1)
        (Prod.ext (nsmul_zero _) (hfin_kill t) :
          Fintype.card T₁ • ((0 : Fin d₁ → ℤ), t) = (0, 0))
      have h0 : (e₂ (incl (e₁.symm (0, 0)))).1 = 0 := by
        change (e₂ (incl (e₁.symm (0 : (Fin d₁ → ℤ) × T₁)))).1 = 0; simp
      rw [map_nsmul, map_nsmul, map_nsmul, Prod.smul_fst, h0] at h2; exact h2
    exact funext fun j ↦
      (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using congrFun hN0 j)).resolve_left
        (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨t⟩).ne')
  have hA_eq : ∀ g : fgSubgroup S₁,
      A (e₁ (Additive.ofMul g)).1 = (e₂ (incl (Additive.ofMul g))).1 := fun g ↦ by
    set v := (e₁ (Additive.ofMul g)).1; set t := (e₁ (Additive.ofMul g)).2
    have hg : Additive.ofMul g = e₁.symm (v, 0) + e₁.symm (0, t) :=
      e₁.injective (by rw [map_add, e₁.apply_symm_apply, e₁.apply_symm_apply]; simp [v, t])
    rw [hg, map_add, map_add, Prod.fst_add, hT_zero t, add_zero]; rfl
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let _ : Fintype T₂ := Fintype.ofFinite T₂
    have hMv0 : Fintype.card T₂ • (v, (0 : T₁)) = (0, 0) :=
      e₁.symm.injective <| hincl_inj <| e₂.injective <| by
        have h0 : e₂ (incl (e₁.symm (0, 0))) = 0 := by
          change e₂ (incl (e₁.symm (0 : (Fin d₁ → ℤ) × T₁))) = 0; simp
        rw [map_nsmul, map_nsmul, map_nsmul, h0]
        exact Prod.ext (by simp [show (e₂ (incl (e₁.symm (v, 0)))).1 = 0 from hv]) (hfin_kill _)
    exact funext fun i ↦ (mul_eq_zero.mp (by
      simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hMv0) i)).resolve_left
      (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨(0 : T₂)⟩).ne')
  obtain ⟨K, hK, hKA⟩ := exists_l1NormZ_le_of_injective A hA_inj
  refine ⟨max 1 (1 + C₁ + C₁ * K * C₂), le_max_left _ _, fun γ hγ ↦ ?_⟩
  let g₁ : fgSubgroup S₁ := ⟨γ, hγ⟩; let g₂ : fgSubgroup S₂ := ⟨γ, h hγ⟩
  have h1 := hlen₁_le g₁
  have h2 : l1NormZ (e₁ (Additive.ofMul g₁)).1 ≤ K * (C₂ * (wordLen S₂ γ : ℝ)) := by
    have hKA1 : l1NormZ (e₁ (Additive.ofMul g₁)).1 ≤
        K * l1NormZ (e₂ (incl (Additive.ofMul g₁))).1 := by
      simpa only [hA_eq g₁] using hKA (e₁ (Additive.ofMul g₁)).1
    exact hKA1.trans (mul_le_mul_of_nonneg_left (hnorm₂_le g₂) hK)
  have hbound : 1 + (wordLen S₁ γ : ℝ) ≤ (1 + C₁ + C₁ * K * C₂) * (1 + (wordLen S₂ γ : ℝ)) := by
    have hw2 : (0 : ℝ) ≤ (wordLen S₂ γ : ℝ) := Nat.cast_nonneg _
    have hC₁K : 0 ≤ C₁ * K * C₂ := by positivity
    nlinarith
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end WordLength

/-! ### Step Fréchet nuclear spaces $S(\Lambda_S)$ -/

section StepSpace

variable {Γ : Type*} [CommGroup Γ]

/-- Rapid-decay predicate `IsRapidDecayOn S a` on `fgSubgroup S`. -/
def IsRapidDecayOn (S : Finset Γ) (a : Γ → ℂ) : Prop :=
  (∀ γ, γ ∉ fgSubgroup S → a γ = 0) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ γ ∈ fgSubgroup S, (1 + (wordLen S γ : ℝ)) ^ k * ‖a γ‖ ≤ C
/-- Definitional unfolding of `IsRapidDecayOn`. -/
theorem isRapidDecayOn_def (S : Finset Γ) (a : Γ → ℂ) :
    IsRapidDecayOn S a =
      ((∀ γ, γ ∉ fgSubgroup S → a γ = 0) ∧
        ∀ k : ℕ, ∃ C : ℝ, ∀ γ ∈ fgSubgroup S, (1 + (wordLen S γ : ℝ)) ^ k * ‖a γ‖ ≤ C) := rfl
@[simp] theorem isRapidDecayOn_iff {S : Finset Γ} {a : Γ → ℂ} :
    IsRapidDecayOn S a ↔
      (∀ γ, γ ∉ fgSubgroup S → a γ = 0) ∧
        ∀ k : ℕ, ∃ C : ℝ, ∀ γ ∈ fgSubgroup S, (1 + (wordLen S γ : ℝ)) ^ k * ‖a γ‖ ≤ C := Iff.rfl
/-- The Köthe matrix `stepKotheMatrix S γ k = (1 + wordLen S γ) ^ k` on `fgSubgroup S`. -/
noncomputable def stepKotheMatrix (S : Finset Γ) (γ : fgSubgroup S) (k : ℕ) : ℝ :=
  (1 + (wordLen S (γ : Γ) : ℝ)) ^ k
@[simp] theorem stepKotheMatrix_apply (S : Finset Γ) (γ : fgSubgroup S) (k : ℕ) :
    stepKotheMatrix S γ k = (1 + (wordLen S (γ : Γ) : ℝ)) ^ k := rfl
/-- `stepKotheMatrix S` is a Köthe matrix on `fgSubgroup S`. -/
theorem isKotheMatrix_stepKotheMatrix (S : Finset Γ) :
    KotheSeqSpace.IsKotheMatrix (stepKotheMatrix S) :=
  ⟨fun γ k ↦ by rw [stepKotheMatrix_apply]; positivity,
    fun γ _ _ hkm ↦
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S (γ : Γ))]) hkm,
    fun _ ↦ ⟨0, by simp⟩⟩
/-- Canonical `ValidParams` instance for `stepKotheMatrix S` at `p = 1`. -/
instance instValidParamsStepKotheMatrix (S : Finset Γ) :
    KotheSeqSpace.ValidParams (stepKotheMatrix S) 1 :=
  ⟨isKotheMatrix_stepKotheMatrix S, Or.inr le_rfl⟩

/-- Equivalence between `IsRapidDecayOn S` and $\ell^1$-Köthe summability. -/
theorem isRapidDecayOn_iff_summable (S : Finset Γ) (a : Γ → ℂ) :
    IsRapidDecayOn S a ↔
      (∀ γ, γ ∉ fgSubgroup S → a γ = 0) ∧
        ∀ k : ℕ, Summable (fun γ : fgSubgroup S ↦ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖) := by
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦
    ⟨∑' γ : fgSubgroup S, (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖, fun γ hγ ↦
      (h k).le_tsum ⟨γ, hγ⟩ fun _ _ ↦ by positivity⟩⟩
  obtain ⟨C, hC⟩ := h (k + (S.card + 2)); let C' : ℝ := max C 0
  refine ((summable_inv_one_add_wordLen_pow S (p := S.card + 2) le_rfl).mul_left C').of_nonneg_of_le
    (fun _ ↦ by positivity) fun γ ↦ ?_
  have hp : (0 : ℝ) < (1 + (wordLen S (γ : Γ) : ℝ)) ^ (S.card + 2) := by positivity
  have hb : (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖ *
      (1 + (wordLen S (γ : Γ) : ℝ)) ^ (S.card + 2) ≤ C' := by
    have h1 := (hC γ γ.2).trans (le_max_left C 0); rwa [pow_add, mul_right_comm] at h1
  calc (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖
      = ((1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖ *
          (1 + (wordLen S (γ : Γ) : ℝ)) ^ (S.card + 2)) *
          ((1 + (wordLen S (γ : Γ) : ℝ)) ^ (S.card + 2))⁻¹ := by field_simp [hp.ne']
    _ ≤ C' * ((1 + (wordLen S (γ : Γ) : ℝ)) ^ (S.card + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hb (by positivity)

/-- Step Bruhat–Schwartz space $S(\Lambda_S)$ of rapidly decaying functions on `fgSubgroup S`. -/
@[ext]
structure DiscreteSchwartzStep (S : Finset Γ) where
  /-- The underlying function `Γ → ℂ`. -/
  toFun : Γ → ℂ
  /-- Proof of support in `fgSubgroup S` and rapid decay with respect to `wordLen S`. -/
  rapidDecay : IsRapidDecayOn S toFun

namespace DiscreteSchwartzStep

/-- Coercion of `DiscreteSchwartzStep S` to `Γ → ℂ`. -/
instance instCoeFun {S : Finset Γ} : CoeFun (DiscreteSchwartzStep S) (fun _ ↦ Γ → ℂ) :=
  ⟨DiscreteSchwartzStep.toFun⟩
@[simp] theorem coe_mk {S : Finset Γ} (f : Γ → ℂ) (hf : IsRapidDecayOn S f) :
    ⇑(DiscreteSchwartzStep.mk f hf : DiscreteSchwartzStep S) = f := rfl
/-- Coordinatewise extensionality for `DiscreteSchwartzStep S`. -/
theorem ext_of_forall {S : Finset Γ} {a b : DiscreteSchwartzStep S} (h : ∀ γ : Γ, a γ = b γ) :
    a = b := DiscreteSchwartzStep.ext (funext h)
/-- Every element of `DiscreteSchwartzStep S` vanishes outside `fgSubgroup S`. -/
theorem apply_eq_zero_of_notMem {S : Finset Γ} (a : DiscreteSchwartzStep S) {γ : Γ}
    (hγ : γ ∉ fgSubgroup S) : a γ = 0 := a.rapidDecay.1 γ hγ
/-- Every element of `DiscreteSchwartzStep S` has summable weighted $\ell^1$ series. -/
theorem summable_weight_mul_norm {S : Finset Γ} (a : DiscreteSchwartzStep S) (k : ℕ) :
    Summable (fun γ : fgSubgroup S ↦ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖) :=
  ((isRapidDecayOn_iff_summable S a.toFun).mp a.rapidDecay).2 k
/-- Zero element of `DiscreteSchwartzStep S`. -/
instance instZero {S : Finset Γ} : Zero (DiscreteSchwartzStep S) :=
  ⟨⟨0, fun _ _ ↦ rfl, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩⟩
/-- Inhabited instance for `DiscreteSchwartzStep S`. -/
instance instInhabited {S : Finset Γ} : Inhabited (DiscreteSchwartzStep S) := ⟨0⟩
@[simp] theorem coe_zero {S : Finset Γ} (γ : Γ) : (0 : DiscreteSchwartzStep S) γ = 0 := rfl
/-- Pointwise addition on `DiscreteSchwartzStep S`. -/
instance instAdd {S : Finset Γ} : Add (DiscreteSchwartzStep S) where
  add a b := ⟨a.toFun + b.toFun,
    fun γ hγ ↦ by simp [a.apply_eq_zero_of_notMem hγ, b.apply_eq_zero_of_notMem hγ],
    fun k ↦ let ⟨Ca, hCa⟩ := a.rapidDecay.2 k; let ⟨Cb, hCb⟩ := b.rapidDecay.2 k
      ⟨Ca + Cb, fun γ hγ ↦ by
        change (1 + (wordLen S γ : ℝ)) ^ k * ‖a γ + b γ‖ ≤ Ca + Cb
        have h1 := mul_le_mul_of_nonneg_left (norm_add_le (a γ) (b γ))
          (by positivity : 0 ≤ (1 + (wordLen S γ : ℝ)) ^ k)
        linarith [hCa γ hγ, hCb γ hγ]⟩⟩
@[simp] theorem coe_add {S : Finset Γ} (a b : DiscreteSchwartzStep S) (γ : Γ) :
    (a + b) γ = a γ + b γ := rfl
/-- Pointwise negation on `DiscreteSchwartzStep S`. -/
instance instNeg {S : Finset Γ} : Neg (DiscreteSchwartzStep S) where
  neg a := ⟨-a.toFun, fun γ hγ ↦ by simp [a.apply_eq_zero_of_notMem hγ],
    fun k ↦ let ⟨C, hC⟩ := a.rapidDecay.2 k
      ⟨C, fun γ hγ ↦ by simpa only [Pi.neg_apply, norm_neg] using hC γ hγ⟩⟩
@[simp] theorem coe_neg {S : Finset Γ} (a : DiscreteSchwartzStep S) (γ : Γ) : (-a) γ = -a γ := rfl
/-- Pointwise subtraction on `DiscreteSchwartzStep S`. -/
instance instSub {S : Finset Γ} : Sub (DiscreteSchwartzStep S) where
  sub a b := ⟨a.toFun - b.toFun,
    fun γ hγ ↦ by simp [a.apply_eq_zero_of_notMem hγ, b.apply_eq_zero_of_notMem hγ],
    fun k ↦ let ⟨Ca, hCa⟩ := a.rapidDecay.2 k; let ⟨Cb, hCb⟩ := b.rapidDecay.2 k
      ⟨Ca + Cb, fun γ hγ ↦ by
        change (1 + (wordLen S γ : ℝ)) ^ k * ‖a γ - b γ‖ ≤ Ca + Cb
        have h1 := mul_le_mul_of_nonneg_left (norm_sub_le (a γ) (b γ))
          (by positivity : 0 ≤ (1 + (wordLen S γ : ℝ)) ^ k)
        linarith [hCa γ hγ, hCb γ hγ]⟩⟩
@[simp] theorem coe_sub {S : Finset Γ} (a b : DiscreteSchwartzStep S) (γ : Γ) :
    (a - b) γ = a γ - b γ := rfl
/-- Pointwise scalar multiplication on `DiscreteSchwartzStep S`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] {S : Finset Γ} :
    SMul R (DiscreteSchwartzStep S) where
  smul r a := ⟨fun γ ↦ r • a.toFun γ, fun γ hγ ↦ by simp [a.apply_eq_zero_of_notMem hγ],
    fun k ↦ let ⟨C, hC⟩ := a.rapidDecay.2 k
      ⟨‖r • (1 : ℂ)‖ * max C 0, fun γ hγ ↦ by
        change (1 + (wordLen S γ : ℝ)) ^ k * ‖r • a γ‖ ≤ _
        rw [show r • a γ = (r • (1 : ℂ)) * a γ by rw [smul_mul_assoc, one_mul], norm_mul,
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((hC γ hγ).trans (le_max_left C 0)) (norm_nonneg _)⟩⟩
@[simp] theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] {S : Finset Γ}
    (r : R) (a : DiscreteSchwartzStep S) (γ : Γ) : (r • a) γ = r • a γ := rfl
/-- Additive commutative group structure on `DiscreteSchwartzStep S`. -/
instance instAddCommGroup {S : Finset Γ} : AddCommGroup (DiscreteSchwartzStep S) :=
  Function.Injective.addCommGroup (fun a : DiscreteSchwartzStep S ↦ (a : Γ → ℂ))
    (fun _ _ h ↦ DiscreteSchwartzStep.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Module structure on `DiscreteSchwartzStep S` over any `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] {S : Finset Γ} :
    Module R (DiscreteSchwartzStep S) :=
  Function.Injective.module R
    { toFun := fun a : DiscreteSchwartzStep S ↦ (a : Γ → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ DiscreteSchwartzStep.ext h) (fun _ _ ↦ rfl)
/-- Scalar tower instance on `DiscreteSchwartzStep S`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] {S : Finset Γ} :
    IsScalarTower R₁ R₂ (DiscreteSchwartzStep S) where
  smul_assoc r₁ r₂ a := ext_of_forall fun γ ↦ smul_assoc r₁ r₂ (a γ)

/-- The `ℂ`-linear equivalence `DiscreteSchwartzStep S ≃ₗ[ℂ] KotheSeqSpace`. -/
noncomputable def toKotheLinearEquiv (S : Finset Γ) :
    DiscreteSchwartzStep S ≃ₗ[ℂ] KotheSeqSpace ℂ (stepKotheMatrix S) 1 where
  toFun a := ⟨fun γ : fgSubgroup S ↦ a γ,
    (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr fun k ↦ by
      simpa only [Real.rpow_one, stepKotheMatrix_apply, mul_comm] using
        a.summable_weight_mul_norm k⟩
  invFun x := ⟨fun γ ↦ by classical exact if hγ : γ ∈ fgSubgroup S then x ⟨γ, hγ⟩ else 0,
    (isRapidDecayOn_iff_summable S _).mpr ⟨fun γ hγ ↦ by classical simp [hγ], fun k ↦
      ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k).congr fun γ ↦ by
        classical simp [γ.2, mul_comm]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := KotheSeqSpace.ext_of_forall fun _ ↦ rfl
  left_inv a := by
    classical refine ext_of_forall fun γ ↦ ?_
    by_cases hγ : γ ∈ fgSubgroup S <;> simp [hγ, a.apply_eq_zero_of_notMem]
  right_inv x := by classical exact KotheSeqSpace.ext_of_forall fun γ ↦ by simp [γ.2]
/-- Canonical uniform structure on `DiscreteSchwartzStep S` pulled back from `KotheSeqSpace`. -/
noncomputable instance instUniformSpace {S : Finset Γ} : UniformSpace (DiscreteSchwartzStep S) :=
  UniformSpace.comap (toKotheLinearEquiv S) inferInstance
/-- `DiscreteSchwartzStep S` is a uniform additive group. -/
instance instIsUniformAddGroup {S : Finset Γ} : IsUniformAddGroup (DiscreteSchwartzStep S) :=
  IsUniformAddGroup.comap (toKotheLinearEquiv S).toAddMonoidHom

end DiscreteSchwartzStep

/-- Canonical topological linear isomorphism
`DiscreteSchwartzStep S ≃L[ℂ] KotheSeqSpace ℂ (stepKotheMatrix S) 1`. -/
noncomputable def stepEquivKothe (S : Finset Γ) :
    DiscreteSchwartzStep S ≃L[ℂ] KotheSeqSpace ℂ (stepKotheMatrix S) 1 where
  toLinearEquiv := DiscreteSchwartzStep.toKotheLinearEquiv S
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <|
    (continuous_id : Continuous (id : KotheSeqSpace ℂ (stepKotheMatrix S) 1 → _)).congr fun x ↦
      ((DiscreteSchwartzStep.toKotheLinearEquiv S).apply_symm_apply x).symm
@[simp] theorem stepEquivKothe_apply (S : Finset Γ) (a : DiscreteSchwartzStep S)
    (γ : fgSubgroup S) : stepEquivKothe S a γ = a γ := rfl
@[simp] theorem stepEquivKothe_symm_apply (S : Finset Γ) (x : KotheSeqSpace ℂ (stepKotheMatrix S) 1)
    (γ : Γ) [Decidable (γ ∈ fgSubgroup S)] :
    (stepEquivKothe S).symm x γ = if hγ : γ ∈ fgSubgroup S then x ⟨γ, hγ⟩ else 0 := by
  by_cases hγ : γ ∈ fgSubgroup S
  · simp only [hγ, ↓reduceDIte]
    exact congrArg (fun z : KotheSeqSpace ℂ (stepKotheMatrix S) 1 ↦ z ⟨γ, hγ⟩)
      ((stepEquivKothe S).apply_symm_apply x)
  · simp only [hγ, ↓reduceDIte]
    exact ((stepEquivKothe S).symm x).apply_eq_zero_of_notMem hγ
/-- Weighted $\ell^1$ seminorm of order `k` on `DiscreteSchwartzStep S`. -/
noncomputable def stepL1Seminorm (S : Finset Γ) (k : ℕ) : Seminorm ℂ (DiscreteSchwartzStep S) :=
  (KotheSeqSpace.seminorm ℂ (stepKotheMatrix S) 1 k).comp
    (DiscreteSchwartzStep.toKotheLinearEquiv S).toLinearMap
/-- Exact $\ell^1$ series formula for `stepL1Seminorm S k`. -/
theorem stepL1Seminorm_apply (S : Finset Γ) (k : ℕ) (a : DiscreteSchwartzStep S) :
    stepL1Seminorm S k a = ∑' γ : fgSubgroup S, (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖ := by
  change KotheSeqSpace.seminorm ℂ (stepKotheMatrix S) 1 k (stepEquivKothe S a) = _
  rw [KotheSeqSpace.seminorm_eq_tsum le_rfl]; simp [stepKotheMatrix_apply, mul_comm]

/-- Weighted supremum seminorm of order `k` on `DiscreteSchwartzStep S`. -/
noncomputable def stepSeminorm (S : Finset Γ) (k : ℕ) : Seminorm ℂ (DiscreteSchwartzStep S) where
  toFun a := ⨆ γ : fgSubgroup S, (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖
  map_zero' := by simp [DiscreteSchwartzStep.coe_zero]
  add_le' a b := by
    have ha := let ⟨C, hC⟩ := a.rapidDecay.2 k
      (⟨C, by rintro _ ⟨γ, rfl⟩; exact hC γ γ.2⟩ :
        BddAbove (Set.range fun γ : fgSubgroup S ↦ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖))
    have hb := let ⟨C, hC⟩ := b.rapidDecay.2 k
      (⟨C, by rintro _ ⟨γ, rfl⟩; exact hC γ γ.2⟩ :
        BddAbove (Set.range fun γ : fgSubgroup S ↦ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖b γ‖))
    refine ciSup_le fun γ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le (a γ) (b γ))
      (by positivity : 0 ≤ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k)
    have hadd : (a + b) (γ : Γ) = a (γ : Γ) + b (γ : Γ) := rfl
    rw [hadd]; linarith [le_ciSup ha γ, le_ciSup hb γ]
  neg' a := iSup_congr fun γ ↦ by
    change (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖-a (γ : Γ)‖ = _; rw [norm_neg]
  smul' c a := by
    have hEq : (fun γ : fgSubgroup S ↦ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖(c • a) γ‖) =
        fun γ : fgSubgroup S ↦ ‖c‖ * ((1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖) :=
      funext fun γ ↦ by
        change (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖c * a γ‖ = _; rw [norm_mul]; ring
    rw [hEq, ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
/-- Exact supremum formula for `stepSeminorm S k`. -/
theorem stepSeminorm_apply (S : Finset Γ) (k : ℕ) (a : DiscreteSchwartzStep S) :
    stepSeminorm S k a = ⨆ γ : fgSubgroup S, (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖ := rfl
/-- Pointwise domination `(1 + wordLen S γ)^k * ‖a γ‖ ≤ stepSeminorm S k a`. -/
theorem weight_mul_norm_le_stepSeminorm (S : Finset Γ) (k : ℕ) (a : DiscreteSchwartzStep S)
    (γ : fgSubgroup S) :
    (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖ ≤ stepSeminorm S k a :=
  let ⟨C, hC⟩ := a.rapidDecay.2 k; le_ciSup ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g g.2⟩ γ
/-- `stepSeminorm S k ≤ stepL1Seminorm S k` for every `k : ℕ`. -/
theorem stepSeminorm_le_stepL1Seminorm (S : Finset Γ) (k : ℕ) :
    stepSeminorm S k ≤ stepL1Seminorm S k := fun a ↦ by
  rw [stepSeminorm_apply, stepL1Seminorm_apply]
  exact ciSup_le fun γ ↦ (a.summable_weight_mul_norm k).le_tsum γ fun _ _ ↦ by positivity

/-- `stepL1Seminorm S k` is bounded by a multiple of `stepSeminorm S (k + S.card + 2)`. -/
theorem stepL1Seminorm_le_const_mul_stepSeminorm (S : Finset Γ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : DiscreteSchwartzStep S,
      stepL1Seminorm S k a ≤ C * stepSeminorm S (k + S.card + 2) a := by
  let p : ℕ := S.card + 2
  have hsum := summable_inv_one_add_wordLen_pow S (p := p) le_rfl
  refine ⟨∑' γ : fgSubgroup S, ((1 + (wordLen S (γ : Γ) : ℝ)) ^ p)⁻¹,
    (by simp : (0 : ℝ) < ((1 + (wordLen S (1 : Γ) : ℝ)) ^ p)⁻¹).trans_le
      (hsum.le_tsum ⟨1, Subgroup.one_mem _⟩ fun _ _ ↦ by positivity), fun a ↦ ?_⟩
  rw [stepL1Seminorm_apply, ← tsum_mul_right]
  refine (a.summable_weight_mul_norm k).tsum_le_tsum (fun γ ↦ ?_) (hsum.mul_right _)
  have hp_pos : (0 : ℝ) < (1 + (wordLen S (γ : Γ) : ℝ)) ^ p := by positivity
  have hle := weight_mul_norm_le_stepSeminorm S (k + S.card + 2) a γ
  rw [show k + S.card + 2 = k + p by omega, pow_add] at hle
  calc (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a γ‖
      = ((1 + (wordLen S (γ : Γ) : ℝ)) ^ p)⁻¹ *
          ((1 + (wordLen S (γ : Γ) : ℝ)) ^ k * (1 + (wordLen S (γ : Γ) : ℝ)) ^ p * ‖a γ‖) := by
        field_simp [hp_pos.ne']
    _ ≤ ((1 + (wordLen S (γ : Γ) : ℝ)) ^ p)⁻¹ * stepSeminorm S (k + S.card + 2) a :=
        mul_le_mul_of_nonneg_left hle (by positivity)

namespace DiscreteSchwartzStep

/-- `WithSeminorms (stepL1Seminorm S)` on `DiscreteSchwartzStep S`. -/
theorem withSeminorms_stepL1Seminorm (S : Finset Γ) : WithSeminorms (stepL1Seminorm S) :=
  (DiscreteSchwartzStep.toKotheLinearEquiv S).toLinearMap.withSeminorms_induced
    (KotheSeqSpace.withSeminorms ℂ (stepKotheMatrix S) 1)
/-- `WithSeminorms (stepSeminorm S)` on `DiscreteSchwartzStep S`. -/
theorem withSeminorms_stepSeminorm (S : Finset Γ) : WithSeminorms (stepSeminorm S) := by
  refine (withSeminorms_stepL1Seminorm S).congr
    (fun k ↦ ⟨{k}, 1, fun a ↦ by
      rw [Finset.sup_singleton, one_smul]; exact stepSeminorm_le_stepL1Seminorm S k a⟩) fun k ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ := stepL1Seminorm_le_const_mul_stepSeminorm S k
  refine ⟨{k + S.card + 2}, ⟨C, hC_pos.le⟩, fun a ↦ ?_⟩
  rw [Finset.sup_singleton]
  change stepL1Seminorm S k a ≤ C * stepSeminorm S (k + S.card + 2) a
  exact hC a
/-- Scalar multiplication by `ℂ` is continuous on `DiscreteSchwartzStep S`. -/
instance instContinuousSMul {S : Finset Γ} : ContinuousSMul ℂ (DiscreteSchwartzStep S) :=
  (withSeminorms_stepL1Seminorm S).continuousSMul
/-- Scalar multiplication by `ℝ` is continuous on `DiscreteSchwartzStep S`. -/
instance instContinuousSMulReal {S : Finset Γ} : ContinuousSMul ℝ (DiscreteSchwartzStep S) :=
  IsScalarTower.continuousSMul ℂ
/-- `DiscreteSchwartzStep S` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace {S : Finset Γ} : LocallyConvexSpace ℝ (DiscreteSchwartzStep S) :=
  (withSeminorms_stepL1Seminorm S).toLocallyConvexSpace
/-- `DiscreteSchwartzStep S` is Hausdorff (`T2Space`). -/
instance instT2Space {S : Finset Γ} : T2Space (DiscreteSchwartzStep S) := by
  have : T1Space (DiscreteSchwartzStep S) :=
    (withSeminorms_stepL1Seminorm S).T1_of_separating fun a ha ↦ by
      by_contra hzero; push Not at hzero; refine ha (ext_of_forall fun γ ↦ ?_)
      by_cases hγ : γ ∈ fgSubgroup S
      · have hle : ‖a γ‖ ≤ stepSeminorm S 0 a := by
          simpa using weight_mul_norm_le_stepSeminorm S 0 a ⟨γ, hγ⟩
        exact norm_eq_zero.mp (le_antisymm
          (hle.trans ((stepSeminorm_le_stepL1Seminorm S 0 a).trans_eq (hzero 0)))
          (norm_nonneg _))
      · exact a.apply_eq_zero_of_notMem hγ
  infer_instance
/-- `DiscreteSchwartzStep S` is complete (`CompleteSpace`). -/
instance instCompleteSpace {S : Finset Γ} : CompleteSpace (DiscreteSchwartzStep S) := by
  rw [completeSpace_iff_isComplete_range (⟨rfl⟩ : IsUniformInducing (toKotheLinearEquiv S)),
    (toKotheLinearEquiv S).surjective.range_eq]
  exact isComplete_univ
/-- `DiscreteSchwartzStep S` is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpace {S : Finset Γ} : IsFrechetSpace ℂ (DiscreteSchwartzStep S) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms_stepL1Seminorm S)

/-- `DiscreteSchwartzStep S` is a nuclear Fréchet space over `ℂ`. -/
instance instIsNuclearSpace {S : Finset Γ} : IsNuclearSpace ℂ (DiscreteSchwartzStep S) := by
  by_cases hfin : Finite (fgSubgroup S)
  · have : FiniteDimensional ℂ (DiscreteSchwartzStep S) := by
      let _ : Fintype (fgSubgroup S) := Fintype.ofFinite (fgSubgroup S)
      let e : DiscreteSchwartzStep S ≃ₗ[ℂ] (fgSubgroup S → ℂ) :=
        { toFun := fun a γ ↦ a γ
          invFun := fun f ↦
            ⟨fun γ ↦ by classical exact if hγ : γ ∈ fgSubgroup S then f ⟨γ, hγ⟩ else 0,
              fun γ hγ ↦ by classical simp [hγ],
              fun k ↦ ⟨∑ γ : fgSubgroup S, (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖f γ‖,
                fun γ hγ ↦ by
                  classical
                  simpa [hγ] using Finset.single_le_sum
                    (f := fun g : fgSubgroup S ↦ (1 + (wordLen S (g : Γ) : ℝ)) ^ k * ‖f g‖)
                    (fun _ _ ↦ by positivity) (Finset.mem_univ (⟨γ, hγ⟩ : fgSubgroup S))⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun a ↦ by
            classical refine ext_of_forall fun γ ↦ ?_
            by_cases hγ : γ ∈ fgSubgroup S <;> simp [hγ, a.apply_eq_zero_of_notMem]
          right_inv := fun f ↦ by classical funext γ; simp [γ.2] }
      exact e.symm.finiteDimensional
    exact IsNuclearSpace.of_finiteDimensional
  · have : Infinite (fgSubgroup S) := not_finite_iff_infinite.mp hfin
    have : Countable (fgSubgroup S) := Set.countable_univ_iff.mp <|
      (Set.ext fun γ : fgSubgroup S ↦ by
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]; exact ⟨_, le_rfl⟩ :
        (Set.univ : Set (fgSubgroup S)) =
          ⋃ R : ℕ, {γ : fgSubgroup S | wordLen S (γ : Γ) ≤ R}) ▸
        Set.countable_iUnion fun R ↦ (finite_wordLen_le S R).countable
    obtain ⟨σ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := fgSubgroup S)
    let a : ℕ → ℕ → ℝ := fun n k ↦ stepKotheMatrix S (σ n) k
    have ha_pos : ∀ n k, 0 < a n k := fun n k ↦ by dsimp only [a, stepKotheMatrix_apply]; positivity
    have hgp : IsGrothendieckPietsch a :=
      (isGrothendieckPietsch_iff_summable_div ha_pos).mpr fun k ↦
        ⟨k + (S.card + 2), Nat.le_add_right k _,
          ((σ.summable_iff).mpr (summable_inv_one_add_wordLen_pow S (p := S.card + 2) le_rfl)).congr
            fun n ↦ by
              dsimp only [Function.comp_apply, a, stepKotheMatrix_apply]
              have h1 : (0 : ℝ) < 1 + (wordLen S ((σ n : fgSubgroup S) : Γ) : ℝ) := by positivity
              rw [pow_add _ k, div_mul_eq_div_div, div_self (pow_ne_zero k h1.ne'), one_div]⟩
    let L := lp (fun _ : ℕ ↦ ℂ) 1
    have _ : IsNuclearSpace ℂ (KoetheSpace ℂ L a) :=
      KoetheSpace.isNuclearSpace_of_isGrothendieckPietsch
        ⟨fun n k ↦ (ha_pos n k).le,
          fun n _ _ hkm ↦ (isKotheMatrix_stepKotheMatrix S).monotone (σ n) hkm,
          fun n ↦ ⟨0, ha_pos n 0⟩⟩ hgp
    have hmem : ∀ (f : ℕ → ℂ), Memℓp f 1 ↔ Summable (fun n ↦ ‖f n‖) := fun f ↦ by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]; simp
    let eLin : KotheSeqSpace ℂ (stepKotheMatrix S) 1 ≃ₗ[ℂ] KoetheSpace ℂ L a :=
      { toFun := fun x ↦ ⟨fun n ↦ x (σ n), fun k ↦
          ⟨⟨fun n ↦ (a n k : ℂ) * x (σ n), (hmem _).mpr <|
            ((σ.summable_iff).mpr
              ((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k)).congr fun n ↦ by
                simp only [Function.comp_apply, Real.rpow_one, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (ha_pos n k), mul_comm, a]⟩, fun _ ↦ rfl⟩⟩
        invFun := fun y ↦ ⟨fun γ ↦ y (σ.symm γ), (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mpr
          fun k ↦ ((σ.symm.summable_iff).mpr
            ((hmem _).mp (lp.memℓp (KoetheSpace.weightMap ℂ L a k y)))).congr fun γ ↦ by
              have hwc : KoetheSpace.weightMap ℂ L a k y (σ.symm γ) =
                  (a (σ.symm γ) k : ℂ) * y (σ.symm γ) :=
                KoetheSpace.weightMap_apply_coord ℂ L a k y (σ.symm γ)
              change ‖KoetheSpace.weightMap ℂ L a k y (σ.symm γ)‖ = _
              rw [hwc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (ha_pos (σ.symm γ) k), Real.rpow_one, mul_comm]
              simp only [a, Equiv.apply_symm_apply]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ KotheSeqSpace.ext_of_forall fun γ ↦ by simp
        right_inv := fun y ↦ KoetheSpace.ext_of_forall fun n ↦ by simp }
    have hnorm : ∀ k (x : KotheSeqSpace ℂ (stepKotheMatrix S) 1),
        KoetheSpace.seminorm ℂ L a k (eLin x) =
          KotheSeqSpace.seminorm ℂ (stepKotheMatrix S) 1 k x := fun k x ↦ by
      rw [KoetheSpace.seminorm_apply, KotheSeqSpace.seminorm_eq_tsum le_rfl,
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]; rw [← σ.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      have hwc : KoetheSpace.weightMap ℂ L a k (eLin x) n = (a n k : ℂ) * eLin x n :=
        KoetheSpace.weightMap_apply_coord ℂ L a k (eLin x) n
      change ‖KoetheSpace.weightMap ℂ L a k (eLin x) n‖ = _
      rw [hwc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ha_pos n k), mul_comm]; rfl
    exact IsNuclearSpace.of_continuousLinearEquiv <| (stepEquivKothe S).trans
      { toLinearEquiv := eLin
        continuous_toFun :=
          (KotheSeqSpace.withSeminorms ℂ (stepKotheMatrix S) 1).continuous_of_isBounded
            (KoetheSpace.withSeminorms ℂ L a) eLin.toLinearMap fun k ↦
            ⟨{k}, 1, fun x ↦ by simp [Finset.sup_singleton, hnorm k x]⟩
        continuous_invFun :=
          (KoetheSpace.withSeminorms ℂ L a).continuous_of_isBounded
            (KotheSeqSpace.withSeminorms ℂ (stepKotheMatrix S) 1) eLin.symm.toLinearMap fun k ↦
            ⟨{k}, 1, fun y ↦ by
              have h := hnorm k (eLin.symm y); simp only [LinearEquiv.apply_symm_apply] at h
              simp [Finset.sup_singleton, h]⟩ }
end DiscreteSchwartzStep
/-- Point mass `stepDelta S γ` in `DiscreteSchwartzStep S`. -/
noncomputable def stepDelta (S : Finset Γ) (γ : Γ) : DiscreteSchwartzStep S where
  toFun g := by classical exact if g = γ ∧ γ ∈ fgSubgroup S then 1 else 0
  rapidDecay := by
    classical
    refine ⟨fun g hg ↦ ?_, fun k ↦ ⟨(1 + (wordLen S γ : ℝ)) ^ k, fun g _ ↦ ?_⟩⟩
    · dsimp only; split_ifs with h
      · exact absurd (h.1 ▸ h.2) hg
      · rfl
    · dsimp only; split_ifs with h
      · rw [h.1, norm_one, mul_one]
      · rw [norm_zero, mul_zero]; positivity
@[simp] theorem stepDelta_apply (S : Finset Γ) (γ g : Γ) [Decidable (g = γ ∧ γ ∈ fgSubgroup S)] :
    stepDelta S γ g = if g = γ ∧ γ ∈ fgSubgroup S then 1 else 0 := by
  classical unfold stepDelta; dsimp only; split_ifs <;> rfl
/-- Coordinate evaluation `a ↦ a γ` as a continuous functional on `DiscreteSchwartzStep S`. -/
noncomputable def stepEvalCLM (S : Finset Γ) (γ : Γ) : DiscreteSchwartzStep S →L[ℂ] ℂ := by
  classical
  exact if hγ : γ ∈ fgSubgroup S then
    (KotheSeqSpace.coordCLM (𝕜 := ℂ) (A := stepKotheMatrix S) (p := 1) ⟨γ, hγ⟩).comp
      (stepEquivKothe S).toContinuousLinearMap
  else 0
@[simp] theorem stepEvalCLM_apply (S : Finset Γ) (γ : Γ) (a : DiscreteSchwartzStep S) :
    stepEvalCLM S γ a = a γ := by
  classical unfold stepEvalCLM; split_ifs with hγ
  · rfl
  · exact (a.apply_eq_zero_of_notMem hγ).symm
/-- Unconditional expansion of `a : DiscreteSchwartzStep S` in the basis `stepDelta S`. -/
theorem hasSum_stepDelta_smul (S : Finset Γ) (a : DiscreteSchwartzStep S) :
    HasSum (fun γ : fgSubgroup S ↦ a γ • stepDelta S (γ : Γ)) a := by
  have hMap := (stepEquivKothe S).symm.toContinuousLinearMap.hasSum
    (KotheSeqSpace.hasSum_smul_single_one (stepEquivKothe S a))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hMap
  refine hMap.congr_fun fun γ ↦ ?_
  rw [map_smul, stepEquivKothe_apply]; congr 1
  classical
  refine DiscreteSchwartzStep.ext_of_forall fun g ↦ ?_
  rw [stepEquivKothe_symm_apply, stepDelta_apply]
  by_cases hg : g ∈ fgSubgroup S
  · simp only [hg, ↓reduceDIte, KotheSeqSpace.single_apply]
    by_cases hEq : g = (γ : Γ)
    · simp [hEq, γ.2]
    · simp [show (⟨g, hg⟩ : fgSubgroup S) ≠ γ from fun h ↦ hEq (congrArg Subtype.val h), hEq]
  · simp only [hg, ↓reduceDIte]
    simp [show g ≠ (γ : Γ) from fun h ↦ hg (h ▸ γ.2)]

/-- When `fgSubgroup S₁ ≤ fgSubgroup S₂`, `wordLen S₂` is bounded by a multiple of `wordLen S₁`. -/
theorem exists_wordLen_le_const_mul_of_fgSubgroup_le {S₁ S₂ : Finset Γ}
    (h : fgSubgroup S₁ ≤ fgSubgroup S₂) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ γ ∈ fgSubgroup S₁, wordLen S₂ γ ≤ C * wordLen S₁ γ := by
  let C : ℕ := max 1 (∑ s : S₁, wordLen S₂ (s : Γ))
  refine ⟨C, le_max_left _ _, fun γ hγ ↦ ?_⟩
  obtain ⟨n, hprod, hsum⟩ := exists_coeff_wordLen hγ
  calc wordLen S₂ γ = wordLen S₂ (∏ s : S₁, (s : Γ) ^ n s) := by rw [hprod]
    _ ≤ ∑ s : S₁, (n s).natAbs * wordLen S₂ (s : Γ) :=
        wordLen_finset_prod_zpow_le Finset.univ (fun s : S₁ ↦ (s : Γ))
          (fun s _ ↦ h (subset_fgSubgroup s.2)) n
    _ ≤ ∑ s : S₁, (n s).natAbs * C := Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left _
        ((Finset.single_le_sum (f := fun t : S₁ ↦ wordLen S₂ (t : Γ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans (le_max_right _ _))
    _ = C * wordLen S₁ γ := by rw [← Finset.sum_mul, mul_comm, hsum]

/-- Continuous inclusion `stepInclCLM h : DiscreteSchwartzStep S₁ →L[ℂ] DiscreteSchwartzStep S₂`. -/
noncomputable def stepInclCLM {S₁ S₂ : Finset Γ} (h : fgSubgroup S₁ ≤ fgSubgroup S₂) :
    DiscreteSchwartzStep S₁ →L[ℂ] DiscreteSchwartzStep S₂ :=
  let C : ℕ := (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose
  have h1le : ∀ γ ∈ fgSubgroup S₁,
      1 + (wordLen S₂ γ : ℝ) ≤ (C : ℝ) * (1 + (wordLen S₁ γ : ℝ)) := fun γ hγ ↦ by
    have hCR : (1 : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose_spec.1
    have hw : (wordLen S₂ γ : ℝ) ≤ (C : ℝ) * (wordLen S₁ γ : ℝ) := by
      exact_mod_cast (exists_wordLen_le_const_mul_of_fgSubgroup_le h).choose_spec.2 γ hγ
    linarith
  have hpow : ∀ k {γ}, γ ∈ fgSubgroup S₁ →
      (1 + (wordLen S₂ γ : ℝ)) ^ k ≤ (C : ℝ) ^ k * (1 + (wordLen S₁ γ : ℝ)) ^ k :=
    fun k {_} hγ ↦ by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (h1le _ hγ) k
  let f : DiscreteSchwartzStep S₁ →ₗ[ℂ] DiscreteSchwartzStep S₂ :=
    { toFun := fun a ↦
        ⟨a.toFun, fun γ hγ ↦ a.apply_eq_zero_of_notMem fun h1 ↦ hγ (h h1), fun k ↦ by
          obtain ⟨M, hM⟩ := a.rapidDecay.2 k
          refine ⟨(C : ℝ) ^ k * max M 0, fun γ _ ↦ ?_⟩
          by_cases hγ1 : γ ∈ fgSubgroup S₁
          · calc (1 + (wordLen S₂ γ : ℝ)) ^ k * ‖a γ‖
                ≤ ((C : ℝ) ^ k * (1 + (wordLen S₁ γ : ℝ)) ^ k) * ‖a γ‖ :=
                  mul_le_mul_of_nonneg_right (hpow k hγ1) (norm_nonneg _)
              _ = (C : ℝ) ^ k * ((1 + (wordLen S₁ γ : ℝ)) ^ k * ‖a γ‖) := by ring
              _ ≤ (C : ℝ) ^ k * max M 0 :=
                  mul_le_mul_of_nonneg_left ((hM γ hγ1).trans (le_max_left M 0)) (by positivity)
          · rw [a.apply_eq_zero_of_notMem hγ1, norm_zero, mul_zero]; positivity⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ rfl }
  { __ := f
    cont :=
      (DiscreteSchwartzStep.withSeminorms_stepSeminorm S₁).continuous_of_isBounded
        (DiscreteSchwartzStep.withSeminorms_stepSeminorm S₂) f fun k ↦
        ⟨{k}, ⟨(C : ℝ) ^ k, by positivity⟩, fun a ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton]
          change stepSeminorm S₂ k (f a) ≤ (C : ℝ) ^ k * stepSeminorm S₁ k a
          rw [stepSeminorm_apply]; refine ciSup_le fun γ ↦ ?_
          by_cases hγ1 : (γ : Γ) ∈ fgSubgroup S₁
          · calc (1 + (wordLen S₂ (γ : Γ) : ℝ)) ^ k * ‖f a (γ : Γ)‖
                ≤ ((C : ℝ) ^ k * (1 + (wordLen S₁ (γ : Γ) : ℝ)) ^ k) * ‖a (γ : Γ)‖ :=
                  mul_le_mul_of_nonneg_right (hpow k hγ1) (norm_nonneg _)
              _ = (C : ℝ) ^ k * ((1 + (wordLen S₁ (γ : Γ) : ℝ)) ^ k * ‖a (γ : Γ)‖) := by ring
              _ ≤ (C : ℝ) ^ k * stepSeminorm S₁ k a := mul_le_mul_of_nonneg_left
                  (weight_mul_norm_le_stepSeminorm S₁ k a ⟨γ.1, hγ1⟩) (by positivity)
          · change (1 + (wordLen S₂ (γ : Γ) : ℝ)) ^ k * ‖a (γ : Γ)‖ ≤ _
            rw [a.apply_eq_zero_of_notMem hγ1, norm_zero, mul_zero]
            exact mul_nonneg (by positivity) (apply_nonneg _ _)⟩ }

@[simp] theorem stepInclCLM_apply {S₁ S₂ : Finset Γ} (h : fgSubgroup S₁ ≤ fgSubgroup S₂)
    (a : DiscreteSchwartzStep S₁) (γ : Γ) : stepInclCLM h a γ = a γ := rfl

end StepSpace

/-! ### Full discrete Bruhat–Schwartz space $S(\Gamma)$ -/

section FullSpace

/-- Membership predicate `IsDiscreteSchwartz a` for $S(\Gamma)$. -/
def IsDiscreteSchwartz {Γ : Type*} [CommGroup Γ] (a : Γ → ℂ) : Prop :=
  ∃ S : Finset Γ, IsRapidDecayOn S a
/-- Definitional unfolding of `IsDiscreteSchwartz`. -/
theorem isDiscreteSchwartz_def {Γ : Type*} [CommGroup Γ] (a : Γ → ℂ) :
    IsDiscreteSchwartz a = (∃ S : Finset Γ, IsRapidDecayOn S a) := rfl
@[simp] theorem isDiscreteSchwartz_iff {Γ : Type*} [CommGroup Γ] {a : Γ → ℂ} :
    IsDiscreteSchwartz a ↔ ∃ S : Finset Γ, IsRapidDecayOn S a := Iff.rfl

/-- The full discrete Bruhat–Schwartz space $S(\Gamma)$ equipped with the final locally convex
topology from the step spaces `DiscreteSchwartzStep S`. -/
@[ext]
structure DiscreteSchwartz (Γ : Type*) [CommGroup Γ] where
  /-- The underlying function `Γ → ℂ`. -/
  toFun : Γ → ℂ
  /-- Proof that `toFun` lies in some step space `DiscreteSchwartzStep S`. -/
  isSchwartz : IsDiscreteSchwartz toFun

namespace DiscreteSchwartz

variable {Γ : Type*} [CommGroup Γ]

/-- Coercion of `DiscreteSchwartz Γ` to `Γ → ℂ`. -/
instance instCoeFun : CoeFun (DiscreteSchwartz Γ) (fun _ ↦ Γ → ℂ) := ⟨DiscreteSchwartz.toFun⟩
@[simp] theorem coe_mk (f : Γ → ℂ) (hf : IsDiscreteSchwartz f) :
    ⇑(DiscreteSchwartz.mk f hf : DiscreteSchwartz Γ) = f := rfl
/-- Coordinatewise extensionality for `DiscreteSchwartz Γ`. -/
theorem ext_of_forall {a b : DiscreteSchwartz Γ} (h : ∀ γ : Γ, a γ = b γ) : a = b :=
  DiscreteSchwartz.ext (funext h)
/-- Zero element of `DiscreteSchwartz Γ`. -/
instance instZero : Zero (DiscreteSchwartz Γ) :=
  ⟨⟨0, ∅, (0 : DiscreteSchwartzStep (∅ : Finset Γ)).rapidDecay⟩⟩
/-- Inhabited instance for `DiscreteSchwartz Γ`. -/
instance instInhabited : Inhabited (DiscreteSchwartz Γ) := ⟨0⟩
@[simp] theorem coe_zero (γ : Γ) : (0 : DiscreteSchwartz Γ) γ = 0 := rfl
/-- Pointwise addition on `DiscreteSchwartz Γ`. -/
instance instAdd : Add (DiscreteSchwartz Γ) where
  add a b := ⟨a.toFun + b.toFun, by
    classical
    obtain ⟨Sa, ha⟩ := a.isSchwartz; obtain ⟨Sb, hb⟩ := b.isSchwartz
    let a' := stepInclCLM (fgSubgroup_mono (Finset.subset_union_left (s₂ := Sb)))
      (⟨a.toFun, ha⟩ : DiscreteSchwartzStep Sa)
    let b' := stepInclCLM (fgSubgroup_mono (Finset.subset_union_right (s₁ := Sa)))
      (⟨b.toFun, hb⟩ : DiscreteSchwartzStep Sb)
    exact ⟨Sa ∪ Sb, (show (a' + b').toFun = a.toFun + b.toFun from rfl) ▸ (a' + b').rapidDecay⟩⟩
@[simp] theorem coe_add (a b : DiscreteSchwartz Γ) (γ : Γ) : (a + b) γ = a γ + b γ := rfl
/-- Pointwise negation on `DiscreteSchwartz Γ`. -/
instance instNeg : Neg (DiscreteSchwartz Γ) where
  neg a := ⟨-a.toFun, let ⟨S, hS⟩ := a.isSchwartz
    ⟨S, (-(⟨a.toFun, hS⟩ : DiscreteSchwartzStep S)).rapidDecay⟩⟩
@[simp] theorem coe_neg (a : DiscreteSchwartz Γ) (γ : Γ) : (-a) γ = -a γ := rfl
/-- Pointwise subtraction on `DiscreteSchwartz Γ`. -/
instance instSub : Sub (DiscreteSchwartz Γ) where
  sub a b := ⟨a.toFun - b.toFun, by
    classical
    obtain ⟨Sa, ha⟩ := a.isSchwartz; obtain ⟨Sb, hb⟩ := b.isSchwartz
    let a' := stepInclCLM (fgSubgroup_mono (Finset.subset_union_left (s₂ := Sb)))
      (⟨a.toFun, ha⟩ : DiscreteSchwartzStep Sa)
    let b' := stepInclCLM (fgSubgroup_mono (Finset.subset_union_right (s₁ := Sa)))
      (⟨b.toFun, hb⟩ : DiscreteSchwartzStep Sb)
    exact ⟨Sa ∪ Sb, (show (a' - b').toFun = a.toFun - b.toFun from rfl) ▸ (a' - b').rapidDecay⟩⟩
@[simp] theorem coe_sub (a b : DiscreteSchwartz Γ) (γ : Γ) : (a - b) γ = a γ - b γ := rfl
/-- Pointwise scalar multiplication on `DiscreteSchwartz Γ`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (DiscreteSchwartz Γ) where
  smul r a := ⟨fun γ ↦ r • a.toFun γ, let ⟨S, hS⟩ := a.isSchwartz
    ⟨S, (r • (⟨a.toFun, hS⟩ : DiscreteSchwartzStep S)).rapidDecay⟩⟩
@[simp] theorem coe_smul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (a : DiscreteSchwartz Γ) (γ : Γ) : (r • a) γ = r • a γ := rfl
/-- Additive commutative group structure on `DiscreteSchwartz Γ`. -/
instance instAddCommGroup : AddCommGroup (DiscreteSchwartz Γ) :=
  Function.Injective.addCommGroup (fun a : DiscreteSchwartz Γ ↦ (a : Γ → ℂ))
    (fun _ _ h ↦ DiscreteSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Module structure on `DiscreteSchwartz Γ` over any `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (DiscreteSchwartz Γ) :=
  Function.Injective.module R
    { toFun := fun a : DiscreteSchwartz Γ ↦ (a : Γ → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ DiscreteSchwartz.ext h) (fun _ _ ↦ rfl)
/-- Scalar tower instance on `DiscreteSchwartz Γ`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (DiscreteSchwartz Γ) where
  smul_assoc r₁ r₂ a := ext_of_forall fun γ ↦ smul_assoc r₁ r₂ (a γ)

/-- Canonical `ℂ`-linear step inclusion `ofStep S`. -/
def ofStep (S : Finset Γ) : DiscreteSchwartzStep S →ₗ[ℂ] DiscreteSchwartz Γ where
  toFun a := ⟨a.toFun, ⟨S, a.rapidDecay⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := ext_of_forall fun _ ↦ rfl
@[simp] theorem ofStep_apply (S : Finset Γ) (a : DiscreteSchwartzStep S) (γ : Γ) :
    ofStep S a γ = a γ := rfl
/-- Final locally convex topology on `DiscreteSchwartz Γ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (DiscreteSchwartz Γ) :=
  TauCeti.finalLocallyConvexTopology (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ)
/-- `DiscreteSchwartz Γ` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DiscreteSchwartz Γ) :=
  inferInstanceAs (@IsTopologicalAddGroup (DiscreteSchwartz Γ)
    (TauCeti.finalLocallyConvexTopology (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ)) _)
/-- Scalar multiplication by `ℝ` is continuous on `DiscreteSchwartz Γ`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (DiscreteSchwartz Γ) :=
  inferInstanceAs (@ContinuousSMul ℝ (DiscreteSchwartz Γ) _ _
    (TauCeti.finalLocallyConvexTopology (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ)))
/-- Scalar multiplication by `ℂ` is continuous on `DiscreteSchwartz Γ`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (DiscreteSchwartz Γ) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (fun S : Finset Γ ↦ ofStep S)
/-- `DiscreteSchwartz Γ` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (DiscreteSchwartz Γ) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (DiscreteSchwartz Γ) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ)))
/-- `DiscreteSchwartz Γ` is polynormable over `ℝ`. -/
instance instPolynormableSpaceReal : PolynormableSpace ℝ (DiscreteSchwartz Γ) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace
    (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ)
/-- Continuous step inclusion `ofStepCLM S : DiscreteSchwartzStep S →L[ℂ] DiscreteSchwartz Γ`. -/
noncomputable def ofStepCLM (S : Finset Γ) : DiscreteSchwartzStep S →L[ℂ] DiscreteSchwartz Γ where
  __ := ofStep S
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun T : Finset Γ ↦ (ofStep T).restrictScalars ℝ) S
@[simp] theorem ofStepCLM_apply (S : Finset Γ) (a : DiscreteSchwartzStep S) (γ : Γ) :
    ofStepCLM S a γ = a γ := rfl
/-- Coordinate evaluation `a ↦ a γ` as a continuous linear functional on `DiscreteSchwartz Γ`. -/
noncomputable def coordCLM (γ : Γ) : DiscreteSchwartz Γ →L[ℂ] ℂ :=
  let f : DiscreteSchwartz Γ →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ a γ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset Γ ↦ (ofStep S).restrictScalars ℝ) f).mpr fun S ↦
      (stepEvalCLM S γ).continuous.congr fun a ↦ (stepEvalCLM_apply S γ a) }
@[simp] theorem coordCLM_apply (γ : Γ) (a : DiscreteSchwartz Γ) : coordCLM γ a = a γ := rfl
/-- `DiscreteSchwartz Γ` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (DiscreteSchwartz Γ) where
  t2 a b hab := by
    have hex : ∃ γ : Γ, a γ ≠ b γ := by by_contra h; push Not at h; exact hab (ext_of_forall h)
    obtain ⟨γ, hγ⟩ := hex; obtain ⟨U, V, hUo, hVo, haU, hbV, hdisj⟩ := t2_separation hγ
    exact ⟨coordCLM γ ⁻¹' U, coordCLM γ ⁻¹' V, hUo.preimage (coordCLM γ).continuous,
      hVo.preimage (coordCLM γ).continuous, haU, hbV, hdisj.preimage (coordCLM γ)⟩
/-- Point mass `delta γ` in `DiscreteSchwartz Γ`. -/
noncomputable def delta (γ : Γ) : DiscreteSchwartz Γ := ofStep {γ} (stepDelta {γ} γ)
@[simp] theorem delta_apply (γ g : Γ) [Decidable (g = γ)] :
    delta γ g = if g = γ then 1 else 0 := by
  classical rw [delta, ofStep_apply, stepDelta_apply]
  simp [subset_fgSubgroup (Finset.mem_singleton_self γ)]

/-- Every `a : DiscreteSchwartz Γ` is absolutely summable: `Summable (fun γ ↦ ‖a γ‖)`. -/
theorem summable_norm (a : DiscreteSchwartz Γ) : Summable (fun γ : Γ ↦ ‖a γ‖) := by
  obtain ⟨S, hS⟩ := a.isSchwartz; let aS : DiscreteSchwartzStep S := ⟨a.toFun, hS⟩
  have hsub : Summable (fun γ : fgSubgroup S ↦ ‖a (γ : Γ)‖) := by
    simpa only [pow_zero, one_mul] using aS.summable_weight_mul_norm 0
  have hsupp : Function.support (fun γ : Γ ↦ ‖a γ‖) ⊆ (fgSubgroup S : Set Γ) := fun γ hγ ↦ by
    by_contra hnot
    exact hγ (by change ‖a γ‖ = 0; rw [hS.1 γ hnot, norm_zero])
  exact let ⟨L, hL⟩ := hsub; ⟨L, (hasSum_subtype_iff_of_support_subset hsupp).mp hL⟩

/-- Unconditional expansion of every `a : DiscreteSchwartz Γ` in the point-mass basis `delta γ`. -/
theorem hasSum_delta_smul (a : DiscreteSchwartz Γ) :
    HasSum (fun γ : Γ ↦ a γ • delta γ) a := by
  obtain ⟨S, hS⟩ := a.isSchwartz; let aS : DiscreteSchwartzStep S := ⟨a.toFun, hS⟩
  have hMap : HasSum (fun γ : fgSubgroup S ↦ ofStepCLM S (aS γ • stepDelta S (γ : Γ))) a :=
    (ofStepCLM S).hasSum (hasSum_stepDelta_smul S aS)
  have hEq : (fun γ : fgSubgroup S ↦ ofStepCLM S (aS γ • stepDelta S (γ : Γ))) =
      (fun γ : Γ ↦ a γ • delta γ) ∘ (Subtype.val : fgSubgroup S → Γ) := funext fun γ ↦ by
    rw [map_smul, Function.comp_apply]; congr 1; classical
    refine ext_of_forall fun g ↦ ?_
    rw [ofStepCLM_apply, stepDelta_apply, delta_apply]; simp [γ.2]
  rw [hEq] at hMap
  have hsupp : Function.support (fun γ : Γ ↦ a γ • delta γ) ⊆ (fgSubgroup S : Set Γ) :=
    fun γ hγ ↦ by
      by_contra hnot
      exact hγ (by change a γ • delta γ = 0; rw [hS.1 γ hnot, zero_smul])
  exact (hasSum_subtype_iff_of_support_subset hsupp).mp hMap

/-- Universal continuity criterion for `ℂ`-seminorms on `DiscreteSchwartz Γ`. -/
theorem continuous_seminorm_iff_step (q : Seminorm ℂ (DiscreteSchwartz Γ)) :
    Continuous q ↔ ∀ S : Finset Γ, Continuous (q.comp (ofStep S)) :=
  TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (fun S : Finset Γ ↦ ofStep S) q

end DiscreteSchwartz

end FullSpace

/-! ### Multiplier space $O_M(\Gamma)$ and seminorm-on-basis domination -/

section Multipliers

variable {Γ : Type*} [CommGroup Γ]

/-- Multiplier predicate `IsDiscreteMultiplier u` for $O_M(\Gamma)$. -/
def IsDiscreteMultiplier (u : Γ → ℂ) : Prop :=
  ∀ a : DiscreteSchwartz Γ, IsDiscreteSchwartz (fun γ ↦ u γ * a γ)
/-- Definitional unfolding of `IsDiscreteMultiplier`. -/
theorem isDiscreteMultiplier_def (u : Γ → ℂ) :
    IsDiscreteMultiplier u = (∀ a : DiscreteSchwartz Γ, IsDiscreteSchwartz (fun γ ↦ u γ * a γ)) :=
  rfl
@[simp] theorem isDiscreteMultiplier_iff {u : Γ → ℂ} :
    IsDiscreteMultiplier u ↔ ∀ a : DiscreteSchwartz Γ, IsDiscreteSchwartz (fun γ ↦ u γ * a γ) :=
  Iff.rfl

private theorem isRapidDecayOn_mul_of_polyGrowth {S : Finset Γ} {u a : Γ → ℂ}
    {d : ℕ} {Cu : ℝ} (hCu : ∀ γ ∈ fgSubgroup S, ‖u γ‖ ≤ Cu * (1 + (wordLen S γ : ℝ)) ^ d)
    (ha : IsRapidDecayOn S a) : IsRapidDecayOn S (fun γ ↦ u γ * a γ) := by
  refine ⟨fun γ hγ ↦ by dsimp only; rw [ha.1 γ hγ, mul_zero], fun k ↦ ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 (k + d)
  refine ⟨max Cu 0 * max Ca 0, fun γ hγ ↦ ?_⟩
  dsimp only; rw [norm_mul]
  have hu_le : ‖u γ‖ ≤ max Cu 0 * (1 + (wordLen S γ : ℝ)) ^ d :=
    (hCu γ hγ).trans (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (by positivity))
  calc (1 + (wordLen S γ : ℝ)) ^ k * (‖u γ‖ * ‖a γ‖)
      ≤ (1 + (wordLen S γ : ℝ)) ^ k *
          ((max Cu 0 * (1 + (wordLen S γ : ℝ)) ^ d) * ‖a γ‖) := by gcongr
    _ = max Cu 0 * ((1 + (wordLen S γ : ℝ)) ^ (k + d) * ‖a γ‖) := by rw [pow_add]; ring
    _ ≤ max Cu 0 * max Ca 0 :=
        mul_le_mul_of_nonneg_left ((hCa γ hγ).trans (le_max_left Ca 0)) (le_max_right Cu 0)

/-- **Polynomial-growth characterization of $O_M(\Gamma)$**: `u` is a multiplier on $S(\Gamma)$
if and only if `‖u γ‖` grows at most polynomially in `1 + wordLen S γ` on every `fgSubgroup S`. -/
theorem isDiscreteMultiplier_iff_polyGrowth {u : Γ → ℂ} :
    IsDiscreteMultiplier u ↔
      ∀ S : Finset Γ, ∃ k : ℕ, ∃ C : ℝ, ∀ γ ∈ fgSubgroup S,
        ‖u γ‖ ≤ C * (1 + (wordLen S γ : ℝ)) ^ k := by
  refine ⟨fun hu S ↦ ?_, fun hpoly a ↦
    let ⟨S, hS⟩ := a.isSchwartz; let ⟨_, _, hCu⟩ := hpoly S
    ⟨S, isRapidDecayOn_mul_of_polyGrowth hCu hS⟩⟩
  by_contra hnot; push Not at hnot
  choose g hg_mem hg_gt using fun k : ℕ ↦ hnot k (((k + 1 : ℕ) : ℝ) ^ 3)
  let term : Γ → ℕ → ℝ := fun x k ↦
    by classical exact if x = g k then (((k + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S x : ℝ)) ^ k)⁻¹
      else 0
  have hterm_nn : ∀ x k, 0 ≤ term x k := fun x k ↦ by
    classical dsimp only [term]; split_ifs <;> positivity
  have hinv2 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  have hterm_sum : ∀ x, Summable (term x) := fun x ↦
    hinv2.of_nonneg_of_le (hterm_nn x) fun k ↦ by
      classical dsimp only [term]; split_ifs
      · rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S x)]))
      · positivity
  let aFun : Γ → ℂ := fun x ↦ ((∑' k : ℕ, term x k : ℝ) : ℂ)
  have ha_norm : ∀ x, ‖aFun x‖ = ∑' k : ℕ, term x k := fun x ↦ by
    simp only [aFun, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (tsum_nonneg (hterm_nn x))
  have ha_rapid : IsRapidDecayOn S aFun := by
    refine ⟨fun x hx ↦ ?_, fun m ↦ ?_⟩
    · have h0 : ∀ k, term x k = 0 := fun k ↦ by
        classical simp [term, show x ≠ g k from fun heq ↦ hx (heq ▸ hg_mem k)]
      simp [aFun, h0]
    · refine ⟨(∑ k ∈ Finset.range m, (1 + (wordLen S (g k) : ℝ)) ^ m * term (g k) k) +
          ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹, fun x _ ↦ ?_⟩
      have hmul : Summable (fun k : ℕ ↦ (1 + (wordLen S x : ℝ)) ^ m * term x k) :=
        (hterm_sum x).mul_left _
      rw [ha_norm x, ← tsum_mul_left, ← hmul.sum_add_tsum_nat_add m]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
      · classical by_cases hx : x = g k
        · rw [hx]
        · rw [show term x k = 0 by simp [term, hx], mul_zero]
          exact mul_nonneg (by positivity) (hterm_nn (g k) k)
      · have hle_tail : ∑' k : ℕ, (1 + (wordLen S x : ℝ)) ^ m * term x (k + m) ≤
            ∑' k : ℕ, (((k + m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine ((summable_nat_add_iff m).mpr hmul).tsum_le_tsum (fun k ↦ ?_)
            ((summable_nat_add_iff m).mpr hinv2)
          classical dsimp only [term]; split_ifs
          · have hpow : (1 + (wordLen S x : ℝ)) ^ m ≤ (1 + (wordLen S x : ℝ)) ^ (k + m) :=
              pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S x)])
                (Nat.le_add_left m k)
            have hp1 : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) ^ 2 := by positivity
            have hp2 : (0 : ℝ) < (1 + (wordLen S x : ℝ)) ^ (k + m) := by positivity
            calc (1 + (wordLen S x : ℝ)) ^ m *
                    (((k + m + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S x : ℝ)) ^ (k + m))⁻¹
                ≤ (1 + (wordLen S x : ℝ)) ^ (k + m) *
                    (((k + m + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S x : ℝ)) ^ (k + m))⁻¹ :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
              _ = (((k + m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hp1.ne', hp2.ne']
          · rw [mul_zero]; positivity
        have hadd := hinv2.sum_add_tsum_nat_add m
        have hnn : 0 ≤ ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
  obtain ⟨S', hS'⟩ := hu ⟨aFun, ⟨S, ha_rapid⟩⟩; obtain ⟨M, hM⟩ := hS'.2 0
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have ha_ge : (((k + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S (g k) : ℝ)) ^ k)⁻¹ ≤ ‖aFun (g k)‖ := by
    rw [ha_norm]
    have hle := (hterm_sum (g k)).le_tsum k fun j _ ↦ hterm_nn (g k) j
    rwa [show term (g k) k = (((k + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S (g k) : ℝ)) ^ k)⁻¹ by
      classical simp [term]] at hle
  have hprod_gt : ((k + 1 : ℕ) : ℝ) < ‖u (g k) * aFun (g k)‖ := by
    rw [norm_mul]
    have hgt1 := (mul_lt_mul_of_pos_right (hg_gt k) (inv_pos.mpr (by positivity :
      (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S (g k) : ℝ)) ^ k))).trans_le
      (mul_le_mul_of_nonneg_left ha_ge (norm_nonneg _))
    have heq : ((k + 1 : ℕ) : ℝ) ^ 3 * (1 + (wordLen S (g k) : ℝ)) ^ k *
        (((k + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLen S (g k) : ℝ)) ^ k)⁻¹ = ((k + 1 : ℕ) : ℝ) := by
      have hp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < (1 + (wordLen S (g k) : ℝ)) ^ k := by positivity
      field_simp [hp1.ne', hp2.ne']
    rwa [heq] at hgt1
  have hprod_le : ‖u (g k) * aFun (g k)‖ ≤ max M 0 := by
    by_cases hmem' : g k ∈ fgSubgroup S'
    · have h0 := hM (g k) hmem'; simp only [pow_zero, one_mul] at h0
      exact h0.trans (le_max_left M 0)
    · rw [show u (g k) * aFun (g k) = 0 from hS'.1 (g k) hmem', norm_zero]
      exact le_max_right M 0
  have hcast : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  linarith

/-- Multiplication by `u ∈ O_M(Γ)` as a continuous linear operator on `DiscreteSchwartz Γ`. -/
noncomputable def mulByMultiplierCLM {u : Γ → ℂ} (hu : IsDiscreteMultiplier u) :
    DiscreteSchwartz Γ →L[ℂ] DiscreteSchwartz Γ :=
  let f : DiscreteSchwartz Γ →ₗ[ℂ] DiscreteSchwartz Γ :=
    { toFun := fun a ↦ ⟨fun γ ↦ u γ * a γ, hu a⟩
      map_add' := fun a b ↦ DiscreteSchwartz.ext_of_forall fun γ ↦ mul_add (u γ) (a γ) (b γ)
      map_smul' := fun c a ↦ DiscreteSchwartz.ext_of_forall fun γ ↦ by
        simp only [DiscreteSchwartz.coe_smul, smul_eq_mul, RingHom.id_apply]; ring }
  { __ := f
    cont :=
      (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset Γ ↦ (DiscreteSchwartz.ofStep S).restrictScalars ℝ) f).mpr fun S ↦ by
          obtain ⟨d, Cu, hCu⟩ := isDiscreteMultiplier_iff_polyGrowth.mp hu S
          let C' : ℝ := max Cu 0
          let stepMap : DiscreteSchwartzStep S →ₗ[ℂ] DiscreteSchwartzStep S :=
            { toFun := fun a ↦ ⟨_, isRapidDecayOn_mul_of_polyGrowth hCu a.rapidDecay⟩
              map_add' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ mul_add _ _ _
              map_smul' := fun _ _ ↦ DiscreteSchwartzStep.ext_of_forall fun _ ↦ by
                simp only [DiscreteSchwartzStep.coe_smul, smul_eq_mul, RingHom.id_apply]; ring }
          have hstep_cont : Continuous stepMap :=
            (DiscreteSchwartzStep.withSeminorms_stepSeminorm S).continuous_of_isBounded
              (DiscreteSchwartzStep.withSeminorms_stepSeminorm S) stepMap fun k ↦
              ⟨{k + d}, ⟨C', le_max_right Cu 0⟩, fun a ↦ by
                simp only [Seminorm.comp_apply, Finset.sup_singleton]
                change stepSeminorm S k (stepMap a) ≤ C' * stepSeminorm S (k + d) a
                rw [stepSeminorm_apply]; refine ciSup_le fun γ ↦ ?_
                change (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖u (γ : Γ) * a (γ : Γ)‖ ≤ _
                rw [norm_mul]
                have hu_le : ‖u (γ : Γ)‖ ≤ C' * (1 + (wordLen S (γ : Γ) : ℝ)) ^ d :=
                  (hCu (γ : Γ) γ.2).trans
                    (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (by positivity))
                calc (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * (‖u (γ : Γ)‖ * ‖a (γ : Γ)‖)
                    ≤ C' * ((1 + (wordLen S (γ : Γ) : ℝ)) ^ (k + d) * ‖a (γ : Γ)‖) := by
                      rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left hu_le (by positivity :
                        0 ≤ (1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a (γ : Γ)‖)]
                  _ ≤ C' * stepSeminorm S (k + d) a := mul_le_mul_of_nonneg_left
                        (weight_mul_norm_le_stepSeminorm S (k + d) a γ) (le_max_right Cu 0)⟩
          exact (DiscreteSchwartz.ofStepCLM S).continuous.comp hstep_cont }
@[simp] theorem mulByMultiplierCLM_apply {u : Γ → ℂ} (hu : IsDiscreteMultiplier u)
    (a : DiscreteSchwartz Γ) (γ : Γ) : mulByMultiplierCLM hu a γ = u γ * a γ := rfl

/-- **Seminorm-on-basis theorem**: for every continuous `ℂ`-seminorm `q` on `DiscreteSchwartz Γ`,
`γ ↦ (q (delta γ) : ℂ)` lies in $O_M(\Gamma)$. -/
theorem isDiscreteMultiplier_seminorm_delta {q : Seminorm ℂ (DiscreteSchwartz Γ)}
    (hq : Continuous q) :
    IsDiscreteMultiplier (fun γ ↦ (q (DiscreteSchwartz.delta γ) : ℂ)) := by
  rw [isDiscreteMultiplier_iff_polyGrowth]; intro S
  obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous
    (DiscreteSchwartzStep.withSeminorms_stepSeminorm S)
    (q.comp (DiscreteSchwartz.ofStep S)) ((DiscreteSchwartz.continuous_seminorm_iff_step q).mp hq S)
  let k : ℕ := s.sup id
  refine ⟨k, (C : ℝ), fun γ hγ ↦ ?_⟩
  have hdelta_eq : DiscreteSchwartz.ofStep S (stepDelta S γ) = DiscreteSchwartz.delta γ := by
    refine DiscreteSchwartz.ext_of_forall fun g ↦ ?_
    classical
    rw [DiscreteSchwartz.ofStep_apply, stepDelta_apply, DiscreteSchwartz.delta_apply]; simp [hγ]
  have hsup_le : (s.sup (stepSeminorm S)) (stepDelta S γ) ≤ (1 + (wordLen S γ : ℝ)) ^ k :=
    Seminorm.finset_sup_apply_le (by positivity) fun j hj ↦ by
      rw [stepSeminorm_apply]; refine ciSup_le fun g ↦ ?_
      classical rw [stepDelta_apply]; split_ifs with h
      · rw [h.1, norm_one, mul_one]
        exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (wordLen S γ)])
          (Finset.le_sup (f := id) hj)
      · rw [norm_zero, mul_zero]; positivity
  have hq_le : q (DiscreteSchwartz.delta γ) ≤ (C : ℝ) * (1 + (wordLen S γ : ℝ)) ^ k := by
    have h1 := hle (stepDelta S γ); rw [Seminorm.comp_apply, hdelta_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg)
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg q _)] using hq_le
/-- Absolute summability of `γ ↦ ‖a γ‖ * q (delta γ)` for every continuous seminorm `q`. -/
theorem summable_norm_mul_seminorm_delta {q : Seminorm ℂ (DiscreteSchwartz Γ)}
    (hq : Continuous q) (a : DiscreteSchwartz Γ) :
    Summable (fun γ : Γ ↦ ‖a γ‖ * q (DiscreteSchwartz.delta γ)) :=
  (DiscreteSchwartz.summable_norm
    (mulByMultiplierCLM (isDiscreteMultiplier_seminorm_delta hq) a)).congr fun γ ↦ by
      rw [mulByMultiplierCLM_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (apply_nonneg q _), mul_comm]

/-- The absolute basis-majorant seminorm `absSeminorm q hq a = ∑' γ, ‖a γ‖ * q (delta γ)`. -/
noncomputable def absSeminorm (q : Seminorm ℂ (DiscreteSchwartz Γ)) (hq : Continuous q) :
    Seminorm ℂ (DiscreteSchwartz Γ) where
  toFun a := ∑' γ : Γ, ‖a γ‖ * q (DiscreteSchwartz.delta γ)
  map_zero' := by simp
  add_le' a b := by
    have ha := summable_norm_mul_seminorm_delta hq a
    have hb := summable_norm_mul_seminorm_delta hq b
    calc ∑' γ : Γ, ‖(a + b) γ‖ * q (DiscreteSchwartz.delta γ)
        ≤ ∑' γ : Γ, (‖a γ‖ * q (DiscreteSchwartz.delta γ) +
            ‖b γ‖ * q (DiscreteSchwartz.delta γ)) :=
          (summable_norm_mul_seminorm_delta hq (a + b)).tsum_le_tsum (fun γ ↦ by
            rw [DiscreteSchwartz.coe_add]
            have h1 := mul_le_mul_of_nonneg_right (norm_add_le (a γ) (b γ))
              (apply_nonneg q (DiscreteSchwartz.delta γ))
            linarith) (ha.add hb)
      _ = (∑' γ : Γ, ‖a γ‖ * q (DiscreteSchwartz.delta γ)) +
            ∑' γ : Γ, ‖b γ‖ * q (DiscreteSchwartz.delta γ) := ha.tsum_add hb
  neg' a := by simp
  smul' c a := by
    simp only [DiscreteSchwartz.coe_smul, smul_eq_mul, norm_mul, mul_assoc, tsum_mul_left]
/-- Exact series formula for `absSeminorm q hq`. -/
theorem absSeminorm_apply (q : Seminorm ℂ (DiscreteSchwartz Γ)) (hq : Continuous q)
    (a : DiscreteSchwartz Γ) :
    absSeminorm q hq a = ∑' γ : Γ, ‖a γ‖ * q (DiscreteSchwartz.delta γ) := rfl
/-- Every continuous seminorm `q` on `DiscreteSchwartz Γ` is dominated by `absSeminorm q hq`. -/
theorem le_absSeminorm (q : Seminorm ℂ (DiscreteSchwartz Γ)) (hq : Continuous q) :
    q ≤ absSeminorm q hq := fun a ↦ by
  refine le_of_tendsto (hq.continuousAt.tendsto.comp (DiscreteSchwartz.hasSum_delta_smul a))
    (Eventually.of_forall fun s ↦ ?_)
  calc q (∑ γ ∈ s, a γ • DiscreteSchwartz.delta γ)
      ≤ ∑ γ ∈ s, q (a γ • DiscreteSchwartz.delta γ) :=
        Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) s _
    _ = ∑ γ ∈ s, ‖a γ‖ * q (DiscreteSchwartz.delta γ) :=
        Finset.sum_congr rfl fun γ _ ↦ map_smul_eq_mul q (a γ) _
    _ ≤ ∑' γ : Γ, ‖a γ‖ * q (DiscreteSchwartz.delta γ) :=
        (summable_norm_mul_seminorm_delta hq a).sum_le_tsum s fun _ _ ↦
          mul_nonneg (norm_nonneg _) (apply_nonneg q _)
/-- The absolute basis-majorant `absSeminorm q hq` is continuous on `DiscreteSchwartz Γ`. -/
theorem continuous_absSeminorm (q : Seminorm ℂ (DiscreteSchwartz Γ)) (hq : Continuous q) :
    Continuous (absSeminorm q hq) := by
  rw [DiscreteSchwartz.continuous_seminorm_iff_step]; intro S
  obtain ⟨k, C, hC⟩ :=
    isDiscreteMultiplier_iff_polyGrowth.mp (isDiscreteMultiplier_seminorm_delta hq) S
  let C' : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hcont : Continuous (C' • stepL1Seminorm S k) :=
    continuous_const.mul
      ((DiscreteSchwartzStep.withSeminorms_stepL1Seminorm S).continuous_seminorm k)
  refine Seminorm.continuous_of_le (q := C' • stepL1Seminorm S k) hcont fun a ↦ ?_
  change absSeminorm q hq (DiscreteSchwartz.ofStep S a) ≤ (C' : ℝ) * stepL1Seminorm S k a
  rw [absSeminorm_apply, stepL1Seminorm_apply]
  have hsupp : Function.support (fun γ : Γ ↦ ‖a γ‖ * q (DiscreteSchwartz.delta γ)) ⊆
      (fgSubgroup S : Set Γ) := fun γ hγ ↦ by
    by_contra hnot
    exact hγ (by change ‖a γ‖ * _ = 0; rw [a.apply_eq_zero_of_notMem hnot, norm_zero, zero_mul])
  change ∑' γ : Γ, ‖a γ‖ * q (DiscreteSchwartz.delta γ) ≤ _
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← tsum_mul_left]
  have hsum_sub : Summable (fun γ : fgSubgroup S ↦ ‖a (γ : Γ)‖ * q (DiscreteSchwartz.delta γ)) :=
    let ⟨L, hL⟩ := summable_norm_mul_seminorm_delta hq (DiscreteSchwartz.ofStep S a)
    ⟨L, (hasSum_subtype_iff_of_support_subset hsupp).mpr hL⟩
  refine hsum_sub.tsum_le_tsum (fun γ ↦ ?_) ((a.summable_weight_mul_norm k).mul_left (C' : ℝ))
  have hq_le : q (DiscreteSchwartz.delta (γ : Γ)) ≤
      (C' : ℝ) * (1 + (wordLen S (γ : Γ) : ℝ)) ^ k := by
    have h1 := hC (γ : Γ) γ.2
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg q _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc ‖a (γ : Γ)‖ * q (DiscreteSchwartz.delta (γ : Γ))
      ≤ ‖a (γ : Γ)‖ * ((C' : ℝ) * (1 + (wordLen S (γ : Γ) : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)
    _ = (C' : ℝ) * ((1 + (wordLen S (γ : Γ) : ℝ)) ^ k * ‖a (γ : Γ)‖) := by ring
end Multipliers
end LocallyConvex.PeriodicSchauder
