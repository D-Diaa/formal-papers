/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.Supermatrix.GrassmannSuperfunction
public import PaperLib.Algebra.Superalgebra.Supermatrix.HolomorphicSuperfunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Functorial Grassmann Splitting and Schwartz Superfunction Pullbacks

Algebraic splitting and permutation functoriality for complex Grassmann algebras
$\Lambda_{2K}$ together with Schwartz-superfunction slicing, temperate Gaussian multipliers, and
measure-preserving pullbacks, proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.exteriorAlgebra_map_mem_grading`,
  `PaperLib.ProbabilityTheory.exteriorAlgebra_map_oddMonomial`,
  `PaperLib.ProbabilityTheory.exteriorAlgebra_map_holomorphicEval`:
  functoriality of parity grading and holomorphic Berezin superfunction evaluation under linear
  maps of Grassmann generator spaces.
* `ProbabilityTheory.grassmannPermLin`, `ProbabilityTheory.berezinIntegral_grassmannPermMap`:
  Berezin integral invariance under generator-pair permutations.
* `ProbabilityTheory.grassmannEmbedLeftLin`, `ProbabilityTheory.grassmannEmbedRightLin`,
  `ProbabilityTheory.grassmannProjLeftLin`, `ProbabilityTheory.grassmannTopRight`,
  `ProbabilityTheory.mul_topRight_eq_embedLeft_projLeft`,
  `ProbabilityTheory.berezinIntegral_embedLeft_mul_topRight`:
  splitting of $\Lambda_{2(K_0 + K_1)}$ into left and right Grassmann blocks and partial top-form
  reduction.
* `ProbabilityTheory.hasTemperateGrowth_exp_neg_mul_sq`, `ProbabilityTheory.schwartzSuperSlice`,
  `ProbabilityTheory.schwartzSuperCompCLE`,
  `ProbabilityTheory.berezinLebesgueIntegral_compCLE`:
  temperate Gaussian multipliers, product slicing, and measure-preserving pullbacks on
  `SchwartzSuperfunction`.

## References

* F. A. Berezin, *Introduction to Superanalysis*, Mathematical Physics and Applied Mathematics,
  Vol. 9, D. Reidel, Dordrecht, 1987, ISBN 978-90-277-1668-2.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Superalgebra PaperLib.Superalgebra
open scoped BigOperators ContDiff ExteriorAlgebra Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Grassmann Algebra Functoriality, Permutations, and Splitting -/

/-- Linear map on Grassmann generator spaces induced by a partial map `f : Fin K → Option (Fin K')`
acting identically on both the `θ` and `θ*` blocks. -/
def grassmannLinearMapOfFun {K K' : ℕ} (f : Fin K → Option (Fin K')) :
    (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ) where
  toFun v j := match j with
    | Sum.inl q => ∑ p : Fin K, if f p = some q then v (Sum.inl p) else 0
    | Sum.inr q => ∑ p : Fin K, if f p = some q then v (Sum.inr p) else 0
  map_add' v w := by
    ext j; rcases j with q | q <;>
    · simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c v := by
    ext j; rcases j with q | q <;>
    · simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

theorem grassmannLinearMapOfFun_single_inl {K K' : ℕ} (f : Fin K → Option (Fin K'))
    (p : Fin K) :
    grassmannLinearMapOfFun f (Pi.single (Sum.inl p) (1 : ℂ)) =
      match f p with
      | some q => Pi.single (Sum.inl q) (1 : ℂ)
      | none => 0 := by
  ext j
  rcases hfp : f p with _ | q <;> rcases j with q' | q'
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    by_cases hp' : p' = p
    · subst hp'; simp [hfp]
    · simp [Pi.single_eq_of_ne (show (Sum.inl p' : Fin K ⊕ Fin K) ≠ Sum.inl p by simp [hp'])]
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    exact Finset.sum_eq_zero fun p' _ ↦ by simp [Pi.single_eq_of_ne]
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p]
    · simp only [hfp, Option.some.injEq, Pi.single_eq_same]
      by_cases hqq' : q = q'
      · subst hqq'; simp
      · simp [hqq']
    · intro p' _ hp'
      simp [Pi.single_eq_of_ne (show (Sum.inl p' : Fin K ⊕ Fin K) ≠ Sum.inl p by simp [hp'])]
    · intro h; exact absurd (Finset.mem_univ p) h
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne (by simp)]
    exact Finset.sum_eq_zero fun p' _ ↦ by simp [Pi.single_eq_of_ne]

theorem grassmannLinearMapOfFun_single_inr {K K' : ℕ} (f : Fin K → Option (Fin K'))
    (p : Fin K) :
    grassmannLinearMapOfFun f (Pi.single (Sum.inr p) (1 : ℂ)) =
      match f p with
      | some q => Pi.single (Sum.inr q) (1 : ℂ)
      | none => 0 := by
  ext j
  rcases hfp : f p with _ | q <;> rcases j with q' | q'
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    exact Finset.sum_eq_zero fun p' _ ↦ by simp [Pi.single_eq_of_ne]
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    by_cases hp' : p' = p
    · subst hp'; simp [hfp]
    · simp [Pi.single_eq_of_ne (show (Sum.inr p' : Fin K ⊕ Fin K) ≠ Sum.inr p by simp [hp'])]
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne (by simp)]
    exact Finset.sum_eq_zero fun p' _ ↦ by simp [Pi.single_eq_of_ne]
  · simp only [grassmannLinearMapOfFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p]
    · simp only [hfp, Option.some.injEq, Pi.single_eq_same]
      by_cases hqq' : q = q'
      · subst hqq'; simp
      · simp [hqq']
    · intro p' _ hp'
      simp [Pi.single_eq_of_ne (show (Sum.inr p' : Fin K ⊕ Fin K) ≠ Sum.inr p by simp [hp'])]
    · intro h; exact absurd (Finset.mem_univ p) h

theorem ι_mem_exteriorPower_one {K : ℕ} (v : Fin K ⊕ Fin K → ℂ) :
    ExteriorAlgebra.ι ℂ v ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) := by
  change ExteriorAlgebra.ι ℂ v ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 1
  rw [pow_one]
  exact LinearMap.mem_range_self _ v

theorem exteriorAlgebra_map_mem_exteriorPower {K K' n : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ)) {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ)) :
    ExteriorAlgebra.map f x ∈ ⋀[ℂ]^n (Fin K' ⊕ Fin K' → ℂ) := by
  induction n generalizing x with
  | zero =>
    change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hx
    rw [pow_zero, Submodule.one_eq_range] at hx
    obtain ⟨c, rfl⟩ := hx
    simp [AlgHom.commutes]
  | succ n ih =>
    change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ (n + 1) at hx
    rw [pow_succ] at hx
    have hle : (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ n *
        LinearMap.range (ExteriorAlgebra.ι ℂ) ≤
        Submodule.comap (ExteriorAlgebra.map f).toLinearMap
          (⋀[ℂ]^(n + 1) (Fin K' ⊕ Fin K' → ℂ)) := by
      rw [Submodule.mul_le]
      rintro a ha _ ⟨v, rfl⟩
      change ExteriorAlgebra.map f (a * ExteriorAlgebra.ι ℂ v) ∈ ⋀[ℂ]^(n + 1) _
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
      exact SetLike.mul_mem_graded (ih ha) (ι_mem_exteriorPower_one (f v))
    exact hle hx

theorem mem_evenOdd_of_mem_grading {K : ℕ} {i : ZMod 2} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K i) :
    x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ)) i := by
  rwa [← grassmannGrading_def]

theorem exteriorPower_le_grassmannGrading (K n : ℕ) :
    ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ) ≤ grassmannGrading K (n : ZMod 2) := by
  induction n with
  | zero =>
    rintro x hx; change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hx
    rw [pow_zero, Submodule.one_eq_range] at hx; obtain ⟨c, rfl⟩ := hx
    simpa using SetLike.algebraMap_mem_graded (grassmannGrading K) c
  | succ n ih =>
    change (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ (n + 1) ≤ _
    rw [pow_succ, Submodule.mul_le]
    rintro a ha _ ⟨v, rfl⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact SetLike.mul_mem_graded (ih ha) (by
      rw [grassmannGrading_def]
      exact CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ)) v)

theorem grassmannBasis_mem_exteriorPower (K : ℕ) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra S ∈ ⋀[ℂ]^S.card (Fin K ⊕ Fin K → ℂ) := by
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  have hlen : ((S.sort (· ≤ ·)).map fun i ↦ ExteriorAlgebra.ι ℂ (grassmannBasis K i)).length =
      S.card := by rw [List.length_map, Finset.length_sort]
  rw [← hlen]
  have hlist : ∀ L : List (Fin (2 * K)),
      (L.map fun i ↦ ExteriorAlgebra.ι ℂ (grassmannBasis K i)).prod ∈
        ⋀[ℂ]^(L.map fun i ↦ ExteriorAlgebra.ι ℂ (grassmannBasis K i)).length
          (Fin K ⊕ Fin K → ℂ) := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact SetLike.mul_mem_graded (ι_mem_exteriorPower_one _) ih
  exact hlist (S.sort (· ≤ ·))

theorem grassmann_even_odd_exists {K : ℕ} (y : ComplexGrassmannAlgebra K) :
    ∃ (y0 : ↥(grassmannGrading K 0)) (y1 : ↥(grassmannGrading K 1)),
      y = (y0 : ComplexGrassmannAlgebra K) + (y1 : ComplexGrassmannAlgebra K) := by
  let y0 : ComplexGrassmannAlgebra K :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * K)) ↦ Even S.card),
      ((grassmannBasis K).ExteriorAlgebra.repr y S) • (grassmannBasis K).ExteriorAlgebra S
  let y1 : ComplexGrassmannAlgebra K :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * K)) ↦ ¬ Even S.card),
      ((grassmannBasis K).ExteriorAlgebra.repr y S) • (grassmannBasis K).ExteriorAlgebra S
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hy0 : y0 ∈ grassmannGrading K 0 := by
    refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hS).2
    have h0 : (S.card : ZMod 2) = 0 := by
      rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul]
    exact h0 ▸ exteriorPower_le_grassmannGrading K S.card (grassmannBasis_mem_exteriorPower K S)
  have hy1 : y1 ∈ grassmannGrading K 1 := by
    refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
    have h1 : (S.card : ZMod 2) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2z, zero_mul, zero_add]
    exact h1 ▸ exteriorPower_le_grassmannGrading K S.card (grassmannBasis_mem_exteriorPower K S)
  refine ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩, ?_⟩
  change y = y0 + y1
  rw [Finset.sum_filter_add_sum_filter_not, (grassmannBasis K).ExteriorAlgebra.sum_repr y]

theorem exteriorAlgebra_map_mem_grading {K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ)) {i : ZMod 2}
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ grassmannGrading K i) :
    ExteriorAlgebra.map f x ∈ grassmannGrading K' i := by
  have hinv : ∀ y : ComplexGrassmannAlgebra K,
      CliffordAlgebra.involute (Q := 0) (ExteriorAlgebra.map f y) =
        ExteriorAlgebra.map f (CliffordAlgebra.involute (Q := 0) y) := fun y ↦ by
    induction y using ExteriorAlgebra.induction with
    | algebraMap c => simp [AlgHom.commutes]
    | ι v => simp [ExteriorAlgebra.map_apply_ι, CliffordAlgebra.involute_ι]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul a b iha ihb => simp [map_mul, iha, ihb]
  obtain ⟨y0, y1, hy⟩ := grassmann_even_odd_exists (ExteriorAlgebra.map f x)
  have hiy : CliffordAlgebra.involute (Q := 0) (ExteriorAlgebra.map f x) = (y0 : _) - (y1 : _) := by
    conv_lhs => rw [hy]
    rw [map_add, CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading y0.2),
      CliffordAlgebra.involute_eq_of_mem_odd (mem_evenOdd_of_mem_grading y1.2), sub_eq_add_neg]
  fin_cases i
  · have heq : (y0 : ComplexGrassmannAlgebra K') - y1 = (y0 : _) + y1 := by
      rw [← hiy, ← hy, hinv,
        CliffordAlgebra.involute_eq_of_mem_even (mem_evenOdd_of_mem_grading hx)]
    have h2 : (2 : ℂ) • (y1 : ComplexGrassmannAlgebra K') = 0 := by
      rw [two_smul]
      have := congrArg (fun z ↦ (y0 : ComplexGrassmannAlgebra K') + y1 - z) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hy1 : (y1 : ComplexGrassmannAlgebra K') = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hy, hy1, add_zero]; exact y0.2
  · have heq : (y0 : ComplexGrassmannAlgebra K') - y1 = -((y0 : _) + y1) := by
      rw [← hiy, ← hy, hinv,
        CliffordAlgebra.involute_eq_of_mem_odd (mem_evenOdd_of_mem_grading hx), map_neg]
    have h2 : (2 : ℂ) • (y0 : ComplexGrassmannAlgebra K') = 0 := by
      rw [two_smul]
      have := congrArg (fun z ↦ ((y0 : ComplexGrassmannAlgebra K') + y1) + z) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hy0 : (y0 : ComplexGrassmannAlgebra K') = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hy, hy0, zero_add]; exact y1.2

theorem grassmannBody_exteriorAlgebra_map {K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ)) (x : ComplexGrassmannAlgebra K) :
    grassmannBody K' (ExteriorAlgebra.map f x) = grassmannBody K x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι v => simp [grassmannBody_def, ExteriorAlgebra.map_apply_ι, exteriorAugmentation_ι]
  | mul a b iha ihb => simp [map_mul, iha, ihb]
  | add a b iha ihb => simp [map_add, iha, ihb]

theorem grassmannSoul_exteriorAlgebra_map {K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ)) (x : ComplexGrassmannAlgebra K) :
    grassmannSoul K' (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (grassmannSoul K x) := by
  rw [grassmannSoul_def, grassmannSoul_def, map_sub, grassmannBody_exteriorAlgebra_map,
    AlgHom.commutes]

theorem exteriorAlgebra_map_holomorphicEvenEval {N₀ K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ))
    (g : (Fin N₀ → ℂ) → ℂ) (z : Fin N₀ → ↥(grassmannGrading K 0)) :
    ExteriorAlgebra.map f (holomorphicEvenEval K g z) =
      holomorphicEvenEval K' g
        (fun i ↦ ⟨ExteriorAlgebra.map f (z i), exteriorAlgebra_map_mem_grading f (z i).2⟩) := by
  let z' : Fin N₀ → ↥(grassmannGrading K' 0) :=
    fun i ↦ ⟨ExteriorAlgebra.map f (z i), exteriorAlgebra_map_mem_grading f (z i).2⟩
  let M := max K K'
  have hbody : (fun i ↦ grassmannBody K' (z' i : ComplexGrassmannAlgebra K')) =
      fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K) :=
    funext fun i ↦ grassmannBody_exteriorAlgebra_map f (z i)
  have hsoul : ∀ (n : ℕ) (α : Fin n → Fin N₀),
      ExteriorAlgebra.map f
        (List.ofFn fun r : Fin n ↦ grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K)).prod =
      (List.ofFn fun r : Fin n ↦
        grassmannSoul K' (z' (α r) : ComplexGrassmannAlgebra K')).prod := by
    intro n α
    rw [map_list_prod, List.map_ofFn]
    congr 1; refine List.ofFn_inj.mpr (funext fun r ↦ ?_)
    exact (grassmannSoul_exteriorAlgebra_map f (z (α r))).symm
  let term : ℕ → ComplexGrassmannAlgebra K' := fun n ↦
    (n.factorial : ℂ)⁻¹ • ∑ α : Fin n → Fin N₀,
      (iteratedFDeriv ℂ n g (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
        (fun r ↦ Pi.single (α r) 1)) •
      (List.ofFn fun r : Fin n ↦ grassmannSoul K' (z' (α r) : ComplexGrassmannAlgebra K')).prod
  have hL : ExteriorAlgebra.map f (holomorphicEvenEval K g z) =
      ∑ n ∈ Finset.range (K + 1), term n := by
    rw [holomorphicEvenEval_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [map_smul, hsoul n α]
  have hR : holomorphicEvenEval K' g z' = ∑ n ∈ Finset.range (K' + 1), term n := by
    rw [holomorphicEvenEval_def]; simp_rw [hbody]; rfl
  rw [hL, hR]
  have hLM : ∑ n ∈ Finset.range (K + 1), term n = ∑ n ∈ Finset.range (M + 1), term n := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left K K')))
      fun n _ hn ↦ ?_
    have hKn : K < n := by simp only [Finset.mem_range] at hn; omega
    dsimp only [term]
    suffices h0 : ∑ α : Fin n → Fin N₀,
        (iteratedFDeriv ℂ n g (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
          (fun r ↦ Pi.single (α r) 1)) •
        (List.ofFn fun r : Fin n ↦
          grassmannSoul K' (z' (α r) : ComplexGrassmannAlgebra K')).prod = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← hsoul n α, prod_fin_soul_eq_zero_of_gt (K := K)
      (fun r ↦ grassmannSoul K (z (α r) : ComplexGrassmannAlgebra K))
      (fun r ↦ grassmannSoul_mem_zero (z (α r)).2) (fun r ↦ grassmannBody_soul K _) hKn,
      map_zero, smul_zero]
  have hRM : ∑ n ∈ Finset.range (K' + 1), term n = ∑ n ∈ Finset.range (M + 1), term n := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right K K')))
      fun n _ hn ↦ ?_
    have hKn : K' < n := by simp only [Finset.mem_range] at hn; omega
    dsimp only [term]
    suffices h0 : ∑ α : Fin n → Fin N₀,
        (iteratedFDeriv ℂ n g (fun i ↦ grassmannBody K (z i : ComplexGrassmannAlgebra K))
          (fun r ↦ Pi.single (α r) 1)) •
        (List.ofFn fun r : Fin n ↦
          grassmannSoul K' (z' (α r) : ComplexGrassmannAlgebra K')).prod = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [prod_fin_soul_eq_zero_of_gt (K := K')
      (fun r ↦ grassmannSoul K' (z' (α r) : ComplexGrassmannAlgebra K'))
      (fun r ↦ grassmannSoul_mem_zero (z' (α r)).2) (fun r ↦ grassmannBody_soul K' _) hKn,
      smul_zero]
  rw [hLM, hRM]

theorem exteriorAlgebra_map_oddMonomial {M₁ K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ))
    (θ : Fin M₁ → ↥(grassmannGrading K 1)) (S : Finset (Fin M₁)) :
    ExteriorAlgebra.map f (oddMonomial θ S) =
      oddMonomial
        (fun j ↦ ⟨ExteriorAlgebra.map f (θ j), exteriorAlgebra_map_mem_grading f (θ j).2⟩) S := by
  rw [oddMonomial_def, oddMonomial_def, map_list_prod, List.map_map]; rfl

theorem exteriorAlgebra_map_holomorphicEval {N₀ M₁ K K' : ℕ}
    (f : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ))
    (F : HolomorphicSuperfunction N₀ M₁)
    (z : Fin N₀ → ↥(grassmannGrading K 0)) (θ : Fin M₁ → ↥(grassmannGrading K 1)) :
    ExteriorAlgebra.map f (F.eval K z θ) =
      F.eval K'
        (fun i ↦ ⟨ExteriorAlgebra.map f (z i), exteriorAlgebra_map_mem_grading f (z i).2⟩)
        (fun j ↦ ⟨ExteriorAlgebra.map f (θ j), exteriorAlgebra_map_mem_grading f (θ j).2⟩) := by
  rw [HolomorphicSuperfunction.eval_def, HolomorphicSuperfunction.eval_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, exteriorAlgebra_map_holomorphicEvenEval, exteriorAlgebra_map_oddMonomial]

/-- Linear map permuting conjugate pairs of Grassmann generators via `σ : Fin K ≃ Fin K'`. -/
def grassmannPermLin {K K' : ℕ} (σ : Fin K ≃ Fin K') :
    (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] (Fin K' ⊕ Fin K' → ℂ) :=
  grassmannLinearMapOfFun (fun p ↦ some (σ p))

theorem grassmannPermMap_gen {K K' : ℕ} (σ : Fin K ≃ Fin K') (p : Fin K) :
    ExteriorAlgebra.map (grassmannPermLin σ) (grassmannGen K p) = grassmannGen K' (σ p) := by
  rw [grassmannGen_def, grassmannGen_def, ExteriorAlgebra.map_apply_ι, grassmannPermLin,
    grassmannLinearMapOfFun_single_inl]

theorem grassmannPermMap_conjGen {K K' : ℕ} (σ : Fin K ≃ Fin K') (p : Fin K) :
    ExteriorAlgebra.map (grassmannPermLin σ) (grassmannConjGen K p) =
      grassmannConjGen K' (σ p) := by
  rw [grassmannConjGen_def, grassmannConjGen_def, ExteriorAlgebra.map_apply_ι, grassmannPermLin,
    grassmannLinearMapOfFun_single_inr]

theorem berezinIntegral_grassmannPermMap {K K' : ℕ} (σ : Fin K ≃ Fin K')
    (w : ComplexGrassmannAlgebra K) :
    berezinIntegral K' (ExteriorAlgebra.map (grassmannPermLin σ) w) = berezinIntegral K w := by
  have hKK' : K = K' := by simpa using Fintype.card_congr σ
  subst hKK'
  rw [berezinIntegral_map]
  suffices hdet : LinearMap.det (grassmannPermLin σ) = 1 by rw [hdet, one_mul]
  let P : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.of fun q p ↦ if σ p = q then (1 : ℂ) else 0
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)) (Pi.basisFun ℂ (Fin K ⊕ Fin K))
      (grassmannPermLin σ) = Matrix.fromBlocks P 0 0 P := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    rcases j with p | p
    · rw [grassmannPermLin, grassmannLinearMapOfFun_single_inl]
      rcases i with q | q
      · simp only [Matrix.fromBlocks_apply₁₁, P, Matrix.of_apply]
        by_cases h : σ p = q
        · subst h; simp
        · simp [h]
      · simp [Pi.single_eq_of_ne]
    · rw [grassmannPermLin, grassmannLinearMapOfFun_single_inr]
      rcases i with q | q
      · simp [Pi.single_eq_of_ne]
      · simp only [Matrix.fromBlocks_apply₂₂, P, Matrix.of_apply]
        by_cases h : σ p = q
        · subst h; simp
        · simp [h]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)), hmat,
    Matrix.det_fromBlocks_zero₁₂]
  have hP : P = Equiv.Perm.permMatrix ℂ (σ.symm : Equiv.Perm (Fin K)) := by
    ext q p
    simp only [P, Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    by_cases h : σ p = q
    · have h' : σ.symm q = p := by rw [← h, Equiv.symm_apply_apply]
      simp [h, h']
    · have h' : σ.symm q ≠ p := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
      simp [h, h']
  rw [hP, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.symm : Equiv.Perm (Fin K))) with h | h <;>
    simp [h]

/-- Embedding of the first `K₀` Grassmann pairs into `K₀ + K₁` pairs. -/
def grassmannEmbedLeftLin (K₀ K₁ : ℕ) :
    (Fin K₀ ⊕ Fin K₀ → ℂ) →ₗ[ℂ] (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) :=
  grassmannLinearMapOfFun (fun p ↦ some (finSumFinEquiv (Sum.inl p)))

/-- Embedding of the last `K₁` Grassmann pairs into `K₀ + K₁` pairs. -/
def grassmannEmbedRightLin (K₀ K₁ : ℕ) :
    (Fin K₁ ⊕ Fin K₁ → ℂ) →ₗ[ℂ] (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) :=
  grassmannLinearMapOfFun (fun q ↦ some (finSumFinEquiv (Sum.inr q)))

/-- Projection from `K₀ + K₁` Grassmann pairs onto the first `K₀` pairs, killing the last `K₁`. -/
def grassmannProjLeftLin (K₀ K₁ : ℕ) :
    (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) →ₗ[ℂ] (Fin K₀ ⊕ Fin K₀ → ℂ) :=
  grassmannLinearMapOfFun (fun r ↦ match finSumFinEquiv.symm r with
    | Sum.inl p => some p
    | Sum.inr _ => none)

theorem grassmannEmbedLeft_gen (K₀ K₁ : ℕ) (p : Fin K₀) :
    ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (grassmannGen K₀ p) =
      grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p)) := by
  rw [grassmannGen_def, grassmannGen_def, ExteriorAlgebra.map_apply_ι, grassmannEmbedLeftLin,
    grassmannLinearMapOfFun_single_inl]

theorem grassmannEmbedLeft_conjGen (K₀ K₁ : ℕ) (p : Fin K₀) :
    ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (grassmannConjGen K₀ p) =
      grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inl p)) := by
  rw [grassmannConjGen_def, grassmannConjGen_def, ExteriorAlgebra.map_apply_ι,
    grassmannEmbedLeftLin, grassmannLinearMapOfFun_single_inr]

theorem grassmannEmbedRight_gen (K₀ K₁ : ℕ) (q : Fin K₁) :
    ExteriorAlgebra.map (grassmannEmbedRightLin K₀ K₁) (grassmannGen K₁ q) =
      grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) := by
  rw [grassmannGen_def, grassmannGen_def, ExteriorAlgebra.map_apply_ι, grassmannEmbedRightLin,
    grassmannLinearMapOfFun_single_inl]

theorem grassmannEmbedRight_conjGen (K₀ K₁ : ℕ) (q : Fin K₁) :
    ExteriorAlgebra.map (grassmannEmbedRightLin K₀ K₁) (grassmannConjGen K₁ q) =
      grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) := by
  rw [grassmannConjGen_def, grassmannConjGen_def, ExteriorAlgebra.map_apply_ι,
    grassmannEmbedRightLin, grassmannLinearMapOfFun_single_inr]

theorem grassmannProjLeft_comp_embedLeft (K₀ K₁ : ℕ) :
    (grassmannProjLeftLin K₀ K₁).comp (grassmannEmbedLeftLin K₀ K₁) = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin K₀ ⊕ Fin K₀)).ext
  intro j; simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
  rcases j with p | p
  · rw [grassmannEmbedLeftLin, grassmannLinearMapOfFun_single_inl, grassmannProjLeftLin,
      grassmannLinearMapOfFun_single_inl, Equiv.symm_apply_apply]
  · rw [grassmannEmbedLeftLin, grassmannLinearMapOfFun_single_inr, grassmannProjLeftLin,
      grassmannLinearMapOfFun_single_inr, Equiv.symm_apply_apply]

theorem grassmannProjLeft_comp_embedRight (K₀ K₁ : ℕ) :
    (grassmannProjLeftLin K₀ K₁).comp (grassmannEmbedRightLin K₀ K₁) = 0 := by
  apply (Pi.basisFun ℂ (Fin K₁ ⊕ Fin K₁)).ext
  intro j; simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.basisFun_apply]
  rcases j with q | q
  · rw [grassmannEmbedRightLin, grassmannLinearMapOfFun_single_inl, grassmannProjLeftLin,
      grassmannLinearMapOfFun_single_inl, Equiv.symm_apply_apply]
  · rw [grassmannEmbedRightLin, grassmannLinearMapOfFun_single_inr, grassmannProjLeftLin,
      grassmannLinearMapOfFun_single_inr, Equiv.symm_apply_apply]

/-- Top exterior product $\prod_{q < K_1} \theta_{K_0 + q}^* \theta_{K_0 + q}$ on the right
Grassmann block. -/
def grassmannTopRight (K₀ K₁ : ℕ) : ComplexGrassmannAlgebra (K₀ + K₁) :=
  (List.ofFn fun q : Fin K₁ ↦
    grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) *
      grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q))).prod

theorem grassmannTopRight_def (K₀ K₁ : ℕ) :
    grassmannTopRight K₀ K₁ =
      (List.ofFn fun q : Fin K₁ ↦
        grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) *
          grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q))).prod := by rfl

theorem grassmannTopRight_mem_zero (K₀ K₁ : ℕ) :
    grassmannTopRight K₀ K₁ ∈ grassmannGrading (K₀ + K₁) 0 := by
  have hlist : ∀ (L : List (ComplexGrassmannAlgebra (K₀ + K₁))),
      (∀ x ∈ L, x ∈ grassmannGrading (K₀ + K₁) 0) → L.prod ∈ grassmannGrading (K₀ + K₁) 0 := by
    intro L; induction L with
    | nil => intro _; simpa using SetLike.one_mem_graded (grassmannGrading (K₀ + K₁))
    | cons a L ih =>
      intro hL; rw [List.prod_cons]
      simpa using SetLike.mul_mem_graded (hL a List.mem_cons_self)
        (ih fun y hy ↦ hL y (List.mem_cons_of_mem a hy))
  refine hlist _ fun x hx ↦ ?_
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
  simpa using odd_mul_odd_mem_zero
    (grassmannConjGen_mem_one (K₀ + K₁) (finSumFinEquiv (Sum.inr q)))
    (grassmannGen_mem_one (K₀ + K₁) (finSumFinEquiv (Sum.inr q)))

private lemma grassmannTopRight_mem_exteriorPower (K₀ K₁ : ℕ) :
    grassmannTopRight K₀ K₁ ∈ ⋀[ℂ]^(2 * K₁) (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) := by
  have hlist : ∀ (n : ℕ) (u : Fin n → ComplexGrassmannAlgebra (K₀ + K₁)),
      (∀ i, u i ∈ ⋀[ℂ]^2 (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ)) →
      (List.ofFn u).prod ∈ ⋀[ℂ]^(2 * n) (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro u hu
      rw [List.ofFn_succ', List.prod_concat, show 2 * (n + 1) = 2 * n + 2 by omega]
      exact SetLike.mul_mem_graded (ih _ fun i ↦ hu i.castSucc) (hu (Fin.last n))
  refine hlist K₁ _ fun q ↦ ?_
  rw [grassmannConjGen_def, grassmannGen_def]
  simpa using SetLike.mul_mem_graded (ι_mem_exteriorPower_one _) (ι_mem_exteriorPower_one _)

private lemma list_ofFn_prod_mul_of_mem_eq_zero {R : Type*} [Ring R] {n : ℕ}
    (u : Fin n → R) (x : R) (i₀ : Fin n)
    (hcomm : ∀ i, Commute x (u i)) (hzero : x * u i₀ = 0) :
    x * (List.ofFn u).prod = 0 := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat]
    revert hzero
    refine Fin.lastCases ?_ ?_ i₀
    · intro hz
      rw [← mul_assoc, (Commute.list_prod_right _ _ fun y hy ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact hcomm j.castSucc).eq,
        mul_assoc, hz, mul_zero]
    · intro j hz
      rw [← mul_assoc, ih (fun k ↦ u k.castSucc) j (fun k ↦ hcomm k.castSucc) hz, zero_mul]

private lemma gen_right_mul_topRight (K₀ K₁ : ℕ) (q : Fin K₁) :
    grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) * grassmannTopRight K₀ K₁ = 0 := by
  refine list_ofFn_prod_mul_of_mem_eq_zero _ _ q (fun q' ↦ (commute_of_mem_zero (by
    simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one (K₀ + K₁) _)
      (grassmannGen_mem_one (K₀ + K₁) _)) _).symm) ?_
  rw [← mul_assoc, grassmannGen_mul_grassmannConjGen, neg_mul, mul_assoc, ← sq, grassmannGen_sq,
    mul_zero, neg_zero]

private lemma conjGen_right_mul_topRight (K₀ K₁ : ℕ) (q : Fin K₁) :
    grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) * grassmannTopRight K₀ K₁ = 0 := by
  refine list_ofFn_prod_mul_of_mem_eq_zero _ _ q (fun q' ↦ (commute_of_mem_zero (by
    simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one (K₀ + K₁) _)
      (grassmannGen_mem_one (K₀ + K₁) _)) _).symm) ?_
  rw [← mul_assoc, ← sq, grassmannConjGen_sq, zero_mul]

theorem mul_topRight_eq_embedLeft_projLeft (K₀ K₁ : ℕ)
    (w : ComplexGrassmannAlgebra (K₀ + K₁)) :
    w * grassmannTopRight K₀ K₁ =
      ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
        (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) w) * grassmannTopRight K₀ K₁ := by
  have hcomm : ∀ x : ComplexGrassmannAlgebra (K₀ + K₁),
      Commute x (grassmannTopRight K₀ K₁) := fun x ↦
    (commute_of_mem_zero (grassmannTopRight_mem_zero K₀ K₁) x).symm
  induction w using ExteriorAlgebra.induction with
  | algebraMap c => simp [AlgHom.commutes]
  | ι v =>
    have hv : v = ∑ j : Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁), v j • Pi.single j (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j • ·) ?_
    rcases j with r | r <;> rcases hr : finSumFinEquiv.symm r with p | q
    · have hr' : r = finSumFinEquiv (Sum.inl p) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, grassmannProjLeftLin,
        grassmannLinearMapOfFun_single_inl, Equiv.symm_apply_apply, grassmannEmbedLeftLin,
        grassmannLinearMapOfFun_single_inl]
    · have hr' : r = finSumFinEquiv (Sum.inr q) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, grassmannProjLeftLin,
        grassmannLinearMapOfFun_single_inl, Equiv.symm_apply_apply, map_zero, map_zero, zero_mul]
      exact gen_right_mul_topRight K₀ K₁ q
    · have hr' : r = finSumFinEquiv (Sum.inl p) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, grassmannProjLeftLin,
        grassmannLinearMapOfFun_single_inr, Equiv.symm_apply_apply, grassmannEmbedLeftLin,
        grassmannLinearMapOfFun_single_inr]
    · have hr' : r = finSumFinEquiv (Sum.inr q) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, grassmannProjLeftLin,
        grassmannLinearMapOfFun_single_inr, Equiv.symm_apply_apply, map_zero, map_zero, zero_mul]
      exact conjGen_right_mul_topRight K₀ K₁ q
  | add a b iha ihb => simp [add_mul, map_add, iha, ihb]
  | mul a b iha ihb =>
    calc a * b * grassmannTopRight K₀ K₁
        = a * (b * grassmannTopRight K₀ K₁) := mul_assoc _ _ _
      _ = a * (ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) b) * grassmannTopRight K₀ K₁) := by
          rw [ihb]
      _ = a * (grassmannTopRight K₀ K₁ * ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) b)) := by
          rw [(hcomm _).eq]
      _ = (a * grassmannTopRight K₀ K₁) * ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) b) := (mul_assoc _ _ _).symm
      _ = ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) a) * grassmannTopRight K₀ K₁ *
          ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) b) := by rw [iha]
      _ = ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) a) *
          (ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) b) * grassmannTopRight K₀ K₁) := by
          rw [mul_assoc, ← (hcomm _).eq]
      _ = ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) (a * b)) *
          grassmannTopRight K₀ K₁ := by rw [← mul_assoc, map_mul, map_mul]

private lemma list_ofFn_two_mul_prod {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f : Fin (2 * n) → M), (List.ofFn f).prod =
      (List.ofFn fun p : Fin n ↦ f ⟨2 * p.val, by omega⟩ * f ⟨2 * p.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | n + 1, f => by
    have ha : (List.ofFn f).prod =
        (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod * f (Fin.last _) := by
      rw [List.ofFn_succ', List.prod_concat]; rfl
    rw [ha, show (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod =
        (List.ofFn fun i : Fin (2 * n) ↦ f i.castSucc.castSucc).prod *
          f (Fin.last (2 * n)).castSucc by rw [List.ofFn_succ', List.prod_concat],
      mul_assoc, list_ofFn_two_mul_prod n _, List.ofFn_succ', List.prod_concat]; rfl

theorem berezinIntegral_embedLeft_mul_topRight (K₀ K₁ : ℕ)
    (w₀ : ComplexGrassmannAlgebra K₀) :
    berezinIntegral (K₀ + K₁)
        (ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) w₀ * grassmannTopRight K₀ K₁) =
      berezinIntegral K₀ w₀ := by
  have hexp : w₀ = ∑ S : Finset (Fin (2 * K₀)),
      ((grassmannBasis K₀).ExteriorAlgebra.repr w₀ S) •
        (grassmannBasis K₀).ExteriorAlgebra S :=
    ((grassmannBasis K₀).ExteriorAlgebra.sum_repr w₀).symm
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S = Finset.univ
  · subst hS
    have hR : berezinIntegral K₀ ((grassmannBasis K₀).ExteriorAlgebra Finset.univ) = 1 := by
      rw [berezinIntegral_apply, Module.Basis.topIntegral_basis_univ]
    have htop0 : (grassmannBasis K₀).ExteriorAlgebra Finset.univ =
        (List.ofFn fun p : Fin K₀ ↦ grassmannConjGen K₀ p * grassmannGen K₀ p).prod := by
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ, List.map_map,
        ← List.ofFn_eq_map, list_ofFn_two_mul_prod K₀]
      congr 1; refine List.ofFn_inj.mpr (funext fun p ↦ ?_)
      dsimp [Function.comp]
      rw [ι_grassmannBasis_even, ι_grassmannBasis_odd]
    rw [hR, htop0, map_list_prod, List.map_ofFn, grassmannTopRight]
    have hcat : (List.ofFn fun p : Fin K₀ ↦
          ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
            (grassmannConjGen K₀ p * grassmannGen K₀ p)).prod *
        (List.ofFn fun q : Fin K₁ ↦
          grassmannConjGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q)) *
            grassmannGen (K₀ + K₁) (finSumFinEquiv (Sum.inr q))).prod =
        (List.ofFn fun r : Fin (K₀ + K₁) ↦
          grassmannConjGen (K₀ + K₁) r * grassmannGen (K₀ + K₁) r).prod := by
      rw [← List.prod_append, ← List.ofFn_fin_append]
      congr 1; refine List.ofFn_inj.mpr (funext fun r ↦ ?_)
      refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
      · simp [Fin.append_left, map_mul, grassmannEmbedLeft_conjGen, grassmannEmbedLeft_gen,
          finSumFinEquiv_apply_left]
      · simp [Fin.append_right, finSumFinEquiv_apply_right]
    dsimp only [Function.comp_def]
    rw [hcat, berezinIntegral_prod_conjGen_mul_gen]
  · have hlt : S.card < 2 * K₀ := by
      have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS
      simpa using Finset.card_lt_card hss
    have hmem0 : ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
        ((grassmannBasis K₀).ExteriorAlgebra S) ∈
        ⋀[ℂ]^S.card (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) :=
      exteriorAlgebra_map_mem_exteriorPower _ (grassmannBasis_mem_exteriorPower K₀ S)
    have hmul : ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁)
        ((grassmannBasis K₀).ExteriorAlgebra S) * grassmannTopRight K₀ K₁ ∈
        ⋀[ℂ]^(S.card + 2 * K₁) (Fin (K₀ + K₁) ⊕ Fin (K₀ + K₁) → ℂ) :=
      SetLike.mul_mem_graded hmem0 (grassmannTopRight_mem_exteriorPower K₀ K₁)
    rw [berezinIntegral_eq_zero_of_mem_exteriorPower_lt hmul (by omega),
      berezinIntegral_apply, (grassmannBasis K₀).topIntegral_basis_of_ne hS]

/-! ### Section 2: Temperate Gaussians, Slicing, and Pullbacks on Schwartz Superfunctions -/

section SchwartzHelpers

/-- Every real Gaussian `x ↦ exp (-c * x ^ 2)` with `0 ≤ c` has temperate growth. -/
theorem hasTemperateGrowth_exp_neg_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    (fun x : ℝ ↦ Real.exp (-c * x ^ 2)).HasTemperateGrowth := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hpoly : ∀ n : ℕ, ∃ P : Polynomial ℝ,
      ∀ x : ℝ, iteratedDeriv n (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) x =
        Polynomial.eval x P * Real.exp (-c * x ^ 2) := by
    intro n; induction n with
    | zero => exact ⟨1, fun x ↦ by simp⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨Polynomial.derivative P + Polynomial.C (-2 * c) * Polynomial.X * P, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) =
        fun y ↦ Polynomial.eval y P * Real.exp (-c * y ^ 2) from funext hP]
      have hd1 : HasDerivAt (fun y : ℝ ↦ Polynomial.eval y P)
          (Polynomial.eval x (Polynomial.derivative P)) x := Polynomial.hasDerivAt P x
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y ^ 2))
          (Real.exp (-c * x ^ 2) * (-2 * c * x)) x := by
        have hq : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-2 * c * x) x := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_pow 2 x).const_mul (-c))
        simpa [mul_comm] using hq.exp
      rw [(hd1.fun_mul hd2).deriv]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  refine ⟨hcd, fun n ↦ ?_⟩
  obtain ⟨P, hP⟩ := hpoly n
  refine ⟨P.natDegree, ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP x, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-c * x ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have hPbound : |Polynomial.eval x P| ≤
      (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|) * (1 + ‖x‖) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k|
        ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * x ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (1 + ‖x‖) ^ P.natDegree := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_pow, ← Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
            _ ≤ (1 + ‖x‖) ^ P.natDegree :=
              pow_le_pow_right₀ (by linarith [norm_nonneg x]) (Nat.lt_succ_iff.mp
                (Finset.mem_range.mp hk))
      _ = (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|) * (1 + ‖x‖) ^ P.natDegree := by
          rw [Finset.sum_mul]
  calc |Polynomial.eval x P| * Real.exp (-c * x ^ 2)
      ≤ |Polynomial.eval x P| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
    _ = |Polynomial.eval x P| := mul_one _
    _ ≤ (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|) * (1 + ‖x‖) ^ P.natDegree := hPbound

/-- Slice a Schwartz superfunction on `E₀ × E₁` at a fixed first coordinate `x₀ : E₀`. -/
def schwartzSuperSlice {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {K : ℕ} (F : SchwartzSuperfunction (E₀ × E₁) K) (x₀ : E₀) :
    SchwartzSuperfunction E₁ K where
  coeff S :=
    SchwartzMap.compCLMOfAntilipschitz ℂ
      (g := fun x₁ : E₁ ↦ (x₀, x₁))
      (by
        have h1 : (fun _ : E₁ ↦ (x₀, (0 : E₁))).HasTemperateGrowth :=
          Function.HasTemperateGrowth.const _
        have h2 : (ContinuousLinearMap.inr ℝ E₀ E₁ : E₁ → E₀ × E₁).HasTemperateGrowth :=
          (ContinuousLinearMap.inr ℝ E₀ E₁).hasTemperateGrowth
        have heq : (fun x₁ : E₁ ↦ (x₀, x₁)) =
            (fun _ : E₁ ↦ (x₀, (0 : E₁))) + (ContinuousLinearMap.inr ℝ E₀ E₁ : E₁ → E₀ × E₁) := by
          ext x₁ <;> simp
        rw [heq]; exact h1.add h2)
      (K := 1)
      (by
        intro x₁ y₁
        simp [Prod.edist_eq])
      (F.coeff S)

@[simp]
theorem schwartzSuperSlice_eval {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {K : ℕ} (F : SchwartzSuperfunction (E₀ × E₁) K) (x₀ : E₀) (x₁ : E₁) :
    (schwartzSuperSlice F x₀).eval x₁ = F.eval (x₀, x₁) := by
  rw [SchwartzSuperfunction.eval_def, SchwartzSuperfunction.eval_def]
  rfl

/-- Pull back a Schwartz superfunction along a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
def schwartzSuperCompCLE {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℕ} (e : E ≃L[ℝ] F) (G : SchwartzSuperfunction F K) :
    SchwartzSuperfunction E K where
  coeff S := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (G.coeff S)

@[simp]
theorem schwartzSuperCompCLE_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℕ} (e : E ≃L[ℝ] F) (G : SchwartzSuperfunction F K) (x : E) :
    (schwartzSuperCompCLE e G).eval x = G.eval (e x) := by
  simp [SchwartzSuperfunction.eval_def, schwartzSuperCompCLE]

theorem berezinLebesgueIntegral_compCLE {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} {K : ℕ}
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μ ν) (G : SchwartzSuperfunction F K) :
    berezinLebesgueIntegral μ (schwartzSuperCompCLE e G) =
      berezinLebesgueIntegral ν G := by
  simp only [berezinLebesgueIntegral_def, schwartzSuperCompCLE_eval]
  exact he.integral_comp e.toHomeomorph.measurableEmbedding (fun y ↦ berezinIntegral K (G.eval y))

end SchwartzHelpers

end PaperLib.ProbabilityTheory
