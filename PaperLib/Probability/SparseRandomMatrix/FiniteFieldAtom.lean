/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.AntiConcentration.LazyRademacherWalk
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.SparseRandomMatrix.FiniteFieldSubvector
public import PaperLib.Probability.SparseRandomMatrix.LazyWalk
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.SparseRandomMatrix.FiniteFieldHalasz

/-!
# Finite-Field Rademacher Anti-Concentration and Kernel Union Bounds

Anti-concentration and union-bound estimates linking finite-field Rademacher maximum atom
probabilities, $\mu$-lazy product measures, structured bad subvector sets, and uniform Boolean-cube
matrix kernel probabilities over odd prime fields $\mathbb{F}_p$.

## Main results

* `PaperLib.ProbabilityTheory.rademacherMaxProb_le_restrict`: monotonicity of `rademacherMaxProb`
  under restriction to any coordinate subset `I : Finset (Fin s)`.
* `PaperLib.ProbabilityTheory.lazyRademacherProb_eq_measureReal_pi`: equivalence between the
  combinatorial `lazyRademacherProb` and the real probability under the product measure `Measure.pi`
  of `lazyMeasure μ`.
* `PaperLib.ProbabilityTheory.rademacherMaxProb_le_of_not_mem_badSubvectorSet`: finite-field Halász
  anti-concentration bound for vectors with large support lying outside `badSubvectorSet`.
* `PaperLib.ProbabilityTheory.badSubvectorSet_antitone_t`,
  `PaperLib.ProbabilityTheory.badSubvectorSet_eq_empty_at_prime`: antitonicity of
  `badSubvectorSet` in the spread threshold `t` and emptiness at `t = p` when `2 * k < p`.
* Independent-row matrix kernel bound and column-submatrix marginal invariance under
  `uniformBoolCubeMeasure`:
`PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_rademacherBoolMatrix_mulVec_zmod_eq_zero_le`
  and `PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_colSubmatrix`.
* `PaperLib.ProbabilityTheory.rademacherKernel_exists_support_ge_zmod_ker_le`: dyadic shell union
  bound for the probability that a uniform `h × s` Rademacher matrix annihilates some vector of
  support at least `s₁` in `ZMod p`.

## References

* G. Halász, *Estimates for the concentration function of combinatorial number theory and
  probability*, Period. Math. Hungar. (1977).
* J. Kahn, J. Komlós, and E. Szemerédi, *On the probability that a random $\pm 1$-matrix is
  singular*, J. Amer. Math. Soc. (1995).
* T. Tao and V. Vu, *On the singularity probability of random Bernoulli matrices*,
  J. Amer. Math. Soc. (2007).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Coordinate restriction and product-measure bridge -/

section RestrictionAndBridge

private def restrictOutEquiv {s : ℕ} (I : Finset (Fin s)) :
    (Fin s → Bool) ≃ (Fin I.card → Bool) × ({j : Fin s // j ∉ I} → Bool) where
  toFun ε := (fun idx ↦ ε (I.orderEmbOfFin rfl idx), fun j ↦ ε j.1)
  invFun p j := if hj : j ∈ I then p.1 ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩
  left_inv ε := by
    ext j; by_cases hj : j ∈ I
    · simp only [hj, ↓reduceDIte]
      have hidx : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j :=
        congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
      rw [hidx]
    · simp [hj]
  right_inv p := by
    ext idx
    · have hmem := Finset.orderEmbOfFin_mem I rfl idx
      simp only [hmem, ↓reduceDIte]
      have hsym : (I.orderIsoOfFin rfl).symm ⟨I.orderEmbOfFin rfl idx, hmem⟩ = idx :=
        (I.orderIsoOfFin rfl).injective (by ext; simp)
      rw [hsym]
    · simp [idx.2]

private lemma sum_split_restrict {s p : ℕ} (v : Fin s → ZMod p) (I : Finset (Fin s))
    (ε : Fin s → Bool) :
    ∑ j : Fin s, (if ε j then (1 : ZMod p) else -1) * v j =
      (∑ idx : Fin I.card,
        (if ε (I.orderEmbOfFin rfl idx) then (1 : ZMod p) else -1) * v (I.orderEmbOfFin rfl idx)) +
      ∑ j : {j : Fin s // j ∉ I}, (if ε j.1 then (1 : ZMod p) else -1) * v j.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  congr 1
  · have hfilt : Finset.univ.filter (· ∈ I) = I := by ext j; simp
    rw [hfilt, ← Finset.sum_coe_sort I]
    exact (Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ fun idx ↦ rfl).symm
  · refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Conditioning on the coordinates outside `I : Finset (Fin s)` shows that the Rademacher
maximum atom probability of `v : Fin s → ZMod p` is at most that of its restriction to `I`. -/
theorem rademacherMaxProb_le_restrict {s p : ℕ} [NeZero p] (v : Fin s → ZMod p)
    (I : Finset (Fin s)) :
    rademacherMaxProb v ≤
      rademacherMaxProb (fun idx : Fin I.card ↦ v (I.orderEmbOfFin rfl idx)) := by
  let vI : Fin I.card → ZMod p := fun idx ↦ v (I.orderEmbOfFin rfl idx)
  rw [rademacherMaxProb_eq_card_div v, Fintype.card_fin]
  refine ciSup_le fun x ↦ ?_
  let e := restrictOutEquiv I
  let Sout : ({j : Fin s // j ∉ I} → Bool) → ZMod p := fun η ↦
    ∑ j : {j : Fin s // j ∉ I}, (if η j then (1 : ZMod p) else -1) * v j.1
  let F := Finset.univ.filter fun ε : Fin s → Bool ↦
    (∑ j : Fin s, (if ε j then (1 : ZMod p) else -1) * v j) = x
  let Fpair := Finset.univ.filter fun pr : (Fin I.card → Bool) × ({j : Fin s // j ∉ I} → Bool) ↦
    (∑ idx : Fin I.card, (if pr.1 idx then (1 : ZMod p) else -1) * vI idx) = x - Sout pr.2
  have hcard_eq : F.card = Fpair.card := by
    refine Finset.card_bij (fun ε _ ↦ e ε) (fun ε hε ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun pr hpr ↦ ⟨e.symm pr, ?_, e.apply_symm_apply pr⟩)
    · have hε' := (Finset.mem_filter.mp hε).2; rw [sum_split_restrict v I ε] at hε'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_sub_iff_add_eq.mpr hε'⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sum_split_restrict v I (e.symm pr)]
      have he1 (idx : Fin I.card) : e.symm pr (I.orderEmbOfFin rfl idx) = pr.1 idx :=
        congrFun (congrArg Prod.fst (e.apply_symm_apply pr)) idx
      have he2 (j : {j : Fin s // j ∉ I}) : e.symm pr j.1 = pr.2 j :=
        congrFun (congrArg Prod.snd (e.apply_symm_apply pr)) j
      change (∑ idx : Fin I.card, (if e.symm pr (I.orderEmbOfFin rfl idx) then (1 : ZMod p) else -1)
        * vI idx) + Sout (fun j ↦ e.symm pr j.1) = x
      simp_rw [he1, he2]; exact eq_sub_iff_add_eq.mp (Finset.mem_filter.mp hpr).2
  have hfiber_sum : Fpair.card = ∑ η : {j : Fin s // j ∉ I} → Bool, (Finset.univ.filter
      fun ξ : Fin I.card → Bool ↦
        (∑ idx : Fin I.card, (if ξ idx then (1 : ZMod p) else -1) * vI idx) = x - Sout η).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Fpair) (t := Finset.univ) (f := Prod.snd)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun η _ ↦ Finset.card_bij (fun pr _ ↦ pr.1)
      (fun pr hpr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := Finset.mem_filter.mp hpr; have h2 := (Finset.mem_filter.mp h1.1).2
        rw [h1.2] at h2; exact h2⟩)
      (fun pr₁ hpr₁ pr₂ hpr₂ h ↦
        Prod.ext h ((Finset.mem_filter.mp hpr₁).2.trans (Finset.mem_filter.mp hpr₂).2.symm))
      (fun ξ hξ ↦ ⟨(ξ, η), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hξ).2⟩, rfl⟩, rfl⟩)
  have hfiber_le (y : ZMod p) : ((Finset.univ.filter fun ξ : Fin I.card → Bool ↦
      (∑ idx : Fin I.card, (if ξ idx then (1 : ZMod p) else -1) * vI idx) = y).card : ℝ) ≤
      (2 : ℝ) ^ I.card * rademacherMaxProb vI := by
    have hsup : ((Finset.univ.filter fun ξ : Fin I.card → Bool ↦
        (∑ idx : Fin I.card, (if ξ idx then (1 : ZMod p) else -1) * vI idx) = y).card : ℝ) /
        (2 : ℝ) ^ I.card ≤ rademacherMaxProb vI := by
      rw [rademacherMaxProb_eq_card_div vI, Fintype.card_fin]
      exact le_ciSup (Finite.bddAbove_range (fun x : ZMod p ↦ ((Finset.univ.filter fun ε :
        Fin I.card → Bool ↦ (∑ i : Fin I.card, (if ε i then (1 : ZMod p) else -1) * vI i) =
          x).card : ℝ) / (2 : ℝ) ^ I.card)) y
    exact ((div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ I.card by positivity)).mp hsup).trans_eq
      (mul_comm _ _)
  have hcard_real : (F.card : ℝ) ≤ (2 : ℝ) ^ s * rademacherMaxProb vI := by
    rw [hcard_eq, hfiber_sum, Nat.cast_sum]
    calc ∑ η : {j : Fin s // j ∉ I} → Bool, ((Finset.univ.filter fun ξ : Fin I.card → Bool ↦
          (∑ idx : Fin I.card, (if ξ idx then (1 : ZMod p) else -1) * vI idx) =
            x - Sout η).card : ℝ)
        ≤ ∑ _η : {j : Fin s // j ∉ I} → Bool, (2 : ℝ) ^ I.card * rademacherMaxProb vI :=
          Finset.sum_le_sum fun η _ ↦ hfiber_le (x - Sout η)
      _ = (2 : ℝ) ^ (s - I.card) * ((2 : ℝ) ^ I.card * rademacherMaxProb vI) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ s * rademacherMaxProb vI := by
          rw [← mul_assoc, ← pow_add,
            Nat.sub_add_cancel ((Finset.card_le_univ I).trans_eq (Fintype.card_fin s))]
  rw [div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ s by positivity)]
  exact hcard_real.trans_eq (mul_comm _ _)

private lemma lazyTernaryCoeff_inj : Function.Injective (fun k : Fin 3 ↦ (lazyTernaryCoeff k : ℝ))
    :=
  fun k₁ k₂ h ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp at h ⊢ <;> norm_num at h

private lemma lazyMeasure_singleton_lazyTernaryCoeff {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (k : Fin 3) :
    (lazyMeasure μ {(lazyTernaryCoeff k : ℝ)}).toReal = lazyTernaryWeight μ k := by
  have hclamp : max 0 (min 1 μ) = μ := by rw [min_eq_right hμ1, max_eq_right hμ0]
  fin_cases k <;> simp [lazyMeasure_singleton, hclamp, ENNReal.toReal_ofReal (sub_nonneg.mpr hμ1),
    ENNReal.toReal_ofReal (div_nonneg hμ0 zero_le_two)]

/-- Exact identification of the combinatorial `lazyRademacherProb μ a q` with the real
probability of `∑ j, round(ω j) * a j = q` in `ZMod p` under the product measure
`Measure.pi (fun _ ↦ lazyMeasure μ)` for `0 ≤ μ ≤ 1`. -/
theorem lazyRademacherProb_eq_measureReal_pi {n p : ℕ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (a : Fin n → ZMod p) (q : ZMod p) :
    lazyRademacherProb μ a q =
      (Measure.pi fun _ : Fin n ↦ lazyMeasure μ).real
        {ω | ∑ j : Fin n, (Int.cast (round (ω j)) : ZMod p) * a j = q} := by
  classical
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ lazyMeasure μ
  let E : Set (Fin n → ℝ) := {ω | ∑ j : Fin n, (Int.cast (round (ω j)) : ZMod p) * a j = q}
  let emb : (Fin n → Fin 3) → (Fin n → ℝ) := fun ε j ↦ (lazyTernaryCoeff (ε j) : ℝ)
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ funext fun j ↦ lazyTernaryCoeff_inj (congrFun h j)
  let S : Finset (Fin n → ℝ) := Finset.univ.image emb
  have hae_mem : ∀ᵐ ω ∂P, ω ∈ (S : Set (Fin n → ℝ)) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (isLazyRV_eval_pi n hμ0 hμ1 j).ae_mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    let ε : Fin n → Fin 3 := fun j ↦ if ω j = 0 then 0 else if ω j = 1 then 1 else 2
    have hε : emb ε = ω := by
      ext j; rcases hω j with hj | hj | hj <;> (dsimp [emb, ε]; rw [hj]; norm_num)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ε, Finset.mem_univ ε, hε⟩)
  have hP_diff : P (E \ (S : Set (Fin n → ℝ))) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae_mem)
  have hP_eq : P E = P (E ∩ (S : Set (Fin n → ℝ))) := le_antisymm
    (calc P E ≤ P ((E ∩ (S : Set (Fin n → ℝ))) ∪ (E \ (S : Set (Fin n → ℝ)))) :=
          measure_mono fun ω hω ↦ by by_cases hS : ω ∈ (S : Set (Fin n → ℝ)) <;> simp_all
      _ ≤ P (E ∩ (S : Set (Fin n → ℝ))) + P (E \ (S : Set (Fin n → ℝ))) := measure_union_le _ _
      _ = P (E ∩ (S : Set (Fin n → ℝ))) := by rw [hP_diff, add_zero])
    (measure_mono Set.inter_subset_left)
  let F : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun ε ↦ (∑ j : Fin n, (lazyTernaryCoeff (ε j) : ZMod p) * a j) = q
  have hemb_mem (ε : Fin n → Fin 3) : emb ε ∈ E ↔ ε ∈ F := by
    have hsum : ∑ j : Fin n, (Int.cast (round (emb ε j)) : ZMod p) * a j =
        ∑ j : Fin n, (lazyTernaryCoeff (ε j) : ZMod p) * a j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [emb]; rw [round_intCast]
    simp [E, F, hsum]
  have hES_eq : E ∩ (S : Set (Fin n → ℝ)) = ⋃ ε ∈ F, ({emb ε} : Set (Fin n → ℝ)) := by
    ext ω; simp only [Set.mem_inter_iff, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨hωE, ε, rfl⟩; exact ⟨ε, (hemb_mem ε).mp hωE, rfl⟩,
      by rintro ⟨ε, hεF, rfl⟩; exact ⟨(hemb_mem ε).mpr hεF, ε, rfl⟩⟩
  have hP_inter : P (E ∩ (S : Set (Fin n → ℝ))) = ∑ ε ∈ F, P {emb ε} := by
    rw [hES_eq, measure_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (hemb_inj.ne hne))
      fun ε _ ↦ measurableSet_singleton (emb ε)]
  have hreal_sing (ε : Fin n → Fin 3) :
      P.real {emb ε} = ∏ j : Fin n, lazyTernaryWeight μ (ε j) := by
    have hpi : P {emb ε} = ∏ j : Fin n, lazyMeasure μ {emb ε j} := by
      have hset : ({emb ε} : Set (Fin n → ℝ)) = Set.univ.pi fun j ↦ {emb ε j} := by
        ext ω; simp [funext_iff]
      rw [hset]; exact Measure.pi_pi (fun _ ↦ lazyMeasure μ) (fun j ↦ {emb ε j})
    rw [measureReal_def, hpi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ lazyMeasure_singleton_lazyTernaryCoeff hμ0 hμ1 (ε j)
  have hP_real : P.real E = ∑ ε ∈ F, ∏ j : Fin n, lazyTernaryWeight μ (ε j) := by
    rw [measureReal_def, hP_eq, hP_inter, ENNReal.toReal_sum fun ε _ ↦ measure_ne_top P _]
    exact Finset.sum_congr rfl fun ε _ ↦ hreal_sing ε
  rw [lazyRademacherProb_def, hP_real]; simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1; ext ε; simp [F]

end RestrictionAndBridge

/-! ### 2. Halász anti-concentration outside `badSubvectorSet` -/

section AntiConcentration

/-- Quantitative finite-field anti-concentration bound for any vector `v : Fin s → ZMod p` with
support at least `s₁` lying outside `badSubvectorSet p s k s₁ s₂ (1 / 100) t`. -/
theorem rademacherMaxProb_le_of_not_mem_badSubvectorSet {s p k s₁ s₂ : ℕ}
    [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hk : 1 ≤ k) (hk2 : 2 * k ≤ s₂)
    {t : ℝ} {v : Fin s → ZMod p}
    (hsupp : s₁ ≤ (Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).card)
    (hnot : v ∉ badSubvectorSet p s k s₁ s₂ (1 / 100) t) :
    rademacherMaxProb v ≤
      1 / (p : ℝ) +
        (64 * (t / (p : ℝ)) +
          64 * (10 * (k : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k) /
          Real.sqrt ((s₂ : ℝ) / (640 * (k : ℝ))) +
        Real.exp (-(s₂ : ℝ) / (40 * (k : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [mem_badSubvectorSet_iff, not_and] at hnot
  have hnot_all := hnot hsupp; push Not at hnot_all
  obtain ⟨I, hIsupp, hIlt⟩ := hnot_all
  let L : ℕ := I.card
  let vI : Fin L → ZMod p := fun idx ↦ v (I.orderEmbOfFin rfl idx)
  have hs₂L : s₂ ≤ L := hIsupp.trans (Finset.card_filter_le _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvI_supp : (Finset.univ.filter fun idx : Fin L ↦ vI idx ≠ 0).card =
      (I.filter fun j : Fin s ↦ v j ≠ 0).card := by
    refine Finset.card_bij (fun idx _ ↦ I.orderEmbOfFin rfl idx)
      (fun idx hidx ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem I rfl idx, (Finset.mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h)
      (fun j hj ↦ ?_)
    obtain ⟨hjI, hj0⟩ := Finset.mem_filter.mp hj
    obtain ⟨idx, hidx⟩ := (I.orderIsoOfFin rfl).surjective ⟨j, hjI⟩
    have hidx_eq : I.orderEmbOfFin rfl idx = j := congrArg Subtype.val hidx
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [vI, hidx_eq] using hj0⟩,
      hidx_eq⟩
  let M : ℝ := (s₂ : ℝ) / (80 * (k : ℝ))
  have hM_pos : 0 < M := by positivity
  have hM_supp : 30 * M ≤ ((Finset.univ.filter fun idx : Fin L ↦ vI idx ≠ 0).card : ℝ) := by
    have h38 : 30 * M ≤ (s₂ : ℝ) := by
      dsimp [M]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hs₂_le : (s₂ : ℝ) ≤ ((Finset.univ.filter fun idx : Fin L ↦ vI idx ≠ 0).card : ℝ) := by
      exact_mod_cast (hvI_supp ▸ hIsupp)
    linarith
  have hM_supp' : 27 * M < ((Finset.univ.filter fun idx : Fin L ↦ vI idx ≠ 0).card : ℝ) := by
    linarith
  have hkM : 80 * (k : ℝ) * M ≤ (L : ℝ) := by
    rw [show 80 * (k : ℝ) * M = (s₂ : ℝ) by dsimp [M]; field_simp [hk_pos.ne']]
    exact_mod_cast hs₂L
  have hkM' : 8 * Real.pi ^ 2 * (k : ℝ) * M ≤ (L : ℝ) := by
    have hk_nn : 0 ≤ (k : ℝ) * M := by positivity
    have := Real.pi_lt_d2; have := Real.pi_nonneg
    nlinarith [mul_nonneg (show 0 ≤ 80 - 8 * Real.pi ^ 2 by nlinarith) hk_nn]
  let P : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ lazyMeasure (1 / 8)
  let ξ : Fin L → (Fin L → ℝ) → ℝ := fun j ω ↦ ω j
  have hhal := maxAtomProbZMod_lazyRV_le_spread (p := p) (n := L) (k := k) hp2 (μ := 1 / 8)
    (M := M) (β := 1 / 100) (by norm_num) (by norm_num) hM_pos (by norm_num) (by norm_num)
    (by omega) hM_supp' hkM' (ξ := ξ) (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun j ↦ isLazyRV_eval_pi L (by norm_num) (by norm_num) j) 0
  rw [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num,
    show (1 : ℝ) + 1 / 100 = 101 / 100 by norm_num] at hhal
  have h16_64 :
      (16 * (rademacherSpreadSumCount p L k (1 / 100) vI : ℝ) +
          16 * (40 * (k : ℝ) ^ (99 / 100 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ)) ^ k) /
          ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) * Real.sqrt ((1 / 8 : ℝ) * M)) ≤
        (64 * (rademacherSpreadSumCount p L k (1 / 100) vI : ℝ) +
          64 * (40 * (k : ℝ) ^ (99 / 100 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ)) ^ k) /
          ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) * Real.sqrt ((1 / 8 : ℝ) * M)) := by
    gcongr <;> norm_num
  have hchain : rademacherMaxProb v ≤
      P.real {ω | ∑ j : Fin L, (Int.cast (round (ξ j ω)) : ZMod p) * vI j = 0} :=
    (rademacherMaxProb_le_restrict v I).trans
      ((rademacherMaxProb_le_lazyRademacherMaxProb hp2 (by norm_num) (by norm_num) vI).trans_eq
        ((lazyRademacherMaxProb_eq_zero (by norm_num) vI).trans
          (lazyRademacherProb_eq_measureReal_pi (by norm_num) (by norm_num) vI 0)))
  have hμM : (1 / 8 : ℝ) * M = (s₂ : ℝ) / (640 * (k : ℝ)) := by dsimp [M]; ring
  have hexp_eq : -16 * (1 / 8 : ℝ) * M = -(s₂ : ℝ) / (40 * (k : ℝ)) := by dsimp [M]; ring
  have hdenom_pos : 0 < (2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) := by positivity
  have hspread_term : 64 * (rademacherSpreadSumCount p L k (1 / 100) vI : ℝ) /
      ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) ≤ 64 * (t / (p : ℝ)) := by
    rw [div_le_iff₀ hdenom_pos]
    calc 64 * (rademacherSpreadSumCount p L k (1 / 100) vI : ℝ)
        ≤ 64 * (t * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) / (p : ℝ)) := by gcongr
      _ = 64 * (t / (p : ℝ)) * ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) := by ring
  have hpow_term :
      64 * (40 * (k : ℝ) ^ (99 / 100 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ)) ^ k /
          ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)) ≤
        64 * (10 * (k : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k := by
    have hdenom_eq : (2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) = ((4 : ℝ) * (L : ℝ) ^ 2) ^ k := by
      calc (2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k)
          = ((2 : ℝ) ^ 2) ^ k * ((L : ℝ) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul]
        _ = ((4 : ℝ) * (L : ℝ) ^ 2) ^ k := by rw [← mul_pow]; norm_num
    have hL2 : (L : ℝ) ^ 2 = (L : ℝ) ^ (101 / 100 : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hfrac_eq :
        (40 * (k : ℝ) ^ (99 / 100 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ)) / (4 * (L : ℝ) ^ 2) =
          10 * (k : ℝ) ^ (99 / 100 : ℝ) / (L : ℝ) ^ (99 / 100 : ℝ) := by
      rw [hL2]
      have h101 : (L : ℝ) ^ (101 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      have h99 : (L : ℝ) ^ (99 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      field_simp [h101, h99]; norm_num
    have hrpow_le : (s₂ : ℝ) ^ (99 / 100 : ℝ) ≤ (L : ℝ) ^ (99 / 100 : ℝ) :=
      Real.rpow_le_rpow hs₂_pos.le (by exact_mod_cast hs₂L) (by norm_num)
    rw [hdenom_eq, mul_div_assoc, ← div_pow, hfrac_eq]; gcongr
  have hmid :
      (64 * (rademacherSpreadSumCount p L k (1 / 100) vI : ℝ) +
          64 * (40 * (k : ℝ) ^ (99 / 100 : ℝ) * (L : ℝ) ^ (101 / 100 : ℝ)) ^ k) /
          ((2 : ℝ) ^ (2 * k) * (L : ℝ) ^ (2 * k) * Real.sqrt ((1 / 8 : ℝ) * M)) ≤
        (64 * (t / (p : ℝ)) +
          64 * (10 * (k : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k) /
          Real.sqrt ((s₂ : ℝ) / (640 * (k : ℝ))) := by
    rw [hμM, ← div_div, add_div]
    exact div_le_div_of_nonneg_right (add_le_add hspread_term hpow_term) (Real.sqrt_nonneg _)
  rw [hexp_eq] at hhal; linarith [hchain, hhal, h16_64, hmid]

end AntiConcentration

/-! ### 3. Monotonicity and emptiness of `badSubvectorSet` -/

section BadSubvectorProperties

/-- Increasing the spread threshold `t` shrinks `badSubvectorSet p n k s₁ s₂ (1 / 100) t`. -/
theorem badSubvectorSet_antitone_t {p n k s₁ s₂ : ℕ} [NeZero p] {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    badSubvectorSet p n k s₁ s₂ (1 / 100) t₂ ⊆ badSubvectorSet p n k s₁ s₂ (1 / 100) t₁ := by
  intro a ha; rw [mem_badSubvectorSet_iff] at ha ⊢
  refine ⟨ha.1, fun I hI ↦ ?_⟩
  exact (show t₁ * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) ≤
      t₂ * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) by gcongr).trans (ha.2 I hI)

/-- At `t = p` with `1 ≤ k`, `2 * k < p`, and `1 ≤ s₂ ≤ s₁`, `badSubvectorSet` is empty. -/
theorem badSubvectorSet_eq_empty_at_prime {p n k s₁ s₂ : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hpk : 2 * k < p) (hs₂ : 1 ≤ s₂) (hs₂₁ : s₂ ≤ s₁) :
    badSubvectorSet p n k s₁ s₂ (1 / 100) (p : ℝ) = ∅ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha; rw [mem_badSubvectorSet_iff] at ha
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (hs₂₁.trans ha.1)
  have hIsupp : s₂ ≤ (I.filter fun j ↦ a j ≠ 0).card := by
    rw [Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp (hIsub hj)).2, hIcard]
  have hbound := ha.2 I hIsupp
  have hcancel : (p : ℝ) * ((2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k)) / (p : ℝ) =
      (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) := by field_simp [hp_pos.ne']
  rw [hcancel] at hbound
  let vI : Fin I.card → ZMod p := fun idx ↦ a (I.orderEmbOfFin rfl idx)
  have hnat_bound : 2 ^ (2 * k) * I.card ^ (2 * k) ≤ rademacherSignedSumCount p I.card k vI :=
    le_trans (by exact_mod_cast hbound) (rademacherSpreadSumCount_le_signed p I.card k (1 / 100) vI)
  have hcard_univ :
      (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin I.card))).card =
        2 ^ (2 * k) * I.card ^ (2 * k) := by simp [pow_mul]
  let idx0 : Fin I.card := ⟨0, by omega⟩
  let x0 : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin I.card) := (fun _ ↦ true, fun _ ↦ idx0)
  have hvI0 : vI idx0 ≠ 0 :=
    (Finset.mem_filter.mp (hIsub (Finset.orderEmbOfFin_mem I rfl idx0))).2
  have hx0_ne : ∑ r : Fin (2 * k), (if x0.1 r then (1 : ZMod p) else -1) * vI (x0.2 r) ≠ 0 := by
    simp only [x0, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ hp2 (by have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega)
    have hk_ne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk (by omega)
    have h2k_ne : ((2 * k : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_mul, Nat.cast_two]; exact mul_ne_zero h2_ne hk_ne
    exact mul_ne_zero h2k_ne hvI0
  have hx0_not : x0 ∉ (Finset.univ.filter fun x : (Fin (2 * k) → Bool) × (Fin (2 * k) →
      Fin I.card) ↦
        ∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * vI (x.2 r) = 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx0_ne
  have hstrict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ hx0_not (heq ▸ Finset.mem_univ x0)⟩)
  rw [hcard_univ, ← rademacherSignedSumCount_def] at hstrict; omega

end BadSubvectorProperties

/-! ### 4. Boolean-cube matrix kernel bounds and column marginalization -/

section BooleanMatrixKernel

/-- Independent-row product bound for a Boolean Rademacher matrix annihilating `v : Fin s → ZMod p`
under `uniformBoolCubeMeasure (Fin h × Fin s)`. -/
theorem uniformBoolCubeMeasure_real_rademacherBoolMatrix_mulVec_zmod_eq_zero_le
    {h s p : ℕ} [NeZero p] (v : Fin s → ZMod p) :
    (uniformBoolCubeMeasure (Fin h × Fin s)).real
      {ω | ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0} ≤
      (rademacherMaxProb v) ^ h := by
  let E : Set (Fin h × Fin s → Bool) :=
    {ω | ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0}
  let G : Finset (Fin s → Bool) :=
    Finset.univ.filter fun r ↦ ∑ j : Fin s, (if r j then (1 : ZMod p) else -1) * v j = 0
  let e : {ω : Fin h × Fin s → Bool // ω ∈ E} ≃ (Fin h → {r : Fin s → Bool // r ∈ G}) :=
    { toFun := fun ω i ↦ ⟨fun j ↦ ω.1 (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2 i⟩⟩
      invFun := fun R ↦ ⟨fun p ↦ (R p.1).1 p.2, fun i ↦ (Finset.mem_filter.mp (R i).2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hncard : E.ncard = G.card ^ h := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
  have hprob : (uniformBoolCubeMeasure (Fin h × Fin s)).real E =
      ((G.card : ℝ) / (2 : ℝ) ^ s) ^ h := by
    rw [uniformBoolCubeMeasure_real_apply, hncard, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow, div_pow, ← pow_mul, mul_comm s h]
  have hrow_le : (G.card : ℝ) / (2 : ℝ) ^ s ≤ rademacherMaxProb v := by
    rw [rademacherMaxProb_eq_card_div v, Fintype.card_fin]
    exact le_ciSup (Finite.bddAbove_range (fun x : ZMod p ↦
      ((Finset.univ.filter fun ε : Fin s → Bool ↦
        (∑ i : Fin s, (if ε i then (1 : ZMod p) else -1) * v i) = x).card : ℝ) /
        (2 : ℝ) ^ s)) (0 : ZMod p)
  rw [hprob]
  exact pow_le_pow_left₀ (by positivity) hrow_le h

/-- Column-submatrix marginal invariance for `uniformBoolCubeMeasure`. -/
theorem uniformBoolCubeMeasure_real_colSubmatrix {h N : ℕ} (S : Finset (Fin N))
    (P : (Fin h × Fin S.card → Bool) → Prop) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real
      {ω | P (fun p ↦ ω (p.1, S.orderEmbOfFin rfl p.2))} =
      (uniformBoolCubeMeasure (Fin h × Fin S.card)).real {ω' | P ω'} := by
  classical
  let E : Set (Fin h × Fin N → Bool) :=
    {ω | P (fun p ↦ ω (p.1, S.orderEmbOfFin rfl p.2))}
  let E' : Set (Fin h × Fin S.card → Bool) := {ω' | P ω'}
  let Out := Fin h × {j : Fin N // j ∉ S}
  let e : {ω : Fin h × Fin N → Bool // ω ∈ E} ≃
      {ω' : Fin h × Fin S.card → Bool // ω' ∈ E'} × (Out → Bool) :=
    { toFun := fun ω ↦
        (⟨fun p ↦ ω.1 (p.1, S.orderEmbOfFin rfl p.2), ω.2⟩, fun q ↦ ω.1 (q.1, q.2.1))
      invFun := fun pr ↦
        ⟨fun p ↦ if hj : p.2 ∈ S then pr.1.1 (p.1, (S.orderIsoOfFin rfl).symm ⟨p.2, hj⟩)
          else pr.2 (p.1, ⟨p.2, hj⟩), by
            have heq : (fun p : Fin h × Fin S.card ↦
                if hj : S.orderEmbOfFin rfl p.2 ∈ S then
                  pr.1.1 (p.1, (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl p.2, hj⟩)
                else pr.2 (p.1, ⟨S.orderEmbOfFin rfl p.2, hj⟩)) = pr.1.1 := by
              ext p; have hmem := Finset.orderEmbOfFin_mem S rfl p.2
              simp only [hmem, ↓reduceDIte]
              have hsym : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl p.2, hmem⟩ = p.2 :=
                (S.orderIsoOfFin rfl).injective (by ext; simp)
              rw [hsym]
            change P _; rw [heq]; exact pr.1.2⟩
      left_inv := fun ω ↦ Subtype.ext (funext fun ⟨i, j⟩ ↦ by
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceDIte]
          have hidx : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩) = j :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
          rw [hidx]
        · simp [hj])
      right_inv := fun pr ↦ Prod.ext (Subtype.ext (funext fun ⟨i, idx⟩ ↦ by
        have hmem := Finset.orderEmbOfFin_mem S rfl idx
        simp only [hmem, ↓reduceDIte]
        have hsym : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl idx, hmem⟩ = idx :=
          (S.orderIsoOfFin rfl).injective (by ext; simp)
        rw [hsym])) (funext fun ⟨i, ⟨j, hj⟩⟩ ↦ by simp [hj]) }
  have hncard : E.ncard = E'.ncard * 2 ^ (h * (N - S.card)) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ (h * N) = (2 : ℝ) ^ (h * S.card) * (2 : ℝ) ^ (h * (N - S.card)) := by
    rw [← pow_add, ← mul_add,
      Nat.add_sub_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))]
  rw [uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply, hncard,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, hpow]
  simp only [Nat.cast_ofNat]; exact mul_div_mul_right _ _ (by positivity)

/-- **Main union bound over high-support kernel vectors in `ZMod p`**: dyadic peeling by
`badSubvectorSet` bounds the probability that an `h × s` uniform Rademacher matrix annihilates
some vector `v : Fin s → ZMod p` of support at least `s₁`. -/
theorem rademacherKernel_exists_support_ge_zmod_ker_le
    {h s p k₀ s₁ s₂ : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (hk₀ : 1 ≤ k₀) (hk₀2 : 2 * k₀ ≤ s₂) (hpk₀ : 2 * k₀ < p)
    (hs₂₁ : s₂ ≤ s₁) (hs₁s : s₁ ≤ s) (hs_le_h : s ≤ h)
    {B : ℝ}
    (hB₀ : 1 / (p : ℝ) +
      (64 * (Real.sqrt (s₂ : ℝ) / (p : ℝ)) +
        64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
        Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
      Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ B / (p : ℝ))
    (hB₁ : ∀ t : ℝ, Real.sqrt (s₂ : ℝ) ≤ t → t ≤ 2 * (p : ℝ) →
      1 / (p : ℝ) +
        (64 * (t / (p : ℝ)) +
          64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
        Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ B * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ))) :
    (uniformBoolCubeMeasure (Fin h × Fin s)).real
      {ω | ∃ v : Fin s → ZMod p,
        s₁ ≤ (Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).card ∧
        ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0} ≤
      (p : ℝ) ^ s * (B / (p : ℝ)) ^ h +
        ((Nat.log 2 p + 1 : ℕ) : ℝ) * (200 : ℝ) ^ s * (p : ℝ) ^ s₂ *
          (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs₂_ge1 : 1 ≤ s₂ := by omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt (s₂ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs₂_ge1)
  have hsqrt_pos : 0 < Real.sqrt (s₂ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs₂_ge1)
  have hB_pos : 0 < B := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    exact (div_pos_iff_of_pos_right hp_pos).mp (lt_of_lt_of_le (by positivity) hB₀)
  let μCube := uniformBoolCubeMeasure (Fin h × Fin s)
  let kerEvent (v : Fin s → ZMod p) : Set (Fin h × Fin s → Bool) :=
    {ω | ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0}
  let Vsupp : Finset (Fin s → ZMod p) :=
    Finset.univ.filter fun v ↦ s₁ ≤ (Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).card
  let L : ℕ := Nat.log 2 p + 1
  let tSeq (m : ℕ) : ℝ := (2 : ℝ) ^ m * Real.sqrt (s₂ : ℝ)
  let Good : Finset (Fin s → ZMod p) := Vsupp \ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq 0)
  let Shell (m : ℕ) : Finset (Fin s → ZMod p) :=
    badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq m) \
      badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq (m + 1))
  have htL_ge_p : (p : ℝ) ≤ tSeq L := by
    have hlogR : (p : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) p).le
    exact hlogR.trans (by simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity))
  have hbadL_empty : badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq L) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hv' := badSubvectorSet_antitone_t htL_ge_p hv
      rw [badSubvectorSet_eq_empty_at_prime hp2 hk₀ hpk₀ hs₂_ge1 hs₂₁] at hv'
      exact Finset.notMem_empty v hv'
  have hV_sub : Vsupp ⊆ Good ∪ (Finset.range L).biUnion Shell := by
    intro v hv
    by_cases hv0 : v ∈ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq 0)
    · refine Finset.mem_union_right _ ?_
      let Sm :=
        (Finset.range (L + 1)).filter fun m ↦ v ∈ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq m)
      have hSm_ne : Sm.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv0⟩⟩
      let m := Sm.max' hSm_ne
      have hm_mem := Finset.max'_mem Sm hSm_ne
      have hm_range : m ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hm_mem).1
      have hm_bad : v ∈ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq m) :=
        (Finset.mem_filter.mp hm_mem).2
      have hm_lt_L : m < L := by
        have hne : m ≠ L :=
          fun hL ↦ by rw [hL, hbadL_empty] at hm_bad; exact Finset.notMem_empty _ hm_bad
        have := Finset.mem_range.mp hm_range; omega
      have hm1_not : v ∉ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq (m + 1)) := fun hbad1 ↦ by
        have := Finset.le_max' Sm (m + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad1⟩)
        omega
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt_L, Finset.mem_sdiff.mpr ⟨hm_bad,
        hm1_not⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hv0⟩)
  have hevent_sub :
      {ω | ∃ v : Fin s → ZMod p, s₁ ≤ (Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).card ∧
          ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0} ⊆
        (⋃ v ∈ Good, kerEvent v) ∪ (⋃ m ∈ Finset.range L, ⋃ v ∈ Shell m, kerEvent v) := by
    rintro ω ⟨v, hvsupp, hω⟩
    rcases Finset.mem_union.mp (hV_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hvsupp⟩)) with hG | hS
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v, hG, hω⟩)
    · obtain ⟨m, hm, hvS⟩ := Finset.mem_biUnion.mp hS
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, hm, Set.mem_iUnion₂.mpr ⟨v, hvS, hω⟩⟩)
  have hr_nonneg (v : Fin s → ZMod p) : 0 ≤ rademacherMaxProb v := by
    rw [rademacherMaxProb_def, lazyRademacherMaxProb_def]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (0 : ZMod p))
      (lazyRademacherProb_nonneg (by norm_num) (by norm_num) v 0)
  have hgood_sum : ∑ v ∈ Good, μCube.real (kerEvent v) ≤ (p : ℝ) ^ s * (B / (p : ℝ)) ^ h := by
    have hGood_card : (Good.card : ℝ) ≤ (p : ℝ) ^ s := by
      have h1 : Good.card ≤ (Finset.univ : Finset (Fin s → ZMod p)).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
      exact_mod_cast h1
    have hterm (v : Fin s →
      ZMod p) (hv : v ∈ Good) : μCube.real (kerEvent v) ≤ (B / (p : ℝ)) ^ h := by
      have hv_not : v ∉ badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (Real.sqrt (s₂ : ℝ)) := by
        simpa [tSeq] using (Finset.mem_sdiff.mp hv).2
      have hrad := rademacherMaxProb_le_of_not_mem_badSubvectorSet hp2 hk₀ hk₀2
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2 hv_not
      exact (uniformBoolCubeMeasure_real_rademacherBoolMatrix_mulVec_zmod_eq_zero_le (h :=
        h) v).trans
        (pow_le_pow_left₀ (hr_nonneg v) (hrad.trans hB₀) h)
    calc ∑ v ∈ Good, μCube.real (kerEvent v)
        ≤ ∑ _v ∈ Good, (B / (p : ℝ)) ^ h := Finset.sum_le_sum hterm
      _ = (Good.card : ℝ) * (B / (p : ℝ)) ^ h := by simp
      _ ≤ (p : ℝ) ^ s * (B / (p : ℝ)) ^ h := mul_le_mul_of_nonneg_right hGood_card (by positivity)
  have hshell_sum (m : ℕ) :
      ∑ v ∈ Shell m, μCube.real (kerEvent v) ≤
        (200 : ℝ) ^ s * (p : ℝ) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by
    by_cases htm : (p : ℝ) ≤ tSeq m
    · have hempty : Shell m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have hv1 := badSubvectorSet_antitone_t htm (Finset.mem_sdiff.mp hv).1
        rw [badSubvectorSet_eq_empty_at_prime hp2 hk₀ hpk₀ hs₂_ge1 hs₂₁] at hv1
        exact Finset.notMem_empty v hv1
      rw [hempty, Finset.sum_empty]; positivity
    · push Not at htm
      have ht_m1 : tSeq (m + 1) = 2 * tSeq m := by simp [tSeq, pow_succ']; ring
      have ht_m1_ge : Real.sqrt (s₂ : ℝ) ≤ tSeq (m + 1) :=
        le_mul_of_one_le_left hsqrt_pos.le (one_le_pow₀ one_le_two)
      have ht_m_ge1 : 1 ≤ tSeq m := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
          _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ tSeq m := mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)
      have hterm (v : Fin s → ZMod p) (hv : v ∈ Shell m) :
          μCube.real (kerEvent v) ≤ (2 * B / Real.sqrt (s₂ : ℝ)) ^ h * (tSeq m / (p : ℝ)) ^ h := by
        obtain ⟨hv_bad, hv_not⟩ := Finset.mem_sdiff.mp hv
        have hrad_le := rademacherMaxProb_le_of_not_mem_badSubvectorSet hp2 hk₀ hk₀2
          (mem_badSubvectorSet_iff.mp hv_bad).1 hv_not
        have hB1_m := hB₁ (tSeq (m + 1)) ht_m1_ge (by linarith)
        have hrad_B : rademacherMaxProb v ≤ (2 * B / Real.sqrt (s₂ : ℝ)) * (tSeq m / (p : ℝ)) := by
          have heq : B * tSeq (m + 1) / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) =
              (2 * B / Real.sqrt (s₂ : ℝ)) * (tSeq m / (p : ℝ)) := by rw [ht_m1]; ring
          linarith
        calc μCube.real (kerEvent v) ≤ (rademacherMaxProb v) ^ h :=
              uniformBoolCubeMeasure_real_rademacherBoolMatrix_mulVec_zmod_eq_zero_le v
          _ ≤ ((2 * B / Real.sqrt (s₂ : ℝ)) * (tSeq m / (p : ℝ))) ^ h :=
              pow_le_pow_left₀ (hr_nonneg v) hrad_B h
          _ = (2 * B / Real.sqrt (s₂ : ℝ)) ^ h * (tSeq m / (p : ℝ)) ^ h := mul_pow _ _ h
      have hcard_bad := card_badSubvectorSet_le (p := p) (n := s) (k := k₀) (s₁ := s₁)
        (s₂ := s₂) (δ := 1 / 100) (t := tSeq m) (by norm_num) hk₀ hs₂_ge1 hs₂₁ hs₁s ht_m_ge1
        htm.le
      norm_num only at hcard_bad
      have hcard_shell : ((Shell m).card : ℝ) ≤
          (200 : ℝ) ^ s * (p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) := by
        have hs_le :
            ((Shell m).card : ℝ) ≤
              ((badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq m)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hr_le : ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k₀ - 1) ≤ 1 := pow_le_one₀ (by positivity)
          ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hs₂₁))
        calc ((Shell m).card : ℝ)
            ≤ ((badSubvectorSet p s k₀ s₁ s₂ (1 / 100) (tSeq m)).card : ℝ) := hs_le
          _ ≤ (200 : ℝ) ^ s * ((s₂ : ℝ) / (s₁ : ℝ)) ^ (2 * k₀ - 1) * (p : ℝ) ^ s *
                (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) := hcard_bad
          _ ≤ (200 : ℝ) ^ s * 1 * (p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) := by gcongr
          _ = (200 : ℝ) ^ s * (p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) := by ring
      have hpow_cancel : (p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) *
          (tSeq m / (p : ℝ)) ^ h ≤ (p : ℝ) ^ s₂ := by
        let u := s - s₂
        have hu_h : u ≤ h := (Nat.sub_le s s₂).trans hs_le_h
        have hexp : -(s : ℤ) + (s₂ : ℤ) = -((u : ℕ) : ℤ) := by omega
        have ht_pos : 0 < tSeq m := by positivity
        have hp_pow : (p : ℝ) ^ s = (p : ℝ) ^ s₂ * (p : ℝ) ^ u := by
          rw [← pow_add, Nat.add_sub_of_le (hs₂₁.trans hs₁s)]
        have htp_pow : (tSeq m / (p : ℝ)) ^ h =
            (tSeq m / (p : ℝ)) ^ u * (tSeq m / (p : ℝ)) ^ (h - u) := by
          rw [← pow_add, Nat.add_sub_of_le hu_h]
        have htp_le1 : (tSeq m / (p : ℝ)) ^ (h - u) ≤ 1 :=
          pow_le_one₀ (by positivity) ((div_le_one hp_pos).mpr htm.le)
        rw [hexp, zpow_neg, zpow_natCast, hp_pow, htp_pow]
        have hsimp : (p : ℝ) ^ s₂ * (p : ℝ) ^ u * (tSeq m ^ u)⁻¹ *
            ((tSeq m / (p : ℝ)) ^ u * (tSeq m / (p : ℝ)) ^ (h - u)) =
            (p : ℝ) ^ s₂ * (tSeq m / (p : ℝ)) ^ (h - u) := by
          rw [div_pow]; field_simp [hp_pos.ne', ht_pos.ne']
        rw [hsimp]; exact mul_le_of_le_one_right (by positivity) htp_le1
      calc ∑ v ∈ Shell m, μCube.real (kerEvent v)
          ≤ ∑ _v ∈ Shell m, ((2 * B / Real.sqrt (s₂ : ℝ)) ^ h * (tSeq m / (p : ℝ)) ^ h) :=
            Finset.sum_le_sum hterm
        _ = ((Shell m).card : ℝ) * ((2 * B / Real.sqrt (s₂ : ℝ)) ^ h * (tSeq m / (p : ℝ)) ^ h) := by
          simp
        _ ≤ ((200 : ℝ) ^ s * (p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ))) *
              ((2 * B / Real.sqrt (s₂ : ℝ)) ^ h * (tSeq m / (p : ℝ)) ^ h) :=
            mul_le_mul_of_nonneg_right hcard_shell (by positivity)
        _ = (200 : ℝ) ^ s * (((p : ℝ) ^ s * (tSeq m) ^ (-(s : ℤ) + (s₂ : ℤ)) *
              (tSeq m / (p : ℝ)) ^ h) * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := by ring
        _ ≤ (200 : ℝ) ^ s * ((p : ℝ) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_cancel (by positivity))
              (by positivity)
        _ = (200 : ℝ) ^ s * (p : ℝ) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by ring
  calc μCube.real {ω | ∃ v : Fin s → ZMod p,
          s₁ ≤ (Finset.univ.filter fun j : Fin s ↦ v j ≠ 0).card ∧
          ∀ i : Fin h, ∑ j : Fin s, (if ω (i, j) then (1 : ZMod p) else -1) * v j = 0}
      ≤ μCube.real ((⋃ v ∈ Good, kerEvent v) ∪ (⋃ m ∈ Finset.range L, ⋃ v ∈ Shell m, kerEvent v)) :=
        measureReal_mono hevent_sub
    _ ≤ μCube.real (⋃ v ∈ Good, kerEvent v) +
          μCube.real (⋃ m ∈ Finset.range L, ⋃ v ∈ Shell m, kerEvent v) := measureReal_union_le _ _
    _ ≤ (∑ v ∈ Good, μCube.real (kerEvent v)) +
          ∑ m ∈ Finset.range L, ∑ v ∈ Shell m, μCube.real (kerEvent v) :=
        add_le_add (measureReal_biUnion_finset_le _ _)
          ((measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun m _ ↦ measureReal_biUnion_finset_le _ _))
    _ ≤ (p : ℝ) ^ s * (B / (p : ℝ)) ^ h +
          ∑ _m ∈ Finset.range L,
            ((200 : ℝ) ^ s * (p : ℝ) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) :=
        add_le_add hgood_sum (Finset.sum_le_sum fun m _ ↦ hshell_sum m)
    _ = (p : ℝ) ^ s * (B / (p : ℝ)) ^ h +
          ((Nat.log 2 p + 1 : ℕ) : ℝ) * (200 : ℝ) ^ s * (p : ℝ) ^ s₂ *
            (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by simp [L]; ring

end BooleanMatrixKernel

/-! ### 5. `[Nontrivial]` positive and sharpness witnesses on `ZMod 3` -/

section Witnesses

/-- **Positive `[Nontrivial]` witness on `Fin 2 → ZMod 3`** confirming that all hypotheses and
conclusions of `rademacherKernel_exists_support_ge_zmod_ker_le` are simultaneously satisfiable. -/
private theorem exists_nontrivial_rademacherKernel_witness :
    Nontrivial (Fin 2 → ZMod 3) ∧
      (uniformBoolCubeMeasure (Fin 2 × Fin 2)).real
        {ω | ∃ v : Fin 2 → ZMod 3,
          2 ≤ (Finset.univ.filter fun j : Fin 2 ↦ v j ≠ 0).card ∧
          ∀ i : Fin 2, ∑ j : Fin 2, (if ω (i, j) then (1 : ZMod 3) else -1) * v j = 0} ≤
        (3 : ℝ) ^ 2 * ((100000 : ℝ) / (3 : ℝ)) ^ 2 +
          ((Nat.log 2 3 + 1 : ℕ) : ℝ) * (200 : ℝ) ^ 2 * (3 : ℝ) ^ 2 *
            (2 * (100000 : ℝ) / Real.sqrt (2 : ℝ)) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt320 : (1 / 18 : ℝ) ≤ Real.sqrt ((2 : ℝ) / (640 * (1 : ℕ))) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h10 : 10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ) ≤ 10 := by
    simpa using div_le_self (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))
  have hexp_le1 : Real.exp (-(2 : ℝ) / (40 * (1 : ℕ))) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hB₀ : 1 / (3 : ℝ) + (64 * (Real.sqrt (2 : ℝ) / (3 : ℝ)) +
        64 * (10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ)) ^ 1) /
        Real.sqrt ((2 : ℝ) / (640 * (1 : ℕ))) +
      Real.exp (-(2 : ℝ) / (40 * (1 : ℕ))) ≤ (100000 : ℝ) / (3 : ℝ) := by
    have hdiv := div_le_div₀ (by positivity) (show 64 * (Real.sqrt 2 / 3) +
      64 * (10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ)) ^ 1 ≤ 683 by linarith)
      (by norm_num) hsqrt320
    linarith
  have hB₁ : ∀ t : ℝ, Real.sqrt (2 : ℝ) ≤ t → t ≤ 2 * (3 : ℝ) →
      1 / (3 : ℝ) + (64 * (t / (3 : ℝ)) +
          64 * (10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ)) ^ 1) /
          Real.sqrt ((2 : ℝ) / (640 * (1 : ℕ))) +
        Real.exp (-(2 : ℝ) / (40 * (1 : ℕ))) ≤
          (100000 : ℝ) * t / ((3 : ℝ) * Real.sqrt (2 : ℝ)) := by
    intro t ht_lo _
    have h1_le_t : (1 : ℝ) ≤ t := hsqrt2_ge1.trans ht_lo
    have hnum : 64 * (t / 3) +
        64 * (10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ)) ^ 1 ≤
        (64 / 3 + 640) * t := by
      have : 64 * (10 * ((1 : ℕ) : ℝ) ^ (99 / 100 : ℝ) / (2 : ℝ) ^ (99 / 100 : ℝ)) ^ 1 ≤
        640 * t := by
        nlinarith
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num) hsqrt320
    have hrhs : (100000 : ℝ) * t / 6 ≤ (100000 : ℝ) * t / ((3 : ℝ) * Real.sqrt 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  exact ⟨inferInstance, rademacherKernel_exists_support_ge_zmod_ker_le (h := 2) (s := 2) (p := 3)
    (k₀ := 1) (s₁ := 2) (s₂ := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hB₀ hB₁⟩

/-- **Negative sharpness witness on `Fin 2 → ZMod 3`**: the zero vector has
`rademacherMaxProb 0 = 1` (showing that the support hypothesis cannot be dropped), and `![1, 1]`
belongs to `badSubvectorSet 3 2 1 2 2 (1 / 100) 0` (showing `t = p` cannot be lowered to `t = 0`).
-/
private theorem rademacherMaxProb_zero_and_mem_badSubvectorSet_zero_witness :
    Nontrivial (Fin 2 → ZMod 3) ∧
      rademacherMaxProb (0 : Fin 2 → ZMod 3) = 1 ∧
      (![1, 1] : Fin 2 → ZMod 3) ∈ badSubvectorSet 3 2 1 2 2 (1 / 100) 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [rademacherMaxProb_eq_card_div (0 : Fin 2 → ZMod 3), Fintype.card_fin]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    refine le_antisymm (ciSup_le fun x ↦ (div_le_one (by positivity)).mpr ?_) ?_
    · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    · have hsup := le_ciSup (Finite.bddAbove_range (fun x : ZMod 3 ↦
        ((Finset.univ.filter fun _ : Fin 2 → Bool ↦ (0 : ZMod 3) = x).card : ℝ) /
          (2 : ℝ) ^ 2)) (0 : ZMod 3)
      have hcard : ((Finset.univ.filter fun _ : Fin 2 → Bool ↦ (0 : ZMod 3) = 0).card : ℝ) /
          (2 : ℝ) ^ 2 = 1 := by simp; norm_num
      exact hcard.symm.trans_le hsup
  · rw [mem_badSubvectorSet_iff]
    refine ⟨?_, fun I _ ↦ by simp⟩
    have hc : (Finset.univ.filter fun j : Fin 2 ↦ (![1, 1] : Fin 2 → ZMod 3) j ≠ 0).card = 2 := by
      rw [Finset.card_eq_two]; exact ⟨0, 1, by decide, by ext j; fin_cases j <;> simp⟩
    omega

end Witnesses

end PaperLib.ProbabilityTheory
end
end
