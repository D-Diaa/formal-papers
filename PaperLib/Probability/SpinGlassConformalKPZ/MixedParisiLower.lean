module

public import PaperLib.Probability.SpinGlassConformalKPZ.GenPerturbedGG
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedCavityBlock
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedCavityBridge
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedUpperMain
public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedCavity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed $p$-Spin Cavity Lower Bound and Thermodynamic Convergence of Free Energy

Combines `MixedUpperMain`, `MixedCavityBlock`, `MixedCavityBridge`, `GenPerturbedGG`, and
`MixedParisiTrunc` to prove:
1. `tendsto_pSpinFreeEnergy_trunc_parisiVariationalInf`: convergence of finite-volume truncated
   mixed $p$-spin free energy to `parisiVariationalInf (pSpinTruncWeights M β) h` for any
   weight sequence `β : ℕ → ℝ` and `M : ℕ`.
2. `tendsto_pSpinFreeEnergy_parisiVariationalInf`: uniform-in-disorder thermodynamic convergence of
   `pSpinFreeEnergy P β g h` to `parisiVariationalInf β h` for any admissible `β`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped NNReal Topology ENNReal Polynomial

namespace ProbabilityTheory

section MixedLowerBlocks

/-- Auxiliary fuel-bounded mesoscopic block start list covering `[k, target]`. -/
private noncomputable def mixedCavBlocksAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, k, target =>
    if 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target then
      k :: mixedCavBlocksAux fuel (k + cavStepSize k) target
    else []

/-- Mesoscopic block start list covering `[k, target]`. -/
private noncomputable def mixedCavBlocks (k target : ℕ) : List ℕ :=
  mixedCavBlocksAux (target - k + 1) k target

/-- Right endpoint after stepping through all blocks in `L` starting at `k`. -/
private noncomputable def mixedCavEnd (k : ℕ) (L : List ℕ) : ℕ :=
  match L.getLast? with
  | none => k
  | some x => x + cavStepSize x

private lemma mixedCavBlocksAux_spec (fuel k target : ℕ) (hfuel : target - k < fuel)
    (hkt : k ≤ target) (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ mixedCavEnd k (mixedCavBlocksAux fuel k target) ∧
      mixedCavEnd k (mixedCavBlocksAux fuel k target) ≤ target ∧
      target < mixedCavEnd k (mixedCavBlocksAux fuel k target) +
        cavStepSize (mixedCavEnd k (mixedCavBlocksAux fuel k target)) ∧
      (∀ x ∈ mixedCavBlocksAux fuel k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((mixedCavBlocksAux fuel k target).map cavStepSize).sum =
        mixedCavEnd k (mixedCavBlocksAux fuel k target) - k := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold mixedCavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte]
      have hkt' : k + cavStepSize k ≤ target := hcond.2
      have hfuel' : target - (k + cavStepSize k) < fuel := by omega
      have hpos' : ∀ j ≥ k + cavStepSize k, 1 ≤ cavStepSize j := fun j hj ↦
        hpos j (le_trans (Nat.le_add_right k _) hj)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + cavStepSize k) hfuel' hkt' hpos'
      let L' := mixedCavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : mixedCavEnd k (k :: L') = mixedCavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [mixedCavEnd]
        | cons a tl =>
          simp only [mixedCavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq]
      refine ⟨le_trans (Nat.le_add_right k _) h1, h2, h3, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨le_rfl, hcond.1⟩
        · exact ⟨le_trans (Nat.le_add_right k _) (h4 x hx').1, (h4 x hx').2⟩
      · rw [List.map_cons, List.sum_cons]
        change cavStepSize k + (L'.map cavStepSize).sum =
          mixedCavEnd (k + cavStepSize k) L' - k
        rw [h5]
        dsimp only [L']
        omega
    · simp only [hcond, ↓reduceIte]
      have hge1 : 1 ≤ cavStepSize k := hpos k le_rfl
      have hlt : target < k + cavStepSize k := by omega
      simp [mixedCavEnd, hkt, hlt]

private lemma mixedCavBlocksAux_sum_telescope (f : ℕ → ℝ) :
    ∀ (fuel k target : ℕ),
      ((mixedCavBlocksAux fuel k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
        f (mixedCavEnd k (mixedCavBlocksAux fuel k target)) - f k
  | 0, k, target => by simp [mixedCavBlocksAux, mixedCavEnd]
  | fuel + 1, k, target => by
    unfold mixedCavBlocksAux
    by_cases hcond : 1 ≤ cavStepSize k ∧ k + cavStepSize k ≤ target
    · simp only [hcond, and_self, ↓reduceIte, List.map_cons, List.sum_cons]
      let L' := mixedCavBlocksAux fuel (k + cavStepSize k) target
      have hend_eq : mixedCavEnd k (k :: L') = mixedCavEnd (k + cavStepSize k) L' := by
        cases hL : L' with
        | nil => simp [mixedCavEnd]
        | cons a tl =>
          simp only [mixedCavEnd, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)]
          cases hlast : (a :: tl).getLast? <;> simp_all [List.getLast?_eq_none_iff]
      rw [hend_eq, mixedCavBlocksAux_sum_telescope f fuel (k + cavStepSize k) target]
      ring
    · simp only [hcond, ↓reduceIte]
      simp [mixedCavEnd]

private lemma mixedCavBlocks_spec {k target : ℕ} (hkt : k ≤ target)
    (hpos : ∀ j ≥ k, 1 ≤ cavStepSize j) :
    k ≤ mixedCavEnd k (mixedCavBlocks k target) ∧
      mixedCavEnd k (mixedCavBlocks k target) ≤ target ∧
      target - mixedCavEnd k (mixedCavBlocks k target) < cavStepSize target ∧
      (∀ x ∈ mixedCavBlocks k target, k ≤ x ∧ 1 ≤ cavStepSize x) ∧
      ((mixedCavBlocks k target).map cavStepSize).sum =
        mixedCavEnd k (mixedCavBlocks k target) - k := by
  have h := mixedCavBlocksAux_spec (target - k + 1) k target (Nat.lt_succ_self _) hkt hpos
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hlt := lt_of_lt_of_le h.2.2.1 (Nat.add_le_add_left (cavStepSize_mono h.2.1) _)
  dsimp only [mixedCavBlocks]
  omega

private lemma mixedCavBlocks_sum_telescope (f : ℕ → ℝ) (k target : ℕ) :
    ((mixedCavBlocks k target).map (fun x ↦ f (x + cavStepSize x) - f x)).sum =
      f (mixedCavEnd k (mixedCavBlocks k target)) - f k :=
  mixedCavBlocksAux_sum_telescope f (target - k + 1) k target

/-- List of `(N, m)` cavity-step pairs generated by `mixedCavBlocks`. -/
private noncomputable def mixedCavPairs (L : List ℕ) : List (ℕ × ℕ) :=
  L.flatMap fun x ↦ (List.range (cavStepSize x)).map fun m ↦ (x, m)

private lemma mixedCavPairs_length_eq (L : List ℕ) :
    (mixedCavPairs L).length = (L.map cavStepSize).sum := by
  induction L with
  | nil => simp [mixedCavPairs]
  | cons a tl ih =>
    simp only [mixedCavPairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma mem_mixedCavPairs_iff {L : List ℕ} {p : ℕ × ℕ} :
    p ∈ mixedCavPairs L ↔ p.1 ∈ L ∧ p.2 < cavStepSize p.1 := by
  simp only [mixedCavPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, m, hm, rfl⟩
    exact ⟨hx, hm⟩
  · rintro ⟨hx, hm⟩
    exact ⟨p.1, hx, p.2, hm, rfl⟩

private lemma sum_map_mixedCavPairs (g : ℕ × ℕ → ℝ) (blk : List ℕ) :
    ((mixedCavPairs blk).map g).sum =
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
  have hrange : ∀ a n : ℕ, ((List.range n).map fun m ↦ g (a, m)).sum =
      ∑ m ∈ Finset.range n, g (a, m) := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
  induction blk with
  | nil => simp [mixedCavPairs]
  | cons a tl ih =>
    simp only [mixedCavPairs, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    have h1 : (List.map (g ∘ fun m ↦ (a, m)) (List.range (cavStepSize a))).sum =
        ∑ m ∈ Finset.range (cavStepSize a), g (a, m) := by
      change (List.map (fun m ↦ g (a, m)) (List.range (cavStepSize a))).sum = _
      exact hrange a (cavStepSize a)
    rw [ih, h1]

end MixedLowerBlocks

section MixedEmpiricalMixture

/-- Empirical mixture measure on `ProbabilityMeasure OverlapArray` averaging the pushforwards of
`pertParamMeasure p.1` under `mixedExtOverlapLawAt p.1 p.2 M (effTruncWeights (p.1 + p.2) β) h`
over `p ∈ pairs`. -/
private noncomputable def mixedEmpLawMeas (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (pairs : List (ℕ × ℕ)) : Measure (ProbabilityMeasure OverlapArray) :=
  (pairs.length : ℝ≥0∞)⁻¹ •
    ∑ j : Fin pairs.length,
      (pertParamMeasure pairs[j].1).map
        (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
          (effTruncWeights (pairs[j].1 + pairs[j].2) β) h)

private lemma isProbabilityMeasure_mixedEmpLawMeas (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    IsProbabilityMeasure (mixedEmpLawMeas M β h pairs) := by
  refine ⟨?_⟩
  rw [mixedEmpLawMeas, smul_apply, smul_eq_mul]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
          (effTruncWeights (pairs[j].1 + pairs[j].2) β) h)) Set.univ = 1 := by
    rw [Measure.map_apply
      (continuous_mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M _ h).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

/-- ProbabilityMeasure wrapper around `mixedEmpLawMeas M β h pairs`. -/
private noncomputable def mixedEmpLaw (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
  ⟨mixedEmpLawMeas M β h pairs, isProbabilityMeasure_mixedEmpLawMeas M β h hp⟩

private lemma integral_mixedEmpLaw (M : ℕ) (β : ℕ → ℝ) (h : ℝ) {pairs : List (ℕ × ℕ)}
    (hp : 0 < pairs.length) (F : C(ProbabilityMeasure OverlapArray, ℝ)) :
    (∫ μ, F μ ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray))) =
      (pairs.length : ℝ)⁻¹ *
        ∑ j : Fin pairs.length,
          ∫ u, F (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
            (effTruncWeights (pairs[j].1 + pairs[j].2) β) h u)
            ∂pertParamMeasure pairs[j].1 := by
  let μj (j : Fin pairs.length) : Measure (ProbabilityMeasure OverlapArray) :=
    (pertParamMeasure pairs[j].1).map
      (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
        (effTruncWeights (pairs[j].1 + pairs[j].2) β) h)
  have hprobj (j : Fin pairs.length) : IsProbabilityMeasure (μj j) :=
    ⟨by
      dsimp only [μj]
      rw [Measure.map_apply
        (continuous_mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M _ h).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨C, hC⟩ :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ F.continuous.continuousOn
  have hintj (j : Fin pairs.length) : Integrable F (μj j) :=
    Integrable.of_bound F.continuous.aestronglyMeasurable C
      (.of_forall fun μ ↦ hC μ (Set.mem_univ μ))
  change (∫ μ, F μ
    ∂((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length, μj j)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ hintj j),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [μj]
  exact integral_map
    (continuous_mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M _ h).measurable.aemeasurable
    F.continuous.aestronglyMeasurable

private lemma mixedEmpLaw_set_eq_one (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length)
    {S : Set (ProbabilityMeasure OverlapArray)} (hS : MeasurableSet S)
    (hmem : ∀ j : Fin pairs.length, ∀ u : Fin pairs[j].1 → ℝ,
      mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
        (effTruncWeights (pairs[j].1 + pairs[j].2) β) h u ∈ S) :
    (mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray)) S = 1 := by
  change ((pairs.length : ℝ≥0∞)⁻¹ • ∑ j : Fin pairs.length,
    (pertParamMeasure pairs[j].1).map
      (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
        (effTruncWeights (pairs[j].1 + pairs[j].2) β) h)) S = 1
  rw [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  have hterm (j : Fin pairs.length) :
      ((pertParamMeasure pairs[j].1).map
        (mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
          (effTruncWeights (pairs[j].1 + pairs[j].2) β) h)) S = 1 := by
    rw [Measure.map_apply
      (continuous_mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M _ h).measurable hS]
    have hpre : mixedExtOverlapLawAt pairs[j].1 pairs[j].2 M
        (effTruncWeights (pairs[j].1 + pairs[j].2) β) h ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ hmem j u
    rw [hpre, measure_univ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _)

private def mixedExtendPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun k := if hk : k < n then (σ ⟨k, hk⟩).1 else k
  invFun k := if hk : k < n then (σ.symm ⟨k, hk⟩).1 else k
  left_inv k := by
    by_cases hk : k < n
    · have hs : (σ ⟨k, hk⟩).1 < n := (σ ⟨k, hk⟩).2
      simp [hk, hs]
    · simp [hk]
  right_inv k := by
    by_cases hk : k < n
    · have hs : (σ.symm ⟨k, hk⟩).1 < n := (σ.symm ⟨k, hk⟩).2
      simp [hk, hs]
    · simp [hk]

private lemma finite_support_mixedExtendPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    {k | mixedExtendPerm n σ k ≠ k}.Finite := by
  refine (Finset.finite_toSet (Finset.range n)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hk' : ¬ k < n := hge
  exact hk (by simp [mixedExtendPerm, hk'])

private lemma exists_mixedExtendPerm_eq {τ : Equiv.Perm ℕ} (hτ : {k | τ k ≠ k}.Finite) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)), τ = mixedExtendPerm n σ := by
  obtain ⟨m, hm⟩ := hτ.bddAbove
  let n := m + 1
  have hfix : ∀ k, n ≤ k → τ k = k := fun k hk ↦ by
    by_contra hne
    have hle := hm hne
    omega
  have hlt (k : ℕ) (hk : k < n) : τ k < n := by
    by_contra hge
    have hk' : n ≤ τ k := Nat.le_of_not_lt hge
    have hfix' : τ (τ k) = τ k := hfix (τ k) hk'
    have hkeq : τ k = k := τ.injective hfix'
    omega
  have hsymm_lt (k : ℕ) (hk : k < n) : τ.symm k < n := by
    by_contra hge
    have hk' : n ≤ τ.symm k := Nat.le_of_not_lt hge
    have hfix' : τ (τ.symm k) = τ.symm k := hfix (τ.symm k) hk'
    rw [τ.apply_symm_apply] at hfix'
    omega
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨τ i.1, hlt i.1 i.2⟩
      invFun := fun i ↦ ⟨τ.symm i.1, hsymm_lt i.1 i.2⟩
      left_inv := fun i ↦ Fin.ext (τ.symm_apply_apply i.1)
      right_inv := fun i ↦ Fin.ext (τ.apply_symm_apply i.1) }
  refine ⟨n, σ, Equiv.ext fun k ↦ ?_⟩
  by_cases hk : k < n
  · simp [mixedExtendPerm, σ, hk]
  · simp [mixedExtendPerm, hk, hfix k (Nat.le_of_not_lt hk)]

private lemma ae_isWeaklyExchangeable_mixedEmpLaw (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairs : List (ℕ × ℕ)} (hp : 0 < pairs.length) :
    ∀ᵐ μ ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ := by
  have hwe : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∀ᵐ μ ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray)),
        μ.map (permOverlap (mixedExtendPerm n σ)) = μ := by
    intro n σ
    let F : Set (ProbabilityMeasure OverlapArray) :=
      {μ | μ.map (permOverlap (mixedExtendPerm n σ)) = μ}
    have hFc : IsClosed F := isClosed_eq
      (ProbabilityMeasure.continuous_map (continuous_permOverlap (mixedExtendPerm n σ)))
      continuous_id
    refine (mem_ae_iff_prob_eq_one hFc.measurableSet).mpr
      (mixedEmpLaw_set_eq_one M β h hp hFc.measurableSet fun j u ↦ ?_)
    exact isWeaklyExchangeable_iff.mp
      (isReplicaOverlapLaw_iff.mp (isReplicaOverlapLaw_mixedExtOverlapLawAt
        pairs[j].1 pairs[j].2 M _ h u)).1
      (mixedExtendPerm n σ) (finite_support_mixedExtendPerm n σ)
  have hall : ∀ᵐ μ ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray)),
      ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), μ.map (permOverlap (mixedExtendPerm n σ)) = μ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact fun σ ↦ hwe n σ
  filter_upwards [hall] with μ hμ
  rw [isWeaklyExchangeable_iff]
  intro τ hτ
  obtain ⟨n, σ, rfl⟩ := exists_mixedExtendPerm_eq hτ
  exact hμ n σ

private lemma tendsto_mixedEmpLaw_ghirlandaGuerra (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {pairsAt : ℕ → List (ℕ × ℕ)} (hp : ∀ s, 0 < (pairsAt s).length)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {N_start : ℕ → ℕ} (hN_start_atTop : Tendsto N_start atTop atTop)
    (hmem_spec : ∀ s (p : ℕ × ℕ), p ∈ pairsAt s → 1 ≤ p.1 ∧ N_start s ≤ p.1 ∧ p.2 ≤ p.1)
    {n : ℕ} (hn : 1 ≤ n)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Tendsto (fun k ↦
      ∫ μ, |ghirlandaGuerraDefect n μ Ψ f|
        ∂(mixedEmpLaw M β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let K : ℝ := 2 * pSpinCovSeries (pSpinTruncWeights M β) 1 + 3
  obtain ⟨N₀, hN₀⟩ :=
    eventually_forall_integral_abs_ghirlandaGuerraDefect_gen_lt.{0, 0} K hn Ψ f hε
  obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop N₀
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop t₀
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let F_gg : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ |ghirlandaGuerraDefect n μ Ψ f|,
      (continuous_ghirlandaGuerraDefect_measure Ψ f).abs⟩
  have h_eq := integral_mixedEmpLaw M β h (hp (φ k)) F_gg
  have hnonneg : 0 ≤
      ∫ μ, F_gg μ ∂(mixedEmpLaw M β h (hp (φ k)) :
        Measure (ProbabilityMeasure OverlapArray)) := by
    rw [h_eq]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have hterm_lt (j : Fin (pairsAt (φ k)).length) :
      (∫ u, F_gg (mixedExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 M
          (effTruncWeights ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β) h u)
        ∂pertParamMeasure (pairsAt (φ k))[j].1) < ε := by
    have hspec := hmem_spec (φ k) _ (List.getElem_mem j.2)
    have hN₀_le : N₀ ≤ (pairsAt (φ k))[j].1 := le_trans (ht₀ _ (hk₀ k hk)) hspec.2.1
    refine hN₀ _ hN₀_le
      (truncCouplingMeasure ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) M)
      (mixedExtH0 _ _ M (effTruncWeights _ β) h)
      (measurable_mixedExtH0 _ _ M _ h) pertExtSpinRestr fun u hu ↦ ?_
    simpa [K] using variance_mixedGenPert_le hspec.1 hspec.2.2 M
      (fun r ↦ effTruncWeights_sq_le _ β (r.1 + 2)) h u hu
  have hlt : (∫ μ, F_gg μ
      ∂(mixedEmpLaw M β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) < ε := by
    rw [h_eq]
    have hp_posR : (0 : ℝ) < ((pairsAt (φ k)).length : ℝ) :=
      Nat.cast_pos.mpr (hp (φ k))
    have hne : (Finset.univ : Finset (Fin (pairsAt (φ k)).length)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hp (φ k)))
    have hsum_lt :
        (∑ j : Fin (pairsAt (φ k)).length,
          ∫ u, F_gg (mixedExtOverlapLawAt (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 M
              (effTruncWeights ((pairsAt (φ k))[j].1 + (pairsAt (φ k))[j].2) β) h u)
            ∂pertParamMeasure (pairsAt (φ k))[j].1) <
          ((pairsAt (φ k)).length : ℝ) * ε := by
      calc _ < ∑ _j : Fin (pairsAt (φ k)).length, ε :=
            Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hterm_lt j)
        _ = ((pairsAt (φ k)).length : ℝ) * ε := by simp
    calc ((pairsAt (φ k)).length : ℝ)⁻¹ * _
        < ((pairsAt (φ k)).length : ℝ)⁻¹ * (((pairsAt (φ k)).length : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hp_posR)
      _ = ε := by field_simp [hp_posR.ne']
  change dist (∫ μ, F_gg μ
    ∂(mixedEmpLaw M β h (hp (φ k)) : Measure (ProbabilityMeasure OverlapArray))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

end MixedEmpiricalMixture

section MixedTruncParisiProof

private lemma tendsto_natSqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _n hn ↦ Nat.le_sqrt.mpr hn⟩

private lemma tendsto_natSqrt_div_atTop :
    Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ ↦ ((Nat.sqrt N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_natSqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hsq : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le N
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  calc (Nat.sqrt N : ℝ)
      = ((Nat.sqrt N : ℝ))⁻¹ * ((Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ)) := by
        field_simp [hs_pos.ne']
    _ ≤ ((Nat.sqrt N : ℝ))⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hs_pos.le)

private lemma tail_bound_L_mixed (M : ℕ) (β : ℕ → ℝ) (h η : ℝ) (hη : 0 < η) :
    let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
    let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
    ∃ L : ℝ, 0 ≤ L ∧
      4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * vY) < η / 8 := by
  let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
  let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
  have hlim : Tendsto (fun L : ℝ ↦
      4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * vY)) atTop (𝓝 0) := by
    have hL : Tendsto (fun L : ℝ ↦ -(L / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h1 :
        Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ)) atTop (𝓝 0) := by
      have he1 :
          Tendsto (fun L : ℝ ↦ Real.exp (|h| + 9 / 8 * vZ + -(L / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 4 * Real.exp (|h| + 9 / 8 * vZ + -(L / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul he1
      refine hmul.congr fun L ↦ ?_
      ring_nf
    have h2 :
        Tendsto (fun L : ℝ ↦ 8 * Real.exp (-L / 2 + 9 / 2 * vY)) atTop (𝓝 0) := by
      have he2 :
          Tendsto (fun L : ℝ ↦ Real.exp (-(L / 2) + 9 / 2 * vY)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hL)
      have hmul :
          Tendsto (fun L : ℝ ↦ 8 * Real.exp (-(L / 2) + 9 / 2 * vY)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul he2
      refine hmul.congr fun L ↦ ?_
      rw [neg_div]
    simpa using h1.add h2
  have hev_lt : ∀ᶠ L : ℝ in atTop,
      4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
        8 * Real.exp (-L / 2 + 9 / 2 * vY) < η / 8 :=
    (tendsto_order.1 hlim).2 (η / 8) (by positivity)
  obtain ⟨L, hL⟩ := (hev_lt.and (eventually_ge_atTop (0 : ℝ))).exists
  exact ⟨L, hL.2, hL.1⟩

private lemma exists_seq_truncFreeEnergy_lt_of_not_tendsto (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    (hnot : ¬ Tendsto (fun N : ℕ ↦ pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h)
      atTop (𝓝 (parisiVariationalInf (pSpinTruncWeights M β) h))) :
    ∃ (η : ℝ) (N_seq : ℕ → ℕ), 0 < η ∧ StrictMono N_seq ∧
      ∀ s : ℕ, 1 ≤ N_seq s ∧ pSpinFreeEnergy
          (Measure.infinitePi fun _ : PSpinCouplingIndex (N_seq s) ↦ gaussianReal 0 1)
          (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h ≤
        parisiVariationalInf (pSpinTruncWeights M β) h - η := by
  let F (N : ℕ) : ℝ := pSpinFreeEnergy
    (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
    (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h
  let V : ℝ := parisiVariationalInf (pSpinTruncWeights M β) h
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hβM := isAdmissiblePSpinWeights_pSpinTruncWeights_self M β
  obtain ⟨N₀, hN₀1, hN₀_up⟩ :=
    eventually_pSpinFreeEnergy_le_parisiVariationalInf.{0} hβM h (ε := ε / 2) (by positivity)
  let P : ℕ → Prop := fun N ↦ 1 ≤ N ∧ F N ≤ V - ε
  have hfreqP : ∃ᶠ N in atTop, P N := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨N, hNa, hNε⟩ := hfreq (max a N₀)
    have hN0 : N₀ ≤ N := le_trans (le_max_right a N₀) hNa
    have hN1 : 1 ≤ N := le_trans hN₀1 hN0
    have hup : F N < V + ε / 2 :=
      hN₀_up N hN0 (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
        (fun idx ω ↦ ω idx) (isStandardGaussianDisorder_infinitePi N)
    have hle : F N ≤ V - ε := by
      rw [Real.dist_eq] at hNε
      change ε ≤ |F N - V| at hNε
      rcases abs_cases (F N - V) with ⟨hpos, hge⟩ | ⟨hneg, hlt⟩
      · rw [hpos] at hNε; linarith
      · rw [hneg] at hNε; linarith
    exact ⟨N, le_trans (le_max_left a N₀) hNa, hN1, hle⟩
  obtain ⟨N_seq, hmono, hP⟩ := Filter.extraction_of_frequently_atTop hfreqP
  exact ⟨ε, N_seq, hε, hmono, hP⟩

private lemma mixedEmpLaw_cavityPolyMap_le (M : ℕ) (β : ℕ → ℝ) {h L εz εy η : ℝ}
    {Pz Py : ℝ[X]} (hL : 0 ≤ L)
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {N₁ N_s T : ℕ} (hNs_le : N_s + cavStepSize T + 1 ≤ T)
    (hF_le : pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex T ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h ≤
      parisiVariationalInf (pSpinTruncWeights M β) h - η)
    (hN₁ : ∀ j ≥ N₁, 1 ≤ j ∧ 1 ≤ cavStepSize j ∧
      2 / 3 * ((pertScale j) ^ 2 / (cavStepSize j : ℝ)) +
        4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 *
          ((cavStepSize j : ℝ) / (j : ℝ)) < η / 16)
    (hN1_le : N₁ ≤ N_s)
    (hfe_err :
      2 * (Real.log (2 * Real.cosh h) + 3 * pSpinCovDeriv (pSpinTruncWeights M β) 1) *
          (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
        (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) < η / 16)
    (herr_lt :
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (pSpinTruncWeights M β) 1) +
        8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (pSpinTruncWeights M β) 1) < η / 4)
    (hp : 0 < (mixedCavPairs (mixedCavBlocks N_s T)).length) :
    (∫ μ, (∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray))
        ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤
      parisiVariationalInf (pSpinTruncWeights M β) h - (5 / 8) * η := by
  let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
  let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
    8 * Real.exp (-L / 2 + 9 / 2 * vY)
  let C_fe : ℝ := Real.log (2 * Real.cosh h) + 3 * vZ
  have hvZ_nn : 0 ≤ vZ := by
    dsimp only [vZ]; rw [pSpinCovDeriv_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_fe : 0 ≤ C_fe :=
    add_nonneg (Real.log_nonneg (by linarith [Real.one_le_cosh h])) (by positivity)
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ ∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (mixedCavityPolyMap M β h L Pz Py)⟩
  let blk := mixedCavBlocks N_s T
  let pairs := mixedCavPairs blk
  let k₁ := mixedCavEnd N_s blk
  have hkt : N_s ≤ T := by omega
  have hpos : ∀ j ≥ N_s, 1 ≤ cavStepSize j := fun j hj ↦ (hN₁ j (le_trans hN1_le hj)).2.1
  have hspec := mixedCavBlocks_spec hkt hpos
  have hk₁_gt : N_s < k₁ := by
    have : 0 < (mixedCavPairs (mixedCavBlocks N_s T)).length := hp
    rw [mixedCavPairs_length_eq, hspec.2.2.2.2] at this
    change N_s < mixedCavEnd N_s (mixedCavBlocks N_s T)
    omega
  have hk₁_sub_pos : (0 : ℝ) < (k₁ : ℝ) - (N_s : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hk₁_gt)
  have hsum_blk (x : ℕ) (hx : x ∈ blk) :
      (∑ m ∈ Finset.range (cavStepSize x),
        ∫ u, F_cav (mixedExtOverlapLawAt x m M (effTruncWeights (x + m) β) h u)
          ∂pertParamMeasure x) ≤
        ((∫ g, Real.log (truncPartition (x + cavStepSize x) M β h g)
            ∂truncCouplingMeasure (x + cavStepSize x) M) -
          (∫ g, Real.log (truncPartition x M β h g) ∂truncCouplingMeasure x M)) +
          (cavStepSize x : ℝ) * (η / 16 + err) := by
    have hx₁ : N₁ ≤ x := le_trans hN1_le (hspec.2.2.2.1 x hx).1
    have hN1x := hN₁ x hx₁
    have h1 := sum_integral_mixedCavityPolyMap_block_le hN1x.1 hN1x.2.1 M β h hL hPz hPy
    dsimp only at h1
    have h2 :
        (cavStepSize x : ℝ) *
          (2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
            4 * pSpinCovSecondDeriv (pSpinTruncWeights M β) 1 *
              ((cavStepSize x : ℝ) / (x : ℝ)) + err) ≤
          (cavStepSize x : ℝ) * (η / 16 + err) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [hN1x.2.2]
    exact h1.trans (add_le_add le_rfl h2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    ∫ u, F_cav (mixedExtOverlapLawAt p.1 p.2 M
      (effTruncWeights (p.1 + p.2) β) h u) ∂pertParamMeasure p.1
  have hsum_list :
      (∑ j : Fin pairs.length, g pairs[j]) =
        (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum := by
    have hfin : (∑ j : Fin pairs.length, g pairs[j]) = (pairs.map g).sum :=
      (List.sum_ofFn).symm.trans (by simp)
    rw [hfin]
    exact sum_map_mixedCavPairs g blk
  have hlist_le :
      (blk.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
        (blk.map fun x ↦
          ((∫ q, Real.log (truncPartition (x + cavStepSize x) M β h q)
              ∂truncCouplingMeasure (x + cavStepSize x) M) -
            (∫ q, Real.log (truncPartition x M β h q) ∂truncCouplingMeasure x M)) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
    have hgen : ∀ l : List ℕ, (∀ x ∈ l,
        (∑ m ∈ Finset.range (cavStepSize x), g (x, m)) ≤
          ((∫ q, Real.log (truncPartition (x + cavStepSize x) M β h q)
              ∂truncCouplingMeasure (x + cavStepSize x) M) -
            (∫ q, Real.log (truncPartition x M β h q) ∂truncCouplingMeasure x M)) +
            (cavStepSize x : ℝ) * (η / 16 + err)) →
        (l.map fun x ↦ ∑ m ∈ Finset.range (cavStepSize x), g (x, m)).sum ≤
          (l.map fun x ↦
            ((∫ q, Real.log (truncPartition (x + cavStepSize x) M β h q)
                ∂truncCouplingMeasure (x + cavStepSize x) M) -
              (∫ q, Real.log (truncPartition x M β h q) ∂truncCouplingMeasure x M)) +
              (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        exact add_le_add (hl a List.mem_cons_self)
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact hgen blk hsum_blk
  let S_k (k : ℕ) : ℝ := ∫ q, Real.log (truncPartition k M β h q) ∂truncCouplingMeasure k M
  have hrhs_split :
      (blk.map fun x ↦
        (S_k (x + cavStepSize x) - S_k x) + (cavStepSize x : ℝ) * (η / 16 + err)).sum =
        (S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err) := by
    have htel := mixedCavBlocks_sum_telescope S_k N_s T
    have hmap_add : ∀ l : List ℕ,
        (l.map fun x ↦ (S_k (x + cavStepSize x) - S_k x) +
            (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (l.map fun x ↦ S_k (x + cavStepSize x) - S_k x).sum +
            (l.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum := by
      intro l; induction l with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlen : (pairs.length : ℝ) = (blk.map fun x ↦ (cavStepSize x : ℝ)).sum := by
      dsimp only [pairs]; rw [mixedCavPairs_length_eq]
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    have hmul :
        (blk.map fun x ↦ (cavStepSize x : ℝ) * (η / 16 + err)).sum =
          (blk.map fun x ↦ (cavStepSize x : ℝ)).sum * (η / 16 + err) := by
      induction blk with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap_add blk, hmul, ← hlen]
    change _ = (S_k (mixedCavEnd N_s blk) - S_k N_s) + _
    rw [htel]
  have hlen_eq : (pairs.length : ℝ) = (k₁ : ℝ) - (N_s : ℝ) := by
    have hlenN : pairs.length = k₁ - N_s := by
      dsimp only [pairs]
      rw [mixedCavPairs_length_eq, hspec.2.2.2.2]
    rw [hlenN, Nat.cast_sub hspec.1]
  have hS_T := abs_integral_log_truncPartition_sub_le M β h k₁ T hspec.2.1
  have hS_0 := abs_integral_log_truncPartition_le N_s M β h
  have hT_pos : 1 ≤ T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_k₁ : (T - k₁ : ℕ) ≤ cavStepSize T := hspec.2.2.1.le
  have hS_T' : |S_k k₁ - S_k T| ≤ (cavStepSize T : ℝ) * C_fe := by
    rw [abs_sub_comm]
    exact hS_T.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT_k₁) hC_fe)
  let F_T : ℝ := pSpinFreeEnergy
    (Measure.infinitePi fun _ : PSpinCouplingIndex T ↦ gaussianReal 0 1)
    (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h
  have hF_abs : |F_T| ≤ C_fe := abs_pSpinFreeEnergy_trunc_le hT_pos M β h
  have hS_eq : S_k T = (T : ℝ) * F_T := integral_trunc_log_partition_eq hT_pos M β h
  have hden_ge : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) ≤
      (k₁ : ℝ) - (N_s : ℝ) := by
    have hsub : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
    rw [Nat.cast_sub hspec.2.1] at hsub
    have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
        (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      field_simp [hT_posR.ne']
    linarith
  have hdiff_free : (S_k k₁ - S_k N_s) / (pairs.length : ℝ) - F_T ≤ η / 16 := by
    rw [hlen_eq]
    let den : ℝ := (k₁ : ℝ) - (N_s : ℝ)
    have hden_ne : den ≠ 0 := hk₁_sub_pos.ne'
    have hid : (S_k k₁ - S_k N_s) / den - F_T =
        ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * F_T) / den := by
      field_simp [hden_ne]
      rw [hS_eq]
      ring
    rw [hid]
    have hsub_le : ((T : ℝ) - (k₁ : ℝ)) ≤ (cavStepSize T : ℝ) := by
      have h1 : ((T - k₁ : ℕ) : ℝ) ≤ (cavStepSize T : ℝ) := by exact_mod_cast hT_k₁
      rwa [Nat.cast_sub hspec.2.1] at h1
    have hnum_le : (S_k k₁ - S_k T) - S_k N_s +
        ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * F_T ≤
        2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
      have h1 := (abs_le.mp hS_T').2
      have h2 := (abs_le.mp hS_0).1
      have h3 : ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * F_T ≤
          ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe := by
        have hn1 : 0 ≤ (N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ)) := by
          have : (k₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hspec.2.1
          linarith [Nat.cast_nonneg (α := ℝ) N_s]
        calc ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * F_T
            ≤ ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * C_fe :=
              mul_le_mul_of_nonneg_left (abs_le.mp hF_abs).2 hn1
          _ ≤ ((N_s : ℝ) + (cavStepSize T : ℝ)) * C_fe :=
              mul_le_mul_of_nonneg_right (by linarith) hC_fe
      linarith
    have hden_pos : 0 < (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have hdiv : (T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
          (T : ℝ) - ((N_s : ℝ) + (cavStepSize T : ℝ)) := by
        field_simp [hT_posR.ne']
      rw [hdiv]
      have hltR : (N_s : ℝ) + (cavStepSize T : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hNs_le
      linarith
    have hfrac_le :
        (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den ≤
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := by
      have heq_rhs :
          2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) =
            (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) /
              ((T : ℝ) * (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ))) := by
        field_simp [hT_posR.ne']
      rw [heq_rhs]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    calc ((S_k k₁ - S_k T) - S_k N_s + ((N_s : ℝ) + ((T : ℝ) - (k₁ : ℝ))) * F_T) / den
        ≤ (2 * C_fe * ((N_s : ℝ) + (cavStepSize T : ℝ))) / den :=
          div_le_div_of_nonneg_right hnum_le hk₁_sub_pos.le
      _ ≤ 2 * C_fe * (((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) /
            (1 - ((N_s : ℝ) + (cavStepSize T : ℝ)) / (T : ℝ)) := hfrac_le
      _ ≤ η / 16 := hfe_err.le
  change (∫ μ, F_cav μ ∂(mixedEmpLaw M β h hp : Measure (ProbabilityMeasure OverlapArray))) ≤ _
  rw [integral_mixedEmpLaw M β h hp F_cav]
  change (pairs.length : ℝ)⁻¹ * ∑ j : Fin pairs.length, g pairs[j] ≤ _
  rw [hsum_list]
  have htot := hlist_le.trans_eq hrhs_split
  have hp_posR : (0 : ℝ) < (pairs.length : ℝ) := Nat.cast_pos.mpr hp
  calc (pairs.length : ℝ)⁻¹ * _
      ≤ (pairs.length : ℝ)⁻¹ *
          ((S_k k₁ - S_k N_s) + (pairs.length : ℝ) * (η / 16 + err)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hp_posR.le)
    _ = (S_k k₁ - S_k N_s) / (pairs.length : ℝ) + (η / 16 + err) := by
        field_simp [hp_posR.ne']
    _ ≤ (F_T + η / 16) + (η / 16 + err) := by linarith
    _ ≤ (parisiVariationalInf (pSpinTruncWeights M β) h - η) + η / 16 + η / 16 + η / 4 := by
        linarith [hF_le, herr_lt]
    _ = parisiVariationalInf (pSpinTruncWeights M β) h - (5 / 8) * η := by ring

/-- **Truncated Mixed $p$-Spin Parisi Formula**: for any finite truncation `M : ℕ`, any weight
sequence `β : ℕ → ℝ`, and external field `h : ℝ`, the canonical finite-volume truncated free energy
converges to `parisiVariationalInf (pSpinTruncWeights M β) h`. -/
theorem tendsto_pSpinFreeEnergy_trunc_parisiVariationalInf (M : ℕ) (β : ℕ → ℝ) (h : ℝ) :
    Tendsto (fun N : ℕ ↦ pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h)
      atTop (𝓝 (parisiVariationalInf (pSpinTruncWeights M β) h)) := by
  by_contra hnot
  obtain ⟨η, N_seq, hη, hmono_N, hN_spec⟩ :=
    exists_seq_truncFreeEnergy_lt_of_not_tendsto M β h hnot
  obtain ⟨L, hL, htail⟩ := tail_bound_L_mixed M β h η hη
  let εz : ℝ := η / 16
  let εy : ℝ := η / 16
  obtain ⟨Pz, Py, hPz, hPy⟩ := exists_cavityPoly_approx h L (by positivity : 0 < εz)
    (by positivity : 0 < εy)
  let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
  let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
  let ξ2 := pSpinCovSecondDeriv (pSpinTruncWeights M β) 1
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
    8 * Real.exp (-L / 2 + 9 / 2 * vY)
  have herr_lt : err < η / 4 := by dsimp only [err, εz, εy]; linarith
  let C_fe : ℝ := Real.log (2 * Real.cosh h) + 3 * vZ
  have herr_blk_lim :
      Tendsto (fun x : ℕ ↦
        2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
          4 * ξ2 * ((cavStepSize x : ℝ) / (x : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul tendsto_pertScale_sq_div_cavStepSize).add
      (tendsto_const_nhds.mul tendsto_cavStepSize_div_atTop))
  have hev_blk : ∀ᶠ x : ℕ in atTop,
      2 / 3 * ((pertScale x) ^ 2 / (cavStepSize x : ℝ)) +
        4 * ξ2 * ((cavStepSize x : ℝ) / (x : ℝ)) < η / 16 :=
    (tendsto_order.1 herr_blk_lim).2 (η / 16) (by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 1).and (eventually_one_le_cavStepSize.and hev_blk))
  let N_start (s : ℕ) : ℕ := max N₁ (Nat.sqrt (N_seq s))
  have hN_start_atTop : Tendsto N_start atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨s₀, hs₀⟩ := tendsto_atTop_atTop.mp
        (tendsto_natSqrt_atTop.comp hmono_N.tendsto_atTop) B
      exact ⟨s₀, fun s hs ↦ le_trans (hs₀ s hs) (le_max_right _ _)⟩
  have hratio_zero :
      Tendsto (fun s : ℕ ↦
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) atTop (𝓝 0) := by
    have hNseq_atTop : Tendsto N_seq atTop atTop := hmono_N.tendsto_atTop
    have h1 : Tendsto (fun s : ℕ ↦
        ((N₁ : ℝ) / (N_seq s : ℝ)) + ((Nat.sqrt (N_seq s) : ℝ) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hNseq_atTop)).add
        (tendsto_natSqrt_div_atTop.comp hNseq_atTop)
    have h2 : Tendsto (fun s : ℕ ↦ (cavStepSize (N_seq s) : ℝ) / (N_seq s : ℝ))
        atTop (𝓝 0) := tendsto_cavStepSize_div_atTop.comp hNseq_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (.of_forall fun s ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hNs : 1 ≤ N_seq s := le_trans hs (hmono_N.id_le s)
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := Nat.cast_pos.mpr hNs
    have hmax : (N_start s : ℝ) ≤ (N₁ : ℝ) + (Nat.sqrt (N_seq s) : ℝ) := by
      dsimp only [N_start]
      exact_mod_cast Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmax hNs_pos.le
  have hfe_err_lim :
      Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by
    have hnum : Tendsto (fun s : ℕ ↦
        2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hratio_zero
    have hden : Tendsto (fun s : ℕ ↦
        1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hratio_zero
    have hdiv : Tendsto (fun s : ℕ ↦
        (2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ))) /
          (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)))
        atTop (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
    rwa [zero_div] at hdiv
  have hev_start_le :
      ∀ᶠ s : ℕ in atTop, N_start s + cavStepSize (N_seq s) + 1 ≤ N_seq s := by
    have hr_lt : ∀ᶠ s : ℕ in atTop,
        ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ) < 1 / 2 :=
      (tendsto_order.1 hratio_zero).2 (1 / 2) (by norm_num)
    refine (hr_lt.and (hmono_N.tendsto_atTop.eventually_ge_atTop 4)).mono fun s ⟨hr, hN4⟩ ↦ ?_
    have hNs_pos : (0 : ℝ) < (N_seq s : ℝ) := by positivity
    rw [div_lt_iff₀ hNs_pos] at hr
    have hleR : (N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ) + 1 ≤ (N_seq s : ℝ) := by
      have hN4' : (4 : ℝ) ≤ (N_seq s : ℝ) := by exact_mod_cast hN4
      linarith
    exact_mod_cast hleR
  have hev_fe_err : ∀ᶠ s : ℕ in atTop,
      2 * C_fe * (((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) /
        (1 - ((N_start s : ℝ) + (cavStepSize (N_seq s) : ℝ)) / (N_seq s : ℝ)) < η / 16 :=
    (tendsto_order.1 hfe_err_lim).2 (η / 16) (by positivity)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hev_start_le.and hev_fe_err)
  let pairsAt (s : ℕ) : List (ℕ × ℕ) :=
    mixedCavPairs (mixedCavBlocks (N_start (s + s₀)) (N_seq (s + s₀)))
  have hp_pos (s : ℕ) : 0 < (pairsAt s).length := by
    let t := s + s₀
    have ht_spec := hs₀ t (Nat.le_add_left s₀ s)
    have hpos : ∀ j ≥ N_start t, 1 ≤ cavStepSize j := fun j hj ↦
      (hN₁ j (le_trans (le_max_left _ _) hj)).2.1
    have hspec := mixedCavBlocks_spec (by omega : N_start t ≤ N_seq t) hpos
    rw [mixedCavPairs_length_eq, hspec.2.2.2.2]
    omega
  let Λs (s : ℕ) : ProbabilityMeasure (ProbabilityMeasure OverlapArray) :=
    mixedEmpLaw M β h (hp_pos s)
  obtain ⟨Λ_lim, -, φ, hφ_mono, hΛ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact
      (Set.univ : Set (ProbabilityMeasure (ProbabilityMeasure OverlapArray))))
      (fun s ↦ Set.mem_univ (Λs s))
  let F_cav : C(ProbabilityMeasure OverlapArray, ℝ) :=
    ⟨fun μ ↦ ∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (mixedCavityPolyMap M β h L Pz Py)⟩
  let F_cav_b : ProbabilityMeasure OverlapArray →ᵇ ℝ := mkOfCompact F_cav
  have hΛs_bound (s : ℕ) :
      (∫ μ, F_cav μ ∂(Λs s : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiVariationalInf (pSpinTruncWeights M β) h - (5 / 8) * η := by
    let t := s + s₀
    have ht := hs₀ t (Nat.le_add_left s₀ s)
    exact mixedEmpLaw_cavityPolyMap_le M β hL hPz hPy ht.1 (hN_spec t).2 hN₁ (le_max_left _ _)
      ht.2 herr_lt (hp_pos s)
  have hΛ_lim_le :
      (∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))) ≤
        parisiVariationalInf (pSpinTruncWeights M β) h - (5 / 8) * η := by
    have hF_lim :
        Tendsto
          (fun k ↦ ∫ μ, F_cav_b μ ∂(Λs (φ k) : Measure (ProbabilityMeasure OverlapArray)))
          atTop
          (𝓝 (∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_lim) F_cav_b
    exact le_of_tendsto hF_lim (.of_forall fun k ↦ hΛs_bound (φ k))
  have hae_exch : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      IsWeaklyExchangeable μ :=
    ae_isWeaklyExchangeable_of_tendsto hΛ_lim fun k ↦
      ae_isWeaklyExchangeable_mixedEmpLaw M β h (hp_pos (φ k))
  have hae_psd : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) psdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_psdOverlapCone fun k ↦
      mixedEmpLaw_set_eq_one M β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_psdOverlapCone).measurableSet
        fun j u ↦ (isReplicaOverlapLaw_iff.mp
          (isReplicaOverlapLaw_mixedExtOverlapLawAt
            (pairsAt (φ k))[j].1 (pairsAt (φ k))[j].2 M _ h u)).2
  have hmem_spec :
      ∀ s (p : ℕ × ℕ), p ∈ pairsAt s →
        1 ≤ p.1 ∧ N_start (s + s₀) ≤ p.1 ∧ p.2 ≤ p.1 := by
    intro s p hp_mem
    obtain ⟨hx, hm⟩ := mem_mixedCavPairs_iff.mp hp_mem
    have ht := hs₀ (s + s₀) (Nat.le_add_left s₀ s)
    have hpos : ∀ q ≥ N_start (s + s₀), 1 ≤ cavStepSize q := fun q hq ↦
      (hN₁ q (le_trans (le_max_left _ _) hq)).2.1
    have hp1 : N_start (s + s₀) ≤ p.1 :=
      ((mixedCavBlocks_spec (by omega) hpos).2.2.2.1 _ hx).1
    have hN1_le : 1 ≤ p.1 := (hN₁ p.1 (le_trans (le_max_left _ _) hp1)).1
    exact ⟨hN1_le, hp1, hm.le.trans (cavStepSize_le _)⟩
  have hae_unit : ∀ᵐ (μ : ProbabilityMeasure OverlapArray)
      ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    ae_measure_closed_eq_one_of_tendsto hΛ_lim isClosed_unitPsdOverlapCone fun k ↦
      mixedEmpLaw_set_eq_one M β h (hp_pos (φ k))
        (isClosed_prob_eq_one_of_isClosed isClosed_unitPsdOverlapCone).measurableSet
        fun j u ↦ mixedExtOverlapLawAt_unitPsdOverlapCone_eq_one
          (hmem_spec (φ k) _ (List.getElem_mem j.2)).1
          (pairsAt (φ k))[j].2 M _ h u
  have hN_start_shift : Tendsto (fun s ↦ N_start (s + s₀)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hN_start_atTop B
      exact ⟨t₀, fun s hs ↦ ht₀ _ (le_trans hs (Nat.le_add_right s s₀))⟩
  have hae_gg : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      SatisfiesGhirlandaGuerra μ :=
    ae_satisfiesGhirlandaGuerra_of_tendsto hΛ_lim fun n hn Ψ f ↦
      tendsto_mixedEmpLaw_ghirlandaGuerra M β h hp_pos hφ_mono hN_start_shift hmem_spec hn Ψ f
  have hae_lower : ∀ᵐ μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)),
      parisiVariationalInf (pSpinTruncWeights M β) h - err ≤ F_cav μ := by
    filter_upwards [hae_exch, hae_psd, hae_unit, hae_gg] with μ hexch hpsd hunit hgg
    have hlow := parisiVariationalInf_le_integral_mixedCavityPolyMap_add M β h hL hPz hPy
      (isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩) hunit hgg
    change parisiVariationalInf (pSpinTruncWeights M β) h ≤ F_cav μ + err at hlow
    linarith
  have hbot_le : parisiVariationalInf (pSpinTruncWeights M β) h - err ≤
      ∫ μ, F_cav μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray)) := by
    change _ ≤ ∫ μ, F_cav_b μ ∂(Λ_lim : Measure (ProbabilityMeasure OverlapArray))
    have hmono := integral_mono_ae (integrable_const _) (F_cav_b.integrable _) hae_lower
    simpa [integral_const, probReal_univ] using hmono
  linarith

end MixedTruncParisiProof

section MixedParisiConvergence

/-- **Uniform-in-disorder Mixed $p$-Spin Parisi Free-Energy Convergence**: for any admissible
weight sequence `β`, external field `h : ℝ`, and `ε > 0`, for all sufficiently large `N` and any
standard Gaussian disorder `(Ω, P, g)`,
`|pSpinFreeEnergy P β g h - parisiVariationalInf β h| < ε`. -/
theorem tendsto_pSpinFreeEnergy_parisiVariationalInf.{u} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) (g : PSpinCouplingIndex N → Ω → ℝ),
      IsStandardGaussianDisorder P g →
      |pSpinFreeEnergy P β g h - parisiVariationalInf β h| < ε := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_parisiVariationalInf_trunc hβ h)
    (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_pSpinCovSeries_pSpinTruncWeights hβ (by norm_num : |(1 : ℝ)| ≤ 1))
    (ε / 3) (by positivity)
  let M : ℕ := max M₁ M₂
  have hpar_M : |parisiVariationalInf (pSpinTruncWeights M β) h -
      parisiVariationalInf β h| < ε / 3 := by
    simpa [Real.dist_eq] using hM₁ M (le_max_left M₁ M₂)
  have hcov_M : (1 / 2 : ℝ) * (pSpinCovSeries β 1 -
      pSpinCovSeries (pSpinTruncWeights M β) 1) < ε / 3 := by
    have hd := hM₂ M (le_max_right M₁ M₂)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_pSpinFreeEnergy_trunc_parisiVariationalInf M β h) (ε / 3) (by positivity)
  refine ⟨max N₁ 1, le_max_right N₁ 1, fun N hN Ω _ P g hdis ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_geN1 : N₁ ≤ N := (le_max_left N₁ 1).trans hN
  have htrunc := pSpinFreeEnergy_sub_trunc_le hN_ge1 hβ hdis h M
  have hFE_eq : pSpinFreeEnergy P (pSpinTruncWeights M β) g h =
      pSpinFreeEnergy
        (Measure.infinitePi fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h :=
    pSpinFreeEnergy_eq_infinitePi (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis h
  have hN_trunc :
      |pSpinFreeEnergy P (pSpinTruncWeights M β) g h -
        parisiVariationalInf (pSpinTruncWeights M β) h| < ε / 3 := by
    rw [hFE_eq]
    simpa [Real.dist_eq] using hN₁ N hN_geN1
  have hdiff_FE :
      |pSpinFreeEnergy P β g h - pSpinFreeEnergy P (pSpinTruncWeights M β) g h| < ε / 3 := by
    rw [abs_of_nonneg (sub_nonneg.mpr htrunc.1)]
    exact htrunc.2.trans_lt hcov_M
  calc |pSpinFreeEnergy P β g h - parisiVariationalInf β h|
      ≤ |pSpinFreeEnergy P β g h - pSpinFreeEnergy P (pSpinTruncWeights M β) g h| +
          (|pSpinFreeEnergy P (pSpinTruncWeights M β) g h -
            parisiVariationalInf (pSpinTruncWeights M β) h| +
          |parisiVariationalInf (pSpinTruncWeights M β) h -
            parisiVariationalInf β h|) := by
        calc |pSpinFreeEnergy P β g h - parisiVariationalInf β h|
            = |(pSpinFreeEnergy P β g h - pSpinFreeEnergy P (pSpinTruncWeights M β) g h) +
                ((pSpinFreeEnergy P (pSpinTruncWeights M β) g h -
                  parisiVariationalInf (pSpinTruncWeights M β) h) +
                (parisiVariationalInf (pSpinTruncWeights M β) h -
                  parisiVariationalInf β h))| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hdiff_FE (add_lt_add hN_trunc hpar_M)
    _ = ε := by ring

/-- Sequence version of `tendsto_pSpinFreeEnergy_parisiVariationalInf` across arbitrary
standard Gaussian disorder realizations. -/
theorem tendsto_pSpinFreeEnergy_seq_parisiVariationalInf.{u} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ)
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hg : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    Tendsto (fun N : ℕ ↦ pSpinFreeEnergy (P N) β (g N) h)
      atTop (𝓝 (parisiVariationalInf β h)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀1, hN₀⟩ := tendsto_pSpinFreeEnergy_parisiVariationalInf.{u} hβ h ε hε
  exact ⟨N₀, fun N hN ↦ by
    simpa [Real.dist_eq] using hN₀ N hN (P N) (g N) (hg N (le_trans hN₀1 hN))⟩

end MixedParisiConvergence

end ProbabilityTheory
