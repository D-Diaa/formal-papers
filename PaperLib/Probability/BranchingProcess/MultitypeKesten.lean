module

public import PaperLib.Probability.BranchingProcess.MultitypeTree
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

/-!
# Multitype Kesten Infinite Tree Measure and Conditioned BGW Laws

Size-biased multitype branching distributions, the canonical infinite multitype Kesten tree
measure on `MultitypePlaneTree ι`, and conditioned multitype Bienaymé–Galton–Watson tree
measures (proved entirely under standard Lean axioms):

1. **Normalized Perron right eigenvector and Kesten size-biased laws**:
   `ProbabilityTheory.multitypeRightPerronVec` with positivity, normalization, eigenvalue, and
   uniqueness lemmas; `ProbabilityTheory.kestenBiasedOffspring` and joint spine step distribution
   `ProbabilityTheory.kestenSpineStepPMF` with marginalization and scale-invariance identities.
2. **Canonical multitype Kesten tree measure**: Markov chain transition kernel
   `ProbabilityTheory.kestenSpineStepKernel` and path law `ProbabilityTheory.kestenSpineLaw` via
   `TauCeti.Probability.markovChainLaw` (`ProbabilityTheory.Kernel.trajMeasure`), recursive vertex
   realization `ProbabilityTheory.evalKestenLabel` and `ProbabilityTheory.buildKestenTree`,
   pushforward tree measure `ProbabilityTheory.kestenTreeMeasure` on `MultitypePlaneTree ι` with
   `IsProbabilityMeasure`, almost-sure infinity `ProbabilityTheory.kestenTreeMeasure_ae_infinite`,
   exact radius-$R$ ball law `ProbabilityTheory.kestenTreeMeasure_truncTree_eq`, and root
   non-extinction `ProbabilityTheory.kestenTreeMeasure_radius_one_nil`.
3. **Conditioned multitype BGW measures and local tree convergence**:
   `ProbabilityTheory.conditionedMultitypeBGWMeasure`,
   `ProbabilityTheory.isProbabilityMeasure_conditionedMultitypeBGWMeasure`, and
   `ProbabilityTheory.TendstoLocalTree`.

## Main declarations

- `ProbabilityTheory.multitypeRightPerronVec`, `ProbabilityTheory.multitypeRightPerronVec_pos`,
  `ProbabilityTheory.multitypeRightPerronVec_pos_of_isCritical`,
  `ProbabilityTheory.sum_multitypeRightPerronVec_eq_one`,
  `ProbabilityTheory.multitypeMeanMatrix_mulVec_multitypeRightPerronVec`,
  `ProbabilityTheory.multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical`,
  `ProbabilityTheory.eq_smul_multitypeRightPerronVec_of_pos`,
  `ProbabilityTheory.eq_multitypeRightPerronVec_of_pos_of_sum_eq_one`.
- `ProbabilityTheory.kestenBiasedOffspring`, `ProbabilityTheory.kestenBiasedOffspring_apply`,
  `ProbabilityTheory.kestenBiasedOffspring_nil`,
  `ProbabilityTheory.kestenBiasedOffspring_eq_of_smul`,
  `ProbabilityTheory.kestenSpineStepPMF`, `ProbabilityTheory.kestenSpineStepPMF_apply`,
  `ProbabilityTheory.kestenSpineStepPMF_eq_zero_of_length_le`,
  `ProbabilityTheory.kestenSpineStepPMF_map_fst`,
  `ProbabilityTheory.kestenSpineStepPMF_eq_of_smul`.
- `ProbabilityTheory.kestenSpineStepKernel`, `ProbabilityTheory.kestenSpineLaw`,
  `ProbabilityTheory.evalKestenLabel`, `ProbabilityTheory.buildKestenTree`,
  `ProbabilityTheory.measurable_buildKestenTree`, `ProbabilityTheory.kestenTreeMeasure`,
  `ProbabilityTheory.kestenTreeMeasure_ae_infinite`,
  `ProbabilityTheory.kestenTreeMeasure_truncTree_eq`,
  `ProbabilityTheory.kestenTreeMeasure_radius_one_nil`.
- `ProbabilityTheory.conditionedMultitypeBGWMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_conditionedMultitypeBGWMeasure`,
  `ProbabilityTheory.TendstoLocalTree`, `ProbabilityTheory.TendstoLocalTree.tendsto_ball`,
  `ProbabilityTheory.TendstoLocalTree.tendsto_real_ball`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Normalized Perron right eigenvector and Kesten size-biased offspring laws -/

section PerronAndSizeBias

private lemma exists_normalized_right_perron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hne : Nonempty ι) {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ (∑ i : ι, r i = 1) ∧
      multitypeMeanMatrix ζ *ᵥ r = (Matrix.perronRoot (multitypeMeanMatrix ζ)) • r := by
  have hM : (multitypeMeanMatrix ζ).IsIrreducible :=
    hirr.isIrreducible_multitypeMeanMatrix hsum
  obtain ⟨ρ, hρ, v, hv, hMv⟩ := hM.exists_mulVec_eq_smul
  have hρ_eq : Matrix.perronRoot (multitypeMeanMatrix ζ) = ρ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hρ.le hv hMv
  set S : ℝ := ∑ i : ι, v i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  refine ⟨S⁻¹ • v, fun i ↦ mul_pos (inv_pos.mpr hS_pos) (hv i), ?_, ?_⟩
  · simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
  · rw [Matrix.mulVec_smul, hMv, smul_comm, ← hρ_eq]

/-- Canonical normalized strictly positive right eigenvector $r : \iota \to \mathbb{R}$ of
`multitypeMeanMatrix ζ` satisfying $\sum_{i \in \iota} r_i = 1$ and $M r = \rho(M) r$ when $\iota$
is nonempty, $\zeta$ is irreducible, and every entry of $M(\zeta)$ has finite first moment (and $0$
otherwise). -/
noncomputable def multitypeRightPerronVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) : ι → ℝ := by
  classical
  exact if h : Nonempty ι ∧ IsIrreducibleMultitype ζ ∧
      (∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) then
    Classical.choose (exists_normalized_right_perron h.1 h.2.1 h.2.2)
  else 0

private lemma multitypeRightPerronVec_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hne : Nonempty ι) {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    (∀ i, 0 < multitypeRightPerronVec ζ i) ∧ (∑ i : ι, multitypeRightPerronVec ζ i = 1) ∧
      multitypeMeanMatrix ζ *ᵥ multitypeRightPerronVec ζ =
        (Matrix.perronRoot (multitypeMeanMatrix ζ)) • multitypeRightPerronVec ζ := by
  classical
  have h : Nonempty ι ∧ IsIrreducibleMultitype ζ ∧
      (∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) := ⟨hne, hirr, hsum⟩
  rw [multitypeRightPerronVec, dite_eq_left h]
  exact Classical.choose_spec (exists_normalized_right_perron h.1 h.2.1 h.2.2)

/-- Positivity of every entry of `multitypeRightPerronVec ζ` under irreducibility and finite first
moments. -/
theorem multitypeRightPerronVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) (i : ι) :
    0 < multitypeRightPerronVec ζ i := (multitypeRightPerronVec_spec ⟨i⟩ hirr hsum).1 i

/-- Positivity of every entry of `multitypeRightPerronVec ζ` in the critical irreducible case. -/
theorem multitypeRightPerronVec_pos_of_isCritical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i : ι) : 0 < multitypeRightPerronVec ζ i :=
  multitypeRightPerronVec_pos hirr ((isCriticalMultitype_iff ζ).mp hcrit).1 i

/-- Normalization $\sum_{i \in \iota} r_i = 1$ of `multitypeRightPerronVec ζ`. -/
theorem sum_multitypeRightPerronVec_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    ∑ i : ι, multitypeRightPerronVec ζ i = 1 :=
  (multitypeRightPerronVec_spec inferInstance hirr hsum).2.1

/-- Perron right-eigenvector equation $M r = \rho(M) r$ for `multitypeRightPerronVec ζ`. -/
theorem multitypeMeanMatrix_mulVec_multitypeRightPerronVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal) :
    multitypeMeanMatrix ζ *ᵥ multitypeRightPerronVec ζ =
      (Matrix.perronRoot (multitypeMeanMatrix ζ)) • multitypeRightPerronVec ζ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact funext isEmptyElim
  | inr hne => exact (multitypeRightPerronVec_spec hne hirr hsum).2.2

/-- In the critical irreducible case, `multitypeRightPerronVec ζ` is fixed by
`multitypeMeanMatrix ζ`. -/
theorem multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ζ : ι → PMF (List ι)}
    (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ) :
    multitypeMeanMatrix ζ *ᵥ multitypeRightPerronVec ζ = multitypeRightPerronVec ζ := by
  rw [multitypeMeanMatrix_mulVec_multitypeRightPerronVec hirr
      ((isCriticalMultitype_iff ζ).mp hcrit).1,
    ((isCriticalMultitype_iff ζ).mp hcrit).2, one_smul]

/-- Uniqueness up to positive scaling of any strictly positive right eigenvector of an irreducible
multitype offspring mean matrix with finite first moments. -/
theorem eq_smul_multitypeRightPerronVec_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {μ : ℝ} (hMv : multitypeMeanMatrix ζ *ᵥ v = μ • v) :
    ∃ c : ℝ, 0 < c ∧ v = c • multitypeRightPerronVec ζ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, one_pos, funext isEmptyElim⟩
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    have hM : (multitypeMeanMatrix ζ).IsIrreducible := hirr.isIrreducible_multitypeMeanMatrix hsum
    exact hM.exists_pos_eq_smul_of_mulVec_eq_smul (multitypeRightPerronVec_pos hirr hsum)
      (multitypeMeanMatrix_mulVec_multitypeRightPerronVec hirr hsum) (fun i ↦ (hv i).le)
      (fun h ↦ (hv i₀).ne' (congrFun h i₀)) hMv

/-- Normalized uniqueness: any strictly positive right eigenvector summing to $1$ equals
`multitypeRightPerronVec ζ`. -/
theorem eq_multitypeRightPerronVec_of_pos_of_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ζ : ι → PMF (List ι)} (hirr : IsIrreducibleMultitype ζ)
    (hsum_m : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hsum : ∑ i : ι, v i = 1) {μ : ℝ}
    (hMv : multitypeMeanMatrix ζ *ᵥ v = μ • v) : v = multitypeRightPerronVec ζ := by
  obtain ⟨c, _, rfl⟩ := eq_smul_multitypeRightPerronVec_of_pos hirr hsum_m hv hMv
  have hc1 : c = 1 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_multitypeRightPerronVec_eq_one hirr hsum_m, mul_one] at hsum; exact hsum
  rw [hc1, one_smul]

private lemma sum_map_list_eq_sum_count_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : List ι) (r : ι → ℝ) : (w.map r).sum = ∑ l : ι, (w.count l : ℝ) * r l := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    have hsplit : ∑ l : ι, ((u.count l + (if a = l then 1 else 0) : ℕ) : ℝ) * r l =
        (∑ l : ι, (u.count l : ℝ) * r l) + ∑ l : ι, (if a = l then (1 : ℝ) else 0) * r l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by push_cast; split_ifs <;> ring
    rw [hsplit]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring

private lemma hasSum_kestenBiasedOffspring {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) :
    HasSum (fun w : List ι ↦ ENNReal.ofReal ((r j)⁻¹ * (w.map r).sum * (ζ j w).toReal)) 1 := by
  have hreal : HasSum (fun w : List ι ↦ (r j)⁻¹ * (w.map r).sum * (ζ j w).toReal) 1 := by
    have hsum_l (l : ι) : HasSum (fun w : List ι ↦
        ((r j)⁻¹ * r l) * ((w.count l : ℝ) * (ζ j w).toReal))
        (((r j)⁻¹ * r l) * multitypeMeanMatrix ζ j l) := by
      simpa only [multitypeMeanMatrix_apply] using ((hsum j l).hasSum).mul_left ((r j)⁻¹ * r l)
    have htotal := hasSum_sum fun l (_ : l ∈ (Finset.univ : Finset ι)) ↦ hsum_l l
    have hfun : (fun w : List ι ↦ ∑ l : ι, ((r j)⁻¹ * r l) * ((w.count l : ℝ) * (ζ j w).toReal)) =
        fun w : List ι ↦ (r j)⁻¹ * (w.map r).sum * (ζ j w).toReal := funext fun w ↦ by
      rw [sum_map_list_eq_sum_count_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hval : ∑ l : ι, ((r j)⁻¹ * r l) * multitypeMeanMatrix ζ j l = 1 := by
      have hrow : ∑ l : ι, multitypeMeanMatrix ζ j l * r l = r j := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hMr j
      calc ∑ l : ι, ((r j)⁻¹ * r l) * multitypeMeanMatrix ζ j l
          = (r j)⁻¹ * ∑ l : ι, multitypeMeanMatrix ζ j l * r l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 1 := by rw [hrow]; exact inv_mul_cancel₀ (hr j).ne'
    rwa [hfun, hval] at htotal
  have hnn (w : List ι) : 0 ≤ (r j)⁻¹ * (w.map r).sum * (ζ j w).toReal :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr j).le)
      (List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact (hr l).le)) ENNReal.toReal_nonneg
  have hnnreal : HasSum (fun w : List ι ↦
      Real.toNNReal ((r j)⁻¹ * (w.map r).sum * (ζ j w).toReal)) 1 := by
    rw [← NNReal.hasSum_coe, NNReal.coe_one]
    exact hreal.congr_fun fun w ↦ Real.coe_toNNReal _ (hnn w)
  rw [← ENNReal.hasSum_coe, ENNReal.coe_one] at hnnreal
  exact hnnreal

/-- Size-biased multitype offspring distribution $\widehat{\zeta}^{(j)}(w) =
r_j^{-1} (\sum_{x \in w} r_x) \zeta^{(j)}(w)$ on `List ι`. -/
noncomputable def kestenBiasedOffspring {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) : PMF (List ι) :=
  ⟨fun w ↦ ENNReal.ofReal ((r j)⁻¹ * (w.map r).sum * (ζ j w).toReal),
    hasSum_kestenBiasedOffspring ζ r hr hsum hMr j⟩

@[simp, grind =]
theorem kestenBiasedOffspring_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) (w : List ι) :
    kestenBiasedOffspring ζ r hr hsum hMr j w =
      ENNReal.ofReal ((r j)⁻¹ * (w.map r).sum * (ζ j w).toReal) := by rfl

@[simp high, grind =]
theorem kestenBiasedOffspring_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) :
    kestenBiasedOffspring ζ r hr hsum hMr j [] = 0 := by
  simp [kestenBiasedOffspring_apply]

/-- Scaling $r$ by $c > 0$ leaves `kestenBiasedOffspring` invariant. -/
theorem kestenBiasedOffspring_eq_of_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) {c : ℝ} (hc : 0 < c)
    (hr' : ∀ i, 0 < (c • r) i) (hMr' : multitypeMeanMatrix ζ *ᵥ (c • r) = c • r) :
    kestenBiasedOffspring ζ (c • r) hr' hsum hMr' j =
      kestenBiasedOffspring ζ r hr hsum hMr j := by
  ext w; simp only [kestenBiasedOffspring_apply]
  have hmap : (w.map (c • r)).sum = c * (w.map r).sum := by
    induction w with
    | nil => simp
    | cons a u ih => simp [ih, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmap, Pi.smul_apply, smul_eq_mul]; congr 1; field_simp [hc.ne', (hr j).ne']

private lemma sum_range_getElem_eq_sum_map {α : Type*} (w : List α) (r : α → ℝ) :
    (∑ k ∈ Finset.range w.length, if hk : k < w.length then r w[k] else 0) = (w.map r).sum := by
  have h1 : (∑ k ∈ Finset.range w.length, if hk : k < w.length then r w[k] else 0) =
      ∑ k : Fin w.length, r w[k.1] := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < w.length then r w[k] else 0) w.length]
    exact Finset.sum_congr rfl fun k _ ↦ dite_eq_left k.2
  rw [h1, ← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma sum_kestenSpineStep_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) (w : List ι) :
    (∑' k : ℕ, if hk : k < w.length then
        ENNReal.ofReal ((r j)⁻¹ * r w[k] * (ζ j w).toReal) else 0) =
      kestenBiasedOffspring ζ r hr hsum hMr j w := by
  rw [tsum_eq_sum (s := Finset.range w.length) fun k hk ↦ by simp [Finset.mem_range.not.mp hk]]
  have hsplit : ∀ k ∈ Finset.range w.length,
      (if hk : k < w.length then ENNReal.ofReal ((r j)⁻¹ * r w[k] * (ζ j w).toReal) else 0) =
        ENNReal.ofReal (if hk : k < w.length then (r j)⁻¹ * r w[k] * (ζ j w).toReal else 0) :=
    fun k hk ↦ by have h := Finset.mem_range.mp hk; simp [h]
  rw [Finset.sum_congr rfl hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
    split_ifs with hk
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr j).le) (hr w[k]).le) ENNReal.toReal_nonneg
    · exact le_rfl), kestenBiasedOffspring_apply]
  congr 1
  have hfac : (∑ k ∈ Finset.range w.length,
      if hk : k < w.length then (r j)⁻¹ * r w[k] * (ζ j w).toReal else 0) =
      (r j)⁻¹ * (∑ k ∈ Finset.range w.length, if hk : k < w.length then r w[k] else 0) *
        (ζ j w).toReal := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by have h := Finset.mem_range.mp hk; simp [h]
  rw [hfac, sum_range_getElem_eq_sum_map]

private lemma hasSum_kestenSpineStepPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) :
    HasSum (fun p : List ι × ℕ ↦
      if hk : p.2 < p.1.length then ENNReal.ofReal ((r j)⁻¹ * r p.1[p.2] * (ζ j p.1).toReal)
      else 0) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, tsum_prod']
  simp_rw [sum_kestenSpineStep_inner ζ r hr hsum hMr j]
  exact (kestenBiasedOffspring ζ r hr hsum hMr j).tsum_coe

/-- Joint spine step distribution on `List ι × ℕ` assigning weight
$r_j^{-1} r_{w_k} \zeta^{(j)}(w)$ to `(w, k)` when $k < |w|$ and $0$ otherwise. -/
noncomputable def kestenSpineStepPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) : PMF (List ι × ℕ) :=
  ⟨fun p ↦ if hk : p.2 < p.1.length then
      ENNReal.ofReal ((r j)⁻¹ * r p.1[p.2] * (ζ j p.1).toReal) else 0,
    hasSum_kestenSpineStepPMF ζ r hr hsum hMr j⟩

@[simp, grind =]
theorem kestenSpineStepPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) (w : List ι) (k : ℕ) :
    kestenSpineStepPMF ζ r hr hsum hMr j (w, k) =
      if hk : k < w.length then ENNReal.ofReal ((r j)⁻¹ * r w[k] * (ζ j w).toReal) else 0 := by rfl

/-- `kestenSpineStepPMF` vanishes whenever the child index is at least the word length. -/
theorem kestenSpineStepPMF_eq_zero_of_length_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) {w : List ι} {k : ℕ} (hk : w.length ≤ k) :
    kestenSpineStepPMF ζ r hr hsum hMr j (w, k) = 0 := by
  simp [kestenSpineStepPMF_apply, Nat.not_lt.mpr hk]

/-- Marginalizing `kestenSpineStepPMF` onto the offspring word recovers `kestenBiasedOffspring`.
-/
@[simp, grind =]
theorem kestenSpineStepPMF_map_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) :
    (kestenSpineStepPMF ζ r hr hsum hMr j).map Prod.fst =
      kestenBiasedOffspring ζ r hr hsum hMr j := by
  ext w; rw [PMF.map_apply, tsum_prod', tsum_eq_single w]
  · simp only [↓reduceIte, kestenSpineStepPMF_apply]
    exact sum_kestenSpineStep_inner ζ r hr hsum hMr j w
  · intro w' hw'; simp [Ne.symm hw']

/-- Scaling $r$ by $c > 0$ leaves `kestenSpineStepPMF` invariant. -/
theorem kestenSpineStepPMF_eq_of_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) (j : ι) {c : ℝ} (hc : 0 < c)
    (hr' : ∀ i, 0 < (c • r) i) (hMr' : multitypeMeanMatrix ζ *ᵥ (c • r) = c • r) :
    kestenSpineStepPMF ζ (c • r) hr' hsum hMr' j =
      kestenSpineStepPMF ζ r hr hsum hMr j := by
  ext ⟨w, k⟩; simp only [kestenSpineStepPMF_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hk
  · congr 1; field_simp [hc.ne', (hr j).ne']
  · rfl

end PerronAndSizeBias

/-! ### 2. Canonical infinite multitype Kesten tree measure on `MultitypePlaneTree ι` -/

section KestenTree

section TreeRealization

private def spinePath {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun m : Fin n ↦ (spine m.1).2.2

private lemma spinePath_succ {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (n : ℕ) :
    spinePath spine (n + 1) = spinePath spine n ++ [(spine n).2.2] := by
  simp only [spinePath, List.ofFn_succ', List.concat_eq_append, Fin.val_last]; rfl

private lemma length_spinePath {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (n : ℕ) :
    (spinePath spine n).length = n := by simp [spinePath]

private lemma getElem_spinePath {ι : Type*} (spine : ℕ → ι × List ι × ℕ) {n m : ℕ}
    (hm : m < n) : (spinePath spine n)[m]'(by simpa [length_spinePath] using hm) =
      (spine m).2.2 := by simp [spinePath]

private def isSpinePrefix {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (u : List ℕ) : Bool :=
  decide (u = spinePath spine u.length)

private lemma isSpinePrefix_spinePath {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (n : ℕ) :
    isSpinePrefix spine (spinePath spine n) = true := by simp [isSpinePrefix, length_spinePath]

private def evalKestenLabelAux {ι : Type*} (spine : ℕ → ι × List ι × ℕ) (ω : MultitypeEnv ι) :
    List ℕ → Option ι → List ℕ → Option ι
  | _, cur, [] => cur
  | _, none, _ :: _ => none
  | pref, some j, k :: rest =>
    let w := if isSpinePrefix spine pref then (spine pref.length).2.1 else ω (pref, j)
    evalKestenLabelAux spine ω (pref ++ [k]) (w[k]?) rest

private lemma evalKestenLabelAux_append {ι : Type*} (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) (pref : List ℕ) (cur : Option ι) (u v : List ℕ) :
    evalKestenLabelAux spine ω pref cur (u ++ v) =
      evalKestenLabelAux spine ω (pref ++ u) (evalKestenLabelAux spine ω pref cur u) v := by
  induction u generalizing pref cur with
  | nil => simp [evalKestenLabelAux]
  | cons k rest ih =>
    cases cur with
    | none => cases v <;> rfl
    | some _ => simp only [List.cons_append, evalKestenLabelAux]; rw [ih, List.append_assoc]; rfl

/-- Recursive vertex-type evaluator constructing the label at Ulam–Harris word `u` of Kesten's
infinite multitype tree with root type `i₀`, spine sequence `spine`, and environment `ω`. -/
def evalKestenLabel {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) (u : List ℕ) : Option ι :=
  evalKestenLabelAux spine ω [] (some i₀) u

@[simp, grind =]
theorem evalKestenLabel_nil {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) : evalKestenLabel i₀ spine ω [] = some i₀ := by rfl

/-- Parent-to-child recursion for `evalKestenLabel` at `u ++ [k]`. -/
@[simp, grind =]
theorem evalKestenLabel_snoc {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) (u : List ℕ) (k : ℕ) :
    evalKestenLabel i₀ spine ω (u ++ [k]) =
      (evalKestenLabel i₀ spine ω u).bind fun j ↦
        (if u = List.ofFn fun m : Fin u.length ↦ (spine m.1).2.2
         then (spine u.length).2.1 else ω (u, j))[k]? := by
  change evalKestenLabelAux spine ω [] (some i₀) (u ++ [k]) = _
  rw [evalKestenLabelAux_append, List.nil_append]
  change evalKestenLabelAux spine ω u (evalKestenLabel i₀ spine ω u) [k] = _
  cases evalKestenLabel i₀ spine ω u with
  | none => rfl
  | some j =>
    change evalKestenLabelAux spine ω (u ++ [k])
      ((if isSpinePrefix spine u then (spine u.length).2.1 else ω (u, j))[k]?) [] = _
    have haux : ∀ x : Option ι, evalKestenLabelAux spine ω (u ++ [k]) x [] = x := by
      intro x; cases x <;> rfl
    rw [haux]
    dsimp only [Option.bind_some]
    by_cases hu : u = List.ofFn fun m : Fin u.length ↦ (spine m.1).2.2
    · rw [show isSpinePrefix spine u = true from decide_eq_true hu, ite_eq_left rfl,
        ite_eq_left hu]
    · rw [show isSpinePrefix spine u = false from decide_eq_false hu, ite_eq_right (by decide),
        ite_eq_right hu]

/-- Canonical multitype plane tree realized from root type `i₀`, spine trajectory `spine`, and
environment `ω : MultitypeEnv ι`. -/
def buildKestenTree {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) : MultitypePlaneTree ι where
  vertices := {u : List ℕ | (evalKestenLabel i₀ spine ω u).isSome}
  nil_mem := by simp [Set.mem_ofPred_eq]
  prefix_mem {u v} huv hv := by
    rcases huv with ⟨w, rfl⟩; simp only [Set.mem_ofPred_eq] at hv ⊢; by_contra hnot
    have hnone : evalKestenLabel i₀ spine ω u = none := by
      cases h : evalKestenLabel i₀ spine ω u <;> simp_all
    have hvw : evalKestenLabel i₀ spine ω (u ++ w) = none := by
      change evalKestenLabelAux spine ω [] (some i₀) (u ++ w) = none
      rw [evalKestenLabelAux_append]
      change evalKestenLabelAux spine ω ([] ++ u) (evalKestenLabel i₀ spine ω u) w = none
      rw [hnone]; cases w <;> rfl
    simp [hvw] at hv
  exists_outdegree u hu := by
    simp only [Set.mem_ofPred_eq] at hu
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hu
    let w := if u = List.ofFn fun m : Fin u.length ↦ (spine m.1).2.2
      then (spine u.length).2.1 else ω (u, j)
    refine ⟨w.length, fun k ↦ ?_⟩; simp only [Set.mem_ofPred_eq, evalKestenLabel_snoc, hj]
    change (w[k]?).isSome = true ↔ _; by_cases hk : k < w.length <;> simp [hk]
  label := evalKestenLabel i₀ spine ω
  label_isSome_iff _ := Iff.rfl

@[simp, grind =]
theorem label_buildKestenTree {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) (u : List ℕ) :
    (buildKestenTree i₀ spine ω).label u = evalKestenLabel i₀ spine ω u := by rfl

@[simp, grind =]
theorem mem_vertices_buildKestenTree_iff {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) (u : List ℕ) :
    u ∈ (buildKestenTree i₀ spine ω).vertices ↔ (evalKestenLabel i₀ spine ω u).isSome := by rfl

@[simp, grind =]
theorem rootType_buildKestenTree {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ)
    (ω : MultitypeEnv ι) : (buildKestenTree i₀ spine ω).rootType = i₀ := by
  have h := (buildKestenTree i₀ spine ω).label_nil
  rw [label_buildKestenTree, evalKestenLabel_nil, Option.some.injEq] at h; exact h.symm

private lemma measurable_evalKestenLabel {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i₀ : ι) (u : List ℕ) :
    Measurable fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
      evalKestenLabel i₀ p.1 p.2 u := by
  induction u using List.reverseRecOn with
  | nil => exact measurable_const
  | append_singleton v k ih =>
    intro s hs
    have hspine : Measurable fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
        (p.1 v.length).2.1[k]? :=
      (Measurable.of_discrete (f := fun st : ι × List ι × ℕ ↦ st.2.1[k]?)).comp
        ((measurable_pi_apply v.length).comp measurable_fst)
    have hproj : Measurable (fun (spine : ℕ → ι × List ι × ℕ) (m : Fin v.length) ↦
        (spine m.1).2.2) :=
      measurable_pi_iff.mpr fun m ↦
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply m.1))
    have hflag : Measurable fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
        isSpinePrefix p.1 v :=
      ((Measurable.of_discrete (f := fun f : Fin v.length → ℕ ↦
        decide (v = List.ofFn f))).comp hproj).comp measurable_fst
    have henv (j : ι) : Measurable fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
        (p.2 (v, j))[k]? :=
      (Measurable.of_discrete (f := fun w : List ι ↦ w[k]?)).comp
        ((measurable_pi_apply (v, j)).comp measurable_snd)
    have hpre : (fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
          evalKestenLabel i₀ p.1 p.2 (v ++ [k])) ⁻¹' s =
        (((fun p ↦ evalKestenLabel i₀ p.1 p.2 v) ⁻¹' {none}) ∩ {p | (none : Option ι) ∈ s}) ∪
          ⋃ j : ι, ((fun p ↦ evalKestenLabel i₀ p.1 p.2 v) ⁻¹' {some j}) ∩
            (((fun p ↦ isSpinePrefix p.1 v) ⁻¹' {true} ∩ (fun p ↦ (p.1 v.length).2.1[k]?) ⁻¹' s) ∪
             ((fun p ↦ isSpinePrefix p.1 v) ⁻¹' {false} ∩ (fun p ↦ (p.2 (v, j))[k]?) ⁻¹' s)) := by
      ext p; simp only [mem_preimage, evalKestenLabel_snoc, mem_union, mem_inter_iff,
        mem_singleton_iff, Set.mem_ofPred_eq, mem_iUnion]
      cases hval : evalKestenLabel i₀ p.1 p.2 v with
      | none =>
        simp only [Option.bind_none, reduceCtorEq, false_and, true_and, or_false, exists_false]
      | some a =>
        simp only [Option.bind_some, reduceCtorEq, false_and, false_or, Option.some.injEq,
          exists_eq_left']
        by_cases hv : v = List.ofFn fun m : Fin v.length ↦ (p.1 m.1).2.2
        · have htrue : isSpinePrefix p.1 v = true := decide_eq_true hv
          rw [ite_eq_left hv, htrue]; simp
        · have hfalse : isSpinePrefix p.1 v = false := decide_eq_false hv
          rw [ite_eq_right hv, hfalse]; simp
    rw [hpre]
    refine ((ih Option.measurableSet_none).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun j ↦ ?_)
    have hsome : MeasurableSet ({some j} : Set (Option ι)) := by
      simpa using Option.measurableEmbedding_some.measurableSet_image' (measurableSet_singleton j)
    exact (ih hsome).inter (((hflag (measurableSet_singleton true)).inter (hspine hs)).union
      ((hflag (measurableSet_singleton false)).inter (henv j hs)))

/-- Measurability of `fun p ↦ buildKestenTree i₀ p.1 p.2` on a countable type space with
measurable singletons. -/
@[fun_prop]
theorem measurable_buildKestenTree {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i₀ : ι) :
    Measurable fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦ buildKestenTree i₀ p.1 p.2 :=
  measurable_comap_iff.mpr (measurable_pi_iff.mpr (measurable_evalKestenLabel i₀))

end TreeRealization

section SpineChainAndMeasure

/-- Homogeneous Markov transition kernel on `ι × List ι × ℕ` for the Kesten spine chain. -/
noncomputable def kestenSpineStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) :
    Kernel (ι × List ι × ℕ) (ι × List ι × ℕ) :=
  Kernel.ofPMF fun st ↦
    let next := st.2.1[st.2.2]?.getD st.1
    (kestenSpineStepPMF ζ r hr hsum hMr next).map fun p ↦ (next, p)

theorem kestenSpineStepKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) :
    kestenSpineStepKernel ζ r hr hsum hMr =
      Kernel.ofPMF fun st ↦
        let next := st.2.1[st.2.2]?.getD st.1
        (kestenSpineStepPMF ζ r hr hsum hMr next).map fun p ↦ (next, p) := by rfl

instance instIsMarkovKernelKestenSpineStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : ∀ i j, Summable fun w : List ι ↦ (w.count j : ℝ) * (ζ i w).toReal)
    (hMr : multitypeMeanMatrix ζ *ᵥ r = r) :
    IsMarkovKernel (kestenSpineStepKernel ζ r hr hsum hMr) := by
  rw [kestenSpineStepKernel_def]; infer_instance

/-- Path law of the Kesten spine Markov chain on `ℕ → ι × List ι × ℕ` started at root type `i₀`,
constructed via `TauCeti.Probability.markovChainLaw` (`ProbabilityTheory.Kernel.trajMeasure`). -/
noncomputable def kestenSpineLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) : Measure (ℕ → ι × List ι × ℕ) :=
  let r := multitypeRightPerronVec ζ
  have hr : ∀ i, 0 < r i := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  have hMr : multitypeMeanMatrix ζ *ᵥ r = r :=
    multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr
  let μ₀ : Measure (ι × List ι × ℕ) :=
    ((kestenSpineStepPMF ζ r hr ((isCriticalMultitype_iff ζ).mp hcrit).1 hMr i₀).map
      fun p ↦ (i₀, p)).toMeasure
  TauCeti.Probability.markovChainLaw μ₀ (kestenSpineStepKernel ζ r hr
    ((isCriticalMultitype_iff ζ).mp hcrit).1 hMr)

theorem kestenSpineLaw_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) :
    kestenSpineLaw ζ hcrit hirr i₀ =
      let r := multitypeRightPerronVec ζ
      have hr : ∀ i, 0 < r i := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
      have hMr : multitypeMeanMatrix ζ *ᵥ r = r :=
        multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr
      let μ₀ : Measure (ι × List ι × ℕ) :=
        ((kestenSpineStepPMF ζ r hr ((isCriticalMultitype_iff ζ).mp hcrit).1 hMr i₀).map
          fun p ↦ (i₀, p)).toMeasure
      TauCeti.Probability.markovChainLaw μ₀ (kestenSpineStepKernel ζ r hr
        ((isCriticalMultitype_iff ζ).mp hcrit).1 hMr) := by rfl

instance instIsProbabilityMeasureKestenSpineLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) : IsProbabilityMeasure (kestenSpineLaw ζ hcrit hirr i₀) := by
  rw [kestenSpineLaw_def]; infer_instance

/-- Canonical infinite multitype Kesten tree measure $\widehat{\mathbb{P}}^{(i_0)}$ on
`MultitypePlaneTree ι` obtained by pushing forward the product of `kestenSpineLaw` and
`multitypeEnvMeasure ζ` along `buildKestenTree i₀`. -/
noncomputable def kestenTreeMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) : Measure (MultitypePlaneTree ι) :=
  ((kestenSpineLaw ζ hcrit hirr i₀).prod (multitypeEnvMeasure ζ)).map
    fun p ↦ buildKestenTree i₀ p.1 p.2

theorem kestenTreeMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) :
    kestenTreeMeasure ζ hcrit hirr i₀ =
      ((kestenSpineLaw ζ hcrit hirr i₀).prod (multitypeEnvMeasure ζ)).map
        fun p ↦ buildKestenTree i₀ p.1 p.2 := by rfl

instance instIsProbabilityMeasureKestenTreeMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) : IsProbabilityMeasure (kestenTreeMeasure ζ hcrit hirr i₀) := by
  rw [kestenTreeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_buildKestenTree i₀).aemeasurable).mpr
    inferInstance

private def IsValidKestenSpine {ι : Type*} (i₀ : ι) (spine : ℕ → ι × List ι × ℕ) : Prop :=
  (spine 0).1 = i₀ ∧
    ∀ n : ℕ, (spine n).2.2 < (spine n).2.1.length ∧
      (spine (n + 1)).1 = (spine n).2.1[(spine n).2.2]?.getD (spine n).1

private lemma pmf_map_pair_toMeasure_apply_singleton {α β : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (p : PMF β) (a₀ a : α) (b : β) :
    (p.map fun x ↦ (a₀, x)).toMeasure {(a, b)} = if a = a₀ then p b else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  by_cases ha : a = a₀
  · subst ha; rw [tsum_eq_single b]; · simp
    · intro x hx; simp [hx.symm]
  · simp [ha]

private lemma ae_isValidKestenSpine {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) :
    ∀ᵐ spine ∂(kestenSpineLaw ζ hcrit hirr i₀), IsValidKestenSpine i₀ spine := by
  let r := multitypeRightPerronVec ζ
  have hr := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  have hMr := multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr
  have hsum := ((isCriticalMultitype_iff ζ).mp hcrit).1
  let μ₀ : Measure (ι × List ι × ℕ) :=
    ((kestenSpineStepPMF ζ r hr hsum hMr i₀).map fun p ↦ (i₀, p)).toMeasure
  let κ := kestenSpineStepKernel ζ r hr hsum hMr
  have hpair_null (a j : ι) (S : Set (ι × List ι × ℕ))
      (hS : ∀ x : List ι × ℕ, (a, x) ∈ S → kestenSpineStepPMF ζ r hr hsum hMr j x = 0) :
      ((kestenSpineStepPMF ζ r hr hsum hMr j).map fun x ↦ (a, x)).toMeasure S = 0 := by
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete, PMF.toMeasure_apply (hs := MeasurableSet.of_discrete),
      tsum_eq_zero_iff]
    intro x; by_cases hx : (a, x) ∈ S <;> simp [hx, hS x]
  have h0 : ∀ᵐ spine ∂(TauCeti.Probability.markovChainLaw μ₀ κ), (spine 0).1 = i₀ := by
    rw [ae_iff]; change TauCeti.Probability.markovChainLaw μ₀ κ
      ((fun s : ℕ → ι × List ι × ℕ ↦ s 0) ⁻¹' {st | st.1 ≠ i₀}) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact hpair_null i₀ i₀ _ fun _ hx ↦ False.elim (hx rfl)
  have hlen (n : ℕ) : ∀ᵐ spine ∂(TauCeti.Probability.markovChainLaw μ₀ κ),
      (spine n).2.2 < (spine n).2.1.length := by
    rw [ae_iff]; change TauCeti.Probability.markovChainLaw μ₀ κ
      ((fun s : ℕ → ι × List ι × ℕ ↦ s n) ⁻¹' {st | ¬ st.2.2 < st.2.1.length}) = 0
    simp only [not_lt]
    rw [← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete]
    cases n with
    | zero =>
      rw [TauCeti.Probability.markovChainLaw_map_eval_zero]
      exact hpair_null i₀ i₀ _ fun _ hx ↦
        kestenSpineStepPMF_eq_zero_of_length_le ζ r hr hsum hMr i₀ hx
    | succ n =>
      rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
        Measure.bind_apply MeasurableSet.of_discrete κ.aemeasurable]
      refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (.of_forall fun st ↦ ?_)
      change κ st {st' | st'.2.1.length ≤ st'.2.2} = 0
      simp only [κ, kestenSpineStepKernel_def, Kernel.ofPMF_apply]
      exact hpair_null _ _ _ fun _ hx ↦
        kestenSpineStepPMF_eq_zero_of_length_le ζ r hr hsum hMr _ hx
  have hnext (n : ℕ) : ∀ᵐ spine ∂(TauCeti.Probability.markovChainLaw μ₀ κ),
      (spine (n + 1)).1 = (spine n).2.1[(spine n).2.2]?.getD (spine n).1 := by
    rw [ae_iff]
    let E : Set ((ι × List ι × ℕ) × (ι × List ι × ℕ)) :=
      {p | p.2.1 ≠ p.1.2.1[p.1.2.2]?.getD p.1.1}
    change TauCeti.Probability.markovChainLaw μ₀ κ
      ((fun s : ℕ → ι × List ι × ℕ ↦ (s n, s (n + 1))) ⁻¹' E) = 0
    rw [← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
      MeasurableSet.of_discrete, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply MeasurableSet.of_discrete]
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (.of_forall fun st ↦ ?_)
    change κ st (Prod.mk st ⁻¹' E) = 0
    simp only [κ, kestenSpineStepKernel_def, Kernel.ofPMF_apply]
    exact hpair_null _ _ _ fun _ hx ↦ False.elim (hx rfl)
  rw [kestenSpineLaw_def]
  filter_upwards [h0, ae_all_iff.mpr hlen, ae_all_iff.mpr hnext] with spine hs0 hslen hsnext
  exact ⟨hs0, fun n ↦ ⟨hslen n, hsnext n⟩⟩

private lemma ae_prod_isValidKestenSpine {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) :
    ∀ᵐ p ∂((kestenSpineLaw ζ hcrit hirr i₀).prod (multitypeEnvMeasure ζ)),
      IsValidKestenSpine i₀ p.1 := by
  rw [ae_iff]
  have hpre : {p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι | ¬ IsValidKestenSpine i₀ p.1} =
      {spine | ¬ IsValidKestenSpine i₀ spine} ×ˢ Set.univ := by ext p; simp
  rw [hpre, Measure.prod_prod, ae_iff.mp (ae_isValidKestenSpine ζ hcrit hirr i₀), zero_mul]

private lemma evalKestenLabel_spinePath_of_valid {ι : Type*} (i₀ : ι)
    {spine : ℕ → ι × List ι × ℕ} (hvalid : IsValidKestenSpine i₀ spine)
    (ω : MultitypeEnv ι) (n : ℕ) :
    evalKestenLabel i₀ spine ω (spinePath spine n) = some (spine n).1 := by
  induction n with
  | zero => simp [spinePath, hvalid.1]
  | succ n ih =>
    rw [spinePath_succ, evalKestenLabel_snoc, ih, Option.bind_some,
      ite_eq_left (by simp [spinePath]), length_spinePath]
    have hlt := (hvalid.2 n).1; have hnext := (hvalid.2 n).2
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hnext
    rw [List.getElem?_eq_getElem hlt, hnext]

/-- Almost surely under `kestenTreeMeasure ζ hcrit hirr i₀`, the tree is infinite. -/
theorem kestenTreeMeasure_ae_infinite {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) : ∀ᵐ T ∂kestenTreeMeasure ζ hcrit hirr i₀, T.vertices.Infinite := by
  have hinf_eq : {T : MultitypePlaneTree ι | T.vertices.Infinite} =
      ⋂ n : ℕ, ⋃ u ∈ {u : List ℕ | u.length = n},
        (fun T : MultitypePlaneTree ι ↦ T.label u) ⁻¹' ({none}ᶜ) := by
    ext T; simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, mem_compl_iff,
      mem_singleton_iff]
    constructor
    · intro hinf n; by_contra hnone; push Not at hnone
      refine hinf ((truncTree n T).vertices.finite_toSet.subset fun u hu ↦ ?_)
      rw [Finset.mem_coe, mem_vertices_truncTree_iff]; refine ⟨hu, by_contra fun hle ↦ ?_⟩
      push Not at hle
      have hnone_u := hnone (u.take n) (by simp [List.length_take, hle.le])
      have hmem := T.prefix_mem (List.take_prefix n u) hu
      rw [← T.label_isSome_iff] at hmem; simp [hnone_u] at hmem
    · intro hex hfin
      obtain ⟨u, _, hu_ne⟩ := hex (hfin.toFinset.sup List.length + 1)
      have hu_mem : u ∈ T.vertices := by
        rw [← T.label_isSome_iff]; exact Option.isSome_iff_ne_none.mpr hu_ne
      have hle := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu_mem); omega
  have hmeas_inf : MeasurableSet {T : MultitypePlaneTree ι | T.vertices.Infinite} := by
    rw [hinf_eq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      ((measurable_pi_apply u).comp (comap_measurable MultitypePlaneTree.label))
        Option.measurableSet_none.compl
  rw [kestenTreeMeasure_def, ae_map_iff (measurable_buildKestenTree i₀).aemeasurable hmeas_inf]
  filter_upwards [ae_prod_isValidKestenSpine ζ hcrit hirr i₀] with ⟨spine, ω⟩ hvalid
  have hinj : Function.Injective (spinePath spine) := fun _ _ h ↦ by
    have := congrArg List.length h; simpa [length_spinePath] using this
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  rw [mem_vertices_buildKestenTree_iff, evalKestenLabel_spinePath_of_valid i₀ hvalid ω n]; rfl

private def spinePathTree {ι : Type*} (F : FiniteMultitypeTree ι) (R : ℕ)
    (u : {x // x ∈ F.vertices}) (hu : u.1.length = R) : Fin R → ι × List ι × ℕ :=
  fun n ↦ let pref := u.1.take n.1
    (F.vertexType pref (F.prefix_mem (List.take_prefix n.1 u.1) u.2),
      F.childrenTypes pref, u.1[n.1]'(hu ▸ n.2))

private lemma prod_inv_mul_succ_telescope {m : ℕ} (g : ℕ → ℝ) (hg : ∀ n ≤ m + 1, g n ≠ 0) :
    (∏ n : Fin (m + 1), (g n.1)⁻¹ * g (n.1 + 1)) = (g 0)⁻¹ * g (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun n hn ↦ hg n (by omega))]
    have hm1 : g (m + 1) ≠ 0 := hg (m + 1) (by omega); field_simp [hm1]

private lemma singleVertex_filter_length_eq_zero {ι : Type*} (i₀ : ι) :
    (FiniteMultitypeTree.singleVertex i₀).vertices.attach.filter (fun u ↦ u.1.length = 0) =
      {⟨[], (FiniteMultitypeTree.singleVertex i₀).nil_mem⟩} := by ext ⟨u, hu⟩; cases u <;> simp

private lemma singleVertex_filter_length_eq_one {ι : Type*} (i₀ : ι) :
    (FiniteMultitypeTree.singleVertex i₀).vertices.attach.filter (fun u ↦ u.1.length = 1) = ∅ := by
  ext ⟨u, hu⟩; have hu' : u = [] := by simpa using hu
  subst hu'; simp

private lemma singleVertex_filter_length_lt_zero {ι : Type*} (i₀ : ι) :
    (FiniteMultitypeTree.singleVertex i₀).vertices.attach.filter (fun v ↦ v.1.length < 0) = ∅ := by
  ext ⟨v, hv⟩; simp

private lemma kestenTreeMeasure_truncTree_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) (F : FiniteMultitypeTree ι) (hdepth : F.depth ≤ 0) (hroot : F.rootType = i₀) :
    kestenTreeMeasure ζ hcrit hirr i₀ {T | truncTree 0 T = F} =
      ENNReal.ofReal ((multitypeRightPerronVec ζ i₀)⁻¹ *
        (∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = 0),
          multitypeRightPerronVec ζ (F.vertexType u.1 u.2)) *
        (∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < 0),
          (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal)) := by
  have hF : F = FiniteMultitypeTree.singleVertex i₀ := by
    apply FiniteMultitypeTree.ext; intro u; cases u with
    | nil => simp [← hroot, F.label_nil]
    | cons _ _ =>
      rw [FiniteMultitypeTree.label_singleVertex_cons, F.label_eq_none_iff]
      intro hu; have hlen := F.length_le_depth hu; simp at hlen; omega
  subst hF
  have huniv : {T : MultitypePlaneTree ι | truncTree 0 T = FiniteMultitypeTree.singleVertex i₀} =
      {T | T.rootType = i₀} := by
    ext T; simp only [Set.mem_ofPred_eq, FiniteMultitypeTree.ext_iff, label_truncTree]
    refine ⟨fun h ↦ by simpa [T.label_nil] using h [], fun h u ↦ ?_⟩
    cases u with
    | nil => simp [T.label_nil, h]
    | cons _ _ => simp
  have hpre : (fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
      buildKestenTree i₀ p.1 p.2) ⁻¹' {T | truncTree 0 T = FiniteMultitypeTree.singleVertex i₀} =
      Set.univ := by ext p; simp [huniv]
  rw [kestenTreeMeasure_def, Measure.map_apply (measurable_buildKestenTree i₀)
    (measurableSet_truncTree_eq 0 _), hpre, measure_univ, singleVertex_filter_length_eq_zero,
    singleVertex_filter_length_lt_zero, Finset.sum_singleton, Finset.prod_empty, mul_one]
  have hvt : (FiniteMultitypeTree.singleVertex i₀).vertexType ([] : List ℕ)
      (FiniteMultitypeTree.singleVertex i₀).nil_mem = i₀ := by simp
  rw [hvt, inv_mul_cancel₀ (multitypeRightPerronVec_pos_of_isCritical hcrit hirr i₀).ne',
    ENNReal.ofReal_one]

private lemma kesten_ball_subset_of_path {ι : Type*} [DecidableEq ι] (i₀ : ι) (m : ℕ)
    (F : FiniteMultitypeTree ι) (hdepth : F.depth ≤ m + 1) (hroot : F.rootType = i₀)
    (u : {x : List ℕ // x ∈ F.vertices}) (hu_len : u.1.length = m + 1)
    {spine : ℕ → ι × List ι × ℕ} {ω : MultitypeEnv ι}
    (hA : ∀ n : Fin (m + 1), spine n.1 = spinePathTree F (m + 1) u hu_len n)
    (hB : ω ∈ Set.pi (((F.vertices.attach.filter fun v ↦
        v.1.length < m + 1 ∧ v.1 ≠ u.1.take v.1.length).image
          fun v ↦ (v.1, F.vertexType v.1 v.2) : Finset (List ℕ × ι)) : Set (List ℕ × ι))
      fun p ↦ {F.childrenTypes p.1}) :
    truncTree (m + 1) (buildKestenTree i₀ spine ω) = F := by
  have hsp_path (n : Fin (m + 1)) : spinePath spine n.1 = u.1.take n.1 := by
    refine List.ext_getElem (by simp [length_spinePath, List.length_take, hu_len])
      fun j hj1 _ ↦ ?_
    rw [length_spinePath] at hj1
    rw [getElem_spinePath spine hj1, List.getElem_take]
    have hspj := congrArg (fun x ↦ x.2.2) (hA ⟨j, by omega⟩)
    dsimp [spinePathTree] at hspj; exact hspj
  have hsp_bool {v : List ℕ} (hv : v.length < m + 1) :
      v = List.ofFn (fun n : Fin v.length ↦ (spine n.1).2.2) ↔ v = u.1.take v.length := by
    change v = spinePath spine v.length ↔ _
    rw [hsp_path ⟨v.length, hv⟩]
  apply FiniteMultitypeTree.ext; intro z; rw [label_truncTree, label_buildKestenTree]
  split_ifs with hz
  · induction z using List.reverseRecOn with
    | nil => rw [evalKestenLabel_nil, F.label_nil, hroot]
    | append_singleton v k ih =>
      have hv : v.length < m + 1 := by simp at hz; omega
      rw [evalKestenLabel_snoc, ih hv.le]
      by_cases hvF : v ∈ F.vertices
      · rw [F.label_eq_some_vertexType hvF, Option.bind_some]
        by_cases hvis : v = List.ofFn fun n : Fin v.length ↦ (spine n.1).2.2
        · have hv_take : v = u.1.take v.length := (hsp_bool hv).mp hvis
          have hspv := congrArg (fun x ↦ x.2.1) (hA ⟨v.length, hv⟩)
          dsimp [spinePathTree] at hspv
          rw [ite_eq_left hvis, hspv, ← hv_take, F.getElem?_childrenTypes]
        · have hv_ne : v ≠ u.1.take v.length := fun heq ↦ hvis ((hsp_bool hv).mpr heq)
          have hω : ω (v, F.vertexType v hvF) = F.childrenTypes v := by
            have hmem : (v, F.vertexType v hvF) ∈ (F.vertices.attach.filter fun w ↦
                w.1.length < m + 1 ∧ w.1 ≠ u.1.take w.1.length).image
                fun w ↦ (w.1, F.vertexType w.1 w.2) :=
              Finset.mem_image.mpr ⟨⟨v, hvF⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_attach _ _, hv, hv_ne⟩, rfl⟩
            simpa using hB (v, F.vertexType v hvF) hmem
          rw [ite_eq_right (fun h ↦ absurd h hvis), hω, F.getElem?_childrenTypes]
      · rw [(F.label_eq_none_iff v).mpr hvF, Option.bind_none, eq_comm,
          F.label_eq_none_iff (v ++ [k])]
        exact fun hvk ↦ hvF (F.prefix_mem ⟨[k], rfl⟩ hvk)
  · symm; rw [F.label_eq_none_iff z]; exact fun hzF ↦ hz ((F.length_le_depth hzF).trans hdepth)

private lemma kesten_valid_ball_subset {ι : Type*} [DecidableEq ι] (i₀ : ι) (m : ℕ)
    (F : FiniteMultitypeTree ι) {spine : ℕ → ι × List ι × ℕ} {ω : MultitypeEnv ι}
    (hvalid : IsValidKestenSpine i₀ spine)
    (htrunc : truncTree (m + 1) (buildKestenTree i₀ spine ω) = F) :
    ∃ (u : {x : List ℕ // x ∈ F.vertices}) (hu_len : u.1.length = m + 1),
      (∀ n : Fin (m + 1), spine n.1 = spinePathTree F (m + 1) u hu_len n) ∧
      ω ∈ Set.pi (((F.vertices.attach.filter fun v ↦
          v.1.length < m + 1 ∧ v.1 ≠ u.1.take v.1.length).image
            fun v ↦ (v.1, F.vertexType v.1 v.2) : Finset (List ℕ × ι)) : Set (List ℕ × ι))
        fun p ↦ {F.childrenTypes p.1} := by
  have hmemR : spinePath spine (m + 1) ∈ F.vertices := by
    have hv : spinePath spine (m + 1) ∈
        (truncTree (m + 1) (buildKestenTree i₀ spine ω)).vertices := by
      rw [mem_vertices_truncTree_iff, length_spinePath, mem_vertices_buildKestenTree_iff,
        evalKestenLabel_spinePath_of_valid i₀ hvalid ω (m + 1)]
      exact ⟨rfl, le_rfl⟩
    rwa [htrunc] at hv
  refine ⟨⟨spinePath spine (m + 1), hmemR⟩, length_spinePath spine (m + 1), ?_, ?_⟩
  · intro n
    have htake : (spinePath spine (m + 1)).take n.1 = spinePath spine n.1 := by
      refine List.ext_getElem (by simp [length_spinePath]) fun j hj1 hj2 ↦ ?_
      rw [length_spinePath] at hj2
      rw [List.getElem_take, getElem_spinePath spine (by omega), getElem_spinePath spine hj2]
    have hlen_n : (spinePath spine n.1).length ≤ m + 1 := by rw [length_spinePath]; omega
    have hlabel_eq := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label (spinePath spine n.1))
      htrunc
    simp only [label_truncTree, hlen_n, ↓reduceIte, label_buildKestenTree,
      evalKestenLabel_spinePath_of_valid i₀ hvalid ω n.1] at hlabel_eq
    have hprefF := F.prefix_mem (List.take_prefix n.1 _) hmemR
    have hs1 : (spine n.1).1 = F.vertexType ((spinePath spine (m + 1)).take n.1) hprefF := by
      have hs := hlabel_eq.trans (F.label_eq_some_vertexType (htake.symm ▸ hprefF))
      rw [Option.some.injEq] at hs; simpa [htake] using hs
    have hs21 : (spine n.1).2.1 = F.childrenTypes ((spinePath spine (m + 1)).take n.1) := by
      refine List.ext_getElem? fun k ↦ ?_
      have hsn := congrArg (fun T : FiniteMultitypeTree ι ↦
        T.label (spinePath spine n.1 ++ [k])) htrunc
      have hlen_sn : (spinePath spine n.1 ++ [k]).length ≤ m + 1 := by
        simp [length_spinePath]; omega
      simp only [label_truncTree, hlen_sn, ↓reduceIte, label_buildKestenTree,
        evalKestenLabel_snoc, evalKestenLabel_spinePath_of_valid i₀ hvalid ω n.1,
        Option.bind_some] at hsn
      rw [ite_eq_left (by simp [spinePath]), length_spinePath] at hsn
      rw [hsn, htake, F.getElem?_childrenTypes]
    have hs22 : (spine n.1).2.2 = (spinePath spine (m + 1))[n.1]'(by
        rw [length_spinePath]; exact n.2) := (getElem_spinePath spine n.2).symm
    ext : 1; · exact hs1
    · ext : 1; · exact hs21
      · exact hs22
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨v, hv_filt, rfl⟩
    obtain ⟨hv_len, hv_ne⟩ := (Finset.mem_filter.mp hv_filt).2
    have hvis_ne : ¬ v.1 = List.ofFn fun n : Fin v.1.length ↦ (spine n.1).2.2 := by
      change ¬ v.1 = spinePath spine v.1.length
      intro heq; apply hv_ne; rw [heq]
      refine List.ext_getElem (by simp [length_spinePath, List.length_take]; omega)
        fun j hj1 _ ↦ ?_
      rw [length_spinePath] at hj1
      rw [List.getElem_take, getElem_spinePath spine hj1, getElem_spinePath spine (by omega)]
    refine Set.mem_singleton_iff.mpr (List.ext_getElem? fun k ↦ ?_)
    have hsn := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label (v.1 ++ [k])) htrunc
    have hlen_vk : (v.1 ++ [k]).length ≤ m + 1 := by simp; omega
    simp only [label_truncTree, hlen_vk, ↓reduceIte, label_buildKestenTree,
      evalKestenLabel_snoc, hvis_ne, ↓reduceIte] at hsn
    have hlv : evalKestenLabel i₀ spine ω v.1 = some (F.vertexType v.1 v.2) := by
      have hv0 := congrArg (fun T : FiniteMultitypeTree ι ↦ T.label v.1) htrunc
      simp only [label_truncTree, hv_len.le, ↓reduceIte, label_buildKestenTree] at hv0
      exact hv0.trans (F.label_eq_some_vertexType v.2)
    rw [hlv, Option.bind_some] at hsn; simpa [F.getElem?_childrenTypes] using hsn

private lemma kestenSpineLaw_cylinder_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) (m : ℕ) (F : FiniteMultitypeTree ι) (hroot : F.rootType = i₀)
    (u : {x : List ℕ // x ∈ F.vertices}) (hu_len : u.1.length = m + 1) :
    kestenSpineLaw ζ hcrit hirr i₀
        {spine | ∀ n : Fin (m + 1), spine n.1 = spinePathTree F (m + 1) u hu_len n} =
      ENNReal.ofReal ((multitypeRightPerronVec ζ i₀)⁻¹ *
        multitypeRightPerronVec ζ (F.vertexType u.1 u.2) *
        ∏ v ∈ F.vertices.attach.filter (fun v ↦
          v.1.length < m + 1 ∧ v.1 = u.1.take v.1.length),
          (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal) := by
  let r := multitypeRightPerronVec ζ
  have hr := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  have hMr := multitypeMeanMatrix_mulVec_multitypeRightPerronVec_of_isCritical hcrit hirr
  have hsum := ((isCriticalMultitype_iff ζ).mp hcrit).1
  let path := spinePathTree F (m + 1) u hu_len
  have hpreA : {spine : ℕ → ι × List ι × ℕ | ∀ n : Fin (m + 1), spine n.1 = path n} =
      (fun spine (n : Fin (m + 1)) ↦ spine n.1) ⁻¹' {path} := by ext s; simp [funext_iff]
  rw [hpreA, ← Measure.map_apply (measurable_pi_iff.mpr fun n : Fin (m + 1) ↦
    measurable_pi_apply n.1) (measurableSet_singleton path), kestenSpineLaw_def]
  dsimp only
  rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ m path]
  let g : ℕ → ℝ := fun n ↦
    r (F.vertexType (u.1.take n) (F.prefix_mem (List.take_prefix n u.1) u.2))
  have hg_pos : ∀ n, 0 < g n := fun _ ↦ hr _
  have htake_s (n : ℕ) (hn : n < m + 1) :
      u.1.take n ++ [u.1[n]'(by omega)] = u.1.take (n + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hlt_ch (n : ℕ) (hn : n < m + 1) :
      u.1[n]'(by omega) < (F.childrenTypes (u.1.take n)).length := by
    rw [F.length_childrenTypes]
    exact (F.snoc_mem_vertices_iff _ _).mp
      ((htake_s n hn).symm ▸ F.prefix_mem (List.take_prefix (n + 1) u.1) u.2)
  have hstep_fac (n : ℕ) (hn : n < m + 1) :
      r ((F.childrenTypes (u.1.take n))[u.1[n]'(by omega)]'(hlt_ch n hn)) = g (n + 1) := by
    have hl := F.getElem?_childrenTypes (u.1.take n) (u.1[n]'(by omega))
    rw [List.getElem?_eq_getElem (hlt_ch n hn), htake_s n hn,
      F.label_eq_some_vertexType (F.prefix_mem (List.take_prefix (n + 1) u.1) u.2),
      Option.some.injEq] at hl
    dsimp only [g]; rw [hl]
  have hfac0 : ((kestenSpineStepPMF ζ r hr hsum hMr i₀).map fun p ↦ (i₀, p)).toMeasure
      {path 0} = ENNReal.ofReal ((g 0)⁻¹ * g 1 *
        (ζ (F.vertexType (u.1.take 0) (F.prefix_mem (List.take_prefix 0 u.1) u.2))
          (F.childrenTypes (u.1.take 0))).toReal) := by
    have hp0_1 : (path 0).1 = i₀ := by dsimp only [path, spinePathTree]; simp [hroot]
    have hmap0 := pmf_map_pair_toMeasure_apply_singleton
      (kestenSpineStepPMF ζ r hr hsum hMr i₀) i₀ (path 0).1 ((path 0).2.1, (path 0).2.2)
    change ((kestenSpineStepPMF ζ r hr hsum hMr i₀).map fun p ↦ (i₀, p)).toMeasure
      {((path 0).1, ((path 0).2.1, (path 0).2.2))} = _
    rw [hmap0, ite_eq_left hp0_1, kestenSpineStepPMF_apply]
    split_ifs with hk
    · have hg0 : g 0 = r i₀ := by dsimp only [g]; simp [hroot]
      have hv0 : F.vertexType (u.1.take 0) (F.prefix_mem (List.take_prefix 0 u.1) u.2) = i₀ := by
        simp [hroot]
      have hfac := hstep_fac 0 (Nat.zero_lt_succ m)
      dsimp only [path, spinePathTree] at hk ⊢
      simp only [Fin.val_zero] at hk ⊢
      rw [hg0, hfac, hv0]
    · dsimp only [path, spinePathTree] at hk
      simp only [Fin.val_zero] at hk
      exact absurd (hlt_ch 0 (Nat.zero_lt_succ m)) hk
  have hfac_succ (n : Fin m) :
      kestenSpineStepKernel ζ r hr hsum hMr (path n.castSucc) {path n.succ} =
        ENNReal.ofReal ((g (n.1 + 1))⁻¹ * g (n.1 + 2) *
          (ζ (F.vertexType (u.1.take (n.1 + 1))
              (F.prefix_mem (List.take_prefix (n.1 + 1) u.1) u.2))
            (F.childrenTypes (u.1.take (n.1 + 1)))).toReal) := by
    rw [kestenSpineStepKernel_def, Kernel.ofPMF_apply]
    have hnext_eq : (path n.castSucc).2.1[(path n.castSucc).2.2]?.getD (path n.castSucc).1 =
        (path n.succ).1 := by
      have hl := F.getElem?_childrenTypes (u.1.take n.1) (u.1[n.1]'(by omega))
      rw [htake_s n.1 (by omega),
        F.label_eq_some_vertexType (F.prefix_mem (List.take_prefix (n.1 + 1) u.1) u.2)] at hl
      change ((F.childrenTypes (u.1.take n.1))[u.1[n.1]'(by omega)]?).getD _ = _
      rw [hl]; rfl
    have hmap_n := pmf_map_pair_toMeasure_apply_singleton
      (kestenSpineStepPMF ζ r hr hsum hMr (path n.succ).1)
      (path n.succ).1 (path n.succ).1 ((path n.succ).2.1, (path n.succ).2.2)
    change (PMF.map _ (kestenSpineStepPMF ζ r hr hsum hMr _)).toMeasure
      {((path n.succ).1, ((path n.succ).2.1, (path n.succ).2.2))} = _
    rw [hnext_eq, hmap_n, ite_eq_left rfl, kestenSpineStepPMF_apply]
    split_ifs with hk
    · have hfac := hstep_fac (n.1 + 1) (by omega)
      dsimp only [path, spinePathTree] at hk ⊢
      simp only [Fin.val_succ] at hk ⊢
      rw [hfac]
    · dsimp only [path, spinePathTree] at hk
      simp only [Fin.val_succ] at hk
      exact absurd (hlt_ch (n.1 + 1) (by omega)) hk
  rw [hfac0, Finset.prod_congr rfl fun n _ ↦ hfac_succ n]
  have hprod_fin := Fin.prod_univ_succ fun k : Fin (m + 1) ↦ ENNReal.ofReal ((g k.1)⁻¹ *
    g (k.1 + 1) * (ζ (F.vertexType (u.1.take k.1) (F.prefix_mem (List.take_prefix k.1 u.1) u.2))
      (F.childrenTypes (u.1.take k.1))).toReal)
  simp only [Fin.val_zero, zero_add, Fin.val_succ, add_assoc] at hprod_fin
  rw [← hprod_fin]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
    (inv_nonneg.mpr (hg_pos k.1).le) (hg_pos (k.1 + 1)).le) ENNReal.toReal_nonneg]
  congr 1; rw [Finset.prod_mul_distrib]
  rw [prod_inv_mul_succ_telescope g fun n _ ↦ (hg_pos n).ne']
  have hg0' : g 0 = r i₀ := by dsimp only [g]; simp [hroot]
  have hgm' : g (m + 1) = r (F.vertexType u.1 u.2) := by
    have ht : u.1.take (m + 1) = u.1 := List.take_of_length_le hu_len.le
    dsimp only [g]; congr 1
    have h1 := F.label_eq_some_vertexType u.2
    have h2 := F.label_eq_some_vertexType (F.prefix_mem (List.take_prefix (m + 1) u.1) u.2)
    exact Option.some.inj (by rw [← h1, ← h2, ht])
  rw [hg0', hgm']; congr 1
  refine Finset.prod_bij (fun (k : Fin (m + 1)) _ ↦
    ⟨u.1.take k.1, F.prefix_mem (List.take_prefix k.1 u.1) u.2⟩) ?_ ?_ ?_ ?_
  · intro k _; simp [List.length_take, hu_len]; omega
  · intro k₁ _ k₂ _ h
    have hl := congrArg (fun v : {x // x ∈ F.vertices} ↦ v.1.length) h
    simp only [List.length_take, hu_len] at hl; exact Fin.ext (by omega)
  · intro v hv; obtain ⟨_, hv_lt, hv_eq⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨v.1.length, hv_lt⟩, Finset.mem_univ _, Subtype.ext hv_eq.symm⟩
  · intro _ _; rfl

/-- Exact radius-$R$ ball law formula for `kestenTreeMeasure`: for every radius $R \in \mathbb{N}$
and every finite multitype tree $F$ of depth $\le R$ with $\mathrm{rootType}(F) = i_0$,
$\widehat{\mathbb{P}}^{(i_0)}(\mathrm{truncTree}_R(T) = F) =
r_{i_0}^{-1} \Bigl(\sum_{|u| = R} r_{\mathrm{type}(F, u)}\Bigr)
\prod_{|v| < R} \zeta^{(\mathrm{type}(F, v))}(\mathrm{children}(F, v))$. -/
theorem kestenTreeMeasure_truncTree_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) (R : ℕ) (F : FiniteMultitypeTree ι) (hdepth : F.depth ≤ R)
    (hroot : F.rootType = i₀) :
    kestenTreeMeasure ζ hcrit hirr i₀ {T | truncTree R T = F} =
      ENNReal.ofReal ((multitypeRightPerronVec ζ i₀)⁻¹ *
        (∑ u ∈ F.vertices.attach.filter (fun u ↦ u.1.length = R),
          multitypeRightPerronVec ζ (F.vertexType u.1 u.2)) *
        (∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < R),
          (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal)) := by
  let r := multitypeRightPerronVec ζ
  have hr := multitypeRightPerronVec_pos_of_isCritical hcrit hirr
  cases R with
  | zero => exact kestenTreeMeasure_truncTree_zero_eq ζ hcrit hirr i₀ F hdepth hroot
  | succ m =>
    let S_R := F.vertices.attach.filter fun u ↦ u.1.length = m + 1
    let A (u : S_R) : Set (ℕ → ι × List ι × ℕ) :=
      {spine | ∀ n : Fin (m + 1), spine n.1 =
        spinePathTree F (m + 1) u.1 (Finset.mem_filter.mp u.2).2 n}
    let offS (u : S_R) : Finset (List ℕ × ι) :=
      (F.vertices.attach.filter fun v ↦
        v.1.length < m + 1 ∧ v.1 ≠ u.1.1.take v.1.length).image fun v ↦ (v.1, F.vertexType v.1 v.2)
    let B (u : S_R) : Set (MultitypeEnv ι) :=
      Set.pi (offS u : Set (List ℕ × ι)) fun p ↦ {F.childrenTypes p.1}
    have hmeasA (u : S_R) : MeasurableSet (A u) := by
      have heq : A u = (fun spine (n : Fin (m + 1)) ↦ spine n.1) ⁻¹'
          {spinePathTree F (m + 1) u.1 (Finset.mem_filter.mp u.2).2} := by
        ext spine; simp [A, funext_iff]
      rw [heq]
      exact (measurable_pi_iff.mpr fun n : Fin (m + 1) ↦ measurable_pi_apply n.1)
        (measurableSet_singleton _)
    have hmeasB (u : S_R) : MeasurableSet (B u) :=
      MeasurableSet.pi (Finset.countable_toSet (offS u)) fun _ _ ↦ measurableSet_singleton _
    have hdisj : Pairwise (Function.onFun Disjoint fun u : S_R ↦ A u ×ˢ B u) := by
      intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]
      rintro ⟨spine, ω⟩ ⟨h1, _⟩ ⟨h2, _⟩; apply hne; apply Subtype.ext; apply Subtype.ext
      have hu1 := (Finset.mem_filter.mp u₁.2).2; have hu2 := (Finset.mem_filter.mp u₂.2).2
      refine List.ext_getElem (hu1.trans hu2.symm) fun k hk1 _ ↦ ?_
      exact (congrArg (fun x ↦ x.2.2) (h1 ⟨k, hu1 ▸ hk1⟩)).symm.trans
        (congrArg (fun x ↦ x.2.2) (h2 ⟨k, hu1 ▸ hk1⟩))
    have hsub1 : (⋃ u : S_R, A u ×ˢ B u) ⊆
        (fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦ buildKestenTree i₀ p.1 p.2) ⁻¹'
          {T | truncTree (m + 1) T = F} := by
      rintro ⟨spine, ω⟩ hp; rw [mem_iUnion] at hp; rcases hp with ⟨u, hA, hB⟩
      exact kesten_ball_subset_of_path i₀ m F hdepth hroot u.1 (Finset.mem_filter.mp u.2).2 hA hB
    have hsub2 : {p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι |
          IsValidKestenSpine i₀ p.1 ∧ truncTree (m + 1) (buildKestenTree i₀ p.1 p.2) = F} ⊆
        ⋃ u : S_R, A u ×ˢ B u := by
      rintro ⟨spine, ω⟩ ⟨hvalid, htrunc⟩
      obtain ⟨u, hu_len, hA, hB⟩ := kesten_valid_ball_subset i₀ m F hvalid htrunc
      exact mem_iUnion.mpr ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu_len⟩⟩, hA, hB⟩
    let μ := (kestenSpineLaw ζ hcrit hirr i₀).prod (multitypeEnvMeasure ζ)
    have hmeas_pre : μ ((fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
        buildKestenTree i₀ p.1 p.2) ⁻¹' {T | truncTree (m + 1) T = F}) =
        μ (⋃ u : S_R, A u ×ˢ B u) := by
      refine le_antisymm ?_ (measure_mono hsub1)
      have heq_ae : μ ((fun p : (ℕ → ι × List ι × ℕ) × MultitypeEnv ι ↦
          buildKestenTree i₀ p.1 p.2) ⁻¹' {T | truncTree (m + 1) T = F}) =
          μ {p | IsValidKestenSpine i₀ p.1 ∧
            truncTree (m + 1) (buildKestenTree i₀ p.1 p.2) = F} :=
        measure_congr ((ae_prod_isValidKestenSpine ζ hcrit hirr i₀).mono fun _ hp ↦ by simp [hp])
      rw [heq_ae]; exact measure_mono hsub2
    rw [kestenTreeMeasure_def,
      Measure.map_apply (measurable_buildKestenTree i₀) (measurableSet_truncTree_eq (m + 1) F),
      hmeas_pre, measure_iUnion hdisj fun u ↦ (hmeasA u).prod (hmeasB u), tsum_fintype]
    have hterm (u : S_R) : μ (A u ×ˢ B u) = ENNReal.ofReal ((r i₀)⁻¹ *
        r (F.vertexType u.1.1 u.1.2) *
        ∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < m + 1),
          (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal) := by
      have hA_eq := kestenSpineLaw_cylinder_eq ζ hcrit hirr i₀ m F hroot u.1
        (Finset.mem_filter.mp u.2).2
      have hB_eq : multitypeEnvMeasure ζ (B u) =
          ENNReal.ofReal (∏ v ∈ F.vertices.attach.filter (fun v ↦
            v.1.length < m + 1 ∧ v.1 ≠ u.1.1.take v.1.length),
            (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal) := by
        let subV := F.vertices.attach.filter fun v ↦
          v.1.length < m + 1 ∧ v.1 ≠ u.1.1.take v.1.length
        have hinj : Function.Injective (fun v : {x // x ∈ F.vertices} ↦
            (v.1, F.vertexType v.1 v.2)) := fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
        rw [multitypeEnvMeasure_def]
        change Measure.infinitePi (fun p : List ℕ × ι ↦ (ζ p.2).toMeasure)
          (Set.pi (offS u : Set (List ℕ × ι)) fun p ↦ {F.childrenTypes p.1}) = _
        rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
        dsimp only [offS]; rw [Finset.prod_image fun _ _ _ _ h ↦ hinj h]
        have hprod_eq : (∏ v ∈ subV, (ζ (F.vertexType v.1 v.2)).toMeasure {F.childrenTypes v.1}) =
            ∏ v ∈ subV,
              ENNReal.ofReal (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal :=
          Finset.prod_congr rfl fun v _ ↦ by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              ENNReal.ofReal_toReal ((ζ _).apply_ne_top _)]
        rw [hprod_eq, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      rw [Measure.prod_prod, hA_eq, hB_eq]
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr i₀).le) (hr _).le)
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))]
      congr 1; rw [mul_assoc]; congr 1
      have hsplit := Finset.prod_filter_mul_prod_filter_not
        (F.vertices.attach.filter fun v ↦ v.1.length < m + 1)
        (fun v ↦ v.1 = u.1.1.take v.1.length)
        (fun v ↦ (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal)
      rw [Finset.filter_filter, Finset.filter_filter] at hsplit
      simpa only [ne_eq] using hsplit
    simp_rw [hterm]
    rw [Finset.univ_eq_attach, Finset.sum_attach S_R fun u ↦ ENNReal.ofReal ((r i₀)⁻¹ *
      r (F.vertexType u.1 u.2) * ∏ v ∈ F.vertices.attach.filter (fun v ↦ v.1.length < m + 1),
        (ζ (F.vertexType v.1 v.2) (F.childrenTypes v.1)).toReal)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (hr i₀).le) (hr _).le) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))]
    congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Under `kestenTreeMeasure ζ hcrit hirr i₀`, the root `[]` has at least one child with
probability $1$: `kestenTreeMeasure ζ hcrit hirr i₀ {T | T.outdegree [] = 0} = 0`. -/
theorem kestenTreeMeasure_radius_one_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (hcrit : IsCriticalMultitype ζ) (hirr : IsIrreducibleMultitype ζ)
    (i₀ : ι) :
    kestenTreeMeasure ζ hcrit hirr i₀ {T | T.outdegree [] = 0} = 0 := by
  have hae_root : ∀ᵐ T ∂kestenTreeMeasure ζ hcrit hirr i₀, T.rootType = i₀ := by
    rw [kestenTreeMeasure_def, ae_map_iff (measurable_buildKestenTree i₀).aemeasurable]
    · exact .of_forall fun p ↦ rootType_buildKestenTree i₀ p.1 p.2
    · have heq : {T : MultitypePlaneTree ι | T.rootType = i₀} =
          (fun T : MultitypePlaneTree ι ↦ T.label []) ⁻¹' {some i₀} := by
        ext T; simp [MultitypePlaneTree.label_nil]
      rw [heq]
      refine ((measurable_pi_apply []).comp (comap_measurable MultitypePlaneTree.label)) ?_
      simpa using Option.measurableEmbedding_some.measurableSet_image' (measurableSet_singleton i₀)
  have hsub : {T : MultitypePlaneTree ι | T.outdegree [] = 0} ∩ {T | T.rootType = i₀} ⊆
      {T : MultitypePlaneTree ι | truncTree 1 T = FiniteMultitypeTree.singleVertex i₀} := by
    rintro T ⟨hout, hroot⟩
    change T.outdegree [] = 0 at hout; change T.rootType = i₀ at hroot
    apply FiniteMultitypeTree.ext; intro u; rw [label_truncTree]
    cases u with
    | nil => simp [T.label_nil, hroot]
    | cons k rest =>
      cases rest with
      | nil =>
        have hnot : [k] ∉ T.vertices := by rw [T.singleton_mem_vertices_iff, hout]; omega
        simp [(T.label_eq_none_iff [k]).mpr hnot]
      | cons _ _ => simp
  have hnull : kestenTreeMeasure ζ hcrit hirr i₀
      ({T : MultitypePlaneTree ι | T.outdegree [] = 0} ∩ {T | T.rootType = i₀}) = 0 := by
    refine le_antisymm ((measure_mono hsub).trans_eq ?_) bot_le
    rw [kestenTreeMeasure_truncTree_eq ζ hcrit hirr i₀ 1 (FiniteMultitypeTree.singleVertex i₀)
      (by simp) (by simp), singleVertex_filter_length_eq_one]
    simp
  have hcompl : kestenTreeMeasure ζ hcrit hirr i₀ ({T | T.rootType = i₀}ᶜ) = 0 := by
    rwa [ae_iff] at hae_root
  exact (measure_inter_conull hcompl).symm.trans hnull

end SpineChainAndMeasure

end KestenTree

/-! ### 3. Conditioned multitype BGW measures and local tree convergence -/

section ConditionedLocal

/-- Multitype Bienaymé–Galton–Watson tree measure rooted at type `j` conditioned on the finite
tree event $\sum_{i \in \iota} \gamma_i N_i(T) = q$. -/
noncomputable def conditionedMultitypeBGWMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (j : ι) (q : ℕ) :
    Measure (MultitypePlaneTree ι) :=
  (multitypeBGWMeasure ζ j)[| {T : MultitypePlaneTree ι |
    T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q}]

theorem conditionedMultitypeBGWMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (j : ι) (q : ℕ) :
    conditionedMultitypeBGWMeasure ζ γ j q =
      (multitypeBGWMeasure ζ j)[| {T : MultitypePlaneTree ι |
        T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q}] := by rfl

/-- Whenever the conditioning event has strictly positive probability,
`conditionedMultitypeBGWMeasure` is a probability measure. -/
theorem isProbabilityMeasure_conditionedMultitypeBGWMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ζ : ι → PMF (List ι)) (γ : ι → ℕ) (j : ι) (q : ℕ)
    (hpos : 0 < multitypeBGWMeasure ζ j
      {T : MultitypePlaneTree ι | T.IsFinite ∧ ∑ i : ι, γ i * T.typeCount i = q}) :
    IsProbabilityMeasure (conditionedMultitypeBGWMeasure ζ γ j q) := by
  rw [conditionedMultitypeBGWMeasure_def]; exact cond_isProbabilityMeasure hpos.ne'

/-- Local weak convergence of measures on `MultitypePlaneTree ι`: convergence on every radius-$r$
ball cylinder `{T | truncTree r T = F}`. -/
def TendstoLocalTree {ι : Type*} [MeasurableSpace ι]
    (μs : ℕ → Measure (MultitypePlaneTree ι)) (μ : Measure (MultitypePlaneTree ι)) : Prop :=
  ∀ (r : ℕ) (F : FiniteMultitypeTree ι),
    Tendsto (fun n ↦ μs n {T | truncTree r T = F}) atTop (𝓝 (μ {T | truncTree r T = F}))

theorem tendstoLocalTree_def {ι : Type*} [MeasurableSpace ι]
    (μs : ℕ → Measure (MultitypePlaneTree ι))
    (μ : Measure (MultitypePlaneTree ι)) :
    TendstoLocalTree μs μ ↔
      ∀ (r : ℕ) (F : FiniteMultitypeTree ι),
        Tendsto (fun n ↦ μs n {T | truncTree r T = F}) atTop (𝓝 (μ {T | truncTree r T = F})) :=
  Iff.rfl

@[simp, grind =]
theorem tendstoLocalTree_iff {ι : Type*} [MeasurableSpace ι]
    (μs : ℕ → Measure (MultitypePlaneTree ι))
    (μ : Measure (MultitypePlaneTree ι)) :
    TendstoLocalTree μs μ ↔
      ∀ (r : ℕ) (F : FiniteMultitypeTree ι),
        Tendsto (fun n ↦ μs n {T | truncTree r T = F}) atTop (𝓝 (μ {T | truncTree r T = F})) :=
  Iff.rfl

/-- Cylinder-event convergence extracted from `TendstoLocalTree`. -/
theorem TendstoLocalTree.tendsto_ball {ι : Type*} [MeasurableSpace ι]
    {μs : ℕ → Measure (MultitypePlaneTree ι)}
    {μ : Measure (MultitypePlaneTree ι)} (h : TendstoLocalTree μs μ)
    (r : ℕ) (F : FiniteMultitypeTree ι) :
    Tendsto (fun n ↦ μs n {T | truncTree r T = F}) atTop (𝓝 (μ {T | truncTree r T = F})) := h r F

/-- Real-valued cylinder-event convergence extracted from `TendstoLocalTree` when the limit
measure is finite. -/
theorem TendstoLocalTree.tendsto_real_ball {ι : Type*} [MeasurableSpace ι]
    {μs : ℕ → Measure (MultitypePlaneTree ι)}
    {μ : Measure (MultitypePlaneTree ι)} [IsFiniteMeasure μ] (h : TendstoLocalTree μs μ)
    (r : ℕ) (F : FiniteMultitypeTree ι) :
    Tendsto (fun n ↦ (μs n {T | truncTree r T = F}).toReal) atTop
      (𝓝 ((μ {T | truncTree r T = F}).toReal)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (h r F)

end ConditionedLocal

end ProbabilityTheory
