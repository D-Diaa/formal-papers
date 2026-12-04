module

public import PaperLib.Statistics.Asymptotic.OuterProbability

/-!
# Uniform Stochastic Order Notation ($o_{\mathcal{R}}$ and $O_{\mathcal{R}}$):
# Core and Linear Calculus

This module develops the core uniform-in-parameter outer stochastic order predicates
(`o_{\mathcal{R}}(a)` and `O_{\mathcal{R}}(a)`) over an arbitrary parameter set `ℛ : Set R` and an
arbitrary filter `l : Filter ι`, on possibly varying measurable spaces `(Ω i r, ℱ i r, P i r)`:

1. **Core predicates (`ProbabilityTheory.IsUniformStochasticLittleO`,
   `ProbabilityTheory.IsUniformStochasticBigO`)**: division-free formulations using `ENNReal`
   suprema `⨆ r : ℛ, P i r.1 ...` requiring neither boundedness-above nor nonemptiness of `ℛ`
   nor finiteness of `P i r`, together with strict-inequality and probability-normalized
   `ENNReal.toReal` division equivalences.
2. **Pointwise bridges, monotonicity, and linear calculus**: norm-domination transfer
   (`of_norm_le_mul`), bridges to pointwise `ProbabilityTheory.IsOuterLittleO` and
   `ProbabilityTheory.IsOuterBigO`, the inclusion `o_{\mathcal{R}}(a) → O_{\mathcal{R}}(a)`,
   filter/set/rate monotonicity, deterministic bounds, and vector-space linear algebra (`add`,
   `neg`, `sub`, `const_smul`, `smul_fun`).

Multiplicative, division, and finite-product / `EuclideanSpace` calculus lives in
`PaperLib.Probability.StochasticOrder.UniformAsymptoticAlgebra`, while uniform `L^p`/`L^2`
moment criteria and Gaussian separation witnesses live in
`PaperLib.Probability.StochasticOrder.UniformAsymptoticCriteria`.

## Main declarations

- `ProbabilityTheory.IsUniformStochasticLittleO`,
  `ProbabilityTheory.isUniformStochasticLittleO_def`,
  `ProbabilityTheory.isUniformStochasticLittleO_iff`
- `ProbabilityTheory.IsUniformStochasticBigO`, `ProbabilityTheory.isUniformStochasticBigO_def`,
  `ProbabilityTheory.isUniformStochasticBigO_iff`,
  `ProbabilityTheory.isUniformStochasticBigO_iff_lt`,
  `ProbabilityTheory.isUniformStochasticBigO_iff_forall_toReal`,
  `ProbabilityTheory.isUniformStochasticLittleO_atTop_iff_toReal_div`,
  `ProbabilityTheory.isUniformStochasticBigO_atTop_iff_toReal_div`
- `ProbabilityTheory.IsUniformStochasticLittleO.of_norm_le_mul`,
  `ProbabilityTheory.IsUniformStochasticBigO.of_norm_le_mul`,
  `ProbabilityTheory.IsUniformStochasticLittleO.isOuterLittleO`,
  `ProbabilityTheory.IsUniformStochasticBigO.isOuterBigO`,
  `ProbabilityTheory.IsUniformStochasticLittleO.isUniformStochasticBigO`,
  `ProbabilityTheory.IsUniformStochasticLittleO.mono_set`,
  `ProbabilityTheory.IsUniformStochasticBigO.mono_set`,
  `ProbabilityTheory.IsUniformStochasticLittleO.mono_filter`,
  `ProbabilityTheory.IsUniformStochasticBigO.mono_filter`,
  `ProbabilityTheory.isUniformStochasticLittleO_empty`,
  `ProbabilityTheory.isUniformStochasticBigO_empty`,
  `ProbabilityTheory.IsUniformStochasticLittleO.mono_rate`,
  `ProbabilityTheory.IsUniformStochasticBigO.mono_rate`
- `ProbabilityTheory.isUniformStochasticLittleO_of_norm_le`,
  `ProbabilityTheory.isUniformStochasticLittleO_of_deterministic`,
  `ProbabilityTheory.isUniformStochasticBigO_of_norm_le`,
  `ProbabilityTheory.isUniformStochasticBigO_of_deterministic`
- `ProbabilityTheory.IsUniformStochasticLittleO.add`,
  `ProbabilityTheory.IsUniformStochasticLittleO.neg`,
  `ProbabilityTheory.IsUniformStochasticLittleO.sub`,
  `ProbabilityTheory.IsUniformStochasticLittleO.const_smul`,
  `ProbabilityTheory.IsUniformStochasticLittleO.smul_fun`,
  `ProbabilityTheory.IsUniformStochasticBigO.add`, `ProbabilityTheory.IsUniformStochasticBigO.neg`,
  `ProbabilityTheory.IsUniformStochasticBigO.sub`,
  `ProbabilityTheory.IsUniformStochasticBigO.const_smul`,
  `ProbabilityTheory.IsUniformStochasticBigO.smul_fun`
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Definitions

variable {R E : Type*} [SeminormedAddCommGroup E]

section GeneralFilter

variable {ι : Type*} {Ω : ι → R → Type*} [∀ i r, MeasurableSpace (Ω i r)]

/-- Uniform-in-parameter outer stochastic little-oh `X_{i,r} = o_{\mathcal{R}}(a_{i,r})`:
for every `ε > 0`, the supremum over `r ∈ ℛ` of `P i r {‖X i r‖ > ε * |a i r|}` converges to `0`
along `l`. Uses `ENNReal` suprema so no `BddAbove` or finiteness hypotheses are needed. -/
def IsUniformStochasticLittleO (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω‖}) l (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsUniformStochasticLittleO`. -/
theorem isUniformStochasticLittleO_def (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticLittleO l ℛ P X a =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω‖}) l (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem isUniformStochasticLittleO_iff (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticLittleO l ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ ⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω‖}) l (𝓝 0) :=
  Iff.rfl

/-- Uniform-in-parameter outer stochastic big-oh `X_{i,r} = O_{\mathcal{R}}(a_{i,r})`:
for every `ε > 0`, there exists `M > 0` such that eventually along `l`, the supremum over
`r ∈ ℛ` of `P i r {‖X i r‖ > M * |a i r|}` is at most `ENNReal.ofReal ε`. -/
def IsUniformStochasticBigO (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, ⨆ r : ℛ, P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖} ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `ProbabilityTheory.IsUniformStochasticBigO`. -/
theorem isUniformStochasticBigO_def (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticBigO l ℛ P X a =
      (∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l,
            ⨆ r : ℛ, P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖} ≤ ENNReal.ofReal ε) := by
  rfl

@[simp, grind =]
theorem isUniformStochasticBigO_iff (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticBigO l ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l,
            ⨆ r : ℛ, P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖} ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Strict-inequality characterization of `ProbabilityTheory.IsUniformStochasticBigO`. -/
theorem isUniformStochasticBigO_iff_lt (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r))
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticBigO l ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l,
            ⨆ r : ℛ, P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖} < ENNReal.ofReal ε := by
  rw [isUniformStochasticBigO_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hev⟩ := h (ε / 2) (half_pos hε)
    exact ⟨M, hM, hev.mono fun _ hi ↦
      hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩
  · obtain ⟨M, hM, hev⟩ := h ε hε
    exact ⟨M, hM, hev.mono fun _ hi ↦ hi.le⟩

/-- Pointwise `ENNReal.toReal` characterization of `ProbabilityTheory.IsUniformStochasticBigO`
when every `P i r` is a finite measure. -/
theorem isUniformStochasticBigO_iff_forall_toReal
    (l : Filter ι) (ℛ : Set R) (P : ∀ i r, Measure (Ω i r)) [∀ i r, IsFiniteMeasure (P i r)]
    (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticBigO l ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in l, ∀ r ∈ ℛ, (P i r {ω | M * |a i r| < ‖X i r ω‖}).toReal < ε := by
  rw [isUniformStochasticBigO_iff_lt]
  constructor
  · intro h ε hε
    obtain ⟨M, hM, hev⟩ := h ε hε
    refine ⟨M, hM, hev.mono fun i hi r hr ↦ ENNReal.toReal_lt_of_lt_ofReal
      ((le_iSup (fun s : ℛ ↦ P i s.1 {ω | M * |a i s.1| < ‖X i s.1 ω‖}) ⟨r, hr⟩).trans_lt hi)⟩
  · intro h ε hε
    obtain ⟨M, hM, hev⟩ := h (ε / 2) (half_pos hε)
    refine ⟨M, hM, hev.mono fun i hi ↦ ?_⟩
    have hsup : ⨆ r : ℛ, P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖} ≤ ENNReal.ofReal (ε / 2) := by
      refine iSup_le fun r ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hi r.1 r.2).le
    exact hsup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

end GeneralFilter

section AtTop

variable {Ω : ℕ → R → Type*} [∀ n r, MeasurableSpace (Ω n r)]

/-- Equivalence between `IsUniformStochasticLittleO` along `atTop` with positive rates and
real-valued suprema of normalized tail probabilities under probability measures. -/
theorem isUniformStochasticLittleO_atTop_iff_toReal_div
    (ℛ : Set R) (P : ∀ n r, Measure (Ω n r)) [∀ n r, IsProbabilityMeasure (P n r)]
    (X : ∀ n r, Ω n r → E) {a : ℕ → R → ℝ} (ha : ∀ n, ∀ r ∈ ℛ, 0 < a n r) :
    IsUniformStochasticLittleO atTop ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ⨆ r : ℛ, (P n r.1 {ω | ε < ‖X n r.1 ω‖ / a n r.1}).toReal)
          atTop (𝓝 0) := by
  rw [isUniformStochasticLittleO_iff]
  refine forall₂_congr fun ε hε ↦ ?_
  have hset : ∀ n, ∀ r : ℛ,
      {ω | ε * |a n r.1| < ‖X n r.1 ω‖} = {ω | ε < ‖X n r.1 ω‖ / a n r.1} := fun n r ↦ by
    ext ω; simp only [mem_ofPred_eq, abs_of_pos (ha n r.1 r.2), lt_div_iff₀ (ha n r.1 r.2)]
  have hsup_eq : ∀ n,
      (⨆ r : ℛ, P n r.1 {ω | ε * |a n r.1| < ‖X n r.1 ω‖}).toReal =
        ⨆ r : ℛ, (P n r.1 {ω | ε < ‖X n r.1 ω‖ / a n r.1}).toReal := fun n ↦ by
    simp_rw [hset n]; exact ENNReal.toReal_iSup fun _ ↦ measure_ne_top _ _
  have hle_one : ∀ n, (⨆ r : ℛ, P n r.1 {ω | ε * |a n r.1| < ‖X n r.1 ω‖}) ≤ 1 := fun _ ↦
    iSup_le fun _ ↦ prob_le_one
  constructor
  · intro ht
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [ENNReal.toReal_zero] at hto
    exact hto.congr fun n ↦ hsup_eq n
  · intro ht
    have hofReal : Tendsto
        (fun n ↦ ENNReal.ofReal (⨆ r : ℛ, (P n r.1 {ω | ε < ‖X n r.1 ω‖ / a n r.1}).toReal))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    refine hofReal.congr fun n ↦ ?_
    rw [← hsup_eq n, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one n))]

/-- Equivalence between `IsUniformStochasticBigO` along `atTop` with positive rates and the
explicit `(M, N)` real-valued division bound under finite (in particular probability) measures. -/
theorem isUniformStochasticBigO_atTop_iff_toReal_div
    (ℛ : Set R) (P : ∀ n r, Measure (Ω n r)) [∀ n r, IsFiniteMeasure (P n r)]
    (X : ∀ n r, Ω n r → E) {a : ℕ → R → ℝ} (ha : ∀ n, ∀ r ∈ ℛ, 0 < a n r) :
    IsUniformStochasticBigO atTop ℛ P X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ ℛ,
          (P n r {ω | M < ‖X n r ω‖ / a n r}).toReal < ε := by
  rw [isUniformStochasticBigO_iff_forall_toReal]
  refine forall₂_congr fun ε hε ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  rw [eventually_atTop]
  refine exists_congr fun N ↦ forall₂_congr fun n _ ↦ forall₂_congr fun r hr ↦ ?_
  have hset : {ω | M * |a n r| < ‖X n r ω‖} = {ω | M < ‖X n r ω‖ / a n r} := by
    ext ω; simp only [mem_ofPred_eq, abs_of_pos (ha n r hr), lt_div_iff₀ (ha n r hr)]
  rw [hset]

end AtTop

end Definitions

section BridgesAndLinear

variable {ι R : Type*} {Ω : ι → R → Type*} [∀ i r, MeasurableSpace (Ω i r)]
  {E : Type*} [SeminormedAddCommGroup E]

private theorem tendsto_iSup_of_le_const {l : Filter ι} (ℛ : Set R)
    {f : ι → ℛ → ℝ≥0∞} {g : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, ∀ r : ℛ, f i r ≤ g i)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ r : ℛ, f i r) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ zero_le) (hle.mono fun _ hi ↦ iSup_le hi)

private theorem iSup_measure_union_le_ofReal {Ω₀ : R → Type*} [∀ r, MeasurableSpace (Ω₀ r)]
    (ℛ : Set R) (P : ∀ r, Measure (Ω₀ r)) (A B C : ∀ r : ℛ, Set (Ω₀ r.1))
    (hsub : ∀ r : ℛ, A r ⊆ B r ∪ C r) {ε : ℝ} (hε : 0 < ε)
    (hB : ⨆ r : ℛ, P r.1 (B r) ≤ ENNReal.ofReal (ε / 2))
    (hC : ⨆ r : ℛ, P r.1 (C r) ≤ ENNReal.ofReal (ε / 2)) :
    ⨆ r : ℛ, P r.1 (A r) ≤ ENNReal.ofReal ε := by
  have hsup : ⨆ r : ℛ, P r.1 (A r) ≤ (⨆ r : ℛ, P r.1 (B r)) + ⨆ r : ℛ, P r.1 (C r) :=
    iSup_le fun r ↦ ((measure_mono (hsub r)).trans (measure_union_le _ _)).trans
      (add_le_add (le_iSup (fun s : ℛ ↦ P s.1 (B s)) r) (le_iSup (fun s : ℛ ↦ P s.1 (C s)) r))
  calc
    ⨆ r : ℛ, P r.1 (A r) ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      hsup.trans (add_le_add hB hC)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Norm-domination transfer for `IsUniformStochasticLittleO`: if `X = o_{\mathcal{R}}(a)` and
`‖Y i r ω‖ ≤ C * ‖X i r ω‖` uniformly on `ℛ` eventually along `l`, then `Y = o_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {Y : ∀ i r, Ω i r → F} {a : ι → R → ℝ} {C : ℝ} (hC : 0 < C)
    (h : IsUniformStochasticLittleO l ℛ P X a)
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ∀ ω, ‖Y i r ω‖ ≤ C * ‖X i r ω‖) :
    IsUniformStochasticLittleO l ℛ P Y a := by
  rw [isUniformStochasticLittleO_iff] at h ⊢
  intro ε hε
  refine tendsto_iSup_of_le_const ℛ (hle.mono fun i hi r ↦ ?_) (h (ε / C) (div_pos hε hC))
  have hsub : {ω | ε * |a i r.1| < ‖Y i r.1 ω‖} ⊆
      {ω | (ε / C) * |a i r.1| < ‖X i r.1 ω‖} := fun ω hω ↦ by
    have hlt : ε * |a i r.1| < C * ‖X i r.1 ω‖ := hω.trans_le (hi r.1 r.2 ω)
    change (ε / C) * |a i r.1| < ‖X i r.1 ω‖
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hC, mul_comm ‖X i r.1 ω‖ C]
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | (ε / C) * |a i s.1| < ‖X i s.1 ω‖}) r)

/-- Norm-domination transfer for `IsUniformStochasticBigO`: if `X = O_{\mathcal{R}}(a)` and
`‖Y i r ω‖ ≤ C * ‖X i r ω‖` uniformly on `ℛ` eventually along `l`, then `Y = O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticBigO.of_norm_le_mul {F : Type*} [SeminormedAddCommGroup F]
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {Y : ∀ i r, Ω i r → F} {a : ι → R → ℝ} {C : ℝ} (hC : 0 < C)
    (h : IsUniformStochasticBigO l ℛ P X a)
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ∀ ω, ‖Y i r ω‖ ≤ C * ‖X i r ω‖) :
    IsUniformStochasticBigO l ℛ P Y a := by
  rw [isUniformStochasticBigO_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  refine ⟨C * M, mul_pos hC hM, (hev.and hle).mono fun i ⟨hi, hlei⟩ ↦
    (iSup_le fun r ↦ ?_).trans hi⟩
  have hsub : {ω | (C * M) * |a i r.1| < ‖Y i r.1 ω‖} ⊆
      {ω | M * |a i r.1| < ‖X i r.1 ω‖} := fun ω hω ↦ by
    have hlt : C * (M * |a i r.1|) < C * ‖X i r.1 ω‖ := by
      rw [← mul_assoc]; exact hω.trans_le (hlei r.1 r.2 ω)
    exact (mul_lt_mul_iff_right₀ hC).mp hlt
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | M * |a i s.1| < ‖X i s.1 ω‖}) r)

/-- Pointwise specialization: if `X` is `o_{\mathcal{R}}(a)` uniformly on `ℛ` and `r ∈ ℛ`, then
`X · r` is `o_{\mathbb{P}^*}(a · r)`. -/
theorem IsUniformStochasticLittleO.isOuterLittleO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a) {r : R} (hr : r ∈ ℛ) :
    IsOuterLittleO l (fun i ↦ P i r) (fun i ↦ X i r) (fun i ↦ a i r) := by
  rw [isOuterLittleO_iff]
  rw [isUniformStochasticLittleO_iff] at h
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ ↦ zero_le) fun i ↦
      le_iSup (fun s : ℛ ↦ P i s.1 {ω | ε * |a i s.1| < ‖X i s.1 ω‖}) ⟨r, hr⟩

/-- Pointwise specialization: if `X` is `O_{\mathcal{R}}(a)` uniformly on `ℛ` and `r ∈ ℛ`, then
`X · r` is `O_{\mathbb{P}^*}(a · r)`. -/
theorem IsUniformStochasticBigO.isOuterBigO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticBigO l ℛ P X a) {r : R} (hr : r ∈ ℛ) :
    IsOuterBigO l (fun i ↦ P i r) (fun i ↦ X i r) (fun i ↦ a i r) := by
  rw [isOuterBigO_iff]
  rw [isUniformStochasticBigO_iff] at h
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  exact ⟨M, hM, hev.mono fun i hi ↦
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | M * |a i s.1| < ‖X i s.1 ω‖}) ⟨r, hr⟩).trans hi⟩

/-- Every `o_{\mathcal{R}}(a)` family is `O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.isUniformStochasticBigO
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a) :
    IsUniformStochasticBigO l ℛ P X a := by
  rw [isUniformStochasticBigO_iff]
  rw [isUniformStochasticLittleO_iff] at h
  intro ε hε
  exact ⟨1, one_pos,
    ((h 1 one_pos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono fun _ hi ↦ hi.le⟩

/-- Subset monotonicity for `IsUniformStochasticLittleO`. -/
theorem IsUniformStochasticLittleO.mono_set
    {l : Filter ι} {ℛ₁ ℛ₂ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticLittleO l ℛ₂ P X a) (hℛ : ℛ₁ ⊆ ℛ₂) :
    IsUniformStochasticLittleO l ℛ₁ P X a := by
  rw [isUniformStochasticLittleO_iff] at h ⊢
  intro ε hε
  refine tendsto_iSup_of_le_const ℛ₁ (Eventually.of_forall fun i r ↦ ?_) (h ε hε)
  exact le_iSup (fun s : ℛ₂ ↦ P i s.1 {ω | ε * |a i s.1| < ‖X i s.1 ω‖}) ⟨r.1, hℛ r.2⟩

/-- Subset monotonicity for `IsUniformStochasticBigO`. -/
theorem IsUniformStochasticBigO.mono_set
    {l : Filter ι} {ℛ₁ ℛ₂ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticBigO l ℛ₂ P X a) (hℛ : ℛ₁ ⊆ ℛ₂) :
    IsUniformStochasticBigO l ℛ₁ P X a := by
  rw [isUniformStochasticBigO_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  refine ⟨M, hM, hev.mono fun i hi ↦ (iSup_le fun r : ℛ₁ ↦ ?_).trans hi⟩
  exact le_iSup (fun s : ℛ₂ ↦ P i s.1 {ω | M * |a i s.1| < ‖X i s.1 ω‖}) ⟨r.1, hℛ r.2⟩

/-- Filter monotonicity for `IsUniformStochasticLittleO`. -/
theorem IsUniformStochasticLittleO.mono_filter
    {l l' : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a) (hl : l' ≤ l) :
    IsUniformStochasticLittleO l' ℛ P X a := by
  rw [isUniformStochasticLittleO_iff] at h ⊢
  exact fun ε hε ↦ (h ε hε).mono_left hl

/-- Filter monotonicity for `IsUniformStochasticBigO`. -/
theorem IsUniformStochasticBigO.mono_filter
    {l l' : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticBigO l ℛ P X a) (hl : l' ≤ l) :
    IsUniformStochasticBigO l' ℛ P X a := by
  rw [isUniformStochasticBigO_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  exact ⟨M, hM, hev.filter_mono hl⟩

/-- Every family is vacuously `o_∅(a)` on the empty parameter set. -/
theorem isUniformStochasticLittleO_empty
    (l : Filter ι) (P : ∀ i r, Measure (Ω i r)) (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticLittleO l (∅ : Set R) P X a := by
  rw [isUniformStochasticLittleO_iff]
  intro _ _; simp [tendsto_const_nhds]

/-- Every family is vacuously `O_∅(a)` on the empty parameter set. -/
theorem isUniformStochasticBigO_empty
    (l : Filter ι) (P : ∀ i r, Measure (Ω i r)) (X : ∀ i r, Ω i r → E) (a : ι → R → ℝ) :
    IsUniformStochasticBigO l (∅ : Set R) P X a := by
  rw [isUniformStochasticBigO_iff]
  intro _ _; exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩

private theorem mul_abs_lt_of_abs_le {a b C M nx : ℝ}
    (hM : 0 ≤ M) (hC : |a| ≤ C * |b|) (h : M * max C 1 * |b| < nx) :
    M * |a| < nx := by
  have h1 : |a| ≤ max C 1 * |b| :=
    hC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  exact ((mul_le_mul_of_nonneg_left h1 hM).trans_eq (mul_assoc M _ _).symm).trans_lt h

/-- Rate monotonicity for `IsUniformStochasticLittleO`: if `X = o_{\mathcal{R}}(a)` and
`|a i r| ≤ C * |b i r|` uniformly on `ℛ` eventually along `l`, then `X = o_{\mathcal{R}}(b)`. -/
theorem IsUniformStochasticLittleO.mono_rate
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a b : ι → R → ℝ} {C : ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a)
    (hC : ∀ᶠ i in l, ∀ r ∈ ℛ, |a i r| ≤ C * |b i r|) :
    IsUniformStochasticLittleO l ℛ P X b := by
  rw [isUniformStochasticLittleO_iff] at h ⊢
  intro ε hε
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  refine tendsto_iSup_of_le_const ℛ (hC.mono fun i hi r ↦ ?_) (h (ε / K) (div_pos hε hKpos))
  have hsub : {ω | ε * |b i r.1| < ‖X i r.1 ω‖} ⊆
      {ω | (ε / K) * |a i r.1| < ‖X i r.1 ω‖} := fun ω hω ↦ by
    have hKeq : (ε / K) * max C 1 * |b i r.1| = ε * |b i r.1| := by
      rw [show max C 1 = K from rfl, div_mul_cancel₀ _ hKpos.ne']
    exact mul_abs_lt_of_abs_le (div_pos hε hKpos).le (hi r.1 r.2) (by rwa [hKeq])
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | (ε / K) * |a i s.1| < ‖X i s.1 ω‖}) r)

/-- Rate monotonicity for `IsUniformStochasticBigO`: if `X = O_{\mathcal{R}}(a)` and
`|a i r| ≤ C * |b i r|` uniformly on `ℛ` eventually along `l`, then `X = O_{\mathcal{R}}(b)`. -/
theorem IsUniformStochasticBigO.mono_rate
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a b : ι → R → ℝ} {C : ℝ}
    (h : IsUniformStochasticBigO l ℛ P X a)
    (hC : ∀ᶠ i in l, ∀ r ∈ ℛ, |a i r| ≤ C * |b i r|) :
    IsUniformStochasticBigO l ℛ P X b := by
  rw [isUniformStochasticBigO_iff] at h ⊢
  intro ε hε
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  obtain ⟨M, hM, hev⟩ := h ε hε
  refine ⟨M * K, mul_pos hM hKpos, (hev.and hC).mono fun i ⟨hi, hCi⟩ ↦
    (iSup_le fun r : ℛ ↦ ?_).trans hi⟩
  have hsub : {ω | (M * K) * |b i r.1| < ‖X i r.1 ω‖} ⊆
      {ω | M * |a i r.1| < ‖X i r.1 ω‖} := fun ω hω ↦
    mul_abs_lt_of_abs_le hM.le (hCi r.1 r.2) hω
  exact (measure_mono hsub).trans
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | M * |a i s.1| < ‖X i s.1 ω‖}) r)

/-- Pointwise norm domination by `c i * |a i r|` with `c → 0` yields `o_{\mathcal{R}}(a)`. -/
theorem isUniformStochasticLittleO_of_norm_le
    {l : Filter ι} {ℛ : Set R} (P : ∀ i r, Measure (Ω i r))
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0))
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ∀ ω, ‖X i r ω‖ ≤ c i * |a i r|) :
    IsUniformStochasticLittleO l ℛ P X a := by
  rw [isUniformStochasticLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ i in l, (⨆ r : ℛ, P i r.1 {ω | ε * |a i r.1| < ‖X i r.1 ω‖}) = 0 := by
    refine ((hc.eventually (Iio_mem_nhds hε)).and hle).mono fun i ⟨hci, hlei⟩ ↦ ?_
    have hempty : ∀ r : ℛ, {ω | ε * |a i r.1| < ‖X i r.1 ω‖} = ∅ := fun r ↦ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hlei r.1 r.2 ω).trans (mul_le_mul_of_nonneg_right hci.le (abs_nonneg _))
    simp [hempty]
  exact tendsto_const_nhds.congr' (hev.mono fun _ hi ↦ hi.symm)

/-- Deterministic family dominated by `c i * |a i r|` with `c → 0` is `o_{\mathcal{R}}(a)`. -/
theorem isUniformStochasticLittleO_of_deterministic
    {l : Filter ι} {ℛ : Set R} (P : ∀ i r, Measure (Ω i r))
    (f : ι → R → E) {a : ι → R → ℝ} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0))
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ‖f i r‖ ≤ c i * |a i r|) :
    IsUniformStochasticLittleO l ℛ P (fun i r _ ↦ f i r) a :=
  isUniformStochasticLittleO_of_norm_le P hc (hle.mono fun _ hi r hr _ ↦ hi r hr)

/-- Pointwise norm domination by `C * |a i r|` yields `O_{\mathcal{R}}(a)`. -/
theorem isUniformStochasticBigO_of_norm_le
    {l : Filter ι} {ℛ : Set R} (P : ∀ i r, Measure (Ω i r))
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {C : ℝ}
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ∀ ω, ‖X i r ω‖ ≤ C * |a i r|) :
    IsUniformStochasticBigO l ℛ P X a := by
  rw [isUniformStochasticBigO_iff]
  intro _ _
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), hle.mono fun i hi ↦ ?_⟩
  have hempty : ∀ r : ℛ, {ω | max C 1 * |a i r.1| < ‖X i r.1 ω‖} = ∅ := fun r ↦ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hi r.1 r.2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  simp [hempty]

/-- Deterministic family dominated by `C * |a i r|` is `O_{\mathcal{R}}(a)`. -/
theorem isUniformStochasticBigO_of_deterministic
    {l : Filter ι} {ℛ : Set R} (P : ∀ i r, Measure (Ω i r))
    (f : ι → R → E) {a : ι → R → ℝ} {C : ℝ}
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ, ‖f i r‖ ≤ C * |a i r|) :
    IsUniformStochasticBigO l ℛ P (fun i r _ ↦ f i r) a :=
  isUniformStochasticBigO_of_norm_le P (hle.mono fun _ hi r hr _ ↦ hi r hr)

/-- Sum of two `o_{\mathcal{R}}(a)` families is `o_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.add
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P Y a) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ X i r ω + Y i r ω) a := by
  rw [isUniformStochasticLittleO_iff] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto
      (fun i ↦ (⨆ r : ℛ, P i r.1 {ω | (ε / 2) * |a i r.1| < ‖X i r.1 ω‖}) +
        (⨆ r : ℛ, P i r.1 {ω | (ε / 2) * |a i r.1| < ‖Y i r.1 ω‖})) l (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_iSup_of_le_const ℛ (Eventually.of_forall fun i r ↦ ?_) hsum
  have hsub : {ω | ε * |a i r.1| < ‖X i r.1 ω + Y i r.1 ω‖} ⊆
      {ω | (ε / 2) * |a i r.1| < ‖X i r.1 ω‖} ∪
        {ω | (ε / 2) * |a i r.1| < ‖Y i r.1 ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    linarith [norm_add_le (X i r.1 ω) (Y i r.1 ω),
      show ε * |a i r.1| < ‖X i r.1 ω + Y i r.1 ω‖ from hω, hnot.1, hnot.2]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | (ε / 2) * |a i s.1| < ‖X i s.1 ω‖}) r)
    (le_iSup (fun s : ℛ ↦ P i s.1 {ω | (ε / 2) * |a i s.1| < ‖Y i s.1 ω‖}) r))

/-- Negation preserves `o_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.neg
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ -X i r ω) a := by
  simpa [isUniformStochasticLittleO_iff, norm_neg] using h

/-- Difference of two `o_{\mathcal{R}}(a)` families is `o_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.sub
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (hX : IsUniformStochasticLittleO l ℛ P X a)
    (hY : IsUniformStochasticLittleO l ℛ P Y a) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ X i r ω - Y i r ω) a := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant real scalar multiple of an `o_{\mathcal{R}}(a)` family remains `o_{\mathcal{R}}(a)`.
-/
theorem IsUniformStochasticLittleO.const_smul
    [NormedSpace ℝ E] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (c : ℝ) (h : IsUniformStochasticLittleO l ℛ P X a) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ c • X i r ω) a := by
  by_cases hc : c = 0
  · subst hc
    exact isUniformStochasticLittleO_of_norm_le P tendsto_const_nhds
      (Eventually.of_forall fun _ _ _ _ ↦ by simp)
  · exact h.of_norm_le_mul (norm_pos_iff.mpr hc)
      (Eventually.of_forall fun _ _ _ _ ↦ by rw [norm_smul])

/-- Uniformly bounded deterministic scalar multiplier preserves `o_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticLittleO.smul_fun
    [NormedSpace ℝ E] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {c : ι → R → ℝ} {C : ℝ}
    (h : IsUniformStochasticLittleO l ℛ P X a)
    (hc : ∀ᶠ i in l, ∀ r ∈ ℛ, |c i r| ≤ C) :
    IsUniformStochasticLittleO l ℛ P (fun i r ω ↦ c i r • X i r ω) a := by
  refine h.of_norm_le_mul (lt_of_lt_of_le one_pos (le_max_right C 1))
    (hc.mono fun i hi r hr ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hi r hr).trans (le_max_left C 1)) (norm_nonneg _)

/-- Sum of two `O_{\mathcal{R}}(a)` families is `O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticBigO.add
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y a) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ X i r ω + Y i r ω) a := by
  rw [isUniformStochasticBigO_iff] at hX hY ⊢
  intro ε hε
  obtain ⟨MX, hMX, hevX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY, hevY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MX + MY, add_pos hMX hMY, (hevX.and hevY).mono fun i ⟨hiX, hiY⟩ ↦ ?_⟩
  refine iSup_measure_union_le_ofReal ℛ (P i)
    (fun r ↦ {ω | (MX + MY) * |a i r.1| < ‖X i r.1 ω + Y i r.1 ω‖})
    (fun r ↦ {ω | MX * |a i r.1| < ‖X i r.1 ω‖})
    (fun r ↦ {ω | MY * |a i r.1| < ‖Y i r.1 ω‖}) (fun r ω hω ↦ ?_) hε hiX hiY
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
  linarith [norm_add_le (X i r.1 ω) (Y i r.1 ω),
    show (MX + MY) * |a i r.1| < ‖X i r.1 ω + Y i r.1 ω‖ from hω, hnot.1, hnot.2]

/-- Negation preserves `O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticBigO.neg
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (h : IsUniformStochasticBigO l ℛ P X a) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ -X i r ω) a := by
  simpa [isUniformStochasticBigO_iff, norm_neg] using h

/-- Difference of two `O_{\mathcal{R}}(a)` families is `O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticBigO.sub
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X Y : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (hX : IsUniformStochasticBigO l ℛ P X a)
    (hY : IsUniformStochasticBigO l ℛ P Y a) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ X i r ω - Y i r ω) a := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant real scalar multiple of an `O_{\mathcal{R}}(a)` family remains `O_{\mathcal{R}}(a)`.
-/
theorem IsUniformStochasticBigO.const_smul
    [NormedSpace ℝ E] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (c : ℝ) (h : IsUniformStochasticBigO l ℛ P X a) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ c • X i r ω) a := by
  by_cases hc : c = 0
  · subst hc
    exact isUniformStochasticBigO_of_norm_le P (C := 0)
      (Eventually.of_forall fun _ _ _ _ ↦ by simp)
  · exact h.of_norm_le_mul (norm_pos_iff.mpr hc)
      (Eventually.of_forall fun _ _ _ _ ↦ by rw [norm_smul])

/-- Uniformly bounded deterministic scalar multiplier preserves `O_{\mathcal{R}}(a)`. -/
theorem IsUniformStochasticBigO.smul_fun
    [NormedSpace ℝ E] {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {c : ι → R → ℝ} {C : ℝ}
    (h : IsUniformStochasticBigO l ℛ P X a)
    (hc : ∀ᶠ i in l, ∀ r ∈ ℛ, |c i r| ≤ C) :
    IsUniformStochasticBigO l ℛ P (fun i r ω ↦ c i r • X i r ω) a := by
  refine h.of_norm_le_mul (lt_of_lt_of_le one_pos (le_max_right C 1))
    (hc.mono fun i hi r hr ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hi r hr).trans (le_max_left C 1)) (norm_nonneg _)

end BridgesAndLinear

end ProbabilityTheory
