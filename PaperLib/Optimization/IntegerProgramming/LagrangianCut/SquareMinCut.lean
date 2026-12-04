module

public import PaperLib.Optimization.IntegerProgramming.LagrangianCut.Basic

/-!
# Square-Minimization Cuts (SMCs) for Binary Lagrangian Decomposition

Optimization infrastructure over `ℝ` developing square-minimization cuts (SMCs;
Yang--Rhodes--Yang--Roald--Ntaimo 2023) for binary two-stage stochastic mixed-integer programs:

1. **SMC feasible set and quadratic slope objective**: `smcFeasibleSet f zHat v₀`, the
   `δ`-tolerance superlevel set `smcDeltaFeasibleSet f zHat δ`, and the squared Euclidean slope
   norm `smcNormSq lam = ∑ i, lam i ^ 2`, with continuity, nonnegativity, and zero
   characterization.
2. **Convexity, closedness, nonemptiness, existence, and uniqueness**: `convex_smcFeasibleSet`,
   `isClosed_smcFeasibleSet`, `smcFeasibleSet_nonempty`, `smcDeltaFeasibleSet_nonempty`,
   `existsUnique_smc_minimizer` (and `existsUnique_smcDelta_minimizer`), equivalence with minimizing
   `Real.sqrt (smcNormSq lam)` (`isMinOn_sqrt_smcNormSq_iff`), and the canonical choice
   `smcMinimizer` with its `_spec`, `_mem`, `_isMinOn`, `_le`, `_eq_of_isMinOn`, and exact-dual
   dominance API.
3. **Cut validity, exactness at `δ = 0`, and finite decomposition convergence**:
   `isBendersCut_smc`, anchor exactness and global dual optimality `smc_tight_of_eq`, and finite
   termination `smc_delta_zero_finite_termination` of binary Lagrangian decomposition using SMC
   cuts at `δ = 0`.
4. **Sharpness and steep-vs-flat witnesses**: `exists_smc_not_tight_of_delta_pos` (`δ > 0`
   produces a unique SMC minimizer with strictly non-tight anchor cut height `(1 - δ) * f zHat`)
   and `exists_nontrivial_smc_strictly_flatter_than_steep` (on `Fin 1 → ℝ`, the SMC minimizer
   `![-17 / 10]` dominates a steeper exact multiplier `![-5]` in slope norm and recovers `f ![1]`
   exactly).

## Main declarations

- **SMC feasible sets & objective**: `smcFeasibleSet`, `smcFeasibleSet_def`,
  `mem_smcFeasibleSet_iff`, `smcDeltaFeasibleSet`, `smcDeltaFeasibleSet_def`,
  `mem_smcDeltaFeasibleSet_iff`, `smcNormSq`, `smcNormSq_def`, `smcNormSq_apply`,
  `smcNormSq_nonneg`, `smcNormSq_eq_zero_iff`, `continuous_smcNormSq`.
- **Existence, uniqueness & canonical minimizer**: `convex_smcFeasibleSet`,
  `isClosed_smcFeasibleSet`, `smcFeasibleSet_nonempty`, `smcDeltaFeasibleSet_nonempty`,
  `isMinOn_sqrt_smcNormSq_iff`, `existsUnique_smc_minimizer`, `existsUnique_smcDelta_minimizer`,
  `smcMinimizer`, `smcMinimizer_def`, `smcMinimizer_spec`, `smcMinimizer_mem`,
  `smcMinimizer_isMinOn`, `smcMinimizer_le`, `smcMinimizer_le_of_lagrangianRelaxation_eq`,
  `smcMinimizer_eq_of_isMinOn`.
- **Cut validity, exactness & finite convergence**: `isBendersCut_smc`, `smc_tight_of_eq`,
  `smc_delta_zero_finite_termination`.
- **Sharpness & steep-vs-flat witnesses**: `exists_smc_not_tight_of_delta_pos`,
  `exists_nontrivial_smc_strictly_flatter_than_steep`.
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### 1. Square-minimization cut feasible set and objective -/

section SMCDefs

variable {ι : Type*} [Fintype ι]

/-- Square-minimization cut (SMC) feasible multiplier set at anchor `zHat` and target cut height
`v₀`, consisting of all dual multipliers `lam : ι → ℝ` whose binary Lagrangian relaxation value
is at least `v₀`. -/
def smcFeasibleSet (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) : Set (ι → ℝ) :=
  {lam : ι → ℝ | v₀ ≤ lagrangianRelaxation f zHat lam}

lemma smcFeasibleSet_def (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) :
    smcFeasibleSet f zHat v₀ = {lam : ι → ℝ | v₀ ≤ lagrangianRelaxation f zHat lam} := by rfl

@[simp, grind =] lemma mem_smcFeasibleSet_iff {f : (ι → ℝ) → ℝ} {zHat lam : ι → ℝ} {v₀ : ℝ} :
    lam ∈ smcFeasibleSet f zHat v₀ ↔ v₀ ≤ lagrangianRelaxation f zHat lam := by rfl

/-- `δ`-tolerance square-minimization cut feasible set at anchor `zHat`, requiring
`lagrangianRelaxation f zHat lam ≥ (1 - δ) * f zHat`. -/
def smcDeltaFeasibleSet (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  smcFeasibleSet f zHat ((1 - δ) * f zHat)

lemma smcDeltaFeasibleSet_def (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (δ : ℝ) :
    smcDeltaFeasibleSet f zHat δ = smcFeasibleSet f zHat ((1 - δ) * f zHat) := by rfl

@[simp, grind =] lemma mem_smcDeltaFeasibleSet_iff {f : (ι → ℝ) → ℝ} {zHat lam : ι → ℝ} {δ : ℝ} :
    lam ∈ smcDeltaFeasibleSet f zHat δ ↔
      (1 - δ) * f zHat ≤ lagrangianRelaxation f zHat lam := by rfl

/-- Squared Euclidean slope norm `∑ i, lam i ^ 2` minimized in the SMC problem. -/
def smcNormSq (lam : ι → ℝ) : ℝ := ∑ i : ι, lam i ^ 2

lemma smcNormSq_def (lam : ι → ℝ) : smcNormSq lam = ∑ i : ι, lam i ^ 2 := by rfl

@[simp, grind =] lemma smcNormSq_apply (lam : ι → ℝ) : smcNormSq lam = ∑ i : ι, lam i ^ 2 := by rfl

/-- The squared Euclidean slope norm `smcNormSq lam` is always nonnegative. -/
theorem smcNormSq_nonneg (lam : ι → ℝ) : 0 ≤ smcNormSq lam :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)

/-- The squared Euclidean slope norm `smcNormSq lam` vanishes if and only if `lam = 0`. -/
theorem smcNormSq_eq_zero_iff {lam : ι → ℝ} : smcNormSq lam = 0 ↔ lam = 0 := by
  rw [smcNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (lam i))]
  simp [funext_iff]

/-- The squared Euclidean slope norm `lam ↦ smcNormSq lam` is continuous on `ι → ℝ`. -/
theorem continuous_smcNormSq : Continuous (smcNormSq : (ι → ℝ) → ℝ) := by
  change Continuous fun lam : ι → ℝ ↦ ∑ i : ι, lam i ^ 2
  fun_prop

end SMCDefs

/-! ### 2. Convexity, closedness, nonemptiness, existence, and uniqueness -/

section SMCExistence

variable {ι : Type*} [Fintype ι]

/-- The SMC feasible set `smcFeasibleSet f zHat v₀` is convex as a superlevel set of the concave
binary Lagrangian relaxation function `lam ↦ lagrangianRelaxation f zHat lam`. -/
theorem convex_smcFeasibleSet (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) :
    Convex ℝ (smcFeasibleSet f zHat v₀) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab
  rw [mem_smcFeasibleSet_iff] at h₁ h₂ ⊢
  have hConc := (concaveOn_lagrangianRelaxation f zHat).2 (Set.mem_univ lam₁)
    (Set.mem_univ lam₂) ha hb hab
  simp only [smul_eq_mul] at hConc
  have hLin : v₀ = a * v₀ + b * v₀ := by rw [← add_mul, hab, one_mul]
  have h₁' := mul_le_mul_of_nonneg_left h₁ ha
  have h₂' := mul_le_mul_of_nonneg_left h₂ hb
  linarith

/-- The SMC feasible set `smcFeasibleSet f zHat v₀` is closed as a preimage of `Set.Ici v₀` under
the continuous map `lagrangianRelaxation f zHat`. -/
theorem isClosed_smcFeasibleSet (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) :
    IsClosed (smcFeasibleSet f zHat v₀) :=
  isClosed_Ici.preimage (continuous_lagrangianRelaxation f zHat)

/-- Whenever `zHat` is binary and `v₀ ≤ f zHat`, `smcFeasibleSet f zHat v₀` is nonempty (certified
by Zou--Ahmed--Sun strong duality). -/
theorem smcFeasibleSet_nonempty (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) : (smcFeasibleSet f zHat v₀).Nonempty := by
  obtain ⟨lamStar, hEq, _⟩ := exists_lagrangianRelaxation_eq_self f hzHat
  exact ⟨lamStar, mem_smcFeasibleSet_iff.mpr (hEq ▸ hv₀)⟩

/-- Whenever `zHat` is binary, `0 ≤ δ`, and `0 ≤ f zHat`, the `δ`-tolerance SMC feasible set
`smcDeltaFeasibleSet f zHat δ` is nonempty. -/
theorem smcDeltaFeasibleSet_nonempty (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : 0 ≤ f zHat) : (smcDeltaFeasibleSet f zHat δ).Nonempty :=
  smcFeasibleSet_nonempty f hzHat (by nlinarith)

/-- Minimizing the Euclidean slope norm `Real.sqrt (smcNormSq lam)` over `S` is equivalent to
minimizing the squared slope norm `smcNormSq lam` over `S`. -/
theorem isMinOn_sqrt_smcNormSq_iff {S : Set (ι → ℝ)} {lamStar : ι → ℝ} :
    IsMinOn (fun lam ↦ Real.sqrt (smcNormSq lam)) S lamStar ↔ IsMinOn smcNormSq S lamStar := by
  refine ⟨fun h lam hlam ↦ ?_, fun h lam hlam ↦ Real.sqrt_le_sqrt (h hlam)⟩
  exact (Real.sqrt_le_sqrt_iff (smcNormSq_nonneg lam)).mp (h hlam)

/-- **Existence and uniqueness of the SMC multiplier**: whenever `zHat` is binary and `v₀ ≤ f zHat`,
there exists a unique multiplier `lamStar ∈ smcFeasibleSet f zHat v₀` minimizing `smcNormSq` over
`smcFeasibleSet f zHat v₀`. -/
theorem existsUnique_smc_minimizer (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) :
    ∃! lamStar ∈ smcFeasibleSet f zHat v₀,
      IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) lamStar := by
  obtain ⟨lam₀, hlam₀⟩ := smcFeasibleSet_nonempty f hzHat hv₀
  let M₀ : ℝ := smcNormSq lam₀
  let K : Set (ι → ℝ) := smcFeasibleSet f zHat v₀ ∩ {lam : ι → ℝ | smcNormSq lam ≤ M₀}
  have hKNe : K.Nonempty :=
    ⟨lam₀, hlam₀, by change smcNormSq lam₀ ≤ M₀; exact le_rfl⟩
  have hKClosed : IsClosed K :=
    (isClosed_smcFeasibleSet f zHat v₀).inter (isClosed_Iic.preimage continuous_smcNormSq)
  let B : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-Real.sqrt M₀) (Real.sqrt M₀)
  have hBCompact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKSubB : K ⊆ B := by
    intro lam hlam i _
    have hiSq : lam i ^ 2 ≤ M₀ :=
      le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)) hlam.2
    have hSqrtSq : lam i ^ 2 ≤ (Real.sqrt M₀) ^ 2 := by
      rwa [Real.sq_sqrt (smcNormSq_nonneg lam₀)]
    exact abs_le_of_sq_le_sq' hSqrtSq (Real.sqrt_nonneg M₀)
  have hKCompact : IsCompact K := hBCompact.of_isClosed_subset hKClosed hKSubB
  obtain ⟨lamStar, hlamStarK, hMinK⟩ :=
    hKCompact.exists_isMinOn hKNe continuous_smcNormSq.continuousOn
  have hMinF : IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) lamStar := by
    intro lam hlam
    by_cases hLe : smcNormSq lam ≤ M₀
    · exact hMinK ⟨hlam, hLe⟩
    · have hLt : M₀ < smcNormSq lam := lt_of_not_ge hLe
      exact le_trans (hMinK ⟨hlam₀, show smcNormSq lam₀ ≤ M₀ from le_rfl⟩) hLt.le
  refine ⟨lamStar, ⟨hlamStarK.1, hMinF⟩, ?_⟩
  intro lam ⟨hlamMem, hlamMin⟩
  have hEqVal : smcNormSq lam = smcNormSq lamStar :=
    le_antisymm (hlamMin hlamStarK.1) (hMinF hlamMem)
  let mid : ι → ℝ := (1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • lamStar
  have hMidMem : mid ∈ smcFeasibleSet f zHat v₀ :=
    (convex_smcFeasibleSet f zHat v₀) hlamMem hlamStarK.1 (by norm_num) (by norm_num) (by norm_num)
  have hMidGe : smcNormSq lamStar ≤ smcNormSq mid := hMinF hMidMem
  have hParallelogram :
      (1 / 4 : ℝ) * smcNormSq (lam - lamStar) =
        (1 / 2 : ℝ) * smcNormSq lam + (1 / 2 : ℝ) * smcNormSq lamStar - smcNormSq mid := by
    simp only [smcNormSq_apply, mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hDiffLe : smcNormSq (lam - lamStar) ≤ 0 := by linarith
  have hDiffEq : smcNormSq (lam - lamStar) = 0 := le_antisymm hDiffLe (smcNormSq_nonneg _)
  exact sub_eq_zero.mp (smcNormSq_eq_zero_iff.mp hDiffEq)

/-- Existence and uniqueness of the `δ`-tolerance SMC multiplier whenever `zHat` is binary,
`0 ≤ δ`, and `0 ≤ f zHat`. -/
theorem existsUnique_smcDelta_minimizer (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : 0 ≤ f zHat) :
    ∃! lamStar ∈ smcDeltaFeasibleSet f zHat δ,
      IsMinOn smcNormSq (smcDeltaFeasibleSet f zHat δ) lamStar :=
  existsUnique_smc_minimizer f hzHat (by nlinarith)

/-- Canonical minimum-Euclidean-norm SMC dual multiplier for `(f, zHat, v₀)`, chosen via
uniqueness when a unique minimizer on `smcFeasibleSet f zHat v₀` exists (and `0` otherwise). -/
noncomputable def smcMinimizer (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) : ι → ℝ :=
  @dite (ι → ℝ)
    (∃ lamStar ∈ smcFeasibleSet f zHat v₀, IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) lamStar)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

lemma smcMinimizer_def (f : (ι → ℝ) → ℝ) (zHat : ι → ℝ) (v₀ : ℝ) :
    smcMinimizer f zHat v₀ =
      @dite (ι → ℝ)
        (∃ lamStar ∈ smcFeasibleSet f zHat v₀,
          IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) lamStar)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) := by rfl

/-- Specification of `smcMinimizer`: whenever `zHat` is binary and `v₀ ≤ f zHat`,
`smcMinimizer f zHat v₀` is feasible in `smcFeasibleSet f zHat v₀` and minimizes `smcNormSq`. -/
theorem smcMinimizer_spec (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) :
    smcMinimizer f zHat v₀ ∈ smcFeasibleSet f zHat v₀ ∧
      IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) (smcMinimizer f zHat v₀) := by
  have hEx := (existsUnique_smc_minimizer f hzHat hv₀).exists
  rw [smcMinimizer_def, dite_eq_left hEx]
  exact Classical.choose_spec hEx

/-- Whenever `zHat` is binary and `v₀ ≤ f zHat`,
`smcMinimizer f zHat v₀ ∈ smcFeasibleSet f zHat v₀`. -/
theorem smcMinimizer_mem (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) :
    smcMinimizer f zHat v₀ ∈ smcFeasibleSet f zHat v₀ :=
  (smcMinimizer_spec f hzHat hv₀).1

/-- Whenever `zHat` is binary and `v₀ ≤ f zHat`, `smcMinimizer f zHat v₀` minimizes `smcNormSq` on
`smcFeasibleSet f zHat v₀`. -/
theorem smcMinimizer_isMinOn (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) :
    IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) (smcMinimizer f zHat v₀) :=
  (smcMinimizer_spec f hzHat hv₀).2

/-- Slope-norm dominance of `smcMinimizer`: for every feasible multiplier
`lam ∈ smcFeasibleSet f zHat v₀`, `smcNormSq (smcMinimizer f zHat v₀) ≤ smcNormSq lam`. -/
theorem smcMinimizer_le (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) {lam : ι → ℝ} (hlam : lam ∈ smcFeasibleSet f zHat v₀) :
    smcNormSq (smcMinimizer f zHat v₀) ≤ smcNormSq lam :=
  smcMinimizer_isMinOn f hzHat hv₀ hlam

/-- Slope-norm dominance over any exact dual maximizer: if
`lagrangianRelaxation f zHat lam = f zHat` and `v₀ ≤ f zHat`, then
`smcNormSq (smcMinimizer f zHat v₀) ≤ smcNormSq lam`. -/
theorem smcMinimizer_le_of_lagrangianRelaxation_eq (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ}
    (hzHat : IsBinaryVec zHat) {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) {lam : ι → ℝ}
    (hExact : lagrangianRelaxation f zHat lam = f zHat) :
    smcNormSq (smcMinimizer f zHat v₀) ≤ smcNormSq lam :=
  smcMinimizer_le f hzHat hv₀ (mem_smcFeasibleSet_iff.mpr (hExact ▸ hv₀))

/-- Uniqueness characterization of `smcMinimizer`: any `lam ∈ smcFeasibleSet f zHat v₀` minimizing
`smcNormSq` on `smcFeasibleSet f zHat v₀` equals `smcMinimizer f zHat v₀`. -/
theorem smcMinimizer_eq_of_isMinOn (f : (ι → ℝ) → ℝ) {zHat : ι → ℝ} (hzHat : IsBinaryVec zHat)
    {v₀ : ℝ} (hv₀ : v₀ ≤ f zHat) {lam : ι → ℝ} (hlam : lam ∈ smcFeasibleSet f zHat v₀)
    (hMin : IsMinOn smcNormSq (smcFeasibleSet f zHat v₀) lam) :
    smcMinimizer f zHat v₀ = lam :=
  (existsUnique_smc_minimizer f hzHat hv₀).unique (smcMinimizer_spec f hzHat hv₀) ⟨hlam, hMin⟩

end SMCExistence

/-! ### 3. Cut validity, exactness at `δ = 0`, and finite convergence -/

section SMCCutsAndConvergence

variable {ι : Type*} [Fintype ι]

/-- Any feasible SMC multiplier `lam ∈ smcFeasibleSet f zHat v₀` yields valid Benders optimality
cuts on `{z | IsBinaryVec z}` with both intercepts `lagrangianRelaxation f zHat lam` and `v₀`,
each evaluating to at least `v₀` at the anchor `zHat`. -/
theorem isBendersCut_smc {f : (ι → ℝ) → ℝ} {zHat lam : ι → ℝ} {v₀ : ℝ}
    (hlam : lam ∈ smcFeasibleSet f zHat v₀) :
    IsBendersCut {z : ι → ℝ | IsBinaryVec z} f
      (lagrangianCut (lagrangianRelaxation f zHat lam) lam zHat) ∧
    IsBendersCut {z : ι → ℝ | IsBinaryVec z} f (lagrangianCut v₀ lam zHat) ∧
    v₀ ≤ lagrangianCut (lagrangianRelaxation f zHat lam) lam zHat zHat ∧
    v₀ ≤ lagrangianCut v₀ lam zHat zHat := by
  have hv : v₀ ≤ lagrangianRelaxation f zHat lam := mem_smcFeasibleSet_iff.mp hlam
  refine ⟨isBendersCut_lagrangianCut f zHat lam, lagrangianCut_isBendersCut_of_le hv, ?_, ?_⟩
  · simpa using hv
  · simp

/-- Exactness at `v₀ = f zHat` (equivalently `δ = 0`): any multiplier
`lamStar ∈ smcFeasibleSet f zHat v₀` closes the duality gap at `zHat`, globally maximizes
`lagrangianRelaxation f zHat`, and produces a cut that is tight at `zHat`. -/
theorem smc_tight_of_eq {f : (ι → ℝ) → ℝ} {zHat lamStar : ι → ℝ} {v₀ : ℝ}
    (hzHat : IsBinaryVec zHat) (hv₀ : v₀ = f zHat)
    (hlam : lamStar ∈ smcFeasibleSet f zHat v₀) :
    lagrangianRelaxation f zHat lamStar = f zHat ∧
      IsMaxOn (lagrangianRelaxation f zHat) Set.univ lamStar ∧
      lagrangianCut (lagrangianRelaxation f zHat lamStar) lamStar zHat zHat = f zHat := by
  have hGe : f zHat ≤ lagrangianRelaxation f zHat lamStar := hv₀ ▸ mem_smcFeasibleSet_iff.mp hlam
  have hEq : lagrangianRelaxation f zHat lamStar = f zHat :=
    le_antisymm (lagrangianRelaxation_le_self f hzHat lamStar) hGe
  refine ⟨hEq, fun lam _ ↦ hEq ▸ lagrangianRelaxation_le_self f hzHat lam, ?_⟩
  rw [lagrangianCut_self, hEq]

end SMCCutsAndConvergence

/-- Finite convergence of binary Lagrangian decomposition using `δ = 0` SMC cuts: specializing
`lagrangian_decomposition_finite_termination` with multipliers
`smcMinimizer (f ω) zHat (f ω zHat)` and intercepts `lagrangianRelaxation (f ω) zHat lamStar`
gives monotone lower bounds, antitone upper bounds, non-repetition of non-terminal states
(`nonterm.ncard ≤ 2 ^ Fintype.card ι₀`), exact termination by step `T ≤ 2 ^ Fintype.card ι₀`,
and relative-gap containment. -/
theorem smc_delta_zero_finite_termination
    {Ω ι₀ ι X κ₀ : Type*} [Fintype Ω] [Fintype ι₀] [Fintype ι]
    {P : Set X} {c : X → ℝ} {p : Ω → ℝ}
    {stateOf : X → ι₀ → ℝ} {proj : Ω → (ι₀ → ℝ) → (ι → ℝ)}
    {f : Ω → (ι → ℝ) → ℝ} {cuts₀ : κ₀ → Ω → (ι → ℝ) → ℝ}
    {x : ℕ → X} {V : ℕ → Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω)
    (hState : ∀ x' ∈ P, IsBinaryVec (stateOf x'))
    (hProj : ∀ ω z, IsBinaryVec z → IsBinaryVec (proj ω z))
    (hCuts₀ : ∀ k₀ ω, IsBendersCut {z | IsBinaryVec z} (f ω) (cuts₀ k₀ ω))
    (hFeas : ∀ t, LagrangianMasterFeasible P
      (Sum.elim
        (fun k₀ ω x' ↦ cuts₀ k₀ ω (proj ω (stateOf x')))
        (fun k : Fin t ↦ fun ω x' ↦
          let zHat := proj ω (stateOf (x k.val))
          let lamStar := smcMinimizer (f ω) zHat (f ω zHat)
          lagrangianCut (lagrangianRelaxation (f ω) zHat lamStar) lamStar zHat
            (proj ω (stateOf x'))))
      (x t) (V t))
    (hMin : ∀ t, IsMinOn
      (fun q : X × (Ω → ℝ) ↦ lagrangianMasterObj c p q.1 q.2)
      (masterCutFeasibleSet P
        (Sum.elim
          (fun k₀ ω x' ↦ cuts₀ k₀ ω (proj ω (stateOf x')))
          (fun k : Fin t ↦ fun ω x' ↦
            let zHat := proj ω (stateOf (x k.val))
            let lamStar := smcMinimizer (f ω) zHat (f ω zHat)
            lagrangianCut (lagrangianRelaxation (f ω) zHat lamStar) lamStar zHat
              (proj ω (stateOf x')))))
      (x t, V t)) :
    let stepCost : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Ω, p ω * f ω (proj ω (stateOf (x t)))
    let lb : ℕ → ℝ := fun t ↦ c (x t) + ∑ ω : Ω, p ω * V t ω
    let ub : ℕ → ℝ := fun t ↦
      (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) stepCost
    let nonterm : Set ℕ := {t | lb t < ub t}
    Monotone lb ∧ Antitone ub ∧ (∀ t, lb t ≤ stepCost t) ∧ (∀ t, ub t ≤ stepCost t) ∧
      Set.InjOn (fun t ↦ stateOf (x t)) nonterm ∧ nonterm.Finite ∧
      nonterm.ncard ≤ 2 ^ Fintype.card ι₀ ∧
      (∃ T ≤ 2 ^ Fintype.card ι₀, lb T = ub T ∧ lb T = stepCost T ∧
        IsMinOn (fun x' ↦ c x' + ∑ ω : Ω, p ω * f ω (proj ω (stateOf x'))) P (x T)) ∧
      ((∀ t, 0 ≤ stepCost t) → ∀ {ε : ℝ}, 0 ≤ ε → {t | ε * ub t < ub t - lb t} ⊆ nonterm) := by
  have hCutValid : ∀ t ω, IsBendersCut {z | IsBinaryVec z} (f ω)
      (lagrangianCut
        (lagrangianRelaxation (f ω) (proj ω (stateOf (x t)))
          (smcMinimizer (f ω) (proj ω (stateOf (x t))) (f ω (proj ω (stateOf (x t))))))
        (smcMinimizer (f ω) (proj ω (stateOf (x t))) (f ω (proj ω (stateOf (x t)))))
        (proj ω (stateOf (x t)))) := fun t ω ↦
    isBendersCut_lagrangianCut (f ω) (proj ω (stateOf (x t))) _
  have hCutTight : ∀ t ω,
      lagrangianCut
        (lagrangianRelaxation (f ω) (proj ω (stateOf (x t)))
          (smcMinimizer (f ω) (proj ω (stateOf (x t))) (f ω (proj ω (stateOf (x t))))))
        (smcMinimizer (f ω) (proj ω (stateOf (x t))) (f ω (proj ω (stateOf (x t)))))
        (proj ω (stateOf (x t))) (proj ω (stateOf (x t))) =
        f ω (proj ω (stateOf (x t))) := fun t ω ↦ by
    have hzHat := hProj ω _ (hState (x t) (lagrangianMasterFeasible_iff.mp (hFeas t)).1)
    exact (smc_tight_of_eq hzHat rfl (smcMinimizer_mem (f ω) hzHat le_rfl)).2.2
  exact lagrangian_decomposition_finite_termination hp hState hProj hCuts₀
    hCutValid hCutTight hFeas hMin

/-! ### 4. Sharpness and steep-vs-flat SMC witnesses -/

section SMCWitnesses

private lemma fin1_isBinaryVec_cases {z : Fin 1 → ℝ} (hz : IsBinaryVec z) :
    z = ![0] ∨ z = ![1] := by
  rcases hz 0 with h0 | h0
  · exact Or.inl (by ext i; fin_cases i; exact h0)
  · exact Or.inr (by ext i; fin_cases i; exact h0)

private lemma fin1_isBinaryVec_0 : IsBinaryVec (![0] : Fin 1 → ℝ) :=
  fun i ↦ by fin_cases i; simp [isBinary_iff]

private lemma fin1_isBinaryVec_1 : IsBinaryVec (![1] : Fin 1 → ℝ) :=
  fun i ↦ by fin_cases i; simp [isBinary_iff]

private lemma fin1_lagrangianRelaxation_zero (f : (Fin 1 → ℝ) → ℝ) (lam : Fin 1 → ℝ) :
    lagrangianRelaxation f ![0] lam = min (f ![0]) (f ![1] - lam 0) := by
  refine le_antisymm ?_ (le_lagrangianRelaxation f ![0] lam fun z hz ↦ ?_)
  · refine le_min ?_ ?_
    · have h0 := lagrangianRelaxation_le f ![0] lam fin1_isBinaryVec_0
      simpa using h0
    · have h1 := lagrangianRelaxation_le f ![0] lam fin1_isBinaryVec_1
      simpa [dotProduct, sub_eq_add_neg] using h1
  · rcases fin1_isBinaryVec_cases hz with rfl | rfl
    · simp only [sub_self, dotProduct_zero, add_zero, min_le_left]
    · have hDot : lam ⬝ᵥ (![0] - ![1]) = -lam 0 := by
        simp [dotProduct]
      rw [hDot]
      linarith [min_le_right (f ![0]) (f ![1] - lam 0)]

/-- Sharpness witness for `δ > 0`: on `Fin 1 → ℝ` with `f z = 2 * (1 - z 0)`, `zHat = ![0]`, and
`δ = 1 / 2`, the unique SMC minimizer `lamStar = ![-1]` produces a strictly non-tight cut of height
`1 = (1 - δ) * f zHat < 2 = f zHat` at `zHat`. -/
theorem exists_smc_not_tight_of_delta_pos :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (zHat lamStar : Fin 1 → ℝ) (δ : ℝ),
      IsBinaryVec zHat ∧ 0 ≤ f zHat ∧ 0 < δ ∧
      smcMinimizer f zHat ((1 - δ) * f zHat) = lamStar ∧
      lamStar ∈ smcDeltaFeasibleSet f zHat δ ∧
      IsMinOn smcNormSq (smcDeltaFeasibleSet f zHat δ) lamStar ∧
      lagrangianRelaxation f zHat lamStar = (1 - δ) * f zHat ∧
      lagrangianCut (lagrangianRelaxation f zHat lamStar) lamStar zHat zHat < f zHat := by
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ 2 * (1 - z 0)
  let zHat : Fin 1 → ℝ := ![0]
  let lamStar : Fin 1 → ℝ := ![-1]
  let δ : ℝ := 1 / 2
  have hf0 : f zHat = 2 := by norm_num [f, zHat]
  have hf1 : f ![1] = 0 := by norm_num [f]
  have hRelax : ∀ lam : Fin 1 → ℝ, lagrangianRelaxation f zHat lam = min 2 (-lam 0) := fun lam ↦ by
    simpa [zHat, hf0, hf1] using fin1_lagrangianRelaxation_zero f lam
  have hMem : lamStar ∈ smcDeltaFeasibleSet f zHat δ := by
    rw [mem_smcDeltaFeasibleSet_iff, hRelax]
    norm_num [lamStar, hf0, δ]
  have hMin : IsMinOn smcNormSq (smcDeltaFeasibleSet f zHat δ) lamStar := by
    intro lam hlam
    rw [mem_smcDeltaFeasibleSet_iff, hRelax] at hlam
    norm_num [hf0, δ] at hlam
    have hLe : lam 0 ≤ -1 := by linarith
    have hSq : (-1 : ℝ) ^ 2 ≤ (lam 0) ^ 2 := by nlinarith
    simpa [smcNormSq_apply, lamStar] using hSq
  have hEqMin : smcMinimizer f zHat ((1 - δ) * f zHat) = lamStar :=
    smcMinimizer_eq_of_isMinOn f fin1_isBinaryVec_0 (by norm_num [zHat, hf0, δ]) hMem hMin
  have hVal : lagrangianRelaxation f zHat lamStar = (1 - δ) * f zHat := by
    rw [hRelax]
    norm_num [lamStar, hf0, δ]
  refine ⟨f, zHat, lamStar, δ, fin1_isBinaryVec_0, by norm_num [hf0], by norm_num [δ],
    hEqMin, hMem, hMin, hVal, ?_⟩
  rw [lagrangianCut_self, hVal, hf0]
  norm_num [δ]

/-- Steep vs. flat SMC witness on `Fin 1 → ℝ`: with `f ![0] = 3`, `f ![1] = 13 / 10`, `zHat = ![0]`,
and `v₀ = 3` (`δ = 0`), both `lamFlat = ![-17 / 10]` and `lamSteep = ![-5]` are feasible in
`smcFeasibleSet f zHat 3`, `lamFlat` is the unique SMC minimizer with strictly smaller squared slope
norm (`smcNormSq lamFlat < smcNormSq lamSteep`, i.e., `2.89 < 25`), and the resulting SMC cut
recovers `f ![1] = 13 / 10` exactly whereas the steep cut underestimates it at `-2 < 13 / 10`. -/
theorem exists_nontrivial_smc_strictly_flatter_than_steep :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (zHat lamFlat lamSteep : Fin 1 → ℝ),
      IsBinaryVec zHat ∧ f ![0] = 3 ∧ f ![1] = 13 / 10 ∧ zHat = ![0] ∧
      lamFlat ∈ smcFeasibleSet f zHat 3 ∧
      lamSteep ∈ smcFeasibleSet f zHat 3 ∧
      IsMinOn smcNormSq (smcFeasibleSet f zHat 3) lamFlat ∧
      smcMinimizer f zHat 3 = lamFlat ∧
      (∀ lam ∈ smcFeasibleSet f zHat 3,
        IsMinOn smcNormSq (smcFeasibleSet f zHat 3) lam → lam = lamFlat) ∧
      smcNormSq lamFlat < smcNormSq lamSteep ∧
      lagrangianCut 3 lamFlat zHat ![1] = f ![1] ∧
      lagrangianCut 3 lamSteep zHat ![1] = -2 ∧
      lagrangianCut 3 lamSteep zHat ![1] < f ![1] := by
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ 3 - (17 / 10 : ℝ) * z 0
  let zHat : Fin 1 → ℝ := ![0]
  let lamFlat : Fin 1 → ℝ := ![-17 / 10]
  let lamSteep : Fin 1 → ℝ := ![-5]
  have hf0 : f ![0] = 3 := by norm_num [f]
  have hf1 : f ![1] = 13 / 10 := by norm_num [f]
  have hRelax : ∀ lam : Fin 1 → ℝ, lagrangianRelaxation f zHat lam = min 3 (13 / 10 - lam 0) :=
    fun lam ↦ by simpa [zHat, hf0, hf1] using fin1_lagrangianRelaxation_zero f lam
  have hMemFlat : lamFlat ∈ smcFeasibleSet f zHat 3 := by
    rw [mem_smcFeasibleSet_iff, hRelax]
    norm_num [lamFlat]
  have hMemSteep : lamSteep ∈ smcFeasibleSet f zHat 3 := by
    rw [mem_smcFeasibleSet_iff, hRelax]
    norm_num [lamSteep]
  have hMinFlat : IsMinOn smcNormSq (smcFeasibleSet f zHat 3) lamFlat := by
    intro lam hlam
    rw [mem_smcFeasibleSet_iff, hRelax] at hlam
    have hLe : lam 0 ≤ -17 / 10 := by linarith [(le_min_iff.mp hlam).2]
    have hSq : (-17 / 10 : ℝ) ^ 2 ≤ (lam 0) ^ 2 := by nlinarith
    simpa [smcNormSq_apply, lamFlat] using hSq
  have hEqMin : smcMinimizer f zHat 3 = lamFlat :=
    smcMinimizer_eq_of_isMinOn f fin1_isBinaryVec_0 (by norm_num [zHat, hf0]) hMemFlat hMinFlat
  refine ⟨f, zHat, lamFlat, lamSteep, fin1_isBinaryVec_0, hf0, hf1, rfl, hMemFlat, hMemSteep,
    hMinFlat, hEqMin, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hMem hMin
    rw [← smcMinimizer_eq_of_isMinOn f fin1_isBinaryVec_0 (by norm_num [zHat, hf0]) hMem hMin,
      hEqMin]
  · norm_num [smcNormSq_apply, lamFlat, lamSteep]
  · norm_num [lagrangianCut_apply, dotProduct, zHat, lamFlat, hf1]
  · norm_num [lagrangianCut_apply, dotProduct, zHat, lamSteep]
  · norm_num [lagrangianCut_apply, dotProduct, zHat, lamSteep, hf1]

end SMCWitnesses

end PaperLib.Optimization
