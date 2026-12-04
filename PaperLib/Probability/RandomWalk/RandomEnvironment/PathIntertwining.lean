module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Random Walk in Random Environment Carriers and Path Intertwining

Core carriers, local transition functionals, shift-ergodicity characterizations, covariance
positivity estimates, and quenched/annealed Markov-chain intertwining identities for
nearest-neighbor-or-lazy random walks in random environments on $\mathbb{Z}^d$.

## Main definitions
* `stepVec`, `negStepIdx`, `rwreStepSet`, `TransitionSimplex`, `stepProb`, `EnvSpace`,
  `envOriginProj`, `envSubProj`, `envShift`, `envShiftHomeomorph`, `IsShiftStationary`,
  `IsShiftErgodic`, `extendEnvMap`, `IsBalancedEnvMap`, `IsBalancedEnv`, `embeddedEnvMap`,
  `IsEllipticEnvOn`, `IsEllipticEnv`, `IsUniformlyEllipticEnvOn`, `geomMeanEllipticity`,
  `stepDrift`, `localDrift`, `stepCovMatrix`, `localCovMatrix`.
* `quenchedStepKernel`, `quenchedPathLaw`, `quenchedPathKernel`, `annealedJointLaw`,
  `envViewKernel`, `envChainLaw`, `envChainKernel`, `envChainLawOfMeasure`, `envTrajMap`.

## Main results
* `isShiftErgodic_iff_ae_invariant`, `isShiftErgodic_iff_iInter_orbit`,
  `eq_of_isShiftErgodic_of_absolutelyContinuous`, `stepCovMatrix_isSymm`,
  `stepCovMatrix_quadratic_ge`, `stepCovMatrix_posSemidef`, `stepCovMatrix_posDef`.
* `quenchedPathLaw_translate`, `map_envTrajMap_quenchedPathLaw`,
  `map_envTrajMap_annealedJointLaw`, `isStationary_envChainLawOfMeasure_iff`.

## References
* F. Solomon, *Random Walks in a Random Environment*, Ann. Probab. 3 (1975), 1–31.
* S. M. Kozlov, *Russian Math. Surveys* 40 (1985), 73–145; O. Zeitouni, *LNM* 1837 (2004).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Nearest-Neighbor-or-Lazy Step Indexing -/

section StepIndexing
/-- Canonical step vector in $\mathbb{Z}^d$ indexed by `k : Fin (2 * d + 1)`: `0 ↦ 0`,
`i + 1 ↦ Pi.single i 1`, and `i + d + 1 ↦ Pi.single i (-1)`. -/
def stepVec (d : ℕ) (k : Fin (2 * d + 1)) : Fin d → ℤ :=
  if hk0 : k.1 = 0 then 0
  else if hkd : k.1 ≤ d then Pi.single ⟨k.1 - 1, by omega⟩ 1
  else Pi.single ⟨k.1 - d - 1, by omega⟩ (-1)
@[simp, grind =] theorem stepVec_zero (d : ℕ) : stepVec d 0 = 0 := by simp [stepVec]
@[simp, grind =] theorem stepVec_pos_idx {d : ℕ} (i : Fin d) :
    stepVec d ⟨i.1 + 1, by omega⟩ = Pi.single i 1 := by
  simp only [stepVec, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≤ d by omega, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]
@[simp, grind =] theorem stepVec_neg_idx {d : ℕ} (i : Fin d) :
    stepVec d ⟨i.1 + d + 1, by omega⟩ = Pi.single i (-1) := by
  simp only [stepVec, show i.1 + d + 1 ≠ 0 by omega, show ¬ i.1 + d + 1 ≤ d by omega, ↓reduceDIte]
  congr 1; ext; dsimp; omega
/-- Involutive step-reversal permutation on `Fin (2 * d + 1)` fixing `0` and swapping
`i + 1 ↔ i + d + 1`. -/
def negStepIdx (d : ℕ) (k : Fin (2 * d + 1)) : Fin (2 * d + 1) :=
  if k.1 = 0 then 0 else if hkd : k.1 ≤ d then ⟨k.1 + d, by omega⟩
  else ⟨k.1 - d, by omega⟩
/-- Definition of `negStepIdx`. -/
theorem negStepIdx_def (d : ℕ) (k : Fin (2 * d + 1)) : negStepIdx d k = if k.1 = 0 then 0
    else if hkd : k.1 ≤ d then ⟨k.1 + d, by omega⟩ else ⟨k.1 - d, by omega⟩ := by rfl
@[simp, grind =] theorem negStepIdx_zero (d : ℕ) : negStepIdx d 0 = 0 := by simp [negStepIdx]
@[simp, grind =] theorem negStepIdx_pos_idx {d : ℕ} (i : Fin d) :
    negStepIdx d ⟨i.1 + 1, by omega⟩ = ⟨i.1 + d + 1, by omega⟩ := by
  simp only [negStepIdx, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≤ d by omega, ↓reduceIte,
    ↓reduceDIte, Fin.mk.injEq]; omega
@[simp, grind =] theorem negStepIdx_neg_idx {d : ℕ} (i : Fin d) :
    negStepIdx d ⟨i.1 + d + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
  simp only [negStepIdx, show i.1 + d + 1 ≠ 0 by omega, show ¬ i.1 + d + 1 ≤ d by omega,
    ↓reduceIte, ↓reduceDIte, Fin.mk.injEq]; omega
/-- Reversing a step index twice returns the original index. -/
@[simp, grind =] theorem negStepIdx_negStepIdx (d : ℕ) (k : Fin (2 * d + 1)) :
    negStepIdx d (negStepIdx d k) = k := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0; simp
  · by_cases hkd : k.1 ≤ d
    · let i : Fin d := ⟨k.1 - 1, by omega⟩
      have hk : k = ⟨i.1 + 1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk]; simp only [negStepIdx_pos_idx, negStepIdx_neg_idx]
    · let i : Fin d := ⟨k.1 - d - 1, by omega⟩
      have hk : k = ⟨i.1 + d + 1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk]; simp only [negStepIdx_neg_idx, negStepIdx_pos_idx]
/-- Applying `negStepIdx` negates the step vector in $\mathbb{Z}^d$. -/
@[simp, grind =] theorem stepVec_negStepIdx (d : ℕ) (k : Fin (2 * d + 1)) :
    stepVec d (negStepIdx d k) = -stepVec d k := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0; simp
  · by_cases hkd : k.1 ≤ d
    · let i : Fin d := ⟨k.1 - 1, by omega⟩
      have hk : k = ⟨i.1 + 1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk]; simp only [negStepIdx_pos_idx, stepVec_neg_idx, stepVec_pos_idx, Pi.single_neg]
    · let i : Fin d := ⟨k.1 - d - 1, by omega⟩
      have hk : k = ⟨i.1 + d + 1, by omega⟩ := by ext; dsimp [i]; omega
      rw [hk]
      simp only [negStepIdx_neg_idx, stepVec_pos_idx, stepVec_neg_idx, Pi.single_neg, neg_neg]

private lemma stepVec_eq_zero_iff (d : ℕ) (k : Fin (2 * d + 1)) :
    stepVec d k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ hk ▸ stepVec_zero d⟩
  by_contra hk0
  have hv : k.1 ≠ 0 := fun e ↦ hk0 (Fin.ext e)
  by_cases hkd : k.1 ≤ d
  · have := congr_fun h ⟨k.1 - 1, by omega⟩; simp [stepVec, hv, hkd] at this
  · have := congr_fun h ⟨k.1 - d - 1, by omega⟩; simp [stepVec, hv, hkd] at this
/-- The step-vector map `stepVec d : Fin (2 * d + 1) → (Fin d → ℤ)` is injective. -/
theorem stepVec_injective (d : ℕ) : Function.Injective (stepVec d) := by
  intro k₁ k₂ h
  by_cases h10 : k₁ = 0
  · subst h10; exact ((stepVec_eq_zero_iff d k₂).mp (h.symm.trans (stepVec_zero d))).symm
  · have h20 : k₂ ≠ 0 := fun h2 ↦
      h10 ((stepVec_eq_zero_iff d k₁).mp (h.trans (h2 ▸ stepVec_zero d)))
    have hv1 : k₁.1 ≠ 0 := fun e ↦ h10 (Fin.ext e)
    have hv2 : k₂.1 ≠ 0 := fun e ↦ h20 (Fin.ext e)
    by_cases h1d : k₁.1 ≤ d <;> by_cases h2d : k₂.1 ≤ d
    · have h' := congr_fun h ⟨k₁.1 - 1, by omega⟩
      simp only [stepVec, hv1, hv2, h1d, h2d, ↓reduceDIte, Pi.single_eq_same] at h'
      by_cases hi : (⟨k₁.1 - 1, by omega⟩ : Fin d) = ⟨k₂.1 - 1, by omega⟩
      · ext; have := congr_arg Fin.val hi; dsimp at this; omega
      · rw [Pi.single_eq_of_ne hi] at h'; omega
    · have h' := congr_fun h ⟨k₁.1 - 1, by omega⟩
      simp only [stepVec, hv1, hv2, h1d, h2d, ↓reduceDIte, Pi.single_eq_same] at h'
      by_cases hi : (⟨k₁.1 - 1, by omega⟩ : Fin d) = ⟨k₂.1 - d - 1, by omega⟩ <;>
        simp [hi] at h'
    · have h' := congr_fun h ⟨k₁.1 - d - 1, by omega⟩
      simp only [stepVec, hv1, hv2, h1d, h2d, ↓reduceDIte, Pi.single_eq_same] at h'
      by_cases hi : (⟨k₁.1 - d - 1, by omega⟩ : Fin d) = ⟨k₂.1 - 1, by omega⟩ <;>
        simp [hi] at h'
    · have h' := congr_fun h ⟨k₁.1 - d - 1, by omega⟩
      simp only [stepVec, hv1, hv2, h1d, h2d, ↓reduceDIte, Pi.single_eq_same] at h'
      by_cases hi : (⟨k₁.1 - d - 1, by omega⟩ : Fin d) = ⟨k₂.1 - d - 1, by omega⟩
      · ext; have := congr_arg Fin.val hi; dsimp at this; omega
      · rw [Pi.single_eq_of_ne hi] at h'; omega

/-- Finite symmetric set $\{0, \pm e_1, \dots, \pm e_d\} \subset \mathbb{Z}^d$ of allowed RWRE
steps. -/
def rwreStepSet (d : ℕ) : Finset (Fin d → ℤ) := Finset.univ.image (stepVec d)
/-- Definition of `rwreStepSet`. -/
theorem rwreStepSet_def (d : ℕ) : rwreStepSet d = Finset.univ.image (stepVec d) := by rfl

theorem mem_rwreStepSet_iff {d : ℕ} {v : Fin d → ℤ} :
    v ∈ rwreStepSet d ↔ ∃ k, stepVec d k = v := by simp [rwreStepSet]

/-- The step set `rwreStepSet d` has cardinality `2 * d + 1`. -/
@[simp] theorem card_rwreStepSet (d : ℕ) : (rwreStepSet d).card = 2 * d + 1 := by
  rw [rwreStepSet, Finset.card_image_of_injective _ (stepVec_injective d), Finset.card_fin]

/-- The lazy zero step belongs to `rwreStepSet d`. -/
@[simp] theorem zero_mem_rwreStepSet (d : ℕ) : (0 : Fin d → ℤ) ∈ rwreStepSet d :=
  mem_rwreStepSet_iff.mpr ⟨0, stepVec_zero d⟩

/-- The step set `rwreStepSet d` is symmetric under negation. -/
theorem neg_mem_rwreStepSet {d : ℕ} {v : Fin d → ℤ} (hv : v ∈ rwreStepSet d) :
    -v ∈ rwreStepSet d := by
  obtain ⟨k, rfl⟩ := mem_rwreStepSet_iff.mp hv
  exact mem_rwreStepSet_iff.mpr ⟨negStepIdx d k, stepVec_negStepIdx d k⟩

end StepIndexing

/-! ### 2. Transition Simplex and Environment Space -/

section EnvironmentCarriers

/-- Standard `(2 * d)`-dimensional transition probability simplex on `Fin (2 * d + 1)`. -/
abbrev TransitionSimplex (d : ℕ) : Type :=
  { p : Fin (2 * d + 1) → ℝ // (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 }

/-- Nonnegativity of each coordinate of a transition simplex element. -/
theorem TransitionSimplex.nonneg {d : ℕ} (p : TransitionSimplex d) (k : Fin (2 * d + 1)) :
    0 ≤ p.1 k := p.2.1 k

/-- Total-mass normalization of a transition simplex element. -/
theorem TransitionSimplex.sum_eq_one {d : ℕ} (p : TransitionSimplex d) : ∑ k, p.1 k = 1 := p.2.2

/-- Uniform transition vector putting equal mass `(2 * d + 1)⁻¹` on every step. -/
@[expose] def uniformTransitionSimplex (d : ℕ) : TransitionSimplex d where
  val _ := ((2 * d + 1 : ℕ) : ℝ)⁻¹
  property := ⟨fun _ ↦ by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)⟩

/-- `TransitionSimplex d` is nonempty for every dimension `d : ℕ`. -/
theorem nonempty_transitionSimplex (d : ℕ) : Nonempty (TransitionSimplex d) :=
  ⟨uniformTransitionSimplex d⟩

/-- `TransitionSimplex d` is compact for every dimension `d : ℕ`. -/
theorem compactSpace_transitionSimplex (d : ℕ) : CompactSpace (TransitionSimplex d) where
  isCompact_univ := by
    refine (@isCompact_iff_isCompact_univ (Fin (2 * d + 1) → ℝ) _
      { p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 }).mp ?_
    rw [show { p : Fin (2 * d + 1) → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 } =
        (⋂ k, { p : Fin (2 * d + 1) → ℝ | 0 ≤ p k }) ∩ { p | ∑ k, p k = 1 } by ext p; simp]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      ((isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_eq (by fun_prop : Continuous fun p : Fin (2 * d + 1) → ℝ ↦ ∑ k, p k)
          continuous_const))
      (fun p hp k _ ↦ ⟨Set.mem_iInter.mp hp.1 k,
        hp.2 ▸ Finset.single_le_sum (fun j _ ↦ Set.mem_iInter.mp hp.1 j) (Finset.mem_univ k)⟩)

/-- Step transition probability `p(v)` for `p : TransitionSimplex d` and `v : Fin d → ℤ`, returning
`p.1 k` if `v = stepVec d k` and `0` otherwise. -/
def stepProb {d : ℕ} (p : TransitionSimplex d) (v : Fin d → ℤ) : ℝ := by
  classical exact if h : ∃ k, stepVec d k = v then p.1 h.choose else 0

@[simp, grind =] theorem stepProb_stepVec {d : ℕ} (p : TransitionSimplex d)
    (k : Fin (2 * d + 1)) : stepProb p (stepVec d k) = p.1 k := by
  classical
  have hex : ∃ k', stepVec d k' = stepVec d k := ⟨k, rfl⟩
  simp only [stepProb, hex, ↓reduceDIte]; rw [stepVec_injective d hex.choose_spec]
@[simp, grind =] theorem stepProb_zero {d : ℕ} (p : TransitionSimplex d) :
    stepProb p 0 = p.1 0 := by rw [← stepVec_zero d, stepProb_stepVec]
@[simp, grind =] theorem stepProb_single_one {d : ℕ} (p : TransitionSimplex d) (i : Fin d) :
    stepProb p (Pi.single i 1) = p.1 ⟨i.1 + 1, by omega⟩ := by
  rw [← stepVec_pos_idx i, stepProb_stepVec]
@[simp, grind =] theorem stepProb_single_neg_one {d : ℕ} (p : TransitionSimplex d) (i : Fin d) :
    stepProb p (Pi.single i (-1)) = p.1 ⟨i.1 + d + 1, by omega⟩ := by
  rw [← stepVec_neg_idx i, stepProb_stepVec]

/-- Outside `rwreStepSet d`, `stepProb p v` vanishes identically. -/
theorem stepProb_eq_zero_of_notMem {d : ℕ} (p : TransitionSimplex d) {v : Fin d → ℤ}
    (hv : v ∉ rwreStepSet d) : stepProb p v = 0 := by
  classical simp [stepProb, show ¬ ∃ k, stepVec d k = v from fun h ↦ hv (mem_rwreStepSet_iff.mpr h)]

/-- Every step transition probability `stepProb p v` is nonnegative. -/
theorem stepProb_nonneg {d : ℕ} (p : TransitionSimplex d) (v : Fin d → ℤ) : 0 ≤ stepProb p v := by
  classical
  simp only [stepProb]; split_ifs with h
  · exact p.nonneg h.choose
  · exact le_rfl

/-- The step probabilities of `p : TransitionSimplex d` sum to `1` over `rwreStepSet d`. -/
@[simp] theorem sum_stepProb_eq_one {d : ℕ} (p : TransitionSimplex d) :
    ∑ v ∈ rwreStepSet d, stepProb p v = 1 := by
  rw [rwreStepSet, Finset.sum_image (fun a _ b _ h ↦ stepVec_injective d h)]
  simp only [stepProb_stepVec, p.sum_eq_one]

/-- Continuity of `p ↦ stepProb p v` on `TransitionSimplex d`. -/
theorem continuous_stepProb {d : ℕ} (v : Fin d → ℤ) :
    Continuous fun p : TransitionSimplex d ↦ stepProb p v := by
  classical
  by_cases h : ∃ k, stepVec d k = v
  · obtain ⟨k, rfl⟩ := h
    simp only [stepProb_stepVec]; exact (continuous_apply k).comp continuous_subtype_val
  · rw [show (fun p : TransitionSimplex d ↦ stepProb p v) = fun _ ↦ 0 by ext p; simp [stepProb, h]]
    exact continuous_const

/-- Borel measurability of `p ↦ stepProb p v` on `TransitionSimplex d`. -/
theorem measurable_stepProb {d : ℕ} (v : Fin d → ℤ) :
    Measurable fun p : TransitionSimplex d ↦ stepProb p v := (continuous_stepProb v).measurable

/-- Product environment space $\Omega_d = \Delta_d^{\mathbb{Z}^d}$ assigning a transition vector
to each site of $\mathbb{Z}^d$. -/
abbrev EnvSpace (d : ℕ) : Type := (Fin d → ℤ) → TransitionSimplex d

/-- Canonical projection $\pi_0(\omega) = \omega(0)$ onto the transition vector at the origin. -/
def envOriginProj (d : ℕ) (ω : EnvSpace d) : TransitionSimplex d := ω 0
@[simp, grind =] theorem envOriginProj_apply (d : ℕ) (ω : EnvSpace d) :
    envOriginProj d ω = ω 0 := by rfl

/-- Continuity of the origin projection `envOriginProj d`. -/
theorem continuous_envOriginProj (d : ℕ) : Continuous (envOriginProj d) := continuous_apply 0

/-- Measurability of the origin projection `envOriginProj d`. -/
theorem measurable_envOriginProj (d : ℕ) : Measurable (envOriginProj d) := measurable_pi_apply 0

/-- Canonical restriction $\pi_E(\omega) = \omega\rvert_E$ of an environment to a subset
`E : Set (Fin d → ℤ)`. -/
def envSubProj {d : ℕ} (E : Set (Fin d → ℤ)) (ω : EnvSpace d) : E → TransitionSimplex d :=
  fun x ↦ ω x.1
@[simp, grind =] theorem envSubProj_apply {d : ℕ} (E : Set (Fin d → ℤ)) (ω : EnvSpace d) (x : E) :
    envSubProj E ω x = ω x.1 := by rfl

/-- Continuity of the subset projection `envSubProj E`. -/
theorem continuous_envSubProj {d : ℕ} (E : Set (Fin d → ℤ)) : Continuous (envSubProj E) :=
  continuous_pi fun x ↦ continuous_apply x.1

/-- Measurability of the subset projection `envSubProj E`. -/
theorem measurable_envSubProj {d : ℕ} (E : Set (Fin d → ℤ)) : Measurable (envSubProj E) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1

end EnvironmentCarriers

/-! ### 3. Lattice Shifts, Stationarity, Ergodicity, Balancedness, Ellipticity & Functionals -/

section ShiftsAndFunctionals

/-- Spatial lattice shift $(\tau_x \omega)(y) = \omega(x + y)$ on `EnvSpace d`. -/
@[expose] def envShift {d : ℕ} (x : Fin d → ℤ) (ω : EnvSpace d) : EnvSpace d := fun y ↦ ω (x + y)
@[simp, grind =] theorem envShift_apply {d : ℕ} (x : Fin d → ℤ) (ω : EnvSpace d) (y : Fin d → ℤ) :
    envShift x ω y = ω (x + y) := rfl
@[simp, grind =] theorem envShift_zero {d : ℕ} (ω : EnvSpace d) : envShift 0 ω = ω := by ext y; simp
@[simp, grind =] theorem envShift_add {d : ℕ} (x y : Fin d → ℤ) (ω : EnvSpace d) :
    envShift (x + y) ω = envShift y (envShift x ω) := by ext z; simp [envShift, add_assoc]

/-- Continuity of the spatial lattice shift `envShift x`. -/
theorem continuous_envShift {d : ℕ} (x : Fin d → ℤ) : Continuous (envShift x) :=
  continuous_pi fun y ↦ continuous_apply (x + y)

/-- Measurability of the spatial lattice shift `envShift x`. -/
theorem measurable_envShift {d : ℕ} (x : Fin d → ℤ) : Measurable (envShift x) :=
  (continuous_envShift x).measurable

/-- Homeomorphism of `EnvSpace d` induced by spatial lattice translation `envShift x`. -/
def envShiftHomeomorph {d : ℕ} (x : Fin d → ℤ) : EnvSpace d ≃ₜ EnvSpace d where
  toFun := envShift x
  invFun := envShift (-x)
  left_inv ω := by simp [← envShift_add]
  right_inv ω := by simp [← envShift_add]
  continuous_toFun := continuous_envShift x
  continuous_invFun := continuous_envShift (-x)
@[simp, grind =] theorem envShiftHomeomorph_apply {d : ℕ} (x : Fin d → ℤ) (ω : EnvSpace d) :
    envShiftHomeomorph x ω = envShift x ω := by rfl
@[simp, grind =] theorem envShiftHomeomorph_symm_apply {d : ℕ} (x : Fin d → ℤ) (ω : EnvSpace d) :
    (envShiftHomeomorph x).symm ω = envShift (-x) ω := by rfl

/-- Every spatial lattice shift `envShift x` is a measurable embedding on `EnvSpace d`. -/
theorem measurableEmbedding_envShift {d : ℕ} (x : Fin d → ℤ) :
    MeasurableEmbedding (envShift x) :=
  (envShiftHomeomorph x).toMeasurableEquiv.measurableEmbedding

/-- A measure `μ` on `EnvSpace d` is *shift-stationary* if every spatial lattice shift preserves
`μ`. -/
@[expose] def IsShiftStationary {d : ℕ} (μ : Measure (EnvSpace d)) : Prop :=
  ∀ x : Fin d → ℤ, μ.map (envShift x) = μ
@[grind =] theorem isShiftStationary_iff {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsShiftStationary μ ↔ ∀ x : Fin d → ℤ, μ.map (envShift x) = μ := Iff.rfl

/-- A measure `μ` on `EnvSpace d` is *shift-ergodic* if it is shift-stationary and every measurable
shift-invariant event has measure `0` or `1`. -/
@[expose] def IsShiftErgodic {d : ℕ} (μ : Measure (EnvSpace d)) : Prop :=
  IsShiftStationary μ ∧
    ∀ A : Set (EnvSpace d), MeasurableSet A → (∀ x, envShift x ⁻¹' A = A) → μ A = 0 ∨ μ A = 1
@[grind =] theorem isShiftErgodic_iff {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsShiftErgodic μ ↔ IsShiftStationary μ ∧
      ∀ A : Set (EnvSpace d), MeasurableSet A → (∀ x, envShift x ⁻¹' A = A) → μ A = 0 ∨ μ A = 1 :=
  Iff.rfl

/-- Sitewise extension $(\widetilde{E}\omega)(x) = E(\omega(x))$ of a local transition map
`E : TransitionSimplex d → TransitionSimplex d` to `EnvSpace d`. -/
def extendEnvMap {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) :
    EnvSpace d := fun x ↦ E (ω x)
@[simp, grind =] theorem extendEnvMap_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ) :
    extendEnvMap E ω x = E (ω x) := by rfl

/-- Measurability of `extendEnvMap E` when `E` is measurable. -/
theorem measurable_extendEnvMap {d : ℕ} {E : TransitionSimplex d → TransitionSimplex d}
    (hE : Measurable E) : Measurable (extendEnvMap E) :=
  measurable_pi_iff.mpr fun x ↦ hE.comp (measurable_pi_apply x)

/-- Spatial lattice shifts commute with sitewise extension `extendEnvMap E`. -/
@[simp, grind =] theorem envShift_extendEnvMap {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (x : Fin d → ℤ) (ω : EnvSpace d) :
    envShift x (extendEnvMap E ω) = extendEnvMap E (envShift x ω) := by
  ext y; simp [envShift, extendEnvMap]

/-- A local transition map `E : TransitionSimplex d → TransitionSimplex d` is *balanced* if
opposite steps carry equal transition probabilities. -/
@[expose] def IsBalancedEnvMap {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) : Prop :=
  ∀ p k, (E p).1 (negStepIdx d k) = (E p).1 k
@[grind =] theorem isBalancedEnvMap_iff {d : ℕ} {E : TransitionSimplex d → TransitionSimplex d} :
    IsBalancedEnvMap E ↔ ∀ p k, (E p).1 (negStepIdx d k) = (E p).1 k := Iff.rfl

/-- An environment `ω : EnvSpace d` is *balanced* if opposite steps carry equal transition
probabilities at every lattice site. -/
@[expose] def IsBalancedEnv {d : ℕ} (ω : EnvSpace d) : Prop :=
  ∀ x k, (ω x).1 (negStepIdx d k) = (ω x).1 k
@[grind =] theorem isBalancedEnv_iff {d : ℕ} {ω : EnvSpace d} :
    IsBalancedEnv ω ↔ ∀ x k, (ω x).1 (negStepIdx d k) = (ω x).1 k := Iff.rfl

/-- Embedded step-symmetrization map $p_k \mapsto \frac{1}{2}(p_k + p_{\iota(k)})$ on
`TransitionSimplex d`. -/
def embeddedEnvMap (d : ℕ) (p : TransitionSimplex d) : TransitionSimplex d where
  val k := (p.1 k + p.1 (negStepIdx d k)) / 2
  property := ⟨fun k ↦ div_nonneg (add_nonneg (p.nonneg k) (p.nonneg _)) zero_le_two, by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [Fintype.sum_bijective (negStepIdx d)
      (Function.Involutive.bijective (negStepIdx_negStepIdx d)) _ _ (fun _ ↦ rfl), p.sum_eq_one]
    norm_num⟩
@[simp, grind =] theorem embeddedEnvMap_apply (d : ℕ) (p : TransitionSimplex d)
    (k : Fin (2 * d + 1)) : (embeddedEnvMap d p).1 k = (p.1 k + p.1 (negStepIdx d k)) / 2 := by rfl

/-- Continuity of `embeddedEnvMap d` on `TransitionSimplex d`. -/
theorem continuous_embeddedEnvMap (d : ℕ) : Continuous (embeddedEnvMap d) :=
  Continuous.subtype_mk
    (continuous_pi fun k ↦ (((continuous_apply k).comp continuous_subtype_val).add
      ((continuous_apply (negStepIdx d k)).comp continuous_subtype_val)).div_const 2) _

/-- Borel measurability of `embeddedEnvMap d` on `TransitionSimplex d`. -/
theorem measurable_embeddedEnvMap (d : ℕ) : Measurable (embeddedEnvMap d) :=
  (continuous_embeddedEnvMap d).measurable

/-- The embedded symmetrization map `embeddedEnvMap d` is balanced. -/
theorem isBalancedEnvMap_embeddedEnvMap (d : ℕ) : IsBalancedEnvMap (embeddedEnvMap d) := by
  intro p k; simp only [embeddedEnvMap_apply, negStepIdx_negStepIdx]; ring

/-- Applying `extendEnvMap (embeddedEnvMap d)` produces a balanced environment everywhere. -/
theorem isBalancedEnv_extendEnvMap_embeddedEnvMap {d : ℕ} (ω : EnvSpace d) :
    IsBalancedEnv (extendEnvMap (embeddedEnvMap d) ω) :=
  fun x k ↦ isBalancedEnvMap_embeddedEnvMap d (ω x) k

/-- An environment law `μ` is *$E$-elliptic* if `μ`-almost surely every nonzero step has strictly
positive transition probability under `E`. -/
@[expose] def IsEllipticEnvOn {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) : Prop :=
  ∀ᵐ ω ∂μ, ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → 0 < (E (ω x)).1 k
@[grind =] theorem isEllipticEnvOn_iff {d : ℕ} {μ : Measure (EnvSpace d)}
    {E : TransitionSimplex d → TransitionSimplex d} :
    IsEllipticEnvOn μ E ↔ ∀ᵐ ω ∂μ, ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → 0 < (E (ω x)).1 k := Iff.rfl

/-- An environment law `μ` is *elliptic* if it is `id`-elliptic. -/
@[expose] def IsEllipticEnv {d : ℕ} (μ : Measure (EnvSpace d)) : Prop := IsEllipticEnvOn μ id
@[grind =] theorem isEllipticEnv_iff {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsEllipticEnv μ ↔ ∀ᵐ ω ∂μ, ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → 0 < (ω x).1 k := Iff.rfl

/-- An environment law `μ` is *uniformly $E$-elliptic with constant `κ > 0`* if `0 < κ` and
`μ`-almost surely every nonzero step has transition probability at least `κ`. -/
@[expose] def IsUniformlyEllipticEnvOn {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ᵐ ω ∂μ, ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → κ ≤ (E (ω x)).1 k
@[grind =] theorem isUniformlyEllipticEnvOn_iff {d : ℕ} {μ : Measure (EnvSpace d)}
    {E : TransitionSimplex d → TransitionSimplex d} {κ : ℝ} :
    IsUniformlyEllipticEnvOn μ E κ ↔
      0 < κ ∧ ∀ᵐ ω ∂μ, ∀ x (k : Fin (2 * d + 1)), k ≠ 0 → κ ≤ (E (ω x)).1 k := Iff.rfl

/-- Uniform $E$-ellipticity implies $E$-ellipticity. -/
theorem IsUniformlyEllipticEnvOn.isEllipticEnvOn {d : ℕ} {μ : Measure (EnvSpace d)}
    {E : TransitionSimplex d → TransitionSimplex d} {κ : ℝ}
    (h : IsUniformlyEllipticEnvOn μ E κ) : IsEllipticEnvOn μ E := by
  filter_upwards [h.2] with ω hω x k hk0; exact lt_of_lt_of_le h.1 (hω x k hk0)

private abbrev posIdx {d : ℕ} (i : Fin d) : Fin (2 * d + 1) := ⟨i.1 + 1, by omega⟩
private abbrev negIdx {d : ℕ} (i : Fin d) : Fin (2 * d + 1) := ⟨i.1 + d + 1, by omega⟩
private lemma posIdx_injective (d : ℕ) : Function.Injective (posIdx (d := d)) :=
  fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
private lemma negIdx_injective (d : ℕ) : Function.Injective (negIdx (d := d)) :=
  fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)

private lemma erase_zero_eq_pos_union_neg (d : ℕ) :
    Finset.univ.erase (0 : Fin (2 * d + 1)) =
      Finset.univ.image (posIdx (d := d)) ∪ Finset.univ.image (negIdx (d := d)) := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image,
    true_and]
  refine ⟨fun hk0 ↦ ?_, ?_⟩
  · have hv : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    by_cases hkd : k.1 ≤ d
    · exact Or.inl ⟨⟨k.1 - 1, by omega⟩, by ext; dsimp; omega⟩
    · exact Or.inr ⟨⟨k.1 - d - 1, by omega⟩, by ext; dsimp; omega⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> intro h0 <;> rw [← hi] at h0 <;>
      have := congr_arg Fin.val h0 <;> dsimp at this <;> omega

private lemma disjoint_pos_neg_idx (d : ℕ) :
    Disjoint (Finset.univ.image (posIdx (d := d))) (Finset.univ.image (negIdx (d := d))) := by
  rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; have := congr_arg Fin.val hj; dsimp at this; omega

/-- Local geometric-mean ellipticity $(\prod_{k \neq 0} E(\omega(x))_k)^{1/(2d)}$ at site `x`. -/
def geomMeanEllipticity {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d)
    (x : Fin d → ℤ) : ℝ :=
  (∏ k ∈ Finset.univ.erase 0, (E (ω x)).1 k) ^ (1 / (2 * (d : ℝ)))
/-- Definition of `geomMeanEllipticity`. -/
theorem geomMeanEllipticity_def {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) (x : Fin d → ℤ) : geomMeanEllipticity E ω x =
      (∏ k ∈ Finset.univ.erase 0, (E (ω x)).1 k) ^ (1 / (2 * (d : ℝ))) := by rfl

/-- Nonnegativity of `geomMeanEllipticity`. -/
theorem geomMeanEllipticity_nonneg {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) (x : Fin d → ℤ) : 0 ≤ geomMeanEllipticity E ω x :=
  Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ (E (ω x)).nonneg k) _

/-- Strict positivity of `geomMeanEllipticity` whenever all nonzero steps have positive weight. -/
theorem geomMeanEllipticity_pos {d : ℕ} {E : TransitionSimplex d → TransitionSimplex d}
    {ω : EnvSpace d} {x : Fin d → ℤ}
    (hpos : ∀ k : Fin (2 * d + 1), k ≠ 0 → 0 < (E (ω x)).1 k) :
    0 < geomMeanEllipticity E ω x :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k hk ↦ hpos k (Finset.ne_of_mem_erase hk)) _

/-- Borel measurability of `ω ↦ geomMeanEllipticity E ω x` when `E` is measurable. -/
theorem measurable_geomMeanEllipticity {d : ℕ} {E : TransitionSimplex d → TransitionSimplex d}
    (hE : Measurable E) (x : Fin d → ℤ) :
    Measurable fun ω ↦ geomMeanEllipticity E ω x :=
  (Finset.measurable_fun_prod _ fun k _ ↦
    (measurable_pi_apply k).comp
      (measurable_subtype_coe.comp (hE.comp (measurable_pi_apply x)))).pow_const _

/-- For balanced `E`, `geomMeanEllipticity E ω x` simplifies to the $d$-th root of the positive-step
weights. -/
theorem geomMeanEllipticity_of_isBalancedEnvMap {d : ℕ}
    {E : TransitionSimplex d → TransitionSimplex d} (hbal : IsBalancedEnvMap E)
    (ω : EnvSpace d) (x : Fin d → ℤ) :
    geomMeanEllipticity E ω x =
      (∏ i : Fin d, (E (ω x)).1 ⟨i.1 + 1, by omega⟩) ^ (1 / (d : ℝ)) := by
  rw [geomMeanEllipticity, erase_zero_eq_pos_union_neg, Finset.prod_union (disjoint_pos_neg_idx d),
    Finset.prod_image (fun i _ j _ hij ↦ posIdx_injective d hij),
    Finset.prod_image (fun i _ j _ hij ↦ negIdx_injective d hij),
    show (∏ i : Fin d, (E (ω x)).1 (negIdx i)) = ∏ i : Fin d, (E (ω x)).1 (posIdx i) from
      Finset.prod_congr rfl fun i _ ↦ by dsimp [negIdx, posIdx]; rw [← negStepIdx_pos_idx i, hbal],
    ← sq, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (E (ω x)).nonneg _)]
  congr 1; push_cast; field_simp

/-- Single-step drift vector $\sum_v v\,p(v) \in \mathbb{R}^d$ of `p : TransitionSimplex d`. -/
def stepDrift {d : ℕ} (p : TransitionSimplex d) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun i : Fin d ↦ p.1 ⟨i.1 + 1, by omega⟩ - p.1 ⟨i.1 + d + 1, by omega⟩

@[simp, grind =] theorem stepDrift_apply {d : ℕ} (p : TransitionSimplex d) (i : Fin d) :
    stepDrift p i = p.1 ⟨i.1 + 1, by omega⟩ - p.1 ⟨i.1 + d + 1, by omega⟩ := by rfl

/-- Balanced local transition maps have identically zero drift. -/
theorem stepDrift_eq_zero_of_isBalancedEnvMap {d : ℕ}
    {E : TransitionSimplex d → TransitionSimplex d} (hbal : IsBalancedEnvMap E)
    (p : TransitionSimplex d) : stepDrift (E p) = 0 := by
  ext i; simp only [stepDrift_apply, PiLp.zero_apply, sub_eq_zero]
  rw [← negStepIdx_pos_idx i, hbal]

/-- Local drift vector $d_E(\omega, x) = \mathrm{stepDrift}(E(\omega(x))) \in \mathbb{R}^d$. -/
def localDrift {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d)
    (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := stepDrift (E (ω x))

@[simp, grind =] theorem localDrift_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ) (i : Fin d) :
    localDrift E ω x i = (E (ω x)).1 ⟨i.1 + 1, by omega⟩ - (E (ω x)).1 ⟨i.1 + d + 1, by omega⟩ :=
  by rfl

/-- Single-step covariance matrix $\Sigma(p)_{ij} = \mathbb{E}_p[(X_1 - d(p))_i (X_1 - d(p))_j]$
on `Fin d`. -/
def stepCovMatrix {d : ℕ} (p : TransitionSimplex d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    (if i = j then p.1 ⟨i.1 + 1, by omega⟩ + p.1 ⟨i.1 + d + 1, by omega⟩ else 0) -
      stepDrift p i * stepDrift p j

@[simp, grind =] theorem stepCovMatrix_apply_diag {d : ℕ} (p : TransitionSimplex d) (i : Fin d) :
    stepCovMatrix p i i =
      p.1 ⟨i.1 + 1, by omega⟩ + p.1 ⟨i.1 + d + 1, by omega⟩ -
        (p.1 ⟨i.1 + 1, by omega⟩ - p.1 ⟨i.1 + d + 1, by omega⟩) ^ 2 := by
  simp [stepCovMatrix, stepDrift_apply, sq]

@[simp, grind =] theorem stepCovMatrix_apply_of_ne {d : ℕ} (p : TransitionSimplex d)
    {i j : Fin d} (hij : i ≠ j) :
    stepCovMatrix p i j =
      -(p.1 ⟨i.1 + 1, by omega⟩ - p.1 ⟨i.1 + d + 1, by omega⟩) *
        (p.1 ⟨j.1 + 1, by omega⟩ - p.1 ⟨j.1 + d + 1, by omega⟩) := by
  simp only [stepCovMatrix, Matrix.of_apply, hij, ↓reduceIte, zero_sub, stepDrift_apply, neg_mul]

/-- Local covariance matrix $\Sigma_E(\omega, x) = \mathrm{stepCovMatrix}(E(\omega(x)))$. -/
def localCovMatrix {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d)
    (x : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℝ := stepCovMatrix (E (ω x))

@[simp, grind =] theorem localCovMatrix_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ)
    (i j : Fin d) : localCovMatrix E ω x i j = stepCovMatrix (E (ω x)) i j := by rfl

end ShiftsAndFunctionals

/-! ### 4. Shift-Ergodicity Characterizations, Rigidity & Step Covariance Positivity -/

section ErgodicityAndCovariance

private lemma eq_of_symmDiff_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (h0 : μ (symmDiff A B) = 0) :
    μ A = μ B := by
  have h1 : μ (A \ B) = 0 := measure_mono_null (fun _ hx ↦ Or.inl hx) h0
  have h2 : μ (B \ A) = 0 := measure_mono_null (fun _ hx ↦ Or.inr hx) h0
  rw [← measure_inter_add_sdiff A hB, h1, add_zero, Set.inter_comm,
    ← measure_inter_add_sdiff B hA, h2, add_zero]

/-- A shift-stationary measure on `EnvSpace d` is shift-ergodic iff every measurable almost-surely
shift-invariant set has measure `0` or `1`. -/
theorem isShiftErgodic_iff_ae_invariant {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsShiftErgodic μ ↔
      IsShiftStationary μ ∧
        ∀ B : Set (EnvSpace d), MeasurableSet B →
          (∀ x, μ (symmDiff (envShift x ⁻¹' B) B) = 0) → μ B = 0 ∨ μ B = 1 := by
  refine ⟨fun ⟨hstat, herg⟩ ↦ ⟨hstat, fun B hB hae ↦ ?_⟩,
    fun ⟨hstat, hae⟩ ↦ ⟨hstat, fun A hA hinv ↦ hae A hA fun x ↦ by simp [hinv x]⟩⟩
  let A : Set (EnvSpace d) := ⋃ x : Fin d → ℤ, envShift x ⁻¹' B
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion fun x ↦ measurable_envShift x hB
  have hA_inv : ∀ y : Fin d → ℤ, envShift y ⁻¹' A = A := fun y ↦ by
    ext ω; simp only [A, Set.mem_preimage, Set.mem_iUnion, ← envShift_add]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨y + x, hx⟩, fun ⟨z, hz⟩ ↦ ⟨-y + z, by simpa using hz⟩⟩
  have hsub : symmDiff A B ⊆ ⋃ x : Fin d → ℤ, symmDiff (envShift x ⁻¹' B) B := by
    intro ω hω; rcases Set.mem_symmDiff.mp hω with ⟨hωA, hωnB⟩ | ⟨hωB, hωnA⟩
    · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hωA
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_symmDiff.mpr (Or.inl ⟨hx, hωnB⟩)⟩
    · exact (hωnA (Set.mem_iUnion.mpr ⟨0, by simpa using hωB⟩)).elim
  rw [← eq_of_symmDiff_eq_zero hA_meas hB (measure_mono_null hsub (measure_iUnion_null hae))]
  exact herg A hA_meas hA_inv

/-- A shift-stationary measure on `EnvSpace d` is shift-ergodic iff the orbit intersection
$\bigcap_{x \in \mathbb{Z}^d} \tau_x(B)$ has measure `0` or `1` for every measurable `B`. -/
theorem isShiftErgodic_iff_iInter_orbit {d : ℕ} {μ : Measure (EnvSpace d)} :
    IsShiftErgodic μ ↔
      IsShiftStationary μ ∧
        ∀ B : Set (EnvSpace d), MeasurableSet B →
          μ (⋂ x : Fin d → ℤ, envShift x '' B) = 0 ∨
            μ (⋂ x : Fin d → ℤ, envShift x '' B) = 1 := by
  have himg : ∀ (x : Fin d → ℤ) (B : Set (EnvSpace d)), envShift x '' B = envShift (-x) ⁻¹' B :=
    fun x B ↦ (envShiftHomeomorph x).toEquiv.image_eq_preimage_symm B
  refine ⟨fun ⟨hstat, herg⟩ ↦ ⟨hstat, fun B hB ↦ ?_⟩,
    fun ⟨hstat, horb⟩ ↦ ⟨hstat, fun A hA hinv ↦ ?_⟩⟩
  · let O : Set (EnvSpace d) := ⋂ x : Fin d → ℤ, envShift x '' B
    have hO_meas : MeasurableSet O :=
      MeasurableSet.iInter fun x ↦ by rw [himg]; exact measurable_envShift (-x) hB
    have hO_inv : ∀ y : Fin d → ℤ, envShift y ⁻¹' O = O := fun y ↦ by
      ext ω; simp only [O, himg, Set.mem_preimage, Set.mem_iInter, ← envShift_add]
      refine ⟨fun h z ↦ ?_, fun h x ↦ ?_⟩
      · have := h (y + z); rwa [show y + -(y + z) = -z by abel] at this
      · have := h (-y + x); rwa [show -(-y + x) = y + -x by abel] at this
    exact herg O hO_meas hO_inv
  · rw [← show (⋂ x : Fin d → ℤ, envShift x '' A) = A by
      ext ω; simp only [himg, hinv, Set.iInter_const]]
    exact horb A hA

private lemma null_of_ae_shift_invariant_lt {d : ℕ} {μ : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] (hμ : IsShiftErgodic μ) {f g : EnvSpace d → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hshift : ∀ x : Fin d → ℤ, (fun ω ↦ f (envShift x ω)) =ᵐ[μ] f)
    (hshg : ∀ x : Fin d → ℤ, (fun ω ↦ g (envShift x ω)) =ᵐ[μ] g)
    (hint : ∫⁻ ω, f ω ∂μ = ∫⁻ ω, g ω ∂μ) (hft : ∫⁻ ω, f ω ∂μ ≠ ⊤) :
    μ {ω | f ω < g ω} = 0 := by
  have hB : MeasurableSet {ω | f ω < g ω} := measurableSet_lt hf hg
  have hinv : ∀ x : Fin d → ℤ, μ (symmDiff (envShift x ⁻¹' {ω | f ω < g ω}) {ω | f ω < g ω}) = 0 :=
    fun x ↦ by
      have hsub : symmDiff (envShift x ⁻¹' {ω | f ω < g ω}) {ω | f ω < g ω} ⊆
          {ω | f (envShift x ω) ≠ f ω} ∪ {ω | g (envShift x ω) ≠ g ω} := by
        intro ω hω; by_cases hfe : f (envShift x ω) = f ω
        · by_cases hge : g (envShift x ω) = g ω
          · exfalso; rcases Set.mem_symmDiff.mp hω with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact h2 (by simpa [hfe, hge] using h1)
          · exact Or.inr hge
        · exact Or.inl hfe
      exact measure_mono_null hsub (measure_union_null (ae_iff.mp (hshift x)) (ae_iff.mp (hshg x)))
  rcases (isShiftErgodic_iff_ae_invariant.mp hμ).2 {ω | f ω < g ω} hB hinv with h0 | h1
  · exact h0
  · exfalso
    have hae_lt : ∀ᵐ ω ∂μ, f ω < g ω := by
      rw [ae_iff, show {ω | ¬ f ω < g ω} = {ω | f ω < g ω}ᶜ from rfl,
        measure_compl hB (measure_ne_top μ _), measure_univ, h1, tsub_self]
    exact (lintegral_strict_mono (NeZero.ne μ) hg.aemeasurable hft hae_lt).ne hint

/-- Any shift-stationary probability measure `ν` that is absolutely continuous with respect to a
shift-ergodic probability measure `μ` on `EnvSpace d` must equal `μ`. -/
theorem eq_of_isShiftErgodic_of_absolutelyContinuous {d : ℕ} {μ ν : Measure (EnvSpace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsShiftErgodic μ) (hν : IsShiftStationary ν) (hac : ν ≪ μ) : ν = μ := by
  let f : EnvSpace d → ℝ≥0∞ := ν.rnDeriv μ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν μ
  have hf_shift : ∀ x : Fin d → ℤ, (fun ω ↦ f (envShift x ω)) =ᵐ[μ] f := fun x ↦ by
    have hmap := (measurableEmbedding_envShift x).rnDeriv_map ν μ; rwa [hν x, hμ.1 x] at hmap
  have hint : ∫⁻ ω, f ω ∂μ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      Measure.withDensity_rnDeriv_eq ν μ hac, measure_univ]; simp
  have hlt := null_of_ae_shift_invariant_lt hμ hf_meas measurable_const hf_shift
    (fun _ ↦ EventuallyEq.rfl) hint (by simp [hint])
  have hgt := null_of_ae_shift_invariant_lt hμ measurable_const hf_meas
    (fun _ ↦ EventuallyEq.rfl) hf_shift hint.symm (by simp)
  have hae_one : f =ᵐ[μ] 1 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hlt hgt)
    rcases lt_trichotomy (f ω) 1 with h1 | h2 | h3
    · exact Or.inl h1
    · exact (hω h2).elim
    · exact Or.inr h3
  rw [← Measure.withDensity_rnDeriv_eq ν μ hac]; change μ.withDensity f = μ
  rw [withDensity_congr_ae hae_one, withDensity_one]

/-- The step covariance matrix `stepCovMatrix p` is symmetric. -/
theorem stepCovMatrix_isSymm {d : ℕ} (p : TransitionSimplex d) : (stepCovMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, stepCovMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji, mul_comm]

private lemma inner_stepCovMatrix_mulVec {d : ℕ} (p : TransitionSimplex d)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (toLp 2 (stepCovMatrix p *ᵥ u)) =
      ∑ i : Fin d, (p.1 ⟨i.1 + 1, by omega⟩ + p.1 ⟨i.1 + d + 1, by omega⟩) * (u i) ^ 2 -
        (∑ i : Fin d, stepDrift p i * u i) ^ 2 := by
  have hrow : ∀ i : Fin d, (stepCovMatrix p *ᵥ u) i * u i =
      (p.1 ⟨i.1 + 1, by omega⟩ + p.1 ⟨i.1 + d + 1, by omega⟩) * (u i) ^ 2 -
        (stepDrift p i * u i) * ∑ j : Fin d, stepDrift p j * u j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, stepCovMatrix, Matrix.of_apply, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show (∑ j : Fin d, stepDrift p i * stepDrift p j * u j) =
      stepDrift p i * ∑ j : Fin d, stepDrift p j * u j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hrow,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma finsupp_quad_eq_inner {d : ℕ} (p : TransitionSimplex d) (x : Fin d →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * stepCovMatrix p i j * xj) =
      inner ℝ (toLp 2 fun i : Fin d ↦ x i)
        (toLp 2 (stepCovMatrix p *ᵥ fun i : Fin d ↦ x i)) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniform elliptic quadratic lower bound for `stepCovMatrix p`. -/
theorem stepCovMatrix_quadratic_ge {d : ℕ} (p : TransitionSimplex d)
    (u : EuclideanSpace ℝ (Fin d)) :
    2 * ∑ i : Fin d,
        min (p.1 ⟨i.1 + 1, by omega⟩) (p.1 ⟨i.1 + d + 1, by omega⟩) * (u i) ^ 2 ≤
      inner ℝ u (toLp 2 (stepCovMatrix p *ᵥ u)) := by
  rw [inner_stepCovMatrix_mulVec]
  let a' : Fin d → ℝ := fun i ↦ p.1 (posIdx i) - min (p.1 (posIdx i)) (p.1 (negIdx i))
  let b' : Fin d → ℝ := fun i ↦ p.1 (negIdx i) - min (p.1 (posIdx i)) (p.1 (negIdx i))
  have ha' : ∀ i, 0 ≤ a' i := fun i ↦ sub_nonneg.mpr (min_le_left _ _)
  have hb' : ∀ i, 0 ≤ b' i := fun i ↦ sub_nonneg.mpr (min_le_right _ _)
  have hsum_ab : ∑ i : Fin d, (p.1 (posIdx i) + p.1 (negIdx i)) ≤ 1 := by
    rw [show ∑ i : Fin d, (p.1 (posIdx i) + p.1 (negIdx i)) =
        ∑ k ∈ Finset.univ.erase (0 : Fin (2 * d + 1)), p.1 k by
      rw [erase_zero_eq_pos_union_neg, Finset.sum_union (disjoint_pos_neg_idx d),
        Finset.sum_image (fun i _ j _ hij ↦ posIdx_injective d hij),
        Finset.sum_image (fun i _ j _ hij ↦ negIdx_injective d hij), Finset.sum_add_distrib]]
    have h0 := Finset.add_sum_erase Finset.univ p.1 (Finset.mem_univ (0 : Fin (2 * d + 1)))
    linarith [p.sum_eq_one, p.nonneg 0]
  have hsum_w : ∑ i : Fin d, (a' i + b' i) ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ by
      have := le_min (p.nonneg (posIdx i)) (p.nonneg (negIdx i)); dsimp [a', b']; linarith).trans
      hsum_ab
  let w : Fin d ⊕ Fin d → ℝ := Sum.elim a' b'
  let x : Fin d ⊕ Fin d → ℝ := Sum.elim (fun i ↦ u i) (fun i ↦ -u i)
  have hw : ∀ z, 0 ≤ w z := fun z ↦ by cases z <;> simp [w, ha', hb']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d ⊕ Fin d))
    (fun z ↦ Real.sqrt (w z)) (fun z ↦ Real.sqrt (w z) * x z)
  have h1 : (∑ z : Fin d ⊕ Fin d, Real.sqrt (w z) * (Real.sqrt (w z) * x z)) =
      ∑ i : Fin d, stepDrift p i * u i := by
    simp_rw [← mul_assoc, Real.mul_self_sqrt (hw _), Fintype.sum_sum_type, w, x,
      Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [a', b', stepDrift_apply]; ring
  have h2 : (∑ z : Fin d ⊕ Fin d, Real.sqrt (w z) ^ 2) = ∑ i : Fin d, (a' i + b' i) := by
    simp_rw [Real.sq_sqrt (hw _), Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
  have h3 : (∑ z : Fin d ⊕ Fin d, (Real.sqrt (w z) * x z) ^ 2) =
      ∑ i : Fin d, (a' i + b' i) * (u i) ^ 2 := by
    simp_rw [mul_pow, Real.sq_sqrt (hw _), Fintype.sum_sum_type, w, x,
      Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3] at hcs
  have hsq_le : (∑ i : Fin d, stepDrift p i * u i) ^ 2 ≤ ∑ i : Fin d, (a' i + b' i) * (u i) ^ 2 :=
    hcs.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (add_nonneg (ha' i) (hb' i)) (sq_nonneg _)) hsum_w)
  have hdiff : ∑ i : Fin d, (p.1 (posIdx i) + p.1 (negIdx i)) * (u i) ^ 2 -
      2 * ∑ i : Fin d, min (p.1 (posIdx i)) (p.1 (negIdx i)) * (u i) ^ 2 =
      ∑ i : Fin d, (a' i + b' i) * (u i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a', b']; ring
  linarith

/-- The step covariance matrix `stepCovMatrix p` is positive semidefinite for every
`p : TransitionSimplex d`. -/
theorem stepCovMatrix_posSemidef {d : ℕ} (p : TransitionSimplex d) :
    (stepCovMatrix p).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; exact congr_fun (congr_fun (stepCovMatrix_isSymm p) i) j
  · rw [finsupp_quad_eq_inner]
    exact le_trans (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_min (p.nonneg _) (p.nonneg _)) (sq_nonneg _))) (stepCovMatrix_quadratic_ge p _)

/-- When every nonzero step has strictly positive probability, `stepCovMatrix p` is strictly
positive definite. -/
theorem stepCovMatrix_posDef {d : ℕ} {p : TransitionSimplex d}
    (hpos : ∀ k : Fin (2 * d + 1), k ≠ 0 → 0 < p.1 k) :
    (stepCovMatrix p).PosDef := by
  refine ⟨(stepCovMatrix_posSemidef p).1, fun x hx ↦ ?_⟩
  rw [finsupp_quad_eq_inner]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x i₀ ≠ 0 := by by_contra! hall; exact hx (Finsupp.ext hall)
  let u : EuclideanSpace ℝ (Fin d) := toLp 2 fun i : Fin d ↦ x i
  have hu_apply : ∀ i : Fin d, u i = x i := fun _ ↦ rfl
  have hk1 : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * d + 1)) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hk2 : (⟨i₀.1 + d + 1, by omega⟩ : Fin (2 * d + 1)) ≠ 0 :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hterm : 0 < min (p.1 ⟨i₀.1 + 1, by omega⟩) (p.1 ⟨i₀.1 + d + 1, by omega⟩) * (u i₀) ^ 2 :=
    mul_pos (lt_min (hpos _ hk1) (hpos _ hk2)) (sq_pos_of_ne_zero (hu_apply i₀ ▸ hi₀))
  have hsum : 0 < ∑ i : Fin d,
      min (p.1 ⟨i.1 + 1, by omega⟩) (p.1 ⟨i.1 + d + 1, by omega⟩) * (u i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg
      (le_min (p.nonneg ⟨i.1 + 1, by omega⟩) (p.nonneg ⟨i.1 + d + 1, by omega⟩)) (sq_nonneg (u i)))
      ⟨i₀, Finset.mem_univ i₀, hterm⟩
  exact lt_of_lt_of_le (mul_pos zero_lt_two hsum) (stepCovMatrix_quadratic_ge p u)

end ErgodicityAndCovariance

/-! ### 5. Quenched and Annealed Path Laws and Canonical Environment-Chain Intertwining -/

section QuenchedAnnealedAndIntertwining

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : ι → Measure α) {s : Set α} (hs : MeasurableSet s) :
    (∑ i : ι, μ i) s = ∑ i : ι, μ i s := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
private lemma measure_eq_of_isPiSystem_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (Set α)} (hgen : ‹MeasurableSpace α› = .generateFrom S) (hpi : IsPiSystem S)
    (h_basic : ∀ s ∈ S, μ s = ν s) : μ = ν := by
  ext s hs
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => exact h_basic s hs
  | compl s hsm ihs =>
    rw [measure_compl hsm (measure_ne_top μ _), measure_compl hsm (measure_ne_top ν _),
      measure_univ, measure_univ, ihs]
  | iUnion f hfd hfm ihf => simp only [measure_iUnion hfd hfm, ihf]
private lemma bind_id_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (Kernel.id : Kernel α α) ∘ₘ μ = μ := by
  ext s hs; rw [Measure.bind_apply hs Kernel.id.aemeasurable]
  simp [Kernel.id_apply, Measure.dirac_apply' _ hs, lintegral_indicator_one hs]
private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- One-step quenched random walk transition kernel $K_{E,\omega}(x, \cdot) =
\sum_{k=0}^{2d} E(\omega(x))_k\,\delta_{x + e(k)}$ on $\mathbb{Z}^d$. -/
@[expose] def quenchedStepKernel {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) : Kernel (Fin d → ℤ) (Fin d → ℤ) where
  toFun x := ∑ k : Fin (2 * d + 1), ENNReal.ofReal ((E (ω x)).1 k) • Measure.dirac (x + stepVec d k)
  measurable' := measurable_of_countable _

@[simp, grind =] theorem quenchedStepKernel_singleton {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x y : Fin d → ℤ) :
    quenchedStepKernel E ω x {y} = ENNReal.ofReal (stepProb (E (ω x)) (y - x)) := by
  classical
  rw [quenchedStepKernel, Kernel.coe_mk]
  simp only [finset_sum_measure_apply _ (measurableSet_singleton y), smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_singleton]
  by_cases h : ∃ k, stepVec d k = y - x
  · obtain ⟨k, hk⟩ := h
    rw [show stepProb (E (ω x)) (y - x) = (E (ω x)).1 k by rw [← hk, stepProb_stepVec],
      Finset.sum_eq_single k]
    · simp [show y = x + stepVec d k by rw [hk]; abel]
    · intro k' _ hk'ne
      have hy : y ≠ x + stepVec d k' := fun heq ↦ hk'ne (stepVec_injective d
        (by calc stepVec d k' = (x + stepVec d k') - x := by abel
          _ = y - x := by rw [← heq]
          _ = stepVec d k := hk.symm))
      simp [hy]
    · intro hkmem; exact (hkmem (Finset.mem_univ k)).elim
  · rw [stepProb_eq_zero_of_notMem _ (fun hmem ↦ h (mem_rwreStepSet_iff.mp hmem)),
      ENNReal.ofReal_zero, Finset.sum_eq_zero]
    intro k _; have hy : y ≠ x + stepVec d k := fun heq ↦ h ⟨k, by rw [heq]; abel⟩; simp [hy]

/-- `quenchedStepKernel E ω` is a Markov kernel for every `E` and `ω`. -/
instance instIsMarkovKernelQuenchedStepKernel {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) :
    IsMarkovKernel (quenchedStepKernel E ω) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩; rw [quenchedStepKernel, Kernel.coe_mk]
    simp only [finset_sum_measure_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (E (ω x)).nonneg k), (E (ω x)).sum_eq_one,
      ENNReal.ofReal_one]

/-- Spatial translation covariance of `quenchedStepKernel`. -/
theorem quenchedStepKernel_translate {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) (x y : Fin d → ℤ) :
    (quenchedStepKernel E (envShift x ω) y).map (fun z ↦ x + z) =
      quenchedStepKernel E ω (x + y) := by
  ext s hs
  rw [Measure.map_apply (f := fun z ↦ x + z) (measurable_of_countable _) hs,
    quenchedStepKernel, quenchedStepKernel, Kernel.coe_mk, Kernel.coe_mk,
    finset_sum_measure_apply _ (measurable_of_countable _ hs), finset_sum_measure_apply _ hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, envShift_apply,
    Measure.dirac_apply' _ (measurable_of_countable _ hs), Measure.dirac_apply' _ hs]
  by_cases h : x + y + stepVec d k ∈ s
  · have h1 : y + stepVec d k ∈ (fun z ↦ x + z) ⁻¹' s := by simpa [add_assoc] using h
    simp [h1, h]
  · have h1 : y + stepVec d k ∉ (fun z ↦ x + z) ⁻¹' s := by simpa [add_assoc] using h
    simp [h1, h]

/-- Quenched path law $P_{E,\omega}^x$ on $\mathbb{N} \to \mathbb{Z}^d$ constructed via
`ProbabilityTheory.Kernel.trajMeasure` starting at `x`. -/
@[expose] def quenchedPathLaw {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) (x : Fin d → ℤ) : Measure (ℕ → Fin d → ℤ) :=
  Kernel.trajMeasure (X := fun _ ↦ Fin d → ℤ) (Measure.dirac x) fun n ↦
    (quenchedStepKernel E ω).comap
      (fun h : Finset.Iic n → Fin d → ℤ ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
/-- Definition of `quenchedPathLaw`. -/
theorem quenchedPathLaw_def {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d)
    (x : Fin d → ℤ) : quenchedPathLaw E ω x = Kernel.trajMeasure (X := fun _ ↦ Fin d → ℤ)
      (Measure.dirac x) fun n ↦ (quenchedStepKernel E ω).comap
        (fun h : Finset.Iic n → Fin d → ℤ ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _) := rfl

/-- `quenchedPathLaw E ω x` is a probability measure on path space. -/
instance instIsProbabilityMeasureQuenchedPathLaw {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ) :
    IsProbabilityMeasure (quenchedPathLaw E ω x) := by rw [quenchedPathLaw]; infer_instance

private abbrev pathCylSet {α : Type*} (n : ℕ) (B : Set (Finset.Iic n → α)) : Set (ℕ → α) :=
  frestrictLe n ⁻¹' B
private def pathCylSystem (α : Type*) [MeasurableSpace α] : Set (Set (ℕ → α)) :=
  { C | ∃ (n : ℕ) (B : Set (Finset.Iic n → α)), MeasurableSet B ∧ C = pathCylSet n B }
private lemma isPiSystem_pathCylSystem (α : Type*) [MeasurableSpace α] :
    IsPiSystem (pathCylSystem α) := by
  rintro _ ⟨n₁, B₁, hB₁, rfl⟩ _ ⟨n₂, B₂, hB₂, rfl⟩ _
  refine ⟨max n₁ n₂,
    (frestrictLe₂ (π := fun _ ↦ α) (le_max_left n₁ n₂) ⁻¹' B₁) ∩
      (frestrictLe₂ (π := fun _ ↦ α) (le_max_right n₁ n₂) ⁻¹' B₂),
    (measurable_frestrictLe₂ (le_max_left n₁ n₂) hB₁).inter
      (measurable_frestrictLe₂ (le_max_right n₁ n₂) hB₂), ?_⟩
  ext ξ; simp only [pathCylSet, Set.mem_inter_iff, Set.mem_preimage]
  rw [← Function.comp_apply (f := frestrictLe₂ _), frestrictLe₂_comp_frestrictLe,
    ← Function.comp_apply (f := frestrictLe₂ _), frestrictLe₂_comp_frestrictLe]
private lemma generateFrom_pathCylSystem (α : Type*) [MeasurableSpace α] :
    MeasurableSpace.generateFrom (pathCylSystem α) = MeasurableSpace.pi := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (iSup_le fun n ↦ ?_)
  · rintro _ ⟨n, B, hB, rfl⟩; exact measurable_frestrictLe n hB
  · rw [MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨V, hV, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨n, (fun g : Finset.Iic n → α ↦ g ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' V,
        measurable_pi_apply _ hV, rfl⟩
private def pathGlue {α : Type*} (n : ℕ) (p : (Finset.Iic n → α) × α) :
    Finset.Iic (n + 1) → α :=
  fun i ↦ if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2
private lemma measurable_pathGlue {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (pathGlue (α := α) n) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 ≤ n
  · simp only [pathGlue, hi, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [pathGlue, hi, ↓reduceDIte]; exact measurable_snd
private lemma pathGlue_frestrictLe {α : Type*} (n : ℕ) (η : ℕ → α) :
    pathGlue n (frestrictLe n η, η (n + 1)) = frestrictLe (n + 1) η := by
  ext i; by_cases hi : i.1 ≤ n
  · simp [pathGlue, hi]
  · simp [pathGlue, show i.1 = n + 1 by have hi' := Finset.mem_Iic.mp i.2; omega]
private lemma map_frestrictLe_succ_eq_map_pathGlue {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (n : ℕ) :
    P.map (frestrictLe (n + 1)) =
      (P.map (fun η : ℕ → α ↦ (frestrictLe n η, η (n + 1)))).map (pathGlue n) := by
  rw [Measure.map_map (measurable_pathGlue n)
    ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  congr 1; exact funext fun η ↦ (pathGlue_frestrictLe n η).symm
private lemma map_compProd_eq_of_kernel_push {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (P₁ : Measure α₁) [SFinite P₁] (P₂ : Measure α₂) [SFinite P₂]
    (K₁ : Kernel α₁ β₁) [IsSFiniteKernel K₁] (K₂ : Kernel α₂ β₂) [IsSFiniteKernel K₂]
    (φ : α₁ → α₂) (hφ : Measurable φ) (ψ : α₁ × β₁ → α₂ × β₂) (hψ : Measurable ψ)
    (hpref : P₁.map φ = P₂)
    (hker : ∀ (a : α₁) (s : Set (α₂ × β₂)), MeasurableSet s →
      K₁ a (Prod.mk a ⁻¹' (ψ ⁻¹' s)) = K₂ (φ a) (Prod.mk (φ a) ⁻¹' s)) :
    (P₁ ⊗ₘ K₁).map ψ = P₂ ⊗ₘ K₂ := by
  ext s hs
  have hrhs : ∫⁻ a₂, K₂ a₂ (Prod.mk a₂ ⁻¹' s) ∂P₂ =
      ∫⁻ a₁, K₂ (φ a₁) (Prod.mk (φ a₁) ⁻¹' s) ∂P₁ := by
    rw [← hpref]; exact lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ
  rw [Measure.map_apply hψ hs, Measure.compProd_apply (hψ hs), Measure.compProd_apply hs, hrhs]
  exact lintegral_congr fun a₁ ↦ hker a₁ s hs
private abbrev pointStepKernel {α : Type*} [MeasurableSpace α] (K : Kernel α α) (m : ℕ) :
    Kernel (Finset.Iic m → α) α :=
  K.comap (fun h : Finset.Iic m → α ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

private lemma frestrictLe_map_trajMeasure_comp_of_kernel_comm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ : Measure α) [IsProbabilityMeasure P₀] (Q₀ : Measure β) [IsProbabilityMeasure Q₀]
    (K : Kernel α α) [IsMarkovKernel K] (L : Kernel β β) [IsMarkovKernel L]
    (f : α → β) (hf : Measurable f) (h0 : P₀.map f = Q₀)
    (hKL : ∀ a : α, (K a).map f = L (f a)) :
    ∀ n : ℕ,
      ((Kernel.trajMeasure (X := fun _ ↦ α) P₀ (pointStepKernel K)).map
        (fun ξ k ↦ f (ξ k))).map (frestrictLe n) =
      (Kernel.trajMeasure (X := fun _ ↦ β) Q₀ (pointStepKernel L)).map (frestrictLe n)
  | 0 => by
    let P := Kernel.trajMeasure (X := fun _ ↦ α) P₀ (pointStepKernel K)
    let Q := Kernel.trajMeasure (X := fun _ ↦ β) Q₀ (pointStepKernel L)
    let φ₀ : (Finset.Iic 0 → α) → (Finset.Iic 0 → β) := fun g i ↦ f (g i)
    have hφ₀ : Measurable φ₀ := measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
    have hfseq : Measurable fun ξ : ℕ → α ↦ fun k ↦ f (ξ k) :=
      measurable_pi_iff.mpr fun k ↦ hf.comp (measurable_pi_apply k)
    have hp0 : P.map (frestrictLe 0) =
        P₀.map (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ α).symm := by
      dsimp [P]; rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, bind_id_eq]
    have hq0 : Q.map (frestrictLe 0) =
        Q₀.map (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ β).symm := by
      dsimp [Q]; rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, bind_id_eq]
    have hpush : (P.map (fun ξ k ↦ f (ξ k))).map (frestrictLe 0) =
        (P.map (frestrictLe 0)).map φ₀ := by
      rw [Measure.map_map (measurable_frestrictLe 0) hfseq]; symm
      rw [Measure.map_map hφ₀ (measurable_frestrictLe 0)]; rfl
    rw [hpush, hp0, hq0, ← h0, Measure.map_map hφ₀ (MeasurableEquiv.piUnique _).symm.measurable]
    symm; rw [Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable hf]; rfl
  | n + 1 => by
    let P := Kernel.trajMeasure (X := fun _ ↦ α) P₀ (pointStepKernel K)
    let Q := Kernel.trajMeasure (X := fun _ ↦ β) Q₀ (pointStepKernel L)
    let φ : (Finset.Iic n → α) → (Finset.Iic n → β) := fun g i ↦ f (g i)
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
    have hfseq : Measurable fun ξ : ℕ → α ↦ fun k ↦ f (ξ k) :=
      measurable_pi_iff.mpr fun k ↦ hf.comp (measurable_pi_apply k)
    let ψ : (Finset.Iic n → α) × α → (Finset.Iic n → β) × β := fun p ↦ (φ p.1, f p.2)
    have hψ : Measurable ψ := (hφ.comp measurable_fst).prodMk (hf.comp measurable_snd)
    have hpref : (P.map (frestrictLe n)).map φ = Q.map (frestrictLe n) := by
      rw [← frestrictLe_map_trajMeasure_comp_of_kernel_comm P₀ Q₀ K L f hf h0 hKL n,
        Measure.map_map (measurable_frestrictLe n) hfseq]; symm
      rw [Measure.map_map hφ (measurable_frestrictLe n)]; rfl
    have hpush : (P.map (fun ξ k ↦ f (ξ k))).map (fun η ↦ (frestrictLe n η, η (n + 1))) =
        (P.map (fun ξ ↦ (frestrictLe n ξ, ξ (n + 1)))).map ψ := by
      rw [Measure.map_map ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))) hfseq]
      symm
      rw [Measure.map_map hψ ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]; rfl
    have hpair : (P.map (fun ξ k ↦ f (ξ k))).map (fun η ↦ (frestrictLe n η, η (n + 1))) =
        Q.map (fun η ↦ (frestrictLe n η, η (n + 1))) := by
      rw [hpush, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      refine map_compProd_eq_of_kernel_push _ _ _ _ φ hφ ψ hψ hpref fun g s hs ↦ ?_
      rw [Kernel.comap_apply, Kernel.comap_apply, ← hKL,
        Measure.map_apply hf (measurable_prodMk_left hs)]; rfl
    rw [map_frestrictLe_succ_eq_map_pathGlue, map_frestrictLe_succ_eq_map_pathGlue, hpair]

private lemma map_trajMeasure_comp_of_kernel_comm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₀ : Measure α) [IsProbabilityMeasure P₀] (Q₀ : Measure β) [IsProbabilityMeasure Q₀]
    (K : Kernel α α) [IsMarkovKernel K] (L : Kernel β β) [IsMarkovKernel L]
    (f : α → β) (hf : Measurable f) (h0 : P₀.map f = Q₀)
    (hKL : ∀ a : α, (K a).map f = L (f a)) :
    (Kernel.trajMeasure (X := fun _ ↦ α) P₀ (pointStepKernel K)).map (fun ξ k ↦ f (ξ k)) =
      Kernel.trajMeasure (X := fun _ ↦ β) Q₀ (pointStepKernel L) := by
  have hm : Measurable fun ξ : ℕ → α ↦ fun k ↦ f (ξ k) :=
    measurable_pi_iff.mpr fun k ↦ hf.comp (measurable_pi_apply k)
  have : IsProbabilityMeasure
      ((Kernel.trajMeasure (X := fun _ ↦ α) P₀ (pointStepKernel K)).map (fun ξ k ↦ f (ξ k))) :=
    isProbabilityMeasure_map_of_measurable _ hm
  refine measure_eq_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pathCylSystem β).symm (isPiSystem_pathCylSystem β) ?_
  rintro _ ⟨n, B, hB, rfl⟩
  rw [← Measure.map_apply (measurable_frestrictLe n) hB,
    ← Measure.map_apply (measurable_frestrictLe n) hB,
    frestrictLe_map_trajMeasure_comp_of_kernel_comm P₀ Q₀ K L f hf h0 hKL n]

private lemma quenchedPathLaw_cylinder_singleton {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (ω : EnvSpace d) (x : Fin d → ℤ) :
    ∀ (n : ℕ) (γ : Finset.Iic n → Fin d → ℤ),
      quenchedPathLaw E ω x (pathCylSet n {γ}) =
        (if x = γ ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ then 1 else 0) *
          ∏ j : Fin n, ENNReal.ofReal
            (stepProb (E (ω (γ ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩)))
              (γ ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩ -
                γ ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩))
  | 0, γ => by
    have hmap0 : (quenchedPathLaw E ω x).map (frestrictLe 0) =
        (Measure.dirac x).map (MeasurableEquiv.piUnique _).symm := by
      rw [quenchedPathLaw, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, bind_id_eq]
    have hγ_eq : ((MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin d → ℤ).symm ⁻¹' {γ}) =
        {γ ⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      refine ⟨fun h ↦ by simpa using h ⟨0, Finset.mem_Iic.mpr le_rfl⟩, fun h i ↦ ?_⟩
      rw [Subsingleton.elim i ⟨0, Finset.mem_Iic.mpr le_rfl⟩]; simpa using h
    rw [← Measure.map_apply (measurable_frestrictLe 0) (measurableSet_singleton γ), hmap0,
      Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (measurableSet_singleton γ),
      hγ_eq, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton]
    simp [Pi.single_apply]
  | n + 1, γ => by
    let P := quenchedPathLaw E ω x
    let K := quenchedStepKernel E ω
    let γ₀ : Finset.Iic n → Fin d → ℤ :=
      fun i ↦ γ ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
    let y : Fin d → ℤ := γ ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
    have hsplit : pathCylSet (n + 1) {γ} =
        (fun ξ : ℕ → Fin d → ℤ ↦ (frestrictLe n ξ, ξ (n + 1))) ⁻¹' {(γ₀, y)} := by
      ext ξ; simp only [pathCylSet, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        funext_iff, frestrictLe_apply, γ₀, y]
      refine ⟨fun h ↦ ⟨fun i ↦ h ⟨i.1, Finset.mem_Iic.mpr
        (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩,
        h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
      by_cases hi : i.1 ≤ n
      · exact h1 ⟨i.1, Finset.mem_Iic.mpr hi⟩
      · rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ by
          ext; have hi' := Finset.mem_Iic.mp i.2; dsimp at *; omega]; exact h2
    have hstep : P.map (frestrictLe n) ⊗ₘ pointStepKernel K n =
        P.map (fun ξ ↦ (frestrictLe n ξ, ξ (n + 1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hsing : MeasurableSet ({(γ₀, y)} :
        Set ((Finset.Iic n → Fin d → ℤ) × (Fin d → ℤ))) := measurableSet_singleton _
    rw [hsplit, ← Measure.map_apply (by fun_prop) hsing, ← hstep,
      Measure.compProd_apply hsing, lintegral_countable']
    simp_rw [Kernel.comap_apply]
    have hsingle_sum : (∑' z : Finset.Iic n → Fin d → ℤ,
        K (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (Prod.mk z ⁻¹' {(γ₀, y)}) *
          (P.map (frestrictLe n)) {z}) =
        (P.map (frestrictLe n)) {γ₀} * K (γ₀ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) {y} := by
      rw [tsum_eq_single γ₀]
      · rw [mul_comm]; congr 2; ext w; simp
      · intro z hz; rw [show Prod.mk z ⁻¹' ({(γ₀, y)} : Set _) = ∅ by ext w; simp [hz]]; simp
    rw [show (∑' z : Finset.Iic n → Fin d → ℤ,
          K (z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (Prod.mk z ⁻¹' {(γ₀, y)}) *
            (P.map (frestrictLe n)) {z}) =
        (P.map (frestrictLe n)) {γ₀} * K (γ₀ ⟨n, Finset.mem_Iic.mpr le_rfl⟩) {y} from hsingle_sum,
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton γ₀),
      quenchedPathLaw_cylinder_singleton E ω x n γ₀, quenchedStepKernel_singleton,
      Fin.prod_univ_castSucc]
    simp only [γ₀, y, Fin.val_castSucc, Fin.val_last]; ring

/-- Quenched path Markov kernel `ω ↦ quenchedPathLaw E ω x` from `EnvSpace d` to
`ℕ → Fin d → ℤ`. -/
def quenchedPathKernel {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (hE : Measurable E) (x : Fin d → ℤ) : Kernel (EnvSpace d) (ℕ → Fin d → ℤ) where
  toFun ω := quenchedPathLaw E ω x
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pathCylSystem (Fin d → ℤ)).symm
      (isPiSystem_pathCylSystem (Fin d → ℤ)) ?_
    rintro _ ⟨n, B, _, rfl⟩
    rw [show (fun ω : EnvSpace d ↦ quenchedPathLaw E ω x (pathCylSet n B)) =
        fun ω ↦ ∑' γ : B, quenchedPathLaw E ω x (pathCylSet n {γ.1}) by
      ext ω; rw [show pathCylSet n B = ⋃ γ : B, pathCylSet n {γ.1} by ext ξ; simp [pathCylSet],
        measure_iUnion
          (fun _ _ hab ↦ (Set.disjoint_singleton.mpr (fun h ↦ hab (Subtype.ext h))).preimage _)
          (fun γ ↦ measurable_frestrictLe n (measurableSet_singleton γ.1))]]
    refine Measurable.tsum fun γ ↦ ?_
    simp_rw [quenchedPathLaw_cylinder_singleton E _ x n γ.1]
    exact (Finset.measurable_fun_prod _ fun j _ ↦ Measurable.ennreal_ofReal
      ((measurable_stepProb _).comp (hE.comp
        (measurable_pi_apply (γ.1 ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩))))).const_mul _

@[simp, grind =] theorem quenchedPathKernel_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (x : Fin d → ℤ)
    (ω : EnvSpace d) : quenchedPathKernel E hE x ω = quenchedPathLaw E ω x := by rfl

/-- `quenchedPathKernel E hE x` is a Markov kernel. -/
instance instIsMarkovKernelQuenchedPathKernel {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (x : Fin d → ℤ) :
    IsMarkovKernel (quenchedPathKernel E hE x) where
  isProbabilityMeasure _ := instIsProbabilityMeasureQuenchedPathLaw E _ x

/-- Annealed joint law $\mathbb{P}_{E,\mu}^x = \mu \otimes P_E^x$ on
`EnvSpace d × (ℕ → Fin d → ℤ)`. -/
@[expose] def annealedJointLaw {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (x : Fin d → ℤ) :
    Measure (EnvSpace d × (ℕ → Fin d → ℤ)) := μ ⊗ₘ quenchedPathKernel E hE x
/-- Definition of `annealedJointLaw`. -/
theorem annealedJointLaw_def {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (x : Fin d → ℤ) :
    annealedJointLaw μ E hE x = μ ⊗ₘ quenchedPathKernel E hE x := rfl

/-- `annealedJointLaw μ E hE x` is a probability measure. -/
instance instIsProbabilityMeasureAnnealedJointLaw {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E)
    (x : Fin d → ℤ) : IsProbabilityMeasure (annealedJointLaw μ E hE x) := by
  rw [annealedJointLaw]; infer_instance

/-- One-step transition kernel $R_E(\omega, \cdot) =
\sum_{k=0}^{2d} E(\omega(0))_k\,\delta_{\tau_{e(k)}\omega}$ of the environment viewed from the
particle. -/
def envViewKernel {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    Kernel (EnvSpace d) (EnvSpace d) where
  toFun ω := ∑ k : Fin (2 * d + 1),
    ENNReal.ofReal ((E (ω 0)).1 k) • Measure.dirac (envShift (stepVec d k) ω)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [finset_sum_measure_apply _ hs, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact Finset.measurable_fun_sum _ fun k _ ↦
      (Measurable.ennreal_ofReal ((measurable_pi_apply k).comp
        (measurable_subtype_coe.comp (hE.comp (measurable_pi_apply 0))))).mul
        (measurable_one.indicator (measurable_envShift (stepVec d k) hs))

@[simp, grind =] theorem envViewKernel_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (ω : EnvSpace d) :
    envViewKernel E hE ω = ∑ k : Fin (2 * d + 1),
      ENNReal.ofReal ((E (ω 0)).1 k) • Measure.dirac (envShift (stepVec d k) ω) := by rfl

/-- `envViewKernel E hE` is a Markov kernel on `EnvSpace d`. -/
instance instIsMarkovKernelEnvViewKernel {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    IsMarkovKernel (envViewKernel E hE) where
  isProbabilityMeasure ω := by
    refine ⟨?_⟩; rw [envViewKernel_apply]
    simp only [finset_sum_measure_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (E (ω 0)).nonneg k), (E (ω 0)).sum_eq_one,
      ENNReal.ofReal_one]

/-- Quenched trajectory law $Q_{E,\omega}$ on `ℕ → EnvSpace d` of the environment viewed from
the particle started at `ω`. -/
@[expose] def envChainLaw {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (hE : Measurable E) (ω : EnvSpace d) : Measure (ℕ → EnvSpace d) :=
  Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) (Measure.dirac ω) fun n ↦
    (envViewKernel E hE).comap
      (fun h : Finset.Iic n → EnvSpace d ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)

/-- `envChainLaw E hE ω` is a probability measure on `ℕ → EnvSpace d`. -/
instance instIsProbabilityMeasureEnvChainLaw {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (ω : EnvSpace d) :
    IsProbabilityMeasure (envChainLaw E hE ω) := by rw [envChainLaw]; infer_instance

/-- Canonical environment-trajectory map $\Psi(\omega, \xi)_n = \tau_{\xi_n}\omega$. -/
def envTrajMap {d : ℕ} (p : EnvSpace d × (ℕ → Fin d → ℤ)) (n : ℕ) : EnvSpace d :=
  envShift (p.2 n) p.1

@[simp, grind =] theorem envTrajMap_apply {d : ℕ} (p : EnvSpace d × (ℕ → Fin d → ℤ)) (n : ℕ) :
    envTrajMap p n = envShift (p.2 n) p.1 := by rfl

/-- Borel measurability of the canonical environment-trajectory map `envTrajMap`. -/
theorem measurable_envTrajMap {d : ℕ} : Measurable (envTrajMap (d := d)) := by
  refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun y U hU ↦ ?_
  rw [show (fun p : EnvSpace d × (ℕ → Fin d → ℤ) ↦ envTrajMap p n y) ⁻¹' U =
      ⋃ z : Fin d → ℤ, ((fun p : EnvSpace d × (ℕ → Fin d → ℤ) ↦ p.2 n) ⁻¹' {z}) ∩
        ((fun p : EnvSpace d × (ℕ → Fin d → ℤ) ↦ p.1 (z + y)) ⁻¹' U) by
    ext p; simp [envTrajMap_apply, envShift_apply]]
  exact MeasurableSet.iUnion fun z ↦
    (((measurable_pi_apply n).comp measurable_snd) (measurableSet_singleton z)).inter
      (((measurable_pi_apply (z + y)).comp measurable_fst) hU)

/-- Spatial translation covariance of quenched path laws:
`(x + ·)_* P_{E, τ_x ω}^y = P_{E, ω}^{x + y}`. -/
theorem quenchedPathLaw_translate {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (ω : EnvSpace d) (x y : Fin d → ℤ) :
    (quenchedPathLaw E (envShift x ω) y).map (fun ξ n ↦ x + ξ n) =
      quenchedPathLaw E ω (x + y) :=
  map_trajMeasure_comp_of_kernel_comm (Measure.dirac y) (Measure.dirac (x + y))
    (quenchedStepKernel E (envShift x ω)) (quenchedStepKernel E ω)
    (fun z ↦ x + z) (measurable_of_countable _)
    (Measure.map_dirac' (measurable_of_countable _) y)
    (quenchedStepKernel_translate E ω x)

/-- Under the quenched walk law started at `0`, the environment-viewed-from-the-particle process
`n ↦ envShift (ξ n) ω` has law `envChainLaw E hE ω`. -/
theorem map_envTrajMap_quenchedPathLaw {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (ω : EnvSpace d) :
    (quenchedPathLaw E ω 0).map (fun ξ n ↦ envShift (ξ n) ω) = envChainLaw E hE ω := by
  refine map_trajMeasure_comp_of_kernel_comm (Measure.dirac 0) (Measure.dirac ω)
    (quenchedStepKernel E ω) (envViewKernel E hE)
    (fun z ↦ envShift z ω) (measurable_of_countable _)
    (by rw [Measure.map_dirac' (measurable_of_countable _) 0, envShift_zero]) fun z ↦ ?_
  ext s hs
  rw [Measure.map_apply (f := fun w ↦ envShift w ω) (measurable_of_countable _) hs,
    quenchedStepKernel, envViewKernel, Kernel.coe_mk, Kernel.coe_mk,
    finset_sum_measure_apply _ (measurable_of_countable _ hs), finset_sum_measure_apply _ hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_of_countable _ hs),
    Measure.dirac_apply' _ hs]
  by_cases h : envShift (z + stepVec d k) ω ∈ s <;> simp [envShift_apply, ← envShift_add, h]

/-- Markov kernel `ω ↦ envChainLaw E hE ω` of the environment viewed from the particle. -/
def envChainKernel {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    Kernel (EnvSpace d) (ℕ → EnvSpace d) where
  toFun ω := envChainLaw E hE ω
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pathCylSystem (EnvSpace d)).symm
      (isPiSystem_pathCylSystem (EnvSpace d)) ?_
    rintro _ ⟨n, B, hB, rfl⟩
    let Γ := Finset.Iic n → Fin d → ℤ
    have hform : ∀ ω : EnvSpace d, envChainLaw E hE ω (pathCylSet n B) =
        ∑' γ : Γ, {ω' : EnvSpace d | (fun i : Finset.Iic n ↦ envShift (γ i) ω') ∈ B}.indicator
          1 ω * quenchedPathLaw E ω 0 (pathCylSet n {γ}) := fun ω ↦ by
      have hq : (quenchedPathLaw E ω 0).map (fun ξ ↦ envTrajMap (ω, ξ)) = envChainLaw E hE ω :=
        map_envTrajMap_quenchedPathLaw E hE ω
      rw [← hq, Measure.map_apply (f := fun ξ : ℕ → Fin d → ℤ ↦ envTrajMap (ω, ξ))
        (measurable_envTrajMap.comp (measurable_const.prodMk measurable_id))
        (measurable_frestrictLe n hB)]
      have hpre : (fun ξ : ℕ → Fin d → ℤ ↦ envTrajMap (ω, ξ)) ⁻¹' pathCylSet n B =
          ⋃ γ : Γ, (pathCylSet n {γ}) ∩
            {_ξ : ℕ → Fin d → ℤ | (fun i : Finset.Iic n ↦ envShift (γ i) ω) ∈ B} := by
        ext ξ; simp only [pathCylSet, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨frestrictLe n ξ, rfl, h⟩, by rintro ⟨γ, rfl, h⟩; exact h⟩
      rw [hpre, measure_iUnion
        (fun _ _ hne ↦ Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          ((Set.disjoint_singleton.mpr hne).preimage _))
        (fun γ ↦ (measurable_frestrictLe n (measurableSet_singleton γ)).inter
          (MeasurableSet.const _))]
      refine tsum_congr fun γ ↦ ?_
      by_cases hγB : (fun i : Finset.Iic n ↦ envShift (γ i) ω) ∈ B <;> simp [hγB]
    simp_rw [hform]
    exact Measurable.tsum fun γ ↦
      (measurable_one.indicator ((measurable_pi_iff.mpr fun i ↦ measurable_envShift (γ i)) hB)).mul
        (Kernel.measurable_coe (quenchedPathKernel E hE 0)
          (measurable_frestrictLe n (measurableSet_singleton γ)))

@[simp, grind =] theorem envChainKernel_apply {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) (ω : EnvSpace d) :
    envChainKernel E hE ω = envChainLaw E hE ω := by rfl

/-- `envChainKernel E hE` is a Markov kernel. -/
instance instIsMarkovKernelEnvChainKernel {d : ℕ}
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    IsMarkovKernel (envChainKernel E hE) where
  isProbabilityMeasure _ := instIsProbabilityMeasureEnvChainLaw E hE _

/-- Joint law $\mathbb{Q}_{E,\mu} = \mu \otimes Q_E$ on `EnvSpace d × (ℕ → EnvSpace d)` of the
initial environment and the environment-viewed-from-the-particle Markov chain. -/
@[expose] def envChainLawOfMeasure {d : ℕ} (μ : Measure (EnvSpace d))
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    Measure (EnvSpace d × (ℕ → EnvSpace d)) :=
  μ ⊗ₘ envChainKernel E hE

/-- `envChainLawOfMeasure μ E hE` is a probability measure. -/
instance instIsProbabilityMeasureEnvChainLawOfMeasure {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    IsProbabilityMeasure (envChainLawOfMeasure μ E hE) := by
  rw [envChainLawOfMeasure]; infer_instance

/-- Canonical path intertwining between the annealed walk law started at `0` and the joint
environment-chain law: `(ω, ξ) ↦ (ω, envTrajMap (ω, ξ))` pushes `annealedJointLaw μ E hE 0`
forward to `envChainLawOfMeasure μ E hE`. -/
theorem map_envTrajMap_annealedJointLaw {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    (annealedJointLaw μ E hE 0).map (fun p ↦ (p.1, envTrajMap p)) =
      envChainLawOfMeasure μ E hE := by
  ext s hs
  have hmap : Measurable fun p : EnvSpace d × (ℕ → Fin d → ℤ) ↦ (p.1, envTrajMap p) :=
    measurable_fst.prodMk measurable_envTrajMap
  rw [Measure.map_apply hmap hs, annealedJointLaw, envChainLawOfMeasure,
    Measure.compProd_apply (hmap hs), Measure.compProd_apply hs]
  refine lintegral_congr fun ω ↦ ?_
  have hq : (quenchedPathLaw E ω 0).map (fun ξ ↦ envTrajMap (ω, ξ)) = envChainLaw E hE ω :=
    map_envTrajMap_quenchedPathLaw E hE ω
  rw [quenchedPathKernel_apply, envChainKernel_apply,
    show Prod.mk ω ⁻¹' ((fun p : EnvSpace d × (ℕ → Fin d → ℤ) ↦ (p.1, envTrajMap p)) ⁻¹' s) =
      (fun ξ ↦ envTrajMap (ω, ξ)) ⁻¹' (Prod.mk ω ⁻¹' s) from rfl,
    ← hq, Measure.map_apply (f := fun ξ : ℕ → Fin d → ℤ ↦ envTrajMap (ω, ξ))
      (measurable_envTrajMap.comp (measurable_const.prodMk measurable_id))
      (measurable_prodMk_left hs)]

private lemma map_eval_zero_envChainLaw {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (hE : Measurable E) (ω : EnvSpace d) :
    (envChainLaw E hE ω).map (fun η ↦ η 0) = Measure.dirac ω := by
  have h0 : (envChainLaw E hE ω).map (frestrictLe 0) =
      (Measure.dirac ω).map (MeasurableEquiv.piUnique _).symm := by
    rw [envChainLaw, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, bind_id_eq]
  have hcomp : ((envChainLaw E hE ω).map (frestrictLe 0)).map
      (fun g : Finset.Iic 0 → EnvSpace d ↦ g ⟨0, Finset.mem_Iic.mpr le_rfl⟩) =
      (envChainLaw E hE ω).map (fun η ↦ η 0) :=
    Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0)
  rw [← hcomp, h0,
    Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.piUnique _).symm.measurable,
    Measure.map_dirac' (by fun_prop) ω]; rfl
private abbrev envStepKernel {d : ℕ} (E : TransitionSimplex d → TransitionSimplex d)
    (hE : Measurable E) (n : ℕ) : Kernel (Finset.Iic n → EnvSpace d) (EnvSpace d) :=
  pointStepKernel (envViewKernel E hE) n
private lemma snd_envChainLawOfMeasure {d : ℕ} (ν : Measure (EnvSpace d)) [IsProbabilityMeasure ν]
    (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    (envChainLawOfMeasure ν E hE).map Prod.snd =
      Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) ν (envStepKernel E hE) := by
  ext s hs
  have hω : ∀ a : EnvSpace d, envChainKernel E hE a =
      (Kernel.traj (envStepKernel E hE) 0) ((MeasurableEquiv.piUnique _).symm a) := fun a ↦ by
    rw [envChainKernel_apply, envChainLaw, Kernel.trajMeasure,
      Measure.map_dirac' (f := (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ EnvSpace d).symm)
        (MeasurableEquiv.piUnique _).symm.measurable a,
      Measure.dirac_bind (Kernel.measurable _)]
  rw [Measure.map_apply measurable_snd hs, envChainLawOfMeasure,
    Measure.compProd_apply (measurable_snd hs), Kernel.trajMeasure,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hs) (MeasurableEquiv.piUnique _).symm.measurable]
  simp_rw [hω]; rfl
private lemma frestrictLe_shift_trajMeasure_env {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    ∀ m : ℕ,
      ((Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) μ (envStepKernel E hE)).map
        (fun η n ↦ η (n + 1))).map (frestrictLe m) =
      (Kernel.trajMeasure (X := fun _ ↦ EnvSpace d)
        (envViewKernel E hE ∘ₘ μ) (envStepKernel E hE)).map (frestrictLe m)
  | 0 => by
    let P := Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) μ (envStepKernel E hE)
    let Q := Kernel.trajMeasure (X := fun _ ↦ EnvSpace d)
      (envViewKernel E hE ∘ₘ μ) (envStepKernel E hE)
    have hsh : Measurable fun η : ℕ → EnvSpace d ↦ fun n : ℕ ↦ η (n + 1) :=
      measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
    have hev1 : P.map (fun η : ℕ → EnvSpace d ↦ η 1) = envViewKernel E hE ∘ₘ μ := by
      dsimp [P]; rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_pi_apply 1),
        Kernel.map_traj_succ_self (a := 0)]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
        lintegral_map (Kernel.measurable_coe _ hs) (MeasurableEquiv.piUnique _).symm.measurable,
        Measure.bind_apply hs (Kernel.measurable _).aemeasurable]; rfl
    have hpush : (P.map (fun η n ↦ η (n + 1))).map (frestrictLe 0) =
        (P.map (fun η : ℕ → EnvSpace d ↦ η 1)).map
          (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ EnvSpace d).symm := by
      rw [Measure.map_map (measurable_frestrictLe 0) hsh]; symm
      rw [Measure.map_map (MeasurableEquiv.piUnique _).symm.measurable (measurable_pi_apply 1)]
      congr 1; ext η i; rw [Subsingleton.elim i ⟨0, Finset.mem_Iic.mpr le_rfl⟩]; rfl
    have h0 : Q.map (frestrictLe 0) =
        (envViewKernel E hE ∘ₘ μ).map (MeasurableEquiv.piUnique _).symm := by
      dsimp [Q]; rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, bind_id_eq]
    exact (hpush.trans (congrArg _ hev1)).trans h0.symm
  | m + 1 => by
    let P := Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) μ (envStepKernel E hE)
    let Q := Kernel.trajMeasure (X := fun _ ↦ EnvSpace d)
      (envViewKernel E hE ∘ₘ μ) (envStepKernel E hE)
    have hsh : Measurable fun η : ℕ → EnvSpace d ↦ fun n : ℕ ↦ η (n + 1) :=
      measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
    let sp : (Finset.Iic (m + 1) → EnvSpace d) → (Finset.Iic m → EnvSpace d) :=
      fun g i ↦ g ⟨i.1 + 1, Finset.mem_Iic.mpr (by have hi := Finset.mem_Iic.mp i.2; omega)⟩
    have hsp : Measurable sp := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    let ψ : (Finset.Iic (m + 1) → EnvSpace d) × EnvSpace d →
        (Finset.Iic m → EnvSpace d) × EnvSpace d := fun p ↦ (sp p.1, p.2)
    have hψ : Measurable ψ := (hsp.comp measurable_fst).prodMk measurable_snd
    have hstep1 : P.map (frestrictLe (m + 1)) ⊗ₘ envStepKernel E hE (m + 1) =
        P.map (fun η ↦ (frestrictLe (m + 1) η, η (m + 2))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hstep2 : Q.map (frestrictLe m) ⊗ₘ envStepKernel E hE m =
        Q.map (fun η ↦ (frestrictLe m η, η (m + 1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hpref : (P.map (frestrictLe (m + 1))).map sp = Q.map (frestrictLe m) := by
      rw [← frestrictLe_shift_trajMeasure_env μ E hE m,
        Measure.map_map (measurable_frestrictLe m) hsh]
      symm; rw [Measure.map_map hsp (measurable_frestrictLe (m + 1))]; rfl
    have hpush : (P.map (fun η n ↦ η (n + 1))).map (fun η ↦ (frestrictLe m η, η (m + 1))) =
        (P.map (fun η ↦ (frestrictLe (m + 1) η, η (m + 2)))).map ψ := by
      rw [Measure.map_map ((measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))) hsh]
      symm; exact Measure.map_map hψ
        ((measurable_frestrictLe (m + 1)).prodMk (measurable_pi_apply (m + 2)))
    have hpair : (P.map (fun η n ↦ η (n + 1))).map (fun η ↦ (frestrictLe m η, η (m + 1))) =
        Q.map (fun η ↦ (frestrictLe m η, η (m + 1))) := by
      rw [hpush, ← hstep1, ← hstep2]
      exact map_compProd_eq_of_kernel_push _ _ _ _ sp hsp ψ hψ hpref fun _ _ _ ↦ rfl
    rw [map_frestrictLe_succ_eq_map_pathGlue, map_frestrictLe_succ_eq_map_pathGlue, hpair]
private lemma map_shift_envChainLawOfMeasure_snd {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    ((envChainLawOfMeasure μ E hE).map Prod.snd).map (fun η n ↦ η (n + 1)) =
      (envChainLawOfMeasure (envViewKernel E hE ∘ₘ μ) E hE).map Prod.snd := by
  have hsh : Measurable fun η : ℕ → EnvSpace d ↦ fun n : ℕ ↦ η (n + 1) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  rw [snd_envChainLawOfMeasure μ E hE, snd_envChainLawOfMeasure (envViewKernel E hE ∘ₘ μ) E hE]
  have : IsProbabilityMeasure
      ((Kernel.trajMeasure (X := fun _ ↦ EnvSpace d) μ (envStepKernel E hE)).map
        (fun η n ↦ η (n + 1))) := isProbabilityMeasure_map_of_measurable _ hsh
  refine measure_eq_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pathCylSystem (EnvSpace d)).symm (isPiSystem_pathCylSystem (EnvSpace d)) ?_
  rintro _ ⟨m, B, hB, rfl⟩
  rw [← Measure.map_apply (measurable_frestrictLe m) hB,
    ← Measure.map_apply (measurable_frestrictLe m) hB, frestrictLe_shift_trajMeasure_env μ E hE m]

/-- The trajectory law `(envChainLawOfMeasure μ E hE).map Prod.snd` of the environment viewed
from the particle is time-shift invariant iff `envViewKernel E hE ∘ₘ μ = μ`. -/
theorem isStationary_envChainLawOfMeasure_iff {d : ℕ} (μ : Measure (EnvSpace d))
    [IsProbabilityMeasure μ] (E : TransitionSimplex d → TransitionSimplex d) (hE : Measurable E) :
    ((envChainLawOfMeasure μ E hE).map Prod.snd).map (fun η n ↦ η (n + 1)) =
        (envChainLawOfMeasure μ E hE).map Prod.snd ↔
      envViewKernel E hE ∘ₘ μ = μ := by
  have h_map0 : ∀ (ν : Measure (EnvSpace d)) [IsProbabilityMeasure ν],
      ((envChainLawOfMeasure ν E hE).map Prod.snd).map (fun η : ℕ → EnvSpace d ↦ η 0) = ν := by
    intro ν _; ext s hs
    rw [Measure.map_apply (measurable_pi_apply 0) hs,
      Measure.map_apply measurable_snd (measurable_pi_apply 0 hs),
      envChainLawOfMeasure, Measure.compProd_apply (measurable_snd (measurable_pi_apply 0 hs))]
    have h0 : ∀ ω : EnvSpace d, (envChainKernel E hE ω)
        (Prod.mk ω ⁻¹' (Prod.snd ⁻¹' ((fun η : ℕ → EnvSpace d ↦ η 0) ⁻¹' s))) =
        s.indicator 1 ω := fun ω ↦ by
      change (envChainLaw E hE ω) ((fun η : ℕ → EnvSpace d ↦ η 0) ⁻¹' s) = s.indicator 1 ω
      rw [← Measure.map_apply (measurable_pi_apply 0) hs,
        map_eval_zero_envChainLaw E hE ω, Measure.dirac_apply' _ hs]
    simp_rw [h0]; exact lintegral_indicator_one hs
  refine ⟨fun hstat ↦ ?_, fun hinv ↦ by rw [map_shift_envChainLawOfMeasure_snd]; simp only [hinv]⟩
  have hev0 := congrArg (Measure.map fun η : ℕ → EnvSpace d ↦ η 0) hstat
  rwa [map_shift_envChainLawOfMeasure_snd, h_map0, h_map0] at hev0

/-- Non-degenerate intended-domain witness: the deterministic uniform environment on $\mathbb{Z}^d$
is shift-ergodic, balanced, uniformly elliptic with $\kappa = (2d + 1)^{-1}$, and has strictly
positive-definite step covariance. -/
theorem exists_balanced_elliptic_ergodic_env (d : ℕ) :
    ∃ (μ : Measure (EnvSpace d)) (_ : IsProbabilityMeasure μ) (ω : EnvSpace d),
      IsShiftErgodic μ ∧ IsBalancedEnv ω ∧
        IsUniformlyEllipticEnvOn μ id (((2 * d + 1 : ℕ) : ℝ)⁻¹) ∧
        (stepCovMatrix (ω 0)).PosDef := by
  let ω₀ : EnvSpace d := fun _ ↦ uniformTransitionSimplex d
  refine ⟨Measure.dirac ω₀, Measure.dirac.isProbabilityMeasure, ω₀,
    ⟨fun x ↦ by rw [Measure.map_dirac' (measurable_envShift x) ω₀]; rfl, fun A hA _ ↦ ?_⟩,
    fun _ _ ↦ rfl, ⟨by positivity, ?_⟩,
    stepCovMatrix_posDef fun k _ ↦ by dsimp [ω₀, uniformTransitionSimplex]; positivity⟩
  · by_cases hω : ω₀ ∈ A <;> simp [Measure.dirac_apply' _ hA, hω]
  · simp only [id_eq]
    rw [ae_dirac_iff (by
      rw [show {ω : EnvSpace d | ∀ x (k : Fin (2 * d + 1)), k ≠ 0 →
          (((2 * d + 1 : ℕ) : ℝ)⁻¹) ≤ (ω x).1 k} =
          ⋂ (x : Fin d → ℤ) (k : Fin (2 * d + 1)) (_ : k ≠ 0),
            {ω : EnvSpace d | (((2 * d + 1 : ℕ) : ℝ)⁻¹) ≤ (ω x).1 k} by ext ω; simp]
      exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
          ((measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_pi_apply x))))]
    exact fun _ _ _ ↦ le_rfl

end QuenchedAnnealedAndIntertwining

end PaperLib.ProbabilityTheory
