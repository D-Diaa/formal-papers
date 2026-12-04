module

public import PaperLib.Analysis.Fourier.LambdaSet.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bounded Linear Extension of $\Lambda(r)$ Sets from $\ell^2(\Gamma)$ to $L^r(\mathbb{T}^d)$

Given a $\Lambda(r)$ set $\Gamma \subseteq \mathbb{Z}^d$ with constant $C \ge 0$ and exponent
$1 \le r < \infty$, the Fourier synthesis map sending a finitely supported coefficient sequence
$a \in c_{00}(\Gamma)$ to the trigonometric polynomial
$\sum_{n \in \Gamma} a_n e(\langle n, t \rangle) \in L^r([0, 1]^d)$ is bounded in the
$\ell^2(\Gamma)$ norm by $C$. Since $c_{00}(\Gamma)$ is dense in $\ell^2(\Gamma)$ and
$L^r([0, 1]^d)$ is a Banach space, Fourier synthesis extends uniquely to a bounded
$\mathbb{C}$-linear operator $\mathcal{S}_\Gamma \colon \ell^2(\Gamma) \to L^r([0, 1]^d)$ of
operator norm at most $C$.

Using character orthogonality on the unit cube $[0, 1]^d$ and the probability-measure embedding
$L^r([0, 1]^d) \hookrightarrow L^1([0, 1]^d)$ (for $1 \le r < \infty$), we identify the Fourier
coefficients of $\mathcal{S}_\Gamma(x)$ for every $x \in \ell^2(\Gamma)$ and deduce injectivity
of $\mathcal{S}_\Gamma$. When $2 \le r < \infty$, the continuous inclusion
$L^r([0, 1]^d) \hookrightarrow L^2([0, 1]^d)$ additionally yields the Plancherel identity
$\|\mathcal{S}_\Gamma(x)\|_{L^2([0, 1]^d)} = \|x\|_{\ell^2(\Gamma)}$ and the comparison
$\|\mathcal{S}_\Gamma(x)\|_{L^r([0, 1]^d)} \le C \|\mathcal{S}_\Gamma(x)\|_{L^2([0, 1]^d)}$.

## Main declarations

* `PaperLib.LambdaSet.finsuppToLp2`, `PaperLib.LambdaSet.norm_finsuppToLp2_eq_l2CoeffNorm`,
  `PaperLib.LambdaSet.denseRange_finsuppToLp2`:
  canonical $\mathbb{C}$-linear embedding of finitely supported sequences $\Gamma \to_0 \mathbb{C}$
  into $\ell^2(\Gamma)$ with exact $\ell^2$ norm identification and dense range.
* `PaperLib.LambdaSet.finsuppTrigPoly`, `PaperLib.LambdaSet.memLp_finsuppTrigPoly`,
  `PaperLib.LambdaSet.finsuppTrigSynthesis`, `PaperLib.LambdaSet.finsuppTrigSynthesisLinearMap`,
  `PaperLib.LambdaSet.norm_finsuppTrigSynthesis_eq_torusLpNorm`:
  finitely supported trigonometric synthesis into $L^r([0, 1]^d)$ and exact norm identification
  with `PaperLib.LambdaSet.torusLpNorm`.
* `PaperLib.LambdaSet.lambdaExtensionCLM`,
  `PaperLib.LambdaSet.lambdaExtensionCLM_apply_finsuppToLp2`,
  `PaperLib.LambdaSet.opNorm_lambdaExtensionCLM_le`, `PaperLib.LambdaSet.lambdaExtensionCLM_unique`,
  `PaperLib.LambdaSet.exists_continuousLinearMap_of_isLambdaSetWithConst`:
  the unique bounded linear extension $\ell^2(\Gamma) \to L^r([0, 1]^d)$ for $1 \le r < \infty$
  with operator norm at most $C$.
* `PaperLib.LambdaSet.integral_expTwoPiI_intRealDot_unitCube`,
  `PaperLib.LambdaSet.fourierCoeff_lambdaExtensionCLM_of_mem`,
  `PaperLib.LambdaSet.fourierCoeff_lambdaExtensionCLM_of_notMem`,
  `PaperLib.LambdaSet.lambdaExtensionCLM_injective`,
  `PaperLib.LambdaSet.eLpNorm_two_lambdaExtensionCLM`,
  `PaperLib.LambdaSet.norm_lambdaExtensionCLM_le_const_mul_l2`:
  character orthogonality on $[0, 1]^d$, Fourier coefficient identification and injectivity for
  all $1 \le r < \infty$, and the Plancherel $L^2$ isometry for $2 \le r < \infty$.
* `PaperLib.LambdaSet.exists_lambdaExtensionCLM_singleton_zero_three`:
  concrete active witness at $r = 3$ on $\Gamma = \{0\} \subseteq \mathbb{Z}^3$ achieving exact
  operator norm $1$.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PaperLib.LambdaSet

/-! ### Embedding of finitely supported sequences into $\ell^2(\Gamma)$ -/

section FinsuppToLp2

private lemma support_mapDomain_val {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) :
    (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support =
      a.support.map ⟨Subtype.val, Subtype.val_injective⟩ :=
  Finsupp.support_mapDomain_embedding ⟨Subtype.val, Subtype.val_injective⟩ a

private lemma support_mapDomain_val_subset {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) :
    ((a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support : Set (Fin d → ℤ)) ⊆ Γ := by
  intro n hn
  rw [Finset.mem_coe, support_mapDomain_val, Finset.mem_map] at hn
  rcases hn with ⟨m, _, rfl⟩
  exact m.2

/-- The canonical $\mathbb{C}$-linear embedding of finitely supported complex sequences on
$\Gamma \subseteq \mathbb{Z}^d$ into the Hilbert space $\ell^2(\Gamma)$. -/
def finsuppToLp2 {d : ℕ} (Γ : Set (Fin d → ℤ)) :
    (Γ →₀ ℂ) →ₗ[ℂ] lp (fun _ : Γ ↦ ℂ) 2 where
  toFun a :=
    ⟨fun n : Γ ↦ a n,
      (memℓp_zero (by
        have h : {n : Γ | a n ≠ 0} = (a.support : Set Γ) := by
          ext n
          exact Finsupp.mem_support_iff.symm
        rw [h]
        exact a.support.finite_toSet)).of_exponent_ge bot_le⟩
  map_add' _ _ := by
    ext n
    rfl
  map_smul' _ _ := by
    ext n
    rfl

lemma finsuppToLp2_def {d : ℕ} (Γ : Set (Fin d → ℤ)) (a : Γ →₀ ℂ) :
    (finsuppToLp2 Γ a : Γ → ℂ) = a := by
  rfl

@[simp]
lemma finsuppToLp2_apply {d : ℕ} (Γ : Set (Fin d → ℤ)) (a : Γ →₀ ℂ) (n : Γ) :
    finsuppToLp2 Γ a n = a n := by
  rfl

@[simp]
lemma finsuppToLp2_single {d : ℕ} (Γ : Set (Fin d → ℤ)) (n : Γ) (c : ℂ) :
    finsuppToLp2 Γ (Finsupp.single n c) = lp.single 2 n c := by
  classical
  ext m
  simp [lp.single_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma finsuppToLp2_injective {d : ℕ} (Γ : Set (Fin d → ℤ)) :
    Function.Injective (finsuppToLp2 Γ) := by
  intro a b h
  ext n
  exact congrArg (fun f : lp (fun _ : Γ ↦ ℂ) 2 ↦ f n) h

/-- The $\ell^2(\Gamma)$ norm of a finitely supported coefficient sequence coincides with
`PaperLib.LambdaSet.l2CoeffNorm` on its mapped support in $\mathbb{Z}^d$. -/
theorem norm_finsuppToLp2_eq_l2CoeffNorm {d : ℕ} (Γ : Set (Fin d → ℤ)) (a : Γ →₀ ℂ) :
    ‖finsuppToLp2 Γ a‖ =
      l2CoeffNorm (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support
        (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, l2CoeffNorm_def, support_mapDomain_val, Finset.sum_map]
  have htsum : ∑' n : Γ, ‖finsuppToLp2 Γ a n‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ n ∈ a.support, ‖a n‖ ^ (2 : ℝ) := by
    rw [tsum_eq_sum (s := a.support)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    · intro n hn
      have h0 : a n = 0 := Finsupp.notMem_support_iff.1 hn
      simp [h0]
  rw [htsum]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ‖a n‖ ^ (2 : ℝ) =
    ‖a.mapDomain (Subtype.val : Γ → Fin d → ℤ) n.1‖ ^ (2 : ℝ)
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

/-- Finitely supported sequences form a dense subspace of $\ell^2(\Gamma)$. -/
theorem denseRange_finsuppToLp2 {d : ℕ} (Γ : Set (Fin d → ℤ)) :
    DenseRange (finsuppToLp2 Γ) := by
  intro f
  have hsum : HasSum (fun n : Γ ↦ lp.single 2 n (f n)) f :=
    lp.hasSum_single (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ n ∈ s, Finsupp.single n (f n), ?_⟩
  simp [map_sum]

end FinsuppToLp2

/-! ### Finitely supported trigonometric synthesis in $L^r([0, 1]^d)$ -/

section FinsuppTrigSynthesis

private lemma isProbabilityMeasure_volume_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCube d)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, volume_unitCube]

/-- The trigonometric polynomial on $\mathbb{R}^d$ associated with a finitely supported coefficient
sequence $a \in c_{00}(\Gamma)$. -/
noncomputable def finsuppTrigPoly {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ)
    (t : Fin d → ℝ) : ℂ :=
  trigPoly (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support
    (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)) t

lemma finsuppTrigPoly_def {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) (t : Fin d → ℝ) :
    finsuppTrigPoly a t =
      trigPoly (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support
        (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)) t := by
  rfl

lemma finsuppTrigPoly_eq_sum {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) (t : Fin d → ℝ) :
    finsuppTrigPoly a t = a.sum fun n c ↦ c * expTwoPiI (intRealDot n.1 t) := by
  rw [finsuppTrigPoly_def, trigPoly_def, support_mapDomain_val, Finset.sum_map, Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change a.mapDomain (Subtype.val : Γ → Fin d → ℤ) n.1 * expTwoPiI (intRealDot n.1 t) =
    a n * expTwoPiI (intRealDot n.1 t)
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

@[simp]
lemma finsuppTrigPoly_zero {d : ℕ} {Γ : Set (Fin d → ℤ)} (t : Fin d → ℝ) :
    finsuppTrigPoly (0 : Γ →₀ ℂ) t = 0 := by
  simp [finsuppTrigPoly_eq_sum]

lemma finsuppTrigPoly_add {d : ℕ} {Γ : Set (Fin d → ℤ)} (a b : Γ →₀ ℂ) (t : Fin d → ℝ) :
    finsuppTrigPoly (a + b) t = finsuppTrigPoly a t + finsuppTrigPoly b t := by
  rw [finsuppTrigPoly_eq_sum, finsuppTrigPoly_eq_sum, finsuppTrigPoly_eq_sum]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

lemma finsuppTrigPoly_smul {d : ℕ} {Γ : Set (Fin d → ℤ)} (c : ℂ) (a : Γ →₀ ℂ) (t : Fin d → ℝ) :
    finsuppTrigPoly (c • a) t = c * finsuppTrigPoly a t := by
  rw [finsuppTrigPoly_eq_sum, finsuppTrigPoly_eq_sum, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

@[simp]
lemma finsuppTrigPoly_single {d : ℕ} {Γ : Set (Fin d → ℤ)} (n : Γ) (c : ℂ) (t : Fin d → ℝ) :
    finsuppTrigPoly (Finsupp.single n c) t = c * expTwoPiI (intRealDot n.1 t) := by
  rw [finsuppTrigPoly_eq_sum, Finsupp.sum_single_index (zero_mul _)]

@[fun_prop]
lemma continuous_finsuppTrigPoly {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) :
    Continuous (finsuppTrigPoly a) := by
  exact continuous_trigPoly _ _

/-- Every trigonometric polynomial with finitely supported frequencies belongs to
$L^r([0, 1]^d)$ for every exponent $r \in [0, \infty]$. -/
lemma memLp_finsuppTrigPoly {d : ℕ} {Γ : Set (Fin d → ℤ)} (a : Γ →₀ ℂ) (r : ℝ≥0∞) :
    MemLp (finsuppTrigPoly a) r (volume.restrict (unitCube d)) := by
  have := isProbabilityMeasure_volume_restrict_unitCube d
  obtain ⟨M, hM⟩ :=
    (isCompact_unitCube d).exists_bound_of_continuousOn (continuous_finsuppTrigPoly a).continuousOn
  exact MemLp.of_bound (continuous_finsuppTrigPoly a).aestronglyMeasurable M
    (ae_restrict_of_forall_mem (measurableSet_unitCube d) hM)

/-- The finitely supported Fourier synthesis map sending $a \in c_{00}(\Gamma)$ to the
$L^r([0, 1]^d)$ equivalence class of its trigonometric polynomial. -/
noncomputable def finsuppTrigSynthesis {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    (a : Γ →₀ ℂ) : Lp ℂ r (volume.restrict (unitCube d)) :=
  (memLp_finsuppTrigPoly a r).toLp (finsuppTrigPoly a)

lemma finsuppTrigSynthesis_def {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) (a : Γ →₀ ℂ) :
    finsuppTrigSynthesis Γ r a = (memLp_finsuppTrigPoly a r).toLp (finsuppTrigPoly a) := by
  rfl

lemma finsuppTrigSynthesis_ae_eq {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) (a : Γ →₀ ℂ) :
    (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube d)]
      finsuppTrigPoly a := by
  exact MemLp.coeFn_toLp (memLp_finsuppTrigPoly a r)

@[simp]
lemma finsuppTrigSynthesis_zero {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) :
    finsuppTrigSynthesis Γ r 0 = 0 := by
  rw [finsuppTrigSynthesis_def]
  have h : finsuppTrigPoly (0 : Γ →₀ ℂ) = 0 := funext finsuppTrigPoly_zero
  exact (MemLp.toLp_congr (memLp_finsuppTrigPoly (0 : Γ →₀ ℂ) r) (MemLp.zero)
    (Filter.EventuallyEq.of_eq h)).trans (MemLp.toLp_zero _)

@[simp]
lemma finsuppTrigSynthesis_add {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) (a b : Γ →₀ ℂ) :
    finsuppTrigSynthesis Γ r (a + b) =
      finsuppTrigSynthesis Γ r a + finsuppTrigSynthesis Γ r b := by
  rw [finsuppTrigSynthesis_def, finsuppTrigSynthesis_def, finsuppTrigSynthesis_def,
    ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq ?_)
  ext t
  exact finsuppTrigPoly_add a b t

@[simp]
lemma finsuppTrigSynthesis_smul {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    (c : ℂ) (a : Γ →₀ ℂ) :
    finsuppTrigSynthesis Γ r (c • a) = c • finsuppTrigSynthesis Γ r a := by
  rw [finsuppTrigSynthesis_def, finsuppTrigSynthesis_def, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq ?_)
  ext t
  exact finsuppTrigPoly_smul c a t

/-- The finitely supported Fourier synthesis map bundled as a $\mathbb{C}$-linear map
$(\Gamma \to_0 \mathbb{C}) \to L^r([0, 1]^d)$. -/
noncomputable def finsuppTrigSynthesisLinearMap {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) :
    (Γ →₀ ℂ) →ₗ[ℂ] Lp ℂ r (volume.restrict (unitCube d)) where
  toFun := finsuppTrigSynthesis Γ r
  map_add' := finsuppTrigSynthesis_add Γ r
  map_smul' := finsuppTrigSynthesis_smul Γ r

@[simp]
lemma finsuppTrigSynthesisLinearMap_apply {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞) (a : Γ →₀ ℂ) :
    finsuppTrigSynthesisLinearMap Γ r a = finsuppTrigSynthesis Γ r a := by
  rfl

/-- For $1 \le r < \infty$, the $L^r([0, 1]^d)$ norm of `finsuppTrigSynthesis` agrees with the
torus $L^r$ norm `PaperLib.LambdaSet.torusLpNorm`. -/
theorem norm_finsuppTrigSynthesis_eq_torusLpNorm {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) (a : Γ →₀ ℂ) :
    ‖finsuppTrigSynthesis Γ r a‖ =
      torusLpNorm d r.toReal
        (trigPoly (a.mapDomain (Subtype.val : Γ → Fin d → ℤ)).support
          (a.mapDomain (Subtype.val : Γ → Fin d → ℤ))) := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ r))
  rw [finsuppTrigSynthesis_def, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hr0 hrtop
      (continuous_finsuppTrigPoly a).aestronglyMeasurable,
    torusLpNorm_def, one_div]
  rfl

/-- On a $\Lambda(r)$ set with constant $C$, finitely supported Fourier synthesis satisfies the
uniform $\ell^2 \to L^r$ bound with constant $C$. -/
theorem norm_finsuppTrigSynthesis_le_of_isLambdaSetWithConst {d : ℕ} {Γ : Set (Fin d → ℤ)}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ}
    (hΓ : IsLambdaSetWithConst Γ r.toReal C) (a : Γ →₀ ℂ) :
    ‖finsuppTrigSynthesis Γ r a‖ ≤ C * ‖finsuppToLp2 Γ a‖ := by
  rw [norm_finsuppTrigSynthesis_eq_torusLpNorm Γ r hrtop a,
    norm_finsuppToLp2_eq_l2CoeffNorm Γ a]
  exact hΓ.torusLpNorm_le (support_mapDomain_val_subset a) _

end FinsuppTrigSynthesis

/-! ### Bounded linear extension $\ell^2(\Gamma) \to L^r([0, 1]^d)$ -/

section BoundedExtension

private lemma denseRange_range_finsuppToLp2_subtypeL {d : ℕ} (Γ : Set (Fin d → ℤ)) :
    DenseRange (LinearMap.range (finsuppToLp2 Γ)).subtypeL := by
  have hrange : Set.range (LinearMap.range (finsuppToLp2 Γ)).subtypeL =
      Set.range (finsuppToLp2 Γ) := by
    ext x
    simp
  rw [DenseRange, hrange]
  exact denseRange_finsuppToLp2 Γ

/-- The continuous linear Fourier synthesis map on the dense subspace
`LinearMap.range (finsuppToLp2 Γ)` of $\ell^2(\Gamma)$, constructed via `LinearMap.mkContinuous`
using the $\Lambda(r)$ constant $C$. -/
noncomputable def rangeTrigSynthesisCLM {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C) :
    LinearMap.range (finsuppToLp2 Γ) →L[ℂ] Lp ℂ r (volume.restrict (unitCube d)) :=
  ((finsuppTrigSynthesisLinearMap Γ r).comp
    (LinearEquiv.ofInjective (finsuppToLp2 Γ)
      (finsuppToLp2_injective Γ)).symm.toLinearMap).mkContinuous
    C fun x ↦ by
      rcases x with ⟨_, a, rfl⟩
      have hsymm :
          (LinearEquiv.ofInjective (finsuppToLp2 Γ) (finsuppToLp2_injective Γ)).symm
            ⟨finsuppToLp2 Γ a, ⟨a, rfl⟩⟩ = a :=
        (LinearEquiv.ofInjective (finsuppToLp2 Γ) (finsuppToLp2_injective Γ)).symm_apply_apply a
      change ‖finsuppTrigSynthesis Γ r
          ((LinearEquiv.ofInjective (finsuppToLp2 Γ) (finsuppToLp2_injective Γ)).symm
            ⟨finsuppToLp2 Γ a, ⟨a, rfl⟩⟩)‖ ≤
        C * ‖finsuppToLp2 Γ a‖
      rw [hsymm]
      exact norm_finsuppTrigSynthesis_le_of_isLambdaSetWithConst hrtop hΓ a

@[simp]
lemma rangeTrigSynthesisCLM_apply {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    (a : Γ →₀ ℂ) :
    rangeTrigSynthesisCLM Γ r hrtop hΓ ⟨finsuppToLp2 Γ a, ⟨a, rfl⟩⟩ =
      finsuppTrigSynthesis Γ r a := by
  have hsymm :
      (LinearEquiv.ofInjective (finsuppToLp2 Γ) (finsuppToLp2_injective Γ)).symm
        ⟨finsuppToLp2 Γ a, ⟨a, rfl⟩⟩ = a :=
    (LinearEquiv.ofInjective (finsuppToLp2 Γ) (finsuppToLp2_injective Γ)).symm_apply_apply a
  exact congrArg (finsuppTrigSynthesis Γ r) hsymm

/-- The unique bounded $\mathbb{C}$-linear Fourier synthesis extension operator
$\ell^2(\Gamma) \to L^r([0, 1]^d)$ associated with a $\Lambda(r)$ set
$\Gamma \subseteq \mathbb{Z}^d$ with constant $C$ for $1 \le r < \infty$. -/
noncomputable def lambdaExtensionCLM {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] Lp ℂ r (volume.restrict (unitCube d)) :=
  (rangeTrigSynthesisCLM Γ r hrtop hΓ).extend (LinearMap.range (finsuppToLp2 Γ)).subtypeL

/-- On finitely supported coefficient sequences, `lambdaExtensionCLM` agrees with
`finsuppTrigSynthesis`. -/
@[simp]
theorem lambdaExtensionCLM_apply_finsuppToLp2 {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    (a : Γ →₀ ℂ) :
    lambdaExtensionCLM Γ r hrtop hΓ (finsuppToLp2 Γ a) = finsuppTrigSynthesis Γ r a := by
  have h_eq :=
    (rangeTrigSynthesisCLM Γ r hrtop hΓ).extend_eq
      (e := (LinearMap.range (finsuppToLp2 Γ)).subtypeL)
      (denseRange_range_finsuppToLp2_subtypeL Γ)
      isUniformEmbedding_subtype_val.isUniformInducing
      ⟨finsuppToLp2 Γ a, ⟨a, rfl⟩⟩
  exact h_eq.trans (rangeTrigSynthesisCLM_apply Γ r hrtop hΓ a)

/-- The operator norm of `lambdaExtensionCLM` is bounded above by the $\Lambda(r)$ constant $C$. -/
theorem opNorm_lambdaExtensionCLM_le {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C) :
    ‖lambdaExtensionCLM Γ r hrtop hΓ‖ ≤ C := by
  have hsub : ‖rangeTrigSynthesisCLM Γ r hrtop hΓ‖ ≤ C :=
    LinearMap.mkContinuous_norm_le _ hΓ.nonneg _
  have hext : ‖lambdaExtensionCLM Γ r hrtop hΓ‖ ≤
      (1 : NNReal) * ‖rangeTrigSynthesisCLM Γ r hrtop hΓ‖ :=
    ContinuousLinearMap.opNorm_extend_le (rangeTrigSynthesisCLM Γ r hrtop hΓ)
      (denseRange_range_finsuppToLp2_subtypeL Γ) (fun x ↦ by simp)
  simpa using hext.trans (by simpa using hsub)

/-- Pointwise norm bound $\|(\mathcal{S}_\Gamma x)\|_{L^r([0, 1]^d)} \le C \|x\|_{\ell^2(\Gamma)}$
for every $x \in \ell^2(\Gamma)$. -/
theorem norm_lambdaExtensionCLM_apply_le {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    (x : lp (fun _ : Γ ↦ ℂ) 2) :
    ‖lambdaExtensionCLM Γ r hrtop hΓ x‖ ≤ C * ‖x‖ :=
  ((lambdaExtensionCLM Γ r hrtop hΓ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (opNorm_lambdaExtensionCLM_le Γ r hrtop hΓ) (norm_nonneg x))

/-- Uniqueness of the bounded linear extension on $\ell^2(\Gamma)$: any continuous linear map
agreeing with `finsuppTrigSynthesis` on finitely supported sequences equals `lambdaExtensionCLM`. -/
theorem lambdaExtensionCLM_unique {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    {T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] Lp ℂ r (volume.restrict (unitCube d))}
    (hT : ∀ a : Γ →₀ ℂ, T (finsuppToLp2 Γ a) = finsuppTrigSynthesis Γ r a) :
    T = lambdaExtensionCLM Γ r hrtop hΓ :=
  ContinuousLinearMap.ext fun x ↦
    congrFun
      ((denseRange_finsuppToLp2 Γ).equalizer T.continuous
        (lambdaExtensionCLM Γ r hrtop hΓ).continuous
        (funext fun a ↦ (hT a).trans (lambdaExtensionCLM_apply_finsuppToLp2 Γ r hrtop hΓ a).symm))
      x

/-- Bounded linear extension theorem for $\Lambda(r)$ sets: if $\Gamma \subseteq \mathbb{Z}^d$ is a
$\Lambda(r)$ set with constant $C$ and $1 \le r < \infty$, there exists a unique continuous
$\mathbb{C}$-linear operator $\ell^2(\Gamma) \to L^r([0, 1]^d)$ extending `finsuppTrigSynthesis`
with operator norm at most $C$. -/
theorem exists_continuousLinearMap_of_isLambdaSetWithConst {d : ℕ} (Γ : Set (Fin d → ℤ))
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ}
    (hΓ : IsLambdaSetWithConst Γ r.toReal C) :
    ∃! T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] Lp ℂ r (volume.restrict (unitCube d)),
      (∀ a : Γ →₀ ℂ, T (finsuppToLp2 Γ a) = finsuppTrigSynthesis Γ r a) ∧ ‖T‖ ≤ C :=
  ⟨lambdaExtensionCLM Γ r hrtop hΓ,
    ⟨lambdaExtensionCLM_apply_finsuppToLp2 Γ r hrtop hΓ,
      opNorm_lambdaExtensionCLM_le Γ r hrtop hΓ⟩,
    fun _ hT ↦ lambdaExtensionCLM_unique Γ r hrtop hΓ hT.1⟩

end BoundedExtension

/-! ### Character orthogonality, Fourier identification, and Plancherel isometry -/

section FourierIdentification

private lemma integral_expTwoPiI_int_Icc (k : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, expTwoPiI ((k : ℝ) * x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hkC
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c) (expTwoPiI ((k : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := h1.cexp
      have h3 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
          ((Complex.exp (c * (x : ℂ)) * c) / c) x := h2.div_const c
      have heq : (Complex.exp (c * (x : ℂ)) * c) / c = expTwoPiI ((k : ℝ) * x) := by
        rw [mul_div_cancel_right₀ _ hc, expTwoPiI_def]
        congr 1
        dsimp only [c]
        push_cast
        ring
      rwa [heq] at h3
    have hint : IntervalIntegrable (fun x : ℝ ↦ expTwoPiI ((k : ℝ) * x)) volume 0 1 :=
      (continuous_expTwoPiI.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self]

/-- Character orthogonality on the $d$-dimensional unit cube $[0, 1]^d$:
$\int_{[0, 1]^d} e(\langle m, t \rangle)\,\mathrm{d}t = \mathbf{1}_{m = 0}$. -/
theorem integral_expTwoPiI_intRealDot_unitCube {d : ℕ} (m : Fin d → ℤ) :
    ∫ t in unitCube d, expTwoPiI (intRealDot m t) = if m = 0 then 1 else 0 := by
  have hprod : ∀ t : Fin d → ℝ,
      expTwoPiI (intRealDot m t) = ∏ i : Fin d, expTwoPiI ((m i : ℝ) * t i) := by
    intro t
    rw [intRealDot_def]
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, expTwoPiI_add, ih]
  have hmeas : volume.restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [unitCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  simp_rw [hprod]
  rw [hmeas]
  have hfub :
      ∫ t : Fin d → ℝ, (∏ i : Fin d, expTwoPiI ((m i : ℝ) * t i))
          ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
        ∏ i : Fin d, ∫ x in Set.Icc (0 : ℝ) 1, expTwoPiI ((m i : ℝ) * x) :=
    integral_fintype_prod_eq_prod (f := fun i x ↦ expTwoPiI ((m i : ℝ) * x))
  rw [hfub]
  simp_rw [integral_expTwoPiI_int_Icc]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right hm]
    have hex : ∃ i : Fin d, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma fourierCoeff_finsuppTrigPoly_eq_sum {d : ℕ} {Γ : Set (Fin d → ℤ)}
    (a : Γ →₀ ℂ) (n : Fin d → ℤ) :
    ∫ t in unitCube d, finsuppTrigPoly a t * expTwoPiI (-intRealDot n t) =
      ∑ m ∈ a.support, a m * (if m.1 - n = 0 then (1 : ℂ) else 0) := by
  have hexpand : ∀ t : Fin d → ℝ,
      finsuppTrigPoly a t * expTwoPiI (-intRealDot n t) =
        ∑ m ∈ a.support, a m * expTwoPiI (intRealDot (m.1 - n) t) := by
    intro t
    rw [finsuppTrigPoly_eq_sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← expTwoPiI_add, sub_eq_add_neg, intRealDot_add_left, intRealDot_neg_left]
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_expTwoPiI_intRealDot_unitCube]
  · intro m _
    exact (continuous_const.mul
      (continuous_expTwoPiI.comp (continuous_intRealDot _))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)

/-- Fourier coefficient extraction on $\Gamma$ for finitely supported trigonometric synthesis. -/
theorem fourierCoeff_finsuppTrigSynthesis_of_mem {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    (a : Γ →₀ ℂ) {n : Fin d → ℤ} (hn : n ∈ Γ) :
    ∫ t in unitCube d,
        (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) =
      a ⟨n, hn⟩ := by
  have hae : (fun t ↦ (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) t *
        expTwoPiI (-intRealDot n t)) =ᵐ[volume.restrict (unitCube d)]
      fun t ↦ finsuppTrigPoly a t * expTwoPiI (-intRealDot n t) := by
    filter_upwards [finsuppTrigSynthesis_ae_eq Γ r a] with t ht
    rw [ht]
  rw [integral_congr_ae hae, fourierCoeff_finsuppTrigPoly_eq_sum]
  by_cases hmem : ⟨n, hn⟩ ∈ a.support
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro m _ hne
      have hsub : m.1 - n ≠ 0 := fun h0 ↦ hne (Subtype.ext (sub_eq_zero.1 h0))
      simp [hsub]
    · intro hnot
      exact (hnot hmem).elim
  · have h0 : a ⟨n, hn⟩ = 0 := Finsupp.notMem_support_iff.1 hmem
    rw [h0]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsub : m.1 - n ≠ 0 := by
      intro hsub0
      have hmeq : m = ⟨n, hn⟩ := Subtype.ext (sub_eq_zero.1 hsub0)
      exact hmem (hmeq ▸ hm)
    simp [hsub]

/-- Fourier coefficients outside $\Gamma$ vanish for finitely supported trigonometric synthesis. -/
theorem fourierCoeff_finsuppTrigSynthesis_of_notMem {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    (a : Γ →₀ ℂ) {n : Fin d → ℤ} (hn : n ∉ Γ) :
    ∫ t in unitCube d,
        (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) = 0 := by
  have hae : (fun t ↦ (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) t *
        expTwoPiI (-intRealDot n t)) =ᵐ[volume.restrict (unitCube d)]
      fun t ↦ finsuppTrigPoly a t * expTwoPiI (-intRealDot n t) := by
    filter_upwards [finsuppTrigSynthesis_ae_eq Γ r a] with t ht
    rw [ht]
  rw [integral_congr_ae hae, fourierCoeff_finsuppTrigPoly_eq_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hsub : m.1 - n ≠ 0 := fun h0 ↦ hn ((sub_eq_zero.1 h0) ▸ m.2)
  simp [hsub]

private lemma continuous_fourierCoeff_Lp {d : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (n : Fin d → ℤ) :
    Continuous fun F : Lp ℂ r (volume.restrict (unitCube d)) ↦
      ∫ t in unitCube d, (F : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) := by
  have := isProbabilityMeasure_volume_restrict_unitCube d
  have h1r : (1 : ℝ≥0∞) ≤ r := Fact.out
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun F G ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hint : ∀ H : Lp ℂ r (volume.restrict (unitCube d)),
      Integrable (fun t ↦ (H : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t))
        (volume.restrict (unitCube d)) := by
    intro H
    have hH1 : MemLp (H : (Fin d → ℝ) → ℂ) 1 (volume.restrict (unitCube d)) :=
      (Lp.memLp H).mono_exponent h1r
    have hnorm : Integrable (fun t ↦ ‖(H : (Fin d → ℝ) → ℂ) t‖) (volume.restrict (unitCube d)) :=
      (memLp_one_iff_integrable.1 hH1).norm
    refine hnorm.mono' ?_ (Filter.Eventually.of_forall fun t ↦ by simp)
    exact (Lp.aestronglyMeasurable H).mul
      (continuous_expTwoPiI.comp (continuous_intRealDot n).neg).aestronglyMeasurable
  rw [← integral_sub (hint F) (hint G)]
  have hsub : (fun t ↦ (F : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) -
        (G : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t)) =ᵐ[volume.restrict (unitCube d)]
      fun t ↦ ((F - G : Lp ℂ r (volume.restrict (unitCube d))) : (Fin d → ℝ) → ℂ) t *
        expTwoPiI (-intRealDot n t) := by
    filter_upwards [Lp.coeFn_sub F G] with t ht
    rw [ht, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae hsub]
  calc
    ‖∫ t in unitCube d, ((F - G : Lp ℂ r (volume.restrict (unitCube d))) : (Fin d → ℝ) → ℂ) t *
        expTwoPiI (-intRealDot n t)‖
      ≤ ∫ t in unitCube d,
          ‖((F - G : Lp ℂ r (volume.restrict (unitCube d))) : (Fin d → ℝ) → ℂ) t *
            expTwoPiI (-intRealDot n t)‖ := norm_integral_le_integral_norm _
    _ = ∫ t in unitCube d,
          ‖((F - G : Lp ℂ r (volume.restrict (unitCube d))) : (Fin d → ℝ) → ℂ) t‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp
    _ = (eLpNorm (F - G : Lp ℂ r (volume.restrict (unitCube d))) 1
          (volume.restrict (unitCube d))).toReal := by
        rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable (F - G))]
    _ ≤ (eLpNorm (F - G : Lp ℂ r (volume.restrict (unitCube d))) r
          (volume.restrict (unitCube d))).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top (F - G))
          (eLpNorm_le_eLpNorm_of_exponent_le h1r)
    _ = ‖F - G‖ := (Lp.norm_def (F - G)).symm

/-- For every $x \in \ell^2(\Gamma)$ and $n \in \Gamma$, the $n$-th Fourier coefficient of
`lambdaExtensionCLM Γ r hrtop hΓ x` equals $x_n$. -/
theorem fourierCoeff_lambdaExtensionCLM_of_mem {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    (x : lp (fun _ : Γ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∈ Γ) :
    ∫ t in unitCube d,
        (lambdaExtensionCLM Γ r hrtop hΓ x : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) =
      x ⟨n, hn⟩ :=
  congrFun
    ((denseRange_finsuppToLp2 Γ).equalizer
      ((continuous_fourierCoeff_Lp r n).comp (lambdaExtensionCLM Γ r hrtop hΓ).continuous)
      (lp.evalCLM ℂ (fun _ : Γ ↦ ℂ) 2 ⟨n, hn⟩).continuous
      (funext fun a ↦ by
        change ∫ t in unitCube d,
            (lambdaExtensionCLM Γ r hrtop hΓ (finsuppToLp2 Γ a) : (Fin d → ℝ) → ℂ) t *
              expTwoPiI (-intRealDot n t) =
          finsuppToLp2 Γ a ⟨n, hn⟩
        rw [lambdaExtensionCLM_apply_finsuppToLp2, finsuppToLp2_apply,
          fourierCoeff_finsuppTrigSynthesis_of_mem Γ r a hn]))
    x

/-- For every $x \in \ell^2(\Gamma)$ and $n \notin \Gamma$, the $n$-th Fourier coefficient of
`lambdaExtensionCLM Γ r hrtop hΓ x` vanishes. -/
theorem fourierCoeff_lambdaExtensionCLM_of_notMem {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C)
    (x : lp (fun _ : Γ ↦ ℂ) 2) {n : Fin d → ℤ} (hn : n ∉ Γ) :
    ∫ t in unitCube d,
        (lambdaExtensionCLM Γ r hrtop hΓ x : (Fin d → ℝ) → ℂ) t * expTwoPiI (-intRealDot n t) =
      0 :=
  congrFun
    ((denseRange_finsuppToLp2 Γ).equalizer
      ((continuous_fourierCoeff_Lp r n).comp (lambdaExtensionCLM Γ r hrtop hΓ).continuous)
      continuous_const
      (funext fun a ↦ by
        dsimp only [Function.comp_apply]
        rw [lambdaExtensionCLM_apply_finsuppToLp2,
          fourierCoeff_finsuppTrigSynthesis_of_notMem Γ r a hn]))
    x

/-- The bounded linear extension `lambdaExtensionCLM` is injective on $\ell^2(\Gamma)$ for every
$1 \le r < \infty$. -/
theorem lambdaExtensionCLM_injective {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hrtop : r ≠ ⊤) {C : ℝ} (hΓ : IsLambdaSetWithConst Γ r.toReal C) :
    Function.Injective (lambdaExtensionCLM Γ r hrtop hΓ) := by
  intro x y hxy
  ext ⟨n, hn⟩
  have hx := fourierCoeff_lambdaExtensionCLM_of_mem Γ r hrtop hΓ x hn
  have hy := fourierCoeff_lambdaExtensionCLM_of_mem Γ r hrtop hΓ y hn
  rw [hxy] at hx
  exact hx.symm.trans hy

private lemma eLpNorm_two_finsuppTrigSynthesis {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    (a : Γ →₀ ℂ) :
    (eLpNorm (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) 2
      (volume.restrict (unitCube d))).toReal = ‖finsuppToLp2 Γ a‖ := by
  have h_ae : (eLpNorm (finsuppTrigSynthesis Γ r a : (Fin d → ℝ) → ℂ) 2
        (volume.restrict (unitCube d))) =
      eLpNorm (finsuppTrigPoly a) 2 (volume.restrict (unitCube d)) :=
    eLpNorm_congr_ae (finsuppTrigSynthesis_ae_eq Γ r a)
  rw [h_ae, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (continuous_finsuppTrigPoly a).aestronglyMeasurable,
    norm_finsuppToLp2_eq_l2CoeffNorm Γ a, l2CoeffNorm_def, support_mapDomain_val, Finset.sum_map]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2, ← one_div]
  congr 1
  have hparseval :
      ((∫ t in unitCube d, ‖finsuppTrigPoly a t‖ ^ (2 : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ a.support, ((‖a n‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
    have hpt : ∀ t : Fin d → ℝ,
        ((‖finsuppTrigPoly a t‖ ^ (2 : ℝ) : ℝ) : ℂ) =
          ∑ n ∈ a.support, ∑ m ∈ a.support,
            a n * starRingEnd ℂ (a m) * expTwoPiI (intRealDot (n.1 - m.1) t) := by
      intro t
      rw [Real.rpow_two, Complex.ofReal_pow, ← Complex.mul_conj', finsuppTrigPoly_eq_sum,
        Finsupp.sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hconj : starRingEnd ℂ (expTwoPiI (intRealDot m.1 t)) =
          expTwoPiI (-intRealDot m.1 t) := by
        rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_conj]
        congr 1
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [map_mul, hconj]
      calc
        a n * expTwoPiI (intRealDot n.1 t) *
            (starRingEnd ℂ (a m) * expTwoPiI (-intRealDot m.1 t))
          = a n * starRingEnd ℂ (a m) *
              (expTwoPiI (intRealDot n.1 t) * expTwoPiI (-intRealDot m.1 t)) := by ring
        _ = a n * starRingEnd ℂ (a m) * expTwoPiI (intRealDot (n.1 - m.1) t) := by
            rw [← expTwoPiI_add, sub_eq_add_neg, intRealDot_add_left, intRealDot_neg_left]
    have hint_sq : Integrable (fun t : Fin d → ℝ ↦ ‖finsuppTrigPoly a t‖ ^ (2 : ℝ))
        (volume.restrict (unitCube d)) :=
      ((continuous_finsuppTrigPoly a).norm.rpow_const
        fun _ ↦ Or.inr (by norm_num)).continuousOn.integrableOn_compact (isCompact_unitCube d)
    have hofReal : ((∫ t in unitCube d, ‖finsuppTrigPoly a t‖ ^ (2 : ℝ) : ℝ) : ℂ) =
        ∫ t in unitCube d, ((‖finsuppTrigPoly a t‖ ^ (2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_sq).symm
    rw [hofReal]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_expTwoPiI_intRealDot_unitCube]
        rw [Finset.sum_eq_single n]
        · simp [Complex.mul_conj']
        · intro m _ hne
          have hsub : n.1 - m.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext (sub_eq_zero.1 h0)).symm
          simp [hsub]
        · intro hnot
          exact (hnot hn).elim
      · intro m _
        exact (continuous_const.mul
          (continuous_expTwoPiI.comp (continuous_intRealDot _))).continuousOn.integrableOn_compact
          (isCompact_unitCube d)
    · intro n _
      have hcont : Continuous fun t : Fin d → ℝ ↦
          ∑ m ∈ a.support,
            a n * starRingEnd ℂ (a m) * expTwoPiI (intRealDot (n.1 - m.1) t) := by
        fun_prop
      exact hcont.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hreal : ∫ t in unitCube d, ‖finsuppTrigPoly a t‖ ^ (2 : ℝ) =
      ∑ n ∈ a.support, ‖a n‖ ^ (2 : ℝ) :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hparseval)
  rw [hreal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ‖a n‖ ^ (2 : ℝ) =
    ‖a.mapDomain (Subtype.val : Γ → Fin d → ℤ) n.1‖ ^ (2 : ℝ)
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

private lemma continuous_eLpNorm_two_of_two_le {d : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr2 : (2 : ℝ≥0∞) ≤ r) :
    Continuous fun F : Lp ℂ r (volume.restrict (unitCube d)) ↦
      (eLpNorm (F : (Fin d → ℝ) → ℂ) 2 (volume.restrict (unitCube d))).toReal := by
  have := isProbabilityMeasure_volume_restrict_unitCube d
  let toL2 : Lp ℂ r (volume.restrict (unitCube d)) → Lp ℂ 2 (volume.restrict (unitCube d)) :=
    fun F ↦ ((Lp.memLp F).mono_exponent hr2).toLp F
  have hnorm_eq : ∀ F : Lp ℂ r (volume.restrict (unitCube d)),
      ‖toL2 F‖ = (eLpNorm (F : (Fin d → ℝ) → ℂ) 2 (volume.restrict (unitCube d))).toReal :=
    fun F ↦ Lp.norm_toLp _ ((Lp.memLp F).mono_exponent hr2)
  have hlip : LipschitzWith 1 toL2 := by
    refine LipschitzWith.of_dist_le_mul fun F G ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsub : toL2 F - toL2 G = ((Lp.memLp (F - G)).mono_exponent hr2).toLp (F - G) := by
      rw [← MemLp.toLp_sub]
      exact MemLp.toLp_congr _ _ (Lp.coeFn_sub F G).symm
    rw [hsub, Lp.norm_toLp]
    calc
      (eLpNorm (F - G : Lp ℂ r (volume.restrict (unitCube d))) 2
          (volume.restrict (unitCube d))).toReal
        ≤ (eLpNorm (F - G : Lp ℂ r (volume.restrict (unitCube d))) r
            (volume.restrict (unitCube d))).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top (F - G))
            (eLpNorm_le_eLpNorm_of_exponent_le hr2)
      _ = ‖F - G‖ := (Lp.norm_def (F - G)).symm
  simpa only [Function.comp_def, hnorm_eq] using continuous_norm.comp hlip.continuous

/-- Plancherel $L^2$ isometry for the $\Lambda(r)$ extension when $2 \le r < \infty$:
$\|\mathcal{S}_\Gamma(x)\|_{L^2([0, 1]^d)} = \|x\|_{\ell^2(\Gamma)}$ for every
$x \in \ell^2(\Gamma)$. -/
theorem eLpNorm_two_lambdaExtensionCLM {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hr2 : (2 : ℝ≥0∞) ≤ r) (hrtop : r ≠ ⊤) {C : ℝ}
    (hΓ : IsLambdaSetWithConst Γ r.toReal C) (x : lp (fun _ : Γ ↦ ℂ) 2) :
    (eLpNorm (lambdaExtensionCLM Γ r hrtop hΓ x : (Fin d → ℝ) → ℂ) 2
      (volume.restrict (unitCube d))).toReal = ‖x‖ :=
  congrFun
    ((denseRange_finsuppToLp2 Γ).equalizer
      ((continuous_eLpNorm_two_of_two_le hr2).comp (lambdaExtensionCLM Γ r hrtop hΓ).continuous)
      continuous_norm
      (funext fun a ↦ by
        dsimp only [Function.comp_apply]
        rw [lambdaExtensionCLM_apply_finsuppToLp2, eLpNorm_two_finsuppTrigSynthesis]))
    x

/-- For $2 \le r < \infty$, the extended synthesis operator satisfies the $L^r$--$L^2$ comparison
$\|\mathcal{S}_\Gamma(x)\|_{L^r([0, 1]^d)} \le C \|\mathcal{S}_\Gamma(x)\|_{L^2([0, 1]^d)}$
for every $x \in \ell^2(\Gamma)$. -/
theorem norm_lambdaExtensionCLM_le_const_mul_l2 {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (hr2 : (2 : ℝ≥0∞) ≤ r) (hrtop : r ≠ ⊤) {C : ℝ}
    (hΓ : IsLambdaSetWithConst Γ r.toReal C) (x : lp (fun _ : Γ ↦ ℂ) 2) :
    ‖lambdaExtensionCLM Γ r hrtop hΓ x‖ ≤
      C * (eLpNorm (lambdaExtensionCLM Γ r hrtop hΓ x : (Fin d → ℝ) → ℂ) 2
        (volume.restrict (unitCube d))).toReal := by
  rw [eLpNorm_two_lambdaExtensionCLM Γ r hr2 hrtop hΓ x]
  exact norm_lambdaExtensionCLM_apply_le Γ r hrtop hΓ x

end FourierIdentification

/-! ### Concrete witness at $r = 3$ on $\Gamma = \{0\} \subseteq \mathbb{Z}^3$ -/

section ConcreteWitness

/-- Active non-vacuity witness at the critical three-dimensional exponent $r = 3$ on
$\Gamma = \{0\} \subseteq \mathbb{Z}^3$: the bounded linear extension operator
$\ell^2(\{0\}) \to L^3([0, 1]^3)$ exists, extends `finsuppTrigSynthesis`, is an exact isometry,
and has operator norm equal to $1$. -/
theorem exists_lambdaExtensionCLM_singleton_zero_three :
    have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ T : lp (fun _ : ({(0 : Fin 3 → ℤ)} : Set (Fin 3 → ℤ)) ↦ ℂ) 2 →L[ℂ]
        Lp ℂ 3 (volume.restrict (unitCube 3)),
      (∀ a, T (finsuppToLp2 _ a) = finsuppTrigSynthesis _ 3 a) ∧
      (∀ x, ‖T x‖ = ‖x‖) ∧ ‖T‖ = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let Γ : Set (Fin 3 → ℤ) := {(0 : Fin 3 → ℤ)}
  have hrtop : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hrpos : 0 < (3 : ℝ≥0∞).toReal := by norm_num
  have hΓ : IsLambdaSetWithConst Γ (3 : ℝ≥0∞).toReal 1 :=
    isLambdaSetWithConst_singleton_zero hrpos le_rfl
  let T := lambdaExtensionCLM Γ 3 hrtop hΓ
  have hT_iso : ∀ x : lp (fun _ : Γ ↦ ℂ) 2, ‖T x‖ = ‖x‖ := by
    intro x
    let z : Γ := ⟨0, rfl⟩
    let c : ℂ := x z
    have hx : x = finsuppToLp2 Γ (Finsupp.single z c) := by
      ext ⟨n, hn⟩
      have hn0 : n = 0 := Set.mem_singleton_iff.1 hn
      subst hn0
      simp [z, c]
    have hnormx : ‖x‖ = ‖c‖ := by
      conv_lhs => rw [hx]
      rw [finsuppToLp2_single, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have hnormTx : ‖T x‖ = ‖c‖ := by
      conv_lhs => rw [hx]
      rw [lambdaExtensionCLM_apply_finsuppToLp2,
        norm_finsuppTrigSynthesis_eq_torusLpNorm Γ 3 hrtop]
      have hsupp : ((Finsupp.single z c).mapDomain (Subtype.val : Γ → Fin 3 → ℤ)).support ⊆
          {(0 : Fin 3 → ℤ)} := by
        intro n hn
        rw [support_mapDomain_val, Finset.mem_map] at hn
        rcases hn with ⟨m, _, rfl⟩
        simpa [Finset.mem_singleton] using Set.mem_singleton_iff.1 m.2
      rcases Finset.subset_singleton_iff.1 hsupp with hempty | hsing
      · have hc0 : c = 0 := by
          by_contra hne
          have hmem : z ∈ (Finsupp.single z c).support := by simp [hne]
          have h0 : (0 : Fin 3 → ℤ) ∈
              ((Finsupp.single z c).mapDomain (Subtype.val : Γ → Fin 3 → ℤ)).support := by
            rw [support_mapDomain_val, Finset.mem_map]
            exact ⟨z, hmem, rfl⟩
          rw [hempty] at h0
          exact Finset.notMem_empty _ h0
        have htrig : trigPoly ∅ ((Finsupp.single z c).mapDomain Subtype.val) = 0 := by
          ext t
          simp
        rw [hempty, htrig, torusLpNorm_zero hrpos, hc0, norm_zero]
      · rw [hsing, torusLpNorm_trigPoly_singleton hrpos]
        change ‖(Finsupp.single z c).mapDomain (Subtype.val : Γ → Fin 3 → ℤ) z.1‖ = ‖c‖
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.single_eq_same]
    exact hnormTx.trans hnormx.symm
  refine ⟨T, lambdaExtensionCLM_apply_finsuppToLp2 Γ 3 hrtop hΓ, hT_iso, ?_⟩
  apply le_antisymm (opNorm_lambdaExtensionCLM_le Γ 3 hrtop hΓ)
  let e₀ : lp (fun _ : Γ ↦ ℂ) 2 := lp.single 2 ⟨0, rfl⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hle : ‖T e₀‖ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
  rw [hT_iso e₀, he₀, mul_one] at hle
  exact hle

end ConcreteWitness

end PaperLib.LambdaSet
