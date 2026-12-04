module

public import PaperLib.Probability.BrownianMotion.BesselProcess

import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.Probability.Independence.Sup

/-!
# Explicit Euler–Maruyama Contraction for Stationary Additive-Noise Diffusions

Strongly monotone Lipschitz drift operators, stationary multidimensional additive-noise diffusions
on $\ell^2(\iota)$, shifted Gaussian grid increment laws, and explicit Euler–Maruyama synchronous
contraction and Gaussian product concentration bounds. For an $M$-strongly monotone ($M > 0$) and
$L$-Lipschitz drift $b \colon \ell^2(\iota) \to \ell^2(\iota)$ and step size $h > 0$ satisfying
$2 M h - L^2 h^2 > 0$, the explicit Euler step $\Phi_h(y, g) = y - h b(y) + \sqrt{h}\,g$ contracts
initial states with factor $\rho_h = \sqrt{1 - 2 M h + L^2 h^2} < 1$, and late-window averages of
$K_f$-Lipschitz observables along zero-initialized Euler trajectories are Lipschitz on standard
Gaussian product space with constant $K_f h / (\sqrt{T}\,(1 - \rho_h))$.

## Main declarations

* `ProbabilityTheory.IsStrongMonotoneDrift`, `ProbabilityTheory.IsStrongMonotoneDrift.le_lipschitz`,
  `ProbabilityTheory.isStrongMonotoneDrift_smul_id`, `ProbabilityTheory.isStrongMonotoneDrift_id`,
  `ProbabilityTheory.IsStrongMonotoneDrift.of_smul_id_add`,
  `ProbabilityTheory.not_isStrongMonotoneDrift_zero`: strongly monotone Lipschitz drift predicate,
  parameter comparison $M \le L$, linear/perturbed constructors, and zero-drift sharpness witness.
* `ProbabilityTheory.IsStationaryAdditiveDiffusion`,
  `ProbabilityTheory.IsStationaryAdditiveDiffusion.integrable_lipschitz_eval_zero`: stationary
  multidimensional additive-noise diffusion predicate and $L^1$ integrability of Lipschitz
  observables.
* `ProbabilityTheory.additiveEulerStep`, `ProbabilityTheory.eulerTraj`,
  `ProbabilityTheory.shiftedGridInc`, `ProbabilityTheory.shiftedGridInc_indep_and_law`,
  `ProbabilityTheory.map_eval_prod_shiftedGridInc`, `ProbabilityTheory.eulerRho`,
  `ProbabilityTheory.eulerRho_props`, `ProbabilityTheory.norm_eulerTraj_sub_init_le`,
  `ProbabilityTheory.eulerWindowAvg`, `ProbabilityTheory.lipschitzWith_eulerWindowAvg_zero`,
  `ProbabilityTheory.mgf_eulerWindowAvg_zero_le`: shifted Brownian grid increment independence,
  synchronous Euler contraction, late-window Lipschitz constant, and sub-Gaussian MGF bound.

## References

* H. Djellout, A. Guillin, and L. Wu, *Transportation cost-information inequalities and
  applications to random dynamical systems and diffusions*, Ann. Probab. 32(3B) (2004), 2702–2732,
  Corollary 2.6.
* B. Saussereau, *Transportation inequalities for stochastic differential equations driven by a
  fractional Brownian motion*, Bernoulli 18(1) (2012), 1–23, Section 3 and Theorem 3.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability TopologicalSpace WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Strongly Monotone Lipschitz Drift Operators -/

section StrongMonotoneDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `IsStrongMonotoneDrift M L b` states that $b \colon E \to E$ is $L$-Lipschitz and $M$-strongly
monotone ($M > 0$), meaning $\langle b(x) - b(y), x - y \rangle \ge M \|x - y\|^2$ for all
$x, y \in E$. -/
def IsStrongMonotoneDrift (M : ℝ) (L : ℝ≥0) (b : E → E) : Prop :=
  0 < M ∧ LipschitzWith L b ∧ ∀ x y : E, M * ‖x - y‖ ^ 2 ≤ ⟪b x - b y, x - y⟫_ℝ

/-- Definitional unfolding of `IsStrongMonotoneDrift`. -/
theorem isStrongMonotoneDrift_def (M : ℝ) (L : ℝ≥0) (b : E → E) :
    IsStrongMonotoneDrift M L b =
      (0 < M ∧ LipschitzWith L b ∧ ∀ x y : E, M * ‖x - y‖ ^ 2 ≤ ⟪b x - b y, x - y⟫_ℝ) := rfl

/-- Equivalence characterization of `IsStrongMonotoneDrift`. -/
@[simp, grind =]
theorem isStrongMonotoneDrift_iff {M : ℝ} {L : ℝ≥0} {b : E → E} :
    IsStrongMonotoneDrift M L b ↔
      0 < M ∧ LipschitzWith L b ∧ ∀ x y : E, M * ‖x - y‖ ^ 2 ≤ ⟪b x - b y, x - y⟫_ℝ := Iff.rfl

/-- Strict positivity of the strong monotonicity modulus $M > 0$. -/
theorem IsStrongMonotoneDrift.pos {M : ℝ} {L : ℝ≥0} {b : E → E}
    (hb : IsStrongMonotoneDrift M L b) : 0 < M := hb.1

/-- Global $L$-Lipschitz continuity of a strongly monotone drift. -/
theorem IsStrongMonotoneDrift.lipschitzWith {M : ℝ} {L : ℝ≥0} {b : E → E}
    (hb : IsStrongMonotoneDrift M L b) : LipschitzWith L b := hb.2.1

/-- Pointwise strong monotonicity lower bound
$\langle b(x) - b(y), x - y \rangle \ge M \|x - y\|^2$. -/
theorem IsStrongMonotoneDrift.inner_ge {M : ℝ} {L : ℝ≥0} {b : E → E}
    (hb : IsStrongMonotoneDrift M L b) (x y : E) :
    M * ‖x - y‖ ^ 2 ≤ ⟪b x - b y, x - y⟫_ℝ := hb.2.2 x y

/-- On any nontrivial real inner product space, the strong monotonicity modulus of $b$ never
exceeds its Lipschitz constant ($M \le L$). -/
theorem IsStrongMonotoneDrift.le_lipschitz [Nontrivial E] {M : ℝ} {L : ℝ≥0} {b : E → E}
    (hb : IsStrongMonotoneDrift M L b) : M ≤ (L : ℝ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 := hb.inner_ge x 0
  have h3 : ‖b x - b 0‖ ≤ (L : ℝ) * ‖x - 0‖ := by
    simpa [dist_eq_norm] using hb.lipschitzWith.dist_le_mul x 0
  have h4 : M * ‖x‖ ^ 2 ≤ (L : ℝ) * ‖x‖ ^ 2 := by
    simpa [sub_zero, sq, mul_assoc] using
      h1.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  exact le_of_mul_le_mul_right h4 (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Linear restoring drift $x \mapsto c \cdot x$ ($c > 0$) is $c$-strongly monotone. -/
theorem isStrongMonotoneDrift_smul_id {c : ℝ} (hc : 0 < c) :
    IsStrongMonotoneDrift c (NNReal.mk c hc.le) (fun x : E ↦ c • x) :=
  ⟨hc, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]; rfl,
    fun x y ↦ by rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]⟩

/-- Identity drift $x \mapsto x$ is $1$-strongly monotone and $1$-Lipschitz. -/
theorem isStrongMonotoneDrift_id : IsStrongMonotoneDrift 1 1 (id : E → E) :=
  ⟨zero_lt_one, LipschitzWith.id, fun x y ↦ by simp⟩

/-- Perturbing $x \mapsto c \cdot x$ by an $L_g$-Lipschitz map $g$ with $L_g < c$ yields a
$(c - L_g)$-strongly monotone and $(c + L_g)$-Lipschitz drift. -/
theorem IsStrongMonotoneDrift.of_smul_id_add {c : ℝ} {Lg : ℝ≥0} {g : E → E}
    (hg : LipschitzWith Lg g) (hLg : (Lg : ℝ) < c) :
    IsStrongMonotoneDrift (c - Lg) (NNReal.mk c ((NNReal.coe_nonneg Lg).trans_lt hLg).le + Lg)
      (fun x : E ↦ c • x + g x) := by
  have hc : 0 < c := (NNReal.coe_nonneg Lg).trans_lt hLg
  refine ⟨sub_pos.mpr hLg, (isStrongMonotoneDrift_smul_id (E := E) hc).lipschitzWith.add hg,
    fun x y ↦ ?_⟩
  rw [show (c • x + g x) - (c • y + g y) = c • (x - y) - (g y - g x) by rw [smul_sub]; abel,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hlip : ‖g y - g x‖ ≤ (Lg : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using hg.dist_le_mul y x
  have := mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - y))
  nlinarith [real_inner_le_norm (g y - g x) (x - y), sq_nonneg ‖x - y‖]

/-- Sharpness witness: the zero drift fails `IsStrongMonotoneDrift M L 0` for every $M$ and $L$ on
any nontrivial space. -/
theorem not_isStrongMonotoneDrift_zero [Nontrivial E] (M : ℝ) (L : ℝ≥0) :
    ¬ IsStrongMonotoneDrift M L (0 : E → E) := by
  intro h; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hle := h.inner_ge x 0
  simp only [Pi.zero_apply, sub_self, inner_zero_left] at hle
  exact (mul_pos h.pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))).not_ge hle

end StrongMonotoneDrift

/-! ### 2. Stationary Multidimensional Additive-Noise Diffusions -/

section StationaryAdditiveDiffusion

/-- `IsStationaryAdditiveDiffusion ℱ P b W X` states that on a filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$, $W$ is an $\mathcal{F}$-filtered independent
pre-Brownian motion with almost surely continuous paths started at $0$, and $X$ is an
$\mathcal{F}$-adapted process in $\ell^2(\iota)$ with almost surely continuous paths solving
$X_t = X_0 - \int_0^t b(X_s)\,\mathrm{d}s + W_t$, stationary one-time marginals
$P \circ X_t^{-1} = P \circ X_0^{-1}$, and integrable initial norm $\mathbb{E}[\|X_0\|] < \infty$.
-/
def IsStationaryAdditiveDiffusion {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsFilteredIndepPreBrownian ℱ W P ∧
    (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0) ∧
    Adapted ℱ X ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, X t ω = X 0 ω - (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal ω)) +
        WithLp.toLp 2 (fun i ↦ W i t ω)) ∧
    (∀ t : ℝ≥0, P.map (X t) = P.map (X 0)) ∧
    Integrable (fun ω ↦ ‖X 0 ω‖) P

/-- Definitional unfolding of `IsStationaryAdditiveDiffusion`. -/
theorem isStationaryAdditiveDiffusion_def {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    IsStationaryAdditiveDiffusion ℱ P b W X =
      (IsFilteredIndepPreBrownian ℱ W P ∧
        (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0) ∧
        Adapted ℱ X ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
          ∀ t : ℝ≥0, X t ω = X 0 ω - (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal ω)) +
            WithLp.toLp 2 (fun i ↦ W i t ω)) ∧
        (∀ t : ℝ≥0, P.map (X t) = P.map (X 0)) ∧
        Integrable (fun ω ↦ ‖X 0 ω‖) P) := rfl

/-- Equivalence characterization of `IsStationaryAdditiveDiffusion`. -/
@[simp, grind =]
theorem isStationaryAdditiveDiffusion_iff {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsStationaryAdditiveDiffusion ℱ P b W X ↔
      IsFilteredIndepPreBrownian ℱ W P ∧
        (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0) ∧
        Adapted ℱ X ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
          ∀ t : ℝ≥0, X t ω = X 0 ω - (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal ω)) +
            WithLp.toLp 2 (fun i ↦ W i t ω)) ∧
        (∀ t : ℝ≥0, P.map (X t) = P.map (X 0)) ∧
        Integrable (fun ω ↦ ‖X 0 ω‖) P := Iff.rfl

namespace IsStationaryAdditiveDiffusion

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Filtered independent Brownian driving noise of `IsStationaryAdditiveDiffusion`. -/
theorem filteredBrownian (h : IsStationaryAdditiveDiffusion ℱ P b W X) :
    IsFilteredIndepPreBrownian ℱ W P := h.1

/-- Underlying probability-measure instance from `IsStationaryAdditiveDiffusion`. -/
protected theorem isProbabilityMeasure (h : IsStationaryAdditiveDiffusion ℱ P b W X) :
    IsProbabilityMeasure P := h.1.isProbabilityMeasure

/-- Almost-sure path continuity and zero initial value of each driving Brownian coordinate. -/
theorem ae_brownian_path (h : IsStationaryAdditiveDiffusion ℱ P b W X) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω) ∧ W i 0 ω = 0 := h.2.1 i

/-- Filtration adaptedness of $X$. -/
theorem adapted (h : IsStationaryAdditiveDiffusion ℱ P b W X) : Adapted ℱ X := h.2.2.1

/-- Ambient Borel measurability of $X_t$ at every time $t \ge 0$. -/
theorem measurable_eval (h : IsStationaryAdditiveDiffusion ℱ P b W X) (t : ℝ≥0) :
    Measurable (X t) := (h.adapted t).mono (ℱ.le t) le_rfl

/-- Almost-sure path continuity and integral SDE satisfied by $X$. -/
theorem ae_sde (h : IsStationaryAdditiveDiffusion ℱ P b W X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, X t ω = X 0 ω - (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal ω)) +
        WithLp.toLp 2 (fun i ↦ W i t ω) := h.2.2.2.1

/-- Stationarity of the one-time marginals $P \circ X_t^{-1} = P \circ X_0^{-1}$. -/
theorem map_eval_eq (h : IsStationaryAdditiveDiffusion ℱ P b W X) (t : ℝ≥0) :
    P.map (X t) = P.map (X 0) := h.2.2.2.2.1 t

/-- Integrability of $\|X_0\|$ under $P$. -/
theorem integrable_norm_zero (h : IsStationaryAdditiveDiffusion ℱ P b W X) :
    Integrable (fun ω ↦ ‖X 0 ω‖) P := h.2.2.2.2.2

/-- Every globally Lipschitz observable $f \colon \ell^2(\iota) \to \mathbb{R}$ is integrable at
time $0$ under a stationary additive diffusion. -/
theorem integrable_lipschitz_eval_zero (h : IsStationaryAdditiveDiffusion ℱ P b W X)
    {Kf : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith Kf f) :
    Integrable (fun ω ↦ f (X 0 ω)) P := by
  have := h.isProbabilityMeasure
  refine ((integrable_const |f 0|).add (h.integrable_norm_zero.const_mul Kf)).mono'
    (hf.continuous.comp_aestronglyMeasurable (h.measurable_eval 0).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  have hsub : |f (X 0 ω) - f 0| ≤ (Kf : ℝ) * ‖X 0 ω‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (X 0 ω) 0
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f (X 0 ω)) (f 0)]

end IsStationaryAdditiveDiffusion

end StationaryAdditiveDiffusion

/-! ### 3. Shifted Brownian Grid Law and Explicit Euler–Maruyama Contraction -/

section EulerAndGrid

/-- Explicit additive-noise Euler–Maruyama step $\Phi_h(b, y, g) = y - h b(y) + \sqrt{h}\,g$ on a
normed space. -/
noncomputable def additiveEulerStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → E) (h : ℝ) (y g : E) : E :=
  y - h • b y + Real.sqrt h • g

/-- Definitional unfolding of `additiveEulerStep`. -/
theorem additiveEulerStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → E) (h : ℝ) :
    additiveEulerStep b h = fun y g ↦ y - h • b y + Real.sqrt h • g := rfl

/-- Pointwise evaluation of `additiveEulerStep`. -/
@[simp, grind =]
theorem additiveEulerStep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → E) (h : ℝ) (y g : E) :
    additiveEulerStep b h y g = y - h • b y + Real.sqrt h • g := rfl

/-- $N$-step explicit Euler–Maruyama trajectory $(Y_k)_{k \in \mathrm{Fin}(N + 1)}$ started at $y_0$
with Gaussian input rows $k \mapsto (\xi(k, i))_{i \in \iota} \in \ell^2(\iota)$. -/
noncomputable def eulerTraj {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) {N : ℕ}
    (y₀ : EuclideanSpace ℝ ι) (ξ : Fin N × ι → ℝ) : Fin (N + 1) → EuclideanSpace ℝ ι :=
  Fin.induction y₀ fun k yk ↦ additiveEulerStep b h yk (WithLp.toLp 2 fun i ↦ ξ (k, i))

/-- Definitional unfolding of `eulerTraj`. -/
theorem eulerTraj_def {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) {N : ℕ}
    (y₀ : EuclideanSpace ℝ ι) (ξ : Fin N × ι → ℝ) :
    eulerTraj b h y₀ ξ =
      Fin.induction y₀ fun k yk ↦ additiveEulerStep b h yk (WithLp.toLp 2 fun i ↦ ξ (k, i)) := rfl

/-- Initial value of `eulerTraj`. -/
@[simp, grind =]
theorem eulerTraj_zero {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) {N : ℕ}
    (y₀ : EuclideanSpace ℝ ι) (ξ : Fin N × ι → ℝ) :
    eulerTraj b h y₀ ξ 0 = y₀ := Fin.induction_zero _ _

/-- One-step recursion for `eulerTraj`. -/
@[simp, grind =]
theorem eulerTraj_castSucc_succ {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) {N : ℕ}
    (y₀ : EuclideanSpace ℝ ι) (ξ : Fin N × ι → ℝ) (k : Fin N) :
    eulerTraj b h y₀ ξ k.succ =
      additiveEulerStep b h (eulerTraj b h y₀ ξ k.castSucc) (WithLp.toLp 2 fun i ↦ ξ (k, i)) :=
  Fin.induction_succ _ _ k

/-- Normalized Brownian increment array
$(k, i) \mapsto (W_i(S + (k + 1) h) - W_i(S + k h)) / \sqrt{h}$ over $N$ grid steps of size $h$
starting at base time $S$. -/
noncomputable def shiftedGridInc {ι Ω : Type*}
    (W : ι → ℝ≥0 → Ω → ℝ) (S : ℝ≥0) (h : ℝ≥0) (N : ℕ) (ω : Ω) (p : Fin N × ι) : ℝ :=
  (W p.2 (S + (p.1.val + 1 : ℕ) * h) ω - W p.2 (S + (p.1.val : ℕ) * h) ω) / Real.sqrt (h : ℝ)

/-- Definitional unfolding of `shiftedGridInc`. -/
theorem shiftedGridInc_def {ι Ω : Type*}
    (W : ι → ℝ≥0 → Ω → ℝ) (S : ℝ≥0) (h : ℝ≥0) (N : ℕ) :
    shiftedGridInc W S h N = fun ω p ↦
      (W p.2 (S + (p.1.val + 1 : ℕ) * h) ω - W p.2 (S + (p.1.val : ℕ) * h) ω) /
        Real.sqrt (h : ℝ) := rfl

/-- Pointwise evaluation of `shiftedGridInc`. -/
@[simp, grind =]
theorem shiftedGridInc_apply {ι Ω : Type*}
    (W : ι → ℝ≥0 → Ω → ℝ) (S : ℝ≥0) (h : ℝ≥0) (N : ℕ) (ω : Ω) (p : Fin N × ι) :
    shiftedGridInc W S h N ω p =
      (W p.2 (S + (p.1.val + 1 : ℕ) * h) ω - W p.2 (S + (p.1.val : ℕ) * h) ω) /
        Real.sqrt (h : ℝ) := rfl

private lemma measurable_shiftedGridInc {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, Adapted ℱ (W i))
    (S h : ℝ≥0) (N : ℕ) :
    Measurable[ℱ (S + (N : ℝ≥0) * h)] (shiftedGridInc W S h N) := by
  let _ : MeasurableSpace Ω := ℱ (S + (N : ℝ≥0) * h)
  refine Measurable.of_eval fun p ↦ ?_
  have hle1 : S + (p.1.val + 1 : ℕ) * h ≤ S + (N : ℝ≥0) * h := by
    gcongr; exact_mod_cast Nat.succ_le_of_lt p.1.isLt
  have hle0 : S + (p.1.val : ℕ) * h ≤ S + (N : ℝ≥0) * h := by gcongr; exact_mod_cast p.1.isLt.le
  exact (((hW p.2).measurable_le hle1).sub ((hW p.2).measurable_le hle0)).div_const _

private lemma singleStepInc_indep_and_law {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    let η : Ω → (ι → ℝ) := fun ω i ↦ (W i (t + h) ω - W i t ω) / Real.sqrt (h : ℝ)
    Measurable η ∧ Indep (MeasurableSpace.comap η inferInstance) (ℱ t) P ∧
      P.map η = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
  have := hW.isProbabilityMeasure; intro η; have hle : t ≤ t + h := le_self_add
  have hm : Measurable η := Measurable.of_eval fun i ↦
    (((hW.2.2.1 i).measurable (i := t + h)).sub ((hW.2.2.1 i).measurable (i := t))).div_const _
  have hscale : Measurable (fun v : ι → ℝ ↦ fun i ↦ v i / Real.sqrt (h : ℝ)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).div_const _
  have hind : Indep (MeasurableSpace.comap η inferInstance) (ℱ t) P := by
    refine indep_of_indep_of_le_left (hW.2.2.2 hle).2 ?_
    change MeasurableSpace.comap ((fun v : ι → ℝ ↦ fun i ↦ v i / Real.sqrt (h : ℝ)) ∘
      (fun ω i ↦ W i (t + h) ω - W i t ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hscale.comap_le
  have hlaw_coord : ∀ i : ι, P.map (fun ω ↦ η ω i) = gaussianReal 0 1 := fun i ↦ by
    have hlaw_sub : HasLaw (W i (t + h) - W i t) (gaussianReal 0 h) P := by
      simpa [add_tsub_cancel_left] using (hW.2.1 i).hasLaw_sub_of_le hle
    have hdiv := gaussianReal_div_const hlaw_sub (Real.sqrt (h : ℝ))
    have hvar : h / NNReal.mk (Real.sqrt (h : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      ext; simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
      rw [Real.sq_sqrt (NNReal.coe_nonneg h), div_self (by exact_mod_cast hh.ne')]
    rw [zero_div, hvar] at hdiv; exact hdiv.map_eq
  refine ⟨hm, hind, ?_⟩
  have h1 := ((hW.2.2.2 hle).1.comp (fun _ x ↦ x / Real.sqrt (h : ℝ))
    (fun _ ↦ measurable_id.div_const _)).map_fun_eq_pi_map fun i ↦
    ((measurable_pi_apply i).comp hm).aemeasurable
  change P.map η = Measure.pi (fun i ↦ P.map (fun ω ↦ η ω i)) at h1
  simpa only [hlaw_coord] using h1

/-- Shifted normalized Brownian increments `shiftedGridInc W S h N` over $N$ steps of size $h > 0$
are measurable, independent of $\mathcal{F}_S$, and distributed according to the standard Gaussian
product measure on $\mathrm{Fin}\,N \times \iota$. -/
theorem shiftedGridInc_indep_and_law {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (S : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (N : ℕ) :
    Measurable (shiftedGridInc W S h N) ∧
      Indep (MeasurableSpace.comap (shiftedGridInc W S h N) inferInstance) (ℱ S) P ∧
      P.map (shiftedGridInc W S h N) = Measure.pi (fun _ : Fin N × ι ↦ gaussianReal 0 1) := by
  have := hW.isProbabilityMeasure
  induction N with
  | zero =>
    have hm := (measurable_shiftedGridInc hW.2.2.1 S h 0).mono (ℱ.le _) le_rfl
    refine ⟨hm, Indep_iff _ _ _ |>.mpr fun s t ⟨A, _, hs⟩ _ ↦ ?_,
      (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    · rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
      · simp [← hs]
      · have hA : A = Set.univ := Subsingleton.eq_univ_of_nonempty ⟨x, hx⟩
        subst hA; simp [← hs]
    · rw [Measure.map_apply hm (.univ_pi hs), show shiftedGridInc W S h 0 ⁻¹' Set.univ.pi s =
        Set.univ from Set.eq_univ_of_forall fun _ ↦ by simp]; simp
  | succ N ih =>
    rcases ih with ⟨hmN, hindN, hmapN⟩
    have hm_succ := (measurable_shiftedGridInc hW.2.2.1 S h (N + 1)).mono (ℱ.le _) le_rfl
    let tN : ℝ≥0 := S + (N : ℝ≥0) * h
    obtain ⟨hmη, hindη, hmapη⟩ := singleStepInc_indep_and_law hW tN hh
    let η : Ω → (ι → ℝ) := fun ω i ↦ (W i (tN + h) ω - W i tN ω) / Real.sqrt (h : ℝ)
    let e : ((Fin N × ι → ℝ) × (ι → ℝ)) ≃ᵐ (Fin (N + 1) × ι → ℝ) :=
      { toFun := fun q p ↦ Fin.lastCases (q.2 p.2) (fun k ↦ q.1 (k, p.2)) p.1
        invFun := fun f ↦ (fun p ↦ f (p.1.castSucc, p.2), fun i ↦ f (Fin.last N, i))
        left_inv := fun _ ↦ by ext p <;> simp
        right_inv := fun _ ↦ by ext ⟨k, i⟩; refine Fin.lastCases (by simp) (fun _ ↦ by simp) k
        measurable_toFun := Measurable.of_eval fun ⟨k, i⟩ ↦ Fin.lastCases
          (by simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_snd)
          (fun j ↦ by
            simpa [Function.comp_def] using (measurable_pi_apply (j, i)).comp measurable_fst) k
        measurable_invFun :=
          (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.castSucc, p.2)).prodMk
            (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.last N, i)) }
    have h_eq : shiftedGridInc W S h (N + 1) = fun ω ↦ e (shiftedGridInc W S h N ω, η ω) := by
      ext ω ⟨k, i⟩; refine Fin.lastCases ?_ (fun _ ↦ by simp [e, shiftedGridInc]) k
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.lastCases_last,
        shiftedGridInc, Fin.val_last, η, tN]
      rw [show S + ((N + 1 : ℕ) : ℝ≥0) * h = S + (N : ℝ≥0) * h + h by push_cast; ring]
    have hmN_F := measurable_shiftedGridInc hW.2.2.1 S h N
    have hind_pair : Indep
        (MeasurableSpace.comap (fun ω ↦ (shiftedGridInc W S h N ω, η ω)) inferInstance) (ℱ S) P :=
      indep_of_indep_of_le_left (hindN.sup_left
        (indep_of_indep_of_le_right hindη (sup_le hmN_F.comap_le (ℱ.mono le_self_add)))
        hmN.comap_le hmη.comap_le (ℱ.le S)) (Measurable.comap_le
        (((comap_measurable _).mono le_sup_left le_rfl).prodMk
          ((comap_measurable _).mono le_sup_right le_rfl)))
    have hind_succ : Indep
        (MeasurableSpace.comap (shiftedGridInc W S h (N + 1)) inferInstance) (ℱ S) P := by
      rw [h_eq]; refine indep_of_indep_of_le_left hind_pair ?_
      change MeasurableSpace.comap (e ∘ fun ω ↦ (shiftedGridInc W S h N ω, η ω)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono e.measurable.comap_le
    have hmp_e : MeasurePreserving e
        ((Measure.pi fun _ : Fin N × ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
        (Measure.pi fun _ : Fin (N + 1) × ι ↦ gaussianReal 0 1) := by
      refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      rw [Measure.map_apply e.measurable (.univ_pi hs)]
      have hpre : e ⁻¹' (Set.univ.pi s) =
          (Set.univ.pi fun p : Fin N × ι ↦ s (p.1.castSucc, p.2)) ×ˢ
            (Set.univ.pi fun i : ι ↦ s (Fin.last N, i)) := by
        ext ⟨_, _⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
          Set.mem_prod, Prod.forall]
        refine ⟨fun h ↦ ⟨fun j i ↦ by simpa [e] using h j.castSucc i,
          fun i ↦ by simpa [e] using h (Fin.last N) i⟩, fun ⟨h1, h2⟩ k i ↦ ?_⟩
        exact Fin.lastCases (by simpa [e] using h2 i) (fun j ↦ by simpa [e] using h1 j i) k
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
        Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
    refine ⟨hm_succ, hind_succ, ?_⟩
    rw [h_eq]; change P.map (e ∘ fun ω ↦ (shiftedGridInc W S h N ω, η ω)) = _
    rw [← Measure.map_map e.measurable (hmN.prodMk hmη),
      (indepFun_iff_map_prod_eq_prod_map_map hmN.aemeasurable hmη.aemeasurable).mp
        ((IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le_right hindη hmN_F.comap_le).symm),
      hmapN, hmapη, hmp_e.map_eq]

/-- Under a stationary additive-noise diffusion, the joint law of $(X_S, \xi_{S, N, h})$ equals
$(P \circ X_0^{-1}) \otimes \mathcal{N}(0, 1)^{\otimes (\mathrm{Fin}\,N \times \iota)}$,
independent of the base time $S \ge 0$. -/
theorem map_eval_prod_shiftedGridInc {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {W : ι → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hDiff : IsStationaryAdditiveDiffusion ℱ P b W X) (S : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (N : ℕ) :
    P.map (fun ω ↦ (X S ω, shiftedGridInc W S h N ω)) =
      (P.map (X 0)).prod (Measure.pi fun _ : Fin N × ι ↦ gaussianReal 0 1) := by
  have := hDiff.isProbabilityMeasure
  obtain ⟨hmξ, hindξ, hmapξ⟩ := shiftedGridInc_indep_and_law hDiff.filteredBrownian S hh N
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hDiff.measurable_eval S).aemeasurable
    hmξ.aemeasurable).mp ((IndepFun_iff_Indep _ _ P).mpr
      (indep_of_indep_of_le_right hindξ (hDiff.adapted S).comap_le).symm),
    hDiff.map_eval_eq S, hmapξ]

/-- One-step explicit Euler–Maruyama contraction factor $\rho_h = \sqrt{1 - 2 M h + L^2 h^2}$. -/
noncomputable def eulerRho (M : ℝ) (L : ℝ≥0) (h : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * M * h + (L : ℝ) ^ 2 * h ^ 2)

/-- Definitional unfolding of `eulerRho`. -/
theorem eulerRho_def (M : ℝ) (L : ℝ≥0) (h : ℝ) :
    eulerRho M L h = Real.sqrt (1 - 2 * M * h + (L : ℝ) ^ 2 * h ^ 2) := rfl

/-- When $M \le L$, $h > 0$, and $2 M h - L^2 h^2 > 0$, the contraction factor `eulerRho M L h`
lies strictly in $[0, 1)$ with square $1 - 2 M h + L^2 h^2$. -/
theorem eulerRho_props {M : ℝ} {L : ℝ≥0} {h : ℝ} (hML : M ≤ (L : ℝ))
    (hh : 0 < h) (hh2 : 0 < 2 * M * h - (L : ℝ) ^ 2 * h ^ 2) :
    0 ≤ eulerRho M L h ∧ eulerRho M L h < 1 ∧ 0 < 1 - eulerRho M L h ∧
      eulerRho M L h ^ 2 = 1 - 2 * M * h + (L : ℝ) ^ 2 * h ^ 2 := by
  have hrad_nn : 0 ≤ 1 - 2 * M * h + (L : ℝ) ^ 2 * h ^ 2 := by
    nlinarith [sq_nonneg (1 - (L : ℝ) * h), mul_le_mul_of_nonneg_right hML hh.le]
  have hlt1 : eulerRho M L h < 1 :=
    (Real.sqrt_lt_sqrt hrad_nn (by linarith)).trans_eq Real.sqrt_one
  exact ⟨Real.sqrt_nonneg _, hlt1, sub_pos.mpr hlt1, Real.sq_sqrt hrad_nn⟩

private lemma norm_eulerStep_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {M : ℝ} {L : ℝ≥0} {b : E → E} (hb : IsStrongMonotoneDrift M L b)
    {h : ℝ} (hh : 0 < h) (hh2 : 0 < 2 * M * h - (L : ℝ) ^ 2 * h ^ 2) (u v g₁ g₂ : E) :
    ‖additiveEulerStep b h u g₁ - additiveEulerStep b h v g₂‖ ≤
      eulerRho M L h * ‖u - v‖ + Real.sqrt h * ‖g₁ - g₂‖ := by
  obtain ⟨hρ_nn, _, _, hρ_sq⟩ := eulerRho_props hb.le_lipschitz hh hh2
  rw [show additiveEulerStep b h u g₁ - additiveEulerStep b h v g₂ =
    ((u - v) - h • (b u - b v)) + Real.sqrt h • (g₁ - g₂) by
      simp only [additiveEulerStep_apply, smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine le_of_sq_le_sq ?_ (mul_nonneg hρ_nn (norm_nonneg _))
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
      mul_pow, mul_pow, hρ_sq]
    have h_in : M * ‖u - v‖ ^ 2 ≤ ⟪u - v, b u - b v⟫_ℝ := by
      rw [real_inner_comm]; exact hb.inner_ge u v
    have h_lip : ‖b u - b v‖ ≤ (L : ℝ) * ‖u - v‖ := by
      simpa [dist_eq_norm] using hb.lipschitzWith.dist_le_mul u v
    have h_lip_sq : ‖b u - b v‖ ^ 2 ≤ ((L : ℝ) * ‖u - v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h_lip 2
    nlinarith [sq_nonneg h, sq_nonneg ‖u - v‖]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg h)]

/-- Synchronous explicit Euler–Maruyama trajectories driven by identical Gaussian increments
contract initial states geometrically with rate `eulerRho M L h ^ k`. -/
theorem norm_eulerTraj_sub_init_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ℝ} {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsStrongMonotoneDrift M L b) {h : ℝ} (hh : 0 < h)
    (hh2 : 0 < 2 * M * h - (L : ℝ) ^ 2 * h ^ 2) {N : ℕ}
    (y₀ z₀ : EuclideanSpace ℝ ι) (ξ : Fin N × ι → ℝ) (k : Fin (N + 1)) :
    ‖eulerTraj b h y₀ ξ k - eulerTraj b h z₀ ξ k‖ ≤ eulerRho M L h ^ k.val * ‖y₀ - z₀‖ := by
  refine Fin.induction (by simp) (fun j ih ↦ ?_) k
  rw [eulerTraj_castSucc_succ, eulerTraj_castSucc_succ, Fin.val_succ, pow_succ']
  have hstep := norm_eulerStep_sub_le hb hh hh2
    (eulerTraj b h y₀ ξ j.castSucc) (eulerTraj b h z₀ ξ j.castSucc)
    (WithLp.toLp 2 fun i ↦ ξ (j, i)) (WithLp.toLp 2 fun i ↦ ξ (j, i))
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hstep
  exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

private lemma norm_eulerTraj_zero_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ℝ} {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsStrongMonotoneDrift M L b) {h : ℝ} (hh : 0 < h)
    (hh2 : 0 < 2 * M * h - (L : ℝ) ^ 2 * h ^ 2) {N : ℕ}
    (ξ₁ ξ₂ : Fin N × ι → ℝ) (k : Fin (N + 1)) :
    ‖eulerTraj b h 0 ξ₁ k - eulerTraj b h 0 ξ₂ k‖ ≤
      Real.sqrt h * ∑ j : Fin N,
        if j.val < k.val then
          eulerRho M L h ^ (k.val - 1 - j.val) *
            ‖WithLp.toLp 2 (fun i ↦ ξ₁ (j, i) - ξ₂ (j, i))‖
        else 0 := by
  refine Fin.induction (by simp) (fun r ih ↦ ?_) k
  rw [eulerTraj_castSucc_succ, eulerTraj_castSucc_succ]
  have hstep := norm_eulerStep_sub_le hb hh hh2
    (eulerTraj b h 0 ξ₁ r.castSucc) (eulerTraj b h 0 ξ₂ r.castSucc)
    (WithLp.toLp 2 fun i ↦ ξ₁ (r, i)) (WithLp.toLp 2 fun i ↦ ξ₂ (r, i))
  rw [show (WithLp.toLp 2 fun i ↦ ξ₁ (r, i)) - (WithLp.toLp 2 fun i ↦ ξ₂ (r, i)) =
    WithLp.toLp 2 (fun i ↦ ξ₁ (r, i) - ξ₂ (r, i)) by ext i; simp] at hstep
  refine (hstep.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left ih (eulerRho_props hb.le_lipschitz hh hh2).1) _)).trans_eq ?_
  rw [mul_left_comm _ (Real.sqrt h), Finset.mul_sum, ← mul_add, Fin.val_succ, Fin.val_castSucc]
  congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_comm,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp only [Nat.lt_succ_self, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    lt_irrefl, mul_zero, zero_add]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ne : j.val ≠ r.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
  split_ifs with h1 h2
  · rw [show r.val - j.val = (r.val - 1 - j.val) + 1 by omega, pow_succ', mul_assoc]
  · omega
  · omega
  · rw [mul_zero]

private lemma sum_pow_lt_div_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (∑ r ∈ Finset.range m, ρ ^ r) ≤ 1 / (1 - ρ) := by
  rw [le_div_iff₀ (sub_pos.mpr hρ1)]; linarith [geom_sum_mul_neg ρ m, pow_nonneg hρ0 m]

private lemma sum_conv_geom_sq_le {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) N, (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j) ^ 2) ≤
      (1 / (1 - ρ)) ^ 2 * ∑ j ∈ Finset.range N, a j ^ 2 := by
  have h1 : 0 ≤ 1 / (1 - ρ) := div_nonneg zero_le_one (sub_pos.mpr hρ1).le
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) N,
      (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j) ^ 2 ≤
        (1 / (1 - ρ)) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j ^ 2 := fun k _ ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun j ↦ Real.sqrt (ρ ^ (k - 1 - j))) (fun j ↦ Real.sqrt (ρ ^ (k - 1 - j)) * a j)
    have hlhs : (∑ j ∈ Finset.range k,
        Real.sqrt (ρ ^ (k - 1 - j)) * (Real.sqrt (ρ ^ (k - 1 - j)) * a j)) =
        ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hρ0 _)]
    have hrhs2 : (∑ j ∈ Finset.range k, (Real.sqrt (ρ ^ (k - 1 - j)) * a j) ^ 2) =
        ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hρ0 _)]
    have hrhs1 : (∑ j ∈ Finset.range k, Real.sqrt (ρ ^ (k - 1 - j)) ^ 2) ≤ 1 / (1 - ρ) := by
      have heq : (∑ j ∈ Finset.range k, Real.sqrt (ρ ^ (k - 1 - j)) ^ 2) =
          ∑ r ∈ Finset.range k, ρ ^ r := by
        rw [← Finset.sum_range_reflect (fun r ↦ ρ ^ r) k]
        exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg hρ0 _)
      exact heq.trans_le (sum_pow_lt_div_one_sub hρ0 hρ1 k)
    rw [hlhs, hrhs2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hrhs1
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)))
  calc (∑ k ∈ Finset.Icc (1 : ℕ) N, (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j) ^ 2)
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ) N,
          (1 / (1 - ρ)) * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * a j ^ 2 := Finset.sum_le_sum hterm
    _ = (1 / (1 - ρ)) * ∑ k ∈ Finset.Icc (1 : ℕ) N,
          ∑ j ∈ Finset.range N, if j < k then ρ ^ (k - 1 - j) * a j ^ 2 else 0 := by
        rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
        rw [← Finset.sum_filter,
          show (Finset.range N).filter (fun j ↦ j < k) = Finset.range k from
            Finset.ext fun j ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega]
    _ = (1 / (1 - ρ)) * ∑ j ∈ Finset.range N,
          (∑ k ∈ Finset.Icc (1 : ℕ) N, if j < k then ρ ^ (k - 1 - j) else 0) * a j ^ 2 := by
        rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    _ ≤ (1 / (1 - ρ)) * ∑ j ∈ Finset.range N, (1 / (1 - ρ)) * a j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h1
        rw [← Finset.sum_filter, show (Finset.Icc (1 : ℕ) N).filter (fun k ↦ j < k) =
          Finset.Icc (j + 1) N from Finset.ext fun k ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
        exact (Finset.sum_nbij' (fun k ↦ k - 1 - j) (fun r ↦ r + 1 + j)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
          (fun _ _ ↦ rfl)).trans_le (sum_pow_lt_div_one_sub hρ0 hρ1 (N - j))
    _ = (1 / (1 - ρ)) ^ 2 * ∑ j ∈ Finset.range N, a j ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, sq]

/-- Index bound $q m + r < (q + 1) m + 1$ for late-window explicit Euler–Maruyama averages. -/
theorem eulerWindowIndexLt (q m : ℕ) (r : Fin m) : q * m + r.val < (q + 1) * m + 1 := by
  have := r.isLt; nlinarith

/-- Empirical average of $g$ along an explicit Euler–Maruyama trajectory over the $m$-step window
$\{q m, \dots, (q + 1) m - 1\}$. -/
noncomputable def eulerWindowAvg {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ)
    (h : ℝ) (q m : ℕ) (y₀ : EuclideanSpace ℝ ι) (ξ : Fin ((q + 1) * m) × ι → ℝ) : ℝ :=
  (1 / (m : ℝ)) *
    ∑ r : Fin m, g (eulerTraj b h y₀ ξ ⟨q * m + r.val, eulerWindowIndexLt q m r⟩)

/-- Definitional unfolding of `eulerWindowAvg`. -/
theorem eulerWindowAvg_def {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ)
    (h : ℝ) (q m : ℕ) :
    eulerWindowAvg b g h q m = fun y₀ ξ ↦
      (1 / (m : ℝ)) *
        ∑ r : Fin m, g (eulerTraj b h y₀ ξ ⟨q * m + r.val, eulerWindowIndexLt q m r⟩) := rfl

/-- Pointwise evaluation of `eulerWindowAvg`. -/
@[simp, grind =]
theorem eulerWindowAvg_apply {ι : Type*} [Fintype ι]
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ)
    (h : ℝ) (q m : ℕ) (y₀ : EuclideanSpace ℝ ι) (ξ : Fin ((q + 1) * m) × ι → ℝ) :
    eulerWindowAvg b g h q m y₀ ξ =
      (1 / (m : ℝ)) *
        ∑ r : Fin m, g (eulerTraj b h y₀ ξ ⟨q * m + r.val, eulerWindowIndexLt q m r⟩) := rfl

/-- Zero-initialized late-window Euler–Maruyama observable averages are Lipschitz with respect to
the $\ell^2$ norm on $\mathrm{Fin}((q + 1) m) \times \iota$ with constant
$K_f h / (\sqrt{T}\,(1 - \rho_h))$ where $h = T / m$. -/
theorem lipschitzWith_eulerWindowAvg_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ℝ} {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsStrongMonotoneDrift M L b) {g : EuclideanSpace ℝ ι → ℝ} (hg : LipschitzWith Kf g)
    {T : ℝ} (hT : 0 < T) (q : ℕ) {m : ℕ} (hm : 0 < m)
    (hh2 : 0 < 2 * M * (T / (m : ℝ)) - (L : ℝ) ^ 2 * (T / (m : ℝ)) ^ 2) :
    let h := T / (m : ℝ)
    let C : ℝ := (Kf : ℝ) * h / (Real.sqrt T * (1 - eulerRho M L h))
    0 ≤ C ∧ LipschitzWith (NNReal.mk C (by
        have hh : 0 < h := div_pos hT (Nat.cast_pos.mpr hm)
        have h1ρ : 0 < 1 - eulerRho M L h := (eulerRho_props hb.le_lipschitz hh hh2).2.2.1
        positivity))
      (fun x : EuclideanSpace ℝ (Fin ((q + 1) * m) × ι) ↦ eulerWindowAvg b g h q m 0 x.ofLp) := by
  intro h C; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh : 0 < h := div_pos hT hm_pos
  obtain ⟨hρ0, hρ1, h1ρ, _⟩ := eulerRho_props hb.le_lipschitz hh hh2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨hC_nn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_mk, Real.dist_eq, dist_eq_norm]
  let N := (q + 1) * m; have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos q) hm
  let a : ℕ → ℝ := fun j ↦
    if hj : j < N then ‖WithLp.toLp 2 (fun i ↦ x.ofLp (⟨j, hj⟩, i) - y.ofLp (⟨j, hj⟩, i))‖ else 0
  have hsum_a : ∑ j ∈ Finset.range N, a j ^ 2 = ‖x - y‖ ^ 2 := by
    have hbij : ∑ j ∈ Finset.range N, a j ^ 2 = ∑ j : Fin N,
        ‖WithLp.toLp 2 (fun i ↦ x.ofLp (j, i) - y.ofLp (j, i))‖ ^ 2 :=
      Finset.sum_nbij' (fun j ↦ ⟨min j (N - 1), by omega⟩) (fun j ↦ j.val)
        (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
        (fun j hj ↦ Nat.min_eq_left (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
        (fun j _ ↦ Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)))
        (fun j hj ↦ by
          have hjN : j < N := Finset.mem_range.mp hj
          simp [a, hjN, Nat.min_eq_left (Nat.le_sub_one_of_lt hjN)])
    rw [hbij]; simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type]
  let δ : Fin m → ℝ := fun r ↦
    g (eulerTraj b h 0 x.ofLp ⟨q * m + r.val, eulerWindowIndexLt q m r⟩) -
      g (eulerTraj b h 0 y.ofLp ⟨q * m + r.val, eulerWindowIndexLt q m r⟩)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ)) δ
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  let φ : ℕ → ℝ := fun k ↦ (∑ j ∈ Finset.range k, eulerRho M L h ^ (k - 1 - j) * a j) ^ 2
  have hterm_le : ∀ r : Fin m, (δ r) ^ 2 ≤ (Kf : ℝ) ^ 2 * h * φ (q * m + r.val) := fun r ↦ by
    let idx : Fin (N + 1) := ⟨q * m + r.val, eulerWindowIndexLt q m r⟩
    have hidx_le : q * m + r.val ≤ N := by have := r.isLt; dsimp [N]; nlinarith
    have hlip_g :
        |δ r| ≤ (Kf : ℝ) * ‖eulerTraj b h 0 x.ofLp idx - eulerTraj b h 0 y.ofLp idx‖ := by
      simpa [δ, Real.dist_eq, dist_eq_norm] using
        hg.dist_le_mul (eulerTraj b h 0 x.ofLp idx) (eulerTraj b h 0 y.ofLp idx)
    have htr := norm_eulerTraj_zero_sub_le hb hh hh2 x.ofLp y.ofLp idx
    have hsum_eq : (∑ j : Fin N, if j.val < idx.val then
          eulerRho M L h ^ (idx.val - 1 - j.val) *
            ‖WithLp.toLp 2 (fun i ↦ x.ofLp (j, i) - y.ofLp (j, i))‖ else 0) =
        ∑ j ∈ Finset.range (q * m + r.val), eulerRho M L h ^ (q * m + r.val - 1 - j) * a j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun j ↦ j.val) (fun j ↦ ⟨min j (N - 1), by omega⟩)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun j hj ↦ by
          have hj_lt : j < q * m + r.val := Finset.mem_range.mp hj
          have hjN : j < N := lt_of_lt_of_le hj_lt hidx_le
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _,
            by simp [idx, Nat.min_eq_left (Nat.le_sub_one_of_lt hjN), hj_lt]⟩)
        (fun j _ ↦ Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)))
        (fun j hj ↦ Nat.min_eq_left (Nat.le_sub_one_of_lt
          (lt_of_lt_of_le (Finset.mem_range.mp hj) hidx_le)))
        (fun j _ ↦ by simp [idx, a, j.isLt])
    rw [hsum_eq] at htr
    have hcomb : |δ r| ≤ (Kf : ℝ) * Real.sqrt h *
        ∑ j ∈ Finset.range (q * m + r.val), eulerRho M L h ^ (q * m + r.val - 1 - j) * a j :=
      hlip_g.trans ((mul_le_mul_of_nonneg_left htr (NNReal.coe_nonneg Kf)).trans_eq
        (mul_assoc _ _ _).symm)
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hh.le, φ] using
      pow_le_pow_left₀ (abs_nonneg _) hcomb 2
  have hstep3 : (∑ r : Fin m, φ (q * m + r.val)) ≤ ∑ k ∈ Finset.Icc (1 : ℕ) N, φ k := by
    let im := Finset.univ.image (fun r : Fin m ↦ q * m + r.val)
    rw [← Finset.sum_image (fun _ _ _ _ heq ↦ Fin.ext (by omega))]
    have hsub : ∑ k ∈ im \ {0}, φ k ≤ ∑ k ∈ Finset.Icc (1 : ℕ) N, φ k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      obtain ⟨hk_im, hk0⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk_im
      have hr_lt := r.isLt; have hne0 : q * m + r.val ≠ 0 := by simpa using hk0
      exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [N]; nlinarith⟩
    by_cases h0 : (0 : ℕ) ∈ im
    · exact le_trans
        (by rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr h0)]; simp [φ]) hsub
    · rwa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0] at hsub
  have hconv := hstep3.trans (sum_conv_geom_sq_le hρ0 hρ1 a)
  rw [hsum_a] at hconv
  have hdiff_sq : (eulerWindowAvg b g h q m 0 x.ofLp - eulerWindowAvg b g h q m 0 y.ofLp) ^ 2 ≤
      C ^ 2 * ‖x - y‖ ^ 2 := by
    rw [eulerWindowAvg_apply, eulerWindowAvg_apply, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
    change (1 / (m : ℝ)) ^ 2 * (∑ r : Fin m, δ r) ^ 2 ≤ _
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsqT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have h1ρ_ne : 1 - eulerRho M L h ≠ 0 := h1ρ.ne'
    have hsum_δ : ∑ r : Fin m, (δ r) ^ 2 ≤
        (Kf : ℝ) ^ 2 * h * ((1 / (1 - eulerRho M L h)) ^ 2 * ‖x - y‖ ^ 2) :=
      (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans <|
        (Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hconv (by positivity))
    calc (1 / (m : ℝ)) ^ 2 * (∑ r : Fin m, δ r) ^ 2
        ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * ∑ r : Fin m, (δ r) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) *
            ((Kf : ℝ) ^ 2 * h * ((1 / (1 - eulerRho M L h)) ^ 2 * ‖x - y‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_δ hm_pos.le) (sq_nonneg _)
      _ = C ^ 2 * ‖x - y‖ ^ 2 := by
          dsimp only [C, h]; field_simp; rw [Real.sq_sqrt hT.le]; ring
  exact le_of_sq_le_sq (by simpa only [sq_abs, mul_pow] using hdiff_sq)
    (mul_nonneg hC_nn (norm_nonneg _))

/-- Centered zero-initialized late-window Euler–Maruyama averages evaluated on Brownian grid
increments have sub-Gaussian exponential moments with variance proxy
$(K_f h / (\sqrt{T}\,(1 - \rho_h)))^2$. -/
theorem mgf_eulerWindowAvg_zero_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M : ℝ} {L Kf : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hb : IsStrongMonotoneDrift M L b) {g : EuclideanSpace ℝ ι → ℝ} (hg : LipschitzWith Kf g)
    {T : ℝ} (hT : 0 < T) (q : ℕ) {m : ℕ} (hm : 0 < m)
    (hh2 : 0 < 2 * M * (T / (m : ℝ)) - (L : ℝ) ^ 2 * (T / (m : ℝ)) ^ 2) (t : ℝ) :
    let h_nn : ℝ≥0 := NNReal.mk (T / (m : ℝ)) (div_pos hT (Nat.cast_pos.mpr hm)).le
    let N := (q + 1) * m
    let V : Ω → ℝ := fun ω ↦
      eulerWindowAvg b g (h_nn : ℝ) q m 0 (shiftedGridInc W 0 h_nn N ω) -
        ∫ ω', eulerWindowAvg b g (h_nn : ℝ) q m 0 (shiftedGridInc W 0 h_nn N ω') ∂P
    let C : ℝ := (Kf : ℝ) * (h_nn : ℝ) / (Real.sqrt T * (1 - eulerRho M L (h_nn : ℝ)))
    Integrable (fun ω ↦ Real.exp (t * V ω)) P ∧
      ∫ ω, Real.exp (t * V ω) ∂P ≤ Real.exp (C ^ 2 * t ^ 2 / 2) := by
  intro h_nn N V C; have hh_nn : 0 < h_nn := div_pos hT (Nat.cast_pos.mpr hm)
  obtain ⟨hmξ, _, hmapξ⟩ := shiftedGridInc_indep_and_law hW 0 hh_nn N
  obtain ⟨hC_nn, hlip⟩ := lipschitzWith_eulerWindowAvg_zero hb hg hT q hm hh2
  have hlip_h : LipschitzWith (NNReal.mk C hC_nn)
      (fun x : EuclideanSpace ℝ (Fin N × ι) ↦ eulerWindowAvg b g (h_nn : ℝ) q m 0 x.ofLp) := hlip
  have hsub_pi := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith
    (ι := Fin N × ι) (K := NNReal.mk C hC_nn) (f := eulerWindowAvg b g (h_nn : ℝ) q m 0) hlip_h
  have hasm_ew : AEStronglyMeasurable (eulerWindowAvg b g (h_nn : ℝ) q m 0)
      (P.map (shiftedGridInc W 0 h_nn N)) :=
    (hlip_h.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
  have hmean : ∫ y, eulerWindowAvg b g (h_nn : ℝ) q m 0 y ∂
      (Measure.pi fun _ : Fin N × ι ↦ gaussianReal 0 1) =
      ∫ ω', eulerWindowAvg b g (h_nn : ℝ) q m 0 (shiftedGridInc W 0 h_nn N ω') ∂P := by
    rw [← hmapξ]; exact integral_map hmξ.aemeasurable hasm_ew
  rw [← hmapξ] at hsub_pi
  have hV_eq : (fun ω ↦ eulerWindowAvg b g (h_nn : ℝ) q m 0 (shiftedGridInc W 0 h_nn N ω) -
      ∫ y, eulerWindowAvg b g (h_nn : ℝ) q m 0 y ∂P.map (shiftedGridInc W 0 h_nn N)) = V := by
    ext ω; dsimp only [V]; rw [hmapξ, hmean]
  have hsubV : HasSubgaussianMGF V (NNReal.mk C hC_nn ^ 2) P := by
    simpa only [Function.comp_def, hV_eq] using hsub_pi.of_map hmξ.aemeasurable
  refine ⟨hsubV.integrable_exp_mul t, ?_⟩
  have hle := hsubV.mgf_le t; rw [mgf, NNReal.coe_pow] at hle; exact hle

end EulerAndGrid

end ProbabilityTheory
