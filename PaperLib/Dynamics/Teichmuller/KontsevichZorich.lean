module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem

/-!
# Norm-Bounded Submultiplicative Cocycle Envelopes and the Kontsevich–Zorich Spectral Gap

Given $\phi : \mathbb{R} \to Y \to Y$, a norm-bounded submultiplicative cocycle envelope
$N : \mathbb{R} \to Y \to \mathbb{R}$ with Lipschitz rate $1$ abstracts the restricted
Kontsevich–Zorich operator norm on $E_\perp(X) \subset H^1(M; \mathbb{R})$. For a measurable
ergodic probability-preserving flow $\phi$ on $(Y, \nu)$ with $N_1(y) < e$ $\nu$-a.e., unit-step
discretization and Birkhoff's continuous-time pointwise ergodic theorem yield Forni's spectral gap
$\lambda_2(\nu) = \int_Y \log N_1\,\mathrm{d}\nu \in [0, 1)$ and $\nu$-a.e.
$\limsup_{T \to +\infty} T^{-1} \log N_T(y) \le \lambda_2(\nu) < 1 =
\lim_{T \to +\infty} T^{-1} \log(e^T)$.

## Main declarations

- `Dynamics.IsCocycleNormEnvelope`, `Dynamics.cocycleEnvelopeExponent`: norm-bounded
  submultiplicative cocycle envelope ($N_0 = 1$, $N_{u + v}(y) \le N_u(y)\,N_v(\phi_u(y))$,
  $1 \le N_t(y) \le e^{|t|}$) and exponent $\lambda_2(\nu) = \int_Y \log N_1\,\mathrm{d}\nu$.
- `Dynamics.clmMaxOneEnvelope`, `Dynamics.isCocycleNormEnvelope_clmMaxOneEnvelope`,
  `Dynamics.isCocycleNormEnvelope_opNorm`: operator-cocycle builders $\max(1, \|G_t(y)\|)$ and
  $\|G_t(y)\|$.
- `Dynamics.IsErgodicFlow`, `Dynamics.IsErgodicFlow.isErgodicSemiflow`,
  `Dynamics.isErgodicFlow_iff_isErgodicSemiflow`: two-sided flow ergodicity vs
  `MeasureTheory.IsErgodicSemiflow`.
- `Dynamics.IsCocycleNormEnvelope.log_apply_le_two_add_integral`,
  `Dynamics.IsCocycleNormEnvelope.isBoundedUnder_inv_mul_log`,
  `Dynamics.IsCocycleNormEnvelope.isCoboundedUnder_inv_mul_log`,
  `Dynamics.IsCocycleNormEnvelope.integrable_log_one`,
  `Dynamics.IsCocycleNormEnvelope.cocycleEnvelopeExponent_nonneg_and_lt_one`,
  `Dynamics.IsCocycleNormEnvelope.ae_limsup_inv_mul_log_le_and_lt_one`,
  `Dynamics.tendsto_inv_mul_log_exp_atTop`: discretization, filter guards, and Forni spectral gap.
- `Dynamics.circleStrictContractionEnvelope`, `Dynamics.circleMaxRateEnvelope`,
  `Dynamics.circleInvalidZeroEnvelope`: strict-gap, boundary $\lambda_2 = 1$, and non-envelope
  witnesses on `AddCircle (1 : ℝ)`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

/-! ### Submultiplicative cocycle norm envelopes and operator builders -/

section CocycleNormEnvelope

variable {Y : Type*}

/-- A **norm-bounded submultiplicative cocycle envelope** with Lipschitz rate $1$ over a flow
$\phi : \mathbb{R} \to Y \to Y$ is a family $N : \mathbb{R} \to Y \to \mathbb{R}$ satisfying
$N_0(y) = 1$, $N_{u + v}(y) \le N_u(y)\,N_v(\phi_u(y))$, and $1 \le N_t(y) \le e^{|t|}$ for all
$t, u, v \in \mathbb{R}$ and $y \in Y$. -/
def IsCocycleNormEnvelope (φ : ℝ → Y → Y) (N : ℝ → Y → ℝ) : Prop :=
  (∀ y, N 0 y = 1) ∧ (∀ u v y, N (u + v) y ≤ N u y * N v (φ u y)) ∧
    (∀ t y, 1 ≤ N t y ∧ N t y ≤ Real.exp |t|)

/-- Definitional expansion of `Dynamics.IsCocycleNormEnvelope`. -/
lemma isCocycleNormEnvelope_def (φ : ℝ → Y → Y) (N : ℝ → Y → ℝ) :
    IsCocycleNormEnvelope φ N = ((∀ y, N 0 y = 1) ∧
      (∀ u v y, N (u + v) y ≤ N u y * N v (φ u y)) ∧
      (∀ t y, 1 ≤ N t y ∧ N t y ≤ Real.exp |t|)) := rfl

/-- Characterization of `Dynamics.IsCocycleNormEnvelope`. -/
@[simp, grind =]
lemma isCocycleNormEnvelope_iff {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} :
    IsCocycleNormEnvelope φ N ↔ (∀ y, N 0 y = 1) ∧
      (∀ u v y, N (u + v) y ≤ N u y * N v (φ u y)) ∧
      (∀ t y, 1 ≤ N t y ∧ N t y ≤ Real.exp |t|) := Iff.rfl

namespace IsCocycleNormEnvelope

/-- Time-zero normalization $N_0(y) = 1$ of a cocycle norm envelope. -/
theorem apply_zero {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (y : Y) :
    N 0 y = 1 := hN.1 y

/-- Submultiplicativity $N_{u + v}(y) \le N_u(y)\,N_v(\phi_u(y))$ of a cocycle norm envelope. -/
theorem apply_add_le {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N)
    (u v : ℝ) (y : Y) : N (u + v) y ≤ N u y * N v (φ u y) := hN.2.1 u v y

/-- Uniform lower bound $1 \le N_t(y)$ of a cocycle norm envelope. -/
theorem one_le {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ)
    (y : Y) : 1 ≤ N t y := (hN.2.2 t y).1

/-- Uniform exponential growth bound $N_t(y) \le e^{|t|}$ of a cocycle norm envelope. -/
theorem le_exp_abs {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ)
    (y : Y) : N t y ≤ Real.exp |t| := (hN.2.2 t y).2

/-- Strict positivity $0 < N_t(y)$ of a cocycle norm envelope at every $(t, y)$. -/
theorem pos {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ) (y : Y) :
    0 < N t y := zero_lt_one.trans_le (hN.one_le t y)

/-- Nonnegativity $0 \le N_t(y)$ of a cocycle norm envelope at every $(t, y)$. -/
theorem nonneg {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ)
    (y : Y) : 0 ≤ N t y := (hN.pos t y).le

/-- Nonnegativity $0 \le \log N_t(y)$ of the logarithmic cocycle norm envelope. -/
theorem log_nonneg {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ)
    (y : Y) : 0 ≤ Real.log (N t y) := Real.log_nonneg (hN.one_le t y)

/-- Pointwise Lipschitz bound $\log N_t(y) \le |t|$ of the logarithmic cocycle norm envelope. -/
theorem log_le_abs {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (t : ℝ)
    (y : Y) : Real.log (N t y) ≤ |t| :=
  (Real.log_le_log (hN.pos t y) (hN.le_exp_abs t y)).trans_eq (Real.log_exp |t|)

/-- Time-zero logarithmic vanishing $\log N_0(y) = 0$. -/
theorem log_zero {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) (y : Y) :
    Real.log (N 0 y) = 0 := by rw [hN.apply_zero y, Real.log_one]

/-- Time-$1$ logarithmic upper bound $\log N_1(y) \le 1$. -/
theorem log_one_le_one {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N)
    (y : Y) : Real.log (N 1 y) ≤ 1 := by simpa only [abs_one] using hN.log_le_abs 1 y

/-- Logarithmic subadditivity $\log N_{u + v}(y) \le \log N_u(y) + \log N_v(\phi_u(y))$. -/
theorem log_add_le {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N)
    (u v : ℝ) (y : Y) :
    Real.log (N (u + v) y) ≤ Real.log (N u y) + Real.log (N v (φ u y)) :=
  (Real.log_le_log (hN.pos (u + v) y) (hN.apply_add_le u v y)).trans_eq
    (Real.log_mul (hN.pos u y).ne' (hN.pos v (φ u y)).ne')

end IsCocycleNormEnvelope

/-- The **cocycle envelope exponent** $\lambda_2(\nu) = \int_Y \log N_1(y)\,\mathrm{d}\nu(y)$ of a
family $N : \mathbb{R} \to Y \to \mathbb{R}$ with respect to a measure $\nu$ on $Y$. -/
noncomputable def cocycleEnvelopeExponent [MeasurableSpace Y] (ν : Measure Y)
    (N : ℝ → Y → ℝ) : ℝ := ∫ y, Real.log (N 1 y) ∂ν

/-- Definitional expansion of `Dynamics.cocycleEnvelopeExponent`. -/
lemma cocycleEnvelopeExponent_def [MeasurableSpace Y] (ν : Measure Y) (N : ℝ → Y → ℝ) :
    cocycleEnvelopeExponent ν N = ∫ y, Real.log (N 1 y) ∂ν := rfl

/-- The cocycle envelope exponent with respect to the zero measure vanishes. -/
@[simp, grind =]
lemma cocycleEnvelopeExponent_zero_measure [MeasurableSpace Y] (N : ℝ → Y → ℝ) :
    cocycleEnvelopeExponent (0 : Measure Y) N = 0 := integral_zero_measure _

/-- The cocycle envelope exponent of the constant-`1` envelope vanishes. -/
@[simp, grind =]
lemma cocycleEnvelopeExponent_const_one [MeasurableSpace Y] (ν : Measure Y) :
    cocycleEnvelopeExponent ν (fun _ _ ↦ (1 : ℝ)) = 0 := by simp [cocycleEnvelopeExponent]

/-- The **lower-clamped operator-norm envelope** $N_t(y) = \max(1, \|G_t(y)\|)$ of a family of
continuous linear endomorphisms $G : \mathbb{R} \to Y \to (E \toL[\mathbb{R}] E)$. -/
noncomputable def clmMaxOneEnvelope {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → Y → E →L[ℝ] E) (t : ℝ) (y : Y) : ℝ := max 1 ‖G t y‖

/-- Pointwise evaluation of `Dynamics.clmMaxOneEnvelope`. -/
@[simp, grind =]
lemma clmMaxOneEnvelope_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → Y → E →L[ℝ] E) (t : ℝ) (y : Y) : clmMaxOneEnvelope G t y = max 1 ‖G t y‖ := rfl

/-- If a continuous linear operator cocycle $G : \mathbb{R} \to Y \to (E \toL[\mathbb{R}] E)$ over
$\phi$ satisfies $\|G_0(y)\| \le 1$, $G_{u + v}(y) = G_v(\phi_u(y)) \circ G_u(y)$, and
$\|G_t(y)\| \le e^{|t|}$, then $\max(1, \|G_t(y)\|)$ is a norm-bounded submultiplicative cocycle
envelope over $\phi$. -/
theorem isCocycleNormEnvelope_clmMaxOneEnvelope {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → Y → Y} {G : ℝ → Y → E →L[ℝ] E}
    (hG0 : ∀ y, ‖G 0 y‖ ≤ 1) (hGadd : ∀ u v y, G (u + v) y = (G v (φ u y)).comp (G u y))
    (hGexp : ∀ t y, ‖G t y‖ ≤ Real.exp |t|) :
    IsCocycleNormEnvelope φ (clmMaxOneEnvelope G) := by
  refine ⟨fun y ↦ max_eq_left (hG0 y), fun u v y ↦ ?_, fun t y ↦ ⟨le_max_left _ _, ?_⟩⟩
  · rw [clmMaxOneEnvelope_apply, clmMaxOneEnvelope_apply, clmMaxOneEnvelope_apply, max_le_iff]
    refine ⟨one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
    rw [hGadd u v y, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le (G v (φ u y)) (G u y)).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (zero_le_one.trans (le_max_left _ _)))
  · exact max_le (Real.one_le_exp (abs_nonneg t)) (hGexp t y)

/-- If a continuous linear operator cocycle $G : \mathbb{R} \to Y \to (E \toL[\mathbb{R}] E)$ over
$\phi$ satisfies $\|G_0(y)\| = 1$, $G_{u + v}(y) = G_v(\phi_u(y)) \circ G_u(y)$, and
$1 \le \|G_t(y)\| \le e^{|t|}$ (as for a symplectic Hodge-norm cocycle), then
$(t, y) \mapsto \|G_t(y)\|$ is directly a norm-bounded submultiplicative cocycle envelope over
$\phi$. -/
theorem isCocycleNormEnvelope_opNorm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → Y → Y} {G : ℝ → Y → E →L[ℝ] E} (hG0 : ∀ y, ‖G 0 y‖ = 1)
    (hGadd : ∀ u v y, G (u + v) y = (G v (φ u y)).comp (G u y))
    (hG1 : ∀ t y, 1 ≤ ‖G t y‖) (hGexp : ∀ t y, ‖G t y‖ ≤ Real.exp |t|) :
    IsCocycleNormEnvelope φ (fun t y ↦ ‖G t y‖) := by
  refine ⟨hG0, fun u v y ↦ ?_, fun t y ↦ ⟨hG1 t y, hGexp t y⟩⟩
  dsimp only
  rw [hGadd u v y, mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le (G v (φ u y)) (G u y)

end CocycleNormEnvelope

/-! ### Two-sided flow ergodicity and semiflow bridge -/

section FlowErgodicityBridge

variable {Y : Type*} [MeasurableSpace Y]

/-- **Two-sided flow ergodicity**: every measurable subset $A \subseteq Y$ strictly invariant under
all real times ($\phi_t^{-1}(A) = A$ for all $t \in \mathbb{R}$) is null or conull for $\nu$. -/
def IsErgodicFlow (φ : ℝ → Y → Y) (ν : Measure Y) : Prop :=
  ∀ ⦃A : Set Y⦄, MeasurableSet A → (∀ t : ℝ, φ t ⁻¹' A = A) → ν A = 0 ∨ ν Aᶜ = 0

/-- Definitional expansion of `Dynamics.IsErgodicFlow`. -/
lemma isErgodicFlow_def (φ : ℝ → Y → Y) (ν : Measure Y) : IsErgodicFlow φ ν =
    ∀ ⦃A : Set Y⦄, MeasurableSet A → (∀ t : ℝ, φ t ⁻¹' A = A) → ν A = 0 ∨ ν Aᶜ = 0 := rfl

/-- Characterization of `Dynamics.IsErgodicFlow`. -/
@[simp, grind =]
lemma isErgodicFlow_iff {φ : ℝ → Y → Y} {ν : Measure Y} : IsErgodicFlow φ ν ↔
    ∀ ⦃A : Set Y⦄, MeasurableSet A → (∀ t : ℝ, φ t ⁻¹' A = A) → ν A = 0 ∨ ν Aᶜ = 0 := Iff.rfl

/-- Semiflow ergodicity (`MeasureTheory.IsErgodicSemiflow`) implies two-sided flow ergodicity
(`Dynamics.IsErgodicFlow`) without any flow-law assumptions. -/
theorem isErgodicFlow_of_isErgodicSemiflow {φ : ℝ → Y → Y} {ν : Measure Y}
    (herg : IsErgodicSemiflow φ ν) : IsErgodicFlow φ ν := by
  rw [isErgodicFlow_iff]
  rw [MeasureTheory.isErgodicSemiflow_iff] at herg
  exact fun A hA hinv ↦ herg hA fun t _ ↦ hinv t

/-- For a reversible $\mathbb{R}$-flow ($\phi_0(y) = y$ and $\phi_{u + v}(y) = \phi_v(\phi_u(y))$
for all $u, v \in \mathbb{R}$), forward preimage invariance $\phi_t^{-1}(A) = A$ for $t \ge 0$
automatically implies two-sided preimage invariance, so `Dynamics.IsErgodicFlow` implies
`MeasureTheory.IsErgodicSemiflow`. -/
theorem IsErgodicFlow.isErgodicSemiflow {φ : ℝ → Y → Y} {ν : Measure Y}
    (herg : IsErgodicFlow φ ν) (h0 : ∀ y, φ 0 y = y)
    (hadd : ∀ u v y, φ (u + v) y = φ v (φ u y)) :
    IsErgodicSemiflow φ ν := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  refine herg hA fun t ↦ ?_
  rcases le_total 0 t with ht | ht
  · exact hinv t ht
  · have hneg : φ (-t) ⁻¹' A = A := hinv (-t) (neg_nonneg.mpr ht)
    ext y
    have hcancel : φ (-t) (φ t y) = y := by rw [← hadd t (-t) y, add_neg_cancel, h0 y]
    exact (show φ t y ∈ φ (-t) ⁻¹' A ↔ φ t y ∈ A by rw [hneg]).symm.trans
      (show φ (-t) (φ t y) ∈ A ↔ y ∈ A by rw [hcancel])

/-- For a reversible $\mathbb{R}$-flow ($\phi_0(y) = y$ and $\phi_{u + v}(y) = \phi_v(\phi_u(y))$
for all $u, v \in \mathbb{R}$), two-sided flow ergodicity (`Dynamics.IsErgodicFlow`) is equivalent
to forward semiflow ergodicity (`MeasureTheory.IsErgodicSemiflow`). -/
theorem isErgodicFlow_iff_isErgodicSemiflow {φ : ℝ → Y → Y} {ν : Measure Y}
    (h0 : ∀ y, φ 0 y = y) (hadd : ∀ u v y, φ (u + v) y = φ v (φ u y)) :
    IsErgodicFlow φ ν ↔ IsErgodicSemiflow φ ν :=
  ⟨fun h ↦ h.isErgodicSemiflow h0 hadd, isErgodicFlow_of_isErgodicSemiflow⟩

end FlowErgodicityBridge

/-! ### Deterministic discretization, filter boundedness guards, and Forni spectral gap -/

section SpectralGap

variable {Y : Type*}

/-- The top-rate reference normalized logarithmic growth $T^{-1} \log(e^T)$ converges to $1$ as
$T \to +\infty$. -/
theorem tendsto_inv_mul_log_exp_atTop :
    Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log (Real.exp T)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      dsimp only; rw [Real.log_exp, inv_mul_cancel₀ hT.ne']

namespace IsCocycleNormEnvelope

/-- Explicit upper-boundedness guard at `atTop` for normalized logarithmic cocycle growth
$T \mapsto T^{-1} \log N_T(y)$, bounded above eventually by $1$. -/
theorem isBoundedUnder_inv_mul_log {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (y : Y) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) := by
  refine IsBoundedUnder.mono_le (isBoundedUnder_const (a := (1 : ℝ))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hlog : Real.log (N T y) ≤ T := by simpa only [abs_of_pos hT] using hN.log_le_abs T y
  exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel₀ hT.ne')

/-- Explicit coboundedness guard at `atTop` for normalized logarithmic cocycle growth
$T \mapsto T^{-1} \log N_T(y)$, bounded below eventually by $0$. -/
theorem isCoboundedUnder_inv_mul_log {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (y : Y) :
    IsCoboundedUnder (· ≤ ·) atTop (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) :=
  isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) <|
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      mul_nonneg (inv_nonneg.mpr hT) (hN.log_nonneg T y)

private lemma log_nat_le_sum {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (z : Y) :
    ∀ n : ℕ, Real.log (N n z) ≤ ∑ k ∈ Finset.range n, Real.log (N 1 (φ k z))
  | 0 => by simp [hN.log_zero z]
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
      exact (hN.log_add_le n 1 z).trans (add_le_add_left (log_nat_le_sum hN z n) _)

/-- **Unit-step cocycle sum discretization**: for a semiflow $\phi$, $T \ge 2$, and $r \in [0, 1]$,
$\log N_T(y) \le 2 + \sum_{k = 0}^{\lfloor T - r \rfloor - 1} \log N_1(\phi_{r + k}(y))$. -/
theorem log_apply_le_two_add_sum {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ t (φ s y))
    {T r : ℝ} (hT : 2 ≤ T) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Y) :
    Real.log (N T y) ≤
      2 + ∑ k ∈ Finset.range ⌊T - r⌋₊, Real.log (N 1 (φ (r + k) y)) := by
  set n : ℕ := ⌊T - r⌋₊
  set τ : ℝ := T - r - n
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hτ1 : τ ≤ 1 := by linarith [Nat.lt_floor_add_one (T - r)]
  have hT_decomp : T = r + ((n : ℝ) + τ) := by dsimp only [τ]; ring
  have hlog_r : Real.log (N r y) ≤ 1 := (hN.log_le_abs r y).trans (by rwa [abs_of_nonneg hr0])
  have hlog_τ : Real.log (N τ (φ n (φ r y))) ≤ 1 :=
    (hN.log_le_abs τ _).trans (by rwa [abs_of_nonneg hτ0])
  have hsum_shift : ∑ k ∈ Finset.range n, Real.log (N 1 (φ k (φ r y))) =
      ∑ k ∈ Finset.range n, Real.log (N 1 (φ (r + k) y)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hadd hr0 (Nat.cast_nonneg k) y]
  calc Real.log (N T y)
      = Real.log (N (r + ((n : ℝ) + τ)) y) := by rw [← hT_decomp]
    _ ≤ Real.log (N r y) + Real.log (N ((n : ℝ) + τ) (φ r y)) :=
        hN.log_add_le r ((n : ℝ) + τ) y
    _ ≤ Real.log (N r y) + (Real.log (N n (φ r y)) + Real.log (N τ (φ n (φ r y)))) :=
        add_le_add_right (hN.log_add_le n τ (φ r y)) _
    _ ≤ 1 + ((∑ k ∈ Finset.range n, Real.log (N 1 (φ k (φ r y)))) + 1) := by
        gcongr; exact log_nat_le_sum hN (φ r y) n
    _ = 2 + ∑ k ∈ Finset.range n, Real.log (N 1 (φ (r + k) y)) := by rw [hsum_shift]; ring

private lemma integrableOn_of_meas_bounded_one {f : ℝ → ℝ} {s : Set ℝ}
    (hs_fin : volume s < ⊤) (hf_meas : Measurable f)
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_le : ∀ u, f u ≤ 1) :
    IntegrableOn f s volume :=
  Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hs_fin.ne)
    hf_meas.aestronglyMeasurable.restrict
    (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hf_nonneg u)]; exact hf_le u)

private lemma integrableOn_finset_sum_Ioc {k : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j ∈ Finset.range k, IntegrableOn (f j) (Ioc a b) volume) :
    IntegrableOn (fun r ↦ ∑ j ∈ Finset.range k, f j r) (Ioc a b) volume := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hm : ∀ j ∈ Finset.range m, IntegrableOn (f j) (Ioc a b) volume := fun j hj ↦
        hf j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self m)))
      exact ((ih hm).add (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))).congr_fun
        (fun r _ ↦ (Finset.sum_range_succ (fun j ↦ f j r) m).symm) measurableSet_Ioc

private lemma setIntegral_finset_sum_Ioc {k : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j ∈ Finset.range k, IntegrableOn (f j) (Ioc a b) volume) :
    (∫ r in Ioc a b, ∑ j ∈ Finset.range k, f j r) =
      ∑ j ∈ Finset.range k, ∫ r in Ioc a b, f j r := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hm : ∀ j ∈ Finset.range m, IntegrableOn (f j) (Ioc a b) volume := fun j hj ↦
        hf j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self m)))
      simp only [Finset.sum_range_succ]
      rw [integral_add (integrableOn_finset_sum_Ioc hm)
        (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))), ih hm]

private lemma shifted_unit_indicator_integral_le {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ s, 0 ≤ g s) (hg_le : ∀ s, g s ≤ 1) (T : ℝ) (k : ℕ) :
    (∫ r in Ioc (0 : ℝ) 1,
      (Ioc (0 : ℝ) (min 1 (T - (k + 1)))).indicator (fun u ↦ g (u + k)) r) ≤
      ∫ s in Ioc (k : ℝ) ((k : ℝ) + 1), (Ioc (0 : ℝ) T).indicator g s := by
  let b : ℝ := max 0 (min 1 (T - (k + 1)))
  have hb0 : 0 ≤ b := le_max_left _ _
  have hb1 : b ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hIoc_eq : Ioc (0 : ℝ) (min 1 (T - (k + 1))) = Ioc 0 b := by
    dsimp only [b]
    rcases le_total 0 (min 1 (T - (k + 1))) with hpos | hneg
    · rw [max_eq_right hpos]
    · rw [max_eq_left hneg, Ioc_eq_empty (not_lt.mpr hneg), Ioc_self]
  have hsub : Ioc (0 : ℝ) b ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hb1
  have hind_int : ∫ r in Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) b).indicator (fun u ↦ g (u + k)) r =
      ∫ r in Ioc (0 : ℝ) b, g (r + k) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      indicator_indicator, inter_eq_self_of_subset_right hsub]
  rw [hIoc_eq, hind_int, ← intervalIntegral.integral_of_le hb0]
  have hshift : ∫ r in (0 : ℝ)..b, g (r + k) = ∫ s in (k : ℝ)..((k : ℝ) + b), g s := by
    simpa only [zero_add, add_comm b (k : ℝ)] using
      intervalIntegral.integral_comp_add_right g (k : ℝ) (a := 0) (b := b)
  rw [hshift, intervalIntegral.integral_of_le (by linarith)]
  have hint_rhs : IntegrableOn ((Ioc (0 : ℝ) T).indicator g)
      (Ioc (k : ℝ) ((k : ℝ) + 1)) volume :=
    integrableOn_of_meas_bounded_one measure_Ioc_lt_top (hg_meas.indicator measurableSet_Ioc)
      (fun s ↦ indicator_nonneg (fun _ _ ↦ hg_nonneg _) s)
      (fun s ↦ (indicator_le_self' (fun _ _ ↦ hg_nonneg _) s).trans (hg_le _))
  rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    have hmin_pos : 0 < min 1 (T - (k + 1)) := by
      by_contra hle; push Not at hle; have hb_zero : b = 0 := max_eq_left hle; linarith [hs.1, hs.2]
    have hb_le : b ≤ T - (k + 1) := (max_eq_right hmin_pos.le).trans_le (min_le_right _ _)
    exact (indicator_of_mem (show s ∈ Ioc (0 : ℝ) T from
      ⟨lt_of_le_of_lt (Nat.cast_nonneg k) hs.1, by linarith [hs.2]⟩) g).symm]
  exact setIntegral_mono_set hint_rhs
    (Eventually.of_forall fun s ↦ indicator_nonneg (fun _ _ ↦ hg_nonneg _) s)
    (Ioc_subset_Ioc_right (by linarith)).eventuallySubset

/-- **Deterministic orbital-integral discretization bound**: for a semiflow $\phi$, a cocycle norm
envelope $N$, $T \ge 2$, and $y \in Y$ such that $s \mapsto N_1(\phi_s(y))$ is measurable,
$\log N_T(y) \le 2 + \int_0^T \log N_1(\phi_s(y))\,\mathrm{d}s$. -/
theorem log_apply_le_two_add_integral {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ t (φ s y))
    {T : ℝ} (hT : 2 ≤ T) {y : Y} (hmeas : Measurable fun s : ℝ ↦ N 1 (φ s y)) :
    Real.log (N T y) ≤ 2 + ∫ s in (0 : ℝ)..T, Real.log (N 1 (φ s y)) := by
  set g : ℝ → ℝ := fun s ↦ Real.log (N 1 (φ s y))
  have hg_meas : Measurable g := Real.measurable_log.comp hmeas
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ hN.log_nonneg 1 (φ s y)
  have hg_le : ∀ s, g s ≤ 1 := fun s ↦ hN.log_one_le_one (φ s y)
  have hT0 : 0 ≤ T := by linarith
  have hsum_eq : ∀ r ∈ Ioc (0 : ℝ) 1,
      (∑ k ∈ Finset.range ⌊T - r⌋₊, g (r + k)) =
      ∑ k ∈ Finset.range ⌊T⌋₊,
        (Ioc (0 : ℝ) (min 1 (T - (k + 1)))).indicator (fun u ↦ g (u + k)) r := by
    intro r hr
    have hTr_nonneg : 0 ≤ T - r := by linarith [hr.2]
    have hfloor_le : ⌊T - r⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono (by linarith [hr.1])
    rw [← Finset.sum_subset (Finset.range_mono hfloor_le)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_le : (k : ℝ) + 1 ≤ T - r :=
        (show (k : ℝ) + 1 ≤ (⌊T - r⌋₊ : ℝ) by exact_mod_cast Nat.succ_le_of_lt hk).trans
          (Nat.floor_le hTr_nonneg)
      have hrmem : r ∈ Ioc (0 : ℝ) (min 1 (T - (k + 1))) := ⟨hr.1, le_min hr.2 (by linarith)⟩
      rw [indicator_of_mem hrmem]
    · intro k _ hnot
      rw [Finset.mem_range] at hnot; push Not at hnot
      have hnotmem : r ∉ Ioc (0 : ℝ) (min 1 (T - (k + 1))) := fun hrmem ↦ by
        have hle : r ≤ T - (k + 1) := hrmem.2.trans (min_le_right _ _)
        have hk1 : k + 1 ≤ ⌊T - r⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; linarith)
        omega
      rw [indicator_of_notMem hnotmem]
  have hint_ind : ∀ k ∈ Finset.range ⌊T⌋₊,
      IntegrableOn ((Ioc (0 : ℝ) (min 1 (T - (k + 1)))).indicator fun u ↦ g (u + k))
        (Ioc 0 1) volume := fun k _ ↦
    integrableOn_of_meas_bounded_one measure_Ioc_lt_top
      ((hg_meas.comp (measurable_id.add_const (k : ℝ))).indicator measurableSet_Ioc)
      (fun u ↦ indicator_nonneg (fun _ _ ↦ hg_nonneg _) u)
      (fun u ↦ (indicator_le_self' (fun _ _ ↦ hg_nonneg _) u).trans (hg_le _))
  have hint_sum := IntegrableOn.congr_fun (integrableOn_finset_sum_Ioc hint_ind)
    (fun r hr ↦ (hsum_eq r hr).symm) measurableSet_Ioc
  have hstep1 : Real.log (N T y) ≤
      2 + ∫ r in Ioc (0 : ℝ) 1, ∑ k ∈ Finset.range ⌊T - r⌋₊, g (r + k) := by
    have hconst : ∀ c : ℝ, c = ∫ _r in Ioc (0 : ℝ) 1, c := fun c ↦ by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
    rw [hconst (Real.log (N T y)), hconst 2,
      ← integral_add (integrableOn_const measure_Ioc_lt_top.ne) hint_sum]
    exact setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      ((integrableOn_const measure_Ioc_lt_top.ne).add hint_sum) measurableSet_Ioc fun r hr ↦
      hN.log_apply_le_two_add_sum hadd hT hr.1.le hr.2 y
  refine hstep1.trans (add_le_add_right ?_ 2)
  rw [setIntegral_congr_fun measurableSet_Ioc hsum_eq, setIntegral_finset_sum_Ioc hint_ind]
  refine (Finset.sum_le_sum fun k _ ↦
    shifted_unit_indicator_integral_le hg_meas hg_nonneg hg_le T k).trans ?_
  have hsum_adj : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
        ∫ s in Ioc (k : ℝ) ((k : ℝ) + 1), (Ioc (0 : ℝ) T).indicator g s) =
      ∫ s in (0 : ℝ)..(n : ℝ), (Ioc (0 : ℝ) T).indicator g s := by
    intro n
    have hint_all : ∀ a b : ℝ,
        IntervalIntegrable ((Ioc (0 : ℝ) T).indicator g) volume a b := fun a b ↦
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 1))
        (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hg_nonneg _) s)]
          exact (indicator_le_self' (fun _ _ ↦ hg_nonneg _) s).trans (hg_le _))
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_add_adjacent_intervals (hint_all 0 m) (hint_all m (m + 1)),
        Nat.cast_add, Nat.cast_one]
  have hn_le_T : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0
  rw [hsum_adj ⌊T⌋₊, intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    intervalIntegral.integral_of_le hT0,
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      indicator_of_mem (show s ∈ Ioc (0 : ℝ) T from ⟨hs.1, hs.2.trans hn_le_T⟩) g]
  exact setIntegral_mono_set
    (integrableOn_of_meas_bounded_one measure_Ioc_lt_top hg_meas hg_nonneg hg_le)
    (Eventually.of_forall hg_nonneg) (Ioc_subset_Ioc_right hn_le_T).eventuallySubset

/-- On any finite measure space $(Y, \nu)$, if $N_1$ is measurable and $N$ is a cocycle norm
envelope, then $y \mapsto \log N_1(y)$ is Bochner integrable with respect to $\nu$. -/
theorem integrable_log_one [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N)
    (hN1Meas : Measurable (N 1)) :
    Integrable (fun y ↦ Real.log (N 1 y)) ν :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Real.measurable_log.comp hN1Meas).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hN.log_nonneg 1 y)]; exact hN.log_one_le_one y)

/-- Nonnegativity $0 \le \lambda_2(\nu)$ of `cocycleEnvelopeExponent` for any cocycle norm
envelope. -/
theorem cocycleEnvelopeExponent_nonneg [MeasurableSpace Y] {ν : Measure Y}
    {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ} (hN : IsCocycleNormEnvelope φ N) :
    0 ≤ cocycleEnvelopeExponent ν N :=
  integral_nonneg fun y ↦ hN.log_nonneg 1 y

/-- On a probability space $(Y, \nu)$, $\lambda_2(\nu) \le 1$ for every measurable cocycle norm
envelope. -/
theorem cocycleEnvelopeExponent_le_one [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (hN1Meas : Measurable (N 1)) :
    cocycleEnvelopeExponent ν N ≤ 1 :=
  (integral_mono (hN.integrable_log_one hN1Meas) (integrable_const 1)
    hN.log_one_le_one).trans_eq (by simp)

/-- **Strict exponent contraction**: on a probability space $(Y, \nu)$, if $N$ is a cocycle norm
envelope with $N_1$ measurable and $N_1(y) < e$ for $\nu$-almost every $y \in Y$, then
$\lambda_2(\nu) < 1$. -/
theorem cocycleEnvelopeExponent_lt_one [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (hN1Meas : Measurable (N 1))
    (hstrict : ∀ᵐ y ∂ν, N 1 y < Real.exp 1) :
    cocycleEnvelopeExponent ν N < 1 := by
  have hint : Integrable (fun y ↦ Real.log (N 1 y)) ν := hN.integrable_log_one hN1Meas
  have hsub_int : Integrable (fun y ↦ 1 - Real.log (N 1 y)) ν := (integrable_const 1).sub hint
  have hsub_nonneg : 0 ≤ᵐ[ν] fun y ↦ 1 - Real.log (N 1 y) :=
    Eventually.of_forall fun y ↦ sub_nonneg.mpr (hN.log_one_le_one y)
  have hsupp_ae : ∀ᵐ y ∂ν, y ∈ support (fun y ↦ 1 - Real.log (N 1 y)) := by
    filter_upwards [hstrict] with y hy
    rw [mem_support]
    have hlt : Real.log (N 1 y) < 1 :=
      (Real.log_lt_log (hN.pos 1 y) hy).trans_eq (Real.log_exp 1)
    linarith
  have hsupp_pos : 0 < ν (support (fun y ↦ 1 - Real.log (N 1 y))) := by
    rw [show ν (support (fun y ↦ 1 - Real.log (N 1 y))) = 1 from
      (measure_congr (ae_eq_univ.mpr hsupp_ae)).trans measure_univ]
    exact zero_lt_one
  have hpos : 0 < ∫ y, (1 - Real.log (N 1 y)) ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae hsub_nonneg hsub_int).mpr hsupp_pos
  rw [integral_sub (integrable_const 1) hint, integral_const, ← cocycleEnvelopeExponent_def] at hpos
  simp only [probReal_univ, one_smul, sub_pos] at hpos; exact hpos

/-- On a probability space $(Y, \nu)$, a cocycle norm envelope with $N_1$ measurable and
$N_1(y) < e$ $\nu$-almost everywhere satisfies $0 \le \lambda_2(\nu) < 1$. -/
theorem cocycleEnvelopeExponent_nonneg_and_lt_one [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (hN1Meas : Measurable (N 1))
    (hstrict : ∀ᵐ y ∂ν, N 1 y < Real.exp 1) :
    0 ≤ cocycleEnvelopeExponent ν N ∧ cocycleEnvelopeExponent ν N < 1 :=
  ⟨hN.cocycleEnvelopeExponent_nonneg, hN.cocycleEnvelopeExponent_lt_one hN1Meas hstrict⟩

/-- **Almost-everywhere asymptotic upper bound by the envelope exponent**: for an ergodic jointly
measurable probability-preserving semiflow $\phi$ on $(Y, \nu)$ and a cocycle norm envelope $N$
with $N_1$ measurable, $\limsup_{T \to +\infty} T^{-1} \log N_T(y) \le \lambda_2(\nu)$ for
$\nu$-almost every $y \in Y$. -/
theorem ae_limsup_inv_mul_log_le_exponent [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (herg : IsErgodicSemiflow φ ν)
    (h0 : ∀ y, φ 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ t (φ s y))
    (hφMeas : Measurable (Function.uncurry φ))
    (hφPres : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) ν ν)
    (hN1Meas : Measurable (N 1)) :
    ∀ᵐ y ∂ν, Filter.limsup (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) atTop ≤
      cocycleEnvelopeExponent ν N := by
  have hint : Integrable (fun y ↦ Real.log (N 1 y)) ν := hN.integrable_log_one hN1Meas
  filter_upwards [herg.ae_tendsto_flowBirkhoffAverage_integral h0 hadd hφMeas hφPres hint]
    with y hlim
  have h2lim : Tendsto (fun T : ℝ ↦ 2 * T⁻¹ +
      flowBirkhoffAverage φ (fun z ↦ Real.log (N 1 z)) T y) atTop
      (𝓝 (cocycleEnvelopeExponent ν N)) := by
    have hzero : Tendsto (fun T : ℝ ↦ 2 * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
    simpa only [zero_add, cocycleEnvelopeExponent_def] using hzero.add hlim
  have hmeas_orb : Measurable fun s : ℝ ↦ N 1 (φ s y) :=
    hN1Meas.comp (hφMeas.comp (measurable_id.prodMk measurable_const))
  have hle_ev : ∀ᶠ T : ℝ in atTop,
      T⁻¹ * Real.log (N T y) ≤
        2 * T⁻¹ + flowBirkhoffAverage φ (fun z ↦ Real.log (N 1 z)) T y := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hN.log_apply_le_two_add_integral hadd hT hmeas_orb)
      (inv_nonneg.mpr (by linarith))).trans_eq (by ring)
  exact (limsup_le_limsup hle_ev (hN.isCoboundedUnder_inv_mul_log y)
    h2lim.isBoundedUnder_le).trans_eq h2lim.limsup_eq

/-- **Almost-everywhere strict asymptotic contraction**: under the hypotheses of
`ae_limsup_inv_mul_log_le_exponent` plus $N_1(y) < e$ $\nu$-almost everywhere,
$\limsup_{T \to +\infty} T^{-1} \log N_T(y) < 1$ for $\nu$-almost every $y \in Y$. -/
theorem ae_limsup_inv_mul_log_lt_one [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (herg : IsErgodicSemiflow φ ν)
    (h0 : ∀ y, φ 0 y = y)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ t (φ s y))
    (hφMeas : Measurable (Function.uncurry φ))
    (hφPres : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) ν ν)
    (hN1Meas : Measurable (N 1)) (hstrict : ∀ᵐ y ∂ν, N 1 y < Real.exp 1) :
    ∀ᵐ y ∂ν, Filter.limsup (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) atTop < 1 := by
  have hlt := hN.cocycleEnvelopeExponent_lt_one hN1Meas hstrict
  filter_upwards [hN.ae_limsup_inv_mul_log_le_exponent herg h0 hadd hφMeas hφPres hN1Meas]
    with y hy
  exact hy.trans_lt hlt

/-- **Spectral Gap for Submultiplicative Strict-Contraction Cocycle Envelopes**: on a probability
space $(Y, \nu)$ equipped with a jointly measurable, $\nu$-preserving, ergodic flow
$\phi : \mathbb{R} \to Y \to Y$, if $N$ is a norm-bounded submultiplicative cocycle envelope over
$\phi$ such that $(t, y) \mapsto N_t(y)$ is jointly measurable and $N_1(y) < e$ for $\nu$-almost
every $y \in Y$, then $\lambda_2(\nu) = \int_Y \log N_1\,\mathrm{d}\nu \in [0, 1)$, and for
$\nu$-almost every $y \in Y$,
$\limsup_{T \to +\infty} T^{-1} \log N_T(y) \le \lambda_2(\nu) < 1 =
\lim_{T \to +\infty} T^{-1} \log(e^T)$. -/
theorem ae_limsup_inv_mul_log_le_and_lt_one [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {φ : ℝ → Y → Y} {N : ℝ → Y → ℝ}
    (hN : IsCocycleNormEnvelope φ N) (herg : IsErgodicFlow φ ν)
    (h0 : ∀ y, φ 0 y = y) (hadd : ∀ u v y, φ (u + v) y = φ v (φ u y))
    (hφMeas : Measurable (Function.uncurry φ))
    (hφPres : ∀ t : ℝ, MeasurePreserving (φ t) ν ν)
    (hNMeas : Measurable (Function.uncurry N))
    (hstrict : ∀ᵐ y ∂ν, N 1 y < Real.exp 1) :
    (0 ≤ cocycleEnvelopeExponent ν N ∧ cocycleEnvelopeExponent ν N < 1) ∧
      (∀ᵐ y ∂ν,
        Filter.limsup (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) atTop ≤
          cocycleEnvelopeExponent ν N ∧
        Filter.limsup (fun T : ℝ ↦ T⁻¹ * Real.log (N T y)) atTop < 1) ∧
      Tendsto (fun T : ℝ ↦ T⁻¹ * Real.log (Real.exp T)) atTop (𝓝 1) := by
  have hN1Meas : Measurable (N 1) := hNMeas.comp (measurable_const.prodMk measurable_id)
  have herg_semi : IsErgodicSemiflow φ ν := herg.isErgodicSemiflow h0 hadd
  have hbounds := hN.cocycleEnvelopeExponent_nonneg_and_lt_one hN1Meas hstrict
  refine ⟨hbounds, ?_, tendsto_inv_mul_log_exp_atTop⟩
  filter_upwards [hN.ae_limsup_inv_mul_log_le_exponent herg_semi h0
    (fun _ _ _ _ y ↦ hadd _ _ y) hφMeas (fun t _ ↦ hφPres t) hN1Meas] with y hy
  exact ⟨hy, hy.trans_lt hbounds.2⟩

end IsCocycleNormEnvelope

end SpectralGap

/-! ### Non-vacuity and sharpness witnesses on `AddCircle (1 : ℝ)` -/

section CircleWitnesses

/-- Positivity fact `0 < (1 : ℝ)` for the period of `AddCircle (1 : ℝ)`. -/
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Haar `volume` on `AddCircle (1 : ℝ)` is a probability measure. -/
local instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) where
  measure_univ := UnitAddCircle.measure_univ

/-- The unit circle `AddCircle (1 : ℝ)` is nontrivial (`0 ≠ (1 / 2 : ℝ)` modulo `1`). -/
theorem nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨⟨(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun heq ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (eq_comm.mp heq)
  rw [zsmul_one] at hk
  have hk_lt1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk_gt0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  omega

/-- Strict-contraction cocycle norm envelope $N_t(y) = e^{|t| / 2}$ on `AddCircle (1 : ℝ)`. -/
noncomputable def circleStrictContractionEnvelope (t : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  Function.const _ (Real.exp (|t| / 2))

/-- Pointwise evaluation of `Dynamics.circleStrictContractionEnvelope`. -/
@[simp, grind =]
lemma circleStrictContractionEnvelope_apply (t : ℝ) (y : AddCircle (1 : ℝ)) :
    circleStrictContractionEnvelope t y = Real.exp (|t| / 2) := rfl

/-- `circleStrictContractionEnvelope` is a norm-bounded submultiplicative cocycle envelope over
`MeasureTheory.circleTranslationFlow` on the nontrivial carrier `AddCircle (1 : ℝ)`. -/
theorem isCocycleNormEnvelope_circleStrictContractionEnvelope :
    IsCocycleNormEnvelope circleTranslationFlow circleStrictContractionEnvelope := by
  refine ⟨fun _ ↦ by simp, fun u v _ ↦ ?_, fun t _ ↦ ⟨?_, ?_⟩⟩
  · simp only [circleStrictContractionEnvelope_apply, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_add_le u v])
  · exact Real.one_le_exp (div_nonneg (abs_nonneg t) zero_le_two)
  · exact Real.exp_le_exp.mpr (half_le_self (abs_nonneg t))

/-- `circleStrictContractionEnvelope` has envelope exponent $\lambda_2 = 1 / 2 < 1$ with respect
to Haar `volume` on `AddCircle (1 : ℝ)`. -/
@[simp, grind =]
theorem cocycleEnvelopeExponent_circleStrictContractionEnvelope :
    cocycleEnvelopeExponent (volume : Measure (AddCircle (1 : ℝ)))
      circleStrictContractionEnvelope = 1 / 2 := by simp [cocycleEnvelopeExponent]

/-- Almost everywhere on `AddCircle (1 : ℝ)`, the normalized logarithmic growth of
`circleStrictContractionEnvelope` has `limsup ≤ 1 / 2 < 1`. -/
theorem ae_limsup_circleStrictContractionEnvelope_le :
    ∀ᵐ y ∂(volume : Measure (AddCircle (1 : ℝ))),
      Filter.limsup (fun T : ℝ ↦ T⁻¹ * Real.log (circleStrictContractionEnvelope T y)) atTop ≤
        1 / 2 ∧ Filter.limsup
          (fun T : ℝ ↦ T⁻¹ * Real.log (circleStrictContractionEnvelope T y)) atTop < 1 := by
  have hcont : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ p.2 + (p.1 : AddCircle (1 : ℝ))) := by
    fun_prop
  have hmeas_flow := (hcont.congr fun p ↦ (circleTranslationFlow_apply p.1 p.2).symm).measurable
  have hmeas_N : Measurable (Function.uncurry circleStrictContractionEnvelope) :=
    (Real.continuous_exp.comp ((continuous_abs.comp continuous_fst).div_const 2)).measurable
  have hstrict : ∀ᵐ y ∂(volume : Measure (AddCircle (1 : ℝ))),
      circleStrictContractionEnvelope 1 y < Real.exp 1 :=
    Eventually.of_forall fun _ ↦ Real.exp_lt_exp.mpr (by norm_num)
  have hmp : ∀ t : ℝ, MeasurePreserving (circleTranslationFlow t) volume volume := fun t ↦ by
    rw [show circleTranslationFlow t = (· + (t : AddCircle (1 : ℝ))) from
      funext (circleTranslationFlow_apply t)]
    exact measurePreserving_add_right volume (t : AddCircle (1 : ℝ))
  simpa only [cocycleEnvelopeExponent_circleStrictContractionEnvelope] using
    (isCocycleNormEnvelope_circleStrictContractionEnvelope.ae_limsup_inv_mul_log_le_and_lt_one
      (isErgodicFlow_of_isErgodicSemiflow isErgodicSemiflow_circleTranslationFlow)
      circleTranslationFlow_zero circleTranslationFlow_add hmeas_flow hmp hmeas_N hstrict).2.1

/-- Boundary top-rate cocycle norm envelope $N_t(y) = e^{|t|}$ on `AddCircle (1 : ℝ)` showing
necessity of strict time-$1$ contraction $N_1(y) < e$. -/
noncomputable def circleMaxRateEnvelope (t : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  Function.const _ (Real.exp |t|)

/-- Pointwise evaluation of `Dynamics.circleMaxRateEnvelope`. -/
@[simp, grind =]
lemma circleMaxRateEnvelope_apply (t : ℝ) (y : AddCircle (1 : ℝ)) :
    circleMaxRateEnvelope t y = Real.exp |t| := rfl

/-- `circleMaxRateEnvelope` is a valid cocycle norm envelope over `circleTranslationFlow`. -/
theorem isCocycleNormEnvelope_circleMaxRateEnvelope :
    IsCocycleNormEnvelope circleTranslationFlow circleMaxRateEnvelope := by
  refine ⟨fun _ ↦ by simp, fun u v _ ↦ ?_, fun t _ ↦ ⟨Real.one_le_exp (abs_nonneg t), le_rfl⟩⟩
  simp only [circleMaxRateEnvelope_apply, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (abs_add_le u v)

/-- Without strict contraction ($N_1(y) = e$), `circleMaxRateEnvelope` attains the boundary
exponent $\lambda_2 = 1$. -/
@[simp, grind =]
theorem cocycleEnvelopeExponent_circleMaxRateEnvelope :
    cocycleEnvelopeExponent (volume : Measure (AddCircle (1 : ℝ))) circleMaxRateEnvelope = 1 := by
  simp [cocycleEnvelopeExponent]

/-- Non-envelope family $N_t(y) = 0$ on `AddCircle (1 : ℝ)` violating $N_0 = 1$ and $1 \le N$. -/
def circleInvalidZeroEnvelope : ℝ → AddCircle (1 : ℝ) → ℝ := fun _ _ ↦ 0

/-- Pointwise evaluation of `Dynamics.circleInvalidZeroEnvelope`. -/
@[simp, grind =]
lemma circleInvalidZeroEnvelope_apply (t : ℝ) (y : AddCircle (1 : ℝ)) :
    circleInvalidZeroEnvelope t y = 0 := rfl

/-- `circleInvalidZeroEnvelope` is **not** a cocycle norm envelope on `AddCircle (1 : ℝ)`. -/
theorem not_isCocycleNormEnvelope_circleInvalidZeroEnvelope :
    ¬ IsCocycleNormEnvelope circleTranslationFlow circleInvalidZeroEnvelope := fun h ↦ by
  have h0 := h.apply_zero (0 : AddCircle (1 : ℝ)); simp at h0

/-- Positive `[Nontrivial]` witness on `AddCircle (1 : ℝ)` with spectral gap $\lambda_2 < 1$. -/
theorem exists_isCocycleNormEnvelope_strict_gap_addCircle :
    Nontrivial (AddCircle (1 : ℝ)) ∧ ∃ N : ℝ → AddCircle (1 : ℝ) → ℝ,
      IsCocycleNormEnvelope circleTranslationFlow N ∧
      cocycleEnvelopeExponent (volume : Measure (AddCircle (1 : ℝ))) N < 1 :=
  ⟨nontrivial_addCircle_one, circleStrictContractionEnvelope,
    isCocycleNormEnvelope_circleStrictContractionEnvelope, by norm_num⟩

/-- Negative `[Nontrivial]` witness on `AddCircle (1 : ℝ)` over `circleTranslationFlow`. -/
theorem exists_not_isCocycleNormEnvelope_addCircle :
    Nontrivial (AddCircle (1 : ℝ)) ∧ ∃ N : ℝ → AddCircle (1 : ℝ) → ℝ,
      ¬ IsCocycleNormEnvelope circleTranslationFlow N :=
  ⟨nontrivial_addCircle_one, circleInvalidZeroEnvelope,
    not_isCocycleNormEnvelope_circleInvalidZeroEnvelope⟩

/-- Negative `[Nontrivial]` witness for `IsErgodicFlow`: the stationary flow `(t, y) ↦ y` on
`AddCircle (1 : ℝ)` preserves every Borel set and fails ergodicity on any open neighborhood
separated from a distinct point by `t2_separation`. -/
theorem not_isErgodicFlow_stationary_addCircle :
    ¬ IsErgodicFlow (fun _ : ℝ ↦ (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)))
      (volume : Measure (AddCircle (1 : ℝ))) := by
  intro herg
  obtain ⟨x, y, hxy⟩ := nontrivial_addCircle_one.exists_pair_ne
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
  rcases herg hU.measurableSet (fun _ ↦ rfl) with h0 | h0c
  · exact (hU.measure_pos (volume : Measure (AddCircle (1 : ℝ))) ⟨x, hxU⟩).ne' h0
  · have hVpos : 0 < (volume : Measure (AddCircle (1 : ℝ))) V :=
      hV.measure_pos (volume : Measure (AddCircle (1 : ℝ))) ⟨y, hyV⟩
    exact hVpos.ne' (measure_mono_null hdisj.subset_compl_left h0c)

/-- Positive and negative `[Nontrivial]` witnesses for `IsErgodicFlow` on `AddCircle (1 : ℝ)`. -/
theorem exists_isErgodicFlow_and_not_addCircle :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      IsErgodicFlow circleTranslationFlow (volume : Measure (AddCircle (1 : ℝ))) ∧
      ¬ IsErgodicFlow (fun _ : ℝ ↦ (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)))
        (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨nontrivial_addCircle_one,
    isErgodicFlow_of_isErgodicSemiflow isErgodicSemiflow_circleTranslationFlow,
    not_isErgodicFlow_stationary_addCircle⟩

end CircleWitnesses

end Dynamics
