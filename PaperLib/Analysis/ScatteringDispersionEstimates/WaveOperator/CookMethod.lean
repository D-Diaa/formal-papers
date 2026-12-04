module

public import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.Defs
public import TauCeti.Analysis.Semigroups.Group.Unitary

import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.Scattering

/-!
# Cook's Method, Dispersive Remainder Bounds, and Wave-Convergence Witnesses

This module establishes Cook's method for Møller wave operators on Banach and Hilbert spaces
together with concrete positive and negative witnesses on $\mathbb{C}$.

When the wave comparison orbit $s \mapsto U(-s) U_0(s) x$ has a Bochner-integrable derivative $g$
on $(T, +\infty)$, the forward Møller wave limit exists
(`hasWaveLimitAtTop_of_hasDerivAt_integrableOn`) with exact improper-integral remainder
(`waveLimitAtTop_sub_waveComparison_eq_integral_Ioi`) and quantitative $O(t^{-(\sigma - 1)})$ decay
under algebraic dispersive bounds $\lVert g(s) \rVert \le C s^{-\sigma}$ ($\sigma > 1$). When $U$
is unitary, these estimates transfer directly to forward orbit tracking
$\lVert U(t) \Omega_+(U, U_0) x - U_0(t) x \rVert$. Finally, the identity group `idGroup` and
phase-rotation group `unitPhaseGroup` on $\mathbb{C}$ witness both positive convergence and
phase-oscillation obstructions at $\pm\infty$.

## Main declarations

- `StronglyContinuousGroup.hasWaveLimitAtTop_of_hasDerivAt_integrableOn`,
  `StronglyContinuousGroup.waveLimitAtTop_sub_waveComparison_eq_integral_Ioi`,
  `StronglyContinuousGroup.norm_waveLimitAtTop_sub_waveComparison_le_integral_Ioi`,
  `StronglyContinuousGroup.hasWaveLimitAtTop_of_hasDerivAt_norm_le_rpow`,
  `StronglyContinuousGroup.norm_waveLimitAtTop_sub_waveComparison_le_of_hasDerivAt_norm_le_rpow`:
  Cook's method and quantitative $O(t^{-(\sigma - 1)})$ dispersive remainder bounds on Banach
  spaces.
- `StronglyContinuousGroup.norm_group_waveLimitAtTop_sub_le_integral_Ioi`,
  `StronglyContinuousGroup.norm_group_waveLimitAtTop_sub_le_of_hasDerivAt_norm_le_rpow`: unitary
  forward orbit tracking tail bounds.
- `StronglyContinuousGroup.idGroup`, `StronglyContinuousGroup.isUnitary_idGroup`,
  `StronglyContinuousGroup.unitPhaseGroup`, `StronglyContinuousGroup.isUnitary_unitPhaseGroup`,
  `StronglyContinuousGroup.hasWaveLimitAtTop_unitPhaseGroup_self`,
  `StronglyContinuousGroup.not_hasWaveLimitAtTop_unitPhaseGroup_idGroup`,
  `StronglyContinuousGroup.not_hasWaveLimitAtBot_unitPhaseGroup_idGroup`: concrete unitary groups
  on $\mathbb{C}$ providing positive and negative witnesses for Møller wave convergence.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Cook's method and quantitative dispersive remainder bounds -/

private lemma integrableOn_of_norm_le_rpow {X : Type*} [NormedAddCommGroup X]
    {T σ C : ℝ} (hT : 0 < T) (hσ : 1 < σ) (hC : 0 ≤ C) {g : ℝ → X}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi T)))
    (hg_bound : ∀ s ∈ Set.Ioi T, ‖g s‖ ≤ C * s ^ (-σ)) :
    IntegrableOn g (Set.Ioi T) volume := by
  refine Integrable.mono ((integrableOn_Ioi_rpow_of_lt (neg_lt_neg hσ) hT).const_mul C) hg_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (hT.trans hs).le _))]
  exact hg_bound s hs

section CookMethod

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Cook's method**: on a complete real normed space, if the wave comparison orbit
$s \mapsto U(-s) U_0(s) x$ has a Bochner-integrable derivative $g$ on $(T, +\infty)$, then the
forward Møller wave limit of $x$ exists. -/
theorem hasWaveLimitAtTop_of_hasDerivAt_integrableOn
    {U U₀ : StronglyContinuousGroup X} {x : X} {T : ℝ} {g : ℝ → X}
    (hderiv : ∀ t ∈ Set.Ioi T, HasDerivAt (fun s ↦ waveComparison U U₀ s x) (g t) t)
    (hg : IntegrableOn g (Set.Ioi T) volume) : HasWaveLimitAtTop U U₀ x :=
  ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hg⟩

/-- Integral remainder representation for Cook's method: for every $t > T$,
$\Omega_+(U, U_0) x - W(t) x = \int_t^{+\infty} g(s)\,ds$. -/
theorem waveLimitAtTop_sub_waveComparison_eq_integral_Ioi
    {U U₀ : StronglyContinuousGroup X} {x : X} {T t : ℝ} {g : ℝ → X}
    (hderiv : ∀ s ∈ Set.Ioi T, HasDerivAt (fun r ↦ waveComparison U U₀ r x) (g s) s)
    (hg : IntegrableOn g (Set.Ioi T) volume) (ht : T < t) :
    waveLimitAtTop U U₀ x - waveComparison U U₀ t x = ∫ s in Set.Ioi t, g s :=
  (integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs ↦ hderiv s (ht.trans_le hs))
    (hg.mono_set (Set.Ioi_subset_Ioi ht.le))
    (hasWaveLimitAtTop_of_hasDerivAt_integrableOn hderiv hg).tendsto).symm

/-- Norm tail estimate for Cook's method: for every $t > T$,
$\lVert \Omega_+(U, U_0) x - W(t) x \rVert \le \int_t^{+\infty} \lVert g(s) \rVert\,ds$. -/
theorem norm_waveLimitAtTop_sub_waveComparison_le_integral_Ioi
    {U U₀ : StronglyContinuousGroup X} {x : X} {T t : ℝ} {g : ℝ → X}
    (hderiv : ∀ s ∈ Set.Ioi T, HasDerivAt (fun r ↦ waveComparison U U₀ r x) (g s) s)
    (hg : IntegrableOn g (Set.Ioi T) volume) (ht : T < t) :
    ‖waveLimitAtTop U U₀ x - waveComparison U U₀ t x‖ ≤ ∫ s in Set.Ioi t, ‖g s‖ := by
  rw [waveLimitAtTop_sub_waveComparison_eq_integral_Ioi hderiv hg ht]
  exact norm_integral_le_integral_norm g

/-- **Cook's method under dispersive power-law decay**: if $T > 0$, $\sigma > 1$, $C \ge 0$, and
the derivative $g$ of $s \mapsto U(-s) U_0(s) x$ satisfies $\lVert g(s) \rVert \le C s^{-\sigma}$
for all $s > T$, then $x$ has a forward Møller wave limit. -/
theorem hasWaveLimitAtTop_of_hasDerivAt_norm_le_rpow
    {U U₀ : StronglyContinuousGroup X} {x : X} {T σ C : ℝ}
    (hT : 0 < T) (hσ : 1 < σ) (hC : 0 ≤ C) {g : ℝ → X}
    (hderiv : ∀ t ∈ Set.Ioi T, HasDerivAt (fun s ↦ waveComparison U U₀ s x) (g t) t)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi T)))
    (hg_bound : ∀ s ∈ Set.Ioi T, ‖g s‖ ≤ C * s ^ (-σ)) : HasWaveLimitAtTop U U₀ x :=
  hasWaveLimitAtTop_of_hasDerivAt_integrableOn hderiv
    (integrableOn_of_norm_le_rpow hT hσ hC hg_meas hg_bound)

/-- **Quantitative dispersive convergence rate for Cook's method**: under $\lVert g(s) \rVert \le
C s^{-\sigma}$ on $(T, +\infty)$ with $T > 0$, $\sigma > 1$, and $C \ge 0$, every $t > T$ satisfies
$\lVert \Omega_+(U, U_0) x - W(t) x \rVert \le C / ((\sigma - 1) t^{\sigma - 1})$. -/
theorem norm_waveLimitAtTop_sub_waveComparison_le_of_hasDerivAt_norm_le_rpow
    {U U₀ : StronglyContinuousGroup X} {x : X} {T σ C t : ℝ}
    (hT : 0 < T) (hσ : 1 < σ) (hC : 0 ≤ C) {g : ℝ → X}
    (hderiv : ∀ s ∈ Set.Ioi T, HasDerivAt (fun r ↦ waveComparison U U₀ r x) (g s) s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi T)))
    (hg_bound : ∀ s ∈ Set.Ioi T, ‖g s‖ ≤ C * s ^ (-σ)) (ht : T < t) :
    ‖waveLimitAtTop U U₀ x - waveComparison U U₀ t x‖ ≤ C / ((σ - 1) * t ^ (σ - 1)) := by
  have hg_int := integrableOn_of_norm_le_rpow hT hσ hC hg_meas hg_bound
  have hneg : -σ < -1 := neg_lt_neg hσ
  have ht_pos : 0 < t := hT.trans ht
  calc ‖waveLimitAtTop U U₀ x - waveComparison U U₀ t x‖
      ≤ ∫ s in Set.Ioi t, ‖g s‖ :=
        norm_waveLimitAtTop_sub_waveComparison_le_integral_Ioi hderiv hg_int ht
    _ ≤ ∫ s in Set.Ioi t, C * s ^ (-σ) :=
        setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi ht.le)).norm
          ((integrableOn_Ioi_rpow_of_lt hneg ht_pos).const_mul C) measurableSet_Ioi
          (fun s hs ↦ hg_bound s (ht.trans hs))
    _ = C / ((σ - 1) * t ^ (σ - 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hneg ht_pos,
          show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq, Real.rpow_neg ht_pos.le,
          div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (σ - 1)⁻¹]

end CookMethod

section UnitaryCookMethod

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Forward orbit tracking tail bound for Cook's method when $U$ is unitary: for every $t > T$,
$\lVert U(t) \Omega_+(U, U_0) x - U_0(t) x \rVert \le \int_t^{+\infty} \lVert g(s) \rVert\,ds$. -/
theorem norm_group_waveLimitAtTop_sub_le_integral_Ioi
    {U U₀ : StronglyContinuousGroup H} (hU : U.IsUnitary) {x : H} {T t : ℝ} {g : ℝ → H}
    (hderiv : ∀ s ∈ Set.Ioi T, HasDerivAt (fun r ↦ waveComparison U U₀ r x) (g s) s)
    (hg : IntegrableOn g (Set.Ioi T) volume) (ht : T < t) :
    ‖U t (waveLimitAtTop U U₀ x) - U₀ t x‖ ≤ ∫ s in Set.Ioi t, ‖g s‖ := by
  rw [norm_group_sub_eq_norm_sub_waveComparison hU]
  exact norm_waveLimitAtTop_sub_waveComparison_le_integral_Ioi hderiv hg ht

/-- Quantitative forward orbit tracking rate for Cook's method when $U$ is unitary: under
$\lVert g(s) \rVert \le C s^{-\sigma}$ on $(T, +\infty)$, every $t > T$ satisfies
$\lVert U(t) \Omega_+(U, U_0) x - U_0(t) x \rVert \le C / ((\sigma - 1) t^{\sigma - 1})$. -/
theorem norm_group_waveLimitAtTop_sub_le_of_hasDerivAt_norm_le_rpow
    {U U₀ : StronglyContinuousGroup H} (hU : U.IsUnitary) {x : H} {T σ C t : ℝ}
    (hT : 0 < T) (hσ : 1 < σ) (hC : 0 ≤ C) {g : ℝ → H}
    (hderiv : ∀ s ∈ Set.Ioi T, HasDerivAt (fun r ↦ waveComparison U U₀ r x) (g s) s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi T)))
    (hg_bound : ∀ s ∈ Set.Ioi T, ‖g s‖ ≤ C * s ^ (-σ)) (ht : T < t) :
    ‖U t (waveLimitAtTop U U₀ x) - U₀ t x‖ ≤ C / ((σ - 1) * t ^ (σ - 1)) := by
  rw [norm_group_sub_eq_norm_sub_waveComparison hU]
  exact norm_waveLimitAtTop_sub_waveComparison_le_of_hasDerivAt_norm_le_rpow
    hT hσ hC hderiv hg_meas hg_bound ht

end UnitaryCookMethod

/-! ### Domain-authentic positive and negative witnesses on $\mathbb{C}$ -/

section Witnesses

/-- The trivial strongly continuous one-parameter group $t \mapsto \mathrm{id}_X$ on any real
normed space $X$. -/
def idGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    StronglyContinuousGroup X where
  toFun _ := ContinuousLinearMap.id ℝ X
  map_zero' := rfl
  map_add' _ _ := by ext; rfl
  continuousAt_zero' _ := continuousAt_const

/-- Evaluation of `idGroup X` at time $t$: `idGroup X t` is the identity operator on $X$. -/
@[simp, grind =]
theorem idGroup_apply (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) :
    idGroup X t = ContinuousLinearMap.id ℝ X := rfl

/-- Time reversal leaves `idGroup X` unchanged. -/
@[simp]
theorem idGroup_reflect (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (idGroup X).reflect = idGroup X := by ext t x; simp

/-- The identity one-parameter group on any complex inner product space is unitary. -/
theorem isUnitary_idGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (idGroup H).IsUnitary := IsUnitary.intro fun _ _ _ ↦ rfl

/-- The unitary phase-rotation strongly continuous group $t \mapsto (z \mapsto e^{i t} z)$ on the
nontrivial complex Hilbert space $\mathbb{C}$. -/
noncomputable def unitPhaseGroup : StronglyContinuousGroup ℂ where
  toFun t := (Complex.exp ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  map_zero' := by ext z; simp
  map_add' s t := by ext z; simp [add_mul, Complex.exp_add, mul_assoc]
  continuousAt_zero' z :=
    (show Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * z by fun_prop).continuousAt

/-- Operator formula for `unitPhaseGroup` at time $t$ as a real-linear map on $\mathbb{C}$. -/
theorem unitPhaseGroup_apply (t : ℝ) :
    unitPhaseGroup t =
      (Complex.exp ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := rfl

/-- Pointwise action of `unitPhaseGroup` on $z \in \mathbb{C}$:
`unitPhaseGroup t z = Complex.exp (t * I) * z`. -/
@[simp, grind =]
theorem unitPhaseGroup_apply_apply (t : ℝ) (z : ℂ) :
    unitPhaseGroup t z = Complex.exp ((t : ℂ) * Complex.I) * z := rfl

/-- `unitPhaseGroup` is a unitary strongly continuous group on $\mathbb{C}$. -/
theorem isUnitary_unitPhaseGroup : unitPhaseGroup.IsUnitary :=
  IsUnitary.intro fun t x y ↦ by
    change ⟪Complex.exp ((t : ℂ) * Complex.I) • x, Complex.exp ((t : ℂ) * Complex.I) • y⟫_ℂ =
      ⟪x, y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul,
      Complex.norm_exp_ofReal_mul_I]
    simp

/-- Positive non-vacuity witness on the nontrivial complex Hilbert space $\mathbb{C}$: the nonzero
vector $1 \in \mathbb{C}$ has a forward Møller wave limit for `(unitPhaseGroup, unitPhaseGroup)`. -/
theorem hasWaveLimitAtTop_unitPhaseGroup_self :
    HasWaveLimitAtTop unitPhaseGroup unitPhaseGroup (1 : ℂ) :=
  hasWaveLimitAtTop_self unitPhaseGroup 1

private lemma not_exists_tendsto_exp_mul_I_atTop (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ¬ ∃ w : ℂ, Tendsto (fun t : ℝ ↦ Complex.exp (((ε * t : ℝ) : ℂ) * Complex.I)) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  have ha_top : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h2pi tendsto_natCast_atTop_atTop
  have hb_top : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ) + Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right atTop Real.pi ha_top
  have ha_eq (n : ℕ) : Complex.exp (((ε * (2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
    rcases hε with rfl | rfl
    · rw [show (((1 * (2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    · rw [show (((-1 * (2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
        -((n : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
        Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  have hb_eq (n : ℕ) :
      Complex.exp (((ε * (2 * Real.pi * (n : ℝ) + Real.pi) : ℝ) : ℂ) * Complex.I) = -1 := by
    rcases hε with rfl | rfl
    · rw [show (((1 * (2 * Real.pi * (n : ℝ) + Real.pi) : ℝ) : ℂ) * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]
    · rw [show (((-1 * (2 * Real.pi * (n : ℝ) + Real.pi) : ℝ) : ℂ) * Complex.I) =
        -((n : ℂ) * (2 * Real.pi * Complex.I)) + -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
        one_pow, inv_one, one_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h1 : (1 : ℂ) = -1 :=
    (tendsto_nhds_unique ((hw.comp ha_top).congr ha_eq) tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique ((hw.comp hb_top).congr hb_eq) tendsto_const_nhds)
  norm_num at h1

/-- Negative non-tautology witness on the nontrivial complex Hilbert space $\mathbb{C}$: a pure
nonzero energy shift prevents Møller wave convergence for `(unitPhaseGroup, idGroup ℂ)` at
$1 \in \mathbb{C}$ as $t \to +\infty$, since $e^{-i t}$ oscillates along $2\pi n$ and
$2\pi n + \pi$. -/
theorem not_hasWaveLimitAtTop_unitPhaseGroup_idGroup :
    ¬ HasWaveLimitAtTop unitPhaseGroup (idGroup ℂ) (1 : ℂ) := fun ⟨w, hw⟩ ↦
  not_exists_tendsto_exp_mul_I_atTop (-1) (Or.inr rfl) ⟨w, hw.congr fun t ↦ by simp⟩

/-- Negative non-tautology witness at $-\infty$: `(unitPhaseGroup, idGroup ℂ)` also fails to have a
backward Møller wave limit at $1 \in \mathbb{C}$. -/
theorem not_hasWaveLimitAtBot_unitPhaseGroup_idGroup :
    ¬ HasWaveLimitAtBot unitPhaseGroup (idGroup ℂ) (1 : ℂ) := by
  rw [hasWaveLimitAtBot_iff_reflect]
  exact fun ⟨w, hw⟩ ↦
    not_exists_tendsto_exp_mul_I_atTop 1 (Or.inl rfl) ⟨w, hw.congr fun t ↦ by simp⟩

end Witnesses

end TauCeti.Semigroups.StronglyContinuousGroup

end
