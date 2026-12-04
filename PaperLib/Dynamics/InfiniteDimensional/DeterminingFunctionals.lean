module

public import PaperLib.Analysis.PDE.EvolutionBackwardUniqueness
public import PaperLib.Analysis.Spectral.HilbertScale
public import PaperLib.Dynamics.InfiniteDimensional.CompletenessDefect
public import PaperLib.Dynamics.InfiniteDimensional.DeterminingModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.UniformGronwall
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotically Determining Functionals and Chueshov's Completeness-Defect Criterion

In the asymptotic theory of dissipative infinite-dimensional dynamical systems (I. D. Chueshov,
*Uspekhi Mat. Nauk* 53 (1998), no. 4(322), 77–124), a finite family of continuous linear
functionals $(\ell_i)_{i \in \iota}$ on a stronger space $V \hookrightarrow H$ is called
*asymptotically $(V, H, \mathcal{W})$-determining* if vanishing of the sliding unit-interval
mean-square discrepancies
$$
  \lim_{t \to +\infty} \int_t^{t + 1} |\ell_i(u(\tau)) - \ell_i(v(\tau))|^2 \, \mathrm{d}\tau = 0
  \qquad (\forall i \in \iota)
$$
for two trajectories $u, v \in \mathcal{W}$ forces $\lim_{t \to +\infty} \|\iota_{VH}(u(t)) -
\iota_{VH}(v(t))\|_H = 0$.

When $V = \mathbb{H}^{1/2}$ and $V^{-\gamma} = \mathbb{H}^{-\gamma}$ ($0 \le \gamma < 1/2$) are
fractional Hilbert scales associated to a Hilbert basis with positive spectral weights,
combining spectral interpolation
$$
  \|w\|_{\mathbb{H}^\gamma} \le \|w\|_{\mathbb{H}^{1/2}}^{2\gamma}\,\|w\|_H^{1 - 2\gamma}
$$
with weighted Young's inequality and Chebotarev's projection inequality yields Chueshov's
sharp threshold criterion: whenever the completeness defect $\delta_L(\iota_{VH}, (\ell_i))$ is
strictly smaller than
$$
  \varepsilon_*(\gamma, M) =
  \sqrt{\frac{1 + 2\gamma}{1 - 2\gamma}}\,\bigl((1 + 2\gamma) M\bigr)^{1 / (2\gamma - 1)},
$$
the finite family $(\ell_i)_{i \in \iota}$ is asymptotically determining for all trajectories
eventually entering the ball of radius $R$ on which the nonlinearity $B : \mathbb{H}^{1/2} \to
\mathbb{H}^{-\gamma}$ has Lipschitz constant $M$.

## Main declarations

- `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_def`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_iff`,
  `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals.tendsto_norm_sub_zero`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_empty`,
  `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals.mono`,
  `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals.of_comp`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_comp_equiv_iff`,
  `Dynamics.Semigroup.isDeterminingFunctionalFamily_of_isAsymptoticallyDeterminingFunctionals`.
- `Dynamics.Semigroup.chueshovCompletenessThreshold`,
  `Dynamics.Semigroup.chueshovCompletenessThreshold_def`,
  `Dynamics.Semigroup.chueshovCompletenessThreshold_pos`,
  `Dynamics.Semigroup.chueshovCompletenessThreshold_inv_sq`,
  `Dynamics.Semigroup.two_mul_mul_rpow_le_sq_add_inv_sq_mul_sq`.
- `HilbertBasis.hilbertScaleNorm_rpow_le`,
  `HilbertBasis.abs_inner_val_le_norm_mul_hilbertScaleNorm`,
  `HilbertBasis.inner_val_le_norm_mul_hilbertScaleNorm`,
  `HilbertBasis.HilbertScale.toAmbientCLM`,
  `HilbertBasis.HilbertScale.toAmbientCLM_apply`.
- `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_of_hilbertScale`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_of_hilbertScale_strong`.
- `Dynamics.Semigroup.stdL2Eigval`,
  `Dynamics.Semigroup.stdL2Eigval_pos`,
  `Dynamics.Semigroup.one_le_stdL2Eigval`,
  `Dynamics.Semigroup.stdL2ExpContractTraj`,
  `Dynamics.Semigroup.stdL2ModeZeroCLM`,
  `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_stdL2_firstMode`,
  `Dynamics.Semigroup.exists_not_isAsymptoticallyDeterminingFunctionals`,
  `Dynamics.Semigroup.not_isAsymptoticallyDeterminingFunctionals_at_threshold`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Spectral Interpolation and Duality on Fractional Hilbert Scales -/

namespace HilbertBasis

section SpectralInterpolation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Spectral interpolation inequality** on a fractional Hilbert scale: for $0 \le \gamma \le 1/2$,
strictly positive spectral weights, and $w \in \mathbb{H}^{1/2}$,
$$
  \|w\|_{\mathbb{H}^\gamma} \le \|w\|_{\mathbb{H}^{1/2}}^{2\gamma}\,\|w\|_H^{1 - 2\gamma}.
$$ -/
theorem hilbertScaleNorm_rpow_le (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    {w : H} (hw : b.MemHilbertScale eigval (1 / 2) w) :
    b.hilbertScaleNorm eigval γ w ≤
      (b.hilbertScaleNorm eigval (1 / 2) w) ^ (2 * γ) * ‖w‖ ^ (1 - 2 * γ) := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp [b.hilbertScaleNorm_zero_exp eigval w]
  rcases eq_or_lt_of_le hγ with rfl | hγ_lt
  · simp
  let p : ℝ := 1 / (2 * γ)
  let q : ℝ := 1 / (1 - 2 * γ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by
    have : 0 < 1 - 2 * γ := by linarith
    positivity
  have hpq : Real.HolderConjugate p q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    dsimp only [p, q]
    simp only [one_div, inv_inv]
    ring
  let f : ι → ℝ := fun i ↦
    ((eigval i) ^ (2 * (1 / 2 : ℝ)) * (b.repr w i) ^ 2) ^ (2 * γ)
  let g : ι → ℝ := fun i ↦ ((b.repr w i) ^ 2) ^ (1 - 2 * γ)
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _)) _
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hfp_eq : (fun i ↦ f i ^ p) =
      fun i ↦ (eigval i) ^ (2 * (1 / 2 : ℝ)) * (b.repr w i) ^ 2 := by
    ext i
    dsimp only [f]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _))]
    have hexp : 2 * γ * p = 1 := by
      dsimp only [p]
      field_simp [hγ_pos.ne']
    rw [hexp, Real.rpow_one]
  have hgq_eq : (fun i ↦ g i ^ q) = fun i ↦ (b.repr w i) ^ 2 := by
    ext i
    dsimp only [g]
    rw [← Real.rpow_mul (sq_nonneg _)]
    have hexp : (1 - 2 * γ) * q = 1 := by
      dsimp only [q]
      have hne : 1 - 2 * γ ≠ 0 := by linarith
      field_simp [hne]
    rw [hexp, Real.rpow_one]
  have hf_sum : Summable fun i ↦ f i ^ p := by
    rw [hfp_eq]
    exact hw
  have hg_sum : Summable fun i ↦ g i ^ q := by
    rw [hgq_eq]
    have h0 := b.memHilbertScale_zero_exp eigval w
    rw [memHilbertScale_def] at h0
    simpa using h0
  have hfg_eq : (fun i ↦ f i * g i) = fun i ↦ (eigval i) ^ (2 * γ) * (b.repr w i) ^ 2 := by
    ext i
    dsimp only [f, g]
    have h1 : (eigval i) ^ (2 * (1 / 2 : ℝ)) = eigval i := by
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [h1, Real.mul_rpow (heig i).le (sq_nonneg _), mul_assoc,
      ← Real.rpow_add_of_nonneg (sq_nonneg _)]
    · have hexp : 2 * γ + (1 - 2 * γ) = 1 := by ring
      rw [hexp, Real.rpow_one]
    · linarith
    · linarith
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf_nn hg_nn hf_sum hg_sum
  rw [hfg_eq, hfp_eq, hgq_eq] at hholder
  have hp_inv : 1 / p = 2 * γ := by simp [p]
  have hq_inv : 1 / q = 1 - 2 * γ := by simp [q]
  rw [hp_inv, hq_inv] at hholder
  have hhalf_sq :
      (∑' i, (eigval i) ^ (2 * (1 / 2 : ℝ)) * (b.repr w i) ^ 2) =
        (b.hilbertScaleNorm eigval (1 / 2) w) ^ 2 :=
    (b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) (1 / 2) w).symm
  have hzero_sq : (∑' i, (b.repr w i) ^ 2) = ‖w‖ ^ 2 := by
    have h0 := b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) 0 w
    simpa [b.hilbertScaleNorm_zero_exp eigval w] using h0.symm
  rw [hhalf_sq, hzero_sq] at hholder
  have hsqrt := Real.sqrt_le_sqrt hholder
  rw [← hilbertScaleNorm_def,
    Real.sqrt_mul (Real.rpow_nonneg (sq_nonneg _) _)] at hsqrt
  have hsqrt_rpow : ∀ {a r : ℝ}, 0 ≤ a → Real.sqrt ((a ^ 2) ^ r) = a ^ r := by
    intro a r ha
    have heq : (a ^ 2) ^ r = (a ^ r) ^ 2 := by
      rw [← Real.rpow_two a, ← Real.rpow_two (a ^ r),
        ← Real.rpow_mul ha, ← Real.rpow_mul ha, mul_comm (2 : ℝ) r]
    rw [heq, Real.sqrt_sq (Real.rpow_nonneg ha r)]
  rwa [hsqrt_rpow (b.hilbertScaleNorm_nonneg eigval (1 / 2) w),
    hsqrt_rpow (norm_nonneg w)] at hsqrt

/-- **Fractional Hilbert-scale Cauchy–Schwarz duality bound**: for any $p \in \mathbb{R}$,
$f \in \mathbb{H}^{-p}$, and $v \in \mathbb{H}^p$,
$$
  |\langle f, v \rangle_H| \le \|f\|_{\mathbb{H}^{-p}}\,\|v\|_{\mathbb{H}^p}.
$$ -/
theorem abs_inner_val_le_norm_mul_hilbertScaleNorm (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (p : ℝ) (f : HilbertScale b eigval heig (-p))
    {v : H} (hv : b.MemHilbertScale eigval p v) :
    |⟪f.val, v⟫| ≤ ‖f‖ * b.hilbertScaleNorm eigval p v := by
  let a : ι → ℝ := fun i ↦ (eigval i) ^ (-p) * |b.repr f.val i|
  let c : ι → ℝ := fun i ↦ (eigval i) ^ p * |b.repr v i|
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg (Real.rpow_nonneg (heig i).le _) (abs_nonneg _)
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (Real.rpow_nonneg (heig i).le _) (abs_nonneg _)
  have ha_sq : (fun i ↦ a i ^ 2) = fun i ↦ (eigval i) ^ (2 * (-p)) * (b.repr f.val i) ^ 2 := by
    ext i
    dsimp only [a]
    rw [mul_pow, sq_abs, ← Real.rpow_two ((eigval i) ^ (-p)), ← Real.rpow_mul (heig i).le]
    ring_nf
  have hc_sq : (fun i ↦ c i ^ 2) = fun i ↦ (eigval i) ^ (2 * p) * (b.repr v i) ^ 2 := by
    ext i
    dsimp only [c]
    rw [mul_pow, sq_abs, ← Real.rpow_two ((eigval i) ^ p), ← Real.rpow_mul (heig i).le]
    ring_nf
  have ha_sum : Summable fun i ↦ a i ^ (2 : ℝ) := by
    simp only [Real.rpow_two, ha_sq]
    exact f.mem
  have hc_sum : Summable fun i ↦ c i ^ (2 : ℝ) := by
    simp only [Real.rpow_two, hc_sq]
    exact hv
  have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two ha_nn hc_nn ha_sum hc_sum
  have hterm_eq : (fun i ↦ a i * c i) = fun i ↦ |b.repr f.val i * b.repr v i| := by
    ext i
    dsimp only [a, c]
    rw [abs_mul, mul_mul_mul_comm, ← Real.rpow_add (heig i), neg_add_cancel, Real.rpow_zero,
      one_mul]
  have hinner_eq : ⟪f.val, v⟫ = ∑' i, b.repr f.val i * b.repr v i := by
    rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
    congr 1; ext i
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have habs_le_tsum : |⟪f.val, v⟫| ≤ ∑' i, a i * c i := by
    rw [hinner_eq, hterm_eq, ← Real.norm_eq_abs]
    have hsum_abs : Summable fun i ↦ ‖b.repr f.val i * b.repr v i‖ := by
      simp only [Real.norm_eq_abs]
      rw [← hterm_eq]
      exact hholder.1
    exact norm_tsum_le_tsum_norm hsum_abs
  have ha_sq_sum : ∑' i, a i ^ (2 : ℝ) = ‖f‖ ^ 2 := by
    simp only [Real.rpow_two, ha_sq]
    rw [← b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) (-p) f.val,
      ← HilbertScale.norm_eq_hilbertScaleNorm]
  have hc_sq_sum : ∑' i, c i ^ (2 : ℝ) = (b.hilbertScaleNorm eigval p v) ^ 2 := by
    simp only [Real.rpow_two, hc_sq]
    rw [← b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) p v]
  calc
    |⟪f.val, v⟫| ≤ ∑' i, a i * c i := habs_le_tsum
    _ ≤ (∑' i, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' i, c i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hholder.2
    _ = (‖f‖ ^ 2) ^ (1 / 2 : ℝ) * ((b.hilbertScaleNorm eigval p v) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ha_sq_sum, hc_sq_sum]
    _ = ‖f‖ * b.hilbertScaleNorm eigval p v := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (norm_nonneg f),
            Real.sqrt_sq (b.hilbertScaleNorm_nonneg eigval p v)]

/-- Signed corollary of `HilbertBasis.abs_inner_val_le_norm_mul_hilbertScaleNorm`. -/
theorem inner_val_le_norm_mul_hilbertScaleNorm (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (p : ℝ) (f : HilbertScale b eigval heig (-p))
    {v : H} (hv : b.MemHilbertScale eigval p v) :
    ⟪f.val, v⟫ ≤ ‖f‖ * b.hilbertScaleNorm eigval p v :=
  (le_abs_self _).trans (b.abs_inner_val_le_norm_mul_hilbertScaleNorm eigval heig p f hv)

/-- Canonical continuous linear embedding `HilbertScale b eigval heig p →L[ℝ] H` for `p ≥ 0` and
uniformly positive spectral weights `c ≤ eigval i` (`c > 0`). -/
noncomputable def HilbertScale.toAmbientCLM (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) :
    HilbertScale b eigval heig p →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := HilbertScale.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (c ^ (-p))
    fun u ↦ by
      rw [HilbertScale.norm_eq_hilbertScaleNorm]
      exact b.norm_le_mul_hilbertScaleNorm hc hlow hp u.mem

@[simp]
theorem HilbertScale.toAmbientCLM_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hp : 0 ≤ p) (u : HilbertScale b eigval heig p) :
    HilbertScale.toAmbientCLM b eigval heig hc hlow hp u = u.val :=
  rfl

end SpectralInterpolation

end HilbertBasis

/-! ### 2. Asymptotically Determining Functionals and Chueshov's Threshold -/

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

section AsymptoticallyDetermining

variable {V H ι κ : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A family $(\ell_i)_{i \in \iota}$ of continuous linear functionals on $V$ is
**asymptotically $(V, H, \mathcal{W})$-determining** relative to $\iota_{VH} : V \to_L H$
(Chueshov, 1998, Definition 2.1) if for every pair of trajectories $u, v \in \mathcal{W}$,
$$
  \Bigl(\forall i \in \iota,\;
    \lim_{t \to +\infty} \int_t^{t + 1} |\ell_i(u(\tau)) - \ell_i(v(\tau))|^2 \, \mathrm{d}\tau
      = 0\Bigr)
  \implies
  \lim_{t \to +\infty} \|\iota_{VH}(u(t)) - \iota_{VH}(v(t))\|_H = 0.
$$ -/
def IsAsymptoticallyDeterminingFunctionals (ιVH : V →L[ℝ] H) (W : Set (ℝ → V))
    (ℓ : ι → V →L[ℝ] ℝ) : Prop :=
  ∀ ⦃u v : ℝ → V⦄, u ∈ W → v ∈ W →
    (∀ i : ι, Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2)
      atTop (𝓝 0)) →
    Tendsto (fun t : ℝ ↦ ‖ιVH (u t) - ιVH (v t)‖) atTop (𝓝 0)

lemma isAsymptoticallyDeterminingFunctionals_def :
    IsAsymptoticallyDeterminingFunctionals (V := V) (H := H) (ι := ι) =
      fun ιVH W ℓ ↦ ∀ ⦃u v : ℝ → V⦄, u ∈ W → v ∈ W →
        (∀ i : ι, Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2)
          atTop (𝓝 0)) →
        Tendsto (fun t : ℝ ↦ ‖ιVH (u t) - ιVH (v t)‖) atTop (𝓝 0) :=
  rfl

@[simp, grind =]
lemma isAsymptoticallyDeterminingFunctionals_iff {ιVH : V →L[ℝ] H} {W : Set (ℝ → V)}
    {ℓ : ι → V →L[ℝ] ℝ} :
    IsAsymptoticallyDeterminingFunctionals ιVH W ℓ ↔
      ∀ ⦃u v : ℝ → V⦄, u ∈ W → v ∈ W →
        (∀ i : ι, Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2)
          atTop (𝓝 0)) →
        Tendsto (fun t : ℝ ↦ ‖ιVH (u t) - ιVH (v t)‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Direct projection lemma for `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals`. -/
lemma IsAsymptoticallyDeterminingFunctionals.tendsto_norm_sub_zero {ιVH : V →L[ℝ] H}
    {W : Set (ℝ → V)} {ℓ : ι → V →L[ℝ] ℝ}
    (hℓ : IsAsymptoticallyDeterminingFunctionals ιVH W ℓ)
    {u v : ℝ → V} (hu : u ∈ W) (hv : v ∈ W)
    (hobs : ∀ i : ι, Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ‖ιVH (u t) - ιVH (v t)‖) atTop (𝓝 0) :=
  hℓ hu hv hobs

/-- Every functional family is vacuously asymptotically determining on the empty trajectory class.
-/
lemma isAsymptoticallyDeterminingFunctionals_empty (ιVH : V →L[ℝ] H) (ℓ : ι → V →L[ℝ] ℝ) :
    IsAsymptoticallyDeterminingFunctionals ιVH (∅ : Set (ℝ → V)) ℓ :=
  fun _ _ hu ↦ False.elim hu

/-- Trajectory-class monotonicity of `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals`.
-/
lemma IsAsymptoticallyDeterminingFunctionals.mono {ιVH : V →L[ℝ] H} {W₁ W₂ : Set (ℝ → V)}
    {ℓ : ι → V →L[ℝ] ℝ} (hℓ : IsAsymptoticallyDeterminingFunctionals ιVH W₂ ℓ)
    (hsub : W₁ ⊆ W₂) :
    IsAsymptoticallyDeterminingFunctionals ιVH W₁ ℓ :=
  fun _ _ hu hv ↦ hℓ (hsub hu) (hsub hv)

/-- Subfamily monotonicity: if a subfamily $\ell \circ f$ is asymptotically determining on $W$,
then the full family $\ell$ is asymptotically determining on $W$. -/
lemma IsAsymptoticallyDeterminingFunctionals.of_comp {ιVH : V →L[ℝ] H} {W : Set (ℝ → V)}
    {ℓ : κ → V →L[ℝ] ℝ} (f : ι → κ)
    (h : IsAsymptoticallyDeterminingFunctionals ιVH W (ℓ ∘ f)) :
    IsAsymptoticallyDeterminingFunctionals ιVH W ℓ :=
  fun _ _ hu hv hobs ↦ h hu hv fun i ↦ hobs (f i)

/-- Reindexing invariance of `Dynamics.Semigroup.IsAsymptoticallyDeterminingFunctionals` along an
index equivalence. -/
theorem isAsymptoticallyDeterminingFunctionals_comp_equiv_iff {ιVH : V →L[ℝ] H}
    {W : Set (ℝ → V)} {ℓ : κ → V →L[ℝ] ℝ} (e : ι ≃ κ) :
    IsAsymptoticallyDeterminingFunctionals ιVH W (ℓ ∘ e) ↔
      IsAsymptoticallyDeterminingFunctionals ιVH W ℓ :=
  ⟨fun h _ _ hu hv hobs ↦ h hu hv fun i ↦ hobs (e i),
    fun h _ _ hu hv hobs ↦ h hu hv fun k ↦ by simpa using hobs (e.symm k)⟩

end AsymptoticallyDetermining

section PointwiseBridge

private lemma tendsto_integral_Ioc_one_of_tendsto_zero {g : ℝ → ℝ}
    (hg_nn : ∀ t : ℝ, 0 ≤ g t) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), g τ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hg_lim ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hg_lim (ε / 2) (half_pos hε)
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hle : t ≤ t + 1 := by linarith
  have hnonneg : 0 ≤ ∫ τ in t..(t + 1), g τ :=
    intervalIntegral.integral_nonneg hle fun τ _ ↦ hg_nn τ
  have hupper : ∫ τ in t..(t + 1), g τ ≤ ε / 2 := by
    by_cases hInt : IntervalIntegrable g volume t (t + 1)
    · have hmono : ∫ τ in t..(t + 1), g τ ≤ ∫ _ in t..(t + 1), (ε / 2) := by
        refine intervalIntegral.integral_mono_on hle hInt intervalIntegrable_const fun τ hτ ↦ ?_
        have hd := hT₀ τ (ht.trans hτ.1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn τ)] at hd
        exact hd.le
      simpa using hmono
    · rw [intervalIntegral.integral_undef hInt]
      exact (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Bridge from sliding-window integral determination to pointwise semiflow determination**:
if $(\ell_i)_{i \in \iota}$ is asymptotically determining on a trajectory class $W \subseteq
(\mathbb{R} \to H)$ containing every forward orbit $t \mapsto S_t x$ ($x \in B$), then
$(\ell_i)_{i \in \iota}$ is a pointwise determining functional family for $S$ on $B$. -/
theorem isDeterminingFunctionalFamily_of_isAsymptoticallyDeterminingFunctionals
    {H ι : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {S : ℝ → H → H} {B : Set H} {W : Set (ℝ → H)} {ℓ : ι → H →L[ℝ] ℝ}
    (hW : ∀ x ∈ B, (fun t : ℝ ↦ S t x) ∈ W)
    (hasymp : IsAsymptoticallyDeterminingFunctionals (ContinuousLinearMap.id ℝ H) W ℓ) :
    IsDeterminingFunctionalFamily S B ℓ := by
  intro x y hx hy hobs
  have hint : ∀ i : ι,
      Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), |ℓ i (S τ x) - ℓ i (S τ y)| ^ 2)
        atTop (𝓝 0) := fun i ↦
    tendsto_integral_Ioc_one_of_tendsto_zero (fun _ ↦ sq_nonneg _) (by simpa using (hobs i).pow 2)
  simpa using hasymp (hW x hx) (hW y hy) hint

end PointwiseBridge

section ChueshovThreshold

/-- **Chueshov's critical completeness-defect threshold** (Chueshov, 1998, Theorem 4.1) for
fractional order $0 \le \gamma < 1/2$ and local Lipschitz constant $M > 0$:
$$
  \varepsilon_*(\gamma, M) =
  \sqrt{\frac{1 + 2\gamma}{1 - 2\gamma}}\,\bigl((1 + 2\gamma) M\bigr)^{1 / (2\gamma - 1)}.
$$ -/
noncomputable def chueshovCompletenessThreshold (γ M : ℝ) : ℝ :=
  Real.sqrt ((1 + 2 * γ) / (1 - 2 * γ)) * ((1 + 2 * γ) * M) ^ ((1 : ℝ) / (2 * γ - 1))

lemma chueshovCompletenessThreshold_def (γ M : ℝ) :
    chueshovCompletenessThreshold γ M =
      Real.sqrt ((1 + 2 * γ) / (1 - 2 * γ)) * ((1 + 2 * γ) * M) ^ ((1 : ℝ) / (2 * γ - 1)) :=
  rfl

/-- Positivity of `Dynamics.Semigroup.chueshovCompletenessThreshold` for $0 \le \gamma < 1/2$ and
$M > 0$. -/
theorem chueshovCompletenessThreshold_pos {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M) :
    0 < chueshovCompletenessThreshold γ M := by
  have h1 : 0 < 1 + 2 * γ := by linarith
  have h2 : 0 < 1 - 2 * γ := by linarith
  exact mul_pos (Real.sqrt_pos.mpr (div_pos h1 h2))
    (Real.rpow_pos_of_pos (mul_pos h1 hM) _)

/-- Exact inverse-square algebraic identity for `Dynamics.Semigroup.chueshovCompletenessThreshold`
when $0 \le \gamma < 1/2$ and $M > 0$:
$$
  \varepsilon_*(\gamma, M)^{-2} =
  \frac{1 - 2\gamma}{1 + 2\gamma}\,\bigl((1 + 2\gamma) M\bigr)^{2 / (1 - 2\gamma)}.
$$ -/
theorem chueshovCompletenessThreshold_inv_sq {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M) :
    (chueshovCompletenessThreshold γ M)⁻¹ ^ 2 =
      ((1 - 2 * γ) / (1 + 2 * γ)) * ((1 + 2 * γ) * M) ^ ((2 : ℝ) / (1 - 2 * γ)) := by
  have h1 : 0 < 1 + 2 * γ := by linarith
  have h2 : 0 < 1 - 2 * γ := by linarith
  have h2_ne : 2 * γ - 1 ≠ 0 := by linarith
  have hM1 : 0 < (1 + 2 * γ) * M := mul_pos h1 hM
  rw [chueshovCompletenessThreshold_def, mul_inv, mul_pow, inv_pow,
    Real.sq_sqrt (div_nonneg h1.le h2.le), inv_div, ← Real.rpow_neg hM1.le,
    ← Real.rpow_two (((1 + 2 * γ) * M) ^ (-((1 : ℝ) / (2 * γ - 1)))),
    ← Real.rpow_mul hM1.le]
  congr 2
  field_simp [h2.ne', h2_ne]
  ring

/-- **Weighted Young absorption inequality** associated to `chueshovCompletenessThreshold`:
for $0 \le \gamma < 1/2$, $M > 0$, and $X, Y \ge 0$,
$$
  2 M X^{1 + 2\gamma} Y^{1 - 2\gamma} \le
  X^2 + \varepsilon_*(\gamma, M)^{-2}\,Y^2.
$$ -/
theorem two_mul_mul_rpow_le_sq_add_inv_sq_mul_sq {γ M X Y : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    2 * M * X ^ (1 + 2 * γ) * Y ^ (1 - 2 * γ) ≤
      X ^ 2 + (chueshovCompletenessThreshold γ M)⁻¹ ^ 2 * Y ^ 2 := by
  let w₁ : ℝ := (1 + 2 * γ) / 2
  let w₂ : ℝ := (1 - 2 * γ) / 2
  have hw₁ : 0 < w₁ := by dsimp only [w₁]; linarith
  have hw₂ : 0 < w₂ := by dsimp only [w₂]; linarith
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  let δinv2 : ℝ := (chueshovCompletenessThreshold γ M)⁻¹ ^ 2
  let p₁ : ℝ := w₁⁻¹ * X ^ 2
  let p₂ : ℝ := w₂⁻¹ * δinv2 * Y ^ 2
  have hp₁ : 0 ≤ p₁ := by positivity
  have hp₂ : 0 ≤ p₂ := by positivity
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁ hp₂ hw_sum
  have hrhs : w₁ * p₁ + w₂ * p₂ = X ^ 2 + δinv2 * Y ^ 2 := by
    dsimp only [p₁, p₂]
    rw [← mul_assoc w₁ w₁⁻¹ (X ^ 2), mul_inv_cancel₀ hw₁.ne', one_mul,
      ← mul_assoc w₂ (w₂⁻¹ * δinv2) (Y ^ 2), ← mul_assoc w₂ w₂⁻¹ δinv2,
      mul_inv_cancel₀ hw₂.ne', one_mul]
  have hp₁_rpow : p₁ ^ w₁ = w₁⁻¹ ^ w₁ * X ^ (1 + 2 * γ) := by
    dsimp only [p₁]
    rw [Real.mul_rpow (inv_nonneg.mpr hw₁.le) (sq_nonneg X),
      ← Real.rpow_two X, ← Real.rpow_mul hX]
    congr 2
    dsimp only [w₁]
    ring
  have hp₂_rpow : p₂ ^ w₂ = w₂⁻¹ ^ w₂ * δinv2 ^ w₂ * Y ^ (1 - 2 * γ) := by
    dsimp only [p₂]
    rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hw₂.le) (sq_nonneg _)) (sq_nonneg Y),
      Real.mul_rpow (inv_nonneg.mpr hw₂.le) (sq_nonneg _),
      ← Real.rpow_two Y, ← Real.rpow_mul hY]
    congr 2
    dsimp only [w₂]
    ring
  have h1 : 0 < 1 + 2 * γ := by linarith
  have h2 : 0 < 1 - 2 * γ := by linarith
  have hM1 : 0 < (1 + 2 * γ) * M := mul_pos h1 hM
  have hδ_rpow : δinv2 ^ w₂ =
      ((1 - 2 * γ) / (1 + 2 * γ)) ^ w₂ * ((1 + 2 * γ) * M) := by
    dsimp only [δinv2]
    rw [chueshovCompletenessThreshold_inv_sq hγ0 hγ hM,
      Real.mul_rpow (div_nonneg h2.le h1.le) (Real.rpow_nonneg hM1.le _),
      ← Real.rpow_mul hM1.le]
    have hexp : 2 / (1 - 2 * γ) * w₂ = 1 := by
      dsimp only [w₂]
      field_simp [h2.ne']
    rw [hexp, Real.rpow_one]
  have hconst : w₁⁻¹ ^ w₁ * (w₂⁻¹ ^ w₂ * δinv2 ^ w₂) = 2 * M := by
    rw [hδ_rpow]
    have hdiv_rpow : ((1 - 2 * γ) / (1 + 2 * γ)) ^ w₂ = w₂ ^ w₂ * w₁⁻¹ ^ w₂ := by
      have heq : (1 - 2 * γ) / (1 + 2 * γ) = w₂ * w₁⁻¹ := by
        dsimp only [w₁, w₂]
        field_simp [h1.ne', h2.ne']
      rw [heq, Real.mul_rpow hw₂.le (inv_nonneg.mpr hw₁.le)]
    rw [hdiv_rpow]
    have hcancel_w₂ : w₂⁻¹ ^ w₂ * w₂ ^ w₂ = 1 := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hw₂.le) hw₂.le, inv_mul_cancel₀ hw₂.ne', Real.one_rpow]
    have hcomb_w₁ : w₁⁻¹ ^ w₁ * w₁⁻¹ ^ w₂ = w₁⁻¹ := by
      rw [← Real.rpow_add (inv_pos.mpr hw₁), hw_sum, Real.rpow_one]
    calc
      w₁⁻¹ ^ w₁ * (w₂⁻¹ ^ w₂ * (w₂ ^ w₂ * w₁⁻¹ ^ w₂ * ((1 + 2 * γ) * M)))
          = (w₂⁻¹ ^ w₂ * w₂ ^ w₂) * (w₁⁻¹ ^ w₁ * w₁⁻¹ ^ w₂) * ((1 + 2 * γ) * M) := by ring
      _ = 1 * w₁⁻¹ * ((1 + 2 * γ) * M) := by rw [hcancel_w₂, hcomb_w₁]
      _ = 2 * M := by
        dsimp only [w₁]
        field_simp [h1.ne']
  have hlhs : p₁ ^ w₁ * p₂ ^ w₂ = 2 * M * X ^ (1 + 2 * γ) * Y ^ (1 - 2 * γ) := by
    rw [hp₁_rpow, hp₂_rpow]
    calc
      w₁⁻¹ ^ w₁ * X ^ (1 + 2 * γ) * (w₂⁻¹ ^ w₂ * δinv2 ^ w₂ * Y ^ (1 - 2 * γ))
          = (w₁⁻¹ ^ w₁ * (w₂⁻¹ ^ w₂ * δinv2 ^ w₂)) * X ^ (1 + 2 * γ) * Y ^ (1 - 2 * γ) := by ring
      _ = 2 * M * X ^ (1 + 2 * γ) * Y ^ (1 - 2 * γ) := by rw [hconst]
  linarith

end ChueshovThreshold

/-! ### 3. Chueshov's Determining Functionals Theorem on Fractional Hilbert Scales -/

section ChueshovTheorem

private lemma sq_add_le_one_add_inv_mul_sq_add {θ a b : ℝ} (hθ : 0 < θ) :
    (a + b) ^ 2 ≤ (1 + θ⁻¹) * a ^ 2 + (1 + θ) * b ^ 2 := by
  have hnonneg : 0 ≤ θ⁻¹ * (a - θ * b) ^ 2 := mul_nonneg (inv_nonneg.mpr hθ.le) (sq_nonneg _)
  have hid : θ⁻¹ * (a - θ * b) ^ 2 =
      (1 + θ⁻¹) * a ^ 2 + (1 + θ) * b ^ 2 - (a + b) ^ 2 := by
    have h1 : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
    calc
      θ⁻¹ * (a - θ * b) ^ 2 = θ⁻¹ * a ^ 2 - 2 * (θ⁻¹ * θ) * a * b + (θ⁻¹ * θ) * θ * b ^ 2 := by
        ring
      _ = (1 + θ⁻¹) * a ^ 2 + (1 + θ) * b ^ 2 - (a + b) ^ 2 := by rw [h1]; ring
  linarith

private lemma functionalMaxSeminorm_sq_le_sum_sq {V ι : Type*} [Fintype ι]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (ℓ : ι → V →L[ℝ] ℝ) (w : V) :
    (functionalMaxSeminorm ℓ w) ^ 2 ≤ ∑ i : ι, |ℓ i w| ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, |ℓ i w| ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hle_sqrt : functionalMaxSeminorm ℓ w ≤ Real.sqrt (∑ i : ι, |ℓ i w| ^ 2) := by
    rw [functionalMaxSeminorm_le_iff ℓ w (Real.sqrt_nonneg _)]
    intro i
    have hsingle : |ℓ i w| ^ 2 ≤ ∑ j : ι, |ℓ j w| ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (|ℓ j w|)) (Finset.mem_univ i)
    calc
      |ℓ i w| = Real.sqrt (|ℓ i w| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : ι, |ℓ j w| ^ 2) := Real.sqrt_le_sqrt hsingle
  calc
    (functionalMaxSeminorm ℓ w) ^ 2 ≤ (Real.sqrt (∑ i : ι, |ℓ i w| ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (functionalMaxSeminorm_nonneg ℓ w) hle_sqrt 2
    _ = ∑ i : ι, |ℓ i w| ^ 2 := Real.sq_sqrt hnonneg

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun τ ↦ ∑ i ∈ insert x s, f i τ) = fun τ ↦ f x τ + ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun τ ↦ ∑ i ∈ insert x s, f i τ) = fun τ ↦ f x τ + ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add
      (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hx]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma energy_deriv_damping_bound {ι₀ H ι : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι₀ ℝ H) (eigval : ι₀ → ℝ) (heig : ∀ i, 0 < eigval i)
    {c γ R M : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M)
    {B : HilbertBasis.HilbertScale b eigval heig (1 / 2) →
      HilbertBasis.HilbertScale b eigval heig (-γ)}
    (hBlip : ∀ u₁ u₂ : HilbertBasis.HilbertScale b eigval heig (1 / 2),
      ‖u₁‖ ≤ R → ‖u₂‖ ≤ R → ‖B u₁ - B u₂‖ ≤ M * ‖u₁ - u₂‖)
    (ℓ : ι → HilbertBasis.HilbertScale b eigval heig (1 / 2) →L[ℝ] ℝ)
    (hdefect : completenessDefect
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ℓ < chueshovCompletenessThreshold γ M) :
    ∃ α C' : ℝ, 0 < α ∧ 0 ≤ C' ∧
      ∀ (u₁ u₂ : HilbertBasis.HilbertScale b eigval heig (1 / 2)) (E'_t : ℝ),
        ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
        1 / 2 * E'_t + ‖u₁ - u₂‖ ^ 2 ≤ ⟪(B u₁ - B u₂).val, u₁.val - u₂.val⟫ →
        E'_t + α * ‖u₁.val - u₂.val‖ ^ 2 ≤ C' * ∑ i : ι, |ℓ i u₁ - ℓ i u₂| ^ 2 := by
  let ι₁ := HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let δ : ℝ := completenessDefect ι₁ ℓ
  let δstar : ℝ := chueshovCompletenessThreshold γ M
  have hδ_nn : 0 ≤ δ := completenessDefect_nonneg ι₁ ℓ
  have hδstar_pos : 0 < δstar := chueshovCompletenessThreshold_pos hγ0 hγ hM
  obtain ⟨C, hC_nn, hproj⟩ := exists_le_mul_add_completenessDefect ι₁ ℓ
  let θ : ℝ := (δstar ^ 2 - δ ^ 2) / (2 * δstar ^ 2)
  have hδ_sq_lt : δ ^ 2 < δstar ^ 2 := by nlinarith
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hδ_sq_lt) (by positivity)
  have hθ_bound : (1 + θ) * δ ^ 2 ≤ (δ ^ 2 + δstar ^ 2) / 2 := by
    have h1 : θ * δ ^ 2 ≤ θ * δstar ^ 2 := mul_le_mul_of_nonneg_left hδ_sq_lt.le hθ_pos.le
    have h2 : θ * δstar ^ 2 = (δstar ^ 2 - δ ^ 2) / 2 := by
      dsimp only [θ]
      field_simp [hδstar_pos.ne']
    linarith
  let κ : ℝ := ((1 + θ) * δ ^ 2) * δstar⁻¹ ^ 2
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_lt_one : κ < 1 := by
    have hnum : (1 + θ) * δ ^ 2 < δstar ^ 2 := by linarith
    have hmul : ((1 + θ) * δ ^ 2) * δstar⁻¹ ^ 2 < δstar ^ 2 * δstar⁻¹ ^ 2 :=
      mul_lt_mul_of_pos_right hnum (sq_pos_of_pos (inv_pos.mpr hδstar_pos))
    have hcancel : δstar ^ 2 * δstar⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hδstar_pos.ne', one_pow]
    linarith
  let α : ℝ := (1 - κ) * c
  let C' : ℝ := δstar⁻¹ ^ 2 * (1 + θ⁻¹) * C ^ 2
  refine ⟨α, C', mul_pos (sub_pos.mpr hκ_lt_one) hc, by positivity, ?_⟩
  intro u₁ u₂ E'_t hu₁ hu₂ hineq
  let w := u₁ - u₂
  have hw_val : w.val = u₁.val - u₂.val := rfl
  have hγ_mem : b.MemHilbertScale eigval γ w.val := w.mem.mono hc hlow hγ.le
  have hcs : ⟪(B u₁ - B u₂).val, w.val⟫ ≤ ‖B u₁ - B u₂‖ * b.hilbertScaleNorm eigval γ w.val :=
    b.inner_val_le_norm_mul_hilbertScaleNorm eigval heig γ (B u₁ - B u₂) hγ_mem
  have hinterp : b.hilbertScaleNorm eigval γ w.val ≤ ‖w‖ ^ (2 * γ) * ‖w.val‖ ^ (1 - 2 * γ) := by
    simpa [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm] using
      b.hilbertScaleNorm_rpow_le eigval heig hγ0 hγ.le w.mem
  have hnonlin : 2 * ⟪(B u₁ - B u₂).val, w.val⟫ ≤
      2 * M * ‖w‖ ^ (1 + 2 * γ) * ‖w.val‖ ^ (1 - 2 * γ) := by
    have hmul1 : ‖B u₁ - B u₂‖ * b.hilbertScaleNorm eigval γ w.val ≤
        (M * ‖w‖) * (‖w‖ ^ (2 * γ) * ‖w.val‖ ^ (1 - 2 * γ)) :=
      mul_le_mul (hBlip u₁ u₂ hu₁ hu₂) hinterp (b.hilbertScaleNorm_nonneg _ _ _) (by positivity)
    have hpow_merge : (M * ‖w‖) * (‖w‖ ^ (2 * γ) * ‖w.val‖ ^ (1 - 2 * γ)) =
        M * ‖w‖ ^ (1 + 2 * γ) * ‖w.val‖ ^ (1 - 2 * γ) := by
      have h1 : ‖w‖ * ‖w‖ ^ (2 * γ) = ‖w‖ ^ (1 + 2 * γ) := by
        calc
          ‖w‖ * ‖w‖ ^ (2 * γ) = ‖w‖ ^ (1 : ℝ) * ‖w‖ ^ (2 * γ) := by rw [Real.rpow_one]
          _ = ‖w‖ ^ (1 + 2 * γ) := by
            rw [← Real.rpow_add_of_nonneg (norm_nonneg w)] <;> linarith
      calc
        (M * ‖w‖) * (‖w‖ ^ (2 * γ) * ‖w.val‖ ^ (1 - 2 * γ))
            = M * (‖w‖ * ‖w‖ ^ (2 * γ)) * ‖w.val‖ ^ (1 - 2 * γ) := by ring
        _ = M * ‖w‖ ^ (1 + 2 * γ) * ‖w.val‖ ^ (1 - 2 * γ) := by rw [h1]
    linarith
  have hyoung := two_mul_mul_rpow_le_sq_add_inv_sq_mul_sq hγ0 hγ hM (norm_nonneg w)
    (norm_nonneg w.val)
  have hdiff1 : E'_t + ‖w‖ ^ 2 ≤ δstar⁻¹ ^ 2 * ‖w.val‖ ^ 2 := by
    rw [← hw_val] at hineq
    linarith
  have hcheb : ‖w.val‖ ^ 2 ≤
      (1 + θ⁻¹) * C ^ 2 * (functionalMaxSeminorm ℓ w) ^ 2 + (1 + θ) * δ ^ 2 * ‖w‖ ^ 2 := by
    have hp := hproj w
    simp only [ι₁, HilbertBasis.HilbertScale.toAmbientCLM_apply] at hp
    have hp2 : ‖w.val‖ ^ 2 ≤ (C * functionalMaxSeminorm ℓ w + δ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hsplit := sq_add_le_one_add_inv_mul_sq_add hθ_pos
      (a := C * functionalMaxSeminorm ℓ w) (b := δ * ‖w‖)
    calc
      ‖w.val‖ ^ 2 ≤ (C * functionalMaxSeminorm ℓ w + δ * ‖w‖) ^ 2 := hp2
      _ ≤ (1 + θ⁻¹) * (C * functionalMaxSeminorm ℓ w) ^ 2 + (1 + θ) * (δ * ‖w‖) ^ 2 := hsplit
      _ = (1 + θ⁻¹) * C ^ 2 * (functionalMaxSeminorm ℓ w) ^ 2 + (1 + θ) * δ ^ 2 * ‖w‖ ^ 2 := by
        ring
  have hcheb_scaled : δstar⁻¹ ^ 2 * ‖w.val‖ ^ 2 ≤
      C' * (functionalMaxSeminorm ℓ w) ^ 2 + κ * ‖w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcheb (sq_nonneg δstar⁻¹)
    calc
      δstar⁻¹ ^ 2 * ‖w.val‖ ^ 2
          ≤ δstar⁻¹ ^ 2 * ((1 + θ⁻¹) * C ^ 2 * (functionalMaxSeminorm ℓ w) ^ 2 +
              (1 + θ) * δ ^ 2 * ‖w‖ ^ 2) := hmul
      _ = C' * (functionalMaxSeminorm ℓ w) ^ 2 + κ * ‖w‖ ^ 2 := by
        dsimp only [C', κ]
        ring
  have hcoerc : α * ‖w.val‖ ^ 2 ≤ (1 - κ) * ‖w‖ ^ 2 := by
    have hnorm_le : ‖w.val‖ ≤ c ^ (-(1 / 2 : ℝ)) * ‖w‖ := by
      rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
      exact b.norm_le_mul_hilbertScaleNorm hc hlow (by norm_num) w.mem
    have hsq_le : ‖w.val‖ ^ 2 ≤ c⁻¹ * ‖w‖ ^ 2 := by
      calc
        ‖w.val‖ ^ 2 ≤ (c ^ (-(1 / 2 : ℝ)) * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = (c ^ (-(1 / 2 : ℝ))) ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2
        _ = c⁻¹ * ‖w‖ ^ 2 := by
          congr 1
          rw [← Real.rpow_two (c ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hc.le]
          norm_num [Real.rpow_neg_one]
    have hc_mul : c * ‖w.val‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    calc
      α * ‖w.val‖ ^ 2 = (1 - κ) * (c * ‖w.val‖ ^ 2) := by dsimp only [α]; ring
      _ ≤ (1 - κ) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hc_mul (sub_nonneg.mpr hκ_lt_one.le)
  have heta_sum : (functionalMaxSeminorm ℓ w) ^ 2 ≤ ∑ i : ι, |ℓ i u₁ - ℓ i u₂| ^ 2 := by
    simpa [w, map_sub] using functionalMaxSeminorm_sq_le_sum_sq ℓ w
  have hC'_eta : C' * (functionalMaxSeminorm ℓ w) ^ 2 ≤ C' * ∑ i : ι, |ℓ i u₁ - ℓ i u₂| ^ 2 :=
    mul_le_mul_of_nonneg_left heta_sum (by positivity)
  rw [← hw_val]
  linarith [show κ * ‖w‖ ^ 2 + (1 - κ) * ‖w‖ ^ 2 = ‖w‖ ^ 2 by ring]

/-- **Chueshov's Determining Functionals Theorem** (Chueshov, *Uspekhi Mat. Nauk* 53 (1998),
no. 4(322), 77–124, Theorem 4.1): let $(\ell_i)_{i \in \iota}$ be a finite family of continuous
linear functionals on $V^1 = \mathbb{H}^{1/2}$ whose completeness defect relative to
$\iota_{VH} : \mathbb{H}^{1/2} \to_L H$ satisfies
$$
  \delta_L(\iota_{VH}, (\ell_i)_{i \in \iota}) < \varepsilon_*(\gamma, M),
$$
where $0 \le \gamma < 1/2$ and $B : \mathbb{H}^{1/2} \to \mathbb{H}^{-\gamma}$ is Lipschitz
with constant $M > 0$ on the absorbing ball of radius $R > 0$. Then $(\ell_i)_{i \in \iota}$ is
asymptotically $(\mathbb{H}^{1/2}, H, \mathcal{W})$-determining for every class $\mathcal{W}$ of
continuous trajectories eventually absorbed into the ball of radius $R$ and satisfying the
energy dissipation inequality for differences. -/
theorem isAsymptoticallyDeterminingFunctionals_of_hilbertScale {ι₀ H ι : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι₀ ℝ H) (eigval : ι₀ → ℝ) (heig : ∀ i, 0 < eigval i)
    {c γ R M : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M)
    {B : HilbertBasis.HilbertScale b eigval heig (1 / 2) →
      HilbertBasis.HilbertScale b eigval heig (-γ)}
    (hBlip : ∀ u₁ u₂ : HilbertBasis.HilbertScale b eigval heig (1 / 2),
      ‖u₁‖ ≤ R → ‖u₂‖ ≤ R → ‖B u₁ - B u₂‖ ≤ M * ‖u₁ - u₂‖)
    {W : Set (ℝ → HilbertBasis.HilbertScale b eigval heig (1 / 2))}
    (hcont : ∀ u ∈ W, Continuous u)
    (habsorb : ∀ u ∈ W, ∃ t₀ : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R)
    (henergy : ∀ ⦃u v : ℝ → HilbertBasis.HilbertScale b eigval heig (1 / 2)⦄,
      u ∈ W → v ∈ W → ∃ (E' : ℝ → ℝ) (t₀ : ℝ),
        (∀ t ≥ t₀, HasDerivAt (fun s ↦ ‖(u s).val - (v s).val‖ ^ 2) (E' t) t) ∧
        (∀ t ≥ t₀, 1 / 2 * E' t + ‖u t - v t‖ ^ 2 ≤
          ⟪(B (u t) - B (v t)).val, (u t).val - (v t).val⟫))
    {ℓ : ι → HilbertBasis.HilbertScale b eigval heig (1 / 2) →L[ℝ] ℝ}
    (hdefect : completenessDefect
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ℓ < chueshovCompletenessThreshold γ M) :
    IsAsymptoticallyDeterminingFunctionals
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      W ℓ := by
  classical
  rcases nonempty_fintype ι with ⟨_⟩
  obtain ⟨α, C', hα, hC', hdamp⟩ :=
    energy_deriv_damping_bound b eigval heig hc hlow hγ0 hγ hM hBlip ℓ hdefect
  intro u v hu hv hobs
  obtain ⟨t₁, ht₁⟩ := habsorb u hu
  obtain ⟨t₂, ht₂⟩ := habsorb v hv
  obtain ⟨E', t₃, hderiv, hineq⟩ := henergy hu hv
  let T₀ : ℝ := max t₁ (max t₂ t₃)
  have hT₀_1 : t₁ ≤ T₀ := le_max_left _ _
  have hT₀_2 : t₂ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_3 : t₃ ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  let y : ℝ → ℝ := fun t ↦ ‖(u t).val - (v t).val‖ ^ 2
  let h : ℝ → ℝ := fun t ↦ C' * ∑ i : ι, |ℓ i (u t) - ℓ i (v t)| ^ 2
  have hy_cont : Continuous y := by
    have hval_u : Continuous fun t ↦ (u t).val :=
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num)).continuous.comp
        (hcont u hu)
    have hval_v : Continuous fun t ↦ (v t).val :=
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num)).continuous.comp
        (hcont v hv)
    exact (continuous_norm.comp (hval_u.sub hval_v)).pow 2
  have hh_cont : Continuous h := by
    refine continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦ ?_)
    exact (continuous_abs.comp (((ℓ i).continuous.comp (hcont u hu)).sub
      ((ℓ i).continuous.comp (hcont v hv)))).pow 2
  have hy_ineq : ∀ t ≥ T₀, E' t + α * y t ≤ h t := fun t ht ↦
    hdamp (u t) (v t) (E' t) (ht₁ t (hT₀_1.trans ht)) (ht₂ t (hT₀_2.trans ht))
      (hineq t (hT₀_3.trans ht))
  have hh_int_eq : ∀ t : ℝ,
      ∫ τ in t..(t + 1), h τ =
        C' * ∑ i : ι, ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2 := by
    intro t
    have hint_i : ∀ i ∈ (Finset.univ : Finset ι),
        IntervalIntegrable (fun τ : ℝ ↦ |ℓ i (u τ) - ℓ i (v τ)| ^ 2) volume t (t + 1) := by
      intro i _
      exact ((continuous_abs.comp (((ℓ i).continuous.comp (hcont u hu)).sub
        ((ℓ i).continuous.comp (hcont v hv)))).pow 2).intervalIntegrable t (t + 1)
    dsimp only [h]
    rw [intervalIntegral.integral_const_mul, integral_sum_finset Finset.univ hint_i]
  have hh_tendsto : Tendsto (fun t : ℝ ↦ ∫ τ in t..(t + 1), h τ) atTop (𝓝 0) := by
    have hsum_tendsto :
        Tendsto (fun t : ℝ ↦ ∑ i : ι, ∫ τ in t..(t + 1), |ℓ i (u τ) - ℓ i (v τ)| ^ 2)
          atTop (𝓝 0) :=
      tendsto_sum_finset_zero (Finset.univ : Finset ι) fun i _ ↦ hobs i
    simpa [hh_int_eq] using hsum_tendsto.const_mul C'
  let a : ℕ → ℝ := fun n ↦ y (T₀ + (n : ℝ))
  let e : ℕ → ℝ := fun n ↦ ∫ τ in (T₀ + (n : ℝ))..((T₀ + (n : ℝ)) + 1), h τ
  have ha_step : ∀ n : ℕ, a (n + 1) ≤ Real.exp (-α) * a n + e n := by
    intro n
    have hs : T₀ ≤ T₀ + (n : ℝ) := le_add_of_nonneg_right n.cast_nonneg
    have hgron := ODE.le_exp_neg_mul_integral_add_of_hasDerivAt zero_le_one hα.le
      hy_cont.continuousOn hh_cont.continuousOn
      (fun τ _ ↦ mul_nonneg hC' (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (fun τ hτ ↦ hderiv τ (hT₀_3.trans (hs.trans hτ.1.le)))
      (fun τ hτ ↦ hy_ineq τ (hs.trans hτ.1.le))
    have hsplit : T₀ + ((n + 1 : ℕ) : ℝ) = (T₀ + (n : ℝ)) + 1 := by push_cast; ring
    dsimp only [a, e]
    rw [hsplit]
    simpa only [mul_one] using hgron
  have hshift_atTop : Tendsto (fun n : ℕ ↦ T₀ + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add (fun _ ↦ sq_nonneg _) ha_step
      (Real.exp_lt_one_iff.mpr (by linarith)) (hh_tendsto.comp hshift_atTop)
  have hfloor_atTop : Tendsto (fun t : ℝ ↦ ⌊t - T₀⌋₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ by
      filter_upwards [eventually_ge_atTop (T₀ + (N : ℝ))] with t ht
      exact Nat.le_floor (by linarith)
  let upper : ℝ → ℝ := fun t ↦
    a ⌊t - T₀⌋₊ + ∫ τ in (T₀ + (⌊t - T₀⌋₊ : ℝ))..((T₀ + (⌊t - T₀⌋₊ : ℝ)) + 1), h τ
  have hupper_zero : Tendsto upper atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ a ⌊t - T₀⌋₊) atTop (𝓝 0) := ha_zero.comp hfloor_atTop
    have h2 : Tendsto (fun t : ℝ ↦
        ∫ τ in (T₀ + (⌊t - T₀⌋₊ : ℝ))..((T₀ + (⌊t - T₀⌋₊ : ℝ)) + 1), h τ) atTop (𝓝 0) :=
      hh_tendsto.comp (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hfloor_atTop))
    simpa [upper] using h1.add h2
  have hy_zero : Tendsto y atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    let n : ℕ := ⌊t - T₀⌋₊
    let s : ℝ := T₀ + (n : ℝ)
    let r : ℝ := t - s
    have hr0 : 0 ≤ r := by
      have hfl : (n : ℝ) ≤ t - T₀ := Nat.floor_le (sub_nonneg.mpr ht)
      dsimp only [r, s]
      linarith
    have hr1 : r ≤ 1 := by
      have hfl : t - T₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t - T₀)
      dsimp only [r, s]
      linarith
    have hsr : s + r = t := by dsimp only [r]; ring
    have hsT₀ : T₀ ≤ s := le_add_of_nonneg_right n.cast_nonneg
    have hgron := ODE.le_exp_neg_mul_integral_add_of_hasDerivAt hr0 hα.le
      hy_cont.continuousOn hh_cont.continuousOn
      (fun τ _ ↦ mul_nonneg hC' (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (fun τ hτ ↦ hderiv τ (hT₀_3.trans (hsT₀.trans hτ.1.le)))
      (fun τ hτ ↦ hy_ineq τ (hsT₀.trans hτ.1.le))
    rw [hsr] at hgron
    have hexp_le : Real.exp (-α * r) * y s ≤ 1 * y s :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (sq_nonneg _)
    have hint_mono : ∫ τ in s..t, h τ ≤ ∫ τ in s..(s + 1), h τ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh_cont.intervalIntegrable s t) (hh_cont.intervalIntegrable t (s + 1))
      have htail : 0 ≤ ∫ τ in t..(s + 1), h τ :=
        intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦
          mul_nonneg hC' (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      linarith
    dsimp only [upper, a]
    change y t ≤ y s + ∫ τ in s..(s + 1), h τ
    linarith
  simpa [y, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hy_zero

/-- **Chueshov's Determining Functionals Theorem for strong solutions** of the abstract
evolution equation $u'(t) + \mathbf{A} u(t) = B(u(t))$ on the fractional Hilbert scale:
connecting `HilbertBasis.scaleOp` (`EvolutionBackwardUniqueness.lean`) directly to
`Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_of_hilbertScale`. -/
theorem isAsymptoticallyDeterminingFunctionals_of_hilbertScale_strong {ι₀ H ι : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι₀ ℝ H) (eigval : ι₀ → ℝ) (heig : ∀ i, 0 < eigval i)
    {c γ R M : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : 0 < M)
    {B : HilbertBasis.HilbertScale b eigval heig (1 / 2) →
      HilbertBasis.HilbertScale b eigval heig (-γ)}
    (hBlip : ∀ u₁ u₂ : HilbertBasis.HilbertScale b eigval heig (1 / 2),
      ‖u₁‖ ≤ R → ‖u₂‖ ≤ R → ‖B u₁ - B u₂‖ ≤ M * ‖u₁ - u₂‖)
    {W : Set (ℝ → HilbertBasis.HilbertScale b eigval heig (1 / 2))}
    (hcont : ∀ u ∈ W, Continuous u)
    (habsorb : ∀ u ∈ W, ∃ t₀ : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R)
    (hstrong : ∀ u ∈ W, ∃ (u' : ℝ → H) (u₂ : ℝ → HilbertBasis.HilbertScale b eigval heig 1)
      (t₀ : ℝ),
        (∀ t ≥ t₀, (u₂ t).val = (u t).val) ∧
        (∀ t ≥ t₀, HasDerivAt (fun s ↦ (u s).val) (u' t) t) ∧
        (∀ t ≥ t₀, u' t + b.scaleOp eigval heig (u₂ t) = (B (u t)).val))
    {ℓ : ι → HilbertBasis.HilbertScale b eigval heig (1 / 2) →L[ℝ] ℝ}
    (hdefect : completenessDefect
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ℓ < chueshovCompletenessThreshold γ M) :
    IsAsymptoticallyDeterminingFunctionals
      (HilbertBasis.HilbertScale.toAmbientCLM b eigval heig hc hlow (by norm_num : (0 : ℝ) ≤ 1 / 2))
      W ℓ := by
  refine isAsymptoticallyDeterminingFunctionals_of_hilbertScale b eigval heig hc hlow hγ0 hγ hM
    hBlip hcont habsorb ?_ hdefect
  intro u v hu hv
  obtain ⟨u', u₂, t₁, hu₂_val, hu_deriv, hu_eq⟩ := hstrong u hu
  obtain ⟨v', v₂, t₂, hv₂_val, hv_deriv, hv_eq⟩ := hstrong v hv
  let t₀ : ℝ := max t₁ t₂
  refine ⟨fun t ↦ 2 * ⟪u' t - v' t, (u t).val - (v t).val⟫, t₀, ?_, ?_⟩
  · intro t ht
    have hd : HasDerivAt (fun s ↦ (u s).val - (v s).val) (u' t - v' t) t :=
      (hu_deriv t ((le_max_left t₁ t₂).trans ht)).sub (hv_deriv t ((le_max_right t₁ t₂).trans ht))
    have hinner := hd.inner ℝ hd
    have hfun : (fun s ↦ ⟪(u s).val - (v s).val, (u s).val - (v s).val⟫) =
        fun s ↦ ‖(u s).val - (v s).val‖ ^ 2 := by
      ext s; exact real_inner_self_eq_norm_sq _
    rw [hfun, real_inner_comm (u' t - v' t), ← two_mul] at hinner
    exact hinner
  · intro t ht
    have ht1 : t₁ ≤ t := (le_max_left t₁ t₂).trans ht
    have ht2 : t₂ ≤ t := (le_max_right t₁ t₂).trans ht
    have hdiff_eq : u' t - v' t =
        (B (u t) - B (v t)).val - b.scaleOp eigval heig (u₂ t - v₂ t) := by
      rw [map_sub, HilbertBasis.HilbertScale.val_sub, sub_sub_sub_comm, ← hu_eq t ht1,
        ← hv_eq t ht2]
      abel
    have hquad : ⟪b.scaleOp eigval heig (u₂ t - v₂ t), (u t).val - (v t).val⟫ =
        ‖u t - v t‖ ^ 2 := by
      have hval_eq : (u₂ t - v₂ t).val = (u t).val - (v t).val := by
        simp [hu₂_val t ht1, hv₂_val t ht2]
      rw [← hval_eq, b.inner_scaleOp_self_eq_hilbertScaleNorm_sq eigval heig hc hlow,
        HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, hval_eq]
      rfl
    have hcalc : 1 / 2 * (2 * ⟪u' t - v' t, (u t).val - (v t).val⟫) + ‖u t - v t‖ ^ 2 =
        ⟪(B (u t) - B (v t)).val, (u t).val - (v t).val⟫ := by
      rw [hdiff_eq, inner_sub_left, hquad]
      ring
    exact hcalc.le

end ChueshovTheorem

/-! ### 4. Infinite-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Standard Dirichlet-Laplacian eigenvalue sequence $\lambda_n = n + 1$ ($n \in \mathbb{N}$). -/
noncomputable def stdL2Eigval (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Strict positivity of `Dynamics.Semigroup.stdL2Eigval`. -/
theorem stdL2Eigval_pos (n : ℕ) : 0 < stdL2Eigval n := by
  dsimp [stdL2Eigval]; positivity

/-- Uniform unit lower bound $1 \le \lambda_n$ for `Dynamics.Semigroup.stdL2Eigval`. -/
theorem one_le_stdL2Eigval (n : ℕ) : (1 : ℝ) ≤ stdL2Eigval n := by
  dsimp [stdL2Eigval]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Single-mode heat-semigroup contraction trajectory on the canonical fractional Hilbert scale
$\mathbb{H}^{1/2}$ of $\ell^2(\mathbb{N}, \mathbb{R})$ with eigenvalues $\lambda_n = n + 1$:
$u_{k, c}(t) = c e^{-(k + 1) t} b_k$. -/
noncomputable def stdL2ExpContractTraj (k : ℕ) (c t : ℝ) :
    HilbertBasis.HilbertScale HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos (1 / 2) :=
  ⟨(c * Real.exp (-stdL2Eigval k * t)) • HilbertBasis.stdL2Basis k,
    HilbertBasis.stdL2Basis.memHilbertScale_smul stdL2Eigval (1 / 2) _
      (HilbertBasis.stdL2Basis.memHilbertScale_basis stdL2Eigval (1 / 2) k)⟩

/-- Zeroth Fourier mode continuous linear functional $u \mapsto \langle b_0, u \rangle$ on
`HilbertBasis.HilbertScale HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos (1 / 2)`. -/
noncomputable def stdL2ModeZeroCLM :
    HilbertBasis.HilbertScale HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos (1 / 2) →L[ℝ] ℝ :=
  (innerSL ℝ (HilbertBasis.stdL2Basis 0)).comp
    (HilbertBasis.HilbertScale.toAmbientCLM HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos
      zero_lt_one one_le_stdL2Eigval (by norm_num))

private lemma completenessDefect_stdL2ModeZeroCLM_lt :
    completenessDefect
      (HilbertBasis.HilbertScale.toAmbientCLM HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos
        zero_lt_one one_le_stdL2Eigval (by norm_num))
      (fun _ : Fin 1 ↦ stdL2ModeZeroCLM) < chueshovCompletenessThreshold 0 1 := by
  have hthresh : chueshovCompletenessThreshold 0 1 = 1 := by
    rw [chueshovCompletenessThreshold_def]; norm_num
  rw [hthresh]
  have hdef_le : completenessDefect
      (HilbertBasis.HilbertScale.toAmbientCLM HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos
        zero_lt_one one_le_stdL2Eigval (by norm_num))
      (fun _ : Fin 1 ↦ stdL2ModeZeroCLM) ≤ Real.sqrt (1 / 2) := by
    refine completenessDefect_le_of_forall _ _ fun w hker hw ↦ ?_
    have hw0 : w.val 0 = 0 := by
      have h0 : ⟪HilbertBasis.stdL2Basis 0, w.val⟫ = 0 := hker 0
      rwa [← HilbertBasis.repr_apply_apply, HilbertBasis.stdL2Basis_repr_apply] at h0
    have hsq : ‖w.val‖ ^ 2 ≤ 1 / 2 := by
      have h0 := HilbertBasis.stdL2Basis.hilbertScaleNorm_sq
        (fun n ↦ (stdL2Eigval_pos n).le) 0 w.val
      have hhalf := HilbertBasis.stdL2Basis.hilbertScaleNorm_sq
        (fun n ↦ (stdL2Eigval_pos n).le) (1 / 2) w.val
      rw [HilbertBasis.stdL2Basis.hilbertScaleNorm_zero_exp] at h0
      rw [← HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm] at hhalf
      have hsum_le :
          ∑' n : ℕ, (stdL2Eigval n) ^ (2 * (0 : ℝ)) * (HilbertBasis.stdL2Basis.repr w.val n) ^ 2 ≤
            1 / 2 * ∑' n : ℕ,
              (stdL2Eigval n) ^ (2 * (1 / 2 : ℝ)) * (HilbertBasis.stdL2Basis.repr w.val n) ^ 2 := by
        rw [← tsum_mul_left]
        refine (HilbertBasis.stdL2Basis.memHilbertScale_zero_exp stdL2Eigval w.val).tsum_le_tsum
          (fun n ↦ ?_) (w.mem.mul_left (1 / 2))
        rcases eq_or_ne n 0 with rfl | hn
        · simp [HilbertBasis.stdL2Basis_repr_apply, hw0]
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
          have heig2 : (2 : ℝ) ≤ stdL2Eigval n := by dsimp [stdL2Eigval]; linarith
          simp only [mul_zero, Real.rpow_zero, one_mul, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
            Real.rpow_one]
          nlinarith [sq_nonneg (HilbertBasis.stdL2Basis.repr w.val n)]
      have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsqrt_lt : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; norm_num
  linarith

/-- **Non-vacuity witness on an infinite-dimensional Hilbert scale**: on
$\ell^2(\mathbb{N}, \mathbb{R})$ with $\lambda_n = n + 1$, the single zeroth-mode functional
$\ell_0(u) = u_0$ has completeness defect $\delta_L \le 1/\sqrt{2} < 1 = \varepsilon_*(0, 1)$,
so by `Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_of_hilbertScale` it is
asymptotically determining on the infinite-dimensional family of eigenmode heat-contraction
trajectories $u_{k, c}(t) = c e^{-(k + 1)t} b_k$ ($k \in \mathbb{N}$,
$|c| \le (k + 1)^{-1/2}$). -/
theorem isAsymptoticallyDeterminingFunctionals_stdL2_firstMode :
    IsAsymptoticallyDeterminingFunctionals
      (HilbertBasis.HilbertScale.toAmbientCLM HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos
        zero_lt_one one_le_stdL2Eigval (by norm_num))
      { u | ∃ (k : ℕ) (c : ℝ), |c| * (stdL2Eigval k) ^ (1 / 2 : ℝ) ≤ 1 ∧
        u = stdL2ExpContractTraj k c }
      (fun _ : Fin 1 ↦ stdL2ModeZeroCLM) := by
  refine isAsymptoticallyDeterminingFunctionals_of_hilbertScale_strong
    HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos zero_lt_one one_le_stdL2Eigval
    le_rfl (by norm_num) zero_lt_one
    (B := fun _ ↦ 0) (R := 1)
    (fun _ _ _ _ ↦ by simp) ?_ ?_ ?_ completenessDefect_stdL2ModeZeroCLM_lt
  · rintro _ ⟨k, c, _, rfl⟩
    let b_k : HilbertBasis.HilbertScale
        HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos (1 / 2) :=
      ⟨HilbertBasis.stdL2Basis k,
        HilbertBasis.stdL2Basis.memHilbertScale_basis stdL2Eigval (1 / 2) k⟩
    have heq : stdL2ExpContractTraj k c =
        fun t : ℝ ↦ (c * Real.exp (-stdL2Eigval k * t)) • b_k := by
      ext t; rfl
    rw [heq]
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul continuous_const
  · rintro _ ⟨k, c, hc_bound, rfl⟩
    refine ⟨0, fun t ht ↦ ?_⟩
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, stdL2ExpContractTraj,
      HilbertBasis.stdL2Basis.hilbertScaleNorm_smul,
      HilbertBasis.stdL2Basis.hilbertScaleNorm_basis (stdL2Eigval_pos k).le (1 / 2),
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-stdL2Eigval k * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [stdL2Eigval_pos k])
    calc
      |c| * Real.exp (-stdL2Eigval k * t) * (stdL2Eigval k) ^ (1 / 2 : ℝ)
          = (|c| * (stdL2Eigval k) ^ (1 / 2 : ℝ)) * Real.exp (-stdL2Eigval k * t) := by ring
      _ ≤ 1 * 1 := mul_le_mul hc_bound hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
  · rintro _ ⟨k, c, _, rfl⟩
    let u₂ : ℝ → HilbertBasis.HilbertScale HilbertBasis.stdL2Basis stdL2Eigval stdL2Eigval_pos 1 :=
      fun t ↦ (c * Real.exp (-stdL2Eigval k * t)) •
        ⟨HilbertBasis.stdL2Basis k,
          HilbertBasis.stdL2Basis.memHilbertScale_basis stdL2Eigval 1 k⟩
    refine ⟨fun t ↦ (-stdL2Eigval k * (c * Real.exp (-stdL2Eigval k * t))) •
        HilbertBasis.stdL2Basis k, u₂, 0, fun _ _ ↦ rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ c * Real.exp (-stdL2Eigval k * s))
          (-stdL2Eigval k * (c * Real.exp (-stdL2Eigval k * t))) t := by
        have hexp := ((hasDerivAt_id' t).const_mul (-stdL2Eigval k)).exp
        convert hexp.const_mul c using 1
        ring
      exact hd.smul_const (HilbertBasis.stdL2Basis k)
    · dsimp only [u₂]
      rw [map_smul, HilbertBasis.scaleOp_basis, smul_smul, ← add_smul]
      convert zero_smul ℝ (HilbertBasis.stdL2Basis k) using 2
      ring

/-- **Non-tautology witness**: on any nontrivial real normed space $V$ and normed space $H$, for
any nonzero bounded linear operator $\iota_{VH} : V \to_L H$, the zero functional family is not
asymptotically determining on the class of all trajectories. -/
theorem exists_not_isAsymptoticallyDeterminingFunctionals {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ιVH : V →L[ℝ] H} (hι : ιVH ≠ 0) :
    ∃ ℓ : ι → V →L[ℝ] ℝ, ¬ IsAsymptoticallyDeterminingFunctionals ιVH univ ℓ := by
  refine ⟨fun _ ↦ 0, fun hasymp ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hι
  simp only [zero_apply] at hv₀
  have hlim := hasymp (mem_univ (fun _ : ℝ ↦ v₀)) (mem_univ (fun _ : ℝ ↦ (0 : V))) fun _ ↦ by
    simp
  have hconst : (fun _ : ℝ ↦ ‖ιVH v₀‖) = fun t : ℝ ↦ ‖ιVH ((fun _ : ℝ ↦ v₀) t) -
      ιVH ((fun _ : ℝ ↦ (0 : V)) t)‖ := by
    ext t; simp
  rw [← hconst] at hlim
  exact hv₀ (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim))

/-- **Sharpness witness at the critical completeness-defect threshold**: the strict inequality
$\delta_L(\iota_{VH}, \ell) < \varepsilon_*(\gamma, M)$ in
`Dynamics.Semigroup.isAsymptoticallyDeterminingFunctionals_of_hilbertScale` cannot be relaxed to
$\delta_L(\iota_{VH}, \ell) \le \varepsilon_*(\gamma, M)$. -/
theorem not_isAsymptoticallyDeterminingFunctionals_at_threshold :
    let eigval : ℕ → ℝ := fun _ ↦ 1
    let heig : ∀ n, 0 < eigval n := fun _ ↦ zero_lt_one
    let V1 := HilbertBasis.HilbertScale HilbertBasis.stdL2Basis eigval heig (1 / 2)
    let Vm := HilbertBasis.HilbertScale HilbertBasis.stdL2Basis eigval heig (-0)
    let ι1 := HilbertBasis.HilbertScale.toAmbientCLM HilbertBasis.stdL2Basis eigval heig
      zero_lt_one (fun _ ↦ le_rfl) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    let B : V1 → Vm := fun u ↦ ⟨u.val, by
      have h0 := HilbertBasis.stdL2Basis.memHilbertScale_zero_exp eigval u.val
      rw [HilbertBasis.memHilbertScale_def] at h0
      rw [HilbertBasis.memHilbertScale_def]
      simpa using h0⟩
    let W : Set (ℝ → V1) := { u | ∃ c : ℝ, |c| ≤ 1 ∧ u = fun _ ↦
      ⟨c • HilbertBasis.stdL2Basis 0,
        HilbertBasis.stdL2Basis.memHilbertScale_smul eigval (1 / 2) c
          (HilbertBasis.stdL2Basis.memHilbertScale_basis eigval (1 / 2) 0)⟩ }
    let ℓ : Fin 1 → V1 →L[ℝ] ℝ := fun _ ↦ 0
    (∀ u₁ u₂ : V1, ‖B u₁ - B u₂‖ ≤ 1 * ‖u₁ - u₂‖) ∧
      completenessDefect ι1 ℓ = chueshovCompletenessThreshold 0 1 ∧
      ¬ IsAsymptoticallyDeterminingFunctionals ι1 W ℓ := by
  intro eigval heig V1 Vm ι1 B W ℓ
  have hB : ∀ u₁ u₂ : V1, ‖B u₁ - B u₂‖ ≤ 1 * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have hval : (B u₁ - B u₂).val = (u₁ - u₂).val := rfl
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
      HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
      HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def, hval]
    simp [eigval]
  have hdef : completenessDefect ι1 ℓ = 1 := by
    rw [completenessDefect_zero_functionals ι1 ℓ (fun _ ↦ rfl)]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound ι1 zero_le_one fun u ↦ ?_
      rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
      simpa [ι1, one_mul] using HilbertBasis.stdL2Basis.norm_le_mul_hilbertScaleNorm
        zero_lt_one (fun _ ↦ le_rfl) (by norm_num : (0 : ℝ) ≤ 1 / 2) u.mem
    · let e0 : V1 := ⟨HilbertBasis.stdL2Basis 0,
        HilbertBasis.stdL2Basis.memHilbertScale_basis eigval (1 / 2) 0⟩
      have he0_norm : ‖e0‖ = 1 := by
        rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
          HilbertBasis.stdL2Basis.hilbertScaleNorm_basis zero_le_one (1 / 2)]
        simp [eigval]
      have hιe0 : ‖ι1 e0‖ = 1 := by
        simp [ι1, e0, HilbertBasis.stdL2Basis.orthonormal.norm_eq_one 0]
      have hle := ι1.le_opNorm e0
      rw [hιe0, he0_norm, mul_one] at hle
      exact hle
  have hthresh : chueshovCompletenessThreshold 0 1 = 1 := by
    rw [chueshovCompletenessThreshold_def]; norm_num
  refine ⟨hB, hdef.trans hthresh.symm, fun hasymp ↦ ?_⟩
  let u : ℝ → V1 := fun _ ↦ ⟨(1 : ℝ) • HilbertBasis.stdL2Basis 0,
    HilbertBasis.stdL2Basis.memHilbertScale_smul eigval (1 / 2) 1
      (HilbertBasis.stdL2Basis.memHilbertScale_basis eigval (1 / 2) 0)⟩
  let v : ℝ → V1 := fun _ ↦ ⟨(0 : ℝ) • HilbertBasis.stdL2Basis 0,
    HilbertBasis.stdL2Basis.memHilbertScale_smul eigval (1 / 2) 0
      (HilbertBasis.stdL2Basis.memHilbertScale_basis eigval (1 / 2) 0)⟩
  have huW : u ∈ W := ⟨1, by norm_num, rfl⟩
  have hvW : v ∈ W := ⟨0, by norm_num, rfl⟩
  have hlim := hasymp huW hvW fun _ ↦ by simp [ℓ]
  have hconst : (fun _ : ℝ ↦ (1 : ℝ)) = fun t : ℝ ↦ ‖ι1 (u t) - ι1 (v t)‖ := by
    ext t
    simp [ι1, u, v, HilbertBasis.stdL2Basis.orthonormal.norm_eq_one 0]
  rw [← hconst] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

end Witnesses

end Dynamics.Semigroup
