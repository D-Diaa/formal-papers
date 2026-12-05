module

public import PaperLib.Geometry.Symplectic.ToricReducedAction
public import PaperLib.Geometry.Symplectic.ToricSimplex

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Type-2 Generating Function and Toric Simplex Embeddings into $\ell_p$-Sums

Building on the spinor-polar reduction and reduced action branch $\mathcal{S}_\delta(E, D, \psi)$
from `PaperLib.Geometry.Symplectic.ToricReducedAction`, this module constructs the global
$2\pi$-periodic Type-2 generating function and proves the symplectic lower bound for
four-dimensional $\ell_p$-sums of Euclidean discs ($p \ge 2$) under standard Lean axioms:

1. **Averaged action and energy inversion**: averaging $\mathcal{S}_\delta(E, D, u)$ over
   $u \in [0, 2\pi]$ yields a $C^\infty$ map $\overline{\mathcal{S}}_\delta(E, D)$ with
   $\partial_E \overline{\mathcal{S}}_\delta > 0$ and fiberwise image $(|D|, \infty)$, whose
   partial inverse $\mathcal{E}_\delta(\overline{S}, D)$ is $C^\infty$ on $\{|D| < \overline{S}\}$.
2. **Periodic Type-2 generating function**: integrating the mean-zero discrepancy
   $\mathcal{S}_\delta(\mathcal{E}_\delta(\overline{S}, D), D, u) - \overline{S}$ defines a
   $C^\infty$, $2\pi$-periodic perturbation $\Phi_\delta(J, \alpha_0 + \alpha_1)$ whose Type-2
   generating function $W(J, \alpha) = \langle J, \alpha \rangle + \Phi_\delta(J, \alpha_0 +
   \alpha_1)$ embeds `openToricActionSimplex 2 (4 * Real.pi * S̄_δ(1, 0))` symplectically into
   $\{H_\delta < 1\} \subseteq D^2 \oplus_p D^2$.
3. **Convexity lower bound at $D = 0$**: convexity of $u \mapsto u^{p/2}$ ($p \ge 2$) implies
   $(1 - \eta)\,\mathrm{lpAngleIntegral}(p) \le 4\pi\,\overline{\mathcal{S}}_\delta(1, 0)$ for
   $\delta = \sqrt{\eta}/3$, yielding `exists_isSymplecticEmbeddingOn_openToricActionSimplex_lp`
   and `gromovWidth_lpAngleIntegral_le`.

## Main declarations

* `Symplectic.lpAngleIntegral`, `Symplectic.lpAngleIntegral_def`: reduced angular capacity integral
  $2 \int_0^{2\pi} \frac{1}{4}(|\cos(\psi/2)|^p + |\sin(\psi/2)|^p)^{-2/p}\,d\psi$.
* `Symplectic.exists_isSymplecticEmbeddingOn_openToricActionSimplex_lp`: symplectic embedding of
  `openToricActionSimplex 2 ((1 - η) * lpAngleIntegral p)` into
  $\{z \mid \|z_1\|^p + \|z_2\|^p < 1\}$ for $p \ge 2$ and $\eta \in (0, 1)$.
* `Symplectic.gromovWidth_lpAngleIntegral_le`: resulting Gromov-width lower bound
  $\mathrm{ofReal}(\mathrm{lpAngleIntegral}\; p) \le c_G(D^2 \oplus_p D^2)$ ($p \ge 2$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace Symplectic

section GeneratingAndMainTheorem

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def pairToEuc2 : (ℝ × ℝ) →L[ℝ] E2 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1))

private lemma pairToEuc2_apply_zero (q : ℝ × ℝ) : pairToEuc2 q 0 = q.1 := by
  simp [pairToEuc2, EuclideanSpace.single]

private lemma pairToEuc2_apply_one (q : ℝ × ℝ) : pairToEuc2 q 1 = q.2 := by
  simp [pairToEuc2, EuclideanSpace.single]

private lemma inner_euc2_eq (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial]
  change y 0 * x 0 + y 1 * x 1 = x 0 * y 0 + x 1 * y 1
  ring

private lemma ext_euc2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma hasDerivAt_fst_coord {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℝ × P → ℝ} {z : ℝ × P} (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun w ↦ f (w, z.2)) (fderiv ℝ f z (1, 0)) z.1 := by
  have h1 : HasFDerivAt (fun w : ℝ ↦ (w, z.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] P)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  exact (hd.hasFDerivAt.comp z.1 h1).hasDerivAt.congr_deriv (by simp)

private lemma contDiffOn_fderiv_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : X) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x v) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := fun z hz ↦
    ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hfd

private lemma contDiffOn_varUpper_integral {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {G : X × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun r : X × ℝ ↦ ∫ u in (0 : ℝ)..r.2, G (r.1, u)) (U ×ˢ univ) := by
  have heq : EqOn (fun r : X × ℝ ↦ ∫ u in (0 : ℝ)..r.2, G (r.1, u))
      (fun r : X × ℝ ↦ r.2 * ∫ t in (0 : ℝ)..1, G (r.1, t * r.2)) (U ×ˢ univ) := by
    rintro ⟨x, ψ⟩ ⟨_, _⟩; dsimp
    rcases eq_or_ne ψ 0 with rfl | hψ0
    · simp
    · have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (fun u ↦ G (x, u)) hψ0
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hψ0, one_mul]
  refine ContDiffOn.congr (contDiffOn_snd.mul ?_) heq
  rw [contDiffOn_infty]; intro m
  have hunc : ContDiffOn ℝ (m : ℕ∞) (fun q : (X × ℝ) × ℝ ↦ G (q.1.1, q.2 * q.1.2))
      ((U ×ˢ univ) ×ˢ [[(0 : ℝ), 1]]) :=
    (hG.of_le (m := (m : ℕ∞)) (by simp)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn
      fun q hq ↦ ⟨hq.1.1, trivial⟩
  exact hunc.parametric_intervalIntegral (hU.prod isOpen_univ)

private lemma shift_two_pi_int (f : ℝ → ℝ) (c : ℝ)
    (h2pi : ∀ ψ, f (ψ + 2 * Real.pi) = f ψ + c) (ψ : ℝ) (k : ℤ) :
    f (ψ + k * (2 * Real.pi)) = f ψ + k * c := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have heq : ψ + ↑((m : ℤ) + 1) * (2 * Real.pi) =
        (ψ + ↑(m : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [heq, h2pi, ihm]; push_cast; ring
  | pred m ihm =>
    have hstep := h2pi (ψ + ↑(-(m : ℤ) - 1) * (2 * Real.pi))
    have harg : ψ + ↑(-(m : ℤ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        ψ + ↑(-(m : ℤ)) * (2 * Real.pi) := by push_cast; ring
    rw [harg, ihm] at hstep
    push_cast at hstep ⊢; linarith

/-- Reduced angular capacity integral
$$A_{\mathrm{ang}}(p) = 2 \int_0^{2\pi}
\frac{1}{4}\bigl(|\cos(\psi/2)|^p + |\sin(\psi/2)|^p\bigr)^{-2/p}\,d\psi.$$ -/
noncomputable def lpAngleIntegral (p : ℝ) : ℝ :=
  2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    (|Real.cos (ψ / 2)| ^ p + |Real.sin (ψ / 2)| ^ p) ^ (-(2 / p)) / 4

/-- Definitional characterization of `lpAngleIntegral`. -/
theorem lpAngleIntegral_def (p : ℝ) :
    lpAngleIntegral p =
      2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (|Real.cos (ψ / 2)| ^ p + |Real.sin (ψ / 2)| ^ p) ^ (-(2 / p)) / 4 := by rfl

private lemma cos_sin_abs_rpow_pos (p θ : ℝ) :
    0 < |Real.cos θ| ^ p + |Real.sin θ| ^ p := by
  by_contra hle; push Not at hle
  have hc0 : |Real.cos θ| ^ p = 0 :=
    le_antisymm (by linarith [Real.rpow_nonneg (abs_nonneg (Real.sin θ)) p])
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hs0 : |Real.sin θ| ^ p = 0 :=
    le_antisymm (by linarith [Real.rpow_nonneg (abs_nonneg (Real.cos θ)) p])
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hcos_ne : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hboth.1, hboth.2] at h1; norm_num at h1
  rcases hcos_ne with hne | hne
  · exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hc0
  · exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hs0

private def energyDom (p δ : ℝ) : Set (ℝ × ℝ) :=
  {q | 2 * (2 * |q.2| + δ ^ 2) ^ (p / 2) < q.1}

private def energyAngDom (p δ : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {x | 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1}

private def sdCone : Set (ℝ × ℝ) := {q | |q.2| < q.1}

private lemma isOpen_energyDom {p δ : ℝ} (hδ : 0 < δ) : IsOpen (energyDom p δ) :=
  isOpen_lt
    (continuous_const.mul
      (((continuous_const.mul (continuous_abs.comp continuous_snd)).add
        continuous_const).rpow_const fun q ↦ Or.inl
          (by dsimp; linarith [abs_nonneg q.2, sq_pos_of_pos hδ])))
    continuous_fst

private lemma isOpen_energyAngDom {p δ : ℝ} (hδ : 0 < δ) : IsOpen (energyAngDom p δ) :=
  isOpen_lt
    (continuous_const.mul
      (((continuous_const.mul (continuous_abs.comp (continuous_fst.comp continuous_snd))).add
        continuous_const).rpow_const fun x ↦ Or.inl
          (by dsimp; linarith [abs_nonneg x.2.1, sq_pos_of_pos hδ])))
    continuous_fst

private lemma isOpen_sdCone : IsOpen sdCone :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst

private noncomputable def avgAction (Sfn : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (q.1, (q.2, u))

private lemma exists_energy_inv {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hbounds : ∀ S D ψ : ℝ, |D| ≤ S →
      2 * (2 * S + δ ^ 2) ^ (p / 2) ≤ reducedLpHamiltonian p δ (S, (D, ψ)) ∧
      reducedLpHamiltonian p δ (S, (D, ψ)) ≤
        2 * (2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2)) ^ (p / 2))
    {Sfn : ℝ × (ℝ × ℝ) → ℝ}
    (hS_sm : ContDiffOn ℝ ∞ Sfn (energyAngDom p δ))
    (hS_left : ∀ x : ℝ × (ℝ × ℝ), |x.2.1| < x.1 → Sfn (reducedLpHamiltonian p δ x, x.2) = x.1)
    (hS_per : ∀ x ∈ energyAngDom p δ, Sfn (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = Sfn x)
    (hS_fd_pos : ∀ x ∈ energyAngDom p δ, 0 < fderiv ℝ Sfn x (1, 0)) :
    (∀ D : ℝ, StrictMonoOn (fun w ↦ avgAction Sfn (w, D)) {w | (w, D) ∈ energyDom p δ}) ∧
    ∃ (SderivE : ℝ × (ℝ × ℝ) → ℝ) (Efn EderivS : ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ SderivE (energyAngDom p δ) ∧
      (∀ x ∈ energyAngDom p δ, HasDerivAt (fun w ↦ Sfn (w, x.2)) (SderivE x) x.1) ∧
      (∀ x ∈ energyAngDom p δ, 0 < SderivE x) ∧
      (∀ x ∈ energyAngDom p δ, SderivE (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = SderivE x) ∧
      ContDiffOn ℝ ∞ Efn sdCone ∧
      ContDiffOn ℝ ∞ EderivS sdCone ∧
      (∀ q ∈ sdCone, (Efn q, q.2) ∈ energyDom p δ ∧ avgAction Sfn (Efn q, q.2) = q.1) ∧
      (∀ q ∈ sdCone, HasDerivAt (fun s ↦ Efn (s, q.2)) (EderivS q) q.1) ∧
      (∀ q ∈ sdCone, 0 < EderivS q) ∧
      (∀ q ∈ sdCone,
        EderivS q * (∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (Efn q, (q.2, u))) =
          2 * Real.pi) := by
  have hp_pos : 0 < p := two_pos.trans_le hp
  let SderivE : ℝ × (ℝ × ℝ) → ℝ := fun x ↦ fderiv ℝ Sfn x (1, 0)
  have hSderivE_sm : ContDiffOn ℝ ∞ SderivE (energyAngDom p δ) :=
    contDiffOn_fderiv_apply (isOpen_energyAngDom hδ) hS_sm (1, 0)
  have hS_hasDerivE : ∀ x ∈ energyAngDom p δ,
      HasDerivAt (fun w ↦ Sfn (w, x.2)) (SderivE x) x.1 := fun x hx ↦
    hasDerivAt_fst_coord
      ((hS_sm.contDiffAt ((isOpen_energyAngDom hδ).mem_nhds hx)).differentiableAt (by simp))
  have hSderivE_per : ∀ x ∈ energyAngDom p δ,
      SderivE (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = SderivE x := fun x hx ↦ by
    have hx_sh : (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) ∈ energyAngDom p δ := hx
    have hopen : IsOpen {w : ℝ | (w, x.2) ∈ energyAngDom p δ} :=
      (isOpen_energyAngDom hδ).preimage (Continuous.prodMk_left x.2)
    have hev : (fun w ↦ Sfn (w, (x.2.1, x.2.2 + 2 * Real.pi))) =ᶠ[𝓝 x.1]
        fun w ↦ Sfn (w, x.2) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun w hw ↦ hS_per (w, x.2) hw
    rw [← (hS_hasDerivE _ hx_sh).deriv, ← (hS_hasDerivE x hx).deriv, hev.deriv_eq]
  have hSbar_sm : ContDiffOn ℝ ∞ (avgAction Sfn) (energyDom p δ) := by
    refine (contDiffOn_const (c := 1 / (2 * Real.pi))).mul ?_
    rw [contDiffOn_infty]; intro m
    have hcomp := (hS_sm.of_le (m := (m : ℕ∞)) (by simp)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      fun r (hr : r ∈ energyDom p δ ×ˢ [[(0 : ℝ), 2 * Real.pi]]) ↦ hr.1
    exact hcomp.parametric_intervalIntegral (isOpen_energyDom hδ)
  have hSbar_derivE : ∀ q ∈ energyDom p δ,
      HasDerivAt (fun w ↦ avgAction Sfn (w, q.2))
        ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u))) q.1 ∧
      0 < (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u)) := by
    intro q hq
    let Emin := 2 * (2 * |q.2| + δ ^ 2) ^ (p / 2)
    have hq1 : q.1 ∈ Ioi Emin := hq
    have hunc1 : ContDiffOn ℝ 1 (Function.uncurry fun w u ↦ Sfn (w, (q.2, u)))
        (Ioi Emin ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
      (hS_sm.of_le (m := (1 : ℕ∞)) (by simp)).comp
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        fun r (hr : r ∈ Ioi Emin ×ˢ [[(0 : ℝ), 2 * Real.pi]]) ↦ hr.1
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (isOpen_Ioi.mem_nhds hq1) hunc1
    have hL : ∀ y : ℝ, (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry y =
        ContinuousLinearMap.toSpanSingleton ℝ y := fun y ↦ by simp
    have hcongr_int : (∫ u in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ (fun w ↦ Sfn (w, (q.2, u))) q.1) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u))) := by
      have hrew : ∀ u, fderiv ℝ (fun w ↦ Sfn (w, (q.2, u))) q.1 =
          (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry
            (SderivE (q.1, (q.2, u))) := fun u ↦
        (hS_hasDerivE (q.1, (q.2, u)) hq).hasFDerivAt.fderiv.trans (hL _).symm
      simp_rw [hrew]
      exact
        ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry.intervalIntegral_comp_comm
          _).trans (hL _)
    rw [hcongr_int] at hfderiv
    have hd_int : HasDerivAt (fun w ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (w, (q.2, u)))
        (∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u))) q.1 :=
      hfderiv.hasDerivAt.congr_deriv (by simp)
    have hcont_d : Continuous fun u ↦ SderivE (q.1, (q.2, u)) :=
      hSderivE_sm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ hq
    obtain ⟨u₀, _, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hcont_d.continuousOn
    have hu₀_pos : 0 < SderivE (q.1, (q.2, u₀)) := hS_fd_pos _ hq
    have hint_ge : (∫ _ in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u₀)) ∂volume) ≤
        ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u)) :=
      intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
        (hcont_d.intervalIntegrable 0 (2 * Real.pi)) fun u hu ↦ hu₀_min hu
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    have hprod_pos : 0 < 2 * Real.pi * SderivE (q.1, (q.2, u₀)) :=
      mul_pos (mul_pos two_pos Real.pi_pos) hu₀_pos
    have hint_pos : 0 < ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (q.1, (q.2, u)) :=
      lt_of_lt_of_le hprod_pos hint_ge
    exact ⟨hd_int.const_mul (1 / (2 * Real.pi)), by positivity⟩
  have hSbar_fderiv_pos : ∀ q ∈ energyDom p δ, 0 < fderiv ℝ (avgAction Sfn) q (1, 0) :=
    fun q hq ↦ by
      have hd : DifferentiableAt ℝ (avgAction Sfn) q :=
        (hSbar_sm.contDiffAt ((isOpen_energyDom hδ).mem_nhds hq)).differentiableAt (by simp)
      rw [(hasDerivAt_fst_coord hd).unique (hSbar_derivE q hq).1]
      exact (hSbar_derivE q hq).2
  have hSbar_mono : ∀ D : ℝ,
      StrictMonoOn (fun w ↦ avgAction Sfn (w, D)) {w | (w, D) ∈ energyDom p δ} := fun D ↦ by
    let Emin := 2 * (2 * |D| + δ ^ 2) ^ (p / 2)
    have hset : {w : ℝ | (w, D) ∈ energyDom p δ} = Ioi Emin := rfl
    rw [hset]
    refine strictMonoOn_of_deriv_pos (convex_Ioi Emin) ?_ fun w hw ↦ ?_
    · exact hSbar_sm.continuousOn.comp (Continuous.prodMk_left D).continuousOn fun w hw ↦ hw
    · rw [interior_Ioi] at hw
      rw [(hSbar_derivE (w, D) hw).1.deriv]
      exact (hSbar_derivE (w, D) hw).2
  have hSbar_surj : sdCone ⊆ (fun q : ℝ × ℝ ↦ (avgAction Sfn q, q.2)) '' energyDom p δ := by
    rintro ⟨S₀, D⟩ hSD₀
    change |D| < S₀ at hSD₀
    let Emin := 2 * (2 * |D| + δ ^ 2) ^ (p / 2)
    let S₁ := (|D| + S₀) / 2
    have hS₁_gt : |D| < S₁ := by dsimp [S₁]; linarith
    have hS₁_lt : S₁ < S₀ := by dsimp [S₁]; linarith
    let E_lo := (Emin + 2 * (2 * S₁ + δ ^ 2) ^ (p / 2)) / 2
    have hEmin_lt_S₁ : Emin < 2 * (2 * S₁ + δ ^ 2) ^ (p / 2) :=
      mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (by linarith [abs_nonneg D, sq_pos_of_pos hδ])
          (by linarith) (half_pos hp_pos)) two_pos
    have hE_lo_mem : (E_lo, D) ∈ energyDom p δ := by
      change Emin < E_lo; dsimp [E_lo]; linarith
    have hSbar_lo : avgAction Sfn (E_lo, D) ≤ S₁ := by
      have hpt : ∀ u : ℝ, Sfn (E_lo, (D, u)) ≤ S₁ := fun u ↦ by
        have hle_ham : E_lo ≤ reducedLpHamiltonian p δ (S₁, (D, u)) := by
          have hb := (hbounds S₁ D u hS₁_gt.le).1
          dsimp [E_lo]; linarith
        have hmono_u : StrictMonoOn (fun w ↦ Sfn (w, (D, u))) (Ioi Emin) :=
          strictMonoOn_of_deriv_pos (convex_Ioi Emin)
            (hS_sm.continuousOn.comp
              (Continuous.prodMk_left (D, u)).continuousOn fun w hw ↦ hw)
            fun w hw ↦ by
              rw [interior_Ioi] at hw
              rw [(hS_hasDerivE (w, (D, u)) hw).deriv]
              exact hS_fd_pos _ hw
        have hr1 : reducedLpHamiltonian p δ (S₁, (D, u)) ∈ Ioi Emin :=
          lt_of_lt_of_le hEmin_lt_S₁ (hbounds S₁ D u hS₁_gt.le).1
        have h : Sfn (E_lo, (D, u)) ≤ Sfn (reducedLpHamiltonian p δ (S₁, (D, u)), (D, u)) :=
          hmono_u.monotoneOn hE_lo_mem hr1 hle_ham
        rwa [hS_left (S₁, (D, u)) hS₁_gt] at h
      have hcont : Continuous fun u ↦ Sfn (E_lo, (D, u)) :=
        hS_sm.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ hE_lo_mem
      have hint_le : (∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (E_lo, (D, u))) ≤
          ∫ _ in (0 : ℝ)..(2 * Real.pi), S₁ ∂volume :=
        intervalIntegral.integral_mono_on (by positivity)
          (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun u _ ↦ hpt u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      rw [avgAction, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    let S₂ := S₀ + 1
    have hS₂_gt : |D| < S₂ := by dsimp [S₂]; linarith
    let E_hi := max E_lo (2 * (2 * S₂ + δ ^ 2 + 2 * √(S₂ ^ 2 - D ^ 2)) ^ (p / 2))
    have hlo_le_hi : E_lo ≤ E_hi := le_max_left _ _
    have hE_hi_mem : (E_hi, D) ∈ energyDom p δ := lt_of_lt_of_le hE_lo_mem hlo_le_hi
    have hSbar_hi : S₂ ≤ avgAction Sfn (E_hi, D) := by
      have hpt : ∀ u : ℝ, S₂ ≤ Sfn (E_hi, (D, u)) := fun u ↦ by
        have hge_ham : reducedLpHamiltonian p δ (S₂, (D, u)) ≤ E_hi :=
          (hbounds S₂ D u hS₂_gt.le).2.trans (le_max_right _ _)
        have hmono_u : StrictMonoOn (fun w ↦ Sfn (w, (D, u))) (Ioi Emin) :=
          strictMonoOn_of_deriv_pos (convex_Ioi Emin)
            (hS_sm.continuousOn.comp
              (Continuous.prodMk_left (D, u)).continuousOn fun w hw ↦ hw)
            fun w hw ↦ by
              rw [interior_Ioi] at hw
              rw [(hS_hasDerivE (w, (D, u)) hw).deriv]
              exact hS_fd_pos _ hw
        have hr1 : reducedLpHamiltonian p δ (S₂, (D, u)) ∈ Ioi Emin := by
          have h1 : Emin < 2 * (2 * S₂ + δ ^ 2) ^ (p / 2) :=
            mul_lt_mul_of_pos_left
              (Real.rpow_lt_rpow (by linarith [abs_nonneg D, sq_pos_of_pos hδ])
                (by linarith) (half_pos hp_pos)) two_pos
          exact lt_of_lt_of_le h1 (hbounds S₂ D u hS₂_gt.le).1
        have h : Sfn (reducedLpHamiltonian p δ (S₂, (D, u)), (D, u)) ≤ Sfn (E_hi, (D, u)) :=
          hmono_u.monotoneOn hr1 hE_hi_mem hge_ham
        rwa [hS_left (S₂, (D, u)) hS₂_gt] at h
      have hcont : Continuous fun u ↦ Sfn (E_hi, (D, u)) :=
        hS_sm.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ hE_hi_mem
      have hint_ge : (∫ _ in (0 : ℝ)..(2 * Real.pi), S₂ ∂volume) ≤
          ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (E_hi, (D, u)) :=
        intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
          (hcont.intervalIntegrable 0 (2 * Real.pi)) fun u _ ↦ hpt u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      rw [avgAction, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hcont_E : ContinuousOn (fun w ↦ avgAction Sfn (w, D)) (Icc E_lo E_hi) :=
      hSbar_sm.continuousOn.comp (Continuous.prodMk_left D).continuousOn
        fun w hw ↦ lt_of_lt_of_le hE_lo_mem hw.1
    obtain ⟨E, hE_in, hE_eq⟩ := intermediate_value_Icc hlo_le_hi hcont_E
      ⟨hSbar_lo.trans hS₁_lt.le, (by dsimp [S₂]; linarith : S₀ ≤ S₂).trans hSbar_hi⟩
    exact ⟨(E, D), lt_of_lt_of_le hE_lo_mem hE_in.1, Prod.ext hE_eq rfl⟩
  obtain ⟨Efn, hE_sm, hE_spec, _, hE_deriv⟩ :=
    exists_smooth_partial_inv (isOpen_energyDom hδ) hSbar_sm hSbar_fderiv_pos hSbar_mono hSbar_surj
  let EderivS : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Efn q (1, 0)
  have hEderivS_sm : ContDiffOn ℝ ∞ EderivS sdCone :=
    contDiffOn_fderiv_apply isOpen_sdCone hE_sm (1, 0)
  have hE_hasDerivS : ∀ q ∈ sdCone, HasDerivAt (fun s ↦ Efn (s, q.2)) (EderivS q) q.1 :=
    fun q hq ↦ hasDerivAt_fst_coord
      ((hE_sm.contDiffAt (isOpen_sdCone.mem_nhds hq)).differentiableAt (by simp))
  have hEderivS_pos : ∀ q ∈ sdCone, 0 < EderivS q := fun q hq ↦ by
    rw [(hE_hasDerivS q hq).unique (hE_deriv q hq)]
    exact inv_pos.mpr (hSbar_fderiv_pos (Efn q, q.2) (hE_spec q hq).1)
  refine ⟨hSbar_mono, SderivE, Efn, EderivS, hSderivE_sm, hS_hasDerivE,
    fun x hx ↦ hS_fd_pos x hx, hSderivE_per, hE_sm, hEderivS_sm, hE_spec,
    hE_hasDerivS, hEderivS_pos, fun q hq ↦ ?_⟩
  rw [(hE_hasDerivS q hq).unique (hE_deriv q hq)]
  have hfd_eq : fderiv ℝ (avgAction Sfn) (Efn q, q.2) (1, 0) =
      (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (Efn q, (q.2, u)) := by
    have hd : DifferentiableAt ℝ (avgAction Sfn) (Efn q, q.2) :=
      (hSbar_sm.contDiffAt ((isOpen_energyDom hδ).mem_nhds
        (hE_spec q hq).1)).differentiableAt (by simp)
    exact (hasDerivAt_fst_coord hd).unique (hSbar_derivE (Efn q, q.2) (hE_spec q hq).1).1
  rw [hfd_eq]
  set I := ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (Efn q, (q.2, u))
  have hpos_bar := (hSbar_derivE (Efn q, q.2) (hE_spec q hq).1).2
  have hI_pos : 0 < I := by
    by_contra hle; push Not at hle
    have : (1 / (2 * Real.pi)) * I ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  field_simp [hI_pos.ne', Real.pi_pos.ne']

private lemma exists_psi_inv {p δ : ℝ}
    {Sfn SderivE : ℝ × (ℝ × ℝ) → ℝ} {Efn EderivS : ℝ × ℝ → ℝ}
    (hS_sm : ContDiffOn ℝ ∞ Sfn (energyAngDom p δ))
    (hS_per : ∀ x ∈ energyAngDom p δ, Sfn (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = Sfn x)
    (hSderivE_sm : ContDiffOn ℝ ∞ SderivE (energyAngDom p δ))
    (hS_hasDerivE : ∀ x ∈ energyAngDom p δ, HasDerivAt (fun w ↦ Sfn (w, x.2)) (SderivE x) x.1)
    (hSderivE_pos : ∀ x ∈ energyAngDom p δ, 0 < SderivE x)
    (hSderivE_per : ∀ x ∈ energyAngDom p δ,
      SderivE (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = SderivE x)
    (hE_sm : ContDiffOn ℝ ∞ Efn sdCone)
    (hEderivS_sm : ContDiffOn ℝ ∞ EderivS sdCone)
    (hE_spec : ∀ q ∈ sdCone, (Efn q, q.2) ∈ energyDom p δ ∧ avgAction Sfn (Efn q, q.2) = q.1)
    (hE_hasDerivS : ∀ q ∈ sdCone, HasDerivAt (fun s ↦ Efn (s, q.2)) (EderivS q) q.1)
    (hEderivS_pos : ∀ q ∈ sdCone, 0 < EderivS q)
    (hMker_2pi : ∀ q ∈ sdCone,
      EderivS q * (∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (Efn q, (q.2, u))) =
        2 * Real.pi) :
    ∃ (Scomp Φtilde : (ℝ × ℝ) × ℝ → ℝ) (Ψfn ψinv : ℝ × (ℝ × ℝ) → ℝ),
      ContDiffOn ℝ ∞ Scomp (sdCone ×ˢ univ) ∧
      (∀ q ∈ sdCone, ∀ u : ℝ, Scomp (q, u) = Sfn (Efn q, (q.2, u)) - q.1) ∧
      ContDiffOn ℝ ∞ Φtilde (sdCone ×ˢ univ) ∧
      (∀ q ∈ sdCone, ∀ ψ : ℝ, Φtilde (q, ψ) = ∫ u in (0 : ℝ)..ψ, Scomp (q, u)) ∧
      (∀ q ∈ sdCone, ∀ ψ (k : ℤ), Φtilde (q, ψ + k * (2 * Real.pi)) = Φtilde (q, ψ)) ∧
      (∀ q ∈ sdCone, ∀ ψ : ℝ, fderiv ℝ Φtilde (q, ψ) ((1, 0), 0) = Ψfn (ψ, q) - ψ) ∧
      ContDiffOn ℝ ∞ ψinv (univ ×ˢ sdCone) ∧
      (∀ η : ℝ, ∀ q ∈ sdCone, Ψfn (ψinv (η, q), q) = η) := by
  let Scomp : (ℝ × ℝ) × ℝ → ℝ := fun r ↦ Sfn (Efn r.1, (r.1.2, r.2)) - r.1.1
  have hScomp_sm : ContDiffOn ℝ ∞ Scomp (sdCone ×ˢ univ) := by
    have hmap : MapsTo (fun r : (ℝ × ℝ) × ℝ ↦ (Efn r.1, (r.1.2, r.2)))
        (sdCone ×ˢ univ) (energyAngDom p δ) := fun r hr ↦ (hE_spec r.1 hr.1).1
    have hc1 : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × ℝ ↦ Efn r.1) (sdCone ×ˢ univ) :=
      hE_sm.comp contDiffOn_fst fun r hr ↦ hr.1
    have hc_arg := hc1.prodMk ((contDiff_snd.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
    have hc_S := hS_sm.comp hc_arg hmap
    exact hc_S.sub (contDiff_fst.comp contDiff_fst).contDiffOn
  let Φtilde : (ℝ × ℝ) × ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r.2, Scomp (r.1, u)
  have hΦtilde_sm : ContDiffOn ℝ ∞ Φtilde (sdCone ×ˢ univ) :=
    contDiffOn_varUpper_integral isOpen_sdCone hScomp_sm
  have hΦtilde_per : ∀ q ∈ sdCone, ∀ ψ (k : ℤ),
      Φtilde (q, ψ + k * (2 * Real.pi)) = Φtilde (q, ψ) := fun q hq ψ k ↦ by
    have h2pi : ∀ η, Φtilde (q, η + 2 * Real.pi) = Φtilde (q, η) + 0 := fun η ↦ by
      have hcont : Continuous fun u ↦ Scomp (q, u) :=
        hScomp_sm.continuousOn.comp_continuous (Continuous.prodMk_right q) fun _ ↦ ⟨hq, trivial⟩
      have hper : Function.Periodic (fun u ↦ Scomp (q, u)) (2 * Real.pi) := fun u ↦ by
        simp only [Scomp]
        rw [hS_per (Efn q, (q.2, u)) (hE_spec q hq).1]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 η) (hcont.intervalIntegrable η (η + 2 * Real.pi))
      have hsh := hper.intervalIntegral_add_eq η 0
      rw [zero_add] at hsh
      have hcont_S : Continuous fun u ↦ Sfn (Efn q, (q.2, u)) :=
        hS_sm.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun _ ↦ (hE_spec q hq).1
      have hzero : ∫ u in (0 : ℝ)..(2 * Real.pi), Scomp (q, u) = 0 := by
        simp only [Scomp]
        rw [intervalIntegral.integral_sub (hcont_S.intervalIntegrable 0 (2 * Real.pi))
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have heq_bar := (hE_spec q hq).2
        rw [avgAction] at heq_bar
        have hne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
        field_simp [hne] at heq_bar
        linarith
      exact hadj.symm.trans (by rw [hsh, hzero])
    simpa using shift_two_pi_int (fun η ↦ Φtilde (q, η)) 0 h2pi ψ k
  let Mker : (ℝ × ℝ) × ℝ → ℝ := fun r ↦
    SderivE (Efn r.1, (r.1.2, r.2)) * EderivS r.1
  have hMker_sm : ContDiffOn ℝ ∞ Mker (sdCone ×ˢ univ) := by
    have hmap : MapsTo (fun r : (ℝ × ℝ) × ℝ ↦ (Efn r.1, (r.1.2, r.2)))
        (sdCone ×ˢ univ) (energyAngDom p δ) := fun r hr ↦ (hE_spec r.1 hr.1).1
    have hc1 : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × ℝ ↦ Efn r.1) (sdCone ×ˢ univ) :=
      hE_sm.comp contDiffOn_fst fun r hr ↦ hr.1
    have hc_arg := hc1.prodMk ((contDiff_snd.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
    have hc_Sd := hSderivE_sm.comp hc_arg hmap
    have hc_Ed : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × ℝ ↦ EderivS r.1) (sdCone ×ˢ univ) :=
      hEderivS_sm.comp contDiffOn_fst fun r hr ↦ hr.1
    exact hc_Sd.mul hc_Ed
  have hMker_pos : ∀ r ∈ sdCone ×ˢ univ, 0 < Mker r := fun r hr ↦
    mul_pos (hSderivE_pos _ (hE_spec r.1 hr.1).1) (hEderivS_pos r.1 hr.1)
  have hMker_int_2pi : ∀ q ∈ sdCone,
      ∫ u in (0 : ℝ)..(2 * Real.pi), Mker (q, u) = 2 * Real.pi := fun q hq ↦ by
    have hpull : ∫ u in (0 : ℝ)..(2 * Real.pi), Mker (q, u) =
        EderivS q * ∫ u in (0 : ℝ)..(2 * Real.pi), SderivE (Efn q, (q.2, u)) := by
      simp only [Mker, mul_comm _ (EderivS q), intervalIntegral.integral_const_mul]
    rw [hpull, hMker_2pi q hq]
  let Ψfn : ℝ × (ℝ × ℝ) → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x.1, Mker (x.2, u)
  have hΨfn_sm : ContDiffOn ℝ ∞ Ψfn (univ ×ˢ sdCone) := by
    have hvar := contDiffOn_varUpper_integral isOpen_sdCone hMker_sm
    have hswap : MapsTo (fun x : ℝ × (ℝ × ℝ) ↦ (x.2, x.1)) (univ ×ˢ sdCone) (sdCone ×ˢ univ) :=
      fun _ hx ↦ ⟨hx.2, trivial⟩
    exact hvar.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn hswap
  have hΨfn_deriv : ∀ x ∈ univ ×ˢ sdCone,
      HasDerivAt (fun ψ ↦ Ψfn (ψ, x.2)) (Mker (x.2, x.1)) x.1 := fun x hx ↦ by
    have hcont : Continuous fun u ↦ Mker (x.2, u) :=
      hMker_sm.continuousOn.comp_continuous (Continuous.prodMk_right x.2)
        fun _ ↦ ⟨hx.2, trivial⟩
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x.1)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hΨfn_fderiv_pos : ∀ x ∈ univ ×ˢ sdCone, 0 < fderiv ℝ Ψfn x (1, 0) := fun x hx ↦ by
    have hd : DifferentiableAt ℝ Ψfn x :=
      (hΨfn_sm.contDiffAt ((isOpen_univ.prod isOpen_sdCone).mem_nhds hx)).differentiableAt
        (by simp)
    rw [(hasDerivAt_fst_coord hd).unique (hΨfn_deriv x hx)]
    exact hMker_pos (x.2, x.1) ⟨hx.2, trivial⟩
  have hΨfn_mono : ∀ q : ℝ × ℝ,
      StrictMonoOn (fun ψ ↦ Ψfn (ψ, q)) {ψ | (ψ, q) ∈ univ ×ˢ sdCone} := fun q ↦ by
    by_cases hq : q ∈ sdCone
    · have hset : {ψ : ℝ | (ψ, q) ∈ univ ×ˢ sdCone} = univ := by ext ψ; simp [hq]
      rw [hset]
      refine (strictMono_of_deriv_pos fun ψ ↦ ?_).strictMonoOn univ
      rw [(hΨfn_deriv (ψ, q) ⟨trivial, hq⟩).deriv]
      exact hMker_pos (q, ψ) ⟨hq, trivial⟩
    · have hset : {ψ : ℝ | (ψ, q) ∈ univ ×ˢ sdCone} = ∅ := by ext ψ; simp [hq]
      rw [hset]; exact fun _ ha ↦ False.elim ha
  have hΨfn_shift : ∀ q ∈ sdCone, ∀ ψ (k : ℤ),
      Ψfn (ψ + k * (2 * Real.pi), q) = Ψfn (ψ, q) + k * (2 * Real.pi) := fun q hq ψ k ↦ by
    have h2pi : ∀ η, Ψfn (η + 2 * Real.pi, q) = Ψfn (η, q) + 2 * Real.pi := fun η ↦ by
      have hcont : Continuous fun u ↦ Mker (q, u) :=
        hMker_sm.continuousOn.comp_continuous (Continuous.prodMk_right q) fun _ ↦ ⟨hq, trivial⟩
      have hper : Function.Periodic (fun u ↦ Mker (q, u)) (2 * Real.pi) := fun u ↦ by
        simp only [Mker]
        rw [hSderivE_per (Efn q, (q.2, u)) (hE_spec q hq).1]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 η) (hcont.intervalIntegrable η (η + 2 * Real.pi))
      have hsh := hper.intervalIntegral_add_eq η 0
      rw [zero_add, hMker_int_2pi q hq] at hsh
      exact hadj.symm.trans (by rw [hsh])
    exact shift_two_pi_int (fun η ↦ Ψfn (η, q)) (2 * Real.pi) h2pi ψ k
  have hΨfn_surj : univ ×ˢ sdCone ⊆
      (fun x : ℝ × (ℝ × ℝ) ↦ (Ψfn x, x.2)) '' (univ ×ˢ sdCone) := by
    rintro ⟨η, q⟩ ⟨_, hq⟩
    have hcont : Continuous fun ψ ↦ Ψfn (ψ, q) :=
      hΨfn_sm.continuousOn.comp_continuous (Continuous.prodMk_left q) fun _ ↦ ⟨trivial, hq⟩
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (|η - Ψfn (0, q)| / (2 * Real.pi))
    have h2piN : |η - Ψfn (0, q)| < N * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hN
    have hlow : Ψfn (-(N : ℝ) * (2 * Real.pi), q) ≤ η := by
      have hsh := hΨfn_shift q hq 0 (-(N : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at hsh
      linarith [(abs_lt.mp h2piN).1]
    have hhigh : η ≤ Ψfn ((N : ℝ) * (2 * Real.pi), q) := by
      have hsh := hΨfn_shift q hq 0 (N : ℤ)
      simp only [zero_add, Int.cast_natCast] at hsh
      linarith [(abs_lt.mp h2piN).2]
    have hspan : -(N : ℝ) * (2 * Real.pi) ≤ (N : ℝ) * (2 * Real.pi) := by
      have : 0 ≤ (N : ℝ) * (2 * Real.pi) := by positivity
      linarith
    obtain ⟨ψ, _, hψ_eq⟩ := intermediate_value_Icc hspan hcont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨(ψ, q), ⟨trivial, hq⟩, Prod.ext hψ_eq rfl⟩
  obtain ⟨ψinv, hψinv_sm, hψinv_spec, _, _⟩ :=
    exists_smooth_partial_inv (isOpen_univ.prod isOpen_sdCone) hΨfn_sm hΨfn_fderiv_pos
      hΨfn_mono hΨfn_surj
  refine ⟨Scomp, Φtilde, Ψfn, ψinv, hScomp_sm, fun _ _ _ ↦ rfl,
    hΦtilde_sm, fun _ _ _ ↦ rfl, hΦtilde_per, fun q hq ψ ↦ ?_,
    hψinv_sm, fun η q hq ↦ (hψinv_spec (η, q) ⟨trivial, hq⟩).2⟩
  have hdΦ : DifferentiableAt ℝ Φtilde (q, ψ) :=
    (hΦtilde_sm.contDiffAt ((isOpen_sdCone.prod isOpen_univ).mem_nhds
      ⟨hq, trivial⟩)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun s : ℝ ↦ ((s, q.2), ψ))
      (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)).prod (0 : ℝ →L[ℝ] ℝ)) q.1 :=
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).prodMk (hasFDerivAt_const ψ q.1)
  have hdir0 := (hdΦ.hasFDerivAt.comp q.1 h1).hasDerivAt
  have hdir : HasDerivAt (fun s ↦ Φtilde ((s, q.2), ψ))
      (fderiv ℝ Φtilde (q, ψ) ((1, 0), 0)) q.1 :=
    hdir0.congr_deriv (by simp)
  have hunc1 : ContDiffOn ℝ 1 (Function.uncurry fun s u ↦ Scomp ((s, q.2), u))
      (Ioi |q.2| ×ˢ [[(0 : ℝ), ψ]]) :=
    (hScomp_sm.of_le (m := (1 : ℕ∞)) (by simp)).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun r (hr : r ∈ Ioi |q.2| ×ˢ [[(0 : ℝ), ψ]]) ↦ ⟨hr.1, trivial⟩
  have hq1_mem : q.1 ∈ Ioi |q.2| := hq
  have hfderiv_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioi.mem_nhds hq1_mem) hunc1
  have hpt_deriv : ∀ u : ℝ,
      HasDerivAt (fun s ↦ Scomp ((s, q.2), u)) (Mker (q, u) - 1) q.1 := fun u ↦ by
    have hd1 := (hS_hasDerivE (Efn q, (q.2, u)) (hE_spec q hq).1).comp q.1 (hE_hasDerivS q hq)
    have hd1' : HasDerivAt (fun s ↦ Sfn (Efn (s, q.2), (q.2, u))) (Mker (q, u)) q.1 := hd1
    have hd2 : HasDerivAt (fun s : ℝ ↦ s) 1 q.1 := hasDerivAt_id q.1
    exact hd1'.sub hd2
  have hL : ∀ y : ℝ, (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry y =
      ContinuousLinearMap.toSpanSingleton ℝ y := fun y ↦ by simp
  have hcongr_int : (∫ u in (0 : ℝ)..ψ, fderiv ℝ (fun s ↦ Scomp ((s, q.2), u)) q.1) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (∫ u in (0 : ℝ)..ψ, (Mker (q, u) - 1)) := by
    have hrew : ∀ u, fderiv ℝ (fun s ↦ Scomp ((s, q.2), u)) q.1 =
        (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry
          (Mker (q, u) - 1) := fun u ↦
      (hpt_deriv u).hasFDerivAt.fderiv.trans (hL _).symm
    simp_rw [hrew]
    exact
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearIsometry.intervalIntegral_comp_comm
        _).trans (hL _)
  rw [hcongr_int] at hfderiv_int
  have hd_int : HasDerivAt (fun s ↦ Φtilde ((s, q.2), ψ))
      (∫ u in (0 : ℝ)..ψ, (Mker (q, u) - 1)) q.1 :=
    hfderiv_int.hasDerivAt.congr_deriv (by simp)
  have hcont_M : Continuous fun u ↦ Mker (q, u) :=
    hMker_sm.continuousOn.comp_continuous (Continuous.prodMk_right q) fun _ ↦ ⟨hq, trivial⟩
  rw [hdir.unique hd_int, intervalIntegral.integral_sub (hcont_M.intervalIntegrable 0 ψ)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private noncomputable def sdCLM : E2 →L[ℝ] ℝ × ℝ :=
  (((1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)) :
      E2 →L[ℝ] ℝ)).prod
    (((1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2)) :
      E2 →L[ℝ] ℝ))

private noncomputable def sumCLM : E2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)

private noncomputable def onesE2 : E2 := pairToEuc2 (1, 1)

private def posE2 : Set E2 := {J | ∀ i, 0 < J i}

private lemma sdCLM_apply (J : E2) : sdCLM J = ((J 0 + J 1) / 2, (J 0 - J 1) / 2) := by
  have hp0 : EuclideanSpace.proj (0 : Fin 2) J = J 0 := rfl
  have hp1 : EuclideanSpace.proj (1 : Fin 2) J = J 1 := rfl
  dsimp [sdCLM]; ext <;> simp [hp0, hp1] <;> ring

private lemma sumCLM_apply (α : E2) : sumCLM α = α 0 + α 1 := rfl

private lemma sumCLM_eq_inner (w : E2) : sumCLM w = ⟪w, onesE2⟫_ℝ := by
  rw [inner_euc2_eq, onesE2, pairToEuc2_apply_zero, pairToEuc2_apply_one, mul_one, mul_one]; rfl

private lemma isOpen_posE2 : IsOpen posE2 := by
  have heq : posE2 = ⋂ i : Fin 2, {J : E2 | 0 < J i} := by ext J; simp [posE2]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

private lemma sdCLM_mapsTo : MapsTo sdCLM posE2 sdCone := fun J hJ ↦ by
  change |(sdCLM J).2| < (sdCLM J).1
  rw [sdCLM_apply]
  have h0 := hJ 0; have h1 := hJ 1
  rw [abs_lt]; constructor <;> linarith

private lemma exists_toric_gGrad
    {Φtilde : (ℝ × ℝ) × ℝ → ℝ} {Ψfn : ℝ × (ℝ × ℝ) → ℝ}
    (hΦtilde_sm : ContDiffOn ℝ ∞ Φtilde (sdCone ×ˢ univ))
    (hΦtilde_per : ∀ q ∈ sdCone, ∀ ψ (k : ℤ), Φtilde (q, ψ + k * (2 * Real.pi)) = Φtilde (q, ψ))
    (hΦtilde_derivS : ∀ q ∈ sdCone, ∀ ψ : ℝ,
      fderiv ℝ Φtilde (q, ψ) ((1, 0), 0) = Ψfn (ψ, q) - ψ) :
    ∃ (Φact : E2 × ℝ → ℝ) (gGrad : E2 × ℝ → E2),
      ContDiffOn ℝ ∞ Φact (posE2 ×ˢ univ) ∧
      (∀ r, Φact r = Φtilde (sdCLM r.1, r.2)) ∧
      ContDiffOn ℝ ∞ gGrad (posE2 ×ˢ univ) ∧
      (∀ r (v : E2), ⟪gGrad r, v⟫_ℝ = fderiv ℝ Φact r (v, 0)) ∧
      (∀ J ∈ posE2, ∀ ψ : ℝ, sumCLM (gGrad (J, ψ)) = Ψfn (ψ, sdCLM J) - ψ) ∧
      (∀ J ∈ posE2, ∀ ψ (k : ℤ), gGrad (J, ψ + k * (2 * Real.pi)) = gGrad (J, ψ)) := by
  let Φact : E2 × ℝ → ℝ := fun r ↦ Φtilde (sdCLM r.1, r.2)
  have hΦact_sm : ContDiffOn ℝ ∞ Φact (posE2 ×ˢ univ) :=
    hΦtilde_sm.comp ((sdCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun r hr ↦ ⟨sdCLM_mapsTo hr.1, trivial⟩
  let gGrad : E2 × ℝ → E2 := fun r ↦
    (InnerProductSpace.toDual ℝ E2).symm
      ((fderiv ℝ Φact r).comp (ContinuousLinearMap.inl ℝ E2 ℝ))
  have hgGrad_sm : ContDiffOn ℝ ∞ gGrad (posE2 ×ˢ univ) := by
    let T : ((E2 × ℝ) →L[ℝ] ℝ) →L[ℝ] E2 :=
      (InnerProductSpace.toDual ℝ E2).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ E2 (E2 × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E2 ℝ))
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Φact) (posE2 ×ˢ univ) := fun r hr ↦
      ((hΦact_sm.contDiffAt ((isOpen_posE2.prod isOpen_univ).mem_nhds hr)).fderiv_right
        (by simp)).contDiffWithinAt
    exact T.contDiff.comp_contDiffOn hfd
  have hgGrad_inner : ∀ r (v : E2), ⟪gGrad r, v⟫_ℝ = fderiv ℝ Φact r (v, 0) := fun r v ↦ by
    simp [gGrad]
  have hgGrad_sum : ∀ J ∈ posE2, ∀ ψ : ℝ,
      sumCLM (gGrad (J, ψ)) = Ψfn (ψ, sdCLM J) - ψ := fun J hJ ψ ↦ by
    rw [sumCLM_eq_inner, hgGrad_inner]
    have hdΦt : DifferentiableAt ℝ Φtilde (sdCLM J, ψ) :=
      (hΦtilde_sm.contDiffAt ((isOpen_sdCone.prod isOpen_univ).mem_nhds
        ⟨sdCLM_mapsTo hJ, trivial⟩)).differentiableAt (by simp)
    have hmap_fd :=
      (sdCLM.hasFDerivAt.comp (J, ψ) (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt
    have hfd_act := hdΦt.hasFDerivAt.comp (J, ψ) hmap_fd
    have hfd_act' : HasFDerivAt Φact _ (J, ψ) := hfd_act
    rw [hfd_act'.fderiv, ContinuousLinearMap.comp_apply]
    have hsd_ones : sdCLM onesE2 = (1, 0) := by
      rw [sdCLM_apply]; simp [onesE2, pairToEuc2_apply_zero, pairToEuc2_apply_one]
    have harg : ((sdCLM.comp (ContinuousLinearMap.fst ℝ E2 ℝ)).prod
        (ContinuousLinearMap.snd ℝ E2 ℝ)) (onesE2, 0) = ((1, 0), 0) := by
      simp [hsd_ones]
    rw [harg, hΦtilde_derivS (sdCLM J) (sdCLM_mapsTo hJ) ψ]
  have hgGrad_per : ∀ J ∈ posE2, ∀ ψ (k : ℤ),
      gGrad (J, ψ + k * (2 * Real.pi)) = gGrad (J, ψ) := fun J hJ ψ k ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [hgGrad_inner, hgGrad_inner]
    have hev : (fun J' ↦ Φact (J', ψ + k * (2 * Real.pi))) =ᶠ[𝓝 J] fun J' ↦ Φact (J', ψ) :=
      Filter.eventuallyEq_of_mem (isOpen_posE2.mem_nhds hJ) fun J' hJ' ↦
        hΦtilde_per (sdCLM J') (sdCLM_mapsTo hJ') ψ k
    have hd1 : DifferentiableAt ℝ Φact (J, ψ + k * (2 * Real.pi)) :=
      (hΦact_sm.contDiffAt ((isOpen_posE2.prod isOpen_univ).mem_nhds
        ⟨hJ, trivial⟩)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Φact (J, ψ) :=
      (hΦact_sm.contDiffAt ((isOpen_posE2.prod isOpen_univ).mem_nhds
        ⟨hJ, trivial⟩)).differentiableAt (by simp)
    have hinl1 : HasFDerivAt (fun J' : E2 ↦ (J', ψ + k * (2 * Real.pi)))
        (ContinuousLinearMap.inl ℝ E2 ℝ) J :=
      (hasFDerivAt_id J).prodMk (hasFDerivAt_const _ J)
    have hinl2 : HasFDerivAt (fun J' : E2 ↦ (J', ψ))
        (ContinuousLinearMap.inl ℝ E2 ℝ) J :=
      (hasFDerivAt_id J).prodMk (hasFDerivAt_const _ J)
    have hcomp1 := hd1.hasFDerivAt.comp J hinl1
    have hcomp2 := hd2.hasFDerivAt.comp J hinl2
    have hcomp1' : HasFDerivAt (fun J' ↦ Φact (J', ψ + k * (2 * Real.pi))) _ J := hcomp1
    have hcomp2' : HasFDerivAt (fun J' ↦ Φact (J', ψ)) _ J := hcomp2
    have hfdeq : fderiv ℝ (fun J' ↦ Φact (J', ψ + k * (2 * Real.pi))) J =
        fderiv ℝ (fun J' ↦ Φact (J', ψ)) J := hev.fderiv_eq
    rw [hcomp1'.fderiv, hcomp2'.fderiv] at hfdeq
    simpa using DFunLike.congr_fun hfdeq v
  exact ⟨Φact, gGrad, hΦact_sm, fun _ ↦ rfl, hgGrad_sm, hgGrad_inner, hgGrad_sum, hgGrad_per⟩

private lemma exists_toric_W
    {Scomp Φtilde : (ℝ × ℝ) × ℝ → ℝ} {Φact : E2 × ℝ → ℝ} {gGrad : E2 × ℝ → E2}
    (hScomp_sm : ContDiffOn ℝ ∞ Scomp (sdCone ×ˢ univ))
    (hΦtilde_eq : ∀ q ∈ sdCone, ∀ ψ : ℝ, Φtilde (q, ψ) = ∫ u in (0 : ℝ)..ψ, Scomp (q, u))
    (hΦact_sm : ContDiffOn ℝ ∞ Φact (posE2 ×ˢ univ))
    (hΦact_eq : ∀ r, Φact r = Φtilde (sdCLM r.1, r.2))
    (hgGrad_inner : ∀ r (v : E2), ⟪gGrad r, v⟫_ℝ = fderiv ℝ Φact r (v, 0)) :
    ∃ W : E2 × E2 → ℝ,
      ContDiffOn ℝ ∞ W posActionsSet ∧
      (∀ z ∈ posActionsSet, genGradFst W z = z.2 + gGrad (z.1, sumCLM z.2)) ∧
      (∀ z ∈ posActionsSet,
        genGradSnd W z = z.1 + (Scomp (sdCLM z.1, sumCLM z.2)) • onesE2) := by
  let W : E2 × E2 → ℝ := fun z ↦ ⟪z.1, z.2⟫_ℝ + Φact (z.1, sumCLM z.2)
  have hpos_mem : ∀ {z : E2 × E2}, z ∈ posActionsSet → z.1 ∈ posE2 := fun hz ↦ by
    rwa [posActionsSet_def] at hz
  have hW_sm : ContDiffOn ℝ ∞ W posActionsSet := by
    have hinn : ContDiff ℝ ∞ (fun z : E2 × E2 ↦ ⟪z.1, z.2⟫_ℝ) :=
      isBoundedBilinearMap_inner.contDiff
    have hc_arg : ContDiff ℝ ∞ (fun z : E2 × E2 ↦ (z.1, sumCLM z.2)) :=
      contDiff_fst.prodMk (sumCLM.contDiff.comp contDiff_snd)
    have hc_phi := hΦact_sm.comp hc_arg.contDiffOn
      fun z (hz : z ∈ posActionsSet) ↦ ⟨hpos_mem hz, trivial⟩
    exact hinn.contDiffOn.add hc_phi
  have hW_grad1 : ∀ z ∈ posActionsSet,
      genGradFst W z = z.2 + gGrad (z.1, sumCLM z.2) := fun z hz ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_genGradFst, inner_add_left, hgGrad_inner]
    have hd_phi : DifferentiableAt ℝ Φact (z.1, sumCLM z.2) :=
      (hΦact_sm.contDiffAt ((isOpen_posE2.prod isOpen_univ).mem_nhds
        ⟨hpos_mem hz, trivial⟩)).differentiableAt (by simp)
    have hd_inn :=
      HasFDerivAt.inner ℝ (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt
        (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt (x := z)
    have hd_arg := (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt (x := z) |>.prodMk
      (sumCLM.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt)
    have hd_comp := hd_phi.hasFDerivAt.comp z hd_arg
    have hd_W : HasFDerivAt W _ z := hd_inn.add hd_comp
    rw [hd_W.fderiv]
    simp [real_inner_comm]
  have hW_grad2 : ∀ z ∈ posActionsSet,
      genGradSnd W z = z.1 + (Scomp (sdCLM z.1, sumCLM z.2)) • onesE2 := fun z hz ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_genGradSnd, inner_add_left, real_inner_smul_left]
    have hcont_Sc : Continuous fun u ↦ Scomp (sdCLM z.1, u) :=
      hScomp_sm.continuousOn.comp_continuous (Continuous.prodMk_right (sdCLM z.1))
        fun _ ↦ ⟨sdCLM_mapsTo (hpos_mem hz), trivial⟩
    have hftc0 : HasDerivAt (fun ψ ↦ ∫ u in (0 : ℝ)..ψ, Scomp (sdCLM z.1, u))
        (Scomp (sdCLM z.1, sumCLM z.2)) (sumCLM z.2) :=
      intervalIntegral.integral_hasDerivAt_right (hcont_Sc.intervalIntegrable 0 (sumCLM z.2))
        hcont_Sc.stronglyMeasurable.stronglyMeasurableAtFilter hcont_Sc.continuousAt
    have hftc : HasDerivAt (fun ψ ↦ Φact (z.1, ψ)) (Scomp (sdCLM z.1, sumCLM z.2))
        (sumCLM z.2) := by
      have heq_f : (fun ψ ↦ Φact (z.1, ψ)) = fun ψ ↦ ∫ u in (0 : ℝ)..ψ, Scomp (sdCLM z.1, u) :=
        funext fun ψ ↦ (hΦact_eq (z.1, ψ)).trans
          (hΦtilde_eq (sdCLM z.1) (sdCLM_mapsTo (hpos_mem hz)) ψ)
      rwa [heq_f]
    have hdW : DifferentiableAt ℝ W z :=
      (hW_sm.contDiffAt (isOpen_posActionsSet.mem_nhds hz)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun α : E2 ↦ (z.1, α))
        ((0 : E2 →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ E2)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hdir0 := hdW.hasFDerivAt.comp z.2 h1
    have hdir1 : HasFDerivAt (fun α : E2 ↦ W (z.1, α)) _ z.2 := hdir0
    have hd_inn2 : HasFDerivAt (fun α : E2 ↦ ⟪z.1, α⟫_ℝ) (InnerProductSpace.toDual ℝ E2 z.1) z.2 :=
      (HasFDerivAt.inner ℝ (hasFDerivAt_const z.1 z.2) (hasFDerivAt_id z.2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp)
    have hd_phi2 : HasFDerivAt (fun α : E2 ↦ Φact (z.1, sumCLM α))
        ((Scomp (sdCLM z.1, sumCLM z.2)) • sumCLM) z.2 :=
      HasDerivAt.comp_hasFDerivAt z.2 hftc sumCLM.hasFDerivAt
    have hfdeq := hdir1.unique (hd_inn2.add hd_phi2)
    have hv := DFunLike.congr_fun hfdeq v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, add_apply, InnerProductSpace.toDual_apply_apply,
      smul_apply, smul_eq_mul] at hv
    rw [hv, sumCLM_eq_inner v, real_inner_comm v onesE2]
  exact ⟨W, hW_sm, hW_grad1, hW_grad2⟩

private lemma int_mul_two_pi_eq_zero {a b : ℝ} {m : ℤ}
    (ha : a ∈ Ioo 0 (2 * Real.pi)) (hb : b ∈ Ioo 0 (2 * Real.pi))
    (h : a = b + m * (2 * Real.pi)) : m = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hm_le := mul_le_mul_of_nonneg_right hle h2pi
    linarith [ha.1, hb.2, h, hm_le]
  · have hge : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
    have hm_ge := mul_le_mul_of_nonneg_right hge h2pi
    linarith [ha.2, hb.1, h, hm_ge]

private lemma exists_generating_symp {p δ : ℝ}
    {Sfn SderivE : ℝ × (ℝ × ℝ) → ℝ} {Efn : ℝ × ℝ → ℝ}
    {Scomp Φtilde : (ℝ × ℝ) × ℝ → ℝ} {Ψfn ψinv : ℝ × (ℝ × ℝ) → ℝ}
    (hS_sm : ContDiffOn ℝ ∞ Sfn (energyAngDom p δ))
    (hS_spec : ∀ x ∈ energyAngDom p δ,
      |x.2.1| < Sfn x ∧ reducedLpHamiltonian p δ (Sfn x, x.2) = x.1)
    (hS_per : ∀ x ∈ energyAngDom p δ, Sfn (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = Sfn x)
    (hS_hasDerivE : ∀ x ∈ energyAngDom p δ, HasDerivAt (fun w ↦ Sfn (w, x.2)) (SderivE x) x.1)
    (hSderivE_pos : ∀ x ∈ energyAngDom p δ, 0 < SderivE x)
    (hE_spec : ∀ q ∈ sdCone, (Efn q, q.2) ∈ energyDom p δ ∧ avgAction Sfn (Efn q, q.2) = q.1)
    (hScomp_sm : ContDiffOn ℝ ∞ Scomp (sdCone ×ˢ univ))
    (hScomp_eq : ∀ q ∈ sdCone, ∀ u : ℝ, Scomp (q, u) = Sfn (Efn q, (q.2, u)) - q.1)
    (hΦtilde_sm : ContDiffOn ℝ ∞ Φtilde (sdCone ×ˢ univ))
    (hΦtilde_eq : ∀ q ∈ sdCone, ∀ ψ : ℝ, Φtilde (q, ψ) = ∫ u in (0 : ℝ)..ψ, Scomp (q, u))
    (hΦtilde_per : ∀ q ∈ sdCone, ∀ ψ (k : ℤ), Φtilde (q, ψ + k * (2 * Real.pi)) = Φtilde (q, ψ))
    (hΦtilde_derivS : ∀ q ∈ sdCone, ∀ ψ : ℝ, fderiv ℝ Φtilde (q, ψ) ((1, 0), 0) = Ψfn (ψ, q) - ψ)
    (hψinv_sm : ContDiffOn ℝ ∞ ψinv (univ ×ˢ sdCone))
    (hψinv_eq : ∀ η : ℝ, ∀ q ∈ sdCone, Ψfn (ψinv (η, q), q) = η)
    (c : ℝ) :
    ∃ genMap : E2 × E2 → E2 × E2,
      (TauCeti.stdSymplecticForm (V := E2)).IsSymplecticEmbeddingOn
        (openToricActionSimplex 2 c) posActionsSet genMap ∧
      InjOn (polarActionAngleMap ∘ genMap) (openToricActionSimplex 2 c) ∧
      (∀ z ∈ posActionsSet,
        let q := sdCLM z.1
        let Sval := Sfn (Efn q, (q.2, sumCLM (genMap z).2))
        (genMap z).1 0 = Sval + q.2 ∧ (genMap z).1 1 = Sval - q.2) := by
  obtain ⟨Φact, gGrad, hΦact_sm, hΦact_eq, hgGrad_sm, hgGrad_inner, hgGrad_sum, hgGrad_per⟩ :=
    exists_toric_gGrad hΦtilde_sm hΦtilde_per hΦtilde_derivS
  obtain ⟨W, hW_sm, hW_grad1, hW_grad2⟩ :=
    exists_toric_W hScomp_sm hΦtilde_eq hΦact_sm hΦact_eq hgGrad_inner
  have hpos_mem : ∀ {z : E2 × E2}, z ∈ posActionsSet → z.1 ∈ posE2 := fun hz ↦ by
    rwa [posActionsSet_def] at hz
  obtain ⟨Rmap, hR_sm, hR_maps, hR_right⟩ :
      ∃ Rmap : E2 × E2 → E2 × E2,
        ContDiffOn ℝ ∞ Rmap posActionsSet ∧
        MapsTo Rmap posActionsSet posActionsSet ∧
        (∀ z ∈ posActionsSet, genAngleMap W (Rmap z) = z) := by
    let Rmap : E2 × E2 → E2 × E2 := fun z ↦
      (z.1, z.2 - gGrad (z.1, ψinv (sumCLM z.2, sdCLM z.1)))
    have hR_sm : ContDiffOn ℝ ∞ Rmap posActionsSet := by
      have hc_psi_arg : ContDiff ℝ ∞ (fun z : E2 × E2 ↦ (sumCLM z.2, sdCLM z.1)) :=
        (sumCLM.contDiff.comp contDiff_snd).prodMk (sdCLM.contDiff.comp contDiff_fst)
      have hc_psi := hψinv_sm.comp hc_psi_arg.contDiffOn
        fun z (hz : z ∈ posActionsSet) ↦ ⟨trivial, sdCLM_mapsTo (hpos_mem hz)⟩
      have hc_g_arg := contDiffOn_fst.prodMk hc_psi
      have hc_g := hgGrad_sm.comp hc_g_arg fun z (hz : z ∈ posActionsSet) ↦ ⟨hpos_mem hz, trivial⟩
      exact contDiffOn_fst.prodMk (contDiffOn_snd.sub hc_g)
    have hR_maps : MapsTo Rmap posActionsSet posActionsSet := fun z hz ↦ by
      rw [posActionsSet_def]; change ∀ i, 0 < z.1 i; exact hpos_mem hz
    have hR_sum : ∀ z ∈ posActionsSet,
        sumCLM (Rmap z).2 = ψinv (sumCLM z.2, sdCLM z.1) := fun z hz ↦ by
      set ψ := ψinv (sumCLM z.2, sdCLM z.1)
      change sumCLM (z.2 - gGrad (z.1, ψ)) = ψ
      rw [map_sub, hgGrad_sum z.1 (hpos_mem hz) ψ,
        hψinv_eq (sumCLM z.2) (sdCLM z.1) (sdCLM_mapsTo (hpos_mem hz))]
      ring
    have hR_right : ∀ z ∈ posActionsSet, genAngleMap W (Rmap z) = z := fun z hz ↦ by
      rw [genAngleMap_def, hW_grad1 (Rmap z) (hR_maps hz), hR_sum z hz]
      dsimp [Rmap]; ext <;> simp
    exact ⟨Rmap, hR_sm, hR_maps, hR_right⟩
  have hR_fst : ∀ z ∈ posActionsSet, (Rmap z).1 = z.1 := fun z hz ↦ by
    have h := congr_arg Prod.fst (hR_right z hz)
    simpa [genAngleMap_def] using h
  obtain ⟨genMap, hgen_eq⟩ :
      ∃ genMap : E2 × E2 → E2 × E2, ∀ z, genMap z = genActionMap W (Rmap z) :=
    ⟨genActionMap W ∘ Rmap, fun _ ↦ rfl⟩
  have hgenMap_coords : ∀ z ∈ posActionsSet,
      let q := sdCLM z.1
      let α := (Rmap z).2
      let Sval := Sfn (Efn q, (q.2, sumCLM α))
      (genMap z).1 0 = Sval + q.2 ∧ (genMap z).1 1 = Sval - q.2 ∧ (genMap z).2 = α := by
    intro z hz q α Sval
    have hact : genMap z = (genGradSnd W (Rmap z), α) := by
      rw [hgen_eq z, genActionMap_def]
    have hg2 := hW_grad2 (Rmap z) (hR_maps hz)
    rw [hR_fst z hz] at hg2
    change genGradSnd W (Rmap z) = z.1 + (Scomp (q, sumCLM α)) • onesE2 at hg2
    have hq_def : q = ((z.1 0 + z.1 1) / 2, (z.1 0 - z.1 1) / 2) := sdCLM_apply z.1
    have hsc : Scomp (q, sumCLM α) = Sval - q.1 := hScomp_eq q (sdCLM_mapsTo (hpos_mem hz)) _
    have hfst : (genMap z).1 = genGradSnd W (Rmap z) := (Prod.ext_iff.mp hact).1
    have hsnd : (genMap z).2 = α := (Prod.ext_iff.mp hact).2
    refine ⟨?_, ?_, hsnd⟩
    · rw [hfst, hg2, hsc]
      simp only [PiLp.add_apply, PiLp.smul_apply, onesE2, pairToEuc2_apply_zero, smul_eq_mul,
        mul_one, hq_def]
      ring
    · rw [hfst, hg2, hsc]
      simp only [PiLp.add_apply, PiLp.smul_apply, onesE2, pairToEuc2_apply_one, smul_eq_mul,
        mul_one, hq_def]
      ring
  have hgenMap_maps : MapsTo genMap posActionsSet posActionsSet := fun z hz ↦ by
    obtain ⟨h0, h1, _⟩ := hgenMap_coords z hz
    have hgt : |(sdCLM z.1).2| <
        Sfn (Efn (sdCLM z.1), ((sdCLM z.1).2, sumCLM (Rmap z).2)) :=
      (hS_spec (Efn (sdCLM z.1), ((sdCLM z.1).2, sumCLM (Rmap z).2))
        (hE_spec (sdCLM z.1) (sdCLM_mapsTo (hpos_mem hz))).1).1
    rcases abs_lt.mp hgt with ⟨hl, hr⟩
    rw [posActionsSet_def]
    intro i; fin_cases i <;> dsimp at h0 h1 ⊢ <;> linarith
  have hU_sub : openToricActionSimplex 2 c ⊆ posActionsSet := fun z hz ↦ by
    rw [posActionsSet_def]; exact (mem_openToricActionSimplex_iff.mp hz).1
  have hFfull_inj_polar : InjOn (polarActionAngleMap ∘ genMap) (openToricActionSimplex 2 c) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hp1 : z₁ ∈ posActionsSet := hU_sub hz₁
    have hp2 : z₂ ∈ posActionsSet := hU_sub hz₂
    obtain ⟨hI_eq, hα_sh⟩ := polarActionAngleMap_eq_iff
      (hgenMap_maps hp1) (hgenMap_maps hp2) heq
    obtain ⟨c10, c11, c12⟩ := hgenMap_coords z₁ hp1
    obtain ⟨c20, c21, c22⟩ := hgenMap_coords z₂ hp2
    obtain ⟨m0, hm0⟩ := hα_sh 0
    obtain ⟨m1, hm1⟩ := hα_sh 1
    rw [c12, c22] at hm0 hm1
    have hI0 : (genMap z₁).1 0 = (genMap z₂).1 0 := by rw [hI_eq]
    have hI1 : (genMap z₁).1 1 = (genMap z₂).1 1 := by rw [hI_eq]
    rw [c10, c20] at hI0; rw [c11, c21] at hI1
    set q₁ := sdCLM z₁.1; set q₂ := sdCLM z₂.1
    set ψ₂ := sumCLM (Rmap z₂).2
    have hD_eq : q₁.2 = q₂.2 := by linarith
    have hSval_eq : Sfn (Efn q₁, (q₁.2, sumCLM (Rmap z₁).2)) =
        Sfn (Efn q₂, (q₂.2, ψ₂)) := by linarith
    have hsum_sh : sumCLM (Rmap z₁).2 = ψ₂ + (m0 + m1 : ℤ) * (2 * Real.pi) := by
      change (Rmap z₁).2 0 + (Rmap z₁).2 1 = ((Rmap z₂).2 0 + (Rmap z₂).2 1) + _
      rw [hm0, hm1]; push_cast; ring
    have hper_int : ∀ (E D ψ : ℝ), (E, D) ∈ energyDom p δ → ∀ k : ℤ,
        Sfn (E, (D, ψ + k * (2 * Real.pi))) = Sfn (E, (D, ψ)) := fun E D ψ hED k ↦ by
      simpa using shift_two_pi_int (fun η ↦ Sfn (E, (D, η))) 0
        (fun η ↦ by simpa using hS_per (E, (D, η)) hED) ψ k
    rw [hsum_sh, hper_int (Efn q₁) q₁.2 ψ₂
      (hE_spec q₁ (sdCLM_mapsTo (hpos_mem hp1))).1 (m0 + m1), hD_eq] at hSval_eq
    set Emin2 := 2 * (2 * |q₂.2| + δ ^ 2) ^ (p / 2)
    have hcont_E : ContinuousOn (fun w ↦ Sfn (w, (q₂.2, ψ₂))) (Ioi Emin2) :=
      hS_sm.continuousOn.comp (Continuous.prodMk_left (q₂.2, ψ₂)).continuousOn fun w hw ↦ hw
    have hmono_E : StrictMonoOn (fun w ↦ Sfn (w, (q₂.2, ψ₂))) (Ioi Emin2) :=
      strictMonoOn_of_deriv_pos (convex_Ioi Emin2) hcont_E fun w hw ↦ by
        rw [interior_Ioi] at hw
        rw [(hS_hasDerivE (w, (q₂.2, ψ₂)) hw).deriv]
        exact hSderivE_pos _ hw
    have hE1_in : Efn q₁ ∈ Ioi Emin2 := by
      change Emin2 < Efn q₁; dsimp only [Emin2]; rw [← hD_eq]
      exact (hE_spec q₁ (sdCLM_mapsTo (hpos_mem hp1))).1
    have hE2_in : Efn q₂ ∈ Ioi Emin2 := (hE_spec q₂ (sdCLM_mapsTo (hpos_mem hp2))).1
    have hE_eq : Efn q₁ = Efn q₂ := hmono_E.injOn hE1_in hE2_in hSval_eq
    have hq1_fst : q₁.1 = q₂.1 := by
      rw [← (hE_spec q₁ (sdCLM_mapsTo (hpos_mem hp1))).2,
        ← (hE_spec q₂ (sdCLM_mapsTo (hpos_mem hp2))).2, hE_eq, hD_eq]
    have hJ_eq : z₁.1 = z₂.1 := by
      have hs1 := sdCLM_apply z₁.1; have hs2 := sdCLM_apply z₂.1
      have e1 : (z₁.1 0 + z₁.1 1) / 2 = (z₂.1 0 + z₂.1 1) / 2 := by
        have p1 := congr_arg Prod.fst hs1; have p2 := congr_arg Prod.fst hs2
        dsimp at p1 p2; rw [← p1, ← p2]; exact hq1_fst
      have e2 : (z₁.1 0 - z₁.1 1) / 2 = (z₂.1 0 - z₂.1 1) / 2 := by
        have p1 := congr_arg Prod.snd hs1; have p2 := congr_arg Prod.snd hs2
        dsimp at p1 p2; rw [← p1, ← p2]; exact hD_eq
      exact ext_euc2 (by linarith) (by linarith)
    have hθ_eq : ∀ i : Fin 2, z₁.2 i = z₂.2 i := fun i ↦ by
      have hr1 := congr_arg Prod.snd (hR_right z₁ hp1)
      have hr2 := congr_arg Prod.snd (hR_right z₂ hp2)
      simp only [genAngleMap_def] at hr1 hr2
      rw [hW_grad1 (Rmap z₁) (hR_maps hp1), hR_fst z₁ hp1] at hr1
      rw [hW_grad1 (Rmap z₂) (hR_maps hp2), hR_fst z₂ hp2] at hr2
      have hgi : (gGrad (z₁.1, sumCLM (Rmap z₁).2)) i = (gGrad (z₂.1, ψ₂)) i := by
        rw [hJ_eq, hsum_sh, hgGrad_per z₂.1 (hpos_mem hp2) ψ₂ (m0 + m1)]
      have hθ_sh : ∃ m : ℤ, z₁.2 i = z₂.2 i + m * (2 * Real.pi) := by
        fin_cases i <;> dsimp
        · refine ⟨m0, ?_⟩
          have p1 : z₁.2 0 = (Rmap z₁).2 0 + gGrad (z₁.1, sumCLM (Rmap z₁).2) 0 := by
            rw [← hr1]; rfl
          have p2 : z₂.2 0 = (Rmap z₂).2 0 + gGrad (z₂.1, ψ₂) 0 := by
            rw [← hr2]; rfl
          dsimp at hgi; rw [p1, p2, hm0, hgi]; ring
        · refine ⟨m1, ?_⟩
          have p1 : z₁.2 1 = (Rmap z₁).2 1 + gGrad (z₁.1, sumCLM (Rmap z₁).2) 1 := by
            rw [← hr1]; rfl
          have p2 : z₂.2 1 = (Rmap z₂).2 1 + gGrad (z₂.1, ψ₂) 1 := by
            rw [← hr2]; rfl
          dsimp at hgi; rw [p1, p2, hm1, hgi]; ring
      obtain ⟨m, hm⟩ := hθ_sh
      have hm_zero : m = 0 := int_mul_two_pi_eq_zero
        ((mem_openToricActionSimplex_iff.mp hz₁).2.1 i)
        ((mem_openToricActionSimplex_iff.mp hz₂).2.1 i) hm
      simp [hm, hm_zero]
    exact Prod.ext hJ_eq (ext_euc2 (hθ_eq 0) (hθ_eq 1))
  have hgen_inj_U : InjOn genMap (openToricActionSimplex 2 c) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hFfull_inj_polar hz₁ hz₂ (congr_arg polarActionAngleMap heq)
  have hgen_eq_comp : genMap = genActionMap W ∘ Rmap := funext hgen_eq
  have hgen_symp : (TauCeti.stdSymplecticForm (V := E2)).IsSymplecticEmbeddingOn
      (openToricActionSimplex 2 c) posActionsSet genMap := by
    rw [hgen_eq_comp]
    exact isSymplecticEmbeddingOn_of_generatingFunction
      (isOpen_openToricActionSimplex 2 _) isOpen_posActionsSet hW_sm
      (hR_sm.mono hU_sub) (hR_maps.mono_left hU_sub) (fun z hz ↦ hR_right z (hU_sub hz))
      (hgen_eq_comp ▸ hgenMap_maps.mono_left hU_sub) (hgen_eq_comp ▸ hgen_inj_U)
  refine ⟨genMap, hgen_symp, hFfull_inj_polar, fun z hz ↦ ?_⟩
  obtain ⟨c0, c1, c2⟩ := hgenMap_coords z hz
  rw [← c2] at c0 c1
  exact ⟨c0, c1⟩

private lemma exists_toric_genMap {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hδ_lt : 2 * (δ ^ 2) ^ (p / 2) < 1)
    (hbounds : ∀ S D ψ : ℝ, |D| ≤ S →
      2 * (2 * S + δ ^ 2) ^ (p / 2) ≤ reducedLpHamiltonian p δ (S, (D, ψ)) ∧
      reducedLpHamiltonian p δ (S, (D, ψ)) ≤
        2 * (2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2)) ^ (p / 2))
    {Sfn SderivE : ℝ × (ℝ × ℝ) → ℝ} {Efn : ℝ × ℝ → ℝ}
    {Scomp Φtilde : (ℝ × ℝ) × ℝ → ℝ} {Ψfn ψinv : ℝ × (ℝ × ℝ) → ℝ}
    (hS_sm : ContDiffOn ℝ ∞ Sfn (energyAngDom p δ))
    (hS_spec : ∀ x ∈ energyAngDom p δ,
      |x.2.1| < Sfn x ∧ reducedLpHamiltonian p δ (Sfn x, x.2) = x.1)
    (hS_per : ∀ x ∈ energyAngDom p δ, Sfn (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = Sfn x)
    (hS_zero_le : ∀ x ∈ energyAngDom p δ, Sfn (x.1, (0, x.2.2)) ≤ Sfn x)
    (hS_hasDerivE : ∀ x ∈ energyAngDom p δ, HasDerivAt (fun w ↦ Sfn (w, x.2)) (SderivE x) x.1)
    (hSderivE_pos : ∀ x ∈ energyAngDom p δ, 0 < SderivE x)
    (hSbar_mono : ∀ D : ℝ,
      StrictMonoOn (fun w ↦ avgAction Sfn (w, D)) {w | (w, D) ∈ energyDom p δ})
    (hE_spec : ∀ q ∈ sdCone, (Efn q, q.2) ∈ energyDom p δ ∧ avgAction Sfn (Efn q, q.2) = q.1)
    (hScomp_sm : ContDiffOn ℝ ∞ Scomp (sdCone ×ˢ univ))
    (hScomp_eq : ∀ q ∈ sdCone, ∀ u : ℝ, Scomp (q, u) = Sfn (Efn q, (q.2, u)) - q.1)
    (hΦtilde_sm : ContDiffOn ℝ ∞ Φtilde (sdCone ×ˢ univ))
    (hΦtilde_eq : ∀ q ∈ sdCone, ∀ ψ : ℝ, Φtilde (q, ψ) = ∫ u in (0 : ℝ)..ψ, Scomp (q, u))
    (hΦtilde_per : ∀ q ∈ sdCone, ∀ ψ (k : ℤ), Φtilde (q, ψ + k * (2 * Real.pi)) = Φtilde (q, ψ))
    (hΦtilde_derivS : ∀ q ∈ sdCone, ∀ ψ : ℝ, fderiv ℝ Φtilde (q, ψ) ((1, 0), 0) = Ψfn (ψ, q) - ψ)
    (hψinv_sm : ContDiffOn ℝ ∞ ψinv (univ ×ˢ sdCone))
    (hψinv_eq : ∀ η : ℝ, ∀ q ∈ sdCone, Ψfn (ψinv (η, q), q) = η) :
    (1, (0 : ℝ)) ∈ energyDom p δ ∧
    ∃ f : E2 × E2 → E2 × E2,
      (TauCeti.stdSymplecticForm (V := E2)).IsSymplecticEmbeddingOn
        (openToricActionSimplex 2 (4 * Real.pi * avgAction Sfn (1, 0)))
        {z | smoothedLpHamiltonian p δ z < 1} f := by
  have hp_pos : 0 < p := two_pos.trans_le hp
  have h10_mem : (1, (0 : ℝ)) ∈ energyDom p δ := by
    change 2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2) < 1
    simpa using hδ_lt
  let U_simp := openToricActionSimplex 2 (4 * Real.pi * avgAction Sfn (1, 0))
  obtain ⟨genMap, hgen_symp, hFfull_inj_polar, hgenMap_coords⟩ :=
    exists_generating_symp hS_sm hS_spec hS_per hS_hasDerivE hSderivE_pos hE_spec
      hScomp_sm hScomp_eq hΦtilde_sm hΦtilde_eq hΦtilde_per hΦtilde_derivS hψinv_sm hψinv_eq
      (4 * Real.pi * avgAction Sfn (1, 0))
  obtain ⟨hgen_sm, hgen_maps_U, _, hgen_pres⟩ :=
    TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hgen_symp
  have hpol_gen_symp : (TauCeti.stdSymplecticForm (V := E2)).IsSymplecticEmbeddingOn
      U_simp univ (polarActionAngleMap ∘ genMap) := by
    refine TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
      ⟨contDiffOn_polarActionAngleMap.comp hgen_sm hgen_maps_U,
        mapsTo_univ _ _, hFfull_inj_polar, fun z hz u v ↦ ?_⟩
    have hd_gen : DifferentiableAt ℝ genMap z :=
      (hgen_sm.contDiffAt ((isOpen_openToricActionSimplex 2 _).mem_nhds hz)).differentiableAt
        (by simp)
    have hd_pol : DifferentiableAt ℝ polarActionAngleMap (genMap z) :=
      (contDiffOn_polarActionAngleMap.contDiffAt
        (isOpen_posActionsSet.mem_nhds (hgen_maps_U hz))).differentiableAt (by simp)
    rw [fderiv_comp z hd_pol hd_gen, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      stdSymplecticForm_fderiv_polarActionAngleMap (hgen_maps_U hz), hgen_pres z hz]
  have hspin_symp := isSymplecticEmbeddingOn_spinorUnitaryMap.comp
    (isOpen_openToricActionSimplex 2 _) isOpen_univ hpol_gen_symp
  obtain ⟨hF_sm, _, hF_inj, hF_pres⟩ :=
    TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hspin_symp
  have hSbar10_bound : 2 * avgAction Sfn (1, 0) + δ ^ 2 ≤ (1 / 2 : ℝ) ^ (2 / p) := by
    have hpt : ∀ u : ℝ, Sfn (1, (0, u)) ≤ ((1 / 2 : ℝ) ^ (2 / p) - δ ^ 2) / 2 := fun u ↦ by
      have hs_nn : |(0 : ℝ)| ≤ Sfn (1, (0, u)) := (hS_spec (1, (0, u)) h10_mem).1.le
      have hb := (hbounds (Sfn (1, (0, u))) 0 u hs_nn).1
      rw [(hS_spec (1, (0, u)) h10_mem).2] at hb
      have hr : (2 * Sfn (1, (0, u)) + δ ^ 2) ^ (p / 2) ≤ 1 / 2 := by linarith
      have hpos_b : 0 ≤ 2 * Sfn (1, (0, u)) + δ ^ 2 := by
        rw [abs_zero] at hs_nn; positivity
      have hexp : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos_b _) hr (by positivity : 0 ≤ 2 / p)
      rw [← Real.rpow_mul hpos_b, hexp, Real.rpow_one] at hpow
      linarith
    have hcont : Continuous fun u ↦ Sfn (1, (0, u)) :=
      hS_sm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ h10_mem
    have hint_le : (∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (1, (0, u))) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (((1 / 2 : ℝ) ^ (2 / p) - δ ^ 2) / 2) ∂volume :=
      intervalIntegral.integral_mono_on (by positivity)
        (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun u _ ↦ hpt u
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hdiv : avgAction Sfn (1, 0) ≤ ((1 / 2 : ℝ) ^ (2 / p) - δ ^ 2) / 2 := by
      rw [avgAction, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨h10_mem, spinorUnitaryMap ∘ polarActionAngleMap ∘ genMap,
    TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
      ⟨hF_sm, fun z hz ↦ ?_, hF_inj, hF_pres⟩⟩
  change smoothedLpHamiltonian p δ (spinorUnitaryMap (polarActionAngleMap (genMap z))) < 1
  have hpz : z ∈ posActionsSet := by
    rw [posActionsSet_def]; exact (mem_openToricActionSimplex_iff.mp hz).1
  have hpos_z1 : z.1 ∈ posE2 := (mem_openToricActionSimplex_iff.mp hz).1
  rw [spinor_polar_smoothedLpHamiltonian p δ (hgen_maps_U hz)]
  obtain ⟨c0, c1⟩ := hgenMap_coords z hpz
  set q := sdCLM z.1
  have hsum_I : ((genMap z).1 0 + (genMap z).1 1) / 2 =
      Sfn (Efn q, (q.2, sumCLM (genMap z).2)) := by rw [c0, c1]; ring
  have hdiff_I : ((genMap z).1 0 - (genMap z).1 1) / 2 = q.2 := by rw [c0, c1]; ring
  have hsum_a : (genMap z).2 0 + (genMap z).2 1 = sumCLM (genMap z).2 := rfl
  rw [hsum_I, hdiff_I, hsum_a, (hS_spec _ (hE_spec q (sdCLM_mapsTo hpos_z1)).1).2]
  have hsum_J_lt : 2 * Real.pi * (z.1 0 + z.1 1) < 4 * Real.pi * avgAction Sfn (1, 0) := by
    have hmem := (mem_openToricActionSimplex_iff.mp hz).2.2
    rwa [Fin.sum_univ_two] at hmem
  have hq1_lt : q.1 < avgAction Sfn (1, 0) := by
    have hs := sdCLM_apply z.1
    have hq1 : q.1 = (z.1 0 + z.1 1) / 2 := congr_arg Prod.fst hs
    rw [hq1]; nlinarith [Real.pi_pos]
  have hD_lt : |q.2| < avgAction Sfn (1, 0) := (sdCLM_mapsTo hpos_z1).trans hq1_lt
  have h1D_mem : (1, q.2) ∈ energyDom p δ := by
    change 2 * (2 * |q.2| + δ ^ 2) ^ (p / 2) < 1
    have hlt_b : 2 * |q.2| + δ ^ 2 < (1 / 2 : ℝ) ^ (2 / p) := by linarith
    have hrp : (2 * |q.2| + δ ^ 2) ^ (p / 2) < ((1 / 2 : ℝ) ^ (2 / p)) ^ (p / 2) :=
      Real.rpow_lt_rpow (by linarith [abs_nonneg q.2, sq_pos_of_pos hδ]) hlt_b (half_pos hp_pos)
    have hexp : 2 / p * (p / 2) = 1 := by field_simp [hp_pos.ne']
    have h1 : ((1 / 2 : ℝ) ^ (2 / p)) ^ (p / 2) = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num), hexp, Real.rpow_one]
    rw [h1] at hrp; linarith
  have hSbar_le : avgAction Sfn (1, 0) ≤ avgAction Sfn (1, q.2) := by
    have hcont0 : Continuous fun u ↦ Sfn (1, (0, u)) :=
      hS_sm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ h10_mem
    have hcontD : Continuous fun u ↦ Sfn (1, (q.2, u)) :=
      hS_sm.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ h1D_mem
    have hint_le : (∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (1, (0, u))) ≤
        ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (1, (q.2, u)) :=
      intervalIntegral.integral_mono_on (by positivity)
        (hcont0.intervalIntegrable 0 (2 * Real.pi)) (hcontD.intervalIntegrable 0 (2 * Real.pi))
        fun u _ ↦ hS_zero_le (1, (q.2, u)) h1D_mem
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hSbar_lt : avgAction Sfn (Efn q, q.2) < avgAction Sfn (1, q.2) := by
    rw [(hE_spec q (sdCLM_mapsTo hpos_z1)).2]
    exact hq1_lt.trans_le hSbar_le
  by_contra hge; push Not at hge
  exact not_le_of_gt hSbar_lt
    ((hSbar_mono q.2).monotoneOn h1D_mem (hE_spec q (sdCLM_mapsTo hpos_z1)).1 hge)

/-- **Toric simplex symplectic embedding into $D^2 \oplus_p D^2$:** for every $p \ge 2$ and every
$\eta \in (0, 1)$, the open toric action simplex
`openToricActionSimplex 2 ((1 - η) * lpAngleIntegral p)` embeds symplectically into
$\{z \in \mathbb{R}^2 \times \mathbb{R}^2 \mid \|z_1\|^p + \|z_2\|^p < 1\}$. -/
theorem exists_isSymplecticEmbeddingOn_openToricActionSimplex_lp {p η : ℝ}
    (hp : 2 ≤ p) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ f : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).IsSymplecticEmbeddingOn
        (openToricActionSimplex 2 ((1 - η) * lpAngleIntegral p))
        {z | ‖z.1‖ ^ p + ‖z.2‖ ^ p < 1} f := by
  have hp_pos : 0 < p := two_pos.trans_le hp
  let δ : ℝ := √η / 3
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr hη0) (by norm_num)
  have hδ_sq : δ ^ 2 = η / 9 := by
    dsimp [δ]; rw [div_pow, Real.sq_sqrt hη0.le]; norm_num
  have hδ_lt_one : 2 * (δ ^ 2) ^ (p / 2) < 1 := by
    have hd_le : δ ^ 2 ≤ 1 / 9 := by rw [hδ_sq]; linarith
    have hd_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hr1 : (δ ^ 2) ^ (p / 2) ≤ (δ ^ 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd_pos (hd_le.trans (by norm_num)) (by linarith)
    rw [Real.rpow_one] at hr1; linarith
  obtain ⟨hbounds, Sfn, hS_sm, hS_spec, hS_left, hS_per, hS_zero_le, hS_fd_pos⟩ :=
    exists_reducedLpAction_inv hp hδ_pos
  obtain ⟨hSbar_mono, SderivE, Efn, EderivS, hSderivE_sm, hS_hasDerivE, hSderivE_pos,
    hSderivE_per, hE_sm, hEderivS_sm, hE_spec, hE_hasDerivS, hEderivS_pos, hMker_2pi⟩ :=
    exists_energy_inv hp hδ_pos hbounds hS_sm hS_left hS_per hS_fd_pos
  obtain ⟨Scomp, Φtilde, Ψfn, ψinv, hScomp_sm, hScomp_eq, hΦtilde_sm, hΦtilde_eq,
    hΦtilde_per, hΦtilde_derivS, hψinv_sm, hψinv_eq⟩ :=
    exists_psi_inv hS_sm hS_per hSderivE_sm hS_hasDerivE hSderivE_pos hSderivE_per
      hE_sm hEderivS_sm hE_spec hE_hasDerivS hEderivS_pos hMker_2pi
  obtain ⟨h10_mem, f, hf_symp⟩ :=
    exists_toric_genMap hp hδ_pos hδ_lt_one hbounds hS_sm hS_spec hS_per hS_zero_le
      hS_hasDerivE hSderivE_pos hSbar_mono hE_spec hScomp_sm hScomp_eq hΦtilde_sm
      hΦtilde_eq hΦtilde_per hΦtilde_derivS hψinv_sm hψinv_eq
  let S0 : ℝ → ℝ := fun ψ ↦ (|Real.cos (ψ / 2)| ^ p + |Real.sin (ψ / 2)| ^ p) ^ (-(2 / p)) / 4
  have hpt_le : ∀ ψ : ℝ, (1 - η) * S0 ψ ≤ Sfn (1, (0, ψ)) := fun ψ ↦ by
    set K := |Real.cos (ψ / 2)| ^ p + |Real.sin (ψ / 2)| ^ p
    have hK_pos : 0 < K := cos_sin_abs_rpow_pos p (ψ / 2)
    have hS0_pos : 0 < S0 ψ := div_pos (Real.rpow_pos_of_pos hK_pos _) (by norm_num)
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    set s := (1 - η) * S0 ψ
    have hs_pos : 0 < s := mul_pos h1η_pos hS0_pos
    have hham_eq : reducedLpHamiltonian p δ (s, (0, ψ)) =
        (4 * s * Real.cos (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2) +
          (4 * s * Real.sin (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2) := by
      have hsin_sq : Real.sin (ψ / 2) ^ 2 = 1 / 2 - Real.cos ψ / 2 := by
        simpa [mul_div_cancel₀ ψ two_ne_zero] using Real.sin_sq_eq_half_sub (x := ψ / 2)
      have hcos_sq : Real.cos (ψ / 2) ^ 2 = 1 / 2 + Real.cos ψ / 2 := by
        rw [Real.cos_sq', hsin_sq]; ring
      rw [reducedLpHamiltonian_def]
      have hrad0 : s ^ 2 - (0 : ℝ) ^ 2 = s ^ 2 := by ring
      dsimp only
      rw [hrad0, Real.sqrt_sq hs_pos.le]
      congr 1 <;> congr 1
      · rw [hcos_sq]; ring
      · rw [hsin_sq]; ring
    have hconv1 : (4 * s * Real.cos (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2) ≤
        (1 - η) * (4 * S0 ψ * Real.cos (ψ / 2) ^ 2) ^ (p / 2) + η * (δ ^ 2 / η) ^ (p / 2) := by
      have hc := (convexOn_rpow (by linarith : 1 ≤ p / 2)).2
        (mem_Ici.mpr (by positivity : 0 ≤ 4 * S0 ψ * Real.cos (ψ / 2) ^ 2))
        (mem_Ici.mpr (by positivity : 0 ≤ δ ^ 2 / η))
        h1η_pos.le hη0.le (by ring)
      have hcomb : (1 - η) • (4 * S0 ψ * Real.cos (ψ / 2) ^ 2) + η • (δ ^ 2 / η) =
          4 * s * Real.cos (ψ / 2) ^ 2 + δ ^ 2 := by
        simp only [smul_eq_mul, s]; field_simp [hη0.ne']
      rw [hcomb] at hc; simpa only [smul_eq_mul] using hc
    have hconv2 : (4 * s * Real.sin (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2) ≤
        (1 - η) * (4 * S0 ψ * Real.sin (ψ / 2) ^ 2) ^ (p / 2) + η * (δ ^ 2 / η) ^ (p / 2) := by
      have hc := (convexOn_rpow (by linarith : 1 ≤ p / 2)).2
        (mem_Ici.mpr (by positivity : 0 ≤ 4 * S0 ψ * Real.sin (ψ / 2) ^ 2))
        (mem_Ici.mpr (by positivity : 0 ≤ δ ^ 2 / η))
        h1η_pos.le hη0.le (by ring)
      have hcomb : (1 - η) • (4 * S0 ψ * Real.sin (ψ / 2) ^ 2) + η • (δ ^ 2 / η) =
          4 * s * Real.sin (ψ / 2) ^ 2 + δ ^ 2 := by
        simp only [smul_eq_mul, s]; field_simp [hη0.ne']
      rw [hcomb] at hc; simpa only [smul_eq_mul] using hc
    have h4S0_pow : (4 * S0 ψ) ^ (p / 2) = K⁻¹ := by
      have h4 : 4 * S0 ψ = K ^ (-(2 / p)) := by dsimp [S0]; ring
      rw [h4, ← Real.rpow_mul hK_pos.le]
      have hexp : -(2 / p) * (p / 2) = -1 := by field_simp [hp_pos.ne']
      rw [hexp, Real.rpow_neg_one]
    have hsq_pow : ∀ a : ℝ, (a ^ 2) ^ (p / 2) = |a| ^ p := fun a ↦ by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg a)]
      congr 1; ring
    have hsum_one : (4 * S0 ψ * Real.cos (ψ / 2) ^ 2) ^ (p / 2) +
        (4 * S0 ψ * Real.sin (ψ / 2) ^ 2) ^ (p / 2) = 1 := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _),
        Real.mul_rpow (by positivity) (sq_nonneg _),
        hsq_pow, hsq_pow, h4S0_pow, ← mul_add, inv_mul_cancel₀ hK_pos.ne']
    have hrem_le : (δ ^ 2 / η) ^ (p / 2) ≤ 1 / 9 := by
      have hdiv_eq : δ ^ 2 / η = 1 / 9 := by rw [hδ_sq]; field_simp [hη0.ne']
      rw [hdiv_eq]
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 9)
        (by norm_num) (by linarith : (1 : ℝ) ≤ p / 2)
    have hham_le : reducedLpHamiltonian p δ (s, (0, ψ)) ≤ 1 := by
      rw [hham_eq]
      calc (4 * s * Real.cos (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2) +
            (4 * s * Real.sin (ψ / 2) ^ 2 + δ ^ 2) ^ (p / 2)
        _ ≤ (1 - η) * ((4 * S0 ψ * Real.cos (ψ / 2) ^ 2) ^ (p / 2) +
              (4 * S0 ψ * Real.sin (ψ / 2) ^ 2) ^ (p / 2)) + 2 * η * (δ ^ 2 / η) ^ (p / 2) := by
            linarith
        _ ≤ (1 - η) * 1 + 2 * η * (1 / 9) := by rw [hsum_one]; nlinarith
        _ ≤ 1 := by linarith
    have hs_dom : |(0 : ℝ)| < s := by rw [abs_zero]; exact hs_pos
    have hcont_w : ContinuousOn (fun w ↦ Sfn (w, (0, ψ)))
        (Ioi (2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2))) :=
      hS_sm.continuousOn.comp (Continuous.prodMk_left ((0 : ℝ), ψ)).continuousOn
        fun w hw ↦ hw
    have hmono : MonotoneOn (fun w ↦ Sfn (w, (0, ψ)))
        (Ioi (2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2))) :=
      (strictMonoOn_of_deriv_pos (convex_Ioi _) hcont_w fun w hw ↦ by
          rw [interior_Ioi] at hw
          rw [(hS_hasDerivE (w, (0, ψ)) hw).deriv]
          exact hSderivE_pos _ hw).monotoneOn
    have hr_in : reducedLpHamiltonian p δ (s, (0, ψ)) ∈
        Ioi (2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2)) := by
      change 2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2) < reducedLpHamiltonian p δ (s, (0, ψ))
      have hb := (hbounds s 0 ψ hs_dom.le).1
      have hlt : 2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2) < 2 * (2 * s + δ ^ 2) ^ (p / 2) := by
        rw [abs_zero, mul_zero, zero_add]
        exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow (sq_pos_of_pos hδ_pos).le (by linarith) (half_pos hp_pos)) two_pos
      exact lt_of_lt_of_le hlt hb
    have hle : Sfn (reducedLpHamiltonian p δ (s, (0, ψ)), (0, ψ)) ≤ Sfn (1, (0, ψ)) :=
      hmono hr_in h10_mem hham_le
    rwa [hS_left (s, (0, ψ)) hs_dom] at hle
  have hcont_S0 : Continuous S0 := by
    have hc1 : Continuous fun ψ : ℝ ↦ |Real.cos (ψ / 2)| ^ p + |Real.sin (ψ / 2)| ^ p :=
      ((continuous_abs.comp (Real.continuous_cos.comp (continuous_id.div_const 2))).rpow_const
        fun _ ↦ Or.inr hp_pos.le).add
      ((continuous_abs.comp (Real.continuous_sin.comp (continuous_id.div_const 2))).rpow_const
        fun _ ↦ Or.inr hp_pos.le)
    exact (hc1.rpow_const fun ψ ↦ Or.inl (cos_sin_abs_rpow_pos p (ψ / 2)).ne').div_const 4
  have hcont_Sfn0 : Continuous fun u ↦ Sfn (1, (0, u)) :=
    hS_sm.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ h10_mem
  have hint_le : (1 - η) * ∫ ψ in (0 : ℝ)..(2 * Real.pi), S0 ψ ≤
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), Sfn (1, (0, ψ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by positivity)
      ((hcont_S0.const_mul (1 - η)).intervalIntegrable 0 (2 * Real.pi))
      (hcont_Sfn0.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ ↦ hpt_le ψ
  have hcap_le : (1 - η) * lpAngleIntegral p ≤ 4 * Real.pi * avgAction Sfn (1, 0) := by
    rw [lpAngleIntegral_def, avgAction]
    dsimp [S0]
    have h4pi : 4 * Real.pi * ((1 / (2 * Real.pi)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (1, (0, u))) =
        2 * ∫ u in (0 : ℝ)..(2 * Real.pi), Sfn (1, (0, u)) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [h4pi]; linarith
  obtain ⟨hf_sm, hf_maps, hf_inj, hf_pres⟩ :=
    TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf_symp
  have hsub_dom := openToricActionSimplex_mono (n := 2) hcap_le
  exact ⟨f, TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
    ⟨hf_sm.mono hsub_dom, fun z hz ↦ norm_rpow_sum_lt_one_of_smoothed hp_pos
      (hf_maps (hsub_dom hz)), hf_inj.mono hsub_dom, fun z hz ↦ hf_pres z (hsub_dom hz)⟩⟩

/-- **Lower bound on the Gromov width of $D^2 \oplus_p D^2$ via spinor action-angle coordinates:**
for every $p \ge 2$, $\mathrm{ofReal}(\mathrm{lpAngleIntegral}\; p) \le
c_G(\{z \in \mathbb{R}^2 \times \mathbb{R}^2 \mid \|z_1\|^p + \|z_2\|^p < 1\})$. -/
theorem gromovWidth_lpAngleIntegral_le {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (lpAngleIntegral p) ≤
      TauCeti.gromovWidth 2
        {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖z.1‖ ^ p + ‖z.2‖ ^ p < 1} := by
  have hang_nn : 0 ≤ lpAngleIntegral p := by
    rw [lpAngleIntegral_def]
    refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg (by positivity) fun ψ _ ↦ ?_)
    exact div_nonneg (Real.rpow_nonneg (cos_sin_abs_rpow_pos p (ψ / 2)).le _) (by norm_num)
  rcases hang_nn.eq_or_lt with heq0 | hang_pos
  · rw [← heq0, ENNReal.ofReal_zero]; exact zero_le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let εr : ℝ := (ε : ℝ)
    have hεr_pos : 0 < εr := ε.coe_pos.mpr hε
    let η : ℝ := min (1 / 2) (εr / (2 * lpAngleIntegral p))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hεr_pos (mul_pos two_pos hang_pos))
    have hη_lt_one : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨f, hf⟩ := exists_isSymplecticEmbeddingOn_openToricActionSimplex_lp hp hη_pos hη_lt_one
    have hcap_nn : 0 ≤ (1 - η) * lpAngleIntegral p :=
      mul_nonneg (by linarith) hang_pos.le
    have hgw : TauCeti.gromovWidth 2
        (openToricActionSimplex 2 ((1 - η) * lpAngleIntegral p)) ≤
        TauCeti.gromovWidth 2 {z : E2 × E2 | ‖z.1‖ ^ p + ‖z.2‖ ^ p < 1} := by
      rw [TauCeti.gromovWidth_def]
      refine iSup₂_le fun r hr ↦ iSup_le fun ⟨g, hg⟩ ↦ ?_
      exact TauCeti.le_gromovWidth_of_isSymplecticEmbeddingOn hr
        (hf.comp (TauCeti.isOpen_symplecticBall 2 r)
          (isOpen_openToricActionSimplex 2 _) hg)
    rw [gromovWidth_openToricActionSimplex 2 hcap_nn] at hgw
    have hη_mul : η * lpAngleIntegral p ≤ εr := by
      have hle : η ≤ εr / (2 * lpAngleIntegral p) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hle hang_pos.le
      have hrhs : εr / (2 * lpAngleIntegral p) * lpAngleIntegral p = εr / 2 := by
        field_simp [hang_pos.ne']
      linarith
    have hsplit : ENNReal.ofReal (lpAngleIntegral p) ≤
        ENNReal.ofReal ((1 - η) * lpAngleIntegral p) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hcap_nn ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by dsimp [εr] at hη_mul; linarith)
    exact hsplit.trans (by gcongr)

end GeneratingAndMainTheorem

end Symplectic
