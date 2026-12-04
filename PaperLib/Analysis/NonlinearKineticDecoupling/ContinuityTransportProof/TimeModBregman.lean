module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.Renormalization
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModContinuity

import PaperLib.Analysis.NonlinearKineticDecoupling.TransportRenormalization
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Mollified Continuity Identity and Uniform Bregman Trace Coincidence

Establishes the uniform smooth-energy trace coincidence underlying the Boyer–Fabrie / DiPerna–Lions
time-continuity upgrade for bounded-in-time $L^{p'}$ weak solutions of the continuity equation
$\partial_t u + \mathrm{div}_x(b u) = 0$:

1. **Lipschitz bounds for $\beta_{\sqrt{}}$ and its defect** (`SqrtBregmanLipschitz`):
   $\beta_{\sqrt{}}(s) = \sqrt{s^2 + 1} - 1$ and its transport defect
   $s \beta_{\sqrt{}}'(s) - \beta_{\sqrt{}}(s) = 1 - (s^2 + 1)^{-1/2}$ are both globally
   $1$-Lipschitz on $\mathbb{R}$.
2. **Exact Bregman trace coincidence at EVERY $t_0 \in [0, T]$** (`bregman_trace_eq_at_all_times`):
   for any curve $v \in L^\infty([0, T]; L^{p'}(\mathbb{R}^d))$ agreeing a.e. on $(0, T)$ with $u$
   and having continuous pairings against $C_c^\infty(\mathbb{R}^d)$ on $[0, T]$, the spatial
   mollifications $u_{\varepsilon_n}(t, x) = (\rho_{\varepsilon_n} * v(t))(x)$ are continuous in
   $t \in [0, T]$ and their smooth Bregman energies
   $H_n(t) = \int \zeta(x) \beta_{\sqrt{}}(u_{\varepsilon_n}(t, x))\,dx$ converge uniformly on
   $[0, T]$ to the continuous trace $F_{\beta_{\sqrt{}}, \zeta}(t)$, forcing
   $F_{\beta_{\sqrt{}}, \zeta}(t_0) = \int \zeta(x) \beta_{\sqrt{}}(v(t_0, x))\,dx$ at **every**
   $t_0 \in [0, T]$ (including $t_0 = 0$ and $t_0 = T$).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient InnerProductSpace
open scoped Pointwise Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Elementary Lipschitz Bounds for `sqrtBregmanRenorm` and Its Defect -/

section SqrtBregmanLipschitz

lemma sqrtBregmanRenorm_nonneg (s : ℝ) : 0 ≤ sqrtBregmanRenorm s := by
  rw [sqrtBregmanRenorm_apply]
  exact sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg s]))

lemma sqrtBregmanRenorm_le_abs (s : ℝ) : sqrtBregmanRenorm s ≤ |s| := by
  rw [sqrtBregmanRenorm_apply, sub_le_iff_le_add]
  exact (Real.sqrt_le_sqrt (by nlinarith [sq_abs s, abs_nonneg s])).trans_eq
    (Real.sqrt_sq (by positivity))

lemma abs_sqrtBregmanRenorm_sub_le (a b : ℝ) :
    |sqrtBregmanRenorm a - sqrtBregmanRenorm b| ≤ |a - b| := by
  have hdist : ‖sqrtBregmanRenorm a - sqrtBregmanRenorm b‖ ≤ 1 * ‖a - b‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_sqrtBregmanRenorm x).differentiableAt)
      (fun x _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_sqrtBregmanRenorm_le x)
      convex_univ trivial trivial
  simpa only [one_mul, Real.norm_eq_abs] using hdist

lemma sqrtBregmanRenorm_defect_eq (s : ℝ) :
    s * deriv sqrtBregmanRenorm s - sqrtBregmanRenorm s = 1 - 1 / √(s ^ 2 + 1) := by
  have hpos : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [deriv_sqrtBregmanRenorm, sqrtBregmanRenorm_apply]
  field_simp [hpos.ne']
  linear_combination -hsq

lemma abs_sqrtBregmanRenorm_defect_sub_le (a b : ℝ) :
    |(a * deriv sqrtBregmanRenorm a - sqrtBregmanRenorm a) -
      (b * deriv sqrtBregmanRenorm b - sqrtBregmanRenorm b)| ≤ |a - b| := by
  rw [sqrtBregmanRenorm_defect_eq a, sqrtBregmanRenorm_defect_eq b]
  have hpos_a : 0 < √(a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpos_b : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hrew : (1 - 1 / √(a ^ 2 + 1)) - (1 - 1 / √(b ^ 2 + 1)) =
      (√(a ^ 2 + 1) - √(b ^ 2 + 1)) / (√(a ^ 2 + 1) * √(b ^ 2 + 1)) := by
    field_simp [hpos_a.ne', hpos_b.ne']
    ring
  rw [hrew, abs_div, abs_of_pos (mul_pos hpos_a hpos_b)]
  have hden : 1 ≤ √(a ^ 2 + 1) * √(b ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg a]))
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg b]))
  have hnum : |√(a ^ 2 + 1) - √(b ^ 2 + 1)| ≤ |a - b| := by
    have heq : √(a ^ 2 + 1) - √(b ^ 2 + 1) = sqrtBregmanRenorm a - sqrtBregmanRenorm b := by
      rw [sqrtBregmanRenorm_apply, sqrtBregmanRenorm_apply]; ring
    rw [heq]
    exact abs_sqrtBregmanRenorm_sub_le a b
  exact (div_le_self (abs_nonneg _) hden).trans hnum

end SqrtBregmanLipschitz

/-! ### Section 2: Mollified Continuity Identity and Uniform Bregman Trace Coincidence -/

section UniformBregmanTrace

/-- Spatial mollification `(mollifySpace volume ε hε (v t) x)` of a norm-bounded curve `v` whose
`C_c^∞(ℝ^d)` pairings are continuous on `[0, T]` is uniformly bounded in `(t, x) ∈ [0, T] × ℝ^d`
and continuous in `t ∈ [0, T]` for every `x ∈ ℝ^d`, hence `t ↦ ∫ sqrtBregmanRenorm (uε t x) * ζ x`
is continuous on `[0, T]`. -/
private lemma continuousOn_integral_sqrtBregmanRenorm_mollifySpace {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') {M : ℝ} (hM : 0 ≤ M)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤ ENNReal.ofReal M)
    (hv_cont : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ y, v t y * ψ y) (Set.Icc 0 T))
    (ε : ℝ) (hε : 0 < ε)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    ContinuousOn
      (fun t ↦ ∫ x, sqrtBregmanRenorm (mollifySpace volume ε hε (v t) x) * ζ x)
      (Set.Icc 0 T) := by
  have _ : p'.HolderConjugate p := hpp'.symm
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := (mollifierBump ε hε).normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := (mollifierBump ε hε).contDiff_normed
  have hρ_cs : HasCompactSupport ρ := (mollifierBump ε hε).hasCompactSupport_normed
  obtain ⟨Bρ, hBρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
  set Cρ_max : ℝ := max Bρ 0
  set Vρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    M * (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖x‖ + ε))).toReal ^
      (1 / p.toReal) * Cρ_max
  have hρ_supp : tsupport ρ ⊆ closedBall 0 ε := by
    rw [tsupport, (mollifierBump ε hε).support_normed_eq, mollifierBump_rOut]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have huε_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      |mollifySpace volume ε hε (v t) x| ≤ Vρ x := fun t ht x ↦ by
    rw [mollifySpace_apply_eq ε hε (v t) x]
    set ρx : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (x - y)
    have hρx_supp : tsupport ρx ⊆ closedBall 0 (‖x‖ + ε) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      have hxy : x - y ∈ closedBall 0 ε :=
        hρ_supp (subset_tsupport ρ (Function.mem_support.mp hy))
      rw [mem_closedBall, dist_zero_right] at hxy ⊢
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ε := by linarith
    exact abs_integral_mul_le_of_tsupport_subset_closedBall hpp' hM (le_max_right _ _)
      (hv_bdd t ht) (hρ_cd.continuous.comp (continuous_const.sub continuous_id)) hρx_supp
      fun y ↦ (Real.norm_eq_abs _).symm.trans_le ((hBρ (x - y)).trans (le_max_left _ _))
  have huε_cont_x : ∀ x : EuclideanSpace ℝ (Fin d),
      ContinuousOn (fun t ↦ mollifySpace volume ε hε (v t) x) (Set.Icc 0 T) := fun x ↦ by
    set ρx : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (x - y)
    have hρx_cd : ContDiff ℝ ∞ ρx := hρ_cd.comp (contDiff_const.sub contDiff_id)
    have hρx_cs : HasCompactSupport ρx := by
      obtain ⟨R, hR⟩ := hρ_cs.isCompact.isBounded.subset_closedBall 0
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall x R) fun y hy ↦ ?_
      have hxy : x - y ∈ tsupport ρ := subset_tsupport ρ (Function.mem_support.mpr hy)
      have hxyB : ‖x - y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hxy
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hxyB
    exact (hv_cont ρx hρx_cd hρx_cs).congr fun t _ ↦ mollifySpace_apply_eq ε hε (v t) x
  obtain ⟨Rζ, hRζ⟩ := hζ_cs.isCompact.isBounded.subset_closedBall 0
  set Vmax : ℝ := M *
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rζ 0 + ε))).toReal ^
      (1 / p.toReal) * Cρ_max
  have hζ_int : Integrable (fun x ↦ Vmax * ‖ζ x‖) volume :=
    (hζ_cd.continuous.integrable_of_hasCompactSupport hζ_cs).norm.const_mul Vmax
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (fun s : Set.Icc 0 T ↦ ?_)
    (fun s : Set.Icc 0 T ↦ ae_of_all _ fun x ↦ ?_)
    hζ_int
    (ae_of_all _ fun x ↦ ?_)
  · have hu_meas : AEStronglyMeasurable (mollifySpace volume ε hε (v s.1)) volume := by
      have hm : MemLp (v s.1) p' volume :=
        memLp_iff.mpr ((hv_bdd s.1 s.2).trans_lt ENNReal.ofReal_lt_top)
      exact (mollifySpace_contDiff ε hε (hm.locallyIntegrable hpp'.symm.one_le)
        ).continuous.aestronglyMeasurable
    exact (contDiff_sqrtBregmanRenorm.continuous.comp_aestronglyMeasurable hu_meas).mul
      hζ_cd.continuous.aestronglyMeasurable
  · by_cases hζ0 : ζ x = 0
    · simp [hζ0]
    · rw [norm_mul, Real.norm_eq_abs (sqrtBregmanRenorm _),
        abs_of_nonneg (sqrtBregmanRenorm_nonneg _)]
      have hx_le : ‖x‖ ≤ max Rζ 0 := by
        have hxB : x ∈ closedBall 0 Rζ := hRζ (subset_tsupport ζ (Function.mem_support.mpr hζ0))
        rw [mem_closedBall, dist_zero_right] at hxB
        exact hxB.trans (le_max_left _ _)
      have hV_le : Vρ x ≤ Vmax := by
        dsimp only [Vρ, Vmax]
        have hvol_le : (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖x‖ + ε))).toReal ≤
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rζ 0 + ε))).toReal :=
          ENNReal.toReal_mono measure_closedBall_lt_top.ne
            (measure_mono (closedBall_subset_closedBall (by linarith)))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by positivity)) hM)
          (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        ((sqrtBregmanRenorm_le_abs _).trans ((huε_bdd s.1 s.2 x).trans hV_le)) (norm_nonneg _)
  · have hcx : ContinuousOn
        (fun t ↦ sqrtBregmanRenorm (mollifySpace volume ε hε (v t) x) * ζ x) (Set.Icc 0 T) :=
      (contDiff_sqrtBregmanRenorm.continuous.comp_continuousOn (huε_cont_x x)).mul
        continuousOn_const
    exact continuousOn_iff_continuous_domRestrict.mp hcx

/-- Mollified renormalized continuity identity specialized to `β = sqrtBregmanRenorm` (`|β'| ≤ 1`
for ALL `1 ≤ p' ≤ ⊤`): on `(0, T) × K` (`K = Prod.snd '' tsupport φ`), the renormalized continuity
integral of `uε(t) = mollifySpace ε (u t)` equals `-∫ deriv β (uε) * Rε * φ`. -/
private lemma mollified_sqrtBregman_continuity_identity {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let uε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ mollifySpace volume ε hε (u t) x
    let Rε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ contFriedrichsCommutator ε hε (b t) (Db t) (u t) x
    let K := Prod.snd '' tsupport φ
    ∫ q in Set.Ioo 0 T ×ˢ K,
      (sqrtBregmanRenorm (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (sqrtBregmanRenorm (uε q.1 q.2) • b q.1 q.2) -
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (uε q.1 q.2 * deriv sqrtBregmanRenorm (uε q.1 q.2) -
            sqrtBregmanRenorm (uε q.1 q.2)) * φ q) =
      -∫ q in Set.Ioo 0 T ×ˢ K, deriv sqrtBregmanRenorm (uε q.1 q.2) * Rε q.1 q.2 * φ q := by
  intro uε Rε K
  set β : ℝ → ℝ := sqrtBregmanRenorm
  have hβ_c1 : ContDiff ℝ 1 β := contDiff_sqrtBregmanRenorm
  have hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C :=
    fun _ ↦ ⟨1, zero_le_one, abs_deriv_sqrtBregmanRenorm_le⟩
  have hK : IsCompact K := hφ.hasCompactSupport.image continuous_snd
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  set gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ -⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x + Rε t x
  set α₀ : ℝ → ℝ := fun t ↦ (mollifierBump (T / 4) (by linarith)).normed volume (t - T / 2)
  set Gε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ∫ s in (0 : ℝ)..t, gε s x
  set cε : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∫ r in Set.Ioo 0 T, α₀ r * (uε r x - Gε r x)
  set vε : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ cε x + Gε t x
  have huε_ae_vε := uε_ae_eq_primitive hT hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_meas hu_bdd hu_weak hε hε1
  have huε_ae_vε_K : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uε q.1 q.2) =ᵐ[
      volume.restrict (Set.Ioo 0 T ×ˢ K)] fun q ↦ vε q.1 q.2 :=
    ae_mono (Measure.restrict_mono (prod_mono le_rfl (subset_univ K)) le_rfl) huε_ae_vε
  have hgε_K := integrableOn_gε_compact hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_meas hu_bdd hε hε1 hK
  have huε_meas : Measurable (Function.uncurry uε) :=
    measurable_mollifySpace_spacetime hu_meas ε hε
  obtain ⟨M₀, hM₀0, hM₀t⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have hm_uε : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uε t) p' volume ≤ ENNReal.ofReal M₀ :=
    hM₀t.mono fun t ⟨hu_mem, hu_le⟩ ↦
      (mollifySpace_eLpNorm_le ε hε p' hpp'.symm.one_le hu_mem.aestronglyMeasurable).trans hu_le
  have huε_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uε t) p' volume ≤ ENNReal.ofReal M := ⟨M₀, hM₀0, hm_uε⟩
  obtain ⟨Cφ, Cdt, Cdx, _, _, _, hCφ, hCdt, hCdx⟩ := exists_bounds_smoothCompactTest hφ
  have hβuε_dt_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_comp_renorm hpp' huε_meas huε_bdd hβ_c1 hβ_bd hK)
      (continuous_deriv_fst_smoothCompactTest hφ) hCdt
  have hβ'gε_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume := by
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (((hβ_c1.continuous_deriv le_rfl).measurable.comp huε_meas).aestronglyMeasurable.mul
        hgε_K.aestronglyMeasurable).mul hφ.contDiff.continuous.aestronglyMeasurable
    refine (hgε_K.norm.const_mul Cφ).mono' hm (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv β _)]
    calc |deriv β (uε q.1 q.2)| * ‖gε q.1 q.2‖ * ‖φ q‖
        ≤ 1 * ‖gε q.1 q.2‖ * Cφ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (abs_deriv_sqrtBregmanRenorm_le _) (norm_nonneg _))
            (hCφ q) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = Cφ * ‖gε q.1 q.2‖ := by ring
  have htime : ∫ q in Set.Ioo 0 T ×ˢ K,
      (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
        deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) = 0 := by
    have h_vε_eq : ∫ q in Set.Ioo 0 T ×ˢ K,
          (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) =
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (β (vε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            deriv β (vε q.1 q.2) * gε q.1 q.2 * φ q) :=
      integral_congr_ae (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    rw [h_vε_eq]
    have hv1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (vε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) (Set.Ioo 0 T ×ˢ K) volume :=
      hβuε_dt_K.congr (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    have hv2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (vε q.1 q.2) * gε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume :=
      hβ'gε_K.congr (huε_ae_vε_K.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hv1 hv2 hgε_K
    rw [volume_prod_restrict_Ioo_compact, integral_add hv1 hv2, integral_prod_symm _ hv1,
      integral_prod_symm _ hv2, ← integral_add hv1.integral_prod_right hv2.integral_prod_right]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgε_K.prod_left_ae] with x hgx
    have hφ0 : φ (0, x) = 0 :=
      eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hφ.tsupport_subset h).1.1
    have hφT : φ (T, x) = 0 :=
      eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hφ.tsupport_subset h).1.2
    have h1d := integral_comp_primitive_mul_deriv_eq hT (c := cε x) (g := fun s ↦ gε s x) hgx
      hβ_c1 (hφ.contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))) hφT
    simpa only [hφ0, mul_zero, add_zero, Function.comp_def, id_eq, Pi.zero_apply] using h1d
  obtain ⟨_, _, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_bdd
  have hR_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q) (Set.Ioo 0 T ×ˢ K) volume := by
    have hR0 := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
      (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK hε hε1
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (((hβ_c1.continuous_deriv le_rfl).measurable.comp huε_meas).aestronglyMeasurable.mul
        hR0.aestronglyMeasurable).mul hφ.contDiff.continuous.aestronglyMeasurable
    refine (hR0.norm.const_mul Cφ).mono' hm (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv β _)]
    calc |deriv β (uε q.1 q.2)| * ‖Rε q.1 q.2‖ * ‖φ q‖
        ≤ 1 * ‖Rε q.1 q.2‖ * Cφ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (abs_deriv_sqrtBregmanRenorm_le _) (norm_nonneg _))
            (hCφ q) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = Cφ * ‖Rε q.1 q.2‖ := by ring
  have hβb_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2))
      (Set.Ioo 0 T ×ˢ K) volume := by
    have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp huε_meas huε_bdd hβ_c1 hβ_bd hK
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2))
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      ((continuous_fst : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
        (continuous_snd : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
        ).comp_aestronglyMeasurable
        ((continuous_fderiv_snd_smoothCompactTest hφ).aestronglyMeasurable.prodMk
          hβb.aestronglyMeasurable)
    refine (hβb.norm.const_mul Cdx).mono' hm (ae_of_all _ fun q ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCdx q) (norm_nonneg _))
  have hdiv_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
      (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp huε_meas huε_bdd hβ_c1 hβ_bd hK)
      hφ.contDiff.continuous hCφ
  have hrem_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) * φ q)
      (Set.Ioo 0 T ×ˢ K) volume :=
    (hβ'gε_K.sub hR_K).congr_fun (fun q _ ↦ by dsimp only [Pi.sub_apply, gε]; ring)
      (measurableSet_Ioo.prod hK.measurableSet)
  have hspatial_ibp :
      ∫ q in Set.Ioo 0 T ×ˢ K,
          deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) *
            φ q =
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
            divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q) := by
    have hrem_p := hrem_K
    have hβb_p := hβb_K
    have hdiv_p := hdiv_K
    have hsub_p : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
        (Set.Ioo 0 T ×ˢ K) volume := hβb_K.sub hdiv_K
    rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hrem_p hβb_p hdiv_p hsub_p
    rw [volume_prod_restrict_Ioo_compact, integral_prod _ hrem_p, integral_prod _ hsub_p]
    refine integral_congr_ae ?_
    filter_upwards [hgood, hrem_p.prod_right_ae, hβb_p.prod_right_ae, hdiv_p.prod_right_ae]
      with t ⟨_, _, hu_tloc, _, _, htw, _, _, hdiv_t_lt⟩ h_ibp1 h_ibp2 h_ibp3
    set ft : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ β (uε t x) * φ (t, x)
    have huε_cd : ContDiff ℝ (⊤ : ℕ∞) (uε t) := mollifySpace_contDiff ε hε hu_tloc
    have hφt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ φ (t, x)) :=
      hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hft_cd : ContDiff ℝ 1 ft :=
      (hβ_c1.comp (huε_cd.of_le (by simp))).mul (hφt_cd.of_le (by simp))
    have hft_cs : HasCompactSupport ft :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK
        have h0 : φ (t, x) = 0 := eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(t, x), h, rfl⟩
        exact hx (by simp [ft, h0])
    have hft_grad : ∀ x, ∇ ft x =
        (deriv β (uε t x) * φ (t, x)) • ∇ (uε t) x +
          β (uε t x) • ∇ (fun y ↦ φ (t, y)) x := fun x ↦ by
      have h1 := (huε_cd.differentiable (by simp) x).hasFDerivAt
      have h2 := (hφt_cd.differentiable (by simp) x).hasFDerivAt
      have h3 : HasFDerivAt ft
          (β (uε t x) • fderiv ℝ (fun y ↦ φ (t, y)) x +
            φ (t, x) • (deriv β (uε t x) • fderiv ℝ (uε t) x)) x :=
        ((hβ_c1.differentiable one_ne_zero (uε t x)).hasDerivAt.comp_hasFDerivAt x h1).mul h2
      rw [gradient, h3.fderiv, map_add, map_smul, map_smul, map_smul, add_comm]
      simp only [gradient, smul_smul, mul_comm (deriv β _)]
    have hibp := htw.integral_inner_gradient_eq_neg_trace_of_contDiff_one hft_cd hft_cs
    have hft_LHS : ∫ x, ⟪∇ ft x, b t x⟫_ℝ =
        ∫ x in K, (deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ +
          fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        obtain ⟨h0, _, h0'⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
          fun h ↦ hx ⟨(t, x), h, rfl⟩
        rw [hft_grad x]
        change ⟪(deriv β (uε t x) * φ (t, x)) • ∇ (uε t) x +
          β (uε t x) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
            (fderiv ℝ (fun y ↦ φ (t, y)) x), b t x⟫_ℝ = 0
        rw [h0, h0', mul_zero, zero_smul, zero_add, map_zero, smul_zero, inner_zero_left]]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [hft_grad x, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_comm (∇ (uε t) x)]
      congr 1
      rw [gradient, InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul]
    have hft_RHS : -∫ x, ft x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db t x) =
        -∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        have h0 : φ (t, x) = 0 := eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩
        simp [ft, h0]]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [trace_eq_renormalizedTransportSpatialDiv_sum]; dsimp only [ft, divb]; ring
    have hdiv_β_K : IntegrableOn (fun x ↦ divb t x * β (uε t x) * φ (t, x)) K volume := by
      obtain ⟨Cft, hCft⟩ := hft_cs.exists_bound_of_continuous hft_cd.continuous
      have hdiv_meas : Measurable (divb t) :=
        (measurable_spatialDiv hDb_meas).comp measurable_prodMk_left
      have hdiv_le : ∀ᵐ x ∂volume.restrict K,
          ‖divb t x‖ ≤ (eLpNorm (divb t) ⊤ volume).toReal := by
        refine ae_mono Measure.restrict_le_self ?_
        have h1 := (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun x hx ↦
          hx.trans (eLpNorm_exponent_top hdiv_meas.aestronglyMeasurable).ge
        exact h1.mono fun x hx ↦ by
          rw [← ENNReal.ofReal_toReal hdiv_t_lt.ne, ← ofReal_norm,
            ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
          exact hx
      have h1K : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) K volume :=
        integrableOn_const hK.measure_lt_top.ne
      refine (h1K.const_mul ((eLpNorm (divb t) ⊤ volume).toReal * max Cft 0)).mono'
        ((hdiv_meas.aestronglyMeasurable.restrict.mul
          (hβ_c1.continuous.comp huε_cd.continuous).aestronglyMeasurable).mul
          (hφt_cd.continuous.aestronglyMeasurable)) ?_
      filter_upwards [hdiv_le] with x hx
      rw [mul_assoc, norm_mul, mul_one]
      exact mul_le_mul hx ((hCft x).trans (le_max_left _ _)) (norm_nonneg _)
        ENNReal.toReal_nonneg
    have hi_term1 : IntegrableOn (fun x ↦ deriv β (uε t x) * φ (t, x) *
        ⟪b t x, ∇ (uε t) x⟫_ℝ) K volume := by
      have hsum_int : IntegrableOn (fun x ↦
          -(deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) * φ (t, x)) -
          divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) -
          divb t x * β (uε t x) * φ (t, x)) K volume :=
        (h_ibp1.neg.sub h_ibp3).sub hdiv_β_K
      refine hsum_int.congr_fun (fun x _ ↦ ?_) hK.measurableSet
      dsimp only [divb]; ring
    rw [hft_LHS, hft_RHS, integral_add hi_term1 h_ibp2] at hibp
    have h1_int : ∫ x in K, deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) *
          φ (t, x) =
        ((-∫ x in K, deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
          ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) -
          ∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
      have hi_neg : IntegrableOn
          (fun x ↦ -(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ)) K volume := hi_term1.neg
      have hi_sub : IntegrableOn
          (fun x ↦ -(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
            divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) K volume :=
        hi_neg.sub h_ibp3
      calc ∫ x in K, deriv β (uε t x) * (-⟪b t x, ∇ (uε t) x⟫_ℝ - divb t x * uε t x) * φ (t, x)
          = ∫ x in K, (-(deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
              divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) -
              divb t x * β (uε t x) * φ (t, x)) :=
            setIntegral_congr_fun hK.measurableSet fun x _ ↦ by dsimp only [divb]; ring
        _ = ((-∫ x in K, deriv β (uε t x) * φ (t, x) * ⟪b t x, ∇ (uε t) x⟫_ℝ) -
              ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) -
              ∫ x in K, divb t x * β (uε t x) * φ (t, x) := by
            rw [integral_sub hi_sub hdiv_β_K, integral_sub hi_neg h_ibp3, integral_neg]
    have h2_int : ∫ x in K, (fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x) -
          divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x)) =
        (∫ x in K, fderiv ℝ (fun y ↦ φ (t, y)) x (β (uε t x) • b t x)) -
          ∫ x in K, divb t x * (uε t x * deriv β (uε t x) - β (uε t x)) * φ (t, x) :=
      integral_sub h_ibp2 h_ibp3
    linarith [hibp, h1_int, h2_int]
  have h1 : ∫ q in Set.Ioo 0 T ×ˢ K,
        (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          deriv β (uε q.1 q.2) * gε q.1 q.2 * φ q) =
      (∫ q in Set.Ioo 0 T ×ˢ K, β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) +
        (∫ q in Set.Ioo 0 T ×ˢ K,
          deriv β (uε q.1 q.2) * (-⟪b q.1 q.2, ∇ (uε q.1) q.2⟫_ℝ - divb q.1 q.2 * uε q.1 q.2) *
            φ q) +
        ∫ q in Set.Ioo 0 T ×ˢ K, deriv β (uε q.1 q.2) * Rε q.1 q.2 * φ q := by
    rw [integral_add hβuε_dt_K hβ'gε_K, add_assoc]
    congr 1
    rw [← integral_add hrem_K hR_K]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun q _ ↦ ?_
    dsimp only [gε]; ring
  have h2 : ∫ q in Set.Ioo 0 T ×ˢ K,
        (β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q) =
      (∫ q in Set.Ioo 0 T ×ˢ K, β (uε q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1) +
        ∫ q in Set.Ioo 0 T ×ˢ K,
          (fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
            divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q) := by
    have hsub_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (uε q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (uε q.1 q.2 * deriv β (uε q.1 q.2) - β (uε q.1 q.2)) * φ q)
        (Set.Ioo 0 T ×ˢ K) volume := hβb_K.sub hdiv_K
    rw [← integral_add hβuε_dt_K hsub_K]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun q _ ↦ ?_
    ring
  linarith [htime, hspatial_ibp, h1, h2]

/-- **Uniform Bregman trace coincidence at EVERY `t₀ ∈ [0, T]`** (Boyer–Fabrie / DiPerna–Lions):
if `v` agrees with `u` a.e. on `(0, T)`, satisfies `eLpNorm (v t) p' volume ≤ ENNReal.ofReal M` on
`[0, T]`, and has continuous `C_c^∞(ℝ^d)` pairings on `[0, T]`, then for EVERY `ζ ∈ C_c^∞(ℝ^d)`,
the continuous trace `Fζ` of `t ↦ ∫ sqrtBregmanRenorm (u t x) * ζ x` satisfies
`Fζ t₀ = ∫ sqrtBregmanRenorm (v t₀ x) * ζ x` for ALL `t₀ ∈ [0, T]` (including `0` and `T`)! -/
lemma bregman_trace_eq_at_all_times {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : ∀ t ∈ Set.Icc 0 T, eLpNorm (v t) p' volume ≤ ENNReal.ofReal M)
    (hv_ae_u : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), v t = u t)
    (hv_cont : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ y, v t y * ψ y) (Set.Icc 0 T))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ)
    {Fζ : ℝ → ℝ}
    (hFζ_ae : (fun t ↦ ∫ x, sqrtBregmanRenorm (u t x) * ζ x) =ᵐ[volume.restrict (Set.Ioo 0 T)] Fζ)
    (hFζ_diff : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      Fζ t₂ - Fζ t₁ = ∫ s in Set.Ioc t₁ t₂,
        ∫ x, (fderiv ℝ ζ x (sqrtBregmanRenorm (u s x) • b s x) -
          (∑ i : Fin d, Db s x (EuclideanSpace.single i 1) i) *
            (u s x * deriv sqrtBregmanRenorm (u s x) - sqrtBregmanRenorm (u s x)) * ζ x)) :
    ∀ t₀ ∈ Set.Icc 0 T, Fζ t₀ = ∫ x, sqrtBregmanRenorm (v t₀ x) * ζ x := by
  have hu_bdd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M₀ := by
    refine ⟨M, hM, ((ae_restrict_mem measurableSet_Ioo).and hv_ae_u).mono fun t ⟨ht, hvt⟩ ↦ ?_⟩
    rw [← hvt]; exact hv_bdd t (Ioo_subset_Icc_self ht)
  set β : ℝ → ℝ := sqrtBregmanRenorm
  have hβ_c1 : ContDiff ℝ 1 β := contDiff_sqrtBregmanRenorm
  have hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C :=
    fun _ ↦ ⟨1, zero_le_one, abs_deriv_sqrtBregmanRenorm_le⟩
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ζ
  have hK : IsCompact K := hζ_cs.isCompact
  obtain ⟨Cζ_raw, hCζ_raw⟩ := hζ_cs.exists_bound_of_continuous hζ_cd.continuous
  obtain ⟨CDζ_raw, hCDζ_raw⟩ := (hζ_cs.fderiv ℝ).exists_bound_of_continuous
    (hζ_cd.continuous_fderiv (by simp))
  set Cζ : ℝ := max Cζ_raw 0
  set CDζ : ℝ := max CDζ_raw 0
  have hCζ : ∀ x, ‖ζ x‖ ≤ Cζ := fun x ↦ (hCζ_raw x).trans (le_max_left _ _)
  have hCDζ : ∀ x, ‖fderiv ℝ ζ x‖ ≤ CDζ := fun x ↦ (hCDζ_raw x).trans (le_max_left _ _)
  set u_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n t x ↦ mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (u t) x
  set R_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n t x ↦ contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
      (b t) (Db t) (u t) x
  set H_n : ℕ → ℝ → ℝ := fun n t ↦
    ∫ x, β (mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (v t) x) * ζ x
  have hHn_cont : ∀ n : ℕ, ContinuousOn (H_n n) (Set.Icc 0 T) := fun n ↦
    continuousOn_integral_sqrtBregmanRenorm_mollifySpace hpp' hM hv_bdd hv_cont
      (mollifierScale n) (mollifierScale_pos n) hζ_cd hζ_cs
  have hHn_ae : ∀ n : ℕ,
      (fun t ↦ ∫ x, β (u_n n t x) * ζ x) =ᵐ[volume.restrict (Set.Ioo 0 T)] H_n n := fun n ↦
    hv_ae_u.mono fun t hvt ↦ by dsimp only [H_n, u_n]; rw [hvt]
  -- Continuous functions on `[0, T]` (`0 < T`) agreeing a.e. on `(0, T)` are equal on `[0, T]`.
  have eqOn_Icc_of_ae_Ioo : ∀ {f₁ f₂ : ℝ → ℝ},
      ContinuousOn f₁ (Set.Icc 0 T) → ContinuousOn f₂ (Set.Icc 0 T) →
      f₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] f₂ → ∀ t ∈ Set.Icc 0 T, f₁ t = f₂ t :=
    fun {f₁ f₂} hc1 hc2 hae t ht ↦ by
      by_contra hne
      have hpos : 0 < |f₁ t - f₂ t| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hc1.sub hc2) t ht _ hpos
      set a : ℝ := max 0 (t - δ / 2)
      set b : ℝ := min T (t + δ / 2)
      have hab : a < b := lt_min (max_lt hT (by linarith [ht.2]))
        (max_lt (by linarith [ht.1]) (by linarith))
      have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
      have hμ_ne : volume.restrict (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
        have hv : volume (Set.Ioo a b) = 0 := by
          simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
        rw [Real.volume_Ioo] at hv
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
      have _ : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hμ_ne
      obtain ⟨s, hs_mem, hs_eq⟩ := ((ae_restrict_mem measurableSet_Ioo).and
        (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).exists
      have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (hsub hs_mem)
      have hs_dist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t - δ / 2), hs_mem.1],
          by linarith [min_le_right T (t + δ / 2), hs_mem.2]⟩
      have hclose := hδ s hs_Icc hs_dist
      dsimp only [Pi.sub_apply] at hclose
      rw [hs_eq, sub_self, Real.dist_eq, zero_sub, abs_neg] at hclose
      linarith
  obtain ⟨_, _, hgood⟩ := ae_good_slice hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
    hb_weak hdiv_lp hu_bdd
  -- 1. Establish the 1D integral difference identity for `H_n n` on `[0, T]`
  set G_u : ℝ → ℝ := fun s ↦ ∫ x,
    (fderiv ℝ ζ x (β (u s x) • b s x) -
      divb s x * (u s x * deriv β (u s x) - β (u s x)) * ζ x)
  set G_n : ℕ → ℝ → ℝ := fun n s ↦ ∫ x,
    (fderiv ℝ ζ x (β (u_n n s x) • b s x) -
      divb s x * (u_n n s x * deriv β (u_n n s x) - β (u_n n s x)) * ζ x +
      deriv β (u_n n s x) * R_n n s x * ζ x)
  have hGu_int : IntegrableOn G_u (Set.Ioo 0 T) volume := by
    have hB1_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2)) (Set.Ioo 0 T ×ˢ K) volume := by
      have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp hu_meas hu_bdd hβ_c1 hβ_bd hK
      have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2))
          (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
        ((continuous_fst : Continuous (fun p :
            (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
          (continuous_snd : Continuous (fun p :
            (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
          ).comp_aestronglyMeasurable
          (((hζ_cd.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable.prodMk
            hβb.aestronglyMeasurable)
      exact (hβb.norm.const_mul CDζ).mono' hm (ae_of_all _ fun q ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hCDζ q.2) (norm_nonneg _)))
    have hB2_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2)
        (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_mul_of_continuous_bound
        (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp hu_meas hu_bdd hβ_c1 hβ_bd hK)
        (hζ_cd.continuous.comp continuous_snd) fun q ↦ hCζ q.2
    have hB_univ : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
      rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
      exact integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
        have hn : q.2 ∉ tsupport ζ := fun h ↦ hqK ⟨hq.1, h⟩
        have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport hn
        have hD0 : fderiv ℝ ζ q.2 = 0 := by
          have hev : ζ =ᶠ[𝓝 q.2] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hn)
              fun y hy ↦ eq_zero_of_notMem_tsupport hy
          simpa using hev.fderiv_eq
        simp [h0, hD0]) (hB1_K.sub hB2_K)
    exact hB_univ.integral_prod_left
  have hGn_int_and_diff : ∀ n : ℕ,
      IntegrableOn (G_n n) (Set.Ioo 0 T) volume ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        H_n n t₂ - H_n n t₁ = ∫ s in Set.Ioc t₁ t₂, G_n n s := fun n ↦ by
    have huε_meas : Measurable (Function.uncurry (u_n n)) :=
      measurable_mollifySpace_spacetime hu_meas (mollifierScale n) (mollifierScale_pos n)
    obtain ⟨M₀, hM₀0, hM₀t⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
    have huε_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (u_n n t) p' volume ≤ ENNReal.ofReal M₁ :=
      ⟨M₀, hM₀0, hM₀t.mono fun t ⟨hm, hle⟩ ↦
        (mollifySpace_eLpNorm_le _ (mollifierScale_pos n) p' hpp'.symm.one_le
          hm.aestronglyMeasurable).trans hle⟩
    have hA_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u_n n q.1 q.2) * ζ q.2)
        (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_mul_of_continuous_bound
        (integrableOn_comp_renorm hpp' huε_meas huε_bdd hβ_c1 hβ_bd hK)
        (hζ_cd.continuous.comp continuous_snd) fun q ↦ hCζ q.2
    have hA_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u_n n q.1 q.2) * ζ q.2)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
      rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
      exact integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
        have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport fun h ↦ hqK ⟨hq.1, h⟩
        simp [h0]) hA_K
    have hB1_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ ζ q.2 (β (u_n n q.1 q.2) • b q.1 q.2)) (Set.Ioo 0 T ×ˢ K) volume := by
      have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp huε_meas huε_bdd hβ_c1 hβ_bd hK
      have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ ζ q.2 (β (u_n n q.1 q.2) • b q.1 q.2))
          (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
        ((continuous_fst : Continuous (fun p :
            (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
          (continuous_snd : Continuous (fun p :
            (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
          ).comp_aestronglyMeasurable
          (((hζ_cd.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable.prodMk
            hβb.aestronglyMeasurable)
      exact (hβb.norm.const_mul CDζ).mono' hm (ae_of_all _ fun q ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hCDζ q.2) (norm_nonneg _)))
    have hB2_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) - β (u_n n q.1 q.2)) * ζ q.2)
        (Set.Ioo 0 T ×ˢ K) volume :=
      integrableOn_mul_of_continuous_bound
        (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp huε_meas huε_bdd hβ_c1 hβ_bd hK)
        (hζ_cd.continuous.comp continuous_snd) fun q ↦ hCζ q.2
    have hB3_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2) (Set.Ioo 0 T ×ˢ K) volume := by
      have hR0 := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
        (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK
        (mollifierScale_pos n) (mollifierScale_le_one n)
      have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2)
          (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
        (((hβ_c1.continuous_deriv le_rfl).measurable.comp huε_meas).aestronglyMeasurable.mul
          hR0.aestronglyMeasurable).mul
          (hζ_cd.continuous.comp continuous_snd).aestronglyMeasurable
      refine (hR0.norm.const_mul Cζ).mono' hm (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv β _)]
      calc |deriv β (u_n n q.1 q.2)| * ‖R_n n q.1 q.2‖ * ‖ζ q.2‖
          ≤ 1 * ‖R_n n q.1 q.2‖ * Cζ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (abs_deriv_sqrtBregmanRenorm_le _) (norm_nonneg _))
              (hCζ q.2) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
        _ = Cζ * ‖R_n n q.1 q.2‖ := by ring
    have hB_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ ζ q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) - β (u_n n q.1 q.2)) * ζ q.2 +
          deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
      rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
      exact integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
        have hn : q.2 ∉ tsupport ζ := fun h ↦ hqK ⟨hq.1, h⟩
        have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport hn
        have hD0 : fderiv ℝ ζ q.2 = 0 := by
          have hev : ζ =ᶠ[𝓝 q.2] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hn)
              fun y hy ↦ eq_zero_of_notMem_tsupport hy
          simpa using hev.fderiv_eq
        simp [h0, hD0]) ((hB1_K.sub hB2_K).add hB3_K)
    have hf_int : IntegrableOn (fun t ↦ ∫ x, β (u_n n t x) * ζ x) (Set.Ioo 0 T) volume :=
      hA_prod.integral_prod_left
    have hGn_int : IntegrableOn (G_n n) (Set.Ioo 0 T) volume := hB_prod.integral_prod_left
    obtain ⟨Fn, hFn_cont, hFn_ae, hFn_diff⟩ :=
      exists_continuousOn_primitive_of_weak_deriv hT hf_int hGn_int fun η hη_cd hη_cs hη_sub ↦ by
        set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ η q.1 * ζ q.2
        have hφ_test : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ :=
          isSmoothCompactTestOn_prod hη_cd hη_cs hη_sub hζ_cd hζ_cs
        have hmoll := mollified_sqrtBregman_continuity_identity hT hpp' hb_meas hDb_meas
          hb_loc hDb_loc hb_lp hDb_lp hb_weak hdiv_lp hu_meas hu_bdd hu_weak hφ_test
          (mollifierScale_pos n) (mollifierScale_le_one n)
        set Kφ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
        have hKφ_sub_univ : Set.Ioo 0 T ×ˢ Kφ ⊆ Set.Ioo 0 T ×ˢ Set.univ :=
          prod_mono le_rfl (subset_univ Kφ)
        have hLHS_univ : (∫ q in Set.Ioo 0 T ×ˢ Kφ,
            (β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                β (u_n n q.1 q.2)) * φ q)) =
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
                divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                  β (u_n n q.1 q.2)) * φ q) :=
          (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioo.prod MeasurableSet.univ) hKφ_sub_univ fun q ⟨hq, hqK⟩ ↦ by
              obtain ⟨h0, h1, h2⟩ := smoothCompactTest_derivs_zero_of_notMem_tsupport
                fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
              simp [h0, h1, h2]).symm
        have hRHS_univ : (∫ q in Set.Ioo 0 T ×ˢ Kφ,
            deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q) =
            ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q :=
          (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            (measurableSet_Ioo.prod MeasurableSet.univ) hKφ_sub_univ fun q ⟨hq, hqK⟩ ↦ by
              have h0 : φ q = 0 := eq_zero_of_notMem_tsupport fun h ↦ hqK ⟨hq.1, ⟨q, h, rfl⟩⟩
              simp [h0]).symm
        have hmoll_eq : (∫ q in Set.Ioo 0 T ×ˢ Kφ,
            (β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                β (u_n n q.1 q.2)) * φ q)) =
            -∫ q in Set.Ioo 0 T ×ˢ Kφ, deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q := hmoll
        rw [hLHS_univ, hRHS_univ] at hmoll_eq
        obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
        obtain ⟨CDη, hCDη⟩ := hη_cs.deriv.exists_bound_of_continuous
          (hη_cd.continuous_deriv (by simp))
        have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
        have hζ_diff : Differentiable ℝ ζ := hζ_cd.differentiable (by simp)
        have hAη_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            deriv η q.1 * (β (u_n n q.1 q.2) * ζ q.2))
            ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
          (hA_prod.norm.const_mul (max CDη 0)).mono'
            (((hη_cd.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable.mul
              hA_prod.aestronglyMeasurable)
            (ae_of_all _ fun q ↦ by
              rw [norm_mul]
              exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) le_rfl
                (norm_nonneg _) (le_max_right _ _))
        have hBη_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            η q.1 * (fderiv ℝ ζ q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) - β (u_n n q.1 q.2)) *
                ζ q.2 +
              deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2))
            ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
          (hB_prod.norm.const_mul (max Cη 0)).mono'
            ((hη_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
              hB_prod.aestronglyMeasurable)
            (ae_of_all _ fun q ↦ by
              rw [norm_mul]
              exact mul_le_mul ((hCη q.1).trans (le_max_left _ _)) le_rfl
                (norm_nonneg _) (le_max_right _ _))
        have hRη_univ : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q)
            (Set.Ioo 0 T ×ˢ Set.univ) volume := by
          rw [IntegrableOn, volume_prod_restrict_Ioo_univ]
          have hB3_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2)
              ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
            rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
            exact integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
              have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport fun h ↦ hqK ⟨hq.1, h⟩
              simp [h0]) hB3_K
          refine (hB3_prod.norm.const_mul (max Cη 0)).mono'
            ((hB3_prod.aestronglyMeasurable.mul
              (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable).congr
              (ae_of_all _ fun q ↦ by dsimp only [φ, Pi.mul_apply, Function.comp_apply]; ring))
            (ae_of_all _ fun q ↦ ?_)
          dsimp only [φ]
          rw [show deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * (η q.1 * ζ q.2) =
              η q.1 * (deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2) by ring, norm_mul]
          exact mul_le_mul ((hCη q.1).trans (le_max_left _ _)) le_rfl
            (norm_nonneg _) (le_max_right _ _)
        have hLHS_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                β (u_n n q.1 q.2)) * φ q)
            (Set.Ioo 0 T ×ˢ Set.univ) volume :=
          integrableOn_renorm_cont_integrand hpp' hb_meas hDb_meas hb_lp hdiv_lp huε_meas
            huε_bdd hβ_c1 hβ_bd φ hφ_test
        have hcomb : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            ((β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                β (u_n n q.1 q.2)) * φ q) +
              deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q) = 0 := by
          rw [integral_add hLHS_int hRη_univ, hmoll_eq]; ring
        have hrew : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
            (β (u_n n q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                β (u_n n q.1 q.2)) * φ q) +
              deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * φ q =
            deriv η q.1 * (β (u_n n q.1 q.2) * ζ q.2) +
              η q.1 * (fderiv ℝ ζ q.2 (β (u_n n q.1 q.2) • b q.1 q.2) -
                divb q.1 q.2 * (u_n n q.1 q.2 * deriv β (u_n n q.1 q.2) -
                  β (u_n n q.1 q.2)) * ζ q.2 +
                deriv β (u_n n q.1 q.2) * R_n n q.1 q.2 * ζ q.2) := fun q ↦ by
          dsimp only [φ]
          rw [deriv_fst_prod η hη_diff ζ q, fderiv_snd_prod η hζ_diff q, smul_apply, smul_eq_mul]
          ring
        rw [volume_prod_restrict_Ioo_univ] at hcomb
        simp_rw [hrew] at hcomb
        rw [integral_add hAη_prod hBη_prod, integral_prod _ hAη_prod,
          integral_prod _ hBη_prod] at hcomb
        have hlhs : (∫ t in Set.Ioo 0 T, ∫ x, deriv η t * (β (u_n n t x) * ζ x)) =
            ∫ t in Set.Ioo 0 T, (∫ x, β (u_n n t x) * ζ x) * deriv η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [integral_const_mul, mul_comm]
        have hrhs : (∫ t in Set.Ioo 0 T, ∫ x, η t *
            (fderiv ℝ ζ x (β (u_n n t x) • b t x) -
              divb t x * (u_n n t x * deriv β (u_n n t x) - β (u_n n t x)) * ζ x +
              deriv β (u_n n t x) * R_n n t x * ζ x)) =
            ∫ t in Set.Ioo 0 T, G_n n t * η t :=
          setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [integral_const_mul, mul_comm]
        linarith [hcomb, hlhs, hrhs]
    have hFn_eq : ∀ t ∈ Set.Icc 0 T, H_n n t = Fn t :=
      eqOn_Icc_of_ae_Ioo (hHn_cont n) hFn_cont ((hHn_ae n).symm.trans hFn_ae)
    exact ⟨hGn_int, fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ by
      rw [hFn_eq t₂ ⟨ht₁.trans ht₁₂, ht₂⟩, hFn_eq t₁ ⟨ht₁, ht₁₂.trans ht₂⟩]
      exact hFn_diff t₁ t₂ ht₁ ht₁₂ ht₂⟩
  -- 2. Prove `∫ t in Ioo 0 T, |G_u t - G_n n t| → 0` as `n → ∞`!
  have hG_diff_lim : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioo 0 T, ‖G_u t - G_n n t‖) atTop (𝓝 0) := by
    have hcomm_lim := tendsto_integral_norm_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
      (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hb_lp hDb_lp hu_meas hu_bdd hK
    -- Bound `‖G_u t - G_n n t‖` by spatial difference on `K` + commutator norm on `K`
    set F_main : ℕ → ℝ → ℝ := fun n t ↦
      CDζ * (∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖) +
        (eLpNorm (divb t) ⊤ volume).toReal * Cζ * (∫ x in K, ‖u t x - u_n n t x‖)
    set C1_K : ℝ :=
      (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)).toReal
    have hC1_fin :
        eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K) < ⊤ := by
      have _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      exact (memLp_const (1 : ℝ)).eLpNorm_lt_top
    have hb_int_t : IntegrableOn (fun t ↦ (eLpNorm (b t) p (volume.restrict K)).toReal)
        (Set.Ioo 0 T) volume :=
      integrable_toReal_of_lintegral_ne_top
        (measurable_eLpNorm_of_measurable p hb_meas).aemeasurable (hb_lp K hK).ne
    have hdiv_int_t : IntegrableOn (fun t ↦ (eLpNorm (divb t) ⊤ volume).toReal)
        (Set.Ioo 0 T) volume :=
      integrable_toReal_of_lintegral_ne_top
        (measurable_eLpNorm_of_measurable ⊤ hdiv_meas).aemeasurable hdiv_lp.ne
    set dom_t : ℝ → ℝ := fun t ↦
      CDζ * (2 * M * (eLpNorm (b t) p (volume.restrict K)).toReal) +
        (eLpNorm (divb t) ⊤ volume).toReal * Cζ * (2 * M * C1_K)
    have hdom_int : IntegrableOn dom_t (Set.Ioo 0 T) volume :=
      (hb_int_t.const_mul (2 * M) |>.const_mul CDζ).add
        ((hdiv_int_t.mul_const Cζ).mul_const (2 * M * C1_K))
    have hFm_meas : ∀ n : ℕ, AEStronglyMeasurable (F_main n) (volume.restrict (Set.Ioo 0 T)) :=
      fun n ↦ by
        have hum := measurable_mollifySpace_spacetime hu_meas
          (mollifierScale n) (mollifierScale_pos n)
        have h1 : Measurable (fun t ↦ ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖) :=
          (((hu_meas.sub hum).norm.mul hb_meas.norm).stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict K)).measurable
        have h2 : Measurable (fun t ↦ ∫ x in K, ‖u t x - u_n n t x‖) :=
          ((hu_meas.sub hum).norm.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict K)).measurable
        exact ((measurable_const.mul h1).add
          (((measurable_eLpNorm_of_measurable ⊤ hdiv_meas).ennreal_toReal.mul_const Cζ).mul
            h2)).aestronglyMeasurable
    have hMt_M : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        MemLp (u t) p' volume ∧ eLpNorm (u t) p' volume ≤ ENNReal.ofReal M := by
      filter_upwards [(ae_restrict_mem measurableSet_Ioo), hv_ae_u] with t ht hvt
      rw [← hvt]
      exact ⟨memLp_iff.mpr ((hv_bdd t (Ioo_subset_Icc_self ht)).trans_lt ENNReal.ofReal_lt_top),
        hv_bdd t (Ioo_subset_Icc_self ht)⟩
    have hb_ae := ae_eLpNorm_lt_top_of_lintegral_lt_top p hb_meas (hb_lp K hK)
    have hFm_bound : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ‖F_main n t‖ ≤ dom_t t := fun n ↦ by
      filter_upwards [hMt_M, hb_ae] with t ⟨hu_mem, hu_le⟩ hb_lt
      have hw_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
        hpp'.symm.one_le hu_mem
      have hw_le : eLpNorm (u_n n t) p' volume ≤ ENNReal.ofReal M :=
        (mollifySpace_eLpNorm_le _ (mollifierScale_pos n) p' hpp'.symm.one_le
          hu_mem.aestronglyMeasurable).trans hu_le
      have hdiff_le : eLpNorm (u t - u_n n t) p' volume ≤ ENNReal.ofReal (2 * M) := by
        have _ := hu_mem.aestronglyMeasurable
        have _ := hw_mem.aestronglyMeasurable
        exact (eLpNorm_sub_le hpp'.symm.one_le).trans ((add_le_add hu_le hw_le).trans_eq
          (by rw [← ENNReal.ofReal_add hM hM]; ring_nf))
      have h_b_prod : ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖ ≤
          2 * M * (eLpNorm (b t) p (volume.restrict K)).toReal := by
        have hm1 : AEStronglyMeasurable (fun x ↦ ‖u t x - u_n n t x‖ * ‖b t x‖)
            (volume.restrict K) :=
          ((hu_mem.sub hw_mem).aestronglyMeasurable.restrict.norm).mul
            (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable.norm
        have heq : ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖ =
            (∫⁻ x in K, ‖u t x - u_n n t x‖ₑ * ‖b t x‖ₑ).toReal := by
          rw [setIntegral_congr_fun hK.measurableSet fun x _ ↦
              (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm,
            integral_norm_eq_lintegral_eNorm hm1]
          congr 1; refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        have hen : ∫⁻ x in K, ‖u t x - u_n n t x‖ₑ * ‖b t x‖ₑ ≤
            ENNReal.ofReal (2 * M) * eLpNorm (b t) p (volume.restrict K) :=
          (lintegral_enorm_mul_enorm_le hpp'.symm
            (hu_mem.sub hw_mem).aestronglyMeasurable.restrict
            (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans
            (mul_le_mul_left
              ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hdiff_le) _)
        rw [heq]
        calc (∫⁻ x in K, ‖u t x - u_n n t x‖ₑ * ‖b t x‖ₑ).toReal
            ≤ (ENNReal.ofReal (2 * M) * eLpNorm (b t) p (volume.restrict K)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb_lt.ne) hen
          _ = 2 * M * (eLpNorm (b t) p (volume.restrict K)).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have h_l1 : ∫ x in K, ‖u t x - u_n n t x‖ ≤ 2 * M * C1_K := by
        have hm2 : AEStronglyMeasurable (fun x ↦ u t x - u_n n t x) (volume.restrict K) :=
          (hu_mem.sub hw_mem).aestronglyMeasurable.restrict
        rw [integral_norm_eq_lintegral_eNorm hm2]
        have hen : ∫⁻ x in K, ‖u t x - u_n n t x‖ₑ ≤
            eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K) *
              ENNReal.ofReal (2 * M) :=
          (lintegral_enorm_le_eLpNorm_mul_const hpp'.symm hm2).trans
            (mul_le_mul_right
              ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hdiff_le) _)
        calc (∫⁻ x in K, ‖u t x - u_n n t x‖ₑ).toReal
            ≤ (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K) *
                ENNReal.ofReal (2 * M)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hC1_fin.ne ENNReal.ofReal_ne_top) hen
          _ = 2 * M * C1_K := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
      have hnn : 0 ≤ F_main n t :=
        add_nonneg
          (mul_nonneg (le_max_right _ _)
            (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
            (integral_nonneg fun _ ↦ norm_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      exact add_le_add
        (mul_le_mul_of_nonneg_left h_b_prod (le_max_right _ _))
        (mul_le_mul_of_nonneg_left h_l1 (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)))
    have hF_main_lim : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioo 0 T, F_main n t) atTop (𝓝 0) := by
      have hFm_pt : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          Tendsto (fun n ↦ F_main n t) atTop (𝓝 0) := by
        filter_upwards [hMt_M, hb_ae, hgood] with t ⟨hu_mem, hu_le⟩ hb_lt ⟨_, _, hu_loc, hb_tloc, _⟩
        have hL1_lim : Tendsto (fun n ↦ ∫ x in K, ‖u t x - u_n n t x‖) atTop (𝓝 0) := by
          have hen_lim : Tendsto (fun n ↦ ∫⁻ x in K, ‖u_n n t x - u t x‖ₑ) atTop (𝓝 0) :=
            tendsto_mollifySpace_setLIntegral_sub hu_loc hK
          have htoR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen_lim
          rw [ENNReal.toReal_zero] at htoR
          refine htoR.congr fun n ↦ ?_
          have hm_sub : AEStronglyMeasurable (fun x ↦ u t x - u_n n t x) (volume.restrict K) :=
            (hu_mem.sub (mollifySpace_memLp _ (mollifierScale_pos n) p' hpp'.symm.one_le
              hu_mem)).aestronglyMeasurable.restrict
          have hsym : ∫⁻ x in K, ‖u_n n t x - u t x‖ₑ = ∫⁻ x in K, ‖u t x - u_n n t x‖ₑ :=
            lintegral_congr fun x ↦ by rw [eNorm_sub_rev]
          rw [Function.comp_apply, hsym, ← integral_norm_eq_lintegral_eNorm hm_sub]
        have hb_lim : Tendsto (fun n ↦ ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖) atTop (𝓝 0) := by
          by_cases htop : p' = ⊤
          · subst htop
            have hp1 : p = 1 :=
              let _ := hpp'.symm
              (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
            subst hp1
            refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
            have hen_lim : Tendsto (fun k ↦ ∫⁻ x in K, ‖u_n (ns k) t x - u t x‖ₑ) atTop (𝓝 0) :=
              (tendsto_mollifySpace_setLIntegral_sub hu_loc hK).comp hns
            have htend_meas : TendstoInMeasure (volume.restrict K)
                (fun k x ↦ u_n (ns k) t x) atTop (u t) := by
              refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hen_lim.congr fun k ↦ ?_)
              have hm : AEStronglyMeasurable (fun x ↦ u_n (ns k) t x - u t x)
                  (volume.restrict K) :=
                ((mollifySpace_memLp _ (mollifierScale_pos _) ⊤ le_top hu_mem).sub
                  hu_mem).aestronglyMeasurable.restrict
              exact (eLpNorm_one_eq_lintegral_eNorm hm).symm
            obtain ⟨ms, _, hms_ae⟩ := htend_meas.exists_seq_tendsto_ae
            refine ⟨ms, ?_⟩
            have hbK_int : IntegrableOn (fun x ↦ 2 * M * ‖b t x‖) K volume :=
              (hb_tloc.integrableOn_isCompact hK).norm.const_mul (2 * M)
            have hule : ∀ᵐ y ∂volume, ‖u t y‖ ≤ M := by
              filter_upwards [eNorm_ae_le_eLpNormEssSup (u t) volume] with y hy
              have hy' : ‖u t y‖ₑ ≤ ENNReal.ofReal M :=
                hy.trans ((eLpNorm_exponent_top hu_mem.aestronglyMeasurable).ge.trans hu_le)
              rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at hy'
            have hdct := tendsto_integral_of_dominated_convergence
              (F := fun j x ↦ ‖u t x - u_n (ns (ms j)) t x‖ * ‖b t x‖)
              (f := fun _ ↦ 0) (fun x ↦ 2 * M * ‖b t x‖)
              (fun j ↦ (((hu_mem.sub (mollifySpace_memLp _ (mollifierScale_pos _) ⊤ le_top
                hu_mem)).aestronglyMeasurable.restrict.norm).mul
                hb_tloc.aestronglyMeasurable.restrict.norm))
              hbK_int
              (fun j ↦ (ae_restrict_of_ae hule).mono fun x hx ↦ by
                have hm := norm_mollifySpace_le (mollifierScale (ns (ms j)))
                  (mollifierScale_pos _) hM hule x
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith))
                  (norm_nonneg _))
              (hms_ae.mono fun x hx ↦ by
                have h0 : Tendsto (fun j ↦ ‖u t x - u_n (ns (ms j)) t x‖) atTop (𝓝 0) := by
                  simpa only [sub_self, norm_zero] using
                    ((tendsto_const_nhds (x := u t x)).sub hx).norm
                simpa only [zero_mul] using h0.mul_const ‖b t x‖)
            simpa only [integral_zero] using hdct
          · have _ : Fact (1 ≤ p') := ⟨hpp'.symm.one_le⟩
            have hlp'_lim := tendsto_mollifySpace_eLpNorm_sub htop hu_mem
            have htoR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp'_lim
            rw [ENNReal.toReal_zero] at htoR
            have hprod_lim : Tendsto (fun n ↦
                (eLpNorm (u_n n t - u t) p' volume).toReal *
                  (eLpNorm (b t) p (volume.restrict K)).toReal) atTop (𝓝 0) := by
              have hmul := htoR.mul_const (eLpNorm (b t) p (volume.restrict K)).toReal
              rw [zero_mul] at hmul
              exact hmul.congr fun n ↦ rfl
            refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
              mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_) hprod_lim
            have hw_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
              hpp'.symm.one_le hu_mem
            have hm1 : AEStronglyMeasurable (fun x ↦ ‖u t x - u_n n t x‖ * ‖b t x‖)
                (volume.restrict K) :=
              ((hu_mem.sub hw_mem).aestronglyMeasurable.restrict.norm).mul
                (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable.norm
            have heq : ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖ =
                (∫⁻ x in K, ‖u_n n t x - u t x‖ₑ * ‖b t x‖ₑ).toReal := by
              calc ∫ x in K, ‖u t x - u_n n t x‖ * ‖b t x‖
                  = ∫ x in K, ‖‖u t x - u_n n t x‖ * ‖b t x‖‖ :=
                    setIntegral_congr_fun hK.measurableSet fun x _ ↦
                      (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
                _ = (∫⁻ x in K, ‖‖u t x - u_n n t x‖ * ‖b t x‖‖ₑ).toReal :=
                    integral_norm_eq_lintegral_eNorm hm1
                _ = (∫⁻ x in K, ‖u_n n t x - u t x‖ₑ * ‖b t x‖ₑ).toReal := by
                    congr 1; refine lintegral_congr fun x ↦ ?_
                    rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
                      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, eNorm_sub_rev]
            have hen : ∫⁻ x in K, ‖u_n n t x - u t x‖ₑ * ‖b t x‖ₑ ≤
                eLpNorm (u_n n t - u t) p' volume * eLpNorm (b t) p (volume.restrict K) :=
              (lintegral_enorm_mul_enorm_le hpp'.symm
                (hw_mem.sub hu_mem).aestronglyMeasurable.restrict
                (hb_meas.comp measurable_prodMk_left).aestronglyMeasurable).trans
                (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
            rw [heq, ← ENNReal.toReal_mul]
            exact ENNReal.toReal_mono
              (ENNReal.mul_ne_top (hw_mem.sub hu_mem).eLpNorm_lt_top.ne hb_lt.ne) hen
        have hsum0 : Tendsto (fun n ↦ F_main n t) atTop
            (𝓝 (CDζ * 0 + (eLpNorm (divb t) ⊤ volume).toReal * Cζ * 0)) :=
          (hb_lim.const_mul CDζ).add (hL1_lim.const_mul _)
        simpa using hsum0
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence dom_t hFm_meas hdom_int hFm_bound hFm_pt
    have hcomm_Cζ : Tendsto (fun n : ℕ ↦
        (∫ t in Set.Ioo 0 T, F_main n t) +
          Cζ * ∫ q in Set.Ioo 0 T ×ˢ K, ‖R_n n q.1 q.2‖) atTop (𝓝 0) := by
      have hadd := hF_main_lim.add (hcomm_lim.const_mul Cζ)
      rw [mul_zero, add_zero] at hadd
      exact hadd
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcomm_Cζ
    have hR_raw : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ R_n n q.1 q.2)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := by
      rw [← volume_prod_restrict_Ioo_compact, ← IntegrableOn]
      exact integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas
        (hgood.mono fun _ ht ↦ ht.2.2.2.2.2.1) hDb_lp hu_meas hu_bdd hK
        (mollifierScale_pos n) (mollifierScale_le_one n)
    have hR_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖R_n n q.1 q.2‖)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := hR_raw.norm
    have hR_fub : Cζ * (∫ q in Set.Ioo 0 T ×ˢ K, ‖R_n n q.1 q.2‖) =
        ∫ t in Set.Ioo 0 T, Cζ * (∫ x in K, ‖R_n n t x‖) := by
      rw [volume_prod_restrict_Ioo_compact, integral_prod _ hR_prod, ← integral_const_mul]
    rw [hR_fub]
    have hFm_int : IntegrableOn (F_main n) (Set.Ioo 0 T) volume :=
      hdom_int.mono' (hFm_meas n) (hFm_bound n)
    rw [← integral_add hFm_int (hR_prod.integral_prod_left.const_mul Cζ)]
    refine integral_mono_ae (hGu_int.sub (hGn_int_and_diff n).1).norm
      (hFm_int.add (hR_prod.integral_prod_left.const_mul Cζ)) ?_
    filter_upwards [hgood, hR_raw.prod_right_ae] with t ⟨hu_mem, _, hu_loc, hb_tloc, _, _,
      hb_tlp, _, hdiv_t_lt⟩ hRt_raw
    have hzero_compl : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ x ∉ K, fderiv ℝ ζ x (β (g x) • b t x) -
          divb t x * (g x * deriv β (g x) - β (g x)) * ζ x = 0 := fun g x hx ↦ by
      have hx_ts : x ∉ tsupport ζ := hx
      have h0 : ζ x = 0 := eq_zero_of_notMem_tsupport hx_ts
      have hD0 : fderiv ℝ ζ x = 0 := by
        have hev : ζ =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hx_ts)
            fun y hy ↦ eq_zero_of_notMem_tsupport hy
        simpa using hev.fderiv_eq
      simp [h0, hD0]
    have hGu_K : G_u t = ∫ x in K,
        (fderiv ℝ ζ x (β (u t x) • b t x) -
          divb t x * (u t x * deriv β (u t x) - β (u t x)) * ζ x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero_compl (u t))).symm
    have hGn_K : G_n n t = ∫ x in K,
        (fderiv ℝ ζ x (β (u_n n t x) • b t x) -
          divb t x * (u_n n t x * deriv β (u_n n t x) - β (u_n n t x)) * ζ x +
          deriv β (u_n n t x) * R_n n t x * ζ x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hx_ts : x ∉ tsupport ζ := hx
        rw [hzero_compl (u_n n t) x hx, eq_zero_of_notMem_tsupport hx_ts]; ring).symm
    have hw_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
      hpp'.symm.one_le hu_mem
    have hdiv_le : ∀ᵐ x ∂volume.restrict K, ‖divb t x‖ ≤ (eLpNorm (divb t) ⊤ volume).toReal := by
      refine ae_mono Measure.restrict_le_self ?_
      have hm_d : AEStronglyMeasurable (divb t) volume :=
        (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
      filter_upwards [eNorm_ae_le_eLpNormEssSup (divb t) volume] with x hx
      have hx' : ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume :=
        hx.trans (eLpNorm_exponent_top hm_d).ge
      rw [← ofReal_norm] at hx'
      exact (ENNReal.ofReal_le_iff_le_toReal hdiv_t_lt.ne).mp hx'
    have h1K : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) K volume :=
      integrableOn_const hK.measure_lt_top.ne
    have hi_slice : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g p' volume →
        IntegrableOn (fun x ↦ fderiv ℝ ζ x (β (g x) • b t x) -
          divb t x * (g x * deriv β (g x) - β (g x)) * ζ x) K volume := fun {g} hg_mem ↦ by
      have h1 : IntegrableOn (fun x ↦ fderiv ℝ ζ x (β (g x) • b t x)) K volume :=
        ((integrableOn_mul_norm_compact hpp' hg_mem hb_tloc (hb_tlp K hK)).const_mul CDζ).mono'
          (((continuous_fst : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
            (continuous_snd : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
            ).comp_aestronglyMeasurable
            ((hζ_cd.continuous_fderiv (by simp)).aestronglyMeasurable.restrict.prodMk
              ((hβ_c1.continuous.comp_aestronglyMeasurable
                hg_mem.aestronglyMeasurable.restrict).smul
                hb_tloc.aestronglyMeasurable.restrict)))
          (ae_of_all _ fun x ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
            rw [norm_smul, Real.norm_eq_abs (β _), abs_of_nonneg (sqrtBregmanRenorm_nonneg _)]
            exact mul_le_mul (hCDζ x)
              (mul_le_mul_of_nonneg_right (sqrtBregmanRenorm_le_abs _) (norm_nonneg _))
              (mul_nonneg (sqrtBregmanRenorm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
      have hdef_cont : Continuous (fun s ↦ s * deriv β s - β s) :=
        (continuous_id.mul (hβ_c1.continuous_deriv le_rfl)).sub hβ_c1.continuous
      have h2 : IntegrableOn (fun x ↦ divb t x * (g x * deriv β (g x) - β (g x)) * ζ x) K volume :=
        (h1K.const_mul ((eLpNorm (divb t) ⊤ volume).toReal * Cζ)).mono'
          (((hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable.restrict.mul
            (hdef_cont.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable.restrict)).mul
            hζ_cd.continuous.aestronglyMeasurable.restrict)
          (hdiv_le.mono fun x hx ↦ by
            rw [norm_mul, norm_mul, mul_one]
            have hge1 : 1 ≤ √(g x ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (g x)])
            have hdef_le : ‖g x * deriv β (g x) - β (g x)‖ ≤ 1 := by
              rw [Real.norm_eq_abs, sqrtBregmanRenorm_defect_eq,
                abs_of_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hge1))]
              linarith [show 0 < 1 / √(g x ^ 2 + 1) by positivity]
            exact (mul_le_mul (mul_le_mul hx hdef_le (norm_nonneg _) ENNReal.toReal_nonneg)
              (hCζ x) (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg zero_le_one)).trans_eq
              (by ring))
      exact h1.sub h2
    have hi_u := hi_slice hu_mem
    have hi_n : IntegrableOn (fun x ↦
        fderiv ℝ ζ x (β (u_n n t x) • b t x) -
          divb t x * (u_n n t x * deriv β (u_n n t x) - β (u_n n t x)) * ζ x +
          deriv β (u_n n t x) * R_n n t x * ζ x) K volume := by
      refine (hi_slice hw_mem).add ((hRt_raw.norm.const_mul Cζ).mono'
        ((((hβ_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable
          hw_mem.aestronglyMeasurable.restrict).mul hRt_raw.aestronglyMeasurable).mul
          hζ_cd.continuous.aestronglyMeasurable.restrict)
        (ae_of_all _ fun x ↦ ?_))
      rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv β _)]
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_right (abs_deriv_sqrtBregmanRenorm_le _) (norm_nonneg _))
        (hCζ x) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring)
    have hub_diff : IntegrableOn (fun x ↦ ‖u t x - u_n n t x‖ * ‖b t x‖) K volume :=
      integrableOn_mul_norm_compact hpp' (hu_mem.sub hw_mem) hb_tloc (hb_tlp K hK)
    have hl1_diff : IntegrableOn (fun x ↦ ‖u t x - u_n n t x‖) K volume :=
      ((hu_mem.sub hw_mem).locallyIntegrable hpp'.symm.one_le).integrableOn_isCompact hK |>.norm
    rw [hGu_K, hGn_K, ← integral_sub hi_u hi_n]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt_le : ∀ᵐ x ∂volume.restrict K,
        ‖(fderiv ℝ ζ x (β (u t x) • b t x) -
            divb t x * (u t x * deriv β (u t x) - β (u t x)) * ζ x) -
          (fderiv ℝ ζ x (β (u_n n t x) • b t x) -
            divb t x * (u_n n t x * deriv β (u_n n t x) - β (u_n n t x)) * ζ x +
            deriv β (u_n n t x) * R_n n t x * ζ x)‖ ≤
        CDζ * (‖u t x - u_n n t x‖ * ‖b t x‖) +
          (eLpNorm (divb t) ⊤ volume).toReal * Cζ * ‖u t x - u_n n t x‖ +
          Cζ * ‖R_n n t x‖ := by
      filter_upwards [hdiv_le] with x hdx
      have hsplit :
          (fderiv ℝ ζ x (β (u t x) • b t x) -
            divb t x * (u t x * deriv β (u t x) - β (u t x)) * ζ x) -
          (fderiv ℝ ζ x (β (u_n n t x) • b t x) -
            divb t x * (u_n n t x * deriv β (u_n n t x) - β (u_n n t x)) * ζ x +
            deriv β (u_n n t x) * R_n n t x * ζ x) =
          fderiv ℝ ζ x ((β (u t x) - β (u_n n t x)) • b t x) -
            divb t x * ((u t x * deriv β (u t x) - β (u t x)) -
              (u_n n t x * deriv β (u_n n t x) - β (u_n n t x))) * ζ x -
            deriv β (u_n n t x) * R_n n t x * ζ x := by
        rw [sub_smul, map_sub]; ring
      rw [hsplit]
      have ht1 : ‖fderiv ℝ ζ x ((β (u t x) - β (u_n n t x)) • b t x)‖ ≤
          CDζ * (‖u t x - u_n n t x‖ * ‖b t x‖) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs (β _ - β _)]
        exact mul_le_mul (hCDζ x)
          (mul_le_mul_of_nonneg_right
            ((abs_sqrtBregmanRenorm_sub_le _ _).trans_eq (Real.norm_eq_abs _).symm)
            (norm_nonneg _))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (le_max_right _ _)
      have ht2 : ‖divb t x * ((u t x * deriv β (u t x) - β (u t x)) -
            (u_n n t x * deriv β (u_n n t x) - β (u_n n t x))) * ζ x‖ ≤
          (eLpNorm (divb t) ⊤ volume).toReal * Cζ * ‖u t x - u_n n t x‖ := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (_ - _)]
        exact (mul_le_mul
          (mul_le_mul hdx
            ((abs_sqrtBregmanRenorm_defect_sub_le _ _).trans_eq (Real.norm_eq_abs _).symm)
            (abs_nonneg _) ENNReal.toReal_nonneg)
          (hCζ x) (norm_nonneg _)
          (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).trans_eq (by ring)
      have ht3 : ‖deriv β (u_n n t x) * R_n n t x * ζ x‖ ≤ Cζ * ‖R_n n t x‖ := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (deriv β _)]
        exact (mul_le_mul
          (mul_le_mul_of_nonneg_right (abs_deriv_sqrtBregmanRenorm_le _) (norm_nonneg _))
          (hCζ x) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring)
      exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
        (add_le_add (add_le_add ht1 ht2) ht3)
    have hrhs_12 : IntegrableOn (fun x ↦
        CDζ * (‖u t x - u_n n t x‖ * ‖b t x‖) +
          (eLpNorm (divb t) ⊤ volume).toReal * Cζ * ‖u t x - u_n n t x‖) K volume :=
      (hub_diff.const_mul CDζ).add
        (hl1_diff.const_mul ((eLpNorm (divb t) ⊤ volume).toReal * Cζ))
    have hrhs_3 : IntegrableOn (fun x ↦ Cζ * ‖R_n n t x‖) K volume :=
      hRt_raw.norm.const_mul Cζ
    refine (integral_mono_ae (hi_u.sub hi_n).norm (hrhs_12.add hrhs_3) hpt_le).trans_eq ?_
    change ∫ x in K, ((fun y ↦ CDζ * (‖u t y - u_n n t y‖ * ‖b t y‖) +
          (eLpNorm (divb t) ⊤ volume).toReal * Cζ * ‖u t y - u_n n t y‖) x +
          Cζ * ‖R_n n t x‖) = F_main n t + Cζ * ∫ x in K, ‖R_n n t x‖
    rw [integral_add hrhs_12 hrhs_3, integral_const_mul Cζ]
    congr 1
    change ∫ x in K, ((fun y ↦ CDζ * (‖u t y - u_n n t y‖ * ‖b t y‖)) x +
        ((eLpNorm (divb t) ⊤ volume).toReal * Cζ) * ‖u t x - u_n n t x‖) = F_main n t
    rw [integral_add (hub_diff.const_mul CDζ)
      (hl1_diff.const_mul ((eLpNorm (divb t) ⊤ volume).toReal * Cζ)),
      integral_const_mul, integral_const_mul]
  -- 3. Anchor at a good slice `tStar ∈ Ioo 0 T` and pass to the limit `n → ∞` at `t₀ ∈ Icc 0 T`!
  have hμIoo_ne : volume.restrict (Set.Ioo 0 T) ≠ 0 := fun h0 ↦ by
    have hv : volume (Set.Ioo 0 T) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
    rw [Real.volume_Ioo, sub_zero] at hv
    exact (ENNReal.ofReal_pos.mpr hT).ne' hv
  have _ : (ae (volume.restrict (Set.Ioo 0 T))).NeBot := ae_neBot.mpr hμIoo_ne
  obtain ⟨tStar, ⟨⟨htS_mem, hvtS⟩, hFζ_tS⟩, _⟩ :=
    ((((ae_restrict_mem measurableSet_Ioo).and hv_ae_u).and hFζ_ae).and hgood).exists
  have htS_Icc : tStar ∈ Set.Icc 0 T := Ioo_subset_Icc_self htS_mem
  have hInt_βζ : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g p' volume →
      Integrable (fun x ↦ β (g x) * ζ x) volume := fun {g} hg_mem ↦ by
    have hind : (fun x ↦ β (g x) * ζ x) = K.indicator fun x ↦ β (g x) * ζ x := funext fun x ↦ by
      by_cases hx : x ∈ K
      · exact (Set.indicator_of_mem hx (fun y ↦ β (g y) * ζ y)).symm
      · have hx_ts : x ∉ tsupport ζ := hx
        rw [Set.indicator_of_notMem hx, eq_zero_of_notMem_tsupport hx_ts, mul_zero]
    rw [hind, integrable_indicator_iff hK.measurableSet]
    exact (((hg_mem.locallyIntegrable hpp'.symm.one_le).integrableOn_isCompact hK).norm.const_mul
      Cζ).mono'
      ((hβ_c1.continuous.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable.restrict).mul
        hζ_cd.continuous.aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs (β _), abs_of_nonneg (sqrtBregmanRenorm_nonneg _), mul_comm]
        exact mul_le_mul (hCζ x) (sqrtBregmanRenorm_le_abs _)
          (sqrtBregmanRenorm_nonneg _) (le_max_right _ _))
  have hv_moll_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun n ↦ H_n n t) atTop (𝓝 (∫ x, β (v t x) * ζ x)) := fun t ht ↦ by
    have hvt_mem : MemLp (v t) p' volume :=
      memLp_iff.mpr ((hv_bdd t ht).trans_lt ENNReal.ofReal_lt_top)
    have hvt_loc : LocallyIntegrable (v t) volume := hvt_mem.locallyIntegrable hpp'.symm.one_le
    have htoR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_mollifySpace_setLIntegral_sub hvt_loc hK)
    rw [ENNReal.toReal_zero] at htoR
    have hscaled : Tendsto (fun n ↦ Cζ *
        (∫⁻ x in K, ‖mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (v t) x -
          v t x‖ₑ).toReal) atTop (𝓝 0) := by
      have hm := htoR.const_mul Cζ
      rw [mul_zero] at hm
      exact hm
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hscaled
    set vn : EuclideanSpace ℝ (Fin d) → ℝ :=
      mollifySpace volume (mollifierScale n) (mollifierScale_pos n) (v t)
    have hvn_mem := mollifySpace_memLp (mollifierScale n) (mollifierScale_pos n) p'
      hpp'.symm.one_le hvt_mem
    have hInt_vt := hInt_βζ hvt_mem
    have hInt_vn := hInt_βζ hvn_mem
    dsimp only [H_n]
    rw [← integral_sub hInt_vn hInt_vt]
    have hK_eq : (∫ x, (β (vn x) * ζ x - β (v t x) * ζ x)) =
        ∫ x in K, (β (vn x) - β (v t x)) * ζ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hx_ts : x ∉ tsupport ζ := hx
        simp [eq_zero_of_notMem_tsupport hx_ts]]
      exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by ring
    rw [hK_eq]
    have hm_sub : AEStronglyMeasurable (fun x ↦ vn x - v t x) (volume.restrict K) :=
      (hvn_mem.sub hvt_mem).aestronglyMeasurable.restrict
    have hdiff_int : IntegrableOn (fun x ↦ ‖vn x - v t x‖) K volume :=
      (((hvn_mem.sub hvt_mem).locallyIntegrable hpp'.symm.one_le).integrableOn_isCompact hK).norm
    have hsub_K : IntegrableOn (fun x ↦ (β (vn x) - β (v t x)) * ζ x) K volume :=
      (hInt_vn.sub hInt_vt).integrableOn.congr_fun
        (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) hK.measurableSet
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hsub_K.norm (hdiff_int.const_mul Cζ)
      (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
    · change ‖(β (vn x) - β (v t x)) * ζ x‖ ≤ Cζ * ‖vn x - v t x‖
      rw [norm_mul, Real.norm_eq_abs (β _ - β _), mul_comm Cζ]
      exact mul_le_mul ((abs_sqrtBregmanRenorm_sub_le _ _).trans_eq (Real.norm_eq_abs _).symm)
        (hCζ x) (norm_nonneg _) (norm_nonneg _)
    · rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hm_sub]
  intro t₀ ht₀
  have hdiff_lim : Tendsto (fun n ↦ (Fζ t₀ - H_n n t₀) - (Fζ tStar - H_n n tStar)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hG_diff_lim
    have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        ‖(Fζ b - H_n n b) - (Fζ a - H_n n a)‖ ≤ ∫ s in Set.Ioo 0 T, ‖G_u s - G_n n s‖ :=
      fun {a b} ha hab hb ↦ by
        have h1 := hFζ_diff a b ha hab hb
        have h2 := (hGn_int_and_diff n).2 a b ha hab hb
        have hIoo_sub : Set.Ioo a b ⊆ Set.Ioo 0 T :=
          fun s hs ↦ ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
        have hGu_Ioc : IntegrableOn G_u (Set.Ioc a b) volume :=
          (hGu_int.mono_set hIoo_sub).congr_set_ae Ioo_ae_eq_Ioc.symm
        have hGn_Ioc : IntegrableOn (G_n n) (Set.Ioc a b) volume :=
          ((hGn_int_and_diff n).1.mono_set hIoo_sub).congr_set_ae Ioo_ae_eq_Ioc.symm
        have heq : (Fζ b - H_n n b) - (Fζ a - H_n n a) =
            ∫ s in Set.Ioo a b, (G_u s - G_n n s) := by
          calc (Fζ b - H_n n b) - (Fζ a - H_n n a)
              = (Fζ b - Fζ a) - (H_n n b - H_n n a) := by ring
            _ = (∫ s in Set.Ioc a b, G_u s) - ∫ s in Set.Ioc a b, G_n n s := by rw [h1, h2]
            _ = ∫ s in Set.Ioc a b, (G_u s - G_n n s) := (integral_sub hGu_Ioc hGn_Ioc).symm
            _ = ∫ s in Set.Ioo a b, (G_u s - G_n n s) := setIntegral_congr_set Ioo_ae_eq_Ioc.symm
        rw [heq]
        exact (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_set (hGu_int.sub (hGn_int_and_diff n).1).norm
            (ae_of_all _ fun _ ↦ norm_nonneg _) hIoo_sub.eventuallySubset)
    rcases le_total tStar t₀ with hle | hle
    · exact hstep htS_Icc.1 hle ht₀.2
    · rw [← norm_neg, show -((Fζ t₀ - H_n n t₀) - (Fζ tStar - H_n n tStar)) =
        (Fζ tStar - H_n n tStar) - (Fζ t₀ - H_n n t₀) by ring]
      exact hstep ht₀.1 hle htS_Icc.2
  have htS_lim : Tendsto (fun n ↦ Fζ tStar - H_n n tStar) atTop (𝓝 0) := by
    have hF_eq : Fζ tStar = ∫ x, β (v tStar x) * ζ x := by
      have h1 : ∫ x, β (u tStar x) * ζ x = Fζ tStar := hFζ_tS
      rw [← h1, hvtS]
    have h0 := (tendsto_const_nhds (x := Fζ tStar)).sub (hv_moll_lim tStar htS_Icc)
    rwa [← hF_eq, sub_self] at h0
  have ht0_diff : Tendsto (fun n ↦ Fζ t₀ - H_n n t₀) atTop (𝓝 0) := by
    simpa only [add_zero, sub_add_cancel] using hdiff_lim.add htS_lim
  have ht0_lim1 : Tendsto (fun n ↦ H_n n t₀) atTop (𝓝 (Fζ t₀)) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := Fζ t₀)).sub ht0_diff
  exact tendsto_nhds_unique ht0_lim1 (hv_moll_lim t₀ ht₀)

end UniformBregmanTrace

end MeasureTheory.ContinuityTransportProof
