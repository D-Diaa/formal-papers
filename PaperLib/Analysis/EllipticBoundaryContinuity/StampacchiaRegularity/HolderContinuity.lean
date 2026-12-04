module

public import PaperLib.Analysis.EllipticBoundaryContinuity.AdjointComparison
public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.Analysis.EllipticBoundaryContinuity.BoundaryOscillation
import PaperLib.Analysis.EllipticBoundaryContinuity.Counterexamples
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous

/-!
# Stampacchia--De Giorgi--Nash--Moser Global Boundary Continuity and Hölder Regularity

Under standard Lean axioms, global boundary continuity, global $\alpha$-Hölder continuity, and
combined
$W_0^{1,2} + C(\overline{\Omega})$ a priori estimates for divergence-form uniformly elliptic
Dirichlet problems $-\mathrm{div}(a \nabla u) + c u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$,
with measurable uniformly elliptic $a$ (not assumed symmetric), bounded nonnegative $c$, and
$f \in L^r(\Omega, \mu)$ ($r > \max(1, n / 2)$), on bounded open domains with uniform exterior
measure density (including bounded Lipschitz domains and Euclidean balls), together with adjoint,
$L^\infty$, low-dimensional ($1 \le n \le 3$) $L^2$, difference-stability, and pointwise comparison
corollaries plus the planar unit-disk positive witness.

## Main declarations

* `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity`,
  `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_isLipschitzDomain`,
  `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_hasLipschitzBoundary`,
  `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_ball`:
  global boundary continuity, $\alpha$-Hölder regularity, and combined $W_0^{1,2} +
  C(\overline{\Omega})$ bounds under exterior measure density, on Lipschitz domains, and on balls.
* `TauCeti.PDE.exists_adjoint_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity`,
  `TauCeti.PDE.exists_memLp_top_and_isContinuousRepresentative_of_hasExteriorMeasureDensity`,
  `TauCeti.PDE.exists_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three`,
  `TauCeti.PDE.exists_adjoint_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three`,
  `TauCeti.PDE.exists_diff_dirichletSupNorm_le_of_hasExteriorMeasureDensity`,
  `TauCeti.PDE.exists_diff_l2_dirichletSupNorm_le_of_card_le_three`,
  `TauCeti.PDE.exists_l2_holderWith_and_dirichletSupNorm_le_of_isBoundedLipschitzDomain`,
  `TauCeti.PDE.exists_isContinuousRepresentative_le_of_ae_le`,
  `TauCeti.PDE.exists_isContinuousRepresentative_nonneg_of_ae_nonneg`:
  formal adjoint, $L^\infty$, low-dimensional $L^2$, Lipschitz difference-stability, and
  unconditional pointwise comparison/nonnegativity corollaries.
* `TauCeti.PDE.existsUnique_holder_dirichlet_witness_unitDisk2D`:
  planar unit-disk non-vacuity witness with globally Hölder continuous zero-boundary
  representative, strictly positive closure supremum norm, and global nonnegativity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

private lemma card_mul_two_sub_lt_two_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) :
    (Fintype.card ι : ℝ) * (2 - r) < 2 * r := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  nlinarith [mul_pos hn (sub_pos.mpr hr1)]

/-! ### 1. Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity -/

section MainTheorem

/-- **Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity.**
On any bounded open set `Omega ⊆ ℝ^ι` (`|ι| ≥ 1`) with additive Haar measure `mu` and uniform
exterior measure density `(θ₀, R₀)`, for any supercritical integrability exponent `r > 1` with
`|ι| < 2 r`, ellipticity parameters `lam > 0`, `Lam`, and reaction upper bound `gamma ≥ 0`, there
exist a global Hölder exponent `α ∈ (0, 1]` and uniform constants `C, C_H > 0` such that for every
`mu`-strongly measurable uniformly `(lam, Lam)`-elliptic matrix field `a`, every `mu`-strongly
measurable potential `0 ≤ c ≤ gamma`, and every `f ∈ L^r(Omega, mu)`:
1. there is a unique weak Dirichlet solution `u ∈ W_0^{1,2}(Omega, mu)` of `-div(a ∇u) + c u = f`,
2. `u` admits a (unique) continuous zero-boundary representative `uc : ℝ^ι → ℝ`,
3. `uc` is globally `α`-Hölder continuous on all of `ℝ^ι` with constant
   `(C_H * ‖f‖_{L^r(Omega, mu)}).toNNReal`, and
4. `‖u‖_{W_0^{1,2}(Omega, mu)} + ‖uc‖_{C(closure Omega)} ≤ C * ‖f‖_{L^r(Omega, mu)}`. -/
theorem exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ ι → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  have hOmega : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  have hθ₀ : 0 < θ₀ := hdens.theta_pos
  have hR₀ : 0 < R₀ := hdens.scale_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast zero_lt_one.trans hr
  have hgap_pos : 0 < 2 - (Fintype.card ι : ℝ) / r :=
    sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith))
  refine (exists_poincare_coercive_constant (mu := mu) hOmega hlam).elim fun c₀ hpoin_all ↦ ?_
  have hc₀ := hpoin_all.1
  refine (exists_ae_abs_value_le_mul_div_mul_rpow (mu := mu) hr hrn).elim fun C_st hst_all ↦ ?_
  have hC_st := hst_all.1
  refine (exists_holderOnWith_preciseRepresentative_of_memLp (mu := mu) (lam := lam) (Lam := Lam)
    hr hrn).elim fun α₁ hα₁_all ↦ hα₁_all.elim fun C_int hCi_all ↦ ?_
  have hα₁_pos := hCi_all.1
  have hα₁_le1 := hCi_all.2.1
  have hC_int := hCi_all.2.2.1
  refine (exists_ae_abs_value_le_mul_div_rpow_add_of_hasExteriorMeasureDensityAt (mu := mu)
    (lam := lam) (Lam := Lam) hθ₀ hr hrn).elim fun β hβ_all ↦ hβ_all.elim fun C_bd hbd_all ↦ ?_
  have hβ_pos := hbd_all.1
  have hC_bd := hbd_all.2.2.1
  have hα_ex : ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ (α : ℝ) ≤ (α₁ : ℝ) ∧ (α : ℝ) ≤ β ∧
      (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r := by
    let α_gap : ℝ≥0 := Real.toNNReal (min 1 (2 - (Fintype.card ι : ℝ) / r))
    have hα_gap_coe : (α_gap : ℝ) = min 1 (2 - (Fintype.card ι : ℝ) / r) :=
      Real.coe_toNNReal _ (by positivity)
    let β_nn : ℝ≥0 := Real.toNNReal β
    have hβ_nn_coe : (β_nn : ℝ) = β := Real.coe_toNNReal β hβ_pos.le
    refine ⟨min α₁ (min β_nn α_gap),
      lt_min hα₁_pos (lt_min (NNReal.coe_pos.mp (hβ_nn_coe ▸ hβ_pos))
        (NNReal.coe_pos.mp (hα_gap_coe ▸ lt_min one_pos hgap_pos))),
      (min_le_left _ _).trans hα₁_le1, NNReal.coe_le_coe.2 (min_le_left _ _),
      hβ_nn_coe ▸ NNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_left _ _)),
      (NNReal.coe_le_coe.2 ((min_le_right _ _).trans (min_le_right _ _))).trans
        (hα_gap_coe ▸ min_le_right _ _)⟩
  refine hα_ex.elim fun α hα_all ↦ ?_
  have hα0 := hα_all.1
  have hα1 := hα_all.2.1
  have hα_le_α₁ := hα_all.2.2.1
  have hα_le_β := hα_all.2.2.2.1
  have hα_le_gap := hα_all.2.2.2.2
  refine (show ∃ K_st : ℝ, 0 ≤ K_st ∧
      K_st = C_st / lam * mu.real (Omega : Set _) ^ (2 / (Fintype.card ι : ℝ) - (r : ℝ)⁻¹) from
    ⟨_, by positivity, rfl⟩).elim fun K_st hK_st_all ↦ ?_
  have hK_st_nn := hK_st_all.1
  have hK_st_eq := hK_st_all.2
  refine (show ∃ K_W12 : ℝ, 0 ≤ K_W12 ∧
      K_W12 = Real.sqrt (K_st * mu.real (Omega : Set _) ^ (1 - (r : ℝ)⁻¹) / c₀) from
    ⟨_, Real.sqrt_nonneg _, rfl⟩).elim fun K_W12 hK_W12_all ↦ ?_
  have hK_W12_nn := hK_W12_all.1
  have hK_W12_eq := hK_W12_all.2
  refine (show ∃ K_g : ℝ, 0 ≤ K_g ∧
      K_g = 1 + gamma * K_st * mu.real (Omega : Set _) ^ ((r : ℝ)⁻¹) from
    ⟨_, by positivity, rfl⟩).elim fun K_g hK_g_all ↦ ?_
  have hK_g_nn := hK_g_all.1
  have hK_g_eq := hK_g_all.2
  refine (show ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      C₁ = max (2 * K_st)
        (C_bd * (K_st + R₀ ^ (2 - (Fintype.card ι : ℝ) / r) * K_g / lam)) from
    ⟨_, le_trans (by positivity) (le_max_left _ _), rfl⟩).elim fun C₁ hC₁_all ↦ ?_
  have hC₁_nn := hC₁_all.1
  have hC₁_eq := hC₁_all.2
  refine (show ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      C₂ = C_int * (4 : ℝ) ^ (α₁ : ℝ) *
        max ((4 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)))
          ((max 1 (Metric.diam (Omega : Set (EuclideanSpace ℝ ι)))) ^
            (2 - (Fintype.card ι : ℝ) / r - (α : ℝ)) * K_g / lam) from
    ⟨_, by positivity, rfl⟩).elim fun C₂ hC₂_all ↦ ?_
  have hC₂_nn := hC₂_all.1
  have hC₂_eq := hC₂_all.2
  refine (exists_holderWith_of_interior_and_boundary_decay
    (E := EuclideanSpace ℝ ι) hα0 hα1 hR₀ hC₁_nn hC₂_nn).elim fun K_H hKH_all ↦ ?_
  have hK_H_pos := hKH_all.1
  refine ⟨α, K_W12 + K_st + 1, K_H, hα0, hα1, by positivity, hK_H_pos,
    fun {a c f} hell ha hc hc_bound hc_nonneg hf ↦ ?_⟩
  have hexu := hell.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp ha hc hc_bound
    hc_nonneg hOmega hr (card_mul_two_sub_lt_two_mul hr hrn) hf
  refine hexu.elim fun u hsol _ ↦ ?_
  set F : ℝ := (eLpNorm f r (mu.restrict Omega)).toReal
  have hF_nn : 0 ≤ F := ENNReal.toReal_nonneg
  have hu_ae : ∀ᵐ x ∂mu.restrict Omega, |W1p.value (u : W1p mu Omega 2) x| ≤ K_st * F :=
    (hst_all.2 hOmega hell ha hc hc_bound hc_nonneg hf hsol).mono fun x hx ↦
      hx.trans_eq (by rw [hK_st_eq]; ring)
  have hu_norm : ‖(u : W1p mu Omega 2)‖ ≤ K_W12 * F := by
    rw [hK_W12_eq]
    exact norm_w1p0_le_of_coercive_and_ae_abs_le hOmega hr hc₀ hK_st_nn hf
      (hpoin_all.2 hell ha hc hc_bound hc_nonneg u) (hsol u) hu_ae
  have habs := absorb_reaction_term hOmega hr hrn hgamma hK_st_nn hell ha hc hc_bound hf hsol hu_ae
  have hg_mem := habs.1
  have hg_eLp : (eLpNorm (fun x ↦ f x - c x * W1p.value (u : W1p mu Omega 2) x) r
      (mu.restrict Omega)).toReal ≤ K_g * F := by
    rw [hK_g_eq]; exact habs.2.1
  have hu_prin := habs.2.2
  let uc : EuclideanSpace ℝ ι → ℝ :=
    (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value (u : W1p mu Omega 2)))
  have hint_all := interior_continuity_and_ball_oscillation hb hlam hr hrn
    hα0 hα_le_α₁ hα_le_gap hC_int hK_g_nn hF_nn hC₂_eq hell ha hg_mem
    hg_eLp hu_prin hu_ae (fun hB haB hgB hwB hρ hK ↦ hCi_all.2.2.2 hB haB hgB hwB hρ hK)
  have huc_cont := hint_all.1
  have huc_M₀ := hint_all.2.1
  have huc_int := hint_all.2.2
  have hae_uc : uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega 2) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      W1p.ae_eq_preciseRepresentative (u : W1p mu Omega 2)] with x hxΩ hpr
    simp [uc, indicator_of_mem hxΩ, hpr]
  have huc_bdry := boundary_decay_of_hasExteriorMeasureDensity hdens hlam hα0 hα1 hα_le_β hC_bd
    hK_st_nn hK_g_nn hF_nn hC₁_eq hg_mem hg_eLp hu_ae huc_cont hae_uc huc_M₀
    (fun hda hgl hs hsR₀ hM₀ hul ↦ hbd_all.2.2.2 hell ha hda hgl hu_prin hs hsR₀ hM₀ hul)
  have huc_out : ∀ x ∉ (Omega : Set (EuclideanSpace ℝ ι)), uc x = 0 :=
    fun x hx ↦ indicator_of_notMem hx _
  have huc_sup : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |uc x| ≤ C₁ * F := fun x hx ↦
    (huc_M₀ x hx).trans (mul_le_mul_of_nonneg_right
      (hC₁_eq ▸ (by linarith : K_st ≤ 2 * K_st).trans (le_max_left _ _)) hF_nn)
  have hhol : HolderWith (K_H * F).toNNReal α uc :=
    hKH_all.2 Omega.isOpen hb hF_nn huc_out huc_sup huc_bdry huc_int
  have hrep : W1p0.IsContinuousRepresentative u uc :=
    W1p0.isContinuousRepresentative_iff.mpr
      ⟨(hhol.continuous (NNReal.coe_pos.2 hα0)).continuousOn, huc_out, hae_uc⟩
  have hclosure_le : closureSupNorm (Omega : Set (EuclideanSpace ℝ ι)) uc ≤ K_st * F := by
    have hbdd : BddAbove ((fun x ↦ |uc x|) '' closure (Omega : Set (EuclideanSpace ℝ ι))) :=
      hb.isCompact_closure.bddAbove_image hrep.continuous.abs.continuousOn
    rw [closureSupNorm_le_iff hbdd (mul_nonneg hK_st_nn hF_nn)]
    intro x _
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · exact huc_M₀ x hxΩ
    · rw [huc_out x hxΩ, abs_zero]; exact mul_nonneg hK_st_nn hF_nn
  have hdir_le : W1p0.dirichletSupNorm u uc ≤ (K_W12 + K_st + 1) * F := by
    rw [W1p0.dirichletSupNorm_apply]
    nlinarith [hu_norm, hclosure_le, hF_nn]
  exact ⟨hexu, u, uc, hsol, hrep, hhol, hdir_le⟩

/-- Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity on any
bounded Lipschitz domain `(Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E`. -/
theorem exists_holderWith_and_dirichletSupNorm_le_of_isLipschitzDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hlip : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ ι → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  obtain ⟨θ₀, R₀, hdens⟩ := exists_hasExteriorMeasureDensity_of_isLipschitzDomain hb hlip mu
  exact exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb hdens hr hrn
    hlam hgamma

/-- Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity on any
bounded Euclidean open set `Omega ⊆ ℝ^n` satisfying `HasLipschitzBoundary r₀ M Omega`. -/
theorem exists_holderWith_and_dirichletSupNorm_le_of_hasLipschitzBoundary
    {n : ℕ} {r₀ M : ℝ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : HasLipschitzBoundary r₀ M (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ≥0} (hr : 1 < r) (hrn : (n : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {c f : EuclideanSpace ℝ (Fin n) → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  have hn : 0 < n := (hasLipschitzBoundary_iff.mp hlip).1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb
    (hlip.hasExteriorMeasureDensity mu) hr (by simpa using hrn) hlam hgamma

/-- Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity on any
`IsBoundedLipschitzDomain` in `ℝ^n`. -/
theorem exists_holderWith_and_dirichletSupNorm_le_of_isBoundedLipschitzDomain
    {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hlip : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {r : ℝ≥0} (hr : 1 < r) (hrn : (n : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {c f : EuclideanSpace ℝ (Fin n) → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  obtain ⟨hb, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hlip
  exact exists_holderWith_and_dirichletSupNorm_le_of_hasLipschitzBoundary hb hL hr hrn hlam hgamma

/-- Stampacchia--De Giorgi--Nash--Moser global boundary continuity and Hölder regularity on any
open Euclidean ball `B_R(c₀) ⊆ ℝ^ι` (`R > 0`, `|ι| ≥ 1`). -/
theorem exists_holderWith_and_dirichletSupNorm_le_ball
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    (c₀ : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    let Omega : Opens (EuclideanSpace ℝ ι) := ⟨ball c₀ R, isOpen_ball⟩
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ ι → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  intro Omega
  obtain ⟨θ₀, R₀, hdens⟩ := exists_hasExteriorMeasureDensity_ball c₀ hR mu
  exact exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity
    (Omega := Omega) isBounded_ball hdens hr hrn hlam hgamma

end MainTheorem

/-! ### 2. Adjoint, `L^∞`, low-dimensional `L^2`, stability, and comparison corollaries -/

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Formal adjoint boundary Hölder continuity**: since `adjointMatrixField a` (`aᵀ`) preserves
uniform `(lam, Lam)`-ellipticity and strong measurability, Stampacchia--De Giorgi global boundary
continuity and Hölder regularity apply directly to `-div(aᵀ ∇q) + c q = ψ`. -/
theorem exists_adjoint_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c ψ : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp ψ r (mu.restrict Omega) →
        (∃! q : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
          energyFormH1 (adjointMatrixField a) 0 c (q : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, ψ x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ∃ (q : W1p0 mu Omega 2) (qc : EuclideanSpace ℝ ι → ℝ),
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 (adjointMatrixField a) 0 c (q : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, ψ x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          W1p0.IsContinuousRepresentative q qc ∧
          HolderWith (C_H * (eLpNorm ψ r (mu.restrict Omega)).toReal).toNNReal α qc ∧
          W1p0.dirichletSupNorm q qc ≤ C * (eLpNorm ψ r (mu.restrict Omega)).toReal := by
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hmain⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb hdens hr hrn
      hlam hgamma
  exact ⟨α, C, C_H, hα0, hα1, hC, hCH, fun hell ha hc hc_bound hc_nonneg hψ ↦
    hmain (uniformlyEllipticOn_adjointMatrixField_iff.mpr hell)
      (aestronglyMeasurable_adjointMatrixField_iff.mpr ha) hc hc_bound hc_nonneg hψ⟩

/-- **Essential supremum `L^∞(Omega)` estimate and continuous representative for any weak
solution**: every weak Dirichlet solution `u ∈ W_0^{1,2}(Omega, mu)` of `-div(a ∇u) + c u = f`
with `f ∈ L^r(Omega, mu)` (`r > max(1, |ι| / 2)`) belongs to `L^∞(Omega, mu)`, satisfies
`‖u‖_{L^∞(Omega, mu)} ≤ C * ‖f‖_{L^r(Omega, mu)}`, and admits a unique globally `α`-Hölder
continuous zero-boundary representative. -/
theorem exists_memLp_top_and_isContinuousRepresentative_of_hasExteriorMeasureDensity
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
        {u : W1p0 mu Omega 2},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp f r (mu.restrict Omega) →
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        MemLp (W1p.value (u : W1p mu Omega 2)) ∞ (mu.restrict Omega) ∧
          (eLpNorm (W1p.value (u : W1p mu Omega 2)) ∞ (mu.restrict Omega)).toReal ≤
            C * (eLpNorm f r (mu.restrict Omega)).toReal ∧
          ∃ uc : EuclideanSpace ℝ ι → ℝ,
            W1p0.IsContinuousRepresentative u uc ∧
            HolderWith (C_H * (eLpNorm f r (mu.restrict Omega)).toReal).toNNReal α uc ∧
            W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f r (mu.restrict Omega)).toReal := by
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hmain⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb hdens hr hrn
      hlam hgamma
  refine ⟨α, C, C_H, hα0, hα1, hC, hCH, fun {a c f u} hell ha hc hc_bound hc_nonneg hf hsol ↦ ?_⟩
  obtain ⟨hexu, u', uc, hsol', hrep, hhol, hdir⟩ := hmain hell ha hc hc_bound hc_nonneg hf
  have hu_eq : u = u' := hexu.unique hsol hsol'
  subst hu_eq
  refine ⟨hrep.memLp_top hb, ?_, uc, hrep, hhol, hdir⟩
  rw [hrep.toReal_eLpNorm_top_eq hb]
  exact (W1p0.closureSupNorm_le_dirichletSupNorm u uc).trans hdir

/-- **Low-dimensional (`1 ≤ |ι| ≤ 3`) `L^2(Omega, mu)` primal boundary regularity**: since
`r = 2 > 3 / 2 ≥ |ι| / 2`, every `f ∈ L^2(Omega, mu)` admits a unique weak Dirichlet solution
`u ∈ W_0^{1,2}(Omega, mu)` with globally `α`-Hölder continuous zero-boundary representative `uc`
satisfying `‖u‖_{W_0^{1,2}} + ‖uc‖_{C(closure Omega)} ≤ C * ‖f‖_{L^2}`. -/
theorem exists_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three
    (hcard : Fintype.card ι ≤ 3)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ}
        (f : Lp ℝ 2 (mu.restrict Omega)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        (∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a 0 c f u) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ ι → ℝ),
          IsWeakSolutionDirichlet a 0 c f u ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * ‖f‖).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * ‖f‖ := by
  have hrn : (Fintype.card ι : ℝ) < 2 * (2 : ℝ≥0) := by
    have : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hcard
    norm_num; linarith
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hmain⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity (r := 2) hb hdens
      one_lt_two hrn hlam hgamma
  refine ⟨α, C, C_H, hα0, hα1, hC, hCH, fun f hell ha hc hc_bound hc_nonneg ↦ ?_⟩
  obtain ⟨hexu, u, uc, hsol, hrep, hhol, hdir⟩ :=
    hmain hell ha hc hc_bound hc_nonneg (Lp.memLp f)
  have hnorm : (eLpNorm (f : EuclideanSpace ℝ ι → ℝ) (2 : ℝ≥0) (mu.restrict Omega)).toReal = ‖f‖ :=
    (Lp.norm_def f).symm
  rw [hnorm] at hhol hdir
  exact ⟨by simpa only [isWeakSolutionDirichlet_iff] using hexu, u, uc,
    (isWeakSolutionDirichlet_iff f u).mpr hsol, hrep, hhol, hdir⟩

/-- **Low-dimensional (`1 ≤ |ι| ≤ 3`) `L^2(Omega, mu)` formal adjoint boundary regularity**. -/
theorem exists_adjoint_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three
    (hcard : Fintype.card ι ≤ 3)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ}
        (ψ : Lp ℝ 2 (mu.restrict Omega)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        (∃! q : W1p0 mu Omega 2, IsWeakSolutionDirichlet (adjointMatrixField a) 0 c ψ q) ∧
        ∃ (q : W1p0 mu Omega 2) (qc : EuclideanSpace ℝ ι → ℝ),
          IsWeakSolutionDirichlet (adjointMatrixField a) 0 c ψ q ∧
          W1p0.IsContinuousRepresentative q qc ∧
          HolderWith (C_H * ‖ψ‖).toNNReal α qc ∧
          W1p0.dirichletSupNorm q qc ≤ C * ‖ψ‖ := by
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hmain⟩ :=
    exists_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three hcard hb hdens hlam hgamma
  exact ⟨α, C, C_H, hα0, hα1, hC, hCH, fun ψ hell ha hc hc_bound hc_nonneg ↦
    hmain ψ (uniformlyEllipticOn_adjointMatrixField_iff.mpr hell)
      (aestronglyMeasurable_adjointMatrixField_iff.mpr ha) hc hc_bound hc_nonneg⟩

/-- **General `L^r` Lipschitz difference stability** (`r > max(1, |ι| / 2)`): for any two sources
`f₁, f₂ ∈ L^r(Omega, mu)` and their weak solutions `(u₁, uc₁)` and `(u₂, uc₂)`, the difference
`uc₁ - uc₂` is globally `α`-Hölder continuous and satisfies
`‖u₁ - u₂‖_{W_0^{1,2}} + ‖uc₁ - uc₂‖_{C(closure Omega)} ≤ C * ‖f₁ - f₂‖_{L^r(Omega, mu)}`. -/
theorem exists_diff_dirichletSupNorm_le_of_hasExteriorMeasureDensity
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
        {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        MemLp f₁ r (mu.restrict Omega) → MemLp f₂ r (mu.restrict Omega) →
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f₁ x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ v : W1p0 mu Omega 2,
          energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
            ∫ x in Omega, f₂ x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        W1p0.IsContinuousRepresentative u₁ uc₁ → W1p0.IsContinuousRepresentative u₂ uc₂ →
        HolderWith (C_H * (eLpNorm (f₁ - f₂) r (mu.restrict Omega)).toReal).toNNReal α (uc₁ - uc₂) ∧
          W1p0.dirichletSupNorm (u₁ - u₂) (uc₁ - uc₂) ≤
            C * (eLpNorm (f₁ - f₂) r (mu.restrict Omega)).toReal := by
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hmain⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb hdens hr hrn
      hlam hgamma
  have hOmega : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  refine ⟨α, C, C_H, hα0, hα1, hC, hCH,
    fun {a c f₁ f₂ u₁ u₂ uc₁ uc₂} hell ha hc hc_bound hc_nonneg hf₁ hf₂ hsol₁ hsol₂ hrep₁
      hrep₂ ↦ ?_⟩
  obtain ⟨hexu, ud, ucd, hsold, hrepd, hhold, hdird⟩ :=
    hmain hell ha hc hc_bound hc_nonneg (hf₁.sub hf₂)
  have hcoeffc : MemLp (fun x ↦ energyIntegrand (a x) (0 : EuclideanSpace ℝ ι) (c x)) ⊤
      (mu.restrict Omega) :=
    memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hell.upper_nonneg ha
      aestronglyMeasurable_const hc (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
      (fun _ _ ↦ by simp) hc_bound
  have hsub_sol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c ((u₁ - u₂ : W1p0 mu Omega 2) : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f₁ - f₂) x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v ↦ by
    have h1 := integrable_mul_value_of_memLp hOmega hr hrn hf₁ v
    have h2 := integrable_mul_value_of_memLp hOmega hr hrn hf₂ v
    have hsub := energyFormH1_sub_left (a := a) (b := 0) (c := c) hcoeffc
      (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) (u₂ : W1p mu Omega 2)
    rw [Submodule.coe_sub, hsub, hsol₁ v, hsol₂ v, ← integral_sub h1 h2]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sub_mul])
  have hud_eq : u₁ - u₂ = ud := hexu.unique hsub_sol hsold
  have hucd_eq : uc₁ - uc₂ = ucd := (hrep₁.sub hrep₂).unique (hud_eq ▸ hrepd)
  rw [hud_eq, hucd_eq]
  exact ⟨hhold, hdird⟩

/-- **Low-dimensional (`1 ≤ |ι| ≤ 3`) `L^2(Omega, mu)` Lipschitz difference stability**: for any
two sources `f₁, f₂ ∈ L^2(Omega, mu)` and their weak solutions `(u₁, uc₁)` and `(u₂, uc₂)`,
`‖u₁ - u₂‖_{W_0^{1,2}} + ‖uc₁ - uc₂‖_{C(closure Omega)} ≤ C * ‖f₁ - f₂‖_{L^2}` and
`uc₁ - uc₂` is globally `α`-Hölder continuous with constant `(C_H * ‖f₁ - f₂‖).toNNReal`. -/
theorem exists_diff_l2_dirichletSupNorm_le_of_card_le_three
    (hcard : Fintype.card ι ≤ 3)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ}
        (f₁ f₂ : Lp ℝ 2 (mu.restrict Omega))
        {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
        IsWeakSolutionDirichlet a 0 c f₁ u₁ → IsWeakSolutionDirichlet a 0 c f₂ u₂ →
        W1p0.IsContinuousRepresentative u₁ uc₁ → W1p0.IsContinuousRepresentative u₂ uc₂ →
        HolderWith (C_H * ‖f₁ - f₂‖).toNNReal α (uc₁ - uc₂) ∧
          W1p0.dirichletSupNorm (u₁ - u₂) (uc₁ - uc₂) ≤ C * ‖f₁ - f₂‖ := by
  have hrn : (Fintype.card ι : ℝ) < 2 * (2 : ℝ≥0) := by
    have : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hcard
    norm_num; linarith
  obtain ⟨α, C, C_H, hα0, hα1, hC, hCH, hdiff⟩ :=
    exists_diff_dirichletSupNorm_le_of_hasExteriorMeasureDensity (r := 2) hb hdens one_lt_two hrn
      hlam hgamma
  refine ⟨α, C, C_H, hα0, hα1, hC, hCH,
    fun {a c} f₁ f₂ {u₁ u₂ uc₁ uc₂} hell ha hc hc_bound hc_nonneg hsol₁ hsol₂ hrep₁ hrep₂ ↦ ?_⟩
  have hsub_eLp : (eLpNorm ((f₁ : EuclideanSpace ℝ ι → ℝ) - (f₂ : EuclideanSpace ℝ ι → ℝ))
      (2 : ℝ≥0) (mu.restrict Omega)).toReal = ‖f₁ - f₂‖ := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub f₁ f₂).symm)
  simpa only [hsub_eLp] using hdiff hell ha hc hc_bound hc_nonneg (Lp.memLp f₁) (Lp.memLp f₂)
    ((isWeakSolutionDirichlet_iff f₁ _).mp hsol₁) ((isWeakSolutionDirichlet_iff f₂ _).mp hsol₂)
    hrep₁ hrep₂

/-- Bounded Lipschitz domain specialization of low-dimensional (`1 ≤ n ≤ 3`) `L^2` primal boundary
Hölder regularity. -/
theorem exists_l2_holderWith_and_dirichletSupNorm_le_of_isBoundedLipschitzDomain
    {n : ℕ} (hn3 : n ≤ 3) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hlip : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 ≤ gamma) :
    ∃ (α : ℝ≥0) (C C_H : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < C_H ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {c : EuclideanSpace ℝ (Fin n) → ℝ} (f : Lp ℝ 2 (mu.restrict Omega)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ c x) →
        (∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a 0 c f u) ∧
        ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ (Fin n) → ℝ),
          IsWeakSolutionDirichlet a 0 c f u ∧
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith (C_H * ‖f‖).toNNReal α uc ∧
          W1p0.dirichletSupNorm u uc ≤ C * ‖f‖ := by
  obtain ⟨hb, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hlip
  have hn : 0 < n := (hasLipschitzBoundary_iff.mp hL).1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_l2_holderWith_and_dirichletSupNorm_le_of_card_le_three
    (by simpa using hn3) hb (hL.hasExteriorMeasureDensity mu) hlam hgamma

/-- **Unconditional existence of continuous representatives with global pointwise comparison**:
on a bounded open set with exterior measure density, if `f₁ ≤ f₂` `mu`-a.e. in `L^r(Omega, mu)`
(`r > max(1, |ι| / 2)`), the unique weak solutions `u₁, u₂` admit unique continuous zero-boundary
representatives satisfying `uc₁ x ≤ uc₂ x` for every `x ∈ ℝ^ι`. -/
theorem exists_isContinuousRepresentative_le_of_ae_le
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {c f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hf₁ : MemLp f₁ r (mu.restrict Omega)) (hf₂ : MemLp f₂ r (mu.restrict Omega))
    (hf_le : f₁ ≤ᵐ[mu.restrict Omega] f₂) :
    ∃ (u₁ u₂ : W1p0 mu Omega 2) (uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ),
      (∀ v : W1p0 mu Omega 2,
        energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ∫ x in Omega, f₁ x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      (∀ v : W1p0 mu Omega 2,
        energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ∫ x in Omega, f₂ x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      W1p0.IsContinuousRepresentative u₁ uc₁ ∧
      W1p0.IsContinuousRepresentative u₂ uc₂ ∧
      ∀ x : EuclideanSpace ℝ ι, uc₁ x ≤ uc₂ x := by
  have hc_bound' : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ max gamma 0 :=
    fun x hx ↦ (hc_bound x hx).trans (le_max_left _ _)
  obtain ⟨_, _, _, _, _, _, _, hmain⟩ :=
    exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity hb hdens hr hrn
      hell.pos (le_max_right gamma 0)
  obtain ⟨_, u₁, uc₁, hsol₁, hrep₁, _, _⟩ := hmain hell ha hc hc_bound' hc_nonneg hf₁
  obtain ⟨_, u₂, uc₂, hsol₂, hrep₂, _, _⟩ := hmain hell ha hc hc_bound' hc_nonneg hf₂
  exact ⟨u₁, u₂, uc₁, uc₂, hsol₁, hsol₂, hrep₁, hrep₂, fun x ↦
    hell.isContinuousRepresentative_le_of_ae_le_memLp ha hc hc_bound hc_nonneg hb.measure_lt_top.ne
      hr (card_mul_two_sub_lt_two_mul hr hrn) hsol₁ hsol₂ hrep₁ hrep₂ hf₁ hf₂ hf_le x⟩

/-- **Unconditional existence of continuous representative with global pointwise nonnegativity**:
if `0 ≤ f` `mu`-a.e. in `L^r(Omega, mu)` (`r > max(1, |ι| / 2)`), the unique weak solution `u`
admits a unique continuous zero-boundary representative `uc` satisfying `0 ≤ uc x` for every
`x ∈ ℝ^ι`. -/
theorem exists_isContinuousRepresentative_nonneg_of_ae_nonneg
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {θ₀ R₀ : ℝ}
    (hdens : HasExteriorMeasureDensity mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀)
    {r : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {lam Lam gamma : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {c f : EuclideanSpace ℝ ι → ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hf : MemLp f r (mu.restrict Omega)) (hf_nonneg : 0 ≤ᵐ[mu.restrict Omega] f) :
    ∃ (u : W1p0 mu Omega 2) (uc : EuclideanSpace ℝ ι → ℝ),
      (∀ v : W1p0 mu Omega 2,
        energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      W1p0.IsContinuousRepresentative u uc ∧
      ∀ x : EuclideanSpace ℝ ι, 0 ≤ uc x := by
  obtain ⟨u₁, u₂, uc₁, uc₂, hsol₁, hsol₂, hrep₁, hrep₂, hle⟩ :=
    exists_isContinuousRepresentative_le_of_ae_le hb hdens hr hrn
      hell ha hc hc_bound hc_nonneg MemLp.zero hf hf_nonneg
  have hu₁ : u₁ = 0 := by
    have hexu := hell.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp ha hc hc_bound
      hc_nonneg hb.measure_lt_top.ne hr (card_mul_two_sub_lt_two_mul hr hrn) MemLp.zero
    exact hexu.unique hsol₁ (fun _ ↦ by simp)
  have huc₁ : uc₁ = 0 := (hu₁ ▸ hrep₁).unique W1p0.isContinuousRepresentative_zero
  exact ⟨u₂, uc₂, hsol₂, hrep₂, fun x ↦ by simpa [huc₁] using hle x⟩

end Corollaries

/-! ### 3. Upgraded planar unit-disk global Hölder positive witness -/

section Witness

/-- **Upgraded planar unit-disk positive witness**: on `B_1(0) ⊆ ℝ²` with `a ≡ I₂`, `c ≡ 1`, and
`f ≡ 1`, there exist a Hölder exponent `α ∈ (0, 1]`, a unique weak Dirichlet solution
`u ∈ W_0^{1,2}(B_1(0))`, and a unique globally `α`-Hölder continuous zero-boundary representative
`uc : ℝ² → ℝ` satisfying `0 < closureSupNorm (ball 0 1) uc` and `∀ x, 0 ≤ uc x`. -/
theorem existsUnique_holder_dirichlet_witness_unitDisk2D :
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
    ∃ (α K : ℝ≥0), 0 < α ∧ α ≤ 1 ∧
      ∃! u : W1p0 volume Omega 2,
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
            (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
            ∫ x in Omega, (1 : ℝ) * W1p.value (v : W1p volume Omega 2) x) ∧
        ∃ uc : EuclideanSpace ℝ (Fin 2) → ℝ,
          W1p0.IsContinuousRepresentative u uc ∧
          HolderWith K α uc ∧
          0 < closureSupNorm (Omega : Set (EuclideanSpace ℝ (Fin 2))) uc ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ uc x := by
  intro Omega
  have hw := existsUnique_dirichlet_witness_unitDisk2D
  have hb := hw.1
  have hext := hw.2.1
  have hell := hw.2.2.1
  have ha := hw.2.2.2.1
  have hc := hw.2.2.2.2.1
  have hc_b := hw.2.2.2.2.2.1
  have hcard := hw.2.2.2.2.2.2.2.1
  have hexu0 := hw.2.2.2.2.2.2.2.2
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hf : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ((2 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict Omega) := memLp_const 1
  refine hext.elim fun θ₀ hθ ↦ hθ.elim fun R₀ hdens ↦ hexu0.elim fun u hu _ ↦ ?_
  have hsol := hu.1
  have hpos := hu.2.2
  refine (exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity
    (mu := volume) (Omega := Omega) (r := (2 : ℝ≥0)) (Lam := 1) hb hdens one_lt_two hcard
    zero_lt_one zero_le_one).elim fun α hα ↦ hα.elim fun C hC ↦ hC.elim fun C_H hCH ↦ ?_
  have hα0 := hCH.1
  have hα1 := hCH.2.1
  have hres := hCH.2.2.2.2 hell ha hc (fun x hx ↦ (hc_b x hx).2) (fun x hx ↦ (hc_b x hx).1) hf
  have hexu := hres.1
  refine hres.2.elim fun u' hu' ↦ hu'.elim fun uc huc ↦ ?_
  have hu_eq : u' = u := hexu.unique huc.1 hsol
  have hrep : W1p0.IsContinuousRepresentative u uc := hu_eq ▸ huc.2.1
  have hhol := huc.2.2.1
  have hrn2 : (Fintype.card (Fin 2) : ℝ) * (2 - (2 : ℝ≥0)) < 2 * (2 : ℝ≥0) := by norm_num
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ uc x := fun x ↦
    hell.isContinuousRepresentative_nonneg_of_ae_nonneg_memLp (r := (2 : ℝ≥0)) ha hc
      (fun y hy ↦ (hc_b y hy).2) (fun y hy ↦ (hc_b y hy).1) hb.measure_lt_top.ne one_lt_two hrn2
      hsol hrep hf (.of_forall fun _ ↦ zero_le_one) x
  exact ⟨α, _, hα0, hα1, u, ⟨hsol, uc, hrep, hhol, hpos uc hrep, hnonneg⟩,
    fun w hw' ↦ hexu.unique hw'.1 hsol⟩

end Witness

end TauCeti.PDE
