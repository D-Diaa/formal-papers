module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletForm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Principal Eigenvalue and Strong Positivity of $L_\Delta$

Building on `PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletForm`, this module develops
domain inclusion, strong almost-everywhere positivity of nonnegative weak supersolutions, and
attainment and simplicity of the principal Dirichlet eigenvalue $\lambda_1^L(\Omega)$ of the
logarithmic Laplacian $L_\Delta$ on bounded open domains $\Omega \subseteq E$ (Chen–Weth *Comm.
Partial Differential Equations* 44 (2019), Theorems 1.1 and 1.4; Jarohs–Weth *Nonlinear Anal.* 193
(2020), Theorem 1.1):

1. Isometric extension-by-zero `monoDomain` for `A ⊆ B` and null-difference surjectivity
   `ofNullDiff`.
2. Nonlocal Caccioppoli strong a.e. positivity (`ae_pos_of_nonneg_supersolution` and
   `ae_pos_of_nonneg_weightedWeakSolution`) for nontrivial nonnegative weak supersolutions on any
   bounded open set $\Omega$ (including disconnected $\Omega$, thanks to the infinite-range tail).
3. Attainment, Euler–Lagrange equation, strict positivity, and simplicity of the principal
   eigenvalue `firstLogEigenvalue E Ω hΩ` ($\lambda_1^L(\Omega)$) and canonical normalized positive
   eigenfunction `firstLogEigenfun` ($\varphi_1$).

## Main declarations

* `PaperLib.PDE.LogDirichletSpace.monoDomain`, `PaperLib.PDE.LogDirichletSpace.ofNullDiff`.
* `PaperLib.PDE.LogDirichletSpace.ae_pos_of_nonneg_supersolution`,
  `PaperLib.PDE.LogDirichletSpace.ae_pos_of_nonneg_weightedWeakSolution`.
* `PaperLib.PDE.LogDirichletSpace.unitL2Sphere`,
  `PaperLib.PDE.LogDirichletSpace.firstLogEigenvalue`,
  `PaperLib.PDE.LogDirichletSpace.firstLogEigenfun`,
  `PaperLib.PDE.LogDirichletSpace.eq_smul_firstLogEigenfun_of_eigenfunction`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace LogDirichletSpace

/-! ### 1. Extension-by-Zero Domain Inclusion and Null-Difference Equivalence -/

section DomainInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Canonical linear isometric inclusion $\mathbb{H}(A) \hookrightarrow \mathbb{H}(B)$ by zero
extension whenever $A \subseteq B$ are bounded subsets of $E$. -/
@[expose] def monoDomain {A B : Set E} {hA : Bornology.IsBounded A} {hB : Bornology.IsBounded B}
    (hsub : A ⊆ B) : LogDirichletSpace E A hA →ₗᵢ[ℝ] LogDirichletSpace E B hB where
  toFun u :=
    { toLp := u.toLp
      ae_zero_outside := by
        filter_upwards [u.ae_zero_outside] with x hx hnot
        exact hx fun hm ↦ hnot (hsub hm)
      eLogEnergy_lt_top := u.eLogEnergy_lt_top }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    let v : LogDirichletSpace E B hB :=
      { toLp := u.toLp
        ae_zero_outside := by
          filter_upwards [u.ae_zero_outside] with x hx hnot
          exact hx fun hm ↦ hnot (hsub hm)
        eLogEnergy_lt_top := u.eLogEnergy_lt_top }
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, nearBilinearForm_self_eq_toReal,
        nearBilinearForm_self_eq_toReal]
    change ‖v‖ = ‖u‖
    nlinarith [norm_nonneg v, norm_nonneg u]

@[simp]
theorem toLp_monoDomain {A B : Set E} {hA : Bornology.IsBounded A} {hB : Bornology.IsBounded B}
    (hsub : A ⊆ B) (u : LogDirichletSpace E A hA) :
    (monoDomain (hB := hB) hsub u).toLp = u.toLp := rfl

theorem logDirichletForm_monoDomain {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hsub : A ⊆ B) (u v : LogDirichletSpace E A hA) :
    logDirichletForm (monoDomain (hB := hB) hsub u) (monoDomain (hB := hB) hsub v) =
      logDirichletForm u v := by
  rw [logDirichletForm_def, logDirichletForm_def, toLp_monoDomain, toLp_monoDomain]
  have h1 : nearBilinearForm (monoDomain (hB := hB) hsub u) (monoDomain (hB := hB) hsub v) =
      nearBilinearForm u v := by
    rw [nearBilinearForm_def, nearBilinearForm_def]; rfl
  have h2 : farBilinearForm (monoDomain (hB := hB) hsub u) (monoDomain (hB := hB) hsub v) =
      farBilinearForm u v := by
    rw [farBilinearForm_def, farBilinearForm_def]; rfl
  rw [h1, h2]

omit [Nontrivial E] in
/-- Inverse restriction $\mathbb{H}(B) \to \mathbb{H}(A)$ when $A \subseteq B$ and $|B \setminus A|
= 0$ (zero $\mathbb{H}$-capacity of null sets). -/
@[expose] def ofNullDiff {A B : Set E} {hA : Bornology.IsBounded A} {hB : Bornology.IsBounded B}
    (hnull : volume (B \ A) = 0) (w : LogDirichletSpace E B hB) : LogDirichletSpace E A hA where
  toLp := w.toLp
  ae_zero_outside := by
    have hnot_diff : ∀ᵐ x ∂(volume : Measure E), x ∉ B \ A := by
      rwa [ae_iff, show {x : E | ¬x ∉ B \ A} = B \ A by ext; simp]
    filter_upwards [w.ae_zero_outside, hnot_diff] with x hB_out hdiff hnotA
    exact hB_out fun hmB ↦ hdiff ⟨hmB, hnotA⟩
  eLogEnergy_lt_top := w.eLogEnergy_lt_top

@[simp]
theorem monoDomain_ofNullDiff {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hsub : A ⊆ B) (hnull : volume (B \ A) = 0)
    (w : LogDirichletSpace E B hB) :
    monoDomain (hB := hB) hsub (ofNullDiff (hA := hA) hnull w) = w := by
  apply toLp_injective; rfl

end DomainInclusion

/-! ### 2. Nonlocal Caccioppoli Inequality and Strong Almost-Everywhere Positivity -/

section StrongPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_pos [Nontrivial E] : 1 ≤ Module.finrank ℝ E :=
  Nat.succ_le_of_lt Module.finrank_pos

private lemma caccioppoli_pointwise_identity {wx wy ηx ηy : ℝ} (hwx : 0 < wx) (hwy : 0 < wy) :
    (wx - wy) * (ηx ^ 2 / wx - ηy ^ 2 / wy) =
      (ηx - ηy) ^ 2 -
        (ηx * Real.sqrt (wy / wx) - ηy * Real.sqrt (wx / wy)) ^ 2 := by
  have hs1 : Real.sqrt (wy / wx) ^ 2 = wy / wx := Real.sq_sqrt (div_nonneg hwy.le hwx.le)
  have hs2 : Real.sqrt (wx / wy) ^ 2 = wx / wy := Real.sq_sqrt (div_nonneg hwx.le hwy.le)
  have hprod : Real.sqrt (wy / wx) * Real.sqrt (wx / wy) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hwy.le hwx.le),
      div_mul_div_cancel₀ hwx.ne', div_self hwy.ne', Real.sqrt_one]
  have hexp : (ηx * Real.sqrt (wy / wx) - ηy * Real.sqrt (wx / wy)) ^ 2 =
      ηx ^ 2 * (wy / wx) + ηy ^ 2 * (wx / wy) - 2 * ηx * ηy := by
    calc (ηx * Real.sqrt (wy / wx) - ηy * Real.sqrt (wx / wy)) ^ 2
        = ηx ^ 2 * Real.sqrt (wy / wx) ^ 2 + ηy ^ 2 * Real.sqrt (wx / wy) ^ 2 -
            2 * ηx * ηy * (Real.sqrt (wy / wx) * Real.sqrt (wx / wy)) := by ring
      _ = ηx ^ 2 * (wy / wx) + ηy ^ 2 * (wx / wy) - 2 * ηx * ηy := by
            rw [hs1, hs2, hprod]; ring
  rw [hexp]
  field_simp [hwx.ne', hwy.ne']
  ring

/-- **Strong almost-everywhere positivity of nonnegative weak supersolutions**: if $\Omega \subseteq
E$ is bounded and open, $v \in \mathbb{H}(\Omega)$ satisfies $v \neq 0$, $v \ge 0$ a.e. on $E$, and
there exists $M \ge 0$ such that $\mathcal{E}_L(v, \phi) \ge -M \langle v, \phi \rangle_{L^2(E)}$
for all a.e. nonnegative $\phi \in \mathbb{H}(\Omega)$, then $v(x) > 0$ for a.e. $x \in \Omega$. -/
theorem ae_pos_of_nonneg_supersolution [Nontrivial E] (hΩ_open : IsOpen Ω)
    {v : LogDirichletSpace E Ω hΩ}
    (hv_ne : v ≠ 0) (hv_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ v x)
    (hsuper : ∃ M ≥ 0, ∀ φ : LogDirichletSpace E Ω hΩ,
      (∀ᵐ x ∂(volume : Measure E), 0 ≤ φ x) → -M * ⟪v.toLp, φ.toLp⟫_ℝ ≤ logDirichletForm v φ) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < v x := by
  obtain ⟨M, hM_nn, hM_ineq⟩ := hsuper
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hΩ_R : Ω ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  have hΩ_cb : Ω ⊆ closedBall (0 : E) R := hΩ_R.trans ball_subset_closedBall
  let d := Module.finrank ℝ E
  have hcd : 0 < logLaplacianConst d := logLaplacianConst_pos finrank_pos
  -- Borel measurable representative `v_m =ᵐ v` with `0 ≤ v_m` everywhere.
  let v_raw : E → ℝ := (aemeasurable_coe v).mk v
  let v_m : E → ℝ := fun x ↦ max (v_raw x) 0
  have hv_m_meas : Measurable v_m := ((aemeasurable_coe v).measurable_mk).max measurable_const
  have hv_m_nn : ∀ x, 0 ≤ v_m x := fun _ ↦ le_max_right _ _
  have hv_eq_vm : (v : E → ℝ) =ᵐ[volume] v_m := by
    filter_upwards [(aemeasurable_coe v).ae_eq_mk, hv_nn] with x hx hnn
    dsimp [v_m, v_raw]; rw [← hx, max_eq_left hnn]
  -- Extract `δ > 0` such that `P_δ = {x ∈ ball 0 R | δ ≤ v_m x}` has `0 < volume P_δ`.
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ 0 < volume {x ∈ ball (0 : E) R | δ ≤ v_m x} := by
    by_contra hall
    push Not at hall
    have hnull_pos : volume {x ∈ ball (0 : E) R | 0 < v_m x} = 0 := by
      have hcov : {x ∈ ball (0 : E) R | 0 < v_m x} ⊆
          ⋃ n : ℕ, {x ∈ ball (0 : E) R | (1 / ((n : ℝ) + 1)) ≤ v_m x} := by
        intro x ⟨hxB, hx_pos⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx_pos
        exact mem_iUnion.mpr ⟨n, hxB, hn.le⟩
      refine measure_mono_null hcov (measure_iUnion_null fun n ↦ le_antisymm (hall _ ?_) zero_le)
      positivity
    have hv_zero_ae : (v.toLp : E → ℝ) =ᵐ[volume] (0 : E → ℝ) := by
      have hnot : ∀ᵐ x ∂(volume : Measure E), x ∉ {x ∈ ball (0 : E) R | 0 < v_m x} := by
        rwa [ae_iff, show {x : E | ¬x ∉ {y ∈ ball (0 : E) R | 0 < v_m y}} =
          {y ∈ ball (0 : E) R | 0 < v_m y} by ext; simp]
      filter_upwards [hv_eq_vm, v.ae_zero_outside, hnot] with x hvm hout hn
      rw [Pi.zero_apply]
      by_cases hxB : x ∈ ball (0 : E) R
      · have hle0 : v_m x ≤ 0 := not_lt.mp fun hp ↦ hn ⟨hxB, hp⟩
        rw [← coe_apply, hvm]; exact le_antisymm hle0 (hv_m_nn x)
      · exact hout fun hm ↦ hxB (hΩ_R hm)
    exact hv_ne (toLp_injective (Lp.ext_iff.mpr (hv_zero_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)))
  obtain ⟨δ, hδ_pos, hP_vol_pos⟩ := hex_δ
  let P_δ : Set E := {x ∈ ball (0 : E) R | δ ≤ v_m x}
  have hmP : MeasurableSet P_δ :=
    isOpen_ball.measurableSet.inter (measurableSet_Ici.preimage hv_m_meas)
  have hP_fin : volume P_δ < ⊤ :=
    (measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top
  have hP_real_pos : 0 < volume.real P_δ := ENNReal.toReal_pos hP_vol_pos.ne' hP_fin.ne
  -- Local ball vanishing lemma: for any `y₀` and `r > 0` with `ball y₀ (2 * r) ⊆ Ω`,
  -- `{y ∈ ball y₀ r | v_m y = 0}` has measure zero.
  have hball_null : ∀ (y₀ : E) {r : ℝ}, 0 < r → ball y₀ (2 * r) ⊆ Ω →
      volume {y ∈ ball y₀ r | v_m y = 0} = 0 := by
    intro y₀ r hr hsub_ball
    let Z₀ : Set E := {y ∈ ball y₀ r | v_m y = 0}
    have hmZ : MeasurableSet Z₀ :=
      isOpen_ball.measurableSet.inter ((measurableSet_singleton 0).preimage hv_m_meas)
    have hZ_fin : volume Z₀ < ⊤ :=
      (measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top
    by_contra hZ_ne
    have hZ_real_pos : 0 < volume.real Z₀ :=
      ENNReal.toReal_pos hZ_ne hZ_fin.ne
    let η_fun : E → ℝ := radialTentFun y₀ r
    have hη_lip := lipschitzWith_radialTentFun y₀ hr
    have hη_bdd : ∀ x, |η_fun x| ≤ (1 : ℝ≥0) := fun x ↦ by
      rw [abs_of_nonneg (radialTentFun_nonneg y₀ r x)]; exact radialTentFun_le_one y₀ r x
    have hη_out : ∀ x, x ∉ Ω → η_fun x = 0 :=
      fun x hx ↦ radialTentFun_eq_zero hr fun hm ↦ hx (hsub_ball hm)
    let η_dir : LogDirichletSpace E Ω hΩ := ballTent hΩ y₀ hr hsub_ball
    let C_rhs : ℝ := nearBilinearForm η_dir η_dir +
      (M + |logLaplacianShift d|) * ‖η_dir.toLp‖ ^ 2
    let κ : ℝ := min (logLaplacianConst d * δ / 8)
      (logLaplacianConst d * δ * ((2 * R) ^ d)⁻¹)
    have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
    -- Choose small `ε > 0` so `κ * |P_δ| * |Z₀| / ε > C_rhs`.
    let B_rhs : ℝ := max C_rhs 1
    have hB_pos : 0 < B_rhs := lt_of_lt_of_le one_pos (le_max_right _ _)
    let ε : ℝ := min (δ / 4) (κ * volume.real P_δ * volume.real Z₀ / (2 * B_rhs))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_le_δ4 : ε ≤ δ / 4 := min_le_left _ _
    let φ_ε : LogDirichletSpace E Ω hΩ := invTestFun hΩ η_fun hη_lip hη_bdd hη_out v hε_pos
    have hφ_coe : (φ_ε : E → ℝ) =ᵐ[volume] fun x ↦ (η_fun x) ^ 2 / (v_m x + ε) := by
      filter_upwards [coeFn_invTestFun hΩ η_fun hη_lip hη_bdd hη_out v hε_pos, hv_eq_vm]
        with x hφ hvm
      rw [hφ, hvm, max_eq_left (hv_m_nn x)]
    have hφ_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ φ_ε x := by
      filter_upwards [hφ_coe] with x hx
      rw [hx]; exact div_nonneg (sq_nonneg _) (by linarith [hv_m_nn x])
    -- Upper bound on `nearBilinearForm η_dir η_dir - logDirichletForm v φ_ε + ρ_d ⟪v, φ_ε⟫`.
    have hvφ_le : |⟪v.toLp, φ_ε.toLp⟫_ℝ| ≤ ‖η_dir.toLp‖ ^ 2 := by
      have hnn_in : 0 ≤ ⟪v.toLp, φ_ε.toLp⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_nonneg_of_ae ?_
        filter_upwards [hv_eq_vm, hφ_coe] with x hvm hφ
        simp only [RCLike.inner_apply, conj_trivial]
        rw [← coe_apply, ← coe_apply, hvm, hφ]
        exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [hv_m_nn x])) (hv_m_nn x)
      rw [abs_of_nonneg hnn_in, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) v.toLp φ_ε.toLp)
        (L2.integrable_inner (𝕜 := ℝ) η_dir.toLp η_dir.toLp) ?_
      filter_upwards [hv_eq_vm, hφ_coe, coeFn_ballTent hΩ y₀ hr hsub_ball] with x hvm hφ hηc
      simp only [RCLike.inner_apply, conj_trivial]
      rw [← coe_apply, ← coe_apply, ← coe_apply, hvm, hφ, hηc]
      have hden_pos : 0 < v_m x + ε := by linarith [hv_m_nn x]
      have hfrac : v_m x / (v_m x + ε) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith)
      calc ((η_fun x) ^ 2 / (v_m x + ε)) * v_m x
          = (v_m x / (v_m x + ε)) * (η_fun x * η_fun x) := by ring
        _ ≤ 1 * (η_fun x * η_fun x) :=
            mul_le_mul_of_nonneg_right hfrac (by rw [← sq]; exact sq_nonneg _)
        _ = η_fun x * η_fun x := one_mul _
    have hsup_ε := hM_ineq φ_ε hφ_nn
    -- Nonlocal Caccioppoli identity.
    let sqTerm : E × E → ℝ := fun p ↦
      (η_fun p.1 * Real.sqrt ((v_m p.2 + ε) / (v_m p.1 + ε)) -
        η_fun p.2 * Real.sqrt ((v_m p.1 + ε) / (v_m p.2 + ε))) ^ 2 *
        logNearKernel E (p.1 - p.2)
    have hsq_eq_diff : sqTerm =ᵐ[volume] fun p : E × E ↦
        (η_dir p.1 - η_dir p.2) * (η_dir p.1 - η_dir p.2) * logNearKernel E (p.1 - p.2) -
          (v p.1 - v p.2) * (φ_ε p.1 - φ_ε p.2) * logNearKernel E (p.1 - p.2) := by
      rw [Measure.volume_eq_prod E E]
      filter_upwards [QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hv_eq_vm,
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hv_eq_vm,
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hφ_coe,
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hφ_coe,
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))) (coeFn_ballTent hΩ y₀ hr hsub_ball),
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure E))) (coeFn_ballTent hΩ y₀ hr hsub_ball)]
        with p hv1 hv2 hφ1 hφ2 hη1 hη2
      dsimp [sqTerm] at hv1 hv2 hφ1 hφ2 hη1 hη2 ⊢
      rw [hv1, hv2, hφ1, hφ2, hη1, hη2]
      have hwx : 0 < v_m p.1 + ε := by linarith [hv_m_nn p.1]
      have hwy : 0 < v_m p.2 + ε := by linarith [hv_m_nn p.2]
      have hcac := caccioppoli_pointwise_identity hwx hwy
        (ηx := η_fun p.1) (ηy := η_fun p.2)
      have hv_sub : v_m p.1 - v_m p.2 = (v_m p.1 + ε) - (v_m p.2 + ε) := by ring
      rw [hv_sub, hcac]; ring
    have hint_sq : Integrable sqTerm volume :=
      ((integrable_nearField_diff_mul η_dir η_dir).sub
        (integrable_nearField_diff_mul v φ_ε)).congr hsq_eq_diff.symm
    have hcac_int :
        (logLaplacianConst d / 2) * (∫ p : E × E, sqTerm p) + farBilinearForm v φ_ε ≤ C_rhs := by
      have hint_eq : (logLaplacianConst d / 2) * (∫ p : E × E, sqTerm p) =
          nearBilinearForm η_dir η_dir - nearBilinearForm v φ_ε := by
        rw [integral_congr_ae hsq_eq_diff,
          integral_sub (integrable_nearField_diff_mul η_dir η_dir)
            (integrable_nearField_diff_mul v φ_ε),
          nearBilinearForm_def, nearBilinearForm_def]
        ring
      have hform_eq : nearBilinearForm v φ_ε - farBilinearForm v φ_ε =
          logDirichletForm v φ_ε - logLaplacianShift d * ⟪v.toLp, φ_ε.toLp⟫_ℝ := by
        rw [logDirichletForm_def]; ring
      have hlhs_eq : (logLaplacianConst d / 2) * (∫ p : E × E, sqTerm p) + farBilinearForm v φ_ε =
          nearBilinearForm η_dir η_dir - logDirichletForm v φ_ε +
            logLaplacianShift d * ⟪v.toLp, φ_ε.toLp⟫_ℝ := by linarith
      rw [hlhs_eq]
      have h1 : -logDirichletForm v φ_ε ≤ M * |⟪v.toLp, φ_ε.toLp⟫_ℝ| := by
        have hle := le_abs_self ⟪v.toLp, φ_ε.toLp⟫_ℝ
        nlinarith
      have h2 : logLaplacianShift d * ⟪v.toLp, φ_ε.toLp⟫_ℝ ≤
          |logLaplacianShift d| * |⟪v.toLp, φ_ε.toLp⟫_ℝ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : (M + |logLaplacianShift d|) * |⟪v.toLp, φ_ε.toLp⟫_ℝ| ≤
          (M + |logLaplacianShift d|) * ‖η_dir.toLp‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hvφ_le (by positivity)
      dsimp [C_rhs]; linarith
    -- Lower bound on `P_δ ×ˢ Z₀` off the null diagonal!
    let fullInt : E × E → ℝ := fun p ↦
      (logLaplacianConst d / 2) * sqTerm p +
        logLaplacianConst d * (v p.1 * φ_ε p.2 * logFarKernel E (p.1 - p.2))
    have hint_full : Integrable fullInt volume :=
      (hint_sq.const_mul _).add ((integrable_farField_mul v φ_ε).const_mul _)
    have hfull_nn : 0 ≤ᵐ[volume] fullInt := by
      rw [Measure.volume_eq_prod E E]
      filter_upwards [QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hv_eq_vm,
        QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
          (ν := (volume : Measure E))) hφ_coe] with p hv1 hφ2
      dsimp [fullInt, sqTerm] at hv1 hφ2 ⊢
      rw [hv1, hφ2]
      have h1 : 0 ≤ (logLaplacianConst d / 2) *
          ((η_fun p.1 * Real.sqrt ((v_m p.2 + ε) / (v_m p.1 + ε)) -
            η_fun p.2 * Real.sqrt ((v_m p.1 + ε) / (v_m p.2 + ε))) ^ 2 *
              logNearKernel E (p.1 - p.2)) :=
        mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (logNearKernel_nonneg _))
      have hφ2_nn : 0 ≤ (η_fun p.2) ^ 2 / (v_m p.2 + ε) :=
        div_nonneg (sq_nonneg _) (by linarith [hv_m_nn p.2])
      have h2 : 0 ≤ logLaplacianConst d *
          (v_m p.1 * ((η_fun p.2) ^ 2 / (v_m p.2 + ε)) * logFarKernel E (p.1 - p.2)) :=
        mul_nonneg hcd.le (mul_nonneg (mul_nonneg (hv_m_nn p.1) hφ2_nn) (logFarKernel_nonneg _))
      exact add_nonneg h1 h2
    have hdiag_null : volume {p : E × E | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod E E]
      rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
      simp
    have hne_diag : ∀ᵐ p : E × E ∂volume, p.1 ≠ p.2 := by
      rwa [ae_iff, show {p : E × E | ¬p.1 ≠ p.2} = {p : E × E | p.1 = p.2} by ext; simp]
    have hmPZ : MeasurableSet (P_δ ×ˢ Z₀) := hmP.prod hmZ
    have hPZ_fin : volume (P_δ ×ˢ Z₀) < ⊤ := by
      rw [Measure.volume_eq_prod E E, Measure.prod_prod]
      exact ENNReal.mul_lt_top hP_fin hZ_fin
    have hlow_PZ : κ / ε * (volume.real P_δ * volume.real Z₀) ≤
        ∫ p in P_δ ×ˢ Z₀, fullInt p := by
      have hconst_int : κ / ε * (volume.real P_δ * volume.real Z₀) =
          ∫ _ in P_δ ×ˢ Z₀, κ / ε := by
        simp only [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod E E,
          Measure.prod_prod, ENNReal.toReal_mul]
        ring
      rw [hconst_int]
      refine setIntegral_mono_ae_restrict (integrableOn_const hPZ_fin.ne)
        hint_full.integrableOn ?_
      have hv_fst : ∀ᵐ p : E × E ∂volume, v p.1 = v_m p.1 := by
        rw [Measure.volume_eq_prod E E]
        exact QuasiMeasurePreserving.ae_eq_comp
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E))) hv_eq_vm
      have hφ_snd : ∀ᵐ p : E × E ∂volume, φ_ε p.2 = (η_fun p.2) ^ 2 / (v_m p.2 + ε) := by
        rw [Measure.volume_eq_prod E E]
        exact QuasiMeasurePreserving.ae_eq_comp
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E))) hφ_coe
      filter_upwards [ae_restrict_mem hmPZ, ae_restrict_of_ae hne_diag,
        ae_restrict_of_ae hv_fst, ae_restrict_of_ae hφ_snd]
        with p ⟨⟨hpB, hpδ⟩, ⟨hqB, hq0⟩⟩ hne hv1 hφ2
      dsimp [fullInt, sqTerm]
      have hηq : η_fun p.2 = 1 := radialTentFun_eq_one hr hqB
      rw [hv1, hφ2, hq0, hηq, zero_add]
      by_cases hlt1 : ‖p.1 - p.2‖ < 1
      · -- Near-field dominates: `k(p.1 - p.2) ≥ 1`.
        have hk1 : 1 ≤ logNearKernel E (p.1 - p.2) :=
          one_le_logNearKernel (sub_ne_zero.mpr hne) hlt1
        have hbig : 2 ≤ Real.sqrt ((v_m p.1 + ε) / ε) := by
          rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          refine Real.sqrt_le_sqrt ((le_div_iff₀ hε_pos).mpr ?_)
          linarith
        have hsmall_t : η_fun p.1 * Real.sqrt (ε / (v_m p.1 + ε)) ≤ 1 / 2 := by
          have hs_le : Real.sqrt (ε / (v_m p.1 + ε)) ≤ 1 / 2 := by
            refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
            rw [div_le_iff₀ (by linarith)]
            linarith
          have hη1_le : η_fun p.1 ≤ 1 := radialTentFun_le_one y₀ r p.1
          have hη1_nn : 0 ≤ η_fun p.1 := radialTentFun_nonneg y₀ r p.1
          nlinarith [Real.sqrt_nonneg (ε / (v_m p.1 + ε))]
        have hdiff_ge : (1 / 2 : ℝ) * Real.sqrt (δ / ε) ≤
            Real.sqrt ((v_m p.1 + ε) / ε) - η_fun p.1 * Real.sqrt (ε / (v_m p.1 + ε)) := by
          have hs_ge : Real.sqrt (δ / ε) ≤ Real.sqrt ((v_m p.1 + ε) / ε) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hε_pos.le)
          linarith
        have hsq_ge : δ / (4 * ε) ≤
            (η_fun p.1 * Real.sqrt (ε / (v_m p.1 + ε)) -
              1 * Real.sqrt ((v_m p.1 + ε) / ε)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
          have h2 : ((1 / 2 : ℝ) * Real.sqrt (δ / ε)) ^ 2 = δ / (4 * ε) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [h2] at h1
          exact h1.trans_eq (by ring)
        have hfar_nn : 0 ≤ logLaplacianConst d *
            (v_m p.1 * (1 ^ 2 / ε) * logFarKernel E (p.1 - p.2)) :=
          mul_nonneg hcd.le (mul_nonneg (by positivity) (logFarKernel_nonneg _))
        have hκ_le : κ / ε ≤ logLaplacianConst d / 2 * (δ / (4 * ε)) := by
          have hmin : κ ≤ logLaplacianConst d * δ / 8 := min_le_left _ _
          calc κ / ε ≤ (logLaplacianConst d * δ / 8) / ε :=
                div_le_div_of_nonneg_right hmin hε_pos.le
            _ = logLaplacianConst d / 2 * (δ / (4 * ε)) := by ring
        calc κ / ε ≤ logLaplacianConst d / 2 * (δ / (4 * ε)) := hκ_le
          _ ≤ (logLaplacianConst d / 2) *
                ((η_fun p.1 * Real.sqrt (ε / (v_m p.1 + ε)) -
                  1 * Real.sqrt ((v_m p.1 + ε) / ε)) ^ 2 *
                  logNearKernel E (p.1 - p.2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc δ / (4 * ε) = (δ / (4 * ε)) * 1 := (mul_one _).symm
                _ ≤ _ := mul_le_mul hsq_ge hk1 zero_le_one (sq_nonneg _)
          _ ≤ _ := le_add_of_nonneg_right hfar_nn
      · -- Far-field dominates: `1 ≤ ‖p.1 - p.2‖ ≤ 2 * R`.
        have hge1 : 1 ≤ ‖p.1 - p.2‖ := not_lt.mp hlt1
        have hqR : p.2 ∈ ball (0 : E) R := hΩ_R (hsub_ball (ball_subset_ball (by linarith) hqB))
        have hle2R : ‖p.1 - p.2‖ ≤ 2 * R := by
          calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add (mem_ball_zero_iff.mp hpB).le (mem_ball_zero_iff.mp hqR).le
            _ = 2 * R := by ring
        have hj_ge : ((2 * R) ^ d)⁻¹ ≤ logFarKernel E (p.1 - p.2) := by
          rw [logFarKernel_def]
          simp only [(Module.finrank_pos : 0 < Module.finrank ℝ E), hge1, and_self, ↓reduceIte]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle2R d)
        have hnear_nn : 0 ≤ (logLaplacianConst d / 2) *
            ((η_fun p.1 * Real.sqrt (ε / (v_m p.1 + ε)) -
              1 * Real.sqrt ((v_m p.1 + ε) / ε)) ^ 2 *
              logNearKernel E (p.1 - p.2)) :=
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (logNearKernel_nonneg _))
        have hκ_le : κ / ε ≤ logLaplacianConst d * (δ * (1 / ε) * ((2 * R) ^ d)⁻¹) := by
          have hmin : κ ≤ logLaplacianConst d * δ * ((2 * R) ^ d)⁻¹ := min_le_right _ _
          calc κ / ε ≤ (logLaplacianConst d * δ * ((2 * R) ^ d)⁻¹) / ε :=
                div_le_div_of_nonneg_right hmin hε_pos.le
            _ = logLaplacianConst d * (δ * (1 / ε) * ((2 * R) ^ d)⁻¹) := by ring
        calc κ / ε ≤ logLaplacianConst d * (δ * (1 / ε) * ((2 * R) ^ d)⁻¹) := hκ_le
          _ ≤ logLaplacianConst d *
                (v_m p.1 * (1 ^ 2 / ε) * logFarKernel E (p.1 - p.2)) := by
              rw [one_pow]
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hj_ge (by positivity) (by positivity))
                hcd.le
              exact mul_le_mul_of_nonneg_right hpδ (by positivity)
          _ ≤ _ := le_add_of_nonneg_left hnear_nn
    have hint_tot : ∫ p : E × E, fullInt p =
        (logLaplacianConst d / 2) * (∫ p : E × E, sqTerm p) + farBilinearForm v φ_ε := by
      dsimp [fullInt]
      rw [integral_add (hint_sq.const_mul _) ((integrable_farField_mul v φ_ε).const_mul _),
        integral_const_mul, integral_const_mul, farBilinearForm_def]
    have htot_le : κ / ε * (volume.real P_δ * volume.real Z₀) ≤ B_rhs := by
      calc κ / ε * (volume.real P_δ * volume.real Z₀)
          ≤ ∫ p in P_δ ×ˢ Z₀, fullInt p := hlow_PZ
        _ ≤ ∫ p : E × E, fullInt p := setIntegral_le_integral hint_full hfull_nn
        _ ≤ C_rhs := hint_tot ▸ hcac_int
        _ ≤ B_rhs := le_max_left _ _
    have hε_bound : ε ≤ κ * volume.real P_δ * volume.real Z₀ / (2 * B_rhs) := min_le_right _ _
    have hcontra : 2 * B_rhs ≤ B_rhs := by
      have hmul1 := mul_le_mul_of_nonneg_right htot_le hε_pos.le
      have hsimp : κ / ε * (volume.real P_δ * volume.real Z₀) * ε =
          κ * volume.real P_δ * volume.real Z₀ := by field_simp [hε_pos.ne']
      rw [hsimp] at hmul1
      have hmul2 := (le_div_iff₀ (by positivity : 0 < 2 * B_rhs)).mp hε_bound
      nlinarith
    linarith
  -- Exhaust `Ω` by compact interior layers `K_m = closedBall 0 R \ ⋃ z ∈ Ωᶜ, ball z (2 * r_m)`.
  let r_seq : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 2)
  let K_seq : ℕ → Set E := fun m ↦ closedBall (0 : E) R \ ⋃ z ∈ Ωᶜ, ball z (2 * r_seq m)
  have hKm_null : ∀ m : ℕ, volume {x ∈ K_seq m | v_m x = 0} = 0 := fun m ↦ by
    have hrm : 0 < r_seq m := by dsimp [r_seq]; positivity
    have hKm_comp : IsCompact (K_seq m) :=
      isCompact_closedBall (0 : E) R |>.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    have hsub_ball : ∀ y ∈ K_seq m, ball y (2 * r_seq m) ⊆ Ω := fun y hy w hw ↦ by
      by_contra hw_not
      exact hy.2 (mem_biUnion hw_not (by rwa [mem_ball, dist_comm] at hw))
    obtain ⟨t, ht_sub, ht_cov⟩ := hKm_comp.elim_nhds_subcover (fun y ↦ ball y (r_seq m))
      fun y _ ↦ ball_mem_nhds y hrm
    have hcov_Z : {x ∈ K_seq m | v_m x = 0} ⊆
        ⋃ y ∈ t, {x ∈ ball y (r_seq m) | v_m x = 0} := fun x ⟨hxK, hx0⟩ ↦ by
      obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov hxK)
      exact mem_iUnion₂.mpr ⟨y, hyt, hxy, hx0⟩
    have ht_null : ∀ s : Finset E, (∀ y ∈ s, y ∈ K_seq m) →
        volume (⋃ y ∈ s, {x ∈ ball y (r_seq m) | v_m x = 0}) = 0 := fun s hs ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hunion : (⋃ y ∈ insert a s, {x ∈ ball y (r_seq m) | v_m x = 0}) =
            {x ∈ ball a (r_seq m) | v_m x = 0} ∪
              ⋃ y ∈ s, {x ∈ ball y (r_seq m) | v_m x = 0} := by ext; simp
        have ha0 := hball_null a hrm (hsub_ball a (hs a (Finset.mem_insert_self a s)))
        have hs0 := ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
        rw [hunion]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [ha0, hs0, add_zero])) zero_le
    exact measure_mono_null hcov_Z (ht_null t ht_sub)
  have hΩ_cov : {x ∈ Ω | v_m x = 0} ⊆ ⋃ m : ℕ, {x ∈ K_seq m | v_m x = 0} := by
    intro x ⟨hxΩ, hx0⟩
    obtain ⟨δ_x, hδx_pos, hδx_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    have htend : Tendsto (fun m : ℕ ↦ 2 * r_seq m) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, mul_zero] using hp.const_mul (2 : ℝ)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδx_pos)).exists
    refine mem_iUnion.mpr ⟨m, ⟨hΩ_cb hxΩ, fun hmem ↦ ?_⟩, hx0⟩
    obtain ⟨z, hz_not, hxz⟩ := mem_iUnion₂.mp hmem
    rw [mem_ball, dist_comm] at hxz
    exact hz_not (hδx_sub (mem_ball.mpr (hxz.trans hm)))
  have hΩ_zero_null : volume {x ∈ Ω | v_m x = 0} = 0 :=
    measure_mono_null hΩ_cov (measure_iUnion_null hKm_null)
  have hnot_Z : ∀ᵐ x ∂(volume : Measure E), x ∉ {x ∈ Ω | v_m x = 0} := by
    rwa [ae_iff, show {x : E | ¬x ∉ {y ∈ Ω | v_m y = 0}} = {y ∈ Ω | v_m y = 0} by ext; simp]
  filter_upwards [hv_eq_vm, hnot_Z] with x hvm hn hxΩ
  rw [hvm]
  exact lt_of_le_of_ne (hv_m_nn x) (Ne.symm fun h0 ↦ hn ⟨hxΩ, h0⟩)

/-- Integrability of $x \mapsto a(x) u(x) w(x)$ on $\Omega$ whenever $a \in L^\infty(\Omega)$ and
$u, w \in \mathbb{H}(\Omega)$. -/
theorem integrableOn_weighted_mul {a : E → ℝ} (_hmΩ : MeasurableSet Ω)
    (ha : MemLp a ∞ (volume.restrict Ω)) (u w : LogDirichletSpace E Ω hΩ) :
    IntegrableOn (fun x : E ↦ a x * u x * w x) Ω volume := by
  let μΩ := volume.restrict Ω
  have hprod_uw : IntegrableOn (fun x : E ↦ u x * w x) Ω volume :=
    ((Lp.memLp u.toLp).integrable_mul (Lp.memLp w.toLp)).integrableOn
  have hbdd : ∀ᵐ x ∂μΩ, |a x| ≤ (eLpNorm a ∞ μΩ).toReal := by
    have hlt : eLpNorm a ∞ μΩ < ⊤ := ha.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μΩ)] with x hx
    have hm := ENNReal.toReal_mono hlt.ne (eLpNorm_exponent_top ha.aestronglyMeasurable ▸ hx)
    simpa [Real.eNorm_eq_ofReal (abs_nonneg (a x))] using hm
  refine (hprod_uw.norm.const_mul (eLpNorm a ∞ μΩ).toReal).mono'
    ((ha.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.toLp).restrict)).mul
        ((Lp.aestronglyMeasurable w.toLp).restrict)) ?_
  filter_upwards [hbdd] with x hx
  dsimp
  rw [abs_mul, abs_mul, mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Specialization of `ae_pos_of_nonneg_supersolution` to weak solutions of $L_\Delta v = a(x) v$ in
$\Omega$ with $a \in L^\infty(\Omega)$. -/
theorem ae_pos_of_nonneg_weightedWeakSolution [Nontrivial E] (hΩ_open : IsOpen Ω) {a : E → ℝ}
    (ha : MemLp a ∞ (volume.restrict Ω)) {v : LogDirichletSpace E Ω hΩ}
    (hv_ne : v ≠ 0) (hv_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ v x)
    (hsol : ∀ φ : LogDirichletSpace E Ω hΩ,
      logDirichletForm v φ = ∫ x in Ω, a x * v x * φ x) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < v x := by
  let μΩ := volume.restrict Ω
  let M : ℝ := (eLpNorm a ∞ μΩ).toReal
  refine ae_pos_of_nonneg_supersolution hΩ_open hv_ne hv_nn
    ⟨M, ENNReal.toReal_nonneg, fun φ hφ ↦ ?_⟩
  rw [hsol φ, L2.inner_def, ← integral_const_mul, ← integral_indicator hΩ_open.measurableSet]
  have hint_rhs : Integrable ((Ω.indicator fun x : E ↦ a x * v x * φ x)) volume :=
    (integrableOn_weighted_mul hΩ_open.measurableSet ha v φ).integrable_indicator
      hΩ_open.measurableSet
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) v.toLp φ.toLp).const_mul (-M))
    hint_rhs ?_
  have hbdd : ∀ᵐ x ∂μΩ, |a x| ≤ M := by
    have hlt : eLpNorm a ∞ μΩ < ⊤ := ha.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := μΩ)] with x hx
    have hm := ENNReal.toReal_mono hlt.ne (eLpNorm_exponent_top ha.aestronglyMeasurable ▸ hx)
    simpa [M, Real.eNorm_eq_ofReal (abs_nonneg (a x))] using hm
  rw [ae_restrict_iff' hΩ_open.measurableSet] at hbdd
  filter_upwards [hbdd, v.ae_zero_outside, hv_nn, hφ] with x hax hv_out hvn hφn
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, ← coe_apply, ← coe_apply]
    have hlow : -M ≤ a x := (abs_le.mp (hax hx)).1
    have hvp : 0 ≤ v x * φ x := mul_nonneg hvn hφn
    calc -M * (φ x * v x) = (-M) * (v x * φ x) := by ring
      _ ≤ a x * (v x * φ x) := mul_le_mul_of_nonneg_right hlow hvp
      _ = a x * v x * φ x := by ring
  · rw [indicator_of_notMem hx, hv_out hx, mul_zero, mul_zero]

end StrongPositivity

/-! ### 3. Unit $L^2$-Sphere, Principal Eigenvalue $\lambda_1^L(\Omega)$, and Simplicity -/

/-- Unit $L^2$-sphere $\mathcal{P}(\Omega) = \{u \in \mathbb{H}(\Omega) : \|u\|_{L^2(E)} = 1\}$. -/
@[expose] def unitL2Sphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) : Set (LogDirichletSpace E Ω hΩ) :=
  {u | ‖u.toLp‖ = 1}

section PrincipalEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

omit [Nontrivial E] in
@[simp]
theorem mem_unitL2Sphere_iff {u : LogDirichletSpace E Ω hΩ} :
    u ∈ unitL2Sphere E Ω hΩ ↔ ‖u.toLp‖ = 1 := by
  rw [unitL2Sphere]; rfl

theorem unitL2Sphere_nonempty (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) : (unitL2Sphere E Ω hΩ).Nonempty := by
  obtain ⟨u₁, -, hu₁_ne, -, -, -, -⟩ := exists_disjoint_ballTent_pair hΩ hΩ_open hΩ_ne
  have hn_pos : 0 < ‖u₁.toLp‖ := norm_pos_iff.mpr fun h ↦ hu₁_ne (toLp_injective h)
  refine ⟨‖u₁.toLp‖⁻¹ • u₁, ?_⟩
  rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
    inv_mul_cancel₀ hn_pos.ne']

theorem bddBelow_logDirichletForm_unitL2Sphere (hΩ : Bornology.IsBounded Ω) :
    BddBelow ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) ''
      unitL2Sphere E Ω hΩ) := by
  obtain ⟨C, _, hC⟩ := exists_norm_sq_le_logDirichletForm_add hΩ
  refine ⟨-C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_unitL2Sphere_iff] at hu
  have h := hC u
  rw [hu, one_pow, mul_one] at h
  linarith [sq_nonneg ‖u‖]

/-- **Weak lower semicontinuity of $\mathcal{E}_L$**: if `u k ⇀ u₀` weakly in $\mathbb{H}(\Omega)$,
`(u k).toLp → u₀.toLp` strongly in $L^2(E)$, and $\mathcal{E}_L(u_k, u_k) \to \ell$, then
$\mathcal{E}_L(u_0, u_0) \le \ell$. -/
theorem logDirichletForm_le_of_weak_and_L2_tendsto
    {u : ℕ → LogDirichletSpace E Ω hΩ} {u₀ : LogDirichletSpace E Ω hΩ} {ℓ : ℝ}
    (hwk : ∀ v : LogDirichletSpace E Ω hΩ, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ))
    (hL2 : Tendsto (fun k ↦ (u k).toLp) atTop (𝓝 u₀.toLp))
    (hlim : Tendsto (fun k ↦ logDirichletForm (u k) (u k)) atTop (𝓝 ℓ)) :
    logDirichletForm u₀ u₀ ≤ ℓ := by
  obtain ⟨C, _, hC⟩ := exists_abs_logDirichletForm_sub_inner_le hΩ
  let Q : LogDirichletSpace E Ω hΩ → ℝ := fun w ↦ logDirichletForm w w - ‖w‖ ^ 2
  have hQ_tend : Tendsto (fun k ↦ Q (u k) - Q u₀) atTop (𝓝 0) := by
    have hdiff_L2 : Tendsto (fun k ↦ ‖(u k - u₀).toLp‖) atTop (𝓝 0) := by
      simpa [toLp_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hL2
    have hsum_L2 : Tendsto (fun k ↦ ‖(u k + u₀).toLp‖) atTop (𝓝 ‖u₀.toLp + u₀.toLp‖) := by
      simpa [toLp_add] using (hL2.add tendsto_const_nhds).norm
    have habs_Q : ∀ k, |Q (u k) - Q u₀| ≤ C * ‖(u k + u₀).toLp‖ * ‖(u k - u₀).toLp‖ := fun k ↦ by
      have hid : Q (u k) - Q u₀ =
          logDirichletForm (u k + u₀) (u k - u₀) - ⟪u k + u₀, u k - u₀⟫_ℝ := by
        dsimp [Q]
        rw [logDirichletForm_add_left, logDirichletForm_sub_right, logDirichletForm_sub_right,
          logDirichletForm_symm u₀ (u k), inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_comm u₀ (u k), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      rw [hid]; exact hC (u k + u₀) (u k - u₀)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) habs_Q
      (by simpa using (hsum_L2.const_mul C).mul hdiff_L2)
  have hinner_tend : Tendsto (fun k ↦ 2 * ⟪u k - u₀, u₀⟫_ℝ) atTop (𝓝 0) := by
    have heq : (fun k ↦ 2 * ⟪u k - u₀, u₀⟫_ℝ) = fun k ↦ 2 * (⟪u k, u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ) := by
      ext k; rw [inner_sub_left]
    rw [heq, show (0 : ℝ) = 2 * (⟪u₀, u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ) by ring]
    exact ((hwk u₀).sub tendsto_const_nhds).const_mul 2
  have hrem_tend : Tendsto
      (fun k ↦ logDirichletForm (u k) (u k) - logDirichletForm u₀ u₀ -
        (2 * ⟪u k - u₀, u₀⟫_ℝ + (Q (u k) - Q u₀)))
      atTop (𝓝 (ℓ - logDirichletForm u₀ u₀)) := by
    simpa using (hlim.sub tendsto_const_nhds).sub (hinner_tend.add hQ_tend)
  have hrem_nn : ∀ k, 0 ≤ logDirichletForm (u k) (u k) - logDirichletForm u₀ u₀ -
      (2 * ⟪u k - u₀, u₀⟫_ℝ + (Q (u k) - Q u₀)) := fun k ↦ by
    have hnorm_id : ‖u k - u₀‖ ^ 2 =
        ‖u k‖ ^ 2 - ‖u₀‖ ^ 2 - 2 * ⟪u k - u₀, u₀⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_left, real_inner_comm u₀ (u k)]
      ring
    have heq : logDirichletForm (u k) (u k) - logDirichletForm u₀ u₀ -
        (2 * ⟪u k - u₀, u₀⟫_ℝ + (Q (u k) - Q u₀)) = ‖u k - u₀‖ ^ 2 := by
      dsimp [Q]; linarith
    rw [heq]; exact sq_nonneg _
  linarith [ge_of_tendsto' hrem_tend hrem_nn]

end PrincipalEigenvalue

/-- Principal Dirichlet eigenvalue of the logarithmic Laplacian $L_\Delta$ on $\Omega$:
$$\lambda_1^L(\Omega) = \inf_{u \in \mathcal{P}(\Omega)} \mathcal{E}_L(u, u).$$ -/
@[expose] def firstLogEigenvalue (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) : ℝ :=
  sInf ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) '' unitL2Sphere E Ω hΩ)

section PrincipalEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

theorem firstLogEigenvalue_le_of_mem_unitL2Sphere {u : LogDirichletSpace E Ω hΩ}
    (hu : u ∈ unitL2Sphere E Ω hΩ) :
    firstLogEigenvalue E Ω hΩ ≤ logDirichletForm u u :=
  csInf_le (bddBelow_logDirichletForm_unitL2Sphere hΩ) ⟨u, hu, rfl⟩

theorem firstLogEigenvalue_mul_norm_sq_le (_hΩ_open : IsOpen Ω) (_hΩ_ne : Ω.Nonempty)
    (u : LogDirichletSpace E Ω hΩ) :
    firstLogEigenvalue E Ω hΩ * ‖u.toLp‖ ^ 2 ≤ logDirichletForm u u := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hn_pos : 0 < ‖u.toLp‖ := norm_pos_iff.mpr fun h ↦ hu0 (toLp_injective h)
    have hmem : ‖u.toLp‖⁻¹ • u ∈ unitL2Sphere E Ω hΩ := by
      rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hle := firstLogEigenvalue_le_of_mem_unitL2Sphere hmem
    rw [logDirichletForm_smul_left, logDirichletForm_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.toLp‖)
    exact hmul.trans_eq (by field_simp [hn_pos.ne'])

/-- **Euler–Lagrange equation for Rayleigh-quotient minimizers**: any $w \in \mathcal{P}(\Omega)$
with $\mathcal{E}_L(w, w) = \lambda_1^L(\Omega)$ solves
$\mathcal{E}_L(w, \phi) = \lambda_1^L(\Omega) \langle w, \phi \rangle_{L^2(E)}$ for all
$\phi \in \mathbb{H}(\Omega)$. -/
theorem eulerLagrange_of_minimizer (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {w : LogDirichletSpace E Ω hΩ} (hw : w ∈ unitL2Sphere E Ω hΩ)
    (hmin : logDirichletForm w w = firstLogEigenvalue E Ω hΩ)
    (φ : LogDirichletSpace E Ω hΩ) :
    logDirichletForm w φ = firstLogEigenvalue E Ω hΩ * ⟪w.toLp, φ.toLp⟫_ℝ := by
  let A : ℝ := logDirichletForm w φ - firstLogEigenvalue E Ω hΩ * ⟪w.toLp, φ.toLp⟫_ℝ
  let B : ℝ := logDirichletForm φ φ - firstLogEigenvalue E Ω hΩ * ‖φ.toLp‖ ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B := fun t ↦ by
    have hray := firstLogEigenvalue_mul_norm_sq_le hΩ_open hΩ_ne (w + t • φ)
    have hn_sq : ‖(w + t • φ).toLp‖ ^ 2 =
        1 + 2 * t * ⟪w.toLp, φ.toLp⟫_ℝ + t ^ 2 * ‖φ.toLp‖ ^ 2 := by
      have hw1 : ‖w.toLp‖ = 1 := mem_unitL2Sphere_iff.mp hw
      rw [toLp_add, toLp_smul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm φ.toLp w.toLp,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw1]
      ring
    have hf_sq : logDirichletForm (w + t • φ) (w + t • φ) =
        firstLogEigenvalue E Ω hΩ + 2 * t * logDirichletForm w φ +
          t ^ 2 * logDirichletForm φ φ := by
      rw [logDirichletForm_add_left, logDirichletForm_add_right, logDirichletForm_add_right,
        logDirichletForm_smul_left, logDirichletForm_smul_right, logDirichletForm_smul_left,
        logDirichletForm_smul_right, logDirichletForm_symm φ w, hmin]
      ring
    rw [hn_sq, hf_sq] at hray
    dsimp [A, B]; linarith
  by_contra h_ne
  have hA_ne : A ≠ 0 := sub_ne_zero.mpr h_ne
  let t₀ : ℝ := -(A / (|B| + 1))
  have hden_pos : 0 < |B| + 1 := by positivity
  have h0 := hquad t₀
  have hlt : 2 * t₀ * A + t₀ ^ 2 * B < 0 := by
    have hA_sq : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
    have hB_le : B ≤ |B| := le_abs_self B
    calc 2 * t₀ * A + t₀ ^ 2 * B
        ≤ 2 * t₀ * A + t₀ ^ 2 * |B| := by nlinarith [sq_nonneg t₀]
      _ = -(A ^ 2 * (|B| + 2) / (|B| + 1) ^ 2) := by
          dsimp [t₀]; field_simp [hden_pos.ne']; ring
      _ < 0 := neg_lt_zero.mpr (by positivity)
  linarith

/-- **Existence of a strictly positive normalized principal eigenfunction**: on any nonempty
bounded open set $\Omega \subseteq E$, there exists $\varphi_1 \in \mathcal{P}(\Omega)$ with
$\varphi_1 \ge 0$ a.e. on $E$, $\varphi_1 > 0$ a.e. on $\Omega$, and
$\mathcal{E}_L(\varphi_1, \varphi_1) = \lambda_1^L(\Omega)$. -/
theorem exists_firstLogEigenfun (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∃ φ₁ : LogDirichletSpace E Ω hΩ,
      φ₁ ∈ unitL2Sphere E Ω hΩ ∧
      (∀ᵐ x ∂(volume : Measure E), 0 ≤ φ₁ x) ∧
      (∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < φ₁ x) ∧
      logDirichletForm φ₁ φ₁ = firstLogEigenvalue E Ω hΩ := by
  have hne_img : ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) ''
      unitL2Sphere E Ω hΩ).Nonempty := (unitL2Sphere_nonempty hΩ hΩ_open hΩ_ne).image _
  have hex_seq : ∀ n : ℕ, ∃ u ∈ unitL2Sphere E Ω hΩ,
      logDirichletForm u u < firstLogEigenvalue E Ω hΩ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : firstLogEigenvalue E Ω hΩ < firstLogEigenvalue E Ω hΩ + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt hne_img hlt
    exact ⟨u, hu, hu_lt⟩
  choose u hu_sph hu_lt using hex_seq
  -- Replace `u n` by `v n = absPart (u n) ≥ 0`, which only decreases `logDirichletForm`.
  let v : ℕ → LogDirichletSpace E Ω hΩ := fun n ↦ absPart (u n)
  have hv_sph : ∀ n, v n ∈ unitL2Sphere E Ω hΩ := fun n ↦ by
    rw [mem_unitL2Sphere_iff, norm_absPart_toLp, mem_unitL2Sphere_iff.mp (hu_sph n)]
  have hv_lt : ∀ n, logDirichletForm (v n) (v n) <
      firstLogEigenvalue E Ω hΩ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hle : logDirichletForm (v n) (v n) ≤ logDirichletForm (u n) (u n) := by
      dsimp [v]; rw [logDirichletForm_absPart_eq]; linarith [posNegInteraction_nonneg (u n)]
    exact hle.trans_lt (hu_lt n)
  -- `v` is bounded in `LogDirichletSpace E Ω hΩ` by coercivity modulo `L²`.
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_logDirichletForm_add hΩ
  have hbdd_v : Bornology.IsBounded (range v) := by
    let B : ℝ := Real.sqrt (max (firstLogEigenvalue E Ω hΩ + 1 + C) 1)
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hC (v n)
    rw [mem_unitL2Sphere_iff.mp (hv_sph n), one_pow, mul_one] at h1
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hsq_le : ‖v n‖ ^ 2 ≤ B ^ 2 := by
      dsimp [B]
      rw [Real.sq_sqrt (by positivity)]
      exact (by linarith [hv_lt n] : ‖v n‖ ^ 2 ≤ firstLogEigenvalue E Ω hΩ + 1 + C).trans
        (le_max_left _ _)
    exact le_of_sq_le_sq hsq_le (by positivity)
  obtain ⟨w₀, φ, hφ, hwk, hL2⟩ := exists_subseq_weak_and_L2_tendsto hbdd_v
  have hw₀_sph : w₀ ∈ unitL2Sphere E Ω hΩ := by
    rw [mem_unitL2Sphere_iff]
    have hc : Tendsto (fun k ↦ ‖(v (φ k)).toLp‖) atTop (𝓝 ‖w₀.toLp‖) := hL2.norm
    have hconst : (fun k ↦ ‖(v (φ k)).toLp‖) = fun _ ↦ (1 : ℝ) := by
      ext k; exact mem_unitL2Sphere_iff.mp (hv_sph (φ k))
    rw [hconst] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hlim_val : Tendsto (fun k ↦ logDirichletForm (v (φ k)) (v (φ k))) atTop
      (𝓝 (firstLogEigenvalue E Ω hΩ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ firstLogEigenvalue_le_of_mem_unitL2Sphere (hv_sph (φ k)))
      (fun k ↦ (hv_lt (φ k)).le)
    have h1 : Tendsto (fun n : ℕ ↦ firstLogEigenvalue E Ω hΩ + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (firstLogEigenvalue E Ω hΩ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp : (fun k ↦ firstLogEigenvalue E Ω hΩ + 1 / ((φ k : ℝ) + 1)) =
        (fun n : ℕ ↦ firstLogEigenvalue E Ω hΩ + 1 / ((n : ℝ) + 1)) ∘ φ := rfl
    rw [hcomp, add_zero] at *
    exact h1.comp hφ.tendsto_atTop
  have hw₀_min : logDirichletForm w₀ w₀ = firstLogEigenvalue E Ω hΩ :=
    le_antisymm (logDirichletForm_le_of_weak_and_L2_tendsto hwk hL2 hlim_val)
      (firstLogEigenvalue_le_of_mem_unitL2Sphere hw₀_sph)
  -- Take `φ₁ = absPart w₀ ≥ 0`, which also belongs to `unitL2Sphere` and attains `λ_1^L`.
  let φ₁ := absPart w₀
  have hφ₁_sph : φ₁ ∈ unitL2Sphere E Ω hΩ := by
    rw [mem_unitL2Sphere_iff, norm_absPart_toLp, mem_unitL2Sphere_iff.mp hw₀_sph]
  have hφ₁_min : logDirichletForm φ₁ φ₁ = firstLogEigenvalue E Ω hΩ := by
    refine le_antisymm ?_ (firstLogEigenvalue_le_of_mem_unitL2Sphere hφ₁_sph)
    dsimp [φ₁]; rw [logDirichletForm_absPart_eq, hw₀_min]
    linarith [posNegInteraction_nonneg w₀]
  have hφ₁_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ φ₁ x := by
    filter_upwards [coeFn_absPart w₀] with x hx
    rw [hx]; exact abs_nonneg _
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0; have := mem_unitL2Sphere_iff.mp hφ₁_sph; rw [h0] at this; norm_num at this
  have hφ₁_el := eulerLagrange_of_minimizer hΩ_open hΩ_ne hφ₁_sph hφ₁_min
  have hφ₁_pos : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < φ₁ x := by
    refine ae_pos_of_nonneg_supersolution hΩ_open hφ₁_ne hφ₁_nn
      ⟨|firstLogEigenvalue E Ω hΩ|, abs_nonneg _, fun ψ hψ ↦ ?_⟩
    rw [hφ₁_el ψ]
    have hnn_in : 0 ≤ ⟪φ₁.toLp, ψ.toLp⟫_ℝ := by
      rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
      filter_upwards [hφ₁_nn, hψ] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg h2 h1
    have hlow : -|firstLogEigenvalue E Ω hΩ| ≤ firstLogEigenvalue E Ω hΩ := neg_abs_le _
    exact mul_le_mul_of_nonneg_right hlow hnn_in
  exact ⟨φ₁, hφ₁_sph, hφ₁_nn, hφ₁_pos, hφ₁_min⟩

end PrincipalEigenvalue

/-- Canonical normalized positive principal eigenfunction $\varphi_1 \in \mathcal{P}(\Omega)$ of
$L_\Delta$ on a nonempty bounded open domain $\Omega \subseteq E$. -/
def firstLogEigenfun (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    LogDirichletSpace E Ω hΩ :=
  (exists_firstLogEigenfun hΩ hΩ_open hΩ_ne).choose

section PrincipalEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

theorem firstLogEigenfun_mem_unitL2Sphere (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne ∈ unitL2Sphere E Ω hΩ :=
  (exists_firstLogEigenfun hΩ hΩ_open hΩ_ne).choose_spec.1

theorem firstLogEigenfun_nonneg_ae (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∀ᵐ x ∂(volume : Measure E), 0 ≤ firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne x :=
  (exists_firstLogEigenfun hΩ hΩ_open hΩ_ne).choose_spec.2.1

theorem firstLogEigenfun_pos_ae (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne x :=
  (exists_firstLogEigenfun hΩ hΩ_open hΩ_ne).choose_spec.2.2.1

theorem logDirichletForm_firstLogEigenfun (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    logDirichletForm (firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne)
      (firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne) = firstLogEigenvalue E Ω hΩ :=
  (exists_firstLogEigenfun hΩ hΩ_open hΩ_ne).choose_spec.2.2.2

theorem logDirichletForm_firstLogEigenfun_left (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (ψ : LogDirichletSpace E Ω hΩ) :
    logDirichletForm (firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne) ψ =
      firstLogEigenvalue E Ω hΩ *
        ⟪(firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne).toLp, ψ.toLp⟫_ℝ :=
  eulerLagrange_of_minimizer hΩ_open hΩ_ne
    (firstLogEigenfun_mem_unitL2Sphere hΩ hΩ_open hΩ_ne)
    (logDirichletForm_firstLogEigenfun hΩ hΩ_open hΩ_ne) ψ

/-- **Simplicity of $\lambda_1^L(\Omega)$**: every weak solution $u \in \mathbb{H}(\Omega)$ of
$\mathcal{E}_L(u, \psi) = \lambda_1^L(\Omega) \langle u, \psi \rangle_{L^2(E)}$ is a scalar multiple
$u = \langle u, \varphi_1 \rangle_{L^2(E)} \varphi_1$ of `firstLogEigenfun`. -/
theorem eq_smul_firstLogEigenfun_of_eigenfunction (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) {u : LogDirichletSpace E Ω hΩ}
    (hu_sol : ∀ ψ : LogDirichletSpace E Ω hΩ,
      logDirichletForm u ψ = firstLogEigenvalue E Ω hΩ * ⟪u.toLp, ψ.toLp⟫_ℝ) :
    u = ⟪u.toLp, (firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne).toLp⟫_ℝ •
      firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne := by
  let φ₁ := firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne
  let c : ℝ := ⟪u.toLp, φ₁.toLp⟫_ℝ
  let z : LogDirichletSpace E Ω hΩ := u - c • φ₁
  suffices hz0 : z = 0 by exact sub_eq_zero.mp hz0
  by_contra hzne
  have hz_orth : ⟪z.toLp, φ₁.toLp⟫_ℝ = 0 := by
    have hφ₁_1 : ‖φ₁.toLp‖ = 1 := mem_unitL2Sphere_iff.mp
      (firstLogEigenfun_mem_unitL2Sphere hΩ hΩ_open hΩ_ne)
    rw [show z.toLp = u.toLp - c • φ₁.toLp from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hφ₁_1, one_pow, mul_one]
    dsimp [c]; ring
  have hz_sol : ∀ ψ : LogDirichletSpace E Ω hΩ,
      logDirichletForm z ψ = firstLogEigenvalue E Ω hΩ * ⟪z.toLp, ψ.toLp⟫_ℝ := fun ψ ↦ by
    change logDirichletForm (u - c • φ₁) ψ =
      firstLogEigenvalue E Ω hΩ * ⟪(u - c • φ₁).toLp, ψ.toLp⟫_ℝ
    rw [logDirichletForm_sub_left, logDirichletForm_smul_left, hu_sol ψ,
      logDirichletForm_firstLogEigenfun_left hΩ hΩ_open hΩ_ne ψ, toLp_sub, toLp_smul,
      inner_sub_left, real_inner_smul_left]
    ring
  have hzn_pos : 0 < ‖z.toLp‖ := norm_pos_iff.mpr fun h ↦ hzne (toLp_injective h)
  let w : LogDirichletSpace E Ω hΩ := ‖z.toLp‖⁻¹ • z
  have hw_sph : w ∈ unitL2Sphere E Ω hΩ := by
    rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hzn_pos.le), inv_mul_cancel₀ hzn_pos.ne']
  have hw_min : logDirichletForm w w = firstLogEigenvalue E Ω hΩ := by
    dsimp [w]
    rw [logDirichletForm_smul_left, logDirichletForm_smul_right, hz_sol z,
      real_inner_self_eq_norm_sq]
    field_simp [hzn_pos.ne']
  have hw_orth : ⟪w.toLp, φ₁.toLp⟫_ℝ = 0 := by
    change ⟪(‖z.toLp‖⁻¹ • z).toLp, φ₁.toLp⟫_ℝ = 0
    rw [toLp_smul, real_inner_smul_left, hz_orth, mul_zero]
  -- `w` must have constant sign (`posPart w = 0` or `negPart w = 0`), else `absPart w` strictly
  -- lowers `logDirichletForm` below `firstLogEigenvalue`!
  have hno_sign_change : posPart w = 0 ∨ negPart w = 0 := by
    by_contra hboth
    push Not at hboth
    have hpos_int : 0 < posNegInteraction w := posNegInteraction_pos hboth.1 hboth.2
    have habs_sph : absPart w ∈ unitL2Sphere E Ω hΩ := by
      rw [mem_unitL2Sphere_iff, norm_absPart_toLp, mem_unitL2Sphere_iff.mp hw_sph]
    have hge := firstLogEigenvalue_le_of_mem_unitL2Sphere habs_sph
    rw [logDirichletForm_absPart_eq, hw_min] at hge
    linarith
  have hw_ne : w ≠ 0 := by
    intro h0; have := mem_unitL2Sphere_iff.mp hw_sph; rw [h0] at this; norm_num at this
  have hΩ_vol_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  rcases hno_sign_change with hp0 | hn0
  · -- `posPart w = 0` so `-w ≥ 0` and `-w > 0` a.e. on `Ω`, forcing `⟪-w, φ₁⟫ > 0`!
    have hnw_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ (-w) x := by
      have heq : -w = negPart w := by
        have h := posPart_sub_negPart w
        rw [hp0, zero_sub] at h; exact neg_eq_iff_eq_neg.mpr h.symm
      rw [heq]
      filter_upwards [coeFn_negPart w] with x hx; rw [hx]; positivity
    have hnw_pos : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < (-w) x := by
      refine ae_pos_of_nonneg_supersolution hΩ_open (neg_ne_zero.mpr hw_ne) hnw_nn
        ⟨|firstLogEigenvalue E Ω hΩ|, abs_nonneg _, fun ψ hψ ↦ ?_⟩
      have hel := eulerLagrange_of_minimizer hΩ_open hΩ_ne (w := -w)
        (by rw [mem_unitL2Sphere_iff, toLp_neg, norm_neg, mem_unitL2Sphere_iff.mp hw_sph])
        (by rw [logDirichletForm_neg_left, logDirichletForm_neg_right, neg_neg, hw_min]) ψ
      rw [hel]
      have hnn_in : 0 ≤ ⟪(-w).toLp, ψ.toLp⟫_ℝ := by
        rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
        filter_upwards [hnw_nn, hψ] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg h2 h1
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) hnn_in
    have hin_zero : ∫ x : E, (-w) x * φ₁ x = 0 := by
      have h : ⟪(-w).toLp, φ₁.toLp⟫_ℝ = 0 := by
        rw [toLp_neg, inner_neg_left, hw_orth, neg_zero]
      rw [L2.inner_def] at h
      rw [← h]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [coe_apply, mul_comm]
    have hnn_prod : 0 ≤ᵐ[volume] fun x : E ↦ (-w) x * φ₁ x := by
      filter_upwards [hnw_nn, firstLogEigenfun_nonneg_ae hΩ hΩ_open hΩ_ne] with x h1 h2
      exact mul_nonneg h1 h2
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_prod
      ((Lp.memLp (-w).toLp).integrable_mul (Lp.memLp φ₁.toLp))).mp hin_zero
    have hsub_null : Ω ⊆ {x : E | ¬(x ∈ Ω → 0 < (-w) x) ∨
        ¬(x ∈ Ω → 0 < φ₁ x) ∨ (-w) x * φ₁ x ≠ 0} := fun x hx ↦ by
      by_cases h1 : 0 < (-w) x
      · by_cases h2 : 0 < φ₁ x
        · exact Or.inr (Or.inr (mul_pos h1 h2).ne')
        · exact Or.inr (Or.inl fun h ↦ h2 (h hx))
      · exact Or.inl fun h ↦ h1 (h hx)
    have hnull1 : volume {x : E | ¬(x ∈ Ω → 0 < (-w) x)} = 0 := ae_iff.mp hnw_pos
    have hnull2 : volume {x : E | ¬(x ∈ Ω → 0 < φ₁ x)} = 0 :=
      ae_iff.mp (firstLogEigenfun_pos_ae hΩ hΩ_open hΩ_ne)
    have hnull3 : volume {x : E | (-w) x * φ₁ x ≠ 0} = 0 := hae0
    have hΩ0 : volume Ω ≤ 0 := by
      calc volume Ω ≤ volume ({x : E | ¬(x ∈ Ω → 0 < (-w) x)} ∪
            ({x : E | ¬(x ∈ Ω → 0 < φ₁ x)} ∪ {x : E | (-w) x * φ₁ x ≠ 0})) :=
            measure_mono hsub_null
        _ ≤ volume {x : E | ¬(x ∈ Ω → 0 < (-w) x)} +
            (volume {x : E | ¬(x ∈ Ω → 0 < φ₁ x)} + volume {x : E | (-w) x * φ₁ x ≠ 0}) :=
            (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _ = 0 := by rw [hnull1, hnull2, hnull3, add_zero, add_zero]
    exact hΩ_vol_pos.not_ge hΩ0
  · -- `negPart w = 0` so `w ≥ 0` and `w > 0` a.e. on `Ω`, forcing `⟪w, φ₁⟫ > 0`!
    have hw_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ w x := by
      have heq : w = posPart w := by
        have h := posPart_sub_negPart w
        rw [hn0, sub_zero] at h; exact h.symm
      rw [heq]
      filter_upwards [coeFn_posPart w] with x hx; rw [hx]; positivity
    have hw_pos : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → 0 < w x := by
      refine ae_pos_of_nonneg_supersolution hΩ_open hw_ne hw_nn
        ⟨|firstLogEigenvalue E Ω hΩ|, abs_nonneg _, fun ψ hψ ↦ ?_⟩
      have hel := eulerLagrange_of_minimizer hΩ_open hΩ_ne hw_sph hw_min ψ
      rw [hel]
      have hnn_in : 0 ≤ ⟪w.toLp, ψ.toLp⟫_ℝ := by
        rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
        filter_upwards [hw_nn, hψ] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg h2 h1
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) hnn_in
    have hin_zero : ∫ x : E, w x * φ₁ x = 0 := by
      have h := hw_orth
      rw [L2.inner_def] at h
      rw [← h]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [coe_apply, mul_comm]
    have hnn_prod : 0 ≤ᵐ[volume] fun x : E ↦ w x * φ₁ x := by
      filter_upwards [hw_nn, firstLogEigenfun_nonneg_ae hΩ hΩ_open hΩ_ne] with x h1 h2
      exact mul_nonneg h1 h2
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_prod
      ((Lp.memLp w.toLp).integrable_mul (Lp.memLp φ₁.toLp))).mp hin_zero
    have hsub_null : Ω ⊆ {x : E | ¬(x ∈ Ω → 0 < w x) ∨
        ¬(x ∈ Ω → 0 < φ₁ x) ∨ w x * φ₁ x ≠ 0} := fun x hx ↦ by
      by_cases h1 : 0 < w x
      · by_cases h2 : 0 < φ₁ x
        · exact Or.inr (Or.inr (mul_pos h1 h2).ne')
        · exact Or.inr (Or.inl fun h ↦ h2 (h hx))
      · exact Or.inl fun h ↦ h1 (h hx)
    have hnull1 : volume {x : E | ¬(x ∈ Ω → 0 < w x)} = 0 := ae_iff.mp hw_pos
    have hnull2 : volume {x : E | ¬(x ∈ Ω → 0 < φ₁ x)} = 0 :=
      ae_iff.mp (firstLogEigenfun_pos_ae hΩ hΩ_open hΩ_ne)
    have hnull3 : volume {x : E | w x * φ₁ x ≠ 0} = 0 := hae0
    have hΩ0 : volume Ω ≤ 0 := by
      calc volume Ω ≤ volume ({x : E | ¬(x ∈ Ω → 0 < w x)} ∪
            ({x : E | ¬(x ∈ Ω → 0 < φ₁ x)} ∪ {x : E | w x * φ₁ x ≠ 0})) :=
            measure_mono hsub_null
        _ ≤ volume {x : E | ¬(x ∈ Ω → 0 < w x)} +
            (volume {x : E | ¬(x ∈ Ω → 0 < φ₁ x)} + volume {x : E | w x * φ₁ x ≠ 0}) :=
            (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _ = 0 := by rw [hnull1, hnull2, hnull3, add_zero, add_zero]
    exact hΩ_vol_pos.not_ge hΩ0

end PrincipalEigenvalue

end LogDirichletSpace

end PaperLib.PDE
