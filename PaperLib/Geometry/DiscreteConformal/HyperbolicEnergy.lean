module

public import PaperLib.Geometry.DiscreteConformal.HyperbolicExtension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Convex.ConvexExtension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended Hyperbolic Ricci Energy, $C^1$ Concave Extension, and Global Rigidity

Constructs the line-integral hyperbolic single-triangle Ricci energy `hyperTriEnergy` and its
extended potential `hyperTriEnergyExt` on $U_\varepsilon = \{u \mid
\mathrm{HyperParamValid}\,\varepsilon\,u\}$ (along with its pullback `hyperTriEnergyExtF` to
$f \in \mathbb{R}^3$), proves Luo's $C^1$ concave extension theorem
(`hasFDerivAt_hyperTriEnergyExt`, `contDiffOn_hyperTriEnergyExt`, `concaveOn_hyperTriEnergyExt`),
establishes global monotonicity and strict global triangle rigidity
(`hyperAngleExt_inner_sub_neg_of_admissible`, `eq_of_hyperAngle_eq_hyperAngleExt`,
`eq_of_hyperAngle_eq_hyperAngleExtF`), local strict concavity on $\Omega_u^H$
(`strictConcaveOn_hyperTriEnergyExt_of_subset_admissible`), non-Lipschitz boundary
behavior (`not_lipschitzOnWith_hyperAngleExt`), and sharpness witnesses.

## Main declarations

- `DiscreteConformal.hyperTriEnergy`, `DiscreteConformal.hyperTriEnergyExt`,
  `DiscreteConformal.hyperTriEnergyExtF`.
- `DiscreteConformal.hyperTriEnergyExt_sub_eq_lineIntegral`,
  `DiscreteConformal.hyperTriEnergyExt_sub_eq_hyperTriEnergy`,
  `DiscreteConformal.hasFDerivAt_hyperTriEnergyExt`,
  `DiscreteConformal.contDiffOn_hyperTriEnergyExt`,
  `DiscreteConformal.concaveOn_hyperTriEnergyExt`.
- `DiscreteConformal.hyperAngleExt_inner_sub_nonpos`,
  `DiscreteConformal.hyperAngleExt_inner_sub_neg_of_admissible`,
  `DiscreteConformal.eq_of_hyperAngle_eq_hyperAngleExt`,
  `DiscreteConformal.eq_of_hyperAngle_eq_hyperAngleExtF`.
- `DiscreteConformal.strictConcaveOn_hyperTriEnergyExt_of_subset_admissible`,
  `DiscreteConformal.not_lipschitzOnWith_hyperAngleExt`.
- `DiscreteConformal.strictConcaveOn_hyperTriEnergyExt_tangential`,
  `DiscreteConformal.not_strictConcaveOn_hyperTriEnergyExt_vertexScaling`.
-/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff Matrix

namespace DiscreteConformal

/-! ### Line-Integral Hyperbolic Ricci Energy, $C^1$ Concave Extension, and Global Rigidity -/

/-- Line-integral hyperbolic single-triangle Ricci energy from basepoint `u₀` to `u`. -/
@[expose] public noncomputable def hyperTriEnergy (ε η u₀ u : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, hyperAngle ε η (u₀ + t • (u - u₀)) i * (u i - u₀ i)

public lemma hyperTriEnergy_def (ε η u₀ u : Fin 3 → ℝ) : hyperTriEnergy ε η u₀ u =
    ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, hyperAngle ε η (u₀ + t • (u - u₀)) i * (u i - u₀ i) := rfl

@[simp, grind =] public lemma hyperTriEnergy_self (ε η u₀ : Fin 3 → ℝ) :
    hyperTriEnergy ε η u₀ u₀ = 0 := by simp [hyperTriEnergy]

/-- Extended single-triangle hyperbolic Ricci energy on `hyperUDom ε` from `hyperBasepoint ε`. -/
@[expose] public noncomputable def hyperTriEnergyExt (ε η u : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ i : Fin 3,
    hyperAngleExt ε η (hyperBasepoint ε + t • (u - hyperBasepoint ε)) i *
      (u i - hyperBasepoint ε i)

public lemma hyperTriEnergyExt_def (ε η u : Fin 3 → ℝ) : hyperTriEnergyExt ε η u =
    ∫ t in (0 : ℝ)..1, ∑ i : Fin 3,
      hyperAngleExt ε η (hyperBasepoint ε + t • (u - hyperBasepoint ε)) i *
        (u i - hyperBasepoint ε i) := rfl

@[simp, grind =] public lemma hyperTriEnergyExt_basepoint (ε η : Fin 3 → ℝ) :
    hyperTriEnergyExt ε η (hyperBasepoint ε) = 0 := by simp [hyperTriEnergyExt]

/-- Extended single-triangle hyperbolic Ricci energy pulled back to $f$-coordinates. -/
@[expose] public noncomputable def hyperTriEnergyExtF (ε η f : Fin 3 → ℝ) : ℝ :=
  hyperTriEnergyExt ε η (fun a ↦ hyperUOfF (ε a) (f a))

public lemma hyperTriEnergyExtF_def (ε η f : Fin 3 → ℝ) :
    hyperTriEnergyExtF ε η f = hyperTriEnergyExt ε η (fun a ↦ hyperUOfF (ε a) (f a)) := rfl

@[simp, grind =] public lemma hyperTriEnergyExtF_zero (ε η : Fin 3 → ℝ) :
    hyperTriEnergyExtF ε η 0 = 0 := by
  rw [hyperTriEnergyExtF_def]; exact hyperTriEnergyExt_basepoint ε η

public lemma hyperTriEnergyExt_perm (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ) :
    hyperTriEnergyExt (ε ∘ σ) (η ∘ σ) (u ∘ σ) = hyperTriEnergyExt ε η u := by
  rw [hyperTriEnergyExt_def, hyperTriEnergyExt_def]; congr 1; ext t
  change (∑ i : Fin 3, hyperAngleExt (ε ∘ σ) (η ∘ σ)
    ((hyperBasepoint ε + t • (u - hyperBasepoint ε)) ∘ σ) i *
      ((u - hyperBasepoint ε) ∘ σ) i) = _
  simp_rw [hyperAngleExt_perm, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦
    hyperAngleExt ε η (hyperBasepoint ε + t • (u - hyperBasepoint ε)) j *
      (u j - hyperBasepoint ε j)

private noncomputable def hyperAngleForm (ε η x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, hyperAngleExt ε η x i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

@[simp]
private lemma hyperAngleForm_apply (ε η x v : Fin 3 → ℝ) :
    hyperAngleForm ε η x v = ∑ i : Fin 3, hyperAngleExt ε η x i * v i := by
  simp [hyperAngleForm, smul_eq_mul]

private lemma hyperTriEnergyExt_eq_segmentPotential (ε η u : Fin 3 → ℝ) :
    hyperTriEnergyExt ε η u =
      Convex.segmentPotential (hyperAngleForm ε η) (hyperBasepoint ε) u := by
  simp [hyperTriEnergyExt_def, Convex.segmentPotential_def]

private lemma continuousOn_hyperAngleForm {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    ContinuousOn (hyperAngleForm ε η) (hyperUDom ε) :=
  continuousOn_finsetSum _ fun i _ ↦ (continuousOn_hyperAngleExt h i).smul continuousOn_const

private lemma hasFDerivAt_poincare_ball {p : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    {α : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ} (hα : ContDiffOn ℝ 1 α (Metric.ball p r))
    (hsym : ∀ z ∈ Metric.ball p r, ∀ u v : Fin 3 → ℝ, (fderiv ℝ α z u) v = (fderiv ℝ α z v) u) :
    ∀ x ∈ Metric.ball p r, HasFDerivAt (Convex.segmentPotential α p) (α x) x := by
  intro x₀ hx₀
  let f : (Fin 3 → ℝ) → ℝ → ℝ := fun x t ↦ α (p + t • (x - p)) (x - p)
  have hpot : Convex.segmentPotential α p = fun x ↦ ∫ t in (0 : ℝ)..1, f x t :=
    funext fun x ↦ Convex.segmentPotential_def α p x
  rw [hpot]
  have hmem_seg : ∀ x ∈ Metric.ball p r, ∀ t ∈ uIcc (0 : ℝ) 1,
      p + t • (x - p) ∈ Metric.ball p r := fun x hx t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (show (1 - t) • p + t • x = p + t • (x - p) by module) ▸
      (convex_ball p r) (Metric.mem_ball_self hr) hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcd_f : ContDiffOn ℝ 1 f.uncurry (Metric.ball p r ×ˢ uIcc (0 : ℝ) 1) :=
    (hα.comp (by fun_prop : ContDiff ℝ 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ p + q.2 • (q.1 - p))).contDiffOn
      (s := Metric.ball p r ×ˢ uIcc (0 : ℝ) 1) fun q hq ↦ hmem_seg q.1 hq.1 q.2 hq.2).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  refine (hasFDerivAt_integral_of_contDiffOn (μ := volume) (Metric.isOpen_ball.mem_nhds hx₀)
    hcd_f).congr_fderiv ?_
  ext v
  have hderiv_at : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ f x t)
        (((fderiv ℝ α (p + t • (x₀ - p))).comp
          (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))).flip (x₀ - p) +
          α (p + t • (x₀ - p))) x₀ := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have haff : HasFDerivAt (fun x ↦ p + t • (x - p))
        (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x₀ :=
      (((hasFDerivAt_id x₀).sub_const p).const_smul t).const_add p |>.congr_fderiv (by ext; simp)
    exact ((hα_d.hasFDerivAt.comp x₀ haff).clm_apply
      ((hasFDerivAt_id x₀).sub_const p)).congr_fderiv
      (by ext w; simp [ContinuousLinearMap.flip_apply, add_comm])
  have hcont_clm : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀) (Icc (0 : ℝ) 1) := by
    have hα_fd := hα.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hp_c : ContinuousOn (fun t : ℝ ↦ p + t • (x₀ - p)) (Icc (0 : ℝ) 1) := by fun_prop
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (x₀ - p) ∈ Metric.ball p r :=
      fun t ht ↦ hmem_seg x₀ hx₀ t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    refine ContinuousOn.congr ?_ fun t ht ↦
      (hderiv_at t (by rwa [uIcc_of_le zero_le_one])).fderiv
    exact (((ContinuousLinearMap.flipₗᵢ ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) ℝ).continuous.comp_continuousOn
      ((hα_fd.comp hp_c hm).clm_comp (continuousOn_id.smul continuousOn_const))).clm_apply
      continuousOn_const).add (hα.continuousOn.comp hp_c hm)
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
    (hcont_clm.intervalIntegrable_of_Icc zero_le_one)]
  simp only [ContinuousLinearMap.apply_apply]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * α (p + s • (x₀ - p)) v)
      ((fderiv ℝ (fun x ↦ f x t) x₀) v) t := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hz_t : HasDerivAt (fun s : ℝ ↦ p + s • (x₀ - p)) (x₀ - p) t :=
      (((hasDerivAt_id' t).smul_const (x₀ - p)).const_add p).congr_deriv (one_smul _ _)
    have hval_t : HasDerivAt (fun s : ℝ ↦ α (p + s • (x₀ - p)) v)
        ((fderiv ℝ α (p + t • (x₀ - p)) (x₀ - p)) v) t :=
      ((hα_d.hasFDerivAt.comp_hasDerivAt t hz_t).clm_apply
        (hasDerivAt_const t v)).congr_deriv (by simp)
    refine ((hasDerivAt_id' t).mul hval_t).congr_deriv ?_
    rw [(hderiv_at t ht).fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, one_mul]
    rw [hsym _ hz v (x₀ - p)]; ring
  rw [integral_eq_sub_of_hasDerivAt hftc
    ((continuous_eval_const v |>.comp_continuousOn hcont_clm).intervalIntegrable_of_Icc
      zero_le_one)]
  simp

private lemma hasDerivAt_hyperAngle_line {ε η : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (x w : Fin 3 → ℝ) {t : ℝ} (hadm : IsHyperTriAdmissible ε η (x + t • w)) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 3, hyperAngle ε η (x + s • w) i * w i)
      (-dotProduct w (hyperTriJacobian ε η (x + t • w) *ᵥ w)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
    (((hasDerivAt_id' t).smul_const w).const_add x).congr_deriv (one_smul _ _)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hasFDerivAt_hyperAngle hε hadm i).comp_hasDerivAt t hline).mul_const (w i)).congr_deriv ?_
  simp only [hyperAngleFDeriv_apply, dotProduct, Matrix.mulVec, neg_mul,
    Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma exists_admissible_concave_primitive {ε η p : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hp : p ∈ hyperUAdm ε η) :
    ∃ U ⊆ hyperUAdm ε η, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ∃ F_U : (Fin 3 → ℝ) → ℝ, (∀ y ∈ U, HasFDerivAt F_U (hyperAngleForm ε η y) y) ∧
        ConcaveOn ℝ U F_U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_hyperTriAdmissible h.1 η) p hp
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hα_cd : ContDiffOn ℝ 1 (hyperAngleForm ε η) (Metric.ball p r) := by
    refine (ContDiffOn.sum (s := Finset.univ) (f := fun i x ↦ hyperAngle ε η x i • proj i)
      fun i _ ↦ ((contDiffOn_hyperAngle h.1 η i).of_le (m := 1) (by simp)).smul
        contDiffOn_const).mono hball |>.congr fun x hx ↦ ?_
    ext v; simp [hyperAngleForm, proj, hyperAngleExt_of_admissible (hball hx), smul_eq_mul]
  have hα_sym : ∀ z ∈ Metric.ball p r, ∀ u v : Fin 3 → ℝ,
      (fderiv ℝ (hyperAngleForm ε η) z u) v = (fderiv ℝ (hyperAngleForm ε η) z v) u := by
    intro z hz u v; have hz_adm := hball hz
    have hev : hyperAngleForm ε η =ᶠ[𝓝 z] fun x ↦ ∑ i : Fin 3, hyperAngle ε η x i • proj i :=
      eventually_of_mem ((isOpen_hyperTriAdmissible h.1 η).mem_nhds hz_adm) fun x hx ↦ by
        ext w; simp [hyperAngleForm, proj, hyperAngleExt_of_admissible hx, smul_eq_mul]
    have hfd : HasFDerivAt (hyperAngleForm ε η) (∑ i : Fin 3, ContinuousLinearMap.smulRight
        (-(∑ j : Fin 3, hyperTriJacobian ε η z i j • proj j)) (proj i)) z :=
      (HasFDerivAt.sum fun i _ ↦ (hasFDerivAt_hyperAngle h.1 hz_adm i).smul_const (proj i))
        |>.congr_of_eventuallyEq hev
    rw [hfd.fderiv]; simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      neg_apply, smul_apply, proj, ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, neg_inj, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : hyperTriJacobian ε η z i j = hyperTriJacobian ε η z j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hyperTriJacobian_isSymm ε η z) j) i
    rw [hs]; ring
  let F_U := Convex.segmentPotential (hyperAngleForm ε η) p
  have hFU_d := hasFDerivAt_poincare_ball hr hα_cd hα_sym
  refine ⟨Metric.ball p r, hball, Metric.isOpen_ball, convex_ball p r, Metric.mem_ball_self hr,
    F_U, hFU_d, ⟨convex_ball p r, fun u hu v hv a b ha hb hab ↦ ?_⟩⟩
  let g : ℝ → ℝ := fun t ↦ F_U (u + t • (v - u))
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, hyperAngle ε η (u + t • (v - u)) i * (v i - u i)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ Metric.ball p r := fun t ht ↦
    (show (1 - t) • u + t • v = u + t • (v - u) by module) ▸
      (convex_ball p r) hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    ((hFU_d _ (hseg t ht)).comp_hasDerivAt t ((((hasDerivAt_id' t).smul_const (v - u)).const_add
      u).congr_deriv (one_smul _ _))).congr_deriv
      (by simp [g', hyperAngleExt_of_admissible (hball (hseg t ht))])
  have hg'_anti : AntitoneOn g' (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (continuousOn_finsetSum _ fun i _ ↦ (((contDiffOn_hyperAngle h.1 η i).continuousOn.comp
        (by fun_prop : Continuous fun t : ℝ ↦ u + t • (v - u)).continuousOn
        fun t ht ↦ hball (hseg t ht)).mul continuousOn_const))
      (fun t ht ↦ (hasDerivAt_hyperAngle_line h.1 u (v - u)
        (hball (hseg t (interior_subset ht)))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hhd := hasDerivAt_hyperAngle_line h.1 u (v - u) (hball (hseg t (interior_subset ht)))
    have hnn : 0 ≤ dotProduct (v - u) (hyperTriJacobian ε η (u + t • (v - u)) *ᵥ (v - u)) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (hyperTriJacobian_posDef h (hball (hseg t (interior_subset ht)))).posSemidef).2 (v - u)
    change deriv g' t ≤ 0
    rw [show g' = fun s : ℝ ↦ ∑ i : Fin 3, hyperAngle ε η (u + s • (v - u)) i * (v - u) i from rfl,
      hhd.deriv]
    linarith
  have hg_d2 : AntitoneOn (deriv g) (interior (Icc (0 : ℝ) 1)) :=
    (hg'_anti.mono interior_subset).congr fun t ht ↦ (hg_hd t (interior_subset ht)).deriv.symm
  have hineq := (hg_d2.concaveOn_of_deriv (convex_Icc 0 1)
    (fun t ht ↦ (hg_hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [g, zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul, mul_zero, mul_one,
    zero_add, show u + b • (v - u) = a • u + b • v by rw [show a = 1 - b by linarith]; module]
    using hineq

private lemma hyperAngleForm_eq_pi_proj_on_degen {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) (x : Fin 3 → ℝ) (hx : x ∈ hyperDegenRegion ε η q) :
    hyperAngleForm ε η x =
      Real.pi • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q := by
  ext v; simp only [hyperAngleForm_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q
    (fun i _ hiq ↦ by rw [hyperAngleExt_of_mem_degenRegion_of_ne h hx hiq, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ q) hnot), hyperAngleExt_of_mem_degenRegion hx]

private lemma exists_lipschitz_hyperDegenThreshU_ball {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) {z : Fin 3 → ℝ}
    (hz1 : ε (triNext q) = 1 → z (triNext q) < 0) (hz2 : ε (triPrev q) = 1 → z (triPrev q) < 0) :
    ∃ (Lψ : NNReal) (δ₀ : ℝ), 0 < δ₀ ∧ LipschitzOnWith Lψ
      (fun y : Fin 3 → ℝ ↦ hyperDegenThreshU ε η q (y (triNext q)) (y (triPrev q)))
      (Metric.ball z δ₀) := by
  have ho : ∀ a : Fin 3, IsOpen {x : ℝ | ε a = 1 → x < 0} := fun a ↦ by
    rcases h.1 a with ha | ha
    · rw [show {x : ℝ | ε a = 1 → x < 0} = Set.univ by ext; simp [ha]]; exact isOpen_univ
    · rw [show {x : ℝ | ε a = 1 → x < 0} = Iio 0 by ext; simp [ha]]; exact isOpen_Iio
  have hnhds : ({x | ε (triNext q) = 1 → x < 0} ×ˢ {x | ε (triPrev q) = 1 → x < 0}) ∈
      𝓝 (z (triNext q), z (triPrev q)) :=
    ((ho (triNext q)).prod (ho (triPrev q))).mem_nhds ⟨hz1, hz2⟩
  have hcd_p : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ hyperDegenThreshU ε η q p.1 p.2)
      (z (triNext q), z (triPrev q)) :=
    ((contDiffOn_hyperDegenThreshU h hq).contDiffAt hnhds).of_le (by simp)
  have hcd_z : ContDiffAt ℝ 1
      (fun y : Fin 3 → ℝ ↦ hyperDegenThreshU ε η q (y (triNext q)) (y (triPrev q))) z :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ hyperDegenThreshU ε η q p.1 p.2)
      (f := fun y : Fin 3 → ℝ ↦ (y (triNext q), y (triPrev q))) z hcd_p
      (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (triNext q)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (triPrev q))).contDiffAt)
  obtain ⟨Lψ, _, ht_nhd, hlip_t⟩ :=
    (hcd_z.hasStrictFDerivAt (hcd_z.differentiableAt one_ne_zero).hasFDerivAt
      one_ne_zero).exists_lipschitzOnWith
  obtain ⟨δ₀, hδ₀, hball_t⟩ := Metric.mem_nhds_iff.mp ht_nhd
  exact ⟨Lψ, δ₀, hδ₀, hlip_t.mono hball_t⟩

private lemma hyperAngleForm_boundary_chart {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {p : Fin 3 → ℝ} (hp : p ∈ hyperUDom ε \ hyperUAdm ε η) :
    (∃ W ⊆ hyperUDom ε, IsOpen W ∧ p ∈ W ∧
      ∃ c₀ : (Fin 3 → ℝ) →L[ℝ] ℝ, ∀ y ∈ W, hyperAngleForm ε η y = c₀) ∨
    (∃ (W : Set (Fin 3 → ℝ)) (v₀ : Fin 3 → ℝ) (P : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (ψ : (Fin 3 → ℝ) → ℝ) (Lψ : NNReal) (δ₀ : ℝ)
        (c₀ : (Fin 3 → ℝ) →L[ℝ] ℝ),
      W ⊆ hyperUDom ε ∧ IsOpen W ∧ p ∈ W ∧ 0 < δ₀ ∧
      (∀ y : Fin 3 → ℝ, P y + ℓ y • v₀ = y) ∧ P v₀ = 0 ∧ ℓ v₀ = 1 ∧
      (∀ y : Fin 3 → ℝ, ℓ (P y) = 0) ∧
      LipschitzOnWith Lψ ψ (Metric.ball (P p) δ₀) ∧ (∀ y : Fin 3 → ℝ, ψ (P y) = ψ y) ∧
      ℓ p = ψ p ∧ (∀ y ∈ W, ψ y < ℓ y → y ∈ hyperUAdm ε η) ∧
      (∀ y ∈ W, ℓ y < ψ y → hyperAngleForm ε η y = c₀)) := by
  obtain ⟨q, hq_idx, hp_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hp.1 hp.2
  rw [mem_hyperDegenIdx] at hq_idx
  by_cases hint : p ∈ interior (hyperDegenRegion ε η q)
  · exact Or.inl ⟨interior (hyperDegenRegion ε η q), fun y hy ↦ (interior_subset hy).1,
      isOpen_interior, hint, _, fun y hy ↦ hyperAngleForm_eq_pi_proj_on_degen h q y
        (interior_subset hy)⟩
  · right
    have hp_eq :=
      (mem_frontier_hyperDegenRegion_iff h hp.1 hq_idx).mp ⟨subset_closure hp_mem, hint⟩
    let v₀ : Fin 3 → ℝ := Pi.single q 1
    let ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q
    let P : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - ContinuousLinearMap.smulRight ℓ v₀
    let ψ : (Fin 3 → ℝ) → ℝ := fun y ↦ hyperDegenThreshU ε η q (y (triNext q)) (y (triPrev q))
    have hP_other : ∀ (y : Fin 3 → ℝ) (a : Fin 3), a ≠ q → P y a = y a := fun y a ha ↦ by
      simp [P, ℓ, v₀, Pi.single_eq_of_ne ha]
    obtain ⟨Lψ, δ₀, hδ₀, hlip⟩ := exists_lipschitz_hyperDegenThreshU_ball h hq_idx (z := P p)
      (by rw [hP_other p _ (triNext_ne_self q)]; exact hp.1 (triNext q))
      (by rw [hP_other p _ (triPrev_ne_self q)]; exact hp.1 (triPrev q))
    let W : Set (Fin 3 → ℝ) :=
      ⋂ r : Fin 3, if r = q then hyperUDom ε else hyperUDom ε \ hyperDegenRegion ε η r
    have hW_sub : W ⊆ hyperUDom ε := fun y hy ↦ by
      have hq := mem_iInter.mp hy q; rwa [ite_eq_left rfl] at hq
    have hW_open : IsOpen W := isOpen_iInter_of_finite fun r ↦ by
      split_ifs <;> [exact isOpen_hyperUDom ε; exact isOpen_hyperUDom_sdiff_degenRegion h r]
    have hpW : p ∈ W := mem_iInter.mpr fun r ↦ by
      split_ifs with hrq
      · exact hp.1
      · exact ⟨hp.1, fun hr ↦
          Set.disjoint_left.mp (hyperDegenRegion_pairwise_disjoint h hrq) hr hp_mem⟩
    have hP_proj : ∀ y : Fin 3 → ℝ, ψ (P y) = ψ y := fun y ↦ by
      dsimp [ψ]; rw [hP_other y _ (triNext_ne_self q), hP_other y _ (triPrev_ne_self q)]
    refine ⟨W, v₀, P, ℓ, ψ, Lψ, δ₀, _, hW_sub, hW_open, hpW, hδ₀,
      fun y ↦ by ext a; simp [P, ℓ, v₀],
      by ext a; by_cases ha : a = q <;> simp [P, ℓ, v₀, ha],
      by simp [ℓ, v₀], fun y ↦ by simp [P, ℓ, v₀], hlip, hP_proj, hp_eq, fun y hy hlt ↦ ?_,
      fun y hy hlt ↦ hyperAngleForm_eq_pi_proj_on_degen h q y
        ((mem_hyperDegenRegion_iff_thresh h hq_idx y).mpr ⟨hW_sub hy, hlt.le⟩)⟩
    by_contra hnot
    obtain ⟨r, _, hr_mem⟩ := exists_mem_hyperDegenRegion_of_not_admissible h (hW_sub hy) hnot
    by_cases hrq : r = q
    · subst hrq; linarith [((mem_hyperDegenRegion_iff_thresh h hq_idx y).mp hr_mem).2,
        (show y r > ψ y from hlt)]
    · have hyr := mem_iInter.mp hy r; rw [ite_eq_right hrq] at hyr; exact hyr.2 hr_mem

private lemma luo_hyperTriEnergyExt_core {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    ConcaveOn ℝ (hyperUDom ε) (hyperTriEnergyExt ε η) ∧
      ContDiffOn ℝ 1 (hyperTriEnergyExt ε η) (hyperUDom ε) ∧
      (∀ u ∈ hyperUDom ε, HasFDerivAt (hyperTriEnergyExt ε η) (hyperAngleForm ε η u) u) ∧
      (∀ u ∈ hyperUDom ε, ∀ v ∈ hyperUDom ε,
        hyperTriEnergyExt ε η v - hyperTriEnergyExt ε η u =
          Convex.segmentPotential (hyperAngleForm ε η) u v) := by
  have hcov : hyperUDom ε \ hyperUAdm ε η ⊆ ⋃ q : Fin 3, hyperDegenRegion ε η q := fun u hu ↦
    let ⟨q, _, hq⟩ := exists_mem_hyperDegenRegion_of_not_admissible h hu.1 hu.2
    mem_iUnion.mpr ⟨q, hq⟩
  have hconst : ∀ q : Fin 3, ∀ x ∈ hyperUDom ε ∩ hyperDegenRegion ε η q,
      ∀ y ∈ hyperUDom ε ∩ hyperDegenRegion ε η q, hyperAngleForm ε η x = hyperAngleForm ε η y :=
    fun q x hx y hy ↦ (hyperAngleForm_eq_pi_proj_on_degen h q x hx.2).trans
      (hyperAngleForm_eq_pi_proj_on_degen h q y hy.2).symm
  have hluo := Convex.exists_concaveOn_contDiffOn_one_of_locallyConcaveOn_graph_const
    (isOpen_hyperUDom ε) (convex_hyperUDom ε) (hyperBasepoint_mem_hyperUDom ε)
    (continuousOn_hyperAngleForm h) (hyperUAdm_subset_hyperUDom ε η)
    (isOpen_hyperTriAdmissible h.1 η) (fun _ hx ↦ exists_admissible_concave_primitive h hx)
    hcov hconst fun _ hp ↦ hyperAngleForm_boundary_chart h hp
  have hpot_eq : Convex.segmentPotential (hyperAngleForm ε η) (hyperBasepoint ε) =
      hyperTriEnergyExt ε η := (funext (hyperTriEnergyExt_eq_segmentPotential ε η)).symm
  rw [hpot_eq] at hluo
  refine ⟨hluo.1, hluo.2.1, hluo.2.2, fun u hu v hv ↦ ?_⟩
  have hsub := Convex.segmentPotential_sub_eq_segmentPotential (isOpen_hyperUDom ε)
    (convex_hyperUDom ε) (continuousOn_hyperAngleForm h)
    (fun p hp ↦ ⟨hyperUDom ε, isOpen_hyperUDom ε, hp, hyperTriEnergyExt ε η,
      fun y hy ↦ hluo.2.2 y hy.1⟩) (hyperBasepoint_mem_hyperUDom ε) hu hv
  rwa [hpot_eq] at hsub

/-- Path-independent line-integral difference formula for `hyperTriEnergyExt` on `hyperUDom ε`. -/
public theorem hyperTriEnergyExt_sub_eq_lineIntegral {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {u v : Fin 3 → ℝ}
    (hu : HyperParamValid ε u) (hv : HyperParamValid ε v) :
    hyperTriEnergyExt ε η v - hyperTriEnergyExt ε η u =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, hyperAngleExt ε η (u + t • (v - u)) i * (v i - u i) := by
  simpa [Convex.segmentPotential_def] using (luo_hyperTriEnergyExt_core h).2.2.2 u hu v hv

/-- On any segment contained in `hyperUAdm ε η`, `hyperTriEnergyExt` recovers `hyperTriEnergy`. -/
public theorem hyperTriEnergyExt_sub_eq_hyperTriEnergy {ε η u₀ u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hseg : segment ℝ u₀ u ⊆ hyperUAdm ε η) :
    hyperTriEnergyExt ε η u - hyperTriEnergyExt ε η u₀ = hyperTriEnergy ε η u₀ u := by
  rw [hyperTriEnergyExt_sub_eq_lineIntegral h (hseg (left_mem_segment ℝ u₀ u)).1
    (hseg (right_mem_segment ℝ u₀ u)).1, hyperTriEnergy_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hadm : IsHyperTriAdmissible ε η (u₀ + t • (u - u₀)) :=
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hyperAngleExt_of_admissible hadm]

/-- Under `HyperTriStructCond ε η` and `HyperParamValid ε u`, `hyperTriEnergyExt ε η` has Fréchet
derivative $\sum_i \widetilde{\theta}_i(u)\,\mathrm{d}u_i$ at `u`. -/
public theorem hasFDerivAt_hyperTriEnergyExt {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) :
    HasFDerivAt (hyperTriEnergyExt ε η)
      (∑ i : Fin 3, hyperAngleExt ε η u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u :=
  (luo_hyperTriEnergyExt_core h).2.2.1 u hu

public lemma fderiv_hyperTriEnergyExt_apply {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) (v : Fin 3 → ℝ) :
    fderiv ℝ (hyperTriEnergyExt ε η) u v = ∑ i : Fin 3, hyperAngleExt ε η u i * v i := by
  rw [(hasFDerivAt_hyperTriEnergyExt h hu).fderiv]; simp [smul_eq_mul]

/-- Under `HyperTriStructCond ε η`, `hyperTriEnergyExt ε η` is $C^1$ on `hyperUDom ε`. -/
public theorem contDiffOn_hyperTriEnergyExt {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    ContDiffOn ℝ 1 (hyperTriEnergyExt ε η) (hyperUDom ε) :=
  (luo_hyperTriEnergyExt_core h).2.1

/-- Under `HyperTriStructCond ε η`, `hyperTriEnergyExt ε η` is concave on `hyperUDom ε`. -/
public theorem concaveOn_hyperTriEnergyExt {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    ConcaveOn ℝ (hyperUDom ε) (hyperTriEnergyExt ε η) :=
  (luo_hyperTriEnergyExt_core h).1

/-- Monotonicity of the negated extended hyperbolic angle map on `hyperUDom ε`:
$\sum_i (\widetilde{\theta}_i(v) - \widetilde{\theta}_i(u))(v_i - u_i) \le 0$. -/
public theorem hyperAngleExt_inner_sub_nonpos {ε η u v : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) (hv : HyperParamValid ε v) :
    ∑ i : Fin 3, (hyperAngleExt ε η v i - hyperAngleExt ε η u i) * (v i - u i) ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ hyperTriEnergyExt ε η (u + t • (v - u))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, HyperParamValid ε (u + t • (v - u)) := fun t ht ↦
    (show (1 - t) • u + t • v = u + t • (v - u) by module) ▸
      (convex_hyperUDom ε) hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g
      (∑ i : Fin 3, hyperAngleExt ε η (u + t • (v - u)) i * (v i - u i)) t := fun t ht ↦ by
    have hcomp := (hasFDerivAt_hyperTriEnergyExt h (hseg t ht)).comp_hasDerivAt t
      ((((hasDerivAt_id' t).smul_const (v - u)).const_add u).congr_deriv (one_smul _ _))
    exact hcomp.congr_deriv (by simp [smul_eq_mul])
  have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g :=
    ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    have hpt : u + (a * s₁ + b * s₂) • (v - u) =
        a • (u + s₁ • (v - u)) + b • (u + s₂ • (v - u)) := by
      rw [show a • (u + s₁ • (v - u)) + b • (u + s₂ • (v - u)) =
        (a + b) • u + (a * s₁ + b * s₂) • (v - u) by module, hab, one_smul]
    simpa only [g, smul_eq_mul, hpt] using
      (concaveOn_hyperTriEnergyExt h).2 (hseg s₁ hs₁) (hseg s₂ hs₂) ha hb hab⟩
  have h1 := hg_conc.slope_le_deriv (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_lt_one (hg_hd 0 (left_mem_Icc.mpr zero_le_one)).differentiableAt
  have h2 := hg_conc.deriv_le_slope (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_lt_one (hg_hd 1 (right_mem_Icc.mpr zero_le_one)).differentiableAt
  rw [(hg_hd 0 (left_mem_Icc.mpr zero_le_one)).deriv] at h1
  rw [(hg_hd 1 (right_mem_Icc.mpr zero_le_one)).deriv] at h2
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h1 h2
  have hdiff : ∑ i : Fin 3, (hyperAngleExt ε η v i - hyperAngleExt ε η u i) * (v i - u i) =
      (∑ i : Fin 3, hyperAngleExt ε η v i * (v i - u i)) -
        ∑ i : Fin 3, hyperAngleExt ε η u i * (v i - u i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
  linarith

/-- **Strict global monotonicity from an admissible basepoint**: under `HyperTriStructCond ε η`, if
`IsHyperTriAdmissible ε η u`, `HyperParamValid ε v`, and `u ≠ v`, then
$\sum_i (\widetilde{\theta}_i(v) - \theta_i(u))(v_i - u_i) < 0$. -/
public theorem hyperAngleExt_inner_sub_neg_of_admissible {ε η u v : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : IsHyperTriAdmissible ε η u) (hv : HyperParamValid ε v)
    (hne : u ≠ v) :
    ∑ i : Fin 3, (hyperAngleExt ε η v i - hyperAngle ε η u i) * (v i - u i) < 0 := by
  let w : Fin 3 → ℝ := v - u
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨δ, hδ, hball_t⟩ := Metric.isOpen_iff.mp
    ((isOpen_hyperTriAdmissible h.1 η).preimage (by fun_prop : Continuous fun t : ℝ ↦ u + t • w))
    0 (by simpa using hu)
  let t₁ : ℝ := min (1 / 2) (δ / 2)
  have ht₁_pos : 0 < t₁ := lt_min (by positivity) (half_pos hδ)
  have ht₁_lt : t₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hadm_seg : ∀ t ∈ Icc (0 : ℝ) t₁, IsHyperTriAdmissible ε η (u + t • w) := fun t ht ↦
    hball_t (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))
  let ψ : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, hyperAngleExt ε η (u + t • w) i * w i
  have hstrict : StrictAntiOn ψ (Icc (0 : ℝ) t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
      (continuousOn_finsetSum _ fun i _ ↦ ((continuousOn_hyperAngleExt h i).comp
        (by fun_prop : Continuous fun t : ℝ ↦ u + t • w).continuousOn
        fun t ht ↦ (hadm_seg t ht).1).mul continuousOn_const) ?_
    rw [interior_Icc]; intro t ht
    have hev : ψ =ᶠ[𝓝 t] fun s : ℝ ↦ ∑ i : Fin 3, hyperAngle ε η (u + s • w) i * w i :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hyperAngleExt_of_admissible (hadm_seg s (Ioo_subset_Icc_self hs)) i]
    have hhd : HasDerivAt ψ (-dotProduct w (hyperTriJacobian ε η (u + t • w) *ᵥ w)) t :=
      (hasDerivAt_hyperAngle_line h.1 u w
        (hadm_seg t (Ioo_subset_Icc_self ht))).congr_of_eventuallyEq hev
    rw [hhd.deriv]
    simpa [star_trivial] using (hyperTriJacobian_posDef h
      (hadm_seg t (Ioo_subset_Icc_self ht))).dotProduct_mulVec_pos hw_ne
  have hlt1 : ψ t₁ < ψ 0 :=
    hstrict (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos
  have hle2 : ψ 1 ≤ ψ t₁ := by
    have hnonpos := hyperAngleExt_inner_sub_nonpos h (hadm_seg t₁ ⟨ht₁_pos.le, le_rfl⟩).1 hv
    have hdiff_pt : v - (u + t₁ • w) = (1 - t₁) • w := by simp [w]; module
    have hscale : ∑ i : Fin 3,
        (hyperAngleExt ε η v i - hyperAngleExt ε η (u + t₁ • w) i) * (v i - (u + t₁ • w) i) =
        (1 - t₁) * (ψ 1 - ψ t₁) := by
      have hcoord : ∀ i, v i - (u + t₁ • w) i = (1 - t₁) * w i := fun i ↦ by
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hdiff_pt i
      simp only [ψ, show u + (1 : ℝ) • w = v by simp [w], hcoord, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hscale] at hnonpos; nlinarith [sub_pos.mpr ht₁_lt]
  have hsub : ∑ i : Fin 3, (hyperAngleExt ε η v i - hyperAngle ε η u i) * (v i - u i) =
      ψ 1 - ψ 0 := by
    simp only [ψ, w, zero_smul, add_zero, one_smul, add_sub_cancel,
      hyperAngleExt_of_admissible hu, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
  linarith

/-- **Strict global hyperbolic triangle rigidity**: under `HyperTriStructCond ε η`, if
`IsHyperTriAdmissible ε η u`, `HyperParamValid ε v`, and `hyperAngle ε η u = hyperAngleExt ε η v`,
then `u = v`. -/
public theorem eq_of_hyperAngle_eq_hyperAngleExt {ε η u v : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : IsHyperTriAdmissible ε η u) (hv : HyperParamValid ε v)
    (heq : hyperAngle ε η u = hyperAngleExt ε η v) : u = v := by
  by_contra hne
  have hlt := hyperAngleExt_inner_sub_neg_of_admissible h hu hv hne
  simp [← heq] at hlt

/-- Unified $f$-coordinate formulation of strict global hyperbolic triangle rigidity. -/
public theorem eq_of_hyperAngle_eq_hyperAngleExtF {ε η f g : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η)
    (hf : IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a)))
    (heq : hyperAngle ε η (fun a ↦ hyperUOfF (ε a) (f a)) = hyperAngleExtF ε η g) : f = g := by
  have hueq := eq_of_hyperAngle_eq_hyperAngleExt h hf (hyperParamValid_hyperUOfF ε g) heq
  ext a; simpa [hyperFOfU_hyperUOfF (h.1 a)] using congrArg (hyperFOfU (ε a)) (congrFun hueq a)

private lemma hyperTriEnergyExt_sub_lt_grad {ε η z w : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hz : IsHyperTriAdmissible ε η z) (hw : HyperParamValid ε w) (hne : z ≠ w) :
    hyperTriEnergyExt ε η w - hyperTriEnergyExt ε η z <
      ∑ i : Fin 3, hyperAngle ε η z i * (w i - z i) := by
  let ψ : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, hyperAngleExt ε η (z + t • (w - z)) i * (w i - z i)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, HyperParamValid ε (z + t • (w - z)) := fun t ht ↦
    (show (1 - t) • z + t • w = z + t • (w - z) by module) ▸
      (convex_hyperUDom ε) hz.1 hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun i _ ↦ ((continuousOn_hyperAngleExt h i).comp
      (by fun_prop : Continuous fun t : ℝ ↦ z + t • (w - z)).continuousOn hseg).mul
      continuousOn_const
  rw [hyperTriEnergyExt_sub_eq_lineIntegral h hz.1 hw]
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ ψ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · exact le_rfl
    have hlt := hyperAngleExt_inner_sub_neg_of_admissible h hz (hseg t ht) fun hEq ↦ hne <| by
      have hsm : t • (w - z) = 0 := by simpa using congrArg (· - z) hEq.symm
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left ht_pos.ne')).symm
    have hsc : ∑ i : Fin 3,
        (hyperAngleExt ε η (z + t • (w - z)) i - hyperAngle ε η z i) *
          ((z + t • (w - z)) i - z i) = t * (ψ t - ψ 0) := by
      have hcoord : ∀ i, (z + t • (w - z)) i - z i = t * (w i - z i) := fun i ↦ by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [ψ, zero_smul, add_zero, hcoord, hyperAngleExt_of_admissible hz,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsc] at hlt; nlinarith
  have hlt1 : ψ 1 < ψ 0 := by
    have hlt := hyperAngleExt_inner_sub_neg_of_admissible h hz hw hne
    have hsc : ∑ i : Fin 3, (hyperAngleExt ε η w i - hyperAngle ε η z i) * (w i - z i) =
        ψ 1 - ψ 0 := by
      simp only [ψ, zero_smul, add_zero, one_smul, add_sub_cancel,
        hyperAngleExt_of_admissible hz, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
    linarith
  simpa [ψ, zero_smul, add_zero, hyperAngleExt_of_admissible hz,
    intervalIntegral.integral_const] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one hψ_cont
      continuousOn_const (fun t ht ↦ hle t ⟨ht.1.le, ht.2⟩) ⟨1, right_mem_Icc.mpr zero_le_one, hlt1⟩

/-- On every convex subset `S ⊆ hyperUAdm ε η`, `hyperTriEnergyExt ε η` is strictly concave. -/
public theorem strictConcaveOn_hyperTriEnergyExt_of_subset_admissible {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) {S : Set (Fin 3 → ℝ)} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ hyperUAdm ε η) :
    StrictConcaveOn ℝ S (hyperTriEnergyExt ε η) := by
  refine ⟨hS_conv, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz_adm : IsHyperTriAdmissible ε η z := hS_sub (hS_conv hx hy ha.le hb.le hab)
  have hzx_ne : z ≠ x := fun hEq ↦ hne <| by
    have hdiff : b • (y - x) = 0 := by
      calc b • (y - x) = (a + b) • x + b • (y - x) - x := by rw [hab, one_smul, add_sub_cancel_left]
        _ = z - x := by dsimp [z]; module
        _ = 0 := sub_eq_zero.mpr hEq
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hb.ne')).symm
  have hzy_ne : z ≠ y := fun hEq ↦ hne <| by
    have hdiff : a • (x - y) = 0 := by
      calc a • (x - y) = (a + b) • y + a • (x - y) - y := by rw [hab, one_smul, add_sub_cancel_left]
        _ = z - y := by dsimp [z]; module
        _ = 0 := sub_eq_zero.mpr hEq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ha.ne')
  have hint_x := hyperTriEnergyExt_sub_lt_grad h hz_adm (hS_sub hx).1 hzx_ne
  have hint_y := hyperTriEnergyExt_sub_lt_grad h hz_adm (hS_sub hy).1 hzy_ne
  have hcomb : a * (∑ i : Fin 3, hyperAngle ε η z i * (x i - z i)) +
      b * (∑ i : Fin 3, hyperAngle ε η z i * (y i - z i)) = 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzi : z i = a * x i + b * y i := by simp [z, smul_eq_mul]
    have hlin : a * (x i - z i) + b * (y i - z i) = 0 := by
      rw [hzi]; calc a * (x i - (a * x i + b * y i)) + b * (y i - (a * x i + b * y i))
          = (1 - (a + b)) * (a * x i + b * y i) := by ring
        _ = 0 := by rw [hab, sub_self, zero_mul]
    rw [show a * (hyperAngle ε η z i * (x i - z i)) + b * (hyperAngle ε η z i * (y i - z i)) =
      hyperAngle ε η z i * (a * (x i - z i) + b * (y i - z i)) by ring, hlin, mul_zero]
  have hax : a * hyperTriEnergyExt ε η x - a * hyperTriEnergyExt ε η z <
      a * ∑ i : Fin 3, hyperAngle ε η z i * (x i - z i) := by
    nlinarith [mul_lt_mul_of_pos_left hint_x ha]
  have hby : b * hyperTriEnergyExt ε η y - b * hyperTriEnergyExt ε η z <
      b * ∑ i : Fin 3, hyperAngle ε η z i * (y i - z i) := by
    nlinarith [mul_lt_mul_of_pos_left hint_y hb]
  have hsum_ab : (a + b) * hyperTriEnergyExt ε η z = hyperTriEnergyExt ε η z := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- Non-Lipschitz boundary behavior: near any boundary point
`u₀ ∈ frontier (hyperDegenRegion ε η i) ∩ hyperUDom ε`, `u ↦ hyperAngleExt ε η u i` is not
Lipschitz on any open ball `Metric.ball u₀ r` (`0 < r`). -/
public theorem not_lipschitzOnWith_hyperAngleExt {ε η u₀ : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu₀ : HyperParamValid ε u₀) {i : Fin 3}
    (hfr : u₀ ∈ frontier (hyperDegenRegion ε η i)) {r : ℝ} (hr : 0 < r) (K : NNReal) :
    ¬ LipschitzOnWith K (fun u ↦ hyperAngleExt ε η u i) (Metric.ball u₀ r) := by
  intro hLip
  have hne := nhdsWithin_hyperTriAdmissible_neBot_of_frontier h hu₀ hfr
  have hball : ∀ᶠ u in 𝓝[{u | IsHyperTriAdmissible ε η u}] u₀, u ∈ Metric.ball u₀ r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds u₀ hr)
  have hbig : ∀ᶠ u in 𝓝[{u | IsHyperTriAdmissible ε η u}] u₀,
      (K : ℝ) + 1 ≤ hyperTriJacobian ε η u i i :=
    (tendsto_hyperTriJacobian_diag_atTop_of_frontier h hu₀ hfr).eventually (eventually_ge_atTop _)
  obtain ⟨u, hu_ball, hu_big, hu_adm⟩ := (hball.and (hbig.and eventually_mem_nhdsWithin)).exists
  let ei : Fin 3 → ℝ := Pi.single i 1
  have hei_norm : ‖ei‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    by_cases hj : j = i <;> simp [ei, hj]
  let g : ℝ → ℝ := fun t ↦ hyperAngleExt ε η (u + t • ei) i
  have hu0 : IsHyperTriAdmissible ε η (u + (0 : ℝ) • ei) := by simpa using hu_adm
  have hev_adm : (fun s : ℝ ↦ ∑ j : Fin 3, hyperAngle ε η (u + s • ei) j * ei j) =ᶠ[𝓝 (0 : ℝ)]
      g := by
    filter_upwards [((isOpen_hyperTriAdmissible h.1 η).preimage
      (by fun_prop : Continuous fun t : ℝ ↦ u + t • ei)).mem_nhds hu0] with t ht
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [ei, hji])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
    simp [g, ei, hyperAngleExt_of_admissible ht]
  have hgd : HasDerivAt g (-hyperTriJacobian ε η u i i) 0 := by
    refine ((hasDerivAt_hyperAngle_line h.1 u ei hu0).congr_of_eventuallyEq
      hev_adm.symm).congr_deriv ?_
    rw [zero_smul, add_zero, neg_inj, dotProduct]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [ei, hji])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
    simp only [ei, Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
    simp
  have hs : {t : ℝ | u + t • ei ∈ Metric.ball u₀ r} ∈ 𝓝 (0 : ℝ) :=
    (Metric.isOpen_ball.preimage (by fun_prop)).mem_nhds (by simpa using hu_ball)
  have hg_lip : LipschitzOnWith K g {t : ℝ | u + t • ei ∈ Metric.ball u₀ r} :=
    LipschitzOnWith.of_dist_le_mul fun s hs_m t ht_m ↦
      (hLip.dist_le_mul (x := u + s • ei) (y := u + t • ei) hs_m ht_m).trans
        (mul_le_mul_of_nonneg_left
          (by rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← dist_eq_norm]
              exact mul_le_of_le_one_right dist_nonneg hei_norm) K.coe_nonneg)
  have hleK := norm_deriv_le_of_lipschitzOn hs hg_lip
  rw [hgd.deriv, norm_neg, Real.norm_eq_abs] at hleK
  linarith [le_abs_self (hyperTriJacobian ε η u i i)]

/-! ### Special Cases and Sharpness Examples -/

/-- For tangential hyperbolic circle packings ($\varepsilon \equiv 1, \eta \equiv 1$),
`hyperTriEnergyExt` is globally strictly concave on `hyperUDom`. -/
public theorem strictConcaveOn_hyperTriEnergyExt_tangential :
    StrictConcaveOn ℝ (hyperUDom (fun _ ↦ 1)) (hyperTriEnergyExt (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hcond : HyperTriStructCond (fun _ ↦ 1) (fun _ ↦ 1) :=
    ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  refine strictConcaveOn_hyperTriEnergyExt_of_subset_admissible hcond (convex_hyperUDom _) ?_
  intro u hu; rw [mem_hyperUAdm_iff]; by_contra hnot
  obtain ⟨q, hq, _⟩ := exists_mem_hyperDegenRegion_of_not_admissible hcond hu hnot
  rw [mem_hyperDegenIdx, hyperDegenCoeff_def] at hq; norm_num at hq

/-- For hyperbolic vertex scaling ($\varepsilon \equiv 0, \eta \equiv 1$), `hyperTriEnergyExt` is
concave on `hyperUDom`, but not strictly concave on `hyperUDom`. -/
public theorem not_strictConcaveOn_hyperTriEnergyExt_vertexScaling :
    ¬ StrictConcaveOn ℝ (hyperUDom (fun _ ↦ 0)) (hyperTriEnergyExt (fun _ ↦ 0) (fun _ ↦ 1)) := by
  intro hsc
  have hcond : HyperTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have hcoeff : 0 < hyperDegenCoeff (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
    rw [hyperDegenCoeff_def]; norm_num
  let c : ℝ := hyperDegenThreshU (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0
  let x : Fin 3 → ℝ := ![0, 0, c - 2]; let y : Fin 3 → ℝ := ![0, 0, c]
  have hx_dom : x ∈ hyperUDom (fun _ ↦ 0) := fun _ h1 ↦ absurd h1 zero_ne_one
  have hy_dom : y ∈ hyperUDom (fun _ ↦ 0) := fun _ h1 ↦ absurd h1 zero_ne_one
  have hxy_ne : x ≠ y := fun hEq ↦ by have := congrFun hEq 2; simp [x, y] at this
  have hlt := hsc.2 hx_dom hy_dom hxy_ne (by positivity : (0 : ℝ) < 1 / 2)
    (by positivity : (0 : ℝ) < 1 / 2) (by ring)
  set m : Fin 3 → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hseg_V : ∀ (a b : Fin 3 → ℝ), (a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≤ c) →
      (b 0 = 0 ∧ b 1 = 0 ∧ b 2 ≤ c) →
      hyperTriEnergyExt (fun _ ↦ 0) (fun _ ↦ 1) b -
        hyperTriEnergyExt (fun _ ↦ 0) (fun _ ↦ 1) a = Real.pi * (b 2 - a 2) := fun a b ha hb ↦ by
    rw [hyperTriEnergyExt_sub_eq_lineIntegral hcond (fun _ h1 ↦ absurd h1 zero_ne_one)
      (fun _ h1 ↦ absurd h1 zero_ne_one)]
    have hint : ∀ t ∈ uIcc (0 : ℝ) 1,
        (∑ i : Fin 3, hyperAngleExt (fun _ ↦ 0) (fun _ ↦ 1) (a + t • (b - a)) i *
          (b i - a i)) = Real.pi * (b 2 - a 2) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : a + t • (b - a) ∈ hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
        rw [mem_hyperDegenRegion_iff_thresh hcond hcoeff]
        refine ⟨fun _ h1 ↦ absurd h1 zero_ne_one, ?_⟩
        simp only [triNext_two, triPrev_two, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, ha.1, hb.1, ha.2.1, hb.2.1, sub_self, mul_zero, add_zero]
        change a 2 + t * (b 2 - a 2) ≤ hyperDegenThreshU (fun _ ↦ 0) (fun _ ↦ 1) 2 0 0
        nlinarith [ha.2.2, hb.2.2, ht.1, ht.2]
      rw [Finset.sum_eq_single 2
        (fun i _ hi2 ↦ by rw [hyperAngleExt_of_mem_degenRegion_of_ne hcond hmem hi2, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ 2) hnot), hyperAngleExt_of_mem_degenRegion hmem]
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const]; simp
  have hm_coords : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = c - 1 :=
    ⟨by simp [m, x, y], by simp [m, x, y], by simp [m, x, y]; ring⟩
  have h1 := hseg_V x m ⟨rfl, rfl, by simp [x]⟩ ⟨hm_coords.1, hm_coords.2.1, by linarith⟩
  have h2 := hseg_V x y ⟨rfl, rfl, by simp [x]⟩ ⟨rfl, rfl, by simp [y]⟩
  rw [hm_coords.2.2] at h1; simp only [x, y, Matrix.cons_val] at h1 h2
  simp only [smul_eq_mul] at hlt; linarith

end DiscreteConformal
