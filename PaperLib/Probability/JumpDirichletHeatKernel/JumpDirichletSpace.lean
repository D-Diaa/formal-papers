module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TentMollifier
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Jump Dirichlet Spaces

standard Lean axioms Hilbert-space construction of the killed $L^2_0(D)$ subspace and closed
Dirichlet energy
space $V_D \subseteq L^2(\mathbb{R}^d) \times_2 L^2(\mu_J)$ associated with an admissible
Euclidean jump kernel $(\beta, \alpha, \psi, \kappa)$ and any open set $D \subseteq \mathbb{R}^d$,
together with closability, core density, normal contraction invariance,
and $(u_1 - u_2)_+ \in V_{D_1}$.

## Main declarations

* `ProbabilityTheory.dirichletL2Submodule`: closed subspace $L^2_0(D) \subseteq L^2(\mathbb{R}^d)$
  of functions vanishing a.e. outside $D$.
* `ProbabilityTheory.jumpProdMeasure`, `ProbabilityTheory.jumpEnergySpace`,
  `ProbabilityTheory.dirichletFormSpace`: jump measure
  $d\mu_J = \frac{1}{2} J(x, y)\,dx\,dy$, energy Hilbert space, and closed form space $V_D$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Killed $L^2_0(D)$ Hilbert Subspace -/

section DirichletL2

variable (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))

/-- Closed $L^2(\mathbb{R}^d)$ submodule of functions vanishing a.e. outside $D$. -/
def dirichletL2Submodule :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  carrier := {u | ∀ᵐ x, x ∉ D → u x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx _
    exact hx
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x hxu hxv hxadd hxD
    rw [hxadd, Pi.add_apply, hxu hxD, hxv hxD, add_zero]
  smul_mem' c {u} hu := by
    filter_upwards [hu, Lp.coeFn_smul c u] with x hxu hxsmul hxD
    rw [hxsmul, Pi.smul_apply, smul_eq_mul, hxu hxD, mul_zero]

@[simp]
lemma mem_dirichletL2Submodule_iff {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    u ∈ dirichletL2Submodule d D ↔ ∀ᵐ x, x ∉ D → u x = 0 := Iff.rfl

lemma isClosed_dirichletL2Submodule :
    IsClosed (dirichletL2Submodule d D :
      Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  refine isSeqClosed_iff_isClosed.mp fun u_seq u hu_seq hlim ↦ ?_
  rw [SetLike.mem_coe, mem_dirichletL2Submodule_iff]
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmem : ∀ n, ∀ᵐ x, x ∉ D → u_seq (φ n) x = 0 := fun n ↦ hu_seq (φ n)
  filter_upwards [countable_iInter_mem.mpr hmem, hφ] with x hx hφx hxD
  exact tendsto_nhds_unique hφx (by
    have h0 : (fun n ↦ u_seq (φ n) x) = fun _ ↦ 0 :=
      funext fun n ↦ Set.mem_iInter.mp hx n hxD
    rw [h0]; exact tendsto_const_nhds)

instance instCompleteSpaceDirichletL2Submodule :
    CompleteSpace ↥(dirichletL2Submodule d D) :=
  (isClosed_dirichletL2Submodule d D).completeSpace_coe

lemma dirichletL2_inner_eq (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪u, v⟫ = ∫ x, u x * v x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

lemma dirichletL2_norm_sq_eq (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dirichletL2_inner_eq]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [sq])

/-- Orthogonal projection of an $L^2(\mathbb{R}^d)$ function onto `dirichletL2Submodule d D`
via indicator restriction when $D$ is measurable. -/
noncomputable def restrictDirichletL2 {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ↥(dirichletL2Submodule d D) :=
  ⟨((Lp.memLp u).indicator hD.nullMeasurableSet).toLp (D.indicator u), by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp u).indicator hD.nullMeasurableSet)] with x hx hxD
    rw [hx, Set.indicator_of_notMem hxD]⟩

lemma restrictDirichletL2_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((restrictDirichletL2 hD u).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      D.indicator u :=
  MemLp.coeFn_toLp ((Lp.memLp u).indicator hD.nullMeasurableSet)

lemma restrictDirichletL2_norm_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖restrictDirichletL2 hD u‖ ≤ ‖u‖ := by
  change ‖(restrictDirichletL2 hD u).1‖ ≤ ‖u‖
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [dirichletL2_norm_sq_eq, dirichletL2_norm_sq_eq]
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hr_sq : Integrable (fun x ↦ ((restrictDirichletL2 hD u).1 x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (restrictDirichletL2 hD u).1)).mp
      (Lp.memLp _)
  refine integral_mono_ae hr_sq hu_sq ?_
  filter_upwards [restrictDirichletL2_ae hD u] with x hx
  rw [hx]; by_cases h : x ∈ D <;> simp [h, sq_nonneg]

lemma inner_restrictDirichletL2 {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (v : ↥(dirichletL2Submodule d D)) :
    ⟪v, restrictDirichletL2 hD f⟫ = ⟪v.1, f⟫ := by
  change ⟪v.1, (restrictDirichletL2 hD f).1⟫ = ⟪v.1, f⟫
  rw [dirichletL2_inner_eq, dirichletL2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [v.2, restrictDirichletL2_ae hD f] with x hxv hxf
  rw [hxf]
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hxv hx]

lemma dirichletL2_mono_domain {d : ℕ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : D₁ ⊆ D₂) : dirichletL2Submodule d D₁ ≤ dirichletL2Submodule d D₂ := by
  intro u hu
  rw [mem_dirichletL2Submodule_iff] at hu ⊢
  filter_upwards [hu] with x hx hx2
  exact hx (fun hx1 ↦ hx2 (hsub hx1))

end DirichletL2

/-! ### 2. Energy Space $V_D$, Closability, Density, and Contraction Stability -/

section DirichletFormSpace

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Symmetric jump measure $d\mu_J = \frac{1}{2} J(x, y)\,dx\,dy$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def jumpProdMeasure (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (volume.prod volume).withDensity
    (fun q ↦ ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))

lemma jumpProdMeasure_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpProdMeasure β α ψ κ =
      (volume.prod volume).withDensity
        (fun q ↦ ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)) := rfl

lemma jumpProdMeasure_absolutelyContinuous (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpProdMeasure β α ψ κ ≪ volume.prod volume :=
  withDensity_absolutelyContinuous _ _

/-- Product Hilbert space $L^2(\mathbb{R}^d) \times_2 L^2(\mu_J)$ equipped with the
$\mathcal{E}_1$-norm $\|u\|_2^2 + \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, u)$. -/
abbrev jumpEnergySpace (d : ℕ) (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :=
  WithLp 2 (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ×
    Lp ℝ 2 (jumpProdMeasure β α ψ κ))

lemma memLp_jumpProdMeasure_of_mem_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2)
      2 (jumpProdMeasure β α ψ κ) ∧
    ∫ q, (u q.1 - u q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hw_meas : Measurable w :=
    measurable_const.mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦
    mul_nonneg (by norm_num)
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
        q.1 q.2)
  have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * w q) (volume.prod volume) := by
    have h1 := integrableOn_univ.mp (Set.univ_prod_univ ▸ hu.2)
    have hrew : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * w q) =
        fun q ↦ (1 / 2 : ℝ) *
          ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
      ext q; dsimp only [w]; ring
    rw [hrew]; exact h1.const_mul _
  have hdiff_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 - u q.2) :=
    (hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)
  have hint_J : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2) (jumpProdMeasure β α ψ κ) := by
    rw [jumpProdMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      (show AEMeasurable (fun q ↦ ENNReal.ofReal
          ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) from hw_meas.aemeasurable.ennreal_ofReal)]
    · refine hint_prod.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [show (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 = w q from rfl,
        ENNReal.toReal_ofReal (hw_nn q), smul_eq_mul, mul_comm]
    · exact ae_of_all _ fun q ↦ ENNReal.ofReal_lt_top
  have hint_eq : ∫ q, (u q.1 - u q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
    rw [jumpProdMeasure_def,
      integral_withDensity_eq_integral_toReal_smul₀
        (show AEMeasurable (fun q ↦ ENNReal.ofReal
            ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))
          (volume.prod volume) from hw_meas.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun q ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ q,
          (ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)).toReal •
            (u q.1 - u q.2) ^ 2 ∂(volume.prod volume) =
        ∫ q, (1 / 2 : ℝ) * ((u q.1 - u q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [show (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 = w q from rfl,
        ENNReal.toReal_ofReal (hw_nn q), smul_eq_mul]
      dsimp only [w]; ring
    rw [hcongr, integral_const_mul,
      nonlocalEuclideanDirichletForm_self_eq_integral_prod hu, Set.univ_prod_univ,
      setIntegral_univ]
  exact ⟨(memLp_two_iff_integrable_sq hdiff_m.aestronglyMeasurable).mpr hint_J, hint_eq⟩

/-- Embed a function $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ into
`jumpEnergySpace`. -/
noncomputable def toJumpEnergySpace (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_mem : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    jumpEnergySpace d β α ψ κ :=
  WithLp.toLp 2 (hu_mem.toLp u,
    (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
      (fun q ↦ u q.1 - u q.2))

lemma toJumpEnergySpace_norm_sq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_mem : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    ‖toJumpEnergySpace hadm hu_mem hu_dom‖ ^ 2 =
      (∫ x, (u x) ^ 2) +
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  dsimp only [toJumpEnergySpace]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖hu_mem.toLp u‖ ^ 2 = ∫ x, (u x) ^ 2 := by
    rw [dirichletL2_norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hu_mem] with x hx; rw [hx]
  have h2 : ‖(memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2)‖ ^ 2 =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ q, ⟪((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2)) q,
        ((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2)) q⟫
        ∂(jumpProdMeasure β α ψ κ) =
        ∫ q, (u q.1 - u q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp
        (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1] with q hq
      simp only [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [heq, (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).2]
  exact congrArg₂ (· + ·) h1 h2

lemma toJumpEnergySpace_inner (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : MemLp u 2 volume) (hv_mem : MemLp v 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    ⟪toJumpEnergySpace hadm hu_mem hu_dom, toJumpEnergySpace hadm hv_mem hv_dom⟫ =
      (∫ x, u x * v x) +
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v := by
  dsimp only [toJumpEnergySpace]
  rw [WithLp.prod_inner_apply]
  have h1 : ⟪hu_mem.toLp u, hv_mem.toLp v⟫ = ∫ x, u x * v x := by
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hu_mem, MemLp.coeFn_toLp hv_mem] with x hxu hxv
    rw [hxu, hxv]
  have h2 : ⟪(memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2),
      (memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.1 - v q.2)⟫ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v := by
    rw [L2.inner_def]
    have hrew : ∫ q, ⟪((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.1 - u q.2)) q,
        ((memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1.toLp
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.1 - v q.2)) q⟫
        ∂(jumpProdMeasure β α ψ κ) =
        ∫ q, (u q.1 - u q.2) * (v q.1 - v q.2) ∂(jumpProdMeasure β α ψ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1,
        MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1] with q hqu hqv
      simp [hqu, hqv, mul_comm]
    rw [hrew, jumpProdMeasure_def]
    let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2
    have hw_meas : Measurable w :=
      measurable_const.mul
        (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff)
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (show AEMeasurable (fun q ↦ ENNReal.ofReal
          ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2))
        (volume.prod volume) from hw_meas.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun q ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ q,
          (ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)).toReal •
            ((u q.1 - u q.2) * (v q.1 - v q.2)) ∂(volume.prod volume) =
        ∫ q, (1 / 2 : ℝ) * ((u q.1 - u q.2) * (v q.1 - v q.2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have hwnn : 0 ≤ w q := mul_nonneg (by norm_num)
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
          q.1 q.2)
      dsimp only
      rw [show (1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2 = w q from rfl,
        ENNReal.toReal_ofReal hwnn, smul_eq_mul]
      dsimp only [w]; ring
    rw [hcongr, integral_const_mul,
      nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hu_dom hv_dom, Set.univ_prod_univ, setIntegral_univ]
  exact congrArg₂ (· + ·) h1 h2

lemma toJumpEnergySpace_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : MemLp u 2 volume) (hv_mem : MemLp v 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (huv_mem : MemLp (u + v) 2 volume)
    (huv_dom : u + v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    toJumpEnergySpace hadm hu_mem hu_dom + toJumpEnergySpace hadm hv_mem hv_dom =
      toJumpEnergySpace hadm huv_mem huv_dom := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · apply Lp.ext
    simp only [toJumpEnergySpace, WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add]
    filter_upwards [Lp.coeFn_add (hu_mem.toLp u) (hv_mem.toLp v), MemLp.coeFn_toLp hu_mem,
      MemLp.coeFn_toLp hv_mem, MemLp.coeFn_toLp huv_mem] with x hadd h1 h2 h12
    rw [hadd, Pi.add_apply, h1, h2, h12, Pi.add_apply]
  · apply Lp.ext
    simp only [toJumpEnergySpace, WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.snd_add]
    filter_upwards [Lp.coeFn_add
        ((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp (fun q ↦ u q.1 - u q.2))
        ((memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1.toLp (fun q ↦ v q.1 - v q.2)),
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1,
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1,
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm huv_dom).1] with q hadd h1 h2 h12
    rw [hadd, Pi.add_apply, h1, h2, h12]; dsimp only [Pi.add_apply]; ring

lemma toJumpEnergySpace_smul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hcu_mem : MemLp (c • u) 2 volume)
    (hcu_dom : c • u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    c • toJumpEnergySpace hadm hu_mem hu_dom =
      toJumpEnergySpace hadm hcu_mem hcu_dom := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · apply Lp.ext
    simp only [toJumpEnergySpace, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_fst]
    filter_upwards [Lp.coeFn_smul c (hu_mem.toLp u), MemLp.coeFn_toLp hu_mem,
      MemLp.coeFn_toLp hcu_mem] with x hsmul h1 h2
    rw [hsmul, Pi.smul_apply, smul_eq_mul, h1, h2, Pi.smul_apply, smul_eq_mul]
  · apply Lp.ext
    simp only [toJumpEnergySpace, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_snd]
    filter_upwards [Lp.coeFn_smul c
        ((memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp (fun q ↦ u q.1 - u q.2)),
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1,
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hcu_dom).1] with q hsmul h1 h2
    rw [hsmul, Pi.smul_apply, smul_eq_mul, h1, h2]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Pre-Dirichlet core submodule of compactly supported Lipschitz functions supported in $D$. -/
noncomputable def dirichletCoreSpace (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (jumpEnergySpace d β α ψ κ) where
  carrier := {z | ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u),
    tsupport u ⊆ D ∧
    z = toJumpEnergySpace hadm
      (hu_lip.continuous.memLp_of_hasCompactSupport hu_supp)
      (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hu_supp hu_lip)}
  zero_mem' := by
    have h1 : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hm : MemLp f 2 volume),
        (∀ x, f x = 0) → (hm.toLp f : Lp ℝ 2 volume) = 0 := fun f hm hf ↦ by
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        hm.coeFn_toLp] with x hz hx
      rw [hx, hf x, hz, Pi.zero_apply]
    have h2 : ∀ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
        (hm : MemLp f 2 (jumpProdMeasure β α ψ κ)),
        (∀ q, f q = 0) → (hm.toLp f : Lp ℝ 2 (jumpProdMeasure β α ψ κ)) = 0 :=
      fun f hm hf ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℝ 2 (jumpProdMeasure β α ψ κ),
          hm.coeFn_toLp] with q hz hx
        rw [hx, hf q, hz, Pi.zero_apply]
    refine ⟨0, 0, HasCompactSupport.zero, LipschitzWith.const 0, by simp, ?_⟩
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · dsimp only [toJumpEnergySpace]; exact (h1 _ _ fun _ ↦ rfl).symm
    · dsimp only [toJumpEnergySpace]; exact (h2 _ _ fun _ ↦ sub_self _).symm
  add_mem' := by
    rintro _ _ ⟨K₁, u, hus, hul, huD, rfl⟩ ⟨K₂, v, hvs, hvl, hvD, rfl⟩
    have huv_supp : HasCompactSupport (u + v) := hus.add hvs
    have huv_lip : LipschitzWith (K₁ + K₂) (u + v) := hul.add hvl
    refine ⟨K₁ + K₂, u + v, huv_supp, huv_lip,
      (tsupport_add u v).trans (union_subset huD hvD), ?_⟩
    exact toJumpEnergySpace_add hadm _ _ _ _ _ _
  smul_mem' c := by
    rintro _ ⟨K, u, hus, hul, huD, rfl⟩
    have hcu_supp : HasCompactSupport (c • u) := hus.smul_left
    have hcu_lip : LipschitzWith (‖c‖₊ * K) (c • u) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [Real.dist_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hul.dist_le_mul x y) (abs_nonneg c)
    refine ⟨‖c‖₊ * K, c • u, hcu_supp, hcu_lip,
      (tsupport_smul_subset_right (fun _ ↦ c) u).trans huD, ?_⟩
    exact toJumpEnergySpace_smul hadm c _ _ _ _

/-- Closed Dirichlet energy domain $V_D \subseteq L^2(\mathbb{R}^d) \times_2 L^2(\mu_J)$. -/
noncomputable def dirichletFormSpace (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (jumpEnergySpace d β α ψ κ) :=
  (dirichletCoreSpace hadm D).topologicalClosure

lemma mem_dirichletFormSpace_iff_mem_closure (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {z : jumpEnergySpace d β α ψ κ} :
    z ∈ dirichletFormSpace hadm D ↔
      z ∈ closure (dirichletCoreSpace hadm D : Set (jumpEnergySpace d β α ψ κ)) := by
  rfl

instance instCompleteSpaceDirichletFormSpace (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : CompleteSpace ↥(dirichletFormSpace hadm D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma dirichletFormSpace_mono_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : D₁ ⊆ D₂) :
    dirichletFormSpace hadm D₁ ≤ dirichletFormSpace hadm D₂ := by
  refine Submodule.topologicalClosure_mono ?_
  intro z hz
  obtain ⟨K, u, hus, hul, huD, rfl⟩ := hz
  exact ⟨K, u, hus, hul, huD.trans hsub, rfl⟩

/-- First-coordinate projection of `z : dirichletFormSpace hadm D` lands in
`dirichletL2Submodule d D`. -/
lemma fst_mem_dirichletL2Submodule_of_mem_dirichletFormSpace
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {z : jumpEnergySpace d β α ψ κ} (hz : z ∈ dirichletFormSpace hadm D) :
    (WithLp.ofLp z).fst ∈ dirichletL2Submodule d D := by
  have hcl : ∀ w ∈ dirichletCoreSpace hadm D,
      (WithLp.ofLp w).fst ∈ dirichletL2Submodule d D := by
    intro w hw
    obtain ⟨K, u, hus, hul, huD, rfl⟩ := hw
    rw [mem_dirichletL2Submodule_iff]
    dsimp only [toJumpEnergySpace]
    filter_upwards [MemLp.coeFn_toLp (hul.continuous.memLp_of_hasCompactSupport hus)]
      with x hx hxD
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun hmem ↦ hxD (huD hmem))
  have hcont : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
  have hsub : (dirichletFormSpace hadm D : Set (jumpEnergySpace d β α ψ κ)) ⊆
      (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).fst) ⁻¹'
        (dirichletL2Submodule d D : Set (Lp ℝ 2 volume)) := by
    rw [dirichletFormSpace, Submodule.topologicalClosure_coe]
    exact closure_minimal hcl ((isClosed_dirichletL2Submodule d D).preimage hcont)
  exact hsub hz

/-- Continuous linear first-coordinate projection $\pi_1 : V_D \to L^2_0(D)$. -/
noncomputable def dirichletFormFst (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    ↥(dirichletFormSpace hadm D) →L[ℝ] ↥(dirichletL2Submodule d D) where
  toLinearMap :=
    { toFun := fun z ↦ ⟨(WithLp.ofLp z.1).fst,
        fst_mem_dirichletL2Submodule_of_mem_dirichletFormSpace hadm z.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).comp continuous_subtype_val

@[simp]
lemma dirichletFormFst_coe (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (z : ↥(dirichletFormSpace hadm D)) :
    ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) : Lp ℝ 2 volume) =
      (WithLp.ofLp z.1).fst := rfl

lemma norm_dirichletFormFst_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (z : ↥(dirichletFormSpace hadm D)) :
    ‖dirichletFormFst hadm D z‖ ≤ ‖z‖ := by
  change ‖(WithLp.ofLp z.1).fst‖ ≤ ‖z.1‖
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(WithLp.ofLp z.1).fst‖ ^ 2 = ‖WithLp.fst z.1‖ ^ 2 := rfl
  have h2 : 0 ≤ ‖WithLp.snd z.1‖ ^ 2 := sq_nonneg _
  linarith

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α]
    {u_seq : ℕ → α} {z : α} (hd : ∀ n, dist z (u_seq n) < (n + 1 : ℝ)⁻¹) :
    Tendsto u_seq atTop (nhds z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  refine (hd n).trans_le ?_
  rw [one_div] at hN
  exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le

/-- Difference-operator identification on `dirichletFormSpace`: for any `z ∈ V_D`,
`(WithLp.ofLp z).snd q = (WithLp.ofLp z).fst q.1 - (WithLp.ofLp z).fst q.2` for $\mu_J$-a.e. $q$,
and $\pi_1 : V_D \to L^2_0(D)$ is injective (closability of the nonlocal form). -/
lemma dirichletFormSpace_snd_ae_eq_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {z : jumpEnergySpace d β α ψ κ}
    (hz : z ∈ dirichletFormSpace hadm D) :
    ∀ᵐ q ∂(jumpProdMeasure β α ψ κ),
      (WithLp.ofLp z).snd q = (WithLp.ofLp z).fst q.1 - (WithLp.ofLp z).fst q.2 := by
  have hz_cl : z ∈ closure (dirichletCoreSpace hadm D : Set (jumpEnergySpace d β α ψ κ)) := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe] at hz
    exact hz
  rw [Metric.mem_closure_iff] at hz_cl
  choose u_seq hu_mem hu_dist using fun n : ℕ ↦ hz_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  have htend := tendsto_of_dist_lt_inv_succ hu_dist
  have hcont_fst : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
  have hcont_snd : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd
  have htend1 : Tendsto (fun n ↦ (WithLp.ofLp (u_seq n)).fst) atTop
      (nhds (WithLp.ofLp z).fst) := (hcont_fst.tendsto z).comp htend
  have htend2 : Tendsto (fun n ↦ (WithLp.ofLp (u_seq n)).snd) atTop
      (nhds (WithLp.ofLp z).snd) := (hcont_snd.tendsto z).comp htend
  obtain ⟨φ, hφ_mono, hφ1⟩ := (tendstoInMeasure_of_tendsto_Lp htend1).exists_seq_tendsto_ae
  obtain ⟨ψ_idx, hψ_mono, hψ2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (htend2.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hφ_sub : ∀ᵐ x, Tendsto (fun k ↦ (WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst x) atTop
      (nhds ((WithLp.ofLp z).fst x)) := by
    filter_upwards [hφ1] with x hx; exact hx.comp hψ_mono.tendsto_atTop
  have hprod_ae1 :
      ∀ᵐ (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
        Tendsto (fun k ↦ (WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst q.1) atTop
          (nhds ((WithLp.ofLp z).fst q.1)) :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hφ_sub
  have hprod_ae2 :
      ∀ᵐ (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume),
        Tendsto (fun k ↦ (WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst q.2) atTop
          (nhds ((WithLp.ofLp z).fst q.2)) :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ae hφ_sub
  have hJ_ae1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le hprod_ae1
  have hJ_ae2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le hprod_ae2
  have hcore_ae : ∀ k, ∀ᵐ q ∂(jumpProdMeasure β α ψ κ),
      (WithLp.ofLp (u_seq (φ (ψ_idx k)))).snd q =
        (WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst q.1 -
          (WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst q.2 := fun k ↦ by
    obtain ⟨K, u, hus, hul, _, heq⟩ := hu_mem (φ (ψ_idx k))
    have hu_mem_k := hul.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hus
    have hu_dom_k := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hus hul
    have h1 : ((WithLp.ofLp (u_seq (φ (ψ_idx k)))).fst :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u := by
      rw [heq]; exact MemLp.coeFn_toLp hu_mem_k
    have hq1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae h1)
    have hq2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae h1)
    have h2 : ((WithLp.ofLp (u_seq (φ (ψ_idx k)))).snd :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u q.1 - u q.2 := by
      rw [heq]; exact MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom_k).1
    filter_upwards [hq1, hq2, h2] with q ha hb hc
    rw [hc, ha, hb]
  filter_upwards [hJ_ae1, hJ_ae2, hψ2, countable_iInter_mem.mpr hcore_ae] with q h1 h2 h3 hc
  exact tendsto_nhds_unique (h3.congr fun k ↦ Set.mem_iInter.mp hc k) (h1.sub h2)

lemma dirichletFormFst_injective (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Function.Injective (dirichletFormFst hadm D) := by
  intro z₁ z₂ heq
  apply Subtype.ext
  have hdiff : z₁.1 - z₂.1 ∈ dirichletFormSpace hadm D := Submodule.sub_mem _ z₁.2 z₂.2
  have hfst_zero : (WithLp.ofLp (z₁.1 - z₂.1)).fst = 0 := by
    have h := congr_arg Subtype.val heq
    simp only [dirichletFormFst_coe] at h
    change (WithLp.ofLp z₁.1).fst - (WithLp.ofLp z₂.1).fst = 0
    exact sub_eq_zero.mpr h
  have hfst_ae :
      ((WithLp.ofLp (z₁.1 - z₂.1)).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [hfst_zero]; exact Lp.coeFn_zero ℝ 2 volume
  have hJ1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hfst_ae)
  have hJ2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hfst_ae)
  have hsnd_zero : (WithLp.ofLp (z₁.1 - z₂.1)).snd = 0 := by
    apply Lp.ext
    filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm hdiff, hJ1, hJ2,
      Lp.coeFn_zero ℝ 2 (jumpProdMeasure β α ψ κ)] with q hq h1 h2 hz
    rw [hq, h1, h2, hz]; norm_num
  have hz_diff : z₁.1 - z₂.1 = 0 :=
    WithLp.ofLp_injective 2 (Prod.ext hfst_zero hsnd_zero)
  exact sub_eq_zero.mp hz_diff

/-- Density of `π₁(V_D)` in $L^2_0(D)$ for every open set $D \subseteq \mathbb{R}^d$. -/
lemma denseRange_dirichletFormFst (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    DenseRange (dirichletFormFst hadm D) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  change ∃ z : ↥(dirichletFormSpace hadm D), dist (f : Lp ℝ 2 volume)
    (WithLp.ofLp z.1).fst < ε
  have hf_mem : MemLp (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := Lp.memLp f.1
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ) |
      Dᶜ = ∅ ∨ (n + 1 : ℝ)⁻¹ < Metric.infDist x Dᶜ}
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦ by
    dsimp only [U]
    by_cases hDc : Dᶜ = ∅
    · simp only [hDc, true_or, Set.sep_true]
      exact (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
        (ε := (n + 1 : ℝ))).measurableSet
    · simp only [hDc, false_or]
      exact (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
        (ε := (n + 1 : ℝ))).measurableSet.inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt Dᶜ)).measurableSet
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ (U n).indicator f.1 x
  have hfn_lim :
      Tendsto (fun n ↦ ∫ x, ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x - fn n x) ^ 2)
        atTop (nhds 0) := by
    have hf_sq : Integrable (fun x ↦ ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f.1)).mp hf_mem
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) :=
      (integral_zero (EuclideanSpace ℝ (Fin d)) ℝ).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
      (fun n ↦ (((Lp.aestronglyMeasurable f.1).sub
        ((Lp.aestronglyMeasurable f.1).indicator (hU_meas n))).pow 2))
      hf_sq (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ U n <;> simp [fn, hx, sq_nonneg]
    · filter_upwards [f.2] with x hx
      by_cases hxD : x ∈ D
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD x hxD
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
        obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hδ
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
        have hxU : x ∈ U n := by
          refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hN₁.trans_le (by
            exact_mod_cast le_trans (le_max_left N₁ N₂) (Nat.le_succ_of_le hn)), ?_⟩
          by_cases hDc : Dᶜ = ∅
          · exact Or.inl hDc
          · right
            have hne : Dᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hDc
            have hle : δ ≤ Metric.infDist x Dᶜ :=
              (Metric.le_infDist hne).mpr fun y hy ↦ by
                by_contra hlt
                exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using not_le.mp hlt))
            refine lt_of_lt_of_le ?_ hle
            rw [one_div] at hN₂
            have hle_n : (N₂ + 1 : ℝ) ≤ (n + 1 : ℝ) := by
              exact_mod_cast Nat.succ_le_succ (le_trans (le_max_right N₁ N₂) hn)
            exact lt_of_le_of_lt (inv_anti₀ (by positivity) hle_n) hN₂
        simp [fn, hxU]
      · have h0 := hx hxD
        have hpt : ∀ n,
            ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x - fn n x) ^ 2 = 0 := fun n ↦ by
          by_cases h : x ∈ U n <;> simp [fn, h, h0]
        simp [hpt]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfn_lim) ((ε / 2) ^ 2) (by positivity)
  have hN_err :
      ∫ x, ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x - fn N x) ^ 2 < (ε / 2) ^ 2 := by
    have h0 := hN N le_rfl
    have hnn : 0 ≤ ∫ x, ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x - fn N x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
  have hfn_mem : MemLp (fn N) 2 volume := hf_mem.indicator (hU_meas N).nullMeasurableSet
  have hfn_int : Integrable (fn N) volume := by
    have hsub : U N ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ) :=
      fun x hx ↦ hx.1
    have hfin : volume (U N) < ⊤ :=
      (measure_mono hsub).trans_lt Metric.isBounded_ball.measure_lt_top
    have hind : MemLp ((U N).indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 (hU_meas N).nullMeasurableSet (1 : ℝ) (Or.inr hfin.ne)
    refine (hind.integrable_mul hfn_mem).congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ U N <;> simp [fn, hx]
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_sq_mollify_sub hfn_mem) ((ε / 2) ^ 2) (by positivity)
  let η : ℝ := min (r / 2) ((2 * (N + 1 : ℝ))⁻¹)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (by positivity)
  have hη_err : ∫ x, (mollify η (fn N) x - fn N x) ^ 2 < (ε / 2) ^ 2 := by
    have hlt := hr hη_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hnn : 0 ≤ ∫ x, (mollify η (fn N) x - fn N x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  let g := mollify η (fn N)
  have hg_supp : HasCompactSupport g := by
    refine hasCompactSupport_mollify_of_support_subset (R := N + 1) hη_pos fun x hx ↦ ?_
    simp only [fn]; rw [Set.indicator_of_notMem]
    intro hxU; have hx1 := hxU.1; rw [Metric.mem_ball, dist_zero_right] at hx1
    exact absurd hx hx1.not_gt
  have hg_lip := lipschitzWith_mollify_of_integrable hη_pos hfn_int
  have hg_D : tsupport g ⊆ D := by
    by_cases hDc : Dᶜ = ∅
    · rw [Set.compl_empty_iff.mp hDc]; exact subset_univ _
    · have hne : Dᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hDc
      have hsub_closed :
          Function.support g ⊆ {x | (2 * (N + 1 : ℝ))⁻¹ ≤ Metric.infDist x Dᶜ} := by
        intro x hxg
        rw [Function.mem_support] at hxg
        by_contra hlt
        rw [Set.mem_ofPred_eq, not_le] at hlt
        apply hxg
        dsimp only [g]
        rw [mollify_eq_integral_sub]
        have hzero : (fun y ↦ tentMollifier d η (x - y) * fn N y) = fun _ ↦ 0 := by
          ext y
          by_cases hy : ‖x - y‖ ≥ η
          · simp [tentMollifier_eq_zero_of_le d hη_pos hy]
          · push Not at hy
            have hy_out : y ∉ U N := by
              intro hyU
              rcases hyU.2 with h0 | hdist
              · exact hDc h0
              · have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Dᶜ)
                have hη_le : η ≤ (2 * (N + 1 : ℝ))⁻¹ := min_le_right _ _
                rw [dist_comm, dist_eq_norm] at htri
                have hhalf : (N + 1 : ℝ)⁻¹ =
                    (2 * (N + 1 : ℝ))⁻¹ + (2 * (N + 1 : ℝ))⁻¹ := by field_simp; ring
                linarith
            simp [fn, hy_out]
        rw [hzero, integral_zero]
      have hclosed : IsClosed {x | (2 * (N + 1 : ℝ))⁻¹ ≤ Metric.infDist x Dᶜ} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ)
      refine (closure_minimal hsub_closed hclosed).trans fun x hx ↦ ?_
      by_contra hxD
      have h0 : Metric.infDist x Dᶜ = 0 := Metric.infDist_zero_of_mem hxD
      have hpos : (0 : ℝ) < (2 * (N + 1 : ℝ))⁻¹ := by positivity
      linarith [hx.out]
  let hg_mem : MemLp g 2 volume := hg_lip.continuous.memLp_of_hasCompactSupport hg_supp
  let hg_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hg_supp hg_lip
  let z : ↥(dirichletFormSpace hadm D) :=
    ⟨toJumpEnergySpace hadm hg_mem hg_dom,
      Submodule.le_topologicalClosure _ ⟨_, g, hg_supp, hg_lip, hg_D, rfl⟩⟩
  refine ⟨z, ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖(f.1 : Lp ℝ 2 volume) - (WithLp.ofLp z.1).fst‖ ≤
      ‖f.1 - hfn_mem.toLp (fn N)‖ + ‖hfn_mem.toLp (fn N) - hg_mem.toLp g‖ := by
    have hrew : (f.1 : Lp ℝ 2 volume) - (WithLp.ofLp z.1).fst =
        (f.1 - hfn_mem.toLp (fn N)) + (hfn_mem.toLp (fn N) - hg_mem.toLp g) := by
      change (f.1 : Lp ℝ 2 volume) - hg_mem.toLp g = _; abel
    rw [hrew]; exact norm_add_le _ _
  have h1 : ‖f.1 - hfn_mem.toLp (fn N)‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [dirichletL2_norm_sq_eq]
    have heq : ∫ x, ((f.1 - hfn_mem.toLp (fn N)) x) ^ 2 =
        ∫ x, ((f.1 : EuclideanSpace ℝ (Fin d) → ℝ) x - fn N x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f.1 (hfn_mem.toLp (fn N)), MemLp.coeFn_toLp hfn_mem]
        with x hs hx
      rw [hs, Pi.sub_apply, hx]
    rw [heq]; exact hN_err
  have h2 : ‖hfn_mem.toLp (fn N) - hg_mem.toLp g‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [dirichletL2_norm_sq_eq]
    have heq : ∫ x, ((hfn_mem.toLp (fn N) - hg_mem.toLp g) x) ^ 2 =
        ∫ x, (g x - fn N x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hfn_mem.toLp (fn N)) (hg_mem.toLp g),
        MemLp.coeFn_toLp hfn_mem, MemLp.coeFn_toLp hg_mem] with x hs hx hy
      rw [hs, Pi.sub_apply, hx, hy]; ring
    rw [heq]; exact hη_err
  exact hnorm_le.trans_lt (by linarith)

/-- Strong $L^2(\mu_J)$ convergence under normal contractions via generalized dominated convergence
(Pratt's lemma) on a subsequence converging a.e. -/
private lemma tendsto_L2_sq_comp_of_ae_contraction {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {f_seq g_seq : ℕ → α → ℝ} {f g : α → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f_seq k) μ) (hf_m : AEStronglyMeasurable f μ)
    (hf_ae : ∀ᵐ q ∂μ, Tendsto (fun k ↦ f_seq k q) atTop (nhds (f q)))
    (hg_mem : ∀ k, MemLp (g_seq k) 2 μ) (hg_lim : MemLp g 2 μ)
    (hg_conv : Tendsto (fun k ↦ ∫ q, (g_seq k q - g q) ^ 2 ∂μ) atTop (nhds 0))
    (hdom : ∀ k, ∀ᵐ q ∂μ, |f_seq k q| ≤ |g_seq k q|)
    (hdom_lim : ∀ᵐ q ∂μ, |f q| ≤ |g q|) :
    Tendsto (fun k ↦ ∫ q, (f_seq k q - f q) ^ 2 ∂μ) atTop (nhds 0) := by
  let H : α → ℝ := fun q ↦ 2 * (|g q| + |f q|) ^ 2
  have hH_meas : AEStronglyMeasurable H μ :=
    ((continuous_abs.comp_aestronglyMeasurable hg_lim.aestronglyMeasurable |>.add
      (continuous_abs.comp_aestronglyMeasurable hf_m)).pow 2).const_mul 2
  have hH_int : Integrable H μ := by
    have hg_sq : Integrable (fun q ↦ (g q) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hg_lim.aestronglyMeasurable).mp hg_lim
    refine (hg_sq.const_mul 8).mono' hH_meas ?_
    filter_upwards [hdom_lim] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))]
    have hgf : |g q| + |f q| ≤ 2 * |g q| := by linarith
    calc 2 * (|g q| + |f q|) ^ 2 ≤ 2 * (2 * |g q|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgf 2) zero_le_two
      _ = 8 * (g q) ^ 2 := by rw [mul_pow, sq_abs]; ring
  let min_seq : ℕ → α → ℝ := fun k q ↦ min ((f_seq k q - f q) ^ 2) (H q)
  have hmin_tendsto : Tendsto (fun k ↦ ∫ q, min_seq k q ∂μ) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := (integral_zero α ℝ).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence H
      (fun k ↦ (((hf_meas k).sub hf_m).pow 2).inf hH_meas) hH_int
      (fun k ↦ ae_of_all _ fun q ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _)))]
      exact min_le_right _ _
    · filter_upwards [hf_ae] with q hq
      have hsq : Tendsto (fun k ↦ (f_seq k q - f q) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ (f_seq k q - f q) ^ 2) atTop (nhds ((f q - f q) ^ 2)) :=
          (hq.sub tendsto_const_nhds).pow 2
        simpa only [sub_self, zero_pow two_ne_zero] using h1
      have hmin0 : Tendsto (fun k ↦ min ((f_seq k q - f q) ^ 2) (H q)) atTop
          (nhds (min 0 (H q))) := hsq.min tendsto_const_nhds
      rwa [min_eq_left (mul_nonneg zero_le_two (sq_nonneg _))] at hmin0
  have habs_tri : ∀ (a b c d : ℝ), |a| ≤ |b| → |a - c| ≤ |b - d| + (|d| + |c|) := by
    intro a b c d hq
    calc |a - c| ≤ |a| + |c| := abs_sub _ _
      _ ≤ |b| + |c| := add_le_add hq le_rfl
      _ = |(b - d) + d| + |c| := by rw [sub_add_cancel]
      _ ≤ (|b - d| + |d|) + |c| := add_le_add (abs_add_le _ _) le_rfl
      _ = |b - d| + (|d| + |c|) := by ring
  have hpt_bound : ∀ k, ∀ᵐ q ∂μ,
      (f_seq k q - f q) ^ 2 ≤ min_seq k q + 2 * (g_seq k q - g q) ^ 2 := fun k ↦ by
    filter_upwards [hdom k] with q hq
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (habs_tri (f_seq k q) (g_seq k q) (f q) (g q) hq) 2
    rw [sq_abs] at h1
    have hsq : (f_seq k q - f q) ^ 2 ≤ 2 * (g_seq k q - g q) ^ 2 + H q := by
      dsimp only [H]
      nlinarith [sq_nonneg (|g_seq k q - g q| - (|g q| + |f q|)), sq_abs (g_seq k q - g q)]
    dsimp only [min_seq]
    rcases le_total ((f_seq k q - f q) ^ 2) (H q) with h | h
    · rw [min_eq_left h]; linarith [sq_nonneg (g_seq k q - g q)]
    · rw [min_eq_right h]; linarith
  have hcomb : Tendsto (fun k ↦ ∫ q, min_seq k q ∂μ + 2 * ∫ q, (g_seq k q - g q) ^ 2 ∂μ)
      atTop (nhds 0) := by
    simpa using hmin_tendsto.add (hg_conv.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun k ↦ ?_) hcomb
  have hf_int : Integrable (fun q ↦ (f_seq k q - f q) ^ 2) μ := by
    have hsub_m := (hf_meas k).sub hf_m
    have hg_diff_sq : Integrable (fun q ↦ (g_seq k q - g q) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hg_mem k).sub hg_lim).aestronglyMeasurable).mp
        ((hg_mem k).sub hg_lim)
    refine ((hg_diff_sq.const_mul 2).add hH_int).mono' (hsub_m.pow 2) ?_
    filter_upwards [hdom k] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (habs_tri (f_seq k q) (g_seq k q) (f q) (g q) hq) 2
    rw [sq_abs] at h1
    dsimp only [H, Pi.add_apply]
    nlinarith [sq_nonneg (|g_seq k q - g q| - (|g q| + |f q|)), sq_abs (g_seq k q - g q)]
  have hmin_int : Integrable (min_seq k) μ :=
    hH_int.mono' ((((hf_meas k).sub hf_m).pow 2).inf hH_meas)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _)))]
        exact min_le_right _ _)
  have hg_sq : Integrable (fun q ↦ 2 * (g_seq k q - g q) ^ 2) μ :=
    ((memLp_two_iff_integrable_sq ((hg_mem k).sub hg_lim).aestronglyMeasurable).mp
      ((hg_mem k).sub hg_lim)).const_mul 2
  have heq_add : ∫ q, min_seq k q + 2 * (g_seq k q - g q) ^ 2 ∂μ =
      ∫ q, min_seq k q ∂μ + 2 * ∫ q, (g_seq k q - g q) ^ 2 ∂μ := by
    rw [integral_add hmin_int hg_sq, integral_const_mul]
  exact (integral_mono_ae hf_int (hmin_int.add hg_sq) (hpt_bound k)).trans_eq heq_add

/-- Normal contractions preserve `dirichletFormSpace hadm D`. -/
theorem mem_dirichletFormSpace_normalContraction (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} {z : jumpEnergySpace d β α ψ κ}
    (hz : z ∈ dirichletFormSpace hadm D) {φ : ℝ → ℝ} (hφ : IsNormalContraction φ) :
    ∃ zφ ∈ dirichletFormSpace hadm D,
      ((WithLp.ofLp zφ).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fun x ↦ φ ((WithLp.ofLp z).fst x)) := by
  have hz_cl : z ∈ closure (dirichletCoreSpace hadm D : Set (jumpEnergySpace d β α ψ κ)) := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe] at hz; exact hz
  rw [Metric.mem_closure_iff] at hz_cl
  choose u_seq hu_mem hu_dist using fun n : ℕ ↦ hz_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  have htend := tendsto_of_dist_lt_inv_succ hu_dist
  have hcont_fst : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
  have hcont_snd : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd
  have htend1 := (hcont_fst.tendsto z).comp htend; have htend2 := (hcont_snd.tendsto z).comp htend
  obtain ⟨idx, hidx_mono, hidx⟩ :=
    (tendstoInMeasure_of_tendsto_Lp htend1).exists_seq_tendsto_ae
  have hu_ex : ∀ n, ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (hs : HasCompactSupport u) (hl : LipschitzWith K u), tsupport u ⊆ D ∧
      u_seq (idx n) = toJumpEnergySpace hadm (hl.continuous.memLp_of_hasCompactSupport hs)
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hs hl) :=
    fun n ↦ hu_mem (idx n)
  choose K_seq u_fn hu_supp hu_lip hu_D hu_eq using hu_ex
  let v_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ φ (u_fn n x)
  have hφ_prop := (isNormalContraction_iff_abs_sub_le φ).mp hφ
  have hφ_cont : Continuous φ := ((isNormalContraction_iff φ).mp hφ).2.continuous
  have hv_supp : ∀ n, HasCompactSupport (v_fn n) := fun n ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (hu_supp n).isCompact ?_
    intro x hx; rw [Function.mem_support] at hx
    exact subset_tsupport _ (fun h0 ↦ hx (by simp [v_fn, h0, hφ_prop.1]))
  have hv_lip : ∀ n, LipschitzWith (K_seq n) (v_fn n) := fun n ↦ by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [Real.dist_eq]
    exact (hφ_prop.2 (u_fn n x) (u_fn n y)).trans
      (by simpa [Real.dist_eq] using (hu_lip n).dist_le_mul x y)
  have hv_D : ∀ n, tsupport (v_fn n) ⊆ D := fun n ↦ by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans (hu_D n)
    rw [Function.mem_support] at hx
    exact subset_tsupport _ (fun h0 ↦ hx (by simp [v_fn, h0, hφ_prop.1]))
  have hv_memL2 : MemLp (fun x ↦ φ ((WithLp.ofLp z).fst x)) 2 volume := by
    have hsm : AEStronglyMeasurable (fun x ↦ φ ((WithLp.ofLp z).fst x)) volume :=
      hφ_cont.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
        |>.aestronglyMeasurable
    refine (Lp.memLp (WithLp.ofLp z).fst).of_le hsm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simpa [hφ_prop.1] using hφ_prop.2 ((WithLp.ofLp z).fst x) 0
  have hv_domJ : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ ((WithLp.ofLp z).fst q.1) - φ ((WithLp.ofLp z).fst q.2)) 2
      (jumpProdMeasure β α ψ κ) := by
    have h1 :
        AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          φ ((WithLp.ofLp z).fst q.1) - φ ((WithLp.ofLp z).fst q.2))
          (jumpProdMeasure β α ψ κ) := by
      have hqmp : QuasiMeasurePreserving id (jumpProdMeasure β α ψ κ) (volume.prod volume) :=
        { aemeasurable := aemeasurable_id
          absolutelyContinuous := by simpa using jumpProdMeasure_absolutelyContinuous β α ψ κ }
      have hm1 := (hφ_cont.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (WithLp.ofLp z).fst).aemeasurable).comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp hqmp)
      have hm2 := (hφ_cont.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (WithLp.ofLp z).fst).aemeasurable).comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp hqmp)
      exact hm1.aestronglyMeasurable.sub hm2.aestronglyMeasurable
    refine (Lp.memLp (WithLp.ofLp z).snd).of_le h1 ?_
    filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm hz] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hq]
    exact hφ_prop.2 _ _
  let zφ : jumpEnergySpace d β α ψ κ :=
    WithLp.toLp 2 (hv_memL2.toLp _, hv_domJ.toLp _)
  have hzφ_mem : zφ ∈ dirichletFormSpace hadm D := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff]
    intro ε hε
    let w_seq : ℕ → jumpEnergySpace d β α ψ κ := fun n ↦
      toJumpEnergySpace hadm ((hv_lip n).continuous.memLp_of_hasCompactSupport (hv_supp n))
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hv_supp n)
          (hv_lip n))
    have hw_core : ∀ n, w_seq n ∈ dirichletCoreSpace hadm D := fun n ↦
      ⟨K_seq n, v_fn n, hv_supp n, hv_lip n, hv_D n, rfl⟩
    have hu_ae : ∀ n, ((WithLp.ofLp (u_seq (idx n))).fst : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] u_fn n := fun n ↦ by
      rw [hu_eq n]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp ((hu_lip n).continuous.memLp_of_hasCompactSupport (hu_supp n))
    have hu_snd_ae : ∀ n, ((WithLp.ofLp (u_seq (idx n))).snd :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u_fn n q.1 - u_fn n q.2 := fun n ↦ by
      rw [hu_eq n]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
          (hu_supp n) (hu_lip n))).1
    have hidx_fn : ∀ᵐ x, Tendsto (fun n ↦ u_fn n x) atTop (nhds ((WithLp.ofLp z).fst x)) := by
      filter_upwards [hidx, countable_iInter_mem.mpr hu_ae] with x hx hae
      have heq : (fun n ↦ u_fn n x) = fun n ↦ (WithLp.ofLp (u_seq (idx n))).fst x :=
        funext fun n ↦ (Set.mem_iInter.mp hae n).symm
      rwa [heq]
    have hfst_sq_tendsto : Tendsto (fun n ↦ ∫ x, (v_fn n x - φ ((WithLp.ofLp z).fst x)) ^ 2)
        atTop (nhds 0) := by
      refine tendsto_L2_sq_comp_of_ae_contraction
        (fun n ↦ (hv_lip n).continuous.measurable.aestronglyMeasurable)
        hv_memL2.aestronglyMeasurable
        ?_ (fun n ↦ (hu_lip n).continuous.memLp_of_hasCompactSupport (hu_supp n))
        (Lp.memLp (WithLp.ofLp z).fst) ?_
        (fun n ↦ ae_of_all _ fun x ↦ by
          simpa [v_fn, hφ_prop.1] using hφ_prop.2 (u_fn n x) 0)
        (ae_of_all _ fun x ↦ by simpa [hφ_prop.1] using hφ_prop.2 ((WithLp.ofLp z).fst x) 0)
      · filter_upwards [hidx_fn] with x hx
        exact (hφ_cont.tendsto _).comp hx
      · have hnorm := (htend1.comp hidx_mono.tendsto_atTop).sub
          (tendsto_const_nhds (x := (WithLp.ofLp z).fst))
        have hsq := (hnorm.norm.pow 2)
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hsq
        refine hsq.congr fun n ↦ ?_
        rw [dirichletL2_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u_seq (idx n))).fst (WithLp.ofLp z).fst,
          hu_ae n] with x hs hae
        dsimp only [Function.comp_apply]
        rw [hs, Pi.sub_apply, hae]
    have hprod1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hidx_fn)
    have hprod2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hidx_fn)
    have hsnd_sq_tendsto : Tendsto (fun n ↦ ∫ q, ((v_fn n q.1 - v_fn n q.2) -
        (φ ((WithLp.ofLp z).fst q.1) - φ ((WithLp.ofLp z).fst q.2))) ^ 2
        ∂(jumpProdMeasure β α ψ κ)) atTop (nhds 0) := by
      refine tendsto_L2_sq_comp_of_ae_contraction
        (fun n ↦ ((hv_lip n).continuous.measurable.comp measurable_fst |>.sub
          ((hv_lip n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
        hv_domJ.aestronglyMeasurable ?_
        (fun n ↦ (memLp_jumpProdMeasure_of_mem_domain hadm
          (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hu_supp n)
            (hu_lip n))).1)
        (Lp.memLp (WithLp.ofLp z).snd) ?_
        (fun n ↦ ae_of_all _ fun q ↦ hφ_prop.2 (u_fn n q.1) (u_fn n q.2))
        ?_
      · filter_upwards [hprod1, hprod2] with q h1 h2
        exact ((hφ_cont.tendsto _).comp h1).sub ((hφ_cont.tendsto _).comp h2)
      · have hnorm := (htend2.comp hidx_mono.tendsto_atTop).sub
          (tendsto_const_nhds (x := (WithLp.ofLp z).snd))
        have hsq := (hnorm.norm.pow 2)
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hsq
        refine hsq.congr fun n ↦ ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u_seq (idx n))).snd (WithLp.ofLp z).snd,
          hu_snd_ae n] with q hs hae
        dsimp only [Function.comp_apply]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs, Pi.sub_apply, hae]
      · filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm hz] with q hq
        rw [hq]; exact hφ_prop.2 _ _
    have hnorm_lim : Tendsto (fun n ↦ ‖zφ - w_seq n‖ ^ 2) atTop (nhds 0) := by
      have hsum : Tendsto (fun n ↦
          (∫ x, (v_fn n x - φ ((WithLp.ofLp z).fst x)) ^ 2) +
          (∫ q, ((v_fn n q.1 - v_fn n q.2) -
            (φ ((WithLp.ofLp z).fst q.1) - φ ((WithLp.ofLp z).fst q.2))) ^ 2
            ∂(jumpProdMeasure β α ψ κ))) atTop (nhds 0) := by
        simpa using hfst_sq_tendsto.add hsnd_sq_tendsto
      refine hsum.congr fun n ↦ ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖(WithLp.ofLp (zφ - w_seq n)).fst‖ ^ 2 =
          ∫ x, (v_fn n x - φ ((WithLp.ofLp z).fst x)) ^ 2 := by
        rw [dirichletL2_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp zφ).fst (WithLp.ofLp (w_seq n)).fst,
          MemLp.coeFn_toLp hv_memL2, MemLp.coeFn_toLp
            ((hv_lip n).continuous.memLp_of_hasCompactSupport (hv_supp n))] with x hs ha hb
        rw [show (WithLp.ofLp (zφ - w_seq n)).fst = (WithLp.ofLp zφ).fst -
          (WithLp.ofLp (w_seq n)).fst from rfl, hs, Pi.sub_apply]
        dsimp only [zφ, w_seq, toJumpEnergySpace, WithLp.ofLp_toLp]
        rw [ha, hb]; ring
      have h2 : ‖(WithLp.ofLp (zφ - w_seq n)).snd‖ ^ 2 =
          ∫ q, ((v_fn n q.1 - v_fn n q.2) -
            (φ ((WithLp.ofLp z).fst q.1) - φ ((WithLp.ofLp z).fst q.2))) ^ 2
            ∂(jumpProdMeasure β α ψ κ) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp zφ).snd (WithLp.ofLp (w_seq n)).snd,
          MemLp.coeFn_toLp hv_domJ, MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm
            (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hv_supp n)
              (hv_lip n))).1] with q hs ha hb
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [show (WithLp.ofLp (zφ - w_seq n)).snd = (WithLp.ofLp zφ).snd -
          (WithLp.ofLp (w_seq n)).snd from rfl, hs, Pi.sub_apply]
        dsimp only [zφ, w_seq, toJumpEnergySpace, WithLp.ofLp_toLp]
        rw [ha, hb]; ring
      exact congrArg₂ (· + ·) h1.symm h2.symm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (ε ^ 2) (by positivity)
    refine ⟨w_seq N, hw_core N, ?_⟩; rw [dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hN0 := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN0
  exact ⟨zφ, hzφ_mem, MemLp.coeFn_toLp hv_memL2⟩

/-- Truncation $(u_1 - u_2)_+$ of nonnegative $u_1 \in V_{D_1}$ and $u_2 \in V_{D_2}$ belongs to
$V_{D_1}$ whenever $D_1 \subseteq D_2$. -/
theorem mem_dirichletFormSpace_posPart_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} {z₁ z₂ : jumpEnergySpace d β α ψ κ}
    (hz₁ : z₁ ∈ dirichletFormSpace hadm D₁) (hz₂ : z₂ ∈ dirichletFormSpace hadm D₂)
    (h2_nn : 0 ≤ (WithLp.ofLp z₂).fst) :
    ∃ w ∈ dirichletFormSpace hadm D₁,
      ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fun x ↦ max ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x) 0) := by
  have hz₁_cl : z₁ ∈ closure (dirichletCoreSpace hadm D₁ : Set _) := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe] at hz₁
    exact hz₁
  have hz₂_cl : z₂ ∈ closure (dirichletCoreSpace hadm D₂ : Set _) := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe] at hz₂
    exact hz₂
  rw [Metric.mem_closure_iff] at hz₁_cl hz₂_cl
  choose u₁_seq hu₁_mem hu₁_dist using
    fun n : ℕ ↦ hz₁_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  choose u₂_seq hu₂_mem hu₂_dist using
    fun n : ℕ ↦ hz₂_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  have htend1 := tendsto_of_dist_lt_inv_succ hu₁_dist
  have htend2 := tendsto_of_dist_lt_inv_succ hu₂_dist
  have hcont_fst : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).fst) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst
  have hcont_snd : Continuous (fun w : jumpEnergySpace d β α ψ κ ↦ (WithLp.ofLp w).snd) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd
  have hf1 := (hcont_fst.tendsto z₁).comp htend1; have hf2 := (hcont_fst.tendsto z₂).comp htend2
  have hs1 := (hcont_snd.tendsto z₁).comp htend1; have hs2 := (hcont_snd.tendsto z₂).comp htend2
  obtain ⟨idx₁, hidx₁_mono, hidx₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hf1).exists_seq_tendsto_ae
  obtain ⟨idx₂, hidx₂_mono, hidx₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hf2.comp hidx₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let idx : ℕ → ℕ := fun k ↦ idx₁ (idx₂ k)
  have hidx_tend : Tendsto idx atTop atTop :=
    hidx₁_mono.tendsto_atTop.comp hidx₂_mono.tendsto_atTop
  have hu₁_ex : ∀ k, ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (hs : HasCompactSupport u) (hl : LipschitzWith K u), tsupport u ⊆ D₁ ∧
      u₁_seq (idx k) = toJumpEnergySpace hadm (hl.continuous.memLp_of_hasCompactSupport hs)
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hs hl) :=
    fun k ↦ hu₁_mem (idx k)
  choose K₁ u₁_fn hu₁_supp hu₁_lip hu₁_D hu₁_eq using hu₁_ex
  have hu₂_ex : ∀ k, ∃ (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (hs : HasCompactSupport u) (hl : LipschitzWith K u), tsupport u ⊆ D₂ ∧
      u₂_seq (idx k) = toJumpEnergySpace hadm (hl.continuous.memLp_of_hasCompactSupport hs)
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hs hl) :=
    fun k ↦ hu₂_mem (idx k)
  choose K₂ u₂_fn hu₂_supp hu₂_lip hu₂_D hu₂_eq using hu₂_ex
  let v_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k x ↦ max (u₁_fn k x - max (u₂_fn k x) 0) 0
  have hv_supp : ∀ k, HasCompactSupport (v_fn k) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (hu₁_supp k).isCompact ?_
    intro x hx; rw [Function.mem_support] at hx
    exact subset_tsupport _ fun h0 ↦ hx (by
      simp only [v_fn, h0, zero_sub, max_eq_right (neg_nonpos.mpr (le_max_right _ _))])
  have hv_lip : ∀ k, LipschitzWith (K₁ k + K₂ k) (v_fn k) := fun k ↦ by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [Real.dist_eq]
    have h1 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
      (u₁_fn k x - max (u₂_fn k x) 0) (u₁_fn k y - max (u₂_fn k y) 0)
    have h2 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
      (u₂_fn k x) (u₂_fn k y)
    have hl1 := (hu₁_lip k).dist_le_mul x y
    have hl2 := (hu₂_lip k).dist_le_mul x y
    rw [Real.dist_eq] at hl1 hl2
    have htri : |u₁_fn k x - max (u₂_fn k x) 0 - (u₁_fn k y - max (u₂_fn k y) 0)| ≤
        |u₁_fn k x - u₁_fn k y| + |max (u₂_fn k x) 0 - max (u₂_fn k y) 0| := by
      have heq : u₁_fn k x - max (u₂_fn k x) 0 - (u₁_fn k y - max (u₂_fn k y) 0) =
          (u₁_fn k x - u₁_fn k y) - (max (u₂_fn k x) 0 - max (u₂_fn k y) 0) := by ring
      rw [heq]; exact abs_sub _ _
    simp only [NNReal.coe_add, add_mul]
    exact h1.trans (htri.trans (add_le_add hl1 (h2.trans hl2)))
  have hv_D : ∀ k, tsupport (v_fn k) ⊆ D₁ := fun k ↦ by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans (hu₁_D k)
    rw [Function.mem_support] at hx
    exact subset_tsupport _ fun h0 ↦ hx (by
      simp only [v_fn, h0, zero_sub, max_eq_right (neg_nonpos.mpr (le_max_right _ _))])
  let f_tgt : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ max ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x) 0
  have hf_memL2 : MemLp f_tgt 2 volume := by
    have hsm : AEStronglyMeasurable f_tgt volume :=
      (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).sup
        aestronglyMeasurable_const)
    refine ((Lp.memLp (WithLp.ofLp z₁).fst).sub (Lp.memLp (WithLp.ofLp z₂).fst)).of_le hsm
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simpa [f_tgt] using ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
      ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x) 0
  have hf_domJ : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f_tgt q.1 - f_tgt q.2) 2 (jumpProdMeasure β α ψ κ) := by
    have hqmp : QuasiMeasurePreserving id (jumpProdMeasure β α ψ κ) (volume.prod volume) :=
      { aemeasurable := aemeasurable_id
        absolutelyContinuous := by simpa using jumpProdMeasure_absolutelyContinuous β α ψ κ }
    have h1 :
        AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f_tgt q.1 - f_tgt q.2) (jumpProdMeasure β α ψ κ) :=
      (hf_memL2.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp hqmp)).sub
      (hf_memL2.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp hqmp))
    refine ((Lp.memLp (WithLp.ofLp z₁).snd).sub (Lp.memLp (WithLp.ofLp z₂).snd)).of_le h1 ?_
    filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm hz₁,
      dirichletFormSpace_snd_ae_eq_sub hadm hz₂] with q hq1 hq2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, hq1, hq2]
    have hc := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
      ((WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₂).fst q.1)
      ((WithLp.ofLp z₁).fst q.2 - (WithLp.ofLp z₂).fst q.2)
    refine hc.trans_eq ?_; congr 1; ring
  let w : jumpEnergySpace d β α ψ κ := WithLp.toLp 2 (hf_memL2.toLp f_tgt, hf_domJ.toLp _)
  have hw_mem : w ∈ dirichletFormSpace hadm D₁ := by
    rw [← SetLike.mem_coe, dirichletFormSpace, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff]
    intro ε hε
    let w_seq : ℕ → jumpEnergySpace d β α ψ κ := fun k ↦
      toJumpEnergySpace hadm ((hv_lip k).continuous.memLp_of_hasCompactSupport (hv_supp k))
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hv_supp k)
          (hv_lip k))
    have hw_core : ∀ k, w_seq k ∈ dirichletCoreSpace hadm D₁ := fun k ↦
      ⟨K₁ k + K₂ k, v_fn k, hv_supp k, hv_lip k, hv_D k, rfl⟩
    have hu1_ae : ∀ k, ((WithLp.ofLp (u₁_seq (idx k))).fst : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] u₁_fn k := fun k ↦ by
      rw [hu₁_eq k]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp ((hu₁_lip k).continuous.memLp_of_hasCompactSupport (hu₁_supp k))
    have hu2_ae : ∀ k, ((WithLp.ofLp (u₂_seq (idx k))).fst : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] u₂_fn k := fun k ↦ by
      rw [hu₂_eq k]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp ((hu₂_lip k).continuous.memLp_of_hasCompactSupport (hu₂_supp k))
    have hu1_snd_ae : ∀ k,
        ((WithLp.ofLp (u₁_seq (idx k))).snd :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u₁_fn k q.1 - u₁_fn k q.2 := fun k ↦ by
      rw [hu₁_eq k]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
          (hu₁_supp k) (hu₁_lip k))).1
    have hu2_snd_ae : ∀ k,
        ((WithLp.ofLp (u₂_seq (idx k))).snd :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ u₂_fn k q.1 - u₂_fn k q.2 := fun k ↦ by
      rw [hu₂_eq k]; dsimp only [toJumpEnergySpace, WithLp.ofLp_toLp]
      exact MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
          (hu₂_supp k) (hu₂_lip k))).1
    have hidx1_fn : ∀ᵐ x, Tendsto (fun k ↦ u₁_fn k x) atTop
        (nhds ((WithLp.ofLp z₁).fst x)) := by
      filter_upwards [hidx₁, countable_iInter_mem.mpr hu1_ae] with x hx hae
      have heq : (fun k ↦ u₁_fn k x) = fun k ↦ (WithLp.ofLp (u₁_seq (idx k))).fst x :=
        funext fun k ↦ (Set.mem_iInter.mp hae k).symm
      rw [heq]; exact hx.comp hidx₂_mono.tendsto_atTop
    have hidx2_fn : ∀ᵐ x, Tendsto (fun k ↦ u₂_fn k x) atTop
        (nhds ((WithLp.ofLp z₂).fst x)) := by
      filter_upwards [hidx₂, countable_iInter_mem.mpr hu2_ae] with x hx hae
      have heq : (fun k ↦ u₂_fn k x) = fun k ↦ (WithLp.ofLp (u₂_seq (idx k))).fst x :=
        funext fun k ↦ (Set.mem_iInter.mp hae k).symm
      rw [heq]; exact hx
    have h2_ae : 0 ≤ᵐ[volume] ((WithLp.ofLp z₂).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (Lp.coeFn_nonneg _).mpr h2_nn
    have hm_diff : ∀ k, Integrable (fun x ↦ ((u₁_fn k x - max (u₂_fn k x) 0) -
        ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x)) ^ 2) volume := fun k ↦ by
      have hm := ((hu₁_lip k).continuous.memLp_of_hasCompactSupport (hu₁_supp k)).sub
        (((hu₂_lip k).continuous.memLp_of_hasCompactSupport (hu₂_supp k)).sup
          (MemLp.zero (p := 2) (μ := volume)))
      have hd := hm.sub ((Lp.memLp (WithLp.ofLp z₁).fst).sub (Lp.memLp (WithLp.ofLp z₂).fst))
      exact (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd
    have hdiff_fst_conv : Tendsto (fun k ↦ ∫ x,
        ((u₁_fn k x - max (u₂_fn k x) 0) -
          ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x)) ^ 2) atTop (nhds 0) := by
      have hsub1 := (hf1.comp hidx_tend).sub (tendsto_const_nhds (x := (WithLp.ofLp z₁).fst))
      have hsub2 := (hf2.comp hidx_tend).sub (tendsto_const_nhds (x := (WithLp.ofLp z₂).fst))
      have hsum : Tendsto (fun k ↦ 2 * ‖(WithLp.ofLp (u₁_seq (idx k))).fst -
          (WithLp.ofLp z₁).fst‖ ^ 2 + 2 * ‖(WithLp.ofLp (u₂_seq (idx k))).fst -
          (WithLp.ofLp z₂).fst‖ ^ 2) atTop (nhds 0) := by
        simpa using ((hsub1.norm.pow 2).const_mul 2).add ((hsub2.norm.pow 2).const_mul 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun k ↦ ?_) hsum
      have hi2a : Integrable (fun x ↦ 2 * (u₁_fn k x - (WithLp.ofLp z₁).fst x) ^ 2) volume :=
        ((memLp_two_iff_integrable_sq (((hu₁_lip k).continuous.memLp_of_hasCompactSupport
            (hu₁_supp k)).sub (Lp.memLp (WithLp.ofLp z₁).fst)).aestronglyMeasurable).mp
          (((hu₁_lip k).continuous.memLp_of_hasCompactSupport (hu₁_supp k)).sub
            (Lp.memLp (WithLp.ofLp z₁).fst))).const_mul 2
      have hi2b : Integrable (fun x ↦ 2 * (u₂_fn k x - (WithLp.ofLp z₂).fst x) ^ 2) volume :=
        ((memLp_two_iff_integrable_sq (((hu₂_lip k).continuous.memLp_of_hasCompactSupport
            (hu₂_supp k)).sub (Lp.memLp (WithLp.ofLp z₂).fst)).aestronglyMeasurable).mp
          (((hu₂_lip k).continuous.memLp_of_hasCompactSupport (hu₂_supp k)).sub
            (Lp.memLp (WithLp.ofLp z₂).fst))).const_mul 2
      have hi2 := hi2a.add hi2b
      refine (integral_mono_ae (hm_diff k) hi2 ?_).trans_eq ?_
      · filter_upwards [h2_ae] with x hx2
        have hmx : max ((WithLp.ofLp z₂).fst x) 0 = (WithLp.ofLp z₂).fst x := max_eq_left hx2
        have hpos := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
          (u₂_fn k x) ((WithLp.ofLp z₂).fst x)
        rw [hmx] at hpos
        have ha : (max (u₂_fn k x) 0 - (WithLp.ofLp z₂).fst x) ^ 2 ≤
            (u₂_fn k x - (WithLp.ofLp z₂).fst x) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpos 2
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg ((u₁_fn k x - (WithLp.ofLp z₁).fst x) +
          (max (u₂_fn k x) 0 - (WithLp.ofLp z₂).fst x)), ha]
      · have hpi : (fun x ↦ 2 * (u₁_fn k x - (WithLp.ofLp z₁).fst x) ^ 2) +
            (fun x ↦ 2 * (u₂_fn k x - (WithLp.ofLp z₂).fst x) ^ 2) =
            fun x ↦ 2 * (u₁_fn k x - (WithLp.ofLp z₁).fst x) ^ 2 +
              2 * (u₂_fn k x - (WithLp.ofLp z₂).fst x) ^ 2 := rfl
        rw [hpi, integral_add hi2a hi2b, integral_const_mul, integral_const_mul]
        have he1 : ∫ x, (u₁_fn k x - (WithLp.ofLp z₁).fst x) ^ 2 =
            ‖(WithLp.ofLp (u₁_seq (idx k))).fst - (WithLp.ofLp z₁).fst‖ ^ 2 := by
          rw [dirichletL2_norm_sq_eq]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u₁_seq (idx k))).fst (WithLp.ofLp z₁).fst,
            hu1_ae k] with x hs hae; rw [hs, Pi.sub_apply, hae]
        have he2 : ∫ x, (u₂_fn k x - (WithLp.ofLp z₂).fst x) ^ 2 =
            ‖(WithLp.ofLp (u₂_seq (idx k))).fst - (WithLp.ofLp z₂).fst‖ ^ 2 := by
          rw [dirichletL2_norm_sq_eq]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u₂_seq (idx k))).fst (WithLp.ofLp z₂).fst,
            hu2_ae k] with x hs hae; rw [hs, Pi.sub_apply, hae]
        rw [he1, he2]
    have hfst_sq_tendsto : Tendsto (fun k ↦ ∫ x, (v_fn k x - f_tgt x) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun k ↦ ?_) hdiff_fst_conv
      have hv_int : Integrable (fun x ↦ (v_fn k x - f_tgt x) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (((hv_lip k).continuous.memLp_of_hasCompactSupport
            (hv_supp k)).sub hf_memL2).aestronglyMeasurable).mp
          (((hv_lip k).continuous.memLp_of_hasCompactSupport (hv_supp k)).sub hf_memL2)
      refine integral_mono_ae hv_int (hm_diff k) (ae_of_all _ fun x ↦ ?_)
      have hc := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
        (u₁_fn k x - max (u₂_fn k x) 0) ((WithLp.ofLp z₁).fst x - (WithLp.ofLp z₂).fst x)
      simpa [v_fn, f_tgt, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hprod1_1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hidx1_fn)
    have hprod1_2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hidx1_fn)
    have hprod2_1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hidx2_fn)
    have hprod2_2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hidx2_fn)
    let g_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun k q ↦ |u₁_fn k q.1 - u₁_fn k q.2| + |u₂_fn k q.1 - u₂_fn k q.2|
    let g_lim : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      |(WithLp.ofLp z₁).snd q| + |(WithLp.ofLp z₂).snd q|
    have hg_mem : ∀ k, MemLp (g_seq k) 2 (jumpProdMeasure β α ψ κ) := fun k ↦
      (memLp_jumpProdMeasure_of_mem_domain hadm
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
          (hu₁_supp k) (hu₁_lip k))).1.abs.add
        (memLp_jumpProdMeasure_of_mem_domain hadm
          (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
            (hu₂_supp k) (hu₂_lip k))).1.abs
    have hg_lim : MemLp g_lim 2 (jumpProdMeasure β α ψ κ) :=
      (Lp.memLp (WithLp.ofLp z₁).snd).abs.add (Lp.memLp (WithLp.ofLp z₂).snd).abs
    have hg_conv : Tendsto
        (fun k ↦ ∫ q, (g_seq k q - g_lim q) ^ 2 ∂(jumpProdMeasure β α ψ κ))
        atTop (nhds 0) := by
      have h1_conv : Tendsto (fun k ↦ ‖(WithLp.ofLp (u₁_seq (idx k))).snd -
          (WithLp.ofLp z₁).snd‖ ^ 2) atTop (nhds 0) := by
        have h := (hs1.comp hidx_tend).sub (tendsto_const_nhds (x := (WithLp.ofLp z₁).snd))
        simpa using h.norm.pow 2
      have h2_conv : Tendsto (fun k ↦ ‖(WithLp.ofLp (u₂_seq (idx k))).snd -
          (WithLp.ofLp z₂).snd‖ ^ 2) atTop (nhds 0) := by
        have h := (hs2.comp hidx_tend).sub (tendsto_const_nhds (x := (WithLp.ofLp z₂).snd))
        simpa using h.norm.pow 2
      have hsum : Tendsto (fun k ↦
          2 * ‖(WithLp.ofLp (u₁_seq (idx k))).snd - (WithLp.ofLp z₁).snd‖ ^ 2 +
            2 * ‖(WithLp.ofLp (u₂_seq (idx k))).snd - (WithLp.ofLp z₂).snd‖ ^ 2)
          atTop (nhds 0) := by
        simpa using (h1_conv.const_mul 2).add (h2_conv.const_mul 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun k ↦ ?_) hsum
      have hi1 : Integrable (fun q ↦ (g_seq k q - g_lim q) ^ 2) (jumpProdMeasure β α ψ κ) :=
        (memLp_two_iff_integrable_sq ((hg_mem k).sub hg_lim).aestronglyMeasurable).mp
          ((hg_mem k).sub hg_lim)
      have hsub1 : MemLp (fun q ↦ (u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q) 2
          (jumpProdMeasure β α ψ κ) :=
        (memLp_jumpProdMeasure_of_mem_domain hadm
          (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hu₁_supp k)
            (hu₁_lip k))).1.sub (Lp.memLp _)
      have hsub2 : MemLp (fun q ↦ (u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q) 2
          (jumpProdMeasure β α ψ κ) :=
        (memLp_jumpProdMeasure_of_mem_domain hadm
          (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hu₂_supp k)
            (hu₂_lip k))).1.sub (Lp.memLp _)
      have hi2a : Integrable (fun q ↦
          2 * ((u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q) ^ 2)
          (jumpProdMeasure β α ψ κ) :=
        ((memLp_two_iff_integrable_sq hsub1.aestronglyMeasurable).mp hsub1).const_mul 2
      have hi2b : Integrable (fun q ↦
          2 * ((u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q) ^ 2)
          (jumpProdMeasure β α ψ κ) :=
        ((memLp_two_iff_integrable_sq hsub2.aestronglyMeasurable).mp hsub2).const_mul 2
      have hi2 := hi2a.add hi2b
      refine (integral_mono_ae hi1 hi2 (ae_of_all _ fun q ↦ ?_)).trans_eq ?_
      · have hd1 : abs (|u₁_fn k q.1 - u₁_fn k q.2| - |(WithLp.ofLp z₁).snd q|) ≤
            |(u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q| := abs_abs_sub_abs_le _ _
        have hd2 : abs (|u₂_fn k q.1 - u₂_fn k q.2| - |(WithLp.ofLp z₂).snd q|) ≤
            |(u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q| := abs_abs_sub_abs_le _ _
        have htri : |g_seq k q - g_lim q| ≤
            |(u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q| +
            |(u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q| := by
          dsimp only [g_seq, g_lim]
          rw [show (|u₁_fn k q.1 - u₁_fn k q.2| + |u₂_fn k q.1 - u₂_fn k q.2|) -
              (|(WithLp.ofLp z₁).snd q| + |(WithLp.ofLp z₂).snd q|) =
              (|u₁_fn k q.1 - u₁_fn k q.2| - |(WithLp.ofLp z₁).snd q|) +
              (|u₂_fn k q.1 - u₂_fn k q.2| - |(WithLp.ofLp z₂).snd q|) by ring]
          exact (abs_add_le _ _).trans (add_le_add hd1 hd2)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
        rw [sq_abs] at hsq; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|(u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q| -
          |(u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q|),
          sq_abs ((u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q),
          sq_abs ((u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q)]
      · let f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
          fun q ↦ 2 * ((u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q) ^ 2
        let f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
          fun q ↦ 2 * ((u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q) ^ 2
        have hpi : f₁ + f₂ = fun q ↦ f₁ q + f₂ q := rfl
        change ∫ q, (f₁ + f₂) q ∂(jumpProdMeasure β α ψ κ) = _
        rw [hpi, integral_add hi2a hi2b, integral_const_mul, integral_const_mul]
        have he1 : ∫ q, ((u₁_fn k q.1 - u₁_fn k q.2) - (WithLp.ofLp z₁).snd q) ^ 2
            ∂(jumpProdMeasure β α ψ κ) =
            ‖(WithLp.ofLp (u₁_seq (idx k))).snd - (WithLp.ofLp z₁).snd‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u₁_seq (idx k))).snd (WithLp.ofLp z₁).snd,
            hu1_snd_ae k] with q hs hae
          simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs, Pi.sub_apply, hae]
        have he2 : ∫ q, ((u₂_fn k q.1 - u₂_fn k q.2) - (WithLp.ofLp z₂).snd q) ^ 2
            ∂(jumpProdMeasure β α ψ κ) =
            ‖(WithLp.ofLp (u₂_seq (idx k))).snd - (WithLp.ofLp z₂).snd‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (WithLp.ofLp (u₂_seq (idx k))).snd (WithLp.ofLp z₂).snd,
            hu2_snd_ae k] with q hs hae
          simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hs, Pi.sub_apply, hae]
        rw [he1, he2]
    have hsnd_sq_tendsto : Tendsto (fun k ↦ ∫ q, ((v_fn k q.1 - v_fn k q.2) -
        (f_tgt q.1 - f_tgt q.2)) ^ 2 ∂(jumpProdMeasure β α ψ κ)) atTop (nhds 0) := by
      refine tendsto_L2_sq_comp_of_ae_contraction
        (fun k ↦ ((hv_lip k).continuous.measurable.comp measurable_fst |>.sub
          ((hv_lip k).continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
        hf_domJ.aestronglyMeasurable ?_ hg_mem hg_lim hg_conv ?_ ?_
      · filter_upwards [hprod1_1, hprod1_2, hprod2_1, hprod2_2,
          (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
            ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae h2_ae),
          (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
            ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae h2_ae)]
          with q h11 h12 h21 h22 h2p1 h2p2
        have hmax : Continuous fun x : ℝ ↦ max x 0 := continuous_id.max continuous_const
        have h21' : Tendsto (fun k ↦ max (u₂_fn k q.1) 0) atTop
            (nhds ((WithLp.ofLp z₂).fst q.1)) := by
          have h01 : (0 : ℝ) ≤ (WithLp.ofLp z₂).fst q.1 := h2p1
          have h := (hmax.tendsto _).comp h21; rwa [max_eq_left h01] at h
        have h22' : Tendsto (fun k ↦ max (u₂_fn k q.2) 0) atTop
            (nhds ((WithLp.ofLp z₂).fst q.2)) := by
          have h02 : (0 : ℝ) ≤ (WithLp.ofLp z₂).fst q.2 := h2p2
          have h := (hmax.tendsto _).comp h22; rwa [max_eq_left h02] at h
        have hp1 : Tendsto (fun k ↦ v_fn k q.1) atTop (nhds (f_tgt q.1)) :=
          (hmax.tendsto _).comp (h11.sub h21')
        have hp2 : Tendsto (fun k ↦ v_fn k q.2) atTop (nhds (f_tgt q.2)) :=
          (hmax.tendsto _).comp (h12.sub h22')
        exact hp1.sub hp2
      · intro k; refine ae_of_all _ fun q ↦ ?_
        have hpos := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
          (u₁_fn k q.1 - max (u₂_fn k q.1) 0) (u₁_fn k q.2 - max (u₂_fn k q.2) 0)
        have hpos2 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
          (u₂_fn k q.1) (u₂_fn k q.2)
        have htri : |(u₁_fn k q.1 - max (u₂_fn k q.1) 0) -
            (u₁_fn k q.2 - max (u₂_fn k q.2) 0)| ≤
            |u₁_fn k q.1 - u₁_fn k q.2| + |max (u₂_fn k q.1) 0 - max (u₂_fn k q.2) 0| := by
          rw [show (u₁_fn k q.1 - max (u₂_fn k q.1) 0) -
              (u₁_fn k q.2 - max (u₂_fn k q.2) 0) = (u₁_fn k q.1 - u₁_fn k q.2) -
              (max (u₂_fn k q.1) 0 - max (u₂_fn k q.2) 0) by ring]; exact abs_sub _ _
        refine (hpos.trans (htri.trans (add_le_add le_rfl hpos2))).trans ?_
        dsimp only [g_seq]; exact le_abs_self _
      · filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm hz₁,
          dirichletFormSpace_snd_ae_eq_sub hadm hz₂] with q hq1 hq2
        have hpos := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
          ((WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₂).fst q.1)
          ((WithLp.ofLp z₁).fst q.2 - (WithLp.ofLp z₂).fst q.2)
        have htri : |((WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₂).fst q.1) -
            ((WithLp.ofLp z₁).fst q.2 - (WithLp.ofLp z₂).fst q.2)| ≤
            |(WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₁).fst q.2| +
            |(WithLp.ofLp z₂).fst q.1 - (WithLp.ofLp z₂).fst q.2| := by
          rw [show ((WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₂).fst q.1) -
              ((WithLp.ofLp z₁).fst q.2 - (WithLp.ofLp z₂).fst q.2) =
              ((WithLp.ofLp z₁).fst q.1 - (WithLp.ofLp z₁).fst q.2) -
              ((WithLp.ofLp z₂).fst q.1 - (WithLp.ofLp z₂).fst q.2) by ring]; exact abs_sub _ _
        refine (hpos.trans htri).trans ?_; dsimp only [g_lim]; rw [hq1, hq2]; exact le_abs_self _
    have hnorm_lim : Tendsto (fun k ↦ ‖w - w_seq k‖ ^ 2) atTop (nhds 0) := by
      have hsum : Tendsto (fun k ↦ (∫ x, (v_fn k x - f_tgt x) ^ 2) +
          (∫ q, ((v_fn k q.1 - v_fn k q.2) - (f_tgt q.1 - f_tgt q.2)) ^ 2
            ∂(jumpProdMeasure β α ψ κ))) atTop (nhds 0) := by
        simpa using hfst_sq_tendsto.add hsnd_sq_tendsto
      refine hsum.congr fun k ↦ ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖(WithLp.ofLp (w - w_seq k)).fst‖ ^ 2 = ∫ x, (v_fn k x - f_tgt x) ^ 2 := by
        rw [dirichletL2_norm_sq_eq]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp w).fst (WithLp.ofLp (w_seq k)).fst,
          MemLp.coeFn_toLp hf_memL2, MemLp.coeFn_toLp
            ((hv_lip k).continuous.memLp_of_hasCompactSupport (hv_supp k))] with x hs ha hb
        rw [show (WithLp.ofLp (w - w_seq k)).fst = (WithLp.ofLp w).fst -
          (WithLp.ofLp (w_seq k)).fst from rfl, hs, Pi.sub_apply]
        dsimp only [w, w_seq, toJumpEnergySpace, WithLp.ofLp_toLp]; rw [ha, hb]; ring
      have h2 : ‖(WithLp.ofLp (w - w_seq k)).snd‖ ^ 2 =
          ∫ q, ((v_fn k q.1 - v_fn k q.2) - (f_tgt q.1 - f_tgt q.2)) ^ 2
            ∂(jumpProdMeasure β α ψ κ) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp w).snd (WithLp.ofLp (w_seq k)).snd,
          MemLp.coeFn_toLp hf_domJ, MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm
            (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ (hv_supp k)
              (hv_lip k))).1] with q hs ha hb
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [show (WithLp.ofLp (w - w_seq k)).snd = (WithLp.ofLp w).snd -
          (WithLp.ofLp (w_seq k)).snd from rfl, hs, Pi.sub_apply]
        dsimp only [w, w_seq, toJumpEnergySpace, WithLp.ofLp_toLp]; rw [ha, hb]; ring
      exact congrArg₂ (· + ·) h1.symm h2.symm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (ε ^ 2) (by positivity)
    refine ⟨w_seq N, hw_core N, ?_⟩; rw [dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hN0 := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN0
  exact ⟨w, hw_mem, MemLp.coeFn_toLp hf_memL2⟩

end DirichletFormSpace

end ProbabilityTheory
