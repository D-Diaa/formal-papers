module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpFormDensity
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupCalculus
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.TentMollifier
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dirichlet Form Identification for Whole-Space Pure-Jump Hunt Semigroups

Under standard Lean axioms, identification between the Hilbert-space Dirichlet form
$\mathcal{E}_P$ of the
whole-space pure-jump Hunt semigroup $P_t$ on $L^2(\mathbb{R}^d)$ and the nonlocal Euclidean jump
Dirichlet form $\frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}$:

* Section 1: Realization `jumpContractionSemigroup` of $(P_t)_{t \ge 0}$ as a
  `SymmetricContractionSemigroup (Lp ℝ 2 volume)` and identification on compactly supported
  Lipschitz functions.
* Section 2: Exact equality $\mathcal{E}_P(u) = \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, u)$
  and polarization $\mathcal{E}_P(u, v) = \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, v)$ on all
  of $L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Hilbert-Space Realization `jumpContractionSemigroup` -/

section JumpContractionSemigroup

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma L2_inner_eq_integral (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪u, v⟫ = ∫ x, u x * v x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

lemma L2_norm_sq_eq_integral (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2_inner_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [sq])

lemma jumpSemigroup_of_nonpos {t : ℝ} (ht : t ≤ 0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroup p t f x = f x := by
  simp [jumpSemigroup_def, not_lt.mpr ht]

lemma jumpSemigroup_congr_ae {t : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[volume] g) :
    jumpSemigroup p t f =ᵐ[volume] jumpSemigroup p t g := by
  by_cases ht : 0 < t
  · refine ae_of_all _ fun x ↦ ?_
    rw [jumpSemigroup_of_pos ht, jumpSemigroup_of_pos ht]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with y hy
    rw [hy]
  · filter_upwards [hfg] with x hx
    rw [jumpSemigroup_of_nonpos (not_lt.mp ht), jumpSemigroup_of_nonpos (not_lt.mp ht), hx]

lemma jumpSemigroup_add (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroup p t (f + g) x = jumpSemigroup p t f x + jumpSemigroup p t g x := by
  by_cases ht : 0 < t
  · rw [jumpSemigroup_of_pos ht, jumpSemigroup_of_pos ht, jumpSemigroup_of_pos ht]
    have h1 := integrableOn_mul_of_memLp hp ht hf x
    have h2 := integrableOn_mul_of_memLp hp ht hg x
    rw [integrableOn_univ] at h1 h2
    have hpt : (fun y ↦ p t x y * (f + g) y) = fun y ↦ p t x y * f y + p t x y * g y := by
      ext y; simp [mul_add]
    rw [hpt, integral_add h1 h2]
  · simp [jumpSemigroup_of_nonpos (not_lt.mp ht)]

lemma jumpSemigroup_smul {t : ℝ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroup p t (c • f) x = c * jumpSemigroup p t f x := by
  by_cases ht : 0 < t
  · rw [jumpSemigroup_of_pos ht, jumpSemigroup_of_pos ht, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  · simp [jumpSemigroup_of_nonpos (not_lt.mp ht)]

lemma memLp_two_jumpSemigroup_and_integral_sq_le
    (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (jumpSemigroup p t f) 2 volume ∧
      ∫ x, (jumpSemigroup p t f x) ^ 2 ≤ ∫ x, (f x) ^ 2 := by
  have h := memLp_two_jumpSemigroupOn_and_integral_sq_le hp ht hf
  simpa only [jumpSemigroup_eq_jumpSemigroupOn_univ, setIntegral_univ] using h

/-- Underlying linear map $P_t : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ for $t \ge 0$. -/
noncomputable def jumpSemigroupLinearMap
    (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ} (ht : 0 ≤ t) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := fun u ↦
    (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp u)).1.toLp (jumpSemigroup p t u)
  map_add' := fun u v ↦ by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine (jumpSemigroup_congr_ae (Lp.coeFn_add u v)).trans ?_
    have hadd : jumpSemigroup p t (⇑u + ⇑v) =
        fun x ↦ jumpSemigroup p t u x + jumpSemigroup p t v x :=
      funext (jumpSemigroup_add hp (Lp.memLp u) (Lp.memLp v))
    rw [hadd]
    let hu := (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp u)).1
    let hv := (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp v)).1
    filter_upwards [MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hv,
      Lp.coeFn_add (hu.toLp (jumpSemigroup p t u)) (hv.toLp (jumpSemigroup p t v))]
      with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
  map_smul' := fun c u ↦ by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine (jumpSemigroup_congr_ae (Lp.coeFn_smul c u)).trans ?_
    have hsm : jumpSemigroup p t (c • ⇑u) = fun x ↦ c * jumpSemigroup p t u x :=
      funext (jumpSemigroup_smul c u)
    rw [hsm]
    let hu := (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp u)).1
    filter_upwards [MemLp.coeFn_toLp hu,
      Lp.coeFn_smul c (hu.toLp (jumpSemigroup p t u))] with x h1 h2
    rw [RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h1]

/-- Bounded linear operator $P_t : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ for $t \ge 0$
(and the identity for $t < 0$). -/
noncomputable def jumpSemigroupLp (hp : IsSymmetricSubMarkovDensity Set.univ p volume) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  if ht : 0 ≤ t then
    (jumpSemigroupLinearMap hp ht).mkContinuous 1 fun u ↦ by
      rw [one_mul]
      let hu := (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp u)).1
      change ‖hu.toLp (jumpSemigroup p t u)‖ ≤ ‖u‖
      have hsq : ‖hu.toLp (jumpSemigroup p t u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
        have hcongr : ∫ x, ((hu.toLp (jumpSemigroup p t u)) x) ^ 2 =
            ∫ x, (jumpSemigroup p t u x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hu] with x hx
          rw [hx]
        rw [hcongr]
        exact (memLp_two_jumpSemigroup_and_integral_sq_le hp ht (Lp.memLp u)).2
      nlinarith [norm_nonneg (hu.toLp (jumpSemigroup p t u)), norm_nonneg u]
  else
    ContinuousLinearMap.id ℝ _

lemma coeFn_jumpSemigroupLp (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ}
    (ht : 0 ≤ t) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (jumpSemigroupLp hp t u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      jumpSemigroup p t u := by
  simp only [jumpSemigroupLp, ht, ↓reduceDIte, LinearMap.mkContinuous_apply, jumpSemigroupLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma coeFn_jumpSemigroupLp_toLp (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ}
    (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    (jumpSemigroupLp hp t (hf.toLp f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      jumpSemigroup p t f :=
  (coeFn_jumpSemigroupLp hp ht (hf.toLp f)).trans (jumpSemigroup_congr_ae (MemLp.coeFn_toLp hf))

lemma jumpSemigroupLp_opNorm_le_one (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ}
    (ht : 0 ≤ t) : ‖jumpSemigroupLp hp t‖ ≤ 1 := by
  simp only [jumpSemigroupLp, ht, ↓reduceDIte]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma jumpSemigroupLp_zero (hp : IsSymmetricSubMarkovDensity Set.univ p volume) :
    jumpSemigroupLp hp 0 = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  apply Lp.ext
  refine (coeFn_jumpSemigroupLp hp le_rfl u).trans ?_
  exact ae_of_all _ fun x ↦ by simp [jumpSemigroup_of_nonpos le_rfl]

lemma jumpSemigroupLp_add (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    jumpSemigroupLp hp (s + t) = (jumpSemigroupLp hp s).comp (jumpSemigroupLp hp t) := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply]
  rcases eq_or_lt_of_le hs with rfl | hs0
  · simp [jumpSemigroupLp_zero]
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [jumpSemigroupLp_zero]
    · apply Lp.ext
      refine (coeFn_jumpSemigroupLp hp (add_nonneg hs ht) u).trans ?_
      have hcomp : jumpSemigroup p (s + t) u =ᵐ[volume]
          jumpSemigroup p s (jumpSemigroup p t u) :=
        ae_of_all _ fun x ↦ by
          simpa only [jumpSemigroup_eq_jumpSemigroupOn_univ] using
            (jumpSemigroupOn_comp hp hs0 ht0 (Lp.memLp u) x).symm
      refine hcomp.trans ?_
      exact ((coeFn_jumpSemigroupLp hp hs (jumpSemigroupLp hp t u)).trans
        (jumpSemigroup_congr_ae (coeFn_jumpSemigroupLp hp ht u))).symm

lemma jumpSemigroupLp_symm (hp : IsSymmetricSubMarkovDensity Set.univ p volume) {t : ℝ}
    (ht : 0 ≤ t) (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪jumpSemigroupLp hp t u, v⟫ = ⟪u, jumpSemigroupLp hp t v⟫ := by
  rw [L2_inner_eq_integral, L2_inner_eq_integral]
  have h1 : ∫ x, (jumpSemigroupLp hp t u) x * v x = ∫ x, jumpSemigroup p t u x * v x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jumpSemigroupLp hp ht u] with x hx; rw [hx]
  have h2 : ∫ x, u x * (jumpSemigroupLp hp t v) x = ∫ x, u x * jumpSemigroup p t v x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jumpSemigroupLp hp ht v] with x hx; rw [hx]
  rw [h1, h2]
  have hsym := (integral_mul_jumpSemigroupOn_symm hp ht (Lp.memLp v) (Lp.memLp u)).symm
  simpa only [jumpSemigroup_eq_jumpSemigroupOn_univ, setIntegral_univ, mul_comm] using hsym

/-- Realization of the whole-space pure-jump Hunt semigroup as a
`SymmetricContractionSemigroup (Lp ℝ 2 volume)`. -/
noncomputable def jumpContractionSemigroup (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  op := jumpSemigroupLp hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  op_zero := jumpSemigroupLp_zero hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  op_add hs ht := jumpSemigroupLp_add hsys.killedFamily.isSymmetricSubMarkovDensity_ambient hs ht
  opNorm_le_one ht := jumpSemigroupLp_opNorm_le_one
    hsys.killedFamily.isSymmetricSubMarkovDensity_ambient ht
  symm ht := jumpSemigroupLp_symm hsys.killedFamily.isSymmetricSubMarkovDensity_ambient ht
  tendsto_zero u := by
    let hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨K, g, hg_supp, hg_lip, hg_err⟩ :=
      exists_lipschitzWith_hasCompactSupport_integral_sq_sub_lt (Lp.memLp u)
        (δ := (ε / 3) ^ 2) (by positivity)
    have hg_mem : MemLp g 2 volume := hg_lip.continuous.memLp_of_hasCompactSupport hg_supp
    let v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_mem.toLp g
    have huv_norm : ‖u - v‖ < ε / 3 := by
      have hsq : ‖u - v‖ ^ 2 < (ε / 3) ^ 2 := by
        rw [L2_norm_sq_eq_integral]
        have heq : ∫ x, ((u - v) x) ^ 2 = ∫ x, (u x - g x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub u v, MemLp.coeFn_toLp hg_mem] with x h1 h2
          rw [h1, Pi.sub_apply, h2]
        rw [heq]; exact hg_err
      nlinarith [norm_nonneg (u - v)]
    have hlim_v : Tendsto (fun t : ℝ ↦
        t * (t⁻¹ * ∫ x, g x * (g x - ∫ y, p t x y * g y)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hdir := hsys.tendsto_dirichletForm_ambient hg_supp hg_supp hg_lip hg_lip
      have ht0 : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        continuous_id.continuousWithinAt
      simpa using ht0.mul hdir
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_v ((ε / 3) ^ 2 / 2)
      (by positivity)
    refine ⟨δ, hδ_pos, fun t ht htδ ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa [jumpSemigroupLp_zero] using hε
    · have hv_small : ‖jumpSemigroupLp hp t v - v‖ < ε / 3 := by
        have hsq : ‖jumpSemigroupLp hp t v - v‖ ^ 2 ≤
            2 * ⟪v, v - jumpSemigroupLp hp t v⟫ := by
          rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
          have hcontr : ‖jumpSemigroupLp hp t v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (((jumpSemigroupLp hp t).le_opNorm v).trans
                (mul_le_of_le_one_left (norm_nonneg v) (jumpSemigroupLp_opNorm_le_one hp ht))) 2
          rw [real_inner_comm (jumpSemigroupLp hp t v) v]
          linarith
        have hinner_eq : ⟪v, v - jumpSemigroupLp hp t v⟫ =
            t * (t⁻¹ * ∫ x, g x * (g x - ∫ y, p t x y * g y)) := by
          rw [mul_inv_cancel_left₀ ht0.ne', L2_inner_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hg_mem, Lp.coeFn_sub v (jumpSemigroupLp hp t v),
            coeFn_jumpSemigroupLp_toLp hp ht hg_mem] with x h1 h2 h3
          dsimp only [v] at h2 h3 ⊢
          rw [h1, h2, Pi.sub_apply, h1, h3, jumpSemigroup_of_pos ht0]
        have hlt := hδ ht0 htδ
        rw [Real.dist_eq, sub_zero] at hlt
        have hlt' : ⟪v, v - jumpSemigroupLp hp t v⟫ < (ε / 3) ^ 2 / 2 := by
          rw [hinner_eq]; exact (le_abs_self _).trans_lt hlt
        nlinarith [norm_nonneg (jumpSemigroupLp hp t v - v)]
      have htri : ‖jumpSemigroupLp hp t u - u‖ ≤
          ‖jumpSemigroupLp hp t (u - v)‖ + ‖jumpSemigroupLp hp t v - v‖ + ‖v - u‖ := by
        have hdecomp : jumpSemigroupLp hp t u - u =
            (jumpSemigroupLp hp t (u - v) + (jumpSemigroupLp hp t v - v)) + (v - u) := by
          rw [map_sub]; abel
        rw [hdecomp]
        have h1 := norm_add_le (jumpSemigroupLp hp t (u - v) + (jumpSemigroupLp hp t v - v))
          (v - u)
        have h2 := norm_add_le (jumpSemigroupLp hp t (u - v)) (jumpSemigroupLp hp t v - v)
        linarith
      have hcontr_uv : ‖jumpSemigroupLp hp t (u - v)‖ ≤ ‖u - v‖ :=
        ((jumpSemigroupLp hp t).le_opNorm (u - v)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (jumpSemigroupLp_opNorm_le_one hp ht))
      rw [dist_eq_norm]
      rw [norm_sub_rev v u] at htri
      linarith

/-- Evaluation of the semigroup operator of `jumpContractionSemigroup`. -/
@[simp] lemma jumpContractionSemigroup_op (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) (t : ℝ) :
    (jumpContractionSemigroup hsys).op t =
      jumpSemigroupLp hsys.killedFamily.isSymmetricSubMarkovDensity_ambient t := rfl

lemma jumpContractionSemigroup_formQuotient_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    (jumpContractionSemigroup hsys).formQuotient t (hf.toLp f) =
      t⁻¹ * ∫ x, f x * (f x - ∫ y, p t x y * f y) := by
  rw [SymmetricContractionSemigroup.formQuotient_def, jumpContractionSemigroup_op]
  rw [L2_inner_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf,
    Lp.coeFn_sub (hf.toLp f)
      (jumpSemigroupLp hsys.killedFamily.isSymmetricSubMarkovDensity_ambient t (hf.toLp f)),
    coeFn_jumpSemigroupLp_toLp hsys.killedFamily.isSymmetricSubMarkovDensity_ambient ht.le hf]
    with x h1 h2 h3
  rw [h1, h2, Pi.sub_apply, h1, h3, jumpSemigroup_of_pos ht]

end JumpContractionSemigroup

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section JumpContractionSemigroup

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- On every compactly supported Lipschitz function, the semigroup Dirichlet form coincides with
$\frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, u)$. -/
theorem IsJumpHuntHeatKernel.mem_formDomain_and_form_eq_of_lipschitzWith
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u) :
    let hu_L2 : MemLp u 2 volume := hu_lip.continuous.memLp_of_hasCompactSupport hu_supp
    hu_L2.toLp u ∈ (jumpContractionSemigroup hsys).formDomain ∧
      (jumpContractionSemigroup hsys).form (hu_L2.toLp u) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  intro hu_L2
  refine (jumpContractionSemigroup hsys).mem_formDomain_and_form_eq_of_tendsto ?_
  refine (hsys.tendsto_dirichletForm_ambient hu_supp hu_supp hu_lip hu_lip).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (jumpContractionSemigroup_formQuotient_eq hsys ht hu_L2).symm

end JumpContractionSemigroup

end PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### 2. Exact Dirichlet Form Identification on $L^2 \cap \mathcal{F}(\mathbb{R}^d)$ -/

section UpperBoundAndExactForm

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma sqrt_form_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : SymmetricContractionSemigroup H) {u v : H}
    (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    Real.sqrt (T.form (u + v)) ≤ Real.sqrt (T.form u) + Real.sqrt (T.form v) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsq : (Real.sqrt (T.form u) + Real.sqrt (T.form v)) ^ 2 =
      T.form u + 2 * (Real.sqrt (T.form u) * Real.sqrt (T.form v)) + T.form v := by
    rw [add_sq, Real.sq_sqrt (T.form_nonneg u), Real.sq_sqrt (T.form_nonneg v)]; ring
  rw [hsq]
  have hq_le : ∀ t > 0, T.formQuotient t (u + v) ≤
      T.formQuotient t u + 2 * Real.sqrt (T.formQuotient t u * T.formQuotient t v) +
        T.formQuotient t v := by
    intro t ht
    let a : ℝ := T.formQuotient t u
    let b : ℝ := t⁻¹ * ⟪u, v - T.op t v⟫
    let c : ℝ := T.formQuotient t v
    have hbil : T.formQuotient t (u + v) = a + 2 * b + c := by
      dsimp only [a, b, c]
      simp only [SymmetricContractionSemigroup.formQuotient_def]
      rw [map_add]
      have hrew : (u + v) - (T.op t u + T.op t v) = (u - T.op t u) + (v - T.op t v) := by abel
      have hsym' : ⟪v, T.op t u⟫ = ⟪u, T.op t v⟫ := by
        rw [← T.symm ht.le, real_inner_comm]
      rw [hrew]
      simp only [inner_add_left, inner_add_right, inner_sub_right]
      rw [real_inner_comm v u, hsym']; ring
    have hcs : b ^ 2 ≤ a * c := by
      have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * a + 2 * r * b + c := fun r ↦ by
        have hnn := T.formQuotient_nonneg ht (r • u + v)
        refine hnn.trans_eq ?_
        dsimp only [a, b, c]
        simp only [SymmetricContractionSemigroup.formQuotient_def]
        rw [map_add, map_smul]
        have hrew : (r • u + v) - (r • T.op t u + T.op t v) =
            r • (u - T.op t u) + (v - T.op t v) := by rw [smul_sub]; abel
        have hsym' : ⟪v, T.op t u⟫ = ⟪u, T.op t v⟫ := by
          rw [← T.symm ht.le, real_inner_comm]
        rw [hrew]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_sub_right, conj_trivial]
        rw [real_inner_comm v u, hsym']; ring
      by_cases ha : a = 0
      · have hb : b = 0 := by
          by_contra hne
          have h1 := hquad (-(c + 1) / (2 * b))
          rw [ha, mul_zero, zero_add] at h1
          have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
            have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
            calc 2 * (-(c + 1) / (2 * b)) * b = (-(c + 1) / (2 * b)) * (2 * b) := by ring
              _ = -(c + 1) := div_mul_cancel₀ _ h2b
          linarith
        rw [ha, hb]; simp
      · have ha_pos : 0 < a := lt_of_le_of_ne (T.formQuotient_nonneg ht u) (Ne.symm ha)
        have h1 := hquad (-b / a)
        have h2 : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
          field_simp [ha_pos.ne']; ring
        rw [h2, div_nonneg_iff] at h1
        rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    have hsqrt_le : b ≤ Real.sqrt (a * c) := by
      have hprod_nn := mul_nonneg (T.formQuotient_nonneg ht u) (T.formQuotient_nonneg ht v)
      nlinarith [Real.sqrt_nonneg (a * c), Real.sq_sqrt hprod_nn]
    change T.formQuotient t (u + v) ≤ a + 2 * Real.sqrt (a * c) + c
    linarith
  have hlim_rhs : Tendsto (fun t ↦ T.formQuotient t u +
      2 * Real.sqrt (T.formQuotient t u * T.formQuotient t v) + T.formQuotient t v)
      (nhdsWithin 0 (Ioi 0))
      (nhds (T.form u + 2 * (Real.sqrt (T.form u) * Real.sqrt (T.form v)) + T.form v)) := by
    have h1 := ((T.tendsto_formQuotient hu).add
      (((Real.continuous_sqrt.tendsto _).comp
        ((T.tendsto_formQuotient hu).mul (T.tendsto_formQuotient hv))).const_mul 2)).add
      (T.tendsto_formQuotient hv)
    simpa only [Function.comp_def, Real.sqrt_mul (T.form_nonneg u)] using h1
  exact le_of_tendsto_of_tendsto (T.tendsto_formQuotient (T.add_mem_formDomain hu hv)) hlim_rhs
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hq_le t ht)

private lemma form_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : SymmetricContractionSemigroup H) (u : H) : T.form (-u) = T.form u := by
  simp only [SymmetricContractionSemigroup.form_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
  · have h := T.formQuotient_smul t (-1) u
    simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using h.symm
  · have h := T.formQuotient_smul t (-1) u
    simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using h

end UpperBoundAndExactForm

end ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section UpperBoundAndExactForm

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Upper bound $\mathcal{E}_P(u) \le \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, u)$ for every
$u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$. -/
theorem IsJumpHuntHeatKernel.mem_formDomain_and_form_le_of_mem_dirichletDomain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    hu_L2.toLp u ∈ (jumpContractionSemigroup hsys).formDomain ∧
      (jumpContractionSemigroup hsys).form (hu_L2.toLp u) ≤
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  have hψ := hsys.admissible.hasTemperingProfile
  have hchoose : ∀ k : ℕ, ∃ (K : ℝ≥0) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport v ∧ LipschitzWith K v ∧
        ∫ x, (v x - u x) ^ 2 < 1 / ((k : ℝ) + 1) ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - u x) (fun x ↦ v x - u x) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_lipschitzWith_hasCompactSupport_L2_and_dirichletForm_lt
      hsys.admissible hu_L2 hu_dom (by positivity)
  choose K v hv_supp hv_lip hv_L2_err hv_E_err using hchoose
  have hv_L2 : ∀ k, MemLp (v k) 2 volume :=
    fun k ↦ (hv_lip k).continuous.memLp_of_hasCompactSupport (hv_supp k)
  have hv_dom : ∀ k, v k ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    fun k ↦ mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      (hv_supp k) (hv_lip k)
  let u_seq : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k ↦ (hv_L2 k).toLp (v k)
  have hu_seq_lim : Tendsto u_seq atTop (nhds (hu_L2.toLp u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ε ^ 2)⁻¹
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖u_seq k - hu_L2.toLp u‖ ^ 2 < ε ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      have heq : ∫ x, ((u_seq k - hu_L2.toLp u) x) ^ 2 = ∫ x, (v k x - u x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u_seq k) (hu_L2.toLp u),
          MemLp.coeFn_toLp (hv_L2 k), MemLp.coeFn_toLp hu_L2] with x h1 h2 h3
        dsimp only [u_seq] at h1 ⊢
        rw [h1, Pi.sub_apply, h2, h3]
      rw [heq]
      have hk_gt : (ε ^ 2)⁻¹ < (k : ℝ) + 1 := by
        have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hinv : 1 / ((k : ℝ) + 1) < ε ^ 2 := by
        rw [one_div, inv_lt_comm₀ (by positivity) (by positivity)]
        exact hk_gt
      exact (hv_L2_err k).trans hinv
    nlinarith [norm_nonneg (u_seq k - hu_L2.toLp u)]
  have hv_form : ∀ k, u_seq k ∈ (jumpContractionSemigroup hsys).formDomain ∧
      (jumpContractionSemigroup hsys).form (u_seq k) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k) :=
    fun k ↦ hsys.mem_formDomain_and_form_eq_of_lipschitzWith (hv_supp k) (hv_lip k)
  have hE_lim : Tendsto (fun k ↦
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k))
      atTop (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u)) := by
    have hsqrt_lim : Tendsto (fun k ↦
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k)))
        atTop (nhds (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) := by
      have hdiff_lim : Tendsto (fun k ↦
          Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ v k x - u x) (fun x ↦ v k x - u x))) atTop (nhds 0) := by
        have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [one_div] using h1
        have h0 : Tendsto (fun k : ℕ ↦
            nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (fun x ↦ v k x - u x) (fun x ↦ v k x - u x)) atTop (nhds 0) :=
          squeeze_zero
            (fun k ↦ nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)
            (fun k ↦ (hv_E_err k).le) hinv0
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Metric.tendsto_atTop] at hdiff_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hdiff_lim ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      rw [Real.dist_eq, abs_lt]
      have htri1 := sqrt_nonlocalEuclideanDirichletForm_add_le hψ hκ_has
        (mem_aronsonDirichletDom_sub hψ hκ_has (hv_dom k) hu_dom) hu_dom
      have heq1 : (fun x ↦ (v k x - u x) + u x) = v k := by ext x; ring
      rw [heq1] at htri1
      have htri2 := sqrt_nonlocalEuclideanDirichletForm_add_le hψ hκ_has
        (mem_aronsonDirichletDom_sub hψ hκ_has hu_dom (hv_dom k)) (hv_dom k)
      have heq2 : (fun x ↦ (u x - v k x) + v k x) = u := by ext x; ring
      rw [heq2] at htri2
      have hneg_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ u x - v k x) (fun x ↦ u x - v k x) =
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ v k x - u x) (fun x ↦ v k x - u x) := by
        rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod
            (mem_aronsonDirichletDom_sub hψ hκ_has hu_dom (hv_dom k)),
          nonlocalEuclideanDirichletForm_self_eq_integral_prod
            (mem_aronsonDirichletDom_sub hψ hκ_has (hv_dom k) hu_dom)]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
      rw [hneg_eq] at htri2
      constructor <;> linarith
    have hsq := (hsqrt_lim.pow 2).const_mul (1 / 2 : ℝ)
    simpa only [Real.sq_sqrt (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)]
      using hsq
  have hmem_and_le : ∀ ε > 0,
      hu_L2.toLp u ∈ (jumpContractionSemigroup hsys).formDomain ∧
        (jumpContractionSemigroup hsys).form (hu_L2.toLp u) ≤
          (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hE_lim) ε hε
    refine (jumpContractionSemigroup hsys).form_le_of_tendsto
      (u_seq := fun k ↦ u_seq (k + N)) (hu_seq_lim.comp (tendsto_add_atTop_nat N))
      (fun k ↦ (hv_form (k + N)).1) (fun k ↦ ?_)
    rw [(hv_form (k + N)).2]
    have h1 := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq] at h1
    linarith [(le_abs_self _).trans h1.le]
  refine ⟨(hmem_and_le 1 zero_lt_one).1, ?_⟩
  by_contra hgt; push Not at hgt
  let ε : ℝ := ((jumpContractionSemigroup hsys).form (hu_L2.toLp u) -
    (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) / 2
  have h1 := (hmem_and_le ε (by dsimp only [ε]; linarith)).2
  dsimp only [ε] at h1; linarith

/-- Exact Dirichlet form identification on $L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$:
every $u \in L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$ lies in the semigroup form domain
and satisfies $\mathcal{E}_P(u) = \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, u)$. -/
theorem IsJumpHuntHeatKernel.mem_formDomain_and_form_eq_of_mem_dirichletDomain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    hu_L2.toLp u ∈ (jumpContractionSemigroup hsys).formDomain ∧
      (jumpContractionSemigroup hsys).form (hu_L2.toLp u) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  have hψ := hsys.admissible.hasTemperingProfile
  have hupper := hsys.mem_formDomain_and_form_le_of_mem_dirichletDomain hu_L2 hu_dom
  refine ⟨hupper.1, ?_⟩
  have hchoose : ∀ k : ℕ, ∃ (K : ℝ≥0) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport v ∧ LipschitzWith K v ∧
        ∫ x, (v x - u x) ^ 2 < 1 / ((k : ℝ) + 1) ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v x - u x) (fun x ↦ v x - u x) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_lipschitzWith_hasCompactSupport_L2_and_dirichletForm_lt
      hsys.admissible hu_L2 hu_dom (by positivity)
  choose K v hv_supp hv_lip hv_L2_err hv_E_err using hchoose
  have hv_L2 : ∀ k, MemLp (v k) 2 volume :=
    fun k ↦ (hv_lip k).continuous.memLp_of_hasCompactSupport (hv_supp k)
  have hv_dom : ∀ k, v k ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    fun k ↦ mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible Set.univ
      (hv_supp k) (hv_lip k)
  let P := jumpContractionSemigroup hsys
  have hv_form : ∀ k, (hv_L2 k).toLp (v k) ∈ P.formDomain ∧
      P.form ((hv_L2 k).toLp (v k)) =
        (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k) :=
    fun k ↦ hsys.mem_formDomain_and_form_eq_of_lipschitzWith (hv_supp k) (hv_lip k)
  have hdiff_form_le : ∀ k, P.form ((hv_L2 k).toLp (v k) - hu_L2.toLp u) ≤
      (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hdiff_L2 : MemLp (fun x ↦ v k x - u x) 2 volume := (hv_L2 k).sub hu_L2
    have hdiff_dom := mem_aronsonDirichletDom_sub hψ hκ_has (hv_dom k) hu_dom
    have htoLp_eq : hdiff_L2.toLp (fun x ↦ v k x - u x) =
        (hv_L2 k).toLp (v k) - hu_L2.toLp u := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp hdiff_L2,
        Lp.coeFn_sub ((hv_L2 k).toLp (v k)) (hu_L2.toLp u),
        MemLp.coeFn_toLp (hv_L2 k), MemLp.coeFn_toLp hu_L2] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]
    rw [← htoLp_eq]
    exact (hsys.mem_formDomain_and_form_le_of_mem_dirichletDomain hdiff_L2 hdiff_dom).2.trans
      (mul_le_mul_of_nonneg_left (hv_E_err k).le (by norm_num))
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [one_div] using h1
  have hdiff_sqrt_lim : Tendsto
      (fun k ↦ Real.sqrt (P.form ((hv_L2 k).toLp (v k) - hu_L2.toLp u))) atTop (nhds 0) := by
    have h0 : Tendsto (fun k ↦ P.form ((hv_L2 k).toLp (v k) - hu_L2.toLp u)) atTop (nhds 0) :=
      squeeze_zero (fun k ↦ P.form_nonneg _) hdiff_form_le
        (by simpa only [mul_zero] using hinv0.const_mul (1 / 2 : ℝ))
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
  have hlim1 : Tendsto (fun k ↦ Real.sqrt (P.form ((hv_L2 k).toLp (v k)))) atTop
      (nhds (Real.sqrt (P.form (hu_L2.toLp u)))) := by
    rw [Metric.tendsto_atTop] at hdiff_sqrt_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff_sqrt_lim ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    rw [Real.dist_eq, abs_lt]
    have htri1 := sqrt_form_add_le P (P.sub_mem_formDomain (hv_form k).1 hupper.1) hupper.1
    rw [sub_add_cancel] at htri1
    have htri2 := sqrt_form_add_le P (P.sub_mem_formDomain hupper.1 (hv_form k).1) (hv_form k).1
    rw [sub_add_cancel] at htri2
    have hneg : P.form (hu_L2.toLp u - (hv_L2 k).toLp (v k)) =
        P.form ((hv_L2 k).toLp (v k) - hu_L2.toLp u) := by
      rw [← neg_sub ((hv_L2 k).toLp (v k)) (hu_L2.toLp u), form_neg]
    rw [hneg] at htri2
    constructor <;> linarith
  have hlim2 : Tendsto (fun k ↦ Real.sqrt (P.form ((hv_L2 k).toLp (v k)))) atTop
      (nhds (Real.sqrt ((1 / 2 : ℝ) *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) := by
    have hE_diff_sqrt : Tendsto (fun k ↦
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ v k x - u x) (fun x ↦ v k x - u x))) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ v k x - u x) (fun x ↦ v k x - u x)) atTop (nhds 0) :=
        squeeze_zero
          (fun k ↦ nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ _)
          (fun k ↦ (hv_E_err k).le) hinv0
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h0
    have hsqrt_E : Tendsto (fun k ↦
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k)))
        atTop (nhds (Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) := by
      rw [Metric.tendsto_atTop] at hE_diff_sqrt ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hE_diff_sqrt ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      rw [Real.dist_eq, abs_lt]
      have htri1 := sqrt_nonlocalEuclideanDirichletForm_add_le hψ hκ_has
        (mem_aronsonDirichletDom_sub hψ hκ_has (hv_dom k) hu_dom) hu_dom
      have heq1 : (fun x ↦ (v k x - u x) + u x) = v k := by ext x; ring
      rw [heq1] at htri1
      have htri2 := sqrt_nonlocalEuclideanDirichletForm_add_le hψ hκ_has
        (mem_aronsonDirichletDom_sub hψ hκ_has hu_dom (hv_dom k)) (hv_dom k)
      have heq2 : (fun x ↦ (u x - v k x) + v k x) = u := by ext x; ring
      rw [heq2] at htri2
      have hneg_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (fun x ↦ u x - v k x) (fun x ↦ u x - v k x) =
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (fun x ↦ v k x - u x) (fun x ↦ v k x - u x) := by
        rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod
            (mem_aronsonDirichletDom_sub hψ hκ_has hu_dom (hv_dom k)),
          nonlocalEuclideanDirichletForm_self_eq_integral_prod
            (mem_aronsonDirichletDom_sub hψ hκ_has (hv_dom k) hu_dom)]
        exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
      rw [hneg_eq] at htri2
      constructor <;> linarith
    have hmul : Tendsto (fun k ↦ Real.sqrt (1 / 2 : ℝ) *
        Real.sqrt (nonlocalEuclideanDirichletForm β α ψ κ Set.univ (v k) (v k)))
        atTop (nhds (Real.sqrt ((1 / 2 : ℝ) *
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) := by
      rw [Real.sqrt_mul (by norm_num)]
      exact hsqrt_E.const_mul (Real.sqrt (1 / 2 : ℝ))
    refine hmul.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [(hv_form k).2, Real.sqrt_mul (by norm_num)]
  have hsqrt_eq := tendsto_nhds_unique hlim1 hlim2
  have hsq_eq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt_eq
  rw [Real.sq_sqrt (P.form_nonneg _),
    Real.sq_sqrt (mul_nonneg (by norm_num)
      (nonlocalEuclideanDirichletForm_self_nonneg hψ hκ_has Set.univ u))] at hsq_eq
  exact hsq_eq

/-- Polarized bilinear Dirichlet form identification on
$L^2(\mathbb{R}^d) \cap \mathcal{F}(\mathbb{R}^d)$:
$\mathcal{E}_P(u, v) = \frac{1}{2}\,\mathcal{E}_{\mathbb{R}^d}(u, v)$. -/
theorem IsJumpHuntHeatKernel.bilinearForm_eq_of_mem_dirichletDomain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume) (hv_L2 : MemLp v 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (jumpContractionSemigroup hsys).bilinearForm (hu_L2.toLp u) (hv_L2.toLp v) =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v := by
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  have hψ := hsys.admissible.hasTemperingProfile
  have hadd_L2 : MemLp (fun x ↦ u x + v x) 2 volume := hu_L2.add hv_L2
  have hsub_L2 : MemLp (fun x ↦ u x - v x) 2 volume := hu_L2.sub hv_L2
  have hadd_dom := mem_aronsonDirichletDom_add hψ hκ_has hu_dom hv_dom
  have hsub_dom := mem_aronsonDirichletDom_sub hψ hκ_has hu_dom hv_dom
  have htoLp_add : hu_L2.toLp u + hv_L2.toLp v = hadd_L2.toLp (fun x ↦ u x + v x) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (hu_L2.toLp u) (hv_L2.toLp v),
      MemLp.coeFn_toLp hu_L2, MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hadd_L2]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
  have htoLp_sub : hu_L2.toLp u - hv_L2.toLp v = hsub_L2.toLp (fun x ↦ u x - v x) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (hu_L2.toLp u) (hv_L2.toLp v),
      MemLp.coeFn_toLp hu_L2, MemLp.coeFn_toLp hv_L2, MemLp.coeFn_toLp hsub_L2]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  rw [SymmetricContractionSemigroup.bilinearForm_def]
  rw [htoLp_add, htoLp_sub,
    (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hadd_L2 hadd_dom).2,
    (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hsub_L2 hsub_dom).2,
    ← nonlocalEuclideanDirichletForm_polarize hψ hκ_has hu_dom hv_dom]
  ring

end UpperBoundAndExactForm

end PaperLib.ProbabilityTheory
