module

public import PaperLib.Probability.SingularSPDE.PamGlobal

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical–Mild Equivalence for Smooth Noise and Complete Proof of 2D PAM Well-Posedness

Establishes the smooth-noise classical–mild equivalence and renormalization convergence (Part 3),
and assembles the complete proof under standard Lean axioms of
`ProbabilityTheory.pam_paracontrolled_wellPosedness`
(Gubinelli–Imkeller–Perkowski 2015, *Forum Math. Pi* 3, e6, Theorem 5.4).

## Main declarations

* `isPamEnhancedNoise_smooth`: every smooth noise $\xi$ with Wick shift $c$ yields an enhanced
  noise $(\xi, (1 - \Delta)^{-1}\xi \circ \xi - c)$ satisfying `IsPamEnhancedNoise`.
* `isPamClassicalSolution_of_mild_smooth`: any paracontrolled mild solution for smooth noise
  satisfies the classical modewise ODE (`IsPamClassicalSolution`).
* `isPamMildSolution_of_classical_smooth`: any classical solution for smooth noise yields a
  paracontrolled mild solution with remainder $v^\sharp = v - v \prec (1 - \Delta)^{-1}\xi$.
* `pam_paracontrolled_wellPosedness_proof`: complete proof of all three parts of
  `pam_paracontrolled_wellPosedness`.
-/

open MeasureTheory Filter Topology

namespace ProbabilityTheory

public section

/-! ### Section 1: Smooth Noise and Classical–Mild Equivalence -/

section SmoothClassicalEquiv

/-- Any smooth periodic noise $\xi \in C^\infty(\mathbb{T}^2)$ with Wick shift $c \in \mathbb{R}$
forms a valid enhanced PAM noise $(\xi, (1 - \Delta)^{-1}\xi \circ \xi - c)$ at every
$\alpha \in (2/3, 1)$. -/
theorem isPamEnhancedNoise_smooth {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1)
    {ξ : TorusDistribution 2} (hξ : IsSmoothTorusDist ξ) (c : ℝ) :
    IsPamEnhancedNoise χ ϱ α ξ
      (torusResonant χ ϱ (torusBesselInv ξ) ξ - TorusDistribution.ofRealConst c) := by
  have hX_sm : IsSmoothTorusDist (torusBesselInv ξ) := isSmoothTorusDist_torusBesselInv hξ
  obtain ⟨_, _, hRes⟩ := exists_resonant_const hLP (α := α) (β := 1 - α) (by linarith)
  have hres1 : MemTorusBesovHolder χ ϱ 1 (torusResonant χ ϱ (torusBesselInv ξ) ξ) := by
    have h := (hRes (hX_sm.memTorusBesovHolder hLP α) (hξ.memTorusBesovHolder hLP (1 - α))).2.1
    rwa [show α + (1 - α) = 1 by ring] at h
  exact ⟨hξ.memTorusBesovHolder hLP (α - 2), hX_sm.memTorusBesovHolder hLP α,
    (hres1.mono (by linarith)).sub ((isSmoothTorusDist_ofRealConst c).memTorusBesovHolder hLP _)⟩

private lemma smooth_product_cont_and_bd {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα0 : 0 < α) (hα_hi : α < 1)
    {ξEps : TorusDistribution 2} (hξ : IsSmoothTorusDist ξEps) (cEps : ℝ)
    {u : ℝ → TorusDistribution 2}
    (hu_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T,
      MemTorusBesovHolder χ ϱ α (u t) ∧ torusBesovNorm χ ϱ α (u t) ≤ M)
    (hu_cont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) u) :
    let w : ℝ → TorusDistribution 2 :=
      fun s ↦ torusProduct χ ϱ (u s) (ξEps - TorusDistribution.ofRealConst cEps)
    ∃ Mw : ℝ, 0 ≤ Mw ∧
      (∀ t ∈ Set.Icc 0 T, MemTorusBesovHolder χ ϱ α (w t) ∧ torusBesovNorm χ ϱ α (w t) ≤ Mw) ∧
      IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) w ∧
      ∀ t ∈ Set.Icc 0 T, HasTorusDuhamelIntegral w t := by
  intro w
  let η : TorusDistribution 2 := ξEps - TorusDistribution.ofRealConst cEps
  have hη1 : MemTorusBesovHolder χ ϱ 1 η :=
    (hξ.memTorusBesovHolder hLP 1).sub
      ((isSmoothTorusDist_ofRealConst cEps).memTorusBesovHolder hLP 1)
  obtain ⟨Cy, hCy, hYoung⟩ := exists_young_product_const hLP (α := α) (β := 1) (by linarith)
  have hY : ∀ {v : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α v →
      MemTorusBesovHolder χ ϱ α (torusProduct χ ϱ v η) ∧
      torusBesovNorm χ ϱ α (torusProduct χ ϱ v η) ≤
        Cy * torusBesovNorm χ ϱ α v * torusBesovNorm χ ϱ 1 η := fun {v} hv ↦ by
    simpa only [min_eq_left hα_hi.le] using hYoung hv hη1
  obtain ⟨Mu, hMu, hbd⟩ := hu_bd
  have hη0 := torusBesovNorm_nonneg χ ϱ 1 η
  let Mw : ℝ := Cy * Mu * torusBesovNorm χ ϱ 1 η
  have hMw : 0 ≤ Mw := by positivity
  have hw_bd : ∀ t ∈ Set.Icc 0 T,
      MemTorusBesovHolder χ ϱ α (w t) ∧ torusBesovNorm χ ϱ α (w t) ≤ Mw := fun t ht ↦ by
    have h := hY (hbd t ht).1
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbd t ht).2 hCy.le) hη0)⟩
  have hw_cont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) w := by
    refine ⟨fun t ht ↦ (hY (hu_cont.1 t ht)).1, fun t ht ↦ ?_⟩
    have h0 : Tendsto (fun s ↦ Cy * torusBesovNorm χ ϱ α (u s - u t) * torusBesovNorm χ ϱ 1 η)
        (𝓝[Set.Ioc 0 T] t) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hu_cont.2 t ht).const_mul Cy).mul_const (torusBesovNorm χ ϱ 1 η)
    exact squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
      have hsub := torusProduct_sub_left hLP (by linarith : 0 < α + 1)
        (hu_cont.1 s hs) (hu_cont.1 t ht) hη1
      dsimp only [w]
      rw [← hsub]
      exact (hY ((hu_cont.1 s hs).sub (hu_cont.1 t ht))).2) h0
  have hw_has : ∀ t ∈ Set.Icc 0 T, HasTorusDuhamelIntegral w t := fun t ht ↦
    hasTorusDuhamelIntegral_of_cont_weighted hLP (γ := 0) (by norm_num) ht.1 hMw
      (hw_cont.mono_set (Set.Ioc_subset_Ioc_right ht.2)) fun s hs ↦ by
        rw [neg_zero, Real.rpow_zero, mul_one]
        exact (hw_bd s ⟨hs.1.le, hs.2.trans ht.2⟩).2
  exact ⟨Mw, hMw, hw_bd, hw_cont, hw_has⟩

private lemma hasDerivAt_ofReal_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (c * s) : ℂ)) ((c : ℂ) * (Real.exp (c * t) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t := (hasDerivAt_id' t).const_mul c
  rw [mul_one] at h1
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := h1.exp
  have h3 := (Complex.ofRealCLM.hasDerivAt (x := Real.exp (c * t))).scomp t h2
  have heq : (Real.exp (c * t) * c) • Complex.ofRealCLM 1 =
      (c : ℂ) * (Real.exp (c * t) : ℂ) := by
    rw [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
      Complex.ofReal_mul, mul_comm]
  rwa [heq] at h3

private lemma integrableOn_exp_mul_of_hasTorusDuhamel {w : ℝ → TorusDistribution 2} {t : ℝ}
    (hw : HasTorusDuhamelIntegral w t) (k : Fin 2 → ℤ) :
    let c : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
    IntegrableOn (fun r : ℝ ↦ (Real.exp (c * r) : ℂ) * (w r).val k) (Set.Ioc 0 t) volume := by
  intro c
  have h1 := (hw.1 k).const_mul (Real.exp (c * t) : ℂ)
  refine IntegrableOn.congr_fun h1 (fun r _ ↦ ?_) measurableSet_Ioc
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show c * t + -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - r) = c * r by
      dsimp only [c]; ring]

/-- **Mild-to-classical conversion for smooth noise**: if $\xi_\varepsilon \in C^\infty$ and
$(u, u^\sharp)$ is a paracontrolled mild solution with smooth enhanced noise
$(\xi_\varepsilon, (1 - \Delta)^{-1}\xi_\varepsilon \circ \xi_\varepsilon - c_\varepsilon)$, then
$u$ is a classical solution (`IsPamClassicalSolution`) of
$\partial_t u = \Delta u + u(\xi_\varepsilon - c_\varepsilon)$. -/
theorem isPamClassicalSolution_of_mild_smooth {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T)
    {u₀ ξEps : TorusDistribution 2} (hξ : IsSmoothTorusDist ξEps) (cEps : ℝ)
    {u uSharp : ℝ → TorusDistribution 2}
    (hsol : IsPamMildSolution χ ϱ α T u₀ ξEps
      (torusResonant χ ϱ (torusBesselInv ξEps) ξEps - TorusDistribution.ofRealConst cEps)
      u uSharp) :
    IsPamClassicalSolution χ ϱ α T u₀ ξEps cEps u := by
  have hα0 : 0 < α := by linarith
  let X : TorusDistribution 2 := torusBesselInv ξEps
  let ΞEps : TorusDistribution 2 :=
    torusResonant χ ϱ X ξEps - TorusDistribution.ofRealConst cEps
  let w : ℝ → TorusDistribution 2 :=
    fun s ↦ torusProduct χ ϱ (u s) (ξEps - TorusDistribution.ofRealConst cEps)
  obtain ⟨Mw, _, _, hw_cont, hw_has⟩ :=
    smooth_product_cont_and_bd hLP hα0 hα_hi hξ cEps hsol.1 hsol.2.1
  have hw_eq : ∀ s ∈ Set.Ioc 0 T,
      pamRenormalizedProduct χ ϱ X ξEps ΞEps (u s) (u s) (uSharp s) = w s := fun s hs ↦
    pamRenormalizedProduct_eq_smooth_pam hLP hα_lo hα_hi cEps hξ
      (hsol.2.1.1 s hs) (hsol.2.2.2.2.1.1 s hs) (hsol.2.2.2.2.2.2.1 s hs)
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, fun hu₀_lit ↦
      hsol.2.2.2.1 hu₀_lit ((isSmoothTorusDist_torusBesselInv hξ).memLittleTorusBesovHolder hLP α),
    hsol.initial_eq hT.le, fun t ht k ↦ ?_⟩
  let c : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  let f : ℝ → ℂ := fun r ↦ (Real.exp (c * r) : ℂ) * (w r).val k
  have hf_cont : ContinuousOn f (Set.Ioc 0 T) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).mul
      (continuousOn_val_of_isContOnTorusBesov hLP hw_cont k)
  have hf_int_Ioc : ∀ s ∈ Set.Icc 0 T, IntegrableOn f (Set.Ioc 0 s) volume := fun s hs ↦
    integrableOn_exp_mul_of_hasTorusDuhamel (hw_has s hs) k
  let C₀ : ℂ := u₀.val k + ∫ r in Set.Ioc 0 a, f r
  let F : ℝ → ℂ := fun s ↦ (Real.exp (-c * s) : ℂ) * (C₀ + ∫ r in a..s, f r)
  have hu_eq_F : ∀ s ∈ Set.Icc a T, (u s).val k = F s := by
    intro s hs
    have hsC : s ∈ Set.Icc 0 T := ⟨ha.le.trans hs.1, hs.2⟩
    have hm := hsol.2.2.2.2.2.2.2 s hsC
    have heq_on : Set.EqOn
        (fun r ↦ pamRenormalizedProduct χ ϱ X ξEps ΞEps (u r) (u r) (uSharp r)) w (Set.Ioc 0 s) :=
      fun r hr ↦ hw_eq r ⟨hr.1, hr.2.trans hs.2⟩
    have hm2 : u s = torusHeatSemigroup s u₀ + torusDuhamelIntegral w s := by
      rw [hm.2, torusDuhamelIntegral_congr heq_on hm.1]
    have hval : (u s).val k = (Real.exp (-c * s) : ℂ) * u₀.val k +
        ∫ r in Set.Ioc 0 s, (Real.exp (-c * (s - r)) : ℂ) * (w r).val k := by
      rw [hm2, Submodule.coe_add, Pi.add_apply, torusHeatSemigroup_val, max_eq_left hsC.1,
        torusDuhamelIntegral_val (hw_has s hsC) k,
        show (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * s : ℝ) = -c * s by dsimp only [c]; ring]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [show (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (s - r) : ℝ) = -c * (s - r) by
        dsimp only [c]; ring]
    have hint_factor : ∫ r in Set.Ioc 0 s, (Real.exp (-c * (s - r)) : ℂ) * (w r).val k =
        (Real.exp (-c * s) : ℂ) * ∫ r in Set.Ioc 0 s, f r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      dsimp only [f]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -c * s + c * r = -c * (s - r) by ring]
    have hint_split : ∫ r in Set.Ioc 0 s, f r =
        (∫ r in Set.Ioc 0 a, f r) + ∫ r in a..s, f r := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le hs.1,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hf_int_Ioc s hsC).mono_set (Set.Ioc_subset_Ioc_right hs.1))
          ((hf_int_Ioc s hsC).mono_set (Set.Ioc_subset_Ioc_left ha.le)),
        intervalIntegral.integral_of_le hs.1]
    rw [hval, hint_factor, hint_split]
    dsimp only [F, C₀]; ring
  have hF_int_deriv : HasDerivWithinAt (fun s ↦ ∫ r in a..s, f r) (f t) (Set.Ioc 0 T) t := by
    have hsub_at : Set.Icc a t ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans ht.2⟩
    have hf_int_at : IntervalIntegrable f volume a t :=
      (hf_cont.mono hsub_at).intervalIntegrable_of_Icc hat.le
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
        (hf_cont.mono Set.Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht.1, hlt⟩
      have hca : ContinuousAt f t :=
        (hf_cont.mono Set.Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩)
      exact (intervalIntegral.integral_hasDerivAt_right hf_int_at hmeas hca).hasDerivWithinAt
    · have hIcc_mem : Set.Icc a t ∈ 𝓝[Set.Iic t] t := by
        have heq : Set.Icc a t = Set.Iic t ∩ Set.Ici a := by
          ext r; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, and_comm]
        rw [heq]
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat))
      have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Iic t] t) volume :=
        ⟨Set.Icc a t, hIcc_mem, (hf_cont.mono hsub_at).aestronglyMeasurable measurableSet_Icc⟩
      have hcwa : ContinuousWithinAt f (Set.Iic t) t :=
        (hf_cont t ⟨ht.1, le_rfl⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hIcc_mem hsub_at)
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic t) (t := Set.Iic t)
        hf_int_at hmeas hcwa).mono Set.Ioc_subset_Iic_self
  have hexp_d : HasDerivWithinAt (fun s : ℝ ↦ (Real.exp (-c * s) : ℂ))
      (((-c : ℝ) : ℂ) * (Real.exp (-c * t) : ℂ)) (Set.Ioc 0 T) t :=
    (hasDerivAt_ofReal_exp_mul (-c) t).hasDerivWithinAt
  have hF_d : HasDerivWithinAt F
      (((-c : ℝ) : ℂ) * (Real.exp (-c * t) : ℂ) * (C₀ + ∫ r in a..t, f r) +
        (Real.exp (-c * t) : ℂ) * f t) (Set.Ioc 0 T) t :=
    hexp_d.mul (hF_int_deriv.const_add C₀)
  have hderiv_eq :
      ((-c : ℝ) : ℂ) * (Real.exp (-c * t) : ℂ) * (C₀ + ∫ r in a..t, f r) +
        (Real.exp (-c * t) : ℂ) * f t =
      (torusLaplacian (u t) + w t).val k := by
    have hut : (u t).val k = (Real.exp (-c * t) : ℂ) * (C₀ + ∫ r in a..t, f r) :=
      hu_eq_F t ⟨hat.le, ht.2⟩
    have hexp1 : (Real.exp (-c * t) : ℂ) * (Real.exp (c * t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    rw [Submodule.coe_add, Pi.add_apply, torusLaplacian_val, hut]
    have hlc : ((-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) = ((-c : ℝ) : ℂ) := by
      congr 1; dsimp only [c]; ring
    rw [hlc]
    dsimp only [f]
    rw [← mul_assoc (Real.exp (-c * t) : ℂ), hexp1, one_mul, mul_assoc]
  rw [hderiv_eq] at hF_d
  refine hF_d.congr_of_eventuallyEq ?_ (hu_eq_F t ⟨hat.le, ht.2⟩)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)] with s hs1 hs2
  exact hu_eq_F s ⟨hs2, hs1.2⟩

/-- **Classical-to-mild conversion for smooth noise**: if $\xi_\varepsilon \in C^\infty$,
$u_0 \in \mathcal{C}^\alpha$, and $v$ is a classical solution of
$\partial_t v = \Delta v + v(\xi_\varepsilon - c_\varepsilon)$, then
$(v, v - v \prec (1 - \Delta)^{-1}\xi_\varepsilon)$ is a paracontrolled mild solution
(`IsPamMildSolution`) for the smooth enhanced noise. -/
theorem isPamMildSolution_of_classical_smooth {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T)
    {u₀ ξEps : TorusDistribution 2} (hξ : IsSmoothTorusDist ξEps) (cEps : ℝ)
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀)
    {v : ℝ → TorusDistribution 2}
    (hcl : IsPamClassicalSolution χ ϱ α T u₀ ξEps cEps v) :
    IsPamMildSolution χ ϱ α T u₀ ξEps
      (torusResonant χ ϱ (torusBesselInv ξEps) ξEps - TorusDistribution.ofRealConst cEps)
      v (fun t ↦ v t - torusParaproduct χ ϱ (v t) (torusBesselInv ξEps)) := by
  have hα0 : 0 < α := by linarith
  let X : TorusDistribution 2 := torusBesselInv ξEps
  let ΞEps : TorusDistribution 2 :=
    torusResonant χ ϱ X ξEps - TorusDistribution.ofRealConst cEps
  let w : ℝ → TorusDistribution 2 :=
    fun s ↦ torusProduct χ ϱ (v s) (ξEps - TorusDistribution.ofRealConst cEps)
  let vS : ℝ → TorusDistribution 2 := fun t ↦ v t - torusParaproduct χ ϱ (v t) X
  obtain ⟨Mw, hMw, hw_bd, hw_cont, hw_has⟩ :=
    smooth_product_cont_and_bd hLP hα0 hα_hi hξ cEps hcl.1 hcl.2.1
  -- 1. Recover the Duhamel mild equation via the Fundamental Theorem of Calculus
  have hmild_w : ∀ t ∈ Set.Icc 0 T,
      v t = torusHeatSemigroup t u₀ + torusDuhamelIntegral w t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [hcl.2.2.2.2.1, torusHeatSemigroup_zero, torusDuhamelIntegral_zero_time, add_zero]
    · ext k
      let c : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
      let g : ℝ → ℂ := fun s ↦ (Real.exp (c * s) : ℂ) * (v s).val k
      let f : ℝ → ℂ := fun s ↦ (Real.exp (c * s) : ℂ) * (w s).val k
      have hv_cont_k : ContinuousOn (fun s ↦ (v s).val k) (Set.Icc 0 T) :=
        continuousOn_val_of_isContOnTorusBesov hLP (hcl.2.2.1 (α / 2) (by linarith)) k
      have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn).mul
          (hv_cont_k.mono (Set.Icc_subset_Icc_right ht.2))
      have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (f s) s := by
        intro s hs
        have hdv_w := hcl.2.2.2.2.2 s ⟨hs.1, hs.2.le.trans ht.2⟩ k
        have hdv : HasDerivAt (fun r ↦ (v r).val k)
            ((torusLaplacian (v s) + w s).val k) s :=
          hdv_w.hasDerivAt (Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2.trans_le ht.2⟩) Set.Ioo_subset_Ioc_self)
        have hprod := (hasDerivAt_ofReal_exp_mul c s).mul hdv
        have heq : (c : ℂ) * (Real.exp (c * s) : ℂ) * (v s).val k +
            (Real.exp (c * s) : ℂ) * (torusLaplacian (v s) + w s).val k = f s := by
          rw [Submodule.coe_add, Pi.add_apply, torusLaplacian_val]
          have hlc : ((-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 : ℝ) : ℂ) = -(c : ℂ) := by
            dsimp only [c]; push_cast; ring
          rw [hlc]; dsimp only [f]; ring
        rwa [heq] at hprod
      have hf_int : IntervalIntegrable f volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          (integrableOn_exp_mul_of_hasTorusDuhamel (hw_has t ht) k)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hf_int
      rw [intervalIntegral.integral_of_le ht.1] at hftc
      have hg0 : g 0 = u₀.val k := by
        dsimp only [g]; rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, hcl.2.2.2.2.1]
      rw [hg0] at hftc
      have hmul := congr_arg ((Real.exp (-c * t) : ℂ) * ·) hftc
      have hexp1 : (Real.exp (-c * t) : ℂ) * (Real.exp (c * t) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero,
          Complex.ofReal_one]
      have hgt : (Real.exp (-c * t) : ℂ) * (g t - u₀.val k) =
          (v t).val k - (Real.exp (-c * t) : ℂ) * u₀.val k := by
        dsimp only [g]; rw [mul_sub, ← mul_assoc, hexp1, one_mul]
      rw [hgt, ← integral_const_mul] at hmul
      have hduh_eq : (torusDuhamelIntegral w t).val k =
          ∫ s in Set.Ioc 0 t, (Real.exp (-c * t) : ℂ) * f s := by
        rw [torusDuhamelIntegral_val (hw_has t ht) k]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [f]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          show (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s) : ℝ) = -c * t + c * s by
            dsimp only [c]; ring]
      rw [Submodule.coe_add, Pi.add_apply, torusHeatSemigroup_val, max_eq_left ht.1, hduh_eq]
      have hct : (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * t : ℝ) = -c * t := by
        dsimp only [c]; ring
      rw [hct]
      exact eq_add_of_sub_eq' hmul.symm
  -- 2. `C^{2α}` continuity and weighted bound for `vS t = e^{tΔ} u₀ + I(w)(t) - v t ≺ X`
  have hX_sm : IsSmoothTorusDist X := isSmoothTorusDist_torusBesselInv hξ
  have hX2 : MemTorusBesovHolder χ ϱ (2 * α) X := hX_sm.memTorusBesovHolder hLP (2 * α)
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (2 * α)
  obtain ⟨Mv, hMv, hv_bd⟩ := hcl.1
  have hpara_cont : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T)
      (fun t ↦ torusParaproduct χ ϱ (v t) X) := by
    refine ⟨fun t ht ↦ (hPara (hcl.2.1.1 t ht) hX2).1, fun t ht ↦ ?_⟩
    have h0 : Tendsto
        (fun s ↦ Cp * torusBesovNorm χ ϱ α (v s - v t) * torusBesovNorm χ ϱ (2 * α) X)
        (𝓝[Set.Ioc 0 T] t) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hcl.2.1.2 t ht).const_mul Cp).mul_const (torusBesovNorm χ ϱ (2 * α) X)
    exact squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.norm_of_nonneg (torusBesovNorm_nonneg _ _ _ _),
        ← torusParaproduct_sub_left hLP (hcl.2.1.1 s hs) (hcl.2.1.1 t ht) hX2]
      exact (hPara ((hcl.2.1.1 s hs).sub (hcl.2.1.1 t ht)) hX2).2) h0
  have hheat_cont : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T)
      (fun t ↦ torusHeatSemigroup t u₀) := by
    have h := isContOnTorusBesov_heat_Ioc hLP (γ := α) hα0.le hT hu₀
    rwa [show α + α = 2 * α by ring] at h
  have hduh_cont : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T) (torusDuhamelIntegral w) :=
    IsContOnTorusBesov.mono_exponent (by linarith : 2 * α ≤ α + 2)
      (isContOnTorusBesov_duhamel_Ioc_gain2 hLP (γ := 0) le_rfl one_pos hT hMw hw_cont
        fun s hs ↦ by
          rw [neg_zero, Real.rpow_zero, mul_one]; exact (hw_bd s ⟨hs.1.le, hs.2⟩).2)
  have hvS_cont : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T) vS :=
    ((hheat_cont.add hduh_cont).sub hpara_cont).congr fun t ht ↦ by
      dsimp only [vS]; rw [hmild_w t ⟨ht.1.le, ht.2⟩]
  have hvS_bdd : BddAbove ((fun t : ℝ ↦ t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (vS t)) ''
      Set.Ioc 0 T) := by
    obtain ⟨Ch, _, hHeat⟩ := exists_heat_boundedPair_const hLP hα_lo hα_hi hT
    obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
    let M_s : ℝ := Ch * torusBesovNorm χ ϱ α u₀ +
      T ^ (α / 2) * ((2 : ℝ) ^ (2 - α) * (Cg2 * (T + 1) * Mw)) +
      T ^ (α / 2) * (Cp * Mv * torusBesovNorm χ ϱ (2 * α) X)
    refine ⟨M_s, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_leT : t ^ (α / 2) ≤ T ^ (α / 2) := Real.rpow_le_rpow ht.1.le ht.2 (by linarith)
    have hP1 := (hHeat hT le_rfl hu₀).1.2.2 t ht
    have hP2_hi := hG2 hLP α ht.1.le hMw (hw_has t ⟨ht.1.le, ht.2⟩)
      fun s hs ↦ hw_bd s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hP2_mem : MemTorusBesovHolder χ ϱ (2 * α) (torusDuhamelIntegral w t) :=
      hP2_hi.1.mono (by linarith : 2 * α ≤ α + 2)
    have hP2_bd : torusBesovNorm χ ϱ (2 * α) (torusDuhamelIntegral w t) ≤
        (2 : ℝ) ^ (2 - α) * (Cg2 * (T + 1) * Mw) := by
      have hm := torusBesovNorm_le_of_le (by linarith : 2 * α ≤ α + 2) hP2_hi.1
      rw [show α + 2 - 2 * α = 2 - α by ring] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (hP2_hi.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hCg2.le) hMw))
        (by positivity))
    have hP3 := hPara (hv_bd t ⟨ht.1.le, ht.2⟩).1 hX2
    have hP3_bd : torusBesovNorm χ ϱ (2 * α) (torusParaproduct χ ϱ (v t) X) ≤
        Cp * Mv * torusBesovNorm χ ϱ (2 * α) X :=
      hP3.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv_bd t ⟨ht.1.le, ht.2⟩).2 hCp.le)
        (torusBesovNorm_nonneg _ _ _ _))
    have hvS_eq : vS t = torusHeatSemigroup t u₀ + torusDuhamelIntegral w t -
        torusParaproduct χ ϱ (v t) X := by
      dsimp only [vS]; rw [hmild_w t ⟨ht.1.le, ht.2⟩]
    dsimp only
    rw [hvS_eq]
    have htr := (torusBesovNorm_sub_le (2 * α) (hP1.1.add hP2_mem) hP3.1).trans
      (add_le_add (torusBesovNorm_add_le (2 * α) hP1.1 hP2_mem) le_rfl)
    have hmul_tr := mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg ht.1.le (α / 2))
    have h2 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (torusDuhamelIntegral w t) ≤
        T ^ (α / 2) * ((2 : ℝ) ^ (2 - α) * (Cg2 * (T + 1) * Mw)) :=
      mul_le_mul ht_leT hP2_bd (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg hT.le _)
    have h3 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (torusParaproduct χ ϱ (v t) X) ≤
        T ^ (α / 2) * (Cp * Mv * torusBesovNorm χ ϱ (2 * α) X) :=
      mul_le_mul ht_leT hP3_bd (torusBesovNorm_nonneg _ _ _ _) (Real.rpow_nonneg hT.le _)
    dsimp only [M_s]
    linarith [hmul_tr, hP1.2, h2, h3]
  -- 3. Assemble all 8 conjuncts of `IsPamMildSolution`
  have hpara : ∀ t ∈ Set.Ioc 0 T, v t = torusParaproduct χ ϱ (v t) X + vS t := fun t _ ↦ by
    dsimp only [vS]; abel
  refine ⟨hcl.1, hcl.2.1, hcl.2.2.1, fun hu₀_lit _ ↦ hcl.2.2.2.1 hu₀_lit,
    hvS_cont, hvS_bdd, hpara, fun t ht ↦ ?_⟩
  have heq_on : Set.EqOn w
      (fun s ↦ pamRenormalizedProduct χ ϱ X ξEps ΞEps (v s) (v s) (vS s)) (Set.Ioc 0 t) := by
    intro s hs
    have hsO : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact (pamRenormalizedProduct_eq_smooth_pam hLP hα_lo hα_hi cEps hξ
      (hcl.2.1.1 s hsO) (hvS_cont.1 s hsO) (hpara s hsO)).symm
  refine ⟨hasTorusDuhamelIntegral_congr heq_on (hw_has t ht), ?_⟩
  rw [← torusDuhamelIntegral_congr heq_on (hw_has t ht)]
  exact hmild_w t ht

end SmoothClassicalEquiv

/-! ### Section 2: Complete Proof of `pam_paracontrolled_wellPosedness` -/

section PamWellPosednessProof

/-- Complete proof under standard Lean axioms of all three parts of
`ProbabilityTheory.pam_paracontrolled_wellPosedness` (global existence and uniqueness, quantitative
local Lipschitz stability, and classical approximation + mollifier-independent convergence). -/
theorem pam_paracontrolled_wellPosedness_proof {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) :
    ∃ S SSharp : TorusDistribution 2 → TorusDistribution 2 → TorusDistribution 2 →
        ℝ → TorusDistribution 2,
      (∀ u₀ ξ Ξ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
          IsPamMildSolution χ ϱ α T u₀ ξ Ξ (S u₀ ξ Ξ) (SSharp u₀ ξ Ξ) ∧
          ∀ v vSharp : ℝ → TorusDistribution 2,
            IsPamMildSolution χ ϱ α T u₀ ξ Ξ v vSharp →
              Set.EqOn v (S u₀ ξ Ξ) (Set.Icc 0 T) ∧
              Set.EqOn vSharp (SSharp u₀ ξ Ξ) (Set.Ioc 0 T)) ∧
      (∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 < L ∧ ∀ u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂ : TorusDistribution 2,
        MemTorusBesovHolder χ ϱ α u₁ → IsPamEnhancedNoise χ ϱ α ξ₁ Ξ₁ →
        MemTorusBesovHolder χ ϱ α u₂ → IsPamEnhancedNoise χ ϱ α ξ₂ Ξ₂ →
        torusBesovNorm χ ϱ α u₁ ≤ R → torusBesovNorm χ ϱ (α - 2) ξ₁ ≤ R →
        torusBesovNorm χ ϱ (2 * α - 2) Ξ₁ ≤ R → torusBesovNorm χ ϱ α u₂ ≤ R →
        torusBesovNorm χ ϱ (α - 2) ξ₂ ≤ R → torusBesovNorm χ ϱ (2 * α - 2) Ξ₂ ≤ R →
        ∀ t ∈ Set.Icc 0 T,
          MemTorusBesovHolder χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ∧
          torusBesovNorm χ ϱ α (S u₁ ξ₁ Ξ₁ t - S u₂ ξ₂ Ξ₂ t) ≤
            L * pamEnhancedDist χ ϱ α u₁ ξ₁ Ξ₁ u₂ ξ₂ Ξ₂) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (u₀ ξ Ξ : TorusDistribution 2),
        IsRadialSmoothMollifier 2 φ → MemTorusBesovHolder χ ϱ α u₀ →
        HasPamEnhancedNoise χ ϱ φ α ξ Ξ →
          (∃ uEps : ℝ → ℝ → TorusDistribution 2, ∀ ε : ℝ, 0 < ε →
            IsPamClassicalSolution χ ϱ α T u₀ (torusMollify φ ε ξ)
              (pamWickConstant φ ε) (uEps ε)) ∧
          ∀ vEps : ℝ → ℝ → TorusDistribution 2,
            (∀ᶠ ε in 𝓝[Set.Ioi 0] 0, IsPamClassicalSolution χ ϱ α T u₀
              (torusMollify φ ε ξ) (pamWickConstant φ ε) (vEps ε)) →
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, ∀ t ∈ Set.Icc 0 T,
              torusBesovNorm χ ϱ α (vEps ε t - S u₀ ξ Ξ t) < δ := by
  obtain ⟨S, SSharp, hpart1, hpart2⟩ := pam_global_wellPosedness_parts12 hLP hα_lo hα_hi hT
  refine ⟨S, SSharp, hpart1, hpart2, fun φ u₀ ξ Ξ hφ hu₀ hHas ↦ ?_⟩
  constructor
  · -- Existence of classical solutions for every `ε > 0`
    refine ⟨fun ε ↦ S u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ), fun ε hε ↦ ?_⟩
    have hsm : IsSmoothTorusDist (torusMollify φ ε ξ) := isSmoothTorusDist_torusMollify hφ hε ξ
    have hEε : IsPamEnhancedNoise χ ϱ α (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) := by
      rw [pamRenormResonant_apply]
      exact isPamEnhancedNoise_smooth hLP hα_lo hα_hi hsm (pamWickConstant φ ε)
    have hmild := (hpart1 u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) hu₀ hEε).1
    rw [pamRenormResonant_apply] at hmild
    exact isPamClassicalSolution_of_mild_smooth hLP hα_lo hα_hi hT hsm (pamWickConstant φ ε) hmild
  · -- Convergence of any family of classical solutions as `ε → 0⁺`
    intro vEps hvEps δ hδ
    let R₀ : ℝ := max (max (torusBesovNorm χ ϱ α u₀) (torusBesovNorm χ ϱ (α - 2) ξ))
      (torusBesovNorm χ ϱ (2 * α - 2) Ξ)
    let R : ℝ := R₀ + 1
    have hu₀R : torusBesovNorm χ ϱ α u₀ ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
    have hξR : torusBesovNorm χ ϱ (α - 2) ξ ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hΞR : torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R₀ := le_max_right _ _
    have hR : 0 < R := by
      have h0 : 0 ≤ torusBesovNorm χ ϱ (2 * α - 2) Ξ := torusBesovNorm_nonneg _ _ _ _
      dsimp only [R]; linarith
    obtain ⟨L, hL, hLip⟩ := hpart2 R hR
    let η : ℝ := min 1 (δ / (2 * L))
    have hη : 0 < η := lt_min one_pos (div_pos hδ (by linarith))
    have hξ_ev : ∀ᶠ ε in 𝓝[Set.Ioi 0] 0,
        torusBesovNorm χ ϱ (α - 2) (torusMollify φ ε ξ - ξ) < η := by
      have h := (Metric.tendsto_nhds.mp hHas.2.1) η hη
      filter_upwards [h] with ε hε
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hε
    have hΞ_ev : ∀ᶠ ε in 𝓝[Set.Ioi 0] 0,
        torusBesovNorm χ ϱ (2 * α - 2) (pamRenormResonant χ ϱ φ ε ξ - Ξ) < η := by
      have h := (Metric.tendsto_nhds.mp hHas.2.2) η hη
      filter_upwards [h] with ε hε
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hε
    filter_upwards [self_mem_nhdsWithin, hvEps, hξ_ev, hΞ_ev] with ε hε hcl hξ_lt hΞ_lt
    have hsm : IsSmoothTorusDist (torusMollify φ ε ξ) := isSmoothTorusDist_torusMollify hφ hε ξ
    have hEε : IsPamEnhancedNoise χ ϱ α (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) := by
      rw [pamRenormResonant_apply]
      exact isPamEnhancedNoise_smooth hLP hα_lo hα_hi hsm (pamWickConstant φ ε)
    have hmild := isPamMildSolution_of_classical_smooth hLP hα_lo hα_hi hT hsm
      (pamWickConstant φ ε) hu₀ hcl
    rw [← pamRenormResonant_apply] at hmild
    have heq := ((hpart1 u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) hu₀ hEε).2
      (vEps ε) _ hmild).1
    have bu₀ : torusBesovNorm χ ϱ α u₀ ≤ R := by dsimp only [R]; linarith
    have bξ : torusBesovNorm χ ϱ (α - 2) ξ ≤ R := by dsimp only [R]; linarith
    have bΞ : torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R := by dsimp only [R]; linarith
    have hη1 : η ≤ 1 := min_le_left _ _
    have bξε : torusBesovNorm χ ϱ (α - 2) (torusMollify φ ε ξ) ≤ R := by
      have htri := torusBesovNorm_add_le (α - 2) (hEε.1.sub hHas.1.1) hHas.1.1
      rw [sub_add_cancel] at htri
      dsimp only [R]; linarith
    have bΞε : torusBesovNorm χ ϱ (2 * α - 2) (pamRenormResonant χ ϱ φ ε ξ) ≤ R := by
      have htri := torusBesovNorm_add_le (2 * α - 2) (hEε.2.2.sub hHas.1.2.2) hHas.1.2.2
      rw [sub_add_cancel] at htri
      dsimp only [R]; linarith
    intro t ht
    rw [heq ht]
    have hlip := (hLip u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) u₀ ξ Ξ
      hu₀ hEε hu₀ hHas.1 bu₀ bξε bΞε bu₀ bξ bΞ t ht).2
    have hdist : pamEnhancedDist χ ϱ α u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ)
        u₀ ξ Ξ < δ / L := by
      rw [pamEnhancedDist_apply, sub_self, torusBesovNorm_zero, zero_add]
      have hηδ : η ≤ δ / (2 * L) := min_le_right _ _
      have h2η : 2 * η ≤ δ / L := by
        calc 2 * η ≤ 2 * (δ / (2 * L)) := by linarith
          _ = δ / L := by field_simp [hL.ne']
      linarith
    calc torusBesovNorm χ ϱ α
          (S u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ) t - S u₀ ξ Ξ t)
        ≤ L * pamEnhancedDist χ ϱ α u₀ (torusMollify φ ε ξ) (pamRenormResonant χ ϱ φ ε ξ)
            u₀ ξ Ξ := hlip
      _ < L * (δ / L) := mul_lt_mul_of_pos_left hdist hL
      _ = δ := mul_div_cancel₀ δ hL.ne'

end PamWellPosednessProof

end

end ProbabilityTheory
