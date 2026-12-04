module

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.BoundedSymmetricDomain.ReinhardtBasis

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustion
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Pseudoconvex Reinhardt Domains and the Holomorphic Bergman Factor

Characterization of pseudoconvex Reinhardt domains in $\mathbb{C}^n$ via logarithmic convexity and
weak relative completeness (Jarnicki--Pflug), identification of the Reinhardt multiplication shadow
$\widetilde{\Omega} = \{z \odot \bar{w} : z, w \in \Omega\}$ with the Reinhardt square
$\Omega^{(2)}$, and holomorphicity and zero-set correspondence for the Bergman kernel holomorphic
factor $k_\Omega$.

## Main declarations

* `Complex.IsWeaklyRelativelyComplete` and coordinate-update / complete-Reinhardt API.
* `Complex.isPseudoconvex_iff_isLogConvex_and_isWeaklyRelativelyComplete` and its
  `EuclideanSpace ℂ ι` corollary.
* `Complex.reinhardtProdMap`, `Complex.reinhardtMulShadow`, `Complex.reinhardtPower`,
  `Complex.reinhardtPower_two_subset_reinhardtMulShadow`, and
  `Complex.reinhardtMulShadow_eq_reinhardtPower_two`.
* `Complex.reinhardtHolomorphicFactor`, `Complex.bergmanKernel_eq_reinhardtHolomorphicFactor`,
  `Complex.differentiableOn_reinhardtHolomorphicFactor`,
  `Complex.differentiableOn_reinhardtHolomorphicFactor_mulShadow`,
  `Complex.bergmanKernel_zeroSet_eq_preimage_reinhardtHolomorphicFactor`, and
  `Complex.exists_bergmanKernel_eq_zero_iff_exists_reinhardtHolomorphicFactor_eq_zero`.
* Examples and sharpness results on Euclidean unit balls, `lShapedReinhardt 1 2`, and the
  punctured unit bidisc.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Pointwise Real

namespace Complex

/-! ### Weakly Relatively Complete Reinhardt Domains -/

section WeaklyRelativelyComplete

variable {ι : Type*}

/-- A set `Ω : Set (ι → ℂ)` is *weakly relatively complete* (also called *c-complete*) if whenever
`Ω` meets the `j`-th coordinate hyperplane `{w | w j = 0}`, every point `z ∈ Ω` remains in `Ω`
after replacing its `j`-th coordinate by `0`. -/
def IsWeaklyRelativelyComplete (Ω : Set (ι → ℂ)) : Prop :=
  ∀ j : ι, (∃ w ∈ Ω, w j = 0) → ∀ z ∈ Ω, ∃ z' ∈ Ω, z' j = 0 ∧ ∀ i ≠ j, z' i = z i

/-- Definitional unfolding of `Complex.IsWeaklyRelativelyComplete`. -/
theorem isWeaklyRelativelyComplete_def (Ω : Set (ι → ℂ)) :
    IsWeaklyRelativelyComplete Ω =
      (∀ j : ι, (∃ w ∈ Ω, w j = 0) → ∀ z ∈ Ω, ∃ z' ∈ Ω, z' j = 0 ∧ ∀ i ≠ j, z' i = z i) := by
  rw [IsWeaklyRelativelyComplete]

/-- Characterization of `Complex.IsWeaklyRelativelyComplete`. -/
theorem isWeaklyRelativelyComplete_iff {Ω : Set (ι → ℂ)} :
    IsWeaklyRelativelyComplete Ω ↔
      ∀ j : ι, (∃ w ∈ Ω, w j = 0) → ∀ z ∈ Ω, ∃ z' ∈ Ω, z' j = 0 ∧ ∀ i ≠ j, z' i = z i := by
  rw [IsWeaklyRelativelyComplete]

/-- Coordinate-update characterization of `Complex.IsWeaklyRelativelyComplete`. -/
theorem isWeaklyRelativelyComplete_iff_update [DecidableEq ι] {Ω : Set (ι → ℂ)} :
    IsWeaklyRelativelyComplete Ω ↔
      ∀ j : ι, (∃ w ∈ Ω, w j = 0) → ∀ z ∈ Ω, Function.update z j 0 ∈ Ω := by
  rw [isWeaklyRelativelyComplete_iff]
  refine ⟨fun h j hw z hz ↦ ?_, fun h j hw z hz ↦ ⟨_, h j hw z hz, Function.update_self j 0 z,
    fun i hij ↦ Function.update_of_ne hij 0 z⟩⟩
  obtain ⟨z', hz', hz'j, hz'i⟩ := h j hw z hz
  convert hz' using 1
  ext i; by_cases hij : i = j
  · subst hij; simp [hz'j]
  · simp [Function.update_of_ne hij, hz'i i hij]

/-- Updating a coordinate that `Ω` meets to `0` preserves membership in a weakly relatively complete
set. -/
theorem IsWeaklyRelativelyComplete.update_mem [DecidableEq ι] {Ω : Set (ι → ℂ)}
    (h : IsWeaklyRelativelyComplete Ω) {j : ι} (hw : ∃ w ∈ Ω, w j = 0) {z : ι → ℂ} (hz : z ∈ Ω) :
    Function.update z j 0 ∈ Ω :=
  (isWeaklyRelativelyComplete_iff_update.mp h) j hw z hz

/-- Every complete Reinhardt set is weakly relatively complete. -/
theorem IsCompleteReinhardt.isWeaklyRelativelyComplete {Ω : Set (ι → ℂ)}
    (h : IsCompleteReinhardt Ω) : IsWeaklyRelativelyComplete Ω := by
  classical
  rw [isWeaklyRelativelyComplete_iff_update]
  intro j _ z hz
  refine (isCompleteReinhardt_iff.mp h) hz fun i ↦ ?_
  by_cases hij : i = j <;> simp [hij]

private lemma IsWeaklyRelativelyComplete.zero_coords_mem [DecidableEq ι] {Ω : Set (ι → ℂ)}
    (h : IsWeaklyRelativelyComplete Ω) (S : Finset ι) (hS : ∀ j ∈ S, ∃ w ∈ Ω, w j = 0)
    {z : ι → ℂ} (hz : z ∈ Ω) : (fun i ↦ if i ∈ S then 0 else z i) ∈ Ω := by
  induction S using Finset.induction_on generalizing z with
  | empty => simpa using hz
  | @insert j s hjs ih =>
    convert h.update_mem (hS j (Finset.mem_insert_self j s))
      (ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)) hz) using 1
    ext i; by_cases hij : i = j <;> simp [hij]

private lemma exists_perturbed_ne_zero [Finite ι] {Ω : Set (ι → ℂ)} (hΩ_open : IsOpen Ω)
    {z : ι → ℂ} (hz : z ∈ Ω) : ∃ w ∈ Ω, (∀ i, w i ≠ 0) ∧ ∀ i, z i ≠ 0 → w i = z i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ_open z hz
  refine ⟨fun i ↦ if z i = 0 then ((ε / 2 : ℝ) : ℂ) else z i,
    hε_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hε_pos).2 fun i ↦ by
      split_ifs with hzi
      · rw [hzi, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε_pos).le]
        exact half_lt_self hε_pos
      · simpa using hε_pos)),
    fun i ↦ by dsimp only; split_ifs with hzi
               · exact Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne'
               · exact hzi,
    fun i hzi ↦ ite_eq_right_iff.mpr fun h ↦ (hzi h).elim⟩

end WeaklyRelativelyComplete

/-! ### Characterization of Pseudoconvex Reinhardt Domains -/

section PseudoconvexReinhardt

variable {ι : Type*}

private lemma isPlurisubharmonicOn_re_sq :
    IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((ζ.re ^ 2 - ζ.im ^ 2 : ℝ) : EReal)) univ := by
  refine (isPlurisubharmonicOn_coe_iff (by fun_prop)).2 fun z _ v _ ↦ ?_
  have hdiff : DiffContOnCl ℂ (fun ζ : ℂ ↦ (z + ζ • v) ^ 2) (ball (0 : ℂ) |(1 : ℝ)|) :=
    ((differentiable_const z).add (differentiable_id.smul_const v)).pow 2 |>.diffContOnCl
  have hint : CircleIntegrable (fun ζ : ℂ ↦ (z + ζ • v) ^ 2) 0 1 :=
    (hdiff.continuousOn.mono (by
      rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall)).circleIntegrable (by positivity)
  have havg := Complex.reCLM.circleAverage_comp_comm hint
  rw [hdiff.circleAverage, show (Complex.reCLM ∘ fun ζ : ℂ ↦ (z + ζ • v) ^ 2) =
      fun ζ : ℂ ↦ (z + ζ • v).re ^ 2 - (z + ζ • v).im ^ 2 by ext ζ; simp [sq, Complex.mul_re],
    show Complex.reCLM ((z + (0 : ℂ) • v) ^ 2) = z.re ^ 2 - z.im ^ 2 by
      simp [sq, Complex.mul_re]] at havg
  exact havg.ge

private lemma le_of_strip_subharmonic {u : ℂ → ℝ} {M B : ℝ}
    (hu_cont : ContinuousOn u {ζ : ℂ | 0 ≤ ζ.re ∧ ζ.re ≤ 1})
    (hu_psh : IsPlurisubharmonicOn (fun ζ ↦ (u ζ : EReal)) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1})
    (hu_bdd : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → u ζ ≤ B)
    (hu_bdry : ∀ ζ : ℂ, (ζ.re = 0 ∨ ζ.re = 1) → u ζ ≤ M)
    {ζ₀ : ℂ} (h0 : 0 ≤ ζ₀.re) (h1 : ζ₀.re ≤ 1) : u ζ₀ ≤ M := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (1 + ζ₀.im ^ 2)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  let R : ℝ := max (|ζ₀.im| + 1) (Real.sqrt (max 0 ((B - M) / ε)) + 1)
  have hR_im : |ζ₀.im| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_sq : B - M ≤ ε * R ^ 2 := by
    have h1' : (B - M) / ε ≤ R ^ 2 := (le_max_right 0 _).trans <| by
      rw [← Real.sq_sqrt (le_max_left 0 _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans (by linarith) (le_max_right _ _)) 2
    exact ((div_le_iff₀ hε_pos).mp h1').trans_eq (mul_comm _ _)
  let K : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ ζ.re ≤ 1 ∧ -R ≤ ζ.im ∧ ζ.im ≤ R}
  have hK_comp : IsCompact K := by
    rw [show K = Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) by
      ext ζ; simp only [K, mem_ofPred_eq, mem_image, mem_prod, mem_Icc]
      exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨(ζ.re, ζ.im), ⟨⟨a, b⟩, ⟨c, d⟩⟩, Complex.ext rfl rfl⟩,
        fun ⟨⟨x, y⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩ ↦ by subst h; simp [a, b, c, d]⟩]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hζ₀_K : ζ₀ ∈ K := ⟨h0, h1, (abs_le.mp hR_im.le).1, (abs_le.mp hR_im.le).2⟩
  have hK_open_sub : {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1 ∧ -R < ζ.im ∧ ζ.im < R} ⊆ interior K :=
    interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))))
  have hint_sub : interior K ⊆ {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} := fun ζ hζ ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior ζ hζ
    have hlt := half_lt_self hr_pos
    have hm1 : (ζ - ((r / 2 : ℝ) : ℂ)) ∈ K := interior_subset (hr_sub (by
      simp [Metric.mem_ball, abs_of_pos hr_pos, hlt]))
    have hm2 : (ζ + ((r / 2 : ℝ) : ℂ)) ∈ K := interior_subset (hr_sub (by
      simp [Metric.mem_ball, abs_of_pos hr_pos, hlt]))
    have h1' := hm1.1; have h2' := hm2.2.1; simp at h1' h2'; exact ⟨by linarith, by linarith⟩
  let v : ℂ → ℝ := fun ζ ↦ u ζ + ε * (ζ.re ^ 2 - ζ.im ^ 2)
  have hv_cont : ContinuousOn v K :=
    (hu_cont.mono fun _ (h : _ ∈ K) ↦ ⟨h.1, h.2.1⟩).add (by fun_prop)
  have hv_psh : IsPlurisubharmonicOn (fun ζ ↦ (v ζ : EReal)) (interior K) :=
    ((hu_psh.mono hint_sub).add
      ((isPlurisubharmonicOn_re_sq.mono (subset_univ _)).const_mul hε_pos.le)).congr fun _ _ ↦ by
      simp [v, EReal.coe_add, EReal.coe_mul]
  obtain ⟨z₁, hz₁_fr, hz₁_max⟩ := hv_psh.exists_mem_frontier_forall_le hK_comp ⟨ζ₀, hζ₀_K⟩
    (ContinuousOn.upperSemicontinuousOn
      (EReal.continuous_coe_iff.mpr continuous_id |>.comp_continuousOn hv_cont))
  have hz₁_K : z₁ ∈ K := hK_comp.isClosed.frontier_subset hz₁_fr
  have hz₁_le : v z₁ ≤ M + ε := by
    have hcases : (z₁.re = 0 ∨ z₁.re = 1) ∨ (z₁.im = -R ∨ z₁.im = R) := by
      by_contra h; push Not at h
      exact hz₁_fr.2 (hK_open_sub ⟨lt_of_le_of_ne hz₁_K.1 (Ne.symm h.1.1),
        lt_of_le_of_ne hz₁_K.2.1 h.1.2, lt_of_le_of_ne hz₁_K.2.2.1 (Ne.symm h.2.1),
        lt_of_le_of_ne hz₁_K.2.2.2 h.2.2⟩)
    have hre_sq : z₁.re ^ 2 ≤ 1 := by nlinarith [hz₁_K.1, hz₁_K.2.1]
    rcases hcases with hre | him
    · have := hu_bdry z₁ hre; dsimp only [v]; nlinarith [sq_nonneg z₁.im]
    · have := hu_bdd z₁ hz₁_K.1 hz₁_K.2.1
      have hsq : z₁.im ^ 2 = R ^ 2 := by rcases him with h | h <;> simp [h]
      dsimp only [v]; nlinarith
  have hζ₀_le : v ζ₀ ≤ M + ε := (EReal.coe_le_coe_iff.mp (hz₁_max ζ₀ hζ₀_K)).trans hz₁_le
  have hε_eq : ε * (1 + ζ₀.im ^ 2) = δ := div_mul_cancel₀ δ (by positivity)
  dsimp only [v] at hζ₀_le; nlinarith [sq_nonneg ζ₀.re]

private lemma isPlurisubharmonicOn_comp_pi_contDiffOn [Fintype ι] {U : Set ℂ} (hU : IsOpen U)
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {f : ℂ → (ι → ℂ)} (hf : ContDiffOn ℂ 2 f U)
    (hf_maps : MapsTo f U Ω) {ψ : (ι → ℂ) → ℝ} (hψ_cont : ContinuousOn ψ Ω)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω) :
    IsPlurisubharmonicOn (fun ζ ↦ (ψ (f ζ) : EReal)) U := by
  let e : (ι → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin (Fintype.card ι)) :=
    ((LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (Fintype.equivFin ι)).toContinuousLinearEquiv).trans
      (WithLp.linearEquiv 2 ℂ (Fin (Fintype.card ι) → ℂ)).symm.toContinuousLinearEquiv
  have heΩ_open : IsOpen (e '' Ω) := e.toHomeomorph.isOpen_image.mpr hΩ
  have he_pre : e.symm ⁻¹' Ω = e '' Ω := by
    ext y; simp only [mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
      fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, e.symm_apply_apply]; exact hz⟩
  have hu_psh : IsPlurisubharmonicOn (fun y ↦ (ψ (e.symm y) : EReal)) (e '' Ω) := by
    rw [← he_pre]
    exact hψ_psh.comp_continuousLinearMap (e.symm : EuclideanSpace ℂ (Fin (Fintype.card ι)) →L[ℂ] _)
  exact (isPlurisubharmonicOn_comp_contDiffOn hU heΩ_open (e.contDiff.comp_contDiffOn hf)
    (fun ζ hζ ↦ ⟨f ζ, hf_maps hζ, rfl⟩)
    (hψ_cont.comp e.symm.continuous.continuousOn (by rw [← he_pre]; exact mapsTo_preimage _ _))
    hu_psh).congr fun _ _ ↦ by simp

private lemma psi_update_le_of_circle_le [Fintype ι] [DecidableEq ι] {Ω : Set (ι → ℂ)}
    {ψ : (ι → ℂ) → ℝ} (hψ_cont : ContinuousOn ψ Ω)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω) {z : ι → ℂ} {j : ι} {r M : ℝ}
    (hr : 0 < r) (hdisc : ∀ ζ ∈ closedBall (0 : ℂ) r, Function.update z j ζ ∈ Ω)
    (hbdry : ∀ ζ : ℂ, ‖ζ‖ = r → ψ (Function.update z j ζ) ≤ M)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) r) : ψ (Function.update z j ζ) ≤ M := by
  let L : ℂ →L[ℂ] (ι → ℂ) := ContinuousLinearMap.single ℂ (fun _ : ι ↦ ℂ) j
  let z₀ : ι → ℂ := Function.update z j 0
  have hL_eq : ∀ w : ℂ, L w + z₀ = Function.update z j w := fun w ↦ by
    ext k; by_cases hkj : k = j <;> simp [L, z₀, hkj, Pi.single_eq_of_ne]
  have hdisc' : ∀ w ∈ closedBall (0 : ℂ) r, L w + z₀ ∈ Ω := fun w hw ↦ hL_eq w ▸ hdisc w hw
  obtain ⟨ζ₁, hζ₁_fr, hζ₁_max⟩ :=
    ((hψ_psh.comp_continuousLinearMap_add_const L z₀).mono fun w hw ↦
      hdisc' w (interior_subset hw)).exists_mem_frontier_forall_le
      (isCompact_closedBall 0 r) ⟨0, Metric.mem_closedBall_self hr.le⟩
      (ContinuousOn.upperSemicontinuousOn (EReal.continuous_coe_iff.mpr continuous_id
        |>.comp_continuousOn
          (hψ_cont.comp (L.continuous.add continuous_const).continuousOn hdisc')))
  rw [frontier_closedBall (0 : ℂ) hr.ne'] at hζ₁_fr
  have h1 : ψ (L ζ + z₀) ≤ ψ (L ζ₁ + z₀) := EReal.coe_le_coe_iff.mp (hζ₁_max ζ hζ)
  rw [hL_eq, hL_eq] at h1
  exact h1.trans (hbdry ζ₁ (by simpa using hζ₁_fr))

private lemma exists_max_on_exp_torus {Ω : Set (ι → ℂ)} (hΩ_reinh : IsReinhardt Ω)
    {ψ : (ι → ℂ) → ℝ} (hψ_cont : ContinuousOn ψ Ω) {c : Icc (0 : ℝ) 1 → (ι → ℝ)}
    (hc_cont : Continuous c) (hc_mem : ∀ s, c s ∈ logProfile Ω) :
    ∃ M : ℝ, ∀ s : Icc (0 : ℝ) 1, ∀ z : ι → ℂ, (∀ i, ‖z i‖ = Real.exp (c s i)) → ψ z ≤ M := by
  let T : Set (ι → ℂ) := univ.pi fun _ : ι ↦ sphere (0 : ℂ) 1
  let Φ : (Icc (0 : ℝ) 1) × (ι → ℂ) → (ι → ℂ) := fun p i ↦ p.2 i * (Real.exp (c p.1 i) : ℂ)
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_snd).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_apply i).comp (hc_cont.comp continuous_fst))))
  have hsub : Φ '' (univ ×ˢ T) ⊆ Ω := by
    rintro _ ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
    refine (isReinhardt_iff.mp hΩ_reinh) (mem_logProfile_iff.mp (hc_mem s)) fun i ↦ ?_
    have hui : ‖u i‖ = 1 := by simpa using hu i (mem_univ i)
    simp [Φ, hui]
  obtain ⟨zM, _, hzM⟩ :=
    ((isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1)).image
      hΦ_cont).exists_isMaxOn
      ⟨_, ⟨(⟨0, left_mem_Icc.mpr zero_le_one⟩, fun _ ↦ 1), ⟨mem_univ _, fun _ _ ↦ by simp⟩, rfl⟩⟩
      (hψ_cont.mono hsub)
  refine ⟨ψ zM, fun s z hz ↦ hzM ⟨(s, fun i ↦ z i / (Real.exp (c s i) : ℂ)),
    ⟨mem_univ _, fun i _ ↦ ?_⟩, by ext i; simp [Φ]⟩⟩
  rw [mem_sphere_zero_iff_norm, norm_div, hz i, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), div_self (Real.exp_ne_zero _)]

private lemma isLogConvex_of_isPseudoconvex [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_psc : IsPseudoconvex Ω) : IsLogConvex Ω := by
  obtain ⟨_, ψ, hψ_cont, hψ_psh, hψ_comp⟩ := isPseudoconvex_iff.mp hΩ_psc
  rw [isLogConvex_iff, convex_iff_segment_subset]; intro a ha b hb
  have hlog_open : IsOpen (logProfile Ω) := isOpen_logProfile hΩ_open
  obtain ⟨γ, hγ⟩ := ((hlog_open.isConnected_iff_isPathConnected).mp
    (isConnected_logProfile_of_isReinhardt hΩ_open hΩ_reinh hΩ_conn)).joinedIn a ha b hb
  let β : ℝ → (ι → ℝ) := fun s ↦ γ (Set.projIcc 0 1 zero_le_one s)
  have hβ_cont : Continuous β := γ.continuous.comp continuous_projIcc
  have hβ0 : β 0 = a := by simp [β, Set.projIcc_left]
  have hβ1 : β 1 = b := by simp [β, Set.projIcc_right]
  obtain ⟨M, hM⟩ := exists_max_on_exp_torus hΩ_reinh hψ_cont (c := fun s : Icc (0 : ℝ) 1 ↦ β s.1)
    (hβ_cont.comp continuous_subtype_val) fun s ↦ hγ _
  let S : Set (Icc (0 : ℝ) 1) :=
    {s | ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • β s.1 ∈ logProfile Ω}
  have h0S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := fun t _ ↦ by
    rwa [show (1 - t) • a + t • β 0 = a by rw [hβ0, ← add_smul]; simp]
  have hS_open : IsOpen S := isOpen_iff_eventually.mpr fun s₀ hs₀ ↦
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦
      (by fun_prop : Continuous fun p : (Icc (0 : ℝ) 1) × ℝ ↦
        (1 - p.2) • a + p.2 • β p.1.1).continuousAt.eventually (hlog_open.mem_nhds (hs₀ t ht))
  have hS_bound : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (fun i ↦ (Real.exp ((1 - t) * a i + t * β s.1 i) : ℂ)) ∈ {z ∈ Ω | ψ z ≤ M} := by
    intro s hs t ht
    let f : ℂ → (ι → ℂ) := fun ζ i ↦ Complex.exp ((1 - ζ) * (a i : ℂ) + ζ * (β s.1 i : ℂ))
    have hf_norm : ∀ ζ : ℂ, ∀ i : ι,
        ‖f ζ i‖ = Real.exp ((1 - ζ.re) * a i + ζ.re * β s.1 i) := fun ζ i ↦ by
      rw [Complex.norm_exp]; congr 1; simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
    have hf_maps : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → f ζ ∈ Ω := fun ζ h0 h1 ↦
      (isReinhardt_iff.mp hΩ_reinh) (mem_logProfile_iff.mp (hs ζ.re ⟨h0, h1⟩)) fun i ↦ by
        rw [hf_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]; rfl
    obtain ⟨B, hB⟩ := exists_max_on_exp_torus hΩ_reinh hψ_cont
      (c := fun r : Icc (0 : ℝ) 1 ↦ (1 - r.1) • a + r.1 • β s.1) (by fun_prop) fun r ↦ hs r.1 r.2
    have hle := le_of_strip_subharmonic
      (hψ_cont.comp (continuous_pi fun i ↦ by fun_prop).continuousOn fun ζ hζ ↦ hf_maps ζ hζ.1 hζ.2)
      (isPlurisubharmonicOn_comp_pi_contDiffOn
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)) hΩ_open
        (ContDiff.contDiffOn (contDiff_pi.mpr fun i ↦ Complex.contDiff_exp.comp
          (((contDiff_const.sub contDiff_id).mul contDiff_const).add
            (contDiff_id.mul contDiff_const))))
        (fun ζ hζ ↦ hf_maps ζ hζ.1.le hζ.2.le) hψ_cont hψ_psh)
      (fun ζ h0 h1 ↦ hB ⟨ζ.re, h0, h1⟩ (f ζ) fun i ↦ hf_norm ζ i)
      (fun ζ hζ ↦ hζ.elim
        (fun hre ↦ hM ⟨0, left_mem_Icc.mpr zero_le_one⟩ (f ζ) fun i ↦ by simp [hf_norm, hre, hβ0])
        (fun hre ↦ hM s (f ζ) fun i ↦ by simp [hf_norm, hre]))
      (by simp [ht.1] : 0 ≤ (t : ℂ).re) (by simp [ht.2] : (t : ℂ).re ≤ 1)
    have hft : f (t : ℂ) = fun i ↦ (Real.exp ((1 - t) * a i + t * β s.1 i) : ℂ) := by
      ext i; dsimp only [f]; rw [Complex.ofReal_exp]; push_cast; rfl
    exact ⟨mem_logProfile_iff.mp (hs t ht), hft ▸ hle⟩
  have hS_closed : IsClosed S := closure_subset_iff_isClosed.mp fun s₀ hs₀ t ht ↦
    mem_logProfile_iff.mpr ((hψ_comp M).isClosed.closure_subset
      (closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hS_bound s hs t ht)
        (image_closure_subset_closure_image (continuous_pi fun i ↦ by fun_prop)
          ⟨s₀, hs₀, rfl⟩))).1
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0S⟩
  rw [segment_eq_image]; rintro _ ⟨t, ht, rfl⟩
  have h1S : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := hS_univ.symm ▸ mem_univ _
  simpa [hβ1] using h1S t ht

private lemma isWeaklyRelativelyComplete_of_isPseudoconvex [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_psc : IsPseudoconvex Ω) (hΩ_log : IsLogConvex Ω) :
    IsWeaklyRelativelyComplete Ω := by
  classical
  obtain ⟨_, ψ, hψ_cont, hψ_psh, hψ_comp⟩ := isPseudoconvex_iff.mp hΩ_psc
  rw [isWeaklyRelativelyComplete_iff_update]; intro j ⟨p, hpΩ, hpj⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hΩ_open p hpΩ
  let ρ₀ : ℝ := ε / 4
  have hρ₀_pos : 0 < ρ₀ := by positivity
  let a : ι → ℂ := fun k ↦ if k = j then 0 else if p k = 0 then (ρ₀ : ℂ) else p k
  have ha_ne : ∀ k ≠ j, a k ≠ 0 := fun k hkj ↦ by
    simp only [a, ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]
    split_ifs with hpk
    · exact Complex.ofReal_ne_zero.mpr hρ₀_pos.ne'
    · exact hpk
  have ha_disc : ∀ ζ : ℂ, ‖ζ‖ ≤ ρ₀ → Function.update a j ζ ∈ Ω := fun ζ hζ ↦
    hε_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hε_pos).2 fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self, hpj, dist_zero_right]; dsimp only [ρ₀] at hζ
        linarith
      · simp only [Function.update_of_ne hkj, a, ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]
        split_ifs with hpk
        · simp only [hpk, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ₀_pos.le]
          dsimp only [ρ₀]; linarith
        · simpa using hε_pos))
  have h_punc_disc : ∀ q ∈ puncturedReinhardt Ω,
      ∀ ζ ∈ closedBall (0 : ℂ) ‖q j‖, Function.update q j ζ ∈ Ω := by
    intro q hq
    obtain ⟨hqΩ, hqne⟩ := mem_puncturedReinhardt_iff.mp hq
    let x₀ : ι → ℝ := fun k ↦ if k = j then Real.log ρ₀ else Real.log ‖a k‖
    let x₁ : ι → ℝ := fun k ↦ Real.log ‖q k‖
    have hx₀ : x₀ ∈ logProfile Ω := mem_logProfile_iff.mpr <| (isReinhardt_iff.mp hΩ_reinh)
      (ha_disc (ρ₀ : ℂ) (by simp [abs_of_pos hρ₀_pos])) fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [x₀, Real.exp_log hρ₀_pos, abs_of_pos hρ₀_pos]
        · simp [x₀, hkj, Real.exp_log (norm_pos_iff.mpr (ha_ne k hkj))]
    have hx₁ : x₁ ∈ logProfile Ω := mem_logProfile_iff.mpr <| (isReinhardt_iff.mp hΩ_reinh) hqΩ
      fun k ↦ by simp [x₁, Real.exp_log (norm_pos_iff.mpr (hqne k))]
    let r : ℝ → ℝ := fun t ↦ Real.exp ((1 - t) * x₀ j + t * x₁ j)
    let c : ℝ → (ι → ℂ) := fun t k ↦ (Real.exp ((1 - t) * x₀ k + t * x₁ k) : ℂ)
    have hr_pos : ∀ t : ℝ, 0 < r t := fun _ ↦ Real.exp_pos _
    let Ψ : (Icc (0 : ℝ) 1) × ℂ → (ι → ℂ) :=
      fun p ↦ Function.update (c p.1.1) j ((r p.1.1 : ℂ) * p.2)
    have hΨ_cont : Continuous Ψ := continuous_pi fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp only [Ψ, Function.update_self]; fun_prop
      · simp only [Ψ, Function.update_of_ne hkj, c]; fun_prop
    obtain ⟨M, hM⟩ := exists_max_on_exp_torus hΩ_reinh hψ_cont
      (c := fun t : Icc (0 : ℝ) 1 ↦ (1 - t.1) • x₀ + t.1 • x₁) (by fun_prop)
      fun t ↦ (isLogConvex_iff.mp hΩ_log) hx₀ hx₁ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    let T : Set (Icc (0 : ℝ) 1) := {t | ∀ w ∈ closedBall (0 : ℂ) 1, Ψ (t, w) ∈ Ω}
    have h0T : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := fun w hw ↦ by
      have hr0 : r 0 = ρ₀ := by simp [r, x₀, Real.exp_log hρ₀_pos]
      have hwn : ‖(r 0 : ℂ) * w‖ ≤ ρ₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos 0).le, hr0]
        have hw1 : ‖w‖ ≤ 1 := by simpa using hw
        nlinarith
      refine (isReinhardt_iff.mp hΩ_reinh) (ha_disc ((r 0 : ℂ) * w) hwn) fun k ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [Ψ]
      · simp [Ψ, c, x₀, hkj, Real.exp_log (norm_pos_iff.mpr (ha_ne k hkj))]
    have hT_open : IsOpen T := isOpen_iff_eventually.mpr fun t₀ ht₀ ↦
      (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun w hw ↦
        hΨ_cont.continuousAt.eventually (hΩ_open.mem_nhds (ht₀ w hw))
    have hdiv : ∀ (t : ℝ) {ζ : ℂ}, ‖ζ‖ ≤ r t → ζ / (r t : ℂ) ∈ closedBall (0 : ℂ) 1 :=
      fun t ζ hζ ↦ by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos t).le]
        exact (div_le_one (hr_pos t)).mpr hζ
    have hT_closed : IsClosed T := closure_subset_iff_isClosed.mp fun t₀ ht₀ w hw ↦ by
      have hsub : (fun t : Icc (0 : ℝ) 1 ↦ Ψ (t, w)) '' T ⊆ {z ∈ Ω | ψ z ≤ M} := by
        rintro _ ⟨t, ht, rfl⟩
        have hne_r : (r t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos t.1).ne'
        refine ⟨ht w hw, psi_update_le_of_circle_le hψ_cont hψ_psh (hr_pos t.1)
          (fun ζ hζ ↦ by
            simpa [Ψ, mul_div_cancel₀ _ hne_r] using ht _ (hdiv t.1 (by simpa using hζ)))
          (fun ζ hζ ↦ hM t _ fun k ↦ by
            by_cases hkj : k = j
            · subst hkj; simpa [r] using hζ
            · rw [Function.update_of_ne hkj]; dsimp only [c]
              rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]; rfl)
          (by simp only [mem_closedBall_zero_iff] at hw ⊢
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos t.1).le]
              nlinarith [hr_pos t.1])⟩
      exact ((hψ_comp M).isClosed.closure_subset (closure_mono hsub
        (image_closure_subset_closure_image (hΨ_cont.comp (continuous_id.prodMk continuous_const))
          ⟨t₀, ht₀, rfl⟩))).1
    have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hT_univ : T = univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ ⟨_, h0T⟩
    intro ζ hζ
    have h1T : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := hT_univ.symm ▸ mem_univ _
    have hr1 : r 1 = ‖q j‖ := by simp [r, x₁, Real.exp_log (norm_pos_iff.mpr (hqne j))]
    have hζ1 : ‖ζ‖ ≤ r 1 := hr1.symm ▸ (mem_closedBall_zero_iff.mp hζ)
    refine (isReinhardt_iff.mp hΩ_reinh) (h1T _ (hdiv 1 hζ1)) fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [Ψ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr_pos 1).ne')]
    · simp [Ψ, Function.update_of_ne hkj, c, x₁, Real.exp_log (norm_pos_iff.mpr (hqne k))]
  intro q hqΩ
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open q hqΩ
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hcb_sub : closedBall q δ' ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  let Γ : (ι → ℂ) × ℂ → (ι → ℂ) := fun p ↦ Function.update p.1 j (p.2 * p.1 j)
  have hΓ_cont : Continuous Γ := continuous_pi fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [Γ, Function.update_self]
      exact continuous_snd.mul ((continuous_apply k).comp continuous_fst)
    · simp only [Γ, Function.update_of_ne hkj]; exact (continuous_apply k).comp continuous_fst
  obtain ⟨zM, _, hzM⟩ :=
    (((isCompact_closedBall q δ').prod (isCompact_sphere 0 1)).image hΓ_cont).exists_isMaxOn
      ⟨_, ⟨(q, 1), ⟨Metric.mem_closedBall_self hδ'_pos.le, by simp⟩, rfl⟩⟩ (hψ_cont.mono <| by
        rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
        refine (isReinhardt_iff.mp hΩ_reinh) (hcb_sub hz) fun k ↦ ?_
        by_cases hkj : k = j
        · subst hkj; have hu1 : ‖u‖ = 1 := by simpa using hu
          simp [Γ, hu1]
        · simp [Γ, Function.update_of_ne hkj])
  let q_seq : ℕ → (ι → ℂ) := fun m k ↦
    if q k = 0 then ((min δ' (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) else q k
  have hq_seq_cb : ∀ m : ℕ, q_seq m ∈ closedBall q δ' := fun m ↦
    Metric.mem_closedBall.mpr ((dist_pi_le_iff hδ'_pos.le).2 fun k ↦ by
      simp only [q_seq]; split_ifs with hqk
      · rw [hqk, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (le_min hδ'_pos.le (by positivity))]; exact min_le_left _ _
      · simpa using hδ'_pos.le)
  have hq_seq_punc : ∀ m : ℕ, q_seq m ∈ puncturedReinhardt Ω := fun m ↦
    mem_puncturedReinhardt_iff.mpr ⟨hcb_sub (hq_seq_cb m), fun k ↦ by
      simp only [q_seq]; split_ifs with hqk
      · exact Complex.ofReal_ne_zero.mpr (lt_min hδ'_pos (by positivity)).ne'
      · exact hqk⟩
  have hq_seq_bound : ∀ m : ℕ, Function.update (q_seq m) j 0 ∈ {z ∈ Ω | ψ z ≤ ψ zM} := fun m ↦ by
    have hqm_ne : q_seq m j ≠ 0 := (mem_puncturedReinhardt_iff.mp (hq_seq_punc m)).2 j
    have hr_pos : 0 < ‖q_seq m j‖ := norm_pos_iff.mpr hqm_ne
    exact ⟨h_punc_disc _ (hq_seq_punc m) 0 (Metric.mem_closedBall_self hr_pos.le),
      psi_update_le_of_circle_le hψ_cont hψ_psh hr_pos (h_punc_disc _ (hq_seq_punc m))
        (fun ζ hζ ↦ hzM ⟨(q_seq m, ζ / q_seq m j), ⟨hq_seq_cb m, by
          simp [hζ, norm_ne_zero_iff.mpr hqm_ne]⟩, by simp [Γ, div_mul_cancel₀ _ hqm_ne]⟩)
        (Metric.mem_closedBall_self hr_pos.le)⟩
  have htend : Tendsto (fun m : ℕ ↦ Function.update (q_seq m) j 0) atTop
      (𝓝 (Function.update q j 0)) := tendsto_pi_nhds.mpr fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [Function.update_of_ne hkj, q_seq]; split_ifs with hqk
      · rw [hqk]
        have hmin : Tendsto (fun m : ℕ ↦ min δ' (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
          simpa [min_eq_right hδ'_pos.le] using
            (tendsto_const_nhds (x := δ')).min tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hmin
      · exact tendsto_const_nhds
  exact ((hψ_comp (ψ zM)).isClosed.mem_of_tendsto htend (Eventually.of_forall hq_seq_bound)).1

private lemma neg_ray_mem_logProfile [Finite ι] [DecidableEq ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_reinh : IsReinhardt Ω) (hΩ_log : IsLogConvex Ω)
    (hΩ_wrc : IsWeaklyRelativelyComplete Ω) {j : ι} (hj : ∃ w ∈ Ω, w j = 0)
    {x : ι → ℝ} (hx : x ∈ logProfile Ω) {t : ℝ} (ht : 0 ≤ t) :
    Function.update x j (x j - t) ∈ logProfile Ω := by
  cases nonempty_fintype ι
  let z : ι → ℂ := fun i ↦ (Real.exp (x i) : ℂ)
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.isOpen_iff.mp hΩ_open _ (hΩ_wrc.update_mem hj (mem_logProfile_iff.mp hx))
  let r : ℝ := min (ε / 2) (Real.exp (x j - t))
  have hr_pos : 0 < r := lt_min (half_pos hε_pos) (Real.exp_pos _)
  have hzrΩ : Function.update z j (r : ℂ) ∈ Ω := hε_sub (Metric.mem_ball.mpr <| by
    have hdist : dist (Function.update z j (r : ℂ)) (Function.update z j 0) = r := by
      rw [dist_eq_norm, show Function.update z j (r : ℂ) - Function.update z j 0 =
        Pi.single j (r : ℂ) by
          ext i; by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Pi.single_eq_of_ne],
        Pi.norm_single, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hdist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε_pos)))
  let y : ι → ℝ := Function.update x j (Real.log r)
  have hy : y ∈ logProfile Ω := mem_logProfile_iff.mpr <|
    (isReinhardt_iff.mp hΩ_reinh) hzrΩ fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [y, Real.exp_log hr_pos, abs_of_pos hr_pos]
      · simp [y, hij, z]
  have hy_le : y j ≤ x j - t := by
    simp only [y, Function.update_self]
    exact (Real.log_le_log hr_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  by_cases hxy : x j = y j
  · have ht0 : t = 0 := by linarith
    simpa [ht0] using hx
  · have hpos : 0 < x j - y j := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hxy).symm
    let lam : ℝ := t / (x j - y j)
    have hconv : (1 - lam) • x + lam • y ∈ logProfile Ω := (isLogConvex_iff.mp hΩ_log) hx hy
      (sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))) (div_nonneg ht hpos.le) (by ring)
    convert hconv using 1
    ext i; by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [hpos.ne']; ring
    · simp [y, hij]; ring

private def logHalfSpaces [Fintype ι] (Ω : Set (ι → ℂ)) : Set ((ι → ℝ) × ℝ) :=
  {p | ∀ x ∈ logProfile Ω, ∑ i, p.1 i * x i < p.2}

private noncomputable def monomialWeight [Fintype ι] (u : ι → ℝ) (c : ℝ) (z : ι → ℂ) : ℝ :=
  Real.exp (-c) * ∏ i : ι, ‖z i‖ ^ (u i)

private lemma halfSpace_nonneg [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_log : IsLogConvex Ω) (hΩ_wrc : IsWeaklyRelativelyComplete Ω)
    {u : ι → ℝ} {c : ℝ} (hp : (u, c) ∈ logHalfSpaces Ω)
    {j : ι} (hj : ∃ w ∈ Ω, w j = 0) : 0 ≤ u j := by
  classical
  obtain ⟨z₀, hz₀⟩ := nonempty_puncturedReinhardt_of_isOpen hΩ_open hΩ_ne
  obtain ⟨hz₀Ω, hz₀ne⟩ := mem_puncturedReinhardt_iff.mp hz₀
  let x₀ : ι → ℝ := fun i ↦ Real.log ‖z₀ i‖
  have hx₀ : x₀ ∈ logProfile Ω := mem_logProfile_iff.mpr <| (isReinhardt_iff.mp hΩ_reinh) hz₀Ω
    fun i ↦ by simp [x₀, Real.exp_log (norm_pos_iff.mpr (hz₀ne i))]
  by_contra hu; push Not at hu
  let t : ℝ := (c - ∑ i, u i * x₀ i) / (-u j) + 1
  have ht_pos : 0 < t := add_pos (div_pos (sub_pos.mpr (hp x₀ hx₀)) (neg_pos.mpr hu)) zero_lt_one
  have hray_lt := hp _ (neg_ray_mem_logProfile hΩ_open hΩ_reinh hΩ_log hΩ_wrc hj hx₀ ht_pos.le)
  have hsum : ∑ i, u i * Function.update x₀ j (x₀ j - t) i = (∑ i, u i * x₀ i) - u j * t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ u i * x₀ i) (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    ring
  have hut : -u j * t = c - ∑ i, u i * x₀ i + (-u j) := by
    dsimp only [t]; field_simp [hu.ne]; ring
  linarith

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, EReal.coe_add, ih]

private lemma isPlurisubharmonicOn_finset_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {α : Type*} (s : Finset α) {f : α → V → EReal} {U : Set V}
    (hf : ∀ a ∈ s, IsPlurisubharmonicOn (f a) U) :
    IsPlurisubharmonicOn (fun z ↦ ∑ a ∈ s, f a z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPlurisubharmonicOn_coe_const 0 U
  | @insert a s has ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).congr fun _ _ ↦ by
      simp [Finset.sum_insert has]

private lemma monomialWeight_nonneg [Fintype ι] (u : ι → ℝ) (c : ℝ) (z : ι → ℂ) :
    0 ≤ monomialWeight u c z :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

private lemma continuousOn_and_psh_monomialWeight [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_log : IsLogConvex Ω) (hΩ_wrc : IsWeaklyRelativelyComplete Ω)
    {u : ι → ℝ} {c : ℝ} (hp : (u, c) ∈ logHalfSpaces Ω) :
    ContinuousOn (monomialWeight u c) Ω ∧
      IsPlurisubharmonicOn (fun z ↦ (monomialWeight u c z : EReal)) Ω := by
  classical
  have hne_of_neg : ∀ i : ι, u i < 0 → ∀ z ∈ Ω, z i ≠ 0 := fun i hi z hz hzi ↦
    absurd (halfSpace_nonneg hΩ_open hΩ_ne hΩ_reinh hΩ_log hΩ_wrc hp ⟨z, hz, hzi⟩) (not_le.mpr hi)
  have hcont : ContinuousOn (monomialWeight u c) Ω :=
    continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ ↦ by
      by_cases hui : 0 ≤ u i
      · exact ((Real.continuous_rpow_const hui).comp
          (continuous_norm.comp (continuous_apply i : Continuous fun w : ι → ℂ ↦ w i))).continuousOn
      · exact fun z hz ↦ (((continuous_norm.comp
          (continuous_apply i : Continuous fun w : ι → ℂ ↦ w i)).continuousAt).rpow_const
          (Or.inl (norm_ne_zero_iff.mpr (hne_of_neg i (not_le.mp hui) z hz)))).continuousWithinAt)
  refine ⟨hcont, ?_⟩
  let g : ι → (ι → ℂ) → EReal := fun i z ↦
    if 0 < u i then (u i : EReal) * ENNReal.log (ENNReal.ofReal ‖z i‖)
    else if u i < 0 then ((-u i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖(z i)⁻¹‖) else 0
  have hg_psh : ∀ i : ι, IsPlurisubharmonicOn (g i) Ω := fun i ↦ by
    by_cases hp1 : 0 < u i
    · exact ((isPlurisubharmonicOn_log_ofReal_norm hΩ_open
        (differentiable_apply i).differentiableOn).const_mul hp1.le).congr
        fun _ _ ↦ by simp [g, hp1]
    · by_cases hp2 : u i < 0
      · exact ((isPlurisubharmonicOn_log_ofReal_norm hΩ_open
          (((differentiable_apply i).differentiableOn).inv (hne_of_neg i hp2))).const_mul
          (neg_nonneg.mpr hp2.le)).congr fun _ _ ↦ by simp [g, hp1, hp2]
      · exact (isPlurisubharmonicOn_coe_const 0 Ω).congr fun _ _ ↦ by simp [g, hp1, hp2]
  let L : (ι → ℂ) → EReal := fun z ↦ ((-c : ℝ) : EReal) + ∑ i : ι, g i z
  have hL_psh : IsPlurisubharmonicOn L Ω := (isPlurisubharmonicOn_coe_const (-c) Ω).add
    (isPlurisubharmonicOn_finset_sum Finset.univ fun i _ ↦ hg_psh i)
  have hmax_psh : ∀ k : ℕ, IsPlurisubharmonicOn
      (fun z ↦ ((max (monomialWeight u c z) (Real.exp (-(k : ℝ))) : ℝ) : EReal)) Ω := fun k ↦ by
    let φ : (ι → ℂ) → ℝ := fun z ↦ Real.log (max (monomialWeight u c z) (Real.exp (-(k : ℝ))))
    have hφ_cont : ContinuousOn φ Ω := (hcont.sup continuousOn_const).log fun _ _ ↦
      ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
    have hφ_eq : EqOn (fun z ↦ max (L z) ((-(k : ℝ) : ℝ) : EReal)) (fun z ↦ (φ z : EReal)) Ω := by
      intro z hz
      by_cases hzero : ∃ i : ι, 0 < u i ∧ z i = 0
      · obtain ⟨i₀, hi₀_pos, hi₀_z⟩ := hzero
        have hmw0 : monomialWeight u c z = 0 := by
          dsimp only [monomialWeight]
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp [hi₀_z, Real.zero_rpow hi₀_pos.ne']), mul_zero]
        have hL_bot : L z = ⊥ := by
          dsimp only [L]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            show g i₀ z = ⊥ by simp [g, hi₀_pos, hi₀_z, EReal.coe_mul_bot_of_pos hi₀_pos],
            EReal.bot_add, EReal.add_bot]
        simp [hL_bot, φ, hmw0, max_eq_right (Real.exp_pos _).le, Real.log_exp]
      · push Not at hzero
        have hgi_eq : ∀ i : ι, g i z = ((u i * Real.log ‖z i‖ : ℝ) : EReal) := fun i ↦ by
          by_cases hp1 : 0 < u i
          · simp only [g, ite_eq_left_iff.mpr fun h ↦ (h hp1).elim,
              ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (hzero i hp1)), ← EReal.coe_mul]
          · by_cases hp2 : u i < 0
            · simp only [g, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hp2).elim, norm_inv,
                ENNReal.log_ofReal_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne_of_neg i hp2 z hz))),
                Real.log_inv, ← EReal.coe_mul]; congr 1; ring
            · simp [g, le_antisymm (not_lt.mp hp1) (not_lt.mp hp2)]
        have hmw_eq : monomialWeight u c z = Real.exp (-c + ∑ i : ι, u i * Real.log ‖z i‖) := by
          dsimp only [monomialWeight]; rw [Real.exp_add, Real.exp_sum]; congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hu0 : u i = 0
          · simp [hu0]
          · have hzi : 0 < ‖z i‖ := norm_pos_iff.mpr <| (lt_or_gt_of_ne hu0).elim
              (fun h ↦ hne_of_neg i h z hz) (hzero i)
            rw [Real.rpow_def_of_pos hzi, mul_comm]
        have hL_eq : L z = ((Real.log (monomialWeight u c z) : ℝ) : EReal) := by
          dsimp only [L]
          simp only [hgi_eq, ← ereal_coe_finset_sum, ← EReal.coe_add, hmw_eq, Real.log_exp]
        dsimp only; rw [hL_eq, ← EReal.coe_strictMono.monotone.map_max]; congr 1; dsimp only [φ]
        rcases le_total (monomialWeight u c z) (Real.exp (-(k : ℝ))) with hle | hle
        · rw [max_eq_right hle, Real.log_exp, max_eq_right]
          exact (Real.log_le_log (hmw_eq.symm ▸ Real.exp_pos _) hle).trans_eq (Real.log_exp _)
        · rw [max_eq_left hle, max_eq_left]
          exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hle)
    exact (((hL_psh.max (isPlurisubharmonicOn_coe_const (-(k : ℝ)) Ω)).congr
      hφ_eq).comp_convexOn_monotone hφ_cont convexOn_exp Real.exp_monotone).2.congr fun z _ ↦ by
      dsimp only [φ]; rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))]
  refine (isPlurisubharmonicOn_iInf_of_antitone hmax_psh fun k z _ ↦
    EReal.coe_le_coe_iff.mpr (max_le_max_left _ (Real.exp_le_exp.mpr (by
      push_cast; linarith)))).congr fun z _ ↦ le_antisymm ?_
      (le_iInf fun _ ↦ EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  induction y using EReal.rec with
  | bot => exact absurd hy not_lt_bot
  | coe r =>
    have hr : monomialWeight u c z < r := EReal.coe_lt_coe_iff.mp hy
    obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log (r - monomialWeight u c z))
    have hexp_lt : Real.exp (-(k : ℝ)) < r - monomialWeight u c z := by
      rw [← Real.exp_log (sub_pos.mpr hr)]; exact Real.exp_lt_exp.mpr (by linarith)
    exact (iInf_le _ k).trans (EReal.coe_le_coe_iff.mpr
      (max_le hr.le (by linarith [monomialWeight_nonneg u c z])))
  | top => exact le_top

private lemma monomialWeight_bounds [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_log : IsLogConvex Ω) (hΩ_wrc : IsWeaklyRelativelyComplete Ω)
    {u : ι → ℝ} {c : ℝ} (hp : (u, c) ∈ logHalfSpaces Ω) {z : ι → ℂ} (hz : z ∈ Ω) :
    0 ≤ monomialWeight u c z ∧ monomialWeight u c z < 1 := by
  classical
  refine ⟨monomialWeight_nonneg u c z, ?_⟩
  by_cases hzero : ∃ i : ι, 0 < u i ∧ z i = 0
  · obtain ⟨i₀, hi₀_pos, hi₀_z⟩ := hzero
    have hmw0 : monomialWeight u c z = 0 := by
      dsimp only [monomialWeight]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by simp [hi₀_z, Real.zero_rpow hi₀_pos.ne']), mul_zero]
    linarith
  · push Not at hzero
    have hu_zero : ∀ i : ι, z i = 0 → u i = 0 := fun i hzi ↦
      le_antisymm (not_lt.mp fun h ↦ hzero i h hzi)
        (halfSpace_nonneg hΩ_open hΩ_ne hΩ_reinh hΩ_log hΩ_wrc hp ⟨z, hz, hzi⟩)
    obtain ⟨w, hwΩ, hw_ne, hw_eq⟩ := exists_perturbed_ne_zero hΩ_open hz
    have hlt := hp (fun i ↦ Real.log ‖w i‖) (mem_logProfile_iff.mpr <|
      (isReinhardt_iff.mp hΩ_reinh) hwΩ fun i ↦ by simp [Real.exp_log (norm_pos_iff.mpr (hw_ne i))])
    have hmw_eq : monomialWeight u c z = Real.exp (-c + ∑ i : ι, u i * Real.log ‖w i‖) := by
      dsimp only [monomialWeight]; rw [Real.exp_add, Real.exp_sum]; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hzi : z i = 0
      · simp [hu_zero i hzi]
      · rw [hw_eq i hzi, Real.rpow_def_of_pos (norm_pos_iff.mpr hzi), mul_comm]
    rw [hmw_eq, Real.exp_lt_one_iff]; linarith

private lemma continuousOn_and_psh_mul_pow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} {f : V → ℝ} (hf_cont : ContinuousOn f Ω) (hf_nn : ∀ z ∈ Ω, 0 ≤ f z)
    (hf_psh : IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω) {c : ℝ} (hc : 0 ≤ c) (p : ℕ) :
    ContinuousOn (fun z ↦ c * (f z) ^ p) Ω ∧
      IsPlurisubharmonicOn (fun z ↦ ((c * (f z) ^ p : ℝ) : EReal)) Ω := by
  let χ : ℝ → ℝ := fun t ↦ c * (max t 0) ^ p
  have hcomp := hf_psh.comp_convexOn_monotone hf_cont ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hpow := (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)) p).trans
      ((convexOn_pow p).2 (le_max_right x 0) (le_max_right y 0) ha hb hab)
    dsimp only [χ, smul_eq_mul] at hpow ⊢
    exact (mul_le_mul_of_nonneg_left hpow hc).trans_eq (by ring)⟩
    fun _ _ ht ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 ht) p) hc
  have heq : EqOn (fun z ↦ χ (f z)) (fun z ↦ c * (f z) ^ p) Ω := fun z hz ↦ by
    simp [χ, max_eq_left (hf_nn z hz)]
  exact ⟨hcomp.1.congr fun z hz ↦ (heq hz).symm,
    hcomp.2.congr fun z hz ↦ congrArg ((↑) : ℝ → EReal) (heq hz)⟩

private lemma exists_finsetMax_psh {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Finset α) {f : α → V → ℝ} {Ω K : Set V} {B : ℝ} (hB : 0 ≤ B)
    (hcont : ∀ a ∈ s, ContinuousOn (f a) Ω)
    (hpsh : ∀ a ∈ s, IsPlurisubharmonicOn (fun z ↦ (f a z : EReal)) Ω)
    (hK : ∀ a ∈ s, ∀ z ∈ K, f a z ≤ B) :
    ∃ g : V → ℝ, ContinuousOn g Ω ∧ (∀ z, 0 ≤ g z) ∧
      IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) Ω ∧
      (∀ z ∈ K, g z ≤ B) ∧ ∀ a ∈ s, ∀ z, f a z ≤ g z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, continuousOn_const, fun _ ↦ le_rfl,
      isPlurisubharmonicOn_coe_const 0 Ω, fun _ _ ↦ hB,
      fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | @insert a s has ih =>
    obtain ⟨g, hg_cont, hg_nn, hg_psh, hg_K, hg_ge⟩ := ih
      (fun b hb ↦ hcont b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hpsh b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hK b (Finset.mem_insert_of_mem hb))
    refine ⟨fun z ↦ max (f a z) (g z), (hcont a (Finset.mem_insert_self a s)).sup hg_cont,
      fun z ↦ le_max_of_le_right (hg_nn z),
      ((hpsh a (Finset.mem_insert_self a s)).max hg_psh).congr fun _ _ ↦
        EReal.coe_strictMono.monotone.map_max.symm,
      fun z hz ↦ max_le (hK a (Finset.mem_insert_self a s) z hz) (hg_K z hz), fun b hb z ↦
        (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ le_max_left _ _)
          fun hbs ↦ le_max_of_le_right (hg_ge b hbs z)⟩

private lemma exists_boundary_monomialWeight_eq_one [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_log : IsLogConvex Ω) (hΩ_wrc : IsWeaklyRelativelyComplete Ω)
    {y : ι → ℂ} (hy_not : y ∉ Ω) (hy_axes : ∀ j : ι, (∀ z ∈ Ω, z j ≠ 0) → y j ≠ 0) :
    ∃ p ∈ logHalfSpaces Ω,
      ContinuousAt (monomialWeight p.1 p.2) y ∧ monomialWeight p.1 p.2 y = 1 := by
  classical
  let A : Set (ι → ℝ) := {x | ∀ j : ι, y j ≠ 0 → x j = Real.log ‖y j‖}
  have hA_conv : Convex ℝ A := fun x₁ hx₁ x₂ hx₂ a b _ _ hab j hj ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₁ j hj, hx₂ j hj]
    rw [← add_mul, hab, one_mul]
  let xy : ι → ℝ := fun j ↦ if y j ≠ 0 then Real.log ‖y j‖ else 0
  have hdisj : Disjoint (logProfile Ω) A := Set.disjoint_left.mpr fun x hxC hxA ↦ by
    let S : Finset ι := Finset.univ.filter fun j ↦ y j = 0
    have hS : ∀ j ∈ S, ∃ w ∈ Ω, w j = 0 := fun j hj ↦ by
      by_contra h; push Not at h; exact hy_axes j h (Finset.mem_filter.mp hj).2
    refine hy_not ((isReinhardt_iff.mp hΩ_reinh)
      (hΩ_wrc.zero_coords_mem S hS (mem_logProfile_iff.mp hxC)) fun i ↦ ?_)
    by_cases hyi : y i = 0
    · simp [S, hyi]
    · simp [S, hyi, hxA i hyi, Real.exp_log (norm_pos_iff.mpr hyi)]
  obtain ⟨f, c₀, hf_lt, hf_ge⟩ :=
    geometric_hahn_banach_open (isLogConvex_iff.mp hΩ_log) (isOpen_logProfile hΩ_open) hA_conv hdisj
  let u : ι → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ x : ι → ℝ, f x = ∑ i : ι, u i * x i := fun x ↦ by
    conv_lhs => rw [show x = ∑ i : ι, x i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hu_zero : ∀ j : ι, y j = 0 → u j = 0 := fun j hj ↦ by
    by_contra hne
    have h1 := hf_ge (xy + ((c₀ - f xy - 1) / u j) • Pi.single j 1) fun k hk ↦ by
      simp [xy, hk, Pi.single_eq_of_ne (fun h : k = j ↦ hk (h ▸ hj))]
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1; linarith
  have hp : (u, f xy) ∈ logHalfSpaces Ω := fun x hx ↦
    (hf_eq x ▸ hf_lt x hx).trans_le (hf_ge xy fun j hj ↦ by simp [xy, hj])
  let U : Set (ι → ℂ) := ⋂ i ∈ Finset.univ.filter (fun i : ι ↦ y i ≠ 0), {z | z i ≠ 0}
  have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦ isOpen_ne.preimage (continuous_apply i)
  have hyU : y ∈ U := mem_iInter₂.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2
  refine ⟨(u, f xy), hp, (continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ ↦ by
    by_cases hyi : y i = 0
    · simp only [hu_zero i hyi, Real.rpow_zero]; exact continuousOn_const
    · refine fun z hz ↦ (((continuous_norm.comp
        (continuous_apply i : Continuous fun w : ι → ℂ ↦ w i)).continuousAt).rpow_const
        (Or.inl (norm_ne_zero_iff.mpr ?_))).continuousWithinAt
      exact mem_iInter₂.mp hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩)
    )).continuousAt (hU_open.mem_nhds hyU), ?_⟩
  dsimp only [monomialWeight]
  have hprod : ∏ i : ι, ‖y i‖ ^ u i = Real.exp (f xy) := by
    rw [hf_eq xy, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hyi : y i = 0
    · simp [hu_zero i hyi]
    · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hyi), mul_comm]; simp [xy, hyi]
  rw [hprod, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma isPseudoconvex_of_isLogConvex_and_isWeaklyRelativelyComplete [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt Ω)
    (hΩ_log : IsLogConvex Ω) (hΩ_wrc : IsWeaklyRelativelyComplete Ω) :
    IsPseudoconvex Ω := by
  classical
  by_cases hΩ_univ : Ω = univ
  · subst hΩ_univ; exact isPseudoconvex_univ
  have hΩ_ne : Ω.Nonempty := hΩ_conn.nonempty
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_univ
  let J₀ : Finset ι := Finset.univ.filter fun j ↦ ∀ z ∈ Ω, z j ≠ 0
  let K : ℕ → Set (ι → ℂ) := fun m ↦ {z | ‖z‖ ≤ (m : ℝ) ∧ 1 / ((m : ℝ) + 1) ≤ Metric.infDist z Ωᶜ}
  have hK_sub : ∀ m : ℕ, K m ⊆ Ω := fun m z hz ↦ not_not.mp
    ((hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mpr
      (lt_of_lt_of_le (by positivity) hz.2))
  have hK_comp : ∀ m : ℕ, IsCompact (K m) := fun m ↦ Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)),
      (Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)).mpr
        ⟨(m : ℝ), fun z hz ↦ by simpa [Metric.mem_closedBall] using hz.1⟩⟩
  let F : ℕ → Set (ι → ℂ) := fun m ↦
    frontier Ω ∩ ({y | ‖y‖ ≤ (m : ℝ)} ∩ ⋂ j ∈ J₀, {y | 1 / ((m : ℝ) + 1) ≤ ‖y j‖})
  have hF_comp : ∀ m : ℕ, IsCompact (F m) := fun m ↦ Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier.inter ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_biInter fun j _ ↦
        isClosed_le continuous_const (continuous_norm.comp (continuous_apply j)))),
      (Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)).mpr
        ⟨(m : ℝ), fun y hy ↦ by simpa [Metric.mem_closedBall] using hy.2.1⟩⟩
  have hstep : ∀ m : ℕ, ∃ gm : (ι → ℂ) → ℝ,
      ContinuousOn gm Ω ∧ (∀ z, 0 ≤ gm z) ∧
      IsPlurisubharmonicOn (fun z ↦ (gm z : EReal)) Ω ∧
      (∀ z ∈ K m, gm z ≤ (1 / 2 : ℝ) ^ m) ∧
      (∀ y ∈ F m, ∃ U : Set (ι → ℂ), IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, (m : ℝ) < gm z) := fun m ↦ by
    have hpt : ∀ y : F m, ∃ f : (ι → ℂ) → ℝ, ∃ U : Set (ι → ℂ),
        ContinuousOn f Ω ∧ IsPlurisubharmonicOn (fun z ↦ (f z : EReal)) Ω ∧
        (∀ z ∈ K m, f z ≤ (1 / 2 : ℝ) ^ m) ∧ IsOpen U ∧ y.1 ∈ U ∧ ∀ z ∈ U, (m : ℝ) < f z := by
      intro ⟨y, hyF⟩
      have hy_not : y ∉ Ω := by have := hyF.1; rw [hΩ_open.frontier_eq] at this; exact this.2
      have hy_axes : ∀ j : ι, (∀ z ∈ Ω, z j ≠ 0) → y j ≠ 0 := fun j hj ↦
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
          (mem_iInter₂.mp hyF.2.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
      obtain ⟨⟨u, c⟩, hp, hmw_at, hmw_one⟩ :=
        exists_boundary_monomialWeight_eq_one hΩ_open hΩ_reinh hΩ_log hΩ_wrc hy_not hy_axes
      obtain ⟨hmw_cont, hmw_psh⟩ :=
        continuousOn_and_psh_monomialWeight hΩ_open hΩ_ne hΩ_reinh hΩ_log hΩ_wrc hp
      obtain ⟨p, hp_Km⟩ : ∃ p : ℕ,
          ∀ z ∈ K m, ((m : ℝ) + 1) * (monomialWeight u c z) ^ p ≤ (1 / 2 : ℝ) ^ m := by
        rcases (K m).eq_empty_or_nonempty with hKe | hKne
        · exact ⟨1, fun _ hz ↦ (hKe ▸ hz).elim⟩
        · obtain ⟨zmax, hzmax, hmax⟩ := (hK_comp m).exists_isMaxOn hKne (hmw_cont.mono (hK_sub m))
          have hbd := monomialWeight_bounds hΩ_open hΩ_ne hΩ_reinh hΩ_log hΩ_wrc hp (hK_sub m hzmax)
          have ht0 : Tendsto (fun p : ℕ ↦ ((m : ℝ) + 1) * (monomialWeight u c zmax) ^ p) atTop
              (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hbd.1 hbd.2)
          obtain ⟨p, hp_le⟩ := eventually_atTop.mp
            (ht0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)))
          exact ⟨p, fun z hz ↦ (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (monomialWeight_nonneg u c z) (hmax hz) _) (by positivity)).trans
            (hp_le p le_rfl).le⟩
      let f : (ι → ℂ) → ℝ := fun z ↦ ((m : ℝ) + 1) * (monomialWeight u c z) ^ p
      obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp
        ((continuousAt_const.mul (hmw_at.pow p)).eventually
          (Ioi_mem_nhds (by simp [f, hmw_one] : (m : ℝ) < f y)))
      have hf_cp := continuousOn_and_psh_mul_pow hmw_cont (fun z _ ↦ monomialWeight_nonneg u c z)
        hmw_psh (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) p
      exact ⟨f, U, hf_cp.1, hf_cp.2, hp_Km, hU_open, hyU, fun _ hz ↦ hU_sub hz⟩
    choose f U hf_cont hf_psh hf_Km hU_open hyU hU_gt using hpt
    obtain ⟨s, hs⟩ := (hF_comp m).elim_finite_subcover U hU_open fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
    obtain ⟨gm, hgm_cont, hgm_nn, hgm_psh, hgm_K, hgm_ge⟩ := exists_finsetMax_psh s (by positivity)
      (fun a _ ↦ hf_cont a) (fun a _ ↦ hf_psh a) (fun a _ ↦ hf_Km a)
    exact ⟨gm, hgm_cont, hgm_nn, hgm_psh, hgm_K, fun y hy ↦ by
      obtain ⟨a, ha, hyUa⟩ := mem_iUnion₂.mp (hs hy)
      exact ⟨U a, hU_open a, hyUa, fun z hz ↦ (hU_gt a z hz).trans_le (hgm_ge a ha z)⟩⟩
  choose g hg_cont hg_nn hg_psh hg_Km hg_Fm using hstep
  have hcb_Km : ∀ z₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ closedBall z₀ r ⊆ Ω ∧
      ∃ M₀ : ℕ, ∀ m ≥ M₀, closedBall z₀ r ⊆ K m := fun z₀ hz₀ ↦ by
    let r : ℝ := Metric.infDist z₀ Ωᶜ / 2
    have hr_pos : 0 < r := half_pos
      ((hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp (not_not.mpr hz₀))
    have hdist : ∀ z ∈ closedBall z₀ r, r ≤ Metric.infDist z Ωᶜ := fun z hz ↦ by
      have htri := Metric.infDist_le_infDist_add_dist (x := z₀) (y := z) (s := Ωᶜ)
      have hdz : dist z₀ z ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      dsimp only [r] at hdz ⊢; linarith
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge (‖z₀‖ + r)
    obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨r, hr_pos, fun z hz ↦ not_not.mp ((hΩ_open.isClosed_compl.notMem_iff_infDist_pos
      hΩc_ne).mpr (hr_pos.trans_le (hdist z hz))), max M₁ M₂, fun m hm z hz ↦ ⟨?_, ?_⟩⟩
    · have hdz : ‖z - z₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      have hm1 : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left M₁ M₂).trans hm
      linarith [norm_sub_norm_le z z₀]
    · exact ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ((le_max_right M₁ M₂).trans hm) 1)).trans
        hM₂.le).trans (hdist z hz)
  have hsumm : ∀ z ∈ Ω, Summable fun m : ℕ ↦ g m z := fun z hz ↦ by
    obtain ⟨r, hr_pos, _, M₀, hM₀⟩ := hcb_Km z hz
    rw [← summable_nat_add_iff M₀]
    exact Summable.of_nonneg_of_le (fun _ ↦ hg_nn _ z) (fun m ↦ hg_Km (m + M₀) z
      (hM₀ (m + M₀) (Nat.le_add_left M₀ m) (Metric.mem_closedBall_self hr_pos.le)))
      (summable_geometric_two.comp_injective (add_left_injective M₀))
  let G : (ι → ℂ) → ℝ := fun z ↦ ∑' m : ℕ, g m z
  have hG_nn : ∀ z, 0 ≤ G z := fun z ↦ tsum_nonneg fun m ↦ hg_nn m z
  have hG_cont : ContinuousOn G Ω := fun z₀ hz₀ ↦ by
    obtain ⟨r, hr_pos, hcb_sub, M₀, hM₀⟩ := hcb_Km z₀ hz₀
    exact ((((continuousOn_finsetSum (Finset.range M₀) fun m _ ↦ (hg_cont m).mono hcb_sub).add
      (continuousOn_tsum (fun m ↦ (hg_cont (m + M₀)).mono hcb_sub)
        (summable_geometric_two.comp_injective (add_left_injective M₀)) fun m z hz ↦ by
          rw [Real.norm_of_nonneg (hg_nn _ z)]
          exact hg_Km (m + M₀) z (hM₀ (m + M₀) (Nat.le_add_left M₀ m) hz))).congr
      fun z hz ↦ (hsumm z (hcb_sub hz)).sum_add_tsum_nat_add M₀ |>.symm).continuousAt
      (Metric.closedBall_mem_nhds z₀ hr_pos)).continuousWithinAt
  have hG_psh : IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) Ω :=
    (isPlurisubharmonicOn_coe_iff hG_cont).2 fun z hz v hD ↦ by
      have hciG : CircleIntegrable (fun ζ ↦ G (z + ζ • v)) 0 1 :=
        ((hG_cont.comp (by fun_prop) fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩).mono
          (by simp [sphere_subset_closedBall])).circleIntegrable (by positivity)
      refine le_of_tendsto (hsumm z hz).hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
      have hSN_cont := continuousOn_finsetSum (Finset.range N) fun m _ ↦ hg_cont m
      have hSN_psh : IsPlurisubharmonicOn (fun w ↦ ((∑ m ∈ Finset.range N, g m w : ℝ) : EReal)) Ω :=
        (isPlurisubharmonicOn_finset_sum _ fun m _ ↦ hg_psh m).congr fun _ _ ↦
          (ereal_coe_finset_sum _ _).symm
      exact (hSN_psh.le_circleAverage hSN_cont hz hD).trans (Real.circleAverage_mono
        (((hSN_cont.comp (by fun_prop) fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩).mono
          (by simp [sphere_subset_closedBall])).circleIntegrable (by positivity)) hciG
        fun ζ hζ ↦ (hsumm _ (hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩)).sum_le_tsum
          (Finset.range N) fun m _ ↦ hg_nn m _)
  let ψ : (ι → ℂ) → ℝ := fun z ↦ (∑ i : ι, ‖z i‖ ^ 2) + (∑ j ∈ J₀, max 0 (-Real.log ‖z j‖)) + G z
  have hψ_cont : ContinuousOn ψ Ω :=
    ((continuousOn_finsetSum Finset.univ fun i _ ↦ by fun_prop).add
      (continuousOn_finsetSum J₀ fun j hj ↦ continuousOn_const.sup (ContinuousOn.neg
        (ContinuousOn.log (continuous_norm.comp (continuous_apply j)).continuousOn
          fun z hz ↦ norm_ne_zero_iff.mpr ((Finset.mem_filter.mp hj).2 z hz))))).add hG_cont
  refine isPseudoconvex_iff.mpr ⟨hΩ_open, ψ, hψ_cont, ?_, ?_⟩
  · have h1 : IsPlurisubharmonicOn (fun z : ι → ℂ ↦ ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : EReal)) Ω :=
      (isPlurisubharmonicOn_finset_sum Finset.univ fun i _ ↦
        (isPlurisubharmonicOn_norm_rpow hΩ_open (differentiable_apply i).differentiableOn
          two_pos).congr fun _ _ ↦ by simp).congr fun _ _ ↦ (ereal_coe_finset_sum _ _).symm
    have h2 : IsPlurisubharmonicOn
        (fun z : ι → ℂ ↦ ((∑ j ∈ J₀, max 0 (-Real.log ‖z j‖) : ℝ) : EReal)) Ω :=
      (isPlurisubharmonicOn_finset_sum J₀ fun j hj ↦ by
        have hne := (Finset.mem_filter.mp hj).2
        refine ((isPlurisubharmonicOn_coe_const 0 Ω).max (isPlurisubharmonicOn_log_ofReal_norm
          hΩ_open (((differentiable_apply j).differentiableOn).inv hne))).congr fun z hz ↦ ?_
        dsimp only; rw [Pi.inv_apply, norm_inv,
          ENNReal.log_ofReal_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne z hz))), Real.log_inv,
          ← EReal.coe_strictMono.monotone.map_max]).congr fun _ _ ↦ (ereal_coe_finset_sum _ _).symm
    exact ((h1.add h2).add hG_psh).congr fun _ _ ↦ by simp [ψ, EReal.coe_add]
  · intro M
    have hsq_nn : ∀ z : ι → ℂ, 0 ≤ ∑ i : ι, ‖z i‖ ^ 2 := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlog_nn : ∀ z : ι → ℂ, 0 ≤ ∑ j ∈ J₀, max 0 (-Real.log ‖z j‖) := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨closure_subset_iff_isClosed.mp fun y hy ↦ ?_,
      (Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)).mpr ⟨Real.sqrt (max 0 M), fun z hz ↦
        Metric.mem_closedBall.mpr ((dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i ↦ by
          have h1 := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖z k‖) (Finset.mem_univ i)
          have h2 : ‖z i‖ ^ 2 ≤ M := by
            have := hz.2; dsimp only [ψ] at this; linarith [hlog_nn z, hG_nn z]
          rw [Pi.zero_apply, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (z i))]
          exact Real.sqrt_le_sqrt (h2.trans (le_max_right 0 M)))⟩⟩
    obtain ⟨z_seq, hz_seq_mem, hz_seq_tend⟩ := mem_closure_iff_seq_limit.mp hy
    have hyΩ : y ∈ Ω := by
      by_contra hy_not
      by_cases h_axis : ∃ j ∈ J₀, y j = 0
      · obtain ⟨j, hj, hyj⟩ := h_axis
        have hlb : ∀ k : ℕ, Real.exp (-M) ≤ ‖z_seq k j‖ := fun k ↦ by
          have h1 := (le_max_right (0 : ℝ) (-Real.log ‖z_seq k j‖)).trans (Finset.single_le_sum
            (f := fun i ↦ max (0 : ℝ) (-Real.log ‖z_seq k i‖)) (fun _ _ ↦ le_max_left (0 : ℝ) _) hj)
          have h2 : -Real.log ‖z_seq k j‖ ≤ M := by
            have := (hz_seq_mem k).2; dsimp only [ψ] at this
            linarith [hsq_nn (z_seq k), hG_nn (z_seq k)]
          rw [← Real.exp_log (norm_pos_iff.mpr ((Finset.mem_filter.mp hj).2 _ (hz_seq_mem k).1))]
          exact Real.exp_le_exp.mpr (by linarith)
        have htend_j : Tendsto (fun k ↦ ‖z_seq k j‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, hyj] using
            ((continuous_norm.comp (continuous_apply j)).tendsto y).comp hz_seq_tend
        linarith [ge_of_tendsto htend_j (Eventually.of_forall hlb), Real.exp_pos (-M)]
      · push Not at h_axis
        have hy_fr : y ∈ frontier Ω := hΩ_open.frontier_eq.symm ▸
          ⟨closure_mono (fun _ (hz : _ ∈ {z ∈ Ω | ψ z ≤ M}) ↦ hz.1) hy, hy_not⟩
        obtain ⟨m₁, hm₁⟩ := exists_nat_ge (max M ‖y‖)
        choose n hn using fun j (hj : j ∈ J₀) ↦
          exists_nat_one_div_lt (norm_pos_iff.mpr (h_axis j hj))
        let m₂ : ℕ := J₀.sup fun j ↦ if h : j ∈ J₀ then n j h else 0
        let m : ℕ := max m₁ m₂
        have hyF : y ∈ F m := ⟨hy_fr, (le_max_right _ _).trans (hm₁.trans (by
            exact_mod_cast le_max_left m₁ m₂)), mem_iInter₂.mpr fun j hj ↦ by
          have hle1 : n j hj ≤ m₂ := by
            simpa [m₂, hj] using Finset.le_sup (f := fun i ↦ if h : i ∈ J₀ then n i h else 0) hj
          exact (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (hle1.trans (le_max_right m₁ m₂)) 1)).trans
            (hn j hj).le⟩
        obtain ⟨U, hU_open, hyU, hU_gt⟩ := hg_Fm m y hyF
        obtain ⟨k, hkU⟩ := (hz_seq_tend.eventually (hU_open.mem_nhds hyU)).exists
        have hG_gt : (m : ℝ) < G (z_seq k) :=
          (hU_gt _ hkU).trans_le ((hsumm _ (hz_seq_mem k).1).le_tsum m fun _ _ ↦ hg_nn _ _)
        have hM_le : M ≤ (m : ℝ) :=
          (le_max_left _ _).trans (hm₁.trans (by exact_mod_cast le_max_left m₁ m₂))
        have hkM := (hz_seq_mem k).2; dsimp only [ψ] at hkM
        linarith [hsq_nn (z_seq k), hlog_nn (z_seq k)]
    exact ⟨hyΩ, le_of_tendsto ((hψ_cont.continuousAt (hΩ_open.mem_nhds hyΩ)).tendsto.comp
      hz_seq_tend) (Eventually.of_forall fun k ↦ (hz_seq_mem k).2)⟩

/-- **Characterization of pseudoconvex Reinhardt domains** (Jarnicki--Pflug): a connected open
Reinhardt domain `Ω ⊆ ι → ℂ` (for finite `ι`) is pseudoconvex if and only if it is logarithmically
convex and weakly relatively complete. -/
theorem isPseudoconvex_iff_isLogConvex_and_isWeaklyRelativelyComplete [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt Ω) :
    IsPseudoconvex Ω ↔ IsLogConvex Ω ∧ IsWeaklyRelativelyComplete Ω := by
  refine ⟨fun hpsc ↦ ?_, fun ⟨hlog, hwrc⟩ ↦
    isPseudoconvex_of_isLogConvex_and_isWeaklyRelativelyComplete hΩ_open hΩ_conn hΩ_reinh hlog hwrc⟩
  have hlog := isLogConvex_of_isPseudoconvex hΩ_open hΩ_conn hΩ_reinh hpsc
  exact ⟨hlog, isWeaklyRelativelyComplete_of_isPseudoconvex hΩ_open hΩ_reinh hpsc hlog⟩

/-- **Characterization of pseudoconvex Reinhardt domains on `EuclideanSpace ℂ ι`**: a connected
open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι` is pseudoconvex if and only if `WithLp.ofLp '' Ω` is
logarithmically convex and weakly relatively complete. -/
theorem isPseudoconvex_euclideanSpace_iff_isLogConvex_and_isWeaklyRelativelyComplete [Fintype ι]
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) :
    IsPseudoconvex Ω ↔
      IsLogConvex (WithLp.ofLp '' Ω) ∧ IsWeaklyRelativelyComplete (WithLp.ofLp '' Ω) := by
  let e : EuclideanSpace ℂ ι ≃L[ℂ] (ι → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv
  have he : e '' Ω = WithLp.ofLp '' Ω := rfl
  rw [← isPseudoconvex_image_continuousLinearEquiv e, he]
  exact isPseudoconvex_iff_isLogConvex_and_isWeaklyRelativelyComplete
    (isOpen_image_ofLp_iff.mpr hΩ_open) (isConnected_image_ofLp_iff.mpr hΩ_conn) hΩ_reinh

end PseudoconvexReinhardt

/-! ### Reinhardt Multiplication Shadow and Reinhardt Powers -/

section ReinhardtShadow

variable {ι : Type*}

/-- Coordinatewise conjugate product `(z, w) ↦ (z i * conj (w i))` on `EuclideanSpace ℂ ι`. -/
def reinhardtProdMap (z w : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ z i * conj (w i)

/-- Definitional unfolding of `Complex.reinhardtProdMap`. -/
theorem reinhardtProdMap_def (z w : EuclideanSpace ℂ ι) :
    reinhardtProdMap z w = WithLp.toLp 2 fun i ↦ z i * conj (w i) := by
  rw [reinhardtProdMap]

/-- Coordinate evaluation of `Complex.reinhardtProdMap`. -/
@[simp, grind =]
theorem reinhardtProdMap_apply (z w : EuclideanSpace ℂ ι) (i : ι) :
    reinhardtProdMap z w i = z i * conj (w i) := by
  rw [reinhardtProdMap_def]

/-- The Reinhardt multiplication shadow `{z ⊙ conj w | z, w ∈ Ω}` of `Ω ⊆ EuclideanSpace ℂ ι`. -/
def reinhardtMulShadow (Ω : Set (EuclideanSpace ℂ ι)) : Set (EuclideanSpace ℂ ι) :=
  {t | ∃ z ∈ Ω, ∃ w ∈ Ω, t = reinhardtProdMap z w}

/-- Definitional unfolding of `Complex.reinhardtMulShadow`. -/
theorem reinhardtMulShadow_def (Ω : Set (EuclideanSpace ℂ ι)) :
    reinhardtMulShadow Ω = {t | ∃ z ∈ Ω, ∃ w ∈ Ω, t = reinhardtProdMap z w} := by
  rw [reinhardtMulShadow]

/-- Membership characterization of `Complex.reinhardtMulShadow`. -/
@[simp, grind =]
theorem mem_reinhardtMulShadow_iff {Ω : Set (EuclideanSpace ℂ ι)} {t : EuclideanSpace ℂ ι} :
    t ∈ reinhardtMulShadow Ω ↔ ∃ z ∈ Ω, ∃ w ∈ Ω, t = reinhardtProdMap z w := by
  rw [reinhardtMulShadow_def]; rfl

/-- The multiplication shadow of any Reinhardt subset of `EuclideanSpace ℂ ι` is Reinhardt. -/
theorem isReinhardt_reinhardtMulShadow {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ : IsReinhardt (WithLp.ofLp '' Ω)) :
    IsReinhardt (WithLp.ofLp '' reinhardtMulShadow Ω) := by
  classical
  rw [isReinhardt_image_ofLp_iff] at hΩ ⊢
  intro t t' ht hnorm
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_reinhardtMulShadow_iff.mp ht
  let z' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦
    if reinhardtProdMap z w i = 0 then z i else (t' i / reinhardtProdMap z w i) * z i
  have hz' : z' ∈ Ω := hΩ hz fun i ↦ by
    dsimp only [z']; split_ifs with hti
    · rfl
    · rw [norm_mul, norm_div, hnorm i, div_self (norm_ne_zero_iff.mpr hti), one_mul]
  refine mem_reinhardtMulShadow_iff.mpr ⟨z', hz', w, hw, ?_⟩
  ext i; simp only [reinhardtProdMap_apply, z']
  split_ifs with hti
  · have ht'0 : t' i = 0 := norm_eq_zero.mp ((hnorm i).trans (by simpa using hti))
    simpa [ht'0] using hti.symm
  · have hmul : (t' i / (z i * conj (w i))) * z i * conj (w i) = t' i := by
      rw [mul_assoc, div_mul_cancel₀ _ hti]
    simpa [reinhardtProdMap_apply] using hmul.symm

/-- The `m`-th Reinhardt power `{z | (‖z i‖ ^ m⁻¹)_i ∈ Ω}` of `Ω ⊆ EuclideanSpace ℂ ι`. -/
noncomputable def reinhardtPower (m : ℝ) (Ω : Set (EuclideanSpace ℂ ι)) :
    Set (EuclideanSpace ℂ ι) :=
  {z | WithLp.toLp 2 (fun i ↦ ((‖z i‖ ^ m⁻¹ : ℝ) : ℂ)) ∈ Ω}

/-- Definitional unfolding of `Complex.reinhardtPower`. -/
theorem reinhardtPower_def (m : ℝ) (Ω : Set (EuclideanSpace ℂ ι)) :
    reinhardtPower m Ω = {z | WithLp.toLp 2 (fun i ↦ ((‖z i‖ ^ m⁻¹ : ℝ) : ℂ)) ∈ Ω} := by
  rw [reinhardtPower]

/-- Membership characterization of `Complex.reinhardtPower`. -/
@[simp, grind =]
theorem mem_reinhardtPower_iff {m : ℝ} {Ω : Set (EuclideanSpace ℂ ι)} {z : EuclideanSpace ℂ ι} :
    z ∈ reinhardtPower m Ω ↔ WithLp.toLp 2 (fun i ↦ ((‖z i‖ ^ m⁻¹ : ℝ) : ℂ)) ∈ Ω := by
  rw [reinhardtPower_def]; rfl

/-- Every Reinhardt power of a subset of `EuclideanSpace ℂ ι` is Reinhardt. -/
theorem isReinhardt_reinhardtPower (m : ℝ) (Ω : Set (EuclideanSpace ℂ ι)) :
    IsReinhardt (WithLp.ofLp '' reinhardtPower m Ω) := by
  rw [isReinhardt_image_ofLp_iff]
  intro z w hz hnorm
  rw [mem_reinhardtPower_iff] at hz ⊢
  convert hz using 2; ext i; simp [hnorm i]

/-- For `0 < m`, the `m`-th Reinhardt power of an open subset of `EuclideanSpace ℂ ι` is open. -/
theorem isOpen_reinhardtPower [Finite ι] {m : ℝ} (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ : IsOpen Ω) : IsOpen (reinhardtPower m Ω) := by
  cases nonempty_fintype ι
  let e : (ι → ℂ) ≃L[ℂ] EuclideanSpace ℂ ι :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toContinuousLinearEquiv
  exact hΩ.preimage (e.continuous.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (inv_nonneg.mpr hm.le)).comp
      (continuous_norm.comp ((continuous_apply i).comp e.symm.continuous)))))

/-- For `0 < m`, the logarithmic profile of `reinhardtPower m Ω` is the `m`-scaling of the
logarithmic profile of `Ω`. -/
theorem logProfile_reinhardtPower {m : ℝ} (hm : 0 < m) (Ω : Set (EuclideanSpace ℂ ι)) :
    logProfile (WithLp.ofLp '' reinhardtPower m Ω) = m • logProfile (WithLp.ofLp '' Ω) := by
  ext x
  simp only [mem_logProfile_iff, mem_image_ofLp_iff, mem_reinhardtPower_iff, mem_smul_set]
  constructor
  · intro hx
    refine ⟨m⁻¹ • x, ?_, smul_inv_smul₀ hm.ne' x⟩
    convert hx using 2; ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, mul_comm]
  · rintro ⟨y, hy, rfl⟩
    convert hy using 2; ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    rw [mul_comm (m * y i), inv_mul_cancel_left₀ hm.ne']

/-- For any Reinhardt subset `Ω ⊆ EuclideanSpace ℂ ι`, the Reinhardt square `Ω^{(2)}` is contained
in the multiplication shadow `\widetilde{Ω}`. -/
theorem reinhardtPower_two_subset_reinhardtMulShadow {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ : IsReinhardt (WithLp.ofLp '' Ω)) : reinhardtPower 2 Ω ⊆ reinhardtMulShadow Ω := by
  classical
  intro t ht
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ ((‖t i‖ ^ (2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hw : w ∈ Ω := mem_reinhardtPower_iff.mp ht
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦
    if t i = 0 then 0 else t i / ((‖t i‖ ^ (2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hz : z ∈ Ω := (isReinhardt_image_ofLp_iff.mp hΩ) hw fun i ↦ by
    dsimp only [z, w]; split_ifs with hti
    · simp [hti, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    · have hpos : 0 < ‖t i‖ := norm_pos_iff.mpr hti
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hsq : ‖t i‖ ^ (2 : ℝ)⁻¹ * ‖t i‖ ^ (2 : ℝ)⁻¹ = ‖t i‖ := by
        rw [← Real.rpow_add hpos]; norm_num
      exact (div_eq_iff (Real.rpow_pos_of_pos hpos _).ne').mpr hsq.symm
  refine mem_reinhardtMulShadow_iff.mpr ⟨z, hz, w, hw, ?_⟩
  ext i; simp only [reinhardtProdMap_apply, z, w, Complex.conj_ofReal]
  split_ifs with hti
  · simp [hti]
  · exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hti) _).ne')).symm

/-- On a pseudoconvex connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`, the multiplication
shadow `\widetilde{Ω}` coincides with the Reinhardt square `Ω^{(2)}`. -/
theorem reinhardtMulShadow_eq_reinhardtPower_two [Fintype ι] {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    (hΩ_psc : IsPseudoconvex Ω) : reinhardtMulShadow Ω = reinhardtPower 2 Ω := by
  classical
  refine Subset.antisymm ?_ (reinhardtPower_two_subset_reinhardtMulShadow hΩ_reinh)
  obtain ⟨hlog, hwrc⟩ :=
    (isPseudoconvex_euclideanSpace_iff_isLogConvex_and_isWeaklyRelativelyComplete
      hΩ_open hΩ_conn hΩ_reinh).mp hΩ_psc
  have hΩ'_open : IsOpen (WithLp.ofLp '' Ω) := isOpen_image_ofLp_iff.mpr hΩ_open
  intro t ht
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_reinhardtMulShadow_iff.mp ht
  obtain ⟨z₁, hz₁Ω, hz₁_ne, hz₁_eq⟩ := exists_perturbed_ne_zero hΩ'_open (mem_image_ofLp_iff.mpr hz)
  obtain ⟨w₁, hw₁Ω, hw₁_ne, hw₁_eq⟩ := exists_perturbed_ne_zero hΩ'_open (mem_image_ofLp_iff.mpr hw)
  have hxz : (fun i ↦ Real.log ‖z₁ i‖) ∈ logProfile (WithLp.ofLp '' Ω) := mem_logProfile_iff.mpr <|
    (isReinhardt_iff.mp hΩ_reinh) hz₁Ω fun i ↦ by simp [Real.exp_log (norm_pos_iff.mpr (hz₁_ne i))]
  have hxw : (fun i ↦ Real.log ‖w₁ i‖) ∈ logProfile (WithLp.ofLp '' Ω) := mem_logProfile_iff.mpr <|
    (isReinhardt_iff.mp hΩ_reinh) hw₁Ω fun i ↦ by simp [Real.exp_log (norm_pos_iff.mpr (hw₁_ne i))]
  have hmid := (isLogConvex_iff.mp hlog) hxz hxw (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let S : Finset ι := Finset.univ.filter fun i ↦ reinhardtProdMap z w i = 0
  have hS : ∀ j ∈ S, ∃ v ∈ WithLp.ofLp '' Ω, v j = 0 := fun j hj ↦ by
    have h0 : z j * conj (w j) = 0 := by simpa [S, reinhardtProdMap_apply] using hj
    rcases mul_eq_zero.mp h0 with hzj | hwj
    · exact ⟨z.ofLp, mem_image_ofLp_iff.mpr hz, hzj⟩
    · exact ⟨w.ofLp, mem_image_ofLp_iff.mpr hw, star_eq_zero.mp hwj⟩
  have hu₀ := hwrc.zero_coords_mem S hS (mem_logProfile_iff.mp hmid)
  rw [mem_reinhardtPower_iff, ← mem_image_ofLp_iff]
  refine (isReinhardt_iff.mp hΩ_reinh) hu₀ fun i ↦ ?_
  by_cases hti : reinhardtProdMap z w i = 0
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩
    rw [hti, ite_eq_left_iff.mpr fun h ↦ (h hiS).elim]
    simp [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
  · have hiS : i ∉ S := fun h ↦ hti (Finset.mem_filter.mp h).2
    have hzi : z.ofLp i ≠ 0 := fun h ↦ hti (by simp [reinhardtProdMap_apply, h])
    have hwi : w.ofLp i ≠ 0 := fun h ↦ hti (by simp [reinhardtProdMap_apply, h])
    have hzi_pos : 0 < ‖z.ofLp i‖ := norm_pos_iff.mpr hzi
    have hwi_pos : 0 < ‖w.ofLp i‖ := norm_pos_iff.mpr hwi
    rw [ite_eq_right_iff.mpr fun h ↦ (hiS h).elim, reinhardtProdMap_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₁_eq i hzi, hw₁_eq i hwi,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul, Complex.norm_conj]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hzi_pos.le hwi_pos.le) _),
      Real.rpow_def_of_pos (mul_pos hzi_pos hwi_pos), Real.log_mul hzi_pos.ne' hwi_pos.ne']
    congr 1; ring

end ReinhardtShadow

/-! ### Holomorphic Factor of the Bergman Kernel and Zero-Set Correspondence -/

section HolomorphicBergmanFactor

variable {ι : Type*}

/-- Holomorphic factor `k_Ω(t) = ∑' α : l2Allowable Ω, t ^ α / ‖z ^ α‖_{L²(Ω)}²` of the Bergman
kernel on a Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
noncomputable def reinhardtHolomorphicFactor [Fintype ι] (Ω : Set (EuclideanSpace ℂ ι))
    (t : EuclideanSpace ℂ ι) : ℂ :=
  ∑' α : l2Allowable Ω, laurentMonomial α.1 t / ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `Complex.reinhardtHolomorphicFactor`. -/
theorem reinhardtHolomorphicFactor_def [Fintype ι] (Ω : Set (EuclideanSpace ℂ ι))
    (t : EuclideanSpace ℂ ι) :
    reinhardtHolomorphicFactor Ω t =
      ∑' α : l2Allowable Ω, laurentMonomial α.1 t / ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) := by
  rw [reinhardtHolomorphicFactor]

/-- The coordinatewise conjugate product `(z, w) ↦ z ⊙ conj w` maps `Ω ×ˢ Ω` surjectively onto
`reinhardtPower 2 Ω` for every Reinhardt set `Ω`. -/
theorem reinhardtProdMap_surjOn {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ : IsReinhardt (WithLp.ofLp '' Ω)) :
    SurjOn (Function.uncurry reinhardtProdMap) (Ω ×ˢ Ω) (reinhardtPower 2 Ω) := fun t ht ↦ by
  obtain ⟨z, hz, w, hw, rfl⟩ :=
    mem_reinhardtMulShadow_iff.mp (reinhardtPower_two_subset_reinhardtMulShadow hΩ ht)
  exact ⟨(z, w), ⟨hz, hw⟩, rfl⟩

/-- On a pseudoconvex connected open Reinhardt domain `Ω`, the coordinatewise conjugate product maps
`Ω ×ˢ Ω` into `reinhardtPower 2 Ω`. -/
theorem reinhardtProdMap_mapsTo [Fintype ι] {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    (hΩ_psc : IsPseudoconvex Ω) :
    MapsTo (Function.uncurry reinhardtProdMap) (Ω ×ˢ Ω) (reinhardtPower 2 Ω) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  rw [← reinhardtMulShadow_eq_reinhardtPower_two hΩ_open hΩ_conn hΩ_reinh hΩ_psc]
  exact mem_reinhardtMulShadow_iff.mpr ⟨z, hz, w, hw, rfl⟩

/-- Factorization of the Bergman kernel `K_Ω(z, w) = k_Ω(z ⊙ conj w)` on a connected open Reinhardt
domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem bergmanKernel_eq_reinhardtHolomorphicFactor [Fintype ι] {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {z w : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω z w =
      reinhardtHolomorphicFactor Ω (reinhardtProdMap z w) := by
  rw [bergmanKernel_eq_tsum_laurentMonomial hΩ_open hΩ_conn hΩ_reinh hz hw,
    reinhardtHolomorphicFactor_def]
  refine tsum_congr fun α ↦ ?_
  congr 1; rw [laurentMonomial_mul_conj, laurentMonomial_apply]; rfl

/-- Holomorphicity of the Bergman kernel factor `k_Ω` on the Reinhardt square `Ω^{(2)}` for any
connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem differentiableOn_reinhardtHolomorphicFactor [Fintype ι] {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) :
    DifferentiableOn ℂ (reinhardtHolomorphicFactor Ω) (reinhardtPower 2 Ω) := by
  classical
  intro t₀ ht₀
  let z₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ ((‖t₀ i‖ ^ (2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Ω := mem_reinhardtPower_iff.mp ht₀
  obtain ⟨w', hw'Ω, hw'_ne, hw'_eq⟩ :=
    exists_perturbed_ne_zero (isOpen_image_ofLp_iff.mpr hΩ_open) (mem_image_ofLp_iff.mpr hz₀)
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 w'
  have hw : w ∈ Ω := mem_image_ofLp_iff.mp hw'Ω
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ WithLp.toLp 2 fun i ↦ t i / conj (w i)
      map_add' := fun _ _ ↦ by ext i; simp [add_div]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_div_assoc] }
  have hLt₀ : L t₀ ∈ Ω := (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz₀ fun i ↦ by
    change ‖t₀ i / conj (w' i)‖ = ‖z₀ i‖
    by_cases hti : t₀ i = 0
    · simp [hti, z₀, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    · have hpos : 0 < ‖t₀ i‖ := norm_pos_iff.mpr hti
      have hz₀i_ne : z₀.ofLp i ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
      rw [hw'_eq i hz₀i_ne, norm_div, Complex.norm_conj]
      dsimp only [z₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      exact (div_eq_iff (Real.rpow_pos_of_pos hpos _).ne').mpr
        (by rw [← Real.rpow_add hpos]; norm_num :
          ‖t₀ i‖ ^ (2 : ℝ)⁻¹ * ‖t₀ i‖ ^ (2 : ℝ)⁻¹ = ‖t₀ i‖).symm
  have hEq : reinhardtHolomorphicFactor Ω =ᶠ[𝓝 t₀]
      fun t ↦ bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω (L t) w :=
    eventually_of_mem ((hΩ_open.preimage L.continuous).mem_nhds hLt₀) fun t ht ↦ by
      dsimp only
      rw [bergmanKernel_eq_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh ht hw]
      congr 1; ext i; change t i = (t i / conj (w' i)) * conj (w' i)
      exact (div_mul_cancel₀ _ (star_ne_zero.mpr (hw'_ne i))).symm
  exact ((((differentiableOn_bergmanKernel_left hΩ_open hw).differentiableAt
    (hΩ_open.mem_nhds hLt₀)).comp t₀ L.differentiableAt).congr_of_eventuallyEq
    hEq).differentiableWithinAt

/-- Holomorphicity of the Bergman kernel factor `k_Ω` on the multiplication shadow `\widetilde{Ω}`
for any pseudoconvex connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem differentiableOn_reinhardtHolomorphicFactor_mulShadow [Fintype ι]
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) (hΩ_psc : IsPseudoconvex Ω) :
    DifferentiableOn ℂ (reinhardtHolomorphicFactor Ω) (reinhardtMulShadow Ω) := by
  rw [reinhardtMulShadow_eq_reinhardtPower_two hΩ_open hΩ_conn hΩ_reinh hΩ_psc]
  exact differentiableOn_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh

/-- Zero-set correspondence between the Bergman kernel `K_Ω` on `Ω × Ω` and its holomorphic factor
`k_Ω` on `Ω^{(2)}` for a pseudoconvex connected open Reinhardt domain `Ω`. -/
theorem bergmanKernel_zeroSet_eq_preimage_reinhardtHolomorphicFactor [Fintype ι]
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) (hΩ_psc : IsPseudoconvex Ω) :
    {p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι |
        p.1 ∈ Ω ∧ p.2 ∈ Ω ∧
          bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω p.1 p.2 = 0} =
      (Ω ×ˢ Ω) ∩ (Function.uncurry reinhardtProdMap) ⁻¹'
        {t ∈ reinhardtPower 2 Ω | reinhardtHolomorphicFactor Ω t = 0} := by
  ext ⟨z, w⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, Function.uncurry_apply_pair]
  constructor
  · rintro ⟨hz, hw, hK0⟩
    refine ⟨⟨hz, hw⟩, reinhardtProdMap_mapsTo hΩ_open hΩ_conn hΩ_reinh hΩ_psc
      (show (z, w) ∈ Ω ×ˢ Ω from ⟨hz, hw⟩), ?_⟩
    rwa [← bergmanKernel_eq_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh hz hw]
  · rintro ⟨⟨hz, hw⟩, _, hk0⟩
    refine ⟨hz, hw, ?_⟩
    rwa [bergmanKernel_eq_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh hz hw]

/-- Existence of a zero of the Bergman kernel `K_Ω` on `Ω × Ω` is equivalent to existence of a zero
of its holomorphic factor `k_Ω` on `Ω^{(2)}` for a pseudoconvex connected open Reinhardt domain. -/
theorem exists_bergmanKernel_eq_zero_iff_exists_reinhardtHolomorphicFactor_eq_zero [Fintype ι]
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) (hΩ_psc : IsPseudoconvex Ω) :
    (∃ z ∈ Ω, ∃ w ∈ Ω, bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω z w = 0) ↔
      ∃ t ∈ reinhardtPower 2 Ω, reinhardtHolomorphicFactor Ω t = 0 := by
  constructor
  · rintro ⟨z, hz, w, hw, hK0⟩
    refine ⟨reinhardtProdMap z w, reinhardtProdMap_mapsTo hΩ_open hΩ_conn hΩ_reinh hΩ_psc
      (show (z, w) ∈ Ω ×ˢ Ω from ⟨hz, hw⟩), ?_⟩
    rwa [← bergmanKernel_eq_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh hz hw]
  · rintro ⟨t, ht, hk0⟩
    obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ := reinhardtProdMap_surjOn hΩ_reinh ht
    refine ⟨z, hz, w, hw, ?_⟩
    rwa [bergmanKernel_eq_reinhardtHolomorphicFactor hΩ_open hΩ_conn hΩ_reinh hz hw]

end HolomorphicBergmanFactor

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on the Euclidean unit ball `ball (0 : EuclideanSpace ℂ ι) 1`: it is
pseudoconvex, its multiplication shadow equals its Reinhardt square, and its Bergman holomorphic
factor does not vanish at `0`. -/
theorem ball_zero_one_reinhardtBergman_witness {ι : Type*} [Fintype ι] :
    IsPseudoconvex (ball (0 : EuclideanSpace ℂ ι) 1) ∧
      reinhardtMulShadow (ball (0 : EuclideanSpace ℂ ι) 1) =
        reinhardtPower 2 (ball (0 : EuclideanSpace ℂ ι) 1) ∧
      reinhardtHolomorphicFactor (ball (0 : EuclideanSpace ℂ ι) 1) 0 ≠ 0 := by
  let B : Set (EuclideanSpace ℂ ι) := ball (0 : EuclideanSpace ℂ ι) 1
  let e : EuclideanSpace ℂ ι ≃L[ℂ] (ι → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv
  have heB : e '' B = euclideanBall (0 : ι → ℂ) 1 := by
    ext z
    simp only [mem_image, mem_euclideanBall_iff, Pi.zero_apply, sub_zero, one_pow, B,
      Metric.mem_ball, dist_zero_right]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · subst hwz
      change ∑ i, ‖WithLp.ofLp w i‖ ^ 2 < 1
      rw [← EuclideanSpace.norm_sq_eq]; nlinarith [norm_nonneg w]
    · have hsq : ‖e.symm z‖ ^ 2 < 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hz
      nlinarith [norm_nonneg (e.symm z)]
  have hpsc : IsPseudoconvex B := by
    rw [← isPseudoconvex_image_continuousLinearEquiv e, heB]
    exact isPseudoconvex_euclideanBall 0 one_pos
  have hreinh : IsReinhardt (WithLp.ofLp '' B) :=
    isReinhardt_image_ofLp_iff.mpr fun z w hz hnorm ↦ by
      simp only [B, Metric.mem_ball, dist_zero_right] at hz ⊢
      rwa [show ‖w‖ = ‖z‖ by
        simp only [EuclideanSpace.norm_eq]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hnorm i]]
  have hconn : IsConnected B := (convex_ball 0 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have h0B : (0 : EuclideanSpace ℂ ι) ∈ B := Metric.mem_ball_self zero_lt_one
  refine ⟨hpsc, reinhardtMulShadow_eq_reinhardtPower_two isOpen_ball hconn hreinh hpsc, fun h0 ↦ ?_⟩
  have hprod0 : reinhardtProdMap (0 : EuclideanSpace ℂ ι) 0 = 0 := by ext i; simp
  have hk0 : bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) B 0 0 = 0 := by
    rw [bergmanKernel_eq_reinhardtHolomorphicFactor isOpen_ball hconn hreinh h0B h0B, hprod0]
    exact h0
  have hpos := re_bergmanKernel_self_pos (μ := (volume : Measure (EuclideanSpace ℂ ι)))
    isOpen_ball isBounded_ball h0B
  rw [hk0] at hpos; simp at hpos

/-- Sharpness witness on `lShapedReinhardt 1 2`: it is complete Reinhardt (hence weakly relatively
complete) but not logarithmically convex, so it fails pseudoconvexity and its multiplication shadow
strictly contains its Reinhardt square. -/
theorem lShapedReinhardt_not_isPseudoconvex_and_shadow_ne_power :
    ¬ IsPseudoconvex (lShapedReinhardt 1 2) ∧
      reinhardtMulShadow (WithLp.toLp 2 '' lShapedReinhardt 1 2) ≠
        reinhardtPower 2 (WithLp.toLp 2 '' lShapedReinhardt 1 2) := by
  have hcomp := isCompleteReinhardt_lShapedReinhardt 1 2
  have hne := nonempty_lShapedReinhardt (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  refine ⟨fun hpsc ↦ not_isLogConvex_lShapedReinhardt (by norm_num) (by norm_num)
    ((isPseudoconvex_iff_isLogConvex_and_isWeaklyRelativelyComplete (isOpen_lShapedReinhardt 1 2)
      (hcomp.isConnected hne) hcomp.isReinhardt).mp hpsc).1, fun heq ↦ ?_⟩
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := WithLp.toLp 2 '' lShapedReinhardt 1 2
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((9 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((4 / 5 : ℝ) : ℂ), ((9 / 5 : ℝ) : ℂ)]
  have hz : z ∈ Ω :=
    ⟨z.ofLp, mem_lShapedReinhardt_iff.mpr (Or.inl ⟨by norm_num [z], by norm_num [z]⟩), rfl⟩
  have hw : w ∈ Ω :=
    ⟨w.ofLp, mem_lShapedReinhardt_iff.mpr (Or.inr ⟨by norm_num [w], by norm_num [w]⟩), rfl⟩
  obtain ⟨u, hu, htu⟩ := mem_reinhardtPower_iff.mp
    (heq ▸ mem_reinhardtMulShadow_iff.mpr ⟨z, hz, w, hw, rfl⟩)
  have hcoord : ∀ i : Fin 2, ‖u i‖ = 6 / 5 := fun i ↦ by
    have hi : u i = ((‖reinhardtProdMap z w i‖ ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) htu
    rw [hi, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hn : ‖reinhardtProdMap z w i‖ = (6 / 5 : ℝ) ^ 2 := by
      fin_cases i <;> (simp [reinhardtProdMap_apply, z, w]; norm_num)
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6 / 5)]; norm_num
  have hu0 := hcoord 0; have hu1 := hcoord 1
  rcases mem_lShapedReinhardt_iff.mp hu with ⟨_, h1⟩ | ⟨h0, _⟩ <;> linarith

/-- Sharpness witness on the punctured unit bidisc `(univ.pi fun _ : Fin 2 ↦ ball 0 1) \ {0}`: it is
logarithmically convex, but fails weak relative completeness and therefore fails pseudoconvexity. -/
theorem punctured_polydisc_isLogConvex_and_not_isWeaklyRelativelyComplete :
    let P : Set (Fin 2 → ℂ) := (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1) \ {0}
    IsLogConvex P ∧ ¬ IsWeaklyRelativelyComplete P ∧ ¬ IsPseudoconvex P := by
  intro P
  have hlog : IsLogConvex P := by
    rw [isLogConvex_iff, show logProfile P = logProfile (univ.pi fun _ : Fin 2 ↦ ball (0 : ℂ) 1) by
      ext x; simp only [mem_logProfile_iff, P, Set.mem_sdiff, mem_singleton_iff,
        and_iff_left_iff_imp]
      intro _ h0; exact Real.exp_ne_zero (x 0) (Complex.ofReal_eq_zero.mp (congrFun h0 0))]
    exact isLogConvex_iff.mp (isLogConvex_pi_ball fun _ : Fin 2 ↦ (1 : ℝ))
  have hnwrc : ¬ IsWeaklyRelativelyComplete P := fun hwrc ↦ by
    have hmem0 : (![0, ((1 / 2 : ℝ) : ℂ)] : Fin 2 → ℂ) ∈ P :=
      ⟨fun i _ ↦ by fin_cases i <;> simp [Metric.mem_ball]; norm_num,
        fun h ↦ by have := congrFun h 1; norm_num at this⟩
    have hmem1 : (![((1 / 2 : ℝ) : ℂ), 0] : Fin 2 → ℂ) ∈ P :=
      ⟨fun i _ ↦ by fin_cases i <;> simp [Metric.mem_ball]; norm_num,
        fun h ↦ by have := congrFun h 0; norm_num at this⟩
    have h0 := hwrc.update_mem (j := 0) ⟨_, hmem0, by simp⟩ hmem1
    exact h0.2 (by
      rw [show Function.update (![((1 / 2 : ℝ) : ℂ), 0] : Fin 2 → ℂ) 0 0 = 0 by
        ext i; fin_cases i <;> simp]; exact mem_singleton 0)
  exact ⟨hlog, hnwrc, not_isPseudoconvex_punctured_polydisc (by decide : 2 ≤ 2) 0 one_pos⟩

end Witnesses
end Complex
