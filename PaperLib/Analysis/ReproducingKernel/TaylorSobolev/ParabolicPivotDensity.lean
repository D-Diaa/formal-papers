module

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.ParabolicInjectivity
public import PaperLib.NumericalAnalysis.Collocation.RKHSCollocation
public import Mathlib.Data.Rat.Denumerable
import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Boundary Collocation Degeneracy, Interior Independence, and Pivot Subsequence Density

Establishes the boundary degeneracy counterexamples, interior collocation linear independence, and
unconditional Gram–Schmidt pivot-subsequence density for the classical and Caputo time-fractional
parabolic operators on mixed Taylor–Sobolev reproducing kernel Hilbert spaces over $[0, 1]^2$:

1. **Boundary collocation degeneracy**: at $(0, 0)$ (and along the entire bottom edge $t = 0$ for
   $\alpha < 1$), every image of `classicalParabolicDirichletCLM`,
   `fractionalParabolicDirichletCLM`, and `fractionalParabolicDirichletZeroVelCLM` vanishes
   identically. Consequently, on the explicit injective dense sequence `unitSquareDenseOriginPts`
   starting at $(0, 0)$, the collocation atoms `collocAtom L unitSquareDenseOriginPts` are linearly
   dependent (`collocAtom ... 0 = 0`).
2. **Interior smooth-bump separation and linear independence**: for any injective sequence of
   collocation points lying in the open interior $(0, 1)^2$ (such as `unitSquareInteriorDensePts`),
   smooth compactly supported bumps separate every node from all preceding nodes, even under the
   nonlocal Caputo fractional derivative ($0 < \alpha < 1$), yielding `LinearIndependent ℝ`.
3. **Unconditional pivot-subsequence density**: for *every* dense sequence `pts : ℕ → [0, 1]^2`
   (`DenseRange pts`, possibly repeating points or hitting degenerate boundary nodes) and every
   target point $x \in [0, 1]^2$, there exists a strictly increasing subsequence of Gram–Schmidt
   pivot indices `idx : ℕ → ℕ` with `collocNormFactor ... (idx n) ≠ 0` and `pts ∘ idx → x`.

## Main declarations

* `TaylorSobolev.classicalParabolicDirichletCLM_apply_origin`,
  `TaylorSobolev.fractionalParabolicDirichletCLM_apply_bottom`,
  `TaylorSobolev.fractionalParabolicDirichletZeroVelCLM_apply_bottom`
* `TaylorSobolev.unitSquareInteriorDensePts`, `TaylorSobolev.unitSquareDenseOriginPts`,
  `TaylorSobolev.not_linearIndependent_collocAtom_classical_origin`,
  `TaylorSobolev.not_linearIndependent_collocAtom_frac_origin`,
  `TaylorSobolev.not_linearIndependent_collocAtom_zeroVel_origin`
* `TaylorSobolev.linearIndependent_collocAtom_classical_of_interior`,
  `TaylorSobolev.linearIndependent_collocAtom_frac_of_interior`,
  `TaylorSobolev.linearIndependent_collocAtom_zeroVel_of_interior`
* `TaylorSobolev.exists_pivot_subseq_classical_of_denseRange`,
  `TaylorSobolev.exists_pivot_subseq_frac_of_denseRange`,
  `TaylorSobolev.exists_pivot_subseq_zeroVel_of_denseRange`
-/

public noncomputable section

open MeasureTheory Set Filter Topology Real RKHSCollocation
open scoped ENNReal NNReal Nat InnerProductSpace ContDiff

namespace TaylorSobolev

private def clampUnitP (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnitP : Continuous clampUnitP :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnitP_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnitP x = ⟨x, hx⟩ := by
  ext; dsimp only [clampUnitP]; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma eqOn_Icc_of_eqOn_IooP {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (h : EqOn f g (Ioo (0 : ℝ) 1)) : EqOn f g (Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ := fun x ↦ f (clampUnitP x)
  let G : ℝ → ℝ := fun x ↦ g (clampUnitP x)
  have hF : Continuous F := hf.comp_continuous (continuous_subtype_val.comp continuous_clampUnitP)
    fun x ↦ (clampUnitP x).2
  have hG : Continuous G := hg.comp_continuous (continuous_subtype_val.comp continuous_clampUnitP)
    fun x ↦ (clampUnitP x).2
  have hFG : EqOn F G (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    have hcl : (clampUnitP x : ℝ) = x :=
      congrArg Subtype.val (clampUnitP_of_mem (Ioo_subset_Icc_self hx))
    dsimp only [F, G]; rw [hcl]; exact h hx
  have hcl := hFG.closure hF hG
  rw [closure_Ioo zero_ne_one] at hcl
  intro x hx
  have hx' : (clampUnitP x : ℝ) = x := congrArg Subtype.val (clampUnitP_of_mem hx)
  simpa only [F, G, hx'] using hcl hx

/-! ### Boundary Degeneracy and Explicit Injective Dense Sequences on $[0, 1]^2$ -/

section BoundaryDegeneracy

private lemma spatialDeriv2CLM_apply_bottom_of_dirichlet (u : bivDirichletSubmodule32)
    (ζ : Icc (0 : ℝ) 1) :
    spatialDeriv2CLM u.1 (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := by
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hub := (mem_bivDirichletSubmodule32_iff.mp u.2).2.2
  have hcont : ContinuousOn (fun r ↦ spatialDeriv2CLM u.1 (clampUnitP r, t₀)) (Icc (0 : ℝ) 1) :=
    ((continuous_coe_biv 1 1 (spatialDeriv2CLM u.1)).comp
      (continuous_clampUnitP.prodMk continuous_const)).continuousOn
  have hEq := eqOn_Icc_of_eqOn_IooP
    (f := fun r ↦ spatialDeriv2CLM u.1 (clampUnitP r, t₀)) (g := fun _ ↦ 0)
    hcont continuousOn_const fun r hr ↦ by
      have hd := iteratedDeriv_two_eval_space u.1 hr t₀ (F := fun _ ↦ 0)
        fun s hs ↦ (hub ⟨s, hs⟩).symm
      dsimp only
      rw [clampUnitP_of_mem (Ioo_subset_Icc_self hr), ← hd, iteratedDeriv_succ, iteratedDeriv_one,
        deriv_const', deriv_const]
  have hζ : spatialDeriv2CLM u.1 (clampUnitP (ζ : ℝ), t₀) = 0 := hEq ζ.2
  rwa [clampUnitP_of_mem ζ.2] at hζ

private lemma timeDerivCLM_apply_left_of_dirichlet (u : bivDirichletSubmodule32)
    (t : Icc (0 : ℝ) 1) :
    timeDerivCLM u.1 (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = 0 := by
  let ζ₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hu0 := (mem_bivDirichletSubmodule32_iff.mp u.2).1
  have hcont : ContinuousOn (fun r ↦ timeDerivCLM u.1 (ζ₀, clampUnitP r)) (Icc (0 : ℝ) 1) :=
    ((continuous_coe_biv 1 1 (timeDerivCLM u.1)).comp
      (continuous_const.prodMk continuous_clampUnitP)).continuousOn
  have hEq := eqOn_Icc_of_eqOn_IooP
    (f := fun r ↦ timeDerivCLM u.1 (ζ₀, clampUnitP r)) (g := fun _ ↦ 0)
    hcont continuousOn_const fun r hr ↦ by
      have hd := hasDerivAt_eval_time u.1 ζ₀ hr (F := fun _ ↦ 0) fun s hs ↦ (hu0 ⟨s, hs⟩).symm
      dsimp only
      rw [clampUnitP_of_mem (Ioo_subset_Icc_self hr)]
      exact hd.unique (hasDerivAt_const r 0)
  have ht : timeDerivCLM u.1 (ζ₀, clampUnitP (t : ℝ)) = 0 := hEq t.2
  rwa [clampUnitP_of_mem t.2] at ht

/-- Every classical parabolic image on $\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$ vanishes
identically at the origin $(0, 0)$. -/
theorem classicalParabolicDirichletCLM_apply_origin (κ β γ : ℝ)
    (u : bivDirichletSubmodule32) :
    classicalParabolicDirichletCLM κ β γ u
      (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := by
  rw [classicalParabolicDirichletCLM_apply, timeDerivCLM_apply_left_of_dirichlet,
    spatialDeriv2CLM_apply_bottom_of_dirichlet, (mem_bivDirichletSubmodule32_iff.mp u.2).1 _]
  ring

/-- Every fractional parabolic image on $\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$
($\alpha < 1/2$) vanishes identically along the entire initial bottom edge $t = 0$. -/
theorem fractionalParabolicDirichletCLM_apply_bottom {α : ℝ} (κ β γ : ℝ)
    (hαhalf : α < 1 / 2) (u : bivDirichletSubmodule32) (ζ : Icc (0 : ℝ) 1) :
    fractionalParabolicDirichletCLM α κ β γ hαhalf u
      (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := by
  rw [fractionalParabolicDirichletCLM_apply, caputoTimeCLM_apply, riemannLiouvilleIntegral_same,
    spatialDeriv2CLM_apply_bottom_of_dirichlet, (mem_bivDirichletSubmodule32_iff.mp u.2).2.2 ζ]
  ring

/-- Every fractional parabolic image on $\mathcal{W}_{2, \mathrm{Dir}, \dot{0}}^{(3, 2)}([0, 1]^2)$
($\alpha < 1$) vanishes identically along the entire initial bottom edge $t = 0$. -/
theorem fractionalParabolicDirichletZeroVelCLM_apply_bottom {α : ℝ} (κ β γ : ℝ)
    (hα1 : α < 1) (u : bivDirichletZeroVelSubmodule32) (ζ : Icc (0 : ℝ) 1) :
    fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u
      (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := by
  have hdir := (mem_bivDirichletZeroVelSubmodule32_iff.mp u.2).1
  rw [fractionalParabolicDirichletZeroVelCLM_apply, caputoTimeZeroVelCLM_apply,
    riemannLiouvilleIntegral_same,
    spatialDeriv2CLM_apply_bottom_of_dirichlet ⟨u.1, hdir⟩,
    (mem_bivDirichletSubmodule32_iff.mp hdir).2.2 ζ]
  ring

private def squishUnit (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨(x / (1 + |x|) + 1) / 2, by
    have h : -1 < x / (1 + |x|) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [neg_abs_le x]
    linarith, by
    have h : x / (1 + |x|) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [le_abs_self x]
    linarith⟩

private lemma squishUnit_mem_Ioo (x : ℝ) : (squishUnit x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  dsimp only [squishUnit]
  refine ⟨?_, ?_⟩
  · have h : -1 < x / (1 + |x|) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [neg_abs_le x]
    linarith
  · have h : x / (1 + |x|) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [le_abs_self x]
    linarith

private lemma squishUnit_injective : Function.Injective squishUnit := fun x y h ↦ by
  have hval : x / (1 + |x|) = y / (1 + |y|) := by
    have := congrArg Subtype.val h
    dsimp only [squishUnit] at this; linarith
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  have habs : |x| / (1 + |x|) = |y| / (1 + |y|) := by
    have := congrArg abs hval
    simpa only [abs_div, abs_of_pos hx, abs_of_pos hy] using this
  have hxy_abs : |x| = |y| := by
    have hmul := (div_eq_div_iff hx.ne' hy.ne').mp habs
    nlinarith
  exact (div_left_inj₀ hx.ne').mp (by simpa only [hxy_abs] using hval)

private lemma denseRange_squishUnit : DenseRange squishUnit := by
  intro y
  rw [Metric.mem_closure_iff]
  intro r hr_pos
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_r : δ ≤ r / 2 := min_le_left _ _
  have hδ_4 : δ ≤ 1 / 4 := min_le_right _ _
  let z : ℝ := max (min (y : ℝ) (1 - δ)) δ
  have hz_oo : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hδ_pos (le_max_right _ _),
      max_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith)) (by linarith)⟩
  have hzy : |z - (y : ℝ)| < r := by
    dsimp only [z]
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · have hmin : (y : ℝ) - δ ≤ min (y : ℝ) (1 - δ) :=
        le_min (by linarith) (by linarith [y.2.2])
      linarith [le_max_left (min (y : ℝ) (1 - δ)) δ]
    · have h1 : min (y : ℝ) (1 - δ) ≤ (y : ℝ) := min_le_left _ _
      have h2 : δ < (y : ℝ) + r := by linarith [y.2.1]
      rcases max_choice (min (y : ℝ) (1 - δ)) δ with hm | hm <;> linarith
  let u : ℝ := 2 * z - 1
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hz_oo.1], by linarith [hz_oo.2]⟩
  let x : ℝ := u / (1 - |u|)
  have hx_val : (squishUnit x : ℝ) = z := by
    have h1u : 0 < 1 - |u| := sub_pos.mpr hu_abs
    have hx_abs : 1 + |x| = 1 / (1 - |u|) := by
      dsimp only [x]; rw [abs_div, abs_of_pos h1u]; field_simp [h1u.ne']; ring
    dsimp only [squishUnit, x]
    rw [hx_abs, div_div_eq_mul_div, div_one, div_mul_cancel₀ u h1u.ne']
    dsimp only [u]; ring
  refine ⟨squishUnit x, ⟨x, rfl⟩, ?_⟩
  rw [dist_comm]
  simpa only [Subtype.dist_eq, Real.dist_eq, hx_val] using hzy

/-- Explicit injective dense sequence in $[0, 1]^2$ whose points all lie strictly in the open
interior $(0, 1)^2$. -/
def unitSquareInteriorDensePts (n : ℕ) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  let q := (Denumerable.eqv (ℚ × ℚ)).symm n
  (squishUnit (q.1 : ℝ), squishUnit (q.2 : ℝ))

/-- Definitional coordinate characterization of `unitSquareInteriorDensePts`. -/
theorem unitSquareInteriorDensePts_def (n : ℕ) :
    unitSquareInteriorDensePts n =
      let q := (Denumerable.eqv (ℚ × ℚ)).symm n
      (⟨((q.1 : ℝ) / (1 + |(q.1 : ℝ)|) + 1) / 2, by
          constructor <;>
            nlinarith [abs_nonneg (q.1 : ℝ), neg_abs_le (q.1 : ℝ), le_abs_self (q.1 : ℝ),
              div_mul_cancel₀ (q.1 : ℝ)
                (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (q.1 : ℝ))).ne']⟩,
        ⟨((q.2 : ℝ) / (1 + |(q.2 : ℝ)|) + 1) / 2, by
          constructor <;>
            nlinarith [abs_nonneg (q.2 : ℝ), neg_abs_le (q.2 : ℝ), le_abs_self (q.2 : ℝ),
              div_mul_cancel₀ (q.2 : ℝ)
                (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (q.2 : ℝ))).ne']⟩) := by
  rfl

/-- Every point of `unitSquareInteriorDensePts` lies in the open interior $(0, 1)^2$. -/
theorem unitSquareInteriorDensePts_mem_Ioo (n : ℕ) :
    ((unitSquareInteriorDensePts n).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      ((unitSquareInteriorDensePts n).2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨squishUnit_mem_Ioo _, squishUnit_mem_Ioo _⟩

/-- `unitSquareInteriorDensePts` is injective. -/
theorem injective_unitSquareInteriorDensePts : Function.Injective unitSquareInteriorDensePts := by
  intro m n h
  have h1 := Rat.cast_injective (squishUnit_injective (congrArg Prod.fst h))
  have h2 := Rat.cast_injective (squishUnit_injective (congrArg Prod.snd h))
  exact (Denumerable.eqv (ℚ × ℚ)).symm.injective (Prod.ext h1 h2)

/-- `unitSquareInteriorDensePts` is dense in $[0, 1]^2$. -/
theorem denseRange_unitSquareInteriorDensePts : DenseRange unitSquareInteriorDensePts := by
  have hcont_sq : Continuous squishUnit :=
    Continuous.subtype_mk (((continuous_id.div (continuous_const.add continuous_abs)
      fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)).ne').add
      continuous_const).div_const 2) _
  have hmap_dense : DenseRange (fun p : ℝ × ℝ ↦ (squishUnit p.1, squishUnit p.2)) :=
    denseRange_squishUnit.prodMap denseRange_squishUnit
  have hrat_dense : DenseRange (fun n : ℕ ↦
      ((((Denumerable.eqv (ℚ × ℚ)).symm n).1 : ℝ),
        (((Denumerable.eqv (ℚ × ℚ)).symm n).2 : ℝ))) := by
    have hq : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hrange : range (fun n : ℕ ↦
        ((((Denumerable.eqv (ℚ × ℚ)).symm n).1 : ℝ),
          (((Denumerable.eqv (ℚ × ℚ)).symm n).2 : ℝ))) =
        range (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) := by
      ext p
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨(Denumerable.eqv (ℚ × ℚ)).symm n, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨Denumerable.eqv (ℚ × ℚ) q, by simp⟩
    intro p
    rw [hrange]
    exact hq p
  exact hmap_dense.comp hrat_dense ((hcont_sq.comp continuous_fst).prodMk
    (hcont_sq.comp continuous_snd))

/-- Explicit injective dense sequence in $[0, 1]^2$ starting at the corner origin
`unitSquareDenseOriginPts 0 = (0, 0)` where parabolic Dirichlet images vanish. -/
def unitSquareDenseOriginPts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  | 0 => (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  | n + 1 => unitSquareInteriorDensePts n

/-- Definitional equation for `unitSquareDenseOriginPts`. -/
theorem unitSquareDenseOriginPts_def (k : ℕ) :
    unitSquareDenseOriginPts k =
      match k with
      | 0 => (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      | n + 1 => unitSquareInteriorDensePts n := by rfl

@[simp] theorem unitSquareDenseOriginPts_zero :
    unitSquareDenseOriginPts 0 =
      (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by rfl

@[simp] theorem unitSquareDenseOriginPts_succ (n : ℕ) :
    unitSquareDenseOriginPts (n + 1) = unitSquareInteriorDensePts n := by rfl

/-- `unitSquareDenseOriginPts` is injective. -/
theorem injective_unitSquareDenseOriginPts : Function.Injective unitSquareDenseOriginPts := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ n =>
      have h1 := congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (p.1 : ℝ)) h
      exact absurd h1 (unitSquareInteriorDensePts_mem_Ioo n).1.1.ne
  | succ m =>
    cases j with
    | zero =>
      have h1 := congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (p.1 : ℝ)) h
      exact absurd h1.symm (unitSquareInteriorDensePts_mem_Ioo m).1.1.ne
    | succ n => exact congrArg Nat.succ (injective_unitSquareInteriorDensePts h)

/-- `unitSquareDenseOriginPts` is dense in $[0, 1]^2$. -/
theorem denseRange_unitSquareDenseOriginPts : DenseRange unitSquareDenseOriginPts := by
  have hsub : range unitSquareInteriorDensePts ⊆ range unitSquareDenseOriginPts := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  exact denseRange_unitSquareInteriorDensePts.mono hsub

private lemma collocAtom_zero_of_apply_zero {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : H₁ →L[ℝ] BivariateTaylorSobolevSpace 1 1}
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} {i : ℕ}
    (h0 : ∀ u : H₁, (L u) (pts i) = 0) :
    collocAtom L pts i = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [inner_collocAtom_right, inner_zero_right, h0 u]

/-- **Boundary degeneracy counterexample (classical)**: although `unitSquareDenseOriginPts` is
injective and dense in $[0, 1]^2$, `collocAtom (classicalParabolicDirichletCLM κ β γ)` is linearly
dependent because its `0`-th vector at $(0, 0)$ vanishes identically. -/
theorem not_linearIndependent_collocAtom_classical_origin (κ β γ : ℝ) :
    ¬ LinearIndependent ℝ
      (collocAtom (classicalParabolicDirichletCLM κ β γ) unitSquareDenseOriginPts) := fun hli ↦
  hli.ne_zero 0 <| collocAtom_zero_of_apply_zero fun u ↦ by
    rw [unitSquareDenseOriginPts_zero, classicalParabolicDirichletCLM_apply_origin]

/-- **Boundary degeneracy counterexample (fractional $\alpha < 1/2$)**: although
`unitSquareDenseOriginPts` is injective and dense in $[0, 1]^2$,
`collocAtom (fractionalParabolicDirichletCLM α κ β γ hαhalf)` is linearly dependent. -/
theorem not_linearIndependent_collocAtom_frac_origin {α : ℝ} (κ β γ : ℝ) (hαhalf : α < 1 / 2) :
    ¬ LinearIndependent ℝ
      (collocAtom (fractionalParabolicDirichletCLM α κ β γ hαhalf) unitSquareDenseOriginPts) :=
  fun hli ↦ hli.ne_zero 0 <| collocAtom_zero_of_apply_zero fun u ↦ by
    rw [unitSquareDenseOriginPts_zero, fractionalParabolicDirichletCLM_apply_bottom]

/-- **Boundary degeneracy counterexample (zero-initial-velocity fractional $\alpha < 1$)**:
although `unitSquareDenseOriginPts` is injective and dense in $[0, 1]^2$,
`collocAtom (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1)` is linearly dependent. -/
theorem not_linearIndependent_collocAtom_zeroVel_origin {α : ℝ} (κ β γ : ℝ) (hα1 : α < 1) :
    ¬ LinearIndependent ℝ
      (collocAtom (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1)
        unitSquareDenseOriginPts) := fun hli ↦
  hli.ne_zero 0 <| collocAtom_zero_of_apply_zero fun u ↦ by
    rw [unitSquareDenseOriginPts_zero, fractionalParabolicDirichletZeroVelCLM_apply_bottom]

end BoundaryDegeneracy

/-! ### Smooth Bump Separation, Interior Linear Independence, and Pivot Subsequence Density -/

section PivotDensity

private lemma collocNormFactor_ne_zero_of_sep {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : H₁ →L[ℝ] BivariateTaylorSobolevSpace 1 1}
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} {k : ℕ}
    (hsep : ∃ u : H₁, (∀ j < k, (L u) (pts j) = 0) ∧ (L u) (pts k) ≠ 0) :
    collocNormFactor (collocAtom L pts) k ≠ 0 := by
  obtain ⟨u, hzero, hne⟩ := hsep
  intro hnf
  have hsum := congrArg (fun v : H₁ ↦ ⟪u, v⟫_ℝ)
    (InnerProductSpace.gramSchmidt_sum_Iic_eq (𝕜 := ℝ) (collocAtom L pts) k)
  rw [inner_collocAtom_right, inner_sum] at hsum
  have hlhs : ∑ i ∈ Finset.Iic k,
      ⟪u, ⟪InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts) i, collocAtom L pts k⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ (collocAtom L pts) i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, ← collocBasis_def L pts]
    rcases lt_or_eq_of_le (Finset.mem_Iic.mp hi) with hik | rfl
    · rw [inner_collocBasis_eq_sum_collocTriCoeff,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hzero j (lt_of_lt_of_le (Finset.mem_range.mp hj) hik), mul_zero],
        mul_zero]
    · rw [(collocBasis_eq_zero_iff L pts i).mpr hnf, inner_zero_right, mul_zero]
  exact hne (hlhs ▸ hsum).symm

private lemma linearIndependent_collocAtom_of_sep {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : H₁ →L[ℝ] BivariateTaylorSobolevSpace 1 1}
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hsep : ∀ k : ℕ, ∃ u : H₁, (∀ j < k, (L u) (pts j) = 0) ∧ (L u) (pts k) ≠ 0) :
    LinearIndependent ℝ (collocAtom L pts) := by
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  by_contra hci₀
  let S : Finset ℕ := s.filter (fun i ↦ c i ≠ 0)
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hci₀⟩⟩
  let k : ℕ := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hks : k ∈ s := (Finset.mem_filter.mp hk_mem).1
  obtain ⟨u, hzero, hne⟩ := hsep k
  have hinner := congrArg (fun v : H₁ ↦ ⟪u, v⟫_ℝ) hc
  rw [inner_zero_right, inner_sum, Finset.sum_eq_single k] at hinner
  · rw [inner_smul_right, inner_collocAtom_right] at hinner
    exact mul_ne_zero hck hne hinner
  · intro j hjs hjk
    rw [inner_smul_right, inner_collocAtom_right]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [hzero j hlt, mul_zero]
    · have hcj : c j = 0 := by
        by_contra hcj_ne
        exact not_le_of_gt hgt (Finset.le_max' S j (Finset.mem_filter.mpr ⟨hjs, hcj_ne⟩))
      rw [hcj, zero_mul]
  · intro hks'; exact (hks' hks).elim

private lemma exists_pivot_subseq_of_sep {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : H₁ →L[ℝ] BivariateTaylorSobolevSpace 1 1}
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hsep : ∀ k : ℕ, ((pts k).1 : ℝ) ∈ Ioo (0 : ℝ) 1 → ((pts k).2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      (∀ j < k, pts j ≠ pts k) →
      ∃ u : H₁, (∀ j < k, (L u) (pts j) = 0) ∧ (L u) (pts k) ≠ 0)
    (hpts : DenseRange pts) (x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∀ n, collocNormFactor (collocAtom L pts) (idx n) ≠ 0) ∧
      Tendsto (pts ∘ idx) atTop (𝓝 x) := by
  classical
  have hstep : ∀ (r : ℝ), 0 < r → ∀ (N : ℕ), ∃ k : ℕ,
      N ≤ k ∧ dist (pts k) x < r ∧ collocNormFactor (collocAtom L pts) k ≠ 0 := by
    intro r hr N
    obtain ⟨m, hy_ball⟩ :=
      denseRange_unitSquareInteriorDensePts.exists_mem_open Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    set y := unitSquareInteriorDensePts m
    have hy_oo := unitSquareInteriorDensePts_mem_Ioo m
    have hyx : dist y x < r / 2 := Metric.mem_ball.mp hy_ball
    let ρ₀ : ℝ := min (min (y.1 : ℝ) (1 - (y.1 : ℝ))) (min (y.2 : ℝ) (1 - (y.2 : ℝ)))
    have hρ₀ : 0 < ρ₀ := lt_min (lt_min hy_oo.1.1 (sub_pos.mpr hy_oo.1.2))
      (lt_min hy_oo.2.1 (sub_pos.mpr hy_oo.2.2))
    let ρ : ℝ := min (r / 2) ρ₀
    have hρ : 0 < ρ := lt_min (half_pos hr) hρ₀
    let B : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := (Finset.range N).image pts
    let U : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := Metric.ball y ρ \ (B : Set _)
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff B.finite_toSet.isClosed
    have hU_ne : U.Nonempty := by
      let zSeq : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := fun n ↦
        (⟨(y.1 : ℝ) + ρ / ((n : ℝ) + 2), by
            have : 0 < ρ / ((n : ℝ) + 2) := by positivity
            linarith [y.1.2.1], by
            have hle1 : ρ / ((n : ℝ) + 2) ≤ ρ / 2 :=
              div_le_div_of_nonneg_left hρ.le zero_lt_two (by linarith)
            have hle2 : ρ ≤ 1 - (y.1 : ℝ) :=
              (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
            linarith⟩, y.2)
      have hz_inj : Function.Injective zSeq := fun a b hab ↦ by
        have hval := congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ (p.1 : ℝ)) hab
        dsimp only [zSeq] at hval
        have hdiv : ρ / ((a : ℝ) + 2) = ρ / ((b : ℝ) + 2) := by linarith
        have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hb2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
        have hmul := (div_eq_div_iff ha2.ne' hb2.ne').mp hdiv
        have hab_r : (a : ℝ) = (b : ℝ) := by nlinarith
        exact Nat.cast_injective hab_r
      have hcard : B.card < ((Finset.range (B.card + 1)).image zSeq).card := by
        rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range]
        exact Nat.lt_succ_self _
      obtain ⟨z, hz_im, hz_notB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz_im
      refine ⟨zSeq n, Metric.mem_ball.mpr ?_, hz_notB⟩
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simp [zSeq, hρ])
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [zSeq]
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      exact div_lt_self hρ (by linarith)
    have hex : ∃ k : ℕ, pts k ∈ U := hpts.exists_mem_open hU_open hU_ne
    let k : ℕ := Nat.find hex
    have hkU : pts k ∈ U := Nat.find_spec hex
    have hk_ball : dist (pts k) y < ρ := Metric.mem_ball.mp hkU.1
    have hk_notB : pts k ∉ B := hkU.2
    have hNk : N ≤ k := by
      by_contra hlt
      exact hk_notB (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)
    have hk_dist : dist (pts k) x < r :=
      (dist_triangle (pts k) y x).trans_lt (by linarith [min_le_left (r / 2) ρ₀])
    have hk_fresh : ∀ j < k, pts j ≠ pts k := fun j hj heq ↦
      Nat.find_min hex hj (heq ▸ hkU)
    have hk_ρ₀ : dist (pts k) y < ρ₀ := lt_of_lt_of_le hk_ball (min_le_right _ _)
    have hd1 : |((pts k).1 : ℝ) - (y.1 : ℝ)| < min (y.1 : ℝ) (1 - (y.1 : ℝ)) := by
      have h1 : dist (pts k).1 y.1 ≤ dist (pts k) y := le_max_left _ _
      exact (lt_of_le_of_lt h1 hk_ρ₀).trans_le (min_le_left _ _)
    have hd2 : |((pts k).2 : ℝ) - (y.2 : ℝ)| < min (y.2 : ℝ) (1 - (y.2 : ℝ)) := by
      have h2 : dist (pts k).2 y.2 ≤ dist (pts k) y := le_max_right _ _
      exact (lt_of_le_of_lt h2 hk_ρ₀).trans_le (min_le_right _ _)
    have hk_oo1 : ((pts k).1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt] at hd1
      exact ⟨by linarith [min_le_left (y.1 : ℝ) (1 - (y.1 : ℝ))],
        by linarith [min_le_right (y.1 : ℝ) (1 - (y.1 : ℝ))]⟩
    have hk_oo2 : ((pts k).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt] at hd2
      exact ⟨by linarith [min_le_left (y.2 : ℝ) (1 - (y.2 : ℝ))],
        by linarith [min_le_right (y.2 : ℝ) (1 - (y.2 : ℝ))]⟩
    exact ⟨k, hNk, hk_dist,
      collocNormFactor_ne_zero_of_sep (hsep k hk_oo1 hk_oo2 hk_fresh)⟩
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 1 zero_lt_one 0))
    (fun n prev ↦ Classical.choose (hstep (1 / ((n : ℝ) + 1)) (by positivity) (prev + 1)))
  have hidx_succ : ∀ n : ℕ, idx n + 1 ≤ idx (n + 1) ∧
      dist (pts (idx (n + 1))) x < 1 / ((n : ℝ) + 1) ∧
      collocNormFactor (collocAtom L pts) (idx (n + 1)) ≠ 0 := fun n ↦
    Classical.choose_spec (hstep (1 / ((n : ℝ) + 1)) (by positivity) (idx n + 1))
  refine ⟨idx, strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hidx_succ n).1, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact (Classical.choose_spec (hstep 1 zero_lt_one 0)).2.2
    | succ m => exact (hidx_succ m).2.2
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      have hNm : N ≤ m := by omega
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 / ε < (m : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hNm)
        nlinarith [(div_lt_iff₀ hε).mp this]
      exact ((hidx_succ m).2.1).trans h1

/-! #### Explicit $C^\infty$ Bump Built from `Real.smoothTransition` -/

private def unitBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 + u)) * Real.smoothTransition (2 * (1 - u))

private lemma contDiff_unitBump {n : ℕ∞} : ContDiff ℝ n unitBump := by
  unfold unitBump; fun_prop

private lemma unitBump_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : unitBump u = 0 := by
  rw [unitBump]
  rcases le_abs.mp hu with h1 | h2
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 - u)) (by linarith), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 + u)) (by linarith), zero_mul]

private lemma unitBump_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : unitBump u = 1 := by
  rw [abs_le] at hu
  rw [unitBump,
    Real.smoothTransition.one_of_one_le (x := 2 * (1 + u)) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 2 * (1 - u)) (by linarith),
    one_mul]

private lemma unitBump_zero : unitBump 0 = 1 :=
  unitBump_of_abs_le_half (by norm_num)

private lemma unitBump_eq_left_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    unitBump u = Real.smoothTransition (2 * (1 + u)) := by
  rw [unitBump, Real.smoothTransition.one_of_one_le (x := 2 * (1 - u)) (by linarith), mul_one]

private lemma unitBump_eq_right_of_neg_half_le {u : ℝ} (hu : -(1 / 2) ≤ u) :
    unitBump u = Real.smoothTransition (2 * (1 - u)) := by
  rw [unitBump, Real.smoothTransition.one_of_one_le (x := 2 * (1 + u)) (by linarith), one_mul]

private def scaledBump (c δ x : ℝ) : ℝ := unitBump ((x - c) / δ)

private lemma contDiff_scaledBump (c δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (scaledBump c δ) :=
  contDiff_unitBump.comp ((contDiff_id.sub contDiff_const).div_const δ)

private lemma scaledBump_self (c δ : ℝ) : scaledBump c δ c = 1 := by
  simp [scaledBump, unitBump_zero]

private lemma scaledBump_of_le_abs {c δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x - c|) :
    scaledBump c δ x = 0 :=
  unitBump_of_one_le_abs (by rw [abs_div, abs_of_pos hδ]; exact (one_le_div hδ).mpr hx)

private lemma eventuallyEq_one_scaledBump (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    scaledBump c δ =ᶠ[𝓝 c] fun _ ↦ (1 : ℝ) := by
  filter_upwards [Metric.ball_mem_nhds c (half_pos hδ)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  exact unitBump_of_abs_le_half (by
    rw [abs_div, abs_of_pos hδ]
    exact (div_le_div_iff₀ hδ zero_lt_two).mpr (by linarith))

private lemma eventuallyEq_zero_scaledBump {c δ x₀ : ℝ} (hδ : 0 < δ) (hdist : δ < |x₀ - c|) :
    scaledBump c δ =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
  have hr : 0 < |x₀ - c| - δ := sub_pos.mpr hdist
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  refine scaledBump_of_le_abs hδ ?_
  have htri : |x₀ - c| ≤ |x₀ - x| + |x - c| := abs_sub_le x₀ x c
  rw [abs_sub_comm] at hx
  linarith

private lemma deriv_scaledBump_nonneg {c δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ≤ c) :
    0 ≤ deriv (scaledBump c δ) τ := by
  let gL : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 * (1 + (x - c) / δ))
  have hgL_mono : Monotone gL := fun a b hab ↦
    Real.smoothTransition.monotone (by
      have : (a - c) / δ ≤ (b - c) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
      linarith)
  have hEq : scaledBump c δ =ᶠ[𝓝 τ] gL := by
    filter_upwards [Metric.ball_mem_nhds τ (half_pos hδ)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hle : (x - c) / δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hδ zero_lt_two]; linarith
    exact unitBump_eq_left_of_le_half hle
  rw [hEq.deriv_eq]
  exact hgL_mono.deriv_nonneg

private lemma deriv_scaledBump_nonpos {c δ τ : ℝ} (hδ : 0 < δ) (hτ : c ≤ τ) :
    deriv (scaledBump c δ) τ ≤ 0 := by
  let gR : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 * (1 - (x - c) / δ))
  have hgR_anti : Antitone gR := fun a b hab ↦
    Real.smoothTransition.monotone (by
      have : (a - c) / δ ≤ (b - c) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
      linarith)
  have hEq : scaledBump c δ =ᶠ[𝓝 τ] gR := by
    filter_upwards [Metric.ball_mem_nhds τ (half_pos hδ)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hge : -(1 / 2 : ℝ) ≤ (x - c) / δ := by
      rw [show -(1 / 2 : ℝ) = (-1) / 2 by ring, div_le_div_iff₀ zero_lt_two hδ]; linarith
    exact unitBump_eq_right_of_neg_half_le hge
  rw [hEq.deriv_eq]
  exact hgR_anti.deriv_nonpos

private lemma iteratedDerivWithin_eq_of_eventuallyEq {n : ℕ} {f h : ℝ → ℝ} {x : ℝ}
    (hh : ContDiff ℝ n h) (hx : x ∈ Icc (0 : ℝ) 1) (heq : f =ᶠ[𝓝 x] h) :
    iteratedDerivWithin n f (Icc (0 : ℝ) 1) x = iteratedDeriv n h x := by
  rw [(heq.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq heq.eq_of_nhds,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hh.contDiffAt (x := x)) hx]

private lemma exists_sep_radius (k : ℕ) (coord : ℕ → ℝ) (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < min c (1 - c) ∧
      ∀ j < k, coord j ≠ c → 2 * δ < |coord j - c| := by
  classical
  let S : Finset ℕ := (Finset.range k).filter (fun j ↦ coord j ≠ c)
  let fRad : ℕ → ℝ := fun j ↦ |coord j - c| / 4
  let r₀ : ℝ := min c (1 - c) / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hc.1 (sub_pos.mpr hc.2))
  by_cases hS : S.Nonempty
  · let T : Finset ℝ := S.image fRad
    have hT : T.Nonempty := hS.image fRad
    let r₁ : ℝ := T.min' hT
    have hr₁ : 0 < r₁ := by
      obtain ⟨j₀, hm, hj₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
      have hne : coord j₀ ≠ c := (Finset.mem_filter.mp hm).2
      rw [show r₁ = fRad j₀ from hj₀_eq.symm]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁,
      lt_of_le_of_lt (min_le_left _ _) (div_lt_self (lt_min hc.1 (sub_pos.mpr hc.2)) one_lt_two),
      fun j hj hne ↦ ?_⟩
    have hj_mem : fRad j ∈ T :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩, rfl⟩
    have hle : min r₀ r₁ ≤ |coord j - c| / 4 :=
      (min_le_right _ _).trans (Finset.min'_le T _ hj_mem)
    linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  · refine ⟨r₀, hr₀, div_lt_self (lt_min hc.1 (sub_pos.mpr hc.2)) one_lt_two, fun j hj hne ↦ ?_⟩
    exact (hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩⟩).elim

private lemma sep_classical_interior (κ β γ : ℝ)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (k : ℕ)
    (hζk : ((pts k).1 : ℝ) ∈ Ioo (0 : ℝ) 1) (htk : ((pts k).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hfresh : ∀ j < k, pts j ≠ pts k) :
    ∃ u : bivDirichletSubmodule32,
      (∀ j < k, classicalParabolicDirichletCLM κ β γ u (pts j) = 0) ∧
      classicalParabolicDirichletCLM κ β γ u (pts k) ≠ 0 := by
  set ζk : ℝ := ((pts k).1 : ℝ)
  set tk : ℝ := ((pts k).2 : ℝ)
  obtain ⟨δ, hδ_pos, hδ_bd, hδ_sep⟩ :=
    exists_sep_radius k (fun j ↦ ((pts j).1 : ℝ)) ζk hζk
  obtain ⟨ε, hε_pos, hε_bd, hε_sep⟩ :=
    exists_sep_radius k (fun j ↦ ((pts j).2 : ℝ)) tk htk
  let f : ℝ → ℝ := scaledBump ζk δ
  let g : ℝ → ℝ := fun t ↦ (t - tk) * scaledBump tk ε t
  have hf_cd : ContDiff ℝ 3 f := contDiff_scaledBump ζk δ
  have hg_cd : ContDiff ℝ 2 g :=
    (contDiff_id.sub contDiff_const).mul (contDiff_scaledBump tk ε)
  let fElem : TaylorSobolevSpace 3 0 1 := ofContDiffOn 3 0 1 f hf_cd.contDiffOn
  let gElem : TaylorSobolevSpace 2 0 1 := ofContDiffOn 2 0 1 g hg_cd.contDiffOn
  have hf0_zero : f 0 = 0 := by
    refine scaledBump_of_le_abs hδ_pos ?_
    rw [zero_sub, abs_neg, abs_of_pos hζk.1]
    linarith [min_le_left ζk (1 - ζk)]
  have hf1_zero : f 1 = 0 := by
    refine scaledBump_of_le_abs hδ_pos ?_
    rw [abs_of_pos (sub_pos.mpr hζk.2)]
    linarith [min_le_right ζk (1 - ζk)]
  have hf_dir : fElem ∈ dirichletSubmodule3 := by
    rw [mem_dirichletSubmodule3_iff, ofContDiffOn_apply, ofContDiffOn_apply]
    exact ⟨hf0_zero, hf1_zero⟩
  have hg_zero : gElem ∈ zeroLeftSubmodule2 := by
    rw [mem_zeroLeftSubmodule2_iff, ofContDiffOn_apply]
    dsimp only [g]
    have hb0 : scaledBump tk ε 0 = 0 := by
      refine scaledBump_of_le_abs hε_pos ?_
      rw [zero_sub, abs_neg, abs_of_pos htk.1]
      linarith [min_le_left tk (1 - tk)]
    rw [hb0, mul_zero]
  let u : bivDirichletSubmodule32 :=
    ⟨tensorProd fElem gElem, tensorProd_mem_bivDirichletSubmodule32 hf_dir hg_zero⟩
  have heval : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      classicalParabolicDirichletCLM κ β γ u p =
        f p.1 * iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) p.2 -
          κ * (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) p.1 * g p.2) +
          γ * β * (f p.1 * g p.2) := fun ⟨ζ, t⟩ ↦ by
    rw [classicalParabolicDirichletCLM_apply]
    dsimp only [u, fElem, gElem]
    rw [timeDerivCLM_tensorProd_ofContDiffOn _ hg_cd.contDiffOn ζ t,
      spatialDeriv2CLM_tensorProd_ofContDiffOn hf_cd.contDiffOn _ ζ t,
      tensorProd_apply, ofContDiffOn_apply, ofContDiffOn_apply]
  refine ⟨u, fun j hj ↦ ?_, ?_⟩
  · rw [heval (pts j)]
    by_cases hζ_eq : ((pts j).1 : ℝ) = ζk
    · have ht_ne : ((pts j).2 : ℝ) ≠ tk := fun ht_eq ↦
        hfresh j hj (Prod.ext (Subtype.ext hζ_eq) (Subtype.ext ht_eq))
      have hdist_t : ε < |((pts j).2 : ℝ) - tk| := by
        have := hε_sep j hj ht_ne; linarith
      have hg_ev0 : g =ᶠ[𝓝 ((pts j).2 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventuallyEq_zero_scaledBump hε_pos hdist_t] with t ht
        dsimp only [g]; rw [ht, mul_zero]
      have hg0 : g (pts j).2 = 0 := hg_ev0.eq_of_nhds
      have hg1 : iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) (pts j).2 = 0 := by
        rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 1) contDiff_const (pts j).2.2 hg_ev0,
          iteratedDeriv_one, deriv_const]
      rw [hg0, hg1]; ring
    · have hdist_ζ : δ < |((pts j).1 : ℝ) - ζk| := by
        have := hδ_sep j hj hζ_eq; linarith
      have hf_ev0 : f =ᶠ[𝓝 ((pts j).1 : ℝ)] fun _ ↦ (0 : ℝ) :=
        eventuallyEq_zero_scaledBump hδ_pos hdist_ζ
      have hf0 : f (pts j).1 = 0 := hf_ev0.eq_of_nhds
      have hf2 : iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) (pts j).1 = 0 := by
        rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 2) contDiff_const (pts j).1.2 hf_ev0,
          iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
      rw [hf0, hf2]; ring
  · rw [heval (pts k)]
    have hf_k : f ζk = 1 := scaledBump_self ζk δ
    have hg_k : g tk = 0 := by simp [g]
    have hg_ev : g =ᶠ[𝓝 tk] fun t ↦ t - tk := by
      filter_upwards [eventuallyEq_one_scaledBump tk hε_pos] with t ht
      dsimp only [g]; rw [ht, mul_one]
    have hg1_k : iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) tk = 1 := by
      rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 1)
          (contDiff_id.sub contDiff_const) (pts k).2.2 hg_ev,
        iteratedDeriv_one, ((hasDerivAt_id tk).sub_const tk).deriv]
    change f ζk * iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) tk -
      κ * (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) ζk * g tk) +
      γ * β * (f ζk * g tk) ≠ 0
    rw [hf_k, hg_k, hg1_k]; norm_num

private lemma caputoDeriv_scaledBump_lower {α tk δ' : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ'_pos : 0 < δ') (hδ'_lt : δ' < tk) :
    (δ') ^ (-α) / Real.Gamma (1 - α) ≤ caputoDeriv α 0 (scaledBump tk δ') tk := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  set g := scaledBump tk δ'
  have hg_cd : ContDiff ℝ 2 g := contDiff_scaledBump tk δ'
  have hg_d_cont : Continuous (deriv g) := hg_cd.continuous_deriv one_le_two
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  simp only [show (1 - α) - 1 = -α by ring, smul_eq_mul]
  have hsub : Ioo (tk - δ') tk ⊆ Ioo (0 : ℝ) tk :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩
  have hint_full : IntegrableOn
      (fun τ ↦ ((tk - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ) (Ioo (0 : ℝ) tk) volume := by
    have hrl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) tk :=
      hg_d_cont.continuousOn.riemannLiouvilleIntegrable h1α
    simpa only [riemannLiouvilleIntegrable_iff, show (1 - α) - 1 = -α by ring,
      smul_eq_mul] using hrl
  have hnn_full : ∀ τ ∈ Ioo (0 : ℝ) tk,
      0 ≤ ((tk - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ := fun τ hτ ↦
    mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le hG.le)
      (deriv_scaledBump_nonneg hδ'_pos hτ.2.le)
  have hge_sub : ∫ τ in Ioo (tk - δ') tk,
        ((tk - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ ≤
      ∫ τ in Ioo (0 : ℝ) tk,
        ((tk - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ :=
    setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioo).mono hnn_full) hsub.eventuallySubset
  have hint_const : IntegrableOn
      (fun τ ↦ ((δ') ^ (-α) / Real.Gamma (1 - α)) * deriv g τ) (Ioo (tk - δ') tk) volume :=
    (hg_d_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hpt_le : ∀ τ ∈ Ioo (tk - δ') tk,
      ((δ') ^ (-α) / Real.Gamma (1 - α)) * deriv g τ ≤
        ((tk - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ := fun τ hτ ↦ by
    have hτ_pos : 0 < tk - τ := sub_pos.mpr hτ.2
    have hτ_le : tk - τ ≤ δ' := by linarith [hτ.1]
    have hrpow : (δ') ^ (-α) ≤ (tk - τ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hτ_pos hτ_le (neg_nonpos.mpr hα0.le)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hG.le)
      (deriv_scaledBump_nonneg hδ'_pos hτ.2.le)
  have hmono_int := setIntegral_mono_on hint_const (hint_full.mono_set hsub)
    measurableSet_Ioo hpt_le
  have hftc : ∫ τ in Ioo (tk - δ') tk, deriv g τ = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      hg_cd.continuous.continuousOn
      (fun τ _ ↦ (hg_cd.differentiable (by norm_num) τ).hasDerivAt)
      (hg_d_cont.intervalIntegrable (μ := volume) (tk - δ') tk)
    rw [hsub_ftc]
    dsimp only [g]
    rw [scaledBump_self tk δ',
      scaledBump_of_le_abs hδ'_pos (by rw [show tk - δ' - tk = -δ' by ring, abs_neg,
        abs_of_pos hδ'_pos]), sub_zero]
  rw [integral_const_mul, hftc, mul_one] at hmono_int
  exact hmono_int.trans hge_sub

private lemma caputoDeriv_scaledBump_upper_after {α tk ε δ' s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε_pos : 0 < ε) (hδ'_pos : 0 < δ')
    (hδ'_le : δ' ≤ ε / 2) (hδ'_tk : δ' < tk) (hs : tk + 2 * ε ≤ s) :
    |caputoDeriv α 0 (scaledBump tk δ') s| ≤
      2 * (ε ^ (-α) / Real.Gamma (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  set g := scaledBump tk δ'
  have hg_cd : ContDiff ℝ 2 g := contDiff_scaledBump tk δ'
  have hg_d_cont : Continuous (deriv g) := hg_cd.continuous_deriv one_le_two
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
  simp only [show (1 - α) - 1 = -α by ring, smul_eq_mul]
  have ha_pos : 0 < tk - δ' := sub_pos.mpr hδ'_tk
  have hbs : tk + δ' < s := by linarith
  have hsupp : ∀ τ ∈ Ioo (0 : ℝ) s, τ ∉ Icc (tk - δ') (tk + δ') → deriv g τ = 0 := fun τ _ hnot ↦ by
    have hdist : δ' < |τ - tk| := by
      by_contra hle
      exact hnot ⟨by linarith [(abs_le.mp (not_lt.mp hle)).1],
        by linarith [(abs_le.mp (not_lt.mp hle)).2]⟩
    exact (eventuallyEq_zero_scaledBump hδ'_pos hdist).deriv_eq.trans (deriv_const τ 0)
  have hrl_int : IntegrableOn
      (fun τ ↦ ‖((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ‖) (Ioo (0 : ℝ) s) volume := by
    have hrl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) s :=
      hg_d_cont.continuousOn.riemannLiouvilleIntegrable h1α
    exact (by simpa only [riemannLiouvilleIntegrable_iff, show (1 - α) - 1 = -α by ring,
      smul_eq_mul] using hrl : IntegrableOn _ _ _).norm
  have h1 := norm_integral_le_integral_norm
    (f := fun τ ↦ ((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ)
    (μ := volume.restrict (Ioo (0 : ℝ) s))
  have hind_eq : ∫ τ in Ioo (0 : ℝ) s, ‖((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ‖ =
      ∫ τ in Icc (tk - δ') (tk + δ'),
        ‖((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ‖ := by
    have hsub_cc : Icc (tk - δ') (tk + δ') ⊆ Ioo (0 : ℝ) s :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le ha_pos hτ.1, lt_of_le_of_lt hτ.2 hbs⟩
    have hind : ∀ τ ∈ Ioo (0 : ℝ) s,
        ‖((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ‖ =
          Set.indicator (Icc (tk - δ') (tk + δ'))
            (fun u ↦ ‖((s - u) ^ (-α) / Real.Gamma (1 - α)) * deriv g u‖) τ := fun τ hτ ↦ by
      by_cases hmem : τ ∈ Icc (tk - δ') (tk + δ')
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hsupp τ hτ hmem, mul_zero, norm_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hind,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub_cc]
  have hpt_bound : ∫ τ in Icc (tk - δ') (tk + δ'),
        ‖((s - τ) ^ (-α) / Real.Gamma (1 - α)) * deriv g τ‖ ≤
      (ε ^ (-α) / Real.Gamma (1 - α)) * ∫ τ in Icc (tk - δ') (tk + δ'), |deriv g τ| := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (hrl_int.mono_set fun τ hτ ↦ ⟨lt_of_lt_of_le ha_pos hτ.1, lt_of_le_of_lt hτ.2 hbs⟩)
      ((continuous_abs.comp hg_d_cont).continuousOn.integrableOn_Icc.const_mul _)
      measurableSet_Icc fun τ hτ ↦ ?_
    have hsτ_ge : ε ≤ s - τ := by linarith [hτ.2]
    have hsτ_pos : 0 < s - τ := lt_of_lt_of_le hε_pos hsτ_ge
    have hrpow : (s - τ) ^ (-α) ≤ ε ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hε_pos hsτ_ge (neg_nonpos.mpr hα0.le)
    rw [norm_mul, Real.norm_eq_abs ((s - τ) ^ (-α) / _), abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hsτ_pos _), abs_of_pos hG, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hG.le) (abs_nonneg _)
  have hint_abs : ∫ τ in Icc (tk - δ') (tk + δ'), |deriv g τ| = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_d_cont.abs.intervalIntegrable (μ := volume) (tk - δ') tk)
      (hg_d_cont.abs.intervalIntegrable (μ := volume) tk (tk + δ'))).symm
    rw [hsplit]
    have hleft : ∫ τ in (tk - δ')..tk, |deriv g τ| = 1 := by
      have hcongr : ∀ τ ∈ uIcc (tk - δ') tk, |deriv g τ| = deriv g τ := fun τ hτ ↦ by
        rw [uIcc_of_le (by linarith)] at hτ
        exact abs_of_nonneg (deriv_scaledBump_nonneg hδ'_pos hτ.2)
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          hg_cd.continuous.continuousOn
          (fun τ _ ↦ (hg_cd.differentiable (by norm_num) τ).hasDerivAt)
          (hg_d_cont.intervalIntegrable (μ := volume) (tk - δ') tk)]
      dsimp only [g]
      rw [scaledBump_self tk δ',
        scaledBump_of_le_abs hδ'_pos (by rw [show tk - δ' - tk = -δ' by ring, abs_neg,
          abs_of_pos hδ'_pos]), sub_zero]
    have hright : ∫ τ in tk..(tk + δ'), |deriv g τ| = 1 := by
      have hcongr : ∀ τ ∈ uIcc tk (tk + δ'), |deriv g τ| = -deriv g τ := fun τ hτ ↦ by
        rw [uIcc_of_le (by linarith)] at hτ
        exact abs_of_nonpos (deriv_scaledBump_nonpos hδ'_pos hτ.1)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          hg_cd.continuous.continuousOn
          (fun τ _ ↦ (hg_cd.differentiable (by norm_num) τ).hasDerivAt)
          (hg_d_cont.intervalIntegrable (μ := volume) tk (tk + δ'))]
      dsimp only [g]
      rw [scaledBump_self tk δ',
        scaledBump_of_le_abs hδ'_pos (by rw [show tk + δ' - tk = δ' by ring,
          abs_of_pos hδ'_pos]), zero_sub, neg_neg]
    rw [hleft, hright]; norm_num
  rw [hind_eq] at h1
  rw [hint_abs, mul_comm] at hpt_bound
  exact h1.trans hpt_bound

private lemma sep_zeroVel_interior {α : ℝ} (κ β γ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (k : ℕ)
    (hζk : ((pts k).1 : ℝ) ∈ Ioo (0 : ℝ) 1) (htk : ((pts k).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hfresh : ∀ j < k, pts j ≠ pts k) :
    ∃ u : bivDirichletZeroVelSubmodule32,
      (∀ j < k, fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u (pts j) = 0) ∧
      fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u (pts k) ≠ 0 := by
  by_contra hno
  push Not at hno
  let L_op := fractionalParabolicDirichletZeroVelCLM α κ β γ hα1
  let Lj : Fin k → bivDirichletZeroVelSubmodule32 →ₗ[ℝ] ℝ := fun j ↦
    ((evalBivCLM 1 1 (pts j.1)).comp L_op).toLinearMap
  let K : bivDirichletZeroVelSubmodule32 →ₗ[ℝ] ℝ :=
    ((evalBivCLM 1 1 (pts k)).comp L_op).toLinearMap
  have hker : ⨅ j : Fin k, LinearMap.ker (Lj j) ≤ LinearMap.ker K := fun u hu ↦ by
    rw [Submodule.mem_iInf] at hu
    change evalBivCLM 1 1 (pts k) (L_op u) = 0
    rw [← coe_biv_eq_evalBivCLM]
    refine hno u fun j hj ↦ ?_
    have hj0 : evalBivCLM 1 1 (pts j) (L_op u) = 0 := hu ⟨j, hj⟩
    rwa [← coe_biv_eq_evalBivCLM] at hj0
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  have hcomb : ∀ u : bivDirichletZeroVelSubmodule32,
      L_op u (pts k) = ∑ j : Fin k, c j * L_op u (pts j.1) := fun u ↦ by
    have h := congrArg (fun lin : bivDirichletZeroVelSubmodule32 →ₗ[ℝ] ℝ ↦ lin u) hc_eq.symm
    simpa [K, Lj, ← coe_biv_eq_evalBivCLM, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] using h
  set ζk : ℝ := ((pts k).1 : ℝ)
  set tk : ℝ := ((pts k).2 : ℝ)
  obtain ⟨δ, hδ_pos, hδ_bd, hδ_sep⟩ :=
    exists_sep_radius k (fun j ↦ ((pts j).1 : ℝ)) ζk hζk
  obtain ⟨ε, hε_pos, hε_bd, hε_sep⟩ :=
    exists_sep_radius k (fun j ↦ ((pts j).2 : ℝ)) tk htk
  let f : ℝ → ℝ := scaledBump ζk δ
  have hf_cd : ContDiff ℝ 3 f := contDiff_scaledBump ζk δ
  let fElem : TaylorSobolevSpace 3 0 1 := ofContDiffOn 3 0 1 f hf_cd.contDiffOn
  have hf0_zero : f 0 = 0 := by
    refine scaledBump_of_le_abs hδ_pos ?_
    rw [zero_sub, abs_neg, abs_of_pos hζk.1]
    linarith [min_le_left ζk (1 - ζk)]
  have hf1_zero : f 1 = 0 := by
    refine scaledBump_of_le_abs hδ_pos ?_
    rw [abs_of_pos (sub_pos.mpr hζk.2)]
    linarith [min_le_right ζk (1 - ζk)]
  have hf_dir : fElem ∈ dirichletSubmodule3 := by
    rw [mem_dirichletSubmodule3_iff, ofContDiffOn_apply, ofContDiffOn_apply]
    exact ⟨hf0_zero, hf1_zero⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let M_pt : ℝ := 2 * (ε ^ (-α) / Real.Gamma (1 - α))
  let C_sum : ℝ := (∑ j : Fin k, |c j|) * M_pt
  let R : ℝ := max 1 (Real.Gamma (1 - α) * (C_sum + |γ * β| + 1) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let δ' : ℝ := min (ε / 2) (R ^ (-1 / α))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hε_pos) (Real.rpow_pos_of_pos hR_pos _)
  have hδ'_le : δ' ≤ ε / 2 := min_le_left _ _
  have hδ'_tk : δ' < tk := lt_of_le_of_lt hδ'_le
    (lt_trans (half_lt_self hε_pos) (lt_of_lt_of_le hε_bd (min_le_left _ _)))
  let g : ℝ → ℝ := scaledBump tk δ'
  have hg_cd : ContDiff ℝ 2 g := contDiff_scaledBump tk δ'
  let gElem : TaylorSobolevSpace 2 0 1 := ofContDiffOn 2 0 1 g hg_cd.contDiffOn
  have hg_ev0 : g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    eventuallyEq_zero_scaledBump hδ'_pos (by rw [zero_sub, abs_neg, abs_of_pos htk.1]; exact hδ'_tk)
  have hg_zero : gElem ∈ zeroLeftSubmodule2 := by
    rw [mem_zeroLeftSubmodule2_iff, ofContDiffOn_apply]; exact hg_ev0.eq_of_nhds
  have hg_vel : gElem.initJet.ofLp 1 = 0 := by
    rw [initJet_ofContDiffOn]
    change iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) 0 = 0
    rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 1) contDiff_const
      (left_mem_Icc.mpr zero_le_one) hg_ev0, iteratedDeriv_one, deriv_const]
  have hu_mem : tensorProd fElem gElem ∈ bivDirichletZeroVelSubmodule32 := by
    rw [mem_bivDirichletZeroVelSubmodule32_iff]
    refine ⟨tensorProd_mem_bivDirichletSubmodule32 hf_dir hg_zero, ?_⟩
    rw [← mem_bivZeroVelSubmodule32_iff, mem_bivZeroVelSubmodule32_iff_components]
    exact ⟨fun i ↦ by simp [hg_vel], by simp [hg_vel]⟩
  let u : bivDirichletZeroVelSubmodule32 := ⟨tensorProd fElem gElem, hu_mem⟩
  have heval : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      L_op u p = f p.1 * caputoDeriv α 0 g p.2 -
        κ * (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) p.1 * g p.2) +
        γ * β * (f p.1 * g p.2) := fun ⟨ζ, t⟩ ↦ by
    dsimp only [L_op, u]
    rw [fractionalParabolicDirichletZeroVelCLM_apply,
      caputoTimeZeroVelCLM_apply_eq_caputoDeriv hα1 _ ζ t (F := (f ζ) • g)
        fun s hs ↦ by simp [fElem, gElem, tensorProd_apply, ofContDiffOn_apply],
      ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one, smul_eq_mul,
      spatialDeriv2CLM_tensorProd_ofContDiffOn hf_cd.contDiffOn _ ζ t,
      tensorProd_apply]
    simp only [fElem, gElem, ofContDiffOn_apply]
  have hj_bound : ∀ j : Fin k, |L_op u (pts j.1)| ≤ M_pt := fun j ↦ by
    have hM_nn : 0 ≤ M_pt := by dsimp only [M_pt]; positivity
    rw [heval (pts j.1)]
    by_cases hζ_eq : ((pts j.1).1 : ℝ) = ζk
    · have ht_ne : ((pts j.1).2 : ℝ) ≠ tk := fun ht_eq ↦
        hfresh j.1 j.2 (Prod.ext (Subtype.ext hζ_eq) (Subtype.ext ht_eq))
      have hdist_t : 2 * ε < |((pts j.1).2 : ℝ) - tk| := hε_sep j.1 j.2 ht_ne
      have hg_pt0 : g (pts j.1).2 = 0 :=
        scaledBump_of_le_abs hδ'_pos (by linarith)
      have hf_pt1 : f (pts j.1).1 = 1 := by rw [hζ_eq]; exact scaledBump_self ζk δ
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have hlt_δ' : ((pts j.1).2 : ℝ) < tk - δ' := by
          rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_t; linarith
        have hcap0 : caputoDeriv α 0 g (pts j.1).2 = 0 := by
          rw [caputoDeriv_def]
          refine (riemannLiouvilleIntegral_congr (g := 0) fun τ hτ ↦ ?_).trans
            (riemannLiouvilleIntegral_zero _ _ _)
          have hdist_τ : δ' < |τ - tk| := by
            rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2]
          exact (eventuallyEq_zero_scaledBump hδ'_pos hdist_τ).deriv_eq.trans (deriv_const τ 0)
        rw [hg_pt0, hcap0]; simp [hM_nn]
      · have hgt_2ε : tk + 2 * ε ≤ ((pts j.1).2 : ℝ) := by
          rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_t; linarith
        rw [hf_pt1, hg_pt0]
        simp only [one_mul, mul_zero, sub_zero, add_zero]
        exact caputoDeriv_scaledBump_upper_after hα0 hα1 hε_pos hδ'_pos hδ'_le hδ'_tk hgt_2ε
    · have hdist_ζ : δ < |((pts j.1).1 : ℝ) - ζk| := by
        have := hδ_sep j.1 j.2 hζ_eq; linarith
      have hf_ev0 : f =ᶠ[𝓝 ((pts j.1).1 : ℝ)] fun _ ↦ (0 : ℝ) :=
        eventuallyEq_zero_scaledBump hδ_pos hdist_ζ
      have hf0 : f (pts j.1).1 = 0 := hf_ev0.eq_of_nhds
      have hf2 : iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) (pts j.1).1 = 0 := by
        rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 2) contDiff_const (pts j.1).1.2 hf_ev0,
          iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
      rw [hf0, hf2]; simp [hM_nn]
  have hupper : L_op u (pts k) ≤ C_sum := by
    rw [hcomb u]
    calc ∑ j : Fin k, c j * L_op u (pts j.1)
        ≤ ∑ j : Fin k, |c j * L_op u (pts j.1)| :=
          Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ j : Fin k, |c j| * |L_op u (pts j.1)| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin k, |c j| * M_pt :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj_bound j) (abs_nonneg _)
      _ = C_sum := (Finset.sum_mul _ _ _).symm
  have hlower : C_sum + 1 ≤ L_op u (pts k) := by
    rw [heval (pts k)]
    have hfk : f ζk = 1 := scaledBump_self ζk δ
    have hgk : g tk = 1 := scaledBump_self tk δ'
    have hf2k : iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) ζk = 0 := by
      rw [iteratedDerivWithin_eq_of_eventuallyEq (n := 2) contDiff_const (pts k).1.2
          (eventuallyEq_one_scaledBump ζk hδ_pos),
        iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
    change f ζk * caputoDeriv α 0 g tk -
      κ * (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) ζk * g tk) +
      γ * β * (f ζk * g tk) ≥ _
    rw [hfk, hgk, hf2k]
    have hcap_ge := caputoDeriv_scaledBump_lower hα0 hα1 hδ'_pos hδ'_tk
    have hrpow_ge : R ≤ (δ') ^ (-α) := by
      have hle_r : δ' ≤ R ^ (-1 / α) := min_le_right _ _
      have h1 := Real.rpow_le_rpow_of_nonpos hδ'_pos hle_r (neg_nonpos.mpr hα0.le)
      rw [← Real.rpow_mul hR_pos.le, show (-1 / α) * (-α) = 1 by field_simp [hα0.ne'],
        Real.rpow_one] at h1
      exact h1
    have hdiv_ge : C_sum + |γ * β| + 1 < (δ') ^ (-α) / Real.Gamma (1 - α) := by
      rw [lt_div_iff₀ hG]
      have hR_gt : Real.Gamma (1 - α) * (C_sum + |γ * β| + 1) < R := by
        dsimp only [R]; linarith [le_max_right 1 (Real.Gamma (1 - α) * (C_sum + |γ * β| + 1) + 1)]
      linarith
    linarith [neg_abs_le (γ * β)]
  linarith

private lemma sep_frac_interior {α : ℝ} (κ β γ : ℝ) (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (k : ℕ)
    (hζk : ((pts k).1 : ℝ) ∈ Ioo (0 : ℝ) 1) (htk : ((pts k).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hfresh : ∀ j < k, pts j ≠ pts k) :
    ∃ u : bivDirichletSubmodule32,
      (∀ j < k, fractionalParabolicDirichletCLM α κ β γ hαhalf u (pts j) = 0) ∧
      fractionalParabolicDirichletCLM α κ β γ hαhalf u (pts k) ≠ 0 := by
  have hα1 : α < 1 := by linarith
  obtain ⟨u₀, hzero, hne⟩ := sep_zeroVel_interior κ β γ hα0 hα1 k hζk htk hfresh
  have hdir := (mem_bivDirichletZeroVelSubmodule32_iff.mp u₀.2).1
  have hcoinc : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      fractionalParabolicDirichletCLM α κ β γ hαhalf ⟨u₀.1, hdir⟩ p =
        fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u₀ p := fun p ↦ by
    rw [fractionalParabolicDirichletCLM_apply, fractionalParabolicDirichletZeroVelCLM_apply]
    dsimp only
    rw [caputoTimeZeroVelCLM_eq_caputoTimeCLM hαhalf (dirichletZeroVelToZeroVelCLM u₀),
      dirichletZeroVelToZeroVelCLM_coe]
  exact ⟨⟨u₀.1, hdir⟩, fun j hj ↦ (hcoinc (pts j)).trans (hzero j hj),
    fun hk0 ↦ hne ((hcoinc (pts k)).symm.trans hk0)⟩

/-- **Interior linear independence (classical)**: for any injective sequence of collocation points
in the open interior $(0, 1)^2$, `collocAtom (classicalParabolicDirichletCLM κ β γ) pts` is
linearly independent. -/
theorem linearIndependent_collocAtom_classical_of_interior (κ β γ : ℝ)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hinj : Function.Injective pts)
    (hint : ∀ n, ((pts n).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ((pts n).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    LinearIndependent ℝ (collocAtom (classicalParabolicDirichletCLM κ β γ) pts) :=
  linearIndependent_collocAtom_of_sep fun k ↦
    sep_classical_interior κ β γ k (hint k).1 (hint k).2 fun _ hj h ↦ hj.ne (hinj h)

/-- **Interior linear independence (fractional $0 < \alpha < 1/2$)**: for any injective sequence of
collocation points in $(0, 1)^2$, `collocAtom (fractionalParabolicDirichletCLM α κ β γ hαhalf) pts`
is linearly independent. -/
theorem linearIndependent_collocAtom_frac_of_interior {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hinj : Function.Injective pts)
    (hint : ∀ n, ((pts n).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ((pts n).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    LinearIndependent ℝ (collocAtom (fractionalParabolicDirichletCLM α κ β γ hαhalf) pts) :=
  linearIndependent_collocAtom_of_sep fun k ↦
    sep_frac_interior κ β γ hα0 hαhalf k (hint k).1 (hint k).2 fun _ hj h ↦ hj.ne (hinj h)

/-- **Interior linear independence (zero-initial-velocity fractional $0 < \alpha < 1$)**: for any
injective sequence of collocation points in $(0, 1)^2$,
`collocAtom (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1) pts` is linearly independent. -/
theorem linearIndependent_collocAtom_zeroVel_of_interior {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hinj : Function.Injective pts)
    (hint : ∀ n, ((pts n).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ((pts n).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    LinearIndependent ℝ (collocAtom (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1) pts) :=
  linearIndependent_collocAtom_of_sep fun k ↦
    sep_zeroVel_interior κ β γ hα0 hα1 k (hint k).1 (hint k).2 fun _ hj h ↦ hj.ne (hinj h)

/-- **Unconditional pivot-subsequence density (classical)**: for every dense sequence
`pts : ℕ → [0, 1]^2` and every $x \in [0, 1]^2$, there exists a strictly increasing subsequence of
Gram–Schmidt pivot indices converging to $x$. -/
theorem exists_pivot_subseq_classical_of_denseRange (κ β γ : ℝ)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hpts : DenseRange pts)
    (x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∀ n, collocNormFactor (collocAtom (classicalParabolicDirichletCLM κ β γ) pts) (idx n) ≠ 0) ∧
      Tendsto (pts ∘ idx) atTop (𝓝 x) :=
  exists_pivot_subseq_of_sep (sep_classical_interior κ β γ) hpts x

/-- **Unconditional pivot-subsequence density (fractional $0 < \alpha < 1/2$)**. -/
theorem exists_pivot_subseq_frac_of_denseRange {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hpts : DenseRange pts)
    (x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∀ n, collocNormFactor
        (collocAtom (fractionalParabolicDirichletCLM α κ β γ hαhalf) pts) (idx n) ≠ 0) ∧
      Tendsto (pts ∘ idx) atTop (𝓝 x) :=
  exists_pivot_subseq_of_sep (sep_frac_interior κ β γ hα0 hαhalf) hpts x

/-- **Unconditional pivot-subsequence density (zero-initial-velocity fractional
$0 < \alpha < 1$)**. -/
theorem exists_pivot_subseq_zeroVel_of_denseRange {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    {pts : ℕ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hpts : DenseRange pts)
    (x : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∀ n, collocNormFactor
        (collocAtom (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1) pts) (idx n) ≠ 0) ∧
      Tendsto (pts ∘ idx) atTop (𝓝 x) :=
  exists_pivot_subseq_of_sep (sep_zeroVel_interior κ β γ hα0 hα1) hpts x

end PivotDensity

end TaylorSobolev
