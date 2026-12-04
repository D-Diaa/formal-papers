module

public import PaperLib.Analysis.PDE.EricksenLeslie.SobolevWirtinger

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Conformal Möbius Boost Bubbles and Concentration

The one-parameter family of conformal Möbius boost maps $b_a : \mathbb{R}^3 \to \mathbb{R}^3$
toward the north pole, smooth harmonicity and exact $4\pi$ conformal invariants of $b_a$, and
strong $L^2(\mathbb{S}^2)$ and weak $H^1(\mathbb{S}^2)$ bubble concentration as $a \to +\infty$
(under standard Lean axioms).

## Main declarations

- `PaperLib.EricksenLeslie.conformalBoost`, `PaperLib.EricksenLeslie.conformalBoost_def`,
  `PaperLib.EricksenLeslie.conformalBoost_zero`,
  `PaperLib.EricksenLeslie.conformalBoost_of_ne_zero`,
  `PaperLib.EricksenLeslie.conformalBoost_apply_zero`,
  `PaperLib.EricksenLeslie.conformalBoost_apply_one`,
  `PaperLib.EricksenLeslie.conformalBoost_apply_two`,
  `PaperLib.EricksenLeslie.conformalBoost_zero_param`: conformal Möbius boost family $b_a$ on
  $\mathbb{R}^3$.
- `PaperLib.EricksenLeslie.contDiffOn_conformalBoost`,
  `PaperLib.EricksenLeslie.norm_conformalBoost_eq_one`,
  `PaperLib.EricksenLeslie.sphereVecGradNormSq_conformalBoost`,
  `PaperLib.EricksenLeslie.sphereTension_conformalBoost`,
  `PaperLib.EricksenLeslie.isSmoothSphereHarmonic_conformalBoost`,
  `PaperLib.EricksenLeslie.memSphereMapH1_conformalBoost`,
  `PaperLib.EricksenLeslie.sphereAntiHolEnergy_conformalBoost`,
  `PaperLib.EricksenLeslie.sphereDirichletEnergy_conformalBoost`,
  `PaperLib.EricksenLeslie.sphereHolEnergy_conformalBoost`,
  `PaperLib.EricksenLeslie.sphereJacobianIntegral_conformalBoost`: smooth harmonicity and exact
  $4\pi$ invariants of $b_a$.
- `PaperLib.EricksenLeslie.tendsto_L2_conformalBoost_northPole`,
  `PaperLib.EricksenLeslie.tendstoWeakSphereH1_conformalBoost_northPole`: strong $L^2(\mathbb{S}^2)$
  and weak $H^1(\mathbb{S}^2)$ bubble concentration as $a \to +\infty$.

## References

- F. Hélein, *Harmonic Maps, Conservation Laws and Moving Frames*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511543036`.
- F.-H. Lin & T. Rivière, *Energy quantization for harmonic maps*, Duke Math. J. **111** (2002),
  no. 1, 177–193, `doi:10.1215/s0012-7094-02-11116-8`.
- F. Lin & C. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, `doi:10.1142/6679`.
- J. Qing, *On singularities of the heat flow for harmonic maps from surfaces into spheres*,
  Comm. Anal. Geom. **3** (1995), no. 2, 297–315, `doi:10.4310/cag.1995.v3.n2.a4`.
- P. M. Topping, *Rigidity in the harmonic map heat flow*, J. Differential Geom. **45** (1997),
  no. 3, 593–610, `doi:10.4310/jdg/1214459844`.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Conformal Möbius boost family -/

/-- Conformal Möbius boost map $b_a : \mathbb{R}^3 \to \mathbb{R}^3$ of rapidity $a \in \mathbb{R}$
toward the north pole $e_3$, extended radially off the origin and set to $e_3$ at $0$. -/
@[expose] noncomputable def conformalBoost (a : ℝ) (x : Vec3) : Vec3 :=
  @ite _ (x = 0) (Classical.propDecidable _) northPole
    (let xhat : Vec3 := (‖x‖)⁻¹ • x
     let D : ℝ := Real.cosh a + Real.sinh a * xhat 2
     WithLp.toLp 2 ![xhat 0 / D, xhat 1 / D, (Real.sinh a + Real.cosh a * xhat 2) / D])

/-- Definitional equation for `conformalBoost`. -/
lemma conformalBoost_def (a : ℝ) (x : Vec3) :
    conformalBoost a x =
      @ite _ (x = 0) (Classical.propDecidable _) northPole
        (let xhat : Vec3 := (‖x‖)⁻¹ • x
         let D : ℝ := Real.cosh a + Real.sinh a * xhat 2
         WithLp.toLp 2 ![xhat 0 / D, xhat 1 / D, (Real.sinh a + Real.cosh a * xhat 2) / D]) := by
  rfl

/-- At the origin, `conformalBoost a 0` evaluates to `northPole`. -/
@[simp, grind =] lemma conformalBoost_zero (a : ℝ) : conformalBoost a 0 = northPole := by
  simp [conformalBoost_def]

/-- Explicit formula for `conformalBoost a x` at any nonzero vector $x \in \mathbb{R}^3$. -/
lemma conformalBoost_of_ne_zero (a : ℝ) {x : Vec3} (hx : x ≠ 0) :
    conformalBoost a x =
      WithLp.toLp 2
        ![((‖x‖)⁻¹ • x) 0 / (Real.cosh a + Real.sinh a * ((‖x‖)⁻¹ • x) 2),
          ((‖x‖)⁻¹ • x) 1 / (Real.cosh a + Real.sinh a * ((‖x‖)⁻¹ • x) 2),
          (Real.sinh a + Real.cosh a * ((‖x‖)⁻¹ • x) 2) /
            (Real.cosh a + Real.sinh a * ((‖x‖)⁻¹ • x) 2)] := by
  simp [conformalBoost_def, hx]

/-- First coordinate of `conformalBoost a z` on $\mathbb{S}^2$. -/
@[simp, grind =] lemma conformalBoost_apply_zero (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    conformalBoost a z 0 = z 0 / (Real.cosh a + Real.sinh a * z 2) := by
  simp [conformalBoost_of_ne_zero a (sphere_subset_compl_zero hz), mem_sphere_zero_iff_norm.mp hz]

/-- Second coordinate of `conformalBoost a z` on $\mathbb{S}^2$. -/
@[simp, grind =] lemma conformalBoost_apply_one (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    conformalBoost a z 1 = z 1 / (Real.cosh a + Real.sinh a * z 2) := by
  simp [conformalBoost_of_ne_zero a (sphere_subset_compl_zero hz), mem_sphere_zero_iff_norm.mp hz]

/-- Third coordinate of `conformalBoost a z` on $\mathbb{S}^2$. -/
@[simp, grind =] lemma conformalBoost_apply_two (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    conformalBoost a z 2 =
      (Real.sinh a + Real.cosh a * z 2) / (Real.cosh a + Real.sinh a * z 2) := by
  simp [conformalBoost_of_ne_zero a (sphere_subset_compl_zero hz), mem_sphere_zero_iff_norm.mp hz]

/-- At rapidity $a = 0$, `conformalBoost 0` agrees with `sphereIdMap` on $\mathbb{S}^2$. -/
lemma conformalBoost_zero_param {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    conformalBoost 0 z = sphereIdMap z := by
  ext i; fin_cases i
  · simp [conformalBoost_apply_zero 0 hz, sphereIdMap_apply]
  · simp [conformalBoost_apply_one 0 hz, sphereIdMap_apply]
  · simp [conformalBoost_apply_two 0 hz, sphereIdMap_apply]

/-! ### Private boost helpers and tangential derivative formulas -/

private noncomputable def boostDenom (a s : ℝ) : ℝ := Real.cosh a + Real.sinh a * s

private lemma boostDenom_def (a s : ℝ) : boostDenom a s = Real.cosh a + Real.sinh a * s := rfl

private lemma boostDenom_eq_exp (a s : ℝ) :
    boostDenom a s = (Real.exp a * (1 + s) + Real.exp (-a) * (1 - s)) / 2 := by
  simp only [boostDenom_def, Real.cosh_eq, Real.sinh_eq]; ring

private lemma boostDenom_pos (a : ℝ) {s : ℝ} (hs : |s| ≤ 1) : 0 < boostDenom a s := by
  refine (Real.exp_pos (-|a|)).trans_le ?_
  rw [boostDenom_eq_exp]
  have hs1 : 0 ≤ 1 + s := by linarith [(abs_le.mp hs).1]
  have hs2 : 0 ≤ 1 - s := by linarith [(abs_le.mp hs).2]
  have ha1 : Real.exp (-|a|) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith [neg_abs_le a])
  have ha2 : Real.exp (-|a|) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith [le_abs_self a])
  nlinarith

private lemma boostDenom_pos_of_mem_sphere (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) : 0 < boostDenom a (z 2) := by
  refine boostDenom_pos a ?_
  have hle : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2
  simpa [mem_sphere_zero_iff_norm.mp hz] using hle

private noncomputable def boostOpen (a : ℝ) : Set Vec3 := {y : Vec3 | 0 < boostDenom a (y 2)}

private lemma isOpen_boostOpen (a : ℝ) : IsOpen (boostOpen a) :=
  isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous))

private lemma sphere_subset_boostOpen (a : ℝ) : Metric.sphere (0 : Vec3) 1 ⊆ boostOpen a :=
  fun _ hz ↦ boostDenom_pos_of_mem_sphere a hz

private noncomputable def boostRep (a : ℝ) (y : Vec3) : Vec3 :=
  WithLp.toLp 2
    ![y 0 / boostDenom a (y 2), y 1 / boostDenom a (y 2),
      (Real.sinh a + Real.cosh a * y 2) / boostDenom a (y 2)]

private lemma boostRep_apply_two (a : ℝ) (y : Vec3) :
    boostRep a y 2 = (Real.sinh a + Real.cosh a * y 2) / boostDenom a (y 2) := rfl

private lemma conformalBoost_eq_boostRep_on_sphere (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) : conformalBoost a z = boostRep a z := by
  ext i; fin_cases i
  · simp [conformalBoost_apply_zero a hz, boostRep, boostDenom_def]
  · simp [conformalBoost_apply_one a hz, boostRep, boostDenom_def]
  · simp [conformalBoost_apply_two a hz, boostRep, boostDenom_def]

private lemma contDiffOn_coord (α : Fin 3) (W : Set Vec3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ y α) W :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn

private lemma differentiableAt_coord (α : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y α) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt

private lemma contDiffOn_boostRep (a : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (boostRep a) (boostOpen a) := by
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ boostDenom a (y 2)) (boostOpen a) :=
    contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_coord 2 (boostOpen a)))
  have hDne : ∀ y ∈ boostOpen a, boostDenom a (y 2) ≠ 0 := fun _ hy ↦ ne_of_gt hy
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffOn.comp (contDiffOn_pi.mpr fun α ↦
    ?_) (Set.mapsTo_univ _ _)
  fin_cases α
  · exact (contDiffOn_coord 0 (boostOpen a)).div hD hDne
  · exact (contDiffOn_coord 1 (boostOpen a)).div hD hDne
  · exact (contDiffOn_const.add
      (contDiffOn_const.mul (contDiffOn_coord 2 (boostOpen a)))).div hD hDne

private lemma coordPartialDeriv_comp_two {g : ℝ → ℝ} {g' : ℝ} {x : Vec3}
    (hg : HasDerivAt g g' (x 2)) (i : Fin 3) :
    coordPartialDeriv i (fun y : Vec3 ↦ g (y 2)) x = if i = 2 then g' else 0 := by
  have hfd := hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  rw [coordPartialDeriv_apply,
    show (fun y : Vec3 ↦ g (y 2)) = g ∘ EuclideanSpace.proj (𝕜 := ℝ) 2 from rfl, hfd.fderiv]
  fin_cases i <;> simp

private lemma sphereGrad_comp_two {g : ℝ → ℝ} {g' : ℝ} {x : Vec3}
    (hg : HasDerivAt g g' (x 2)) (i : Fin 3) :
    sphereGrad (fun y : Vec3 ↦ g (y 2)) x i = g' * ((if i = 2 then 1 else 0) - x 2 * x i) := by
  rw [sphereGrad_apply]
  simp only [coordPartialDeriv_comp_two hg, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_mul, zero_add]
  split_ifs <;> ring

private lemma sphereLaplacian_comp_two {W : Set Vec3} (hW : IsOpen W) {g g' g'' : ℝ → ℝ}
    (hg : ∀ y ∈ W, HasDerivAt g (g' (y 2)) (y 2))
    (hg' : ∀ y ∈ W, HasDerivAt g' (g'' (y 2)) (y 2)) {x : Vec3} (hx : x ∈ W) :
    sphereLaplacian (fun y : Vec3 ↦ g (y 2)) x =
      (1 - x 2 ^ 2) * g'' (x 2) - 2 * x 2 * g' (x 2) := by
  have h1 : ∀ j : Fin 3, coordPartialDeriv j (fun y : Vec3 ↦ g (y 2)) =ᶠ[𝓝 x]
      fun y : Vec3 ↦ if j = 2 then g' (y 2) else 0 := fun j ↦
    Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy ↦ coordPartialDeriv_comp_two (hg y hy) j
  have h2 : ∀ i j : Fin 3,
      coordPartialDeriv i (coordPartialDeriv j (fun y : Vec3 ↦ g (y 2))) x =
        if j = 2 then (if i = 2 then g'' (x 2) else 0) else 0 := fun i j ↦ by
    rw [coordPartialDeriv_apply, (h1 j).fderiv_eq, ← coordPartialDeriv_apply]
    by_cases hj : j = 2
    · subst hj; simpa using coordPartialDeriv_comp_two (hg' x hx) i
    · simp [hj]
  rw [sphereLaplacian_apply]
  simp only [Fin.sum_univ_three, h2, coordPartialDeriv_comp_two (hg x hx), Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero]
  ring

private lemma sphereLaplacian_coord_mul_comp_two {W : Set Vec3} (hW : IsOpen W)
    {α : Fin 3} (hα : α ≠ 2) {g g' g'' : ℝ → ℝ}
    (hg : ∀ y ∈ W, HasDerivAt g (g' (y 2)) (y 2))
    (hg' : ∀ y ∈ W, HasDerivAt g' (g'' (y 2)) (y 2)) {x : Vec3} (hx : x ∈ W) :
    sphereLaplacian (fun y : Vec3 ↦ y α * g (y 2)) x =
      x α * ((1 - x 2 ^ 2) * g'' (x 2) - 4 * x 2 * g' (x 2) - 2 * g (x 2)) := by
  have hdiff : ∀ (h h' : ℝ → ℝ) (y : Vec3), HasDerivAt h (h' (y 2)) (y 2) →
      DifferentiableAt ℝ (fun u : Vec3 ↦ h (u 2)) y := fun h h' y hh ↦
    show DifferentiableAt ℝ (h ∘ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y from
      (hh.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
        ).differentiableAt
  have h1_at : ∀ y ∈ W, ∀ j : Fin 3,
      coordPartialDeriv j (fun u : Vec3 ↦ u α * g (u 2)) y =
        (if j = α then g (y 2) else 0) + (if j = 2 then y α * g' (y 2) else 0) := fun y hy j ↦ by
    rw [coordPartialDeriv_mul_eq j (differentiableAt_coord α y) (hdiff g g' y (hg y hy)),
      coordPartialDeriv_coord_eq, coordPartialDeriv_comp_two (hg y hy)]
    split_ifs <;> ring
  have h1 : ∀ j : Fin 3, coordPartialDeriv j (fun u : Vec3 ↦ u α * g (u 2)) =ᶠ[𝓝 x]
      fun y : Vec3 ↦ (if j = α then g (y 2) else 0) +
        (if j = 2 then y α * g' (y 2) else 0) := fun j ↦
    Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy ↦ h1_at y hy j
  have h2 : ∀ i j : Fin 3,
      coordPartialDeriv i (coordPartialDeriv j (fun u : Vec3 ↦ u α * g (u 2))) x =
        (if j = α then (if i = 2 then g' (x 2) else 0) else 0) +
        (if j = 2 then (if i = α then g' (x 2) else 0) +
          (if i = 2 then x α * g'' (x 2) else 0) else 0) := fun i j ↦ by
    rw [coordPartialDeriv_apply, (h1 j).fderiv_eq, ← coordPartialDeriv_apply]
    by_cases hjα : j = α
    · subst hjα; simp only [↓reduceIte, hα, add_zero]; exact coordPartialDeriv_comp_two (hg x hx) i
    · by_cases hj2 : j = 2
      · subst hj2; simp only [hjα, ↓reduceIte, zero_add]
        rw [coordPartialDeriv_mul_eq i (differentiableAt_coord α x) (hdiff g' g'' x (hg' x hx)),
          coordPartialDeriv_coord_eq, coordPartialDeriv_comp_two (hg' x hx)]
        split_ifs <;> ring
      · simp [hjα, hj2]
  rw [sphereLaplacian_apply]; simp only [Fin.sum_univ_three, h2, h1_at x hx]
  fin_cases α
  · simp only [Fin.isValue, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero]
    ring
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero]
    ring
  · exact absurd rfl hα

private lemma hasDerivAt_boostDenom (a s : ℝ) :
    HasDerivAt (fun t ↦ boostDenom a t) (Real.sinh a) s := by
  simpa [boostDenom_def] using ((hasDerivAt_id s).const_mul (Real.sinh a)).const_add (Real.cosh a)

private lemma hasDerivAt_inv_boostDenom (a s : ℝ) (hs : boostDenom a s ≠ 0) :
    HasDerivAt (fun t ↦ (boostDenom a t)⁻¹) (-Real.sinh a / boostDenom a s ^ 2) s := by
  simpa [div_eq_mul_inv] using (hasDerivAt_boostDenom a s).fun_inv hs

private lemma hasDerivAt_inv_boostDenom_deriv (a s : ℝ) (hs : boostDenom a s ≠ 0) :
    HasDerivAt (fun t ↦ -Real.sinh a / boostDenom a t ^ 2)
      (2 * Real.sinh a ^ 2 / boostDenom a s ^ 3) s := by
  have hsq : HasDerivAt (fun t ↦ boostDenom a t ^ 2) (2 * boostDenom a s * Real.sinh a) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_boostDenom a s).fun_pow 2
  convert (hasDerivAt_const s (-Real.sinh a)).fun_div hsq (pow_ne_zero 2 hs) using 1
  field_simp [hs]; ring

private lemma hasDerivAt_boostThird (a s : ℝ) (hs : boostDenom a s ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sinh a + Real.cosh a * t) / boostDenom a t)
      ((boostDenom a s)⁻¹ ^ 2) s := by
  have hN : HasDerivAt (fun t ↦ Real.sinh a + Real.cosh a * t) (Real.cosh a) s := by
    simpa using ((hasDerivAt_id s).const_mul (Real.cosh a)).const_add (Real.sinh a)
  convert hN.fun_div (hasDerivAt_boostDenom a s) hs using 1
  field_simp [hs]; simp only [boostDenom_def]; linear_combination -Real.cosh_sq_sub_sinh_sq a

private lemma hasDerivAt_boostThird_deriv (a s : ℝ) (hs : boostDenom a s ≠ 0) :
    HasDerivAt (fun t ↦ (boostDenom a t)⁻¹ ^ 2) (-2 * Real.sinh a / boostDenom a s ^ 3) s := by
  convert (hasDerivAt_inv_boostDenom a s hs).fun_pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hs]

private lemma sphereGrad_conformalBoost_eq_boostRep (a : ℝ) (α : Fin 3) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1)
    (hcd : ContDiffOn ℝ (⊤ : ℕ∞) (conformalBoost a) ({(0 : Vec3)}ᶜ : Set Vec3)) :
    sphereGrad (fun y ↦ conformalBoost a y α) z = sphereGrad (fun y ↦ boostRep a y α) z :=
  sphereGrad_eq_of_eq_on_sphere ((isOpen_boostOpen a).inter isClosed_singleton.isOpen_compl)
    (Set.subset_inter (sphere_subset_boostOpen a) sphere_subset_compl_zero)
    (((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (hcd.of_le (by simp))
      (Set.mapsTo_univ _ _)).mono Set.inter_subset_right)
    (((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp
      ((contDiffOn_boostRep a).of_le (by simp)) (Set.mapsTo_univ _ _)).mono Set.inter_subset_left)
    (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (conformalBoost_eq_boostRep_on_sphere a hy)) hz

private lemma sphereLaplacian_conformalBoost_eq_boostRep (a : ℝ) (α : Fin 3) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1)
    (hcd : ContDiffOn ℝ (⊤ : ℕ∞) (conformalBoost a) ({(0 : Vec3)}ᶜ : Set Vec3)) :
    sphereLaplacian (fun y ↦ conformalBoost a y α) z =
      sphereLaplacian (fun y ↦ boostRep a y α) z :=
  sphereLaplacian_eq_of_eq_on_sphere ((isOpen_boostOpen a).inter isClosed_singleton.isOpen_compl)
    (Set.subset_inter (sphere_subset_boostOpen a) sphere_subset_compl_zero)
    (((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp (hcd.of_le (by simp))
      (Set.mapsTo_univ _ _)).mono Set.inter_subset_right)
    (((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp
      ((contDiffOn_boostRep a).of_le (by simp)) (Set.mapsTo_univ _ _)).mono Set.inter_subset_left)
    (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (conformalBoost_eq_boostRep_on_sphere a hy)) hz

private lemma sphereGrad_boostRep_horiz (a : ℝ) {α : Fin 3} (hα : α ≠ 2) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) :
    sphereGrad (fun y ↦ boostRep a y α) z i =
      ((if i = α then 1 else 0) - z α * z i) / boostDenom a (z 2) -
        z α * Real.sinh a * ((if i = 2 then 1 else 0) - z 2 * z i) / boostDenom a (z 2) ^ 2 := by
  have hg := hasDerivAt_inv_boostDenom a (z 2) (ne_of_gt (boostDenom_pos_of_mem_sphere a hz))
  have hdiff : DifferentiableAt ℝ (fun y : Vec3 ↦ (boostDenom a (y 2))⁻¹) z :=
    show DifferentiableAt ℝ ((fun t ↦ (boostDenom a t)⁻¹) ∘
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) z from
      (hg.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
        ).differentiableAt
  have hfun : (fun y : Vec3 ↦ boostRep a y α) = fun y ↦ y α * (boostDenom a (y 2))⁻¹ := by
    funext y; fin_cases α
    · simp [boostRep, div_eq_mul_inv]
    · simp [boostRep, div_eq_mul_inv]
    · exact absurd rfl hα
  rw [hfun, sphereGrad_mul (differentiableAt_coord α z) hdiff i,
    sphereGrad_coord, sphereGrad_comp_two hg i]; ring

private lemma sphereGrad_boostRep_two (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) :
    sphereGrad (fun y ↦ boostRep a y 2) z i =
      ((if i = 2 then 1 else 0) - z 2 * z i) / boostDenom a (z 2) ^ 2 := by
  have hfun : (fun y : Vec3 ↦ boostRep a y 2) =
      fun y ↦ (Real.sinh a + Real.cosh a * y 2) / boostDenom a (y 2) := rfl
  rw [hfun, sphereGrad_comp_two
    (hasDerivAt_boostThird a (z 2) (ne_of_gt (boostDenom_pos_of_mem_sphere a hz))) i]; ring

private lemma sphereLaplacian_boostRep (a : ℝ) (α : Fin 3) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereLaplacian (fun y ↦ boostRep a y α) z =
      -(2 / boostDenom a (z 2) ^ 2) * boostRep a z α := by
  have hzW : z ∈ boostOpen a := sphere_subset_boostOpen a hz
  have hDne : boostDenom a (z 2) ≠ 0 := ne_of_gt hzW
  by_cases hα : α = 2
  · subst hα
    have hfun : (fun y : Vec3 ↦ boostRep a y 2) =
        fun y ↦ (Real.sinh a + Real.cosh a * y 2) / boostDenom a (y 2) := rfl
    rw [hfun, sphereLaplacian_comp_two (isOpen_boostOpen a)
      (g := fun t ↦ (Real.sinh a + Real.cosh a * t) / boostDenom a t)
      (g' := fun t ↦ (boostDenom a t)⁻¹ ^ 2)
      (g'' := fun t ↦ -2 * Real.sinh a / boostDenom a t ^ 3)
      (fun y hy ↦ hasDerivAt_boostThird a (y 2) (ne_of_gt hy))
      (fun y hy ↦ hasDerivAt_boostThird_deriv a (y 2) (ne_of_gt hy)) hzW, boostRep_apply_two]
    field_simp [hDne]; simp only [boostDenom_def]; ring
  · have hfun : (fun y : Vec3 ↦ boostRep a y α) = fun y ↦ y α * (boostDenom a (y 2))⁻¹ := by
      funext y; fin_cases α
      · simp [boostRep, div_eq_mul_inv]
      · simp [boostRep, div_eq_mul_inv]
      · exact absurd rfl hα
    have hval : boostRep a z α = z α / boostDenom a (z 2) := by
      fin_cases α
      · simp [boostRep]
      · simp [boostRep]
      · exact absurd rfl hα
    rw [hfun, sphereLaplacian_coord_mul_comp_two (isOpen_boostOpen a) hα
      (g := fun t ↦ (boostDenom a t)⁻¹)
      (g' := fun t ↦ -Real.sinh a / boostDenom a t ^ 2)
      (g'' := fun t ↦ 2 * Real.sinh a ^ 2 / boostDenom a t ^ 3)
      (fun y hy ↦ hasDerivAt_inv_boostDenom a (y 2) (ne_of_gt hy))
      (fun y hy ↦ hasDerivAt_inv_boostDenom_deriv a (y 2) (ne_of_gt hy)) hzW, hval]
    field_simp [hDne]; simp only [boostDenom_def]
    linear_combination -2 * z α * Real.cosh_sq_sub_sinh_sq a

/-! ### Part (1): Smoothness, harmonicity, and exact $4\pi$ invariants of `conformalBoost` -/

/-- For every $a \in \mathbb{R}$, `conformalBoost a` is smooth on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem contDiffOn_conformalBoost (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (conformalBoost a) ({(0 : Vec3)}ᶜ : Set Vec3) := by
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ ‖x‖) ({(0 : Vec3)}ᶜ : Set Vec3) :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  have hxhat : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ (‖x‖)⁻¹ • x) ({(0 : Vec3)}ᶜ : Set Vec3) :=
    (hnorm.inv fun x hx ↦ norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  have hxhat_maps : Set.MapsTo (fun x : Vec3 ↦ (‖x‖)⁻¹ • x)
      ({(0 : Vec3)}ᶜ : Set Vec3) (boostOpen a) := fun x hx ↦ by
    refine boostDenom_pos a ?_
    have hle : |((‖x‖)⁻¹ • x) 2| ≤ ‖(‖x‖)⁻¹ • x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((‖x‖)⁻¹ • x) 2
    have h1 : ‖(‖x‖)⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    rwa [h1] at hle
  refine ((contDiffOn_boostRep a).comp hxhat hxhat_maps).congr fun x hx ↦ ?_
  simp [conformalBoost_of_ne_zero a hx, boostRep, boostDenom_def]

/-- For every $a \in \mathbb{R}$ and $z \in \mathbb{S}^2$, `conformalBoost a z` has unit norm. -/
theorem norm_conformalBoost_eq_one (a : ℝ) {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    ‖conformalBoost a z‖ = 1 := by
  have hDne : boostDenom a (z 2) ≠ 0 := ne_of_gt (boostDenom_pos_of_mem_sphere a hz)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, conformalBoost_apply_zero a hz,
    conformalBoost_apply_one a hz, conformalBoost_apply_two a hz]
  change (z 0 / boostDenom a (z 2)) ^ 2 + (z 1 / boostDenom a (z 2)) ^ 2 +
    ((Real.sinh a + Real.cosh a * z 2) / boostDenom a (z 2)) ^ 2 = 1
  field_simp [hDne]; simp only [boostDenom_def]
  linear_combination (mem_sphere_zero_one_three_iff z).mp hz +
    (z 2 ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq a

/-- Conformal gradient-density formula
$|\nabla_{\mathbb{S}^2} b_a(z)|^2 = 2 / (\cosh a + \sinh a\,z_2)^2$ on $\mathbb{S}^2$. -/
theorem sphereVecGradNormSq_conformalBoost (a : ℝ) {z : Vec3}
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereVecGradNormSq (conformalBoost a) z = 2 / (Real.cosh a + Real.sinh a * z 2) ^ 2 := by
  have hcd := contDiffOn_conformalBoost a
  have hDne : boostDenom a (z 2) ≠ 0 := ne_of_gt (boostDenom_pos_of_mem_sphere a hz)
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  have hcs := Real.cosh_sq_sub_sinh_sq a
  have hg : ∀ (α i : Fin 3), sphereGrad (fun y ↦ conformalBoost a y α) z i =
      sphereGrad (fun y ↦ boostRep a y α) z i := fun α i ↦
    congrArg (fun v : Vec3 ↦ v i) (sphereGrad_conformalBoost_eq_boostRep a α hz hcd)
  rw [sphereVecGradNormSq_apply]
  simp only [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    sphereVecGrad_apply, hg, sphereGrad_boostRep_horiz a (by decide : (0 : Fin 3) ≠ 2) hz,
    sphereGrad_boostRep_horiz a (by decide : (1 : Fin 3) ≠ 2) hz, sphereGrad_boostRep_two a hz,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  change _ = 2 / boostDenom a (z 2) ^ 2
  field_simp [hDne]; simp only [boostDenom_def]; grind

/-- Vanishing of the spherical harmonic-map tension field $\tau_{\mathbb{S}^2}(b_a)(z) = 0$ on
$\mathbb{S}^2$. -/
theorem sphereTension_conformalBoost (a : ℝ) {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereTension (conformalBoost a) z = 0 := by
  have hcd := contDiffOn_conformalBoost a
  ext α
  rw [sphereTension_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereVecLaplacian_apply,
    sphereLaplacian_conformalBoost_eq_boostRep a α hz hcd, sphereLaplacian_boostRep a α hz,
    sphereVecGradNormSq_conformalBoost a hz, conformalBoost_eq_boostRep_on_sphere a hz,
    PiLp.zero_apply]
  change -(2 / boostDenom a (z 2) ^ 2) * boostRep a z α +
    2 / boostDenom a (z 2) ^ 2 * boostRep a z α = 0
  ring

/-- Every conformal Möbius boost `conformalBoost a` is a smooth spherical harmonic map. -/
theorem isSmoothSphereHarmonic_conformalBoost (a : ℝ) :
    IsSmoothSphereHarmonic (conformalBoost a) :=
  (isSmoothSphereHarmonic_def _).mpr
    ⟨contDiffOn_conformalBoost a, fun _ hz ↦ norm_conformalBoost_eq_one a hz,
      fun _ hz ↦ sphereTension_conformalBoost a hz⟩

/-- Every conformal Möbius boost `conformalBoost a` belongs to $H^1(\mathbb{S}^2; \mathbb{S}^2)$. -/
theorem memSphereMapH1_conformalBoost (a : ℝ) : MemSphereMapH1 (conformalBoost a) :=
  (isSmoothSphereHarmonic_conformalBoost a).memSphereMapH1

private lemma weakSphereGrad_ae_eq_conformalBoost (a : ℝ) :
    ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      ∀ i : Fin 3, weakSphereGrad (conformalBoost a) i z.1 =
        sphereVecGrad i (conformalBoost a) z.1 :=
  ae_all_iff.mpr fun i ↦
    weakSphereGrad_ae_eq_sphereVecGrad isClosed_singleton.isOpen_compl sphere_subset_compl_zero
      ((contDiffOn_conformalBoost a).of_le (by simp)) i

/-- Every conformal Möbius boost `conformalBoost a` has vanishing anti-holomorphic energy
$E_{\bar{\partial}}(b_a) = 0$. -/
theorem sphereAntiHolEnergy_conformalBoost (a : ℝ) :
    sphereAntiHolEnergy (conformalBoost a) = 0 := by
  have hcd := contDiffOn_conformalBoost a
  rw [sphereAntiHolEnergy_def, integral_congr_ae ((weakSphereGrad_ae_eq_conformalBoost a).mono
    fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ ?_), integral_zero, mul_zero]
  have hDne : boostDenom a (z.1 2) ≠ 0 := ne_of_gt (boostDenom_pos_of_mem_sphere a z.2)
  have hnorm := (mem_sphere_zero_one_three_iff z.1).mp z.2
  have hcs := Real.cosh_sq_sub_sinh_sq a
  have hg : ∀ (α j : Fin 3), sphereGrad (fun y ↦ conformalBoost a y α) z.1 j =
      sphereGrad (fun y ↦ boostRep a y α) z.1 j := fun α j ↦
    congrArg (fun v : Vec3 ↦ v j) (sphereGrad_conformalBoost_eq_boostRep a α z.2 hcd)
  rw [show weakSphereGrad (conformalBoost a) i z.1 +
      crossProd3 (conformalBoost a z.1) (sphereAngDeriv (conformalBoost a) i z.1) = 0 by
    ext α
    fin_cases i <;> fin_cases α <;>
      (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        sphereAngDeriv_zero, sphereAngDeriv_one, sphereAngDeriv_two,
        crossProd3_apply_zero, crossProd3_apply_one, crossProd3_apply_two, hz,
        conformalBoost_apply_zero a z.2, conformalBoost_apply_one a z.2,
        conformalBoost_apply_two a z.2, sphereVecGrad_apply, hg,
        sphereGrad_boostRep_horiz a (by decide : (0 : Fin 3) ≠ 2) z.2,
        sphereGrad_boostRep_horiz a (by decide : (1 : Fin 3) ≠ 2) z.2,
        sphereGrad_boostRep_two a z.2, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ↓reduceIte, Fin.reduceEq, ← boostDenom_def]
       field_simp [hDne]; simp only [boostDenom_def]; grind),
    norm_zero, zero_pow two_ne_zero]

/-- Every conformal Möbius boost `conformalBoost a` has exact Dirichlet energy $E(b_a) = 4\pi$. -/
theorem sphereDirichletEnergy_conformalBoost (a : ℝ) :
    sphereDirichletEnergy (conformalBoost a) = 4 * Real.pi := by
  let F : ℝ → Metric.sphere (0 : Vec3) 1 → ℝ := fun t z ↦ (boostDenom t (z.1 2))⁻¹ ^ 2
  let F' : ℝ → Metric.sphere (0 : Vec3) 1 → ℝ :=
    fun t z ↦ -2 * (Real.sinh t + Real.cosh t * z.1 2) / boostDenom t (z.1 2) ^ 3
  have hE : ∀ t : ℝ, sphereDirichletEnergy (conformalBoost t) =
      ∫ z : Metric.sphere (0 : Vec3) 1, F t z ∂sphereMeasure2 := fun t ↦ by
    rw [sphereDirichletEnergy_def, ← integral_const_mul]
    refine integral_congr_ae ((weakSphereGrad_ae_eq_conformalBoost t).mono fun z hz ↦ ?_)
    dsimp only [F]
    simp_rw [hz, ← sphereVecGradNormSq_apply, sphereVecGradNormSq_conformalBoost t z.2]
    change (1 / 2 : ℝ) * (2 / boostDenom t (z.1 2) ^ 2) = (boostDenom t (z.1 2))⁻¹ ^ 2; ring
  have hcont_z2 : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 ↦ p.2.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hcont_D : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 ↦ boostDenom p.1 (p.2.1 2)) :=
    (Real.continuous_cosh.comp continuous_fst).add
      ((Real.continuous_sinh.comp continuous_fst).mul hcont_z2)
  have hcont_F : ∀ t : ℝ, Continuous (F t) := fun t ↦
    ((hcont_D.comp (continuous_const.prodMk continuous_id)).inv₀
      fun z ↦ ne_of_gt (boostDenom_pos_of_mem_sphere t z.2)).pow 2
  have hcont_F' : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 ↦ F' p.1 p.2) :=
    (continuous_const.mul ((Real.continuous_sinh.comp continuous_fst).add
      ((Real.continuous_cosh.comp continuous_fst).mul hcont_z2))).div
      (hcont_D.pow 3) fun p ↦ pow_ne_zero 3 (ne_of_gt (boostDenom_pos_of_mem_sphere p.1 p.2.2))
  have hderiv : ∀ t₀ : ℝ, HasDerivAt
      (fun t ↦ ∫ z : Metric.sphere (0 : Vec3) 1, F t z ∂sphereMeasure2) 0 t₀ := fun t₀ ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
      |>.exists_bound_of_continuousOn hcont_F'.continuousOn
    have hbd : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
        ∀ t ∈ Metric.closedBall t₀ 1, ‖F' t z‖ ≤ B := .of_forall fun z t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      exact hB (t, z) ⟨⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩,
        Set.mem_univ z⟩
    have hpt : ∀ (z : Metric.sphere (0 : Vec3) 1) (t : ℝ), HasDerivAt (fun u ↦ F u z) (F' t z) t :=
      fun z t ↦ by
        have hDne : boostDenom t (z.1 2) ≠ 0 := ne_of_gt (boostDenom_pos_of_mem_sphere t z.2)
        have hD : HasDerivAt (fun u ↦ boostDenom u (z.1 2))
            (Real.sinh t + Real.cosh t * z.1 2) t :=
          (Real.hasDerivAt_cosh t).fun_add ((Real.hasDerivAt_sinh t).mul_const (z.1 2))
        convert (hD.fun_inv hDne).fun_pow 2 using 1
        dsimp only [F']; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hDne]
    have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds t₀ zero_lt_one)
      (.of_forall fun t ↦ (hcont_F t).aestronglyMeasurable)
      ((hcont_F t₀).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hcont_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      hbd (integrable_const B) (.of_forall fun z t _ ↦ hpt z t)).2
    have hzero : (∫ z : Metric.sphere (0 : Vec3) 1, F' t₀ z ∂sphereMeasure2) = 0 := by
      have hcd := contDiffOn_conformalBoost t₀
      have hcd2 : ContDiffOn ℝ 2 (fun y : Vec3 ↦ conformalBoost t₀ y 2)
          ({(0 : Vec3)}ᶜ : Set Vec3) :=
        (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.contDiffOn.comp (hcd.of_le (by simp))
          (Set.mapsTo_univ _ _)
      have hgreen := integral_sum_sphereGrad_mul_eq_neg_laplacian isClosed_singleton.isOpen_compl
        sphere_subset_compl_zero hcd2 (contDiffOn_const (c := (1 : ℝ)))
      simp only [sphereGrad_const, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero,
        mul_one, zero_eq_neg] at hgreen
      rw [← hgreen]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [sphereLaplacian_conformalBoost_eq_boostRep t₀ 2 z.2 hcd,
        sphereLaplacian_boostRep t₀ 2 z.2, boostRep_apply_two]
      dsimp only [F']
      field_simp [ne_of_gt (boostDenom_pos_of_mem_sphere t₀ z.2)]
    rwa [hzero] at hI
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) a 0
  rw [hE a, hconst]
  have hF0 : ∀ z : Metric.sphere (0 : Vec3) 1, F 0 z = 1 := fun z ↦ by simp [F, boostDenom_def]
  simp_rw [hF0]; rw [integral_sphereMeasure2_const, mul_one]

/-- Every conformal Möbius boost `conformalBoost a` has holomorphic energy
$E_\partial(b_a) = 4\pi$. -/
theorem sphereHolEnergy_conformalBoost (a : ℝ) : sphereHolEnergy (conformalBoost a) = 4 * Real.pi :=
  by linarith [sphereDirichletEnergy_eq_hol_add_antiHol (memSphereMapH1_conformalBoost a),
    sphereDirichletEnergy_conformalBoost a, sphereAntiHolEnergy_conformalBoost a]

/-- Every conformal Möbius boost `conformalBoost a` has Jacobian integral
$\mathcal{J}_{\mathbb{S}^2}(b_a) = 4\pi$. -/
theorem sphereJacobianIntegral_conformalBoost (a : ℝ) :
    sphereJacobianIntegral (conformalBoost a) = 4 * Real.pi := by
  rw [sphereJacobianIntegral_eq_hol_sub_antiHol (memSphereMapH1_conformalBoost a),
    sphereHolEnergy_conformalBoost a, sphereAntiHolEnergy_conformalBoost a, sub_zero]

/-! ### Part (2): Strong $L^2(\mathbb{S}^2)$ and weak $H^1(\mathbb{S}^2)$ bubble concentration -/

/-- Strong $L^2(\mathbb{S}^2)$ bubble concentration $\|b_a - e_3\|_{L^2(\mathbb{S}^2)}^2 \to 0$ as
$a \to +\infty$. -/
theorem tendsto_L2_conformalBoost_northPole :
    Tendsto (fun a ↦ sphereL2NormSq (fun x ↦ conformalBoost a x - northPole)) atTop (𝓝 0) := by
  simp_rw [sphereL2NormSq_apply]
  have hmeas : ∀ a : ℝ, AEStronglyMeasurable
      (fun z : Metric.sphere (0 : Vec3) 1 ↦ ‖conformalBoost a z.1 - northPole‖ ^ 2)
      sphereMeasure2 := fun a ↦
    ((((contDiffOn_conformalBoost a).continuousOn.comp_continuous continuous_subtype_val
      fun z ↦ sphere_subset_compl_zero z.2).sub continuous_const).norm.pow 2).aestronglyMeasurable
  have hbound : ∀ a : ℝ, ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      ‖‖conformalBoost a z.1 - northPole‖ ^ 2‖ ≤ (4 : ℝ) := fun a ↦ .of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖conformalBoost a z.1 - northPole‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq
        (by rw [norm_conformalBoost_eq_one a z.2, norm_northPole]; norm_num)
    nlinarith [norm_nonneg (conformalBoost a z.1 - northPole)]
  have hpt : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      Tendsto (fun a : ℝ ↦ ‖conformalBoost a z.1 - northPole‖ ^ 2) atTop (𝓝 0) := by
    let sp : Metric.sphere (0 : Vec3) 1 := ⟨-northPole, by simp⟩
    have hne : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2, z ≠ sp := by
      rw [ae_iff (μ := sphereMeasure2)]
      simpa [Set.ofPred_eq_eq_singleton] using sphereMeasure2_singleton sp
    filter_upwards [hne] with z hz
    have hnorm := (mem_sphere_zero_one_three_iff z.1).mp z.2
    have hz2_le : z.1 2 ≤ 1 := by nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]
    have hz2_gt : -1 < z.1 2 := by
      refine lt_of_le_of_ne (by nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]) fun h ↦
        hz (Subtype.ext ?_)
      have h0 : z.1 0 = 0 := by nlinarith [sq_nonneg (z.1 1)]
      have h1 : z.1 1 = 0 := by nlinarith [sq_nonneg (z.1 0)]
      ext i; fin_cases i <;> simp [sp, h0, h1, ← h]
    have h1p : 0 < 1 + z.1 2 := by linarith
    have h1m : 0 ≤ 1 - z.1 2 := by linarith
    have hup : Tendsto (fun a : ℝ ↦ 4 * (1 - z.1 2) / (1 + z.1 2) * Real.exp (-2 * a))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun a : ℝ ↦ Real.exp (-2 * a)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      simpa using hexp.const_mul (4 * (1 - z.1 2) / (1 + z.1 2))
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun a ↦ ?_) hup
    have hinner : ⟪conformalBoost a z.1, northPole⟫ = conformalBoost a z.1 2 := by
      rw [PiLp.inner_apply]; simp
    have hsq : ‖conformalBoost a z.1 - northPole‖ ^ 2 = 2 * (1 - conformalBoost a z.1 2) := by
      rw [norm_sub_sq_real, norm_conformalBoost_eq_one a z.2, norm_northPole, hinner]; ring
    rw [hsq, conformalBoost_apply_two a z.2]
    have hnum : 2 * (1 - (Real.sinh a + Real.cosh a * z.1 2) /
          (Real.cosh a + Real.sinh a * z.1 2)) =
        4 * Real.exp (-a) * (1 - z.1 2) /
          (Real.exp a * (1 + z.1 2) + Real.exp (-a) * (1 - z.1 2)) := by
      have hden_ne : Real.cosh a + Real.sinh a * z.1 2 ≠ 0 :=
        ne_of_gt (boostDenom_pos_of_mem_sphere a z.2)
      have hexp_ne : Real.exp a * (1 + z.1 2) + Real.exp (-a) * (1 - z.1 2) ≠ 0 := by positivity
      field_simp [hden_ne, hexp_ne]; simp only [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hnum]
    calc 4 * Real.exp (-a) * (1 - z.1 2) /
          (Real.exp a * (1 + z.1 2) + Real.exp (-a) * (1 - z.1 2))
        ≤ 4 * Real.exp (-a) * (1 - z.1 2) / (Real.exp a * (1 + z.1 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) h1m) (by positivity)
            (le_add_of_nonneg_right (by positivity))
      _ = 4 * (1 - z.1 2) / (1 + z.1 2) * Real.exp (-2 * a) := by
          rw [show (-2 : ℝ) * a = -a + -a by ring, Real.exp_add, Real.exp_neg]
          field_simp [h1p.ne', (Real.exp_pos a).ne']
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ))
    (.of_forall hmeas) (.of_forall hbound) (integrable_const 4) hpt

/-- Weak $H^1(\mathbb{S}^2)$ bubble concentration $b_a \rightharpoonup e_3$ as $a \to +\infty$. -/
theorem tendstoWeakSphereH1_conformalBoost_northPole :
    TendstoWeakSphereH1 conformalBoost (fun _ ↦ northPole) atTop :=
  tendstoWeakSphereH1_of_bounded_energy_and_L2 (M := 4 * Real.pi)
    (.of_forall fun a ↦ ((memSphereMapH1_def _).mp (memSphereMapH1_conformalBoost a)).1)
    ((memSphereMapH1_def _).mp isSmoothSphereHarmonic_const_northPole.memSphereMapH1).1
    (.of_forall fun a ↦ (sphereDirichletEnergy_conformalBoost a).le)
    tendsto_L2_conformalBoost_northPole

end PaperLib.EricksenLeslie
