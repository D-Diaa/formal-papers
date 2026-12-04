module

public import PaperLib.Analysis.RotationalWaterWaves.HeightProblem

import PaperLib.Analysis.RotationalWaterWaves.DubreilJacotin
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Linearized Elliptic Maximum Principles and Hopf Lemmas on the Unit Strip

This module bridges the curried unit-strip Dubreil–Jacotin height formulation on
$\overline{S} = \mathbb{R} \times [0, 1]$ (`WaterWave.IsDubreilJacotinHeightSolution`) to the
non-divergence elliptic maximum principles and Hopf boundary-point lemmas in
`TauCeti.Analysis.PDE.MaximumPrinciple`.

## Main declarations

- `WaterWave.dubreilJacotinOp_sub_eq_linear`: exact algebraic linearization of
  $\mathcal{N}_{\mathrm{DJ}}(u_1) - \mathcal{N}_{\mathrm{DJ}}(u_2)$ with zero zeroth-order term.
- `WaterWave.top_bernoulli_sub_eq`: exact oblique boundary difference identity along $p = 1$.
- `WaterWave.stripDerivQP_eq_zero_of_top_bernoulli_of_stripDerivQ_eq_zero`: horizontal
  differentiation of the free-surface Bernoulli condition at a critical point $h_q(q, 1) = 0$.
- `WaterWave.strip_local_min_second_deriv`: first- and second-order optimality conditions at an
  interior local minimum on the open unit strip $S$.
- `WaterWave.stripDeriv_sub`: linearity of first and second strip derivatives under subtraction.
- `WaterWave.djDiff_strong_min_openStrip`, `WaterWave.djDiff_strong_min_halfStrip`: strong minimum
  principles for differences of Dubreil–Jacotin height solutions on $S$ and on
  $(\lambda, \infty) \times (0, 1)$.
- `WaterWave.djDiff_hopf_top`, `WaterWave.djDiff_hopf_bot`, `WaterWave.djDiff_hopf_left`: Hopf
  boundary-point lemmas on the top ($p = 1$), bottom ($p = 0$), and vertical ($q = \lambda$)
  boundaries.
- `WaterWave.exists_djDiff_rect_comparison`: weak maximum principle on compact rectangles inside
  $\overline{S}$ for comparing a $C^2$ subsolution barrier against $u_1 - u_2$.
-/

@[expose] public section

namespace WaterWave

open Filter Matrix Metric Set
open scoped Topology

/-! ### Exact algebraic linearization and boundary calculus -/

section AlgebraicLinearization

/-- Exact algebraic linearization of the difference of two Dubreil–Jacotin height operators:
for $p_1 \ne 0$ and $p_2 \ne 0$, $\mathcal{N}(u_1) - \mathcal{N}(u_2)$ equals a linear second-order
operator with principal matrix `djMatrix (u₁_q) (u₁_p)`, bounded first-order drift, and zero
zeroth-order term acting on $w = u_1 - u_2$. -/
theorem dubreilJacotinOp_sub_eq_linear {ω : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    {q p : ℝ} (hp₁ : stripDerivP u₁ q p ≠ 0) (hp₂ : stripDerivP u₂ q p ≠ 0) :
    dubreilJacotinOp ω u₁ q p - dubreilJacotinOp ω u₂ q p =
      (stripDerivQQ u₁ q p - stripDerivQQ u₂ q p) -
        2 * (stripDerivQ u₁ q p / stripDerivP u₁ q p) *
          (stripDerivQP u₁ q p - stripDerivQP u₂ q p) +
        (1 + (stripDerivQ u₁ q p) ^ 2) / (stripDerivP u₁ q p) ^ 2 *
          (stripDerivPP u₁ q p - stripDerivPP u₂ q p) +
        ((stripDerivQ u₁ q p + stripDerivQ u₂ q p) / (stripDerivP u₁ q p) ^ 2 *
            stripDerivPP u₂ q p -
          2 / stripDerivP u₁ q p * stripDerivQP u₂ q p) *
          (stripDerivQ u₁ q p - stripDerivQ u₂ q p) +
        (-((1 + (stripDerivQ u₂ q p) ^ 2) * (stripDerivP u₁ q p + stripDerivP u₂ q p)) /
            ((stripDerivP u₁ q p) ^ 2 * (stripDerivP u₂ q p) ^ 2) * stripDerivPP u₂ q p +
          2 * stripDerivQ u₂ q p / (stripDerivP u₁ q p * stripDerivP u₂ q p) *
            stripDerivQP u₂ q p - ω p) *
          (stripDerivP u₁ q p - stripDerivP u₂ q p) := by
  simp only [dubreilJacotinOp_apply]
  field_simp [hp₁, hp₂]
  ring

/-- Exact oblique boundary difference identity along $p = 1$ for two Dubreil–Jacotin solutions
with the same Bernoulli constant $r$. -/
theorem top_bernoulli_sub_eq {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : IsDubreilJacotinHeightSolution γ ω r u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r u₂) (q : ℝ) :
    (u₁ q 1 - u₂ q 1) +
      (stripDerivQ u₁ q 1 + stripDerivQ u₂ q 1) / (2 * (stripDerivP u₁ q 1) ^ 2) *
        (stripDerivQ u₁ q 1 - stripDerivQ u₂ q 1) -
      (1 + (stripDerivQ u₂ q 1) ^ 2) * (stripDerivP u₁ q 1 + stripDerivP u₂ q 1) /
        (2 * (stripDerivP u₁ q 1) ^ 2 * (stripDerivP u₂ q 1) ^ 2) *
        (stripDerivP u₁ q 1 - stripDerivP u₂ q 1) = 0 := by
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hne₁ : stripDerivP u₁ q 1 ≠ 0 := hu₁.stripDerivP_ne_zero hp1
  have hne₂ : stripDerivP u₂ q 1 ≠ 0 := hu₂.stripDerivP_ne_zero hp1
  have hsub : ((1 + (stripDerivQ u₁ q 1) ^ 2) / (2 * (stripDerivP u₁ q 1) ^ 2) + u₁ q 1) -
      ((1 + (stripDerivQ u₂ q 1) ^ 2) / (2 * (stripDerivP u₂ q 1) ^ 2) + u₂ q 1) = 0 := by
    rw [hu₁.top_bernoulli q, hu₂.top_bernoulli q, sub_self]
  rw [← hsub]
  field_simp [hne₁, hne₂]
  ring

/-- Differentiating the top Bernoulli condition along $p = 1$ shows that whenever $h_q(q, 1) = 0$,
the mixed partial derivative $h_{qp}(q, 1)$ also vanishes. -/
theorem stripDerivQP_eq_zero_of_top_bernoulli_of_stripDerivQ_eq_zero {γ : ℝ} {ω : ℝ → ℝ}
    {r : ℝ} {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) {q : ℝ}
    (hq0 : stripDerivQ h q 1 = 0) : stripDerivQP h q 1 = 0 := by
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hcd := hh.memStripC2Holder.contDiffOn
  have hcd1 := hcd.of_le one_le_two
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  have hdh : HasDerivAt (fun q' ↦ h q' 1) (stripDerivQ h q 1) q := by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hcd1 (q := q) hp1
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hcd1 hp1] at hd
  have hdQ : HasDerivAt (fun q' ↦ stripDerivQ h q' 1) (stripDerivQQ h q 1) q := by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := q) hp1
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp1] at hd
  have hdP : HasDerivAt (fun q' ↦ stripDerivP h q' 1) (stripDerivQP h q 1) q := by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) hp1
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp1] at hd
  have hne : stripDerivP h q 1 ≠ 0 := hh.stripDerivP_ne_zero hp1
  have hden_ne : 2 * (stripDerivP h q 1) ^ 2 ≠ 0 := by positivity
  have hd_num : HasDerivAt (fun q' ↦ 1 + (stripDerivQ h q' 1) ^ 2)
      (2 * stripDerivQ h q 1 * stripDerivQQ h q 1) q :=
    ((hdQ.pow 2).const_add 1).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun q' ↦ 2 * (stripDerivP h q' 1) ^ 2)
      (4 * stripDerivP h q 1 * stripDerivQP h q 1) q :=
    ((hdP.pow 2).const_mul 2).congr_deriv (by ring)
  have hd_full : HasDerivAt
      (fun q' ↦ (1 + (stripDerivQ h q' 1) ^ 2) / (2 * (stripDerivP h q' 1) ^ 2) + h q' 1)
      (((2 * stripDerivQ h q 1 * stripDerivQQ h q 1) * (2 * (stripDerivP h q 1) ^ 2) -
        (1 + (stripDerivQ h q 1) ^ 2) * (4 * stripDerivP h q 1 * stripDerivQP h q 1)) /
          (2 * (stripDerivP h q 1) ^ 2) ^ 2 + stripDerivQ h q 1) q :=
    (HasDerivAt.div hd_num hd_den hden_ne).add hdh
  have hconst : (fun q' ↦ (1 + (stripDerivQ h q' 1) ^ 2) / (2 * (stripDerivP h q' 1) ^ 2) +
      h q' 1) = fun _ ↦ r := funext hh.top_bernoulli
  have hd_zero : HasDerivAt
      (fun q' ↦ (1 + (stripDerivQ h q' 1) ^ 2) / (2 * (stripDerivP h q' 1) ^ 2) + h q' 1)
      0 q := by
    rw [hconst]; exact hasDerivAt_const q r
  have heq := hd_full.unique hd_zero
  rw [hq0] at heq
  have hsimp : -(4 * stripDerivP h q 1 * stripDerivQP h q 1) / (2 * (stripDerivP h q 1) ^ 2) ^ 2 =
      0 := by
    simpa using heq
  have hmul : 4 * stripDerivP h q 1 * stripDerivQP h q 1 = 0 := by
    have := (div_eq_zero_iff.mp hsimp).resolve_right (pow_ne_zero 2 hden_ne)
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hne)

end AlgebraicLinearization

/-! ### Private Euclidean-space bridge and `TauCeti` operator identities -/

section EuclideanBridge

private noncomputable def euclidToProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2)))
    (LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp })
    (fun x ↦ by ext i; fin_cases i <;> simp)
    (fun p ↦ by simp)

private lemma euclidToProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclidToProd x = (x 0, x 1) := rfl

private lemma euclidToProd_symm_zero (q p : ℝ) : (euclidToProd.symm (q, p)) 0 = q := rfl

private lemma euclidToProd_symm_one (q p : ℝ) : (euclidToProd.symm (q, p)) 1 = p := rfl

private def liftStrip (u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u (x 0) (x 1)

private lemma contDiffAt_liftStrip {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 (liftStrip u) x := by
  have hopen : openUnitStrip ∈ 𝓝 (euclidToProd x) :=
    isOpen_openUnitStrip.mem_nhds ⟨mem_univ (x 0), hx⟩
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (euclidToProd x) :=
    hu.contDiffAt (Filter.mem_of_superset hopen openUnitStrip_subset_closedUnitStrip)
  exact hu_at.comp x euclidToProd.contDiff.contDiffAt

private lemma continuousOn_liftStrip {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) closedUnitStrip) :
    ContinuousOn (liftStrip u) {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Icc (0 : ℝ) 1} :=
  hu.comp euclidToProd.continuous.continuousOn fun _ hx ↦ ⟨mem_univ _, hx⟩

private lemma fderiv_liftStrip_eq {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (liftStrip u) x =
      (fderivWithin ℝ (Function.uncurry u) closedUnitStrip (x 0, x 1)).comp
        (euclidToProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
  have hopen : openUnitStrip ∈ 𝓝 (euclidToProd x) :=
    isOpen_openUnitStrip.mem_nhds ⟨mem_univ (x 0), hx⟩
  have hnhds : closedUnitStrip ∈ 𝓝 (euclidToProd x) :=
    Filter.mem_of_superset hopen openUnitStrip_subset_closedUnitStrip
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (euclidToProd x) :=
    (hu.contDiffAt hnhds).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (liftStrip u)
      ((fderiv ℝ (Function.uncurry u) (euclidToProd x)).comp
        (euclidToProd : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) x :=
    hu_diff.hasFDerivAt.comp x euclidToProd.hasFDerivAt
  rw [hcomp.fderiv, ← fderivWithin_of_mem_nhds hnhds, euclidToProd_apply]

private lemma fderiv_liftStrip_apply {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (liftStrip u) x v =
      v 0 * stripDerivQ u (x 0) (x 1) + v 1 * stripDerivP u (x 0) (x 1) := by
  have hp : x 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  rw [fderiv_liftStrip_eq hu hx, ContinuousLinearMap.comp_apply]
  change (fderivWithin ℝ (Function.uncurry u) closedUnitStrip (x 0, x 1)) (v 0, v 1) = _
  have hdecomp : (v 0, v 1) = v 0 • ((1 : ℝ), (0 : ℝ)) + v 1 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    stripDerivQ_eq_fderivWithin_of_contDiffOn_one hu hp,
    stripDerivP_eq_fderivWithin_of_contDiffOn_one hu hp]

private lemma fderiv_fderiv_liftStrip_entries {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (fderiv ℝ (liftStrip u)) x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = stripDerivQQ u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (liftStrip u)) x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) = stripDerivQP u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (liftStrip u)) x (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1) = stripDerivQP u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (liftStrip u)) x (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) = stripDerivPP u (x 0) (x 1) := by
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he1_0 : e1 0 = 0 := by simp [e1]
  have he1_1 : e1 1 = 1 := by simp [e1]
  have hu1 := hu.of_le one_le_two
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 1 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU_nhds : {y : EuclideanSpace ℝ (Fin 2) | y 1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x :=
    hU_open.mem_nhds hx
  have hcd_x : ContDiffAt ℝ 2 (liftStrip u) x := contDiffAt_liftStrip hu hx
  have hdf : HasFDerivAt (fderiv ℝ (liftStrip u)) (fderiv ℝ (fderiv ℝ (liftStrip u)) x) x :=
    ((hcd_x.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hQ_ev : liftStrip (stripDerivQ u) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (liftStrip u) y e0 :=
    Filter.mem_of_superset hU_nhds fun y hy ↦ by
      simp [liftStrip, fderiv_liftStrip_apply hu1 hy, he0_0, he0_1]
  have hP_ev : liftStrip (stripDerivP u) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (liftStrip u) y e1 :=
    Filter.mem_of_superset hU_nhds fun y hy ↦ by
      simp [liftStrip, fderiv_liftStrip_apply hu1 hy, he1_0, he1_1]
  have hdQ := ((ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp x hdf).congr_of_eventuallyEq
    hQ_ev
  have hdP := ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp x hdf).congr_of_eventuallyEq
    hP_ev
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hu
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hu
  have h00 : fderiv ℝ (fderiv ℝ (liftStrip u)) x e0 e0 = stripDerivQQ u (x 0) (x 1) := by
    have h1 := congrArg (fun L ↦ L e0) hdQ.fderiv
    have h2 := fderiv_liftStrip_apply hQ1 hx e0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [he0_0, he0_1, one_mul, zero_mul, add_zero] at h2
    rw [← h1, h2]; rfl
  have h01 : fderiv ℝ (fderiv ℝ (liftStrip u)) x e0 e1 = stripDerivQP u (x 0) (x 1) := by
    have h1 := congrArg (fun L ↦ L e0) hdP.fderiv
    have h2 := fderiv_liftStrip_apply hP1 hx e0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [he0_0, he0_1, one_mul, zero_mul, add_zero] at h2
    rw [← h1, h2]; rfl
  have h10 : fderiv ℝ (fderiv ℝ (liftStrip u)) x e1 e0 = stripDerivQP u (x 0) (x 1) := by
    rw [(hcd_x.isSymmSndFDerivAt (by simp)).eq e1 e0, h01]
  have h11 : fderiv ℝ (fderiv ℝ (liftStrip u)) x e1 e1 = stripDerivPP u (x 0) (x 1) := by
    have h1 := congrArg (fun L ↦ L e1) hdP.fderiv
    have h2 := fderiv_liftStrip_apply hP1 hx e1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [he1_0, he1_1, zero_mul, one_mul, zero_add] at h2
    rw [← h1, h2]; rfl
  exact ⟨h00, h01, h10, h11⟩

private lemma sum_djMatrix_mul_fderiv_fderiv_liftStrip {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) (r s : ℝ) :
    ∑ i, ∑ j, djMatrix r s i j *
        fderiv ℝ (fderiv ℝ (liftStrip u)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
      stripDerivQQ u (x 0) (x 1) - 2 * (r / s) * stripDerivQP u (x 0) (x 1) +
        (1 + r ^ 2) / s ^ 2 * stripDerivPP u (x 0) (x 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := fderiv_fderiv_liftStrip_entries hu hx
  simp only [Fin.sum_univ_two, djMatrix_zero_zero, djMatrix_zero_one, djMatrix_one_zero,
    djMatrix_one_one, h00, h01, h10, h11]
  ring

/-- First- and second-order optimality conditions at an interior local minimum of a
$C^2(\overline{S})$ function on the open unit strip, paired with any positive-definite
`djMatrix r s`. -/
theorem strip_local_min_second_deriv {z : ℝ → ℝ → ℝ}
    (hz : ContDiffOn ℝ 2 (Function.uncurry z) closedUnitStrip) {q₀ p₀ : ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hmin : ∃ δ > 0, ∀ q p : ℝ, |q - q₀| < δ → |p - p₀| < δ → z q₀ p₀ ≤ z q p)
    (r s : ℝ) :
    stripDerivQ z q₀ p₀ = 0 ∧ stripDerivP z q₀ p₀ = 0 ∧
      0 ≤ stripDerivQQ z q₀ p₀ - 2 * (r / s) * stripDerivQP z q₀ p₀ +
        (1 + r ^ 2) / s ^ 2 * stripDerivPP z q₀ p₀ := by
  set x₀ : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, p₀)
  have hx₀0 : x₀ 0 = q₀ := euclidToProd_symm_zero q₀ p₀
  have hx₀1 : x₀ 1 = p₀ := euclidToProd_symm_one q₀ p₀
  have hx₀ : x₀ 1 ∈ Ioo (0 : ℝ) 1 := hx₀1 ▸ hp₀
  have hcd_neg : ContDiffAt ℝ 2 (-liftStrip z) x₀ := (contDiffAt_liftStrip hz hx₀).neg
  have hmax : IsLocalMax (-liftStrip z) x₀ := by
    obtain ⟨δ, hδ, hle⟩ := hmin
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : |y 0 - q₀| < δ := by
      have hcoord : ‖(y - x₀) 0‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) 0
      simpa [hx₀0, Real.norm_eq_abs] using hcoord.trans_lt hy
    have h1 : |y 1 - p₀| < δ := by
      have hcoord : ‖(y - x₀) 1‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) 1
      simpa [hx₀1, Real.norm_eq_abs] using hcoord.trans_lt hy
    exact neg_le_neg (hle (y 0) (y 1) h0 h1)
  have hf0 : fderiv ℝ (liftStrip z) x₀ = 0 := by
    have := hmax.fderiv_eq_zero
    rw [fderiv_neg] at this
    exact neg_eq_zero.mp this
  have hQ0 : stripDerivQ z q₀ p₀ = 0 := by
    have h := congrArg (fun L ↦ L (EuclideanSpace.single 0 1)) hf0
    rw [fderiv_liftStrip_apply (hz.of_le one_le_two) hx₀] at h
    simpa [hx₀0, hx₀1] using h
  have hP0 : stripDerivP z q₀ p₀ = 0 := by
    have h := congrArg (fun L ↦ L (EuclideanSpace.single 1 1)) hf0
    rw [fderiv_liftStrip_apply (hz.of_le one_le_two) hx₀] at h
    simpa [hx₀0, hx₀1] using h
  have hnonpos := TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
    (toQuadraticForm_djMatrix_nonneg r s) hcd_neg hmax
  have hneg_sum : ∑ i, ∑ j, djMatrix r s i j *
      fderiv ℝ (fderiv ℝ (-liftStrip z)) x₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      -(∑ i, ∑ j, djMatrix r s i j *
        fderiv ℝ (fderiv ℝ (liftStrip z)) x₀ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := by
    have h := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg (djMatrix r s) (liftStrip z) x₀ 0
    simpa using h
  rw [hneg_sum, sum_djMatrix_mul_fderiv_fderiv_liftStrip hz hx₀ r s, hx₀0, hx₀1] at hnonpos
  exact ⟨hQ0, hP0, by linarith⟩

/-- Linearity of first and second unit-strip partial derivatives under subtraction for
$C^2(\overline{S})$ functions. -/
theorem stripDeriv_sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 2 (Function.uncurry u₁) closedUnitStrip)
    (hu₂ : ContDiffOn ℝ 2 (Function.uncurry u₂) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ (fun q' p' ↦ u₁ q' p' - u₂ q' p') q p =
        stripDerivQ u₁ q p - stripDerivQ u₂ q p ∧
      stripDerivP (fun q' p' ↦ u₁ q' p' - u₂ q' p') q p =
        stripDerivP u₁ q p - stripDerivP u₂ q p ∧
      stripDerivQQ (fun q' p' ↦ u₁ q' p' - u₂ q' p') q p =
        stripDerivQQ u₁ q p - stripDerivQQ u₂ q p ∧
      stripDerivQP (fun q' p' ↦ u₁ q' p' - u₂ q' p') q p =
        stripDerivQP u₁ q p - stripDerivQP u₂ q p ∧
      stripDerivPP (fun q' p' ↦ u₁ q' p' - u₂ q' p') q p =
        stripDerivPP u₁ q p - stripDerivPP u₂ q p := by
  have h1 : ∀ f₁ f₂ : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry f₁) closedUnitStrip →
      ContDiffOn ℝ 1 (Function.uncurry f₂) closedUnitStrip →
      ∀ q' p', p' ∈ Icc (0 : ℝ) 1 →
        stripDerivQ (fun x y ↦ f₁ x y - f₂ x y) q' p' =
          stripDerivQ f₁ q' p' - stripDerivQ f₂ q' p' ∧
        stripDerivP (fun x y ↦ f₁ x y - f₂ x y) q' p' =
          stripDerivP f₁ q' p' - stripDerivP f₂ q' p' := by
    intro f₁ f₂ hf₁ hf₂ q' p' hp'
    have hq₁ := hasDerivAt_stripDerivQ_of_contDiffOn_one hf₁ (q := q') hp'
    have hq₂ := hasDerivAt_stripDerivQ_of_contDiffOn_one hf₂ (q := q') hp'
    have hp₁ := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hf₁ (q := q') hp'
    have hp₂ := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hf₂ (q := q') hp'
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hf₁ hp'] at hq₁
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hf₂ hp'] at hq₂
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hf₁ hp'] at hp₁
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hf₂ hp'] at hp₂
    exact ⟨(hq₁.sub hq₂).deriv,
      (hp₁.sub hp₂).derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')⟩
  have hfirst := h1 u₁ u₂ (hu₁.of_le one_le_two) (hu₂.of_le one_le_two)
  have hQeq : (fun q' ↦ stripDerivQ (fun x y ↦ u₁ x y - u₂ x y) q' p) =
      fun q' ↦ stripDerivQ u₁ q' p - stripDerivQ u₂ q' p :=
    funext fun q' ↦ (hfirst q' p hp).1
  have hPeq_q : (fun q' ↦ stripDerivP (fun x y ↦ u₁ x y - u₂ x y) q' p) =
      fun q' ↦ stripDerivP u₁ q' p - stripDerivP u₂ q' p :=
    funext fun q' ↦ (hfirst q' p hp).2
  have hPeq_p : EqOn (fun p' ↦ stripDerivP (fun x y ↦ u₁ x y - u₂ x y) q p')
      (fun p' ↦ stripDerivP u₁ q p' - stripDerivP u₂ q p') (Icc (0 : ℝ) 1) :=
    fun p' hp' ↦ (hfirst q p' hp').2
  have hQ2 := h1 (stripDerivQ u₁) (stripDerivQ u₂)
    (contDiffOn_stripDerivQ_of_contDiffOn_two hu₁)
    (contDiffOn_stripDerivQ_of_contDiffOn_two hu₂) q p hp
  have hP2 := h1 (stripDerivP u₁) (stripDerivP u₂)
    (contDiffOn_stripDerivP_of_contDiffOn_two hu₁)
    (contDiffOn_stripDerivP_of_contDiffOn_two hu₂) q p hp
  refine ⟨(hfirst q p hp).1, (hfirst q p hp).2, ?_, ?_, ?_⟩
  · rw [stripDerivQQ_apply, hQeq]; exact hQ2.1
  · rw [stripDerivQP_apply, hPeq_q]; exact hP2.1
  · rw [stripDerivPP_apply, derivWithin_congr hPeq_p (hPeq_p hp)]; exact hP2.2

/-- Private package producing the linearized non-divergence operator `(a, b)` for `w = u₁ - u₂`
together with uniform global ellipticity, trace, and drift bounds across the open strip. -/
private theorem exists_djDiff_linear_operator {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂) :
    ∃ (a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (lam Λ β : ℝ),
      0 < lam ∧ 0 ≤ β ∧
      (∀ x, x 1 ∈ Ioo (0 : ℝ) 1 →
        a x = djMatrix (stripDerivQ u₁ (x 0) (x 1)) (stripDerivP u₁ (x 0) (x 1))) ∧
      (∀ x, x 1 ∈ Ioo (0 : ℝ) 1 →
        ∀ ξ : EuclideanSpace ℝ (Fin 2), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
      (∀ x, x 1 ∈ Ioo (0 : ℝ) 1 → (a x).trace ≤ Λ) ∧
      (∀ x, x 1 ∈ Ioo (0 : ℝ) 1 → ‖b x‖ ≤ β) ∧
      (∀ x, x 1 ∈ Ioo (0 : ℝ) 1 →
        ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (liftStrip fun q p ↦ u₁ q p - u₂ q p)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (liftStrip fun q p ↦ u₁ q p - u₂ q p) x (b x) = 0) := by
  obtain ⟨B₁, _, hB₁, _, hbdd₁, _⟩ := hu₁.memStripC2Holder.exists_common_bounds
  obtain ⟨B₂, _, hB₂, _, hbdd₂, _⟩ := hu₂.memStripC2Holder.exists_common_bounds
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := hu₁.exists_pos_le_stripDerivP
  obtain ⟨δ₂, hδ₂, hδ₂_le⟩ := hu₂.exists_pos_le_stripDerivP
  obtain ⟨Mω, hMω_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
  set B := max B₁ B₂
  set δ := min δ₁ δ₂
  have hB : 0 ≤ B := le_trans hB₁ (le_max_left _ _)
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set Mω' := max Mω 0
  have hMω' : 0 ≤ Mω' := le_max_right _ _
  let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ djMatrix (stripDerivQ u₁ (x 0) (x 1)) (stripDerivP u₁ (x 0) (x 1))
  let b₁ : ℝ → ℝ → ℝ := fun q p ↦
    (stripDerivQ u₁ q p + stripDerivQ u₂ q p) / (stripDerivP u₁ q p) ^ 2 *
        stripDerivPP u₂ q p -
      2 / stripDerivP u₁ q p * stripDerivQP u₂ q p
  let b₂ : ℝ → ℝ → ℝ := fun q p ↦
    -((1 + (stripDerivQ u₂ q p) ^ 2) * (stripDerivP u₁ q p + stripDerivP u₂ q p)) /
        ((stripDerivP u₁ q p) ^ 2 * (stripDerivP u₂ q p) ^ 2) * stripDerivPP u₂ q p +
      2 * stripDerivQ u₂ q p / (stripDerivP u₁ q p * stripDerivP u₂ q p) *
        stripDerivQP u₂ q p - ω p
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![b₁ (x 0) (x 1), b₂ (x 0) (x 1)]
  set β₁ := (2 * B) / δ ^ 2 * B + 2 / δ * B
  set β₂ := (1 + B ^ 2) * (2 * B) / δ ^ 4 * B + 2 * B / δ ^ 2 * B + Mω'
  refine ⟨a, b, djLowerEllipticity B B, 1 + (1 + B ^ 2) / δ ^ 2, β₁ + β₂,
    djLowerEllipticity_pos B B, by positivity, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx ξ
    have hz : (x 0, x 1) ∈ closedUnitStrip := ⟨mem_univ _, Ioo_subset_Icc_self hx⟩
    have h1 := hbdd₁ (x 0, x 1) hz
    exact djLowerEllipticity_mul_norm_sq_le_toQuadraticForm
      (h1.2.1.trans (le_max_left _ _))
      (hu₁.stripDerivP_ne_zero (Ioo_subset_Icc_self hx))
      (h1.2.2.1.trans (le_max_left _ _)) ξ
  · intro x hx
    have hz : (x 0, x 1) ∈ closedUnitStrip := ⟨mem_univ _, Ioo_subset_Icc_self hx⟩
    have h1 := hbdd₁ (x 0, x 1) hz
    have hQ : (stripDerivQ u₁ (x 0) (x 1)) ^ 2 ≤ B ^ 2 := by
      have h : |stripDerivQ u₁ (x 0) (x 1)| ≤ B := h1.2.1.trans (le_max_left B₁ B₂)
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
    have hP : δ ≤ stripDerivP u₁ (x 0) (x 1) :=
      (min_le_left _ _).trans (hδ₁_le (x 0, x 1) hz)
    have hP2 : δ ^ 2 ≤ (stripDerivP u₁ (x 0) (x 1)) ^ 2 := pow_le_pow_left₀ hδ.le hP 2
    rw [show (a x).trace = 1 + (1 + (stripDerivQ u₁ (x 0) (x 1)) ^ 2) /
      (stripDerivP u₁ (x 0) (x 1)) ^ 2 from trace_djMatrix_eq_add _ _]
    have hdiv : (1 + (stripDerivQ u₁ (x 0) (x 1)) ^ 2) / (stripDerivP u₁ (x 0) (x 1)) ^ 2 ≤
        (1 + B ^ 2) / δ ^ 2 :=
      div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hδ) hP2
    linarith
  · intro x hx
    have hp : x 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hz : (x 0, x 1) ∈ closedUnitStrip := ⟨mem_univ _, hp⟩
    have h1 := hbdd₁ (x 0, x 1) hz
    have h2 := hbdd₂ (x 0, x 1) hz
    have hq₁ : |stripDerivQ u₁ (x 0) (x 1)| ≤ B := h1.2.1.trans (le_max_left _ _)
    have hp₁B : |stripDerivP u₁ (x 0) (x 1)| ≤ B := h1.2.2.1.trans (le_max_left _ _)
    have hq₂ : |stripDerivQ u₂ (x 0) (x 1)| ≤ B := h2.2.1.trans (le_max_right _ _)
    have hp₂B : |stripDerivP u₂ (x 0) (x 1)| ≤ B := h2.2.2.1.trans (le_max_right _ _)
    have hqp₂ : |stripDerivQP u₂ (x 0) (x 1)| ≤ B := h2.2.2.2.2.1.trans (le_max_right _ _)
    have hpp₂ : |stripDerivPP u₂ (x 0) (x 1)| ≤ B := h2.2.2.2.2.2.trans (le_max_right _ _)
    have hp₁δ : δ ≤ stripDerivP u₁ (x 0) (x 1) :=
      (min_le_left _ _).trans (hδ₁_le (x 0, x 1) hz)
    have hp₂δ : δ ≤ stripDerivP u₂ (x 0) (x 1) :=
      (min_le_right _ _).trans (hδ₂_le (x 0, x 1) hz)
    have hp₁_pos : 0 < stripDerivP u₁ (x 0) (x 1) := hδ.trans_le hp₁δ
    have hp₂_pos : 0 < stripDerivP u₂ (x 0) (x 1) := hδ.trans_le hp₂δ
    have hωx : |ω (x 1)| ≤ Mω' := by
      have h := hMω_bdd (x 1) hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    have hb1 : |b₁ (x 0) (x 1)| ≤ β₁ := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_pow, abs_of_pos hp₁_pos]
        refine mul_le_mul ?_ hpp₂ (abs_nonneg _) (by positivity)
        exact div_le_div₀ (by positivity) ((abs_add_le _ _).trans (by linarith))
          (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hp₁δ 2)
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp₁_pos]
        exact mul_le_mul (div_le_div₀ (by positivity) le_rfl hδ hp₁δ) hqp₂ (abs_nonneg _)
          (by positivity)
    have hb2 : |b₂ (x 0) (x 1)| ≤ β₂ := by
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hωx)
      · rw [abs_mul, abs_div, abs_neg, abs_mul,
          abs_of_pos (by positivity : 0 < 1 + (stripDerivQ u₂ (x 0) (x 1)) ^ 2),
          abs_of_pos (by positivity :
            0 < stripDerivP u₁ (x 0) (x 1) + stripDerivP u₂ (x 0) (x 1)),
          abs_of_pos (by positivity :
            0 < (stripDerivP u₁ (x 0) (x 1)) ^ 2 * (stripDerivP u₂ (x 0) (x 1)) ^ 2)]
        have hq2sq : (stripDerivQ u₂ (x 0) (x 1)) ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
        have hp12 : stripDerivP u₁ (x 0) (x 1) + stripDerivP u₂ (x 0) (x 1) ≤ 2 * B := by
          have h1' := le_abs_self (stripDerivP u₁ (x 0) (x 1))
          have h2' := le_abs_self (stripDerivP u₂ (x 0) (x 1))
          linarith
        have hnum : (1 + (stripDerivQ u₂ (x 0) (x 1)) ^ 2) *
            (stripDerivP u₁ (x 0) (x 1) + stripDerivP u₂ (x 0) (x 1)) ≤
            (1 + B ^ 2) * (2 * B) :=
          mul_le_mul (by linarith) hp12 (by positivity) (by positivity)
        have hden : δ ^ 4 ≤
            (stripDerivP u₁ (x 0) (x 1)) ^ 2 * (stripDerivP u₂ (x 0) (x 1)) ^ 2 := by
          calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
            _ ≤ (stripDerivP u₁ (x 0) (x 1)) ^ 2 * (stripDerivP u₂ (x 0) (x 1)) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hδ.le hp₁δ 2) (pow_le_pow_left₀ hδ.le hp₂δ 2)
                (by positivity) (by positivity)
        exact mul_le_mul (div_le_div₀ (by positivity) hnum (by positivity) hden) hpp₂
          (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (mul_pos hp₁_pos hp₂_pos)]
        have hden : δ ^ 2 ≤ stripDerivP u₁ (x 0) (x 1) * stripDerivP u₂ (x 0) (x 1) := by
          calc δ ^ 2 = δ * δ := by ring
            _ ≤ stripDerivP u₁ (x 0) (x 1) * stripDerivP u₂ (x 0) (x 1) :=
              mul_le_mul hp₁δ hp₂δ hδ.le hp₁_pos.le
        exact mul_le_mul (div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hδ) hden)
          hqp₂ (abs_nonneg _) (by positivity)
    have hnorm : ‖b x‖ ≤ |b₁ (x 0) (x 1)| + |b₂ (x 0) (x 1)| := by
      have hsq : ‖b x‖ ^ 2 = (b₁ (x 0) (x 1)) ^ 2 + (b₂ (x 0) (x 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [b, Real.norm_eq_abs, sq_abs]
      have hle_sq : ‖b x‖ ^ 2 ≤ (|b₁ (x 0) (x 1)| + |b₂ (x 0) (x 1)|) ^ 2 := by
        rw [hsq]
        nlinarith [sq_abs (b₁ (x 0) (x 1)), sq_abs (b₂ (x 0) (x 1)),
          mul_nonneg (abs_nonneg (b₁ (x 0) (x 1))) (abs_nonneg (b₂ (x 0) (x 1)))]
      nlinarith [norm_nonneg (b x), abs_nonneg (b₁ (x 0) (x 1)), abs_nonneg (b₂ (x 0) (x 1))]
    linarith
  · intro x hx
    have hp : x 1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hw_cd : ContDiffOn ℝ 2 (Function.uncurry fun q p ↦ u₁ q p - u₂ q p)
        closedUnitStrip :=
      hu₁.memStripC2Holder.contDiffOn.sub hu₂.memStripC2Holder.contDiffOn
    rw [sum_djMatrix_mul_fderiv_fderiv_liftStrip hw_cd hx,
      fderiv_liftStrip_apply (hw_cd.of_le one_le_two) hx (b x)]
    obtain ⟨hQ, hP, hQQ, hQP, hPP⟩ := stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
      hu₂.memStripC2Holder.contDiffOn hp
    rw [hQ, hP, hQQ, hQP, hPP]
    have hlin := dubreilJacotinOp_sub_eq_linear (ω := ω) (u₁ := u₁) (u₂ := u₂)
      (q := x 0) (p := x 1) (hu₁.stripDerivP_ne_zero hp) (hu₂.stripDerivP_ne_zero hp)
    have hzero : dubreilJacotinOp ω u₁ (x 0) (x 1) -
        dubreilJacotinOp ω u₂ (x 0) (x 1) = 0 := by
      rw [hu₁.pde_open (z := (x 0, x 1)) ⟨mem_univ _, hx⟩,
        hu₂.pde_open (z := (x 0, x 1)) ⟨mem_univ _, hx⟩, sub_self]
    have hb0 : b x 0 = b₁ (x 0) (x 1) := rfl
    have hb1 : b x 1 = b₂ (x 0) (x 1) := rfl
    rw [hb0, hb1]
    dsimp only [b₁, b₂]
    linarith

end EuclideanBridge

/-! ### Strong minimum principles, Hopf lemmas, and rectangle comparison -/

section StripMaximumPrinciples

private lemma djDiff_strong_min_open_rect {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hle : ∀ q ∈ I, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p ≤ u₁ q p)
    {q₀ p₀ : ℝ} (hq₀ : q₀ ∈ I) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (heq : u₁ q₀ p₀ = u₂ q₀ p₀) :
    ∀ q ∈ closure I, ∀ p ∈ Icc (0 : ℝ) 1, u₁ q p = u₂ q p := by
  obtain ⟨a, b, lam, Λ, β, hlam, _, _, ha, htr, hb, hL⟩ :=
    exists_djDiff_linear_operator hω hu₁ hu₂
  set U : Set (EuclideanSpace ℝ (Fin 2)) := euclidToProd ⁻¹' (I ×ˢ Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U := (hI_open.prod isOpen_Ioo).preimage euclidToProd.continuous
  have hU_conn : IsPreconnected U := by
    have hpre : IsPreconnected (I ×ˢ Ioo (0 : ℝ) 1) := hI_conn.prod isPreconnected_Ioo
    have hU_img : U = euclidToProd.symm '' (I ×ˢ Ioo (0 : ℝ) 1) := by
      ext x
      simp only [U, mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨euclidToProd x, hx, euclidToProd.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, euclidToProd.apply_symm_apply]; exact hy⟩
    rw [hU_img]
    exact hpre.image _ euclidToProd.symm.continuous.continuousOn
  set x₀ : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, p₀)
  have hx₀U : x₀ ∈ U := by
    change (x₀ 0, x₀ 1) ∈ I ×ˢ Ioo (0 : ℝ) 1
    rw [euclidToProd_symm_zero, euclidToProd_symm_one]
    exact ⟨hq₀, hp₀⟩
  set w : ℝ → ℝ → ℝ := fun q p ↦ u₁ q p - u₂ q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hu₁.memStripC2Holder.contDiffOn.sub hu₂.memStripC2Holder.contDiffOn
  have hconst := TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (u := -liftStrip w) (a := a) (b := b) hU_open hx₀U hU_conn
    (fun x hx ↦ (contDiffAt_liftStrip hw_cd hx.2).neg)
    (fun x hx ↦ ⟨lam, hlam,
      Filter.eventually_of_mem (hU_open.mem_nhds hx) fun z hz ↦ ha z hz.2⟩)
    (fun x hx ↦ Filter.isBoundedUnder_of_eventually_le
      (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun z hz ↦ htr z hz.2))
    (fun x hx ↦ Filter.isBoundedUnder_of_eventually_le
      (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun z hz ↦ hb z hz.2))
    (fun x hx ↦ by
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, hL x hx.2, neg_zero])
    (fun x hx ↦ by
      simp only [mem_ofPred_eq, Pi.neg_apply, liftStrip, w, x₀, euclidToProd_symm_zero,
        euclidToProd_symm_one, heq, sub_self, neg_zero, neg_nonpos, sub_nonneg]
      exact hle (x 0) hx.1 (x 1) hx.2)
  have hopen_zero : ∀ q ∈ I, ∀ p ∈ Ioo (0 : ℝ) 1, w q p = 0 := by
    intro q hq p hp
    have hx : euclidToProd.symm (q, p) ∈ U := by
      change ((euclidToProd.symm (q, p)) 0, (euclidToProd.symm (q, p)) 1) ∈ I ×ˢ Ioo (0 : ℝ) 1
      rw [euclidToProd_symm_zero, euclidToProd_symm_one]
      exact ⟨hq, hp⟩
    have h := hconst hx
    simp only [Pi.neg_apply, Function.const_apply, liftStrip, w, x₀, euclidToProd_symm_zero,
      euclidToProd_symm_one, heq, sub_self, neg_zero, neg_eq_zero] at h
    exact h
  intro q hq p hp
  have hmem : (q, p) ∈ closure (I ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨hq, hp⟩
  obtain ⟨zSeq, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  have ht_within : Tendsto zSeq atTop (𝓝[closedUnitStrip] (q, p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
      (Eventually.of_forall fun n ↦ ⟨mem_univ _, Ioo_subset_Icc_self (hz_mem n).2⟩)
  have hzero_seq : (Function.uncurry w ∘ zSeq) = fun _ ↦ 0 :=
    funext fun n ↦ hopen_zero (zSeq n).1 (hz_mem n).1 (zSeq n).2 (hz_mem n).2
  have hw_eq : w q p = 0 := tendsto_nhds_unique
    ((hw_cd.continuousOn (q, p) ⟨mem_univ q, hp⟩).tendsto.comp ht_within)
    (hzero_seq ▸ tendsto_const_nhds)
  linarith [show u₁ q p - u₂ q p = 0 from hw_eq]

/-- Strong minimum principle on the full open unit strip $S = \mathbb{R} \times (0, 1)$ for the
difference of two Dubreil–Jacotin height solutions (possibly with distinct constants). -/
theorem djDiff_strong_min_openStrip {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    (hle : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p ≤ u₁ q p)
    {q₀ p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (heq : u₁ q₀ p₀ = u₂ q₀ p₀) :
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u₁ q p = u₂ q p := by
  have h := djDiff_strong_min_open_rect hω hu₁ hu₂ isOpen_univ isPreconnected_univ
    (fun q _ p hp ↦ hle q p hp) (mem_univ q₀) hp₀ heq
  intro q p hp
  exact h q (by simp) p hp

/-- Strong minimum principle on the open right half-strip $(\lambda, \infty) \times (0, 1)$ for the
difference of two Dubreil–Jacotin height solutions. -/
theorem djDiff_strong_min_halfStrip {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂) (lam : ℝ)
    (hle : ∀ q > lam, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p ≤ u₁ q p)
    {q₀ p₀ : ℝ} (hq₀ : lam < q₀) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (heq : u₁ q₀ p₀ = u₂ q₀ p₀) :
    ∀ q ≥ lam, ∀ p ∈ Icc (0 : ℝ) 1, u₁ q p = u₂ q p := by
  have h := djDiff_strong_min_open_rect hω hu₁ hu₂ isOpen_Ioi isPreconnected_Ioi
    (fun q hq p hp ↦ hle q hq p hp) hq₀ hp₀ heq
  intro q hq p hp
  exact h q (by rwa [closure_Ioi]) p hp

/-- Private interior-ball Hopf driver factoring the common `TauCeti` call across all three
boundary faces of a half-strip. -/
private lemma djDiff_hopf_ball {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {y x₀ : EuclideanSpace ℝ (Fin 2)} {R d : ℝ} (hR : 0 < R)
    (hx₀_sphere : x₀ ∈ Metric.sphere y R)
    (hball_strip : ∀ x ∈ Metric.ball y R, x 1 ∈ Ioo (0 : ℝ) 1)
    (hball_lt : ∀ x ∈ Metric.ball y R, u₂ (x 0) (x 1) < u₁ (x 0) (x 1))
    (hx₀_strip : x₀ 1 ∈ Icc (0 : ℝ) 1)
    (heq : u₁ (x₀ 0) (x₀ 1) = u₂ (x₀ 0) (x₀ 1))
    (hd_ray : HasDerivWithinAt
      (fun t : ℝ ↦
        -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • (R⁻¹ • (x₀ - y)))))
      d (Iic 0) 0) :
    0 < d := by
  obtain ⟨A, B, lam, Λ, β, hlam, _, _, hA, htr, hB, hL⟩ :=
    exists_djDiff_linear_operator hω hu₁ hu₂
  set w : ℝ → ℝ → ℝ := fun q p ↦ u₁ q p - u₂ q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hu₁.memStripC2Holder.contDiffOn.sub hu₂.memStripC2Holder.contDiffOn
  have hcont : ContinuousWithinAt (-liftStrip w) (Metric.ball y R) x₀ :=
    (((continuousOn_liftStrip hw_cd.continuousOn).neg) x₀ hx₀_strip).mono fun x hx ↦
      Ioo_subset_Icc_self (hball_strip x hx)
  exact TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := A) (b := B) (c := 0) (u := -liftStrip w) (γ := 0)
    hR hx₀_sphere hlam
    (fun x hx ↦ hA x (hball_strip x hx))
    (fun x hx ↦ htr x (hball_strip x hx))
    (fun x hx ↦ hB x (hball_strip x hx))
    (fun _ _ ↦ le_rfl)
    (fun x hx ↦ (contDiffAt_liftStrip hw_cd (hball_strip x hx)).neg)
    hcont
    (fun x hx ↦ by
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, hL x (hball_strip x hx)]
      simp)
    (fun x hx ↦ by
      simp only [Pi.neg_apply, liftStrip, w, heq, sub_self, neg_zero, neg_lt_zero, sub_pos]
      exact hball_lt x hx)
    (Or.inl fun _ _ ↦ rfl)
    hd_ray

private lemma djDiff_sub_contDiffOn_one {γ : ℝ} {ω : ℝ → ℝ} {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂) :
    ContDiffOn ℝ 1 (Function.uncurry fun q p ↦ u₁ q p - u₂ q p) closedUnitStrip :=
  (hu₁.memStripC2Holder.contDiffOn.sub hu₂.memStripC2Holder.contDiffOn).of_le one_le_two

/-- Hopf boundary-point lemma at the top boundary $p = 1$: if $u_1 > u_2$ on an open rectangle
$(a, b) \times (0, 1)$ with $a < q_0 < b$ and $u_1(q_0, 1) = u_2(q_0, 1)$, then
$\partial_p u_1(q_0, 1) < \partial_p u_2(q_0, 1)$. -/
theorem djDiff_hopf_top {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {a b q₀ : ℝ} (ha : a < q₀) (hb : q₀ < b)
    (hlt : ∀ q ∈ Ioo a b, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p < u₁ q p)
    (heq : u₁ q₀ 1 = u₂ q₀ 1) :
    stripDerivP u₁ q₀ 1 < stripDerivP u₂ q₀ 1 := by
  set R : ℝ := min (min (q₀ - a) (b - q₀)) (1 / 4)
  have hR : 0 < R := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by norm_num)
  have hR_le_a : R ≤ q₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hR_le_b : R ≤ b - q₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hR_le_q : R ≤ 1 / 4 := min_le_right _ _
  set y : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, 1 - R)
  set x₀ : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, 1)
  have hball_mem : ∀ x ∈ Metric.ball y R, x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - q₀| < R := by
      have hc : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      simpa [y, euclidToProd_symm_zero, Real.norm_eq_abs] using hc.trans_lt hx
    have h1 : |x 1 - (1 - R)| < R := by
      have hc : ‖(x - y) 1‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 1
      simpa [y, euclidToProd_symm_one, Real.norm_eq_abs] using hc.trans_lt hx
    rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff_xy : x₀ - y = R • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [x₀, y, euclidToProd_symm_zero, euclidToProd_symm_one]
  have hx₀_sphere : x₀ ∈ Metric.sphere y R := by
    rw [Metric.mem_sphere, dist_eq_norm, hdiff_xy, norm_smul, Real.norm_of_nonneg hR.le]; simp
  have hν : R⁻¹ • (x₀ - y) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [hdiff_xy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hw_c1 := djDiff_sub_contDiffOn_one hu₁ hu₂
  have hd_ray : HasDerivWithinAt
      (fun t : ℝ ↦ -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • (R⁻¹ • (x₀ - y)))))
      (-(stripDerivP u₁ q₀ 1 - stripDerivP u₂ q₀ 1)) (Iic 0) 0 := by
    rw [hν]
    have hfun : (fun t : ℝ ↦
        -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • EuclideanSpace.single 1 1))) =
        fun t : ℝ ↦ -(u₁ q₀ (1 + t) - u₂ q₀ (1 + t)) := by
      ext t; simp [liftStrip, x₀, euclidToProd_symm_zero, euclidToProd_symm_one]
    rw [hfun]
    have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hdw := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hw_c1 (q := q₀) hp1
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hw_c1 hp1,
      (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn hu₂.memStripC2Holder.contDiffOn hp1).2.1]
      at hdw
    have hmap : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Icc (-1 : ℝ) 0) 0 :=
      ((hasDerivAt_id 0).const_add 1).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ -(u₁ q₀ (1 + t) - u₂ q₀ (1 + t)))
        (-(stripDerivP u₁ q₀ 1 - stripDerivP u₂ q₀ 1)) (Icc (-1 : ℝ) 0) 0 := by
      have hdw' : HasDerivWithinAt (fun p' ↦ u₁ q₀ p' - u₂ q₀ p')
          (stripDerivP u₁ q₀ 1 - stripDerivP u₂ q₀ 1) (Icc (0 : ℝ) 1) (1 + 0) := by
        simpa using hdw
      have h1 := hdw'.comp (0 : ℝ) hmap
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact h1.neg.congr_deriv (by ring)
    exact hcomp.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi (-1 : ℝ), isOpen_Ioi, by norm_num, fun t ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩)
  have hpos := djDiff_hopf_ball hω hu₁ hu₂ hR hx₀_sphere
    (fun x hx ↦ (hball_mem x hx).2)
    (fun x hx ↦ hlt (x 0) (hball_mem x hx).1 (x 1) (hball_mem x hx).2)
    (by rw [euclidToProd_symm_one]; exact right_mem_Icc.mpr zero_le_one)
    (by simpa [x₀, euclidToProd_symm_zero, euclidToProd_symm_one] using heq)
    hd_ray
  linarith

/-- Hopf boundary-point lemma at the bottom boundary $p = 0$: if $u_1 > u_2$ on an open rectangle
$(a, b) \times (0, 1)$ with $a < q_0 < b$ and $u_1(q_0, 0) = u_2(q_0, 0)$, then
$\partial_p u_2(q_0, 0) < \partial_p u_1(q_0, 0)$. -/
theorem djDiff_hopf_bot {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {a b q₀ : ℝ} (ha : a < q₀) (hb : q₀ < b)
    (hlt : ∀ q ∈ Ioo a b, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p < u₁ q p)
    (heq : u₁ q₀ 0 = u₂ q₀ 0) :
    stripDerivP u₂ q₀ 0 < stripDerivP u₁ q₀ 0 := by
  set R : ℝ := min (min (q₀ - a) (b - q₀)) (1 / 4)
  have hR : 0 < R := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by norm_num)
  have hR_le_a : R ≤ q₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hR_le_b : R ≤ b - q₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hR_le_q : R ≤ 1 / 4 := min_le_right _ _
  set y : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, R)
  set x₀ : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q₀, 0)
  have hball_mem : ∀ x ∈ Metric.ball y R, x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - q₀| < R := by
      have hc : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      simpa [y, euclidToProd_symm_zero, Real.norm_eq_abs] using hc.trans_lt hx
    have h1 : |x 1 - R| < R := by
      have hc : ‖(x - y) 1‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 1
      simpa [y, euclidToProd_symm_one, Real.norm_eq_abs] using hc.trans_lt hx
    rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff_xy : x₀ - y = (-R) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [x₀, y, euclidToProd_symm_zero, euclidToProd_symm_one]
  have hx₀_sphere : x₀ ∈ Metric.sphere y R := by
    rw [Metric.mem_sphere, dist_eq_norm, hdiff_xy, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hR]; simp
  have hν : R⁻¹ • (x₀ - y) = -(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    rw [hdiff_xy, smul_smul, mul_neg, inv_mul_cancel₀ hR.ne', neg_one_smul]
  have hw_c1 := djDiff_sub_contDiffOn_one hu₁ hu₂
  have hd_ray : HasDerivWithinAt
      (fun t : ℝ ↦ -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • (R⁻¹ • (x₀ - y)))))
      (stripDerivP u₁ q₀ 0 - stripDerivP u₂ q₀ 0) (Iic 0) 0 := by
    rw [hν]
    have hfun : (fun t : ℝ ↦
        -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • -(EuclideanSpace.single 1 1)))) =
        fun t : ℝ ↦ -(u₁ q₀ (-t) - u₂ q₀ (-t)) := by
      ext t; simp [liftStrip, x₀, euclidToProd_symm_zero, euclidToProd_symm_one]
    rw [hfun]
    have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hdw := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hw_c1 (q := q₀) hp0
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hw_c1 hp0,
      (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn hu₂.memStripC2Holder.contDiffOn hp0).2.1]
      at hdw
    have hmap : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Icc (-1 : ℝ) 0) 0 :=
      (hasDerivAt_id 0).neg.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ -(u₁ q₀ (-t) - u₂ q₀ (-t)))
        (stripDerivP u₁ q₀ 0 - stripDerivP u₂ q₀ 0) (Icc (-1 : ℝ) 0) 0 := by
      have hdw' : HasDerivWithinAt (fun p' ↦ u₁ q₀ p' - u₂ q₀ p')
          (stripDerivP u₁ q₀ 0 - stripDerivP u₂ q₀ 0) (Icc (0 : ℝ) 1) (-0) := by
        simpa using hdw
      have h1 := hdw'.comp (0 : ℝ) hmap
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact h1.neg.congr_deriv (by ring)
    exact hcomp.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Ioi (-1 : ℝ), isOpen_Ioi, by norm_num, fun t ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩)
  have hpos := djDiff_hopf_ball hω hu₁ hu₂ hR hx₀_sphere
    (fun x hx ↦ (hball_mem x hx).2)
    (fun x hx ↦ hlt (x 0) (hball_mem x hx).1 (x 1) (hball_mem x hx).2)
    (by rw [euclidToProd_symm_one]; exact left_mem_Icc.mpr zero_le_one)
    (by simpa [x₀, euclidToProd_symm_zero, euclidToProd_symm_one] using heq)
    hd_ray
  linarith

/-- Hopf boundary-point lemma at the vertical wall $q = \lambda$: if $u_1 > u_2$ on
$(\lambda, \infty) \times (0, 1)$ and $u_1(\lambda, p_0) = u_2(\lambda, p_0)$ with
$p_0 \in (0, 1)$, then $\partial_q u_2(\lambda, p_0) < \partial_q u_1(\lambda, p_0)$. -/
theorem djDiff_hopf_left {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {lam p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hlt : ∀ q > lam, ∀ p ∈ Ioo (0 : ℝ) 1, u₂ q p < u₁ q p)
    (heq : u₁ lam p₀ = u₂ lam p₀) :
    stripDerivQ u₂ lam p₀ < stripDerivQ u₁ lam p₀ := by
  set R : ℝ := min p₀ (1 - p₀) / 2
  have hR : 0 < R := by
    have : 0 < min p₀ (1 - p₀) := lt_min hp₀.1 (sub_pos.mpr hp₀.2)
    dsimp only [R]; linarith
  have hR_le_p0 : R ≤ p₀ / 2 := by dsimp only [R]; linarith [min_le_left p₀ (1 - p₀)]
  have hR_le_1p0 : R ≤ (1 - p₀) / 2 := by dsimp only [R]; linarith [min_le_right p₀ (1 - p₀)]
  set y : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (lam + R, p₀)
  set x₀ : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (lam, p₀)
  have hball_mem : ∀ x ∈ Metric.ball y R, lam < x 0 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - (lam + R)| < R := by
      have hc : ‖(x - y) 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      simpa [y, euclidToProd_symm_zero, Real.norm_eq_abs] using hc.trans_lt hx
    have h1 : |x 1 - p₀| < R := by
      have hc : ‖(x - y) 1‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 1
      simpa [y, euclidToProd_symm_one, Real.norm_eq_abs] using hc.trans_lt hx
    rw [abs_lt] at h0 h1
    exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  have hdiff_xy : x₀ - y = (-R) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [x₀, y, euclidToProd_symm_zero, euclidToProd_symm_one]
  have hx₀_sphere : x₀ ∈ Metric.sphere y R := by
    rw [Metric.mem_sphere, dist_eq_norm, hdiff_xy, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hR]; simp
  have hν : R⁻¹ • (x₀ - y) = -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    rw [hdiff_xy, smul_smul, mul_neg, inv_mul_cancel₀ hR.ne', neg_one_smul]
  have hw_c1 := djDiff_sub_contDiffOn_one hu₁ hu₂
  have hd_ray : HasDerivWithinAt
      (fun t : ℝ ↦ -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • (R⁻¹ • (x₀ - y)))))
      (stripDerivQ u₁ lam p₀ - stripDerivQ u₂ lam p₀) (Iic 0) 0 := by
    rw [hν]
    have hfun : (fun t : ℝ ↦
        -(liftStrip (fun q p ↦ u₁ q p - u₂ q p) (x₀ + t • -(EuclideanSpace.single 0 1)))) =
        fun t : ℝ ↦ -(u₁ (lam - t) p₀ - u₂ (lam - t) p₀) := by
      ext t; simp [liftStrip, x₀, euclidToProd_symm_zero, euclidToProd_symm_one, sub_eq_add_neg]
    rw [hfun]
    have hp_Icc : p₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp₀
    have hdq := hasDerivAt_stripDerivQ_of_contDiffOn_one hw_c1 (q := lam) hp_Icc
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hw_c1 hp_Icc,
      (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn hu₂.memStripC2Holder.contDiffOn hp_Icc).1]
      at hdq
    have hmap : HasDerivAt (fun t : ℝ ↦ lam - t) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub lam).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun t : ℝ ↦ -(u₁ (lam - t) p₀ - u₂ (lam - t) p₀))
        (stripDerivQ u₁ lam p₀ - stripDerivQ u₂ lam p₀) 0 := by
      have hdq' : HasDerivAt (fun q' ↦ u₁ q' p₀ - u₂ q' p₀)
          (stripDerivQ u₁ lam p₀ - stripDerivQ u₂ lam p₀) (lam - 0) := by
        simpa using hdq
      have h1 := hdq'.comp (0 : ℝ) hmap
      exact h1.neg.congr_deriv (by ring)
    exact hcomp.hasDerivWithinAt
  have hpos := djDiff_hopf_ball hω hu₁ hu₂ hR hx₀_sphere
    (fun x hx ↦ (hball_mem x hx).2)
    (fun x hx ↦ hlt (x 0) (hball_mem x hx).1 (x 1) (hball_mem x hx).2)
    (by rw [euclidToProd_symm_one]; exact Ioo_subset_Icc_self hp₀)
    (by simpa [x₀, euclidToProd_symm_zero, euclidToProd_symm_one] using heq)
    hd_ray
  linarith

/-- Weak maximum principle on compact rectangles $[a, b] \times [c, d] \subseteq \overline{S}$ for
comparing any $C^2(\overline{S})$ barrier $\psi$ against $u_1 - u_2$ using uniform ellipticity and
drift bounds of the linearized Dubreil–Jacotin difference operator. -/
theorem exists_djDiff_rect_comparison {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂) :
    ∃ lamE > 0, ∃ β ≥ 0,
      (∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1,
        lamE ≤ 1 ∧ lamE ≤ (1 + (stripDerivQ u₁ q p) ^ 2) / (stripDerivP u₁ q p) ^ 2) ∧
      ∀ (a b c d : ℝ), a < b → 0 ≤ c → c < d → d ≤ 1 →
        ∀ (ψ : ℝ → ℝ → ℝ), ContDiffOn ℝ 2 (Function.uncurry ψ) closedUnitStrip →
        (∀ q ∈ Ioo a b, ∀ p ∈ Ioo c d,
          0 ≤ stripDerivQQ ψ q p -
              2 * (stripDerivQ u₁ q p / stripDerivP u₁ q p) * stripDerivQP ψ q p +
              (1 + (stripDerivQ u₁ q p) ^ 2) / (stripDerivP u₁ q p) ^ 2 * stripDerivPP ψ q p -
              β * (|stripDerivQ ψ q p| + |stripDerivP ψ q p|)) →
        (∀ q ∈ Icc a b, ∀ p ∈ Icc c d,
          (q = a ∨ q = b ∨ p = c ∨ p = d) → ψ q p ≤ u₁ q p - u₂ q p) →
        ∀ q ∈ Icc a b, ∀ p ∈ Icc c d, ψ q p ≤ u₁ q p - u₂ q p := by
  obtain ⟨A, B, lamE, _, β, hlamE, hβ, hA_eq, hA, _, hB, hL⟩ :=
    exists_djDiff_linear_operator hω hu₁ hu₂
  refine ⟨lamE, hlamE, β, hβ, ?_, ?_⟩
  · intro q p hp
    set x : EuclideanSpace ℝ (Fin 2) := euclidToProd.symm (q, p)
    have hx : x 1 ∈ Ioo (0 : ℝ) 1 := by rwa [euclidToProd_symm_one]
    have h0 := hA x hx (EuclideanSpace.single 0 1)
    rw [hA_eq x hx, toQuadraticForm_djMatrix] at h0
    have h1 := hA x hx (EuclideanSpace.single 1 1)
    rw [hA_eq x hx, toQuadraticForm_djMatrix] at h1
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
    have hq1 : (stripDerivQ u₁ q p / stripDerivP u₁ q p) ^ 2 +
        ((stripDerivP u₁ q p) ^ 2)⁻¹ =
        (1 + (stripDerivQ u₁ q p) ^ 2) / (stripDerivP u₁ q p) ^ 2 := by
      field_simp [hu₁.stripDerivP_ne_zero hp_Icc]; ring
    exact ⟨by simpa using h0, by
      rw [← hq1]; simpa [x, euclidToProd_symm_zero, euclidToProd_symm_one] using h1⟩
  · intro a b c d _ hc _ hd ψ hψ hsub hbdry
    set K : Set (EuclideanSpace ℝ (Fin 2)) := euclidToProd ⁻¹' (Icc a b ×ˢ Icc c d)
    have hK_comp : IsCompact K := by
      have himg : K = euclidToProd.symm '' (Icc a b ×ˢ Icc c d) := by
        ext z; simp only [K, mem_preimage, mem_image]
        exact ⟨fun hz ↦ ⟨euclidToProd z, hz, euclidToProd.symm_apply_apply z⟩,
          fun ⟨y, hy, hyz⟩ ↦ by rw [← hyz, euclidToProd.apply_symm_apply]; exact hy⟩
      rw [himg]
      exact (isCompact_Icc.prod isCompact_Icc).image euclidToProd.symm.continuous
    have hK_closed : IsClosed K :=
      (isClosed_Icc.prod isClosed_Icc).preimage euclidToProd.continuous
    have hK_int_eq : interior K = euclidToProd ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
      change interior (euclidToProd.toHomeomorph ⁻¹' (Icc a b ×ˢ Icc c d)) = _
      rw [← euclidToProd.toHomeomorph.preimage_interior, interior_prod_eq,
        interior_Icc, interior_Icc]
      rfl
    set w : ℝ → ℝ → ℝ := fun q p ↦ u₁ q p - u₂ q p
    have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
      hu₁.memStripC2Holder.contDiffOn.sub hu₂.memStripC2Holder.contDiffOn
    set f : EuclideanSpace ℝ (Fin 2) → ℝ := liftStrip ψ - liftStrip w
    have hf_le : ∀ ⦃z⦄, z ∈ K → f z ≤ 0 := by
      refine TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
        (a := A) (b := B) (c := 0) (β := β) (m := 0) hK_comp hlamE
        (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun _ _ ↦ le_rfl) le_rfl ?_ ?_ ?_ ?_
      · rw [hK_int_eq] at hz
        exact hA z ⟨hc.trans_lt hz.2.1, hz.2.2.trans_le hd⟩
      · rw [hK_int_eq] at hz
        exact hB z ⟨hc.trans_lt hz.2.1, hz.2.2.trans_le hd⟩
      · exact ((continuousOn_liftStrip hψ.continuousOn).sub
          (continuousOn_liftStrip hw_cd.continuousOn)).mono fun z hz ↦
          ⟨hc.trans hz.2.1, hz.2.2.trans hd⟩
      · intro z hz
        rw [hK_int_eq] at hz
        have hp : z 1 ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans_lt hz.2.1, hz.2.2.trans_le hd⟩
        exact (contDiffAt_liftStrip hψ hp).sub (contDiffAt_liftStrip hw_cd hp)
      · intro z hz
        rw [hK_int_eq] at hz
        have hp : z 1 ∈ Ioo (0 : ℝ) 1 := ⟨hc.trans_lt hz.2.1, hz.2.2.trans_le hd⟩
        have hf_eq : f = liftStrip ψ + (-1 : ℝ) • liftStrip w := by
          ext t; simp [f, sub_eq_add_neg]
        rw [Pi.zero_apply, zero_mul, hf_eq,
          TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul
            (contDiffAt_liftStrip hψ hp) (contDiffAt_liftStrip hw_cd hp),
          hL z hp, mul_zero, add_zero, hA_eq z hp,
          sum_djMatrix_mul_fderiv_fderiv_liftStrip hψ hp,
          fderiv_liftStrip_apply (hψ.of_le one_le_two) hp (B z)]
        have hB0 : |B z 0| ≤ β := by
          have hc0 : ‖B z 0‖ ≤ ‖B z‖ := PiLp.norm_apply_le (B z) 0
          rw [Real.norm_eq_abs] at hc0; exact hc0.trans (hB z hp)
        have hB1 : |B z 1| ≤ β := by
          have hc1 : ‖B z 1‖ ≤ ‖B z‖ := PiLp.norm_apply_le (B z) 1
          rw [Real.norm_eq_abs] at hc1; exact hc1.trans (hB z hp)
        have hd0 : -(β * |stripDerivQ ψ (z 0) (z 1)|) ≤
            B z 0 * stripDerivQ ψ (z 0) (z 1) := by
          have h1 : |B z 0 * stripDerivQ ψ (z 0) (z 1)| ≤ β * |stripDerivQ ψ (z 0) (z 1)| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB0 (abs_nonneg _)
          linarith [(abs_le.mp h1).1]
        have hd1 : -(β * |stripDerivP ψ (z 0) (z 1)|) ≤
            B z 1 * stripDerivP ψ (z 0) (z 1) := by
          have h1 : |B z 1 * stripDerivP ψ (z 0) (z 1)| ≤ β * |stripDerivP ψ (z 0) (z 1)| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB1 (abs_nonneg _)
          linarith [(abs_le.mp h1).1]
        linarith [hsub (z 0) hz.1 (z 1) hz.2]
      · intro z hz
        rw [hK_closed.frontier_eq, hK_int_eq] at hz
        have hcases : z 0 = a ∨ z 0 = b ∨ z 1 = c ∨ z 1 = d := by
          by_contra hnone
          push Not at hnone
          exact hz.2 ⟨⟨lt_of_le_of_ne hz.1.1.1 (Ne.symm hnone.1),
              lt_of_le_of_ne hz.1.1.2 hnone.2.1⟩,
            ⟨lt_of_le_of_ne hz.1.2.1 (Ne.symm hnone.2.2.1),
              lt_of_le_of_ne hz.1.2.2 hnone.2.2.2⟩⟩
        change ψ (z 0) (z 1) - (u₁ (z 0) (z 1) - u₂ (z 0) (z 1)) ≤ 0
        linarith [hbdry (z 0) hz.1.1 (z 1) hz.1.2 hcases]
    intro q hq p hp
    have hzK : euclidToProd.symm (q, p) ∈ K := by
      change (q, p) ∈ Icc a b ×ˢ Icc c d; exact ⟨hq, hp⟩
    have hf := hf_le hzK
    change ψ q p - (u₁ q p - u₂ q p) ≤ 0 at hf
    linarith

end StripMaximumPrinciples

end WaterWave
