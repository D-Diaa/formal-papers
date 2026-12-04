module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity

import PaperLib.Analysis.Matrix.SkewHermitianSpectral

/-!
# Quantitative Monge–Ampère Ball Barrier Comparison Estimates

This module establishes the spectral determinant lower bound for nonnegative scalar shifts of real
positive-semidefinite matrices and applies it, together with the Aleksandrov comparison principle
(`TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier`) and the radial Dirichlet bowl
(`TauCeti.mongeAmpereBowl`), to prove quantitative `L^∞` stability estimates for classical `C²`
convex solutions of the real Monge–Ampère equation on Euclidean balls `Metric.closedBall x₀ r` in
`ℝⁿ` (`n ≥ 1`), as well as the `n = 2` unit-disk specialization and exact sharpness and
non-convexity counterexamples.

## Main declarations

* `Matrix.PosSemidef.det_add_smul_one_ge`: for every positive-semidefinite matrix
  `H : Matrix (Fin n) (Fin n) ℝ` (`n ≥ 1`) and `c ≥ 0`,
  `H.det + c ^ n ≤ (H + c • 1).det`.
* `Matrix.det_add_smul_one_fin_two`: exact `2 × 2` characteristic expansion
  `(H + c • 1).det = H.det + c * H.trace + c ^ 2` over any commutative ring.
* `Matrix.PosSemidef.det_add_smul_one_fin_two_ge`: `Fin 2` determinant lower bound
  `H.det + c ^ 2 ≤ (H + c • 1).det` for positive-semidefinite `H` and `c ≥ 0`.
* `TauCeti.PDE.abs_sub_le_of_mongeAmpereDet_sub_le_ball`: quantitative Monge–Ampère ball barrier
  comparison estimate: if `u, v` are convex and `C²` on `Metric.ball x₀ r`, continuous on
  `Metric.closedBall x₀ r`, satisfy `|mongeAmpereDet u x - mongeAmpereDet v x| ≤ R` on the ball
  and `|u x - v x| ≤ B` on `Metric.sphere x₀ r`, then
  `|u x - v x| ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹)` on `Metric.closedBall x₀ r`.
* `TauCeti.PDE.abs_sub_le_of_mongeAmpereDet_sub_le_unitDisk`: exact `n = 2` unit-disk
  specialization `|u x - v x| ≤ B + (1 / 2) * Real.sqrt R`.
* `TauCeti.PDE.exists_eq_ball_barrier_bound`: sharpness attainment witness (`u = 0`, shifted radial
  bowl `v`) attaining equality at the center `x₀` for every `n ≥ 1`, `x₀`, `r`, `R ≥ 0`, `B ≥ 0`.
* `TauCeti.PDE.exists_not_convexOn_violating_unitDisk_barrier`: non-convexity sharpness
  counterexample on the unit disk (`R = B = 0`, `|u 0 - v 0| = 1 > 0`).
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereDet_apply
  mongeAmpereDet_mongeAmpereBowl mongeAmpereDet_mongeAmpereParaboloid mongeAmpereHessian
  mongeAmpereHessian_apply mongeAmpereHessian_mongeAmpereBowl
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace Matrix

/-- For a nonempty finite set `s`, nonnegative values `f i`, and `c ≥ 0`, the shifted product
`∏ i ∈ s, (f i + c)` dominates `(∏ i ∈ s, f i) + c ^ s.card`. -/
private lemma prod_add_const_ge {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {c : ℝ} (hc : 0 ≤ c) :
    (∏ i ∈ s, f i) + c ^ s.card ≤ ∏ i ∈ s, (f i + c) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a t hat hne ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg ht
    have hstep := ih ht
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, pow_succ']
    have hmul : (f a + c) * ((∏ i ∈ t, f i) + c ^ t.card) ≤
        (f a + c) * ∏ i ∈ t, (f i + c) :=
      mul_le_mul_of_nonneg_left hstep (add_nonneg ha hc)
    have hcross1 : 0 ≤ f a * c ^ t.card := mul_nonneg ha (pow_nonneg hc t.card)
    have hcross2 : 0 ≤ c * ∏ i ∈ t, f i := mul_nonneg hc hprod_nn
    linarith

/-- Determinant lower bound for nonnegative scalar shifts of a real positive-semidefinite matrix:
for `n ≥ 1`, `H : Matrix (Fin n) (Fin n) ℝ` positive semidefinite, and `c ≥ 0`,
`H.det + c ^ n ≤ (H + c • 1).det`. -/
theorem PosSemidef.det_add_smul_one_ge {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    H.det + c ^ n ≤ (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hHerm : H.IsHermitian := hH.isHermitian
  have hShift : (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := hHerm.add_smul_one c
  have hdetH : H.det = ∏ i : Fin n, hHerm.eigenvalues i := by
    simpa using hHerm.det_eq_prod_eigenvalues
  have hdetShift : (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      ∏ i : Fin n, (hHerm.eigenvalues i + c) := by
    simpa [hHerm.eigenvalues_add_smul_one c] using hShift.det_eq_prod_eigenvalues
  rw [hdetH, hdetShift]
  simpa using prod_add_const_ge Finset.univ_nonempty
    (fun i _ ↦ hH.eigenvalues_nonneg i) hc

/-- Exact `2 × 2` characteristic polynomial expansion:
`(H + c • 1).det = H.det + c * H.trace + c ^ 2` for any `2 × 2` matrix over a commutative ring. -/
theorem det_add_smul_one_fin_two {R : Type*} [CommRing R] (H : Matrix (Fin 2) (Fin 2) R) (c : R) :
    (H + c • (1 : Matrix (Fin 2) (Fin 2) R)).det = H.det + c * H.trace + c ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- `Fin 2` determinant lower bound for nonnegative scalar shifts of a real positive-semidefinite
`2 × 2` matrix: `H.det + c ^ 2 ≤ (H + c • 1).det` for `c ≥ 0`. -/
theorem PosSemidef.det_add_smul_one_fin_two_ge {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    H.det + c ^ 2 ≤ (H + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [det_add_smul_one_fin_two]
  have htr : 0 ≤ H.trace := hH.trace_nonneg
  nlinarith

end Matrix

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient

/-- Adding a radial Dirichlet bowl `mongeAmpereBowl c x₀ r` minus a constant `B` shifts the
Euclidean Hessian matrix of a `C²` function at `x` by `c • 1`. -/
private lemma mongeAmpereHessian_add_bowl_sub_const {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)} {c r B : ℝ}
    (hu : ContDiffAt ℝ 2 u x) :
    mongeAmpereHessian (fun y ↦ u y + mongeAmpereBowl c x₀ r y - B) x =
      mongeAmpereHessian u x + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set b : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl c x₀ r
  have hb_cd : ContDiff ℝ ⊤ b := by
    rw [show b = mongeAmpereParaboloid c x₀ 0 (-(c / 2 * r ^ 2)) from
      mongeAmpereBowl_eq_mongeAmpereParaboloid c x₀ r]
    exact contDiff_mongeAmpereParaboloid c x₀ 0 _
  have hev_u : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hev_fderiv : fderiv ℝ (fun y ↦ u y + b y - B) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y + fderiv ℝ b y := by
    filter_upwards [hev_u] with y hy
    have hdu : HasFDerivAt u (fderiv ℝ u y) y := hy.hasFDerivAt
    have hdb : HasFDerivAt b (fderiv ℝ b y) y := (hb_cd.differentiable (by simp) y).hasFDerivAt
    have hd : HasFDerivAt (fun z ↦ u z + b z - B) (fderiv ℝ u y + fderiv ℝ b y - 0) y :=
      (hdu.add hdb).sub (hasFDerivAt_const B y)
    simpa only [sub_zero] using hd.fderiv
  have hdu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdb' : DifferentiableAt ℝ (fderiv ℝ b) x :=
    (hb_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have hfderiv2 : fderiv ℝ (fderiv ℝ (fun y ↦ u y + b y - B)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ b) x := by
    rw [hev_fderiv.fderiv_eq]
    exact fderiv_add hdu' hdb'
  ext i j
  rw [mongeAmpereHessian_apply, hfderiv2, add_apply, add_apply, ← mongeAmpereHessian_apply,
    ← mongeAmpereHessian_apply, Matrix.add_apply, mongeAmpereHessian_mongeAmpereBowl]

/-- One-sided Monge–Ampère ball barrier estimate: if `det D²v - det D²u ≤ R` on `ball x₀ r` and
`u - v ≤ B` on `sphere x₀ r`, then `u x - v x ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹)` on
`closedBall x₀ r`. -/
private lemma sub_le_of_mongeAmpereDet_sub_le_ball {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R B : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ (Metric.ball x₀ r) u)
    (hv_conv : ConvexOn ℝ (Metric.ball x₀ r) v)
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ r))
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball x₀ r))
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ r))
    (hv_cont : ContinuousOn v (Metric.closedBall x₀ r))
    (hdet : ∀ x ∈ Metric.ball x₀ r, mongeAmpereDet v x - mongeAmpereDet u x ≤ R)
    (hbdy : ∀ x ∈ Metric.sphere x₀ r, u x - v x ≤ B) :
    ∀ x ∈ Metric.closedBall x₀ r, u x - v x ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : ℝ := R ^ ((n : ℝ)⁻¹)
  have hc : 0 ≤ c := Real.rpow_nonneg hR _
  have hcn : c ^ n = R := Real.rpow_inv_natCast_pow hR (by omega)
  let b : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl c x₀ r
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x + b x - B
  have hb_eq : b = mongeAmpereParaboloid c x₀ 0 (-(c / 2 * r ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid c x₀ r
  have hb_cd : ContDiff ℝ ⊤ b := by
    rw [hb_eq]; exact contDiff_mongeAmpereParaboloid c x₀ 0 _
  have hb_conv : ConvexOn ℝ (Metric.ball x₀ r) b := by
    rw [hb_eq]
    exact (convexOn_mongeAmpereParaboloid hc x₀ 0 _).subset (subset_univ _) (convex_ball x₀ r)
  have hw_conv : ConvexOn ℝ (Metric.ball x₀ r) w := by
    have h := (hu_conv.add hb_conv).add (convexOn_const (-B) (convex_ball x₀ r))
    have heq : (u + b + fun _ ↦ -B) = w := funext fun x ↦ by simp [w, sub_eq_add_neg]
    exact heq ▸ h
  have hw_cd : ContDiffOn ℝ 2 w (Metric.ball x₀ r) :=
    (hu_cd.add ((hb_cd.of_le (by simp)).contDiffOn)).sub contDiffOn_const
  have hw_cont : ContinuousOn w (Metric.closedBall x₀ r) :=
    (hu_cont.add hb_cd.continuous.continuousOn).sub continuousOn_const
  have hdet_le : ∀ x ∈ Metric.ball x₀ r, mongeAmpereDet v x ≤ mongeAmpereDet w x := by
    intro x hx
    have hpsd : (mongeAmpereHessian u x).PosSemidef :=
      mongeAmpereHessian_posSemidef_of_convexOn isOpen_ball hu_conv hu_cd hx
    have hhess : mongeAmpereHessian w x =
        mongeAmpereHessian u x + c • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      mongeAmpereHessian_add_bowl_sub_const (hu_cd.contDiffAt (isOpen_ball.mem_nhds hx))
    have hshift : mongeAmpereDet u x + R ≤ mongeAmpereDet w x := by
      rw [← det_mongeAmpereHessian u x, ← det_mongeAmpereHessian w x, hhess, ← hcn]
      exact hpsd.det_add_smul_one_ge hc
    linarith [hdet x hx]
  have hMA :
      mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ if x ∈ Metric.ball x₀ r then (v x : EReal) else ⊤) ≤
      mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ if x ∈ Metric.ball x₀ r then (w x : EReal) else ⊤) := by
    have hdv : DifferentiableOn ℝ v (Metric.ball x₀ r) := fun x hx ↦
      ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
        two_ne_zero).differentiableWithinAt
    have hdv₂ : DifferentiableOn ℝ (∇ v) (Metric.ball x₀ r) := fun x hx ↦
      (((hv_cd.contDiffAt (isOpen_ball.mem_nhds hx)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    have hdw : DifferentiableOn ℝ w (Metric.ball x₀ r) := fun x hx ↦
      ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
        two_ne_zero).differentiableWithinAt
    have hdw₂ : DifferentiableOn ℝ (∇ w) (Metric.ball x₀ r) := fun x hx ↦
      (((hw_cd.contDiffAt (isOpen_ball.mem_nhds hx)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    rw [mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball hv_conv hdv hdv₂,
      mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball hw_conv hdw hdw₂]
    refine withDensity_mono (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (by simpa only [mongeAmpereDet_apply] using hdet_le x hx)
  have hcl : closure (Metric.ball x₀ r) = Metric.closedBall x₀ r := closure_ball x₀ hr.ne'
  have hfr : frontier (Metric.ball x₀ r) = Metric.sphere x₀ r := frontier_ball x₀ hr.ne'
  have hfr_le : ∀ x ∈ frontier (Metric.ball x₀ r), w x ≤ v x := by
    intro x hx
    rw [hfr] at hx
    have hbx : b x = 0 := mongeAmpereBowl_eq_zero_of_mem_sphere hx
    dsimp only [w]
    linarith [hbdy x hx]
  intro x hx
  rcases eq_or_lt_of_le (mem_closedBall_iff_norm.1 hx) with hnorm | hnorm
  · have hxsph : x ∈ Metric.sphere x₀ r := mem_sphere_iff_norm.2 hnorm
    have hnonneg : 0 ≤ (r ^ 2 / 2) * c := by positivity
    linarith [hbdy x hxsph]
  · have hxball : x ∈ Metric.ball x₀ r := mem_ball_iff_norm.2 hnorm
    have hwv : w x ≤ v x :=
      le_of_mongeAmpereMeasure_le_of_le_frontier volume isOpen_ball isBounded_ball hv_conv hw_conv
        (hcl.symm ▸ hv_cont) (hcl.symm ▸ hw_cont) hMA hfr_le hxball
    have hb_ge : -((r ^ 2 / 2) * c) ≤ b x := by
      dsimp only [b]
      rw [mongeAmpereBowl_apply]
      have hsq : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _
      nlinarith
    dsimp only [w] at hwv
    linarith

/-- **Quantitative Monge–Ampère ball barrier comparison estimate.** Let `n ≥ 1`, `r > 0`, `R ≥ 0`,
and let `u, v : ℝⁿ → ℝ` be convex and `C²` on `Metric.ball x₀ r` and continuous on
`Metric.closedBall x₀ r`. If `|mongeAmpereDet u x - mongeAmpereDet v x| ≤ R` on `Metric.ball x₀ r`
and `|u x - v x| ≤ B` on `Metric.sphere x₀ r`, then
`|u x - v x| ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹)` for every `x ∈ Metric.closedBall x₀ r`. -/
theorem abs_sub_le_of_mongeAmpereDet_sub_le_ball {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R B : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ (Metric.ball x₀ r) u)
    (hv_conv : ConvexOn ℝ (Metric.ball x₀ r) v)
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ r))
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball x₀ r))
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ r))
    (hv_cont : ContinuousOn v (Metric.closedBall x₀ r))
    (hdet : ∀ x ∈ Metric.ball x₀ r, |mongeAmpereDet u x - mongeAmpereDet v x| ≤ R)
    (hbdy : ∀ x ∈ Metric.sphere x₀ r, |u x - v x| ≤ B) :
    ∀ x ∈ Metric.closedBall x₀ r, |u x - v x| ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹) := by
  intro x hx
  have h1 : u x - v x ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹) :=
    sub_le_of_mongeAmpereDet_sub_le_ball hn hr hR hu_conv hv_conv hu_cd hv_cd hu_cont hv_cont
      (fun y hy ↦ (abs_le.mp (hdet y hy)).1 |> fun h ↦ by linarith)
      (fun y hy ↦ (abs_le.mp (hbdy y hy)).2) x hx
  have h2 : v x - u x ≤ B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹) :=
    sub_le_of_mongeAmpereDet_sub_le_ball hn hr hR hv_conv hu_conv hv_cd hu_cd hv_cont hu_cont
      (fun y hy ↦ (abs_le.mp (hdet y hy)).2)
      (fun y hy ↦ (abs_le.mp (hbdy y hy)).1 |> fun h ↦ by linarith) x hx
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Planar unit-disk Monge–Ampère barrier comparison estimate.** Specialization of
`abs_sub_le_of_mongeAmpereDet_sub_le_ball` to `n = 2`, `x₀ = 0`, and `r = 1`: if `u, v : ℝ² → ℝ`
are convex and `C²` on the open unit disk, continuous on the closed unit disk, satisfy
`|mongeAmpereDet u x - mongeAmpereDet v x| ≤ R` (`R ≥ 0`) on `Metric.ball 0 1` and
`|u x - v x| ≤ B` on `Metric.sphere 0 1`, then
`|u x - v x| ≤ B + (1 / 2) * Real.sqrt R` on `Metric.closedBall 0 1`. -/
theorem abs_sub_le_of_mongeAmpereDet_sub_le_unitDisk {R B : ℝ} (hR : 0 ≤ R)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_conv : ConvexOn ℝ (Metric.ball 0 1) u)
    (hv_conv : ConvexOn ℝ (Metric.ball 0 1) v)
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1))
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 1))
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hdet : ∀ x ∈ Metric.ball 0 1, |mongeAmpereDet u x - mongeAmpereDet v x| ≤ R)
    (hbdy : ∀ x ∈ Metric.sphere 0 1, |u x - v x| ≤ B) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      |u x - v x| ≤ B + (1 / 2) * Real.sqrt R := by
  intro x hx
  have h := abs_sub_le_of_mongeAmpereDet_sub_le_ball (n := 2) (by omega) zero_lt_one hR
    hu_conv hv_conv hu_cd hv_cd hu_cont hv_cont hdet hbdy x hx
  simpa only [one_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, one_div] using h

/-- **Sharpness of the Monge–Ampère ball barrier bound.** For every `n ≥ 1`, `x₀ ∈ ℝⁿ`, `r : ℝ`,
`R ≥ 0`, and `B ≥ 0`, the zero function `u = 0` and shifted radial bowl
`v x = mongeAmpereBowl (R ^ ((n : ℝ)⁻¹)) x₀ r x - B` satisfy all hypotheses of the ball barrier
estimate and attain exact equality `|u x₀ - v x₀| = B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹)` at the
center `x₀`. -/
theorem exists_eq_ball_barrier_bound {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (Metric.ball x₀ r) u ∧
      ConvexOn ℝ (Metric.ball x₀ r) v ∧
      ContDiffOn ℝ 2 u (Metric.ball x₀ r) ∧
      ContDiffOn ℝ 2 v (Metric.ball x₀ r) ∧
      ContinuousOn u (Metric.closedBall x₀ r) ∧
      ContinuousOn v (Metric.closedBall x₀ r) ∧
      (∀ x ∈ Metric.ball x₀ r, |mongeAmpereDet u x - mongeAmpereDet v x| ≤ R) ∧
      (∀ x ∈ Metric.sphere x₀ r, |u x - v x| ≤ B) ∧
      |u x₀ - v x₀| = B + (r ^ 2 / 2) * R ^ ((n : ℝ)⁻¹) := by
  let c : ℝ := R ^ ((n : ℝ)⁻¹)
  have hc : 0 ≤ c := Real.rpow_nonneg hR _
  have hcn : c ^ n = R := Real.rpow_inv_natCast_pow hR (by omega)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := 0
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ mongeAmpereBowl c x₀ r x - B
  have hu_eq : u = mongeAmpereParaboloid 0 x₀ 0 0 := by
    funext x
    simp [u, mongeAmpereParaboloid_apply]
  have hv_eq : v = mongeAmpereParaboloid c x₀ 0 (-(c / 2 * r ^ 2) - B) := by
    funext x
    simp only [v, mongeAmpereBowl_apply, mongeAmpereParaboloid_apply, zero_apply, add_zero]
    ring
  refine ⟨u, v, convexOn_const 0 (convex_ball x₀ r), ?_, contDiffOn_const, ?_,
    continuousOn_const, ?_, ?_, ?_, ?_⟩
  · rw [hv_eq]
    exact (convexOn_mongeAmpereParaboloid hc x₀ 0 _).subset (subset_univ _) (convex_ball x₀ r)
  · rw [hv_eq]
    exact ((contDiff_mongeAmpereParaboloid c x₀ 0 _).of_le (by simp)).contDiffOn
  · rw [hv_eq]
    exact (contDiff_mongeAmpereParaboloid c x₀ 0 _).continuous.continuousOn
  · intro x _
    rw [hu_eq, hv_eq, mongeAmpereDet_mongeAmpereParaboloid, mongeAmpereDet_mongeAmpereParaboloid,
      zero_pow (by omega), hcn, zero_sub, abs_neg, abs_of_nonneg hR]
  · intro x hx
    simp only [u, v, Pi.zero_apply, mongeAmpereBowl_eq_zero_of_mem_sphere hx, zero_sub, neg_neg,
      abs_of_nonneg hB, le_rfl]
  · have hnonneg : 0 ≤ B + (r ^ 2 / 2) * c := by positivity
    have hdiff : u x₀ - v x₀ = B + (r ^ 2 / 2) * c := by
      simp only [u, v, Pi.zero_apply, mongeAmpereBowl_apply, sub_self, norm_zero]
      ring
    rw [hdiff, abs_of_nonneg hnonneg]

/-- **Sharpness of the convexity hypothesis on the unit disk.** On `EuclideanSpace ℝ (Fin 2)`,
`u = mongeAmpereBowl 1 0 1` and `v = -mongeAmpereBowl 1 0 1` are smooth on the closed unit disk,
agree identically on `Metric.sphere 0 1`, and share the constant Hessian determinant `1` on
`Metric.ball 0 1`, with `u` convex and `v` non-convex, yet `|u 0 - v 0| = 1 > 0`. -/
theorem exists_not_convexOn_violating_unitDisk_barrier :
    ∃ u v : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ (Metric.ball 0 1) u ∧
      ¬ ConvexOn ℝ (Metric.ball 0 1) v ∧
      ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
      ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
      ContinuousOn u (Metric.closedBall 0 1) ∧
      ContinuousOn v (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.ball 0 1, mongeAmpereDet u x = 1 ∧ mongeAmpereDet v x = 1) ∧
      (∀ x ∈ Metric.sphere 0 1, u x = v x) ∧
      |u 0 - v 0| = 1 := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := mongeAmpereBowl 1 0 1
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -mongeAmpereBowl 1 0 1 x
  have hu_eq : u = mongeAmpereParaboloid 1 0 0 (-(1 / 2 * (1 : ℝ) ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid 1 0 1
  have hv_eq : v = mongeAmpereBowl (-1) 0 1 := by
    funext x
    simp only [v, mongeAmpereBowl_apply]
    ring
  have hv_par : v = mongeAmpereParaboloid (-1) 0 0 (-((-1 : ℝ) / 2 * (1 : ℝ) ^ 2)) := by
    rw [hv_eq]
    exact mongeAmpereBowl_eq_mongeAmpereParaboloid (-1) 0 1
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_eq]
    exact (convexOn_mongeAmpereParaboloid zero_le_one 0 0 _).subset (subset_univ _)
      (convex_ball 0 1)
  · intro hv_conv
    let e : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1
    have he_norm : ‖e‖ = 1 / 2 := by
      simp [e, norm_smul, EuclideanSpace.single, PiLp.norm_single]
    have he_mem : e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, he_norm]
      norm_num
    have hne_mem : -e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, norm_neg, he_norm]
      norm_num
    have hmid := hv_conv.2 he_mem hne_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [hcomb] at hmid
    have hv0 : v 0 = 1 / 2 := by
      simp only [v, mongeAmpereBowl_apply, sub_self, norm_zero]
      norm_num
    have hve : v e = 3 / 8 := by
      simp only [v, mongeAmpereBowl_apply, sub_zero, he_norm]
      norm_num
    have hvne : v (-e) = 3 / 8 := by
      simp only [v, mongeAmpereBowl_apply, sub_zero, norm_neg, he_norm]
      norm_num
    rw [hv0, hve, hvne, smul_eq_mul] at hmid
    norm_num at hmid
  · rw [hu_eq]
    exact ((contDiff_mongeAmpereParaboloid 1 0 0 _).of_le (by simp)).contDiffOn
  · rw [hv_par]
    exact ((contDiff_mongeAmpereParaboloid (-1) 0 0 _).of_le (by simp)).contDiffOn
  · rw [hu_eq]
    exact (contDiff_mongeAmpereParaboloid 1 0 0 _).continuous.continuousOn
  · rw [hv_par]
    exact (contDiff_mongeAmpereParaboloid (-1) 0 0 _).continuous.continuousOn
  · intro x _
    rw [hv_eq, mongeAmpereDet_mongeAmpereBowl, mongeAmpereDet_mongeAmpereBowl]
    norm_num
  · intro x hx
    rw [hv_eq, mongeAmpereBowl_eq_zero_of_mem_sphere hx]
    exact mongeAmpereBowl_eq_zero_of_mem_sphere hx
  · simp only [u, v, mongeAmpereBowl_apply, sub_self, norm_zero]
    norm_num

end TauCeti.PDE
