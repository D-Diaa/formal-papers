module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cauchy–Kowalewski Theorem for the Planar Lamé–Navier System

Unconditional proof under standard Lean axioms of the local real-analytic Cauchy–Kowalewski
theorem along a straight
line `{x | x 1 = x₀ 1}` for `L_{λ,μ} u + c u = f` on `EuclideanSpace ℝ (Fin 2)` with values in
`EuclideanSpace ℂ (Fin 2)`. Under strong ellipticity (`IsPlanarStronglyElliptic lam mu`, i.e.
`0 < μ` and `0 < λ + 2 μ`), explicit bivariate power series recursion and an exact binomial majorant
yield existence, Holmgren-type real-analytic uniqueness, and sharp counterexamples.

## Main declarations
- Operator API: `planarPartial_comp_add_left`, `lameNavierOp_comp_add_left`,
  `conormalTraction_comp_add_left`, `analyticOnNhd_planarPartial`, `analyticOnNhd_lameNavierOp`,
  `conormalTraction_add`, `conormalTraction_sub`, `lameNavierOp_add`, `lameNavierOp_sub`,
  `conormalTraction_planarBasis_one_eq_zero_iff`, `conormalTraction_planarBasis_one_eq_iff`.
- Existence & uniqueness: `exists_analytic_cauchyKowalewski_zeroData`,
  `exists_analytic_cauchyKowalewski_zeroData_at`, `exists_analytic_cauchyKowalewski`,
  `exists_analytic_cauchyKowalewski_at`, `eqOn_of_cauchyKowalewski_analytic`,
  `eqOn_of_cauchyKowalewski_analytic_traction`, `eqOn_of_cauchyKowalewski_analytic_at`,
  `eqOn_of_cauchyKowalewski_analytic_traction_at`.
- Witnesses: `cauchyKowalewski_quadratic_witness`, `exists_nonzero_cauchyKowalewski_zero_mu`,
  `exists_nonzero_cauchyKowalewski_zero_pWaveModulus`.
-/

@[expose] public section

namespace Elasticity

open Filter Topology
open scoped ENNReal NNReal ContDiff

/-! ### Translation, Linearity, Analyticity, and Traction Equivalence -/

section OperatorHelpers

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i)

private lemma norm_coordCLM_le (i : Fin 2) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; change ‖(x i : ℂ)‖ ≤ ‖x‖; rw [Complex.norm_real]; exact PiLp.norm_apply_le x i

private lemma norm_planarBasis (i : Fin 2) : ‖planarBasis i‖ = 1 := by
  have : ‖planarBasis i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp
  nlinarith [norm_nonneg (planarBasis i)]

private lemma vec_decomp (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • planarBasis 0 + x 1 • planarBasis 1 := by apply euclideanRealFinTwo_ext <;> simp

private lemma analyticOnNhd_planarVecMk {s : Set (EuclideanSpace ℝ (Fin 2))}
    {u₀ u₁ : EuclideanSpace ℝ (Fin 2) → ℂ} (h0 : AnalyticOnNhd ℝ u₀ s)
    (h1 : AnalyticOnNhd ℝ u₁ s) : AnalyticOnNhd ℝ (fun x ↦ planarVecMk (u₀ x) (u₁ x)) s := by
  let e (i : Fin 2) : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).restrictScalars ℝ
  convert ((e 0).comp_analyticOnNhd h0).add ((e 1).comp_analyticOnNhd h1) using 1
  exact funext fun _ ↦ euclideanFinTwo_ext (by simp [e]) (by simp [e])

private lemma analyticOnNhd_coord {s : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hu : AnalyticOnNhd ℝ u s)
    (i : Fin 2) : AnalyticOnNhd ℝ (fun x ↦ u x i) s :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).comp_analyticOnNhd hu

/-- Translation equivariance of `planarPartial`. -/
lemma planarPartial_comp_add_left (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun z ↦ f (x₀ + z)) y = planarPartial j f (x₀ + y) := by
  rw [planarPartial_def, planarPartial_def, fderiv_comp_add_left]

/-- Translation equivariance of `lameNavierOp`. -/
lemma lameNavierOp_comp_add_left (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    lameNavierOp lam mu (fun z ↦ u (x₀ + z)) y = lameNavierOp lam mu u (x₀ + y) := by
  have hp (k i : Fin 2) : planarPartial k (fun z ↦ u (x₀ + z) i) =
      fun z ↦ planarPartial k (fun w ↦ u w i) (x₀ + z) :=
    funext fun _ ↦ planarPartial_comp_add_left k (fun w ↦ u w i) x₀ _
  have hdiv : planarDiv (fun z ↦ u (x₀ + z)) = fun z ↦ planarDiv u (x₀ + z) := funext fun z ↦ by
    simp only [planarDiv_def, congr_fun (hp 0 0) z, congr_fun (hp 1 1) z]
  ext i; simp only [lameNavierOp_apply, planarScalarLaplacian_def, hdiv, hp 0 i, hp 1 i,
    planarPartial_comp_add_left]

/-- Translation equivariance of `conormalTraction`. -/
lemma conormalTraction_comp_add_left (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu x₀ y : EuclideanSpace ℝ (Fin 2)) :
    conormalTraction lam mu (fun z ↦ u (x₀ + z)) nu y = conormalTraction lam mu u nu (x₀ + y) := by
  have hp (k j : Fin 2) : planarPartial k (fun z ↦ u (x₀ + z) j) y =
      planarPartial k (fun w ↦ u w j) (x₀ + y) :=
    planarPartial_comp_add_left k (fun w ↦ u w j) x₀ y
  ext i; simp only [conormalTraction_apply, Fin.sum_univ_two, cauchyStress_apply, planarDiv_def, hp]

/-- Coordinate partial differentiation preserves `AnalyticOnNhd`. -/
lemma analyticOnNhd_planarPartial (j : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (planarPartial j f) s :=
  (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).comp_analyticOnNhd hf.fderiv

/-- The Lamé–Navier operator preserves `AnalyticOnNhd`. -/
lemma analyticOnNhd_lameNavierOp (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hu : AnalyticOnNhd ℝ u s) :
    AnalyticOnNhd ℝ (lameNavierOp lam mu u) s := by
  let dp := fun j {f} (hf : AnalyticOnNhd ℝ f s) ↦ analyticOnNhd_planarPartial j hf
  have hdiv := (dp 0 (analyticOnNhd_coord hu 0)).add (dp 1 (analyticOnNhd_coord hu 1))
  have hc (i : Fin 2) : AnalyticOnNhd ℝ (fun x ↦ lameNavierOp lam mu u x i) s := by
    have hi := analyticOnNhd_coord hu i
    convert (analyticOnNhd_const.mul ((dp 0 (dp 0 hi)).add (dp 1 (dp 1 hi)))).add
      (analyticOnNhd_const.mul (dp i hdiv)) using 1
    exact funext fun x ↦ lameNavierOp_apply lam mu u x i
  convert analyticOnNhd_planarVecMk (hc 0) (hc 1) using 1
  exact funext fun _ ↦ (planarVecMk_eta _).symm

/-- Pointwise additivity of `conormalTraction` for fields differentiable at `x`. -/
lemma conormalTraction_add (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {nu x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    conormalTraction lam mu (fun y ↦ u y + v y) nu x =
      conormalTraction lam mu u nu x + conormalTraction lam mu v nu x := by
  ext i; fin_cases i <;> simp [conormalTraction_apply, Fin.sum_univ_two, cauchyStress_apply,
    planarDiv_def, planarPartial_add, hu.coord, hv.coord] <;> ring

/-- Pointwise subtractivity of `conormalTraction` for fields differentiable at `x`. -/
lemma conormalTraction_sub (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {nu x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    conormalTraction lam mu (fun y ↦ u y - v y) nu x =
      conormalTraction lam mu u nu x - conormalTraction lam mu v nu x := by
  ext i; fin_cases i <;> simp [conormalTraction_apply, Fin.sum_univ_two, cauchyStress_apply,
    planarDiv_def, planarPartial_sub, hu.coord, hv.coord] <;> ring

private lemma planarPartial_add_nhds (j k : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    planarPartial j (planarPartial k (fun y ↦ f y + g y)) x =
      planarPartial j (planarPartial k f) x + planarPartial j (planarPartial k g) x := by
  rw [planarPartial_congr_nhds j (by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with _ hfy hgy
      exact planarPartial_add k (hfy.differentiableAt (by norm_num))
        (hgy.differentiableAt (by norm_num))),
    planarPartial_add j (hf.differentiableAt_planarPartial k) (hg.differentiableAt_planarPartial k)]

/-- Pointwise additivity of `lameNavierOp` for `C^2` displacement fields. -/
lemma lameNavierOp_add (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lameNavierOp lam mu (fun y ↦ u y + v y) x =
      lameNavierOp lam mu u x + lameNavierOp lam mu v x := by
  have hdiv : planarDiv (fun y ↦ u y + v y) =ᶠ[𝓝 x] fun y ↦ planarDiv u y + planarDiv v y := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with _ huy hvy
    simp [planarDiv_def, planarPartial_add, (huy.coord _).differentiableAt (by norm_num),
      (hvy.coord _).differentiableAt (by norm_num)]; ring
  have hd {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hw : ContDiffAt ℝ 2 w x) :
      DifferentiableAt ℝ (planarDiv w) x :=
    ((hw.coord 0).differentiableAt_planarPartial 0).add
      ((hw.coord 1).differentiableAt_planarPartial 1)
  ext i; simp only [lameNavierOp_apply, PiLp.add_apply, planarScalarLaplacian_def]
  rw [planarPartial_add_nhds 0 0 (hu.coord i) (hv.coord i),
    planarPartial_add_nhds 1 1 (hu.coord i) (hv.coord i), planarPartial_congr_nhds i hdiv,
    planarPartial_add i (hd hu) (hd hv)]; ring

/-- Pointwise subtractivity of `lameNavierOp` for `C^2` displacement fields. -/
lemma lameNavierOp_sub (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lameNavierOp lam mu (fun y ↦ u y - v y) x =
      lameNavierOp lam mu u x - lameNavierOp lam mu v x := by
  have hneg : lameNavierOp lam mu (fun y ↦ -v y) x = -lameNavierOp lam mu v x := by
    have hd : planarDiv (fun y ↦ -v y) = fun y ↦ -planarDiv v y :=
      funext fun _ ↦ by simp [planarDiv_def]; ring
    ext i; simp only [lameNavierOp_apply, PiLp.neg_apply, planarScalarLaplacian_def, hd,
      show ∀ k, planarPartial k (fun y ↦ -v y i) = fun y ↦ -planarPartial k (fun z ↦ v z i) y
        from fun _ ↦ funext fun _ ↦ planarPartial_neg _ _ _, planarPartial_neg]; ring
  rw [show (fun y ↦ u y - v y) = fun y ↦ u y + (fun z ↦ -v z) y from
    funext fun _ ↦ sub_eq_add_neg _ _, lameNavierOp_add lam mu hu hv.neg, hneg, sub_eq_add_neg]

private lemma lameNavierOp_congr_nhds (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hev : u =ᶠ[𝓝 x] v) : lameNavierOp lam mu u x = lameNavierOp lam mu v x := by
  have hc (i : Fin 2) := (hev.mono fun _ h ↦ congr_arg (· i) h).eventually_nhds
  have hdiv : planarDiv u =ᶠ[𝓝 x] planarDiv v := by
    filter_upwards [hc 0, hc 1] with _ h0 h1
    simp only [planarDiv_def, planarPartial_congr_nhds 0 h0, planarPartial_congr_nhds 1 h1]
  ext i; simp only [lameNavierOp_apply, planarScalarLaplacian_def]
  rw [planarPartial_congr_nhds 0 ((hc i).mono fun _ h ↦ planarPartial_congr_nhds 0 h),
    planarPartial_congr_nhds 1 ((hc i).mono fun _ h ↦ planarPartial_congr_nhds 1 h),
    planarPartial_congr_nhds i hdiv]

private lemma planarPartial_eq_deriv_line {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • planarBasis j)) (planarPartial j f x) 0 :=
  (show HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • planarBasis j) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 <| by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (planarBasis j) |>.const_add x

private lemma planarPartial_zero_eq_zero_of_eq_zero_on_line {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ s) (hx1 : x 1 = 0) (hf : DifferentiableAt ℝ f x)
    (hzero : ∀ y ∈ s, y 1 = 0 → f y = 0) : planarPartial 0 f x = 0 := by
  have hgev : (fun t : ℝ ↦ f (x + t • planarBasis 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem ((continuous_const.add (continuous_id.smul continuous_const)
      ).continuousAt.preimage_mem_nhds (hs.mem_nhds (by simpa using hx)))
      fun _ ht ↦ hzero _ ht (by simp [hx1])
  rw [← (planarPartial_eq_deriv_line hf 0).deriv, hgev.deriv_eq]; simp

/-- Under strong ellipticity, if `∂_0 u_0 = ∂_0 u_1 = 0` at `x`, vanishing of the conormal
traction along `e_1` is equivalent to vanishing of `∂_1 u_0` and `∂_1 u_1`. -/
lemma conormalTraction_planarBasis_one_eq_zero_iff {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (ht0 : planarPartial 0 (fun y ↦ u y 0) x = 0) (ht1 : planarPartial 0 (fun y ↦ u y 1) x = 0) :
    conormalTraction lam mu u (planarBasis 1) x = 0 ↔
      planarPartial 1 (fun y ↦ u y 0) x = 0 ∧ planarPartial 1 (fun y ↦ u y 1) x = 0 := by
  have ⟨hmu, hpw⟩ := (isPlanarStronglyElliptic_iff lam mu).mp hell
  have hc0 : conormalTraction lam mu u (planarBasis 1) x 0 =
      (mu : ℂ) * planarPartial 1 (fun y ↦ u y 0) x := by
    simp [conormalTraction_apply, Fin.sum_univ_two, cauchyStress_apply, ht1]
  have hc1 : conormalTraction lam mu u (planarBasis 1) x 1 =
      ((lam + 2 * mu : ℝ) : ℂ) * planarPartial 1 (fun y ↦ u y 1) x := by
    simp [conormalTraction_apply, Fin.sum_univ_two, cauchyStress_apply, planarDiv_def, ht0]; ring
  have hzero : conormalTraction lam mu u (planarBasis 1) x = 0 ↔
      conormalTraction lam mu u (planarBasis 1) x 0 = 0 ∧
      conormalTraction lam mu u (planarBasis 1) x 1 = 0 :=
    ⟨fun h ↦ ⟨by rw [h]; rfl, by rw [h]; rfl⟩, fun ⟨h0, h1⟩ ↦ euclideanFinTwo_ext h0 h1⟩
  rw [hzero, hc0, hc1, mul_eq_zero, mul_eq_zero]
  simp only [Complex.ofReal_ne_zero.mpr hmu.ne', Complex.ofReal_ne_zero.mpr hpw.ne', false_or]

/-- Under strong ellipticity, for differentiable fields agreeing on `{y 1 = 0} ∩ s` (`s` open),
equality of conormal tractions along `e_1` at `x` is equivalent to equality of normal partials. -/
lemma conormalTraction_planarBasis_one_eq_iff {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ s) (hx1 : x 1 = 0)
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x)
    (hval : ∀ y ∈ s, y 1 = 0 → w₁ y = w₂ y) :
    conormalTraction lam mu w₁ (planarBasis 1) x = conormalTraction lam mu w₂ (planarBasis 1) x ↔
      planarPartial 1 (fun y ↦ w₁ y 0) x = planarPartial 1 (fun y ↦ w₂ y 0) x ∧
      planarPartial 1 (fun y ↦ w₁ y 1) x = planarPartial 1 (fun y ↦ w₂ y 1) x := by
  have hz (i : Fin 2) : planarPartial 0 (fun y ↦ (w₁ y - w₂ y) i) x = 0 :=
    planarPartial_zero_eq_zero_of_eq_zero_on_line hs hx hx1 ((hw₁.sub hw₂).coord i)
      fun y hy hy1 ↦ by simp [hval y hy hy1]
  rw [← sub_eq_zero, ← conormalTraction_sub lam mu hw₁ hw₂,
    conormalTraction_planarBasis_one_eq_zero_iff hell (hz 0) (hz 1)]
  simp only [PiLp.sub_apply, planarPartial_sub 1 (hw₁.coord 0) (hw₂.coord 0),
    planarPartial_sub 1 (hw₁.coord 1) (hw₂.coord 1), sub_eq_zero]

end OperatorHelpers

/-! ### Bivariate Power Series Infrastructure -/

section BivariateSeries

private def bivarTerm (a : ℕ → ℕ → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a (n - k) k * ((x 0 : ℂ) ^ (n - k) * (x 1 : ℂ) ^ k)

private noncomputable def bivarVal (a : ℕ → ℕ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' n : ℕ, bivarTerm a n x

private def diff0 (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ := ((j + 1 : ℕ) : ℂ) * a (j + 1) k

private def diff1 (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ := ((k + 1 : ℕ) : ℂ) * a j (k + 1)

private def HasSeriesBound (a : ℕ → ℕ → ℂ) (r : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ B > 0, r * B < 1 ∧ ∀ n, ∑ k ∈ Finset.range (n + 1), ‖a (n - k) k‖ ≤ C * B ^ n

variable {a b : ℕ → ℕ → ℂ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}

private lemma hsb_add (ha : HasSeriesBound a r) (hb : HasSeriesBound b r) :
    HasSeriesBound (fun j k ↦ a j k + b j k) r := by
  rcases ha with ⟨C₁, hC₁, B₁, hB₁, hlt₁, hbd₁⟩; rcases hb with ⟨C₂, hC₂, B₂, hB₂, hlt₂, hbd₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max B₁ B₂, lt_max_of_lt_left hB₁,
    by rcases max_cases B₁ B₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm, hlt₁, hlt₂], fun n ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₁.le (le_max_left B₁ B₂) n) hC₁
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₂.le (le_max_right B₁ B₂) n) hC₂
  exact ((Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _).trans_eq Finset.sum_add_distrib).trans
    (by linarith [hbd₁ n, hbd₂ n])

private lemma hsb_mul (c : ℂ) (ha : HasSeriesBound a r) :
    HasSeriesBound (fun j k ↦ c * a j k) r := by
  rcases ha with ⟨C, hC, B, hB, hlt, hbd⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, B, hB, hlt, fun n ↦ ?_⟩
  simpa [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (hbd n) (norm_nonneg c)

private lemma hsb_of_shift (hr : 0 < r) (ha : HasSeriesBound a r)
    (hstep : ∀ n, ∑ k ∈ Finset.range (n + 1), ‖b (n - k) k‖ ≤
      ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 2), ‖a (n + 1 - k) k‖) :
    HasSeriesBound b r := by
  rcases ha with ⟨C, hC, B, hB, hlt, hbd⟩
  have hBr : B < r⁻¹ := by simpa [one_div] using (lt_div_iff₀ hr).mpr (by linarith : B * r < 1)
  let B' : ℝ := (B + r⁻¹) / 2; have hBB' : B < B' := by dsimp [B']; linarith
  have hB'lt : r * B' < 1 := by
    have := mul_lt_mul_of_pos_left (show B' < r⁻¹ by dsimp [B']; linarith) hr
    rwa [mul_inv_cancel₀ hr.ne'] at this
  let t : ℝ := B' / B - 1; have ht : 0 < t := sub_pos.mpr ((one_lt_div hB).mpr hBB')
  refine ⟨C * (t⁻¹ * B'), by positivity, B', hB.trans hBB', hB'lt, fun n ↦ ?_⟩
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ t) (n + 1)
  rw [show 1 + t = B' / B by dsimp [t]; ring] at hbern
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ t⁻¹ * (B' / B) ^ (n + 1) :=
    ((le_inv_mul_iff₀ ht).mpr (by linarith)).trans_eq (by ring)
  have hpow : ((n + 1 : ℕ) : ℝ) * B ^ (n + 1) ≤ t⁻¹ * B' * B' ^ n :=
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hB.le _)).trans_eq
      (by rw [div_pow, pow_succ B']; field_simp [hB.ne'])
  exact ((hstep n).trans (mul_le_mul_of_nonneg_left (hbd (n + 1)) (by positivity))).trans <| by
    have := mul_le_mul_of_nonneg_left hpow hC; linarith

private lemma hsb_diff0 (hr : 0 < r) (ha : HasSeriesBound a r) : HasSeriesBound (diff0 a) r :=
  hsb_of_shift hr ha fun n ↦ (show _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1),
      ‖a (n + 1 - k) k‖ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [diff0, norm_mul, Complex.norm_natCast, show n - k + 1 = n + 1 - k by omega]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by
      rw [Finset.sum_range_succ (n := n + 1)]; exact le_add_of_nonneg_right (norm_nonneg _))
      (by positivity))

private lemma hsb_diff1 (hr : 0 < r) (ha : HasSeriesBound a r) : HasSeriesBound (diff1 a) r :=
  hsb_of_shift hr ha fun n ↦ (show _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1),
      ‖a (n - k) (k + 1)‖ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [diff1, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by
      rw [Finset.sum_range_succ' (n := n + 1)]; simp only [Nat.succ_sub_succ]
      exact le_add_of_nonneg_right (norm_nonneg _)) (by positivity))

private lemma norm_bivarTerm_le (a : ℕ → ℕ → ℂ) (n : ℕ) (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) :
    ‖bivarTerm a n x‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖a (n - k) k‖) * r ^ n := by
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc (i : Fin 2) : ‖(x i : ℂ)‖ ≤ r := by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le x i).trans hx
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc 0) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hc 1) _) (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hkn])) (norm_nonneg _)

private lemma hsb_summable (hr : 0 < r) (ha : HasSeriesBound a r) (hx : x ∈ Metric.ball 0 r) :
    Summable fun n ↦ bivarTerm a n x := by
  rcases ha with ⟨C, hC, B, hB, hlt, hbd⟩
  have hn : ‖x‖ ≤ r := (show ‖x‖ < r by simpa [Metric.mem_ball] using hx).le
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hlt).mul_left C)
    fun n ↦ ((norm_bivarTerm_le a n hr.le hn).trans
      (mul_le_mul_of_nonneg_right (hbd n) (by positivity))).trans_eq (by rw [mul_pow]; ring)

private lemma bivarVal_add (hr : 0 < r) (ha : HasSeriesBound a r) (hb : HasSeriesBound b r)
    (hx : x ∈ Metric.ball 0 r) :
    bivarVal (fun j k ↦ a j k + b j k) x = bivarVal a x + bivarVal b x := by
  simpa only [bivarVal, bivarTerm, add_mul, Finset.sum_add_distrib] using
    (hsb_summable hr ha hx).tsum_add (hsb_summable hr hb hx)

private lemma bivarVal_const_mul (c : ℂ) (hr : 0 < r) (ha : HasSeriesBound a r)
    (hx : x ∈ Metric.ball 0 r) : bivarVal (fun j k ↦ c * a j k) x = c * bivarVal a x := by
  have ht (n : ℕ) : bivarTerm (fun j k ↦ c * a j k) n x = c * bivarTerm a n x := by
    simp only [bivarTerm, mul_assoc, Finset.mul_sum]
  simp only [bivarVal, ht]; exact (hsb_summable hr ha hx).tsum_const_smul c

private lemma bivarVal_zero_eval (a : ℕ → ℕ → ℂ) : bivarVal a 0 = a 0 0 := by
  rw [bivarVal, tsum_eq_single 0]
  · simp [bivarTerm]
  · exact fun _ hn ↦ Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = 0 <;> simp [hk, zero_pow, hn]

private lemma bivarVal_eq_zero_on_line (ha0 : ∀ j, a j 0 = 0) (hx1 : x 1 = 0) :
    bivarVal a x = 0 := by
  have ht (n : ℕ) : bivarTerm a n x = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rcases k with _ | k <;> simp [ha0, hx1]
  simp [bivarVal, ht]

private noncomputable def monoCMM (n k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
    fun i : Fin n ↦ if i.1 < k then coordCLM 1 else coordCLM 0

private lemma norm_monoCMM_le (n k : ℕ) : ‖monoCMM n k‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
  simpa using (show ∏ i : Fin n, ‖if i.1 < k then coordCLM 1 else coordCLM 0‖ ≤
      ∏ _i : Fin n, (1 : ℝ) by gcongr with i; split_ifs <;> exact norm_coordCLM_le _)

private lemma prod_ite_lt_eq (n k : ℕ) (hk : k ≤ n) (z₀ z₁ : ℂ) :
    (∏ i : Fin n, if i.1 < k then z₁ else z₀) = z₀ ^ (n - k) * z₁ ^ k := by
  induction n with
  | zero => have h0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst h0; simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_last, Fin.val_castSucc]
    by_cases hkn : k ≤ n
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hkn), ih hkn,
        show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    · have hkeq : k = n + 1 := by omega
      subst hkeq; simp [Finset.prod_const, pow_succ]

private noncomputable def bivarFMS (a : ℕ → ℕ → ℂ) :
    FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) ℂ :=
  fun n ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) k • monoCMM n k

private lemma bivarFMS_apply_diag (a : ℕ → ℕ → ℂ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    bivarFMS a n (fun _ ↦ x) = bivarTerm a n x := by
  simp only [bivarFMS, bivarTerm, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ congr_arg (a (n - k) k * ·) ?_
  simp only [monoCMM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,
    show (fun i : Fin n ↦ (if i.1 < k then coordCLM 1 else coordCLM 0) x) =
      fun i : Fin n ↦ if i.1 < k then (x 1 : ℂ) else (x 0 : ℂ) from
        funext fun i ↦ by split_ifs <;> rfl]
  exact prod_ite_lt_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (x 0 : ℂ) (x 1 : ℂ)

private lemma hsb_analyticOnNhd (hr : 0 < r) (ha : HasSeriesBound a r) :
    AnalyticOnNhd ℝ (bivarVal a) (Metric.ball 0 r) := by
  rcases ha with ⟨C, hC, B, hB, hlt, hbd⟩
  let q := bivarFMS a; let r₀ : ℝ≥0 := ⟨B⁻¹, inv_nonneg.mpr hB.le⟩
  have hqn (n : ℕ) : ‖q n‖ ≤ C * B ^ n := (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_monoCMM_le n k)).trans
      (hbd n)
  have hrad : (r₀ : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound C fun n ↦
    (mul_le_mul_of_nonneg_right (hqn n) (pow_nonneg (inv_nonneg.mpr hB.le) n)).trans_eq
      (by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, mul_one])
  rw [show bivarVal a = q.sum from
    funext fun y ↦ tsum_congr fun n ↦ (bivarFMS_apply_diag a n y).symm]
  refine q.analyticOnNhd.mono fun y hy ↦ ?_
  rw [Metric.mem_eball, edist_dist]
  have hinv : r < B⁻¹ := by simpa [one_div] using (lt_div_iff₀ hB).mpr (by linarith : r * B < 1)
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (Metric.mem_ball.mp hy)).trans_le <|
    (ENNReal.ofReal_le_ofReal hinv.le).trans <| by
      rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hB.le)]; exact hrad

private lemma hsb_partial_of_deriv {da : ℕ → ℕ → ℂ} (hr : 0 < r)
    (ha : HasSeriesBound a r) (hda : HasSeriesBound da r) (j : Fin 2) (hx : x ∈ Metric.ball 0 r)
    (hd : ∀ n t, HasDerivAt (fun s : ℝ ↦ bivarTerm a n (x + s • planarBasis j))
      (match n with | 0 => 0 | m + 1 => bivarTerm da m (x + t • planarBasis j)) t) :
    planarPartial j (bivarVal a) x = bivarVal da x := by
  let δ : ℝ := r - ‖x‖; have hδ : 0 < δ := sub_pos.mpr (by simpa [Metric.mem_ball] using hx)
  rcases hda with ⟨C, hC, B, hB, hlt, hbd⟩
  let u : ℕ → ℝ := fun | 0 => 0 | m + 1 => C * (r * B) ^ m
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
  have hbm : ∀ n t, t ∈ Metric.ball (0 : ℝ) δ →
      ‖match n with | 0 => 0 | m + 1 => bivarTerm da m (x + t • planarBasis j)‖ ≤ u n := by
    intro n t ht; rcases n with _ | m
    · simp [u]
    · have htn : ‖x + t • planarBasis j‖ ≤ r := (norm_add_le _ _).trans (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [norm_smul, Real.norm_eq_abs, norm_planarBasis, mul_one]; dsimp [δ] at ht; linarith)
      exact ((norm_bivarTerm_le da m hr.le htn).trans
        (mul_le_mul_of_nonneg_right (hbd m) (pow_nonneg hr.le m))).trans_eq
        (by dsimp [u]; rw [mul_pow]; ring)
  have h1 := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) δ).isPreconnected (fun n t _ ↦ hd n t) hbm (Metric.mem_ball_self hδ)
    (by simpa using hsb_summable hr ha hx) (Metric.mem_ball_self hδ)
  have hsum : Summable fun n ↦
      match n with | 0 => (0 : ℂ) | m + 1 => bivarTerm da m (x + (0 : ℝ) • planarBasis j) :=
    Summable.of_norm_bounded hu fun n ↦ hbm n 0 (Metric.mem_ball_self hδ)
  exact ((planarPartial_eq_deriv_line (hsb_analyticOnNhd hr ha x hx).differentiableAt j).unique
    h1).trans (by rw [hsum.tsum_eq_zero_add]; simp [bivarVal])

private lemma hasDerivAt_ofReal_add_pow (a₀ : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((a₀ + s : ℝ) : ℂ) ^ m)
      (((m : ℕ) : ℂ) * ((a₀ + t : ℝ) : ℂ) ^ (m - 1)) t := by
  have hbase : HasDerivAt (fun s : ℝ ↦ ((a₀ + s : ℝ) : ℂ)) 1 t := by
    simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt (x := a₀ + t)).comp_hasDerivAt t
      ((hasDerivAt_id t).const_add a₀)
  simpa [mul_one] using hbase.fun_pow m

private lemma hsb_partial0 (hr : 0 < r) (ha : HasSeriesBound a r) (hx : x ∈ Metric.ball 0 r) :
    planarPartial 0 (bivarVal a) x = bivarVal (diff0 a) x := by
  refine hsb_partial_of_deriv hr ha (hsb_diff0 hr ha) 0 hx fun n t ↦ ?_
  rcases n with _ | n
  · simpa [bivarTerm] using hasDerivAt_const t (a 0 0)
  · rw [show (fun s : ℝ ↦ bivarTerm a (n + 1) (x + s • planarBasis 0)) = fun s ↦
        ∑ k ∈ Finset.range (n + 2), a (n + 1 - k) k * (((x 0 + s : ℝ) : ℂ) ^ (n + 1 - k) *
          (x 1 : ℂ) ^ k) from funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp]
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 2)) ↦
      ((hasDerivAt_ofReal_add_pow (x 0) (n + 1 - k) t).mul_const ((x 1 : ℂ) ^ k)).const_mul
        (a (n + 1 - k) k) using 1
    rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
      add_zero, bivarTerm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, show (n - k) + 1 - 1 = n - k by omega]
    simp [diff0]; ring

private lemma hsb_partial1 (hr : 0 < r) (ha : HasSeriesBound a r) (hx : x ∈ Metric.ball 0 r) :
    planarPartial 1 (bivarVal a) x = bivarVal (diff1 a) x := by
  refine hsb_partial_of_deriv hr ha (hsb_diff1 hr ha) 1 hx fun n t ↦ ?_
  rcases n with _ | n
  · simpa [bivarTerm] using hasDerivAt_const t (a 0 0)
  · rw [show (fun s : ℝ ↦ bivarTerm a (n + 1) (x + s • planarBasis 1)) = fun s ↦
        ∑ k ∈ Finset.range (n + 2), a (n + 1 - k) k * ((x 0 : ℂ) ^ (n + 1 - k) *
          ((x 1 + s : ℝ) : ℂ) ^ k) from funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp]
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 2)) ↦
      ((hasDerivAt_ofReal_add_pow (x 1) k t).const_mul ((x 0 : ℂ) ^ (n + 1 - k))).const_mul
        (a (n + 1 - k) k) using 1
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, bivarTerm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.succ_sub_succ, Nat.add_one_sub_one]; simp [diff1]; ring

private lemma hsb_coeff_zero_on_line (hr : 0 < r) (ha : HasSeriesBound a r)
    (hzero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, y 1 = 0 → bivarVal a y = 0) :
    ∀ j : ℕ, a j 0 = 0 := fun j ↦ by
  induction j generalizing a with
  | zero => rw [← bivarVal_zero_eval a]; exact hzero 0 (Metric.mem_ball_self hr) rfl
  | succ j ih =>
    have hstep := ih (hsb_diff0 hr ha) fun y hy hy1 ↦ by
      rw [← hsb_partial0 hr ha hy]
      exact planarPartial_zero_eq_zero_of_eq_zero_on_line Metric.isOpen_ball hy hy1
        (hsb_analyticOnNhd hr ha y hy).differentiableAt hzero
    exact (mul_eq_zero.mp hstep).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)

private lemma hsb_coeff_zero_ball (hr : 0 < r) (ha : HasSeriesBound a r)
    (hzero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, bivarVal a y = 0) :
    ∀ j k : ℕ, a j k = 0 := fun j k ↦ by
  induction k generalizing a with
  | zero => exact hsb_coeff_zero_on_line hr ha (fun y hy _ ↦ hzero y hy) j
  | succ k ih =>
    have hstep := ih (hsb_diff1 hr ha) fun y hy ↦ by
      rw [← hsb_partial1 hr ha hy, planarPartial_congr_nhds 1
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hzero), planarPartial_const]
    exact (mul_eq_zero.mp hstep).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)

private noncomputable def fmsBivarCoeff
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) ℂ) (j k : ℕ) : ℂ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (j + k))),
    p (j + k) (fun i ↦ if i ∈ S then planarBasis 1 else planarBasis 0)

private lemma multilin_diag_expand (n : ℕ)
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    m (fun _ ↦ x) = ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        m (fun i ↦ if i ∈ S then planarBasis 1 else planarBasis 0)) *
      ((x 0 : ℂ) ^ (n - k) * (x 1 : ℂ) ^ k) := by
  classical
  rw [show (fun _ : Fin n ↦ x) = (fun _ ↦ x 1 • planarBasis 1) + (fun _ ↦ x 0 • planarBasis 0)
    from funext fun _ ↦ (vec_decomp x).trans (add_comm _ _)]
  change m.toMultilinearMap ((fun _ ↦ x 1 • planarBasis 1) + fun _ ↦ x 0 • planarBasis 0) = _
  rw [m.toMultilinearMap.map_add_univ]
  have ht (S : Finset (Fin n)) :
      m.toMultilinearMap (S.piecewise (fun _ ↦ x 1 • planarBasis 1)
        (fun _ ↦ x 0 • planarBasis 0)) =
        m (fun i ↦ if i ∈ S then planarBasis 1 else planarBasis 0) *
          ((x 0 : ℂ) ^ (n - S.card) * (x 1 : ℂ) ^ S.card) := by
    rw [show S.piecewise (fun _ ↦ x 1 • planarBasis 1) (fun _ ↦ x 0 • planarBasis 0) =
        fun i ↦ (if i ∈ S then x 1 else x 0) • (if i ∈ S then planarBasis 1 else planarBasis 0)
      from funext fun i ↦ by by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi],
      m.toMultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show Finset.univ.filter (· ∈ S) = S by ext; simp,
      show Finset.univ.filter (· ∉ S) = Sᶜ by ext; simp,
      Finset.card_compl, Fintype.card_fin, mul_comm (x 1 ^ _), Complex.real_smul]
    push_cast; change _ * m _ = _; ring
  simp_rw [ht]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) ↦ S.card)
    (t := Finset.range (n + 1)) fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) by ext; simp [Finset.mem_powersetCard],
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

private lemma exists_bivarCoeff_of_analyticAt {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ (a : ℕ → ℕ → ℂ) (s M : ℝ), 0 < s ∧ 0 ≤ M ∧
      (∀ j k, ‖a j k‖ ≤ M * ((j + k).choose k : ℝ) * (s⁻¹) ^ j * (s⁻¹) ^ k) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s, f x = bivarVal a x) := by
  rcases hf with ⟨p, r₀, hp⟩
  obtain ⟨s_nn, hs_pos, hs_lt⟩ : ∃ s_nn : ℝ≥0, 0 < s_nn ∧ (s_nn : ℝ≥0∞) < r₀ := by
    by_cases htop : r₀ = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · have hp0 := ENNReal.toNNReal_pos hp.r_pos.ne' htop
      exact ⟨r₀.toNNReal / 2, half_pos hp0, (ENNReal.coe_lt_coe.mpr (half_lt_self hp0)).trans_eq
        (ENNReal.coe_toNNReal htop)⟩
  have hs' : (0 : ℝ) < (s_nn : ℝ) := hs_pos
  obtain ⟨M, hMpos, hM⟩ := p.norm_mul_pow_le_of_lt_radius (hs_lt.trans_le hp.r_le)
  refine ⟨fmsBivarCoeff p, (s_nn : ℝ), M, hs', hMpos.le, fun j k ↦ ?_, fun x hx ↦ ?_⟩
  · have hnf : ‖fmsBivarCoeff p j k‖ ≤ ((j + k).choose k : ℝ) * ‖p (j + k)‖ :=
      ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ ((p (j + k)).le_opNorm _).trans_eq <|
        by rw [Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> exact norm_planarBasis _,
            mul_one]).trans_eq (by simp [Finset.card_powersetCard])
    have hpn : ‖p (j + k)‖ ≤ M * ((s_nn : ℝ)⁻¹) ^ (j + k) := by
      rw [inv_pow]; exact (le_mul_inv_iff₀ (pow_pos hs' (j + k))).mpr (hM (j + k))
    exact (hnf.trans (mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg _))).trans_eq
      (by rw [pow_add]; ring)
  · have hx_eb : x ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 2)) r₀ := by
      rw [Metric.mem_eball, edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff hs').mpr (Metric.mem_ball.mp hx)).trans
        (by rw [ENNReal.ofReal_coe_nnreal]; exact hs_lt)
    have hsum := hp.sum hx_eb; rw [zero_add] at hsum
    rw [hsum, FormalMultilinearSeries.sum, bivarVal]
    refine tsum_congr fun n ↦ by
      rw [multilin_diag_expand n (p n) x, bivarTerm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, (Nat.sub_add_cancel
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm⟩
      rw [Nat.add_sub_cancel]; rfl

private lemma hsb_of_binomial_bound {K α β : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hβ : 0 < β)
    (hbd : ∀ j k, ‖a j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k)
    (hr : r * (α + β) < 1) : HasSeriesBound a r := ⟨K, hK, α + β, add_pos hα hβ, hr, fun n ↦
  calc ∑ k ∈ Finset.range (n + 1), ‖a (n - k) k‖
      ≤ ∑ k ∈ Finset.range (n + 1), K * (n.choose k : ℝ) * α ^ (n - k) * β ^ k :=
        Finset.sum_le_sum fun k hk ↦ by
          have := hbd (n - k) k
          rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] at this
    _ = K * ∑ k ∈ Finset.range (n + 1), β ^ k * α ^ (n - k) * (n.choose k : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = K * (α + β) ^ n := by rw [← add_pow β α n, add_comm β α]⟩

end BivariateSeries

/-! ### Recursive Coefficient Construction and Exact Binomial Majorant -/

section MajorantRecursion

private def lameCoeff0 (lam mu c : ℝ) (a₀ a₁ : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (mu : ℂ) * (diff0 (diff0 a₀) j k + diff1 (diff1 a₀) j k) +
    ((lam + mu : ℝ) : ℂ) * (diff0 (diff0 a₀) j k + diff0 (diff1 a₁) j k) + (c : ℂ) * a₀ j k

private def lameCoeff1 (lam mu c : ℝ) (a₀ a₁ : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (mu : ℂ) * (diff0 (diff0 a₁) j k + diff1 (diff1 a₁) j k) +
    ((lam + mu : ℝ) : ℂ) * (diff1 (diff0 a₀) j k + diff1 (diff1 a₁) j k) + (c : ℂ) * a₁ j k

private lemma choose_ident_two (j k : ℕ) :
    (j + 1) * (k + 1) * (j + 1 + (k + 1)).choose (k + 1) =
      (k + 2) * (k + 1) * (j + (k + 2)).choose (k + 2) := by
  have h := Nat.choose_succ_right_eq (j + k + 2) (k + 1)
  rw [show j + k + 2 - (k + 1) = j + 1 by omega] at h
  rw [show j + 1 + (k + 1) = j + k + 2 by omega, show j + (k + 2) = j + k + 2 by omega]
  zify at h ⊢; linear_combination -(k + 1 : ℤ) * h

private lemma choose_ident_one (j k : ℕ) :
    (j + 2) * (j + 1) * (j + 2 + k).choose k =
      (k + 2) * (k + 1) * (j + (k + 2)).choose (k + 2) := by
  have h2 := Nat.choose_succ_right_eq (j + k + 2) k
  rw [show j + k + 2 - k = j + 2 by omega] at h2
  have h3 := choose_ident_two j k
  rw [show j + 2 + k = j + k + 2 by omega, show j + (k + 2) = j + k + 2 by omega]
  rw [show j + 1 + (k + 1) = j + k + 2 by omega, show j + (k + 2) = j + k + 2 by omega] at h3
  zify at h2 h3 ⊢; linear_combination -(j + 1 : ℤ) * h2 + h3

private lemma choose_le_add_two (j k : ℕ) : (j + k).choose k ≤ (j + (k + 2)).choose (k + 2) :=
  (((Nat.le_add_right _ _).trans_eq (Nat.choose_succ_succ (j + k) k).symm).trans
    ((Nat.le_add_right _ _).trans_eq (Nat.choose_succ_succ (j + k + 1) (k + 1)).symm)).trans_eq
    (by congr 1)

private noncomputable def ckCoeffPair (lam mu c : ℝ) (F₀ F₁ : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ × ℂ
  | 0, _ | 1, _ => (0, 0)
  | k + 2, j =>
    let p := ckCoeffPair lam mu c F₀ F₁ k; let q := ckCoeffPair lam mu c F₀ F₁ (k + 1)
    let kfac : ℂ := ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)
    let jfac : ℂ := ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)
    let mfac : ℂ := ((j + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)
    ((kfac * (mu : ℂ))⁻¹ * (F₀ j k - (c : ℂ) * (p j).1 - ((lam + 2 * mu : ℝ) : ℂ) * jfac *
        (p (j + 2)).1 - ((lam + mu : ℝ) : ℂ) * mfac * (q (j + 1)).2),
     (kfac * ((lam + 2 * mu : ℝ) : ℂ))⁻¹ * (F₁ j k - (c : ℂ) * (p j).2 -
        (mu : ℂ) * jfac * (p (j + 2)).2 - ((lam + mu : ℝ) : ℂ) * mfac * (q (j + 1)).1))

private noncomputable def ckCoeff0 (lam mu c : ℝ) (F₀ F₁ : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (ckCoeffPair lam mu c F₀ F₁ k j).1

private noncomputable def ckCoeff1 (lam mu c : ℝ) (F₀ F₁ : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (ckCoeffPair lam mu c F₀ F₁ k j).2

private lemma ckCoeff_pde {lam mu : ℝ} (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ)
    (F₀ F₁ : ℕ → ℕ → ℂ) (j k : ℕ) :
    lameCoeff0 lam mu c (ckCoeff0 lam mu c F₀ F₁) (ckCoeff1 lam mu c F₀ F₁) j k = F₀ j k ∧
    lameCoeff1 lam mu c (ckCoeff0 lam mu c F₀ F₁) (ckCoeff1 lam mu c F₀ F₁) j k = F₁ j k := by
  have ⟨hmu, hpw⟩ := (isPlanarStronglyElliptic_iff lam mu).mp hell
  have hcan {d : ℝ} (hd : 0 < d) (z : ℂ) : (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (d : ℂ)) *
      ((((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (d : ℂ))⁻¹ * z) = z := by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero
      (by exact_mod_cast Nat.succ_ne_zero (k + 1)) (by exact_mod_cast Nat.succ_ne_zero k))
      (Complex.ofReal_ne_zero.mpr hd.ne')), one_mul]
  let a₀ := ckCoeff0 lam mu c F₀ F₁; let a₁ := ckCoeff1 lam mu c F₀ F₁
  refine ⟨?_, ?_⟩
  · have h := hcan hmu (F₀ j k - (c : ℂ) * a₀ j k - ((lam + 2 * mu : ℝ) : ℂ) *
      (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) * a₀ (j + 2) k -
      ((lam + mu : ℝ) : ℂ) * (((j + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)) * a₁ (j + 1) (k + 1))
    change _ * a₀ j (k + 2) = _ at h
    simp only [lameCoeff0, diff0, diff1, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h ⊢; linear_combination h
  · have h := hcan hpw (F₁ j k - (c : ℂ) * a₁ j k - (mu : ℂ) *
      (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) * a₁ (j + 2) k -
      ((lam + mu : ℝ) : ℂ) * (((j + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)) * a₀ (j + 1) (k + 1))
    change _ * a₁ j (k + 2) = _ at h
    simp only [lameCoeff1, diff0, diff1, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h ⊢; linear_combination h

private lemma ckCoeff_majorant_step {K α β m A denom c cxx cxy : ℝ} {j k : ℕ}
    {fz z0 z2 z11 : ℂ} (hK : 0 ≤ K) (hα : 1 ≤ α) (hβ : α ≤ β) (hm : 0 < m) (hmd : m ≤ denom)
    (hA : 0 ≤ A) (hβ_big : 1 + |c| + A * α ^ 2 + A * α ≤ m * β)
    (hf : ‖fz‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * α ^ k)
    (ha0 : ‖z0‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k)
    (ha02 : ‖z2‖ ≤ K * ((j + 2 + k).choose k : ℝ) * α ^ (j + 2) * β ^ k)
    (ha11 : ‖z11‖ ≤ K * ((j + 1 + (k + 1)).choose (k + 1) : ℝ) * α ^ (j + 1) * β ^ (k + 1))
    (hxx : |cxx| ≤ A) (hxy : |cxy| ≤ A) :
    ‖(((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (denom : ℂ))⁻¹ *
      (fz - (c : ℂ) * z0 - (cxx : ℂ) * (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) * z2 -
        (cxy : ℂ) * (((j + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)) * z11)‖ ≤
      K * ((j + (k + 2)).choose (k + 2) : ℝ) * α ^ j * β ^ (k + 2) := by
  have hαp : 0 < α := zero_lt_one.trans_le hα; have hβp : 0 < β := hαp.trans_le hβ
  have hd : 0 < denom := hm.trans_le hmd
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, inv_mul_le_iff₀ (by positivity)]
  let C2 : ℝ := ((j + (k + 2)).choose (k + 2) : ℝ)
  let fac : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  let S : ℝ := fac * K * C2 * α ^ j * β ^ (k + 1)
  have hC : ((j + k).choose k : ℝ) ≤ C2 := Nat.cast_le.mpr (choose_le_add_two j k)
  have hfac : 1 ≤ fac := by
    have h2 : (1 : ℝ) ≤ (k + 2 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    dsimp [fac]; nlinarith
  have hβ_pow : β ^ k ≤ β ^ (k + 1) := by
    rw [pow_succ]; nlinarith [hα.trans hβ, pow_nonneg hβp.le k]
  have hid1 : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((j + 2 + k).choose k : ℝ) = fac * C2 := by
    dsimp [fac, C2]; exact_mod_cast choose_ident_one j k
  have hid2 : ((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
      ((j + 1 + (k + 1)).choose (k + 1) : ℝ) = fac * C2 := by
    dsimp [fac, C2]; exact_mod_cast choose_ident_two j k
  have hB : 0 ≤ K * C2 * α ^ j * β ^ (k + 1) := by positivity
  have ht1 : ‖fz‖ ≤ S := (hf.trans (by
    gcongr; exact (pow_le_pow_left₀ hαp.le hβ k).trans hβ_pow)).trans
    ((le_mul_of_one_le_left hB hfac).trans_eq (by dsimp [S]; ring))
  have ht2 : ‖(c : ℂ) * z0‖ ≤ |c| * S := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
      ((ha0.trans (by gcongr)).trans ((le_mul_of_one_le_left hB hfac).trans_eq
        (by dsimp [S]; ring))) (abs_nonneg c)
  have ht3 : ‖(cxx : ℂ) * (((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) * z2‖ ≤ (A * α ^ 2) * S := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    refine (show _ ≤ A * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
        (K * ((j + 2 + k).choose k : ℝ) * α ^ (j + 2) * β ^ k) by gcongr).trans ?_
    calc _ = A * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((j + 2 + k).choose k : ℝ)) *
            K * (α ^ j * α ^ 2) * β ^ k := by rw [pow_add]; ring
      _ ≤ (A * α ^ 2) * S := by
          rw [hid1]; exact (mul_le_mul_of_nonneg_left hβ_pow (by positivity)).trans_eq
            (by dsimp [S]; ring)
  have ht4 : ‖(cxy : ℂ) * (((j + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ)) * z11‖ ≤ (A * α) * S := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact (show _ ≤ A * (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
        (K * ((j + 1 + (k + 1)).choose (k + 1) : ℝ) * α ^ (j + 1) * β ^ (k + 1)) by
          gcongr).trans_eq (by
      calc _ = A * (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            ((j + 1 + (k + 1)).choose (k + 1) : ℝ)) * K * (α ^ j * α) * β ^ (k + 1) := by
              rw [pow_succ]; ring
        _ = (A * α) * S := by rw [hid2]; dsimp [S]; ring)
  exact ((norm_sub_le _ _).trans <| add_le_add ((norm_sub_le _ _).trans <|
      add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
    ((by linarith : _ ≤ (1 + |c| + A * α ^ 2 + A * α) * S).trans <|
      (mul_le_mul_of_nonneg_right (hβ_big.trans (mul_le_mul_of_nonneg_right hmd hβp.le))
        (by positivity)).trans_eq (by dsimp [S, fac, C2]; rw [pow_succ β (k + 1)]; ring))

private lemma ckCoeff_majorant {lam mu : ℝ} (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ)
    {F₀ F₁ : ℕ → ℕ → ℂ} {K α : ℝ} (hK : 0 ≤ K) (hα : 1 ≤ α)
    (hF₀ : ∀ j k, ‖F₀ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * α ^ k)
    (hF₁ : ∀ j k, ‖F₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * α ^ k) :
    ∃ β : ℝ, α ≤ β ∧
      (∀ j k, ‖ckCoeff0 lam mu c F₀ F₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k) ∧
      (∀ j k, ‖ckCoeff1 lam mu c F₀ F₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k) := by
  have ⟨hmu, hpw⟩ := (isPlanarStronglyElliptic_iff lam mu).mp hell
  let m : ℝ := min mu (lam + 2 * mu); have hm : 0 < m := lt_min hmu hpw
  let A : ℝ := max (|lam + 2 * mu|) (max (|mu|) (|lam + mu|))
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  let β : ℝ := max α ((1 + |c| + A * α ^ 2 + A * α) / m); have hαβ : α ≤ β := le_max_left _ _
  have hβ_big : 1 + |c| + A * α ^ 2 + A * α ≤ m * β :=
    ((div_le_iff₀ hm).mp (le_max_right _ _)).trans_eq (mul_comm β m)
  have hboth : ∀ k j,
      ‖ckCoeff0 lam mu c F₀ F₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k ∧
      ‖ckCoeff1 lam mu c F₀ F₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * α ^ j * β ^ k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j; match k with
      | 0 | 1 =>
        have hβp : 0 < β := zero_lt_one.trans_le (hα.trans hαβ)
        constructor <;> (change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity)
      | k + 2 =>
        have ik := fun j' ↦ ih k (by omega) j'; have ik1 := fun j' ↦ ih (k + 1) (by omega) j'
        exact ⟨ckCoeff_majorant_step hK hα hαβ hm (min_le_left _ _) hA hβ_big (hF₀ j k)
            (ik j).1 (ik (j + 2)).1 (ik1 (j + 1)).2 (le_max_left _ _)
            ((le_max_right _ _).trans (le_max_right _ _)),
          ckCoeff_majorant_step hK hα hαβ hm (min_le_right _ _) hA hβ_big (hF₁ j k)
            (ik j).2 (ik (j + 2)).2 (ik1 (j + 1)).1 ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact ⟨β, hαβ, fun j k ↦ (hboth k j).1, fun j k ↦ (hboth k j).2⟩

private lemma hsb_lameCoeff {lam mu c r : ℝ} (hr : 0 < r) {a₀ a₁ : ℕ → ℕ → ℂ}
    (ha₀ : HasSeriesBound a₀ r) (ha₁ : HasSeriesBound a₁ r) :
    HasSeriesBound (lameCoeff0 lam mu c a₀ a₁) r ∧
    HasSeriesBound (lameCoeff1 lam mu c a₀ a₁) r := by
  have d0 {a} := hsb_diff0 (a := a) hr; have d1 {a} := hsb_diff1 (a := a) hr
  exact ⟨hsb_add (hsb_add (hsb_mul _ (hsb_add (d0 (d0 ha₀)) (d1 (d1 ha₀))))
      (hsb_mul _ (hsb_add (d0 (d0 ha₀)) (d0 (d1 ha₁))))) (hsb_mul _ ha₀),
    hsb_add (hsb_add (hsb_mul _ (hsb_add (d0 (d0 ha₁)) (d1 (d1 ha₁))))
      (hsb_mul _ (hsb_add (d1 (d0 ha₀)) (d1 (d1 ha₁))))) (hsb_mul _ ha₁)⟩

private lemma lameNavierOp_bivarVal (lam mu c : ℝ) {r : ℝ} (hr : 0 < r)
    {a₀ a₁ : ℕ → ℕ → ℂ} (ha₀ : HasSeriesBound a₀ r) (ha₁ : HasSeriesBound a₁ r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    let w := fun y ↦ planarVecMk (bivarVal a₀ y) (bivarVal a₁ y)
    (lameNavierOp lam mu w x + (c : ℂ) • w x) 0 = bivarVal (lameCoeff0 lam mu c a₀ a₁) x ∧
    (lameNavierOp lam mu w x + (c : ℂ) • w x) 1 = bivarVal (lameCoeff1 lam mu c a₀ a₁) x := by
  intro w; have d0 {a} := hsb_diff0 (a := a) hr; have d1 {a} := hsb_diff1 (a := a) hr
  have hnb := Metric.isOpen_ball.mem_nhds hx
  have hpp0 {a} (ha : HasSeriesBound a r) :
      planarPartial 0 (planarPartial 0 (bivarVal a)) x = bivarVal (diff0 (diff0 a)) x := by
    rw [planarPartial_congr_nhds 0 (Filter.eventually_of_mem hnb fun _ ↦ hsb_partial0 hr ha),
      hsb_partial0 hr (d0 ha) hx]
  have hpp1 {a} (ha : HasSeriesBound a r) :
      planarPartial 1 (planarPartial 1 (bivarVal a)) x = bivarVal (diff1 (diff1 a)) x := by
    rw [planarPartial_congr_nhds 1 (Filter.eventually_of_mem hnb fun _ ↦ hsb_partial1 hr ha),
      hsb_partial1 hr (d1 ha) hx]
  have hdiv : planarDiv w =ᶠ[𝓝 x] bivarVal (fun j k ↦ diff0 a₀ j k + diff1 a₁ j k) :=
    Filter.eventually_of_mem hnb fun y hy ↦ by
      simp only [planarDiv_def, w, planarVecMk_zero_apply, planarVecMk_one_apply]
      rw [hsb_partial0 hr ha₀ hy, hsb_partial1 hr ha₁ hy, bivarVal_add hr (d0 ha₀) (d1 ha₁) hy]
  have hcomb {p₁ p₂ p₃ p₄ p₅} (hp₁ : HasSeriesBound p₁ r) (hp₂ : HasSeriesBound p₂ r)
      (hp₃ : HasSeriesBound p₃ r) (hp₄ : HasSeriesBound p₄ r) (hp₅ : HasSeriesBound p₅ r) :
      (mu : ℂ) * (bivarVal p₁ x + bivarVal p₂ x) +
          ((lam + mu : ℝ) : ℂ) * (bivarVal p₃ x + bivarVal p₄ x) + (c : ℂ) * bivarVal p₅ x =
        bivarVal (fun j k ↦ (mu : ℂ) * (p₁ j k + p₂ j k) +
          ((lam + mu : ℝ) : ℂ) * (p₃ j k + p₄ j k) + (c : ℂ) * p₅ j k) x := by
    rw [bivarVal_add hr (hsb_add (hsb_mul _ (hsb_add hp₁ hp₂)) (hsb_mul _ (hsb_add hp₃ hp₄)))
        (hsb_mul _ hp₅) hx,
      bivarVal_add hr (hsb_mul _ (hsb_add hp₁ hp₂)) (hsb_mul _ (hsb_add hp₃ hp₄)) hx,
      bivarVal_const_mul _ hr (hsb_add hp₁ hp₂) hx, bivarVal_const_mul _ hr (hsb_add hp₃ hp₄) hx,
      bivarVal_const_mul _ hr hp₅ hx, bivarVal_add hr hp₁ hp₂ hx, bivarVal_add hr hp₃ hp₄ hx]
  exact ⟨by
    have hd0 : planarPartial 0 (planarDiv w) x =
        bivarVal (diff0 (diff0 a₀)) x + bivarVal (diff0 (diff1 a₁)) x := by
      rw [planarPartial_congr_nhds 0 hdiv, hsb_partial0 hr (hsb_add (d0 ha₀) (d1 ha₁)) hx,
        show diff0 (fun j k ↦ diff0 a₀ j k + diff1 a₁ j k) =
          fun j k ↦ diff0 (diff0 a₀) j k + diff0 (diff1 a₁) j k from
            funext fun _ ↦ funext fun _ ↦ by simp [diff0]; ring,
        bivarVal_add hr (d0 (d0 ha₀)) (d0 (d1 ha₁)) hx]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lameNavierOp_apply,
      planarScalarLaplacian_def, show (fun y ↦ w y 0) = bivarVal a₀ from rfl,
      hpp0 ha₀, hpp1 ha₀, hd0]
    exact hcomb (d0 (d0 ha₀)) (d1 (d1 ha₀)) (d0 (d0 ha₀)) (d0 (d1 ha₁)) ha₀, by
    have hd1 : planarPartial 1 (planarDiv w) x =
        bivarVal (diff1 (diff0 a₀)) x + bivarVal (diff1 (diff1 a₁)) x := by
      rw [planarPartial_congr_nhds 1 hdiv, hsb_partial1 hr (hsb_add (d0 ha₀) (d1 ha₁)) hx,
        show diff1 (fun j k ↦ diff0 a₀ j k + diff1 a₁ j k) =
          fun j k ↦ diff1 (diff0 a₀) j k + diff1 (diff1 a₁) j k from
            funext fun _ ↦ funext fun _ ↦ by simp [diff1]; ring,
        bivarVal_add hr (d1 (d0 ha₀)) (d1 (d1 ha₁)) hx]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lameNavierOp_apply,
      planarScalarLaplacian_def, show (fun y ↦ w y 1) = bivarVal a₁ from rfl,
      hpp0 ha₁, hpp1 ha₁, hd1]
    exact hcomb (d0 (d0 ha₁)) (d1 (d1 ha₁)) (d1 (d0 ha₀)) (d1 (d1 ha₁)) ha₁⟩

end MajorantRecursion

/-! ### Main Cauchy–Kowalewski Existence and Uniqueness Theorems -/

section MainTheorems

private lemma mem_ball_add_shift {x₀ y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy : y ∈ Metric.ball 0 r) : x₀ + y ∈ Metric.ball x₀ r := by
  simpa [Metric.mem_ball, dist_eq_norm] using hy

private lemma mem_ball_sub_shift {x₀ x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : x ∈ Metric.ball x₀ r) : x - x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
  simpa [Metric.mem_ball, dist_eq_norm] using hx

private lemma analyticOnNhd_shift_add {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball x₀ R)) :
    AnalyticOnNhd ℝ (fun y ↦ f (x₀ + y)) (Metric.ball 0 R) := fun y hy ↦
  (hf (x₀ + y) (mem_ball_add_shift hy)).comp (analyticAt_const.add analyticAt_id)

private lemma exists_bivarCoeff_vec {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 R)) :
    ∃ (a₀ a₁ : ℕ → ℕ → ℂ) (s K : ℝ), 0 < s ∧ s ≤ R ∧ 0 ≤ K ∧
      (∀ j k, ‖a₀ j k‖ ≤ K * ((j + k).choose k : ℝ) * (s⁻¹) ^ j * (s⁻¹) ^ k) ∧
      (∀ j k, ‖a₁ j k‖ ≤ K * ((j + k).choose k : ℝ) * (s⁻¹) ^ j * (s⁻¹) ^ k) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s,
        f x = planarVecMk (bivarVal a₀ x) (bivarVal a₁ x)) := by
  obtain ⟨a₀, s₀, M₀, hs₀, hM₀, hbd₀, heq₀⟩ :=
    exists_bivarCoeff_of_analyticAt ((analyticOnNhd_coord hf 0) 0 (Metric.mem_ball_self hR))
  obtain ⟨a₁, s₁, M₁, hs₁, hM₁, hbd₁, heq₁⟩ :=
    exists_bivarCoeff_of_analyticAt ((analyticOnNhd_coord hf 1) 0 (Metric.mem_ball_self hR))
  let s : ℝ := min R (min s₀ s₁); have hs : 0 < s := lt_min hR (lt_min hs₀ hs₁)
  have hs0 : s ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ s₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hi0 := inv_anti₀ hs hs0; have hi1 := inv_anti₀ hs hs1
  exact ⟨a₀, a₁, s, max M₀ M₁, hs, min_le_left _ _, hM₀.trans (le_max_left _ _),
    fun j k ↦ (hbd₀ j k).trans (by gcongr; exact le_max_left _ _),
    fun j k ↦ (hbd₁ j k).trans (by gcongr; exact le_max_right _ _), fun x hx ↦
      euclideanFinTwo_ext (heq₀ x (Metric.ball_subset_ball hs0 hx))
        (heq₁ x (Metric.ball_subset_ball hs1 hx))⟩

/-- **Cauchy–Kowalewski existence (zero Cauchy data along `{x 1 = 0}`)**: under planar strong
ellipticity (`0 < μ` and `0 < λ + 2 μ`), for any real-analytic `f` on `ball 0 R`, there exist
`0 < r ≤ R` and real-analytic `w` solving `L_{λ,μ} w + c w = f` with zero Cauchy data on
`{x 1 = 0}`. -/
theorem exists_analytic_cauchyKowalewski_zeroData {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball 0 r, lameNavierOp lam mu w x + (c : ℂ) • w x = f x) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 → w x = 0) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 →
          planarPartial 1 (fun y ↦ w y 0) x = 0 ∧ planarPartial 1 (fun y ↦ w y 1) x = 0) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 → conormalTraction lam mu w (planarBasis 1) x = 0) := by
  obtain ⟨F₀, F₁, s, K, hs, hsR, hK, hbd₀, hbd₁, heq⟩ := exists_bivarCoeff_vec hR hf
  let α : ℝ := max s⁻¹ 1; have hα1 : 1 ≤ α := le_max_right _ _
  have hαp : 0 < α := zero_lt_one.trans_le hα1; have hsi : s⁻¹ ≤ α := le_max_left _ _
  obtain ⟨β, hαβ, hck₀, hck₁⟩ := ckCoeff_majorant hell c hK hα1
    (fun j k ↦ (hbd₀ j k).trans (by gcongr)) (fun j k ↦ (hbd₁ j k).trans (by gcongr))
  have hβp : 0 < β := hαp.trans_le hαβ
  let r : ℝ := min s (2 * (α + β))⁻¹; have hr : 0 < r := lt_min hs (by positivity)
  have hr_lt : r * (α + β) < 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_pos hαp hβp).le).trans_lt <| by
      field_simp [(add_pos hαp hβp).ne']; norm_num
  let a₀ := ckCoeff0 lam mu c F₀ F₁; let a₁ := ckCoeff1 lam mu c F₀ F₁
  have ha₀ := hsb_of_binomial_bound hK hαp hβp hck₀ hr_lt
  have ha₁ := hsb_of_binomial_bound hK hαp hβp hck₁ hr_lt
  let w := fun y ↦ planarVecMk (bivarVal a₀ y) (bivarVal a₁ y)
  have hder : ∀ x ∈ Metric.ball 0 r, x 1 = 0 →
      planarPartial 1 (fun y ↦ w y 0) x = 0 ∧ planarPartial 1 (fun y ↦ w y 1) x = 0 :=
    fun x hx hx1 ↦ ⟨by rw [show (fun y ↦ w y 0) = bivarVal a₀ from rfl, hsb_partial1 hr ha₀ hx]
                       exact bivarVal_eq_zero_on_line (fun _ ↦ by simp [diff1, ckCoeff0,
                         ckCoeffPair]) hx1,
                    by rw [show (fun y ↦ w y 1) = bivarVal a₁ from rfl, hsb_partial1 hr ha₁ hx]
                       exact bivarVal_eq_zero_on_line (fun _ ↦ by simp [diff1, ckCoeff1,
                         ckCoeffPair]) hx1⟩
  refine ⟨r, hr, (min_le_left _ _).trans hsR, w,
    analyticOnNhd_planarVecMk (hsb_analyticOnNhd hr ha₀) (hsb_analyticOnNhd hr ha₁), fun x hx ↦ ?_,
    fun x _ hx1 ↦ euclideanFinTwo_ext (bivarVal_eq_zero_on_line (fun _ ↦ rfl) hx1)
      (bivarVal_eq_zero_on_line (fun _ ↦ rfl) hx1), hder, fun x hx hx1 ↦ ?_⟩
  · have ⟨hp0, hp1⟩ := lameNavierOp_bivarVal lam mu c hr ha₀ ha₁ hx
    have hfx := heq x (Metric.ball_subset_ball (min_le_left _ _) hx)
    exact euclideanFinTwo_ext
      (by rw [hp0, hfx]; simp only [planarVecMk_zero_apply]
          congr 1; funext j k; exact (ckCoeff_pde hell c F₀ F₁ j k).1)
      (by rw [hp1, hfx]; simp only [planarVecMk_one_apply]
          congr 1; funext j k; exact (ckCoeff_pde hell c F₀ F₁ j k).2)
  · exact (conormalTraction_planarBasis_one_eq_zero_iff hell
      (by rw [show (fun y ↦ w y 0) = bivarVal a₀ from rfl, hsb_partial0 hr ha₀ hx]
          exact bivarVal_eq_zero_on_line (fun _ ↦ by simp [diff0, ckCoeff0, ckCoeffPair]) hx1)
      (by rw [show (fun y ↦ w y 1) = bivarVal a₁ from rfl, hsb_partial0 hr ha₁ hx]
          exact bivarVal_eq_zero_on_line (fun _ ↦ by simp [diff0, ckCoeff1, ckCoeffPair]) hx1)
      ).mpr (hder x hx hx1)

/-- **Translated Cauchy–Kowalewski existence (zero Cauchy data along `{x 1 = x₀ 1}`)**: centered
at any point `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_analytic_cauchyKowalewski_zeroData_at {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball x₀ R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball x₀ r) ∧
        (∀ x ∈ Metric.ball x₀ r, lameNavierOp lam mu w x + (c : ℂ) • w x = f x) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 → w x = 0) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 →
          planarPartial 1 (fun y ↦ w y 0) x = 0 ∧ planarPartial 1 (fun y ↦ w y 1) x = 0) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 → conormalTraction lam mu w (planarBasis 1) x = 0) := by
  obtain ⟨r, hr, hrR, v, hv_an, hv_pde, hv_val, hv_der, hv_trac⟩ :=
    exists_analytic_cauchyKowalewski_zeroData hell c hR (analyticOnNhd_shift_add hf)
  let w := fun x ↦ v (x - x₀)
  have hw_sh : (fun z ↦ w (x₀ + z)) = v := funext fun z ↦ by simp [w]
  refine ⟨r, hr, hrR, w, fun x hx ↦ AnalyticAt.comp (g := v) (f := fun z ↦ z - x₀)
      (hv_an (x - x₀) (mem_ball_sub_shift hx)) (analyticAt_id.sub analyticAt_const), fun x hx ↦ by
      have h1 := lameNavierOp_comp_add_left lam mu w x₀ (x - x₀)
      rw [hw_sh, add_sub_cancel] at h1; rw [← h1]
      simpa [w, add_sub_cancel] using hv_pde (x - x₀) (mem_ball_sub_shift hx),
    fun x hx hx1 ↦ hv_val (x - x₀) (mem_ball_sub_shift hx) (by simp [hx1]), fun x hx hx1 ↦ by
      have hp (i : Fin 2) : planarPartial 1 (fun z ↦ w z i) x =
          planarPartial 1 (fun z ↦ v z i) (x - x₀) := by
        simpa [w, add_sub_cancel] using
          (planarPartial_comp_add_left 1 (fun z ↦ w z i) x₀ (x - x₀)).symm
      rw [hp 0, hp 1]; exact hv_der (x - x₀) (mem_ball_sub_shift hx) (by simp [hx1]),
    fun x hx hx1 ↦ by
      have h1 := conormalTraction_comp_add_left lam mu w (planarBasis 1) x₀ (x - x₀)
      rw [hw_sh, add_sub_cancel] at h1; rw [← h1]
      exact hv_trac (x - x₀) (mem_ball_sub_shift hx) (by simp [hx1])⟩

/-- **Translated Cauchy–Kowalewski existence (arbitrary real-analytic Cauchy data along
`{x 1 = x₀ 1}`)**: centered at any point `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_analytic_cauchyKowalewski_at {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball x₀ R)) (hg : AnalyticOnNhd ℝ g (Metric.ball x₀ R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball x₀ r) ∧
        (∀ x ∈ Metric.ball x₀ r, lameNavierOp lam mu w x + (c : ℂ) • w x = f x) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 → w x = g x) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 →
          planarPartial 1 (fun y ↦ w y 0) x = planarPartial 1 (fun y ↦ g y 0) x ∧
          planarPartial 1 (fun y ↦ w y 1) x = planarPartial 1 (fun y ↦ g y 1) x) ∧
        (∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 →
          conormalTraction lam mu w (planarBasis 1) x =
            conormalTraction lam mu g (planarBasis 1) x) := by
  obtain ⟨r, hr, hrR, v, hv_an, hv_pde, hv_val, hv_der, hv_trac⟩ :=
    exists_analytic_cauchyKowalewski_zeroData_at hell c x₀ hR <| hf.sub
      ((analyticOnNhd_lameNavierOp lam mu hg).add ((analyticOnNhd_const (v := (c : ℂ))).smul hg))
  let w := fun x ↦ v x + g x; have hg_r := hg.mono (Metric.ball_subset_ball hrR)
  refine ⟨r, hr, hrR, w, hv_an.add hg_r, fun x hx ↦ ?_,
    fun x hx hx1 ↦ by simp [w, hv_val x hx hx1], fun x hx hx1 ↦ by
      have ⟨hd0, hd1⟩ := hv_der x hx hx1
      have hvd := (hv_an x hx).differentiableAt; have hgd := (hg_r x hx).differentiableAt
      exact ⟨by simp [w, planarPartial_add 1 (hvd.coord 0) (hgd.coord 0), hd0],
        by simp [w, planarPartial_add 1 (hvd.coord 1) (hgd.coord 1), hd1]⟩, fun x hx hx1 ↦ by
      rw [conormalTraction_add lam mu (hv_an x hx).differentiableAt (hg_r x hx).differentiableAt,
        hv_trac x hx hx1, zero_add]⟩
  rw [lameNavierOp_add lam mu ((hv_an x hx).contDiffAt.of_le le_top)
      ((hg_r x hx).contDiffAt.of_le le_top), smul_add]
  have hp := hv_pde x hx; simp only [Pi.sub_apply, Pi.add_apply] at hp
  calc _ = (lameNavierOp lam mu v x + (c : ℂ) • v x) +
            (lameNavierOp lam mu g x + (c : ℂ) • g x) := by abel
    _ = f x := by rw [hp, sub_add_cancel]

/-- **Cauchy–Kowalewski existence (arbitrary real-analytic Cauchy data along `{x 1 = 0}`)**:
solves `L_{λ,μ} w + c w = f` matching `g` in value, normal derivative, and conormal traction. -/
theorem exists_analytic_cauchyKowalewski {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 R)) (hg : AnalyticOnNhd ℝ g (Metric.ball 0 R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball 0 r, lameNavierOp lam mu w x + (c : ℂ) • w x = f x) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 → w x = g x) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 →
          planarPartial 1 (fun y ↦ w y 0) x = planarPartial 1 (fun y ↦ g y 0) x ∧
          planarPartial 1 (fun y ↦ w y 1) x = planarPartial 1 (fun y ↦ g y 1) x) ∧
        (∀ x ∈ Metric.ball 0 r, x 1 = 0 →
          conormalTraction lam mu w (planarBasis 1) x =
            conormalTraction lam mu g (planarBasis 1) x) :=
  exists_analytic_cauchyKowalewski_at hell c 0 hR hf hg

/-- **Real-analytic Cauchy–Kowalewski uniqueness (normal-derivative data along `{x 1 = 0}`)**:
two real-analytic solutions on `ball 0 r` with matching values and normal partials coincide. -/
theorem eqOn_of_cauchyKowalewski_analytic {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw₁ : AnalyticOnNhd ℝ w₁ (Metric.ball 0 r)) (hw₂ : AnalyticOnNhd ℝ w₂ (Metric.ball 0 r))
    (hpde : ∀ x ∈ Metric.ball 0 r, lameNavierOp lam mu w₁ x + (c : ℂ) • w₁ x =
      lameNavierOp lam mu w₂ x + (c : ℂ) • w₂ x)
    (hval : ∀ x ∈ Metric.ball 0 r, x 1 = 0 → w₁ x = w₂ x)
    (hder : ∀ x ∈ Metric.ball 0 r, x 1 = 0 →
      planarPartial 1 (fun y ↦ w₁ y 0) x = planarPartial 1 (fun y ↦ w₂ y 0) x ∧
      planarPartial 1 (fun y ↦ w₁ y 1) x = planarPartial 1 (fun y ↦ w₂ y 1) x) :
    Set.EqOn w₁ w₂ (Metric.ball 0 r) := by
  let u := fun x ↦ w₁ x - w₂ x; have hu_an : AnalyticOnNhd ℝ u (Metric.ball 0 r) := hw₁.sub hw₂
  obtain ⟨a₀, a₁, s, K, hs, hsr, hK, hbd₀, hbd₁, heq⟩ := exists_bivarCoeff_vec hr hu_an
  let ρ : ℝ := s / 4; have hρ : 0 < ρ := by positivity
  have hρ_lt : ρ * (s⁻¹ + s⁻¹) < 1 := by dsimp [ρ]; field_simp [hs.ne']; norm_num
  have ha₀ := hsb_of_binomial_bound hK (inv_pos.mpr hs) (inv_pos.mpr hs) hbd₀ hρ_lt
  have ha₁ := hsb_of_binomial_bound hK (inv_pos.mpr hs) (inv_pos.mpr hs) hbd₁ hρ_lt
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆ Metric.ball 0 s :=
    Metric.ball_subset_ball (by dsimp [ρ]; linarith)
  have hsubr := hsub.trans (Metric.ball_subset_ball hsr)
  let v := fun y ↦ planarVecMk (bivarVal a₀ y) (bivarVal a₁ y)
  have huv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, u x = v x :=
    fun x hx ↦ heq x (hsub hx)
  have heq0 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, u x 0 = bivarVal a₀ x :=
    fun x hx ↦ by rw [huv x hx]; rfl
  have heq1 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, u x 1 = bivarVal a₁ x :=
    fun x hx ↦ by rw [huv x hx]; rfl
  have ha_k0 (i : Fin 2) {a} (ha : HasSeriesBound a ρ)
      (h : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, u y i = bivarVal a y) (j : ℕ) :
      a j 0 = 0 := hsb_coeff_zero_on_line hρ ha (fun x hx hx1 ↦ by
    rw [← h x hx]; simp [u, hval x (hsubr hx) hx1]) j
  have ha_k1 (i : Fin 2) {a} (ha : HasSeriesBound a ρ)
      (h : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, u y i = bivarVal a y) (j : ℕ) :
      a j 1 = 0 := by
    have hzd := hsb_coeff_zero_on_line hρ (hsb_diff1 hρ ha) fun x hx hx1 ↦ by
      rw [← hsb_partial1 hρ ha hx, planarPartial_congr_nhds 1 (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ (h y hy).symm)]
      have hxr := hsubr hx; have hdi := hder x hxr hx1; dsimp only [u]
      fin_cases i
      · simp [planarPartial_sub 1 ((hw₁ x hxr).differentiableAt.coord 0)
          ((hw₂ x hxr).differentiableAt.coord 0), hdi.1]
      · simp [planarPartial_sub 1 ((hw₁ x hxr).differentiableAt.coord 1)
          ((hw₂ x hxr).differentiableAt.coord 1), hdi.2]
    simpa [diff1] using hzd j
  have hpde_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
      lameNavierOp lam mu v x + (c : ℂ) • v x = 0 := fun x hx ↦ by
    have hxr := hsubr hx
    rw [lameNavierOp_congr_nhds lam mu (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
        fun y hy ↦ (huv y hy).symm), ← huv x hx,
      lameNavierOp_sub lam mu ((hw₁ x hxr).contDiffAt.of_le le_top)
        ((hw₂ x hxr).contDiffAt.of_le le_top), smul_sub]
    calc _ = (lameNavierOp lam mu w₁ x + (c : ℂ) • w₁ x) -
              (lameNavierOp lam mu w₂ x + (c : ℂ) • w₂ x) := by abel
      _ = 0 := sub_eq_zero.mpr (hpde x hxr)
  have ⟨hb₀_bd, hb₁_bd⟩ := hsb_lameCoeff (lam := lam) (mu := mu) (c := c) hρ ha₀ ha₁
  have hb₀_z := hsb_coeff_zero_ball hρ hb₀_bd fun x hx ↦ by
    rw [← (lameNavierOp_bivarVal lam mu c hρ ha₀ ha₁ hx).1, hpde_v x hx]; rfl
  have hb₁_z := hsb_coeff_zero_ball hρ hb₁_bd fun x hx ↦ by
    rw [← (lameNavierOp_bivarVal lam mu c hρ ha₀ ha₁ hx).2, hpde_v x hx]; rfl
  have ⟨hmu, hpw⟩ := (isPlanarStronglyElliptic_iff lam mu).mp hell
  have hall_zero : ∀ k j, a₀ j k = 0 ∧ a₁ j k = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j; match k with
      | 0 => exact ⟨ha_k0 0 ha₀ heq0 j, ha_k0 1 ha₁ heq1 j⟩
      | 1 => exact ⟨ha_k1 0 ha₀ heq0 j, ha_k1 1 ha₁ heq1 j⟩
      | k + 2 =>
        have ih0 := ih k (by omega) j; have ih2 := ih k (by omega) (j + 2)
        have ih1 := ih (k + 1) (by omega) (j + 1); have he0 := hb₀_z j k; have he1 := hb₁_z j k
        simp only [lameCoeff0, lameCoeff1, diff0, diff1, ih0.1, ih0.2, ih2.1, ih2.2, ih1.1,
          ih1.2, mul_zero, zero_add, add_zero] at he0 he1
        have he1' : ((lam + 2 * mu : ℝ) : ℂ) *
            (((k + 1 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) * a₁ j (k + 2))) = 0 := by
          push_cast at he1 ⊢; linear_combination he1
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
        exact ⟨by simp only [mul_eq_zero, Complex.ofReal_ne_zero.mpr hmu.ne', hk1, hk2,
                    false_or] at he0; exact he0,
               by simp only [mul_eq_zero, Complex.ofReal_ne_zero.mpr hpw.ne', hk1, hk2,
                    false_or] at he1'; exact he1'⟩
  have hu_ev : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ) fun x hx ↦ by
      rw [huv x hx]
      have hz {a} (ha : ∀ j k, a j k = 0) : bivarVal a x = 0 := by
        simp [bivarVal, bivarTerm, ha]
      exact euclideanFinTwo_ext (hz fun j k ↦ (hall_zero k j).1) (hz fun j k ↦ (hall_zero k j).2)
  exact fun x hx ↦ sub_eq_zero.mp (hu_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) r).isPreconnected
    (Metric.mem_ball_self hr) hu_ev hx)

/-- **Real-analytic Cauchy–Kowalewski uniqueness (conormal-traction data along `{x 1 = 0}`)**:
two real-analytic solutions on `ball 0 r` with matching values and conormal tractions coincide. -/
theorem eqOn_of_cauchyKowalewski_analytic_traction {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw₁ : AnalyticOnNhd ℝ w₁ (Metric.ball 0 r)) (hw₂ : AnalyticOnNhd ℝ w₂ (Metric.ball 0 r))
    (hpde : ∀ x ∈ Metric.ball 0 r, lameNavierOp lam mu w₁ x + (c : ℂ) • w₁ x =
      lameNavierOp lam mu w₂ x + (c : ℂ) • w₂ x)
    (hval : ∀ x ∈ Metric.ball 0 r, x 1 = 0 → w₁ x = w₂ x)
    (htrac : ∀ x ∈ Metric.ball 0 r, x 1 = 0 →
      conormalTraction lam mu w₁ (planarBasis 1) x =
        conormalTraction lam mu w₂ (planarBasis 1) x) :
    Set.EqOn w₁ w₂ (Metric.ball 0 r) :=
  eqOn_of_cauchyKowalewski_analytic hell c hr hw₁ hw₂ hpde hval fun x hx hx1 ↦
    (conormalTraction_planarBasis_one_eq_iff hell Metric.isOpen_ball hx hx1
      (hw₁ x hx).differentiableAt (hw₂ x hx).differentiableAt hval).mp (htrac x hx hx1)

/-- **Translated real-analytic Cauchy–Kowalewski uniqueness (normal-derivative data along
`{x 1 = x₀ 1}`)**: centered at any point `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem eqOn_of_cauchyKowalewski_analytic_at {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw₁ : AnalyticOnNhd ℝ w₁ (Metric.ball x₀ r)) (hw₂ : AnalyticOnNhd ℝ w₂ (Metric.ball x₀ r))
    (hpde : ∀ x ∈ Metric.ball x₀ r, lameNavierOp lam mu w₁ x + (c : ℂ) • w₁ x =
      lameNavierOp lam mu w₂ x + (c : ℂ) • w₂ x)
    (hval : ∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 → w₁ x = w₂ x)
    (hder : ∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 →
      planarPartial 1 (fun y ↦ w₁ y 0) x = planarPartial 1 (fun y ↦ w₂ y 0) x ∧
      planarPartial 1 (fun y ↦ w₁ y 1) x = planarPartial 1 (fun y ↦ w₂ y 1) x) :
    Set.EqOn w₁ w₂ (Metric.ball x₀ r) := fun x hx ↦ by
  have heq := eqOn_of_cauchyKowalewski_analytic hell c hr (analyticOnNhd_shift_add hw₁)
    (analyticOnNhd_shift_add hw₂)
    (fun y hy ↦ by rw [lameNavierOp_comp_add_left, lameNavierOp_comp_add_left]
                   exact hpde (x₀ + y) (mem_ball_add_shift hy))
    (fun y hy hy1 ↦ hval (x₀ + y) (mem_ball_add_shift hy) (by simp [hy1]))
    (fun y hy hy1 ↦ by
      rw [planarPartial_comp_add_left 1 (fun z ↦ w₁ z 0),
        planarPartial_comp_add_left 1 (fun z ↦ w₂ z 0),
        planarPartial_comp_add_left 1 (fun z ↦ w₁ z 1),
        planarPartial_comp_add_left 1 (fun z ↦ w₂ z 1)]
      exact hder (x₀ + y) (mem_ball_add_shift hy) (by simp [hy1]))
  simpa [add_sub_cancel] using heq (mem_ball_sub_shift hx)

/-- **Translated real-analytic Cauchy–Kowalewski uniqueness (conormal-traction data along
`{x 1 = x₀ 1}`)**: centered at any point `x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem eqOn_of_cauchyKowalewski_analytic_traction_at {lam mu : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw₁ : AnalyticOnNhd ℝ w₁ (Metric.ball x₀ r)) (hw₂ : AnalyticOnNhd ℝ w₂ (Metric.ball x₀ r))
    (hpde : ∀ x ∈ Metric.ball x₀ r, lameNavierOp lam mu w₁ x + (c : ℂ) • w₁ x =
      lameNavierOp lam mu w₂ x + (c : ℂ) • w₂ x)
    (hval : ∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 → w₁ x = w₂ x)
    (htrac : ∀ x ∈ Metric.ball x₀ r, x 1 = x₀ 1 →
      conormalTraction lam mu w₁ (planarBasis 1) x =
        conormalTraction lam mu w₂ (planarBasis 1) x) :
    Set.EqOn w₁ w₂ (Metric.ball x₀ r) := fun x hx ↦ by
  have heq := eqOn_of_cauchyKowalewski_analytic_traction hell c hr (analyticOnNhd_shift_add hw₁)
    (analyticOnNhd_shift_add hw₂)
    (fun y hy ↦ by rw [lameNavierOp_comp_add_left, lameNavierOp_comp_add_left]
                   exact hpde (x₀ + y) (mem_ball_add_shift hy))
    (fun y hy hy1 ↦ hval (x₀ + y) (mem_ball_add_shift hy) (by simp [hy1]))
    (fun y hy hy1 ↦ by rw [conormalTraction_comp_add_left, conormalTraction_comp_add_left]
                       exact htrac (x₀ + y) (mem_ball_add_shift hy) (by simp [hy1]))
  simpa [add_sub_cancel] using heq (mem_ball_sub_shift hx)

end MainTheorems

/-! ### Positive Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma planarPartial_coord_one (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ)) x = if j = 1 then 1 else 0 := by
  change planarPartial j (coordCLM 1) x = _
  rw [(coordCLM 1).hasFDerivAt.planarPartial j]; change ((planarBasis j) 1 : ℂ) = _
  fin_cases j <;> simp

private lemma planarPartial_coord_one_sq (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ) ^ 2) x =
      if j = 1 then 2 * (x 1 : ℂ) else 0 := by
  have h := ((coordCLM 1).hasFDerivAt (x := x)).fun_mul ((coordCLM 1).hasFDerivAt (x := x))
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ) ^ 2) = fun y ↦ coordCLM 1 y * coordCLM 1 y
    from funext fun _ ↦ sq _, h.planarPartial j]; fin_cases j <;> simp [coordCLM]; ring

private lemma quad_field_facts (lam mu : ℝ) (a b : ℂ) :
    let w := fun x : EuclideanSpace ℝ (Fin 2) ↦ planarVecMk (a * (x 1 : ℂ) ^ 2) (b * (x 1 : ℂ) ^ 2)
    AnalyticOnNhd ℝ w (Metric.ball 0 1) ∧
    (∀ x, lameNavierOp lam mu w x + (0 : ℂ) • w x =
      planarVecMk (2 * (mu : ℂ) * a) (2 * ((lam + 2 * mu : ℝ) : ℂ) * b)) ∧
    (∀ x, x 1 = 0 → w x = 0 ∧ planarPartial 1 (fun y ↦ w y 0) x = 0 ∧
      planarPartial 1 (fun y ↦ w y 1) x = 0 ∧ conormalTraction lam mu w (planarBasis 1) x = 0) := by
  have h1 : AnalyticOnNhd ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ)) (Metric.ball 0 1) :=
    fun x _ ↦ (coordCLM 1).analyticAt x
  have hsq : AnalyticOnNhd ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 : ℂ) ^ 2) (Metric.ball 0 1) :=
    by simpa [sq] using h1.mul h1
  refine ⟨analyticOnNhd_planarVecMk (analyticOnNhd_const.mul hsq) (analyticOnNhd_const.mul hsq),
    fun x ↦ ?_, fun x hx1 ↦ ⟨by apply euclideanFinTwo_ext <;> simp [hx1],
      by simp [planarPartial_coord_one_sq, hx1], by simp [planarPartial_coord_one_sq, hx1],
      by apply euclideanFinTwo_ext <;> simp [conormalTraction_apply, Fin.sum_univ_two,
        cauchyStress_apply, planarDiv_def, planarPartial_coord_one_sq, hx1]⟩⟩
  have hc0 (c : ℂ) : planarPartial 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (y 1 : ℂ) ^ 2) =
      fun _ ↦ 0 := funext fun _ ↦ by simp [planarPartial_coord_one_sq]
  have hc1 (c : ℂ) : planarPartial 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (y 1 : ℂ) ^ 2) =
      fun y ↦ c * (2 * (y 1 : ℂ)) := funext fun _ ↦ by simp [planarPartial_coord_one_sq]
  have hdiv : planarDiv (fun y ↦ planarVecMk (a * (y 1 : ℂ) ^ 2) (b * (y 1 : ℂ) ^ 2)) =
      fun y ↦ b * (2 * (y 1 : ℂ)) := funext fun _ ↦ by simp [planarDiv_def,
        planarPartial_coord_one_sq]
  apply euclideanFinTwo_ext <;>
    simp [lameNavierOp_apply, planarScalarLaplacian_def, hc0, hc1, hdiv,
      planarPartial_coord_one] <;> ring

private lemma mem_ball_half_basis1 :
    (1 / 2 : ℝ) • planarBasis 1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_planarBasis, Real.norm_eq_abs]; norm_num

/-- Positive non-vacuity witness: for `λ = μ = 1`, `c = 0`, `w(x) = (x₁², x₁²)` solves
`L_{1,1} w = (2, 6)` with zero Cauchy data and conormal traction on `{x 1 = 0}`. -/
theorem cauchyKowalewski_quadratic_witness :
    IsPlanarStronglyElliptic 1 1 ∧
      let w := fun x : EuclideanSpace ℝ (Fin 2) ↦ planarVecMk ((x 1 : ℂ) ^ 2) ((x 1 : ℂ) ^ 2)
      AnalyticOnNhd ℝ w (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        lameNavierOp 1 1 w x + (0 : ℂ) • w x = planarVecMk 2 6) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 → w x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 →
        conormalTraction 1 1 w (planarBasis 1) x = 0) := by
  have ⟨han, hpde, hline⟩ := quad_field_facts 1 1 1 1; simp only [one_mul] at han hpde hline
  refine ⟨by rw [isPlanarStronglyElliptic_iff]; norm_num, han,
    fun x _ ↦ (hpde x).trans (by apply euclideanFinTwo_ext <;> norm_num),
    fun x _ hx1 ↦ (hline x hx1).1, fun x _ hx1 ↦ (hline x hx1).2.2.2⟩

/-- Sharpness witness for `0 < μ`: for any `lam : ℝ` (e.g. `0` or `1`, where `0 < λ + 2 μ`),
at `μ = 0` the nonzero analytic field `w(x) = (x₁², 0)` has `L_{λ,0} w = 0` and zero Cauchy data. -/
theorem exists_nonzero_cauchyKowalewski_zero_mu (lam : ℝ) :
    ¬ IsPlanarStronglyElliptic lam 0 ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          lameNavierOp lam 0 w x + (0 : ℂ) • w x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 → w x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 →
          planarPartial 1 (fun y ↦ w y 0) x = 0 ∧ planarPartial 1 (fun y ↦ w y 1) x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 →
          conormalTraction lam 0 w (planarBasis 1) x = 0) ∧
        ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, w x ≠ 0 := by
  have ⟨han, hpde, hline⟩ := quad_field_facts lam 0 1 0
  refine ⟨by rw [isPlanarStronglyElliptic_iff]; simp, _, han,
    fun x _ ↦ (hpde x).trans (by apply euclideanFinTwo_ext <;> simp),
    fun x _ hx1 ↦ (hline x hx1).1, fun x _ hx1 ↦ ⟨(hline x hx1).2.1, (hline x hx1).2.2.1⟩,
    fun x _ hx1 ↦ (hline x hx1).2.2.2, ⟨(1 / 2 : ℝ) • planarBasis 1, mem_ball_half_basis1,
      fun h ↦ by have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp at h0⟩⟩

/-- Sharpness witness for `0 < λ + 2 μ`: at `(λ, μ) = (-2, 1)` (`μ = 1 > 0`, `λ + 2 μ = 0`),
the nonzero analytic field `w(x) = (0, x₁²)` has `L_{-2,1} w = 0` and zero Cauchy data. -/
theorem exists_nonzero_cauchyKowalewski_zero_pWaveModulus :
    ¬ IsPlanarStronglyElliptic (-2) 1 ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        AnalyticOnNhd ℝ w (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          lameNavierOp (-2) 1 w x + (0 : ℂ) • w x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 → w x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 →
          planarPartial 1 (fun y ↦ w y 0) x = 0 ∧ planarPartial 1 (fun y ↦ w y 1) x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 →
          conormalTraction (-2) 1 w (planarBasis 1) x = 0) ∧
        ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, w x ≠ 0 := by
  have ⟨han, hpde, hline⟩ := quad_field_facts (-2) 1 0 1
  refine ⟨by rw [isPlanarStronglyElliptic_iff]; norm_num, _, han,
    fun x _ ↦ (hpde x).trans (by apply euclideanFinTwo_ext <;> norm_num),
    fun x _ hx1 ↦ (hline x hx1).1, fun x _ hx1 ↦ ⟨(hline x hx1).2.1, (hline x hx1).2.2.1⟩,
    fun x _ hx1 ↦ (hline x hx1).2.2.2, ⟨(1 / 2 : ℝ) • planarBasis 1, mem_ball_half_basis1,
      fun h ↦ by have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h; simp at h1⟩⟩

end Witnesses

end Elasticity
