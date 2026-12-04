module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Pucci Extremal Operators, Spectral Traces, and Uniformly Elliptic Operators

Under standard Lean axioms, this module develops the finite-dimensional matrix and differential
theory of Pucci extremal operators and autonomous uniformly elliptic fully nonlinear operators on
`EuclideanSpace ℝ ι`:

* `pucciAdmissibleSet`: Loewner bounds `λ • 1 ≤ A ≤ Λ • 1`, quadratic-form characterization, and
  bridge to `TauCeti.PDE.UniformlyEllipticOn`.
* `matrixPosPartTrace`, `matrixNegPartTrace`, `pucciMax`, `pucciMin`: spectral traces, attained
  variational duality, sublinear calculus, monotonicity, and product-topology continuity.
* `IsUniformlyElliptic`: autonomous `(λ, Λ)`-uniform ellipticity, Caffarelli–Cabré PSD equivalence,
  dual reflection `M ↦ -F (-M)`, Loewner monotonicity, and continuity on symmetric matrices.
* `pureSecondDeriv`: directional second derivatives, second difference quotient limits, fourth-order
  Schwarz symmetry, and Pucci linearization for convex and concave `C⁴` solutions.

## Main definitions

* `PaperLib.PDE.pucciAdmissibleSet`, `PaperLib.PDE.matrixPosPartTrace`,
  `PaperLib.PDE.matrixNegPartTrace`, `PaperLib.PDE.pucciMax`, `PaperLib.PDE.pucciMin`,
  `PaperLib.PDE.IsUniformlyElliptic`, `PaperLib.PDE.pureSecondDeriv`

## Main results

* `PaperLib.PDE.isHermitian_coefficientSymmetricPart`,
  `PaperLib.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMax`,
  `PaperLib.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin`,
  `PaperLib.PDE.pucciMax_eq_mul_matrixPosPartTrace_sub`,
  `PaperLib.PDE.pucciMin_eq_mul_matrixPosPartTrace_sub`,
  `PaperLib.PDE.isUniformlyElliptic_iff_posSemidef`,
  `PaperLib.PDE.pucciMin_hessian_sum_pureSecondDeriv_nonpos`,
  `PaperLib.PDE.pucciMax_hessian_sum_pureSecondDeriv_nonneg`

## References

* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloquium Publications
  **43**, American Mathematical Society, 1995, Chapters 2 and 6.
* L. C. Evans, *Partial Differential Equations*, 2nd edition, Graduate Studies in Mathematics
  **19**, American Mathematical Society, 2010, Chapter 9.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, Chapter 17.

## Tags

Pucci extremal operators, uniform ellipticity, spectral trace, pure second derivative
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter Matrix Set Unitary
open TauCeti.PDE (coefficientSymmetricPart coefficientSymmetricPart_isSymm
  coefficientSymmetricPart_apply coefficientSymmetricPart_eq_self_of_isSymm
  UniformlyEllipticOn)
open scoped MatrixOrder Topology

/-! ### Private spectral and calculus helpers -/

section PrivateHelpers

private lemma min_zero_eq_neg_max_neg (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]
  · rw [min_eq_left hx.le, max_eq_left (neg_nonneg.mpr hx.le), neg_neg]

private lemma coefficientSymmetricPart_zero {ι : Type*} :
    coefficientSymmetricPart (0 : Matrix ι ι ℝ) = 0 := by
  ext i j; simp [coefficientSymmetricPart_apply]

private lemma coefficientSymmetricPart_idempotent {ι : Type*} (M : Matrix ι ι ℝ) :
    coefficientSymmetricPart (coefficientSymmetricPart M) = coefficientSymmetricPart M :=
  coefficientSymmetricPart_eq_self_of_isSymm (coefficientSymmetricPart_isSymm M)

private lemma convex_symm {ι : Type*} : Convex ℝ {M : Matrix ι ι ℝ | M.IsSymm} :=
  fun _ hM _ hN a b _ _ _ ↦ (hM.smul a).add (hN.smul b)

private lemma coordHessian_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) :
    (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).IsSymm := by
  ext i j
  simpa using hu.isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))

private lemma fderiv_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x₀ y : E) {R : ℝ} (hR : R ≠ 0) :
    fderiv ℝ (fun z ↦ f (x₀ + R • z)) y = R • fderiv ℝ f (x₀ + R • y) := by
  set g : E → E := fun z ↦ x₀ + R • z
  by_cases hf : DifferentiableAt ℝ f (g y)
  · have hg : HasFDerivAt g (R • ContinuousLinearMap.id ℝ E) y := by
      simpa [g] using ((hasFDerivAt_id y).const_smul R).const_add x₀
    change fderiv ℝ (f ∘ g) y = R • fderiv ℝ f (x₀ + R • y)
    rw [(hf.hasFDerivAt.comp y hg).fderiv]; ext v; simp [g]
  · have hnd : ¬ DifferentiableAt ℝ (f ∘ g) y := fun h ↦ hf <| by
      set ginv : E → E := fun w ↦ R⁻¹ • (w - x₀)
      rw [show f = (f ∘ g) ∘ ginv from funext fun w ↦ by simp [g, ginv, smul_inv_smul₀ hR]]
      exact ((show ginv (g y) = y by simp [g, ginv, inv_smul_smul₀ hR]) ▸ h).comp (g y)
        ((differentiableAt_id.sub (differentiableAt_const x₀)).const_smul R⁻¹)
    rw [show (fun z ↦ f (x₀ + R • z)) = f ∘ g from rfl,
      fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf, smul_zero]

private lemma tendsto_secondSymmDiffQuot_real {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    Tendsto (fun h : ℝ ↦ (g h - 2 * g 0 + g (-h)) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (deriv (deriv g) 0)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  set s := Metric.ball (0 : ℝ) δ; have hs_open : IsOpen s := Metric.isOpen_ball
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hδ_pos
  have htay (t : ℝ) : taylorWithinEval g 2 s 0 t =
      g 0 + t * deriv g 0 + t ^ 2 / 2 * deriv (deriv g) 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, sub_zero, pow_zero, pow_one, smul_eq_mul, Nat.cast_one, inv_one,
      Nat.cast_mul, mul_one, one_mul, iteratedDerivWithin_of_isOpen hs_open h0s,
      iteratedDeriv_zero, iteratedDeriv_succ]; ring
  have hlim0 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (g t - taylorWithinEval g 2 s 0 t))
      (𝓝 0) (𝓝 0) := by
    have h := taylor_tendsto (convex_ball 0 δ) h0s fun t ht ↦ (hδ ht).contDiffWithinAt
    rw [hs_open.nhdsWithin_eq h0s] at h; simpa [sub_zero, smul_eq_mul] using h
  have hadd : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (g t - taylorWithinEval g 2 s 0 t) +
      ((-t) ^ 2)⁻¹ * (g (-t) - taylorWithinEval g 2 s 0 (-t))) (𝓝[≠] 0) (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto
    simpa using (hlim0.add (hlim0.comp hneg)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun h : ℝ ↦ (g h - 2 * g 0 + g (-h)) / h ^ 2 - deriv (deriv g) 0)
      (𝓝[≠] 0) (𝓝 0) := hadd.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [htay h, htay (-h)]; field_simp [hh]; ring
  simpa using hsum.add (tendsto_const_nhds (x := deriv (deriv g) 0))

private lemma dirDeriv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a b x : E) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a :=
  congrArg (fun L : E →L[ℝ] ℝ ↦ L b)
    (((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv)

private lemma contDiffAt_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f x) (a : E) :
    ContDiffAt ℝ n (fun y ↦ fderiv ℝ f y a) x :=
  (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp x (hf.fderiv_right le_rfl)

private lemma dirDeriv_swap_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z a) y b) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z b) y a) :=
  (hf.eventually (by simp)).mono fun _ hy ↦ TauCeti.fderiv_fderiv_apply_comm hy (by simp) a b

private lemma eventually_add_sub_smul_mem {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (s : Finset κ) (σ : κ → E) :
    ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ s, x + h • σ j ∈ Ω ∧ x - h • σ j ∈ Ω := by
  refine s.eventually_all.mpr fun j _ ↦ ?_
  have h1 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), x + h • σ j ∈ Ω :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hx)
  have h2 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), x - h • σ j ∈ Ω :=
    (continuousAt_const.sub (continuousAt_id.smul continuousAt_const)).preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hx)
  exact h1.and h2

end PrivateHelpers

/-! ### Symmetric part and Pucci admissible coefficient sets -/

section SymmetricPartAndAdmissible

/-- The symmetric part `TauCeti.PDE.coefficientSymmetricPart M = (M + Mᵀ) / 2` of any real
square matrix `M` is Hermitian. -/
theorem isHermitian_coefficientSymmetricPart {ι : Type*} (M : Matrix ι ι ℝ) :
    (coefficientSymmetricPart M).IsHermitian :=
  isHermitian_iff_isSymm.2 (coefficientSymmetricPart_isSymm M)

/-- The Pucci admissible coefficient set `𝒜_{λ, Λ}` on index type `ι`, consisting of all real
symmetric `ι × ι` matrices `A` satisfying `λ • 1 ≤ A ≤ Λ • 1` in the Loewner order. -/
@[expose] def pucciAdmissibleSet (ι : Type*) [DecidableEq ι] (lam Lam : ℝ) :
    Set (Matrix ι ι ℝ) :=
  {A : Matrix ι ι ℝ |
    A.IsSymm ∧ lam • (1 : Matrix ι ι ℝ) ≤ A ∧ A ≤ Lam • (1 : Matrix ι ι ℝ)}

/-- Membership criterion for `PaperLib.PDE.pucciAdmissibleSet`. -/
@[grind =]
theorem mem_pucciAdmissibleSet_iff {ι : Type*} [DecidableEq ι] {lam Lam : ℝ}
    {A : Matrix ι ι ℝ} :
    A ∈ pucciAdmissibleSet ι lam Lam ↔
      A.IsSymm ∧ lam • (1 : Matrix ι ι ℝ) ≤ A ∧
        A ≤ Lam • (1 : Matrix ι ι ℝ) := Iff.rfl

/-- Every matrix in `pucciAdmissibleSet ι lam Lam` is symmetric. -/
theorem isSymm_of_mem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] {lam Lam : ℝ}
    {A : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam) : A.IsSymm := hA.1

/-- Lower Loewner bound `lam • 1 ≤ A` for every matrix in `pucciAdmissibleSet ι lam Lam`. -/
theorem smul_one_le_of_mem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] {lam Lam : ℝ}
    {A : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam) :
    lam • (1 : Matrix ι ι ℝ) ≤ A := hA.2.1

/-- Upper Loewner bound `A ≤ Lam • 1` for every matrix in `pucciAdmissibleSet ι lam Lam`. -/
theorem le_smul_one_of_mem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] {lam Lam : ℝ}
    {A : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam) :
    A ≤ Lam • (1 : Matrix ι ι ℝ) := hA.2.2

/-- Widening `[lam, Lam]` to `[lam', Lam']` enlarges `pucciAdmissibleSet`. -/
theorem pucciAdmissibleSet_mono {ι : Type*} [DecidableEq ι] {lam Lam lam' Lam' : ℝ}
    (hlo : lam' ≤ lam) (hhi : Lam ≤ Lam') :
    pucciAdmissibleSet ι lam Lam ⊆ pucciAdmissibleSet ι lam' Lam' := fun _ hA ↦ by
  have h1 : lam' • (1 : Matrix ι ι ℝ) ≤ lam • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hlo)
  have h2 : Lam • (1 : Matrix ι ι ℝ) ≤ Lam' • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr hhi)
  exact ⟨hA.1, h1.trans hA.2.1, hA.2.2.trans h2⟩

/-- Whenever `λ ≤ c ≤ Λ`, the isotropic matrix `c • 1` belongs to
`pucciAdmissibleSet ι lam Lam`. -/
theorem smul_one_mem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] {lam Lam c : ℝ}
    (hlo : lam ≤ c) (hhi : c ≤ Lam) :
    c • (1 : Matrix ι ι ℝ) ∈ pucciAdmissibleSet ι lam Lam := by
  rw [mem_pucciAdmissibleSet_iff]
  refine ⟨isSymm_one.smul c, ?_, ?_⟩
  · rw [Matrix.le_iff, ← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.2 hlo)
  · rw [Matrix.le_iff, ← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.2 hhi)

/-- For `λ ≤ Λ`, the Pucci admissible set `pucciAdmissibleSet ι lam Lam` is nonempty,
witnessed by `λ • 1`. -/
theorem pucciAdmissibleSet_nonempty {ι : Type*} [DecidableEq ι] {lam Lam : ℝ} (hlam : lam ≤ Lam) :
    (pucciAdmissibleSet ι lam Lam).Nonempty :=
  ⟨lam • (1 : Matrix ι ι ℝ), smul_one_mem_pucciAdmissibleSet le_rfl hlam⟩

/-- When `λ = Λ = c`, `pucciAdmissibleSet ι c c` consists solely of `c • 1`. -/
@[simp]
theorem mem_pucciAdmissibleSet_same_iff {ι : Type*} [DecidableEq ι] {c : ℝ}
    {A : Matrix ι ι ℝ} :
    A ∈ pucciAdmissibleSet ι c c ↔ A = c • (1 : Matrix ι ι ℝ) := by
  refine ⟨fun hA ↦ le_antisymm hA.2.2 hA.2.1, fun hA ↦ ?_⟩
  rw [hA]; exact smul_one_mem_pucciAdmissibleSet le_rfl le_rfl

/-- Quadratic-form characterization of `PaperLib.PDE.pucciAdmissibleSet`: `A` belongs to
`pucciAdmissibleSet ι lam Lam` iff `A` is symmetric and
`λ ‖ξ‖² ≤ A.toQuadraticForm' ξ ≤ Λ ‖ξ‖²` for every `ξ : EuclideanSpace ℝ ι`. -/
theorem mem_pucciAdmissibleSet_iff_toQuadraticForm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam : ℝ} {A : Matrix ι ι ℝ} :
    A ∈ pucciAdmissibleSet ι lam Lam ↔ A.IsSymm ∧ ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := by
  have hnorm_vec (v : ι → ℝ) : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm
  refine ⟨fun ⟨hA, hlo, hhi⟩ ↦ ⟨hA, fun ξ ↦ ⟨?_, ?_⟩⟩, fun ⟨hA, hq⟩ ↦ ⟨hA, ?_, ?_⟩⟩
  · have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg ξ.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg, hnorm_vec ξ.ofLp, WithLp.toLp_ofLp] at h
    rwa [Matrix.toQuadraticForm'_apply]
  · have h := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg ξ.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg, hnorm_vec ξ.ofLp, WithLp.toLp_ofLp] at h
    rwa [Matrix.toQuadraticForm'_apply]
  · refine Matrix.le_iff.mpr <| PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.2 (hA.sub (isSymm_one.smul lam))) fun v ↦ ?_
    have h := (hq (WithLp.toLp 2 v)).1; rw [Matrix.toQuadraticForm'_apply, ← hnorm_vec v] at h
    simpa [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  · refine Matrix.le_iff.mpr <| PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.2 ((isSymm_one.smul Lam).sub hA)) fun v ↦ ?_
    have h := (hq (WithLp.toLp 2 v)).2; rw [Matrix.toQuadraticForm'_apply, ← hnorm_vec v] at h
    simpa [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] using h

/-- Any coefficient field `a` taking values in `pucciAdmissibleSet ι lam Lam` on `Ω` with
`0 < lam ≤ Lam` satisfies `TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam`. -/
theorem uniformlyEllipticOn_of_mem_pucciAdmissibleSet {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set X} {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (ha : ∀ x ∈ Ω, a x ∈ pucciAdmissibleSet ι lam Lam) :
    UniformlyEllipticOn Ω a lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam hlamLam
    (fun x hx ξ ↦ ((mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp (ha x hx)).2 ξ).1)
    fun x hx η ξ ↦ ?_
  obtain ⟨hAsym, hAq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp (ha x hx)
  by_cases hη : η = 0; · subst hη; simp
  by_cases hξ : ξ = 0; · subst hξ; simp
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη; have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set u : EuclideanSpace ℝ ι := ‖η‖⁻¹ • η; set v : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg η)), hη_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)), hξ_pos.ne']
  have hq_nn (w : EuclideanSpace ℝ ι) : 0 ≤ (a x).toQuadraticForm' w :=
    le_trans (mul_nonneg hlam.le (sq_nonneg _)) (hAq w).1
  have huv_sym : u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (a x *ᵥ u.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAsym.eq, dotProduct_comm]
  have hq_add : (a x).toQuadraticForm' (u + v) =
      (a x).toQuadraticForm' u + 2 * (u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp)) + (a x).toQuadraticForm' v := by
    simp only [Matrix.toQuadraticForm'_apply, mulVec_add, dotProduct_add, add_dotProduct]
    rw [huv_sym]; ring
  have hq_sub : (a x).toQuadraticForm' (u - v) =
      (a x).toQuadraticForm' u - 2 * (u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp)) + (a x).toQuadraticForm' v := by
    simp only [Matrix.toQuadraticForm'_apply, mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [huv_sym]; ring
  have hu_hi := (hAq u).2; rw [hu_norm, one_pow, mul_one] at hu_hi
  have hv_hi := (hAq v).2; rw [hv_norm, one_pow, mul_one] at hv_hi
  have h0add : 0 ≤ (a x).toQuadraticForm' (u.ofLp + v.ofLp) := hq_nn (u + v)
  have h0sub : 0 ≤ (a x).toQuadraticForm' (u.ofLp - v.ofLp) := hq_nn (u - v)
  have huv_abs : |u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp)| ≤ Lam :=
    abs_le.mpr ⟨by linarith [h0sub, hq_sub], by linarith [h0add, hq_add]⟩
  have hscale : η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp) = ‖η‖ * ‖ξ‖ * (u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp)) := by
    simp only [u, v, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hη_pos.ne', hξ_pos.ne']
  rw [show (η : ι → ℝ) ⬝ᵥ (a x *ᵥ (ξ : ι → ℝ)) = η.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp) from rfl, hscale,
    abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))]
  calc ‖η‖ * ‖ξ‖ * |u.ofLp ⬝ᵥ (a x *ᵥ v.ofLp)| ≤ ‖η‖ * ‖ξ‖ * Lam :=
        mul_le_mul_of_nonneg_left huv_abs (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))
    _ = Lam * ‖η‖ * ‖ξ‖ := by ring

end SymmetricPartAndAdmissible

/-! ### Spectral traces, Pucci extremal operators, variational duality, and continuity -/

section PucciAndSpectralTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the positive parts of the real eigenvalues of `coefficientSymmetricPart M`. -/
def matrixPosPartTrace (M : Matrix ι ι ℝ) : ℝ :=
  ∑ k, max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0

/-- Sum of the negative parts of the real eigenvalues of `coefficientSymmetricPart M`, returned
as a nonnegative real number `∑ k, max (-μ k) 0`. -/
def matrixNegPartTrace (M : Matrix ι ι ℝ) : ℝ :=
  ∑ k, max (-(isHermitian_coefficientSymmetricPart M).eigenvalues k) 0

/-- Nonnegativity of `matrixPosPartTrace`. -/
theorem matrixPosPartTrace_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matrixPosPartTrace M := by
  rw [matrixPosPartTrace]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Nonnegativity of `matrixNegPartTrace`. -/
theorem matrixNegPartTrace_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matrixNegPartTrace M := by
  rw [matrixNegPartTrace]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Pucci's maximal extremal operator `ℳ⁺_{λ, Λ}(M)`, defined spectrally from the eigenvalues
of `coefficientSymmetricPart M` by `∑ k, (Λ * max (μ k) 0 + λ * min (μ k) 0)`. -/
def pucciMax (lam Lam : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  let μ := (isHermitian_coefficientSymmetricPart M).eigenvalues
  ∑ k, (Lam * max (μ k) 0 + lam * min (μ k) 0)

/-- Definitional unfolding of `PaperLib.PDE.pucciMax`. -/
theorem pucciMax_def (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam M =
      ∑ k, (Lam * max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 +
        lam * min ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0) := by
  rw [pucciMax]

/-- Pucci's minimal extremal operator `ℳ⁻_{λ, Λ}(M)`, defined spectrally from the eigenvalues
of `coefficientSymmetricPart M` by `∑ k, (λ * max (μ k) 0 + Λ * min (μ k) 0)`. -/
def pucciMin (lam Lam : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  let μ := (isHermitian_coefficientSymmetricPart M).eigenvalues
  ∑ k, (lam * max (μ k) 0 + Lam * min (μ k) 0)

/-- Definitional unfolding of `PaperLib.PDE.pucciMin`. -/
theorem pucciMin_def (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M =
      ∑ k, (lam * max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 +
        Lam * min ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0) := by
  rw [pucciMin]

/-- Spectral decomposition of `pucciMax` in terms of `matrixPosPartTrace` and
`matrixNegPartTrace`. -/
theorem pucciMax_eq_mul_matrixPosPartTrace_sub (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam M = Lam * matrixPosPartTrace M - lam * matrixNegPartTrace M := by
  rw [pucciMax_def, matrixPosPartTrace, matrixNegPartTrace,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [min_zero_eq_neg_max_neg]; ring

/-- Spectral decomposition of `pucciMin` in terms of `matrixPosPartTrace` and
`matrixNegPartTrace`. -/
theorem pucciMin_eq_mul_matrixPosPartTrace_sub (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M = lam * matrixPosPartTrace M - Lam * matrixNegPartTrace M := by
  rw [pucciMin_def, matrixPosPartTrace, matrixNegPartTrace,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [min_zero_eq_neg_max_neg]; ring

/-- Spectral identification `matrixPosPartTrace M = pucciMax 0 1 M`. -/
theorem matrixPosPartTrace_eq_pucciMax (M : Matrix ι ι ℝ) :
    matrixPosPartTrace M = pucciMax 0 1 M := by
  rw [pucciMax_eq_mul_matrixPosPartTrace_sub]; ring

/-- Spectral identification `matrixNegPartTrace M = -pucciMin 0 1 M`. -/
theorem matrixNegPartTrace_eq_neg_pucciMin (M : Matrix ι ι ℝ) :
    matrixNegPartTrace M = -pucciMin 0 1 M := by
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub]; ring

/-- The maximal Pucci operator vanishes at the zero matrix: `pucciMax lam Lam 0 = 0`. -/
@[simp, grind =]
theorem pucciMax_zero (lam Lam : ℝ) : pucciMax lam Lam (0 : Matrix ι ι ℝ) = 0 := by
  rw [pucciMax_def, (isHermitian_coefficientSymmetricPart 0).eigenvalues_eq_zero_iff.mpr
    coefficientSymmetricPart_zero]; simp

/-- The minimal Pucci operator vanishes at the zero matrix: `pucciMin lam Lam 0 = 0`. -/
@[simp, grind =]
theorem pucciMin_zero (lam Lam : ℝ) : pucciMin lam Lam (0 : Matrix ι ι ℝ) = 0 := by
  rw [pucciMin_def, (isHermitian_coefficientSymmetricPart 0).eigenvalues_eq_zero_iff.mpr
    coefficientSymmetricPart_zero]; simp

/-- The positive-part spectral trace of `0` is `0`. -/
@[simp, grind =]
theorem matrixPosPartTrace_zero : matrixPosPartTrace (0 : Matrix ι ι ℝ) = 0 := by
  rw [matrixPosPartTrace_eq_pucciMax, pucciMax_zero]

/-- The negative-part spectral trace of `0` is `0`. -/
@[simp, grind =]
theorem matrixNegPartTrace_zero : matrixNegPartTrace (0 : Matrix ι ι ℝ) = 0 := by
  rw [matrixNegPartTrace_eq_neg_pucciMin, pucciMin_zero, neg_zero]

/-- Taking the symmetric part of the matrix argument leaves `pucciMax` unchanged. -/
@[simp, grind =]
theorem pucciMax_coefficientSymmetricPart (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (coefficientSymmetricPart M) = pucciMax lam Lam M := by
  have heig : (isHermitian_coefficientSymmetricPart (coefficientSymmetricPart M)).eigenvalues =
      (isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, coefficientSymmetricPart_idempotent]
  simp only [pucciMax_def, heig]

/-- Taking the symmetric part of the matrix argument leaves `pucciMin` unchanged. -/
@[simp, grind =]
theorem pucciMin_coefficientSymmetricPart (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (coefficientSymmetricPart M) = pucciMin lam Lam M := by
  have heig : (isHermitian_coefficientSymmetricPart (coefficientSymmetricPart M)).eigenvalues =
      (isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, coefficientSymmetricPart_idempotent]
  simp only [pucciMin_def, heig]

/-- Replacing `M` by its symmetric part leaves `matrixPosPartTrace` unchanged. -/
@[simp, grind =]
theorem matrixPosPartTrace_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (coefficientSymmetricPart M) = matrixPosPartTrace M := by
  simp only [matrixPosPartTrace_eq_pucciMax, pucciMax_coefficientSymmetricPart]

/-- Replacing `M` by its symmetric part leaves `matrixNegPartTrace` unchanged. -/
@[simp, grind =]
theorem matrixNegPartTrace_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (coefficientSymmetricPart M) = matrixNegPartTrace M := by
  simp only [matrixNegPartTrace_eq_neg_pucciMin, pucciMin_coefficientSymmetricPart]

private lemma trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (M : Matrix ι ι ℝ) :
    (A * M).trace = ∑ k, (isHermitian_coefficientSymmetricPart M).eigenvalues k *
      A.toQuadraticForm' ((isHermitian_coefficientSymmetricPart M).eigenvectorBasis k) := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hAt : (A * Mᵀ).trace = (A * M).trace := by
    calc (A * Mᵀ).trace = (A * Mᵀ)ᵀ.trace := (trace_transpose _).symm
      _ = (M * Aᵀ).trace := by rw [transpose_mul, transpose_transpose]
      _ = (M * A).trace := by rw [hA.eq]
      _ = (A * M).trace := trace_mul_comm M A
  have htr : (A * M).trace = (A * coefficientSymmetricPart M).trace := by
    have hmul : A * coefficientSymmetricPart M = (1 / 2 : ℝ) • (A * M + A * Mᵀ) := by
      ext i j; simp only [Matrix.mul_apply, coefficientSymmetricPart_apply, Matrix.smul_apply,
        Matrix.add_apply, transpose_apply, smul_eq_mul]
      calc ∑ k, A i k * ((M k j + M j k) / 2)
          = ∑ k, (1 / 2) * (A i k * M k j + A i k * M j k) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (1 / 2) * (∑ k, A i k * M k j + ∑ k, A i k * M j k) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hmul, trace_smul, trace_add, hAt, smul_eq_mul]; ring
  have hspec : coefficientSymmetricPart M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  have hcyc : (A * (U * diagonal hM.eigenvalues * Uᵀ)).trace =
      (Uᵀ * A * U * diagonal hM.eigenvalues).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]; simp only [Matrix.mul_assoc]
  rw [htr]; conv_lhs => rw [hspec]
  rw [hcyc, trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diag_apply, mul_diagonal, Matrix.toQuadraticForm'_apply, mul_comm _ (hM.eigenvalues k)]
  congr 1; simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul, U, IsHermitian.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply i j]; ring

private lemma conj_diagonal_mem_pucciAdmissibleSet {lam Lam : ℝ} (U : unitaryGroup ι ℝ)
    (d : ι → ℝ) (hd : ∀ k, lam ≤ d k ∧ d k ≤ Lam) :
    ((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ) ∈
      pucciAdmissibleSet ι lam Lam := by
  set A : Matrix ι ι ℝ := (U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ
  have hUU : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hsymm : A.IsSymm := by rw [IsSymm]; simp [A, transpose_mul, Matrix.mul_assoc]
  have hsmul (c : ℝ) : c • (1 : Matrix ι ι ℝ) =
      (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ c) * (U : Matrix ι ι ℝ)ᵀ := by
    calc c • (1 : Matrix ι ι ℝ)
        = (U : Matrix ι ι ℝ) * (c • (1 : Matrix ι ι ℝ)) * (U : Matrix ι ι ℝ)ᵀ := by
          rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU]
      _ = (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ c) * (U : Matrix ι ι ℝ)ᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  refine ⟨hsymm, ?_, ?_⟩
  · rw [Matrix.le_iff, hsmul lam, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
      ← conjTranspose_eq_transpose_of_trivial]
    exact (PosSemidef.diagonal fun k ↦ sub_nonneg.2 (hd k).1).mul_mul_conjTranspose_same _
  · rw [Matrix.le_iff, hsmul Lam, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
      ← conjTranspose_eq_transpose_of_trivial]
    exact (PosSemidef.diagonal fun k ↦ sub_nonneg.2 (hd k).2).mul_mul_conjTranspose_same _

private lemma exists_mem_pucciAdmissibleSet_trace_eq_weighted {lam Lam wpos wneg : ℝ}
    (hlam : lam ≤ Lam) (hwpos : wpos = lam ∨ wpos = Lam) (hwneg : wneg = lam ∨ wneg = Lam)
    (M : Matrix ι ι ℝ) : ∃ A ∈ pucciAdmissibleSet ι lam Lam, (A * M).trace =
      ∑ k, (wpos * max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 +
        wneg * min ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0) := by
  set hM := isHermitian_coefficientSymmetricPart M; set U := hM.eigenvectorUnitary
  set d : ι → ℝ := fun k ↦ if 0 ≤ hM.eigenvalues k then wpos else wneg
  have hmem : ((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ) ∈
      pucciAdmissibleSet ι lam Lam :=
    conj_diagonal_mem_pucciAdmissibleSet U d fun k ↦ by
      by_cases hk : 0 ≤ hM.eigenvalues k <;> simp only [d, hk, ↓reduceIte]
      · rcases hwpos with h | h <;> rw [h] <;> exact ⟨le_rfl.trans (by linarith), by linarith⟩
      · rcases hwneg with h | h <;> rw [h] <;> exact ⟨le_rfl.trans (by linarith), by linarith⟩
  refine ⟨_, hmem, ?_⟩
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hmem.1 M]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUstar : (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hcol : (U : Matrix ι ι ℝ)ᵀ *ᵥ (hM.eigenvectorBasis k).ofLp = Pi.single k 1 := by
    ext i
    have hUik := congrFun (congrFun hUstar i) k; rw [Matrix.mul_apply] at hUik
    simpa [mulVec, dotProduct, U, transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      using hUik.symm
  have hq : (((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ).toQuadraticForm'
      (hM.eigenvectorBasis k)) = d k := by
    rw [Matrix.toQuadraticForm'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hcol,
      diagonal_mulVec_single, mul_one, ← dotProduct_transpose_mulVec, hcol]; simp
  rw [hq]
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · simp [d, hpos, mul_comm]
  · simp [d, not_le.mpr hneg, max_eq_right hneg.le, min_eq_left hneg.le, mul_comm]

/-- Lower variational bound: for every `A ∈ pucciAdmissibleSet ι lam Lam` and every matrix `M`,
`pucciMin lam Lam M ≤ (A * M).trace`. -/
theorem pucciMin_le_trace_mul {lam Lam : ℝ} {A : Matrix ι ι ℝ}
    (hA : A ∈ pucciAdmissibleSet ι lam Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M ≤ (A * M).trace := by
  obtain ⟨hAsymm, hAq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hAsymm M, pucciMin_def]
  set hM := isHermitian_coefficientSymmetricPart M
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm : ‖hM.eigenvectorBasis k‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k
  have hqk := hAq (hM.eigenvectorBasis k)
  rw [hnorm, one_pow, mul_one, mul_one] at hqk
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · rw [max_eq_left hpos, min_eq_right hpos, mul_zero, add_zero]; nlinarith [hqk.1]
  · rw [max_eq_right hneg.le, min_eq_left hneg.le, mul_zero, zero_add]; nlinarith [hqk.2]

/-- Upper variational bound: for every `A ∈ pucciAdmissibleSet ι lam Lam` and every matrix `M`,
`(A * M).trace ≤ pucciMax lam Lam M`. -/
theorem trace_mul_le_pucciMax {lam Lam : ℝ} {A : Matrix ι ι ℝ}
    (hA : A ∈ pucciAdmissibleSet ι lam Lam) (M : Matrix ι ι ℝ) :
    (A * M).trace ≤ pucciMax lam Lam M := by
  obtain ⟨hAsymm, hAq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hAsymm M, pucciMax_def]
  set hM := isHermitian_coefficientSymmetricPart M
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm : ‖hM.eigenvectorBasis k‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k
  have hqk := hAq (hM.eigenvectorBasis k)
  rw [hnorm, one_pow, mul_one, mul_one] at hqk
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · rw [max_eq_left hpos, min_eq_right hpos, mul_zero, add_zero]; nlinarith [hqk.2]
  · rw [max_eq_right hneg.le, min_eq_left hneg.le, mul_zero, zero_add]; nlinarith [hqk.1]

/-- Attained maximum in the variational representation of `pucciMax`. -/
theorem exists_mem_pucciAdmissibleSet_trace_eq_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M : Matrix ι ι ℝ) :
    ∃ A ∈ pucciAdmissibleSet ι lam Lam, (A * M).trace = pucciMax lam Lam M := by
  simpa only [← pucciMax_def] using
    exists_mem_pucciAdmissibleSet_trace_eq_weighted hlam (.inr rfl) (.inl rfl) M

/-- Attained minimum in the variational representation of `pucciMin`. -/
theorem exists_mem_pucciAdmissibleSet_trace_eq_pucciMin {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M : Matrix ι ι ℝ) :
    ∃ A ∈ pucciAdmissibleSet ι lam Lam, (A * M).trace = pucciMin lam Lam M := by
  simpa only [← pucciMin_def] using
    exists_mem_pucciAdmissibleSet_trace_eq_weighted hlam (.inl rfl) (.inr rfl) M

/-- Duality between `pucciMin` and `pucciMax`: `pucciMin lam Lam M = -pucciMax lam Lam (-M)`. -/
theorem pucciMin_eq_neg_pucciMax_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M = -pucciMax lam Lam (-M) := by
  apply le_antisymm
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (-M)
    have hle := pucciMin_le_trace_mul hA M; rw [Matrix.mul_neg, trace_neg] at htr; linarith
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam M
    have hle := trace_mul_le_pucciMax hA (-M); rw [Matrix.mul_neg, trace_neg] at hle; linarith

/-- Symmetric duality identity `pucciMax lam Lam (-M) = -pucciMin lam Lam M`. -/
theorem pucciMax_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (-M) = -pucciMin lam Lam M := by linarith [pucciMin_eq_neg_pucciMax_neg hlam M]

/-- Symmetric duality identity `pucciMin lam Lam (-M) = -pucciMax lam Lam M`. -/
theorem pucciMin_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (-M) = -pucciMax lam Lam M := by
      simpa using pucciMin_eq_neg_pucciMax_neg hlam (-M)

/-- Negating `M` swaps `matrixPosPartTrace` into `matrixNegPartTrace`. -/
@[simp, grind =] theorem matrixPosPartTrace_neg (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (-M) = matrixNegPartTrace M := by
  rw [matrixPosPartTrace_eq_pucciMax, matrixNegPartTrace_eq_neg_pucciMin, pucciMax_neg zero_le_one]

/-- Negating `M` swaps `matrixNegPartTrace` into `matrixPosPartTrace`. -/
@[simp, grind =] theorem matrixNegPartTrace_neg (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (-M) = matrixPosPartTrace M := by
  rw [matrixNegPartTrace_eq_neg_pucciMin, matrixPosPartTrace_eq_pucciMax, pucciMin_neg zero_le_one,
    neg_neg]

/-- Isotropic reduction of `pucciMax`: `pucciMax lam lam M = lam * M.trace`. -/
@[simp, grind =] theorem pucciMax_same_eq_mul_trace (lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam lam M = lam * M.trace := by
  have htr : (lam • (1 : Matrix ι ι ℝ) * M).trace = lam * M.trace := by
    rw [Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
  have hmem := smul_one_mem_pucciAdmissibleSet (ι := ι) (le_refl lam) (le_refl lam)
  apply le_antisymm
  · obtain ⟨A, hA, hAtr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax (le_refl lam) M
    rw [mem_pucciAdmissibleSet_same_iff] at hA; rw [← hAtr, hA, htr]
  · rw [← htr]; exact trace_mul_le_pucciMax hmem M

/-- Isotropic reduction of `pucciMin`: `pucciMin lam lam M = lam * M.trace`. -/
@[simp, grind =] theorem pucciMin_same_eq_mul_trace (lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam lam M = lam * M.trace := by
  rw [pucciMin_eq_neg_pucciMax_neg le_rfl, pucciMax_same_eq_mul_trace, trace_neg]; ring

/-- Trace decomposition `M.trace = matrixPosPartTrace M - matrixNegPartTrace M`. -/
theorem trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace (M : Matrix ι ι ℝ) :
    M.trace = matrixPosPartTrace M - matrixNegPartTrace M := by
  have h := pucciMax_eq_mul_matrixPosPartTrace_sub (1 : ℝ) 1 M
  rwa [pucciMax_same_eq_mul_trace, one_mul, one_mul, one_mul] at h

/-- Positive homogeneity of `pucciMax` for `λ ≤ Λ` and `0 ≤ c`. -/
theorem pucciMax_smul_of_nonneg {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 ≤ c)
    (M : Matrix ι ι ℝ) : pucciMax lam Lam (c • M) = c * pucciMax lam Lam M := by
  apply le_antisymm
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (c • M)
    rw [← htr, Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_pucciMax hA M) hc
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam M
    have hle := trace_mul_le_pucciMax hA (c • M)
    rwa [Matrix.mul_smul, trace_smul, smul_eq_mul, htr] at hle

/-- Positive homogeneity of `pucciMin` for `λ ≤ Λ` and `0 ≤ c`. -/
theorem pucciMin_smul_of_nonneg {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 ≤ c)
    (M : Matrix ι ι ℝ) : pucciMin lam Lam (c • M) = c * pucciMin lam Lam M := by
  rw [pucciMin_eq_neg_pucciMax_neg hlam, ← smul_neg, pucciMax_smul_of_nonneg hlam hc,
    pucciMin_eq_neg_pucciMax_neg hlam]; ring

/-- Nonpositive scalar sign-flip for `pucciMax`: `c ≤ 0` flips `pucciMax` to `pucciMin`. -/
theorem pucciMax_smul_of_nonpos {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : c ≤ 0)
    (M : Matrix ι ι ℝ) : pucciMax lam Lam (c • M) = c * pucciMin lam Lam M := by
  rw [show c • M = (-c) • (-M) by rw [neg_smul, smul_neg, neg_neg],
    pucciMax_smul_of_nonneg hlam (neg_nonneg.mpr hc), pucciMax_neg hlam]; ring

/-- Nonpositive scalar sign-flip for `pucciMin`: `c ≤ 0` flips `pucciMin` to `pucciMax`. -/
theorem pucciMin_smul_of_nonpos {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : c ≤ 0)
    (M : Matrix ι ι ℝ) : pucciMin lam Lam (c • M) = c * pucciMax lam Lam M := by
  rw [show c • M = (-c) • (-M) by rw [neg_smul, smul_neg, neg_neg],
    pucciMin_smul_of_nonneg hlam (neg_nonneg.mpr hc), pucciMin_neg hlam]; ring

/-- Ordering between `pucciMin` and `pucciMax`: `pucciMin lam Lam M ≤ pucciMax lam Lam M`. -/
theorem pucciMin_le_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M ≤ pucciMax lam Lam M := by
  obtain ⟨A, hA⟩ := pucciAdmissibleSet_nonempty (ι := ι) hlam
  exact (pucciMin_le_trace_mul hA M).trans (trace_mul_le_pucciMax hA M)

/-- Parameter monotonicity of `pucciMax`. -/
theorem pucciMax_mono_constants {lam Lam lam' Lam' : ℝ} (hlo : lam' ≤ lam) (hhi : Lam ≤ Lam')
    (M : Matrix ι ι ℝ) : pucciMax lam Lam M ≤ pucciMax lam' Lam' M := by
  rw [pucciMax_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
  nlinarith [matrixPosPartTrace_nonneg M, matrixNegPartTrace_nonneg M]

/-- Parameter monotonicity of `pucciMin`. -/
theorem pucciMin_mono_constants {lam Lam lam' Lam' : ℝ} (hlo : lam' ≤ lam) (hhi : Lam ≤ Lam')
    (M : Matrix ι ι ℝ) : pucciMin lam' Lam' M ≤ pucciMin lam Lam M := by
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMin_eq_mul_matrixPosPartTrace_sub]
  nlinarith [matrixPosPartTrace_nonneg M, matrixNegPartTrace_nonneg M]

/-- Superadditivity of `pucciMin`. -/
theorem pucciMin_add_le {lam Lam : ℝ} (hlam : lam ≤ Lam) (M N : Matrix ι ι ℝ) :
    pucciMin lam Lam M + pucciMin lam Lam N ≤ pucciMin lam Lam (M + N) := by
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam (M + N)
  rw [← htr, Matrix.mul_add, trace_add]
  exact add_le_add (pucciMin_le_trace_mul hA M) (pucciMin_le_trace_mul hA N)

/-- Subadditivity of `pucciMax`. -/
theorem pucciMax_add_le {lam Lam : ℝ} (hlam : lam ≤ Lam) (M N : Matrix ι ι ℝ) :
    pucciMax lam Lam (M + N) ≤ pucciMax lam Lam M + pucciMax lam Lam N := by
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (M + N)
  rw [← htr, Matrix.mul_add, trace_add]
  exact add_le_add (trace_mul_le_pucciMax hA M) (trace_mul_le_pucciMax hA N)

/-- Lower difference inequality for `pucciMax`. -/
theorem pucciMin_sub_le_pucciMax_sub_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) : pucciMin lam Lam (M - N) ≤ pucciMax lam Lam M - pucciMax lam Lam N := by
  have h := pucciMax_add_le hlam M (N - M)
  rw [add_sub_cancel, ← neg_sub M N, pucciMax_neg hlam] at h; linarith

/-- Upper difference inequality for `pucciMax`. -/
theorem pucciMax_sub_pucciMax_le_pucciMax_sub {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) : pucciMax lam Lam M - pucciMax lam Lam N ≤ pucciMax lam Lam (M - N) := by
  have h := pucciMax_add_le hlam N (M - N); rw [add_sub_cancel] at h; linarith

/-- Lower difference inequality for `pucciMin`. -/
theorem pucciMin_sub_le_pucciMin_sub_pucciMin {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) : pucciMin lam Lam (M - N) ≤ pucciMin lam Lam M - pucciMin lam Lam N := by
  have h := pucciMin_add_le hlam N (M - N); rw [add_sub_cancel] at h; linarith

/-- Upper difference inequality for `pucciMin`. -/
theorem pucciMin_sub_pucciMin_le_pucciMax_sub {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) : pucciMin lam Lam M - pucciMin lam Lam N ≤ pucciMax lam Lam (M - N) := by
  have h := pucciMin_add_le hlam M (N - M)
  rw [add_sub_cancel, ← neg_sub M N, pucciMin_neg hlam] at h; linarith

private lemma trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    {A M N : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam)
    (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    (A * coefficientSymmetricPart M).trace ≤ (A * coefficientSymmetricPart N).trace := by
  have hAlo : lam • (1 : Matrix ι ι ℝ) ≤ A := (mem_pucciAdmissibleSet_iff.mp hA).2.1
  have h0lam : (0 : Matrix ι ι ℝ) ≤ lam • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one.smul hlam0
  have hApsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (h0lam.trans hAlo)
  have hdiff_psd : (coefficientSymmetricPart N - coefficientSymmetricPart M).PosSemidef :=
    Matrix.le_iff.mp hle
  have htr : 0 ≤ (A * (coefficientSymmetricPart N - coefficientSymmetricPart M)).trace := by
    simpa using hApsd.trace_transpose_mul_mul_mul_nonneg hdiff_psd (1 : Matrix ι ι ℝ)
  rwa [Matrix.mul_sub, trace_sub, sub_nonneg] at htr

/-- Loewner monotonicity of `pucciMax`. -/
theorem pucciMax_mono_of_le {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {M N : Matrix ι ι ℝ} (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    pucciMax lam Lam M ≤ pucciMax lam Lam N := by
  rw [← pucciMax_coefficientSymmetricPart lam Lam M, ← pucciMax_coefficientSymmetricPart lam Lam N]
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam
    (coefficientSymmetricPart M)
  exact (htr.symm.trans_le (trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet hlam0 hA hle)).trans
    (trace_mul_le_pucciMax hA (coefficientSymmetricPart N))

/-- Loewner monotonicity of `pucciMin`. -/
theorem pucciMin_mono_of_le {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {M N : Matrix ι ι ℝ} (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    pucciMin lam Lam M ≤ pucciMin lam Lam N := by
  rw [← pucciMin_coefficientSymmetricPart lam Lam M, ← pucciMin_coefficientSymmetricPart lam Lam N]
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam
    (coefficientSymmetricPart N)
  exact (pucciMin_le_trace_mul hA (coefficientSymmetricPart M)).trans
    ((trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet hlam0 hA hle).trans_eq htr)

/-- A positive-semidefinite matrix has vanishing negative-part spectral trace. -/
theorem matrixNegPartTrace_eq_zero_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    matrixNegPartTrace M = 0 := by
  have hpsd : (coefficientSymmetricPart M).PosSemidef := by
    rwa [coefficientSymmetricPart_eq_self_of_isSymm (isHermitian_iff_isSymm.mp hM.isHermitian)]
  rw [matrixNegPartTrace]
  exact Finset.sum_eq_zero fun k _ ↦ max_eq_right (neg_nonpos.mpr (hpsd.eigenvalues_nonneg k))

/-- For a positive-semidefinite matrix, `matrixPosPartTrace M = M.trace`. -/
theorem matrixPosPartTrace_eq_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    matrixPosPartTrace M = M.trace := by
  rw [trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace,
    matrixNegPartTrace_eq_zero_of_posSemidef hM, sub_zero]

/-- Nonpositivity and trace comparison for negative-semidefinite symmetric part. -/
theorem pucciMax_le_mul_trace_and_nonpos_of_nonpos {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ Lam) {M : Matrix ι ι ℝ} (hM : coefficientSymmetricPart M ≤ 0) :
    pucciMax lam Lam M ≤ lam * M.trace ∧ lam * M.trace ≤ 0 := by
  have hpsd : (-coefficientSymmetricPart M).PosSemidef := by simpa [Matrix.le_iff] using hM
  have htr_symm : (coefficientSymmetricPart M).trace = M.trace := by
    simp only [trace, diag_apply, coefficientSymmetricPart_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htr_nonpos : M.trace ≤ 0 := by
    have h0 := hpsd.trace_nonneg; rw [trace_neg, htr_symm] at h0; linarith
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hlam0 htr_nonpos⟩
  obtain ⟨A, hA, hAtr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam
    (coefficientSymmetricPart M)
  have hAdiff : (A - lam • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.le_iff.mp (mem_pucciAdmissibleSet_iff.mp hA).2.1
  have hprod_nonneg :
      0 ≤ ((A - lam • (1 : Matrix ι ι ℝ)) * (-coefficientSymmetricPart M)).trace := by
    simpa using hAdiff.trace_transpose_mul_mul_mul_nonneg hpsd (1 : Matrix ι ι ℝ)
  rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_neg, trace_sub, trace_smul,
    smul_eq_mul, htr_symm] at hprod_nonneg
  rw [← pucciMax_coefficientSymmetricPart lam Lam M, ← hAtr]; linarith

/-- Dual lower bound on positive-semidefinite matrices. -/
theorem mul_trace_le_pucciMin_and_nonneg_of_nonneg {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ Lam) {M : Matrix ι ι ℝ} (hM : 0 ≤ M) :
    lam * M.trace ≤ pucciMin lam Lam M ∧ 0 ≤ lam * M.trace := by
  have hMsymm : M.IsSymm := isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hM).1
  have hneg : coefficientSymmetricPart (-M) ≤ 0 := by
    rw [coefficientSymmetricPart_eq_self_of_isSymm hMsymm.neg, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.nonneg_iff_posSemidef.mp hM
  obtain ⟨h1, h2⟩ := pucciMax_le_mul_trace_and_nonpos_of_nonpos hlam0 hlam hneg
  rw [pucciMax_neg hlam, trace_neg, mul_neg] at h1; rw [trace_neg, mul_neg] at h2
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `matrixPosPartTrace` in the product topology on `Matrix ι ι ℝ`. -/
@[fun_prop]
theorem continuous_matrixPosPartTrace : Continuous (matrixPosPartTrace (ι := ι)) := by
  have hsym : Continuous (fun M : Matrix ι ι ℝ ↦
      (⟨coefficientSymmetricPart M, isHermitian_coefficientSymmetricPart M⟩ :
        {A : Matrix ι ι ℝ // A.IsHermitian})) :=
    Continuous.subtype_mk (continuous_matrix fun i j ↦ by
      simp_rw [coefficientSymmetricPart_apply]
      exact ((continuous_apply_apply i j).add (continuous_apply_apply j i)).div_const 2) _
  have heig : Continuous (fun M : Matrix ι ι ℝ ↦
      (isHermitian_coefficientSymmetricPart M).eigenvalues) :=
    (Matrix.continuous_eigenvalues (n := ι) (𝕜 := ℝ)).comp hsym
  change Continuous (fun M : Matrix ι ι ℝ ↦
    ∑ k, max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0)
  have hsum : ∀ s : Finset ι, Continuous fun M : Matrix ι ι ℝ ↦
      ∑ k ∈ s, max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (((continuous_apply k).comp heig).max continuous_const).add ih
  exact hsum Finset.univ

/-- Continuity of `matrixNegPartTrace` in the product topology on `Matrix ι ι ℝ`. -/
@[fun_prop]
theorem continuous_matrixNegPartTrace : Continuous (matrixNegPartTrace (ι := ι)) := by
  rw [show (matrixNegPartTrace (ι := ι)) = fun M ↦ matrixPosPartTrace (-M) from
    funext fun M ↦ (matrixPosPartTrace_neg M).symm]
  exact continuous_matrixPosPartTrace.comp continuous_neg

/-- Continuity of `pucciMax lam Lam` in the product topology on `Matrix ι ι ℝ`. -/
@[fun_prop]
theorem continuous_pucciMax (lam Lam : ℝ) : Continuous (pucciMax (ι := ι) lam Lam) := by
  rw [show pucciMax (ι := ι) lam Lam =
      fun M ↦ Lam * matrixPosPartTrace M - lam * matrixNegPartTrace M from
    funext fun M ↦ pucciMax_eq_mul_matrixPosPartTrace_sub lam Lam M]
  exact (continuous_const.mul continuous_matrixPosPartTrace).sub
    (continuous_const.mul continuous_matrixNegPartTrace)

/-- Continuity of `pucciMin lam Lam` in the product topology on `Matrix ι ι ℝ`. -/
@[fun_prop]
theorem continuous_pucciMin (lam Lam : ℝ) : Continuous (pucciMin (ι := ι) lam Lam) := by
  rw [show pucciMin (ι := ι) lam Lam =
      fun M ↦ lam * matrixPosPartTrace M - Lam * matrixNegPartTrace M from
    funext fun M ↦ pucciMin_eq_mul_matrixPosPartTrace_sub lam Lam M]
  exact (continuous_const.mul continuous_matrixPosPartTrace).sub
    (continuous_const.mul continuous_matrixNegPartTrace)

end PucciAndSpectralTrace

/-! ### Autonomous uniformly elliptic operators -/

section UniformEllipticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Autonomous `(λ, Λ)`-uniform ellipticity: `0 < λ ≤ Λ` and
`ℳ⁻_{λ,Λ}(M - N) ≤ F(M) - F(N) ≤ ℳ⁺_{λ,Λ}(M - N)` for all symmetric `M, N`. -/
@[expose] def IsUniformlyElliptic (lam Lam : ℝ) (F : Matrix ι ι ℝ → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm →
    pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N)

/-- Characterization of `PaperLib.PDE.IsUniformlyElliptic`. -/
@[grind =]
theorem isUniformlyElliptic_iff {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} :
    IsUniformlyElliptic lam Lam F ↔
      0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm →
        pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N) := Iff.rfl

namespace IsUniformlyElliptic

variable {lam Lam lam' Lam' : ℝ} {F : Matrix ι ι ℝ → ℝ}

/-- The lower ellipticity constant is strictly positive. -/
@[grind →] theorem pos (h : IsUniformlyElliptic lam Lam F) : 0 < lam := h.1

/-- The lower ellipticity constant is at most the upper ellipticity constant. -/
@[grind →] theorem le (h : IsUniformlyElliptic lam Lam F) : lam ≤ Lam := h.2.1

/-- The upper ellipticity constant is strictly positive. -/
theorem upper_pos (h : IsUniformlyElliptic lam Lam F) : 0 < Lam := h.pos.trans_le h.le

/-- Two-sided Pucci increment bounds for symmetric matrices `M, N`. -/
theorem bounds (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) :
    pucciMin lam Lam (M - N) ≤ F M - F N ∧ F M - F N ≤ pucciMax lam Lam (M - N) := h.2.2 hM hN

/-- Lower Pucci increment bound for symmetric matrices `M, N`. -/
theorem lower_bound (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) : pucciMin lam Lam (M - N) ≤ F M - F N := (h.bounds hM hN).1

/-- Upper Pucci increment bound for symmetric matrices `M, N`. -/
theorem upper_bound (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hN : N.IsSymm) : F M - F N ≤ pucciMax lam Lam (M - N) := (h.bounds hM hN).2

/-- Widening `[lam, Lam]` to `[lam', Lam']` preserves uniform ellipticity. -/
theorem mono (h : IsUniformlyElliptic lam Lam F) (hlam' : 0 < lam')
    (hlo : lam' ≤ lam) (hhi : Lam ≤ Lam') : IsUniformlyElliptic lam' Lam' F := by
  refine isUniformlyElliptic_iff.mpr ⟨hlam', hlo.trans (h.le.trans hhi), fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hM hN
  exact ⟨(pucciMin_mono_constants hlo hhi (M - N)).trans hb.1,
    hb.2.trans (pucciMax_mono_constants hlo hhi (M - N))⟩

/-- Shifting `F` by an additive constant preserves uniform ellipticity. -/
theorem add_const (h : IsUniformlyElliptic lam Lam F) (c : ℝ) :
    IsUniformlyElliptic lam Lam (fun M ↦ F M + c) :=
  isUniformlyElliptic_iff.mpr
    ⟨h.pos, h.le, fun {_ _} hM hN ↦ by simpa [add_sub_add_right_eq_sub] using h.bounds hM hN⟩

/-- Subtracting an additive constant from `F` preserves uniform ellipticity. -/
theorem sub_const (h : IsUniformlyElliptic lam Lam F) (c : ℝ) :
    IsUniformlyElliptic lam Lam (fun M ↦ F M - c) := by
  simpa [sub_eq_add_neg] using h.add_const (-c)

/-- Scaling `F` by `c > 0` scales the ellipticity constants by `c`. -/
theorem smul (h : IsUniformlyElliptic lam Lam F) {c : ℝ} (hc : 0 < c) :
    IsUniformlyElliptic (c * lam) (c * Lam) (fun M ↦ c * F M) := by
  refine isUniformlyElliptic_iff.mpr
    ⟨mul_pos hc h.pos, mul_le_mul_of_nonneg_left h.le hc.le, fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hM hN
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub] at hb ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- Dual reflection `M ↦ -F (-M)` preserves `(λ, Λ)`-uniform ellipticity. -/
theorem neg_neg (h : IsUniformlyElliptic lam Lam F) :
    IsUniformlyElliptic lam Lam (fun M ↦ -F (-M)) := by
  refine isUniformlyElliptic_iff.mpr ⟨h.pos, h.le, fun {M N} hM hN ↦ ?_⟩
  have hb := h.bounds hN.neg hM.neg
  rw [show -N - -M = M - N by abel] at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Uniformly elliptic operators are monotone in the Loewner order on symmetric matrices. -/
theorem mono_loewner (h : IsUniformlyElliptic lam Lam F) {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hle : M ≤ N) : F M ≤ F N := by
  linarith [mul_trace_le_pucciMin_and_nonneg_of_nonneg h.pos.le h.le
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hle)), h.lower_bound hN hM]

/-- Uniformly elliptic operators are continuous on the subspace of symmetric matrices. -/
theorem continuousOn_symm (h : IsUniformlyElliptic lam Lam F) :
    ContinuousOn F {M : Matrix ι ι ℝ | M.IsSymm} := by
  intro M hM; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim {G : Matrix ι ι ℝ → ℝ} (hGc : Continuous G) (hG0 : G 0 = 0) :
      Tendsto (fun N : Matrix ι ι ℝ ↦ G (N - M)) (𝓝[{N | N.IsSymm}] M) (𝓝 0) := by
    have hc : Continuous fun N : Matrix ι ι ℝ ↦ G (N - M) :=
      hGc.comp (continuous_id.sub continuous_const)
    simpa [sub_self, hG0] using (hc.continuousAt (x := M).tendsto).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ <| by
    simpa using (hlim (continuous_pucciMin lam Lam) (pucciMin_zero lam Lam)).neg.max
      (hlim (continuous_pucciMax lam Lam) (pucciMax_zero lam Lam))
  filter_upwards [self_mem_nhdsWithin] with N hN
  obtain ⟨hb1, hb2⟩ := h.bounds hN hM; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_max_left (-pucciMin lam Lam (N - M)) (pucciMax lam Lam (N - M))],
    hb2.trans (le_max_right _ _)⟩

end IsUniformlyElliptic

/-- Caffarelli–Cabré equivalence: autonomous `(λ, Λ)`-uniform ellipticity is equivalent to
`0 < λ ≤ Λ` and `λ · tr(P) ≤ F(M + P) - F(M) ≤ Λ · tr(P)` for symmetric `M` and PSD `P`. -/
theorem isUniformlyElliptic_iff_posSemidef {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ} :
    IsUniformlyElliptic lam Lam F ↔
      0 < lam ∧ lam ≤ Lam ∧ ∀ ⦃M P : Matrix ι ι ℝ⦄, M.IsSymm → P.PosSemidef →
        lam * P.trace ≤ F (M + P) - F M ∧ F (M + P) - F M ≤ Lam * P.trace := by
  rw [isUniformlyElliptic_iff]; constructor
  · rintro ⟨hlam, hle, hb⟩; refine ⟨hlam, hle, fun {M P} hM hP ↦ ?_⟩
    have h1 := hb (hM.add (isHermitian_iff_isSymm.mp hP.isHermitian)) hM
    rwa [add_sub_cancel_left, pucciMin_eq_mul_matrixPosPartTrace_sub,
      pucciMax_eq_mul_matrixPosPartTrace_sub, matrixPosPartTrace_eq_trace_of_posSemidef hP,
      matrixNegPartTrace_eq_zero_of_posSemidef hP, mul_zero, mul_zero, sub_zero, sub_zero] at h1
  · rintro ⟨hlam, hle, hb⟩; refine ⟨hlam, hle, fun {M N} hM hN ↦ ?_⟩
    set D := M - N; set hD := isHermitian_coefficientSymmetricPart D
    set U : Matrix ι ι ℝ := (hD.eigenvectorUnitary : Matrix ι ι ℝ)
    set dp : ι → ℝ := fun k ↦ max (hD.eigenvalues k) 0
    set dm : ι → ℝ := fun k ↦ max (-hD.eigenvalues k) 0
    set Dp := U * diagonal dp * Uᵀ; set Dm := U * diagonal dm * Uᵀ
    have hpsd (d : ι → ℝ) (hd : ∀ k, 0 ≤ d k) : (U * diagonal d * Uᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U
    have htr (d : ι → ℝ) : (U * diagonal d * Uᵀ).trace = ∑ k, d k := by
      have hU : Uᵀ * U = 1 := by
        simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hD.eigenvectorUnitary
      rw [trace_mul_cycle, hU, one_mul, trace_diagonal]
    have hspec : coefficientSymmetricPart D = U * diagonal hD.eigenvalues * Uᵀ := by
      simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hD.spectral_theorem
    have hdiff : Dp - Dm = D := by
      calc Dp - Dm = U * (diagonal dp - diagonal dm) * Uᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal hD.eigenvalues * Uᵀ := by
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dp, dm]
        _ = D := hspec.symm.trans (coefficientSymmetricPart_eq_self_of_isSymm (hM.sub hN))
    have heq_mat : N + Dp = M + Dm := by
      rw [show N + Dp = N + (Dp - Dm) + Dm by abel, hdiff]; simp only [D]; abel
    obtain ⟨hp_lo, hp_hi⟩ := hb hN (hpsd dp fun _ ↦ le_max_right _ _)
    obtain ⟨hm_lo, hm_hi⟩ := hb hM (hpsd dm fun _ ↦ le_max_right _ _)
    rw [heq_mat, htr dp, ← matrixPosPartTrace] at hp_lo hp_hi
    rw [htr dm, ← matrixNegPartTrace] at hm_lo hm_hi
    rw [pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
    exact ⟨by linarith, by linarith⟩

/-- The matrix trace is `(λ, Λ)`-uniformly elliptic whenever `0 < λ ≤ 1 ≤ Λ`. -/
theorem isUniformlyElliptic_trace {lam Lam : ℝ} (hlam : 0 < lam) (hlo : lam ≤ 1) (hhi : 1 ≤ Lam) :
    IsUniformlyElliptic lam Lam (Matrix.trace (n := ι) (R := ℝ)) := by
  rw [isUniformlyElliptic_iff]; refine ⟨hlam, hlo.trans hhi, fun {M N} _ _ ↦ ?_⟩
  rw [← trace_sub, trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace,
    pucciMin_eq_mul_matrixPosPartTrace_sub, pucciMax_eq_mul_matrixPosPartTrace_sub]
  exact ⟨by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)],
    by nlinarith [matrixPosPartTrace_nonneg (M - N), matrixNegPartTrace_nonneg (M - N)]⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is `(λ, Λ)`-uniformly elliptic for `0 < λ ≤ Λ`. -/
theorem isUniformlyElliptic_pucciMax {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    IsUniformlyElliptic lam Lam (pucciMax (ι := ι) lam Lam) :=
  isUniformlyElliptic_iff.mpr ⟨hlam, hle, fun {_ _} _ _ ↦
    ⟨pucciMin_sub_le_pucciMax_sub_pucciMax hle _ _,
      pucciMax_sub_pucciMax_le_pucciMax_sub hle _ _⟩⟩

/-- Pucci's minimal operator `pucciMin lam Lam` is `(λ, Λ)`-uniformly elliptic for `0 < λ ≤ Λ`. -/
theorem isUniformlyElliptic_pucciMin {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    IsUniformlyElliptic lam Lam (pucciMin (ι := ι) lam Lam) :=
  isUniformlyElliptic_iff.mpr ⟨hlam, hle, fun {_ _} _ _ ↦
    ⟨pucciMin_sub_le_pucciMin_sub_pucciMin hle _ _,
      pucciMin_sub_pucciMin_le_pucciMax_sub hle _ _⟩⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is convex on `Set.univ` whenever `lam ≤ Lam`. -/
theorem convexOn_univ_pucciMax {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConvexOn ℝ Set.univ (pucciMax (ι := ι) lam Lam) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (pucciMax_add_le hle _ _).trans_eq (by
    rw [pucciMax_smul_of_nonneg hle ha, pucciMax_smul_of_nonneg hle hb]; simp [smul_eq_mul])⟩

/-- Pucci's maximal operator `pucciMax lam Lam` is convex on symmetric matrices when `lam ≤ Lam`. -/
theorem convexOn_symm_pucciMax {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} (pucciMax (ι := ι) lam Lam) :=
  (convexOn_univ_pucciMax hle).subset (subset_univ _) convex_symm

/-- Pucci's minimal operator `pucciMin lam Lam` is concave on `Set.univ` whenever `lam ≤ Lam`. -/
theorem concaveOn_univ_pucciMin {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConcaveOn ℝ Set.univ (pucciMin (ι := ι) lam Lam) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ le_trans (by
    rw [pucciMin_smul_of_nonneg hle ha, pucciMin_smul_of_nonneg hle hb]; simp [smul_eq_mul])
    (pucciMin_add_le hle _ _)⟩

/-- Pucci's minimal operator `pucciMin lam Lam` is concave on symmetric matrices when
`lam ≤ Lam`. -/
theorem concaveOn_symm_pucciMin {lam Lam : ℝ} (hle : lam ≤ Lam) :
    ConcaveOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} (pucciMin (ι := ι) lam Lam) :=
  (concaveOn_univ_pucciMin hle).subset (subset_univ _) convex_symm

end UniformEllipticity

/-! ### Pure directional second derivatives and convexity/concavity linearization -/

section PureSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure directional second derivative `u_{σσ}(x) := D²u(x)(σ, σ)`. -/
def pureSecondDeriv (u : E → ℝ) (σ : E) (x : E) : ℝ := fderiv ℝ (fderiv ℝ u) x σ σ

/-- Definitional unfolding of `PaperLib.PDE.pureSecondDeriv`. -/
theorem pureSecondDeriv_def (u : E → ℝ) (σ : E) (x : E) :
    pureSecondDeriv u σ x = fderiv ℝ (fderiv ℝ u) x σ σ := by rw [pureSecondDeriv]

/-- Evaluating `pureSecondDeriv` in the zero direction gives `0`. -/
@[simp, grind =]
theorem pureSecondDeriv_zero_dir (u : E → ℝ) (x : E) :
    pureSecondDeriv u 0 x = 0 := by rw [pureSecondDeriv_def]; simp

/-- Negating the direction leaves `pureSecondDeriv` unchanged. -/
@[simp, grind =]
theorem pureSecondDeriv_neg_dir (u : E → ℝ) (σ x : E) :
    pureSecondDeriv u (-σ) x = pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def]; simp

/-- Scaling the direction by `c` scales `pureSecondDeriv` by `c²`. -/
theorem pureSecondDeriv_smul_dir (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv u (c • σ) x = c ^ 2 * pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def]
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- Adding a constant to `u` leaves `pureSecondDeriv` unchanged. -/
@[simp]
theorem pureSecondDeriv_add_const (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ u y + c) σ x = pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def,
    show fderiv ℝ (fun y ↦ u y + c) = fderiv ℝ u from funext fun _ ↦ fderiv_add_const c]

/-- Scaling `u` by `c` scales `pureSecondDeriv` by `c`. -/
theorem pureSecondDeriv_const_smul (u : E → ℝ) (c : ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ c * u y) σ x = c * pureSecondDeriv u σ x := by
  rw [pureSecondDeriv_def, pureSecondDeriv_def]
  change fderiv ℝ (fderiv ℝ (c • u)) x σ σ = c * fderiv ℝ (fderiv ℝ u) x σ σ
  rw [TauCeti.fderiv_fderiv_const_smul]; simp [smul_eq_mul]

/-- Negating `u` negates `pureSecondDeriv`. -/
@[simp]
theorem pureSecondDeriv_neg (u : E → ℝ) (σ x : E) :
    pureSecondDeriv (fun y ↦ -u y) σ x = -pureSecondDeriv u σ x := by
  simpa using pureSecondDeriv_const_smul u (-1) σ x

/-- Additivity of `pureSecondDeriv` at `C²` points. -/
theorem pureSecondDeriv_add {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (σ : E) :
    pureSecondDeriv (u + v) σ x = pureSecondDeriv u σ x + pureSecondDeriv v σ x := by
  have hev : fderiv ℝ (u + v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v :=
    ((hu.eventually (by simp)).and (hv.eventually (by simp))).mono fun y ⟨hyu, hyv⟩ ↦ by
      simpa [Pi.add_apply] using
        fderiv_add (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))
  rw [pureSecondDeriv_def, pureSecondDeriv_def, pureSecondDeriv_def, hev.fderiv_eq,
    fderiv_add (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
      (hv.hasFDerivAt_fderiv le_rfl).differentiableAt]
  simp

private lemma fderiv_const_smul_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (hc : c ≠ 0) (f : E → F) (x : E) :
    fderiv ℝ (fun z ↦ c • f z) x = c • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasFDerivAt.const_smul c).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ c • f z) x := fun h ↦ hf <| by
      rw [show f = fun z ↦ c⁻¹ • (c • f z) from funext fun z ↦ (inv_smul_smul₀ hc (f z)).symm]
      exact h.const_smul c⁻¹
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf, smul_zero]

/-- Translation and scaling rule for `pureSecondDeriv`, unconditional in `u` and `R`. -/
theorem pureSecondDeriv_comp_add_smul (u : E → ℝ) (x₀ σ y : E) (R : ℝ) :
    pureSecondDeriv (fun z ↦ u (x₀ + R • z)) σ y = R ^ 2 * pureSecondDeriv u σ (x₀ + R • y) := by
  by_cases hR : R = 0
  · subst hR
    rw [pureSecondDeriv_def, show (fun z : E ↦ u (x₀ + (0 : ℝ) • z)) = fun _ ↦ u x₀ by ext; simp,
      show fderiv ℝ (fun _ : E ↦ u x₀) = fun _ ↦ 0 by ext; simp]; simp
  · rw [pureSecondDeriv_def, pureSecondDeriv_def,
      show fderiv ℝ (fun z ↦ u (x₀ + R • z)) = fun z ↦ R • fderiv ℝ u (x₀ + R • z) from
        funext fun z ↦ fderiv_comp_add_smul u x₀ z hR,
      fderiv_const_smul_fun R hR (fun z ↦ fderiv ℝ u (x₀ + R • z)) y,
      fderiv_comp_add_smul (fderiv ℝ u) x₀ y hR]
    simp only [smul_apply, smul_eq_mul]; ring

/-- If `u` is `C^{n+2}` on an open set `Ω`, then `pureSecondDeriv u σ` is `C^n` on `Ω`. -/
theorem contDiffOn_pureSecondDeriv {n : WithTop ℕ∞} {u : E → ℝ} {Ω : Set E}
    (hu : ContDiffOn ℝ (n + 2) u Ω) (hΩ : IsOpen Ω) (σ : E) :
    ContDiffOn ℝ n (pureSecondDeriv u σ) Ω := by
  intro x hx
  have hx2 : ContDiffAt ℝ (n + 2) u x := (hu x hx).contDiffAt (hΩ.mem_nhds hx)
  have hf1 : ContDiffAt ℝ (n + 1) (fderiv ℝ u) x :=
    hx2.fderiv_right (le_of_eq (by rw [add_assoc]; rfl))
  have hf2 : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ u)) x := hf1.fderiv_right le_rfl
  have heq : pureSecondDeriv u σ =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ σ (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) σ
        (fderiv ℝ (fderiv ℝ u) y)) := funext fun y ↦ pureSecondDeriv_def u σ y
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ σ).contDiff.contDiffAt.comp x
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) σ).contDiff.contDiffAt.comp x hf2)).contDiffWithinAt

/-- Second symmetric difference quotient converges to `fderiv ℝ (fderiv ℝ f) x σ σ` for `f ∈ C²`. -/
theorem tendsto_secondSymmDiffQuot {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (σ : E) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (f (x + h • σ) - 2 • f x + f (x - h • σ))) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) x σ σ)) := by
  set γ : ℝ → E := fun t ↦ x + t • σ
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiffAt ℝ 2 (f ∘ γ) 0 :=
    (show ContDiffAt ℝ 2 f (γ 0) by simpa [γ] using hf).comp 0 hγ.contDiffAt
  have hdγ (t : ℝ) : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight σ) t := by
    simpa [γ] using (((hasFDerivAt_id t).smul_const σ).const_add x)
  have hderiv_ev : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ f (γ t) σ := by
    have hev1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := (hf.of_le (by decide)).eventually (by simp)
    have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (γ t) :=
      (hγ.continuous.continuousAt (x := (0 : ℝ))).eventually <| by
        simpa [γ] using hev1.mono fun _ hy ↦ hy.differentiableAt (by simp)
    exact hnear.mono fun t ht ↦ by
      rw [← fderiv_apply_one_eq_deriv, (ht.hasFDerivAt.comp t (hdγ t)).fderiv]; simp
  have hderiv2 : deriv (deriv (f ∘ γ)) 0 = fderiv ℝ (fderiv ℝ f) x σ σ := by
    rw [hderiv_ev.deriv_eq]
    have hfd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (γ 0) := by
      simpa [γ] using hf.hasFDerivAt_fderiv le_rfl
    have hcomp := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((ContinuousLinearMap.apply ℝ ℝ σ).hasFDerivAt.comp 0 (hfd0.comp 0 (hdγ 0))).fderiv
    rw [fderiv_apply_one_eq_deriv] at hcomp
    simpa [Function.comp_def] using hcomp
  simpa [γ, div_eq_inv_mul, smul_eq_mul, neg_smul, sub_eq_add_neg, two_nsmul, two_mul, hderiv2]
    using tendsto_secondSymmDiffQuot_real hg

/-- Fourth-order Schwarz symmetry for `pureSecondDeriv` of a `C⁴` function. -/
theorem fderiv_fderiv_pureSecondDeriv_eq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 4 u x)
    (σ v w : E) :
    fderiv ℝ (fderiv ℝ (pureSecondDeriv u σ)) x v w =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)) x σ σ := by
  have hu2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := (hu.of_le (by decide)).eventually (by simp)
  have heq_p : pureSecondDeriv u σ =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z σ) y σ :=
    hu2.mono fun y hy ↦ by
      dsimp only; rw [pureSecondDeriv_def, ← dirDeriv_eq_fderiv u σ σ y
        ((hy.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))]
  have heq_rhs : (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z w) y v :=
    hu2.mono fun y hy ↦ by
      dsimp only; rw [← dirDeriv_eq_fderiv u w v y
        ((hy.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))]
  have h1 : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ u z σ) x := contDiffAt_dirDeriv (n := 3) hu σ
  have h1w : ContDiffAt ℝ 3 (fun z ↦ fderiv ℝ u z w) x := contDiffAt_dirDeriv (n := 3) hu w
  have h2 := contDiffAt_dirDeriv (n := 2) h1 σ
  have h2w := contDiffAt_dirDeriv (n := 2) h1w σ
  have h3v := contDiffAt_dirDeriv (n := 2) h1w v
  rw [heq_p.fderiv.fderiv_eq, heq_rhs.fderiv.fderiv_eq, ← dirDeriv_eq_fderiv _ w v x
    ((h2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)),
    ← dirDeriv_eq_fderiv _ σ σ x
      ((h3v.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))]
  have hs1 := dirDeriv_swap_eventually (h1.of_le (by decide)) σ w
  have hs2 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t σ) z w) y σ) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t w) z σ) y σ :=
    (dirDeriv_swap_eventually (hu.of_le (by decide)) σ w).fderiv.mono fun y hy ↦ by
      simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L σ) hy
  have heq1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hs1.trans hs2).fderiv_eq
  have hs4 := (dirDeriv_swap_eventually h2w σ v).eq_of_nhds
  have heq2 := congrArg (fun L : E →L[ℝ] ℝ ↦ L σ)
    (dirDeriv_swap_eventually (h1w.of_le (by decide)) σ v).fderiv_eq
  exact heq1.trans (hs4.trans heq2)

end PureSecondDeriv

/-! ### Hessian second difference quotients and Pucci linearization of C⁴ solutions -/

section ConvexConcaveLinearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiffAt_sum {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset κ) (f : κ → E → ℝ) {x : E} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, f k y) x := by
  have := Classical.decEq κ
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert b t hbt iht =>
    simp_rw [Finset.sum_insert hbt]
    exact (hf b (Finset.mem_insert_self b t)).add
      (iht fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma fderiv_fderiv_sum {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset κ) (f : κ → E → ℝ) {x : E} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, f k y)) x = ∑ k ∈ s, fderiv ℝ (fderiv ℝ (f k)) x := by
  have := Classical.decEq κ
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun y : E ↦ ∑ k ∈ (∅ : Finset κ), f k y) = Function.const E (0 : ℝ) from
      funext fun _ ↦ Finset.sum_empty, fderiv_const, fderiv_zero]; simp
  | @insert a s has ih =>
    have ha : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have hs : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsum_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, f k y) x := contDiffAt_sum s f hs
    have hev : fderiv ℝ (fun y ↦ ∑ k ∈ insert a s, f k y) =ᶠ[𝓝 x]
        fderiv ℝ (f a) + fderiv ℝ (fun y ↦ ∑ k ∈ s, f k y) :=
      (((ha.of_le (m := 1) (by decide)).eventually (by decide)).and
        ((hsum_cd.of_le (m := 1) (by decide)).eventually (by decide))).mono fun y ⟨hya, hys⟩ ↦ by
        simp_rw [Finset.sum_insert has]
        exact fderiv_add (hya.differentiableAt (by decide)) (hys.differentiableAt (by decide))
    rw [hev.fderiv_eq, fderiv_add (ha.hasFDerivAt_fderiv le_rfl).differentiableAt
      (hsum_cd.hasFDerivAt_fderiv le_rfl).differentiableAt, Finset.sum_insert has, ih hs]

private lemma tendsto_sum_nhds {α κ : Type*} (s : Finset κ) (f : κ → α → ℝ) (l : Filter α)
    (a : κ → ℝ) (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (a k))) :
    Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 (∑ k ∈ s, a k)) := by
  have := Classical.decEq κ
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Entrywise convergence of averaged Hessian second symmetric difference quotients to the
Hessian of the sum of pure directional second derivatives for `C⁴` functions. -/
theorem tendsto_hessian_secondSymmDiffQuot {κ : Type*} {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • ∑ k ∈ s,
      ((Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) (x + h • σ k)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (2 : ℝ) • (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) (x - h • σ k)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) (𝓝[≠] 0)
      (𝓝 (Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
  have hu4 : ContDiffAt ℝ 4 u x := (hu x hx).contDiffAt (hΩ.mem_nhds hx)
  have hsum_cd : ∀ k ∈ s, ContDiffAt ℝ 2 (pureSecondDeriv u (σ k)) x := fun k _ ↦
    (contDiffOn_pureSecondDeriv hu hΩ (σ k) x hx).contDiffAt (hΩ.mem_nhds hx)
  set Q : ℝ → Matrix ι ι ℝ := fun h ↦ (h ^ 2)⁻¹ • ∑ k ∈ s,
    ((Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) (x + h • σ k)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      (2 : ℝ) • (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ u) (x - h • σ k)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
  set tgt : ι → ι → ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h_pi : Tendsto (fun h : ℝ ↦ fun i j ↦ Q h i j) (𝓝[≠] 0) (𝓝 tgt) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    set ei := EuclideanSpace.single i (1 : ℝ); set ej := EuclideanSpace.single j (1 : ℝ)
    have hf1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (fderiv ℝ u) y ei) x :=
      ((hu4.fderiv_right (m := 3) (by decide)).fderiv_right (m := 2) (by decide)).clm_apply
        contDiffAt_const
    have hf_cd : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (fderiv ℝ u) y ei ej) x :=
      hf1.clm_apply contDiffAt_const
    have htgt : tgt i j = ∑ k ∈ s,
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y ei ej)) x (σ k) (σ k) := by
      simp only [tgt, fderiv_fderiv_sum s (fun k ↦ pureSecondDeriv u (σ k)) hsum_cd, sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ fderiv_fderiv_pureSecondDeriv_eq hu4 (σ k) ei ej
    rw [htgt]
    have hsum_eq : (fun h : ℝ ↦ Q h i j) = fun h : ℝ ↦ ∑ k ∈ s, (h ^ 2)⁻¹ •
        (fderiv ℝ (fderiv ℝ u) (x + h • σ k) ei ej - 2 • fderiv ℝ (fderiv ℝ u) x ei ej +
          fderiv ℝ (fderiv ℝ u) (x - h • σ k) ei ej) := by
      ext h
      simp only [Q, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.of_apply, Finset.smul_sum, smul_eq_mul, ei, ej]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    exact tendsto_sum_nhds s _ (𝓝[≠] 0) _ fun k _ ↦ tendsto_secondSymmDiffQuot hf_cd (σ k)
  have hof : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  rw [show Q = (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) ∘ fun h : ℝ ↦ fun i j ↦ Q h i j from by
    funext h; ext i j; simp]
  exact (hof.tendsto tgt).comp h_pi

/-- **Convex Pucci Supersolution Linearization:** if `F` is `(λ, Λ)`-uniformly elliptic and
convex on symmetric matrices, and `u ∈ C⁴(Ω)` solves `F(D²u) = c₀` on open `Ω`, then
`pucciMin lam Lam (D²(∑ k ∈ s, pureSecondDeriv u (σ k))(x)) ≤ 0` throughout `Ω`. -/
theorem pucciMin_hessian_sum_pureSecondDeriv_nonpos {κ : Type*} {lam Lam c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F)
    (hconv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    pucciMin lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ 0 := by
  classical
  by_cases hs : s = ∅
  · subst hs
    have h0 : (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ (∅ : Finset κ),
        pureSecondDeriv u (σ k) y)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) = 0 := by
      ext i j; rw [Matrix.of_apply, show (fun y : EuclideanSpace ℝ ι ↦ ∑ k ∈ (∅ : Finset κ),
        pureSecondDeriv u (σ k) y) = 0 from by ext; simp, fderiv_zero, Pi.zero_def,
        fderiv_const_apply]; simp
    rw [h0, pucciMin_zero]
  have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
  set m : ℝ := (s.card : ℝ); have hm_pos : 0 < m := Nat.cast_pos.mpr hs_ne.card_pos
  set H : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun y ↦ Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_symm {y : EuclideanSpace ℝ ι} (hy : y ∈ Ω) : (H y).IsSymm :=
    coordHessian_isSymm (((hu y hy).contDiffAt (hΩ.mem_nhds hy)).of_le (by decide))
  set Q : ℝ → Matrix ι ι ℝ := fun h ↦ (h ^ 2)⁻¹ • ∑ k ∈ s,
    (H (x + h • σ k) - (2 : ℝ) • H x + H (x - h • σ k))
  refine le_of_tendsto ((continuous_pucciMin lam Lam).continuousAt.tendsto.comp
      (tendsto_hessian_secondSymmDiffQuot hΩ hu s σ hx)) ?_
  have hev_mem : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ k ∈ s, x + h • σ k ∈ Ω ∧ x - h • σ k ∈ Ω :=
    (eventually_add_sub_smul_mem hΩ hx s σ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev_mem, self_mem_nhdsWithin] with h hmem (hh : h ≠ 0)
  dsimp only [Function.comp_apply]; change pucciMin lam Lam (Q h) ≤ 0
  set M_plus : Matrix ι ι ℝ := m⁻¹ • ∑ k ∈ s, H (x + h • σ k)
  set M_minus : Matrix ι ι ℝ := m⁻¹ • ∑ k ∈ s, H (x - h • σ k)
  set M_avg : Matrix ι ι ℝ := (2⁻¹ : ℝ) • M_plus + (2⁻¹ : ℝ) • M_minus
  have hsym_mean (p : κ → EuclideanSpace ℝ ι) (hp : ∀ k ∈ s, p k ∈ Ω) :
      (m⁻¹ • ∑ k ∈ s, H (p k)).IsSymm := by
    ext i j; simp only [transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ (hH_symm (hp k hk)).apply i j
  have hw_sum : ∑ _k ∈ s, m⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hF_mean (p : κ → EuclideanSpace ℝ ι) (hp : ∀ k ∈ s, p k ∈ Ω) :
      F (m⁻¹ • ∑ k ∈ s, H (p k)) ≤ c₀ := by
    have hle := hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hw_sum
      fun k hk ↦ hH_symm (hp k hk)
    rw [← Finset.smul_sum] at hle
    exact hle.trans_eq <| by
      calc ∑ k ∈ s, m⁻¹ • F (H (p k)) = ∑ _k ∈ s, m⁻¹ * c₀ :=
            Finset.sum_congr rfl fun k hk ↦ by rw [smul_eq_mul, hsol _ (hp k hk)]
        _ = (∑ _k ∈ s, m⁻¹) * c₀ := (Finset.sum_mul _ _ _).symm
        _ = c₀ := by rw [hw_sum, one_mul]
  have hM_plus_symm := hsym_mean (fun k ↦ x + h • σ k) fun k hk ↦ (hmem k hk).1
  have hM_minus_symm := hsym_mean (fun k ↦ x - h • σ k) fun k hk ↦ (hmem k hk).2
  have hF_plus := hF_mean (fun k ↦ x + h • σ k) fun k hk ↦ (hmem k hk).1
  have hF_minus := hF_mean (fun k ↦ x - h • σ k) fun k hk ↦ (hmem k hk).2
  have hM_avg_symm : M_avg.IsSymm := (hM_plus_symm.smul 2⁻¹).add (hM_minus_symm.smul 2⁻¹)
  have hF_avg : F M_avg ≤ c₀ := by
    have hc := hconv.2 hM_plus_symm hM_minus_symm
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    dsimp only [M_avg, smul_eq_mul] at hc ⊢; linarith
  have hmin_avg : pucciMin lam Lam (M_avg - H x) ≤ 0 := by
    have hb := hF.lower_bound hM_avg_symm (hH_symm hx); rw [hsol x hx] at hb; linarith
  have hQ_eq : Q h = (2 * m * (h ^ 2)⁻¹) • (M_avg - H x) := by
    ext i j
    have hsum2 : ∑ k ∈ s, (H (x + h • σ k) i j - 2 * H x i j + H (x - h • σ k) i j) =
        ∑ k ∈ s, H (x + h • σ k) i j + ∑ k ∈ s, H (x - h • σ k) i j - 2 * m * H x i j := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, m]
      ring
    simp only [Q, M_avg, M_plus, M_minus, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.add_apply, smul_eq_mul]
    rw [show ∑ x_1 ∈ s, (H (x + h • σ x_1) i j - 2 * H x i j + H (x - h • σ x_1) i j) =
        ∑ k ∈ s, H (x + h • σ k) i j + ∑ k ∈ s, H (x - h • σ k) i j - 2 * m * H x i j from hsum2]
    field_simp [hm_pos.ne']
  rw [hQ_eq, pucciMin_smul_of_nonneg hF.le (by positivity)]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_avg

/-- **Convex Pucci Supersolution Linearization (globally convex `F`):** specialization when
`ConvexOn ℝ Set.univ F`. -/
theorem pucciMin_hessian_sum_pureSecondDeriv_nonpos_of_convexOn_univ {κ : Type*}
    {lam Lam c₀ : ℝ} {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} (hF : IsUniformlyElliptic lam Lam F)
    (hconv : ConvexOn ℝ Set.univ F) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    pucciMin lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ 0 :=
  pucciMin_hessian_sum_pureSecondDeriv_nonpos hF (hconv.subset (subset_univ _) convex_symm)
    hΩ hu hsol s σ hx

/-- **Concave Pucci Subsolution Linearization:** if `F` is `(λ, Λ)`-uniformly elliptic and concave
on symmetric matrices, and `u ∈ C⁴(Ω)` solves `F(D²u) = c₀` on open `Ω`, then
`0 ≤ pucciMax lam Lam (D²(∑ k ∈ s, pureSecondDeriv u (σ k))(x))` throughout `Ω`. -/
theorem pucciMax_hessian_sum_pureSecondDeriv_nonneg {κ : Type*} {lam Lam c₀ : ℝ}
    {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} F) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    0 ≤ pucciMax lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  set G : Matrix ι ι ℝ → ℝ := fun M ↦ -F (-M)
  have hG_conv : ConvexOn ℝ {M : Matrix ι ι ℝ | M.IsSymm} G := by
    refine ⟨hconc.1, fun M hM N hN a b ha hb hab ↦ ?_⟩
    have hc := hconc.2 hM.neg hN.neg ha hb hab
    rw [show a • -M + b • -N = -(a • M + b • N) by rw [smul_neg, smul_neg, ← neg_add]] at hc
    dsimp only [G, smul_eq_mul] at hc ⊢; linarith
  have hmat_neg (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
      (Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ (-f)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      -(Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    ext i j; rw [Matrix.of_apply, Matrix.neg_apply, Matrix.of_apply,
      TauCeti.fderiv_fderiv_neg]; simp
  have hsol_G : ∀ y ∈ Ω, G (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = -c₀ :=
    fun y hy ↦ by rw [hmat_neg]; dsimp only [G]; rw [neg_neg, hsol y hy]
  have hmin :=
    pucciMin_hessian_sum_pureSecondDeriv_nonpos hF.neg_neg hG_conv hΩ hu.neg hsol_G s σ hx
  have hsum_neg : (fun y ↦ ∑ k ∈ s, pureSecondDeriv (fun z ↦ -u z) (σ k) y) =
      -(fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y) := by ext y; simp [pureSecondDeriv_neg]
  change pucciMin lam Lam (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fun y ↦
    ∑ k ∈ s, pureSecondDeriv (fun z ↦ -u z) (σ k) y)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ 0 at hmin
  rw [hsum_neg, hmat_neg, pucciMin_neg hF.le] at hmin; linarith

/-- **Concave Pucci Subsolution Linearization (globally concave `F`):** specialization when
`ConcaveOn ℝ Set.univ F`. -/
theorem pucciMax_hessian_sum_pureSecondDeriv_nonneg_of_concaveOn_univ {κ : Type*}
    {lam Lam c₀ : ℝ} {F : Matrix ι ι ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} (hF : IsUniformlyElliptic lam Lam F)
    (hconc : ConcaveOn ℝ Set.univ F) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (hsol : ∀ x ∈ Ω, F (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = c₀)
    (s : Finset κ) (σ : κ → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    0 ≤ pucciMax lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ ∑ k ∈ s, pureSecondDeriv u (σ k) y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
  pucciMax_hessian_sum_pureSecondDeriv_nonneg hF (hconc.subset (subset_univ _) convex_symm)
    hΩ hu hsol s σ hx

end ConvexConcaveLinearization

section

example : IsUniformlyElliptic 1 2 (pucciMax (ι := Fin 2) 1 2) ∧
    ConvexOn ℝ Set.univ (pucciMax (ι := Fin 2) 1 2) :=
  ⟨isUniformlyElliptic_pucciMax zero_lt_one (by norm_num), convexOn_univ_pucciMax (by norm_num)⟩

example : IsUniformlyElliptic 1 2 (pucciMin (ι := Fin 2) 1 2) ∧
    ConcaveOn ℝ Set.univ (pucciMin (ι := Fin 2) 1 2) :=
  ⟨isUniformlyElliptic_pucciMin zero_lt_one (by norm_num), concaveOn_univ_pucciMin (by norm_num)⟩

example (lam Lam : ℝ) :
    ¬ IsUniformlyElliptic lam Lam (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ -M.trace) := by
  intro h; have h2 := h.bounds isSymm_one isSymm_zero
  have hmin : pucciMin lam Lam (1 : Matrix (Fin 2) (Fin 2) ℝ) = lam * 2 := by
    rw [pucciMin_eq_mul_matrixPosPartTrace_sub,
      matrixPosPartTrace_eq_trace_of_posSemidef PosSemidef.one,
      matrixNegPartTrace_eq_zero_of_posSemidef PosSemidef.one]; simp
  have htr : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp
  have h0tr : ((0 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 0 := by simp
  rw [sub_zero, hmin, htr, h0tr] at h2; linarith [h.pos, h2.1]

end

end PaperLib.PDE
