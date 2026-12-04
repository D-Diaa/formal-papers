module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Four-Wave Kinetic Collision Operator and Taylor Iterates

This module formalizes the $d$-dimensional four-wave kinetic collision operator
$\mathcal{K}(\varphi_1, \varphi_2, \varphi_3)(k)$ on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), the homogeneous wave kinetic equation (WKE)
$\partial_t n(t, k) = \mathcal{K}(n(t), n(t), n(t))(k)$ with initial datum $n(0, k) = n_0(k)$,
and its cubic Taylor/Picard iterate sequence $\mathcal{M}_m(t, k)$ scaled by a coupling parameter
$\delta$.

## Main Definitions

- `WaveKinetic.orthoHyperplaneMeasure`: canonical $(d - 1)$-dimensional Lebesgue surface measure
  on the orthogonal hyperplane $u^\perp \subset \mathbb{R}^d$ for $u \neq 0$ (and `0` for `u = 0`).
- `WaveKinetic.collisionIntegrand`: the four-wave kinetic integrand
  $\varphi_1(k_1)\varphi_2(k_2)\varphi_3(k_3) - \varphi_1(k)\varphi_2(k_2)\varphi_3(k_3) +
  \varphi_1(k_1)\varphi_2(k)\varphi_3(k_3) - \varphi_1(k_1)\varphi_2(k_2)\varphi_3(k)$.
- `WaveKinetic.rayleighJeansProfile`: the equilibrium profile $k \mapsto (a + b\|k\|^2)^{-1}$.
- `WaveKinetic.collisionOp`: the four-wave collision operator obtained by coarea reduction of
  the momentum and frequency resonance delta measures onto $v \in u^\perp$.
- `WaveKinetic.collisionOpSchwartz` and `WaveKinetic.collisionDiag`: Schwartz-space restriction
  and cubic diagonal shorthand $\varphi \mapsto \mathcal{K}(\varphi, \varphi, \varphi)$.
- `WaveKinetic.IsWKESolution`: classical solution predicate for the homogeneous wave kinetic
  equation on $[0, T]$.
- `WaveKinetic.wkeTaylorIterate`: recursive cubic Taylor/Picard iterates $\mathcal{M}_m(t, k)$.

## Main Results

- `WaveKinetic.orthoHyperplaneMeasure_eq_map_orthonormalBasis`: basis independence of the
  orthogonal hyperplane measure.
- `WaveKinetic.orthoHyperplaneMeasure_map_linearIsometryEquiv`: $O(d)$-equivariance of the
  hyperplane measure.
- `WaveKinetic.resonant_norm_sq_eq`: exact identity relating the four-wave frequency resonance
  defect to $-2\langle u, v\rangle$.
- `WaveKinetic.collisionOp_rayleighJeans_eq_zero`: vanishing of the collision operator on
  Rayleigh--Jeans equilibria $(a + b\|k\|^2)^{-1}$ ($a > 0$, $b \ge 0$).
- `WaveKinetic.collisionOp_translate` and `WaveKinetic.collisionOp_comp_linearIsometryEquiv`:
  translation and orthogonal equivariance of the collision operator.
- `WaveKinetic.wkeTaylorIterate_eq_zero_of_collisionOp_eq_zero`: vanishing of all higher Taylor
  iterates ($m \ge 1$) for any stationary equilibrium.
- Explicit examples in dimension $d = 3$: stationary Rayleigh--Jeans solutions, strict positivity
  of the Gaussian collision integrand on an orthogonal resonant quadruple, and non-existence of
  spatially constant linear-in-time WKE solutions.
-/

public section

open MeasureTheory
open scoped InnerProductSpace SchwartzMap

namespace WaveKinetic

/-! ### Resonant Hyperplane Measure -/

/-- Canonical $(d - 1)$-dimensional surface measure on the orthogonal complement
`(Submodule.span ℝ {u})ᗮ` inside `EuclideanSpace ℝ (Fin d)`, obtained by pushing forward
Lebesgue measure along the standard orthonormal basis of `(Submodule.span ℝ {u})ᗮ` when `u ≠ 0`,
and equal to `0` when `u = 0`. -/
noncomputable def orthoHyperplaneMeasure {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  if u = 0 then 0
  else
    Measure.map
      (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ)) ↦
        (((stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {u})ᗮ).repr.symm x :
          ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d)))
      volume

/-- Definitional unfolding of `orthoHyperplaneMeasure`. -/
theorem orthoHyperplaneMeasure_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    orthoHyperplaneMeasure u =
      if u = 0 then 0
      else
        Measure.map
          (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ)) ↦
            (((stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {u})ᗮ).repr.symm x :
              ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d)))
          volume := by
  rfl

/-- At `u = 0`, the orthogonal hyperplane measure is the zero measure. -/
@[simp]
theorem orthoHyperplaneMeasure_zero {d : ℕ} :
    orthoHyperplaneMeasure (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [orthoHyperplaneMeasure_def]

/-- For a nonzero vector `u ∈ ℝ^d`, the orthogonal complement `(span {u})ᗮ` has
dimension `d - 1`. -/
theorem orthoHyperplaneMeasure_finrank_orthogonal {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ = d - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set _))
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d)))) = 1 :=
    finrank_span_singleton hu
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  omega

/-- Basis independence of `orthoHyperplaneMeasure`: for any nonzero `u` and any orthonormal basis
`b` of `(Submodule.span ℝ {u})ᗮ` indexed by a finite type `ι` (in particular `Fin (d - 1)`),
`orthoHyperplaneMeasure u` equals the pushforward of `volume` along
`Submodule.subtype ∘ b.repr.symm`. -/
theorem orthoHyperplaneMeasure_eq_map_orthonormalBasis {d : ℕ} {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (b : OrthonormalBasis ι ℝ ↥(Submodule.span ℝ {u})ᗮ) :
    orthoHyperplaneMeasure u =
      Measure.map
        (fun x : EuclideanSpace ℝ ι ↦ ((b.repr.symm x : ↥(Submodule.span ℝ {u})ᗮ) :
          EuclideanSpace ℝ (Fin d)))
        volume := by
  rw [orthoHyperplaneMeasure_def, ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
  let b₀ := stdOrthonormalBasis ℝ ↥(Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ι :=
    b₀.repr.symm.trans b.repr
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ)) ↦
        ((b₀.repr.symm x : ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d))) =
      (fun y : EuclideanSpace ℝ ι ↦
        ((b.repr.symm y : ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d))) ∘ e := by
    funext x
    simp [e]
  have hmeas_b : Measurable (fun y : EuclideanSpace ℝ ι ↦
      ((b.repr.symm y : ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d))) :=
    (continuous_subtype_val.comp b.repr.symm.continuous).measurable
  have hmeas_e : Measurable e := e.continuous.measurable
  rw [hcomp, ← Measure.map_map hmeas_b hmeas_e, e.measurePreserving.map_eq]

private lemma map_stdOrthonormalBasis_congr {d : ℕ}
    {H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (h : H₁ = H₂) :
    Measure.map
      (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ H₁)) ↦
        (((stdOrthonormalBasis ℝ H₁).repr.symm x : H₁) : EuclideanSpace ℝ (Fin d)))
      volume =
    Measure.map
      (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ H₂)) ↦
        (((stdOrthonormalBasis ℝ H₂).repr.symm x : H₂) : EuclideanSpace ℝ (Fin d)))
      volume := by
  subst h
  rfl

/-- Nonzero scalar rescaling of the normal vector leaves `orthoHyperplaneMeasure` invariant. -/
theorem orthoHyperplaneMeasure_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    orthoHyperplaneMeasure (c • u) = orthoHyperplaneMeasure u := by
  by_cases hu : u = 0
  · subst hu
    simp
  · have hcu : c • u ≠ 0 := smul_ne_zero hc hu
    rw [orthoHyperplaneMeasure_def, orthoHyperplaneMeasure_def,
      ite_eq_right_iff.mpr (fun h ↦ (hcu h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    have hspan : Submodule.span ℝ ({c • u} : Set (EuclideanSpace ℝ (Fin d))) =
        Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) u
    exact map_stdOrthonormalBasis_congr (congrArg Submodule.orthogonal hspan)

/-- Negating the normal vector leaves `orthoHyperplaneMeasure` invariant. -/
@[simp]
theorem orthoHyperplaneMeasure_neg {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    orthoHyperplaneMeasure (-u) = orthoHyperplaneMeasure u := by
  simpa using orthoHyperplaneMeasure_smul (c := (-1 : ℝ)) (by norm_num) u

private lemma linearIsometryEquiv_mem_orthogonal_iff {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    R v ∈ (Submodule.span ℝ ({R u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ ↔
      v ∈ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right, R.inner_map_map]

/-- Pushing `orthoHyperplaneMeasure u` forward by an orthogonal transformation `R ∈ O(d)`
yields `orthoHyperplaneMeasure (R u)`. -/
theorem orthoHyperplaneMeasure_map_linearIsometryEquiv {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    Measure.map R (orthoHyperplaneMeasure u) = orthoHyperplaneMeasure (R u) := by
  by_cases hu : u = 0
  · subst hu
    simp
  · have hRu : R u ≠ 0 := by
      intro h
      exact hu (R.injective (by simpa using h))
    let H₁ := (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    let H₂ := (Submodule.span ℝ ({R u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    let R_sub : H₁ ≃ₗᵢ[ℝ] H₂ :=
      { toFun := fun v ↦ ⟨R v.1, (linearIsometryEquiv_mem_orthogonal_iff R u v.1).mpr v.2⟩
        invFun := fun w ↦ ⟨R.symm w.1, by
          have hw := w.2
          rw [← R.apply_symm_apply w.1] at hw
          exact (linearIsometryEquiv_mem_orthogonal_iff R u (R.symm w.1)).mp hw⟩
        left_inv := fun v ↦ Subtype.ext (R.symm_apply_apply v.1)
        right_inv := fun w ↦ Subtype.ext (R.apply_symm_apply w.1)
        map_add' := fun x y ↦ Subtype.ext (R.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (R.map_smul c x.1)
        norm_map' := fun x ↦ R.norm_map x.1 }
    let b₀ := stdOrthonormalBasis ℝ H₁
    let b := b₀.map R_sub
    rw [orthoHyperplaneMeasure_eq_map_orthonormalBasis hRu b,
      orthoHyperplaneMeasure_def, ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    have hmeas_b₀ : Measurable (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ H₁)) ↦
        ((b₀.repr.symm x : H₁) : EuclideanSpace ℝ (Fin d))) :=
      (continuous_subtype_val.comp b₀.repr.symm.continuous).measurable
    rw [Measure.map_map R.continuous.measurable hmeas_b₀]
    congr 1

/-- Almost every vector with respect to `orthoHyperplaneMeasure u` lies in the orthogonal
complement `(Submodule.span ℝ {u})ᗮ`. -/
theorem ae_mem_orthogonal_orthoHyperplaneMeasure {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ v ∂(orthoHyperplaneMeasure u), v ∈ (Submodule.span ℝ ({u} : Set _))ᗮ := by
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [orthoHyperplaneMeasure_def, ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(Submodule.span ℝ {u})ᗮ)) →
        EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (((stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {u})ᗮ).repr.symm x :
        ↥(Submodule.span ℝ {u})ᗮ) : EuclideanSpace ℝ (Fin d))
    have hf : AEMeasurable f volume :=
      (continuous_subtype_val.comp
        (stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {u})ᗮ).repr.symm.continuous).measurable
        |>.aemeasurable
    have hmeas : MeasurableSet
        {v : EuclideanSpace ℝ (Fin d) | v ∈ (Submodule.span ℝ ({u} : Set _))ᗮ} := by
      have heq :
          {v : EuclideanSpace ℝ (Fin d) | v ∈ (Submodule.span ℝ ({u} : Set _))ᗮ} =
          (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ) ⁻¹' {0} := by
        ext v
        simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [heq]
      exact (isClosed_singleton.preimage (continuous_const.inner continuous_id)).measurableSet
    rw [ae_map_iff hf hmeas]
    exact Filter.Eventually.of_forall fun x ↦
      ((stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {u})ᗮ).repr.symm x).2

/-- Almost every vector with respect to `orthoHyperplaneMeasure u` is orthogonal to `u`. -/
theorem ae_inner_eq_zero_orthoHyperplaneMeasure {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ v ∂(orthoHyperplaneMeasure u), ⟪u, v⟫_ℝ = 0 := by
  filter_upwards [ae_mem_orthogonal_orthoHyperplaneMeasure u] with v hv
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hv

/-! ### Resonant Pythagorean Identity and Four-Wave Collision Integrand -/

/-- Pythagorean identity for orthogonal vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_add_sq_of_inner_eq_zero {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (huv : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, huv]
  ring

/-- Exact four-wave frequency resonance identity: for $k_1 = k + u$, $k_3 = k + v$, and
$k_2 = k + u + v$, the quadratic frequency defect equals $-2\langle u, v\rangle$. -/
theorem resonant_norm_sq_eq {d : ℕ} (k u v : EuclideanSpace ℝ (Fin d)) :
    ‖k + u‖ ^ 2 - ‖k + u + v‖ ^ 2 + ‖k + v‖ ^ 2 - ‖k‖ ^ 2 = -2 * ⟪u, v⟫_ℝ := by
  have h1 : ‖k + u‖ ^ 2 = ‖k‖ ^ 2 + 2 * ⟪k, u⟫_ℝ + ‖u‖ ^ 2 := norm_add_sq_real k u
  have h2 : ‖k + v‖ ^ 2 = ‖k‖ ^ 2 + 2 * ⟪k, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real k v
  have h3 : ‖k + u + v‖ ^ 2 =
      ‖k‖ ^ 2 + 2 * ⟪k, u⟫_ℝ + 2 * ⟪k, v⟫_ℝ + ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [add_assoc, norm_add_sq_real, inner_add_right, norm_add_sq_real]
    ring
  linarith

/-- Frequency resonance characterization: $k_1 = k + u$, $k_3 = k + v$, $k_2 = k + u + v$
satisfies $|k_1|^2 - |k_2|^2 + |k_3|^2 - |k|^2 = 0$ if and only if $u \perp v$. -/
theorem resonant_norm_sq_eq_zero_iff {d : ℕ} (k u v : EuclideanSpace ℝ (Fin d)) :
    ‖k + u‖ ^ 2 - ‖k + u + v‖ ^ 2 + ‖k + v‖ ^ 2 - ‖k‖ ^ 2 = 0 ↔ ⟪u, v⟫_ℝ = 0 := by
  rw [resonant_norm_sq_eq]
  constructor <;> intro h <;> linarith

/-- Resonant Pythagorean identity: orthogonality `⟪u, v⟫_ℝ = 0` implies the four-wave frequency
resonance condition `‖k + u‖ ^ 2 - ‖k + u + v‖ ^ 2 + ‖k + v‖ ^ 2 - ‖k‖ ^ 2 = 0`. -/
theorem resonant_norm_sq_eq_zero {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ⟪u, v⟫_ℝ = 0) :
    ‖k + u‖ ^ 2 - ‖k + u + v‖ ^ 2 + ‖k + v‖ ^ 2 - ‖k‖ ^ 2 = 0 :=
  (resonant_norm_sq_eq_zero_iff k u v).mpr huv

/-- The four-wave kinetic collision integrand
$\varphi_1(k_1)\varphi_2(k_2)\varphi_3(k_3) - \varphi_1(k)\varphi_2(k_2)\varphi_3(k_3)
+ \varphi_1(k_1)\varphi_2(k)\varphi_3(k_3) - \varphi_1(k_1)\varphi_2(k_2)\varphi_3(k)$. -/
def collisionIntegrand {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ₁ k₁ * φ₂ k₂ * φ₃ k₃ - φ₁ k * φ₂ k₂ * φ₃ k₃ +
    φ₁ k₁ * φ₂ k * φ₃ k₃ - φ₁ k₁ * φ₂ k₂ * φ₃ k

/-- Unapplied definitional equation for `collisionIntegrand`. -/
theorem collisionIntegrand_def {d : ℕ} :
    @collisionIntegrand d =
      fun φ₁ φ₂ φ₃ k k₁ k₂ k₃ ↦
        φ₁ k₁ * φ₂ k₂ * φ₃ k₃ - φ₁ k * φ₂ k₂ * φ₃ k₃ +
          φ₁ k₁ * φ₂ k * φ₃ k₃ - φ₁ k₁ * φ₂ k₂ * φ₃ k := by
  rfl

/-- Evaluation formula for `collisionIntegrand`. -/
@[simp]
theorem collisionIntegrand_apply {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ =
      φ₁ k₁ * φ₂ k₂ * φ₃ k₃ - φ₁ k * φ₂ k₂ * φ₃ k₃ +
        φ₁ k₁ * φ₂ k * φ₃ k₃ - φ₁ k₁ * φ₂ k₂ * φ₃ k := by
  rfl

/-- `collisionIntegrand` vanishes when its first functional argument is `0`. -/
theorem collisionIntegrand_zero_left {d : ℕ}
    (φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand 0 φ₂ φ₃ k k₁ k₂ k₃ = 0 := by
  simp [collisionIntegrand_apply]

/-- `collisionIntegrand` vanishes when its second functional argument is `0`. -/
theorem collisionIntegrand_zero_mid {d : ℕ}
    (φ₁ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ 0 φ₃ k k₁ k₂ k₃ = 0 := by
  simp [collisionIntegrand_apply]

/-- `collisionIntegrand` vanishes when its third functional argument is `0`. -/
theorem collisionIntegrand_zero_right {d : ℕ}
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ φ₂ 0 k k₁ k₂ k₃ = 0 := by
  simp [collisionIntegrand_apply]

/-- Additivity of `collisionIntegrand` in its first functional argument. -/
theorem collisionIntegrand_add_left {d : ℕ}
    (φ₁ ψ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand (φ₁ + ψ₁) φ₂ φ₃ k k₁ k₂ k₃ =
      collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ + collisionIntegrand ψ₁ φ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.add_apply]
  ring

/-- Additivity of `collisionIntegrand` in its second functional argument. -/
theorem collisionIntegrand_add_mid {d : ℕ}
    (φ₁ φ₂ ψ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ (φ₂ + ψ₂) φ₃ k k₁ k₂ k₃ =
      collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ + collisionIntegrand φ₁ ψ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.add_apply]
  ring

/-- Additivity of `collisionIntegrand` in its third functional argument. -/
theorem collisionIntegrand_add_right {d : ℕ}
    (φ₁ φ₂ φ₃ ψ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ φ₂ (φ₃ + ψ₃) k k₁ k₂ k₃ =
      collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ + collisionIntegrand φ₁ φ₂ ψ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.add_apply]
  ring

/-- Homogeneity of `collisionIntegrand` in its first functional argument. -/
theorem collisionIntegrand_smul_left {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand (c • φ₁) φ₂ φ₃ k k₁ k₂ k₃ =
      c * collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneity of `collisionIntegrand` in its second functional argument. -/
theorem collisionIntegrand_smul_mid {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ (c • φ₂) φ₃ k k₁ k₂ k₃ =
      c * collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogeneity of `collisionIntegrand` in its third functional argument. -/
theorem collisionIntegrand_smul_right {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₁ φ₂ (c • φ₃) k k₁ k₂ k₃ =
      c * collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exchange symmetry of `collisionIntegrand` under swapping `(φ₁, k₁)` and `(φ₃, k₃)`. -/
theorem collisionIntegrand_swap₁₃ {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand φ₃ φ₂ φ₁ k k₃ k₂ k₁ = collisionIntegrand φ₁ φ₂ φ₃ k k₁ k₂ k₃ := by
  simp only [collisionIntegrand_apply]
  ring

/-- `collisionIntegrand` vanishes identically on any triple of constant functions. -/
theorem collisionIntegrand_const_eq_zero {d : ℕ} (c₁ c₂ c₃ : ℝ)
    (k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)) :
    collisionIntegrand (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃) k k₁ k₂ k₃ = 0 := by
  simp only [collisionIntegrand_apply]
  ring

/-- Reciprocal collision invariant lemma: if `g` is nonvanishing at `k, k₁, k₂, k₃` and
satisfies `g k₁ - g k₂ + g k₃ - g k = 0`, then `collisionIntegrand` vanishes on `g⁻¹`. -/
theorem collisionIntegrand_inv_eq_zero {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)}
    (hk : g k ≠ 0) (hk₁ : g k₁ ≠ 0) (hk₂ : g k₂ ≠ 0) (hk₃ : g k₃ ≠ 0)
    (hinv : g k₁ - g k₂ + g k₃ - g k = 0) :
    collisionIntegrand (fun x ↦ (g x)⁻¹) (fun x ↦ (g x)⁻¹) (fun x ↦ (g x)⁻¹) k k₁ k₂ k₃ = 0 := by
  simp only [collisionIntegrand_apply]
  field_simp
  linarith

/-- The Rayleigh--Jeans equilibrium profile $\varphi_{a,b}(k) = (a + b\|k\|^2)^{-1}$. -/
noncomputable def rayleighJeansProfile {d : ℕ} (a b : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (a + b * ‖k‖ ^ 2)⁻¹

/-- Unapplied definitional equation for `rayleighJeansProfile`. -/
theorem rayleighJeansProfile_def {d : ℕ} (a b : ℝ) :
    @rayleighJeansProfile d a b = fun k ↦ (a + b * ‖k‖ ^ 2)⁻¹ := by
  rfl

/-- Evaluation formula for `rayleighJeansProfile`. -/
@[simp]
theorem rayleighJeansProfile_apply {d : ℕ} (a b : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    rayleighJeansProfile a b k = (a + b * ‖k‖ ^ 2)⁻¹ := by
  rfl

/-- Positivity of `rayleighJeansProfile a b` for `a > 0` and `b ≥ 0`. -/
theorem rayleighJeansProfile_pos {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (k : EuclideanSpace ℝ (Fin d)) :
    0 < rayleighJeansProfile a b k := by
  rw [rayleighJeansProfile_apply]
  exact inv_pos.mpr (by positivity)

/-- Vanishing of `collisionIntegrand` on a Rayleigh--Jeans profile at any frequency-resonant
quadruple `(k, k₁, k₂, k₃)`. -/
theorem collisionIntegrand_rayleighJeans_eq_zero {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {k k₁ k₂ k₃ : EuclideanSpace ℝ (Fin d)}
    (hres : ‖k₁‖ ^ 2 - ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 - ‖k‖ ^ 2 = 0) :
    collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
      (rayleighJeansProfile a b) k k₁ k₂ k₃ = 0 := by
  rw [rayleighJeansProfile_def]
  refine collisionIntegrand_inv_eq_zero
    (g := fun x : EuclideanSpace ℝ (Fin d) ↦ a + b * ‖x‖ ^ 2)
    (by positivity) (by positivity) (by positivity) (by positivity) ?_
  calc
    a + b * ‖k₁‖ ^ 2 - (a + b * ‖k₂‖ ^ 2) + (a + b * ‖k₃‖ ^ 2) - (a + b * ‖k‖ ^ 2)
        = b * (‖k₁‖ ^ 2 - ‖k₂‖ ^ 2 + ‖k₃‖ ^ 2 - ‖k‖ ^ 2) := by ring
    _ = 0 := by rw [hres, mul_zero]

/-- Vanishing of `collisionIntegrand` on a Rayleigh--Jeans profile at `(k, k + u, k + u + v, k + v)`
whenever `u ⊥ v`. -/
theorem collisionIntegrand_rayleighJeans_eq_zero_of_inner {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (k : EuclideanSpace ℝ (Fin d))
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ⟪u, v⟫_ℝ = 0) :
    collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
      (rayleighJeansProfile a b) k (k + u) (k + u + v) (k + v) = 0 :=
  collisionIntegrand_rayleighJeans_eq_zero ha hb (resonant_norm_sq_eq_zero k huv)

/-! ### Four-Wave Kinetic Collision Operator -/

/-- The $d$-dimensional four-wave kinetic collision operator
$\mathcal{K}(\varphi_1, \varphi_2, \varphi_3)(k)$, expressed in coarea-reduced form over
$u \in \mathbb{R}^d$ and $v \in u^\perp$. -/
noncomputable def collisionOp {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin d),
    (2 * ‖u‖)⁻¹ *
      ∫ v : EuclideanSpace ℝ (Fin d),
        collisionIntegrand φ₁ φ₂ φ₃ k (k + u) (k + u + v) (k + v)
        ∂(orthoHyperplaneMeasure u)

/-- Definitional unfolding of `collisionOp`. -/
theorem collisionOp_def {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp φ₁ φ₂ φ₃ k =
      ∫ u : EuclideanSpace ℝ (Fin d),
        (2 * ‖u‖)⁻¹ *
          ∫ v : EuclideanSpace ℝ (Fin d),
            collisionIntegrand φ₁ φ₂ φ₃ k (k + u) (k + u + v) (k + v)
            ∂(orthoHyperplaneMeasure u) := by
  rfl

/-- `collisionOp` vanishes when its first argument is `0`. -/
@[simp]
theorem collisionOp_zero_left {d : ℕ}
    (φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp 0 φ₂ φ₃ k = 0 := by
  simp [collisionOp_def]

/-- `collisionOp` vanishes when its second argument is `0`. -/
@[simp]
theorem collisionOp_zero_mid {d : ℕ}
    (φ₁ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp φ₁ 0 φ₃ k = 0 := by
  simp [collisionOp_def]

/-- `collisionOp` vanishes when its third argument is `0`. -/
@[simp]
theorem collisionOp_zero_right {d : ℕ}
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp φ₁ φ₂ 0 k = 0 := by
  simp [collisionOp_def]

/-- Homogeneity of `collisionOp` in its first functional argument. -/
theorem collisionOp_smul_left {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp (c • φ₁) φ₂ φ₃ k = c * collisionOp φ₁ φ₂ φ₃ k := by
  rw [collisionOp_def, collisionOp_def]
  simp_rw [collisionIntegrand_smul_left, integral_const_mul, mul_left_comm (2 * ‖_‖)⁻¹ c,
    integral_const_mul]

/-- Homogeneity of `collisionOp` in its second functional argument. -/
theorem collisionOp_smul_mid {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp φ₁ (c • φ₂) φ₃ k = c * collisionOp φ₁ φ₂ φ₃ k := by
  rw [collisionOp_def, collisionOp_def]
  simp_rw [collisionIntegrand_smul_mid, integral_const_mul, mul_left_comm (2 * ‖_‖)⁻¹ c,
    integral_const_mul]

/-- Homogeneity of `collisionOp` in its third functional argument. -/
theorem collisionOp_smul_right {d : ℕ} (c : ℝ)
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp φ₁ φ₂ (c • φ₃) k = c * collisionOp φ₁ φ₂ φ₃ k := by
  rw [collisionOp_def, collisionOp_def]
  simp_rw [collisionIntegrand_smul_right, integral_const_mul, mul_left_comm (2 * ‖_‖)⁻¹ c,
    integral_const_mul]

/-- `collisionOp` vanishes identically on any triple of constant functions. -/
theorem collisionOp_const_eq_zero {d : ℕ} (c₁ c₂ c₃ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃) k = 0 := by
  simp [collisionOp_def]

/-- `collisionOp` vanishes identically on any Rayleigh--Jeans equilibrium profile
`k ↦ (a + b * ‖k‖ ^ 2)⁻¹` with `a > 0` and `b ≥ 0`. -/
theorem collisionOp_rayleighJeans_eq_zero {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp (rayleighJeansProfile a b) (rayleighJeansProfile a b)
      (rayleighJeansProfile a b) k = 0 := by
  rw [collisionOp_def]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ v : EuclideanSpace ℝ (Fin d),
        collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
          (rayleighJeansProfile a b) k (k + u) (k + u + v) (k + v)
        ∂(orthoHyperplaneMeasure u) = 0 := by
    intro u
    have hae : (fun v : EuclideanSpace ℝ (Fin d) ↦
        collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
          (rayleighJeansProfile a b) k (k + u) (k + u + v) (k + v)) =ᵐ[orthoHyperplaneMeasure u]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [ae_inner_eq_zero_orthoHyperplaneMeasure u] with v hv
      exact collisionIntegrand_rayleighJeans_eq_zero_of_inner ha hb k hv
    rw [integral_congr_ae hae, integral_zero]
  simp_rw [hinner, mul_zero, integral_zero]

/-- Translation equivariance of `collisionOp`. -/
theorem collisionOp_translate {d : ℕ}
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k h : EuclideanSpace ℝ (Fin d)) :
    collisionOp (fun x ↦ φ₁ (x + h)) (fun x ↦ φ₂ (x + h)) (fun x ↦ φ₃ (x + h)) k =
      collisionOp φ₁ φ₂ φ₃ (k + h) := by
  rw [collisionOp_def, collisionOp_def]
  congr 1
  funext u
  congr 1
  congr 1
  funext v
  simp only [collisionIntegrand_apply]
  have h1 : k + u + h = k + h + u := add_right_comm k u h
  have h2 : k + u + v + h = k + h + u + v := by abel
  have h3 : k + v + h = k + h + v := add_right_comm k v h
  rw [h1, h2, h3]

/-- Orthogonal equivariance of `collisionOp`: composing the inputs with an orthogonal
transformation `R ∈ O(d)` evaluates the collision operator at `R k`. -/
theorem collisionOp_comp_linearIsometryEquiv {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (φ₁ φ₂ φ₃ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOp (φ₁ ∘ R) (φ₂ ∘ R) (φ₃ ∘ R) k = collisionOp φ₁ φ₂ φ₃ (R k) := by
  rw [collisionOp_def, collisionOp_def]
  let eR : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    R.toHomeomorph.toMeasurableEquiv
  have hmp_vol : MeasurePreserving eR volume volume := R.measurePreserving
  conv_rhs => rw [← hmp_vol.integral_comp']
  congr 1
  funext u
  have hnorm : ‖eR u‖ = ‖u‖ := R.norm_map u
  rw [hnorm]
  congr 1
  have hmp_orth :
      MeasurePreserving eR (orthoHyperplaneMeasure u) (orthoHyperplaneMeasure (eR u)) :=
    ⟨eR.measurable, orthoHyperplaneMeasure_map_linearIsometryEquiv R u⟩
  conv_rhs => rw [← hmp_orth.integral_comp']
  congr 1
  funext v
  change collisionIntegrand (φ₁ ∘ R) (φ₂ ∘ R) (φ₃ ∘ R) k (k + u) (k + u + v) (k + v) =
    collisionIntegrand φ₁ φ₂ φ₃ (R k) (R k + R u) (R k + R u + R v) (R k + R v)
  simp only [collisionIntegrand_apply, Function.comp_apply, map_add]

/-- Restriction of the four-wave collision operator to Schwartz functions
`𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
noncomputable def collisionOpSchwartz {d : ℕ}
    (φ₁ φ₂ φ₃ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  collisionOp φ₁ φ₂ φ₃ k

/-- Unapplied definitional equation for `collisionOpSchwartz`. -/
theorem collisionOpSchwartz_def {d : ℕ} :
    @collisionOpSchwartz d =
      fun (φ₁ φ₂ φ₃ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) k ↦ collisionOp φ₁ φ₂ φ₃ k := by
  rfl

/-- Evaluation formula for `collisionOpSchwartz`. -/
@[simp]
theorem collisionOpSchwartz_apply {d : ℕ}
    (φ₁ φ₂ φ₃ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : EuclideanSpace ℝ (Fin d)) :
    collisionOpSchwartz φ₁ φ₂ φ₃ k = collisionOp φ₁ φ₂ φ₃ k := by
  rfl

/-- Cubic diagonal shorthand $\varphi \mapsto \mathcal{K}(\varphi, \varphi, \varphi)$. -/
noncomputable def collisionDiag {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  collisionOp φ φ φ k

/-- Unapplied definitional equation for `collisionDiag`. -/
theorem collisionDiag_def {d : ℕ} :
    @collisionDiag d = fun φ k ↦ collisionOp φ φ φ k := by
  rfl

/-- Evaluation formula for `collisionDiag`. -/
@[simp]
theorem collisionDiag_apply {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    collisionDiag φ k = collisionOp φ φ φ k := by
  rfl

/-! ### Wave Kinetic Equation Solution Predicate and Taylor Iterates -/

/-- A function `n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` is a classical solution to the homogeneous
four-wave kinetic equation on `[0, T]` with initial datum `n₀` if `n 0 = n₀` and for every
`t ∈ [0, T]` and `k ∈ ℝ^d`, both the inner hyperplane integral and outer `u`-integral defining
`collisionOp (n t) (n t) (n t) k` are Bochner integrable and `τ ↦ n τ k` has within-derivative
`collisionOp (n t) (n t) (n t) k` on `[0, T]` at `t`. -/
def IsWKESolution {d : ℕ} (T : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  n 0 = n₀ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : EuclideanSpace ℝ (Fin d),
      HasDerivWithinAt (fun τ ↦ n τ k)
        (collisionOp (n t) (n t) (n t) k) (Set.Icc (0 : ℝ) T) t ∧
      (∀ u : EuclideanSpace ℝ (Fin d),
        Integrable
          (fun v ↦ collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v))
          (orthoHyperplaneMeasure u)) ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (2 * ‖u‖)⁻¹ *
          ∫ v : EuclideanSpace ℝ (Fin d),
            collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v)
            ∂(orthoHyperplaneMeasure u))

/-- Definitional equality for `IsWKESolution`. -/
theorem isWKESolution_def {d : ℕ} (T : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWKESolution T n₀ n =
      (n 0 = n₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : EuclideanSpace ℝ (Fin d),
          HasDerivWithinAt (fun τ ↦ n τ k)
            (collisionOp (n t) (n t) (n t) k) (Set.Icc (0 : ℝ) T) t ∧
          (∀ u : EuclideanSpace ℝ (Fin d),
            Integrable
              (fun v ↦ collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v))
              (orthoHyperplaneMeasure u)) ∧
          Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
            (2 * ‖u‖)⁻¹ *
              ∫ v : EuclideanSpace ℝ (Fin d),
                collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v)
                ∂(orthoHyperplaneMeasure u))) := by
  rfl

/-- Logical characterization of `IsWKESolution`. -/
theorem isWKESolution_iff {d : ℕ} (T : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWKESolution T n₀ n ↔
      n 0 = n₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : EuclideanSpace ℝ (Fin d),
          HasDerivWithinAt (fun τ ↦ n τ k)
            (collisionOp (n t) (n t) (n t) k) (Set.Icc (0 : ℝ) T) t ∧
          (∀ u : EuclideanSpace ℝ (Fin d),
            Integrable
              (fun v ↦ collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v))
              (orthoHyperplaneMeasure u)) ∧
          Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
            (2 * ‖u‖)⁻¹ *
              ∫ v : EuclideanSpace ℝ (Fin d),
                collisionIntegrand (n t) (n t) (n t) k (k + u) (k + u + v) (k + v)
                ∂(orthoHyperplaneMeasure u)) :=
  Iff.rfl

/-- Any equilibrium datum `n₀` with integrable vanishing collision integral
`collisionOp n₀ n₀ n₀ = 0` yields a stationary solution to the wave kinetic equation on any
interval `[0, T]`. -/
theorem isWKESolution_const_of_collisionOp_eq_zero {d : ℕ} (T : ℝ)
    {n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (h₀ : ∀ k, collisionOp n₀ n₀ n₀ k = 0)
    (hint : ∀ k : EuclideanSpace ℝ (Fin d),
      (∀ u : EuclideanSpace ℝ (Fin d),
        Integrable
          (fun v ↦ collisionIntegrand n₀ n₀ n₀ k (k + u) (k + u + v) (k + v))
          (orthoHyperplaneMeasure u)) ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (2 * ‖u‖)⁻¹ *
          ∫ v : EuclideanSpace ℝ (Fin d),
            collisionIntegrand n₀ n₀ n₀ k (k + u) (k + u + v) (k + v)
            ∂(orthoHyperplaneMeasure u))) :
    IsWKESolution T n₀ (fun _ ↦ n₀) := by
  rw [isWKESolution_iff]
  refine ⟨rfl, fun t _ k ↦ ⟨?_, (hint k).1, (hint k).2⟩⟩
  rw [h₀ k]
  exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) (n₀ k)

/-- Every spatially constant profile is a stationary solution to the wave kinetic equation. -/
theorem isWKESolution_const {d : ℕ} (T c : ℝ) :
    IsWKESolution T (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (fun _ _ ↦ c) := by
  refine isWKESolution_const_of_collisionOp_eq_zero T
    (fun k ↦ collisionOp_const_eq_zero c c c k) (fun k ↦ ⟨fun u ↦ ?_, ?_⟩)
  · simp
  · simp

/-- Every Rayleigh--Jeans equilibrium profile `(a + b‖k‖²)⁻¹` with `a > 0` and `b ≥ 0` is a
stationary solution to the wave kinetic equation on any interval `[0, T]`. -/
theorem isWKESolution_rayleighJeans {d : ℕ} (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsWKESolution (d := d) T (rayleighJeansProfile a b) (fun _ ↦ rayleighJeansProfile a b) := by
  refine isWKESolution_const_of_collisionOp_eq_zero T
    (fun k ↦ collisionOp_rayleighJeans_eq_zero ha hb k) ?_
  intro k
  have hae : ∀ u : EuclideanSpace ℝ (Fin d),
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
          (rayleighJeansProfile a b) k (k + u) (k + u + v) (k + v)) =ᵐ[orthoHyperplaneMeasure u]
        (fun _ ↦ (0 : ℝ)) := fun u ↦ by
    filter_upwards [ae_inner_eq_zero_orthoHyperplaneMeasure u] with v hv
    exact collisionIntegrand_rayleighJeans_eq_zero_of_inner ha hb k hv
  refine ⟨fun u ↦ (integrable_zero _ _ _).congr (hae u).symm, ?_⟩
  have hzero : (fun u : EuclideanSpace ℝ (Fin d) ↦
      (2 * ‖u‖)⁻¹ *
        ∫ v : EuclideanSpace ℝ (Fin d),
          collisionIntegrand (rayleighJeansProfile a b) (rayleighJeansProfile a b)
            (rayleighJeansProfile a b) k (k + u) (k + u + v) (k + v)
          ∂(orthoHyperplaneMeasure u)) = fun _ ↦ 0 := by
    ext u
    rw [integral_congr_ae (hae u), integral_zero, mul_zero]
  rw [hzero]
  exact integrable_zero _ _ _

/-- The cubic Taylor/Picard iterate sequence $\mathcal{M}_m(t, k)$ of the wave kinetic equation
with coupling parameter `δ` and initial datum `n₀`:
$\mathcal{M}_0(t, k) = n_0(k)$ and
$\mathcal{M}_{m+1}(t, k) = \delta \sum_{n_1 + n_2 + n_3 = m}
\int_0^t \mathcal{K}(\mathcal{M}_{n_1}(\tau), \mathcal{M}_{n_2}(\tau),
\mathcal{M}_{n_3}(\tau))(k)\,d\tau$. -/
noncomputable def wkeTaylorIterate {d : ℕ} (δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => fun _ k ↦ n₀ k
  | m + 1 => fun t k ↦
      δ * ∑ p ∈ (Finset.antidiagonal m).attach,
        ∑ q ∈ (Finset.antidiagonal p.1.2).attach,
          ∫ τ in (0 : ℝ)..t,
            collisionOp
              (wkeTaylorIterate δ n₀ p.1.1 τ)
              (wkeTaylorIterate δ n₀ q.1.1 τ)
              (wkeTaylorIterate δ n₀ q.1.2 τ) k
termination_by m => m
decreasing_by
  · have hp := Finset.mem_antidiagonal.mp p.2
    omega
  · have hp := Finset.mem_antidiagonal.mp p.2
    have hq := Finset.mem_antidiagonal.mp q.2
    omega
  · have hp := Finset.mem_antidiagonal.mp p.2
    have hq := Finset.mem_antidiagonal.mp q.2
    omega

/-- Zeroth Taylor/Picard iterate equals the initial datum `n₀`. -/
@[simp]
theorem wkeTaylorIterate_zero {d : ℕ} (δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ n₀ 0 t k = n₀ k := by
  rw [wkeTaylorIterate]

/-- Recursive formula for the `(m + 1)`-st Taylor/Picard iterate. -/
theorem wkeTaylorIterate_succ {d : ℕ} (δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ n₀ (m + 1) t k =
      δ * ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal p.2,
        ∫ τ in (0 : ℝ)..t,
          collisionOp
            (wkeTaylorIterate δ n₀ p.1 τ)
            (wkeTaylorIterate δ n₀ q.1 τ)
            (wkeTaylorIterate δ n₀ q.2 τ) k := by
  conv_lhs => rw [wkeTaylorIterate]
  dsimp only
  congr 1
  rw [Finset.sum_attach (s := Finset.antidiagonal m)
    (f := fun p ↦ ∑ q ∈ (Finset.antidiagonal p.2).attach,
      ∫ τ in (0 : ℝ)..t,
        collisionOp
          (wkeTaylorIterate δ n₀ p.1 τ)
          (wkeTaylorIterate δ n₀ q.1.1 τ)
          (wkeTaylorIterate δ n₀ q.1.2 τ) k)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Finset.sum_attach (s := Finset.antidiagonal p.2)
    (f := fun q ↦ ∫ τ in (0 : ℝ)..t,
      collisionOp
        (wkeTaylorIterate δ n₀ p.1 τ)
        (wkeTaylorIterate δ n₀ q.1 τ)
        (wkeTaylorIterate δ n₀ q.2 τ) k)

/-- Closed form of the first Taylor/Picard iterate:
$\mathcal{M}_1(t, k) = \delta t\,\mathcal{K}(n_0, n_0, n_0)(k)$. -/
theorem wkeTaylorIterate_one {d : ℕ} (δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ n₀ 1 t k = δ * (t * collisionOp n₀ n₀ n₀ k) := by
  rw [wkeTaylorIterate_succ]
  have h0 : (fun τ : ℝ ↦ wkeTaylorIterate δ n₀ 0 τ) = fun _ ↦ n₀ := by
    funext τ k'
    exact wkeTaylorIterate_zero δ n₀ τ k'
  simp [h0, intervalIntegral.integral_const]

/-- Every positive-order Taylor/Picard iterate vanishes at `t = 0`. -/
theorem wkeTaylorIterate_at_zero {d : ℕ} (δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ n₀ m 0 k = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [wkeTaylorIterate_succ]
  simp [intervalIntegral.integral_same]

/-- If `n₀` is a stationary equilibrium (`collisionOp n₀ n₀ n₀ = 0`), then every higher
Taylor/Picard iterate (`m ≥ 1`) vanishes identically. -/
theorem wkeTaylorIterate_eq_zero_of_collisionOp_eq_zero {d : ℕ} (δ : ℝ)
    {n₀ : EuclideanSpace ℝ (Fin d) → ℝ} (h₀ : ∀ k, collisionOp n₀ n₀ n₀ k = 0) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ t k, wkeTaylorIterate δ n₀ m t k = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm t k
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rcases m' with _ | m''
    · rw [wkeTaylorIterate_one, h₀ k, mul_zero, mul_zero]
    · rw [wkeTaylorIterate_succ]
      have hsum :
          ∑ p ∈ Finset.antidiagonal (m'' + 1), ∑ q ∈ Finset.antidiagonal p.2,
            ∫ τ in (0 : ℝ)..t,
              collisionOp
                (wkeTaylorIterate δ n₀ p.1 τ)
                (wkeTaylorIterate δ n₀ q.1 τ)
                (wkeTaylorIterate δ n₀ q.2 τ) k = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
        have hp' : p.1 + p.2 = m'' + 1 := Finset.mem_antidiagonal.mp hp
        have hq' : q.1 + q.2 = p.2 := Finset.mem_antidiagonal.mp hq
        have hint : ∀ τ : ℝ,
            collisionOp
              (wkeTaylorIterate δ n₀ p.1 τ)
              (wkeTaylorIterate δ n₀ q.1 τ)
              (wkeTaylorIterate δ n₀ q.2 τ) k = 0 := by
          intro τ
          by_cases h1 : 1 ≤ p.1
          · have hfun : wkeTaylorIterate δ n₀ p.1 τ = 0 := by
              funext x
              exact ih p.1 (by omega) h1 τ x
            rw [hfun, collisionOp_zero_left]
          · by_cases h2 : 1 ≤ q.1
            · have hfun : wkeTaylorIterate δ n₀ q.1 τ = 0 := by
                funext x
                exact ih q.1 (by omega) h2 τ x
              rw [hfun, collisionOp_zero_mid]
            · have h3 : 1 ≤ q.2 := by omega
              have hfun : wkeTaylorIterate δ n₀ q.2 τ = 0 := by
                funext x
                exact ih q.2 (by omega) h3 τ x
              rw [hfun, collisionOp_zero_right]
        simp [hint]
      rw [hsum, mul_zero]

/-- All positive-order Taylor/Picard iterates of a spatially constant datum vanish identically. -/
theorem wkeTaylorIterate_const_eq_zero {d : ℕ} (δ c : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ (fun _ ↦ c) m t k = 0 :=
  wkeTaylorIterate_eq_zero_of_collisionOp_eq_zero δ
    (fun k' ↦ collisionOp_const_eq_zero c c c k') hm t k

/-- All positive-order Taylor/Picard iterates of a Rayleigh--Jeans equilibrium vanish
identically. -/
theorem wkeTaylorIterate_rayleighJeans_eq_zero {d : ℕ} (δ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ (rayleighJeansProfile a b) m t k = 0 :=
  wkeTaylorIterate_eq_zero_of_collisionOp_eq_zero δ
    (fun k' ↦ collisionOp_rayleighJeans_eq_zero ha hb k') hm t k

/-- Joint homogeneity of the `m`-th Taylor/Picard iterate in the coupling parameter `δ` and
initial datum `n₀`: scaling `δ ↦ a * δ` and `n₀ ↦ b • n₀` scales the `m`-th iterate by
`a ^ m * b ^ (2 * m + 1)`. -/
theorem wkeTaylorIterate_scale {d : ℕ} (a b δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ m t k, wkeTaylorIterate (a * δ) (b • n₀) m t k =
      a ^ m * b ^ (2 * m + 1) * wkeTaylorIterate δ n₀ m t k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t k
    rcases m with _ | m'
    · simp
    · rw [wkeTaylorIterate_succ, wkeTaylorIterate_succ]
      have hterm : ∀ p ∈ Finset.antidiagonal m', ∀ q ∈ Finset.antidiagonal p.2,
          ∫ τ in (0 : ℝ)..t,
            collisionOp (wkeTaylorIterate (a * δ) (b • n₀) p.1 τ)
              (wkeTaylorIterate (a * δ) (b • n₀) q.1 τ)
              (wkeTaylorIterate (a * δ) (b • n₀) q.2 τ) k =
          (a ^ m' * b ^ (2 * (m' + 1) + 1)) *
            ∫ τ in (0 : ℝ)..t,
              collisionOp (wkeTaylorIterate δ n₀ p.1 τ)
                (wkeTaylorIterate δ n₀ q.1 τ) (wkeTaylorIterate δ n₀ q.2 τ) k := by
        intro p hp q hq
        have hp' : p.1 + p.2 = m' := Finset.mem_antidiagonal.mp hp
        have hq' : q.1 + q.2 = p.2 := Finset.mem_antidiagonal.mp hq
        have ha : p.1 + q.1 + q.2 = m' := by omega
        have hb : (2 * p.1 + 1) + (2 * q.1 + 1) + (2 * q.2 + 1) = 2 * (m' + 1) + 1 := by omega
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext τ
        have h1 : wkeTaylorIterate (a * δ) (b • n₀) p.1 τ =
            (a ^ p.1 * b ^ (2 * p.1 + 1)) • wkeTaylorIterate δ n₀ p.1 τ := by
          funext x; exact ih p.1 (by omega) τ x
        have h2 : wkeTaylorIterate (a * δ) (b • n₀) q.1 τ =
            (a ^ q.1 * b ^ (2 * q.1 + 1)) • wkeTaylorIterate δ n₀ q.1 τ := by
          funext x; exact ih q.1 (by omega) τ x
        have h3 : wkeTaylorIterate (a * δ) (b • n₀) q.2 τ =
            (a ^ q.2 * b ^ (2 * q.2 + 1)) • wkeTaylorIterate δ n₀ q.2 τ := by
          funext x; exact ih q.2 (by omega) τ x
        rw [h1, h2, h3, collisionOp_smul_left, collisionOp_smul_mid, collisionOp_smul_right]
        have hpow : (a ^ p.1 * b ^ (2 * p.1 + 1)) *
            ((a ^ q.1 * b ^ (2 * q.1 + 1)) * (a ^ q.2 * b ^ (2 * q.2 + 1))) =
            a ^ m' * b ^ (2 * (m' + 1) + 1) := by
          rw [← hb, ← ha]
          simp only [pow_add]
          ring
        rw [← hpow]
        ring
      have hsum :
          ∑ p ∈ Finset.antidiagonal m', ∑ q ∈ Finset.antidiagonal p.2,
            ∫ τ in (0 : ℝ)..t,
              collisionOp (wkeTaylorIterate (a * δ) (b • n₀) p.1 τ)
                (wkeTaylorIterate (a * δ) (b • n₀) q.1 τ)
                (wkeTaylorIterate (a * δ) (b • n₀) q.2 τ) k =
          (a ^ m' * b ^ (2 * (m' + 1) + 1)) *
            ∑ p ∈ Finset.antidiagonal m', ∑ q ∈ Finset.antidiagonal p.2,
              ∫ τ in (0 : ℝ)..t,
                collisionOp (wkeTaylorIterate δ n₀ p.1 τ)
                  (wkeTaylorIterate δ n₀ q.1 τ) (wkeTaylorIterate δ n₀ q.2 τ) k := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hterm p hp q hq
      rw [hsum, pow_succ']
      ring

/-- Scaling of the coupling parameter `δ` scales the `m`-th Taylor/Picard iterate by `c ^ m`. -/
theorem wkeTaylorIterate_mul_delta {d : ℕ} (c δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate (c * δ) n₀ m t k = c ^ m * wkeTaylorIterate δ n₀ m t k := by
  simpa using wkeTaylorIterate_scale c 1 δ n₀ m t k

/-- Homogeneity of the `m`-th Taylor/Picard iterate in the initial datum: scaling `n₀` by `c`
scales `wkeTaylorIterate δ n₀ m` by `c ^ (2 * m + 1)`. -/
theorem wkeTaylorIterate_smul_init {d : ℕ} (c δ : ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (t : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    wkeTaylorIterate δ (c • n₀) m t k = c ^ (2 * m + 1) * wkeTaylorIterate δ n₀ m t k := by
  simpa using wkeTaylorIterate_scale 1 c δ n₀ m t k

/-! ### Explicit Examples and Non-Solutions -/

/-- In dimension `d = 3`, the Rayleigh--Jeans profile `k ↦ (1 + ‖k‖²)⁻¹` is a stationary
solution to the wave kinetic equation on `[0, 1]`. -/
theorem isWKESolution_rayleighJeans_three_one :
    IsWKESolution (d := 3) (1 : ℝ) (rayleighJeansProfile 1 1)
      (fun _ ↦ rayleighJeansProfile 1 1) :=
  isWKESolution_rayleighJeans 1 zero_lt_one zero_le_one

/-- In dimension `d = 3`, the first Taylor/Picard iterate of the Rayleigh--Jeans profile
`k ↦ (1 + ‖k‖²)⁻¹` vanishes identically. -/
theorem wkeTaylorIterate_rayleighJeans_three_one (δ t : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    wkeTaylorIterate δ (rayleighJeansProfile 1 1) 1 t k = 0 :=
  wkeTaylorIterate_rayleighJeans_eq_zero δ zero_lt_one zero_le_one le_rfl t k

/-- Strict positivity of the four-wave collision integrand in `d = 3` for the Gaussian profile
`x ↦ exp (-‖x‖²)` at the orthogonal resonant quadruple `(0, e₀, e₀ + e₁, e₁)`. -/
theorem collisionIntegrand_gaussian_pos :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    ⟪e₀, e₁⟫_ℝ = 0 ∧
      0 < collisionIntegrand φ φ φ 0 (0 + e₀) (0 + e₀ + e₁) (0 + e₁) := by
  intro e₀ e₁ φ
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  refine ⟨horth, ?_⟩
  have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 0 := by simp
  have hnorm_e0 : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hnorm_e1 : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have hnorm_sum : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [norm_add_sq_of_inner_eq_zero horth, hnorm_e0, hnorm_e1]
    norm_num
  have hval :
      collisionIntegrand φ φ φ 0 (0 + e₀) (0 + e₀ + e₁) (0 + e₁) =
        Real.exp (-2) * (Real.exp (-1) - 1) ^ 2 := by
    simp only [collisionIntegrand_apply, zero_add, φ, hnorm0, hnorm_e0, hnorm_e1, hnorm_sum,
      neg_zero, Real.exp_zero]
    have h4 : Real.exp (-1) * Real.exp (-2) * Real.exp (-1) = Real.exp (-4) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h3 : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    have hsq : Real.exp (-2) * (Real.exp (-1) - 1) ^ 2 =
        Real.exp (-4) - 2 * Real.exp (-3) + Real.exp (-2) := by
      have h21 : Real.exp (-2) * Real.exp (-1) = Real.exp (-3) := by
        rw [← Real.exp_add]; norm_num
      have h22 : Real.exp (-2) * Real.exp (-1) * Real.exp (-1) = Real.exp (-4) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      linarith [show Real.exp (-2) * (Real.exp (-1) - 1) ^ 2 =
        Real.exp (-2) * Real.exp (-1) * Real.exp (-1) -
          2 * (Real.exp (-2) * Real.exp (-1)) + Real.exp (-2) by ring]
    linarith
  rw [hval]
  have hne : Real.exp (-1) - 1 ≠ 0 := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne)

/-- For `d = 3`, the Gaussian profile `x ↦ exp (-‖x‖²)` has strictly nonzero collision integrand
at the orthogonal resonant quadruple `(0, e₀, e₀ + e₁, e₁)`. -/
theorem collisionIntegrand_gaussian_ne_zero :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    collisionIntegrand φ φ φ 0 (0 + e₀) (0 + e₀ + e₁) (0 + e₁) ≠ 0 :=
  ne_of_gt collisionIntegrand_gaussian_pos.2

/-- For any `T > 0`, the spatially constant linear-in-time profile `n(t, k) = t` is not a
solution to the homogeneous wave kinetic equation on `[0, T]`. -/
theorem not_isWKESolution_linear_time {d : ℕ} {T : ℝ} (hT : 0 < T) :
    ¬ IsWKESolution (d := d) T (fun _ ↦ (0 : ℝ)) (fun t _ ↦ t) := by
  intro hsol
  rw [isWKESolution_iff] at hsol
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_of_lt hT⟩
  have hderiv :
      HasDerivWithinAt (fun τ : ℝ ↦ τ)
        (collisionOp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
          (fun _ ↦ 0) (fun _ ↦ 0) 0)
        (Set.Icc (0 : ℝ) T) 0 :=
    (hsol.2 0 hmem 0).1
  have hid : HasDerivWithinAt (fun τ : ℝ ↦ τ) (1 : ℝ) (Set.Icc (0 : ℝ) T) 0 :=
    hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) T)
  have heq :
      collisionOp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (fun _ ↦ 0) (fun _ ↦ 0) 0 = 1 :=
    UniqueDiffWithinAt.eq_deriv (Set.Icc (0 : ℝ) T) (uniqueDiffOn_Icc hT 0 hmem) hderiv hid
  have hzero :
      collisionOp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 :=
    collisionOp_const_eq_zero 0 0 0 0
  linarith

end WaveKinetic
