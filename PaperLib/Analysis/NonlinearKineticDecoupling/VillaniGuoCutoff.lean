module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LandauDampingWitnesses

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Grad Angular-Cutoff Kernels, Sphere Disintegration, and Collision Frequency

Foundational infrastructure for the Villani–Guo periodic Boltzmann equation with hard-potential
Grad angular-cutoff kernels $B(z, \omega) = \lVert z \rVert^\gamma b(\langle z / \lVert z \rVert,
\omega \rangle)$ ($\gamma \in [0, 1]$, $d \ge 2$):
1. Canonical Villani–Guo predicates (`gradCutoffKernel`, `IsGradCutoffProfile`,
   `IsVillaniGuoInitialPerturbation`, `IsPeriodicBoltzmannSolution`).
2. Orthogonal invariance and polar-axis disintegration of `sphereSurfaceMeasure d` for $d \ge 2$.
3. Even Borel non-negative cutoff symmetrization `symCutoffProfile`, proving
   `IsBoltzmannCollisionKernel` and pointwise operator equivalence with `gradCutoffKernel γ b`.
4. Collision frequency $\nu(v) = (A * \mathcal{M})(v)$: smoothness, upper/lower bounds, and
   uniform bounds on positive-order velocity derivatives for $\gamma \in [0, 1]$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Villani–Guo Collisional Hypocoercivity Predicates -/

section VillaniGuoPredicates

/-- Hard-potential Grad angular-cutoff Boltzmann kernel
$B(z, u) = \lVert z \rVert^\gamma b\bigl(\frac{\langle z, u \rangle}{\lVert z \rVert}\bigr)$. -/
noncomputable def gradCutoffKernel {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (z u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖z‖ ^ γ * b (inner ℝ z u / ‖z‖)

/-- Admissible angular-cutoff cross-section profile $b \in L^1([-1, 1], (1 - s^2)^{(d-3)/2} ds)$
strictly positive almost everywhere on $[-1, 1]$. -/
def IsGradCutoffProfile (d : ℕ) (b : ℝ → ℝ) : Prop :=
  IntegrableOn (fun s : ℝ ↦ b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) (Set.Icc (-1) 1) volume ∧
    ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < b s

/-- Admissible smooth ($H^\infty$) Gaussian-normalized perturbation $h_0$ around
`standardMaxwellian` conserving unit mass, zero bulk momentum, and kinetic energy $\frac{d}{2}$
with $H^N$ norm $\le \delta_N$. -/
def IsVillaniGuoInitialPerturbation {d : ℕ} (N : ℕ) (δN : ℝ)
    (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x v, 0 ≤ maxwellianPerturbation h₀ x v) ∧
    (∀ x₀, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h₀ (x₀ + toUnitAddTorus p.1) p.2)) ∧
    Integrable (Function.uncurry (maxwellianPerturbation h₀)) (volume.prod volume) ∧
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h₀ p.1 p.2) = 1 ∧
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maxwellianPerturbation h₀ p.1 p.2 • p.2) (volume.prod volume) ∧
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h₀ p.1 p.2 • p.2) = 0 ∧
    Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * maxwellianPerturbation h₀ p.1 p.2) (volume.prod volume) ∧
    (1 / 2) * (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * maxwellianPerturbation h₀ p.1 p.2) = (d : ℝ) / 2 ∧
    (∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤) ∧
    phaseSobolevENorm N h₀ ≤ ENNReal.ofReal δN

/-- Global classical locally uniformly bounded solution predicate on
$[0, \infty) \times \mathbb{T}^d \times \mathbb{R}^d$ for the periodic Boltzmann equation
$\partial_t f + v \cdot \nabla_x f = Q(f, f)$ with
$f(t, x, v) = \mathcal{M}(v) + \sqrt{\mathcal{M}(v)} h(t, x, v) \ge 0$. -/
def IsPeriodicBoltzmannSolution {d : ℕ} (N : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x v, 0 ≤ maxwellianPerturbation (h t) x v) ∧
    (∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ M) ∧
    (∀ x₀, DifferentiableOn ℝ
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
    (∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h t (x₀ + toUnitAddTorus p.1) p.2)) ∧
    (∀ t ≥ 0, ∀ x v,
      Integrable (boltzmannGainInnerIntegrand B (maxwellianPerturbation (h t) x) v)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      Integrable (boltzmannLossInnerIntegrand B (maxwellianPerturbation (h t) x) v) volume) ∧
    ∀ t ≥ 0, ∀ x v,
      derivWithin (fun s ↦ maxwellianPerturbation (h s) x v) (Set.Ici 0) t +
          torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v =
        boltzmannCollisionOp B (maxwellianPerturbation (h t) x) v

variable {d N : ℕ} {γ δN : ℝ} {b : ℝ → ℝ}
  {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise evaluation formula for `gradCutoffKernel`. -/
@[simp, grind =]
lemma gradCutoffKernel_apply (z u : EuclideanSpace ℝ (Fin d)) :
    gradCutoffKernel γ b z u = ‖z‖ ^ γ * b (inner ℝ z u / ‖z‖) := rfl

/-- Definitional characterization of `IsGradCutoffProfile` in terms of weighted integrability and
almost-everywhere strict positivity on $[-1, 1]$. -/
@[grind =]
lemma isGradCutoffProfile_iff :
    IsGradCutoffProfile d b ↔
      IntegrableOn (fun s : ℝ ↦ b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) (Set.Icc (-1) 1) volume ∧
        ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < b s := Iff.rfl

/-- Definitional characterization of `IsVillaniGuoInitialPerturbation` in terms of
non-negativity, $C^\infty$ lifted regularity, conserved mass, momentum, and kinetic energy,
and the $H^N$ bound $\le \delta_N$. -/
@[grind =]
lemma isVillaniGuoInitialPerturbation_iff :
    IsVillaniGuoInitialPerturbation N δN h₀ ↔
      (∀ x v, 0 ≤ maxwellianPerturbation h₀ x v) ∧
        (∀ x₀, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          h₀ (x₀ + toUnitAddTorus p.1) p.2)) ∧
        Integrable (Function.uncurry (maxwellianPerturbation h₀)) (volume.prod volume) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          maxwellianPerturbation h₀ p.1 p.2) = 1 ∧
        Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          maxwellianPerturbation h₀ p.1 p.2 • p.2) (volume.prod volume) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          maxwellianPerturbation h₀ p.1 p.2 • p.2) = 0 ∧
        Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖p.2‖ ^ 2 * maxwellianPerturbation h₀ p.1 p.2) (volume.prod volume) ∧
        (1 / 2) * (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖p.2‖ ^ 2 * maxwellianPerturbation h₀ p.1 p.2) = (d : ℝ) / 2 ∧
        (∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤) ∧
        phaseSobolevENorm N h₀ ≤ ENNReal.ofReal δN := Iff.rfl

/-- Extracts the extended phase-space $H^N$ bound
`phaseSobolevENorm N h₀ ≤ ENNReal.ofReal δN` from `IsVillaniGuoInitialPerturbation`. -/
lemma IsVillaniGuoInitialPerturbation.phaseSobolevENorm_le
    (hh₀ : IsVillaniGuoInitialPerturbation N δN h₀) :
    phaseSobolevENorm N h₀ ≤ ENNReal.ofReal δN := hh₀.2.2.2.2.2.2.2.2.2

/-- Extracts finiteness of `phaseSobolevENorm N h₀` from `IsVillaniGuoInitialPerturbation`. -/
lemma IsVillaniGuoInitialPerturbation.phaseSobolevENorm_lt_top
    (hh₀ : IsVillaniGuoInitialPerturbation N δN h₀) : phaseSobolevENorm N h₀ < ⊤ :=
  lt_of_le_of_lt hh₀.phaseSobolevENorm_le ENNReal.ofReal_lt_top

/-- Definitional characterization of `IsPeriodicBoltzmannSolution` in terms of density
non-negativity, spacetime differentiability, spatial-velocity $C^N$ regularity, collision
integrability, and the pointwise Boltzmann equation on $[0, \infty)$. -/
@[grind =]
lemma isPeriodicBoltzmannSolution_iff :
    IsPeriodicBoltzmannSolution N B h ↔
      (∀ t ≥ 0, ∀ x v, 0 ≤ maxwellianPerturbation (h t) x v) ∧
        (∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ M) ∧
        (∀ x₀, DifferentiableOn ℝ
          (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
        (∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            h t (x₀ + toUnitAddTorus p.1) p.2)) ∧
        (∀ t ≥ 0, ∀ x v,
          Integrable (boltzmannGainInnerIntegrand B (maxwellianPerturbation (h t) x) v)
            (volume.prod (sphereSurfaceMeasure d)) ∧
          Integrable (boltzmannLossInnerIntegrand B (maxwellianPerturbation (h t) x) v) volume) ∧
        ∀ t ≥ 0, ∀ x v,
          derivWithin (fun s ↦ maxwellianPerturbation (h s) x v) (Set.Ici 0) t +
              torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v =
            boltzmannCollisionOp B (maxwellianPerturbation (h t) x) v := Iff.rfl

end VillaniGuoPredicates

/-! ### Section 2: Orthogonal Invariance and Disintegration of `sphereSurfaceMeasure` -/

section SphereDisintegration

private noncomputable def householderEquiv {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if hv : v = 0 then LinearIsometryEquiv.refl ℝ _ else
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
      map_add' := fun x y ↦ by
        rw [inner_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_left, conj_trivial, RingHom.id_apply]
        have hsc : 2 * (c * inner ℝ x v) / ‖v‖ ^ 2 = c * (2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
        rw [hsc, ← smul_smul, ← smul_sub] }
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hv0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hv0]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofInvolutive f fun x ↦ by
      have hv0 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq]
      have hsc : 2 * (inner ℝ x v - 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ x v / ‖v‖ ^ 2) := by field_simp [hv0]; ring
      rw [hsc, neg_smul, sub_neg_eq_add]; abel
    norm_map' := hnorm }

private lemma exists_linearIsometryEquiv_map_eq {d : ℕ} (hd : 0 < d)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U e = EuclideanSpace.single ⟨0, hd⟩ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases h : e = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [h, e₀]⟩
  · refine ⟨householderEquiv (e - e₀), ?_⟩
    have hv : e - e₀ ≠ 0 := sub_ne_zero.mpr h
    have hv_sq : ‖e - e₀‖ ^ 2 = 2 * inner ℝ e (e - e₀) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, he, he₀]; ring
    have hv0 : ‖e - e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hcoeff : 2 * inner ℝ e (e - e₀) / ‖e - e₀‖ ^ 2 = 1 :=
      (div_eq_one_iff_eq hv0).mpr hv_sq.symm
    have heq : householderEquiv (e - e₀) e =
        e - (2 * inner ℝ e (e - e₀) / ‖e - e₀‖ ^ 2) • (e - e₀) := by
      dsimp [householderEquiv]
      rw [dite_eq_right_of_eq_false (eq_false hv)]
      rfl
    rw [heq, hcoeff, one_smul]
    abel

private lemma measurePreserving_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U volume volume := by
  let e := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.toHomeomorph.toMeasurableEquiv
  have hmp₁ : MeasurePreserving e.symm volume volume :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).measurePreserving_repr_symm
  have hmp₂ :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).measurePreserving_repr_symm
  have hcomp : ⇑((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).repr.symm =
      U ∘ e.symm := by
    ext x i
    change U (((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm) x) i = _
    simp [e]
  have h1' : MeasurePreserving (U ∘ e.symm) volume volume := by
    rw [← hcomp]
    exact hmp₂
  simpa [Function.comp_def, e] using h1'.comp hmp₁.symm

lemma measurePreserving_sphereSurfaceMeasure {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
  have hU_meas : Measurable U := U.continuous.measurable
  refine ⟨hU_meas, ?_⟩
  have hmpV : MeasurePreserving U (volume.restrict (puncturedUnitBall d))
      (volume.restrict (puncturedUnitBall d)) := by
    have hpre : U ⁻¹' puncturedUnitBall d = puncturedUnitBall d := by
      ext x; simp [puncturedUnitBall_def]
    have hres := (measurePreserving_linearIsometryEquiv U).restrict_preimage_emb
      U.toHomeomorph.measurableEmbedding (puncturedUnitBall d)
    rwa [hpre] at hres
  have hcomm : U ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ∘ U := by
    ext x; simp [map_smul]
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hU_meas hs, sphereSurfaceMeasure_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  rw [Measure.map_apply hnorm_meas (hU_meas hs), Measure.map_apply hnorm_meas hs]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ⁻¹' (U ⁻¹' s) =
      U ⁻¹' ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • x) ⁻¹' s) := by
    ext x; simp [map_smul]
  rw [hpre, ← Measure.map_apply hU_meas (hnorm_meas hs), hmpV.map_eq]

private noncomputable def splitFirstEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin k) :=
  (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ))))

private lemma splitFirstEquiv_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    splitFirstEquiv k x = (x 0, WithLp.toLp 2 (Fin.tail x)) := rfl

private lemma splitFirstEquiv_symm_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (splitFirstEquiv k).symm p = WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2)) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma norm_sq_splitFirstEquiv_symm (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    ‖(splitFirstEquiv k).symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitFirstEquiv_symm_apply, Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_splitFirstEquiv (k : ℕ) :
    MeasurePreserving (splitFirstEquiv k) volume (volume.prod volume) :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).comp
      (PiLp.volume_preserving_toLp (Fin (k + 1))).symm)

private lemma lintegral_sphere_axis_aux {m : ℕ}
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w : EuclideanSpace ℝ (Fin ((m + 1) + 1)),
        g (w 0) ∂sphereSurfaceMeasure ((m + 1) + 1)) =
      ENNReal.ofReal
          (((m + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) *
        ∫⁻ s in Set.Icc (-1 : ℝ) 1,
          g s * ENNReal.ofReal ((1 - s ^ 2) ^ ((((m + 1 + 1 : ℕ) : ℝ) - 3) / 2)) := by
  let k : ℕ := m + 1
  have hk : 1 ≤ k := Nat.succ_pos m
  have h1 : (∫⁻ w : EuclideanSpace ℝ (Fin (k + 1)), g (w 0) ∂sphereSurfaceMeasure (k + 1)) =
      ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
        ∫⁻ x in puncturedUnitBall (k + 1), g (x 0 / ‖x‖) := by
    rw [sphereSurfaceMeasure_def, lintegral_smul_measure]
    congr 1
    rw [lintegral_map
      (f := fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ g (w 0))
      (g := fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ ‖x‖⁻¹ • x)
      (hg.comp (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) 0).measurable)
      (continuous_norm.measurable.inv.smul measurable_id)]
    refine setLIntegral_congr_fun (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      fun x _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have h2 : (∫⁻ x in puncturedUnitBall (k + 1), g (x 0 / ‖x‖)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin (k + 1)),
        (puncturedUnitBall (k + 1)).indicator (fun x ↦ g (x 0 / ‖x‖)) x :=
    (lintegral_indicator (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet _).symm
  have h3 : (∫⁻ x : EuclideanSpace ℝ (Fin (k + 1)),
        (puncturedUnitBall (k + 1)).indicator (fun x ↦ g (x 0 / ‖x‖)) x) =
      ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k),
        if p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)
        then g (p.1 / √(p.1 ^ 2 + ‖p.2‖ ^ 2)) else 0 := by
    rw [← (measurePreserving_splitFirstEquiv k).symm.lintegral_comp_emb
      (splitFirstEquiv k).symm.measurableEmbedding]
    refine lintegral_congr fun ⟨t, y⟩ ↦ ?_
    have hnorm : ‖(splitFirstEquiv k).symm (t, y)‖ = √(t ^ 2 + ‖y‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_splitFirstEquiv_symm]
    have hne : (splitFirstEquiv k).symm (t, y) ≠ 0 ↔ t ≠ 0 ∨ y ≠ 0 := by
      rw [ne_eq, ne_eq, ne_eq, ← not_and_or, not_iff_not]
      constructor
      · intro h0
        have hsq : t ^ 2 + ‖y‖ ^ 2 = 0 := by
          rw [← norm_sq_splitFirstEquiv_symm, h0, norm_zero, zero_pow two_ne_zero]
        have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg ‖y‖]
        have hy : y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg t, sq_nonneg ‖y‖])
        exact ⟨ht, hy⟩
      · rintro ⟨rfl, rfl⟩
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
    have hx0 : ((splitFirstEquiv k).symm (t, y)) 0 = t := rfl
    have hlt1 : √(t ^ 2 + ‖y‖ ^ 2) < 1 ↔ t ^ 2 + ‖y‖ ^ 2 < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
    change (puncturedUnitBall (k + 1)).indicator (fun x ↦ g (x 0 / ‖x‖))
        ((splitFirstEquiv k).symm (t, y)) =
      if t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t ≠ 0 ∨ y ≠ 0)
      then g (t / √(t ^ 2 + ‖y‖ ^ 2)) else 0
    have hmem_iff : (splitFirstEquiv k).symm (t, y) ∈ puncturedUnitBall (k + 1) ↔
        t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t ≠ 0 ∨ y ≠ 0) := by
      rw [mem_puncturedUnitBall, hnorm, hne, hlt1]
    by_cases hmem : (splitFirstEquiv k).symm (t, y) ∈ puncturedUnitBall (k + 1)
    · rw [Set.indicator_of_mem hmem, hnorm, hx0]
      simp [hmem_iff.mp hmem]
    · rw [Set.indicator_of_notMem hmem]
      simp [mt hmem_iff.mpr hmem]
  have h4 : (∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k),
        if p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)
        then g (p.1 / √(p.1 ^ 2 + ‖p.2‖ ^ 2)) else 0) =
      ∫⁻ y : EuclideanSpace ℝ (Fin k),
        (puncturedUnitBall k).indicator (fun y ↦
          ∫⁻ t in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
            g (t / √(t ^ 2 + ‖y‖ ^ 2))) y := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm]
    · refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin k) ∂volume, y ≠ 0 := by
        rw [ae_iff, show {y : EuclideanSpace ℝ (Fin k) | ¬y ≠ 0} = {0} by ext; simp]
        exact measure_singleton 0
      filter_upwards [hne0] with y hy0
      by_cases hy1 : ‖y‖ < 1
      · have hy_mem : y ∈ puncturedUnitBall k := mem_puncturedUnitBall.mpr ⟨hy1, hy0⟩
        rw [Set.indicator_of_mem hy_mem, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        have hlt : t ^ 2 + ‖y‖ ^ 2 < 1 ↔ t ∈ Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)) := by
          have hL0 : 0 ≤ √(1 - ‖y‖ ^ 2) := Real.sqrt_nonneg _
          have hsq : √(1 - ‖y‖ ^ 2) ^ 2 = 1 - ‖y‖ ^ 2 :=
            Real.sq_sqrt (by nlinarith [norm_nonneg y])
          rw [Set.mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg t) hL0, sq_abs, hsq]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        rw [Set.indicator_apply]
        simp only [hlt, eq_true hy0, or_true, and_true]
      · have hy_nmem : y ∉ puncturedUnitBall k := fun h ↦
          hy1 ((mem_puncturedUnitBall.mp h).1)
        rw [Set.indicator_of_notMem hy_nmem]
        have hzero : ∀ t : ℝ, ¬ (t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t ≠ 0 ∨ y ≠ 0)) := by
          intro t ⟨h, _⟩
          have : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ (not_lt.mp hy1)
          nlinarith [sq_nonneg t]
        simp only [hzero, ↓reduceIte, lintegral_zero]
    · refine Measurable.aemeasurable ?_
      have hm1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) |
          p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ (p.1 ≠ 0 ∨ p.2 ≠ 0)} := by
        have hmA : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) |
            p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} :=
          measurableSet_lt ((continuous_fst.pow 2).add
            (continuous_norm.comp continuous_snd |>.pow 2)).measurable measurable_const
        have hmB : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≠ 0 ∨ p.2 ≠ 0} :=
          ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.measurableSet.preimage
            measurable_fst).union
            ((isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin k)))
              ).isOpen_compl.measurableSet.preimage measurable_snd)
        exact hmA.inter hmB
      refine Measurable.ite hm1 (hg.comp ?_) measurable_const
      exact measurable_fst.div
        (((measurable_fst.pow_const 2).add
          ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).sqrt)
  have hinner : ∀ y ∈ puncturedUnitBall k,
      (∫⁻ t in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
        g (t / √(t ^ 2 + ‖y‖ ^ 2))) =
      ∫⁻ s in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
        ENNReal.ofReal (‖y‖ * (1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * g s := by
    intro y hy
    set R : ℝ := ‖y‖
    have hR0 : 0 < R := norm_pos_iff.mpr (mem_puncturedUnitBall.mp hy).2
    have hR1 : R < 1 := (mem_puncturedUnitBall.mp hy).1
    set L : ℝ := √(1 - R ^ 2)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by nlinarith)
    have hL_sq : L ^ 2 = 1 - R ^ 2 := Real.sq_sqrt (by nlinarith)
    let φ : ℝ → ℝ := fun s ↦ R * s / √(1 - s ^ 2)
    let φ' : ℝ → ℝ := fun s ↦ R * (1 - s ^ 2) ^ (-(3 : ℝ) / 2)
    have hs_mem : ∀ s ∈ Set.Ioo (-L) L, 0 < 1 - s ^ 2 ∧ R ^ 2 < 1 - s ^ 2 := by
      intro s hs
      have hs2 : s ^ 2 < 1 - R ^ 2 := by
        rw [← hL_sq]; exact sq_lt_sq' hs.1 hs.2
      exact ⟨by nlinarith, by linarith⟩
    have hderiv : ∀ s ∈ Set.Ioo (-L) L, HasDerivWithinAt φ (φ' s) (Set.Ioo (-L) L) s := by
      intro s hs
      have h1s : 0 < 1 - s ^ 2 := (hs_mem s hs).1
      have hsq_pos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr h1s
      have hd1 : HasDerivAt (fun x : ℝ ↦ R * x) R s := by
        simpa using (hasDerivAt_id s).const_mul R
      have hd2 : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2)) (-s / √(1 - s ^ 2)) s := by
        have hq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
          simpa using ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
        convert hq.sqrt h1s.ne' using 1; ring
      refine (hd1.div hd2 hsq_pos.ne').hasDerivWithinAt.congr_deriv ?_
      have hpow : (1 - s ^ 2) ^ (-(3 : ℝ) / 2) = (√(1 - s ^ 2) * (1 - s ^ 2))⁻¹ := by
        have hmul : √(1 - s ^ 2) * (1 - s ^ 2) = (1 - s ^ 2) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one h1s.ne']
          congr 1; norm_num
        rw [hmul, ← Real.rpow_neg h1s.le]
        congr 1; ring
      dsimp only [φ']
      rw [hpow]; field_simp [hsq_pos.ne', h1s.ne']; rw [Real.sq_sqrt h1s.le]; ring
    have hmono : MonotoneOn φ (Set.Ioo (-L) L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo (-L) L) ?_ ?_ ?_
      · exact (continuousOn_const.mul continuousOn_id).div
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
          fun s hs ↦ (Real.sqrt_pos.mpr (hs_mem s hs).1).ne'
      · refine fun s hs ↦ ((hderiv s (interior_subset hs)).differentiableWithinAt).mono
          interior_subset
      · intro s hs
        have hsm : s ∈ Set.Ioo (-L) L := by simpa [interior_Ioo] using hs
        rw [((hderiv s hsm).hasDerivAt (isOpen_Ioo.mem_nhds hsm)).deriv]
        exact mul_nonneg hR0.le (Real.rpow_nonneg (hs_mem s hsm).1.le _)
    have himg : φ '' Set.Ioo (-L) L = Set.Ioo (-L) L := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        have h1s : 0 < 1 - s ^ 2 := (hs_mem s hs).1
        have hlt : R ^ 2 * s ^ 2 < (1 - R ^ 2) * (1 - s ^ 2) := by
          nlinarith [(hs_mem s hs).2, show s ^ 2 < 1 by linarith [(hs_mem s hs).2, sq_nonneg R]]
        have hsq : φ s ^ 2 < L ^ 2 := by
          dsimp only [φ]
          rw [div_pow, mul_pow, Real.sq_sqrt h1s.le, div_lt_iff₀ h1s, hL_sq]
          exact hlt
        exact Set.mem_Ioo.mpr (abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hL_pos.le).mp
          (by simpa [sq_abs] using hsq)))
      · intro ht
        have ht2 : t ^ 2 < 1 - R ^ 2 := by rw [← hL_sq]; exact sq_lt_sq' ht.1 ht.2
        have hden_pos : 0 < t ^ 2 + R ^ 2 := by positivity
        have hsqrt_pos : 0 < √(t ^ 2 + R ^ 2) := Real.sqrt_pos.mpr hden_pos
        let s : ℝ := t / √(t ^ 2 + R ^ 2)
        have hs2 : s ^ 2 = t ^ 2 / (t ^ 2 + R ^ 2) := by
          dsimp only [s]; rw [div_pow, Real.sq_sqrt hden_pos.le]
        have hs_lt : s ^ 2 < L ^ 2 := by
          rw [hs2, hL_sq, div_lt_iff₀ hden_pos]
          have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
          nlinarith
        have hs_mem' : s ∈ Set.Ioo (-L) L :=
          Set.mem_Ioo.mpr (abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hL_pos.le).mp
            (by simpa [sq_abs] using hs_lt)))
        refine ⟨s, hs_mem', ?_⟩
        have h1s : 1 - s ^ 2 = R ^ 2 / (t ^ 2 + R ^ 2) := by
          rw [hs2, one_sub_div hden_pos.ne']; ring
        have hsq1s : √(1 - s ^ 2) = R / √(t ^ 2 + R ^ 2) := by
          rw [h1s, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR0.le]
        dsimp only [φ, s]; rw [hsq1s]; field_simp [hR0.ne', hsqrt_pos.ne']
    have hinv : ∀ s ∈ Set.Ioo (-L) L, φ s / √(φ s ^ 2 + R ^ 2) = s := by
      intro s hs
      have h1s : 0 < 1 - s ^ 2 := (hs_mem s hs).1
      have hsq_pos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr h1s
      have hden : φ s ^ 2 + R ^ 2 = R ^ 2 / (1 - s ^ 2) := by
        dsimp only [φ]; rw [div_pow, mul_pow, Real.sq_sqrt h1s.le]
        field_simp [h1s.ne']; ring
      have hsqrt_den : √(φ s ^ 2 + R ^ 2) = R / √(1 - s ^ 2) := by
        rw [hden, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR0.le]
      dsimp only [φ]; rw [hsqrt_den]; field_simp [hR0.ne', hsq_pos.ne']
    calc (∫⁻ t in Set.Ioo (-L) L, g (t / √(t ^ 2 + R ^ 2)))
        = ∫⁻ t in φ '' Set.Ioo (-L) L, g (t / √(t ^ 2 + R ^ 2)) := by rw [himg]
      _ = ∫⁻ s in Set.Ioo (-L) L, ENNReal.ofReal (φ' s) * g (φ s / √(φ s ^ 2 + R ^ 2)) :=
          lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hderiv hmono _
      _ = ∫⁻ s in Set.Ioo (-L) L, ENNReal.ofReal (φ' s) * g s :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hinv s hs]
  have h5 : (∫⁻ y : EuclideanSpace ℝ (Fin k),
        (puncturedUnitBall k).indicator (fun y ↦
          ∫⁻ s in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
            ENNReal.ofReal (‖y‖ * (1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * g s) y) =
      ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
        g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(1 - s ^ 2),
            ENNReal.ofReal ‖y‖ := by
    have hrewrite : (fun y : EuclideanSpace ℝ (Fin k) ↦
          (puncturedUnitBall k).indicator (fun y ↦
            ∫⁻ s in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
              ENNReal.ofReal (‖y‖ * (1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * g s) y) =
        fun y ↦ ∫⁻ s : ℝ,
          if s ∈ Set.Ioo (-1 : ℝ) 1 ∧ ‖y‖ < √(1 - s ^ 2) ∧ y ≠ 0
          then g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal ‖y‖
          else 0 := by
      ext y
      by_cases hy : y ∈ puncturedUnitBall k
      · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s ↦ ?_
        have hy_lt : ‖y‖ < 1 := (mem_puncturedUnitBall.mp hy).1
        have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [hy_lt, norm_nonneg y]
        have hcond : s ∈ Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)) ↔
            s ∈ Set.Ioo (-1 : ℝ) 1 ∧ ‖y‖ < √(1 - s ^ 2) ∧ y ≠ 0 := by
          have hsL : s ∈ Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)) ↔
              s ^ 2 < 1 - ‖y‖ ^ 2 := by
            rw [Set.mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg s) (Real.sqrt_nonneg _),
              sq_abs, Real.sq_sqrt h1y.le]
          rw [hsL]
          constructor
          · intro h
            have hs1 : s ^ 2 < 1 := by linarith [sq_nonneg ‖y‖]
            have h1s : 0 < 1 - s ^ 2 := by linarith
            refine ⟨Set.mem_Ioo.mpr (abs_lt.mp ((sq_lt_sq₀ (abs_nonneg s) zero_le_one).mp
              (by simpa [sq_abs] using hs1))), ?_, (mem_puncturedUnitBall.mp hy).2⟩
            exact (Real.lt_sqrt (norm_nonneg y)).mpr (by linarith)
          · rintro ⟨hs1, hyr, _⟩
            have hs1' : s ^ 2 < 1 := by
              simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
                (abs_lt.mpr (Set.mem_Ioo.mp hs1))
            have hsq := sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _) |>.mpr hyr
            rw [Real.sq_sqrt (by linarith)] at hsq
            linarith
        simp only [Set.indicator_apply, hcond]
        split_ifs with hc
        · rw [ENNReal.ofReal_mul (norm_nonneg y)]; ring
        · rfl
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ s : ℝ, ¬ (s ∈ Set.Ioo (-1 : ℝ) 1 ∧ ‖y‖ < √(1 - s ^ 2) ∧ y ≠ 0) := by
          intro s ⟨hs1, hyr, hy0⟩
          have hs1' : s ^ 2 < 1 := by
            simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
              (abs_lt.mpr (Set.mem_Ioo.mp hs1))
          have hlt1 : √(1 - s ^ 2) ≤ 1 :=
            Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg s]⟩
          exact hy (mem_puncturedUnitBall.mpr ⟨hyr.trans_le hlt1, hy0⟩)
        simp only [hzero, ↓reduceIte, lintegral_zero]
    rw [hrewrite, lintegral_lintegral_swap]
    · rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hs]
        have hne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin k) ∂volume, y ≠ 0 := by
          rw [ae_iff, show {y : EuclideanSpace ℝ (Fin k) | ¬y ≠ 0} = {0} by ext; simp]
          exact measure_singleton 0
        have hball_ae : (fun y : EuclideanSpace ℝ (Fin k) ↦
            if s ∈ Set.Ioo (-1 : ℝ) 1 ∧ ‖y‖ < √(1 - s ^ 2) ∧ y ≠ 0 then
              g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal ‖y‖
            else 0) =ᵐ[volume]
            (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(1 - s ^ 2)).indicator
              (fun y ↦ g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
                ENNReal.ofReal ‖y‖) := by
          filter_upwards [hne0] with y hy0
          by_cases hyb : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(1 - s ^ 2)
          · have hyn : ‖y‖ < √(1 - s ^ 2) := by simpa [Metric.mem_ball] using hyb
            rw [Set.indicator_of_mem hyb]
            simp [hs, hyn, hy0]
          · have hyn : ¬ ‖y‖ < √(1 - s ^ 2) := by simpa [Metric.mem_ball] using hyb
            rw [Set.indicator_of_notMem hyb]
            simp [hyn]
        rw [lintegral_congr_ae hball_ae, lintegral_indicator measurableSet_ball,
          lintegral_const_mul _ continuous_norm.measurable.ennreal_ofReal]
      · rw [Set.indicator_of_notMem hs]
        simp [hs]
    · refine (Measurable.ite ?_ ?_ measurable_const).aemeasurable
      · have hmA : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × ℝ | p.2 ∈ Set.Ioo (-1 : ℝ) 1} :=
          measurableSet_Ioo.preimage measurable_snd
        have hmB : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × ℝ |
            ‖p.1‖ < √(1 - p.2 ^ 2)} :=
          measurableSet_lt (continuous_norm.comp continuous_fst).measurable
            (measurable_const.sub (continuous_snd.measurable.pow_const 2)).sqrt
        have hmC : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × ℝ | p.1 ≠ 0} :=
          (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin k)))
            ).isOpen_compl.measurableSet.preimage measurable_fst
        exact hmA.inter (hmB.inter hmC)
      · exact ((hg.comp measurable_snd).mul
          ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _).ennreal_ofReal).mul
          (continuous_norm.comp continuous_fst).measurable.ennreal_ofReal
  have hball : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(1 - s ^ 2), ENNReal.ofReal ‖y‖) =
        ENNReal.ofReal (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) *
          ((1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) / ((k + 1 : ℕ) : ℝ))) := by
    intro s hs
    have hs1 : s ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
        (abs_lt.mpr (Set.mem_Ioo.mp hs))
    set r : ℝ := √(1 - s ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hint_norm : IntegrableOn (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖)
        (Metric.ball 0 r) volume :=
      (continuous_norm.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).mono_set
        Metric.ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint_norm (.of_forall fun _ ↦ norm_nonneg _)]
    congr 1
    have hcomp := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
      (fun t : ℝ ↦ if t ∈ Set.Ioo 0 r then t else 0 : ℝ → ℝ)
    have hlhs : (∫ x : EuclideanSpace ℝ (Fin k),
          (if ‖x‖ ∈ Set.Ioo 0 r then ‖x‖ else 0)) =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r, ‖y‖ := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae ?_
      classical
      have hne0 : ∀ᵐ y : EuclideanSpace ℝ (Fin k) ∂volume, y ≠ 0 := by
        rw [ae_iff, show {y : EuclideanSpace ℝ (Fin k) | ¬y ≠ 0} = {0} by ext; simp]
        exact measure_singleton 0
      filter_upwards [hne0] with y hy0
      rw [Set.indicator_apply, Metric.mem_ball, dist_zero_right]
      simp [norm_pos_iff.mpr hy0]
    rw [hlhs] at hcomp
    have hrhs : (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) •
          (if t ∈ Set.Ioo 0 r then t else 0)) =
        r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := (Set.Ioo (0 : ℝ) r).indicator fun t ↦ t ^ k) (fun t _ ↦ by
          rw [Set.indicator_apply, smul_eq_mul]
          split_ifs with htr
          · rw [← pow_succ, Nat.sub_add_cancel hk]
          · exact mul_zero _)]
      have hsub : Set.Ioo (0 : ℝ) r ⊆ Set.Ioi 0 := fun _ h ↦ h.1
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr_pos.le,
        integral_pow]
      push_cast; ring
    rw [hcomp, finrank_euclideanSpace_fin, hrhs, nsmul_eq_mul, smul_eq_mul]
    have hrpow : r ^ (k + 1) = (1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [r]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [hrpow]; ring
  have h6 : (∫⁻ s in Set.Ioo (-1 : ℝ) 1,
        g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(1 - s ^ 2),
            ENNReal.ofReal ‖y‖) =
      ENNReal.ofReal (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) /
          ((k + 1 : ℕ) : ℝ)) *
        ∫⁻ s in Set.Icc (-1 : ℝ) 1,
          g s * ENNReal.ofReal ((1 - s ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2)) := by
    have hf_meas : Measurable (fun s : ℝ ↦
        g s * ENNReal.ofReal ((1 - s ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2))) :=
      hg.mul (((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).ennreal_ofReal)
    rw [← setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_const_mul _ hf_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs1 : s ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
        (abs_lt.mpr (Set.mem_Ioo.mp hs))
    have h1s : 0 < 1 - s ^ 2 := by linarith
    rw [hball s hs]
    have hc_nn : 0 ≤ (k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
      positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [show ((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) *
          ((1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) / ((k + 1 : ℕ) : ℝ)) =
        (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) /
          ((k + 1 : ℕ) : ℝ)) * (1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) by ring,
      ENNReal.ofReal_mul (div_nonneg hc_nn hk1_pos.le)]
    have hexp : ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
        ENNReal.ofReal ((1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2)) =
        ENNReal.ofReal ((1 - s ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1s.le _), ← Real.rpow_add h1s]
      congr 2; ring
    rw [show g s * ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
          (ENNReal.ofReal (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) /
            ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal ((1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2))) =
        ENNReal.ofReal (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) /
            ((k + 1 : ℕ) : ℝ)) *
          (g s * (ENNReal.ofReal ((1 - s ^ 2) ^ (-(3 : ℝ) / 2)) *
            ENNReal.ofReal ((1 - s ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2)))) by ring,
      hexp]
  rw [h1, h2, h3, h4]
  calc ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
        ∫⁻ y : EuclideanSpace ℝ (Fin k),
          (puncturedUnitBall k).indicator (fun y ↦
            ∫⁻ t in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)), g (t / √(t ^ 2 + ‖y‖ ^ 2))) y
      = ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
          ∫⁻ y : EuclideanSpace ℝ (Fin k),
            (puncturedUnitBall k).indicator (fun y ↦
              ∫⁻ s in Set.Ioo (-√(1 - ‖y‖ ^ 2)) (√(1 - ‖y‖ ^ 2)),
                ENNReal.ofReal (‖y‖ * (1 - s ^ 2) ^ (-(3 : ℝ) / 2)) * g s) y := by
          congr 1
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ puncturedUnitBall k
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            exact hinner y hy
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    _ = ENNReal.ofReal ((k + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) /
              ((k + 1 : ℕ) : ℝ)) *
            ∫⁻ s in Set.Icc (-1 : ℝ) 1,
              g s * ENNReal.ofReal ((1 - s ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2))) := by
          rw [h5, h6]
    _ = ENNReal.ofReal ((k : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) *
          ∫⁻ s in Set.Icc (-1 : ℝ) 1,
            g s * ENNReal.ofReal ((1 - s ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - 3) / 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.succ_pos k)).ne']

/-- Radial-projection surface constant $(d - 1) \cdot \mathrm{vol}(B_{d-1}(0, 1))$ for sphere
disintegration on $\mathbb{S}^{d-1}$. -/
noncomputable def sphereAxisConst (d : ℕ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)

lemma sphereAxisConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sphereAxisConst d := by
  obtain ⟨m, hm⟩ : ∃ m, d - 1 = m + 1 := ⟨d - 2, by omega⟩
  have helper : ∀ n, n = m + 1 →
      0 < (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rintro _ rfl
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m))
      (by rw [Measure.real_def]; exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne)
  exact helper (d - 1) hm

theorem lintegral_comp_inner_sphereSurfaceMeasure {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d), g (inner ℝ e w) ∂sphereSurfaceMeasure d) =
      ENNReal.ofReal (sphereAxisConst d) *
        ∫⁻ s in Set.Icc (-1 : ℝ) 1,
          g s * ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = (m + 1) + 1 := ⟨d - 2, by omega⟩
  obtain ⟨U, hUe⟩ := exists_linearIsometryEquiv_map_eq (Nat.succ_pos (m + 1)) e he
  have hinner : ∀ (w : EuclideanSpace ℝ (Fin ((m + 1) + 1))),
      inner ℝ e w = (U w) 0 := fun w ↦ by
    rw [← U.inner_map_map e w, hUe, EuclideanSpace.inner_single_left]; simp
  simp_rw [hinner]
  have hmp : MeasurePreserving U (sphereSurfaceMeasure ((m + 1) + 1))
      (sphereSurfaceMeasure ((m + 1) + 1)) := measurePreserving_sphereSurfaceMeasure U
  have hcomp : (∫⁻ w : EuclideanSpace ℝ (Fin ((m + 1) + 1)),
        (g ∘ fun w : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ↦ w 0) (U w)
          ∂sphereSurfaceMeasure ((m + 1) + 1)) =
      ∫⁻ w : EuclideanSpace ℝ (Fin ((m + 1) + 1)),
        (g ∘ fun w : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ↦ w 0) w
          ∂sphereSurfaceMeasure ((m + 1) + 1) :=
    hmp.lintegral_comp
      (hg.comp (PiLp.continuous_apply 2 (fun _ : Fin ((m + 1) + 1) ↦ ℝ) 0).measurable)
  change (∫⁻ w : EuclideanSpace ℝ (Fin ((m + 1) + 1)),
      (g ∘ fun w : EuclideanSpace ℝ (Fin ((m + 1) + 1)) ↦ w 0) (U w)
        ∂sphereSurfaceMeasure ((m + 1) + 1)) = _
  rw [hcomp]
  exact lintegral_sphere_axis_aux (m := m) hg

end SphereDisintegration

lemma ae_ne_volume {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ v := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [ae_iff, show {z : EuclideanSpace ℝ (Fin (m + 1)) | ¬z ≠ v} = {v} by ext; simp]
  have hmp := measurePreserving_splitFirstEquiv m
  have hpre : {v} = (splitFirstEquiv m) ⁻¹' {splitFirstEquiv m v} := by
    ext z; simp [(splitFirstEquiv m).injective.eq_iff]
  rw [hpre, hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
  have hprod : ({splitFirstEquiv m v} : Set (ℝ × EuclideanSpace ℝ (Fin m))) =
      {(splitFirstEquiv m v).1} ×ˢ {(splitFirstEquiv m v).2} := by
    ext p; simp [Prod.ext_iff]
  rw [hprod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Negation map $w \mapsto -w$ packaged as a linear isometry equivalence on $\mathbb{R}^d$. -/
noncomputable def negLinearIsometryEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv := LinearEquiv.neg ℝ
  norm_map' := norm_neg

lemma measurePreserving_neg_sphereSurfaceMeasure (d : ℕ) :
    MeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ -w)
      (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
  have heq : (⇑(negLinearIsometryEquiv d) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun w ↦ -w := rfl
  rw [← heq]
  exact measurePreserving_sphereSurfaceMeasure (negLinearIsometryEquiv d)

end MeasureTheory
