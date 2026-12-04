/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm

import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# General `(2k + 2)`-Dimensional Lorentzian Oscillator Groups

Given `k : ℕ` and frequency parameters `lam : Fin k → ℝ`, the general oscillator group
`TauCeti.Manifold.GeneralOscillatorGroup k lam` is the `(2k + 2)`-dimensional connected, simply
connected, solvable real-analytic (hence smooth) Lie group modelled on
`OscillatorSpace k := ℝ × (Fin k → ℂ) × ℝ` with group multiplication
`(t₁, z₁, s₁) * (t₂, z₂, s₂) = (t₁ + t₂, fun j ↦ z₁ j + exp(I * (t₁ * lam j)) * z₂ j,
  s₁ + s₂ + (1 / 2) * ∑ j, Im(conj(z₁ j) * (exp(I * (t₁ * lam j)) * z₂ j)))`.

When the frequencies are positive (`hlam : ∀ j : Fin k, 0 < lam j`), its Lie algebra carries an
`Ad`-invariant symmetric nondegenerate bilinear form of Lorentzian signature `(2k + 1, 1)`,
inducing a bi-invariant smooth Lorentzian metric `oscillatorMetric hlam` on
`GeneralOscillatorGroup k lam`.

## Main declarations

* `TauCeti.Manifold.OscillatorSpace`: model real normed vector space `ℝ × (Fin k → ℂ) × ℝ` of
  real dimension `2 * k + 2` (`finrank_oscillatorSpace`).
* `TauCeti.Manifold.GeneralOscillatorGroup`: carrier, coordinates (`toProd`, `mk`, `time`,
  `complex`, `central`, `toProdDiffeomorph`), topological and real-analytic/smooth manifold
  instances, `Group`, `LieGroup`, `Group.IsSolvable`, and tangent dimension `2 * k + 2`.
* `TauCeti.Manifold.GeneralOscillatorGroup.mulLeftLinearPart`,
  `TauCeti.Manifold.GeneralOscillatorGroup.mfderiv_mul_left`,
  `TauCeti.Manifold.GeneralOscillatorGroup.mulRightLinearPart`,
  `TauCeti.Manifold.GeneralOscillatorGroup.mfderiv_mul_right`: explicit differentials of left and
  right multiplication.
* `TauCeti.Manifold.GeneralOscillatorGroup.ofSpace`,
  `TauCeti.Manifold.GeneralOscillatorGroup.bracket_ofSpace`,
  `TauCeti.Manifold.GeneralOscillatorGroup.bracket_mk`,
  `TauCeti.Manifold.GeneralOscillatorGroup.instLieAlgebraIsSolvable`: exact Lie algebra bracket and
  3-step derived-series solvability of `GroupLieAlgebra`.
* `TauCeti.Manifold.oscillatorBilinForm`, `TauCeti.Manifold.oscillatorLieBilinForm`,
  `TauCeti.Manifold.lieInvariant_oscillatorLieBilinForm`,
  `TauCeti.Manifold.adjoint_invariant_oscillatorLieBilinForm`: symmetric nondegenerate
  `ad`- and `Ad`-invariant bilinear form of signature `(2 * k + 1, 1)`.
* `TauCeti.Manifold.oscillatorMetric`, `TauCeti.Manifold.oscillatorMetric_mfderiv_mul_left`,
  `TauCeti.Manifold.oscillatorMetric_mfderiv_mul_right`,
  `TauCeti.Manifold.signature_oscillatorMetric`,
  `TauCeti.Manifold.isLorentzianMetric_oscillatorMetric`: bi-invariant smooth Lorentzian metric of
  signature `(2 * k + 1, 1)` with explicit timelike, spacelike, and null directions, plus 4D
  positive and negative witnesses.
-/

@[expose] public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Model space, carrier, manifold structure, and dimension -/

/-- Model real normed vector space `ℝ × (Fin k → ℂ) × ℝ` underlying the `(2k + 2)`-dimensional
general oscillator group. -/
abbrev OscillatorSpace (k : ℕ) : Type :=
  ℝ × (Fin k → ℂ) × ℝ

/-- The real vector space `OscillatorSpace k = ℝ × (Fin k → ℂ) × ℝ` has dimension `2 * k + 2`. -/
theorem finrank_oscillatorSpace (k : ℕ) :
    Module.finrank ℝ (OscillatorSpace k) = 2 * k + 2 := by
  change Module.finrank ℝ (ℝ × (Fin k → ℂ) × ℝ) = 2 * k + 2
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype ℝ]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, smul_eq_mul]
  omega

/-- The `(2k + 2)`-dimensional general oscillator group $\mathrm{Osc}_k(\lambda)$ associated to
`k : ℕ` and frequencies `lam : Fin k → ℝ`, modelled on `OscillatorSpace k = ℝ × (Fin k → ℂ) × ℝ`. -/
def GeneralOscillatorGroup (k : ℕ) (_lam : Fin k → ℝ) : Type :=
  OscillatorSpace k

namespace GeneralOscillatorGroup

section Carrier

variable {k : ℕ} {lam : Fin k → ℝ}

/-- Global coordinate equivalence `GeneralOscillatorGroup k lam ≃ OscillatorSpace k`. -/
def toProd (k : ℕ) (lam : Fin k → ℝ) : GeneralOscillatorGroup k lam ≃ OscillatorSpace k :=
  Equiv.refl _

/-- Construct a point of `GeneralOscillatorGroup k lam` from time `t : ℝ`, complex Heisenberg vector
`z : Fin k → ℂ`, and central coordinate `s : ℝ`. -/
def mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) : GeneralOscillatorGroup k lam :=
  (toProd k lam).symm (t, z, s)

/-- Time coordinate projection `GeneralOscillatorGroup k lam → ℝ`. -/
def time (p : GeneralOscillatorGroup k lam) : ℝ :=
  (toProd k lam p).1

/-- Complex Heisenberg vector projection `GeneralOscillatorGroup k lam → (Fin k → ℂ)`. -/
def complex (p : GeneralOscillatorGroup k lam) : Fin k → ℂ :=
  (toProd k lam p).2.1

/-- Central coordinate projection `GeneralOscillatorGroup k lam → ℝ`. -/
def central (p : GeneralOscillatorGroup k lam) : ℝ :=
  (toProd k lam p).2.2

theorem mk_def (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    mk (lam := lam) t z s = (toProd k lam).symm (t, z, s) := rfl
theorem time_def (p : GeneralOscillatorGroup k lam) : p.time = (toProd k lam p).1 := rfl
theorem complex_def (p : GeneralOscillatorGroup k lam) : p.complex = (toProd k lam p).2.1 := rfl
theorem central_def (p : GeneralOscillatorGroup k lam) : p.central = (toProd k lam p).2.2 := rfl
theorem toProd_symm_apply (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    (toProd k lam).symm (t, z, s) = mk (lam := lam) t z s := rfl

@[simp, grind =] theorem time_mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    (mk (lam := lam) t z s).time = t := rfl
@[simp, grind =] theorem complex_mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    (mk (lam := lam) t z s).complex = z := rfl
@[simp, grind =] theorem central_mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    (mk (lam := lam) t z s).central = s := rfl
@[simp, grind =] theorem toProd_mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    toProd k lam (mk (lam := lam) t z s) = (t, z, s) := rfl
@[simp, grind =] theorem time_toProd_symm (x : OscillatorSpace k) :
    ((toProd k lam).symm x).time = x.1 := rfl
@[simp, grind =] theorem complex_toProd_symm (x : OscillatorSpace k) :
    ((toProd k lam).symm x).complex = x.2.1 := rfl
@[simp, grind =] theorem central_toProd_symm (x : OscillatorSpace k) :
    ((toProd k lam).symm x).central = x.2.2 := rfl

/-- Two elements of `GeneralOscillatorGroup k lam` coincide iff their `time`, `complex`, and
`central` coordinates coincide. -/
@[ext]
theorem ext {p q : GeneralOscillatorGroup k lam} (ht : p.time = q.time) (hz : p.complex = q.complex)
    (hs : p.central = q.central) : p = q :=
  (toProd k lam).injective (Prod.ext ht (Prod.ext hz hs))

@[simp, grind =] theorem mk_time_complex_central (p : GeneralOscillatorGroup k lam) :
    mk p.time p.complex p.central = p := ext rfl rfl rfl

@[simp] theorem mk_inj {t₁ t₂ : ℝ} {z₁ z₂ : Fin k → ℂ} {s₁ s₂ : ℝ} :
    mk (lam := lam) t₁ z₁ s₁ = mk (lam := lam) t₂ z₂ s₂ ↔ t₁ = t₂ ∧ z₁ = z₂ ∧ s₁ = s₂ :=
  ⟨fun h ↦ ⟨congrArg time h, congrArg complex h, congrArg central h⟩,
    fun ⟨ht, hz, hs⟩ ↦ by rw [ht, hz, hs]⟩

/-- Topology on `GeneralOscillatorGroup k lam` inherited from `OscillatorSpace k`. -/
instance instTopologicalSpace : TopologicalSpace (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (TopologicalSpace (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is Hausdorff. -/
instance instT2Space : T2Space (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (T2Space (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (SecondCountableTopology (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is contractible, being homeomorphic to `OscillatorSpace k`. -/
instance instContractibleSpace : ContractibleSpace (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (ContractibleSpace (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is simply connected, as a contractible space. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (GeneralOscillatorGroup k lam) :=
  SimplyConnectedSpace.ofContractible (GeneralOscillatorGroup k lam)

/-- `GeneralOscillatorGroup k lam` is connected. -/
instance instConnectedSpace : ConnectedSpace (GeneralOscillatorGroup k lam) :=
  inferInstance

/-- `GeneralOscillatorGroup k lam` is nontrivial for every `k` and `lam`. -/
instance instNontrivial : Nontrivial (GeneralOscillatorGroup k lam) :=
  ⟨⟨mk 0 0 0, mk 1 0 0, fun h ↦ zero_ne_one (congrArg time h)⟩⟩

/-- Global chart of `GeneralOscillatorGroup k lam` modelled on `OscillatorSpace k`. -/
instance instChartedSpace : ChartedSpace (OscillatorSpace k) (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (ChartedSpace (OscillatorSpace k) (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is a real-analytic manifold modelled on `OscillatorSpace k`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, OscillatorSpace k) ω (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, OscillatorSpace k) ω (OscillatorSpace k))

/-- `GeneralOscillatorGroup k lam` is a `C^∞` smooth manifold modelled on `OscillatorSpace k`. -/
instance instIsManifoldSmooth :
    IsManifold 𝓘(ℝ, OscillatorSpace k) ∞ (GeneralOscillatorGroup k lam) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, OscillatorSpace k) ∞ (OscillatorSpace k))

/-- Global coordinate diffeomorphism `GeneralOscillatorGroup k lam ≃ₘ OscillatorSpace k`. -/
def toProdDiffeomorph (k : ℕ) (lam : Fin k → ℝ) :
    GeneralOscillatorGroup k lam ≃ₘ⟮𝓘(ℝ, OscillatorSpace k), 𝓘(ℝ, OscillatorSpace k)⟯
      OscillatorSpace k where
  toEquiv := toProd k lam
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp]
theorem coe_toProdDiffeomorph (k : ℕ) (lam : Fin k → ℝ) :
    ⇑(toProdDiffeomorph k lam) = toProd k lam := rfl

@[simp]
theorem coe_toProdDiffeomorph_symm (k : ℕ) (lam : Fin k → ℝ) :
    ⇑(toProdDiffeomorph k lam).symm = (toProd k lam).symm := rfl

/-- Every tangent space of `GeneralOscillatorGroup k lam` has real dimension `2 * k + 2`. -/
theorem finrank_tangentSpace (p : GeneralOscillatorGroup k lam) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, OscillatorSpace k) p) = 2 * k + 2 := by
  rw [(tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) p).toLinearEquiv.finrank_eq,
    finrank_oscillatorSpace]

end Carrier

/-! ### 2. Group law, smooth Lie group structure, and group solvability -/

section GroupStructure

variable {k : ℕ} {lam : Fin k → ℝ}

private theorem cexp_I_add_mul (t₁ t₂ c : ℝ) :
    Complex.exp (Complex.I * ↑((t₁ + t₂) * c)) =
      Complex.exp (Complex.I * ↑(t₁ * c)) * Complex.exp (Complex.I * ↑(t₂ * c)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem star_cexp_I_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * ↑θ)) = Complex.exp (Complex.I * ↑(-θ)) := by
  rw [← Complex.exp_conj]; congr 1; simp

private theorem star_cexp_I_mul_cexp_I (θ : ℝ) (u v : ℂ) :
    starRingEnd ℂ (Complex.exp (Complex.I * ↑θ) * u) * (Complex.exp (Complex.I * ↑θ) * v) =
      starRingEnd ℂ u * v := by
  rw [map_mul, star_cexp_I_ofReal]
  have h1 : Complex.exp (Complex.I * ↑(-θ)) * Complex.exp (Complex.I * ↑θ) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ↑(-θ) + Complex.I * ↑θ = 0 by push_cast; ring,
      Complex.exp_zero]
  have h2 : (Complex.exp (Complex.I * ↑(-θ)) * starRingEnd ℂ u) *
      (Complex.exp (Complex.I * ↑θ) * v) =
      (Complex.exp (Complex.I * ↑(-θ)) * Complex.exp (Complex.I * ↑θ)) *
        (starRingEnd ℂ u * v) := by ring
  rw [h2, h1, one_mul]

private theorem im_star_neg_mul_self (u : ℂ) : (starRingEnd ℂ (-u) * u).im = 0 := by
  simp only [map_neg, neg_mul, Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Oscillator group multiplication on `GeneralOscillatorGroup k lam`. -/
instance instMul : Mul (GeneralOscillatorGroup k lam) where
  mul p q :=
    mk (p.time + q.time)
      (fun j ↦ p.complex j + Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j)
      (p.central + q.central +
        (1 / 2 : ℝ) * ∑ j : Fin k,
          (starRingEnd ℂ (p.complex j) *
            (Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j)).im)

/-- Identity element `mk 0 0 0` of `GeneralOscillatorGroup k lam`. -/
instance instOne : One (GeneralOscillatorGroup k lam) where
  one := mk 0 0 0

/-- Group inversion `p⁻¹ = mk (-p.time) (fun j ↦ -exp(I * (-p.time * lam j)) * p.complex j)
(-p.central)` on `GeneralOscillatorGroup k lam`. -/
instance instInv : Inv (GeneralOscillatorGroup k lam) where
  inv p :=
    mk (-p.time)
      (fun j ↦ -Complex.exp (Complex.I * ↑(-p.time * lam j)) * p.complex j)
      (-p.central)

theorem one_def : (1 : GeneralOscillatorGroup k lam) = mk 0 0 0 := rfl
@[simp, grind =] theorem time_mul (p q : GeneralOscillatorGroup k lam) :
    (p * q).time = p.time + q.time := rfl
@[simp, grind =] theorem complex_mul (p q : GeneralOscillatorGroup k lam) :
    (p * q).complex =
      fun j ↦ p.complex j + Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j := rfl
theorem complex_mul_apply (p q : GeneralOscillatorGroup k lam) (j : Fin k) :
    (p * q).complex j =
      p.complex j + Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j := rfl
@[simp, grind =] theorem central_mul (p q : GeneralOscillatorGroup k lam) :
    (p * q).central = p.central + q.central +
      (1 / 2 : ℝ) * ∑ j : Fin k,
        (starRingEnd ℂ (p.complex j) *
          (Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j)).im := rfl
@[simp, grind =] theorem time_one : (1 : GeneralOscillatorGroup k lam).time = 0 := rfl
@[simp, grind =] theorem complex_one : (1 : GeneralOscillatorGroup k lam).complex = 0 := rfl
@[simp, grind =] theorem central_one : (1 : GeneralOscillatorGroup k lam).central = 0 := rfl
@[simp, grind =] theorem toProd_one : toProd k lam (1 : GeneralOscillatorGroup k lam) = 0 := rfl
@[simp, grind =] theorem time_inv (p : GeneralOscillatorGroup k lam) : p⁻¹.time = -p.time := rfl
@[simp, grind =] theorem complex_inv (p : GeneralOscillatorGroup k lam) :
    p⁻¹.complex = fun j ↦ -Complex.exp (Complex.I * ↑(-p.time * lam j)) * p.complex j := rfl
theorem complex_inv_apply (p : GeneralOscillatorGroup k lam) (j : Fin k) :
    p⁻¹.complex j = -Complex.exp (Complex.I * ↑(-p.time * lam j)) * p.complex j := rfl
@[simp, grind =] theorem central_inv (p : GeneralOscillatorGroup k lam) :
    p⁻¹.central = -p.central := rfl
theorem inv_mk (t : ℝ) (z : Fin k → ℂ) (s : ℝ) :
    (mk (lam := lam) t z s)⁻¹ =
      mk (-t) (fun j ↦ -Complex.exp (Complex.I * ↑(-t * lam j)) * z j) (-s) := rfl

/-- `GeneralOscillatorGroup k lam` is a group under the oscillator group law. -/
instance instGroup : Group (GeneralOscillatorGroup k lam) where
  mul_assoc p q r := by
    ext
    · simp only [time_mul]; ring
    · simp only [complex_mul, time_mul, cexp_I_add_mul]; ring
    · simp only [central_mul, complex_mul, time_mul]
      have hs1 (j : Fin k) :
          (starRingEnd ℂ (p.complex j + Complex.exp (Complex.I * ↑(p.time * lam j)) * q.complex j) *
            (Complex.exp (Complex.I * ↑((p.time + q.time) * lam j)) * r.complex j)).im =
          (starRingEnd ℂ (p.complex j) *
            (Complex.exp (Complex.I * ↑(p.time * lam j)) *
              (Complex.exp (Complex.I * ↑(q.time * lam j)) * r.complex j))).im +
          (starRingEnd ℂ (q.complex j) *
            (Complex.exp (Complex.I * ↑(q.time * lam j)) * r.complex j)).im := by
        rw [cexp_I_add_mul, mul_assoc (Complex.exp (Complex.I * ↑(p.time * lam j))), map_add,
          add_mul, Complex.add_im, star_cexp_I_mul_cexp_I]
      simp only [hs1, mul_add, Complex.add_im, Finset.sum_add_distrib]
      ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp
    · simp
    · simp only [central_mul, central_inv, complex_inv, time_inv, central_one,
        neg_add_cancel, zero_add]
      have hzero (j : Fin k) :
          (starRingEnd ℂ (-Complex.exp (Complex.I * ↑(-p.time * lam j)) * p.complex j) *
            (Complex.exp (Complex.I * ↑(-p.time * lam j)) * p.complex j)).im = 0 := by
        rw [neg_mul]; exact im_star_neg_mul_self _
      rw [Finset.sum_eq_zero fun j _ ↦ hzero j, mul_zero]

private theorem contDiff_cexp_I_mul (c : ℝ) :
    ContDiff ℝ ω (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(t * c))) := by
  have hlin : ContDiff ℝ ω (fun t : ℝ ↦ Complex.I * Complex.ofRealCLM (t * c)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))
  exact hlin.cexp

private theorem contDiff_mul_model (k : ℕ) (lam : Fin k → ℝ) :
    ContDiff ℝ ω (fun pq : OscillatorSpace k × OscillatorSpace k ↦
      toProd k lam ((toProd k lam).symm pq.1 * (toProd k lam).symm pq.2)) := by
  let P := OscillatorSpace k × OscillatorSpace k
  have ht1 : ContDiff ℝ ω (fun pq : P ↦ pq.1.1) := contDiff_fst.comp contDiff_fst
  have ht2 : ContDiff ℝ ω (fun pq : P ↦ pq.2.1) := contDiff_fst.comp contDiff_snd
  have hz1 (j : Fin k) : ContDiff ℝ ω (fun pq : P ↦ pq.1.2.1 j) :=
    (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℝ] ℂ).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hz2 (j : Fin k) : ContDiff ℝ ω (fun pq : P ↦ pq.2.2.1 j) :=
    (ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℝ] ℂ).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hs1 : ContDiff ℝ ω (fun pq : P ↦ pq.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hs2 : ContDiff ℝ ω (fun pq : P ↦ pq.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hrot (j : Fin k) : ContDiff ℝ ω
      (fun pq : P ↦ Complex.exp (Complex.I * ↑(pq.1.1 * lam j)) * pq.2.2.1 j) :=
    ((contDiff_cexp_I_mul (lam j)).comp ht1).mul (hz2 j)
  have hcomp := contDiff_pi.mpr fun j ↦ (hz1 j).add (hrot j)
  have hcent : ContDiff ℝ ω (fun pq : P ↦ pq.1.2.2 + pq.2.2.2 +
      (1 / 2 : ℝ) * ∑ j : Fin k, (starRingEnd ℂ (pq.1.2.1 j) *
        (Complex.exp (Complex.I * ↑(pq.1.1 * lam j)) * pq.2.2.1 j)).im) :=
    (hs1.add hs2).add (contDiff_const.mul (ContDiff.sum fun j _ ↦
      Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (hz1 j)).mul (hrot j))))
  exact (ht1.add ht2).prodMk (hcomp.prodMk hcent)

private theorem contDiff_inv_model (k : ℕ) (lam : Fin k → ℝ) :
    ContDiff ℝ ω (fun p : OscillatorSpace k ↦ toProd k lam ((toProd k lam).symm p)⁻¹) := by
  have ht : ContDiff ℝ ω (fun p : OscillatorSpace k ↦ -p.1) := contDiff_fst.neg
  have hz := contDiff_pi.mpr fun j : Fin k ↦
    (((contDiff_cexp_I_mul (lam j)).comp ht).neg).mul
      ((ContinuousLinearMap.proj j : (Fin k → ℂ) →L[ℝ] ℂ).contDiff.comp
        (contDiff_fst.comp contDiff_snd))
  exact ht.prodMk (hz.prodMk (contDiff_snd.comp contDiff_snd).neg)

/-- `GeneralOscillatorGroup k lam` is a real-analytic Lie group modelled on `OscillatorSpace k`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, OscillatorSpace k) ω (GeneralOscillatorGroup k lam) where
  contMDiff_mul := by
    change ContMDiff
      (ModelWithCorners.prod 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k))
      𝓘(ℝ, OscillatorSpace k) ω
      (fun pq : OscillatorSpace k × OscillatorSpace k ↦
        toProd k lam ((toProd k lam).symm pq.1 * (toProd k lam).symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul_model k lam).contMDiff
  contMDiff_inv := (contDiff_inv_model k lam).contMDiff

/-- `GeneralOscillatorGroup k lam` is a `C^∞` smooth Lie group modelled on `OscillatorSpace k`. -/
instance instLieGroupSmooth : LieGroup 𝓘(ℝ, OscillatorSpace k) ∞ (GeneralOscillatorGroup k lam) :=
  LieGroup.of_le (m := ∞) (n := ω) (by simp)

/-- Group homomorphism projecting `GeneralOscillatorGroup k lam` onto its additive time factor
`Multiplicative ℝ`. -/
def timeHom (k : ℕ) (lam : Fin k → ℝ) : GeneralOscillatorGroup k lam →* Multiplicative ℝ where
  toFun p := Multiplicative.ofAdd p.time
  map_one' := by simp [one_def]
  map_mul' p q := by rw [time_mul, ofAdd_add]

theorem timeHom_def (p : GeneralOscillatorGroup k lam) :
    timeHom k lam p = Multiplicative.ofAdd p.time := rfl

@[simp, grind =] theorem toAdd_timeHom (p : GeneralOscillatorGroup k lam) :
    Multiplicative.toAdd (timeHom k lam p) = p.time := rfl

/-- Central subgroup homomorphism embedding `Multiplicative ℝ` into `GeneralOscillatorGroup k lam`
along the central axis `s ↦ mk 0 0 s`. -/
def centralHom (k : ℕ) (lam : Fin k → ℝ) : Multiplicative ℝ →* GeneralOscillatorGroup k lam where
  toFun s := mk 0 0 (Multiplicative.toAdd s)
  map_one' := rfl
  map_mul' s₁ s₂ := by ext <;> simp [toAdd_mul]

theorem centralHom_def (s : Multiplicative ℝ) :
    centralHom k lam s = mk 0 0 (Multiplicative.toAdd s) := rfl

@[simp, grind =] theorem time_centralHom (s : Multiplicative ℝ) :
    (centralHom k lam s).time = 0 := rfl
@[simp, grind =] theorem complex_centralHom (s : Multiplicative ℝ) :
    (centralHom k lam s).complex = 0 := rfl
@[simp, grind =] theorem central_centralHom (s : Multiplicative ℝ) :
    (centralHom k lam s).central = Multiplicative.toAdd s := rfl

/-- Abstract group solvability of `GeneralOscillatorGroup k lam`, proved via the exact extensions
by the Heisenberg kernel `(timeHom k lam).ker` and the central subgroup `Multiplicative ℝ`. -/
instance instGroupIsSolvable : Group.IsSolvable (GeneralOscillatorGroup k lam) := by
  let H := (timeHom k lam).ker
  let zProj : H →* Multiplicative (Fin k → ℂ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.1.complex
      map_one' := rfl
      map_mul' := fun x y ↦ by
        have hx : x.1.time = 0 := congrArg Multiplicative.toAdd ((timeHom k lam).mem_ker.mp x.2)
        rw [← ofAdd_add]; congr 1; funext j; simp [hx] }
  let cLift : Multiplicative ℝ →* H :=
    { toFun := fun s ↦ ⟨centralHom k lam s, (timeHom k lam).mem_ker.mpr rfl⟩
      map_one' := rfl
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (map_mul (centralHom k lam) s₁ s₂) }
  have hH : Group.IsSolvable H :=
    Group.isSolvable_of_ker_le_range cLift zProj fun x hx ↦
      ⟨Multiplicative.ofAdd x.1.central, Subtype.ext (ext
        (congrArg Multiplicative.toAdd ((timeHom k lam).mem_ker.mp x.2)).symm
        (congrArg Multiplicative.toAdd (zProj.mem_ker.mp hx)).symm rfl)⟩
  exact Group.isSolvable_of_ker_le_range H.subtype (timeHom k lam) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩

end GroupStructure

/-! ### 3. Differentials of translations, Lie algebra bracket, and Lie solvability -/

section LieAlgebraStructure

variable {k : ℕ} {lam : Fin k → ℝ}

private def timeProjCLM (k : ℕ) : OscillatorSpace k →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((Fin k → ℂ) × ℝ)

private def complexProjCLM {k : ℕ} (j : Fin k) : OscillatorSpace k →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℂ) j).comp
    ((ContinuousLinearMap.fst ℝ (Fin k → ℂ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin k → ℂ) × ℝ)))

private def centralProjCLM (k : ℕ) : OscillatorSpace k →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin k → ℂ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ((Fin k → ℂ) × ℝ))

private theorem im_ofReal_mul (r : ℝ) (z : ℂ) : (↑r * z).im = r * z.im := by simp [Complex.mul_im]

private theorem im_mul_ofReal_mul (a b : ℂ) (r : ℝ) : (a * (↑r * b)).im = r * (a * b).im := by
  rw [mul_left_comm, im_ofReal_mul]

private theorem im_mul_I_ofReal_mul (a b : ℂ) (r c : ℝ) :
    (a * (Complex.I * ↑(r * c) * b)).im = r * (a * (Complex.I * ↑c * b)).im := by
  push_cast
  rw [show a * (Complex.I * (↑r * ↑c) * b) = ↑r * (a * (Complex.I * ↑c * b)) by ring,
    im_ofReal_mul]

/-- Continuous linear part of left multiplication by `p` on `GeneralOscillatorGroup k lam` in model
coordinates `OscillatorSpace k`. -/
def mulLeftLinearPart (lam : Fin k → ℝ) (p : GeneralOscillatorGroup k lam) :
    OscillatorSpace k →L[ℝ] OscillatorSpace k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (v.1, fun j ↦ Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j,
          v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
            (starRingEnd ℂ (p.complex j) *
              (Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j)).im)
      map_add' := fun u v ↦ by
        refine Prod.ext rfl (Prod.ext (funext fun j ↦ mul_add _ _ _) ?_)
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_im,
          Finset.sum_add_distrib]; ring
      map_smul' := fun r v ↦ by
        refine Prod.ext rfl (Prod.ext
          (funext fun _ ↦ by simp [Complex.real_smul, mul_left_comm]) ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, smul_eq_mul]
        have hs (j : Fin k) :
            (starRingEnd ℂ (p.complex j) *
              (Complex.exp (Complex.I * ↑(p.time * lam j)) * (↑r * v.2.1 j))).im =
            r * (starRingEnd ℂ (p.complex j) *
              (Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j)).im := by
          rw [mul_left_comm (Complex.exp _) (↑r), im_mul_ofReal_mul]
        simp only [hs, ← Finset.mul_sum]; ring }

theorem mulLeftLinearPart_def (lam : Fin k → ℝ) (p : GeneralOscillatorGroup k lam)
    (v : OscillatorSpace k) :
    mulLeftLinearPart lam p v =
      (v.1, fun j ↦ Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j,
        v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
          (starRingEnd ℂ (p.complex j) *
            (Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j)).im) := rfl

@[simp, grind =] theorem mulLeftLinearPart_apply (lam : Fin k → ℝ)
    (p : GeneralOscillatorGroup k lam) (v : OscillatorSpace k) :
    mulLeftLinearPart lam p v =
      (v.1, fun j ↦ Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j,
        v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
          (starRingEnd ℂ (p.complex j) *
            (Complex.exp (Complex.I * ↑(p.time * lam j)) * v.2.1 j)).im) := rfl

private theorem mul_left_eq_affine (p : GeneralOscillatorGroup k lam) :
    (p * ·) =
      (toProd k lam).symm ∘
        (fun r ↦ mulLeftLinearPart lam p r + toProd k lam p) ∘ toProd k lam := by
  funext q; ext
  · simp [mulLeftLinearPart_apply, ← time_def, add_comm]
  · simp [mulLeftLinearPart_apply, ← time_def, ← complex_def, add_comm]
  · simp only [Function.comp_apply, central_toProd_symm, Prod.snd_add, mulLeftLinearPart_apply,
      central_mul, ← time_def, ← complex_def, ← central_def]; ring

/-- Left multiplication by `p` has manifold derivative `mulLeftLinearPart lam p` at every `q`. -/
theorem hasMFDerivAt_mul_left (p q : GeneralOscillatorGroup k lam) :
    HasMFDerivAt 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (p * ·) q
      (mulLeftLinearPart lam p) := by
  rw [mul_left_eq_affine]
  exact ((mulLeftLinearPart lam p).hasFDerivAt.add_const (toProd k lam p)).hasMFDerivAt

/-- Explicit differential of left multiplication by `p` at `q`, read in model coordinates
`OscillatorSpace k`. -/
theorem mfderiv_mul_left (p q : GeneralOscillatorGroup k lam)
    (v : TangentSpace 𝓘(ℝ, OscillatorSpace k) q) :
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (p * q)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (p * ·) q v) =
      mulLeftLinearPart lam p (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) q v) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, OscillatorSpace k) q →L[ℝ]
      TangentSpace 𝓘(ℝ, OscillatorSpace k) (p * q) ↦
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (p * q) (L v))
    (hasMFDerivAt_mul_left p q).mfderiv

/-- Continuous linear differential of right multiplication `(· * p)` at `q` on
`GeneralOscillatorGroup k lam`, expressed in model coordinates `OscillatorSpace k`. -/
def mulRightLinearPart (lam : Fin k → ℝ) (q p : GeneralOscillatorGroup k lam) :
    OscillatorSpace k →L[ℝ] OscillatorSpace k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (v.1,
          fun j ↦ v.2.1 j +
            Complex.I * ↑(v.1 * lam j) *
              (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j),
          v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
            ((starRingEnd ℂ (v.2.1 j) *
                (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j)).im +
              (starRingEnd ℂ (q.complex j) *
                (Complex.I * ↑(v.1 * lam j) *
                  (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j))).im))
      map_add' := fun u v ↦ by
        refine Prod.ext rfl (Prod.ext (funext fun j ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; push_cast; ring) ?_)
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, mul_add,
          Complex.ofReal_add, Complex.add_im, Finset.sum_add_distrib]; ring
      map_smul' := fun r v ↦ by
        refine Prod.ext rfl (Prod.ext (funext fun j ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
            RingHom.id_apply, smul_eq_mul]; push_cast; ring) ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc (r : ℂ),
          im_ofReal_mul, im_mul_I_ofReal_mul, mul_assoc r, ← mul_add, ← Finset.mul_sum]
        ring }

theorem mulRightLinearPart_def (lam : Fin k → ℝ) (q p : GeneralOscillatorGroup k lam)
    (v : OscillatorSpace k) :
    mulRightLinearPart lam q p v =
      (v.1,
        fun j ↦ v.2.1 j +
          Complex.I * ↑(v.1 * lam j) *
            (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j),
        v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
          ((starRingEnd ℂ (v.2.1 j) *
              (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j)).im +
            (starRingEnd ℂ (q.complex j) *
              (Complex.I * ↑(v.1 * lam j) *
                (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j))).im)) := rfl

@[simp, grind =] theorem mulRightLinearPart_apply (lam : Fin k → ℝ)
    (q p : GeneralOscillatorGroup k lam) (v : OscillatorSpace k) :
    mulRightLinearPart lam q p v =
      (v.1,
        fun j ↦ v.2.1 j +
          Complex.I * ↑(v.1 * lam j) *
            (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j),
        v.2.2 + (1 / 2 : ℝ) * ∑ j : Fin k,
          ((starRingEnd ℂ (v.2.1 j) *
              (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j)).im +
            (starRingEnd ℂ (q.complex j) *
              (Complex.I * ↑(v.1 * lam j) *
                (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j))).im)) := rfl

private theorem hasFDerivAt_rot_model (c : ℝ) (w : ℂ) (x : OscillatorSpace k) :
    HasFDerivAt (fun y : OscillatorSpace k ↦ Complex.exp (Complex.I * ↑(y.1 * c)) * w)
      ((timeProjCLM k).smulRight
        (Complex.I * ↑c * (Complex.exp (Complex.I * ↑(x.1 * c)) * w))) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r * c) c x.1 := by
    simpa using (hasDerivAt_id x.1).mul_const c
  have h2 : HasDerivAt (fun r : ℝ ↦ Complex.I * Complex.ofRealCLM (r * c))
      (Complex.I * ↑c) x.1 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x.1 h1).const_mul Complex.I
  have h3 : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ↑(r * c)) * w)
      (Complex.I * ↑c * (Complex.exp (Complex.I * ↑(x.1 * c)) * w)) x.1 := by
    refine (h2.cexp.mul_const w).congr_deriv ?_
    rw [Complex.ofRealCLM_apply]
    ring
  have h4 := h3.hasFDerivAt
  rw [← show timeProjCLM k x = x.1 from rfl] at h4
  exact (h4.comp x (timeProjCLM k).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [timeProjCLM])

/-- Right multiplication `(· * p)` has manifold derivative `mulRightLinearPart lam q p` at `q`. -/
theorem hasMFDerivAt_mul_right (q p : GeneralOscillatorGroup k lam) :
    HasMFDerivAt 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (· * p) q
      (mulRightLinearPart lam q p) := by
  let x : OscillatorSpace k := toProd k lam q
  have ht := (timeProjCLM k).hasFDerivAt (x := x) |>.add_const p.time
  have hrot (j : Fin k) := hasFDerivAt_rot_model (lam j) (p.complex j) x
  have hz := hasFDerivAt_pi.mpr fun j ↦ (complexProjCLM j).hasFDerivAt.add (hrot j)
  have hconj (j : Fin k) :=
    (Complex.conjCLE.toContinuousLinearMap.comp (complexProjCLM j)).hasFDerivAt (x := x)
  have hprod (j : Fin k) := Complex.imCLM.hasFDerivAt.comp x ((hconj j).mul (hrot j))
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hprod j
  have hs_base := ((centralProjCLM k).hasFDerivAt.add_const p.central).add
    (hsum.const_mul (1 / 2 : ℝ))
  have hraw := ht.prodMk (hz.prodMk hs_base)
  have htotal : HasFDerivAt
      (fun y : OscillatorSpace k ↦ toProd k lam ((toProd k lam).symm y * p))
      (mulRightLinearPart lam q p) x :=
    (hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change (((toProd k lam).symm y) * p).central = _
        rw [central_mul]
        simp [Finset.sum_apply, centralProjCLM, complexProjCLM])).congr_fderiv <|
      ContinuousLinearMap.ext fun v ↦ by
        rw [mulRightLinearPart_apply]
        refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) ?_)
        · change v.2.1 j + v.1 • (Complex.I * ↑(lam j) *
            (Complex.exp (Complex.I * ↑(q.time * lam j)) * p.complex j)) = _
          rw [Complex.real_smul]
          push_cast
          ring
        · simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.imCLM_apply,
            centralProjCLM, timeProjCLM, complexProjCLM, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.add_im, add_comm]
          congr 1
          · congr 1
            exact mul_comm _ _
          · congr 1
            change starRingEnd ℂ (q.complex i) *
                (v.1 • (Complex.I * ↑(lam i) *
                  (Complex.exp (Complex.I * ↑(q.time * lam i)) * p.complex i))) = _
            rw [Complex.real_smul]
            push_cast
            ring
  exact htotal.hasMFDerivAt

/-- Explicit differential of right multiplication `(· * p)` at `q`, read in model coordinates
`OscillatorSpace k`. -/
theorem mfderiv_mul_right (q p : GeneralOscillatorGroup k lam)
    (v : TangentSpace 𝓘(ℝ, OscillatorSpace k) q) :
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (q * p)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (· * p) q v) =
      mulRightLinearPart lam q p (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) q v) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, OscillatorSpace k) q →L[ℝ]
      TangentSpace 𝓘(ℝ, OscillatorSpace k) (q * p) ↦
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (q * p) (L v))
    (hasMFDerivAt_mul_right q p).mfderiv

/-- Canonical continuous linear equivalence identifying the model space `OscillatorSpace k` with
the tangent Lie algebra `GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)`. -/
def ofSpace (k : ℕ) (lam : Fin k → ℝ) :
    OscillatorSpace k ≃L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam) :=
  (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam)).symm

theorem ofSpace_def (k : ℕ) (lam : Fin k → ℝ) :
    ofSpace k lam =
      (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam)).symm :=
  rfl

theorem ofSpace_symm_eq (k : ℕ) (lam : Fin k → ℝ) :
    (ofSpace k lam).symm =
      tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam) :=
  rfl

@[simp, grind =]
theorem tangentSpaceCastModel_ofSpace (v : OscillatorSpace k) :
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam)
      (ofSpace k lam v) = v :=
  rfl

@[simp, grind =]
theorem ofSpace_symm_ofSpace (v : OscillatorSpace k) :
    (ofSpace k lam).symm (ofSpace k lam v) = v :=
  rfl

/-- Evaluation of the left-invariant vector field generated by `v` at `p`, read in model
coordinates `OscillatorSpace k`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField
    (v : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam))
    (p : GeneralOscillatorGroup k lam) :
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) p (mulInvariantVectorField v p) =
      mulLeftLinearPart lam p
        (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam) v) :=
  mfderiv_mul_left p 1 v

private def lieDerivZeroCLM (lam : Fin k → ℝ) (v₀ : OscillatorSpace k) :
    OscillatorSpace k →L[ℝ] OscillatorSpace k :=
  (0 : OscillatorSpace k →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.pi fun j ↦
        (timeProjCLM k).smulRight (Complex.I * ↑(lam j) * v₀.2.1 j)).prod
      ((1 / 2 : ℝ) • ∑ j : Fin k,
        Complex.imCLM.comp
          (((ContinuousLinearMap.mul ℝ ℂ).flip (v₀.2.1 j)).comp
            (Complex.conjCLE.toContinuousLinearMap.comp (complexProjCLM j)))))

private theorem lieDerivZeroCLM_apply (lam : Fin k → ℝ) (v₀ u : OscillatorSpace k) :
    lieDerivZeroCLM lam v₀ u =
      (0, fun j ↦ Complex.I * ↑(u.1 * lam j) * v₀.2.1 j,
        (1 / 2 : ℝ) * ∑ j : Fin k, (starRingEnd ℂ (u.2.1 j) * v₀.2.1 j).im) := by
  refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) ?_)
  · change u.1 • (Complex.I * ↑(lam j) * v₀.2.1 j) = _
    rw [Complex.real_smul]
    push_cast
    ring
  · simp only [lieDerivZeroCLM, complexProjCLM, ContinuousLinearMap.prod_apply, smul_apply,
      sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.imCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem hasFDerivAt_mulInvariantVectorField_zero
    (v : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    HasFDerivAt
      (fun x : OscillatorSpace k ↦
        tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) ((toProd k lam).symm x)
          (mulInvariantVectorField v ((toProd k lam).symm x)))
      (lieDerivZeroCLM lam
        (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam) v))
      0 := by
  set v₀ : OscillatorSpace k :=
    tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) (1 : GeneralOscillatorGroup k lam) v
  have ht : HasFDerivAt (fun _ : OscillatorSpace k ↦ v₀.1)
      (0 : OscillatorSpace k →L[ℝ] ℝ) 0 := hasFDerivAt_const v₀.1 0
  have hrot (j : Fin k) := hasFDerivAt_rot_model (lam j) (v₀.2.1 j) (0 : OscillatorSpace k)
  have hz := hasFDerivAt_pi.mpr hrot
  have hconj (j : Fin k) :=
    (Complex.conjCLE.toContinuousLinearMap.comp (complexProjCLM j)).hasFDerivAt
      (x := (0 : OscillatorSpace k))
  have hprod (j : Fin k) :=
    Complex.imCLM.hasFDerivAt.comp (0 : OscillatorSpace k) ((hconj j).mul (hrot j))
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hprod j
  have hs := (hasFDerivAt_const v₀.2.2 (0 : OscillatorSpace k)).add
    (hsum.const_mul (1 / 2 : ℝ))
  have hraw : HasFDerivAt
      (fun x : OscillatorSpace k ↦
        tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) ((toProd k lam).symm x)
          (mulInvariantVectorField v ((toProd k lam).symm x))) _ 0 :=
    (ht.prodMk (hz.prodMk hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [tangentSpaceCastModel_mulInvariantVectorField]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp [v₀, mulLeftLinearPart_apply, Finset.sum_apply, complexProjCLM])
  refine hraw.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [lieDerivZeroCLM_apply]
  refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) ?_)
  · change u.1 • (Complex.I * ↑(lam j) *
      (Complex.exp (Complex.I * ↑((0 : OscillatorSpace k).1 * lam j)) * v₀.2.1 j)) = _
    simp [Complex.real_smul, mul_assoc, mul_left_comm, mul_comm]
  · simp [complexProjCLM, smul_apply, sum_apply, mul_comm]

private theorem im_star_mul_swap (a b : ℂ) :
    (starRingEnd ℂ b * a).im = -(starRingEnd ℂ a * b).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact Lie algebra bracket on `GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k)
(GeneralOscillatorGroup k lam)` in model coordinates `OscillatorSpace k`. -/
theorem bracket_ofSpace (v₁ v₂ : OscillatorSpace k) :
    ⁅ofSpace k lam v₁, ofSpace k lam v₂⁆ =
      ofSpace k lam
        (0,
          fun j ↦ Complex.I * ↑(v₁.1 * lam j) * v₂.2.1 j -
            Complex.I * ↑(v₂.1 * lam j) * v₁.2.1 j,
          ∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).im) := by
  let I := 𝓘(ℝ, OscillatorSpace k)
  let f := (toProdDiffeomorph k lam).symm
  let X₁ : GroupLieAlgebra I (GeneralOscillatorGroup k lam) := ofSpace k lam v₁
  let X₂ : GroupLieAlgebra I (GeneralOscillatorGroup k lam) := ofSpace k lam v₂
  apply (tangentSpaceCastModel I (1 : GeneralOscillatorGroup k lam)).injective
  rw [tangentSpaceCastModel_ofSpace]
  let V₁ : OscillatorSpace k → OscillatorSpace k := fun x ↦
    tangentSpaceCastModel I ((toProd k lam).symm x)
      (mulInvariantVectorField X₁ ((toProd k lam).symm x))
  let V₂ : OscillatorSpace k → OscillatorSpace k := fun x ↦
    tangentSpaceCastModel I ((toProd k lam).symm x)
      (mulInvariantVectorField X₂ ((toProd k lam).symm x))
  have hbr : tangentSpaceCastModel I (1 : GeneralOscillatorGroup k lam) ⁅X₁, X₂⁆ =
      VectorField.lieBracket ℝ V₁ V₂ 0 := by
    have hpull := VectorField.mpullback_mlieBracket (I := I) (I' := I) (n := ∞) (f := f)
      (V := mulInvariantVectorField X₁) (W := mulInvariantVectorField X₂)
      (x₀ := (0 : OscillatorSpace k))
      (mdifferentiableAt_mulInvariantVectorField X₁)
      (mdifferentiableAt_mulInvariantVectorField X₂)
      f.contMDiff.contMDiffAt (by simp)
    have hmf_inv : ∀ (x : OscillatorSpace k) (u : TangentSpace I (f x)),
        (mfderiv I I f x).inverse u = tangentSpaceCastModel I (f x) u := fun x u ↦ by
      have hleft : (mfderiv I I (toProdDiffeomorph k lam) (f x)).comp (mfderiv I I f x) =
          ContinuousLinearMap.id ℝ _ :=
        ContinuousLinearMap.ext fun u' ↦ f.mfderiv_symm_apply_mfderiv_apply (by simp) x u'
      have hright : (mfderiv I I f x).comp (mfderiv I I (toProdDiffeomorph k lam) (f x)) =
          ContinuousLinearMap.id ℝ _ :=
        ContinuousLinearMap.ext fun u' ↦ f.mfderiv_apply_mfderiv_symm_apply (by simp) x u'
      rw [ContinuousLinearMap.inverse_eq hright hleft]
      exact congrArg (fun L ↦ L u) (ContinuousLinearMap.id ℝ (OscillatorSpace k)).mfderiv_eq
    have hV₁ : VectorField.mpullback I I f (mulInvariantVectorField X₁) = V₁ :=
      funext fun x ↦ hmf_inv x _
    have hV₂ : VectorField.mpullback I I f (mulInvariantVectorField X₂) = V₂ :=
      funext fun x ↦ hmf_inv x _
    rw [show VectorField.mpullback I I f
          (VectorField.mlieBracket I (mulInvariantVectorField X₁) (mulInvariantVectorField X₂)) 0 =
          tangentSpaceCastModel I (1 : GeneralOscillatorGroup k lam) ⁅X₁, X₂⁆ from hmf_inv 0 _,
      hV₁, hV₂] at hpull
    let V₁' : Π x : OscillatorSpace k, TangentSpace I x := V₁
    let V₂' : Π x : OscillatorSpace k, TangentSpace I x := V₂
    have hE := VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℝ) (E := OscillatorSpace k) (s := Set.univ) (V := V₁') (W := V₂')
    rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at hE
    exact hpull.trans (congrFun hE 0)
  rw [hbr, VectorField.lieBracket, (hasFDerivAt_mulInvariantVectorField_zero X₁).fderiv,
    (hasFDerivAt_mulInvariantVectorField_zero X₂).fderiv]
  have hV₁0 : V₁ 0 = v₁ := by
    change tangentSpaceCastModel I (1 : GeneralOscillatorGroup k lam)
      (mulInvariantVectorField X₁ 1) = v₁; rw [mulInvariantVectorField_one]; rfl
  have hV₂0 : V₂ 0 = v₂ := by
    change tangentSpaceCastModel I (1 : GeneralOscillatorGroup k lam)
      (mulInvariantVectorField X₂ 1) = v₂; rw [mulInvariantVectorField_one]; rfl
  rw [hV₁0, hV₂0]
  change lieDerivZeroCLM lam v₂ v₁ - lieDerivZeroCLM lam v₁ v₂ = _
  rw [lieDerivZeroCLM_apply, lieDerivZeroCLM_apply]
  refine Prod.ext (sub_zero 0) (Prod.ext rfl ?_)
  change (1 / 2 : ℝ) * (∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).im) -
      (1 / 2 : ℝ) * (∑ j : Fin k, (starRingEnd ℂ (v₂.2.1 j) * v₁.2.1 j).im) = _
  have hswap : (∑ j : Fin k, (starRingEnd ℂ (v₂.2.1 j) * v₁.2.1 j).im) =
      -(∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).im) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ im_star_mul_swap (v₁.2.1 j) (v₂.2.1 j)
  rw [hswap]; ring

/-- Tuple-coordinate form of the Lie algebra bracket on `GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k)
(GeneralOscillatorGroup k lam)`. -/
@[simp, grind =]
theorem bracket_mk (τ₁ : ℝ) (w₁ : Fin k → ℂ) (σ₁ : ℝ) (τ₂ : ℝ) (w₂ : Fin k → ℂ) (σ₂ : ℝ) :
    ⁅ofSpace k lam (τ₁, w₁, σ₁), ofSpace k lam (τ₂, w₂, σ₂)⁆ =
      ofSpace k lam
        (0, fun j ↦ Complex.I * ↑(τ₁ * lam j) * w₂ j - Complex.I * ↑(τ₂ * lam j) * w₁ j,
          ∑ j : Fin k, (starRingEnd ℂ (w₁ j) * w₂ j).im) :=
  bracket_ofSpace (τ₁, w₁, σ₁) (τ₂, w₂, σ₂)

/-- Coordinate extraction for the Lie bracket under `(ofSpace k lam).symm`. -/
theorem ofSpace_symm_bracket
    (X Y : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    (ofSpace k lam).symm ⁅X, Y⁆ =
      (0,
        fun j ↦ Complex.I * ↑(((ofSpace k lam).symm X).1 * lam j) * ((ofSpace k lam).symm Y).2.1 j -
          Complex.I * ↑(((ofSpace k lam).symm Y).1 * lam j) * ((ofSpace k lam).symm X).2.1 j,
        ∑ j : Fin k, (starRingEnd ℂ (((ofSpace k lam).symm X).2.1 j) *
            ((ofSpace k lam).symm Y).2.1 j).im) := by
  conv_lhs => rw [← (ofSpace k lam).apply_symm_apply X, ← (ofSpace k lam).apply_symm_apply Y,
    bracket_ofSpace]
  rfl

/-- The third derived ideal of `GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k)
(GeneralOscillatorGroup k lam)` vanishes: step `1` kills `time`, step `2` kills `complex`, and
step `3` is `⊥`. -/
theorem derivedSeries_three_eq_bot (k : ℕ) (lam : Fin k → ℝ) :
    LieAlgebra.derivedSeries ℝ
      (GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) 3 = ⊥ := by
  let L := GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)
  let e := (ofSpace k lam).symm
  let S₁ : Submodule ℝ L := LinearMap.ker ((timeProjCLM k).toLinearMap.comp e.toLinearMap)
  have hD₁ : (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ S₁ := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro z ⟨x, y, rfl⟩; change ((ofSpace k lam).symm ⁅x, y⁆).1 = 0; rw [ofSpace_symm_bracket]
  let zMap : L →ₗ[ℝ] ℝ × (Fin k → ℂ) :=
    ((timeProjCLM k).toLinearMap.comp e.toLinearMap).prod
      ((ContinuousLinearMap.fst ℝ (Fin k → ℂ) ℝ).toLinearMap.comp
        ((ContinuousLinearMap.snd ℝ ℝ ((Fin k → ℂ) × ℝ)).toLinearMap.comp e.toLinearMap))
  have hD₂ : (LieAlgebra.derivedSeries ℝ L (1 + 1) : Submodule ℝ L) ≤ LinearMap.ker zMap := by
    simp only [LieAlgebra.derivedSeriesOfIdeal_succ, LieIdeal.toLieSubalgebra_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx1 : (e x).1 = 0 := hD₁ hx
    have hy1 : (e y).1 = 0 := hD₁ hy
    change ((e ⁅x, y⁆).1, (e ⁅x, y⁆).2.1) = 0; rw [ofSpace_symm_bracket]
    exact Prod.ext rfl (funext fun _ ↦ by simp [e, hx1, hy1])
  have hD₃ : (LieAlgebra.derivedSeries ℝ L (2 + 1) : Submodule ℝ L) ≤ ⊥ := by
    simp only [LieAlgebra.derivedSeriesOfIdeal_succ, LieIdeal.toLieSubalgebra_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hxt : (e x).1 = 0 := congrArg Prod.fst (hD₂ hx)
    have hxz : (e x).2.1 = 0 := congrArg Prod.snd (hD₂ hx)
    have hyt : (e y).1 = 0 := congrArg Prod.fst (hD₂ hy)
    have hyz : (e y).2.1 = 0 := congrArg Prod.snd (hD₂ hy)
    rw [SetLike.mem_coe, Submodule.mem_bot]
    apply e.injective; rw [map_zero]; change (ofSpace k lam).symm ⁅x, y⁆ = 0
    rw [ofSpace_symm_bracket]
    exact Prod.ext rfl (Prod.ext (funext fun _ ↦ by simp [e, hxt, hyt]) (by simp [e, hxz, hyz]))
  exact eq_bot_iff.mpr fun x hx ↦ hD₃ hx

/-- `GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)` is a solvable real Lie
algebra for every `k` and `lam`. -/
instance instLieAlgebraIsSolvable :
    LieAlgebra.IsSolvable
      (GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :=
  LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_three_eq_bot k lam)

end LieAlgebraStructure

end GeneralOscillatorGroup

/-! ### 4. `Ad`-invariant Lorentzian bilinear form on the oscillator Lie algebra -/

section BilinForm

variable {k : ℕ}

private theorem re_ofReal_mul (r : ℝ) (z : ℂ) : (↑r * z).re = r * z.re := by simp [Complex.mul_re]

private theorem re_mul_ofReal_mul (a b : ℂ) (r : ℝ) : (a * (↑r * b)).re = r * (a * b).re := by
  rw [mul_left_comm, re_ofReal_mul]

/-- Symmetric continuous bilinear form on `OscillatorSpace k` given by
`b((τ₁, w₁, σ₁), (τ₂, w₂, σ₂)) = (∑ j, Re(conj(w₁ j) * w₂ j) / lam j) + τ₁ * σ₂ + σ₁ * τ₂`. -/
def oscillatorBilinForm (lam : Fin k → ℝ) :
    OscillatorSpace k →L[ℝ] OscillatorSpace k →L[ℝ] ℝ :=
  let e : LinearMap.BilinForm ℝ (OscillatorSpace k) ≃ₗ[ℝ]
      (OscillatorSpace k →L[ℝ] OscillatorSpace k →L[ℝ] ℝ) :=
    ((LinearEquiv.refl ℝ (OscillatorSpace k)).arrowCongr
      (LinearMap.toContinuousLinearMap :
        (OscillatorSpace k →ₗ[ℝ] ℝ) ≃ₗ[ℝ] OscillatorSpace k →L[ℝ] ℝ)).trans
      LinearMap.toContinuousLinearMap
  e <| LinearMap.mk₂ ℝ
    (fun v₁ v₂ ↦
      (∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).re / lam j) +
        v₁.1 * v₂.2.2 + v₁.2.2 * v₂.1)
    (fun u v w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Complex.add_re,
        add_div, Finset.sum_add_distrib]; ring)
    (fun r v w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul,
        Complex.conj_ofReal, smul_eq_mul, mul_assoc, re_ofReal_mul, mul_div_assoc,
        ← Finset.mul_sum]; ring)
    (fun v u w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re, add_div,
        Finset.sum_add_distrib]; ring)
    (fun r v w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        re_mul_ofReal_mul, mul_div_assoc, ← Finset.mul_sum]; ring)

theorem oscillatorBilinForm_def (lam : Fin k → ℝ) (v₁ v₂ : OscillatorSpace k) :
    oscillatorBilinForm lam v₁ v₂ =
      (∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).re / lam j) +
        v₁.1 * v₂.2.2 + v₁.2.2 * v₂.1 := rfl

@[simp, grind =] theorem oscillatorBilinForm_apply (lam : Fin k → ℝ) (v₁ v₂ : OscillatorSpace k) :
    oscillatorBilinForm lam v₁ v₂ =
      (∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).re / lam j) +
        v₁.1 * v₂.2.2 + v₁.2.2 * v₂.1 := rfl

/-- `oscillatorBilinForm lam` is symmetric for every frequency vector `lam`. -/
theorem isSymm_oscillatorBilinForm (lam : Fin k → ℝ) :
    (oscillatorBilinForm lam).toBilinForm.IsSymm :=
  ⟨fun v₁ v₂ ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, oscillatorBilinForm_apply]
    have hsum : (∑ j : Fin k, (starRingEnd ℂ (v₁.2.1 j) * v₂.2.1 j).re / lam j) =
        ∑ j : Fin k, (starRingEnd ℂ (v₂.2.1 j) * v₁.2.1 j).re / lam j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hsum]
    ring⟩

/-- When `∀ j, 0 < lam j`, `oscillatorBilinForm lam` is nondegenerate on `OscillatorSpace k`. -/
theorem nondegenerate_oscillatorBilinForm {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    (oscillatorBilinForm lam).toBilinForm.Nondegenerate := by
  have hleft : (oscillatorBilinForm lam).toBilinForm.SeparatingLeft := fun v hv ↦ by
    have ht : v.1 = 0 := by
      simpa [oscillatorBilinForm_apply] using hv (0, 0, 1)
    have hs : v.2.2 = 0 := by
      simpa [oscillatorBilinForm_apply] using hv (1, 0, 0)
    have hw : v.2.1 = 0 := by
      funext j
      have hre : (v.2.1 j).re = 0 := by
        have h1 := hv (0, Pi.single j 1, 0)
        simp only [ContinuousLinearMap.toBilinForm_apply, oscillatorBilinForm_apply, mul_zero,
          add_zero] at h1
        rw [Finset.sum_eq_single j] at h1
        · simp only [Pi.single_eq_same, mul_one, Complex.conj_re,
            div_eq_zero_iff, (hlam j).ne', or_false] at h1
          exact h1
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · intro hmem
          exact (hmem (Finset.mem_univ j)).elim
      have him : (v.2.1 j).im = 0 := by
        have h2 := hv (0, Pi.single j Complex.I, 0)
        simp only [ContinuousLinearMap.toBilinForm_apply, oscillatorBilinForm_apply, mul_zero,
          add_zero] at h2
        rw [Finset.sum_eq_single j] at h2
        · simp only [Pi.single_eq_same, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_neg, zero_sub,
            div_eq_zero_iff, (hlam j).ne', or_false] at h2
          exact h2
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · intro hmem
          exact (hmem (Finset.mem_univ j)).elim
      exact Complex.ext hre him
    exact Prod.ext ht (Prod.ext hw hs)
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (isSymm_oscillatorBilinForm lam).eq v w ▸ hv w⟩

/-- Continuous bilinear form on the tangent Lie algebra
`GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)` transported from
`oscillatorBilinForm lam` via `GeneralOscillatorGroup.ofSpace`. -/
def oscillatorLieBilinForm (lam : Fin k → ℝ) :
    GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam) →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam) →L[ℝ] ℝ :=
  (GeneralOscillatorGroup.ofSpace k lam).arrowCongr
    ((GeneralOscillatorGroup.ofSpace k lam).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (oscillatorBilinForm lam)

theorem oscillatorLieBilinForm_def (lam : Fin k → ℝ) :
    oscillatorLieBilinForm lam =
      (GeneralOscillatorGroup.ofSpace k lam).arrowCongr
        ((GeneralOscillatorGroup.ofSpace k lam).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
        (oscillatorBilinForm lam) :=
  rfl

@[simp, grind =]
theorem oscillatorLieBilinForm_apply (lam : Fin k → ℝ)
    (X Y : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    oscillatorLieBilinForm lam X Y =
      oscillatorBilinForm lam
        ((GeneralOscillatorGroup.ofSpace k lam).symm X)
        ((GeneralOscillatorGroup.ofSpace k lam).symm Y) :=
  rfl

@[simp]
theorem oscillatorLieBilinForm_ofSpace (lam : Fin k → ℝ) (v₁ v₂ : OscillatorSpace k) :
    oscillatorLieBilinForm lam
        (GeneralOscillatorGroup.ofSpace k lam v₁)
        (GeneralOscillatorGroup.ofSpace k lam v₂) =
      oscillatorBilinForm lam v₁ v₂ :=
  rfl

/-- `oscillatorLieBilinForm lam` is symmetric for every `lam`. -/
theorem isSymm_oscillatorLieBilinForm (lam : Fin k → ℝ) :
    (oscillatorLieBilinForm lam).toBilinForm.IsSymm :=
  ⟨fun _ _ ↦ (isSymm_oscillatorBilinForm lam).eq _ _⟩

/-- `oscillatorLieBilinForm lam` is nondegenerate whenever `∀ j, 0 < lam j`. -/
theorem nondegenerate_oscillatorLieBilinForm {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    (oscillatorLieBilinForm lam).toBilinForm.Nondegenerate := by
  have hcongr : (oscillatorLieBilinForm lam).toBilinForm =
      LinearMap.BilinForm.congr (GeneralOscillatorGroup.ofSpace k lam).toLinearEquiv
        (oscillatorBilinForm lam).toBilinForm :=
    LinearMap.BilinForm.ext fun _ _ ↦ rfl
  rw [hcongr]
  exact (nondegenerate_oscillatorBilinForm hlam).congr
    (GeneralOscillatorGroup.ofSpace k lam).toLinearEquiv

/-- Infinitesimal `ad`-invariance (`b ⁅X, Y⁆ Z + b Y ⁅X, Z⁆ = 0`) of `oscillatorLieBilinForm lam`
for positive frequencies `hlam : ∀ j, 0 < lam j`. -/
theorem oscillatorLieBilinForm_lie_add {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (X Y Z : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    oscillatorLieBilinForm lam ⁅X, Y⁆ Z + oscillatorLieBilinForm lam Y ⁅X, Z⁆ = 0 := by
  set x := (GeneralOscillatorGroup.ofSpace k lam).symm X
  set y := (GeneralOscillatorGroup.ofSpace k lam).symm Y
  set z := (GeneralOscillatorGroup.ofSpace k lam).symm Z
  simp only [oscillatorLieBilinForm_apply, GeneralOscillatorGroup.ofSpace_symm_bracket,
    oscillatorBilinForm_apply, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : lam j ≠ 0 := (hlam j).ne'
  have hre1 :
      (starRingEnd ℂ (Complex.I * ↑(x.1 * lam j) * y.2.1 j -
          Complex.I * ↑(y.1 * lam j) * x.2.1 j) * z.2.1 j).re =
        (x.1 * (starRingEnd ℂ (y.2.1 j) * z.2.1 j).im -
          y.1 * (starRingEnd ℂ (x.2.1 j) * z.2.1 j).im) * lam j := by
    push_cast
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hre2 :
      (starRingEnd ℂ (y.2.1 j) * (Complex.I * ↑(x.1 * lam j) * z.2.1 j -
          Complex.I * ↑(z.1 * lam j) * x.2.1 j)).re =
        (-x.1 * (starRingEnd ℂ (y.2.1 j) * z.2.1 j).im -
          z.1 * (starRingEnd ℂ (x.2.1 j) * y.2.1 j).im) * lam j := by
    push_cast
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre1, hre2, mul_div_cancel_right₀ _ hj, mul_div_cancel_right₀ _ hj]
  ring

/-- `oscillatorLieBilinForm lam` satisfies `LinearMap.BilinForm.lieInvariant` whenever
`∀ j, 0 < lam j`. -/
theorem lieInvariant_oscillatorLieBilinForm {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    (oscillatorLieBilinForm lam).toBilinForm.lieInvariant
      (GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :=
  fun X Y Z ↦ eq_neg_of_add_eq_zero_left (oscillatorLieBilinForm_lie_add hlam X Y Z)

/-- Group `Ad`-invariance of `oscillatorLieBilinForm lam` on connected
`GeneralOscillatorGroup k lam` for positive frequencies `hlam : ∀ j, 0 < lam j`. -/
theorem adjoint_invariant_oscillatorLieBilinForm {lam : Fin k → ℝ}
    (hlam : ∀ j : Fin k, 0 < lam j) (a : GeneralOscillatorGroup k lam)
    (Y Z : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    oscillatorLieBilinForm lam
        (TauCeti.Lie.adjointContinuousLinearMap a Y)
        (TauCeti.Lie.adjointContinuousLinearMap a Z) =
      oscillatorLieBilinForm lam Y Z :=
  TauCeti.Lie.adjoint_invariant_of_lieInvariant (lieInvariant_oscillatorLieBilinForm hlam) a Y Z

end BilinForm

/-! ### 5. Bi-invariant smooth Lorentzian metric, signature `(2k + 1, 1)`, and 4D witnesses -/

section OscillatorMetric

open QuadraticForm

variable {k : ℕ}

/-- Smooth bi-invariant Lorentzian metric on `GeneralOscillatorGroup k lam` determined by
`oscillatorLieBilinForm lam` for positive frequencies `hlam : ∀ j, 0 < lam j`. -/
def oscillatorMetric {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, OscillatorSpace k)) (M := GeneralOscillatorGroup k lam) :=
  leftInvariantNondegenerateMetric (oscillatorLieBilinForm lam)
    (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam)

theorem oscillatorMetric_def {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    oscillatorMetric hlam =
      leftInvariantNondegenerateMetric (oscillatorLieBilinForm lam)
        (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam) :=
  rfl

@[simp low]
theorem oscillatorMetric_apply {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (x : GeneralOscillatorGroup k lam)
    (u v : TangentSpace 𝓘(ℝ, OscillatorSpace k) x) :
    oscillatorMetric hlam x u v =
      oscillatorLieBilinForm lam
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (x⁻¹ * ·) x u)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (x⁻¹ * ·) x v) :=
  leftInvariantNondegenerateMetric_apply (oscillatorLieBilinForm lam)
    (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam) x u v

@[simp]
theorem oscillatorMetric_one {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    oscillatorMetric hlam (1 : GeneralOscillatorGroup k lam) = oscillatorLieBilinForm lam :=
  leftInvariantNondegenerateMetric_one (oscillatorLieBilinForm lam)
    (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam)

@[simp, grind =]
theorem oscillatorMetric_mulInvariantVectorField {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (x : GeneralOscillatorGroup k lam)
    (X Y : GroupLieAlgebra 𝓘(ℝ, OscillatorSpace k) (GeneralOscillatorGroup k lam)) :
    oscillatorMetric hlam x (mulInvariantVectorField X x) (mulInvariantVectorField Y x) =
      oscillatorLieBilinForm lam X Y :=
  leftInvariantNondegenerateMetric_mulInvariantVectorField (oscillatorLieBilinForm lam)
    (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam) x X Y

/-- Left translations `(a * ·)` are isometries of `oscillatorMetric hlam`. -/
theorem oscillatorMetric_mfderiv_mul_left {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (a x : GeneralOscillatorGroup k lam)
    (u v : TangentSpace 𝓘(ℝ, OscillatorSpace k) x) :
    oscillatorMetric hlam (a * x)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (a * ·) x u)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (a * ·) x v) =
      oscillatorMetric hlam x u v :=
  leftInvariantNondegenerateMetric_mfderiv_mul_left (oscillatorLieBilinForm lam)
    (isSymm_oscillatorLieBilinForm lam) (nondegenerate_oscillatorLieBilinForm hlam) a x u v

/-- Right translations `(· * a)` are also isometries of `oscillatorMetric hlam`
(bi-invariance). -/
theorem oscillatorMetric_mfderiv_mul_right {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (a x : GeneralOscillatorGroup k lam)
    (u v : TangentSpace 𝓘(ℝ, OscillatorSpace k) x) :
    oscillatorMetric hlam (x * a)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (· * a) x u)
        (mfderiv 𝓘(ℝ, OscillatorSpace k) 𝓘(ℝ, OscillatorSpace k) (· * a) x v) =
      oscillatorMetric hlam x u v := by
  have : LieGroup 𝓘(ℝ, OscillatorSpace k) 1 (GeneralOscillatorGroup k lam) :=
    LieGroup.of_le (m := 1) (n := ω) (by simp)
  obtain ⟨Y, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨Z, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  rw [TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
    TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
    oscillatorMetric_mulInvariantVectorField, oscillatorMetric_mulInvariantVectorField,
    adjoint_invariant_oscillatorLieBilinForm hlam a⁻¹ Y Z]

private def posSplitBilin (lam : Fin k → ℝ) : LinearMap.BilinForm ℝ ((Fin k → ℂ) × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (∑ j : Fin k, (starRingEnd ℂ (p.1 j) * q.1 j).re / lam j) + p.2 * q.2)
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Complex.add_re,
        add_div, Finset.sum_add_distrib]; ring)
    (fun r p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul,
        Complex.conj_ofReal, smul_eq_mul, mul_assoc, re_ofReal_mul, mul_div_assoc,
        ← Finset.mul_sum]; ring)
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re, add_div,
        Finset.sum_add_distrib]; ring)
    (fun r p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        re_mul_ofReal_mul, mul_div_assoc, ← Finset.mul_sum]; ring)

private theorem posSplit_posDef {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    (posSplitBilin lam).toQuadraticMap.PosDef := by
  intro p hp
  change 0 < (∑ j : Fin k, (starRingEnd ℂ (p.1 j) * p.1 j).re / lam j) + p.2 * p.2
  have hterm_nn : ∀ j : Fin k, 0 ≤ (starRingEnd ℂ (p.1 j) * p.1 j).re / lam j := fun j ↦ by
    have hnum : 0 ≤ (starRingEnd ℂ (p.1 j) * p.1 j).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      linarith [mul_self_nonneg (p.1 j).re, mul_self_nonneg (p.1 j).im]
    exact div_nonneg hnum (hlam j).le
  by_cases hp2 : p.2 = 0
  · have hp1 : p.1 ≠ 0 := fun h1 ↦ hp (Prod.ext h1 hp2)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp1
    rw [Pi.zero_apply] at hj₀
    have hpos0 : 0 < (starRingEnd ℂ (p.1 j₀) * p.1 j₀).re / lam j₀ := by
      have hnum : 0 < (starRingEnd ℂ (p.1 j₀) * p.1 j₀).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        by_contra hle; push Not at hle
        have hr := mul_self_nonneg (p.1 j₀).re
        have hi := mul_self_nonneg (p.1 j₀).im
        exact hj₀ (Complex.ext (by rw [Complex.zero_re]; nlinarith)
          (by rw [Complex.zero_im]; nlinarith))
      exact div_pos hnum (hlam j₀)
    have hsum_pos := Finset.sum_pos' (fun j _ ↦ hterm_nn j) ⟨j₀, Finset.mem_univ j₀, hpos0⟩
    linarith [mul_self_nonneg p.2]
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
      (mul_self_pos.mpr hp2)

private theorem sigPos_sigNeg_oscillatorBilinForm {lam : Fin k → ℝ}
    (hlam : ∀ j : Fin k, 0 < lam j) :
    sigPos (oscillatorBilinForm lam).toBilinForm.toQuadraticMap = 2 * k + 1 ∧
      sigNeg (oscillatorBilinForm lam).toBilinForm.toQuadraticMap = 1 := by
  let Qp := (posSplitBilin lam).toQuadraticMap
  let Q1 : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  obtain ⟨hnegp, hradp⟩ :=
    (posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qp).mp (posSplit_posDef hlam)
  have hdimp : Module.finrank ℝ ((Fin k → ℂ) × ℝ) = 2 * k + 1 := by
    have h := finrank_oscillatorSpace k
    change Module.finrank ℝ (ℝ × ((Fin k → ℂ) × ℝ)) = 2 * k + 2 at h
    rw [Module.finrank_prod (R := ℝ) (M := ℝ) (M' := (Fin k → ℂ) × ℝ), Module.finrank_self] at h
    omega
  have hsump := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Qp)
  rw [hnegp, hradp, finrank_bot, hdimp] at hsump
  have hposp : sigPos Qp = 2 * k + 1 := by omega
  have hsq_pd : Q1.PosDef := fun r hr ↦ mul_self_pos.mpr hr
  obtain ⟨hneg1, hrad1⟩ := (posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q1).mp hsq_pd
  have hsum1 := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q1)
  rw [hneg1, hrad1, finrank_bot, Module.finrank_self] at hsum1
  have hpos1 : sigPos Q1 = 1 := by omega
  let φ : OscillatorSpace k ≃ₗ[ℝ] ((Fin k → ℂ) × ℝ) × ℝ :=
    { toFun := fun x ↦ ((x.2.1, x.1 + (1 / 2 : ℝ) * x.2.2), x.1 - (1 / 2 : ℝ) * x.2.2)
      invFun := fun y ↦ ((1 / 2 : ℝ) * (y.1.2 + y.2), y.1.1, y.1.2 - y.2)
      left_inv := fun x ↦ by refine Prod.ext ?_ (Prod.ext rfl ?_) <;> ring
      right_inv := fun y ↦ by refine Prod.ext (Prod.ext rfl ?_) ?_ <;> ring
      map_add' := fun x y ↦ by refine Prod.ext (Prod.ext rfl ?_) ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r x ↦ by refine Prod.ext (Prod.ext rfl ?_) ?_ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring }
  let iso : (oscillatorBilinForm lam).toBilinForm.toQuadraticMap.IsometryEquiv
      (Qp.prod (-Q1)) :=
    { toLinearEquiv := φ
      map_app' := fun x ↦ by
        change ((∑ j : Fin k, (starRingEnd ℂ (x.2.1 j) * x.2.1 j).re / lam j) +
            (x.1 + (1 / 2 : ℝ) * x.2.2) * (x.1 + (1 / 2 : ℝ) * x.2.2)) +
          -((x.1 - (1 / 2 : ℝ) * x.2.2) * (x.1 - (1 / 2 : ℝ) * x.2.2)) =
          (∑ j : Fin k, (starRingEnd ℂ (x.2.1 j) * x.2.1 j).re / lam j) +
            x.1 * x.2.2 + x.2.2 * x.1
        ring }
  exact ⟨by rw [QuadraticMap.Equivalent.sigPos_eq ⟨iso⟩, QuadraticForm.sigPos_prod, sigPos_neg,
              hposp, hneg1, add_zero],
    by rw [QuadraticMap.Equivalent.sigNeg_eq ⟨iso⟩, QuadraticForm.sigNeg_prod, sigNeg_neg,
          hnegp, hpos1, zero_add]⟩

/-- `oscillatorMetric hlam` is a smooth Lorentzian metric of spatial dimension `2 * k + 1`, i.e.
signature `(2 * k + 1, 1)` at every point of `GeneralOscillatorGroup k lam`. -/
theorem isLorentzianMetric_oscillatorMetric {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j) :
    IsLorentzianMetric (2 * k + 1) (oscillatorMetric hlam) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (1 : GeneralOscillatorGroup k lam)) ?_
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_oscillatorBilinForm hlam
  let e : (oscillatorMetric hlam (1 : GeneralOscillatorGroup k lam)).toBilinForm.toQuadraticMap
      |>.IsometryEquiv (oscillatorBilinForm lam).toBilinForm.toQuadraticMap :=
    { toLinearEquiv := (GeneralOscillatorGroup.ofSpace k lam).symm.toLinearEquiv
      map_app' := fun X ↦ by
        change oscillatorBilinForm lam ((GeneralOscillatorGroup.ofSpace k lam).symm X)
            ((GeneralOscillatorGroup.ofSpace k lam).symm X) =
          oscillatorMetric hlam (1 : GeneralOscillatorGroup k lam) X X
        rw [oscillatorMetric_one, oscillatorLieBilinForm_apply] }
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
          hpos])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
          hneg])

/-- At every point `x` of `GeneralOscillatorGroup k lam`, `oscillatorMetric hlam` has inertia
signature `(2 * k + 1, 1)`. -/
@[simp, grind =]
theorem signature_oscillatorMetric {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (x : GeneralOscillatorGroup k lam) :
    (oscillatorMetric hlam).signature x = (2 * k + 1, 1) :=
  (isLorentzianMetric_iff (2 * k + 1) (oscillatorMetric hlam)).mp
    (isLorentzianMetric_oscillatorMetric hlam) x

/-- Canonical unit timelike vector `(1, 0, -1/2)` in `OscillatorSpace k` (`b v v = -1 < 0`). -/
def oscillatorTimelikeVec (k : ℕ) : OscillatorSpace k := (1, 0, -(1 / 2 : ℝ))

theorem oscillatorTimelikeVec_def (k : ℕ) : oscillatorTimelikeVec k = (1, 0, -(1 / 2 : ℝ)) := rfl

@[grind =]
theorem oscillatorBilinForm_timelikeVec (lam : Fin k → ℝ) :
    oscillatorBilinForm lam (oscillatorTimelikeVec k) (oscillatorTimelikeVec k) = -1 := by
  simp only [oscillatorBilinForm_apply, oscillatorTimelikeVec, Pi.zero_apply, map_zero, zero_mul,
    Complex.zero_re, zero_div, Finset.sum_const_zero, zero_add]
  ring

/-- The left-invariant vector field generated by `oscillatorTimelikeVec k = (1, 0, -1/2)` is
everywhere timelike (`g x v v = -1 < 0`). -/
theorem isTimelikeVector_oscillatorTimelikeVec {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (x : GeneralOscillatorGroup k lam) :
    IsTimelikeVector (oscillatorMetric hlam) x
      (mulInvariantVectorField
        (GeneralOscillatorGroup.ofSpace k lam (oscillatorTimelikeVec k)) x) := by
  rw [isTimelikeVector_iff, oscillatorMetric_mulInvariantVectorField,
    oscillatorLieBilinForm_ofSpace, oscillatorBilinForm_timelikeVec]
  norm_num

/-- Canonical Heisenberg basis vector `(0, Pi.single j₀ 1, 0)` in `OscillatorSpace k`. -/
def oscillatorSpacelikeVec (j₀ : Fin k) : OscillatorSpace k := (0, Pi.single j₀ 1, 0)

theorem oscillatorSpacelikeVec_def (j₀ : Fin k) :
    oscillatorSpacelikeVec j₀ = (0, Pi.single j₀ 1, 0) := rfl

@[grind =]
theorem oscillatorBilinForm_spacelikeVec (lam : Fin k → ℝ) (j₀ : Fin k) :
    oscillatorBilinForm lam (oscillatorSpacelikeVec j₀) (oscillatorSpacelikeVec j₀) =
      (lam j₀)⁻¹ := by
  simp only [oscillatorBilinForm_apply, oscillatorSpacelikeVec, mul_zero, add_zero]
  rw [Finset.sum_eq_single j₀]
  · simp [one_div]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim

/-- For any mode `j₀ : Fin k`, the left-invariant Heisenberg vector field generated by
`oscillatorSpacelikeVec j₀ = (0, Pi.single j₀ 1, 0)` is everywhere spacelike
(`g x v v = (lam j₀)⁻¹ > 0`). -/
theorem isSpacelikeVector_oscillatorSpacelikeVec {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (j₀ : Fin k) (x : GeneralOscillatorGroup k lam) :
    IsSpacelikeVector (oscillatorMetric hlam) x
      (mulInvariantVectorField
        (GeneralOscillatorGroup.ofSpace k lam (oscillatorSpacelikeVec j₀)) x) := by
  rw [isSpacelikeVector_iff, oscillatorMetric_mulInvariantVectorField,
    oscillatorLieBilinForm_ofSpace, oscillatorBilinForm_spacelikeVec]
  exact inv_pos.mpr (hlam j₀)

/-- Canonical central generator `(0, 0, 1)` in `OscillatorSpace k` (`b v v = 0`, `v ≠ 0`). -/
def oscillatorCentralVec (k : ℕ) : OscillatorSpace k := (0, 0, 1)

theorem oscillatorCentralVec_def (k : ℕ) : oscillatorCentralVec k = (0, 0, 1) := rfl

@[grind =]
theorem oscillatorBilinForm_centralVec (lam : Fin k → ℝ) :
    oscillatorBilinForm lam (oscillatorCentralVec k) (oscillatorCentralVec k) = 0 := by
  simp [oscillatorBilinForm_apply, oscillatorCentralVec]

/-- The central left-invariant vector field generated by `oscillatorCentralVec k = (0, 0, 1)` is
everywhere lightlike (`g x v v = 0` and `v ≠ 0`). -/
theorem isLightlikeVector_oscillatorCentralVec {lam : Fin k → ℝ} (hlam : ∀ j : Fin k, 0 < lam j)
    (x : GeneralOscillatorGroup k lam) :
    IsLightlikeVector (oscillatorMetric hlam) x
      (mulInvariantVectorField
        (GeneralOscillatorGroup.ofSpace k lam (oscillatorCentralVec k)) x) := by
  rw [isLightlikeVector_iff, oscillatorMetric_mulInvariantVectorField,
    oscillatorLieBilinForm_ofSpace, oscillatorBilinForm_centralVec]
  refine ⟨rfl, fun h0 ↦ ?_⟩
  have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, OscillatorSpace k) x) h0
  rw [map_zero, GeneralOscillatorGroup.tangentSpaceCastModel_mulInvariantVectorField,
    GeneralOscillatorGroup.tangentSpaceCastModel_ofSpace,
    GeneralOscillatorGroup.mulLeftLinearPart_apply] at h1
  have h2 := congrArg (fun v : OscillatorSpace k ↦ v.2.2) h1
  simp [oscillatorCentralVec] at h2

/-- Standard `4`-dimensional Lorentzian oscillator group $\mathrm{Osc}_1(1)$. -/
abbrev OscillatorGroup4D : Type := GeneralOscillatorGroup 1 (fun _ ↦ 1)

/-- **Positive 4D witness**: `OscillatorGroup4D = GeneralOscillatorGroup 1 (fun _ ↦ 1)` is a
nontrivial, non-abelian, simply connected `4`-dimensional solvable Lie group carrying a
bi-invariant smooth Lorentzian metric of signature `(3, 1)`. -/
theorem oscillatorGroup4D_witness :
    let hlam : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
    Module.finrank ℝ (OscillatorSpace 1) = 4 ∧
      IsLorentzianMetric 3 (oscillatorMetric hlam) ∧
      (∃ p q : OscillatorGroup4D, p * q ≠ q * p) := by
  intro hlam
  refine ⟨by rw [finrank_oscillatorSpace], isLorentzianMetric_oscillatorMetric hlam, ?_⟩
  refine ⟨GeneralOscillatorGroup.mk 0 (fun _ ↦ 1) 0,
    GeneralOscillatorGroup.mk 0 (fun _ ↦ Complex.I) 0, fun h ↦ ?_⟩
  have hc := congrArg GeneralOscillatorGroup.central h
  simp only [GeneralOscillatorGroup.central_mul, GeneralOscillatorGroup.central_mk,
    GeneralOscillatorGroup.complex_mk, GeneralOscillatorGroup.time_mk, zero_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, map_one, zero_add,
    Fin.sum_univ_one, Complex.I_im] at hc
  norm_num at hc

/-- **Negative 4D witness**: when the frequency vanishes (`lam = 0`), `oscillatorBilinForm` fails
both nondegeneracy and Lie `ad`-invariance on `OscillatorSpace 1`, showing positivity/nonvanishing
of `lam` is genuinely required. -/
theorem not_nondegenerate_and_not_lieInvariant_oscillator_zero :
    let lam0 : Fin 1 → ℝ := fun _ ↦ 0
    ¬ (oscillatorBilinForm lam0).toBilinForm.Nondegenerate ∧
      ¬ (oscillatorLieBilinForm lam0).toBilinForm.lieInvariant
          (GroupLieAlgebra 𝓘(ℝ, OscillatorSpace 1) (GeneralOscillatorGroup 1 lam0)) := by
  intro lam0
  refine ⟨fun hnd ↦ ?_, fun hinv ↦ ?_⟩
  · have hv0 : (0, fun _ : Fin 1 ↦ (1 : ℂ), (0 : ℝ)) = (0 : OscillatorSpace 1) :=
      hnd.1 _ fun w ↦ by simp [oscillatorBilinForm_apply, lam0]
    exact one_ne_zero (congrArg (fun v : OscillatorSpace 1 ↦ v.2.1 0) hv0)
  · have h := hinv (GeneralOscillatorGroup.ofSpace 1 lam0 (0, fun _ ↦ 1, 0))
      (GeneralOscillatorGroup.ofSpace 1 lam0 (0, fun _ ↦ Complex.I, 0))
      (GeneralOscillatorGroup.ofSpace 1 lam0 (1, 0, 0))
    change oscillatorLieBilinForm lam0 _ _ = -oscillatorLieBilinForm lam0 _ _ at h
    rw [GeneralOscillatorGroup.bracket_mk, GeneralOscillatorGroup.bracket_mk,
      oscillatorLieBilinForm_ofSpace, oscillatorLieBilinForm_ofSpace] at h
    simp [oscillatorBilinForm_apply, lam0] at h

end OscillatorMetric

end TauCeti.Manifold

end
