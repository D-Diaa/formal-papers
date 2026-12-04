/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# The complex Hermitian theta bundle over an even-dimensional flat torus

This module constructs the smooth complex Hermitian vector bundle
`PaperLib.TorusDirac.ThetaFiber m α` of rank `|α|` twisted by the degree-1 Heisenberg/theta line
bundle over the `2m`-dimensional unit flat torus `UnitAddTorus (Fin (2 * m))`, proves the
bijection between smooth sections
`Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯` and smooth equivariant functions
`(Fin (2 * m) → ℝ) → EuclideanSpace ℂ α`, and constructs the unitary constant-curvature
connection `∇^E` with curvature
`F^E(u, v) = -2πi ∑_{j < m} (u_{2j} v_{2j+1} - u_{2j+1} v_{2j})`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.TorusDirac.torusModel`: smooth manifold model
  `ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)`.
* `PaperLib.TorusDirac.ofPi`, `PaperLib.TorusDirac.localLift`: universal covering map and smooth
  local inverses.
* `PaperLib.TorusDirac.thetaPhase`, `PaperLib.TorusDirac.thetaCocycle`: Heisenberg/theta
  automorphy factor.
* `PaperLib.TorusDirac.ThetaFiber`, `PaperLib.TorusDirac.thetaInnerC`,
  `PaperLib.TorusDirac.thetaInnerR`, `PaperLib.TorusDirac.thetaNormSq`: fibers and Hermitian
  metric of the theta bundle.
* `PaperLib.TorusDirac.thetaVectorPrebundle`: smooth vector prebundle giving
  `ContMDiffVectorBundle ∞`.
* `PaperLib.TorusDirac.liftSection`, `PaperLib.TorusDirac.sectionOfEquivariant`: smooth section
  lifting bijection.
* `PaperLib.TorusDirac.thetaConnForm`, `PaperLib.TorusDirac.thetaCurvForm`,
  `PaperLib.TorusDirac.thetaCovDeriv`: unitary constant-curvature connection and its curvature
  2-form.

## References

* D. Mumford, *Tata Lectures on Theta I*, Progr. Math., vol. 28, Birkhäuser, 1983.
-/

public section

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace PaperLib.TorusDirac

/-! ### Section 1: Torus covering helpers -/

/-- The smooth manifold model on `UnitAddTorus (Fin n)`. -/
abbrev torusModel (n : ℕ) := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)

/-- The universal covering map `(Fin n → ℝ) → UnitAddTorus (Fin n)`. -/
def ofPi (n : ℕ) (v : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i ↦ (v i : UnitAddCircle)

theorem ofPi_def (n : ℕ) : ofPi n = fun v i ↦ (v i : UnitAddCircle) := (rfl)

@[simp] theorem ofPi_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ofPi n v i = (v i : UnitAddCircle) := (rfl)

@[simp] theorem ofPi_zero (n : ℕ) : ofPi n 0 = 0 := by ext i; simp [ofPi_apply]

@[simp] theorem ofPi_add (n : ℕ) (v w : Fin n → ℝ) : ofPi n (v + w) = ofPi n v + ofPi n w := by
  ext i; simp [ofPi_apply, QuotientAddGroup.mk_add]

@[simp] theorem ofPi_sub (n : ℕ) (v w : Fin n → ℝ) : ofPi n (v - w) = ofPi n v - ofPi n w := by
  ext i; simp [ofPi_apply, QuotientAddGroup.mk_sub]

@[simp] theorem ofPi_intCast (n : ℕ) (k : Fin n → ℤ) : ofPi n (fun i ↦ (k i : ℝ)) = 0 := by
  ext i
  simp only [ofPi_apply, Pi.zero_apply]
  change QuotientAddGroup.mk (k i : ℝ) = (0 : AddCircle (1 : ℝ))
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨k i, by simp⟩

theorem ofPi_add_intCast (n : ℕ) (v : Fin n → ℝ) (k : Fin n → ℤ) :
    ofPi n (v + fun i ↦ (k i : ℝ)) = ofPi n v := by
  rw [ofPi_add, ofPi_intCast, add_zero]

/-- Two points in `ℝⁿ` project to the same point on the unit torus iff they differ by an
integer lattice vector. -/
theorem ofPi_eq_iff {n : ℕ} {v w : Fin n → ℝ} :
    ofPi n v = ofPi n w ↔ ∃ k : Fin n → ℤ, v = w + fun i ↦ (k i : ℝ) := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin n, ∃ k : ℤ, v i = w i + (k : ℝ) := fun i ↦ by
      have hi : ((v i : ℝ) : UnitAddCircle) = ((w i : ℝ) : UnitAddCircle) := congr_fun h i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      rcases hi with ⟨k, hk⟩
      exact ⟨-k, by simp only [Int.cast_neg, zsmul_eq_mul, mul_one] at hk ⊢; linarith⟩
    choose k hk using hcoord
    exact ⟨k, funext hk⟩
  · rintro ⟨k, rfl⟩; exact ofPi_add_intCast n w k

theorem surjective_ofPi (n : ℕ) : Surjective (ofPi n) := fun p ↦ by
  have h : ∀ i : Fin n, ∃ r : ℝ, (r : UnitAddCircle) = p i :=
    fun i ↦ QuotientAddGroup.mk_surjective (p i)
  choose v hv using h
  exact ⟨v, funext hv⟩

theorem continuous_ofPi (n : ℕ) : Continuous (ofPi n) :=
  continuous_pi fun i ↦ continuous_quot_mk.comp (continuous_apply i)

theorem contMDiff_ofPi (n : ℕ) : ContMDiff 𝓘(ℝ, Fin n → ℝ) (torusModel n) ∞ (ofPi n) :=
  AddCircle.contMDiff_coe_pi 1 ∞

theorem contMDiff_ofPi_omega (n : ℕ) : ContMDiff 𝓘(ℝ, Fin n → ℝ) (torusModel n) ω (ofPi n) :=
  AddCircle.contMDiff_coe_pi 1 ω

theorem hasMFDerivAt_ofPi (n : ℕ) (v : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n) v
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
  AddCircle.hasMFDerivAt_coe_pi 1 v

@[simp] theorem mfderiv_ofPi (n : ℕ) (v : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n) v = ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
  (hasMFDerivAt_ofPi n v).mfderiv

theorem isLocalDiffeomorph_ofPi (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) (torusModel n) ∞ (ofPi n) :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_ofPi n) (by simp) fun v ↦
    ⟨ContinuousLinearEquiv.refl ℝ (Fin n → ℝ), (mfderiv_ofPi n v).symm⟩

/-- The covering map `ofPi n` is injective on any open sup-norm ball of radius `1 / 4`. -/
theorem injOn_ofPi_ball (n : ℕ) (v₀ : Fin n → ℝ) : InjOn (ofPi n) (Metric.ball v₀ (1 / 4)) := by
  intro v hv w hw hvw
  obtain ⟨k, rfl⟩ := ofPi_eq_iff.mp hvw
  have hk : k = 0 := by
    ext i
    have hdist : dist (w + fun j ↦ (k j : ℝ)) w < 1 / 2 := by
      calc dist (w + fun j ↦ (k j : ℝ)) w
          ≤ dist (w + fun j ↦ (k j : ℝ)) v₀ + dist v₀ w := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 4 := by
            rw [dist_comm v₀ w]
            exact add_lt_add (Metric.mem_ball.mp hv) (Metric.mem_ball.mp hw)
        _ = 1 / 2 := by norm_num
    have hcoord : dist (w i + (k i : ℝ)) (w i) < 1 / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist (w + fun j ↦ (k j : ℝ)) w i) hdist
    rw [Real.dist_eq, add_sub_cancel_left] at hcoord
    have hlt : |(k i : ℝ)| < 1 := lt_trans hcoord (by norm_num)
    have hltz : |k i| < 1 := by exact_mod_cast hlt
    have habs := abs_lt.mp hltz
    simp only [Pi.zero_apply]; omega
  ext i; simp [hk]

theorem isOpen_ofPi_ball (n : ℕ) (v₀ : Fin n → ℝ) :
    IsOpen (ofPi n '' Metric.ball v₀ (1 / 4)) :=
  ((isLocalDiffeomorph_ofPi n).isLocalDiffeomorphOn
    (Metric.ball v₀ (1 / 4))).isLocalHomeomorphOn.isOpen_image Metric.isOpen_ball

/-- Smooth local inverse of `ofPi n` on `ofPi n '' Metric.ball v₀ (1 / 4)`. -/
def localLift {n : ℕ} (v₀ : Fin n → ℝ) : UnitAddTorus (Fin n) → (Fin n → ℝ) :=
  invFunOn (ofPi n) (Metric.ball v₀ (1 / 4))

theorem localLift_def {n : ℕ} (v₀ : Fin n → ℝ) :
    localLift v₀ = invFunOn (ofPi n) (Metric.ball v₀ (1 / 4)) := (rfl)

theorem localLift_ofPi {n : ℕ} (v₀ : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : v ∈ Metric.ball v₀ (1 / 4)) : localLift v₀ (ofPi n v) = v :=
  (injOn_ofPi_ball n v₀).leftInvOn_invFunOn hv

theorem ofPi_localLift {n : ℕ} (v₀ : Fin n → ℝ) {p : UnitAddTorus (Fin n)}
    (hp : p ∈ ofPi n '' Metric.ball v₀ (1 / 4)) : ofPi n (localLift v₀ p) = p :=
  invFunOn_eq hp

theorem localLift_mem_ball {n : ℕ} (v₀ : Fin n → ℝ) {p : UnitAddTorus (Fin n)}
    (hp : p ∈ ofPi n '' Metric.ball v₀ (1 / 4)) : localLift v₀ p ∈ Metric.ball v₀ (1 / 4) :=
  invFunOn_mem hp

theorem contMDiffOn_localLift {n : ℕ} (v₀ : Fin n → ℝ) :
    ContMDiffOn (torusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (localLift v₀)
      (ofPi n '' Metric.ball v₀ (1 / 4)) :=
  ((isLocalDiffeomorph_ofPi n).isLocalDiffeomorphOn
    (Metric.ball v₀ (1 / 4))).contMDiffOn_invFunOn Metric.isOpen_ball (injOn_ofPi_ball n v₀)

/-- On an overlap of two local lift neighborhoods, `localLift v₁ - localLift v₀` is locally
constant and integer-valued. -/
theorem localLift_sub_locallyConstant {n : ℕ} (v₀ v₁ : Fin n → ℝ) {p₀ : UnitAddTorus (Fin n)}
    (hp₀ : p₀ ∈ (ofPi n '' Metric.ball v₀ (1 / 4)) ∩ (ofPi n '' Metric.ball v₁ (1 / 4))) :
    ∃ k : Fin n → ℤ, ∀ᶠ p in 𝓝 p₀, localLift v₁ p = localLift v₀ p + fun i ↦ (k i : ℝ) := by
  have heq₀ : ofPi n (localLift v₁ p₀) = ofPi n (localLift v₀ p₀) := by
    rw [ofPi_localLift v₁ hp₀.2, ofPi_localLift v₀ hp₀.1]
  obtain ⟨k, hk⟩ := ofPi_eq_iff.mp heq₀
  refine ⟨k, ?_⟩
  have hopen := (isOpen_ofPi_ball n v₀).inter (isOpen_ofPi_ball n v₁)
  have hsub : ContinuousAt (fun p ↦ localLift v₁ p - localLift v₀ p) p₀ :=
    ((contMDiffOn_localLift v₁).continuousOn.continuousAt
      ((isOpen_ofPi_ball n v₁).mem_nhds hp₀.2)).sub
      ((contMDiffOn_localLift v₀).continuousOn.continuousAt
        ((isOpen_ofPi_ball n v₀).mem_nhds hp₀.1))
  have hnear : ∀ᶠ p in 𝓝 p₀,
      dist (localLift v₁ p - localLift v₀ p) (localLift v₁ p₀ - localLift v₀ p₀) < 1 / 2 :=
    hsub.eventually (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hopen.mem_nhds hp₀, hnear] with p hp hdist
  have heq : ofPi n (localLift v₁ p) = ofPi n (localLift v₀ p) := by
    rw [ofPi_localLift v₁ hp.2, ofPi_localLift v₀ hp.1]
  obtain ⟨kp, hkp⟩ := ofPi_eq_iff.mp heq
  have hkeq : kp = k := by
    ext i
    have hci := lt_of_le_of_lt (dist_le_pi_dist _ _ i) hdist
    have h1 : (localLift v₁ p - localLift v₀ p) i = (kp i : ℝ) := by simp [hkp]
    have h2 : (localLift v₁ p₀ - localLift v₀ p₀) i = (k i : ℝ) := by simp [hk]
    rw [h1, h2, Real.dist_eq] at hci
    have hlt : |((kp i - k i : ℤ) : ℝ)| < 1 := by
      push_cast; exact lt_trans hci (by norm_num)
    have hltz : |kp i - k i| < 1 := by exact_mod_cast hlt
    have habs := abs_lt.mp hltz
    omega
  rw [hkp, hkeq]

/-! ### Section 2: Theta cocycle and bundle fibers -/

/-- The real phase of the degree-1 Heisenberg/theta automorphy factor on `ℝ^{2m}`. -/
def thetaPhase (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) : ℝ :=
  -2 * Real.pi * ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℝ) * v ⟨2 * j.1, by omega⟩

theorem thetaPhase_def (m : ℕ) (k : Fin (2 * m) → ℤ) :
    thetaPhase m k = fun v ↦
      -2 * Real.pi * ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℝ) * v ⟨2 * j.1, by omega⟩ := (rfl)

theorem thetaPhase_apply (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    thetaPhase m k v =
      -2 * Real.pi * ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℝ) * v ⟨2 * j.1, by omega⟩ := (rfl)

/-- The complex `U(1)`-valued theta cocycle `e^{i thetaPhase m k v}`. -/
def thetaCocycle (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) : ℂ :=
  Complex.exp (Complex.I * (thetaPhase m k v : ℂ))

theorem thetaCocycle_def (m : ℕ) (k : Fin (2 * m) → ℤ) :
    thetaCocycle m k = fun v ↦ Complex.exp (Complex.I * (thetaPhase m k v : ℂ)) := (rfl)

theorem thetaCocycle_apply (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    thetaCocycle m k v = Complex.exp (Complex.I * (thetaPhase m k v : ℂ)) := (rfl)

@[simp] theorem thetaCocycle_zero (m : ℕ) (v : Fin (2 * m) → ℝ) : thetaCocycle m 0 v = 1 := by
  simp [thetaCocycle, thetaPhase]

/-- The 1-cocycle identity for `thetaCocycle`. -/
theorem thetaCocycle_add (m : ℕ) (k₁ k₂ : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    thetaCocycle m (k₁ + k₂) v =
      thetaCocycle m k₁ (v + fun i ↦ (k₂ i : ℝ)) * thetaCocycle m k₂ v := by
  simp only [thetaCocycle, ← Complex.exp_add]
  set N : ℤ := ∑ j : Fin m, k₁ ⟨2 * j.1 + 1, by omega⟩ * k₂ ⟨2 * j.1, by omega⟩
  have hreal : thetaPhase m k₁ (v + fun i ↦ (k₂ i : ℝ)) + thetaPhase m k₂ v =
      thetaPhase m (k₁ + k₂) v + ((-N : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [thetaPhase, N, Pi.add_apply, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul]
    have hsum :
        (∑ j : Fin m, (k₁ ⟨2 * j.1 + 1, by omega⟩ : ℝ) *
            (v ⟨2 * j.1, by omega⟩ + (k₂ ⟨2 * j.1, by omega⟩ : ℝ))) +
          ∑ j : Fin m, (k₂ ⟨2 * j.1 + 1, by omega⟩ : ℝ) * v ⟨2 * j.1, by omega⟩ =
        (∑ j : Fin m, ((k₁ ⟨2 * j.1 + 1, by omega⟩ : ℝ) + (k₂ ⟨2 * j.1 + 1, by omega⟩ : ℝ)) *
            v ⟨2 * j.1, by omega⟩) +
          ∑ j : Fin m, (k₁ ⟨2 * j.1 + 1, by omega⟩ : ℝ) * (k₂ ⟨2 * j.1, by omega⟩ : ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← mul_add, hsum]; ring
  have hphase : Complex.I * (thetaPhase m k₁ (v + fun i ↦ (k₂ i : ℝ)) : ℂ) +
        Complex.I * (thetaPhase m k₂ v : ℂ) =
      Complex.I * (thetaPhase m (k₁ + k₂) v : ℂ) +
        ((-N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← mul_add, ← Complex.ofReal_add, hreal]; push_cast; ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem thetaCocycle_neg (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    thetaCocycle m (-k) (v + fun i ↦ (k i : ℝ)) * thetaCocycle m k v = 1 := by
  rw [← thetaCocycle_add, neg_add_cancel, thetaCocycle_zero]

@[simp] theorem norm_thetaCocycle (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    ‖thetaCocycle m k v‖ = 1 := by
  rw [thetaCocycle, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem thetaCocycle_mul_conj (m : ℕ) (k : Fin (2 * m) → ℤ) (v : Fin (2 * m) → ℝ) :
    starRingEnd ℂ (thetaCocycle m k v) * thetaCocycle m k v = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_thetaCocycle]; norm_num

theorem contDiff_thetaPhase (m : ℕ) (k : Fin (2 * m) → ℤ) : ContDiff ℝ ∞ (thetaPhase m k) :=
  contDiff_const.mul <| ContDiff.sum fun j _ ↦
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ)
        ⟨2 * j.1, by omega⟩).contDiff

theorem contDiff_thetaCocycle (m : ℕ) (k : Fin (2 * m) → ℤ) : ContDiff ℝ ∞ (thetaCocycle m k) :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_thetaPhase m k)))

/-- Fiber of the rank-`|α|` complex Hermitian theta bundle at `p : UnitAddTorus (Fin (2 * m))`. -/
structure ThetaFiber (m : ℕ) (α : Type*) [Fintype α] (p : UnitAddTorus (Fin (2 * m))) where
  /-- Equivariant representative on the fiber of the universal cover over `p`. -/
  toFun : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p} → EuclideanSpace ℂ α
  /-- Automorphy condition under lattice translations. -/
  equivariant : ∀ (v : Fin (2 * m) → ℝ) (hv : ofPi (2 * m) v = p) (k : Fin (2 * m) → ℤ),
    toFun ⟨v + fun i ↦ (k i : ℝ), by rw [ofPi_add_intCast, hv]⟩ =
      thetaCocycle m k v • toFun ⟨v, hv⟩

namespace ThetaFiber

variable {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}

@[ext] theorem ext {u w : ThetaFiber m α p} (h : ∀ v, u.toFun v = w.toFun v) : u = w := by
  cases u; cases w; congr; exact funext h

theorem toFun_injective : Injective (ThetaFiber.toFun (m := m) (α := α) (p := p)) :=
  fun _ _ h ↦ ext fun v ↦ congr_fun h v

instance instZero : Zero (ThetaFiber m α p) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩
instance instAdd : Add (ThetaFiber m α p) :=
  ⟨fun u w ↦ ⟨u.toFun + w.toFun, fun v hv k ↦ by
    simp only [Pi.add_apply, smul_add]; rw [u.equivariant v hv k, w.equivariant v hv k]⟩⟩
instance instNeg : Neg (ThetaFiber m α p) :=
  ⟨fun u ↦ ⟨-u.toFun, fun v hv k ↦ by
    simp only [Pi.neg_apply, smul_neg]; rw [u.equivariant v hv k]⟩⟩
instance instSub : Sub (ThetaFiber m α p) :=
  ⟨fun u w ↦ ⟨u.toFun - w.toFun, fun v hv k ↦ by
    simp only [Pi.sub_apply, smul_sub]; rw [u.equivariant v hv k, w.equivariant v hv k]⟩⟩
instance instSMulNat : SMul ℕ (ThetaFiber m α p) :=
  ⟨fun n u ↦ ⟨n • u.toFun, fun v hv k ↦ by
    simp only [Pi.smul_apply]; rw [u.equivariant v hv k, smul_comm]⟩⟩
instance instSMulInt : SMul ℤ (ThetaFiber m α p) :=
  ⟨fun n u ↦ ⟨n • u.toFun, fun v hv k ↦ by
    simp only [Pi.smul_apply]; rw [u.equivariant v hv k, smul_comm]⟩⟩
instance instSMulComplex : SMul ℂ (ThetaFiber m α p) :=
  ⟨fun c u ↦ ⟨c • u.toFun, fun v hv k ↦ by
    simp only [Pi.smul_apply]; rw [u.equivariant v hv k, smul_comm]⟩⟩
instance instSMulReal : SMul ℝ (ThetaFiber m α p) :=
  ⟨fun r u ↦ ⟨r • u.toFun, fun v hv k ↦ by
    simp only [Pi.smul_apply]; rw [u.equivariant v hv k, smul_comm]⟩⟩

@[simp] theorem zero_toFun (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (0 : ThetaFiber m α p).toFun v = 0 := (rfl)
@[simp] theorem add_toFun (u w : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (u + w).toFun v = u.toFun v + w.toFun v := (rfl)
@[simp] theorem neg_toFun (u : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) : (-u).toFun v = -u.toFun v := (rfl)
@[simp] theorem sub_toFun (u w : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (u - w).toFun v = u.toFun v - w.toFun v := (rfl)
@[simp] theorem smul_complex_toFun (c : ℂ) (u : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (c • u).toFun v = c • u.toFun v := (rfl)
@[simp] theorem smul_real_toFun (r : ℝ) (u : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (r • u).toFun v = r • u.toFun v := (rfl)

instance instAddCommGroup : AddCommGroup (ThetaFiber m α p) :=
  toFun_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModuleComplex : Module ℂ (ThetaFiber m α p) where
  one_smul u := ext fun v ↦ one_smul ℂ (u.toFun v)
  mul_smul c₁ c₂ u := ext fun v ↦ mul_smul c₁ c₂ (u.toFun v)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c u w := ext fun v ↦ smul_add c (u.toFun v) (w.toFun v)
  add_smul c₁ c₂ u := ext fun v ↦ add_smul c₁ c₂ (u.toFun v)
  zero_smul u := ext fun v ↦ zero_smul ℂ (u.toFun v)

instance instModuleReal : Module ℝ (ThetaFiber m α p) where
  one_smul u := ext fun v ↦ one_smul ℝ (u.toFun v)
  mul_smul r₁ r₂ u := ext fun v ↦ mul_smul r₁ r₂ (u.toFun v)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r u w := ext fun v ↦ smul_add r (u.toFun v) (w.toFun v)
  add_smul r₁ r₂ u := ext fun v ↦ add_smul r₁ r₂ (u.toFun v)
  zero_smul u := ext fun v ↦ zero_smul ℝ (u.toFun v)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (ThetaFiber m α p) where
  smul_assoc r c u := ext fun v ↦ smul_assoc r c (u.toFun v)

/-- Construct a fiber element from its value at a chosen lift `v` of `p`. -/
def ofLift {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) (w : EuclideanSpace ℂ α) :
    ThetaFiber m α p where
  toFun v' := thetaCocycle m (ofPi_eq_iff.mp (v'.2.trans hv.symm)).choose v • w
  equivariant v' hv' k₂ := by
    set k₁ := (ofPi_eq_iff.mp (hv'.trans hv.symm)).choose
    have hk₁ : v' = v + fun i ↦ (k₁ i : ℝ) := (ofPi_eq_iff.mp (hv'.trans hv.symm)).choose_spec
    have hv'₂ : ofPi (2 * m) (v' + fun i ↦ (k₂ i : ℝ)) = p := by rw [ofPi_add_intCast, hv']
    set k₁₂ := (ofPi_eq_iff.mp (hv'₂.trans hv.symm)).choose
    have hk₁₂ : (v' + fun i ↦ (k₂ i : ℝ)) = (v + fun i ↦ (k₁₂ i : ℝ)) :=
      (ofPi_eq_iff.mp (hv'₂.trans hv.symm)).choose_spec
    have hkeq : k₁₂ = k₂ + k₁ := by
      ext i
      have hi : (v i + (k₁ i : ℝ)) + (k₂ i : ℝ) = v i + (k₁₂ i : ℝ) := by
        have h := congr_fun hk₁₂ i
        rw [Pi.add_apply, Pi.add_apply, congr_fun hk₁ i] at h; exact h
      exact_mod_cast (show (k₁₂ i : ℝ) = ((k₂ i + k₁ i : ℤ) : ℝ) by push_cast; linarith)
    change thetaCocycle m k₁₂ v • w = thetaCocycle m k₂ v' • (thetaCocycle m k₁ v • w)
    rw [hkeq, hk₁, thetaCocycle_add, mul_smul]

theorem ofLift_toFun_eq {v v' : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (hv' : ofPi (2 * m) v' = p) (k : Fin (2 * m) → ℤ) (hk : v' = v + fun i ↦ (k i : ℝ))
    (w : EuclideanSpace ℂ α) :
    (ofLift hv w).toFun ⟨v', hv'⟩ = thetaCocycle m k v • w := by
  have hspec := (ofPi_eq_iff.mp (hv'.trans hv.symm)).choose_spec
  set k' := (ofPi_eq_iff.mp (hv'.trans hv.symm)).choose
  have hkeq : k' = k := by
    ext i
    have hi : v i + (k' i : ℝ) = v i + (k i : ℝ) :=
      (congr_fun hspec i).symm.trans (congr_fun hk i)
    exact_mod_cast (show (k' i : ℝ) = (k i : ℝ) by linarith)
  change thetaCocycle m k' v • w = thetaCocycle m k v • w
  rw [hkeq]

@[simp] theorem ofLift_toFun_self {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (w : EuclideanSpace ℂ α) : (ofLift hv w).toFun ⟨v, hv⟩ = w := by
  have h0 : v = v + fun i ↦ ((0 : Fin (2 * m) → ℤ) i : ℝ) := by ext i; simp
  simpa using ofLift_toFun_eq hv hv 0 h0 w

theorem ofLift_eval_self {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (u : ThetaFiber m α p) : ofLift hv (u.toFun ⟨v, hv⟩) = u := by
  ext ⟨v', hv'⟩
  obtain ⟨k, hk⟩ := ofPi_eq_iff.mp (hv'.trans hv.symm)
  rw [ofLift_toFun_eq hv hv' k hk]
  have hsub : (⟨v + fun i ↦ (k i : ℝ), by rw [ofPi_add_intCast, hv]⟩ :
      {x : Fin (2 * m) → ℝ // ofPi (2 * m) x = p}) = ⟨v', hv'⟩ := Subtype.ext hk.symm
  rw [← hsub, u.equivariant v hv k]

/-- Evaluation at a lift `v` of `p` gives a `ℂ`-linear equivalence with `EuclideanSpace ℂ α`. -/
def evalLiftAt {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) :
    ThetaFiber m α p ≃ₗ[ℂ] EuclideanSpace ℂ α where
  toFun u := u.toFun ⟨v, hv⟩
  map_add' _ _ := by rfl
  map_smul' c u := smul_complex_toFun c u ⟨v, hv⟩
  invFun := ofLift hv
  left_inv := ofLift_eval_self hv
  right_inv := ofLift_toFun_self hv

@[simp] theorem evalLiftAt_apply {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (u : ThetaFiber m α p) : evalLiftAt hv u = u.toFun ⟨v, hv⟩ := (rfl)
@[simp] theorem evalLiftAt_symm_apply {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (w : EuclideanSpace ℂ α) : (evalLiftAt hv).symm w = ofLift hv w := (rfl)

instance instTopologicalSpace : TopologicalSpace (ThetaFiber m α p) :=
  TopologicalSpace.induced
    (evalLiftAt (α := α) (surjective_ofPi (2 * m) p).choose_spec) inferInstance

/-- Homeomorphism identifying `ThetaFiber m α p` with `EuclideanSpace ℂ α` at any lift `v`. -/
def evalLiftAtHomeomorph {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) :
    ThetaFiber m α p ≃ₜ EuclideanSpace ℂ α where
  toEquiv := (evalLiftAt hv).toEquiv
  continuous_toFun := by
    set v₀ := (surjective_ofPi (2 * m) p).choose
    have hv₀ : ofPi (2 * m) v₀ = p := (surjective_ofPi (2 * m) p).choose_spec
    obtain ⟨k, hk⟩ := ofPi_eq_iff.mp (hv.trans hv₀.symm)
    have hfun : (evalLiftAt (α := α) hv : ThetaFiber m α p → EuclideanSpace ℂ α) =
        fun u ↦ thetaCocycle m k v₀ • evalLiftAt (α := α) hv₀ u := by
      funext u
      have hsub : (⟨v₀ + fun i ↦ (k i : ℝ), by rw [ofPi_add_intCast, hv₀]⟩ :
          {x : Fin (2 * m) → ℝ // ofPi (2 * m) x = p}) = ⟨v, hv⟩ := Subtype.ext hk.symm
      rw [evalLiftAt_apply, evalLiftAt_apply, ← hsub, u.equivariant v₀ hv₀ k]
    change Continuous (evalLiftAt (α := α) hv)
    rw [hfun]
    exact (continuous_const : Continuous fun _ : ThetaFiber m α p ↦
      thetaCocycle m k v₀).smul continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng]
    set v₀ := (surjective_ofPi (2 * m) p).choose
    have hv₀ : ofPi (2 * m) v₀ = p := (surjective_ofPi (2 * m) p).choose_spec
    obtain ⟨k, hk⟩ := ofPi_eq_iff.mp (hv₀.trans hv.symm)
    have hfun : ((evalLiftAt (α := α) hv₀) ∘ (evalLiftAt (α := α) hv).symm) =
        fun w : EuclideanSpace ℂ α ↦ thetaCocycle m k v • w :=
      funext fun w ↦ ofLift_toFun_eq hv hv₀ k hk w
    change Continuous ((evalLiftAt (α := α) hv₀) ∘ (evalLiftAt (α := α) hv).symm)
    rw [hfun]
    exact (continuous_const : Continuous fun _ : EuclideanSpace ℂ α ↦
      thetaCocycle m k v).smul continuous_id

@[simp] theorem evalLiftAtHomeomorph_apply {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p)
    (u : ThetaFiber m α p) : evalLiftAtHomeomorph hv u = u.toFun ⟨v, hv⟩ := (rfl)

instance instContinuousAdd : ContinuousAdd (ThetaFiber m α p) where
  continuous_add := by
    let h := evalLiftAtHomeomorph (α := α) (surjective_ofPi (2 * m) p).choose_spec
    rw [continuous_induced_rng]
    have : (evalLiftAt (α := α) (surjective_ofPi (2 * m) p).choose_spec ∘
        fun q : ThetaFiber m α p × ThetaFiber m α p ↦ q.1 + q.2) = fun q ↦ h q.1 + h q.2 := by
      funext q; simp [h]
    rw [this]; exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)

instance instContinuousNeg : ContinuousNeg (ThetaFiber m α p) where
  continuous_neg := by
    let h := evalLiftAtHomeomorph (α := α) (surjective_ofPi (2 * m) p).choose_spec
    rw [continuous_induced_rng]
    have : (evalLiftAt (α := α) (surjective_ofPi (2 * m) p).choose_spec ∘
        fun u : ThetaFiber m α p ↦ -u) = fun u ↦ -h u := by funext u; simp [h]
    rw [this]; exact h.continuous.neg

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ThetaFiber m α p) where

instance instContinuousSMulComplex : ContinuousSMul ℂ (ThetaFiber m α p) where
  continuous_smul := by
    let h := evalLiftAtHomeomorph (α := α) (surjective_ofPi (2 * m) p).choose_spec
    rw [continuous_induced_rng]
    have : (evalLiftAt (α := α) (surjective_ofPi (2 * m) p).choose_spec ∘
        fun q : ℂ × ThetaFiber m α p ↦ q.1 • q.2) = fun q ↦ q.1 • h q.2 := by
      funext q; simp [h]
    rw [this]; exact continuous_fst.smul (h.continuous.comp continuous_snd)

instance instContinuousSMulReal : ContinuousSMul ℝ (ThetaFiber m α p) where
  continuous_smul := by
    let h := evalLiftAtHomeomorph (α := α) (surjective_ofPi (2 * m) p).choose_spec
    rw [continuous_induced_rng]
    have : (evalLiftAt (α := α) (surjective_ofPi (2 * m) p).choose_spec ∘
        fun q : ℝ × ThetaFiber m α p ↦ q.1 • q.2) = fun q ↦ q.1 • h q.2 := by
      funext q; simp [h]
    rw [this]; exact continuous_fst.smul (h.continuous.comp continuous_snd)

end ThetaFiber

/-- Evaluation at a lift `v : Fin (2 * m) → ℝ` gives a `ℂ`-linear equivalence
`ThetaFiber m α (ofPi (2 * m) v) ≃ₗ[ℂ] EuclideanSpace ℂ α`. -/
def evalLift {m : ℕ} {α : Type*} [Fintype α] (v : Fin (2 * m) → ℝ) :
    ThetaFiber m α (ofPi (2 * m) v) ≃ₗ[ℂ] EuclideanSpace ℂ α :=
  ThetaFiber.evalLiftAt (rfl : ofPi (2 * m) v = ofPi (2 * m) v)

@[simp] theorem evalLift_apply {m : ℕ} {α : Type*} [Fintype α] (v : Fin (2 * m) → ℝ)
    (u : ThetaFiber m α (ofPi (2 * m) v)) : evalLift v u = u.toFun ⟨v, rfl⟩ := by
  rw [evalLift, ThetaFiber.evalLiftAt_apply]

theorem evalLift_symm_toFun {m : ℕ} {α : Type*} [Fintype α] (v : Fin (2 * m) → ℝ)
    (w : EuclideanSpace ℂ α) : ((evalLift v).symm w).toFun ⟨v, rfl⟩ = w := by
  rw [evalLift, ThetaFiber.evalLiftAt_symm_apply, ThetaFiber.ofLift_toFun_self]

/-- Complex Hermitian inner product on `ThetaFiber m α p`, independent of the choice of lift. -/
def thetaInnerC {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    (u w : ThetaFiber m α p) : ℂ :=
  ⟪u.toFun ⟨(surjective_ofPi (2 * m) p).choose, (surjective_ofPi (2 * m) p).choose_spec⟩,
    w.toFun ⟨(surjective_ofPi (2 * m) p).choose, (surjective_ofPi (2 * m) p).choose_spec⟩⟫_ℂ

/-- Real part of the Hermitian inner product on `ThetaFiber m α p`. -/
def thetaInnerR {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    (u w : ThetaFiber m α p) : ℝ := (thetaInnerC u w).re

/-- Squared Hermitian norm on `ThetaFiber m α p`. -/
def thetaNormSq {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    (u : ThetaFiber m α p) : ℝ := (thetaInnerC u u).re

theorem thetaInnerC_eq_inner {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) (u w : ThetaFiber m α p) :
    thetaInnerC u w = ⟪u.toFun ⟨v, hv⟩, w.toFun ⟨v, hv⟩⟫_ℂ := by
  set v₀ := (surjective_ofPi (2 * m) p).choose
  have hv₀ : ofPi (2 * m) v₀ = p := (surjective_ofPi (2 * m) p).choose_spec
  obtain ⟨k, hk⟩ := ofPi_eq_iff.mp (hv.trans hv₀.symm)
  have hsub : (⟨v₀ + fun i ↦ (k i : ℝ), by rw [ofPi_add_intCast, hv₀]⟩ :
      {x : Fin (2 * m) → ℝ // ofPi (2 * m) x = p}) = ⟨v, hv⟩ := Subtype.ext hk.symm
  have hu : u.toFun ⟨v, hv⟩ = thetaCocycle m k v₀ • u.toFun ⟨v₀, hv₀⟩ := by
    rw [← hsub, u.equivariant v₀ hv₀ k]
  have hw : w.toFun ⟨v, hv⟩ = thetaCocycle m k v₀ • w.toFun ⟨v₀, hv₀⟩ := by
    rw [← hsub, w.equivariant v₀ hv₀ k]
  rw [hu, hw, inner_smul_left, inner_smul_right, ← mul_assoc, thetaCocycle_mul_conj, one_mul]; rfl

theorem thetaInnerR_def {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    (u w : ThetaFiber m α p) : thetaInnerR u w = (thetaInnerC u w).re := (rfl)

theorem thetaNormSq_def {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    (u : ThetaFiber m α p) : thetaNormSq u = (thetaInnerC u u).re := (rfl)

theorem thetaNormSq_eq_norm_sq {m : ℕ} {α : Type*} [Fintype α] {p : UnitAddTorus (Fin (2 * m))}
    {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) (u : ThetaFiber m α p) :
    thetaNormSq u = ‖u.toFun ⟨v, hv⟩‖ ^ 2 := by
  rw [thetaNormSq_def, thetaInnerC_eq_inner hv, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq (𝕜 := ℂ)]

/-! ### Section 3: Smooth vector bundle structure -/

private def complexSmulCLM {α : Type*} [Fintype α] :
    ℂ →L[ℝ] (EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ α)).restrictScalars ℝ
      map_add' := fun z₁ z₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun r z ↦ by ext x i; simp [mul_assoc] }

private theorem complexSmulCLM_apply {α : Type*} [Fintype α] (z : ℂ) (w : EuclideanSpace ℂ α) :
    complexSmulCLM z w = z • w := rfl

/-- Pretrivialization of `ThetaFiber m α` over `ofPi (2 * m) '' Metric.ball v₀ (1 / 4)`. -/
def thetaPretriv (m : ℕ) (α : Type*) [Fintype α] (v₀ : Fin (2 * m) → ℝ) :
    Pretrivialization (EuclideanSpace ℂ α) (π (EuclideanSpace ℂ α) (ThetaFiber m α)) where
  toFun z :=
    (z.proj,
      @dite _ (z.proj ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4)) (Classical.propDecidable _)
        (fun hz ↦ z.2.toFun ⟨localLift v₀ z.proj, ofPi_localLift v₀ hz⟩) (fun _ ↦ 0))
  invFun x :=
    ⟨x.1,
      @dite _ (x.1 ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4)) (Classical.propDecidable _)
        (fun hx ↦ ThetaFiber.ofLift (ofPi_localLift v₀ hx) x.2) (fun _ ↦ 0)⟩
  source := (π (EuclideanSpace ℂ α) (ThetaFiber m α)) ⁻¹' (ofPi (2 * m) '' Metric.ball v₀ (1 / 4))
  target := (ofPi (2 * m) '' Metric.ball v₀ (1 / 4)) ×ˢ univ
  map_source' := fun _ hz ↦ ⟨hz, trivial⟩
  map_target' := fun _ hx ↦ hx.1
  left_inv' := fun z hz ↦ by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    have hz' : z.proj ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) := hz
    simp only [hz', ↓reduceDIte]
    exact ThetaFiber.ofLift_eval_self (ofPi_localLift v₀ hz') z.2
  right_inv' := fun x hx ↦ by
    refine Prod.ext rfl ?_
    have hx' : x.1 ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) := hx.1
    simp only [hx', ↓reduceDIte]
    exact ThetaFiber.ofLift_toFun_self (ofPi_localLift v₀ hx') x.2
  open_target := (isOpen_ofPi_ball (2 * m) v₀).prod isOpen_univ
  baseSet := ofPi (2 * m) '' Metric.ball v₀ (1 / 4)
  open_baseSet := isOpen_ofPi_ball (2 * m) v₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ ↦ rfl

private theorem thetaPretriv_snd {m : ℕ} {α : Type*} [Fintype α] (v₀ : Fin (2 * m) → ℝ)
    {b : UnitAddTorus (Fin (2 * m))} (hb : b ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4))
    (u : ThetaFiber m α b) :
    (thetaPretriv m α v₀ ⟨b, u⟩).2 = u.toFun ⟨localLift v₀ b, ofPi_localLift v₀ hb⟩ := by
  classical
  change (if hz : b ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) then
    u.toFun ⟨localLift v₀ b, ofPi_localLift v₀ hz⟩ else 0) = _
  simp only [hb, ↓reduceDIte]

private theorem thetaPretriv_symm_eq {m : ℕ} {α : Type*} [Fintype α] (v₀ : Fin (2 * m) → ℝ)
    {b : UnitAddTorus (Fin (2 * m))} (hb : b ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4))
    (w : EuclideanSpace ℂ α) :
    (thetaPretriv m α v₀).symm b w = ThetaFiber.ofLift (ofPi_localLift v₀ hb) w := by
  classical
  rw [Pretrivialization.symm]
  have hb' : b ∈ (thetaPretriv m α v₀).baseSet := hb
  simp only [hb', ↓reduceDIte]
  change (if hx : b ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) then
    ThetaFiber.ofLift (ofPi_localLift v₀ hx) w else 0) = _
  simp only [hb, ↓reduceDIte]

private theorem contMDiffOn_thetaCoordChange (m : ℕ) (α : Type*) [Fintype α]
    (v₀ v₁ : Fin (2 * m) → ℝ) :
    ∃ f : UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α),
      ContMDiffOn (torusModel (2 * m)) 𝓘(ℝ, EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α) ∞ f
        ((thetaPretriv m α v₀).baseSet ∩ (thetaPretriv m α v₁).baseSet) ∧
      ∀ b ∈ (thetaPretriv m α v₀).baseSet ∩ (thetaPretriv m α v₁).baseSet,
        ∀ w : EuclideanSpace ℂ α,
          f b w = (thetaPretriv m α v₁ ⟨b, (thetaPretriv m α v₀).symm b w⟩).2 := by
  classical
  let U₀ := ofPi (2 * m) '' Metric.ball v₀ (1 / 4)
  let U₁ := ofPi (2 * m) '' Metric.ball v₁ (1 / 4)
  let f : UnitAddTorus (Fin (2 * m)) → (EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α) := fun b ↦
    if hb : b ∈ U₀ ∩ U₁ then
      complexSmulCLM (thetaCocycle m
        (ofPi_eq_iff.mp ((ofPi_localLift v₁ hb.2).trans (ofPi_localLift v₀ hb.1).symm)).choose
        (localLift v₀ b))
    else 0
  have hval : ∀ b (hb : b ∈ U₀ ∩ U₁) (w : EuclideanSpace ℂ α),
      f b w = (thetaPretriv m α v₁ ⟨b, (thetaPretriv m α v₀).symm b w⟩).2 := fun b hb w ↦ by
    rw [thetaPretriv_symm_eq v₀ hb.1 w, thetaPretriv_snd v₁ hb.2]
    have hspec := (ofPi_eq_iff.mp ((ofPi_localLift v₁ hb.2).trans
      (ofPi_localLift v₀ hb.1).symm)).choose_spec
    have hf : f b w = thetaCocycle m
        (ofPi_eq_iff.mp ((ofPi_localLift v₁ hb.2).trans (ofPi_localLift v₀ hb.1).symm)).choose
        (localLift v₀ b) • w := by
      dsimp only [f]; simp only [hb, ↓reduceDIte]; exact complexSmulCLM_apply _ w
    rw [hf]
    exact (ThetaFiber.ofLift_toFun_eq (ofPi_localLift v₀ hb.1) (ofPi_localLift v₁ hb.2) _
      hspec w).symm
  refine ⟨f, fun b₀ hb₀ ↦ ?_, hval⟩
  obtain ⟨k, hk⟩ := localLift_sub_locallyConstant v₀ v₁ hb₀
  have hopen := (isOpen_ofPi_ball (2 * m) v₀).inter (isOpen_ofPi_ball (2 * m) v₁)
  have hev : f =ᶠ[𝓝 b₀] fun b ↦ complexSmulCLM (α := α) (thetaCocycle m k (localLift v₀ b)) := by
    filter_upwards [hopen.mem_nhds hb₀, hk] with b hb hkb
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [hval b hb w, thetaPretriv_symm_eq v₀ hb.1 w, thetaPretriv_snd v₁ hb.2, complexSmulCLM_apply]
    exact ThetaFiber.ofLift_toFun_eq (ofPi_localLift v₀ hb.1) (ofPi_localLift v₁ hb.2) k hkb w
  have hsmooth : ContMDiffAt (torusModel (2 * m))
      𝓘(ℝ, EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α) ∞
      (fun b ↦ complexSmulCLM (α := α) (thetaCocycle m k (localLift v₀ b))) b₀ :=
    (((complexSmulCLM (α := α)).contDiff.contMDiff.comp
      (contDiff_thetaCocycle m k).contMDiff).contMDiffAt).comp b₀
      ((contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball (2 * m) v₀).mem_nhds hb₀.1))
  exact (hsmooth.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- Vector prebundle defining the smooth vector bundle structure on `ThetaFiber m α`. -/
def thetaVectorPrebundle (m : ℕ) (α : Type*) [Fintype α] :
    VectorPrebundle ℝ (EuclideanSpace ℂ α) (ThetaFiber m α) where
  pretrivializationAtlas := range (thetaPretriv m α)
  pretrivialization_linear' := by
    rintro _ ⟨v₀, rfl⟩
    refine ⟨fun b hb ↦ ⟨fun u w ↦ ?_, fun r u ↦ ?_⟩⟩
    · simp only [thetaPretriv_snd v₀ hb, ThetaFiber.add_toFun]
    · simp only [thetaPretriv_snd v₀ hb, ThetaFiber.smul_real_toFun]
  pretrivializationAt p := thetaPretriv m α (surjective_ofPi (2 * m) p).choose
  mem_base_pretrivializationAt p :=
    ⟨(surjective_ofPi (2 * m) p).choose, Metric.mem_ball_self (by norm_num),
      (surjective_ofPi (2 * m) p).choose_spec⟩
  pretrivialization_mem_atlas _ := ⟨_, rfl⟩
  exists_coordChange := by
    rintro _ ⟨v₀, rfl⟩ _ ⟨v₁, rfl⟩
    obtain ⟨f, hf, hval⟩ := contMDiffOn_thetaCoordChange m α v₀ v₁
    exact ⟨f, hf.continuousOn, hval⟩
  totalSpaceMk_isInducing b := by
    set v₀ := (surjective_ofPi (2 * m) b).choose
    have hb : b ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) :=
      ⟨v₀, Metric.mem_ball_self (by norm_num), (surjective_ofPi (2 * m) b).choose_spec⟩
    let h := ThetaFiber.evalLiftAtHomeomorph (α := α) (ofPi_localLift v₀ hb)
    have hfun : (thetaPretriv m α v₀ ∘ TotalSpace.mk b) = fun u : ThetaFiber m α b ↦ (b, h u) :=
      funext fun u ↦ Prod.ext rfl (thetaPretriv_snd v₀ hb u)
    rw [hfun]
    exact Topology.IsInducing.of_comp (continuous_const.prodMk h.continuous)
      continuous_snd h.isInducing

instance instIsContMDiffThetaVectorPrebundle (m : ℕ) (α : Type*) [Fintype α] :
    (thetaVectorPrebundle m α).IsContMDiff (torusModel (2 * m)) ∞ where
  exists_contMDiffCoordChange := by
    rintro _ ⟨v₀, rfl⟩ _ ⟨v₁, rfl⟩; exact contMDiffOn_thetaCoordChange m α v₀ v₁

instance instTopologicalSpaceTotalSpace (m : ℕ) (α : Type*) [Fintype α] :
    TopologicalSpace (TotalSpace (EuclideanSpace ℂ α) (ThetaFiber m α)) :=
  (thetaVectorPrebundle m α).totalSpaceTopology

instance instFiberBundleThetaFiber (m : ℕ) (α : Type*) [Fintype α] :
    FiberBundle (EuclideanSpace ℂ α) (ThetaFiber m α) :=
  (thetaVectorPrebundle m α).toFiberBundle

instance instVectorBundleThetaFiber (m : ℕ) (α : Type*) [Fintype α] :
    VectorBundle ℝ (EuclideanSpace ℂ α) (ThetaFiber m α) :=
  (thetaVectorPrebundle m α).toVectorBundle

instance instContMDiffVectorBundleThetaFiber (m : ℕ) (α : Type*) [Fintype α] :
    ContMDiffVectorBundle ∞ (EuclideanSpace ℂ α) (ThetaFiber m α) (torusModel (2 * m)) :=
  (thetaVectorPrebundle m α).contMDiffVectorBundle (torusModel (2 * m))

/-! ### Section 4: Section lifting equivalence -/

section Sections

variable {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]

private theorem section_toFun_congr {p q : UnitAddTorus (Fin (2 * m))} (hpq : p = q)
    (s : ∀ x, ThetaFiber m α x) (v : Fin (2 * m) → ℝ) (hv : ofPi (2 * m) v = p) :
    (s p).toFun ⟨v, hv⟩ = (s q).toFun ⟨v, hv.trans hpq⟩ := by subst hpq; rfl

/-- Lift a smooth section of `ThetaFiber m α` to an equivariant function on `ℝ^{2m}`. -/
def liftSection (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) : EuclideanSpace ℂ α :=
  (s (ofPi (2 * m) v)).toFun ⟨v, rfl⟩

theorem liftSection_def (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    liftSection s = fun v ↦ (s (ofPi (2 * m) v)).toFun ⟨v, rfl⟩ := (rfl)

theorem liftSection_apply
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) : liftSection s v = (s (ofPi (2 * m) v)).toFun ⟨v, rfl⟩ := (rfl)

theorem toFun_eq_liftSection
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    {p : UnitAddTorus (Fin (2 * m))} {v : Fin (2 * m) → ℝ} (hv : ofPi (2 * m) v = p) :
    (s p).toFun ⟨v, hv⟩ = liftSection s v := by subst hv; rfl

theorem contDiff_liftSection
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    ContDiff ℝ ∞ (liftSection s) := by
  rw [contDiff_iff_contDiffAt]
  intro v₀
  have hmem : thetaPretriv m α v₀ ∈ (thetaVectorPrebundle m α).pretrivializationAtlas := ⟨v₀, rfl⟩
  let e : Trivialization (EuclideanSpace ℂ α) (π (EuclideanSpace ℂ α) (ThetaFiber m α)) :=
    (thetaVectorPrebundle m α).trivializationOfMemPretrivializationAtlas hmem
  have : MemTrivializationAtlas e := ⟨thetaPretriv m α v₀, hmem, rfl⟩
  have hv₀mem : ofPi (2 * m) v₀ ∈ e.baseSet := ⟨v₀, Metric.mem_ball_self (by norm_num), rfl⟩
  have hcomp := ((e.contMDiffAt_section_iff hv₀mem).mp (s.contMDiff (ofPi (2 * m) v₀))).comp v₀
    (contMDiff_ofPi (2 * m)).contMDiffAt
  have hev : (fun v ↦ (e ⟨ofPi (2 * m) v, s (ofPi (2 * m) v)⟩).2) =ᶠ[𝓝 v₀] liftSection s := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (x := v₀) (ε := (1 / 4 : ℝ)) (by norm_num))] with v hv
    have hp : ofPi (2 * m) v ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) := ⟨v, hv, rfl⟩
    change (thetaPretriv m α v₀ ⟨ofPi (2 * m) v, s (ofPi (2 * m) v)⟩).2 = liftSection s v
    rw [thetaPretriv_snd v₀ hp (s (ofPi (2 * m) v))]
    have hsub : (⟨localLift v₀ (ofPi (2 * m) v), ofPi_localLift v₀ hp⟩ :
        {x : Fin (2 * m) → ℝ // ofPi (2 * m) x = ofPi (2 * m) v}) = ⟨v, rfl⟩ :=
      Subtype.ext (localLift_ofPi v₀ hv)
    rw [hsub]; rfl
  exact contMDiffAt_iff_contDiffAt.mp (hcomp.congr_of_eventuallyEq hev.symm)

theorem liftSection_equivariant
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) (k : Fin (2 * m) → ℤ) :
    liftSection s (v + fun i ↦ (k i : ℝ)) = thetaCocycle m k v • liftSection s v := by
  rw [liftSection_apply, section_toFun_congr (ofPi_add_intCast (2 * m) v k) s]
  exact (s (ofPi (2 * m) v)).equivariant v rfl k

/-- Construct a smooth section of `ThetaFiber m α` from a smooth equivariant function on
`ℝ^{2m}`. -/
def sectionOfEquivariant (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ (v : Fin (2 * m) → ℝ) (k : Fin (2 * m) → ℤ),
      f (v + fun i ↦ (k i : ℝ)) = thetaCocycle m k v • f v) :
    Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯ where
  toFun p := ⟨fun v ↦ f v.1, fun v _ k ↦ heq v k⟩
  contMDiff_toFun p₀ := by
    obtain ⟨v₀, hv₀⟩ := surjective_ofPi (2 * m) p₀
    have hmem : thetaPretriv m α v₀ ∈ (thetaVectorPrebundle m α).pretrivializationAtlas := ⟨v₀, rfl⟩
    let e : Trivialization (EuclideanSpace ℂ α) (π (EuclideanSpace ℂ α) (ThetaFiber m α)) :=
      (thetaVectorPrebundle m α).trivializationOfMemPretrivializationAtlas hmem
    have : MemTrivializationAtlas e := ⟨thetaPretriv m α v₀, hmem, rfl⟩
    have hp₀mem : p₀ ∈ e.baseSet := ⟨v₀, Metric.mem_ball_self (by norm_num), hv₀⟩
    rw [e.contMDiffAt_section_iff hp₀mem]
    have hsmooth : ContMDiffAt (torusModel (2 * m)) 𝓘(ℝ, EuclideanSpace ℂ α) ∞
        (fun p ↦ f (localLift v₀ p)) p₀ :=
      hf.contMDiff.contMDiffAt.comp p₀
        ((contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀mem))
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀mem] with p hp
    exact thetaPretriv_snd v₀ hp _

@[simp] theorem liftSection_sectionOfEquivariant
    (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ α) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ (v : Fin (2 * m) → ℝ) (k : Fin (2 * m) → ℤ),
      f (v + fun i ↦ (k i : ℝ)) = thetaCocycle m k v • f v) :
    liftSection (sectionOfEquivariant f hf heq) = f := funext fun _ ↦ rfl

theorem liftSection_injective : Injective (liftSection (m := m) (α := α)) := fun s t h ↦ by
  ext p ⟨v, hv⟩; rw [toFun_eq_liftSection s hv, toFun_eq_liftSection t hv, h]

@[simp] theorem sectionOfEquivariant_liftSection
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    sectionOfEquivariant (liftSection s) (contDiff_liftSection s) (liftSection_equivariant s) = s :=
  liftSection_injective (liftSection_sectionOfEquivariant _ _ _)

@[simp] theorem liftSection_zero :
    liftSection (0 : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) = 0 :=
  funext fun _ ↦ rfl
@[simp] theorem liftSection_add
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    liftSection (s + t) = liftSection s + liftSection t := funext fun _ ↦ rfl
@[simp] theorem liftSection_sub
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    liftSection (s - t) = liftSection s - liftSection t := funext fun _ ↦ rfl
@[simp] theorem liftSection_smul_real (r : ℝ)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    liftSection (r • s) = r • liftSection s := funext fun _ ↦ rfl

instance instSMulContMDiffMapSection :
    SMul C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯
      Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯ where
  smul f s := ⟨fun x ↦ f x • s x, f.contMDiff.smul_section s.contMDiff⟩

theorem smul_contMDiffMap_apply
    (f : C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) : (f • s) x = f x • s x := (rfl)

@[simp] theorem liftSection_smul_fun
    (f : C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) : liftSection (f • s) v = f (ofPi (2 * m) v) • liftSection s v := (rfl)

/-- Fiberwise pushforward of `ThetaFiber m α p` along a constant `ℂ`-linear map. -/
def mapFiberCLM (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (p : UnitAddTorus (Fin (2 * m))) : ThetaFiber m α p →ₗ[ℂ] ThetaFiber m β p where
  toFun u := ⟨fun v ↦ L (u.toFun v), fun v hv k ↦ by rw [u.equivariant v hv k, map_smul]⟩
  map_add' u w := ThetaFiber.ext fun v ↦ map_add L (u.toFun v) (w.toFun v)
  map_smul' c u := ThetaFiber.ext fun v ↦ map_smul L c (u.toFun v)

@[simp] theorem mapFiberCLM_toFun (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (p : UnitAddTorus (Fin (2 * m))) (u : ThetaFiber m α p)
    (v : {v : Fin (2 * m) → ℝ // ofPi (2 * m) v = p}) :
    (mapFiberCLM L p u).toFun v = L (u.toFun v) := (rfl)

/-- Pushforward of smooth sections along a constant `ℂ`-linear map between fiber model spaces. -/
def mapSectionCLM (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β) :
    Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯ →ₗ[ℝ]
      Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ β, ThetaFiber m β⟯ where
  toFun s :=
    sectionOfEquivariant (fun v ↦ L (liftSection s v))
      ((L.restrictScalars ℝ).contDiff.comp (contDiff_liftSection s))
      (fun v k ↦ by rw [liftSection_equivariant, map_smul])
  map_add' s t := liftSection_injective <| funext fun v ↦ by
    change L (liftSection (s + t) v) = L (liftSection s v) + L (liftSection t v)
    rw [liftSection_add, Pi.add_apply, map_add]
  map_smul' r s := liftSection_injective <| funext fun v ↦ by
    change L (liftSection (r • s) v) = r • L (liftSection s v)
    rw [liftSection_smul_real, Pi.smul_apply]
    exact map_smul (L.restrictScalars ℝ) r _

@[simp] theorem liftSection_mapSectionCLM (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) : liftSection (mapSectionCLM L s) v = L (liftSection s v) := (rfl)

@[simp] theorem mapSectionCLM_apply (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) : mapSectionCLM L s x = mapFiberCLM L x (s x) := by
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, liftSection_mapSectionCLM, mapFiberCLM_toFun,
    toFun_eq_liftSection _ hv]

end Sections

/-! ### Section 5: Unitary constant-curvature connection -/

section Connection

variable {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]

/-- The local connection 1-form `A_v(X) = 2πi ∑_{j < m} v_{2j+1} X_{2j}` on `ℝ^{2m}`. -/
def thetaConnForm (m : ℕ) (v X : Fin (2 * m) → ℝ) : ℂ :=
  2 * Real.pi * Complex.I *
    ∑ j : Fin m, (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (X ⟨2 * j.1, by omega⟩ : ℂ)

theorem thetaConnForm_def (m : ℕ) :
    thetaConnForm m = fun v X ↦ 2 * Real.pi * Complex.I *
      ∑ j : Fin m, (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (X ⟨2 * j.1, by omega⟩ : ℂ) := (rfl)

theorem thetaConnForm_apply (m : ℕ) (v X : Fin (2 * m) → ℝ) :
    thetaConnForm m v X = 2 * Real.pi * Complex.I *
      ∑ j : Fin m, (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (X ⟨2 * j.1, by omega⟩ : ℂ) := (rfl)

/-- The constant curvature 2-form
`F^E(X, Y) = -2πi ∑_{j < m} (X_{2j} Y_{2j+1} - X_{2j+1} Y_{2j})`. -/
def thetaCurvForm (m : ℕ) (X Y : Fin (2 * m) → ℝ) : ℂ :=
  -2 * Real.pi * Complex.I *
    ∑ j : Fin m,
      ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
        (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ))

theorem thetaCurvForm_def (m : ℕ) :
    thetaCurvForm m = fun X Y ↦ -2 * Real.pi * Complex.I *
      ∑ j : Fin m, ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
        (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ)) := (rfl)

theorem thetaCurvForm_apply (m : ℕ) (X Y : Fin (2 * m) → ℝ) :
    thetaCurvForm m X Y = -2 * Real.pi * Complex.I *
      ∑ j : Fin m, ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
        (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ)) := (rfl)

@[simp] theorem star_thetaConnForm (m : ℕ) (v X : Fin (2 * m) → ℝ) :
    starRingEnd ℂ (thetaConnForm m v X) = -thetaConnForm m v X := by
  simp only [thetaConnForm, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum]; ring

theorem thetaConnForm_add_right (m : ℕ) (v X Y : Fin (2 * m) → ℝ) :
    thetaConnForm m v (X + Y) = thetaConnForm m v X + thetaConnForm m v Y := by
  simp only [thetaConnForm, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

theorem thetaConnForm_smul_right (m : ℕ) (v : Fin (2 * m) → ℝ) (r : ℝ) (X : Fin (2 * m) → ℝ) :
    thetaConnForm m v (r • X) = (r : ℂ) * thetaConnForm m v X := by
  simp only [thetaConnForm, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem thetaConnForm_add_left (m : ℕ) (v w X : Fin (2 * m) → ℝ) :
    thetaConnForm m (v + w) X = thetaConnForm m v X + thetaConnForm m w X := by
  simp only [thetaConnForm, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    mul_add]

theorem thetaConnForm_sub_symm (m : ℕ) (X Y : Fin (2 * m) → ℝ) :
    thetaConnForm m X Y - thetaConnForm m Y X = thetaCurvForm m X Y := by
  simp only [thetaConnForm, thetaCurvForm, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j : Fin m, ((X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ) -
          (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (X ⟨2 * j.1, by omega⟩ : ℂ)) =
        -∑ j : Fin m, ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
          (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Operator-norm bound on the constant curvature 2-form `thetaCurvForm`. -/
theorem norm_thetaCurvForm_le (m : ℕ) (X Y : Fin (2 * m) → ℝ) :
    ‖thetaCurvForm m X Y‖ ≤ 4 * Real.pi * (m : ℝ) * ‖X‖ * ‖Y‖ := by
  rw [thetaCurvForm, norm_mul]
  have hconst : ‖(-2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hconst]
  have hsum :
      ‖∑ j : Fin m, ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
          (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ))‖ ≤
        (m : ℝ) * (2 * ‖X‖ * ‖Y‖) := by
    calc _ ≤ ∑ j : Fin m,
              ‖(X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ) -
                (X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (2 * ‖X‖ * ‖Y‖) := Finset.sum_le_sum fun j _ ↦ by
          have h1 : ‖(X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ)‖ ≤
              ‖X‖ * ‖Y‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real]
            exact mul_le_mul (norm_le_pi_norm X _) (norm_le_pi_norm Y _)
              (norm_nonneg _) (norm_nonneg _)
          have h2 : ‖(X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ)‖ ≤
              ‖X‖ * ‖Y‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real]
            exact mul_le_mul (norm_le_pi_norm X _) (norm_le_pi_norm Y _)
              (norm_nonneg _) (norm_nonneg _)
          linarith [norm_sub_le ((X ⟨2 * j.1, by omega⟩ : ℂ) * (Y ⟨2 * j.1 + 1, by omega⟩ : ℂ))
            ((X ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (Y ⟨2 * j.1, by omega⟩ : ℂ))]
      _ = (m : ℝ) * (2 * ‖X‖ * ‖Y‖) := by simp
  calc 2 * Real.pi * _ ≤ 2 * Real.pi * ((m : ℝ) * (2 * ‖X‖ * ‖Y‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * Real.pi * (m : ℝ) * ‖X‖ * ‖Y‖ := by ring

private def thetaConnBilin (m : ℕ) : (Fin (2 * m) → ℝ) →L[ℝ] (Fin (2 * m) → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun X ↦ thetaConnForm m v X
          map_add' := thetaConnForm_add_right m v
          map_smul' := fun r X ↦ by
            rw [thetaConnForm_smul_right]; exact (Complex.real_smul).symm }
      map_add' := fun v₁ v₂ ↦ ContinuousLinearMap.ext fun X ↦ thetaConnForm_add_left m v₁ v₂ X
      map_smul' := fun r v ↦ ContinuousLinearMap.ext fun X ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply, thetaConnForm, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private theorem thetaConnBilin_apply (m : ℕ) (v X : Fin (2 * m) → ℝ) :
    thetaConnBilin m v X = thetaConnForm m v X := rfl

private def innerCRBilin :
    EuclideanSpace ℂ α →L[ℝ] EuclideanSpace ℂ α →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (innerSL ℂ u).restrictScalars ℝ
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun w ↦ inner_add_left u₁ u₂ w
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun w ↦ by
        change ⟪r • u, w⟫_ℂ = r • ⟪u, w⟫_ℂ
        rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.real_smul] }

private theorem innerCRBilin_apply (u w : EuclideanSpace ℂ α) :
    innerCRBilin u w = ⟪u, w⟫_ℂ := rfl

private theorem mpullback_ofPi_eq
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (v : Fin (2 * m) → ℝ) :
    VectorField.mpullback 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) X v =
      X (ofPi (2 * m) v) := by
  rw [VectorField.mpullback_apply]
  have hmf := mfderiv_ofPi (2 * m) v
  change (mfderiv 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) v).inverse
      (X (ofPi (2 * m) v)) = X (ofPi (2 * m) v)
  rw [hmf]
  exact DFunLike.congr_fun ContinuousLinearMap.inverse_id _

/-- Lifting a smooth vector field on `UnitAddTorus (Fin (2 * m))` to `ℝ^{2m}` gives a smooth map. -/
theorem contDiff_liftVecField
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X)) :
    ContDiff ℝ ∞ (fun v : Fin (2 * m) → ℝ ↦ (X (ofPi (2 * m) v) : Fin (2 * m) → ℝ)) := by
  have hpull := hX.mpullback_vectorField (contMDiff_ofPi_omega (2 * m))
    (fun v ↦ ⟨ContinuousLinearEquiv.refl ℝ (Fin (2 * m) → ℝ), (mfderiv_ofPi (2 * m) v).symm⟩)
    (by simp)
  let f : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) := fun v ↦ X (ofPi (2 * m) v)
  change ContDiff ℝ ∞ f
  rw [contDiff_iff_contDiffAt]
  intro v₀
  have hsec := (Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, Fin (2 * m) → ℝ))
    (F := Fin (2 * m) → ℝ) (E := TangentSpace 𝓘(ℝ, Fin (2 * m) → ℝ)) v₀).mp (hpull v₀)
  refine contMDiffAt_iff_contDiffAt.mp
    (hsec.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_))
  simp [mpullback_ofPi_eq, f]
  rfl

/-- Manifold derivative of a smooth function on the torus agrees with the Fréchet derivative of
its lift to `ℝ^{2m}`. -/
theorem mvfderiv_eq_fderiv_comp_ofPi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : UnitAddTorus (Fin (2 * m)) → F}
    (hf : ContMDiff (torusModel (2 * m)) 𝓘(ℝ, F) ∞ f)
    (v : Fin (2 * m) → ℝ) (w : TangentSpace (torusModel (2 * m)) (ofPi (2 * m) v)) :
    mvfderiv (torusModel (2 * m)) f (ofPi (2 * m) v) w =
      fderiv ℝ (f ∘ ofPi (2 * m)) v w := by
  have hfd : MDifferentiableAt (torusModel (2 * m)) 𝓘(ℝ, F) f (ofPi (2 * m) v) :=
    hf.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp v hfd (hasMFDerivAt_ofPi (2 * m) v).mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, Fin (2 * m) → ℝ) 𝓘(ℝ, F) (f ∘ ofPi (2 * m)) v w =
      mfderiv (torusModel (2 * m)) 𝓘(ℝ, F) f (ofPi (2 * m) v)
        (mfderiv 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) v w) :=
    DFunLike.congr_fun hcomp w
  have h2 : mfderiv 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) v w = w := by
    rw [mfderiv_ofPi]; rfl
  rw [h2, mfderiv_eq_fderiv] at h1
  exact h1.symm

/-- The manifold Lie bracket on `UnitAddTorus (Fin (2 * m))` lifts to the Euclidean Lie bracket
on `ℝ^{2m}`. -/
theorem mlieBracket_ofPi
    (X Y : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (v : Fin (2 * m) → ℝ) :
    (VectorField.mlieBracket (torusModel (2 * m)) X Y (ofPi (2 * m) v) : Fin (2 * m) → ℝ) =
      fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (X (ofPi (2 * m) v)) -
        fderiv ℝ (fun u ↦ (X (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (Y (ofPi (2 * m) v)) := by
  let Xl : (u : Fin (2 * m) → ℝ) → TangentSpace 𝓘(ℝ, Fin (2 * m) → ℝ) u :=
    fun u ↦ X (ofPi (2 * m) u)
  let Yl : (u : Fin (2 * m) → ℝ) → TangentSpace 𝓘(ℝ, Fin (2 * m) → ℝ) u :=
    fun u ↦ Y (ofPi (2 * m) u)
  have h1 := VectorField.mpullback_mlieBracket (x₀ := v)
    (hX.mdifferentiable (by simp) (ofPi (2 * m) v))
    (hY.mdifferentiable (by simp) (ofPi (2 * m) v))
    (contMDiff_ofPi (2 * m)).contMDiffAt (by simp)
  rw [mpullback_ofPi_eq] at h1
  have hXeq : VectorField.mpullback 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) X =
      Xl := funext (mpullback_ofPi_eq X)
  have hYeq : VectorField.mpullback 𝓘(ℝ, Fin (2 * m) → ℝ) (torusModel (2 * m)) (ofPi (2 * m)) Y =
      Yl := funext (mpullback_ofPi_eq Y)
  rw [hXeq, hYeq] at h1
  have h2 : VectorField.mlieBracket 𝓘(ℝ, Fin (2 * m) → ℝ) Xl Yl v =
      fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (X (ofPi (2 * m) v)) -
        fderiv ℝ (fun u ↦ (X (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v (Y (ofPi (2 * m) v)) := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    let Xv : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) := Xl
    let Yv : (Fin (2 * m) → ℝ) → (Fin (2 * m) → ℝ) := Yl
    change VectorField.lieBracketWithin ℝ Xv Yv univ v = _
    rw [VectorField.lieBracketWithin_univ]
    rfl
  exact h1.trans h2

private theorem fderiv_thetaCocycle (m : ℕ) (k : Fin (2 * m) → ℤ) (v w : Fin (2 * m) → ℝ) :
    fderiv ℝ (thetaCocycle m k) v w =
      -(2 * Real.pi * Complex.I *
        ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (w ⟨2 * j.1, by omega⟩ : ℂ)) *
        thetaCocycle m k v := by
  let L : (Fin (2 * m) → ℝ) →L[ℝ] ℂ :=
    (Complex.I * (-2 * Real.pi : ℂ)) •
      ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℂ) •
        (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ)
            ⟨2 * j.1, by omega⟩))
  have harg : ∀ u, Complex.I * (thetaPhase m k u : ℂ) = L u := fun u ↦ by
    simp only [L, thetaPhase, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_sum, Complex.ofReal_intCast, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hfun : thetaCocycle m k = Complex.exp ∘ L := funext fun u ↦ by
    rw [thetaCocycle_apply, Function.comp_apply, harg u]
  have hderiv : HasFDerivAt (thetaCocycle m k)
      (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L v))).restrictScalars ℝ).comp L)
      v := by
    rw [hfun]
    exact ((Complex.hasDerivAt_exp (L v)).hasFDerivAt.restrictScalars ℝ).comp v L.hasFDerivAt
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply]
  change L w * Complex.exp (L v) = _
  rw [← harg v, ← thetaCocycle_apply, ← harg w]
  simp only [thetaPhase, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_intCast]
  ring

/-- Lifted formula for the covariant derivative `∇^E_X s` on `ℝ^{2m}`. -/
def thetaCovDerivLift
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) : EuclideanSpace ℂ α :=
  fderiv ℝ (liftSection s) v (X (ofPi (2 * m) v)) +
    thetaConnForm m v (X (ofPi (2 * m) v)) • liftSection s v

theorem thetaCovDerivLift_def
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    thetaCovDerivLift X s = fun v ↦
      fderiv ℝ (liftSection s) v (X (ofPi (2 * m) v)) +
        thetaConnForm m v (X (ofPi (2 * m) v)) • liftSection s v := (rfl)

theorem thetaCovDerivLift_apply
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) :
    thetaCovDerivLift X s v =
      fderiv ℝ (liftSection s) v (X (ofPi (2 * m) v)) +
        thetaConnForm m v (X (ofPi (2 * m) v)) • liftSection s v := (rfl)

theorem contDiff_thetaCovDerivLift
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    ContDiff ℝ ∞ (thetaCovDerivLift X s) := by
  have hX' := contDiff_liftVecField X hX
  have hs' := contDiff_liftSection s
  have h1 := (hs'.fderiv_right (m := ∞) (by simp)).clm_apply hX'
  have hconn := (thetaConnBilin m).contDiff.clm_apply hX'
  have h2 := ((complexSmulCLM (α := α)).contDiff.comp hconn).clm_apply hs'
  exact h1.add h2

theorem thetaCovDerivLift_equivariant
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v : Fin (2 * m) → ℝ) (k : Fin (2 * m) → ℤ) :
    thetaCovDerivLift X s (v + fun i ↦ (k i : ℝ)) =
      thetaCocycle m k v • thetaCovDerivLift X s v := by
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  have hXw : (X (ofPi (2 * m) (v + fun i ↦ (k i : ℝ))) : Fin (2 * m) → ℝ) = w := by
    rw [ofPi_add_intCast]
  have hs_diff := (contDiff_liftSection s).differentiable (by simp) v
  have hs_diff' := (contDiff_liftSection s).differentiable (by simp) (v + fun i ↦ (k i : ℝ))
  have hc_diff := (contDiff_thetaCocycle m k).differentiable (by simp) v
  have hfun : (fun u ↦ liftSection s (u + fun i ↦ (k i : ℝ))) =
      fun u ↦ complexSmulCLM (thetaCocycle m k u) (liftSection s u) :=
    funext fun u ↦ liftSection_equivariant s u k
  have hLHS : HasFDerivAt (fun u ↦ liftSection s (u + fun i ↦ (k i : ℝ)))
      (fderiv ℝ (liftSection s) (v + fun i ↦ (k i : ℝ))) v := by
    have hcomp := hs_diff'.hasFDerivAt.comp v ((hasFDerivAt_id v).add_const _)
    rw [ContinuousLinearMap.comp_id] at hcomp; exact hcomp
  have hRHS := ((complexSmulCLM (α := α)).hasFDerivAt.comp v hc_diff.hasFDerivAt).clm_apply
    hs_diff.hasFDerivAt
  rw [hfun] at hLHS
  have hfdeq := congr_arg (fun L ↦ L w) (hLHS.unique hRHS)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, complexSmulCLM_apply] at hfdeq
  change fderiv ℝ (liftSection s) (v + fun i ↦ (k i : ℝ))
        (X (ofPi (2 * m) (v + fun i ↦ (k i : ℝ)))) +
      thetaConnForm m (v + fun i ↦ (k i : ℝ)) (X (ofPi (2 * m) (v + fun i ↦ (k i : ℝ)))) •
        liftSection s (v + fun i ↦ (k i : ℝ)) =
    thetaCocycle m k v • (fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v)
  rw [hXw, liftSection_equivariant, hfdeq, fderiv_thetaCocycle, thetaConnForm_add_left,
    smul_add, add_smul, mul_smul]
  have hcancel :
      -(2 * Real.pi * Complex.I *
          ∑ j : Fin m, (k ⟨2 * j.1 + 1, by omega⟩ : ℂ) * (w ⟨2 * j.1, by omega⟩ : ℂ)) =
        -thetaConnForm m (fun i ↦ (k i : ℝ)) w := by simp [thetaConnForm]
  rw [hcancel, neg_smul, ← smul_comm (thetaConnForm m v w) (thetaCocycle m k v)]
  abel

/-- The unitary constant-curvature covariant derivative `∇^E_X s` on `ThetaFiber m α`. -/
def thetaCovDeriv
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯ :=
  sectionOfEquivariant (thetaCovDerivLift X s)
    (contDiff_thetaCovDerivLift X hX s) (thetaCovDerivLift_equivariant X s)

@[simp] theorem liftSection_thetaCovDeriv
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    liftSection (thetaCovDeriv X hX s) = thetaCovDerivLift X s :=
  liftSection_sectionOfEquivariant _ _ _

theorem thetaCovDeriv_add
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    thetaCovDeriv X hX (s + t) = thetaCovDeriv X hX s + thetaCovDeriv X hX t := by
  refine liftSection_injective (funext fun v ↦ ?_)
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  change fderiv ℝ (liftSection (s + t)) v w + thetaConnForm m v w • liftSection (s + t) v =
    (fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v) +
      (fderiv ℝ (liftSection t) v w + thetaConnForm m v w • liftSection t v)
  rw [liftSection_add, fderiv_add ((contDiff_liftSection s).differentiable (by simp) v)
    ((contDiff_liftSection t).differentiable (by simp) v), add_apply, Pi.add_apply, smul_add]
  abel

theorem thetaCovDeriv_smul_real
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (r : ℝ) (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    thetaCovDeriv X hX (r • s) = r • thetaCovDeriv X hX s := by
  refine liftSection_injective (funext fun v ↦ ?_)
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  change fderiv ℝ (liftSection (r • s)) v w + thetaConnForm m v w • liftSection (r • s) v =
    r • (fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v)
  rw [liftSection_smul_real,
    fderiv_const_smul ((contDiff_liftSection s).differentiable (by simp) v),
    smul_apply, Pi.smul_apply, smul_add, smul_comm]

theorem thetaCovDeriv_smul_fun
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (f : C^∞⟮torusModel (2 * m), UnitAddTorus (Fin (2 * m)); 𝓘(ℝ), ℝ⟯)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    thetaCovDeriv X hX (f • s) x =
      mvfderiv (torusModel (2 * m)) f x (X x) • s x + f x • thetaCovDeriv X hX s x := by
  obtain ⟨v, rfl⟩ := surjective_ofPi (2 * m) x
  refine ThetaFiber.ext fun ⟨v', hv'⟩ ↦ ?_
  have hs := contDiff_liftSection s
  have hf_lift : ContDiff ℝ ∞ (f ∘ ofPi (2 * m)) :=
    contMDiff_iff_contDiff.mp (f.contMDiff.comp (contMDiff_ofPi (2 * m)))
  have h1 : liftSection (thetaCovDeriv X hX (f • s)) v' =
      mvfderiv (torusModel (2 * m)) f (ofPi (2 * m) v') (X (ofPi (2 * m) v')) •
        liftSection s v' + f (ofPi (2 * m) v') • liftSection (thetaCovDeriv X hX s) v' := by
    rw [mvfderiv_eq_fderiv_comp_ofPi f.contMDiff]
    let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v')
    change fderiv ℝ (liftSection (f • s)) v' w + thetaConnForm m v' w • liftSection (f • s) v' =
      fderiv ℝ (f ∘ ofPi (2 * m)) v' w • liftSection s v' +
        f (ofPi (2 * m) v') •
          (fderiv ℝ (liftSection s) v' w + thetaConnForm m v' w • liftSection s v')
    have hprod : liftSection (f • s) = (f ∘ ofPi (2 * m)) • liftSection s := funext fun _ ↦ rfl
    rw [hprod, ((hf_lift.differentiable (by simp) v').hasFDerivAt.smul
      (hs.differentiable (by simp) v').hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Pi.smul_apply',
      Function.comp_apply, smul_add, smul_comm (thetaConnForm m v' w)]
    abel
  rw [toFun_eq_liftSection _ hv', ThetaFiber.add_toFun, ThetaFiber.smul_real_toFun,
    ThetaFiber.smul_real_toFun, toFun_eq_liftSection _ hv', toFun_eq_liftSection _ hv', ← hv', h1]

theorem thetaCovDeriv_add_vec
    (X Y : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (hXY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (X + Y)))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    thetaCovDeriv (X + Y) hXY s = thetaCovDeriv X hX s + thetaCovDeriv Y hY s := by
  refine liftSection_injective (funext fun v ↦ ?_)
  let w₁ : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  let w₂ : Fin (2 * m) → ℝ := Y (ofPi (2 * m) v)
  change fderiv ℝ (liftSection s) v (w₁ + w₂) + thetaConnForm m v (w₁ + w₂) • liftSection s v =
    (fderiv ℝ (liftSection s) v w₁ + thetaConnForm m v w₁ • liftSection s v) +
      (fderiv ℝ (liftSection s) v w₂ + thetaConnForm m v w₂ • liftSection s v)
  rw [map_add, thetaConnForm_add_right, add_smul]; abel

theorem thetaCovDeriv_smul_vec (f : UnitAddTorus (Fin (2 * m)) → ℝ)
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hfX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% (fun x ↦ f x • X x)))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    thetaCovDeriv (fun y ↦ f y • X y) hfX s x = f x • thetaCovDeriv X hX s x := by
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, ThetaFiber.smul_real_toFun, toFun_eq_liftSection _ hv]
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  change fderiv ℝ (liftSection s) v (f (ofPi (2 * m) v) • w) +
      thetaConnForm m v (f (ofPi (2 * m) v) • w) • liftSection s v =
    f x • (fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v)
  rw [hv, map_smul, thetaConnForm_smul_right, smul_add, ← Complex.real_smul, smul_assoc]

theorem thetaCovDeriv_mapSectionCLM
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (L : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    thetaCovDeriv X hX (mapSectionCLM L s) = mapSectionCLM L (thetaCovDeriv X hX s) := by
  refine liftSection_injective (funext fun v ↦ ?_)
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  change fderiv ℝ (liftSection (mapSectionCLM L s)) v w +
      thetaConnForm m v w • L (liftSection s v) =
    L (fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v)
  have hcomp : liftSection (mapSectionCLM L s) = (L.restrictScalars ℝ) ∘ liftSection s :=
    funext fun _ ↦ rfl
  rw [hcomp, ((L.restrictScalars ℝ).hasFDerivAt.comp v
    ((contDiff_liftSection s).differentiable (by simp) v).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, map_add, map_smul]; rfl

theorem contMDiff_thetaInnerC
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯) :
    ContMDiff (torusModel (2 * m)) 𝓘(ℝ, ℂ) ∞ (fun x ↦ thetaInnerC (s x) (t x)) := fun p₀ ↦ by
  obtain ⟨v₀, hv₀⟩ := surjective_ofPi (2 * m) p₀
  have hp₀ : p₀ ∈ ofPi (2 * m) '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num), hv₀⟩
  have hlift : ContDiff ℝ ∞ (fun v ↦ ⟪liftSection s v, liftSection t v⟫_ℂ) :=
    ((innerCRBilin (α := α)).contDiff.comp (contDiff_liftSection s)).clm_apply
      (contDiff_liftSection t)
  have hsmooth : ContMDiffAt (torusModel (2 * m)) 𝓘(ℝ, ℂ) ∞
      (fun p ↦ ⟪liftSection s (localLift v₀ p), liftSection t (localLift v₀ p)⟫_ℂ) p₀ :=
    hlift.contMDiff.contMDiffAt.comp p₀
      ((contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀))
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ofPi_ball (2 * m) v₀).mem_nhds hp₀] with p hp
  rw [thetaInnerC_eq_inner (ofPi_localLift v₀ hp), toFun_eq_liftSection _ (ofPi_localLift v₀ hp),
    toFun_eq_liftSection _ (ofPi_localLift v₀ hp)]

/-- Metric compatibility of `∇^E` with the complex Hermitian inner product `thetaInnerC`. -/
theorem mvfderiv_thetaInnerC
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    mvfderiv (torusModel (2 * m)) (fun y ↦ thetaInnerC (s y) (t y)) x (X x) =
      thetaInnerC (thetaCovDeriv X hX s x) (t x) + thetaInnerC (s x) (thetaCovDeriv X hX t x) := by
  obtain ⟨v, rfl⟩ := surjective_ofPi (2 * m) x
  rw [mvfderiv_eq_fderiv_comp_ofPi (contMDiff_thetaInnerC s t)]
  let w : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  have hfun : (fun y ↦ thetaInnerC (s y) (t y)) ∘ ofPi (2 * m) =
      fun u ↦ ((innerCRBilin ∘ liftSection s) u) (liftSection t u) := funext fun u ↦ by
    rw [Function.comp_apply, thetaInnerC_eq_inner rfl, Function.comp_apply, innerCRBilin_apply]; rfl
  have hfd := (((innerCRBilin (α := α)).hasFDerivAt.comp v
    ((contDiff_liftSection s).differentiable (by simp) v).hasFDerivAt).clm_apply
    ((contDiff_liftSection t).differentiable (by simp) v).hasFDerivAt).fderiv
  rw [thetaInnerC_eq_inner rfl, thetaInnerC_eq_inner rfl, toFun_eq_liftSection _ rfl,
    toFun_eq_liftSection _ rfl, toFun_eq_liftSection _ rfl, toFun_eq_liftSection _ rfl]
  change fderiv ℝ ((fun y ↦ thetaInnerC (s y) (t y)) ∘ ofPi (2 * m)) v w =
    ⟪fderiv ℝ (liftSection s) v w + thetaConnForm m v w • liftSection s v, liftSection t v⟫_ℂ +
      ⟪liftSection s v, fderiv ℝ (liftSection t) v w + thetaConnForm m v w • liftSection t v⟫_ℂ
  rw [hfun, hfd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, innerCRBilin_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, star_thetaConnForm]
  ring

/-- Metric compatibility of `∇^E` with the real inner product `thetaInnerR`. -/
theorem mvfderiv_thetaInnerR
    (X : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    mvfderiv (torusModel (2 * m)) (fun y ↦ thetaInnerR (s y) (t y)) x (X x) =
      thetaInnerR (thetaCovDeriv X hX s x) (t x) + thetaInnerR (s x) (thetaCovDeriv X hX t x) := by
  have hre : (fun y ↦ thetaInnerR (s y) (t y)) = Complex.reCLM ∘ fun y ↦ thetaInnerC (s y) (t y) :=
    rfl
  rw [hre]
  have hcomp := mfderiv_comp x ((Complex.reCLM.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_thetaInnerC s t).mdifferentiable (by simp) x)
  have h1 := DFunLike.congr_fun hcomp (X x)
  rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, Complex.reCLM.fderiv] at h1
  change (mfderiv (torusModel (2 * m)) 𝓘(ℝ)
    (Complex.reCLM ∘ fun y ↦ thetaInnerC (s y) (t y)) x) (X x) = _
  rw [h1]
  change (mvfderiv (torusModel (2 * m)) (fun y ↦ thetaInnerC (s y) (t y)) x (X x)).re = _
  rw [mvfderiv_thetaInnerC X hX s t x, Complex.add_re]; rfl

private theorem fderiv_thetaCovDerivLift
    (Y : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (v w : Fin (2 * m) → ℝ) :
    fderiv ℝ (thetaCovDerivLift Y s) v w =
      fderiv ℝ (fderiv ℝ (liftSection s)) v w (Y (ofPi (2 * m) v)) +
        fderiv ℝ (liftSection s) v (fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v w) +
        (thetaConnForm m w (Y (ofPi (2 * m) v)) +
          thetaConnForm m v (fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v w)) •
          liftSection s v +
        thetaConnForm m v (Y (ofPi (2 * m) v)) • fderiv ℝ (liftSection s) v w := by
  have hs := contDiff_liftSection s
  have hY' := contDiff_liftVecField Y hY
  have h1 := ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v).hasFDerivAt.clm_apply
    (hY'.differentiable (by simp) v).hasFDerivAt
  have hconn := (thetaConnBilin m).hasFDerivAt.clm_apply
    (hY'.differentiable (by simp) v).hasFDerivAt
  have h2 := ((complexSmulCLM (α := α)).hasFDerivAt.comp v hconn).clm_apply
    (hs.differentiable (by simp) v).hasFDerivAt
  have hsum : HasFDerivAt (thetaCovDerivLift Y s) _ v := h1.add h2
  rw [hsum.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, complexSmulCLM_apply, thetaConnBilin_apply, add_smul]
  have hflip1 : ((fderiv ℝ (fderiv ℝ (liftSection s)) v).flip (Y (ofPi (2 * m) v))) w =
      fderiv ℝ (fderiv ℝ (liftSection s)) v w (Y (ofPi (2 * m) v)) := rfl
  have hflip2 : ((thetaConnBilin m).flip (Y (ofPi (2 * m) v))) w =
      thetaConnForm m w (Y (ofPi (2 * m) v)) := rfl
  have hconnv : thetaConnBilin m v (Y (ofPi (2 * m) v)) =
      thetaConnForm m v (Y (ofPi (2 * m) v)) := rfl
  rw [hflip1, hflip2, hconnv]
  abel

/-- Exact curvature identity for the unitary constant-curvature connection `∇^E`:
`([∇^E_X, ∇^E_Y] - ∇^E_{[X, Y]}) s = F^E(X, Y) • s`. -/
theorem thetaCovDeriv_commutator
    (X Y : (x : UnitAddTorus (Fin (2 * m))) → TangentSpace (torusModel (2 * m)) x)
    (hX : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% X))
    (hY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞ (T% Y))
    (hXY : ContMDiff (torusModel (2 * m)) (torusModel (2 * m)).tangent ∞
      (T% (VectorField.mlieBracket (torusModel (2 * m)) X Y)))
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ α, ThetaFiber m α⟯)
    (x : UnitAddTorus (Fin (2 * m))) :
    (thetaCovDeriv X hX (thetaCovDeriv Y hY s) -
      thetaCovDeriv Y hY (thetaCovDeriv X hX s) -
      thetaCovDeriv (VectorField.mlieBracket (torusModel (2 * m)) X Y) hXY s) x =
      thetaCurvForm m (X x) (Y x) • s x := by
  refine ThetaFiber.ext fun ⟨v, hv⟩ ↦ ?_
  rw [toFun_eq_liftSection _ hv, ThetaFiber.smul_complex_toFun, toFun_eq_liftSection _ hv]
  let Xv : Fin (2 * m) → ℝ := X (ofPi (2 * m) v)
  let Yv : Fin (2 * m) → ℝ := Y (ofPi (2 * m) v)
  let Bv : Fin (2 * m) → ℝ := VectorField.mlieBracket (torusModel (2 * m)) X Y (ofPi (2 * m) v)
  have hB : Bv = fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v Xv -
      fderiv ℝ (fun u ↦ (X (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v Yv :=
    mlieBracket_ofPi X Y hX hY v
  have hXY' := fderiv_thetaCovDerivLift Y hY s v Xv
  have hYX' := fderiv_thetaCovDerivLift X hX s v Yv
  have hsymm :
      fderiv ℝ (fderiv ℝ (liftSection s)) v Xv Yv =
        fderiv ℝ (fderiv ℝ (liftSection s)) v Yv Xv :=
    ((contDiff_liftSection s).contDiffAt.isSymmSndFDerivAt (by simp)).eq Xv Yv
  have hlin : thetaConnForm m v Bv =
      thetaConnForm m v (fderiv ℝ (fun u ↦ (Y (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v Xv) -
        thetaConnForm m v (fderiv ℝ (fun u ↦ (X (ofPi (2 * m) u) : Fin (2 * m) → ℝ)) v Yv) := by
    rw [hB]; exact map_sub (thetaConnBilin m v) _ _
  have hcomm : thetaConnForm m v Xv * thetaConnForm m v Yv =
      thetaConnForm m v Yv * thetaConnForm m v Xv := mul_comm _ _
  change (fderiv ℝ (thetaCovDerivLift Y s) v Xv +
        thetaConnForm m v Xv • (fderiv ℝ (liftSection s) v Yv +
          thetaConnForm m v Yv • liftSection s v)) -
      (fderiv ℝ (thetaCovDerivLift X s) v Yv +
        thetaConnForm m v Yv • (fderiv ℝ (liftSection s) v Xv +
          thetaConnForm m v Xv • liftSection s v)) -
      (fderiv ℝ (liftSection s) v Bv + thetaConnForm m v Bv • liftSection s v) =
    thetaCurvForm m (X x) (Y x) • liftSection s v
  rw [hXY', hYX', hsymm, hlin, hB, map_sub, smul_add, smul_add, add_smul, add_smul, sub_smul,
    ← mul_smul, ← mul_smul, hcomm, ← hv]
  change _ = thetaCurvForm m Xv Yv • liftSection s v
  rw [← thetaConnForm_sub_symm m Xv Yv, sub_smul]
  abel

end Connection

end PaperLib.TorusDirac
