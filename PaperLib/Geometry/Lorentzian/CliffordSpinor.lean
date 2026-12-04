module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Basic

/-!
# Lorentzian Clifford Representations, Dirac Pairings, and Null Positivity

This module develops the intrinsic algebraic and bundle-level framework of Lorentzian Clifford
representations, Hermitian Dirac pairings, null spinor projections, timelike spinor inner products,
null positivity, and the algebraic Dirac current on smooth manifolds equipped with a nondegenerate
symmetric metric `g : TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

* `PaperLib.Lorentzian.LorentzianCliffordRep`: bundle-level complex `N × N` Clifford representation
  satisfying `γ(u) γ(v) + γ(v) γ(u) = -2 g(u, v) I_N`, together with its universal lift
  `PaperLib.Lorentzian.LorentzianCliffordRep.toCliffordAlgebraHom`, nilpotency on null vectors, and
  involutivity on unit timelike vectors.
* `PaperLib.Lorentzian.LorentzianCliffordRep.nullProjPlus`,
  `PaperLib.Lorentzian.LorentzianCliffordRep.nullProjMinus`: complementary idempotent null spinor
  projections `Π_+ = (1 / 4) γ(Lbar) γ(L)` and `Π_- = (1 / 4) γ(L) γ(Lbar)` for a normalized null
  pair `(L, Lbar)` (`g(L, Lbar) = -2`), with their complete annihilation, absorption, and
  timelike-intertwining algebra.
* `PaperLib.Lorentzian.DiracPairing`, `PaperLib.Lorentzian.DiracPairing.posSpinorInner`:
  nondegenerate Hermitian Clifford-symmetric Dirac pairing `⟨ψ, φ⟩_D`, associated timelike spinor
  product `⟨ψ, φ⟩_T = ⟨ψ, γ(T) φ⟩_D`, self-adjointness and orthogonality of `Π_±` under
  `⟨·, ·⟩_T`, Pythagorean decomposition, and the null positivity identities
  `⟨ψ, γ(L) ψ⟩_D = 2 ⟨Π_+ ψ, Π_+ ψ⟩_T` and `⟨ψ, γ(Lbar) ψ⟩_D = 2 ⟨Π_- ψ, Π_- ψ⟩_T`.
* `PaperLib.Lorentzian.DiracPairing.diracCurrentCovector`,
  `PaperLib.Lorentzian.DiracPairing.diracCurrentAt`,
  `PaperLib.Lorentzian.DiracPairing.diracCurrent`: algebraic Dirac current vector field `J[ψ]`
  characterized by `g_x(J[ψ](x), v) = Re ⟨ψ(x), γ_x(v) ψ(x)⟩_D`, its uniqueness, quadratic
  scaling, and nonnegativity along normalized null pairs.
-/

public section

noncomputable section

open Bundle Matrix TauCeti.Manifold
open scoped ContDiff Manifold

namespace PaperLib.Lorentzian

/-! ### 1. Pointwise and Bundle-Level Lorentzian Clifford Representations -/

section CliffordAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth-manifold **Lorentzian Clifford representation** of spinor rank `N` over a
nondegenerate symmetric metric `g` assigns to each point `x : M` a real-linear map
`gamma x : T_x M → M_N(ℂ)` satisfying the Clifford anticommutation relation
`γ(u) γ(v) + γ(v) γ(u) = -2 g(u, v) I_N`. -/
structure LorentzianCliffordRep
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (N : ℕ) where
  /-- Fibrewise Clifford multiplication map `T_x M →ₗ[ℝ] M_N(ℂ)`. -/
  gamma (x : M) : TangentSpace I x →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ
  /-- Clifford anticommutation relation `γ(u) γ(v) + γ(v) γ(u) = -2 g(u, v) I_N`. -/
  clifford_rel (x : M) (u v : TangentSpace I x) :
    gamma x u * gamma x v + gamma x v * gamma x u =
      (-2 * (g x u v : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

namespace LorentzianCliffordRep

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  (rep : LorentzianCliffordRep g N)

/-- Squaring identity `γ(v)² = -g(v, v) I_N` for any tangent vector `v`. -/
theorem gamma_mul_self (x : M) (v : TangentSpace I x) :
    rep.gamma x v * rep.gamma x v = (-(g x v v : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h := rep.clifford_rel x v v
  have h2 : (2 : ℂ) • (rep.gamma x v * rep.gamma x v) =
      (2 : ℂ) • ((-(g x v v : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [two_smul, h, smul_smul]; congr 1; ring
  have hmul := congrArg ((2 : ℂ)⁻¹ • ·) h2
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul, one_smul] at hmul
  exact hmul

/-- Nilpotency of Clifford multiplication along any null vector (`g(v, v) = 0`). -/
theorem gamma_sq_eq_zero_of_null {x : M} {v : TangentSpace I x} (hv : g x v v = 0) :
    rep.gamma x v * rep.gamma x v = 0 := by
  rw [rep.gamma_mul_self, hv]; simp

/-- Involutivity `γ(v)² = I_N` along any unit timelike vector (`g(v, v) = -1`). -/
theorem gamma_sq_eq_one_of_unitTimelike {x : M} {v : TangentSpace I x} (hv : g x v v = -1) :
    rep.gamma x v * rep.gamma x v = 1 := by
  rw [rep.gamma_mul_self, hv]; simp

/-- Anti-involutivity `γ(v)² = -I_N` along any unit spacelike vector (`g(v, v) = 1`). -/
theorem gamma_sq_eq_neg_one_of_unitSpacelike {x : M} {v : TangentSpace I x} (hv : g x v v = 1) :
    rep.gamma x v * rep.gamma x v = -1 := by
  rw [rep.gamma_mul_self, hv]; simp

/-- Anticommutation `γ(u) γ(v) = -γ(v) γ(u)` for `g`-orthogonal tangent vectors. -/
theorem gamma_anticomm_of_ortho {x : M} {u v : TangentSpace I x} (huv : g x u v = 0) :
    rep.gamma x u * rep.gamma x v = -(rep.gamma x v * rep.gamma x u) := by
  have h := rep.clifford_rel x u v
  rw [huv] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Commutator identity `[γ(u) γ(v), γ(w)] = 2 g(u, w) γ(v) - 2 g(v, w) γ(u)`. -/
theorem gamma_mul_comm_gamma (x : M) (u v w : TangentSpace I x) :
    rep.gamma x u * rep.gamma x v * rep.gamma x w -
        rep.gamma x w * (rep.gamma x u * rep.gamma x v) =
      (2 * (g x u w : ℂ)) • rep.gamma x v - (2 * (g x v w : ℂ)) • rep.gamma x u := by
  have hvw : rep.gamma x v * rep.gamma x w =
      (-2 * (g x v w : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) - rep.gamma x w * rep.gamma x v :=
    eq_sub_of_add_eq (rep.clifford_rel x v w)
  have huw : rep.gamma x u * rep.gamma x w =
      (-2 * (g x u w : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) - rep.gamma x w * rep.gamma x u :=
    eq_sub_of_add_eq (rep.clifford_rel x u w)
  calc
    rep.gamma x u * rep.gamma x v * rep.gamma x w -
        rep.gamma x w * (rep.gamma x u * rep.gamma x v)
        = rep.gamma x u * (rep.gamma x v * rep.gamma x w) -
          rep.gamma x w * rep.gamma x u * rep.gamma x v := by simp only [Matrix.mul_assoc]
    _ = rep.gamma x u * ((-2 * (g x v w : ℂ)) • 1 - rep.gamma x w * rep.gamma x v) -
          rep.gamma x w * rep.gamma x u * rep.gamma x v := by rw [hvw]
    _ = (-2 * (g x v w : ℂ)) • rep.gamma x u -
          (rep.gamma x u * rep.gamma x w) * rep.gamma x v -
          rep.gamma x w * rep.gamma x u * rep.gamma x v := by
            simp only [mul_sub, mul_smul_comm, mul_one, Matrix.mul_assoc]
    _ = (-2 * (g x v w : ℂ)) • rep.gamma x u -
          ((-2 * (g x u w : ℂ)) • 1 - rep.gamma x w * rep.gamma x u) * rep.gamma x v -
          rep.gamma x w * rep.gamma x u * rep.gamma x v := by rw [huw]
    _ = (2 * (g x u w : ℂ)) • rep.gamma x v - (2 * (g x v w : ℂ)) • rep.gamma x u := by
            simp only [sub_mul, smul_mul_assoc, one_mul, neg_mul, neg_smul]
            abel

/-- Universal real-algebra homomorphism from the pointwise Clifford algebra of `-(g x)` into
`M_N(ℂ)` induced by `rep.gamma x`. -/
def toCliffordAlgebraHom (x : M) :
    CliffordAlgebra (-(g x).toBilinForm.toQuadraticMap) →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  CliffordAlgebra.lift (-(g x).toBilinForm.toQuadraticMap)
    ⟨rep.gamma x, fun v ↦ by
      rw [rep.gamma_mul_self]
      change (-(g x v v : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) =
        algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) (-(g x v v))
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      simp [Matrix.one_apply]⟩

/-- Evaluation of `toCliffordAlgebraHom` on generators of the Clifford algebra. -/
@[simp]
theorem toCliffordAlgebraHom_ι (x : M) (v : TangentSpace I x) :
    rep.toCliffordAlgebraHom x (CliffordAlgebra.ι _ v) = rep.gamma x v := by
  rw [toCliffordAlgebraHom, CliffordAlgebra.lift_ι_apply]

/-! #### Null Spinor Projections -/

/-- The positive null spinor projection `Π_+ = (1 / 4) γ(Lbar) γ(L)` associated with a pair of
tangent vectors `(L, Lbar)` at `x`. -/
def nullProjPlus (x : M) (L Lbar : TangentSpace I x) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 4 : ℂ) • (rep.gamma x Lbar * rep.gamma x L)

/-- The negative null spinor projection `Π_- = (1 / 4) γ(L) γ(Lbar)` associated with a pair of
tangent vectors `(L, Lbar)` at `x`. -/
def nullProjMinus (x : M) (L Lbar : TangentSpace I x) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 4 : ℂ) • (rep.gamma x L * rep.gamma x Lbar)

/-- Unfolding lemma for `nullProjPlus`. -/
theorem nullProjPlus_def (x : M) (L Lbar : TangentSpace I x) :
    rep.nullProjPlus x L Lbar = (1 / 4 : ℂ) • (rep.gamma x Lbar * rep.gamma x L) := by rfl

/-- Unfolding lemma for `nullProjMinus`. -/
theorem nullProjMinus_def (x : M) (L Lbar : TangentSpace I x) :
    rep.nullProjMinus x L Lbar = (1 / 4 : ℂ) • (rep.gamma x L * rep.gamma x Lbar) := by rfl

/-- Complementary resolution of the identity `Π_+ + Π_- = I_N` whenever `g(L, Lbar) = -2`. -/
theorem nullProjPlus_add_nullProjMinus {x : M} {L Lbar : TangentSpace I x}
    (hpair : g x L Lbar = -2) :
    rep.nullProjPlus x L Lbar + rep.nullProjMinus x L Lbar = 1 := by
  rw [nullProjPlus_def, nullProjMinus_def, ← smul_add, add_comm, rep.clifford_rel, hpair]
  rw [smul_smul]
  have h1 : (1 / 4 : ℂ) * (-2 * ((-2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [h1, one_smul]

/-- Orthogonality `Π_+ Π_- = 0` for a null vector `L`. -/
theorem nullProjPlus_mul_nullProjMinus {x : M} {L Lbar : TangentSpace I x} (hL : g x L L = 0) :
    rep.nullProjPlus x L Lbar * rep.nullProjMinus x L Lbar = 0 := by
  rw [nullProjPlus_def, nullProjMinus_def, smul_mul_assoc, mul_smul_comm]
  have hmul : rep.gamma x Lbar * rep.gamma x L * (rep.gamma x L * rep.gamma x Lbar) =
      rep.gamma x Lbar * (rep.gamma x L * rep.gamma x L) * rep.gamma x Lbar := by
    simp only [Matrix.mul_assoc]
  rw [hmul, rep.gamma_sq_eq_zero_of_null hL]
  simp

/-- Orthogonality `Π_- Π_+ = 0` for a null vector `Lbar`. -/
theorem nullProjMinus_mul_nullProjPlus {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) :
    rep.nullProjMinus x L Lbar * rep.nullProjPlus x L Lbar = 0 := by
  rw [nullProjPlus_def, nullProjMinus_def, smul_mul_assoc, mul_smul_comm]
  have hmul : rep.gamma x L * rep.gamma x Lbar * (rep.gamma x Lbar * rep.gamma x L) =
      rep.gamma x L * (rep.gamma x Lbar * rep.gamma x Lbar) * rep.gamma x L := by
    simp only [Matrix.mul_assoc]
  rw [hmul, rep.gamma_sq_eq_zero_of_null hLbar]
  simp

/-- Idempotence `Π_+² = Π_+` for a normalized null pair `(L, Lbar)`. -/
theorem nullProjPlus_idem {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjPlus x L Lbar * rep.nullProjPlus x L Lbar = rep.nullProjPlus x L Lbar := by
  have hsum := rep.nullProjPlus_add_nullProjMinus hpair
  have hmul := congrArg (rep.nullProjPlus x L Lbar * ·) hsum
  rw [mul_add, mul_one, rep.nullProjPlus_mul_nullProjMinus hL, add_zero] at hmul
  exact hmul

/-- Idempotence `Π_-² = Π_-` for a normalized null pair `(L, Lbar)`. -/
theorem nullProjMinus_idem {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjMinus x L Lbar * rep.nullProjMinus x L Lbar = rep.nullProjMinus x L Lbar := by
  have hsum := rep.nullProjPlus_add_nullProjMinus hpair
  have hmul := congrArg (rep.nullProjMinus x L Lbar * ·) hsum
  rw [mul_add, mul_one, rep.nullProjMinus_mul_nullProjPlus hLbar, zero_add] at hmul
  exact hmul

/-- Left annihilation `γ(Lbar) Π_+ = 0`. -/
theorem gamma_Lbar_mul_nullProjPlus {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) :
    rep.gamma x Lbar * rep.nullProjPlus x L Lbar = 0 := by
  rw [nullProjPlus_def, mul_smul_comm, ← Matrix.mul_assoc,
    rep.gamma_sq_eq_zero_of_null hLbar, zero_mul, smul_zero]

/-- Right annihilation `Π_+ γ(L) = 0`. -/
theorem nullProjPlus_mul_gamma_L {x : M} {L Lbar : TangentSpace I x} (hL : g x L L = 0) :
    rep.nullProjPlus x L Lbar * rep.gamma x L = 0 := by
  rw [nullProjPlus_def, smul_mul_assoc, Matrix.mul_assoc,
    rep.gamma_sq_eq_zero_of_null hL, mul_zero, smul_zero]

/-- Left annihilation `γ(L) Π_- = 0`. -/
theorem gamma_L_mul_nullProjMinus {x : M} {L Lbar : TangentSpace I x} (hL : g x L L = 0) :
    rep.gamma x L * rep.nullProjMinus x L Lbar = 0 := by
  rw [nullProjMinus_def, mul_smul_comm, ← Matrix.mul_assoc,
    rep.gamma_sq_eq_zero_of_null hL, zero_mul, smul_zero]

/-- Right annihilation `Π_- γ(Lbar) = 0`. -/
theorem nullProjMinus_mul_gamma_Lbar {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) :
    rep.nullProjMinus x L Lbar * rep.gamma x Lbar = 0 := by
  rw [nullProjMinus_def, smul_mul_assoc, Matrix.mul_assoc,
    rep.gamma_sq_eq_zero_of_null hLbar, mul_zero, smul_zero]

/-- Absorption identity `γ(L) Π_+ = γ(L)` for a normalized null pair. -/
theorem gamma_L_mul_nullProjPlus {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hpair : g x L Lbar = -2) :
    rep.gamma x L * rep.nullProjPlus x L Lbar = rep.gamma x L := by
  have h := congrArg (rep.gamma x L * ·) (rep.nullProjPlus_add_nullProjMinus hpair)
  rw [mul_add, mul_one, rep.gamma_L_mul_nullProjMinus hL, add_zero] at h
  exact h

/-- Absorption identity `Π_- γ(L) = γ(L)` for a normalized null pair. -/
theorem nullProjMinus_mul_gamma_L {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjMinus x L Lbar * rep.gamma x L = rep.gamma x L := by
  have h := congrArg (· * rep.gamma x L) (rep.nullProjPlus_add_nullProjMinus hpair)
  rw [add_mul, one_mul, rep.nullProjPlus_mul_gamma_L hL, zero_add] at h
  exact h

/-- Absorption identity `γ(Lbar) Π_- = γ(Lbar)` for a normalized null pair. -/
theorem gamma_Lbar_mul_nullProjMinus {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.gamma x Lbar * rep.nullProjMinus x L Lbar = rep.gamma x Lbar := by
  have h := congrArg (rep.gamma x Lbar * ·) (rep.nullProjPlus_add_nullProjMinus hpair)
  rw [mul_add, mul_one, rep.gamma_Lbar_mul_nullProjPlus hLbar, zero_add] at h
  exact h

/-- Absorption identity `Π_+ γ(Lbar) = γ(Lbar)` for a normalized null pair. -/
theorem nullProjPlus_mul_gamma_Lbar {x : M} {L Lbar : TangentSpace I x}
    (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjPlus x L Lbar * rep.gamma x Lbar = rep.gamma x Lbar := by
  have h := congrArg (· * rep.gamma x Lbar) (rep.nullProjPlus_add_nullProjMinus hpair)
  rw [add_mul, one_mul, rep.nullProjMinus_mul_gamma_Lbar hLbar, add_zero] at h
  exact h

/-- Action of the unit timelike vector `T = (1 / 2) • (L + Lbar)` on the left of `Π_+`:
`γ(T) Π_+ = (1 / 2) γ(L)`. -/
theorem gamma_timelike_mul_nullProjPlus {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.gamma x ((1 / 2 : ℝ) • (L + Lbar)) * rep.nullProjPlus x L Lbar =
      (1 / 2 : ℂ) • rep.gamma x L := by
  rw [map_smul, map_add, smul_mul_assoc, add_mul,
    rep.gamma_L_mul_nullProjPlus hL hpair, rep.gamma_Lbar_mul_nullProjPlus hLbar, add_zero]
  ext i j; simp [Complex.real_smul]

/-- Action of `T = (1 / 2) • (L + Lbar)` on the left of `Π_-`:
`γ(T) Π_- = (1 / 2) γ(Lbar)`. -/
theorem gamma_timelike_mul_nullProjMinus {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.gamma x ((1 / 2 : ℝ) • (L + Lbar)) * rep.nullProjMinus x L Lbar =
      (1 / 2 : ℂ) • rep.gamma x Lbar := by
  rw [map_smul, map_add, smul_mul_assoc, add_mul,
    rep.gamma_L_mul_nullProjMinus hL, rep.gamma_Lbar_mul_nullProjMinus hLbar hpair, zero_add]
  ext i j; simp [Complex.real_smul]

/-- Action of `T = (1 / 2) • (L + Lbar)` on the right of `Π_+`:
`Π_+ γ(T) = (1 / 2) γ(Lbar)`. -/
theorem nullProjPlus_mul_gamma_timelike {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjPlus x L Lbar * rep.gamma x ((1 / 2 : ℝ) • (L + Lbar)) =
      (1 / 2 : ℂ) • rep.gamma x Lbar := by
  rw [map_smul, map_add, mul_smul_comm, mul_add,
    rep.nullProjPlus_mul_gamma_L hL, rep.nullProjPlus_mul_gamma_Lbar hLbar hpair, zero_add]
  ext i j; simp [Complex.real_smul]

/-- Action of `T = (1 / 2) • (L + Lbar)` on the right of `Π_-`:
`Π_- γ(T) = (1 / 2) γ(L)`. -/
theorem nullProjMinus_mul_gamma_timelike {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2) :
    rep.nullProjMinus x L Lbar * rep.gamma x ((1 / 2 : ℝ) • (L + Lbar)) =
      (1 / 2 : ℂ) • rep.gamma x L := by
  rw [map_smul, map_add, mul_smul_comm, mul_add,
    rep.nullProjMinus_mul_gamma_L hL hpair, rep.nullProjMinus_mul_gamma_Lbar hLbar, add_zero]
  ext i j; simp [Complex.real_smul]

end LorentzianCliffordRep

/-! ### 2. Hermitian Dirac Pairing, Positive Timelike Spinor Product, and Null Positivity -/

/-- A nondegenerate Hermitian **Dirac pairing** compatible with a Lorentzian Clifford
representation `rep`: sesquilinear (conjugate-linear in the first slot, complex-linear in the
second slot), Hermitian (`star ⟨ψ, φ⟩_D = ⟨φ, ψ⟩_D`), nondegenerate, and symmetric with respect
to Clifford multiplication (`⟨γ(v) ψ, φ⟩_D = ⟨ψ, γ(v) φ⟩_D`). -/
structure DiracPairing {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
    (rep : LorentzianCliffordRep g N) where
  /-- Pointwise Hermitian Dirac pairing `⟨ψ, φ⟩_D`. -/
  pairing (x : M) (ψ φ : Fin N → ℂ) : ℂ
  /-- Additivity in the second argument. -/
  map_add_right (x : M) (ψ φ₁ φ₂ : Fin N → ℂ) :
    pairing x ψ (φ₁ + φ₂) = pairing x ψ φ₁ + pairing x ψ φ₂
  /-- Complex homogeneity in the second argument. -/
  map_smul_right (x : M) (c : ℂ) (ψ φ : Fin N → ℂ) :
    pairing x ψ (c • φ) = c * pairing x ψ φ
  /-- Hermitian conjugate symmetry `star ⟨ψ, φ⟩_D = ⟨φ, ψ⟩_D`. -/
  conj_symm (x : M) (ψ φ : Fin N → ℂ) : star (pairing x ψ φ) = pairing x φ ψ
  /-- Left nondegeneracy of the pairing. -/
  nondegenerate (x : M) (ψ : Fin N → ℂ) : (∀ φ, pairing x ψ φ = 0) → ψ = 0
  /-- Clifford symmetry `⟨γ(v) ψ, φ⟩_D = ⟨ψ, γ(v) φ⟩_D`. -/
  gamma_symm (x : M) (v : TangentSpace I x) (ψ φ : Fin N → ℂ) :
    pairing x (rep.gamma x v *ᵥ ψ) φ = pairing x ψ (rep.gamma x v *ᵥ φ)

namespace DiracPairing

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {N : ℕ}
  {rep : LorentzianCliffordRep g N} (P : DiracPairing rep)

/-- Additivity of the Dirac pairing in the first argument. -/
theorem map_add_left (x : M) (ψ₁ ψ₂ φ : Fin N → ℂ) :
    P.pairing x (ψ₁ + ψ₂) φ = P.pairing x ψ₁ φ + P.pairing x ψ₂ φ := by
  rw [← P.conj_symm x φ (ψ₁ + ψ₂), P.map_add_right, star_add, P.conj_symm, P.conj_symm]

/-- Conjugate-linearity of the Dirac pairing in the first argument. -/
theorem map_smul_left (x : M) (c : ℂ) (ψ φ : Fin N → ℂ) :
    P.pairing x (c • ψ) φ = star c * P.pairing x ψ φ := by
  rw [← P.conj_symm x φ (c • ψ), P.map_smul_right, star_mul', P.conj_symm, mul_comm]

/-- Right zero annihilation of the Dirac pairing. -/
@[simp]
theorem map_zero_right (x : M) (ψ : Fin N → ℂ) : P.pairing x ψ 0 = 0 := by
  have h := P.map_smul_right x 0 ψ 0
  simpa only [zero_smul, zero_mul] using h

/-- Left zero annihilation of the Dirac pairing. -/
@[simp]
theorem map_zero_left (x : M) (φ : Fin N → ℂ) : P.pairing x 0 φ = 0 := by
  rw [← P.conj_symm x φ 0, P.map_zero_right, star_zero]

/-- Negation in the second argument of the Dirac pairing. -/
theorem map_neg_right (x : M) (ψ φ : Fin N → ℂ) :
    P.pairing x ψ (-φ) = -P.pairing x ψ φ := by
  simpa only [neg_one_smul, neg_mul, one_mul] using P.map_smul_right x (-1) ψ φ

/-- Negation in the first argument of the Dirac pairing. -/
theorem map_neg_left (x : M) (ψ φ : Fin N → ℂ) :
    P.pairing x (-ψ) φ = -P.pairing x ψ φ := by
  simpa only [neg_one_smul, star_neg, star_one, neg_mul, one_mul] using
    P.map_smul_left x (-1) ψ φ

/-- Subtraction in the second argument of the Dirac pairing. -/
theorem map_sub_right (x : M) (ψ φ₁ φ₂ : Fin N → ℂ) :
    P.pairing x ψ (φ₁ - φ₂) = P.pairing x ψ φ₁ - P.pairing x ψ φ₂ := by
  rw [sub_eq_add_neg, P.map_add_right, P.map_neg_right, sub_eq_add_neg]

/-- Subtraction in the first argument of the Dirac pairing. -/
theorem map_sub_left (x : M) (ψ₁ ψ₂ φ : Fin N → ℂ) :
    P.pairing x (ψ₁ - ψ₂) φ = P.pairing x ψ₁ φ - P.pairing x ψ₂ φ := by
  rw [sub_eq_add_neg, P.map_add_left, P.map_neg_left, sub_eq_add_neg]

/-- Finite-sum linearity in the second argument of the Dirac pairing. -/
theorem map_sum_right {ι : Type*} (s : Finset ι) (x : M) (ψ : Fin N → ℂ)
    (φ : ι → Fin N → ℂ) :
    P.pairing x ψ (∑ i ∈ s, φ i) = ∑ i ∈ s, P.pairing x ψ (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, P.map_add_right, ih]

/-- Finite-sum additivity in the first argument of the Dirac pairing. -/
theorem map_sum_left {ι : Type*} (s : Finset ι) (x : M) (ψ : ι → Fin N → ℂ)
    (φ : Fin N → ℂ) :
    P.pairing x (∑ i ∈ s, ψ i) φ = ∑ i ∈ s, P.pairing x (ψ i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, P.map_add_left, ih]

/-- Real homogeneity in the second argument of the Dirac pairing. -/
theorem map_real_smul_right (x : M) (r : ℝ) (ψ φ : Fin N → ℂ) :
    P.pairing x ψ (r • φ) = (r : ℂ) * P.pairing x ψ φ := by
  have h : r • φ = (r : ℂ) • φ := by ext i; simp [Complex.real_smul]
  rw [h, P.map_smul_right]

/-- Right nondegeneracy of the Dirac pairing. -/
theorem nondegenerate_right (x : M) (φ : Fin N → ℂ) (h : ∀ ψ, P.pairing x ψ φ = 0) :
    φ = 0 := by
  refine P.nondegenerate x φ fun ψ ↦ ?_
  rw [← P.conj_symm x ψ φ, h ψ, star_zero]

/-- Diagonal values of the Hermitian Dirac pairing are real (`Im ⟨ψ, ψ⟩_D = 0`). -/
theorem pairing_self_im_eq_zero (x : M) (ψ : Fin N → ℂ) : (P.pairing x ψ ψ).im = 0 := by
  have h := congrArg Complex.im (P.conj_symm x ψ ψ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Diagonal values of the Dirac pairing equal their real part. -/
theorem pairing_self_eq_re (x : M) (ψ : Fin N → ℂ) :
    P.pairing x ψ ψ = ((P.pairing x ψ ψ).re : ℂ) :=
  Complex.ext rfl (P.pairing_self_im_eq_zero x ψ)

/-- Under the Dirac pairing, `Π_+` and `Π_-` are mutual adjoints:
`⟨Π_+ ψ, φ⟩_D = ⟨ψ, Π_- φ⟩_D`. -/
theorem pairing_nullProjPlus_left (x : M) (L Lbar : TangentSpace I x) (ψ φ : Fin N → ℂ) :
    P.pairing x (rep.nullProjPlus x L Lbar *ᵥ ψ) φ =
      P.pairing x ψ (rep.nullProjMinus x L Lbar *ᵥ φ) := by
  rw [LorentzianCliffordRep.nullProjPlus_def, LorentzianCliffordRep.nullProjMinus_def,
    Matrix.smul_mulVec, Matrix.smul_mulVec, P.map_smul_left, P.map_smul_right]
  have hstar : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, P.gamma_symm, P.gamma_symm]

/-- Under the Dirac pairing, `⟨Π_- ψ, φ⟩_D = ⟨ψ, Π_+ φ⟩_D`. -/
theorem pairing_nullProjMinus_left (x : M) (L Lbar : TangentSpace I x) (ψ φ : Fin N → ℂ) :
    P.pairing x (rep.nullProjMinus x L Lbar *ᵥ ψ) φ =
      P.pairing x ψ (rep.nullProjPlus x L Lbar *ᵥ φ) := by
  rw [← P.conj_symm x φ (rep.nullProjMinus x L Lbar *ᵥ ψ),
    ← P.pairing_nullProjPlus_left x L Lbar φ ψ, P.conj_symm]

/-- The timelike spinor inner product `⟨ψ, φ⟩_T := ⟨ψ, γ(T) φ⟩_D` determined by a tangent vector
`T ∈ T_x M`. -/
def posSpinorInner (x : M) (T : TangentSpace I x) (ψ φ : Fin N → ℂ) : ℂ :=
  P.pairing x ψ (rep.gamma x T *ᵥ φ)

/-- Unfolding lemma for `posSpinorInner`. -/
theorem posSpinorInner_def (x : M) (T : TangentSpace I x) (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x T ψ φ = P.pairing x ψ (rep.gamma x T *ᵥ φ) := by rfl

/-- Hermitian symmetry `star ⟨ψ, φ⟩_T = ⟨φ, ψ⟩_T` for any tangent vector `T`. -/
theorem posSpinorInner_conjSymm (x : M) (T : TangentSpace I x) (ψ φ : Fin N → ℂ) :
    star (P.posSpinorInner x T ψ φ) = P.posSpinorInner x T φ ψ := by
  rw [posSpinorInner_def, P.conj_symm, P.gamma_symm, ← posSpinorInner_def]

/-- Additivity of `posSpinorInner` in the second argument. -/
theorem posSpinorInner_add_right (x : M) (T : TangentSpace I x) (ψ φ₁ φ₂ : Fin N → ℂ) :
    P.posSpinorInner x T ψ (φ₁ + φ₂) =
      P.posSpinorInner x T ψ φ₁ + P.posSpinorInner x T ψ φ₂ := by
  simp only [posSpinorInner_def, Matrix.mulVec_add, P.map_add_right]

/-- Additivity of `posSpinorInner` in the first argument. -/
theorem posSpinorInner_add_left (x : M) (T : TangentSpace I x) (ψ₁ ψ₂ φ : Fin N → ℂ) :
    P.posSpinorInner x T (ψ₁ + ψ₂) φ =
      P.posSpinorInner x T ψ₁ φ + P.posSpinorInner x T ψ₂ φ := by
  simp only [posSpinorInner_def, P.map_add_left]

/-- Complex homogeneity of `posSpinorInner` in the second argument. -/
theorem posSpinorInner_smul_right (x : M) (T : TangentSpace I x) (c : ℂ) (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x T ψ (c • φ) = c * P.posSpinorInner x T ψ φ := by
  simp only [posSpinorInner_def, Matrix.mulVec_smul, P.map_smul_right]

/-- Conjugate-linearity of `posSpinorInner` in the first argument. -/
theorem posSpinorInner_smul_left (x : M) (T : TangentSpace I x) (c : ℂ) (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x T (c • ψ) φ = star c * P.posSpinorInner x T ψ φ := by
  simp only [posSpinorInner_def, P.map_smul_left]

/-- Diagonal values of `posSpinorInner` are real (`Im ⟨ψ, ψ⟩_T = 0`). -/
theorem posSpinorInner_self_im_eq_zero (x : M) (T : TangentSpace I x) (ψ : Fin N → ℂ) :
    (P.posSpinorInner x T ψ ψ).im = 0 := by
  have h := congrArg Complex.im (P.posSpinorInner_conjSymm x T ψ ψ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Self-adjointness of `Π_+` with respect to `⟨·, ·⟩_T` for `T = (1 / 2) • (L + Lbar)`. -/
theorem posSpinorInner_nullProjPlus_selfAdjoint {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) (rep.nullProjPlus x L Lbar *ᵥ ψ) φ =
      P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) ψ (rep.nullProjPlus x L Lbar *ᵥ φ) := by
  rw [posSpinorInner_def, posSpinorInner_def, P.pairing_nullProjPlus_left,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    rep.nullProjMinus_mul_gamma_timelike hL hLbar hpair,
    rep.gamma_timelike_mul_nullProjPlus hL hLbar hpair]

/-- Self-adjointness of `Π_-` with respect to `⟨·, ·⟩_T` for `T = (1 / 2) • (L + Lbar)`. -/
theorem posSpinorInner_nullProjMinus_selfAdjoint {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) (rep.nullProjMinus x L Lbar *ᵥ ψ) φ =
      P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) ψ (rep.nullProjMinus x L Lbar *ᵥ φ) := by
  rw [posSpinorInner_def, posSpinorInner_def, P.pairing_nullProjMinus_left,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    rep.nullProjPlus_mul_gamma_timelike hL hLbar hpair,
    rep.gamma_timelike_mul_nullProjMinus hL hLbar hpair]

/-- Orthogonality `⟨Π_+ ψ, Π_- φ⟩_T = 0` for `T = (1 / 2) • (L + Lbar)`. -/
theorem posSpinorInner_nullProjPlus_nullProjMinus {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ φ : Fin N → ℂ) :
    P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
      (rep.nullProjPlus x L Lbar *ᵥ ψ) (rep.nullProjMinus x L Lbar *ᵥ φ) = 0 := by
  rw [P.posSpinorInner_nullProjPlus_selfAdjoint hL hLbar hpair, Matrix.mulVec_mulVec,
    rep.nullProjPlus_mul_nullProjMinus hL, Matrix.zero_mulVec, posSpinorInner_def,
    Matrix.mulVec_zero, P.map_zero_right]

/-- Pythagorean decomposition `⟨ψ, ψ⟩_T = ⟨Π_+ ψ, Π_+ ψ⟩_T + ⟨Π_- ψ, Π_- ψ⟩_T`. -/
theorem posSpinorInner_pythagoras {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ : Fin N → ℂ) :
    P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) ψ ψ =
      P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
          (rep.nullProjPlus x L Lbar *ᵥ ψ) (rep.nullProjPlus x L Lbar *ᵥ ψ) +
        P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
          (rep.nullProjMinus x L Lbar *ᵥ ψ) (rep.nullProjMinus x L Lbar *ᵥ ψ) := by
  let T := (1 / 2 : ℝ) • (L + Lbar)
  have hdecomp : ψ = rep.nullProjPlus x L Lbar *ᵥ ψ + rep.nullProjMinus x L Lbar *ᵥ ψ := by
    rw [← Matrix.add_mulVec, rep.nullProjPlus_add_nullProjMinus hpair, Matrix.one_mulVec]
  have h12 : P.posSpinorInner x T
      (rep.nullProjPlus x L Lbar *ᵥ ψ) (rep.nullProjMinus x L Lbar *ᵥ ψ) = 0 :=
    P.posSpinorInner_nullProjPlus_nullProjMinus hL hLbar hpair ψ ψ
  have h21 : P.posSpinorInner x T
      (rep.nullProjMinus x L Lbar *ᵥ ψ) (rep.nullProjPlus x L Lbar *ᵥ ψ) = 0 := by
    rw [← P.posSpinorInner_conjSymm, h12, star_zero]
  conv_lhs => rw [hdecomp]
  rw [P.posSpinorInner_add_left, P.posSpinorInner_add_right, P.posSpinorInner_add_right,
    h12, h21, add_zero, zero_add]

/-- Exact null-flux identity `⟨ψ, γ(L) ψ⟩_D = 2 ⟨Π_+ ψ, Π_+ ψ⟩_T` for `T = (1 / 2) • (L + Lbar)`.
-/
theorem diracCurrentPairing_null_left {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ : Fin N → ℂ) :
    P.pairing x ψ (rep.gamma x L *ᵥ ψ) =
      2 * P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
        (rep.nullProjPlus x L Lbar *ᵥ ψ) (rep.nullProjPlus x L Lbar *ᵥ ψ) := by
  rw [posSpinorInner_def, Matrix.mulVec_mulVec,
    rep.gamma_timelike_mul_nullProjPlus hL hLbar hpair, Matrix.smul_mulVec, P.map_smul_right,
    P.pairing_nullProjPlus_left, Matrix.mulVec_mulVec,
    rep.nullProjMinus_mul_gamma_L hL hpair]
  ring

/-- Exact null-flux identity `⟨ψ, γ(Lbar) ψ⟩_D = 2 ⟨Π_- ψ, Π_- ψ⟩_T` for
`T = (1 / 2) • (L + Lbar)`. -/
theorem diracCurrentPairing_null_right {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (ψ : Fin N → ℂ) :
    P.pairing x ψ (rep.gamma x Lbar *ᵥ ψ) =
      2 * P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
        (rep.nullProjMinus x L Lbar *ᵥ ψ) (rep.nullProjMinus x L Lbar *ᵥ ψ) := by
  rw [posSpinorInner_def, Matrix.mulVec_mulVec,
    rep.gamma_timelike_mul_nullProjMinus hL hLbar hpair, Matrix.smul_mulVec, P.map_smul_right,
    P.pairing_nullProjMinus_left, Matrix.mulVec_mulVec,
    rep.nullProjPlus_mul_gamma_Lbar hLbar hpair]
  ring

/-- **Null positivity of the Dirac current pairing**: when `T = (1 / 2) • (L + Lbar)` is the
associated unit timelike vector of a normalized null pair `(L, Lbar)` and `⟨·, ·⟩_T` is positive
semidefinite, both null flux densities equal `2 ⟨Π_± ψ, Π_± ψ⟩_T` and have nonnegative real
part. -/
theorem diracCurrentPairing_null_pos {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (hpos : ∀ φ : Fin N → ℂ, 0 ≤ (P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) φ φ).re)
    (ψ : Fin N → ℂ) :
    P.pairing x ψ (rep.gamma x L *ᵥ ψ) =
        2 * P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
          (rep.nullProjPlus x L Lbar *ᵥ ψ) (rep.nullProjPlus x L Lbar *ᵥ ψ) ∧
      P.pairing x ψ (rep.gamma x Lbar *ᵥ ψ) =
        2 * P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar))
          (rep.nullProjMinus x L Lbar *ᵥ ψ) (rep.nullProjMinus x L Lbar *ᵥ ψ) ∧
      0 ≤ (P.pairing x ψ (rep.gamma x L *ᵥ ψ)).re ∧
      0 ≤ (P.pairing x ψ (rep.gamma x Lbar *ᵥ ψ)).re := by
  have h1 := P.diracCurrentPairing_null_left hL hLbar hpair ψ
  have h2 := P.diracCurrentPairing_null_right hL hLbar hpair ψ
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hpos (rep.nullProjPlus x L Lbar *ᵥ ψ)]
  · rw [h2, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hpos (rep.nullProjMinus x L Lbar *ᵥ ψ)]

/-! ### 3. Algebraic Dirac Current -/

/-- Pointwise covector `v ↦ Re ⟨u, γ_x(v) u⟩_D` associated with a spinor `u ∈ ℂ^N` at `x`. -/
def diracCurrentCovector (x : M) (u : Fin N → ℂ) : Module.Dual ℝ (TangentSpace I x) where
  toFun v := (P.pairing x u (rep.gamma x v *ᵥ u)).re
  map_add' v₁ v₂ := by rw [map_add, Matrix.add_mulVec, P.map_add_right, Complex.add_re]
  map_smul' r v := by
    have hsm : rep.gamma x (r • v) *ᵥ u = (r : ℂ) • (rep.gamma x v *ᵥ u) := by
      rw [map_smul]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsm, P.map_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, RingHom.id_apply, smul_eq_mul]

/-- Evaluation of `diracCurrentCovector`. -/
@[simp]
theorem diracCurrentCovector_apply (x : M) (u : Fin N → ℂ) (v : TangentSpace I x) :
    P.diracCurrentCovector x u v = (P.pairing x u (rep.gamma x v *ᵥ u)).re := by rfl

section FiniteDimCurrent

variable [FiniteDimensional ℝ E]

/-- Pointwise **Dirac current** vector `J_x[u] ∈ T_x M` uniquely characterized by
`g_x(J_x[u], v) = Re ⟨u, γ_x(v) u⟩_D`. -/
def diracCurrentAt (x : M) (u : Fin N → ℂ) : TangentSpace I x :=
  g.sharp x (P.diracCurrentCovector x u)

/-- Unfolding lemma for `diracCurrentAt`. -/
theorem diracCurrentAt_def (x : M) (u : Fin N → ℂ) :
    P.diracCurrentAt x u = g.sharp x (P.diracCurrentCovector x u) := by rfl

/-- Metric characterization of `diracCurrentAt`. -/
@[simp]
theorem apply_diracCurrentAt (x : M) (u : Fin N → ℂ) (v : TangentSpace I x) :
    g x (P.diracCurrentAt x u) v = (P.pairing x u (rep.gamma x v *ᵥ u)).re := by
  rw [diracCurrentAt_def, g.apply_sharp_apply, diracCurrentCovector_apply]

/-- The **Dirac current** vector field `J[ψ](x) ∈ T_x M` of a spinor field `ψ`, characterized by
`g_x(J[ψ](x), v) = Re ⟨ψ(x), γ_x(v) ψ(x)⟩_D`. -/
def diracCurrent (ψ : M → Fin N → ℂ) (x : M) : TangentSpace I x :=
  P.diracCurrentAt x (ψ x)

/-- Unfolding lemma for `diracCurrent`. -/
theorem diracCurrent_def (ψ : M → Fin N → ℂ) (x : M) :
    P.diracCurrent ψ x = P.diracCurrentAt x (ψ x) := by rfl

/-- Metric pairing of the Dirac current with any tangent vector `v`:
`g_x(J[ψ](x), v) = Re ⟨ψ(x), γ_x(v) ψ(x)⟩_D`. -/
@[simp]
theorem apply_diracCurrent (ψ : M → Fin N → ℂ) (x : M) (v : TangentSpace I x) :
    g x (P.diracCurrent ψ x) v = (P.pairing x (ψ x) (rep.gamma x v *ᵥ ψ x)).re :=
  P.apply_diracCurrentAt x (ψ x) v

/-- Uniqueness characterization of the Dirac current at `x`. -/
theorem eq_diracCurrent_iff (ψ : M → Fin N → ℂ) (x : M) (w : TangentSpace I x) :
    w = P.diracCurrent ψ x ↔
      ∀ v, g x w v = (P.pairing x (ψ x) (rep.gamma x v *ᵥ ψ x)).re := by
  rw [diracCurrent_def, diracCurrentAt_def, g.eq_sharp_iff]
  rfl

/-- The Dirac current of the zero spinor vanishes. -/
@[simp]
theorem diracCurrent_zero (x : M) : P.diracCurrent (fun _ ↦ 0) x = 0 := by
  refine ((P.eq_diracCurrent_iff (fun _ ↦ 0) x 0).2 fun v ↦ ?_).symm
  simp

/-- Quadratic scaling of the Dirac current under complex scalar multiplication:
`J[c • ψ] = ‖c‖² • J[ψ]`. -/
theorem diracCurrent_smul (c : ℂ) (ψ : M → Fin N → ℂ) (x : M) :
    P.diracCurrent (fun y ↦ c • ψ y) x = (‖c‖ ^ 2) • P.diracCurrent ψ x := by
  refine ((P.eq_diracCurrent_iff (fun y ↦ c • ψ y) x _).2 fun v ↦ ?_).symm
  rw [map_smul, smul_apply, smul_eq_mul, P.apply_diracCurrent, Matrix.mulVec_smul,
    P.map_smul_left, P.map_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Nonnegativity of `g(J[ψ], L)` and `g(J[ψ], Lbar)` for a normalized null pair `(L, Lbar)` whose
associated timelike product `⟨·, ·⟩_T` is positive semidefinite. -/
theorem apply_diracCurrent_null_nonneg (ψ : M → Fin N → ℂ) {x : M} {L Lbar : TangentSpace I x}
    (hL : g x L L = 0) (hLbar : g x Lbar Lbar = 0) (hpair : g x L Lbar = -2)
    (hpos : ∀ φ : Fin N → ℂ, 0 ≤ (P.posSpinorInner x ((1 / 2 : ℝ) • (L + Lbar)) φ φ).re) :
    0 ≤ g x (P.diracCurrent ψ x) L ∧ 0 ≤ g x (P.diracCurrent ψ x) Lbar := by
  have h := P.diracCurrentPairing_null_pos hL hLbar hpair hpos (ψ x)
  rw [P.apply_diracCurrent, P.apply_diracCurrent]
  exact ⟨h.2.2.1, h.2.2.2⟩

end FiniteDimCurrent

end DiracPairing

end CliffordAlgebraic

end PaperLib.Lorentzian

end
