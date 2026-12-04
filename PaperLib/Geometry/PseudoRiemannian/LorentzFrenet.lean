module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Three-Dimensional Signed Cross Products, Pseudo-Riemannian Triads, and Frenet–Serret Equations

This module develops two complementary parts of three-dimensional pseudo-Riemannian curve geometry:

1. **Generalized `3`-dimensional signed cross product (`PseudoEuclidean`)**: `signedCross3`,
   `signedCross3Bilin`, and the signed mixed triple product `signedMixed3`, establishing
   skew-symmetry, `signedMixed3_eq_neg_det`, orthogonality, cyclic invariance, the double cross
   product formula, the Jacobi identity, the Lagrange identity, and the Lorentz sign vector
   `lorentzCrossSign`.
2. **Orthonormal triads, Frenet–Serret equations, and universal $\nabla_T^3 T$
   (`TauCeti.Manifold`)**: over any smooth manifold `M` with a smooth nondegenerate metric
   `g : ContMDiffNondegenerateMetric` and a tangent covariant derivative `cov`, we formulate
   `IsOrthonormalTriadAt` and `HasFrenetEquationsWithin` / `HasFrenetEquations`, prove linear
   independence, coordinate extraction, and `3`-dimensional triad expansion, establish the
   universal formulas `alongCurveWithin_two_T`, `alongCurveWithin_three_T`, `alongCurve_two_T`,
   and `alongCurve_three_T`, and exhibit positive and negative witnesses on `ℝ × ℝ × ℝ`.

## Main declarations

- `PseudoEuclidean.signedCross3`, `PseudoEuclidean.signedCross3Bilin`,
  `PseudoEuclidean.signedMixed3`, `PseudoEuclidean.signedMixed3_eq_neg_det`,
  `PseudoEuclidean.signedCross3_signedCross3_left`, `PseudoEuclidean.signedCross3_jacobi`,
  `PseudoEuclidean.signedInner_signedCross3_self`, `PseudoEuclidean.lorentzCrossSign`.
- `TauCeti.Manifold.IsOrthonormalTriadAt`,
  `TauCeti.Manifold.IsOrthonormalTriadAt.linearIndependent`,
  `TauCeti.Manifold.IsOrthonormalTriadAt.coord_eq_of_eq_smul_add`,
  `TauCeti.Manifold.IsOrthonormalTriadAt.eq_smul_add_of_finrank_eq_three`.
- `TauCeti.Manifold.HasFrenetEquationsWithin`, `TauCeti.Manifold.HasFrenetEquations`,
  `TauCeti.Manifold.alongCurveWithin_two_T`, `TauCeti.Manifold.alongCurveWithin_three_T`,
  `TauCeti.Manifold.alongCurve_two_T`, `TauCeti.Manifold.alongCurve_three_T`.
- `TauCeti.Manifold.lorentzMetric3`, `TauCeti.Manifold.flatCovariantDerivative`, and witnesses
  `exists_isOrthonormalTriadAt_lorentzMetric3`, `exists_not_isOrthonormalTriadAt_lorentzMetric3`,
  `exists_hasFrenetEquations_lorentzMetric3`, `exists_not_hasFrenetEquations_lorentzMetric3`.
-/

@[expose] public section

namespace PseudoEuclidean

section SignedCross3

/-- Generalized `3`-dimensional signed cross product on `Fin 3 → ℝ` associated to a weight vector
`ε : Fin 3 → ℝ`. -/
def signedCross3 (ε u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(ε 0 * (u 1 * v 2 - u 2 * v 1)),
    ε 1 * (u 0 * v 2 - u 2 * v 0),
    -(ε 2 * (u 0 * v 1 - u 1 * v 0))]

/-- Definitional unfolding of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_def (ε u v : Fin 3 → ℝ) : signedCross3 ε u v =
    ![-(ε 0 * (u 1 * v 2 - u 2 * v 1)), ε 1 * (u 0 * v 2 - u 2 * v 0),
      -(ε 2 * (u 0 * v 1 - u 1 * v 0))] := rfl

/-- Coordinate `0` of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_apply_zero (ε u v : Fin 3 → ℝ) :
    signedCross3 ε u v 0 = -(ε 0 * (u 1 * v 2 - u 2 * v 1)) := rfl

/-- Coordinate `1` of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_apply_one (ε u v : Fin 3 → ℝ) :
    signedCross3 ε u v 1 = ε 1 * (u 0 * v 2 - u 2 * v 0) := rfl

/-- Coordinate `2` of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_apply_two (ε u v : Fin 3 → ℝ) :
    signedCross3 ε u v 2 = -(ε 2 * (u 0 * v 1 - u 1 * v 0)) := rfl

/-- Antisymmetry `u ×_ε v = -(v ×_ε u)` of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_antisymm (ε u v : Fin 3 → ℝ) : signedCross3 ε u v = -signedCross3 ε v u := by
  ext i
  match i with
  | 0 => simp only [Pi.neg_apply, signedCross3_apply_zero]; ring
  | 1 => simp only [Pi.neg_apply, signedCross3_apply_one]; ring
  | 2 => simp only [Pi.neg_apply, signedCross3_apply_two]; ring

/-- Alternating vanishing `u ×_ε u = 0` of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_self (ε u : Fin 3 → ℝ) : signedCross3 ε u u = 0 := by
  ext i
  have h := congr_fun (signedCross3_antisymm ε u u) i
  simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

/-- Left zero vanishing of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_zero_left (ε v : Fin 3 → ℝ) : signedCross3 ε 0 v = 0 := by
  ext i; fin_cases i <;> simp

/-- Right zero vanishing of `PseudoEuclidean.signedCross3`. -/
@[simp, grind =]
theorem signedCross3_zero_right (ε u : Fin 3 → ℝ) : signedCross3 ε u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Bundled `ℝ`-bilinear map realizing `PseudoEuclidean.signedCross3 ε`. -/
def signedCross3Bilin (ε : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (signedCross3 ε)
    (fun u₁ u₂ v ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        signedCross3_apply_zero, signedCross3_apply_one, signedCross3_apply_two] <;> ring)
    (fun c u v ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
        smul_eq_mul, signedCross3_apply_zero, signedCross3_apply_one,
        signedCross3_apply_two] <;> ring)
    (fun u v₁ v₂ ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        signedCross3_apply_zero, signedCross3_apply_one, signedCross3_apply_two] <;> ring)
    (fun c u v ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
        smul_eq_mul, signedCross3_apply_zero, signedCross3_apply_one,
        signedCross3_apply_two] <;> ring)

/-- Evaluation formula `signedCross3Bilin ε u v = signedCross3 ε u v`. -/
@[simp, grind =]
theorem signedCross3Bilin_apply (ε u v : Fin 3 → ℝ) :
    signedCross3Bilin ε u v = signedCross3 ε u v := rfl

/-- Left additivity of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_add_left (ε u₁ u₂ v : Fin 3 → ℝ) :
    signedCross3 ε (u₁ + u₂) v = signedCross3 ε u₁ v + signedCross3 ε u₂ v :=
  (signedCross3Bilin ε).map_add₂ u₁ u₂ v

/-- Right additivity of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_add_right (ε u v₁ v₂ : Fin 3 → ℝ) :
    signedCross3 ε u (v₁ + v₂) = signedCross3 ε u v₁ + signedCross3 ε u v₂ :=
  map_add (signedCross3Bilin ε u) v₁ v₂

/-- Left scalar homogeneity of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_smul_left (ε : Fin 3 → ℝ) (c : ℝ) (u v : Fin 3 → ℝ) :
    signedCross3 ε (c • u) v = c • signedCross3 ε u v := (signedCross3Bilin ε).map_smul₂ c u v

/-- Right scalar homogeneity of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_smul_right (ε : Fin 3 → ℝ) (c : ℝ) (u v : Fin 3 → ℝ) :
    signedCross3 ε u (c • v) = c • signedCross3 ε u v := map_smul (signedCross3Bilin ε u) c v

/-- Left negation compatibility of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_neg_left (ε u v : Fin 3 → ℝ) :
    signedCross3 ε (-u) v = -signedCross3 ε u v := (signedCross3Bilin ε).map_neg₂ u v

/-- Right negation compatibility of `PseudoEuclidean.signedCross3`. -/
theorem signedCross3_neg_right (ε u v : Fin 3 → ℝ) :
    signedCross3 ε u (-v) = -signedCross3 ε u v := map_neg (signedCross3Bilin ε u) v

/-- Signed mixed triple product `⟨u ×_ε v, w⟩_ε` on `Fin 3 → ℝ`. -/
def signedMixed3 (ε u v w : Fin 3 → ℝ) : ℝ := signedInner ε (signedCross3 ε u v) w

/-- Definitional unfolding of `PseudoEuclidean.signedMixed3`. -/
theorem signedMixed3_def (ε u v w : Fin 3 → ℝ) :
    signedMixed3 ε u v w = signedInner ε (signedCross3 ε u v) w := rfl

/-- Left zero vanishing of `PseudoEuclidean.signedMixed3`. -/
@[simp, grind =]
theorem signedMixed3_zero_left (ε v w : Fin 3 → ℝ) : signedMixed3 ε 0 v w = 0 := by
  simp [signedMixed3_def]

/-- Middle zero vanishing of `PseudoEuclidean.signedMixed3`. -/
@[simp, grind =]
theorem signedMixed3_zero_mid (ε u w : Fin 3 → ℝ) : signedMixed3 ε u 0 w = 0 := by
  simp [signedMixed3_def]

/-- Right zero vanishing of `PseudoEuclidean.signedMixed3`. -/
@[simp, grind =]
theorem signedMixed3_zero_right (ε u v : Fin 3 → ℝ) : signedMixed3 ε u v 0 = 0 := by
  simp [signedMixed3_def]

/-- Alternating vanishing of `PseudoEuclidean.signedMixed3` on repeated first arguments. -/
@[simp, grind =]
theorem signedMixed3_self_left (ε u w : Fin 3 → ℝ) : signedMixed3 ε u u w = 0 := by
  simp [signedMixed3_def]

private theorem det_fin_three_rows (u v w : Fin 3 → ℝ) : Matrix.det ![u, v, w] =
    u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three (![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Fundamental determinant identity for the signed mixed triple product under a causal sign
vector: `signedMixed3 ε u v w = -Matrix.det ![u, v, w]`. -/
theorem signedMixed3_eq_neg_det {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v w : Fin 3 → ℝ) :
    signedMixed3 ε u v w = -Matrix.det ![u, v, w] := by
  rw [signedMixed3_def, signedInner_apply, Fin.sum_univ_three, signedCross3_apply_zero,
    signedCross3_apply_one, signedCross3_apply_two, det_fin_three_rows]
  have h0 : ε 0 ^ 2 = 1 := hε 0; have h1 : ε 1 ^ 2 = 1 := hε 1; have h2 : ε 2 ^ 2 = 1 := hε 2
  ring_nf; simp only [h0, h1, h2]; ring

/-- Cyclic invariance `⟨u ×_ε v, w⟩_ε = ⟨v ×_ε w, u⟩_ε` of the signed mixed triple product
under a causal sign vector. -/
theorem signedMixed3_cyclic {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v w : Fin 3 → ℝ) :
    signedMixed3 ε u v w = signedMixed3 ε v w u := by
  rw [signedMixed3_eq_neg_det hε, signedMixed3_eq_neg_det hε,
    det_fin_three_rows, det_fin_three_rows]; ring

/-- Left orthogonality `⟨u ×_ε v, u⟩_ε = 0` under a causal sign vector. -/
theorem signedInner_signedCross3_left {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v : Fin 3 → ℝ) :
    signedInner ε (signedCross3 ε u v) u = 0 := by
  rw [← signedMixed3_def, signedMixed3_cyclic hε, signedMixed3_cyclic hε, signedMixed3_self_left]

/-- Right orthogonality `⟨u ×_ε v, v⟩_ε = 0` under a causal sign vector. -/
theorem signedInner_signedCross3_right {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v : Fin 3 → ℝ) :
    signedInner ε (signedCross3 ε u v) v = 0 := by
  rw [← signedMixed3_def, signedMixed3_cyclic hε, signedMixed3_self_left]

/-- Double cross product formula `(u ×_ε v) ×_ε w = (ε 0 * ε 1 * ε 2) • (⟨u, w⟩_ε v - ⟨v, w⟩_ε u)`
under a causal sign vector. -/
theorem signedCross3_signedCross3_left {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    (u v w : Fin 3 → ℝ) :
    signedCross3 ε (signedCross3 ε u v) w =
      (ε 0 * ε 1 * ε 2) • (signedInner ε u w • v - signedInner ε v w • u) := by
  have h0 : ε 0 ^ 2 = 1 := hε 0; have h1 : ε 1 ^ 2 = 1 := hε 1; have h2 : ε 2 ^ 2 = 1 := hε 2
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, signedInner_apply, Fin.sum_univ_three,
        signedCross3_apply_zero, signedCross3_apply_one, signedCross3_apply_two, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      ring_nf; simp only [h0, h1, h2]; ring

/-- Right double cross product formula
`u ×_ε (v ×_ε w) = (ε 0 * ε 1 * ε 2) • (⟨u, w⟩_ε v - ⟨u, v⟩_ε w)`. -/
theorem signedCross3_signedCross3_right {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    (u v w : Fin 3 → ℝ) :
    signedCross3 ε u (signedCross3 ε v w) =
      (ε 0 * ε 1 * ε 2) • (signedInner ε u w • v - signedInner ε u v • w) := by
  rw [signedCross3_antisymm, signedCross3_signedCross3_left hε,
    signedInner_comm ε v u, signedInner_comm ε w u, ← smul_neg, neg_sub]

/-- Jacobi identity `(u ×_ε v) ×_ε w + (v ×_ε w) ×_ε u + (w ×_ε u) ×_ε v = 0` under a causal
sign vector. -/
theorem signedCross3_jacobi {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v w : Fin 3 → ℝ) :
    signedCross3 ε (signedCross3 ε u v) w + signedCross3 ε (signedCross3 ε v w) u +
      signedCross3 ε (signedCross3 ε w u) v = 0 := by
  simp only [signedCross3_signedCross3_left hε, signedInner_comm ε u w,
    signedInner_comm ε v u, signedInner_comm ε w v]; module

/-- Polarized Lagrange–Binet–Cauchy identity for `PseudoEuclidean.signedCross3` under a causal
sign vector. -/
theorem signedInner_signedCross3_signedCross3 {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    (u v w z : Fin 3 → ℝ) :
    signedInner ε (signedCross3 ε u v) (signedCross3 ε w z) =
      (ε 0 * ε 1 * ε 2) *
        (signedInner ε u w * signedInner ε v z - signedInner ε u z * signedInner ε v w) := by
  rw [← signedMixed3_def, signedMixed3_cyclic hε, signedMixed3_cyclic hε, signedMixed3_def,
    signedCross3_signedCross3_left hε, signedInner_smul_left, signedInner_sub_left,
    signedInner_smul_left, signedInner_smul_left, signedInner_comm ε w u,
    signedInner_comm ε z u, signedInner_comm ε z v, signedInner_comm ε w v]

/-- Lagrange identity `⟨u ×_ε v, u ×_ε v⟩_ε = (ε 0 * ε 1 * ε 2) * (⟨u, u⟩_ε ⟨v, v⟩_ε - ⟨u, v⟩_ε²)`
under a causal sign vector. -/
theorem signedInner_signedCross3_self {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε) (u v : Fin 3 → ℝ) :
    signedInner ε (signedCross3 ε u v) (signedCross3 ε u v) =
      (ε 0 * ε 1 * ε 2) * (signedInner ε u u * signedInner ε v v - (signedInner ε u v) ^ 2) := by
  rw [signedInner_signedCross3_signedCross3 hε, signedInner_comm ε v u, sq]

/-- Lorentz `3`-space causal sign vector `![1, -1, -1]` of signature `(+, -, -)`. -/
def lorentzCrossSign : Fin 3 → ℝ := ![1, -1, -1]

/-- Definitional unfolding of `PseudoEuclidean.lorentzCrossSign`. -/
theorem lorentzCrossSign_def : lorentzCrossSign = ![1, -1, -1] := rfl

/-- Coordinate `0` of `PseudoEuclidean.lorentzCrossSign` equals `1`. -/
@[simp, grind =] theorem lorentzCrossSign_zero : lorentzCrossSign 0 = 1 := rfl

/-- Coordinate `1` of `PseudoEuclidean.lorentzCrossSign` equals `-1`. -/
@[simp, grind =] theorem lorentzCrossSign_one : lorentzCrossSign 1 = -1 := rfl

/-- Coordinate `2` of `PseudoEuclidean.lorentzCrossSign` equals `-1`. -/
@[simp, grind =] theorem lorentzCrossSign_two : lorentzCrossSign 2 = -1 := rfl

/-- Identification of `lorentzCrossSign` with `pseudoEuclideanSign 3 2`. -/
theorem lorentzCrossSign_eq_pseudoEuclideanSign :
    lorentzCrossSign = pseudoEuclideanSign 3 2 := by
  ext i; fin_cases i <;> norm_num [pseudoEuclideanSign_apply]

/-- The Lorentz sign vector `lorentzCrossSign` is a causal sign vector. -/
theorem isCausalSignVec_lorentzCrossSign : IsCausalSignVec lorentzCrossSign :=
  fun i ↦ by fin_cases i <;> norm_num

/-- Product of causal signs of `lorentzCrossSign` equals `1`. -/
theorem mul_lorentzCrossSign :
    lorentzCrossSign 0 * lorentzCrossSign 1 * lorentzCrossSign 2 = 1 := by norm_num

/-- Lorentz cross product of `e₀` and `e₁` equals `e₂`. -/
theorem signedCross3_lorentzCrossSign_e0_e1 :
    signedCross3 lorentzCrossSign (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Lorentz cross product of `e₁` and `e₂` equals `-e₀`. -/
theorem signedCross3_lorentzCrossSign_e1_e2 :
    signedCross3 lorentzCrossSign (Pi.single 1 1) (Pi.single 2 1) = -Pi.single 0 1 := by
  ext i; fin_cases i <;> simp

/-- Lorentz cross product of `e₂` and `e₀` equals `e₁`. -/
theorem signedCross3_lorentzCrossSign_e2_e0 :
    signedCross3 lorentzCrossSign (Pi.single 2 1) (Pi.single 0 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Separation witness in Lorentz `3`-space: the cross product `e₀ × e₁` is timelike
(`⟨·, ·⟩ = -1`), whereas `e₁ × e₂` is spacelike (`⟨·, ·⟩ = 1`). -/
theorem exists_signedCross3_lorentz_spacelike_and_timelike :
    ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
      signedInner lorentzCrossSign
          (signedCross3 lorentzCrossSign u₁ v₁) (signedCross3 lorentzCrossSign u₁ v₁) = -1 ∧
        signedInner lorentzCrossSign
          (signedCross3 lorentzCrossSign u₂ v₂) (signedCross3 lorentzCrossSign u₂ v₂) = 1 := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, Pi.single 1 1, Pi.single 2 1, ?_, ?_⟩
  · rw [signedCross3_lorentzCrossSign_e0_e1, signedInner_pi_single]; simp
  · rw [signedCross3_lorentzCrossSign_e1_e2, signedInner_neg_left, signedInner_neg_right,
      neg_neg, signedInner_pi_single]; simp

end SignedCross3

end PseudoEuclidean

namespace TauCeti.Manifold

open Bundle CovariantDerivative Filter Set
open scoped ContDiff _root_.Manifold Topology

section OrthonormalTriad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Three tangent vectors `(T, N, B)` at `x : M` form a pseudo-orthonormal triad with causal signs
`(η₁, η₂, η₃)` for `g` when `ηᵢ² = 1`, `g x T T = η₁`, `g x N N = η₂`, `g x B B = η₃`, and
`T, N, B` are pairwise `g`-orthogonal. -/
def IsOrthonormalTriadAt (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (T N B : TangentSpace I x) (η₁ η₂ η₃ : ℝ) : Prop :=
  η₁ ^ 2 = 1 ∧ η₂ ^ 2 = 1 ∧ η₃ ^ 2 = 1 ∧
    g x T T = η₁ ∧ g x N N = η₂ ∧ g x B B = η₃ ∧
    g x T N = 0 ∧ g x T B = 0 ∧ g x N B = 0

/-- Definitional unfolding of `TauCeti.Manifold.IsOrthonormalTriadAt`. -/
theorem isOrthonormalTriadAt_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (T N B : TangentSpace I x) (η₁ η₂ η₃ : ℝ) :
    IsOrthonormalTriadAt g x T N B η₁ η₂ η₃ =
      (η₁ ^ 2 = 1 ∧ η₂ ^ 2 = 1 ∧ η₃ ^ 2 = 1 ∧ g x T T = η₁ ∧ g x N N = η₂ ∧ g x B B = η₃ ∧
        g x T N = 0 ∧ g x T B = 0 ∧ g x N B = 0) := rfl

/-- Equivalence unfolding `TauCeti.Manifold.IsOrthonormalTriadAt`. -/
@[simp, grind =]
theorem isOrthonormalTriadAt_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (T N B : TangentSpace I x) (η₁ η₂ η₃ : ℝ) :
    IsOrthonormalTriadAt g x T N B η₁ η₂ η₃ ↔
      η₁ ^ 2 = 1 ∧ η₂ ^ 2 = 1 ∧ η₃ ^ 2 = 1 ∧ g x T T = η₁ ∧ g x N N = η₂ ∧ g x B B = η₃ ∧
        g x T N = 0 ∧ g x T B = 0 ∧ g x N B = 0 := Iff.rfl

/-- Coordinate extraction for a linear combination `v = a • T + b • N + c • B` of a
pseudo-orthonormal triad: `a = η₁ * g x v T`, `b = η₂ * g x v N`, `c = η₃ * g x v B`. -/
theorem IsOrthonormalTriadAt.coord_eq_of_eq_smul_add
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {T N B : TangentSpace I x} {η₁ η₂ η₃ : ℝ}
    (h : IsOrthonormalTriadAt g x T N B η₁ η₂ η₃)
    {v : TangentSpace I x} {a b c : ℝ} (hv : v = a • T + b • N + c • B) :
    a = η₁ * g x v T ∧ b = η₂ * g x v N ∧ c = η₃ * g x v B := by
  obtain ⟨hη₁, hη₂, hη₃, hTT, hNN, hBB, hTN, hTB, hNB⟩ := h
  have hv' (w : TangentSpace I x) : g x v w = a * g x T w + b * g x N w + c * g x B w := by
    rw [hv]; simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  have h1 := hv' T
  have h2 := hv' N
  have h3 := hv' B
  simp only [hTT, g.apply_comm x N T, hTN, g.apply_comm x B T, hTB, mul_zero, add_zero] at h1
  simp only [hTN, hNN, g.apply_comm x B N, hNB, mul_zero, zero_add, add_zero] at h2
  simp only [hTB, hNB, hBB, mul_zero, zero_add] at h3
  refine ⟨?_, ?_, ?_⟩
  · have ha : η₁ * g x v T = η₁ ^ 2 * a := by rw [h1]; ring
    rw [ha, hη₁, one_mul]
  · have hb : η₂ * g x v N = η₂ ^ 2 * b := by rw [h2]; ring
    rw [hb, hη₂, one_mul]
  · have hc : η₃ * g x v B = η₃ ^ 2 * c := by rw [h3]; ring
    rw [hc, hη₃, one_mul]

/-- Vanishing criterion `a • T + b • N + c • B = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0` for a
pseudo-orthonormal triad. -/
theorem IsOrthonormalTriadAt.smul_add_smul_add_smul_eq_zero_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {T N B : TangentSpace I x} {η₁ η₂ η₃ : ℝ}
    (h : IsOrthonormalTriadAt g x T N B η₁ η₂ η₃) (a b c : ℝ) :
    a • T + b • N + c • B = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · simpa only [map_zero, zero_apply, mul_zero] using h.coord_eq_of_eq_smul_add h0.symm
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- Every pseudo-orthonormal triad `(T, N, B)` at `x` is `ℝ`-linearly independent. -/
theorem IsOrthonormalTriadAt.linearIndependent
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {T N B : TangentSpace I x} {η₁ η₂ η₃ : ℝ}
    (h : IsOrthonormalTriadAt g x T N B η₁ η₂ η₃) : LinearIndependent ℝ ![T, N, B] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
  obtain ⟨hc0, hc1, hc2⟩ := (h.smul_add_smul_add_smul_eq_zero_iff (c 0) (c 1) (c 2)).mp hc
  fin_cases i <;> assumption

/-- In a `3`-dimensional manifold (`Module.finrank ℝ E = 3`), every tangent vector at `x` expands
explicitly in a pseudo-orthonormal triad `(T, N, B)` as
`v = (η₁ * g x v T) • T + (η₂ * g x v N) • N + (η₃ * g x v B) • B`. -/
theorem IsOrthonormalTriadAt.eq_smul_add_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {T N B : TangentSpace I x} {η₁ η₂ η₃ : ℝ}
    (h : IsOrthonormalTriadAt g x T N B η₁ η₂ η₃) (v : TangentSpace I x) :
    v = (η₁ * g x v T) • T + (η₂ * g x v N) • N + (η₃ * g x v B) • B := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)).toLinearEquiv
      |>.finrank_eq).trans hdim
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hv : v ∈ Submodule.span ℝ (Set.range ![T, N, B]) := by
    rw [h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc
  obtain ⟨hc0, hc1, hc2⟩ := h.coord_eq_of_eq_smul_add hc.symm
  rw [← hc0, ← hc1, ← hc2, hc]

end OrthonormalTriad

section FrenetEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- A frame `(T, N, B)` along `γ : ℝ → M` satisfies the pseudo-Riemannian Frenet–Serret equations
within `s : Set ℝ` with curvatures `(k₁, k₂)` and signs `(η₁, η₂, η₃)` if for all `t ∈ s`,
`∇_T T = (k₁ t * η₂) • N t`, `∇_T N = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t`, and
`∇_T B = (-k₂ t * η₂) • N t`. -/
def HasFrenetEquationsWithin (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (s : Set ℝ) (T N B : ∀ r, TangentSpace I (γ r))
    (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) : Prop :=
  ∀ t ∈ s,
    alongCurveWithin cov γ T s t = (k₁ t * η₂) • N t ∧
    alongCurveWithin cov γ N s t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
    alongCurveWithin cov γ B s t = (-k₂ t * η₂) • N t

/-- Unrestricted pseudo-Riemannian Frenet–Serret equations along `γ : ℝ → M`. -/
def HasFrenetEquations (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (T N B : ∀ r, TangentSpace I (γ r))
    (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) : Prop :=
  ∀ t : ℝ,
    alongCurve cov γ T t = (k₁ t * η₂) • N t ∧
    alongCurve cov γ N t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
    alongCurve cov γ B t = (-k₂ t * η₂) • N t

/-- Definitional unfolding of `TauCeti.Manifold.HasFrenetEquationsWithin`. -/
theorem hasFrenetEquationsWithin_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (s : Set ℝ) (T N B : ∀ r, TangentSpace I (γ r))
    (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) :
    HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃ =
      (∀ t ∈ s, alongCurveWithin cov γ T s t = (k₁ t * η₂) • N t ∧
        alongCurveWithin cov γ N s t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
        alongCurveWithin cov γ B s t = (-k₂ t * η₂) • N t) := rfl

/-- Equivalence unfolding `TauCeti.Manifold.HasFrenetEquationsWithin`. -/
@[simp, grind =]
theorem hasFrenetEquationsWithin_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (s : Set ℝ) (T N B : ∀ r, TangentSpace I (γ r))
    (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) :
    HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃ ↔
      ∀ t ∈ s, alongCurveWithin cov γ T s t = (k₁ t * η₂) • N t ∧
        alongCurveWithin cov γ N s t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
        alongCurveWithin cov γ B s t = (-k₂ t * η₂) • N t := Iff.rfl

/-- Definitional unfolding of `TauCeti.Manifold.HasFrenetEquations`. -/
theorem hasFrenetEquations_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (T N B : ∀ r, TangentSpace I (γ r)) (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) :
    HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃ =
      (∀ t : ℝ, alongCurve cov γ T t = (k₁ t * η₂) • N t ∧
        alongCurve cov γ N t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
        alongCurve cov γ B t = (-k₂ t * η₂) • N t) := rfl

/-- Equivalence unfolding `TauCeti.Manifold.HasFrenetEquations`. -/
@[simp, grind =]
theorem hasFrenetEquations_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (T N B : ∀ r, TangentSpace I (γ r)) (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) :
    HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃ ↔
      ∀ t : ℝ, alongCurve cov γ T t = (k₁ t * η₂) • N t ∧
        alongCurve cov γ N t = (-k₁ t * η₁) • T t + (k₂ t * η₃) • B t ∧
        alongCurve cov γ B t = (-k₂ t * η₂) • N t := Iff.rfl

/-- Equivalence between `HasFrenetEquationsWithin` on `Set.univ` and `HasFrenetEquations`. -/
theorem hasFrenetEquationsWithin_univ
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (T N B : ∀ r, TangentSpace I (γ r)) (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ) :
    HasFrenetEquationsWithin cov γ univ T N B k₁ k₂ η₁ η₂ η₃ ↔
      HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃ := by
  simp [alongCurveWithin_univ]

/-- Restriction of Frenet–Serret equations to a subset `s ⊆ u` with unique derivatives, when the
curve and triad coordinates are differentiable within `u` at every point of `s`. -/
theorem HasFrenetEquationsWithin.mono
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {s u : Set ℝ} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ}
    (h : HasFrenetEquationsWithin cov γ u T N B k₁ k₂ η₁ η₂ η₃)
    (hsu : s ⊆ u) (hs : UniqueDiffOn ℝ s)
    (hγ : ∀ t ∈ s, DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) u t)
    (hT : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ T (γ t)) u t)
    (hN : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) u t)
    (hB : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ B (γ t)) u t) :
    HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃ := by
  intro t ht
  rw [alongCurveWithin_subset cov γ T hsu (hs t ht) (hT t ht) (hγ t ht),
    alongCurveWithin_subset cov γ N hsu (hs t ht) (hN t ht) (hγ t ht),
    alongCurveWithin_subset cov γ B hsu (hs t ht) (hB t ht) (hγ t ht)]
  exact h t (hsu ht)

/-- Restriction of unrestricted Frenet–Serret equations to a subset `s` with unique derivatives. -/
theorem HasFrenetEquations.hasFrenetEquationsWithin
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {s : Set ℝ} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ}
    (h : HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃) (hs : UniqueDiffOn ℝ s)
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ (extChartAt I (γ t) ∘ γ) t)
    (hT : ∀ t ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ T (γ t)) t)
    (hN : ∀ t ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t)
    (hB : ∀ t ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ B (γ t)) t) :
    HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃ :=
  ((hasFrenetEquationsWithin_univ cov γ T N B k₁ k₂ η₁ η₂ η₃).mpr h).mono
    (subset_univ s) hs (fun t ht ↦ (hγ t ht).differentiableWithinAt)
    (fun t ht ↦ (hT t ht).differentiableWithinAt)
    (fun t ht ↦ (hN t ht).differentiableWithinAt) (fun t ht ↦ (hB t ht).differentiableWithinAt)

private theorem derivWithin_mul_const_eq {f : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f s t) (c : ℝ) :
    derivWithin (fun r ↦ f r * c) s t = derivWithin f s t * c := by
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · exact (hf.hasDerivWithinAt.mul_const c).derivWithin hu
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

/-- **Universal second covariant-derivative formula (`∇_T² T`) within `s`**: for any frame
`(T, N, B)` satisfying the Frenet–Serret equations within `s`,
`∇_T² T = (-k₁² η₁ η₂) T + (k₁' η₂) N + (k₁ k₂ η₂ η₃) B`. -/
theorem alongCurveWithin_two_T
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {s : Set ℝ} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ} {t : ℝ} (ht : t ∈ s)
    (hfrenet : HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃)
    (hN : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) s t)
    (hk₁ : DifferentiableWithinAt ℝ k₁ s t) :
    alongCurveWithin cov γ (alongCurveWithin cov γ T s) s t =
      (-k₁ t ^ 2 * η₁ * η₂) • T t + (derivWithin k₁ s t * η₂) • N t +
        (k₁ t * k₂ t * η₂ * η₃) • B t := by
  have hcongr : ∀ᶠ r in 𝓝[s] t, alongCurveWithin cov γ T s r = (k₁ r * η₂) • N r := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact (hfrenet r hr).1
  rw [alongCurveWithin_congr cov γ _ hcongr (hfrenet t ht).1,
    alongCurveWithin_smul cov γ N (fun r ↦ k₁ r * η₂) s (hk₁.mul_const η₂) hN,
    derivWithin_mul_const_eq hk₁ η₂, (hfrenet t ht).2.1]
  simp only [smul_add, smul_smul]
  have hTcoeff : (k₁ t * η₂) * (-k₁ t * η₁) = -k₁ t ^ 2 * η₁ * η₂ := by ring
  have hBcoeff : (k₁ t * η₂) * (k₂ t * η₃) = k₁ t * k₂ t * η₂ * η₃ := by ring
  rw [hTcoeff, hBcoeff]; abel

/-- **Universal third covariant-derivative formula (`∇_T³ T`) within `s`**: for any frame
`(T, N, B)` satisfying the Frenet–Serret equations within `s` with `η₂² = 1`,
`∇_T³ T = (-3 k₁ k₁' η₁ η₂) T + (k₁'' η₂ - k₁³ η₁ - k₁ k₂² η₃) N +
  (2 k₁' k₂ + k₁ k₂') η₂ η₃ B`. -/
theorem alongCurveWithin_three_T
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {s : Set ℝ} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ} {t : ℝ} (ht : t ∈ s) (hη₂ : η₂ ^ 2 = 1)
    (hfrenet : HasFrenetEquationsWithin cov γ s T N B k₁ k₂ η₁ η₂ η₃)
    (hT : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ T (γ t)) s t)
    (hN : ∀ r ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ N (γ r)) s r)
    (hB : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ B (γ t)) s t)
    (hk₁ : ∀ r ∈ s, DifferentiableWithinAt ℝ k₁ s r)
    (hk₁' : DifferentiableWithinAt ℝ (derivWithin k₁ s) s t)
    (hk₂ : DifferentiableWithinAt ℝ k₂ s t) :
    alongCurveWithin cov γ
        (alongCurveWithin cov γ (alongCurveWithin cov γ T s) s) s t =
      (-3 * k₁ t * derivWithin k₁ s t * η₁ * η₂) • T t +
        (derivWithin (derivWithin k₁ s) s t * η₂ - k₁ t ^ 3 * η₁ - k₁ t * k₂ t ^ 2 * η₃) • N t +
        (2 * derivWithin k₁ s t * k₂ t * η₂ * η₃ +
          k₁ t * derivWithin k₂ s t * η₂ * η₃) • B t := by
  let aT : ℝ → ℝ := fun r ↦ -k₁ r ^ 2 * η₁ * η₂
  let aN : ℝ → ℝ := fun r ↦ derivWithin k₁ s r * η₂
  let aB : ℝ → ℝ := fun r ↦ k₁ r * k₂ r * η₂ * η₃
  let W : ∀ r, TangentSpace I (γ r) := fun r ↦ aT r • T r + aN r • N r + aB r • B r
  have htwo : ∀ r ∈ s, alongCurveWithin cov γ (alongCurveWithin cov γ T s) s r = W r :=
    fun r hr ↦ alongCurveWithin_two_T hr hfrenet (hN r hr) (hk₁ r hr)
  have hcongr : ∀ᶠ r in 𝓝[s] t, alongCurveWithin cov γ (alongCurveWithin cov γ T s) s r = W r := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact htwo r hr
  have haT : DifferentiableWithinAt ℝ aT s t := (((hk₁ t ht).pow 2).neg.mul_const η₁).mul_const η₂
  have haN : DifferentiableWithinAt ℝ aN s t := hk₁'.mul_const η₂
  have haB : DifferentiableWithinAt ℝ aB s t := (((hk₁ t ht).mul hk₂).mul_const η₂).mul_const η₃
  have hscT :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ aT r • T r) (γ t)) s t := by
    rw [sectionCoord_fun_smul]; exact haT.smul hT
  have hscN :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ aN r • N r) (γ t)) s t := by
    rw [sectionCoord_fun_smul]; exact haN.smul (hN t ht)
  have hscB :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ aB r • B r) (γ t)) s t := by
    rw [sectionCoord_fun_smul]; exact haB.smul hB
  have hscTN : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ aT r • T r + aN r • N r) (γ t)) s t := by
    rw [sectionCoord_fun_add]; exact hscT.add hscN
  have hdaT : derivWithin aT s t = -2 * k₁ t * derivWithin k₁ s t * η₁ * η₂ := by
    by_cases hu : UniqueDiffWithinAt ℝ s t
    · refine HasDerivWithinAt.derivWithin ?_ hu
      convert (((hk₁ t ht).hasDerivWithinAt.pow 2).neg.mul_const η₁).mul_const η₂ using 1; ring
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
  have hdaN : derivWithin aN s t = derivWithin (derivWithin k₁ s) s t * η₂ :=
    derivWithin_mul_const_eq hk₁' η₂
  have hdaB : derivWithin aB s t =
      (derivWithin k₁ s t * k₂ t + k₁ t * derivWithin k₂ s t) * η₂ * η₃ := by
    by_cases hu : UniqueDiffWithinAt ℝ s t
    · exact ((((hk₁ t ht).hasDerivWithinAt.mul hk₂.hasDerivWithinAt).mul_const η₂).mul_const
        η₃).derivWithin hu
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
  rw [alongCurveWithin_congr cov γ _ hcongr (htwo t ht)]
  change alongCurveWithin cov γ (fun r ↦ (aT r • T r + aN r • N r) + aB r • B r) s t = _
  rw [alongCurveWithin_add cov γ _ _ s hscTN hscB, alongCurveWithin_add cov γ _ _ s hscT hscN,
    alongCurveWithin_smul cov γ T aT s haT hT, alongCurveWithin_smul cov γ N aN s haN (hN t ht),
    alongCurveWithin_smul cov γ B aB s haB hB, hdaT, hdaN, hdaB]
  obtain ⟨hFT, hFN, hFB⟩ := hfrenet t ht
  rw [hFT, hFN, hFB]
  simp only [aT, aN, aB, smul_add, smul_smul]
  have hc1 : (-k₁ t ^ 2 * η₁ * η₂) * (k₁ t * η₂) = -k₁ t ^ 3 * η₁ * η₂ ^ 2 := by ring
  have hc2 : (derivWithin k₁ s t * η₂) * (-k₁ t * η₁) = -k₁ t * derivWithin k₁ s t * η₁ * η₂ := by
    ring
  have hc3 : (derivWithin k₁ s t * η₂) * (k₂ t * η₃) = derivWithin k₁ s t * k₂ t * η₂ * η₃ := by
    ring
  have hc4 : (k₁ t * k₂ t * η₂ * η₃) * (-k₂ t * η₂) = -k₁ t * k₂ t ^ 2 * η₂ ^ 2 * η₃ := by ring
  rw [hc1, hc2, hc3, hc4, hη₂]
  simp only [mul_one]
  module

/-- Unrestricted second covariant-derivative formula (`∇_T² T`). -/
theorem alongCurve_two_T
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ} {t : ℝ}
    (hfrenet : HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃)
    (hN : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t)
    (hk₁ : DifferentiableAt ℝ k₁ t) :
    alongCurve cov γ (alongCurve cov γ T) t =
      (-k₁ t ^ 2 * η₁ * η₂) • T t + (deriv k₁ t * η₂) • N t +
        (k₁ t * k₂ t * η₂ * η₃) • B t := by
  have hw := (hasFrenetEquationsWithin_univ cov γ T N B k₁ k₂ η₁ η₂ η₃).mpr hfrenet
  have h1 : alongCurveWithin cov γ T univ = alongCurve cov γ T :=
    funext (alongCurveWithin_univ cov γ T)
  simpa only [alongCurveWithin_univ, derivWithin_univ, h1] using
    alongCurveWithin_two_T (mem_univ t) hw hN.differentiableWithinAt hk₁.differentiableWithinAt

/-- Unrestricted third covariant-derivative formula (`∇_T³ T`). -/
theorem alongCurve_three_T
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {T N B : ∀ r, TangentSpace I (γ r)}
    {k₁ k₂ : ℝ → ℝ} {η₁ η₂ η₃ : ℝ} {t : ℝ} (hη₂ : η₂ ^ 2 = 1)
    (hfrenet : HasFrenetEquations cov γ T N B k₁ k₂ η₁ η₂ η₃)
    (hT : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ T (γ t)) t)
    (hN : ∀ r, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ r)) r)
    (hB : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ B (γ t)) t)
    (hk₁ : ∀ r, DifferentiableAt ℝ k₁ r)
    (hk₁' : DifferentiableAt ℝ (deriv k₁) t) (hk₂ : DifferentiableAt ℝ k₂ t) :
    alongCurve cov γ (alongCurve cov γ (alongCurve cov γ T)) t =
      (-3 * k₁ t * deriv k₁ t * η₁ * η₂) • T t +
        (deriv (deriv k₁) t * η₂ - k₁ t ^ 3 * η₁ - k₁ t * k₂ t ^ 2 * η₃) • N t +
        (2 * deriv k₁ t * k₂ t * η₂ * η₃ + k₁ t * deriv k₂ t * η₂ * η₃) • B t := by
  have hw := (hasFrenetEquationsWithin_univ cov γ T N B k₁ k₂ η₁ η₂ η₃).mpr hfrenet
  have h1 : alongCurveWithin cov γ T univ = alongCurve cov γ T :=
    funext (alongCurveWithin_univ cov γ T)
  have h2 : alongCurveWithin cov γ (alongCurveWithin cov γ T univ) univ =
      alongCurve cov γ (alongCurve cov γ T) := funext fun r ↦ by rw [alongCurveWithin_univ, h1]
  have hk₁'_w : DifferentiableWithinAt ℝ (derivWithin k₁ univ) univ t := by
    rw [derivWithin_univ]; exact hk₁'.differentiableWithinAt
  simpa only [alongCurveWithin_univ, derivWithin_univ, h2] using
    alongCurveWithin_three_T (mem_univ t) hη₂ hw hT.differentiableWithinAt
      (fun r _ ↦ (hN r).differentiableWithinAt) hB.differentiableWithinAt
      (fun r _ ↦ (hk₁ r).differentiableWithinAt) hk₁'_w hk₂.differentiableWithinAt

end FrenetEquations

section Witnesses

private theorem trivializationAt_symm_vectorSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, F)) (by simp)

private theorem abs_triple_le_norm (x : ℝ × ℝ × ℝ) :
    |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ :=
  ⟨by simpa [Real.norm_eq_abs] using norm_fst_le x,
    by simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x),
    by simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x)⟩

/-- Constant Minkowski Lorentz metric `diag(1, -1, -1)` on `ℝ × ℝ × ℝ`. -/
noncomputable def lorentzMetric3 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := ℝ × ℝ × ℝ) :=
  let g₀ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun x ↦
          { toFun := fun y ↦ x.1 * y.1 - x.2.1 * y.2.1 - x.2.2 * y.2.2
            map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
            map_smul' := fun c y ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun x₁ x₂ ↦ by
          refine LinearMap.ext fun y ↦ ?_
          change (x₁ + x₂).1 * y.1 - (x₁ + x₂).2.1 * y.2.1 - (x₁ + x₂).2.2 * y.2.2 =
            (x₁.1 * y.1 - x₁.2.1 * y.2.1 - x₁.2.2 * y.2.2) +
            (x₂.1 * y.1 - x₂.2.1 * y.2.1 - x₂.2.2 * y.2.2)
          simp only [Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun c x ↦ by
          refine LinearMap.ext fun y ↦ ?_
          change (c • x).1 * y.1 - (c • x).2.1 * y.2.1 - (c • x).2.2 * y.2.2 =
            c * (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2 * y.2.2)
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
      3
      (fun x y ↦ by
        obtain ⟨hx1, hx2, hx3⟩ := abs_triple_le_norm x
        obtain ⟨hy1, hy2, hy3⟩ := abs_triple_le_norm y
        calc |x.1 * y.1 - x.2.1 * y.2.1 - x.2.2 * y.2.2|
            ≤ |x.1 * y.1 - x.2.1 * y.2.1| + |x.2.2 * y.2.2| := abs_sub _ _
          _ ≤ (|x.1 * y.1| + |x.2.1 * y.2.1|) + |x.2.2 * y.2.2| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |x.1| * |y.1| + |x.2.1| * |y.2.1| + |x.2.2| * |y.2.2| := by simp [abs_mul]
          _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := by gcongr
          _ = 3 * ‖x‖ * ‖y‖ := by ring)
  have hg₀ (x y : ℝ × ℝ × ℝ) : g₀ x y = x.1 * y.1 - x.2.1 * y.2.1 - x.2.2 * y.2.2 :=
    LinearMap.mkContinuous₂_apply _ _ x y
  { toContMDiffSection :=
      ⟨fun x ↦
        let e := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x
        e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) g₀,
        by
          intro x₀; rw [contMDiffAt_section_iff]; convert contMDiffAt_const (c := g₀) using 1
          refine funext fun y ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
          simp only [hom_trivializationAt_apply]
          rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
          simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
            trivializationAt_symm_vectorSpace, ContinuousLinearEquiv.arrowCongr_apply]⟩
    symm _ := ⟨fun v w ↦ by
      simp only [ContMDiffSection.coeFn_mk, ContinuousLinearMap.toBilinForm_apply,
        ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply, hg₀]
      ring⟩
    nondegenerate x := by
      let e := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x
      have hsym (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
          g₀ (e v) (e w) = g₀ (e w) (e v) := by simp only [hg₀]; ring
      have hleft (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)
          (hv : ∀ w, g₀ (e v) (e w) = 0) : v = 0 := by
        apply e.injective
        have h1 := hv (e.symm (1, 0, 0))
        have h2 := hv (e.symm (0, 1, 0))
        have h3 := hv (e.symm (0, 0, 1))
        simp only [e, ContinuousLinearEquiv.apply_symm_apply, hg₀] at h1 h2 h3
        rw [map_zero]; ext <;> dsimp <;> linarith
      refine ⟨fun v hv ↦ hleft v fun w ↦ ?_, fun w hw ↦ hleft w fun v ↦ (hsym w v).trans ?_⟩
      · simpa only [ContMDiffSection.coeFn_mk, ContinuousLinearMap.toBilinForm_apply,
          ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
          ContinuousLinearEquiv.symm_symm, e] using hv w
      · simpa only [ContMDiffSection.coeFn_mk, ContinuousLinearMap.toBilinForm_apply,
          ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
          ContinuousLinearEquiv.symm_symm, e] using hw v }

/-- Evaluation formula for `TauCeti.Manifold.lorentzMetric3`. -/
@[simp]
theorem lorentzMetric3_apply (x : ℝ × ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    lorentzMetric3 x v w =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x w).1 -
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x w).2.1 -
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x v).2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x w).2.2 := by
  change (lorentzMetric3.toContMDiffSection x) v w = _
  dsimp only [lorentzMetric3]
  simp only [ContMDiffSection.coeFn_mk, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply]
  exact LinearMap.mkContinuous₂_apply _ _ _ _

/-- Canonical flat covariant derivative on a real normed space `E`, given by the ordinary
Fréchet derivative `fderiv ℝ`. -/
noncomputable def flatCovariantDerivative (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) where
  toFun σ x :=
    (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.toContinuousLinearMap ∘L
      fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x ∘L
      (tangentSpaceCastModel 𝓘(ℝ, E) x).toContinuousLinearMap
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ'} {x} hσ hσ' _ ↦ by
        have h1 : DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        have h2 : DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ' y)) x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ'
        ext v; apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
        simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
          Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, add_apply, map_add]
        have hfun : (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y ((σ + σ') y)) =
            (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) +
              (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ' y)) := funext fun y ↦ map_add _ _ _
        rw [hfun, fderiv_add h1 h2, add_apply]
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have h1 : DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hσ
        ext v; apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
        simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
          Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
        have hfun : (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y ((g • σ) y)) =
            fun y ↦ g y • tangentSpaceCastModel 𝓘(ℝ, E) y (σ y) :=
          funext fun y ↦ map_smul _ _ _
        rw [hfun, fderiv_fun_smul hg.differentiableAt h1]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [mvfderiv_eq_fderiv]; rfl }

/-- Evaluation formula for `TauCeti.Manifold.flatCovariantDerivative`. -/
@[simp]
theorem flatCovariantDerivative_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ∀ x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (flatCovariantDerivative E σ x v) =
      fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x
        (tangentSpaceCastModel 𝓘(ℝ, E) x v) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Constant vector fields in `E` have zero flat covariant derivative. -/
@[simp]
theorem flatCovariantDerivative_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (x : E) :
    flatCovariantDerivative E (fun y : E ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm v) x = 0 := by
  ext u; apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [zero_apply, map_zero, flatCovariantDerivative_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [fderiv_const_apply]; rfl

/-- Along any curve in a finite-dimensional real normed space `E`, the along-curve derivative of
`flatCovariantDerivative E` reduces to `derivWithin`. -/
theorem alongCurveWithin_flatCovariantDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (γ : ℝ → E)
    (V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)) (s : Set ℝ) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E) (γ t)
        (alongCurveWithin (flatCovariantDerivative E) γ V s t) =
      derivWithin (fun r ↦ tangentSpaceCastModel 𝓘(ℝ, E) (γ r) (V r)) s t := by
  have hcoord : sectionCoord ℝ (F := E) (V := TangentSpace 𝓘(ℝ, E)) γ V (γ t) =
      fun r ↦ tangentSpaceCastModel 𝓘(ℝ, E) (γ r) (V r) := by
    ext r; simp only [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl
  have hsymm (y : E) : tangentSpaceCastModel 𝓘(ℝ, E) (γ t)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).symmL ℝ (γ t) y) = y := by
    rw [TangentBundle.symmL_model_space]; rfl
  have hchr : christoffelMap (Module.finBasis ℝ E)
      ((flatCovariantDerivative E).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).baseSet))
      (γ t) (sectionCoord ℝ (F := E) γ V (γ t) t)
      (derivWithin (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ) s t) = 0 := by
    rw [christoffelMap_model_space]
    have hc : (fun _ : E ↦ sectionCoord ℝ (F := E) γ V (γ t) t) =
        fun y : E ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm
          (sectionCoord ℝ (F := E) γ V (γ t) t) := rfl
    rw [hc, flatCovariantDerivative_const]; rfl
  rw [alongCurveWithin_apply, hsymm, alongCurveInChartWithin_apply, hchr, add_zero, hcoord]

/-- Unrestricted along-curve derivative of `flatCovariantDerivative E` reduces to `deriv`. -/
theorem alongCurve_flatCovariantDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (γ : ℝ → E)
    (V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E) (γ t) (alongCurve (flatCovariantDerivative E) γ V t) =
      deriv (fun r ↦ tangentSpaceCastModel 𝓘(ℝ, E) (γ r) (V r)) t := by
  rw [← alongCurveWithin_univ, alongCurveWithin_flatCovariantDerivative, derivWithin_univ]

/-- Positive non-vacuity witness for `TauCeti.Manifold.IsOrthonormalTriadAt` on `ℝ × ℝ × ℝ` with
constant Lorentz metric `diag(1, -1, -1)`. -/
theorem exists_isOrthonormalTriadAt_lorentzMetric3 :
    ∃ (x : ℝ × ℝ × ℝ) (T N B : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) (η₁ η₂ η₃ : ℝ),
      IsOrthonormalTriadAt lorentzMetric3 x T N B η₁ η₂ η₃ :=
  ⟨(0, 0, 0),
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) ((0, 0, 0) : ℝ × ℝ × ℝ)).symm (1, 0, 0),
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) ((0, 0, 0) : ℝ × ℝ × ℝ)).symm (0, 1, 0),
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) ((0, 0, 0) : ℝ × ℝ × ℝ)).symm (0, 0, 1),
    1, -1, -1, by simp [isOrthonormalTriadAt_iff]⟩

/-- Negative non-tautology witness for `TauCeti.Manifold.IsOrthonormalTriadAt` on `ℝ × ℝ × ℝ`:
no causal sign choice turns a triad containing the null vector `(1, 1, 0)` into an orthonormal
triad for `lorentzMetric3`. -/
theorem exists_not_isOrthonormalTriadAt_lorentzMetric3 :
    ∃ (x : ℝ × ℝ × ℝ) (T N B : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
      ∀ η₁ η₂ η₃ : ℝ, ¬ IsOrthonormalTriadAt lorentzMetric3 x T N B η₁ η₂ η₃ := by
  let x₀ : ℝ × ℝ × ℝ := (0, 0, 0)
  let e := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) x₀
  refine ⟨x₀, e.symm (1, 1, 0), e.symm (0, 1, 0), e.symm (0, 0, 1), fun η₁ η₂ η₃ h ↦ ?_⟩
  obtain ⟨hη₁, _, _, hTT, _⟩ := h
  simp only [lorentzMetric3_apply, e, ContinuousLinearEquiv.apply_symm_apply] at hTT
  norm_num at hTT; rw [← hTT] at hη₁; norm_num at hη₁

/-- Positive non-vacuity witness for `TauCeti.Manifold.HasFrenetEquations` on `ℝ × ℝ × ℝ` with
nonzero curvature `k₁ = 4 / 3` and nonzero torsion `k₂ = -5 / 3` along a spacelike circular helix
with orthonormal Frenet triad for `lorentzMetric3`. -/
theorem exists_hasFrenetEquations_lorentzMetric3 :
    ∃ (γ : ℝ → ℝ × ℝ × ℝ) (T N B : ∀ r, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ r))
      (k₁ k₂ : ℝ → ℝ) (η₁ η₂ η₃ : ℝ),
      (∀ t, IsOrthonormalTriadAt lorentzMetric3 (γ t) (T t) (N t) (B t) η₁ η₂ η₃) ∧
      HasFrenetEquations (flatCovariantDerivative (ℝ × ℝ × ℝ)) γ T N B k₁ k₂ η₁ η₂ η₃ ∧
      k₁ 0 ≠ 0 ∧ k₂ 0 ≠ 0 := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (5 / 3 * t, 4 / 3 * Real.cos t, 4 / 3 * Real.sin t)
  let e (r : ℝ) := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ r)
  let T₀ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (5 / 3, -(4 / 3) * Real.sin t, 4 / 3 * Real.cos t)
  let N₀ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, Real.cos t, Real.sin t)
  let B₀ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (4 / 3, -(5 / 3) * Real.sin t, 5 / 3 * Real.cos t)
  refine ⟨γ, fun t ↦ (e t).symm (T₀ t), fun t ↦ (e t).symm (N₀ t), fun t ↦ (e t).symm (B₀ t),
    fun _ ↦ 4 / 3, fun _ ↦ -5 / 3, 1, -1, -1, ?_, ?_, by norm_num, by norm_num⟩
  · intro t
    simp only [isOrthonormalTriadAt_iff, lorentzMetric3_apply, e,
      ContinuousLinearEquiv.apply_symm_apply]
    have hsc := Real.sin_sq_add_cos_sq t
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [T₀, N₀, B₀]; nlinarith
  · intro t
    have hT : HasDerivAt T₀ (0, -(4 / 3) * Real.cos t, -(4 / 3) * Real.sin t) t := by
      refine (hasDerivAt_const t (5 / 3 : ℝ)).prodMk
        (((Real.hasDerivAt_sin t).const_mul (-(4 / 3))).prodMk
          ((Real.hasDerivAt_cos t).const_mul (4 / 3))) |>.congr_deriv ?_; ext <;> simp
    have hN : HasDerivAt N₀ (0, -Real.sin t, Real.cos t) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))
    have hB : HasDerivAt B₀ (0, -(5 / 3) * Real.cos t, -(5 / 3) * Real.sin t) t := by
      refine (hasDerivAt_const t (4 / 3 : ℝ)).prodMk
        (((Real.hasDerivAt_sin t).const_mul (-(5 / 3))).prodMk
          ((Real.hasDerivAt_cos t).const_mul (5 / 3))) |>.congr_deriv ?_; ext <;> simp
    refine ⟨(e t).injective ?_, (e t).injective ?_, (e t).injective ?_⟩
    · simp only [e, alongCurve_flatCovariantDerivative, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, hT.deriv]
      ext <;> dsimp [T₀, N₀] <;> ring
    · simp only [e, alongCurve_flatCovariantDerivative, map_add, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, hN.deriv]
      ext <;> dsimp [T₀, N₀, B₀] <;> ring
    · simp only [e, alongCurve_flatCovariantDerivative, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, hB.deriv]
      ext <;> dsimp [N₀, B₀] <;> ring

/-- Negative non-tautology witness for `TauCeti.Manifold.HasFrenetEquations` on `ℝ × ℝ × ℝ`:
an orthonormal triad along `γ t = (t, 0, 0)` rotating in the `yz`-plane while `N` stays along
`e₀` violates the first Frenet–Serret equation for every choice of `(k₁, k₂, η₁, η₂, η₃)`. -/
theorem exists_not_hasFrenetEquations_lorentzMetric3 :
    ∃ (γ : ℝ → ℝ × ℝ × ℝ) (T N B : ∀ r, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ r)),
      (∀ t, IsOrthonormalTriadAt lorentzMetric3 (γ t) (T t) (N t) (B t) (-1) 1 (-1)) ∧
      ∀ k₁ k₂ η₁ η₂ η₃,
        ¬ HasFrenetEquations (flatCovariantDerivative (ℝ × ℝ × ℝ)) γ T N B k₁ k₂ η₁ η₂ η₃ := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, 0, 0)
  let e (r : ℝ) := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ r)
  let T₀ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, Real.cos t, Real.sin t)
  let N₀ : ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 0, 0)
  let B₀ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, -Real.sin t, Real.cos t)
  refine ⟨γ, fun t ↦ (e t).symm (T₀ t), fun t ↦ (e t).symm (N₀ t), fun t ↦ (e t).symm (B₀ t),
    ?_, fun k₁ k₂ η₁ η₂ η₃ h ↦ ?_⟩
  · intro t
    simp only [isOrthonormalTriadAt_iff, lorentzMetric3_apply, e,
      ContinuousLinearEquiv.apply_symm_apply]
    have hsc := Real.sin_sq_add_cos_sq t
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [T₀, N₀, B₀]; nlinarith
  · have hT0 : HasDerivAt T₀ (0, -Real.sin 0, Real.cos 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((Real.hasDerivAt_cos 0).prodMk (Real.hasDerivAt_sin 0))
    have h0 := congr_arg (e 0) (h 0).1
    simp only [e, alongCurve_flatCovariantDerivative, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, hT0.deriv] at h0
    have hsnd := congr_arg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) h0
    simp [N₀] at hsnd

end Witnesses

end TauCeti.Manifold
