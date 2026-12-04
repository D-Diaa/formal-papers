module

public import PaperLib.NumberTheory.BinaryQuadraticForm.BhargavaCube.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection

/-!
# Slice Forms, Cayley's Hyperdeterminant, and the `SL(2, R)³` Action on Bhargava Cubes

This module attaches to every `2 × 2 × 2` Bhargava cube `A` over a commutative ring `R` its three
slice binary quadratic forms `sliceForm d A` (`d ∈ {0, 1, 2}`), Cayley's homogeneous quartic
`2 × 2 × 2` hyperdeterminant `hyperdet A`, the directional `SL(2, R)` actions `actDir`, and the
triply symmetric `SL(2, R)³` distributive action on `BhargavaCube R`. It establishes that all three
slice forms share discriminant `A.hyperdet`, proves equivariance under `Perm (Fin 3)` and
`SL(2, R)³`, proves the universal characteristic-free bilinear evaluation identity, and constructs
the canonical Dirichlet united cube `unitedCube a₁ a₂ B C` together with its slice forms and
reflections.

## Main declarations

* `TauCeti.BhargavaCube.sliceForm`, `hyperdet`, `actDir`, `instSMulSL2Prod`,
  `instMulActionSL2Prod`, `instDistribMulActionSL2Prod`, `instSMulCommClassSL2Prod`:
  coordinate slice forms, Cayley's hyperdeterminant, directional `SL(2, R)` actions, and the
  `R`-linear `SL(2, R)³` action on `BhargavaCube R`.
* `TauCeti.BhargavaCube.discrim_sliceForm_eq_hyperdet`,
  `discrim_sliceForm_eq_discrim_sliceForm`, `sliceForm_permAxes`, `hyperdet_permAxes`,
  `sliceForm_actDir_self`, `sliceForm_actDir_ne`, `sliceForm_smul`, `hyperdet_smul_sl2`:
  coincidence of slice discriminants with Cayley's hyperdeterminant and equivariance under
  `Perm (Fin 3)` and `SL(2, R)³`.
* `TauCeti.BhargavaCube.eval_sliceForm_zero_mul_one`, `eval_sliceForm_zero_mul_one'`:
  universal characteristic-free bilinear evaluation identity
  `Q^{(0)}_A(u₀, u₁) Q^{(1)}_A(v₀, v₁) = Q^{(2)}_A(w₁, -w₀) = Q^{(2)}_A(-w₁, w₀)`.
* `TauCeti.BhargavaCube.unitedCube`, `sliceForm_zero_unitedCube`, `sliceForm_one_unitedCube`,
  `sliceForm_two_unitedCube`, `reflected_sliceForm_one_unitedCube`,
  `reflected_sliceForm_two_unitedCube`, `hyperdet_unitedCube`:
  canonical Dirichlet united cube over any commutative ring and its slice forms.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

namespace BhargavaCube

/-! ### Slice forms, Cayley's hyperdeterminant, and `SL(2, R)³` action -/

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `d`-th slice binary quadratic form `Q^{(d)}_A = Q_{U^{(d)}_A, V^{(d)}_A}` of a Bhargava
cube `A` over a commutative ring `R`. -/
def sliceForm (d : Fin 3) (A : BhargavaCube R) : BinaryQuadraticForm R :=
  BinaryQuadraticForm.ofMatrixPair (A.slicePair d).1 (A.slicePair d).2

/-- Definitional formula for `sliceForm` via `BinaryQuadraticForm.ofMatrixPair`. -/
theorem sliceForm_def (d : Fin 3) (A : BhargavaCube R) :
    A.sliceForm d = BinaryQuadraticForm.ofMatrixPair (A.slicePair d).1 (A.slicePair d).2 := by
  rfl

/-- Every slice binary quadratic form of the zero Bhargava cube is zero. -/
@[simp] theorem sliceForm_zero_cube (d : Fin 3) :
    (0 : BhargavaCube R).sliceForm d = 0 := by
  fin_cases d <;> (ext <;> simp [sliceForm_def, det_fin_two])

/-- Mapping cube entries along a ring homomorphism `φ : R →+* S` commutes with `sliceForm`. -/
@[simp] theorem sliceForm_map (φ : R →+* S) (d : Fin 3) (A : BhargavaCube R) :
    (A.map φ).sliceForm d = (A.sliceForm d).map φ := by
  fin_cases d <;> (ext <;> simp [sliceForm_def, det_fin_two])

/-- Cayley's `2 × 2 × 2` hyperdeterminant of a Bhargava cube `A` over a commutative ring `R`. -/
def hyperdet (A : BhargavaCube R) : R :=
  A 0 0 0 ^ 2 * A 1 1 1 ^ 2 + A 0 0 1 ^ 2 * A 1 1 0 ^ 2 +
      A 0 1 0 ^ 2 * A 1 0 1 ^ 2 + A 0 1 1 ^ 2 * A 1 0 0 ^ 2 -
    2 * (A 0 0 0 * A 0 0 1 * A 1 1 0 * A 1 1 1 +
         A 0 0 0 * A 0 1 0 * A 1 0 1 * A 1 1 1 +
         A 0 0 0 * A 1 0 0 * A 0 1 1 * A 1 1 1 +
         A 0 0 1 * A 0 1 0 * A 1 0 1 * A 1 1 0 +
         A 0 0 1 * A 1 0 0 * A 0 1 1 * A 1 1 0 +
         A 0 1 0 * A 1 0 0 * A 0 1 1 * A 1 0 1) +
    4 * (A 0 0 0 * A 0 1 1 * A 1 0 1 * A 1 1 0 +
         A 0 0 1 * A 0 1 0 * A 1 0 0 * A 1 1 1)

/-- Explicit quartic polynomial defining formula for Cayley's `hyperdet`. -/
theorem hyperdet_def (A : BhargavaCube R) :
    A.hyperdet =
      A 0 0 0 ^ 2 * A 1 1 1 ^ 2 + A 0 0 1 ^ 2 * A 1 1 0 ^ 2 +
          A 0 1 0 ^ 2 * A 1 0 1 ^ 2 + A 0 1 1 ^ 2 * A 1 0 0 ^ 2 -
        2 * (A 0 0 0 * A 0 0 1 * A 1 1 0 * A 1 1 1 +
             A 0 0 0 * A 0 1 0 * A 1 0 1 * A 1 1 1 +
             A 0 0 0 * A 1 0 0 * A 0 1 1 * A 1 1 1 +
             A 0 0 1 * A 0 1 0 * A 1 0 1 * A 1 1 0 +
             A 0 0 1 * A 1 0 0 * A 0 1 1 * A 1 1 0 +
             A 0 1 0 * A 1 0 0 * A 0 1 1 * A 1 0 1) +
        4 * (A 0 0 0 * A 0 1 1 * A 1 0 1 * A 1 1 0 +
             A 0 0 1 * A 0 1 0 * A 1 0 0 * A 1 1 1) := by
  rfl

/-- Cayley's hyperdeterminant of the zero Bhargava cube is `0`. -/
@[simp] theorem hyperdet_zero : (0 : BhargavaCube R).hyperdet = 0 := by
  simp [hyperdet_def]

/-- Negating a Bhargava cube leaves its degree-`4` Cayley hyperdeterminant unchanged. -/
@[simp] theorem hyperdet_neg (A : BhargavaCube R) : (-A).hyperdet = A.hyperdet := by
  simp only [hyperdet_def, neg_apply]
  ring

/-- Cayley's hyperdeterminant is homogeneous of degree `4` under scalar multiplication. -/
@[simp] theorem hyperdet_smul (r : R) (A : BhargavaCube R) :
    (r • A).hyperdet = r ^ 4 * A.hyperdet := by
  simp only [hyperdet_def, smul_apply, smul_eq_mul]
  ring

/-- Mapping cube entries along a ring homomorphism `φ : R →+* S` maps Cayley's hyperdeterminant. -/
@[simp] theorem hyperdet_map (φ : R →+* S) (A : BhargavaCube R) :
    (A.map φ).hyperdet = φ A.hyperdet := by
  simp [hyperdet_def, map_ofNat]

private def adjLinear (γ : SL(2, R)) (f : Fin 2 → R) (t : Fin 2) : R :=
  if t = 0 then γ 1 1 * f 0 - γ 1 0 * f 1 else -γ 0 1 * f 0 + γ 0 0 * f 1

/-- Act on the `d`-th tensor index of a Bhargava cube `A` via the adjugate of `γ ∈ SL(2, R)`:
replacing `(U^{(d)}_A, V^{(d)}_A)` by `(s U^{(d)}_A - r V^{(d)}_A, -q U^{(d)}_A + p V^{(d)}_A)`
for `γ = !![p, q; r, s]`. -/
def actDir (d : Fin 3) (γ : SL(2, R)) (A : BhargavaCube R) : BhargavaCube R :=
  match d with
  | 0 => ⟨fun i j k ↦ adjLinear γ (fun i' ↦ A i' j k) i⟩
  | 1 => ⟨fun i j k ↦ adjLinear γ (fun j' ↦ A i j' k) j⟩
  | 2 => ⟨fun i j k ↦ adjLinear γ (fun k' ↦ A i j k') k⟩

/-- Entrywise evaluation formula for the directional action `actDir 0`. -/
theorem actDir_zero_apply (γ : SL(2, R)) (A : BhargavaCube R) (i j k : Fin 2) :
    A.actDir 0 γ i j k =
      if i = 0 then γ 1 1 * A 0 j k - γ 1 0 * A 1 j k
      else -γ 0 1 * A 0 j k + γ 0 0 * A 1 j k := by rfl

/-- Entrywise evaluation formula for the directional action `actDir 1`. -/
theorem actDir_one_apply (γ : SL(2, R)) (A : BhargavaCube R) (i j k : Fin 2) :
    A.actDir 1 γ i j k =
      if j = 0 then γ 1 1 * A i 0 k - γ 1 0 * A i 1 k
      else -γ 0 1 * A i 0 k + γ 0 0 * A i 1 k := by rfl

/-- Entrywise evaluation formula for the directional action `actDir 2`. -/
theorem actDir_two_apply (γ : SL(2, R)) (A : BhargavaCube R) (i j k : Fin 2) :
    A.actDir 2 γ i j k =
      if k = 0 then γ 1 1 * A i j 0 - γ 1 0 * A i j 1
      else -γ 0 1 * A i j 0 + γ 0 0 * A i j 1 := by rfl

/-- The identity matrix `1 ∈ SL(2, R)` acts trivially along every coordinate direction. -/
@[simp] theorem actDir_one (d : Fin 3) (A : BhargavaCube R) :
    A.actDir d 1 = A := by
  fin_cases d <;>
    (ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_one_apply, actDir_two_apply])

/-- Directional actions along the same coordinate index compose covariantly as a left action. -/
theorem actDir_mul (d : Fin 3) (γ δ : SL(2, R)) (A : BhargavaCube R) :
    A.actDir d (γ * δ) = (A.actDir d δ).actDir d γ := by
  fin_cases d <;>
    (ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        actDir_zero_apply, actDir_one_apply, actDir_two_apply, ↓reduceIte, one_ne_zero,
        SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring)

/-- Directional actions along distinct coordinate indices commute. -/
theorem actDir_comm {d₁ d₂ : Fin 3} (hne : d₁ ≠ d₂) (γ₁ γ₂ : SL(2, R)) (A : BhargavaCube R) :
    (A.actDir d₂ γ₂).actDir d₁ γ₁ = (A.actDir d₁ γ₁).actDir d₂ γ₂ := by
  fin_cases d₁ <;> fin_cases d₂
  · exact (hne rfl).elim
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_one_apply] <;> ring
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_two_apply] <;> ring
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_one_apply] <;> ring
  · exact (hne rfl).elim
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_one_apply, actDir_two_apply] <;> ring
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_two_apply] <;> ring
  · ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_one_apply, actDir_two_apply] <;> ring
  · exact (hne rfl).elim

/-- The directional `SL(2, R)` action fixes the zero Bhargava cube. -/
@[simp] theorem actDir_zero_cube (d : Fin 3) (γ : SL(2, R)) :
    (0 : BhargavaCube R).actDir d γ = 0 := by
  fin_cases d <;>
    (ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actDir_zero_apply, actDir_one_apply, actDir_two_apply])

/-- The directional `SL(2, R)` action distributes over addition of Bhargava cubes. -/
@[simp] theorem actDir_add (d : Fin 3) (γ : SL(2, R)) (A B : BhargavaCube R) :
    (A + B).actDir d γ = A.actDir d γ + B.actDir d γ := by
  fin_cases d <;>
    (ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        actDir_zero_apply, actDir_one_apply, actDir_two_apply, add_apply, ↓reduceIte,
        one_ne_zero] <;>
      ring)

/-- Left scalar action of `(γ₀, γ₁, γ₂) ∈ SL(2, R) × SL(2, R) × SL(2, R)` on `BhargavaCube R`
by simultaneous adjugate contraction on the three tensor indices. -/
instance instSMulSL2Prod : SMul (SL(2, R) × SL(2, R) × SL(2, R)) (BhargavaCube R) where
  smul g A := ((A.actDir 2 g.2.2).actDir 1 g.2.1).actDir 0 g.1

/-- Expresses the `SL(2, R)³` scalar action on `BhargavaCube R` in terms of `actDir`. -/
theorem smul_eq_actDir (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    g • A = ((A.actDir 2 g.2.2).actDir 1 g.2.1).actDir 0 g.1 := by rfl

/-- `SL(2, R) × SL(2, R) × SL(2, R)` acts on the left of `BhargavaCube R`. -/
instance instMulActionSL2Prod :
    MulAction (SL(2, R) × SL(2, R) × SL(2, R)) (BhargavaCube R) where
  one_smul A := by simp [smul_eq_actDir]
  mul_smul g h A := by
    simp only [smul_eq_actDir, Prod.fst_mul, Prod.snd_mul]
    rw [actDir_mul, actDir_mul, actDir_mul]
    rw [actDir_comm (by decide : (1 : Fin 3) ≠ 2) h.2.1 g.2.2]
    rw [actDir_comm (by decide : (0 : Fin 3) ≠ 1) h.1 g.2.1]
    rw [actDir_comm (by decide : (0 : Fin 3) ≠ 2) h.1 g.2.2]

/-- `SL(2, R) × SL(2, R) × SL(2, R)` acts by `R`-linear automorphisms on `BhargavaCube R`. -/
instance instDistribMulActionSL2Prod :
    DistribMulAction (SL(2, R) × SL(2, R) × SL(2, R)) (BhargavaCube R) where
  __ := instMulActionSL2Prod
  smul_zero g := by simp [smul_eq_actDir]
  smul_add g A B := by simp [smul_eq_actDir]

/-- Scaling the cube entries by `R` commutes with the `SL(2, R)³`-action. -/
instance instSMulCommClassSL2Prod :
    SMulCommClass R (SL(2, R) × SL(2, R) × SL(2, R)) (BhargavaCube R) where
  smul_comm r g A := by
    have hdir (d : Fin 3) (γ : SL(2, R)) (B : BhargavaCube R) :
        (r • B).actDir d γ = r • B.actDir d γ := by
      fin_cases d <;>
        (ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            actDir_zero_apply, actDir_one_apply, actDir_two_apply, smul_apply, smul_eq_mul,
            ↓reduceIte, one_ne_zero] <;>
          ring)
    simp [smul_eq_actDir, hdir]

/-! ### Hyperdeterminant coincidence, cube equivariance, and universal bilinear identity -/

/-- Every slice binary quadratic form `Q^{(d)}_A` (`d ∈ {0, 1, 2}`) has discriminant equal to
Cayley's `2 × 2 × 2` hyperdeterminant `A.hyperdet`. -/
@[simp] theorem discrim_sliceForm_eq_hyperdet (d : Fin 3) (A : BhargavaCube R) :
    (A.sliceForm d).discrim = A.hyperdet := by
  fin_cases d <;>
    (rw [BinaryQuadraticForm.discrim_def]
     change (A.sliceForm _).b ^ 2 - 4 * (A.sliceForm _).a * (A.sliceForm _).c = A.hyperdet
     simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sliceForm_def,
       slicePair_zero, slicePair_one, slicePair_two, BinaryQuadraticForm.ofMatrixPair_a,
       BinaryQuadraticForm.ofMatrixPair_b, BinaryQuadraticForm.ofMatrixPair_c, det_fin_two,
       of_apply, hyperdet_def]
     ring)

/-- Any two slice forms `Q^{(d₁)}_A` and `Q^{(d₂)}_A` of a Bhargava cube share the same
discriminant. -/
theorem discrim_sliceForm_eq_discrim_sliceForm (d₁ d₂ : Fin 3) (A : BhargavaCube R) :
    (A.sliceForm d₁).discrim = (A.sliceForm d₂).discrim := by
  rw [discrim_sliceForm_eq_hyperdet, discrim_sliceForm_eq_hyperdet]

private lemma sliceForm_permAxes_swap (x y d : Fin 3) (A : BhargavaCube R) :
    (A.permAxes (Equiv.swap x y)).sliceForm d = A.sliceForm (Equiv.swap x y d) := by
  fin_cases x <;> fin_cases y <;> fin_cases d <;>
    (ext <;>
      simp [sliceForm_def, slicePair_def, det_fin_two, Equiv.swap_apply_def] <;>
      ring)

/-- Permuting the coordinate axes of `A` by `σ : Equiv.Perm (Fin 3)` permutes the slice forms via
`(A.permAxes σ).sliceForm d = A.sliceForm (σ d)`. -/
@[simp] theorem sliceForm_permAxes (σ : Equiv.Perm (Fin 3)) (A : BhargavaCube R) (d : Fin 3) :
    (A.permAxes σ).sliceForm d = A.sliceForm (σ d) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing A with
  | one =>
    rw [permAxes_one]
    rfl
  | swap_mul f x y _ ih =>
    rw [← permAxes_permAxes, ih, sliceForm_permAxes_swap, Equiv.Perm.mul_apply]

/-- Cayley's hyperdeterminant is invariant under all `3! = 6` coordinate axis permutations. -/
@[simp] theorem hyperdet_permAxes (σ : Equiv.Perm (Fin 3)) (A : BhargavaCube R) :
    (A.permAxes σ).hyperdet = A.hyperdet := by
  rw [← discrim_sliceForm_eq_hyperdet 0, sliceForm_permAxes, discrim_sliceForm_eq_hyperdet]

/-- Acting in direction `d` by `γ ∈ SL(2, R)` transforms `A.sliceForm d` to `γ • A.sliceForm d`. -/
@[simp] theorem sliceForm_actDir_self (d : Fin 3) (γ : SL(2, R)) (A : BhargavaCube R) :
    (A.actDir d γ).sliceForm d = γ • A.sliceForm d := by
  fin_cases d <;>
    (ext <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sliceForm_def,
        slicePair_zero, slicePair_one, slicePair_two, BinaryQuadraticForm.ofMatrixPair_a,
        BinaryQuadraticForm.ofMatrixPair_b, BinaryQuadraticForm.ofMatrixPair_c,
        BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b, BinaryQuadraticForm.smul_c,
        det_fin_two, of_apply, actDir_zero_apply, actDir_one_apply, actDir_two_apply, ↓reduceIte,
        one_ne_zero] <;>
      ring)

private noncomputable def invTransposeSL (γ : SL(2, R)) : SL(2, R) :=
  γ⁻¹.transpose

private lemma coe_invTransposeSL (γ : SL(2, R)) :
    (invTransposeSL γ : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![γ 1 1, -γ 1 0], ![-γ 0 1, γ 0 0]] := by
  ext i j
  rw [invTransposeSL, SpecialLinearGroup.coe_transpose, transpose_apply,
    SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;> rfl

/-- Acting in direction `d` by `γ ∈ SL(2, R)` leaves `A.sliceForm d'` unchanged for every
`d' ≠ d`. -/
theorem sliceForm_actDir_ne {d d' : Fin 3} (hne : d' ≠ d) (γ : SL(2, R)) (A : BhargavaCube R) :
    (A.actDir d γ).sliceForm d' = A.sliceForm d' := by
  have hleft {P : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R}
      (hU : P.1 = (invTransposeSL γ : Matrix (Fin 2) (Fin 2) R) * (A.slicePair d').1)
      (hV : P.2 = (invTransposeSL γ : Matrix (Fin 2) (Fin 2) R) * (A.slicePair d').2) :
      BinaryQuadraticForm.ofMatrixPair P.1 P.2 = A.sliceForm d' := by
    rw [hU, hV, BinaryQuadraticForm.ofMatrixPair_mul_left_sl2, ← sliceForm_def]
  have hright {P : Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R}
      (hU : P.1 = (A.slicePair d').1 * ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R))
      (hV : P.2 = (A.slicePair d').2 * ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) :
      BinaryQuadraticForm.ofMatrixPair P.1 P.2 = A.sliceForm d' := by
    rw [hU, hV, BinaryQuadraticForm.ofMatrixPair_mul_right_sl2, ← sliceForm_def]
  fin_cases d <;> fin_cases d'
  · exact (hne rfl).elim
  · refine hleft ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [coe_invTransposeSL, actDir_zero_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  · refine hleft ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [coe_invTransposeSL, actDir_zero_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  · refine hleft ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [coe_invTransposeSL, actDir_one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  · exact (hne rfl).elim
  · refine hright ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.adjugate_fin_two, actDir_one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring)
  · refine hright ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.adjugate_fin_two, actDir_two_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring)
  · refine hright ?_ ?_ <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.adjugate_fin_two, actDir_two_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring)
  · exact (hne rfl).elim

/-- The `0`-th slice form of `g • A` equals `g.1 • A.sliceForm 0`. -/
@[simp] theorem sliceForm_zero_smul (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    (g • A).sliceForm 0 = g.1 • A.sliceForm 0 := by
  rw [smul_eq_actDir, sliceForm_actDir_self,
    sliceForm_actDir_ne (by decide : (0 : Fin 3) ≠ 1),
    sliceForm_actDir_ne (by decide : (0 : Fin 3) ≠ 2)]

/-- The `1`-st slice form of `g • A` equals `g.2.1 • A.sliceForm 1`. -/
@[simp] theorem sliceForm_one_smul (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    (g • A).sliceForm 1 = g.2.1 • A.sliceForm 1 := by
  rw [smul_eq_actDir, sliceForm_actDir_ne (by decide : (1 : Fin 3) ≠ 0),
    sliceForm_actDir_self, sliceForm_actDir_ne (by decide : (1 : Fin 3) ≠ 2)]

/-- The `2`-nd slice form of `g • A` equals `g.2.2 • A.sliceForm 2`. -/
@[simp] theorem sliceForm_two_smul (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    (g • A).sliceForm 2 = g.2.2 • A.sliceForm 2 := by
  rw [smul_eq_actDir, sliceForm_actDir_ne (by decide : (2 : Fin 3) ≠ 0),
    sliceForm_actDir_ne (by decide : (2 : Fin 3) ≠ 1), sliceForm_actDir_self]

/-- Equivariance of all three slice forms under `g = (γ₀, γ₁, γ₂) ∈ SL(2, R)³`:
`(g • A).sliceForm d = (![g.1, g.2.1, g.2.2] d) • A.sliceForm d`. -/
theorem sliceForm_smul (d : Fin 3) (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    (g • A).sliceForm d = (![g.1, g.2.1, g.2.2] d) • A.sliceForm d := by
  fin_cases d
  · exact sliceForm_zero_smul g A
  · exact sliceForm_one_smul g A
  · exact sliceForm_two_smul g A

/-- Cayley's hyperdeterminant is invariant under the left action of `SL(2, R)³`. -/
@[simp] theorem hyperdet_smul_sl2 (g : SL(2, R) × SL(2, R) × SL(2, R)) (A : BhargavaCube R) :
    (g • A).hyperdet = A.hyperdet := by
  rw [← discrim_sliceForm_eq_hyperdet 0, sliceForm_zero_smul, BinaryQuadraticForm.discrim_smul,
    discrim_sliceForm_eq_hyperdet]

/-- Universal characteristic-free bilinear evaluation identity over any commutative ring `R`:
`Q^{(0)}_A(u₀, u₁) * Q^{(1)}_A(v₀, v₁) = Q^{(2)}_A(w₁(u, v), -w₀(u, v))`. -/
theorem eval_sliceForm_zero_mul_one (A : BhargavaCube R) (u v : R × R) :
    (A.sliceForm 0).eval u.1 u.2 * (A.sliceForm 1).eval v.1 v.2 =
      (A.sliceForm 2).eval (A.contract01 u v).2 (-(A.contract01 u v).1) := by
  simp only [sliceForm_def, slicePair_zero, slicePair_one, slicePair_two,
    BinaryQuadraticForm.eval_def, BinaryQuadraticForm.ofMatrixPair_a,
    BinaryQuadraticForm.ofMatrixPair_b, BinaryQuadraticForm.ofMatrixPair_c,
    det_fin_two, of_apply, contract01_fst, contract01_snd]
  ring

/-- Sign-reversed form of the universal characteristic-free bilinear evaluation identity:
`Q^{(0)}_A(u₀, u₁) * Q^{(1)}_A(v₀, v₁) = Q^{(2)}_A(-w₁(u, v), w₀(u, v))`. -/
theorem eval_sliceForm_zero_mul_one' (A : BhargavaCube R) (u v : R × R) :
    (A.sliceForm 0).eval u.1 u.2 * (A.sliceForm 1).eval v.1 v.2 =
      (A.sliceForm 2).eval (-(A.contract01 u v).2) (A.contract01 u v).1 := by
  rw [eval_sliceForm_zero_mul_one]
  simp only [BinaryQuadraticForm.eval_def]
  ring

/-! ### Canonical Dirichlet united cube -/

/-- The canonical Dirichlet united cube `A_uni(a₁, a₂, B, C)` over a commutative ring `R`, with
front slice `!![0, a₁; 1, 0]` and back slice `!![a₂, B; 0, -C]`. -/
def unitedCube (a₁ a₂ B C : R) : BhargavaCube R :=
  ofOctuple 0 a₁ 1 0 a₂ B 0 (-C)

/-- Definitional formula for `unitedCube` in terms of `ofOctuple`. -/
theorem unitedCube_def (a₁ a₂ B C : R) :
    unitedCube a₁ a₂ B C = ofOctuple 0 a₁ 1 0 a₂ B 0 (-C) := by rfl

/-- The `0`-th slice form of `unitedCube a₁ a₂ B C` is `⟨a₁, B, a₂ * C⟩`. -/
@[simp, grind =] theorem sliceForm_zero_unitedCube (a₁ a₂ B C : R) :
    (unitedCube a₁ a₂ B C).sliceForm 0 = ⟨a₁, B, a₂ * C⟩ := by
  ext <;> simp [unitedCube_def, sliceForm_def, det_fin_two]

/-- The `1`-st slice form of `unitedCube a₁ a₂ B C` is `⟨a₁ * a₂, -B, C⟩`. -/
@[simp, grind =] theorem sliceForm_one_unitedCube (a₁ a₂ B C : R) :
    (unitedCube a₁ a₂ B C).sliceForm 1 = ⟨a₁ * a₂, -B, C⟩ := by
  ext <;> simp [unitedCube_def, sliceForm_def, det_fin_two]

/-- The `2`-nd slice form of `unitedCube a₁ a₂ B C` is `⟨a₂, B, a₁ * C⟩`. -/
@[simp, grind =] theorem sliceForm_two_unitedCube (a₁ a₂ B C : R) :
    (unitedCube a₁ a₂ B C).sliceForm 2 = ⟨a₂, B, a₁ * C⟩ := by
  ext <;> simp [unitedCube_def, sliceForm_def, det_fin_two]

/-- Reflecting the `1`-st slice form of `unitedCube a₁ a₂ B C` yields the Dirichlet composite
`⟨a₁ * a₂, B, C⟩`. -/
theorem reflected_sliceForm_one_unitedCube (a₁ a₂ B C : R) :
    ((unitedCube a₁ a₂ B C).sliceForm 1).reflected = ⟨a₁ * a₂, B, C⟩ := by
  ext <;> simp

/-- Reflecting the `2`-nd slice form of `unitedCube a₁ a₂ B C` yields `⟨a₂, -B, a₁ * C⟩`. -/
theorem reflected_sliceForm_two_unitedCube (a₁ a₂ B C : R) :
    ((unitedCube a₁ a₂ B C).sliceForm 2).reflected = ⟨a₂, -B, a₁ * C⟩ := by
  ext <;> simp

/-- Cayley's hyperdeterminant of `unitedCube a₁ a₂ B C` equals `B ^ 2 - 4 * a₁ * a₂ * C`. -/
@[simp, grind =] theorem hyperdet_unitedCube (a₁ a₂ B C : R) :
    (unitedCube a₁ a₂ B C).hyperdet = B ^ 2 - 4 * a₁ * a₂ * C := by
  simp only [unitedCube_def, hyperdet_def, ofOctuple_zero_zero_zero, ofOctuple_zero_zero_one,
    ofOctuple_zero_one_zero, ofOctuple_zero_one_one, ofOctuple_one_zero_zero,
    ofOctuple_one_zero_one, ofOctuple_one_one_zero, ofOctuple_one_one_one]
  ring

end CommRing

end BhargavaCube

end TauCeti
