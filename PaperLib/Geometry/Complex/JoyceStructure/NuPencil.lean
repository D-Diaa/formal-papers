/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.JoyceStructure.ComplexHyperkahler
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.VectorField

/-!
# Symplectic ν-Pencils, Plebański's Second Heavenly Equation, and the Linear Joyce Connection

Holomorphic coordinate and tangent-bundle theory of $\nu$-pencils of Ehresmann connections,
Plebański's second heavenly equation, Joyce symmetries, and the flat torsion-free linear Joyce
connection on $X = E \times E$ ($E = \mathrm{Fin}\; n \to \mathbb{C}$) with constant
nondegenerate skew-symmetric symplectic matrix $\omega$ and inverse $\eta$.

## Main definitions

* `PaperLib.JoyceStructure.partialZ`, `partialTheta`, `coordLieBracket`, `partialZDeriv`,
  `partialThetaDeriv`: coordinate vector fields, Lie bracket, and partial derivatives.
* `PaperLib.JoyceStructure.nuPencilLift`, `IsSymplecticNuPencil`, `plebanskiField`,
  `plebanskiLift`, `plebanskiResidual`, `IsPlebanskiSolution`: $\nu$-pencil lifts, symplecticness,
  and Plebański's second heavenly equation.
* `PaperLib.JoyceStructure.joyceScale`, `joyceInvolution`, `linearJoyceChristoffel`,
  `stdOmegaMatrix`, `stdEtaMatrix`, `cubicPlebanskiPotential`, `nonPlebanskiPotential`: Joyce
  symmetries, linear Joyce connection, and explicit witnesses on `Fin 2 → ℂ`.

## Main results

* `PaperLib.JoyceStructure.isSymplecticNuPencil_iff_base`, `isSymplecticNuPencil_plebanskiField`,
  `plebanskiField_isComplexHyperhermitian`: symplectic characterization and complex hyperhermitian
  realization.
* `PaperLib.JoyceStructure.coordLieBracket_plebanskiLift`,
  `coordLieBracket_plebanskiLift_eq_zero`, `partialThetaDeriv_nuPencil_symm_of_flat`,
  `partialThetaDeriv_plebanskiResidual_eq_zero_of_flat`: bracket–Plebański identity, flatness, and
  converse cross-symmetry.
* `PaperLib.JoyceStructure.plebanskiField_add_fiber_eq`, `plebanskiField_joyceScale`,
  `sum_mul_partialZDeriv_eq_neg`, `plebanskiField_joyceInvolution`, `linearJoyceChristoffel_symm`,
  `linearJoyceChristoffel_flat`: symmetry covariance, Euler identity, and flat $\nabla^J$.
* `PaperLib.JoyceStructure.isPlebanskiSolution_cubicPlebanskiPotential`,
  `linearJoyceChristoffel_cubicPlebanskiPotential_ne_zero`,
  `not_isPlebanskiSolution_nonPlebanskiPotential`: nontrivial witness and counterexample.

## References

* J. F. Plebański, *Some solutions of complex Einstein equations*, J. Math. Phys. 16 (1975),
  2395–2402, doi:10.1063/1.522505.
* D. Joyce, *Holomorphic generating functions for invariants counting coherent sheaves on
  Calabi–Yau 3-folds*, Geom. Topol. 11 (2007), 667–725, doi:10.2140/gt.2007.11.667.
* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), doi:10.1007/s11005-021-01388-z.
* T. Bridgeland, *Tau Functions from Joyce Structures*, SIGMA 20 (2024), 112,
  doi:10.3842/sigma.2024.112.
* M. Dunajski, *Solitons, Instantons, and Twistors*, Oxford Univ. Press, 2009, ISBN 9780198570622.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987, ISBN 3-540-15279-2.
-/

public section

namespace PaperLib.JoyceStructure

open scoped ContDiff Topology

/-! ### Coordinate vector fields and Lie bracket -/

section CoordinateFields

variable {n : ℕ}
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

/-- Coordinate partial derivative `∂ / ∂z_i` as a constant vector field on
`(Fin n → ℂ) × (Fin n → ℂ)`. -/
def partialZ (i : Fin n) : E₂ → E₂ := fun _ ↦ (Pi.single i 1, 0)

/-- Defining formula for `partialZ`. -/
theorem partialZ_def (i : Fin n) :
    partialZ i = fun _ : (Fin n → ℂ) × (Fin n → ℂ) ↦ (Pi.single i 1, 0) := by rfl

@[simp, grind =] theorem partialZ_apply (i : Fin n) (x : E₂) :
    partialZ i x = (Pi.single i 1, 0) := by rfl

/-- Coordinate partial derivative `∂ / ∂θ_i` as a constant vector field on
`(Fin n → ℂ) × (Fin n → ℂ)`. -/
def partialTheta (i : Fin n) : E₂ → E₂ := fun _ ↦ (0, Pi.single i 1)

/-- Defining formula for `partialTheta`. -/
theorem partialTheta_def (i : Fin n) :
    partialTheta i = fun _ : (Fin n → ℂ) × (Fin n → ℂ) ↦ (0, Pi.single i 1) := by rfl

@[simp, grind =] theorem partialTheta_apply (i : Fin n) (x : E₂) :
    partialTheta i x = (0, Pi.single i 1) := by rfl

/-- Lie bracket `[X, Y](x) = DY(x)(X(x)) - DX(x)(Y(x))` of holomorphic vector fields on
`(Fin n → ℂ) × (Fin n → ℂ)`. -/
noncomputable def coordLieBracket (X Y : E₂ → E₂) (x : E₂) : E₂ := VectorField.lieBracket ℂ X Y x

/-- Defining formula for `coordLieBracket`. -/
theorem coordLieBracket_def (X Y : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ))
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    coordLieBracket X Y x = fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x) := by rfl

@[simp, grind =] theorem coordLieBracket_apply (X Y : E₂ → E₂) (x : E₂) :
    coordLieBracket X Y x = fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x) := by rfl

/-- Antisymmetry of `coordLieBracket`. -/
theorem coordLieBracket_swap (X Y : E₂ → E₂) (x : E₂) :
    coordLieBracket X Y x = -coordLieBracket Y X x := VectorField.lieBracket_swap

theorem coordLieBracket_self (X : E₂ → E₂) (x : E₂) : coordLieBracket X X x = 0 := by
  simp [coordLieBracket_apply]

theorem coordLieBracket_partialZ (i j : Fin n) (x : E₂) :
    coordLieBracket (partialZ i) (partialZ j) x = 0 := by simp [partialZ_def]

theorem coordLieBracket_partialTheta (i j : Fin n) (x : E₂) :
    coordLieBracket (partialTheta i) (partialTheta j) x = 0 := by simp [partialTheta_def]

theorem coordLieBracket_partialZ_partialTheta (i j : Fin n) (x : E₂) :
    coordLieBracket (partialZ i) (partialTheta j) x = 0 := by simp [partialZ_def, partialTheta_def]

/-- Left additivity of `coordLieBracket`. -/
theorem coordLieBracket_add_left {X₁ X₂ Y : E₂ → E₂} {x : E₂}
    (h₁ : DifferentiableAt ℂ X₁ x) (h₂ : DifferentiableAt ℂ X₂ x) :
    coordLieBracket (X₁ + X₂) Y x = coordLieBracket X₁ Y x + coordLieBracket X₂ Y x :=
  VectorField.lieBracket_add_left h₁ h₂

/-- Right additivity of `coordLieBracket`. -/
theorem coordLieBracket_add_right {X Y₁ Y₂ : E₂ → E₂} {x : E₂}
    (h₁ : DifferentiableAt ℂ Y₁ x) (h₂ : DifferentiableAt ℂ Y₂ x) :
    coordLieBracket X (Y₁ + Y₂) x = coordLieBracket X Y₁ x + coordLieBracket X Y₂ x :=
  VectorField.lieBracket_add_right h₁ h₂

/-- Left scalar multiplication for `coordLieBracket`. -/
theorem coordLieBracket_const_smul_left (c : ℂ) {X Y : E₂ → E₂} {x : E₂}
    (hX : DifferentiableAt ℂ X x) : coordLieBracket (c • X) Y x = c • coordLieBracket X Y x :=
  VectorField.lieBracket_const_smul_left hX

/-- Right scalar multiplication for `coordLieBracket`. -/
theorem coordLieBracket_const_smul_right (c : ℂ) {X Y : E₂ → E₂} {x : E₂}
    (hY : DifferentiableAt ℂ Y x) : coordLieBracket X (c • Y) x = c • coordLieBracket X Y x :=
  VectorField.lieBracket_const_smul_right hY

end CoordinateFields

/-! ### Coordinate partial derivatives on `(Fin n → ℂ) × (Fin n → ℂ)` -/

section PartialDerivatives

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Coordinate partial derivative `∂ / ∂z_i` of a map `(Fin n → ℂ) × (Fin n → ℂ) → F`. -/
noncomputable def partialZDeriv (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) : F := fderiv ℂ f x (Pi.single i 1, 0)

/-- Coordinate partial derivative `∂ / ∂θ_i` of a map `(Fin n → ℂ) × (Fin n → ℂ) → F`. -/
noncomputable def partialThetaDeriv (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) : F := fderiv ℂ f x (0, Pi.single i 1)

/-- Defining formula for `partialZDeriv`. -/
theorem partialZDeriv_def (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    partialZDeriv f i x = fderiv ℂ f x (Pi.single i 1, 0) := by rfl

/-- Defining formula for `partialThetaDeriv`. -/
theorem partialThetaDeriv_def (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    partialThetaDeriv f i x = fderiv ℂ f x (0, Pi.single i 1) := by rfl

@[simp, grind =] theorem partialZDeriv_apply (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    partialZDeriv f i x = fderiv ℂ f x (Pi.single i 1, 0) := by rfl

@[simp, grind =] theorem partialThetaDeriv_apply (f : (Fin n → ℂ) × (Fin n → ℂ) → F) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    partialThetaDeriv f i x = fderiv ℂ f x (0, Pi.single i 1) := by rfl

/-- `partialZDeriv` as the derivative with respect to the base variable `z`. -/
theorem partialZDeriv_eq_fderiv_fst {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (i : Fin n) :
    partialZDeriv f i x = fderiv ℂ (fun z ↦ f (z, x.2)) x.1 (Pi.single i 1) := by
  rw [partialZDeriv_def, show (fun z ↦ f (z, x.2)) = f ∘ fun z ↦ (z, x.2) from rfl,
    fderiv_comp x.1 hf (hasFDerivAt_prodMk_left x.1 x.2).differentiableAt]
  simp [(hasFDerivAt_prodMk_left x.1 x.2).fderiv]

/-- `partialThetaDeriv` as the derivative with respect to the fiber variable `θ`. -/
theorem partialThetaDeriv_eq_fderiv_snd {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (i : Fin n) :
    partialThetaDeriv f i x = fderiv ℂ (fun θ ↦ f (x.1, θ)) x.2 (Pi.single i 1) := by
  rw [partialThetaDeriv_def, show (fun θ ↦ f (x.1, θ)) = f ∘ fun θ ↦ (x.1, θ) from rfl,
    fderiv_comp x.2 hf (hasFDerivAt_prodMk_right x.1 x.2).differentiableAt]
  simp [(hasFDerivAt_prodMk_right x.1 x.2).fderiv]

/-- Coordinate expansion of the Fréchet derivative on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
theorem fderiv_apply_prod_eq_sum {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    (x : (Fin n → ℂ) × (Fin n → ℂ)) (u v : Fin n → ℂ) :
    fderiv ℂ f x (u, v) =
      ∑ i, u i • partialZDeriv f i x + ∑ j, v j • partialThetaDeriv f j x := by
  have hdecomp : (u, v) =
      ∑ i : Fin n, u i • (Pi.single i 1, (0 : Fin n → ℂ)) +
      ∑ j : Fin n, v j • ((0 : Fin n → ℂ), Pi.single j 1) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, partialZDeriv_def, partialThetaDeriv_def]

private lemma contDiffAt_partialZDeriv {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} {m : ℕ∞ω} (hf : ContDiffAt ℂ (m + 1) f x) (i : Fin n) :
    ContDiffAt ℂ m (partialZDeriv f i) x :=
  (hf.fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_partialThetaDeriv {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} {m : ℕ∞ω} (hf : ContDiffAt ℂ (m + 1) f x) (i : Fin n) :
    ContDiffAt ℂ m (partialThetaDeriv f i) x :=
  (hf.fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const

private lemma fderiv_fderiv_eval {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : ContDiffAt ℂ 2 f x)
    (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    fderiv ℂ (fun y ↦ fderiv ℂ f y u) x v = fderiv ℂ (fderiv ℂ f) x v u := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hfd (differentiableAt_const _)]; simp

/-- Commutativity of `∂_{z_j}` and `∂_{θ_i}` for `C²` maps. -/
theorem partialZDeriv_comm_partialThetaDeriv {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : ContDiffAt ℂ 2 f x) (i j : Fin n) :
    partialZDeriv (partialThetaDeriv f i) j x = partialThetaDeriv (partialZDeriv f j) i x := by
  change fderiv ℂ (fun y ↦ fderiv ℂ f y (0, Pi.single i 1)) x (Pi.single j 1, 0) =
    fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single j 1, 0)) x (0, Pi.single i 1)
  rw [fderiv_fderiv_eval hf, fderiv_fderiv_eval hf, (hf.isSymmSndFDerivAt (by simp)).eq]

/-- Commutativity of `∂_{z_i}` and `∂_{z_j}` for `C²` maps. -/
theorem partialZDeriv_comm {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : ContDiffAt ℂ 2 f x) (i j : Fin n) :
    partialZDeriv (partialZDeriv f i) j x = partialZDeriv (partialZDeriv f j) i x := by
  change fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single i 1, 0)) x (Pi.single j 1, 0) =
    fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single j 1, 0)) x (Pi.single i 1, 0)
  rw [fderiv_fderiv_eval hf, fderiv_fderiv_eval hf, (hf.isSymmSndFDerivAt (by simp)).eq]

/-- Commutativity of `∂_{θ_i}` and `∂_{θ_j}` for `C²` maps. -/
theorem partialThetaDeriv_comm {f : (Fin n → ℂ) × (Fin n → ℂ) → F}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : ContDiffAt ℂ 2 f x) (i j : Fin n) :
    partialThetaDeriv (partialThetaDeriv f i) j x =
      partialThetaDeriv (partialThetaDeriv f j) i x := by
  change fderiv ℂ (fun y ↦ fderiv ℂ f y (0, Pi.single i 1)) x (0, Pi.single j 1) =
    fderiv ℂ (fun y ↦ fderiv ℂ f y (0, Pi.single j 1)) x (0, Pi.single i 1)
  rw [fderiv_fderiv_eval hf, fderiv_fderiv_eval hf, (hf.isSymmSndFDerivAt (by simp)).eq]

private lemma partialZDeriv_const_mul {f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (c : ℂ) (i : Fin n) :
    partialZDeriv (fun y ↦ c * f y) i x = c * partialZDeriv f i x := by
  simp only [partialZDeriv_def, fderiv_const_mul hf c, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma partialThetaDeriv_const_mul {f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (c : ℂ) (i : Fin n) :
    partialThetaDeriv (fun y ↦ c * f y) i x = c * partialThetaDeriv f i x := by
  simp only [partialThetaDeriv_def, fderiv_const_mul hf c, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]

private lemma partialZDeriv_sum {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) (i : Fin n) :
    partialZDeriv (fun y ↦ ∑ a ∈ s, f a y) i x = ∑ a ∈ s, partialZDeriv (f a) i x := by
  simp only [partialZDeriv_def, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

private lemma partialThetaDeriv_sum {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) (i : Fin n) :
    partialThetaDeriv (fun y ↦ ∑ a ∈ s, f a y) i x = ∑ a ∈ s, partialThetaDeriv (f a) i x := by
  simp only [partialThetaDeriv_def, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

private lemma partialThetaDeriv_sub {f g : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (i : Fin n) :
    partialThetaDeriv (fun y ↦ f y - g y) i x =
      partialThetaDeriv f i x - partialThetaDeriv g i x := by
  simp only [partialThetaDeriv_def, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply]

private lemma partialThetaDeriv_mul {f g : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin n → ℂ)} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (i : Fin n) :
    partialThetaDeriv (fun y ↦ f y * g y) i x =
      f x * partialThetaDeriv g i x + g x * partialThetaDeriv f i x := by
  simp only [partialThetaDeriv_def, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

end PartialDerivatives

/-! ### ν-Pencils of Ehresmann connections and symplectic potentials -/

section NuPencil

variable {n : ℕ}

private lemma matrix_skew_entry {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.transpose = -M)
    (a b : Fin n) : M a b = -M b a := by
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM b) a

private lemma toLinearMap₂'_single_single (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (r : Fin n) :
    Matrix.toLinearMap₂' ℂ M v (Pi.single r (1 : ℂ)) = ∑ a : Fin n, v a * M a r := by
  rw [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ) M v (Pi.single r (1 : ℂ))]
  simp [smul_eq_mul, Pi.single_apply]

/-- The `ν`-pencil horizontal lift `h_ε(∂_{z_i}) = ∂_{z_i} + ε⁻¹ ∂_{θ_i} + A_i` determined by a
fiber-endomorphism field `A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))`
and pencil parameter `ε : ℂ` (standing for `ε⁻¹`). -/
def nuPencilLift (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (i : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (Pi.single i 1, ε • Pi.single i 1 + A x (Pi.single i 1))

/-- Defining formula for `nuPencilLift`. -/
theorem nuPencilLift_def (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (i : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    nuPencilLift A ε i x = (Pi.single i 1, ε • Pi.single i 1 + A x (Pi.single i 1)) := by rfl

@[simp, grind =] theorem nuPencilLift_apply
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (i : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    nuPencilLift A ε i x = (Pi.single i 1, ε • Pi.single i 1 + A x (Pi.single i 1)) := by rfl

/-- Decomposition `nuPencilLift A ε i = nuPencilLift A 0 i + ε • partialTheta i`. -/
theorem nuPencilLift_eq_base_add_smul_partialTheta
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (i : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    nuPencilLift A ε i x = nuPencilLift A 0 i x + ε • partialTheta i x := by ext <;> simp [add_comm]

/-- Relation between `nuPencilLift A 0 i x` and `splitHorizontal (A x)`. -/
theorem nuPencilLift_zero_eq_splitHorizontal
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (i : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    nuPencilLift A 0 i x = splitHorizontal (A x) (Pi.single i 1) := by ext <;> simp

/-- `ω`-symmetry predicate characterizing symplecticness of the `ν`-pencil connection
`h_ε = h + ε⁻¹ v` with respect to the constant symplectic form `ωM`:
`∂_{θ_p} (∑_r ωM_{rq} (ε δ_{ir} + A_{ir})) = ∂_{θ_q} (∑_r ωM_{rp} (ε δ_{ir} + A_{ir}))`. -/
def IsSymplecticNuPencil (ωM : Matrix (Fin n) (Fin n) ℂ)
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (U : Set ((Fin n → ℂ) × (Fin n → ℂ))) : Prop :=
  ∀ x ∈ U, ∀ i p q : Fin n,
    partialThetaDeriv (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
        (ε • Pi.single i (1 : ℂ) + A y (Pi.single i (1 : ℂ))) (Pi.single p (1 : ℂ))) q x =
      partialThetaDeriv (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
        (ε • Pi.single i (1 : ℂ) + A y (Pi.single i (1 : ℂ))) (Pi.single q (1 : ℂ))) p x

/-- Defining equivalence for `IsSymplecticNuPencil`. -/
theorem isSymplecticNuPencil_iff (ωM : Matrix (Fin n) (Fin n) ℂ)
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (U : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    IsSymplecticNuPencil ωM A ε U ↔
      ∀ x ∈ U, ∀ i p q : Fin n,
        partialThetaDeriv (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
            (ε • Pi.single i (1 : ℂ) + A y (Pi.single i (1 : ℂ))) (Pi.single p (1 : ℂ))) q x =
          partialThetaDeriv (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
            (ε • Pi.single i (1 : ℂ) + A y (Pi.single i (1 : ℂ)))
            (Pi.single q (1 : ℂ))) p x := Iff.rfl

/-- Constant vertical translation along fibers (`ε • v`) preserves the symplectic condition:
a `ν`-pencil connection `h + ε⁻¹ v` is symplectic if and only if `h` is symplectic. -/
theorem isSymplecticNuPencil_iff_base (ωM : Matrix (Fin n) (Fin n) ℂ)
    (A : (Fin n → ℂ) × (Fin n → ℂ) → ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
    (ε : ℂ) (U : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    IsSymplecticNuPencil ωM A ε U ↔ IsSymplecticNuPencil ωM A 0 U := by
  simp only [isSymplecticNuPencil_iff, zero_smul, zero_add]
  refine forall₅_congr fun x _ i p q ↦ ?_
  have hconst : ∀ r : Fin n,
      (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
        (ε • (Pi.single i 1 : Fin n → ℂ) + A y (Pi.single i 1)) (Pi.single r (1 : ℂ))) =
      fun y ↦ Matrix.toLinearMap₂' ℂ ωM (ε • (Pi.single i 1 : Fin n → ℂ)) (Pi.single r (1 : ℂ)) +
        Matrix.toLinearMap₂' ℂ ωM (A y (Pi.single i 1)) (Pi.single r (1 : ℂ)) := fun r ↦ by
    funext y; simp only [map_add, LinearMap.add_apply]
  rw [hconst p, hconst q]; simp only [partialThetaDeriv_def, fderiv_const_add]

/-- The Plebański fiber-endomorphism field `A_{iq}(x) = ∑ p, η_{pq} ∂_{θ_i} ∂_{θ_p} W(x)`
associated to a potential `W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ` and inverse matrix `η`. -/
noncomputable def plebanskiField (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.toLin' (Matrix.of fun q i ↦ ∑ p : Fin n, η p q *
    partialThetaDeriv (partialThetaDeriv W i) p x)

/-- Defining formula for `plebanskiField`. -/
theorem plebanskiField_def (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    plebanskiField η W x = Matrix.toLin' (Matrix.of fun q i ↦ ∑ p : Fin n, η p q *
      partialThetaDeriv (partialThetaDeriv W i) p x) := by rfl

@[simp, grind =] theorem plebanskiField_apply_single (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ)) (i q : Fin n) :
    plebanskiField η W x (Pi.single i 1) q =
      ∑ p : Fin n, η p q * partialThetaDeriv (partialThetaDeriv W i) p x := by
  rw [plebanskiField_def, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Evaluation of `plebanskiField η W x` on an arbitrary vector `w : Fin n → ℂ`. -/
theorem plebanskiField_apply (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ))
    (w : Fin n → ℂ) (q : Fin n) :
    plebanskiField η W x w q =
      ∑ i : Fin n, w i * ∑ p : Fin n, η p q * partialThetaDeriv (partialThetaDeriv W i) p x := by
  rw [plebanskiField_def, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ (w i)

/-- The `ν`-pencil horizontal lift `h_ε(∂_{z_i})` generated by a potential `W`. -/
noncomputable def plebanskiLift (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (ε : ℂ) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  nuPencilLift (plebanskiField η W) ε i x

/-- Defining formula for `plebanskiLift`. -/
theorem plebanskiLift_def (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (ε : ℂ) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    plebanskiLift η W ε i x = nuPencilLift (plebanskiField η W) ε i x := by rfl

@[simp, grind =] theorem plebanskiLift_apply (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (ε : ℂ) (i : Fin n)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    plebanskiLift η W ε i x = (Pi.single i 1, ε • Pi.single i 1 + fun q ↦
      ∑ p : Fin n, η p q * partialThetaDeriv (partialThetaDeriv W i) p x) := by
  rw [plebanskiLift_def, nuPencilLift_apply]; ext q <;> simp [plebanskiField_apply_single]

/-- Inverting `η` by `ω` recovers the Hessian `-∂²_{θ_i θ_j} W`:
when `ω * η = 1` and `ηᵀ = -η`, we have
`∑ q, ω j q * A_{iq}(x) = -∂_{θ_j} ∂_{θ_i} W(x)`. -/
theorem sum_omega_mul_plebanskiField {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hη : η.transpose = -η) (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin n → ℂ)) (i j : Fin n) :
    ∑ q : Fin n, ωM j q * plebanskiField η W x (Pi.single i 1) q =
      -partialThetaDeriv (partialThetaDeriv W i) j x := by
  simp only [plebanskiField_apply_single, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ p : Fin n,
      (∑ q : Fin n, ωM j q * (η p q * partialThetaDeriv (partialThetaDeriv W i) p x)) =
        -(∑ q : Fin n, ωM j q * η q p) * partialThetaDeriv (partialThetaDeriv W i) p x := fun p ↦ by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [matrix_skew_entry hη p q]; ring
  have hrow : ∀ p : Fin n, (∑ q : Fin n, ωM j q * η q p) = if j = p then 1 else 0 := fun p ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hωη j) p
  simp_rw [hterm, hrow]; simp

/-- The Plebański field `plebanskiField η W x` satisfies the pointwise `ω`-symmetry condition
`ωM (A x w₁) w₂ = ωM (A x w₂) w₁` whenever `W` is `C²` at `x`. -/
theorem toLinearMap₂'_plebanskiField_comm {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hW : ContDiffAt ℂ 2 W x) (w₁ w₂ : Fin n → ℂ) :
    Matrix.toLinearMap₂' ℂ ωM (plebanskiField η W x w₁) w₂ =
      Matrix.toLinearMap₂' ℂ ωM (plebanskiField η W x w₂) w₁ := by
  have hsingle : ∀ i j : Fin n,
      Matrix.toLinearMap₂' ℂ ωM (plebanskiField η W x (Pi.single i (1 : ℂ)))
          (Pi.single j (1 : ℂ)) = partialThetaDeriv (partialThetaDeriv W i) j x := fun i j ↦ by
    rw [toLinearMap₂'_single_single ωM (plebanskiField η W x (Pi.single i (1 : ℂ))) j]
    simp_rw [matrix_skew_entry hω _ j, mul_neg, Finset.sum_neg_distrib, mul_comm _ (ωM j _),
      sum_omega_mul_plebanskiField hωη hη W x i j, neg_neg]
  have hbasis : ∀ w : Fin n → ℂ, w = ∑ i : Fin n, w i • Pi.single i (1 : ℂ) := fun w ↦ by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hbasis w₁, hbasis w₂]
  conv_rhs => rw [hbasis w₁, hbasis w₂]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hsingle,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialThetaDeriv_comm hW i j]; ring

/-- The `ν`-pencil generated by a `C³` potential `W` on a set `U` is symplectic
(`IsSymplecticNuPencil`) for all `ε : ℂ`. -/
theorem isSymplecticNuPencil_plebanskiField {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {U : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hW : ∀ x ∈ U, ContDiffAt ℂ 3 W x) (ε : ℂ) :
    IsSymplecticNuPencil ωM (plebanskiField η W) ε U := by
  rw [isSymplecticNuPencil_iff_base]
  intro x hx i p q
  have hsingle : ∀ r : Fin n,
      (fun y ↦ Matrix.toLinearMap₂' ℂ ωM
        ((0 : ℂ) • Pi.single i (1 : ℂ) + plebanskiField η W y (Pi.single i (1 : ℂ)))
        (Pi.single r (1 : ℂ))) =
      fun y ↦ partialThetaDeriv (partialThetaDeriv W i) r y := fun r ↦ funext fun y ↦ by
    rw [zero_smul, zero_add, toLinearMap₂'_single_single ωM _ r]
    simp_rw [matrix_skew_entry hω _ r, mul_neg, Finset.sum_neg_distrib, mul_comm _ (ωM r _),
      sum_omega_mul_plebanskiField hωη hη W y i r, neg_neg]
  rw [hsingle p, hsingle q]
  exact partialThetaDeriv_comm (contDiffAt_partialThetaDeriv (hW x hx) i) p q

/-- Pointwise complex hyperhermitian realization of the `ν`-pencil generated by a `C²` potential
`W`: at every `x`, `(splitHypercomplex (plebanskiField η W x), splitMetric ωM ...)`
is `IsComplexHyperhermitian`, `2 g(h w₁, v w₂) = ω(w₁, w₂)`, and `formMinus` equals `π^* ω`. -/
theorem plebanskiField_isComplexHyperhermitian {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    (hNondeg : (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ (Fin n → ℂ)).Nondegenerate)
    {W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hW : ContDiffAt ℂ 2 W x) :
    IsComplexHyperhermitian (splitHypercomplex (plebanskiField η W x))
        (splitMetric (Matrix.toLinearMap₂' ℂ ωM) (plebanskiField η W x)) ∧
      (∀ w₁ w₂ : Fin n → ℂ,
        2 * splitMetric (Matrix.toLinearMap₂' ℂ ωM) (plebanskiField η W x)
            (splitHorizontal (plebanskiField η W x) w₁) (splitVertical (Fin n → ℂ) w₂) =
          Matrix.toLinearMap₂' ℂ ωM w₁ w₂) ∧
      (∀ y₁ y₂ : (Fin n → ℂ) × (Fin n → ℂ),
        (splitHypercomplex (plebanskiField η W x)).formMinus
            (splitMetric (Matrix.toLinearMap₂' ℂ ωM) (plebanskiField η W x)) y₁ y₂ =
          Matrix.toLinearMap₂' ℂ ωM y₁.1 y₂.1) := by
  have hAlt : (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ (Fin n → ℂ)).IsAlt := fun w ↦ by
    rw [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ)]
    simp only [smul_eq_mul]
    have hsum : ∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j) =
        -(∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matrix_skew_entry hω i j]; ring
    exact (mul_eq_zero.mp (by linear_combination hsum :
      (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j) = 0)).resolve_left two_ne_zero
  exact ⟨splitHypercomplex_isComplexHyperhermitian hAlt hNondeg
      (toLinearMap₂'_plebanskiField_comm hωη hω hη hW),
    fun w₁ w₂ ↦ two_mul_splitMetric_splitHorizontal_splitVertical (Matrix.toLinearMap₂' ℂ ωM)
      (plebanskiField η W x) w₁ w₂,
    fun y₁ y₂ ↦ formMinus_splitHypercomplex_apply hAlt (plebanskiField η W x) y₁ y₂⟩

end NuPencil

/-! ### Plebański's second heavenly equation and flatness of ν-pencils -/

section PlebanskiEquation

variable {n : ℕ}
local notation "E₁" => Fin n → ℂ
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

/-- Plebański's second heavenly residual
`∂_{θ_i} ∂_{z_j} W - ∂_{θ_j} ∂_{z_i} W - ∑ p q, η_{pq} (∂_{θ_i} ∂_{θ_p} W)(∂_{θ_j} ∂_{θ_q} W)`
(whose vanishing is Plebański's second heavenly equation). -/
noncomputable def plebanskiResidual (η : Matrix (Fin n) (Fin n) ℂ) (W : E₂ → ℂ) (i j : Fin n)
    (x : E₂) : ℂ :=
  partialThetaDeriv (partialZDeriv W j) i x - partialThetaDeriv (partialZDeriv W i) j x -
    ∑ p : Fin n, ∑ q : Fin n, η p q *
      partialThetaDeriv (partialThetaDeriv W i) p x *
      partialThetaDeriv (partialThetaDeriv W j) q x

/-- Defining formula for `plebanskiResidual`. -/
theorem plebanskiResidual_def (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (i j : Fin n) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    plebanskiResidual η W i j x =
      partialThetaDeriv (partialZDeriv W j) i x - partialThetaDeriv (partialZDeriv W i) j x -
        ∑ p : Fin n, ∑ q : Fin n, η p q *
          partialThetaDeriv (partialThetaDeriv W i) p x *
          partialThetaDeriv (partialThetaDeriv W j) q x := by rfl

@[simp, grind =] theorem plebanskiResidual_apply (η : Matrix (Fin n) (Fin n) ℂ) (W : E₂ → ℂ)
    (i j : Fin n) (x : E₂) :
    plebanskiResidual η W i j x =
      partialThetaDeriv (partialZDeriv W j) i x - partialThetaDeriv (partialZDeriv W i) j x -
        ∑ p : Fin n, ∑ q : Fin n, η p q *
          partialThetaDeriv (partialThetaDeriv W i) p x *
          partialThetaDeriv (partialThetaDeriv W j) q x := by rfl

/-- Skew-symmetry of `plebanskiResidual` in `(i, j)` when `ηᵀ = -η`. -/
theorem plebanskiResidual_swap {η : Matrix (Fin n) (Fin n) ℂ} (hη : η.transpose = -η)
    (W : E₂ → ℂ) (i j : Fin n) (x : E₂) :
    plebanskiResidual η W i j x = -plebanskiResidual η W j i x := by
  simp only [plebanskiResidual_def]
  have hsum : (∑ p : Fin n, ∑ q : Fin n, η p q *
      partialThetaDeriv (partialThetaDeriv W i) p x *
      partialThetaDeriv (partialThetaDeriv W j) q x) =
      -(∑ p : Fin n, ∑ q : Fin n, η p q *
        partialThetaDeriv (partialThetaDeriv W j) p x *
        partialThetaDeriv (partialThetaDeriv W i) q x) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [matrix_skew_entry hη p q]; ring
  rw [hsum]; ring

/-- Predicate asserting that `W` satisfies Plebański's second heavenly equations on `U`. -/
def IsPlebanskiSolution (η : Matrix (Fin n) (Fin n) ℂ) (W : E₂ → ℂ) (U : Set E₂) : Prop :=
  ∀ x ∈ U, ∀ i j : Fin n, plebanskiResidual η W i j x = 0

/-- Defining equivalence for `IsPlebanskiSolution`. -/
theorem isPlebanskiSolution_iff (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (U : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    IsPlebanskiSolution η W U ↔
      ∀ x ∈ U, ∀ i j : Fin n, plebanskiResidual η W i j x = 0 := Iff.rfl

private lemma fderiv_nuPencilLift_fst {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (ε : ℂ) (m : Fin n) (v : E₂) : (fderiv ℂ (nuPencilLift A ε m) x v).1 = 0 := by
  have hsnd := (differentiableAt_const (ε • Pi.single m (1 : ℂ))).fun_add
    (differentiableAt_pi.2 fun k ↦ hA m k)
  have hmk : nuPencilLift A ε m = fun y ↦ ((Pi.single m (1 : ℂ) : E₁),
      ε • Pi.single m (1 : ℂ) + fun k ↦ A y (Pi.single m 1) k) := by
    funext y; ext k <;> simp [nuPencilLift_apply]
  rw [hmk, (differentiableAt_const _).fderiv_prodMk hsnd]; simp

private lemma fderiv_nuPencilLift_snd {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (ε : ℂ) (m : Fin n) (v : E₂) (k : Fin n) :
    (fderiv ℂ (nuPencilLift A ε m) x v).2 k = fderiv ℂ (fun y ↦ A y (Pi.single m 1) k) x v := by
  have hsnd := (differentiableAt_const (ε • Pi.single m (1 : ℂ))).fun_add
    (differentiableAt_pi.2 fun r ↦ hA m r)
  have hmk : nuPencilLift A ε m = fun y ↦ ((Pi.single m (1 : ℂ) : E₁),
      ε • Pi.single m (1 : ℂ) + fun r ↦ A y (Pi.single m 1) r) := by
    funext y; ext r <;> simp [nuPencilLift_apply]
  rw [hmk, (differentiableAt_const _).fderiv_prodMk hsnd, ContinuousLinearMap.prod_apply]
  dsimp only; rw [fderiv_const_add, fderiv_pi (fun r ↦ hA m r)]; simp

private lemma partialThetaDeriv_plebanskiResidual_eq (η : Matrix (Fin n) (Fin n) ℂ) {W : E₂ → ℂ}
    {x : E₂} (hW : ContDiffAt ℂ 3 W x) (i j s : Fin n) :
    partialThetaDeriv (plebanskiResidual η W i j) s x =
      partialThetaDeriv (partialThetaDeriv (partialZDeriv W j) i) s x -
      partialThetaDeriv (partialThetaDeriv (partialZDeriv W i) j) s x -
      ∑ p : Fin n, ∑ q : Fin n, η p q *
        (partialThetaDeriv (partialThetaDeriv W i) p x *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) q) s x +
         partialThetaDeriv (partialThetaDeriv W j) q x *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) p) s x) := by
  have hZi := (contDiffAt_partialThetaDeriv (contDiffAt_partialZDeriv hW j) i).differentiableAt
    one_ne_zero
  have hZj := (contDiffAt_partialThetaDeriv (contDiffAt_partialZDeriv hW i) j).differentiableAt
    one_ne_zero
  have hWi : ∀ p, DifferentiableAt ℂ (partialThetaDeriv (partialThetaDeriv W i) p) x := fun p ↦
    (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv hW i) p).differentiableAt
      one_ne_zero
  have hWj : ∀ q, DifferentiableAt ℂ (partialThetaDeriv (partialThetaDeriv W j) q) x := fun q ↦
    (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv hW j) q).differentiableAt
      one_ne_zero
  have hterm : ∀ p q, DifferentiableAt ℂ (fun y ↦ η p q *
      (partialThetaDeriv (partialThetaDeriv W i) p y *
        partialThetaDeriv (partialThetaDeriv W j) q y)) x := fun p q ↦
    (differentiableAt_const _).fun_mul ((hWi p).fun_mul (hWj q))
  have hRfun : plebanskiResidual η W i j = fun y ↦
      (partialThetaDeriv (partialZDeriv W j) i y - partialThetaDeriv (partialZDeriv W i) j y) -
        ∑ p : Fin n, ∑ q : Fin n, η p q * (partialThetaDeriv (partialThetaDeriv W i) p y *
          partialThetaDeriv (partialThetaDeriv W j) q y) := funext fun y ↦ by simp [mul_assoc]
  rw [hRfun, partialThetaDeriv_sub (hZi.fun_sub hZj) (DifferentiableAt.fun_sum fun p _ ↦
      DifferentiableAt.fun_sum fun q _ ↦ hterm p q) s, partialThetaDeriv_sub hZi hZj s,
    partialThetaDeriv_sum Finset.univ (fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ hterm p q) s]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partialThetaDeriv_sum Finset.univ (fun q _ ↦ hterm p q) s]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [partialThetaDeriv_const_mul ((hWi p).fun_mul (hWj q)) (η p q) s,
      partialThetaDeriv_mul (hWi p) (hWj q) s]

private lemma partialThetaDeriv_plebanskiField_entry {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ}
    {U : Set E₂} (hU : IsOpen U) (hW : ∀ y ∈ U, ContDiffAt ℂ 3 W y) {x : E₂} (hx : x ∈ U)
    (i j k : Fin n) :
    partialThetaDeriv (fun y ↦ plebanskiField η W y (Pi.single j 1) k) i x =
      partialThetaDeriv (fun y ↦ plebanskiField η W y (Pi.single i 1) k) j x := by
  have hd : ∀ m p : Fin n, DifferentiableAt ℂ (partialThetaDeriv (partialThetaDeriv W m) p) x :=
    fun m p ↦ (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv (hW x hx) m)
      p).differentiableAt one_ne_zero
  simp only [plebanskiField_apply_single]
  rw [partialThetaDeriv_sum Finset.univ (fun p _ ↦ (differentiableAt_const _).fun_mul (hd j p)),
    partialThetaDeriv_sum Finset.univ (fun p _ ↦ (differentiableAt_const _).fun_mul (hd i p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partialThetaDeriv_const_mul (hd j p), partialThetaDeriv_const_mul (hd i p)]; congr 1
  have hcomm : ∀ a : Fin n, (fun y ↦ partialThetaDeriv (partialThetaDeriv W a) p y) =ᶠ[𝓝 x]
      fun y ↦ partialThetaDeriv (partialThetaDeriv W p) a y := fun a ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialThetaDeriv_comm ((hW y hy).of_le (by norm_num)) a p
  change (fderiv ℂ (fun y ↦ partialThetaDeriv (partialThetaDeriv W j) p y) x) (0, Pi.single i 1) =
    (fderiv ℂ (fun y ↦ partialThetaDeriv (partialThetaDeriv W i) p y) x) (0, Pi.single j 1)
  rw [(hcomm j).fderiv_eq, (hcomm i).fderiv_eq]
  exact partialThetaDeriv_comm (contDiffAt_partialThetaDeriv (hW x hx) p) j i

private lemma nuPencil_coordLieBracket_snd (A : E₂ → (E₁ →ₗ[ℂ] E₁)) {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (ε : ℂ) (i j k : Fin n) :
    (coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x).2 k =
      (partialZDeriv (fun y ↦ A y (Pi.single j 1) k) i x -
        partialZDeriv (fun y ↦ A y (Pi.single i 1) k) j x) +
      ε * (partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) i x -
        partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) j x) +
      (∑ q : Fin n, A x (Pi.single i 1) q *
        partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) q x -
       ∑ q : Fin n, A x (Pi.single j 1) q *
        partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) q x) := by
  simp only [coordLieBracket_apply, Prod.snd_sub, Pi.sub_apply, fderiv_nuPencilLift_snd hA]
  have hexp : ∀ m a : Fin n, fderiv ℂ (fun y ↦ A y (Pi.single m 1) k) x (nuPencilLift A ε a x) =
      partialZDeriv (fun y ↦ A y (Pi.single m 1) k) a x +
      ε * partialThetaDeriv (fun y ↦ A y (Pi.single m 1) k) a x +
      ∑ q : Fin n, A x (Pi.single a 1) q *
        partialThetaDeriv (fun y ↦ A y (Pi.single m 1) k) q x := fun m a ↦ by
    rw [nuPencilLift_apply, fderiv_apply_prod_eq_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_zero]; ring
  rw [hexp j i, hexp i j]; ring

/-- Fundamental **bracket–Plebański identity**: for a `C³` potential `W` on an open set `U`
with skew-symmetric `η` (`ηᵀ = -η`), the coordinate Lie bracket
`[h_ε(∂_{z_i}), h_ε(∂_{z_j})]` has vanishing base component and fiber component
`k ↦ -∑ s, η s k * ∂_{θ_s} (plebanskiResidual η W i j) x`, independent of `ε`. -/
theorem coordLieBracket_plebanskiLift {η : Matrix (Fin n) (Fin n) ℂ} (hη : η.transpose = -η)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hW : ∀ y ∈ U, ContDiffAt ℂ 3 W y)
    {x : E₂} (hx : x ∈ U) (ε : ℂ) (i j : Fin n) :
    coordLieBracket (plebanskiLift η W ε i) (plebanskiLift η W ε j) x =
      (0, fun k ↦ -∑ s : Fin n, η s k * partialThetaDeriv (plebanskiResidual η W i j) s x) := by
  have hdm : ∀ m s : Fin n, DifferentiableAt ℂ (partialThetaDeriv (partialThetaDeriv W m) s) x :=
    fun m s ↦ (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv (hW x hx) m)
      s).differentiableAt one_ne_zero
  have hdiffA : ∀ m k : Fin n,
      DifferentiableAt ℂ (fun y ↦ plebanskiField η W y (Pi.single m 1) k) x := fun m k ↦ by
    simp only [plebanskiField_apply_single]
    exact DifferentiableAt.fun_sum fun p _ ↦ (differentiableAt_const _).fun_mul (hdm m p)
  ext k
  · simp only [coordLieBracket_apply, Prod.fst_sub, Pi.sub_apply, Pi.zero_apply]
    change (fderiv ℂ (nuPencilLift (plebanskiField η W) ε j) x
        (nuPencilLift (plebanskiField η W) ε i x)).1 k -
      (fderiv ℂ (nuPencilLift (plebanskiField η W) ε i) x
        (nuPencilLift (plebanskiField η W) ε j x)).1 k = 0
    rw [fderiv_nuPencilLift_fst hdiffA, fderiv_nuPencilLift_fst hdiffA, Pi.zero_apply, sub_self]
  · change (coordLieBracket (nuPencilLift (plebanskiField η W) ε i)
        (nuPencilLift (plebanskiField η W) ε j) x).2 k = _
    rw [nuPencil_coordLieBracket_snd _ hdiffA]
    have hZ : ∀ m a, partialZDeriv (fun y ↦ plebanskiField η W y (Pi.single m 1) k) a x =
        ∑ s, η s k * partialZDeriv (partialThetaDeriv (partialThetaDeriv W m) s) a x := fun m a ↦ by
      simp only [plebanskiField_apply_single]
      rw [partialZDeriv_sum Finset.univ (fun s _ ↦ (differentiableAt_const _).fun_mul (hdm m s))]
      exact Finset.sum_congr rfl fun s _ ↦ partialZDeriv_const_mul (hdm m s) (η s k) a
    have hZ_comm : ∀ m a s, partialZDeriv (partialThetaDeriv (partialThetaDeriv W m) s) a x =
        partialThetaDeriv (partialThetaDeriv (partialZDeriv W a) m) s x := fun m a s ↦ by
      have h2 : (fun y ↦ partialZDeriv (partialThetaDeriv W m) a y) =ᶠ[𝓝 x]
          fun y ↦ partialThetaDeriv (partialZDeriv W a) m y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact partialZDeriv_comm_partialThetaDeriv ((hW y hy).of_le (by norm_num)) m a
      rw [partialZDeriv_comm_partialThetaDeriv (contDiffAt_partialThetaDeriv (hW x hx) m) s a]
      change (fderiv ℂ (fun y ↦ partialZDeriv (partialThetaDeriv W m) a y) x) (0, Pi.single s 1) = _
      rw [h2.fderiv_eq]; rfl
    have hT : ∀ m a, partialThetaDeriv (fun y ↦ plebanskiField η W y (Pi.single m 1) k) a x =
        ∑ s, η s k * partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W m) s) a x :=
      fun m a ↦ by
        simp only [plebanskiField_apply_single]
        rw [partialThetaDeriv_sum Finset.univ
          (fun s _ ↦ (differentiableAt_const _).fun_mul (hdm m s))]
        exact Finset.sum_congr rfl fun s _ ↦ partialThetaDeriv_const_mul (hdm m s) (η s k) a
    have hT_comm : ∀ m q s, partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W m) s) q x =
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W m) q) s x := fun m q s ↦
      partialThetaDeriv_comm (contDiffAt_partialThetaDeriv (hW x hx) m) s q
    have h1 : (∑ q, plebanskiField η W x (Pi.single i 1) q *
          partialThetaDeriv (fun y ↦ plebanskiField η W y (Pi.single j 1) k) q x) =
        ∑ s, η s k * ∑ p, ∑ q, η p q * (partialThetaDeriv (partialThetaDeriv W i) p x *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) q) s x) := by
      simp_rw [hT j, plebanskiField_apply_single, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2, q]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hT_comm j s q]; ring
    have h2 : (∑ q, plebanskiField η W x (Pi.single j 1) q *
          partialThetaDeriv (fun y ↦ plebanskiField η W y (Pi.single i 1) k) q x) =
        -(∑ s, η s k * ∑ p, ∑ q, η p q * (partialThetaDeriv (partialThetaDeriv W j) q x *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) p) s x)) := by
      simp_rw [hT i, plebanskiField_apply_single, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2, q]; rw [Finset.sum_comm]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_rhs => simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hT_comm i p s, matrix_skew_entry hη q p]; ring
    rw [partialThetaDeriv_plebanskiField_entry hU hW hx i j k, sub_self, mul_zero, add_zero,
      hZ j i, hZ i j, h1, h2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    simp_rw [partialThetaDeriv_plebanskiResidual_eq η (hW x hx) i j, mul_sub,
      Finset.sum_sub_distrib, hZ_comm, ← mul_add, ← Finset.sum_add_distrib]
    have hq' : (∑ s, η s k * ∑ p, ∑ q,
          (η p q * (partialThetaDeriv (partialThetaDeriv W i) p x *
              partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) q) s x) +
           η p q * (partialThetaDeriv (partialThetaDeriv W j) q x *
              partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) p) s x))) =
        ∑ s, η s k * ∑ p, ∑ q, η p q * (partialThetaDeriv (partialThetaDeriv W i) p x *
            partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) q) s x +
          partialThetaDeriv (partialThetaDeriv W j) q x *
            partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) p) s x) :=
      Finset.sum_congr rfl fun s _ ↦ congrArg (η s k * ·)
        (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring)
    rw [hq']; ring

/-- **Flatness of the `ν`-pencil**: if `W` is `C³` and solves Plebański's second heavenly equation
on an open set `U` with `ηᵀ = -η`, then the coordinate Lie bracket `[h_ε(∂_{z_i}), h_ε(∂_{z_j})]`
vanishes on `U` for every `ε : ℂ`. -/
theorem coordLieBracket_plebanskiLift_eq_zero {η : Matrix (Fin n) (Fin n) ℂ} (hη : η.transpose = -η)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hW : ∀ y ∈ U, ContDiffAt ℂ 3 W y)
    (hsol : IsPlebanskiSolution η W U) {x : E₂} (hx : x ∈ U) (ε : ℂ) (i j : Fin n) :
    coordLieBracket (plebanskiLift η W ε i) (plebanskiLift η W ε j) x = 0 := by
  rw [coordLieBracket_plebanskiLift hη hU hW hx ε i j]; ext k
  · rfl
  · suffices h0 : ∀ s : Fin n, partialThetaDeriv (plebanskiResidual η W i j) s x = 0 by
      simp only [Prod.snd_zero, Pi.zero_apply, neg_eq_zero]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [h0 s, mul_zero]
    intro s
    have hEq : plebanskiResidual η W i j =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hsol y hy i j
    simp [hEq.fderiv_eq]

/-- **Converse flatness for general `ν`-pencils**: if `A` is differentiable at `x` and the
`ν`-pencil lifts `nuPencilLift A ε` commute at two distinct parameters `ε₁ ≠ ε₂`, then the
fiber Jacobians of `A` satisfy the cross-symmetry `∂_{θ_i} A_{jk} = ∂_{θ_j} A_{ik}` at `x`. -/
theorem partialThetaDeriv_nuPencil_symm_of_flat {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    {ε₁ ε₂ : ℂ} (hε : ε₁ ≠ ε₂) (i j k : Fin n)
    (h1 : coordLieBracket (nuPencilLift A ε₁ i) (nuPencilLift A ε₁ j) x = 0)
    (h2 : coordLieBracket (nuPencilLift A ε₂ i) (nuPencilLift A ε₂ j) x = 0) :
    partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) i x =
      partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) j x := by
  have h01 : (coordLieBracket (nuPencilLift A ε₁ i) (nuPencilLift A ε₁ j) x).2 k = 0 := by
    rw [h1]; rfl
  have h02 : (coordLieBracket (nuPencilLift A ε₂ i) (nuPencilLift A ε₂ j) x).2 k = 0 := by
    rw [h2]; rfl
  rw [nuPencil_coordLieBracket_snd A hA ε₁] at h01
  rw [nuPencil_coordLieBracket_snd A hA ε₂] at h02
  have hdiff : (ε₁ - ε₂) * (partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) i x -
      partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) j x) = 0 := by linear_combination h01 - h02
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hε))

/-- **Converse flatness for Plebański lifts**: if `ωM * η = 1`, `ηᵀ = -η`, `W` is `C³` on an open
set `U`, and the `ν`-pencil bracket `[plebanskiLift η W ε i, plebanskiLift η W ε j]` vanishes at
`x ∈ U` for some `ε`, then all fiber derivatives `∂_{θ_r} (plebanskiResidual η W i j) x` vanish. -/
theorem partialThetaDeriv_plebanskiResidual_eq_zero_of_flat
    {ωM η : Matrix (Fin n) (Fin n) ℂ} (hinv : ωM * η = 1) (hη : η.transpose = -η)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hW : ∀ y ∈ U, ContDiffAt ℂ 3 W y)
    {x : E₂} (hx : x ∈ U) {ε : ℂ} (i j r : Fin n)
    (hflat : coordLieBracket (plebanskiLift η W ε i) (plebanskiLift η W ε j) x = 0) :
    partialThetaDeriv (plebanskiResidual η W i j) r x = 0 := by
  rw [coordLieBracket_plebanskiLift hη hU hW hx ε i j] at hflat
  have hk : ∀ k : Fin n, ∑ s : Fin n, η s k * partialThetaDeriv (plebanskiResidual η W i j) s x =
      0 := fun k ↦ by simpa using congr_fun (congr_arg Prod.snd hflat) k
  have hlin : ∑ s : Fin n, (∑ k : Fin n, ωM r k * (-η k s)) *
      partialThetaDeriv (plebanskiResidual η W i j) s x = 0 := by
    have h0 : ∑ k : Fin n, ωM r k *
        (∑ s : Fin n, η s k * partialThetaDeriv (plebanskiResidual η W i j) s x) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hk k, mul_zero]
    rw [← h0]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [matrix_skew_entry hη s k]; ring
  have hmul : ∀ s : Fin n, (∑ k : Fin n, ωM r k * (-η k s)) = if r = s then -1 else 0 := fun s ↦ by
    have hentry : ∑ k : Fin n, ωM r k * η k s = if r = s then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hinv r) s
    rw [show (∑ k : Fin n, ωM r k * (-η k s)) = -(∑ k : Fin n, ωM r k * η k s) from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hentry]
    split_ifs <;> simp
  simp only [hmul, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hlin
  exact neg_eq_zero.mp hlin

end PlebanskiEquation

/-! ### Joyce symmetries of the Plebański function and the linear Joyce connection -/

section JoyceSymmetries

variable {n : ℕ}
local notation "E₁" => Fin n → ℂ
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

/-- The `ℂ*`-scaling action `m_t(z, θ) = (t • z, θ)` on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
def joyceScale (t : ℂ) (x : E₂) : E₂ := (t • x.1, x.2)

/-- Defining formula for `joyceScale`. -/
theorem joyceScale_def (t : ℂ) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    joyceScale t x = (t • x.1, x.2) := by rfl

@[simp, grind =] theorem joyceScale_apply (t : ℂ) (z θ : E₁) :
    joyceScale t (z, θ) = (t • z, θ) := by rfl

@[simp] theorem joyceScale_one (x : E₂) : joyceScale (1 : ℂ) x = x := by
  ext <;> simp [joyceScale_def]

@[simp] theorem joyceScale_mul (s t : ℂ) (x : E₂) :
    joyceScale (s * t) x = joyceScale s (joyceScale t x) := by
  ext <;> simp [joyceScale_def, mul_smul]

/-- The fiber involution `ι(z, θ) = (z, -θ)` on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
def joyceInvolution (x : E₂) : E₂ := (x.1, -x.2)

/-- Defining formula for `joyceInvolution`. -/
theorem joyceInvolution_def (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    joyceInvolution x = (x.1, -x.2) := by rfl

@[simp, grind =] theorem joyceInvolution_apply (z θ : E₁) : joyceInvolution (z, θ) = (z, -θ) := by
  rfl

@[simp] theorem joyceInvolution_involutive (x : E₂) :
    joyceInvolution (joyceInvolution x) = x := by ext <;> simp [joyceInvolution_def]

private lemma partialThetaDeriv_comp_add_fiber {W : E₂ → ℂ} {x : E₂} (v : E₁) (i : Fin n) :
    partialThetaDeriv (fun y ↦ W (y.1, y.2 + v)) i x = partialThetaDeriv W i (x.1, x.2 + v) := by
  have hshift : (fun y : E₂ ↦ W (y.1, y.2 + v)) = fun y ↦ W (y + ((0 : E₁), v)) := by
    funext y; congr 1; ext <;> simp
  simp only [partialThetaDeriv_def, hshift, fderiv_comp_add_right]
  rw [show x + ((0 : E₁), v) = (x.1, x.2 + v) from by ext <;> simp]

/-- **Periodicity covariance**: if `W` is periodic under a fiber translation `v`,
then `plebanskiField η W` is periodic under `v` as well. -/
theorem plebanskiField_add_fiber_eq {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ} (v : E₁)
    (hper : ∀ y : E₂, W (y.1, y.2 + v) = W y) (x : E₂) :
    plebanskiField η W (x.1, x.2 + v) = plebanskiField η W x := by
  have h1 : ∀ i, (fun y : E₂ ↦ partialThetaDeriv W i (y.1, y.2 + v)) = partialThetaDeriv W i :=
    fun i ↦ funext fun y ↦ by rw [← partialThetaDeriv_comp_add_fiber v i, funext hper]
  refine LinearMap.ext fun w ↦ funext fun q ↦ ?_; rw [plebanskiField_apply, plebanskiField_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  have hp := partialThetaDeriv_comp_add_fiber (W := partialThetaDeriv W i) (x := x) v p
  rw [h1 i] at hp; exact congrArg (η p q * ·) hp.symm

/-- **Lattice-periodicity of the `ν`-pencil lift**: if `W(z, θ + v • k) = W(z, θ)` for all
`k : Fin n → ℤ`, then `nuPencilLift (plebanskiField η W) ε i` is periodic under `v • k`. -/
theorem nuPencilLift_plebanskiField_periodic {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ} (v : ℂ)
    (hper : ∀ (k : Fin n → ℤ) (y : E₂), W (y.1, y.2 + v • (fun r ↦ (k r : ℂ))) = W y)
    (ε : ℂ) (i : Fin n) (k : Fin n → ℤ) (x : E₂) :
    nuPencilLift (plebanskiField η W) ε i (x.1, x.2 + v • (fun r ↦ (k r : ℂ))) =
      nuPencilLift (plebanskiField η W) ε i x := by
  simp only [nuPencilLift_apply]; rw [plebanskiField_add_fiber_eq _ (hper k) x]

private lemma partialThetaDeriv_comp_linear {W : E₂ → ℂ} (L : E₂ →L[ℂ] E₂) {x : E₂}
    (hW : DifferentiableAt ℂ W (L x)) (i : Fin n) :
    partialThetaDeriv (fun y ↦ W (L y)) i x = fderiv ℂ W (L x) (L (0, Pi.single i 1)) := by
  simp only [partialThetaDeriv_def]; change (fderiv ℂ (W ∘ L) x) (0, Pi.single i 1) = _
  rw [fderiv_comp x hW L.differentiableAt, L.fderiv]; rfl

private noncomputable def joyceScaleCLM (t : ℂ) : E₂ →L[ℂ] E₂ :=
  (t • ContinuousLinearMap.fst ℂ E₁ E₁).prod (ContinuousLinearMap.snd ℂ E₁ E₁)

private noncomputable def joyceInvolutionCLM : E₂ →L[ℂ] E₂ :=
  (ContinuousLinearMap.fst ℂ E₁ E₁).prod (-ContinuousLinearMap.snd ℂ E₁ E₁)

private lemma partialThetaDeriv_comp_joyceScale {W : E₂ → ℂ} {t : ℂ} {x : E₂}
    (hW : DifferentiableAt ℂ W (joyceScale t x)) (i : Fin n) :
    partialThetaDeriv (fun y ↦ W (joyceScale t y)) i x =
      partialThetaDeriv W i (joyceScale t x) := by
  have hL : (joyceScale t : E₂ → E₂) = joyceScaleCLM t :=
    funext fun y ↦ by ext <;> simp [joyceScale_def, joyceScaleCLM]
  have h0 : joyceScaleCLM (n := n) t (0, Pi.single i (1 : ℂ)) = (0, Pi.single i (1 : ℂ)) := by
    ext <;> simp [joyceScaleCLM]
  simp_rw [hL]; rw [partialThetaDeriv_comp_linear (joyceScaleCLM t) (by simpa [hL] using hW) i,
    h0]; rfl

/-- **Scaling covariance of `partialThetaDeriv`**: if `W(t • z, θ) = t⁻¹ * W(z, θ)` on a
`joyceScale t`-invariant open set `U`, then `∂_{θ_i} W(t • z, θ) = t⁻¹ * ∂_{θ_i} W(z, θ)`. -/
theorem partialThetaDeriv_joyceScale {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) {t : ℂ}
    (hU_inv : ∀ y ∈ U, joyceScale t y ∈ U) (hhom : ∀ y ∈ U, W (joyceScale t y) = t⁻¹ * W y)
    {x : E₂} (hx : x ∈ U) (hW : ∀ y ∈ U, DifferentiableAt ℂ W y) (i : Fin n) :
    partialThetaDeriv W i (joyceScale t x) = t⁻¹ * partialThetaDeriv W i x := by
  have hEq : (fun y ↦ W (joyceScale t y)) =ᶠ[𝓝 x] fun y ↦ t⁻¹ * W y := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact hhom y hy
  rw [← partialThetaDeriv_comp_joyceScale (hW (joyceScale t x) (hU_inv x hx)) i]
  change (fderiv ℂ (fun y ↦ W (joyceScale t y)) x) (0, Pi.single i 1) = _
  rw [hEq.fderiv_eq]; exact partialThetaDeriv_const_mul (hW x hx) t⁻¹ i

/-- **Scaling covariance of `plebanskiField`**: weight `(-1)` homogeneity of `W` implies
`plebanskiField η W (t • z, θ) = t⁻¹ • plebanskiField η W (z, θ)`. -/
theorem plebanskiField_joyceScale {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ} {U : Set E₂}
    (hU : IsOpen U) {t : ℂ} (hU_inv : ∀ y ∈ U, joyceScale t y ∈ U)
    (hhom : ∀ y ∈ U, W (joyceScale t y) = t⁻¹ * W y) {x : E₂} (hx : x ∈ U)
    (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y) :
    plebanskiField η W (joyceScale t x) = t⁻¹ • plebanskiField η W x := by
  have h1 : ∀ i, (fun y ↦ partialThetaDeriv W i (joyceScale t y)) =ᶠ[𝓝 x]
      fun y ↦ t⁻¹ * partialThetaDeriv W i y := fun i ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialThetaDeriv_joyceScale hU hU_inv hhom hy
      (fun u hu ↦ (hW u hu).differentiableAt (by norm_num)) i
  have h2 : ∀ i p, partialThetaDeriv (partialThetaDeriv W i) p (joyceScale t x) =
      t⁻¹ * partialThetaDeriv (partialThetaDeriv W i) p x := fun i p ↦ by
    have hd := (contDiffAt_partialThetaDeriv (hW _ (hU_inv x hx)) i).differentiableAt one_ne_zero
    have hdi := (contDiffAt_partialThetaDeriv (hW x hx) i).differentiableAt one_ne_zero
    rw [← partialThetaDeriv_comp_joyceScale hd p]
    change (fderiv ℂ (fun y ↦ partialThetaDeriv W i (joyceScale t y)) x) (0, Pi.single p 1) = _
    rw [(h1 i).fderiv_eq]; exact partialThetaDeriv_const_mul hdi t⁻¹ p
  refine LinearMap.ext fun w ↦ funext fun q ↦ ?_
  rw [plebanskiField_apply, LinearMap.smul_apply, Pi.smul_apply, plebanskiField_apply, smul_eq_mul,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h2 i p]; ring

/-- **Euler homogeneity identity** for weight `(-1)` functions: if `W` is differentiable at
`(z, θ)` and `W(t • z, θ) = t⁻¹ * W(z, θ)` for `t` near `1`, then
`∑ i, z i * ∂_{z_i} W(z, θ) = -W(z, θ)`. -/
theorem sum_mul_partialZDeriv_eq_neg {W : E₂ → ℂ} {z θ : E₁} (hW : DifferentiableAt ℂ W (z, θ))
    (hhom : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), W (t • z, θ) = t⁻¹ * W (z, θ)) :
    ∑ i : Fin n, z i * partialZDeriv W i (z, θ) = -W (z, θ) := by
  have hsm : HasDerivAt (fun t : ℂ ↦ t • z) z (1 : ℂ) := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
  have hcurve : HasDerivAt (fun t : ℂ ↦ (t • z, θ)) (z, 0) 1 :=
    hsm.prodMk (hasDerivAt_const (1 : ℂ) θ)
  have hW1 : HasFDerivAt W (fderiv ℂ W (z, θ)) ((1 : ℂ) • z, θ) := by
    simpa [one_smul] using hW.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℂ ↦ W (t • z, θ)) (fderiv ℂ W (z, θ) (z, 0)) 1 :=
    hW1.comp_hasDerivAt (1 : ℂ) hcurve
  have hrhs : HasDerivAt (fun t : ℂ ↦ t⁻¹ * W (z, θ)) (-(1 : ℂ) * W (z, θ)) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)).mul_const (W (z, θ))
  have hEq := (hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hhom)).unique hrhs
  have hsum : fderiv ℂ W (z, θ) (z, 0) = ∑ i, z i * partialZDeriv W i (z, θ) := by
    rw [fderiv_apply_prod_eq_sum]; simp
  rw [← hsum, hEq]; ring

private lemma partialThetaDeriv_comp_joyceInvolution {W : E₂ → ℂ} {x : E₂}
    (hW : DifferentiableAt ℂ W (joyceInvolution x)) (i : Fin n) :
    partialThetaDeriv (fun y ↦ W (joyceInvolution y)) i x =
      -partialThetaDeriv W i (joyceInvolution x) := by
  have hL : (joyceInvolution : E₂ → E₂) = joyceInvolutionCLM :=
    funext fun y ↦ by ext <;> simp [joyceInvolution_def, joyceInvolutionCLM]
  have h0 : joyceInvolutionCLM (n := n) (0, Pi.single i (1 : ℂ)) = -(0, Pi.single i (1 : ℂ)) := by
    ext <;> simp [joyceInvolutionCLM]
  simp_rw [hL]; rw [partialThetaDeriv_comp_linear joyceInvolutionCLM
    (by simpa [hL] using hW) i, h0, map_neg]; rfl

/-- **Involution parity of `∂_{θ_i} W`**: if `W(z, -θ) = -W(z, θ)` on an `ι`-invariant open
set `U`, then `∂_{θ_i} W` is even under `ι`: `∂_{θ_i} W(z, -θ) = ∂_{θ_i} W(z, θ)`. -/
theorem partialThetaDeriv_joyceInvolution {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U)
    (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U) (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y)
    {x : E₂} (hx : x ∈ U) (hW : ∀ y ∈ U, DifferentiableAt ℂ W y) (i : Fin n) :
    partialThetaDeriv W i (joyceInvolution x) = partialThetaDeriv W i x := by
  have hEq : (fun y ↦ W (joyceInvolution y)) =ᶠ[𝓝 x] fun y ↦ -W y := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact hodd y hy
  have h1 := partialThetaDeriv_comp_joyceInvolution (hW (joyceInvolution x) (hU_inv x hx)) i
  have h2 : partialThetaDeriv (fun y ↦ W (joyceInvolution y)) i x = -partialThetaDeriv W i x := by
    change (fderiv ℂ (fun y ↦ W (joyceInvolution y)) x) (0, Pi.single i 1) = _
    rw [hEq.fderiv_eq, fderiv_fun_neg]; rfl
  exact neg_inj.mp (h1.symm.trans h2)

/-- **Involution parity of second `θ`-derivatives**: if `W` is odd under `ι`, then
`∂²_{θ_i θ_j} W` is odd under `ι`, so `∂²_{θ_i θ_j} W(z, 0) = 0`. -/
theorem partialThetaDeriv_two_joyceInvolution {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U)
    (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U) (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y)
    {x : E₂} (hx : x ∈ U) (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y) (i j : Fin n) :
    partialThetaDeriv (partialThetaDeriv W i) j (joyceInvolution x) =
      -partialThetaDeriv (partialThetaDeriv W i) j x := by
  have hEq : (fun y ↦ partialThetaDeriv W i (joyceInvolution y)) =ᶠ[𝓝 x]
      fun y ↦ partialThetaDeriv W i y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact partialThetaDeriv_joyceInvolution hU hU_inv hodd hy
      (fun u hu ↦ (hW u hu).differentiableAt (by norm_num)) i
  have hd := (contDiffAt_partialThetaDeriv (hW _ (hU_inv x hx)) i).differentiableAt one_ne_zero
  have h1 := partialThetaDeriv_comp_joyceInvolution hd j
  have h2 : partialThetaDeriv (fun y ↦ partialThetaDeriv W i (joyceInvolution y)) j x =
      partialThetaDeriv (partialThetaDeriv W i) j x := by
    change (fderiv ℂ (fun y ↦ partialThetaDeriv W i (joyceInvolution y)) x) (0, Pi.single j 1) = _
    rw [hEq.fderiv_eq]; rfl
  exact neg_eq_iff_eq_neg.mp (h1.symm.trans h2)

/-- **Vanishing of `∂²_{θ_i θ_j} W` along the zero section `θ = 0`** for odd potentials. -/
theorem partialThetaDeriv_two_eq_zero_at_zero {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U)
    (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U) (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y)
    {z : E₁} (hz : (z, (0 : E₁)) ∈ U) (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y) (i j : Fin n) :
    partialThetaDeriv (partialThetaDeriv W i) j (z, 0) = 0 := by
  have h := partialThetaDeriv_two_joyceInvolution hU hU_inv hodd hz hW i j
  rw [show joyceInvolution (z, (0 : E₁)) = (z, 0) from by ext <;> simp] at h
  exact (mul_eq_zero.mp (by linear_combination h :
    2 * partialThetaDeriv (partialThetaDeriv W i) j (z, 0) = 0)).resolve_left two_ne_zero

/-- **Involution covariance of `plebanskiField`**:
`plebanskiField η W (z, -θ) = -plebanskiField η W (z, θ)` when `W` is `C²` and odd in `θ`. -/
theorem plebanskiField_joyceInvolution {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ} {U : Set E₂}
    (hU : IsOpen U) (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U)
    (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y) {x : E₂} (hx : x ∈ U)
    (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y) :
    plebanskiField η W (joyceInvolution x) = -plebanskiField η W x := by
  refine LinearMap.ext fun w ↦ funext fun q ↦ ?_
  rw [plebanskiField_apply, LinearMap.neg_apply, Pi.neg_apply, plebanskiField_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [partialThetaDeriv_two_joyceInvolution hU hU_inv hodd hx hW i p]; ring

/-- Vanishing of `plebanskiField η W` along the zero section `θ = 0` for odd potentials. -/
theorem plebanskiField_eq_zero_at_zero {η : Matrix (Fin n) (Fin n) ℂ} {W : E₂ → ℂ} {U : Set E₂}
    (hU : IsOpen U) (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U)
    (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y) {z : E₁} (hz : (z, (0 : E₁)) ∈ U)
    (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y) : plebanskiField η W (z, 0) = 0 := by
  have h := plebanskiField_joyceInvolution (η := η) hU hU_inv hodd hz hW
  rw [show joyceInvolution (z, (0 : E₁)) = (z, 0) from by ext <;> simp] at h
  refine LinearMap.ext fun w ↦ funext fun q ↦ ?_
  have hq : (plebanskiField η W (z, 0)) w q = -(plebanskiField η W (z, 0)) w q := by
    simpa [LinearMap.neg_apply, Pi.neg_apply] using congr_fun (LinearMap.congr_fun h w) q
  rw [LinearMap.zero_apply, Pi.zero_apply]
  exact (mul_eq_zero.mp (by linear_combination hq :
    2 * plebanskiField η W (z, 0) w q = 0)).resolve_left two_ne_zero

/-- **Linear Joyce connection Christoffel symbols**:
`Γ^q_{ij}(z) = ∑ p, η q p * (∂³ W / ∂θ_i ∂θ_j ∂θ_p)(z, 0)`. -/
noncomputable def linearJoyceChristoffel (η : Matrix (Fin n) (Fin n) ℂ) (W : E₂ → ℂ)
    (i j q : Fin n) (z : E₁) : ℂ :=
  ∑ p : Fin n, η q p * partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) j) p (z, 0)

/-- Defining formula for `linearJoyceChristoffel`. -/
theorem linearJoyceChristoffel_def (η : Matrix (Fin n) (Fin n) ℂ)
    (W : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (i j q : Fin n) (z : Fin n → ℂ) :
    linearJoyceChristoffel η W i j q z =
      ∑ p : Fin n, η q p *
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) j) p (z, 0) := by rfl

@[simp, grind =] theorem linearJoyceChristoffel_apply (η : Matrix (Fin n) (Fin n) ℂ) (W : E₂ → ℂ)
    (i j q : Fin n) (z : E₁) :
    linearJoyceChristoffel η W i j q z =
      ∑ p : Fin n, η q p *
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) j) p (z, 0) := by rfl

/-- **Torsion-freeness of the linear Joyce connection**: `Γ^q_{ij}(z) = Γ^q_{ji}(z)` when
`W` is `C²` on an open neighborhood of `(z, 0)`. -/
theorem linearJoyceChristoffel_symm (η : Matrix (Fin n) (Fin n) ℂ) {W : E₂ → ℂ} {U : Set E₂}
    (hU : IsOpen U) {z : E₁} (hz : (z, (0 : E₁)) ∈ U) (hW : ∀ y ∈ U, ContDiffAt ℂ 2 W y)
    (i j q : Fin n) : linearJoyceChristoffel η W i j q z = linearJoyceChristoffel η W j i q z := by
  simp only [linearJoyceChristoffel_apply]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (η q p * ·) ?_
  have hEq : (fun y ↦ partialThetaDeriv (partialThetaDeriv W i) j y) =ᶠ[𝓝 (z, 0)]
      fun y ↦ partialThetaDeriv (partialThetaDeriv W j) i y := by
    filter_upwards [hU.mem_nhds hz] with y hy; exact partialThetaDeriv_comm (hW y hy) i j
  change (fderiv ℂ (fun y ↦ partialThetaDeriv (partialThetaDeriv W i) j y) (z, 0))
      (0, Pi.single p 1) =
    (fderiv ℂ (fun y ↦ partialThetaDeriv (partialThetaDeriv W j) i y) (z, 0)) (0, Pi.single p 1)
  rw [hEq.fderiv_eq]

private lemma partialThetaDeriv_two_plebanskiResidual_at_zero (η : Matrix (Fin n) (Fin n) ℂ)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U)
    (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y) (hW : ∀ y ∈ U, ContDiffAt ℂ 4 W y)
    {z : E₁} (hz : (z, (0 : E₁)) ∈ U) (i j k p : Fin n) :
    partialThetaDeriv (partialThetaDeriv (plebanskiResidual η W i j) k) p (z, 0) =
      partialThetaDeriv (partialThetaDeriv (partialThetaDeriv (partialZDeriv W j) i) k) p (z, 0) -
      partialThetaDeriv (partialThetaDeriv (partialThetaDeriv (partialZDeriv W i) j) k) p (z, 0) -
      ∑ a : Fin n, ∑ b : Fin n, η a b *
        (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) a) p (z, 0) *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) b) k (z, 0) +
         partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) b) p (z, 0) *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) a) k (z, 0)) := by
  let D2 : Fin n → Fin n → (E₂ → ℂ) := fun a b ↦ partialThetaDeriv (partialThetaDeriv W a) b
  have hW2 : ∀ y ∈ U, ContDiffAt ℂ 2 W y := fun y hy ↦ (hW y hy).of_le (by norm_num)
  have h2_cd : ∀ a b, ContDiffAt ℂ 2 (D2 a b) (z, 0) :=
    fun a b ↦ contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv (hW _ hz) a) b
  have hZi := (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv
    (contDiffAt_partialZDeriv (hW _ hz) j) i) k).differentiableAt one_ne_zero
  have hZj := (contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv
    (contDiffAt_partialZDeriv (hW _ hz) i) j) k).differentiableAt one_ne_zero
  have h2d : ∀ a b, DifferentiableAt ℂ (D2 a b) (z, 0) :=
    fun a b ↦ (h2_cd a b).differentiableAt (by norm_num)
  have h3d : ∀ a b, DifferentiableAt ℂ (partialThetaDeriv (D2 a b) k) (z, 0) :=
    fun a b ↦ (contDiffAt_partialThetaDeriv (h2_cd a b) k).differentiableAt one_ne_zero
  have hterm : ∀ a b, DifferentiableAt ℂ (fun y ↦ η a b *
      (D2 i a y * partialThetaDeriv (D2 j b) k y +
       D2 j b y * partialThetaDeriv (D2 i a) k y)) (z, 0) := fun a b ↦
    (differentiableAt_const _).fun_mul
      (((h2d i a).fun_mul (h3d j b)).fun_add ((h2d j b).fun_mul (h3d i a)))
  have hEq_k : partialThetaDeriv (plebanskiResidual η W i j) k =ᶠ[𝓝 (z, 0)] fun y ↦
      (partialThetaDeriv (partialThetaDeriv (partialZDeriv W j) i) k y -
        partialThetaDeriv (partialThetaDeriv (partialZDeriv W i) j) k y) -
      ∑ a : Fin n, ∑ b : Fin n, η a b *
        (D2 i a y * partialThetaDeriv (D2 j b) k y +
         D2 j b y * partialThetaDeriv (D2 i a) k y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact partialThetaDeriv_plebanskiResidual_eq η ((hW y hy).of_le (by norm_num)) i j k
  change (fderiv ℂ (partialThetaDeriv (plebanskiResidual η W i j) k) (z, 0)) (0, Pi.single p 1) = _
  rw [hEq_k.fderiv_eq]; change partialThetaDeriv _ p (z, 0) = _
  rw [partialThetaDeriv_sub (hZi.fun_sub hZj)
      (DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm a b) p,
    partialThetaDeriv_sub hZi hZj p,
    partialThetaDeriv_sum Finset.univ (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hterm a b) p]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialThetaDeriv_sum Finset.univ (fun b _ ↦ hterm a b) p]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [partialThetaDeriv_const_mul (((h2d i a).fun_mul (h3d j b)).fun_add
    ((h2d j b).fun_mul (h3d i a))) (η a b) p]; congr 1
  have hadd : partialThetaDeriv (fun y ↦ D2 i a y * partialThetaDeriv (D2 j b) k y +
      D2 j b y * partialThetaDeriv (D2 i a) k y) p (z, 0) =
      partialThetaDeriv (fun y ↦ D2 i a y * partialThetaDeriv (D2 j b) k y) p (z, 0) +
      partialThetaDeriv (fun y ↦ D2 j b y * partialThetaDeriv (D2 i a) k y) p (z, 0) := by
    rw [partialThetaDeriv_def, partialThetaDeriv_def, partialThetaDeriv_def,
      fderiv_fun_add ((h2d i a).fun_mul (h3d j b)) ((h2d j b).fun_mul (h3d i a))]; rfl
  rw [hadd, partialThetaDeriv_mul (h2d i a) (h3d j b) p,
    partialThetaDeriv_mul (h2d j b) (h3d i a) p]
  dsimp only [D2]
  rw [partialThetaDeriv_two_eq_zero_at_zero hU hU_inv hodd hz hW2 i a,
    partialThetaDeriv_two_eq_zero_at_zero hU hU_inv hodd hz hW2 j b]; ring

private lemma partialZDeriv_linearJoyceChristoffel (η : Matrix (Fin n) (Fin n) ℂ) {W : E₂ → ℂ}
    {U : Set E₂} (hU : IsOpen U) (hW : ∀ y ∈ U, ContDiffAt ℂ 4 W y) {z : E₁}
    (hz : (z, (0 : E₁)) ∈ U) (a b c q : Fin n) :
    partialZDeriv (fun y ↦ linearJoyceChristoffel η W a b q y.1) c (z, 0) =
      ∑ p : Fin n, η q p *
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv (partialZDeriv W c) a) b) p
          (z, 0) := by
  let P0 : E₂ →L[ℂ] E₂ := (ContinuousLinearMap.fst ℂ E₁ E₁).prod 0
  have hP0z : P0 (z, (0 : E₁)) = (z, 0) := by ext <;> simp [P0]
  have h2_cd : ∀ y ∈ U, ContDiffAt ℂ 2 (partialThetaDeriv (partialThetaDeriv W a) b) y :=
    fun y hy ↦ contDiffAt_partialThetaDeriv (contDiffAt_partialThetaDeriv (hW y hy) a) b
  have hd_g : ∀ p, DifferentiableAt ℂ (partialThetaDeriv (partialThetaDeriv
      (partialThetaDeriv W a) b) p) (P0 (z, (0 : E₁))) := fun p ↦ by
    rw [hP0z]; exact (contDiffAt_partialThetaDeriv (h2_cd (z, 0) hz) p).differentiableAt one_ne_zero
  have hslice_eq : ∀ p, (fun y : E₂ ↦ partialThetaDeriv (partialThetaDeriv
        (partialThetaDeriv W a) b) p (y.1, 0)) =
      (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) p) ∘ P0 :=
    fun p ↦ funext fun y ↦ congrArg _ (by ext <;> simp [P0])
  have hdiff_slice : ∀ p, DifferentiableAt ℂ (fun y : E₂ ↦
      partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) p (y.1, 0)) (z, 0) :=
    fun p ↦ by rw [hslice_eq p]; exact (hd_g p).comp (z, (0 : E₁)) P0.differentiableAt
  have hZ_slice : ∀ p, partialZDeriv (fun y ↦ partialThetaDeriv (partialThetaDeriv
        (partialThetaDeriv W a) b) p (y.1, 0)) c (z, 0) =
      partialZDeriv (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) p) c
        (z, 0) := fun p ↦ by
    simp only [partialZDeriv_def]; rw [hslice_eq p, fderiv_comp _ (hd_g p) P0.differentiableAt,
      P0.fderiv]
    have hP0c : P0 (Pi.single c (1 : ℂ), 0) = (Pi.single c (1 : ℂ), 0) := by ext <;> simp [P0]
    simp [ContinuousLinearMap.comp_apply, hP0z, hP0c]
  have hZ_comm3 : ∀ p,
      partialZDeriv (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) p) c (z, 0) =
      partialThetaDeriv (partialThetaDeriv (partialThetaDeriv (partialZDeriv W c) a) b) p
        (z, 0) := fun p ↦ by
    have h2Eq : (fun y ↦ partialZDeriv (partialThetaDeriv (partialThetaDeriv W a) b) c y) =ᶠ[
        𝓝 (z, 0)] fun y ↦ partialThetaDeriv (partialThetaDeriv (partialZDeriv W c) a) b y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      have s2 : (fun u ↦ partialZDeriv (partialThetaDeriv W a) c u) =ᶠ[𝓝 y]
          fun u ↦ partialThetaDeriv (partialZDeriv W c) a u := by
        filter_upwards [hU.mem_nhds hy] with u hu
        exact partialZDeriv_comm_partialThetaDeriv ((hW u hu).of_le (by norm_num)) a c
      have s3 : partialThetaDeriv (fun u ↦ partialZDeriv (partialThetaDeriv W a) c u) b y =
          partialThetaDeriv (fun u ↦ partialThetaDeriv (partialZDeriv W c) a u) b y := by
        change (fderiv ℂ (fun u ↦ partialZDeriv (partialThetaDeriv W a) c u) y)
            (0, Pi.single b 1) = _; rw [s2.fderiv_eq]; rfl
      exact (partialZDeriv_comm_partialThetaDeriv
        (contDiffAt_partialThetaDeriv ((hW y hy).of_le (by norm_num)) a) b c).trans s3
    rw [partialZDeriv_comm_partialThetaDeriv (h2_cd (z, 0) hz) p c]
    change (fderiv ℂ (fun y ↦ partialZDeriv (partialThetaDeriv
        (partialThetaDeriv W a) b) c y) (z, 0)) (0, Pi.single p 1) = _
    rw [h2Eq.fderiv_eq]; rfl
  rw [show (fun y : E₂ ↦ linearJoyceChristoffel η W a b q y.1) = fun y ↦ ∑ p : Fin n, η q p *
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) p (y.1, 0) from rfl,
    partialZDeriv_sum Finset.univ (fun p _ ↦ (differentiableAt_const _).fun_mul (hdiff_slice p)) c]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [partialZDeriv_const_mul (hdiff_slice p) (η q p) c, hZ_slice p, hZ_comm3 p]

/-- **Flatness of the linear Joyce connection**: for a `C⁴` odd Plebański solution `W` on an
`ι`-invariant open set `U` containing `(z, 0)` with `ηᵀ = -η`, the Christoffel symbols `Γ^q_{ij}`
satisfy the zero-curvature identity
`∂_{z_j} Γ^q_{ik} - ∂_{z_i} Γ^q_{jk} + ∑_r (Γ^r_{ik} Γ^q_{jr} - Γ^r_{jk} Γ^q_{ir}) = 0`. -/
theorem linearJoyceChristoffel_flat {η : Matrix (Fin n) (Fin n) ℂ} (hη : η.transpose = -η)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hU_inv : ∀ y ∈ U, joyceInvolution y ∈ U)
    (hodd : ∀ y ∈ U, W (joyceInvolution y) = -W y) (hW : ∀ y ∈ U, ContDiffAt ℂ 4 W y)
    (hsol : IsPlebanskiSolution η W U) {z : E₁} (hz : (z, (0 : E₁)) ∈ U) (i j k q : Fin n) :
    partialZDeriv (fun y ↦ linearJoyceChristoffel η W i k q y.1) j (z, 0) -
        partialZDeriv (fun y ↦ linearJoyceChristoffel η W j k q y.1) i (z, 0) +
      ∑ r : Fin n, (linearJoyceChristoffel η W i k r z * linearJoyceChristoffel η W j r q z -
        linearJoyceChristoffel η W j k r z * linearJoyceChristoffel η W i r q z) = 0 := by
  have hR_zero : ∀ p, partialThetaDeriv (partialThetaDeriv (plebanskiResidual η W i j) k) p
      (z, 0) = 0 := fun p ↦ by
    have hEq : partialThetaDeriv (plebanskiResidual η W i j) k =ᶠ[𝓝 (z, 0)] 0 := by
      have h0 : plebanskiResidual η W i j =ᶠ[𝓝 (z, 0)] 0 := by
        filter_upwards [hU.mem_nhds hz] with y hy; exact hsol y hy i j
      filter_upwards [eventually_eventually_nhds.mpr h0] with y hy
      change (fderiv ℂ (plebanskiResidual η W i j) y) (0, Pi.single k 1) = 0
      rw [Filter.EventuallyEq.fderiv_eq hy]; simp
    change (fderiv ℂ (partialThetaDeriv (plebanskiResidual η W i j) k) (z, 0))
        (0, Pi.single p 1) = 0
    rw [hEq.fderiv_eq]; simp
  have h3_comm23 : ∀ a b c : Fin n,
      partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) b) c (z, 0) =
        partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W a) c) b (z, 0) := fun a b c ↦
    partialThetaDeriv_comm (contDiffAt_partialThetaDeriv ((hW _ hz).of_le (by norm_num)) a) b c
  have hlin_sum : ∑ p : Fin n, η q p *
      partialThetaDeriv (partialThetaDeriv (plebanskiResidual η W i j) k) p (z, 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hR_zero p, mul_zero]
  simp_rw [partialThetaDeriv_two_plebanskiResidual_at_zero η hU hU_inv hodd hW hz i j k,
    mul_sub, Finset.sum_sub_distrib] at hlin_sum
  have hquad1 : (∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, η q p * (η a b *
        (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) a) p (z, 0) *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) b) k (z, 0)))) =
      ∑ r : Fin n, linearJoyceChristoffel η W j k r z * linearJoyceChristoffel η W i r q z := by
    simp only [linearJoyceChristoffel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [h3_comm23 j b k]; ring
  have hquad2 : (∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n, η q p * (η a b *
        (partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W j) b) p (z, 0) *
          partialThetaDeriv (partialThetaDeriv (partialThetaDeriv W i) a) k (z, 0)))) =
      -(∑ r : Fin n, linearJoyceChristoffel η W i k r z * linearJoyceChristoffel η W j r q z) := by
    simp only [linearJoyceChristoffel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h3_comm23 i a k, matrix_skew_entry hη a b]; ring
  rw [← partialZDeriv_linearJoyceChristoffel η hU hW hz i k j q,
    ← partialZDeriv_linearJoyceChristoffel η hU hW hz j k i q] at hlin_sum
  simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at hlin_sum
  rw [hquad1, hquad2] at hlin_sum
  calc _ = (partialZDeriv (fun y ↦ linearJoyceChristoffel η W i k q y.1) j (z, 0) -
          partialZDeriv (fun y ↦ linearJoyceChristoffel η W j k q y.1) i (z, 0)) -
        ((∑ r : Fin n, linearJoyceChristoffel η W j k r z * linearJoyceChristoffel η W i r q z) +
          -(∑ r : Fin n, linearJoyceChristoffel η W i k r z *
            linearJoyceChristoffel η W j r q z)) := by simp only [Finset.sum_sub_distrib]; ring
    _ = 0 := hlin_sum

end JoyceSymmetries

/-! ### `[Nontrivial]` Witnesses on `Fin 2 → ℂ` -/

section Witnesses

local notation "E2₁" => Fin 2 → ℂ
local notation "E2₂" => (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- Standard skew-symmetric symplectic matrix `ω = [[0, 1], [-1, 0]]` on `Fin 2 → ℂ`. -/
def stdOmegaMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
/-- Inverse skew-symmetric matrix `η = -ω = [[0, -1], [1, 0]]` on `Fin 2 → ℂ`. -/
def stdEtaMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then -1 else 1
/-- Defining formula for `stdOmegaMatrix`. -/
theorem stdOmegaMatrix_def : stdOmegaMatrix =
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1 := by rfl
/-- Defining formula for `stdEtaMatrix`. -/
theorem stdEtaMatrix_def : stdEtaMatrix =
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then -1 else 1 := by rfl

@[simp, grind =] theorem stdOmegaMatrix_apply (i j : Fin 2) :
    stdOmegaMatrix i j = if i = j then 0 else if i = 0 then 1 else -1 := by rfl
@[simp, grind =] theorem stdEtaMatrix_apply (i j : Fin 2) :
    stdEtaMatrix i j = if i = j then 0 else if i = 0 then -1 else 1 := by rfl

@[simp] theorem stdOmegaMatrix_transpose : stdOmegaMatrix.transpose = -stdOmegaMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem stdEtaMatrix_transpose : stdEtaMatrix.transpose = -stdEtaMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem stdOmegaMatrix_mul_stdEtaMatrix : stdOmegaMatrix * stdEtaMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem stdEtaMatrix_mul_stdOmegaMatrix : stdEtaMatrix * stdOmegaMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem stdOmegaMatrix_toLinearMap₂'_eq :
    Matrix.toLinearMap₂' ℂ stdOmegaMatrix = flatComplexSymplecticForm := by
  ext v w; simp [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ),
    flatComplexSymplecticForm_apply, Fin.sum_univ_two]; ring

/-- Non-trivial odd weight-`(-1)` Plebański potential `W(z, θ) = θ₀³ / (6 z₀)` on `Fin 2 → ℂ`. -/
noncomputable def cubicPlebanskiPotential (x : E2₂) : ℂ := (x.2 0) ^ 3 / (6 * x.1 0)
/-- Defining formula for `cubicPlebanskiPotential`. -/
theorem cubicPlebanskiPotential_def (x : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    cubicPlebanskiPotential x = (x.2 0) ^ 3 / (6 * x.1 0) := by rfl
@[simp, grind =] theorem cubicPlebanskiPotential_apply (z θ : E2₁) :
    cubicPlebanskiPotential (z, θ) = (θ 0) ^ 3 / (6 * z 0) := by rfl
/-- `cubicPlebanskiPotential` is odd under `joyceInvolution`. -/
theorem cubicPlebanskiPotential_joyceInvolution (x : E2₂) :
    cubicPlebanskiPotential (joyceInvolution x) = -cubicPlebanskiPotential x := by
  simp [cubicPlebanskiPotential_def, joyceInvolution_def]; ring
/-- `cubicPlebanskiPotential` is weight-`(-1)` homogeneous under `joyceScale`. -/
theorem cubicPlebanskiPotential_joyceScale {t : ℂ} (ht : t ≠ 0) (x : E2₂) :
    cubicPlebanskiPotential (joyceScale t x) = t⁻¹ * cubicPlebanskiPotential x := by
  simp only [cubicPlebanskiPotential_def, joyceScale_def, Pi.smul_apply, smul_eq_mul]; field_simp

private lemma isOpen_z0_ne_zero : IsOpen {y : E2₂ | y.1 0 ≠ 0} :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_fst)

private noncomputable def coordCLM (fstSide : Bool) (i : Fin 2) : E2₂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) i).comp
    (if fstSide then ContinuousLinearMap.fst ℂ _ _ else ContinuousLinearMap.snd ℂ _ _)

private lemma coordCLM_fderiv (fstSide : Bool) (i : Fin 2) (x v : E2₂) :
    fderiv ℂ (fun y ↦ coordCLM fstSide i y) x v = coordCLM fstSide i v := by
  change fderiv ℂ (coordCLM fstSide i) x v = _; rw [(coordCLM fstSide i).fderiv]

private lemma fderiv_monomial_pow_inv {x : E2₂} (hx : x.1 0 ≠ 0) (c : ℂ) (m k : ℕ) (v : E2₂) :
    fderiv ℂ (fun y : E2₂ ↦ c * ((y.2 0) ^ m * ((y.1 0) ^ k)⁻¹)) x v =
      c * (((m : ℂ) * (x.2 0) ^ (m - 1) * v.2 0) * ((x.1 0) ^ k)⁻¹ +
        (x.2 0) ^ m * (-((k : ℂ) * (x.1 0) ^ (k - 1) * v.1 0) / ((x.1 0) ^ k) ^ 2)) := by
  have hfd : fderiv ℂ (fun y : E2₂ ↦ c * ((y.2 0) ^ m * ((y.1 0) ^ k)⁻¹)) x = _ :=
    ((((coordCLM false 0).hasFDerivAt.pow m).mul ((hasFDerivAt_inv (pow_ne_zero k hx)).comp x
      ((coordCLM true 0).hasFDerivAt.pow k))).const_mul c).fderiv
  rw [hfd]; simp [coordCLM, div_eq_mul_inv]; ring

private lemma partialThetaDeriv_cubicPlebanskiPotential {x : E2₂} (hx : x.1 0 ≠ 0) (i : Fin 2) :
    partialThetaDeriv cubicPlebanskiPotential i x =
      if i = 0 then (x.2 0) ^ 2 / (2 * x.1 0) else 0 := by
  have hW : cubicPlebanskiPotential = fun y ↦ (1 / 6 : ℂ) * ((y.2 0) ^ 3 * ((y.1 0) ^ 1)⁻¹) :=
    funext fun y ↦ by simp [cubicPlebanskiPotential_def]; ring
  simp only [partialThetaDeriv_def, hW, fderiv_monomial_pow_inv hx]
  fin_cases i <;> [simp; simp]; field_simp [hx]; ring

private lemma partialZDeriv_cubicPlebanskiPotential {x : E2₂} (hx : x.1 0 ≠ 0) (i : Fin 2) :
    partialZDeriv cubicPlebanskiPotential i x =
      if i = 0 then -(x.2 0) ^ 3 / (6 * (x.1 0) ^ 2) else 0 := by
  have hW : cubicPlebanskiPotential = fun y ↦ (1 / 6 : ℂ) * ((y.2 0) ^ 3 * ((y.1 0) ^ 1)⁻¹) :=
    funext fun y ↦ by simp [cubicPlebanskiPotential_def]; ring
  simp only [partialZDeriv_def, hW, fderiv_monomial_pow_inv hx]
  fin_cases i <;> [simp; simp]; field_simp [hx]

private lemma partialThetaDeriv_two_cubicPlebanskiPotential {x : E2₂} (hx : x.1 0 ≠ 0)
    (i j : Fin 2) : partialThetaDeriv (partialThetaDeriv cubicPlebanskiPotential i) j x =
      if i = 0 ∧ j = 0 then x.2 0 / x.1 0 else 0 := by
  have hEq : partialThetaDeriv cubicPlebanskiPotential i =ᶠ[𝓝 x]
      fun y ↦ if i = 0 then (1 / 2 : ℂ) * ((y.2 0) ^ 2 * ((y.1 0) ^ 1)⁻¹) else 0 := by
    filter_upwards [isOpen_z0_ne_zero.mem_nhds hx] with y hy
    rw [partialThetaDeriv_cubicPlebanskiPotential hy i]; split_ifs <;> [simp; simp]; ring
  change (fderiv ℂ (partialThetaDeriv cubicPlebanskiPotential i) x) (0, Pi.single j 1) = _
  rw [hEq.fderiv_eq]; fin_cases i
  · change (fderiv ℂ (fun y ↦ (1 / 2 : ℂ) * ((y.2 0) ^ 2 * ((y.1 0) ^ 1)⁻¹)) x)
      (0, Pi.single j 1) = _
    rw [fderiv_monomial_pow_inv hx (1 / 2 : ℂ) 2 1 (0, Pi.single j 1)]
    fin_cases j <;> [simp; simp]; field_simp [hx]
  · simp

/-- `cubicPlebanskiPotential` solves Plebański's second heavenly equation on `{x | x.1 0 ≠ 0}`
with respect to `stdEtaMatrix`. -/
theorem isPlebanskiSolution_cubicPlebanskiPotential :
    IsPlebanskiSolution stdEtaMatrix cubicPlebanskiPotential {x : E2₂ | x.1 0 ≠ 0} := by
  intro x hx i j
  have hEqZ : ∀ a : Fin 2, partialZDeriv cubicPlebanskiPotential a =ᶠ[𝓝 x]
      fun y ↦ if a = 0 then -(1 / 6 : ℂ) * ((y.2 0) ^ 3 * ((y.1 0) ^ 2)⁻¹) else 0 := fun a ↦ by
    filter_upwards [isOpen_z0_ne_zero.mem_nhds hx] with y hy
    rw [partialZDeriv_cubicPlebanskiPotential hy a]; split_ifs <;> [simp; simp]; ring
  have hmix : ∀ a b : Fin 2, partialThetaDeriv (partialZDeriv cubicPlebanskiPotential a) b x =
      if a = 0 ∧ b = 0 then -(x.2 0) ^ 2 / (2 * (x.1 0) ^ 2) else 0 := fun a b ↦ by
    change (fderiv ℂ (partialZDeriv cubicPlebanskiPotential a) x) (0, Pi.single b 1) = _
    rw [(hEqZ a).fderiv_eq]; fin_cases a
    · change (fderiv ℂ (fun y ↦ -(1 / 6 : ℂ) * ((y.2 0) ^ 3 * ((y.1 0) ^ 2)⁻¹)) x)
        (0, Pi.single b 1) = _
      rw [fderiv_monomial_pow_inv hx (-(1 / 6 : ℂ)) 3 2 (0, Pi.single b 1)]
      fin_cases b <;> [simp; simp]; field_simp [hx]; ring
    · simp
  simp only [plebanskiResidual_apply, Fin.sum_univ_two,
    partialThetaDeriv_two_cubicPlebanskiPotential hx, hmix]
  fin_cases i <;> fin_cases j <;> simp

/-- Non-triviality witness for the linear Joyce connection of `cubicPlebanskiPotential`:
`Γ¹₀₀(z) = +(z 0)⁻¹ ≠ 0` when `z 0 = 1`. -/
theorem linearJoyceChristoffel_cubicPlebanskiPotential_ne_zero :
    linearJoyceChristoffel stdEtaMatrix cubicPlebanskiPotential 0 0 1 (fun _ ↦ 1) ≠ 0 := by
  let x0 : E2₂ := ((fun _ ↦ 1), 0)
  have hEq : partialThetaDeriv (partialThetaDeriv cubicPlebanskiPotential 0) 0 =ᶠ[𝓝 x0]
      fun y ↦ (1 : ℂ) * ((y.2 0) ^ 1 * ((y.1 0) ^ 1)⁻¹) := by
    filter_upwards [isOpen_z0_ne_zero.mem_nhds (by simp [x0] : x0.1 0 ≠ 0)] with y hy
    rw [partialThetaDeriv_two_cubicPlebanskiPotential hy 0 0]; simp [div_eq_mul_inv]
  have h3 : ∀ p : Fin 2, partialThetaDeriv (partialThetaDeriv
      (partialThetaDeriv cubicPlebanskiPotential 0) 0) p x0 = if p = 0 then (1 : ℂ) else 0 :=
    fun p ↦ by
      change (fderiv ℂ (partialThetaDeriv (partialThetaDeriv cubicPlebanskiPotential 0) 0) x0)
          (0, Pi.single p 1) = _
      rw [hEq.fderiv_eq, fderiv_monomial_pow_inv (by simp [x0] : x0.1 0 ≠ 0)]
      fin_cases p <;> simp [x0]
  simp only [linearJoyceChristoffel_apply, Fin.sum_univ_two,
    show ((fun _ : Fin 2 ↦ (1 : ℂ)), 0) = x0 from rfl, h3, stdEtaMatrix_apply]; norm_num

/-- Concrete potential `W(z, θ) = z₀ θ₁` on `Fin 2 → ℂ` failing Plebański's second heavenly
equation (non-tautology negative witness). -/
def nonPlebanskiPotential (x : E2₂) : ℂ := x.1 0 * x.2 1
/-- Defining formula for `nonPlebanskiPotential`. -/
theorem nonPlebanskiPotential_def (x : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    nonPlebanskiPotential x = x.1 0 * x.2 1 := by rfl
@[simp, grind =] theorem nonPlebanskiPotential_apply (z θ : E2₁) :
    nonPlebanskiPotential (z, θ) = z 0 * θ 1 := by rfl

/-- `nonPlebanskiPotential` fails `IsPlebanskiSolution` on `Set.univ` with respect to
`stdEtaMatrix`. -/
theorem not_isPlebanskiSolution_nonPlebanskiPotential :
    ¬ IsPlebanskiSolution stdEtaMatrix nonPlebanskiPotential Set.univ := by
  intro hsol; have hres := hsol (0, 0) (Set.mem_univ _) 1 0
  have hmul : ∀ y v : E2₂, fderiv ℂ nonPlebanskiPotential y v = y.1 0 * v.2 1 + y.2 1 * v.1 0 :=
    fun y v ↦ by
      change fderiv ℂ (fun u ↦ coordCLM true 0 u * coordCLM false 1 u) y v = _
      rw [fderiv_fun_mul (coordCLM true 0).differentiableAt (coordCLM false 1).differentiableAt]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℂ (fun u ↦ coordCLM true 0 u) y v = v.1 0 from coordCLM_fderiv true 0 y v,
        show fderiv ℂ (fun u ↦ coordCLM false 1 u) y v = v.2 1 from coordCLM_fderiv false 1 y v]
      rfl
  have hZ0 : partialZDeriv nonPlebanskiPotential 0 = fun y ↦ y.2 1 := funext fun y ↦ by simp [hmul]
  have hZ1 : partialZDeriv nonPlebanskiPotential 1 = 0 := funext fun y ↦ by simp [hmul]
  have hT (a : Fin 2) : partialThetaDeriv nonPlebanskiPotential a =
      fun y ↦ if a = 1 then y.1 0 else 0 := funext fun y ↦ by
    simp only [partialThetaDeriv_def, hmul]; fin_cases a <;> simp
  have hZ01 : partialThetaDeriv (partialZDeriv nonPlebanskiPotential 0) 1 (0, 0) = 1 := by
    rw [hZ0, partialThetaDeriv_def]
    simpa [coordCLM] using coordCLM_fderiv false 1 (0, 0) (0, Pi.single 1 1)
  have hZ10 : partialThetaDeriv (partialZDeriv nonPlebanskiPotential 1) 0 (0, 0) = 0 := by
    rw [hZ1]; simp
  have hTT (a b : Fin 2) :
      partialThetaDeriv (partialThetaDeriv nonPlebanskiPotential a) b (0, 0) = 0 := by
    rw [hT a]; fin_cases a
    · simp
    · rw [partialThetaDeriv_def]; simpa [coordCLM] using coordCLM_fderiv true 0 (0, 0) (0,
      Pi.single b 1)
  simp only [plebanskiResidual_apply, Fin.sum_univ_two, hZ01, hZ10, hTT] at hres; norm_num at hres

end Witnesses
end PaperLib.JoyceStructure
