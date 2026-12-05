module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Symplectic Reflection Calculus on the Standard Representation of S₃

Explicit coordinate model of the two-dimensional standard representation $W = R^2$ of
$\mathfrak{S}_3$ over any commutative ring $R$, with its $\mathfrak{S}_3$-invariant symmetric
form, sign-intertwining skew-symmetric endomorphism, transposition reflection projectors,
symplectic four-space $U = W \times W$, and classification of equivariant bilinear pairings.

## Main declarations

* `TauCeti.sym3StdRep`, `TauCeti.sym3StdRepEquivStandard`: explicit $\mathfrak{S}_3$-representation
  on $\mathrm{Fin}\ 2 \to R$ in basis $e_1 = u_0 - u_2$, $e_2 = u_1 - u_2$, isomorphic to
  `TauCeti.standardRepresentation R (Fin 3)`.
* `TauCeti.sym3StdForm`, `TauCeti.isSymm_sym3StdForm`, `TauCeti.sym3StdForm_sym3StdRep`,
  `TauCeti.nondegenerate_sym3StdForm`, `TauCeti.sym3StdJ`, `TauCeti.sym3StdJ_comp_sym3StdJ`,
  `TauCeti.sym3StdForm_sym3StdJ_left`, `TauCeti.sym3StdForm_sym3StdJ_both`,
  `TauCeti.sym3StdRep_comp_sym3StdJ`: invariant symmetric form (Gram matrix `[[2, 1], [1, 2]]`) and
  sign-intertwining skew-symmetric endomorphism $J$ with $J^2 = -3 \cdot \mathrm{id}$.
* `TauCeti.sym3Transpositions`, `TauCeti.mem_sym3Transpositions_iff`,
  `TauCeti.card_sym3Transpositions`, `TauCeti.sign_of_mem_sym3Transpositions`,
  `TauCeti.trace_sym3StdRep_of_mem_sym3Transpositions`, `TauCeti.sum_sym3Transpositions_sym3StdRep`,
  `TauCeti.sym3TranspositionProj`, `TauCeti.sym3TranspositionProj_comp_self`,
  `TauCeti.sym3StdForm_sym3TranspositionProj_right`, `TauCeti.sum_sym3TranspositionProj`,
  `TauCeti.sym3StdRep_comp_sym3TranspositionProj_comp_inv`: transpositions and projectors $P_s$.
* `TauCeti.sym3SymplecticRep`, `TauCeti.sym3SymplecticForm`, `TauCeti.isAlt_sym3SymplecticForm`,
  `TauCeti.sym3SymplecticForm_sym3SymplecticRep`, `TauCeti.nondegenerate_sym3SymplecticForm`,
  `TauCeti.sym3ReflectionForm`, `TauCeti.isAlt_sym3ReflectionForm`,
  `TauCeti.ker_sym3ReflectionForm`, `TauCeti.orthogonal_top_sym3ReflectionForm`,
  `TauCeti.sym3ReflectionForm_eq_sym3SymplecticForm_of_mem_range`,
  `TauCeti.restrict_sym3ReflectionForm_range`,
  `TauCeti.sym3ReflectionForm_conj_sym3SymplecticRep`, `TauCeti.sum_sym3ReflectionForm`: symplectic
  four-space $W \times W$, symplectic form $\omega$, and reflection forms $\omega_s$.
* `TauCeti.existsUnique_eq_mul_sym3StdForm_of_invariant`,
  `TauCeti.existsUnique_eq_mul_sym3StdForm_sym3StdJ_of_sign_equivariant`,
  `TauCeti.eq_zero_of_mul_sym3StdForm_add_mul_sym3StdJ_eq_zero`: classification and independence of
  $\mathfrak{S}_3$-equivariant bilinear pairings, with $\mathbb{Q}$, $\mathbb{C}$,
  $\mathbb{Z}/3\mathbb{Z}$, and $\mathbb{Z}/2\mathbb{Z}$ witnesses.
-/

public section

namespace TauCeti

open _root_.MonoidAlgebra

/-! ### Standard Representation of `S₃` in Basis `(e₁, e₂)` -/

section StandardModel

variable {R : Type*} [CommRing R]

private def sym3Lift (v : Fin 2 → R) : Fin 3 → R
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 1
  | ⟨2, _⟩ => -(v 0 + v 1)

private theorem sym3Lift_castSucc (v : Fin 2 → R) (i : Fin 2) :
    sym3Lift v i.castSucc = v i := by fin_cases i <;> rfl

private theorem sym3Lift_add (v w : Fin 2 → R) (k : Fin 3) :
    sym3Lift (v + w) k = sym3Lift v k + sym3Lift w k := by
  fin_cases k
  · rfl
  · rfl
  · change -(v 0 + w 0 + (v 1 + w 1)) = -(v 0 + v 1) + -(w 0 + w 1); ring

private theorem sym3Lift_smul (r : R) (v : Fin 2 → R) (k : Fin 3) :
    sym3Lift (r • v) k = r * sym3Lift v k := by
  fin_cases k
  · rfl
  · rfl
  · change -(r * v 0 + r * v 1) = r * -(v 0 + v 1); ring

variable (R) in
private def sym3StdAction (g : Equiv.Perm (Fin 3)) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun v i := sym3Lift v (g⁻¹ i.castSucc)
  map_add' v w := funext fun i ↦ sym3Lift_add v w (g⁻¹ i.castSucc)
  map_smul' r v := funext fun i ↦ sym3Lift_smul r v (g⁻¹ i.castSucc)

private theorem sym3Lift_sym3StdAction (g : Equiv.Perm (Fin 3)) (v : Fin 2 → R) (k : Fin 3) :
    sym3Lift (sym3StdAction R g v) k = sym3Lift v (g⁻¹ k) := by
  fin_cases k
  · rfl
  · rfl
  · change -(sym3Lift v (g⁻¹ 0) + sym3Lift v (g⁻¹ 1)) = sym3Lift v (g⁻¹ 2)
    have hsum : ∑ j : Fin 3, sym3Lift v (g⁻¹ j) = 0 := by
      rw [Equiv.sum_comp g⁻¹ (sym3Lift v), Fin.sum_univ_three]; simp [sym3Lift]
    rw [Fin.sum_univ_three] at hsum; linear_combination -hsum

variable (R) in
/-- Explicit standard representation of $\mathfrak{S}_3$ on $\mathrm{Fin}\ 2 \to R$ over any
commutative ring $R$, corresponding to basis $e_1 = u_0 - u_2$, $e_2 = u_1 - u_2$. -/
def sym3StdRep : Representation R (Equiv.Perm (Fin 3)) (Fin 2 → R) where
  toFun := sym3StdAction R
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ sym3Lift_castSucc v i
  map_mul' g h := LinearMap.ext fun v ↦ funext fun i ↦ by
    change sym3Lift v ((g * h)⁻¹ i.castSucc) = sym3Lift (sym3StdAction R h v) (g⁻¹ i.castSucc)
    rw [sym3Lift_sym3StdAction, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Evaluation formula for `TauCeti.sym3StdRep` via the zero-sum lift to `Fin 3`. -/
theorem sym3StdRep_def (g : Equiv.Perm (Fin 3)) (v : Fin 2 → R) (i : Fin 2) :
    sym3StdRep R g v i =
      match g⁻¹ i.castSucc with
      | ⟨0, _⟩ => v 0
      | ⟨1, _⟩ => v 1
      | ⟨2, _⟩ => -(v 0 + v 1) := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_zero_one_zero (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 0 1) v 0 = v 1 := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_zero_one_one (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 0 1) v 1 = v 0 := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_zero_two_zero (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 0 2) v 0 = -(v 0 + v 1) := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_zero_two_one (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 0 2) v 1 = v 1 := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_one_two_zero (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 1 2) v 0 = v 0 := (rfl)

@[simp, grind =] theorem sym3StdRep_swap_one_two_one (v : Fin 2 → R) :
    sym3StdRep R (Equiv.swap 1 2) v 1 = -(v 0 + v 1) := (rfl)

@[simp, grind =] theorem sym3StdRep_finRotate_zero (v : Fin 2 → R) :
    sym3StdRep R (finRotate 3) v 0 = -(v 0 + v 1) := (rfl)

@[simp, grind =] theorem sym3StdRep_finRotate_one (v : Fin 2 → R) :
    sym3StdRep R (finRotate 3) v 1 = v 0 := (rfl)

@[simp, grind =] theorem sym3StdRep_finRotate_inv_zero (v : Fin 2 → R) :
    sym3StdRep R (finRotate 3)⁻¹ v 0 = v 1 := (rfl)

@[simp, grind =] theorem sym3StdRep_finRotate_inv_one (v : Fin 2 → R) :
    sym3StdRep R (finRotate 3)⁻¹ v 1 = -(v 0 + v 1) := (rfl)

private noncomputable def sym3ToMonoidAlgebra (v : Fin 2 → R) : MonoidAlgebra R (Fin 3) :=
  v 0 • (single (0 : Fin 3) (1 : R) - single (2 : Fin 3) 1) +
    v 1 • (single (1 : Fin 3) (1 : R) - single (2 : Fin 3) 1)

private theorem coeff_sym3ToMonoidAlgebra (v : Fin 2 → R) (k : Fin 3) :
    (sym3ToMonoidAlgebra v).coeff k = sym3Lift v k := by
  fin_cases k
  · simp [sym3ToMonoidAlgebra, sym3Lift]
  · simp [sym3ToMonoidAlgebra, sym3Lift]
  · simp [sym3ToMonoidAlgebra, sym3Lift]; ring

private theorem sym3ToMonoidAlgebra_mem (v : Fin 2 → R) :
    sym3ToMonoidAlgebra v ∈ augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3) :=
  Submodule.add_mem _
    (Submodule.smul_mem _ _ (single_sub_single_mem_augmentationSubrepresentation 0 2))
    (Submodule.smul_mem _ _ (single_sub_single_mem_augmentationSubrepresentation 1 2))

variable (R) in
private noncomputable def sym3StdLinearEquiv :
    (Fin 2 → R) ≃ₗ[R]
      (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule where
  toFun v := ⟨sym3ToMonoidAlgebra v, sym3ToMonoidAlgebra_mem v⟩
  map_add' v w := Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change (sym3ToMonoidAlgebra (v + w)).coeff k =
      (sym3ToMonoidAlgebra v + sym3ToMonoidAlgebra w).coeff k
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sym3ToMonoidAlgebra,
      coeff_sym3ToMonoidAlgebra, coeff_sym3ToMonoidAlgebra, sym3Lift_add]
  map_smul' r v := Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change (sym3ToMonoidAlgebra (r • v)).coeff k = (r • sym3ToMonoidAlgebra v).coeff k
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_sym3ToMonoidAlgebra,
      coeff_sym3ToMonoidAlgebra, sym3Lift_smul]
  invFun u i := u.1.coeff i.castSucc
  left_inv v := funext fun i ↦ by simpa [coeff_sym3ToMonoidAlgebra] using sym3Lift_castSucc v i
  right_inv u := Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change (sym3ToMonoidAlgebra fun i ↦ u.1.coeff i.castSucc).coeff k = u.1.coeff k
    rw [coeff_sym3ToMonoidAlgebra]
    have hsum : ∑ j : Fin 3, u.1.coeff j = 0 := by
      simpa [Finsupp.sum_fintype] using mem_augmentationSubrepresentation_iff.mp u.2
    fin_cases k
    · rfl
    · rfl
    · rw [Fin.sum_univ_three] at hsum
      change -(u.1.coeff 0 + u.1.coeff 1) = u.1.coeff 2; linear_combination -hsum

variable (R) in
/-- Equivariant isomorphism between `TauCeti.sym3StdRep R` and
`TauCeti.standardRepresentation R (Fin 3)` sending `Pi.single 0 1` to `single 0 1 - single 2 1`
and `Pi.single 1 1` to `single 1 1 - single 2 1`. -/
noncomputable def sym3StdRepEquivStandard :
    (sym3StdRep R).Equiv (standardRepresentation R (Fin 3)) :=
  Representation.Equiv.mk (sym3StdLinearEquiv R) fun g ↦
    LinearMap.ext fun v ↦ Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
      change (sym3ToMonoidAlgebra (sym3StdAction R g v)).coeff k =
        (standardRepresentation R (Fin 3) g
          ⟨sym3ToMonoidAlgebra v, sym3ToMonoidAlgebra_mem v⟩ : MonoidAlgebra R (Fin 3)).coeff k
      rw [coe_standardRepresentation_apply, Representation.coeff_ofMulAction,
        coeff_sym3ToMonoidAlgebra, coeff_sym3ToMonoidAlgebra, sym3Lift_sym3StdAction,
        Equiv.Perm.smul_def]

@[simp, grind =] theorem coe_sym3StdRepEquivStandard_apply (v : Fin 2 → R) :
    (sym3StdRepEquivStandard R v : MonoidAlgebra R (Fin 3)) =
      v 0 • (single (0 : Fin 3) (1 : R) - single (2 : Fin 3) 1) +
        v 1 • (single (1 : Fin 3) (1 : R) - single (2 : Fin 3) 1) := by
  rw [sym3StdRepEquivStandard, Representation.Equiv.mk_apply]; rfl

@[simp, grind =] theorem sym3StdRepEquivStandard_symm_apply
    (u : (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) (i : Fin 2) :
    (sym3StdRepEquivStandard R).symm u i = u.1.coeff i.castSucc := by
  have h := congrArg (fun x : (augmentationSubrepresentation R (Equiv.Perm (Fin 3))
      (Fin 3)).toSubmodule ↦ x.1.coeff i.castSucc) ((sym3StdRepEquivStandard R).apply_symm_apply u)
  have hcoeff := coeff_sym3ToMonoidAlgebra ((sym3StdRepEquivStandard R).symm u) i.castSucc
  rw [sym3Lift_castSucc] at hcoeff; rw [coe_sym3StdRepEquivStandard_apply] at h
  exact hcoeff.symm.trans h

/-- Under `sym3StdRepEquivStandard`, `Pi.single 0 1` maps to `single 0 1 - single 2 1`. -/
theorem sym3StdRepEquivStandard_single_zero :
    (sym3StdRepEquivStandard R (Pi.single 0 1) : MonoidAlgebra R (Fin 3)) =
      single (0 : Fin 3) (1 : R) - single (2 : Fin 3) 1 := by simp

/-- Under `sym3StdRepEquivStandard`, `Pi.single 1 1` maps to `single 1 1 - single 2 1`. -/
theorem sym3StdRepEquivStandard_single_one :
    (sym3StdRepEquivStandard R (Pi.single 1 1) : MonoidAlgebra R (Fin 3)) =
      single (1 : Fin 3) (1 : R) - single (2 : Fin 3) 1 := by simp

/-! ### Invariant Bilinear Form `sym3StdForm` and Skew-Symmetric Intertwiner `sym3StdJ` -/

variable (R) in
/-- The $\mathfrak{S}_3$-invariant symmetric bilinear form on $\mathrm{Fin}\ 2 \to R$ with Gram
matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def sym3StdForm : LinearMap.BilinForm R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun v w ↦ 2 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + 2 * v 1 * w 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =] theorem sym3StdForm_apply (v w : Fin 2 → R) :
    sym3StdForm R v w = 2 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + 2 * v 1 * w 1 := (rfl)

/-- The Gram matrix of `TauCeti.sym3StdForm R` in the standard basis of `Fin 2 → R`. -/
theorem toMatrix'_sym3StdForm :
    LinearMap.BilinForm.toMatrix' (sym3StdForm R) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : R) else 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.BilinForm.toMatrix'_apply]

private theorem sym3StdForm_eq_sum_sym3Lift (v w : Fin 2 → R) :
    sym3StdForm R v w = ∑ k : Fin 3, sym3Lift v k * sym3Lift w k := by
  rw [Fin.sum_univ_three]; simp only [sym3StdForm_apply, sym3Lift]; ring

/-- `TauCeti.sym3StdForm R` is symmetric over every commutative ring `R`. -/
theorem isSymm_sym3StdForm : (sym3StdForm R).IsSymm :=
  ⟨fun v w ↦ by simp only [sym3StdForm_apply]; ring⟩

/-- Symmetry of `TauCeti.sym3StdForm R` in evaluated form. -/
theorem sym3StdForm_comm (v w : Fin 2 → R) : sym3StdForm R v w = sym3StdForm R w v :=
  isSymm_sym3StdForm.eq v w

/-- `TauCeti.sym3StdForm R` is invariant under `TauCeti.sym3StdRep R`. -/
@[grind =] theorem sym3StdForm_sym3StdRep (g : Equiv.Perm (Fin 3)) (v w : Fin 2 → R) :
    sym3StdForm R (sym3StdRep R g v) (sym3StdRep R g w) = sym3StdForm R v w := by
  rw [sym3StdForm_eq_sum_sym3Lift, sym3StdForm_eq_sum_sym3Lift]
  change ∑ k : Fin 3, sym3Lift (sym3StdAction R g v) k * sym3Lift (sym3StdAction R g w) k = _
  simp_rw [sym3Lift_sym3StdAction]
  exact Equiv.sum_comp g⁻¹ fun k ↦ sym3Lift v k * sym3Lift w k

/-- `TauCeti.sym3StdForm R` is nondegenerate whenever `3` is a unit in `R`. -/
theorem nondegenerate_sym3StdForm (h3 : IsUnit (3 : R)) : (sym3StdForm R).Nondegenerate := by
  have hleft : (sym3StdForm R).SeparatingLeft := fun v hv ↦ by
    have h0 : 2 * v 0 + v 1 = 0 := by simpa [sym3StdForm_apply] using hv (Pi.single 0 1)
    have h1 : v 0 + 2 * v 1 = 0 := by simpa [sym3StdForm_apply] using hv (Pi.single 1 1)
    have hv0 : v 0 = 0 := h3.mul_right_eq_zero.mp (by linear_combination 2 * h0 - h1)
    have hv1 : v 1 = 0 := h3.mul_right_eq_zero.mp (by linear_combination 2 * h1 - h0)
    ext i; fin_cases i <;> assumption
  exact ⟨hleft, fun w hw ↦ hleft w fun v ↦ (sym3StdForm_comm w v).trans (hw v)⟩

variable (R) in
/-- The sign-intertwining skew-symmetric endomorphism $J$ of $\mathrm{Fin}\ 2 \to R$ with matrix
$\begin{pmatrix} 1 & 2 \\ -2 & -1 \end{pmatrix}$ in the standard basis. -/
def sym3StdJ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun v i := if i = 0 then v 0 + 2 * v 1 else -2 * v 0 - v 1
  map_add' v w := funext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' r v := funext fun i ↦ by fin_cases i <;> simp <;> ring

/-- Coordinatewise definition of `TauCeti.sym3StdJ R`. -/
theorem sym3StdJ_def (v : Fin 2 → R) (i : Fin 2) :
    sym3StdJ R v i = if i = 0 then v 0 + 2 * v 1 else -2 * v 0 - v 1 := (rfl)

@[simp, grind =] theorem sym3StdJ_apply_zero (v : Fin 2 → R) :
    sym3StdJ R v 0 = v 0 + 2 * v 1 := (rfl)

@[simp, grind =] theorem sym3StdJ_apply_one (v : Fin 2 → R) :
    sym3StdJ R v 1 = -2 * v 0 - v 1 := (rfl)

/-- The matrix of `TauCeti.sym3StdJ R` in the standard basis of `Fin 2 → R`. -/
theorem toMatrix'_sym3StdJ :
    LinearMap.toMatrix' (sym3StdJ R) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : R) else 2) else (if j = 0 then -2 else -1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply]

/-- The square of `TauCeti.sym3StdJ R` is multiplication by `-3`. -/
theorem sym3StdJ_comp_sym3StdJ : sym3StdJ R ∘ₗ sym3StdJ R = (-3 : R) • LinearMap.id :=
  LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring

@[simp, grind =] theorem sym3StdJ_sym3StdJ (v : Fin 2 → R) :
    sym3StdJ R (sym3StdJ R v) = (-3 : R) • v :=
  LinearMap.congr_fun sym3StdJ_comp_sym3StdJ v

/-- Evaluation of `sym3StdForm (sym3StdJ v) w` as three times the determinant pairing. -/
theorem sym3StdForm_sym3StdJ_eq_three_mul_det (v w : Fin 2 → R) :
    sym3StdForm R (sym3StdJ R v) w = 3 * (v 1 * w 0 - v 0 * w 1) := by
  simp only [sym3StdForm_apply, sym3StdJ_apply_zero, sym3StdJ_apply_one]; ring

/-- `TauCeti.sym3StdJ R` is skew-adjoint with respect to `TauCeti.sym3StdForm R`. -/
theorem sym3StdForm_sym3StdJ_left (v w : Fin 2 → R) :
    sym3StdForm R (sym3StdJ R v) w = -sym3StdForm R v (sym3StdJ R w) := by
  simp only [sym3StdForm_apply, sym3StdJ_apply_zero, sym3StdJ_apply_one]; ring

/-- Applying `TauCeti.sym3StdJ R` to both arguments scales `TauCeti.sym3StdForm R` by `3`. -/
theorem sym3StdForm_sym3StdJ_both (v w : Fin 2 → R) :
    sym3StdForm R (sym3StdJ R v) (sym3StdJ R w) = 3 * sym3StdForm R v w := by
  rw [sym3StdForm_sym3StdJ_left, sym3StdJ_sym3StdJ, map_smul, smul_eq_mul]; ring

/-- `TauCeti.sym3StdJ R` intertwines `TauCeti.sym3StdRep R` up to the sign character. -/
theorem sym3StdRep_comp_sym3StdJ (g : Equiv.Perm (Fin 3)) :
    sym3StdRep R g ∘ₗ sym3StdJ R =
      ((Equiv.Perm.sign g : ℤ) : R) • (sym3StdJ R ∘ₗ sym3StdRep R g) := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 ∧
      Equiv.Perm.sign (finRotate 3) = 1 ∧ Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by decide
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rcases Equiv.Perm.fin_three_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> simp [hs] <;> ring

/-- Pointwise sign-intertwining identity for `TauCeti.sym3StdJ R`. -/
theorem sym3StdRep_sym3StdJ (g : Equiv.Perm (Fin 3)) (v : Fin 2 → R) :
    sym3StdRep R g (sym3StdJ R v) =
      ((Equiv.Perm.sign g : ℤ) : R) • sym3StdJ R (sym3StdRep R g v) :=
  LinearMap.congr_fun (sym3StdRep_comp_sym3StdJ g) v

/-- The pairing `(v, w) ↦ sym3StdForm R (sym3StdJ R v) w` is $\mathfrak{S}_3$-sign-equivariant. -/
theorem sym3StdForm_sym3StdJ_sym3StdRep (g : Equiv.Perm (Fin 3)) (v w : Fin 2 → R) :
    sym3StdForm R (sym3StdJ R (sym3StdRep R g v)) (sym3StdRep R g w) =
      ((Equiv.Perm.sign g : ℤ) : R) * sym3StdForm R (sym3StdJ R v) w := by
  have hsq : (((Equiv.Perm.sign g : ℤ) : R) * ((Equiv.Perm.sign g : ℤ) : R)) = 1 := by
    norm_cast; exact Units.val_mul (Equiv.Perm.sign g) (Equiv.Perm.sign g) ▸ by simp
  have hJ : sym3StdJ R (sym3StdRep R g v) =
      ((Equiv.Perm.sign g : ℤ) : R) • sym3StdRep R g (sym3StdJ R v) := by
    rw [sym3StdRep_sym3StdJ, smul_smul, hsq, one_smul]
  rw [hJ, LinearMap.BilinForm.smul_left, sym3StdForm_sym3StdRep]

end StandardModel

/-! ### Transpositions and Symplectic Reflection Projectors -/

section Transpositions

/-- The three transpositions `(0 1)`, `(0 2)`, and `(1 2)` in $\mathfrak{S}_3$. -/
def sym3Transpositions : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

/-- Definitional expansion of `TauCeti.sym3Transpositions`. -/
theorem sym3Transpositions_def :
    sym3Transpositions = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := (rfl)

/-- A permutation of `Fin 3` belongs to `TauCeti.sym3Transpositions` iff it is a swap. -/
@[simp, grind =] theorem mem_sym3Transpositions_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ sym3Transpositions ↔ g.IsSwap := by
  rw [sym3Transpositions_def]
  constructor
  · intro hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> exact Equiv.Perm.swap_isSwap_iff.mpr (by decide)
  · rintro ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- `TauCeti.sym3Transpositions` is the filter of all swaps in `Equiv.Perm (Fin 3)`. -/
theorem sym3Transpositions_eq_filter_isSwap [DecidablePred (Equiv.Perm.IsSwap (α := Fin 3))] :
    sym3Transpositions = Finset.univ.filter Equiv.Perm.IsSwap := by
  ext g; simp [mem_sym3Transpositions_iff]

/-- There are exactly three transpositions in $\mathfrak{S}_3$. -/
@[simp, grind =] theorem card_sym3Transpositions : sym3Transpositions.card = 3 := by
  rw [sym3Transpositions_def]; decide

/-- Every element of `TauCeti.sym3Transpositions` has sign `-1`. -/
theorem sign_of_mem_sym3Transpositions {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    Equiv.Perm.sign s = -1 := Equiv.Perm.IsSwap.sign_eq ((mem_sym3Transpositions_iff s).mp hs)

/-- Every element of `TauCeti.sym3Transpositions` is an involution. -/
theorem mul_self_of_mem_sym3Transpositions {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    s * s = 1 := by
  rcases (mem_sym3Transpositions_iff s).mp hs with ⟨a, b, -, rfl⟩; exact Equiv.swap_mul_self a b

/-- Every element of `TauCeti.sym3Transpositions` equals its inverse. -/
theorem inv_of_mem_sym3Transpositions {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    s⁻¹ = s := inv_eq_of_mul_eq_one_right (mul_self_of_mem_sym3Transpositions hs)

/-- Conjugation preserves membership in `TauCeti.sym3Transpositions`. -/
theorem conj_mem_sym3Transpositions_iff (g s : Equiv.Perm (Fin 3)) :
    g * s * g⁻¹ ∈ sym3Transpositions ↔ s ∈ sym3Transpositions := by
  rw [sym3Transpositions_def]; revert g s; decide

/-- Every transposition in $\mathfrak{S}_3$ has trace `0` in `TauCeti.sym3StdRep R`. -/
theorem trace_sym3StdRep_of_mem_sym3Transpositions (R : Type*) [CommRing R]
    {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    LinearMap.trace R (Fin 2 → R) (sym3StdRep R s) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 2)), Matrix.trace_fin_two]
  rw [sym3Transpositions_def] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> simp

/-- The three transpositions sum to zero in `TauCeti.sym3StdRep R`. -/
theorem sum_sym3Transpositions_sym3StdRep (R : Type*) [CommRing R] :
    ∑ s ∈ sym3Transpositions, sym3StdRep R s = 0 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 := by decide
  rw [sym3Transpositions_def, Finset.sum_insert (by simp [hne.1, hne.2.1]),
    Finset.sum_insert (by simp [hne.2.2]), Finset.sum_singleton]
  exact LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp

end Transpositions

section Projectors

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

variable (R) in
/-- The reflection projector $P_s = \frac{1}{2}(\mathrm{id} - \rho(s))$ on $\mathrm{Fin}\ 2 \to R$
associated to $s \in \mathfrak{S}_3$ when $2$ is invertible in $R$. -/
def sym3TranspositionProj (s : Equiv.Perm (Fin 3)) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  (⅟(2 : R)) • (LinearMap.id - sym3StdRep R s)

/-- Definitional formula for `TauCeti.sym3TranspositionProj`. -/
theorem sym3TranspositionProj_def (s : Equiv.Perm (Fin 3)) :
    sym3TranspositionProj R s = (⅟(2 : R)) • (LinearMap.id - sym3StdRep R s) := (rfl)

@[simp, grind =] theorem sym3TranspositionProj_apply (s : Equiv.Perm (Fin 3)) (v : Fin 2 → R) :
    sym3TranspositionProj R s v = (⅟(2 : R)) • (v - sym3StdRep R s v) := (rfl)

omit [Invertible (2 : R)] in
private theorem sym3StdRep_mul_self {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions)
    (v : Fin 2 → R) : sym3StdRep R s (sym3StdRep R s v) = v := by
  have hmul := LinearMap.congr_fun ((sym3StdRep R).map_mul s s).symm v
  rwa [mul_self_of_mem_sym3Transpositions hs, map_one, one_apply_eq_self] at hmul

/-- For every transposition $s \in \mathfrak{S}_3$, $P_s$ is idempotent when $2 \in R^\times$. -/
theorem sym3TranspositionProj_comp_self {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    sym3TranspositionProj R s ∘ₗ sym3TranspositionProj R s = sym3TranspositionProj R s :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    simp only [LinearMap.comp_apply, sym3TranspositionProj_apply, map_smul, map_sub,
      sym3StdRep_mul_self hs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (⅟(2 : R)) * (v i - sym3StdRep R s v i) * h2

/-- Pointwise idempotence of `TauCeti.sym3TranspositionProj`. -/
theorem sym3TranspositionProj_idem {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions)
    (v : Fin 2 → R) :
    sym3TranspositionProj R s (sym3TranspositionProj R s v) = sym3TranspositionProj R s v :=
  LinearMap.congr_fun (sym3TranspositionProj_comp_self hs) v

/-- Every transposition projector $P_s$ is self-adjoint with respect to `TauCeti.sym3StdForm R`. -/
theorem sym3StdForm_sym3TranspositionProj_right {s : Equiv.Perm (Fin 3)}
    (hs : s ∈ sym3Transpositions) (v w : Fin 2 → R) :
    sym3StdForm R v (sym3TranspositionProj R s w) =
      sym3StdForm R (sym3TranspositionProj R s v) w := by
  have hself : sym3StdForm R v (sym3StdRep R s w) = sym3StdForm R (sym3StdRep R s v) w := by
    rw [← sym3StdForm_sym3StdRep s v (sym3StdRep R s w), sym3StdRep_mul_self hs]
  simp only [sym3TranspositionProj_apply, LinearMap.BilinForm.smul_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_left,
    hself]

/-- The three transposition projectors sum to $\frac{3}{2} \cdot \mathrm{id}$ when
$2 \in R^\times$. -/
theorem sum_sym3TranspositionProj :
    ∑ s ∈ sym3Transpositions, sym3TranspositionProj R s = (3 * ⅟(2 : R)) • LinearMap.id := by
  simp_rw [sym3TranspositionProj_def]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, card_sym3Transpositions,
    sum_sym3Transpositions_sym3StdRep R, sub_zero, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat,
    smul_smul, mul_comm]

/-- Conjugacy covariance: $\rho(g) \circ P_s \circ \rho(g^{-1}) = P_{g s g^{-1}}$. -/
theorem sym3StdRep_comp_sym3TranspositionProj_comp_inv (g s : Equiv.Perm (Fin 3)) :
    sym3StdRep R g ∘ₗ sym3TranspositionProj R s ∘ₗ sym3StdRep R g⁻¹ =
      sym3TranspositionProj R (g * s * g⁻¹) :=
  LinearMap.ext fun v ↦ by
    have h1 : sym3StdRep R g (sym3StdRep R g⁻¹ v) = v := by
      have hmul := LinearMap.congr_fun ((sym3StdRep R).map_mul g g⁻¹).symm v
      rwa [mul_inv_cancel, map_one, one_apply_eq_self] at hmul
    have h2 : sym3StdRep R g (sym3StdRep R s (sym3StdRep R g⁻¹ v)) =
        sym3StdRep R (g * s * g⁻¹) v :=
      (LinearMap.congr_fun ((sym3StdRep R).map_mul g s).symm (sym3StdRep R g⁻¹ v)).trans
        (LinearMap.congr_fun ((sym3StdRep R).map_mul (g * s) g⁻¹).symm v)
    simp only [LinearMap.comp_apply, sym3TranspositionProj_apply, map_smul, map_sub, h1, h2]

/-- Pointwise conjugacy covariance of `TauCeti.sym3TranspositionProj`. -/
theorem sym3TranspositionProj_conj_apply (g s : Equiv.Perm (Fin 3)) (v : Fin 2 → R) :
    sym3TranspositionProj R (g * s * g⁻¹) (sym3StdRep R g v) =
      sym3StdRep R g (sym3TranspositionProj R s v) := by
  have h := LinearMap.congr_fun (sym3StdRep_comp_sym3TranspositionProj_comp_inv (R := R) g s)
    (sym3StdRep R g v)
  have hinv : sym3StdRep R g⁻¹ (sym3StdRep R g v) = v := by
    have hmul := LinearMap.congr_fun ((sym3StdRep R).map_mul g⁻¹ g).symm v
    rwa [inv_mul_cancel, map_one, one_apply_eq_self] at hmul
  simpa only [LinearMap.comp_apply, hinv] using h.symm

end Projectors

/-! ### Symplectic Four-Space `W × W` and Reflection Forms `ω`, `ω_s` -/

section SymplecticSpace

variable {R : Type*} [CommRing R]

variable (R) in
/-- The diagonal representation of $\mathfrak{S}_3$ on $W \times W = (\mathrm{Fin}\ 2 \to R)^2$. -/
noncomputable def sym3SymplecticRep :
    Representation R (Equiv.Perm (Fin 3)) ((Fin 2 → R) × (Fin 2 → R)) :=
  (sym3StdRep R).prod (sym3StdRep R)

/-- Definitional formula for `TauCeti.sym3SymplecticRep`. -/
theorem sym3SymplecticRep_def : sym3SymplecticRep R = (sym3StdRep R).prod (sym3StdRep R) := (rfl)

@[simp, grind =] theorem sym3SymplecticRep_apply (g : Equiv.Perm (Fin 3))
    (u : (Fin 2 → R) × (Fin 2 → R)) :
    sym3SymplecticRep R g u = (sym3StdRep R g u.1, sym3StdRep R g u.2) := (rfl)

variable (R) in
/-- The $\mathfrak{S}_3$-invariant symplectic bilinear form $\omega$ on
$W \times W = (\mathrm{Fin}\ 2 \to R)^2$ defined by
$\omega((v_1, v_2), (w_1, w_2)) = \langle v_1, w_2 \rangle - \langle v_2, w_1 \rangle$. -/
def sym3SymplecticForm : LinearMap.BilinForm R ((Fin 2 → R) × (Fin 2 → R)) :=
  LinearMap.mk₂ R (fun v w ↦ sym3StdForm R v.1 w.2 - sym3StdForm R v.2 w.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.BilinForm.add_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.BilinForm.smul_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.BilinForm.add_right]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.BilinForm.smul_right]; ring)

@[simp, grind =] theorem sym3SymplecticForm_apply (v w : (Fin 2 → R) × (Fin 2 → R)) :
    sym3SymplecticForm R v w = sym3StdForm R v.1 w.2 - sym3StdForm R v.2 w.1 := (rfl)

/-- `TauCeti.sym3SymplecticForm R` is alternating over every commutative ring `R`. -/
theorem isAlt_sym3SymplecticForm : (sym3SymplecticForm R).IsAlt := fun v ↦ by
  rw [sym3SymplecticForm_apply, sym3StdForm_comm v.2 v.1, sub_self]

/-- `TauCeti.sym3SymplecticForm R` is invariant under `TauCeti.sym3SymplecticRep R`. -/
@[grind =] theorem sym3SymplecticForm_sym3SymplecticRep (g : Equiv.Perm (Fin 3))
    (v w : (Fin 2 → R) × (Fin 2 → R)) :
    sym3SymplecticForm R (sym3SymplecticRep R g v) (sym3SymplecticRep R g w) =
      sym3SymplecticForm R v w := by
  simp only [sym3SymplecticForm_apply, sym3SymplecticRep_apply, sym3StdForm_sym3StdRep]

/-- `TauCeti.sym3SymplecticForm R` is nondegenerate whenever `3` is a unit in `R`. -/
theorem nondegenerate_sym3SymplecticForm (h3 : IsUnit (3 : R)) :
    (sym3SymplecticForm R).Nondegenerate := by
  have hstd := nondegenerate_sym3StdForm h3
  have hleft : (sym3SymplecticForm R).SeparatingLeft := fun v hv ↦ Prod.ext
    (hstd.1 v.1 fun w₂ ↦ by
      simpa only [sym3SymplecticForm_apply, LinearMap.BilinForm.zero_right, sub_zero] using
        hv (0, w₂))
    (hstd.1 v.2 fun w₁ ↦ by
      simpa only [sym3SymplecticForm_apply, LinearMap.BilinForm.zero_right, zero_sub,
        neg_eq_zero] using hv (w₁, 0))
  exact ⟨hleft, fun w hw ↦ hleft w fun v ↦ by
    rw [← isAlt_sym3SymplecticForm.neg_eq v w, hw v, neg_zero]⟩

end SymplecticSpace

section ReflectionForms

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

variable (R) in
/-- The reflection bilinear form $\omega_s$ on $W \times W = (\mathrm{Fin}\ 2 \to R)^2$ associated
to $s \in \mathfrak{S}_3$ when $2 \in R^\times$, defined by
$\omega_s((v_1, v_2), (w_1, w_2)) = \langle v_1, P_s w_2 \rangle - \langle v_2, P_s w_1 \rangle$. -/
def sym3ReflectionForm (s : Equiv.Perm (Fin 3)) :
    LinearMap.BilinForm R ((Fin 2 → R) × (Fin 2 → R)) :=
  LinearMap.mk₂ R
    (fun v w ↦
      sym3StdForm R v.1 (sym3TranspositionProj R s w.2) -
        sym3StdForm R v.2 (sym3TranspositionProj R s w.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.BilinForm.add_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.BilinForm.smul_left]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul]; ring)

@[simp, grind =] theorem sym3ReflectionForm_apply (s : Equiv.Perm (Fin 3))
    (v w : (Fin 2 → R) × (Fin 2 → R)) :
    sym3ReflectionForm R s v w =
      sym3StdForm R v.1 (sym3TranspositionProj R s w.2) -
        sym3StdForm R v.2 (sym3TranspositionProj R s w.1) := (rfl)

/-- For every transposition $s \in \mathfrak{S}_3$, `sym3ReflectionForm R s` is alternating. -/
theorem isAlt_sym3ReflectionForm {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    (sym3ReflectionForm R s).IsAlt := fun v ↦ by
  rw [sym3ReflectionForm_apply, sym3StdForm_sym3TranspositionProj_right hs v.2 v.1,
    sym3StdForm_comm (sym3TranspositionProj R s v.2) v.1, sub_self]

/-- The radical (left kernel) of `sym3ReflectionForm R s` equals $\ker(\mathrm{id} - s)$ on
$W \times W$ whenever $2$ and $3$ are units in $R$. -/
theorem ker_sym3ReflectionForm (h3 : IsUnit (3 : R)) {s : Equiv.Perm (Fin 3)}
    (hs : s ∈ sym3Transpositions) :
    LinearMap.ker (sym3ReflectionForm R s) =
      LinearMap.ker (LinearMap.id - sym3SymplecticRep R s) := by
  have hstd := nondegenerate_sym3StdForm h3
  ext v
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sym3SymplecticRep_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero]
  constructor
  · intro hv
    have h1 : sym3TranspositionProj R s v.1 = 0 := hstd.1 _ fun w₂ ↦ by
      have h := hv (0, w₂)
      rwa [sym3ReflectionForm_apply, map_zero, LinearMap.BilinForm.zero_right, sub_zero,
        sym3StdForm_sym3TranspositionProj_right hs] at h
    have h2' : sym3TranspositionProj R s v.2 = 0 := hstd.1 _ fun w₁ ↦ by
      have h := hv (w₁, 0)
      rwa [sym3ReflectionForm_apply, map_zero, LinearMap.BilinForm.zero_right, zero_sub,
        neg_eq_zero, sym3StdForm_sym3TranspositionProj_right hs] at h
    have hun : ∀ x : Fin 2 → R, sym3TranspositionProj R s x = 0 → x - sym3StdRep R s x = 0 :=
      fun x hx ↦ by
        have h2x := congrArg ((2 : R) • ·) hx
        rwa [sym3TranspositionProj_apply, smul_smul, mul_invOf_self, one_smul, smul_zero] at h2x
    exact ⟨hun v.1 h1, hun v.2 h2'⟩
  · rintro ⟨h1, h2'⟩ w
    rw [sym3ReflectionForm_apply, sym3StdForm_sym3TranspositionProj_right hs v.1 w.2,
      sym3StdForm_sym3TranspositionProj_right hs v.2 w.1, sym3TranspositionProj_apply,
      sym3TranspositionProj_apply, h1, h2', smul_zero, LinearMap.BilinForm.zero_left,
      LinearMap.BilinForm.zero_left, sub_self]

/-- The orthogonal radical `(sym3ReflectionForm R s).orthogonal ⊤` equals
$\ker(\mathrm{id} - s)$ when $2$ and $3$ are units in $R$. -/
theorem orthogonal_top_sym3ReflectionForm (h3 : IsUnit (3 : R)) {s : Equiv.Perm (Fin 3)}
    (hs : s ∈ sym3Transpositions) :
    (sym3ReflectionForm R s).orthogonal ⊤ =
      LinearMap.ker (LinearMap.id - sym3SymplecticRep R s) := by
  rw [LinearMap.BilinForm.orthogonal_top_eq_ker (isAlt_sym3ReflectionForm hs).isRefl,
    ker_sym3ReflectionForm h3 hs]

/-- On any vector `w` in the image of $\mathrm{id} - s$ on $W \times W$, `sym3ReflectionForm R s`
agrees with `sym3SymplecticForm R`. -/
theorem sym3ReflectionForm_eq_sym3SymplecticForm_of_mem_range {s : Equiv.Perm (Fin 3)}
    (hs : s ∈ sym3Transpositions) (v : (Fin 2 → R) × (Fin 2 → R))
    {w : (Fin 2 → R) × (Fin 2 → R)}
    (hw : w ∈ LinearMap.range (LinearMap.id - sym3SymplecticRep R s)) :
    sym3ReflectionForm R s v w = sym3SymplecticForm R v w := by
  rcases hw with ⟨u, rfl⟩
  have hproj : ∀ x : Fin 2 → R,
      sym3TranspositionProj R s (x - sym3StdRep R s x) = x - sym3StdRep R s x := fun x ↦ by
    have hEq : x - sym3StdRep R s x = (2 : R) • sym3TranspositionProj R s x := by
      rw [sym3TranspositionProj_apply, smul_smul, mul_invOf_self, one_smul]
    rw [hEq, map_smul, sym3TranspositionProj_idem hs]
  simp only [sym3ReflectionForm_apply, sym3SymplecticForm_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sym3SymplecticRep_apply, Prod.fst_sub, Prod.snd_sub, hproj]

/-- Restricted to $\mathrm{im}(\mathrm{id} - s)$, `sym3ReflectionForm R s` coincides with
`sym3SymplecticForm R`. -/
theorem restrict_sym3ReflectionForm_range {s : Equiv.Perm (Fin 3)} (hs : s ∈ sym3Transpositions) :
    (sym3ReflectionForm R s).restrict (LinearMap.range (LinearMap.id - sym3SymplecticRep R s)) =
      (sym3SymplecticForm R).restrict
        (LinearMap.range (LinearMap.id - sym3SymplecticRep R s)) := by
  ext ⟨v, _⟩ ⟨w, hw⟩; exact sym3ReflectionForm_eq_sym3SymplecticForm_of_mem_range hs v hw

/-- Conjugacy equivariance: $\omega_{g s g^{-1}}(g u, g v) = \omega_s(u, v)$. -/
@[grind =] theorem sym3ReflectionForm_conj_sym3SymplecticRep (g s : Equiv.Perm (Fin 3))
    (u v : (Fin 2 → R) × (Fin 2 → R)) :
    sym3ReflectionForm R (g * s * g⁻¹) (sym3SymplecticRep R g u) (sym3SymplecticRep R g v) =
      sym3ReflectionForm R s u v := by
  simp only [sym3ReflectionForm_apply, sym3SymplecticRep_apply,
    sym3TranspositionProj_conj_apply, sym3StdForm_sym3StdRep]

/-- The three reflection forms sum to $\frac{3}{2} \cdot \omega$ when $2 \in R^\times$. -/
theorem sum_sym3ReflectionForm :
    ∑ s ∈ sym3Transpositions, sym3ReflectionForm R s =
      (3 * ⅟(2 : R)) • sym3SymplecticForm R := by
  refine LinearMap.BilinForm.ext fun v w ↦ ?_
  have hsum : ∀ x : Fin 2 → R,
      ∑ s ∈ sym3Transpositions, sym3TranspositionProj R s x = (3 * ⅟(2 : R)) • x := fun x ↦ by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (sum_sym3TranspositionProj (R := R)) x
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, sym3ReflectionForm_apply,
    sym3SymplecticForm_apply, Finset.sum_sub_distrib, ← map_sum, hsum,
    LinearMap.BilinForm.smul_right]; ring

end ReflectionForms

/-! ### Classification of `S₃`-Equivariant Bilinear Pairings and Witnesses -/

section Classification

variable {R : Type*} [CommRing R]

private theorem bilinForm_expand_fin_two (B : LinearMap.BilinForm R (Fin 2 → R))
    (v w : Fin 2 → R) :
    B v w =
      v 0 * w 0 * B (Pi.single 0 1) (Pi.single 0 1) +
      v 0 * w 1 * B (Pi.single 0 1) (Pi.single 1 1) +
      v 1 * w 0 * B (Pi.single 1 1) (Pi.single 0 1) +
      v 1 * w 1 * B (Pi.single 1 1) (Pi.single 1 1) := by
  have hv : v = v 0 • Pi.single 0 (1 : R) + v 1 • Pi.single 1 (1 : R) :=
    funext fun i ↦ by fin_cases i <;> simp
  have hw : w = w 0 • Pi.single 0 (1 : R) + w 1 • Pi.single 1 (1 : R) :=
    funext fun i ↦ by fin_cases i <;> simp
  conv_lhs => rw [hv, hw]
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; ring

private theorem sym3StdRep_swap_basis :
    sym3StdRep R (Equiv.swap 0 1) (Pi.single 0 1) = Pi.single 1 1 ∧
    sym3StdRep R (Equiv.swap 0 1) (Pi.single 1 1) = Pi.single 0 1 ∧
    sym3StdRep R (Equiv.swap 0 2) (Pi.single 0 1) = -(Pi.single 0 1) ∧
    sym3StdRep R (Equiv.swap 0 2) (Pi.single 1 1) = -(Pi.single 0 1) + Pi.single 1 1 := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    fin_cases i <;> simp

/-- Every $\mathfrak{S}_3$-invariant bilinear form on $\mathrm{Fin}\ 2 \to R$ over any
commutative ring $R$ is a unique scalar multiple of `TauCeti.sym3StdForm R`. -/
theorem existsUnique_eq_mul_sym3StdForm_of_invariant
    (B : LinearMap.BilinForm R (Fin 2 → R))
    (hB : ∀ g : Equiv.Perm (Fin 3), ∀ v w, B (sym3StdRep R g v) (sym3StdRep R g w) = B v w) :
    ∃! p : R, ∀ v w, B v w = p * sym3StdForm R v w := by
  obtain ⟨hs10, hs11, hs20, hs21⟩ := sym3StdRep_swap_basis (R := R)
  let e0 : Fin 2 → R := Pi.single 0 1; let e1 : Fin 2 → R := Pi.single 1 1
  have h11 : B e1 e1 = B e0 e0 := by have h := hB (Equiv.swap 0 1) e0 e0; rwa [hs10] at h
  have h10 : B e1 e0 = B e0 e1 := by have h := hB (Equiv.swap 0 1) e0 e1; rwa [hs10, hs11] at h
  have h00 : B e0 e0 = 2 * B e0 e1 := by
    have h := hB (Equiv.swap 0 2) e0 e1
    rw [hs20, hs21, LinearMap.BilinForm.neg_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.neg_right] at h; linear_combination h
  refine ⟨B e0 e1, fun v w ↦ ?_, fun p hp ↦ by simpa [e0, e1] using (hp e0 e1).symm⟩
  rw [bilinForm_expand_fin_two B v w]
  change v 0 * w 0 * B e0 e0 + v 0 * w 1 * B e0 e1 + v 1 * w 0 * B e1 e0 +
    v 1 * w 1 * B e1 e1 = B e0 e1 * sym3StdForm R v w
  rw [h11, h10, h00, sym3StdForm_apply]; ring

/-- Every $\mathfrak{S}_3$-sign-equivariant bilinear form on $\mathrm{Fin}\ 2 \to R$ is a unique
scalar multiple of `(v, w) ↦ sym3StdForm R (sym3StdJ R v) w`, whenever `3` is a unit in `R`. -/
theorem existsUnique_eq_mul_sym3StdForm_sym3StdJ_of_sign_equivariant
    (h3 : IsUnit (3 : R)) (B : LinearMap.BilinForm R (Fin 2 → R))
    (hB : ∀ g : Equiv.Perm (Fin 3), ∀ v w,
      B (sym3StdRep R g v) (sym3StdRep R g w) = ((Equiv.Perm.sign g : ℤ) : R) * B v w) :
    ∃! q : R, ∀ v w, B v w = q * sym3StdForm R (sym3StdJ R v) w := by
  obtain ⟨hs10, hs11, hs20, hs21⟩ := sym3StdRep_swap_basis (R := R)
  let e0 : Fin 2 → R := Pi.single 0 1; let e1 : Fin 2 → R := Pi.single 1 1
  have hsign : (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : R)) = -1 ∧
      (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) : R)) = -1 := by
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧
        Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
    simp [hs]
  have h11 : B e1 e1 = -B e0 e0 := by
    have h := hB (Equiv.swap 0 1) e0 e0; rwa [hs10, hsign.1, neg_one_mul] at h
  have h10 : B e1 e0 = -B e0 e1 := by
    have h := hB (Equiv.swap 0 1) e0 e1; rwa [hs10, hs11, hsign.1, neg_one_mul] at h
  have h00 : B e0 e0 = 0 := by
    have h := hB (Equiv.swap 0 2) e0 e1
    rw [hs20, hs21, hsign.2, neg_one_mul, LinearMap.BilinForm.neg_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.neg_right] at h; linear_combination h
  obtain ⟨u3, hu3⟩ := h3
  have hmul : ((u3⁻¹ : Rˣ) : R) * (3 : R) = 1 := by
    rw [← hu3, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨-((u3⁻¹ : Rˣ) : R) * B e0 e1, fun v w ↦ ?_, fun q hq ↦ ?_⟩
  · rw [bilinForm_expand_fin_two B v w]
    change v 0 * w 0 * B e0 e0 + v 0 * w 1 * B e0 e1 + v 1 * w 0 * B e1 e0 +
      v 1 * w 1 * B e1 e1 = _
    rw [h11, h10, h00, neg_zero, sym3StdForm_sym3StdJ_eq_three_mul_det]
    linear_combination (v 0 * w 1 - v 1 * w 0) * B e0 e1 * (-hmul)
  · have h := hq e0 e1
    have hval : sym3StdForm R (sym3StdJ R e0) e1 = -3 := by
      rw [sym3StdForm_sym3StdJ_eq_three_mul_det]; simp [e0, e1]
    rw [hval] at h; linear_combination ((u3⁻¹ : Rˣ) : R) * h - q * hmul

/-- When both `2` and `3` are units in `R`, `sym3StdForm R` and
`(v, w) ↦ sym3StdForm R (sym3StdJ R v) w` are linearly independent. -/
theorem eq_zero_of_mul_sym3StdForm_add_mul_sym3StdJ_eq_zero
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (p q : R)
    (h : ∀ v w : Fin 2 → R, p * sym3StdForm R v w + q * sym3StdForm R (sym3StdJ R v) w = 0) :
    p = 0 ∧ q = 0 := by
  have h00 : p * 2 = 0 := by
    simpa [sym3StdForm_apply, sym3StdForm_sym3StdJ_eq_three_mul_det] using
      h (Pi.single 0 1) (Pi.single 0 1)
  have h01 : p - 3 * q = 0 := by
    have h1 := h (Pi.single 0 1) (Pi.single 1 1)
    rw [sym3StdForm_sym3StdJ_eq_three_mul_det, sym3StdForm_apply] at h1
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1; linear_combination h1
  have hp : p = 0 := h2.mul_left_eq_zero.mp h00
  exact ⟨hp, h3.mul_right_eq_zero.mp (by linear_combination -h01 + hp)⟩

end Classification

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem sym3StdForm_and_sym3StdJ_ne_zero {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    sym3StdForm R ≠ 0 ∧ (sym3StdForm R).compLeft (sym3StdJ R) ≠ 0 := by
  refine ⟨fun h ↦ h2 ?_, fun h ↦ h3 ?_⟩
  · simpa [sym3StdForm_apply] using LinearMap.BilinForm.congr_fun h (Pi.single 0 1) (Pi.single 0 1)
  · have h0 := LinearMap.BilinForm.congr_fun h (Pi.single 0 1) (Pi.single 1 1)
    rw [LinearMap.BilinForm.compLeft_apply, sym3StdForm_sym3StdJ_eq_three_mul_det] at h0
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), LinearMap.BilinForm.zero_apply] at h0
    linear_combination -h0

/-- Over $\mathbb{Q}$, `TauCeti.sym3StdForm ℚ` and `(v, w) ↦ sym3StdForm ℚ (sym3StdJ ℚ v) w` are
nonzero and linearly independent. -/
theorem sym3StdForm_linearIndependent_rat :
    sym3StdForm ℚ ≠ 0 ∧ (sym3StdForm ℚ).compLeft (sym3StdJ ℚ) ≠ 0 ∧
      ∀ p q : ℚ,
        (∀ v w : Fin 2 → ℚ, p * sym3StdForm ℚ v w + q * sym3StdForm ℚ (sym3StdJ ℚ v) w = 0) →
          p = 0 ∧ q = 0 :=
  have ⟨h1, h2⟩ := sym3StdForm_and_sym3StdJ_ne_zero (R := ℚ) (by norm_num) (by norm_num)
  ⟨h1, h2, eq_zero_of_mul_sym3StdForm_add_mul_sym3StdJ_eq_zero
    (by norm_num : (2 : ℚ) ≠ 0).isUnit (by norm_num : (3 : ℚ) ≠ 0).isUnit⟩

/-- Over $\mathbb{C}$, `TauCeti.sym3StdForm ℂ` and `(v, w) ↦ sym3StdForm ℂ (sym3StdJ ℂ v) w` are
nonzero and linearly independent. -/
theorem sym3StdForm_linearIndependent_complex :
    sym3StdForm ℂ ≠ 0 ∧ (sym3StdForm ℂ).compLeft (sym3StdJ ℂ) ≠ 0 ∧
      ∀ p q : ℂ,
        (∀ v w : Fin 2 → ℂ, p * sym3StdForm ℂ v w + q * sym3StdForm ℂ (sym3StdJ ℂ v) w = 0) →
          p = 0 ∧ q = 0 :=
  have ⟨h1, h2⟩ := sym3StdForm_and_sym3StdJ_ne_zero (R := ℂ) (by norm_num) (by norm_num)
  ⟨h1, h2, eq_zero_of_mul_sym3StdForm_add_mul_sym3StdJ_eq_zero
    (by norm_num : (2 : ℂ) ≠ 0).isUnit (by norm_num : (3 : ℂ) ≠ 0).isUnit⟩

/-- Sharpness of `IsUnit (3 : R)`: over `ZMod 3`, `TauCeti.sym3StdForm (ZMod 3)` is degenerate. -/
theorem not_nondegenerate_sym3StdForm_zmod_three : ¬ (sym3StdForm (ZMod 3)).Nondegenerate := by
  intro hnd
  have hv : (fun _ : Fin 2 ↦ (1 : ZMod 3)) = 0 := hnd.1 _ fun w ↦ by
    simp only [sym3StdForm_apply]
    have h3 : (3 : ZMod 3) = 0 := rfl
    calc
      2 * (1 : ZMod 3) * w 0 + 1 * w 1 + 1 * w 0 + 2 * 1 * w 1
          = (3 : ZMod 3) * (w 0 + w 1) := by ring
      _ = 0 := by rw [h3, zero_mul]
  exact (by decide : (1 : ZMod 3) ≠ 0) (congrFun hv 0)

/-- Sharpness of `IsUnit (2 : R)`: over `ZMod 2`, invariant and sign-equivariant forms agree. -/
theorem sym3StdForm_eq_sym3StdForm_sym3StdJ_zmod_two (v w : Fin 2 → ZMod 2) :
    sym3StdForm (ZMod 2) (sym3StdJ (ZMod 2) v) w = sym3StdForm (ZMod 2) v w := by
  rw [sym3StdForm_sym3StdJ_eq_three_mul_det, sym3StdForm_apply]
  generalize v 0 = a; generalize v 1 = b; generalize w 0 = c; generalize w 1 = d
  revert a b c d; decide

end Witnesses

end TauCeti
