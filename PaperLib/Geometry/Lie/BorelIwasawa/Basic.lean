/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Lie.Iwasawa
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Right-Orthogonal Iwasawa Decomposition of GL(n, ℝ)

For every `n : ℕ`, multiplying the upper-unitriangular group `U_n(ℝ)`, the positive real diagonal
subgroup `D_+(n, ℝ)`, and the orthogonal group `O(n, ℝ)` defines a real smooth diffeomorphism

`U_n(ℝ) × D_+(n, ℝ) × O(n, ℝ) ≃ₘ GL(n, ℝ)`, `(u, a, k) ↦ u * a * k`,

constructed by inverting `TauCeti.iwasawaDiffeomorph ℝ n`. Every invertible matrix `g : GL(n, ℝ)`
thus factors uniquely as `g = u * a * k`, and the `(i, i)` diagonal entry `rightIwasawaDiag g i`
of the positive diagonal factor `a` is smooth on `GL(n, ℝ)`, left-invariant under `U_n(ℝ)`,
homogeneous under `D_+(n, ℝ)`, right-invariant under `O(n, ℝ)`, scales by `|c|` under right
multiplication by scalar matrices `scalarGL n c`, and equals the inverse Gram–Schmidt residual
norm `(‖gramSchmidt ℝ (cols g⁻¹) i‖)⁻¹`.

## Main definitions

* `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph`: the smooth right-orthogonal Iwasawa
  diffeomorphism `U_n × D_+ × O_n ≃ₘ GL(n, ℝ)`.
* `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiag`: the `(i, i)` entry of the positive
  diagonal factor.
* `PaperLib.Matrix.GeneralLinearGroup.scalarGL`: scalar invertible matrices `c • Iₙ` in
  `GL(n, ℝ)`.

## Main results

* `PaperLib.Matrix.GeneralLinearGroup.existsUnique_rightIwasawa`,
  `PaperLib.Matrix.GeneralLinearGroup.rightIwasawa_eq_of_mul_mul`: existence and uniqueness of
  `u * a * k`.
* `PaperLib.Matrix.GeneralLinearGroup.contMDiff_rightIwasawaDiag`,
  `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiag_mul_left_unip_diag`,
  `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiag_mul_right_orth`,
  `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiag_mul_scalar`: smoothness, Borel equivariance,
  orthogonal invariance, and scalar scaling of `rightIwasawaDiag`.
* `PaperLib.Matrix.GeneralLinearGroup.posDiagonalSubgroup_conj_upperUnitriangularGroup`: positive
  diagonal matrices normalize the upper-unitriangular subgroup.
* `PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiag_eq_gramSchmidt_norm_inv`: Gram–Schmidt
  inverse formula for `rightIwasawaDiag g i` via the columns of `g⁻¹`.

## References

* K. Iwasawa, *On Some Types of Topological Groups*, Ann. of Math. (2) **50** (1949), 507–558,
  DOI: 10.2307/1969548.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, GSM 34, AMS, 2001,
  DOI: 10.1090/gsm/034.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, Birkhäuser, 1996,
  DOI: 10.1007/978-1-4757-2453-0.
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Springer, 2000,
  DOI: 10.1007/978-3-642-56936-4.
-/

public noncomputable section

open TauCeti Matrix Matrix.GeneralLinearGroup Manifold InnerProductSpace
open scoped ContDiff Manifold Matrix.Norms.Operator

-- Use the normed scalar instance's seminormed parent consistently in native matrix models.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace PaperLib.Matrix.GeneralLinearGroup

section RightIwasawa

variable {n : ℕ}

local notation "KM" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (unitarySubgroup (GL (Fin n) ℝ)))
local notation "AM" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (TauCeti.posDiagonalSubgroup (Fin n) ℝ))
local notation "NM" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (TauCeti.upperUnitriangularGroup (Fin n) ℝ))

variable (n) in
/-- Smooth factor-reversing inversion between `(U_n × D_+ × O_n)` and `(O_n × D_+ × U_n)`. -/
private def rightToLeftReorderInvDiffeomorph :
    Diffeomorph (𝓘(ℝ, NM).prod (𝓘(ℝ, AM).prod 𝓘(ℝ, KM)))
      (𝓘(ℝ, KM).prod (𝓘(ℝ, AM).prod 𝓘(ℝ, NM)))
      (upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
        unitarySubgroup (GL (Fin n) ℝ))
      (unitarySubgroup (GL (Fin n) ℝ) × posDiagonalSubgroup (Fin n) ℝ ×
        upperUnitriangularGroup (Fin n) ℝ) ∞ where
  toFun p := (p.2.2⁻¹, p.2.1⁻¹, p.1⁻¹)
  invFun q := (q.2.2⁻¹, q.2.1⁻¹, q.1⁻¹)
  left_inv := by
    rintro ⟨u, a, k⟩
    simp
  right_inv := by
    rintro ⟨k, a, u⟩
    simp
  contMDiff_toFun :=
    (contMDiff_snd.comp contMDiff_snd).inv.prodMk
      ((contMDiff_fst.comp contMDiff_snd).inv.prodMk contMDiff_fst.inv)
  contMDiff_invFun :=
    (contMDiff_snd.comp contMDiff_snd).inv.prodMk
      ((contMDiff_fst.comp contMDiff_snd).inv.prodMk contMDiff_fst.inv)

variable (n) in
/-- Inversion on `GL (Fin n) ℝ` as a smooth diffeomorphism. -/
private def invGLDiffeomorph :
    Diffeomorph 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (GL (Fin n) ℝ) (GL (Fin n) ℝ) ∞ where
  toEquiv := Equiv.inv (GL (Fin n) ℝ)
  contMDiff_toFun := contMDiff_inv _ _
  contMDiff_invFun := contMDiff_inv _ _

variable (n) in
/-- The smooth right-orthogonal Iwasawa decomposition `U_n × D_+ × O_n ≃ₘ GL (Fin n) ℝ`,
sending `(u, a, k)` to `u * a * k`. Constructed by composing `TauCeti.iwasawaDiffeomorph ℝ n`
with inversion on `GL (Fin n) ℝ` and componentwise inversion and reversal. -/
def rightIwasawaDiffeomorph :
    Diffeomorph (𝓘(ℝ, NM).prod (𝓘(ℝ, AM).prod 𝓘(ℝ, KM)))
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
        unitarySubgroup (GL (Fin n) ℝ))
      (GL (Fin n) ℝ) ∞ :=
  (rightToLeftReorderInvDiffeomorph n).trans
    ((TauCeti.iwasawaDiffeomorph ℝ n).trans (invGLDiffeomorph n))

/-- The right-orthogonal Iwasawa diffeomorphism multiplies its three factors in `U_n * D_+ * O_n`
order. -/
@[simp, grind =]
theorem rightIwasawaDiffeomorph_apply
    (p : upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
      unitarySubgroup (GL (Fin n) ℝ)) :
    rightIwasawaDiffeomorph n p =
      (p.1 : GL (Fin n) ℝ) * (p.2.1 : GL (Fin n) ℝ) * (p.2.2 : GL (Fin n) ℝ) := by
  simp only [rightIwasawaDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    rightToLeftReorderInvDiffeomorph, invGLDiffeomorph, TauCeti.iwasawaDiffeomorph_apply]
  change (((p.2.2 : GL (Fin n) ℝ)⁻¹ * map (algebraMap ℝ ℝ) (p.2.1 : GL (Fin n) ℝ)⁻¹ *
      (p.1 : GL (Fin n) ℝ)⁻¹)⁻¹) = _
  rw [Algebra.algebraMap_self, GeneralLinearGroup.map_id, MonoidHom.id_apply]
  group

/-- Multiplying the three components of `(rightIwasawaDiffeomorph n).symm g` recovers `g`. -/
theorem rightIwasawaDiffeomorph_symm_mul {n : ℕ} (g : GL (Fin n) ℝ) :
    (((rightIwasawaDiffeomorph n).symm g).1 : GL (Fin n) ℝ) *
      (((rightIwasawaDiffeomorph n).symm g).2.1 : GL (Fin n) ℝ) *
      (((rightIwasawaDiffeomorph n).symm g).2.2 : GL (Fin n) ℝ) = g := by
  rw [← rightIwasawaDiffeomorph_apply, Diffeomorph.apply_symm_apply]

/-- Characterization of `(rightIwasawaDiffeomorph n).symm g` as the unique triple multiplying to
`g`. -/
theorem rightIwasawaDiffeomorph_symm_eq_iff {n : ℕ} (g : GL (Fin n) ℝ)
    (p : upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
      unitarySubgroup (GL (Fin n) ℝ)) :
    (rightIwasawaDiffeomorph n).symm g = p ↔
      (p.1 : GL (Fin n) ℝ) * (p.2.1 : GL (Fin n) ℝ) * (p.2.2 : GL (Fin n) ℝ) = g := by
  constructor
  · rintro rfl
    exact rightIwasawaDiffeomorph_symm_mul g
  · intro hp
    apply (rightIwasawaDiffeomorph n).toEquiv.injective
    simp only [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply,
      rightIwasawaDiffeomorph_apply, hp]

/-- **Existence and uniqueness of the right-orthogonal Iwasawa decomposition**: every `g : GL n ℝ`
factors uniquely as `u * a * k` with `u` upper unitriangular, `a` positive diagonal, and `k`
orthogonal. -/
theorem existsUnique_rightIwasawa {n : ℕ} (g : GL (Fin n) ℝ) :
    ∃! x : upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
        unitarySubgroup (GL (Fin n) ℝ),
      (x.1 : GL (Fin n) ℝ) * (x.2.1 : GL (Fin n) ℝ) * (x.2.2 : GL (Fin n) ℝ) = g := by
  simpa only [Diffeomorph.coe_toEquiv, ← rightIwasawaDiffeomorph_apply] using
    (rightIwasawaDiffeomorph n).toEquiv.bijective.existsUnique g

/-- Uniqueness of the right-orthogonal Iwasawa factorization `u * a * k` on `GL (Fin n) ℝ`. -/
theorem rightIwasawa_eq_of_mul_mul {n : ℕ} {u₁ u₂ a₁ a₂ k₁ k₂ : GL (Fin n) ℝ}
    (hu₁ : u₁ ∈ upperUnitriangularGroup (Fin n) ℝ)
    (ha₁ : a₁ ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hk₁ : k₁ ∈ unitarySubgroup (GL (Fin n) ℝ))
    (hu₂ : u₂ ∈ upperUnitriangularGroup (Fin n) ℝ)
    (ha₂ : a₂ ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hk₂ : k₂ ∈ unitarySubgroup (GL (Fin n) ℝ))
    (heq : u₁ * a₁ * k₁ = u₂ * a₂ * k₂) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ k₁ = k₂ := by
  let p₁ : upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
      unitarySubgroup (GL (Fin n) ℝ) := (⟨u₁, hu₁⟩, ⟨a₁, ha₁⟩, ⟨k₁, hk₁⟩)
  let p₂ : upperUnitriangularGroup (Fin n) ℝ × posDiagonalSubgroup (Fin n) ℝ ×
      unitarySubgroup (GL (Fin n) ℝ) := (⟨u₂, hu₂⟩, ⟨a₂, ha₂⟩, ⟨k₂, hk₂⟩)
  have h : p₁ = p₂ := (rightIwasawaDiffeomorph n).toEquiv.injective (by
    simp only [Diffeomorph.coe_toEquiv, rightIwasawaDiffeomorph_apply, p₁, p₂, heq])
  simpa only [p₁, p₂, Prod.mk.injEq, Subtype.mk.injEq] using h

end RightIwasawa

section RightIwasawaDiag

/-- The `i`-th diagonal entry of the positive diagonal factor in the right-orthogonal Iwasawa
decomposition `g = u * a * k` of `g : GL (Fin n) ℝ`. -/
def rightIwasawaDiag {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) : ℝ :=
  ((((rightIwasawaDiffeomorph n).symm g).2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i i

/-- Definitional unfolding of `rightIwasawaDiag`. -/
theorem rightIwasawaDiag_def {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    rightIwasawaDiag g i =
      ((((rightIwasawaDiffeomorph n).symm g).2.1 : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i i := by
  rfl

/-- Characterization of `rightIwasawaDiag g i` from an explicit `u * a * k = g` factorization. -/
theorem rightIwasawaDiag_eq_of_mul_mul {n : ℕ} {g u a k : GL (Fin n) ℝ}
    (hu : u ∈ upperUnitriangularGroup (Fin n) ℝ)
    (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ))
    (heq : u * a * k = g) (i : Fin n) :
    rightIwasawaDiag g i = (a : Matrix (Fin n) (Fin n) ℝ) i i := by
  rw [rightIwasawaDiag_def,
    (rightIwasawaDiffeomorph_symm_eq_iff g (⟨u, hu⟩, ⟨a, ha⟩, ⟨k, hk⟩)).mpr heq]

/-- Every diagonal entry `rightIwasawaDiag g i` is strictly positive. -/
theorem rightIwasawaDiag_pos {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    0 < rightIwasawaDiag g i :=
  TauCeti.apply_diag_pos_of_mem_posDiagonalSubgroup
    (((rightIwasawaDiffeomorph n).symm g).2.1.2) i

/-- The right-orthogonal Iwasawa diagonal entries of the identity matrix are all `1`. -/
@[simp, grind =]
theorem rightIwasawaDiag_one {n : ℕ} (i : Fin n) :
    rightIwasawaDiag (1 : GL (Fin n) ℝ) i = 1 := by
  rw [rightIwasawaDiag_eq_of_mul_mul (one_mem _) (one_mem _) (one_mem _) (by simp)]
  simp

/-- Each diagonal entry `g ↦ rightIwasawaDiag g i` is smooth on `GL (Fin n) ℝ`. -/
theorem contMDiff_rightIwasawaDiag {n : ℕ} (i : Fin n) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : GL (Fin n) ℝ ↦ rightIwasawaDiag g i) := by
  have ha := (TauCeti.Lie.posDiagonalEmbeddedLieSubgroupData (n := Fin n)).contMDiff_subtypeVal
  have hcomp : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun g : GL (Fin n) ℝ ↦
        ((((rightIwasawaDiffeomorph n).symm g).2.1 : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)) :=
    Units.contMDiff_val.comp
      (ha.comp (contMDiff_fst.comp (contMDiff_snd.comp (rightIwasawaDiffeomorph n).symm.contMDiff)))
  have hentry : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℝ) ∞
      (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap :=
    (Matrix.entryLinearMap ℝ ℝ i i).toContinuousLinearMap.contDiff.contMDiff
  exact (hentry.comp hcomp).congr fun g ↦ (rightIwasawaDiag_def g i).symm

/-- Conjugation by a positive diagonal matrix preserves the upper-unitriangular subgroup. -/
theorem posDiagonalSubgroup_conj_upperUnitriangularGroup {n : ℕ} {a u : GL (Fin n) ℝ}
    (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hu : u ∈ upperUnitriangularGroup (Fin n) ℝ) :
    a * u * a⁻¹ ∈ upperUnitriangularGroup (Fin n) ℝ := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha
  have hainv : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d⁻¹ :=
    TauCeti.coe_inv_of_coe_eq_diagonal had
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [Units.val_mul, Units.val_mul, had, hainv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hu'.isUpperTriangular hji, mul_zero, zero_mul]
  · rw [Units.val_mul, Units.val_mul, had, hainv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hu'.apply_diag i, mul_one, Pi.inv_apply, mul_inv_cancel₀ (hd i).ne']

/-- Left multiplication by `u * a` with `u ∈ U_n(ℝ)` and `a ∈ D_+(n, ℝ)` scales
`rightIwasawaDiag g i` by the `(i, i)` entry of `a`. -/
theorem rightIwasawaDiag_mul_left_unip_diag {n : ℕ} {u a : GL (Fin n) ℝ}
    (hu : u ∈ upperUnitriangularGroup (Fin n) ℝ)
    (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (g : GL (Fin n) ℝ) (i : Fin n) :
    rightIwasawaDiag (u * a * g) i =
      (a : Matrix (Fin n) (Fin n) ℝ) i i * rightIwasawaDiag g i := by
  let ug := ((rightIwasawaDiffeomorph n).symm g).1
  let ag := ((rightIwasawaDiffeomorph n).symm g).2.1
  let kg := ((rightIwasawaDiffeomorph n).symm g).2.2
  have hmul : (u * (a * (ug : GL (Fin n) ℝ) * a⁻¹)) * (a * (ag : GL (Fin n) ℝ)) *
      (kg : GL (Fin n) ℝ) = u * a * g := by
    calc
      (u * (a * (ug : GL (Fin n) ℝ) * a⁻¹)) * (a * (ag : GL (Fin n) ℝ)) *
          (kg : GL (Fin n) ℝ)
          = u * a * ((ug : GL (Fin n) ℝ) * (ag : GL (Fin n) ℝ) * (kg : GL (Fin n) ℝ)) := by
            group
      _ = u * a * g := by rw [rightIwasawaDiffeomorph_symm_mul]
  have hu_new : u * (a * (ug : GL (Fin n) ℝ) * a⁻¹) ∈ upperUnitriangularGroup (Fin n) ℝ :=
    mul_mem hu (posDiagonalSubgroup_conj_upperUnitriangularGroup ha ug.2)
  have ha_new : a * (ag : GL (Fin n) ℝ) ∈ posDiagonalSubgroup (Fin n) ℝ :=
    mul_mem ha ag.2
  rw [rightIwasawaDiag_eq_of_mul_mul hu_new ha_new kg.2 hmul i,
    rightIwasawaDiag_def g i, Units.val_mul]
  conv_lhs => rw [TauCeti.coe_eq_diagonal_of_mem_posDiagonalSubgroup ha]
  rw [Matrix.diagonal_mul]

/-- Right multiplication by an orthogonal matrix `k ∈ O(n, ℝ)` leaves `rightIwasawaDiag`
invariant. -/
theorem rightIwasawaDiag_mul_right_orth {n : ℕ} (g : GL (Fin n) ℝ) {k : GL (Fin n) ℝ}
    (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ)) (i : Fin n) :
    rightIwasawaDiag (g * k) i = rightIwasawaDiag g i := by
  let ug := ((rightIwasawaDiffeomorph n).symm g).1
  let ag := ((rightIwasawaDiffeomorph n).symm g).2.1
  let kg := ((rightIwasawaDiffeomorph n).symm g).2.2
  have hmul : (ug : GL (Fin n) ℝ) * (ag : GL (Fin n) ℝ) * ((kg : GL (Fin n) ℝ) * k) =
      g * k := by
    rw [← mul_assoc, rightIwasawaDiffeomorph_symm_mul]
  exact rightIwasawaDiag_eq_of_mul_mul ug.2 ag.2 (mul_mem kg.2 hk) hmul i

end RightIwasawaDiag

section ScalarGL

/-- The scalar invertible matrix `c • Iₙ` in `GL (Fin n) ℝ`, packaged via `TauCeti.diagGL`. -/
def scalarGL (n : ℕ) (c : ℝˣ) : GL (Fin n) ℝ :=
  TauCeti.diagGL (fun _ ↦ c)

/-- Definitional unfolding of `scalarGL`. -/
theorem scalarGL_def (n : ℕ) (c : ℝˣ) :
    scalarGL n c = TauCeti.diagGL (fun _ ↦ c) := by
  rfl

/-- The matrix underlying `scalarGL n c` is the constant diagonal matrix `c • Iₙ`. -/
@[simp, grind =]
theorem coe_scalarGL (n : ℕ) (c : ℝˣ) :
    (scalarGL n c : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ (c : ℝ)) := by
  rw [scalarGL_def, TauCeti.diagGL_coe]

/-- Multiplication of `ℝˣ` maps to multiplication of scalar matrices in `GL (Fin n) ℝ`. -/
theorem scalarGL_mul (n : ℕ) (c d : ℝˣ) :
    scalarGL n (c * d) = scalarGL n c * scalarGL n d := by
  apply Units.ext
  rw [Units.val_mul, coe_scalarGL, coe_scalarGL, coe_scalarGL, Matrix.diagonal_mul_diagonal]
  rfl

/-- The scalar matrix of `1 : ℝˣ` is the identity matrix in `GL (Fin n) ℝ`. -/
theorem scalarGL_one (n : ℕ) :
    scalarGL n 1 = 1 := by
  apply Units.ext
  simp

/-- Right multiplication by a scalar matrix `scalarGL n c` scales `rightIwasawaDiag g i` by
`|(c : ℝ)|`. -/
theorem rightIwasawaDiag_mul_scalar {n : ℕ} (g : GL (Fin n) ℝ) (c : ℝˣ) (i : Fin n) :
    rightIwasawaDiag (g * scalarGL n c) i = |(c : ℝ)| * rightIwasawaDiag g i := by
  let aUnit : ℝˣ := Units.mk0 |(c : ℝ)| (abs_ne_zero.mpr c.ne_zero)
  let sUnit : ℝˣ := Units.mk0 (if 0 < (c : ℝ) then 1 else -1) (by split_ifs <;> norm_num)
  have hc_split : scalarGL n c = scalarGL n aUnit * scalarGL n sUnit := by
    rw [← scalarGL_mul]
    congr 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, aUnit, sUnit]
    rcases lt_or_gt_of_ne c.ne_zero with hneg | hpos
    · rw [abs_of_neg hneg]
      split_ifs <;> [linarith; ring]
    · rw [abs_of_pos hpos]
      split_ifs <;> [ring; linarith]
  have ha_mem : scalarGL n aUnit ∈ posDiagonalSubgroup (Fin n) ℝ :=
    TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr fun _ ↦ abs_pos.mpr c.ne_zero
  have hs_mem : scalarGL n sUnit ∈ unitarySubgroup (GL (Fin n) ℝ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff]
    ext p q
    simp only [coe_scalarGL, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hpq
    · simp only [sUnit, Units.val_mk0]
      split_ifs <;> norm_num
    · rfl
  have ha_comm : g * scalarGL n aUnit = scalarGL n aUnit * g := by
    apply Units.ext
    ext p q
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  rw [hc_split, ← mul_assoc, rightIwasawaDiag_mul_right_orth _ hs_mem i, ha_comm]
  have h1 : scalarGL n aUnit * g = 1 * scalarGL n aUnit * g := by rw [one_mul]
  rw [h1, rightIwasawaDiag_mul_left_unip_diag (one_mem _) ha_mem g i]
  simp [aUnit]

end ScalarGL

section GramSchmidt

private def invCols {n : ℕ} (g : GL (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ((g : Matrix (Fin n) (Fin n) ℝ).col j)

private lemma invCols_independent {n : ℕ} (g : GL (Fin n) ℝ) :
    LinearIndependent ℝ (invCols g) := by
  exact (Matrix.linearIndependent_col_iff_isUnit.mpr g.isUnit).map'
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective)

private def invFrame {n : ℕ} (g : GL (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  gramSchmidtOrthonormalBasis (by simp) (invCols g)

private lemma invFrame_apply {n : ℕ} (g : GL (Fin n) ℝ) (j : Fin n) :
    invFrame g j = gramSchmidtNormed ℝ (invCols g) j :=
  gramSchmidtOrthonormalBasis_apply (by simp)
    ((gramSchmidtNormed_linearIndependent (invCols_independent g)).ne_zero j)

private def invQMatrix {n : ℕ} (g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (invFrame g)

private lemma invQMatrix_unitary {n : ℕ} (g : GL (Fin n) ℝ) :
    invQMatrix g ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary (invFrame g)

private def invQ {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  Unitary.toUnits ⟨invQMatrix g, invQMatrix_unitary g⟩

private lemma coe_invQ {n : ℕ} (g : GL (Fin n) ℝ) :
    (invQ g : Matrix (Fin n) (Fin n) ℝ) = invQMatrix g :=
  rfl

private lemma inv_coordinate_columns {n : ℕ} (g : GL (Fin n) ℝ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (invCols g) =
      (g : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [Module.Basis.toMatrix_apply, invCols, Matrix.col_apply]

private lemma coe_inv_remainder {n : ℕ} (g : GL (Fin n) ℝ) :
    (((invQ g)⁻¹ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (invFrame g).toBasis.toMatrix (invCols g) := by
  have hmul : invQMatrix g * (invFrame g).toBasis.toMatrix (invCols g) =
      (g : Matrix (Fin n) (Fin n) ℝ) := by
    simpa only [invQMatrix, OrthonormalBasis.coe_toBasis, inv_coordinate_columns] using
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix_mul_toMatrix
        (invFrame g).toBasis (invCols g)
  rw [Units.val_mul, ← hmul, ← coe_invQ]
  simp [← Matrix.mul_assoc]

private lemma inv_remainder_triangular {n : ℕ} (g : GL (Fin n) ℝ) :
    ((((invQ g)⁻¹ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).IsUpperTriangular := by
  rw [coe_inv_remainder]
  exact gramSchmidtOrthonormalBasis_inv_isUpperTriangular (by simp) (invCols g)

private lemma inv_remainder_diag {n : ℕ} (g : GL (Fin n) ℝ) (j : Fin n) :
    (((invQ g)⁻¹ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j j =
      ‖gramSchmidt ℝ (invCols g) j‖ := by
  rw [coe_inv_remainder]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, invFrame_apply, inner_gramSchmidtNormed_eq_norm,
    RCLike.ofReal_real_eq_id, id_eq]

private lemma invQ_member {n : ℕ} (g : GL (Fin n) ℝ) :
    invQ g ∈ unitarySubgroup (GL (Fin n) ℝ) := by
  apply TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr
  rw [coe_invQ]
  exact invQMatrix_unitary g

private lemma iwasawaHomeomorph_symm_diagonal_eq_gramSchmidt_norm {n : ℕ} (h : GL (Fin n) ℝ)
    (i : Fin n) :
    ((((TauCeti.iwasawaHomeomorph ℝ n).symm h).2.1 : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i i =
      ‖gramSchmidt ℝ (invCols h) i‖ := by
  have hq : (((TauCeti.iwasawaHomeomorph ℝ n).symm h).1 : GL (Fin n) ℝ) = invQ h := by
    apply (TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff h (invQ h) (invQ_member h)).mpr
    refine ⟨inv_remainder_triangular h, fun j ↦ ?_⟩
    rw [inv_remainder_diag]
    exact norm_pos_iff.mpr (gramSchmidt_ne_zero j (invCols_independent h))
  rw [TauCeti.coe_iwasawaHomeomorph_symm_diagonal h, hq]
  simp only [Matrix.diagonal_apply_eq, RCLike.re_to_real]
  exact inv_remainder_diag h i

/-- **Gram–Schmidt inverse formula for the right-orthogonal Iwasawa diagonal**: the `i`-th
positive diagonal entry of `g = u * a * k` is the reciprocal of the `i`-th Gram–Schmidt residual
norm of the columns of `g⁻¹`. -/
theorem rightIwasawaDiag_eq_gramSchmidt_norm_inv {n : ℕ} (g : GL (Fin n) ℝ) (i : Fin n) :
    rightIwasawaDiag g i =
      (‖gramSchmidt ℝ
        (fun j ↦ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
          (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).col j)) i‖)⁻¹ := by
  let q := (TauCeti.iwasawaHomeomorph ℝ n).symm g⁻¹
  have hq_mul : (q.1 : GL (Fin n) ℝ) * (q.2.1 : GL (Fin n) ℝ) * (q.2.2 : GL (Fin n) ℝ) = g⁻¹ := by
    have ha := TauCeti.iwasawaHomeomorph_apply q
    rw [Algebra.algebraMap_self, GeneralLinearGroup.map_id, MonoidHom.id_apply] at ha
    rw [← ha]
    exact (TauCeti.iwasawaHomeomorph ℝ n).apply_symm_apply g⁻¹
  have hg_mul : (q.2.2 : GL (Fin n) ℝ)⁻¹ * (q.2.1 : GL (Fin n) ℝ)⁻¹ *
      (q.1 : GL (Fin n) ℝ)⁻¹ = g := by
    calc
      (q.2.2 : GL (Fin n) ℝ)⁻¹ * (q.2.1 : GL (Fin n) ℝ)⁻¹ * (q.1 : GL (Fin n) ℝ)⁻¹
          = ((q.1 : GL (Fin n) ℝ) * (q.2.1 : GL (Fin n) ℝ) * (q.2.2 : GL (Fin n) ℝ))⁻¹ := by
            group
      _ = g := by rw [hq_mul, inv_inv]
  rw [rightIwasawaDiag_eq_of_mul_mul (inv_mem q.2.2.2) (inv_mem q.2.1.2) (inv_mem q.1.2)
    hg_mul i, TauCeti.coe_inv_of_mem_posDiagonalSubgroup q.2.1.2, Matrix.diagonal_apply_eq]
  exact congrArg Inv.inv (iwasawaHomeomorph_symm_diagonal_eq_gramSchmidt_norm g⁻¹ i)

end GramSchmidt

section Witnesses

/-- Concrete `n = 2` witness: for the non-diagonal invertible matrix `[[3, -2], [3, 0]]`, whose
right-orthogonal Iwasawa factorization is `[[1, 1], [0, 1]] * diag(2, 3) * [[0, -1], [1, 0]]`,
the diagonal entries are `2` and `3`. -/
theorem rightIwasawaDiag_nonDiag_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 3
        | 0, 1 => -2
        | 1, 0 => 3
        | 1, 1 => 0
    ∃ g : GL (Fin 2) ℝ,
      (g : Matrix (Fin 2) (Fin 2) ℝ) = M ∧
        ¬ M.IsDiag ∧
        rightIwasawaDiag g 0 = 2 ∧
        rightIwasawaDiag g 1 = 3 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3
      | 0, 1 => -2
      | 1, 0 => 3
      | 1, 1 => 0
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  let g : GL (Fin 2) ℝ := mkOfDetNeZero M hM_det
  let uMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 1
  have hu_tri : uMat.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [uMat]
    · fin_cases i <;> rfl
  let u : GL (Fin 2) ℝ := hu_tri.toGL
  let a : GL (Fin 2) ℝ := TauCeti.diagGL fun i : Fin 2 ↦
    Units.mk0 (if i = 0 then 2 else 3) (by split_ifs <;> norm_num)
  let kMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0
  have hk_det : kMat.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [kMat]
  let k : GL (Fin 2) ℝ := mkOfDetNeZero kMat hk_det
  have hu_mem : u ∈ upperUnitriangularGroup (Fin 2) ℝ :=
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hu_tri
  have ha_mem : a ∈ posDiagonalSubgroup (Fin 2) ℝ := by
    refine TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hk_mem : k ∈ unitarySubgroup (GL (Fin 2) ℝ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, kMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : u * a * k = g := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, M, u, uMat, a, k, kMat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨g, rfl, ?_, ?_, ?_⟩
  · intro hdiag
    have h10 : M 1 0 = 0 := hdiag (by decide)
    norm_num [M] at h10
  · rw [rightIwasawaDiag_eq_of_mul_mul hu_mem ha_mem hk_mem hmul 0]
    simp [a]
  · rw [rightIwasawaDiag_eq_of_mul_mul hu_mem ha_mem hk_mem hmul 1]
    simp [a]

/-- For `n = 2`, the sign matrix `diag(1, -1)` is both diagonal and orthogonal, squares to `1`,
and is neither `1` nor `-1`. This illustrates why non-positivity of the diagonal factor leaves a
larger ambiguity group `{±1}ⁿ` than `{±I}`. -/
theorem exists_diagonal_mul_orth_eq_one_ne_pos_neg_one :
    ∃ d k : GL (Fin 2) ℝ,
      d ∈ diagonalTorus ℝ 2 ∧
      k ∈ unitarySubgroup (GL (Fin 2) ℝ) ∧
      d * k = 1 ∧
      d ≠ 1 ∧ d ≠ -1 ∧
      k ≠ 1 ∧ k ≠ -1 := by
  let s : GL (Fin 2) ℝ :=
    TauCeti.diagGL fun i : Fin 2 ↦ Units.mk0 (if i = 0 then 1 else -1) (by split_ifs <;> norm_num)
  have hs_diag : s ∈ diagonalTorus ℝ 2 :=
    TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩
  have hs_orth : s ∈ unitarySubgroup (GL (Fin 2) ℝ) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.mul_apply, Fin.sum_univ_two]
  have hs_sq : s * s = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.mul_apply, Fin.sum_univ_two]
  have hs_ne_one : s ≠ 1 := by
    intro h
    have h11 := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
    norm_num [s] at h11
  have hs_ne_neg_one : s ≠ -1 := by
    intro h
    have h00 := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    norm_num [s] at h00
  exact ⟨s, s, hs_diag, hs_orth, hs_sq, hs_ne_one, hs_ne_neg_one, hs_ne_one, hs_ne_neg_one⟩

end Witnesses

end PaperLib.Matrix.GeneralLinearGroup
