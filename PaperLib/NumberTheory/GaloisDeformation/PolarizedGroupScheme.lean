module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Polarized Algebraic Group $\mathcal{G}_n$ and Local-Global Tangent Balance

Following Clozel, Harris, and Taylor (2008), Section 2.1, Lemma 2.1.1, and Lemma 2.1.4, this
module develops $\mathcal{G}_n(R) = (\mathrm{GL}_n(R) \times R^\times) \rtimes \{1, \mathfrak{j}\}$,
polarized conjugate-self-dual representations, the adjoint involution on $\mathfrak{gl}_n(K)$,
regular Fontaine-Laffaille filtrations, and Euler-Poincare tangent cancellation.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.PolarizedGroupScheme

open Module
open scoped Matrix

/-! ## Section 1: Contragredient-Similitude Involution and Semidirect Group $\mathcal{G}_n(R)$ -/
/-- Transpose of an invertible matrix in $\mathrm{GL}_n(R)$ over a commutative ring $R$. -/
def glTranspose {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin n) R where
  val := g.valᵀ
  inv := g.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
/-- Underlying matrix of `glTranspose g` is `g.valᵀ`. -/
@[scoped simp] theorem glTranspose_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : (glTranspose g).val = g.valᵀ := rfl
/-- Matrix transpose on $\mathrm{GL}_n(R)$ fixes $1$, is involutive, and reverses products. -/
theorem glTranspose_props {n : ℕ} {R : Type*} [CommRing R]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 ∧
      glTranspose (glTranspose g₁) = g₁ ∧
      glTranspose (g₁ * g₂) = glTranspose g₂ * glTranspose g₁ ∧
      glTranspose g₁⁻¹ = (glTranspose g₁)⁻¹ :=
  ⟨Units.ext Matrix.transpose_one, Units.ext (Matrix.transpose_transpose g₁.val),
    Units.ext (Matrix.transpose_mul g₁.val g₂.val), Units.ext rfl⟩
/-- Diagonal scalar matrices in $\mathrm{GL}_n(R)$ are fixed under `glTranspose`. -/
@[scoped simp] theorem glTranspose_scalar {n : ℕ} {R : Type*} [CommRing R] (a : Rˣ) :
    glTranspose (Matrix.GeneralLinearGroup.scalar (Fin n) a) =
      Matrix.GeneralLinearGroup.scalar (Fin n) a :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply])
/-- Contragredient automorphism $g \mapsto (g^t)^{-1}$ of $\mathrm{GL}_n(R)$. -/
def glContragredient (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := g.invᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one] }
  map_one' := Units.ext Matrix.transpose_one
  map_mul' g₁ g₂ := Units.ext (Matrix.transpose_mul g₂.inv g₁.inv)
/-- Underlying matrix of `glContragredient n R g` is `g.invᵀ`. -/
@[scoped simp] theorem glContragredient_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : (glContragredient n R g).val = g.invᵀ := rfl
/-- `glTranspose g` and `glContragredient n R g` are mutually inverse in $\mathrm{GL}_n(R)$. -/
theorem glTranspose_mul_contragredient {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose g * glContragredient n R g = 1 ∧ glContragredient n R g = (glTranspose g)⁻¹ :=
  ⟨mul_inv_cancel (glTranspose g), rfl⟩
/-- The contragredient homomorphism on $\mathrm{GL}_n(R)$ is involutive. -/
@[scoped simp] theorem glContragredient_involutive {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glContragredient n R (glContragredient n R g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)
/-- On diagonal scalar matrices, `glContragredient` inverts the scalar unit. -/
@[scoped simp] theorem glContragredient_scalar {n : ℕ} {R : Type*} [CommRing R] (a : Rˣ) :
    glContragredient n R (Matrix.GeneralLinearGroup.scalar (Fin n) a) =
      Matrix.GeneralLinearGroup.scalar (Fin n) a⁻¹ := by
  rw [(glTranspose_mul_contragredient _).2, glTranspose_scalar, ← map_inv]
/-- Automorphism $\theta(g, a) = (a (g^t)^{-1}, a)$ on $\mathrm{GL}_n(R) \times R^\times$. -/
def chtTheta (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) ≃*
      (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) where
  toFun p := (Matrix.GeneralLinearGroup.scalar (Fin n) p.2 * glContragredient n R p.1, p.2)
  invFun p := (Matrix.GeneralLinearGroup.scalar (Fin n) p.2 * glContragredient n R p.1, p.2)
  left_inv p := Prod.ext (by
    dsimp only
    rw [map_mul, glContragredient_scalar, glContragredient_involutive, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]) rfl
  right_inv p := Prod.ext (by
    dsimp only
    rw [map_mul, glContragredient_scalar, glContragredient_involutive, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]) rfl
  map_mul' p q := Prod.ext (by
    change Matrix.GeneralLinearGroup.scalar (Fin n) (p.2 * q.2) * glContragredient n R (p.1 * q.1) =
      Matrix.GeneralLinearGroup.scalar (Fin n) p.2 * glContragredient n R p.1 *
        (Matrix.GeneralLinearGroup.scalar (Fin n) q.2 * glContragredient n R q.1)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin n) q.2),
      Matrix.GeneralLinearGroup.scalar_commute q.2 (glContragredient n R p.1),
      mul_assoc, mul_assoc]) rfl
/-- `chtTheta` is involutive: $\theta(\theta(g, a)) = (g, a)$. -/
@[scoped simp] theorem chtTheta_involutive {n : ℕ} {R : Type*} [CommRing R]
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) : chtTheta n R (chtTheta n R p) = p :=
  (chtTheta n R).symm_apply_apply p
/-- Componentwise formula for `chtTheta n R p`. -/
theorem chtTheta_apply {n : ℕ} {R : Type*} [CommRing R]
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    (chtTheta n R p).1 =
        Matrix.GeneralLinearGroup.scalar (Fin n) p.2 * glContragredient n R p.1 ∧
      (chtTheta n R p).2 = p.2 := ⟨rfl, rfl⟩
/-- Disconnected polarized group $\mathcal{G}_n(R) = (\mathrm{GL}_n(R) \times R^\times) \rtimes
\{1, \mathfrak{j}\}$ of Clozel, Harris, and Taylor (Section 2.1). -/
structure PolarizedGroupGn (n : ℕ) (R : Type*) [CommRing R] where
  /-- Underlying $\mathrm{GL}_n(R)$ matrix factor $g$. -/
  mat : Matrix.GeneralLinearGroup (Fin n) R
  /-- Underlying similitude unit $a \in R^\times$. -/
  sim : Rˣ
  /-- Component parity $\varepsilon \in \mathrm{Bool}$ (`false` neutral, `true` non-neutral). -/
  parity : Bool
/-- Extensionality principle for `PolarizedGroupGn n R`. -/
@[scoped ext] theorem polarizedGroupGn_ext {n : ℕ} {R : Type*} [CommRing R]
    {x y : PolarizedGroupGn n R}
    (hmat : x.mat = y.mat) (hsim : x.sim = y.sim) (hpar : x.parity = y.parity) : x = y := by
  cases x
  cases y
  congr
/-- Semidirect product group instance on $\mathcal{G}_n(R)$. -/
scoped instance instGroupPolarizedGroupGn {n : ℕ} {R : Type*} [CommRing R] :
    Group (PolarizedGroupGn n R) where
  one := ⟨1, 1, false⟩
  mul x y :=
    ⟨x.mat * (if x.parity then (chtTheta n R (y.mat, y.sim)).1 else y.mat),
      x.sim * y.sim, xor x.parity y.parity⟩
  inv x :=
    ⟨if x.parity then (chtTheta n R (x.mat⁻¹, x.sim⁻¹)).1 else x.mat⁻¹, x.sim⁻¹, x.parity⟩
  mul_assoc x y z := by
    apply polarizedGroupGn_ext
    · change (x.mat * if x.parity then (chtTheta n R (y.mat, y.sim)).1 else y.mat) *
          (if xor x.parity y.parity then (chtTheta n R (z.mat, z.sim)).1 else z.mat) =
        x.mat * if x.parity then
          (chtTheta n R (y.mat * if y.parity then (chtTheta n R (z.mat, z.sim)).1 else z.mat,
            y.sim * z.sim)).1
        else y.mat * if y.parity then (chtTheta n R (z.mat, z.sim)).1 else z.mat
      cases x.parity
      · cases y.parity
        all_goals exact mul_assoc x.mat _ _
      · cases y.parity
        · have hm := congrArg Prod.fst (map_mul (chtTheta n R) (y.mat, y.sim) (z.mat, z.sim))
          exact (mul_assoc x.mat _ _).trans (congrArg (x.mat * ·) hm.symm)
        · have hm := congrArg Prod.fst
            (map_mul (chtTheta n R) (y.mat, y.sim) (chtTheta n R (z.mat, z.sim)))
          rw [chtTheta_involutive] at hm
          exact (mul_assoc x.mat _ _).trans (congrArg (x.mat * ·) hm.symm)
    · exact mul_assoc x.sim y.sim z.sim
    · exact Bool.xor_assoc x.parity y.parity z.parity
  one_mul x := polarizedGroupGn_ext (one_mul x.mat) (one_mul x.sim) (Bool.false_xor x.parity)
  mul_one x := by
    apply polarizedGroupGn_ext
    · change x.mat * (if x.parity then (chtTheta n R (1, 1)).1 else 1) = x.mat
      cases x.parity
      · exact mul_one x.mat
      · change x.mat * (chtTheta n R 1).1 = x.mat
        rw [map_one]
        exact mul_one x.mat
    · exact mul_one x.sim
    · exact Bool.xor_false x.parity
  inv_mul_cancel x := by
    apply polarizedGroupGn_ext
    · change (if x.parity then (chtTheta n R (x.mat⁻¹, x.sim⁻¹)).1 else x.mat⁻¹) *
          (if x.parity then (chtTheta n R (x.mat, x.sim)).1 else x.mat) = 1
      cases x.parity
      · exact inv_mul_cancel x.mat
      · have hm := congrArg Prod.fst (map_mul (chtTheta n R) (x.mat⁻¹, x.sim⁻¹) (x.mat, x.sim))
        rw [show (x.mat⁻¹, x.sim⁻¹) * (x.mat, x.sim) = 1 from
          Prod.ext (inv_mul_cancel x.mat) (inv_mul_cancel x.sim), map_one] at hm
        exact hm.symm
    · exact inv_mul_cancel x.sim
    · exact Bool.xor_self x.parity
/-- Matrix component of $1 \in \mathcal{G}_n(R)$ is $I_n$. -/
@[scoped simp] theorem one_mat {n : ℕ} {R : Type*} [CommRing R] :
    (1 : PolarizedGroupGn n R).mat = 1 := rfl
/-- Similitude component of $1 \in \mathcal{G}_n(R)$ is $1 \in R^\times$. -/
@[scoped simp] theorem one_sim {n : ℕ} {R : Type*} [CommRing R] :
    (1 : PolarizedGroupGn n R).sim = 1 := rfl
/-- Parity component of $1 \in \mathcal{G}_n(R)$ is `false`. -/
@[scoped simp] theorem one_parity {n : ℕ} {R : Type*} [CommRing R] :
    (1 : PolarizedGroupGn n R).parity = false := rfl
/-- Explicit semidirect matrix multiplication formula in $\mathcal{G}_n(R)$. -/
theorem mul_mat {n : ℕ} {R : Type*} [CommRing R] (x y : PolarizedGroupGn n R) :
    (x * y).mat =
      if x.parity then
        x.mat * (Matrix.GeneralLinearGroup.scalar (Fin n) y.sim * glContragredient n R y.mat)
      else x.mat * y.mat := by
  change x.mat * (if x.parity then (chtTheta n R (y.mat, y.sim)).1 else y.mat) = _
  cases x.parity
  all_goals rfl
/-- Similitude component is strictly multiplicative on $\mathcal{G}_n(R)$. -/
@[scoped simp] theorem mul_sim {n : ℕ} {R : Type*} [CommRing R] (x y : PolarizedGroupGn n R) :
    (x * y).sim = x.sim * y.sim := rfl
/-- Parity component multiplies by Boolean exclusive-or (`xor`) on $\mathcal{G}_n(R)$. -/
@[scoped simp] theorem mul_parity {n : ℕ} {R : Type*} [CommRing R] (x y : PolarizedGroupGn n R) :
    (x * y).parity = xor x.parity y.parity := rfl
/-- Explicit matrix inversion formula in $\mathcal{G}_n(R)$. -/
theorem inv_mat {n : ℕ} {R : Type*} [CommRing R] (x : PolarizedGroupGn n R) :
    x⁻¹.mat =
      if x.parity then Matrix.GeneralLinearGroup.scalar (Fin n) x.sim⁻¹ * glTranspose x.mat
      else x.mat⁻¹ := by
  change (if x.parity then (chtTheta n R (x.mat⁻¹, x.sim⁻¹)).1 else x.mat⁻¹) = _
  cases x.parity
  · rfl
  · dsimp [chtTheta]
    rw [(glTranspose_mul_contragredient x.mat⁻¹).2, (glTranspose_props x.mat 1).2.2.2, inv_inv]
/-- Similitude component of $x^{-1} \in \mathcal{G}_n(R)$ is `x.sim⁻¹`. -/
@[scoped simp] theorem inv_sim {n : ℕ} {R : Type*} [CommRing R] (x : PolarizedGroupGn n R) :
    x⁻¹.sim = x.sim⁻¹ := rfl
/-- Inversion preserves component parity in $\mathcal{G}_n(R)$. -/
@[scoped simp] theorem inv_parity {n : ℕ} {R : Type*} [CommRing R] (x : PolarizedGroupGn n R) :
    x⁻¹.parity = x.parity := rfl
/-- Canonical non-neutral involution element $\mathfrak{j} = (I_n, 1, \mathrm{true})$. -/
def gnInvolution (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupGn n R := ⟨1, 1, true⟩
/-- In $\mathcal{G}_n(R)$, the generator $\mathfrak{j}$ satisfies $\mathfrak{j}^2 = 1$. -/
@[scoped simp] theorem gnInvolution_sq (n : ℕ) (R : Type*) [CommRing R] :
    gnInvolution n R * gnInvolution n R = 1 :=
  polarizedGroupGn_ext (by simp [gnInvolution, mul_mat]) (by simp [gnInvolution]) rfl
/-- The non-neutral generator $\mathfrak{j} \in \mathcal{G}_n(R)$ equals its own inverse. -/
@[scoped simp] theorem gnInvolution_inv (n : ℕ) (R : Type*) [CommRing R] :
    (gnInvolution n R)⁻¹ = gnInvolution n R :=
  polarizedGroupGn_ext
    (by simp [gnInvolution, inv_mat, (glTranspose_props (1 : _) 1).1])
    (by simp [gnInvolution]) rfl
/-- Neutral component inclusion $\iota : \mathrm{GL}_n(R) \times R^\times \to \mathcal{G}_n(R)$. -/
def connectedInclusion (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) →* PolarizedGroupGn n R where
  toFun p := ⟨p.1, p.2, false⟩
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Explicit evaluation and injectivity of `connectedInclusion n R`. -/
theorem connectedInclusion_props {n : ℕ} {R : Type*} [CommRing R]
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    connectedInclusion n R p = ⟨p.1, p.2, false⟩ ∧
      Function.Injective (connectedInclusion n R) :=
  ⟨rfl, fun _ _ hpq ↦ Prod.ext (congrArg PolarizedGroupGn.mat hpq)
    (congrArg PolarizedGroupGn.sim hpq)⟩
/-- Conjugation $\mathfrak{j}\iota(g,a)\mathfrak{j}^{-1} = \iota(\theta(g,a))$ and coset form. -/
theorem gnInvolution_conj_and_coset {n : ℕ} {R : Type*} [CommRing R]
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) (x : PolarizedGroupGn n R) :
    gnInvolution n R * connectedInclusion n R p * (gnInvolution n R)⁻¹ =
        connectedInclusion n R (chtTheta n R p) ∧
      x = (if x.parity then connectedInclusion n R (x.mat, x.sim) * gnInvolution n R
           else connectedInclusion n R (x.mat, x.sim)) := by
  refine ⟨?_, ?_⟩
  · rw [gnInvolution_inv, (connectedInclusion_props p).1,
      (connectedInclusion_props (chtTheta n R p)).1]
    exact polarizedGroupGn_ext (by simp [gnInvolution, mul_mat, (chtTheta_apply p).1])
      (by simp [gnInvolution, (chtTheta_apply p).2]) rfl
  · cases h : x.parity
    · simp only [Bool.false_eq_true, ↓reduceIte, (connectedInclusion_props (x.mat, x.sim)).1]
      exact polarizedGroupGn_ext rfl rfl h
    · simp only [↓reduceIte, (connectedInclusion_props (x.mat, x.sim)).1]
      exact polarizedGroupGn_ext (by simp [gnInvolution, mul_mat]) (by simp [gnInvolution]) h
/-- Nonzero elements of $\mathbb{Z}/2\mathbb{Z}$ equal $1$. -/
theorem zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  have hdich : z = 0 ∨ z = 1 := match z with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  hdich.resolve_left hz
/-- Component parity projection $\pi : \mathcal{G}_n(R) \to \mathrm{Multiplicative}(C_2)$. -/
def componentProj (n : ℕ) (R : Type*) [CommRing R] :
    PolarizedGroupGn n R →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if x.parity then (1 : ZMod 2) else 0)
  map_one' := rfl
  map_mul' x y := by
    rw [mul_parity, ← ofAdd_add]
    congr 1
    cases x.parity
    · cases y.parity
      all_goals simp
    · cases y.parity
      · simp
      · decide
/-- Splitting map $s : \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \to \mathcal{G}_n(R)$. -/
def componentSection (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* PolarizedGroupGn n R where
  toFun u := if Multiplicative.toAdd u = 0 then 1 else gnInvolution n R
  map_one' := rfl
  map_mul' u v := by
    rw [toAdd_mul]
    by_cases hu : Multiplicative.toAdd u = 0
    · by_cases hv : Multiplicative.toAdd v = 0
      · simp [hu, hv]
      · simp [hu, zmod2_eq_one_of_ne_zero hv]
    · by_cases hv : Multiplicative.toAdd v = 0
      · simp [zmod2_eq_one_of_ne_zero hu, hv]
      · simp only [zmod2_eq_one_of_ne_zero hu, zmod2_eq_one_of_ne_zero hv,
          (by decide : ((1 : ZMod 2) + 1) = 0), (by decide : (1 : ZMod 2) ≠ 0),
          ↓reduceIte, gnInvolution_sq]
/-- Split exactness of $1 \to \mathrm{GL}_n(R) \times R^\times \to \mathcal{G}_n(R) \to C_2$. -/
theorem split_exact_polarizedGroupGn (n : ℕ) (R : Type*) [CommRing R] :
    (connectedInclusion n R).range = (componentProj n R).ker ∧
      Function.Surjective (componentProj n R) ∧
      (componentProj n R).comp (componentSection n R) = MonoidHom.id _ := by
  have hsec : ∀ u : Multiplicative (ZMod 2),
      componentProj n R (componentSection n R u) = u := fun u ↦ by
    apply Multiplicative.toAdd.injective
    by_cases hu0 : Multiplicative.toAdd u = 0
    · rw [Multiplicative.toAdd.injective hu0]
      rfl
    · have hu1 := zmod2_eq_one_of_ne_zero hu0
      have hsec_u : componentSection n R u = gnInvolution n R := by
        change (if Multiplicative.toAdd u = 0 then 1 else gnInvolution n R) = gnInvolution n R
        simp only [hu1, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
      rw [hsec_u, hu1]
      rfl
  refine ⟨?_, fun u ↦ ⟨componentSection n R u, hsec u⟩, MonoidHom.ext hsec⟩
  ext x
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨fun ⟨_, hp⟩ ↦ hp ▸ rfl, fun hx ↦ ?_⟩
  have hpar : x.parity = false := by
    cases hp : x.parity
    · rfl
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0)
        (by simpa [componentProj, hp] using congrArg Multiplicative.toAdd hx))
  exact ⟨(x.mat, x.sim), polarizedGroupGn_ext rfl rfl hpar.symm⟩
/-- Signed CHT multiplier $\nu : \mathcal{G}_n(R) \to R^\times$ with $\nu(\mathfrak{j}) = -1$. -/
def chtMultiplier (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupGn n R →* Rˣ where
  toFun x := if x.parity then -x.sim else x.sim
  map_one' := rfl
  map_mul' x y := by
    change (if (x * y).parity then -(x * y).sim else (x * y).sim) =
      (if x.parity then -x.sim else x.sim) * (if y.parity then -y.sim else y.sim)
    rw [mul_parity, mul_sim]
    cases x.parity
    · cases y.parity
      · rfl
      · exact (mul_neg x.sim y.sim).symm
    · cases y.parity
      · exact (neg_mul x.sim y.sim).symm
      · exact (neg_mul_neg x.sim y.sim).symm
/-- The canonical CHT multiplier evaluates to $-1 \in R^\times$ on $\mathfrak{j}$. -/
@[scoped simp] theorem chtMultiplier_gnInvolution (n : ℕ) (R : Type*) [CommRing R] :
    chtMultiplier n R (gnInvolution n R) = -1 := rfl
/-- On the neutral component, `chtMultiplier` agrees with the similitude unit. -/
@[scoped simp] theorem chtMultiplier_connected {n : ℕ} {R : Type*} [CommRing R]
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    chtMultiplier n R (connectedInclusion n R p) = p.2 := rfl

/-! ## Section 2: CHT Lemma 2.1.1 — Homomorphisms to $\mathcal{G}_n(R)$ and Polarized Pairs -/
/-- Neutral-component kernel subgroup $\Gamma^+ = \ker(\pi \circ \rho)$. -/
def neutralSubgroup {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) : Subgroup Γ := ((componentProj n R).comp ρ).ker
/-- Membership in `neutralSubgroup ρ` holds iff `(ρ γ).parity = false`. -/
@[scoped simp] theorem mem_neutralSubgroup_iff {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*}
    [CommRing R] (ρ : Γ →* PolarizedGroupGn n R) (γ : Γ) :
    γ ∈ neutralSubgroup ρ ↔ (ρ γ).parity = false := by
  simp only [neutralSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply]
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
  · cases hp : (ρ γ).parity
    · rfl
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0)
        (by simpa [componentProj, hp] using congrArg Multiplicative.toAdd h))
  · change Multiplicative.ofAdd (if (ρ γ).parity then (1 : ZMod 2) else 0) = 1
    rw [hp]
    rfl
/-- Restricted $\mathrm{GL}_n(R)$-representation $r : \Gamma^+ \to \mathrm{GL}_n(R)$. -/
def restrictedRep {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) :
    neutralSubgroup ρ →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun h := (ρ h.1).mat
  map_one' := by
    change (ρ 1).mat = 1
    rw [map_one, one_mat]
  map_mul' h₁ h₂ := by
    change (ρ (h₁.1 * h₂.1)).mat = (ρ h₁.1).mat * (ρ h₂.1).mat
    rw [map_mul, mul_mat, (mem_neutralSubgroup_iff ρ h₁.1).mp h₁.2]
    rfl
/-- Evaluation of `restrictedRep ρ` on `neutralSubgroup ρ`. -/
@[scoped simp] theorem restrictedRep_apply {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) (h : neutralSubgroup ρ) :
    restrictedRep ρ h = (ρ h.1).mat := rfl
/-- Multiplier character $\mu = \nu \circ \rho : \Gamma \to R^\times$ induced by $\rho$. -/
def inducedMultiplier {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) : Γ →* Rˣ := (chtMultiplier n R).comp ρ
/-- On `neutralSubgroup ρ`, `inducedMultiplier ρ` agrees with `(ρ γ).sim`. -/
@[scoped simp] theorem inducedMultiplier_of_neutral {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*}
    [CommRing R] (ρ : Γ →* PolarizedGroupGn n R) {γ : Γ} (hγ : γ ∈ neutralSubgroup ρ) :
    inducedMultiplier ρ γ = (ρ γ).sim := by
  dsimp [inducedMultiplier, chtMultiplier]
  rw [(mem_neutralSubgroup_iff ρ γ).mp hγ]
  rfl
/-- Conjugation of `neutralSubgroup ρ` by any $c \in \Gamma$ lands inside `neutralSubgroup ρ`. -/
theorem conj_mem_neutralSubgroup {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) (c : Γ) {h : Γ} (hh : h ∈ neutralSubgroup ρ) :
    c * h * c⁻¹ ∈ neutralSubgroup ρ := by
  rw [neutralSubgroup, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    MonoidHom.mem_ker.mp hh, mul_one, mul_inv_cancel]
/-- CHT Lemma 2.1.1 (intertwining): $r(c_0 h c_0^{-1}) = \Phi \mu(h)(r(h)^t)^{-1}\Phi^{-1}$. -/
theorem cht_lemma_2_1_1_intertwining {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) {c₀ : Γ} (hc₀ : (ρ c₀).parity = true)
    (h : neutralSubgroup ρ) :
    restrictedRep ρ ⟨c₀ * h.1 * c₀⁻¹, conj_mem_neutralSubgroup ρ c₀ h.2⟩ =
      (ρ c₀).mat * Matrix.GeneralLinearGroup.scalar (Fin n) (inducedMultiplier ρ h.1) *
        glContragredient n R (restrictedRep ρ h) * ((ρ c₀).mat)⁻¹ := by
  have hprodpar : (ρ c₀ * ρ h.1).parity = true := by
    rw [mul_parity, hc₀, (mem_neutralSubgroup_iff ρ h.1).mp h.2]
    rfl
  change (ρ (c₀ * h.1 * c₀⁻¹)).mat = _
  rw [map_mul, map_mul, map_inv, mul_mat (ρ c₀ * ρ h.1) (ρ c₀)⁻¹, hprodpar,
    mul_mat (ρ c₀) (ρ h.1), hc₀, inv_sim, inv_mat, hc₀]
  simp only [↓reduceIte]
  rw [map_mul (glContragredient n R), glContragredient_scalar, inv_inv,
    (glTranspose_mul_contragredient (glTranspose (ρ c₀).mat)).2,
    (glTranspose_props (ρ c₀).mat 1).2.1, inducedMultiplier_of_neutral ρ h.2, restrictedRep_apply]
  have hcomm : Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim⁻¹ *
      Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim⁻¹), hcomm, one_mul]
  simp only [mul_assoc]
/-- CHT Lemma 2.1.1 (polarization symmetry): $\mu(c_0)^2 = 1$ and $\Phi^t = -\mu(c_0)\Phi$. -/
theorem cht_lemma_2_1_1_polarization {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ : Γ →* PolarizedGroupGn n R) {c₀ : Γ} (hc₀_sq : c₀ * c₀ = 1)
    (hc₀_par : (ρ c₀).parity = true) :
    inducedMultiplier ρ c₀ * inducedMultiplier ρ c₀ = 1 ∧
      glTranspose (ρ c₀).mat =
        Matrix.GeneralLinearGroup.scalar (Fin n) (-inducedMultiplier ρ c₀) * (ρ c₀).mat ∧
      (inducedMultiplier ρ c₀ = -1 → ((ρ c₀).mat).val.IsSymm) ∧
      (inducedMultiplier ρ c₀ = 1 → ((ρ c₀).mat).valᵀ = -((ρ c₀).mat).val) := by
  have hsq : ρ c₀ * ρ c₀ = 1 := by rw [← map_mul, hc₀_sq, map_one]
  have hmu_eq : inducedMultiplier ρ c₀ = -(ρ c₀).sim := by
    dsimp [inducedMultiplier, chtMultiplier]
    rw [hc₀_par]
    rfl
  have hmu_sq : inducedMultiplier ρ c₀ * inducedMultiplier ρ c₀ = 1 := by
    rw [hmu_eq, neg_mul_neg]
    simpa using congrArg PolarizedGroupGn.sim hsq
  have hmat_sq : (ρ c₀).mat * (Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim *
      glContragredient n R (ρ c₀).mat) = 1 := by
    have h := congrArg PolarizedGroupGn.mat hsq
    rw [mul_mat, hc₀_par, one_mat] at h
    simpa using h
  have htrans : glTranspose (ρ c₀).mat =
      Matrix.GeneralLinearGroup.scalar (Fin n) (-inducedMultiplier ρ c₀) * (ρ c₀).mat := by
    rw [hmu_eq, neg_neg]
    have hinv : Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim *
        (glTranspose (ρ c₀).mat)⁻¹ = ((ρ c₀).mat)⁻¹ := mul_eq_one_iff_eq_inv'.mp hmat_sq
    have h1 := eq_mul_of_mul_inv_eq hinv
    calc
      glTranspose (ρ c₀).mat = (ρ c₀).mat * (((ρ c₀).mat)⁻¹ * glTranspose (ρ c₀).mat) := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = Matrix.GeneralLinearGroup.scalar (Fin n) (ρ c₀).sim * (ρ c₀).mat := by
        rw [← h1, Matrix.GeneralLinearGroup.scalar_commute]
  refine ⟨hmu_sq, htrans, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have htr_one : glTranspose (ρ c₀).mat = (ρ c₀).mat := by
      rw [htrans, hodd, neg_neg, map_one, one_mul]
    exact congrArg Units.val htr_one
  · have htr_neg : glTranspose (ρ c₀).mat =
        Matrix.GeneralLinearGroup.scalar (Fin n) (-1) * (ρ c₀).mat := by rw [htrans, heven]
    have hval := congrArg Units.val htr_neg
    ext i j
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using congrFun (congrFun hval i) j
/-- Skew-symmetric invertible $\Phi^t = -\Phi$ in characteristic zero forces even $n$. -/
theorem even_rank_of_skew_polarization {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.valᵀ = -Φ.val) : Even n := by
  by_contra hodd
  have hdet_eq : Φ.val.det = -Φ.val.det := by
    calc
      Φ.val.det = Φ.valᵀ.det := (Matrix.det_transpose Φ.val).symm
      _ = (-1 : K) ^ Fintype.card (Fin n) * Φ.val.det := by rw [hΦ, Matrix.det_neg]
      _ = -Φ.val.det := by
        rw [Fintype.card_fin, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)]
        ring
  exact (mul_eq_zero.mp (by linear_combination hdet_eq : (2 : K) * Φ.val.det = 0)).elim
    two_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero Φ)
/-- Involutive conjugation preserves the kernel of any $\mathbb{Z}/2\mathbb{Z}$ parity character. -/
theorem conj_self_mem_ker_zmod2 {Γ : Type*} [Group Γ]
    (ε : Γ →* Multiplicative (ZMod 2)) {c₀ : Γ} (hc₀_sq : c₀ * c₀ = 1)
    {h : Γ} (hh : h ∈ ε.ker) : c₀ * h * c₀ ∈ ε.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp hh, mul_one, ← map_mul, hc₀_sq,
    map_one]
/-- Product of two odd-parity elements lies in the parity-zero kernel. -/
theorem mul_odd_mem_ker_zmod2 {Γ : Type*} [Group Γ]
    (ε : Γ →* Multiplicative (ZMod 2)) {c₀ : Γ} (hc₀ : Multiplicative.toAdd (ε c₀) = 1)
    {γ : Γ} (hγ : Multiplicative.toAdd (ε γ) = 1) : γ * c₀ ∈ ε.ker := by
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [map_mul, toAdd_mul, hγ, hc₀]
  decide
/-- Converse construction for CHT Lemma 2.1.1 building $\rho : \Gamma \to \mathcal{G}_n(R)$. -/
def polarizedHomOfCsd {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ε : Γ →* Multiplicative (ZMod 2)) (c₀ : Γ) (hc₀_sq : c₀ * c₀ = 1)
    (hc₀_par : Multiplicative.toAdd (ε c₀) = 1)
    (r : ε.ker →* Matrix.GeneralLinearGroup (Fin n) R) (μ : Γ →* Rˣ)
    (Φ : Matrix.GeneralLinearGroup (Fin n) R)
    (hΦ : glTranspose Φ = Matrix.GeneralLinearGroup.scalar (Fin n) (-μ c₀) * Φ)
    (hcsd : ∀ h : ε.ker, r ⟨c₀ * h.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h.2⟩ * Φ =
      Φ * Matrix.GeneralLinearGroup.scalar (Fin n) (μ h.1) * glContragredient n R (r h)) :
    Γ →* PolarizedGroupGn n R where
  toFun γ :=
    if h0 : Multiplicative.toAdd (ε γ) = 0 then
      ⟨r ⟨γ, MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective h0)⟩, μ γ, false⟩
    else
      ⟨r ⟨γ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par (zmod2_eq_one_of_ne_zero h0)⟩ * Φ, -μ γ, true⟩
  map_one' := by
    have h1 : Multiplicative.toAdd (ε 1) = 0 := by rw [map_one, toAdd_one]
    simp only [h1, ↓reduceDIte]
    exact polarizedGroupGn_ext (map_one r) (map_one μ) rfl
  map_mul' γ₁ γ₂ := by
    by_cases ha : Multiplicative.toAdd (ε γ₁) = 0
    · by_cases hb : Multiplicative.toAdd (ε γ₂) = 0
      · have hab : Multiplicative.toAdd (ε (γ₁ * γ₂)) = 0 := by
          rw [map_mul, toAdd_mul, ha, hb, add_zero]
        simp only [ha, hb, hab, ↓reduceDIte]
        exact polarizedGroupGn_ext (map_mul r ⟨γ₁, _⟩ ⟨γ₂, _⟩) (map_mul μ γ₁ γ₂) rfl
      · have hb1 := zmod2_eq_one_of_ne_zero hb
        have hab1 : Multiplicative.toAdd (ε (γ₁ * γ₂)) ≠ 0 := by
          rw [map_mul, toAdd_mul, ha, hb1, zero_add]
          exact one_ne_zero
        simp only [ha, hb, hab1, ↓reduceDIte]
        refine polarizedGroupGn_ext ?_ (by rw [mul_sim, map_mul μ, mul_neg]) rfl
        rw [mul_mat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : (⟨γ₁ * γ₂ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par
            (zmod2_eq_one_of_ne_zero hab1)⟩ : ε.ker) =
            ⟨γ₁, MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective ha)⟩ *
              ⟨γ₂ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par hb1⟩ := Subtype.ext (mul_assoc γ₁ γ₂ c₀)
        rw [hsub, map_mul r, mul_assoc]
    · have ha1 := zmod2_eq_one_of_ne_zero ha
      by_cases hb : Multiplicative.toAdd (ε γ₂) = 0
      · have hab1 : Multiplicative.toAdd (ε (γ₁ * γ₂)) ≠ 0 := by
          rw [map_mul, toAdd_mul, ha1, hb, add_zero]
          exact one_ne_zero
        simp only [ha, hb, hab1, ↓reduceDIte]
        refine polarizedGroupGn_ext ?_ (by rw [mul_sim, map_mul μ, neg_mul]) rfl
        rw [mul_mat]
        simp only [↓reduceIte]
        set h₁_ker : ε.ker := ⟨γ₁ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par ha1⟩
        set h₂_ker : ε.ker := ⟨γ₂, MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective hb)⟩
        have hsub : (⟨γ₁ * γ₂ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par
            (zmod2_eq_one_of_ne_zero hab1)⟩ : ε.ker) =
            h₁_ker * ⟨c₀ * h₂_ker.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h₂_ker.2⟩ :=
          Subtype.ext (by
            dsimp [h₁_ker, h₂_ker]
            calc
              γ₁ * γ₂ * c₀ = γ₁ * (c₀ * c₀) * γ₂ * c₀ := by rw [hc₀_sq, mul_one]
              _ = (γ₁ * c₀) * (c₀ * γ₂ * c₀) := by simp only [mul_assoc])
        rw [hsub, map_mul r, mul_assoc, hcsd h₂_ker, mul_assoc, ← mul_assoc (r h₁_ker)]
      · have hb1 := zmod2_eq_one_of_ne_zero hb
        have hab0 : Multiplicative.toAdd (ε (γ₁ * γ₂)) = 0 := by
          rw [map_mul, toAdd_mul, ha1, hb1]
          decide
        simp only [ha, hb, hab0, ↓reduceDIte]
        refine polarizedGroupGn_ext ?_ (by rw [mul_sim, neg_mul_neg, map_mul μ]) rfl
        rw [mul_mat]
        simp only [↓reduceIte]
        set h₁_ker : ε.ker := ⟨γ₁ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par ha1⟩
        set h₂_ker : ε.ker := ⟨γ₂ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par hb1⟩
        have hsub : (⟨γ₁ * γ₂, MonoidHom.mem_ker.mpr
            (Multiplicative.toAdd.injective hab0)⟩ : ε.ker) =
            h₁_ker * ⟨c₀ * h₂_ker.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h₂_ker.2⟩ :=
          Subtype.ext (by
            dsimp [h₁_ker, h₂_ker]
            calc
              γ₁ * γ₂ = γ₁ * (c₀ * c₀) * γ₂ * (c₀ * c₀) := by rw [hc₀_sq, mul_one, mul_one]
              _ = (γ₁ * c₀) * (c₀ * (γ₂ * c₀) * c₀) := by simp only [mul_assoc])
        have hΦ_inv : Φ * (Matrix.GeneralLinearGroup.scalar (Fin n) (-μ c₀) *
            glContragredient n R Φ) = 1 := by
          rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute (-μ c₀) Φ, ← hΦ]
          exact (glTranspose_mul_contragredient Φ).1
        have hγ₂_split : -μ γ₂ = μ h₂_ker.1 * (-μ c₀) := by
          have hγ₂_eq : γ₂ = h₂_ker.1 * c₀ := by
            dsimp [h₂_ker]
            rw [mul_assoc, hc₀_sq, mul_one]
          conv_lhs => rw [hγ₂_eq, map_mul, ← mul_neg]
        have hsc_comm :=
          Matrix.GeneralLinearGroup.scalar_commute (-μ c₀) (glContragredient n R (r h₂_ker))
        rw [hsub, map_mul r, map_mul (glContragredient n R), hγ₂_split,
          map_mul (Matrix.GeneralLinearGroup.scalar (Fin n))]
        calc
          r h₁_ker * r ⟨c₀ * h₂_ker.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h₂_ker.2⟩ =
              r h₁_ker * (r ⟨c₀ * h₂_ker.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h₂_ker.2⟩ *
                Φ) * (Matrix.GeneralLinearGroup.scalar (Fin n) (-μ c₀) *
                glContragredient n R Φ) := by
            rw [mul_assoc (r h₁_ker), mul_assoc (r ⟨_, _⟩), hΦ_inv, mul_one]
          _ = r h₁_ker * Φ * ((Matrix.GeneralLinearGroup.scalar (Fin n) (μ h₂_ker.1) *
                Matrix.GeneralLinearGroup.scalar (Fin n) (-μ c₀)) *
                (glContragredient n R (r h₂_ker) * glContragredient n R Φ)) := by
            rw [hcsd h₂_ker]
            simp only [mul_assoc]
            congr 3
            rw [← mul_assoc (glContragredient n R (r h₂_ker)), ← hsc_comm, mul_assoc]
/-- CHT Lemma 2.1.1 converse: `polarizedHomOfCsd` recovers $\varepsilon$, $\mu$, $r$, and $\Phi$. -/
theorem cht_lemma_2_1_1_converse {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ε : Γ →* Multiplicative (ZMod 2)) (c₀ : Γ) (hc₀_sq : c₀ * c₀ = 1)
    (hc₀_par : Multiplicative.toAdd (ε c₀) = 1)
    (r : ε.ker →* Matrix.GeneralLinearGroup (Fin n) R) (μ : Γ →* Rˣ)
    (Φ : Matrix.GeneralLinearGroup (Fin n) R)
    (hΦ : glTranspose Φ = Matrix.GeneralLinearGroup.scalar (Fin n) (-μ c₀) * Φ)
    (hcsd : ∀ h : ε.ker, r ⟨c₀ * h.1 * c₀, conj_self_mem_ker_zmod2 ε hc₀_sq h.2⟩ * Φ =
      Φ * Matrix.GeneralLinearGroup.scalar (Fin n) (μ h.1) * glContragredient n R (r h)) :
    (componentProj n R).comp (polarizedHomOfCsd ε c₀ hc₀_sq hc₀_par r μ Φ hΦ hcsd) = ε ∧
      inducedMultiplier (polarizedHomOfCsd ε c₀ hc₀_sq hc₀_par r μ Φ hΦ hcsd) = μ ∧
      polarizedHomOfCsd ε c₀ hc₀_sq hc₀_par r μ Φ hΦ hcsd c₀ = ⟨Φ, -μ c₀, true⟩ ∧
      (∀ h : ε.ker, polarizedHomOfCsd ε c₀ hc₀_sq hc₀_par r μ Φ hΦ hcsd h.1 =
        connectedInclusion n R (r h, μ h.1)) := by
  set ρ := polarizedHomOfCsd ε c₀ hc₀_sq hc₀_par r μ Φ hΦ hcsd
  refine ⟨MonoidHom.ext fun γ ↦ Multiplicative.toAdd.injective ?_, MonoidHom.ext fun γ ↦ ?_,
    ?_, fun h ↦ ?_⟩
  · change Multiplicative.toAdd (componentProj n R (ρ γ)) = Multiplicative.toAdd (ε γ)
    by_cases h0 : Multiplicative.toAdd (ε γ) = 0
    · simp only [ρ, polarizedHomOfCsd, componentProj, MonoidHom.coe_mk, OneHom.coe_mk, h0,
        ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, toAdd_ofAdd]
    · simp only [ρ, polarizedHomOfCsd, componentProj, MonoidHom.coe_mk, OneHom.coe_mk, h0,
        ↓reduceDIte, ↓reduceIte, toAdd_ofAdd]
      exact (zmod2_eq_one_of_ne_zero h0).symm
  · change chtMultiplier n R (ρ γ) = μ γ
    by_cases h0 : Multiplicative.toAdd (ε γ) = 0
    · simp only [ρ, polarizedHomOfCsd, chtMultiplier, MonoidHom.coe_mk, OneHom.coe_mk, h0,
        ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · simp only [ρ, polarizedHomOfCsd, chtMultiplier, MonoidHom.coe_mk, OneHom.coe_mk, h0,
        ↓reduceDIte, ↓reduceIte, neg_neg]
  · have hc₀_ne : Multiplicative.toAdd (ε c₀) ≠ 0 := by
      rw [hc₀_par]
      decide
    dsimp [ρ, polarizedHomOfCsd]
    simp only [hc₀_ne, ↓reduceDIte]
    refine polarizedGroupGn_ext ?_ rfl rfl
    rw [show (⟨c₀ * c₀, mul_odd_mem_ker_zmod2 ε hc₀_par (zmod2_eq_one_of_ne_zero hc₀_ne)⟩ :
      ε.ker) = 1 from Subtype.ext hc₀_sq, map_one r, one_mul]
  · have hh0 : Multiplicative.toAdd (ε h.1) = 0 := by rw [MonoidHom.mem_ker.mp h.2, toAdd_one]
    dsimp [ρ, polarizedHomOfCsd]
    simp only [hh0, ↓reduceDIte]
    rfl
/-- CHT Lemma 2.1.1 (uniqueness): $\rho$ is uniquely determined by $(r, \mu, \Phi)$. -/
theorem cht_lemma_2_1_1_uniqueness {Γ : Type*} [Group Γ] {n : ℕ} {R : Type*} [CommRing R]
    (ρ₁ ρ₂ : Γ →* PolarizedGroupGn n R) {c₀ : Γ} (hc₁ : (ρ₁ c₀).parity = true)
    (hpar : ∀ γ : Γ, (ρ₁ γ).parity = (ρ₂ γ).parity)
    (hrep : ∀ γ : Γ, (ρ₁ γ).parity = false → (ρ₁ γ).mat = (ρ₂ γ).mat)
    (hmu : inducedMultiplier ρ₁ = inducedMultiplier ρ₂)
    (hΦ : (ρ₁ c₀).mat = (ρ₂ c₀).mat) : ρ₁ = ρ₂ := by
  apply MonoidHom.ext
  intro γ
  have hsim_eq : (ρ₁ γ).sim = (ρ₂ γ).sim := by
    have hm := DFunLike.congr_fun hmu γ
    dsimp [inducedMultiplier, chtMultiplier] at hm
    rw [← hpar γ] at hm
    cases hp : (ρ₁ γ).parity
    · rw [hp] at hm
      exact hm
    · rw [hp] at hm
      exact neg_inj.mp hm
  cases hγ : (ρ₁ γ).parity
  · exact polarizedGroupGn_ext (hrep γ hγ) hsim_eq (by rw [← hpar γ])
  · have hker₁ : (ρ₁ (γ * c₀⁻¹)).parity = false := by
      rw [map_mul, map_inv, mul_parity, inv_parity, hγ, hc₁]
      rfl
    have hker₂ : (ρ₂ (γ * c₀⁻¹)).parity = false := by rw [← hpar (γ * c₀⁻¹), hker₁]
    have hmat₁ : (ρ₁ γ).mat = (ρ₁ (γ * c₀⁻¹)).mat * (ρ₁ c₀).mat := by
      conv_lhs => rw [← inv_mul_cancel_right γ c₀, map_mul, mul_mat, hker₁]
      rfl
    have hmat₂ : (ρ₂ γ).mat = (ρ₂ (γ * c₀⁻¹)).mat * (ρ₂ c₀).mat := by
      conv_lhs => rw [← inv_mul_cancel_right γ c₀, map_mul, mul_mat, hker₂]
      rfl
    exact polarizedGroupGn_ext (by rw [hmat₁, hmat₂, hrep (γ * c₀⁻¹) hker₁, hΦ])
      hsim_eq (by rw [← hpar γ])

/-! ## Section 3: Polarized Adjoint Lie Algebra $\mathrm{ad}(\rho)$ and Skew-Symmetric Invariants -/
/-- Commutator Lie bracket $[X, Y] = X Y - Y X$ on $M_n(R)$. -/
def matLieBracket {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := X * Y - Y * X
/-- Unfolding formula `[X, Y] = X * Y - Y * X` for `matLieBracket`. -/
@[scoped simp] theorem matLieBracket_apply {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) : matLieBracket X Y = X * Y - Y * X := rfl
/-- Canonical CHT adjoint involution $X \mapsto -X^t$ on $\mathfrak{gl}_n(R)$. -/
def chtAdjointInvolution {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := -Xᵀ
/-- `chtAdjointInvolution` is an involution on $M_n(R)$. -/
@[scoped simp] theorem chtAdjointInvolution_involutive {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : chtAdjointInvolution (chtAdjointInvolution X) = X := by
  simp [chtAdjointInvolution]
/-- `chtAdjointInvolution` preserves `matLieBracket`. -/
theorem chtAdjointInvolution_lieBracket {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) :
    chtAdjointInvolution (matLieBracket X Y) =
      matLieBracket (chtAdjointInvolution X) (chtAdjointInvolution Y) := by
  simp only [chtAdjointInvolution, matLieBracket, Matrix.transpose_sub, Matrix.transpose_mul,
    neg_mul_neg, neg_sub]
/-- $R$-linear map bundling `chtAdjointInvolution` on $M_n(R)$. -/
def chtAdjointMap (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := chtAdjointInvolution
  map_add' X Y := by
    simp only [chtAdjointInvolution, Matrix.transpose_add]
    abel
  map_smul' _ _ := by simp [chtAdjointInvolution]
/-- Evaluation of `chtAdjointMap` as `chtAdjointInvolution`. -/
@[scoped simp] theorem chtAdjointMap_apply {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : chtAdjointMap n R X = chtAdjointInvolution X := rfl
/-- Twisted CHT adjoint action $X \mapsto - \Phi X^t \Phi^{-1}$ on $\mathfrak{gl}_n(R)$. -/
def twistedAdjointAction {n : ℕ} {R : Type*} [CommRing R]
    (Φ : Matrix.GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := -(Φ.val * Xᵀ * Φ.inv)
/-- At $\Phi = 1$, `twistedAdjointAction` specializes to `chtAdjointInvolution`. -/
@[scoped simp] theorem twistedAdjointAction_one {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : twistedAdjointAction 1 X = chtAdjointInvolution X := by
  simp [twistedAdjointAction, chtAdjointInvolution]
/-- `twistedAdjointAction Φ` preserves `matLieBracket`. -/
theorem twistedAdjointAction_lieBracket {n : ℕ} {R : Type*} [CommRing R]
    (Φ : Matrix.GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    twistedAdjointAction Φ (matLieBracket X Y) =
      matLieBracket (twistedAdjointAction Φ X) (twistedAdjointAction Φ Y) := by
  have hcancel : ∀ A B : Matrix (Fin n) (Fin n) R,
      Φ.val * A * Φ.inv * (Φ.val * B * Φ.inv) = Φ.val * (A * B) * Φ.inv := fun A B ↦ by
    calc
      Φ.val * A * Φ.inv * (Φ.val * B * Φ.inv) =
          Φ.val * A * (Φ.inv * Φ.val) * B * Φ.inv := by simp only [Matrix.mul_assoc]
      _ = Φ.val * (A * B) * Φ.inv := by
        rw [Φ.inv_val, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  simp only [twistedAdjointAction, matLieBracket, Matrix.transpose_sub, Matrix.transpose_mul,
    neg_mul_neg, hcancel, Matrix.mul_sub, Matrix.sub_mul, neg_sub]
/-- Whenever $\Phi^t = \eta \Phi$ with $\eta^2 = 1$, `twistedAdjointAction Φ` is an involution. -/
theorem twistedAdjointAction_involutive {n : ℕ} {R : Type*} [CommRing R]
    (Φ : Matrix.GeneralLinearGroup (Fin n) R) (η : Rˣ) (hη : η * η = 1)
    (hΦ : glTranspose Φ = Matrix.GeneralLinearGroup.scalar (Fin n) η * Φ)
    (X : Matrix (Fin n) (Fin n) R) :
    twistedAdjointAction Φ (twistedAdjointAction Φ X) = X := by
  have hΦ_val : Φ.valᵀ = η.val • Φ.val := by
    have h := congrArg Units.val hΦ
    ext i j
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using congrFun (congrFun h i) j
  have hΦ_inv : Φ.invᵀ = η.val • Φ.inv := by
    have hcontra : glContragredient n R Φ = Matrix.GeneralLinearGroup.scalar (Fin n) η⁻¹ * Φ⁻¹ := by
      rw [(glTranspose_mul_contragredient Φ).2, hΦ, mul_inv_rev, ← map_inv,
        Matrix.GeneralLinearGroup.scalar_commute]
    rw [inv_eq_of_mul_eq_one_right hη] at hcontra
    have h := congrArg Units.val hcontra
    ext i j
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using congrFun (congrFun h i) j
  have hη_cancel : η.val * η.val = (1 : R) := congrArg Units.val hη
  simp only [twistedAdjointAction, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, hΦ_val, hΦ_inv, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hη_cancel, one_smul]
  calc
    Φ.val * (Φ.inv * (X * Φ.val)) * Φ.inv =
        (Φ.val * Φ.inv) * X * (Φ.val * Φ.inv) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [Φ.val_inv, Matrix.one_mul, Matrix.mul_one]
/-- Skew-symmetric $+1$-eigenspace $(\mathfrak{gl}_n)^{c_v = +1} = \{X \mid -X^t = X\}$. -/
def chtPlusSubmodule (n : ℕ) (K : Type*) [Field K] : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | -Xᵀ = X }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change -(X + Y)ᵀ = X + Y
    change -Xᵀ = X at hX
    change -Yᵀ = Y at hY
    rw [Matrix.transpose_add, neg_add, hX, hY]
  smul_mem' c {X} hX := by
    change -(c • X)ᵀ = c • X
    change -Xᵀ = X at hX
    rw [Matrix.transpose_smul, ← smul_neg, hX]
/-- Symmetric $-1$-eigenspace $(\mathfrak{gl}_n)^{c_v = -1} = \{X \mid X^t = X\}$. -/
def chtMinusSubmodule (n : ℕ) (K : Type*) [Field K] : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | X.IsSymm }
  zero_mem' := Matrix.isSymm_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := Matrix.IsSymm.smul hX c
/-- Twisted $+1$-eigenspace $\{X \in M_n(K) \mid -\Phi X^t \Phi^{-1} = X\}$. -/
def twistedPlusSubmodule {n : ℕ} {K : Type*} [Field K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | -(Φ.val * Xᵀ * Φ.inv) = X }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change -(Φ.val * (X + Y)ᵀ * Φ.inv) = X + Y
    change -(Φ.val * Xᵀ * Φ.inv) = X at hX
    change -(Φ.val * Yᵀ * Φ.inv) = Y at hY
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add, hX, hY]
  smul_mem' c {X} hX := by
    change -(Φ.val * (c • X)ᵀ * Φ.inv) = c • X
    change -(Φ.val * Xᵀ * Φ.inv) = X at hX
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, hX]
/-- Finite-dimensionality of `chtPlusSubmodule n K`. -/
scoped instance instFinDimChtPlus {n : ℕ} {K : Type*} [Field K] :
    FiniteDimensional K (chtPlusSubmodule n K) := inferInstance
/-- Finite-dimensionality of `chtMinusSubmodule n K`. -/
scoped instance instFinDimChtMinus {n : ℕ} {K : Type*} [Field K] :
    FiniteDimensional K (chtMinusSubmodule n K) := inferInstance
/-- Finite-dimensionality of `twistedPlusSubmodule Φ`. -/
scoped instance instFinDimTwistedPlus {n : ℕ} {K : Type*} [Field K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) :
    FiniteDimensional K (twistedPlusSubmodule Φ) := inferInstance
/-- Membership in `chtPlusSubmodule n K` holds iff $-X^t = X$. -/
@[scoped simp] theorem mem_chtPlusSubmodule_iff {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) : X ∈ chtPlusSubmodule n K ↔ -Xᵀ = X := Iff.rfl
/-- Membership in `chtMinusSubmodule n K` holds iff $X$ is symmetric ($X^t = X$). -/
@[scoped simp] theorem mem_chtMinusSubmodule_iff {n : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) : X ∈ chtMinusSubmodule n K ↔ X.IsSymm := Iff.rfl
/-- Membership in `twistedPlusSubmodule Φ` holds iff $-\Phi X^t \Phi^{-1} = X$. -/
@[scoped simp] theorem mem_twistedPlus_iff {n : ℕ} {K : Type*} [Field K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    X ∈ twistedPlusSubmodule Φ ↔ -(Φ.val * Xᵀ * Φ.inv) = X := Iff.rfl
/-- Direct sum $M_n(K) = \mathfrak{so}_n(K) \oplus \mathrm{Sym}_n(K)$ over characteristic zero. -/
theorem isCompl_chtPlus_chtMinus (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsCompl (chtPlusSubmodule n K) (chtMinusSubmodule n K) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_chtPlusSubmodule_iff,
      mem_chtMinusSubmodule_iff, Matrix.IsSymm]
    refine ⟨fun ⟨hskew, hsymm⟩ ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
    rw [hsymm] at hskew
    have h := congrFun (congrFun hskew i) j
    change -X i j = X i j at h
    exact (mul_eq_zero.mp (by linear_combination -h : (2 : K) * X i j = 0)).resolve_left h2
  · ext X
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨(2 : K)⁻¹ • (X - Xᵀ), ?_, (2 : K)⁻¹ • (X + Xᵀ),
      (Matrix.isSymm_add_transpose_self X).smul (2 : K)⁻¹, ?_⟩
    · rw [mem_chtPlusSubmodule_iff, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_transpose, ← smul_neg, neg_sub]
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        smul_eq_mul]
      calc
        (2 : K)⁻¹ * (X i j - X j i) + (2 : K)⁻¹ * (X i j + X j i) =
            ((2 : K)⁻¹ * 2) * X i j := by ring
        _ = X i j := by rw [inv_mul_cancel₀ h2, one_mul]
private def twistedPlusEquivOfSymm {n : ℕ} {K : Type*} [Field K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.val.IsSymm) :
    twistedPlusSubmodule Φ ≃ₗ[K] chtPlusSubmodule n K where
  toFun X := ⟨Φ.inv * X.1, by
    have h1 : Φ.val * Φ.invᵀ = 1 := by
      rw [← hΦ.eq, ← Matrix.transpose_mul, Φ.inv_val, Matrix.transpose_one]
    have hinvT : Φ.invᵀ = Φ.inv := by
      rw [← Matrix.one_mul Φ.invᵀ, ← Φ.inv_val, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [mem_chtPlusSubmodule_iff, Matrix.transpose_mul, hinvT]
    calc
      -(X.1ᵀ * Φ.inv) = -((Φ.inv * Φ.val) * X.1ᵀ * Φ.inv) := by rw [Φ.inv_val, Matrix.one_mul]
      _ = Φ.inv * (-(Φ.val * X.1ᵀ * Φ.inv)) := by simp only [Matrix.mul_assoc, Matrix.mul_neg]
      _ = Φ.inv * X.1 := by rw [(mem_twistedPlus_iff Φ X.1).mp X.2]⟩
  map_add' X Y := Subtype.ext (Matrix.mul_add Φ.inv X.1 Y.1)
  map_smul' c X := Subtype.ext (Matrix.mul_smul Φ.inv c X.1)
  invFun Y := ⟨Φ.val * Y.1, by
    rw [mem_twistedPlus_iff, Matrix.transpose_mul, hΦ.eq]
    calc
      -(Φ.val * (Y.1ᵀ * Φ.val) * Φ.inv) = Φ.val * (-Y.1ᵀ) * (Φ.val * Φ.inv) := by
        simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      _ = Φ.val * Y.1 := by rw [(mem_chtPlusSubmodule_iff Y.1).mp Y.2, Φ.val_inv, Matrix.mul_one]⟩
  left_inv X := Subtype.ext (by
    dsimp only
    rw [← Matrix.mul_assoc, Φ.val_inv, Matrix.one_mul])
  right_inv Y := Subtype.ext (by
    dsimp only
    rw [← Matrix.mul_assoc, Φ.inv_val, Matrix.one_mul])
private def twistedPlusEquivOfSkew {n : ℕ} {K : Type*} [Field K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.valᵀ = -Φ.val) :
    twistedPlusSubmodule Φ ≃ₗ[K] chtMinusSubmodule n K where
  toFun X := ⟨Φ.inv * X.1, by
    have h1 : Φ.valᵀ * Φ.invᵀ = 1 := by
      rw [← Matrix.transpose_mul, Φ.inv_val, Matrix.transpose_one]
    rw [hΦ, Matrix.neg_mul] at h1
    have hinvT : Φ.invᵀ = -Φ.inv := by
      rw [← Matrix.one_mul Φ.invᵀ, ← Φ.inv_val, Matrix.mul_assoc, neg_eq_iff_eq_neg.mp h1,
        Matrix.mul_neg, Matrix.mul_one]
    rw [mem_chtMinusSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, hinvT, Matrix.mul_neg]
    calc
      -(X.1ᵀ * Φ.inv) = -((Φ.inv * Φ.val) * X.1ᵀ * Φ.inv) := by rw [Φ.inv_val, Matrix.one_mul]
      _ = Φ.inv * (-(Φ.val * X.1ᵀ * Φ.inv)) := by simp only [Matrix.mul_assoc, Matrix.mul_neg]
      _ = Φ.inv * X.1 := by rw [(mem_twistedPlus_iff Φ X.1).mp X.2]⟩
  map_add' X Y := Subtype.ext (Matrix.mul_add Φ.inv X.1 Y.1)
  map_smul' c X := Subtype.ext (Matrix.mul_smul Φ.inv c X.1)
  invFun Y := ⟨Φ.val * Y.1, by
    have hY : Y.1ᵀ = Y.1 := (mem_chtMinusSubmodule_iff Y.1).mp Y.2
    rw [mem_twistedPlus_iff, Matrix.transpose_mul, hΦ]
    calc
      -(Φ.val * (Y.1ᵀ * -Φ.val) * Φ.inv) = Φ.val * Y.1ᵀ * (Φ.val * Φ.inv) := by
        simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = Φ.val * Y.1 := by rw [hY, Φ.val_inv, Matrix.mul_one]⟩
  left_inv X := Subtype.ext (by
    dsimp only
    rw [← Matrix.mul_assoc, Φ.val_inv, Matrix.one_mul])
  right_inv Y := Subtype.ext (by
    dsimp only
    rw [← Matrix.mul_assoc, Φ.inv_val, Matrix.one_mul])
/-- Explicit evenness of $n(n - 1)$ and $n(n + 1)$ for $n \ge 2$. -/
theorem even_mul_pred_and_succ {n : ℕ} (hn : 2 ≤ n) :
    Even (n * (n - 1)) ∧ Even (n * (n + 1)) :=
  ⟨if h : 2 ≤ n then Nat.even_mul_pred_self n else absurd hn h, Nat.even_mul_succ_self n⟩
private theorem card_strictUpper_eq {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  let sLt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let sEq : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hcard_lt : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = sLt.card :=
    Fintype.card_of_subtype sLt
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hdisj₁ : Disjoint sLt sGt := Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    lt_asymm (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hdisj₂ : Disjoint (sLt ∪ sGt) sEq := Finset.disjoint_left.mpr fun p hp heq ↦ by
    rcases Finset.mem_union.mp hp with hlt | hgt
    · exact ne_of_lt (Finset.mem_filter.mp hlt).2 (Finset.mem_filter.mp heq).2
    · exact ne_of_gt (Finset.mem_filter.mp hgt).2 (Finset.mem_filter.mp heq).2
  have hunion : (sLt ∪ sGt) ∪ sEq = Finset.univ := Finset.ext fun p ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sLt, sGt, sEq]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hswap : sGt = sLt.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding :=
    Finset.ext fun ⟨_, _⟩ ↦ by simp [sLt, sGt]
  have hdiag : sEq = Finset.univ.map ⟨fun i : Fin n ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
    Finset.ext fun ⟨i, _⟩ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, sEq]
      exact ⟨fun hij ↦ ⟨i, Prod.ext rfl hij⟩,
        fun ⟨_, hk⟩ ↦ (congrArg Prod.fst hk).symm.trans (congrArg Prod.snd hk)⟩
  have htot : (sLt.card + sGt.card) + sEq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂, hunion]
    simp
  have hgt_eq : sGt.card = sLt.card := by rw [hswap, Finset.card_map]
  have heq_n : sEq.card = n := by rw [hdiag, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmul : n * (n - 1) + n = n * n := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [hcard_lt]
  omega
private def chtPlusEquivUpper (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    chtPlusSubmodule n K ≃ₗ[K] ({ p : Fin n × Fin n // p.1 < p.2 } → K) where
  toFun X p := (X : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨Matrix.of fun i j ↦
      if h₁ : i < j then u ⟨(i, j), h₁⟩ else if h₂ : j < i then -u ⟨(j, i), h₂⟩ else 0, by
    rw [mem_chtPlusSubmodule_iff]
    ext i j
    simp only [Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, lt_asymm hij, ↓reduceDIte, neg_neg]
    · simp
    · simp only [hji, lt_asymm hji, ↓reduceDIte]⟩
  left_inv X := Subtype.ext (Matrix.ext fun i j ↦ by
    have hX := (mem_chtPlusSubmodule_iff X.1).mp X.2
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte]
      have hdiag : -X.1 i i = X.1 i i := by simpa using congrFun (congrFun hX i) i
      exact ((mul_eq_zero.mp (by linear_combination -hdiag : (2 : K) * X.1 i i = 0)).resolve_left
        two_ne_zero).symm
    · simp only [lt_asymm hji, hji, ↓reduceDIte]
      simpa using congrFun (congrFun hX i) j)
  right_inv u := funext fun ⟨⟨_, _⟩, hij⟩ ↦ by simp [hij]
/-- Exact skew-symmetric invariant dimension $\frac{n(n - 1)}{2}$ under odd CHT multiplier. -/
theorem finrank_chtPlusSubmodule {n : ℕ} (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    finrank K (chtPlusSubmodule n K) = n * (n - 1) / 2 := by
  rw [(chtPlusEquivUpper n K).finrank_eq, Module.finrank_pi, card_strictUpper_eq hn]
/-- Exact symmetric $-1$-eigenspace dimension $\frac{n(n + 1)}{2}$ in characteristic zero. -/
theorem finrank_chtMinusSubmodule {n : ℕ} (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    finrank K (chtMinusSubmodule n K) = n * (n + 1) / 2 := by
  have hc := isCompl_chtPlus_chtMinus n K
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (chtPlusSubmodule n K) (chtMinusSubmodule n K)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one,
    finrank_chtPlusSubmodule K hn] at hsup
  have h2plus := Nat.two_mul_div_two_of_even (even_mul_pred_and_succ hn).1
  have hmul : n * (n - 1) + n * (n + 1) = 2 * (n * n) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rcases (even_mul_pred_and_succ hn).2 with ⟨k, hk⟩
  omega
/-- Symmetric polarization $\Phi^t = \Phi$ yields invariant dimension $\frac{n(n-1)}{2}$. -/
theorem finrank_twistedPlus_of_symm {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.val.IsSymm) (hn : 2 ≤ n) :
    finrank K (twistedPlusSubmodule Φ) = n * (n - 1) / 2 := by
  rw [(twistedPlusEquivOfSymm Φ hΦ).finrank_eq, finrank_chtPlusSubmodule K hn]
/-- Skew-symmetric polarization $\Phi^t = -\Phi$ yields invariant dimension $\frac{n(n+1)}{2}$. -/
theorem finrank_twistedPlus_of_skew {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.valᵀ = -Φ.val) (hn : 2 ≤ n) :
    finrank K (twistedPlusSubmodule Φ) = n * (n + 1) / 2 := by
  rw [(twistedPlusEquivOfSkew Φ hΦ).finrank_eq, finrank_chtMinusSubmodule K hn]

/-! ## Section 4: Regular Fontaine-Laffaille Filtrations and CHT Lemma 2.1.4 Balance -/
/-- Local Fontaine-Laffaille filtration configuration of rank $n$. -/
structure LaffailleFiltration (n : ℕ) where
  /-- Residue characteristic $\ell$. -/
  prime : ℕ
  /-- Local degree $[F_v : \mathbb{Q}_\ell]$. -/
  localDeg : ℕ
  /-- Ordered Hodge-Tate weight vector $w_0, \dots, w_{n-1} \in \mathbb{Z}$. -/
  weights : Fin n → ℤ
/-- Canonical strictly decreasing Hodge-Tate weight regularity $w_0 > w_1 > \dots > w_{n-1}$. -/
def IsRegularWeights {n : ℕ} (w : Fin n → ℤ) : Prop := StrictAnti w
/-- Extremal Hodge-Tate weight span $w_0 - w_{n-1} \in \mathbb{Z}$ for $n \ge 2$. -/
def hodgeSpan {n : ℕ} (F : LaffailleFiltration n) (hn : 2 ≤ n) : ℤ :=
  F.weights ⟨0, by omega⟩ - F.weights ⟨n - 1, by omega⟩
/-- Admissibility in the Fontaine-Laffaille crystalline range at an odd prime $\ell \ge 3$. -/
def IsFontaineLaffaille {n : ℕ} (F : LaffailleFiltration n) (hn : 2 ≤ n) : Prop :=
  3 ≤ F.prime ∧ 1 ≤ F.localDeg ∧ IsRegularWeights F.weights ∧ hodgeSpan F hn ≤ (F.prime : ℤ) - 2
private theorem strictAnti_sub_ge {n : ℕ} {w : Fin n → ℤ} (hw : StrictAnti w)
    (i j : Fin n) (hij : i.val ≤ j.val) : ((j.val - i.val : ℕ) : ℤ) ≤ w i - w j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ k ih =>
    let j' : Fin n := ⟨i.val + k, by omega⟩
    have hlt : w j < w j' := hw (show i.val + k < j.val by omega)
    have hprev := ih j' (Nat.le_add_right i.val k) rfl
    rw [show j'.val - i.val = k from Nat.add_sub_cancel_left i.val k] at hprev
    rw [show j.val - i.val = k + 1 by omega]
    push_cast
    linarith
/-- Regular strictly decreasing weights satisfy $w_0 - w_{n-1} \ge n - 1$ and injectivity. -/
theorem regular_weights_span_ge {n : ℕ} (F : LaffailleFiltration n) (hn : 2 ≤ n)
    (hw : IsRegularWeights F.weights) :
    ((n - 1 : ℕ) : ℤ) ≤ hodgeSpan F hn ∧
      F.weights ⟨n - 1, by omega⟩ < F.weights ⟨0, by omega⟩ ∧
      Function.Injective F.weights := by
  have hge := strictAnti_sub_ge hw ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp)
  simp only [Nat.sub_zero] at hge
  have hpos : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  exact ⟨hge, by linarith, hw.injective⟩
/-- Fontaine-Laffaille admissibility at prime $\ell$ forces $n + 1 \le \ell$ and odd $\ell$. -/
theorem fontaine_laffaille_rank_bound {n : ℕ} (F : LaffailleFiltration n) (hn : 2 ≤ n)
    [Fact F.prime.Prime] (hFL : IsFontaineLaffaille F hn) :
    n + 1 ≤ F.prime ∧ Odd F.prime := by
  rcases hFL with ⟨h3, _, hreg, hspan⟩
  have hle : ((n - 1 : ℕ) : ℤ) ≤ (F.prime : ℤ) - 2 :=
    le_trans (regular_weights_span_ge F hn hreg).1 hspan
  exact ⟨by omega, (Fact.out : F.prime.Prime).odd_of_ne_two (by omega)⟩
/-- Parabolic subalgebra $P_w(K)$ where $X_{i,j} = 0$ whenever $w_i < w_j$. -/
def hodgeParabolic {n : ℕ} (w : Fin n → ℤ) (K : Type*) [Field K] :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | ∀ i j : Fin n, w i < w j → X i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hlt := by simp [hX i j hlt, hY i j hlt]
  smul_mem' c {X} hX i j hlt := by simp [hX i j hlt]
/-- Local Fontaine-Laffaille Hodge filtration tangent space $N_w^-(K)$. -/
def hodgeTangent {n : ℕ} (w : Fin n → ℤ) (K : Type*) [Field K] :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { X | ∀ i j : Fin n, w j ≤ w i → X i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hle := by simp [hX i j hle, hY i j hle]
  smul_mem' c {X} hX i j hle := by simp [hX i j hle]
/-- Finite-dimensionality of `hodgeParabolic w K`. -/
scoped instance instFinDimHodgePar {n : ℕ} {w : Fin n → ℤ} {K : Type*} [Field K] :
    FiniteDimensional K (hodgeParabolic w K) := inferInstance
/-- Finite-dimensionality of `hodgeTangent w K`. -/
scoped instance instFinDimHodgeTan {n : ℕ} {w : Fin n → ℤ} {K : Type*} [Field K] :
    FiniteDimensional K (hodgeTangent w K) := inferInstance
/-- Entrywise characterization of `hodgeTangent w K`. -/
@[scoped simp] theorem mem_hodgeTangent_iff {n : ℕ} {w : Fin n → ℤ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) :
    X ∈ hodgeTangent w K ↔ ∀ i j : Fin n, w j ≤ w i → X i j = 0 := Iff.rfl
/-- Entrywise characterization of `hodgeParabolic w K`. -/
@[scoped simp] theorem mem_hodgeParabolic_iff {n : ℕ} {w : Fin n → ℤ} {K : Type*} [Field K]
    (X : Matrix (Fin n) (Fin n) K) :
    X ∈ hodgeParabolic w K ↔ ∀ i j : Fin n, w i < w j → X i j = 0 := Iff.rfl
/-- Direct sum decomposition $M_n(K) = P_w(K) \oplus N_w^-(K)$ for any weight vector $w$. -/
theorem isCompl_hodgePar_hodgeTan {n : ℕ} (w : Fin n → ℤ) (K : Type*) [Field K] :
    IsCompl (hodgeParabolic w K) (hodgeTangent w K) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_hodgeParabolic_iff, mem_hodgeTangent_iff]
    refine ⟨fun ⟨hpar, htan⟩ ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
    by_cases hle : w j ≤ w i
    · exact htan i j hle
    · exact hpar i j (lt_of_not_ge hle)
  · ext X
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨Matrix.of fun i j ↦ if w j ≤ w i then X i j else 0,
      fun i j hlt ↦ by simp [not_le_of_gt hlt],
      Matrix.of fun i j ↦ if w j ≤ w i then 0 else X i j,
      fun i j hle ↦ by simp [hle], Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs
    all_goals simp
private def hodgeTangentEquivPi {n : ℕ} (w : Fin n → ℤ) (K : Type*) [Field K] :
    hodgeTangent w K ≃ₗ[K] ({ p : Fin n × Fin n // w p.1 < w p.2 } → K) where
  toFun X p := (X : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if h : w i < w j then f ⟨(i, j), h⟩ else 0,
    fun _ _ hle ↦ by simp [not_lt_of_ge hle]⟩
  left_inv X := Subtype.ext (Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hlt
    · rfl
    · exact (X.2 i j (le_of_not_gt hlt)).symm)
  right_inv f := funext fun ⟨⟨_, _⟩, hlt⟩ ↦ by simp [hlt]
/-- Under regular decreasing weights, `hodgeTangent w K` has dimension $\frac{n(n - 1)}{2}$. -/
theorem finrank_hodgeTangent_of_regular {n : ℕ} {w : Fin n → ℤ} (K : Type*) [Field K]
    (hw : IsRegularWeights w) (hn : 2 ≤ n) :
    finrank K (hodgeTangent w K) = n * (n - 1) / 2 := by
  rw [(hodgeTangentEquivPi w K).finrank_eq, Module.finrank_pi]
  have heq : Fintype.card { p : Fin n × Fin n // w p.1 < w p.2 } =
      Fintype.card { p : Fin n × Fin n // p.1 < p.2 } :=
    Fintype.card_congr
      { toFun := fun ⟨⟨i, j⟩, hlt⟩ ↦ ⟨(j, i), hw.lt_iff_gt.mp hlt⟩
        invFun := fun ⟨⟨j, i⟩, hji⟩ ↦ ⟨(i, j), hw hji⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [heq, card_strictUpper_eq hn]
/-- Under regular decreasing weights, `hodgeParabolic w K` has dimension $\frac{n(n + 1)}{2}$. -/
theorem finrank_hodgeParabolic_of_regular {n : ℕ} {w : Fin n → ℤ} (K : Type*) [Field K]
    (hw : IsRegularWeights w) (hn : 2 ≤ n) :
    finrank K (hodgeParabolic w K) = n * (n + 1) / 2 := by
  have hc := isCompl_hodgePar_hodgeTan w K
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (hodgeParabolic w K) (hodgeTangent w K)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one,
    finrank_hodgeTangent_of_regular K hw hn] at hsup
  have hev_pred := Nat.two_mul_div_two_of_even (even_mul_pred_and_succ hn).1
  have hmul : n * (n - 1) + n * (n + 1) = 2 * (n * n) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rcases (even_mul_pred_and_succ hn).2 with ⟨k, hk⟩
  omega
/-- CHT Lemma 2.1.4 (global Euler-Poincare tangent balance): archimedean odd-multiplier invariants
and regular Fontaine-Laffaille tangent spaces both sum to $d \frac{n(n - 1)}{2}$. -/
theorem cht_lemma_2_1_4_tangent_balance {ι κ : Type*}
    {n d : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K] [CharZero K]
    (S_inf : Finset κ) (hinf : S_inf.card = d)
    (Φ : κ → Matrix.GeneralLinearGroup (Fin n) K) (hΦ : ∀ w ∈ S_inf, (Φ w).val.IsSymm)
    (S_ell : Finset ι) (Fl : ι → LaffailleFiltration n)
    (hFL : ∀ v ∈ S_ell, IsFontaineLaffaille (Fl v) hn)
    (hdeg : (∑ v ∈ S_ell, (Fl v).localDeg) = d) :
    (∑ w ∈ S_inf, finrank K (twistedPlusSubmodule (Φ w))) = d * (n * (n - 1) / 2) ∧
      (∑ v ∈ S_ell, (Fl v).localDeg * finrank K (hodgeTangent (Fl v).weights K)) =
        d * (n * (n - 1) / 2) ∧
      ((∑ v ∈ S_ell, (Fl v).localDeg * finrank K (hodgeTangent (Fl v).weights K) : ℕ) : ℤ) -
        ((∑ w ∈ S_inf, finrank K (twistedPlusSubmodule (Φ w)) : ℕ) : ℤ) = 0 := by
  have harch : (∑ w ∈ S_inf, finrank K (twistedPlusSubmodule (Φ w))) = d * (n * (n - 1) / 2) := by
    calc
      (∑ w ∈ S_inf, finrank K (twistedPlusSubmodule (Φ w))) =
          ∑ _ ∈ S_inf, (n * (n - 1) / 2) :=
        Finset.sum_congr rfl fun w hw ↦ finrank_twistedPlus_of_symm (Φ w) (hΦ w hw) hn
      _ = d * (n * (n - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul, hinf]
  have hell : (∑ v ∈ S_ell, (Fl v).localDeg * finrank K (hodgeTangent (Fl v).weights K)) =
      d * (n * (n - 1) / 2) := by
    calc
      (∑ v ∈ S_ell, (Fl v).localDeg * finrank K (hodgeTangent (Fl v).weights K)) =
          ∑ v ∈ S_ell, (Fl v).localDeg * (n * (n - 1) / 2) :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [finrank_hodgeTangent_of_regular K (hFL v hv).2.2.1 hn]
      _ = d * (n * (n - 1) / 2) := by rw [← Finset.sum_mul, hdeg]
  exact ⟨harch, hell, by rw [harch, hell, sub_self]⟩

/-! ## Section 5: Closed Concrete Ground Realizations and Sharpness Obstructions -/
/-- Closed ground element of $\mathcal{G}_2(\mathbb{Q})$ in the neutral component. -/
def unipotentGn2Rat : PolarizedGroupGn 2 ℚ where
  mat := { val := Matrix.of ![![1, 1], ![0, 1]], inv := Matrix.of ![![1, -1], ![0, 1]],
           val_inv := by ext i j
                         fin_cases i
                         all_goals fin_cases j
                         all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two],
           inv_val := by ext i j
                         fin_cases i
                         all_goals fin_cases j
                         all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_two] }
  sim := Units.mk0 2 (by norm_num)
  parity := false
/-- Closed ground element of $\mathcal{G}_2(\mathbb{Z}/5\mathbb{Z})$ in the non-neutral coset. -/
def symplecticGn2Mod5 : PolarizedGroupGn 2 (ZMod 5) where
  mat := { val := Matrix.of ![![0, 1], ![4, 0]], inv := Matrix.of ![![0, 4], ![1, 0]],
           val_inv := by decide, inv_val := by decide }
  sim := ⟨4, 4, by decide, by decide⟩
  parity := true
/-- Closed ground element of $\mathcal{G}_3(\mathbb{Q})$ in the non-neutral component. -/
def diagonalGn3Rat : PolarizedGroupGn 3 ℚ where
  mat := { val := Matrix.diagonal ![2, 3, 5],
           inv := Matrix.diagonal ![(2 : ℚ)⁻¹, (3 : ℚ)⁻¹, (5 : ℚ)⁻¹],
           val_inv := by rw [Matrix.diagonal_mul_diagonal]
                         ext i j
                         fin_cases i
                         all_goals fin_cases j
                         all_goals norm_num [Matrix.diagonal_apply],
           inv_val := by rw [Matrix.diagonal_mul_diagonal]
                         ext i j
                         fin_cases i
                         all_goals fin_cases j
                         all_goals norm_num [Matrix.diagonal_apply] }
  sim := Units.mk0 3 (by norm_num)
  parity := true
/-- Ground verification of `unipotentGn2Rat` in $\mathcal{G}_2(\mathbb{Q})$. -/
theorem unipotentGn2Rat_ground :
    unipotentGn2Rat.mat.val 0 1 = 1 ∧ (unipotentGn2Rat.sim : ℚ) = 2 ∧
      unipotentGn2Rat.parity = false ∧ (chtMultiplier 2 ℚ unipotentGn2Rat : ℚ) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification of `symplecticGn2Mod5` in $\mathcal{G}_2(\mathbb{Z}/5\mathbb{Z})$. -/
theorem symplecticGn2Mod5_ground :
    symplecticGn2Mod5 * symplecticGn2Mod5 = 1 ∧ symplecticGn2Mod5.mat.val 0 1 = 1 ∧
      symplecticGn2Mod5.parity = true ∧ chtMultiplier 2 (ZMod 5) symplecticGn2Mod5 = 1 := by
  refine ⟨polarizedGroupGn_ext ?_ (by decide) rfl, rfl, rfl, by decide⟩
  rw [mul_mat, one_mat]
  apply Units.ext
  ext i j
  simp only [symplecticGn2Mod5, ↓reduceIte, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_scalar, glContragredient_val, Matrix.GeneralLinearGroup.coe_one,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  fin_cases i
  all_goals fin_cases j
  all_goals decide
/-- Ground verification of `diagonalGn3Rat` in $\mathcal{G}_3(\mathbb{Q})$. -/
theorem diagonalGn3Rat_ground :
    diagonalGn3Rat.mat.val 2 2 = 5 ∧ (diagonalGn3Rat⁻¹.mat.val 0 0 : ℚ) = 2 / 3 ∧
      diagonalGn3Rat.parity = true ∧ (chtMultiplier 3 ℚ diagonalGn3Rat : ℚ) = -3 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  rw [inv_mat]
  simp only [diagonalGn3Rat, ↓reduceIte, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_scalar, glTranspose_val]
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply]
/-- Closed regular Fontaine-Laffaille filtration of rank $2$ at $\ell = 5$ with weights $(2, 0)$. -/
def ellipticFl2At5 : LaffailleFiltration 2 := ⟨5, 1, ![2, 0]⟩
/-- Closed regular filtration of rank $3$ at $\ell = 7$ with weights $(4, 2, 0)$. -/
def rankThreeFl3At7 : LaffailleFiltration 3 := ⟨7, 2, ![4, 2, 0]⟩
/-- Closed non-regular collided filtration of rank $3$ at $\ell = 7$ with weights $(4, 2, 2)$. -/
def collidedFl3At7 : LaffailleFiltration 3 := ⟨7, 2, ![4, 2, 2]⟩
/-- Ground witness that `ellipticFl2At5` has strictly decreasing regular weights. -/
theorem ellipticFl2At5_regular : IsRegularWeights ellipticFl2At5.weights :=
  show StrictAnti ellipticFl2At5.weights by decide
/-- Ground witness that `ellipticFl2At5` satisfies Fontaine-Laffaille admissibility. -/
theorem ellipticFl2At5_admissible : IsFontaineLaffaille ellipticFl2At5 (by decide) :=
  ⟨by decide, by decide, ellipticFl2At5_regular, by decide⟩
/-- Ground span and tangent dimension verification for `ellipticFl2At5`. -/
theorem ellipticFl2At5_ground :
    ellipticFl2At5.prime = 5 ∧ hodgeSpan ellipticFl2At5 (by decide) = 2 ∧
      finrank ℚ (hodgeTangent ellipticFl2At5.weights ℚ) = 1 :=
  ⟨rfl, rfl, finrank_hodgeTangent_of_regular ℚ ellipticFl2At5_regular (by decide)⟩
/-- Ground admissibility and tangent dimension verification for `rankThreeFl3At7`. -/
theorem rankThreeFl3At7_ground :
    IsFontaineLaffaille rankThreeFl3At7 (by decide) ∧ rankThreeFl3At7.localDeg = 2 ∧
      hodgeSpan rankThreeFl3At7 (by decide) = 4 ∧
      finrank ℚ (hodgeTangent rankThreeFl3At7.weights ℚ) = 3 := by
  have hreg : IsRegularWeights rankThreeFl3At7.weights :=
    show StrictAnti rankThreeFl3At7.weights by decide
  exact ⟨⟨by decide, by decide, hreg, by decide⟩, rfl, rfl,
    finrank_hodgeTangent_of_regular ℚ hreg (by decide)⟩
/-- Closed rank-$4$ symplectic matrix $J_4 \in \mathrm{GL}_4(\mathbb{Q})$ with $J_4^t = -J_4$. -/
def symplecticFourRat : Matrix.GeneralLinearGroup (Fin 4) ℚ where
  val := Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then 1
    else if i = 2 ∧ j = 0 then -1 else if i = 3 ∧ j = 1 then -1 else 0
  inv := Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ j = 2 then -1 else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 0 then 1 else if i = 3 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [Matrix.mul_apply, Fin.sum_univ_four]
/-- Sharpness obstruction (a) — even-multiplier skew-symmetric polarization excess $d n > 0$. -/
theorem even_multiplier_tangent_excess {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (K : Type*) [Field K] [CharZero K]
    (Φ : Matrix.GeneralLinearGroup (Fin n) K) (hΦ : Φ.valᵀ = -Φ.val)
    {w : Fin n → ℤ} (hw : IsRegularWeights w) :
    Even n ∧
      d * finrank K (hodgeTangent w K) + d * n = d * finrank K (twistedPlusSubmodule Φ) ∧
      0 < d * n := by
  refine ⟨even_rank_of_skew_polarization Φ hΦ, ?_, Nat.mul_pos (by omega) (by omega)⟩
  rw [finrank_hodgeTangent_of_regular K hw hn, finrank_twistedPlus_of_skew Φ hΦ hn]
  have h1 := Nat.two_mul_div_two_of_even (even_mul_pred_and_succ hn).1
  have h2 := Nat.two_mul_div_two_of_even (even_mul_pred_and_succ hn).2
  have hdiff : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
    have hmul : n * (n - 1) + 2 * n = n * (n + 1) := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  rw [← Nat.mul_add, hdiff]
/-- Concrete rank-$4$ verification on `symplecticFourRat`: invariant dimension $10 > 6$. -/
theorem symplecticFourRat_excess :
    symplecticFourRat.valᵀ = -symplecticFourRat.val ∧
      finrank ℚ (twistedPlusSubmodule symplecticFourRat) = 10 ∧
      finrank ℚ (chtPlusSubmodule 4 ℚ) = 6 := by
  have hskew : symplecticFourRat.valᵀ = -symplecticFourRat.val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [symplecticFourRat]
  exact ⟨hskew, finrank_twistedPlus_of_skew symplecticFourRat hskew (by decide),
    finrank_chtPlusSubmodule ℚ (by decide)⟩
/-- Sharpness obstruction (b) — characteristic-$2$ collapse of skew and symmetric eigenspaces. -/
theorem charTwo_eigenspace_collapse {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K] [CharP K 2] :
    (∀ X : Matrix (Fin n) (Fin n) K, chtAdjointInvolution X = Xᵀ) ∧
      chtPlusSubmodule n K = chtMinusSubmodule n K ∧
      (1 : Matrix (Fin n) (Fin n) K) ∈ chtPlusSubmodule n K ⊓ chtMinusSubmodule n K ∧
      (1 : Matrix (Fin n) (Fin n) K) ≠ 0 := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a ↦
    neg_eq_iff_add_eq_zero.mpr (by linear_combination a * h2)
  have heq : chtPlusSubmodule n K = chtMinusSubmodule n K := by
    ext X
    rw [mem_chtPlusSubmodule_iff, mem_chtMinusSubmodule_iff, Matrix.IsSymm,
      show -Xᵀ = Xᵀ from Matrix.ext fun i j ↦ hneg (X j i)]
  refine ⟨fun X ↦ Matrix.ext fun i j ↦ hneg (X j i), heq, ?_, fun h10 ↦ ?_⟩
  · rw [heq, inf_idem, mem_chtMinusSubmodule_iff]
    exact Matrix.isSymm_one
  · have h00 : (1 : Matrix (Fin n) (Fin n) K) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      rw [h10]
      rfl
    simp at h00
/-- Sharpness obstruction (c) — collided Hodge-Tate weights strictly drop tangent dimension. -/
theorem collided_weights_dim_drop {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K]
    {w : Fin n → ℤ} (hant : Antitone w) {i₀ j₀ : Fin n} (hij : i₀ < j₀)
    (hcol : w i₀ = w j₀) :
    ¬ IsRegularWeights w ∧ finrank K (hodgeTangent w K) < n * (n - 1) / 2 := by
  refine ⟨fun hreg ↦ ne_of_lt (hreg hij) hcol.symm, ?_⟩
  rw [(hodgeTangentEquivPi w K).finrank_eq, Module.finrank_pi, ← card_strictUpper_eq hn]
  let sW : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ w p.1 < w p.2
  let sGt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let sLt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hcW : Fintype.card { p : Fin n × Fin n // w p.1 < w p.2 } = sW.card :=
    Fintype.card_of_subtype sW
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hcLt : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = sLt.card :=
    Fintype.card_of_subtype sLt
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have hswap : sGt = sLt.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding :=
    Finset.ext fun ⟨_, _⟩ ↦ by simp [sGt, sLt]
  have hssub : sW ⊂ sGt := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun p hp ↦ ?_, fun hsame ↦ ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ p, ?_⟩
      by_contra hnot
      exact not_le_of_gt (Finset.mem_filter.mp hp).2 (hant (le_of_not_gt hnot))
    · have hmem_gt : (j₀, i₀) ∈ sGt := by simp [sGt, hij]
      have hmem_w : (j₀, i₀) ∈ sW := by rwa [hsame]
      exact lt_irrefl (w i₀) (hcol ▸ (Finset.mem_filter.mp hmem_w).2)
  rw [hcW, hcLt]
  have hlt_card : sW.card < sGt.card := Finset.card_lt_card hssub
  have heq_card : sGt.card = sLt.card := by rw [hswap, Finset.card_map]
  omega
/-- Ground evaluation of collided weights and strict tangent dimension drop on `collidedFl3At7`. -/
theorem collidedFl3At7_ground :
    hodgeSpan collidedFl3At7 (by decide) = 2 ∧
      collidedFl3At7.weights 1 = collidedFl3At7.weights 2 ∧
      finrank ℚ (hodgeTangent collidedFl3At7.weights ℚ) < 3 := by
  have hcol : collidedFl3At7.weights 1 = collidedFl3At7.weights 2 := rfl
  have hant : Antitone collidedFl3At7.weights := by decide
  have hdrop :=
    collided_weights_dim_drop (by decide : 2 ≤ 3) ℚ hant (by decide : (1 : Fin 3) < 2) hcol
  exact ⟨rfl, hcol, by simpa using hdrop.2⟩
/-- Failure of Fontaine-Laffaille admissibility on `collidedFl3At7` due to weight collision. -/
theorem collidedFl3At7_not_admissible : ¬ IsFontaineLaffaille collidedFl3At7 (by decide) := by
  rintro ⟨_, _, hreg, _⟩
  exact absurd (hreg (by decide : (1 : Fin 3) < 2)) (by decide)

end NumberTheory.GaloisDeformation.PolarizedGroupScheme

end
