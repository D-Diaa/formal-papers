/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.FramedLift
public import PaperLib.NumberTheory.Selmer.Cocycle
public import PaperLib.RepresentationTheory.GaloisDeformation.InfinitesimalLift
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Polarized Group $\mathcal{G}_n$ and Conjugate-Self-Dual Adjoint Actions

Under standard Lean axioms, this module constructs the Clozel--Harris--Taylor disconnected algebraic
group $\mathcal{G}_n = (\mathrm{GL}_n \times \mathrm{GL}_1) \rtimes \{1, \mathfrak{j}\}$, its
conjugate-self-dual adjoint representation $\mathrm{ad}(r_0)$ on $M_n(R)$, and Schur's centralizer
criterion for polarized residual representations:

1. **The algebraic group $\mathcal{G}_n(R)$ (`GaloisDeformation.CHTGroup`)**: involutive
   inverse-transpose automorphism `glInvTranspose`, semidirect group structure on `CHTGroup n R`,
   distinguished odd involution `CHTGroup.jElem`, canonical embeddings `CHTGroup.ofGL` and
   `CHTGroup.ofConnected`, multiplier `CHTGroup.multiplier`, parity `CHTGroup.parityHom`, connected
   component `connectedCHTMulEquiv`, functorial base change `CHTGroup.map`, and Artinian
   fiber-product group isomorphism `chtPullbackMulEquiv`.
2. **Conjugate-self-dual adjoint module (`GaloisDeformation.PolarizedAdjointModule`)**:
   distributive action `chtAdjointAction`, dual-number conjugation identity
   `CHTGroup.map_inlHom_mul_ofGL_oneAddEps_mul_inv`, `PolarizedAdjointModule`,
   `PolarizedCentralizerTrivial`, even restriction `evenRep`, and the Schur centralizer criterion
   `polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep`.
3. **Concrete polarized representations and sharpness**: odd involution representation
   `zmodTwoJRep`, infinite-dihedral polarized representation `dihedralPolarizedRep`, unconditional
   rational centralizer-triviality producers, and sharpness counterexamples
   `not_polarizedCentralizerTrivial_ofGL_dihedralGLRep` and
   `not_polarizedCentralizerTrivial_multiplicative_int`.

## Main declarations

* `GaloisDeformation.glInvTranspose`, `GaloisDeformation.CHTGroup`,
  `GaloisDeformation.CHTGroup.jElem`, `GaloisDeformation.CHTGroup.ofGL`,
  `GaloisDeformation.CHTGroup.ofConnected`, `GaloisDeformation.CHTGroup.multiplier`,
  `GaloisDeformation.CHTGroup.parityHom`, `GaloisDeformation.CHTGroup.map`,
  `GaloisDeformation.connectedCHTSubgroup`, `GaloisDeformation.connectedCHTMulEquiv`,
  `GaloisDeformation.chtPullbackMulEquiv`.
* `GaloisDeformation.chtAdjointAction`, `GaloisDeformation.instDistribMulActionCHTGroupMatrix`,
  `GaloisDeformation.CHTGroup.map_inlHom_mul_ofGL_oneAddEps_mul_inv`,
  `GaloisDeformation.PolarizedAdjointModule`, `GaloisDeformation.PolarizedCentralizerTrivial`,
  `GaloisDeformation.evenSubgroup`, `GaloisDeformation.evenRep`,
  `GaloisDeformation.mem_pm_one_of_ofGL_conj_eq_self`,
  `GaloisDeformation.polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep`.
* `GaloisDeformation.zmodTwoJRep`, `GaloisDeformation.polarizedCentralizerTrivial_zmodTwoJRep_rat`,
  `GaloisDeformation.dihedralGLRep`, `GaloisDeformation.dihedralPolarizedRep`,
  `GaloisDeformation.hasScalarCentralizer_evenRep_dihedralPolarizedRep`,
  `GaloisDeformation.polarizedCentralizerTrivial_dihedralPolarizedRep_rat`,
  `GaloisDeformation.not_polarizedCentralizerTrivial_ofGL_dihedralGLRep`,
  `GaloisDeformation.not_polarizedCentralizerTrivial_multiplicative_int`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181, §2.1.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, Math. Sci.
  Res. Inst. Publ. 16, Springer, New York, 1989, 385–437.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)
open scoped Matrix

universe uG

open GaloisDeformation

namespace PaperLib.GaloisDeformation

/-! ### 1. The Algebraic Group $\mathcal{G}_n(R)$ -/

section CHTGroupDef

variable {n : Type*} [DecidableEq n] [Fintype n] {R S T : Type*} [CommRing R] [CommRing S]
  [CommRing T]

variable (n R) in
/-- The involutive inverse-transpose group automorphism $\theta(g) = (g^{-1})^T$ of `GL n R`. -/
@[expose] def glInvTranspose :
    GeneralLinearGroup n R ≃* GeneralLinearGroup n R where
  toFun g :=
    { val := (g⁻¹ : GeneralLinearGroup n R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (g⁻¹ : GeneralLinearGroup n R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv g := Units.ext (Matrix.transpose_transpose g.val)
  right_inv g := Units.ext (Matrix.transpose_transpose g.val)
  map_mul' g₁ g₂ := Units.ext <| by
    change ((g₁ * g₂)⁻¹ : GeneralLinearGroup n R).valᵀ =
      (g₁⁻¹ : GeneralLinearGroup n R).valᵀ * (g₂⁻¹ : GeneralLinearGroup n R).valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Underlying matrix of `glInvTranspose n R g`. -/
@[simp] theorem val_glInvTranspose (g : GeneralLinearGroup n R) :
    (glInvTranspose n R g).val = (g⁻¹ : GeneralLinearGroup n R).valᵀ := rfl

/-- Underlying matrix of `(glInvTranspose n R g)⁻¹`. -/
@[simp] theorem val_inv_glInvTranspose (g : GeneralLinearGroup n R) :
    ((glInvTranspose n R g)⁻¹).val = g.valᵀ := rfl

/-- `glInvTranspose` is an involution on `GL n R`. -/
@[simp] theorem glInvTranspose_glInvTranspose (g : GeneralLinearGroup n R) :
    glInvTranspose n R (glInvTranspose n R g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)

/-- `glInvTranspose` sends `scalar n u` to `scalar n u⁻¹`. -/
@[simp] theorem glInvTranspose_scalar (u : Rˣ) :
    glInvTranspose n R (GeneralLinearGroup.scalar n u) = GeneralLinearGroup.scalar n u⁻¹ := by
  apply Units.ext
  rw [val_glInvTranspose, ← map_inv (GeneralLinearGroup.scalar n) u, GeneralLinearGroup.coe_scalar]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]

/-- `glInvTranspose` commutes with `GeneralLinearGroup.map`. -/
theorem map_glInvTranspose (f : R →+* S) (g : GeneralLinearGroup n R) :
    GeneralLinearGroup.map f (glInvTranspose n R g) =
      glInvTranspose n S (GeneralLinearGroup.map f g) := by
  apply Units.ext
  have hinv : (GeneralLinearGroup.map f g)⁻¹ = GeneralLinearGroup.map f g⁻¹ :=
    (map_inv (GeneralLinearGroup.map f) g).symm
  ext i j
  change f ((g⁻¹ : GeneralLinearGroup n R).valᵀ i j) =
    ((GeneralLinearGroup.map f g)⁻¹ : GeneralLinearGroup n S).valᵀ i j
  rw [hinv]
  rfl

variable (n R) in
/-- The Clozel--Harris--Taylor algebraic group
$\mathcal{G}_n(R) = (\mathrm{GL}_n(R) \times R^\times) \rtimes \{1, \mathfrak{j}\}$. -/
@[ext] structure CHTGroup where
  /-- Matrix component in `GL_n(R)`. -/
  mat : GeneralLinearGroup n R
  /-- Connected multiplier component in `Rˣ`. -/
  mult : Rˣ
  /-- Component parity (`false` on $\mathcal{G}_n^0$, `true` on $\mathcal{G}_n^0 \mathfrak{j}$). -/
  parity : Bool

namespace CHTGroup

/-- Identity element `(1, 1, false)` of `CHTGroup n R`. -/
instance instOne : One (CHTGroup n R) where
  one := ⟨1, 1, false⟩

/-- Semidirect multiplication on `CHTGroup n R`. -/
instance instMul : Mul (CHTGroup n R) where
  mul x y :=
    { mat := x.mat *
        (if x.parity then GeneralLinearGroup.scalar n y.mult * glInvTranspose n R y.mat else y.mat)
      mult := x.mult * y.mult
      parity := bne x.parity y.parity }

/-- Inversion on `CHTGroup n R`. -/
instance instInv : Inv (CHTGroup n R) where
  inv x :=
    { mat :=
        if x.parity then GeneralLinearGroup.scalar n x.mult⁻¹ * glInvTranspose n R x.mat⁻¹
        else x.mat⁻¹
      mult := x.mult⁻¹
      parity := x.parity }

/-- Matrix component of `1 : CHTGroup n R`. -/
@[simp] theorem one_mat : (1 : CHTGroup n R).mat = 1 := rfl

/-- Multiplier component of `1 : CHTGroup n R`. -/
@[simp] theorem one_mult : (1 : CHTGroup n R).mult = 1 := rfl

/-- Parity component of `1 : CHTGroup n R`. -/
@[simp] theorem one_parity : (1 : CHTGroup n R).parity = false := rfl

/-- Matrix component of `x * y` in `CHTGroup n R`. -/
@[simp] theorem mul_mat (x y : CHTGroup n R) :
    (x * y).mat = x.mat *
      (if x.parity then GeneralLinearGroup.scalar n y.mult * glInvTranspose n R y.mat else y.mat) :=
  rfl

/-- Multiplier component of `x * y` in `CHTGroup n R`. -/
@[simp] theorem mul_mult (x y : CHTGroup n R) : (x * y).mult = x.mult * y.mult := rfl

/-- Parity component of `x * y` in `CHTGroup n R`. -/
@[simp] theorem mul_parity (x y : CHTGroup n R) : (x * y).parity = bne x.parity y.parity := rfl

/-- Matrix component of `x⁻¹` in `CHTGroup n R`. -/
@[simp] theorem inv_mat (x : CHTGroup n R) :
    x⁻¹.mat =
      if x.parity then GeneralLinearGroup.scalar n x.mult⁻¹ * glInvTranspose n R x.mat⁻¹
      else x.mat⁻¹ := rfl

/-- Multiplier component of `x⁻¹` in `CHTGroup n R`. -/
@[simp] theorem inv_mult (x : CHTGroup n R) : x⁻¹.mult = x.mult⁻¹ := rfl

/-- Parity component of `x⁻¹` in `CHTGroup n R`. -/
@[simp] theorem inv_parity (x : CHTGroup n R) : x⁻¹.parity = x.parity := rfl

private theorem bne_assoc_bool : ∀ b₁ b₂ b₃ : Bool, bne (bne b₁ b₂) b₃ = bne b₁ (bne b₂ b₃) := by
  intro b₁ b₂ b₃
  cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

/-- Semidirect group structure on `CHTGroup n R`. -/
instance instGroup : Group (CHTGroup n R) where
  mul_assoc x y z := by
    rcases x with ⟨g₁, μ₁, b₁⟩
    rcases y with ⟨g₂, μ₂, b₂⟩
    rcases z with ⟨g₃, μ₃, b₃⟩
    apply CHTGroup.ext
    · cases b₁
      · cases b₂
        · simp [mul_assoc]
        · simp [mul_assoc]
      · cases b₂
        · simp only [mul_mat, mul_parity, Bool.bne_false, Bool.false_eq_true, ↓reduceIte, mul_mult,
            map_mul]
          rw [mul_assoc g₁]
          refine congrArg (g₁ * ·) ?_
          rw [mul_assoc, ← mul_assoc (glInvTranspose n R g₂),
            (GeneralLinearGroup.scalar_commute μ₃ (glInvTranspose n R g₂)).symm, mul_assoc,
            mul_assoc]
        · simp only [mul_mat, mul_parity, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true,
            mul_mult, map_mul, glInvTranspose_scalar, glInvTranspose_glInvTranspose]
          rw [mul_assoc g₁]
          refine congrArg (g₁ * ·) ?_
          symm
          rw [mul_assoc (GeneralLinearGroup.scalar n μ₂),
            ← mul_assoc (GeneralLinearGroup.scalar n μ₃),
            GeneralLinearGroup.scalar_commute μ₃ (glInvTranspose n R g₂),
            mul_assoc (glInvTranspose n R g₂), ← mul_assoc (GeneralLinearGroup.scalar n μ₃),
            ← map_mul (GeneralLinearGroup.scalar n) μ₃ μ₃⁻¹, mul_inv_cancel, map_one, one_mul,
            ← mul_assoc]
    · exact mul_assoc μ₁ μ₂ μ₃
    · exact bne_assoc_bool b₁ b₂ b₃
  one_mul x := by
    rcases x with ⟨g, μ, b⟩
    exact CHTGroup.ext (by simp) (by simp) (Bool.false_bne b)
  mul_one x := by
    rcases x with ⟨g, μ, b⟩
    refine CHTGroup.ext ?_ (by simp) (Bool.bne_false b)
    cases b
    · simp
    · simp
  inv_mul_cancel x := by
    rcases x with ⟨g, μ, b⟩
    refine CHTGroup.ext ?_ (inv_mul_cancel μ) (bne_self_eq_false b)
    cases b
    · simp
    · simp only [inv_mat, inv_parity, mul_mat, ↓reduceIte, one_mat]
      rw [mul_assoc, ← mul_assoc (glInvTranspose n R g⁻¹),
        (GeneralLinearGroup.scalar_commute μ (glInvTranspose n R g⁻¹)).symm, mul_assoc,
        ← map_mul (glInvTranspose n R) g⁻¹ g, inv_mul_cancel, map_one, mul_one,
        ← map_mul (GeneralLinearGroup.scalar n) μ⁻¹ μ, inv_mul_cancel, map_one]

variable (n R) in
/-- Distinguished odd involution $\mathfrak{j} = (1, 1, \mathrm{true})$ in `CHTGroup n R`. -/
@[expose] def jElem : CHTGroup n R :=
  ⟨1, 1, true⟩

/-- Matrix component of `jElem n R`. -/
@[simp] theorem jElem_mat : (jElem n R).mat = 1 := rfl

/-- Multiplier component of `jElem n R`. -/
@[simp] theorem jElem_mult : (jElem n R).mult = 1 := rfl

/-- Parity component of `jElem n R`. -/
@[simp] theorem jElem_parity : (jElem n R).parity = true := rfl

/-- $\mathfrak{j}^2 = 1$ in `CHTGroup n R`. -/
@[simp] theorem jElem_mul_self : jElem n R * jElem n R = 1 :=
  CHTGroup.ext (by simp) (by simp) rfl

/-- $\mathfrak{j}^{-1} = \mathfrak{j}$ in `CHTGroup n R`. -/
@[simp] theorem inv_jElem : (jElem n R)⁻¹ = jElem n R :=
  CHTGroup.ext (by simp) (by simp) rfl

/-- Group embedding $\iota_{\mathrm{GL}} : \mathrm{GL}_n(R) \to \mathcal{G}_n(R)$ sending $g$ to
$(g, 1, \mathrm{false})$. -/
@[expose] def ofGL : GeneralLinearGroup n R →* CHTGroup n R where
  toFun g := ⟨g, 1, false⟩
  map_one' := rfl
  map_mul' _ _ := CHTGroup.ext (by simp) (by simp) rfl

/-- Matrix component of `ofGL g`. -/
@[simp] theorem ofGL_mat (g : GeneralLinearGroup n R) : (ofGL g).mat = g := rfl

/-- Multiplier component of `ofGL g`. -/
@[simp] theorem ofGL_mult (g : GeneralLinearGroup n R) : (ofGL g).mult = 1 := rfl

/-- Parity component of `ofGL g`. -/
@[simp] theorem ofGL_parity (g : GeneralLinearGroup n R) : (ofGL g).parity = false := rfl

/-- Group embedding $\iota_0 : \mathrm{GL}_n(R) \times R^\times \to \mathcal{G}_n(R)$ sending
$(g, \mu)$ to $(g, \mu, \mathrm{false})$. -/
@[expose] def ofConnected : GeneralLinearGroup n R × Rˣ →* CHTGroup n R where
  toFun p := ⟨p.1, p.2, false⟩
  map_one' := rfl
  map_mul' _ _ := CHTGroup.ext (by simp) (by simp) rfl

/-- Semidirect conjugation relation
$\mathfrak{j}\,\iota_0(g, \mu)\,\mathfrak{j}^{-1} = \iota_0(\mu \theta(g), \mu)$. -/
theorem jElem_conj_ofConnected (g : GeneralLinearGroup n R) (μ : Rˣ) :
    jElem n R * ofConnected (g, μ) * (jElem n R)⁻¹ =
      ofConnected (GeneralLinearGroup.scalar n μ * glInvTranspose n R g, μ) := by
  rw [inv_jElem]
  exact CHTGroup.ext (by simp [ofConnected]) (by simp [ofConnected]) rfl

/-- The Clozel--Harris--Taylor multiplier homomorphism $\nu : \mathcal{G}_n(R) \to R^\times$,
sending $(g, \mu, \mathrm{false}) \mapsto \mu$ and $\mathfrak{j} \mapsto -1$. -/
@[expose] def multiplier : CHTGroup n R →* Rˣ where
  toFun x := if x.parity then -x.mult else x.mult
  map_one' := rfl
  map_mul' x y := by
    rcases x with ⟨g₁, μ₁, b₁⟩
    rcases y with ⟨g₂, μ₂, b₂⟩
    cases b₁
    · cases b₂
      · simp
      · simp [mul_neg]
    · cases b₂
      · simp [neg_mul]
      · simp

/-- Evaluation formula for `CHTGroup.multiplier`. -/
theorem multiplier_apply (x : CHTGroup n R) :
    multiplier x = if x.parity then -x.mult else x.mult := rfl

/-- Multiplier of $\mathfrak{j}$ is $-1$. -/
@[simp] theorem multiplier_jElem : multiplier (jElem n R) = -1 := by
  simp [multiplier_apply]

/-- Multiplier on $\iota_0(g, \mu)$ is $\mu$. -/
@[simp] theorem multiplier_ofConnected (g : GeneralLinearGroup n R) (μ : Rˣ) :
    multiplier (ofConnected (n := n) (g, μ)) = μ := (rfl)

/-- Multiplier on $\iota_{\mathrm{GL}}(g)$ is $1$. -/
@[simp] theorem multiplier_ofGL (g : GeneralLinearGroup n R) : multiplier (ofGL g) = 1 := (rfl)

/-- Recovering `x.mult` from `CHTGroup.multiplier x` and `x.parity`. -/
theorem mult_eq_of_multiplier (x : CHTGroup n R) :
    x.mult = if x.parity then -multiplier x else multiplier x := by
  rcases x with ⟨g, μ, b⟩
  cases b
  · simp [multiplier_apply]
  · simp [multiplier_apply]

/-- Component parity homomorphism $\pi_{\mathrm{par}} : \mathcal{G}_n(R) \to
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose] def parityHom : CHTGroup n R →* Multiplicative (ZMod 2) where
  toFun x := if x.parity then Multiplicative.ofAdd 1 else 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with ⟨g₁, μ₁, b₁⟩
    rcases y with ⟨g₂, μ₂, b₂⟩
    cases b₁
    · cases b₂
      · simp
      · simp
    · cases b₂
      · simp
      · simp only [mul_parity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← ofAdd_add]
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h11, ofAdd_zero]

/-- `parityHom x = 1` iff `x.parity = false`. -/
@[simp] theorem parityHom_eq_one_iff (x : CHTGroup n R) :
    parityHom x = 1 ↔ x.parity = false := by
  rcases x with ⟨g, μ, b⟩
  unfold parityHom
  cases b
  · simp
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, Bool.true_eq_false, iff_false]
    intro h
    exact one_ne_zero (congrArg Multiplicative.toAdd h)

/-- Functorial base-change homomorphism $\mathcal{G}_n(f) : \mathcal{G}_n(R) \to \mathcal{G}_n(S)$.
-/
@[expose] def map (f : R →+* S) : CHTGroup n R →* CHTGroup n S where
  toFun x := ⟨GeneralLinearGroup.map f x.mat, Units.map f.toMonoidHom x.mult, x.parity⟩
  map_one' := CHTGroup.ext (by simp) (by simp) rfl
  map_mul' x y := by
    rcases x with ⟨g₁, μ₁, b₁⟩
    rcases y with ⟨g₂, μ₂, b₂⟩
    refine CHTGroup.ext ?_ (map_mul (Units.map f.toMonoidHom) μ₁ μ₂) rfl
    cases b₁
    · simp
    · simp only [mul_mat, ↓reduceIte, map_mul, map_glInvTranspose]
      refine congrArg (GeneralLinearGroup.map f g₁ * ·)
        (congrArg (· * glInvTranspose n S (GeneralLinearGroup.map f g₂)) ?_)
      apply Units.ext
      ext i j
      simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · exact map_zero f

/-- Matrix component of `CHTGroup.map f x`. -/
@[simp] theorem map_mat (f : R →+* S) (x : CHTGroup n R) :
    (map f x).mat = GeneralLinearGroup.map f x.mat := rfl

/-- Multiplier component of `CHTGroup.map f x`. -/
@[simp] theorem map_mult (f : R →+* S) (x : CHTGroup n R) :
    (map f x).mult = Units.map f.toMonoidHom x.mult := rfl

/-- Parity component of `CHTGroup.map f x`. -/
@[simp] theorem map_parity (f : R →+* S) (x : CHTGroup n R) : (map f x).parity = x.parity := rfl

/-- `CHTGroup.map` sends the identity ring homomorphism to the identity group homomorphism. -/
@[simp] theorem map_id : map (n := n) (RingHom.id R) = MonoidHom.id (CHTGroup n R) := by
  ext x : 2
  · simp
  · simp
  · rfl

/-- `CHTGroup.map` respects composition of ring homomorphisms. -/
@[simp] theorem map_comp (f : R →+* S) (g : S →+* T) :
    map (n := n) (g.comp f) = (map g).comp (map f) := by
  ext x : 2
  · simp
  · rfl
  · rfl

/-- `CHTGroup.map f` commutes with `ofGL`. -/
@[simp] theorem map_ofGL (f : R →+* S) (g : GeneralLinearGroup n R) :
    map f (ofGL g) = ofGL (GeneralLinearGroup.map f g) :=
  CHTGroup.ext rfl (by simp) rfl

/-- `CHTGroup.map f` commutes with `CHTGroup.multiplier`. -/
@[simp] theorem multiplier_map (f : R →+* S) (x : CHTGroup n R) :
    multiplier (map f x) = Units.map f.toMonoidHom (multiplier x) := by
  rcases x with ⟨g, μ, b⟩
  cases b
  · simp [multiplier_apply]
  · simp only [map_parity, ↓reduceIte, multiplier_apply, map_mult]
    exact Units.ext (map_neg f μ.val).symm

end CHTGroup

variable (n R) in
/-- The connected subgroup $\mathcal{G}_n^0(R) = \ker(\pi_{\mathrm{par}})$ inside `CHTGroup n R`. -/
@[expose] def connectedCHTSubgroup : Subgroup (CHTGroup n R) :=
  (CHTGroup.parityHom (n := n) (R := R)).ker

/-- Membership in `connectedCHTSubgroup n R` is `x.parity = false`. -/
@[simp] theorem mem_connectedCHTSubgroup_iff {x : CHTGroup n R} :
    x ∈ connectedCHTSubgroup n R ↔ x.parity = false :=
  CHTGroup.parityHom_eq_one_iff x

variable (n R) in
/-- Canonical group isomorphism $\mathrm{GL}_n(R) \times R^\times \xrightarrow{\sim}
\mathcal{G}_n^0(R)$. -/
@[expose] def connectedCHTMulEquiv :
    (GeneralLinearGroup n R × Rˣ) ≃* connectedCHTSubgroup n R where
  toFun p := ⟨CHTGroup.ofConnected p, rfl⟩
  invFun x := (x.1.mat, x.1.mult)
  left_inv _ := rfl
  right_inv x := Subtype.ext <| CHTGroup.ext rfl rfl (mem_connectedCHTSubgroup_iff.mp x.2).symm
  map_mul' p₁ p₂ := Subtype.ext (map_mul CHTGroup.ofConnected p₁ p₂)

end CHTGroupDef

section CHTPullback

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  (n : Type*) [DecidableEq n] [Fintype n] {A' A'' A : ArtinLocalAlg Λ k}
  (f : A' ⟶ A) (g : A'' ⟶ A)

/-- Fiber-product subgroup $\mathcal{G}_n(A') \times_{\mathcal{G}_n(A)} \mathcal{G}_n(A'')$. -/
@[expose] def chtPullbackSubgroup :
    Subgroup (CHTGroup n A'.obj.left × CHTGroup n A''.obj.left) :=
  ((CHTGroup.map f.hom.left.hom.toRingHom).comp (MonoidHom.fst _ _)).eqLocus
    ((CHTGroup.map g.hom.left.hom.toRingHom).comp (MonoidHom.snd _ _))

section PullbackEquiv

variable (hg : Function.Surjective g.hom.left.hom)

/-- Group isomorphism $\mathcal{G}_n(A' \times_A A'') \simeq
\mathcal{G}_n(A') \times_{\mathcal{G}_n(A)} \mathcal{G}_n(A'')$. -/
@[expose] def chtPullbackMulEquiv :
    CHTGroup n (ArtinLocalAlg.pullback f g hg).obj.left ≃* chtPullbackSubgroup n f g where
  toFun x :=
    ⟨(CHTGroup.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom x,
      CHTGroup.map (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom x), by
      change CHTGroup.map f.hom.left.hom.toRingHom
          (CHTGroup.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom x) =
        CHTGroup.map g.hom.left.hom.toRingHom
          (CHTGroup.map (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom x)
      rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← CHTGroup.map_comp, ← CHTGroup.map_comp]
      exact congrArg (fun φ ↦ CHTGroup.map φ.hom.left.hom.toRingHom x)
        (ArtinLocalAlg.pullback_condition f g hg)⟩
  invFun p :=
    let u1 : GeneralLinearGroup (Fin 1) (ArtinLocalAlg.pullback f g hg).obj.left :=
      (glPullbackMulEquiv (Fin 1) f g hg).symm
        ⟨(GeneralLinearGroup.scalar (Fin 1) p.1.1.mult,
          GeneralLinearGroup.scalar (Fin 1) p.1.2.mult), by
          rw [mem_glPullbackSubgroup_iff]
          apply Units.ext
          apply Matrix.ext
          intro i j
          have hm : f.hom.left.hom p.1.1.mult.val = g.hom.left.hom p.1.2.mult.val :=
            congrArg (fun z : CHTGroup n A.obj.left ↦ z.mult.val) p.2
          rw [Subsingleton.elim i j]
          simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hm]⟩
    { mat := (glPullbackMulEquiv n f g hg).symm
        ⟨(p.1.1.mat, p.1.2.mat), mem_glPullbackSubgroup_iff.mpr (congrArg CHTGroup.mat p.2)⟩
      mult :=
        { val := u1.val 0 0
          inv := (u1⁻¹).val 0 0
          val_inv := by simpa [Matrix.mul_apply] using congrFun (congrFun u1.val_inv 0) 0
          inv_val := by simpa [Matrix.mul_apply] using congrFun (congrFun u1.inv_val 0) 0 }
      parity := p.1.1.parity }
  left_inv x := by
    apply CHTGroup.ext
    · apply (glPullbackMulEquiv n f g hg).injective
      rw [(glPullbackMulEquiv n f g hg).apply_symm_apply]
      exact Subtype.ext <| Prod.ext (glPullbackMulEquiv_apply_fst f g hg x.mat).symm
        (glPullbackMulEquiv_apply_snd f g hg x.mat).symm
    · apply Units.ext
      let s0 : GeneralLinearGroup (Fin 1) (ArtinLocalAlg.pullback f g hg).obj.left :=
        GeneralLinearGroup.scalar (Fin 1) x.mult
      have hs_fst : GeneralLinearGroup.map
            (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom s0 =
          GeneralLinearGroup.scalar (Fin 1)
            (Units.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.toMonoidHom
              x.mult) := by
        apply Units.ext
        apply Matrix.ext
        intro i j
        rw [Subsingleton.elim i j]
        simp [s0, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      have hs_snd : GeneralLinearGroup.map
            (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom s0 =
          GeneralLinearGroup.scalar (Fin 1)
            (Units.map (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.toMonoidHom
              x.mult) := by
        apply Units.ext
        apply Matrix.ext
        intro i j
        rw [Subsingleton.elim i j]
        simp [s0, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      change _ = s0.val 0 0
      refine congrArg (fun M : GeneralLinearGroup (Fin 1) _ ↦ M.val 0 0) ?_
      apply (glPullbackMulEquiv (Fin 1) f g hg).injective
      rw [(glPullbackMulEquiv (Fin 1) f g hg).apply_symm_apply]
      exact Subtype.ext <| Prod.ext
        (hs_fst.symm.trans (glPullbackMulEquiv_apply_fst (n := Fin 1) f g hg s0).symm)
        (hs_snd.symm.trans (glPullbackMulEquiv_apply_snd (n := Fin 1) f g hg s0).symm)
    · rfl
  right_inv p := by
    have hpar : p.1.1.parity = p.1.2.parity := congrArg CHTGroup.parity p.2
    have hsc : (GeneralLinearGroup.scalar (Fin 1) p.1.1.mult,
        GeneralLinearGroup.scalar (Fin 1) p.1.2.mult) ∈ glPullbackSubgroup (Fin 1) f g := by
      rw [mem_glPullbackSubgroup_iff]
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      have hm : f.hom.left.hom p.1.1.mult.val = g.hom.left.hom p.1.2.mult.val :=
        congrArg (fun z : CHTGroup n A.obj.left ↦ z.mult.val) p.2
      rw [Subsingleton.elim i j]
      simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hm]
    refine Subtype.ext <| Prod.ext ?_ ?_
    · refine CHTGroup.ext (map_pullbackFst_glPullbackMulEquiv_symm f g hg _) (Units.ext ?_) rfl
      have h1 := map_pullbackFst_glPullbackMulEquiv_symm (n := Fin 1) f g hg ⟨_, hsc⟩
      exact congrArg (fun M : GeneralLinearGroup (Fin 1) _ ↦ M.val 0 0) h1
    · refine CHTGroup.ext (map_pullbackSnd_glPullbackMulEquiv_symm f g hg _) (Units.ext ?_) hpar
      have h2 := map_pullbackSnd_glPullbackMulEquiv_symm (n := Fin 1) f g hg ⟨_, hsc⟩
      exact congrArg (fun M : GeneralLinearGroup (Fin 1) _ ↦ M.val 0 0) h2
  map_mul' x₁ x₂ := Subtype.ext <| Prod.ext (map_mul _ x₁ x₂) (map_mul _ x₁ x₂)

/-- First component of `chtPullbackMulEquiv n f g hg x`. -/
@[simp] theorem chtPullbackMulEquiv_apply_fst
    (x : CHTGroup n (ArtinLocalAlg.pullback f g hg).obj.left) :
    (chtPullbackMulEquiv n f g hg x).1.1 =
      CHTGroup.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom x := (rfl)

/-- Second component of `chtPullbackMulEquiv n f g hg x`. -/
@[simp] theorem chtPullbackMulEquiv_apply_snd
    (x : CHTGroup n (ArtinLocalAlg.pullback f g hg).obj.left) :
    (chtPullbackMulEquiv n f g hg x).1.2 =
      CHTGroup.map (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom x := (rfl)

/-- First projection of `(chtPullbackMulEquiv n f g hg).symm p`. -/
@[simp] theorem map_pullbackFst_chtPullbackMulEquiv_symm (p : chtPullbackSubgroup n f g) :
    CHTGroup.map ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom : _ →+* _)
      ((chtPullbackMulEquiv n f g hg).symm p) = p.1.1 := by
  change (chtPullbackMulEquiv n f g hg ((chtPullbackMulEquiv n f g hg).symm p)).1.1 = p.1.1
  exact congrArg (fun q : chtPullbackSubgroup n f g ↦ q.1.1)
    ((chtPullbackMulEquiv n f g hg).apply_symm_apply p)

/-- Second projection of `(chtPullbackMulEquiv n f g hg).symm p`. -/
@[simp] theorem map_pullbackSnd_chtPullbackMulEquiv_symm (p : chtPullbackSubgroup n f g) :
    CHTGroup.map ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom : _ →+* _)
      ((chtPullbackMulEquiv n f g hg).symm p) = p.1.2 := by
  change (chtPullbackMulEquiv n f g hg ((chtPullbackMulEquiv n f g hg).symm p)).1.2 = p.1.2
  exact congrArg (fun q : chtPullbackSubgroup n f g ↦ q.1.2)
    ((chtPullbackMulEquiv n f g hg).apply_symm_apply p)

end PullbackEquiv

end CHTPullback

/-! ### 2. Polarized Adjoint Action and Centralizer Rigidity -/

section PolarizedAdjoint

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- The Clozel--Harris--Taylor adjoint action of `CHTGroup n R` on `Matrix n n R`:
`if x.parity then -(x.mat.val * Xᵀ * x.mat⁻¹.val) else x.mat.val * X * x.mat⁻¹.val`. -/
@[expose] def chtAdjointAction (x : CHTGroup n R) (X : Matrix n n R) : Matrix n n R :=
  if x.parity then -(x.mat.val * Xᵀ * x.mat⁻¹.val) else x.mat.val * X * x.mat⁻¹.val

/-- Formula for `chtAdjointAction` on even elements. -/
@[simp] theorem chtAdjointAction_of_parity_false {x : CHTGroup n R} (hx : x.parity = false)
    (X : Matrix n n R) :
    chtAdjointAction x X = x.mat.val * X * x.mat⁻¹.val := by
  simp [chtAdjointAction, hx]

/-- Formula for `chtAdjointAction` on odd elements. -/
@[simp] theorem chtAdjointAction_of_parity_true {x : CHTGroup n R} (hx : x.parity = true)
    (X : Matrix n n R) :
    chtAdjointAction x X = -(x.mat.val * Xᵀ * x.mat⁻¹.val) := by
  simp [chtAdjointAction, hx]

private theorem diag_const_mul (c : R) (A : Matrix n n R) :
    (Matrix.diagonal fun _ ↦ c) * A = c • A := by
  ext i j
  simp

/-- Genuine left `DistribMulAction` of `CHTGroup n R` on `Matrix n n R` via `chtAdjointAction`. -/
scoped instance instDistribMulActionCHTGroupMatrix :
    DistribMulAction (CHTGroup n R) (Matrix n n R) where
  smul := chtAdjointAction
  one_smul X := by
    change chtAdjointAction 1 X = X
    simp [chtAdjointAction]
  mul_smul x y X := by
    change chtAdjointAction (x * y) X = chtAdjointAction x (chtAdjointAction y X)
    rcases x with ⟨g₁, μ₁, b₁⟩
    rcases y with ⟨g₂, μ₂, b₂⟩
    cases b₁
    · cases b₂
      · simp [chtAdjointAction, mul_inv_rev, Matrix.mul_assoc]
      · simp [chtAdjointAction, mul_inv_rev, Matrix.mul_assoc]
    · cases b₂
      · simp only [chtAdjointAction, CHTGroup.mul_parity, CHTGroup.mul_mat, Bool.bne_false,
          ↓reduceIte, Bool.false_eq_true, mul_inv_rev, Units.val_mul, val_glInvTranspose,
          val_inv_glInvTranspose, ← map_inv (GeneralLinearGroup.scalar n) μ₂,
          GeneralLinearGroup.coe_scalar]
        have htr : (g₂.val * X * g₂⁻¹.val)ᵀ = g₂⁻¹.valᵀ * Xᵀ * g₂.valᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [htr]
        simp [Matrix.scalar_apply, diag_const_mul, smul_smul, Matrix.mul_assoc]
      · simp only [chtAdjointAction, CHTGroup.mul_parity, CHTGroup.mul_mat, bne_self_eq_false,
          ↓reduceIte, Bool.false_eq_true, mul_inv_rev, Units.val_mul, val_glInvTranspose,
          val_inv_glInvTranspose, ← map_inv (GeneralLinearGroup.scalar n) μ₂,
          GeneralLinearGroup.coe_scalar, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
          neg_neg]
        have htr : (g₂.val * Xᵀ * g₂⁻¹.val)ᵀ = g₂⁻¹.valᵀ * X * g₂.valᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        rw [htr]
        simp [Matrix.scalar_apply, diag_const_mul, smul_smul, Matrix.mul_assoc]
  smul_zero x := by
    rcases x with ⟨g, μ, b⟩
    change chtAdjointAction ⟨g, μ, b⟩ 0 = 0
    cases b
    · simp [chtAdjointAction]
    · simp [chtAdjointAction]
  smul_add x X Y := by
    rcases x with ⟨g, μ, b⟩
    change chtAdjointAction ⟨g, μ, b⟩ (X + Y) =
      chtAdjointAction ⟨g, μ, b⟩ X + chtAdjointAction ⟨g, μ, b⟩ Y
    cases b
    · simp [chtAdjointAction, Matrix.mul_add, Matrix.add_mul]
    · simp [chtAdjointAction, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add_rev,
        add_comm]

/-- `chtAdjointAction` commutes with `R`-scalar multiplication on `Matrix n n R`. -/
scoped instance instSMulCommClassCHTGroupMatrix :
    SMulCommClass (CHTGroup n R) R (Matrix n n R) where
  smul_comm x c X := by
    rcases x with ⟨g, μ, b⟩
    change chtAdjointAction ⟨g, μ, b⟩ (c • X) = c • chtAdjointAction ⟨g, μ, b⟩ X
    cases b
    · simp [chtAdjointAction]
    · simp [chtAdjointAction]

/-- Dual-number conjugation identity inside `CHTGroup n (DualNumber R)`: conjugating
`ofGL (oneAddEps X)` by `CHTGroup.map inlHom x` produces `ofGL (oneAddEps (chtAdjointAction x X))`.
-/
theorem CHTGroup.map_inlHom_mul_ofGL_oneAddEps_mul_inv (x : CHTGroup n R) (X : Matrix n n R) :
    CHTGroup.map (S := DualNumber R) (TrivSqZeroExt.inlHom R R) x *
        CHTGroup.ofGL (R := DualNumber R) (GeneralLinearGroup.oneAddEps X) *
        (CHTGroup.map (S := DualNumber R) (TrivSqZeroExt.inlHom R R) x)⁻¹ =
      CHTGroup.ofGL (R := DualNumber R)
        (GeneralLinearGroup.oneAddEps (chtAdjointAction x X)) := by
  let ι : R →+* DualNumber R := TrivSqZeroExt.inlHom R R
  rw [← map_inv (CHTGroup.map ι) x]
  rcases x with ⟨g, μ, b⟩
  have hθ : glInvTranspose n (DualNumber R) (GeneralLinearGroup.oneAddEps X) =
      GeneralLinearGroup.oneAddEps (-Xᵀ) := by
    apply Units.ext
    rw [val_glInvTranspose, GeneralLinearGroup.val_inv_oneAddEps, GeneralLinearGroup.val_oneAddEps,
      Matrix.transpose_sub, Matrix.transpose_one, sub_eq_add_neg]
    congr 1
    ext i j
    · simp [Matrix.transpose_apply]
    · rw [Matrix.neg_apply, Matrix.transpose_apply, Matrix.map_apply, snd_neg, snd_inr,
        Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, snd_inr]
  apply CHTGroup.ext
  · cases b
    · simp only [CHTGroup.map_parity, CHTGroup.ofGL_parity, CHTGroup.mul_mat, CHTGroup.mul_parity,
        CHTGroup.inv_mat, CHTGroup.map_mat, Bool.bne_false, Bool.false_eq_true, ↓reduceIte,
        CHTGroup.ofGL_mat, chtAdjointAction]
      exact GeneralLinearGroup.map_inlHom_mul_oneAddEps_mul_inv g X
    · simp only [CHTGroup.map_parity, CHTGroup.ofGL_parity, CHTGroup.mul_mat, CHTGroup.mul_parity,
        CHTGroup.inv_mat, CHTGroup.map_mat, CHTGroup.map_mult, CHTGroup.ofGL_mult, Bool.bne_false,
        ↓reduceIte, map_one, one_mul, hθ, CHTGroup.ofGL_mat, chtAdjointAction, map_mul,
        map_glInvTranspose, glInvTranspose_glInvTranspose]
      have hsc_map : GeneralLinearGroup.map ι (GeneralLinearGroup.scalar n μ⁻¹) =
          GeneralLinearGroup.scalar n (Units.map ι.toMonoidHom μ⁻¹) := by
        apply Units.ext
        apply Matrix.ext
        intro i j
        simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs
        · rfl
        · exact map_zero ι
      rw [hsc_map, glInvTranspose_scalar]
      have hsc : GeneralLinearGroup.scalar n
            (Units.map ι.toMonoidHom
              ({ mat := g, mult := μ, parity := true } : CHTGroup n R)⁻¹.mult) *
          (GeneralLinearGroup.scalar n (Units.map ι.toMonoidHom μ⁻¹)⁻¹ *
            GeneralLinearGroup.map ι g⁻¹) =
          GeneralLinearGroup.map ι g⁻¹ := by
        simp only [CHTGroup.inv_mult]
        rw [← mul_assoc, ← map_mul (GeneralLinearGroup.scalar n), mul_inv_cancel, map_one, one_mul]
      rw [hsc, map_inv]
      exact (GeneralLinearGroup.map_inlHom_mul_oneAddEps_mul_inv g (-Xᵀ)).trans
        (by rw [Matrix.mul_neg, Matrix.neg_mul])
  · cases b
    · simp only [CHTGroup.mul_mult, CHTGroup.ofGL_mult, mul_one, CHTGroup.map_mult,
        CHTGroup.inv_mult, map_inv]
      exact mul_inv_cancel _
    · simp only [CHTGroup.mul_mult, CHTGroup.ofGL_mult, mul_one, CHTGroup.map_mult,
        CHTGroup.inv_mult, map_inv]
      exact mul_inv_cancel _
  · cases b
    · rfl
    · rfl

/-- The polarized adjoint $R$-module $\mathrm{ad}(r_0)$ of a homomorphism
`r₀ : Γ →* CHTGroup n R` ($M_n(R)$ equipped with `γ • X = chtAdjointAction (r₀ γ) X`). -/
@[ext] structure PolarizedAdjointModule {Γ : Type*} [Group Γ] (r₀ : Γ →* CHTGroup n R) where
  /-- Construct an element of `PolarizedAdjointModule r₀` from an $n \times n$ matrix. -/
  ofMatrix ::
  /-- Underlying matrix in $M_n(R)$. -/
  toMatrix : Matrix n n R

namespace PolarizedAdjointModule

variable {Γ : Type*} [Group Γ]

/-- Underlying matrix of `PolarizedAdjointModule.ofMatrix X`. -/
@[simp] theorem toMatrix_ofMatrix {r₀ : Γ →* CHTGroup n R} (X : Matrix n n R) :
    (ofMatrix (r₀ := r₀) X).toMatrix = X := rfl

/-- Eta rule for `PolarizedAdjointModule`. -/
@[simp] theorem ofMatrix_toMatrix {r₀ : Γ →* CHTGroup n R} (x : PolarizedAdjointModule r₀) :
    ofMatrix x.toMatrix = x := rfl

/-- Pointwise additive commutative group structure on `PolarizedAdjointModule r₀`. -/
instance instAddCommGroup (r₀ : Γ →* CHTGroup n R) :
    AddCommGroup (PolarizedAdjointModule r₀) where
  zero := ⟨0⟩
  add x y := ⟨x.toMatrix + y.toMatrix⟩
  neg x := ⟨-x.toMatrix⟩
  sub x y := ⟨x.toMatrix - y.toMatrix⟩
  nsmul m x := ⟨m • x.toMatrix⟩
  zsmul m x := ⟨m • x.toMatrix⟩
  add_assoc _ _ _ := PolarizedAdjointModule.ext (add_assoc _ _ _)
  zero_add _ := PolarizedAdjointModule.ext (zero_add _)
  add_zero _ := PolarizedAdjointModule.ext (add_zero _)
  nsmul_zero _ := PolarizedAdjointModule.ext (zero_smul ℕ _)
  nsmul_succ _ _ := PolarizedAdjointModule.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := PolarizedAdjointModule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := PolarizedAdjointModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := PolarizedAdjointModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := PolarizedAdjointModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := PolarizedAdjointModule.ext (neg_add_cancel _)
  add_comm _ _ := PolarizedAdjointModule.ext (add_comm _ _)

/-- Entrywise $R$-module structure on `PolarizedAdjointModule r₀`. -/
instance instModule (r₀ : Γ →* CHTGroup n R) :
    Module R (PolarizedAdjointModule r₀) where
  smul c x := ⟨c • x.toMatrix⟩
  one_smul _ := PolarizedAdjointModule.ext (one_smul R _)
  mul_smul _ _ _ := PolarizedAdjointModule.ext (mul_smul _ _ _)
  smul_zero _ := PolarizedAdjointModule.ext (smul_zero _)
  smul_add _ _ _ := PolarizedAdjointModule.ext (smul_add _ _ _)
  add_smul _ _ _ := PolarizedAdjointModule.ext (add_smul _ _ _)
  zero_smul _ := PolarizedAdjointModule.ext (zero_smul R _)

/-- Left distributive `Γ`-action on `PolarizedAdjointModule r₀` via `chtAdjointAction ∘ r₀`. -/
instance instDistribMulAction (r₀ : Γ →* CHTGroup n R) :
    DistribMulAction Γ (PolarizedAdjointModule r₀) where
  smul γ x := ⟨chtAdjointAction (r₀ γ) x.toMatrix⟩
  one_smul x := PolarizedAdjointModule.ext <| by
    change (r₀ 1) • x.toMatrix = x.toMatrix
    rw [map_one, one_smul]
  mul_smul γ₁ γ₂ x := PolarizedAdjointModule.ext <| by
    change (r₀ (γ₁ * γ₂)) • x.toMatrix = (r₀ γ₁) • ((r₀ γ₂) • x.toMatrix)
    rw [map_mul, mul_smul]
  smul_zero γ := PolarizedAdjointModule.ext <| smul_zero (r₀ γ)
  smul_add γ x y := PolarizedAdjointModule.ext <| smul_add (r₀ γ) x.toMatrix y.toMatrix

/-- The `Γ`-action on `PolarizedAdjointModule r₀` commutes with `R`-scalar multiplication. -/
@[expose] instance instSMulCommClass (r₀ : Γ →* CHTGroup n R) :
    SMulCommClass Γ R (PolarizedAdjointModule r₀) where
  smul_comm γ c x := PolarizedAdjointModule.ext <| smul_comm (r₀ γ) c x.toMatrix

/-- Underlying matrix of `0 : PolarizedAdjointModule r₀`. -/
@[simp] theorem toMatrix_zero {r₀ : Γ →* CHTGroup n R} :
    (0 : PolarizedAdjointModule r₀).toMatrix = 0 := rfl

/-- Underlying matrix of `x + y` in `PolarizedAdjointModule r₀`. -/
@[simp] theorem toMatrix_add {r₀ : Γ →* CHTGroup n R} (x y : PolarizedAdjointModule r₀) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl

/-- Underlying matrix of `-x` in `PolarizedAdjointModule r₀`. -/
@[simp] theorem toMatrix_neg {r₀ : Γ →* CHTGroup n R} (x : PolarizedAdjointModule r₀) :
    (-x).toMatrix = -x.toMatrix := rfl

/-- Underlying matrix of `x - y` in `PolarizedAdjointModule r₀`. -/
@[simp] theorem toMatrix_sub {r₀ : Γ →* CHTGroup n R} (x y : PolarizedAdjointModule r₀) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl

/-- Underlying matrix of `c • x` (`c : R`) in `PolarizedAdjointModule r₀`. -/
theorem toMatrix_smul {r₀ : Γ →* CHTGroup n R} (c : R) (x : PolarizedAdjointModule r₀) :
    (c • x).toMatrix = c • x.toMatrix := rfl

/-- Underlying matrix of `γ • x` (`γ : Γ`) in `PolarizedAdjointModule r₀`. -/
theorem smul_toMatrix {r₀ : Γ →* CHTGroup n R} (γ : Γ) (x : PolarizedAdjointModule r₀) :
    (γ • x).toMatrix = chtAdjointAction (r₀ γ) x.toMatrix := rfl

end PolarizedAdjointModule

section CentralizerCriteria

variable {Γ : Type uG} [Group Γ]

/-- A polarized representation `r₀ : Γ →* CHTGroup n R` has *trivial polarized centralizer* if
every matrix `X : Matrix n n R` fixed by `chtAdjointAction (r₀ γ)` for all `γ : Γ` equals `0`. -/
@[expose] def PolarizedCentralizerTrivial (r₀ : Γ →* CHTGroup n R) : Prop :=
  ∀ X : Matrix n n R, (∀ γ : Γ, chtAdjointAction (r₀ γ) X = X) → X = 0

/-- Unfolding iff for `PolarizedCentralizerTrivial`. -/
theorem polarizedCentralizerTrivial_iff {r₀ : Γ →* CHTGroup n R} :
    PolarizedCentralizerTrivial r₀ ↔
      ∀ X : Matrix n n R, (∀ γ : Γ, chtAdjointAction (r₀ γ) X = X) → X = 0 := Iff.rfl

/-- `PolarizedCentralizerTrivial r₀` holds iff the invariant submodule
`fixedPointsSubmodule R Γ (PolarizedAdjointModule r₀)` is `⊥`. -/
theorem polarizedCentralizerTrivial_iff_fixedPointsSubmodule_eq_bot (r₀ : Γ →* CHTGroup n R) :
    PolarizedCentralizerTrivial r₀ ↔
      NumberTheory.fixedPointsSubmodule R Γ (PolarizedAdjointModule r₀) = ⊥ := by
  rw [eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h X hX ↦ ?_⟩
  · rw [Submodule.mem_bot]
    exact PolarizedAdjointModule.ext (h x.toMatrix fun γ ↦
      congrArg PolarizedAdjointModule.toMatrix (hx γ))
  · have hmem : (⟨X⟩ : PolarizedAdjointModule r₀) ∈
        NumberTheory.fixedPointsSubmodule R Γ (PolarizedAdjointModule r₀) :=
      fun γ ↦ PolarizedAdjointModule.ext (hX γ)
    have hbot := h hmem
    rw [Submodule.mem_bot] at hbot
    exact congrArg PolarizedAdjointModule.toMatrix hbot

/-- The even subgroup $\Gamma^+ = \ker(\pi_{\mathrm{par}} \circ r_0)$ of $\Gamma$. -/
@[expose] def evenSubgroup (r₀ : Γ →* CHTGroup n R) : Subgroup Γ :=
  (CHTGroup.parityHom.comp r₀).ker

/-- Membership in `evenSubgroup r₀` is `(r₀ γ).parity = false`. -/
@[simp] theorem mem_evenSubgroup_iff {r₀ : Γ →* CHTGroup n R} {γ : Γ} :
    γ ∈ evenSubgroup r₀ ↔ (r₀ γ).parity = false :=
  CHTGroup.parityHom_eq_one_iff (r₀ γ)

/-- Induced linear representation $r_0^+ : \Gamma^+ \to \mathrm{GL}_n(R)$ on `evenSubgroup r₀`. -/
@[expose] def evenRep (r₀ : Γ →* CHTGroup n R) : evenSubgroup r₀ →* GeneralLinearGroup n R where
  toFun γ := (r₀ γ.1).mat
  map_one' := by
    change (r₀ 1).mat = 1
    rw [map_one]
    rfl
  map_mul' γ₁ γ₂ := by
    have h₁ : (r₀ γ₁.1).parity = false := mem_evenSubgroup_iff.mp γ₁.2
    change (r₀ (γ₁.1 * γ₂.1)).mat = (r₀ γ₁.1).mat * (r₀ γ₂.1).mat
    rw [map_mul, CHTGroup.mul_mat, h₁]
    simp

/-- Evaluation of `evenRep r₀`. -/
@[simp] theorem evenRep_apply (r₀ : Γ →* CHTGroup n R) (γ : evenSubgroup r₀) :
    evenRep r₀ γ = (r₀ γ.1).mat := rfl

/-- Over a field `k` with `n` nonempty, if `evenRep r₀` has scalar centralizer and `r₀` admits an
odd element, then every `C : GL n k` centralizing `r₀` via `CHTGroup.ofGL` satisfies
`C = 1 ∨ C = -1`. -/
theorem mem_pm_one_of_ofGL_conj_eq_self {k : Type*} [Field k] [Nonempty n]
    {r₀ : Γ →* CHTGroup n k} (hscal : HasScalarCentralizer (evenRep r₀))
    (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) {C : GeneralLinearGroup n k}
    (hC : ∀ γ : Γ, CHTGroup.ofGL C * r₀ γ * (CHTGroup.ofGL C)⁻¹ = r₀ γ) :
    C = 1 ∨ C = -1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hcomm : ∀ γ : evenSubgroup r₀, (evenRep r₀ γ : Matrix n n k) * C.val =
      C.val * (evenRep r₀ γ : Matrix n n k) := fun γ ↦ by
    have hγ := congrArg CHTGroup.mat (hC γ.1)
    have hpar : (r₀ γ.1).parity = false := mem_evenSubgroup_iff.mp γ.2
    rw [← map_inv CHTGroup.ofGL C] at hγ
    simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
      hpar, Bool.bne_false, Bool.false_eq_true, ↓reduceIte] at hγ
    exact (congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hγ)).symm
  obtain ⟨c, hc⟩ := hasScalarCentralizer_iff.mp hscal C.val hcomm
  obtain ⟨γ₀, hγ₀⟩ := hodd
  have h0 : C * (r₀ γ₀).mat * C = (r₀ γ₀).mat := by
    have h0' := congrArg CHTGroup.mat (hC γ₀)
    rw [← map_inv CHTGroup.ofGL C] at h0'
    simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
      CHTGroup.ofGL_mult, hγ₀, Bool.false_bne, Bool.false_eq_true, ↓reduceIte, map_one,
      one_mul] at h0'
    have htheta : glInvTranspose n k C⁻¹ = C := by
      apply Units.ext
      rw [val_glInvTranspose, inv_inv, hc]
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]
    rwa [htheta] at h0'
  have hcomm_C : C * (r₀ γ₀).mat * C = (C * C) * (r₀ γ₀).mat := by
    apply Units.ext
    simp only [Units.val_mul, hc]
    rw [Matrix.mul_assoc, ← Matrix.scalar_comm c (Commute.all c) (r₀ γ₀).mat.val,
      ← Matrix.mul_assoc]
  have hCC : C * C = 1 := by
    have hsq_mat : C * (r₀ γ₀).mat * C * ((r₀ γ₀).mat)⁻¹ = 1 := by rw [h0, mul_inv_cancel]
    rwa [hcomm_C, mul_assoc, mul_inv_cancel, mul_one] at hsq_mat
  have hc2 : c ^ 2 = 1 := by
    have hii := congrArg (fun M : GeneralLinearGroup n k ↦ (M : Matrix n n k) i₀ i₀) hCC
    simpa [pow_two, Units.val_mul, hc] using hii
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · exact Or.inl (Units.ext (by simpa using hc))
  · refine Or.inr (Units.ext ?_)
    rw [hc, map_neg, map_one]
    rfl

/-- Over a field `k` with `(2 : k) ≠ 0` and `n` nonempty, if `evenRep r₀` has scalar centralizer
and `r₀` admits an element of odd parity, then `PolarizedCentralizerTrivial r₀` holds. -/
theorem polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep {k : Type*} [Field k]
    [Nonempty n] (h2 : (2 : k) ≠ 0) {r₀ : Γ →* CHTGroup n k}
    (hscal : HasScalarCentralizer (evenRep r₀)) (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) :
    PolarizedCentralizerTrivial r₀ := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro X hX
  have hcomm : ∀ γ : evenSubgroup r₀, (evenRep r₀ γ : Matrix n n k) * X =
      X * (evenRep r₀ γ : Matrix n n k) := fun γ ↦ by
    have hγ := hX γ.1
    rw [chtAdjointAction_of_parity_false (mem_evenSubgroup_iff.mp γ.2)] at hγ
    simpa [Matrix.mul_assoc] using congrArg (· * (r₀ γ.1).mat.val) hγ
  obtain ⟨c, rfl⟩ := hasScalarCentralizer_iff.mp hscal X hcomm
  obtain ⟨γ₀, hγ₀⟩ := hodd
  have h0 := hX γ₀
  rw [chtAdjointAction_of_parity_true hγ₀] at h0
  have htr : (Matrix.scalar n c)ᵀ = Matrix.scalar n c := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]
  rw [htr, ← Matrix.scalar_comm c (Commute.all c) (r₀ γ₀).mat.val,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h0
  have hii := congrFun (congrFun h0 i₀) i₀
  simp only [Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hii
  have h2c : (2 : k) * c = 0 := by linear_combination -hii
  rcases mul_eq_zero.mp h2c with h2z | rfl
  · exact False.elim (h2 h2z)
  · exact map_zero (Matrix.scalar n)

end CentralizerCriteria

end PolarizedAdjoint

/-! ### 3. Concrete Polarized Group Representations and Centralizer Sharpness -/

section ConcretePolarizedReps

/-- Polarized involution representation `Multiplicative (ZMod 2) →* CHTGroup n R` sending `1` to `1`
and the nontrivial element to `CHTGroup.jElem n R`. -/
@[expose] def zmodTwoJRep (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* CHTGroup n R where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else CHTGroup.jElem n R
  map_one' := rfl
  map_mul' g₁ g₂ := by
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then 1 else
        CHTGroup.jElem n R) =
      (if Multiplicative.toAdd g₁ = 0 then 1 else CHTGroup.jElem n R) *
        (if Multiplicative.toAdd g₂ = 0 then 1 else CHTGroup.jElem n R)
    generalize Multiplicative.toAdd g₁ = a
    generalize Multiplicative.toAdd g₂ = b
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases hcases a with rfl | rfl
    · rcases hcases b with rfl | rfl
      · simp
      · simp [h10]
    · rcases hcases b with rfl | rfl
      · simp [h10]
      · rw [h11]
        simp [h10]

/-- Evaluation of `zmodTwoJRep n R`. -/
theorem zmodTwoJRep_apply (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]
    (g : Multiplicative (ZMod 2)) :
    zmodTwoJRep n R g = if Multiplicative.toAdd g = 0 then 1 else CHTGroup.jElem n R := rfl

/-- `zmodTwoJRep n R` sends `Multiplicative.ofAdd 1` to `CHTGroup.jElem n R`. -/
@[simp] theorem zmodTwoJRep_ofAdd_one (n : Type*) [DecidableEq n] [Fintype n]
    (R : Type*) [CommRing R] :
    zmodTwoJRep n R (Multiplicative.ofAdd 1) = CHTGroup.jElem n R := by
  have hne : (1 : ZMod 2) ≠ 0 := one_ne_zero
  simp [zmodTwoJRep, hne]

/-- Over any field `k` with `(2 : k) ≠ 0`, `zmodTwoJRep (Fin 1) k` satisfies
`PolarizedCentralizerTrivial`. -/
theorem polarizedCentralizerTrivial_zmodTwoJRep {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    PolarizedCentralizerTrivial (zmodTwoJRep (Fin 1) k) := by
  intro X hX
  have h1 := hX (Multiplicative.ofAdd 1)
  rw [zmodTwoJRep_ofAdd_one, chtAdjointAction_of_parity_true rfl, CHTGroup.jElem_mat, inv_one,
    GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h00 := congrFun (congrFun h1 0) 0
  simp only [Matrix.neg_apply, Matrix.transpose_apply] at h00
  have h2x : (2 : k) * X 0 0 = 0 := by linear_combination -h00
  exact (mul_eq_zero.mp h2x).resolve_left h2

/-- Concrete rank-one `PolarizedCentralizerTrivial` producer over `ℚ`. -/
theorem polarizedCentralizerTrivial_zmodTwoJRep_rat :
    PolarizedCentralizerTrivial (zmodTwoJRep (Fin 1) ℚ) :=
  polarizedCentralizerTrivial_zmodTwoJRep two_ne_zero

/-- Quarter-turn orthogonal matrix $\begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix}$ in
`GL (Fin 2) R`. -/
@[expose] def rot90GL (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  inv := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]

/-- Reflection orthogonal matrix $\begin{psmallmatrix} 1 & 0 \\ 0 & -1 \end{psmallmatrix}$ in
`GL (Fin 2) R`. -/
@[expose] def reflGL (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)
  inv := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
    · fin_cases j
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]

private theorem reflGL_mul_self (R : Type*) [CommRing R] : reflGL R * reflGL R = 1 :=
  Units.ext (reflGL R).val_inv

private theorem rot90GL_zpow_mul_reflGL (R : Type*) [CommRing R] (m : ℤ) :
    rot90GL R ^ m * reflGL R = reflGL R * rot90GL R ^ (-m) := by
  have sinv : (reflGL R)⁻¹ = reflGL R := Units.ext rfl
  have h1 : reflGL R * rot90GL R * (reflGL R)⁻¹ = (rot90GL R)⁻¹ := by
    rw [sinv]
    apply Units.ext
    ext i j
    fin_cases i
    · fin_cases j
      · simp [reflGL, rot90GL, Matrix.mul_apply]
      · simp [reflGL, rot90GL, Matrix.mul_apply]
    · fin_cases j
      · simp [reflGL, rot90GL, Matrix.mul_apply]
      · simp [reflGL, rot90GL, Matrix.mul_apply]
  have hz : (MulAut.conj (reflGL R)) (rot90GL R ^ m) = ((rot90GL R)⁻¹) ^ m := by
    rw [map_zpow, MulAut.conj_apply, h1]
  rw [MulAut.conj_apply, inv_zpow, ← zpow_neg, sinv] at hz
  have hmul := congrArg (reflGL R * ·) hz
  rw [← mul_assoc, ← mul_assoc, reflGL_mul_self, one_mul] at hmul
  exact hmul

/-- Two-dimensional orthogonal representation of the infinite dihedral group `DihedralGroup 0`
into `GL (Fin 2) R`. -/
@[expose] def dihedralGLRep (R : Type*) [CommRing R] :
    DihedralGroup 0 →* GeneralLinearGroup (Fin 2) R where
  toFun :=
    let e : ZMod 0 →+ ℤ := AddMonoidHom.id ℤ
    fun d ↦ match d with
      | .r i => rot90GL R ^ (e i)
      | .sr i => reflGL R * rot90GL R ^ (e i)
  map_one' := by
    change rot90GL R ^ (0 : ℤ) = 1
    exact zpow_zero _
  map_mul' x y := by
    let e : ZMod 0 →+ ℤ := AddMonoidHom.id ℤ
    rcases x with i | i
    · rcases y with j | j
      · change rot90GL R ^ (e i + e j) = rot90GL R ^ (e i) * rot90GL R ^ (e j)
        exact zpow_add (rot90GL R) (e i) (e j)
      · change reflGL R * rot90GL R ^ (e j - e i) =
          rot90GL R ^ (e i) * (reflGL R * rot90GL R ^ (e j))
        rw [← mul_assoc, rot90GL_zpow_mul_reflGL, mul_assoc, ← zpow_add, neg_add_eq_sub]
    · rcases y with j | j
      · change reflGL R * rot90GL R ^ (e i + e j) =
          (reflGL R * rot90GL R ^ (e i)) * rot90GL R ^ (e j)
        rw [mul_assoc, ← zpow_add]
      · change rot90GL R ^ (e j - e i) =
          (reflGL R * rot90GL R ^ (e i)) * (reflGL R * rot90GL R ^ (e j))
        rw [mul_assoc (reflGL R), ← mul_assoc (rot90GL R ^ (e i)), rot90GL_zpow_mul_reflGL,
          mul_assoc (reflGL R) (rot90GL R ^ (-e i)), ← mul_assoc (reflGL R) (reflGL R),
          reflGL_mul_self, one_mul, ← zpow_add, neg_add_eq_sub]

private theorem glInvTranspose_dihedralGLRep (R : Type*) [CommRing R] (d : DihedralGroup 0) :
    glInvTranspose (Fin 2) R (dihedralGLRep R d) = dihedralGLRep R d := by
  let e : ZMod 0 →+ ℤ := AddMonoidHom.id ℤ
  have hrot : glInvTranspose (Fin 2) R (rot90GL R) = rot90GL R := by
    apply Units.ext
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have hrefl : glInvTranspose (Fin 2) R (reflGL R) = reflGL R := by
    apply Units.ext
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  rcases d with i | i
  · change glInvTranspose (Fin 2) R (rot90GL R ^ (e i)) = rot90GL R ^ (e i)
    rw [map_zpow, hrot]
  · change glInvTranspose (Fin 2) R (reflGL R * rot90GL R ^ (e i)) =
      reflGL R * rot90GL R ^ (e i)
    rw [map_mul, map_zpow, hrefl, hrot]

/-- Rank-two orthogonal-polarized representation of `DihedralGroup 0 × Multiplicative (ZMod 2)`
into `CHTGroup (Fin 2) R`. -/
@[expose] def dihedralPolarizedRep (R : Type*) [CommRing R] :
    DihedralGroup 0 × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) R where
  toFun p := CHTGroup.ofGL (dihedralGLRep R p.1) * zmodTwoJRep (Fin 2) R p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hcomm : zmodTwoJRep (Fin 2) R p₁.2 * CHTGroup.ofGL (dihedralGLRep R p₂.1) =
        CHTGroup.ofGL (dihedralGLRep R p₂.1) * zmodTwoJRep (Fin 2) R p₁.2 := by
      rw [zmodTwoJRep_apply]
      split_ifs
      · rw [one_mul, mul_one]
      · exact CHTGroup.ext (by simp [glInvTranspose_dihedralGLRep]) (by simp) rfl
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc CHTGroup.ofGL (dihedralGLRep R p₁.1) * CHTGroup.ofGL (dihedralGLRep R p₂.1) *
          (zmodTwoJRep (Fin 2) R p₁.2 * zmodTwoJRep (Fin 2) R p₂.2)
        = CHTGroup.ofGL (dihedralGLRep R p₁.1) *
          (CHTGroup.ofGL (dihedralGLRep R p₂.1) * zmodTwoJRep (Fin 2) R p₁.2) *
          zmodTwoJRep (Fin 2) R p₂.2 := by simp [mul_assoc]
      _ = (CHTGroup.ofGL (dihedralGLRep R p₁.1) * zmodTwoJRep (Fin 2) R p₁.2) *
          (CHTGroup.ofGL (dihedralGLRep R p₂.1) * zmodTwoJRep (Fin 2) R p₂.2) := by
          rw [← hcomm]
          simp [mul_assoc]

/-- Over any field `k` with `(2 : k) ≠ 0`, `evenRep (dihedralPolarizedRep k)` has scalar
centralizer. -/
theorem hasScalarCentralizer_evenRep_dihedralPolarizedRep {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) : HasScalarCentralizer (evenRep (dihedralPolarizedRep k)) := by
  rw [hasScalarCentralizer_iff]
  intro X hX
  let gS : evenSubgroup (dihedralPolarizedRep k) := ⟨(DihedralGroup.sr 0, 1), rfl⟩
  let gR : evenSubgroup (dihedralPolarizedRep k) := ⟨(DihedralGroup.r 1, 1), rfl⟩
  have hS := hX gS
  have hR := hX gR
  have hS_mat : (evenRep (dihedralPolarizedRep k) gS : Matrix (Fin 2) (Fin 2) k) =
      (reflGL k).val := by
    change ((CHTGroup.ofGL (reflGL k * rot90GL k ^ (0 : ℤ)) * 1).mat).val = (reflGL k).val
    rw [zpow_zero, mul_one, mul_one]
    rfl
  have hR_mat : (evenRep (dihedralPolarizedRep k) gR : Matrix (Fin 2) (Fin 2) k) =
      (rot90GL k).val := by
    change ((CHTGroup.ofGL (rot90GL k ^ (1 : ℤ)) * 1).mat).val = (rot90GL k).val
    rw [zpow_one, mul_one]
    rfl
  rw [hS_mat] at hS
  rw [hR_mat] at hR
  have h01 : X 0 1 = 0 := by
    have h := congrFun (congrFun hS 0) 1
    simp only [reflGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero] at h
    have h2x : (2 : k) * X 0 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  have h10 : X 1 0 = 0 := by
    have h := congrFun (congrFun hS 1) 0
    simp only [reflGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_mul, zero_add] at h
    have h2x : (2 : k) * X 1 0 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  have hdiag : X 1 1 = X 0 0 := by
    simpa [rot90GL, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hR 0) 1
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i
  · fin_cases j
    · simp
    · simp [h01]
  · fin_cases j
    · simp [h10]
    · simp [hdiag]

/-- Over any field `k` with `(2 : k) ≠ 0`, `dihedralPolarizedRep k` satisfies
`PolarizedCentralizerTrivial`. -/
theorem polarizedCentralizerTrivial_dihedralPolarizedRep {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) : PolarizedCentralizerTrivial (dihedralPolarizedRep k) :=
  polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2
    (hasScalarCentralizer_evenRep_dihedralPolarizedRep h2)
    ⟨(1, Multiplicative.ofAdd 1), by
      have hne : (1 : ZMod 2) ≠ 0 := one_ne_zero
      simp [dihedralPolarizedRep, zmodTwoJRep, hne]⟩

/-- Concrete rank-two non-abelian `PolarizedCentralizerTrivial` producer over `ℚ`. -/
theorem polarizedCentralizerTrivial_dihedralPolarizedRep_rat :
    PolarizedCentralizerTrivial (dihedralPolarizedRep ℚ) :=
  polarizedCentralizerTrivial_dihedralPolarizedRep two_ne_zero

/-- **Sharpness of the odd-parity hypothesis**: over any field `k`, the purely even dihedral
representation `CHTGroup.ofGL.comp (dihedralGLRep k)` fails `PolarizedCentralizerTrivial` because
`1 : Matrix (Fin 2) (Fin 2) k` is fixed by every even conjugation. -/
theorem not_polarizedCentralizerTrivial_ofGL_dihedralGLRep (k : Type*) [Field k] :
    ¬ PolarizedCentralizerTrivial (CHTGroup.ofGL.comp (dihedralGLRep k)) := by
  intro h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) k) = 0 :=
    h 1 fun d ↦ by
      rw [MonoidHom.comp_apply, chtAdjointAction_of_parity_false rfl, CHTGroup.ofGL_mat,
        Matrix.mul_one, Units.mul_inv]
  exact one_ne_zero (congrFun (congrFun h1 0) 0)

/-- Over any field `k`, the trivial rank-two representation `1 : Multiplicative ℤ →* CHTGroup
(Fin 2) k` fails `PolarizedCentralizerTrivial`. -/
theorem not_polarizedCentralizerTrivial_multiplicative_int (k : Type*) [Field k] :
    ¬ PolarizedCentralizerTrivial (1 : Multiplicative ℤ →* CHTGroup (Fin 2) k) := by
  intro h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) k) = 0 :=
    h 1 fun _ ↦ by simp [chtAdjointAction]
  exact one_ne_zero (congrFun (congrFun h1 0) 0)

end ConcretePolarizedReps

end PaperLib.GaloisDeformation
