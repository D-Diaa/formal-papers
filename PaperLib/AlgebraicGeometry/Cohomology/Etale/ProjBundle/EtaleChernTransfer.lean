/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleFlagBundle

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weil Restriction, Galois Splitting, and Newton Power-Sum Transfer for Étale Chern Classes

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) we establish:
1. For a free rank-`d` ring extension `R →+* R'` with `R`-basis `b`, the Weil restriction of scalars
   homomorphism `Res_{R'/R} : GL_N(R') →* GL_{dN}(R)` and, after base change to a splitting
   extension `R''` with invertible Galois-Vandermonde matrix `V_{a,c} = σ_a(b_c)`, the `R''`-algebra
   splitting `R'' ⊗[R] R' ≃ₐ[R''] (Fin d → R'')` together with the explicit conjugation matrix
   `P ∈ GL_{dN}(R'')` satisfying `P · Res_{R'/R}(g) · P⁻¹ = ⨁_a σ_a(g)`.
2. Inner-conjugacy invariance of equivariant Chern classes via the equivariant flag automorphism
   `conjFlagHom`, universal power-series Newton additivity (with zero integer division and zero
   torsion restriction), and the exact Newton power-sum transfer formula
   `N_k(c(Res_{R'/R}(E))) = tr_{R'/R}(N_k(c(E)))`.
3. The `GL_N(R) × Rˣ`-equivariant Kronecker rank-1 tensor-twist formulas for `c_k(E ⊗ L)`,
   `c_1(E ⊗ L)`, `c_2(E ⊗ L)`, and Soulé's reduced-Bott twist, deduced via the flag splitting
   principle and scalar triviality `glFlagAction_scalar_eq_one`.
4. Closed ground realizations (quadratic `ℚ(√2)/ℚ`, cubic finite étale `(ZMod 7)[X]/(X^3 - 1)`,
   Newton transfer, Kronecker twists) and six drop-one sharpness probes.

## References
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958).
* W. Fulton and S. Lang, *Riemann–Roch Algebra*, Grundlehren **277**, Springer, 1985.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres*, Invent. Math. **55** (1979).
-/

public noncomputable section

open CategoryTheory Polynomial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleFlagBundle
open scoped TensorProduct BigOperators Kronecker

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleChernTransfer

universe u

/-! ### 1. Weil Restriction of Scalars and Galois Conjugate Splitting -/

section WeilRestriction

/-- Induced group homomorphism `GL_N(R) →* GL_N(S)` of a ring homomorphism `φ : R →+* S`
(`\label{def:ect-weil}`). -/
@[expose] def mapGL {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    GL (Fin N) R →* GL (Fin N) S :=
  Units.map (RingHom.mapMatrix φ).toMonoidHom

/-- Matrix entries of `mapGL φ N g` (`\label{lem:ect-weil}`). -/
@[simp] theorem mapGL_val {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (g : GL (Fin N) R) : (mapGL φ N g).1 = g.1.map φ := rfl

/-- `mapGL` preserves the identity ring homomorphism (`\label{lem:ect-weil}`). -/
theorem mapGL_id (R : Type u) [CommRing R] (N : ℕ) :
    mapGL (RingHom.id R) N = MonoidHom.id (GL (Fin N) R) := by
  ext g i j; simp

/-- `mapGL` is functorial under composition of ring homomorphisms (`\label{lem:ect-weil}`). -/
theorem mapGL_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (N : ℕ) :
    mapGL (ψ.comp φ) N = (mapGL ψ N).comp (mapGL φ N) := by
  ext g i j; simp

/-- **Matrix Weil Restriction of Scalars** `M_N(R') →+* M_{dN}(R)` relative to a free `R`-basis
`b : Fin d → R'` (`\label{def:ect-weil}`): the `((a, i), (c, j))`-entry (reindexed by
`finProdFinEquiv : Fin d × Fin N ≃ Fin (d * N)`) is `Algebra.leftMulMatrix b (M i j) a c`. -/
def weilResMatrix {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (N : ℕ) :
    Matrix (Fin N) (Fin N) R' →+* Matrix (Fin (d * N)) (Fin (d * N)) R where
  toFun M := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q : Fin d × Fin N ↦ Algebra.leftMulMatrix b (M p.2 q.2) p.1 q.1)
  map_one' := by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.one_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one, Matrix.one_apply, and_true]
    · simp only [hij, ↓reduceIte, map_zero, Matrix.zero_apply, and_false]
  map_mul' M K := by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [map_sum]
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, Matrix.mul_apply]
  map_zero' := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply,
      map_zero]
  map_add' M K := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply,
      map_add]

/-- Explicit entry evaluation of `weilResMatrix` on `finProdFinEquiv` indices
(`\label{lem:ect-weil}`). -/
@[simp] theorem weilResMatrix_apply {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {d : ℕ} (b : Module.Basis (Fin d) R R') (N : ℕ) (M : Matrix (Fin N) (Fin N) R')
    (a c : Fin d) (i j : Fin N) :
    weilResMatrix b N M (finProdFinEquiv (a, i)) (finProdFinEquiv (c, j)) =
      Algebra.leftMulMatrix b (M i j) a c := by
  simp [weilResMatrix]

/-- **Weil Restriction of Scalars on `GL_N`** `Res_{R'/R} : GL_N(R') →* GL_{dN}(R)`
(`\label{def:ect-weil}`). -/
def weilResGL {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (N : ℕ) : GL (Fin N) R' →* GL (Fin (d * N)) R :=
  Units.map (weilResMatrix b N).toMonoidHom

/-- Underlying matrix of `weilResGL b N g` (`\label{lem:ect-weil}`). -/
@[simp] theorem weilResGL_val {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {d : ℕ} (b : Module.Basis (Fin d) R R') (N : ℕ) (g : GL (Fin N) R') :
    (weilResGL b N g).1 = weilResMatrix b N g.1 := by simp [weilResGL]

/-- **Galois-Vandermonde Matrix** `V_{a, c} = σ_a(b_c) ∈ M_d(R'')` associated to an `R`-basis `b`
of `R'` and a `d`-tuple of `R`-algebra homomorphisms `σ : Fin d → (R' →ₐ[R] R'')`
(`\label{def:ect-galois-split}`). -/
def galoisVandermonde {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R'')) :
    Matrix (Fin d) (Fin d) R'' :=
  Matrix.of fun a c ↦ σ a (b c)

/-- Entry evaluation of `galoisVandermonde` (`\label{lem:ect-galois-split}`). -/
@[simp] theorem galoisVandermonde_apply {R R' R'' : Type u} [CommRing R] [CommRing R']
    [CommRing R''] [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R'')) (a c : Fin d) :
    galoisVandermonde b σ a c = σ a (b c) := by simp [galoisVandermonde]

/-- **Galois-Vandermonde Intertwining Identity** (`\label{lem:ect-galois-split}`):
`V · leftMulMatrix(b, x)_{R''} = diag(σ_a(x)) · V` for every `x : R'`. -/
theorem galoisVandermonde_mul_leftMulMatrix {R R' R'' : Type u} [CommRing R] [CommRing R']
    [CommRing R''] [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R'')) (x : R') :
    galoisVandermonde b σ * (Algebra.leftMulMatrix b x).map (algebraMap R R'') =
      Matrix.diagonal (fun a ↦ σ a x) * galoisVandermonde b σ := by
  ext a c
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, galoisVandermonde_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hrep : x * b c = ∑ k : Fin d, b.repr (x * b c) k • b k := (b.sum_repr (x * b c)).symm
  have hσ := congrArg (σ a) hrep
  rw [map_mul, map_sum] at hσ
  rw [hσ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Algebra.smul_def, mul_comm]

/-- **Galois Splitting Algebra Isomorphism** `R'' ⊗[R] R' ≃ₐ[R''] (Fin d → R'')`
(`\label{thm:ect-galois-split}`): whenever `det(galoisVandermonde b σ)` is a unit in `R''`, the
evaluation map `r ⊗ₜ x ↦ (r · σ_a(x))_a` is an `R''`-algebra isomorphism. -/
def galoisSplitEquiv {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det) :
    R'' ⊗[R] R' ≃ₐ[R''] (Fin d → R'') := by
  let V := galoisVandermonde b σ
  let fR : R'' ⊗[R] R' →ₐ[R] (Fin d → R'') :=
    Algebra.TensorProduct.lift (AlgHom.pi fun _ : Fin d ↦ AlgHom.id R R'')
      (AlgHom.pi σ) (fun _ _ ↦ Commute.all _ _)
  let invF : (Fin d → R'') → R'' ⊗[R] R' := fun v ↦
    ∑ c : Fin d, (V⁻¹.mulVec v c) ⊗ₜ[R] b c
  have hf_tmul : ∀ (r : R'') (x : R') (a : Fin d), fR (r ⊗ₜ[R] x) a = r * σ a x := fun r x a ↦ by
    simp [fR]
  have hleft : Function.LeftInverse invF fR := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      let coeffs : Fin d → R'' := fun k ↦ r * algebraMap R R'' (b.repr x k)
      have hvec : fR (r ⊗ₜ[R] x) = V.mulVec coeffs := funext fun a ↦ by
        rw [hf_tmul, Matrix.mulVec, dotProduct]
        have hx := congrArg (σ a) (b.sum_repr x).symm
        rw [map_sum] at hx
        rw [hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [V, galoisVandermonde_apply, coeffs, Algebra.smul_def, map_mul, AlgHom.commutes]
        ring
      change ∑ c : Fin d, (V⁻¹.mulVec (fR (r ⊗ₜ[R] x)) c) ⊗ₜ[R] b c = r ⊗ₜ[R] x
      rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec]
      conv_rhs => rw [← b.sum_repr x, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (r * algebraMap R R'' (b.repr x c)) ⊗ₜ[R] b c = r ⊗ₜ[R] (b.repr x c • b c)
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add z₁ z₂ h₁ h₂ =>
      simp only [invF, map_add, Matrix.mulVec_add, Pi.add_apply, TensorProduct.add_tmul,
        Finset.sum_add_distrib] at h₁ h₂ ⊢
      rw [h₁, h₂]
  have hright : Function.RightInverse invF fR := fun v ↦ funext fun a ↦ by
    simp only [invF, map_sum, Finset.sum_apply, hf_tmul]
    have hmul := congrFun (congrArg (fun M : Matrix (Fin d) (Fin d) R'' ↦ M.mulVec v)
      (Matrix.mul_nonsing_inv V hV)) a
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]; rfl
  exact AlgEquiv.ofAlgHom
    { fR.toRingHom with
      commutes' := fun r ↦ funext fun a ↦ by
        change fR (r ⊗ₜ[R] (1 : R')) a = r
        rw [hf_tmul, map_one, mul_one] }
    { toFun := invF
      map_one' := by
        have := hleft 1
        rwa [map_one] at this
      map_mul' := fun v w ↦ by
        have := hleft (invF v * invF w)
        rw [map_mul, hright v, hright w] at this
        exact this
      map_zero' := by
        have := hleft 0
        rwa [map_zero] at this
      map_add' := fun v w ↦ by
        have := hleft (invF v + invF w)
        rw [map_add, hright v, hright w] at this
        exact this
      commutes' := fun r ↦ by
        have h1 : fR (r ⊗ₜ[R] (1 : R')) = algebraMap R'' (Fin d → R'') r := funext fun a ↦ by
          rw [hf_tmul, map_one, mul_one]; rfl
        rw [← h1, hleft]
        rfl }
    (AlgHom.ext fun v ↦ hright v)
    (AlgHom.ext fun z ↦ hleft z)

/-- Evaluation of `galoisSplitEquiv` on pure tensors `r ⊗ₜ x` (`\label{lem:ect-galois-split}`). -/
@[simp] theorem galoisSplitEquiv_tmul {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det) (r : R'') (x : R') (a : Fin d) :
    galoisSplitEquiv b σ hV (r ⊗ₜ[R] x) a = r * σ a x := by
  simp [galoisSplitEquiv]

/-- **Block-Diagonal Family Embedding** `(Fin d → GL_N(R)) →* GL_{dN}(R)`
(`\label{def:ect-block-family}`): places `f a ∈ GL_N(R)` in the `a`-th diagonal `N × N` block
indexed via `finProdFinEquiv : Fin d × Fin N ≃ Fin (d * N)`. -/
def blockDiagFamily (R : Type u) [CommRing R] (d N : ℕ) :
    (Fin d → GL (Fin N) R) →* GL (Fin (d * N)) R :=
  let mkMat (F : Fin d → Matrix (Fin N) (Fin N) R) : Matrix (Fin (d * N)) (Fin (d * N)) R :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.of fun p q : Fin d × Fin N ↦ if p.1 = q.1 then F p.1 p.2 q.2 else 0)
  have hmul : ∀ F G, mkMat F * mkMat G = mkMat (fun a ↦ F a * G a) := fun F G ↦ by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [mkMat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · by_cases hac : a = c
      · subst hac; simp
      · simp [hac]
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hone : mkMat (fun _ ↦ 1) = 1 := by
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [mkMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.one_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs with h1 h2 <;> simp_all
  { toFun := fun f ↦
      Units.mkOfMulEqOne (mkMat fun a ↦ (f a).1) (mkMat fun a ↦ (f a)⁻¹.1)
        ((hmul (fun a ↦ (f a).1) (fun a ↦ (f a)⁻¹.1)).trans <|
          (congrArg mkMat (show (fun a ↦ (f a).1 * (f a)⁻¹.1) = (fun _ ↦ 1) from
            funext fun a ↦ by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])).trans hone)
    map_one' := Units.ext <| by simp [hone]
    map_mul' := fun f g ↦ Units.ext <| by simp [hmul] }

/-- Explicit entry formula for `blockDiagFamily` (`\label{lem:ect-block-family}`). -/
@[simp] theorem blockDiagFamily_apply (R : Type u) [CommRing R] (d N : ℕ)
    (f : Fin d → GL (Fin N) R) (a c : Fin d) (i j : Fin N) :
    (blockDiagFamily R d N f).1 (finProdFinEquiv (a, i)) (finProdFinEquiv (c, j)) =
      if a = c then (f a).1 i j else 0 := by
  simp [blockDiagFamily]

/-- **Explicit Galois Conjugation Matrix** `P = reindex (V ⊗ₖ I_N) ∈ GL_{dN}(R'')`
(`\label{def:ect-galois-conj}`). -/
@[expose] def galoisConjGL {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det) (N : ℕ) : GL (Fin (d * N)) R'' :=
  Units.mkOfMulEqOne
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (galoisVandermonde b σ ⊗ₖ (1 : Matrix (Fin N) (Fin N) R'')))
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((galoisVandermonde b σ)⁻¹ ⊗ₖ (1 : Matrix (Fin N) (Fin N) R'')))
    (by
      have hr : ∀ M : Matrix (Fin d × Fin N) (Fin d × Fin N) R'',
          Matrix.reindex finProdFinEquiv finProdFinEquiv M =
            Matrix.reindexAlgEquiv R'' R'' finProdFinEquiv M := fun M ↦
        (congrFun (Matrix.coe_reindexAlgEquiv R'' R'' finProdFinEquiv) M).symm
      rw [hr, hr, ← map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hV, mul_one,
        Matrix.one_kronecker_one, map_one])

/-- Explicit entry evaluation of `galoisConjGL` (`\label{lem:ect-galois-conj}`). -/
@[simp] theorem galoisConjGL_apply {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det) (N : ℕ) (a c : Fin d) (i j : Fin N) :
    (galoisConjGL b σ hV N).1 (finProdFinEquiv (a, i)) (finProdFinEquiv (c, j)) =
      if i = j then galoisVandermonde b σ a c else 0 := by
  simp only [galoisConjGL, Units.val_mkOfMulEqOne, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **Galois Conjugate Splitting of Weil Restriction** (`\label{thm:ect-galois-conj}`):
after base change `R →+* R''` to a splitting extension with `IsUnit (galoisVandermonde b σ).det`,
the Weil restriction `Res_{R'/R} : GL_N(R') →* GL_{dN}(R)` is conjugate in `GL_{dN}(R'')` via
`galoisConjGL b σ hV N` to the block-diagonal direct sum of Galois conjugates `⨁_a σ_a`. -/
theorem galoisConj_weilResGL {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det) (N : ℕ) (g : GL (Fin N) R') :
    galoisConjGL b σ hV N * mapGL (algebraMap R R'') (d * N) (weilResGL b N g) *
        (galoisConjGL b σ hV N)⁻¹ =
      blockDiagFamily R'' d N (fun a ↦ mapGL (σ a).toRingHom N g) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  ext p q
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Units.val_mul, Matrix.mul_apply, mapGL_val, weilResGL_val]
  rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type]
  have hLHS : ∑ x : Fin d, ∑ y : Fin N,
      (galoisConjGL b σ hV N).1 (finProdFinEquiv (a, i)) (finProdFinEquiv (x, y)) *
        (weilResMatrix b N g.1).map (algebraMap R R'')
          (finProdFinEquiv (x, y)) (finProdFinEquiv (c, j)) =
      σ a (g.1 i j) * galoisVandermonde b σ a c := by
    have hinner : ∀ x : Fin d, ∑ y : Fin N,
        (galoisConjGL b σ hV N).1 (finProdFinEquiv (a, i)) (finProdFinEquiv (x, y)) *
          (weilResMatrix b N g.1).map (algebraMap R R'')
            (finProdFinEquiv (x, y)) (finProdFinEquiv (c, j)) =
        galoisVandermonde b σ a x *
          (Algebra.leftMulMatrix b (g.1 i j)).map (algebraMap R R'') x c := fun x ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hyi
        simp [Ne.symm hyi]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) R'' ↦ M a c)
      (galoisVandermonde_mul_leftMulMatrix b σ (g.1 i j))
    rw [Matrix.diagonal_mul] at hmul
    simpa [Matrix.mul_apply] using hmul
  have hRHS : ∑ x : Fin d, ∑ y : Fin N,
      (blockDiagFamily R'' d N fun a ↦ mapGL (σ a).toRingHom N g).1
          (finProdFinEquiv (a, i)) (finProdFinEquiv (x, y)) *
        (galoisConjGL b σ hV N).1 (finProdFinEquiv (x, y)) (finProdFinEquiv (c, j)) =
      σ a (g.1 i j) * galoisVandermonde b σ a c := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hyj
        simp [hyj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro x _ hxa
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  exact hLHS.trans hRHS.symm

end WeilRestriction

/-! ### 2. Inner-Conjugacy Invariance, Universal Newton Additivity, and Power-Sum Transfer -/

section NewtonTransfer

/-- **Universal Power-Series Additivity of Newton Power Sums** (`\label{thm:ect-newton-cauchy}`):
over ANY commutative ring `A` (with zero integer division and zero torsion restriction), if
`c_0 = c₁_0 = c₂_0 = 1` and `c_k = ∑_{p+q=k} c₁_p c₂_q`, then
`N_k(c) = N_k(c₁) + N_k(c₂)` for every `k : ℕ`. -/
theorem newtonPowerSum_of_cauchyMul {A : Type*} [CommRing A] {c₁ c₂ c : ℕ → A}
    (h₁ : c₁ 0 = 1) (h₂ : c₂ 0 = 1)
    (hmul : ∀ k, c k = ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₂ p.2) (k : ℕ) :
    newtonPowerSum c k = newtonPowerSum c₁ k + newtonPowerSum c₂ k := by
  let F (d : ℕ → A) : PowerSeries A := PowerSeries.mk fun n ↦ (-1 : A) ^ n * d n
  let N (d : ℕ → A) : PowerSeries A := PowerSeries.mk fun n ↦ newtonPowerSum d n
  have hFN : ∀ d : ℕ → A, d 0 = 1 →
      F d * N d = -(PowerSeries.X * PowerSeries.derivative (F d)) := fun d hd0 ↦ by
    ext n
    cases n with
    | zero =>
      simp [F, N, PowerSeries.coeff_mul, PowerSeries.coeff_mk, newtonPowerSum_zero]
    | succ m =>
      rw [PowerSeries.coeff_mul, map_neg]
      have hR : PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative (F d)) =
          (-1 : A) ^ (m + 1) * d (m + 1) * ((m + 1 : ℕ) : A) := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
          Nat.cast_add_one]
      rw [hR]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (F d) * PowerSeries.coeff j (N d))]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [F, N, PowerSeries.coeff_mk, pow_zero, one_mul, hd0, Nat.sub_zero, Nat.sub_self,
        newtonPowerSum_zero, mul_zero, add_zero]
      have hsum : ∑ j ∈ Finset.range m,
          (-1 : A) ^ (j + 1) * d (j + 1) * newtonPowerSum d (m - j) =
          ∑ j : Fin m, (-1 : A) ^ (j.1 + 1) * d (j.1 + 1) * newtonPowerSum d (m - j.1) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦
          (-1 : A) ^ (j + 1) * d (j + 1) * newtonPowerSum d (m - j)) m).symm
      have hsucc : ∑ j ∈ Finset.range m,
          (-1 : A) ^ (j + 1) * d (j + 1) * newtonPowerSum d (m + 1 - (j + 1)) =
          ∑ j : Fin m, (-1 : A) ^ (j.1 + 1) * d (j.1 + 1) * newtonPowerSum d (m - j.1) := by
        simpa only [Nat.succ_sub_succ_eq_sub] using hsum
      rw [hsucc, newtonPowerSum_succ d m]
      rw [pow_succ]
      ring
  have hFmul : F c = F c₁ * F c₂ := by
    ext n
    simp only [F, PowerSeries.coeff_mk, PowerSeries.coeff_mul, hmul n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hp), pow_add]
    ring
  have hc0 : c 0 = 1 := by simp [hmul 0, h₁, h₂]
  have hUnit : IsUnit (F c) := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [F, PowerSeries.coeff_mk, hc0]
  have hEq : F c * N c = F c * (N c₁ + N c₂) := by
    rw [hFN c hc0, hFmul, Derivation.leibniz, mul_add, neg_add, smul_eq_mul, smul_eq_mul]
    have h1 := hFN c₁ h₁
    have h2 := hFN c₂ h₂
    calc -(PowerSeries.X * (F c₁ * PowerSeries.derivative (F c₂))) +
            -(PowerSeries.X * (F c₂ * PowerSeries.derivative (F c₁)))
        = F c₁ * -(PowerSeries.X * PowerSeries.derivative (F c₂)) +
            F c₂ * -(PowerSeries.X * PowerSeries.derivative (F c₁)) := by ring
      _ = F c₁ * (F c₂ * N c₂) + F c₂ * (F c₁ * N c₁) := by rw [← h1, ← h2]
      _ = F c₁ * F c₂ * (N c₁ + N c₂) := by ring
  have hN : N c = N c₁ + N c₂ := hUnit.mul_left_cancel hEq
  have hk := congrArg (PowerSeries.coeff k) hN
  simpa [N, PowerSeries.coeff_mk] using hk

/-- **Newton Power-Sum Additivity for `blockDiagGL`** (`\label{thm:ect-newton-block}`):
`N_k(c(E₁ ⊕ E₂)) = N_k(c(E₁)) + N_k(c(E₂))` for every `EquivProjCohomPkg R`. -/
theorem newtonPowerSum_blockDiagGL {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    (N₁ N₂ k : ℕ) :
    newtonPowerSum (fun j ↦ P.res (blockDiagGL R N₁ N₂) (chernClass P (N₁ + N₂) j)) k =
      newtonPowerSum (fun j ↦ P.res (MonoidHom.fst _ _) (chernClass P N₁ j)) k +
      newtonPowerSum (fun j ↦ P.res (MonoidHom.snd _ _) (chernClass P N₂ j)) k :=
  newtonPowerSum_of_cauchyMul (by simp) (by simp) (whitneySum_chern P N₁ N₂) k

private def castGL {R : Type u} [CommRing R] {M₁ M₂ : ℕ} (h : M₁ = M₂) :
    GL (Fin M₁) R ≃* GL (Fin M₂) R :=
  h ▸ MulEquiv.refl (GL (Fin M₁) R)

private theorem castGL_apply {R : Type u} [CommRing R] {M₁ M₂ : ℕ} (h : M₁ = M₂)
    (g : GL (Fin M₁) R) (i j : Fin M₂) :
    (castGL h g).1 i j = g.1 (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h; rfl

private theorem res_castGL_chern {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    {M₁ M₂ : ℕ} (h : M₁ = M₂) (j : ℕ) :
    P.res (castGL h).toMonoidHom (chernClass P M₂ j) = chernClass P M₁ j := by
  subst h
  have hid : EquivHom.ofGroup R (castGL (R := R) rfl).toMonoidHom =
      EquivHom.id (specEquiv R (GL (Fin M₁) R)) := EquivHom.ext rfl rfl
  change P.pullback (EquivHom.ofGroup R (castGL (R := R) rfl).toMonoidHom)
    (chernClass P M₁ j) = _
  rw [hid, P.pullback_id, RingHom.id_apply]

private theorem res_comp {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    {H₁ H₂ H₃ : Type u} [Group H₁] [Group H₂] [Group H₃]
    (ψ : H₂ →* H₃) (φ : H₁ →* H₂) (x : P.cohom (specEquiv R H₃)) :
    P.res (ψ.comp φ) x = P.res φ (P.res ψ x) := by
  have h : EquivHom.ofGroup R (ψ.comp φ) =
      (EquivHom.ofGroup R φ).comp (EquivHom.ofGroup R ψ) :=
    EquivHom.ext rfl (Category.comp_id _).symm
  change P.pullback (EquivHom.ofGroup R (ψ.comp φ)) x =
    P.pullback (EquivHom.ofGroup R φ) (P.pullback (EquivHom.ofGroup R ψ) x)
  rw [h, P.pullback_comp, RingHom.comp_apply]

private theorem newtonPowerSum_chernZero {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    (k : ℕ) : newtonPowerSum (chernClass P 0) k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact newtonPowerSum_zero _
    | succ m =>
      rw [newtonPowerSum_succ, chernClass_eq_zero_of_lt P (Nat.succ_pos m), mul_zero, zero_sub]
      rw [Finset.sum_eq_zero (fun j _ ↦ by
        rw [chernClass_eq_zero_of_lt P (Nat.succ_pos j.1), mul_zero, zero_mul]), neg_zero]

/-- **Finite Block-Diagonal Newton Power-Sum Additivity** (`\label{thm:ect-newton-block}`):
for any `d, N, k : ℕ`, pulling back `N_k(c(E_{dN}))` along `blockDiagFamily R d N` equals the sum
of the `d` block Newton power sums `∑_{a : Fin d} π_a^*(N_k(c(E_N)))`. -/
theorem newtonPowerSum_blockDiagFamily {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    (d N k : ℕ) :
    newtonPowerSum (fun j ↦ P.res (blockDiagFamily R d N) (chernClass P (d * N) j)) k =
      ∑ a : Fin d, newtonPowerSum (fun j ↦ P.res (Pi.evalMonoidHom _ a) (chernClass P N j)) k := by
  induction d with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : (fun j ↦ P.res (blockDiagFamily R 0 N) (chernClass P (0 * N) j)) =
        fun j ↦ P.res ((castGL (R := R) (Nat.zero_mul N)).toMonoidHom.comp
          (blockDiagFamily R 0 N)) (chernClass P 0 j) := funext fun j ↦ by
      rw [res_comp, res_castGL_chern]
    rw [h0, ← map_newtonPowerSum, newtonPowerSum_chernZero, map_zero]
  | succ d ih =>
    let split : (Fin (d + 1) → GL (Fin N) R) →* (Fin d → GL (Fin N) R) × GL (Fin N) R :=
      MonoidHom.prod (MonoidHom.pi fun a : Fin d ↦ Pi.evalMonoidHom _ a.castSucc)
        (Pi.evalMonoidHom _ (Fin.last d))
    let blk : (Fin d → GL (Fin N) R) × GL (Fin N) R →* GL (Fin (d * N + N)) R :=
      (blockDiagGL R (d * N) N).comp (MonoidHom.prodMap (blockDiagFamily R d N) (MonoidHom.id _))
    have hfac : (castGL (R := R) (Nat.succ_mul d N)).toMonoidHom.comp
        (blockDiagFamily R (d + 1) N) = blk.comp split := by
      ext f p q
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, castGL_apply]
      have hcast : ∀ r : Fin (d * N + N),
          finProdFinEquiv.symm (Fin.cast (Nat.succ_mul d N).symm r) =
            if hr : r.1 < d * N then
              ((finProdFinEquiv.symm ⟨r.1, hr⟩).1.castSucc, (finProdFinEquiv.symm ⟨r.1, hr⟩).2)
            else (Fin.last d, ⟨r.1 - d * N, by omega⟩) := fun r ↦ by
        apply finProdFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        split_ifs with hr
        · apply Fin.ext
          change r.1 = (finProdFinEquiv.symm ⟨r.1, hr⟩).2.1 +
            N * (finProdFinEquiv.symm ⟨r.1, hr⟩).1.1
          have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨r.1, hr⟩ : Fin (d * N)))
          exact h.symm
        · apply Fin.ext
          change r.1 = (r.1 - d * N) + N * d
          have hmul : N * d = d * N := Nat.mul_comm N d
          omega
      have hL := hcast p; have hR := hcast q
      let p' := finProdFinEquiv.symm (Fin.cast (Nat.succ_mul d N).symm p)
      let q' := finProdFinEquiv.symm (Fin.cast (Nat.succ_mul d N).symm q)
      have hLHS : (blockDiagFamily R (d + 1) N f).1 (Fin.cast (Nat.succ_mul d N).symm p)
          (Fin.cast (Nat.succ_mul d N).symm q) =
          if p'.1 = q'.1 then (f p'.1).1 p'.2 q'.2 else 0 := by
        conv_lhs =>
          rw [← Equiv.apply_symm_apply finProdFinEquiv (Fin.cast (Nat.succ_mul d N).symm p),
            ← Equiv.apply_symm_apply finProdFinEquiv (Fin.cast (Nat.succ_mul d N).symm q)]
        exact blockDiagFamily_apply R (d + 1) N f p'.1 q'.1 p'.2 q'.2
      have hsp : ∀ (r : Fin (d * N + N)),
          (finSumFinEquiv (m := d * N) (n := N)).symm r =
            if hr : r.1 < d * N then Sum.inl ⟨r.1, hr⟩
            else Sum.inr ⟨r.1 - d * N, by omega⟩ := fun r ↦ by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        split_ifs with hr
        · exact Fin.ext rfl
        · apply Fin.ext; simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
      have hRHS : (blk (split f)).1 p q =
          Matrix.fromBlocks (blockDiagFamily R d N fun a ↦ f a.castSucc).1 0 0
            (f (Fin.last d)).1 ((finSumFinEquiv (m := d * N) (n := N)).symm p)
            ((finSumFinEquiv (m := d * N) (n := N)).symm q) := by
        change (blockDiagGL R (d * N) N
          (blockDiagFamily R d N fun a ↦ f a.castSucc, f (Fin.last d))).1 p q = _
        rw [blockDiagGL_val]
        rfl
      rw [hLHS, hRHS, hsp p, hsp q]
      change (if p'.1 = q'.1 then (f p'.1).1 p'.2 q'.2 else 0) = _
      rw [show p' = _ from hL, show q' = _ from hR]
      by_cases hp : p.1 < d * N <;> by_cases hq : q.1 < d * N
      · simp only [hp, hq, ↓reduceDIte]
        rw [Matrix.fromBlocks_apply₁₁]
        have hblkD : (blockDiagFamily R d N fun a ↦ f a.castSucc).1 ⟨p.1, hp⟩ ⟨q.1, hq⟩ =
            if (finProdFinEquiv.symm (⟨p.1, hp⟩ : Fin (d * N))).1 =
                (finProdFinEquiv.symm (⟨q.1, hq⟩ : Fin (d * N))).1 then
              (f (finProdFinEquiv.symm (⟨p.1, hp⟩ : Fin (d * N))).1.castSucc).1
                (finProdFinEquiv.symm (⟨p.1, hp⟩ : Fin (d * N))).2
                (finProdFinEquiv.symm (⟨q.1, hq⟩ : Fin (d * N))).2
            else 0 := by
          conv_lhs =>
            rw [← Equiv.apply_symm_apply finProdFinEquiv (⟨p.1, hp⟩ : Fin (d * N)),
              ← Equiv.apply_symm_apply finProdFinEquiv (⟨q.1, hq⟩ : Fin (d * N))]
          exact blockDiagFamily_apply R d N (fun a ↦ f a.castSucc) _ _ _ _
        rw [hblkD]
        simp only [Fin.castSucc_inj]
      · simp only [hp, hq, ↓reduceDIte, Fin.castSucc_ne_last, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · simp only [hp, hq, ↓reduceDIte, Ne.symm (Fin.castSucc_ne_last _), ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [hp, hq, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₂₂]
    have hstep : (fun j ↦ P.res (blockDiagFamily R (d + 1) N) (chernClass P ((d + 1) * N) j)) =
        fun j ↦ P.res split (P.res (MonoidHom.prodMap (blockDiagFamily R d N) (MonoidHom.id _))
          (P.res (blockDiagGL R (d * N) N) (chernClass P (d * N + N) j))) := funext fun j ↦ by
      rw [← res_castGL_chern P (Nat.succ_mul d N) j, ← res_comp, hfac, res_comp, res_comp]
    rw [hstep, ← map_newtonPowerSum, ← map_newtonPowerSum, newtonPowerSum_blockDiagGL P (d * N) N k,
      map_add, map_add, map_newtonPowerSum, map_newtonPowerSum, map_newtonPowerSum,
      map_newtonPowerSum]
    have hfst : ∀ j, P.res split (P.res (MonoidHom.prodMap (blockDiagFamily R d N)
          (MonoidHom.id _)) (P.res (MonoidHom.fst _ _) (chernClass P (d * N) j))) =
        P.res (MonoidHom.pi fun a : Fin d ↦ Pi.evalMonoidHom _ a.castSucc)
          (P.res (blockDiagFamily R d N) (chernClass P (d * N) j)) := fun j ↦ by
      rw [← res_comp, ← res_comp, ← res_comp]; rfl
    have hsnd : ∀ j, P.res split (P.res (MonoidHom.prodMap (blockDiagFamily R d N)
          (MonoidHom.id _)) (P.res (MonoidHom.snd _ _) (chernClass P N j))) =
        P.res (Pi.evalMonoidHom _ (Fin.last d)) (chernClass P N j) := fun j ↦ by
      rw [← res_comp, ← res_comp]; rfl
    simp_rw [hfst, hsnd]
    rw [← map_newtonPowerSum, ih, map_sum, Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_newtonPowerSum]
    refine congrArg (fun f ↦ newtonPowerSum f k) (funext fun j ↦ ?_)
    rw [← res_comp]; rfl

/-- **Inner-Conjugation Equivariant Flag Automorphism** (`\label{def:ect-conj-hom}`):
for `g ∈ GL_M(R)`, the pair `(MulAut.conj g, glFlagAction R M k g)` is an equivariant automorphism
of `flagEquiv R M k`. -/
@[expose] def conjFlagHom (R : Type u) [CommRing R] (M k : ℕ) (g : GL (Fin M) R) :
    EquivHom (flagEquiv R M k) (flagEquiv R M k) where
  homGrp := (MulAut.conj g).toMonoidHom
  homScheme := (glFlagAction R M k g).asIso.hom
  comm h := by
    change (glFlagAction R M k h).asIso.hom ≫ (glFlagAction R M k g).asIso.hom =
      (glFlagAction R M k g).asIso.hom ≫ (glFlagAction R M k (g * h * g⁻¹)).asIso.hom
    rw [← CategoryTheory.Iso.trans_hom, ← CategoryTheory.Iso.trans_hom,
      ← CategoryTheory.Aut.mul_asIso, ← CategoryTheory.Aut.mul_asIso, ← map_mul, ← map_mul,
      mul_assoc, inv_mul_cancel, mul_one]

/-- **Inner-Conjugacy Invariance of Universal Equivariant Chern Classes**
(`\label{thm:ect-conj-inv}`): if the tautological class `ξ_0 ∈ H^*_{GL_M}(F_1(R^M))` is fixed by
`conjFlagHom R M 1 g`, then `chernClass P M k` is invariant under `MulAut.conj g` for all `k`. -/
theorem chernClass_innerConj_invariant {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
    (M : ℕ) (g : GL (Fin M) R)
    (htaut : ∀ hM : 0 < M,
      P.pullback (conjFlagHom R M 1 g) (P.tautClass M 0 hM) = P.tautClass M 0 hM)
    (k : ℕ) :
    P.res (MulAut.conj g).toMonoidHom (chernClass P M k) = chernClass P M k := by
  by_cases hM : 0 < M
  · rw [chernClass_of_pos P hM k]
    have hEq : (conjFlagHom R M 1 g).comp (flagTruncHom R M 0 1 (Nat.le_succ 0)) =
        (flagTruncHom R M 0 1 (Nat.le_succ 0)).comp
          (EquivHom.ofGroup R (MulAut.conj g).toMonoidHom) := by
      refine EquivHom.ext rfl ?_
      change (glFlagAction R M 1 g).asIso.hom ≫ flagTrunc R M 0 1 (Nat.le_succ 0) =
        flagTrunc R M 0 1 (Nat.le_succ 0) ≫ 𝟙 (AlgebraicGeometry.Spec (.of R))
      have h0 := flagTrunc_equivariant R M 0 1 (Nat.le_succ 0) g
      change (glFlagAction R M 1 g).asIso.hom ≫ flagTrunc R M 0 1 (Nat.le_succ 0) =
        flagTrunc R M 0 1 (Nat.le_succ 0) ≫ (1 : Aut (AlgebraicGeometry.Spec (.of R))).asIso.hom
        at h0
      rwa [CategoryTheory.Aut.one_asIso, CategoryTheory.Iso.refl_hom] at h0
    have hcomm : (P.pullback (conjFlagHom R M 1 g)).comp (P.flagPull M 0 1 (Nat.le_succ 0)) =
        (P.flagPull M 0 1 (Nat.le_succ 0)).comp (P.res (MulAut.conj g).toMonoidHom) :=
      (P.pullback_comp (conjFlagHom R M 1 g) (flagTruncHom R M 0 1 (Nat.le_succ 0))).symm.trans <|
        (congrArg P.pullback hEq).trans
          (P.pullback_comp (flagTruncHom R M 0 1 (Nat.le_succ 0))
            (EquivHom.ofGroup R (MulAut.conj g).toMonoidHom))
    exact grothendieckChern_pullback (P.step_projBasis M 0 hM) (P.step_projBasis M 0 hM)
      (P.res (MulAut.conj g).toMonoidHom) (P.pullback (conjFlagHom R M 1 g)) hcomm (htaut hM) k
  · obtain rfl : M = 0 := by omega
    cases k with
    | zero => simp [chernClass_zero]
    | succ m => simp [chernClass_eq_zero_of_lt P (Nat.succ_pos m)]

/-- **Base-Change Functoriality Between Equivariant Cohomology Packages**
(`\label{def:ect-bc-hom}`): a natural transformation `P_R → P_S` along `φ : R →+* S` compatible
with group restrictions and universal Chern classes. -/
structure EquivChernBaseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (P_R : EquivProjCohomPkg R) (P_S : EquivProjCohomPkg S) where
  /-- Ring homomorphism `H^*_H(Spec R) →+* H^*_H(Spec S)` for every discrete group `H`. -/
  map : ∀ {H : Type u} [Group H], P_R.cohom (specEquiv R H) →+* P_S.cohom (specEquiv S H)
  /-- Naturality with respect to group homomorphisms `H₁ →* H₂`. -/
  map_res : ∀ {H₁ H₂ : Type u} [Group H₁] [Group H₂] (ψ : H₁ →* H₂)
    (x : P_R.cohom (specEquiv R H₂)), map (P_R.res ψ x) = P_S.res ψ (map x)
  /-- Compatibility with universal Chern classes under `mapGL φ M : GL_M(R) →* GL_M(S)`. -/
  map_chern : ∀ (M k : ℕ),
    map (chernClass P_R M k) = P_S.res (mapGL φ M) (chernClass P_S M k)

/-- **Newton Power-Sum Galois Conjugate Splitting Formula** (`\label{thm:ect-newton-transfer}`):
after base change `R →+* R''` to a splitting extension with invertible Galois-Vandermonde matrix
`galoisVandermonde b σ`, the Newton power sums of `Res_{R'/R}(E_N)` split as the sum of the `d`
Galois-conjugate Newton power sums `∑_{a : Fin d} σ_a^*(N_k(c(E_N)))`. -/
theorem newtonPowerSum_weilRes_after_baseChange {R R' R'' : Type u} [CommRing R] [CommRing R']
    [CommRing R''] [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det)
    (P_R : EquivProjCohomPkg R) (P_R' : EquivProjCohomPkg R') (P_R'' : EquivProjCohomPkg R'')
    (bc : EquivChernBaseChange (algebraMap R R'') P_R P_R'')
    (conjBC : ∀ a : Fin d, EquivChernBaseChange (σ a).toRingHom P_R' P_R'')
    (N : ℕ)
    (hconj : ∀ hM : 0 < d * N,
      P_R''.pullback (conjFlagHom R'' (d * N) 1 (galoisConjGL b σ hV N))
        (P_R''.tautClass (d * N) 0 hM) = P_R''.tautClass (d * N) 0 hM)
    (k : ℕ) :
    bc.map (newtonPowerSum (fun j ↦ P_R.res (weilResGL b N) (chernClass P_R (d * N) j)) k) =
      ∑ a : Fin d, (conjBC a).map (newtonPowerSum (chernClass P_R' N) k) := by
  let gP := galoisConjGL b σ hV N
  let conjFam : GL (Fin N) R' →* (Fin d → GL (Fin N) R'') :=
    MonoidHom.pi fun a ↦ mapGL (σ a).toRingHom N
  have hgrp : (MulAut.conj gP).toMonoidHom.comp
      ((mapGL (algebraMap R R'') (d * N)).comp (weilResGL b N)) =
      (blockDiagFamily R'' d N).comp conjFam := by
    ext h i j
    have h1 := galoisConj_weilResGL b σ hV N h
    exact congrArg (fun u : GL (Fin (d * N)) R'' ↦ u.1 i j) h1
  have hstep : ∀ j, bc.map (P_R.res (weilResGL b N) (chernClass P_R (d * N) j)) =
      P_R''.res conjFam (P_R''.res (blockDiagFamily R'' d N) (chernClass P_R'' (d * N) j)) := by
    intro j
    rw [bc.map_res, bc.map_chern, ← res_comp]
    conv_lhs => rw [← chernClass_innerConj_invariant P_R'' (d * N) gP hconj j]
    rw [← res_comp, hgrp, res_comp]
  rw [map_newtonPowerSum]
  simp_rw [hstep]
  rw [← map_newtonPowerSum, newtonPowerSum_blockDiagFamily P_R'' d N k, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_newtonPowerSum, map_newtonPowerSum]
  refine congrArg (fun f ↦ newtonPowerSum f k) (funext fun j ↦ ?_)
  rw [(conjBC a).map_chern, ← res_comp]
  rfl

/-- **Exact Newton Power-Sum Transfer Formula** (`\label{thm:ect-newton-transfer}`):
`N_k(c(Res_{R'/R}(E))) = tr_{R'/R}(N_k(c(E)))` for any additive transfer `tr` satisfying Galois
base-change compatibility `bc (tr x) = ∑_a σ_a^*(x)` with injective base change `bc`. -/
theorem newtonPowerSum_weilRes_transfer {R R' R'' : Type u} [CommRing R] [CommRing R']
    [CommRing R''] [Algebra R R'] [Algebra R R''] {d : ℕ}
    (b : Module.Basis (Fin d) R R') (σ : Fin d → (R' →ₐ[R] R''))
    (hV : IsUnit (galoisVandermonde b σ).det)
    (P_R : EquivProjCohomPkg R) (P_R' : EquivProjCohomPkg R') (P_R'' : EquivProjCohomPkg R'')
    (bc : EquivChernBaseChange (algebraMap R R'') P_R P_R'')
    (conjBC : ∀ a : Fin d, EquivChernBaseChange (σ a).toRingHom P_R' P_R'')
    (N : ℕ)
    (hconj : ∀ hM : 0 < d * N,
      P_R''.pullback (conjFlagHom R'' (d * N) 1 (galoisConjGL b σ hV N))
        (P_R''.tautClass (d * N) 0 hM) = P_R''.tautClass (d * N) 0 hM)
    (hbc_inj : Function.Injective (bc.map (H := GL (Fin N) R')))
    (tr : P_R'.cohom (specEquiv R' (GL (Fin N) R')) →+ P_R.cohom (specEquiv R (GL (Fin N) R')))
    (htr : ∀ x, bc.map (tr x) = ∑ a : Fin d, (conjBC a).map x) (k : ℕ) :
    newtonPowerSum (fun j ↦ P_R.res (weilResGL b N) (chernClass P_R (d * N) j)) k =
      tr (newtonPowerSum (chernClass P_R' N) k) :=
  hbc_inj <| (newtonPowerSum_weilRes_after_baseChange b σ hV P_R P_R' P_R'' bc conjBC N hconj
    k).trans (htr _).symm

end NewtonTransfer

/-! ### 3. Kronecker Rank-1 Tensor-Twist Formula `c(E ⊗ L)` -/

section KroneckerTwist

/-- **Kronecker Rank-1 Scalar-Twist Homomorphism** `GL_N(R) × Rˣ →* GL_N(R)` sending
`(g, u) ↦ g · (u · I_N)` (`\label{def:ect-kronecker}`). -/
@[expose] def kroneckerTwistGL (R : Type u) [CommRing R] (N : ℕ) :
    GL (Fin N) R × Rˣ →* GL (Fin N) R where
  toFun p := p.1 * diagTorusHom R N (fun _ ↦ p.2)
  map_one' := by
    change 1 * diagTorusHom R N (fun _ ↦ (1 : Rˣ)) = 1
    rw [one_mul]
    exact map_one (diagTorusHom R N)
  map_mul' p q := by
    have hmul : diagTorusHom R N (fun _ ↦ p.2 * q.2) =
        diagTorusHom R N (fun _ ↦ p.2) * diagTorusHom R N (fun _ ↦ q.2) :=
      (diagTorusHom R N).map_mul (fun _ ↦ p.2) (fun _ ↦ q.2)
    have hcomm : q.1 * diagTorusHom R N (fun _ ↦ p.2) =
        diagTorusHom R N (fun _ ↦ p.2) * q.1 := by
      apply Units.ext; ext i j
      simp only [Units.val_mul, diagTorusHom_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_comm]
    change p.1 * q.1 * diagTorusHom R N (fun _ ↦ p.2 * q.2) =
      p.1 * diagTorusHom R N (fun _ ↦ p.2) * (q.1 * diagTorusHom R N (fun _ ↦ q.2))
    rw [hmul, mul_assoc p.1 q.1, ← mul_assoc q.1, hcomm, mul_assoc, mul_assoc]

/-- Evaluation of `kroneckerTwistGL` (`\label{lem:ect-kronecker}`). -/
@[simp] theorem kroneckerTwistGL_apply (R : Type u) [CommRing R] (N : ℕ)
    (g : GL (Fin N) R) (u : Rˣ) :
    kroneckerTwistGL R N (g, u) = g * diagTorusHom R N (fun _ ↦ u) := rfl

/-- Canonical identification `Rˣ →* GL_1(R)` (`\label{def:ect-kronecker}`). -/
@[expose] def lineCharGL (R : Type u) [CommRing R] : Rˣ →* GL (Fin 1) R :=
  (diagTorusHom R 1).comp { toFun := fun u _ ↦ u, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

/-- Evaluation of `lineCharGL` (`\label{lem:ect-kronecker}`). -/
@[simp] theorem lineCharGL_apply (R : Type u) [CommRing R] (u : Rˣ) :
    lineCharGL R u = diagTorusHom R 1 (fun _ ↦ u) := rfl

/-- `F_k(R^N)` equipped with the `GL_N(R) × Rˣ`-action via projection onto `GL_N(R)`
(`\label{def:ect-kronecker}`). -/
abbrev twistFlagEquiv (R : Type u) [CommRing R] (N k : ℕ) : EquivScheme.{u} :=
  ⟨GL (Fin N) R × Rˣ, flagScheme R N k, (glFlagAction R N k).comp (MonoidHom.fst _ _)⟩

/-- Equivariant projection `twistFlagEquiv R N k ⟶ flagEquiv R N k` (`\label{def:ect-kronecker}`).
-/
@[expose] def twistFlagProjHom (R : Type u) [CommRing R] (N k : ℕ) :
    EquivHom (twistFlagEquiv R N k) (flagEquiv R N k) :=
  ⟨MonoidHom.fst _ _, 𝟙 (flagScheme R N k), fun _ ↦ by simp⟩

/-- Equivariant tensor-twist morphism `twistFlagEquiv R N k ⟶ flagEquiv R N k` covering
`kroneckerTwistGL R N`, whose equivariance uses `glFlagAction_scalar_eq_one`
(`\label{def:ect-kronecker}`). -/
@[expose] def twistFlagMulHom (R : Type u) [CommRing R] (N k : ℕ) :
    EquivHom (twistFlagEquiv R N k) (flagEquiv R N k) :=
  ⟨kroneckerTwistGL R N, 𝟙 (flagScheme R N k), fun p ↦ by
    simp only [Category.comp_id, Category.id_comp, MonoidHom.comp_apply, MonoidHom.coe_fst,
      kroneckerTwistGL, MonoidHom.coe_mk, OneHom.coe_mk, map_mul,
      glFlagAction_scalar_eq_one R N k p.2, mul_one]⟩

/-- Equivariant structure morphism `twistFlagEquiv R N N ⟶ Spec R` (`\label{def:ect-kronecker}`).
-/
@[expose] def twistFlagBaseHom (R : Type u) [CommRing R] (N : ℕ) :
    EquivHom (twistFlagEquiv R N N) (specEquiv R (GL (Fin N) R × Rˣ)) :=
  ⟨MonoidHom.id _, flagToSpec R N N, fun p ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.id_apply,
      MonoidHom.one_apply, CategoryTheory.Aut.one_asIso, CategoryTheory.Iso.refl_hom,
      Category.comp_id, glFlagAction_toSpec]⟩

/-- **Kronecker Rank-1 Tensor-Twist Chern Class Formula `c_k(E ⊗ L)`**
(`\label{thm:ect-kronecker}`): for any rank `N`, if pullback along `twistFlagBaseHom R N` is
injective and the split roots shift by `+ y`, then
`c_k(E ⊗ L) = ∑_{j=0}^k C(N - j, k - j) c_j(E) y^{k-j}`. -/
theorem chernClass_kroneckerTwist {R : Type u} [CommRing R] (P : EquivProjCohomPkg R) (N : ℕ)
    (y : P.cohom (specEquiv R (GL (Fin N) R × Rˣ)))
    (hinj : Function.Injective (P.pullback (twistFlagBaseHom R N)))
    (hshift : ∀ j : Fin N,
      P.pullback (twistFlagMulHom R N N) (flagSplitRoot P N j) =
        P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j) +
          P.pullback (twistFlagBaseHom R N) y)
    (k : ℕ) :
    P.res (kroneckerTwistGL R N) (chernClass P N k) =
      ∑ j ∈ Finset.range (k + 1),
        (((N - j).choose (k - j) : ℕ) : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) *
          P.res (MonoidHom.fst _ _) (chernClass P N j) * y ^ (k - j) := by
  let f := P.pullback (twistFlagBaseHom R N)
  have hpoly : ∀ (u : EquivHom (twistFlagEquiv R N N) (flagEquiv R N N))
      (_ : u.homScheme = 𝟙 (flagScheme R N N)),
      (chernTotalPoly (fun j ↦ P.res u.homGrp (chernClass P N j)) N).map f =
        ∏ j : Fin N, (1 + C (P.pullback u (flagSplitRoot P N j)) * X) := fun u hu ↦ by
    have hsp := congrArg (Polynomial.map (P.pullback u)) (flagSplitting_totalPoly P N)
    rw [Polynomial.map_map, Polynomial.map_prod] at hsp
    have hEq : u.comp (flagTruncHom R N 0 N (Nat.zero_le N)) =
        (twistFlagBaseHom R N).comp (EquivHom.ofGroup R u.homGrp) := by
      refine EquivHom.ext rfl ?_
      change u.homScheme ≫ flagTrunc R N 0 N (Nat.zero_le N) =
        flagToSpec R N N ≫ 𝟙 (AlgebraicGeometry.Spec (.of R))
      rw [hu, Category.id_comp, Category.comp_id, flagTrunc_zero]
    have hcomp : (P.pullback u).comp (flagFullPullback P N) = f.comp (P.res u.homGrp) :=
      (P.pullback_comp u (flagTruncHom R N 0 N (Nat.zero_le N))).symm.trans <|
        (congrArg P.pullback hEq).trans
          (P.pullback_comp (twistFlagBaseHom R N) (EquivHom.ofGroup R u.homGrp))
    rw [← map_chernTotalPoly, Polynomial.map_map, ← hcomp, hsp]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hE := hpoly (twistFlagProjHom R N N) rfl
  have hEL : (chernTotalPoly (fun j ↦ P.res (kroneckerTwistGL R N) (chernClass P N j)) N).map f =
      ∏ j : Fin N, (1 + C (P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j) + f y) * X) :=
    (hpoly (twistFlagMulHom R N N) rfl).trans <|
      Finset.prod_congr rfl fun j _ ↦ by rw [hshift j]
  exact tensorLine_of_splitting f hinj y
    (fun j hj ↦ by simp [chernClass_eq_zero_of_lt P hj])
    (fun j hj ↦ by simp [chernClass_eq_zero_of_lt P hj]) hE hEL k

/-- **First Chern Class Tensor-Twist Formula** `c_1(E ⊗ L) = c_1(E) + N · y`
(`\label{thm:ect-kronecker}`). -/
theorem firstChern_kroneckerTwist {R : Type u} [CommRing R] (P : EquivProjCohomPkg R) (N : ℕ)
    (y : P.cohom (specEquiv R (GL (Fin N) R × Rˣ)))
    (hinj : Function.Injective (P.pullback (twistFlagBaseHom R N)))
    (hshift : ∀ j : Fin N,
      P.pullback (twistFlagMulHom R N N) (flagSplitRoot P N j) =
        P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j) +
          P.pullback (twistFlagBaseHom R N) y) :
    P.res (kroneckerTwistGL R N) (chernClass P N 1) =
      P.res (MonoidHom.fst _ _) (chernClass P N 1) +
        (N : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) * y := by
  rw [chernClass_kroneckerTwist P N y hinj hshift 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_one_right, chernClass_zero, map_one, mul_one, pow_one,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
  ring

/-- **Second Chern Class Tensor-Twist Formula**
`c_2(E ⊗ L) = c_2(E) + (N - 1) c_1(E) y + C(N, 2) y^2` (`\label{thm:ect-kronecker}`). -/
theorem secondChern_kroneckerTwist {R : Type u} [CommRing R] (P : EquivProjCohomPkg R) (N : ℕ)
    (y : P.cohom (specEquiv R (GL (Fin N) R × Rˣ)))
    (hinj : Function.Injective (P.pullback (twistFlagBaseHom R N)))
    (hshift : ∀ j : Fin N,
      P.pullback (twistFlagMulHom R N N) (flagSplitRoot P N j) =
        P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j) +
          P.pullback (twistFlagBaseHom R N) y) :
    P.res (kroneckerTwistGL R N) (chernClass P N 2) =
      P.res (MonoidHom.fst _ _) (chernClass P N 2) +
        ((N - 1 : ℕ) : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) *
          P.res (MonoidHom.fst _ _) (chernClass P N 1) * y +
        ((N.choose 2 : ℕ) : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) * y ^ 2 := by
  rw [chernClass_kroneckerTwist P N y hinj hshift 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, chernClass_zero, map_one, mul_one, Nat.reduceSub, Nat.choose_one_right,
    pow_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
  ring

/-- **Reduced-Bott Tensor-Twist Formula** (`\label{thm:ect-kronecker}`):
for any rank-`2N` sequence `cRB` splitting over `twistFlagBaseHom` with roots `x_j + f y` and
`-f y` (the latter of multiplicity `N`), `cRB (k + 1)` expands as
`c_{k+1}(E) - k c_k(E) y + ∑_{d=2}^{k+1} reducedBottIntCoeff N (k+1-d) d * c_{k+1-d}(E) * y^d`
(rank-independent in the linear `y`-term `-k c_k(E) y`, rank-dependent for `d ≥ 2`). -/
theorem reducedBott_kroneckerTwist {R : Type u} [CommRing R] (P : EquivProjCohomPkg R) (N : ℕ)
    (y : P.cohom (specEquiv R (GL (Fin N) R × Rˣ)))
    (cRB : ℕ → P.cohom (specEquiv R (GL (Fin N) R × Rˣ)))
    (hinj : Function.Injective (P.pullback (twistFlagBaseHom R N)))
    (hzRB : ∀ k, N + N < k → cRB k = 0)
    (hRB : (chernTotalPoly cRB (N + N)).map (P.pullback (twistFlagBaseHom R N)) =
      (∏ j : Fin N, (1 + C (P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j) +
        P.pullback (twistFlagBaseHom R N) y) * X)) *
      (1 - C (P.pullback (twistFlagBaseHom R N) y) * X) ^ N) (k : ℕ) :
    cRB (k + 1) =
      P.res (MonoidHom.fst _ _) (chernClass P N (k + 1)) -
        (k : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) *
          P.res (MonoidHom.fst _ _) (chernClass P N k) * y +
        ∑ d ∈ Finset.Icc 2 (k + 1),
          (reducedBottIntCoeff N (k + 1 - d) d : P.cohom (specEquiv R (GL (Fin N) R × Rˣ))) *
            P.res (MonoidHom.fst _ _) (chernClass P N (k + 1 - d)) * y ^ d := by
  let f := P.pullback (twistFlagBaseHom R N)
  have hE : (chernTotalPoly (fun j ↦ P.res (MonoidHom.fst _ _) (chernClass P N j)) N).map f =
      ∏ j : Fin N, (1 + C (P.pullback (twistFlagProjHom R N N) (flagSplitRoot P N j)) * X) := by
    have hsp := congrArg (Polynomial.map (P.pullback (twistFlagProjHom R N N)))
      (flagSplitting_totalPoly P N)
    rw [Polynomial.map_map, Polynomial.map_prod] at hsp
    have hEq : (twistFlagProjHom R N N).comp (flagTruncHom R N 0 N (Nat.zero_le N)) =
        (twistFlagBaseHom R N).comp (EquivHom.ofGroup R (MonoidHom.fst _ _)) := by
      refine EquivHom.ext rfl ?_
      change 𝟙 (flagScheme R N N) ≫ flagTrunc R N 0 N (Nat.zero_le N) =
        flagToSpec R N N ≫ 𝟙 (AlgebraicGeometry.Spec (.of R))
      rw [Category.id_comp, Category.comp_id, flagTrunc_zero]
    have hcomp : (P.pullback (twistFlagProjHom R N N)).comp (flagFullPullback P N) =
        f.comp (P.res (MonoidHom.fst _ _)) :=
      (P.pullback_comp (twistFlagProjHom R N N) (flagTruncHom R N 0 N (Nat.zero_le N))).symm.trans
        <| (congrArg P.pullback hEq).trans
          (P.pullback_comp (twistFlagBaseHom R N) (EquivHom.ofGroup R (MonoidHom.fst _ _)))
    rw [← map_chernTotalPoly, Polynomial.map_map, ← hcomp, hsp]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  exact reducedBott_of_splitting f hinj y
    (fun j hj ↦ by simp [chernClass_eq_zero_of_lt P hj]) hzRB hE hRB k

end KroneckerTwist

/-! ### 4. Closed Ground Realizations and Drop-One Sharpness Probes -/

section GroundAndSharpness

/-- **Quadratic Splitting Ground Realization `ℚ(√2)/ℚ`** (`\label{prop:ect-ground-quad}`):
constructs `K = ℚ[X]/(X^2 - 2)` with power basis `b = (1, √2)` and Galois conjugates
`σ = (id, √2 ↦ -√2)`, verifies `det(V) = -2√2 ∈ Kˣ`, splits `K ⊗[ℚ] K ≃ₐ[K] K^2`,
and verifies `galoisConj_weilResGL` on explicit matrices in `GL_1(K)` and `GL_2(K)`. -/
theorem ground_quadratic_galoisSplit_and_conj :
    let f : ℚ[X] := X ^ 2 - C (2 : ℚ)
    let K := AdjoinRoot f
    let α : K := AdjoinRoot.root f
    ∃ (b : Module.Basis (Fin 2) ℚ K) (σ : Fin 2 → (K →ₐ[ℚ] K))
      (hV : IsUnit (galoisVandermonde b σ).det)
      (g₁ : GL (Fin 1) K) (g₂ : GL (Fin 2) K),
      (galoisVandermonde b σ).det = -((2 : K) * α) ∧
      galoisSplitEquiv b σ hV ((1 : K) ⊗ₜ[ℚ] α) = ![α, -α] ∧
      (weilResGL b 1 g₁).1 = !![(0 : ℚ), 2; 1, 0] ∧
      g₂.1 = !![(1 : K), α; 0, 1] ∧
      galoisConjGL b σ hV 1 * mapGL (algebraMap ℚ K) (2 * 1) (weilResGL b 1 g₁) *
          (galoisConjGL b σ hV 1)⁻¹ =
        blockDiagFamily K 2 1 (fun a ↦ mapGL (σ a).toRingHom 1 g₁) ∧
      galoisConjGL b σ hV 2 * mapGL (algebraMap ℚ K) (2 * 2) (weilResGL b 2 g₂) *
          (galoisConjGL b σ hV 2)⁻¹ =
        blockDiagFamily K 2 2 (fun a ↦ mapGL (σ a).toRingHom 2 g₂) := by
  intro f K α
  have hmon : f.Monic := monic_X_pow_sub_C (2 : ℚ) (by omega)
  have hdeg : f.natDegree = 2 := natDegree_X_pow_sub_C (2 : ℚ)
  let pb := AdjoinRoot.powerBasis' hmon
  let b : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (finCongr hdeg)
  have hbc : ∀ c : Fin 2, b c = α ^ c.1 := fun c ↦ by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  have hb0 : b 0 = 1 := by rw [hbc 0]; exact pow_zero α
  have hb1 : b 1 = α := by rw [hbc 1]; exact pow_one α
  have hα2 : α ^ 2 = (2 : K) := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C] at h0
    have h2 : AdjoinRoot.of f (2 : ℚ) = (2 : K) := map_ofNat (AdjoinRoot.of f) 2
    rw [h2] at h0
    exact sub_eq_zero.mp h0
  let σ₁ : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) (-α) (by
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, hα2]
    have h2 : (Algebra.ofId ℚ K : ℚ →+* K) (2 : ℚ) = (2 : K) := map_ofNat _ 2
    rw [h2, sub_self])
  let σ : Fin 2 → (K →ₐ[ℚ] K) := ![AlgHom.id ℚ K, σ₁]
  have hσ0 : σ 0 = AlgHom.id ℚ K := rfl
  have hσ1_α : σ 1 α = -α := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) (-α) _
  have hVdet : (galoisVandermonde b σ).det = -((2 : K) * α) := by
    rw [Matrix.det_fin_two]
    simp only [galoisVandermonde_apply, hb0, hb1, hσ0, AlgHom.id_apply, map_one, hσ1_α]
    ring
  have hα_inv : α * ((1 / 2 : ℚ) • α) = 1 := by
    rw [mul_comm, Algebra.smul_mul_assoc, ← sq, hα2, Algebra.smul_def]
    have h2 : (2 : K) = algebraMap ℚ K 2 := (map_ofNat (algebraMap ℚ K) 2).symm
    rw [h2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
  have hα_unit : IsUnit α := isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℚ) • α, hα_inv⟩
  have h2_unit : IsUnit (2 : K) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    have hm := hq.map (algebraMap ℚ K)
    rwa [map_ofNat] at hm
  have hV : IsUnit (galoisVandermonde b σ).det := by
    rw [hVdet]
    exact (h2_unit.mul hα_unit).neg
  let g₁ : GL (Fin 1) K := Units.mkOfMulEqOne !![α] !![(1 / 2 : ℚ) • α] (by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.one_apply_eq]
    exact hα_inv)
  let g₂ : GL (Fin 2) K := Units.mkOfMulEqOne !![1, α; 0, 1] !![1, -α; 0, 1] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hsplit : galoisSplitEquiv b σ hV ((1 : K) ⊗ₜ[ℚ] α) = ![α, -α] := by
    ext a; fin_cases a
    · simp [hσ0]
    · simp [hσ1_α]
  have hres1 : (weilResGL b 1 g₁).1 = !![(0 : ℚ), 2; 1, 0] := by
    have hmul0 : b.repr (α * b 0) = Finsupp.single (1 : Fin 2) (1 : ℚ) := by
      rw [hb0, mul_one, ← hb1, b.repr_self]
    have hmul1 : b.repr (α * b 1) = Finsupp.single (0 : Fin 2) (2 : ℚ) := by
      have h2eq : α * b 1 = (2 : ℚ) • b 0 := by
        rw [hb1, ← sq, hα2, hb0, Algebra.smul_def, mul_one, map_ofNat]
      rw [h2eq, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    ext p q
    fin_cases p <;> fin_cases q
    · change (weilResGL b 1 g₁).1 (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
        (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = (0 : ℚ)
      rw [weilResGL_val, weilResMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
      simp [g₁, hmul0]
    · change (weilResGL b 1 g₁).1 (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
        (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = (2 : ℚ)
      rw [weilResGL_val, weilResMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
      simp [g₁, hmul1]
    · change (weilResGL b 1 g₁).1 (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
        (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = (1 : ℚ)
      rw [weilResGL_val, weilResMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
      simp [g₁, hmul0]
    · change (weilResGL b 1 g₁).1 (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
        (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = (0 : ℚ)
      rw [weilResGL_val, weilResMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
      simp [g₁, hmul1]
  exact ⟨b, σ, hV, g₁, g₂, hVdet, hsplit, hres1, rfl, galoisConj_weilResGL b σ hV 1 g₁,
    galoisConj_weilResGL b σ hV 2 g₂⟩

/-- **Cubic Finite Étale Splitting Ground Realization over `ZMod 7`**
(`\label{prop:ect-ground-cubic}`): for `R' = (ZMod 7)[X]/(X^3 - 1)` (free rank `3`, with `3`
invertible in `ZMod 7`), the three evaluations `root ↦ 1, 2, 4` have invertible Vandermonde
determinant `6 ∈ (ZMod 7)ˣ`, split `ZMod 7 ⊗[ZMod 7] R' ≃ₐ[ZMod 7] (Fin 3 → ZMod 7)`, and satisfy
`galoisConj_weilResGL` on explicit matrices in `GL_1(R')` and `GL_2(R')`. -/
theorem ground_cubic_zmod7_galoisSplit_and_conj :
    let f : (ZMod 7)[X] := X ^ 3 - C (1 : ZMod 7)
    let R' := AdjoinRoot f
    ∃ (b : Module.Basis (Fin 3) (ZMod 7) R') (σ : Fin 3 → (R' →ₐ[ZMod 7] ZMod 7))
      (hV : IsUnit (galoisVandermonde b σ).det)
      (g₁ : GL (Fin 1) R') (g₂ : GL (Fin 2) R'),
      (galoisVandermonde b σ).det = (6 : ZMod 7) ∧
      galoisSplitEquiv b σ hV ((1 : ZMod 7) ⊗ₜ[ZMod 7] AdjoinRoot.root f) = ![1, 2, 4] ∧
      g₁.1 = !![AdjoinRoot.root f] ∧
      g₂.1 = !![(1 : R'), AdjoinRoot.root f; 0, 1] ∧
      galoisConjGL b σ hV 1 * mapGL (RingHom.id (ZMod 7)) (3 * 1) (weilResGL b 1 g₁) *
          (galoisConjGL b σ hV 1)⁻¹ =
        blockDiagFamily (ZMod 7) 3 1 (fun a ↦ mapGL (σ a).toRingHom 1 g₁) ∧
      galoisConjGL b σ hV 2 * mapGL (RingHom.id (ZMod 7)) (3 * 2) (weilResGL b 2 g₂) *
          (galoisConjGL b σ hV 2)⁻¹ =
        blockDiagFamily (ZMod 7) 3 2 (fun a ↦ mapGL (σ a).toRingHom 2 g₂) := by
  intro f R'
  have hmon : f.Monic := monic_X_pow_sub_C (1 : ZMod 7) (by omega)
  have hdeg : f.natDegree = 3 :=
    @natDegree_X_pow_sub_C (ZMod 7) 3 _
      ⟨⟨0, 1, fun h ↦ by cases congrArg ZMod.val h⟩⟩ (1 : ZMod 7)
  let pb := AdjoinRoot.powerBasis' hmon
  let b : Module.Basis (Fin 3) (ZMod 7) R' := pb.basis.reindex (finCongr hdeg)
  let rts : Fin 3 → ZMod 7 := ![1, 2, 4]
  have hrt : ∀ a : Fin 3, f.eval₂ (AlgHom.id (ZMod 7) (ZMod 7)) (rts a) = 0 := fun a ↦ by
    fin_cases a <;> simp [f, rts] <;> rfl
  let σ : Fin 3 → (R' →ₐ[ZMod 7] ZMod 7) :=
    fun a ↦ AdjoinRoot.liftAlgHom f (AlgHom.id (ZMod 7) (ZMod 7)) (rts a) (hrt a)
  have hVval : galoisVandermonde b σ = !![(1 : ZMod 7), 1, 1; 1, 2, 4; 1, 4, 2] := by
    ext a c
    have hbc : b c = AdjoinRoot.root f ^ c.1 := by
      rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
      rfl
    rw [galoisVandermonde_apply, hbc, map_pow,
      show σ a (AdjoinRoot.root f) = rts a from AdjoinRoot.liftAlgHom_root f _ _ _]
    fin_cases a <;> fin_cases c <;>
      simp only [rts, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.of_apply, Matrix.cons_val'] <;> rfl
  have hVdet : (galoisVandermonde b σ).det = (6 : ZMod 7) := by
    rw [hVval, Matrix.det_fin_three]; rfl
  have hV : IsUnit (galoisVandermonde b σ).det := by
    rw [hVdet]
    exact isUnit_iff_exists_inv.mpr ⟨(6 : ZMod 7), rfl⟩
  let α : R' := AdjoinRoot.root f
  have hα3 : α ^ 3 = 1 := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C] at h0
    have h1 : AdjoinRoot.of f (1 : ZMod 7) = 1 := map_one (AdjoinRoot.of f)
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  let g₁ : GL (Fin 1) R' := Units.mkOfMulEqOne !![α] !![α ^ 2] (by
    ext i j; fin_cases i; fin_cases j
    dsimp only
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    change α * α ^ 2 = 1
    rw [← pow_succ', hα3])
  let g₂ : GL (Fin 2) R' := Units.mkOfMulEqOne !![1, α; 0, 1] !![1, -α; 0, 1] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hsplit : galoisSplitEquiv b σ hV ((1 : ZMod 7) ⊗ₜ[ZMod 7] α) = ![1, 2, 4] := by
    ext a
    rw [galoisSplitEquiv_tmul, one_mul,
      show σ a α = rts a from AdjoinRoot.liftAlgHom_root f _ _ _]
  exact ⟨b, σ, hV, g₁, g₂, hVdet, hsplit, rfl, rfl, galoisConj_weilResGL b σ hV 1 g₁,
    galoisConj_weilResGL b σ hV 2 g₂⟩

/-- **Concrete Newton Power-Sum Transfer & Kronecker Tensor-Twist Computations**
(`\label{prop:ect-ground-newton}`): verifies `newtonPowerSum_of_cauchyMul` for `N_1, N_2, N_3` on
two nontrivial rank-2 bundles over `ℤ` and verifies `tensorLine_of_splitting` at ranks `N = 2, 3`
for explicit nonzero twist parameter `y`. -/
theorem ground_newtonTransfer_and_kroneckerTwist :
    let c₁ : ℕ → ℤ | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
    let c₂ : ℕ → ℤ | 0 => 1 | 1 => 4 | 2 => 1 | _ => 0
    let csum : ℕ → ℤ := fun k ↦ ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₂ p.2
    let cE2 : ℕ → ℤ | 0 => 1 | 1 => 5 | 2 => 6 | _ => 0
    let cEL2 : ℕ → ℤ | 0 => 1 | 1 => 9 | 2 => 20 | _ => 0
    let cE3 : ℕ → ℤ | 0 => 1 | 1 => 6 | 2 => 11 | 3 => 6 | _ => 0
    let cEL3 : ℕ → ℤ | 0 => 1 | 1 => 9 | 2 => 26 | 3 => 24 | _ => 0
    (newtonPowerSum csum 1 = newtonPowerSum c₁ 1 + newtonPowerSum c₂ 1 ∧
      newtonPowerSum csum 2 = newtonPowerSum c₁ 2 + newtonPowerSum c₂ 2 ∧
      newtonPowerSum csum 3 = newtonPowerSum c₁ 3 + newtonPowerSum c₂ 3 ∧
      newtonPowerSum csum 2 = 19) ∧
    (cEL2 1 = cE2 1 + 2 * (2 : ℤ) ∧ cEL2 2 = cE2 2 + cE2 1 * 2 + (2 : ℤ) ^ 2) ∧
    (cEL3 1 = cE3 1 + 3 * (1 : ℤ) ∧ cEL3 2 = cE3 2 + 2 * cE3 1 * 1 + 3 * (1 : ℤ) ^ 2 ∧
      cEL3 3 = cE3 3 + cE3 2 * 1 + cE3 1 * (1 : ℤ) ^ 2 + (1 : ℤ) ^ 3) := by
  intro c₁ c₂ csum cE2 cEL2 cE3 cEL3
  have h1 := newtonPowerSum_of_cauchyMul (c₁ := c₁) (c₂ := c₂) (c := csum) rfl rfl (fun _ ↦ rfl) 1
  have h2 := newtonPowerSum_of_cauchyMul (c₁ := c₁) (c₂ := c₂) (c := csum) rfl rfl (fun _ ↦ rfl) 2
  have h3 := newtonPowerSum_of_cauchyMul (c₁ := c₁) (c₂ := c₂) (c := csum) rfl rfl (fun _ ↦ rfl) 3
  have hval2 : newtonPowerSum csum 2 = 19 := by
    rw [h2, newtonPowerSum_two, newtonPowerSum_two]; norm_num [c₁, c₂]
  have hpoly2 : ∀ c : ℕ → ℤ,
      chernTotalPoly c 2 = C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 := fun c ↦ by
    ext d
    rw [coeff_chernTotalPoly, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X,
      coeff_C_mul, coeff_X_pow]
    rcases d with _ | _ | _ | d
    · simp
    · simp
    · simp
    · have h1 : ¬ d + 3 ≤ 2 := by omega
      have h2 : d + 3 ≠ 2 := by omega
      simp [h1, h2]
  have hpoly3 : ∀ c : ℕ → ℤ,
      chernTotalPoly c 3 = C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 := fun c ↦ by
    ext d
    rw [coeff_chernTotalPoly, coeff_add, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X,
      coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
    rcases d with _ | _ | _ | _ | d
    · simp
    · simp
    · simp
    · simp
    · have h1 : ¬ d + 4 ≤ 3 := by omega
      have h2 : d + 4 ≠ 2 := by omega
      have h3 : d + 4 ≠ 3 := by omega
      simp [h1, h2, h3]
  have ht2 : cEL2 1 = cE2 1 + 2 * (2 : ℤ) ∧ cEL2 2 = cE2 2 + cE2 1 * 2 + (2 : ℤ) ^ 2 := by
    have hs : ∀ k, cEL2 k = ∑ j ∈ Finset.range (k + 1),
        (((2 - j).choose (k - j) : ℕ) : ℤ) * cE2 j * (2 : ℤ) ^ (k - j) :=
      tensorLine_of_splitting (RingHom.id ℤ) Function.injective_id (N := 2) (c := cE2)
        (cL := cEL2) 2
        (fun k hk ↦ by rcases k with _ | _ | _ | k <;> first | omega | rfl)
        (fun k hk ↦ by rcases k with _ | _ | _ | k <;> first | omega | rfl)
        (x := ![2, 3])
        (by
          rw [Polynomial.map_id, hpoly2, Fin.prod_univ_two]
          simp only [cE2, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_ofNat]
          ring)
        (by
          rw [Polynomial.map_id, hpoly2, Fin.prod_univ_two]
          simp only [cEL2, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_one, map_ofNat]
          ring)
    refine ⟨?_, ?_⟩
    · rw [hs 1, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [cE2]
    · rw [hs 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [cE2]
  have ht3 : cEL3 1 = cE3 1 + 3 * (1 : ℤ) ∧
      cEL3 2 = cE3 2 + 2 * cE3 1 * 1 + 3 * (1 : ℤ) ^ 2 ∧
      cEL3 3 = cE3 3 + cE3 2 * 1 + cE3 1 * (1 : ℤ) ^ 2 + (1 : ℤ) ^ 3 := by
    have hs : ∀ k, cEL3 k = ∑ j ∈ Finset.range (k + 1),
        (((3 - j).choose (k - j) : ℕ) : ℤ) * cE3 j * (1 : ℤ) ^ (k - j) :=
      tensorLine_of_splitting (RingHom.id ℤ) Function.injective_id (N := 3) (c := cE3)
        (cL := cEL3) 1
        (fun k hk ↦ by rcases k with _ | _ | _ | _ | k <;> first | omega | rfl)
        (fun k hk ↦ by rcases k with _ | _ | _ | _ | k <;> first | omega | rfl)
        (x := ![1, 2, 3])
        (by
          rw [Polynomial.map_id, hpoly3, Fin.prod_univ_three]
          simp only [cE3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, map_one, map_ofNat]
          ring)
        (by
          rw [Polynomial.map_id, hpoly3, Fin.prod_univ_three]
          simp only [cEL3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, map_add, map_one, map_ofNat]
          ring)
    refine ⟨?_, ?_, ?_⟩
    · rw [hs 1, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [cE3]
    · rw [hs 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [cE3]
    · rw [hs 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]; norm_num [cE3]
  exact ⟨⟨h1, h2, h3, hval2⟩, ht2, ht3⟩

/-- **Drop-One Sharpness Probe 1 (Étale Hypothesis)** (`\label{prop:ect-sharpness}`): the ramified
algebra `ℚ[X]/(X^2)` admits a rank-`2` `ℚ`-basis, and for every `ℚ`-basis `b` and every `2`-tuple
`σ` of `ℚ`-algebra homomorphisms into `ℚ`, the Galois-Vandermonde matrix is singular (`det V = 0`).
-/
theorem sharpness_ramified_vandermonde_singular :
    let f : ℚ[X] := X ^ 2
    Nonempty (Module.Basis (Fin 2) ℚ (AdjoinRoot f)) ∧
      ∀ (b : Module.Basis (Fin 2) ℚ (AdjoinRoot f)) (σ : Fin 2 → (AdjoinRoot f →ₐ[ℚ] ℚ)),
        ¬ IsUnit (galoisVandermonde b σ).det := by
  intro f
  have hmon : f.Monic := monic_X_pow 2
  have hdeg : f.natDegree = 2 := natDegree_X_pow 2
  refine ⟨⟨(AdjoinRoot.powerBasis' hmon).basis.reindex (finCongr hdeg)⟩, fun b σ hU ↦ ?_⟩
  have h0 : ∀ a : Fin 2, σ a (AdjoinRoot.root f) = 0 := fun a ↦ by
    have hsq : σ a (AdjoinRoot.root f) ^ 2 = 0 := by
      rw [← map_pow]
      have hr := AdjoinRoot.eval₂_root f
      simp only [f, eval₂_X_pow] at hr
      rw [hr, map_zero]
    exact sq_eq_zero_iff.mp hsq
  have hσ : σ 0 = σ 1 := AdjoinRoot.algHom_ext ((h0 0).trans (h0 1).symm)
  have hdet : (galoisVandermonde b σ).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [galoisVandermonde_apply, hσ]
    ring
  rw [hdet] at hU
  exact not_isUnit_zero hU

/-- **Drop-One Sharpness Probe 2 (Splitting Extension Necessity)** (`\label{prop:ect-sharpness}`):
the Weil-restricted matrix `!![0, 2; 1, 0] ∈ GL_2(ℚ)` of `√2 ∈ GL_1(ℚ(√2))` has no eigenvalue over
`ℚ` (`det(M - λI) ≠ 0` for all `λ : ℚ`), so base change to a splitting extension `R''` is necessary
to diagonalize `Res_{R'/R}`. -/
theorem sharpness_weilRes_no_rational_eigenvalue :
    ∀ t : ℚ, (!![(0 : ℚ), 2; 1, 0] - t • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det ≠ 0 := by
  intro t hdet
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, zero_ne_one, one_ne_zero] at hdet
  have hsq : t ^ 2 = 2 := by linarith
  have hnum : (t.num : ℚ) ^ 2 = 2 * (t.den : ℚ) ^ 2 := by
    have hden : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    have hq : ((t.num : ℚ) / (t.den : ℚ)) ^ 2 * (t.den : ℚ) ^ 2 = 2 * (t.den : ℚ) ^ 2 := by
      rw [Rat.num_div_den, hsq]
    rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden)] at hq
  have hint : t.num ^ 2 = 2 * (t.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : t.num.natAbs ^ 2 = 2 * t.den ^ 2 := by
    zify
    rw [sq_abs]
    exact hint
  have hcop : Nat.Coprime t.num.natAbs t.den := t.reduced
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨t.den ^ 2, hnat⟩
  have h4 : 2 * t.den ^ 2 = 4 * k ^ 2 := by rw [← hnat, hk]; ring
  have h2dvd_d : 2 ∣ t.den :=
    Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨k ^ 2, by omega⟩
  have h2dvd_one : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ h2dvd_d
  omega

/-- **Drop-One Sharpness Probe 3 (Newton vs Raw `c_k`)** (`\label{prop:ect-sharpness}`): for two
line bundles with `c_1 = 1` over `ℤ`, the second Chern class `c_2` of their Whitney sum is NOT
additive (`1 ≠ 0 + 0`), whereas the Newton power sum `N_2` IS additive (`2 = 1 + 1`). -/
theorem sharpness_c2_not_additive_vs_newtonPowerSum_additive :
    let c₁ : ℕ → ℤ | 0 => 1 | 1 => 1 | _ => 0
    let csum : ℕ → ℤ := fun k ↦ ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₁ p.2
    csum 2 ≠ c₁ 2 + c₁ 2 ∧ newtonPowerSum csum 2 = newtonPowerSum c₁ 2 + newtonPowerSum c₁ 2 := by
  intro c₁ csum
  refine ⟨?_, newtonPowerSum_of_cauchyMul (c₁ := c₁) (c₂ := c₁) (c := csum) rfl rfl (fun _ ↦ rfl)
    2⟩
  have h2 : csum 2 = 1 := by
    simp only [csum, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    norm_num [c₁]
  rw [h2]; norm_num [c₁]

/-- **Drop-One Sharpness Probe 4 (Nontrivial Kronecker Twist)** (`\label{prop:ect-sharpness}`):
twisting the trivial rank-2 bundle `c = (1, 0, 0)` by a nonzero class `y = 1 ∈ ℤ` produces
`c_2(E ⊗ L) = 1 ≠ 0 = c_2(E)`. -/
theorem sharpness_kroneckerTwist_nontrivial :
    let cE : ℕ → ℤ | 0 => 1 | _ => 0
    let cEL : ℕ → ℤ := fun k ↦
      ∑ j ∈ Finset.range (k + 1), (((2 - j).choose (k - j) : ℕ) : ℤ) * cE j * (1 : ℤ) ^ (k - j)
    cEL 2 = 1 ∧ cEL 2 ≠ cE 2 := by
  intro cE cEL
  have h : cEL 2 = 1 := by
    simp only [cEL, Finset.sum_range_succ]
    norm_num [cE]
  exact ⟨h, by rw [h]; norm_num [cE]⟩

/-- **Drop-One Sharpness Probe 5 (Torus Restriction Sharpness)** (`\label{prop:ect-sharpness}`):
over `ℤ`, the swap matrix `w = !![0, 1; 1, 0] ∈ GL_2(ℤ)` lies outside the diagonal torus `T_2(ℤ)`
and maps the standard line generator `e_0` outside `span_ℤ {e_0}`, so `T_2(ℤ)`-invariance of the
standard flag does not extend to all of `GL_2(ℤ)`. -/
theorem sharpness_stdFlag_not_GL2_fixed :
    let w : GL (Fin 2) ℤ := Units.mkOfMulEqOne !![(0 : ℤ), 1; 1, 0] !![(0 : ℤ), 1; 1, 0] (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (∀ t : Fin 2 → ℤˣ, diagTorusHom ℤ 2 t ≠ w) ∧
    glLinEquiv ℤ 2 w (Pi.single 0 1) ∉
      Submodule.span ℤ ({Pi.single 0 (1 : ℤ)} : Set (Fin 2 → ℤ)) := by
  intro w
  refine ⟨fun t ht ↦ ?_, fun hmem ↦ ?_⟩
  · have h01 := congrArg (fun u : GL (Fin 2) ℤ ↦ u.1 0 1) ht
    have hne : (0 : Fin 2) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; omega
    simp only [diagTorusHom_val, w, Units.val_mkOfMulEqOne, Matrix.diagonal_apply_ne _ hne,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    omega
  · rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, glLinEquiv_apply, w,
      Units.val_mkOfMulEqOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    change c * 0 = 1 at h1
    omega

/-- **Drop-One Sharpness Probe 6 (Prime Invertibility & Positive Rank)**
(`\label{prop:ect-sharpness}`): `3` is not a unit in `ZMod 3`, and at rank `N = 0` the
projective-bundle basis condition `IsProjBundleBasis` fails over `ZMod 3`. -/
theorem sharpness_char_and_rankZero :
    ¬ IsUnit ((3 : ℕ) : ZMod 3) ∧ ¬ IsProjBundleBasis (RingHom.id (ZMod 3)) (0 : ZMod 3) 0 := by
  refine ⟨by rw [ZMod.natCast_self]; exact not_isUnit_zero, fun hB ↦ ?_⟩
  obtain ⟨c, hc⟩ := hB.2 (1 : ZMod 3)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
  have hz := congrArg ZMod.val hc
  change (0 : ℕ) = 1 at hz
  omega

end GroundAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleChernTransfer
