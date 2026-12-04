/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import PaperLib.Combinatorics.SymmetricFunction.HookContent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SchurWeyl
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Dimension
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Idempotent
import TauCeti.RepresentationTheory.Symmetric.TensorAction.SchurWeyl

/-!
# Schur–Weyl Double Centralizer, Young Symmetrizers, and Weyl-Module Endomorphism Actions

This module develops the characteristic-zero Schur–Weyl double centralizer theorem on tensor
powers $V^{\otimes d}$ with $V = k^n$, the quasi-idempotence of Young symmetrizers with exact
hook-length product normalization, the degree-homogeneous scalar scaling of tensor-power,
Hom Schur-functor, and Weyl-module endomorphism actions, and the symmetric and exterior Weyl
dimension formulas.

All results are proved under standard Lean axioms.

## Main definitions

All public declarations live in `PaperLib.RepresentationTheory.PolynomialFunctor.SchurWeyl`:

* `IsDegreeHomogeneousMap`: degree-$d$ scalar homogeneity predicate $P(c f) = c^d P(f)$ on maps
  between modules of linear maps.
* `homSchurFunctor` and `homSchurFunctorMap`: module-level Hom Schur functor
  $\mathrm{Hom}_{\mathfrak{S}_\iota}(M_\pi, V^{\otimes \iota})$ and its covariant action.
* `endTensorPower`: diagonal action $f^{\otimes d}$ of $\mathrm{End}_k(k^n)$ on
  $(k^n)^{\otimes d}$.
* `glTensorPower`: diagonal action $g^{\otimes d}$ of $\mathrm{GL}_n(k)$ on $(k^n)^{\otimes d}$.
* `youngIdempotent`: the normalized Young idempotent
  $e_t = (\prod_{c \in \mu} h_\mu(c))^{-1} c_t \in k[\mathfrak{S}_{|\mu|}]$.
* `weylModuleEndMap`: restriction of the diagonal endomorphism action $f^{\otimes |\mu|}$ to the
  Weyl module $\mathbb{S}^\mu(k^n)$.

## Main results

* `exists_gl_lagrange_tensorPower`: explicit Zariski-density decomposition expressing
  $A^{\otimes d}$ as a $k$-linear combination of $d + 1$ invertible tensor powers
  $(A + t_i I)^{\otimes d}$ via characteristic polynomials and Lagrange interpolation.
* `symmetricGroup_tensorCommutant_schurWeyl`: the full Schur–Weyl double centralizer theorem over
  a characteristic-zero field, including commuting actions, $\mathrm{GL}_n(k)$ Zariski density,
  mutual centralizer identities, and the exact faithfulness criterion
  $\mathrm{Injective}(\rho_{\mathfrak{S}_d}) \iff d \le n$.
* `youngSymmetrizer_quasiIdempotent_hook`: quasi-idempotence
  $c_t^2 = (\prod_{c \in \mu} h_\mu(c)) c_t$, nonvanishing, positivity of the hook-length product,
  and nontrivial idempotence of $e_t$.
* `isDegreeHomogeneousMap_weylModuleEndMap`: degree-$|\mu|$ scalar homogeneity of the
  $\mathrm{End}_k(k^n)$-action on $\mathbb{S}^\mu(k^n)$, with sharp degree separation whenever
  $\ell(\mu) \le n$.
* `finrank_weylModuleOfShape_indiscrete` and `finrank_weylModuleOfShape_ones`: symmetric power
  dimension $\binom{n + d - 1}{d}$ and exterior power dimension $\binom{n}{d}$, together with the
  Schur–Weyl dimension sum $\sum_{\mu \vdash d} f^\mu \dim \mathbb{S}^\mu(k^n) = n^d$ and
  concrete witnesses.

## References

* H. Weyl, *The Classical Groups: Their Invariants and Representations* (1947), Princeton
  University Press, doi:10.1515/9781400883905.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004),
  Springer, doi:10.1007/978-1-4612-0979-9, ISBN 0-387-97495-4, MR1153249.
* J. A. Green, *Polynomial Representations of $\mathrm{GL}_n$* (1980), Springer,
  doi:10.1007/bfb0092296.
* J. A. Green, M. Schocker, and K. Erdmann, *Polynomial Representations of $\mathrm{GL}_n$*
  (2007), Springer, doi:10.1007/3-540-46944-3.
-/

public section

namespace PaperLib.RepresentationTheory.PolynomialFunctor.SchurWeyl

open scoped BigOperators TensorProduct
open Polynomial

section DegreeHomogeneityAndSchurFunctor

/-- A map between modules of linear maps is scalar-homogeneous of degree `d` if scaling the
input by `c` scales the output by `c ^ d`. -/
def IsDegreeHomogeneousMap {R V W A B : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (P : (V →ₗ[R] W) → (A →ₗ[R] B)) (d : ℕ) : Prop :=
  ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f

/-- Unfolding identity for `IsDegreeHomogeneousMap`. -/
theorem isDegreeHomogeneousMap_def {R V W A B : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (P : (V →ₗ[R] W) → (A →ₗ[R] B)) (d : ℕ) :
    IsDegreeHomogeneousMap P d = ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f := by
  rfl

/-- Equivalence characterization of `IsDegreeHomogeneousMap`. -/
theorem isDegreeHomogeneousMap_iff {R V W A B : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    {P : (V →ₗ[R] W) → (A →ₗ[R] B)} {d : ℕ} :
    IsDegreeHomogeneousMap P d ↔ ∀ (c : R) (f : V →ₗ[R] W), P (c • f) = c ^ d • P f := by
  rfl

/-- The module-level Hom Schur functor `Hom_{S_ι}(M_π, V^{⊗ ι})` associated to a permutation
representation `ρπ`. -/
abbrev homSchurFunctor (R : Type*) (ι : Type*) (V : Type*) {Mπ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm ι) Mπ) : Type _ :=
  ρπ.IntertwiningMap (PiTensorProduct.reindexRepresentation R V ι)

private noncomputable def diagIntertwiningMap {R ι V W : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (f : V →ₗ[R] W) :
    (PiTensorProduct.reindexRepresentation R V ι).IntertwiningMap
      (PiTensorProduct.reindexRepresentation R W ι) where
  toLinearMap := PiTensorProduct.map fun _ : ι ↦ f
  isIntertwining' σ := by
    apply PiTensorProduct.ext
    ext v
    simp [PiTensorProduct.reindexRepresentation_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.map_tprod]

/-- Covariant map `𝕊_π(f) : 𝕊_π(V) →ₗ[R] 𝕊_π(W)` induced by post-composition with `f^{⊗ ι}`. -/
noncomputable def homSchurFunctorMap {R ι V W Mπ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W) :
    homSchurFunctor R ι V ρπ →ₗ[R] homSchurFunctor R ι W ρπ :=
  Representation.IntertwiningMap.llcomp ρπ (PiTensorProduct.reindexRepresentation R V ι)
    (PiTensorProduct.reindexRepresentation R W ι) (diagIntertwiningMap f)

/-- Pointwise evaluation formula for `homSchurFunctorMap`. -/
@[simp]
theorem homSchurFunctorMap_apply_apply {R ι V W Mπ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm ι) Mπ) (f : V →ₗ[R] W)
    (Φ : homSchurFunctor R ι V ρπ) (m : Mπ) :
    homSchurFunctorMap ρπ f Φ m = (PiTensorProduct.map fun _ : ι ↦ f) (Φ m) := by
  simp [homSchurFunctorMap, diagIntertwiningMap, ← Representation.IntertwiningMap.comp_def]

end DegreeHomogeneityAndSchurFunctor

section TensorPowerActions

/-- The diagonal tensor-power endomorphism $f^{\otimes d}$ on $(R^n)^{\otimes d}$ induced by
$f \in \mathrm{End}_R(R^n)$. -/
noncomputable def endTensorPower (R : Type*) [CommSemiring R] (n d : ℕ)
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    Module.End R (⨂[R] _ : Fin d, Fin n → R) :=
  PiTensorProduct.map fun _ : Fin d ↦ f

/-- Unfolding identity for `endTensorPower`. -/
theorem endTensorPower_def (R : Type*) [CommSemiring R] (n d : ℕ)
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    endTensorPower R n d f = PiTensorProduct.map fun _ : Fin d ↦ f := by
  rfl

/-- Applying `endTensorPower` to the identity map yields the identity endomorphism. -/
@[simp]
theorem endTensorPower_id (R : Type*) [CommSemiring R] (n d : ℕ) :
    endTensorPower R n d LinearMap.id = LinearMap.id := by
  rw [endTensorPower_def]
  exact PiTensorProduct.map_id

/-- `endTensorPower` respects composition of endomorphisms. -/
theorem endTensorPower_comp (R : Type*) [CommSemiring R] (n d : ℕ)
    (f g : (Fin n → R) →ₗ[R] (Fin n → R)) :
    endTensorPower R n d (f.comp g) = (endTensorPower R n d f).comp (endTensorPower R n d g) := by
  rw [endTensorPower_def, endTensorPower_def, endTensorPower_def, ← PiTensorProduct.map_comp]

/-- `endTensorPower` scales homogeneously of degree `d`. -/
@[simp]
theorem endTensorPower_smul (R : Type*) [CommSemiring R] (n d : ℕ) (c : R)
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    endTensorPower R n d (c • f) = c ^ d • endTensorPower R n d f := by
  rw [endTensorPower_def, endTensorPower_def]
  ext v
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply,
    MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The diagonal tensor-power endomorphism $g^{\otimes d}$ on $(R^n)^{\otimes d}$ induced by
$g \in \mathrm{GL}_n(R)$. -/
noncomputable def glTensorPower (R : Type*) [CommRing R] (n d : ℕ) (g : GL (Fin n) R) :
    Module.End R (⨂[R] _ : Fin d, Fin n → R) :=
  PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) R).toLin'

/-- Unfolding identity for `glTensorPower`. -/
theorem glTensorPower_def (R : Type*) [CommRing R] (n d : ℕ) (g : GL (Fin n) R) :
    glTensorPower R n d g =
      PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) R).toLin' := by
  rfl

/-- `glTensorPower` agrees with `TauCeti.tensorPowerRep`. -/
theorem glTensorPower_eq_tensorPowerRep (R : Type*) [CommRing R] (n d : ℕ) (g : GL (Fin n) R) :
    glTensorPower R n d g = TauCeti.tensorPowerRep R n d g := by
  rw [glTensorPower_def]
  change PiTensorProduct.map (fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) R).toLin') =
    Representation.tensorPower (TauCeti.stdRep R n) d g
  rw [Representation.tensorPower_apply, TauCeti.stdRep_apply]
  rfl

/-- Applying `glTensorPower` to the identity matrix yields the identity endomorphism. -/
@[simp]
theorem glTensorPower_one (R : Type*) [CommRing R] (n d : ℕ) :
    glTensorPower R n d 1 = 1 := by
  rw [glTensorPower_eq_tensorPowerRep, map_one]

/-- `glTensorPower` is multiplicative in the general linear group. -/
theorem glTensorPower_mul (R : Type*) [CommRing R] (n d : ℕ) (g h : GL (Fin n) R) :
    glTensorPower R n d (g * h) = glTensorPower R n d g * glTensorPower R n d h := by
  simp only [glTensorPower_eq_tensorPowerRep, map_mul]

/-- The diagonal tensor-power map on endomorphisms is scalar-homogeneous of degree `d`. -/
theorem isDegreeHomogeneousMap_endTensorPower (R : Type*) [CommSemiring R] (n d : ℕ) :
    IsDegreeHomogeneousMap (endTensorPower R n d) d := by
  rw [isDegreeHomogeneousMap_iff]
  intro c f
  exact endTensorPower_smul R n d c f

end TensorPowerActions

section ZariskiDensityLagrange

/-- Binomial expansion of `(A + t • 1)^{⊗ d}` into a sum over subsets `s : Finset (Fin d)`. -/
private theorem piTensorProduct_map_add_smul_id {k : Type*} [CommRing k] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) k) (t : k) :
    PiTensorProduct.map (fun _ : Fin d ↦ (A + t • (1 : Matrix (Fin n) (Fin n) k)).toLin') =
      ∑ s : Finset (Fin d),
        t ^ s.card • PiTensorProduct.map
          (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.coe_sum,
    LinearMap.smul_apply, Finset.sum_apply, map_add, map_smul, Matrix.toLin'_one,
    LinearMap.add_apply, LinearMap.id_apply]
  have hfun : (fun j : Fin d ↦ A.toLin' (v j) + t • v j) =
      (fun j : Fin d ↦ t • v j) + (fun j : Fin d ↦ A.toLin' (v j)) := by
    ext j
    simp [add_comm]
  rw [hfun, MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpw : s.piecewise (fun j : Fin d ↦ t • v j) (fun j : Fin d ↦ A.toLin' (v j)) =
      fun j : Fin d ↦ (if j ∈ s then t else 1) •
        (if j ∈ s then LinearMap.id else A.toLin') (v j) := by
    ext j
    by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
  rw [hpw, MultilinearMap.map_smul_univ]
  congr 1
  simp only [RingHom.id_apply]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Grouping the subset expansion of `(A + t • 1)^{⊗ d}` by degree `m ≤ d`. -/
private theorem piTensorProduct_map_add_smul_id_eq_sum_range {k : Type*} [CommRing k] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) k) (t : k) :
    PiTensorProduct.map (fun _ : Fin d ↦ (A + t • (1 : Matrix (Fin n) (Fin n) k)).toLin') =
      ∑ m ∈ Finset.range (d + 1),
        t ^ m • ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
          PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
  rw [piTensorProduct_map_add_smul_id]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin d))), s.card ∈ Finset.range (d + 1) := by
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using s.card_le_univ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [(Finset.mem_filter.mp hs).2]

/-- Evaluating the Lagrange interpolation weights at `0` recovers `1` on degree `0` and `0` on
degrees `1 ≤ m ≤ d`. -/
private theorem sum_lagrange_eval_zero_mul_pow {k : Type*} [Field k] {d : ℕ}
    {t : Fin (d + 1) → k} (ht : Function.Injective t) {m : ℕ} (hm : m < d + 1) :
    ∑ i : Fin (d + 1), (Lagrange.basis Finset.univ t i).eval 0 * (t i) ^ m =
      if m = 0 then 1 else 0 := by
  have hdeg : ((X : k[X]) ^ m).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hm
  have hinjOn : Set.InjOn t (Finset.univ : Finset (Fin (d + 1))) := fun _ _ _ _ h ↦ ht h
  have hinterp : (X : k[X]) ^ m =
      Lagrange.interpolate Finset.univ t (fun i ↦ ((X : k[X]) ^ m).eval (t i)) :=
    Lagrange.eq_interpolate hinjOn hdeg
  have heval := congrArg (Polynomial.evalRingHom (0 : k)) hinterp
  simp only [Lagrange.interpolate_apply, map_sum, map_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at heval
  have hcomm : ∑ i : Fin (d + 1), (Lagrange.basis Finset.univ t i).eval 0 * t i ^ m =
      ∑ i : Fin (d + 1), t i ^ m * (Lagrange.basis Finset.univ t i).eval 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, ← heval]
  cases m with
  | zero => simp
  | succ m => simp

/-- **Explicit Zariski density via characteristic polynomials and Lagrange interpolation**:
over any characteristic-zero field `k`, for every matrix `A ∈ M_n(k)` and degree `d`, there exist
`d + 1` distinct scalars `t_i ∈ k`, invertible matrices `g_i = A + t_i I ∈ GL_n(k)`, and scalars
`c_i ∈ k` such that `A^{⊗ d} = ∑_i c_i • g_i^{⊗ d}`. -/
theorem exists_gl_lagrange_tensorPower (k : Type*) [Field k] [CharZero k] {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) k) :
    ∃ (t : Fin (d + 1) → k) (g : Fin (d + 1) → GL (Fin n) k) (c : Fin (d + 1) → k),
      Function.Injective t ∧
      (∀ i, (g i : Matrix (Fin n) (Fin n) k) = A + t i • (1 : Matrix (Fin n) (Fin n) k)) ∧
      ∑ i : Fin (d + 1), c i •
        PiTensorProduct.map (fun _ : Fin d ↦ (g i : Matrix (Fin n) (Fin n) k).toLin') =
        PiTensorProduct.map (fun _ : Fin d ↦ A.toLin') := by
  classical
  have hmonic : (-A).charpoly.Monic := Matrix.charpoly_monic (-A)
  have hne : (-A).charpoly ≠ 0 := hmonic.ne_zero
  have hinf : ((↑((-A).charpoly.roots.toFinset) : Set k)ᶜ).Infinite :=
    Set.Finite.infinite_compl (Finset.finite_toSet _)
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (d + 1)
  let e : S ≃ Fin (d + 1) := S.equivFinOfCardEq hScard
  let t : Fin (d + 1) → k := fun i ↦ (e.symm i).1
  have ht_inj : Function.Injective t := fun i j hij ↦ by
    apply e.symm.injective
    exact Subtype.ext hij
  have hdet : ∀ i : Fin (d + 1), IsUnit (A + t i • (1 : Matrix (Fin n) (Fin n) k)).det := by
    intro i
    have hnotmem : t i ∉ (-A).charpoly.roots.toFinset := hSsub (e.symm i).2
    have heval_ne : (-A).charpoly.eval (t i) ≠ 0 := by
      intro hzero
      apply hnotmem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hzero
    have hdet_eq : (A + t i • (1 : Matrix (Fin n) (Fin n) k)).det = (-A).charpoly.eval (t i) := by
      rw [Matrix.eval_charpoly]
      congr 1
      ext r s
      simp [Matrix.scalar_apply, sub_neg_eq_add, add_comm, Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdet_eq]
    exact isUnit_iff_ne_zero.mpr heval_ne
  let g : Fin (d + 1) → GL (Fin n) k := fun i ↦
    Matrix.nonsingInvUnit (A + t i • (1 : Matrix (Fin n) (Fin n) k)) (hdet i)
  let c : Fin (d + 1) → k := fun i ↦ (Lagrange.basis Finset.univ t i).eval 0
  refine ⟨t, g, c, ht_inj, fun i ↦ rfl, ?_⟩
  have hstep : ∑ i : Fin (d + 1), c i •
      PiTensorProduct.map (fun _ : Fin d ↦ (g i : Matrix (Fin n) (Fin n) k).toLin') =
      ∑ m ∈ Finset.range (d + 1),
        (∑ i : Fin (d + 1), c i * t i ^ m) •
          ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
            PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
    calc
      ∑ i : Fin (d + 1), c i •
          PiTensorProduct.map (fun _ : Fin d ↦ (g i : Matrix (Fin n) (Fin n) k).toLin')
        = ∑ i : Fin (d + 1), c i • ∑ m ∈ Finset.range (d + 1), t i ^ m •
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
              PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hg_val : (g i : Matrix (Fin n) (Fin n) k) =
                A + t i • (1 : Matrix (Fin n) (Fin n) k) := rfl
            rw [hg_val, piTensorProduct_map_add_smul_id_eq_sum_range]
      _ = ∑ i : Fin (d + 1), ∑ m ∈ Finset.range (d + 1), (c i * t i ^ m) •
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
              PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]
      _ = ∑ m ∈ Finset.range (d + 1), ∑ i : Fin (d + 1), (c i * t i ^ m) •
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
              PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
            rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range (d + 1), (∑ i : Fin (d + 1), c i * t i ^ m) •
            ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
              PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') := by
            refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_smul]
  rw [hstep]
  have hcollapse : ∀ m ∈ Finset.range (d + 1),
      (∑ i : Fin (d + 1), c i * t i ^ m) •
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = m),
          PiTensorProduct.map (fun j : Fin d ↦ if j ∈ s then LinearMap.id else A.toLin') =
      if m = 0 then PiTensorProduct.map (fun _ : Fin d ↦ A.toLin') else 0 := by
    intro m hm
    rw [sum_lagrange_eval_zero_mul_pow ht_inj (Finset.mem_range.mp hm)]
    split_ifs with hm0
    · subst hm0
      rw [one_smul]
      have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.card = 0) = {∅} := by
        ext s
        simp [Finset.card_eq_zero]
      rw [hfilt, Finset.sum_singleton]
      simp
    · rw [zero_smul]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  simp

/-- **Zariski density of `GL_n(k)` in `End_k(k^n)` on tensor powers**: over a characteristic-zero
field `k`, the `k`-linear span of `{ g^{⊗ d} | g ∈ GL_n(k) }` equals the `k`-linear span of
`{ f^{⊗ d} | f ∈ End_k(k^n) }`. -/
theorem span_range_glTensorPower_eq_span_range_endTensorPower
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    Submodule.span k (Set.range fun g : GL (Fin n) k ↦
      PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') =
    Submodule.span k (Set.range fun f : (Fin n → k) →ₗ[k] (Fin n → k) ↦
      PiTensorProduct.map fun _ : Fin d ↦ f) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨(g : Matrix (Fin n) (Fin n) k).toLin', rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    let A : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix' f
    obtain ⟨_, g, c, _, _, hlin⟩ := exists_gl_lagrange_tensorPower k (d := d) A
    have hf : A.toLin' = f := Matrix.toLin'_toMatrix' f
    dsimp only
    rw [← hf, ← hlin]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) ?_
    exact Submodule.subset_span ⟨g i, rfl⟩

end ZariskiDensityLagrange

section SchurWeylDoubleCentralizer

/-- Every element of `k[S_d]` commutes with every diagonal endomorphism `f^{⊗ d}`. -/
theorem commute_permTensorActionAlgHom_endTensorPower
    (k : Type*) [Field k] [CharZero k] (n d : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin d))) (f : (Fin n → k) →ₗ[k] (Fin n → k)) :
    Commute (TauCeti.permTensorActionAlgHom k n d a) (PiTensorProduct.map fun _ : Fin d ↦ f) := by
  have : NeZero (d.factorial : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  exact (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute
    (TauCeti.permTensorActionAlgHom k n d a)).mp ⟨a, rfl⟩ f

/-- Every element of `k[S_d]` commutes with every diagonal operator `g^{⊗ d}` for `g ∈ GL_n(k)`. -/
theorem commute_permTensorActionAlgHom_glTensorPower
    (k : Type*) [Field k] [CharZero k] (n d : ℕ)
    (a : MonoidAlgebra k (Equiv.Perm (Fin d))) (g : GL (Fin n) k) :
    Commute (TauCeti.permTensorActionAlgHom k n d a)
      (PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') :=
  commute_permTensorActionAlgHom_endTensorPower k n d a (g : Matrix (Fin n) (Fin n) k).toLin'

/-- **First Schur–Weyl commutant identity**: the centralizer of the image of `k[S_d]` in
`End_k((k^n)^{⊗ d})` is the `k`-span of `{ g^{⊗ d} | g ∈ GL_n(k) }` (the Schur algebra
`S_k(n, d)`). -/
theorem centralizer_range_permTensorActionAlgHom_eq_span_gl
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    (Subalgebra.centralizer k
      ((TauCeti.permTensorActionAlgHom k n d).range :
        Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) :
      Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) =
    (Submodule.span k (Set.range fun g : GL (Fin n) k ↦
      PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') :
      Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) := by
  have hunit : IsUnit (d.factorial : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [span_range_glTensorPower_eq_span_range_endTensorPower k n d]
  exact TauCeti.coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const hunit

/-- **Second Schur–Weyl commutant identity**: the centralizer of `span_k(GL_n(k))` in
`End_k((k^n)^{⊗ d})` is the image of `k[S_d]`. -/
theorem centralizer_span_gl_eq_range_permTensorActionAlgHom
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    Subalgebra.centralizer k
      (Submodule.span k (Set.range fun g : GL (Fin n) k ↦
        PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') :
        Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) =
    (TauCeti.permTensorActionAlgHom k n d).range := by
  have : NeZero (d.factorial : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  rw [span_range_glTensorPower_eq_span_range_endTensorPower k n d]
  exact TauCeti.centralizer_span_range_map_const_eq_range_permTensorActionAlgHom

/-- **Exact faithfulness when `d ≤ n`**: evaluating on the pure basis tensor
`e_0 ⊗ e_1 ⊗ ⋯ ⊗ e_{d-1}` shows that `k[S_d] → End_k((k^n)^{⊗ d})` is injective whenever `d ≤ n`. -/
theorem permTensorActionAlgHom_injective_of_le (R : Type*) [CommRing R] {n d : ℕ} (hdn : d ≤ n) :
    Function.Injective (TauCeti.permTensorActionAlgHom R n d) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let f : Fin d → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hdn⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (by simpa [f] using congrArg Fin.val hij)
  have hkey : TauCeti.permTensorActionAlgHom R n d a (TauCeti.tensorPowerBasis R n d f) = 0 := by
    rw [ha, LinearMap.zero_apply]
  rw [TauCeti.permTensorActionAlgHom_apply_tensorPowerBasis] at hkey
  ext τ
  have hrepr := congrArg
    (fun v ↦ Finsupp.applyAddHom (fun i ↦ f (τ.symm i)) ((TauCeti.tensorPowerBasis R n d).repr v))
    hkey
  simp only [map_sum, map_smul, map_zero, Module.Basis.repr_self, Finsupp.applyAddHom_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hrepr
  have hperm_eq : ∀ σ : Equiv.Perm (Fin d),
      ((fun i ↦ f (σ.symm i)) = (fun i ↦ f (τ.symm i))) ↔ σ = τ := by
    intro σ
    constructor
    · intro heq
      have hsymm : σ.symm = τ.symm := Equiv.ext fun i ↦ hf_inj (congrFun heq i)
      exact Equiv.symm_bijective.injective hsymm
    · rintro rfl
      rfl
  have hsum : ∑ σ ∈ a.coeff.support, a.coeff σ *
      (if (fun i ↦ f (σ.symm i)) = fun i ↦ f (τ.symm i) then (1 : R) else 0) = a.coeff τ := by
    calc
      ∑ σ ∈ a.coeff.support, a.coeff σ *
          (if (fun i ↦ f (σ.symm i)) = fun i ↦ f (τ.symm i) then (1 : R) else 0)
        = ∑ σ ∈ a.coeff.support, if σ = τ then a.coeff σ else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp only [hperm_eq σ]
            split_ifs <;> simp
      _ = if τ ∈ a.coeff.support then a.coeff τ else 0 := by
            rw [Finset.sum_ite_eq']
      _ = a.coeff τ := by
            split_ifs with hmem
            · rfl
            · exact (Finsupp.notMem_support_iff.mp hmem).symm
  rw [hsum] at hrepr
  simpa using hrepr

/-- Pairing permutations by right multiplication with a fixed transposition kills the full
antisymmetrizer on any basis pure tensor with a repeated index. -/
private theorem sum_sign_smul_tensorPowerBasis_eq_zero_of_eq {R : Type*} [CommRing R] {n d : ℕ}
    {f : Fin d → Fin n} {i j : Fin d} (hij : i ≠ j) (hf : f i = f j) :
    ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : R) •
      TauCeti.tensorPowerBasis R n d (fun l ↦ f (σ.symm l)) = 0 := by
  let τ : Equiv.Perm (Fin d) := Equiv.swap i j
  have hτ_inv : τ * τ = 1 := Equiv.swap_mul_self i j
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  have hfτ : ∀ l, f (τ l) = f l := by
    intro l
    by_cases hli : l = i
    · subst hli; simp [τ, hf]
    · by_cases hlj : l = j
      · subst hlj; simp [τ, hf]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hli hlj]
  have hodd : ∀ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign (σ * τ) : ℤ) : R) •
        TauCeti.tensorPowerBasis R n d (fun l ↦ f ((σ * τ).symm l)) =
      -(((Equiv.Perm.sign σ : ℤ) : R) •
        TauCeti.tensorPowerBasis R n d (fun l ↦ f (σ.symm l))) := by
    intro σ
    have hfun : (fun l ↦ f ((σ * τ).symm l)) = fun l ↦ f (σ.symm l) := by
      funext l
      have hsymm : (σ * τ).symm l = τ (σ.symm l) := by
        simp [Equiv.Perm.mul_def, τ]
      rw [hsymm, hfτ]
    have hsign : ((Equiv.Perm.sign (σ * τ) : ℤ) : R) = -((Equiv.Perm.sign σ : ℤ) : R) := by
      rw [map_mul, hτ_sign, Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one,
        Int.cast_neg]
    rw [hfun, hsign]
    exact neg_smul ((Equiv.Perm.sign σ : ℤ) : R)
      (TauCeti.tensorPowerBasis R n d (fun l ↦ f (σ.symm l)))
  let ev : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = 1
  let od : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ ≠ 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ ↦ Equiv.Perm.sign σ = 1)]
  have hbij : ∑ σ ∈ od, ((Equiv.Perm.sign σ : ℤ) : R) •
      TauCeti.tensorPowerBasis R n d (fun l ↦ f (σ.symm l)) =
      ∑ σ ∈ ev, -(((Equiv.Perm.sign σ : ℤ) : R) •
        TauCeti.tensorPowerBasis R n d (fun l ↦ f (σ.symm l))) := by
    refine Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [od, ev, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have hsign : Equiv.Perm.sign σ = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · exact absurd h1 hσ
        · exact hm1
      rw [map_mul, hτ_sign, hsign]
      simp
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, ?_, by rw [mul_assoc, hτ_inv, mul_one]⟩
      simp only [od, ev, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hτ_sign, hσ]
      decide
    · intro σ _
      have hback : σ = (σ * τ) * τ := by rw [mul_assoc, hτ_inv, mul_one]
      conv_lhs => rw [hback]
      exact hodd (σ * τ)
  change (∑ σ ∈ ev, _) + (∑ σ ∈ od, _) = 0
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- **Sharpness of faithfulness**: whenever `n < d` over a nontrivial commutative ring `R`, the
symmetric-group action `R[S_d] → End_R((R^n)^{⊗ d})` fails to be injective. -/
theorem not_injective_permTensorActionAlgHom_of_lt (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hnd : n < d) :
    ¬ Function.Injective (TauCeti.permTensorActionAlgHom R n d) := by
  intro hinj
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : TauCeti.permTensorActionAlgHom R 0 d 1 =
      TauCeti.permTensorActionAlgHom R 0 d 0 := by
      apply (TauCeti.tensorPowerBasis R 0 d).ext
      intro f
      exact Fin.elim0 (f ⟨0, hnd⟩)
    exact one_ne_zero (hinj hzero)
  · let alt : MonoidAlgebra R (Equiv.Perm (Fin d)) :=
      ∑ σ : Equiv.Perm (Fin d), MonoidAlgebra.single σ ((Equiv.Perm.sign σ : ℤ) : R)
    have halt_ne : alt ≠ 0 := by
      intro h0
      have h1 : alt.coeff 1 = (1 : R) := by
        have hsum : alt.coeff 1 =
            ∑ σ : Equiv.Perm (Fin d),
              Finsupp.single σ ((Equiv.Perm.sign σ : ℤ) : R) 1 := by
          simp [alt, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
        rw [hsum]
        simp only [Finsupp.single_apply]
        rw [Finset.sum_ite_eq']
        simp
      rw [h0] at h1
      simp at h1
    have halt_ker : TauCeti.permTensorActionAlgHom R n d alt = 0 := by
      apply (TauCeti.tensorPowerBasis R n d).ext
      intro f
      have hnotinj : ¬ Function.Injective f := by
        intro hf
        have hcard := Fintype.card_le_of_injective f hf
        simp only [Fintype.card_fin] at hcard
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hfij, hij⟩ := hnotinj
      simp only [alt, map_sum, LinearMap.coe_sum, Finset.sum_apply,
        TauCeti.permTensorActionAlgHom_single_tensorPowerBasis, LinearMap.zero_apply]
      exact sum_sign_smul_tensorPowerBasis_eq_zero_of_eq hij hfij
    exact halt_ne (hinj (by rw [halt_ker, map_zero]))

/-- **Exact faithfulness characterization**: over any nontrivial commutative ring `R`,
`R[S_d] → End_R((R^n)^{⊗ d})` is injective if and only if `d ≤ n`. -/
theorem permTensorActionAlgHom_injective_iff (R : Type*) [CommRing R] [Nontrivial R] (n d : ℕ) :
    Function.Injective (TauCeti.permTensorActionAlgHom R n d) ↔ d ≤ n :=
  ⟨fun h ↦ by
    by_contra hlt
    exact not_injective_permTensorActionAlgHom_of_lt R (Nat.lt_of_not_ge hlt) h,
   permTensorActionAlgHom_injective_of_le R⟩

/-- **Schur–Weyl Double Centralizer Theorem**: over a field `k` of characteristic zero, the
diagonal action of `GL_n(k)` (equivalently `End_k(k^n)`) and the factor-permutation action of
`k[S_d]` on `(k^n)^{⊗ d}` commute, are Zariski-dense in `End_k(k^n)`, form mutual centralizers
in `End_k((k^n)^{⊗ d})`, and the symmetric-group representation is faithful precisely when
`d ≤ n`. -/
theorem symmetricGroup_tensorCommutant_schurWeyl
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    (∀ (a : MonoidAlgebra k (Equiv.Perm (Fin d))) (g : GL (Fin n) k),
      Commute (TauCeti.permTensorActionAlgHom k n d a)
        (PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin')) ∧
    (Submodule.span k (Set.range fun g : GL (Fin n) k ↦
      PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') =
      Submodule.span k (Set.range fun f : (Fin n → k) →ₗ[k] (Fin n → k) ↦
        PiTensorProduct.map fun _ : Fin d ↦ f)) ∧
    ((Subalgebra.centralizer k
      ((TauCeti.permTensorActionAlgHom k n d).range :
        Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) :
      Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) =
      (Submodule.span k (Set.range fun g : GL (Fin n) k ↦
        PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') :
        Set (Module.End k (⨂[k] _ : Fin d, Fin n → k)))) ∧
    (Subalgebra.centralizer k
      (Submodule.span k (Set.range fun g : GL (Fin n) k ↦
        PiTensorProduct.map fun _ : Fin d ↦ (g : Matrix (Fin n) (Fin n) k).toLin') :
        Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) =
      (TauCeti.permTensorActionAlgHom k n d).range) ∧
    (Function.Injective (TauCeti.permTensorActionAlgHom k n d) ↔ d ≤ n) :=
  ⟨commute_permTensorActionAlgHom_glTensorPower k n d,
   span_range_glTensorPower_eq_span_range_endTensorPower k n d,
   centralizer_range_permTensorActionAlgHom_eq_span_gl k n d,
   centralizer_span_gl_eq_range_permTensorActionAlgHom k n d,
   permTensorActionAlgHom_injective_iff k n d⟩

/-- Concrete sharpness witness (`n = 1, d = 2`): the element `1 - (0 1)` in `k[S_2]` is nonzero. -/
theorem one_sub_swap_ne_zero (k : Type*) [Field k] :
    (1 : MonoidAlgebra k (Equiv.Perm (Fin 2))) -
      MonoidAlgebra.of k (Equiv.Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra k (Equiv.Perm (Fin 2)) ↦ x.coeff 1) h
  have hne : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  rw [MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero] at h1
  simp only [Finsupp.sub_apply, Finsupp.single_apply, ite_true, hne, ite_false, sub_zero,
    Finsupp.zero_apply] at h1
  exact one_ne_zero h1

/-- Concrete sharpness witness (`n = 1, d = 2`): the transposition `(0 1)` acts trivially on
`(k^1)^{⊗ 2}`, so `1 - (0 1)` lies in the kernel of `permTensorActionAlgHom k 1 2`. -/
theorem permTensorActionAlgHom_one_two_sub_swap_eq_zero (k : Type*) [Field k] :
    TauCeti.permTensorActionAlgHom k 1 2
      ((1 : MonoidAlgebra k (Equiv.Perm (Fin 2))) -
        MonoidAlgebra.of k (Equiv.Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1)) = 0 := by
  apply (TauCeti.tensorPowerBasis k 1 2).ext
  intro f
  have hfun : (fun i : Fin 2 ↦ f ((Equiv.swap (0 : Fin 2) 1).symm i)) = f :=
    funext fun i ↦ Subsingleton.elim _ _
  simp only [map_sub, map_one, TauCeti.permTensorActionAlgHom_of, LinearMap.sub_apply,
    one_apply_eq_self, TauCeti.permTensorAction_tensorPowerBasis, hfun, sub_self,
    LinearMap.zero_apply]

/-- Concrete non-faithfulness witness at `n = 1, d = 2`. -/
theorem not_injective_permTensorActionAlgHom_one_two (k : Type*) [Field k] :
    ¬ Function.Injective (TauCeti.permTensorActionAlgHom k 1 2) := fun hinj ↦
  one_sub_swap_ne_zero k (hinj (by
    rw [permTensorActionAlgHom_one_two_sub_swap_eq_zero, map_zero]))

end SchurWeylDoubleCentralizer

section YoungSymmetrizerHook

/-- The normalized Young idempotent `e_t = (∏_{c ∈ μ} h_μ(c))⁻¹ • c_t` in `k[S_{|μ|}]`. -/
noncomputable def youngIdempotent (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) : MonoidAlgebra k (Equiv.Perm (Fin μ.card)) :=
  (∏ c ∈ μ.cells, (μ.hookLength c : k))⁻¹ • TauCeti.YoungTableau.youngSymmetrizerOver k t

/-- Unfolding identity for `youngIdempotent`. -/
theorem youngIdempotent_def (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    youngIdempotent k t =
      (∏ c ∈ μ.cells, (μ.hookLength c : k))⁻¹ • TauCeti.YoungTableau.youngSymmetrizerOver k t := by
  rfl

/-- The coefficient of the identity permutation in `youngSymmetrizerOver k t` is `1`. -/
theorem youngSymmetrizerOver_coeff_one (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    (TauCeti.YoungTableau.youngSymmetrizerOver k t).coeff 1 = 1 := by
  rw [TauCeti.YoungTableau.youngSymmetrizerOver_coeff,
    TauCeti.YoungTableau.youngSymmetrizer_coeff_one, map_one]

/-- The Young symmetrizer `youngSymmetrizerOver k t` is nonzero over any characteristic-zero
field `k`. -/
theorem youngSymmetrizerOver_ne_zero (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    TauCeti.YoungTableau.youngSymmetrizerOver k t ≠ 0 := by
  intro h
  have h1 := youngSymmetrizerOver_coeff_one k t
  rw [h] at h1
  simp at h1

/-- The coefficient of the identity permutation in `youngIdempotent k t` is the reciprocal of the
hook-length product. -/
@[simp]
theorem youngIdempotent_coeff_one (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    (youngIdempotent k t).coeff 1 = (∏ c ∈ μ.cells, (μ.hookLength c : k))⁻¹ := by
  rw [youngIdempotent_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    youngSymmetrizerOver_coeff_one, mul_one]

/-- The hook-length product cast to a characteristic-zero field `k` is nonzero. -/
theorem prod_hookLength_cast_ne_zero (k : Type*) [Field k] [CharZero k] (μ : YoungDiagram) :
    (∏ c ∈ μ.cells, (μ.hookLength c : k)) ≠ 0 := by
  rw [← Nat.cast_prod]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt μ.prod_hookLength_pos)

/-- The normalized Young idempotent `e_t` is idempotent in `k[S_{|μ|}]`. -/
theorem isIdempotentElem_youngIdempotent (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    IsIdempotentElem (youngIdempotent k t) := by
  rw [IsIdempotentElem, youngIdempotent_def, smul_mul_smul_comm,
    TauCeti.YoungTableau.youngSymmetrizerOver_sq_eq_prod_hookLength k t, smul_smul]
  have hne := prod_hookLength_cast_ne_zero k μ
  congr 1
  field_simp [hne]

/-- The normalized Young idempotent `e_t` is nonzero. -/
theorem youngIdempotent_ne_zero (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram}
    (t : TauCeti.YoungTableau μ) :
    youngIdempotent k t ≠ 0 := by
  intro h
  have h1 := youngIdempotent_coeff_one k t
  rw [h] at h1
  have hinv : (∏ c ∈ μ.cells, (μ.hookLength c : k))⁻¹ ≠ 0 :=
    inv_ne_zero (prod_hookLength_cast_ne_zero k μ)
  exact hinv (by simpa using h1.symm)

/-- **Young symmetrizer quasi-idempotence with exact hook-length product**: for every Young
diagram `μ`, every tableau `t` of shape `μ`, and every characteristic-zero field `k`, the Young
symmetrizer satisfies `c_t^2 = (∏_{c ∈ μ} h_μ(c)) • c_t` both over `k` and over `ℚ`, with
`c_t ≠ 0`, positive hook-length product `∏ h_μ(c) > 0`, and nonzero normalized idempotent
`e_t = (∏ h_μ(c))⁻¹ • c_t`. -/
theorem youngSymmetrizer_quasiIdempotent_hook
    (k : Type*) [Field k] [CharZero k] {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    (TauCeti.YoungTableau.youngSymmetrizerOver k t *
        TauCeti.YoungTableau.youngSymmetrizerOver k t =
      (∏ c ∈ μ.cells, (μ.hookLength c : k)) •
        TauCeti.YoungTableau.youngSymmetrizerOver k t) ∧
    (TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t *
        TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℚ)) •
        TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t) ∧
    TauCeti.YoungTableau.youngSymmetrizer (R := ℚ) t ≠ 0 ∧
    0 < ∏ c ∈ μ.cells, μ.hookLength c ∧
    IsIdempotentElem (youngIdempotent k t) ∧
    youngIdempotent k t ≠ 0 :=
  ⟨TauCeti.YoungTableau.youngSymmetrizerOver_sq_eq_prod_hookLength k t,
   TauCeti.YoungTableau.youngSymmetrizer_sq_eq_prod_hookLength t,
   TauCeti.YoungTableau.youngSymmetrizer_ne_zero t,
   μ.prod_hookLength_pos,
   isIdempotentElem_youngIdempotent k t,
   youngIdempotent_ne_zero k t⟩

/-- Link to the hook-length formula: the Specht ideal dimension `dim_ℚ(ℚ[S_{|μ|}] c_t)` times the
hook-length product equals `|μ|!`. -/
theorem finrank_spechtIdeal_mul_prod_hookLength {μ : YoungDiagram} (t : TauCeti.YoungTableau μ) :
    Module.finrank ℚ (TauCeti.YoungTableau.spechtIdeal t) *
      ∏ c ∈ μ.cells, μ.hookLength c = μ.card.factorial := by
  rw [TauCeti.YoungTableau.finrank_spechtIdeal, TauCeti.standardCount_mul_prod_hookLength]

end YoungSymmetrizerHook

section WeylModuleEndomorphismAction

/-- Any `S_d`-Schur functor map `V →ₗ[R] W ↦ 𝕊_π(V) →ₗ[R] 𝕊_π(W)` is scalar-homogeneous of
degree `d`. -/
theorem isDegreeHomogeneousMap_schurFunctor_map
    {R : Type*} [CommSemiring R] {d : ℕ}
    {V W Mπ : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [AddCommMonoid Mπ] [Module R Mπ]
    (ρπ : Representation R (Equiv.Perm (Fin d)) Mπ) :
    IsDegreeHomogeneousMap (homSchurFunctorMap ρπ (V := V) (W := W)) d := by
  rw [isDegreeHomogeneousMap_iff]
  intro c f
  ext Φ m
  change (homSchurFunctorMap ρπ (c • f) Φ) m = (c ^ d • homSchurFunctorMap ρπ f Φ) m
  rw [homSchurFunctorMap_apply_apply, Representation.IntertwiningMap.smul_apply,
    homSchurFunctorMap_apply_apply]
  have hsmul : (PiTensorProduct.map fun _ : Fin d ↦ c • f) =
      c ^ d • (PiTensorProduct.map fun _ : Fin d ↦ f) := by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply,
      MultilinearMap.map_smul_univ, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  exact LinearMap.congr_fun hsmul (Φ m)

/-- Every diagonal endomorphism `f^{⊗ |μ|}` preserves the Weyl submodule `𝕊^μ(k^n)`. -/
private theorem endTensorPower_mem_weylModuleOfShape
    (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram)
    (f : (Fin n → k) →ₗ[k] (Fin n → k))
    {x : ⨂[k] _ : Fin μ.card, Fin n → k}
    (hx : x ∈ (TauCeti.weylModuleOfShape k n μ).toSubmodule) :
    (PiTensorProduct.map fun _ : Fin μ.card ↦ f) x ∈
      (TauCeti.weylModuleOfShape k n μ).toSubmodule := by
  rw [TauCeti.weylModuleOfShape_toSubmodule, LinearMap.mem_range] at hx ⊢
  obtain ⟨v, rfl⟩ := hx
  refine ⟨(PiTensorProduct.map fun _ : Fin μ.card ↦ f) v, ?_⟩
  have hcomm := commute_permTensorActionAlgHom_endTensorPower k n μ.card
    (TauCeti.YoungTableau.youngSymmetrizerOver k
      (TauCeti.StandardYoungTableau.rowSuperstandard μ).toTableau) f
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm v

/-- The endomorphism action of `End_k(k^n)` on the Weyl module `𝕊^μ(k^n)`,
obtained by restricting `f^{⊗ |μ|}` to the invariant subspace `𝕊^μ(k^n)`. -/
noncomputable def weylModuleEndMap (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram)
    (f : (Fin n → k) →ₗ[k] (Fin n → k)) :
    Module.End k (TauCeti.weylModuleOfShape k n μ).toSubmodule :=
  LinearMap.restrict (PiTensorProduct.map fun _ : Fin μ.card ↦ f) fun _ hx ↦
    endTensorPower_mem_weylModuleOfShape k n μ f hx

/-- Coercion formula for `weylModuleEndMap`. -/
@[simp]
theorem weylModuleEndMap_apply_coe (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram)
    (f : (Fin n → k) →ₗ[k] (Fin n → k))
    (x : (TauCeti.weylModuleOfShape k n μ).toSubmodule) :
    ((weylModuleEndMap k n μ f x : (TauCeti.weylModuleOfShape k n μ).toSubmodule) :
      ⨂[k] _ : Fin μ.card, Fin n → k) =
    (PiTensorProduct.map fun _ : Fin μ.card ↦ f) x := by
  rfl

/-- `weylModuleEndMap` sends the identity endomorphism to the identity. -/
@[simp]
theorem weylModuleEndMap_id (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram) :
    weylModuleEndMap k n μ LinearMap.id = LinearMap.id := by
  ext x
  simp [PiTensorProduct.map_id]

/-- `weylModuleEndMap` respects composition of endomorphisms. -/
theorem weylModuleEndMap_comp (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram)
    (f g : (Fin n → k) →ₗ[k] (Fin n → k)) :
    weylModuleEndMap k n μ (f.comp g) =
      (weylModuleEndMap k n μ f).comp (weylModuleEndMap k n μ g) := by
  ext x
  simp only [LinearMap.comp_apply, weylModuleEndMap_apply_coe]
  exact LinearMap.congr_fun (endTensorPower_comp k n μ.card f g) x

/-- On invertible matrices `g ∈ GL_n(k)`, `weylModuleEndMap` agrees with the Weyl representation
`TauCeti.weylRepOfShape k n μ g`. -/
theorem weylModuleEndMap_gl_eq_weylRepOfShape
    (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram) (g : GL (Fin n) k) :
    weylModuleEndMap k n μ (g : Matrix (Fin n) (Fin n) k).toLin' =
      TauCeti.weylRepOfShape k n μ g := by
  ext x
  simp only [weylModuleEndMap_apply_coe, TauCeti.weylRepOfShape_apply_coe]
  exact LinearMap.congr_fun (glTensorPower_eq_tensorPowerRep k n μ.card g) x

/-- The `End_k(k^n)`-action on the Weyl module `𝕊^μ(k^n)` is scalar-homogeneous of degree `|μ|`. -/
theorem isDegreeHomogeneousMap_weylModuleEndMap
    (k : Type*) [Field k] [CharZero k] (n : ℕ) (μ : YoungDiagram) :
    IsDegreeHomogeneousMap (weylModuleEndMap k n μ) μ.card := by
  rw [isDegreeHomogeneousMap_iff]
  intro c f
  ext x
  simp only [weylModuleEndMap_apply_coe, LinearMap.smul_apply, SetLike.val_smul]
  exact LinearMap.congr_fun (endTensorPower_smul k n μ.card c f) x

/-- Degree separation sharpness: whenever `μ.colLen 0 ≤ n` (so `𝕊^μ(k^n) ≠ 0`), `weylModuleEndMap`
is NOT scalar-homogeneous of any degree `d' ≠ |μ|`. -/
theorem not_isDegreeHomogeneousMap_weylModuleEndMap_of_ne
    (k : Type*) [Field k] [CharZero k] {n d' : ℕ} {μ : YoungDiagram}
    (hn : μ.colLen 0 ≤ n) (hne : μ.card ≠ d') :
    ¬ IsDegreeHomogeneousMap (weylModuleEndMap k n μ) d' := by
  intro hdeg
  have : Nontrivial (TauCeti.weylModuleOfShape k n μ).toSubmodule :=
    TauCeti.nontrivial_weylModuleOfShape k n μ hn
  obtain ⟨x, hx⟩ := exists_ne (0 : (TauCeti.weylModuleOfShape k n μ).toSubmodule)
  have h1 := (isDegreeHomogeneousMap_iff.mp
    (isDegreeHomogeneousMap_weylModuleEndMap k n μ)) (2 : k) LinearMap.id
  have h2 := (isDegreeHomogeneousMap_iff.mp hdeg) (2 : k) LinearMap.id
  have heq : ((2 : k) ^ μ.card) • x = ((2 : k) ^ d') • x := by
    have hlin := congrArg (fun T ↦ T x) (h1.symm.trans h2)
    simpa only [weylModuleEndMap_id, LinearMap.smul_apply, LinearMap.id_apply] using hlin
  have hpow : (2 : k) ^ μ.card = (2 : k) ^ d' := by
    by_contra hc
    have hsub : ((2 : k) ^ μ.card - (2 : k) ^ d') • x = 0 :=
      (sub_smul ((2 : k) ^ μ.card) ((2 : k) ^ d') x).trans (sub_eq_zero.mpr heq)
    rcases smul_eq_zero.mp hsub with h0 | hx0
    · exact hc (sub_eq_zero.mp h0)
    · exact hx hx0
  have hnat : (2 : ℕ) ^ μ.card = (2 : ℕ) ^ d' := by exact_mod_cast hpow
  exact hne (Nat.pow_right_injective (by norm_num : 1 < 2) hnat)

end WeylModuleEndomorphismAction

section WeylDimensionFormulas

/-- Row length 0 of the single-row diagram `ofPartition (indiscrete d)` equals `d`. -/
private theorem rowLen_zero_ofPartition_indiscrete (d : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).rowLen 0 = d := by
  cases d with
  | zero =>
    rw [YoungDiagram.rowLen_ofPartition]
    simp [Nat.Partition.indiscrete]
  | succ m =>
    rw [YoungDiagram.rowLen_ofPartition]
    rw [Nat.Partition.indiscrete_parts (Nat.succ_ne_zero m)]
    simp

/-- Cells of the single-row diagram `ofPartition (indiscrete d)` are `{(0, j) | j < d}`. -/
private theorem cells_ofPartition_indiscrete (d : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).cells =
      (Finset.range d).image (fun j ↦ (0, j)) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · intro h
    have hi0 : i = 0 := by
      have hcol := YoungDiagram.colLen_ofPartition_indiscrete_le_one d
      have hlt : i < (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).colLen 0 := by
        rw [← YoungDiagram.mem_iff_lt_colLen]
        exact (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).isLowerSet
          (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) h
      omega
    subst hi0
    refine ⟨j, ?_, rfl, rfl⟩
    have hj : j < (YoungDiagram.ofPartition (Nat.Partition.indiscrete d)).rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen).mp h
    rw [rowLen_zero_ofPartition_indiscrete] at hj
    exact hj
  · rintro ⟨j', hj', rfl, rfl⟩
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_zero_ofPartition_indiscrete]
    exact hj'

/-- Cells of the single-column diagram `ofPartition (ones d)` are `{(i, 0) | i < d}`. -/
private theorem cells_ofPartition_ones (d : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d)).cells =
      (Finset.range d).image (fun i ↦ (i, 0)) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · intro h
    have hj0 : j = 0 := by
      have hrow := YoungDiagram.rowLen_ofPartition_ones_le_one d i
      have hlt : j < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d)).rowLen i :=
        (YoungDiagram.mem_iff_lt_rowLen).mp h
      omega
    subst hj0
    refine ⟨i, ?_, rfl, rfl⟩
    have hi : i < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d)).colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen).mp h
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate] at hi
    exact hi
  · rintro ⟨i', hi', rfl, rfl⟩
    rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_zero_ofPartition,
      TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    exact hi'

/-- Product of `(n + j)` for `j ∈ range d` equals `d! * choose (n + d - 1) d` whenever `1 ≤ n`. -/
private theorem prod_range_add_eq_factorial_mul_choose {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∏ j ∈ Finset.range d, (n + j) = d.factorial * Nat.choose (n + d - 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    have hsub : n + (d + 1) - 1 = (n + d - 1) + 1 := by omega
    rw [hsub, Nat.succ_descFactorial_succ]
    have hsub2 : n + d - 1 + 1 = n + d := by omega
    rw [hsub2, mul_comm]

/-- Product of `(n - i)` for `i ∈ range d` equals `d! * choose n d`. -/
private theorem prod_range_sub_eq_factorial_mul_choose (n d : ℕ) :
    ∏ i ∈ Finset.range d, (n - i) = d.factorial * Nat.choose n d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

/-- **Symmetric power Weyl dimension formula**: for all `n, d : ℕ` and every characteristic-zero
field `k`, the Weyl module for the one-row partition `(d)` has dimension `choose (n + d - 1) d`. -/
theorem finrank_weylModuleOfShape_indiscrete
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    Module.finrank k
      (TauCeti.weylModuleOfShape k n
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete d))).toSubmodule =
    Nat.choose (n + d - 1) d := by
  let μ := YoungDiagram.ofPartition (Nat.Partition.indiscrete d)
  by_cases hd0 : d = 0
  · subst hd0
    have hμ0 : μ.colLen 0 ≤ n := by
      have hcard : μ.colLen 0 = 0 := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        simp [Nat.Partition.indiscrete]
      omega
    have hfin := TauCeti.finrank_weylModuleOfShape (k := k) (n := n) μ
    have hhc := TauCeti.card_boundedSSYT_mul_prod_hookLength hμ0
    have hcells : μ.cells = ∅ := by simp [μ, cells_ofPartition_indiscrete]
    rw [hcells] at hhc
    simp only [Finset.prod_empty, mul_one] at hhc
    rw [hfin, hhc]
    simp
  · by_cases hn0 : n = 0
    · subst hn0
      have hcol : 0 < μ.colLen 0 := by
        rw [YoungDiagram.colLen_zero_ofPartition]
        cases d with
        | zero => exact absurd rfl hd0
        | succ m =>
          rw [Nat.Partition.indiscrete_parts (Nat.succ_ne_zero m)]
          simp
      have hbot : TauCeti.weylModuleOfShape k 0 μ = ⊥ :=
        (TauCeti.weylModuleOfShape_eq_bot_iff k 0 μ).mpr hcol
      have hsub : (TauCeti.weylModuleOfShape k 0 μ).toSubmodule = ⊥ := by
        rw [hbot]; rfl
      rw [hsub, finrank_bot]
      have hlt : 0 + d - 1 < d := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hcol : μ.colLen 0 ≤ n :=
        le_trans (YoungDiagram.colLen_ofPartition_indiscrete_le_one d) hn1
      have hfin := TauCeti.finrank_weylModuleOfShape (k := k) (n := n) μ
      have hhc := TauCeti.card_boundedSSYT_mul_prod_hookLength hcol
      have hhook : ∏ c ∈ μ.cells, μ.hookLength c = d.factorial := by
        rw [YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one
          (YoungDiagram.colLen_ofPartition_indiscrete_le_one d),
          YoungDiagram.card_ofPartition]
      have hcontent : ∏ c ∈ μ.cells, (n + c.2 - c.1) = d.factorial * Nat.choose (n + d - 1) d := by
        rw [cells_ofPartition_indiscrete, Finset.prod_image]
        · simpa using prod_range_add_eq_factorial_mul_choose hn1 d
        · intro a _ b _ hab
          exact (Prod.mk.inj hab).2
      rw [hhook, hcontent] at hhc
      have hpos : 0 < d.factorial := Nat.factorial_pos d
      rw [hfin]
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hhc, mul_comm])

/-- **Exterior power Weyl dimension formula**: for all `n, d : ℕ` and every characteristic-zero
field `k`, the Weyl module for the one-column partition `(1^d)` has dimension `choose n d`. -/
theorem finrank_weylModuleOfShape_ones
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    Module.finrank k
      (TauCeti.weylModuleOfShape k n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d))).toSubmodule =
    Nat.choose n d := by
  let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d)
  have hcol_eq : μ.colLen 0 = d := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  by_cases hdn : d ≤ n
  · have hcol : μ.colLen 0 ≤ n := hcol_eq ▸ hdn
    have hfin := TauCeti.finrank_weylModuleOfShape (k := k) (n := n) μ
    have hhc := TauCeti.card_boundedSSYT_mul_prod_hookLength hcol
    have hhook : ∏ c ∈ μ.cells, μ.hookLength c = d.factorial := by
      rw [YoungDiagram.prod_hookLength_eq_factorial_of_rowLen_le_one
        (YoungDiagram.rowLen_ofPartition_ones_le_one d 0),
        YoungDiagram.card_ofPartition]
    have hcontent : ∏ c ∈ μ.cells, (n + c.2 - c.1) = d.factorial * Nat.choose n d := by
      rw [cells_ofPartition_ones, Finset.prod_image]
      · simpa using prod_range_sub_eq_factorial_mul_choose n d
      · intro a _ b _ hab
        exact (Prod.mk.inj hab).1
    rw [hhook, hcontent] at hhc
    have hpos : 0 < d.factorial := Nat.factorial_pos d
    rw [hfin]
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hhc, mul_comm])
  · have hlt : n < d := Nat.lt_of_not_ge hdn
    have hbot : TauCeti.weylModuleOfShape k n μ = ⊥ :=
      (TauCeti.weylModuleOfShape_eq_bot_iff k n μ).mpr (hcol_eq ▸ hlt)
    have hsub : (TauCeti.weylModuleOfShape k n μ).toSubmodule = ⊥ := by
      rw [hbot]; rfl
    rw [hsub, finrank_bot]
    exact (Nat.choose_eq_zero_of_lt hlt).symm

/-- **Schur–Weyl dimension identity**: the sum of `dim(S^μ) * dim(𝕊^μ(k^n))` over all partitions
`μ ⊢ d` equals `n ^ d`. -/
theorem sum_finrank_spechtModule_mul_finrank_weylModuleOfShape_eq_pow
    (k : Type*) [Field k] [CharZero k] (n d : ℕ) :
    ∑ μ : d.Partition,
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) *
        Module.finrank k
          (TauCeti.weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule = n ^ d :=
  TauCeti.sum_finrank_spechtModule_mul_finrank_weylModuleOfShape k n d

end WeylDimensionFormulas

section ConcreteWitnesses

/-- Concrete witness (`n = 2, d = 2`): the symmetric square `Sym^2(k^2)` has dimension `3`. -/
theorem finrank_weylModuleOfShape_two_indiscrete_two (k : Type*) [Field k] [CharZero k] :
    Module.finrank k
      (TauCeti.weylModuleOfShape k 2
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))).toSubmodule = 3 := by
  rw [finrank_weylModuleOfShape_indiscrete]
  norm_num

/-- Concrete witness (`n = 2, d = 2`): the exterior square `⋀^2(k^2)` has dimension `1`. -/
theorem finrank_weylModuleOfShape_two_ones_two (k : Type*) [Field k] [CharZero k] :
    Module.finrank k
      (TauCeti.weylModuleOfShape k 2
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))).toSubmodule = 1 := by
  rw [finrank_weylModuleOfShape_ones]
  norm_num

/-- Concrete faithfulness witness (`n = 2, d = 2`): `k[S_2] → End_k((k^2)^{⊗ 2})` is injective. -/
theorem permTensorActionAlgHom_two_two_injective (k : Type*) [Field k] :
    Function.Injective (TauCeti.permTensorActionAlgHom k 2 2) :=
  permTensorActionAlgHom_injective_of_le k (le_refl 2)

/-- Explicit cell set of the Young diagram `(2, 1)`. -/
private theorem cells_ofPartition_singletonSecondRow_one :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells =
      {(0, 0), (0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  match i with
  | 0 =>
    simp only [List.getD_cons_zero, true_and, Nat.zero_ne_one, false_and, or_false]
    omega
  | 1 =>
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.one_ne_zero, false_and, false_or,
      true_and]
    omega
  | i + 2 =>
    simp only [List.getD_cons_succ, List.getD_nil, Nat.not_lt_zero, false_iff, not_or, not_and]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

/-- Concrete hook-length product witness: the partition `(2, 1)` of `3` has hook lengths `3, 1, 1`,
whose product is `3`. -/
theorem prod_hookLength_singletonSecondRow_one :
    ∏ c ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells,
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).hookLength c = 3 := by
  let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hrow0 : μ.rowLen 0 = 2 := by
    rw [show μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) from rfl,
      YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    rfl
  have hrow1 : μ.rowLen 1 = 1 :=
    YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  have hcol0 : μ.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  have hcol1 : μ.colLen 1 = 1 := by
    rw [YoungDiagram.colLen_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  have h00 : μ.hookLength (0, 0) = 3 := by
    simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow0, hcol0]
  have h01 : μ.hookLength (0, 1) = 1 := by
    simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow0, hcol1]
  have h10 : μ.hookLength (1, 0) = 1 := by
    simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow1, hcol0]
  change ∏ c ∈ μ.cells, μ.hookLength c = 3
  rw [cells_ofPartition_singletonSecondRow_one]
  simp [h00, h01, h10]

/-- Concrete Young symmetrizer witness for the partition `(2, 1)` of `3`: `c_t^2 = 3 • c_t`, and
`3⁻¹ • c_t` is a nonzero idempotent in `k[S_3]`. -/
theorem youngSymmetrizer_sq_singletonSecondRow_one
    (k : Type*) [Field k] [CharZero k]
    (t : TauCeti.YoungTableau
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))) :
    (TauCeti.YoungTableau.youngSymmetrizerOver k t *
        TauCeti.YoungTableau.youngSymmetrizerOver k t =
      (3 : k) • TauCeti.YoungTableau.youngSymmetrizerOver k t) ∧
    IsIdempotentElem ((3 : k)⁻¹ • TauCeti.YoungTableau.youngSymmetrizerOver k t) ∧
    (3 : k)⁻¹ • TauCeti.YoungTableau.youngSymmetrizerOver k t ≠ 0 := by
  have hprod : (∏ c ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells,
      ((YoungDiagram.ofPartition
        (TauCeti.Nat.Partition.singletonSecondRow 1)).hookLength c : k)) = (3 : k) := by
    rw [← Nat.cast_prod, prod_hookLength_singletonSecondRow_one]
    norm_num
  obtain ⟨hsq, _, _, _, hidem, hne⟩ := youngSymmetrizer_quasiIdempotent_hook k t
  rw [youngIdempotent_def, hprod] at hidem hne
  rw [hprod] at hsq
  exact ⟨hsq, hidem, hne⟩

/-- Concrete Weyl dimension witness: for `n = 3` and the partition `(2, 1)`, the Weyl module
`𝕊^{(2,1)}(k^3)` has dimension `8` (matching the adjoint representation of `SL_3`). -/
theorem finrank_weylModuleOfShape_three_singletonSecondRow_one
    (k : Type*) [Field k] [CharZero k] :
    Module.finrank k
      (TauCeti.weylModuleOfShape k 3
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))).toSubmodule =
          8 := by
  rw [TauCeti.finrank_weylModuleOfShape, TauCeti.card_boundedSSYT_three_singletonSecondRow_one]

/-- Concrete witness (`n = 2, d = 2`): the symmetric and exterior square dimensions sum to `2^2`. -/
theorem finrank_two_indiscrete_add_ones_eq_pow (k : Type*) [Field k] [CharZero k] :
    Module.finrank k
      (TauCeti.weylModuleOfShape k 2
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))).toSubmodule +
    Module.finrank k
      (TauCeti.weylModuleOfShape k 2
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))).toSubmodule = 2 ^ 2 := by
  rw [finrank_weylModuleOfShape_two_indiscrete_two, finrank_weylModuleOfShape_two_ones_two]
  norm_num

end ConcreteWitnesses

end PaperLib.RepresentationTheory.PolynomialFunctor.SchurWeyl
