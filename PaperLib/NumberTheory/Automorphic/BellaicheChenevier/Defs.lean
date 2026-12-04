/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Selmer.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Shared Algebraic & Cohomological Foundations for Bellaiche--Chenevier GMAs

This module establishes the foundational algebraic and cohomological structures for
Bellaiche--Chenevier generalized matrix algebras and twisted Selmer cohomology, following
J. Bellaiche and
G. Chenevier, *Families of Galois Representations and Selmer Groups* (Asterisque 324,
2009, Chapter 1 and Chapters 8--9) and K. A. Ribet, *A modular construction of unramified
p-extensions of $\mathbb{Q}(\mu_p)$* (Invent. Math. 34, 1976, pp. 151--162).

## Main definitions

* `NumberTheory.BellaicheChenevier.Pseudorep`: Central trace-like $R$-linear functional
  $T : A \to R$ of formal dimension `dim` on an $R$-algebra $A$, together with its
  two-sided trace kernel `kerSubmodule` and symmetric bilinear determinant pairing
  `bilinearDet2`.
* `NumberTheory.BellaicheChenevier.GenMatrixAlgebra`: Generalized matrix algebra (GMA) of
  rank-one-diagonal type $(1,\dots,1)$ over a commutative ring $R$ on $r$ corner
  $R$-modules `M i j`, equipped with associative bilinear multiplication `mulMap`,
  diagonal $R$-identifications `diagEquiv`, and symmetric trace.
* `NumberTheory.BellaicheChenevier.GmaElem`, `gmaTrace`: Formal $r \times r$ matrix
  elements of a GMA and their trace functional.
* `NumberTheory.BellaicheChenevier.GenMatrixAlgebra.pairIdeal`, `reducibilityIdeal`,
  `totalReducibilityIdeal`: Off-diagonal pairing ideals
  $\varphi_{iji}(M_{ij} \times M_{ji}) \subseteq R$, partial reducibility ideals
  $I_{\mathcal{P}}$, and total reducibility ideal $I_{\mathrm{red}}$.
* `NumberTheory.BellaicheChenevier.GenMatrixAlgebra.offDiagPathSubmodule`: Intermediate
  path submodule
  $J_{ij}(E, I) = I \cdot M_{ij} + \sum_{k \notin \{i,j\}} M_{ik} M_{kj} \subseteq M_{ij}$
  governing off-diagonal 1-cocycles in Bellaiche--Chenevier Theorem 1.5.5.
* `NumberTheory.BellaicheChenevier.GmaRepHom`: Multiplicative group representation
  $\rho : G \to E$ into a generalized matrix algebra.
* `NumberTheory.BellaicheChenevier.TwistedCocycle`, `TwistedCoboundary`, `TwistedH1`:
  Inhomogeneous 1-cocycles, 1-coboundaries, and first group cohomology $H^1(G, N(\chi))$
  for a character $\chi : G \to S^\times$ acting on an $S$-module $N$.
* `NumberTheory.BellaicheChenevier.unramifiedLocalH1`, `twistedLocalize`,
  `twistedSelmerModule`: Unramified local cohomology $H^1_{\mathrm{ur}}(G_v, N(\chi))$
  for normal inertia $I_v \trianglelefteq G_v$ and global Selmer submodules cut out via
  `NumberTheory.LinearSelmerStructure` and `NumberTheory.selmerModule`.
-/

public section

namespace PaperLib.NumberTheory.BellaicheChenevier

open scoped BigOperators

section Pseudorep

/-- A central trace functional (pre-pseudorepresentation) of formal dimension `dim` on an
$R$-algebra $A$, satisfying $T(1) = \mathrm{dim}$ and $T(xy) = T(yx)$
(Bellaiche--Chenevier, Asterisque 324, Section 1.2). -/
structure Pseudorep (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- Underlying $R$-linear trace map $T : A \to R$. -/
  trace : A →ₗ[R] R
  /-- Formal dimension $d \in \mathbb{N}$ of the pseudorepresentation. -/
  dim : ℕ
  /-- Normalization $T(1) = d$ in $R$. -/
  trace_one : trace 1 = (dim : R)
  /-- Central symmetry $T(xy) = T(yx)$ for all $x, y \in A$. -/
  trace_mul_comm : ∀ x y : A, trace (x * y) = trace (y * x)

/-- The trace kernel $\{x \in A \mid \forall y \in A, T(xy) = 0\}$ as an $R$-submodule of $A$. -/
@[expose] def Pseudorep.kerSubmodule {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) : Submodule R A where
  carrier := {x : A | ∀ y : A, T.trace (x * y) = 0}
  add_mem' {x₁ x₂} hx₁ hx₂ y := by
    rw [add_mul, map_add, hx₁ y, hx₂ y, add_zero]
  zero_mem' y := by
    rw [zero_mul, map_zero]
  smul_mem' c {x} hx y := by
    rw [Algebra.smul_mul_assoc, map_smul, hx y, smul_zero]

@[scoped simp]
theorem Pseudorep.mem_kerSubmodule {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x : A) :
    x ∈ T.kerSubmodule ↔ ∀ y : A, T.trace (x * y) = 0 :=
  Iff.rfl

/-- Left ideal invariance of the trace kernel $\ker T$. -/
theorem Pseudorep.mul_left_mem_ker {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) {x : A} (hx : x ∈ T.kerSubmodule) (a : A) :
    a * x ∈ T.kerSubmodule := by
  intro y
  rw [mul_assoc a x y, T.trace_mul_comm a (x * y), mul_assoc x y a]
  exact hx (y * a)

/-- Right ideal invariance of the trace kernel $\ker T$. -/
theorem Pseudorep.mul_right_mem_ker {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) {x : A} (hx : x ∈ T.kerSubmodule) (a : A) :
    x * a ∈ T.kerSubmodule := by
  intro y
  rw [mul_assoc]
  exact hx (a * y)

/-- Symmetric bilinear determinant expression $T(x)T(y) - T(xy)$ appearing in the
2-dimensional Cayley--Hamilton identity (Bellaiche--Chenevier, Section 1.2.1). -/
@[expose] def Pseudorep.bilinearDet2 {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y : A) : R :=
  T.trace x * T.trace y - T.trace (x * y)

theorem Pseudorep.bilinearDet2_symm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x y : A) :
    T.bilinearDet2 x y = T.bilinearDet2 y x := by
  unfold Pseudorep.bilinearDet2
  rw [mul_comm (T.trace x) (T.trace y), T.trace_mul_comm x y]

/-- The rank-1 pseudorepresentation attached to an $R$-algebra homomorphism $\chi : A \to R$. -/
@[expose] def Pseudorep.ofAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : A →ₐ[R] R) : Pseudorep R A where
  trace := χ.toLinearMap
  dim := 1
  trace_one := by
    change χ 1 = ((1 : ℕ) : R)
    rw [map_one, Nat.cast_one]
  trace_mul_comm x y := by
    change χ (x * y) = χ (y * x)
    rw [map_mul, map_mul, mul_comm]

/-- Direct sum of two pseudorepresentations $T_1 + T_2$ on the same $R$-algebra $A$. -/
@[expose] def Pseudorep.addSum {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T₁ T₂ : Pseudorep R A) : Pseudorep R A where
  trace := T₁.trace + T₂.trace
  dim := T₁.dim + T₂.dim
  trace_one := by
    simp only [LinearMap.add_apply, T₁.trace_one, T₂.trace_one, Nat.cast_add]
  trace_mul_comm x y := by
    simp only [LinearMap.add_apply, T₁.trace_mul_comm, T₂.trace_mul_comm]

end Pseudorep

section GenMatrixAlgebra

/-- A generalized matrix algebra (GMA) of multiplicity-free type $(1, \dots, 1)$ on $r$
blocks over a commutative ring $R$ with corner $R$-modules `M i j`
(Bellaiche--Chenevier, Definition 1.3.1). -/
structure GenMatrixAlgebra (R : Type*) [CommRing R] (r : ℕ)
    (M : Fin r → Fin r → Type*) [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module R (M i j)] where
  /-- Bilinear multiplication $\varphi_{ijk} : M_{ij} \to M_{jk} \to M_{ik}$. -/
  mulMap : ∀ i j k : Fin r, M i j →ₗ[R] M j k →ₗ[R] M i k
  /-- Identification of each diagonal corner $M_{ii}$ with $R$. -/
  diagEquiv : ∀ i : Fin r, M i i ≃ₗ[R] R
  /-- Left unit compatibility along the diagonal identification. -/
  mul_diag_left : ∀ (i j : Fin r) (c : R) (x : M i j),
    mulMap i i j ((diagEquiv i).symm c) x = c • x
  /-- Right unit compatibility along the diagonal identification. -/
  mul_diag_right : ∀ (i j : Fin r) (x : M i j) (c : R),
    mulMap i j j x ((diagEquiv j).symm c) = c • x
  /-- Diagonal multiplication agrees with ring multiplication in $R$. -/
  diagEquiv_mul : ∀ (i : Fin r) (a b : M i i),
    diagEquiv i (mulMap i i i a b) = diagEquiv i a * diagEquiv i b
  /-- Associativity $\varphi_{ikl}(\varphi_{ijk}(a,b), c) =
  \varphi_{ijl}(a, \varphi_{jkl}(b,c))$. -/
  mulMap_assoc : ∀ (i j k l : Fin r) (a : M i j) (b : M j k) (c : M k l),
    mulMap i k l (mulMap i j k a b) c = mulMap i j l a (mulMap j k l b c)
  /-- Central trace symmetry $\mathrm{tr}(\varphi_{iji}(a,b)) =
  \mathrm{tr}(\varphi_{jij}(b,a))$. -/
  trace_symm : ∀ (i j : Fin r) (a : M i j) (b : M j i),
    diagEquiv i (mulMap i j i a b) = diagEquiv j (mulMap j i j b a)

/-- The unit element $e_i \in M_{ii}$ corresponding to $1 \in R$. -/
@[expose] def GenMatrixAlgebra.diagUnit {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (i : Fin r) : M i i :=
  (E.diagEquiv i).symm 1

@[scoped simp]
theorem GenMatrixAlgebra.diagEquiv_diagUnit {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (i : Fin r) :
    E.diagEquiv i (E.diagUnit i) = 1 :=
  LinearEquiv.apply_symm_apply (E.diagEquiv i) 1

/-- Formal $r \times r$ matrix element $x = (x_{ij})_{1 \le i,j \le r}$ of a GMA $E$. -/
@[ext]
structure GmaElem {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) where
  /-- Entry in corner $M_{ij}$. -/
  entry : ∀ i j : Fin r, M i j

/-- Trace $\mathcal{T}(x) = \sum_{i=1}^r \mathrm{diagEquiv}_i(x_{ii}) \in R$ on a GMA. -/
@[expose] def gmaTrace {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (x : GmaElem E) : R :=
  ∑ i : Fin r, E.diagEquiv i (x.entry i i)

/-- Matrix-style multiplication of two GMA elements. -/
@[expose] def gmaMul {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (x y : GmaElem E) : GmaElem E where
  entry i k := ∑ j : Fin r, E.mulMap i j k (x.entry i j) (y.entry j k)

/-- Identity element of a GMA with diagonal entries `diagUnit i` and off-diagonal $0$. -/
@[expose] def gmaOne {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) : GmaElem E where
  entry i j := if h : i = j then h ▸ E.diagUnit i else 0

/-- Pairing ideal $I_{ij} = \mathrm{span}_R\{\mathrm{diag}_i(\varphi_{iji}(a, b))\} \subseteq R$
attached to off-diagonal corners $(i, j)$ (Bellaiche--Chenevier, Section 1.5.1). -/
@[expose] def GenMatrixAlgebra.pairIdeal {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (i j : Fin r) : Ideal R :=
  Ideal.span (Set.range fun p : M i j × M j i =>
    E.diagEquiv i (E.mulMap i j i p.1 p.2))

theorem GenMatrixAlgebra.mul_mem_pairIdeal {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (i j : Fin r) (a : M i j) (b : M j i) :
    E.diagEquiv i (E.mulMap i j i a b) ∈ E.pairIdeal i j :=
  Ideal.subset_span ⟨(a, b), rfl⟩

/-- Symmetry $I_{ij} = I_{ji}$ of off-diagonal pairing ideals via GMA trace symmetry. -/
theorem GenMatrixAlgebra.pairIdeal_symm {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    E.pairIdeal i j = E.pairIdeal j i := by
  apply le_antisymm
  · rw [GenMatrixAlgebra.pairIdeal, Ideal.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    dsimp only
    rw [E.trace_symm i j a b]
    exact E.mul_mem_pairIdeal j i b a
  · rw [GenMatrixAlgebra.pairIdeal, Ideal.span_le]
    rintro _ ⟨⟨b, a⟩, rfl⟩
    dsimp only
    rw [E.trace_symm j i b a]
    exact E.mul_mem_pairIdeal i j a b

/-- Partial reducibility ideal $I_{\mathcal{P}} = \sum_{P(i) \ne P(j)} I_{ij} \subseteq R$
for a block partition $P : \mathrm{Fin}\,r \to S$ (Bellaiche--Chenevier, Definition 1.5.1). -/
@[expose] def GenMatrixAlgebra.reducibilityIdeal {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) {S : Type*} (P : Fin r → S) : Ideal R :=
  ⨆ (i : Fin r) (j : Fin r) (_ : P i ≠ P j), E.pairIdeal i j

/-- Total reducibility ideal $I_{\mathrm{red}} = \sum_{i \ne j} I_{ij} \subseteq R$
corresponding to the discrete partition $P = \mathrm{id}$. -/
@[expose] def GenMatrixAlgebra.totalReducibilityIdeal {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) : Ideal R :=
  E.reducibilityIdeal id

/-- Off-diagonal intermediate path submodule
$J_{ij}(E, I) = I \cdot M_{ij} \sqcup \bigsqcup_{k \notin \{i, j\}} \mathrm{im}(\varphi_{ikj})$
inside $M_{ij}$ (Bellaiche--Chenevier, Theorem 1.5.5). -/
@[expose] def GenMatrixAlgebra.offDiagPathSubmodule {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (I : Ideal R) (i j : Fin r) : Submodule R (M i j) :=
  (I • (⊤ : Submodule R (M i j))) ⊔
    ⨆ (k : Fin r) (_ : k ≠ i) (_ : k ≠ j),
      Submodule.span R (Set.range fun p : M i k × M k j => E.mulMap i k j p.1 p.2)

/-- Group representation $\rho : G \to E$ into a generalized matrix algebra. -/
structure GmaRepHom {R : Type*} [CommRing R] {r : ℕ}
    {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]
    (E : GenMatrixAlgebra R r M) (G : Type*) [Group G] where
  /-- Underlying map $G \to E$. -/
  rho : G → GmaElem E
  /-- Identity preservation $\rho(1) = 1_E$. -/
  rho_one : rho 1 = gmaOne E
  /-- Multiplicativity $\rho(gh) = \rho(g)\rho(h)$ in $E$. -/
  rho_mul : ∀ g h : G, rho (g * h) = gmaMul E (rho g) (rho h)

end GenMatrixAlgebra

section TwistedCohomology

/-- Ratio character $\chi_1 \chi_2^{-1} : G \to S^\times$ of two characters into units. -/
@[expose] def ratioChar {S G : Type*} [CommRing S] [Group G] (χ₁ χ₂ : G →* Sˣ) : G →* Sˣ where
  toFun g := χ₁ g * (χ₂ g)⁻¹
  map_one' := by
    rw [map_one, map_one, inv_one, mul_one]
  map_mul' g h := by
    rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

/-- The $S$-module of inhomogeneous 1-cocycles $Z^1(G, N(\chi))$ consisting of maps
$c : G \to N$ satisfying $c(gh) = \chi(g) \cdot c(h) + c(g)$. -/
@[expose] def TwistedCocycle (S G N : Type*) [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : Submodule S (G → N) where
  carrier := {c : G → N | ∀ g h : G, c (g * h) = ((χ g : Sˣ) : S) • c h + c g}
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, smul_add]
    abel
  zero_mem' g h := by
    simp only [Pi.zero_apply, smul_zero, add_zero]
  smul_mem' s {c} hc g h := by
    simp only [Pi.smul_apply, hc g h, smul_add, smul_comm s ((χ g : Sˣ) : S)]

theorem mem_twistedCocycle {S G N : Type*} [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) (c : G → N) :
    c ∈ TwistedCocycle S G N χ ↔ ∀ g h : G, c (g * h) = ((χ g : Sˣ) : S) • c h + c g :=
  Iff.rfl

/-- Every inhomogeneous 1-cocycle vanishes at the identity element $1 \in G$. -/
theorem twistedCocycle_apply_one {S G N : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (c : TwistedCocycle S G N χ) :
    c.1 1 = 0 := by
  have h1 := c.2 1 1
  rw [mul_one, map_one, Units.val_one, one_smul] at h1
  exact left_eq_add.mp h1

/-- Principal 1-coboundary $g \mapsto (\chi(g) - 1) \cdot n$ attached to $n \in N$. -/
@[expose] def coboundaryMap (S G N : Type*) [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : N →ₗ[S] TwistedCocycle S G N χ where
  toFun n :=
    ⟨fun g => (((χ g : Sˣ) : S) - 1) • n, fun g h => by
      dsimp only
      rw [map_mul, Units.val_mul, smul_smul, ← add_smul]
      congr 1
      ring⟩
  map_add' n₁ n₂ := by
    ext g
    exact smul_add (((χ g : Sˣ) : S) - 1) n₁ n₂
  map_smul' s n := by
    ext g
    exact smul_comm (((χ g : Sˣ) : S) - 1) s n

/-- Submodule of 1-coboundaries $B^1(G, N(\chi)) \subseteq Z^1(G, N(\chi))$. -/
@[expose] def TwistedCoboundary (S G N : Type*) [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : Submodule S (TwistedCocycle S G N χ) :=
  LinearMap.range (coboundaryMap S G N χ)

/-- Twisted first group cohomology $H^1(G, N(\chi)) = Z^1(G, N(\chi)) / B^1(G, N(\chi))$
as an $S$-module. -/
abbrev TwistedH1 (S G N : Type*) [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : Type _ :=
  (TwistedCocycle S G N χ) ⧸ (TwistedCoboundary S G N χ)

/-- Quotient projection $Z^1(G, N(\chi)) \to H^1(G, N(\chi))$. -/
@[expose] def mkTwistedH1 {S G N : Type*} [CommRing S] [Group G] [AddCommGroup N] [Module S N]
    (χ : G →* Sˣ) : TwistedCocycle S G N χ →ₗ[S] TwistedH1 S G N χ :=
  Submodule.mkQ (TwistedCoboundary S G N χ)

/-- Functorial restriction of 1-cocycles along a group homomorphism $\iota : H \to G$. -/
@[expose] def resTwistedCocycle {S G H N : Type*} [CommRing S] [Group G] [Group H]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (ι : H →* G) :
    TwistedCocycle S G N χ →ₗ[S] TwistedCocycle S H N (χ.comp ι) where
  toFun c :=
    ⟨fun h => c.1 (ι h), fun h₁ h₂ => by
      dsimp only [MonoidHom.comp_apply]
      rw [map_mul]
      exact c.2 (ι h₁) (ι h₂)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Functorial restriction $H^1(G, N(\chi)) \to H^1(H, N(\chi \circ \iota))$ in degree 1. -/
@[expose] def resTwistedH1 {S G H N : Type*} [CommRing S] [Group G] [Group H]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (ι : H →* G) :
    TwistedH1 S G N χ →ₗ[S] TwistedH1 S H N (χ.comp ι) :=
  Submodule.mapQ (TwistedCoboundary S G N χ) (TwistedCoboundary S H N (χ.comp ι))
    (resTwistedCocycle χ ι)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      ext g
      rfl)

/-- Unramified local cohomology $H^1_{\mathrm{ur}}(G_v, N(\chi)) =
\ker(H^1(G_v, N(\chi)) \to H^1(I_v, N(\chi)))$ for an inertia subgroup $I_v \le G_v$. -/
@[expose] def unramifiedLocalH1 (S Gv N : Type*) [CommRing S] [Group Gv]
    [AddCommGroup N] [Module S N] (χv : Gv →* Sˣ) (Iv : Subgroup Gv) :
    Submodule S (TwistedH1 S Gv N χv) :=
  LinearMap.ker (resTwistedH1 χv Iv.subtype)

/-- Family of local restriction maps $H^1(G, N(\chi)) \to H^1(D_v, N(\chi|_{D_v}))$
for decomposition subgroups $D_v \le G$ indexed by $v \in V$. -/
@[expose] def twistedLocalize (S G N : Type*) {V : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (decomp : V → Subgroup G) (v : V) :
    TwistedH1 S G N χ →ₗ[S] TwistedH1 S (decomp v) N (χ.comp (decomp v).subtype) :=
  resTwistedH1 χ (decomp v).subtype

/-- Global Selmer $S$-submodule $H^1_{\mathcal{F}}(G, N(\chi)) \le H^1(G, N(\chi))$
cut out by a `NumberTheory.LinearSelmerStructure` on local decomposition cohomology. -/
@[expose] def twistedSelmerModule {S G N V : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] (χ : G →* Sˣ) (decomp : V → Subgroup G)
    (F : NumberTheory.LinearSelmerStructure S
      (fun v => TwistedH1 S (decomp v) N (χ.comp (decomp v).subtype))) :
    Submodule S (TwistedH1 S G N χ) :=
  NumberTheory.selmerModule (twistedLocalize S G N χ decomp) F

theorem mem_twistedSelmerModule {S G N V : Type*} [CommRing S] [Group G]
    [AddCommGroup N] [Module S N] {χ : G →* Sˣ} {decomp : V → Subgroup G}
    (F : NumberTheory.LinearSelmerStructure S
      (fun v => TwistedH1 S (decomp v) N (χ.comp (decomp v).subtype)))
    (x : TwistedH1 S G N χ) :
    x ∈ twistedSelmerModule χ decomp F ↔
      ∀ v : V, twistedLocalize S G N χ decomp v x ∈ F.localCond v :=
  NumberTheory.mem_selmerModule_iff

end TwistedCohomology

end PaperLib.NumberTheory.BellaicheChenevier
