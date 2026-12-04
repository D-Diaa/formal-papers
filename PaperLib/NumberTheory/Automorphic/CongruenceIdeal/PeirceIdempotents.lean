/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.GeneralizedMatrixAlgebra

/-!
# GMA Algebra Structure, Orthogonal Peirce Idempotents, and Corner Decomposition

This module constructs the associative unital $R$-algebra structure, formal-dimension-$r$ central
trace pseudorepresentation, complete system of orthogonal diagonal Peirce idempotents, corner
embeddings and projections, diagonal Peirce-centralizer subalgebra, block-partition idempotents,
and exact trace-kernel characterization for multiplicity-free generalized matrix algebras (GMAs),
following J. Bellaiche and G. Chenevier, *Families of Galois Representations and Selmer Groups*
(Asterisque 324, 2009, Chapter 1, Sections 1.3.1--1.3.2).

## Main definitions and results

* `instAddCommGroupGmaElem`,
  `instRingGmaElem`,
  `instAlgebraGmaElem`: Entrywise additive group, associative unital
  ring, and $R$-algebra structures on `GmaElem E` with central scalar map `gmaScalarRingHom E`.
* `gmaTraceLinearMap`,
  `gmaPseudorep`: $R$-linear trace functional and canonical
  formal-dimension-$r$ central trace pseudorepresentation on `GmaElem E`.
* `peirceIdem`: Diagonal Peirce idempotents $e_1, \dots, e_r \in E$
  satisfying $e_i e_j = 0$ (`peirceIdem_mul_orthogonal`), $e_i^2 = e_i$ (`peirceIdem_idem`),
  $\sum_{i=1}^r e_i = 1_E$ (`sum_peirceIdem`), and $\mathcal{T}(e_i) = 1$ (`gmaTrace_peirceIdem`).
* `cornerEmbed`,
  `cornerProj`: Corner $R$-linear inclusion and projection maps
  satisfying `cornerProj ∘ₗ cornerEmbed = id` and exact Peirce corner recovery
  $e_i x e_j = \iota_{ij}(x_{ij})$ (`peirceSandwich_eq_cornerEmbed`).
* `diagTupleAlgHom`,
  `mem_range_diagTupleAlgHom_iff`,
  `blockIdem`: Diagonal subalgebra $R^r \hookrightarrow E$
  identified with the centralizer of $\{e_1, \dots, e_r\}$, together with block-partition
  idempotents $e_{P, s} = \sum_{P(i)=s} e_i$.
* `mem_gmaPseudorep_kerSubmodule_iff`,
  `kerSubmodule_entry_diag_eq_zero`: Exact corner-pairing
  characterization of the GMA trace kernel $\ker \mathcal{T}$ and unconditional vanishing of its
  diagonal entries.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped BigOperators

section UnfoldHelpers

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

private theorem diagUnit_eq (E : GenMatrixAlgebra R r M) (i : Fin r) :
    E.diagUnit i = (E.diagEquiv i).symm 1 := rfl

private theorem gmaTrace_eq (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaTrace E x = ∑ i : Fin r, E.diagEquiv i (x.entry i i) := rfl

private theorem gmaMul_entry_eq (E : GenMatrixAlgebra R r M) (x y : GmaElem E) (i k : Fin r) :
    (gmaMul E x y).entry i k = ∑ j : Fin r, E.mulMap i j k (x.entry i j) (y.entry j k) := rfl

private theorem gmaOne_entry_eq (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    (gmaOne E).entry i j = if h : i = j then h ▸ E.diagUnit i else 0 := rfl

private theorem kerSubmodule_mem_eq {A : Type*} [Ring A] [Algebra R A]
    (T : Pseudorep R A) (x : A) :
    x ∈ T.kerSubmodule ↔ ∀ y : A, T.trace (x * y) = 0 := Iff.rfl

end UnfoldHelpers

section GmaAlgebraAndPseudorep

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Entrywise extensionality criterion for formal GMA elements `GmaElem E`. -/
theorem GmaElem.entry_ext {E : GenMatrixAlgebra R r M} {x y : GmaElem E}
    (h : ∀ i j : Fin r, x.entry i j = y.entry i j) : x = y :=
  GmaElem.ext (funext fun i => funext fun j => h i j)

/-- Zero element of a generalized matrix algebra, with `0` in every corner `M i j`. -/
scoped instance instZeroGmaElem (E : GenMatrixAlgebra R r M) : Zero (GmaElem E) where
  zero := ⟨fun _ _ => 0⟩

/-- Entrywise addition on `GmaElem E`. -/
scoped instance instAddGmaElem (E : GenMatrixAlgebra R r M) : Add (GmaElem E) where
  add x y := ⟨fun i j => x.entry i j + y.entry i j⟩

/-- Entrywise negation on `GmaElem E`. -/
scoped instance instNegGmaElem (E : GenMatrixAlgebra R r M) : Neg (GmaElem E) where
  neg x := ⟨fun i j => -x.entry i j⟩

/-- Entrywise subtraction on `GmaElem E`. -/
scoped instance instSubGmaElem (E : GenMatrixAlgebra R r M) : Sub (GmaElem E) where
  sub x y := ⟨fun i j => x.entry i j - y.entry i j⟩

/-- Entrywise scalar multiplication by `R` on `GmaElem E`. -/
scoped instance instSMulGmaElem (E : GenMatrixAlgebra R r M) : SMul R (GmaElem E) where
  smul c x := ⟨fun i j => c • x.entry i j⟩

/-- Natural-number entrywise scalar action on `GmaElem E`. -/
scoped instance instSMulNatGmaElem (E : GenMatrixAlgebra R r M) : SMul ℕ (GmaElem E) where
  smul n x := ⟨fun i j => n • x.entry i j⟩

/-- Integer entrywise scalar action on `GmaElem E`. -/
scoped instance instSMulIntGmaElem (E : GenMatrixAlgebra R r M) : SMul ℤ (GmaElem E) where
  smul z x := ⟨fun i j => z • x.entry i j⟩

/-- Corner entry of `0 : GmaElem E`. -/
@[scoped simp]
theorem GmaElem.zero_entry (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    (0 : GmaElem E).entry i j = 0 := rfl

/-- Corner entry of `x + y` in `GmaElem E`. -/
@[scoped simp]
theorem GmaElem.add_entry {E : GenMatrixAlgebra R r M} (x y : GmaElem E) (i j : Fin r) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl

/-- Corner entry of `-x` in `GmaElem E`. -/
@[scoped simp]
theorem GmaElem.neg_entry {E : GenMatrixAlgebra R r M} (x : GmaElem E) (i j : Fin r) :
    (-x).entry i j = -x.entry i j := rfl

/-- Corner entry of `x - y` in `GmaElem E`. -/
@[scoped simp]
theorem GmaElem.sub_entry {E : GenMatrixAlgebra R r M} (x y : GmaElem E) (i j : Fin r) :
    (x - y).entry i j = x.entry i j - y.entry i j := rfl

/-- Corner entry of `c • x` in `GmaElem E`. -/
@[scoped simp]
theorem GmaElem.smul_entry {E : GenMatrixAlgebra R r M} (c : R) (x : GmaElem E) (i j : Fin r) :
    (c • x).entry i j = c • x.entry i j := rfl

/-- Additive commutative group structure on `GmaElem E` defined entrywise on corners `M i j`. -/
scoped instance instAddCommGroupGmaElem (E : GenMatrixAlgebra R r M) :
    AddCommGroup (GmaElem E) where
  add := (· + ·)
  add_assoc x y z :=
    GmaElem.entry_ext fun i j => add_assoc (x.entry i j) (y.entry i j) (z.entry i j)
  zero := 0
  zero_add x := GmaElem.entry_ext fun i j => zero_add (x.entry i j)
  add_zero x := GmaElem.entry_ext fun i j => add_zero (x.entry i j)
  nsmul n x := n • x
  nsmul_zero x := GmaElem.entry_ext fun i j => zero_smul ℕ (x.entry i j)
  nsmul_succ n x := GmaElem.entry_ext fun i j => succ_nsmul (x.entry i j) n
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := GmaElem.entry_ext fun i j => sub_eq_add_neg (x.entry i j) (y.entry i j)
  zsmul z x := z • x
  zsmul_zero' x := GmaElem.entry_ext fun i j => zero_smul ℤ (x.entry i j)
  zsmul_succ' n x := GmaElem.entry_ext fun i j => SubNegMonoid.zsmul_succ' n (x.entry i j)
  zsmul_neg' n x := GmaElem.entry_ext fun i j => SubNegMonoid.zsmul_neg' n (x.entry i j)
  neg_add_cancel x := GmaElem.entry_ext fun i j => neg_add_cancel (x.entry i j)
  add_comm x y := GmaElem.entry_ext fun i j => add_comm (x.entry i j) (y.entry i j)

/-- Corner entry of a finite sum in `GmaElem E`. -/
@[scoped simp]
theorem GmaElem.sum_entry {E : GenMatrixAlgebra R r M} {ι : Type*} (s : Finset ι)
    (f : ι → GmaElem E) (i j : Fin r) :
    (∑ a ∈ s, f a).entry i j = ∑ a ∈ s, (f a).entry i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, GmaElem.add_entry, ih, Finset.sum_insert ha]

/-- Diagonal entry of the GMA identity element `gmaOne E`. -/
@[scoped simp]
theorem gmaOne_entry_same (E : GenMatrixAlgebra R r M) (i : Fin r) :
    (gmaOne E).entry i i = E.diagUnit i := by
  rw [gmaOne_entry_eq]
  simp only [↓reduceDIte]

/-- Off-diagonal entry of the GMA identity element `gmaOne E`. -/
theorem gmaOne_entry_ne (E : GenMatrixAlgebra R r M) {i j : Fin r} (hne : i ≠ j) :
    (gmaOne E).entry i j = 0 := by
  rw [gmaOne_entry_eq]
  simp only [hne, ↓reduceDIte]

/-- Left action of the diagonal unit `E.diagUnit i` on corner `M i j` is the identity. -/
@[scoped simp]
theorem GenMatrixAlgebra.mul_diagUnit_left (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (x : M i j) : E.mulMap i i j (E.diagUnit i) x = x := by
  rw [diagUnit_eq, E.mul_diag_left i j 1 x, one_smul]

/-- Right action of the diagonal unit `E.diagUnit j` on corner `M i j` is the identity. -/
@[scoped simp]
theorem GenMatrixAlgebra.mul_diagUnit_right (E : GenMatrixAlgebra R r M) (i j : Fin r)
    (x : M i j) : E.mulMap i j j x (E.diagUnit j) = x := by
  rw [diagUnit_eq, E.mul_diag_right i j x 1, one_smul]

/-- Associativity of formal matrix multiplication `gmaMul E` on `GmaElem E`
(Bellaiche--Chenevier, Definition 1.3.1). -/
theorem gmaMul_assoc (E : GenMatrixAlgebra R r M) (x y z : GmaElem E) :
    gmaMul E (gmaMul E x y) z = gmaMul E x (gmaMul E y z) := by
  ext i l
  rw [gmaMul_entry_eq, gmaMul_entry_eq]
  simp_rw [gmaMul_entry_eq, map_sum, LinearMap.sum_apply, E.mulMap_assoc]
  exact Finset.sum_comm

/-- Left identity law `gmaMul E (gmaOne E) x = x` on `GmaElem E`. -/
@[scoped simp]
theorem gmaOne_mul (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E (gmaOne E) x = x := by
  ext i k
  rw [gmaMul_entry_eq, Finset.sum_eq_single i]
  · rw [gmaOne_entry_same, E.mul_diagUnit_left]
  · intro j _ hji
    rw [gmaOne_entry_ne E hji.symm, map_zero, LinearMap.zero_apply]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Right identity law `gmaMul E x (gmaOne E) = x` on `GmaElem E`. -/
@[scoped simp]
theorem gmaMul_one (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E x (gmaOne E) = x := by
  ext i k
  rw [gmaMul_entry_eq, Finset.sum_eq_single k]
  · rw [gmaOne_entry_same, E.mul_diagUnit_right]
  · intro j _ hjk
    rw [gmaOne_entry_ne E hjk, map_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Left distributivity of `gmaMul E` over entrywise addition. -/
theorem gmaMul_add (E : GenMatrixAlgebra R r M) (x y z : GmaElem E) :
    gmaMul E x (y + z) = gmaMul E x y + gmaMul E x z := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.add_entry, gmaMul_entry_eq, gmaMul_entry_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => map_add (E.mulMap i j k (x.entry i j)) _ _

/-- Right distributivity of `gmaMul E` over entrywise addition. -/
theorem add_gmaMul (E : GenMatrixAlgebra R r M) (x y z : GmaElem E) :
    gmaMul E (x + y) z = gmaMul E x z + gmaMul E y z := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.add_entry, gmaMul_entry_eq, gmaMul_entry_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GmaElem.add_entry, map_add, LinearMap.add_apply]

/-- Left annihilation `gmaMul E 0 x = 0`. -/
@[scoped simp]
theorem gmaZero_mul (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E 0 x = 0 := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.zero_entry]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [GmaElem.zero_entry, map_zero, LinearMap.zero_apply]

/-- Right annihilation `gmaMul E x 0 = 0`. -/
@[scoped simp]
theorem gmaMul_zero (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaMul E x 0 = 0 := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.zero_entry]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [GmaElem.zero_entry, map_zero]

/-- Left $R$-linearity of `gmaMul E`. -/
theorem smul_gmaMul (E : GenMatrixAlgebra R r M) (c : R) (x y : GmaElem E) :
    gmaMul E (c • x) y = c • gmaMul E x y := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.smul_entry, gmaMul_entry_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GmaElem.smul_entry, map_smul, LinearMap.smul_apply]

/-- Right $R$-linearity of `gmaMul E`. -/
theorem gmaMul_smul (E : GenMatrixAlgebra R r M) (c : R) (x y : GmaElem E) :
    gmaMul E x (c • y) = c • gmaMul E x y := by
  ext i k
  rw [gmaMul_entry_eq, GmaElem.smul_entry, gmaMul_entry_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GmaElem.smul_entry, map_smul]

/-- Multiplicative identity instance `1 = gmaOne E` on `GmaElem E`. -/
scoped instance instOneGmaElem (E : GenMatrixAlgebra R r M) : One (GmaElem E) where
  one := gmaOne E

/-- Multiplication instance `x * y = gmaMul E x y` on `GmaElem E`. -/
scoped instance instMulGmaElem (E : GenMatrixAlgebra R r M) : Mul (GmaElem E) where
  mul := gmaMul E

/-- Corner entry formula for GMA multiplication `(x * y).entry i k`. -/
@[scoped simp]
theorem GmaElem.mul_entry {E : GenMatrixAlgebra R r M} (x y : GmaElem E) (i k : Fin r) :
    (x * y).entry i k = ∑ j : Fin r, E.mulMap i j k (x.entry i j) (y.entry j k) := rfl

/-- Associative unital ring structure on `GmaElem E` extending `instAddCommGroupGmaElem E`. -/
scoped instance instRingGmaElem (E : GenMatrixAlgebra R r M) : Ring (GmaElem E) where
  toAddCommGroup := instAddCommGroupGmaElem E
  one := 1
  mul := (· * ·)
  mul_assoc := gmaMul_assoc E
  one_mul := gmaOne_mul E
  mul_one := gmaMul_one E
  left_distrib := gmaMul_add E
  right_distrib := add_gmaMul E
  zero_mul := gmaZero_mul E
  mul_zero := gmaMul_zero E
  natCast n := (n : R) • (1 : GmaElem E)
  natCast_zero := GmaElem.entry_ext fun i j => by
    simp only [Nat.cast_zero, GmaElem.smul_entry, zero_smul, GmaElem.zero_entry]
  natCast_succ n := GmaElem.entry_ext fun i j => by
    simp only [Nat.cast_add, Nat.cast_one, GmaElem.smul_entry, add_smul, one_smul,
      GmaElem.add_entry]
  intCast z := (z : R) • (1 : GmaElem E)
  intCast_ofNat n := by
    change ((Int.ofNat n : ℤ) : R) • (1 : GmaElem E) = (n : R) • (1 : GmaElem E)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  intCast_negSucc n := GmaElem.entry_ext fun i j => by
    change ((Int.negSucc n : ℤ) : R) • (1 : GmaElem E).entry i j =
      -(((n + 1 : ℕ) : R) • (1 : GmaElem E).entry i j)
    rw [Int.cast_negSucc, neg_smul]

/-- Central scalar ring homomorphism `R →+* GmaElem E` sending `c ↦ c • gmaOne E`. -/
@[expose]
def gmaScalarRingHom (E : GenMatrixAlgebra R r M) : R →+* GmaElem E where
  toFun c := c • (1 : GmaElem E)
  map_one' := GmaElem.entry_ext fun i j => one_smul R ((1 : GmaElem E).entry i j)
  map_mul' a b := by
    change (a * b) • gmaOne E = gmaMul E (a • gmaOne E) (b • gmaOne E)
    rw [smul_gmaMul, gmaMul_smul, gmaOne_mul]
    exact GmaElem.entry_ext fun i j => mul_smul a b ((gmaOne E).entry i j)
  map_zero' := GmaElem.entry_ext fun i j => zero_smul R ((1 : GmaElem E).entry i j)
  map_add' a b := GmaElem.entry_ext fun i j => add_smul a b ((1 : GmaElem E).entry i j)

/-- Associative unital $R$-algebra structure on `GmaElem E` with central scalar embedding
`gmaScalarRingHom E` (Bellaiche--Chenevier, Definition 1.3.1). -/
scoped instance instAlgebraGmaElem (E : GenMatrixAlgebra R r M) : Algebra R (GmaElem E) where
  smul := (· • ·)
  algebraMap := gmaScalarRingHom E
  commutes' c x := by
    change gmaMul E (c • gmaOne E) x = gmaMul E x (c • gmaOne E)
    rw [smul_gmaMul, gmaOne_mul, gmaMul_smul, gmaMul_one]
  smul_def' c x := by
    change c • x = gmaMul E (c • gmaOne E) x
    rw [smul_gmaMul, gmaOne_mul]

/-- Explicit action of `algebraMap R (GmaElem E)` as `c • gmaOne E`. -/
@[scoped simp]
theorem gmaAlgebraMap_apply (E : GenMatrixAlgebra R r M) (c : R) :
    algebraMap R (GmaElem E) c = c • gmaOne E := rfl

/-- Diagonal entry of `algebraMap R (GmaElem E) c` equals `(E.diagEquiv i).symm c`. -/
@[scoped simp]
theorem gmaAlgebraMap_entry_same (E : GenMatrixAlgebra R r M) (c : R) (i : Fin r) :
    (algebraMap R (GmaElem E) c).entry i i = (E.diagEquiv i).symm c := by
  rw [gmaAlgebraMap_apply, GmaElem.smul_entry, gmaOne_entry_same, diagUnit_eq, ← map_smul,
    smul_eq_mul, mul_one]

/-- Off-diagonal entry of `algebraMap R (GmaElem E) c` vanishes. -/
theorem gmaAlgebraMap_entry_ne (E : GenMatrixAlgebra R r M) (c : R) {i j : Fin r} (hne : i ≠ j) :
    (algebraMap R (GmaElem E) c).entry i j = 0 := by
  rw [gmaAlgebraMap_apply, GmaElem.smul_entry, gmaOne_entry_ne E hne, smul_zero]

/-- Bundled multiplicative monoid homomorphism `G →* GmaElem E` attached to a `GmaRepHom`. -/
@[expose]
def GmaRepHom.toMonoidHom {E : GenMatrixAlgebra R r M} {G : Type*} [Group G]
    (ρ : GmaRepHom E G) : G →* GmaElem E where
  toFun := ρ.rho
  map_one' := ρ.rho_one
  map_mul' := ρ.rho_mul

/-- $R$-linear trace functional $\mathcal{T} : E \toₗ[R] R$ on `GmaElem E`. -/
@[expose]
def gmaTraceLinearMap (E : GenMatrixAlgebra R r M) : GmaElem E →ₗ[R] R where
  toFun := gmaTrace E
  map_add' x y := by
    rw [gmaTrace_eq, gmaTrace_eq, gmaTrace_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add (E.diagEquiv i) (x.entry i i) (y.entry i i)
  map_smul' c x := by
    rw [gmaTrace_eq, gmaTrace_eq, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GmaElem.smul_entry, map_smul, smul_eq_mul]

/-- Evaluation of `gmaTraceLinearMap E` agrees with `gmaTrace E`. -/
@[scoped simp]
theorem gmaTraceLinearMap_apply (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    gmaTraceLinearMap E x = gmaTrace E x := rfl

/-- Trace of the identity element `gmaOne E` equals the formal rank `(r : R)`. -/
@[scoped simp]
theorem gmaTrace_one (E : GenMatrixAlgebra R r M) :
    gmaTrace E (gmaOne E) = (r : R) := by
  rw [gmaTrace_eq]
  have hterm : ∀ i : Fin r, E.diagEquiv i ((gmaOne E).entry i i) = 1 := fun i => by
    rw [gmaOne_entry_same, E.diagEquiv_diagUnit]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Central trace symmetry $\mathcal{T}(xy) = \mathcal{T}(yx)$ on `GmaElem E`, proved from
corner trace symmetry `E.trace_symm` and `Finset.sum_comm` (Bellaiche--Chenevier, Section 1.3.1). -/
theorem gmaTrace_mul_comm (E : GenMatrixAlgebra R r M) (x y : GmaElem E) :
    gmaTrace E (gmaMul E x y) = gmaTrace E (gmaMul E y x) := by
  rw [gmaTrace_eq, gmaTrace_eq]
  simp_rw [gmaMul_entry_eq, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact E.trace_symm j i (x.entry j i) (y.entry i j)

/-- Canonical formal-dimension-$r$ central trace pseudorepresentation on `GmaElem E`
(Bellaiche--Chenevier, Proposition 1.3.2). -/
@[expose]
def gmaPseudorep (E : GenMatrixAlgebra R r M) : Pseudorep R (GmaElem E) where
  trace := gmaTraceLinearMap E
  dim := r
  trace_one := gmaTrace_one E
  trace_mul_comm := gmaTrace_mul_comm E

/-- Underlying trace functional of `gmaPseudorep E` is `gmaTrace E`. -/
@[scoped simp]
theorem gmaPseudorep_trace_apply (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    (gmaPseudorep E).trace x = gmaTrace E x := rfl

/-- Formal dimension of `gmaPseudorep E` is `r`. -/
@[scoped simp]
theorem gmaPseudorep_dim (E : GenMatrixAlgebra R r M) : (gmaPseudorep E).dim = r := rfl

end GmaAlgebraAndPseudorep

section PeirceIdempotentsAndCorners

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Canonical $i$-th diagonal Peirce idempotent $e_i \in E$ having `E.diagUnit i` at $(i, i)$
and `0` in all other corners (Bellaiche--Chenevier, Definition 1.3.1). -/
@[expose]
def peirceIdem (E : GenMatrixAlgebra R r M) (i : Fin r) : GmaElem E where
  entry a b :=
    if h : a = i ∧ b = i then cast (congrArg₂ M h.1.symm h.2.symm) (E.diagUnit i) else 0

/-- Diagonal `(i, i)` entry of `peirceIdem E i` is `E.diagUnit i`. -/
@[scoped simp]
theorem peirceIdem_entry_same (E : GenMatrixAlgebra R r M) (i : Fin r) :
    (peirceIdem E i).entry i i = E.diagUnit i := by
  dsimp only [peirceIdem]
  simp only [and_self, ↓reduceDIte]
  rfl

/-- Entry `(a, b)` of `peirceIdem E i` vanishes whenever `¬(a = i ∧ b = i)`. -/
theorem peirceIdem_entry_of_ne (E : GenMatrixAlgebra R r M) (i a b : Fin r)
    (h : ¬(a = i ∧ b = i)) : (peirceIdem E i).entry a b = 0 := by
  dsimp only [peirceIdem]
  simp only [h, ↓reduceDIte]

/-- Left multiplication by `peirceIdem E i` preserves row `i`. -/
@[scoped simp]
theorem peirceIdem_mul_entry_same (E : GenMatrixAlgebra R r M) (i b : Fin r) (x : GmaElem E) :
    (gmaMul E (peirceIdem E i) x).entry i b = x.entry i b := by
  rw [gmaMul_entry_eq, Finset.sum_eq_single i]
  · rw [peirceIdem_entry_same, E.mul_diagUnit_left]
  · intro j _ hji
    rw [peirceIdem_entry_of_ne E i i j (fun h => hji h.2), map_zero, LinearMap.zero_apply]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Left multiplication by `peirceIdem E i` annihilates every row `a ≠ i`. -/
theorem peirceIdem_mul_entry_of_ne (E : GenMatrixAlgebra R r M) {i a : Fin r} (ha : a ≠ i)
    (b : Fin r) (x : GmaElem E) : (gmaMul E (peirceIdem E i) x).entry a b = 0 := by
  rw [gmaMul_entry_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [peirceIdem_entry_of_ne E i a j (fun h => ha h.1), map_zero, LinearMap.zero_apply]

/-- Right multiplication by `peirceIdem E j` preserves column `j`. -/
@[scoped simp]
theorem mul_peirceIdem_entry_same (E : GenMatrixAlgebra R r M) (j a : Fin r) (x : GmaElem E) :
    (gmaMul E x (peirceIdem E j)).entry a j = x.entry a j := by
  rw [gmaMul_entry_eq, Finset.sum_eq_single j]
  · rw [peirceIdem_entry_same, E.mul_diagUnit_right]
  · intro k _ hkj
    rw [peirceIdem_entry_of_ne E j k j (fun h => hkj h.1), map_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Right multiplication by `peirceIdem E j` annihilates every column `b ≠ j`. -/
theorem mul_peirceIdem_entry_of_ne (E : GenMatrixAlgebra R r M) (j a : Fin r) {b : Fin r}
    (hb : b ≠ j) (x : GmaElem E) : (gmaMul E x (peirceIdem E j)).entry a b = 0 := by
  rw [gmaMul_entry_eq]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [peirceIdem_entry_of_ne E j k b (fun h => hb h.2), map_zero]

/-- Mutual orthogonality $e_i e_j = 0$ for distinct Peirce idempotents $i \ne j$. -/
theorem peirceIdem_mul_orthogonal (E : GenMatrixAlgebra R r M) {i j : Fin r} (hne : i ≠ j) :
    gmaMul E (peirceIdem E i) (peirceIdem E j) = 0 := by
  ext a b
  rw [GmaElem.zero_entry]
  by_cases ha : a = i
  · subst ha
    rw [peirceIdem_mul_entry_same]
    exact peirceIdem_entry_of_ne E j a b (fun h => hne h.1)
  · exact peirceIdem_mul_entry_of_ne E ha b (peirceIdem E j)

/-- Idempotency $e_i^2 = e_i$ of each diagonal Peirce element `peirceIdem E i`. -/
@[scoped simp]
theorem peirceIdem_idem (E : GenMatrixAlgebra R r M) (i : Fin r) :
    gmaMul E (peirceIdem E i) (peirceIdem E i) = peirceIdem E i := by
  ext a b
  by_cases ha : a = i
  · subst ha
    exact peirceIdem_mul_entry_same E a b (peirceIdem E a)
  · rw [peirceIdem_mul_entry_of_ne E ha b, peirceIdem_entry_of_ne E i a b (fun h => ha h.1)]

/-- Completeness $\sum_{i=1}^r e_i = 1_E$ of the diagonal Peirce idempotents. -/
theorem sum_peirceIdem (E : GenMatrixAlgebra R r M) :
    (∑ i : Fin r, peirceIdem E i) = gmaOne E := by
  ext a b
  rw [GmaElem.sum_entry, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      rw [peirceIdem_entry_same, gmaOne_entry_same]
    · rw [peirceIdem_entry_of_ne E a a b (fun h => hab h.2.symm), gmaOne_entry_ne E hab]
  · intro i _ hia
    exact peirceIdem_entry_of_ne E i a b (fun h => hia h.1.symm)
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Each Peirce idempotent $e_i$ has GMA trace $\mathcal{T}(e_i) = 1$. -/
@[scoped simp]
theorem gmaTrace_peirceIdem (E : GenMatrixAlgebra R r M) (i : Fin r) :
    gmaTrace E (peirceIdem E i) = 1 := by
  rw [gmaTrace_eq, Finset.sum_eq_single i]
  · rw [peirceIdem_entry_same, E.diagEquiv_diagUnit]
  · intro j _ hji
    rw [peirceIdem_entry_of_ne E i j j (fun h => hji h.1), map_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Over a nontrivial ring `R`, every Peirce idempotent `peirceIdem E i` is nonzero, and distinct
indices yield distinct Peirce idempotents. -/
theorem peirceIdem_ne_zero_and_injective [Nontrivial R] (E : GenMatrixAlgebra R r M) :
    (∀ i : Fin r, peirceIdem E i ≠ 0) ∧ Function.Injective (peirceIdem E) := by
  refine ⟨fun i h0 => ?_, fun i j hij => ?_⟩
  · have htr : gmaTraceLinearMap E (peirceIdem E i) = 0 := by
      rw [h0, map_zero]
    rw [gmaTraceLinearMap_apply, gmaTrace_peirceIdem] at htr
    exact one_ne_zero htr
  · by_contra hne
    have hmul : gmaMul E (peirceIdem E i) (peirceIdem E j) = peirceIdem E i := by
      rw [← hij, peirceIdem_idem]
    rw [peirceIdem_mul_orthogonal E hne] at hmul
    have htr : gmaTraceLinearMap E (peirceIdem E i) = 0 := by
      rw [← hmul, map_zero]
    rw [gmaTraceLinearMap_apply, gmaTrace_peirceIdem] at htr
    exact one_ne_zero htr

/-- $R$-linear embedding $\iota_{ij} : M_{ij} \toₗ[R] E$ placing `m : M i j` in corner `(i, j)`
and `0` elsewhere. -/
@[expose]
def cornerEmbed (E : GenMatrixAlgebra R r M) (i j : Fin r) : M i j →ₗ[R] GmaElem E where
  toFun m :=
    ⟨fun a b => if h : a = i ∧ b = j then cast (congrArg₂ M h.1.symm h.2.symm) m else 0⟩
  map_add' m₁ m₂ := GmaElem.entry_ext fun a b => by
    dsimp only [GmaElem.add_entry]
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte, add_zero]
  map_smul' c m := GmaElem.entry_ext fun a b => by
    dsimp only [GmaElem.smul_entry, RingHom.id_apply]
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte, smul_zero]

/-- $R$-linear projection $\pi_{ij} : E \toₗ[R] M_{ij}$ extracting corner `(i, j)`. -/
@[expose]
def cornerProj (E : GenMatrixAlgebra R r M) (i j : Fin r) : GmaElem E →ₗ[R] M i j where
  toFun x := x.entry i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `cornerProj E i j` on `x` is `x.entry i j`. -/
@[scoped simp]
theorem cornerProj_apply (E : GenMatrixAlgebra R r M) (i j : Fin r) (x : GmaElem E) :
    cornerProj E i j x = x.entry i j := rfl

/-- Entry `(i, j)` of `cornerEmbed E i j m` recovers `m`. -/
@[scoped simp]
theorem cornerEmbed_entry_same (E : GenMatrixAlgebra R r M) (i j : Fin r) (m : M i j) :
    (cornerEmbed E i j m).entry i j = m := by
  dsimp only [cornerEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [and_self, ↓reduceDIte]
  rfl

/-- Entry `(a, b)` of `cornerEmbed E i j m` vanishes when `¬(a = i ∧ b = j)`. -/
theorem cornerEmbed_entry_of_ne (E : GenMatrixAlgebra R r M) (i j a b : Fin r) (m : M i j)
    (h : ¬(a = i ∧ b = j)) : (cornerEmbed E i j m).entry a b = 0 := by
  dsimp only [cornerEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [h, ↓reduceDIte]

/-- Operator-level left-inverse identity `cornerProj ∘ₗ cornerEmbed = id` on `M i j`. -/
@[scoped simp]
theorem cornerProj_comp_cornerEmbed (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    (cornerProj E i j).comp (cornerEmbed E i j) = LinearMap.id :=
  LinearMap.ext (cornerEmbed_entry_same E i j)

/-- Injectivity of the corner inclusion `cornerEmbed E i j`. -/
theorem cornerEmbed_injective (E : GenMatrixAlgebra R r M) (i j : Fin r) :
    Function.Injective (cornerEmbed E i j) := by
  intro m₁ m₂ h
  have h' := congrArg (fun z => z.entry i j) h
  simpa only [cornerEmbed_entry_same] using h'

/-- Diagonal embedding of `E.diagUnit i` coincides with `peirceIdem E i`. -/
@[scoped simp]
theorem cornerEmbed_diagUnit (E : GenMatrixAlgebra R r M) (i : Fin r) :
    cornerEmbed E i i (E.diagUnit i) = peirceIdem E i := rfl

/-- Exact Peirce sandwich identity $e_i x e_j = \iota_{ij}(x_{ij})$ recovering the `(i, j)`
corner inside `GmaElem E` (Bellaiche--Chenevier, Section 1.3.2). -/
theorem peirceSandwich_eq_cornerEmbed (E : GenMatrixAlgebra R r M) (i j : Fin r) (x : GmaElem E) :
    gmaMul E (gmaMul E (peirceIdem E i) x) (peirceIdem E j) = cornerEmbed E i j (x.entry i j) := by
  ext a b
  by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩
    rw [mul_peirceIdem_entry_same, peirceIdem_mul_entry_same, cornerEmbed_entry_same]
  · rw [cornerEmbed_entry_of_ne E i j a b (x.entry i j) h]
    by_cases hb : b = j
    · subst hb
      rw [mul_peirceIdem_entry_same, peirceIdem_mul_entry_of_ne E (fun hai => h ⟨hai, rfl⟩) b]
    · exact mul_peirceIdem_entry_of_ne E j a hb (gmaMul E (peirceIdem E i) x)

/-- Product of matching corner embeddings $\iota_{ij}(a) \cdot \iota_{jk}(b) =
\iota_{ik}(\varphi_{ijk}(a, b))$. -/
@[scoped simp]
theorem cornerEmbed_mul_same (E : GenMatrixAlgebra R r M) (i j k : Fin r) (a : M i j)
    (b : M j k) :
    gmaMul E (cornerEmbed E i j a) (cornerEmbed E j k b) =
      cornerEmbed E i k (E.mulMap i j k a b) := by
  ext u v
  rw [gmaMul_entry_eq, Finset.sum_eq_single j]
  · by_cases huv : u = i ∧ v = k
    · rcases huv with ⟨rfl, rfl⟩
      rw [cornerEmbed_entry_same, cornerEmbed_entry_same, cornerEmbed_entry_same]
    · rw [cornerEmbed_entry_of_ne E i k u v _ huv]
      by_cases hu : u = i
      · subst hu
        rw [cornerEmbed_entry_of_ne E j k j v b (fun h => huv ⟨rfl, h.2⟩), map_zero]
      · rw [cornerEmbed_entry_of_ne E i j u j a (fun h => hu h.1), map_zero, LinearMap.zero_apply]
  · intro w _ hwj
    rw [cornerEmbed_entry_of_ne E i j u w a (fun h => hwj h.2), map_zero, LinearMap.zero_apply]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Product of mismatched corner embeddings $\iota_{ij}(a) \cdot \iota_{j'k}(b) = 0$ for
$j \ne j'$. -/
theorem cornerEmbed_mul_of_ne (E : GenMatrixAlgebra R r M) (i j j' k : Fin r) (hne : j ≠ j')
    (a : M i j) (b : M j' k) :
    gmaMul E (cornerEmbed E i j a) (cornerEmbed E j' k b) = 0 := by
  ext u v
  rw [gmaMul_entry_eq, GmaElem.zero_entry]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : w = j
  · subst hw
    rw [cornerEmbed_entry_of_ne E j' k w v b (fun h => hne h.1), map_zero]
  · rw [cornerEmbed_entry_of_ne E i j u w a (fun h => hw h.2), map_zero, LinearMap.zero_apply]

/-- Direct-sum Peirce decomposition $x = \sum_{i,j} \iota_{ij}(x_{ij})$ of every GMA element. -/
theorem sum_cornerEmbed_entry (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    (∑ i : Fin r, ∑ j : Fin r, cornerEmbed E i j (x.entry i j)) = x := by
  ext a b
  rw [GmaElem.sum_entry, Finset.sum_eq_single a]
  · rw [GmaElem.sum_entry, Finset.sum_eq_single b]
    · exact cornerEmbed_entry_same E a b (x.entry a b)
    · intro j _ hjb
      exact cornerEmbed_entry_of_ne E a j a b (x.entry a j) (fun h => hjb h.2.symm)
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia
    rw [GmaElem.sum_entry]
    exact Finset.sum_eq_zero fun j _ =>
      cornerEmbed_entry_of_ne E i j a b (x.entry i j) (fun h => hia h.1.symm)
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- An element `x : GmaElem E` commutes with all Peirce idempotents if and only if all of its
off-diagonal corner entries vanish (Bellaiche--Chenevier, Section 1.3.2). -/
theorem commutes_peirceIdem_iff_offDiag_eq_zero (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    (∀ i : Fin r, gmaMul E (peirceIdem E i) x = gmaMul E x (peirceIdem E i)) ↔
      ∀ i j : Fin r, i ≠ j → x.entry i j = 0 := by
  constructor
  · intro hcomm i j hij
    have h := congrArg (fun z => z.entry i j) (hcomm i)
    rw [peirceIdem_mul_entry_same, mul_peirceIdem_entry_of_ne E i i hij.symm] at h
    exact h
  · intro hoff i
    ext a b
    by_cases ha : a = i
    · subst ha
      rw [peirceIdem_mul_entry_same]
      by_cases hb : b = a
      · subst hb
        rw [mul_peirceIdem_entry_same]
      · rw [mul_peirceIdem_entry_of_ne E a a hb, hoff a b (Ne.symm hb)]
    · rw [peirceIdem_mul_entry_of_ne E ha b]
      by_cases hb : b = i
      · subst hb
        rw [mul_peirceIdem_entry_same, hoff a b ha]
      · rw [mul_peirceIdem_entry_of_ne E i a hb]

/-- Sharpness of Peirce centralizer: any nonzero off-diagonal corner element $\iota_{ij}(m)$
($i \ne j$, $m \ne 0$) fails to commute with `peirceIdem E i`. -/
theorem cornerEmbed_not_commute_peirceIdem (E : GenMatrixAlgebra R r M) {i j : Fin r}
    (hne : i ≠ j) {m : M i j} (hm : m ≠ 0) :
    gmaMul E (peirceIdem E i) (cornerEmbed E i j m) ≠
      gmaMul E (cornerEmbed E i j m) (peirceIdem E i) := by
  intro heq
  have h := congrArg (fun z => z.entry i j) heq
  rw [peirceIdem_mul_entry_same, cornerEmbed_entry_same,
    mul_peirceIdem_entry_of_ne E i i hne.symm] at h
  exact hm h

/-- Canonical $R$-algebra embedding $R^r \toₐ[R] E$ sending a diagonal tuple $d$ to
$\sum_{i=1}^r d_i e_i$ (Bellaiche--Chenevier, Definition 1.3.1). -/
@[expose]
def diagTupleAlgHom (E : GenMatrixAlgebra R r M) : (Fin r → R) →ₐ[R] GmaElem E where
  toFun d := ∑ i : Fin r, d i • peirceIdem E i
  map_one' := by
    simp_rw [Pi.one_apply, one_smul]
    exact sum_peirceIdem E
  map_mul' d₁ d₂ := by
    change (∑ i : Fin r, (d₁ i * d₂ i) • peirceIdem E i) =
      (∑ i : Fin r, d₁ i • peirceIdem E i) * (∑ j : Fin r, d₂ j • peirceIdem E j)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · change (d₁ i * d₂ i) • peirceIdem E i =
        gmaMul E (d₁ i • peirceIdem E i) (d₂ i • peirceIdem E i)
      rw [smul_gmaMul, gmaMul_smul, peirceIdem_idem, smul_smul]
    · intro j _ hji
      change gmaMul E (d₁ i • peirceIdem E i) (d₂ j • peirceIdem E j) = 0
      rw [smul_gmaMul, gmaMul_smul, peirceIdem_mul_orthogonal E hji.symm, smul_zero, smul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  map_zero' := by
    simp_rw [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  map_add' d₁ d₂ := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change (∑ i : Fin r, c • peirceIdem E i) = c • gmaOne E
    rw [← Finset.smul_sum, sum_peirceIdem]

/-- Diagonal entry of `diagTupleAlgHom E d` at `(i, i)` equals `(E.diagEquiv i).symm (d i)`. -/
@[scoped simp]
theorem diagTupleAlgHom_entry_same (E : GenMatrixAlgebra R r M) (d : Fin r → R) (i : Fin r) :
    (diagTupleAlgHom E d).entry i i = (E.diagEquiv i).symm (d i) := by
  change (∑ k : Fin r, d k • peirceIdem E k).entry i i = (E.diagEquiv i).symm (d i)
  rw [GmaElem.sum_entry, Finset.sum_eq_single i]
  · rw [GmaElem.smul_entry, peirceIdem_entry_same, diagUnit_eq, ← map_smul, smul_eq_mul, mul_one]
  · intro k _ hki
    rw [GmaElem.smul_entry, peirceIdem_entry_of_ne E k i i (fun h => hki h.1.symm), smul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Off-diagonal entry of `diagTupleAlgHom E d` vanishes. -/
theorem diagTupleAlgHom_entry_of_ne (E : GenMatrixAlgebra R r M) (d : Fin r → R) {i j : Fin r}
    (hne : i ≠ j) : (diagTupleAlgHom E d).entry i j = 0 := by
  change (∑ k : Fin r, d k • peirceIdem E k).entry i j = 0
  rw [GmaElem.sum_entry]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [GmaElem.smul_entry, peirceIdem_entry_of_ne E k i j (fun h => hne (h.1.trans h.2.symm)),
    smul_zero]

/-- Injectivity of the diagonal subalgebra embedding `diagTupleAlgHom E : (Fin r → R) →ₐ[R] E`. -/
theorem diagTupleAlgHom_injective (E : GenMatrixAlgebra R r M) :
    Function.Injective (diagTupleAlgHom E) := by
  intro d₁ d₂ hd
  ext i
  have hi := congrArg (fun x => E.diagEquiv i (x.entry i i)) hd
  rw [diagTupleAlgHom_entry_same, diagTupleAlgHom_entry_same, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at hi
  exact hi

/-- The image of `diagTupleAlgHom E` is precisely the centralizer of all Peirce idempotents. -/
theorem mem_range_diagTupleAlgHom_iff (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    x ∈ (diagTupleAlgHom E).range ↔
      ∀ i : Fin r, gmaMul E (peirceIdem E i) x = gmaMul E x (peirceIdem E i) := by
  rw [AlgHom.mem_range, commutes_peirceIdem_iff_offDiag_eq_zero]
  constructor
  · rintro ⟨d, rfl⟩ i j hij
    exact diagTupleAlgHom_entry_of_ne E d hij
  · intro hoff
    refine ⟨fun i => E.diagEquiv i (x.entry i i), GmaElem.entry_ext fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [diagTupleAlgHom_entry_same, LinearEquiv.symm_apply_apply]
    · rw [diagTupleAlgHom_entry_of_ne E _ hij, hoff i j hij]

/-- Block-partition idempotent $e_{P, s} = \sum_{P(i) = s} e_i$ attached to a partition
$P : \mathrm{Fin}\,r \to S$ and block label $s \in S$. -/
@[expose]
def blockIdem (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S] (P : Fin r → S)
    (s : S) : GmaElem E :=
  ∑ i ∈ Finset.univ.filter (fun i => P i = s), peirceIdem E i

/-- Idempotency $e_{P, s}^2 = e_{P, s}$ of a block-partition idempotent. -/
@[scoped simp]
theorem blockIdem_idem (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S] (P : Fin r → S)
    (s : S) : gmaMul E (blockIdem E P s) (blockIdem E P s) = blockIdem E P s := by
  change (∑ i ∈ Finset.univ.filter (fun i => P i = s), peirceIdem E i) *
      (∑ j ∈ Finset.univ.filter (fun j => P j = s), peirceIdem E j) =
    ∑ i ∈ Finset.univ.filter (fun i => P i = s), peirceIdem E i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact peirceIdem_idem E i
  · intro j _ hji
    exact peirceIdem_mul_orthogonal E hji.symm
  · intro hni
    exact False.elim (hni hi)

/-- Mutual orthogonality $e_{P, s_1} e_{P, s_2} = 0$ of distinct block-partition idempotents. -/
theorem blockIdem_mul_orthogonal (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S]
    (P : Fin r → S) {s₁ s₂ : S} (hs : s₁ ≠ s₂) :
    gmaMul E (blockIdem E P s₁) (blockIdem E P s₂) = 0 := by
  change (∑ i ∈ Finset.univ.filter (fun i => P i = s₁), peirceIdem E i) *
      (∑ j ∈ Finset.univ.filter (fun j => P j = s₂), peirceIdem E j) = 0
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine peirceIdem_mul_orthogonal E fun hij => ?_
  subst hij
  rw [Finset.mem_filter] at hi hj
  exact hs (hi.2.symm.trans hj.2)

/-- Trace of `blockIdem E P s` equals the cardinality of the fiber $P^{-1}(s)$ cast to $R$. -/
theorem gmaTrace_blockIdem (E : GenMatrixAlgebra R r M) {S : Type*} [DecidableEq S]
    (P : Fin r → S) (s : S) :
    gmaTrace E (blockIdem E P s) = ((Finset.univ.filter (fun i => P i = s)).card : R) := by
  change gmaTraceLinearMap E (∑ i ∈ Finset.univ.filter (fun i => P i = s), peirceIdem E i) = _
  rw [map_sum]
  simp_rw [gmaTraceLinearMap_apply, gmaTrace_peirceIdem]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Trace of a diagonal corner embedding $\mathcal{T}(\iota_{ii}(m)) = \delta_i(m)$. -/
@[scoped simp]
theorem gmaTrace_cornerEmbed_diag (E : GenMatrixAlgebra R r M) (i : Fin r) (m : M i i) :
    gmaTrace E (cornerEmbed E i i m) = E.diagEquiv i m := by
  rw [gmaTrace_eq, Finset.sum_eq_single i]
  · rw [cornerEmbed_entry_same]
  · intro a _ hai
    rw [cornerEmbed_entry_of_ne E i i a a m (fun h => hai h.1), map_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Trace of an off-diagonal corner embedding $\mathcal{T}(\iota_{ij}(m)) = 0$ for $i \ne j$. -/
theorem gmaTrace_cornerEmbed_offDiag (E : GenMatrixAlgebra R r M) {i j : Fin r} (hne : i ≠ j)
    (m : M i j) : gmaTrace E (cornerEmbed E i j m) = 0 := by
  rw [gmaTrace_eq]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [cornerEmbed_entry_of_ne E i j a a m (fun h => hne (h.1.symm.trans h.2)), map_zero]

/-- Trace pairing against an arbitrary corner element:
$\mathcal{T}(x \cdot \iota_{ji}(m)) = \delta_i(\varphi_{iji}(x_{ij}, m))$. -/
theorem gmaTrace_mul_cornerEmbed (E : GenMatrixAlgebra R r M) (x : GmaElem E) (j i : Fin r)
    (m : M j i) :
    gmaTrace E (gmaMul E x (cornerEmbed E j i m)) =
      E.diagEquiv i (E.mulMap i j i (x.entry i j) m) := by
  rw [gmaTrace_eq, Finset.sum_eq_single i]
  · congr 1
    rw [gmaMul_entry_eq, Finset.sum_eq_single j]
    · rw [cornerEmbed_entry_same]
    · intro k _ hkj
      rw [cornerEmbed_entry_of_ne E j i k i m (fun h => hkj h.1), map_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · intro a _ hai
    have hzero : (gmaMul E x (cornerEmbed E j i m)).entry a a = 0 := by
      rw [gmaMul_entry_eq]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [cornerEmbed_entry_of_ne E j i k a m (fun h => hai h.2), map_zero]
    rw [hzero, map_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Exact corner characterization of the GMA trace kernel $\ker \mathcal{T}$:
$x \in \ker \mathcal{T}$ if and only if every corner pairing
$\delta_i(\varphi_{iji}(x_{ij}, m))$ vanishes (Bellaiche--Chenevier, Proposition 1.3.5). -/
theorem mem_gmaPseudorep_kerSubmodule_iff (E : GenMatrixAlgebra R r M) (x : GmaElem E) :
    x ∈ (gmaPseudorep E).kerSubmodule ↔
      ∀ (i j : Fin r) (m : M j i), E.diagEquiv i (E.mulMap i j i (x.entry i j) m) = 0 := by
  rw [kerSubmodule_mem_eq]
  constructor
  · intro hx i j m
    rw [← gmaTrace_mul_cornerEmbed E x j i m]
    exact hx (cornerEmbed E j i m)
  · intro h y
    change gmaTraceLinearMap E (x * y) = 0
    rw [← sum_cornerEmbed_entry E y, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [gmaTraceLinearMap_apply]
    change gmaTrace E (gmaMul E x (cornerEmbed E j i (y.entry j i))) = 0
    rw [gmaTrace_mul_cornerEmbed]
    exact h i j (y.entry j i)

/-- Every element of the GMA trace kernel $\ker \mathcal{T}$ has zero diagonal entries
$x_{ii} = 0$, unconditionally for any GMA $E$. -/
theorem kerSubmodule_entry_diag_eq_zero (E : GenMatrixAlgebra R r M) {x : GmaElem E}
    (hx : x ∈ (gmaPseudorep E).kerSubmodule) (i : Fin r) : x.entry i i = 0 := by
  have hdiag := (mem_gmaPseudorep_kerSubmodule_iff E x).mp hx i i (E.diagUnit i)
  rw [E.mul_diagUnit_right] at hdiag
  exact (E.diagEquiv i).map_eq_zero_iff.mp hdiag

end PeirceIdempotentsAndCorners

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
