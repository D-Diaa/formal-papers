/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.LodayCupProduct.BlockTensorPairing
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.GroupWithZero.Action.Hom
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Finite-Free Block-Representation Transfer and Cyclotomic Bézout Torsion Automorphisms

Textbook foundations for restriction and finite-free block-representation transfer on general
linear groups, the matrix-level Kronecker projection formula, and cyclotomic prime-to-$r$
Bézout torsion automorphisms (Loday 1976, Proposition 2.1.12 & Théorème 3.2.3; Bass–Tate
1973, *Lecture Notes in Math.* 342; Soulé 1979, *Invent. Math.* **55**, §2.3).

For a finite-free ring extension $R \to S$ of rank $d = [S : R]$ equipped with its left-regular
matrix representation $S \to+* M_d(R)$, we construct the restriction homomorphism
$\mathrm{res}_n : \mathrm{GL}_n(R) \to* \mathrm{GL}_n(S)$ and the block-representation transfer
$\mathrm{tr}_n : \mathrm{GL}_n(S) \to* \mathrm{GL}_{nd}(R)$, proving at the matrix-group level
the scalar-diagonal round-trip identity $\mathrm{tr}_n(\mathrm{res}_n(A)) = A \otimes_R I_d$,
trace and norm-determinant identities, tower composition, and the explicit
permutation-conjugate Kronecker projection formula
$\mathrm{tr}_{mn}(X \otimes_S \mathrm{res}_n(Y)) \sim \mathrm{tr}_m(X) \otimes_R Y$.
We also establish prime-power cyclotomic degree coprimality ($d \mid r - 1 \implies
\gcd(d, r^m) = 1$), the resulting Bézout automorphism on $r^m$-torsion abelian groups, and the
concrete quadratic ring transfer for $\mathbb{Z}[\sqrt{5}]$.

## Main definitions

* `FiniteFreeRingTransfer`, `FiniteFreeRingTransfer.comp`, `IsScalarDiagonalTransfer`,
  `matBlockTransfer`, `glRestriction`, `glBlockTransfer`, `projShufflePermEquiv`,
  `projShufflePermGL`: finite-free rank-$d$ regular matrix representations, tower composition,
  $\mathrm{GL}_n$ restriction, $\mathrm{GL}_{nd}$ block transfer, and the projection shuffle
  matrix.
* `eulerTotientPrimePow`, `bezoutInvCoeff`, `coprimeNsmulEquiv`: cyclotomic degree arithmetic
  and Bézout torsion automorphisms.
* `QuadExtRing`, `quadraticRingTransfer`, `fundUnitSqrt5`: concrete quadratic number-ring
  transfer model.

## Main results

* `glBlockTransfer_comp_res`, `det_glBlockTransfer_comp_res`, `trace_matBlockTransfer`,
  `glBlockTransfer_projection`: matrix-level round-trip identity $\mathrm{tr}(\mathrm{res}(A)) =
  A \otimes_R I_d$, norm-determinant power $(\det A)^d$, trace formula, and Kronecker projection.
* `dvd_totient_of_dvd_pred`, `coprime_prime_pow_of_dvd_pred`: cyclotomic degree divisibility
  and prime-power coprimality.
* `quadraticRingTransfer_scalar`, `quadratic_sqrt5_transfer_ground`: quadratic ring transfer
  scalar-diagonality and $\mathbb{Z}[\sqrt{5}]$ norm/trace verification.

## References

* J.-L. Loday, *K-théorie algébrique et représentations de groupes*, Ann. Sci. École Norm. Sup. (4)
  **9** (1976), no. 3, 309–377, Proposition 2.1.12 & Théorème 3.2.3.
* H. Bass and J. Tate, *The Milnor ring of a global field*, Algebraic K-Theory II, Lecture Notes in
  Math., Vol. 342, Springer, Berlin, 1973, pp. 349–446.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), no. 3, 251–295, §2.3.
-/

public section

universe u v w

open scoped Kronecker
open PaperLib.NumberTheory.Iwasawa.LodayCupProduct.BlockTensorPairing

namespace PaperLib.NumberTheory.Iwasawa.LodayCupProduct.MilnorTateTransfer

/-! ### 1. Finite-Free Block-Representation Transfer `GL_n(S) →* GL_{nd}(R)` & Matrix Projection -/

/-- Finite-free rank-$d$ ring extension representation for $R \to S$: base-change ring homomorphism
`resHom : R →+* S` together with the left-regular $R$-basis matrix representation
`regRep : S →+* Matrix (Fin d) (Fin d) R` (Loday 1976, §2.1.12). -/
structure FiniteFreeRingTransfer (R : Type u) (S : Type v) [CommRing R] [CommRing S] (d : ℕ) where
  /-- Base-change ring homomorphism $R \to+* S$. -/
  resHom : R →+* S
  /-- Left-regular $R$-basis matrix representation $S \to+* M_d(R)$. -/
  regRep : S →+* Matrix (Fin d) (Fin d) R

/-- Compatibility of `regRep` with `resHom`: every base scalar $r \in R$ acts on the free $R$-basis
of $S \simeq R^d$ as the $d \times d$ scalar matrix $r \cdot I_d$. -/
@[expose] def IsScalarDiagonalTransfer {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) : Prop :=
  ∀ r : R, E.regRep (E.resHom r) = Matrix.scalar (Fin d) r

/-- Restriction group homomorphism $\mathrm{res}_n : \mathrm{GL}_n(R) \to* \mathrm{GL}_n(S)$
induced by base change $R \to+* S$. -/
@[expose] def glRestriction {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) S :=
  Matrix.GeneralLinearGroup.map E.resHom

/-- Matrix-ring block-representation homomorphism $M_n(S) \to+* M_{nd}(R)$ replacing each entry
$M_{i,j} \in S$ by its $d \times d$ regular-representation block `E.regRep (M i j)`. -/
def matBlockTransfer {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) (n : ℕ) :
    Matrix (Fin n) (Fin n) S →+* Matrix (Fin (n * d)) (Fin (n * d)) R where
  toFun M :=
    (Matrix.of fun (ia : Fin n × Fin d) (jb : Fin n × Fin d) ↦
      E.regRep (M ia.1 jb.1) ia.2 jb.2).reindex finProdFinEquiv finProdFinEquiv
  map_one' := by
    ext u v
    obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
      Matrix.of_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp only [true_and, ↓reduceIte, map_one, Matrix.one_apply]
    · simp only [hij, false_and, ↓reduceIte, map_zero, Matrix.zero_apply]
  map_mul' M N := by
    ext u v
    obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
      Matrix.of_apply, Matrix.mul_apply]
    rw [map_sum, Matrix.sum_apply]
    simp only [map_mul, Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [finProdFinEquiv.symm_apply_apply]
  map_zero' := by
    ext u v
    obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp
  map_add' M N := by
    ext u v
    obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
    simp

theorem matBlockTransfer_entry {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) {n : ℕ} (M : Matrix (Fin n) (Fin n) S)
    (i j : Fin n) (α β : Fin d) :
    matBlockTransfer E n M (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
      E.regRep (M i j) α β := by
  simp [matBlockTransfer]

/-- Matrix trace compatibility: $\mathrm{tr}(\mathrm{matBlockTransfer}\;M) =
\sum_{i=1}^n \mathrm{tr}(\mathrm{regRep}(M_{i,i}))$, and for restricted matrices
$M^{\mathrm{res}}$ over $R$, $\mathrm{tr}(\mathrm{matBlockTransfer}\;M^{\mathrm{res}}) =
d \cdot \mathrm{tr}(M)$. -/
theorem trace_matBlockTransfer {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    (matBlockTransfer E n M).trace = ∑ i : Fin n, (E.regRep (M i i)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [matBlockTransfer_entry]

private theorem scalar_entry {R : Type*} [CommRing R] {d : ℕ} (r : R) (α β : Fin d) :
    Matrix.scalar (Fin d) r α β = if α = β then r else 0 := rfl

theorem trace_matBlockTransfer_res {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    {E : FiniteFreeRingTransfer R S d} (hE : IsScalarDiagonalTransfer E)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (matBlockTransfer E n (M.map E.resHom)).trace = d • M.trace := by
  rw [trace_matBlockTransfer, Matrix.trace, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.map_apply, hE (M i i)]
  simp [Matrix.trace, Matrix.diag, scalar_entry]

/-- **Tower Composition of Finite-Free Ring Transfers**:
given $R \to S$ of rank $d_1$ and $S \to T$ of rank $d_2$, substituting $d_1 \times d_1$ blocks into
the $d_2 \times d_2$ representation of $T / S$ defines a rank-$(d_2 d_1)$ representation of $T / R$.
-/
def FiniteFreeRingTransfer.comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] {d₁ d₂ : ℕ}
    (E₁ : FiniteFreeRingTransfer R S d₁) (E₂ : FiniteFreeRingTransfer S T d₂) :
    FiniteFreeRingTransfer R T (d₂ * d₁) where
  resHom := E₂.resHom.comp E₁.resHom
  regRep := (matBlockTransfer E₁ d₂).comp E₂.regRep

theorem isScalarDiagonalTransfer_comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] {d₁ d₂ : ℕ}
    {E₁ : FiniteFreeRingTransfer R S d₁} {E₂ : FiniteFreeRingTransfer S T d₂}
    (h₁ : IsScalarDiagonalTransfer E₁) (h₂ : IsScalarDiagonalTransfer E₂) :
    IsScalarDiagonalTransfer (E₁.comp E₂) := by
  intro r
  ext u v
  obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
  change matBlockTransfer E₁ d₂ (E₂.regRep (E₂.resHom (E₁.resHom r)))
      (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
    Matrix.scalar (Fin (d₂ * d₁)) r (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β))
  rw [matBlockTransfer_entry, h₂ (E₁.resHom r), scalar_entry, scalar_entry]
  simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp [h₁ r, scalar_entry]
  · simp [hij]

/-- **Block-Representation Transfer Group Homomorphism** (Loday 1976, §2.1.12):
$\mathrm{tr}_n : \mathrm{GL}_n(S) \to* \mathrm{GL}_{nd}(R)$ induced on unit groups by
`matBlockTransfer E n`. -/
@[expose] def glBlockTransfer {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) S →* Matrix.GeneralLinearGroup (Fin (n * d)) R :=
  Units.map (matBlockTransfer E n).toMonoidHom

theorem glBlockTransfer_entry {R : Type u} {S : Type v} [CommRing R] [CommRing S] {d : ℕ}
    (E : FiniteFreeRingTransfer R S d) {n : ℕ} (X : Matrix.GeneralLinearGroup (Fin n) S)
    (i j : Fin n) (α β : Fin d) :
    (glBlockTransfer E n X).val (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
      E.regRep (X.val i j) α β :=
  matBlockTransfer_entry E X.val i j α β

theorem glRestriction_comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] {d₁ d₂ : ℕ}
    (E₁ : FiniteFreeRingTransfer R S d₁) (E₂ : FiniteFreeRingTransfer S T d₂) (n : ℕ) :
    glRestriction (E₁.comp E₂) n = (glRestriction E₂ n).comp (glRestriction E₁ n) := by
  ext A u v
  rfl

/-- **Matrix-Level Round-Trip Identity $\mathrm{tr}_n(\mathrm{res}_n(A)) = A \otimes_R I_d$**:
for any scalar-diagonal finite-free extension $E$ of rank $d$ and $A \in \mathrm{GL}_n(R)$,
applying restriction followed by block transfer yields the internal Kronecker product
$A \otimes_R I_d \in \mathrm{GL}_{nd}(R)$ (conjugate via `tensorSwapPermGL R n d` to the $d$-fold
block sum $A \oplus \cdots \oplus A$). -/
theorem glBlockTransfer_comp_res {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {d : ℕ} {E : FiniteFreeRingTransfer R S d}
    (hE : IsScalarDiagonalTransfer E) {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) R) :
    glBlockTransfer E n (glRestriction E n A) = glInternalTensor R n d (A, 1) := by
  apply Units.ext
  ext u v
  obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [glBlockTransfer_entry]
  change E.regRep (E.resHom (A.val i j)) α β =
    matInternalTensor n d A.val (1 : Matrix (Fin d) (Fin d) R)
      (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β))
  rw [hE (A.val i j), matInternalTensor_entry]
  by_cases hab : α = β
  · subst hab
    simp
  · simp [hab]

/-- **Norm-Determinant Power Identity**: $\det(\mathrm{tr}_n(\mathrm{res}_n(A))) = (\det A)^d$. -/
theorem det_glBlockTransfer_comp_res {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {d : ℕ} {E : FiniteFreeRingTransfer R S d}
    (hE : IsScalarDiagonalTransfer E) {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (glBlockTransfer E n (glRestriction E n A)).val.det = A.val.det ^ d := by
  rw [glBlockTransfer_comp_res hE A, det_glInternalTensor, Units.val_one,
    Matrix.det_one, one_pow, mul_one]

/-- Shuffle index equivalence on $\mathrm{Fin}(mnd)$ exchanging the middle $\mathrm{Fin}\,n$ and
right $\mathrm{Fin}\,d$ tensor coordinates:
$(\mathrm{Fin}\,m \times \mathrm{Fin}\,n) \times \mathrm{Fin}\,d \simeq
(\mathrm{Fin}\,m \times \mathrm{Fin}\,d) \times \mathrm{Fin}\,n$. -/
def projShufflePermEquiv (m n d : ℕ) : Equiv.Perm (Fin (m * n * d)) :=
  have hdim : m * d * n = m * n * d := by ring
  finProdFinEquiv.symm.trans
    (((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin d))).trans
      ((Equiv.prodAssoc (Fin m) (Fin n) (Fin d)).trans
        (((Equiv.refl (Fin m)).prodCongr (Equiv.prodComm (Fin n) (Fin d))).trans
          (Equiv.prodAssoc (Fin m) (Fin d) (Fin n)).symm))).trans
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin n))).trans
        (finProdFinEquiv.trans (finCongr hdim))))

/-- Invertible shuffle permutation matrix $P^{\mathrm{proj}}_{m,n,d} \in \mathrm{GL}_{mnd}(R)$
witnessing the matrix-level projection formula. -/
def projShufflePermGL (R : Type u) [CommRing R] (m n d : ℕ) :
    Matrix.GeneralLinearGroup (Fin (m * n * d)) R :=
  equivPermGL R (projShufflePermEquiv m n d)

private theorem projShufflePermEquiv_symm_apply (m n d : ℕ) (hdim : m * d * n = m * n * d)
    (i : Fin m) (α : Fin d) (k : Fin n) :
    (projShufflePermEquiv m n d).symm
        (finCongr hdim (finProdFinEquiv (finProdFinEquiv (i, α), k))) =
      finProdFinEquiv (finProdFinEquiv (i, k), α) := by
  simp [projShufflePermEquiv]

/-- **Matrix-Level Loday–Bass–Tate Projection Formula** (Loday 1976, Proposition 2.1.12):
for any scalar-diagonal rank-$d$ extension $E$, $X \in \mathrm{GL}_m(S)$, and $Y \in
\mathrm{GL}_n(R)$, conjugating $\mathrm{tr}_{mn}(X \otimes_S \mathrm{res}_n(Y))$ by
`projShufflePermGL R m n d` yields $\mathrm{tr}_m(X) \otimes_R Y$ (reindexed along $mdn = mnd$). -/
theorem glBlockTransfer_projection {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {d : ℕ} {E : FiniteFreeRingTransfer R S d}
    (hE : IsScalarDiagonalTransfer E) {m n : ℕ}
    (X : Matrix.GeneralLinearGroup (Fin m) S) (Y : Matrix.GeneralLinearGroup (Fin n) R) :
    let hdim : m * d * n = m * n * d := by ring
    ((projShufflePermGL R m n d)⁻¹ *
        glBlockTransfer E (m * n) (glInternalTensor S m n (X, glRestriction E n Y)) *
        projShufflePermGL R m n d).val =
      (glInternalTensor R (m * d) n (glBlockTransfer E m X, Y)).val.reindex
        (finCongr hdim) (finCongr hdim) := by
  intro hdim
  dsimp only [projShufflePermGL]
  rw [equivPermGL_conj_val]
  change (matBlockTransfer E (m * n)
        (matInternalTensor m n X.val (glRestriction E n Y).val)).reindex
      (projShufflePermEquiv m n d) (projShufflePermEquiv m n d) =
    (matInternalTensor (m * d) n (glBlockTransfer E m X).val Y.val).reindex
      (finCongr hdim) (finCongr hdim)
  ext u v
  obtain ⟨⟨ia, k⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr hdim)).surjective u
  obtain ⟨⟨jb, l⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr hdim)).surjective v
  obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective ia
  obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective jb
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, projShufflePermEquiv_symm_apply]
  rw [matBlockTransfer_entry, matInternalTensor_entry, matInternalTensor_entry,
    glBlockTransfer_entry]
  change E.regRep (X.val i j * E.resHom (Y.val k l)) α β = E.regRep (X.val i j) α β * Y.val k l
  rw [map_mul, hE (Y.val k l), Matrix.mul_apply]
  simp only [scalar_entry]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hne
    simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ β) habs

/-! ### 2. Cyclotomic Degree Arithmetic and Bézout Torsion Automorphisms -/

/-- Prime-power Euler totient formula $\varphi(r^m) = (r - 1) r^{m-1}$ governing full cyclotomic
extensions $F(\zeta_{r^m}) / F$. -/
def eulerTotientPrimePow (r m : ℕ) : ℕ := (r - 1) * r ^ (m - 1)

theorem dvd_totient_of_dvd_pred {d r : ℕ} (hd : d ∣ r - 1) (m : ℕ) :
    d ∣ eulerTotientPrimePow r m :=
  dvd_mul_of_dvd_left hd (r ^ (m - 1))

/-- **Prime-to-$r^m$ Cyclotomic Degree Coprimality**:
for any prime $r$ (`Nat.Prime r`), any cyclotomic subdegree $d \mid r - 1$ (such as
$d = [F(\zeta_r) : F]$), and any $m \in \mathbb{N}$, $d$ is coprime to $r^m$. -/
theorem coprime_prime_pow_of_dvd_pred {d r : ℕ} (hr : Nat.Prime r) (hd : d ∣ r - 1) (m : ℕ) :
    Nat.Coprime d (r ^ m) := by
  have hr2 : 2 ≤ r := hr.two_le
  have hrm1_pos : 0 < r - 1 := by omega
  have hd_le : d ≤ r - 1 := Nat.le_of_dvd hrm1_pos hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hrm1_pos
  have hnot_dvd : ¬ (r ∣ d) := fun hrd ↦ by
    have hle : r ≤ d := Nat.le_of_dvd hd_pos hrd
    omega
  exact ((hr.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_right m

/-- Explicit Bézout inverse coefficient $a \in \mathbb{Z}$ satisfying $a d + b N = \gcd(d, N)$. -/
def bezoutInvCoeff (d N : ℕ) : ℤ := Nat.gcdA d N

/-- **Bézout Scalar Automorphism on $N$-Torsion Abelian Groups**:
if $\gcd(d, N) = 1$ and $N \cdot x = 0$ for all $x \in M$, multiplication by $d$ is an additive
automorphism $M \simeq_+ M$ with explicit inverse `bezoutInvCoeff d N • ·`. -/
def coprimeNsmulEquiv {M : Type u} [AddCommGroup M] {d N : ℕ}
    (hcop : Nat.Coprime d N) (hN : ∀ x : M, N • x = 0) : M ≃+ M where
  toFun x := d • x
  invFun x := bezoutInvCoeff d N • x
  left_inv x := by
    have hbez : (1 : ℤ) = (d : ℤ) * d.gcdA N + (N : ℤ) * d.gcdB N := by
      have hg := Nat.gcd_eq_gcd_ab d N
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    have hNx : (N : ℤ) • x = 0 := by rw [natCast_zsmul, hN x]
    calc bezoutInvCoeff d N • (d • x)
        = (d.gcdA N * (d : ℤ)) • x := by rw [bezoutInvCoeff, ← natCast_zsmul, smul_smul]
      _ = ((d : ℤ) * d.gcdA N) • x + (d.gcdB N * (N : ℤ)) • x := by
          rw [mul_comm (d.gcdA N) (d : ℤ), mul_smul (d.gcdB N) (N : ℤ) x, hNx, smul_zero, add_zero]
      _ = ((d : ℤ) * d.gcdA N + (N : ℤ) * d.gcdB N) • x := by
          rw [mul_comm (d.gcdB N) (N : ℤ), ← add_smul]
      _ = x := by rw [← hbez, one_smul]
  right_inv x := by
    have hbez : (1 : ℤ) = (d : ℤ) * d.gcdA N + (N : ℤ) * d.gcdB N := by
      have hg := Nat.gcd_eq_gcd_ab d N
      rwa [hcop.gcd_eq_one, Nat.cast_one] at hg
    have hNx : (N : ℤ) • x = 0 := by rw [natCast_zsmul, hN x]
    calc d • (bezoutInvCoeff d N • x)
        = ((d : ℤ) * d.gcdA N) • x := by rw [bezoutInvCoeff, ← natCast_zsmul, smul_smul]
      _ = ((d : ℤ) * d.gcdA N) • x + (d.gcdB N * (N : ℤ)) • x := by
          rw [mul_smul (d.gcdB N) (N : ℤ) x, hNx, smul_zero, add_zero]
      _ = ((d : ℤ) * d.gcdA N + (N : ℤ) * d.gcdB N) • x := by
          rw [mul_comm (d.gcdB N) (N : ℤ), ← add_smul]
      _ = x := by rw [← hbez, one_smul]
  map_add' x y := nsmul_add x y d

/-! ### 3. Concrete Quadratic Ring Transfer Instantiation (`ℤ[√5]`) -/

/-- Concrete quadratic extension ring $R[\sqrt{a}] = R \oplus R\sqrt{a}$ with multiplication
$(x_1 + y_1\sqrt{a})(x_2 + y_2\sqrt{a}) = (x_1 x_2 + a y_1 y_2) + (x_1 y_2 + y_1 x_2)\sqrt{a}$. -/
@[ext]
structure QuadExtRing (R : Type u) (a : R) where
  /-- Base ring component $x \in R$ of $x + y\sqrt{a}$. -/
  re : R
  /-- Radical coefficient $y \in R$ of $x + y\sqrt{a}$. -/
  im : R

instance instCommRingQuadExtRing {R : Type u} [CommRing R] (a : R) :
    CommRing (QuadExtRing R a) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re + a * x.im * y.im, x.re * y.im + x.im * y.re⟩
  one := ⟨1, 0⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc x y z := QuadExtRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := QuadExtRing.ext (zero_add _) (zero_add _)
  add_zero x := QuadExtRing.ext (add_zero _) (add_zero _)
  add_comm x y := QuadExtRing.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := QuadExtRing.ext
    (by
      change x.re * (y.re + z.re) + a * x.im * (y.im + z.im) =
        (x.re * y.re + a * x.im * y.im) + (x.re * z.re + a * x.im * z.im)
      ring)
    (by
      change x.re * (y.im + z.im) + x.im * (y.re + z.re) =
        (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re)
      ring)
  right_distrib x y z := QuadExtRing.ext
    (by
      change (x.re + y.re) * z.re + a * (x.im + y.im) * z.im =
        (x.re * z.re + a * x.im * z.im) + (y.re * z.re + a * y.im * z.im)
      ring)
    (by
      change (x.re + y.re) * z.im + (x.im + y.im) * z.re =
        (x.re * z.im + x.im * z.re) + (y.re * z.im + y.im * z.re)
      ring)
  zero_mul x := QuadExtRing.ext
    (by
      change 0 * x.re + a * 0 * x.im = 0
      ring)
    (by
      change 0 * x.im + 0 * x.re = 0
      ring)
  mul_zero x := QuadExtRing.ext
    (by
      change x.re * 0 + a * x.im * 0 = 0
      ring)
    (by
      change x.re * 0 + x.im * 0 = 0
      ring)
  mul_assoc x y z := QuadExtRing.ext
    (by
      change (x.re * y.re + a * x.im * y.im) * z.re + a * (x.re * y.im + x.im * y.re) * z.im =
        x.re * (y.re * z.re + a * y.im * z.im) + a * x.im * (y.re * z.im + y.im * z.re)
      ring)
    (by
      change (x.re * y.re + a * x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
        x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re + a * y.im * z.im)
      ring)
  one_mul x := QuadExtRing.ext
    (by
      change 1 * x.re + a * 0 * x.im = x.re
      ring)
    (by
      change 1 * x.im + 0 * x.re = x.im
      ring)
  mul_one x := QuadExtRing.ext
    (by
      change x.re * 1 + a * x.im * 0 = x.re
      ring)
    (by
      change x.re * 0 + x.im * 1 = x.im
      ring)
  mul_comm x y := QuadExtRing.ext
    (by
      change x.re * y.re + a * x.im * y.im = y.re * x.re + a * y.im * x.im
      ring)
    (by
      change x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re
      ring)
  sub_eq_add_neg x y := QuadExtRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel x := QuadExtRing.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero x := QuadExtRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := QuadExtRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := QuadExtRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := QuadExtRing.ext (SubNegMonoid.zsmul_succ' n x.re)
    (SubNegMonoid.zsmul_succ' n x.im)
  zsmul_neg' n x := QuadExtRing.ext (SubNegMonoid.zsmul_neg' n x.re)
    (SubNegMonoid.zsmul_neg' n x.im)
  natCast_zero := QuadExtRing.ext Nat.cast_zero rfl
  natCast_succ n := QuadExtRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := QuadExtRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := QuadExtRing.ext (Int.cast_negSucc n) neg_zero.symm

private theorem quad_zero {R : Type u} [CommRing R] (a : R) :
    (0 : QuadExtRing R a) = ⟨0, 0⟩ := rfl

private theorem quad_one {R : Type u} [CommRing R] (a : R) :
    (1 : QuadExtRing R a) = ⟨1, 0⟩ := rfl

private theorem quad_add {R : Type u} [CommRing R] (a : R) (x y : QuadExtRing R a) :
    x + y = ⟨x.re + y.re, x.im + y.im⟩ := rfl

private theorem quad_mul {R : Type u} [CommRing R] (a : R) (x y : QuadExtRing R a) :
    x * y = ⟨x.re * y.re + a * x.im * y.im, x.re * y.im + x.im * y.re⟩ := rfl

private theorem quadRes_map_mul {R : Type u} [CommRing R] (a r s : R) :
    (⟨r * s, 0⟩ : QuadExtRing R a) = ⟨r, 0⟩ * ⟨s, 0⟩ := by
  rw [quad_mul]
  exact QuadExtRing.ext (by ring) (by ring)

private theorem quadRes_map_add {R : Type u} [CommRing R] (a r s : R) :
    (⟨r + s, 0⟩ : QuadExtRing R a) = ⟨r, 0⟩ + ⟨s, 0⟩ := by
  rw [quad_add]
  exact QuadExtRing.ext rfl (add_zero 0).symm

private theorem quadReg_map_one {R : Type u} [CommRing R] (a : R) :
    Matrix.of ![![(1 : QuadExtRing R a).re, a * (1 : QuadExtRing R a).im],
      ![(1 : QuadExtRing R a).im, (1 : QuadExtRing R a).re]] = 1 := by
  rw [quad_one, mul_zero]
  ext ⟨vi, hvi⟩ ⟨vj, hvj⟩
  interval_cases vi
  · interval_cases vj
    · rfl
    · rfl
  · interval_cases vj
    · rfl
    · rfl

private theorem quadReg_map_zero {R : Type u} [CommRing R] (a : R) :
    Matrix.of ![![(0 : QuadExtRing R a).re, a * (0 : QuadExtRing R a).im],
      ![(0 : QuadExtRing R a).im, (0 : QuadExtRing R a).re]] = 0 := by
  rw [quad_zero, mul_zero]
  ext ⟨vi, hvi⟩ ⟨vj, hvj⟩
  interval_cases vi
  · interval_cases vj
    · rfl
    · rfl
  · interval_cases vj
    · rfl
    · rfl

private theorem quadReg_map_add {R : Type u} [CommRing R] (a : R) (x y : QuadExtRing R a) :
    Matrix.of ![![(x + y).re, a * (x + y).im], ![(x + y).im, (x + y).re]] =
      Matrix.of ![![x.re, a * x.im], ![x.im, x.re]] +
        Matrix.of ![![y.re, a * y.im], ![y.im, y.re]] := by
  rw [quad_add, mul_add]
  ext ⟨vi, hvi⟩ ⟨vj, hvj⟩
  interval_cases vi
  · interval_cases vj
    · rfl
    · rfl
  · interval_cases vj
    · rfl
    · rfl

private theorem quadReg_map_mul {R : Type u} [CommRing R] (a : R) (x y : QuadExtRing R a) :
    Matrix.of ![![(x * y).re, a * (x * y).im], ![(x * y).im, (x * y).re]] =
      Matrix.of ![![x.re, a * x.im], ![x.im, x.re]] *
        Matrix.of ![![y.re, a * y.im], ![y.im, y.re]] := by
  rw [quad_mul]
  ext ⟨vi, hvi⟩ ⟨vj, hvj⟩
  interval_cases vi
  · interval_cases vj
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change x.re * y.re + a * x.im * y.im = x.re * y.re + a * x.im * y.im
      rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change a * (x.re * y.im + x.im * y.re) = x.re * (a * y.im) + a * x.im * y.re
      ring
  · interval_cases vj
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change x.re * y.im + x.im * y.re = x.im * y.re + x.re * y.im
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change x.re * y.re + a * x.im * y.im = x.im * (a * y.im) + x.re * y.re
      ring

/-- Rank-$2$ regular companion-matrix representation $R[\sqrt{a}] \to+* M_2(R)$ sending
$x + y\sqrt{a} \mapsto \begin{pmatrix} x & ay \\ y & x \end{pmatrix}$. -/
def quadraticRingTransfer (R : Type u) [CommRing R] (a : R) :
    FiniteFreeRingTransfer R (QuadExtRing R a) 2 where
  resHom :=
    { toFun := fun r ↦ ⟨r, 0⟩
      map_one' := (quad_one a).symm
      map_mul' := quadRes_map_mul a
      map_zero' := (quad_zero a).symm
      map_add' := quadRes_map_add a }
  regRep :=
    { toFun := fun z ↦ Matrix.of ![![z.re, a * z.im], ![z.im, z.re]]
      map_one' := quadReg_map_one a
      map_mul' := quadReg_map_mul a
      map_zero' := quadReg_map_zero a
      map_add' := quadReg_map_add a }

private theorem quad_regRep_res {R : Type u} [CommRing R] (a r : R) :
    (quadraticRingTransfer R a).regRep ((quadraticRingTransfer R a).resHom r) =
      Matrix.of ![![r, a * 0], ![0, r]] := rfl

theorem quadraticRingTransfer_scalar (R : Type u) [CommRing R] (a : R) :
    IsScalarDiagonalTransfer (quadraticRingTransfer R a) := by
  intro r
  rw [quad_regRep_res, mul_zero]
  ext ⟨vi, hvi⟩ ⟨vj, hvj⟩
  interval_cases vi
  · interval_cases vj
    · rfl
    · rfl
  · interval_cases vj
    · rfl
    · rfl

private theorem fundUnit_val_inv :
    (⟨2, 1⟩ : QuadExtRing ℤ 5) * ⟨-2, 1⟩ = 1 := by
  rw [quad_mul, quad_one]
  exact QuadExtRing.ext rfl rfl

private theorem fundUnit_inv_val :
    (⟨-2, 1⟩ : QuadExtRing ℤ 5) * ⟨2, 1⟩ = 1 := by
  rw [quad_mul, quad_one]
  exact QuadExtRing.ext rfl rfl

/-- Fundamental unit $\varepsilon_5 = 2 + \sqrt{5} \in \mathbb{Z}[\sqrt{5}]^\times$ with norm $-1$
and inverse $-2 + \sqrt{5}$. -/
def fundUnitSqrt5 : (QuadExtRing ℤ 5)ˣ where
  val := ⟨2, 1⟩
  inv := ⟨-2, 1⟩
  val_inv := fundUnit_val_inv
  inv_val := fundUnit_inv_val

private theorem quad_regRep_fundUnit :
    (quadraticRingTransfer ℤ 5).regRep fundUnitSqrt5.val =
      Matrix.of ![![(2 : ℤ), 5], ![1, 2]] := rfl

/-- Concrete ground evaluation of `quadraticRingTransfer ℤ 5`, `FiniteFreeRingTransfer.comp`,
`glBlockTransfer`, `glRestriction`, and `projShufflePermGL` on $\mathbb{Z}[\sqrt{5}]$ and its
biquadratic tower $(\mathbb{Z}[\sqrt{5}])[\sqrt{2}]$. -/
theorem quadratic_sqrt5_transfer_ground :
    let E5 := quadraticRingTransfer ℤ 5
    let E52 := E5.comp (quadraticRingTransfer (QuadExtRing ℤ 5) ⟨2, 0⟩)
    let g1 := Matrix.GeneralLinearGroup.scalar (Fin 1) (fundUnitSqrt5 : (QuadExtRing ℤ 5)ˣ)
    let r3 := Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : ℤˣ)
    (glBlockTransfer E5 1 g1).val.det = -1 ∧
      (glBlockTransfer E5 1 (glRestriction E5 1 r3)).val.det = 1 ∧
      (IsScalarDiagonalTransfer E52 ∧ (projShufflePermGL ℤ 1 1 2).val.det ≠ 0) := by
  intro E5 E52 g1 r3
  refine ⟨?_, ?_, ⟨isScalarDiagonalTransfer_comp (quadraticRingTransfer_scalar ℤ 5)
    (quadraticRingTransfer_scalar _ _), Matrix.GeneralLinearGroup.det_ne_zero _⟩⟩
  · have hg1 : g1.val 0 0 = fundUnitSqrt5.val := by simp [g1]
    have hval : (glBlockTransfer E5 1 g1).val = Matrix.of ![![(2 : ℤ), 5], ![1, 2]] := by
      ext u v
      obtain ⟨⟨i, ⟨va, hva⟩⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨j, ⟨vb, hvb⟩⟩, rfl⟩ := finProdFinEquiv.surjective v
      rw [Fin.eq_zero i, Fin.eq_zero j, glBlockTransfer_entry, hg1]
      change (quadraticRingTransfer ℤ 5).regRep fundUnitSqrt5.val ⟨va, hva⟩ ⟨vb, hvb⟩ = _
      rw [quad_regRep_fundUnit]
      interval_cases va
      · interval_cases vb
        · simp [finProdFinEquiv]
        · simp [finProdFinEquiv]
      · interval_cases vb
        · simp [finProdFinEquiv]
        · simp [finProdFinEquiv]
    rw [hval, Matrix.det_fin_two]
    rfl
  · rw [det_glBlockTransfer_comp_res (quadraticRingTransfer_scalar ℤ 5) r3]
    simp [r3]

end PaperLib.NumberTheory.Iwasawa.LodayCupProduct.MilnorTateTransfer
