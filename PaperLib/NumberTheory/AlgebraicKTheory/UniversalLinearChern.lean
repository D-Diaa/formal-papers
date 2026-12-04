module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Tactic.LinearCombination

/-!
# Universal Linear Chern Cocycles and Matrix Stabilization
This module develops matrix block stabilization (`blockDirectSumGL`, `stabilizeGL`,
`stabilizeGLIter`, `permGL`, `diagonalGL`), cyclotomic-twisted mod-$p^m$ $1$-cocycles and level
reduction (`TwistedOneCocycle`, `TwistedH1`, `reduceTwistedH1`, `intGeomSum`, `intTwistedCocycle`),
split-torus Kummer pullbacks (`KummerCocycleHom`, `newtonChernCocycle`), $\mathrm{GL}_\infty$-stable
equivariant Chern classes and coboundary gauge twists (`EquivariantChernCocycle`,
`StableChernClassHom`, `EquivariantChernCocycle.gaugeTwistUpper`), Cartan--Whitney vs Newton
symmetric polynomial comparison (`totalChernPoly`, `elemChernPoly`, `newtonPowerSum`,
`adjoin_esymm_eq_adjoin_psum_of_lt_prime`), and concrete mod-$3^2$ and mod-$5^2$ ground producers
with degree-$2$ and $i = p$ sharpness counterexamples, following C. Soulé, *Invent. Math.* **55**
(1979), 251--295, Section II.2, and W. G. Dwyer and E. M. Friedlander, *Trans. Amer. Math. Soc.*
**292** (1985), 247--280, Section 4, under standard Lean axioms. Corresponds 1-to-1.
-/
@[expose] public section
open scoped BigOperators Matrix Polynomial
open Matrix
namespace NumberTheory.AlgebraicKTheory.UniversalLinearChern
noncomputable section
/-! ### Section 1: Matrix Block Stabilization and Direct Sum on $\mathrm{GL}_N(R)$ -/
section MatrixStabilization
variable {R : Type*} [CommRing R]
/-- Ring homomorphism embedding $(A, B)$ as $\mathrm{diag}(A, B) \in \mathrm{M}_{M + N}(R)$. -/
def blockDirectSumRingHom (M N : ℕ) :
    Matrix (Fin M) (Fin M) R × Matrix (Fin N) (Fin N) R →+* Matrix (Fin (M + N)) (Fin (M + N)) R :=
  (Matrix.reindexAlgEquiv R R finSumFinEquiv).toRingHom.comp
    { toFun := fun P ↦ Matrix.fromBlocks P.1 0 0 P.2
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun P Q ↦ by
        change Matrix.fromBlocks (P.1 * Q.1) 0 0 (P.2 * Q.2) =
          Matrix.fromBlocks P.1 0 0 P.2 * Matrix.fromBlocks Q.1 0 0 Q.2
        rw [Matrix.fromBlocks_multiply]
        simp
      map_zero' := Matrix.fromBlocks_zero
      map_add' := fun P Q ↦ by
        change Matrix.fromBlocks (P.1 + Q.1) 0 0 (P.2 + Q.2) =
          Matrix.fromBlocks P.1 0 0 P.2 + Matrix.fromBlocks Q.1 0 0 Q.2
        rw [Matrix.fromBlocks_add]
        simp }
lemma blockDirectSumRingHom_apply_finSumFinEquiv {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) (x y : Fin M ⊕ Fin N) :
    blockDirectSumRingHom M N (A, B) (finSumFinEquiv x) (finSumFinEquiv y) =
      Matrix.fromBlocks A 0 0 B x y := by simp [blockDirectSumRingHom]
@[scoped simp] lemma blockDirectSumRingHom_apply_castAdd_castAdd {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) (i j : Fin M) :
    blockDirectSumRingHom M N (A, B) (Fin.castAdd N i) (Fin.castAdd N j) = A i j := by
  simpa using blockDirectSumRingHom_apply_finSumFinEquiv A B (.inl i) (.inl j)
@[scoped simp] lemma blockDirectSumRingHom_apply_castAdd_natAdd {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) (i : Fin M) (j : Fin N) :
    blockDirectSumRingHom M N (A, B) (Fin.castAdd N i) (Fin.natAdd M j) = 0 := by
  simpa using blockDirectSumRingHom_apply_finSumFinEquiv A B (.inl i) (.inr j)
@[scoped simp] lemma blockDirectSumRingHom_apply_natAdd_castAdd {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) (i : Fin N) (j : Fin M) :
    blockDirectSumRingHom M N (A, B) (Fin.natAdd M i) (Fin.castAdd N j) = 0 := by
  simpa using blockDirectSumRingHom_apply_finSumFinEquiv A B (.inr i) (.inl j)
@[scoped simp] lemma blockDirectSumRingHom_apply_natAdd_natAdd {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    blockDirectSumRingHom M N (A, B) (Fin.natAdd M i) (Fin.natAdd M j) = B i j := by
  simpa using blockDirectSumRingHom_apply_finSumFinEquiv A B (.inr i) (.inr j)
/-- Group homomorphism $\mathrm{GL}_M(R) \times \mathrm{GL}_N(R) \to \mathrm{GL}_{M + N}(R)$. -/
def blockDirectSumGL (M N : ℕ) : GL (Fin M) R × GL (Fin N) R →* GL (Fin (M + N)) R :=
  (Units.map (blockDirectSumRingHom (R := R) M N).toMonoidHom).comp
    MulEquiv.prodUnits.symm.toMonoidHom
@[scoped simp] lemma val_blockDirectSumGL {M N : ℕ} (A : GL (Fin M) R) (B : GL (Fin N) R) :
    (blockDirectSumGL M N (A, B)).val = blockDirectSumRingHom M N (A.val, B.val) := rfl
/-- Upper-left matrix stabilization $\mathrm{GL}_N(R) \to \mathrm{GL}_{N + 1}(R)$. -/
def stabilizeGL (N : ℕ) : GL (Fin N) R →* GL (Fin (N + 1)) R :=
  (blockDirectSumGL N 1).comp (MonoidHom.inl _ _)
/-- Iterated upper-left matrix stabilization $\mathrm{GL}_N(R) \to \mathrm{GL}_{N + k}(R)$. -/
def stabilizeGLIter (N : ℕ) : ∀ k : ℕ, GL (Fin N) R →* GL (Fin (N + k)) R
  | 0 => MonoidHom.id _
  | k + 1 => (stabilizeGL (N + k)).comp (stabilizeGLIter N k)
/-- Multiplicative isomorphism $\mathrm{GL}_m(R) \simeq^* \mathrm{GL}_n(R)$ from $m \simeq n$. -/
def reindexGL {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] (e : m ≃ n) :
    GL m R ≃* GL n R := Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv
@[scoped simp] lemma val_reindexGL {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n]
    [Fintype n] (e : m ≃ n) (A : GL m R) : (reindexGL e A).val = Matrix.reindex e e A.val := rfl
/-- Permutation matrix $\mathrm{permGL}(\sigma) \in \mathrm{GL}_N(R)$ for $\sigma \in S_N$. -/
def permGL {N : ℕ} (σ : Equiv.Perm (Fin N)) : GL (Fin N) R where
  val := Matrix.of fun r s ↦ if σ s = r then (1 : R) else 0
  inv := Matrix.of fun r s ↦ if σ.symm s = r then (1 : R) else 0
  val_inv := Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  inv_val := Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
@[scoped simp] lemma permGL_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (r s : Fin N) :
    (permGL (R := R) σ).val r s = if σ s = r then 1 else 0 := rfl
@[scoped simp] lemma permGL_inv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (r s : Fin N) :
    ((permGL (R := R) σ)⁻¹).val r s = if σ.symm s = r then 1 else 0 := rfl
/-- Split diagonal torus group homomorphism $(R^\times)^N \to \mathrm{GL}_N(R)$. -/
def diagonalGL (N : ℕ) : (Fin N → Rˣ) →* GL (Fin N) R where
  toFun d :=
    { val := Matrix.diagonal fun j ↦ (d j : R)
      inv := Matrix.diagonal fun j ↦ ((d j)⁻¹ : Rˣ)
      val_inv := by simp [Matrix.diagonal_mul_diagonal, ← Units.val_mul]
      inv_val := by simp [Matrix.diagonal_mul_diagonal, ← Units.val_mul] }
  map_one' := Units.ext Matrix.diagonal_one
  map_mul' d₁ d₂ :=
    Units.ext (Matrix.diagonal_mul_diagonal (fun j ↦ (d₁ j : R)) (fun j ↦ (d₂ j : R))).symm
@[scoped simp] lemma val_diagonalGL (N : ℕ) (d : Fin N → Rˣ) :
    (diagonalGL N d).val = Matrix.diagonal fun j ↦ (d j : R) := rfl
/-- Torus determinant homomorphism $\mathrm{detDiag}_N : (R^\times)^N \to R^\times$. -/
def detDiag (N : ℕ) : (Fin N → Rˣ) →* Rˣ where
  toFun d := ∏ j : Fin N, d j
  map_one' := Finset.prod_const_one
  map_mul' _ _ := Finset.prod_mul_distrib
@[scoped simp] lemma detDiag_apply (N : ℕ) (d : Fin N → Rˣ) : detDiag N d = ∏ j : Fin N, d j := rfl
theorem det_blockDirectSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    GeneralLinearGroup.det (blockDirectSumGL M N (A, B)) =
      GeneralLinearGroup.det A * GeneralLinearGroup.det B := by
  apply Units.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val)).det =
    A.val.det * B.val.det
  rw [Matrix.det_reindex_self]
  exact Matrix.det_fromBlocks_zero₂₁ A.val 0 B.val
theorem blockDirectSumGL_injective (M N : ℕ) :
    Function.Injective (blockDirectSumGL (R := R) M N) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ hEq
  rw [Prod.mk.injEq]
  refine ⟨Units.ext (Matrix.ext fun i j ↦ ?_), Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  · simpa using congr_arg (fun X : GL (Fin (M + N)) R ↦ X.val (Fin.castAdd N i) (Fin.castAdd N j))
      hEq
  · simpa using congr_arg (fun X : GL (Fin (M + N)) R ↦ X.val (Fin.natAdd M i) (Fin.natAdd M j))
      hEq
@[scoped simp] theorem det_stabilizeGL (N : ℕ) (A : GL (Fin N) R) :
    GeneralLinearGroup.det (stabilizeGL N A) = GeneralLinearGroup.det A := by
  change GeneralLinearGroup.det (blockDirectSumGL N 1 (A, 1)) = GeneralLinearGroup.det A
  rw [det_blockDirectSumGL, map_one, mul_one]
theorem stabilizeGL_injective (N : ℕ) : Function.Injective (stabilizeGL (R := R) N) :=
  fun _ _ hEq ↦ (Prod.mk.inj (blockDirectSumGL_injective (R := R) N 1 hEq)).1
private lemma finThreeBlockEquiv_eq (L M N : ℕ) (u : Fin L ⊕ (Fin M ⊕ Fin N)) :
    (finCongr (Nat.add_assoc L M N)).symm (finSumFinEquiv (u.map id finSumFinEquiv)) =
      finSumFinEquiv
        ((Equiv.sumAssoc (Fin L) (Fin M) (Fin N)).symm u |>.map finSumFinEquiv id) :=
  u.casesOn (fun _ ↦ Fin.ext (by simp)) fun w ↦ w.casesOn (fun _ ↦ Fin.ext (by simp))
    fun _ ↦ Fin.ext (by simp [Nat.add_assoc])
lemma reindex_blockDirectSumRingHom_assoc (L M N : ℕ)
    (A : Matrix (Fin L) (Fin L) R) (B : Matrix (Fin M) (Fin M) R) (C : Matrix (Fin N) (Fin N) R) :
    Matrix.reindex (finCongr (Nat.add_assoc L M N)) (finCongr (Nat.add_assoc L M N))
      (blockDirectSumRingHom (L + M) N (blockDirectSumRingHom L M (A, B), C)) =
        blockDirectSumRingHom L (M + N) (A, blockDirectSumRingHom M N (B, C)) := by
  let eR : Fin L ⊕ (Fin M ⊕ Fin N) ≃ Fin (L + (M + N)) :=
    (Equiv.refl (Fin L)).sumCongr finSumFinEquiv |>.trans finSumFinEquiv
  ext r s
  obtain ⟨u, rfl⟩ := eR.surjective r
  obtain ⟨v, rfl⟩ := eR.surjective s
  simp only [eR, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [finThreeBlockEquiv_eq L M N u, finThreeBlockEquiv_eq L M N v,
    blockDirectSumRingHom_apply_finSumFinEquiv, blockDirectSumRingHom_apply_finSumFinEquiv]
  exact u.casesOn
    (fun _ ↦ v.casesOn (fun _ ↦ by simp) fun z ↦ z.casesOn (fun _ ↦ by simp) fun _ ↦ by simp)
    fun w ↦ w.casesOn
      (fun _ ↦ v.casesOn (fun _ ↦ by simp) fun z ↦ z.casesOn (fun _ ↦ by simp) fun _ ↦ by simp)
      (fun _ ↦ v.casesOn (fun _ ↦ by simp) fun z ↦ z.casesOn (fun _ ↦ by simp) fun _ ↦ by simp)
theorem reindexGL_blockDirectSumGL_assoc (L M N : ℕ)
    (A : GL (Fin L) R) (B : GL (Fin M) R) (C : GL (Fin N) R) :
    reindexGL (finCongr (Nat.add_assoc L M N))
      (blockDirectSumGL (L + M) N (blockDirectSumGL L M (A, B), C)) =
        blockDirectSumGL L (M + N) (A, blockDirectSumGL M N (B, C)) :=
  Units.ext (reindex_blockDirectSumRingHom_assoc L M N A.val B.val C.val)
theorem stabilizeGL_blockDirectSumGL (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    stabilizeGL (M + N) (blockDirectSumGL M N (A, B)) =
      blockDirectSumGL M (N + 1) (A, stabilizeGL N B) :=
  Units.ext (Matrix.ext fun r s ↦
    congr_arg (fun M₀ : Matrix (Fin (M + (N + 1))) (Fin (M + (N + 1))) R ↦ M₀ r s)
      (reindex_blockDirectSumRingHom_assoc M N 1 A.val B.val 1))
theorem stabilizeGLIter_eq_blockDirectSumGL_one (N k : ℕ) (A : GL (Fin N) R) :
    stabilizeGLIter N k A = blockDirectSumGL N k (A, 1) := by
  induction k with
  | zero =>
    refine Units.ext (Matrix.ext fun r s ↦ ?_)
    change A.val r s = blockDirectSumRingHom N 0 (A.val, 1) (Fin.castAdd 0 r) (Fin.castAdd 0 s)
    rw [blockDirectSumRingHom_apply_castAdd_castAdd]
  | succ k ih =>
    change stabilizeGL (N + k) (stabilizeGLIter N k A) = blockDirectSumGL N (k + 1) (A, 1)
    rw [ih, stabilizeGL_blockDirectSumGL]
    congr 2
    exact Units.ext (blockDirectSumRingHom (R := R) k 1).map_one
@[scoped simp] theorem det_stabilizeGLIter (N k : ℕ) (A : GL (Fin N) R) :
    GeneralLinearGroup.det (stabilizeGLIter N k A) = GeneralLinearGroup.det A := by
  rw [stabilizeGLIter_eq_blockDirectSumGL_one, det_blockDirectSumGL, map_one, mul_one]
theorem stabilizeGLIter_injective (N k : ℕ) : Function.Injective (stabilizeGLIter (R := R) N k) :=
  fun _ _ hEq ↦ (Prod.mk.inj (blockDirectSumGL_injective (R := R) N k
    (by rw [← stabilizeGLIter_eq_blockDirectSumGL_one, ← stabilizeGLIter_eq_blockDirectSumGL_one,
      hEq]))).1
theorem reindexGL_perm_eq_conj {N : ℕ} (σ : Equiv.Perm (Fin N)) (A : GL (Fin N) R) :
    reindexGL σ A = permGL σ * A * (permGL σ)⁻¹ := by
  refine Units.ext (Matrix.ext fun r s ↦ ?_)
  simp only [val_reindexGL, Matrix.reindex_apply, Matrix.submatrix_apply, Units.val_mul,
    Matrix.mul_apply, permGL_apply, permGL_inv_apply]
  have hL : ∀ v, (∑ u : Fin N, (if σ u = r then (1 : R) else 0) * A.val u v) = A.val (σ.symm r) v :=
    fun v ↦ by
      have hEq : ∀ u : Fin N, (σ u = r) ↔ (u = σ.symm r) := fun _ ↦ σ.eq_symm_apply.symm
      simp [hEq]
  simp_rw [hL]
  have hR : ∀ v : Fin N, (σ.symm s = v) ↔ (v = σ.symm s) := fun _ ↦ eq_comm
  simp [hR]
private def blockSwapPerm (M N : ℕ) : Equiv.Perm (Fin (M + N)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin M) (Fin N)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm N M))))
private lemma reindexGL_blockDirectSumGL_comm_eq (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    reindexGL (finCongr (Nat.add_comm N M)) (blockDirectSumGL N M (B, A)) =
      permGL (blockSwapPerm M N) * blockDirectSumGL M N (A, B) *
        (permGL (blockSwapPerm M N))⁻¹ := by
  rw [← reindexGL_perm_eq_conj (blockSwapPerm M N)]
  refine Units.ext (Matrix.ext fun r s ↦ ?_)
  obtain ⟨u, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm N M))).surjective r
  obtain ⟨v, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_comm N M))).surjective s
  simp only [val_reindexGL, val_blockDirectSumGL, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, blockSwapPerm, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.sumComm_symm, Equiv.sumComm_apply]
  rw [blockDirectSumRingHom_apply_finSumFinEquiv, blockDirectSumRingHom_apply_finSumFinEquiv]
  exact u.casesOn (fun _ ↦ v.casesOn (fun _ ↦ rfl) fun _ ↦ rfl)
    fun _ ↦ v.casesOn (fun _ ↦ rfl) fun _ ↦ rfl
theorem exists_permGL_conj_blockDirectSumGL_comm (M N : ℕ)
    (A : GL (Fin M) R) (B : GL (Fin N) R) :
    ∃ τ : Equiv.Perm (Fin (M + N)),
      reindexGL (finCongr (Nat.add_comm N M)) (blockDirectSumGL N M (B, A)) =
        permGL τ * blockDirectSumGL M N (A, B) * (permGL τ)⁻¹ :=
  ⟨blockSwapPerm M N, reindexGL_blockDirectSumGL_comm_eq M N A B⟩
@[scoped simp] theorem det_diagonalGL (N : ℕ) (d : Fin N → Rˣ) :
    GeneralLinearGroup.det (diagonalGL N d) = detDiag N d :=
  Units.ext (by simp [GeneralLinearGroup.det, Matrix.det_diagonal])
/-- Unit-padded stabilization of $d \in (R^\times)^N$ to $(R^\times)^{N + 1}$. -/
def padUnitTuple {N : ℕ} (d : Fin N → Rˣ) : Fin (N + 1) → Rˣ :=
  fun r ↦ Sum.elim d (fun _ ↦ 1) (finSumFinEquiv.symm r)
/-- Concatenation of $d_1 \in (R^\times)^M$ and $d_2 \in (R^\times)^N$ into $(R^\times)^{M + N}$. -/
def appendUnitTuple {M N : ℕ} (d₁ : Fin M → Rˣ) (d₂ : Fin N → Rˣ) : Fin (M + N) → Rˣ :=
  fun r ↦ Sum.elim d₁ d₂ (finSumFinEquiv.symm r)
theorem blockDirectSumGL_diagonalGL (M N : ℕ) (d₁ : Fin M → Rˣ) (d₂ : Fin N → Rˣ) :
    blockDirectSumGL M N (diagonalGL M d₁, diagonalGL N d₂) =
      diagonalGL (M + N) (appendUnitTuple d₁ d₂) := by
  refine Units.ext (Matrix.ext fun r s ↦ ?_)
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective s
  rw [val_blockDirectSumGL, blockDirectSumRingHom_apply_finSumFinEquiv, val_diagonalGL,
    val_diagonalGL, val_diagonalGL]
  by_cases huv : u = v
  · subst huv
    exact u.casesOn (fun _ ↦ by simp [appendUnitTuple]) fun _ ↦ by simp [appendUnitTuple]
  · rw [Matrix.diagonal_apply_ne _ fun h ↦ huv (finSumFinEquiv.injective h)]
    rcases u with uL | uR
    · rcases v with vL | vR
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ fun h ↦ huv (congr_arg _ h)]
      · rfl
    · rcases v with vL | vR
      · rfl
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ fun h ↦ huv (congr_arg _ h)]
theorem stabilizeGL_diagonalGL (N : ℕ) (d : Fin N → Rˣ) :
    stabilizeGL N (diagonalGL N d) = diagonalGL (N + 1) (padUnitTuple d) := by
  change blockDirectSumGL N 1 (diagonalGL N d, 1) = diagonalGL (N + 1) (padUnitTuple d)
  rw [← (diagonalGL (R := R) 1).map_one]
  exact blockDirectSumGL_diagonalGL N 1 d 1
end MatrixStabilization
/-! ### Section 2: Cyclotomic-Twisted Mod-$p^m$ One-Cocycles and Level Reduction -/
section TwistedCocycles
/-- Weight-$i$ $\chi$-twisted mod-$p^m$ $1$-cocycle in $Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$. -/
structure TwistedOneCocycle (G : Type*) [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) where
  /-- Underlying cochain map $G \to \mathbb{Z}/p^m\mathbb{Z}$. -/
  toFun : G → ZMod (p ^ m)
  /-- Twisted $1$-cocycle identity $c(gh) = c(g) + \chi(g)^i c(h)$. -/
  map_mul_twisted' : ∀ g h : G,
    toFun (g * h) = toFun g + ((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * toFun h
namespace TwistedOneCocycle
variable {G : Type*} [Group G] {p m : ℕ} {χ : G →* (ZMod (p ^ m))ˣ} {i : ℕ}
/-- `FunLike` coercion of `TwistedOneCocycle` to $G \to \mathbb{Z}/p^m\mathbb{Z}$. -/
scoped instance instFunLikeTwistedOneCocycle :
    FunLike (TwistedOneCocycle G χ i) G (ZMod (p ^ m)) where
  coe c := c.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
@[scoped simp] lemma mk_apply (f : G → ZMod (p ^ m))
    (hf : ∀ g h : G, f (g * h) = f g + ((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * f h)
    (g : G) : (⟨f, hf⟩ : TwistedOneCocycle G χ i) g = f g := rfl
@[scoped ext] lemma ext {c₁ c₂ : TwistedOneCocycle G χ i} (h : ∀ g : G, c₁ g = c₂ g) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h
lemma map_mul_twisted (c : TwistedOneCocycle G χ i) (g h : G) :
    c (g * h) = c g + ((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * c h := c.map_mul_twisted' g h
@[scoped simp] lemma map_one (c : TwistedOneCocycle G χ i) : c 1 = 0 := by
  simpa using (c.map_mul_twisted 1 1).symm
/-- Pointwise abelian group structure on `TwistedOneCocycle G χ i`. -/
scoped instance instAddCommGroupTwistedOneCocycle : AddCommGroup (TwistedOneCocycle G χ i) where
  zero := ⟨0, fun _ _ ↦ by simp⟩
  add c₁ c₂ := ⟨fun g ↦ c₁ g + c₂ g, fun g h ↦ by
    linear_combination c₁.map_mul_twisted g h + c₂.map_mul_twisted g h⟩
  neg c := ⟨fun g ↦ -c g, fun g h ↦ by linear_combination -c.map_mul_twisted g h⟩
  sub c₁ c₂ := ⟨fun g ↦ c₁ g - c₂ g, fun g h ↦ by
    linear_combination c₁.map_mul_twisted g h - c₂.map_mul_twisted g h⟩
  nsmul n c := ⟨fun g ↦ n • c g, fun g h ↦ by
    simp only [c.map_mul_twisted, nsmul_eq_mul]
    ring⟩
  zsmul n c := ⟨fun g ↦ n • c g, fun g h ↦ by
    simp only [c.map_mul_twisted, zsmul_eq_mul]
    ring⟩
  add_assoc c₁ c₂ c₃ := ext fun g ↦ add_assoc (c₁ g) (c₂ g) (c₃ g)
  zero_add c := ext fun g ↦ zero_add (c g)
  add_zero c := ext fun g ↦ add_zero (c g)
  nsmul_zero c := ext fun g ↦ zero_nsmul (c g)
  nsmul_succ n c := ext fun g ↦ succ_nsmul (c g) n
  sub_eq_add_neg c₁ c₂ := ext fun g ↦ sub_eq_add_neg (c₁ g) (c₂ g)
  zsmul_zero' c := ext fun g ↦ zero_zsmul (c g)
  zsmul_succ' n c := ext fun g ↦ SubNegMonoid.zsmul_succ' n (c g)
  zsmul_neg' n c := ext fun g ↦ SubNegMonoid.zsmul_neg' n (c g)
  neg_add_cancel c := ext fun g ↦ neg_add_cancel (c g)
  add_comm c₁ c₂ := ext fun g ↦ add_comm (c₁ g) (c₂ g)
@[scoped simp] lemma zero_apply (g : G) : (0 : TwistedOneCocycle G χ i) g = 0 := rfl
@[scoped simp]
lemma add_apply (c₁ c₂ : TwistedOneCocycle G χ i) (g : G) : (c₁ + c₂) g = c₁ g + c₂ g := rfl
@[scoped simp] lemma neg_apply (c : TwistedOneCocycle G χ i) (g : G) : (-c) g = -c g := rfl
@[scoped simp]
lemma sub_apply (c₁ c₂ : TwistedOneCocycle G χ i) (g : G) : (c₁ - c₂) g = c₁ g - c₂ g := rfl
@[scoped simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → TwistedOneCocycle G χ i) (g : G) :
    (∑ j ∈ s, f j) g = ∑ j ∈ s, f j g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- Module structure over $\mathbb{Z}/p^m\mathbb{Z}$ on `TwistedOneCocycle G χ i`. -/
scoped instance instModuleTwistedOneCocycle : Module (ZMod (p ^ m)) (TwistedOneCocycle G χ i) where
  smul r c := ⟨fun g ↦ r * c g, fun g h ↦ by linear_combination r * c.map_mul_twisted g h⟩
  one_smul c := ext fun g ↦ one_mul (c g)
  mul_smul r s c := ext fun g ↦ mul_assoc r s (c g)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r c₁ c₂ := ext fun g ↦ mul_add r (c₁ g) (c₂ g)
  add_smul r s c := ext fun g ↦ add_mul r s (c g)
  zero_smul c := ext fun g ↦ zero_mul (c g)
@[scoped simp] lemma smul_apply (r : ZMod (p ^ m)) (c : TwistedOneCocycle G χ i) (g : G) :
    (r • c) g = r * c g := rfl
end TwistedOneCocycle
open scoped TwistedOneCocycle
/-- Principal weight-$i$ $\chi$-twisted $1$-coboundary $b_a(g) = (\chi(g)^i - 1) a$. -/
def twistedCoboundary {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (a : ZMod (p ^ m)) : TwistedOneCocycle G χ i where
  toFun g := (((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * a
  map_mul_twisted' g h := by
    simp only [map_mul, mul_pow, Units.val_mul]
    ring
@[scoped simp] lemma twistedCoboundary_apply {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (a : ZMod (p ^ m)) (g : G) :
    twistedCoboundary χ i a g = (((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * a := rfl
/-- Predicate asserting that $c$ is a principal twisted $1$-coboundary. -/
def IsTwistedCoboundary {G : Type*} [Group G] {p m : ℕ} {χ : G →* (ZMod (p ^ m))ˣ} {i : ℕ}
    (c : TwistedOneCocycle G χ i) : Prop := ∃ a : ZMod (p ^ m), twistedCoboundary χ i a = c
/-- Submodule $B^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i))$ of principal twisted $1$-coboundaries. -/
def twistedCoboundarySubmodule (G : Type*) [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) : Submodule (ZMod (p ^ m)) (TwistedOneCocycle G χ i) :=
  LinearMap.range
    ({ toFun := twistedCoboundary χ i
       map_add' := fun _ _ ↦ TwistedOneCocycle.ext fun _ ↦ by simp [mul_add]
       map_smul' := fun _ _ ↦ TwistedOneCocycle.ext fun _ ↦ by
         simp only [TwistedOneCocycle.smul_apply, twistedCoboundary_apply, smul_eq_mul,
           RingHom.id_apply]
         ring } : ZMod (p ^ m) →ₗ[ZMod (p ^ m)] TwistedOneCocycle G χ i)
/-- Twisted degree-$1$ cohomology module $H^1(G, (\mathbb{Z}/p^m\mathbb{Z})(i)) = Z^1 / B^1$. -/
abbrev TwistedH1 (G : Type*) [Group G] {p m : ℕ} (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) : Type _ :=
  TwistedOneCocycle G χ i ⧸ twistedCoboundarySubmodule G χ i
/-- Canonical cohomology class projection $Z^1 \to H^1$. -/
def twistedH1Mk {G : Type*} [Group G] {p m : ℕ} (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) :
    TwistedOneCocycle G χ i →ₗ[ZMod (p ^ m)] TwistedH1 G χ i :=
  Submodule.mkQ (twistedCoboundarySubmodule G χ i)
theorem twistedH1Mk_eq_iff_sub_mem {G : Type*} [Group G] {p m : ℕ}
    {χ : G →* (ZMod (p ^ m))ˣ} {i : ℕ} (c₁ c₂ : TwistedOneCocycle G χ i) :
    twistedH1Mk χ i c₁ = twistedH1Mk χ i c₂ ↔ IsTwistedCoboundary (c₁ - c₂) := by
  rw [twistedH1Mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    twistedCoboundarySubmodule, LinearMap.mem_range]
  rfl
@[scoped simp] lemma twistedH1Mk_twistedCoboundary {G : Type*} [Group G] {p m : ℕ}
    (χ : G →* (ZMod (p ^ m))ˣ) (i : ℕ) (a : ZMod (p ^ m)) :
    twistedH1Mk χ i (twistedCoboundary χ i a) = 0 := by
  rw [← map_zero (twistedH1Mk χ i), twistedH1Mk_eq_iff_sub_mem, sub_zero]
  exact ⟨a, rfl⟩
/-- Canonical mod-$p^m$ reduction $\mathbb{Z}/p^{m'}\mathbb{Z} \to \mathbb{Z}/p^m\mathbb{Z}$. -/
def modPowRingHom (p : ℕ) {m m' : ℕ} (hm : m ≤ m') : ZMod (p ^ m') →+* ZMod (p ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow p hm) (ZMod (p ^ m))
/-- Reduction of a mod-$p^{m'}$ cyclotomic character to level $m \le m'$. -/
def reduceCyclotomic (p : ℕ) {m m' : ℕ} (hm : m ≤ m') {G : Type*} [Group G]
    (χ' : G →* (ZMod (p ^ m'))ˣ) : G →* (ZMod (p ^ m))ˣ :=
  (Units.map (modPowRingHom p hm).toMonoidHom).comp χ'
@[scoped simp] lemma val_reduceCyclotomic_apply (p : ℕ) {m m' : ℕ} (hm : m ≤ m') {G : Type*} [Group
    G] (χ' : G →* (ZMod (p ^ m'))ˣ) (g : G) :
    ((reduceCyclotomic p hm χ' g : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
      modPowRingHom p hm ((χ' g : (ZMod (p ^ m'))ˣ) : ZMod (p ^ m')) := rfl
/-- Coefficient reduction of a `TwistedOneCocycle` from level $m'$ to level $m \le m'$. -/
def TwistedOneCocycle.reduceLevel {G : Type*} [Group G] {p m m' i : ℕ} (hm : m ≤ m')
    {χ' : G →* (ZMod (p ^ m'))ˣ} (c : TwistedOneCocycle G χ' i) :
    TwistedOneCocycle G (reduceCyclotomic p hm χ') i where
  toFun g := modPowRingHom p hm (c g)
  map_mul_twisted' g h := by
    rw [c.map_mul_twisted, map_add, map_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      map_pow, val_reduceCyclotomic_apply]
@[scoped simp] lemma TwistedOneCocycle.reduceLevel_apply {G : Type*} [Group G] {p m m' i : ℕ} (hm :
    m ≤ m') {χ' : G →* (ZMod (p ^ m'))ˣ} (c : TwistedOneCocycle G χ' i) (g : G) :
    c.reduceLevel hm g = modPowRingHom p hm (c g) := rfl
/-- Induced cohomology reduction on `TwistedH1` for $m \le m'$. -/
def reduceTwistedH1 {G : Type*} [Group G] (p : ℕ) {m m' : ℕ} (hm : m ≤ m')
    (χ' : G →* (ZMod (p ^ m'))ˣ) (i : ℕ) :
    TwistedH1 G χ' i →+ TwistedH1 G (reduceCyclotomic p hm χ') i :=
  QuotientAddGroup.lift (twistedCoboundarySubmodule G χ' i).toAddSubgroup
    ((twistedH1Mk (reduceCyclotomic p hm χ') i).toAddMonoidHom.comp
      { toFun := fun c ↦ c.reduceLevel hm
        map_zero' := TwistedOneCocycle.ext fun _ ↦ by simp
        map_add' := fun _ _ ↦ TwistedOneCocycle.ext fun _ ↦ by simp })
    (by
      intro c hc
      rw [Submodule.mem_toAddSubgroup, twistedCoboundarySubmodule, LinearMap.mem_range] at hc
      rcases hc with ⟨a, rfl⟩
      have hCob : (twistedCoboundary χ' i a).reduceLevel hm =
          twistedCoboundary (reduceCyclotomic p hm χ') i (modPowRingHom p hm a) :=
        TwistedOneCocycle.ext fun _ ↦ by simp [twistedCoboundary_apply, Units.val_pow_eq_pow_val]
      change twistedH1Mk (reduceCyclotomic p hm χ') i
        ((twistedCoboundary χ' i a).reduceLevel hm) = 0
      rw [hCob, twistedH1Mk_twistedCoboundary])
@[scoped simp] lemma reduceTwistedH1_mk {G : Type*} [Group G] (p : ℕ) {m m' : ℕ} (hm : m ≤ m')
    (χ' : G →* (ZMod (p ^ m'))ˣ) (i : ℕ) (c : TwistedOneCocycle G χ' i) :
    reduceTwistedH1 p hm χ' i (twistedH1Mk χ' i c) =
      twistedH1Mk (reduceCyclotomic p hm χ') i (c.reduceLevel hm) := rfl
/-- Additive equivalence on `TwistedH1` induced by equality of cyclotomic characters. -/
def castTwistedH1 {G : Type*} [Group G] {p m i : ℕ} {χ₁ χ₂ : G →* (ZMod (p ^ m))ˣ}
    (hχ : χ₁ = χ₂) : TwistedH1 G χ₁ i ≃+ TwistedH1 G χ₂ i := hχ ▸ AddEquiv.refl _
lemma reduceCyclotomic_comp (p : ℕ) {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    {G : Type*} [Group G] (χ₃ : G →* (ZMod (p ^ m₃))ˣ) :
    reduceCyclotomic p h₁₂ (reduceCyclotomic p h₂₃ χ₃) =
      reduceCyclotomic p (h₁₂.trans h₂₃) χ₃ := by
  ext g
  have hR : (modPowRingHom p h₁₂).comp (modPowRingHom p h₂₃) = modPowRingHom p (h₁₂.trans h₂₃) :=
    Subsingleton.elim _ _
  exact congr_fun (congr_arg DFunLike.coe hR) (χ₃ g).val
private lemma castTwistedH1_mk_eq {G : Type*} [Group G] {p m i : ℕ}
    {χ₁ χ₂ : G →* (ZMod (p ^ m))ˣ} (hχ : χ₁ = χ₂)
    (c₁ : TwistedOneCocycle G χ₁ i) (c₂ : TwistedOneCocycle G χ₂ i) (hFun : ∀ g : G, c₁ g = c₂ g) :
    castTwistedH1 hχ (twistedH1Mk χ₁ i c₁) = twistedH1Mk χ₂ i c₂ := by
  subst hχ
  rcases TwistedOneCocycle.ext hFun with rfl
  rfl
theorem reduceTwistedH1_comp {G : Type*} [Group G] (p : ℕ) {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (χ₃ : G →* (ZMod (p ^ m₃))ˣ) (i : ℕ)
    (α : TwistedH1 G χ₃ i) :
    castTwistedH1 (reduceCyclotomic_comp p h₁₂ h₂₃ χ₃)
      (reduceTwistedH1 p h₁₂ (reduceCyclotomic p h₂₃ χ₃) i (reduceTwistedH1 p h₂₃ χ₃ i α)) =
      reduceTwistedH1 p (h₁₂.trans h₂₃) χ₃ i α := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ α
  change castTwistedH1 (reduceCyclotomic_comp p h₁₂ h₂₃ χ₃)
      (reduceTwistedH1 p h₁₂ (reduceCyclotomic p h₂₃ χ₃) i
        (reduceTwistedH1 p h₂₃ χ₃ i (twistedH1Mk χ₃ i c))) =
    reduceTwistedH1 p (h₁₂.trans h₂₃) χ₃ i (twistedH1Mk χ₃ i c)
  rw [reduceTwistedH1_mk, reduceTwistedH1_mk, reduceTwistedH1_mk]
  refine castTwistedH1_mk_eq _ _ _ fun g ↦ ?_
  have hR : (modPowRingHom p h₁₂).comp (modPowRingHom p h₂₃) = modPowRingHom p (h₁₂.trans h₂₃) :=
    Subsingleton.elim _ _
  exact congr_fun (congr_arg DFunLike.coe hR) (c g)
/-- Affine Borel element `(shift, scale)` over `ZMod n` for geometric cocycle summation. -/
@[scoped ext] structure BorelAffineElem (n : ℕ) where
  /-- Translation coordinate in `ZMod n`. -/
  shift : ZMod n
  /-- Multiplicative scaling unit in `(ZMod n)ˣ`. -/
  scale : (ZMod n)ˣ
/-- Semidirect `Group` structure on `BorelAffineElem n`. -/
scoped instance instGroupBorelAffineElem (n : ℕ) : Group (BorelAffineElem n) where
  mul p q := ⟨p.shift + p.scale.val * q.shift, p.scale * q.scale⟩
  one := ⟨0, 1⟩
  inv p := ⟨-(p.scale⁻¹.val * p.shift), p.scale⁻¹⟩
  mul_assoc a b c := BorelAffineElem.ext (by
    change (a.shift + a.scale.val * b.shift) + (a.scale * b.scale).val * c.shift =
      a.shift + a.scale.val * (b.shift + b.scale.val * c.shift)
    rw [Units.val_mul]
    ring) (mul_assoc a.scale b.scale c.scale)
  one_mul a := BorelAffineElem.ext (by
    change 0 + (1 : (ZMod n)ˣ).val * a.shift = a.shift
    simp) (one_mul a.scale)
  mul_one a := BorelAffineElem.ext (by
    change a.shift + a.scale.val * 0 = a.shift
    simp) (mul_one a.scale)
  inv_mul_cancel a := BorelAffineElem.ext (neg_add_cancel _) (inv_mul_cancel a.scale)
private def borelScaleHom (n : ℕ) : BorelAffineElem n →* (ZMod n)ˣ where
  toFun p := p.scale
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Cyclotomic geometric sum $\sum_{j = 0}^{k - 1} u^j x$ extended to $a \in \mathbb{Z}$. -/
def intGeomSum {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) : ℤ → ZMod n
  | Int.ofNat k => (∑ j ∈ Finset.range k, (u ^ j).val) * x
  | Int.negSucc k =>
    -(((u ^ (k + 1))⁻¹).val * ((∑ j ∈ Finset.range (k + 1), (u ^ j).val) * x))
private lemma borel_pow_eq {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) (k : ℕ) :
    (⟨x, u⟩ : BorelAffineElem n) ^ k = ⟨(∑ j ∈ Finset.range k, (u ^ j).val) * x, u ^ k⟩ := by
  induction k with
  | zero =>
    refine BorelAffineElem.ext ?_ (pow_zero u).symm
    change (0 : ZMod n) = (∑ j ∈ Finset.range 0, (u ^ j).val) * x
    simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine BorelAffineElem.ext ?_ (pow_succ u k).symm
    change (∑ j ∈ Finset.range k, (u ^ j).val) * x + (u ^ k).val * x =
      (∑ j ∈ Finset.range (k + 1), (u ^ j).val) * x
    rw [Finset.sum_range_succ, add_mul]
private lemma borel_zpow_shift_eq {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) (a : ℤ) :
    ((⟨x, u⟩ : BorelAffineElem n) ^ a).shift = intGeomSum u x a := by
  cases a with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, borel_pow_eq]
    rfl
  | negSucc k =>
    rw [zpow_negSucc, borel_pow_eq]
    rfl
/-- Universal weight-$i$ $\chi$-twisted $1$-cocycle on `Multiplicative ℤ` sending $1 \mapsto x$. -/
def intTwistedCocycle {p m : ℕ} (χ : Multiplicative ℤ →* (ZMod (p ^ m))ˣ) (i : ℕ)
    (x : ZMod (p ^ m)) : TwistedOneCocycle (Multiplicative ℤ) χ i where
  toFun g := intGeomSum (χ (Multiplicative.ofAdd 1) ^ i) x (Multiplicative.toAdd g)
  map_mul_twisted' g h := by
    set u := χ (Multiplicative.ofAdd 1) ^ i
    set M₀ : BorelAffineElem (p ^ m) := ⟨x, u⟩
    set a := Multiplicative.toAdd g
    set b := Multiplicative.toAdd h
    rw [toAdd_mul, ← borel_zpow_shift_eq u x (a + b), ← borel_zpow_shift_eq u x a,
      ← borel_zpow_shift_eq u x b, zpow_add]
    change (M₀ ^ a).shift + (M₀ ^ a).scale.val * (M₀ ^ b).shift =
      (M₀ ^ a).shift + ((χ g ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * (M₀ ^ b).shift
    have hScale : (M₀ ^ a).scale = u ^ a := (borelScaleHom (p ^ m)).map_zpow M₀ a
    have hg : g = Multiplicative.ofAdd 1 ^ a := by
      change g = Multiplicative.ofAdd (a • (1 : ℤ))
      simp [a]
    rw [hScale, hg, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm a (i : ℤ), zpow_mul,
      zpow_natCast]
@[scoped simp] theorem intTwistedCocycle_ofAdd_one {p m : ℕ} (χ : Multiplicative ℤ →* (ZMod (p ^
    m))ˣ) (i : ℕ) (x : ZMod (p ^ m)) : intTwistedCocycle χ i x (Multiplicative.ofAdd 1) = x := by
  change intGeomSum (χ (Multiplicative.ofAdd 1) ^ i) x (Int.ofNat 1) = x
  simp [intGeomSum]
end TwistedCocycles
open scoped TwistedOneCocycle
/-! ### Section 3: Split-Torus Kummer Pullback and the Degree-One Whitney Law -/
section SplitTorusKummer
/-- Kummer cocycle homomorphism $\kappa : R^\times \to Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(r))$. -/
structure KummerCocycleHom (G : Type*) [Group G] (R : Type*) [CommRing R]
    (p m r : ℕ) (χ : G →* (ZMod (p ^ m))ˣ) where
  /-- Underlying map $R^\times \to Z^1(G, (\mathbb{Z}/p^m\mathbb{Z})(r))$. -/
  toFun : Rˣ → TwistedOneCocycle G χ r
  /-- Multiplicative-to-additive law $\kappa(uv) = \kappa(u) + \kappa(v)$. -/
  map_mul' : ∀ u v : Rˣ, toFun (u * v) = toFun u + toFun v
namespace KummerCocycleHom
variable {G R : Type*} [Group G] [CommRing R] {p m r : ℕ} {χ : G →* (ZMod (p ^ m))ˣ}
/-- `FunLike` coercion of `KummerCocycleHom` to `Rˣ → TwistedOneCocycle G χ r`. -/
scoped instance instFunLikeKummerCocycleHom : FunLike (KummerCocycleHom G R p m r χ) Rˣ
    (TwistedOneCocycle G χ r) where
  coe κ := κ.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
@[scoped ext] lemma ext {κ₁ κ₂ : KummerCocycleHom G R p m r χ}
    (h : ∀ u : Rˣ, κ₁ u = κ₂ u) : κ₁ = κ₂ := DFunLike.ext κ₁ κ₂ h
@[scoped simp]
lemma map_mul (κ : KummerCocycleHom G R p m r χ) (u v : Rˣ) : κ (u * v) = κ u + κ v :=
  κ.map_mul' u v
@[scoped simp] lemma map_one (κ : KummerCocycleHom G R p m r χ) : κ 1 = 0 := by
  simpa using (congr_arg (fun c ↦ c - κ 1) (κ.map_mul 1 1)).symm
@[scoped simp] lemma map_pow (κ : KummerCocycleHom G R p m r χ) (u : Rˣ) (k : ℕ) :
    κ (u ^ k) = k • κ u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, κ.map_mul, ih, succ_nsmul]
lemma map_prod {ι : Type*} (κ : KummerCocycleHom G R p m r χ) (s : Finset ι) (f : ι → Rˣ) :
    κ (∏ j ∈ s, f j) = ∑ j ∈ s, κ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, κ.map_mul, ih, Finset.sum_insert ha]
/-- Mod-$p^{m_0}$ level reduction of a `KummerCocycleHom` along $m_0 \le m$. -/
def reduceLevel {m₀ : ℕ} (hm : m₀ ≤ m) (κ : KummerCocycleHom G R p m r χ) :
    KummerCocycleHom G R p m₀ r (reduceCyclotomic p hm χ) where
  toFun u := (κ u).reduceLevel hm
  map_mul' u v := TwistedOneCocycle.ext fun _ ↦ by simp [κ.map_mul]
@[scoped simp] lemma reduceLevel_apply {m₀ : ℕ} (hm : m₀ ≤ m) (κ : KummerCocycleHom G R p m r χ)
    (u : Rˣ) : κ.reduceLevel hm u = (κ u).reduceLevel hm := rfl
end KummerCocycleHom
open scoped KummerCocycleHom
section TorusPullbackLaws
variable {Γ G R : Type*} [Group Γ] [Group G] [CommRing R] {p m r : ℕ} {χ : G →* (ZMod (p ^ m))ˣ}
/-- Unit-padded stabilization of $\rho : \Gamma \to (R^\times)^N$ to $(R^\times)^{N + 1}$. -/
def stabilizeDiagRep (N : ℕ) (ρ : Γ →* (Fin N → Rˣ)) : Γ →* (Fin (N + 1) → Rˣ) where
  toFun γ := padUnitTuple (ρ γ)
  map_one' := funext fun j ↦ by
    simp only [padUnitTuple, map_one, Pi.one_apply]
    rcases finSumFinEquiv.symm j with _ | _
    · rfl
    · rfl
  map_mul' _ _ := funext fun j ↦ by
    simp only [padUnitTuple, map_mul, Pi.mul_apply]
    rcases finSumFinEquiv.symm j with _ | _
    · rfl
    · simp
/-- Direct sum concatenation of diagonal torus representations into $(R^\times)^{M + N}$. -/
def directSumDiagRep (M N : ℕ) (ρ₁ : Γ →* (Fin M → Rˣ)) (ρ₂ : Γ →* (Fin N → Rˣ)) :
    Γ →* (Fin (M + N) → Rˣ) where
  toFun γ := appendUnitTuple (ρ₁ γ) (ρ₂ γ)
  map_one' := funext fun j ↦ by
    simp only [appendUnitTuple, map_one, Pi.one_apply]
    rcases finSumFinEquiv.symm j with _ | _
    · rfl
    · rfl
  map_mul' _ _ := funext fun j ↦ by
    simp only [appendUnitTuple, map_mul, Pi.mul_apply]
    rcases finSumFinEquiv.symm j with _ | _
    · rfl
    · rfl
/-- Weyl-group $S_N$ coordinate permutation of a diagonal torus representation. -/
def permConjDiagRep {N : ℕ} (σ : Equiv.Perm (Fin N)) (ρ : Γ →* (Fin N → Rˣ)) :
    Γ →* (Fin N → Rˣ) where
  toFun γ j := ρ γ (σ.symm j)
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp
/-- Split-torus Newton--Chern $1$-cocycle attached to $\kappa$, weight $i$, and $d$. -/
def newtonChernTorus {N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ) (d : Fin N → Rˣ) :
    TwistedOneCocycle G χ r := ∑ j : Fin N, κ (d j ^ i)
/-- Pullback of the $i$-th split-torus Newton--Chern $1$-cocycle along $\rho$. -/
def newtonChernCocycle {N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ)
    (ρ : Γ →* (Fin N → Rˣ)) (γ : Γ) : TwistedOneCocycle G χ r := newtonChernTorus κ i (ρ γ)
@[scoped simp] lemma newtonChernCocycle_apply {N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ)
    (ρ : Γ →* (Fin N → Rˣ)) (γ : Γ) (g : G) :
    newtonChernCocycle κ i ρ γ g = ∑ j : Fin N, κ (ρ γ j ^ i) g := by
  simp [newtonChernCocycle, newtonChernTorus]
theorem newtonChernCocycle_map_mul_twisted {N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ)
    (ρ : Γ →* (Fin N → Rˣ)) (γ : Γ) (g h : G) :
    newtonChernCocycle κ i ρ γ (g * h) =
      newtonChernCocycle κ i ρ γ g +
        ((χ g ^ r : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * newtonChernCocycle κ i ρ γ h :=
  (newtonChernCocycle κ i ρ γ).map_mul_twisted g h
theorem newtonChernCocycle_rep_mul {N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ)
    (ρ : Γ →* (Fin N → Rˣ)) (γ₁ γ₂ : Γ) :
    newtonChernCocycle κ i ρ (γ₁ * γ₂) =
      newtonChernCocycle κ i ρ γ₁ + newtonChernCocycle κ i ρ γ₂ :=
  TwistedOneCocycle.ext fun _ ↦ by
    simp only [newtonChernCocycle_apply, TwistedOneCocycle.add_apply, map_mul, Pi.mul_apply,
      mul_pow, κ.map_mul, ← Finset.sum_add_distrib]
@[scoped simp] theorem newtonChernCocycle_stabilizeDiagRep {N : ℕ} (κ : KummerCocycleHom G R p m r
    χ) (i : ℕ) (ρ : Γ →* (Fin N → Rˣ)) :
    newtonChernCocycle κ i (stabilizeDiagRep N ρ) = newtonChernCocycle κ i ρ := by
  funext γ
  ext g
  simp only [newtonChernCocycle_apply, stabilizeDiagRep, MonoidHom.coe_mk, OneHom.coe_mk,
    padUnitTuple]
  rw [← finSumFinEquiv.sum_comp]
  simp
theorem newtonChernCocycle_directSumDiagRep {M N : ℕ} (κ : KummerCocycleHom G R p m r χ) (i : ℕ)
    (ρ₁ : Γ →* (Fin M → Rˣ)) (ρ₂ : Γ →* (Fin N → Rˣ)) :
    newtonChernCocycle κ i (directSumDiagRep M N ρ₁ ρ₂) =
      newtonChernCocycle κ i ρ₁ + newtonChernCocycle κ i ρ₂ := by
  funext γ
  ext g
  simp only [newtonChernCocycle_apply, directSumDiagRep, MonoidHom.coe_mk, OneHom.coe_mk,
    appendUnitTuple, Pi.add_apply, TwistedOneCocycle.add_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp
@[scoped simp] theorem newtonChernCocycle_permConjDiagRep {N : ℕ} (κ : KummerCocycleHom G R p m r χ)
    (i : ℕ) (σ : Equiv.Perm (Fin N)) (ρ : Γ →* (Fin N → Rˣ)) :
    newtonChernCocycle κ i (permConjDiagRep σ ρ) = newtonChernCocycle κ i ρ := by
  funext γ
  ext g
  simp only [newtonChernCocycle_apply, permConjDiagRep, MonoidHom.coe_mk, OneHom.coe_mk]
  exact σ.symm.sum_comp fun j ↦ κ (ρ γ j ^ i) g
theorem newtonChernCocycle_weight_one_eq_det {N : ℕ} (κ : KummerCocycleHom G R p m r χ)
    (ρ : Γ →* (Fin N → Rˣ)) (γ : Γ) :
    newtonChernCocycle κ 1 ρ γ = κ (GeneralLinearGroup.det (diagonalGL N (ρ γ))) := by
  rw [det_diagonalGL, detDiag_apply, κ.map_prod]
  simp [newtonChernCocycle, newtonChernTorus]
theorem newtonChernCocycle_reduceLevel {m₀ N : ℕ} (hm : m₀ ≤ m) (κ : KummerCocycleHom G R p m r χ)
    (i : ℕ) (ρ : Γ →* (Fin N → Rˣ)) (γ : Γ) :
    newtonChernCocycle (κ.reduceLevel hm) i ρ γ = (newtonChernCocycle κ i ρ γ).reduceLevel hm :=
  TwistedOneCocycle.ext fun _ ↦ by
    rw [TwistedOneCocycle.reduceLevel_apply, newtonChernCocycle_apply, newtonChernCocycle_apply,
      map_sum]
    rfl
end TorusPullbackLaws
end SplitTorusKummer
open scoped KummerCocycleHom
/-! ### Section 4: Equivariant $\mathrm{GL}_N$ Chern Cocycles and Stable Classes -/
section EquivariantGLChern
/-- Upper-left matrix stabilization of $\rho : G \to \mathrm{GL}_N(R)$. -/
def stabilizeRep {G R : Type*} [Group G] [CommRing R] (N : ℕ) (ρ : G →* GL (Fin N) R) :
    G →* GL (Fin (N + 1)) R := (stabilizeGL N).comp ρ
/-- Iterated stabilization of $\rho : G \to \mathrm{GL}_N(R)$ into $\mathrm{GL}_{N + k}(R)$. -/
def stabilizeRepIter {G R : Type*} [Group G] [CommRing R] (N k : ℕ) (ρ : G →* GL (Fin N) R) :
    G →* GL (Fin (N + k)) R := (stabilizeGLIter N k).comp ρ
/-- Block direct sum of $\rho_1 : G \to \mathrm{GL}_M(R)$ and $\rho_2 : G \to \mathrm{GL}_N(R)$. -/
def directSumRep {G R : Type*} [Group G] [CommRing R] {M N : ℕ}
    (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R) : G →* GL (Fin (M + N)) R :=
  (blockDirectSumGL M N).comp (MonoidHom.prod ρ₁ ρ₂)
/-- Conjugation of $\rho : G \to \mathrm{GL}_N(R)$ by $P \in \mathrm{GL}_N(R)$. -/
def conjRep {G R : Type*} [Group G] [CommRing R] {N : ℕ}
    (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R) : G →* GL (Fin N) R :=
  (MulAut.conj P).toMonoidHom.comp ρ
@[scoped simp] lemma conjRep_apply {G R : Type*} [Group G] [CommRing R] {N : ℕ}
    (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R) (g : G) : conjRep P ρ g = P * ρ g * P⁻¹ := rfl
/-- Universal equivariant mod-$p^m$ Chern $1$-cocycle scheme of weight $i$. -/
structure EquivariantChernCocycle (G : Type*) [Group G] (R : Type*) [CommRing R] (p m i : ℕ) where
  /-- Mod-$p^m$ cyclotomic character $\chi : G \to (\mathbb{Z}/p^m\mathbb{Z})^\times$. -/
  cyclotomic : G →* (ZMod (p ^ m))ˣ
  /-- Family of weight-$i$ twisted $1$-cocycle maps on $\mathrm{GL}_N(R)$-representations. -/
  cocycle : ∀ N : ℕ, (G →* GL (Fin N) R) → TwistedOneCocycle G cyclotomic i
  /-- Vanishing on trivial representations. -/
  cocycle_trivial : ∀ N : ℕ, cocycle N 1 = 0
  /-- Exact invariance under upper-left matrix stabilization. -/
  stabilize_invariant : ∀ (N : ℕ) (ρ : G →* GL (Fin N) R),
    cocycle (N + 1) (stabilizeRep N ρ) = cocycle N ρ
  /-- Degree-$1$ Whitney direct-sum additivity across `blockDirectSumGL`. -/
  directSum_additive : ∀ {M N : ℕ} (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R),
    cocycle (M + N) (directSumRep ρ₁ ρ₂) = cocycle M ρ₁ + cocycle N ρ₂
  /-- Conjugating a representation shifts the cocycle by a twisted $1$-coboundary. -/
  conj_coboundary : ∀ {N : ℕ} (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R),
    IsTwistedCoboundary (cocycle N (conjRep P ρ) - cocycle N ρ)
/-- Stabilized $\mathrm{GL}_\infty$-compatible mod-$p^m$ Chern class homomorphism into $H^1$. -/
structure StableChernClassHom (G : Type*) [Group G] (R : Type*) [CommRing R] (p m i : ℕ) where
  /-- Mod-$p^m$ cyclotomic character $\chi : G \to (\mathbb{Z}/p^m\mathbb{Z})^\times$. -/
  cyclotomic : G →* (ZMod (p ^ m))ˣ
  /-- Cohomology class assignment into `TwistedH1`. -/
  chernClass : ∀ N : ℕ, (G →* GL (Fin N) R) → TwistedH1 G cyclotomic i
  /-- Vanishing on trivial representations. -/
  chernClass_trivial : ∀ N : ℕ, chernClass N 1 = 0
  /-- Invariance under upper-left matrix stabilization. -/
  chernClass_stabilize : ∀ (N : ℕ) (ρ : G →* GL (Fin N) R),
    chernClass (N + 1) (stabilizeRep N ρ) = chernClass N ρ
  /-- Degree-$1$ Whitney direct-sum additivity in `TwistedH1`. -/
  chernClass_directSum : ∀ {M N : ℕ} (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R),
    chernClass (M + N) (directSumRep ρ₁ ρ₂) = chernClass M ρ₁ + chernClass N ρ₂
  /-- Strict conjugation invariance in cohomology. -/
  chernClass_conj : ∀ {N : ℕ} (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R),
    chernClass N (conjRep P ρ) = chernClass N ρ
section StableLaws
variable {G R : Type*} [Group G] [CommRing R] {p m m' i : ℕ}
@[scoped simp] theorem EquivariantChernCocycle.cocycle_stabilizeRepIter
    (C : EquivariantChernCocycle G R p m i) (N k : ℕ) (ρ : G →* GL (Fin N) R) :
    C.cocycle (N + k) (stabilizeRepIter N k ρ) = C.cocycle N ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hComp : stabilizeRepIter N (k + 1) ρ = stabilizeRep (N + k) (stabilizeRepIter N k ρ) :=
      MonoidHom.ext fun _ ↦ rfl
    change C.cocycle ((N + k) + 1) (stabilizeRepIter N (k + 1) ρ) = C.cocycle N ρ
    rw [hComp, C.stabilize_invariant, ih]
/-- Canonical descent of an `EquivariantChernCocycle` to a `StableChernClassHom`. -/
def EquivariantChernCocycle.toStableChernClassHom (C : EquivariantChernCocycle G R p m i) :
    StableChernClassHom G R p m i where
  cyclotomic := C.cyclotomic
  chernClass N ρ := twistedH1Mk C.cyclotomic i (C.cocycle N ρ)
  chernClass_trivial N := by rw [C.cocycle_trivial, map_zero]
  chernClass_stabilize N ρ := by rw [C.stabilize_invariant]
  chernClass_directSum ρ₁ ρ₂ := by rw [C.directSum_additive, map_add]
  chernClass_conj P ρ := (twistedH1Mk_eq_iff_sub_mem _ _).mpr (C.conj_coboundary P ρ)
@[scoped simp] theorem StableChernClassHom.chernClass_stabilizeRepIter (S : StableChernClassHom G R
    p m i) (N k : ℕ) (ρ : G →* GL (Fin N) R) :
    S.chernClass (N + k) (stabilizeRepIter N k ρ) = S.chernClass N ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hComp : stabilizeRepIter N (k + 1) ρ = stabilizeRep (N + k) (stabilizeRepIter N k ρ) :=
      MonoidHom.ext fun _ ↦ rfl
    change S.chernClass ((N + k) + 1) (stabilizeRepIter N (k + 1) ρ) = S.chernClass N ρ
    rw [hComp, S.chernClass_stabilize, ih]
theorem StableChernClassHom.chernClass_directSum_comm {M N : ℕ}
    (S : StableChernClassHom G R p m i) (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R) :
    S.chernClass (M + N)
      ((reindexGL (finCongr (Nat.add_comm N M))).toMonoidHom.comp (directSumRep ρ₂ ρ₁)) =
        S.chernClass M ρ₁ + S.chernClass N ρ₂ := by
  have hConj : (reindexGL (finCongr (Nat.add_comm N M))).toMonoidHom.comp (directSumRep ρ₂ ρ₁) =
      conjRep (permGL (blockSwapPerm M N)) (directSumRep ρ₁ ρ₂) :=
    MonoidHom.ext fun g ↦ reindexGL_blockDirectSumGL_comm_eq M N (ρ₁ g) (ρ₂ g)
  rw [hConj, S.chernClass_conj, S.chernClass_directSum]
/-- Mod-$p^m$ level reduction of an `EquivariantChernCocycle` along $m \le m'$. -/
def EquivariantChernCocycle.reduceLevel (hm : m ≤ m') (C : EquivariantChernCocycle G R p m' i) :
    EquivariantChernCocycle G R p m i where
  cyclotomic := reduceCyclotomic p hm C.cyclotomic
  cocycle N ρ := (C.cocycle N ρ).reduceLevel hm
  cocycle_trivial N := TwistedOneCocycle.ext fun _ ↦ by simp [C.cocycle_trivial]
  stabilize_invariant N ρ := TwistedOneCocycle.ext fun _ ↦ by simp [C.stabilize_invariant]
  directSum_additive ρ₁ ρ₂ := TwistedOneCocycle.ext fun _ ↦ by simp [C.directSum_additive]
  conj_coboundary P ρ := by
    obtain ⟨a, ha⟩ := C.conj_coboundary P ρ
    refine ⟨modPowRingHom p hm a, TwistedOneCocycle.ext fun g ↦ ?_⟩
    simpa [Units.val_pow_eq_pow_val] using
      congr_arg (fun c : TwistedOneCocycle G C.cyclotomic i ↦ modPowRingHom p hm (c g)) ha
/-- Mod-$p^m$ level reduction of a `StableChernClassHom` along $m \le m'$. -/
def StableChernClassHom.reduceLevel (hm : m ≤ m') (S : StableChernClassHom G R p m' i) :
    StableChernClassHom G R p m i where
  cyclotomic := reduceCyclotomic p hm S.cyclotomic
  chernClass N ρ := reduceTwistedH1 p hm S.cyclotomic i (S.chernClass N ρ)
  chernClass_trivial N := by rw [S.chernClass_trivial, map_zero]
  chernClass_stabilize N ρ := by rw [S.chernClass_stabilize]
  chernClass_directSum ρ₁ ρ₂ := by rw [S.chernClass_directSum, map_add]
  chernClass_conj P ρ := by rw [S.chernClass_conj]
theorem EquivariantChernCocycle.toStableChernClassHom_reduceLevel (hm : m ≤ m')
    (C : EquivariantChernCocycle G R p m' i) (N : ℕ) (ρ : G →* GL (Fin N) R) :
    (C.reduceLevel hm).toStableChernClassHom.chernClass N ρ =
      (C.toStableChernClassHom.reduceLevel hm).chernClass N ρ := rfl
end StableLaws
open scoped EquivariantChernCocycle StableChernClassHom
/-- Sum of strictly upper-triangular matrix entries $\sum_{r < s} A_{r, s} \in R$. -/
def upperEntrySum {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : R :=
  ∑ r : Fin N, ∑ s : Fin N, if r < s then A r s else 0
@[scoped simp] lemma upperEntrySum_one {R : Type*} [CommRing R] (N : ℕ) :
    upperEntrySum (1 : Matrix (Fin N) (Fin N) R) = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hrs : r < s
  · simp [hrs, Matrix.one_apply_ne (ne_of_lt hrs)]
  · simp [hrs]
lemma upperEntrySum_blockDirectSumRingHom {R : Type*} [CommRing R] (M N : ℕ)
    (A : Matrix (Fin M) (Fin M) R) (B : Matrix (Fin N) (Fin N) R) :
    upperEntrySum (blockDirectSumRingHom M N (A, B)) = upperEntrySum A + upperEntrySum B := by
  unfold upperEntrySum
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hSplit : ∀ u : Fin M ⊕ Fin N,
      (∑ s : Fin (M + N),
          if finSumFinEquiv u < s then blockDirectSumRingHom M N (A, B) (finSumFinEquiv u) s
          else 0) =
        (∑ j : Fin M, if finSumFinEquiv u < finSumFinEquiv (.inl j) then
          blockDirectSumRingHom M N (A, B) (finSumFinEquiv u) (finSumFinEquiv (.inl j)) else 0) +
        (∑ l : Fin N, if finSumFinEquiv u < finSumFinEquiv (.inr l) then
          blockDirectSumRingHom M N (A, B) (finSumFinEquiv u) (finSumFinEquiv (.inr l)) else 0) :=
    fun _ ↦ by rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp_rw [hSplit, Finset.sum_add_distrib]
  have hL : ∀ i j : Fin M, (Fin.castAdd N i < Fin.castAdd N j) ↔ i < j := fun _ _ ↦ Iff.rfl
  have hR : ∀ k l : Fin N, (Fin.natAdd M k < Fin.natAdd M l) ↔ k < l := fun k l ↦ by
    rw [Fin.lt_def, Fin.lt_def]
    simp
  simp [hL, hR]
/-- Gauge twist of an `EquivariantChernCocycle` by the coboundary of `upperEntrySum`. -/
def EquivariantChernCocycle.gaugeTwistUpper {G R : Type*} [Group G] [CommRing R] {p m i : ℕ}
    (C : EquivariantChernCocycle G R p m i) (g₀ : G) (ℓ : R →+ ZMod (p ^ m)) :
    EquivariantChernCocycle G R p m i where
  cyclotomic := C.cyclotomic
  cocycle N ρ := C.cocycle N ρ + twistedCoboundary C.cyclotomic i (ℓ (upperEntrySum (ρ g₀).val))
  cocycle_trivial N := TwistedOneCocycle.ext fun _ ↦ by simp [C.cocycle_trivial]
  stabilize_invariant N ρ := TwistedOneCocycle.ext fun _ ↦ by
    have hStab : upperEntrySum ((stabilizeRep N ρ g₀).val) = upperEntrySum (ρ g₀).val := by
      change upperEntrySum (blockDirectSumRingHom N 1 ((ρ g₀).val, 1)) = upperEntrySum (ρ g₀).val
      rw [upperEntrySum_blockDirectSumRingHom, upperEntrySum_one, add_zero]
    simp [C.stabilize_invariant, hStab]
  directSum_additive ρ₁ ρ₂ := TwistedOneCocycle.ext fun _ ↦ by
    have hDir : upperEntrySum ((directSumRep ρ₁ ρ₂ g₀).val) =
        upperEntrySum (ρ₁ g₀).val + upperEntrySum (ρ₂ g₀).val :=
      upperEntrySum_blockDirectSumRingHom _ _ (ρ₁ g₀).val (ρ₂ g₀).val
    simp only [TwistedOneCocycle.add_apply, C.directSum_additive, hDir, ℓ.map_add,
      twistedCoboundary_apply]
    ring
  conj_coboundary P ρ := by
    obtain ⟨a, ha⟩ := C.conj_coboundary P ρ
    refine ⟨a + ℓ (upperEntrySum (conjRep P ρ g₀).val) - ℓ (upperEntrySum (ρ g₀).val),
      TwistedOneCocycle.ext fun g ↦ ?_⟩
    have hg := congr_arg (fun c : TwistedOneCocycle G C.cyclotomic i ↦ c g) ha
    simp only [TwistedOneCocycle.sub_apply, TwistedOneCocycle.add_apply,
      twistedCoboundary_apply] at hg ⊢
    linear_combination hg
@[scoped simp] theorem EquivariantChernCocycle.gaugeTwistUpper_toStable {G R : Type*} [Group G]
    [CommRing R] {p m i : ℕ} (C : EquivariantChernCocycle G R p m i) (g₀ : G)
    (ℓ : R →+ ZMod (p ^ m)) (N : ℕ) (ρ : G →* GL (Fin N) R) :
    (C.gaugeTwistUpper g₀ ℓ).toStableChernClassHom.chernClass N ρ =
      C.toStableChernClassHom.chernClass N ρ := by
  dsimp only [EquivariantChernCocycle.toStableChernClassHom,
    EquivariantChernCocycle.gaugeTwistUpper]
  rw [map_add, twistedH1Mk_twistedCoboundary, add_zero]
end EquivariantGLChern
open scoped EquivariantChernCocycle StableChernClassHom
/-! ### Section 5: Newton Power Sums, Cartan--Whitney Cross Terms, and Invertibility -/
section SymmetricChernPolynomials
section ChernRootEvaluations
variable {A : Type*} [CommRing A]
/-- Total Chern polynomial $c_t(x) = \prod_{j = 0}^{N - 1} (1 + x_j t) \in A[t]$. -/
def totalChernPoly (N : ℕ) (x : Fin N → A) : A[X] :=
  ∏ j : Fin N, (1 + Polynomial.C (x j) * Polynomial.X)
/-- Evaluation of the $k$-th elementary symmetric polynomial $e_k$ on $x \in A^N$. -/
def elemChernPoly (N k : ℕ) (x : Fin N → A) : A :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin N) A k)
/-- Evaluation of the $k$-th Newton power sum $s_k = \sum_{j = 0}^{N - 1} X_j^k$ on $x \in A^N$. -/
def newtonPowerSum (N k : ℕ) (x : Fin N → A) : A :=
  MvPolynomial.aeval x (MvPolynomial.psum (Fin N) A k)
/-- Zero-padded stabilization of a Chern root tuple $x \in A^N$ to $A^{N + 1}$. -/
def padChernRoots {N : ℕ} (x : Fin N → A) : Fin (N + 1) → A :=
  fun r ↦ Sum.elim x (fun _ ↦ 0) (finSumFinEquiv.symm r)
/-- Direct-sum concatenation of Chern root tuples $x \in A^M$ and $y \in A^N$ into $A^{M + N}$. -/
def appendChernRoots {M N : ℕ} (x : Fin M → A) (y : Fin N → A) : Fin (M + N) → A :=
  fun r ↦ Sum.elim x y (finSumFinEquiv.symm r)
@[scoped simp] lemma newtonPowerSum_eq_sum_pow (N k : ℕ) (x : Fin N → A) :
    newtonPowerSum N k x = ∑ j : Fin N, x j ^ k := by simp [newtonPowerSum, MvPolynomial.psum]
@[scoped simp] lemma elemChernPoly_zero (N : ℕ) (x : Fin N → A) : elemChernPoly N 0 x = 1 := by
  simp [elemChernPoly]
@[scoped simp] lemma elemChernPoly_one (N : ℕ) (x : Fin N → A) :
    elemChernPoly N 1 x = ∑ j : Fin N, x j := by simp [elemChernPoly]
lemma elemChernPoly_eq_sum_powersetCard (N k : ℕ) (x : Fin N → A) :
    elemChernPoly N k x = ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ t, x j := by
  simp [elemChernPoly, MvPolynomial.esymm]
lemma elemChernPoly_of_lt {N k : ℕ} (h : N < k) (x : Fin N → A) : elemChernPoly N k x = 0 := by
  rw [elemChernPoly_eq_sum_powersetCard, Finset.powersetCard_eq_empty.mpr (by simpa using h),
    Finset.sum_empty]
lemma elemChernPoly_self (N : ℕ) (x : Fin N → A) : elemChernPoly N N x = ∏ j : Fin N, x j := by
  rw [elemChernPoly_eq_sum_powersetCard]
  have hSelf : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [hSelf, Finset.sum_singleton]
private lemma coeff_prod_one_add_C_mul_X {ι : Type*} (s : Finset ι) (x : ι → A) (k : ℕ) :
    (∏ j ∈ s, (1 + Polynomial.C (x j) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ j ∈ t, x j := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.prod_empty, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty,
        Polynomial.coeff_one]
      simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases k with
    | zero =>
      rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, Polynomial.coeff_mul,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [ih 0]
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha k]
      have hDisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [Finset.disjoint_left]
        rintro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
      have hInj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset ι)) := fun u hu v hv huv ↦ by
        have hau : a ∉ u := fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
        have hav : a ∉ v := fun h ↦ ha ((Finset.mem_powersetCard.mp hv).1 h)
        simpa [Finset.erase_insert hau, Finset.erase_insert hav] using
          congr_arg (fun w : Finset ι ↦ w.erase a) huv
      rw [Finset.sum_union hDisj, Finset.sum_image hInj]
      have hProd : ∑ u ∈ s.powersetCard k, ∏ j ∈ insert a u, x j =
          x a * ∑ u ∈ s.powersetCard k, ∏ j ∈ u, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦
          Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      rw [hProd, ← ih (k + 1), ← ih k]
      set P : A[X] := ∏ j ∈ s, (1 + Polynomial.C (x j) * Polynomial.X)
      have hRing : (1 + Polynomial.C (x a) * Polynomial.X) * P =
          P + Polynomial.C (x a) * (P * Polynomial.X) := by ring
      rw [hRing, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
@[scoped simp] lemma coeff_totalChernPoly (N k : ℕ) (x : Fin N → A) :
    (totalChernPoly N x).coeff k = elemChernPoly N k x := by
  rw [totalChernPoly, coeff_prod_one_add_C_mul_X, elemChernPoly_eq_sum_powersetCard]
@[scoped simp] theorem elemChernPoly_padChernRoots (N k : ℕ) (x : Fin N → A) :
    elemChernPoly (N + 1) k (padChernRoots x) = elemChernPoly N k x := by
  rw [← coeff_totalChernPoly, ← coeff_totalChernPoly]
  congr 1
  unfold totalChernPoly padChernRoots
  rw [← finSumFinEquiv.prod_comp]
  simp
theorem newtonPowerSum_padChernRoots (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : Fin N → A) :
    newtonPowerSum (N + 1) k (padChernRoots x) = newtonPowerSum N k x := by
  rw [newtonPowerSum_eq_sum_pow, newtonPowerSum_eq_sum_pow]
  unfold padChernRoots
  rw [← finSumFinEquiv.sum_comp]
  simp [zero_pow (by omega : k ≠ 0)]
theorem newtonPowerSum_appendChernRoots (M N k : ℕ)
    (x : Fin M → A) (y : Fin N → A) :
    newtonPowerSum (M + N) k (appendChernRoots x y) =
      newtonPowerSum M k x + newtonPowerSum N k y := by
  rw [newtonPowerSum_eq_sum_pow, newtonPowerSum_eq_sum_pow, newtonPowerSum_eq_sum_pow]
  unfold appendChernRoots
  rw [← finSumFinEquiv.sum_comp]
  simp
theorem elemChernPoly_appendChernRoots (M N k : ℕ) (x : Fin M → A) (y : Fin N → A) :
    elemChernPoly (M + N) k (appendChernRoots x y) =
      ∑ ab ∈ Finset.antidiagonal k, elemChernPoly M ab.1 x * elemChernPoly N ab.2 y := by
  rw [← coeff_totalChernPoly]
  have hMul : totalChernPoly (M + N) (appendChernRoots x y) =
      totalChernPoly M x * totalChernPoly N y := by
    unfold totalChernPoly appendChernRoots
    rw [← finSumFinEquiv.prod_comp]
    simp
  rw [hMul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_totalChernPoly, coeff_totalChernPoly]
theorem elemChernPoly_two_appendChernRoots (M N : ℕ) (x : Fin M → A) (y : Fin N → A) :
    elemChernPoly (M + N) 2 (appendChernRoots x y) =
      elemChernPoly M 2 x + elemChernPoly M 1 x * elemChernPoly N 1 y + elemChernPoly N 2 y := by
  rw [elemChernPoly_appendChernRoots]
  have hAnti : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hAnti, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [elemChernPoly_zero, one_mul, mul_one]
  ring
end ChernRootEvaluations
theorem psum_sub_signed_mul_esymm_mem_lowerIdeal (N p m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    MvPolynomial.psum (Fin N) (ZMod (p ^ m)) i -
        (-1) ^ (i + 1) * (i : MvPolynomial (Fin N) (ZMod (p ^ m))) *
          MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) i ∈
      Ideal.span ((fun k : ℕ ↦ MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) k) '' Set.Ico 1 i) := by
  rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) (ZMod (p ^ m)) i (by omega),
    sub_sub_cancel_left]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ab hab ↦ ?_)
  rcases Finset.mem_filter.mp hab with ⟨_, habIoo⟩
  rw [Set.mem_Ioo] at habIoo
  have hMem : MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) ab.1 ∈
      Ideal.span ((fun k : ℕ ↦ MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) k) '' Set.Ico 1 i) :=
    Ideal.subset_span ⟨ab.1, ⟨by omega, habIoo.2⟩, rfl⟩
  have hSwap : (-1) ^ ab.1 * MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) ab.1 *
      MvPolynomial.psum (Fin N) (ZMod (p ^ m)) ab.2 =
      MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) ab.1 *
        ((-1) ^ ab.1 * MvPolynomial.psum (Fin N) (ZMod (p ^ m)) ab.2) := by ring
  exact hSwap ▸ Ideal.mul_mem_right _ _ hMem
theorem isUnit_factorial_pred_zmod_prime_pow (p m : ℕ) [Fact p.Prime] {i : ℕ} (hi1 : 1 ≤ i)
    (hip : i ≤ p) : IsUnit (((i - 1).factorial : ℕ) : ZMod (p ^ m)) := by
  rw [ZMod.isUnit_iff_coprime]
  have hp : p.Prime := Fact.out
  have hNotDvd : ¬ p ∣ (i - 1).factorial := by
    rw [hp.dvd_factorial]
    omega
  exact (hp.coprime_iff_not_dvd.mpr hNotDvd).symm.pow_right m
theorem isUnit_weight_and_factorial_of_lt_prime (p m : ℕ) [Fact p.Prime] {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) :
    IsUnit ((i : ℕ) : ZMod (p ^ m)) ∧ IsUnit ((i.factorial : ℕ) : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, isUnit_factorial_pred_zmod_prime_pow p m (i := i + 1) (by omega) (by omega)⟩
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hip)).symm.pow_right m
theorem adjoin_esymm_eq_adjoin_psum_of_lt_prime (p m N : ℕ) [Fact p.Prime] : ∀ {r : ℕ}, r < p →
      Algebra.adjoin (ZMod (p ^ m))
        ((fun k : ℕ ↦ MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) k) '' Set.Icc 1 r) =
      Algebra.adjoin (ZMod (p ^ m))
        ((fun k : ℕ ↦ MvPolynomial.psum (Fin N) (ZMod (p ^ m)) k) '' Set.Icc 1 r)
  | 0, _ => by simp
  | r + 1, hrp => by
    let E (t : ℕ) := Algebra.adjoin (ZMod (p ^ m))
      ((fun k : ℕ ↦ MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) k) '' Set.Icc 1 t)
    let S (t : ℕ) := Algebra.adjoin (ZMod (p ^ m))
      ((fun k : ℕ ↦ MvPolynomial.psum (Fin N) (ZMod (p ^ m)) k) '' Set.Icc 1 t)
    have ih : E r = S r := adjoin_esymm_eq_adjoin_psum_of_lt_prime p m N (r := r) (by omega)
    have hE : E r ≤ E (r + 1) :=
      Algebra.adjoin_mono (Set.image_mono (Set.Icc_subset_Icc_right (Nat.le_succ r)))
    have hS : S r ≤ S (r + 1) :=
      Algebra.adjoin_mono (Set.image_mono (Set.Icc_subset_Icc_right (Nat.le_succ r)))
    change E (r + 1) = S (r + 1)
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k, hk, rfl⟩
      rw [Set.mem_Icc] at hk
      by_cases hkr : k ≤ r
      · have hkPrev : MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) k ∈ E r :=
          Algebra.subset_adjoin ⟨k, ⟨hk.1, hkr⟩, rfl⟩
        rw [ih] at hkPrev
        exact hS hkPrev
      · obtain rfl : k = r + 1 := by omega
        dsimp only
        have hNewt := MvPolynomial.mul_esymm_eq_sum (Fin N) (ZMod (p ^ m)) (r + 1)
        set S₁ := S (r + 1)
        have hRhs : (-1) ^ (r + 1 + 1) *
            (∑ a ∈ Finset.antidiagonal (r + 1) with a.1 < r + 1,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) a.1 *
                MvPolynomial.psum (Fin N) (ZMod (p ^ m)) a.2) ∈ S₁ := by
          apply S₁.mul_mem (S₁.pow_mem (S₁.neg_mem S₁.one_mem) _)
          refine S₁.sum_mem fun ab hab ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
          have heMem : MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) ab.1 ∈ S₁ := by
            by_cases ha0 : ab.1 = 0
            · rw [ha0, MvPolynomial.esymm_zero]
              exact S₁.one_mem
            · have haPrev : MvPolynomial.esymm (Fin N) (ZMod (p ^ m)) ab.1 ∈ E r :=
                Algebra.subset_adjoin ⟨ab.1, ⟨by omega, by omega⟩, rfl⟩
              rw [ih] at haPrev
              exact hS haPrev
          exact S₁.mul_mem (S₁.mul_mem (S₁.pow_mem (S₁.neg_mem S₁.one_mem) _) heMem)
            (Algebra.subset_adjoin ⟨ab.2, ⟨by omega, by omega⟩, rfl⟩)
        rw [← hNewt] at hRhs
        obtain ⟨u, hu⟩ :=
          (isUnit_weight_and_factorial_of_lt_prime p m (i := r + 1) (by omega) hrp).1
        have hSmul := S₁.smul_mem hRhs (u⁻¹ : (ZMod (p ^ m))ˣ).val
        have hCast : ((r + 1 : ℕ) : MvPolynomial (Fin N) (ZMod (p ^ m))) =
            algebraMap (ZMod (p ^ m)) _ ((r + 1 : ℕ) : ZMod (p ^ m)) := by simp
        rw [Algebra.smul_def, hCast, ← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
          one_mul] at hSmul
        exact hSmul
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k, hk, rfl⟩
      rw [Set.mem_Icc] at hk
      by_cases hkr : k ≤ r
      · have hkPrev : MvPolynomial.psum (Fin N) (ZMod (p ^ m)) k ∈ S r :=
          Algebra.subset_adjoin ⟨k, ⟨hk.1, hkr⟩, rfl⟩
        rw [← ih] at hkPrev
        exact hE hkPrev
      · obtain rfl : k = r + 1 := by omega
        dsimp only
        set E₁ := E (r + 1)
        rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) (ZMod (p ^ m)) (r + 1) (by omega)]
        refine E₁.sub_mem (E₁.mul_mem (E₁.mul_mem (E₁.pow_mem (E₁.neg_mem E₁.one_mem) _)
          (E₁.algebraMap_mem ((r + 1 : ℕ) : ZMod (p ^ m))))
          (Algebra.subset_adjoin ⟨r + 1, ⟨by omega, le_rfl⟩, rfl⟩)) (E₁.sum_mem fun ab hab ↦ ?_)
        rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at hab
        have hpPrev : MvPolynomial.psum (Fin N) (ZMod (p ^ m)) ab.2 ∈ S r :=
          Algebra.subset_adjoin ⟨ab.2, ⟨by omega, by omega⟩, rfl⟩
        rw [← ih] at hpPrev
        exact E₁.mul_mem (E₁.mul_mem (E₁.pow_mem (E₁.neg_mem E₁.one_mem) _)
          (Algebra.subset_adjoin ⟨ab.1, ⟨by omega, by omega⟩, rfl⟩)) (hE hpPrev)
end SymmetricChernPolynomials
/-! ### Section 6: Concrete Mod-$3^2$ and Mod-$5^2$ Ground Producers and Sharpness -/
section ConcreteProducersAndSharpness
/-- Mod-$3^2$ Fermat-quotient logarithm $\lambda_3(u) = u^2 - 1 \in \mathbb{Z}/9\mathbb{Z}$. -/
def fermatLogModNine (u : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2) := (u : ZMod (3 ^ 2)) ^ 2 - 1
@[scoped simp] lemma fermatLogModNine_one : fermatLogModNine 1 = 0 := by decide
lemma fermatLogModNine_mul (u v : (ZMod (3 ^ 2))ˣ) :
    fermatLogModNine (u * v) = fermatLogModNine u + fermatLogModNine v := by
  revert u v
  decide
private lemma zmod25_unit_pow_four (u : (ZMod (5 ^ 2))ˣ) :
    ∃ a : Fin 5, (u : ZMod (5 ^ 2)) ^ 4 = 1 + 5 * (a.1 : ZMod (5 ^ 2)) := by
  revert u
  decide
/-- Mod-$5^2$ Fermat-quotient logarithm $\lambda_5(u) = u^4 - 1 \in \mathbb{Z}/25\mathbb{Z}$. -/
def fermatLogModTwentyFive (u : (ZMod (5 ^ 2))ˣ) : ZMod (5 ^ 2) := (u : ZMod (5 ^ 2)) ^ 4 - 1
@[scoped simp] lemma fermatLogModTwentyFive_one : fermatLogModTwentyFive 1 = 0 := by decide
lemma fermatLogModTwentyFive_mul (u v : (ZMod (5 ^ 2))ˣ) :
    fermatLogModTwentyFive (u * v) = fermatLogModTwentyFive u + fermatLogModTwentyFive v := by
  unfold fermatLogModTwentyFive
  obtain ⟨a, ha⟩ := zmod25_unit_pow_four u
  obtain ⟨b, hb⟩ := zmod25_unit_pow_four v
  rw [Units.val_mul, mul_pow, ha, hb]
  have h25 : (25 : ZMod (5 ^ 2)) = 0 := rfl
  linear_combination ((a.1 : ZMod (5 ^ 2)) * (b.1 : ZMod (5 ^ 2))) * h25
/-- Group homomorphism `Multiplicative ℤ →* G` sending `ofAdd 1` to `g₀`. -/
def zpowHom {G : Type*} [Group G] (g₀ : G) : Multiplicative ℤ →* G where
  toFun m := g₀ ^ Multiplicative.toAdd m
  map_one' := zpow_zero g₀
  map_mul' _ _ := zpow_add g₀ _ _
/-- Quadratic cyclotomic character $\chi_3 : \mathbb{Z} \to (\mathbb{Z}/9\mathbb{Z})^\times$. -/
def quadCyclotomicModNine : Multiplicative ℤ →* (ZMod (3 ^ 2))ˣ := zpowHom (-1)
/-- Order-$4$ cyclotomic character $\psi_5 : \mathbb{Z} \to (\mathbb{Z}/25\mathbb{Z})^\times$. -/
def quarticCyclotomicModTwentyFive : Multiplicative ℤ →* (ZMod (5 ^ 2))ˣ :=
  zpowHom (Units.mkOfMulEqOne (7 : ZMod (5 ^ 2)) (18 : ZMod (5 ^ 2)) (by decide))
/-- Order-$3$ cyclotomic character $\omega_3 : \mathbb{Z} \to (\mathbb{Z}/9\mathbb{Z})^\times$. -/
def orderThreeCyclotomicModNine : Multiplicative ℤ →* (ZMod (3 ^ 2))ˣ :=
  zpowHom (Units.mkOfMulEqOne (4 : ZMod (3 ^ 2)) (7 : ZMod (3 ^ 2)) (by decide))
/-- Concrete non-zero mod-$3^2$ twisted $1$-cocycle with quadratic twist. -/
def modNineSignTwistedCocycle : TwistedOneCocycle (Multiplicative ℤ) quadCyclotomicModNine 1 :=
  intTwistedCocycle quadCyclotomicModNine 1 1
/-- Concrete non-zero mod-$5^2$ twisted $1$-cocycle with order-$4$ twist. -/
def modTwentyFiveQuarticTwistedCocycle :
    TwistedOneCocycle (Multiplicative ℤ) quarticCyclotomicModTwentyFive 1 :=
  intTwistedCocycle quarticCyclotomicModTwentyFive 1 1
/-- Concrete mod-$3^2$ Kummer cocycle homomorphism constructed from `fermatLogModNine`. -/
def fermatKummerModNine :
    KummerCocycleHom (Multiplicative ℤ) (ZMod (3 ^ 2)) 3 2 1 quadCyclotomicModNine where
  toFun u := fermatLogModNine u • modNineSignTwistedCocycle
  map_mul' u v := by rw [fermatLogModNine_mul, add_smul]
/-- Concrete mod-$5^2$ Kummer cocycle homomorphism constructed from `fermatLogModTwentyFive`. -/
def fermatKummerModTwentyFive :
    KummerCocycleHom (Multiplicative ℤ) (ZMod (5 ^ 2)) 5 2 1 quarticCyclotomicModTwentyFive where
  toFun u := fermatLogModTwentyFive u • modTwentyFiveQuarticTwistedCocycle
  map_mul' u v := by rw [fermatLogModTwentyFive_mul, add_smul]
/-- Explicit unit $2 \in (\mathbb{Z}/9\mathbb{Z})^\times$. -/
def unitTwoModNine : (ZMod (3 ^ 2))ˣ := Units.mkOfMulEqOne 2 5 (by decide)
/-- Explicit unit $2 \in (\mathbb{Z}/25\mathbb{Z})^\times$. -/
def unitTwoModTwentyFive : (ZMod (5 ^ 2))ˣ := Units.mkOfMulEqOne 2 13 (by decide)
theorem fermatKummer_producers_nontrivial :
    modNineSignTwistedCocycle (Multiplicative.ofAdd 1) = 1 ∧
      modTwentyFiveQuarticTwistedCocycle (Multiplicative.ofAdd 1) = 1 ∧
      fermatKummerModNine unitTwoModNine (Multiplicative.ofAdd 1) = 3 ∧
      fermatKummerModNine unitTwoModNine ≠ 0 ∧
      fermatKummerModTwentyFive unitTwoModTwentyFive (Multiplicative.ofAdd 1) = 15 ∧
      fermatKummerModTwentyFive unitTwoModTwentyFive ≠ 0 := by
  have h1 : modNineSignTwistedCocycle (Multiplicative.ofAdd 1) = 1 :=
    intTwistedCocycle_ofAdd_one _ _ _
  have h2 : modTwentyFiveQuarticTwistedCocycle (Multiplicative.ofAdd 1) = 1 :=
    intTwistedCocycle_ofAdd_one _ _ _
  have h3 : fermatKummerModNine unitTwoModNine (Multiplicative.ofAdd 1) = 3 := by
    change fermatLogModNine unitTwoModNine * modNineSignTwistedCocycle (Multiplicative.ofAdd 1) = 3
    rw [h1, mul_one]
    decide
  have h5 : fermatKummerModTwentyFive unitTwoModTwentyFive (Multiplicative.ofAdd 1) = 15 := by
    change fermatLogModTwentyFive unitTwoModTwentyFive *
      modTwentyFiveQuarticTwistedCocycle (Multiplicative.ofAdd 1) = 15
    rw [h2, mul_one]
    decide
  refine ⟨h1, h2, h3, fun hZ ↦ ?_, h5, fun hZ ↦ ?_⟩
  · have hNe : fermatKummerModNine unitTwoModNine (Multiplicative.ofAdd 1) ≠ 0 := by
      rw [h3]
      decide
    exact hNe (by simpa using congr_arg (fun c ↦ c (Multiplicative.ofAdd 1)) hZ)
  · have hNe : fermatKummerModTwentyFive unitTwoModTwentyFive (Multiplicative.ofAdd 1) ≠ 0 := by
      rw [h5]
      decide
    exact hNe (by simpa using congr_arg (fun c ↦ c (Multiplicative.ofAdd 1)) hZ)
private lemma zpowHom_neg_one_sq {n : ℕ} (g : Multiplicative ℤ) :
    (((zpowHom (-1 : (ZMod n)ˣ) g) ^ 2 : (ZMod n)ˣ) : ZMod n) = 1 := by
  have hUnit : (zpowHom (-1 : (ZMod n)ˣ) g) ^ 2 = 1 := by
    change ((-1 : (ZMod n)ˣ) ^ Multiplicative.toAdd g) ^ (2 : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]
  rw [hUnit, Units.val_one]
/-- Weight-$2$ equivariant Chern $1$-cocycle pulled back from a multiplicative unit logarithm. -/
def detLogEquivariantChern {R : Type*} [CommRing R] (p m : ℕ)
    (lam : Rˣ → ZMod (p ^ m)) (h1 : lam 1 = 0) (hmul : ∀ u v, lam (u * v) = lam u + lam v) :
    EquivariantChernCocycle (Multiplicative ℤ) R p m 2 where
  cyclotomic := zpowHom (-1)
  cocycle _ ρ :=
    { toFun := fun g ↦ 2 * lam (GeneralLinearGroup.det (ρ g))
      map_mul_twisted' := fun g h ↦ by
        rw [zpowHom_neg_one_sq g, one_mul, map_mul, map_mul, hmul]
        ring }
  cocycle_trivial _ := TwistedOneCocycle.ext fun _ ↦ by simp [h1]
  stabilize_invariant _ _ := TwistedOneCocycle.ext fun _ ↦ by simp [stabilizeRep]
  directSum_additive _ _ := TwistedOneCocycle.ext fun _ ↦ by
    simp only [TwistedOneCocycle.mk_apply, TwistedOneCocycle.add_apply, directSumRep,
      MonoidHom.comp_apply, MonoidHom.prod_apply, det_blockDirectSumGL, hmul]
    ring
  conj_coboundary P ρ := ⟨0, TwistedOneCocycle.ext fun g ↦ by
    have hDet : GeneralLinearGroup.det (conjRep P ρ g) = GeneralLinearGroup.det (ρ g) := by
      simp [conjRep]
    change (((zpowHom (-1 : (ZMod (p ^ m))ˣ) g ^ 2 : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * 0 =
      2 * lam (GeneralLinearGroup.det (conjRep P ρ g)) - 2 * lam (GeneralLinearGroup.det (ρ g))
    rw [hDet, sub_self, mul_zero]⟩
/-- Concrete mod-$3^2$ equivariant Chern $1$-cocycle scheme in weight $2$. -/
def modNineEquivariantChern : EquivariantChernCocycle (Multiplicative ℤ) (ZMod (3 ^ 2)) 3 2 2 :=
  detLogEquivariantChern 3 2 fermatLogModNine fermatLogModNine_one fermatLogModNine_mul
/-- Concrete mod-$5^2$ equivariant Chern $1$-cocycle scheme in weight $2$. -/
def modTwentyFiveEquivariantChern :
    EquivariantChernCocycle (Multiplicative ℤ) (ZMod (5 ^ 2)) 5 2 2 :=
  detLogEquivariantChern 5 2 fermatLogModTwentyFive fermatLogModTwentyFive_one
    fermatLogModTwentyFive_mul
/-- Zero weight-$1$ mod-$3^2$ equivariant Chern $1$-cocycle with order-$3$ character. -/
def baseOrderThreeChernModNine :
    EquivariantChernCocycle (Multiplicative ℤ) (ZMod (3 ^ 2)) 3 2 1 where
  cyclotomic := orderThreeCyclotomicModNine
  cocycle _ _ := 0
  cocycle_trivial _ := rfl
  stabilize_invariant _ _ := rfl
  directSum_additive _ _ := (zero_add 0).symm
  conj_coboundary _ _ := ⟨0, TwistedOneCocycle.ext fun _ ↦ by simp⟩
/-- Gauge-twisted mod-$3^2$ equivariant Chern $1$-cocycle with non-zero conjugation shift. -/
def modNineGaugedEquivariantChern :
    EquivariantChernCocycle (Multiplicative ℤ) (ZMod (3 ^ 2)) 3 2 1 :=
  baseOrderThreeChernModNine.gaugeTwistUpper (Multiplicative.ofAdd 1) (AddMonoidHom.id _)
/-- Concrete mod-$3^2$ stable Chern class homomorphism in $H^1(\mathbb{Z}, (\mathbb{Z}/9)(2))$. -/
def modNineStableChernClass : StableChernClassHom (Multiplicative ℤ) (ZMod (3 ^ 2)) 3 2 2 :=
  modNineEquivariantChern.toStableChernClassHom
/-- Concrete mod-$5^2$ stable Chern class homomorphism in $H^1(\mathbb{Z}, (\mathbb{Z}/25)(2))$. -/
def modTwentyFiveStableChernClass : StableChernClassHom (Multiplicative ℤ) (ZMod (5 ^ 2)) 5 2 2 :=
  modTwentyFiveEquivariantChern.toStableChernClassHom
/-- Explicit $2 \times 2$ shear matrix in $\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})$. -/
def shearMatrixGLModNine : GL (Fin 2) (ZMod (3 ^ 2)) where
  val := Matrix.of ![![2, 1], ![0, 1]]
  inv := Matrix.of ![![5, 4], ![0, 1]]
  val_inv := Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
     Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩)
  inv_val := Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
     Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩)
/-- Concrete $N = 2$ representation $\rho^{(3)} : \mathbb{Z} \to \mathrm{GL}_2(\mathbb{Z}/9)$. -/
def shearRepModNine : Multiplicative ℤ →* GL (Fin 2) (ZMod (3 ^ 2)) := zpowHom shearMatrixGLModNine
private lemma forall_fin_three_of {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
/-- Explicit $3 \times 3$ upper-triangular matrix in $\mathrm{GL}_3(\mathbb{Z}/25\mathbb{Z})$. -/
def upperTriMatrixGLModTwentyFive : GL (Fin 3) (ZMod (5 ^ 2)) where
  val := Matrix.of ![![2, 1, 0], ![0, 3, 1], ![0, 0, 1]]
  inv := Matrix.of ![![13, 4, 21], ![0, 17, 8], ![0, 0, 1]]
  val_inv := by exact Matrix.ext (forall_fin_three_of
    (forall_fin_three_of (by decide) (by decide) (by decide))
    (forall_fin_three_of (by decide) (by decide) (by decide))
    (forall_fin_three_of (by decide) (by decide) (by decide)))
  inv_val := by exact Matrix.ext (forall_fin_three_of
    (forall_fin_three_of (by decide) (by decide) (by decide))
    (forall_fin_three_of (by decide) (by decide) (by decide))
    (forall_fin_three_of (by decide) (by decide) (by decide)))
/-- Concrete $N = 3$ representation $\rho^{(5)} : \mathbb{Z} \to \mathrm{GL}_3(\mathbb{Z}/25)$. -/
def upperTriRepModTwentyFive : Multiplicative ℤ →* GL (Fin 3) (ZMod (5 ^ 2)) :=
  zpowHom upperTriMatrixGLModTwentyFive
private lemma h1Mk_ne_zero_of_neg_one_sq {p m : ℕ}
    (c : TwistedOneCocycle (Multiplicative ℤ) (zpowHom (-1 : (ZMod (p ^ m))ˣ)) 2)
    (hc : c (Multiplicative.ofAdd 1) ≠ 0) :
    twistedH1Mk (zpowHom (-1 : (ZMod (p ^ m))ˣ)) 2 c ≠ 0 := by
  intro hZero
  rcases (twistedH1Mk_eq_iff_sub_mem c 0).mp hZero with ⟨a, ha⟩
  have hEval := congr_arg (fun f ↦ f (Multiplicative.ofAdd 1)) ha
  rw [TwistedOneCocycle.sub_apply, TwistedOneCocycle.zero_apply, sub_zero,
    twistedCoboundary_apply, zpowHom_neg_one_sq, sub_self, zero_mul] at hEval
  exact hc hEval.symm
theorem concrete_modNine_gl2_chern_properties :
    modNineEquivariantChern.cocycle 2 shearRepModNine (Multiplicative.ofAdd 1) = 6 ∧
      modNineStableChernClass.chernClass 2 shearRepModNine ≠ 0 ∧
      modNineStableChernClass.chernClass 3 (stabilizeRep 2 shearRepModNine) =
        modNineStableChernClass.chernClass 2 shearRepModNine ∧
      modNineStableChernClass.chernClass 4 (directSumRep shearRepModNine shearRepModNine) =
        modNineStableChernClass.chernClass 2 shearRepModNine +
          modNineStableChernClass.chernClass 2 shearRepModNine ∧
      modNineGaugedEquivariantChern.cocycle 2
          (conjRep (permGL (Equiv.swap (0 : Fin 2) 1)) shearRepModNine) -
        modNineGaugedEquivariantChern.cocycle 2 shearRepModNine ≠ 0 ∧
      modNineGaugedEquivariantChern.toStableChernClassHom.chernClass 2
          (conjRep (permGL (Equiv.swap (0 : Fin 2) 1)) shearRepModNine) =
        modNineGaugedEquivariantChern.toStableChernClassHom.chernClass 2 shearRepModNine := by
  have hDetShear : GeneralLinearGroup.det shearMatrixGLModNine = unitTwoModNine := by
    apply Units.ext
    change (Matrix.of ![![(2 : ZMod (3 ^ 2)), 1], ![0, 1]]).det = (2 : ZMod (3 ^ 2))
    rw [Matrix.det_fin_two_of]
    decide
  have hVal6 : modNineEquivariantChern.cocycle 2 shearRepModNine (Multiplicative.ofAdd 1) = 6 := by
    change 2 * fermatLogModNine (GeneralLinearGroup.det (shearMatrixGLModNine ^ (1 : ℤ))) = 6
    rw [zpow_one, hDetShear]
    decide
  have hNe6 : modNineEquivariantChern.cocycle 2 shearRepModNine (Multiplicative.ofAdd 1) ≠ 0 := by
    rw [hVal6]
    decide
  refine ⟨hVal6, h1Mk_ne_zero_of_neg_one_sq _ hNe6,
    modNineStableChernClass.chernClass_stabilize 2 shearRepModNine,
    modNineStableChernClass.chernClass_directSum shearRepModNine shearRepModNine, ?_,
    modNineGaugedEquivariantChern.toStableChernClassHom.chernClass_conj _ _⟩
  intro hDiffZero
  set τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  set g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
  set ρ' := conjRep (permGL τ) shearRepModNine
  have hEval := congr_arg (fun c ↦ c g1) hDiffZero
  have hSwap : ρ' g1 = reindexGL τ shearMatrixGLModNine := by
    rw [reindexGL_perm_eq_conj]
    simp [ρ', conjRep, shearRepModNine, zpowHom, g1]
  have hBase : (shearRepModNine g1).val = shearMatrixGLModNine.val := by
    simp [shearRepModNine, zpowHom, g1]
  dsimp only [modNineGaugedEquivariantChern, EquivariantChernCocycle.gaugeTwistUpper,
    baseOrderThreeChernModNine, TwistedOneCocycle.sub_apply, TwistedOneCocycle.add_apply,
    TwistedOneCocycle.zero_apply, twistedCoboundary_apply, AddMonoidHom.id_apply] at hEval
  rw [hSwap, hBase] at hEval
  have hU1 : upperEntrySum shearMatrixGLModNine.val = 1 := by
    unfold upperEntrySum shearMatrixGLModNine
    decide
  have hU0 : upperEntrySum (reindexGL τ shearMatrixGLModNine).val = 0 := by
    change upperEntrySum (Matrix.reindex τ τ shearMatrixGLModNine.val) = 0
    unfold upperEntrySum shearMatrixGLModNine τ
    decide
  rw [hU1, hU0] at hEval
  unfold orderThreeCyclotomicModNine zpowHom g1 at hEval
  revert hEval
  decide
theorem concrete_modTwentyFive_gl3_chern_properties :
    modTwentyFiveEquivariantChern.cocycle 3 upperTriRepModTwentyFive (Multiplicative.ofAdd 1) =
        15 ∧
      modTwentyFiveStableChernClass.chernClass 3 upperTriRepModTwentyFive ≠ 0 ∧
      modTwentyFiveStableChernClass.chernClass 4 (stabilizeRep 3 upperTriRepModTwentyFive) =
        modTwentyFiveStableChernClass.chernClass 3 upperTriRepModTwentyFive ∧
      modTwentyFiveStableChernClass.chernClass 6
          (directSumRep upperTriRepModTwentyFive upperTriRepModTwentyFive) =
        modTwentyFiveStableChernClass.chernClass 3 upperTriRepModTwentyFive +
          modTwentyFiveStableChernClass.chernClass 3 upperTriRepModTwentyFive := by
  let unitSix : (ZMod (5 ^ 2))ˣ := Units.mkOfMulEqOne 6 21 (by decide)
  have hDetTri : GeneralLinearGroup.det upperTriMatrixGLModTwentyFive = unitSix := by
    apply Units.ext
    change (Matrix.of ![![(2 : ZMod (5 ^ 2)), 1, 0], ![0, 3, 1], ![0, 0, 1]]).det =
      (6 : ZMod (5 ^ 2))
    rw [Matrix.det_fin_three]
    decide
  have hVal15 : modTwentyFiveEquivariantChern.cocycle 3 upperTriRepModTwentyFive
      (Multiplicative.ofAdd 1) = 15 := by
    change 2 * fermatLogModTwentyFive
      (GeneralLinearGroup.det (upperTriMatrixGLModTwentyFive ^ (1 : ℤ))) = 15
    rw [zpow_one, hDetTri]
    decide
  have hNe15 : modTwentyFiveEquivariantChern.cocycle 3 upperTriRepModTwentyFive
      (Multiplicative.ofAdd 1) ≠ 0 := by
    rw [hVal15]
    decide
  exact ⟨hVal15, h1Mk_ne_zero_of_neg_one_sq _ hNe15,
    modTwentyFiveStableChernClass.chernClass_stabilize 3 upperTriRepModTwentyFive,
    modTwentyFiveStableChernClass.chernClass_directSum
      upperTriRepModTwentyFive upperTriRepModTwentyFive⟩
private lemma rank_one_elemChernPoly_two_not_additive {A : Type*} [CommRing A] (a b : A)
    (hCross : a * b ≠ 0) :
    elemChernPoly 1 2 ![a] = 0 ∧ elemChernPoly 1 2 ![b] = 0 ∧
      elemChernPoly 1 1 ![a] * elemChernPoly 1 1 ![b] ≠ 0 ∧
      elemChernPoly 2 2 (appendChernRoots ![a] ![b]) ≠
        elemChernPoly 1 2 ![a] + elemChernPoly 1 2 ![b] ∧
      newtonPowerSum 2 2 (appendChernRoots ![a] ![b]) =
        newtonPowerSum 1 2 ![a] + newtonPowerSum 1 2 ![b] := by
  have hx2 : elemChernPoly 1 2 ![a] = 0 := elemChernPoly_of_lt (by omega) _
  have hy2 : elemChernPoly 1 2 ![b] = 0 := elemChernPoly_of_lt (by omega) _
  have h1 : elemChernPoly 1 1 ![a] * elemChernPoly 1 1 ![b] = a * b := by simp [elemChernPoly_one]
  refine ⟨hx2, hy2, h1 ▸ hCross, ?_, newtonPowerSum_appendChernRoots 1 1 2 _ _⟩
  rw [elemChernPoly_two_appendChernRoots 1 1, hx2, hy2, h1, zero_add, add_zero, add_zero]
  exact hCross
theorem sharpness_elemChernPoly_two_not_additive_mod_three :
    let x : Fin 1 → ZMod 3 := ![1]
    let y : Fin 1 → ZMod 3 := ![2]
    elemChernPoly 1 2 x = 0 ∧ elemChernPoly 1 2 y = 0 ∧
      elemChernPoly 1 1 x * elemChernPoly 1 1 y ≠ 0 ∧
      elemChernPoly 2 2 (appendChernRoots x y) ≠ elemChernPoly 1 2 x + elemChernPoly 1 2 y ∧
      newtonPowerSum 2 2 (appendChernRoots x y) = newtonPowerSum 1 2 x + newtonPowerSum 1 2 y :=
  rank_one_elemChernPoly_two_not_additive 1 2 (by decide)
theorem sharpness_elemChernPoly_two_not_additive_mod_five :
    let x : Fin 1 → ZMod 5 := ![2]
    let y : Fin 1 → ZMod 5 := ![3]
    elemChernPoly 1 2 x = 0 ∧ elemChernPoly 1 2 y = 0 ∧
      elemChernPoly 1 1 x * elemChernPoly 1 1 y ≠ 0 ∧
      elemChernPoly 2 2 (appendChernRoots x y) ≠ elemChernPoly 1 2 x + elemChernPoly 1 2 y ∧
      newtonPowerSum 2 2 (appendChernRoots x y) = newtonPowerSum 1 2 x + newtonPowerSum 1 2 y :=
  rank_one_elemChernPoly_two_not_additive 2 3 (by decide)
theorem sharpness_newton_coeff_not_unit_at_prime (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUnit ((p : ℕ) : ZMod (p ^ m)) ∧
      ((p : ℕ) : ZMod (p ^ 1)) = 0 ∧ ((3 : ℕ) : ZMod 3) = 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_, by decide⟩
  · rw [ZMod.isUnit_iff_coprime]
    intro hCop
    have hDvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    exact hp.ne_one (Nat.dvd_one.mp (hCop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hDvd))
  · rw [pow_one, ZMod.natCast_self]
theorem sharpness_esymm_three_notMem_adjoin_psum_mod_three :
    MvPolynomial.esymm (Fin 3) (ZMod 3) 3 ∉
      Algebra.adjoin (ZMod 3)
        ((fun k : ℕ ↦ MvPolynomial.psum (Fin 3) (ZMod 3) k) '' Set.Icc 1 3) := by
  intro hMem
  let v : Fin 3 → ZMod 3 := fun _ ↦ 1
  let w : Fin 3 → ZMod 3 := fun _ ↦ 0
  have hGenEq : ∀ P ∈ (fun k : ℕ ↦ MvPolynomial.psum (Fin 3) (ZMod 3) k) '' Set.Icc 1 3,
      MvPolynomial.aeval v P = MvPolynomial.aeval w P := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_Icc] at hk
    change newtonPowerSum 3 k v = newtonPowerSum 3 k w
    rw [newtonPowerSum_eq_sum_pow, newtonPowerSum_eq_sum_pow, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [v, w, one_pow, zero_pow (by omega : k ≠ 0)]
    decide
  have hSubalg : ∀ P ∈ Algebra.adjoin (ZMod 3)
      ((fun k : ℕ ↦ MvPolynomial.psum (Fin 3) (ZMod 3) k) '' Set.Icc 1 3),
      MvPolynomial.aeval v P = MvPolynomial.aeval w P := fun P hP ↦ by
    induction hP using Algebra.adjoin_induction with
    | mem x hx => exact hGenEq x hx
    | algebraMap _ => simp
    | add _ _ _ _ hx hy => simp [map_add, hx, hy]
    | mul _ _ _ _ hx hy => simp [map_mul, hx, hy]
  have hEval := hSubalg _ hMem
  change elemChernPoly 3 3 v = elemChernPoly 3 3 w at hEval
  rw [elemChernPoly_self, elemChernPoly_self] at hEval
  simp [v, w] at hEval
end ConcreteProducersAndSharpness
end
end NumberTheory.AlgebraicKTheory.UniversalLinearChern
