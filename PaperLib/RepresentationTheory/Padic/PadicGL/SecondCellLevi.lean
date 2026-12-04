/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.PadicGL.OddLeviProj

/-!
# Second-Cell Odd Parabolic Levi Projections ($M_{1,a}$ and $M_{2,a}$)

Explicit block-triangular Levi model subgroups $M_{1,a}$ and $M_{2,a}$ inside
$M_{l,2n+1-l} = \mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($1 \le l \le n$,
$2a \le l - 1$), coordinate and $\omega$-conjugation helpers shared across all three second-cell
orbit families, and exact conjugacy identifications of $\mathrm{pr}_M(P_{1,a})$ and
$\mathrm{pr}_M(P_{2,a})$ (`oddOrbitStabP` at $i = 0, 1$), together with `[Nontrivial]` separation
witnesses over `ℚ` (with $M_{3,a}$ formalized in
`PaperLib.RepresentationTheory.PadicGL.ThirdOrbitLevi`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.PadicGL.secondCell1LeftEquiv`, `PaperLib.PadicGL.secondCell2LeftEquiv`,
  `PaperLib.PadicGL.secondCellRightEquiv`: block coordinate bijections on `Fin l` and
  `Fin (2 * n + 1 - l)`.
* `PaperLib.PadicGL.secondCell1LeftMat`, `PaperLib.PadicGL.secondCell2LeftMat`,
  `PaperLib.PadicGL.secondCell3LeftMat`, `PaperLib.PadicGL.secondCellRightMat`,
  `PaperLib.PadicGL.secondCellRightKMat`, `PaperLib.PadicGL.secondCellRightIdx`: second-cell
  block-matrix constructors and right-Levi index map.
* `PaperLib.PadicGL.secondCellLeviModel1`, `PaperLib.PadicGL.secondCellLeviModel2`: explicit
  second-cell Levi model subgroups $M_{1,a}$ and $M_{2,a}$ inside
  `GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F`.

## Main results

* `PaperLib.PadicGL.oddOrbitStabP_zero_leviProj_range`: exact conjugacy of $\mathrm{pr}_M(P_{1,a})$
  with `PaperLib.PadicGL.secondCellLeviModel1`.
* `PaperLib.PadicGL.oddOrbitStabP_one_leviProj_range`: exact conjugacy of $\mathrm{pr}_M(P_{2,a})$
  with `PaperLib.PadicGL.secondCellLeviModel2`.
* `PaperLib.PadicGL.exists_secondCellLeviModel12_nontrivial`: `[Nontrivial]` positive and negative
  separation witnesses over `ℚ` at $(n, l, a) = (2, 2, 0)$.

## References

* Michael J. Heumos and Stephen Rallis, *Symplectic-Whittaker models for $\mathrm{Gl}_n$*,
  Pacific J. Math. 146 (1990), 247–279, `doi:10.2140/pjm.1990.146.247`.
* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511609572`.
* Colin J. Bushnell and Guy Henniart, *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Springer-Verlag, 2006, `doi:10.1007/3-540-31511-x`.
-/

public section

open Matrix Finset PadicGL

namespace PaperLib.PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Coordinate equivalences, block constructors, and $\omega$-conjugation -/

section SecondCellInfrastructure

/-- Coordinate equivalence `(Fin (2 * a) ⊕ Fin (l - 1 - 2 * a)) ⊕ Fin 1 ≃ Fin l` for $M_{1,a}$. -/
@[expose] def secondCell1LeftEquiv {l a : ℕ} (hl : 1 ≤ l) (ha : 2 * a ≤ l - 1) :
    (Fin (2 * a) ⊕ Fin (l - 1 - 2 * a)) ⊕ Fin 1 ≃ Fin l :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
    (finCongr (by omega : 2 * a + (l - 1 - 2 * a) + 1 = l))

/-- Coordinate equivalence `(Fin (l - 1 - 2 * a) ⊕ Fin (2 * a)) ⊕ Fin 1 ≃ Fin l` for $M_{2,a}$
and $M_{3,a}$. -/
@[expose] def secondCell2LeftEquiv {l a : ℕ} (hl : 1 ≤ l) (ha : 2 * a ≤ l - 1) :
    (Fin (l - 1 - 2 * a) ⊕ Fin (2 * a)) ⊕ Fin 1 ≃ Fin l :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
    (finCongr (by omega : (l - 1 - 2 * a) + 2 * a + 1 = l))

/-- Coordinate equivalence
`Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a) ≃ Fin (2 * n + 1 - l)` for $M_{i,a}$. -/
@[expose] def secondCellRightEquiv {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a) ≃ Fin (2 * n + 1 - l) :=
  finSumFinEquiv.trans (finCongr (by omega :
    2 * (n - (l - 1) + a) + (l - 1 - 2 * a) = 2 * n + 1 - l))

/-- Left block-matrix constructor on `Fin l` with block sizes `(2 * a, l - 1 - 2 * a, 1)` for
$M_{1,a}$. -/
@[expose] def secondCell1LeftMat {R : Type*} [Zero R] [One R] {l a : ℕ} (hl : 1 ≤ l)
    (ha : 2 * a ≤ l - 1) (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (g : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) R) : Matrix (Fin l) (Fin l) R :=
  (Matrix.fromBlocks (Matrix.fromBlocks sA 0 U g) 0 0 1).submatrix
    (secondCell1LeftEquiv hl ha).symm (secondCell1LeftEquiv hl ha).symm

/-- Left block-matrix constructor on `Fin l` with block sizes `(l - 1 - 2 * a, 2 * a, 1)` for
$M_{2,a}$, whose upper-right column on the $r$-block is $g w_{0,r} (K^-)^\top$. -/
@[expose] def secondCell2LeftMat {R : Type*} [CommRing R] {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) (g : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) R)
    (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) R) :
    Matrix (Fin l) (Fin l) R :=
  let r := l - 1 - 2 * a
  let KminusT : Matrix (Fin r) (Fin 1) R :=
    Matrix.of fun j _ ↦ K ⟨2 * (n - (l - 1) + a) - 1, by omega⟩ j
  let col : Matrix (Fin r ⊕ Fin (2 * a)) (Fin 1) R := Matrix.of fun
    | .inl i, p => (g * antiDiagMat R r * KminusT) i p
    | .inr _, _ => 0
  (Matrix.fromBlocks (Matrix.fromBlocks g U 0 sA) col 0 1).submatrix
    (secondCell2LeftEquiv hl ha).symm (secondCell2LeftEquiv hl ha).symm

/-- Left block-matrix constructor on `Fin l` with block sizes `(l - 1 - 2 * a, 2 * a, 1)` for
$M_{3,a}$. -/
@[expose] def secondCell3LeftMat {R : Type*} [Zero R] [One R] {l a : ℕ} (hl : 1 ≤ l)
    (ha : 2 * a ≤ l - 1) (q : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) R)
    (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) R)
    (lam : Matrix (Fin (2 * a)) (Fin 1) R) : Matrix (Fin l) (Fin l) R :=
  let col : Matrix (Fin (l - 1 - 2 * a) ⊕ Fin (2 * a)) (Fin 1) R := Matrix.of fun
    | .inl i, p => Z i p
    | .inr i, p => lam i p
  (Matrix.fromBlocks (Matrix.fromBlocks q U 0 sA) col 0 1).submatrix
    (secondCell2LeftEquiv hl ha).symm (secondCell2LeftEquiv hl ha).symm

/-- Defining matrix formula for `PaperLib.PadicGL.secondCell3LeftMat`. -/
lemma secondCell3LeftMat_def {R : Type*} [Zero R] [One R] {l a : ℕ} (hl : 1 ≤ l)
    (ha : 2 * a ≤ l - 1)
    (q : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (sA : Matrix (Fin (2 * a)) (Fin (2 * a)) R)
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) R)
    (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) R)
    (lam : Matrix (Fin (2 * a)) (Fin 1) R) :
    secondCell3LeftMat hl ha q sA U Z lam =
      let col : Matrix (Fin (l - 1 - 2 * a) ⊕ Fin (2 * a)) (Fin 1) R := Matrix.of fun
        | .inl i, p => Z i p
        | .inr i, p => lam i p
      (Matrix.fromBlocks (Matrix.fromBlocks q U 0 sA) col 0 1).submatrix
        (secondCell2LeftEquiv hl ha).symm (secondCell2LeftEquiv hl ha).symm := rfl

/-- Right block-matrix constructor on `Fin (2 * n + 1 - l)` with block sizes
`(2 * (n - (l - 1) + a), l - 1 - 2 * a)` for $M_{i,a}$. -/
@[expose] def secondCellRightMat {R : Type*} [Zero R] {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1)
    (h : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (2 * (n - (l - 1) + a))) R)
    (g4 : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) R) :
    Matrix (Fin (2 * n + 1 - l)) (Fin (2 * n + 1 - l)) R :=
  (Matrix.fromBlocks h K 0 g4).submatrix
    (secondCellRightEquiv hl hln ha).symm (secondCellRightEquiv hl hln ha).symm

/-- Defining matrix formula for `PaperLib.PadicGL.secondCellRightMat`. -/
lemma secondCellRightMat_def {R : Type*} [Zero R] {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1)
    (h : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (2 * (n - (l - 1) + a))) R)
    (g4 : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) R)
    (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) R) :
    secondCellRightMat hl hln ha h g4 K =
      (Matrix.fromBlocks h K 0 g4).submatrix
        (secondCellRightEquiv hl hln ha).symm (secondCellRightEquiv hl hln ha).symm := rfl

/-- Right upper-right block $(0_{m,1}\;\; K') \in \mathrm{Mat}_{m, r}(R)$ for $M_{3,a}$. -/
@[expose] def secondCellRightKMat {R : Type*} [Zero R] {m r : ℕ}
    (K' : Matrix (Fin m) (Fin (r - 1)) R) : Matrix (Fin m) (Fin r) R :=
  Matrix.of fun i j ↦
    if hj : j.1 = 0 then 0 else K' i ⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hj) j.2⟩

/-- Defining matrix formula for `PaperLib.PadicGL.secondCellRightKMat`. -/
lemma secondCellRightKMat_def {R : Type*} [Zero R] {m r : ℕ}
    (K' : Matrix (Fin m) (Fin (r - 1)) R) :
    secondCellRightKMat K' = Matrix.of fun i j ↦
      if hj : j.1 = 0 then 0
      else K' i ⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hj) j.2⟩ := rfl

/-- Entrywise formula for `PaperLib.PadicGL.secondCellRightKMat`. -/
@[simp, grind =] lemma secondCellRightKMat_apply {R : Type*} [Zero R] {m r : ℕ}
    (K' : Matrix (Fin m) (Fin (r - 1)) R) (i : Fin m) (j : Fin r) :
    secondCellRightKMat K' i j =
      if hj : j.1 = 0 then 0
      else K' i ⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hj) j.2⟩ := rfl

/-- Right-Levi index map sending $u \in \mathrm{Fin}(2n+1-l)$ to $l + u$ when $l + u < 2n$ and to
$l - 1$ at the final index $u = 2n - l$. -/
@[expose] def secondCellRightIdx {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (u : Fin (2 * n + 1 - l)) : Fin (2 * n) :=
  if hu : l + u.1 < 2 * n then ⟨l + u.1, hu⟩ else ⟨l - 1, by omega⟩

/-- Defining formula for `PaperLib.PadicGL.secondCellRightIdx`. -/
lemma secondCellRightIdx_def {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (u : Fin (2 * n + 1 - l)) :
    secondCellRightIdx hl hln u =
      if hu : l + u.1 < 2 * n then ⟨l + u.1, hu⟩ else ⟨l - 1, by omega⟩ := rfl

/-- Entrywise evaluation of the left and right components of `twoBlockLeviProj` on an
$\omega$-conjugated block element `swapLastUnit * unipotentLastCol y * embedUpperLeft B * ω⁻¹`. -/
lemma secondCell_omega_levi_apply {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l)
    (hln : l ≤ n) (B : GL (Fin (2 * n)) F) (y : Fin (2 * n) → F)
    (p : twoBlockParabolic F l (2 * n + 1 - l))
    (hp : p.1 = (Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F)
      (swapLastUnit F hl (by omega) * unipotentLastCol F y * embedUpperLeft (2 * n) B *
        (swapLastUnit F hl (by omega))⁻¹)) :
    (∀ i j : Fin l, ((twoBlockLeviProj F l (2 * n + 1 - l) p).1).val i j =
      if i.1 < l - 1 then
        if j.1 < l - 1 then B.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ else y ⟨i.1, by omega⟩
      else if j.1 < l - 1 then 0 else 1) ∧
    (∀ i j : Fin (2 * n + 1 - l), ((twoBlockLeviProj F l (2 * n + 1 - l) p).2).val i j =
      B.val (secondCellRightIdx hl hln i) (secondCellRightIdx hl hln j)) := by
  -- Step 1: evaluate entries of `q = unipotentLastCol F y * embedUpperLeft (2 * n) B`.
  let q : GL (Fin (2 * n + 1)) F := unipotentLastCol F y * embedUpperLeft (2 * n) B
  have hq : ∀ a b : Fin (2 * n + 1), q.val a b =
      if ha : a.1 < 2 * n then
        if hb : b.1 < 2 * n then B.val ⟨a.1, ha⟩ ⟨b.1, hb⟩ else y ⟨a.1, ha⟩
      else if b.1 < 2 * n then 0 else 1 := fun a b ↦ by
    dsimp only [q]; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases ha : a.1 < 2 * n
    · rw [Finset.sum_eq_single ⟨a.1, ha⟩ (fun c _ hca ↦ by
          simp [unipotentLastCol_apply, Fin.ext_iff,
            show a.1 ≠ c.1 from fun h0 ↦ hca (Fin.ext h0.symm), show c.1 ≠ 2 * n by omega])
        (fun h0 ↦ absurd (Finset.mem_univ _) h0), embedUpperLeft_val]
      by_cases hb : b.1 < 2 * n
      · simp [ha, hb, unipotentLastCol_apply, Fin.ext_iff]
      · simp [ha, show b.1 = 2 * n by omega, show a.1 ≠ 2 * n by omega,
          unipotentLastCol_apply, Fin.ext_iff]
    · rw [Finset.sum_eq_zero (fun c _ ↦ by
        simp [unipotentLastCol_apply, Fin.ext_iff, show a.1 = 2 * n by omega,
          show 2 * n ≠ c.1 by omega]), zero_add, embedUpperLeft_val]
      by_cases hb : b.1 < 2 * n
      · simp [hb, show a.1 = 2 * n by omega, unipotentLastCol_apply, Fin.ext_iff]
      · simp [show a.1 = 2 * n by omega, show b.1 = 2 * n by omega,
          unipotentLastCol_apply, Fin.ext_iff]
  -- Step 2: rewrite `p.1.val` by conjugation with the swap `τ = swap (l - 1) (2 * n)`.
  let τ : Equiv.Perm (Fin (2 * n + 1)) := Equiv.swap ⟨l - 1, by omega⟩ ⟨2 * n, by omega⟩
  have hp_val : ∀ a b : Fin (l + (2 * n + 1 - l)), p.1.val a b =
      q.val (τ ⟨a.1, by omega⟩) (τ ⟨b.1, by omega⟩) := fun a b ↦ by
    rw [hp, show swapLastUnit F hl (by omega) * unipotentLastCol F y * embedUpperLeft (2 * n) B *
      (swapLastUnit F hl (by omega))⁻¹ = permUnit F τ * q * (permUnit F τ)⁻¹ by
        simp [q, show swapLastUnit F hl (by omega : l ≤ 2 * n) = permUnit F τ from rfl, mul_assoc]]
    simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    have hcast : ∀ c : Fin (l + (2 * n + 1 - l)),
        Fin.cast (by omega : l + (2 * n + 1 - l) = 2 * n + 1) c = ⟨c.1, by omega⟩ := fun _ ↦ rfl
    rw [hcast, hcast, permUnit_conj_apply, Equiv.symm_swap]
  have hτL : ∀ u : Fin l, τ ⟨u.1, by omega⟩ =
      if u.1 < l - 1 then ⟨u.1, by omega⟩ else ⟨2 * n, by omega⟩ := fun u ↦ by
    dsimp only [τ]; by_cases hu : u.1 < l - 1
    · simp only [hu, ↓reduceIte]; exact Equiv.swap_apply_of_ne_of_ne
        (fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega)
        (fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega)
    · simp only [hu, ↓reduceIte, show (⟨u.1, by omega⟩ : Fin (2 * n + 1)) = ⟨l - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), Equiv.swap_apply_left]
  have hτR : ∀ u : Fin (2 * n + 1 - l), τ ⟨l + u.1, by omega⟩ =
      (secondCellRightIdx hl hln u).castSucc := fun u ↦ by
    dsimp only [τ, secondCellRightIdx]; by_cases hu : l + u.1 < 2 * n
    · simp only [hu, ↓reduceDIte]; exact Equiv.swap_apply_of_ne_of_ne
        (fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega)
        (fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega)
    · simp only [hu, ↓reduceDIte, show (⟨l + u.1, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * n, by omega⟩
        from Fin.ext (by dsimp; omega), Equiv.swap_apply_right]; rfl
  -- Step 3: read off the left and right Levi projection blocks.
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [twoBlockLeviProj_fst_apply, hp_val]; simp only [Fin.val_castAdd, hτL, hq]
    by_cases hi : i.1 < l - 1 <;> by_cases hj : j.1 < l - 1 <;>
      simp [hi, hj, show i.1 < 2 * n by omega, show j.1 < 2 * n by omega]
  · rw [twoBlockLeviProj_snd_apply, hp_val]
    simp only [Fin.val_natAdd, hτR, hq, Fin.val_castSucc, (secondCellRightIdx hl hln i).2,
      (secondCellRightIdx hl hln j).2, ↓reduceDIte, Fin.eta]

/-- Right coordinate map from blocks `(m, r)` into `Fin (2 * n + 1 - l)` for $M_{i,a}$. -/
@[expose] def secondCellRightConjMap {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) (x : Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a)) :
    Fin (2 * n + 1 - l) :=
  let v := (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inr x))).1
  if v = l - 1 then ⟨2 * n - l, by omega⟩ else ⟨v - l, by
    have := grassmannPerm_inr_ge (by omega : l - 1 ≤ n) ha x
    have := (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inr x))).2
    omega⟩

/-- Injectivity of `PaperLib.PadicGL.secondCellRightConjMap`. -/
lemma secondCellRightConjMap_inj {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) : Function.Injective (secondCellRightConjMap hl hln ha) := by
  intro x₁ x₂ hEq
  have := grassmannPerm_inr_ge (by omega : l - 1 ≤ n) ha x₁
  have := (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x₁))).2
  have := grassmannPerm_inr_ge (by omega : l - 1 ≤ n) ha x₂
  have := (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x₂))).2
  have hv := congrArg Fin.val hEq; dsimp only [secondCellRightConjMap] at hv
  by_cases h1 :
      (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x₁))).1 = l - 1 <;>
    by_cases h2 :
      (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x₂))).1 = l - 1 <;>
    simp only [h1, h2, ↓reduceIte] at hv <;> first | omega |
    exact Sum.inr.inj ((grassmannBlockEquiv (by omega) ha).injective
      ((grassmannPerm n (l - 1) a).injective (Fin.ext (by omega))))

private lemma secondCellRightIdx_conjMap {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) (x : Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a)) :
    secondCellRightIdx hl hln (secondCellRightConjMap hl hln ha x) =
      grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inr x)) := by
  have := grassmannPerm_inr_ge (by omega : l - 1 ≤ n) ha x
  have := (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x))).2
  ext; dsimp only [secondCellRightIdx, secondCellRightConjMap]
  by_cases h1 :
      (grassmannPerm n (l - 1) a (grassmannBlockEquiv (by omega) ha (.inr x))).1 = l - 1
  · simp [h1, show ¬ (l + (2 * n - l) < 2 * n) by omega]
  · have hlt2 : l + ((grassmannPerm n (l - 1) a
        (grassmannBlockEquiv (by omega) ha (.inr x))).1 - l) < 2 * n := by omega
    simp only [h1, ↓reduceIte, hlt2, ↓reduceDIte]; omega

private lemma grassmannRep_eq_permUnit (F : Type*) [Field F] (n k a : ℕ) :
    grassmannRep F n k a = permUnit F (grassmannPerm n k a) :=
  Units.ext ((grassmannRep_def F n k a).trans (permUnit_def F (grassmannPerm n k a)).symm)

private lemma grassmannPerm_involutive (n k a : ℕ) (u : Fin (2 * n)) :
    grassmannPerm n k a (grassmannPerm n k a u) = u := by
  conv_lhs => rw [← grassmannPerm_symm n k a]
  exact (grassmannPerm n k a).symm_apply_apply u

/-- Left coordinate permutation on `Fin l` matching `eL` with `(grassmannPerm ∘ .inl ∘ α)` and
sending the final `Fin 1` coordinate to `l - 1`. -/
@[expose] noncomputable def secondCellLeftPerm {d₁ d₂ n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) (eL : (Fin d₁ ⊕ Fin d₂) ⊕ Fin 1 ≃ Fin l)
    (α : Fin d₁ ⊕ Fin d₂ ≃ Fin (2 * a) ⊕ Fin (l - 1 - 2 * a)) : Equiv.Perm (Fin l) :=
  have hk : l - 1 ≤ n := by omega
  let fL : (Fin d₁ ⊕ Fin d₂) ⊕ Fin 1 → Fin l := fun
    | .inl x => ⟨(grassmannPerm n (l - 1) a (grassmannBlockEquiv hk ha (.inl (α x)))).1, by
        have := grassmannPerm_inl_lt hk ha (α x); omega⟩
    | .inr _ => ⟨l - 1, by omega⟩
  have hfL : Function.Injective fL := by
    rintro (x₁ | p₁) (x₂ | p₂) hEq
    · have hv : (fL (.inl x₁)).1 = (fL (.inl x₂)).1 := congrArg Fin.val hEq
      dsimp only [fL] at hv
      exact congrArg Sum.inl (α.injective (Sum.inl.inj ((grassmannBlockEquiv hk ha).injective
        ((grassmannPerm n (l - 1) a).injective (Fin.ext hv)))))
    · have hv := congrArg Fin.val hEq; dsimp only [fL] at hv
      have := grassmannPerm_inl_lt hk ha (α x₁); omega
    · have hv := congrArg Fin.val hEq; dsimp only [fL] at hv
      have := grassmannPerm_inl_lt hk ha (α x₂); omega
    · exact congrArg Sum.inr (Subsingleton.elim p₁ p₂)
  Equiv.ofBijective (fL ∘ eL.symm) (Finite.injective_iff_bijective.mp (hfL.comp eL.symm.injective))

/-- Conjugating the left Levi projection of `p` by `secondCellLeftPerm` extracts the block
matrix `Matrix.fromBlocks TL col 0 1` under `eL`. -/
lemma secondCellLeftConj_apply {F : Type*} [Field F] {d₁ d₂ n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1)
    (eL : (Fin d₁ ⊕ Fin d₂) ⊕ Fin 1 ≃ Fin l)
    (α : Fin d₁ ⊕ Fin d₂ ≃ Fin (2 * a) ⊕ Fin (l - 1 - 2 * a))
    (s : GL (Fin (2 * n)) F) (y : Fin (2 * n) → F)
    (p : twoBlockParabolic F l (2 * n + 1 - l))
    (hpL : ∀ i j : Fin l, ((twoBlockLeviProj F l (2 * n + 1 - l) p).1).val i j =
      if i.1 < l - 1 then
        if j.1 < l - 1 then
          (grassmannRep F n (l - 1) a * s * (grassmannRep F n (l - 1) a)⁻¹).val
            ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        else y ⟨i.1, by omega⟩
      else if j.1 < l - 1 then 0 else 1)
    (TL : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) F)
    (col : Matrix (Fin d₁ ⊕ Fin d₂) (Fin 1) F)
    (hTL : ∀ xi xj, s.val (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inl (α xi)))
      (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inl (α xj))) = TL xi xj)
    (hcol : ∀ xi, y (grassmannPerm n (l - 1) a
      (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inl (α xi)))) = col xi 0) :
    let σL := secondCellLeftPerm hl hln ha eL α
    ((permUnit F σL)⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * permUnit F σL).val =
      (Matrix.fromBlocks TL col 0 1).submatrix eL.symm eL.symm := by
  intro σL; have hk : l - 1 ≤ n := by omega
  have hw_eq := grassmannRep_eq_permUnit F n (l - 1) a
  have hperm_inv := grassmannPerm_involutive n (l - 1) a
  have hσL_inl : ∀ (u : Fin l) (x : Fin d₁ ⊕ Fin d₂), eL.symm u = .inl x →
      (σL u).1 = (grassmannPerm n (l - 1) a (grassmannBlockEquiv hk ha (.inl (α x)))).1 :=
    fun u x hu ↦ by
      dsimp only [σL, secondCellLeftPerm]; rw [Equiv.ofBijective_apply, Function.comp_apply, hu]
  have hσL_inr : ∀ (u : Fin l) (q : Fin 1), eL.symm u = .inr q → (σL u).1 = l - 1 :=
    fun u q hu ↦ by
      dsimp only [σL, secondCellLeftPerm]; rw [Equiv.ofBijective_apply, Function.comp_apply, hu]
  ext i j; rw [permUnit_inv_conj_apply σL, hpL, Matrix.submatrix_apply]
  rcases hx : eL.symm i with xi | pi <;> rcases hy : eL.symm j with xj | pj
  · have hσi := hσL_inl i xi hx; have hσj := hσL_inl j xj hy
    have hi_lt : (σL i).1 < l - 1 := hσi ▸ grassmannPerm_inl_lt hk ha (α xi)
    have hj_lt : (σL j).1 < l - 1 := hσj ▸ grassmannPerm_inl_lt hk ha (α xj)
    simp only [hi_lt, hj_lt, ↓reduceIte, hw_eq, permUnit_conj_apply, grassmannPerm_symm,
      Matrix.fromBlocks_apply₁₁]
    rw [show (⟨(σL i).1, by omega⟩ : Fin (2 * n)) =
          grassmannPerm n (l - 1) a (grassmannBlockEquiv hk ha (.inl (α xi))) from Fin.ext hσi,
      show (⟨(σL j).1, by omega⟩ : Fin (2 * n)) =
          grassmannPerm n (l - 1) a (grassmannBlockEquiv hk ha (.inl (α xj))) from Fin.ext hσj,
      hperm_inv, hperm_inv, hTL]
  · have hσi := hσL_inl i xi hx; have hσj := hσL_inr j pj hy
    have hi_lt : (σL i).1 < l - 1 := hσi ▸ grassmannPerm_inl_lt hk ha (α xi)
    cases Subsingleton.elim pj 0
    simp only [hi_lt, show ¬ ((σL j).1 < l - 1) by omega, ↓reduceIte, Matrix.fromBlocks_apply₁₂]
    rw [show (⟨(σL i).1, by omega⟩ : Fin (2 * n)) =
        grassmannPerm n (l - 1) a (grassmannBlockEquiv hk ha (.inl (α xi))) from Fin.ext hσi]
    exact hcol xi
  · have hσi := hσL_inr i pi hx; have hσj := hσL_inl j xj hy
    simp [show ¬ ((σL i).1 < l - 1) by omega, hσj ▸ grassmannPerm_inl_lt hk ha (α xj)]
  · have hσi := hσL_inr i pi hx; have hσj := hσL_inr j pj hy
    cases Subsingleton.elim pi pj
    simp [show ¬ ((σL i).1 < l - 1) by omega, show ¬ ((σL j).1 < l - 1) by omega]

/-- Right coordinate permutation on `Fin (2 * n + 1 - l)` matching `secondCellRightEquiv` with
`secondCellRightConjMap ∘ β`. -/
@[expose] noncomputable def secondCellRightPerm {n l a : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (ha : 2 * a ≤ l - 1) (β : Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a) ≃
      Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a)) :
    Equiv.Perm (Fin (2 * n + 1 - l)) :=
  let eR := secondCellRightEquiv hl hln ha
  Equiv.ofBijective (secondCellRightConjMap hl hln ha ∘ β ∘ eR.symm)
    (Finite.injective_iff_bijective.mp
      ((secondCellRightConjMap_inj hl hln ha).comp (β.injective.comp eR.symm.injective)))

/-- Conjugating the right Levi projection of `p` by `secondCellRightPerm` extracts the block
matrix `BR` under `secondCellRightEquiv`. -/
lemma secondCellRightConj_apply {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1)
    (β : Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a) ≃
      Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a))
    (s : GL (Fin (2 * n)) F) (p : twoBlockParabolic F l (2 * n + 1 - l))
    (hpR : ∀ i j : Fin (2 * n + 1 - l), ((twoBlockLeviProj F l (2 * n + 1 - l) p).2).val i j =
      (grassmannRep F n (l - 1) a * s * (grassmannRep F n (l - 1) a)⁻¹).val
        (secondCellRightIdx hl hln i) (secondCellRightIdx hl hln j))
    (BR : Matrix (Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a))
      (Fin (2 * (n - (l - 1) + a)) ⊕ Fin (l - 1 - 2 * a)) F)
    (hBR : ∀ xi xj, s.val (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inr (β xi)))
      (grassmannBlockEquiv (by omega : l - 1 ≤ n) ha (.inr (β xj))) = BR xi xj) :
    let σR := secondCellRightPerm hl hln ha β
    ((permUnit F σR)⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * permUnit F σR).val =
      BR.submatrix (secondCellRightEquiv hl hln ha).symm
        (secondCellRightEquiv hl hln ha).symm := by
  intro σR
  have hw_eq := grassmannRep_eq_permUnit F n (l - 1) a
  have hperm_inv := grassmannPerm_involutive n (l - 1) a
  have hσR : ∀ u : Fin (2 * n + 1 - l), σR u =
      secondCellRightConjMap hl hln ha (β ((secondCellRightEquiv hl hln ha).symm u)) := fun u ↦ by
    dsimp only [σR, secondCellRightPerm]; rw [Equiv.ofBijective_apply]; rfl
  ext i j; rw [permUnit_inv_conj_apply σR, hpR, Matrix.submatrix_apply, hσR i, hσR j,
    secondCellRightIdx_conjMap, secondCellRightIdx_conjMap, hw_eq, permUnit_conj_apply,
    grassmannPerm_symm, hperm_inv, hperm_inv, hBR]

/-- Transport of the fiber shear vector `x - (w * s * w⁻¹) x` back along `grassmannPerm`. -/
lemma grassmannRep_fiber_shear_apply {F : Type*} [Field F] {n k a : ℕ}
    (s : GL (Fin (2 * n)) F) (v : Fin (2 * n) → F) (u : Fin (2 * n)) :
    let w := grassmannRep F n k a; let x := w.val.mulVec v
    (x - (w * s * w⁻¹).val.mulVec x) (grassmannPerm n k a u) = (v - s.val.mulVec v) u := by
  intro w x
  have hw_eq : w = permUnit F (grassmannPerm n k a) := grassmannRep_eq_permUnit F n k a
  have h1 : x - (w * s * w⁻¹).val.mulVec x = w.val.mulVec (v - s.val.mulVec v) := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, show w * s * w⁻¹ * w = w * s by group,
      Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  rw [h1, hw_eq, permUnit_mulVec]
  exact congrArg (v - s.val.mulVec v) ((grassmannPerm n k a).symm_apply_apply u)

private lemma embedUpperLeft_eq_imp {F : Type*} [Field F] {m : ℕ} {s s' : GL (Fin m) F}
    (h : embedUpperLeft m s = embedUpperLeft m s') : s = s' :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simpa [embedUpperLeft_val, i.2, j.2] using
      congrArg (fun M : GL (Fin (m + 1)) F ↦ M.val i.castSucc j.castSucc) h

end SecondCellInfrastructure

/-! ### Section 2: Levi model subgroup $M_{1,a}$ and conjugacy theorem -/

section SecondCellModel1

private lemma secondCellLeviSet1_eq_conj (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (leviImageSubgroup (by omega : l ≤ 2 * n + 1) (oddOrbitStabP F hl hln 0 a) : Set _) =
        (MulAut.conj c) ''
          {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F |
            ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
              (h : antiDiagSymplectic F (n - (l - 1) + a))
              (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
              (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
              x.1.val = secondCell1LeftMat hl ha sA.1.val g.val U ∧
              x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K} := by
  have hk : l - 1 ≤ n := by omega
  let c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F :=
    (permUnit F (secondCellLeftPerm hl hln ha (secondCell1LeftEquiv hl ha) (Equiv.refl _)),
     permUnit F (secondCellRightPerm hl hln ha (Equiv.refl _)))
  have hle : oddOrbitStabP F hl hln 0 a ≤ twoBlockParabolicFin F l (by omega) := fun _ hp ↦ by
    rw [oddOrbitStabP_def] at hp; exact hp.1
  refine ⟨c, (leviImage_eq_conj_iff (by omega) _ hle c _).mpr ?_⟩
  let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
  let w := grassmannRep F n (l - 1) a; let ω := swapLastUnit F hl (by omega : l ≤ 2 * n)
  have hs_blocks : ∀ {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
      {g : GL (Fin (l - 1 - 2 * a)) F} {h : antiDiagSymplectic F (n - (l - 1) + a)}
      {U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F}
      {X : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * (n - (l - 1) + a))) F}
      {Z : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) F}
      {V : Matrix (Fin (2 * a)) (Fin (l - 1 - 2 * a)) F}
      {K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F},
      s.val = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val
        h.1.val U X Z V K →
      ∀ (p : twoBlockParabolic F l (2 * n + 1 - l)),
        p.1 = e (ω * unipotentLastCol F 0 * embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹) →
        (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1).val =
          secondCell1LeftMat hl ha sA.1.val g.val U ∧
        (c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2).val =
          secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K := by
    intro s sA g h U X Z V K hs p hp
    obtain ⟨hpL, hpR⟩ := secondCell_omega_levi_apply hl hln (w * s * w⁻¹) 0 p hp
    have hsub := grassmannStabBlockMat_submatrix hk ha sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V K
    refine ⟨secondCellLeftConj_apply hl hln ha (secondCell1LeftEquiv hl ha) (Equiv.refl _) s 0 p
        hpL (Matrix.fromBlocks sA.1.val 0 U g.val) 0 (fun xi xj ↦ ?_) (fun _ ↦ rfl),
      secondCellRightConj_apply hl hln ha (Equiv.refl _) s p hpR _ fun xi xj ↦ ?_⟩
    · rw [hs]; simpa [Matrix.submatrix_apply] using congrArg (fun M ↦ M (.inl xi) (.inl xj)) hsub
    · rw [hs]; simpa [Matrix.submatrix_apply] using congrArg (fun M ↦ M (.inr xi) (.inr xj)) hsub
  -- Step 1: forward inclusion `pr_M(P_{1,a}) ⊆ c M_{1,a} c⁻¹`.
  constructor
  · intro p0 hp0 p hp
    obtain ⟨s, hsH, hp0_eq⟩ := (mem_oddOrbitStabP_iff hl hln 0 a p0).mp hp0
    simp only [oddOrbitFiberVec_zero, Matrix.mulVec_zero, sub_self] at hp0_eq
    obtain ⟨s', hsS', hsEq⟩ := (mem_oddOrbitStabH_zero_iff hl hln a _).mp hsH
    cases embedUpperLeft_eq_imp hsEq.symm
    obtain ⟨sA, g, h, U, X, Z, _, hs_mat⟩ := (grassmannStabilizer_block_iff hk ha s).mp hsS'
    obtain ⟨hL, hR⟩ := hs_blocks hs_mat p (hp.trans (congrArg e hp0_eq))
    exact ⟨sA, g, h, U, _, hL, hR⟩
  -- Step 2: backward inclusion `c M_{1,a} c⁻¹ ⊆ pr_M(P_{1,a})`.
  · rintro m ⟨sA, g, h, U, K, hm1, hm2⟩
    obtain ⟨Z, s, hsS, _, hs_mat, -⟩ := exists_grassmannStabilizer_lift hk ha sA g h U K 0
    let p0 := ω * unipotentLastCol F 0 * embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹
    refine ⟨p0, (mem_oddOrbitStabP_iff hl hln 0 a p0).mpr ⟨s,
        (mem_oddOrbitStabH_zero_iff hl hln a _).mpr ⟨s, hsS, rfl⟩, by simp [p0, w, ω]⟩,
      fun p hp ↦ ?_⟩
    obtain ⟨hL, hR⟩ := hs_blocks hs_mat p hp
    exact ⟨hL.trans hm1.symm, hR.trans hm2.symm⟩

/-- **Second-cell Levi model subgroup $M_{1,a}$ (`eq:M1a`)** inside
$\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($1 \le l \le n$, $2a \le l - 1$). -/
@[expose] def secondCellLeviModel1 (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    Subgroup (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F) where
  carrier := {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
    (h : antiDiagSymplectic F (n - (l - 1) + a))
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
    (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
    x.1.val = secondCell1LeftMat hl ha sA.1.val g.val U ∧
    x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K}
  one_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet1_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).1
  mul_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet1_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.1
  inv_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet1_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.2

/-- Underlying carrier set of `PaperLib.PadicGL.secondCellLeviModel1`. -/
lemma secondCellLeviModel1_def (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    (secondCellLeviModel1 F hl hln ha : Set (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)) =
      {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
        (h : antiDiagSymplectic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
        x.1.val = secondCell1LeftMat hl ha sA.1.val g.val U ∧
        x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K} := rfl

/-- Membership characterization for `PaperLib.PadicGL.secondCellLeviModel1`. -/
@[grind =] lemma mem_secondCellLeviModel1_iff {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1)
    {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F} :
    x ∈ secondCellLeviModel1 F hl hln ha ↔
      ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
        (h : antiDiagSymplectic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
        x.1.val = secondCell1LeftMat hl ha sA.1.val g.val U ∧
        x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K := Iff.rfl

/-- **Second-cell Levi projection conjugacy for $P_{1,a}$ (`eq:M1a`)**: for $1 \le l \le n$ and
$2a \le l - 1$, $\mathrm{pr}_M(P_{1,a})$ is conjugate in $\mathrm{GL}_l(F) \times
\mathrm{GL}_{2n+1-l}(F)$ to `secondCellLeviModel1 F hl hln ha`. -/
theorem oddOrbitStabP_zero_leviProj_range (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    let e : GL (Fin (2 * n + 1)) F ≃* GL (Fin (l + (2 * n + 1 - l))) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (twoBlockLeviProj F l (2 * n + 1 - l)) ''
          {p : twoBlockParabolic F l (2 * n + 1 - l) |
            p.1 ∈ (oddOrbitStabP F hl hln 0 a).map e.toMonoidHom} =
        ((secondCellLeviModel1 F hl hln ha).map (MulAut.conj c).toMonoidHom : Set _) :=
  secondCellLeviSet1_eq_conj F hl hln ha

end SecondCellModel1

/-! ### Section 3: Levi model subgroup $M_{2,a}$, conjugacy theorem, and witnesses -/

section SecondCellModel2

private lemma neg_first_col_X_eq_Kminus {F : Type*} [Field F] {m2 r : ℕ} (hm2 : 1 ≤ m2)
    (g : GL (Fin r) F) (h : GL (Fin (2 * m2)) F) (hh : h ∈ symplecticMirabolic F m2)
    (X : Matrix (Fin r) (Fin (2 * m2)) F) :
    let K := h.val * antiDiagJ F m2 * Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val
    let KminusT : Matrix (Fin r) (Fin 1) F :=
      Matrix.of fun j _ ↦ K ⟨2 * m2 - 1, by omega⟩ j
    ∀ p : Fin r, -X p ⟨0, by omega⟩ = (g.val * antiDiagMat F r * KminusT) p 0 := by
  intro K KminusT p
  -- Step 1: use `h ∈ symplecticMirabolic` to express `hᵀ J K` and read off the last row of `K`.
  obtain ⟨hh_sp, hh_fix⟩ := (mem_symplecticMirabolic_iff F).mp hh
  have hm_pos : 0 < 2 * m2 := by omega
  have hh_col0 : ∀ c : Fin (2 * m2), h.val c ⟨0, hm_pos⟩ = if c.1 = 0 then 1 else 0 := fun c ↦ by
    have h0 := congrFun (hh_fix hm_pos) c
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h0
    simpa [Fin.ext_iff] using h0
  have hK_rel : h.valᵀ * antiDiagJ F m2 * K =
      -(Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val) := by
    dsimp only [K]
    calc _ = ((h.valᵀ * antiDiagJ F m2 * h.val) * antiDiagJ F m2) *
              (Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val) := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [hh_sp, antiDiagJ_mul_self, Matrix.neg_mul, Matrix.one_mul]
  have hK_last : ∀ j : Fin r, K ⟨2 * m2 - 1, by omega⟩ j =
      -(Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val) ⟨0, hm_pos⟩ j := fun j ↦ by
    have hrow0 := congrArg (fun M : Matrix (Fin (2 * m2)) (Fin r) F ↦ M ⟨0, hm_pos⟩ j) hK_rel
    rw [Matrix.neg_apply] at hrow0
    rw [← hrow0, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hm_pos⟩
      (fun c _ hc ↦ by rw [Matrix.transpose_apply, hh_col0 c]
                       simp [show c.1 ≠ 0 from fun h0 ↦ hc (Fin.ext h0)])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0), Matrix.transpose_apply, hh_col0 ⟨0, hm_pos⟩]
    simp only [↓reduceIte, one_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨2 * m2 - 1, by omega⟩
      (fun b _ hb ↦ by rw [antiDiagJ_apply]; simp [show 0 < m2 by omega,
                         show b.1 ≠ 2 * m2 - 1 from fun h0 ↦ hb (Fin.ext h0)])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0), antiDiagJ_apply]
    simp [show 0 < m2 by omega]
  -- Step 2: rewrite `KminusT` via `(antiDiagInvTranspose g)ᵀ w₀ = w₀ g⁻¹` and multiply by `g w₀`.
  have hKT : KminusT = -(antiDiagMat F r * g.inv *
      Matrix.replicateCol (Fin 1) (fun i ↦ X i ⟨0, hm_pos⟩)) := by
    ext j q; cases Subsingleton.elim q 0
    dsimp only [KminusT, Matrix.of_apply]; rw [hK_last j]
    have htr : (Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val) ⟨0, hm_pos⟩ j =
        ((antiDiagInvTranspose g).valᵀ * antiDiagMat F r * X) j ⟨0, hm_pos⟩ := by
      simpa only [Matrix.transpose_mul, antiDiagMat_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc] using (Matrix.transpose_apply
          (Xᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val) j ⟨0, hm_pos⟩).symm
    have hgw : (antiDiagInvTranspose g).valᵀ * antiDiagMat F r = antiDiagMat F r * g.inv := by
      rw [coe_antiDiagInvTranspose, Matrix.transpose_mul, Matrix.transpose_mul,
        antiDiagMat_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
        antiDiagMat_mul_self, Matrix.mul_one]
    rw [htr, hgw, Matrix.neg_apply]; simp [Matrix.mul_apply]
  have hmul : g.val * antiDiagMat F r * KminusT =
      -(Matrix.replicateCol (Fin 1) fun i ↦ X i ⟨0, hm_pos⟩) := by
    rw [hKT, Matrix.mul_neg]; congr 1
    calc _ = (g.val * ((antiDiagMat F r * antiDiagMat F r) * g.inv)) *
              Matrix.replicateCol (Fin 1) (fun i ↦ X i ⟨0, hm_pos⟩) := by
                simp only [Matrix.mul_assoc]
      _ = _ := by rw [antiDiagMat_mul_self, Matrix.one_mul, g.val_inv, Matrix.one_mul]
  rw [hmul, Matrix.neg_apply, Matrix.replicateCol_apply]

private lemma secondCellLeviSet2_eq_conj (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (leviImageSubgroup (by omega : l ≤ 2 * n + 1) (oddOrbitStabP F hl hln 1 a) : Set _) =
        (MulAut.conj c) ''
          {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F |
            ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
              (h : symplecticMirabolic F (n - (l - 1) + a))
              (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
              (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
              x.1.val = secondCell2LeftMat hl hln ha g.val sA.1.val U K ∧
              x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K} := by
  have hk : l - 1 ≤ n := by omega
  let swapInl : Fin (l - 1 - 2 * a) ⊕ Fin (2 * a) ≃ Fin (2 * a) ⊕ Fin (l - 1 - 2 * a) :=
    Equiv.sumComm _ _
  let c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F :=
    (permUnit F (secondCellLeftPerm hl hln ha (secondCell2LeftEquiv hl ha) swapInl),
     permUnit F (secondCellRightPerm hl hln ha (Equiv.refl _)))
  have hle : oddOrbitStabP F hl hln 1 a ≤ twoBlockParabolicFin F l (by omega) := fun _ hp ↦ by
    rw [oddOrbitStabP_def] at hp; exact hp.1
  refine ⟨c, (leviImage_eq_conj_iff (by omega) _ hle c _).mpr ?_⟩
  let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
  let w := grassmannRep F n (l - 1) a; let v2 := oddOrbitFiberVec F n l 1 a
  let x2 := w.val.mulVec v2; let ω := swapLastUnit F hl (by omega : l ≤ 2 * n)
  have hv2_eb : v2 = Pi.single (grassmannBlockEquiv hk ha (.inr (.inl ⟨0, by omega⟩))) 1 := by
    dsimp only [v2]; rw [oddOrbitFiberVec_one]
    simp only [show l - 1 - a < 2 * n by omega, ↓reduceDIte]; congr 1
  have hs_blocks : ∀ {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
      {g : GL (Fin (l - 1 - 2 * a)) F} {h : symplecticMirabolic F (n - (l - 1) + a)}
      {U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F}
      {X : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * (n - (l - 1) + a))) F}
      {Z : Matrix (Fin (l - 1 - 2 * a)) (Fin (l - 1 - 2 * a)) F}
      {V : Matrix (Fin (2 * a)) (Fin (l - 1 - 2 * a)) F}
      {K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F},
      K = h.1.val * antiDiagJ F (n - (l - 1) + a) * Xᵀ * antiDiagMat F (l - 1 - 2 * a) *
        (antiDiagInvTranspose g).val →
      s.val = grassmannStabBlockMat hk ha sA.1.val g.val (antiDiagInvTranspose g).val
        h.1.val U X Z V K →
      ∀ (p : twoBlockParabolic F l (2 * n + 1 - l)),
        p.1 = e (ω * unipotentLastCol F (x2 - (w * s * w⁻¹).val.mulVec x2) *
          embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹) →
        (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1).val =
          secondCell2LeftMat hl hln ha g.val sA.1.val U K ∧
        (c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2).val =
          secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K := by
    intro s sA g h U X Z V K hK hs p hp
    obtain ⟨hpL, hpR⟩ := secondCell_omega_levi_apply hl hln (w * s * w⁻¹)
      (x2 - (w * s * w⁻¹).val.mulVec x2) p hp
    have hsub := grassmannStabBlockMat_submatrix hk ha sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V K
    have hX_col := neg_first_col_X_eq_Kminus (by omega : 1 ≤ n - (l - 1) + a) g h.1 h.2 X
    refine ⟨secondCellLeftConj_apply hl hln ha (secondCell2LeftEquiv hl ha) swapInl s
        (x2 - (w * s * w⁻¹).val.mulVec x2) p hpL (Matrix.fromBlocks g.val U 0 sA.1.val) _
        (fun xi xj ↦ ?_) (fun xi ↦ ?_),
      secondCellRightConj_apply hl hln ha (Equiv.refl _) s p hpR _ fun xi xj ↦ ?_⟩
    · rw [hs]; have h0 := congrArg (fun M ↦ M (.inl (swapInl xi)) (.inl (swapInl xj))) hsub
      rcases xi with ri | ai <;> rcases xj with rj | aj <;>
        simpa [Matrix.submatrix_apply, swapInl] using h0
    · rw [grassmannRep_fiber_shear_apply s v2, Pi.sub_apply, hv2_eb, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.single_eq_of_ne (fun h0 ↦ by
          have := (grassmannBlockEquiv hk ha).injective h0; simp at this), hs]
      have h0 := congrArg (fun M ↦ M (.inl (swapInl xi)) (.inr (.inl ⟨0, by omega⟩))) hsub
      rw [Matrix.submatrix_apply] at h0; rw [h0]
      rcases xi with ri | ai
      · simp only [swapInl, Equiv.sumComm_apply, Sum.swap_inl, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, zero_sub, hX_col ri, hK, Matrix.of_apply]
      · simp only [swapInl, Equiv.sumComm_apply, Sum.swap_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero, Matrix.of_apply]
    · rw [hs]; simpa [Matrix.submatrix_apply] using congrArg (fun M ↦ M (.inr xi) (.inr xj)) hsub
  -- Step 1: forward inclusion `pr_M(P_{2,a}) ⊆ c M_{2,a} c⁻¹`.
  constructor
  · intro p0 hp0 p hp
    obtain ⟨s, hsH, hp0_eq⟩ := (mem_oddOrbitStabP_iff hl hln 1 a p0).mp hp0
    obtain ⟨s', hsS', -, hsEq⟩ := (mem_oddOrbitStabH_iff hl hln 1 a _).mp hsH
    cases embedUpperLeft_eq_imp hsEq.symm
    obtain ⟨sA, g, h, U, X, Z, _, hs_mat⟩ := (grassmannStabilizer_block_iff hk ha s).mp hsS'
    have hh_mir := (mem_oddOrbitStabH_one_block_iff hl hln ha hsS' hs_mat).mp hsH
    obtain ⟨hL, hR⟩ := hs_blocks (h := ⟨h.1, hh_mir⟩) rfl hs_mat p (hp.trans (congrArg e hp0_eq))
    exact ⟨sA, g, ⟨h.1, hh_mir⟩, U, _, hL, hR⟩
  -- Step 2: backward inclusion `c M_{2,a} c⁻¹ ⊆ pr_M(P_{2,a})`.
  · rintro m ⟨sA, g, h, U, K, hm1, hm2⟩
    have hh_sp : h.1 ∈ antiDiagSymplectic F (n - (l - 1) + a) :=
      ((mem_symplecticMirabolic_iff F).mp h.2).1
    obtain ⟨Z, s, hsS, hK, hs_mat, -⟩ :=
      exists_grassmannStabilizer_lift hk ha sA g ⟨h.1, hh_sp⟩ U K 0
    have hsH := (mem_oddOrbitStabH_one_block_iff hl hln ha hsS hs_mat).mpr h.2
    let p0 := ω * unipotentLastCol F (x2 - (w * s * w⁻¹).val.mulVec x2) *
      embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹
    refine ⟨p0, (mem_oddOrbitStabP_iff hl hln 1 a p0).mpr ⟨s, hsH, rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨hL, hR⟩ := hs_blocks (h := h) hK hs_mat p hp
    exact ⟨hL.trans hm1.symm, hR.trans hm2.symm⟩

/-- **Second-cell Levi model subgroup $M_{2,a}$ (`eq:M2a`)** inside
$\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($1 \le l \le n$, $2a \le l - 1$). -/
@[expose] def secondCellLeviModel2 (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    Subgroup (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F) where
  carrier := {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
    (h : symplecticMirabolic F (n - (l - 1) + a))
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
    (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
    x.1.val = secondCell2LeftMat hl hln ha g.val sA.1.val U K ∧
    x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K}
  one_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet2_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).1
  mul_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet2_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.1
  inv_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet2_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.2

/-- Underlying carrier set of `PaperLib.PadicGL.secondCellLeviModel2`. -/
lemma secondCellLeviModel2_def (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    (secondCellLeviModel2 F hl hln ha : Set (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)) =
      {x | ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
        (h : symplecticMirabolic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
        x.1.val = secondCell2LeftMat hl hln ha g.val sA.1.val U K ∧
        x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K} := rfl

/-- Membership characterization for `PaperLib.PadicGL.secondCellLeviModel2`. -/
@[grind =] lemma mem_secondCellLeviModel2_iff {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1)
    {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F} :
    x ∈ secondCellLeviModel2 F hl hln ha ↔
      ∃ (sA : antiDiagSymplectic F a) (g : GL (Fin (l - 1 - 2 * a)) F)
        (h : symplecticMirabolic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a)) F),
        x.1.val = secondCell2LeftMat hl hln ha g.val sA.1.val U K ∧
        x.2.val = secondCellRightMat hl hln ha h.1.val (antiDiagInvTranspose g).val K := Iff.rfl

/-- **Second-cell Levi projection conjugacy for $P_{2,a}$ (`eq:M2a`)**: for $1 \le l \le n$ and
$2a \le l - 1$, $\mathrm{pr}_M(P_{2,a})$ is conjugate in $\mathrm{GL}_l(F) \times
\mathrm{GL}_{2n+1-l}(F)$ to `secondCellLeviModel2 F hl hln ha`. -/
theorem oddOrbitStabP_one_leviProj_range (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a ≤ l - 1) :
    let e : GL (Fin (2 * n + 1)) F ≃* GL (Fin (l + (2 * n + 1 - l))) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (twoBlockLeviProj F l (2 * n + 1 - l)) ''
          {p : twoBlockParabolic F l (2 * n + 1 - l) |
            p.1 ∈ (oddOrbitStabP F hl hln 1 a).map e.toMonoidHom} =
        ((secondCellLeviModel2 F hl hln ha).map (MulAut.conj c).toMonoidHom : Set _) :=
  secondCellLeviSet2_eq_conj F hl hln ha

/-- `[Nontrivial]` positive and negative witnesses over `ℚ` for `secondCellLeviModel1` and
`secondCellLeviModel2` at $(n, l, a) = (2, 2, 0)$ inside $\mathrm{GL}_2(\mathbb{Q}) \times
\mathrm{GL}_3(\mathbb{Q})$. -/
theorem exists_secondCellLeviModel12_nontrivial :
    let hln : 2 ≤ 2 := le_rfl
    let hl : 1 ≤ 2 := by decide
    let ha1 : 2 * 0 ≤ 2 - 1 := by decide
    (∃ x ∈ secondCellLeviModel1 ℚ hl hln ha1, x ≠ 1) ∧
    (∃ y : GL (Fin 2) ℚ × GL (Fin 3) ℚ, y ∉ secondCellLeviModel1 ℚ hl hln ha1) ∧
    (∃ x ∈ secondCellLeviModel2 ℚ hl hln ha1, x ≠ 1) ∧
    (∃ y : GL (Fin 2) ℚ × GL (Fin 3) ℚ, y ∉ secondCellLeviModel2 ℚ hl hln ha1) := by
  intro hln hl ha1
  let u2 : GL (Fin 2) ℚ := unipotentLastCol ℚ (fun _ : Fin 1 ↦ (1 : ℚ))
  have hu2_sp : u2 ∈ antiDiagSymplectic ℚ 1 := by
    rw [mem_antiDiagSymplectic_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2, Matrix.mul_apply, Fin.sum_univ_two, antiDiagJ_apply, unipotentLastCol_apply]
  have hu2_mir : u2 ∈ symplecticMirabolic ℚ 1 := by
    rw [mem_symplecticMirabolic_iff]
    refine ⟨hu2_sp, fun _ ↦ funext fun i ↦ ?_⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    fin_cases i <;> simp [u2, unipotentLastCol_apply]
  have hu2_ne : u2.val 0 1 ≠ 0 := by simp [u2, unipotentLastCol_apply]
  let m2 := secondCellRightMat hl hln ha1 u2.val (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
  let m2i := secondCellRightMat hl hln ha1 u2.inv (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
  have hm2_mul : m2 * m2i = 1 := by
    simp only [m2, m2i, secondCellRightMat, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      u2.val_inv, mul_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  let gR : GL (Fin 3) ℚ := ⟨m2, m2i, hm2_mul, mul_eq_one_comm.mp hm2_mul⟩
  have hgR_eq : gR.val = secondCellRightMat hl hln ha1 u2.val
      (antiDiagInvTranspose (1 : GL (Fin 1) ℚ)).val 0 := by
    simp only [gR, m2, map_one, Units.val_one]
  have hgR_ne : ((1 : GL (Fin 2) ℚ), gR) ≠ 1 := fun hEq ↦ hu2_ne (by
    have h0 := congrArg (fun p : GL (Fin 2) ℚ × GL (Fin 3) ℚ ↦
      p.2.val (secondCellRightEquiv hl hln ha1 (.inl 0))
        (secondCellRightEquiv hl hln ha1 (.inl 1))) hEq
    simpa [gR, m2, secondCellRightMat, Matrix.submatrix_apply,
      (secondCellRightEquiv hl hln ha1).injective.eq_iff] using h0)
  let bad2 : GL (Fin 2) ℚ := permUnit ℚ (Equiv.swap (0 : Fin 2) 1)
  have he2_0 : (secondCell2LeftEquiv hl ha1).symm 0 = .inl (.inl 0) := by decide
  have he2_1 : (secondCell2LeftEquiv hl ha1).symm 1 = .inr 0 := by decide
  refine ⟨⟨(1, gR), (mem_secondCellLeviModel1_iff hl hln ha1).mpr
      ⟨1, 1, ⟨u2, hu2_sp⟩, 0, 0, ?_, hgR_eq⟩, hgR_ne⟩,
    ⟨(bad2, 1), fun hmem ↦ ?_⟩,
    ⟨(1, gR), (mem_secondCellLeviModel2_iff hl hln ha1).mpr
      ⟨1, 1, ⟨u2, hu2_mir⟩, 0, 0, ?_, hgR_eq⟩, hgR_ne⟩,
    ⟨(bad2, 1), fun hmem ↦ ?_⟩⟩
  · simp [secondCell1LeftMat, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · obtain ⟨_, _, _, _, _, hL, -⟩ := (mem_secondCellLeviModel1_iff hl hln ha1).mp hmem
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hL
    have he1_0 : (secondCell1LeftEquiv hl ha1).symm 0 = .inl (.inr 0) := by decide
    have he1_1 : (secondCell1LeftEquiv hl ha1).symm 1 = .inr 0 := by decide
    simp [bad2, permUnit_apply, secondCell1LeftMat, Matrix.submatrix_apply, he1_0, he1_1] at h0
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [secondCell2LeftMat, Matrix.submatrix_apply, he2_0, he2_1]
  · obtain ⟨_, _, _, _, _, hL, -⟩ := (mem_secondCellLeviModel2_iff hl hln ha1).mp hmem
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hL
    simp [bad2, permUnit_apply, secondCell2LeftMat, Matrix.submatrix_apply, he2_0, he2_1] at h0

end SecondCellModel2

end PaperLib.PadicGL
