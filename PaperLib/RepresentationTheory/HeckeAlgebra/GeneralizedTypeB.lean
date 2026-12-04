module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.TypeAHeckeAlgebra.Basis
public import TauCeti.Algebra.TypeAHeckeAlgebra.CosetBasis
public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.GroupTheory.Coxeter.Artin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Generalized Type-B Hecke Algebras and Bernstein Looping Elements

Let $R$ be a commutative ring and $u \in R^\times$. For each $n \in \mathbb{N}$, the
**generalized type-$B$ Hecke algebra** $\mathcal{H}_{1,n}(u)$ (`HeckeAlgebra.GeneralizedTypeB`,
also known as the affine Hecke algebra of type $A$ on $n$ strands, or the quotient of the type-$B_n$
Artin–Tits group algebra by the quadratic relations on the finite braiding generators only) is the
unital associative $R$-algebra presented as the quotient of the group algebra
$R[\mathcal{A}(B_n)]$ of the type-$B_n$ Artin–Tits group by the single-strand quadratic relations
$$g_i^2 = (u - u^{-1}) g_i + 1 \qquad (0 \le i < n - 1)$$
on the braiding generators $g_0, \dots, g_{n-2}$, with no quadratic relation imposed on the
invertible loop generator $t$.

In Mathlib's indexing of `CoxeterMatrix.B n` on `Fin n`, the entry $4$ occurs between `n - 1` and
`n - 2`. Placing $t$ at `n - 1` and $g_i$ at `n - 2 - i` makes `Fin.succ` preserve
`CoxeterMatrix.B` strictly and induces the natural strand-inclusion tower
$\mathcal{H}_{1,n}(u) \hookrightarrow \mathcal{H}_{1,n+1}(u)$.

## Main declarations

* `HeckeAlgebra.coxeterMatrixBInfty`: the infinite type-$B$ Coxeter matrix on $\mathbb{N}$.
* `HeckeAlgebra.GeneralizedTypeB`, `HeckeAlgebra.GeneralizedTypeB.t`,
  `HeckeAlgebra.GeneralizedTypeB.unitT`, `HeckeAlgebra.GeneralizedTypeB.g`,
  `HeckeAlgebra.GeneralizedTypeB.unitG`, `HeckeAlgebra.GeneralizedTypeB.artinHom`,
  `HeckeAlgebra.GeneralizedTypeB.lift`, `HeckeAlgebra.GeneralizedTypeB.hom_ext`,
  `HeckeAlgebra.GeneralizedTypeB.algEquivZero`,
  `HeckeAlgebra.GeneralizedTypeB.typeAHom`, `HeckeAlgebra.GeneralizedTypeB.gOld`,
  `HeckeAlgebra.GeneralizedTypeB.strandIncl`: presentation, universal property, Lambropoulou
  normalization ($q = u^2$), type-$A$ embedding, and strand inclusions.
* `HeckeAlgebra.GeneralizedTypeB.unitLoop`, `HeckeAlgebra.GeneralizedTypeB.loop`,
  `HeckeAlgebra.GeneralizedTypeB.unitConjLoop`, `HeckeAlgebra.GeneralizedTypeB.conjLoop`:
  Bernstein looping elements $t_k$ and conjugated looping elements $t'_k$, with full Bernstein
  commutation and Lambropoulou commutator relations.
-/

public section

namespace HeckeAlgebra

/-! ### 0. Infinite Type-B Coxeter Matrix and Index Helpers -/

/-- The infinite type-$B$ Coxeter matrix on $\mathbb{N}$: entry $0$ is the loop vertex with
$M_{0,1} = M_{1,0} = 4$, adjacent vertices $k + 1, k + 2$ have $M_{k+1,k+2} = 3$, and all other
off-diagonal entries equal $2$. -/
def coxeterMatrixBInfty : CoxeterMatrix ℕ where
  M := Matrix.of fun i j : ℕ ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (j = 0 ∧ i = 1) then 4
    else if j + 1 = i ∨ i + 1 = j then 3
    else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> omega
  diagonal i := by simp
  off_diagonal i j h := by
    simp only [Matrix.of_apply, h, ↓reduceIte]
    split_ifs <;> decide

/-- Evaluation of `HeckeAlgebra.coxeterMatrixBInfty` on indices `i, j : ℕ`. -/
lemma coxeterMatrixBInfty_apply (i j : ℕ) :
    coxeterMatrixBInfty i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (j = 0 ∧ i = 1) then 4
      else if j + 1 = i ∨ i + 1 = j then 3
      else 2 := (rfl)

private lemma prod_map_alternatingWord_four {B N : Type*} [Monoid N] (f : B → N) (i j : B) :
    ((CoxeterSystem.alternatingWord i j 4).map f).prod = f i * f j * f i * f j := by
  rw [TauCeti.prod_map_alternatingWord]
  simp [show ¬Odd 4 by decide, pow_two, mul_assoc]

private lemma map_alternatingWord {B C : Type*} (f : B → C) (i j : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i j m).map f = CoxeterSystem.alternatingWord (f i) (f j) m := by
  induction m generalizing i j with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ,
      List.map_concat, ih]

private lemma coxeterMatrixB_apply (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.B n i j =
      if i = j then 1
      else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4
      else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3
      else 2 := rfl

private lemma coxeterMatrixB_succ_succ (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.B (n + 1) i.succ j.succ = CoxeterMatrix.B n i j := by
  simp only [coxeterMatrixB_apply, Fin.succ_inj, Fin.val_succ]
  split_ifs <;> omega

private lemma coxeterMatrixB_eq_coxeterMatrixBInfty (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.B n i j = coxeterMatrixBInfty (n - 1 - i.1) (n - 1 - j.1) := by
  simp only [coxeterMatrixB_apply, coxeterMatrixBInfty_apply]
  have hi := i.2
  have hj := j.2
  by_cases hij : i = j
  · subst hij; simp
  · have hne : n - 1 - i.1 ≠ n - 1 - j.1 := fun h ↦ hij (Fin.ext (by omega))
    simp only [hij, hne, ↓reduceIte]
    split_ifs <;> omega

private def braidIdx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨n - 2 - i.1, by omega⟩

private lemma coxeterMatrixB_loop_braidZero (n : ℕ) :
    CoxeterMatrix.B (n + 2) ⟨n + 1, by omega⟩ (braidIdx (n := n + 2) ⟨0, Nat.zero_lt_succ n⟩) = 4 :=
  by simp [coxeterMatrixB_apply, braidIdx]

private lemma coxeterMatrixB_loop_braid_of_one_le {n : ℕ} {i : Fin (n + 1)} (hi : 1 ≤ i.1) :
    CoxeterMatrix.B (n + 2) ⟨n + 1, by omega⟩ (braidIdx (n := n + 2) i) = 2 := by
  simp only [coxeterMatrixB_apply, braidIdx]
  split_ifs with h1 h2 h3
  · have h1' := congrArg Fin.val h1; dsimp at h1'; omega
  · omega
  · omega
  · rfl

private lemma coxeterMatrixB_braid_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    CoxeterMatrix.B n (braidIdx i) (braidIdx j) = 3 := by
  simp only [coxeterMatrixB_apply, braidIdx]
  split_ifs with h1 h2 h3
  · have h1' := congrArg Fin.val h1; dsimp at h1'; omega
  · omega
  · rfl
  · omega

private lemma coxeterMatrixB_braid_dist {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    CoxeterMatrix.B n (braidIdx i) (braidIdx j) = 2 := by
  simp only [coxeterMatrixB_apply, braidIdx]
  split_ifs with h1 h2 h3
  · have h1' := congrArg Fin.val h1; dsimp at h1'; omega
  · omega
  · omega
  · rfl

private def artinBIncl (n : ℕ) :
    TauCeti.ArtinGroup (CoxeterMatrix.B n) →* TauCeti.ArtinGroup (CoxeterMatrix.B (n + 1)) :=
  TauCeti.ArtinGroup.lift (CoxeterMatrix.B n)
    (fun k ↦ TauCeti.ArtinGroup.gen (CoxeterMatrix.B (n + 1)) k.succ) fun i j ↦ by
      have h := TauCeti.ArtinGroup.prod_map_gen_braidWord (CoxeterMatrix.B (n + 1)) i.succ j.succ
      simpa only [CoxeterSystem.braidWord, coxeterMatrixB_succ_succ,
        ← map_alternatingWord Fin.succ, List.map_map, Function.comp_def] using h

private lemma artinBIncl_gen (n : ℕ) (k : Fin n) :
    artinBIncl n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k) =
      TauCeti.ArtinGroup.gen (CoxeterMatrix.B (n + 1)) k.succ :=
  TauCeti.ArtinGroup.lift_gen _ _ _ k

/-! ### 1. Definition, Presentation, Universal Property & Normalization -/

namespace GeneralizedTypeB

/-- Defining quadratic relations of the generalized type-$B$ Hecke algebra $\mathcal{H}_{1,n}(u)$
on the group algebra of `TauCeti.ArtinGroup (CoxeterMatrix.B n)`: only the $n - 1$ braiding
generators satisfy the quadratic relation $g_i^2 = (u - u^{-1}) g_i + 1$. -/
inductive Rel (R : Type*) [CommRing R] (u : Rˣ) (n : ℕ) :
    MonoidAlgebra R (TauCeti.ArtinGroup (CoxeterMatrix.B n)) →
    MonoidAlgebra R (TauCeti.ArtinGroup (CoxeterMatrix.B n)) → Prop
  | quad (i : Fin (n - 1)) :
      Rel R u n
        (MonoidAlgebra.of R _
            (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 2 - i.1, by omega⟩) *
          MonoidAlgebra.of R _
            (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 2 - i.1, by omega⟩))
        (((u : R) - ↑u⁻¹) •
          MonoidAlgebra.of R _
            (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 2 - i.1, by omega⟩) + 1)

end GeneralizedTypeB

/-- The generalized type-$B$ Hecke algebra $\mathcal{H}_{1,n}(u)$ over a commutative ring `R`
with invertible parameter `u : Rˣ` on `n` moving strands. -/
@[expose] def GeneralizedTypeB (R : Type*) [CommRing R] (u : Rˣ) (n : ℕ) : Type _ :=
  RingQuot (GeneralizedTypeB.Rel R u n)

namespace GeneralizedTypeB

section Instances

variable {R : Type*} [CommRing R] {u : Rˣ} {n : ℕ}

/-- Ring structure on `GeneralizedTypeB R u n`. -/
noncomputable instance instRing : Ring (GeneralizedTypeB R u n) :=
  inferInstanceAs (Ring (RingQuot (Rel R u n)))

/-- Inhabited instance on `GeneralizedTypeB R u n`. -/
noncomputable instance instInhabited : Inhabited (GeneralizedTypeB R u n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R u n)))

/-- Algebra structure on `GeneralizedTypeB R u n` over any base commutative semiring `S` under
`R`. Registered at priority `900` so `instAlgebra` is preferred when `S = R`. -/
noncomputable instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (GeneralizedTypeB R u n) :=
  inferInstanceAs (Algebra S (RingQuot (Rel R u n)))

/-- Canonical `R`-algebra structure on `GeneralizedTypeB R u n`. -/
noncomputable instance instAlgebra : Algebra R (GeneralizedTypeB R u n) := inferInstance

/-- Scalar tower compatibility for `GeneralizedTypeB R u n`. -/
noncomputable instance instIsScalarTower {S T : Type*} [CommSemiring S] [CommSemiring T] [SMul S T]
    [Algebra S R] [Algebra T R] [IsScalarTower S T R] :
    IsScalarTower S T (GeneralizedTypeB R u n) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel R u n)))

/-- Commuting scalar actions on `GeneralizedTypeB R u n`. -/
noncomputable instance instSMulCommClass {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] :
    SMulCommClass S T (GeneralizedTypeB R u n) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel R u n)))

end Instances

section Presentation

variable (R : Type*) [CommRing R] (u : Rˣ) (n : ℕ)

/-- Canonical quotient `R`-algebra homomorphism from `MonoidAlgebra R (ArtinGroup (B n))` onto
`GeneralizedTypeB R u n`. -/
noncomputable def mkAlgHom :
    MonoidAlgebra R (TauCeti.ArtinGroup (CoxeterMatrix.B n)) →ₐ[R] GeneralizedTypeB R u n :=
  RingQuot.mkAlgHom R (Rel R u n)

/-- Definitional equality for `GeneralizedTypeB.mkAlgHom`. -/
lemma mkAlgHom_def : mkAlgHom R u n = RingQuot.mkAlgHom R (Rel R u n) := (rfl)

/-- `GeneralizedTypeB.mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R u n) :=
  RingQuot.mkAlgHom_surjective R (Rel R u n)

/-- Canonical homomorphism from the type-$B_n$ Artin–Tits group into `(GeneralizedTypeB R u n)ˣ`. -/
noncomputable def artinHom : TauCeti.ArtinGroup (CoxeterMatrix.B n) →* (GeneralizedTypeB R u n)ˣ :=
  ((mkAlgHom R u n).toMonoidHom.comp (MonoidAlgebra.of R _)).toHomUnits

/-- Underlying algebra value of `GeneralizedTypeB.artinHom`. -/
@[simp]
theorem val_artinHom (x : TauCeti.ArtinGroup (CoxeterMatrix.B n)) :
    (artinHom R u n x : GeneralizedTypeB R u n) = mkAlgHom R u n (MonoidAlgebra.of R _ x) := (rfl)

variable {R n}

/-- Elements related by `GeneralizedTypeB.Rel` have equal images under `mkAlgHom`. -/
theorem mkAlgHom_rel {x y : MonoidAlgebra R (TauCeti.ArtinGroup (CoxeterMatrix.B n))}
    (h : Rel R u n x y) : mkAlgHom R u n x = mkAlgHom R u n y :=
  RingQuot.mkAlgHom_rel R h

/-- The invertible loop generator `t` of `GeneralizedTypeB R u (n + 1)` as a unit. -/
noncomputable def unitT : (GeneralizedTypeB R u (n + 1))ˣ :=
  artinHom R u (n + 1) (TauCeti.ArtinGroup.gen (CoxeterMatrix.B (n + 1)) ⟨n, Nat.lt_succ_self n⟩)

/-- The loop generator `t` of `GeneralizedTypeB R u (n + 1)`. -/
noncomputable def t : GeneralizedTypeB R u (n + 1) :=
  (unitT (R := R) (n := n) u : GeneralizedTypeB R u (n + 1))

/-- Underlying algebra element of `GeneralizedTypeB.unitT`. -/
@[simp]
theorem val_unitT : (unitT (R := R) (n := n) u : GeneralizedTypeB R u (n + 1)) = t u := (rfl)

/-- The loop generator `t` is a unit. -/
theorem isUnit_t : IsUnit (t (R := R) (n := n) u) := (unitT (R := R) (n := n) u).isUnit

/-- The `i`-th braiding generator `g_i` of `GeneralizedTypeB R u n` as a unit. -/
noncomputable def unitG (i : Fin (n - 1)) : (GeneralizedTypeB R u n)ˣ :=
  artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) (braidIdx i))

/-- The `i`-th braiding generator `g_i` of `GeneralizedTypeB R u n`. -/
noncomputable def g (i : Fin (n - 1)) : GeneralizedTypeB R u n :=
  (unitG u i : GeneralizedTypeB R u n)

/-- Underlying algebra element of `GeneralizedTypeB.unitG`. -/
@[simp]
theorem val_unitG (i : Fin (n - 1)) : (unitG u i : GeneralizedTypeB R u n) = g u i := (rfl)

/-- `GeneralizedTypeB.artinHom` maps the loop Artin–Tits generator to `unitT`. -/
@[simp]
theorem artinHom_gen_last :
    artinHom R u (n + 1)
      (TauCeti.ArtinGroup.gen (CoxeterMatrix.B (n + 1)) ⟨n, Nat.lt_succ_self n⟩) = unitT u := (rfl)

/-- `GeneralizedTypeB.artinHom` maps the `i`-th braiding Artin–Tits generator to `unitG u i`. -/
@[simp]
theorem artinHom_gen_braid (i : Fin (n - 1)) :
    artinHom R u n
      (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 2 - i.1, by omega⟩) = unitG u i := (rfl)

/-- Every braiding generator `g_i` is a unit. -/
theorem isUnit_g (i : Fin (n - 1)) : IsUnit (g u i) := (unitG u i).isUnit

/-- Quadratic relation $g_i^2 = (u - u^{-1}) g_i + 1$ for braiding generators. -/
@[simp]
theorem g_mul_self (i : Fin (n - 1)) :
    g u i * g u i = ((u : R) - ↑u⁻¹) • g u i + 1 := by
  simpa only [map_mul, map_add, map_smul, map_one, g, unitG, braidIdx, val_artinHom] using
    mkAlgHom_rel u (Rel.quad (R := R) (u := u) (n := n) i)

/-- Explicit formula $g_i^{-1} = g_i - (u - u^{-1}) \cdot 1$ for the inverse of a braiding
generator. -/
@[simp]
theorem val_inv_unitG (i : Fin (n - 1)) :
    (↑(unitG u i)⁻¹ : GeneralizedTypeB R u n) = g u i - algebraMap R _ ((u : R) - ↑u⁻¹) := by
  have h : g u i * (g u i - algebraMap R _ ((u : R) - ↑u⁻¹)) = 1 := by
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, g_mul_self, add_sub_cancel_left]
  calc (↑(unitG u i)⁻¹ : GeneralizedTypeB R u n)
      = ↑(unitG u i)⁻¹ * (g u i * (g u i - algebraMap R _ ((u : R) - ↑u⁻¹))) := by rw [h, mul_one]
    _ = ((↑(unitG u i)⁻¹ : GeneralizedTypeB R u n) * g u i) *
          (g u i - algebraMap R _ ((u : R) - ↑u⁻¹)) := by rw [mul_assoc]
    _ = g u i - algebraMap R _ ((u : R) - ↑u⁻¹) := by rw [← val_unitG, Units.inv_mul, one_mul]

/-- Mixed type-$B$ braid relation $g_0 t g_0 t = t g_0 t g_0$. -/
theorem g_zero_mul_t_braid :
    g (R := R) (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u *
      g u ⟨0, Nat.zero_lt_succ n⟩ * t u =
    t u * g u ⟨0, Nat.zero_lt_succ n⟩ * t u * g u ⟨0, Nat.zero_lt_succ n⟩ := by
  have hM := coxeterMatrixB_loop_braidZero n
  have hM' : CoxeterMatrix.B (n + 2) (braidIdx ⟨0, Nat.zero_lt_succ n⟩) ⟨n + 1, by omega⟩ = 4 :=
    ((CoxeterMatrix.B (n + 2)).symmetric _ _).trans hM
  have hb := TauCeti.ArtinGroup.prod_map_gen_braidWord (CoxeterMatrix.B (n + 2))
    ⟨n + 1, by omega⟩ (braidIdx ⟨0, Nat.zero_lt_succ n⟩)
  rw [CoxeterSystem.braidWord, hM, CoxeterSystem.braidWord, hM',
    prod_map_alternatingWord_four, prod_map_alternatingWord_four] at hb
  have hmap := congrArg (fun x ↦ (artinHom R u (n + 2) x : GeneralizedTypeB R u (n + 2))) hb
  simp only [map_mul, Units.val_mul] at hmap
  simpa only [g, unitG, t, unitT] using hmap.symm

/-- The loop generator `t` commutes with every braiding generator $g_i$ for $i \ge 1$. -/
theorem commute_t_g {i : Fin (n + 1)} (hi : 1 ≤ i.1) :
    Commute (t (R := R) (n := n + 1) u) (g u i) := by
  have hb := TauCeti.ArtinGroup.gen_mul_gen_comm (CoxeterMatrix.B (n + 2))
    (coxeterMatrixB_loop_braid_of_one_le hi)
  have hmap := congrArg (fun x ↦ (artinHom R u (n + 2) x : GeneralizedTypeB R u (n + 2))) hb
  simp only [map_mul, Units.val_mul] at hmap
  simpa only [commute_iff_eq, g, unitG, t, unitT] using hmap

/-- Adjacent braiding generators satisfy the braid relation $g_i g_j g_i = g_j g_i g_j$. -/
theorem g_braid {i j : Fin (n - 1)} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    g (R := R) u i * g u j * g u i = g u j * g u i * g u j := by
  have hb := TauCeti.ArtinGroup.gen_braid (CoxeterMatrix.B n) (coxeterMatrixB_braid_adj h)
  have hmap := congrArg (fun x ↦ (artinHom R u n x : GeneralizedTypeB R u n)) hb
  simp only [map_mul, Units.val_mul] at hmap
  simpa only [g, unitG] using hmap

/-- Distant braiding generators commute: $g_i g_j = g_j g_i$ for $|i - j| \ge 2$. -/
theorem commute_g {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    Commute (g (R := R) u i) (g u j) := by
  have hb := TauCeti.ArtinGroup.gen_mul_gen_comm (CoxeterMatrix.B n) (coxeterMatrixB_braid_dist h)
  have hmap := congrArg (fun x ↦ (artinHom R u n x : GeneralizedTypeB R u n)) hb
  simp only [map_mul, Units.val_mul] at hmap
  simpa only [commute_iff_eq, g, unitG] using hmap

end Presentation

section UniversalProperty

variable {R : Type*} [CommRing R] {u : Rˣ} {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

private noncomputable def liftOfArtin (φ : TauCeti.ArtinGroup (CoxeterMatrix.B n) →* Aˣ)
    (hquad : ∀ i : Fin (n - 1),
      (φ (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) (braidIdx i)) : A) *
        φ (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) (braidIdx i)) =
      ((u : R) - ↑u⁻¹) •
        (φ (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) (braidIdx i)) : A) + 1) :
    GeneralizedTypeB R u n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R A _ ((Units.coeHom A).comp φ), by
    rintro _ _ ⟨i⟩
    simpa only [map_mul, map_add, map_smul, map_one, MonoidAlgebra.lift_of,
      MonoidHom.comp_apply, Units.coeHom_apply, braidIdx] using hquad i⟩

private theorem liftOfArtin_artinHom (φ : TauCeti.ArtinGroup (CoxeterMatrix.B n) →* Aˣ) (hquad)
    (x : TauCeti.ArtinGroup (CoxeterMatrix.B n)) :
    liftOfArtin (u := u) φ hquad (artinHom R u n x : GeneralizedTypeB R u n) = (φ x : A) := by
  change RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R (Rel R u n) (MonoidAlgebra.of R _ x)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

private def unitOfQuad (gVal : A) (hg : gVal * gVal = ((u : R) - ↑u⁻¹) • gVal + 1) : Aˣ where
  val := gVal
  inv := gVal - algebraMap R A ((u : R) - ↑u⁻¹)
  val_inv := by rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, hg, add_sub_cancel_left]
  inv_val := by rw [sub_mul, ← Algebra.smul_def, hg, add_sub_cancel_left]

/-- Universal property of `GeneralizedTypeB R u n`: an invertible element `tVal : Aˣ` and braiding
elements `gVal : Fin (n - 1) → A` satisfying the quadratic, mixed type-$B$, and type-$A$ braid
relations induce a unique `R`-algebra homomorphism `GeneralizedTypeB R u n →ₐ[R] A`. -/
noncomputable def lift (tVal : Aˣ) (gVal : Fin (n - 1) → A)
    (hquad : ∀ i, gVal i * gVal i = ((u : R) - ↑u⁻¹) • gVal i + 1)
    (hbraid0 : ∀ (h0 : 0 < n - 1),
      gVal ⟨0, h0⟩ * (tVal : A) * gVal ⟨0, h0⟩ * (tVal : A) =
        (tVal : A) * gVal ⟨0, h0⟩ * (tVal : A) * gVal ⟨0, h0⟩)
    (hcommT : ∀ i : Fin (n - 1), 1 ≤ i.1 → (tVal : A) * gVal i = gVal i * (tVal : A))
    (hbraid : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
      gVal i * gVal j * gVal i = gVal j * gVal i * gVal j)
    (hdist : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → gVal i * gVal j = gVal j * gVal i) :
    GeneralizedTypeB R u n →ₐ[R] A :=
  let genVal : Fin n → Aˣ := fun k ↦
    if hk : k.1 = n - 1 then tVal
    else unitOfQuad (u := u) (gVal ⟨n - 2 - k.1, by omega⟩) (hquad _)
  have hgenVal_val : ∀ k : Fin n, (genVal k : A) =
      if hk : k.1 = n - 1 then (tVal : A) else gVal ⟨n - 2 - k.1, by omega⟩ := fun k ↦ by
    dsimp only [genVal]; split_ifs <;> rfl
  let φ : TauCeti.ArtinGroup (CoxeterMatrix.B n) →* Aˣ :=
    TauCeti.ArtinGroup.lift (CoxeterMatrix.B n) genVal fun a b ↦ Units.ext <| by
      have hcoe (ω : List (Fin n)) :
          (((ω.map genVal).prod : Aˣ) : A) = (ω.map (fun k ↦ (genVal k : A))).prod := by
        simpa only [List.map_map, Function.comp_def, Units.coeHom_apply] using
          (Units.coeHom A).map_list_prod (ω.map genVal)
      rw [hcoe, hcoe]
      by_cases hab : a = b
      · subst hab; rfl
      · have hsym : CoxeterMatrix.B n b a = CoxeterMatrix.B n a b :=
          (CoxeterMatrix.B n).symmetric b a
        simp only [CoxeterSystem.braidWord, hsym]
        have hM : CoxeterMatrix.B n a b = 4 ∨ CoxeterMatrix.B n a b = 3 ∨
            CoxeterMatrix.B n a b = 2 := by
          simp only [coxeterMatrixB_apply, hab, ↓reduceIte]
          split_ifs <;> simp
        rcases hM with h4 | h3 | h2
        · rw [h4, prod_map_alternatingWord_four, prod_map_alternatingWord_four]
          have hpair : (a.1 = n - 1 ∧ b.1 = n - 2) ∨ (b.1 = n - 1 ∧ a.1 = n - 2) := by
            simp only [coxeterMatrixB_apply, hab, ↓reduceIte] at h4
            split_ifs at h4 with h <;> first | exact h | omega
          have h0 : 0 < n - 1 := by omega
          rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have ha' : (genVal a : A) = tVal := by simp [hgenVal_val, ha]
            have hb' : (genVal b : A) = gVal ⟨0, h0⟩ := by
              have hne : b.1 ≠ n - 1 := by omega
              simp only [hgenVal_val, hne, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            rw [ha', hb']; exact (hbraid0 h0).symm
          · have hb' : (genVal b : A) = tVal := by simp [hgenVal_val, hb]
            have ha' : (genVal a : A) = gVal ⟨0, h0⟩ := by
              have hne : a.1 ≠ n - 1 := by omega
              simp only [hgenVal_val, hne, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            rw [ha', hb']; exact hbraid0 h0
        · rw [h3, TauCeti.prod_map_alternatingWord_three, TauCeti.prod_map_alternatingWord_three]
          have hcond : a.1 ≠ n - 1 ∧ b.1 ≠ n - 1 ∧ (b.1 + 1 = a.1 ∨ a.1 + 1 = b.1) := by
            simp only [coxeterMatrixB_apply, hab, ↓reduceIte] at h3
            split_ifs at h3 with h4 h3'; all_goals omega
          rcases hcond with ⟨ha, hb, hba | hab'⟩
          · simp only [hgenVal_val, ha, hb, ↓reduceDIte]
            exact (hbraid (i := ⟨n - 2 - a.1, by omega⟩) (j := ⟨n - 2 - b.1, by omega⟩)
              (by simp; omega)).symm
          · simp only [hgenVal_val, ha, hb, ↓reduceDIte]
            exact hbraid (i := ⟨n - 2 - b.1, by omega⟩) (j := ⟨n - 2 - a.1, by omega⟩)
              (by simp; omega)
        · rw [h2, TauCeti.prod_map_alternatingWord_two, TauCeti.prod_map_alternatingWord_two]
          have hcond : ¬(a.1 = n - 1 ∧ b.1 = n - 2 ∨ b.1 = n - 1 ∧ a.1 = n - 2) ∧
              ¬(b.1 + 1 = a.1 ∨ a.1 + 1 = b.1) := by
            simp only [coxeterMatrixB_apply, hab, ↓reduceIte] at h2
            split_ifs at h2 with h4 h3'; all_goals omega
          by_cases ha : a.1 = n - 1
          · have hb : b.1 ≠ n - 1 := fun hb' ↦ hab (Fin.ext (ha.trans hb'.symm))
            simp only [hgenVal_val, ha, hb, ↓reduceDIte]
            exact hcommT ⟨n - 2 - b.1, by omega⟩ (by simp; omega)
          · by_cases hb : b.1 = n - 1
            · simp only [hgenVal_val, ha, hb, ↓reduceDIte]
              exact (hcommT ⟨n - 2 - a.1, by omega⟩ (by simp; omega)).symm
            · simp only [hgenVal_val, ha, hb, ↓reduceDIte]
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
              · exact (hdist (i := ⟨n - 2 - b.1, by omega⟩) (j := ⟨n - 2 - a.1, by omega⟩)
                  (by simp; omega)).symm
              · exact hdist (i := ⟨n - 2 - a.1, by omega⟩) (j := ⟨n - 2 - b.1, by omega⟩)
                  (by simp; omega)
  liftOfArtin (u := u) φ fun i ↦ by
    have hgen : φ (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) (braidIdx i)) =
        genVal (braidIdx i) := TauCeti.ArtinGroup.lift_gen _ _ _ _
    have hne : (braidIdx i).1 ≠ n - 1 := by simp [braidIdx]; omega
    have hval : (genVal (braidIdx i) : A) = gVal i := by
      simp only [hgenVal_val, hne, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp [braidIdx]; omega)
    rw [hgen, hval]; exact hquad i

/-- Evaluation of `GeneralizedTypeB.lift` on the loop generator `t`. -/
@[simp]
theorem lift_t (tVal : Aˣ) (gVal : Fin n → A) (hquad) (hbraid0) (hcommT) (hbraid) (hdist) :
    lift (u := u) (n := n + 1) tVal gVal hquad hbraid0 hcommT hbraid hdist (t u) = (tVal : A) := by
  unfold lift t unitT
  rw [liftOfArtin_artinHom, TauCeti.ArtinGroup.lift_gen]
  simp

/-- Evaluation of `GeneralizedTypeB.lift` on a braiding generator `g i`. -/
@[simp]
theorem lift_g (tVal : Aˣ) (gVal : Fin (n - 1) → A) (hquad) (hbraid0) (hcommT) (hbraid) (hdist)
    (i : Fin (n - 1)) :
    lift (u := u) tVal gVal hquad hbraid0 hcommT hbraid hdist (g u i) = gVal i := by
  unfold lift g unitG
  rw [liftOfArtin_artinHom, TauCeti.ArtinGroup.lift_gen]
  have hne : (braidIdx i).1 ≠ n - 1 := by simp [braidIdx]; omega
  simp only [hne, ↓reduceDIte]
  have hidx : (⟨n - 2 - (braidIdx i).1, by omega⟩ : Fin (n - 1)) = i :=
    Fin.ext (by simp [braidIdx]; omega)
  change (unitOfQuad (u := u) (gVal ⟨n - 2 - (braidIdx i).1, by omega⟩) _ : A) = gVal i
  dsimp only [unitOfQuad]
  rw [hidx]

/-- Two `R`-algebra homomorphisms out of `GeneralizedTypeB R u n` agreeing on all Artin–Tits
generators are equal. -/
theorem hom_ext_artin {B : Type*} [Semiring B] [Algebra R B]
    {F G : GeneralizedTypeB R u n →ₐ[R] B}
    (h : ∀ k : Fin n,
      F (artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k)) =
      G (artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k))) : F = G := by
  refine RingQuot.ringQuot_ext' R F G ?_
  refine MonoidAlgebra.algHom_ext' ?_ (Subsingleton.elim _ _)
  have hU : ((F.comp (mkAlgHom R u n)).toMonoidHom.comp (MonoidAlgebra.of R _)).toHomUnits =
      ((G.comp (mkAlgHom R u n)).toMonoidHom.comp (MonoidAlgebra.of R _)).toHomUnits :=
    TauCeti.ArtinGroup.hom_ext (CoxeterMatrix.B n) fun k ↦ Units.ext (h k)
  ext x
  exact congrArg Units.val (DFunLike.congr_fun hU x)

/-- Two `R`-algebra homomorphisms out of `GeneralizedTypeB R u (n + 1)` agreeing on `t` and all
braiding generators `g i` are equal. -/
@[ext high]
theorem hom_ext {B : Type*} [Semiring B] [Algebra R B]
    {F G : GeneralizedTypeB R u (n + 1) →ₐ[R] B}
    (ht : F (t u) = G (t u)) (hg : ∀ i : Fin n, F (g u i) = G (g u i)) : F = G := by
  refine hom_ext_artin fun k ↦ ?_
  by_cases hk : k.1 = n
  · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
    subst hk'; simpa only [t, unitT] using ht
  · have hidx : k = braidIdx (n := n + 1) ⟨n - 1 - k.1, by omega⟩ :=
      Fin.ext (by simp [braidIdx]; omega)
    rw [hidx]; simpa only [g, unitG] using hg ⟨n - 1 - k.1, by omega⟩

/-- Two `R`-algebra homomorphisms out of `GeneralizedTypeB R u 0` are equal. -/
@[ext high]
theorem hom_ext_zero {B : Type*} [Semiring B] [Algebra R B]
    {F G : GeneralizedTypeB R u 0 →ₐ[R] B} : F = G :=
  hom_ext_artin fun k ↦ Fin.elim0 k

end UniversalProperty

section EmbeddingsAndNormalization

variable (R : Type*) [CommRing R] (u : Rˣ)

/-- For `n = 0`, `GeneralizedTypeB R u 0` is canonically isomorphic to `R`. -/
noncomputable def algEquivZero :
    R ≃ₐ[R] GeneralizedTypeB R u 0 :=
  AlgEquiv.ofAlgHom (Algebra.ofId R _)
    (lift (u := u) (n := 0) (1 : Rˣ) Fin.elim0 (fun i ↦ Fin.elim0 i)
      (fun h ↦ absurd h (by omega)) (fun i ↦ Fin.elim0 i)
      (fun {i} ↦ Fin.elim0 i) (fun {i} ↦ Fin.elim0 i))
    hom_ext_zero (Subsingleton.elim _ _)

/-- Forward evaluation of `GeneralizedTypeB.algEquivZero`. -/
@[simp]
theorem algEquivZero_apply (r : R) : algEquivZero R u r = algebraMap R _ r := (rfl)

variable (n : ℕ)

/-- Canonical embedding of the type-$A$ Hecke algebra `TauCeti.TypeAHeckeAlgebra R u n` into
`GeneralizedTypeB R u n`, sending `T u i` to `g u i`. -/
noncomputable def typeAHom : TauCeti.TypeAHeckeAlgebra R u n →ₐ[R] GeneralizedTypeB R u n :=
  TauCeti.TypeAHeckeAlgebra.lift (q := u) (g u) (g_mul_self (u := u))
    (fun h ↦ g_braid (u := u) (Or.inl h)) (fun h ↦ (commute_g (u := u) (Or.inl h)).eq)

/-- `GeneralizedTypeB.typeAHom` sends `T u i` to `g u i`. -/
@[simp]
theorem typeAHom_T (i : Fin (n - 1)) :
    typeAHom R u n (TauCeti.TypeAHeckeAlgebra.T u i) = g u i :=
  TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i

/-- `GeneralizedTypeB.typeAHom` sends `(unitT u i)⁻¹` to `(unitG u i)⁻¹`. -/
theorem typeAHom_inv_unitT (i : Fin (n - 1)) :
    typeAHom R u n (↑(TauCeti.TypeAHeckeAlgebra.unitT u i)⁻¹ : TauCeti.TypeAHeckeAlgebra R u n) =
      (↑(unitG u i)⁻¹ : GeneralizedTypeB R u n) := by
  simp [TauCeti.TypeAHeckeAlgebra.val_inv_unitT, val_inv_unitG]

/-- Canonical strand-inclusion homomorphism
`GeneralizedTypeB R u n →ₐ[R] GeneralizedTypeB R u (n + 1)` induced by `Fin.succ` on
`CoxeterMatrix.B`. -/
noncomputable def strandIncl : GeneralizedTypeB R u n →ₐ[R] GeneralizedTypeB R u (n + 1) :=
  liftOfArtin (u := u) ((artinHom R u (n + 1)).comp (artinBIncl n)) fun i ↦ by
    have hidx : (braidIdx i).succ = braidIdx (n := n + 1) ⟨i.1, by omega⟩ :=
      Fin.ext (by simp [braidIdx]; omega)
    simp only [MonoidHom.comp_apply, artinBIncl_gen, hidx]
    exact g_mul_self (u := u) (n := n + 1) ⟨i.1, by omega⟩

/-- `GeneralizedTypeB.strandIncl` preserves the loop generator `t`. -/
@[simp]
theorem strandIncl_t :
    strandIncl R u (n + 1) (t u) = (t u : GeneralizedTypeB R u (n + 2)) := by
  unfold strandIncl t unitT
  rw [liftOfArtin_artinHom, MonoidHom.comp_apply, artinBIncl_gen]
  rfl

/-- `GeneralizedTypeB.strandIncl` preserves `t⁻¹`. -/
@[simp]
theorem strandIncl_inv_unitT :
    strandIncl R u (n + 1) (↑(unitT (R := R) (n := n) u)⁻¹ : GeneralizedTypeB R u (n + 1)) =
      (↑(unitT (R := R) (n := n + 1) u)⁻¹ : GeneralizedTypeB R u (n + 2)) := by
  unfold strandIncl unitT
  rw [← map_inv (artinHom R u (n + 1)), liftOfArtin_artinHom, map_inv, MonoidHom.comp_apply,
    artinBIncl_gen]
  rfl

/-- `GeneralizedTypeB.strandIncl` sends `g u i` to `g u ⟨i.1, _⟩`. -/
@[simp]
theorem strandIncl_g (i : Fin (n - 1)) :
    strandIncl R u n (g u i) = (g u ⟨i.1, by omega⟩ : GeneralizedTypeB R u (n + 1)) := by
  have hidx : (braidIdx i).succ = braidIdx (n := n + 1) ⟨i.1, by omega⟩ :=
    Fin.ext (by simp [braidIdx]; omega)
  unfold strandIncl g unitG
  rw [liftOfArtin_artinHom, MonoidHom.comp_apply, artinBIncl_gen, hidx]

/-- `GeneralizedTypeB.strandIncl` intertwines the type-$A$ embeddings. -/
theorem strandIncl_typeAHom (x : TauCeti.TypeAHeckeAlgebra R u n) :
    strandIncl R u n (typeAHom R u n x) =
      typeAHom R u (n + 1) (TauCeti.TypeAHeckeAlgebra.strandIncl R u n x) := by
  have h : (strandIncl R u n).comp (typeAHom R u n) =
      (typeAHom R u (n + 1)).comp (TauCeti.TypeAHeckeAlgebra.strandIncl R u n) :=
    TauCeti.TypeAHeckeAlgebra.hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, typeAHom_T, strandIncl_g,
        TauCeti.TypeAHeckeAlgebra.strandIncl_T]
      rfl
  exact AlgHom.congr_fun h x

variable {R n}

/-- Lambropoulou-normalized braiding generator $G_i = u \cdot g_i$, satisfying
$G_i^2 = (u^2 - 1) G_i + u^2$ (matching the $q = u^2$ presentation). -/
noncomputable def gOld (i : Fin (n - 1)) : GeneralizedTypeB R u n := (u : R) • g u i

/-- Definitional equality for `GeneralizedTypeB.gOld`. -/
lemma gOld_def (i : Fin (n - 1)) : gOld u i = (u : R) • g u i := (rfl)

/-- Lambropoulou quadratic relation $G_i^2 = (u^2 - 1) G_i + u^2$ for `gOld`. -/
theorem gOld_mul_self (i : Fin (n - 1)) :
    gOld u i * gOld u i =
      ((u : R) ^ 2 - 1) • gOld u i + ((u : R) ^ 2) • (1 : GeneralizedTypeB R u n) := by
  rw [gOld_def, smul_mul_smul_comm, g_mul_self, smul_add, smul_smul, smul_smul]
  have hu : (u : R) * (u : R) * ((u : R) - ↑u⁻¹) = ((u : R) ^ 2 - 1) * (u : R) := by
    calc (u : R) * (u : R) * ((u : R) - ↑u⁻¹)
        = (u : R) * (u : R) * (u : R) - (u : R) * ((u : R) * ↑u⁻¹) := by ring
      _ = ((u : R) ^ 2 - 1) * (u : R) := by rw [Units.mul_inv]; ring
  rw [hu, ← pow_two]

end EmbeddingsAndNormalization

/-! ### 2. Looping Elements `loop` ($t_k$), `conjLoop` ($t'_k$) & Bernstein Relations -/

section LoopingElements

variable {R : Type*} [CommRing R] (u : Rˣ)

private noncomputable def unitLoopAux {n : ℕ} : (k : ℕ) → k < n → (GeneralizedTypeB R u n)ˣ
  | 0, hk => artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 1, by omega⟩)
  | k + 1, hk => unitG u ⟨k, by omega⟩ * unitLoopAux k (by omega) * unitG u ⟨k, by omega⟩

/-- The `k`-th Bernstein looping element $t_k = g_{k-1} \cdots g_0 t g_0 \cdots g_{k-1}$ as a unit
in `(GeneralizedTypeB R u n)ˣ`. -/
noncomputable def unitLoop {n : ℕ} (k : Fin n) : (GeneralizedTypeB R u n)ˣ :=
  unitLoopAux u k.1 k.2

/-- The `k`-th Bernstein looping element $t_k \in \mathcal{H}_{1,n}(u)$. -/
noncomputable def loop {n : ℕ} (k : Fin n) : GeneralizedTypeB R u n :=
  (unitLoop u k : GeneralizedTypeB R u n)

private noncomputable def unitConjLoopAux {n : ℕ} : (k : ℕ) → k < n → (GeneralizedTypeB R u n)ˣ
  | 0, hk => artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) ⟨n - 1, by omega⟩)
  | k + 1, hk =>
      unitG u ⟨k, by omega⟩ * unitConjLoopAux k (by omega) * (unitG u ⟨k, by omega⟩)⁻¹

/-- The `k`-th conjugated looping element $t'_k = g_{k-1} \cdots g_0 t g_0^{-1} \cdots g_{k-1}^{-1}$
as a unit in `(GeneralizedTypeB R u n)ˣ`. -/
noncomputable def unitConjLoop {n : ℕ} (k : Fin n) : (GeneralizedTypeB R u n)ˣ :=
  unitConjLoopAux u k.1 k.2

/-- The `k`-th conjugated looping element $t'_k \in \mathcal{H}_{1,n}(u)$. -/
noncomputable def conjLoop {n : ℕ} (k : Fin n) : GeneralizedTypeB R u n :=
  (unitConjLoop u k : GeneralizedTypeB R u n)

/-- Underlying algebra element of `GeneralizedTypeB.unitLoop`. -/
@[simp]
theorem val_unitLoop {n : ℕ} (k : Fin n) :
    (unitLoop u k : GeneralizedTypeB R u n) = loop u k := (rfl)

/-- Underlying algebra element of `GeneralizedTypeB.unitConjLoop`. -/
@[simp]
theorem val_unitConjLoop {n : ℕ} (k : Fin n) :
    (unitConjLoop u k : GeneralizedTypeB R u n) = conjLoop u k := (rfl)

/-- Base case: `unitLoop u 0 = unitT u`. -/
@[simp]
theorem unitLoop_zero {n : ℕ} :
    unitLoop (R := R) u (0 : Fin (n + 1)) = unitT u := (rfl)

/-- Base case: `loop u 0 = t u`. -/
@[simp]
theorem loop_zero {n : ℕ} : loop (R := R) u (0 : Fin (n + 1)) = t u :=
  congrArg Units.val (unitLoop_zero u)

/-- Recurrence: $t_{i+1} = g_i t_i g_i$ as units. -/
@[simp]
theorem unitLoop_succ {n : ℕ} (i : Fin n) :
    unitLoop (R := R) u i.succ =
      unitG (n := n + 1) u i * unitLoop u i.castSucc * unitG (n := n + 1) u i := (rfl)

/-- Recurrence: $t_{i+1} = g_i t_i g_i$. -/
@[simp]
theorem loop_succ {n : ℕ} (i : Fin n) :
    loop (R := R) u i.succ =
      g (n := n + 1) u i * loop u i.castSucc * g (n := n + 1) u i :=
  congrArg Units.val (unitLoop_succ u i)

/-- Base case: `unitConjLoop u 0 = unitT u`. -/
@[simp]
theorem unitConjLoop_zero {n : ℕ} :
    unitConjLoop (R := R) u (0 : Fin (n + 1)) = unitT u := (rfl)

/-- Base case: `conjLoop u 0 = t u`. -/
@[simp]
theorem conjLoop_zero {n : ℕ} : conjLoop (R := R) u (0 : Fin (n + 1)) = t u :=
  congrArg Units.val (unitConjLoop_zero u)

/-- Recurrence: $t'_{i+1} = g_i t'_i g_i^{-1}$ as units. -/
@[simp]
theorem unitConjLoop_succ {n : ℕ} (i : Fin n) :
    unitConjLoop (R := R) u i.succ =
      unitG (n := n + 1) u i * unitConjLoop u i.castSucc * (unitG (n := n + 1) u i)⁻¹ := (rfl)

/-- Recurrence: $t'_{i+1} = g_i t'_i g_i^{-1}$. -/
theorem conjLoop_succ {n : ℕ} (i : Fin n) :
    conjLoop (R := R) u i.succ =
      g (n := n + 1) u i * conjLoop u i.castSucc *
        (↑(unitG (n := n + 1) u i)⁻¹ : GeneralizedTypeB R u (n + 1)) :=
  congrArg Units.val (unitConjLoop_succ u i)

/-- `strandIncl` maps `loop u k` to `loop u k.castSucc`. -/
@[simp]
theorem strandIncl_loop {n : ℕ} (k : Fin n) :
    strandIncl R u n (loop u k) = loop u k.castSucc := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change strandIncl R u (m + 1) (loop u (0 : Fin (m + 1))) = loop u (0 : Fin (m + 2))
    rw [loop_zero, loop_zero, strandIncl_t]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hstep := loop_succ (R := R) u (⟨k, by omega⟩ : Fin m)
    have hstep' := loop_succ (R := R) u (⟨k, by omega⟩ : Fin (m + 1))
    change strandIncl R u (m + 1) (loop u (⟨k, by omega⟩ : Fin m).succ) =
      loop u (⟨k, by omega⟩ : Fin (m + 1)).succ
    rw [hstep, map_mul, map_mul, strandIncl_g,
      show (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ from rfl,
      ih (by omega), hstep']

/-- `strandIncl` maps `conjLoop u k` to `conjLoop u k.castSucc`. -/
@[simp]
theorem strandIncl_conjLoop {n : ℕ} (k : Fin n) :
    strandIncl R u n (conjLoop u k) = conjLoop u k.castSucc := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change strandIncl R u (m + 1) (conjLoop u (0 : Fin (m + 1))) = conjLoop u (0 : Fin (m + 2))
    rw [conjLoop_zero, conjLoop_zero, strandIncl_t]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hstep := conjLoop_succ (R := R) u (⟨k, by omega⟩ : Fin m)
    have hstep' := conjLoop_succ (R := R) u (⟨k, by omega⟩ : Fin (m + 1))
    change strandIncl R u (m + 1) (conjLoop u (⟨k, by omega⟩ : Fin m).succ) =
      conjLoop u (⟨k, by omega⟩ : Fin (m + 1)).succ
    rw [hstep, map_mul, map_mul, strandIncl_g,
      show (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ from rfl,
      ih (by omega), val_inv_unitG, map_sub,
      strandIncl_g, AlgHom.commutes, ← val_inv_unitG, hstep']

/-- Bernstein left relation: $g_i t_i = t_{i+1} g_i - (u - u^{-1}) t_{i+1}$. -/
theorem g_mul_loop_left {n : ℕ} (i : Fin n) :
    g (R := R) (n := n + 1) u i * loop u i.castSucc =
      loop u i.succ * g (n := n + 1) u i - ((u : R) - ↑u⁻¹) • loop u i.succ := by
  have hinv : loop u i.succ * (↑(unitG (n := n + 1) u i)⁻¹ : GeneralizedTypeB R u (n + 1)) =
      g (n := n + 1) u i * loop u i.castSucc := by
    rw [loop_succ, mul_assoc, ← val_unitG, Units.mul_inv, mul_one]
  rw [← hinv, val_inv_unitG, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]

/-- Bernstein right relation: $g_i t_{i+1} = t_i g_i + (u - u^{-1}) t_{i+1}$. -/
theorem g_mul_loop_right {n : ℕ} (i : Fin n) :
    g (R := R) (n := n + 1) u i * loop u i.succ =
      loop u i.castSucc * g (n := n + 1) u i + ((u : R) - ↑u⁻¹) • loop u i.succ := by
  calc g (n := n + 1) u i * loop u i.succ
      = (g (n := n + 1) u i * g (n := n + 1) u i) * loop u i.castSucc *
          g (n := n + 1) u i := by rw [loop_succ]; simp only [mul_assoc]
    _ = (((u : R) - ↑u⁻¹) • g (n := n + 1) u i + 1) * loop u i.castSucc *
          g (n := n + 1) u i := by rw [g_mul_self]
    _ = ((u : R) - ↑u⁻¹) • (g (n := n + 1) u i * loop u i.castSucc * g (n := n + 1) u i) +
          loop u i.castSucc * g (n := n + 1) u i := by
        rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
    _ = loop u i.castSucc * g (n := n + 1) u i + ((u : R) - ↑u⁻¹) • loop u i.succ := by
        rw [← loop_succ]
        exact add_comm _ _

/-- Bernstein inverse left relation:
$g_i t_i^{-1} = t_{i+1}^{-1} g_i + (u - u^{-1}) t_i^{-1}$. -/
theorem g_mul_loop_inv_left {n : ℕ} (i : Fin n) :
    g (R := R) (n := n + 1) u i * (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) =
      (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)) * g (n := n + 1) u i +
        ((u : R) - ↑u⁻¹) • (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) := by
  have h1 : (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)) *
      (g (n := n + 1) u i * loop u i.castSucc) * ↑(unitLoop u i.castSucc)⁻¹ =
      (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)) *
      (loop u i.succ * g (n := n + 1) u i - ((u : R) - ↑u⁻¹) • loop u i.succ) *
      ↑(unitLoop u i.castSucc)⁻¹ := by rw [g_mul_loop_left]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at h1
  rw [← val_unitLoop, Units.mul_inv, mul_one] at h1
  rw [← mul_assoc (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)),
    ← val_unitLoop, Units.inv_mul, one_mul,
    ← mul_assoc (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)),
    Units.inv_mul, one_mul] at h1
  exact eq_add_of_sub_eq h1.symm

/-- Bernstein inverse right relation:
$g_i t_{i+1}^{-1} = t_i^{-1} g_i - (u - u^{-1}) t_i^{-1}$. -/
theorem g_mul_loop_inv_right {n : ℕ} (i : Fin n) :
    g (R := R) (n := n + 1) u i * (↑(unitLoop u i.succ)⁻¹ : GeneralizedTypeB R u (n + 1)) =
      (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) * g (n := n + 1) u i -
        ((u : R) - ↑u⁻¹) • (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) := by
  have h1 : (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) *
      (g (n := n + 1) u i * loop u i.succ) * ↑(unitLoop u i.succ)⁻¹ =
      (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)) *
      (loop u i.castSucc * g (n := n + 1) u i + ((u : R) - ↑u⁻¹) • loop u i.succ) *
      ↑(unitLoop u i.succ)⁻¹ := by rw [g_mul_loop_right]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at h1
  rw [← val_unitLoop, Units.mul_inv, mul_one,
    ← mul_assoc (↑(unitLoop u i.castSucc)⁻¹ : GeneralizedTypeB R u (n + 1)),
    ← val_unitLoop, Units.inv_mul, one_mul, mul_one] at h1
  exact eq_sub_of_add_eq h1.symm

private theorem commute_g_loop_of_gt {n : ℕ} (i : Fin n) (j : Fin (n + 1)) (hij : j.1 < i.1) :
    Commute (g (R := R) (n := n + 1) u i) (loop u j) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  induction j with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change Commute (g (n := m + 2) u i) (loop u (0 : Fin (m + 2)))
    rw [loop_zero]
    exact (commute_t_g (R := R) (u := u) (i := i) (by omega)).symm
  | succ k ih =>
    have hstep : loop (R := R) u ⟨k + 1, hj⟩ =
        g (n := n + 1) u ⟨k, by omega⟩ * loop u ⟨k, by omega⟩ *
          g (n := n + 1) u ⟨k, by omega⟩ :=
      loop_succ u ⟨k, by omega⟩
    rw [hstep]
    have hcg : Commute (g (R := R) (n := n + 1) u i) (g (n := n + 1) u ⟨k, by omega⟩) :=
      commute_g (u := u) (n := n + 1) (Or.inr (by simp; omega))
    exact (hcg.mul_right (ih (by omega) (by omega))).mul_right hcg

private theorem commute_g_loop_of_lt {n : ℕ} (i : Fin n) (j : Fin (n + 1))
    (hij : i.1 + 1 < j.1) : Commute (g (R := R) (n := n + 1) u i) (loop u j) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = i.1 + 1
    · subst hbase
      have h1 : loop (R := R) u ⟨i.1 + 2, hj⟩ =
          g (n := n + 1) u ⟨i.1 + 1, by omega⟩ *
            (g (n := n + 1) u i * loop u i.castSucc * g (n := n + 1) u i) *
            g (n := n + 1) u ⟨i.1 + 1, by omega⟩ := by
        rw [show (⟨i.1 + 2, hj⟩ : Fin (n + 1)) = (⟨i.1 + 1, by omega⟩ : Fin n).succ from rfl,
          loop_succ, show (⟨i.1 + 1, by omega⟩ : Fin n).castSucc = i.succ from rfl, loop_succ]
      have hbr : g (R := R) (n := n + 1) u i * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ *
            g (n := n + 1) u i =
          g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i *
            g (n := n + 1) u ⟨i.1 + 1, by omega⟩ :=
        g_braid (u := u) (n := n + 1) (Or.inl rfl)
      have hc : g (R := R) (n := n + 1) u ⟨i.1 + 1, by omega⟩ * loop u i.castSucc =
          loop u i.castSucc * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ :=
        (commute_g_loop_of_gt u ⟨i.1 + 1, by omega⟩ i.castSucc (by simp)).eq
      rw [commute_iff_eq, h1]
      calc g (n := n + 1) u i * (g (n := n + 1) u ⟨i.1 + 1, by omega⟩ *
              (g (n := n + 1) u i * loop u i.castSucc * g (n := n + 1) u i) *
              g (n := n + 1) u ⟨i.1 + 1, by omega⟩)
          = (g (n := n + 1) u i * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i) *
              loop u i.castSucc * g (n := n + 1) u i *
              g (n := n + 1) u ⟨i.1 + 1, by omega⟩ := by simp only [mul_assoc]
        _ = (g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i *
              g (n := n + 1) u ⟨i.1 + 1, by omega⟩) *
              loop u i.castSucc * g (n := n + 1) u i *
              g (n := n + 1) u ⟨i.1 + 1, by omega⟩ := by rw [hbr]
        _ = g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i *
              (g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * loop u i.castSucc) *
              g (n := n + 1) u i * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ := by simp only [mul_assoc]
        _ = g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i *
              (loop u i.castSucc * g (n := n + 1) u ⟨i.1 + 1, by omega⟩) *
              g (n := n + 1) u i * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ := by rw [hc]
        _ = g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i * loop u i.castSucc *
              (g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i *
                g (n := n + 1) u ⟨i.1 + 1, by omega⟩) := by simp only [mul_assoc]
        _ = g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i * loop u i.castSucc *
              (g (n := n + 1) u i * g (n := n + 1) u ⟨i.1 + 1, by omega⟩ *
                g (n := n + 1) u i) := by rw [← hbr]
        _ = g (n := n + 1) u ⟨i.1 + 1, by omega⟩ *
              (g (n := n + 1) u i * loop u i.castSucc * g (n := n + 1) u i) *
              g (n := n + 1) u ⟨i.1 + 1, by omega⟩ * g (n := n + 1) u i := by simp only [mul_assoc]
    · have hstep : loop (R := R) u ⟨k + 1, hj⟩ =
          g (n := n + 1) u ⟨k, by omega⟩ * loop u ⟨k, by omega⟩ *
            g (n := n + 1) u ⟨k, by omega⟩ :=
        loop_succ u ⟨k, by omega⟩
      rw [hstep]
      have hcg : Commute (g (R := R) (n := n + 1) u i) (g (n := n + 1) u ⟨k, by omega⟩) :=
        commute_g (u := u) (n := n + 1) (Or.inl (by simp; omega))
      exact (hcg.mul_right (ih (by omega) (by omega))).mul_right hcg

/-- Every braiding generator $g_i$ commutes with every Bernstein looping element $t_j$ for
$j \notin \{i, i + 1\}$. -/
theorem commute_g_loop_of_ne {n : ℕ} (i : Fin n) (j : Fin (n + 1))
    (hj1 : j ≠ i.castSucc) (hj2 : j ≠ i.succ) :
    Commute (g (R := R) (n := n + 1) u i) (loop u j) := by
  have h1 : j.1 ≠ i.1 := fun h ↦ hj1 (Fin.ext h)
  have h2 : j.1 ≠ i.1 + 1 := fun h ↦ hj2 (Fin.ext h)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact commute_g_loop_of_gt u i j hlt
  · exact commute_g_loop_of_lt u i j (by omega)

private theorem loop_braid_step {n : ℕ} (i : Fin n) :
    loop (R := R) u i.castSucc * loop u i.succ = loop u i.succ * loop u i.castSucc := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := g_zero_mul_t_braid (R := R) (u := u) (n := m)
    change loop u (0 : Fin (m + 2)) *
      loop u (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ =
      loop u (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ *
      loop u (0 : Fin (m + 2))
    rw [loop_succ, show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc = 0 from rfl, loop_zero]
    simpa only [mul_assoc] using h.symm
  | succ k ih =>
    have ih' := ih (by omega)
    set gk : GeneralizedTypeB R u (n + 1) := g (n := n + 1) u ⟨k, by omega⟩
    set gk1 : GeneralizedTypeB R u (n + 1) := g (n := n + 1) u ⟨k + 1, hi⟩
    set tk : GeneralizedTypeB R u (n + 1) := loop u ⟨k, by omega⟩
    have htk1 : loop (R := R) u ⟨k + 1, by omega⟩ = gk * tk * gk :=
      loop_succ u ⟨k, by omega⟩
    have htk2 : loop (R := R) u ⟨k + 2, by omega⟩ = gk1 * (gk * tk * gk) * gk1 := by
      rw [show (⟨k + 2, by omega⟩ : Fin (n + 1)) = (⟨k + 1, hi⟩ : Fin n).succ from rfl,
        loop_succ, show (⟨k + 1, hi⟩ : Fin n).castSucc = ⟨k + 1, by omega⟩ from rfl, htk1]
    have hbr : gk * gk1 * gk = gk1 * gk * gk1 := g_braid (u := u) (n := n + 1) (Or.inl rfl)
    have hc : gk1 * tk = tk * gk1 :=
      (commute_g_loop_of_gt u ⟨k + 1, hi⟩ ⟨k, by omega⟩ (by simp)).eq
    have hih : tk * (gk * tk * gk) = (gk * tk * gk) * tk := by
      have ih'' : loop (R := R) (n := n + 1) u ⟨k, by omega⟩ * loop u ⟨k + 1, by omega⟩ =
          loop u ⟨k + 1, by omega⟩ * loop u ⟨k, by omega⟩ := ih'
      simpa only [htk1] using ih''
    change loop u ⟨k + 1, by omega⟩ * loop u ⟨k + 2, by omega⟩ =
      loop u ⟨k + 2, by omega⟩ * loop u ⟨k + 1, by omega⟩
    rw [htk1, htk2]
    calc gk * tk * gk * (gk1 * (gk * tk * gk) * gk1)
        = gk * tk * (gk * gk1 * gk) * tk * gk * gk1 := by simp only [mul_assoc]
      _ = gk * tk * (gk1 * gk * gk1) * tk * gk * gk1 := by rw [hbr]
      _ = gk * (tk * gk1) * gk * (gk1 * tk) * gk * gk1 := by simp only [mul_assoc]
      _ = gk * (gk1 * tk) * gk * (tk * gk1) * gk * gk1 := by rw [hc]
      _ = gk * gk1 * (tk * gk * tk) * (gk1 * gk * gk1) := by simp only [mul_assoc]
      _ = gk * gk1 * (tk * gk * tk) * (gk * gk1 * gk) := by rw [← hbr]
      _ = gk * gk1 * (tk * (gk * tk * gk)) * gk1 * gk := by simp only [mul_assoc]
      _ = gk * gk1 * ((gk * tk * gk) * tk) * gk1 * gk := by rw [hih]
      _ = (gk * gk1 * gk) * tk * gk * (tk * gk1) * gk := by simp only [mul_assoc]
      _ = (gk1 * gk * gk1) * tk * gk * (gk1 * tk) * gk := by rw [hbr, hc]
      _ = gk1 * gk * (gk1 * tk) * gk * gk1 * tk * gk := by simp only [mul_assoc]
      _ = gk1 * gk * (tk * gk1) * gk * gk1 * tk * gk := by rw [hc]
      _ = gk1 * gk * tk * (gk1 * gk * gk1) * tk * gk := by simp only [mul_assoc]
      _ = gk1 * gk * tk * (gk * gk1 * gk) * tk * gk := by rw [← hbr]
      _ = gk1 * (gk * tk * gk) * gk1 * (gk * tk * gk) := by simp only [mul_assoc]

private theorem commute_loop_of_lt {n : ℕ} {i j : Fin n} (hij : i.1 < j.1) :
    Commute (loop (R := R) u i) (loop u j) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  induction j with
  | zero => omega
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    by_cases hbase : i.1 = k
    · have hi : i = (⟨k, by omega⟩ : Fin m).castSucc := Fin.ext hbase
      rw [hi]
      exact loop_braid_step u ⟨k, by omega⟩
    · have hstep : loop (R := R) u ⟨k + 1, hj⟩ =
          g (n := m + 1) u ⟨k, by omega⟩ * loop u ⟨k, by omega⟩ *
            g (n := m + 1) u ⟨k, by omega⟩ :=
        loop_succ u ⟨k, by omega⟩
      rw [hstep]
      have hcg : Commute (loop (R := R) u i) (g (n := m + 1) u ⟨k, by omega⟩) :=
        (commute_g_loop_of_gt u ⟨k, by omega⟩ i (by simp; omega)).symm
      exact (hcg.mul_right (ih (by omega) (by omega))).mul_right hcg

/-- All Bernstein looping elements pairwise commute: $t_i t_j = t_j t_i$. -/
theorem commute_loop {n : ℕ} (i j : Fin n) :
    Commute (loop (R := R) u i) (loop u j) := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact commute_loop_of_lt u hlt
  · rw [Fin.ext heq]
  · exact (commute_loop_of_lt u hgt).symm

/-- All Bernstein looping units pairwise commute in `(GeneralizedTypeB R u n)ˣ`. -/
theorem commute_unitLoop {n : ℕ} (i j : Fin n) :
    Commute (unitLoop (R := R) u i) (unitLoop u j) :=
  Units.ext (commute_loop u i j).eq

/-- Every conjugated looping element $t'_j$ commutes with $g_i$ whenever $j < i$. -/
theorem commute_conjLoop_g_of_gt {n : ℕ} (i : Fin n) (j : Fin (n + 1)) (hij : j.1 < i.1) :
    Commute (conjLoop (R := R) u j) (g (n := n + 1) u i) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  induction j with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change Commute (conjLoop u (0 : Fin (m + 2))) (g (n := m + 2) u i)
    rw [conjLoop_zero]
    exact commute_t_g (R := R) (u := u) (i := i) (by omega)
  | succ k ih =>
    have hstep : conjLoop (R := R) u ⟨k + 1, hj⟩ =
        g (n := n + 1) u ⟨k, by omega⟩ * conjLoop u ⟨k, by omega⟩ *
          (↑(unitG (n := n + 1) u ⟨k, by omega⟩)⁻¹ : GeneralizedTypeB R u (n + 1)) :=
      conjLoop_succ u ⟨k, by omega⟩
    rw [hstep]
    have hcg : Commute (g (R := R) (n := n + 1) u ⟨k, by omega⟩) (g (n := n + 1) u i) :=
      commute_g (u := u) (n := n + 1) (Or.inl (by simp; omega))
    have hcginv : Commute (↑(unitG (n := n + 1) u ⟨k, by omega⟩)⁻¹ : GeneralizedTypeB R u (n + 1))
        (g (n := n + 1) u i) := by
      rw [val_inv_unitG]
      exact hcg.sub_left (Algebra.commute_algebraMap_left _ _)
    exact (hcg.mul_left (ih (by omega) (by omega))).mul_left hcginv

/-- Every conjugated looping element $t'_j$ commutes with $g_i$ whenever $i + 1 < j$
(in particular $t'_n$ commutes with all of $\mathcal{H}_n(u)$ inside $\mathcal{H}_{1,n+1}(u)$). -/
theorem commute_conjLoop_g_of_lt {n : ℕ} (i : Fin n) (j : Fin (n + 1)) (hij : i.1 + 1 < j.1) :
    Commute (conjLoop (R := R) u j) (g (n := n + 1) u i) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = i.1 + 1
    · subst hbase
      set gi : (GeneralizedTypeB R u (n + 1))ˣ := unitG (n := n + 1) u i
      set gi1 : (GeneralizedTypeB R u (n + 1))ˣ := unitG (n := n + 1) u ⟨i.1 + 1, by omega⟩
      have hgi : g (R := R) (n := n + 1) u i = (gi : GeneralizedTypeB R u (n + 1)) := rfl
      have hgi1 : g (R := R) (n := n + 1) u ⟨i.1 + 1, by omega⟩ =
          (gi1 : GeneralizedTypeB R u (n + 1)) := rfl
      have hbr : gi * gi1 * gi = gi1 * gi * gi1 :=
        Units.ext (g_braid (u := u) (n := n + 1) (Or.inl rfl))
      have hbr_inv : gi1 * gi⁻¹ * gi1⁻¹ = gi⁻¹ * gi1⁻¹ * gi := by
        have h1 : gi⁻¹ * (gi1 * gi * gi1) * gi1⁻¹ = gi⁻¹ * (gi * gi1 * gi) * gi1⁻¹ := by rw [hbr]
        have h2 : gi⁻¹ * gi1 * gi = gi1 * gi * gi1⁻¹ := by
          simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h1
        have h3 := congrArg Inv.inv h2
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using h3.symm
      have hc : (gi1 : GeneralizedTypeB R u (n + 1)) * conjLoop u i.castSucc =
          conjLoop u i.castSucc * gi1 :=
        (commute_conjLoop_g_of_gt u ⟨i.1 + 1, by omega⟩ i.castSucc (by simp)).symm.eq
      have h1 : conjLoop (R := R) u ⟨i.1 + 2, hj⟩ =
          gi1 * gi * conjLoop u i.castSucc * (↑(gi⁻¹ * gi1⁻¹) : GeneralizedTypeB R u (n + 1)) := by
        rw [show (⟨i.1 + 2, hj⟩ : Fin (n + 1)) = (⟨i.1 + 1, by omega⟩ : Fin n).succ from rfl,
          conjLoop_succ, show (⟨i.1 + 1, by omega⟩ : Fin n).castSucc = i.succ from rfl,
          conjLoop_succ, hgi, hgi1]
        simp only [Units.val_mul, mul_assoc]
        rfl
      have hbr_val : (gi * gi1 * gi : GeneralizedTypeB R u (n + 1)) = gi1 * gi * gi1 :=
        congrArg Units.val hbr
      have hbr_inv_val : ((gi1 * gi⁻¹ * gi1⁻¹ : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1)) = (↑(gi⁻¹ * gi1⁻¹ * gi) : GeneralizedTypeB R u (n + 1)) :=
        congrArg Units.val hbr_inv
      rw [commute_iff_eq, h1]
      symm
      calc g (n := n + 1) u i * (gi1 * gi * conjLoop u i.castSucc *
              (↑(gi⁻¹ * gi1⁻¹) : GeneralizedTypeB R u (n + 1)))
          = (gi * gi1 * gi : GeneralizedTypeB R u (n + 1)) * conjLoop u i.castSucc *
              (↑gi⁻¹ * ↑gi1⁻¹) := by rw [hgi]; simp only [Units.val_mul, mul_assoc]
        _ = (gi1 * gi * gi1 : GeneralizedTypeB R u (n + 1)) * conjLoop u i.castSucc *
              (↑gi⁻¹ * ↑gi1⁻¹) := by rw [hbr_val]
        _ = gi1 * gi * ((gi1 : GeneralizedTypeB R u (n + 1)) * conjLoop u i.castSucc) *
              ↑gi⁻¹ * ↑gi1⁻¹ := by simp only [mul_assoc]
        _ = gi1 * gi * (conjLoop u i.castSucc * gi1) * ↑gi⁻¹ * ↑gi1⁻¹ := by rw [hc]
        _ = gi1 * gi * conjLoop u i.castSucc *
              ((gi1 * gi⁻¹ * gi1⁻¹ : (GeneralizedTypeB R u (n + 1))ˣ) :
                GeneralizedTypeB R u (n + 1)) := by simp only [Units.val_mul, mul_assoc]
        _ = gi1 * gi * conjLoop u i.castSucc *
              ((gi⁻¹ * gi1⁻¹ * gi : (GeneralizedTypeB R u (n + 1))ˣ) :
                GeneralizedTypeB R u (n + 1)) := by rw [hbr_inv_val]
        _ = gi1 * gi * conjLoop u i.castSucc *
              (↑(gi⁻¹ * gi1⁻¹) : GeneralizedTypeB R u (n + 1)) * g (n := n + 1) u i := by
            rw [hgi]; simp only [Units.val_mul, mul_assoc]
    · have hstep : conjLoop (R := R) u ⟨k + 1, hj⟩ =
          g (n := n + 1) u ⟨k, by omega⟩ * conjLoop u ⟨k, by omega⟩ *
            (↑(unitG (n := n + 1) u ⟨k, by omega⟩)⁻¹ : GeneralizedTypeB R u (n + 1)) :=
        conjLoop_succ u ⟨k, by omega⟩
      rw [hstep]
      have hcg : Commute (g (R := R) (n := n + 1) u ⟨k, by omega⟩) (g (n := n + 1) u i) :=
        commute_g (u := u) (n := n + 1) (Or.inr (by simp; omega))
      have hcginv : Commute (↑(unitG (n := n + 1) u ⟨k, by omega⟩)⁻¹ : GeneralizedTypeB R u (n + 1))
          (g (n := n + 1) u i) := by
        rw [val_inv_unitG]
        exact hcg.sub_left (Algebra.commute_algebraMap_left _ _)
      exact (hcg.mul_left (ih (by omega) (by omega))).mul_left hcginv

/-- Conjugation shift identity $(t'_{i+1})^k g_i = g_i (t'_i)^k$ for all $k \in \mathbb{Z}$. -/
theorem conjLoop_succ_zpow_mul_g {n : ℕ} (i : Fin n) (k : ℤ) :
    ((unitConjLoop (R := R) u i.succ ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)) * g (n := n + 1) u i =
      g (n := n + 1) u i * ((unitConjLoop u i.castSucc ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)) := by
  have hu : unitConjLoop (R := R) u i.succ ^ k * unitG (n := n + 1) u i =
      unitG (n := n + 1) u i * unitConjLoop u i.castSucc ^ k := by
    rw [unitConjLoop_succ, conj_zpow, inv_mul_cancel_right]
  exact congrArg Units.val hu

/-- Specialized conjugation shift at the top strand:
$(t'_{n+1})^k g_n = g_n (t'_n)^k$ in $\mathcal{H}_{1,n+2}(u)$. -/
theorem conjLoop_last_zpow_mul_g_last {n : ℕ} (k : ℤ) :
    ((unitConjLoop (R := R) u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * g (n := n + 2) u (Fin.last n) =
      g (n := n + 2) u (Fin.last n) *
        ((unitConjLoop u (Fin.last n).castSucc ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) :=
  conjLoop_succ_zpow_mul_g u (Fin.last n) k

/-- Key commutator identity for $(t'_1)^k$ with $t$ in $\mathcal{H}_{1,n+2}(u)$:
$$(t'_1)^k t - t (t'_1)^k = (u - u^{-1}) \cdot \bigl(t^k g_0 t - g_0 t^{k+1}\bigr)$$
for all $k \in \mathbb{Z}$. -/
theorem conjLoop_one_zpow_commutator_t {n : ℕ} (k : ℤ) :
    ((unitConjLoop (R := R) u ⟨1, by omega⟩ ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * t u -
      t u * ((unitConjLoop u ⟨1, by omega⟩ ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) =
      ((u : R) - ↑u⁻¹) •
        (((unitT u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
            g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u -
          g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ *
            ((unitT u ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
              GeneralizedTypeB R u (n + 2))) := by
  set c : R := (u : R) - ↑u⁻¹
  set g0 : (GeneralizedTypeB R u (n + 2))ˣ := unitG (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩
  set t0 : (GeneralizedTypeB R u (n + 2))ˣ := unitT u
  set t1 : (GeneralizedTypeB R u (n + 2))ˣ := unitLoop u ⟨1, by omega⟩
  set tp1 : (GeneralizedTypeB R u (n + 2))ˣ := unitConjLoop u ⟨1, by omega⟩
  have htp1 : ∀ m : ℤ, tp1 ^ m = g0 * t0 ^ m * g0⁻¹ := fun m ↦ by
    change unitConjLoop u (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).succ ^ m = _
    rw [unitConjLoop_succ, conj_zpow]; rfl
  have ht1g0 : (t1 : GeneralizedTypeB R u (n + 2)) * g0 -
      c • (t1 : GeneralizedTypeB R u (n + 2)) = (g0 : GeneralizedTypeB R u (n + 2)) * t0 := by
    have h := g_mul_loop_left (R := R) u (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc = 0 from rfl, loop_zero] at h
    exact h.symm
  have hcomm_t1_t0 :
      Commute (t1 : GeneralizedTypeB R u (n + 2)) (t0 : GeneralizedTypeB R u (n + 2)) := by
    have h := (commute_loop (R := R) u (0 : Fin (n + 2)) ⟨1, by omega⟩).symm
    rw [loop_zero] at h
    exact h
  have hcomm_t0_zpow : ∀ m : ℤ,
      Commute ((t0 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2))
        (t0 : GeneralizedTypeB R u (n + 2)) := fun m ↦ by
    have : t0 ^ m * t0 = t0 * t0 ^ m := by
      rw [← zpow_add_one, ← zpow_one_add, add_comm m 1]
    exact congrArg Units.val this
  have hcomm_t1_zpow : ∀ m : ℤ,
      Commute (t1 : GeneralizedTypeB R u (n + 2))
        ((t0 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) := fun m ↦ by
    have hc : Commute t1 t0 := Units.ext hcomm_t1_t0.eq
    exact congrArg Units.val (hc.zpow_right m).eq
  have hstep : ∀ m : ℤ,
      ((tp1 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) =
        (t1 : GeneralizedTypeB R u (n + 2)) * (tp1 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) -
          c • ((t1 : GeneralizedTypeB R u (n + 2)) * (t0 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) *
            (↑g0⁻¹ : GeneralizedTypeB R u (n + 2))) := fun m ↦ by
    have hmul : (tp1 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) =
        g0 * t0 * t0 ^ m * g0⁻¹ := by
      rw [htp1, add_comm m 1, zpow_one_add, ← mul_assoc g0 t0]
    rw [hmul, htp1]
    simp only [Units.val_mul]
    rw [← ht1g0, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [mul_assoc]
  have hcomm_g0inv : (↑g0⁻¹ : GeneralizedTypeB R u (n + 2)) * t0 -
      (t0 : GeneralizedTypeB R u (n + 2)) * ↑g0⁻¹ =
      (g0 : GeneralizedTypeB R u (n + 2)) * t0 - (t0 : GeneralizedTypeB R u (n + 2)) * g0 := by
    have hinv : (↑g0⁻¹ : GeneralizedTypeB R u (n + 2)) = g0 - algebraMap R _ c :=
      val_inv_unitG (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩
    rw [hinv, sub_mul, mul_sub, Algebra.commutes]; abel
  have hiff : ∀ m : ℤ,
      (((tp1 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) * t0 -
          (t0 : GeneralizedTypeB R u (n + 2)) * ↑(tp1 ^ m) =
        c • (((t0 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
            g0 * t0 - (g0 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ (m + 1)))) ↔
      (((tp1 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) * t0 -
          (t0 : GeneralizedTypeB R u (n + 2)) * ↑(tp1 ^ (m + 1)) =
        c • (((t0 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
            g0 * t0 - (g0 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ (m + 1 + 1)))) := fun m ↦ by
    have hlhs :
        ((tp1 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) * t0 -
          (t0 : GeneralizedTypeB R u (n + 2)) * ↑(tp1 ^ (m + 1)) =
        (t1 : GeneralizedTypeB R u (n + 2)) *
          ((↑(tp1 ^ m) : GeneralizedTypeB R u (n + 2)) * t0 - t0 * ↑(tp1 ^ m)) -
        c • ((t1 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ m) *
          ((g0 : GeneralizedTypeB R u (n + 2)) * t0 - t0 * g0)) := by
      rw [hstep m, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      simp only [mul_assoc]
      rw [← mul_assoc (t0 : GeneralizedTypeB R u (n + 2)) t1, ← hcomm_t1_t0.eq,
        mul_assoc (t1 : GeneralizedTypeB R u (n + 2)) t0,
        ← mul_assoc (t0 : GeneralizedTypeB R u (n + 2)) t1, ← hcomm_t1_t0.eq,
        mul_assoc (t1 : GeneralizedTypeB R u (n + 2)) t0,
        ← mul_assoc (t0 : GeneralizedTypeB R u (n + 2)) (↑(t0 ^ m)), ← (hcomm_t0_zpow m).eq]
      rw [← hcomm_g0inv]
      simp only [mul_sub, smul_sub, mul_assoc]; abel
    have hrhs :
        (t1 : GeneralizedTypeB R u (n + 2)) *
          (c • (((t0 ^ m : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
              g0 * t0 - g0 * ↑(t0 ^ (m + 1)))) -
          c • ((t1 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ m) *
            ((g0 : GeneralizedTypeB R u (n + 2)) * t0 - t0 * g0)) =
        c • (((t0 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
            g0 * t0 - (g0 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ (m + 1 + 1))) := by
      have ht1g0' : (t1 : GeneralizedTypeB R u (n + 2)) * g0 =
          (g0 : GeneralizedTypeB R u (n + 2)) * t0 + c • (t1 : GeneralizedTypeB R u (n + 2)) :=
        eq_add_of_sub_eq ht1g0
      have hz1 : ((t0 ^ (m + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) = ↑(t0 ^ m) * t0 := by
        rw [zpow_add_one, Units.val_mul]
      have hz2 : ((t0 ^ (m + 1 + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) = t0 * ↑(t0 ^ (m + 1)) := by
        rw [add_comm (m + 1) 1, zpow_one_add, Units.val_mul]
      rw [mul_smul_comm, ← smul_sub]
      congr 1
      calc (t1 : GeneralizedTypeB R u (n + 2)) * (↑(t0 ^ m) * g0 * t0 - g0 * ↑(t0 ^ (m + 1))) -
              t1 * ↑(t0 ^ m) * (g0 * t0 - t0 * g0)
          = (t1 : GeneralizedTypeB R u (n + 2)) * (↑(t0 ^ m) * t0) * g0 -
              (t1 * g0) * ↑(t0 ^ (m + 1)) := by simp only [mul_sub, mul_assoc]; abel
        _ = (t1 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ (m + 1)) * g0 -
              (t1 * g0) * ↑(t0 ^ (m + 1)) := by rw [← hz1]
        _ = ↑(t0 ^ (m + 1)) * ((t1 : GeneralizedTypeB R u (n + 2)) * g0) -
              (t1 * g0) * ↑(t0 ^ (m + 1)) := by
            rw [(hcomm_t1_zpow (m + 1)).eq, mul_assoc]
        _ = ↑(t0 ^ (m + 1)) * ((g0 : GeneralizedTypeB R u (n + 2)) * t0 + c • t1) -
              ((g0 : GeneralizedTypeB R u (n + 2)) * t0 + c • t1) * ↑(t0 ^ (m + 1)) := by
            rw [ht1g0']
        _ = ↑(t0 ^ (m + 1)) * g0 * t0 -
              (g0 : GeneralizedTypeB R u (n + 2)) * (t0 * ↑(t0 ^ (m + 1))) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, (hcomm_t1_zpow (m + 1)).eq]
            simp only [mul_assoc]; abel
        _ = ↑(t0 ^ (m + 1)) * g0 * t0 - g0 * ↑(t0 ^ (m + 1 + 1)) := by rw [← hz2]
    rw [hlhs, ← hrhs]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 : (t1 : GeneralizedTypeB R u (n + 2)) *
          ((↑(tp1 ^ m) : GeneralizedTypeB R u (n + 2)) * t0 - t0 * ↑(tp1 ^ m)) =
          t1 * (c • (↑(t0 ^ m) * g0 * t0 - g0 * ↑(t0 ^ (m + 1)))) := sub_left_inj.mp h
      have h2 := congrArg (fun x ↦ (↑t1⁻¹ : GeneralizedTypeB R u (n + 2)) * x) h1
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using h2
  change ((tp1 ^ k : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) * t0 -
      (t0 : GeneralizedTypeB R u (n + 2)) * ↑(tp1 ^ k) =
    c • (((t0 ^ k : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) *
      g0 * t0 - (g0 : GeneralizedTypeB R u (n + 2)) * ↑(t0 ^ (k + 1)))
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => exact (hiff m).mp ih
  | pred m ih =>
    have h := hiff (-(m : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [sub_add_cancel]
    exact h.mpr ih

end LoopingElements

end GeneralizedTypeB

end HeckeAlgebra
