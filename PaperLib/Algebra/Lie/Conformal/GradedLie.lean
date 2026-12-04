module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.DifferentialGraded.LInfinity.ThreeBracket
public import PaperLib.Algebra.Lie.Conformal.Module
public import PaperLib.Algebra.Lie.Conformal.NijenhuisRichardsonJacobi
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Graded Lie Algebra Structure on Conformal Cochains

This module packages the positive-arity conformal cochain spaces `C^m(A, A)` (`m ≥ 1`) into a
`ℤ`-graded `R`-module
`LieConformal.CochainTotal R A := ⨁ k : ℤ, LieConformal.cochainTotalPiece R A k` and equips it
with:

1. The internal `ℤ`-grading `LieConformal.cochainTotalGrading R A` (arity-`m` cochains in degree
   `m : ℤ`, supported in degrees `k ≥ 1`), equipped with the `DirectSum.Decomposition` instance
   `DirectSum.instDecompositionSummand`.
2. The `R`-bilinear composition `LieConformal.nrCompTotal R A` and Nijenhuis--Richardson bracket
   `LieConformal.nrBracketTotal R A`, forming a graded Lie algebra of shifted degree `s = -1`:
   `TauCeti.IsGradedLieAlgebra (cochainTotalGrading R A) (-1) (nrBracketTotal R A)`.
3. The Maurer--Cartan characterization of Lie conformal brackets on `A`: for any
   `br ∈ sesquiSkewBilinearSubmodule R A A`, setting
   `π = (cochainTwoEquiv R A A).symm br ∈ Cochain R A A 2`, we have `nrComp π π = 0` over an
   arbitrary commutative ring `R` if and only if `IsLieConformalBracket br.1`, and when
   `Invertible (2 : R)`, `nrBracket π π = 0` (and likewise `[ι₂ π, ι₂ π] = 0` in
   `CochainTotal R A`) if and only if `IsLieConformalBracket br.1`.
4. Explicit Virasoro (`[π_Vir, π_Vir]_NR = 0`) and cubic counterexample (`nrComp ≠ 0`) witnesses.

## Main declarations

* `LieConformal.cochainTotalPiece`, `LieConformal.CochainTotal`,
  `LieConformal.cochainTotalPieceEquiv`, `LieConformal.cochainTotalOf`,
  `LieConformal.cochainTotalGrading`, `LieConformal.cochainTotalOf_mem`.
* `LieConformal.nrCompTotal`, `LieConformal.nrCompTotal_of_of`, `LieConformal.nrBracketTotal`,
  `LieConformal.nrBracketTotal_of_of`, `LieConformal.isGradedLieAlgebra_nrBracketTotal`.
* `LieConformal.nrBracket_two_self`, `LieConformal.nrComp_cochainTwoEquiv_self_eq_zero_iff`,
  `LieConformal.nrBracket_cochainTwoEquiv_self_eq_zero_iff`,
  `LieConformal.nrBracketTotal_cochainTwoEquiv_self_eq_zero_iff`.
* `LieConformal.virasoroCochainTwo`, `LieConformal.virasoro_nrComp_self_eq_zero`,
  `LieConformal.virasoro_nrBracket_self_eq_zero`, `LieConformal.cubicTestCochainTwo`,
  `LieConformal.cubicTestBracket_nrComp_self_ne_zero`.
-/

public section

open scoped DirectSum Polynomial TensorProduct BigOperators
open PaperLib

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-! ### 1. Total cochain direct sum `CochainTotal` and grading `cochainTotalGrading` -/

section GradedTotal

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- The degree-`k` piece of the `ℤ`-graded total cochain space `CochainTotal R A`, equal to
`Cochain R A A (m + 1)` when `k = Int.ofNat (m + 1)` and `PUnit` otherwise (matching
`C^*(A, A) = ⨁_{m ≥ 1} C^m(A, A)` with degree `|f| = m` and Lie-algebra shift `s = -1`). -/
@[expose] def cochainTotalPiece (k : ℤ) : Type _ :=
  match k with
  | Int.ofNat (m + 1) => Cochain R A A (m + 1)
  | Int.ofNat 0 => PUnit
  | Int.negSucc _ => PUnit

noncomputable instance instAddCommGroupCochainTotalPiece (k : ℤ) :
    AddCommGroup (cochainTotalPiece R A k) :=
  match k with
  | Int.ofNat (m + 1) => inferInstanceAs (AddCommGroup (Cochain R A A (m + 1)))
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instModuleCochainTotalPiece (k : ℤ) :
    Module R (cochainTotalPiece R A k) :=
  match k with
  | Int.ofNat (m + 1) => inferInstanceAs (Module R (Cochain R A A (m + 1)))
  | Int.ofNat 0 => inferInstanceAs (Module R PUnit)
  | Int.negSucc _ => inferInstanceAs (Module R PUnit)

/-- The total conformal cochain space `⨁_{m ≥ 1} C^m(A, A)` indexed by `k : ℤ`. -/
abbrev CochainTotal : Type _ :=
  ⨁ k : ℤ, cochainTotalPiece R A k

/-- Canonical `R`-linear equivalence identifying `Cochain R A A m` with
`cochainTotalPiece R A (m : ℤ)` for `1 ≤ m`. -/
noncomputable def cochainTotalPieceEquiv {m : ℕ} (hm : 1 ≤ m) :
    Cochain R A A m ≃ₗ[R] cochainTotalPiece R A (m : ℤ) :=
  match m, hm with
  | n + 1, _ => LinearEquiv.refl R (Cochain R A A (n + 1))

/-- Canonical `R`-linear embedding of `Cochain R A A m` (`1 ≤ m`) into degree `(m : ℤ)` of
`CochainTotal R A`. -/
noncomputable def cochainTotalOf {m : ℕ} (hm : 1 ≤ m) :
    Cochain R A A m →ₗ[R] CochainTotal R A :=
  (DirectSum.lof R ℤ (cochainTotalPiece R A) (m : ℤ)).comp
    (cochainTotalPieceEquiv R A hm).toLinearMap

/-- Definitional unfolding of `LieConformal.cochainTotalOf`. -/
theorem cochainTotalOf_def {m : ℕ} (hm : 1 ≤ m) :
    cochainTotalOf R A hm =
      (DirectSum.lof R ℤ (cochainTotalPiece R A) (m : ℤ)).comp
        (cochainTotalPieceEquiv R A hm).toLinearMap := by rfl

/-- Compatibility of `LieConformal.cochainTotalOf` with `LieConformal.Cochain.cast`. -/
@[simp] theorem cochainTotalOf_cast {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : m₁ = m₂) (f : Cochain R A A m₁) :
    cochainTotalOf R A hm₂ (Cochain.cast h f) = cochainTotalOf R A hm₁ f := by
  subst h; rw [Cochain.cast_rfl]

/-- The internal `ℤ`-grading on `CochainTotal R A` by arity `k : ℤ`. -/
noncomputable def cochainTotalGrading : ℤ → Submodule R (CochainTotal R A) :=
  DirectSum.summand R (cochainTotalPiece R A)

/-- Definitional unfolding of `LieConformal.cochainTotalGrading`. -/
theorem cochainTotalGrading_def :
    cochainTotalGrading R A = DirectSum.summand R (cochainTotalPiece R A) := by rfl

/-- Every embedded `m`-cochain (`1 ≤ m`) lies in degree `(m : ℤ)` of `cochainTotalGrading R A`. -/
theorem cochainTotalOf_mem {m : ℕ} (hm : 1 ≤ m) (f : Cochain R A A m) :
    cochainTotalOf R A hm f ∈ cochainTotalGrading R A (m : ℤ) :=
  DirectSum.lof_mem_summand (m : ℤ) _

/-- `cochainTotalOf R A hm` is injective for every `1 ≤ m`. -/
theorem cochainTotalOf_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (cochainTotalOf R A hm) := by
  intro f g hfg
  have h1 : cochainTotalPieceEquiv R A hm f = cochainTotalPieceEquiv R A hm g :=
    DirectSum.of_injective (m : ℤ) hfg
  exact (cochainTotalPieceEquiv R A hm).injective h1

private lemma mem_cochainTotalGrading_cases {k : ℤ} {x : CochainTotal R A}
    (hx : x ∈ cochainTotalGrading R A k) :
    (∃ (m : ℕ) (hm : 1 ≤ m) (_hk : k = (m : ℤ)) (f : Cochain R A A m),
      x = cochainTotalOf R A hm f) ∨ x = 0 := by
  rw [cochainTotalGrading_def, DirectSum.mem_summand] at hx
  obtain ⟨u, rfl⟩ := hx
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      right
      have hu : u = 0 := by cases (u : PUnit); rfl
      rw [hu, map_zero]
    | succ d =>
      left
      refine ⟨d + 1, by omega, rfl, (cochainTotalPieceEquiv R A (by omega)).symm u, ?_⟩
      change DirectSum.of (cochainTotalPiece R A) (Int.ofNat (d + 1)) u =
        DirectSum.lof R ℤ (cochainTotalPiece R A) ((d + 1 : ℕ) : ℤ)
          (cochainTotalPieceEquiv R A (by omega)
            ((cochainTotalPieceEquiv R A (by omega)).symm u))
      rw [LinearEquiv.apply_symm_apply]; rfl
  | negSucc _ =>
    right
    have hu : u = 0 := by cases (u : PUnit); rfl
    rw [hu, map_zero]

private noncomputable def pieceCast {k₁ k₂ : ℤ} (h : k₁ = k₂) :
    cochainTotalPiece R A k₁ →ₗ[R] cochainTotalPiece R A k₂ := by
  subst h; exact LinearMap.id

private lemma lof_pieceCast {k₁ k₂ : ℤ} (h : k₁ = k₂) (x : cochainTotalPiece R A k₁) :
    DirectSum.lof R ℤ (cochainTotalPiece R A) k₂ (pieceCast R A h x) =
      DirectSum.lof R ℤ (cochainTotalPiece R A) k₁ x := by
  subst h; rfl

private noncomputable def nrPieceOp (op : ∀ {m n : ℕ},
    Cochain R A A m →ₗ[R] Cochain R A A n →ₗ[R] Cochain R A A (m + n - 1)) :
    ∀ p q : ℤ, cochainTotalPiece R A p →ₗ[R] cochainTotalPiece R A q →ₗ[R]
      cochainTotalPiece R A (p + q - 1)
  | Int.ofNat (m + 1), Int.ofNat (n + 1) =>
    have hpq : ((m + 1 + (n + 1) - 1 : ℕ) : ℤ) =
        Int.ofNat (m + 1) + Int.ofNat (n + 1) - 1 := by
      change ((m + 1 + (n + 1) - 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) - 1
      omega
    have post : Cochain R A A (m + 1 + (n + 1) - 1) →ₗ[R]
        cochainTotalPiece R A (Int.ofNat (m + 1) + Int.ofNat (n + 1) - 1) :=
      (pieceCast R A hpq).comp
        (cochainTotalPieceEquiv R A (by omega : 1 ≤ m + 1 + (n + 1) - 1)).toLinearMap
    let raw : cochainTotalPiece R A (Int.ofNat (m + 1)) →ₗ[R]
        cochainTotalPiece R A (Int.ofNat (n + 1)) →ₗ[R]
        cochainTotalPiece R A (Int.ofNat (m + 1) + Int.ofNat (n + 1) - 1) :=
      { toFun := fun f ↦
          { toFun := fun g ↦
              post (op ((cochainTotalPieceEquiv R A (by omega : 1 ≤ m + 1)).symm f)
                ((cochainTotalPieceEquiv R A (by omega : 1 ≤ n + 1)).symm g))
            map_add' := fun g₁ g₂ ↦ by simp [map_add]
            map_smul' := fun r g ↦ by simp [map_smul] }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp [map_add]
        map_smul' := fun r f ↦ LinearMap.ext fun g ↦ by simp [map_smul] }
    raw
  | _, _ => 0

private noncomputable def nrTotalOp (op : ∀ {m n : ℕ},
    Cochain R A A m →ₗ[R] Cochain R A A n →ₗ[R] Cochain R A A (m + n - 1)) :
    CochainTotal R A →ₗ[R] CochainTotal R A →ₗ[R] CochainTotal R A :=
  DirectSum.toModule R ℤ (CochainTotal R A →ₗ[R] CochainTotal R A) fun p ↦
    { toFun := fun x ↦ DirectSum.toModule R ℤ (CochainTotal R A) fun q ↦
        (DirectSum.lof R ℤ (cochainTotalPiece R A) (p + q - 1)).comp
          (nrPieceOp R A op p q x)
      map_add' := fun x₁ x₂ ↦ DirectSum.linearMap_ext R fun q ↦ LinearMap.ext fun y ↦ by
        simp [map_add]
      map_smul' := fun r x ↦ DirectSum.linearMap_ext R fun q ↦ LinearMap.ext fun y ↦ by
        simp [map_smul] }

private lemma nrTotalOp_of_of (op : ∀ {m n : ℕ},
    Cochain R A A m →ₗ[R] Cochain R A A n →ₗ[R] Cochain R A A (m + n - 1))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) :
    nrTotalOp R A op (cochainTotalOf R A hm f) (cochainTotalOf R A hn g) =
      cochainTotalOf R A (by omega : 1 ≤ m + n - 1) (op f g) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [cochainTotalOf_def, cochainTotalOf_def, nrTotalOp]
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
      change DirectSum.lof R ℤ (cochainTotalPiece R A) (Int.ofNat (m' + 1) + Int.ofNat (n' + 1) - 1)
          (nrPieceOp R A op (Int.ofNat (m' + 1)) (Int.ofNat (n' + 1))
            (cochainTotalPieceEquiv R A hm f) (cochainTotalPieceEquiv R A hn g)) = _
      dsimp only [nrPieceOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, lof_pieceCast]
      rfl

/-- The `R`-bilinear Nijenhuis--Richardson composition on the graded total cochain space
`CochainTotal R A`. -/
noncomputable def nrCompTotal :
    CochainTotal R A →ₗ[R] CochainTotal R A →ₗ[R] CochainTotal R A :=
  nrTotalOp R A nrComp

/-- Evaluating `nrCompTotal R A` on embedded homogeneous cochains `cochainTotalOf R A hm f` and
`cochainTotalOf R A hn g`. -/
@[simp] theorem nrCompTotal_of_of {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) :
    nrCompTotal R A (cochainTotalOf R A hm f) (cochainTotalOf R A hn g) =
      cochainTotalOf R A (by omega : 1 ≤ m + n - 1) (nrComp f g) :=
  nrTotalOp_of_of R A nrComp hm hn f g

/-- The `R`-bilinear Nijenhuis--Richardson graded Lie bracket on `CochainTotal R A`
of degree `-1`. -/
noncomputable def nrBracketTotal :
    CochainTotal R A →ₗ[R] CochainTotal R A →ₗ[R] CochainTotal R A :=
  nrTotalOp R A nrBracket

/-- Evaluating `nrBracketTotal R A` on embedded homogeneous cochains `cochainTotalOf R A hm f` and
`cochainTotalOf R A hn g`. -/
@[simp] theorem nrBracketTotal_of_of {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) :
    nrBracketTotal R A (cochainTotalOf R A hm f) (cochainTotalOf R A hn g) =
      cochainTotalOf R A (by omega : 1 ≤ m + n - 1) (nrBracket f g) :=
  nrTotalOp_of_of R A nrBracket hm hn f g

/-- Expression for `nrBracketTotal` on embedded homogeneous cochains as the graded commutator
of `nrCompTotal`. -/
theorem nrBracketTotal_of_of_eq_sub {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) :
    nrBracketTotal R A (cochainTotalOf R A hm f) (cochainTotalOf R A hn g) =
      nrCompTotal R A (cochainTotalOf R A hm f) (cochainTotalOf R A hn g) -
        (((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow •
          nrCompTotal R A (cochainTotalOf R A hn g) (cochainTotalOf R A hm f) := by
  rw [nrBracketTotal_of_of, nrCompTotal_of_of, nrCompTotal_of_of, nrBracket_def, map_sub,
    Units.smul_def, map_zsmul, ← Units.smul_def, cochainTotalOf_cast]

/-- **`(CochainTotal R A, nrBracketTotal R A)` is a graded Lie algebra of degree `-1`** with
respect to `cochainTotalGrading R A`, over an arbitrary commutative ring `R`. -/
theorem isGradedLieAlgebra_nrBracketTotal :
    TauCeti.IsGradedLieAlgebra (cochainTotalGrading R A) (-1) (nrBracketTotal R A) where
  bracket_mem {p q x y} hx hy := by
    rcases mem_cochainTotalGrading_cases R A hx with ⟨m, hm, rfl, f, rfl⟩ | rfl
    · rcases mem_cochainTotalGrading_cases R A hy with ⟨n, hn, rfl, g, rfl⟩ | rfl
      · rw [nrBracketTotal_of_of,
          show (m : ℤ) + (n : ℤ) + -1 = ((m + n - 1 : ℕ) : ℤ) by omega]
        exact cochainTotalOf_mem R A (by omega) (nrBracket f g)
      · simp [zero_mem]
    · simp [zero_mem]
  skew {p q x y} hx hy := by
    rcases mem_cochainTotalGrading_cases R A hx with ⟨m, hm, rfl, f, rfl⟩ | rfl
    · rcases mem_cochainTotalGrading_cases R A hy with ⟨n, hn, rfl, g, rfl⟩ | rfl
      · rw [nrBracketTotal_of_of, nrBracketTotal_of_of,
          ← cochainTotalOf_cast R A (by omega) (by omega)
            (by rw [Nat.add_comm] : n + m - 1 = m + n - 1),
          nrBracket_skew, map_neg, lm_units_smul, show (m : ℤ) + -1 = (m : ℤ) - 1 by ring,
          show (n : ℤ) + -1 = (n : ℤ) - 1 by ring]
      · simp
    · simp
  jacobi {p q r x y z} hx hy hz := by
    rcases mem_cochainTotalGrading_cases R A hx with ⟨m, hm, rfl, f, rfl⟩ | rfl
    · rcases mem_cochainTotalGrading_cases R A hy with ⟨n, hn, rfl, g, rfl⟩ | rfl
      · rcases mem_cochainTotalGrading_cases R A hz with ⟨s, hs, rfl, h, rfl⟩ | rfl
        · rw [nrBracketTotal_of_of, nrBracketTotal_of_of, nrBracketTotal_of_of,
            nrBracketTotal_of_of, nrBracketTotal_of_of, nrBracketTotal_of_of,
            ← cochainTotalOf_cast R A (by omega) (by omega)
              (by omega : (m + n - 1) + s - 1 = m + (n + s - 1) - 1),
            ← cochainTotalOf_cast R A (by omega) (by omega)
              (by omega : n + (m + s - 1) - 1 = m + (n + s - 1) - 1),
            nrBracket_jacobi hm hn hs f g h, map_add, lm_units_smul,
            show (m : ℤ) + -1 = (m : ℤ) - 1 by ring, show (n : ℤ) + -1 = (n : ℤ) - 1 by ring]
        · simp
      · simp
    · simp

end GradedTotal

/-! ### 2. Maurer--Cartan characterization of Lie conformal brackets -/

section MaurerCartan

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

private lemma nrComp_two_two_apply (f g : Cochain R A A 2) (x : Fin 3 → A) :
    nrComp f g x =
      nrSummand (by omega : 1 ≤ 2) f g 1 x -
        nrSummand (by omega : 1 ≤ 2) f g (Equiv.swap (1 : Fin 3) 2) x +
        nrSummand (by omega : 1 ≤ 2) f g
          (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) x := by
  rw [nrComp_def (by omega) (by omega)]
  change (∑ σ ∈ Equiv.Perm.unshuffleFinset 2 3,
      Equiv.Perm.sign σ • nrSummand (by omega : 1 ≤ 2) f g σ x) = _
  rw [Equiv.Perm.unshuffleFinset_two_three]
  have hne1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  have hne2 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  have hne3 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  rw [Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := Equiv.Perm.sign_one
  have hs2 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs3 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    norm_num
  rw [hs1, hs2, hs3, one_smul, Units.neg_smul, one_smul, one_smul, sub_eq_add_neg, add_assoc]

private lemma evalSubst_nrSummand_two_one (br : sesquiSkewBilinearSubmodule R A A)
    (a b c : A) :
    let π := (cochainTwoEquiv R A A).symm br
    nrSummand (by omega : 1 ≤ 2) π π (1 : Equiv.Perm (Fin 3)) ![a, b, c] =
      applyLeftAdd R (br.1.flip c) (br.1 a b) := by
  intro π
  rw [nrSummand_def]
  have hx01 : (fun j : Fin 2 ↦ ![a, b, c] ((1 : Equiv.Perm (Fin 3)) ⟨j.1, by omega⟩)) =
      ![a, b] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hx01]
  dsimp only [π]
  rw [cochainTwoEquiv_symm_apply]
  have hab : (![a, b] : Fin 2 → A) 0 = a ∧ (![a, b] : Fin 2 → A) 1 = b := ⟨rfl, rfl⟩
  rw [hab.1, hab.2]
  induction br.1 a b using TensorProduct.inductionOn with
  | tmul p u =>
    rw [polyTensorEquivMvOne_tmul, applySubstMulti_tmul, nrOuterLinear_apply,
      cochainTwoEquiv_symm_apply]
    have htu : nrOuterTuple (m := 2) (n := 2) (1 : Equiv.Perm (Fin 3)) ![a, b, c] u = ![u, c] :=
      funext fun i ↦ by fin_cases i <;> simp [nrOuterTuple_def]
    rw [htu]
    have huc : (![u, c] : Fin 2 → A) 0 = u ∧ (![u, c] : Fin 2 → A) 1 = c := ⟨rfl, rfl⟩
    rw [huc.1, huc.2]
    change actPoly R (Fin 2) A
        (nrInnerSubst R 2 2 1 ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p))
        (evalSubst R A (nrOuterSubst R 2 2 1) (polyTensorEquivMvOne R A (br.1 u c))) =
      applyLeftAdd R (br.1.flip c) (p ⊗ₜ[R] u)
    rw [applyLeftAdd_tmul, embedAdd_def, evalSubstPoly_def, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    have hinner : nrInnerSubst R 2 2 1 ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p) =
        Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) p := by
      change ((nrInnerSubst R 2 2 1).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom) p =
        Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) p
      congr 1; apply Polynomial.algHom_ext
      have hx0 : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X =
          MvPolynomial.X (0 : Fin 1) :=
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X, hx0,
        nrInnerSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)]
      simp [lambdaTuple_apply]
    have houter : nrOuterSubst R 2 2 1 =
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro r
      have hr : r = 0 := Fin.ext (by omega); subst hr
      simp [nrOuterSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2), Fin.sum_univ_two,
        lambdaTuple_apply]
    rw [hinner, houter, actPoly_aeval_some]; rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]

private lemma evalSubst_nrOuterSubst_flipLambda (ψ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (σ : Equiv.Perm (Fin 3))
    (houter : nrOuterSubst R 2 2 σ =
      (Polynomial.aeval (-ψ Polynomial.X - MvPolynomial.X none)).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom)
    (z : R[X] ⊗[R] A) :
    evalSubst R A (nrOuterSubst R 2 2 σ) (polyTensorEquivMvOne R A (flipLambda R A z)) =
      evalSubstPoly R A ψ z := by
  have h1 : (evalSubst R A (nrOuterSubst R 2 2 σ)).comp (polyTensorEquivMvOne R A).toLinearMap =
      evalSubstPoly R A (Polynomial.aeval (-ψ Polynomial.X - MvPolynomial.X none)) := by
    rw [evalSubstPoly_def, houter]
  change ((evalSubst R A (nrOuterSubst R 2 2 σ)).comp (polyTensorEquivMvOne R A).toLinearMap)
      (flipLambda R A z) = _
  rw [h1, flipLambda_def, ← LinearMap.comp_apply (evalSubstPoly R A _),
    evalSubstPoly_comp_evalSubstOne]
  congr 2; apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, substLift_X_some,
    substLift_X_none, AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_apply,
    MvPolynomial.eval₂_X]
  abel

private lemma evalSubst_nrSummand_two_swap12 (br : sesquiSkewBilinearSubmodule R A A)
    (a b c : A) :
    let π := (cochainTwoEquiv R A A).symm br
    nrSummand (by omega : 1 ≤ 2) π π (Equiv.swap (1 : Fin 3) 2) ![a, b, c] =
      -applyLeft₁ R (br.1 b) (br.1 a c) := by
  intro π
  rw [nrSummand_def]
  have hx02 : (fun j : Fin 2 ↦ ![a, b, c] (Equiv.swap (1 : Fin 3) 2 ⟨j.1, by omega⟩)) =
      ![a, c] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hx02]
  dsimp only [π]
  rw [cochainTwoEquiv_symm_apply]
  have hac : (![a, c] : Fin 2 → A) 0 = a ∧ (![a, c] : Fin 2 → A) 1 = c := ⟨rfl, rfl⟩
  rw [hac.1, hac.2]
  have hskew : ∀ u v : A, br.1 u v = -flipLambda R A (br.1 v u) :=
    ((mem_sesquiSkewBilinearSubmodule R A A).mp br.2).2
  induction br.1 a c using TensorProduct.inductionOn with
  | tmul p u =>
    rw [polyTensorEquivMvOne_tmul, applySubstMulti_tmul, nrOuterLinear_apply,
      cochainTwoEquiv_symm_apply]
    have htu : nrOuterTuple (m := 2) (n := 2) (Equiv.swap (1 : Fin 3) 2) ![a, b, c] u = ![u, b] :=
      funext fun i ↦ by fin_cases i <;> simp [nrOuterTuple_def]
    rw [htu]
    have hub : (![u, b] : Fin 2 → A) 0 = u ∧ (![u, b] : Fin 2 → A) 1 = b := ⟨rfl, rfl⟩
    rw [hub.1, hub.2]
    change actPoly R (Fin 2) A (nrInnerSubst R 2 2 (Equiv.swap 1 2)
          ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p))
        (evalSubst R A (nrOuterSubst R 2 2 (Equiv.swap 1 2))
          (polyTensorEquivMvOne R A (br.1 u b))) =
      -applyLeft₁ R (br.1 b) (p ⊗ₜ[R] u)
    rw [hskew u b, map_neg, map_neg, map_neg, applyLeft₁_tmul, embedSnd_def, neg_inj]
    have hs0 : (Equiv.swap (1 : Fin 3) 2 ⟨0, by omega⟩) = (0 : Fin 3) := by decide
    have hs1 : (Equiv.swap (1 : Fin 3) 2 ⟨1, by omega⟩) = (2 : Fin 3) := by decide
    have hinner : nrInnerSubst R 2 2 (Equiv.swap 1 2)
          ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p) =
        Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) p := by
      change ((nrInnerSubst R 2 2 (Equiv.swap 1 2)).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom) p =
        Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) p
      congr 1; apply Polynomial.algHom_ext
      have hx0 : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X =
          MvPolynomial.X (0 : Fin 1) :=
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp)
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X, hx0,
        nrInnerSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2),
        show (⟨(0 : Fin 1).1, by omega⟩ : Fin 3) = ⟨0, by omega⟩ from rfl, hs0,
        lambdaTuple_of_lt R (by decide : (0 : Fin 3).1 < 3 - 1)]; rfl
    have houter : nrOuterSubst R 2 2 (Equiv.swap 1 2) =
        (Polynomial.aeval (-Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))
            (Polynomial.X : R[X]) - MvPolynomial.X none)).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro r
      have hr : r = 0 := Fin.ext (by omega); subst hr
      rw [nrOuterSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)]
      simp only [Fin.val_zero, ↓reduceIte, Fin.sum_univ_two, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X,
        Polynomial.aeval_X]
      change lambdaTuple R 3 (Equiv.swap 1 2 ⟨0, by omega⟩) +
          lambdaTuple R 3 (Equiv.swap 1 2 ⟨1, by omega⟩) = _
      rw [hs0, hs1, lambdaTuple_of_lt R (by decide : (0 : Fin 3).1 < 3 - 1),
        lambdaTuple_of_eq R (by decide : (2 : Fin 3).1 = 3 - 1), Fin.sum_univ_two]
      simp; abel
    rw [hinner, evalSubst_nrOuterSubst_flipLambda
      (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) (Equiv.swap 1 2) houter,
      actPoly_aeval_some]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]

private lemma evalSubst_nrSummand_two_cycle (br : sesquiSkewBilinearSubmodule R A A)
    (a b c : A) :
    let π := (cochainTwoEquiv R A A).symm br
    nrSummand (by omega : 1 ≤ 2) π π (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
        ![a, b, c] =
      -applyRight₁ R (br.1 a) (br.1 b c) := by
  intro π
  rw [nrSummand_def]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  have hx12 : (fun j : Fin 2 ↦ ![a, b, c] (σ ⟨j.1, by omega⟩)) = ![b, c] := funext fun j ↦ by
    fin_cases j <;> rfl
  rw [hx12]
  dsimp only [π]
  rw [cochainTwoEquiv_symm_apply]
  have hbc : (![b, c] : Fin 2 → A) 0 = b ∧ (![b, c] : Fin 2 → A) 1 = c := ⟨rfl, rfl⟩
  rw [hbc.1, hbc.2]
  have hskew : ∀ u v : A, br.1 u v = -flipLambda R A (br.1 v u) :=
    ((mem_sesquiSkewBilinearSubmodule R A A).mp br.2).2
  induction br.1 b c using TensorProduct.inductionOn with
  | tmul p u =>
    rw [polyTensorEquivMvOne_tmul, applySubstMulti_tmul, nrOuterLinear_apply,
      cochainTwoEquiv_symm_apply]
    have htu : nrOuterTuple (m := 2) (n := 2) σ ![a, b, c] u = ![u, a] := funext fun i ↦ by
      fin_cases i <;> simp [nrOuterTuple_def, σ]
    rw [htu]
    have hua : (![u, a] : Fin 2 → A) 0 = u ∧ (![u, a] : Fin 2 → A) 1 = a := ⟨rfl, rfl⟩
    rw [hua.1, hua.2]
    change actPoly R (Fin 2) A (nrInnerSubst R 2 2 σ
          ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p))
        (evalSubst R A (nrOuterSubst R 2 2 σ) (polyTensorEquivMvOne R A (br.1 u a))) =
      -applyRight₁ R (br.1 a) (p ⊗ₜ[R] u)
    rw [hskew u a, map_neg, map_neg, map_neg, applyRight₁_tmul, embedFst_def, neg_inj]
    have hs0 : σ ⟨0, by omega⟩ = (1 : Fin 3) := by decide
    have hs1 : σ ⟨1, by omega⟩ = (2 : Fin 3) := by decide
    have hinner : nrInnerSubst R 2 2 σ ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm p) =
        Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))) p := by
      change ((nrInnerSubst R 2 2 σ).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom) p =
        Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2))) p
      congr 1; apply Polynomial.algHom_ext
      have hx0 : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X =
          MvPolynomial.X (0 : Fin 1) :=
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp)
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X, hx0,
        nrInnerSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2),
        show (⟨(0 : Fin 1).1, by omega⟩ : Fin 3) = ⟨0, by omega⟩ from rfl, hs0,
        lambdaTuple_of_lt R (by decide : (1 : Fin 3).1 < 3 - 1)]; rfl
    have houter : nrOuterSubst R 2 2 σ =
        (Polynomial.aeval (-Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))
            (Polynomial.X : R[X]) - MvPolynomial.X none)).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro r
      have hr : r = 0 := Fin.ext (by omega); subst hr
      rw [nrOuterSubst_X R (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)]
      simp only [Fin.val_zero, ↓reduceIte, Fin.sum_univ_two, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X,
        Polynomial.aeval_X]
      change lambdaTuple R 3 (σ ⟨0, by omega⟩) + lambdaTuple R 3 (σ ⟨1, by omega⟩) = _
      rw [hs0, hs1, lambdaTuple_of_lt R (by decide : (1 : Fin 3).1 < 3 - 1),
        lambdaTuple_of_eq R (by decide : (2 : Fin 3).1 = 3 - 1), Fin.sum_univ_two]
      simp; abel
    rw [hinner, evalSubst_nrOuterSubst_flipLambda
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) σ houter, actPoly_aeval_some]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]

/-- Over any commutative ring `R`, `[π, π]_NR = (2 : R) • (π ⋄ π)` for every conformal
`2`-cochain `π : Cochain R A A 2`. -/
theorem nrBracket_two_self (π : Cochain R A A 2) :
    nrBracket π π = (2 : R) • nrComp π π := by
  ext x
  rw [nrBracket_apply, Cochain.smul_apply]
  have hpow : ((((2 : ℕ) : ℤ) - 1) * (((2 : ℕ) : ℤ) - 1)).negOnePow = -1 := by norm_num
  rw [hpow, Units.neg_smul, one_smul, sub_neg_eq_add, Cochain.cast_rfl, two_smul R]

/-- **Characteristic-free Maurer--Cartan characterization** of Lie conformal brackets: for any
conformally sesquilinear, skew-symmetric bilinear map `br ∈ sesquiSkewBilinearSubmodule R A A`,
its `2`-cochain `π = (cochainTwoEquiv R A A).symm br` satisfies `nrComp π π = 0` over an
arbitrary commutative ring `R` if and only if `IsLieConformalBracket br.1`. -/
theorem nrComp_cochainTwoEquiv_self_eq_zero_iff
    (br : sesquiSkewBilinearSubmodule R A A) :
    let π := (cochainTwoEquiv R A A).symm br
    nrComp π π = 0 ↔ IsLieConformalBracket br.1 := by
  intro π
  have hmem := (mem_sesquiSkewBilinearSubmodule R A A).mp br.2
  constructor
  · intro hcomp
    refine ⟨hmem.1, (isConformalSkew_iff br.1).mpr hmem.2, (isConformalJacobi_iff br.1).mpr ?_⟩
    intro a b c
    have h0 := congrArg (fun f : Cochain R A A 3 ↦ f ![a, b, c]) hcomp
    rw [nrComp_two_two_apply, evalSubst_nrSummand_two_one br a b c,
      evalSubst_nrSummand_two_swap12 br a b c, evalSubst_nrSummand_two_cycle br a b c,
      Cochain.zero_apply] at h0
    have hsub : applyLeftAdd R (br.1.flip c) (br.1 a b) +
        applyLeft₁ R (br.1 b) (br.1 a c) - applyRight₁ R (br.1 a) (br.1 b c) = 0 := by
      simpa [sub_neg_eq_add, sub_eq_add_neg] using h0
    exact (sub_eq_zero.mp hsub).symm
  · intro hbr
    ext x
    have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx, nrComp_two_two_apply, evalSubst_nrSummand_two_one br (x 0) (x 1) (x 2),
      evalSubst_nrSummand_two_swap12 br (x 0) (x 1) (x 2),
      evalSubst_nrSummand_two_cycle br (x 0) (x 1) (x 2), Cochain.zero_apply]
    have hj : applyRight₁ R (br.1 (x 0)) (br.1 (x 1) (x 2)) =
        applyLeftAdd R (br.1.flip (x 2)) (br.1 (x 0) (x 1)) +
          applyLeft₁ R (br.1 (x 1)) (br.1 (x 0) (x 2)) :=
      (isConformalJacobi_iff br.1).mp hbr.jacobi (x 0) (x 1) (x 2)
    rw [hj]
    abel

/-- **Maurer--Cartan characterization** in terms of `nrBracket` (when `2` is invertible in `R`):
`nrBracket π π = 0 ↔ IsLieConformalBracket br.1`. -/
theorem nrBracket_cochainTwoEquiv_self_eq_zero_iff [Invertible (2 : R)]
    (br : sesquiSkewBilinearSubmodule R A A) :
    let π := (cochainTwoEquiv R A A).symm br
    nrBracket π π = 0 ↔ IsLieConformalBracket br.1 := by
  intro π
  rw [nrBracket_two_self]
  have hmc := nrComp_cochainTwoEquiv_self_eq_zero_iff br
  dsimp only at hmc
  rw [← hmc]
  constructor
  · intro h
    simpa using congrArg (fun f : Cochain R A A 3 ↦ ⅟(2 : R) • f) h
  · intro h; rw [h, smul_zero]

/-- **Total-space Maurer--Cartan characterization** (`[ι₂ π, ι₂ π] = 0` in `CochainTotal R A`)
when `2` is invertible in `R`. -/
theorem nrBracketTotal_cochainTwoEquiv_self_eq_zero_iff [Invertible (2 : R)]
    (br : sesquiSkewBilinearSubmodule R A A) :
    let ιπ := cochainTotalOf R A (by omega : 1 ≤ 2) ((cochainTwoEquiv R A A).symm br)
    nrBracketTotal R A ιπ ιπ = 0 ↔ IsLieConformalBracket br.1 := by
  intro ιπ
  dsimp only [ιπ]
  rw [nrBracketTotal_of_of, ← map_zero (cochainTotalOf R A (by omega : 1 ≤ 2 + 2 - 1)),
    (cochainTotalOf_injective R A (by omega : 1 ≤ 2 + 2 - 1)).eq_iff]
  exact nrBracket_cochainTwoEquiv_self_eq_zero_iff br

end MaurerCartan

/-! ### 3. Virasoro and cubic counterexample witnesses -/

section Witnesses

/-- The Virasoro Lie conformal bracket `virasoroBracket R` as an element of
`sesquiSkewBilinearSubmodule R R[X] R[X]`. -/
noncomputable def virasoroSesquiSkew (R : Type*) [CommRing R] :
    sesquiSkewBilinearSubmodule R R[X] R[X] :=
  ⟨virasoroBracket R, (mem_sesquiSkewBilinearSubmodule R R[X] R[X]).mpr
    ⟨(isLieConformalBracket_virasoroBracket R).sesqui,
      (isConformalSkew_iff _).mp (isLieConformalBracket_virasoroBracket R).skew⟩⟩

/-- The Virasoro conformal `2`-cochain `π_Vir ∈ Cochain R R[X] R[X] 2`. -/
noncomputable def virasoroCochainTwo (R : Type*) [CommRing R] : Cochain R R[X] R[X] 2 :=
  (cochainTwoEquiv R R[X] R[X]).symm (virasoroSesquiSkew R)

/-- Over any commutative ring `R`, the Virasoro `2`-cochain satisfies `π_Vir ⋄ π_Vir = 0` and
`[π_Vir, π_Vir]_NR = 0` (and likewise in `CochainTotal R R[X]`). -/
theorem virasoro_nrBracket_self_eq_zero (R : Type*) [CommRing R] :
    nrComp (virasoroCochainTwo R) (virasoroCochainTwo R) = 0 ∧
      nrBracket (virasoroCochainTwo R) (virasoroCochainTwo R) = 0 ∧
      nrBracketTotal R R[X]
        (cochainTotalOf R R[X] (by omega : 1 ≤ 2) (virasoroCochainTwo R))
        (cochainTotalOf R R[X] (by omega : 1 ≤ 2) (virasoroCochainTwo R)) = 0 := by
  have hc : nrComp (virasoroCochainTwo R) (virasoroCochainTwo R) = 0 :=
    (nrComp_cochainTwoEquiv_self_eq_zero_iff (virasoroSesquiSkew R)).mpr
      (isLieConformalBracket_virasoroBracket R)
  have hb : nrBracket (virasoroCochainTwo R) (virasoroCochainTwo R) = 0 := by
    rw [nrBracket_two_self, hc, smul_zero]
  refine ⟨hc, hb, ?_⟩
  rw [nrBracketTotal_of_of, hb, map_zero]

/-- Nontriviality of `virasoroCochainTwo R` over any nontrivial commutative ring `R`. -/
theorem virasoroCochainTwo_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    virasoroCochainTwo R ≠ 0 := by
  intro h
  have h1 := congrArg (fun f ↦ (cochainTwoEquiv R R[X] R[X] f).1 1 1) h
  rw [virasoroCochainTwo, LinearEquiv.apply_symm_apply] at h1
  have h2 : virasoroBracket R 1 1 = 0 := by simpa [virasoroSesquiSkew] using h1
  exact virasoroBracket_one_one_ne_zero R h2

/-- The cubic bracket `cubicTestBracket R` as an element of
`sesquiSkewBilinearSubmodule R R[X] R[X]`. -/
noncomputable def cubicTestSesquiSkew (R : Type*) [CommRing R] :
    sesquiSkewBilinearSubmodule R R[X] R[X] :=
  ⟨cubicTestBracket R, (mem_sesquiSkewBilinearSubmodule R R[X] R[X]).mpr
    ⟨isConformalSesquilinear_cubicTestBracket R,
      (isConformalSkew_iff _).mp (isConformalSkew_cubicTestBracket R)⟩⟩

/-- The conformal `2`-cochain `π_cubic ∈ Cochain R R[X] R[X] 2` associated to
`cubicTestBracket R`. -/
noncomputable def cubicTestCochainTwo (R : Type*) [CommRing R] : Cochain R R[X] R[X] 2 :=
  (cochainTwoEquiv R R[X] R[X]).symm (cubicTestSesquiSkew R)

private lemma poly_tensor_two_smul_eq_zero_iff (x : MvPolynomial (Fin 2) ℤ ⊗[ℤ] ℤ[X]) :
    (2 : ℤ) • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    let e := ((TensorProduct.comm ℤ (MvPolynomial (Fin 2) ℤ) ℤ[X]).trans
      ((MvPolynomial.scalarRTensorAlgEquiv
        (R := ℤ) (N := ℤ[X]) (σ := Fin 2)).toLinearEquiv.restrictScalars ℤ))
    apply e.injective
    ext m k
    have hmk : (2 : ℤ) * ((e x).coeff m).coeff k = 0 := by
      have h' := congrArg (fun z ↦ ((e z).coeff m).coeff k) h
      simpa [map_smul, MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_smul_apply, two_smul,
        two_mul] using h'
    have hz := eq_zero_of_ne_zero_of_mul_left_eq_zero (by decide : (2 : ℤ) ≠ 0) hmk
    simpa [map_zero] using hz
  · intro h; rw [h, smul_zero]

/-- Separating negative witness: `nrComp (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0`,
and hence `nrBracket (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0` and
`nrBracketTotal ≠ 0`. -/
theorem cubicTestBracket_nrComp_self_ne_zero :
    nrComp (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0 ∧
      nrBracket (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0 ∧
      nrBracketTotal ℤ ℤ[X]
        (cochainTotalOf ℤ ℤ[X] (by omega : 1 ≤ 2) (cubicTestCochainTwo ℤ))
        (cochainTotalOf ℤ ℤ[X] (by omega : 1 ≤ 2) (cubicTestCochainTwo ℤ)) ≠ 0 := by
  have hc : nrComp (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0 := by
    intro h
    exact not_isLieConformalBracket_cubicTestBracket
      ((nrComp_cochainTwoEquiv_self_eq_zero_iff (cubicTestSesquiSkew ℤ)).mp h)
  have hb : nrBracket (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) ≠ 0 := by
    intro h
    rw [nrBracket_two_self] at h
    apply hc
    ext x
    have hx : (2 : ℤ) • nrComp (cubicTestCochainTwo ℤ) (cubicTestCochainTwo ℤ) x = 0 :=
      congrArg (fun f : Cochain ℤ ℤ[X] ℤ[X] 3 ↦ f x) h
    exact (poly_tensor_two_smul_eq_zero_iff _).mp hx
  refine ⟨hc, hb, fun ht ↦ ?_⟩
  rw [nrBracketTotal_of_of, ← map_zero (cochainTotalOf ℤ ℤ[X] (by omega : 1 ≤ 3))] at ht
  exact hb ((cochainTotalOf_injective ℤ ℤ[X] (by omega : 1 ≤ 3)) ht)

end Witnesses

end LieConformal
