module

public import PaperLib.RepresentationTheory.Character.CharacterVariety.Sl2TraceRing
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# $\mathrm{SL}_2$ Trace Rings of Free Groups $F_1, F_2, F_3$

Determines the universal $\mathrm{SL}_2$ trace algebra `TraceRing (FreeGroup (Fin m)) A` for
$m = 1, 2, 3$ over an arbitrary commutative ring $A$ (including $\mathbb{Z}$, without assuming $2$
is invertible), using Mathlib's `QuadraticAlgebra` to build universal representations. All results
are proved unconditionally under standard Lean axioms.

- $m = 1$: `traceRingFreeOneAlgEquiv A : Polynomial A ≃ₐ[A] TraceRing (FreeGroup (Fin 1)) A`.
- $m = 2$: `frickeAlgEquiv A : MvPolynomial (Fin 3) A ≃ₐ[A] TraceRing (FreeGroup (Fin 2)) A`.
- $m = 3$: `f3CoordRingAlgEquiv A : f3CoordRing A ≃ₐ[A] TraceRing (FreeGroup (Fin 3)) A` and
  `traceRingFreeThreeEquivQuadQuot A : TraceRing (FreeGroup (Fin 3)) A ≃ₐ[A] f3QuadQuot A`.

## Main definitions

- `PaperLib.CharacterVariety.sl2Companion`, `PaperLib.CharacterVariety.f1Rep`,
  `PaperLib.CharacterVariety.traceRingFreeOneAlgEquiv`.
- `PaperLib.CharacterVariety.frickeCoords`, `PaperLib.CharacterVariety.frickePolyHom`,
  `PaperLib.CharacterVariety.frickeRetract`, `PaperLib.CharacterVariety.frickeAlgEquiv`.
- `PaperLib.CharacterVariety.f3VarTrace`, `PaperLib.CharacterVariety.f3SumRel`,
  `PaperLib.CharacterVariety.f3ProdRel`, `PaperLib.CharacterVariety.f3RelIdeal`,
  `PaperLib.CharacterVariety.f3CoordRing`, `PaperLib.CharacterVariety.f3QuadSumCoeff`,
  `PaperLib.CharacterVariety.f3QuadProdCoeff`, `PaperLib.CharacterVariety.f3QuadraticPoly`,
  `PaperLib.CharacterVariety.f3QuadQuot`, `PaperLib.CharacterVariety.f3CoordRingToTraceRing`,
  `PaperLib.CharacterVariety.f3VarToQuadPoly`,
  `PaperLib.CharacterVariety.f3CoordRingEquivQuadQuot`,
  `PaperLib.CharacterVariety.f3CoordRingAlgEquiv`,
  `PaperLib.CharacterVariety.traceRingFreeThreeEquivQuadQuot`.

## Main results

- `PaperLib.CharacterVariety.frickeRetract_frickePolyHom`,
  `PaperLib.CharacterVariety.frickePolyHom_injective`,
  `PaperLib.CharacterVariety.frickePolyHom_surjective`.
- `PaperLib.CharacterVariety.f3QuadraticPoly_monic`,
  `PaperLib.CharacterVariety.aeval_f3SumRel_eq_zero`,
  `PaperLib.CharacterVariety.aeval_f3ProdRel_eq_zero`,
  `PaperLib.CharacterVariety.f3CoordRingToTraceRing_surjective`,
  `PaperLib.CharacterVariety.f3CoordRingToTraceRing_injective`.

## References

- R. D. Horowitz, *Characters of free groups represented in the two-dimensional special linear
  group*, Comm. Pure Appl. Math. **25** (1972), 635–649. DOI: `10.1002/cpa.3160250602`.
- W. Magnus, *Rings of Fricke characters and automorphism groups of free groups*, Math. Z.
  **170** (1980), 91–103. DOI: `10.1007/bf01214715`.
- M. Culler and P. B. Shalen, *Varieties of Group Representations and Splittings of 3-Manifolds*,
  Ann. of Math. (2) **117** (1983), 109–146. DOI: `10.2307/2006973`.
- F. González-Acuña and J. M. Montesinos-Amilibia, *On the character variety of group
  representations in $\mathrm{SL}(2, \mathbb{C})$ and $\mathrm{PSL}(2, \mathbb{C})$*, Math. Z.
  **214** (1993), 627–652. DOI: `10.1007/bf02572429`.
- W. M. Goldman, *Trace coordinates on Fricke spaces of some simple hyperbolic surfaces*, in
  *Handbook of Teichmüller Theory, Vol. II*, IRMA Lect. Math. Theor. Phys. **13** (2009),
  611–684. DOI: `10.4171/055-1/16`.
-/

public section

namespace PaperLib.CharacterVariety

open Matrix
open scoped QuadraticAlgebra

private lemma closure_range_freeGroup_of (m : ℕ) :
    Subgroup.closure (Set.range (FreeGroup.of : Fin m → FreeGroup (Fin m))) = ⊤ := by
  rw [eq_top_iff]; rintro w -
  induction w using FreeGroup.induction_on with
  | one => exact one_mem _
  | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
  | inv_of i => exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)
  | mul _ _ hu hv => exact mul_mem hu hv

private def sl2Of {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d), by
    simpa [Matrix.det_fin_two] using h⟩

private lemma sl2Trace_sl2Of {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    sl2Trace (sl2Of a b c d h) = a + d := by
  rw [sl2Trace_def]; simp [sl2Of, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
private lemma sl2Trace_sl2Of_mul {R : Type*} [CommRing R]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) (h₁ : a₁ * d₁ - b₁ * c₁ = 1)
    (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    sl2Trace (sl2Of a₁ b₁ c₁ d₁ h₁ * sl2Of a₂ b₂ c₂ d₂ h₂) =
      a₁ * a₂ + b₁ * c₂ + c₁ * b₂ + d₁ * d₂ := by
  rw [sl2Trace_def, SpecialLinearGroup.coe_mul]
  simp [sl2Of, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
private lemma sl2Trace_sl2Of_mul_three {R : Type*} [CommRing R]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : R)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1)
    (h₃ : a₃ * d₃ - b₃ * c₃ = 1) :
    sl2Trace (sl2Of a₁ b₁ c₁ d₁ h₁ * sl2Of a₂ b₂ c₂ d₂ h₂ *
        sl2Of a₃ b₃ c₃ d₃ h₃) =
      (a₁ * a₂ + b₁ * c₂) * a₃ + (a₁ * b₂ + b₁ * d₂) * c₃ +
        (c₁ * a₂ + d₁ * c₂) * b₃ + (c₁ * b₂ + d₁ * d₂) * d₃ := by
  rw [sl2Trace_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  simp [sl2Of, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-! ### 1. Free Group $F_1$: $R_A(F_1) \simeq_A A[T]$ -/

section FreeGroupOne

private noncomputable def f1PolyToTraceRing (A : Type*) [CommRing A] :
    Polynomial A →ₐ[A] TraceRing (FreeGroup (Fin 1)) A :=
  Polynomial.aeval (trGen (FreeGroup.of 0))
private noncomputable def f1TraceRingToPoly (A : Type*) [CommRing A] :
    TraceRing (FreeGroup (Fin 1)) A →ₐ[A] Polynomial A :=
  evalRepAlg (A := A)
    (FreeGroup.lift fun _ ↦ sl2Of (0 : Polynomial A) (-1) 1 Polynomial.X (by ring))

variable {A : Type*} [CommRing A]

/-- The companion matrix $\begin{pmatrix} 0 & -1 \\ 1 & x \end{pmatrix} \in \mathrm{SL}_2(A)$
with trace $x$. -/
def sl2Companion (x : A) : SpecialLinearGroup (Fin 2) A := sl2Of 0 (-1) 1 x (by ring)

/-- The underlying $2 \times 2$ matrix of `sl2Companion x` is
$\begin{pmatrix} 0 & -1 \\ 1 & x \end{pmatrix}$. -/
lemma sl2Companion_eq (x : A) :
    ((sl2Companion x : SpecialLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![0, -1; 1, x] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The trace of `sl2Companion x` is $x$. -/
@[simp, grind =] lemma sl2Trace_sl2Companion (x : A) : sl2Trace (sl2Companion x) = x := by
  rw [sl2Companion, sl2Trace_sl2Of]; ring

/-- The representation $\rho_x : F_1 \to \mathrm{SL}_2(A)$ sending the generator $a_1$ to
`sl2Companion x`. -/
def f1Rep (x : A) : FreeGroup (Fin 1) →* SpecialLinearGroup (Fin 2) A :=
  FreeGroup.lift fun _ ↦ sl2Companion x

/-- On any free generator `FreeGroup.of i`, `f1Rep x` equals `sl2Companion x`. -/
@[simp, grind =] lemma f1Rep_apply_of (x : A) (i : Fin 1) :
    f1Rep x (FreeGroup.of i) = sl2Companion x := by
  simp [f1Rep]

/-- Under `f1Rep x`, the generator $a_1$ of $F_1$ has trace $x$. -/
@[grind =] lemma sl2Trace_f1Rep_of (x : A) (i : Fin 1) :
    sl2Trace (f1Rep x (FreeGroup.of i)) = x := by simp [f1Rep]

private lemma trGen_pow_mem_aeval_range {π : Type*} [Group π] (a : π) :
    ∀ n : ℕ, (trGen (a ^ n) : TraceRing π A) ∈
      (Polynomial.aeval (R := A) (trGen a : TraceRing π A)).range := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact ⟨2, by simp [map_ofNat]⟩
    · exact ⟨Polynomial.X, by simp⟩
    · have hmul := trGen_mul (A := A) (a ^ (n + 1)) a
      rw [show a ^ (n + 1) * a = a ^ (n + 2) by group,
        show a ^ (n + 1) * a⁻¹ = a ^ n by group] at hmul
      rw [show (trGen (a ^ (n + 2)) : TraceRing π A) =
          trGen (a ^ (n + 1)) * trGen a - trGen (a ^ n) by linear_combination -hmul]
      exact sub_mem (mul_mem (ih (n + 1) (by omega)) ⟨Polynomial.X, by simp⟩) (ih n (by omega))
private lemma exists_zpow_freeGroup_fin_one (w : FreeGroup (Fin 1)) :
    ∃ z : ℤ, w = (FreeGroup.of 0) ^ z := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of i => fin_cases i; exact ⟨1, by simp⟩
  | inv_of i => fin_cases i; exact ⟨-1, by simp⟩
  | mul _ _ hu hv =>
    rcases hu with ⟨z₁, rfl⟩; rcases hv with ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, (zpow_add (FreeGroup.of 0) z₁ z₂).symm⟩
private lemma f1TraceRingToPoly_comp_toFun :
    (f1TraceRingToPoly A).comp (f1PolyToTraceRing A) = AlgHom.id A (Polynomial A) := by
  ext; simp [f1PolyToTraceRing, f1TraceRingToPoly, sl2Trace_sl2Of]
private lemma f1PolyToTraceRing_surjective : Function.Surjective (f1PolyToTraceRing A) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]; rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X _ w hp =>
    rw [map_mul]; refine mul_mem hp ?_; change trGen w ∈ (f1PolyToTraceRing A).range
    rcases exists_zpow_freeGroup_fin_one w with ⟨z, rfl⟩
    rcases z with n | n
    · simpa [f1PolyToTraceRing] using trGen_pow_mem_aeval_range (A := A) (FreeGroup.of 0) n
    · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, zpow_neg, trGen_inv, zpow_natCast]
      exact trGen_pow_mem_aeval_range (A := A) (FreeGroup.of 0) (n + 1)
private lemma f1PolyToTraceRing_comp_invFun :
    (f1PolyToTraceRing A).comp (f1TraceRingToPoly A) =
      AlgHom.id A (TraceRing (FreeGroup (Fin 1)) A) := by
  apply AlgHom.ext; intro x; obtain ⟨p, rfl⟩ := f1PolyToTraceRing_surjective (A := A) x
  simpa using congrArg (f1PolyToTraceRing A)
    (AlgHom.congr_fun (f1TraceRingToPoly_comp_toFun (A := A)) p)

variable (A) in
/-- Canonical $A$-algebra isomorphism $A[T] \simeq_A R_A(F_1)$ sending $T \mapsto \mathrm{tr}_{a_1}$
and realizing $\mathrm{tr}_{a_1} : X(F_1) \simeq \mathbb{A}^1$ over any commutative ring $A$. -/
noncomputable def traceRingFreeOneAlgEquiv :
    Polynomial A ≃ₐ[A] TraceRing (FreeGroup (Fin 1)) A :=
  AlgEquiv.ofAlgHom (f1PolyToTraceRing A) (f1TraceRingToPoly A)
    f1PolyToTraceRing_comp_invFun f1TraceRingToPoly_comp_toFun

variable (A) in
/-- Applying `traceRingFreeOneAlgEquiv A` to `Polynomial.X` yields $\mathrm{tr}_{a_1}$. -/
@[simp, grind =] lemma traceRingFreeOneAlgEquiv_X :
    traceRingFreeOneAlgEquiv A Polynomial.X = trGen (FreeGroup.of 0) := by
  change f1PolyToTraceRing A Polynomial.X = _; simp [f1PolyToTraceRing]

variable (A) in
/-- Evaluating `(traceRingFreeOneAlgEquiv A).symm` on $\mathrm{tr}_w$ equals the matrix trace of
the companion representation `f1Rep Polynomial.X` at $w$. -/
lemma traceRingFreeOneAlgEquiv_symm_trGen (w : FreeGroup (Fin 1)) :
    (traceRingFreeOneAlgEquiv A).symm (trGen w) = sl2Trace (f1Rep Polynomial.X w) := by
  change f1TraceRingToPoly A (trGen w) = _
  simp [f1TraceRingToPoly, f1Rep, sl2Companion]

variable (A) in
/-- Applying `(traceRingFreeOneAlgEquiv A).symm` to $\mathrm{tr}_{a_1}$ yields `Polynomial.X`. -/
@[simp, grind =] lemma traceRingFreeOneAlgEquiv_symm_trGen_of_zero :
    (traceRingFreeOneAlgEquiv A).symm (trGen (FreeGroup.of 0)) = Polynomial.X := by
  rw [traceRingFreeOneAlgEquiv_symm_trGen, sl2Trace_f1Rep_of]

variable (A) in
/-- Evaluating `traceRingFreeOneAlgEquiv A` on $p \in A[T]$ evaluates $p$ at
$\mathrm{tr}_{a_1}$ via `Polynomial.eval₂`. -/
lemma traceRingFreeOneAlgEquiv_apply (p : Polynomial A) :
    traceRingFreeOneAlgEquiv A p =
      Polynomial.eval₂ (algebraMap A (TraceRing (FreeGroup (Fin 1)) A))
        (trGen (FreeGroup.of 0)) p := by rfl

end FreeGroupOne

/-! ### 2. Free Group $F_2$: Fricke's Isomorphism $R_A(F_2) \simeq_A A[X_0, X_1, X_2]$ -/

section FreeGroupTwo

private abbrev FrickeQuad (A : Type*) [CommRing A] : Type _ :=
  QuadraticAlgebra (MvPolynomial (Fin 3) A) (-1) (-MvPolynomial.X 2)

variable (A : Type*) [CommRing A]

/-- The three Fricke trace coordinates
$(\mathrm{tr}_{a_1}, \mathrm{tr}_{a_2}, \mathrm{tr}_{a_1 a_2})$ in $R_A(F_2)$. -/
@[expose] noncomputable def frickeCoords : Fin 3 → TraceRing (FreeGroup (Fin 2)) A :=
  ![trGen (FreeGroup.of 0), trGen (FreeGroup.of 1), trGen (FreeGroup.of 0 * FreeGroup.of 1)]

/-- The canonical $A$-algebra homomorphism $A[X_0, X_1, X_2] \to R_A(F_2)$ sending
$(X_0, X_1, X_2) \mapsto (\mathrm{tr}_{a_1}, \mathrm{tr}_{a_2}, \mathrm{tr}_{a_1 a_2})$. -/
@[expose] noncomputable def frickePolyHom :
    MvPolynomial (Fin 3) A →ₐ[A] TraceRing (FreeGroup (Fin 2)) A :=
  MvPolynomial.aeval (frickeCoords A)

/-- Evaluating `frickePolyHom A` on $X_i$ gives `frickeCoords A i`. -/
@[simp, grind =] lemma frickePolyHom_X (i : Fin 3) :
    frickePolyHom A (MvPolynomial.X i) = frickeCoords A i :=
  MvPolynomial.aeval_X (frickeCoords A) i

private noncomputable def frickeUnivRep :
    FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) (FrickeQuad A) :=
  let m₁ : SpecialLinearGroup (Fin 2) (FrickeQuad A) :=
    sl2Of (QuadraticAlgebra.C (MvPolynomial.X 0)) 1 (-1) 0 (by ring)
  let m₂ : SpecialLinearGroup (Fin 2) (FrickeQuad A) :=
    sl2Of 0 QuadraticAlgebra.omega
      (QuadraticAlgebra.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) A) +
        QuadraticAlgebra.omega)
      (QuadraticAlgebra.C (MvPolynomial.X 1)) (by
        have hω : (QuadraticAlgebra.omega : FrickeQuad A) ^ 2 =
            -1 - QuadraticAlgebra.C (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) A) *
              QuadraticAlgebra.omega := by
          rw [QuadraticAlgebra.omega_pow_two_eq_add]; simp [Algebra.smul_def, sub_eq_add_neg]
        rw [zero_mul, zero_sub]; linear_combination -hω)
  FreeGroup.lift ![m₁, m₂]
private lemma frickeUnivRep_eval_frickePolyHom (p : MvPolynomial (Fin 3) A) :
    evalRepAlg (A := A) (frickeUnivRep A) (frickePolyHom A p) = QuadraticAlgebra.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => apply QuadraticAlgebra.ext <;> simp [frickePolyHom, MvPolynomial.C_eq_smul_one]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, frickePolyHom_X]
    have hi : evalRepAlg (A := A) (frickeUnivRep A) (frickeCoords A i) =
        QuadraticAlgebra.C (MvPolynomial.X i) := by
      fin_cases i <;> apply QuadraticAlgebra.ext <;>
        simp [frickeCoords, frickeUnivRep, sl2Trace_sl2Of, sl2Trace_sl2Of_mul,
          QuadraticAlgebra.omega]
    rw [hi, ← QuadraticAlgebra.C_mul]

/-- Explicit retraction `TraceRing (FreeGroup (Fin 2)) A → MvPolynomial (Fin 3) A` providing a
left inverse to `frickePolyHom A` over any commutative ring $A$. -/
noncomputable def frickeRetract (x : TraceRing (FreeGroup (Fin 2)) A) : MvPolynomial (Fin 3) A :=
  (evalRepAlg (A := A) (frickeUnivRep A) x).re

/-- `frickeRetract A` is a left inverse to `frickePolyHom A` over every commutative ring $A$. -/
@[simp, grind =] theorem frickeRetract_frickePolyHom (p : MvPolynomial (Fin 3) A) :
    frickeRetract A (frickePolyHom A p) = p := by
  simp [frickeRetract, frickeUnivRep_eval_frickePolyHom]

/-- `frickePolyHom A` is injective for every commutative ring $A$. -/
theorem frickePolyHom_injective : Function.Injective (frickePolyHom A) :=
  Function.LeftInverse.injective (frickeRetract_frickePolyHom A)

/-- `frickePolyHom A` is surjective over every commutative ring $A$ (including $\mathbb{Z}$,
without requiring $2$ to be invertible). -/
theorem frickePolyHom_surjective : Function.Surjective (frickePolyHom A) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  have htop := adjoin_strictOrderedGenerators_eq_top (A := A)
    (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) (closure_range_freeGroup_of 2)
  rw [← htop]; refine Algebra.adjoin_le ?_
  intro x hx
  rcases (mem_strictOrderedGenerators_iff A FreeGroup.of x).mp hx with ⟨l, hpw, hne, rfl⟩
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _⟩⟩⟩
  · exact absurd rfl hne
  · fin_cases i <;> [exact ⟨MvPolynomial.X 0, by simp [frickeCoords]⟩;
      exact ⟨MvPolynomial.X 1, by simp [frickeCoords]⟩]
  · have hij : i < j := (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0 hj1; exact ⟨MvPolynomial.X 2, by simp [frickeCoords]⟩
  · have hij : i < j := (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
    have hjk : j < k :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 k List.mem_cons_self
    omega

/-- Fricke's isomorphism over an arbitrary commutative ring $A$ (including $\mathbb{Z}$):
$(\mathrm{tr}_{a_1}, \mathrm{tr}_{a_2}, \mathrm{tr}_{a_1 a_2})$ defines an $A$-algebra isomorphism
$A[X_0, X_1, X_2] \simeq_A R_A(F_2)$. -/
noncomputable def frickeAlgEquiv :
    MvPolynomial (Fin 3) A ≃ₐ[A] TraceRing (FreeGroup (Fin 2)) A :=
  AlgEquiv.ofBijective (frickePolyHom A) ⟨frickePolyHom_injective A, frickePolyHom_surjective A⟩

/-- Applying `frickeAlgEquiv A` to $p \in A[X_0, X_1, X_2]$ agrees with `frickePolyHom A p`. -/
lemma frickeAlgEquiv_apply (p : MvPolynomial (Fin 3) A) :
    frickeAlgEquiv A p = frickePolyHom A p := by rfl

/-- Applying `frickeAlgEquiv A` to $X_i$ yields `frickeCoords A i`. -/
@[simp, grind =] lemma frickeAlgEquiv_X (i : Fin 3) :
    frickeAlgEquiv A (MvPolynomial.X i) = frickeCoords A i := by
  change frickePolyHom A (MvPolynomial.X i) = frickeCoords A i; simp

/-- Applying `(frickeAlgEquiv A).symm` to `frickeCoords A i` yields $X_i$. -/
@[simp, grind =] lemma frickeAlgEquiv_symm_frickeCoords (i : Fin 3) :
    (frickeAlgEquiv A).symm (frickeCoords A i) = MvPolynomial.X i := by
  rw [← frickeAlgEquiv_X A i, AlgEquiv.symm_apply_apply]

/-- `frickeRetract A` agrees with the inverse `(frickeAlgEquiv A).symm` of Fricke's
isomorphism. -/
lemma frickeRetract_eq (x : TraceRing (FreeGroup (Fin 2)) A) :
    frickeRetract A x = (frickeAlgEquiv A).symm x := by
  obtain ⟨p, rfl⟩ := frickePolyHom_surjective A x
  change frickeRetract A (frickePolyHom A p) = (frickeAlgEquiv A).symm (frickeAlgEquiv A p)
  rw [frickeRetract_frickePolyHom, AlgEquiv.symm_apply_apply]

end FreeGroupTwo

/-! ### 3. Free Group $F_3$: 8-Variable Fricke–Vogt Presentation and Degree-$2$ Structure -/

section FreeGroupThree

section F3Core

variable (A : Type*) [CommRing A]

/-- The $8$ trace generators
$(\mathrm{tr}_{a_1}, \mathrm{tr}_{a_2}, \mathrm{tr}_{a_3}, \mathrm{tr}_{a_1 a_2},
\mathrm{tr}_{a_2 a_3}, \mathrm{tr}_{a_1 a_3}, \mathrm{tr}_{a_1 a_2 a_3},
\mathrm{tr}_{a_1 a_3 a_2})$ of $R_A(F_3)$. -/
@[expose] noncomputable def f3VarTrace : Fin 8 → TraceRing (FreeGroup (Fin 3)) A :=
  ![trGen (FreeGroup.of 0), trGen (FreeGroup.of 1), trGen (FreeGroup.of 2),
    trGen (FreeGroup.of 0 * FreeGroup.of 1), trGen (FreeGroup.of 1 * FreeGroup.of 2),
    trGen (FreeGroup.of 0 * FreeGroup.of 2),
    trGen (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2),
    trGen (FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 1)]

/-- The sum relation polynomial in $A[X_0, \dots, X_7]$ for $X(F_3)$. -/
@[expose] noncomputable def f3SumRel : MvPolynomial (Fin 8) A :=
  MvPolynomial.X 6 + MvPolynomial.X 7 -
    (MvPolynomial.X 3 * MvPolynomial.X 2 + MvPolynomial.X 5 * MvPolynomial.X 1 +
      MvPolynomial.X 4 * MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)

/-- The product relation polynomial in $A[X_0, \dots, X_7]$ for $X(F_3)$. -/
@[expose] noncomputable def f3ProdRel : MvPolynomial (Fin 8) A :=
  MvPolynomial.X 6 * MvPolynomial.X 7 -
    ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) +
      (MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2) -
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5) +
      MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 - 4)

/-- The ideal of $A[X_0, \dots, X_7]$ generated by `f3SumRel A` and `f3ProdRel A`. -/
@[expose] noncomputable def f3RelIdeal : Ideal (MvPolynomial (Fin 8) A) :=
  Ideal.span {f3SumRel A, f3ProdRel A}

/-- The $8$-variable quotient presentation ring
$A[X_0, \dots, X_7] / (f_{\mathrm{sum}}, f_{\mathrm{prod}})$ of $X(F_3)$. -/
abbrev f3CoordRing : Type _ := MvPolynomial (Fin 8) A ⧸ f3RelIdeal A

/-- The sum coefficient $S \in A[X_0, \dots, X_5]$ for the monic quadratic equation of
$\mathrm{tr}_{a_1 a_2 a_3}$ and $\mathrm{tr}_{a_1 a_3 a_2}$ over $\mathbb{A}^6$. -/
@[expose] noncomputable def f3QuadSumCoeff : MvPolynomial (Fin 6) A :=
  MvPolynomial.X 3 * MvPolynomial.X 2 + MvPolynomial.X 5 * MvPolynomial.X 1 +
    MvPolynomial.X 4 * MvPolynomial.X 0 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- The product coefficient $P \in A[X_0, \dots, X_5]$ for the monic quadratic equation of
$\mathrm{tr}_{a_1 a_2 a_3}$ and $\mathrm{tr}_{a_1 a_3 a_2}$ over $\mathbb{A}^6$. -/
@[expose] noncomputable def f3QuadProdCoeff : MvPolynomial (Fin 6) A :=
  (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) +
    (MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2) -
    (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5) +
    MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 - 4

/-- The monic degree-$2$ polynomial $T^2 - S T + P \in A[X_0, \dots, X_5][T]$ exhibiting
$X(F_3)$ as finite of degree $2$ over $\mathbb{A}^6$. -/
@[expose] noncomputable def f3QuadraticPoly : Polynomial (MvPolynomial (Fin 6) A) :=
  Polynomial.X ^ 2 - Polynomial.C (f3QuadSumCoeff A) * Polynomial.X +
    Polynomial.C (f3QuadProdCoeff A)

/-- `f3QuadraticPoly A` is monic of degree $2$ (coefficient $1$ in degree $2$, $0$ above $2$). -/
@[simp] theorem f3QuadraticPoly_coeff_two : (f3QuadraticPoly A).coeff 2 = 1 := by
  simp [f3QuadraticPoly]

/-- All coefficients of `f3QuadraticPoly A` above degree $2$ vanish. -/
theorem f3QuadraticPoly_coeff_eq_zero_of_gt_two {n : ℕ} (hn : 2 < n) :
    (f3QuadraticPoly A).coeff n = 0 := by
  have hn2 : n ≠ 2 := by omega
  have hn1 : 1 ≠ n := by omega
  have hn0 : n ≠ 0 := by omega
  simp [f3QuadraticPoly, Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, hn2, hn1, hn0]

/-- `f3QuadraticPoly A` is a monic polynomial over $A[X_0, \dots, X_5]$. -/
theorem f3QuadraticPoly_monic : (f3QuadraticPoly A).Monic := by
  rw [f3QuadraticPoly, show Polynomial.X ^ 2 - Polynomial.C (f3QuadSumCoeff A) * Polynomial.X +
      Polynomial.C (f3QuadProdCoeff A) = Polynomial.X ^ 2 +
        (Polynomial.C (-f3QuadSumCoeff A) * Polynomial.X + Polynomial.C (f3QuadProdCoeff A)) by
      simp [sub_eq_add_neg]; ring]
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
    (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
    (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))

/-- The monic degree-$2$ quadratic quotient ring $A[X_0, \dots, X_5][T] / (T^2 - S T + P)$. -/
abbrev f3QuadQuot : Type _ :=
  Polynomial (MvPolynomial (Fin 6) A) ⧸ Ideal.span {f3QuadraticPoly A}

/-- Evaluating `f3SumRel A` at `f3VarTrace A` vanishes in $R_A(F_3)$. -/
@[simp] theorem aeval_f3SumRel_eq_zero : MvPolynomial.aeval (f3VarTrace A) (f3SumRel A) = 0 := by
  simp only [f3SumRel, map_sub, map_add, map_mul, MvPolynomial.aeval_X, f3VarTrace, Matrix.cons_val]
  linear_combination trGen_three_sum (A := A)
    (FreeGroup.of 0 : FreeGroup (Fin 3)) (FreeGroup.of 1) (FreeGroup.of 2)

/-- Evaluating `f3ProdRel A` at `f3VarTrace A` vanishes in $R_A(F_3)$. -/
@[simp] theorem aeval_f3ProdRel_eq_zero : MvPolynomial.aeval (f3VarTrace A) (f3ProdRel A) = 0 := by
  simp only [f3ProdRel, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    f3VarTrace, Matrix.cons_val]
  linear_combination trGen_three_prod (A := A)
    (FreeGroup.of 0 : FreeGroup (Fin 3)) (FreeGroup.of 1) (FreeGroup.of 2)

/-- The canonical $A$-algebra homomorphism
`f3CoordRing A →ₐ[A] TraceRing (FreeGroup (Fin 3)) A`. -/
@[expose] noncomputable def f3CoordRingToTraceRing :
    f3CoordRing A →ₐ[A] TraceRing (FreeGroup (Fin 3)) A :=
  Ideal.Quotient.liftₐ (f3RelIdeal A) (MvPolynomial.aeval (f3VarTrace A)) fun p hp ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hy ↦ by simp [hy]) hp
    rcases hx with rfl | rfl <;> [exact aeval_f3SumRel_eq_zero A; exact aeval_f3ProdRel_eq_zero A]

/-- Evaluating `f3CoordRingToTraceRing A` on a quotient class evaluates at `f3VarTrace A`. -/
@[simp, grind =] lemma f3CoordRingToTraceRing_mk (p : MvPolynomial (Fin 8) A) :
    f3CoordRingToTraceRing A (Ideal.Quotient.mk (f3RelIdeal A) p) =
      MvPolynomial.aeval (f3VarTrace A) p := rfl

/-- `f3CoordRingToTraceRing A` is surjective over every commutative ring $A$
(including $\mathbb{Z}$, without requiring $2$ to be invertible). -/
theorem f3CoordRingToTraceRing_surjective : Function.Surjective (f3CoordRingToTraceRing A) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  have htop := adjoin_strictOrderedGenerators_eq_top (A := A)
    (FreeGroup.of : Fin 3 → FreeGroup (Fin 3)) (closure_range_freeGroup_of 3)
  rw [← htop]; refine Algebra.adjoin_le ?_
  intro x hx
  rcases (mem_strictOrderedGenerators_iff A FreeGroup.of x).mp hx with ⟨l, hpw, hne, rfl⟩
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨m, tail⟩⟩⟩⟩
  · exact absurd rfl hne
  · fin_cases i <;>
      [exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), by simp [f3VarTrace]⟩;
       exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), by simp [f3VarTrace]⟩;
       exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 2), by simp [f3VarTrace]⟩]
  · have hij : i < j := (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 3), by simp [f3VarTrace]⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 5), by simp [f3VarTrace]⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 4), by simp [f3VarTrace]⟩
  · have hij : i < j := (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
    have hjk : j < k :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 k List.mem_cons_self
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    have hk2 : k = 2 := by omega
    subst hi0 hj1 hk2
    exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 6), by simp [f3VarTrace, mul_assoc]⟩
  · have h1 := (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
    have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 k List.mem_cons_self
    have h3 := (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hpw).2).2).1 m List.mem_cons_self
    omega

/-- Variable map $X_0, \dots, X_7 \mapsto C(X_0), \dots, C(X_5), T, C(S) - T$ eliminating
$X_7$. -/
@[expose] noncomputable def f3VarToQuadPoly : Fin 8 → Polynomial (MvPolynomial (Fin 6) A) :=
  ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
    Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3),
    Polynomial.C (MvPolynomial.X 4), Polynomial.C (MvPolynomial.X 5),
    Polynomial.X, Polynomial.C (f3QuadSumCoeff A) - Polynomial.X]

private noncomputable def f3BaseToMvPoly :
    MvPolynomial (Fin 6) A →ₐ[A] MvPolynomial (Fin 8) A :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5]
private noncomputable def f3QuadPolyToMvPoly :
    Polynomial (MvPolynomial (Fin 6) A) →ₐ[A] MvPolynomial (Fin 8) A where
  toRingHom := Polynomial.eval₂RingHom (f3BaseToMvPoly A).toRingHom (MvPolynomial.X 6)
  commutes' r := by
    change Polynomial.eval₂ (f3BaseToMvPoly A).toRingHom (MvPolynomial.X 6)
      (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r; simp [f3BaseToMvPoly]
private lemma f3QuadPolyToMvPoly_C (p : MvPolynomial (Fin 6) A) :
    f3QuadPolyToMvPoly A (Polynomial.C p) = f3BaseToMvPoly A p := Polynomial.eval₂_C _ _
private lemma f3QuadPolyToMvPoly_X : f3QuadPolyToMvPoly A Polynomial.X = MvPolynomial.X 6 :=
  Polynomial.eval₂_X _ _

private lemma f3VarToQuadPoly_comp_f3BaseToMvPoly (p : MvPolynomial (Fin 6) A) :
    MvPolynomial.aeval (f3VarToQuadPoly A) (f3BaseToMvPoly A p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [f3BaseToMvPoly, MvPolynomial.aeval_C]
    change MvPolynomial.aeval (f3VarToQuadPoly A) (algebraMap A (MvPolynomial (Fin 8) A) r) =
      Polynomial.C (algebraMap A (MvPolynomial (Fin 6) A) r)
    rw [AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin 6) A)
      (Polynomial (MvPolynomial (Fin 6) A)) r).symm
  | add _ _ ha hb => simp [ha, hb]
  | mul_X p i hp =>
    simp only [f3BaseToMvPoly, map_mul] at hp ⊢; rw [hp]; fin_cases i <;> simp [f3VarToQuadPoly]

private noncomputable def f3CoordRingToQuadQuotHom : f3CoordRing A →ₐ[A] f3QuadQuot A :=
  Ideal.Quotient.liftₐ (f3RelIdeal A)
    ((Ideal.Quotient.mkₐ A (Ideal.span {f3QuadraticPoly A})).comp
      (MvPolynomial.aeval (f3VarToQuadPoly A))) fun p hp ↦ by
    let φ : MvPolynomial (Fin 8) A →ₐ[A] f3QuadQuot A :=
      (Ideal.Quotient.mkₐ A (Ideal.span {f3QuadraticPoly A})).comp
        (MvPolynomial.aeval (f3VarToQuadPoly A))
    have hle : f3RelIdeal A ≤ RingHom.ker φ.toRingHom := by
      rw [f3RelIdeal, Ideal.span_le]; rintro x (rfl | hx)
      · have h0 : MvPolynomial.aeval (f3VarToQuadPoly A) (f3SumRel A) = 0 := by
          simp only [f3SumRel, f3QuadSumCoeff, map_sub, map_add, map_mul,
            MvPolynomial.aeval_X, f3VarToQuadPoly, Matrix.cons_val]; ring
        change φ (f3SumRel A) = 0; simp [φ, h0]
      · rcases Set.mem_singleton_iff.mp hx with rfl
        have h0 : MvPolynomial.aeval (f3VarToQuadPoly A) (f3ProdRel A) = -f3QuadraticPoly A := by
          simp only [f3ProdRel, f3QuadraticPoly, f3QuadSumCoeff, f3QuadProdCoeff, map_sub,
            map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, f3VarToQuadPoly,
            Matrix.cons_val]; ring
        change φ (f3ProdRel A) = 0
        simp only [φ, AlgHom.comp_apply, h0, map_neg, neg_eq_zero, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hle hp

private noncomputable def f3QuadQuotToCoordRingHom : f3QuadQuot A →ₐ[A] f3CoordRing A :=
  Ideal.Quotient.liftₐ (Ideal.span {f3QuadraticPoly A})
    ((Ideal.Quotient.mkₐ A (f3RelIdeal A)).comp (f3QuadPolyToMvPoly A)) fun p hp ↦ by
    let ψ : Polynomial (MvPolynomial (Fin 6) A) →ₐ[A] f3CoordRing A :=
      (Ideal.Quotient.mkₐ A (f3RelIdeal A)).comp (f3QuadPolyToMvPoly A)
    have hle : Ideal.span {f3QuadraticPoly A} ≤ RingHom.ker ψ.toRingHom := by
      rw [Ideal.span_le]; rintro x hx; rcases Set.mem_singleton_iff.mp hx with rfl
      have hq : f3QuadPolyToMvPoly A (f3QuadraticPoly A) =
          MvPolynomial.X 6 * f3SumRel A - f3ProdRel A := by
        simp only [f3QuadraticPoly, f3QuadSumCoeff, f3QuadProdCoeff, f3SumRel, f3ProdRel,
          map_add, map_sub, map_mul, map_pow, map_ofNat, f3QuadPolyToMvPoly_X,
          f3QuadPolyToMvPoly_C, f3BaseToMvPoly, MvPolynomial.aeval_X, Matrix.cons_val]; ring
      change ψ (f3QuadraticPoly A) = 0
      simp only [ψ, AlgHom.comp_apply, hq, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.subset_span (Or.inr rfl))
    exact hle hp

private lemma f3CoordRingToQuadQuotHom_mk (p : MvPolynomial (Fin 8) A) :
    f3CoordRingToQuadQuotHom A (Ideal.Quotient.mk (f3RelIdeal A) p) =
      Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
        (MvPolynomial.aeval (f3VarToQuadPoly A) p) := rfl
private lemma f3QuadQuotToCoordRingHom_mk (q : Polynomial (MvPolynomial (Fin 6) A)) :
    f3QuadQuotToCoordRingHom A (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) q) =
      Ideal.Quotient.mk (f3RelIdeal A) (f3QuadPolyToMvPoly A q) := rfl

private lemma f3CoordRingToQuadQuot_comp_inv :
    (f3CoordRingToQuadQuotHom A).comp (f3QuadQuotToCoordRingHom A) =
      AlgHom.id A (f3QuadQuot A) := by
  apply AlgHom.ext; intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.comp_apply, AlgHom.id_apply, f3QuadQuotToCoordRingHom_mk,
    f3CoordRingToQuadQuotHom_mk]; congr 1
  induction q using Polynomial.induction_on with
  | C c => rw [f3QuadPolyToMvPoly_C, f3VarToQuadPoly_comp_f3BaseToMvPoly]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | monomial n c _ih =>
    simp only [map_mul, map_pow]
    rw [f3QuadPolyToMvPoly_C, f3VarToQuadPoly_comp_f3BaseToMvPoly, f3QuadPolyToMvPoly_X,
      MvPolynomial.aeval_X]; simp [f3VarToQuadPoly]

private lemma f3QuadQuotToCoordRing_comp_toFun :
    (f3QuadQuotToCoordRingHom A).comp (f3CoordRingToQuadQuotHom A) =
      AlgHom.id A (f3CoordRing A) := by
  apply AlgHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.comp_apply, AlgHom.id_apply, f3CoordRingToQuadQuotHom_mk,
    f3QuadQuotToCoordRingHom_mk]
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.aeval_C]
    change Ideal.Quotient.mk (f3RelIdeal A)
        (f3QuadPolyToMvPoly A (algebraMap A (Polynomial (MvPolynomial (Fin 6) A)) r)) =
      Ideal.Quotient.mk (f3RelIdeal A) (algebraMap A (MvPolynomial (Fin 8) A) r)
    rw [AlgHom.commutes]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul]; rw [hp]; congr 1; rw [MvPolynomial.aeval_X]
    have h7 : ∀ k : Fin 6, Ideal.Quotient.mk (f3RelIdeal A)
        (f3QuadPolyToMvPoly A (f3VarToQuadPoly A k.castSucc.castSucc)) =
        Ideal.Quotient.mk (f3RelIdeal A) (MvPolynomial.X k.castSucc.castSucc) := fun k ↦ by
      fin_cases k <;> simp [f3VarToQuadPoly, f3QuadPolyToMvPoly_C, f3BaseToMvPoly]
    fin_cases i <;>
      [exact h7 0; exact h7 1; exact h7 2; exact h7 3; exact h7 4; exact h7 5;
       simp [f3VarToQuadPoly, f3QuadPolyToMvPoly_X]; skip]
    dsimp
    rw [show f3VarToQuadPoly A 7 = Polynomial.C (f3QuadSumCoeff A) - Polynomial.X by rfl,
      map_sub, f3QuadPolyToMvPoly_C, f3QuadPolyToMvPoly_X, Ideal.Quotient.eq]
    have hrel : (f3BaseToMvPoly A (f3QuadSumCoeff A) - MvPolynomial.X 6) -
        MvPolynomial.X 7 = -f3SumRel A := by
      simp only [f3BaseToMvPoly, f3QuadSumCoeff, f3SumRel, map_sub, map_add, map_mul,
        MvPolynomial.aeval_X, Matrix.cons_val]; ring
    change (f3BaseToMvPoly A (f3QuadSumCoeff A) - MvPolynomial.X 6) - MvPolynomial.X 7 ∈
      f3RelIdeal A
    rw [hrel]; exact neg_mem (Ideal.subset_span (Or.inl rfl))

/-- Canonical $A$-algebra isomorphism between the $8$-variable presentation ring `f3CoordRing A`
and the monic degree-$2$ quadratic extension `f3QuadQuot A` over $\mathbb{A}^6$. -/
noncomputable def f3CoordRingEquivQuadQuot : f3CoordRing A ≃ₐ[A] f3QuadQuot A :=
  AlgEquiv.ofAlgHom (f3CoordRingToQuadQuotHom A) (f3QuadQuotToCoordRingHom A)
    (f3CoordRingToQuadQuot_comp_inv A) (f3QuadQuotToCoordRing_comp_toFun A)

/-- Applying `f3CoordRingEquivQuadQuot A` to the class of $p \in A[X_0, \dots, X_7]$. -/
@[simp, grind =] lemma f3CoordRingEquivQuadQuot_mk (p : MvPolynomial (Fin 8) A) :
    f3CoordRingEquivQuadQuot A (Ideal.Quotient.mk (f3RelIdeal A) p) =
      Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
        (MvPolynomial.aeval (f3VarToQuadPoly A) p) :=
  f3CoordRingToQuadQuotHom_mk A p

private noncomputable def f3Discr : MvPolynomial (Fin 6) A :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 3 ^ 2 -
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 - 4

private lemma f3Discr_mul_eq_zero_iff (p : MvPolynomial (Fin 6) A) :
    f3Discr A * p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  apply (MvPolynomial.finSuccEquiv A 5).injective; rw [map_zero]
  have h1 : (1 : Fin 6) = Fin.succ 0 := rfl; have h3 : (3 : Fin 6) = Fin.succ 2 := rfl
  have hmon : (MvPolynomial.finSuccEquiv A 5 (f3Discr A)).Monic := by
    have heq : MvPolynomial.finSuccEquiv A 5 (f3Discr A) =
        Polynomial.X ^ 2 + (Polynomial.C (-MvPolynomial.X 0 * MvPolynomial.X 2) * Polynomial.X +
          Polynomial.C (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 ^ 2 - 4)) := by
      simp only [f3Discr, h1, h3, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat,
        MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]; ring
    rw [heq]; apply Polynomial.monic_X_pow_add
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
      (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  have hmap := congrArg (MvPolynomial.finSuccEquiv A 5) h
  rw [mul_comm, map_mul, map_zero] at hmap; exact hmon.mul_left_eq_zero_iff.mp hmap

end F3Core

private abbrev F3Quad (A : Type*) [CommRing A] : Type _ :=
  QuadraticAlgebra (MvPolynomial (Fin 6) A) (-f3QuadProdCoeff A) (f3QuadSumCoeff A)
private abbrev F3UnivBase (A : Type*) [CommRing A] : Type _ :=
  QuadraticAlgebra (F3Quad A) (-1) (-QuadraticAlgebra.C (MvPolynomial.X 3))
private noncomputable def f3InlBase {A : Type*} [CommRing A]
    (p : MvPolynomial (Fin 6) A) : F3UnivBase A := QuadraticAlgebra.C (QuadraticAlgebra.C p)
private noncomputable def f3InlHom (A : Type*) [CommRing A] :
    MvPolynomial (Fin 6) A →+* F3UnivBase A where
  toFun := f3InlBase
  map_one' := by simp [f3InlBase]
  map_mul' _ _ := by simp [f3InlBase]
  map_zero' := by simp [f3InlBase]
  map_add' _ _ := by simp [f3InlBase]
private lemma f3InlHom_apply {A : Type*} [CommRing A] (p : MvPolynomial (Fin 6) A) :
    f3InlHom A p = f3InlBase p := rfl
private noncomputable def f3DiscrBase (A : Type*) [CommRing A] : F3UnivBase A :=
  f3InlBase (f3Discr A)
private abbrev F3UnivRing (A : Type*) [CommRing A] : Type _ :=
  Localization.Away (f3DiscrBase A)

section F3Univ

variable (A : Type*) [CommRing A]

private noncomputable def f3QuadToQuot : F3Quad A →ₐ[A] f3QuadQuot A where
  toFun u := Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
    (Polynomial.C u.re + Polynomial.C u.im * Polynomial.X)
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      ← map_add (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}))]
    congr 1; simp only [map_add]; ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [← map_mul (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})),
      ← sub_eq_zero, ← map_sub (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})),
      Ideal.Quotient.eq_zero_iff_mem]
    have hrel :
        (Polynomial.C (u.re * v.re + -f3QuadProdCoeff A * u.im * v.im) +
          Polynomial.C (u.re * v.im + u.im * v.re + f3QuadSumCoeff A * u.im * v.im) *
            Polynomial.X) -
          (Polynomial.C u.re + Polynomial.C u.im * Polynomial.X) *
            (Polynomial.C v.re + Polynomial.C v.im * Polynomial.X) =
        -(Polynomial.C u.im * Polynomial.C v.im * f3QuadraticPoly A) := by
      simp only [f3QuadraticPoly, map_add, map_mul, map_neg]; ring
    change _ - _ ∈ Ideal.span {f3QuadraticPoly A}; rw [hrel]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  commutes' r := by
    change Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
      (Polynomial.C (MvPolynomial.C r) + Polynomial.C 0 * Polynomial.X) =
      algebraMap A (f3QuadQuot A) r
    simp only [map_zero, zero_mul, add_zero]; rfl

private lemma f3QuadToQuot_surjective : Function.Surjective (f3QuadToQuot A) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]; rintro x -
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction q using Polynomial.induction_on with
  | C c => exact ⟨⟨c, 0⟩, by dsimp [f3QuadToQuot]; simp⟩
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih =>
    rw [show Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
          (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) (Polynomial.C a * Polynomial.X ^ n) *
          Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) Polynomial.X by
      rw [← map_mul]; congr 1; ring]
    exact mul_mem ih ⟨⟨0, 1⟩, by dsimp [f3QuadToQuot]; simp⟩

private noncomputable def f3BaseX (i : Fin 6) : F3UnivBase A := f3InlBase (MvPolynomial.X i)
private noncomputable def f3BaseB : F3UnivBase A := QuadraticAlgebra.omega
private noncomputable def f3BaseT : F3UnivBase A := QuadraticAlgebra.C QuadraticAlgebra.omega
private lemma f3DiscrBase_eq : f3DiscrBase A = f3BaseX A 0 ^ 2 + f3BaseX A 1 ^ 2 +
    f3BaseX A 3 ^ 2 - f3BaseX A 0 * f3BaseX A 1 * f3BaseX A 3 - 4 := by
  simp [f3DiscrBase, f3Discr, f3BaseX, f3InlBase]
private lemma f3BaseB_sq : f3BaseB A ^ 2 + f3BaseX A 3 * f3BaseB A + 1 = 0 := by
  have h : (QuadraticAlgebra.omega : F3UnivBase A) ^ 2 =
      -1 - QuadraticAlgebra.C (QuadraticAlgebra.C (MvPolynomial.X 3)) * QuadraticAlgebra.omega := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]; simp [Algebra.smul_def, sub_eq_add_neg]
  change (QuadraticAlgebra.omega : F3UnivBase A) ^ 2 +
      QuadraticAlgebra.C (QuadraticAlgebra.C (MvPolynomial.X 3)) * QuadraticAlgebra.omega + 1 = 0
  linear_combination h
private lemma f3BaseT_sq :
    f3BaseT A ^ 2 -
        (f3BaseX A 3 * f3BaseX A 2 + f3BaseX A 5 * f3BaseX A 1 + f3BaseX A 4 * f3BaseX A 0 -
          f3BaseX A 0 * f3BaseX A 1 * f3BaseX A 2) * f3BaseT A +
        ((f3BaseX A 0 ^ 2 + f3BaseX A 1 ^ 2 + f3BaseX A 2 ^ 2) +
          (f3BaseX A 3 ^ 2 + f3BaseX A 4 ^ 2 + f3BaseX A 5 ^ 2) -
          (f3BaseX A 0 * f3BaseX A 1 * f3BaseX A 3 + f3BaseX A 1 * f3BaseX A 2 * f3BaseX A 4 +
            f3BaseX A 0 * f3BaseX A 2 * f3BaseX A 5) +
          f3BaseX A 3 * f3BaseX A 4 * f3BaseX A 5 - 4) = 0 := by
  have hω : (QuadraticAlgebra.omega : F3Quad A) ^ 2 =
      -QuadraticAlgebra.C (f3QuadProdCoeff A) +
        QuadraticAlgebra.C (f3QuadSumCoeff A) * QuadraticAlgebra.omega := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]; simp [Algebra.smul_def]
  have hc := congrArg (QuadraticAlgebra.C : F3Quad A → F3UnivBase A) hω
  simp only [QuadraticAlgebra.C_pow, QuadraticAlgebra.C_add, QuadraticAlgebra.C_neg,
    QuadraticAlgebra.C_mul] at hc
  change f3BaseT A ^ 2 =
    -(f3InlBase (f3QuadProdCoeff A)) + f3InlBase (f3QuadSumCoeff A) * f3BaseT A at hc
  have hsum : f3InlBase (f3QuadSumCoeff A) =
      f3BaseX A 3 * f3BaseX A 2 + f3BaseX A 5 * f3BaseX A 1 + f3BaseX A 4 * f3BaseX A 0 -
        f3BaseX A 0 * f3BaseX A 1 * f3BaseX A 2 := by
    have h : f3InlHom A (f3QuadSumCoeff A) = f3InlHom A (MvPolynomial.X 3 * MvPolynomial.X 2 +
        MvPolynomial.X 5 * MvPolynomial.X 1 + MvPolynomial.X 4 * MvPolynomial.X 0 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := rfl
    simp only [map_sub, map_add, map_mul, f3InlHom_apply] at h; exact h
  have hprod : f3InlBase (f3QuadProdCoeff A) =
      (f3BaseX A 0 ^ 2 + f3BaseX A 1 ^ 2 + f3BaseX A 2 ^ 2) +
        (f3BaseX A 3 ^ 2 + f3BaseX A 4 ^ 2 + f3BaseX A 5 ^ 2) -
        (f3BaseX A 0 * f3BaseX A 1 * f3BaseX A 3 + f3BaseX A 1 * f3BaseX A 2 * f3BaseX A 4 +
          f3BaseX A 0 * f3BaseX A 2 * f3BaseX A 5) +
        f3BaseX A 3 * f3BaseX A 4 * f3BaseX A 5 - 4 := by
    have h : f3InlHom A (f3QuadProdCoeff A) = f3InlHom A
        ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) +
          (MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2) -
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
            MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 +
            MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5) +
          MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 - 4) := rfl
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, f3InlHom_apply] at h; exact h
  rw [hsum, hprod] at hc; linear_combination hc

private noncomputable def f3E1 : F3UnivBase A := f3BaseT A + f3BaseB A * f3BaseX A 2
private noncomputable def f3E2 : F3UnivBase A :=
  f3BaseX A 4 - f3BaseX A 1 * f3BaseX A 2 + (f3BaseX A 3 + f3BaseB A) * f3BaseX A 5
private noncomputable def f3PNum : F3UnivBase A :=
  (f3BaseX A 3 + 2 * f3BaseB A) * f3E1 A - (f3BaseX A 0 * f3BaseB A + f3BaseX A 1) * f3E2 A
private noncomputable def f3RNum : F3UnivBase A :=
  -((f3BaseX A 3 + f3BaseB A) * f3BaseX A 0 - f3BaseX A 1) * f3E1 A +
    (f3BaseX A 3 + 2 * f3BaseB A) * f3E2 A
private noncomputable def f3QNum : F3UnivBase A :=
  f3BaseX A 0 * f3PNum A + f3RNum A - f3DiscrBase A * f3BaseX A 5

private lemma f3PQR_det :
    f3PNum A * (f3DiscrBase A * f3BaseX A 2 - f3PNum A) - f3QNum A * f3RNum A =
      f3DiscrBase A * f3DiscrBase A := by
  have hquad : f3PNum A ^ 2 + f3BaseX A 0 * f3PNum A * f3RNum A + f3RNum A ^ 2 =
      f3DiscrBase A * (f3E1 A ^ 2 - f3BaseX A 0 * f3E1 A * f3E2 A + f3E2 A ^ 2) := by
    rw [f3DiscrBase_eq]; unfold f3PNum f3RNum
    linear_combination (4 - f3BaseX A 0 ^ 2) *
      (f3E1 A ^ 2 - f3BaseX A 0 * f3E1 A * f3E2 A + f3E2 A ^ 2) * f3BaseB_sq A
  have hlin : (f3E1 A ^ 2 - f3BaseX A 0 * f3E1 A * f3E2 A + f3E2 A ^ 2) -
      (f3BaseX A 2 * f3PNum A + f3BaseX A 5 * f3RNum A) + f3DiscrBase A = 0 := by
    rw [f3DiscrBase_eq]; unfold f3PNum f3RNum f3E1 f3E2
    linear_combination f3BaseT_sq A -
      (f3BaseX A 2 ^ 2 + f3BaseX A 5 ^ 2 - f3BaseX A 0 * f3BaseX A 2 * f3BaseX A 5) *
        f3BaseB_sq A
  unfold f3QNum; linear_combination -hquad - f3DiscrBase A * hlin

private lemma f3PQR_23 :
    f3BaseB A * f3RNum A + (f3BaseX A 3 + f3BaseB A) * f3QNum A +
      f3BaseX A 1 * (f3DiscrBase A * f3BaseX A 2 - f3PNum A) = f3DiscrBase A * f3BaseX A 4 := by
  rw [f3DiscrBase_eq]; unfold f3QNum f3PNum f3RNum f3E1 f3E2; rw [f3DiscrBase_eq]
  linear_combination (4 - f3BaseX A 0 ^ 2) *
    (f3BaseX A 4 - f3BaseX A 1 * f3BaseX A 2 + (f3BaseX A 3 + f3BaseB A) * f3BaseX A 5) *
    f3BaseB_sq A
private lemma f3PQR_13 :
    f3BaseX A 0 * f3PNum A + f3RNum A - f3QNum A = f3DiscrBase A * f3BaseX A 5 := by
  unfold f3QNum; ring
private lemma f3PQR_123 :
    (f3BaseX A 3 + f3BaseB A) * f3PNum A + (f3BaseX A 0 * f3BaseB A + f3BaseX A 1) * f3RNum A -
      f3BaseB A * (f3DiscrBase A * f3BaseX A 2 - f3PNum A) = f3DiscrBase A * f3BaseT A := by
  rw [f3DiscrBase_eq]; unfold f3PNum f3RNum f3E1 f3E2
  linear_combination (4 - f3BaseX A 0 ^ 2) * (f3BaseT A + f3BaseB A * f3BaseX A 2) * f3BaseB_sq A

private lemma f3DiscrBase_mul_eq_zero_iff (u : F3UnivBase A) :
    f3DiscrBase A * u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre := congrArg QuadraticAlgebra.re h; have him := congrArg QuadraticAlgebra.im h
  simp only [f3DiscrBase, f3InlBase, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero, mul_zero, zero_mul, add_zero] at hre him
  have h1 := congrArg QuadraticAlgebra.re hre; have h2 := congrArg QuadraticAlgebra.im hre
  have h3 := congrArg QuadraticAlgebra.re him; have h4 := congrArg QuadraticAlgebra.im him
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_C,
    QuadraticAlgebra.im_C, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, mul_zero,
    zero_mul, add_zero] at h1 h2 h3 h4
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    exact (f3Discr_mul_eq_zero_iff A _).mp ‹_›

private lemma f3DiscrBase_pow_mul_eq_zero (n : ℕ) {u : F3UnivBase A}
    (h : f3DiscrBase A ^ n * u = 0) : u = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ', mul_assoc] at h; exact ih ((f3DiscrBase_mul_eq_zero_iff A _).mp h)

private noncomputable def f3UnivLoc : F3UnivBase A →+* F3UnivRing A :=
  algebraMap (F3UnivBase A) (F3UnivRing A)
private lemma f3UnivLoc_injective : Function.Injective (f3UnivLoc A) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  rw [f3UnivLoc, ← map_zero (algebraMap (F3UnivBase A) (F3UnivRing A))] at hu
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (x := f3DiscrBase A) hu
  rw [mul_zero] at hn; exact f3DiscrBase_pow_mul_eq_zero A n hn
private noncomputable def f3UnivM1 : SpecialLinearGroup (Fin 2) (F3UnivRing A) :=
  sl2Of (f3UnivLoc A (f3BaseX A 0)) 1 (-1) 0 (by ring)
private noncomputable def f3UnivM2 : SpecialLinearGroup (Fin 2) (F3UnivRing A) :=
  sl2Of 0 (f3UnivLoc A (f3BaseB A)) (f3UnivLoc A (f3BaseX A 3) + f3UnivLoc A (f3BaseB A))
    (f3UnivLoc A (f3BaseX A 1)) (by
      have hmap := congrArg (f3UnivLoc A) (f3BaseB_sq A)
      simp only [map_add, map_mul, map_pow, map_one, map_zero] at hmap
      rw [zero_mul, zero_sub]; linear_combination -hmap)
private noncomputable def f3UnivM3 : SpecialLinearGroup (Fin 2) (F3UnivRing A) :=
  let ι := f3UnivLoc A; let δ : F3UnivRing A := IsLocalization.Away.invSelf (f3DiscrBase A)
  sl2Of (ι (f3PNum A) * δ) (ι (f3QNum A) * δ) (ι (f3RNum A) * δ)
    (ι (f3BaseX A 2) - ι (f3PNum A) * δ) (by
      have hιδ : ι (f3DiscrBase A) * δ = 1 :=
        IsLocalization.Away.mul_invSelf (x := f3DiscrBase A)
      have hmap := congrArg ι (f3PQR_det A); simp only [map_sub, map_mul] at hmap
      linear_combination (δ * δ) * hmap - (δ * ι (f3PNum A) * ι (f3BaseX A 2)) * hιδ +
        (ι (f3DiscrBase A) * δ + 1) * hιδ)
private noncomputable def f3UnivRep :
    FreeGroup (Fin 3) →* SpecialLinearGroup (Fin 2) (F3UnivRing A) :=
  FreeGroup.lift ![f3UnivM1 A, f3UnivM2 A, f3UnivM3 A]

private lemma f3UnivRep_traces :
    sl2Trace (f3UnivRep A (FreeGroup.of 0)) = f3UnivLoc A (f3BaseX A 0) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 1)) = f3UnivLoc A (f3BaseX A 1) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 2)) = f3UnivLoc A (f3BaseX A 2) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 0 * FreeGroup.of 1)) = f3UnivLoc A (f3BaseX A 3) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 1 * FreeGroup.of 2)) = f3UnivLoc A (f3BaseX A 4) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 0 * FreeGroup.of 2)) = f3UnivLoc A (f3BaseX A 5) ∧
    sl2Trace (f3UnivRep A (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)) =
      f3UnivLoc A (f3BaseT A) := by
  let ι := f3UnivLoc A; let δ : F3UnivRing A := IsLocalization.Away.invSelf (f3DiscrBase A)
  have hιδ : ι (f3DiscrBase A) * δ = 1 := IsLocalization.Away.mul_invSelf (x := f3DiscrBase A)
  have hf (i : Fin 3) : f3UnivRep A (FreeGroup.of i) = ![f3UnivM1 A, f3UnivM2 A, f3UnivM3 A] i := by
    simp [f3UnivRep]
  refine ⟨by rw [hf]; simp [f3UnivM1, sl2Trace_sl2Of],
    by rw [hf]; simp [f3UnivM2, sl2Trace_sl2Of], by rw [hf]; simp [f3UnivM3, sl2Trace_sl2Of],
    by rw [map_mul, hf, hf]; simp [f3UnivM1, f3UnivM2, sl2Trace_sl2Of_mul], ?_, ?_, ?_⟩
  · have hm := congrArg ι (f3PQR_23 A); simp only [map_add, map_sub, map_mul] at hm
    rw [map_mul, hf, hf]; dsimp only [Matrix.cons_val]
    rw [f3UnivM2, f3UnivM3, sl2Trace_sl2Of_mul]
    linear_combination δ * hm - (ι (f3BaseX A 1) * ι (f3BaseX A 2) - ι (f3BaseX A 4)) * hιδ
  · have hm := congrArg ι (f3PQR_13 A); simp only [map_add, map_sub, map_mul] at hm
    rw [map_mul, hf, hf]; dsimp only [Matrix.cons_val]
    rw [f3UnivM1, f3UnivM3, sl2Trace_sl2Of_mul]
    linear_combination δ * hm + ι (f3BaseX A 5) * hιδ
  · have hm := congrArg ι (f3PQR_123 A); simp only [map_add, map_sub, map_mul] at hm
    rw [map_mul, map_mul, hf, hf, hf]; dsimp only [Matrix.cons_val]
    rw [f3UnivM1, f3UnivM2, f3UnivM3, sl2Trace_sl2Of_mul_three]
    linear_combination δ * hm + (ι (f3BaseB A) * ι (f3BaseX A 2) + ι (f3BaseT A)) * hιδ

/-- `f3CoordRingToTraceRing A` is injective for every commutative ring $A$. -/
theorem f3CoordRingToTraceRing_injective : Function.Injective (f3CoordRingToTraceRing A) := by
  let _instAlg : Algebra A (F3UnivRing A) :=
    ((f3UnivLoc A).comp (algebraMap A (F3UnivBase A))).toAlgebra
  let ev : TraceRing (FreeGroup (Fin 3)) A →ₐ[A] F3UnivRing A :=
    evalRepAlg (A := A) (f3UnivRep A)
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩ := f3UnivRep_traces A
  have hbase : ∀ p : MvPolynomial (Fin 6) A,
      ev (MvPolynomial.aeval (f3VarTrace A) (f3BaseToMvPoly A p)) =
        f3UnivLoc A (f3InlBase p) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C r =>
      have hcomm : algebraMap A (F3UnivRing A) r = f3UnivLoc A (f3InlBase (MvPolynomial.C r)) :=
        congrArg (f3UnivLoc A) (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin 6) A)
          (F3UnivBase A) r)
      simpa [ev] using hcomm
    | add _ _ hp hq => simp [hp, hq, f3InlBase]
    | mul_X p i hp =>
      have hstep : ev (MvPolynomial.aeval (f3VarTrace A) (f3BaseToMvPoly A (MvPolynomial.X i))) =
          f3UnivLoc A (f3BaseX A i) := by
        fin_cases i <;>
          [simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht0;
           simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht1;
           simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht2;
           simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht3;
           simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht4;
           simpa [ev, f3BaseToMvPoly, f3VarTrace] using ht5]
      rw [show f3InlBase (p * MvPolynomial.X i) = f3InlBase p * f3BaseX A i by
        simp [f3InlBase, f3BaseX], map_mul (f3UnivLoc A), ← hp, ← hstep, ← map_mul ev,
        ← map_mul, ← map_mul]
  let qToTr : f3QuadQuot A →ₐ[A] TraceRing (FreeGroup (Fin 3)) A :=
    (f3CoordRingToTraceRing A).comp (f3CoordRingEquivQuadQuot A).symm.toAlgHom
  have hquad : ∀ u : F3Quad A,
      ev (qToTr (f3QuadToQuot A u)) = f3UnivLoc A (QuadraticAlgebra.C u) := fun u ↦ by
    have hbaseSymm (r : MvPolynomial (Fin 6) A) : (f3CoordRingEquivQuadQuot A).symm
        (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) (Polynomial.C r)) =
        Ideal.Quotient.mk (f3RelIdeal A) (f3BaseToMvPoly A r) :=
      (f3CoordRingEquivQuadQuot A).injective (by
        rw [AlgEquiv.apply_symm_apply, f3CoordRingEquivQuadQuot_mk,
          f3VarToQuadPoly_comp_f3BaseToMvPoly])
    have h3 : (f3CoordRingEquivQuadQuot A).symm
        (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) Polynomial.X) =
        Ideal.Quotient.mk (f3RelIdeal A) (MvPolynomial.X 6) :=
      (f3CoordRingEquivQuadQuot A).injective (by simp [f3VarToQuadPoly])
    have hq : qToTr (f3QuadToQuot A u) =
        MvPolynomial.aeval (f3VarTrace A) (f3BaseToMvPoly A u.re) +
          MvPolynomial.aeval (f3VarTrace A) (f3BaseToMvPoly A u.im) * f3VarTrace A 6 := by
      change (f3CoordRingToTraceRing A) ((f3CoordRingEquivQuadQuot A).symm
        (Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A})
          (Polynomial.C u.re + Polynomial.C u.im * Polynomial.X))) = _
      rw [map_add, map_mul, map_add, map_mul, map_add, map_mul, hbaseSymm u.re, hbaseSymm u.im,
        h3, f3CoordRingToTraceRing_mk, f3CoordRingToTraceRing_mk, f3CoordRingToTraceRing_mk]
      simp [f3VarTrace]
    rw [hq, map_add, map_mul, hbase u.re, hbase u.im,
      show ev (f3VarTrace A 6) = f3UnivLoc A (f3BaseT A) by simpa [ev, f3VarTrace] using ht6,
      ← map_mul (f3UnivLoc A), ← map_add (f3UnivLoc A)]
    congr 1; apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [f3InlBase, f3BaseT, QuadraticAlgebra.omega]
  have hqinj : Function.Injective qToTr := fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := f3QuadToQuot_surjective A x
    obtain ⟨v, rfl⟩ := f3QuadToQuot_surjective A y
    have hev := congrArg ev hxy; rw [hquad u, hquad v] at hev
    rw [QuadraticAlgebra.C_injective (f3UnivLoc_injective A hev)]
  have hfac : f3CoordRingToTraceRing A = qToTr.comp (f3CoordRingEquivQuadQuot A).toAlgHom := by
    ext x; simp [qToTr]
  rw [hfac, AlgHom.coe_comp]; exact hqinj.comp (f3CoordRingEquivQuadQuot A).injective

end F3Univ

variable (A : Type*) [CommRing A]

/-- Canonical $A$-algebra isomorphism `f3CoordRing A ≃ₐ[A] TraceRing (FreeGroup (Fin 3)) A`
over any commutative ring $A$ (including $\mathbb{Z}$), identifying $R_A(F_3)$ with the
$8$-variable quotient by the two Fricke–Vogt relations. -/
noncomputable def f3CoordRingAlgEquiv : f3CoordRing A ≃ₐ[A] TraceRing (FreeGroup (Fin 3)) A :=
  AlgEquiv.ofBijective (f3CoordRingToTraceRing A)
    ⟨f3CoordRingToTraceRing_injective A, f3CoordRingToTraceRing_surjective A⟩

/-- Applying `f3CoordRingAlgEquiv A` to the class of $p \in A[X_0, \dots, X_7]$ evaluates $p$
at `f3VarTrace A`. -/
@[simp, grind =] lemma f3CoordRingAlgEquiv_mk (p : MvPolynomial (Fin 8) A) :
    f3CoordRingAlgEquiv A (Ideal.Quotient.mk (f3RelIdeal A) p) =
      MvPolynomial.aeval (f3VarTrace A) p := by
  change f3CoordRingToTraceRing A (Ideal.Quotient.mk (f3RelIdeal A) p) = _; simp

/-- Applying `(f3CoordRingAlgEquiv A).symm` to `f3VarTrace A i` recovers the class of $X_i$. -/
@[simp, grind =] lemma f3CoordRingAlgEquiv_symm_f3VarTrace (i : Fin 8) :
    (f3CoordRingAlgEquiv A).symm (f3VarTrace A i) =
      Ideal.Quotient.mk (f3RelIdeal A) (MvPolynomial.X i) := by
  apply (f3CoordRingAlgEquiv A).injective; simp

/-- Canonical $A$-algebra isomorphism `TraceRing (FreeGroup (Fin 3)) A ≃ₐ[A] f3QuadQuot A`
exhibiting $X(F_3)$ as a monic degree-$2$ quadratic cover of $\mathbb{A}^6$ over any commutative
ring $A$. -/
noncomputable def traceRingFreeThreeEquivQuadQuot :
    TraceRing (FreeGroup (Fin 3)) A ≃ₐ[A] f3QuadQuot A :=
  (f3CoordRingAlgEquiv A).symm.trans (f3CoordRingEquivQuadQuot A)

/-- Applying `traceRingFreeThreeEquivQuadQuot A` to $x \in R_A(F_3)$ factors through
`(f3CoordRingAlgEquiv A).symm` followed by `f3CoordRingEquivQuadQuot A`. -/
lemma traceRingFreeThreeEquivQuadQuot_apply (x : TraceRing (FreeGroup (Fin 3)) A) :
    traceRingFreeThreeEquivQuadQuot A x =
      f3CoordRingEquivQuadQuot A ((f3CoordRingAlgEquiv A).symm x) := by rfl

/-- Applying `traceRingFreeThreeEquivQuadQuot A` to `f3CoordRingAlgEquiv A y` yields
`f3CoordRingEquivQuadQuot A y`. -/
@[simp] lemma traceRingFreeThreeEquivQuadQuot_f3CoordRingAlgEquiv (y : f3CoordRing A) :
    traceRingFreeThreeEquivQuadQuot A (f3CoordRingAlgEquiv A y) =
      f3CoordRingEquivQuadQuot A y := by
  simp [traceRingFreeThreeEquivQuadQuot]

/-- Applying `traceRingFreeThreeEquivQuadQuot A` to `f3VarTrace A i` yields the class of
`f3VarToQuadPoly A i` in `f3QuadQuot A`. -/
@[simp, grind =] lemma traceRingFreeThreeEquivQuadQuot_f3VarTrace (i : Fin 8) :
    traceRingFreeThreeEquivQuadQuot A (f3VarTrace A i) =
      Ideal.Quotient.mk (Ideal.span {f3QuadraticPoly A}) (f3VarToQuadPoly A i) := by
  simp [traceRingFreeThreeEquivQuadQuot]

end FreeGroupThree

end PaperLib.CharacterVariety
