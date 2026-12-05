module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.Presentation
public import Mathlib.LinearAlgebra.FreeAlgebra

import TauCeti.Algebra.RingQuot
import TauCeti.LinearAlgebra.FreeAlgebra
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Localized Presentation and Symmetrizable Cartan `ℤ`-Grading for Quiver Hecke Algebras

This module establishes the weight-localized homogeneous presentation and symmetrizable Cartan
`ℤ`-grading of `PaperLib.QuiverHeckeAlgebra R Q n`. All results are proved under standard Lean
axioms:

1. **Localized homogeneous presentation (`PaperLib.QuiverHeckeAlgebra.LocGen`,
   `PaperLib.QuiverHeckeAlgebra.LocRel`, `PaperLib.QuiverHeckeAlgebra.locAlgEquiv`)**:
   weight-localized KLR generator alphabet and relations, and the canonical `R`-algebra isomorphism
   `RingQuot (LocRel R Q n) ≃ₐ[R] PaperLib.QuiverHeckeAlgebra R Q n`.
2. **Symmetrizable Cartan `ℤ`-grading (`PaperLib.QuiverHeckeAlgebra.LocGen.cartanDeg`,
   `PaperLib.QuiverHeckeAlgebra.cartanGrading`,
   `PaperLib.QuiverHeckeAlgebra.instGradedAlgebraCartanGrading`)**: homogeneity of every localized
   KLR relation under `[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]`
   and `[PaperLib.QuiverHecke.IsCartanHomogeneous A Q]`, internal `GradedAlgebra` decomposition,
   generator degrees (`0`, `2 d_{i_k}`, `-d_{i_r} a_{i_r, i_{r+1}}`), and concrete type `A₂`
   witnesses.

## Main definitions

* `PaperLib.QuiverHeckeAlgebra.LocGen`, `PaperLib.QuiverHeckeAlgebra.LocGen.cartanDeg`,
  `PaperLib.QuiverHeckeAlgebra.LocRel`, `PaperLib.QuiverHeckeAlgebra.locAlgEquiv`,
  `PaperLib.QuiverHeckeAlgebra.fromLocFreeAlgHom`, `PaperLib.QuiverHeckeAlgebra.freeGradeBy`,
  `PaperLib.QuiverHeckeAlgebra.cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.instGradedAlgebraCartanGrading`

## Main results

* `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_mk_e`,
  `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_mk_y`,
  `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_mk_psi`,
  `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_symm_e`,
  `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_symm_y`,
  `PaperLib.QuiverHeckeAlgebra.locAlgEquiv_symm_psi`
* `PaperLib.QuiverHeckeAlgebra.isHomogeneous_ker_locMkAlgHom`,
  `PaperLib.QuiverHeckeAlgebra.isInternal_cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.e_mem_cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.y_mul_e_mem_cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.psi_mul_e_mem_cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.psi_mul_e_typeA2_mem_cartanGrading`,
  `PaperLib.QuiverHeckeAlgebra.nontrivial_cartanGrading_zero_singleVertex`

## References

* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, Represent. Theory 13 (2009), 309–347, `doi:10.1090/s1088-4165-09-00346-x`.
* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups II*, Trans. Amer. Math. Soc. 363 (2011), no. 5, 2685–2700,
  `doi:10.1090/s0002-9947-2010-05210-9` (`arXiv:0804.2080`).
* Raphaël Rouquier, *2-Kac–Moody algebras*, 2008, `doi:10.48550/arxiv.0812.5023`.
* Raphaël Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, Algebra Colloq. 19 (2012),
  no. 2, 359–410, `doi:10.1142/s1005386712000247`.

## Tags

quiver Hecke algebra, Khovanov–Lauda–Rouquier algebra, Cartan grading, localized presentation
-/

public section

namespace PaperLib.QuiverHeckeAlgebra

section LocalizedGrading

/-- Weight-localized generator alphabet of the quiver Hecke algebra of degree `n` on `I`. -/
inductive LocGen (I : Type*) (n : ℕ) : Type _
  /-- Weight idempotent generator `e(i)` indexed by a residue word `i : Fin n → I`. -/
  | e (i : Fin n → I)
  /-- Localized dot generator `y_k e(i)` on strand `k` at residue word `i`. -/
  | y (k : Fin n) (i : Fin n → I)
  /-- Localized crossing generator `ψ_r e(i)` at crossing `r` and residue word `i`. -/
  | psi (r : Fin (n - 1)) (i : Fin n → I)

/-- Explicit decidable equality on `PaperLib.QuiverHeckeAlgebra.LocGen I n` when `[DecidableEq I]`.
-/
instance instDecidableEqLocGen {I : Type*} [DecidableEq I] {n : ℕ} : DecidableEq (LocGen I n)
  | .e i, .e j =>
      if h : i = j then isTrue (congrArg LocGen.e h) else isFalse fun c ↦ h (LocGen.e.inj c)
  | .y k i, .y l j =>
      if h : k = l ∧ i = j then isTrue (by rw [h.1, h.2])
      else isFalse fun c ↦ h (by injection c with hk hi; exact ⟨hk, hi⟩)
  | .psi r i, .psi t j =>
      if h : r = t ∧ i = j then isTrue (by rw [h.1, h.2])
      else isFalse fun c ↦ h (by injection c with hr hi; exact ⟨hr, hi⟩)
  | .e _, .y _ _ | .e _, .psi _ _ | .y _ _, .e _ | .y _ _, .psi _ _ | .psi _ _, .e _ |
      .psi _ _, .y _ _ => isFalse nofun

/-- Symmetrizable Cartan `ℤ`-degree on `LocGen I n`: `0` on `e i`, `2 d_{i_k}` on `y k i`, and
`-d_{i_r} a_{i_r, i_{r+1}}` on `psi r i`. -/
def LocGen.cartanDeg {I : Type*} {n : ℕ} (A : TauCeti.SymmetrizableDatum I) : LocGen I n → ℤ
  | .e _ => 0
  | .y k i => 2 * (A.symmetrizer (i k) : ℤ)
  | .psi r i => -(A.symmetrizer (i (TauCeti.BraidGroup.strand r)) : ℤ) *
      A.cartan (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))

/-- Cartan degree of a localized weight idempotent generator `LocGen.e i` is `0`. -/
@[simp, grind =] lemma LocGen.cartanDeg_e {I : Type*} {n : ℕ} (A : TauCeti.SymmetrizableDatum I)
    (i : Fin n → I) : LocGen.cartanDeg A (.e i : LocGen I n) = 0 := (rfl)

/-- Cartan degree of a localized dot generator `LocGen.y k i` is `2 * d_{i_k}`. -/
@[simp, grind =] lemma LocGen.cartanDeg_y {I : Type*} {n : ℕ} (A : TauCeti.SymmetrizableDatum I)
    (k : Fin n) (i : Fin n → I) :
    LocGen.cartanDeg A (.y k i : LocGen I n) = 2 * (A.symmetrizer (i k) : ℤ) := (rfl)

/-- Cartan degree of a localized crossing generator `LocGen.psi r i` is
`-d_{i_r} * a_{i_r, i_{r+1}}`. -/
@[simp, grind =] lemma LocGen.cartanDeg_psi {I : Type*} {n : ℕ} (A : TauCeti.SymmetrizableDatum I)
    (r : Fin (n - 1)) (i : Fin n → I) : LocGen.cartanDeg A (.psi r i : LocGen I n) =
      -(A.symmetrizer (i (TauCeti.BraidGroup.strand r)) : ℤ) *
        A.cartan (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r)) := (rfl)

/-- Weight-localized Khovanov–Lauda–Rouquier relation families on `FreeAlgebra R (LocGen I n)`. -/
inductive LocRel (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ) :
    FreeAlgebra R (LocGen I n) → FreeAlgebra R (LocGen I n) → Prop
  /-- Completeness of localized weight idempotents `∑ i, e(i) = 1`. -/
  | sum_e : LocRel R Q n (∑ i : Fin n → I, FreeAlgebra.ι R (LocGen.e i)) 1
  /-- Orthogonality and idempotency `e(i) e(j) = δ_{i, j} e(i)`. -/
  | e_mul_e (i j : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.e i) * FreeAlgebra.ι R (LocGen.e j))
        (if i = j then FreeAlgebra.ι R (LocGen.e i) else 0)
  /-- Left weight absorption `e(i) (y_k e(i)) = y_k e(i)`. -/
  | e_mul_y (k : Fin n) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.e i) * FreeAlgebra.ι R (LocGen.y k i))
        (FreeAlgebra.ι R (LocGen.y k i))
  /-- Right weight absorption `(y_k e(i)) e(i) = y_k e(i)`. -/
  | y_mul_e (k : Fin n) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.y k i) * FreeAlgebra.ι R (LocGen.e i))
        (FreeAlgebra.ι R (LocGen.y k i))
  /-- Localized dot-dot commutation `(y_k e(i)) (y_l e(i)) = (y_l e(i)) (y_k e(i))`. -/
  | y_comm (k l : Fin n) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.y k i) * FreeAlgebra.ι R (LocGen.y l i))
        (FreeAlgebra.ι R (LocGen.y l i) * FreeAlgebra.ι R (LocGen.y k i))
  /-- Left weight-shift absorption `e(s_r · i) (ψ_r e(i)) = ψ_r e(i)`. -/
  | e_mul_psi (r : Fin (n - 1)) (i : Fin n → I) :
      LocRel R Q n
        (FreeAlgebra.ι R (LocGen.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
          FreeAlgebra.ι R (LocGen.psi r i)) (FreeAlgebra.ι R (LocGen.psi r i))
  /-- Right weight absorption `(ψ_r e(i)) e(i) = ψ_r e(i)`. -/
  | psi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.psi r i) * FreeAlgebra.ι R (LocGen.e i))
        (FreeAlgebra.ι R (LocGen.psi r i))
  /-- Localized dot-crossing commutation relation at residue word `i`. -/
  | psi_y (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.psi r i) * FreeAlgebra.ι R (LocGen.y k i) -
          FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.transposition r k)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
            FreeAlgebra.ι R (LocGen.psi r i))
        (if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
          (if k = TauCeti.BraidGroup.strand r then -FreeAlgebra.ι R (LocGen.e i)
            else if k = TauCeti.BraidGroup.strandSucc r then FreeAlgebra.ι R (LocGen.e i) else 0)
        else 0)
  /-- Localized quadratic crossing relation at residue word `i`. -/
  | psi_sq (r : Fin (n - 1)) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.psi r
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
          FreeAlgebra.ι R (LocGen.psi r i))
        (QuiverHecke.evalPair (FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.strand r) i))
          (FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.strandSucc r) i))
          (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) *
          FreeAlgebra.ι R (LocGen.e i))
  /-- Localized distant crossing commutation for `|r - t| ≥ 2`. -/
  | psi_comm (r t : Fin (n - 1)) (h : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.psi r
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition t) i)) *
          FreeAlgebra.ι R (LocGen.psi t i))
        (FreeAlgebra.ι R (LocGen.psi t
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
          FreeAlgebra.ι R (LocGen.psi r i))
  /-- Localized deformed KLR braid relation at residue word `i`. -/
  | psi_braid (r : Fin (n - 2)) (i : Fin n → I) :
      LocRel R Q n (FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
              (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
                i))) *
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
              i)) * FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r) i) -
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
              (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
                i))) *
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
              i)) * FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r) i))
        (if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
          QuiverHecke.evalTriple (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand0 r) i))
            (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand1 r) i))
            (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand2 r) i))
            (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
              (i (QuiverHecke.braidStrand1 r))) * FreeAlgebra.ι R (LocGen.e i) else 0)

section LocEquiv

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ)

private lemma mul_idemp_pow_mul {B : Type*} [Semiring B] {x e₀ : B} (hx : Commute x e₀)
    (he : IsIdempotentElem e₀) (p : ℕ) : (x * e₀) ^ p * e₀ = x ^ p * e₀ := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hxe : x * (e₀ * e₀) = e₀ * (x * e₀) := by rw [← mul_assoc, hx.eq, mul_assoc, hx.eq]
    calc (x * e₀) ^ (p + 1) * e₀
      _ = ((x * e₀) ^ p * e₀) * (x * e₀) := by simp only [pow_succ, mul_assoc, hxe]
      _ = (x ^ p * x) * (e₀ * e₀) := by
          rw [ih, mul_assoc (x ^ p), ← mul_assoc e₀, ← hx.eq]; simp only [mul_assoc]
      _ = x ^ (p + 1) * e₀ := by rw [he.eq, ← pow_succ]

private lemma evalPair_mul_idemp {B : Type*} [Ring B] [Algebra R B] {b₁ b₂ e₀ : B}
    (h₁ : Commute b₁ e₀) (h₂ : Commute b₂ e₀) (he : IsIdempotentElem e₀)
    (P : MvPolynomial (Fin 2) R) :
    QuiverHecke.evalPair (b₁ * e₀) (b₂ * e₀) P * e₀ = QuiverHecke.evalPair b₁ b₂ P * e₀ := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [QuiverHecke.evalPair_monomial, QuiverHecke.evalPair_monomial, smul_mul_assoc,
      smul_mul_assoc]; congr 1
    rw [mul_assoc, mul_idemp_pow_mul h₂ he, (h₂.pow_left (m 1)).eq, ← mul_assoc,
      mul_idemp_pow_mul h₁ he, mul_assoc, (h₂.pow_left (m 1)).symm.eq, ← mul_assoc]
  | add _ _ hp hq => rw [map_add, map_add, add_mul, add_mul, hp, hq]

private lemma evalTriple_mul_idemp {B : Type*} [Ring B] [Algebra R B] {b₁ b₂ b₃ e₀ : B}
    (h₁ : Commute b₁ e₀) (h₂ : Commute b₂ e₀) (h₃ : Commute b₃ e₀) (he : IsIdempotentElem e₀)
    (F : MvPolynomial (Fin 3) R) :
    QuiverHecke.evalTriple (b₁ * e₀) (b₂ * e₀) (b₃ * e₀) F * e₀ =
      QuiverHecke.evalTriple b₁ b₂ b₃ F * e₀ := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [QuiverHecke.evalTriple_monomial, QuiverHecke.evalTriple_monomial, smul_mul_assoc,
      smul_mul_assoc]; congr 1
    calc (b₁ * e₀) ^ m 0 * (b₂ * e₀) ^ m 1 * (b₃ * e₀) ^ m 2 * e₀
      _ = (b₁ * e₀) ^ m 0 * ((b₂ * e₀) ^ m 1 * e₀) * b₃ ^ m 2 := by
          rw [mul_assoc (_ * _), mul_idemp_pow_mul h₃ he, (h₃.pow_left (m 2)).eq]
          simp only [mul_assoc]
      _ = ((b₁ * e₀) ^ m 0 * e₀) * b₂ ^ m 1 * b₃ ^ m 2 := by
          rw [mul_idemp_pow_mul h₂ he, (h₂.pow_left (m 1)).eq]; simp only [mul_assoc]
      _ = b₁ ^ m 0 * b₂ ^ m 1 * b₃ ^ m 2 * e₀ := by
          rw [mul_idemp_pow_mul h₁ he, mul_assoc (b₁ ^ m 0), (h₂.pow_left (m 1)).symm.eq,
            ← mul_assoc (b₁ ^ m 0), mul_assoc (_ * _), (h₃.pow_left (m 2)).symm.eq, ← mul_assoc]
  | add _ _ hp hq => rw [map_add, map_add, add_mul, add_mul, hp, hq]

private noncomputable def locToAlgHom : RingQuot (LocRel R Q n) →ₐ[R] QuiverHeckeAlgebra R Q n :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun
    | .e i => e R Q i | .y k i => y R Q k * e R Q i | .psi r i => psi R Q r * e R Q i),
    by
      have hpe (a : Fin (n - 1)) (j : Fin n → I) :
          e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition a) j) *
            (psi R Q a * e R Q j) = psi R Q a * e R Q j := by
        rw [← mul_assoc, ← psi_mul_e, mul_assoc, e_mul_self]
      rintro a b (_ | ⟨i, j⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, l, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, k, i⟩ |
        ⟨r, i⟩ | ⟨r, t, hrt, i⟩ | ⟨r, i⟩)
      · simpa only [map_sum, map_one, FreeAlgebra.lift_ι_apply] using sum_e R Q n
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, e_mul_e]; split_ifs <;> simp
      · simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [← mul_assoc, ← y_mul_e, mul_assoc, e_mul_self]
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_assoc, e_mul_self]
      · simp only [map_mul, FreeAlgebra.lift_ι_apply]
        calc y R Q k * e R Q i * (y R Q l * e R Q i)
          _ = (y R Q k * y R Q l) * (e R Q i * e R Q i) := by
              rw [mul_assoc (y R Q k), ← mul_assoc (e R Q i), ← y_mul_e R Q l i]
              simp only [mul_assoc]
          _ = y R Q l * ((e R Q i * e R Q i) * y R Q k) := by
              rw [y_mul_y R Q k l, e_mul_self, mul_assoc, y_mul_e R Q k i]
          _ = y R Q l * e R Q i * (y R Q k * e R Q i) := by
              rw [mul_assoc (e R Q i), ← y_mul_e R Q k i, ← mul_assoc (y R Q l)]
      · simp only [map_mul, FreeAlgebra.lift_ι_apply]; exact hpe r i
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_assoc, e_mul_self]
      · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]
        rw [mul_assoc (psi R Q r), ← mul_assoc (e R Q i), ← y_mul_e, mul_assoc (y R Q k),
          e_mul_self, ← mul_assoc (psi R Q r), mul_assoc (y R Q _), hpe r i, ← mul_assoc,
          ← sub_mul, psi_y_sub_mul_e]; split_ifs <;> simp
      · simp only [map_mul, QuiverHecke.map_evalPair, FreeAlgebra.lift_ι_apply]
        rw [mul_assoc (psi R Q r), hpe r i, ← mul_assoc,
          evalPair_mul_idemp R (commute_y_e R Q _ i) (commute_y_e R Q _ i)
            (isIdempotentElem_e R Q i), psi_sq_mul_e]
      · simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [mul_assoc (psi R Q r), hpe t i, ← mul_assoc, mul_assoc (psi R Q t), hpe r i,
          ← mul_assoc, psi_mul_psi_of_distant R Q hrt]
      · simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply]
        have h3 (a b c : Fin (n - 1)) :
            psi R Q a * e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b)
                (QuiverHecke.permAct (TauCeti.BraidGroup.transposition c) i)) *
              (psi R Q b * e R Q (QuiverHecke.permAct (TauCeti.BraidGroup.transposition c) i)) *
              (psi R Q c * e R Q i) = psi R Q a * psi R Q b * psi R Q c * e R Q i := by
          rw [mul_assoc (psi R Q a), hpe b _, ← mul_assoc (psi R Q a),
            mul_assoc (psi R Q a * psi R Q b), hpe c i]; simp only [mul_assoc]
        rw [h3, h3, ← sub_mul, psi_braid_mul_e]; split_ifs
        · simp only [map_mul, QuiverHecke.map_evalTriple, FreeAlgebra.lift_ι_apply]
          exact (evalTriple_mul_idemp R (commute_y_e R Q _ i) (commute_y_e R Q _ i)
            (commute_y_e R Q _ i) (isIdempotentElem_e R Q i) _).symm
        · simp⟩

private noncomputable def locMk (g : LocGen I n) : RingQuot (LocRel R Q n) :=
  RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R g)

private lemma locMk_def (g : LocGen I n) :
    locMk R Q n g = RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R g) := (rfl)

private lemma locMk_rel {a b : FreeAlgebra R (LocGen I n)} (h : LocRel R Q n a b) :
    RingQuot.mkAlgHom R (LocRel R Q n) a = RingQuot.mkAlgHom R (LocRel R Q n) b :=
  RingQuot.mkAlgHom_rel R h

private lemma locMk_sum_e : (∑ i : Fin n → I, locMk R Q n (.e i)) = 1 := by
  simpa only [map_sum, map_one, locMk] using locMk_rel R Q n LocRel.sum_e

private lemma locMk_e_mul_e (i j : Fin n → I) :
    locMk R Q n (.e i) * locMk R Q n (.e j) = if i = j then locMk R Q n (.e i) else 0 := by
  have h := locMk_rel R Q n (LocRel.e_mul_e i j)
  rw [map_mul] at h; refine h.trans ?_; split_ifs <;> simp [locMk]

private lemma locMk_e_mul_y_self (k : Fin n) (j : Fin n → I) :
    locMk R Q n (.e j) * locMk R Q n (.y k j) = locMk R Q n (.y k j) := by
  simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.e_mul_y k j)

private lemma locMk_y_mul_e_self (k : Fin n) (j : Fin n → I) :
    locMk R Q n (.y k j) * locMk R Q n (.e j) = locMk R Q n (.y k j) := by
  simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.y_mul_e k j)

private lemma locMk_e_mul_psi_self (r : Fin (n - 1)) (j : Fin n → I) :
    locMk R Q n (.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) j)) *
      locMk R Q n (.psi r j) = locMk R Q n (.psi r j) := by
  simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.e_mul_psi r j)

private lemma locMk_psi_mul_e_self (r : Fin (n - 1)) (j : Fin n → I) :
    locMk R Q n (.psi r j) * locMk R Q n (.e j) = locMk R Q n (.psi r j) := by
  simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.psi_mul_e r j)

private lemma sum_locMk_y_mul_e (k : Fin n) (i : Fin n → I) :
    (∑ j : Fin n → I, locMk R Q n (.y k j)) * locMk R Q n (.e i) = locMk R Q n (.y k i) := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · exact locMk_y_mul_e_self R Q n k i
  · intro j _ hji; rw [← locMk_y_mul_e_self R Q n k j, mul_assoc, locMk_e_mul_e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero]
  · simp

private lemma e_mul_sum_locMk_y (k : Fin n) (i : Fin n → I) :
    locMk R Q n (.e i) * (∑ j : Fin n → I, locMk R Q n (.y k j)) = locMk R Q n (.y k i) := by
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact locMk_e_mul_y_self R Q n k i
  · intro j _ hji; rw [← locMk_e_mul_y_self R Q n k j, ← mul_assoc, locMk_e_mul_e,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
  · simp

private lemma sum_locMk_psi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    (∑ j : Fin n → I, locMk R Q n (.psi r j)) * locMk R Q n (.e i) = locMk R Q n (.psi r i) := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · exact locMk_psi_mul_e_self R Q n r i
  · intro j _ hji; rw [← locMk_psi_mul_e_self R Q n r j, mul_assoc, locMk_e_mul_e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero]
  · simp

private lemma e_mul_sum_locMk_psi (r : Fin (n - 1)) (i : Fin n → I) :
    locMk R Q n (.e i) * (∑ j : Fin n → I, locMk R Q n (.psi r j)) =
      locMk R Q n (.psi r (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) := by
  rw [Finset.mul_sum, Finset.sum_eq_single
    (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)]
  · have h := locMk_e_mul_psi_self R Q n r
      (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)
    rwa [QuiverHecke.permAct_transposition_self] at h
  · intro j _ hji
    have hne : i ≠ QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) j := fun h ↦
      hji (by rw [h, QuiverHecke.permAct_transposition_self])
    rw [← locMk_e_mul_psi_self R Q n r j, ← mul_assoc, locMk_e_mul_e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · simp

private lemma evalPair_sum_locMk_y (k₁ k₂ : Fin n) (i : Fin n → I) (P : MvPolynomial (Fin 2) R) :
    QuiverHecke.evalPair (∑ j : Fin n → I, locMk R Q n (.y k₁ j))
        (∑ j : Fin n → I, locMk R Q n (.y k₂ j)) P * locMk R Q n (.e i) =
      QuiverHecke.evalPair (locMk R Q n (.y k₁ i)) (locMk R Q n (.y k₂ i)) P *
        locMk R Q n (.e i) := by
  have hc (k : Fin n) : Commute (∑ j, locMk R Q n (.y k j)) (locMk R Q n (.e i)) :=
    (sum_locMk_y_mul_e R Q n k i).trans (e_mul_sum_locMk_y R Q n k i).symm
  have he : IsIdempotentElem (locMk R Q n (.e i)) := by simp [IsIdempotentElem, locMk_e_mul_e]
  rw [← evalPair_mul_idemp R (hc k₁) (hc k₂) he, sum_locMk_y_mul_e, sum_locMk_y_mul_e]

private lemma evalTriple_sum_locMk_y (k₁ k₂ k₃ : Fin n) (i : Fin n → I)
    (F : MvPolynomial (Fin 3) R) :
    QuiverHecke.evalTriple (∑ j : Fin n → I, locMk R Q n (.y k₁ j))
        (∑ j : Fin n → I, locMk R Q n (.y k₂ j)) (∑ j : Fin n → I, locMk R Q n (.y k₃ j)) F *
        locMk R Q n (.e i) =
      QuiverHecke.evalTriple (locMk R Q n (.y k₁ i)) (locMk R Q n (.y k₂ i))
        (locMk R Q n (.y k₃ i)) F * locMk R Q n (.e i) := by
  have hc (k : Fin n) : Commute (∑ j, locMk R Q n (.y k j)) (locMk R Q n (.e i)) :=
    (sum_locMk_y_mul_e R Q n k i).trans (e_mul_sum_locMk_y R Q n k i).symm
  have he : IsIdempotentElem (locMk R Q n (.e i)) := by simp [IsIdempotentElem, locMk_e_mul_e]
  rw [← evalTriple_mul_idemp R (hc k₁) (hc k₂) (hc k₃) he, sum_locMk_y_mul_e, sum_locMk_y_mul_e,
    sum_locMk_y_mul_e]

private lemma sum_psi_mul_sum_psi_mul_e (a b : Fin (n - 1)) (j₀ : Fin n → I) :
    (∑ j, locMk R Q n (.psi a j)) * (∑ j, locMk R Q n (.psi b j)) * locMk R Q n (.e j₀) =
      locMk R Q n (.psi a (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b) j₀)) *
        locMk R Q n (.psi b j₀) := by
  calc _ = (∑ j, locMk R Q n (.psi a j)) *
        ((∑ j, locMk R Q n (.psi b j)) * locMk R Q n (.e j₀)) := mul_assoc _ _ _
    _ = ((∑ j, locMk R Q n (.psi a j)) *
          locMk R Q n (.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b) j₀))) *
          locMk R Q n (.psi b j₀) := by
        rw [sum_locMk_psi_mul_e, mul_assoc, locMk_e_mul_psi_self]
    _ = _ := by rw [sum_locMk_psi_mul_e]

private noncomputable def algToLocHom : QuiverHeckeAlgebra R Q n →ₐ[R] RingQuot (LocRel R Q n) :=
  lift (fun i ↦ locMk R Q n (.e i)) (fun k ↦ ∑ i : Fin n → I, locMk R Q n (.y k i))
    (fun r ↦ ∑ i : Fin n → I, locMk R Q n (.psi r i))
    (locMk_sum_e R Q n) (locMk_e_mul_e R Q n)
    (fun k i ↦ (sum_locMk_y_mul_e R Q n k i).trans (e_mul_sum_locMk_y R Q n k i).symm)
    (fun k l ↦ by
      have hy2 (a b : Fin n) : (∑ i, locMk R Q n (.y a i)) * (∑ j, locMk R Q n (.y b j)) =
          ∑ m : Fin n → I, locMk R Q n (.y a m) * locMk R Q n (.y b m) := by
        rw [← mul_one (_ * _), ← locMk_sum_e R Q n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        calc ((∑ i, locMk R Q n (.y a i)) * (∑ j, locMk R Q n (.y b j))) * locMk R Q n (.e m)
          _ = (∑ i, locMk R Q n (.y a i)) *
                ((∑ j, locMk R Q n (.y b j)) * locMk R Q n (.e m)) := mul_assoc _ _ _
          _ = ((∑ i, locMk R Q n (.y a i)) * locMk R Q n (.e m)) * locMk R Q n (.y b m) := by
              rw [sum_locMk_y_mul_e, mul_assoc, locMk_e_mul_y_self]
          _ = _ := by rw [sum_locMk_y_mul_e]
      rw [hy2 k l, hy2 l k]; exact Finset.sum_congr rfl fun i _ ↦ by
        simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.y_comm k l i))
    (fun r i ↦ by
      rw [sum_locMk_psi_mul_e, e_mul_sum_locMk_psi, QuiverHecke.permAct_transposition_self])
    (fun r k i ↦ by
      have ht1 : (∑ j, locMk R Q n (.psi r j)) * (∑ j, locMk R Q n (.y k j)) *
          locMk R Q n (.e i) = locMk R Q n (.psi r i) * locMk R Q n (.y k i) := by
        calc _ = (∑ j, locMk R Q n (.psi r j)) *
              ((∑ j, locMk R Q n (.y k j)) * locMk R Q n (.e i)) := mul_assoc _ _ _
          _ = ((∑ j, locMk R Q n (.psi r j)) * locMk R Q n (.e i)) * locMk R Q n (.y k i) := by
              rw [sum_locMk_y_mul_e, mul_assoc, locMk_e_mul_y_self]
          _ = _ := by rw [sum_locMk_psi_mul_e]
      have ht2 : (∑ j, locMk R Q n (.y (TauCeti.BraidGroup.transposition r k) j)) *
          (∑ j, locMk R Q n (.psi r j)) * locMk R Q n (.e i) =
          locMk R Q n (.y (TauCeti.BraidGroup.transposition r k)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
            locMk R Q n (.psi r i) := by
        calc _ = (∑ j, locMk R Q n (.y (TauCeti.BraidGroup.transposition r k) j)) *
              ((∑ j, locMk R Q n (.psi r j)) * locMk R Q n (.e i)) := mul_assoc _ _ _
          _ = ((∑ j, locMk R Q n (.y (TauCeti.BraidGroup.transposition r k) j)) *
                locMk R Q n (.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i))) *
                locMk R Q n (.psi r i) := by
              rw [sum_locMk_psi_mul_e, mul_assoc, locMk_e_mul_psi_self]
          _ = _ := by rw [sum_locMk_y_mul_e]
      rw [sub_mul, ht1, ht2]
      have h := locMk_rel R Q n (LocRel.psi_y r k i)
      simp only [map_sub, map_mul, ← locMk_def] at h
      refine h.trans ?_; split_ifs <;> simp [locMk_def])
    (fun r i ↦ by
      rw [sum_psi_mul_sum_psi_mul_e, evalPair_sum_locMk_y]
      simpa only [map_mul, QuiverHecke.map_evalPair, locMk] using
        locMk_rel R Q n (LocRel.psi_sq r i))
    (fun r t hrt ↦ by
      have hp (a b : Fin (n - 1)) :
          (∑ j, locMk R Q n (.psi a j)) * (∑ m, locMk R Q n (.psi b m)) =
            ∑ i : Fin n → I, locMk R Q n (.psi a
              (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b) i)) *
              locMk R Q n (.psi b i) := by
        rw [← mul_one (_ * _), ← locMk_sum_e R Q n, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ sum_psi_mul_sum_psi_mul_e R Q n a b i
      rw [hp r t, hp t r]; exact Finset.sum_congr rfl fun i _ ↦ by
        simpa only [map_mul, locMk] using locMk_rel R Q n (LocRel.psi_comm r t hrt i))
    (fun r i ↦ by
      have h3 (a b c : Fin (n - 1)) : (∑ j, locMk R Q n (.psi a j)) *
          (∑ j, locMk R Q n (.psi b j)) * (∑ j, locMk R Q n (.psi c j)) * locMk R Q n (.e i) =
          locMk R Q n (.psi a (QuiverHecke.permAct (TauCeti.BraidGroup.transposition b)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition c) i))) *
            locMk R Q n (.psi b (QuiverHecke.permAct (TauCeti.BraidGroup.transposition c) i)) *
            locMk R Q n (.psi c i) := by
        calc _ = ((∑ j, locMk R Q n (.psi a j)) * (∑ j, locMk R Q n (.psi b j))) *
              ((∑ j, locMk R Q n (.psi c j)) * locMk R Q n (.e i)) := mul_assoc _ _ _
          _ = (((∑ j, locMk R Q n (.psi a j)) * (∑ j, locMk R Q n (.psi b j))) *
                locMk R Q n (.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition c) i))) *
                locMk R Q n (.psi c i) := by
              rw [sum_locMk_psi_mul_e, mul_assoc (_ * _), locMk_e_mul_psi_self]
          _ = _ := by rw [sum_psi_mul_sum_psi_mul_e]
      rw [sub_mul, h3, h3]
      have h := locMk_rel R Q n (LocRel.psi_braid r i)
      simp only [map_sub, map_mul, ← locMk_def] at h; refine h.trans ?_
      split_ifs
      · rw [evalTriple_sum_locMk_y]
        simp only [map_mul, QuiverHecke.map_evalTriple, ← locMk_def]
      · simp)

@[simp] private lemma locToAlgHom_locMk_e (i : Fin n → I) :
    locToAlgHom R Q n (locMk R Q n (.e i)) = e R Q i := by simp [locToAlgHom, locMk]

@[simp] private lemma locToAlgHom_locMk_y (k : Fin n) (i : Fin n → I) :
    locToAlgHom R Q n (locMk R Q n (.y k i)) = y R Q k * e R Q i := by simp [locToAlgHom, locMk]

@[simp] private lemma locToAlgHom_locMk_psi (r : Fin (n - 1)) (i : Fin n → I) :
    locToAlgHom R Q n (locMk R Q n (.psi r i)) = psi R Q r * e R Q i := by
  simp [locToAlgHom, locMk]

private lemma locToAlgHom_comp_algToLocHom :
    (locToAlgHom R Q n).comp (algToLocHom R Q n) = AlgHom.id R (QuiverHeckeAlgebra R Q n) :=
  hom_ext (fun _ ↦ by simp [algToLocHom])
    (fun _ ↦ by simp [algToLocHom, ← Finset.mul_sum])
    (fun _ ↦ by simp [algToLocHom, ← Finset.mul_sum])

private lemma algToLocHom_comp_locToAlgHom :
    (algToLocHom R Q n).comp (locToAlgHom R Q n) = AlgHom.id R (RingQuot (LocRel R Q n)) := by
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun g ↦ ?_))
  change algToLocHom R Q n (locToAlgHom R Q n (locMk R Q n g)) = locMk R Q n g
  cases g with
  | e i => simp [algToLocHom]
  | y k i => simp [algToLocHom, sum_locMk_y_mul_e]
  | psi r i => simp [algToLocHom, sum_locMk_psi_mul_e]

/-- Canonical `R`-algebra isomorphism between `RingQuot (LocRel R Q n)` and
`PaperLib.QuiverHeckeAlgebra R Q n`. -/
noncomputable def locAlgEquiv : RingQuot (LocRel R Q n) ≃ₐ[R] QuiverHeckeAlgebra R Q n :=
  AlgEquiv.ofAlgHom (locToAlgHom R Q n) (algToLocHom R Q n)
    (locToAlgHom_comp_algToLocHom R Q n) (algToLocHom_comp_locToAlgHom R Q n)

/-- Image of a localized weight idempotent under `locAlgEquiv R Q n`. -/
@[simp, grind =] lemma locAlgEquiv_mk_e (i : Fin n → I) :
    locAlgEquiv R Q n (RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.e i))) =
      e R Q i := locToAlgHom_locMk_e R Q n i

/-- Image of a localized dot generator under `locAlgEquiv R Q n`. -/
@[simp, grind =] lemma locAlgEquiv_mk_y (k : Fin n) (i : Fin n → I) :
    locAlgEquiv R Q n (RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.y k i))) =
      y R Q k * e R Q i := locToAlgHom_locMk_y R Q n k i

/-- Image of a localized crossing generator under `locAlgEquiv R Q n`. -/
@[simp, grind =] lemma locAlgEquiv_mk_psi (r : Fin (n - 1)) (i : Fin n → I) :
    locAlgEquiv R Q n (RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.psi r i))) =
      psi R Q r * e R Q i := locToAlgHom_locMk_psi R Q n r i

/-- Inverse image of a weight idempotent `e R Q i` under `locAlgEquiv R Q n`. -/
@[simp, grind =] theorem locAlgEquiv_symm_e (i : Fin n → I) :
    (locAlgEquiv R Q n).symm (e R Q i) =
      RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.e i)) := by
  simp [locAlgEquiv, algToLocHom, locMk]

/-- Inverse image of a dot generator `y R Q k` under `locAlgEquiv R Q n`. -/
@[simp, grind =] theorem locAlgEquiv_symm_y (k : Fin n) :
    (locAlgEquiv R Q n).symm (y R Q k) =
      ∑ i : Fin n → I, RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.y k i)) := by
  simp [locAlgEquiv, algToLocHom, locMk]

/-- Inverse image of a crossing generator `psi R Q r` under `locAlgEquiv R Q n`. -/
@[simp, grind =] theorem locAlgEquiv_symm_psi (r : Fin (n - 1)) :
    (locAlgEquiv R Q n).symm (psi R Q r) =
      ∑ i : Fin n → I, RingQuot.mkAlgHom R (LocRel R Q n) (FreeAlgebra.ι R (LocGen.psi r i)) := by
  simp [locAlgEquiv, algToLocHom, locMk]

end LocEquiv

section CartanGrading

open scoped DirectSum

section FreeGrade

variable (R : Type*) [CommSemiring R] {X ι : Type*} [AddMonoid ι]

/-- Word-weight grading `freeGradeBy R wt d` on `FreeAlgebra R X` attached to `wt : X → ι`. -/
noncomputable def freeGradeBy (wt : X → ι) (d : ι) : Submodule R (FreeAlgebra R X) :=
  Submodule.span R
    ((FreeAlgebra.basisFreeMonoid R X) '' {w : FreeMonoid X | (w.toList.map wt).sum = d})

/-- Definitional unfolding of `freeGradeBy R wt d`. -/
lemma freeGradeBy_def (wt : X → ι) (d : ι) : freeGradeBy R wt d = Submodule.span R
    ((FreeAlgebra.basisFreeMonoid R X) '' {w : FreeMonoid X | (w.toList.map wt).sum = d}) := (rfl)

variable {R}

/-- Each free algebra generator `FreeAlgebra.ι R x` is homogeneous of weight `wt x`. -/
lemma ι_mem_freeGradeBy (wt : X → ι) (x : X) : FreeAlgebra.ι R x ∈ freeGradeBy R wt (wt x) := by
  have hof : FreeAlgebra.basisFreeMonoid R X (FreeMonoid.of x) = FreeAlgebra.ι R x := by
    rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_of, List.map_singleton,
      List.prod_singleton]
  rw [← hof, freeGradeBy_def]; exact Submodule.subset_span ⟨FreeMonoid.of x, by simp, rfl⟩

/-- Multiplicative graded-monoid instance on `freeGradeBy R wt`. -/
noncomputable instance instGradedMonoidFreeGradeBy (wt : X → ι) :
    SetLike.GradedMonoid (freeGradeBy R wt) where
  one_mem := by
    have hone : FreeAlgebra.basisFreeMonoid R X (1 : FreeMonoid X) = 1 := by
      rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_one, List.map_nil, List.prod_nil]
    rw [← hone, freeGradeBy_def]; exact Submodule.subset_span ⟨1, by simp, rfl⟩
  mul_mem d₁ d₂ a b ha hb := by
    have hle : freeGradeBy R wt d₁ * freeGradeBy R wt d₂ ≤ freeGradeBy R wt (d₁ + d₂) := by
      simp only [freeGradeBy_def, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩; dsimp only
      have hmul : FreeAlgebra.basisFreeMonoid R X (w₁ * w₂) =
          FreeAlgebra.basisFreeMonoid R X w₁ * FreeAlgebra.basisFreeMonoid R X w₂ := by
        rw [TauCeti.basisFreeMonoid_apply, TauCeti.basisFreeMonoid_apply,
          TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_mul, List.map_append, List.prod_append]
      rw [SetLike.mem_coe, ← hmul]; refine Submodule.subset_span ⟨w₁ * w₂, ?_, rfl⟩
      change ((w₁ * w₂).toList.map wt).sum = d₁ + d₂
      rw [FreeMonoid.toList_mul, List.map_append, List.sum_append]
      exact congrArg₂ (· + ·) hw₁ hw₂
    exact hle (Submodule.mul_mem_mul ha hb)

/-- Internal direct-sum decomposition of `FreeAlgebra R X` by `freeGradeBy R wt`. -/
lemma isInternal_freeGradeBy [DecidableEq ι] (wt : X → ι) :
    DirectSum.IsInternal (freeGradeBy R wt) :=
  (FreeAlgebra.basisFreeMonoid R X).isInternal_span_image_fiber
    fun w : FreeMonoid X ↦ (w.toList.map wt).sum

/-- Internal `GradedAlgebra` instance on `FreeAlgebra R X` induced by `wt : X → ι`. -/
@[instance_reducible]
noncomputable instance instGradedAlgebraFreeGradeBy [DecidableEq ι] (wt : X → ι) :
    GradedAlgebra (freeGradeBy R wt) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_freeGradeBy wt)

end FreeGrade

section EvalHomogeneous

variable {R X : Type*} [CommRing R]

private lemma evalPair_mul_mem_freeGradeBy (wt : X → ℤ) {b₁ b₂ e₀ : FreeAlgebra R X} {d₁ d₂ d : ℤ}
    (hb₁ : b₁ ∈ freeGradeBy R wt d₁) (hb₂ : b₂ ∈ freeGradeBy R wt d₂)
    (he : e₀ ∈ freeGradeBy R wt 0) (P : MvPolynomial (Fin 2) R)
    (hP : ∀ m ∈ P.support, d₁ * (m 0 : ℤ) + d₂ * (m 1 : ℤ) = d) :
    QuiverHecke.evalPair b₁ b₂ P * e₀ ∈ freeGradeBy R wt d := by
  rw [(MvPolynomial.support_sum_monomial_coeff P).symm, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [QuiverHecke.evalPair_monomial, smul_mul_assoc]; refine Submodule.smul_mem _ _ ?_
  have hdeg : m 0 • d₁ + m 1 • d₂ + 0 = d := by
    rw [nsmul_eq_mul, nsmul_eq_mul, add_zero, mul_comm _ d₁, mul_comm _ d₂]; exact hP m hm
  exact hdeg ▸ SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded (m 0) hb₁) (SetLike.pow_mem_graded (m 1) hb₂))
    he

private lemma evalTriple_mul_mem_freeGradeBy (wt : X → ℤ) {b₁ b₂ b₃ e₀ : FreeAlgebra R X}
    {d₁ d₂ d₃ d : ℤ} (hb₁ : b₁ ∈ freeGradeBy R wt d₁) (hb₂ : b₂ ∈ freeGradeBy R wt d₂)
    (hb₃ : b₃ ∈ freeGradeBy R wt d₃) (he : e₀ ∈ freeGradeBy R wt 0) (F : MvPolynomial (Fin 3) R)
    (hF : ∀ m ∈ F.support, d₁ * (m 0 : ℤ) + d₂ * (m 1 : ℤ) + d₃ * (m 2 : ℤ) = d) :
    QuiverHecke.evalTriple b₁ b₂ b₃ F * e₀ ∈ freeGradeBy R wt d := by
  rw [(MvPolynomial.support_sum_monomial_coeff F).symm, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [QuiverHecke.evalTriple_monomial, smul_mul_assoc]; refine Submodule.smul_mem _ _ ?_
  have hdeg : m 0 • d₁ + m 1 • d₂ + m 2 • d₃ + 0 = d := by
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, add_zero, mul_comm _ d₁, mul_comm _ d₂,
      mul_comm _ d₃]; exact hF m hm
  exact hdeg ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded (m 0) hb₁) (SetLike.pow_mem_graded (m 1) hb₂))
    (SetLike.pow_mem_graded (m 2) hb₃)) he

end EvalHomogeneous

section CartanPieces

variable {I : Type*} [Fintype I] [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
  (R : Type*) [CommRing R] (Q : Matrix I I (MvPolynomial (Fin 2) R)) (n : ℕ)

/-- Canonical surjective `R`-algebra map
`FreeAlgebra R (LocGen I n) →ₐ[R] PaperLib.QuiverHeckeAlgebra R Q n` factoring through
`locAlgEquiv R Q n`. -/
noncomputable def fromLocFreeAlgHom : FreeAlgebra R (LocGen I n) →ₐ[R] QuiverHeckeAlgebra R Q n :=
  (locAlgEquiv R Q n).toAlgHom.comp (RingQuot.mkAlgHom R (LocRel R Q n))

/-- Definitional unfolding of `fromLocFreeAlgHom R Q n`. -/
lemma fromLocFreeAlgHom_def :
    fromLocFreeAlgHom R Q n =
      (locAlgEquiv R Q n).toAlgHom.comp (RingQuot.mkAlgHom R (LocRel R Q n)) := (rfl)

/-- Image of a free localized weight idempotent under `fromLocFreeAlgHom R Q n`. -/
@[simp, grind =] lemma fromLocFreeAlgHom_ι_e {n : ℕ} (i : Fin n → I) :
    fromLocFreeAlgHom R Q n (FreeAlgebra.ι R (LocGen.e i)) = e R Q i := locAlgEquiv_mk_e R Q n i

/-- Image of a free localized dot generator under `fromLocFreeAlgHom R Q n`. -/
@[simp, grind =] lemma fromLocFreeAlgHom_ι_y {n : ℕ} (k : Fin n) (i : Fin n → I) :
    fromLocFreeAlgHom R Q n (FreeAlgebra.ι R (LocGen.y k i)) = y R Q k * e R Q i :=
  locAlgEquiv_mk_y R Q n k i

/-- Image of a free localized crossing generator under `fromLocFreeAlgHom R Q n`. -/
@[simp, grind =] lemma fromLocFreeAlgHom_ι_psi {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) :
    fromLocFreeAlgHom R Q n (FreeAlgebra.ι R (LocGen.psi r i)) = psi R Q r * e R Q i :=
  locAlgEquiv_mk_psi R Q n r i

/-- Surjectivity of `fromLocFreeAlgHom R Q n`. -/
lemma fromLocFreeAlgHom_surjective : Function.Surjective (fromLocFreeAlgHom R Q n) :=
  (locAlgEquiv R Q n).surjective.comp (RingQuot.mkAlgHom_surjective R (LocRel R Q n))

private lemma ker_fromLocFreeAlgHom :
    RingHom.ker (fromLocFreeAlgHom R Q n) = RingHom.ker (RingQuot.mkAlgHom R (LocRel R Q n)) := by
  ext x; simp only [RingHom.mem_ker, fromLocFreeAlgHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    Function.comp_apply, map_eq_zero_iff (locAlgEquiv R Q n) (locAlgEquiv R Q n).injective]

/-- Homogeneous degree-`d` submodule `PaperLib.QuiverHeckeAlgebra.cartanGrading A R Q n d` of
`PaperLib.QuiverHeckeAlgebra R Q n` induced by a symmetrizable Cartan datum `A`. -/
noncomputable def cartanGrading (d : ℤ) : Submodule R (QuiverHeckeAlgebra R Q n) :=
  (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ) d).map (fromLocFreeAlgHom R Q n).toLinearMap

/-- Definitional unfolding of `cartanGrading A R Q n d`. -/
lemma cartanGrading_def (d : ℤ) : cartanGrading A R Q n d =
    (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ) d).map
      (fromLocFreeAlgHom R Q n).toLinearMap := (rfl)

/-- Multiplicative graded-monoid structure on `PaperLib.QuiverHeckeAlgebra.cartanGrading A R Q n`.
-/
noncomputable instance instGradedMonoidCartanGrading :
    SetLike.GradedMonoid (cartanGrading A R Q n) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (fromLocFreeAlgHom R Q n)⟩
  mul_mem _ _ _ _ := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul (fromLocFreeAlgHom R Q n) a b⟩

/-- Every weight idempotent `e R Q i` is homogeneous of Cartan degree `0`. -/
theorem e_mem_cartanGrading {n : ℕ} (i : Fin n → I) : e R Q i ∈ cartanGrading A R Q n 0 :=
  ⟨FreeAlgebra.ι R (LocGen.e i), ι_mem_freeGradeBy (LocGen.cartanDeg A) (.e i),
    locAlgEquiv_mk_e R Q n i⟩

/-- Every localized dot `y R Q k * e R Q i` is homogeneous of Cartan degree `2 * d_{i_k}`. -/
theorem y_mul_e_mem_cartanGrading {n : ℕ} (k : Fin n) (i : Fin n → I) :
    y R Q k * e R Q i ∈ cartanGrading A R Q n (2 * (A.symmetrizer (i k) : ℤ)) :=
  ⟨FreeAlgebra.ι R (LocGen.y k i), ι_mem_freeGradeBy (LocGen.cartanDeg A) (.y k i),
    locAlgEquiv_mk_y R Q n k i⟩

/-- Every localized crossing `psi R Q r * e R Q i` is homogeneous of Cartan degree
`-d_{i_r} * a_{i_r, i_{r+1}}`. -/
theorem psi_mul_e_mem_cartanGrading {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) :
    psi R Q r * e R Q i ∈ cartanGrading A R Q n
      (-(A.symmetrizer (i (TauCeti.BraidGroup.strand r)) : ℤ) *
        A.cartan (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) :=
  ⟨FreeAlgebra.ι R (LocGen.psi r i), ι_mem_freeGradeBy (LocGen.cartanDeg A) (.psi r i),
    locAlgEquiv_mk_psi R Q n r i⟩

end CartanPieces

section CartanQuotient

section LocRelHelpers

private lemma distant_transposition_strand {n : ℕ} {r t : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) :
    TauCeti.BraidGroup.transposition t (TauCeti.BraidGroup.strand r) =
      TauCeti.BraidGroup.strand r ∧
    TauCeti.BraidGroup.transposition t (TauCeti.BraidGroup.strandSucc r) =
      TauCeti.BraidGroup.strandSucc r := by
  have hnd := TauCeti.BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rw [TauCeti.BraidGroup.transposition_eq_swap]
  exact ⟨Equiv.swap_apply_of_ne_of_ne hnd.1.2.1 hnd.1.2.2,
    Equiv.swap_apply_of_ne_of_ne hnd.2.1.1 hnd.2.1.2⟩

private lemma locRel_psi_comm_isHomogeneousElem {I : Type*} (A : TauCeti.SymmetrizableDatum I)
    (R : Type*) [CommRing R] (n : ℕ) {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) (i : Fin n → I) :
    SetLike.IsHomogeneousElem (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ))
      (FreeAlgebra.ι R (LocGen.psi r
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition t) i)) *
        FreeAlgebra.ι R (LocGen.psi t i) -
        FreeAlgebra.ι R (LocGen.psi t
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
          FreeAlgebra.ι R (LocGen.psi r i)) := by
  have hι := ι_mem_freeGradeBy (R := R) (LocGen.cartanDeg A : LocGen I n → ℤ)
  have htr := distant_transposition_strand hrt; have htt := distant_transposition_strand hrt.symm
  have hd1 : LocGen.cartanDeg A
      (.psi r (QuiverHecke.permAct (TauCeti.BraidGroup.transposition t) i)) =
      LocGen.cartanDeg A (.psi r i) := by
    simp only [LocGen.cartanDeg_psi, QuiverHecke.permAct_transposition_apply, htr.1, htr.2]
  have hd2 : LocGen.cartanDeg A
      (.psi t (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) =
      LocGen.cartanDeg A (.psi t i) := by
    simp only [LocGen.cartanDeg_psi, QuiverHecke.permAct_transposition_apply, htt.1, htt.2]
  have hm2 := SetLike.mul_mem_graded (hd2 ▸ hι _) (hι (.psi r i)); rw [add_comm] at hm2
  exact ⟨_, Submodule.sub_mem _ (SetLike.mul_mem_graded (hd1 ▸ hι _) (hι (.psi t i))) hm2⟩

private lemma locRel_psi_sq_isHomogeneousElem {I : Type*} (A : TauCeti.SymmetrizableDatum I)
    (R : Type*) [CommRing R] (Q : Matrix I I (MvPolynomial (Fin 2) R))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap R).toRingHom Q]
    [QuiverHecke.IsCartanHomogeneous A Q] (n : ℕ) (r : Fin (n - 1)) (i : Fin n → I) :
    SetLike.IsHomogeneousElem (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ))
      (FreeAlgebra.ι R (LocGen.psi r
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
        FreeAlgebra.ι R (LocGen.psi r i) -
        QuiverHecke.evalPair (FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.strand r) i))
          (FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.strandSucc r) i))
          (Q (i (TauCeti.BraidGroup.strand r)) (i (TauCeti.BraidGroup.strandSucc r))) *
          FreeAlgebra.ι R (LocGen.e i)) := by
  have hι := ι_mem_freeGradeBy (R := R) (LocGen.cartanDeg A : LocGen I n → ℤ)
  let ir := i (TauCeti.BraidGroup.strand r); let ir1 := i (TauCeti.BraidGroup.strandSucc r)
  let deg : ℤ := -2 * (A.symmetrizer ir : ℤ) * A.cartan ir ir1
  have hdeg : LocGen.cartanDeg A
      (.psi r (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) +
      LocGen.cartanDeg A (.psi r i) = deg := by
    simp only [LocGen.cartanDeg_psi, QuiverHecke.permAct_transposition_apply,
      TauCeti.BraidGroup.transposition_apply_strand,
      TauCeti.BraidGroup.transposition_apply_strandSucc, deg, ir, ir1]
    have hs := A.symmetrizes ir ir1; linarith
  refine ⟨deg, Submodule.sub_mem _ (hdeg ▸ SetLike.mul_mem_graded (hι _) (hι _)) ?_⟩
  by_cases hir : ir = ir1
  · change QuiverHecke.evalPair _ _ (Q ir ir1) * _ ∈ _
    rw [hir, NilHecke.IsParameterMatrix.apply_self (QuiverHecke.varSwap R).toRingHom Q ir1,
      map_zero, zero_mul]
    exact Submodule.zero_mem _
  · exact evalPair_mul_mem_freeGradeBy (LocGen.cartanDeg A)
      (hι (.y (TauCeti.BraidGroup.strand r) i)) (hι (.y (TauCeti.BraidGroup.strandSucc r) i))
      (hι (.e i)) (Q ir ir1) fun m hm ↦
        QuiverHecke.IsCartanHomogeneous.homogeneous_offDiag (A := A) (Q := Q) ir ir1 hir m hm

variable {I : Type*} [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
  (R : Type*) [CommRing R] (Q : Matrix I I (MvPolynomial (Fin 2) R))
  [NilHecke.IsParameterMatrix (QuiverHecke.varSwap R).toRingHom Q]
  [QuiverHecke.IsCartanHomogeneous A Q] (n : ℕ)

private lemma locRel_psi_y_isHomogeneousElem (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
    SetLike.IsHomogeneousElem (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ))
      ((FreeAlgebra.ι R (LocGen.psi r i) * FreeAlgebra.ι R (LocGen.y k i) -
          FreeAlgebra.ι R (LocGen.y (TauCeti.BraidGroup.transposition r k)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) *
            FreeAlgebra.ι R (LocGen.psi r i)) -
        if i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r) then
          (if k = TauCeti.BraidGroup.strand r then -FreeAlgebra.ι R (LocGen.e i)
            else if k = TauCeti.BraidGroup.strandSucc r then FreeAlgebra.ι R (LocGen.e i) else 0)
        else 0) := by
  have hι := ι_mem_freeGradeBy (R := R) (LocGen.cartanDeg A : LocGen I n → ℤ)
  let deg := LocGen.cartanDeg A (.psi r i) + LocGen.cartanDeg A (.y k i)
  have hd2 : LocGen.cartanDeg A (.y (TauCeti.BraidGroup.transposition r k)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i)) +
      LocGen.cartanDeg A (.psi r i) = deg := by
    have hinv : TauCeti.BraidGroup.transposition r (TauCeti.BraidGroup.transposition r k) = k := by
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
        congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ k) (TauCeti.BraidGroup.transposition_mul_self r)
    simp only [deg, LocGen.cartanDeg_y, LocGen.cartanDeg_psi,
      QuiverHecke.permAct_transposition_apply, hinv, add_comm]
  refine ⟨deg, Submodule.sub_mem _ (Submodule.sub_mem _
    (SetLike.mul_mem_graded (hι (.psi r i)) (hι (.y k i)))
    (hd2 ▸ SetLike.mul_mem_graded (hι _) (hι _))) ?_⟩
  split_ifs with hiseq hk0 hk1
  · have h0 : deg = 0 := by
      subst hk0; simp only [deg, LocGen.cartanDeg_psi, LocGen.cartanDeg_y, ← hiseq, A.diag]; ring
    rw [h0]; exact Submodule.neg_mem _ (hι (.e i))
  · have h0 : deg = 0 := by
      subst hk1; simp only [deg, LocGen.cartanDeg_psi, LocGen.cartanDeg_y, hiseq, A.diag]; ring
    rw [h0]; exact hι (.e i)
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

private lemma locRel_psi_braid_isHomogeneousElem (r : Fin (n - 2)) (i : Fin n → I) :
    SetLike.IsHomogeneousElem (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ))
      ((FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
              (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
                i))) *
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
              i)) * FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r) i) -
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
              (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
                i))) *
          FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidRightIdx r)
            (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
              i)) * FreeAlgebra.ι R (LocGen.psi (QuiverHecke.braidLeftIdx r) i)) -
        if i (QuiverHecke.braidStrand0 r) = i (QuiverHecke.braidStrand2 r) then
          QuiverHecke.evalTriple (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand0 r) i))
            (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand1 r) i))
            (FreeAlgebra.ι R (LocGen.y (QuiverHecke.braidStrand2 r) i))
            (QuiverHecke.braidDiffMatrix Q (i (QuiverHecke.braidStrand0 r))
              (i (QuiverHecke.braidStrand1 r))) * FreeAlgebra.ι R (LocGen.e i) else 0) := by
  have hι := ι_mem_freeGradeBy (R := R) (LocGen.cartanDeg A : LocGen I n → ℤ)
  let k₀ := QuiverHecke.braidStrand0 r; let k₁ := QuiverHecke.braidStrand1 r
  let k₂ := QuiverHecke.braidStrand2 r
  let deg : ℤ := -(A.symmetrizer (i k₀) : ℤ) * A.cartan (i k₀) (i k₁) -
    (A.symmetrizer (i k₀) : ℤ) * A.cartan (i k₀) (i k₂) -
    (A.symmetrizer (i k₁) : ℤ) * A.cartan (i k₁) (i k₂)
  have htr0_2 : TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r) k₂ = k₂ := by
    rw [TauCeti.BraidGroup.transposition_eq_swap, QuiverHecke.strand_braidLeftIdx,
      QuiverHecke.strandSucc_braidLeftIdx]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [k₂, Fin.ext_iff]) (by simp [k₂, Fin.ext_iff])
  have htr1_0 : TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r) k₀ = k₀ := by
    rw [TauCeti.BraidGroup.transposition_eq_swap, QuiverHecke.strand_braidRightIdx,
      QuiverHecke.strandSucc_braidRightIdx]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [k₀, Fin.ext_iff]) (by simp [k₀, Fin.ext_iff])
  have htr0_0 : TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r) k₀ = k₁ := by
    dsimp only [k₀, k₁]; rw [← QuiverHecke.strand_braidLeftIdx,
      TauCeti.BraidGroup.transposition_apply_strand, QuiverHecke.strandSucc_braidLeftIdx]
  have htr0_1 : TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r) k₁ = k₀ := by
    dsimp only [k₀, k₁]; rw [← QuiverHecke.strandSucc_braidLeftIdx,
      TauCeti.BraidGroup.transposition_apply_strandSucc, QuiverHecke.strand_braidLeftIdx]
  have htr1_1 : TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r) k₁ = k₂ := by
    dsimp only [k₁, k₂]; rw [← QuiverHecke.strand_braidRightIdx,
      TauCeti.BraidGroup.transposition_apply_strand, QuiverHecke.strandSucc_braidRightIdx]
  have htr1_2 : TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r) k₂ = k₁ := by
    dsimp only [k₁, k₂]; rw [← QuiverHecke.strandSucc_braidRightIdx,
      TauCeti.BraidGroup.transposition_apply_strandSucc, QuiverHecke.strand_braidRightIdx]
  have hd1 : LocGen.cartanDeg A (.psi (QuiverHecke.braidRightIdx r)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
            i))) + LocGen.cartanDeg A (.psi (QuiverHecke.braidLeftIdx r)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r)) i)) +
      LocGen.cartanDeg A (.psi (QuiverHecke.braidRightIdx r) i) = deg := by
    simp only [LocGen.cartanDeg_psi, QuiverHecke.permAct_transposition_apply,
      QuiverHecke.strand_braidLeftIdx, QuiverHecke.strandSucc_braidLeftIdx,
      QuiverHecke.strand_braidRightIdx, QuiverHecke.strandSucc_braidRightIdx]
    dsimp only [k₀, k₁, k₂] at htr0_1 htr1_0 htr0_2 htr1_2 htr1_1 deg
    rw [htr0_1, htr1_0, htr0_2, htr1_2, htr1_1]; ring
  have hd2 : LocGen.cartanDeg A (.psi (QuiverHecke.braidLeftIdx r)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidRightIdx r))
          (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r))
            i))) + LocGen.cartanDeg A (.psi (QuiverHecke.braidRightIdx r)
        (QuiverHecke.permAct (TauCeti.BraidGroup.transposition (QuiverHecke.braidLeftIdx r)) i)) +
      LocGen.cartanDeg A (.psi (QuiverHecke.braidLeftIdx r) i) = deg := by
    simp only [LocGen.cartanDeg_psi, QuiverHecke.permAct_transposition_apply,
      QuiverHecke.strand_braidLeftIdx, QuiverHecke.strandSucc_braidLeftIdx,
      QuiverHecke.strand_braidRightIdx, QuiverHecke.strandSucc_braidRightIdx]
    dsimp only [k₀, k₁, k₂] at htr1_0 htr0_0 htr1_1 htr0_2 htr0_1 deg
    rw [htr1_0, htr0_0, htr1_1, htr0_2, htr0_1]; ring
  refine ⟨deg, Submodule.sub_mem _ (Submodule.sub_mem _
    (hd1 ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded (hι _) (hι _)) (hι _))
    (hd2 ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded (hι _) (hι _)) (hι _))) ?_⟩
  split_ifs with hi02
  · by_cases hi01 : i k₀ = i k₁
    · change QuiverHecke.evalTriple _ _ _ (QuiverHecke.braidDiffMatrix Q (i k₀) (i k₁)) * _ ∈ _
      rw [hi01, QuiverHecke.braidDiffMatrix_diag Q (i k₁), map_zero, zero_mul]
      exact Submodule.zero_mem _
    · have hdeg_eq : deg = -2 * (A.symmetrizer (i k₀) : ℤ) * A.cartan (i k₀) (i k₁) -
          2 * (A.symmetrizer (i k₀) : ℤ) := by
        have hs := A.symmetrizes (i k₁) (i k₀)
        dsimp only [deg, k₀, k₂] at hi02 ⊢; rw [← hi02, A.diag]; linarith
      rw [hdeg_eq]
      refine evalTriple_mul_mem_freeGradeBy (LocGen.cartanDeg A) (hι (.y k₀ i)) (hι (.y k₁ i))
        (hι (.y k₂ i)) (hι (.e i)) _ fun m hm ↦ ?_
      simp only [LocGen.cartanDeg_y]; dsimp only [k₀, k₂] at hi02 ⊢; rw [← hi02]
      exact QuiverHecke.braidDiffMatrix_support_degree A Q hi01 hm
  · exact Submodule.zero_mem _

end LocRelHelpers

section LocRelDescent

variable {I : Type*} [Fintype I] [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
  (R : Type*) [CommRing R] (Q : Matrix I I (MvPolynomial (Fin 2) R))
  [NilHecke.IsParameterMatrix (QuiverHecke.varSwap R).toRingHom Q]
  [QuiverHecke.IsCartanHomogeneous A Q] (n : ℕ)

private lemma locRel_sub_isHomogeneousElem {a b : FreeAlgebra R (LocGen I n)}
    (hab : LocRel R Q n a b) :
    SetLike.IsHomogeneousElem (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ)) (a - b) := by
  have hι := ι_mem_freeGradeBy (R := R) (LocGen.cartanDeg A : LocGen I n → ℤ)
  rcases hab with _ | ⟨i, j⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, l, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ |
      ⟨r, k, i⟩ | ⟨r, i⟩ | ⟨r, t, hrt, i⟩ | ⟨r, i⟩
  · exact ⟨0, Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ hι (.e i))
      SetLike.GradedOne.one_mem⟩
  · refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · have hm := SetLike.mul_mem_graded (hι (.e i)) (hι (.e j))
      rwa [LocGen.cartanDeg_e, LocGen.cartanDeg_e, add_zero] at hm
    · split_ifs
      · exact hι (.e i)
      · exact Submodule.zero_mem _
  · have hm := SetLike.mul_mem_graded (hι (.e i)) (hι (.y k i))
    rw [LocGen.cartanDeg_e, zero_add] at hm; exact ⟨_, Submodule.sub_mem _ hm (hι (.y k i))⟩
  · have hm := SetLike.mul_mem_graded (hι (.y k i)) (hι (.e i))
    rw [LocGen.cartanDeg_e, add_zero] at hm; exact ⟨_, Submodule.sub_mem _ hm (hι (.y k i))⟩
  · have hm2 := SetLike.mul_mem_graded (hι (.y l i)) (hι (.y k i)); rw [add_comm] at hm2
    exact ⟨_, Submodule.sub_mem _ (SetLike.mul_mem_graded (hι (.y k i)) (hι (.y l i))) hm2⟩
  · have hm := SetLike.mul_mem_graded
      (hι (.e (QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i))) (hι (.psi r i))
    rw [LocGen.cartanDeg_e, zero_add] at hm; exact ⟨_, Submodule.sub_mem _ hm (hι (.psi r i))⟩
  · have hm := SetLike.mul_mem_graded (hι (.psi r i)) (hι (.e i))
    rw [LocGen.cartanDeg_e, add_zero] at hm; exact ⟨_, Submodule.sub_mem _ hm (hι (.psi r i))⟩
  · exact locRel_psi_y_isHomogeneousElem A R n r k i
  · exact locRel_psi_sq_isHomogeneousElem A R Q n r i
  · exact locRel_psi_comm_isHomogeneousElem A R n hrt i
  · exact locRel_psi_braid_isHomogeneousElem A R Q n r i

/-- Under `[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]` and
`[PaperLib.QuiverHecke.IsCartanHomogeneous A Q]`, the kernel of `RingQuot.mkAlgHom R (LocRel R Q n)`
is homogeneous for `LocGen.cartanDeg A`. -/
theorem isHomogeneous_ker_locMkAlgHom :
    (RingHom.ker (RingQuot.mkAlgHom R (LocRel R Q n))).IsHomogeneous
      (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ)) :=
  RingQuot.isHomogeneous_ker_mkAlgHom _ (LocRel R Q n)
    fun _ _ hab ↦ locRel_sub_isHomogeneousElem A R Q n hab

/-- Internal direct-sum decomposition of `PaperLib.QuiverHeckeAlgebra R Q n` by
`PaperLib.QuiverHeckeAlgebra.cartanGrading A R Q n`. -/
theorem isInternal_cartanGrading : DirectSum.IsInternal (cartanGrading A R Q n) := by
  refine TauCeti.GradedAlgebra.isInternal_map
    (freeGradeBy R (LocGen.cartanDeg A : LocGen I n → ℤ)) (fromLocFreeAlgHom R Q n)
    (fromLocFreeAlgHom_surjective R Q n) ?_
  rw [ker_fromLocFreeAlgHom]; exact isHomogeneous_ker_locMkAlgHom A R Q n

/-- Internal Cartan `ℤ`-graded `R`-algebra structure on `PaperLib.QuiverHeckeAlgebra R Q n` when
`[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]` and
`[PaperLib.QuiverHecke.IsCartanHomogeneous A Q]`. -/
@[instance_reducible]
noncomputable instance instGradedAlgebraCartanGrading :
    GradedAlgebra (cartanGrading A R Q n) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_cartanGrading A R Q n)

end LocRelDescent

end CartanQuotient

/-- Concrete type `A₂` Cartan-grading witness over `ℤ`: on residue word `(0, 1) : Fin 2 → Fin 2`,
the localized crossing `psi ℤ (typeA2ParameterMatrix ℤ) 0 * e ℤ (typeA2ParameterMatrix ℤ) (0, 1)`
lies in Cartan degree `1`. -/
theorem psi_mul_e_typeA2_mem_cartanGrading :
    psi ℤ (QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1) *
        e ℤ (QuiverHecke.typeA2ParameterMatrix ℤ) (Fin.cons 0 (Fin.cons 1 finZeroElim)) ∈
      cartanGrading QuiverHecke.typeA2Symmetrizable ℤ
        (QuiverHecke.typeA2ParameterMatrix ℤ) 2 1 := by
  let w : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 1 finZeroElim)
  have h := psi_mul_e_mem_cartanGrading QuiverHecke.typeA2Symmetrizable ℤ
    (QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1) w
  have hs0 : TauCeti.BraidGroup.strand (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hs1 : TauCeti.BraidGroup.strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  have hdeg : -(QuiverHecke.typeA2Symmetrizable.symmetrizer
      (w (TauCeti.BraidGroup.strand (0 : Fin 1))) : ℤ) *
      QuiverHecke.typeA2Symmetrizable.cartan (w (TauCeti.BraidGroup.strand (0 : Fin 1)))
        (w (TauCeti.BraidGroup.strandSucc (0 : Fin 1))) = 1 := by
    rw [hs0, hs1]; simp [w, QuiverHecke.typeA2Symmetrizable_cartan, CartanMatrix.A]
  rwa [hdeg] at h

/-- Over `[Nontrivial R]` and `[Unique I]`, the degree-`0` Cartan-graded piece
`cartanGrading A R 0 n 0` is nontrivial for every symmetrizable datum `A` and every `n : ℕ`. -/
theorem nontrivial_cartanGrading_zero_singleVertex {I : Type*} [Fintype I] [DecidableEq I]
    [Unique I] (A : TauCeti.SymmetrizableDatum I) (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) :
    Nontrivial (cartanGrading A R (0 : Matrix I I (MvPolynomial (Fin 2) R)) n 0) := by
  have := nontrivial_singleVertex R I n
  refine ⟨⟨⟨1, SetLike.GradedOne.one_mem⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩

end CartanGrading

end LocalizedGrading

end PaperLib.QuiverHeckeAlgebra
