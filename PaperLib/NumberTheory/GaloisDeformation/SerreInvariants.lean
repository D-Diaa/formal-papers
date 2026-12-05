module

public import PaperLib.NumberTheory.GaloisRepresentation.ArtinConductor
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.Ideal.RamificationGroup

import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.RootsOfUnity.Complex
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.ModularityLifting.SerreModularity.BaseCases
import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Sharpness
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Serre Invariants, Odd 2D Brauer–Nesbitt, Prime-to-$p$ Conductor, and Level-Lowering Modularity

In `PaperLib.NumberTheory.GaloisDeformation.SerreInvariants`, under standard Lean axioms, we
develop representation-theoretic, cyclotomic, and ramification invariants together with the strong
(level-lowering) form of Serre's modularity conjecture (Ribet 1990; Mazur–Ribet–Diamond; Edixhoven
1992; Khare–Wintenberger 2009; Kisin 2009).

## Main definitions

- `PaperLib.Matrix.GeneralLinearGroup.IsUpperTriangularWithDiag`: upper-triangular form with
  prescribed diagonal characters for $2$-dimensional representations.
- `PaperLib.Matrix.GeneralLinearGroup.HasSemisimplificationGL2`: equivalence of $2$-dimensional
  semisimplifications over a commutative ring.
- `PaperLib.Matrix.GeneralLinearGroup.gl2Representation`: linear `Representation` attached to a
  $\mathrm{GL}_2$ homomorphism.
- `PaperLib.Matrix.GeneralLinearGroup.localSerreExponent`,
  `PaperLib.Matrix.GeneralLinearGroup.serreConductor`: canonical local Artin–Serre conductor
  exponents and the prime-to-$p$ Serre conductor $N(\rho)$.
- `PaperLib.Matrix.GeneralLinearGroup.IsModularModPAt`: pinned level-$N$, weight-$w$ modularity
  modulo $p$.

## Main results

- **Semisimplification and odd 2D Brauer–Nesbitt**:
  `PaperLib.Matrix.GeneralLinearGroup.HasSemisimplificationGL2.trace_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.HasSemisimplificationGL2.det_eq`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_conj_diag_one_neg_one_of_sq_eq_one_det_neg_one`,
  `PaperLib.Matrix.GeneralLinearGroup.areConjugate_of_isOdd_of_trace_eq`.
- **Cyclotomic complex conjugation parity**:
  `PaperLib.AlgebraicClosure.archimedeanConj_rootOfUnity_eq_inv`,
  `PaperLib.AlgebraicClosure.card_rootsOfUnity_algebraicClosure_rat`,
  `PaperLib.AlgebraicClosure.modularCyclotomicCharacter_archimedeanConj_eq_neg_one`.
- **Serre prime-to-$p$ conductor and level-$1$ vanishing**:
  `PaperLib.Matrix.GeneralLinearGroup.localSerreExponent_eq_artinConductorNum_div`,
  `PaperLib.Matrix.GeneralLinearGroup.localSerreExponent_eq_zero_of_unramified`,
  `PaperLib.Matrix.GeneralLinearGroup.serreConductor_pos`,
  `PaperLib.Matrix.GeneralLinearGroup.coprime_serreConductor`,
  `PaperLib.HeckeRing.GL2.isEmpty_newform_one_of_odd_or_lt_twelve`,
  `PaperLib.Matrix.GeneralLinearGroup.not_isModularModPAt_level_one_of_odd_or_lt_twelve`.
- **Conductor-level Serre modularity and corollaries**:
  `PaperLib.Matrix.GeneralLinearGroup.serre_modularity_at_conductor`,
  `PaperLib.Matrix.GeneralLinearGroup.serre_modularity_level_one_of_unramified_away_from_p`,
  `PaperLib.Matrix.GeneralLinearGroup.IsModularModPAt.toIsModularModP`,
  `PaperLib.Matrix.GeneralLinearGroup.isModularModPAt_conjRep_iff`,
  `PaperLib.Matrix.GeneralLinearGroup.IsModularModPAt.map`.

## References

- J.-P. Serre, *Sur les représentations modulaires de degré $2$ de
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Duke Math. J. **54** (1987), no. 1,
  179–230 (DOI: `10.1215/S0012-7094-87-05413-5`).
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. **100** (1990), no. 2, 431–476
  (DOI: `10.1007/BF01231195`).
- B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. **109**
  (1992), no. 3, 563–594 (DOI: `10.1007/BF01232041`).
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. **178**
  (2009), no. 3, 485–504 (DOI: `10.1007/s00222-009-0205-7`).
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. **178**
  (2009), no. 3, 505–586 (DOI: `10.1007/s00222-009-0206-6`).
- M. Kisin, *The Fontaine–Mazur conjecture for $\mathrm{GL}_2$*, J. Amer. Math. Soc. **22**
  (2009), no. 3, 641–690 (DOI: `10.1090/S0894-0347-09-00628-6`).

## Tags

Serre modularity, Serre conductor, Artin conductor, Brauer-Nesbitt, Galois representations,
level lowering
-/

public section

open scoped MatrixGroups NumberField

universe u

/-! ### Under standard Lean axioms, odd 2D Brauer–Nesbitt and semisimplification -/

namespace PaperLib.Matrix.GeneralLinearGroup
open _root_.Matrix _root_.Matrix.GeneralLinearGroup

section Semisimplification
variable {G R : Type*} [Group G] [CommRing R]

/-- $\rho : G \to \mathrm{GL}_2(R)$ is *upper-triangular with diagonal characters* $\chi_1, \chi_2$
if conjugate in $\mathrm{GL}_2(R)$ to $\begin{pmatrix} \chi_1 & * \\ 0 & \chi_2 \end{pmatrix}$. -/
def IsUpperTriangularWithDiag (ρ : G →* GL (Fin 2) R) (χ₁ χ₂ : G →* Rˣ) : Prop :=
  ∃ u : GL (Fin 2) R, ∀ g : G, (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) ∧
    (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R)

/-- Definitional unfolding of `IsUpperTriangularWithDiag`. -/
theorem isUpperTriangularWithDiag_def (ρ : G →* GL (Fin 2) R) (χ₁ χ₂ : G →* Rˣ) :
    IsUpperTriangularWithDiag ρ χ₁ χ₂ = (∃ u : GL (Fin 2) R, ∀ g : G,
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) ∧
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R)) := (rfl)

/-- Equivalence characterization of `IsUpperTriangularWithDiag`. -/
@[grind =]
theorem isUpperTriangularWithDiag_iff {ρ : G →* GL (Fin 2) R} {χ₁ χ₂ : G →* Rˣ} :
    IsUpperTriangularWithDiag ρ χ₁ χ₂ ↔ ∃ u : GL (Fin 2) R, ∀ g : G,
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 = (χ₁ g : R) ∧
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      (conjRep u ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 = (χ₂ g : R) := Iff.rfl

/-- `IsUpperTriangularWithDiag` is invariant under matrix conjugation `conjRep`. -/
theorem isUpperTriangularWithDiag_conjRep_iff (v : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R)
    (χ₁ χ₂ : G →* Rˣ) :
    IsUpperTriangularWithDiag (conjRep v ρ) χ₁ χ₂ ↔ IsUpperTriangularWithDiag ρ χ₁ χ₂ :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u * v, fun g ↦ by simpa [conjRep_mul] using hu g⟩,
   fun ⟨u, hu⟩ ↦ ⟨u * v⁻¹, fun g ↦ by
    rw [← conjRep_mul, mul_assoc, inv_mul_cancel, mul_one]; exact hu g⟩⟩

/-- $\rho_1, \rho_2 : G \to \mathrm{GL}_2(R)$ have the same *semisimplification* if they are
conjugate in $\mathrm{GL}_2(R)$ or both admit upper-triangular forms with the same unordered pair
of diagonal characters $\{\chi_1, \chi_2\}$. -/
def HasSemisimplificationGL2 (ρ₁ ρ₂ : G →* GL (Fin 2) R) : Prop :=
  (∃ u : GL (Fin 2) R, ρ₂ = conjRep u ρ₁) ∨
    ∃ χ₁ χ₂ : G →* Rˣ, IsUpperTriangularWithDiag ρ₁ χ₁ χ₂ ∧
      (IsUpperTriangularWithDiag ρ₂ χ₁ χ₂ ∨ IsUpperTriangularWithDiag ρ₂ χ₂ χ₁)

/-- Definitional unfolding of `HasSemisimplificationGL2`. -/
theorem hasSemisimplificationGL2_def (ρ₁ ρ₂ : G →* GL (Fin 2) R) :
    HasSemisimplificationGL2 ρ₁ ρ₂ = ((∃ u : GL (Fin 2) R, ρ₂ = conjRep u ρ₁) ∨
      ∃ χ₁ χ₂ : G →* Rˣ, IsUpperTriangularWithDiag ρ₁ χ₁ χ₂ ∧
        (IsUpperTriangularWithDiag ρ₂ χ₁ χ₂ ∨ IsUpperTriangularWithDiag ρ₂ χ₂ χ₁)) := (rfl)

/-- Equivalence characterization of `HasSemisimplificationGL2`. -/
@[grind =]
theorem hasSemisimplificationGL2_iff {ρ₁ ρ₂ : G →* GL (Fin 2) R} :
    HasSemisimplificationGL2 ρ₁ ρ₂ ↔ (∃ u : GL (Fin 2) R, ρ₂ = conjRep u ρ₁) ∨
      ∃ χ₁ χ₂ : G →* Rˣ, IsUpperTriangularWithDiag ρ₁ χ₁ χ₂ ∧
        (IsUpperTriangularWithDiag ρ₂ χ₁ χ₂ ∨ IsUpperTriangularWithDiag ρ₂ χ₂ χ₁) := Iff.rfl

/-- `HasSemisimplificationGL2` is reflexive. -/
theorem HasSemisimplificationGL2.refl (ρ : G →* GL (Fin 2) R) : HasSemisimplificationGL2 ρ ρ :=
  Or.inl ⟨1, (conjRep_one ρ).symm⟩

/-- `HasSemisimplificationGL2` is symmetric. -/
theorem HasSemisimplificationGL2.symm {ρ₁ ρ₂ : G →* GL (Fin 2) R}
    (h : HasSemisimplificationGL2 ρ₁ ρ₂) : HasSemisimplificationGL2 ρ₂ ρ₁ := by
  rcases h with ⟨u, hu⟩ | ⟨χ₁, χ₂, h₁, h₂ | h₂⟩
  · exact Or.inl ⟨u⁻¹, by rw [hu, ← conjRep_mul, inv_mul_cancel, conjRep_one]⟩
  · exact Or.inr ⟨χ₁, χ₂, h₂, Or.inl h₁⟩
  · exact Or.inr ⟨χ₂, χ₁, h₂, Or.inr h₁⟩

/-- Representations with the same semisimplification have equal traces at every element. -/
theorem HasSemisimplificationGL2.trace_eq {ρ₁ ρ₂ : G →* GL (Fin 2) R}
    (h : HasSemisimplificationGL2 ρ₁ ρ₂) (g : G) :
    ((ρ₁ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      ((ρ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace := by
  rcases h with ⟨u, rfl⟩ | ⟨_, _, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩ | ⟨u₂, hu₂⟩⟩
  · exact (trace_conjRep_apply u ρ₁ g).symm
  · rcases hu₁ g with ⟨h100, _, h111⟩; rcases hu₂ g with ⟨h200, _, h211⟩
    rw [← trace_conjRep_apply u₁ ρ₁ g, ← trace_conjRep_apply u₂ ρ₂ g,
      Matrix.trace_fin_two, Matrix.trace_fin_two, h100, h111, h200, h211]
  · rcases hu₁ g with ⟨h100, _, h111⟩; rcases hu₂ g with ⟨h200, _, h211⟩
    rw [← trace_conjRep_apply u₁ ρ₁ g, ← trace_conjRep_apply u₂ ρ₂ g,
      Matrix.trace_fin_two, Matrix.trace_fin_two, h100, h111, h200, h211, add_comm]

/-- Representations with the same semisimplification have equal determinants at every element. -/
theorem HasSemisimplificationGL2.det_eq {ρ₁ ρ₂ : G →* GL (Fin 2) R}
    (h : HasSemisimplificationGL2 ρ₁ ρ₂) (g : G) :
    ((ρ₁ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det =
      ((ρ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det := by
  rcases h with ⟨u, rfl⟩ | ⟨_, _, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩ | ⟨u₂, hu₂⟩⟩
  · exact (det_conjRep_apply u ρ₁ g).symm
  · rcases hu₁ g with ⟨h100, h110, h111⟩; rcases hu₂ g with ⟨h200, h210, h211⟩
    rw [← det_conjRep_apply u₁ ρ₁ g, ← det_conjRep_apply u₂ ρ₂ g,
      Matrix.det_fin_two, Matrix.det_fin_two, h100, h110, h111, h200, h210, h211]; ring
  · rcases hu₁ g with ⟨h100, h110, h111⟩; rcases hu₂ g with ⟨h200, h210, h211⟩
    rw [← det_conjRep_apply u₁ ρ₁ g, ← det_conjRep_apply u₂ ρ₂ g,
      Matrix.det_fin_two, Matrix.det_fin_two, h100, h110, h111, h200, h210, h211]; ring

/-- Under standard Lean axioms, witness on `ZMod 3`: the trivial representation of `(ZMod 3)ˣ` is
upper-triangular with diagonal `(1, 1)`, whereas `(id, 1)` does not match its diagonal, and
`HasSemisimplificationGL2` separates representations of distinct traces. -/
theorem exists_isUpperTriangularWithDiag_and_not_hasSemisimplificationGL2_zmod_three :
    IsUpperTriangularWithDiag (1 : (ZMod 3)ˣ →* GL (Fin 2) (ZMod 3)) 1 1 ∧
      ¬ IsUpperTriangularWithDiag (1 : (ZMod 3)ˣ →* GL (Fin 2) (ZMod 3))
          (MonoidHom.id (ZMod 3)ˣ) 1 ∧
      ¬ HasSemisimplificationGL2 (1 : (ZMod 3)ˣ →* GL (Fin 2) (ZMod 3))
          ((Units.map (Matrix.scalar (Fin 2)).toMonoidHom).comp (MonoidHom.id (ZMod 3)ˣ)) := by
  refine ⟨⟨1, fun g ↦ by simp [conjRep_one]⟩, fun ⟨u, hu⟩ ↦ ?_, fun hss ↦ ?_⟩
  · have h := (hu (-1 : (ZMod 3)ˣ)).1
    rw [conjRep_apply] at h
    have h1 : ((u * 1 * u⁻¹ : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = 1 := by
      simp
    have hne : (1 : ZMod 3) ≠ (-1 : ZMod 3) := by decide
    exact hne (h1.symm.trans h)
  · have htr := hss.trace_eq (-1 : (ZMod 3)ˣ)
    have h1 : (((1 : (ZMod 3)ˣ →* GL (Fin 2) (ZMod 3)) (-1) : GL (Fin 2) (ZMod 3)) :
        Matrix (Fin 2) (Fin 2) (ZMod 3)).trace = 2 := by simp
    have h2 : ((((Units.map (Matrix.scalar (Fin 2)).toMonoidHom).comp (MonoidHom.id (ZMod 3)ˣ))
        (-1) : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace = 1 := by
      simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.CompTriple.comp_eq, Units.map_neg, map_one,
        Units.val_neg, Units.val_one, trace_neg, trace_one, Fintype.card_fin, Nat.cast_ofNat]
      decide
    have hne : (2 : ZMod 3) ≠ (1 : ZMod 3) := by decide
    exact hne (h1.symm.trans (htr.trans h2))
end Semisimplification

section OddBrauerNesbitt
private lemma mul_self_eq_one_entries {k : Type*} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    (hM : M * M = 1) :
    (M 0 0 * M 0 0 + M 0 1 * M 1 0 = 1) ∧ (M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0) ∧
      (M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0) ∧ (M 1 0 * M 0 1 + M 1 1 * M 1 1 = 1) :=
  ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM 0) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM 0) 1,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM 1) 0,
   by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM 1) 1⟩

private lemma exists_fixed_vec_of_sq_eq_one_of_trace_eq_zero {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {M : Matrix (Fin 2) (Fin 2) k} (hMsq : M * M = 1)
    (htr : M 0 0 + M 1 1 = 0) : ∃ v : Fin 2 → k, v ≠ 0 ∧ M.mulVec v = v := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_self_eq_one_entries hMsq
  by_cases h1 : M 0 0 + 1 ≠ 0 ∨ M 1 0 ≠ 0
  · refine ⟨![M 0 0 + 1, M 1 0], fun h0 ↦
      h1.elim (fun ha ↦ ha (congrFun h0 0)) (fun hc ↦ hc (congrFun h0 1)), ?_⟩
    ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      first | linear_combination h00 | linear_combination h10
  · have hd1 : M 1 1 + 1 = 2 := by linear_combination htr - not_ne_iff.mp (not_or.mp h1).1
    refine ⟨![M 0 1, M 1 1 + 1], fun h0 ↦ h2 (by simpa [hd1] using congrFun h0 1), ?_⟩
    ext i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      first | linear_combination h01 | linear_combination h11

/-- Over a field $k$ of characteristic $\ne 2$, every involution $M \in \mathrm{GL}_2(k)$ with
$M^2 = 1$ and $\det M = -1$ is conjugate to $\mathrm{diag}(1, -1)$ (`oddReflectionGL2 k`). -/
theorem exists_conj_diag_one_neg_one_of_sq_eq_one_det_neg_one {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (M : GL (Fin 2) k) (hsq : M ^ 2 = 1)
    (hdet : ((M : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = -1) :
    ∃ u : GL (Fin 2) k, u * M * u⁻¹ = oddReflectionGL2 k := by
  let A : Matrix (Fin 2) (Fin 2) k := M
  have hAsq : A * A = 1 := congrArg Units.val (by simpa [sq] using hsq)
  obtain ⟨h00, h01, h10, h11⟩ := mul_self_eq_one_entries hAsq
  have hdet0 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by simpa [A, Matrix.det_fin_two] using hdet
  have htr : A 0 0 + A 1 1 = 0 := by
    by_cases hb : A 0 1 = 0
    · by_cases hc : A 1 0 = 0
      · exact sq_eq_zero_iff.mp (by
          rw [hb, hc] at h00 h11 hdet0; linear_combination h00 + h11 + 2 * hdet0)
      · exact mul_right_cancel₀ hc (by linear_combination h10)
    · exact mul_left_cancel₀ hb (by linear_combination h01)
  obtain ⟨vp, hvp_ne, hvp⟩ := exists_fixed_vec_of_sq_eq_one_of_trace_eq_zero h2 hAsq htr
  obtain ⟨vm, hvm_ne, hvm0⟩ := exists_fixed_vec_of_sq_eq_one_of_trace_eq_zero (M := -A) h2
    (by rw [neg_mul_neg, hAsq]) (by simp only [Matrix.neg_apply]; linear_combination -htr)
  have hvm : A.mulVec vm = -vm := by rwa [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hvm0
  let Q : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j ↦ if j = 0 then vp i else vm i
  have hAQ : A * Q = Q * (oddReflectionGL2 k : Matrix (Fin 2) (Fin 2) k) := by
    rw [oddReflectionGL2_def]
    ext i j; fin_cases i <;> fin_cases j <;> first
      | simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          using congrFun hvp 0
      | simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          using congrFun hvm 0
      | simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          using congrFun hvp 1
      | simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          using congrFun hvm 1
  have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
    rw [Matrix.det_fin_two] at h0
    have hdep : ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ a • vp + b • vm = 0 := by
      by_cases hw0 : vm 0 = 0
      · have hw1 : vm 1 ≠ 0 := fun h1 ↦ hvm_ne (by ext i; fin_cases i <;> simp [hw0, h1])
        have hv0 : vp 0 = 0 := by simp [Q, hw0] at h0; exact h0.resolve_right hw1
        exact ⟨vm 1, -vp 1, Or.inl hw1, by ext i; fin_cases i <;> simp [hv0, hw0]; ring⟩
      · exact ⟨vm 0, -vp 0, Or.inl hw0, by
          ext i; fin_cases i <;> [ (simp; ring); (simp [Q] at h0; simp; linear_combination -h0) ]⟩
    rcases hdep with ⟨a, b, hab, hsum⟩
    have hact := congrArg A.mulVec hsum
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hvp, hvm,
      Matrix.mulVec_zero, smul_neg] at hact
    have ha0 : a • vp = 0 := by
      ext i; have h1 := congrFun hsum i; have h2' := congrFun hact i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at h1 h2' ⊢
      exact mul_left_cancel₀ h2 (by linear_combination h1 + h2')
    exact hab.elim (fun ha ↦ hvp_ne ((smul_eq_zero.mp ha0).resolve_left ha))
      (fun hb ↦ hvm_ne ((smul_eq_zero.mp (by rwa [ha0, zero_add] at hsum)).resolve_left hb))
  let Qu : GL (Fin 2) k := mk'' Q (isUnit_iff_ne_zero.mpr hdetQ)
  refine ⟨Qu⁻¹, Units.ext ?_⟩
  have hQinv : ((Qu⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * Q = 1 :=
    congrArg Units.val (inv_mul_cancel Qu)
  calc ((Qu⁻¹ * M * (Qu⁻¹)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
      = ((Qu⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * (A * Q) := by
          rw [inv_inv, Units.val_mul, Units.val_mul, Matrix.mul_assoc]; rfl
    _ = _ := by rw [hAQ, ← Matrix.mul_assoc, hQinv, Matrix.one_mul]

private lemma conj_diag_scale_offdiag {G k : Type*} [Group G] [Field k]
    {σ₁ σ₂ : G →* GL (Fin 2) k}
    (hdiag : ∀ g, (σ₁ g : Matrix (Fin 2) (Fin 2) k) 0 0 = (σ₂ g : Matrix (Fin 2) (Fin 2) k) 0 0 ∧
      (σ₁ g : Matrix (Fin 2) (Fin 2) k) 1 1 = (σ₂ g : Matrix (Fin 2) (Fin 2) k) 1 1)
    (hoff : ∀ g h, (σ₁ g : Matrix (Fin 2) (Fin 2) k) 0 1 * (σ₁ h : Matrix (Fin 2) (Fin 2) k) 1 0 =
      (σ₂ g : Matrix (Fin 2) (Fin 2) k) 0 1 * (σ₂ h : Matrix (Fin 2) (Fin 2) k) 1 0)
    {g₀ h₀ : G} (hg₀ : (σ₁ g₀ : Matrix (Fin 2) (Fin 2) k) 0 1 ≠ 0)
    (hh₀ : (σ₁ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) : ∃ u : GL (Fin 2) k, σ₂ = conjRep u σ₁ := by
  have hc₂_ne : (σ₂ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 :=
    right_ne_zero_of_mul (by rw [← hoff g₀ h₀]; exact mul_ne_zero hg₀ hh₀)
  let r : k := (σ₁ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0 / (σ₂ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0
  have hr_ne : r ≠ 0 := div_ne_zero hh₀ hc₂_ne
  refine ⟨⟨Matrix.diagonal ![r, 1], Matrix.diagonal ![r⁻¹, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [hr_ne],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [hr_ne]⟩, ?_⟩
  ext g i j; symm
  change (Matrix.diagonal ![r, 1] * (σ₁ g : Matrix (Fin 2) (Fin 2) k) *
    Matrix.diagonal ![r⁻¹, 1]) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
  · rw [(hdiag g).1, mul_right_comm, mul_inv_cancel₀ hr_ne, one_mul]
  · dsimp [r]; rw [div_mul_eq_mul_div, div_eq_iff hc₂_ne]; linear_combination hoff g h₀
  · have hcross := mul_left_cancel₀ hg₀ (show (σ₁ g₀ : Matrix (Fin 2) (Fin 2) k) 0 1 *
        ((σ₁ g : Matrix (Fin 2) (Fin 2) k) 1 0 * (σ₂ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0) =
        (σ₁ g₀ : Matrix (Fin 2) (Fin 2) k) 0 1 *
          ((σ₂ g : Matrix (Fin 2) (Fin 2) k) 1 0 * (σ₁ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0) by
        linear_combination (σ₂ h₀ : Matrix (Fin 2) (Fin 2) k) 1 0 * hoff g₀ g -
          (σ₂ g : Matrix (Fin 2) (Fin 2) k) 1 0 * hoff g₀ h₀)
    dsimp [r]; rw [inv_div, mul_div_assoc', div_eq_iff hh₀]; exact hcross
  · exact (hdiag g).2

private lemma exists_offdiag_ne_zero_of_no_invariant_line {G k : Type*} [Group G] [Field k]
    {ρ : G →* GL (Fin 2) k}
    (hirr : ∀ W : Submodule k (Fin 2 → k), Module.finrank k W = 1 →
      ¬ ∀ g : G, ∀ v ∈ W, ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *ᵥ v ∈ W)
    (P : GL (Fin 2) k) {i j : Fin 2} (hij : i ≠ j) :
    ∃ g : G, (conjRep P ρ g : Matrix (Fin 2) (Fin 2) k) j i ≠ 0 := by
  let σ := conjRep P ρ; change ∃ g : G, (σ g : Matrix (Fin 2) (Fin 2) k) j i ≠ 0
  by_contra! hall0
  let Pinv : Matrix (Fin 2) (Fin 2) k := (P⁻¹ : GL (Fin 2) k)
  let v : Fin 2 → k := Pinv.mulVec (Pi.single i 1)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h := congrArg (P : Matrix (Fin 2) (Fin 2) k).mulVec hv0
    rw [Matrix.mulVec_mulVec, show (P : Matrix (Fin 2) (Fin 2) k) * Pinv = 1 from
      congrArg Units.val (mul_inv_cancel P), Matrix.one_mulVec, Matrix.mulVec_zero] at h
    simpa using congrFun h i
  refine hirr (Submodule.span k {v}) (finrank_span_singleton hv_ne) fun g w hw ↦ ?_
  rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨a * (σ g : Matrix (Fin 2) (Fin 2) k) i i, ?_⟩
  have hact : (ρ g : Matrix (Fin 2) (Fin 2) k) * Pinv = Pinv * (σ g : Matrix (Fin 2) (Fin 2) k) :=
    congrArg Units.val (show ρ g * P⁻¹ = P⁻¹ * (P * ρ g * P⁻¹) by group)
  have he : (σ g : Matrix (Fin 2) (Fin 2) k).mulVec (Pi.single i 1) =
      (σ g : Matrix (Fin 2) (Fin 2) k) i i • Pi.single i 1 := by
    ext x; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy]) (by simp)]
    by_cases hxi : x = i
    · subst hxi; simp
    · have hxj : x = j := by fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all
      subst hxj; simp [hij.symm, hall0 g]
  symm; dsimp [v]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hact, ← Matrix.mulVec_mulVec, he,
    Matrix.mulVec_smul, smul_smul, mul_comm]

/-- **Odd $2$-dimensional Brauer–Nesbitt theorem in characteristic $\ne 2$**: if $c^2 = 1$,
$\det \rho_1(c) = \det \rho_2(c) = -1$, $\mathrm{Tr}(\rho_1(g)) = \mathrm{Tr}(\rho_2(g))$ for
all $g \in G$, and $\rho_1$ has no $1$-dimensional $G$-invariant $k$-subspace of $k^2$, then
$\rho_1$ and $\rho_2$ are conjugate in $\mathrm{GL}_2(k)$. -/
theorem areConjugate_of_isOdd_of_trace_eq {G k : Type*} [Group G] [Field k]
    (h2 : (2 : k) ≠ 0) {c : G} (hc : c ^ 2 = 1) {ρ₁ ρ₂ : G →* GL (Fin 2) k}
    (hodd₁ : ((ρ₁ c : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = -1)
    (hodd₂ : ((ρ₂ c : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = -1)
    (hirr : ∀ W : Submodule k (Fin 2 → k), Module.finrank k W = 1 →
      ¬ ∀ g : G, ∀ v ∈ W, ((ρ₁ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *ᵥ v ∈ W)
    (htr : ∀ g : G, ((ρ₁ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
      ((ρ₂ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace) :
    ∃ u : GL (Fin 2) k, ρ₂ = conjRep u ρ₁ := by
  obtain ⟨P₁, hP₁⟩ := exists_conj_diag_one_neg_one_of_sq_eq_one_det_neg_one h2 (ρ₁ c)
    (by rw [← map_pow, hc, map_one]) hodd₁
  obtain ⟨P₂, hP₂⟩ := exists_conj_diag_one_neg_one_of_sq_eq_one_det_neg_one h2 (ρ₂ c)
    (by rw [← map_pow, hc, map_one]) hodd₂
  let σ₁ := conjRep P₁ ρ₁; let σ₂ := conjRep P₂ ρ₂
  have htrσ : ∀ g, ((σ₁ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
      ((σ₂ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace := fun g ↦ by
    rw [trace_conjRep_apply, trace_conjRep_apply, htr g]
  have hdiag : ∀ g, (σ₁ g : Matrix (Fin 2) (Fin 2) k) 0 0 = (σ₂ g : Matrix (Fin 2) (Fin 2) k) 0 0 ∧
      (σ₁ g : Matrix (Fin 2) (Fin 2) k) 1 1 = (σ₂ g : Matrix (Fin 2) (Fin 2) k) 1 1 := fun g ↦ by
    have ht1 := htrσ g; have ht2 := htrσ (c * g)
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at ht1
    rw [show (σ₁ (c * g) : Matrix (Fin 2) (Fin 2) k) =
        (oddReflectionGL2 k : Matrix (Fin 2) (Fin 2) k) * (σ₁ g : Matrix (Fin 2) (Fin 2) k) by
        rw [map_mul, Units.val_mul, show σ₁ c = oddReflectionGL2 k from hP₁],
      show (σ₂ (c * g) : Matrix (Fin 2) (Fin 2) k) =
        (oddReflectionGL2 k : Matrix (Fin 2) (Fin 2) k) * (σ₂ g : Matrix (Fin 2) (Fin 2) k) by
        rw [map_mul, Units.val_mul, show σ₂ c = oddReflectionGL2 k from hP₂],
      Matrix.trace_fin_two, Matrix.trace_fin_two] at ht2
    simp only [oddReflectionGL2_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add,
      neg_mul] at ht2
    exact ⟨mul_left_cancel₀ h2 (by linear_combination ht1 + ht2),
      mul_left_cancel₀ h2 (by linear_combination ht1 - ht2)⟩
  have hoff : ∀ g h, (σ₁ g : Matrix (Fin 2) (Fin 2) k) 0 1 * (σ₁ h : Matrix (Fin 2) (Fin 2) k) 1 0 =
      (σ₂ g : Matrix (Fin 2) (Fin 2) k) 0 1 * (σ₂ h : Matrix (Fin 2) (Fin 2) k) 1 0 := fun g h ↦ by
    have hgh1 := (hdiag (g * h)).1
    simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, (hdiag g).1,
      (hdiag h).1] at hgh1
    linear_combination hgh1
  obtain ⟨h₀, hh₀⟩ :=
    exists_offdiag_ne_zero_of_no_invariant_line hirr P₁ (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨g₀, hg₀⟩ :=
    exists_offdiag_ne_zero_of_no_invariant_line hirr P₁ (by decide : (1 : Fin 2) ≠ 0)
  obtain ⟨S, hS⟩ := conj_diag_scale_offdiag hdiag hoff hg₀ hh₀
  refine ⟨P₂⁻¹ * S * P₁, ?_⟩
  have h1 : conjRep P₂ ρ₂ = conjRep (S * P₁) ρ₁ := by rwa [conjRep_mul]
  have h2' := congrArg (conjRep P₂⁻¹) h1
  rwa [← conjRep_mul, inv_mul_cancel, conjRep_one, ← conjRep_mul, ← mul_assoc] at h2'

/-- Absolute irreducibility on `⊤` implies irreducibility over the base field $k$. -/
theorem IsAbsIrreducibleOnSubgroup.not_exists_invariant_line {G : Type*} [Group G] {k : Type u}
    [Field k] {ρ : G →* GL (Fin 2) k} (hirr : IsAbsIrreducibleOnSubgroup (⊤ : Subgroup G) ρ)
    (W : Submodule k (Fin 2 → k)) (hW : Module.finrank k W = 1) :
    ¬ ∀ g : G, ∀ v ∈ W, ((ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *ᵥ v ∈ W :=
  fun hinvar ↦ hirr k W hW fun g _ v hv ↦ by simpa using hinvar g v hv
end OddBrauerNesbitt
end PaperLib.Matrix.GeneralLinearGroup

/-! ### Under standard Lean axioms, mod-$n$ cyclotomic character at archimedean complex
conjugation -/

namespace PaperLib.AlgebraicClosure
open _root_.AlgebraicClosure

/-- Every archimedean complex conjugation sends every $n$-th root of unity ($n \ne 0$) to its
inverse. -/
theorem archimedeanConj_rootOfUnity_eq_inv
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hc : IsArchimedeanConj c)
    {n : ℕ} (hn : n ≠ 0) {ζ : AlgebraicClosure ℚ} (hζ : ζ ^ n = 1) : c ζ = ζ⁻¹ := by
  rcases hc with ⟨ι, hι⟩
  have hnorm : Complex.normSq (ι ζ) = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn).mp (by
      rw [← map_pow, ← map_pow, hζ, map_one, map_one])
  exact eq_inv_of_mul_eq_one_left (ι.injective <| by
    rw [map_mul, hι ζ, map_one, mul_comm, Complex.mul_conj, hnorm, Complex.ofReal_one])

/-- For every positive $n$, $\overline{\mathbb{Q}}$ has exactly $n$ $n$-th roots of unity. -/
theorem card_rootsOfUnity_algebraicClosure_rat (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n (AlgebraicClosure ℚ)) = n := by
  have hprimC := Complex.isPrimitiveRoot_exp n NeZero.out
  let ζ₀ : algebraicClosure ℚ ℂ := ⟨Complex.exp (2 * Real.pi * Complex.I / n),
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 NeZero.out, by simp [hprimC.pow_eq_one]⟩⟩
  have hprim0 : IsPrimitiveRoot ζ₀ n := IsPrimitiveRoot.of_map_of_injective
    (f := (algebraicClosure ℚ ℂ).val.toRingHom) hprimC (algebraicClosure ℚ ℂ).val.injective
  exact (hprim0.map_of_injective
    (IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)).symm.injective
    ).card_rootsOfUnity

/-- Every archimedean complex conjugation evaluates the mod-$n$ cyclotomic character to $-1$. -/
theorem modularCyclotomicCharacter_archimedeanConj_eq_neg_one {n : ℕ} [NeZero n]
    (hn : Nat.card {x // x ∈ rootsOfUnity n (AlgebraicClosure ℚ)} = n)
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hc : IsArchimedeanConj c) :
    modularCyclotomicCharacter (AlgebraicClosure ℚ) hn c.toRingEquiv = -1 := by
  apply Units.ext; symm
  apply modularCyclotomicCharacter.unique (AlgebraicClosure ℚ) hn c.toRingEquiv
  intro t ht
  have htpow : ((t : AlgebraicClosure ℚ) ^ n) = 1 :=
    congrArg Units.val ((mem_rootsOfUnity n t).mp ht)
  have hct := archimedeanConj_rootOfUnity_eq_inv hc (NeZero.ne n) htpow
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change c (t : AlgebraicClosure ℚ) = (t : AlgebraicClosure ℚ) ^ _
    rw [Units.val_neg, Units.val_one, ZMod.val_neg_one m, hct]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, htpow])).symm

end PaperLib.AlgebraicClosure

/-! ### Under standard Lean axioms, canonical prime-to-$p$ Serre conductor $N(\bar\rho)$ -/

namespace PaperLib.Matrix.GeneralLinearGroup
open _root_.Matrix _root_.Matrix.GeneralLinearGroup

section SerreConductor
open scoped Pointwise
variable {k : Type*} [Field k]

/-- The canonical $2$-dimensional linear representation on `Fin 2 → k` associated with a matrix
representation $\rho : G \to \mathrm{GL}_2(k)$. -/
def gl2Representation {G : Type*} [Group G] (ρ : G →* GL (Fin 2) k) :
    Representation k G (Fin 2 → k) where
  toFun g := Matrix.mulVecLin (ρ g : Matrix (Fin 2) (Fin 2) k)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp

/-- Evaluation formula for `PaperLib.Matrix.GeneralLinearGroup.gl2Representation`. -/
@[simp]
theorem gl2Representation_apply {G : Type*} [Group G] (ρ : G →* GL (Fin 2) k) (g : G)
    (v : Fin 2 → k) : gl2Representation ρ g v = (ρ g : Matrix (Fin 2) (Fin 2) k).mulVec v := by
  rw [gl2Representation]; rfl

private noncomputable def toRepresentationConjEquiv {G : Type*} [Group G] (u : GL (Fin 2) k)
    (ρ : G →* GL (Fin 2) k) : (gl2Representation ρ).Equiv (gl2Representation (conjRep u ρ)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.mulVecLin (u : Matrix (Fin 2) (Fin 2) k))
      (Matrix.mulVecLin ((u⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k))
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul u u⁻¹, mul_inv_cancel, Units.val_one,
            Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul u⁻¹ u, inv_mul_cancel, Units.val_one,
            Matrix.mulVecLin_one])
    isIntertwining' := fun g ↦ by
      change Matrix.mulVecLin (u : Matrix (Fin 2) (Fin 2) k) ∘ₗ
          Matrix.mulVecLin (ρ g : Matrix (Fin 2) (Fin 2) k) =
        Matrix.mulVecLin ((conjRep u ρ g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) ∘ₗ
          Matrix.mulVecLin (u : Matrix (Fin 2) (Fin 2) k)
      simp only [← Matrix.mulVecLin_mul, conjRep_apply, Units.val_mul, Matrix.mul_assoc]
      rw [← Units.val_mul u⁻¹ u, inv_mul_cancel, Units.val_one, Matrix.mul_one] }

private lemma invariantCodim_map_conj {G : Type*} [Group G] (ρ : Representation k G (Fin 2 → k))
    (H : Subgroup G) (σ : G) :
    Representation.invariantCodim (H.map (MulAut.conj σ).toMonoidHom) ρ =
      Representation.invariantCodim H ρ := by
  have heq : Module.finrank k
        (Representation.invariants (ρ.comp (H.map (MulAut.conj σ).toMonoidHom).subtype)) =
      Module.finrank k (Representation.invariants (ρ.comp H.subtype)) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨ρ σ⁻¹ v.1, fun h ↦ ?_⟩
        invFun := fun v ↦ ⟨ρ σ v.1, fun g ↦ ?_⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        left_inv := fun v ↦ Subtype.ext (by
          change (ρ σ * ρ σ⁻¹) v.1 = v.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
        right_inv := fun v ↦ Subtype.ext (by
          change (ρ σ⁻¹ * ρ σ) v.1 = v.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl) }
    · have hmem : σ * (h : G) * σ⁻¹ ∈ H.map (MulAut.conj σ).toMonoidHom :=
        ⟨h.1, h.2, rfl⟩
      have hv := v.2 ⟨σ * (h : G) * σ⁻¹, hmem⟩
      change ρ h.1 (ρ σ⁻¹ v.1) = ρ σ⁻¹ v.1
      have : (ρ h.1 * ρ σ⁻¹) v.1 = (ρ σ⁻¹ * ρ (σ * h.1 * σ⁻¹)) v.1 := by
        rw [← map_mul, ← map_mul]; congr 2; group
      exact this.trans (congrArg (ρ σ⁻¹) hv)
    · obtain ⟨h, hh, hg⟩ := g.2
      have hv := v.2 ⟨h, hh⟩
      change ρ g.1 (ρ σ v.1) = ρ σ v.1
      have hge : g.1 = σ * h * σ⁻¹ := hg.symm
      have : (ρ g.1 * ρ σ) v.1 = (ρ σ * ρ h) v.1 := by
        rw [← map_mul, ← map_mul, hge]; congr 2; group
      exact this.trans (congrArg (ρ σ) hv)
  rw [Representation.invariantCodim_def, Representation.invariantCodim_def, heq]

private lemma finiteDimensional_fixedField_of_isOpen
    {H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)}
    (hopen : IsOpen (H : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :
    FiniteDimensional ℚ (IntermediateField.fixedField H) := by
  have hfix := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  have hopen' : IsOpen ((IntermediateField.fixedField H).fixingSubgroup :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by rwa [hfix]
  exact (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp hopen'

private lemma isGalois_fixedField_of_isOpen
    {H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)} [H.Normal]
    (hopen : IsOpen (H : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :
    IsGalois ℚ (IntermediateField.fixedField H) :=
  (InfiniteGalois.normal_iff_isGalois (IntermediateField.fixedField H)).mp (by
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩]; infer_instance)

private noncomputable def descendToFixedField
    (H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) [H.Normal]
    (hopen : IsOpen (H : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) (hH : H ≤ ρ.ker) :
    (IntermediateField.fixedField H ≃ₐ[ℚ] IntermediateField.fixedField H) →* GL (Fin 2) k :=
  have _ := isGalois_fixedField_of_isOpen hopen
  (QuotientGroup.lift H ρ fun _ hg ↦ hH hg).comp
    (InfiniteGalois.normalAutEquivQuotient ⟨H, H.isClosed_of_isOpen hopen⟩).symm.toMonoidHom

private lemma descendToFixedField_restrictNormal
    (H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) [H.Normal]
    (hopen : IsOpen (H : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hH : H ≤ ρ.ker) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    have _ := isGalois_fixedField_of_isOpen hopen
    descendToFixedField H hopen ρ hH
      (AlgEquiv.restrictNormal σ (IntermediateField.fixedField H)) = ρ σ := by
  have _ := isGalois_fixedField_of_isOpen hopen
  let Hc : ClosedSubgroup _ := ⟨H, H.isClosed_of_isOpen hopen⟩
  change QuotientGroup.lift H ρ (fun _ hg ↦ hH hg)
    ((InfiniteGalois.normalAutEquivQuotient Hc).symm
      (InfiniteGalois.normalAutEquivQuotient Hc (QuotientGroup.mk σ))) = ρ σ
  rw [MulEquiv.symm_apply_apply]; rfl

private lemma exists_prime_over_nat_prime (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  obtain ⟨Q, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L)
    (Ideal.span {(ℓ : ℤ)}) fun x hx ↦ by
      rw [Int.cast_eq_zero.mp (RingHom.mem_ker.mp hx)]; exact zero_mem _
  exact ⟨Q, hQp, ⟨hQu.symm⟩⟩

private noncomputable def artinExponentAtPrime {L : Type*} [Field L] [NumberField L]
    (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k) (Q : Ideal (𝓞 L)) : ℕ :=
  Representation.artinConductorNum (Q.ramificationGroup (L ≃ₐ[ℚ] L)) (gl2Representation ρL) /
    Nat.card (Q.ramificationGroup (L ≃ₐ[ℚ] L) 0)

private lemma artinExponentAtPrime_smul {L : Type*} [Field L] [NumberField L]
    (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k) (σ : L ≃ₐ[ℚ] L) (Q : Ideal (𝓞 L)) :
    artinExponentAtPrime ρL (σ • Q) = artinExponentAtPrime ρL Q := by
  have hram : ∀ i, (σ • Q).ramificationGroup (L ≃ₐ[ℚ] L) i =
      (Q.ramificationGroup (L ≃ₐ[ℚ] L) i).map (MulAut.conj σ).toMonoidHom := fun i ↦
    Ideal.ramificationGroup_smul σ Q i
  have hcard : ∀ i, Nat.card ((σ • Q).ramificationGroup (L ≃ₐ[ℚ] L) i) =
      Nat.card (Q.ramificationGroup (L ≃ₐ[ℚ] L) i) := fun i ↦ by
    rw [hram i]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj σ).injective).symm.toEquiv
  have hcodim : ∀ i, Representation.invariantCodim ((σ • Q).ramificationGroup (L ≃ₐ[ℚ] L) i)
      (gl2Representation ρL) = Representation.invariantCodim (Q.ramificationGroup (L ≃ₐ[ℚ] L) i)
      (gl2Representation ρL) := fun i ↦ by
    rw [hram i]; exact invariantCodim_map_conj (gl2Representation ρL) _ σ
  rw [artinExponentAtPrime, artinExponentAtPrime, Representation.artinConductorNum_def,
    Representation.artinConductorNum_def, hcard 0]
  congr 1
  exact finsum_congr fun i ↦ by rw [hcard i, hcodim i]

private noncomputable def localSerreExponentAux
    (H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) [H.Normal]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hH : H ≤ ρ.ker) (ℓ : ℕ) : ℕ := by
  classical
  exact if h : IsOpen (H : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧ ℓ.Prime then
    let _ := finiteDimensional_fixedField_of_isOpen h.1
    let _ := isGalois_fixedField_of_isOpen h.1
    let _ : NumberField (IntermediateField.fixedField H) := ⟨⟩
    artinExponentAtPrime (descendToFixedField H h.1 ρ hH)
      (exists_prime_over_nat_prime (IntermediateField.fixedField H) h.2).choose
  else 0

private lemma localSerreExponentAux_congr_subgroup
    {H₁ H₂ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)} [H₁.Normal] [H₂.Normal]
    (hEq : H₁ = H₂) (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (h₁ : H₁ ≤ ρ.ker) (h₂ : H₂ ≤ ρ.ker) (ℓ : ℕ) :
    localSerreExponentAux H₁ ρ h₁ ℓ = localSerreExponentAux H₂ ρ h₂ ℓ := by subst hEq; rfl

/-- The canonical local Serre conductor exponent $n(\ell, \rho) \in \mathbb{N}$ of a continuous
$\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ at a prime $\ell$,
computed on $\overline{\mathbb{Q}}^{\ker \rho}$ at any prime lying over $(\ell)$ (and $0$ when
$\ker \rho$ is not open or $\ell$ is not prime). -/
noncomputable def localSerreExponent
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) (ℓ : ℕ) : ℕ :=
  localSerreExponentAux ρ.ker ρ le_rfl ℓ

/-- `localSerreExponent ρ ℓ` vanishes whenever `ℓ` is not prime. -/
theorem localSerreExponent_eq_zero_of_not_prime
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) :
    localSerreExponent ρ ℓ = 0 := by
  classical
  rw [localSerreExponent, localSerreExponentAux, dite_eq_right (fun h ↦ hℓ h.2)]

/-- `localSerreExponent ρ ℓ` vanishes whenever `ρ.ker` is not open. -/
theorem localSerreExponent_eq_zero_of_not_isOpen
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hopen : ¬ IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) (ℓ : ℕ) :
    localSerreExponent ρ ℓ = 0 := by
  classical
  rw [localSerreExponent, localSerreExponentAux, dite_eq_right (fun h ↦ hopen h.1)]

/-- **Explicit Artin-conductor formula and prime-choice independence for `localSerreExponent`**:
for any continuous $\rho$ (`IsOpen ρ.ker`), any prime $\ell$, any prime ideal $\mathfrak{Q}$ of
$\mathcal{O}_{\overline{\mathbb{Q}}^{\ker \rho}}$ lying over $(\ell)$, and the descended
representation $\rho_L$ on $\mathrm{Gal}(\overline{\mathbb{Q}}^{\ker \rho}/\mathbb{Q})$,
`localSerreExponent ρ ℓ` equals the Artin conductor numerator divided by $|I_{\mathfrak{Q}, 0}|$. -/
theorem localSerreExponent_eq_artinConductorNum_div
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hopen : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Q : Ideal (𝓞 (IntermediateField.fixedField ρ.ker)))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (ρL : (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker) →*
      GL (Fin 2) k)
    (hρL : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (τ : IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker),
      (∀ x : IntermediateField.fixedField ρ.ker, (τ x : AlgebraicClosure ℚ) = σ x) →
      ρL τ = ρ σ) :
    localSerreExponent ρ ℓ =
      Representation.artinConductorNum
        (Q.ramificationGroup (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ]
          IntermediateField.fixedField ρ.ker))
        (gl2Representation ρL) /
        Nat.card (Q.ramificationGroup (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ]
          IntermediateField.fixedField ρ.ker) 0) := by
  classical
  have _ := finiteDimensional_fixedField_of_isOpen hopen
  have _ := isGalois_fixedField_of_isOpen hopen
  have _ : NumberField (IntermediateField.fixedField ρ.ker) := ⟨⟩
  have hdesc : descendToFixedField ρ.ker hopen ρ le_rfl = ρL := by
    ext τ : 1
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
      (F := ℚ) (K₁ := IntermediateField.fixedField ρ.ker) (E := AlgebraicClosure ℚ) τ
    exact (descendToFixedField_restrictNormal ρ.ker hopen ρ le_rfl σ).trans
      (hρL σ _ fun x ↦ AlgEquiv.restrictNormal_commutes σ _ x).symm
  rw [localSerreExponent, localSerreExponentAux, dite_eq_left ⟨hopen, hℓ⟩, hdesc]
  set Q₀ := (exists_prime_over_nat_prime (IntermediateField.fixedField ρ.ker) hℓ).choose
  have hQ₀ := (exists_prime_over_nat_prime (IntermediateField.fixedField ρ.ker) hℓ).choose_spec
  have _ : Q₀.IsPrime := hQ₀.1
  have _ : Q₀.LiesOver (Ideal.span {(ℓ : ℤ)}) := hQ₀.2
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(ℓ : ℤ)}) Q₀ Q
    (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker)
  rw [← hσ]
  exact (artinExponentAtPrime_smul ρL σ Q₀).symm

/-- `localSerreExponent ρ ℓ` vanishes whenever $\overline{\mathbb{Q}}^{\ker \rho}$ is unramified
over $(\ell)$. -/
theorem localSerreExponent_eq_zero_of_unramified
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) {ℓ : ℕ}
    (hur : Algebra.IsUnramifiedIn (𝓞 (IntermediateField.fixedField ρ.ker))
      (Ideal.span {(ℓ : ℤ)})) : localSerreExponent ρ ℓ = 0 := by
  classical
  by_cases h : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧ ℓ.Prime
  · have _ := finiteDimensional_fixedField_of_isOpen h.1
    have _ := isGalois_fixedField_of_isOpen h.1
    have _ : NumberField (IntermediateField.fixedField ρ.ker) := ⟨⟩
    have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp h.2).irreducible
    rw [localSerreExponent, localSerreExponentAux, dite_eq_left h]
    set Q₀ := (exists_prime_over_nat_prime (IntermediateField.fixedField ρ.ker) h.2).choose
    have hQ₀ := (exists_prime_over_nat_prime (IntermediateField.fixedField ρ.ker) h.2).choose_spec
    have hin : Q₀.inertia
        (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker) = ⊥ :=
      (Ideal.isUnramifiedIn_iff_forall_inertia_eq_bot
        (G := IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker)
        (Ideal.span {(ℓ : ℤ)})).mp hur Q₀ ⟨hQ₀.1, hQ₀.2⟩
    have hi : ∀ i, Q₀.ramificationGroup
        (IntermediateField.fixedField ρ.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ.ker) i = ⊥ :=
      fun i ↦ eq_bot_iff.mpr ((Ideal.ramificationGroup_le_inertia Q₀ i).trans (eq_bot_iff.mp hin))
    simp [artinExponentAtPrime, Representation.artinConductorNum_def, hi,
      Representation.invariantCodim_bot]
  · rw [localSerreExponent, localSerreExponentAux, dite_eq_right h]

/-- `localSerreExponent` is invariant under matrix conjugation `conjRep`. -/
@[simp]
theorem localSerreExponent_conjRep (u : GL (Fin 2) k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) (ℓ : ℕ) :
    localSerreExponent (conjRep u ρ) ℓ = localSerreExponent ρ ℓ := by
  classical
  have hker : (conjRep u ρ).ker = ρ.ker := by
    ext g; exact map_eq_one_iff (MulAut.conj u) (MulAut.conj u).injective
  rw [localSerreExponent, localSerreExponent,
    localSerreExponentAux_congr_subgroup hker (conjRep u ρ) le_rfl (le_of_eq hker.symm) ℓ]
  by_cases h : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧ ℓ.Prime
  · have _ := finiteDimensional_fixedField_of_isOpen h.1
    have _ := isGalois_fixedField_of_isOpen h.1
    have _ : NumberField (IntermediateField.fixedField ρ.ker) := ⟨⟩
    have hdesc : descendToFixedField ρ.ker h.1 (conjRep u ρ) (le_of_eq hker.symm) =
        conjRep u (descendToFixedField ρ.ker h.1 ρ le_rfl) := by
      ext τ : 1
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
        (F := ℚ) (K₁ := IntermediateField.fixedField ρ.ker) (E := AlgebraicClosure ℚ) τ
      change descendToFixedField ρ.ker h.1 (conjRep u ρ) (le_of_eq hker.symm)
          (AlgEquiv.restrictNormal σ (IntermediateField.fixedField ρ.ker)) =
        conjRep u (descendToFixedField ρ.ker h.1 ρ le_rfl)
          (AlgEquiv.restrictNormal σ (IntermediateField.fixedField ρ.ker))
      rw [conjRep_apply, descendToFixedField_restrictNormal, descendToFixedField_restrictNormal,
        conjRep_apply]
    rw [localSerreExponentAux, localSerreExponentAux, dite_eq_left h, dite_eq_left h, hdesc,
      artinExponentAtPrime, artinExponentAtPrime,
      (toRepresentationConjEquiv u (descendToFixedField ρ.ker h.1 ρ le_rfl)).artinConductorNum_eq]
  · rw [localSerreExponentAux, localSerreExponentAux, dite_eq_right h, dite_eq_right h]

/-- `localSerreExponent` vanishes identically for the trivial representation. -/
@[simp]
theorem localSerreExponent_one (ℓ : ℕ) :
    localSerreExponent (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) ℓ =
      0 := by
  classical
  let ρ₁ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k := 1
  change localSerreExponent ρ₁ ℓ = 0
  by_cases h : IsOpen (ρ₁.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧ ℓ.Prime
  · have _ := finiteDimensional_fixedField_of_isOpen h.1
    have _ := isGalois_fixedField_of_isOpen h.1
    have _ : NumberField (IntermediateField.fixedField ρ₁.ker) := ⟨⟩
    have h1 : descendToFixedField ρ₁.ker h.1 ρ₁ le_rfl = 1 := by
      ext τ : 1
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
        (F := ℚ) (K₁ := IntermediateField.fixedField ρ₁.ker) (E := AlgebraicClosure ℚ) τ
      exact descendToFixedField_restrictNormal ρ₁.ker h.1 ρ₁ le_rfl σ
    have htriv : gl2Representation (1 :
        (IntermediateField.fixedField ρ₁.ker ≃ₐ[ℚ] IntermediateField.fixedField ρ₁.ker) →*
          GL (Fin 2) k) = Representation.trivial k _ (Fin 2 → k) :=
      MonoidHom.ext fun _ ↦ LinearMap.ext fun v ↦ by
        simp [gl2Representation, Representation.trivial]
    rw [localSerreExponent, localSerreExponentAux, dite_eq_left h, h1]
    simp [artinExponentAtPrime, Representation.artinConductorNum_def, htriv,
      Representation.invariantCodim_trivial]
  · rw [localSerreExponent, localSerreExponentAux, dite_eq_right h]

/-- Only finitely many primes $\ell$ have nonzero `localSerreExponent ρ ℓ`. -/
theorem finite_support_localSerreExponent
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    (Function.support (localSerreExponent ρ)).Finite := by
  classical
  by_cases hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
  · have _ := finiteDimensional_fixedField_of_isOpen hcont
    have _ : NumberField (IntermediateField.fixedField ρ.ker) := ⟨⟩
    refine (NumberField.finite_ramifiedPrimes (K := IntermediateField.fixedField ρ.ker)).subset ?_
    intro ℓ hℓ; rw [Function.mem_support] at hℓ
    exact NumberField.mem_ramifiedPrimes_iff.mpr
      ⟨by_contra fun hnp ↦ hℓ (by simp [localSerreExponent, localSerreExponentAux, hnp]),
       fun hur ↦ hℓ (localSerreExponent_eq_zero_of_unramified ρ hur)⟩
  · exact Set.finite_empty.subset fun ℓ hℓ ↦
      hℓ (by simp [localSerreExponent, localSerreExponentAux, hcont])

/-- The canonical prime-to-$p$ Serre conductor
$N(\rho) = \prod_{\ell \ne p} \ell^{n(\ell, \rho)} \in \mathbb{N}$. -/
noncomputable def serreConductor (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) : ℕ :=
  ∏ᶠ ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}, ℓ.1 ^ localSerreExponent ρ ℓ.1

/-- Definitional unfolding of `serreConductor`. -/
theorem serreConductor_def (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    serreConductor p ρ =
      ∏ᶠ ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}, ℓ.1 ^ localSerreExponent ρ ℓ.1 := (rfl)

private lemma finite_mulSupport_serreConductor (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    (Function.mulSupport fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} ↦
      ℓ.1 ^ localSerreExponent ρ ℓ.1).Finite :=
  Set.Finite.of_finite_image ((finite_support_localSerreExponent ρ).subset <| by
    rintro _ ⟨⟨ℓ, _, _⟩, hmem, rfl⟩
    exact fun h0 ↦ hmem (by dsimp only; rw [h0, pow_zero])) Subtype.val_injective.injOn

/-- The prime-to-$p$ Serre conductor $N(\rho)$ is strictly positive. -/
theorem serreConductor_pos (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    0 < serreConductor p ρ := by
  rw [serreConductor_def, finprod_eq_prod _ (finite_mulSupport_serreConductor p ρ)]
  exact Finset.prod_pos fun ⟨_, hℓp, _⟩ _ ↦ pow_pos hℓp.pos _

/-- `NeZero` instance for the prime-to-$p$ Serre conductor $N(\rho)$. -/
instance neZero_serreConductor (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    NeZero (serreConductor p ρ) := ⟨(serreConductor_pos p ρ).ne'⟩

/-- For any prime $p$, the prime-to-$p$ Serre conductor $N(\rho)$ is coprime to $p$. -/
theorem coprime_serreConductor {p : ℕ} (hp : p.Prime)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    Nat.Coprime p (serreConductor p ρ) := by
  rw [hp.coprime_iff_not_dvd, serreConductor_def,
    finprod_eq_prod _ (finite_mulSupport_serreConductor p ρ)]
  intro hdvd
  rcases Prime.exists_mem_finset_dvd hp.prime hdvd with ⟨⟨ℓ, hℓp, hne⟩, _, hℓ⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hℓp).mp (hp.prime.dvd_of_dvd_pow hℓ)).symm

/-- The prime-to-$p$ Serre conductor is invariant under matrix conjugation `conjRep`. -/
@[simp]
theorem serreConductor_conjRep (p : ℕ) (u : GL (Fin 2) k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    serreConductor p (conjRep u ρ) = serreConductor p ρ := by
  simp only [serreConductor_def, localSerreExponent_conjRep]

/-- The trivial representation has Serre conductor $N(1) = 1$. -/
@[simp]
theorem serreConductor_one (p : ℕ) :
    serreConductor p (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) = 1 :=
  finprod_eq_one_of_forall_eq_one fun _ ↦ by rw [localSerreExponent_one, pow_zero]

/-- If $\overline{\mathbb{Q}}^{\ker \rho}$ is unramified at every prime $\ell \ne p$, then
$N(\rho) = 1$. -/
theorem serreConductor_eq_one_of_unramified_away_from_p {p : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (hur : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      Algebra.IsUnramifiedIn (𝓞 (IntermediateField.fixedField ρ.ker))
        (Ideal.span {(ℓ : ℤ)})) : serreConductor p ρ = 1 :=
  finprod_eq_one_of_forall_eq_one fun ⟨ℓ, hℓp, hne⟩ ↦ by
    rw [localSerreExponent_eq_zero_of_unramified ρ (hur ℓ hℓp hne), pow_zero]

end SerreConductor
end PaperLib.Matrix.GeneralLinearGroup

/-! ### Under standard Lean axioms, level-1 vanishing and pinned level-weight mod-$p$ modularity
-/

namespace PaperLib.HeckeRing.GL2

/-- There are no level-$1$ newforms of odd weight or weight strictly less than $12$, since
$S_k(\mathrm{SL}_2(\mathbb{Z})) = 0$ for odd $k$ or $k < 12$. -/
theorem isEmpty_newform_one_of_odd_or_lt_twelve {k : ℤ} (h : Odd k ∨ k < 12) :
    IsEmpty (_root_.HeckeRing.GL2.Newform 1 k) :=
  ⟨fun f ↦ f.ne_zero <|
    have _ := TauCeti.subsingleton_cuspForm_levelOne h
    (TauCeti.cuspFormGamma1OneEquiv k).injective (Subsingleton.elim _ _)⟩

end PaperLib.HeckeRing.GL2

namespace PaperLib.Matrix.GeneralLinearGroup
open _root_.Matrix _root_.Matrix.GeneralLinearGroup

section IsModularModPAt
variable {k : Type*} [Field k]

/-- $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ is *modular
modulo $p$ of level $N$ and weight $w$* if $N \ne 0$, $\gcd(p, N) = 1$, $2 \le w$, and $\rho$
factors through a finite Galois $L \subseteq \overline{\mathbb{Q}}$ matching unramifiedness and
Frobenius traces/determinants of a normalized cuspidal newform $f$ of level $N$ and weight $w$ at
every prime $\ell \nmid pN$. -/
def IsModularModPAt (p N w : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) : Prop :=
  ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ L)
    (_ : IsGalois ℚ L) (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k),
    (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ρ σ = ρL (AlgEquiv.restrictNormal σ L)) ∧
    ∃ (_ : NeZero N) (_ : p.Coprime N) (hw : 2 ≤ w) (f : _root_.HeckeRing.GL2.Newform N (w : ℤ))
      (lam : 𝓞 (TauCeti.CoefficientField f) →+* AlgebraicClosure k),
      ∀ (ℓ : ℕ), ℓ.Prime → (hℓpN : ℓ.Coprime (p * N)) →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Algebra.IsUnramifiedAt ℤ Q ∧ ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q →
            algebraMap k (AlgebraicClosure k) (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
              lam (newformCoeffInt f hw ℓ) ∧
            algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
              lam (newformCharInt f
                (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                (ℓ : AlgebraicClosure k) ^ (w - 1)

/-- Equivalence characterization of `IsModularModPAt`. -/
@[grind =]
theorem isModularModPAt_iff {p N w : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k} :
    IsModularModPAt p N w ρ ↔
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ L)
        (_ : IsGalois ℚ L) (ρL : (L ≃ₐ[ℚ] L) →* GL (Fin 2) k),
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          ρ σ = ρL (AlgEquiv.restrictNormal σ L)) ∧
        ∃ (_ : NeZero N) (_ : p.Coprime N) (hw : 2 ≤ w)
          (f : _root_.HeckeRing.GL2.Newform N (w : ℤ))
          (lam : 𝓞 (TauCeti.CoefficientField f) →+* AlgebraicClosure k),
          ∀ (ℓ : ℕ), ℓ.Prime → (hℓpN : ℓ.Coprime (p * N)) →
            ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
              Algebra.IsUnramifiedAt ℤ Q ∧ ∀ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q →
                algebraMap k (AlgebraicClosure k)
                  (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) =
                  lam (newformCoeffInt f hw ℓ) ∧
                algebraMap k (AlgebraicClosure k) ((det (ρL σ) : kˣ) : k) =
                  lam (newformCharInt f
                    (ZMod.unitOfCoprime ℓ (hℓpN.coprime_dvd_right (dvd_mul_left N p)))) *
                    (ℓ : AlgebraicClosure k) ^ (w - 1) := Iff.rfl

/-- `IsModularModP p ρ` holds iff `IsModularModPAt p N w ρ` holds for some $N, w$. -/
theorem isModularModP_iff_exists_at (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    IsModularModP p ρ ↔ ∃ N w : ℕ, IsModularModPAt p N w ρ :=
  ⟨fun ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩ ↦
      ⟨N, w, L, hfin, hgal, ρL, hfac, hN, hpN, hw, f, lam, hfrob⟩,
   fun ⟨N, w, L, hfin, hgal, ρL, hfac, hN, hpN, hw, f, lam, hfrob⟩ ↦
      ⟨L, hfin, hgal, ρL, hfac, N, hN, hpN, w, hw, f, lam, hfrob⟩⟩

/-- Pinned level-weight modularity implies `IsModularModP`. -/
theorem IsModularModPAt.toIsModularModP {p N w : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (h : IsModularModPAt p N w ρ) : IsModularModP p ρ :=
  (isModularModP_iff_exists_at p ρ).mpr ⟨N, w, h⟩

/-- Pinned level-weight modularity is invariant under matrix conjugation `conjRep`. -/
theorem IsModularModPAt.conjRep {p N w : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (h : IsModularModPAt p N w ρ) (u : GL (Fin 2) k) :
    IsModularModPAt p N w (_root_.Matrix.GeneralLinearGroup.conjRep u ρ) := by
  rcases h with ⟨L, hfin, hgal, ρL, hfac, hN, hpN, hw, f, lam, hfrob⟩
  refine ⟨L, hfin, hgal, _root_.Matrix.GeneralLinearGroup.conjRep u ρL,
    fun σ ↦ by simp [conjRep_apply, hfac σ],
    hN, hpN, hw, f, lam, fun ℓ hℓ hℓpN Q hQ hLies ↦ ?_⟩
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  refine ⟨hur, fun σ hσ ↦ ?_⟩; obtain ⟨htr, hdet⟩ := hmatch σ hσ
  exact ⟨by rw [show Matrix.trace (_root_.Matrix.GeneralLinearGroup.conjRep u ρL σ :
          Matrix (Fin 2) (Fin 2) k) = Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k) from
          trace_conjRep_apply u ρL σ]; exact htr,
         by rw [show ((det (_root_.Matrix.GeneralLinearGroup.conjRep u ρL σ) : kˣ) : k) =
          ((det (ρL σ) : kˣ) : k) from det_conjRep_apply u ρL σ]; exact hdet⟩

/-- Pinned level-weight modularity is invariant under `conjRep` in both directions. -/
theorem isModularModPAt_conjRep_iff (p N w : ℕ) (u : GL (Fin 2) k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    IsModularModPAt p N w (conjRep u ρ) ↔ IsModularModPAt p N w ρ :=
  ⟨fun h ↦ by
    have h' := h.conjRep u⁻¹; rwa [← conjRep_mul, inv_mul_cancel, conjRep_one] at h',
   fun h ↦ h.conjRep u⟩

/-- Pinned level-weight modularity is preserved by scalar extension along `φ : k →+* k'`. -/
theorem IsModularModPAt.map {k' : Type*} [Field k'] {p N w : ℕ}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k}
    (h : IsModularModPAt p N w ρ) (φ : k →+* k') :
    IsModularModPAt p N w ((_root_.Matrix.GeneralLinearGroup.map φ).comp ρ) := by
  rcases h with ⟨L, hfin, hgal, ρL, hfac, hN, hpN, hw, f, lam, hfrob⟩
  let _ : Algebra k (AlgebraicClosure k') :=
    ((algebraMap k' (AlgebraicClosure k')).comp φ).toAlgebra
  let ψ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k' :=
    IsAlgClosed.lift (R := k) (S := AlgebraicClosure k) (M := AlgebraicClosure k')
  refine ⟨L, hfin, hgal, (_root_.Matrix.GeneralLinearGroup.map φ).comp ρL,
    fun σ ↦ by simp [hfac σ], hN, hpN, hw, f, ψ.toRingHom.comp lam, fun ℓ hℓ hℓpN Q hQ hLies ↦ ?_⟩
  obtain ⟨hur, hmatch⟩ := hfrob ℓ hℓ hℓpN Q
  refine ⟨hur, fun σ hσ ↦ ?_⟩; obtain ⟨htr, hdet⟩ := hmatch σ hσ
  have hcomm : ∀ x : k,
      algebraMap k' (AlgebraicClosure k') (φ x) = ψ (algebraMap k (AlgebraicClosure k) x) :=
    fun x ↦ (ψ.commutes x).symm
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.comp_apply, show Matrix.trace
        (((_root_.Matrix.GeneralLinearGroup.map φ (ρL σ)) : GL (Fin 2) k') :
          Matrix (Fin 2) (Fin 2) k') =
        φ (Matrix.trace (ρL σ : Matrix (Fin 2) (Fin 2) k)) from
        (AddMonoidHom.map_trace φ (ρL σ : Matrix (Fin 2) (Fin 2) k)).symm, hcomm, htr]; rfl
  · rw [MonoidHom.comp_apply, show ((det (_root_.Matrix.GeneralLinearGroup.map φ (ρL σ)) : k'ˣ) :
        k') =
        φ ((det (ρL σ) : kˣ) : k) from (RingHom.map_det φ (ρL σ : Matrix (Fin 2) (Fin 2) k)).symm,
      hcomm, hdet, map_mul, map_pow, map_natCast]; rfl

/-- Under standard Lean axioms, level-$1$ modularity obstruction: no representation is modular of
level $1$ and odd
weight or weight $w < 12$. -/
theorem not_isModularModPAt_level_one_of_odd_or_lt_twelve (p : ℕ) {w : ℕ} (hw : Odd w ∨ w < 12)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    ¬ IsModularModPAt p 1 w ρ := by
  rintro ⟨_, _, _, _, _, _, _, _, f, _⟩
  exact (PaperLib.HeckeRing.GL2.isEmpty_newform_one_of_odd_or_lt_twelve
    (hw.imp (by exact_mod_cast ·) (by exact_mod_cast ·))).false f

/-- Under standard Lean axioms, level-$1$, weight-$2$ modularity obstruction. -/
theorem not_isModularModPAt_level_one_weight_two (p : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k) :
    ¬ IsModularModPAt p 1 2 ρ :=
  not_isModularModPAt_level_one_of_odd_or_lt_twelve p (Or.inr (by decide)) ρ
end IsModularModPAt

/-! ### Strong Khare–Wintenberger / Ribet level-lowering megatheorem and corollaries -/

section SerreModularityAtConductor

/-- **Strong Serre modularity / Ribet level-lowering theorem** (Ribet 1990; Mazur–Ribet–Diamond;
Edixhoven 1992; Khare–Wintenberger 2009; Kisin 2009): every continuous, totally odd, absolutely
irreducible $2$-dimensional mod-$p$ representation of
$\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ over a finite field $k$ of characteristic $p$
is modular modulo $p$ at its canonical prime-to-$p$ Serre conductor $N(\rho)$ and some $w \ge 2$.

Literature references:
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. **100** (1990), no. 2, 431–476
  (DOI: `10.1007/BF01231195`);
- B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. **109**
  (1992), no. 3, 563–594 (DOI: `10.1007/BF01232041`);
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. **178**
  (2009), no. 3, 485–504 (DOI: `10.1007/s00222-009-0205-7`), Theorem 1.2;
- C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. **178**
  (2009), no. 3, 505–586 (DOI: `10.1007/s00222-009-0206-6`), Theorem 1.2;
- M. Kisin, *The Fontaine–Mazur conjecture for $\mathrm{GL}_2$*, J. Amer. Math. Soc. **22**
  (2009), no. 3, 641–690 (DOI: `10.1090/S0894-0347-09-00628-6`);
- J.-P. Serre, *Sur les représentations modulaires de degré $2$ de
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Duke Math. J. **54** (1987), no. 1,
  179–230 (DOI: `10.1215/S0012-7094-87-05413-5`). -/
megatheorem serre_modularity_at_conductor {p : ℕ} (hp : p.Prime)
    {k : Type u} [Field k] [Finite k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    ∃ w : ℕ, 2 ≤ w ∧ IsModularModPAt p (serreConductor p ρ) w ρ

/-- **Level-$1$ modularity corollary**: if $\rho$ is continuous, totally odd, absolutely
irreducible, and unramified at every prime $\ell \ne p$, then $\rho$ is modular of level $1$
and even weight $w \ge 12$. -/
@[megatheorem_corollary]
theorem serre_modularity_level_one_of_unramified_away_from_p {p : ℕ} (hp : p.Prime)
    {k : Type u} [Field k] [Finite k] [CharP k p]
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hcont : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (hodd : IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ)
    (hirr : IsAbsIrreducibleOnSubgroup ⊤ ρ)
    (hur : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      Algebra.IsUnramifiedIn (𝓞 (IntermediateField.fixedField ρ.ker)) (Ideal.span {(ℓ : ℤ)})) :
    ∃ w : ℕ, 12 ≤ w ∧ Even w ∧ IsModularModPAt p 1 w ρ := by
  obtain ⟨w, _, hmod⟩ := serre_modularity_at_conductor hp ρ hcont hodd hirr
  rw [serreConductor_eq_one_of_unramified_away_from_p hur] at hmod
  exact ⟨w, by_contra fun hlt ↦ not_isModularModPAt_level_one_of_odd_or_lt_twelve p
      (Or.inr (Nat.lt_of_not_ge hlt)) ρ hmod,
    by_contra fun hne ↦ not_isModularModPAt_level_one_of_odd_or_lt_twelve p
      (Or.inl (Nat.not_even_iff_odd.mp hne)) ρ hmod, hmod⟩

end SerreModularityAtConductor

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

/-- Local primality witness for $5$, enabling the canonical `Field (ZMod 5)` instance in the
mod-$5$ base-case and sharpness theorems. -/
local instance instFactPrimeFiveInvariants : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Base-case (under standard Lean axioms) witness: the mod-$5$ $S_3$-representation attached to
$X^3 - 2$ satisfies all hypotheses of `serre_modularity_at_conductor`, with positive
prime-to-$5$ Serre conductor. -/
theorem exists_serre_modularity_at_conductor_hypotheses_zmod_five :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod 5),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      0 < serreConductor 5 ρ ∧ Nat.Coprime 5 (serreConductor 5 ρ) := by
  obtain ⟨ρ, hopen, hodd, hirr⟩ := exists_serre_modularity_hypotheses_zmod_five
  exact ⟨ρ, hopen, hodd, hirr, serreConductor_pos 5 ρ, coprime_serreConductor Nat.prime_five ρ⟩

/-- Sharpness (under standard Lean axioms) obstruction: in odd characteristic $p \ne 2$, no
representation with $\det \equiv 1$ satisfies `IsModularModPAt p N w ρ`. -/
theorem not_isModularModPAt_of_det_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] (N w : ℕ)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k)
    (hdet1 : ∀ σ, ((ρ σ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = 1) :
    ¬ IsModularModPAt p N w ρ :=
  fun h ↦ not_isModularModP_of_det_eq_one hp hp2 ρ hdet1 h.toIsModularModP

/-- Sharpness (under standard Lean axioms) counterexample for total oddness: the mod-$5$
$S_3$-representation attached to the totally real cubic $X^3 - 4X + 1$ (discriminant
$229 \equiv 1 \pmod 4$) is continuous and absolutely irreducible, yet even and not modular modulo
$5$ at any level $N$ and weight $w$. -/
theorem exists_even_absIrreducible_not_isModularModPAt_zmod_five :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod 5),
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ¬ IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      ∀ N w : ℕ, ¬ IsModularModPAt 5 N w ρ := by
  obtain ⟨ρ, hopen, hneodd, hirr, hnmod⟩ := exists_even_absIrreducible_not_isModularModP_zmod_five
  exact ⟨ρ, hopen, hneodd, hirr, fun _ _ h ↦ hnmod h.toIsModularModP⟩

private lemma isAbsIrreducibleOnSubgroup_map_ringEquiv {G : Type*} [Group G]
    {k₀ : Type 0} [Field k₀] {k : Type u} [Field k] (e : k₀ ≃+* k)
    {H : Subgroup G} {ρ₀ : G →* GL (Fin 2) k₀}
    (hirr : IsAbsIrreducibleOnSubgroup H ρ₀) :
    IsAbsIrreducibleOnSubgroup H
      ((_root_.Matrix.GeneralLinearGroup.map e.toRingHom).comp ρ₀) := by
  intro k' _ _ W hW hinvar
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := k') (V := W)).mp hW
  let f : k₀ →+* k' := (algebraMap k k').comp e.toRingHom
  let M : G → Matrix (Fin 2) (Fin 2) k₀ := fun h ↦ (ρ₀ h : GL (Fin 2) k₀)
  have hmap (h : G) :
      (((_root_.Matrix.GeneralLinearGroup.map e.toRingHom (ρ₀ h) : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k).map (algebraMap k k')) = (M h).map f := by
    ext i j; rfl
  have h_not_lower0 : ¬ ∀ h ∈ H, M h 1 0 = 0 := by
    intro hzero
    let e₀ : Fin 2 → k₀ := ![1, 0]
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have h00 : e₀ 0 = (0 : Fin 2 → k₀) 0 := congr_fun h0 0
      simp [e₀] at h00
    refine hirr k₀ (Submodule.span k₀ {e₀}) (finrank_span_singleton he₀) fun h hh w hw ↦ ?_
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨a * M h 0 0, ?_⟩
    ext i; fin_cases i
    · simp only [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      change a * (M h) 0 0 * 1 = (M h) 0 0 * (a * 1) + (M h) 0 1 * (a * 0)
      ring
    · simp only [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      change a * (M h) 0 0 * 0 = (M h) 1 0 * (a * 1) + (M h) 1 1 * (a * 0)
      rw [hzero h hh]; ring
  by_cases hv1 : v.1 1 = 0
  · have hv0_ne : v.1 0 ≠ 0 :=
      fun h0 ↦ hv0 (Subtype.ext (by ext i; fin_cases i <;> [exact h0; exact hv1]))
    apply h_not_lower0; intro h hh
    obtain ⟨c, hc⟩ := hspan ⟨_, hinvar h hh v.1 v.2⟩
    have hsub : c • v.1 =
        (((_root_.Matrix.GeneralLinearGroup.map e.toRingHom (ρ₀ h) : GL (Fin 2) k) :
          Matrix (Fin 2) (Fin 2) k).map (algebraMap k k')) *ᵥ v.1 :=
      congr_arg Subtype.val hc
    rw [hmap] at hsub
    have h1 := congr_fun hsub 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, hv1, Fin.isValue] at h1
    have hmul0 : f (M h 1 0) * v.1 0 = 0 := by linear_combination -h1
    exact (map_eq_zero f).mp ((mul_eq_zero.mp hmul0).resolve_right hv0_ne)
  · let α : k' := v.1 0 / v.1 1
    let w₁ : Fin 2 → k' := ![α, 1]
    have hw₁_eq : (v.1 1)⁻¹ • v.1 = w₁ := by
      ext i; fin_cases i
      · change (v.1 1)⁻¹ * v.1 0 = v.1 0 / v.1 1; rw [inv_mul_eq_div]
      · change (v.1 1)⁻¹ * v.1 1 = 1; exact inv_mul_cancel₀ hv1
    have hw₁_mem : w₁ ∈ W := hw₁_eq ▸ W.smul_mem (v.1 1)⁻¹ v.2
    have hrel : ∀ h ∈ H,
        f (M h 0 0) * α + f (M h 0 1) = (f (M h 1 0) * α + f (M h 1 1)) * α := by
      intro h hh
      obtain ⟨c, hc⟩ := hspan ⟨_, hinvar h hh w₁ hw₁_mem⟩
      have hc' : (c * v.1 1) • w₁ = (M h).map f *ᵥ w₁ := by
        have hsub : c • v.1 =
            (((_root_.Matrix.GeneralLinearGroup.map e.toRingHom (ρ₀ h) : GL (Fin 2) k) :
              Matrix (Fin 2) (Fin 2) k).map (algebraMap k k')) *ᵥ w₁ :=
          congr_arg Subtype.val hc
        rw [hmap] at hsub
        rw [mul_smul, ← hw₁_eq, smul_inv_smul₀ hv1, hw₁_eq]
        exact hsub
      have h0 := congr_fun hc' 0
      have h1 := congr_fun hc' 1
      simp only [w₁, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
      linear_combination -h0 + α * h1
    have ⟨h₀, hh₀, hm0⟩ : ∃ h₀ ∈ H, M h₀ 1 0 ≠ 0 := by
      by_contra! hall
      exact h_not_lower0 hall
    let _ : Algebra k₀ k' := f.toAlgebra
    let p : k₀ := (M h₀ 1 1 - M h₀ 0 0) / M h₀ 1 0
    let q : k₀ := -(M h₀ 0 1 / M h₀ 1 0)
    let P : Polynomial k₀ := Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q
    have h1 : (Polynomial.C p * Polynomial.X).degree <
        (Polynomial.X ^ 2 : Polynomial k₀).degree := by
      calc (Polynomial.C p * Polynomial.X).degree
          ≤ (Polynomial.C p).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
        _ < (Polynomial.X ^ 2 : Polynomial k₀).degree := by
          rw [Polynomial.degree_X_pow]; norm_cast
    have h2 : (Polynomial.C q).degree <
        (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
    have hP_monic : P.Monic := ((Polynomial.monic_X_pow 2).add_of_left h1).add_of_left h2
    have hm0' : f (M h₀ 1 0) ≠ 0 := (map_ne_zero f).mpr hm0
    have hp_mul : f (M h₀ 1 0) * f p = f (M h₀ 1 1) - f (M h₀ 0 0) := by
      dsimp [p]; rw [← map_mul, mul_div_cancel₀ _ hm0, map_sub]
    have hq_mul : f (M h₀ 1 0) * f q = -f (M h₀ 0 1) := by
      dsimp [q]; rw [← map_mul, mul_neg, mul_div_cancel₀ _ hm0, map_neg]
    have hP_aeval : Polynomial.aeval α P = 0 := by
      simp only [P, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change α ^ 2 + f p * α + f q = 0
      apply mul_left_cancel₀ hm0'
      rw [mul_zero]
      linear_combination α * hp_mul + hq_mul - hrel h₀ hh₀
    let E : IntermediateField k₀ k' := IntermediateField.adjoin k₀ {α}
    have _ : FiniteDimensional k₀ E :=
      IntermediateField.adjoin.finiteDimensional ⟨P, hP_monic, hP_aeval⟩
    let ψ : E →ₐ[k₀] AlgebraicClosure k₀ := IsAlgClosed.lift
    let αE : E := ⟨α, IntermediateField.subset_adjoin k₀ {α} rfl⟩
    let β : AlgebraicClosure k₀ := ψ αE
    let w₀ : Fin 2 → AlgebraicClosure k₀ := ![β, 1]
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ by
      have h01 : w₀ 1 = (0 : Fin 2 → AlgebraicClosure k₀) 1 := congr_fun h0 1
      simp [w₀] at h01
    refine hirr (AlgebraicClosure k₀) (Submodule.span (AlgebraicClosure k₀) {w₀})
      (finrank_span_singleton hw₀) fun h hh w hw ↦ ?_
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    have hE_eq : algebraMap k₀ E (M h 0 0) * αE + algebraMap k₀ E (M h 0 1) =
        (algebraMap k₀ E (M h 1 0) * αE + algebraMap k₀ E (M h 1 1)) * αE :=
      Subtype.ext (by
        change f (M h 0 0) * α + f (M h 0 1) = (f (M h 1 0) * α + f (M h 1 1)) * α
        exact hrel h hh)
    have hψ_eq := congrArg ψ hE_eq
    rw [map_add, map_mul, map_mul, map_add, map_mul,
      ψ.commutes, ψ.commutes, ψ.commutes, ψ.commutes] at hψ_eq
    let c₀ : AlgebraicClosure k₀ :=
      algebraMap k₀ (AlgebraicClosure k₀) (M h 1 0) * β +
        algebraMap k₀ (AlgebraicClosure k₀) (M h 1 1)
    refine Submodule.mem_span_singleton.mpr ⟨a * c₀, ?_⟩
    ext i; fin_cases i
    · dsimp only [w₀, c₀]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      change a * (algebraMap k₀ (AlgebraicClosure k₀) (M h 1 0) * β +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 1 1)) * β =
        algebraMap k₀ (AlgebraicClosure k₀) (M h 0 0) * (a * β) +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 0 1) * (a * 1)
      change algebraMap k₀ (AlgebraicClosure k₀) (M h 0 0) * β +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 0 1) =
        (algebraMap k₀ (AlgebraicClosure k₀) (M h 1 0) * β +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 1 1)) * β at hψ_eq
      linear_combination -a * hψ_eq
    · dsimp only [w₀, c₀]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      change a * (algebraMap k₀ (AlgebraicClosure k₀) (M h 1 0) * β +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 1 1)) * 1 =
        algebraMap k₀ (AlgebraicClosure k₀) (M h 1 0) * (a * β) +
          algebraMap k₀ (AlgebraicClosure k₀) (M h 1 1) * (a * 1)
      ring

/-- Unconditional joint non-vacuity of all hypotheses of `serre_modularity_at_conductor.{u}` on
`ULift.{u} (ZMod 5)` for arbitrary universe `u`, using only standard Lean axioms. -/
example :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ULift.{u} (ZMod 5)),
      Nat.Prime 5 ∧
      Finite (ULift.{u} (ZMod 5)) ∧
      CharP (ULift.{u} (ZMod 5)) 5 ∧
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      0 < serreConductor 5 ρ ∧ Nat.Coprime 5 (serreConductor 5 ρ) := by
  obtain ⟨ρ₀, hopen₀, hodd₀, hirr₀⟩ := exists_serre_modularity_hypotheses_zmod_five
  let e : ZMod 5 ≃+* ULift.{u} (ZMod 5) := (ULift.ringEquiv (R := ZMod 5)).symm
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (ULift.{u} (ZMod 5)) :=
    (_root_.Matrix.GeneralLinearGroup.map e.toRingHom).comp ρ₀
  have hker : ρ.ker = ρ₀.ker := by
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, ρ]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, map_one]⟩
    have hg' :=
      (congr_arg (_root_.Matrix.GeneralLinearGroup.map e.symm.toRingHom) hg).trans (map_one _)
    apply Units.ext
    ext i j
    have hij := congr_arg
      (fun m : GL (Fin 2) (ZMod 5) ↦ (m : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j) hg'
    simpa [Matrix.map_apply] using hij
  refine ⟨ρ, Nat.prime_five, Equiv.ulift.finite_iff.mpr inferInstance,
    (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr ?_,
    hker ▸ hopen₀, ?_, isAbsIrreducibleOnSubgroup_map_ringEquiv e hirr₀,
    serreConductor_pos 5 ρ, coprime_serreConductor Nat.prime_five ρ⟩
  · rw [← map_natCast e.toRingHom, CharP.cast_eq_zero, map_zero]
  · intro ⟨c, hc⟩
    have hdet₀ := hodd₀ ⟨c, hc⟩
    have hmap :
        (((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).map e.toRingHom).det =
          e.toRingHom ((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det :=
      (RingHom.map_det e.toRingHom _).symm
    change (((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).map
      e.toRingHom).det = -1
    rw [hmap, hdet₀, map_neg, map_one]

/-- Total-oddness sharpness on `ULift.{u} (ZMod 5)` for arbitrary universe `u`, using only standard
Lean axioms. -/
example :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ULift.{u} (ZMod 5)),
      Finite (ULift.{u} (ZMod 5)) ∧
      CharP (ULift.{u} (ZMod 5)) 5 ∧
      IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
      ¬ IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      IsAbsIrreducibleOnSubgroup
        (⊤ : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ρ ∧
      ∀ N w : ℕ, ¬ IsModularModPAt 5 N w ρ := by
  obtain ⟨ρ₀, hopen₀, hneodd₀, hirr₀, hnmod₀⟩ :=
    exists_even_absIrreducible_not_isModularModPAt_zmod_five
  let e : ZMod 5 ≃+* ULift.{u} (ZMod 5) := (ULift.ringEquiv (R := ZMod 5)).symm
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (ULift.{u} (ZMod 5)) :=
    (_root_.Matrix.GeneralLinearGroup.map e.toRingHom).comp ρ₀
  have hker : ρ.ker = ρ₀.ker := by
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, ρ]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, map_one]⟩
    have hg' :=
      (congr_arg (_root_.Matrix.GeneralLinearGroup.map e.symm.toRingHom) hg).trans (map_one _)
    apply Units.ext
    ext i j
    have hij := congr_arg
      (fun m : GL (Fin 2) (ZMod 5) ↦ (m : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j) hg'
    simpa [Matrix.map_apply] using hij
  refine ⟨ρ, Equiv.ulift.finite_iff.mpr inferInstance,
    (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr ?_,
    hker ▸ hopen₀, ?_, isAbsIrreducibleOnSubgroup_map_ringEquiv e hirr₀, ?_⟩
  · rw [← map_natCast e.toRingHom, CharP.cast_eq_zero, map_zero]
  · intro hodd
    apply hneodd₀
    intro ⟨c, hc⟩
    have hdet := hodd ⟨c, hc⟩
    have hmap :
        (((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).map e.toRingHom).det =
          e.toRingHom ((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).det :=
      (RingHom.map_det e.toRingHom _).symm
    change (((ρ₀ c : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)).map
      e.toRingHom).det = -1 at hdet
    rw [hmap] at hdet
    exact e.injective (hdet.trans (by rw [map_neg, map_one]))
  · intro N w hmod
    have hmod₀ := hmod.map e.symm.toRingHom
    have hcomp : (_root_.Matrix.GeneralLinearGroup.map e.symm.toRingHom).comp ρ = ρ₀ := by
      ext g i j
      exact e.symm_apply_apply _
    rw [hcomp] at hmod₀
    exact hnmod₀ N w hmod₀

end StandardAxiomsWitnesses
end PaperLib.Matrix.GeneralLinearGroup
