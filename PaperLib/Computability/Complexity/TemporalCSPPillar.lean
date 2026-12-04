module

public import PaperLib.Computability.Complexity.TemporalCSPComplexity
public import PaperLib.Computability.Complexity.EssentiallyUnaryCSP
public import PaperLib.Computability.Complexity.TemporalCSPHardness
public import PaperLib.Computability.Complexity.TemporalCSPTractable
public import PaperLib.Computability.Complexity.TemporalMiTractable
public import PaperLib.Computability.Complexity.TemporalMxTractable
public import PaperLib.Computability.Complexity.TemporalLlTractable
public import PaperLib.Logic.Temporal.ClassificationPillar
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction

/-!
# Complexity Dichotomy for Temporal and $\omega$-Categorical CSPs

This module proves basic complexity separation and sharpness facts for $(\mathbb{Q}; <)$, proves
the tractable half of the Bodirsky–Kára temporal CSP dichotomy unconditionally under standard Lean
axioms, and re-exports the unconditional NP-completeness half (`TemporalCSPHardness`) and
essentially-unary NP-hardness theorem (`EssentiallyUnaryCSP`):

1. **Base & sharpness results under standard Lean axioms**:
   - `not_npHard_of_mem_P_of_P_ne_NP`: under `P ≠ NP`, no problem in `P` is `NPHard`.
   - `not_hasConstantEndomorphism_ratLt`: $(\mathbb{Q}; <)$ admits no constant endomorphism.
   - `isStructurePolymorphism_opLl_ratLt`: $\mathrm{ll}$ is a polymorphism of $(\mathbb{Q}; <)$.
   - `not_npHard_ratLt_of_P_ne_NP`: under `P ≠ NP`, `StructureCSP RatLtLang ℚ` is not `NPHard`.
2. **Complexity dichotomy theorems under standard Lean axioms**:
   - `temporal_csp_mem_P_of_canonical_polymorphism`,
     `temporal_csp_npComplete_of_not_canonical_polymorphism`: Bodirsky–Kára temporal CSP dichotomy
     (*Journal of the ACM* 57(2), Article 9, 2010, Theorem 50).
   - `npHard_structureCSP_of_isEssentiallyUnary`: NP-hardness of $\omega$-categorical CSPs with
     essentially unary polymorphism clones (Bodirsky, *Complexity of Infinite-Domain Constraint
     Satisfaction*, 2021, Corollary 6.1.23).

## Main results

* `PaperLib.CSP.not_npHard_of_mem_P_of_P_ne_NP`: no problem in `P` is `NPHard` when `P ≠ NP`.
* `PaperLib.CSP.not_hasConstantEndomorphism_ratLt`: sharpness witness that $(\mathbb{Q}; <)$ has no
  constant endomorphism.
* `PaperLib.CSP.isStructurePolymorphism_opLl_ratLt`: $(\mathbb{Q}; <)$ is preserved by `opLl`.
* `PaperLib.CSP.not_npHard_ratLt_of_P_ne_NP`: `StructureCSP RatLtLang ℚ` is not `NPHard` when
  `P ≠ NP`.
* `PaperLib.CSP.temporal_csp_mem_P_of_canonical_polymorphism`: tractable cases of the
  Bodirsky–Kára temporal CSP dichotomy.
* Re-exported from `TemporalCSPHardness` and `EssentiallyUnaryCSP`:
  `PaperLib.CSP.temporal_csp_npComplete_of_not_canonical_polymorphism`,
  `PaperLib.CSP.npHard_structureCSP_of_isEssentiallyUnary`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058), Theorem 50.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Corollary 6.1.23.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section BaseAndSharpness

/-- Under the separation hypothesis `∃ encC, P encC ≠ NP encC`, no problem in `P enc` is `NPHard`.
-/
theorem not_npHard_of_mem_P_of_P_ne_NP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hP : A ∈ P enc) (hsep : ∃ (γ : Type) (encC : γ ↪ List Bool), P encC ≠ NP encC) :
    ¬NPHard enc A := by
  intro hhard
  obtain ⟨γ, encC, hne⟩ := hsep
  apply hne
  apply Set.Subset.antisymm (fun _ hB => P_subset_NP hB)
  intro B hB
  exact (hhard encC B hB).mem_P hP

/-- Sharpness witness under standard Lean axioms: $(\mathbb{Q}; <)$ admits no constant endomorphism.
-/
theorem not_hasConstantEndomorphism_ratLt : ¬HasConstantEndomorphism RatLtLang ℚ := by
  rintro ⟨c, hc⟩
  have hrel : Structure.RelMap (L := RatLtLang) RatLtRel.lt ![(0 : ℚ), 1] := by
    change (0 : ℚ) < 1; norm_num
  have hcc := (isStructurePolymorphism_iff_forall_rel (L := RatLtLang)).mp hc RatLtRel.lt
    (fun _ => ![(0 : ℚ), 1]) (fun _ => hrel)
  exact lt_irrefl c hcc

/-- Positive witness under standard Lean axioms: $(\mathbb{Q}; <)$ is preserved by `opLl`. -/
theorem isStructurePolymorphism_opLl_ratLt : IsStructurePolymorphism RatLtLang opLl :=
  (isStructurePolymorphism_iff_forall_rel (L := RatLtLang) (f := opLl)).mpr fun {k} r => by
    cases r
    exact isPolymorphism_opLl_relLt

/-- Under `P ≠ NP`, `StructureCSP RatLtLang ℚ` is not `NPHard` (proved strictly under standard Lean
axioms). -/
theorem not_npHard_ratLt_of_P_ne_NP (enc : AtomSym RatLtLang ↪ List Bool)
    (hsep : ∃ (γ : Type) (encC : γ ↪ List Bool), P encC ≠ NP encC) :
    ¬NPHard (encCSP enc encNat) (StructureCSP RatLtLang ℚ) :=
  not_npHard_of_mem_P_of_P_ne_NP (structureCSP_ratLt_mem_P enc) hsep

end BaseAndSharpness

section TemporalCSPDichotomy

/-- **Bodirsky–Kára temporal CSP dichotomy (tractable cases, unconditional).** If `(L, ℚ)` is a
finite-signature temporal structure that admits either a constant endomorphism or one of the eight
canonical binary polymorphisms $\min, \mathrm{mi}, \mathrm{mx}, \mathrm{ll}$ and their
order-reversals, then `StructureCSP L ℚ ∈ P`.

Citation: M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
*Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058), Theorem 50. -/
theorem temporal_csp_mem_P_of_canonical_polymorphism (L : Language.{0, 0})
    [L.IsRelational] [Finite (AtomSym L)] [L.Structure ℚ] [IsTemporalStructure L]
    (enc : AtomSym L ↪ List Bool)
    (h : HasConstantEndomorphism L ℚ ∨
      IsStructurePolymorphism L opMin ∨ IsStructurePolymorphism L opMi ∨
      IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opLl ∨
      IsStructurePolymorphism L (dualOp opMin) ∨ IsStructurePolymorphism L (dualOp opMi) ∨
      IsStructurePolymorphism L (dualOp opMx) ∨ IsStructurePolymorphism L (dualOp opLl)) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) := by
  rcases h with hconst | hmin | hmi | hmx | hll | hdmin | hdmi | hdmx | hdll
  · exact structureCSP_mem_P_of_hasConstantEndomorphism enc hconst
  · exact structureCSP_mem_P_of_opMin L enc hmin
  · exact structureCSP_mem_P_of_opMi L enc hmi
  · exact structureCSP_mem_P_of_opMx L enc hmx
  · exact structureCSP_mem_P_of_opLl L enc hll
  · rw [← structureCSP_dualRatStruct_eq L]
    exact @structureCSP_mem_P_of_opMin L _ _ (dualRatStruct L) (dualRatStruct_isTemporal L) enc
      ((dualRatStruct_isStructurePolymorphism_iff (L := L) opMin).mpr hdmin)
  · rw [← structureCSP_dualRatStruct_eq L]
    exact @structureCSP_mem_P_of_opMi L _ _ (dualRatStruct L) (dualRatStruct_isTemporal L) enc
      ((dualRatStruct_isStructurePolymorphism_iff (L := L) opMi).mpr hdmi)
  · rw [← structureCSP_dualRatStruct_eq L]
    exact @structureCSP_mem_P_of_opMx L _ _ (dualRatStruct L) (dualRatStruct_isTemporal L) enc
      ((dualRatStruct_isStructurePolymorphism_iff (L := L) opMx).mpr hdmx)
  · rw [← structureCSP_dualRatStruct_eq L]
    exact @structureCSP_mem_P_of_opLl L _ _ (dualRatStruct L) (dualRatStruct_isTemporal L) enc
      ((dualRatStruct_isStructurePolymorphism_iff (L := L) opLl).mpr hdll)

end TemporalCSPDichotomy

end PaperLib.CSP
