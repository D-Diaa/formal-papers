module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane

import PaperLib.Combinatorics.Configuration.DesarguesHomothety
import PaperLib.Combinatorics.Configuration.DesarguesTranslation
import PaperLib.Combinatorics.Configuration.LeftAffinePlane
import PaperLib.Combinatorics.Configuration.MoultonPlane
import Mathlib.Algebra.Quaternion

/-!
# Desarguesian Coordinatization and Pappian Commutativity

Establishes the algebraic structure of geometric addition and multiplication on a line `ℓ^{OI}` in
combinatorial Desarguesian and Pappian affine planes (`Configuration.AffinePlane`), together with
standard Lean axioms base cases and hypothesis-sharpness witnesses.

## Main declarations

- `Configuration.AffinePlane.lineAdd_zero_left`, `Configuration.AffinePlane.lineAdd_zero_right`,
  `Configuration.AffinePlane.lineMul_zero_left`, `Configuration.AffinePlane.lineMul_zero_right`,
  `Configuration.AffinePlane.lineMul_one_left`, `Configuration.AffinePlane.lineMul_one_right`:
  unit and absorbing laws for geometric line arithmetic in any affine plane.
- `Configuration.pappus_lineMul_comm`: standard Lean axioms proof from Pappus's axiom
  (`Configuration.IsPappian`) that geometric line multiplication `lineMul` is commutative.
- `Configuration.desargues_lineIsSkewFieldOps`: standard Lean axioms theorem stating that in any
  Desarguesian affine plane (`Configuration.IsDesarguesian`), `(lineZero, lineOne, lineAdd,
  lineMul)` on `AffinePlane.LinePoint (lineOf L hOI)` satisfies `Configuration.IsSkewFieldOps`.
- `Configuration.desarguesDivisionRing`, `Configuration.pappusField`: `DivisionRing` and `Field`
  structures on `AffinePlane.LinePoint (lineOf L hOI)`.
- `Configuration.quaternion_noncomm_desargues_line`,
  `Configuration.not_isSkewFieldOps_without_desargues`: standard Lean axioms noncommutative base
  case over `Quaternion ℝ` (non-Pappian Desarguesian plane) and hypothesis-sharpness witness from
  the Moulton plane (`Configuration.MoultonLine`).
-/

public section

namespace Configuration

section ElementaryLineLaws

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- Left identity `O + B = B` for geometric `lineAdd` in any affine plane. -/
theorem AffinePlane.lineAdd_zero_left {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineZero L hOI) B = B := by
  symm
  rw [AffinePlane.eq_lineAdd_iff]
  have hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  have hBB₁ : B.1 ≠ B₁ := fun e ↦ hB₁ (e ▸ B.2)
  refine ⟨B₁, mem_parallelThrough B₁ _, ?_, ?_⟩
  · have hl : parallelThrough (AffinePlane.lineZero L hOI).1
        (directionOf P (lineOf L hOB₁)) = lineOf L hOB₁ := by
      refine (eq_parallelThrough_iff.mpr ⟨?_, rfl⟩).symm
      rw [AffinePlane.lineZero_def]
      exact mem_lineOf_left hOB₁
    rw [hl]
    exact mem_lineOf_right hOB₁
  · have hl : parallelThrough B₁ (directionOf P (lineOf L hBB₁)) = lineOf L hBB₁ :=
      (eq_parallelThrough_iff.mpr ⟨mem_lineOf_right hBB₁, rfl⟩).symm
    rw [hl]
    exact mem_lineOf_left hBB₁

/-- Right identity `A + O = A` for geometric `lineAdd` in any affine plane. -/
theorem AffinePlane.lineAdd_zero_right {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineAdd hOI hB₁ A (AffinePlane.lineZero L hOI) = A := by
  symm
  rw [AffinePlane.eq_lineAdd_iff]
  have hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  let P₁ := AffinePlane.interPoint (AffinePlane.not_parallel_lineAdd_aux hOI hB₁ A)
  refine ⟨P₁, AffinePlane.interPoint_mem_left _, AffinePlane.interPoint_mem_right _, ?_⟩
  have hdir : parallelThrough P₁
      (directionOf P (lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)))) =
      parallelThrough A.1 (directionOf P (lineOf L hOB₁)) := by
    have hline : lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)) = lineOf L hOB₁ := by
      have h0 : (AffinePlane.lineZero L hOI).1 = O := by rw [AffinePlane.lineZero_def]
      exact PartialLinear.eq_of_ne_point hOB₁
        ((congrArg (· ∈ _) h0).mp (mem_lineOf_left (L := L) _))
        (mem_lineOf_right (L := L) _) (mem_lineOf_left (L := L) _) (mem_lineOf_right (L := L) _)
    rw [hline]
    exact (eq_parallelThrough_iff.mpr
      ⟨AffinePlane.interPoint_mem_right (AffinePlane.not_parallel_lineAdd_aux hOI hB₁ A),
        directionOf_parallelThrough _ _⟩).symm
  rw [hdir]
  exact mem_parallelThrough A.1 _

/-- Left absorbing law `O · B = O` for geometric `lineMul` in any affine plane. -/
theorem AffinePlane.lineMul_zero_left {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ (AffinePlane.lineZero L hOI) B = AffinePlane.lineZero L hOI := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  refine ⟨O, ?_, mem_lineOf_left _, ?_⟩
  · rw [AffinePlane.lineZero_def]
    exact mem_parallelThrough O _
  · rw [AffinePlane.lineZero_def]
    exact mem_parallelThrough O _

/-- Right absorbing law `A · O = O` for geometric `lineMul` in any affine plane. -/
theorem AffinePlane.lineMul_zero_right {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ A (AffinePlane.lineZero L hOI) = AffinePlane.lineZero L hOI := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  have hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  let P₁ := AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A)
  refine ⟨P₁, AffinePlane.interPoint_mem_left _, AffinePlane.interPoint_mem_right _, ?_⟩
  have hl : parallelThrough P₁
      (directionOf P (lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)))) = lineOf L hOB₁ := by
    have hline : lineOf L (show (AffinePlane.lineZero L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineZero L hOI).2)) = lineOf L hOB₁ := by
      have h0 : (AffinePlane.lineZero L hOI).1 = O := by rw [AffinePlane.lineZero_def]
      exact PartialLinear.eq_of_ne_point hOB₁
        ((congrArg (· ∈ _) h0).mp (mem_lineOf_left (L := L) _))
        (mem_lineOf_right (L := L) _) (mem_lineOf_left (L := L) _) (mem_lineOf_right (L := L) _)
    rw [hline]
    exact (eq_parallelThrough_iff.mpr
      ⟨AffinePlane.interPoint_mem_right (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A),
        rfl⟩).symm
  rw [hl, AffinePlane.lineZero_def]
  exact mem_lineOf_left hOB₁

/-- Left identity `I · B = B` for geometric `lineMul` in any affine plane. -/
theorem AffinePlane.lineMul_one_left {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ (AffinePlane.lineOne L hOI) B = B := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  have hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  have hIB₁ : I ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)
  have hBB₁ : B.1 ≠ B₁ := fun e ↦ hB₁ (e ▸ B.2)
  refine ⟨B₁, ?_, mem_lineOf_right hOB₁, ?_⟩
  · have hl : parallelThrough (AffinePlane.lineOne L hOI).1
        (directionOf P (lineOf L hIB₁)) = lineOf L hIB₁ := by
      refine (eq_parallelThrough_iff.mpr ⟨?_, rfl⟩).symm
      rw [AffinePlane.lineOne_def]
      exact mem_lineOf_left hIB₁
    rw [hl]
    exact mem_lineOf_right hIB₁
  · have hl : parallelThrough B₁ (directionOf P (lineOf L hBB₁)) = lineOf L hBB₁ :=
      (eq_parallelThrough_iff.mpr ⟨mem_lineOf_right hBB₁, rfl⟩).symm
    rw [hl]
    exact mem_lineOf_left hBB₁

/-- Right identity `A · I = A` for geometric `lineMul` in any affine plane. -/
theorem AffinePlane.lineMul_one_right {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ A (AffinePlane.lineOne L hOI) = A := by
  symm
  rw [AffinePlane.eq_lineMul_iff]
  let P₁ := AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A)
  have hIB₁ : I ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)
  refine ⟨P₁, AffinePlane.interPoint_mem_left _, AffinePlane.interPoint_mem_right _, ?_⟩
  have hl : parallelThrough P₁
      (directionOf P (lineOf L (show (AffinePlane.lineOne L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineOne L hOI).2)))) =
      parallelThrough A.1 (directionOf P (lineOf L hIB₁)) := by
    have hline : lineOf L (show (AffinePlane.lineOne L hOI).1 ≠ B₁ from
        fun e ↦ hB₁ (e ▸ (AffinePlane.lineOne L hOI).2)) = lineOf L hIB₁ := by
      have h1 : (AffinePlane.lineOne L hOI).1 = I := by rw [AffinePlane.lineOne_def]
      exact PartialLinear.eq_of_ne_point hIB₁
        ((congrArg (· ∈ _) h1).mp (mem_lineOf_left (L := L) _))
        (mem_lineOf_right (L := L) _) (mem_lineOf_left (L := L) _) (mem_lineOf_right (L := L) _)
    rw [hline]
    exact (eq_parallelThrough_iff.mpr
      ⟨AffinePlane.interPoint_mem_left (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A),
        directionOf_parallelThrough _ _⟩).symm
  rw [hl]
  exact mem_parallelThrough A.1 _

end ElementaryLineLaws

section PappusCommutativity

private lemma lineMul_interPoint_ne_O {P L : Type*} [Membership P L] [AffinePlane P L]
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {X : AffinePlane.LinePoint (lineOf L hOI)} (hX0 : O ≠ X.1) :
    AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X) ≠ O := by
  intro e
  have hIB₁ : I ≠ B₁ := fun h ↦ hB₁ (h ▸ mem_lineOf_right hOI)
  have hpar_mem : AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X) ∈
      parallelThrough X.1 (directionOf P (lineOf L hIB₁)) := AffinePlane.interPoint_mem_left _
  have hX_mem : X.1 ∈ parallelThrough O (directionOf P (lineOf L hIB₁)) := by
    have hline : parallelThrough
        (AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X))
        (directionOf P (lineOf L hIB₁)) =
        parallelThrough X.1 (directionOf P (lineOf L hIB₁)) :=
      (eq_parallelThrough_iff.mpr ⟨hpar_mem, directionOf_parallelThrough _ _⟩).symm
    have hmem : X.1 ∈ parallelThrough
        (AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X))
        (directionOf P (lineOf L hIB₁)) := by
      rw [hline]
      exact mem_parallelThrough X.1 _
    rwa [e] at hmem
  have hl_eq : lineOf L hOI = parallelThrough O (directionOf P (lineOf L hIB₁)) := by
    have h1 : lineOf L hX0 = lineOf L hOI :=
      (eq_lineOf (mem_lineOf_left hOI) X.2).symm
    have h2 : lineOf L hX0 = parallelThrough O (directionOf P (lineOf L hIB₁)) :=
      (eq_lineOf (mem_parallelThrough O _) hX_mem).symm
    exact h1.symm.trans h2
  have hpar : Parallel P (lineOf L hOI) (lineOf L hIB₁) := by
    rw [hl_eq]
    exact directionOf_eq_iff.mp (directionOf_parallelThrough O _)
  have heq : lineOf L hOI = lineOf L hIB₁ :=
    hpar.eq_of_mem (mem_lineOf_right hOI) (mem_lineOf_left hIB₁)
  exact hB₁ (heq ▸ mem_lineOf_right hIB₁)

private lemma lineMul_interPoint_ne_B1 {P L : Type*} [Membership P L] [AffinePlane P L]
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {X : AffinePlane.LinePoint (lineOf L hOI)} (hX1 : I ≠ X.1) :
    AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X) ≠ B₁ := by
  intro e
  have hIB₁ : I ≠ B₁ := fun h ↦ hB₁ (h ▸ mem_lineOf_right hOI)
  have hpar_mem : AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ X) ∈
      parallelThrough X.1 (directionOf P (lineOf L hIB₁)) := AffinePlane.interPoint_mem_left _
  have hB1_mem := hpar_mem
  rw [e] at hB1_mem
  have hl_eq : parallelThrough X.1 (directionOf P (lineOf L hIB₁)) = lineOf L hIB₁ :=
    (directionOf_eq_iff.mp (directionOf_parallelThrough X.1 _)).eq_of_mem
      hB1_mem (mem_lineOf_right hIB₁)
  have hX_mem : X.1 ∈ lineOf L hIB₁ := hl_eq ▸ mem_parallelThrough X.1 _
  have hl_ne : lineOf L hOI ≠ lineOf L hIB₁ := fun h ↦ hB₁ (h ▸ mem_lineOf_right hIB₁)
  exact hX1 (PartialLinear.eq_of_ne_line hl_ne (mem_lineOf_right hOI) X.2
    (mem_lineOf_left hIB₁) hX_mem)

/-- In any Pappian affine plane `(P, L)`, geometric multiplication `AffinePlane.lineMul` on
`lineOf L hOI` is commutative (proved directly from `IsPappian.pappus` under standard Lean
axioms). -/
theorem pappus_lineMul_comm {P L : Type*} [Membership P L] [AffinePlane P L] [IsPappian P L]
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.lineMul hOI hB₁ A B = AffinePlane.lineMul hOI hB₁ B A := by
  by_cases hA0 : A = AffinePlane.lineZero L hOI
  · subst hA0
    rw [AffinePlane.lineMul_zero_left, AffinePlane.lineMul_zero_right]
  by_cases hB0 : B = AffinePlane.lineZero L hOI
  · subst hB0
    rw [AffinePlane.lineMul_zero_right, AffinePlane.lineMul_zero_left]
  by_cases hA1 : A = AffinePlane.lineOne L hOI
  · subst hA1
    rw [AffinePlane.lineMul_one_left, AffinePlane.lineMul_one_right]
  by_cases hB1 : B = AffinePlane.lineOne L hOI
  · subst hB1
    rw [AffinePlane.lineMul_one_right, AffinePlane.lineMul_one_left]
  by_cases hAB : A = B
  · subst hAB; rfl
  let l₁ := lineOf L hOI
  have hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  let l₂ := lineOf L hOB₁
  have hl12 : l₁ ≠ l₂ := fun e ↦ by
    have : B₁ ∈ l₁ := e ▸ mem_lineOf_right hOB₁
    exact hB₁ this
  have hO_ne_A : O ≠ A.1 := fun e ↦
    hA0 (Subtype.ext (by rw [AffinePlane.lineZero_def]; exact e.symm))
  have hO_ne_B : O ≠ B.1 := fun e ↦
    hB0 (Subtype.ext (by rw [AffinePlane.lineZero_def]; exact e.symm))
  have hI_ne_A : I ≠ A.1 := fun e ↦
    hA1 (Subtype.ext (by rw [AffinePlane.lineOne_def]; exact e.symm))
  have hI_ne_B : I ≠ B.1 := fun e ↦
    hB1 (Subtype.ext (by rw [AffinePlane.lineOne_def]; exact e.symm))
  have hAB_val : A.1 ≠ B.1 := fun e ↦ hAB (Subtype.ext e)
  have hAl2 : A.1 ∉ l₂ := fun h ↦
    hO_ne_A (PartialLinear.eq_of_ne_line hl12 (mem_lineOf_left hOI) A.2 (mem_lineOf_left hOB₁) h)
  have hBl2 : B.1 ∉ l₂ := fun h ↦
    hO_ne_B (PartialLinear.eq_of_ne_line hl12 (mem_lineOf_left hOI) B.2 (mem_lineOf_left hOB₁) h)
  have hIB₁ : I ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)
  have hAB₁ : A.1 ≠ B₁ := fun e ↦ hB₁ (e ▸ A.2)
  have hBB₁ : B.1 ≠ B₁ := fun e ↦ hB₁ (e ▸ B.2)
  let PA := AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ A)
  let PB := AffinePlane.interPoint (AffinePlane.not_parallel_lineMul_aux hOI hB₁ B)
  let C := AffinePlane.lineMul hOI hB₁ B A
  have hPA_l2 : PA ∈ l₂ := AffinePlane.interPoint_mem_right _
  have hPB_l2 : PB ∈ l₂ := AffinePlane.interPoint_mem_right _
  have hPA_par : PA ∈ parallelThrough A.1 (directionOf P (lineOf L hIB₁)) :=
    AffinePlane.interPoint_mem_left _
  have hPB_par : PB ∈ parallelThrough B.1 (directionOf P (lineOf L hIB₁)) :=
    AffinePlane.interPoint_mem_left _
  have hPA_ne_O : PA ≠ O := lineMul_interPoint_ne_O hOI hB₁ hO_ne_A
  have hPB_ne_O : PB ≠ O := lineMul_interPoint_ne_O hOI hB₁ hO_ne_B
  have hPA_l1 : PA ∉ l₁ := fun h ↦ hPA_ne_O
    (PartialLinear.eq_of_ne_line hl12 h (mem_lineOf_left hOI) hPA_l2 (mem_lineOf_left hOB₁))
  have hPB_l1 : PB ∉ l₁ := fun h ↦ hPB_ne_O
    (PartialLinear.eq_of_ne_line hl12 h (mem_lineOf_left hOI) hPB_l2 (mem_lineOf_left hOB₁))
  have hPA_ne_B₁ : PA ≠ B₁ := lineMul_interPoint_ne_B1 hOI hB₁ hI_ne_A
  have hPB_ne_B₁ : PB ≠ B₁ := lineMul_interPoint_ne_B1 hOI hB₁ hI_ne_B
  have hPA_ne_PB : PA ≠ PB := by
    intro e
    have hline : parallelThrough A.1 (directionOf P (lineOf L hIB₁)) =
        parallelThrough B.1 (directionOf P (lineOf L hIB₁)) :=
      calc parallelThrough A.1 (directionOf P (lineOf L hIB₁))
          = parallelThrough PA (directionOf P (lineOf L hIB₁)) :=
              eq_parallelThrough_iff.mpr ⟨hPA_par, directionOf_parallelThrough _ _⟩
        _ = parallelThrough PB (directionOf P (lineOf L hIB₁)) := by rw [e]
        _ = parallelThrough B.1 (directionOf P (lineOf L hIB₁)) :=
              (eq_parallelThrough_iff.mpr ⟨hPB_par, directionOf_parallelThrough _ _⟩).symm
    have hl_ne : parallelThrough A.1 (directionOf P (lineOf L hIB₁)) ≠ lineOf L hOI := by
      intro e'
      have hpar : Parallel P (lineOf L hOI) (lineOf L hIB₁) := by
        rw [← e']
        exact directionOf_eq_iff.mp (directionOf_parallelThrough _ _)
      have heq : lineOf L hOI = lineOf L hIB₁ :=
        hpar.eq_of_mem (mem_lineOf_right hOI) (mem_lineOf_left hIB₁)
      exact hB₁ (heq ▸ mem_lineOf_right hIB₁)
    exact hAB_val (PartialLinear.eq_of_ne_line hl_ne (mem_parallelThrough A.1 _)
      (hline ▸ mem_parallelThrough B.1 _) A.2 B.2)
  obtain ⟨P', hP'_par, hP'_l2, hC_par⟩ := (AffinePlane.eq_lineMul_iff hOI hB₁ B A C).mp rfl
  have hP'_eq : P' = PB :=
    (AffinePlane.eq_interPoint_iff (AffinePlane.not_parallel_lineMul_aux hOI hB₁ B)).mpr
      ⟨hP'_par, hP'_l2⟩
  subst hP'_eq
  have hC_l2 : C.1 ∉ l₂ := by
    intro h
    have hC_eq_O : C.1 = O :=
      PartialLinear.eq_of_ne_line hl12 C.2 (mem_lineOf_left hOI) h (mem_lineOf_left hOB₁)
    have hO_par : O ∈ parallelThrough PB (directionOf P (lineOf L hAB₁)) := by
      rwa [hC_eq_O] at hC_par
    have hl2_eq : l₂ = lineOf L hPB_ne_O.symm := eq_lineOf (mem_lineOf_left hOB₁) hPB_l2
    have hpar_eq : parallelThrough PB (directionOf P (lineOf L hAB₁)) = lineOf L hPB_ne_O.symm :=
      eq_lineOf hO_par (mem_parallelThrough PB _)
    have hpar : Parallel P l₂ (lineOf L hAB₁) := by
      rw [hl2_eq, ← hpar_eq]
      exact directionOf_eq_iff.mp (directionOf_parallelThrough _ _)
    have heq : l₂ = lineOf L hAB₁ :=
      hpar.eq_of_mem (mem_lineOf_right hOB₁) (mem_lineOf_right hAB₁)
    exact hAl2 (heq ▸ mem_lineOf_left hAB₁)
  have hA_ne_C : A.1 ≠ C.1 := by
    intro e
    have hA_mem : A.1 ∈ parallelThrough PB (directionOf P (lineOf L hAB₁)) := by
      rwa [← e] at hC_par
    have hline : parallelThrough PB (directionOf P (lineOf L hAB₁)) = lineOf L hAB₁ :=
      (directionOf_eq_iff.mp (directionOf_parallelThrough PB _)).eq_of_mem
        hA_mem (mem_lineOf_left hAB₁)
    have hPB_mem : PB ∈ lineOf L hAB₁ := hline ▸ mem_parallelThrough PB _
    have hl_ne : l₂ ≠ lineOf L hAB₁ := fun h ↦ hAl2 (h ▸ mem_lineOf_left hAB₁)
    exact hPB_ne_B₁ (PartialLinear.eq_of_ne_line hl_ne hPB_l2 (mem_lineOf_right hOB₁)
      hPB_mem (mem_lineOf_right hAB₁))
  have hB_ne_C : B.1 ≠ C.1 := by
    intro e
    have hline1 : parallelThrough PB (directionOf P (lineOf L hAB₁)) =
        parallelThrough PB (directionOf P (lineOf L hIB₁)) := by
      have hne_PB : B.1 ≠ PB := fun h ↦ hPB_l1 (h ▸ B.2)
      have hB_mem1 : B.1 ∈ parallelThrough PB (directionOf P (lineOf L hAB₁)) := by
        rwa [← e] at hC_par
      have hB_mem2 : B.1 ∈ parallelThrough PB (directionOf P (lineOf L hIB₁)) := by
        have h1 : parallelThrough PB (directionOf P (lineOf L hIB₁)) =
            parallelThrough B.1 (directionOf P (lineOf L hIB₁)) :=
          (eq_parallelThrough_iff.mpr ⟨hPB_par, directionOf_parallelThrough _ _⟩).symm
        rw [h1]
        exact mem_parallelThrough B.1 _
      exact PartialLinear.eq_of_ne_point hne_PB hB_mem1 (mem_parallelThrough PB _)
        hB_mem2 (mem_parallelThrough PB _)
    have hdir : Parallel P (lineOf L hAB₁) (lineOf L hIB₁) := by
      rw [← directionOf_eq_iff]
      have h1 := congrArg (directionOf P) hline1
      simpa only [directionOf_parallelThrough] using h1
    have hl_eq : lineOf L hAB₁ = lineOf L hIB₁ :=
      hdir.eq_of_mem (mem_lineOf_right hAB₁) (mem_lineOf_right hIB₁)
    have hA_mem : A.1 ∈ lineOf L hIB₁ := hl_eq ▸ mem_lineOf_left hAB₁
    have hl_ne : lineOf L hOI ≠ lineOf L hIB₁ := fun h ↦ hB₁ (h ▸ mem_lineOf_right hIB₁)
    exact hI_ne_A (PartialLinear.eq_of_ne_line hl_ne (mem_lineOf_right hOI) A.2
      (mem_lineOf_left hIB₁) hA_mem)
  have hB_PB : B.1 ≠ PB := fun h ↦ hPB_l1 (h ▸ B.2)
  have hPA_A : PA ≠ A.1 := fun h ↦ hPA_l1 (h.symm ▸ A.2)
  have hPB_C : PB ≠ C.1 := fun h ↦ hPB_l1 (h.symm ▸ C.2)
  have hPA_C : PA ≠ C.1 := fun h ↦ hPA_l1 (h.symm ▸ C.2)
  have hpar1 : Parallel P (lineOf L hB_PB) (lineOf L hPA_A) := by
    have hl1 : lineOf L hB_PB = parallelThrough B.1 (directionOf P (lineOf L hIB₁)) :=
      (eq_lineOf (mem_parallelThrough B.1 _) hPB_par).symm
    have hl2 : lineOf L hPA_A = parallelThrough A.1 (directionOf P (lineOf L hIB₁)) :=
      (eq_lineOf hPA_par (mem_parallelThrough A.1 _)).symm
    rw [hl1, hl2, ← directionOf_eq_iff, directionOf_parallelThrough, directionOf_parallelThrough]
  have hpar2 : Parallel P (lineOf L hAB₁) (lineOf L hPB_C) := by
    have hl2 : lineOf L hPB_C = parallelThrough PB (directionOf P (lineOf L hAB₁)) :=
      (eq_lineOf (mem_parallelThrough PB _) hC_par).symm
    rw [hl2, ← directionOf_eq_iff, directionOf_parallelThrough]
  have hpap := IsPappian.pappus (P := P) (L := L) hl12 B.2 A.2 C.2 hBl2 hAl2 hC_l2
    hPA_l2 hPB_l2 (mem_lineOf_right hOB₁) hPA_l1 hPB_l1 hB₁ hAB_val.symm hA_ne_C hB_ne_C
    hPA_ne_PB hPB_ne_B₁ hPA_ne_B₁
    ⟨mem_lineOf_left hB_PB, mem_lineOf_right hB_PB⟩
    ⟨mem_lineOf_left hPA_A, mem_lineOf_right hPA_A⟩
    ⟨mem_lineOf_left hAB₁, mem_lineOf_right hAB₁⟩
    ⟨mem_lineOf_left hPB_C, mem_lineOf_right hPB_C⟩
    ⟨mem_lineOf_left hBB₁, mem_lineOf_right hBB₁⟩
    ⟨mem_lineOf_left hPA_C, mem_lineOf_right hPA_C⟩ hpar1 hpar2
  have hC_PA_mem : C.1 ∈ parallelThrough PA (directionOf P (lineOf L hBB₁)) := by
    have hline : parallelThrough PA (directionOf P (lineOf L hBB₁)) = lineOf L hPA_C :=
      (eq_parallelThrough_iff.mpr ⟨mem_lineOf_left hPA_C,
        directionOf_eq_iff.mpr hpap.symm⟩).symm
    rw [hline]
    exact mem_lineOf_right hPA_C
  exact ((AffinePlane.eq_lineMul_iff hOI hB₁ A B C).mpr ⟨PA, hPA_par, hPA_l2, hC_PA_mem⟩).symm

end PappusCommutativity

section CoordinatizationTheorem

/-- **Desarguesian Affine Plane Coordinatization Theorem** (D. Hilbert, *Foundations of
Geometry*, Open Court, 1959, Ch. V–VI; E. Artin, *Geometric Algebra*, Interscience, 1957, Ch. II,
Theorems 2.16–2.22; D. R. Hughes and F. C. Piper, *Projective Planes*, Springer GTM **6**, 1973,
Ch. VI; K. Filipi, O. Zaka, and A. Jusufi, "The construction of a corp in the set of points in a
line of Desargues affine plane," *Matematicki Bilten* **43** (2019), no. 1, 1–23): in any
combinatorial Desarguesian affine plane `(P, L)` (`[AffinePlane P L] [IsDesarguesian P L]`), for
any two distinct points `O ≠ I` and any point `B₁ ∉ lineOf L hOI`, geometric point addition
`AffinePlane.lineAdd hOI hB₁` and multiplication `AffinePlane.lineMul hOI hB₁` with zero
`AffinePlane.lineZero L hOI` and unit `AffinePlane.lineOne L hOI` form a skew field
(`Configuration.IsSkewFieldOps`) on `AffinePlane.LinePoint (lineOf L hOI)`. -/
theorem desargues_lineIsSkewFieldOps {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    IsSkewFieldOps (AffinePlane.LinePoint (lineOf L hOI))
      (AffinePlane.lineZero L hOI) (AffinePlane.lineOne L hOI)
      (AffinePlane.lineAdd hOI hB₁) (AffinePlane.lineMul hOI hB₁) :=
  AffineDilatation.isSkewFieldOps_of_exists_translation_homothety hOI hB₁
    exists_translation fun A hA ↦
      exists_homothety hOI
        (fun e ↦ hA (Subtype.ext (by rw [AffinePlane.lineZero_def]; exact e.symm))) A.2

/-- `DivisionRing` structure on the points `AffinePlane.LinePoint (lineOf L hOI)` of a line in a
Desarguesian affine plane, induced by `desargues_lineIsSkewFieldOps`. -/
@[expose, instance_reducible]
noncomputable def desarguesDivisionRing {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    DivisionRing (AffinePlane.LinePoint (lineOf L hOI)) :=
  (desargues_lineIsSkewFieldOps hOI hB₁).toDivisionRing (AffinePlane.lineZero_ne_lineOne hOI)

/-- Zero in `Configuration.desarguesDivisionRing` equals `AffinePlane.lineZero L hOI`. -/
lemma desarguesDivisionRing_zero {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (0 : AffinePlane.LinePoint (lineOf L hOI)) = AffinePlane.lineZero L hOI := rfl

/-- Unit in `Configuration.desarguesDivisionRing` equals `AffinePlane.lineOne L hOI`. -/
lemma desarguesDivisionRing_one {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (1 : AffinePlane.LinePoint (lineOf L hOI)) = AffinePlane.lineOne L hOI := rfl

/-- Addition in `Configuration.desarguesDivisionRing` equals `AffinePlane.lineAdd hOI hB₁`. -/
lemma desarguesDivisionRing_add {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    A + B = AffinePlane.lineAdd hOI hB₁ A B := rfl

/-- Multiplication in `Configuration.desarguesDivisionRing` equals `AffinePlane.lineMul hOI hB₁`. -/
lemma desarguesDivisionRing_mul {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    A * B = AffinePlane.lineMul hOI hB₁ A B := rfl

/-- Commutative `Field` structure on `AffinePlane.LinePoint (lineOf L hOI)` in a Desarguesian and
Pappian affine plane, combining `desargues_lineIsSkewFieldOps` with `pappus_lineMul_comm`. -/
@[expose, instance_reducible]
noncomputable def pappusField {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOf L hOI) :
    Field (AffinePlane.LinePoint (lineOf L hOI)) :=
  (desargues_lineIsSkewFieldOps hOI hB₁).toField (AffinePlane.lineZero_ne_lineOne hOI)
    (pappus_lineMul_comm hOI hB₁)

/-- Zero in `Configuration.pappusField` equals `AffinePlane.lineZero L hOI`. -/
lemma pappusField_zero {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]
    [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := pappusField hOI hB₁
    (0 : AffinePlane.LinePoint (lineOf L hOI)) = AffinePlane.lineZero L hOI := rfl

/-- Unit in `Configuration.pappusField` equals `AffinePlane.lineOne L hOI`. -/
lemma pappusField_one {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]
    [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := pappusField hOI hB₁
    (1 : AffinePlane.LinePoint (lineOf L hOI)) = AffinePlane.lineOne L hOI := rfl

/-- Addition in `Configuration.pappusField` equals `AffinePlane.lineAdd hOI hB₁`. -/
lemma pappusField_add {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]
    [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := pappusField hOI hB₁
    A + B = AffinePlane.lineAdd hOI hB₁ A B := rfl

/-- Multiplication in `Configuration.pappusField` equals `AffinePlane.lineMul hOI hB₁`. -/
lemma pappusField_mul {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]
    [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := pappusField hOI hB₁
    A * B = AffinePlane.lineMul hOI hB₁ A B := rfl

end CoordinatizationTheorem

section StandardLeanAxiomsBaseAndSharpness

/-- Unmarked standard Lean axioms base case over the real quaternions `ℍ = Quaternion ℝ`:
there exists a genuine non-Pappian Desarguesian affine plane `(P, L)` with `O ≠ I`, `B₁ ∉ lOI`,
satisfying `IsSkewFieldOps` with strictly noncommutative multiplication (`a * b ≠ b * a`),
witnessing both non-vacuity of `desargues_lineIsSkewFieldOps` and that `IsDesarguesian` does not
entail `IsPappian`. -/
theorem quaternion_noncomm_desargues_line :
    ∃ (P L : Type) (_ : Membership P L) (_ : AffinePlane P L),
      IsDesarguesian P L ∧ ¬ IsPappian P L ∧
        ∃ (O I B₁ : P) (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI),
          IsSkewFieldOps (AffinePlane.LinePoint (lineOf L hOI))
            (AffinePlane.lineZero L hOI) (AffinePlane.lineOne L hOI)
            (AffinePlane.lineAdd hOI hB₁) (AffinePlane.lineMul hOI hB₁) ∧
            ∃ a b : AffinePlane.LinePoint (lineOf L hOI),
              AffinePlane.lineMul hOI hB₁ a b ≠ AffinePlane.lineMul hOI hB₁ b a := by
  have hB₁ : ((0 : Quaternion ℝ), (1 : Quaternion ℝ)) ∉
      lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ)) := by
    rw [mem_xAxis_iff]; simp
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let a := LeftAffineLine.xAxisEquiv (Quaternion ℝ) qi
  let b := LeftAffineLine.xAxisEquiv (Quaternion ℝ) qj
  have hmul_ne : AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ a b ≠
      AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ b a := by
    rw [LeftAffineLine.lineMul_xAxis, LeftAffineLine.lineMul_xAxis]
    intro h
    have hq := (LeftAffineLine.xAxisEquiv (Quaternion ℝ)).injective h
    have hk := congrArg (fun q : Quaternion ℝ ↦ q.imK) hq
    norm_num [qi, qj] at hk
  have hnot_pap : ¬ IsPappian (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ)) :=
    fun _ ↦ hmul_ne (pappus_lineMul_comm (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ a b)
  exact ⟨Quaternion ℝ × Quaternion ℝ, LeftAffineLine (Quaternion ℝ), inferInstance,
    inferInstance, inferInstance, hnot_pap, ((0 : Quaternion ℝ), (0 : Quaternion ℝ)),
    ((1 : Quaternion ℝ), (0 : Quaternion ℝ)), ((0 : Quaternion ℝ), (1 : Quaternion ℝ)),
    xAxisO_ne_xAxisI (Quaternion ℝ), hB₁,
    LeftAffineLine.isSkewFieldOps_xAxis (Quaternion ℝ) hB₁, a, b, hmul_ne⟩

/-- Unmarked standard Lean axioms sharpness witness: dropping `[IsDesarguesian P L]` invalidates
`IsSkewFieldOps` on `AffinePlane.LinePoint (lineOf L hOI)` in the Moulton affine plane
`(ℝ × ℝ, MoultonLine)`. -/
theorem not_isSkewFieldOps_without_desargues :
    ∃ (P L : Type) (_ : Membership P L) (_ : AffinePlane P L),
      ¬ IsDesarguesian P L ∧
        ∃ (O I B₁ : P) (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI),
          ¬ IsSkewFieldOps (AffinePlane.LinePoint (lineOf L hOI))
            (AffinePlane.lineZero L hOI) (AffinePlane.lineOne L hOI)
            (AffinePlane.lineAdd hOI hB₁) (AffinePlane.lineMul hOI hB₁) :=
  ⟨ℝ × ℝ, MoultonLine, inferInstance, inferInstance, MoultonLine.not_isDesarguesian,
    (0, 0), (1, 0), (0, 1), MoultonLine.zero_ne_one, MoultonLine.b1_notMem,
    MoultonLine.not_isSkewFieldOps⟩

end StandardLeanAxiomsBaseAndSharpness

end Configuration

end
