module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import PaperLib.Analysis.OperatorSpace.PointwiseWeakStar
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Matrix Ranges, Joint Numerical Range, and the DDSS Theorem

This module develops matrix ranges, the joint numerical range, and the
Davidson–Dor-On–Shalit–Solel (2017) characterization of matrix-range inclusion and equality under
standard Lean axioms:

1. **Operator-system linear-combination characterization**:
   `Submodule.mem_opSysOfTuple_iff_exists_comb`.
2. **Matrix ranges and joint numerical range**:
   `CStarAlgebra.matrixRangeLevel`, `CStarAlgebra.matrixRange`,
   `CStarAlgebra.jointNumericalRange`, equivalences across UCP maps on `opSysOfTuple x`,
   `cstarGen (opSysOfTuple x)`, and the ambient $C^*$-algebra `A`
   (`mem_matrixRange_iff_exists_ucp_ambient`, `mem_matrixRange_iff_exists_ucp_cstarGen`), and
   level-1 identification with `jointNumericalRange`
   (`mem_matrixRange_one_iff_mem_jointNumericalRange`).
3. **Davidson–Dor-On–Shalit–Solel (DDSS) Theorem**:
   `CStarAlgebra.matrixRange_subset_iff_exists_isUCPOn` and
   `CStarAlgebra.matrixRange_eq_iff_exists_isUCOIso`.

## Main declarations

- `Submodule.mem_opSysOfTuple_iff_exists_comb`.
- `CStarAlgebra.matrixRangeLevel`, `CStarAlgebra.matrixRange`,
  `CStarAlgebra.jointNumericalRange`.
- `CStarAlgebra.mem_matrixRange_iff_exists_ucp_ambient`,
  `CStarAlgebra.mem_matrixRange_iff_exists_ucp_cstarGen`,
  `CStarAlgebra.mem_matrixRange_one_iff_mem_jointNumericalRange`,
  `CStarAlgebra.matrixRange_comp_starAlgHom_subset`, `CStarAlgebra.norm_le_of_mem_matrixRange`.
- `CStarAlgebra.matrixRange_subset_iff_exists_isUCPOn`,
  `CStarAlgebra.matrixRange_eq_iff_exists_isUCOIso`.

## Source correspondence

- Davidson–Dor-On–Shalit–Solel (2017) matrix-range characterization
  (`matrixRange_subset_iff_exists_isUCPOn`, `matrixRange_eq_iff_exists_isUCOIso`).
-/

@[expose] public section
noncomputable section

open Set
open scoped CStarAlgebra ComplexOrder

private def cstarMatrixMapHomMR {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (k : ℕ) (f : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]


private lemma isCompletelyPositiveOn_comp_cp {A B C : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] {S : Submodule ℂ A}
    {φ : S →ₗ[ℂ] B} (hφ : PaperLib.Submodule.IsCompletelyPositiveOn S φ) (ψ : B →CP C) :
    PaperLib.Submodule.IsCompletelyPositiveOn S (ψ.toLinearMap.comp φ) := fun k M hM ↦ by
  have heq : M.map (ψ.toLinearMap.comp φ) = (M.map φ).map ψ := by ext i j; rfl
  exact heq ▸ ψ.map_cstarMatrix_nonneg (M.map φ) (hφ k M hM)

private lemma isCompletelyPositiveOn_of_cp {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) (ψ : A →CP B) :
    PaperLib.Submodule.IsCompletelyPositiveOn S (ψ.toLinearMap.comp S.subtype) := fun k M hM ↦ by
  have heq : M.map (ψ.toLinearMap.comp S.subtype) = (M.map S.subtype).map ψ := by ext i j; rfl
  exact heq ▸ ψ.map_cstarMatrix_nonneg (M.map S.subtype) hM


private lemma cstarMatrix_one_entry_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (b : B) (hb : 0 ≤ CStarMatrix.toOneByOne (Fin 1) ℂ B b) : 0 ≤ b := by
  have h := map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm.toNonUnitalStarAlgHom hb
  change 0 ≤ (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm (CStarMatrix.toOneByOne (Fin 1) ℂ B b) at h
  rwa [StarAlgEquiv.symm_apply_apply] at h

private lemma cp_map_star {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (Φ : A →CP B) (a : A) :
    Φ (star a) = star (Φ a) :=
  Φ.toLinearMap.map_star_of_cstarMatrix_fin_two (Φ.map_cstarMatrix_nonneg' 2) a


namespace Submodule

/-- Characterization of elements of `Submodule.opSysOfTuple x` as linear combinations of `1`,
`x i`, and `star (x i)`. -/
theorem mem_opSysOfTuple_iff_exists_comb {A : Type*} [CStarAlgebra A] {d : ℕ}
    {x : Fin d → A} {u : A} :
    u ∈ Submodule.opSysOfTuple x ↔
      ∃ (c₀ : ℂ) (c₁ c₂ : Fin d → ℂ),
        u = c₀ • (1 : A) + ∑ i, c₁ i • x i + ∑ i, c₂ i • star (x i) := by
  constructor
  · intro hu
    rw [Submodule.opSysOfTuple_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, Pi.single i 1, 0, by simp [Pi.single_apply]⟩
      · exact ⟨0, 0, Pi.single i 1, by simp [Pi.single_apply]⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a₀, a₁, a₂, rfl⟩ ⟨b₀, b₁, b₂, rfl⟩
      refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    · rintro c _ _ ⟨a₀, a₁, a₂, rfl⟩
      refine ⟨c * a₀, fun i ↦ c * a₁ i, fun i ↦ c * a₂ i, ?_⟩
      simp only [smul_add, Finset.smul_sum, smul_smul]
  · rintro ⟨c₀, c₁, c₂, rfl⟩
    refine add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.one_mem_opSysOfTuple x))
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.apply_mem_opSysOfTuple x i)))
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.star_apply_mem_opSysOfTuple x i))


end Submodule

/-! ### Section 1: Matrix Ranges, Joint Numerical Range, and the DDSS Theorem -/

namespace CStarAlgebra

section MatrixRangeDefs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The `n`-th level of the matrix range of a `d`-tuple `x : Fin d → A`: all `d`-tuples of
`n × n` complex matrices `i ↦ φ (x i)` obtained from UCP maps
`φ : opSysOfTuple x →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ`. -/
def matrixRangeLevel (n : ℕ) {d : ℕ} (x : Fin d → A) :
    Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  {a | ∃ φ : Submodule.opSysOfTuple x →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ,
    (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) φ ∧
    ∀ i : Fin d, φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ = a i}

/-- Definitional unfolding of `CStarAlgebra.matrixRangeLevel`. -/
theorem matrixRangeLevel_def (n : ℕ) {d : ℕ} (x : Fin d → A) :
    matrixRangeLevel n x =
      {a | ∃ φ : Submodule.opSysOfTuple x →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ,
        (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) φ ∧
        ∀ i : Fin d, φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ = a i} := rfl

/-- Membership characterization for `CStarAlgebra.matrixRangeLevel`. -/
@[simp, grind =] theorem mem_matrixRangeLevel_iff {n d : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ matrixRangeLevel n x ↔
      ∃ φ : Submodule.opSysOfTuple x →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ,
        (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) φ ∧
        ∀ i : Fin d, φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ = a i := Iff.rfl

/-- The matrix range of a `d`-tuple `x : Fin d → A`, indexed by matrix size `n : ℕ`. -/
def matrixRange {d : ℕ} (x : Fin d → A) :
    (n : ℕ) → Set (Fin d → CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun n ↦ matrixRangeLevel n x

/-- Definitional unfolding of `CStarAlgebra.matrixRange`. -/
theorem matrixRange_def {d : ℕ} (x : Fin d → A) (n : ℕ) :
    matrixRange x n = matrixRangeLevel n x := rfl

/-- Membership characterization for `CStarAlgebra.matrixRange`. -/
@[simp, grind =] theorem mem_matrixRange_iff {d n : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ matrixRange x n ↔
      ∃ φ : Submodule.opSysOfTuple x →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ,
        (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x) φ ∧
        ∀ i : Fin d, φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ = a i := Iff.rfl

/-- Equivalence of `matrixRange x n` with images under UCP maps defined on all of `A`
(via Arveson's extension theorem `PaperLib.Submodule.exists_cp_extension_cstarMatrix`). -/
theorem mem_matrixRange_iff_exists_ucp_ambient {d n : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ matrixRange x n ↔
      ∃ Φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ, Φ 1 = 1 ∧ ∀ i : Fin d, Φ (x i) = a i := by
  constructor
  · rintro ⟨φ, hφ, hval⟩
    obtain ⟨Φ, hΦ⟩ := PaperLib.Submodule.exists_cp_extension_cstarMatrix (Submodule.opSysOfTuple x)
      (Submodule.isOperatorSystem_opSysOfTuple x) n φ hφ.2
    refine ⟨Φ, ?_, fun i ↦ ?_⟩
    · exact (hΦ ⟨1, Submodule.one_mem_opSysOfTuple x⟩).trans hφ.1
    · exact (hΦ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩).trans (hval i)
  · rintro ⟨Φ, hΦ1, hval⟩
    refine ⟨Φ.toLinearMap.comp (Submodule.opSysOfTuple x).subtype,
      ⟨hΦ1, isCompletelyPositiveOn_of_cp _ Φ⟩, fun i ↦ hval i⟩

/-- Equivalence of `matrixRange x n` with images under UCP maps defined on the generated
$C^*$-subalgebra `StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set A)`. -/
theorem mem_matrixRange_iff_exists_ucp_cstarGen {d n : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} :
    a ∈ matrixRange x n ↔
      ∃ Φ : StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set A) →CP
          CStarMatrix (Fin n) (Fin n) ℂ,
        Φ 1 = 1 ∧
        ∀ i : Fin d, Φ ⟨x i, StarSubalgebra.subset_cstarGen _
          (Submodule.apply_mem_opSysOfTuple x i)⟩ = a i := by
  let B := StarSubalgebra.cstarGen (Submodule.opSysOfTuple x : Set A)
  constructor
  · intro ha
    obtain ⟨Φ, hΦ1, hval⟩ := mem_matrixRange_iff_exists_ucp_ambient.mp ha
    let ΦB : B →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      { toLinearMap := Φ.toLinearMap.comp B.toSubmodule.subtype
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have hM' : 0 ≤ M.map B.toSubmodule.subtype :=
            map_nonneg (cstarMatrixMapHomMR k B.subtype.toNonUnitalStarAlgHom) hM
          have heq : M.map (Φ.toLinearMap.comp B.toSubmodule.subtype) =
              (M.map B.toSubmodule.subtype).map Φ := by ext i j; rfl
          exact heq ▸ Φ.map_cstarMatrix_nonneg _ hM' }
    exact ⟨ΦB, hΦ1, fun i ↦ hval i⟩
  · rintro ⟨Φ, hΦ1, hval⟩
    let incl : Submodule.opSysOfTuple x →ₗ[ℂ] B :=
      { toFun := fun s ↦ ⟨s.1, StarSubalgebra.subset_cstarGen _ s.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨Φ.toLinearMap.comp incl, ⟨hΦ1, fun k M hM ↦ ?_⟩, fun i ↦ hval i⟩
    have hM' : 0 ≤ M.map incl := by
      let fk := cstarMatrixMapHomMR k B.subtype.toNonUnitalStarAlgHom
      have hfk : Function.Injective fk := fun _ _ h ↦ by
        ext i j; exact congrArg (fun Z : CStarMatrix (Fin k) (Fin k) A ↦ Z i j) h
      have hle := (NonUnitalStarAlgHom.map_le_map_iff fk hfk (x := 0) (y := M.map incl)).symm
      rw [map_zero] at hle
      exact hle.mpr (by rwa [show fk (M.map incl) = M.map (Submodule.opSysOfTuple x).subtype from by
        ext i j; rfl])
    have heq : M.map (Φ.toLinearMap.comp incl) = (M.map incl).map Φ := by ext i j; rfl
    exact heq ▸ Φ.map_cstarMatrix_nonneg (M.map incl) hM'

omit [StarOrderedRing A] in
/-- The joint numerical range of a `d`-tuple `x : Fin d → A`: the set of tuples `i ↦ φ (x i)` as
`φ` ranges over states in `TauCeti.stateSpace A`. -/
def jointNumericalRange {d : ℕ} (x : Fin d → A) : Set (Fin d → ℂ) :=
  {z | ∃ φ ∈ TauCeti.stateSpace A, ∀ i : Fin d, φ (x i) = z i}

omit [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.jointNumericalRange`. -/
theorem jointNumericalRange_def {d : ℕ} (x : Fin d → A) :
    jointNumericalRange x = {z | ∃ φ ∈ TauCeti.stateSpace A, ∀ i : Fin d, φ (x i) = z i} := rfl

omit [StarOrderedRing A] in
/-- Membership characterization for `CStarAlgebra.jointNumericalRange`. -/
@[simp, grind =] theorem mem_jointNumericalRange_iff {d : ℕ} {x : Fin d → A} {z : Fin d → ℂ} :
    z ∈ jointNumericalRange x ↔ ∃ φ ∈ TauCeti.stateSpace A, ∀ i : Fin d, φ (x i) = z i := Iff.rfl

/-- Level `1` of `matrixRange x` coincides with `jointNumericalRange x` via
`CStarMatrix.toOneByOne`. -/
theorem mem_matrixRange_one_iff_mem_jointNumericalRange {d : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin 1) (Fin 1) ℂ} :
    a ∈ matrixRange x 1 ↔ (fun i ↦ a i 0 0) ∈ jointNumericalRange x := by
  let e := CStarMatrix.toOneByOne (Fin 1) ℂ ℂ
  rw [mem_matrixRange_iff_exists_ucp_ambient, mem_jointNumericalRange_iff]
  constructor
  · rintro ⟨Φ, hΦ1, hval⟩
    let φc : A →L[ℂ] ℂ :=
      e.symm.toNonUnitalStarAlgHom.toContinuousLinearMap.comp Φ.toContinuousLinearMap
    refine ⟨StrongDual.toWeakDual φc, TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun u hu ↦ ?_, ?_⟩,
      fun i ↦ ?_⟩
    · change 0 ≤ e.symm.toNonUnitalStarAlgHom (Φ u)
      exact map_nonneg e.symm.toNonUnitalStarAlgHom (map_nonneg Φ hu)
    · change e.symm (Φ 1) = 1; rw [hΦ1]; rfl
    · change e.symm (Φ (x i)) = a i 0 0; rw [hval i]; rfl
  · rintro ⟨φ, hφ, hval⟩
    let φL : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ).toLinearMap
    have hφ_pos : ∀ u : A, 0 ≤ u → 0 ≤ φL u := fun u hu ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ hu
    have hφ_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map φL := by
      intro k M hM
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      have hsum : (∑ i : Fin k, ∑ j : Fin k, star (v i) * (M.map φL) i j * v j) =
          φL (∑ i : Fin k, ∑ j : Fin k, star (v i • (1 : A)) * M i j * (v j • (1 : A))) := by
        simp only [map_sum, CStarMatrix.map_apply, star_smul, star_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      exact hφ_pos _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun i ↦ v i • (1 : A))
    let eLin : ℂ →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ := e.toStarAlgHom.toLinearMap
    let Φ : A →CP CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toLinearMap := eLin.comp φL
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have heq : M.map (eLin.comp φL) =
              cstarMatrixMapHomMR k e.toNonUnitalStarAlgHom (M.map φL) := by ext i j p q; rfl
          exact heq ▸ map_nonneg (cstarMatrixMapHomMR k e.toNonUnitalStarAlgHom) (hφ_cp k M hM) }
    refine ⟨Φ, ?_, fun i ↦ ?_⟩
    · ext p q
      have hp : p = 0 := Subsingleton.elim p 0; have hq : q = 0 := Subsingleton.elim q 0
      subst hp hq; exact TauCeti.map_one_of_mem_stateSpace hφ
    · ext p q
      have hp : p = 0 := Subsingleton.elim p 0; have hq : q = 0 := Subsingleton.elim q 0
      subst hp hq; exact hval i

/-- Pushing a tuple forward along a unital `⋆`-algebra homomorphism shrinks its matrix range. -/
theorem matrixRange_comp_starAlgHom_subset {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {d : ℕ} (x : Fin d → A) (π : A →⋆ₐ[ℂ] B) (n : ℕ) :
    matrixRange (π ∘ x) n ⊆ matrixRange x n := by
  intro a ha
  obtain ⟨Φ, hΦ1, hval⟩ := mem_matrixRange_iff_exists_ucp_ambient.mp ha
  refine mem_matrixRange_iff_exists_ucp_ambient.mpr
    ⟨{ toLinearMap := Φ.toLinearMap.comp π.toLinearMap
       map_cstarMatrix_nonneg' := fun k M hM ↦ by
         have heq : M.map (Φ.toLinearMap.comp π.toLinearMap) =
             (cstarMatrixMapHomMR k π.toNonUnitalStarAlgHom M).map Φ := by ext i j; rfl
         exact heq ▸ Φ.map_cstarMatrix_nonneg _
           (map_nonneg (cstarMatrixMapHomMR k π.toNonUnitalStarAlgHom) hM) },
     ?_, fun i ↦ by change Φ (π (x i)) = a i; exact hval i⟩
  change Φ (π 1) = 1; rw [map_one, hΦ1]

/-- Any point in `matrixRange x n` obeys the coordinatewise norm bound `‖a i‖ ≤ ‖x i‖`. -/
theorem norm_le_of_mem_matrixRange {d n : ℕ} {x : Fin d → A}
    {a : Fin d → CStarMatrix (Fin n) (Fin n) ℂ} (ha : a ∈ matrixRange x n) (i : Fin d) :
    ‖a i‖ ≤ ‖x i‖ := by
  obtain ⟨φ, hφ, hval⟩ := ha
  rw [← hval i]
  exact hφ.norm_le ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩

end MatrixRangeDefs

section DDSS

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma linearComb_eq_zero_of_matrixRange_subset {d : ℕ} {x : Fin d → A} {y : Fin d → B}
    (hsub : ∀ n ≥ 1, matrixRange y n ⊆ matrixRange x n)
    {c₀ : ℂ} {c₁ c₂ : Fin d → ℂ}
    (hx : c₀ • (1 : A) + ∑ i, c₁ i • x i + ∑ i, c₂ i • star (x i) = 0) :
    c₀ • (1 : B) + ∑ i, c₁ i • y i + ∑ i, c₂ i • star (y i) = 0 := by
  let z : B := c₀ • (1 : B) + ∑ i, c₁ i • y i + ∑ i, c₂ i • star (y i)
  have hzero (n : ℕ) (ψ : B →CP CStarMatrix (Fin n) (Fin n) ℂ) (hψ1 : ψ 1 = 1) : ψ z = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact i.elim0
    · have ha : (fun i ↦ ψ (y i)) ∈ matrixRange x n :=
        hsub n hn (mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨ψ, hψ1, fun _ ↦ rfl⟩)
      obtain ⟨φ, hφ, hval⟩ := ha
      have hψ_star (i : Fin d) : ψ (star (y i)) = star (ψ (y i)) := cp_map_star ψ (y i)
      have hφ_star (i : Fin d) :
          φ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ = star (ψ (y i)) := by
        rw [hφ.map_star (Submodule.apply_mem_opSysOfTuple x i), hval i]
      let u : Submodule.opSysOfTuple x :=
        c₀ • ⟨1, Submodule.one_mem_opSysOfTuple x⟩ +
        ∑ i, c₁ i • ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ +
        ∑ i, c₂ i • ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩
      have hu0 : u = 0 := Subtype.ext (by simpa [u] using hx)
      have hφu : φ u = 0 := by rw [hu0, map_zero]
      have heq : ψ z = φ u := by
        simp only [z, u, map_add, map_smul, map_sum, hψ1, hφ.map_one, hval, hψ_star, hφ_star]
      exact heq.trans hφu
  have hz_nn : 0 ≤ z := by
    refine cstarMatrix_one_entry_nonneg z ?_
    refine Submodule.cstarMatrix_nonneg_of_forall_ucp_cstarMatrix
      (CStarMatrix.toOneByOne (Fin 1) ℂ B z) fun n ψ hψ1 ↦ ?_
    have h0 : (CStarMatrix.toOneByOne (Fin 1) ℂ B z).map ψ = 0 := by
      ext i j p q
      have hval : ((CStarMatrix.toOneByOne (Fin 1) ℂ B z).map ψ) i j = ψ z := rfl
      rw [hval, hzero n ψ hψ1]; rfl
    rw [h0]
  have hneg_nn : 0 ≤ -z := by
    refine cstarMatrix_one_entry_nonneg (-z) ?_
    refine Submodule.cstarMatrix_nonneg_of_forall_ucp_cstarMatrix
      (CStarMatrix.toOneByOne (Fin 1) ℂ B (-z)) fun n ψ hψ1 ↦ ?_
    have h0 : (CStarMatrix.toOneByOne (Fin 1) ℂ B (-z)).map ψ = 0 := by
      ext i j p q
      have hval : ((CStarMatrix.toOneByOne (Fin 1) ℂ B (-z)).map ψ) i j = ψ (-z) := rfl
      rw [hval, map_neg, hzero n ψ hψ1, neg_zero]; rfl
    rw [h0]
  exact le_antisymm (neg_nonneg.mp hneg_nn) hz_nn

/-- **Davidson–Dor-On–Shalit–Solel (DDSS) Theorem (inclusion)**: `matrixRange y n ⊆ matrixRange x n`
for all `n ≥ 1` if and only if there is a UCP linear map `φ : opSysOfTuple x →ₗ[ℂ] opSysOfTuple y`
sending `x i` to `y i` for all `i`. -/
theorem matrixRange_subset_iff_exists_isUCPOn {d : ℕ} {x : Fin d → A} {y : Fin d → B} :
    (∀ n ≥ 1, matrixRange y n ⊆ matrixRange x n) ↔
      ∃ φ : Submodule.opSysOfTuple x →ₗ[ℂ] Submodule.opSysOfTuple y,
        (Submodule.opSysOfTuple x).IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple x)
          ((Submodule.opSysOfTuple y).subtype.comp φ) ∧
        ∀ i : Fin d, (φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ : B) = y i := by
  constructor
  · intro hsub
    have hex (u : Submodule.opSysOfTuple x) :
        ∃ (c₀ : ℂ) (c₁ c₂ : Fin d → ℂ),
          (u : A) = c₀ • (1 : A) + ∑ i, c₁ i • x i + ∑ i, c₂ i • star (x i) :=
      Submodule.mem_opSysOfTuple_iff_exists_comb.mp u.2
    let fVal (u : Submodule.opSysOfTuple x) : Submodule.opSysOfTuple y :=
      let c₀ := Classical.choose (hex u)
      let c₁ := Classical.choose (Classical.choose_spec (hex u))
      let c₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex u)))
      ⟨c₀ • (1 : B) + ∑ i, c₁ i • y i + ∑ i, c₂ i • star (y i),
        Submodule.mem_opSysOfTuple_iff_exists_comb.mpr ⟨c₀, c₁, c₂, rfl⟩⟩
    have hfVal_eq (u : Submodule.opSysOfTuple x) (c₀ : ℂ) (c₁ c₂ : Fin d → ℂ)
        (hu : (u : A) = c₀ • (1 : A) + ∑ i, c₁ i • x i + ∑ i, c₂ i • star (x i)) :
        (fVal u : B) = c₀ • (1 : B) + ∑ i, c₁ i • y i + ∑ i, c₂ i • star (y i) := by
      set a₀ := Classical.choose (hex u)
      set a₁ := Classical.choose (Classical.choose_spec (hex u))
      set a₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex u)))
      have ha : (u : A) = a₀ • (1 : A) + ∑ i, a₁ i • x i + ∑ i, a₂ i • star (x i) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex u)))
      have hdiffA : (a₀ - c₀) • (1 : A) + ∑ i, (a₁ i - c₁ i) • x i +
          ∑ i, (a₂ i - c₂ i) • star (x i) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        have h0 : (a₀ • (1 : A) + ∑ i, a₁ i • x i + ∑ i, a₂ i • star (x i)) -
            (c₀ • (1 : A) + ∑ i, c₁ i • x i + ∑ i, c₂ i • star (x i)) = 0 := by
          rw [← ha, ← hu, sub_self]
        rw [← h0]; abel
      have hdiffB := linearComb_eq_zero_of_matrixRange_subset hsub hdiffA
      simp only [sub_smul, Finset.sum_sub_distrib] at hdiffB
      change a₀ • (1 : B) + ∑ i, a₁ i • y i + ∑ i, a₂ i • star (y i) = _
      rw [← sub_eq_zero, ← hdiffB]; abel
    let φ : Submodule.opSysOfTuple x →ₗ[ℂ] Submodule.opSysOfTuple y :=
      { toFun := fVal
        map_add' := fun u v ↦ by
          obtain ⟨a₀, a₁, a₂, ha⟩ := hex u; obtain ⟨b₀, b₁, b₂, hb⟩ := hex v
          apply Subtype.ext
          rw [Submodule.coe_add, hfVal_eq u a₀ a₁ a₂ ha, hfVal_eq v b₀ b₁ b₂ hb,
            hfVal_eq (u + v) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (by
              simp only [Submodule.coe_add, ha, hb, Pi.add_apply, add_smul,
                Finset.sum_add_distrib]; abel)]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun c u ↦ by
          obtain ⟨a₀, a₁, a₂, ha⟩ := hex u
          apply Subtype.ext
          rw [RingHom.id_apply, SetLike.val_smul, hfVal_eq u a₀ a₁ a₂ ha,
            hfVal_eq (c • u) (c * a₀) (fun i ↦ c * a₁ i) (fun i ↦ c * a₂ i) (by
              simp only [SetLike.val_smul, ha, smul_add, Finset.smul_sum, smul_smul])]
          simp only [smul_add, Finset.smul_sum, smul_smul] }
    have hφ1 : (φ ⟨1, Submodule.one_mem_opSysOfTuple x⟩ : B) = 1 := by
      have h := hfVal_eq ⟨1, Submodule.one_mem_opSysOfTuple x⟩ 1 0 0 (by simp)
      simpa [φ] using h
    have hφx (i : Fin d) : (φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ : B) = y i := by
      have h := hfVal_eq ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩
        0 (Pi.single i 1) 0 (by simp [Pi.single_apply])
      simpa [φ, Pi.single_apply] using h
    refine ⟨φ, ⟨hφ1, fun k M hM ↦ ?_⟩, hφx⟩
    refine Submodule.cstarMatrix_nonneg_of_forall_ucp_cstarMatrix
      (M.map ((Submodule.opSysOfTuple y).subtype.comp φ)) fun n ψ hψ1 ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show (M.map ((Submodule.opSysOfTuple y).subtype.comp φ)).map ψ = 0 from by
        ext _ _ i; exact i.elim0]
    · have ha : (fun i ↦ ψ (y i)) ∈ matrixRange x n :=
        hsub n hn (mem_matrixRange_iff_exists_ucp_ambient.mpr ⟨ψ, hψ1, fun _ ↦ rfl⟩)
      obtain ⟨χ, hχ, hχval⟩ := ha
      have hψ_star (i : Fin d) : ψ (star (y i)) = star (ψ (y i)) := cp_map_star ψ (y i)
      have hχ_star (i : Fin d) :
          χ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ = star (ψ (y i)) := by
        rw [hχ.map_star (Submodule.apply_mem_opSysOfTuple x i), hχval i]
      have hcomp_eq (u : Submodule.opSysOfTuple x) : ψ (φ u : B) = χ u := by
        obtain ⟨c₀, c₁, c₂, hu⟩ := hex u
        have hu_eq : u = c₀ • ⟨1, Submodule.one_mem_opSysOfTuple x⟩ +
            ∑ i, c₁ i • ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ +
            ∑ i, c₂ i • ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ :=
          Subtype.ext (by simpa using hu)
        have hφu : (φ u : B) = c₀ • (1 : B) + ∑ i, c₁ i • y i + ∑ i, c₂ i • star (y i) :=
          hfVal_eq u c₀ c₁ c₂ hu
        rw [hφu, hu_eq]
        simp only [map_add, map_smul, map_sum, hψ1, hχ.map_one, hχval, hψ_star, hχ_star]
      have hmap : (M.map ((Submodule.opSysOfTuple y).subtype.comp φ)).map ψ = M.map χ := by
        ext p q r s
        exact congrArg (fun Z : CStarMatrix (Fin n) (Fin n) ℂ ↦ Z r s) (hcomp_eq (M p q))
      exact hmap ▸ hχ.2 k M hM
  · rintro ⟨φ, hφ, hval⟩ n _ a ha
    obtain ⟨ψ, hψ1, hψval⟩ := mem_matrixRange_iff_exists_ucp_ambient.mp ha
    refine ⟨ψ.toLinearMap.comp ((Submodule.opSysOfTuple y).subtype.comp φ),
      ⟨?_, isCompletelyPositiveOn_comp_cp hφ.2 ψ⟩,
      fun i ↦ by
        change ψ (φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ : B) = a i
        rw [hval i, hψval i]⟩
    change ψ (((Submodule.opSysOfTuple y).subtype.comp φ) ⟨1, Submodule.one_mem_opSysOfTuple x⟩) = 1
    rw [hφ.1, hψ1]

/-- **Davidson–Dor-On–Shalit–Solel (DDSS) Theorem (equality)**: `matrixRange x n = matrixRange y n`
for all `n ≥ 1` if and only if there is a unital complete order isomorphism
`e : opSysOfTuple x ≃ₗ[ℂ] opSysOfTuple y` sending `x i` to `y i` for all `i`. -/
theorem matrixRange_eq_iff_exists_isUCOIso {d : ℕ} {x : Fin d → A} {y : Fin d → B} :
    (∀ n ≥ 1, matrixRange x n = matrixRange y n) ↔
      ∃ e : Submodule.opSysOfTuple x ≃ₗ[ℂ] Submodule.opSysOfTuple y,
        Submodule.IsUCOIso (Submodule.opSysOfTuple x) (Submodule.opSysOfTuple y)
          (Submodule.isOperatorSystem_opSysOfTuple x)
          (Submodule.isOperatorSystem_opSysOfTuple y) e ∧
        ∀ i : Fin d, (e ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ : B) = y i := by
  constructor
  · intro heq
    obtain ⟨φ, hφ, hφx⟩ := matrixRange_subset_iff_exists_isUCPOn.mp
      (fun n hn ↦ (heq n hn).symm.subset)
    obtain ⟨ψ, hψ, hψy⟩ := matrixRange_subset_iff_exists_isUCPOn.mp
      (fun n hn ↦ (heq n hn).subset)
    have hφ1 : φ ⟨1, Submodule.one_mem_opSysOfTuple x⟩ = ⟨1, Submodule.one_mem_opSysOfTuple y⟩ :=
      Subtype.ext hφ.1
    have hψ1 : ψ ⟨1, Submodule.one_mem_opSysOfTuple y⟩ = ⟨1, Submodule.one_mem_opSysOfTuple x⟩ :=
      Subtype.ext hψ.1
    have hφs (i : Fin d) :
        (φ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ : B) = star (y i) := by
      simpa [hφx i] using hφ.map_star (Submodule.apply_mem_opSysOfTuple x i)
    have hψs (i : Fin d) :
        (ψ ⟨star (y i), Submodule.star_apply_mem_opSysOfTuple y i⟩ : A) = star (x i) := by
      simpa [hψy i] using hψ.map_star (Submodule.apply_mem_opSysOfTuple y i)
    have hφx' (i : Fin d) : φ ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ =
        ⟨y i, Submodule.apply_mem_opSysOfTuple y i⟩ := Subtype.ext (hφx i)
    have hφs' (i : Fin d) : φ ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ =
        ⟨star (y i), Submodule.star_apply_mem_opSysOfTuple y i⟩ := Subtype.ext (hφs i)
    have hψy' (i : Fin d) : ψ ⟨y i, Submodule.apply_mem_opSysOfTuple y i⟩ =
        ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ := Subtype.ext (hψy i)
    have hψs' (i : Fin d) : ψ ⟨star (y i), Submodule.star_apply_mem_opSysOfTuple y i⟩ =
        ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ := Subtype.ext (hψs i)
    have hleft : ∀ u : Submodule.opSysOfTuple x, ψ (φ u) = u := fun u ↦ by
      obtain ⟨c₀, c₁, c₂, hu⟩ := Submodule.mem_opSysOfTuple_iff_exists_comb.mp u.2
      have hu_eq : u = c₀ • ⟨1, Submodule.one_mem_opSysOfTuple x⟩ +
          ∑ i, c₁ i • ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ +
          ∑ i, c₂ i • ⟨star (x i), Submodule.star_apply_mem_opSysOfTuple x i⟩ :=
        Subtype.ext (by simpa using hu)
      conv_lhs => rw [hu_eq]
      simp only [map_add, map_smul, map_sum, hφ1, hψ1, hφx', hφs', hψy', hψs']
      exact hu_eq.symm
    have hright : ∀ v : Submodule.opSysOfTuple y, φ (ψ v) = v := fun v ↦ by
      obtain ⟨c₀, c₁, c₂, hv⟩ := Submodule.mem_opSysOfTuple_iff_exists_comb.mp v.2
      have hv_eq : v = c₀ • ⟨1, Submodule.one_mem_opSysOfTuple y⟩ +
          ∑ i, c₁ i • ⟨y i, Submodule.apply_mem_opSysOfTuple y i⟩ +
          ∑ i, c₂ i • ⟨star (y i), Submodule.star_apply_mem_opSysOfTuple y i⟩ :=
        Subtype.ext (by simpa using hv)
      conv_lhs => rw [hv_eq]
      simp only [map_add, map_smul, map_sum, hφ1, hψ1, hφx', hφs', hψy', hψs']
      exact hv_eq.symm
    let e : Submodule.opSysOfTuple x ≃ₗ[ℂ] Submodule.opSysOfTuple y :=
      LinearEquiv.ofLinearMap φ ψ (LinearMap.ext hright) (LinearMap.ext hleft)
    exact ⟨e, ⟨hφ1, hφ.2, hψ.2⟩, hφx⟩
  · rintro ⟨e, he, hex⟩ n hn
    refine Set.Subset.antisymm ?_ ?_
    · refine matrixRange_subset_iff_exists_isUCPOn.mpr
        ⟨e.symm.toLinearMap, ⟨congrArg Subtype.val he.symm.1, he.2.2⟩, fun i ↦ ?_⟩ n hn
      have hi : e ⟨x i, Submodule.apply_mem_opSysOfTuple x i⟩ =
          ⟨y i, Submodule.apply_mem_opSysOfTuple y i⟩ := Subtype.ext (hex i)
      exact congrArg Subtype.val (e.symm_apply_eq.mpr hi.symm)
    · exact matrixRange_subset_iff_exists_isUCPOn.mpr
        ⟨e.toLinearMap, ⟨congrArg Subtype.val he.1, he.2.1⟩, hex⟩ n hn

end DDSS

end CStarAlgebra

end
