module

public import PaperLib.LinearAlgebra.CliffordAlgebra.Vahlen.CliffordTransformer
public import PaperLib.LinearAlgebra.CliffordAlgebra.Vahlen.PseudoDeterminant
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.ReverseNorm

/-!
# The Precise Form of Ahlfors's Clifford–Vahlen Matrix Theorem

Specializing `PaperLib.Matrix.ahlforsAdjugate` and `PaperLib.Matrix.ahlforsPseudoDet` to
Clifford reversion `(CliffordAlgebra.reverseOp (Q := Q)).toRingHom`, this module establishes:
1. Elementary matrices `PaperLib.CliffordAlgebra.vahlenTransvection` ($T_v$) and
   `PaperLib.CliffordAlgebra.vahlenSymplecticJ` ($J_-$),
   `PaperLib.CliffordAlgebra.extendedLipschitzGroup` ($\Gamma(Q)$),
   `PaperLib.CliffordAlgebra.extendedCliffordNorm`,
   `PaperLib.CliffordAlgebra.extendedLipschitzReverse`,
   `PaperLib.CliffordAlgebra.IsExtendedLipschitzOrZero` ($\Gamma_0(Q)$), and the one-sided,
   two-sided, and naive classes.
2. Three-way equivalence (`PaperLib.CliffordAlgebra.isOneSidedAhlforsMatrix_tfae`) and unique
   Bruhat factorizations over any field $K$ (`Invertible (2 : K)`) and quadratic space $(V, Q)$.
3. On anisotropic $(V, Q)$, `PaperLib.CliffordAlgebra.cliffordVahlenGroup` ($\mathrm{GV}(Q)$),
   `PaperLib.CliffordAlgebra.vahlenPseudoDetHom`, normal kernel
   `PaperLib.CliffordAlgebra.specialCliffordVahlenGroup`, and generation by
   $T_v$, $J_-$, $D_{u, \delta(u^*)^{-1}}$.
4. Maks's rank-four counterexample ($D_{w, w}$, $T_{e_3}$, $D_{w, w} T_{e_3}$) over $K$ and
   anisotropic $(\mathbb{Q}^4, Q_4)$, plus nontrivial existential witnesses.

## Main declarations
* `PaperLib.CliffordAlgebra.vahlenTransvection`, `PaperLib.CliffordAlgebra.vahlenSymplecticJ`,
  `PaperLib.CliffordAlgebra.extendedLipschitzGroup`,
  `PaperLib.CliffordAlgebra.extendedCliffordNorm`,
  `PaperLib.CliffordAlgebra.extendedLipschitzReverse`,
  `PaperLib.CliffordAlgebra.IsExtendedLipschitzOrZero`
* `PaperLib.CliffordAlgebra.IsOneSidedAhlforsMatrix`,
  `PaperLib.CliffordAlgebra.IsTwoSidedVahlenMatrix`,
  `PaperLib.CliffordAlgebra.IsNaiveAhlforsMatrix`,
  `PaperLib.CliffordAlgebra.isOneSidedAhlforsMatrix_tfae`,
  `PaperLib.CliffordAlgebra.bruhatFactorization_of_lowerLeft_eq_zero`,
  `PaperLib.CliffordAlgebra.bruhatFactorization_of_lowerLeft_ne_zero`
* `PaperLib.CliffordAlgebra.cliffordVahlenGroup`, `PaperLib.CliffordAlgebra.vahlenPseudoDetHom`,
  `PaperLib.CliffordAlgebra.specialCliffordVahlenGroup`,
  `PaperLib.CliffordAlgebra.closure_vahlenElementaryGenerators_eq_cliffordVahlenGroup`,
  `PaperLib.CliffordAlgebra.maks_counterexample_rat`

## References
* Lars V. Ahlfors, *Möbius Transformations in Several Dimensions*, Ordway Professorship Lectures
  in Mathematics, University of Minnesota, Minneapolis, MN, 1981.
* Lars V. Ahlfors, *Clifford Numbers and Möbius Transformations in R^n*, in *Clifford Algebras
  and Their Applications in Mathematical Physics*, D. Reidel Publishing Co., Dordrecht, 1986,
  167–175, <https://doi.org/10.1007/978-94-009-4728-3_15>.
* Jürgen Elstrodt, Fritz Grunewald, and Jens Mennicke, *Vahlen's group of Clifford matrices and
  spin-groups*, Mathematische Zeitschrift **196** (1987), 369–390,
  <https://doi.org/10.1007/bf01200359>.
* John E. Gilbert and Margaret A. M. Murray, *Clifford Algebras and Dirac Operators in Harmonic
  Analysis*, Cambridge Studies in Advanced Mathematics **26**, Cambridge University Press,
  Cambridge, 1991, <https://doi.org/10.1017/cbo9780511611582>.
* Peter L. Waterman, *Möbius Transformations in Several Dimensions*, Advances in Mathematics
  **101** (1993), 87–113, <https://doi.org/10.1006/aima.1993.1043>.
* Pertti Lounesto, *Clifford Algebras and Spinors*, 2nd ed., London Mathematical Society Lecture
  Note Series **286**, Cambridge University Press, Cambridge, 2001,
  <https://doi.org/10.1017/cbo9780511526022>.
-/

public section

namespace PaperLib.CliffordAlgebra

open _root_.CliffordAlgebra
open PaperLib.Matrix
local notation "ClMat" => Matrix (Fin 2) (Fin 2)

section ElementaryAndClasses
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
local notation "ClQ" => CliffordAlgebra Q
local notation "ιRange" => LinearMap.range (ι Q)
local notation "revHom" => AlgHom.toRingHom (reverseOp (Q := Q))
local notation "revAdj" => PaperLib.Matrix.ahlforsAdjugate (AlgHom.toRingHom (reverseOp (Q := Q)))
local notation "revPDet" => PaperLib.Matrix.ahlforsPseudoDet (AlgHom.toRingHom (reverseOp (Q := Q)))

/-- The upper-triangular Clifford transvection matrix `Matrix.of ![![1, ι Q v], ![0, 1]]`. -/
def vahlenTransvection (Q : QuadraticForm R M) (v : M) : ClMat (CliffordAlgebra Q) :=
  Matrix.of ![![1, ι Q v], ![0, 1]]

/-- Explicit matrix formula defining `PaperLib.CliffordAlgebra.vahlenTransvection`. -/
theorem vahlenTransvection_def (Q : QuadraticForm R M) (v : M) :
    vahlenTransvection Q v = Matrix.of ![![1, ι Q v], ![0, 1]] := by rfl

/-- The `(0, 0)` entry of `vahlenTransvection Q v` is `1`. -/
@[simp, grind =] theorem vahlenTransvection_apply_zero_zero (v : M) :
    vahlenTransvection Q v 0 0 = 1 := by rfl

/-- The `(0, 1)` entry of `vahlenTransvection Q v` is `ι Q v`. -/
@[simp, grind =] theorem vahlenTransvection_apply_zero_one (v : M) :
    vahlenTransvection Q v 0 1 = ι Q v := by rfl

/-- The `(1, 0)` entry of `vahlenTransvection Q v` is `0`. -/
@[simp, grind =] theorem vahlenTransvection_apply_one_zero (v : M) :
    vahlenTransvection Q v 1 0 = 0 := by rfl

/-- The `(1, 1)` entry of `vahlenTransvection Q v` is `1`. -/
@[simp, grind =] theorem vahlenTransvection_apply_one_one (v : M) :
    vahlenTransvection Q v 1 1 = 1 := by rfl

/-- The transvection matrix at `0 : M` is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem vahlenTransvection_zero : vahlenTransvection Q (0 : M) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplying two transvection matrices adds their underlying vectors. -/
theorem vahlenTransvection_add (u v : M) :
    vahlenTransvection Q (u + v) = vahlenTransvection Q u * vahlenTransvection Q v := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The Ahlfors adjugate of `vahlenTransvection Q v` is `vahlenTransvection Q (-v)`. -/
@[simp, grind =] theorem ahlforsAdjugate_vahlenTransvection (v : M) :
    PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q) : ClQ →+* ClQᵐᵒᵖ) (vahlenTransvection Q v) =
      vahlenTransvection Q (-v) := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Ahlfors pseudo-determinant of `vahlenTransvection Q v` is `1`. -/
@[simp, grind =] theorem ahlforsPseudoDet_vahlenTransvection (v : M) :
    PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q :=
      Q) : ClQ →+* ClQᵐᵒᵖ) (vahlenTransvection Q v) = 1 := by
  rw [PaperLib.Matrix.ahlforsPseudoDet_of_lowerLeft_eq_zero _ (vahlenTransvection_apply_one_zero v)]
  simp

/-- The standard symplectic inversion matrix `Matrix.of ![![0, -1], ![1, 0]]`. -/
def vahlenSymplecticJ (Q : QuadraticForm R M) : ClMat (CliffordAlgebra Q) :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Explicit matrix formula defining `PaperLib.CliffordAlgebra.vahlenSymplecticJ`. -/
theorem vahlenSymplecticJ_def (Q : QuadraticForm R M) :
    vahlenSymplecticJ Q = Matrix.of ![![0, -1], ![1, 0]] := by rfl

/-- The `(0, 0)` entry of `vahlenSymplecticJ Q` is `0`. -/
@[simp, grind =] theorem vahlenSymplecticJ_apply_zero_zero : vahlenSymplecticJ Q 0 0 = 0 := by rfl

/-- The `(0, 1)` entry of `vahlenSymplecticJ Q` is `-1`. -/
@[simp, grind =] theorem vahlenSymplecticJ_apply_zero_one : vahlenSymplecticJ Q 0 1 = -1 := by rfl

/-- The `(1, 0)` entry of `vahlenSymplecticJ Q` is `1`. -/
@[simp, grind =] theorem vahlenSymplecticJ_apply_one_zero : vahlenSymplecticJ Q 1 0 = 1 := by rfl

/-- The `(1, 1)` entry of `vahlenSymplecticJ Q` is `0`. -/
@[simp, grind =] theorem vahlenSymplecticJ_apply_one_one : vahlenSymplecticJ Q 1 1 = 0 := by rfl

/-- The Ahlfors adjugate of `vahlenSymplecticJ Q` is `-vahlenSymplecticJ Q`. -/
@[simp, grind =] theorem ahlforsAdjugate_vahlenSymplecticJ :
    PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q) : ClQ →+* ClQᵐᵒᵖ) (vahlenSymplecticJ Q) =
      -vahlenSymplecticJ Q := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Ahlfors pseudo-determinant of `vahlenSymplecticJ Q` is `1`. -/
@[simp, grind =] theorem ahlforsPseudoDet_vahlenSymplecticJ :
    PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q :=
      Q) : ClQ →+* ClQᵐᵒᵖ) (vahlenSymplecticJ Q) = 1 := by
  simp [PaperLib.Matrix.ahlforsPseudoDet_def]

/-- Squaring `vahlenSymplecticJ Q` yields `-1`. -/
@[simp, grind =] theorem vahlenSymplecticJ_mul_self :
    vahlenSymplecticJ Q * vahlenSymplecticJ Q = -1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Extended Lipschitz subgroup `Γ(Q)` generated by scalar units and `lipschitzGroup Q`. -/
def extendedLipschitzGroup (Q : QuadraticForm R M) : Subgroup (CliffordAlgebra Q)ˣ :=
  Subgroup.map (Units.map (algebraMap R (CliffordAlgebra Q)).toMonoidHom) ⊤ ⊔ lipschitzGroup Q

/-- Explicit subgroup join formula defining `PaperLib.CliffordAlgebra.extendedLipschitzGroup`. -/
theorem extendedLipschitzGroup_def (Q : QuadraticForm R M) : extendedLipschitzGroup Q =
    Subgroup.map (Units.map (algebraMap R (CliffordAlgebra Q)).toMonoidHom) ⊤ ⊔
      lipschitzGroup Q := by rfl

/-- `lipschitzGroup Q` is contained in `extendedLipschitzGroup Q`. -/
theorem lipschitzGroup_le_extendedLipschitzGroup : lipschitzGroup Q ≤ extendedLipschitzGroup Q :=
  le_sup_right

/-- Every central scalar unit belongs to `extendedLipschitzGroup Q`. -/
theorem unitsMap_algebraMap_mem_extendedLipschitzGroup (r : Rˣ) :
    Units.map (algebraMap R ClQ).toMonoidHom r ∈ extendedLipschitzGroup Q :=
  Subgroup.mem_sup_left ⟨r, Subgroup.mem_top r, rfl⟩

/-- Every invertible vector unit `unitι Q u` lies in `extendedLipschitzGroup Q`. -/
theorem unitι_mem_extendedLipschitzGroup (u : M) [Invertible (Q u)] :
    unitι Q u ∈ extendedLipschitzGroup Q :=
  lipschitzGroup_le_extendedLipschitzGroup (unitι_mem_lipschitzGroup u)

/-- The unit `-1` belongs to `extendedLipschitzGroup Q`. -/
@[simp] theorem neg_one_mem_extendedLipschitzGroup : (-1 : ClQˣ) ∈ extendedLipschitzGroup Q := by
  simpa using unitsMap_algebraMap_mem_extendedLipschitzGroup (Q := Q) (-1 : Rˣ)

/-- Whenever `Q` represents a unit in `R`, `extendedLipschitzGroup Q` equals `lipschitzGroup Q`. -/
theorem extendedLipschitzGroup_eq_lipschitzGroup (hQ : ∃ u₀ : M, IsUnit (Q u₀)) :
    extendedLipschitzGroup Q = lipschitzGroup Q := by
  rw [extendedLipschitzGroup_def, sup_eq_right]
  rintro _ ⟨r, -, rfl⟩; exact unitsMap_algebraMap_mem_lipschitzGroup hQ r

private instance instNormalScalarUnitsMap :
    (Subgroup.map (Units.map (algebraMap R ClQ).toMonoidHom) ⊤).Normal where
  conj_mem := by
    rintro _ ⟨r, -, rfl⟩ g; refine ⟨r, Subgroup.mem_top r, Units.ext ?_⟩
    simp only [Units.val_mul, Units.coe_map]
    change algebraMap R ClQ (r : R) = ↑g * algebraMap R _ (r : R) * ↑g⁻¹
    rw [← Algebra.commutes (r : R) (g : ClQ), mul_assoc, Units.mul_inv, mul_one]

/-- Membership in `extendedLipschitzGroup Q` as a central scalar unit times a Lipschitz unit. -/
theorem mem_extendedLipschitzGroup_iff {u : ClQˣ} :
    u ∈ extendedLipschitzGroup Q ↔ ∃ (r : Rˣ) (w : ClQˣ), w ∈ lipschitzGroup Q ∧
      Units.map (algebraMap R ClQ).toMonoidHom r * w = u := by
  rw [extendedLipschitzGroup_def, Subgroup.mem_sup_of_normal_left]
  exact ⟨fun ⟨_, ⟨r, _, hr⟩, w, hw, h⟩ ↦ ⟨r, w, hw, hr ▸ h⟩,
    fun ⟨r, w, hw, h⟩ ↦ ⟨_, ⟨r, Subgroup.mem_top r, rfl⟩, w, hw, h⟩⟩

/-- The extended Lipschitz set `Γ₀(Q) = Γ(Q) ∪ {0}` inside `CliffordAlgebra Q`. -/
def IsExtendedLipschitzOrZero (Q : QuadraticForm R M) (x : CliffordAlgebra Q) : Prop :=
  x = 0 ∨ ∃ u ∈ extendedLipschitzGroup Q, (u : CliffordAlgebra Q) = x

/-- Explicit equation defining `PaperLib.CliffordAlgebra.IsExtendedLipschitzOrZero`. -/
theorem isExtendedLipschitzOrZero_def (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    IsExtendedLipschitzOrZero Q x =
      (x = 0 ∨ ∃ u ∈ extendedLipschitzGroup Q, (u : CliffordAlgebra Q) = x) := by rfl

/-- Logical equivalence characterizing `PaperLib.CliffordAlgebra.IsExtendedLipschitzOrZero`. -/
@[grind =] theorem isExtendedLipschitzOrZero_iff {x : ClQ} :
    IsExtendedLipschitzOrZero Q x ↔ x = 0 ∨ ∃ u ∈ extendedLipschitzGroup Q, (u : ClQ) = x := Iff.rfl

/-- `0` lies in `IsExtendedLipschitzOrZero Q`. -/
@[simp] theorem isExtendedLipschitzOrZero_zero : IsExtendedLipschitzOrZero Q 0 := Or.inl rfl

/-- `1` lies in `IsExtendedLipschitzOrZero Q`. -/
@[simp] theorem isExtendedLipschitzOrZero_one : IsExtendedLipschitzOrZero Q 1 :=
  Or.inr ⟨1, one_mem _, rfl⟩

/-- Every unit in `extendedLipschitzGroup Q` lies in `IsExtendedLipschitzOrZero Q`. -/
theorem IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup {u : ClQˣ}
    (hu : u ∈ extendedLipschitzGroup Q) : IsExtendedLipschitzOrZero Q (u : ClQ) :=
  Or.inr ⟨u, hu, rfl⟩

/-- `IsExtendedLipschitzOrZero Q` is closed under multiplication. -/
theorem IsExtendedLipschitzOrZero.mul {x y : ClQ} (hx : IsExtendedLipschitzOrZero Q x)
    (hy : IsExtendedLipschitzOrZero Q y) : IsExtendedLipschitzOrZero Q (x * y) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩; · simp
  rcases hy with rfl | ⟨v, hv, rfl⟩; exacts [by simp, Or.inr ⟨u * v, mul_mem hu hv, rfl⟩]

/-- `IsExtendedLipschitzOrZero Q` is closed under negation. -/
theorem IsExtendedLipschitzOrZero.neg {x : ClQ} (hx : IsExtendedLipschitzOrZero Q x) :
    IsExtendedLipschitzOrZero Q (-x) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  exacts [by simp, Or.inr ⟨-1 * u, mul_mem neg_one_mem_extendedLipschitzGroup hu, by simp⟩]

/-- Negation preserves `IsExtendedLipschitzOrZero Q` in both directions. -/
@[simp, grind =] theorem isExtendedLipschitzOrZero_neg_iff {x : ClQ} :
    IsExtendedLipschitzOrZero Q (-x) ↔ IsExtendedLipschitzOrZero Q x :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Any nonzero element in `IsExtendedLipschitzOrZero Q` is a unit in `CliffordAlgebra Q`. -/
theorem IsExtendedLipschitzOrZero.isUnit {x : ClQ} (hx : IsExtendedLipschitzOrZero Q x)
    (hx0 : x ≠ 0) : IsUnit x := by obtain ⟨u, -, rfl⟩ := hx.resolve_left hx0; exact u.isUnit

/-- `IsExtendedLipschitzOrZero Q` is closed under `Ring.inverse`. -/
theorem IsExtendedLipschitzOrZero.ringInverse {x : ClQ} (hx : IsExtendedLipschitzOrZero Q x) :
    IsExtendedLipschitzOrZero Q (Ring.inverse x) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩; · simp
  rw [Ring.inverse_unit]; exact Or.inr ⟨u⁻¹, inv_mem hu, rfl⟩

/-- One-sided precise Ahlfors matrix: entries in `Γ₀(Q)`, vector row products, unit pseudo-det. -/
def IsOneSidedAhlforsMatrix (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) : Prop :=
  (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧ g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
    g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
    ∃ δ : Rˣ, PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q :=
      Q)).toRingHom g = algebraMap R _ (δ : R)

/-- Explicit equation defining `PaperLib.CliffordAlgebra.IsOneSidedAhlforsMatrix`. -/
theorem isOneSidedAhlforsMatrix_def (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) :
    IsOneSidedAhlforsMatrix Q g = ((∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
      g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
      ∃ δ : Rˣ, PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q := Q)).toRingHom g =
        algebraMap R _ (δ : R)) := by rfl

/-- Logical equivalence characterizing `PaperLib.CliffordAlgebra.IsOneSidedAhlforsMatrix`. -/
@[grind =] theorem isOneSidedAhlforsMatrix_iff {g : ClMat ClQ} :
    IsOneSidedAhlforsMatrix Q g ↔ (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ ιRange ∧ g 1 0 * reverse (g 1 1) ∈ ιRange ∧
      ∃ δ : Rˣ, revPDet g = algebraMap R _ (δ : R) := Iff.rfl

/-- Two-sided Vahlen matrix: entries in `Γ₀(Q)`, four vector products, two-sided unit adjugate. -/
def IsTwoSidedVahlenMatrix (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) : Prop :=
  (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧ g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
    g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
    reverse (g 0 1) * g 1 1 ∈ LinearMap.range (ι Q) ∧
    reverse (g 0 0) * g 1 0 ∈ LinearMap.range (ι Q) ∧
    ∃ δ : Rˣ, g * PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q :=
      Q)).toRingHom g = algebraMap R _ (δ : R) ∧
      PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g * g = algebraMap R _ (δ : R)

/-- Explicit equation defining `PaperLib.CliffordAlgebra.IsTwoSidedVahlenMatrix`. -/
theorem isTwoSidedVahlenMatrix_def (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) :
    IsTwoSidedVahlenMatrix Q g = ((∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
      g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
      reverse (g 0 1) * g 1 1 ∈ LinearMap.range (ι Q) ∧
      reverse (g 0 0) * g 1 0 ∈ LinearMap.range (ι Q) ∧
      ∃ δ : Rˣ, g * PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g =
        algebraMap R _ (δ : R) ∧ PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q :=
          Q)).toRingHom g * g =
        algebraMap R _ (δ : R)) := by rfl

/-- Logical equivalence characterizing `PaperLib.CliffordAlgebra.IsTwoSidedVahlenMatrix`. -/
@[grind =] theorem isTwoSidedVahlenMatrix_iff {g : ClMat ClQ} :
    IsTwoSidedVahlenMatrix Q g ↔ (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ ιRange ∧ g 1 0 * reverse (g 1 1) ∈ ιRange ∧
      reverse (g 0 1) * g 1 1 ∈ ιRange ∧ reverse (g 0 0) * g 1 0 ∈ ιRange ∧
      ∃ δ : Rˣ, g * revAdj g = algebraMap R _ (δ : R) ∧ revAdj g * g = algebraMap R _ (δ : R) :=
  Iff.rfl

/-- Naive Ahlfors matrix: scalar two-sided entry norms, vector row products, unit pseudo-det. -/
def IsNaiveAhlforsMatrix (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) : Prop :=
  (∀ i j, ∃ r : R, g i j * reverse (g i j) = algebraMap R _ r ∧
    reverse (g i j) * g i j = algebraMap R _ r) ∧ g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
    g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
    ∃ δ : Rˣ, PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q :=
      Q)).toRingHom g = algebraMap R _ (δ : R)

/-- Explicit equation defining `PaperLib.CliffordAlgebra.IsNaiveAhlforsMatrix`. -/
theorem isNaiveAhlforsMatrix_def (Q : QuadraticForm R M) (g : ClMat (CliffordAlgebra Q)) :
    IsNaiveAhlforsMatrix Q g = ((∀ i j, ∃ r : R, g i j * reverse (g i j) = algebraMap R _ r ∧
      reverse (g i j) * g i j = algebraMap R _ r) ∧
      g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
      g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
      ∃ δ : Rˣ, PaperLib.Matrix.ahlforsPseudoDet (reverseOp (Q := Q)).toRingHom g =
        algebraMap R _ (δ : R)) := by rfl

/-- Logical equivalence characterizing `PaperLib.CliffordAlgebra.IsNaiveAhlforsMatrix`. -/
@[grind =] theorem isNaiveAhlforsMatrix_iff {g : ClMat ClQ} :
    IsNaiveAhlforsMatrix Q g ↔ (∀ i j, ∃ r : R, g i j * reverse (g i j) = algebraMap R _ r ∧
      reverse (g i j) * g i j = algebraMap R _ r) ∧ g 0 0 * reverse (g 0 1) ∈ ιRange ∧
      g 1 0 * reverse (g 1 1) ∈ ιRange ∧ ∃ δ : Rˣ, revPDet g = algebraMap R _ (δ : R) := Iff.rfl

/-- The $2 \times 2$ identity matrix is a one-sided precise Ahlfors matrix. -/
@[simp] theorem isOneSidedAhlforsMatrix_one : IsOneSidedAhlforsMatrix Q 1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, by simp, by simp, ⟨1, by simp⟩⟩

/-- The $2 \times 2$ identity matrix is a two-sided Vahlen matrix. -/
@[simp] theorem isTwoSidedVahlenMatrix_one : IsTwoSidedVahlenMatrix Q 1 :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, by simp, by simp, by simp, by simp,
    ⟨1, by simp, by simp⟩⟩

/-- The $2 \times 2$ identity matrix is a naive Ahlfors matrix. -/
@[simp] theorem isNaiveAhlforsMatrix_one : IsNaiveAhlforsMatrix Q 1 := ⟨fun i j ↦ by
  fin_cases i <;> fin_cases j; exacts [⟨1, by simp, by simp⟩, ⟨0, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩], by simp, by simp, ⟨1, by simp⟩⟩

/-- The symplectic inversion matrix `vahlenSymplecticJ Q` is a one-sided precise Ahlfors matrix. -/
@[simp] theorem isOneSidedAhlforsMatrix_vahlenSymplecticJ :
    IsOneSidedAhlforsMatrix Q (vahlenSymplecticJ Q) :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [isExtendedLipschitzOrZero_neg_iff],
    by simp, by simp, ⟨1, by simp⟩⟩

/-- Every transvection matrix `vahlenTransvection Q v` is a naive Ahlfors matrix. -/
@[simp] theorem isNaiveAhlforsMatrix_vahlenTransvection (v : M) :
    IsNaiveAhlforsMatrix Q (vahlenTransvection Q v) := ⟨fun i j ↦ by
  fin_cases i <;> fin_cases j; exacts [⟨1, by simp, by simp⟩,
    ⟨Q v, by simp [ι_sq_scalar], by simp [ι_sq_scalar]⟩, ⟨0, by simp, by simp⟩,
    ⟨1, by simp, by simp⟩],
  by simp, by simp, ⟨1, by simp⟩⟩

private lemma reverse_eq_self_of_mem_range_ι {z : ClQ} (hz : z ∈ ιRange) : reverse z = z := by
  obtain ⟨v, rfl⟩ := hz; exact reverse_ι v

private lemma mul_ahlforsAdjugate_of_rows {g : ClMat ClQ} {δ : R}
    (hrow0 : g 0 0 * reverse (g 0 1) ∈ ιRange) (hrow1 : g 1 0 * reverse (g 1 1) ∈ ιRange)
    (hdet : revPDet g = algebraMap R _ δ) : g * revAdj g = algebraMap R _ δ :=
  (PaperLib.Matrix.mul_ahlforsAdjugate_eq_algebraMap_iff (τ := revHom) (fun x ↦ reverse_reverse x)
    (fun r ↦ reverse.commutes r) g δ).mpr
    ⟨hdet, reverse_eq_self_of_mem_range_ι hrow0, reverse_eq_self_of_mem_range_ι hrow1⟩

private lemma ahlforsAdjugate_mul_self_of_cols {g : ClMat ClQ} {δ : R}
    (hcol1 : reverse (g 0 1) * g 1 1 ∈ ιRange) (hcol0 : reverse (g 0 0) * g 1 0 ∈ ιRange)
    (hd : reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0 = algebraMap R _ δ) :
    revAdj g * g = algebraMap R _ δ :=
  (PaperLib.Matrix.ahlforsAdjugate_mul_self_eq_algebraMap_iff (τ :=
    revHom) (fun x ↦ reverse_reverse x)
    (fun r ↦ reverse.commutes r) g δ).mpr
    ⟨hd, reverse_eq_self_of_mem_range_ι hcol0, reverse_eq_self_of_mem_range_ι hcol1⟩

private lemma ahlforsPseudoDet_mul_of_oneSided {h g : ClMat ClQ} {δ₁ δ₂ : R}
    (hh : IsOneSidedAhlforsMatrix Q h) (hg : IsOneSidedAhlforsMatrix Q g)
    (hd₁ : revPDet h = algebraMap R _ δ₁) (hd₂ : revPDet g = algebraMap R _ δ₂) :
    revPDet (h * g) = algebraMap R _ (δ₁ * δ₂) :=
  (PaperLib.Matrix.ahlforsPseudoDet_mul_of_mul_ahlforsAdjugate
    (mul_ahlforsAdjugate_of_rows hh.2.1 hh.2.2.1 hd₁)
    (mul_ahlforsAdjugate_of_rows hg.2.1 hg.2.2.1 hd₂)).1

private lemma isOneSidedAhlforsMatrix_vahlenSymplecticJ_mul {g : ClMat ClQ}
    (hg : IsOneSidedAhlforsMatrix Q g) : IsOneSidedAhlforsMatrix Q (vahlenSymplecticJ Q * g) := by
  obtain ⟨δ, hdet⟩ := hg.2.2.2
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, isExtendedLipschitzOrZero_neg_iff, hg.1],
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hg.2.2.1,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hg.2.1, ⟨δ, by
      rw [ahlforsPseudoDet_mul_of_oneSided isOneSidedAhlforsMatrix_vahlenSymplecticJ hg
        (by rw [AlgHom.toRingHom_eq_coe, ahlforsPseudoDet_vahlenSymplecticJ, map_one]) hdet,
        one_mul]⟩⟩

private lemma isOneSidedAhlforsMatrix_mul_vahlenSymplecticJ {g : ClMat ClQ}
    (hg : IsOneSidedAhlforsMatrix Q g) : IsOneSidedAhlforsMatrix Q (g * vahlenSymplecticJ Q) := by
  obtain ⟨δ, hdet⟩ := hg.2.2.2
  have hneg {i : Fin 2} (hi : g i 0 * reverse (g i 1) ∈ ιRange) :
      (g * vahlenSymplecticJ Q) i 0 * reverse ((g * vahlenSymplecticJ Q) i 1) ∈ ιRange := by
    rw [show (g * vahlenSymplecticJ Q) i 0 * reverse ((g * vahlenSymplecticJ Q) i 1) =
      -(g i 0 * reverse (g i 1)) by
      rw [← reverse_eq_self_of_mem_range_ι hi]; simp [Matrix.mul_apply, Fin.sum_univ_two]]
    exact Submodule.neg_mem _ hi
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, isExtendedLipschitzOrZero_neg_iff, hg.1],
    hneg hg.2.1, hneg hg.2.2.1, ⟨δ, by
      rw [ahlforsPseudoDet_mul_of_oneSided hg isOneSidedAhlforsMatrix_vahlenSymplecticJ hdet
        (by rw [AlgHom.toRingHom_eq_coe, ahlforsPseudoDet_vahlenSymplecticJ, map_one]), mul_one]⟩⟩

/-- Explicit inverse formula `g⁻¹ = δ⁻¹ • ahlforsAdjugate g` for one-sided Ahlfors units. -/
theorem val_inv_eq_smul_ahlforsAdjugate_of_isOneSidedAhlforsMatrix {g : (ClMat ClQ)ˣ} {δ : Rˣ}
    (hg : IsOneSidedAhlforsMatrix Q (g : ClMat ClQ))
    (hdet : revPDet (g : ClMat ClQ) = algebraMap R _ (δ : R)) :
    (↑g⁻¹ : ClMat ClQ) = (↑δ⁻¹ : R) • revAdj (g : ClMat ClQ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [mul_smul_comm, mul_ahlforsAdjugate_of_rows hg.2.1 hg.2.2.1 hdet, Algebra.smul_def,
      ← map_mul, Units.inv_mul, map_one]

/-- `vahlenTransvection Q v` as a unit in `(Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q))ˣ`. -/
def vahlenTransvectionUnit (Q : QuadraticForm R M) (v : M) : (ClMat (CliffordAlgebra Q))ˣ :=
  ⟨vahlenTransvection Q v, vahlenTransvection Q (-v),
    by rw [← vahlenTransvection_add, add_neg_cancel, vahlenTransvection_zero],
    by rw [← vahlenTransvection_add, neg_add_cancel, vahlenTransvection_zero]⟩

/-- The underlying matrix of `vahlenTransvectionUnit Q v` is `vahlenTransvection Q v`. -/
@[simp, grind =] theorem val_vahlenTransvectionUnit (v : M) :
    (vahlenTransvectionUnit Q v : ClMat ClQ) = vahlenTransvection Q v := by rfl

/-- The underlying inverse matrix of `vahlenTransvectionUnit Q v` is `vahlenTransvection Q (-v)`. -/
@[simp, grind =] theorem val_inv_vahlenTransvectionUnit (v : M) :
    (↑(vahlenTransvectionUnit Q v)⁻¹ : ClMat ClQ) = vahlenTransvection Q (-v) := by rfl

/-- `vahlenSymplecticJ Q` packaged as a unit in `(Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q))ˣ`. -/
def vahlenSymplecticJUnit (Q : QuadraticForm R M) : (ClMat (CliffordAlgebra Q))ˣ :=
  ⟨vahlenSymplecticJ Q, -vahlenSymplecticJ Q, by rw [mul_neg, vahlenSymplecticJ_mul_self, neg_neg],
    by rw [neg_mul, vahlenSymplecticJ_mul_self, neg_neg]⟩

/-- The underlying matrix of `vahlenSymplecticJUnit Q` is `vahlenSymplecticJ Q`. -/
@[simp, grind =] theorem val_vahlenSymplecticJUnit :
    (vahlenSymplecticJUnit Q : ClMat ClQ) = vahlenSymplecticJ Q := by rfl

/-- The underlying inverse matrix of `vahlenSymplecticJUnit Q` is `-vahlenSymplecticJ Q`. -/
@[simp, grind =] theorem val_inv_vahlenSymplecticJUnit :
    (↑(vahlenSymplecticJUnit Q)⁻¹ : ClMat ClQ) = -vahlenSymplecticJ Q := by rfl
end ElementaryAndClasses

section InvertibleTwo
variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}
local notation "ClQ" => CliffordAlgebra Q
local notation "ιRange" => LinearMap.range (ι Q)
local notation "revAdj" => PaperLib.Matrix.ahlforsAdjugate (AlgHom.toRingHom (reverseOp (Q := Q)))
local notation "revPDet" => PaperLib.Matrix.ahlforsPseudoDet (AlgHom.toRingHom (reverseOp (Q := Q)))

/-- When `2` is invertible in `R`, every unit in `extendedLipschitzGroup Q` is a transformer. -/
theorem IsVahlenTransformer.of_mem_extendedLipschitzGroup {u : ClQˣ}
    (hu : u ∈ extendedLipschitzGroup Q) : IsVahlenTransformer Q (u : ClQ) := by
  obtain ⟨r, w, hw, rfl⟩ := mem_extendedLipschitzGroup_iff.mp hu; rw [Units.val_mul, Units.coe_map]
  exact (isVahlenTransformer_algebraMap (r : R)).mul (.of_mem_lipschitzGroup hw)

/-- When `2` is invertible in `R`, `IsExtendedLipschitzOrZero Q` consists of transformers. -/
theorem IsExtendedLipschitzOrZero.isVahlenTransformer {x : ClQ}
    (hx : IsExtendedLipschitzOrZero Q x) : IsVahlenTransformer Q x := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  exacts [isVahlenTransformer_zero, .of_mem_extendedLipschitzGroup hu]

/-- When `2` is invertible in `R`, every one-sided precise Ahlfors matrix is naive. -/
theorem IsOneSidedAhlforsMatrix.isNaiveAhlforsMatrix {g : ClMat ClQ}
    (hg : IsOneSidedAhlforsMatrix Q g) : IsNaiveAhlforsMatrix Q g :=
  ⟨fun i j ↦ (isVahlenTransformer_iff.mp (hg.1 i j).isVahlenTransformer).1, hg.2.1,
    hg.2.2.1, hg.2.2.2⟩

private theorem exists_reverse_mul_self_eq_algebraMap_extended (u : ClQˣ)
    (hu : u ∈ extendedLipschitzGroup Q) :
    ∃ r : Rˣ, reverse (u : ClQ) * (u : ClQ) = algebraMap R _ (r : R) := by
  obtain ⟨c, w, hw, rfl⟩ := mem_extendedLipschitzGroup_iff.mp hu
  refine ⟨c * c * cliffordNorm Q ⟨w, hw⟩, ?_⟩
  have hc : reverse (algebraMap R ClQ (c : R)) * algebraMap R _ (c : R) =
      algebraMap R _ ((c : R) * (c : R)) := by rw [reverse.commutes, map_mul]
  change reverse (algebraMap R ClQ (c : R) * (w : ClQ)) * (algebraMap R ClQ (c : R) * (w : ClQ)) = _
  rw [reverse_mul_mul_self_mul hc, reverse_mul_self_eq_algebraMap_cliffordNorm ⟨w, hw⟩, ← map_mul,
    Units.val_mul, Units.val_mul]

private noncomputable def extendedCliffordNormAux (u : extendedLipschitzGroup Q) : Rˣ :=
  (exists_reverse_mul_self_eq_algebraMap_extended u.1 u.2).choose

private theorem reverse_mul_self_eq_extendedCliffordNormAux (u : extendedLipschitzGroup Q) :
    reverse (u.1 : ClQ) * (u.1 : ClQ) = algebraMap R _ (extendedCliffordNormAux u : R) :=
  (exists_reverse_mul_self_eq_algebraMap_extended u.1 u.2).choose_spec

/-- The unit-valued reverse norm `u ↦ ν(u) ∈ Rˣ` on `extendedLipschitzGroup Q`. -/
noncomputable def extendedCliffordNorm (Q : QuadraticForm R M) :
    extendedLipschitzGroup Q →* Rˣ where
  toFun := extendedCliffordNormAux
  map_one' := Units.ext <| algebraMap_injective Q <| by
    simpa using (reverse_mul_self_eq_extendedCliffordNormAux (1 : extendedLipschitzGroup Q)).symm
  map_mul' u v := Units.ext <| algebraMap_injective Q <| by
    rw [Units.val_mul, map_mul, ← reverse_mul_self_eq_extendedCliffordNormAux (u * v),
      ← reverse_mul_self_eq_extendedCliffordNormAux v]
    exact reverse_mul_mul_self_mul (reverse_mul_self_eq_extendedCliffordNormAux u)

/-- The left reverse product `reverse u * u` equals `algebraMap R _ (extendedCliffordNorm Q u)`. -/
@[simp, grind =] theorem reverse_mul_self_eq_algebraMap_extendedCliffordNorm
    (u : extendedLipschitzGroup Q) : reverse ((u : ClQˣ) : ClQ) * ((u : ClQˣ) : ClQ) =
      algebraMap R _ (extendedCliffordNorm Q u : R) := reverse_mul_self_eq_extendedCliffordNormAux u

/-- The right reverse product `u * reverse u` equals `algebraMap R _ (extendedCliffordNorm Q u)`. -/
@[simp, grind =] theorem self_mul_reverse_eq_algebraMap_extendedCliffordNorm
    (u : extendedLipschitzGroup Q) : ((u : ClQˣ) : ClQ) * reverse ((u : ClQˣ) : ClQ) =
      algebraMap R _ (extendedCliffordNorm Q u : R) :=
  self_mul_reverse_of_reverse_mul_self (reverse_mul_self_eq_algebraMap_extendedCliffordNorm u)

/-- On `lipschitzGroup Q`, `extendedCliffordNorm Q` agrees with `cliffordNorm Q`. -/
@[simp, grind =] theorem extendedCliffordNorm_of_mem_lipschitzGroup (u : lipschitzGroup Q) :
    extendedCliffordNorm Q ⟨u.1, lipschitzGroup_le_extendedLipschitzGroup u.2⟩ =
      cliffordNorm Q u := Units.ext <| algebraMap_injective Q <| by
  rw [← reverse_mul_self_eq_algebraMap_extendedCliffordNorm,
    ← reverse_mul_self_eq_algebraMap_cliffordNorm]

/-- For every `u : extendedLipschitzGroup Q`, `(extendedCliffordNorm Q u : R) • u⁻¹ = reverse u`. -/
theorem reverse_coe_extendedLipschitzGroup (u : extendedLipschitzGroup Q) :
    reverse ((u : ClQˣ) : ClQ) = (extendedCliffordNorm Q u : R) • (((u : ClQˣ)⁻¹ : ClQˣ) : ClQ) :=
  by rw [← one_mul (reverse (u.1 : ClQ)), ← Units.inv_mul u.1, mul_assoc,
    self_mul_reverse_eq_algebraMap_extendedCliffordNorm, ← Algebra.commutes, ← Algebra.smul_def]

/-- Explicit inverse formula `u⁻¹ = (extendedCliffordNorm Q u)⁻¹ • reverse u` in `Γ(Q)`. -/
theorem inv_coe_extendedLipschitzGroup (u : extendedLipschitzGroup Q) :
    (((u : ClQˣ)⁻¹ : ClQˣ) : ClQ) =
      (↑(extendedCliffordNorm Q u)⁻¹ : R) • reverse ((u : ClQˣ) : ClQ) := by
  rw [reverse_coe_extendedLipschitzGroup, smul_smul, Units.inv_mul, one_smul]

/-- The reversed unit inside `extendedLipschitzGroup Q` whose underlying element is `reverse u`. -/
noncomputable def extendedLipschitzReverse (u : extendedLipschitzGroup Q) :
    extendedLipschitzGroup Q :=
  ⟨Units.map (algebraMap R ClQ).toMonoidHom (extendedCliffordNorm Q u) * u.1⁻¹,
    mul_mem (unitsMap_algebraMap_mem_extendedLipschitzGroup (extendedCliffordNorm Q u))
      (inv_mem u.2)⟩

/-- The underlying Clifford element of `extendedLipschitzReverse u` is `reverse u`. -/
@[simp, grind =] theorem coe_extendedLipschitzReverse (u : extendedLipschitzGroup Q) :
    ((extendedLipschitzReverse u : ClQˣ) : ClQ) = reverse ((u : ClQˣ) : ClQ) := by
  rw [extendedLipschitzReverse, Units.val_mul, Units.coe_map]
  change algebraMap R ClQ (extendedCliffordNorm Q u : R) * _ = _
  rw [← Algebra.smul_def, ← reverse_coe_extendedLipschitzGroup]

/-- Reversal preserves `IsExtendedLipschitzOrZero Q` when `2` is invertible in `R`. -/
theorem IsExtendedLipschitzOrZero.reverse {x : ClQ} (hx : IsExtendedLipschitzOrZero Q x) :
    IsExtendedLipschitzOrZero Q (CliffordAlgebra.reverse x) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩; · simp
  exact Or.inr ⟨(extendedLipschitzReverse ⟨u, hu⟩).1,
    (extendedLipschitzReverse ⟨u, hu⟩).2, coe_extendedLipschitzReverse ⟨u, hu⟩⟩

/-- Reversal preserves `IsExtendedLipschitzOrZero Q` in both directions when `2` is invertible. -/
@[simp, grind =] theorem isExtendedLipschitzOrZero_reverse_iff {x : ClQ} :
    IsExtendedLipschitzOrZero Q (CliffordAlgebra.reverse x) ↔ IsExtendedLipschitzOrZero Q x :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, fun h ↦ h.reverse⟩

private lemma reverse_ringInverse_of_extended {x : ClQ} (hx : IsExtendedLipschitzOrZero Q x) :
    CliffordAlgebra.reverse (Ring.inverse x) = Ring.inverse (CliffordAlgebra.reverse x) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩; · simp
  let uRev : ClQˣ := (extendedLipschitzReverse ⟨u, hu⟩).1
  have huRev : (uRev : ClQ) = CliffordAlgebra.reverse ↑u := coe_extendedLipschitzReverse ⟨u, hu⟩
  rw [Ring.inverse_unit u, ← huRev, Ring.inverse_unit uRev]; exact uRev.isUnit.mul_left_cancel
    (by rw [Units.mul_inv, huRev, ← reverse.map_mul, Units.inv_mul, reverse.map_one])

private lemma ahlforsPseudoDet_vahlenDiag (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    revPDet (Matrix.diagonal ![((u : ClQˣ) : ClQ),
      (δ : R) • Ring.inverse (reverse ((u : ClQˣ) : ClQ))]) = algebraMap R _ (δ : R) := by
  rw [PaperLib.Matrix.ahlforsPseudoDet_diagonal]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, unop_reverseOp]
  rw [LinearMap.map_smul, mul_smul_comm,
    ← reverse_ringInverse_of_extended (.of_mem_extendedLipschitzGroup u.2), reverse_reverse,
    Ring.inverse_unit u.1, Units.mul_inv, Algebra.smul_def, mul_one]

private lemma ahlforsAdjugate_vahlenDiag_mul (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    revAdj (Matrix.diagonal ![((u : ClQˣ) : ClQ),
      (δ : R) • Ring.inverse (reverse ((u : ClQˣ) : ClQ))]) *
      Matrix.diagonal ![((u : ClQˣ) : ClQ), (δ : R) • Ring.inverse (reverse ((u : ClQˣ) : ClQ))] =
      algebraMap R _ (δ : R) := ahlforsAdjugate_mul_self_of_cols (by simp) (by simp) <| by
  change reverse ((δ : R) • Ring.inverse (reverse (u.1 : ClQ))) * (u.1 : ClQ) - reverse 0 * 0 = _
  rw [map_zero, zero_mul, sub_zero, LinearMap.map_smul,
    ← reverse_ringInverse_of_extended (.of_mem_extendedLipschitzGroup u.2), reverse_reverse,
    smul_mul_assoc, Ring.inverse_unit u.1, Units.inv_mul, Algebra.smul_def, mul_one]

/-- The diagonal Vahlen generator `D_{u, δ (u^*)⁻¹}` packaged as a matrix unit. -/
noncomputable def vahlenDiagUnit (Q : QuadraticForm R M)
    (u : extendedLipschitzGroup Q) (δ : Rˣ) : (ClMat (CliffordAlgebra Q))ˣ :=
  PaperLib.Matrix.unitOfAhlforsAdjugate
    (mul_ahlforsAdjugate_of_rows (by simp) (by simp) (ahlforsPseudoDet_vahlenDiag u δ))
    (ahlforsAdjugate_vahlenDiag_mul u δ)

/-- The underlying matrix of `vahlenDiagUnit Q u δ` is
`Matrix.diagonal ![u, δ • Ring.inverse (reverse u)]`. -/
@[simp, grind =] theorem val_vahlenDiagUnit (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    (vahlenDiagUnit Q u δ : ClMat ClQ) = Matrix.diagonal ![((u : ClQˣ) : ClQ),
      (δ : R) • Ring.inverse (reverse ((u : ClQˣ) : ClQ))] := by
  rw [vahlenDiagUnit, PaperLib.Matrix.val_unitOfAhlforsAdjugate]

/-- The underlying inverse matrix of `vahlenDiagUnit Q u δ` is
`Matrix.diagonal ![Ring.inverse u, δ⁻¹ • reverse u]`. -/
@[simp, grind =] theorem val_inv_vahlenDiagUnit (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    (↑(vahlenDiagUnit Q u δ)⁻¹ : ClMat ClQ) = Matrix.diagonal ![Ring.inverse ((u : ClQˣ) : ClQ),
      (↑δ⁻¹ : R) • reverse ((u : ClQˣ) : ClQ)] := by
  rw [vahlenDiagUnit,
    PaperLib.Matrix.val_inv_unitOfAhlforsAdjugate]; ext i j; fin_cases i <;> fin_cases j
  exacts [by simp [← reverse_ringInverse_of_extended (.of_mem_extendedLipschitzGroup u.2),
    smul_smul, Units.inv_mul], by simp, by simp, by simp]

/-- The Ahlfors pseudo-determinant of `vahlenDiagUnit Q u δ` equals `algebraMap R _ (δ : R)`. -/
@[grind =] theorem ahlforsPseudoDet_vahlenDiagUnit (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    revPDet (vahlenDiagUnit Q u δ : ClMat ClQ) = algebraMap R _ (δ : R) := by
  rw [val_vahlenDiagUnit]; exact ahlforsPseudoDet_vahlenDiag u δ

/-- Every diagonal generator `vahlenDiagUnit Q u δ` is a one-sided precise Ahlfors matrix. -/
theorem isOneSidedAhlforsMatrix_vahlenDiagUnit (u : extendedLipschitzGroup Q) (δ : Rˣ) :
    IsOneSidedAhlforsMatrix Q (vahlenDiagUnit Q u δ) := by
  refine ⟨fun i j ↦ ?_, by rw [val_vahlenDiagUnit]; simp, by rw [val_vahlenDiagUnit]; simp,
    ⟨δ, ahlforsPseudoDet_vahlenDiagUnit u δ⟩⟩; rw [val_vahlenDiagUnit]; fin_cases i <;> fin_cases j
  exacts [by simpa using IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup u.2, by simp,
    by simp, by
      simpa [Algebra.smul_def] using (IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup
        (unitsMap_algebraMap_mem_extendedLipschitzGroup δ)).mul
        ((IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup u.2).reverse.ringInverse)]

private lemma isOneSidedAhlforsMatrix_vahlenDiagUnit_mul (u : extendedLipschitzGroup Q) (δ₁ : Rˣ)
    {g : ClMat ClQ} (hg : IsOneSidedAhlforsMatrix Q g) :
    IsOneSidedAhlforsMatrix Q ((vahlenDiagUnit Q u δ₁ : ClMat ClQ) * g) := by
  have hD := isOneSidedAhlforsMatrix_vahlenDiagUnit u δ₁; obtain ⟨δ₂, hdet₂⟩ := hg.2.2.2
  let d : Fin 2 → ClQ := ![((u : ClQˣ) : ClQ), (δ₁ : R) • Ring.inverse (reverse ((u : ClQˣ) : ClQ))]
  have hdi (i : Fin 2) : IsExtendedLipschitzOrZero Q (d i) := by
    simpa [d, val_vahlenDiagUnit] using hD.1 i i
  have hrow (i : Fin 2) {z : M} (hz : ι Q z = g i 0 * reverse (g i 1)) :
      (Matrix.diagonal d * g) i 0 * reverse ((Matrix.diagonal d * g) i 1) ∈ ιRange := by
    rw [Matrix.diagonal_mul d g i 0, Matrix.diagonal_mul d g i 1, reverse.map_mul, ← mul_assoc,
      mul_assoc (d i), ← hz]; exact ((isVahlenTransformer_iff.mp (hdi i).isVahlenTransformer).2 z).1
  refine ⟨fun i j ↦ ?_, ?_, ?_, ⟨δ₁ * δ₂,
    ahlforsPseudoDet_mul_of_oneSided hD hg (ahlforsPseudoDet_vahlenDiagUnit u δ₁) hdet₂⟩⟩
  · rw [val_vahlenDiagUnit, Matrix.diagonal_mul]; exact (hdi i).mul (hg.1 i j)
  · rw [val_vahlenDiagUnit]; obtain ⟨z, hz⟩ := hg.2.1; exact hrow 0 hz
  · rw [val_vahlenDiagUnit]; obtain ⟨z, hz⟩ := hg.2.2.1; exact hrow 1 hz

/-- The set of elementary Vahlen matrix units `{T_v} ∪ {J_-} ∪ {D_{u, δ (u^*)⁻¹}}`. -/
def vahlenElementaryGenerators (Q : QuadraticForm R M) : Set (ClMat (CliffordAlgebra Q))ˣ :=
  Set.range (vahlenTransvectionUnit Q) ∪ {vahlenSymplecticJUnit Q} ∪
    {x | ∃ (u : extendedLipschitzGroup Q) (δ : Rˣ), vahlenDiagUnit Q u δ = x}

/-- Explicit set union formula defining `PaperLib.CliffordAlgebra.vahlenElementaryGenerators`. -/
theorem vahlenElementaryGenerators_def (Q : QuadraticForm R M) : vahlenElementaryGenerators Q =
    Set.range (vahlenTransvectionUnit Q) ∪ {vahlenSymplecticJUnit Q} ∪
      {x | ∃ (u : extendedLipschitzGroup Q) (δ : Rˣ), vahlenDiagUnit Q u δ = x} := by rfl
end InvertibleTwo

section FieldSmul
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
/-- Over a field `K`, `IsExtendedLipschitzOrZero Q` is closed under `K`-scalar multiplication. -/
theorem IsExtendedLipschitzOrZero.smul (c : K) {x : CliffordAlgebra Q}
    (hx : IsExtendedLipschitzOrZero Q x) : IsExtendedLipschitzOrZero Q (c • x) := by
  by_cases hc : c = 0; · subst hc; simp
  rw [Algebra.smul_def]; exact (IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup
    (unitsMap_algebraMap_mem_extendedLipschitzGroup (Units.mk0 c hc))).mul hx

/-- On an anisotropic space `(V, Q)`, every vector `ι Q v` lies in `IsExtendedLipschitzOrZero Q`. -/
theorem isExtendedLipschitzOrZero_ι_of_anisotropic (hQ : Q.Anisotropic) (v : V) :
    IsExtendedLipschitzOrZero Q (ι Q v) := by
  by_cases hv : v = 0; · subst hv; simp
  let _ : Invertible (Q v) := (Ne.isUnit (fun h0 ↦ hv (hQ v h0))).invertible
  simpa only [coe_unitι] using
    IsExtendedLipschitzOrZero.of_mem_extendedLipschitzGroup (unitι_mem_extendedLipschitzGroup v)

/-- On an anisotropic space `(V, Q)`, every `vahlenTransvection Q v` is one-sided Ahlfors. -/
theorem isOneSidedAhlforsMatrix_vahlenTransvection_of_anisotropic (hQ : Q.Anisotropic) (v : V) :
    IsOneSidedAhlforsMatrix Q (vahlenTransvection Q v) := ⟨fun i j ↦ by
  fin_cases i <;> fin_cases j
  exacts [by simp, isExtendedLipschitzOrZero_ι_of_anisotropic hQ v, by simp, by simp],
  by simp, by simp, ⟨1, by simp⟩⟩
end FieldSmul

section BruhatAndGroup
variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}
local notation "ClQ" => CliffordAlgebra Q
local notation "ιRange" => LinearMap.range (ι Q)
local notation "revHom" => AlgHom.toRingHom (reverseOp (Q := Q))
local notation "revAdj" => PaperLib.Matrix.ahlforsAdjugate (AlgHom.toRingHom (reverseOp (Q := Q)))
local notation "revPDet" => PaperLib.Matrix.ahlforsPseudoDet (AlgHom.toRingHom (reverseOp (Q := Q)))

/-- Upper-triangular Bruhat factorization (`g 1 0 = 0`) of a one-sided Ahlfors matrix `g`. -/
theorem bruhatFactorization_of_lowerLeft_eq_zero {g : ClMat ClQ} {δ : Kˣ}
    (hg : IsOneSidedAhlforsMatrix Q g) (hdet : revPDet g = algebraMap K _ (δ : K))
    (hc : g 1 0 = 0) :
    (∃ ua ∈ extendedLipschitzGroup Q, (ua : ClQ) = g 0 0) ∧ IsUnit (g 0 0) ∧
      IsUnit (reverse (g 0 0)) ∧ (∃ ud ∈ extendedLipschitzGroup Q, (ud : ClQ) = g 1 1) ∧
      IsUnit (g 1 1) ∧ g 1 1 = (δ : K) • Ring.inverse (reverse (g 0 0)) ∧
      ∃! v : V, g 0 1 * Ring.inverse (g 1 1) = ι Q v ∧ g = vahlenTransvection Q v *
        Matrix.diagonal ![g 0 0, (δ : K) • Ring.inverse (reverse (g 0 0))] := by
  have had : g 0 0 * reverse (g 1 1) = algebraMap K _ (δ : K) := by
    simpa [PaperLib.Matrix.ahlforsPseudoDet_of_lowerLeft_eq_zero _ hc] using hdet
  have hδ0 : algebraMap K ClQ (δ : K) ≠ 0 :=
    (algebraMap_injective Q).ne_iff' (map_zero _) |>.mpr δ.ne_zero
  have ha0 : g 0 0 ≠ 0 := fun h ↦ hδ0 (by rw [← had, h, zero_mul])
  have hd0 : g 1 1 ≠ 0 := fun h ↦ hδ0 (by rw [← had, h, map_zero, mul_zero])
  have ha_u := (hg.1 0 0).isUnit ha0; have hd_u := (hg.1 1 1).isUnit hd0
  have har_u := (hg.1 0 0).reverse.isUnit fun h ↦
    ha0 (by rw [← reverse_reverse (g 0 0), h, map_zero])
  have hd_eq : g 1 1 = (δ : K) • Ring.inverse (reverse (g 0 0)) := by
    rw [← Ring.mul_inverse_cancel_right (reverse (g 0 0)) (g 1 1) har_u,
      show g 1 1 * reverse (g 0 0) = algebraMap K _ (δ : K) by
        simpa [reverse.commutes] using congrArg reverse had, ← Algebra.smul_def]
  have hd_inv : Ring.inverse (g 1 1) = (↑δ⁻¹ : K) • reverse (g 0 0) := hd_u.mul_left_cancel <| by
    rw [Ring.mul_inverse_cancel _ hd_u, mul_smul_comm, hd_eq, smul_mul_assoc, smul_smul,
      Units.inv_mul, one_smul, Ring.inverse_mul_cancel _ har_u]
  obtain ⟨v, hv⟩ : g 0 1 * Ring.inverse (g 1 1) ∈ ιRange := by
    rw [hd_inv, mul_smul_comm, show g 0 1 * reverse (g 0 0) = g 0 0 * reverse (g 0 1) by
      simpa using reverse_eq_self_of_mem_range_ι hg.2.1]; exact Submodule.smul_mem _ _ hg.2.1
  have hb_eq : g 0 1 = ι Q v * g 1 1 := by
    rw [hv, mul_assoc, Ring.inverse_mul_cancel _ hd_u, mul_one]
  refine ⟨(hg.1 0 0).resolve_left ha0, ha_u, har_u, (hg.1 1 1).resolve_left hd0, hd_u, hd_eq,
    ExistsUnique.intro v ⟨hv.symm, ?_⟩ fun v' h' ↦ ι_injective Q (h'.1.symm.trans hv.symm)⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    simp [← hd_eq, hb_eq, hc]

private lemma lowerLeft_ne_zero_core {g : ClMat ClQ} {δ : Kˣ} (hg : IsOneSidedAhlforsMatrix Q g)
    (hdet : revPDet g = algebraMap K _ (δ : K)) (hc : g 1 0 ≠ 0) :
    ∃ u w : V, g 0 0 * Ring.inverse (g 1 0) = ι Q u ∧ Ring.inverse (g 1 0) * g 1 1 = ι Q w ∧
      g 0 0 = ι Q u * g 1 0 ∧ g 1 1 = g 1 0 * ι Q w ∧
      g 0 1 = g 0 0 * ι Q w - (δ : K) • Ring.inverse (reverse (g 1 0)) ∧
      reverse (g 0 1) = ι Q w * reverse (g 0 0) - (δ : K) • Ring.inverse (g 1 0) := by
  have hc_u := (hg.1 1 0).isUnit hc
  have hcr_u := (hg.1 1 0).reverse.isUnit fun h ↦
    hc (by rw [← reverse_reverse (g 1 0), h, map_zero])
  obtain ⟨w, hw⟩ : Ring.inverse (g 1 0) * g 1 1 ∈ ιRange := by
    obtain ⟨v₁, hv₁⟩ := hg.2.2.1
    obtain ⟨w, hw⟩ : reverse (Ring.inverse (g 1 0) * g 1 1) ∈ ιRange := by
      rw [show reverse (Ring.inverse (g 1 0) * g 1 1) =
          Ring.inverse (g 1 0) * (g 1 0 * reverse (g 1 1)) * reverse (Ring.inverse (g 1 0)) by
        rw [reverse.map_mul, ← mul_assoc (Ring.inverse (g 1 0)),
          Ring.inverse_mul_cancel _ hc_u, one_mul], ← hv₁]
      exact ((isVahlenTransformer_iff.mp (hg.1 1 0).ringInverse.isVahlenTransformer).2 v₁).1
    exact ⟨w, by simpa using congrArg reverse hw⟩
  have hd_eq : g 1 1 = g 1 0 * ι Q w := by
    rw [hw, ← mul_assoc, Ring.mul_inverse_cancel _ hc_u, one_mul]
  have hb_eq : g 0 1 = g 0 0 * ι Q w - (δ : K) • Ring.inverse (reverse (g 1 0)) := by
    have hdet' : (g 0 0 * ι Q w - g 0 1) * reverse (g 1 0) = algebraMap K _ (δ : K) := by
      rw [sub_mul, mul_assoc (g 0 0), ← reverse_ι w, ← reverse.map_mul, ← hd_eq]
      simpa [PaperLib.Matrix.ahlforsPseudoDet_def] using hdet
    have hsub : g 0 0 * ι Q w - g 0 1 = (δ : K) • Ring.inverse (reverse (g 1 0)) := by
      rw [← Ring.mul_inverse_cancel_right (reverse (g 1 0)) (g 0 0 * ι Q w - g 0 1) hcr_u, hdet',
        ← Algebra.smul_def]
    exact sub_eq_iff_eq_add.mp hsub |>.symm ▸ by abel
  have hbrev_eq : reverse (g 0 1) = ι Q w * reverse (g 0 0) - (δ : K) • Ring.inverse (g 1 0) := by
    rw [hb_eq, map_sub, reverse.map_mul, reverse_ι, LinearMap.map_smul,
      ← reverse_ringInverse_of_extended (hg.1 1 0), reverse_reverse]
  obtain ⟨u, hu⟩ : g 0 0 * Ring.inverse (g 1 0) ∈ ιRange := by
    have hsmul : (δ : K) • (g 0 0 * Ring.inverse (g 1 0)) ∈ ιRange := by
      rw [show (δ : K) • (g 0 0 * Ring.inverse (g 1 0)) =
          g 0 0 * ι Q w * reverse (g 0 0) - g 0 0 * reverse (g 0 1) by
        rw [hbrev_eq, mul_sub, mul_smul_comm, mul_assoc]; abel]
      exact Submodule.sub_mem _ ((isVahlenTransformer_iff.mp (hg.1 0 0).isVahlenTransformer).2 w).1
        hg.2.1
    simpa [Units.smul_def] using Submodule.smul_mem ιRange (↑δ⁻¹ : K) hsmul
  exact ⟨u, w, hu.symm, hw.symm,
    by rw [hu, mul_assoc, Ring.inverse_mul_cancel _ hc_u, mul_one], hd_eq, hb_eq, hbrev_eq⟩

/-- Lower-left-nonzero Bruhat factorization (`g 1 0 ≠ 0`) of a one-sided Ahlfors matrix `g`. -/
theorem bruhatFactorization_of_lowerLeft_ne_zero {g : ClMat ClQ} {δ : Kˣ}
    (hg : IsOneSidedAhlforsMatrix Q g) (hdet : revPDet g = algebraMap K _ (δ : K))
    (hc : g 1 0 ≠ 0) :
    (∃ uc ∈ extendedLipschitzGroup Q, (uc : ClQ) = g 1 0) ∧
      IsUnit (g 1 0) ∧ IsUnit (reverse (g 1 0)) ∧
      ∃! u : V, g 0 0 * Ring.inverse (g 1 0) = ι Q u ∧
        ∃! w : V, Ring.inverse (g 1 0) * g 1 1 = ι Q w ∧ g = vahlenTransvection Q u *
          vahlenSymplecticJ Q * Matrix.diagonal ![g 1 0, (δ : K) • Ring.inverse (reverse (g 1 0))] *
          vahlenTransvection Q w := by
  obtain ⟨u, w, hu, hw, ha_eq, hd_eq, hb_eq, -⟩ := lowerLeft_ne_zero_core hg hdet hc
  have hfac : g = vahlenTransvection Q u * vahlenSymplecticJ Q *
      Matrix.diagonal ![g 1 0, (δ : K) • Ring.inverse (reverse (g 1 0))] *
      vahlenTransvection Q w := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha_eq, hb_eq, hd_eq, sub_eq_add_neg, mul_assoc]
  refine ⟨(hg.1 1 0).resolve_left hc, (hg.1 1 0).isUnit hc,
    (hg.1 1 0).reverse.isUnit (fun h ↦ hc (by rw [← reverse_reverse (g 1 0), h, map_zero])),
    ExistsUnique.intro u ⟨hu, ExistsUnique.intro w ⟨hw, hfac⟩ fun w' hw' ↦
      ι_injective Q (hw'.1.symm.trans hw)⟩ fun u' hu' ↦ ι_injective Q (hu'.1.symm.trans hu)⟩

private lemma bruhat_word_of_isOneSidedAhlforsMatrix {g : ClMat ClQ} {δ : Kˣ}
    (hg : IsOneSidedAhlforsMatrix Q g) (hdet : revPDet g = algebraMap K _ (δ : K)) :
    (g 1 0 = 0 ∧ ∃ (v : V) (ua : extendedLipschitzGroup Q),
      g = vahlenTransvection Q v * (vahlenDiagUnit Q ua δ : ClMat ClQ)) ∨
    (g 1 0 ≠ 0 ∧ ∃ (u w : V) (uc : extendedLipschitzGroup Q),
      g = vahlenTransvection Q u * vahlenSymplecticJ Q *
        (vahlenDiagUnit Q uc δ : ClMat ClQ) * vahlenTransvection Q w) := by
  by_cases hc : g 1 0 = 0
  · obtain ⟨⟨ua, hua_m, hua_eq⟩, -, -, -, -, -, v, ⟨-, hfac⟩, -⟩ :=
      bruhatFactorization_of_lowerLeft_eq_zero hg hdet hc
    exact Or.inl ⟨hc, v, ⟨ua, hua_m⟩, by simpa [val_vahlenDiagUnit, hua_eq] using hfac⟩
  · obtain ⟨⟨uc, huc_m, huc_eq⟩, -, -, u, ⟨-, w, ⟨-, hfac⟩, -⟩, -⟩ :=
      bruhatFactorization_of_lowerLeft_ne_zero hg hdet hc
    exact Or.inr ⟨hc, u, w, ⟨uc, huc_m⟩, by simpa [val_vahlenDiagUnit, huc_eq] using hfac⟩

private theorem isTwoSidedVahlenMatrix_of_isOneSidedAhlforsMatrix {g : ClMat ClQ}
    (hg : IsOneSidedAhlforsMatrix Q g) : IsTwoSidedVahlenMatrix Q g := by
  obtain ⟨δ, hdet⟩ := hg.2.2.2; have hright := mul_ahlforsAdjugate_of_rows hg.2.1 hg.2.2.1 hdet
  have hJ_l : revAdj (vahlenSymplecticJ Q) * vahlenSymplecticJ Q = algebraMap K _ 1 :=
    ahlforsAdjugate_mul_self_of_cols (by simp) (by simp) (by simp)
  have hT_l (x : V) : revAdj (vahlenTransvection Q x) * vahlenTransvection Q x = algebraMap K _ 1 :=
    ahlforsAdjugate_mul_self_of_cols (by simp) (by simp) (by simp)
  rcases bruhat_word_of_isOneSidedAhlforsMatrix hg hdet with
    ⟨hc, v, ua, hfac⟩ | ⟨hc, u', w', uc, hfac⟩
  · obtain ⟨-, -, -, -, hd_u, -, v₀, ⟨hv₀, -⟩, -⟩ :=
      bruhatFactorization_of_lowerLeft_eq_zero hg hdet hc
    have hac : reverse (g 0 0) * g 1 0 ∈ ιRange := by rw [hc, mul_zero]; exact Submodule.zero_mem _
    have hbd : reverse (g 0 1) * g 1 1 ∈ ιRange := by
      rw [show g 0 1 = ι Q v₀ * g 1 1 by rw [← hv₀, mul_assoc, Ring.inverse_mul_cancel _ hd_u,
        mul_one], reverse.map_mul, reverse_ι]
      exact ((isVahlenTransformer_iff.mp (hg.1 1 1).isVahlenTransformer).2 v₀).2
    have h := PaperLib.Matrix.ahlforsAdjugate_mul_self_mul (hT_l v)
      (ahlforsAdjugate_vahlenDiag_mul ua δ)
    rw [← val_vahlenDiagUnit, ← hfac, one_mul] at h
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hbd, hac, ⟨δ, hright, h⟩⟩
  · obtain ⟨u, w, -, -, ha_eq, hd_eq, -, hbrev_eq⟩ := lowerLeft_ne_zero_core hg hdet hc
    have hac : reverse (g 0 0) * g 1 0 ∈ ιRange := by
      rw [ha_eq, reverse.map_mul, reverse_ι]
      exact ((isVahlenTransformer_iff.mp (hg.1 1 0).isVahlenTransformer).2 u).2
    have hbd : reverse (g 0 1) * g 1 1 ∈ ιRange := by
      rw [show reverse (g 0 1) * g 1 1 =
          ι Q w * (reverse (g 0 0) * g 1 0) * ι Q w - (δ : K) • ι Q w by
        rw [hbrev_eq, hd_eq, sub_mul, smul_mul_assoc, ← mul_assoc (Ring.inverse (g 1 0)),
          Ring.inverse_mul_cancel _ ((hg.1 1 0).isUnit hc), one_mul]; simp only [mul_assoc]]
      obtain ⟨z, hz⟩ := hac
      exact Submodule.sub_mem _ (by rw [← hz, ι_mul_ι_mul_ι]; exact LinearMap.mem_range_self _ _)
        (Submodule.smul_mem _ (δ : K) (LinearMap.mem_range_self (ι Q) w))
    have h := PaperLib.Matrix.ahlforsAdjugate_mul_self_mul
      (PaperLib.Matrix.ahlforsAdjugate_mul_self_mul
        (PaperLib.Matrix.ahlforsAdjugate_mul_self_mul (hT_l u') hJ_l)
      (ahlforsAdjugate_vahlenDiag_mul uc δ)) (hT_l w')
    rw [← val_vahlenDiagUnit, ← hfac, one_mul, one_mul, mul_one] at h
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hbd, hac, ⟨δ, hright, h⟩⟩

/-- Three-way `List.TFAE` between one-sided Ahlfors, two-sided Vahlen, and adjugate-invertible. -/
theorem isOneSidedAhlforsMatrix_tfae (Q : QuadraticForm K V) (g : ClMat (CliffordAlgebra Q)) :
    [IsOneSidedAhlforsMatrix Q g, IsTwoSidedVahlenMatrix Q g,
      (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
        g 0 0 * reverse (g 0 1) ∈ LinearMap.range (ι Q) ∧
        g 1 0 * reverse (g 1 1) ∈ LinearMap.range (ι Q) ∧
        ∃ δ : Kˣ, g * ((↑δ⁻¹ : K) • PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q :=
          Q)).toRingHom g) = 1 ∧
          ((↑δ⁻¹ : K) • PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q :=
            Q)).toRingHom g) * g = 1].TFAE := by
  tfae_have 1 → 2 := isTwoSidedVahlenMatrix_of_isOneSidedAhlforsMatrix
  tfae_have 2 → 3 := by
    rintro ⟨hent, hrow0, hrow1, -, -, ⟨δ, hr, hl⟩⟩
    let u := PaperLib.Matrix.unitOfAhlforsAdjugate hr hl
    exact ⟨hent, hrow0, hrow1, ⟨δ,
      by simpa [u, PaperLib.Matrix.val_unitOfAhlforsAdjugate,
        PaperLib.Matrix.val_inv_unitOfAhlforsAdjugate] using u.val_inv,
      by simpa [u, PaperLib.Matrix.val_unitOfAhlforsAdjugate,
        PaperLib.Matrix.val_inv_unitOfAhlforsAdjugate] using u.inv_val⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨hent, hrow0, hrow1, ⟨δ, hinv_r, -⟩⟩
    have hmul : g * PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q)).toRingHom g =
        algebraMap K (ClMat (CliffordAlgebra Q)) (δ : K) := by
      simpa [mul_smul_comm, smul_smul, Units.mul_inv, Algebra.algebraMap_eq_smul_one] using
        congrArg ((δ : K) • ·) hinv_r
    exact ⟨hent, hrow0, hrow1, ⟨δ, by
      simpa [Matrix.algebraMap_matrix_apply] using
        congr_arg (fun X : ClMat (CliffordAlgebra Q) ↦ X 0 0) hmul⟩⟩
  tfae_finish

/-- Over `K` (`Invertible (2 : K)`), one-sided Ahlfors and two-sided Vahlen matrices coincide. -/
theorem isOneSidedAhlforsMatrix_iff_isTwoSidedVahlenMatrix {g : ClMat ClQ} :
    IsOneSidedAhlforsMatrix Q g ↔ IsTwoSidedVahlenMatrix Q g :=
  (isOneSidedAhlforsMatrix_tfae Q g).out 1 2

/-- `IsOneSidedAhlforsMatrix Q g` iff entries/rows are Vahlen and `δ⁻¹ • adjugate` is inverse. -/
theorem isOneSidedAhlforsMatrix_iff_exists_inv_smul_ahlforsAdjugate {g : ClMat ClQ} :
    IsOneSidedAhlforsMatrix Q g ↔ (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ ιRange ∧ g 1 0 * reverse (g 1 1) ∈ ιRange ∧
      ∃ δ : Kˣ, g * ((↑δ⁻¹ : K) • revAdj g) = 1 ∧ ((↑δ⁻¹ : K) • revAdj g) * g = 1 :=
  (isOneSidedAhlforsMatrix_tfae Q g).out 1 3

/-- `IsTwoSidedVahlenMatrix Q g` iff entries/rows are Vahlen and `δ⁻¹ • adjugate` is inverse. -/
theorem isTwoSidedVahlenMatrix_iff_exists_inv_smul_ahlforsAdjugate {g : ClMat ClQ} :
    IsTwoSidedVahlenMatrix Q g ↔ (∀ i j, IsExtendedLipschitzOrZero Q (g i j)) ∧
      g 0 0 * reverse (g 0 1) ∈ ιRange ∧ g 1 0 * reverse (g 1 1) ∈ ιRange ∧
      ∃ δ : Kˣ, g * ((↑δ⁻¹ : K) • revAdj g) = 1 ∧ ((↑δ⁻¹ : K) • revAdj g) * g = 1 :=
  (isOneSidedAhlforsMatrix_tfae Q g).out 2 3

private lemma add_ι_mul_mem_of_isOneSided (hQ : Q.Anisotropic) (v : V) {g : ClMat ClQ}
    (hg : IsOneSidedAhlforsMatrix Q g) : IsExtendedLipschitzOrZero Q (g 0 0 + ι Q v * g 1 0) := by
  by_cases hc : g 1 0 = 0; · simpa [hc] using hg.1 0 0
  obtain ⟨δ, hdet⟩ := hg.2.2.2; obtain ⟨u₁, -, -, -, ha_eq, -, -, -⟩ := lowerLeft_ne_zero_core hg
    hdet hc; rw [ha_eq, ← add_mul, ← map_add]
  exact (isExtendedLipschitzOrZero_ι_of_anisotropic hQ (u₁ + v)).mul (hg.1 1 0)

private lemma isOneSidedAhlforsMatrix_vahlenTransvection_mul (hQ : Q.Anisotropic) (v : V)
    {g : ClMat ClQ} (hg : IsOneSidedAhlforsMatrix Q g) :
    IsOneSidedAhlforsMatrix Q (vahlenTransvection Q v * g) := by
  have hT := isOneSidedAhlforsMatrix_vahlenTransvection_of_anisotropic hQ v
  obtain ⟨δ, hdet⟩ := hg.2.2.2
  have hTg_det : revPDet (vahlenTransvection Q v * g) = algebraMap K _ (δ : K) := by
    rw [ahlforsPseudoDet_mul_of_oneSided hT hg
      (by rw [AlgHom.toRingHom_eq_coe, ahlforsPseudoDet_vahlenTransvection, map_one]) hdet, one_mul]
  have hent01 : IsExtendedLipschitzOrZero Q (g 0 1 + ι Q v * g 1 1) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      add_ι_mul_mem_of_isOneSided hQ v (isOneSidedAhlforsMatrix_mul_vahlenSymplecticJ hg)
  have hrow0 : (g 0 0 + ι Q v * g 1 0) * reverse (g 0 1 + ι Q v * g 1 1) ∈ ιRange := by
    have hexp : (g 0 0 + ι Q v * g 1 0) * reverse (g 0 1 + ι Q v * g 1 1) =
        g 0 0 * reverse (g 0 1) +
        (g 0 0 * reverse (g 1 1) * ι Q v + ι Q v * g 1 0 * reverse (g 0 1)) +
        ι Q v * (g 1 0 * reverse (g 1 1)) * ι Q v := by
      rw [map_add, reverse.map_mul, reverse_ι, add_mul, mul_add, mul_add]
      simp only [mul_assoc]; abel
    have hterm3 : ι Q v * (g 1 0 * reverse (g 1 1)) * ι Q v ∈ ιRange := by
      obtain ⟨z, hz⟩ := hg.2.2.1; rw [← hz, ι_mul_ι_mul_ι]; exact LinearMap.mem_range_self _ _
    have hmid : g 0 0 * reverse (g 1 1) * ι Q v + ι Q v * g 1 0 * reverse (g 0 1) ∈ ιRange := by
      by_cases hc : g 1 0 = 0
      · rw [hc, mul_zero, zero_mul, add_zero, show g 0 0 * reverse (g 1 1) = algebraMap K _ (δ : K)
          by simpa [PaperLib.Matrix.ahlforsPseudoDet_of_lowerLeft_eq_zero _ hc] using hdet,
          ← Algebra.smul_def]; exact Submodule.smul_mem _ (δ : K) (LinearMap.mem_range_self (ι Q) v)
      · obtain ⟨u₁, w₁, -, -, ha_eq, hd_eq, -, hbrev_eq⟩ := lowerLeft_ne_zero_core hg hdet hc
        let z : ClQ := g 1 0 * ι Q w₁ * reverse (g 1 0)
        obtain ⟨vz, hvz⟩ : z ∈ ιRange :=
          ((isVahlenTransformer_iff.mp (hg.1 1 0).isVahlenTransformer).2 w₁).1
        have hm (x : V) : ι Q x * ι Q vz * ι Q x ∈ ιRange := by
          rw [ι_mul_ι_mul_ι]; exact LinearMap.mem_range_self _ _
        rw [show g 0 0 * reverse (g 1 1) * ι Q v + ι Q v * g 1 0 * reverse (g 0 1) =
            (ι Q (u₁ + v) * ι Q vz * ι Q (u₁ + v) - ι Q u₁ * ι Q vz * ι Q u₁ -
              ι Q v * ι Q vz * ι Q v) - (δ : K) • ι Q v by
          have h1 : g 0 0 * reverse (g 1 1) * ι Q v = ι Q u₁ * ι Q vz * ι Q v := by
            rw [ha_eq, hd_eq, reverse.map_mul, reverse_ι, hvz]; simp only [z, mul_assoc]
          have h2 : ι Q v * g 1 0 * reverse (g 0 1) =
              ι Q v * ι Q vz * ι Q u₁ - (δ : K) • ι Q v := by
            rw [hbrev_eq, ha_eq, reverse.map_mul, reverse_ι, mul_sub, mul_smul_comm,
              mul_assoc (ι Q v) (g 1 0) (Ring.inverse (g 1 0)),
              Ring.mul_inverse_cancel _ ((hg.1 1 0).isUnit hc), mul_one, hvz]
            simp only [z, mul_assoc]
          rw [h1, h2, map_add, add_mul, add_mul, mul_add, mul_add]; abel]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
          (hm (u₁ + v)) (hm u₁)) (hm v))
          (Submodule.smul_mem _ (δ : K) (LinearMap.mem_range_self (ι Q) v))
    rw [hexp]; exact Submodule.add_mem _ (Submodule.add_mem _ hg.2.1 hmid) hterm3
  refine ⟨fun i j ↦ ?_, by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hrow0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hg.2.2.1, ⟨δ, hTg_det⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.mul_apply, Fin.sum_univ_two, vahlenTransvection_apply_zero_zero,
    vahlenTransvection_apply_zero_one, vahlenTransvection_apply_one_zero,
    vahlenTransvection_apply_one_one, one_mul, zero_mul, zero_add]
  exacts [add_ι_mul_mem_of_isOneSided hQ v hg, hent01, hg.1 1 0, hg.1 1 1]

/-- On anisotropic `(V, Q)`, one-sided Ahlfors matrices are closed under multiplication. -/
theorem IsOneSidedAhlforsMatrix.mul_of_anisotropic (hQ : Q.Anisotropic) {h g : ClMat ClQ}
    (hh : IsOneSidedAhlforsMatrix Q h) (hg : IsOneSidedAhlforsMatrix Q g) :
    IsOneSidedAhlforsMatrix Q (h * g) := by
  obtain ⟨δh, hdeth⟩ := hh.2.2.2; rcases bruhat_word_of_isOneSidedAhlforsMatrix hh hdeth with
    ⟨-, v, ua, hfac⟩ | ⟨-, u, w, uc, hfac⟩
  · rw [hfac, Matrix.mul_assoc]; exact isOneSidedAhlforsMatrix_vahlenTransvection_mul hQ v
      (isOneSidedAhlforsMatrix_vahlenDiagUnit_mul ua δh hg)
  · rw [hfac, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    exact isOneSidedAhlforsMatrix_vahlenTransvection_mul hQ u
      (isOneSidedAhlforsMatrix_vahlenSymplecticJ_mul
        (isOneSidedAhlforsMatrix_vahlenDiagUnit_mul uc δh
          (isOneSidedAhlforsMatrix_vahlenTransvection_mul hQ w hg)))

/-- If `g` is a unit with one-sided Ahlfors underlying matrix, so is `g⁻¹`. -/
theorem IsOneSidedAhlforsMatrix.val_inv {g : (ClMat ClQ)ˣ}
    (hg : IsOneSidedAhlforsMatrix Q (g : ClMat ClQ)) :
    IsOneSidedAhlforsMatrix Q (↑g⁻¹ : ClMat ClQ) := by
  let M : ClMat ClQ := g; have htwo := isOneSidedAhlforsMatrix_iff_isTwoSidedVahlenMatrix.mp hg
  obtain ⟨δ, hright, hleft⟩ := htwo.2.2.2.2.2
  have hdet : revPDet M = algebraMap K _ (δ : K) := by
    simpa [Matrix.algebraMap_matrix_apply] using congr_arg (fun X : ClMat ClQ ↦ X 0 0) hright
  rw [val_inv_eq_smul_ahlforsAdjugate_of_isOneSidedAhlforsMatrix hg hdet]
  refine ⟨fun i j ↦ ?_, ?_, ?_, ⟨δ⁻¹, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [Units.val_inv_eq_inv_val,
      AlgHom.toRingHom_eq_coe, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.smul_apply,
      ahlforsAdjugate_apply_zero_zero, ahlforsAdjugate_apply_zero_one,
      ahlforsAdjugate_apply_one_zero, ahlforsAdjugate_apply_one_one, RingHom.coe_coe,
      unop_reverseOp, smul_neg, isExtendedLipschitzOrZero_neg_iff]
    exacts [.smul _ (hg.1 1 1).reverse, .smul _ (hg.1 0 1).reverse,
      .smul _ (hg.1 1 0).reverse, .smul _ (hg.1 0 0).reverse]
  · rw [show ((↑δ⁻¹ : K) • revAdj M) 0 0 * reverse (((↑δ⁻¹ : K) • revAdj M) 0 1) =
        (-(↑δ⁻¹ * ↑δ⁻¹ : K)) • reverse (reverse (M 0 1) * M 1 1) by
      simp [reverse_reverse, smul_smul, neg_smul], reverse_eq_self_of_mem_range_ι htwo.2.2.2.1]
    exact Submodule.smul_mem _ _ htwo.2.2.2.1
  · rw [show ((↑δ⁻¹ : K) • revAdj M) 1 0 * reverse (((↑δ⁻¹ : K) • revAdj M) 1 1) =
        (-(↑δ⁻¹ * ↑δ⁻¹ : K)) • reverse (reverse (M 0 0) * M 1 0) by
      simp [reverse_reverse, smul_smul, neg_smul], reverse_eq_self_of_mem_range_ι htwo.2.2.2.2.1]
    exact Submodule.smul_mem _ _ htwo.2.2.2.2.1
  · have h00 := congr_arg (fun X : ClMat ClQ ↦ X 0 0) hleft
    simp only [Fin.isValue, PaperLib.Matrix.ahlforsAdjugate_mul_self_zero_zero_eq_ahlforsPseudoDet
      (τ := revHom) (fun x ↦ reverse_reverse x), Matrix.algebraMap_matrix_apply, ↓reduceIte] at h00
    rw [PaperLib.Matrix.ahlforsPseudoDet_smul (τ :=
      revHom) (fun r x ↦ LinearMap.map_smul reverse r x), h00,
      Algebra.smul_def, ← map_mul, sq, mul_assoc, Units.inv_mul, mul_one]

/-- The Clifford–Vahlen group `GV(Q)` of an anisotropic quadratic space `(V, Q)`. -/
def cliffordVahlenGroup (Q : QuadraticForm K V) (hQ : Q.Anisotropic) :
    Subgroup (ClMat (CliffordAlgebra Q))ˣ where
  carrier := {g | IsOneSidedAhlforsMatrix Q (g : ClMat (CliffordAlgebra Q))}
  one_mem' := isOneSidedAhlforsMatrix_one
  mul_mem' hg₁ hg₂ := hg₁.mul_of_anisotropic hQ hg₂
  inv_mem' hg := IsOneSidedAhlforsMatrix.val_inv hg

/-- Explicit subgroup structure defining `PaperLib.CliffordAlgebra.cliffordVahlenGroup`. -/
theorem cliffordVahlenGroup_def (Q : QuadraticForm K V) (hQ : Q.Anisotropic) :
    cliffordVahlenGroup Q hQ =
      { carrier := {g | IsOneSidedAhlforsMatrix Q (g : ClMat (CliffordAlgebra Q))}
        one_mem' := isOneSidedAhlforsMatrix_one
        mul_mem' := fun a b ↦ a.mul_of_anisotropic hQ b
        inv_mem' := fun a ↦ IsOneSidedAhlforsMatrix.val_inv a } := by rfl

/-- Membership in `cliffordVahlenGroup Q hQ` is equivalent to `IsOneSidedAhlforsMatrix Q g`. -/
@[simp, grind =] theorem mem_cliffordVahlenGroup_iff {hQ : Q.Anisotropic} {g : (ClMat ClQ)ˣ} :
    g ∈ cliffordVahlenGroup Q hQ ↔ IsOneSidedAhlforsMatrix Q (g : ClMat ClQ) := Iff.rfl

/-- Membership in `cliffordVahlenGroup Q hQ` is equivalent to `IsTwoSidedVahlenMatrix Q g`. -/
theorem mem_cliffordVahlenGroup_iff_isTwoSidedVahlenMatrix {hQ : Q.Anisotropic} {g : (ClMat ClQ)ˣ} :
    g ∈ cliffordVahlenGroup Q hQ ↔ IsTwoSidedVahlenMatrix Q (g : ClMat ClQ) :=
  isOneSidedAhlforsMatrix_iff_isTwoSidedVahlenMatrix

private noncomputable def vahlenPseudoDetAux (hQ : Q.Anisotropic)
    (g : cliffordVahlenGroup Q hQ) : Kˣ := g.2.2.2.2.choose

private theorem ahlforsPseudoDet_eq_vahlenPseudoDetAux (hQ : Q.Anisotropic)
    (g : cliffordVahlenGroup Q hQ) :
    revPDet (g.1 : ClMat ClQ) = algebraMap K _ (vahlenPseudoDetAux hQ g : K) :=
  g.2.2.2.2.choose_spec

/-- The scalar pseudo-determinant homomorphism `Δ_K : GV(Q) →* Kˣ`. -/
noncomputable def vahlenPseudoDetHom (Q : QuadraticForm K V) (hQ : Q.Anisotropic) :
    cliffordVahlenGroup Q hQ →* Kˣ where
  toFun := vahlenPseudoDetAux hQ
  map_one' := Units.ext <| algebraMap_injective Q <| by
    simpa using (ahlforsPseudoDet_eq_vahlenPseudoDetAux hQ 1).symm
  map_mul' g₁ g₂ := Units.ext <| algebraMap_injective Q <| by
    rw [Units.val_mul, ← ahlforsPseudoDet_mul_of_oneSided g₁.2 g₂.2
      (ahlforsPseudoDet_eq_vahlenPseudoDetAux hQ g₁) (ahlforsPseudoDet_eq_vahlenPseudoDetAux hQ g₂)]
    exact (ahlforsPseudoDet_eq_vahlenPseudoDetAux hQ (g₁ * g₂)).symm

/-- The scalar image of `vahlenPseudoDetHom Q hQ g` equals the Ahlfors pseudo-determinant of `g`. -/
@[simp, grind =] theorem algebraMap_vahlenPseudoDetHom (hQ : Q.Anisotropic)
    (g : cliffordVahlenGroup Q hQ) :
    algebraMap K ClQ (vahlenPseudoDetHom Q hQ g : K) = revPDet ((g : (ClMat ClQ)ˣ) : ClMat ClQ) :=
  (ahlforsPseudoDet_eq_vahlenPseudoDetAux hQ g).symm

/-- Unique characterization of `vahlenPseudoDetHom Q hQ g` by its scalar image. -/
theorem vahlenPseudoDetHom_eq_iff {hQ : Q.Anisotropic} {g : cliffordVahlenGroup Q hQ} {δ : Kˣ} :
    vahlenPseudoDetHom Q hQ g = δ ↔
      revPDet ((g : (ClMat ClQ)ˣ) : ClMat ClQ) = algebraMap K _ (δ : K) :=
  ⟨fun h ↦ h ▸ (algebraMap_vahlenPseudoDetHom hQ g).symm,
    fun h ↦ Units.ext (algebraMap_injective Q (by rw [algebraMap_vahlenPseudoDetHom, h]))⟩

/-- Explicit inverse formula `↑(g⁻¹) = (vahlenPseudoDetHom Q hQ g)⁻¹ • ahlforsAdjugate g`. -/
theorem val_inv_cliffordVahlenGroup (hQ : Q.Anisotropic) (g : cliffordVahlenGroup Q hQ) :
    (((g⁻¹ : cliffordVahlenGroup Q hQ) : (ClMat ClQ)ˣ) : ClMat ClQ) =
      (↑(vahlenPseudoDetHom Q hQ g)⁻¹ : K) • revAdj ((g : (ClMat ClQ)ˣ) : ClMat ClQ) :=
  val_inv_eq_smul_ahlforsAdjugate_of_isOneSidedAhlforsMatrix g.2
    (algebraMap_vahlenPseudoDetHom hQ g).symm

/-- The special Clifford–Vahlen group `SV(Q) := ker(Δ_K)` as a normal subgroup of `GV(Q)`. -/
noncomputable def specialCliffordVahlenGroup (Q : QuadraticForm K V) (hQ : Q.Anisotropic) :
    Subgroup (cliffordVahlenGroup Q hQ) := (vahlenPseudoDetHom Q hQ).ker

/-- Explicit kernel definition of `PaperLib.CliffordAlgebra.specialCliffordVahlenGroup`. -/
theorem specialCliffordVahlenGroup_def (Q : QuadraticForm K V) (hQ : Q.Anisotropic) :
    specialCliffordVahlenGroup Q hQ = (vahlenPseudoDetHom Q hQ).ker := by rfl

/-- `specialCliffordVahlenGroup Q hQ` is a normal subgroup of `cliffordVahlenGroup Q hQ`. -/
instance instNormalSpecialCliffordVahlenGroup (hQ : Q.Anisotropic) :
    (specialCliffordVahlenGroup Q hQ).Normal := (vahlenPseudoDetHom Q hQ).normal_ker

/-- Membership in `specialCliffordVahlenGroup Q hQ` is equivalent to having Ahlfors
pseudo-determinant `1`. -/
@[simp, grind =] theorem mem_specialCliffordVahlenGroup_iff {hQ : Q.Anisotropic}
    {g : cliffordVahlenGroup Q hQ} :
    g ∈ specialCliffordVahlenGroup Q hQ ↔ revPDet ((g : (ClMat ClQ)ˣ) : ClMat ClQ) = 1 := by
  rw [specialCliffordVahlenGroup_def, MonoidHom.mem_ker, vahlenPseudoDetHom_eq_iff,
    Units.val_one, map_one]

/-- Every transvection unit `vahlenTransvectionUnit Q v` lies in `cliffordVahlenGroup Q hQ`. -/
theorem vahlenTransvectionUnit_mem_cliffordVahlenGroup (hQ : Q.Anisotropic) (v : V) :
    vahlenTransvectionUnit Q v ∈ cliffordVahlenGroup Q hQ :=
  isOneSidedAhlforsMatrix_vahlenTransvection_of_anisotropic hQ v

/-- The symplectic inversion unit `vahlenSymplecticJUnit Q` lies in `cliffordVahlenGroup Q hQ`. -/
theorem vahlenSymplecticJUnit_mem_cliffordVahlenGroup (hQ : Q.Anisotropic) :
    vahlenSymplecticJUnit Q ∈ cliffordVahlenGroup Q hQ := isOneSidedAhlforsMatrix_vahlenSymplecticJ

/-- Every diagonal generator `vahlenDiagUnit Q u δ` lies in `cliffordVahlenGroup Q hQ`. -/
theorem vahlenDiagUnit_mem_cliffordVahlenGroup (hQ : Q.Anisotropic)
    (u : extendedLipschitzGroup Q) (δ : Kˣ) :
    vahlenDiagUnit Q u δ ∈ cliffordVahlenGroup Q hQ := isOneSidedAhlforsMatrix_vahlenDiagUnit u δ

/-- On anisotropic `(V, Q)`, elementary generators `T_v`, `J_-`, `D_{u, q}` generate `GV(Q)`. -/
theorem closure_vahlenElementaryGenerators_eq_cliffordVahlenGroup (hQ : Q.Anisotropic) :
    Subgroup.closure (vahlenElementaryGenerators Q) = cliffordVahlenGroup Q hQ := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro x ((⟨v, rfl⟩ | rfl) | ⟨u, δ, rfl⟩)
    exacts [vahlenTransvectionUnit_mem_cliffordVahlenGroup hQ v,
      vahlenSymplecticJUnit_mem_cliffordVahlenGroup hQ,
      vahlenDiagUnit_mem_cliffordVahlenGroup hQ u δ]
  · intro g hg; obtain ⟨δ, hdet⟩ := hg.2.2.2
    have hm := @Subgroup.subset_closure (ClMat ClQ)ˣ _ (vahlenElementaryGenerators Q)
    rcases bruhat_word_of_isOneSidedAhlforsMatrix hg hdet with
      ⟨-, v, ua, hfac⟩ | ⟨-, u, w, uc, hfac⟩
    · rw [show g = vahlenTransvectionUnit Q v * vahlenDiagUnit Q ua δ from Units.ext hfac]
      exact mul_mem (hm (Or.inl (Or.inl ⟨v, rfl⟩))) (hm (Or.inr ⟨ua, δ, rfl⟩))
    · rw [show g = vahlenTransvectionUnit Q u * vahlenSymplecticJUnit Q *
          vahlenDiagUnit Q uc δ * vahlenTransvectionUnit Q w from Units.ext hfac]
      exact mul_mem (mul_mem (mul_mem (hm (Or.inl (Or.inl ⟨u, rfl⟩)))
        (hm (Or.inl (Or.inr rfl)))) (hm (Or.inr ⟨uc, δ, rfl⟩))) (hm (Or.inl (Or.inl ⟨w, rfl⟩)))
end BruhatAndGroup

section MaksCounterexample
local notation "Q4" => euclideanQuadForm4
section CommRing
variable {R : Type*} [CommRing R]
/-- `D_{w, w}` satisfies `D_{w, w} * ahlforsAdjugate D_{w, w} = 2 · I₂`. -/
theorem maksDiag_mul_ahlforsAdjugate :
    Matrix.diagonal ![maksElement R, maksElement R] * PaperLib.Matrix.ahlforsAdjugate
      (reverseOp (Q := Q4 R)).toRingHom (Matrix.diagonal ![maksElement R, maksElement R]) =
      algebraMap R (ClMat (CliffordAlgebra (Q4 R))) 2 :=
  mul_ahlforsAdjugate_of_rows (by simp) (by simp)
    (by rw [PaperLib.Matrix.ahlforsPseudoDet_diagonal]; exact maksElement_mul_reverse R)

/-- `D_{w, w}` satisfies `ahlforsAdjugate D_{w, w} * D_{w, w} = 2 · I₂`. -/
theorem ahlforsAdjugate_maksDiag_mul :
    PaperLib.Matrix.ahlforsAdjugate (reverseOp (Q := Q4 R)).toRingHom
      (Matrix.diagonal ![maksElement R, maksElement R]) *
      Matrix.diagonal ![maksElement R, maksElement R] =
      algebraMap R (ClMat (CliffordAlgebra (Q4 R))) 2 :=
  ahlforsAdjugate_mul_self_of_cols (by simp) (by simp) (by simpa using reverse_mul_maksElement R)

/-- Upper-row product of `D_{w, w} * T_{e₃}` equals `-(2 : R) • (e₀ * e₁ * e₂ * e₃)`. -/
theorem maksDiag_mul_transvection_row_prod :
    (Matrix.diagonal ![maksElement R, maksElement R] * vahlenTransvection (Q4 R) (Pi.single 3 1))
      0 0 * reverse ((Matrix.diagonal ![maksElement R, maksElement R] *
        vahlenTransvection (Q4 R) (Pi.single 3 1)) 0 1) = -(2 : R) •
      (ι (Q4 R) (Pi.single 0 1) * ι (Q4 R) (Pi.single 1 1) *
        ι (Q4 R) (Pi.single 2 1) * ι (Q4 R) (Pi.single 3 1)) := by
  have he (j : Fin 2) : (Matrix.diagonal ![maksElement R, maksElement R] *
      vahlenTransvection (Q4 R) (Pi.single 3 1)) 0 j =
      maksElement R * vahlenTransvection (Q4 R) (Pi.single 3 1) 0 j :=
    Matrix.diagonal_mul ![maksElement R, maksElement R] _ 0 j
  rw [he 0, he 1, vahlenTransvection_apply_zero_zero, vahlenTransvection_apply_zero_one, mul_one,
    reverse.map_mul, reverse_ι, ← mul_assoc]; exact maksElement_sandwich_e3 R
end CommRing
section Field
variable (K : Type*) [Field K] [Invertible (2 : K)]
/-- Over any field `K` (`Invertible (2 : K)`), `D_{w, w}` is a naive Ahlfors matrix. -/
theorem isNaiveAhlforsMatrix_maksDiag :
    IsNaiveAhlforsMatrix (Q4 K) (Matrix.diagonal ![maksElement K, maksElement K]) := ⟨fun i j ↦ by
  fin_cases i <;> fin_cases j
  exacts [⟨2, maksElement_mul_reverse K, reverse_mul_maksElement K⟩, ⟨0, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩, ⟨2, maksElement_mul_reverse K, reverse_mul_maksElement K⟩],
  by simp, by simp, ⟨unitOfInvertible (2 : K), by
    rw [PaperLib.Matrix.ahlforsPseudoDet_diagonal]; exact maksElement_mul_reverse K⟩⟩

/-- Over any field `K` (`Invertible (2 : K)`), `D_{w, w}` is not one-sided precise Ahlfors. -/
theorem not_isOneSidedAhlforsMatrix_maksDiag :
    ¬ IsOneSidedAhlforsMatrix (Q4 K) (Matrix.diagonal ![maksElement K, maksElement K]) := fun h ↦
  not_isVahlenTransformer_maksElement K (by simpa using (h.1 0 0).isVahlenTransformer)

/-- Maks's counterexample: `D_{w, w}` and `T_{e₃}` are naive Ahlfors, `D_{w, w} * T_{e₃}` is not. -/
theorem not_isNaiveAhlforsMatrix_maksDiag_mul_transvection :
    ¬ IsNaiveAhlforsMatrix (Q4 K) (Matrix.diagonal ![maksElement K, maksElement K] *
      vahlenTransvection (Q4 K) (Pi.single 3 1)) := fun h ↦ by
  have hrow := h.2.1; rw [maksDiag_mul_transvection_row_prod, ← maksElement_sandwich_e3] at hrow
  exact maksElement_sandwich_e3_not_mem_range_ι K hrow
end Field
/-- The rank-four Euclidean quadratic form `euclideanQuadForm4 ℚ` on `Fin 4 → ℚ` is anisotropic. -/
theorem anisotropic_euclideanQuadForm4_rat : (Q4 ℚ).Anisotropic := fun v hv ↦ by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp
    (by rwa [euclideanQuadForm4_apply] at hv)
  ext i; exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))

/-- Constructive unit with underlying matrix `Matrix.diagonal ![maksElement K, maksElement K]`. -/
def maksDiagUnit (K : Type*) [Field K] [Invertible (2 : K)] : (ClMat (CliffordAlgebra (Q4 K)))ˣ :=
  PaperLib.Matrix.unitOfAhlforsAdjugate (u := unitOfInvertible (2 : K))
    (by simpa using maksDiag_mul_ahlforsAdjugate (R := K))
    (by simpa using ahlforsAdjugate_maksDiag_mul (R := K))

/-- The underlying matrix of `maksDiagUnit K` is
`Matrix.diagonal ![maksElement K, maksElement K]`. -/
@[simp, grind =] theorem val_maksDiagUnit (K : Type*) [Field K] [Invertible (2 : K)] :
    (maksDiagUnit K : ClMat (CliffordAlgebra (Q4 K))) =
      Matrix.diagonal ![maksElement K, maksElement K] := by
  rw [maksDiagUnit, PaperLib.Matrix.val_unitOfAhlforsAdjugate]

/-- Over `ℚ`, `T_{e₃} ∈ GV(Q₄) \ {1}`, `D_{w, w} ∉ GV(Q₄)`, and `D_{w, w} * T_{e₃}` is not naive. -/
theorem maks_counterexample_rat :
    vahlenTransvectionUnit (Q4 ℚ) (Pi.single 3 1) ∈
      cliffordVahlenGroup (Q4 ℚ) anisotropic_euclideanQuadForm4_rat ∧
    vahlenTransvectionUnit (Q4 ℚ) (Pi.single 3 1) ≠ 1 ∧
    IsNaiveAhlforsMatrix (Q4 ℚ) (maksDiagUnit ℚ) ∧
    maksDiagUnit ℚ ∉ cliffordVahlenGroup (Q4 ℚ) anisotropic_euclideanQuadForm4_rat ∧
    ¬ IsNaiveAhlforsMatrix (Q4 ℚ) ((maksDiagUnit ℚ : ClMat _) *
      (vahlenTransvectionUnit (Q4 ℚ) (Pi.single 3 1) : ClMat _)) := by
  refine ⟨vahlenTransvectionUnit_mem_cliffordVahlenGroup anisotropic_euclideanQuadForm4_rat _, ?_,
    by simpa [val_maksDiagUnit] using isNaiveAhlforsMatrix_maksDiag ℚ,
    by simpa [mem_cliffordVahlenGroup_iff, val_maksDiagUnit] using
      not_isOneSidedAhlforsMatrix_maksDiag ℚ,
    by simpa [val_maksDiagUnit] using
      not_isNaiveAhlforsMatrix_maksDiag_mul_transvection ℚ⟩; intro h1
  have h01 := congr_arg (fun u : (ClMat (CliffordAlgebra (Q4 ℚ)))ˣ ↦
    (u : ClMat (CliffordAlgebra (Q4 ℚ))) 0 1) h1
  simp only [Fin.isValue, val_vahlenTransvectionUnit, vahlenTransvection_apply_zero_one,
    Units.val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), ι_eq_zero_iff] at h01
  have h3 := congr_fun h01 3; simp at h3

/-- Nontrivial positive and negative witnesses over `(ℚ^4, Q_4)` for all four predicates. -/
theorem exists_and_not_vahlen_witnesses_rat :
    (∃ x, IsExtendedLipschitzOrZero (Q4 ℚ) x ∧ x ≠ 0 ∧ x ≠ 1) ∧
    (∃ x, ¬ IsExtendedLipschitzOrZero (Q4 ℚ) x) ∧
    (∃ g, IsOneSidedAhlforsMatrix (Q4 ℚ) g ∧ IsTwoSidedVahlenMatrix (Q4 ℚ) g ∧ g ≠ 1) ∧
    (∃ g, IsNaiveAhlforsMatrix (Q4 ℚ) g ∧ ¬ IsOneSidedAhlforsMatrix (Q4 ℚ) g ∧
      ¬ IsTwoSidedVahlenMatrix (Q4 ℚ) g) ∧ (∃ g, ¬ IsNaiveAhlforsMatrix (Q4 ℚ) g) := by
  have hm := maks_counterexample_rat
  exact ⟨⟨ι _ (Pi.single 0 1),
    isExtendedLipschitzOrZero_ι_of_anisotropic anisotropic_euclideanQuadForm4_rat _,
    (ι_eq_zero_iff _ _).not.mpr (fun h ↦ by have h0 := congr_fun h 0; simp at h0), ι_ne_one _ _⟩,
    ⟨maksElement ℚ, fun h ↦ not_isVahlenTransformer_maksElement ℚ h.isVahlenTransformer⟩,
    ⟨_, hm.1, isOneSidedAhlforsMatrix_iff_isTwoSidedVahlenMatrix.mp hm.1,
      fun h ↦ hm.2.1 (Units.ext h)⟩, ⟨_, hm.2.2.1, hm.2.2.2.1,
      fun h ↦ hm.2.2.2.1 (isOneSidedAhlforsMatrix_iff_isTwoSidedVahlenMatrix.mpr h)⟩,
    ⟨_, hm.2.2.2.2⟩⟩
end MaksCounterexample
end PaperLib.CliffordAlgebra
