module

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Weighted Dual Resolution Graphs, Fundamental Cycles, and Elliptic Cycles

Algebraic theory of weighted dual resolution graphs of normal surface singularities, Artin's
fundamental cycles, Laufer's computation sequences, Wagreich's ellipticity equivalence, and
Laufer's minimally elliptic cycle on canonical `Matrix`, `SimpleGraph`, and `ι → ℤ` carriers.

## Main declarations

* `ExceptionalCycle`, `basisCycle`, `supportCycle`, `reducedCycle`,
  `pos_iff_nonneg_and_supportCycle_nonempty`.
* `ResolutionGraph`, `ResolutionGraph.isStieltjes_neg_interMatrix`, `ResolutionGraph.dualGraph`,
  `ResolutionGraph.IsConnectedSubset`, `ResolutionGraph.IsConnected`, `ResolutionGraph.restrict`,
  `ResolutionGraph.IsMinimal`, `ResolutionGraph.inter`, `ResolutionGraph.canonicalInter`,
  `ResolutionGraph.two_dvd_inter_add_canonicalInter`, `ResolutionGraph.cycleEuler`,
  `ResolutionGraph.two_mul_cycleEuler`, `ResolutionGraph.cycleEuler_add`,
  `ResolutionGraph.cycleEuler_inf_add_sup`, `ResolutionGraph.cycleEuler_inf_add_sup_le`,
  `ResolutionGraph.HasIntegralCanonicalCycle`.
* `ResolutionGraph.IsAntiNefOn`, `ResolutionGraph.IsAntiNef`, `ResolutionGraph.IsAntiNefOn.inf`,
  `ResolutionGraph.fundamentalCycleOn`, `ResolutionGraph.fundamentalCycle`,
  `ResolutionGraph.fundamentalCycleOn_le`, `ResolutionGraph.fundamentalCycleOn_mono`,
  `ResolutionGraph.cycleEuler_fundamentalCycleOn_le`.
* `ResolutionGraph.IsElliptic`, `ResolutionGraph.IsRational`,
  `ResolutionGraph.isElliptic_iff_wagreich`,
  `ResolutionGraph.isRational_iff_cycleEuler_fundamentalCycle_eq_one`,
  `ResolutionGraph.minimallyEllipticCycle`, `ResolutionGraph.existsUnique_minimallyEllipticCycle`,
  `ResolutionGraph.minimallyEllipticCycle_le_of_cycleEuler_eq_zero`,
  `ResolutionGraph.isConnectedSubset_supportCycle_of_cycleEuler_eq_zero`,
  `ResolutionGraph.inter_minimallyEllipticCycle_reducedCycle_le_one`,
  `ResolutionGraph.cycleEuler_fundamentalCycleOn_eq_one_of_disjoint`.
* `a2ResolutionGraph`, `ellipticFin3ResolutionGraph`, `disconnectedFin2ResolutionGraph`,
  `exists_resolutionGraph_nonvacuity_witnesses`.
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

section ExceptionalCycles
variable {ι : Type*}
/-- An **exceptional cycle** on a finite curve index type `ι` is an integral divisor `ι → ℤ`. -/
abbrev ExceptionalCycle (ι : Type*) := ι → ℤ

/-- The **basis cycle** `[E_i]` supported at `i` with multiplicity `1`. -/
def basisCycle [DecidableEq ι] (i : ι) : ExceptionalCycle ι := Pi.single i 1

theorem basisCycle_def [DecidableEq ι] (i : ι) : basisCycle i = (Pi.single i 1 : ι → ℤ) := rfl

@[simp, grind =] theorem basisCycle_apply [DecidableEq ι] (i j : ι) :
    basisCycle i j = if j = i then 1 else 0 := by simp [basisCycle, Pi.single_apply]

theorem basisCycle_nonneg [DecidableEq ι] (i : ι) : 0 ≤ basisCycle i := fun j ↦ by
  by_cases h : j = i <;> simp [h]

theorem basisCycle_pos [DecidableEq ι] (i : ι) : 0 < basisCycle i :=
  lt_of_le_of_ne (basisCycle_nonneg i) fun h ↦ by have := congrFun h i; simp at this

/-- The **positive support** `supp(D)` of an exceptional cycle `D : ι → ℤ`. -/
def supportCycle [Fintype ι] (D : ι → ℤ) : Finset ι := Finset.univ.filter (fun i ↦ 0 < D i)

theorem supportCycle_def [Fintype ι] (D : ι → ℤ) :
    supportCycle D = Finset.univ.filter (fun i ↦ 0 < D i) := rfl

@[simp, grind =] theorem mem_supportCycle [Fintype ι] {D : ι → ℤ} {i : ι} :
    i ∈ supportCycle D ↔ 0 < D i := by simp [supportCycle]

@[simp] theorem supportCycle_zero [Fintype ι] : supportCycle (0 : ι → ℤ) = ∅ := by ext; simp

@[simp] theorem supportCycle_basisCycle [Fintype ι] [DecidableEq ι] (i : ι) :
    supportCycle (basisCycle i) = {i} := by ext j; by_cases h : j = i <;> simp [h]

theorem supportCycle_mono [Fintype ι] {C D : ι → ℤ} (hCD : C ≤ D) :
    supportCycle C ⊆ supportCycle D := fun _ hi ↦
  mem_supportCycle.mpr (lt_of_lt_of_le (mem_supportCycle.mp hi) (hCD _))

/-- A cycle `D : ι → ℤ` satisfies `0 < D` iff `0 ≤ D` and `supportCycle D` is nonempty. -/
@[simp] theorem pos_iff_nonneg_and_supportCycle_nonempty [Fintype ι] {D : ι → ℤ} :
    0 < D ↔ 0 ≤ D ∧ (supportCycle D).Nonempty := by
  refine ⟨fun hD ↦ ⟨hD.le, ?_⟩, fun ⟨hnn, ⟨i, hi⟩⟩ ↦ lt_of_le_of_ne hnn fun h0 ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hD.ne'
    exact ⟨i, mem_supportCycle.mpr (lt_of_le_of_ne (hD.le i) (Ne.symm hi))⟩
  · rw [mem_supportCycle, ← h0] at hi; exact lt_irrefl 0 hi

/-- The **reduced cycle** supported on `B : Finset ι`, assigning `1` on `B` and `0` outside. -/
def reducedCycle [DecidableEq ι] (B : Finset ι) : ExceptionalCycle ι :=
  fun i ↦ if i ∈ B then 1 else 0

theorem reducedCycle_def [DecidableEq ι] (B : Finset ι) :
    reducedCycle B = fun i ↦ if i ∈ B then (1 : ℤ) else 0 := rfl

@[simp, grind =] theorem reducedCycle_apply [DecidableEq ι] (B : Finset ι) (i : ι) :
    reducedCycle B i = if i ∈ B then 1 else 0 := rfl

@[simp] theorem reducedCycle_empty [DecidableEq ι] : reducedCycle (∅ : Finset ι) = 0 := by ext; simp

@[simp] theorem reducedCycle_singleton [DecidableEq ι] (i : ι) :
    reducedCycle ({i} : Finset ι) = basisCycle i := by ext j; by_cases h : j = i <;> simp [h]

theorem reducedCycle_nonneg [DecidableEq ι] (B : Finset ι) : 0 ≤ reducedCycle B := fun i ↦ by
  by_cases h : i ∈ B <;> simp [h]

@[simp] theorem supportCycle_reducedCycle [Fintype ι] [DecidableEq ι] (B : Finset ι) :
    supportCycle (reducedCycle B) = B := by ext i; by_cases h : i ∈ B <;> simp [h]

theorem reducedCycle_insert [DecidableEq ι] {B : Finset ι} {i : ι} (hi : i ∉ B) :
    reducedCycle (insert i B) = reducedCycle B + basisCycle i := by
  ext j; by_cases hji : j = i <;> simp [hji, hi]
end ExceptionalCycles

/-- A **weighted dual resolution graph** on a finite curve index type `ι` with symmetric
negative-definite integral intersection matrix, nonnegative off-diagonal entries, and
component genera `genus : ι → ℕ`. -/
@[ext] structure ResolutionGraph (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Integral intersection matrix `(E_i · E_j)`. -/
  interMatrix : Matrix ι ι ℤ
  /-- Genus `g(E_i)` of each irreducible exceptional component. -/
  genus : ι → ℕ
  /-- Symmetry of the intersection matrix. -/
  interMatrix_isSymm : interMatrix.IsSymm
  /-- Strict negativity of self-intersections `E_i^2 < 0`. -/
  interMatrix_diag_neg : ∀ i : ι, interMatrix i i < 0
  /-- Nonnegativity of distinct component intersections `E_i · E_j ≥ 0` (`i ≠ j`). -/
  interMatrix_offDiag_nonneg : ∀ i j : ι, i ≠ j → 0 ≤ interMatrix i j
  /-- Negative definiteness of the rationalized intersection matrix. -/
  neg_interMatrix_posDef : (-interMatrix.map (Int.cast : ℤ → ℚ)).PosDef

namespace ResolutionGraph

section StructureAndGraph
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The negated rational intersection matrix `-G.interMatrix.map Int.cast` is Stieltjes. -/
theorem isStieltjes_neg_interMatrix (G : ResolutionGraph ι) :
    Matrix.IsStieltjes (-G.interMatrix.map (Int.cast : ℤ → ℚ)) := by
  rw [Matrix.isStieltjes_iff_posDef, Matrix.isZMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, G.neg_interMatrix_posDef⟩
  simp only [Matrix.neg_apply, Matrix.map_apply, neg_nonpos]
  exact_mod_cast G.interMatrix_offDiag_nonneg i j hij

/-- The unweighted **dual graph** `G.dualGraph : SimpleGraph ι` (`i ≠ j` and `0 < E_i · E_j`). -/
def dualGraph (G : ResolutionGraph ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ 0 < G.interMatrix i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [G.interMatrix_isSymm.apply _ _] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem dualGraph_adj (G : ResolutionGraph ι) (i j : ι) :
    G.dualGraph.Adj i j ↔ i ≠ j ∧ 0 < G.interMatrix i j := Iff.rfl

/-- A subset `B : Finset ι` is **connected** in `G` if `G.dualGraph.induce B` is preconnected. -/
def IsConnectedSubset (G : ResolutionGraph ι) (B : Finset ι) : Prop :=
  (G.dualGraph.induce (B : Set ι)).Preconnected

@[simp, grind =] theorem isConnectedSubset_iff (G : ResolutionGraph ι) (B : Finset ι) :
    G.IsConnectedSubset B ↔ (G.dualGraph.induce (B : Set ι)).Preconnected := Iff.rfl

theorem isConnectedSubset_iff_connected (G : ResolutionGraph ι) {B : Finset ι} (hB : B.Nonempty) :
    G.IsConnectedSubset B ↔ (G.dualGraph.induce (B : Set ι)).Connected :=
  have : Nonempty ↥(B : Set ι) := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

/-- The full resolution graph `G` is **connected** if `G.dualGraph.Connected`. -/
def IsConnected (G : ResolutionGraph ι) : Prop := G.dualGraph.Connected

@[simp, grind =] theorem isConnected_iff (G : ResolutionGraph ι) :
    G.IsConnected ↔ G.dualGraph.Connected := Iff.rfl

theorem IsConnected.nonempty {G : ResolutionGraph ι} (hG : G.IsConnected) : Nonempty ι :=
  SimpleGraph.Connected.nonempty hG

theorem IsConnected.isConnectedSubset_univ {G : ResolutionGraph ι} (hG : G.IsConnected) :
    G.IsConnectedSubset Finset.univ := fun ⟨u, _⟩ ⟨v, _⟩ ↦
  (SimpleGraph.Connected.preconnected hG u v).map (⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun h ↦ h⟩ :
    G.dualGraph →g G.dualGraph.induce ((Finset.univ : Finset ι) : Set ι))

theorem isConnected_iff_isConnectedSubset_univ [Nonempty ι] (G : ResolutionGraph ι) :
    G.IsConnected ↔ G.IsConnectedSubset Finset.univ :=
  ⟨fun h ↦ h.isConnectedSubset_univ, fun h ↦ ⟨fun u v ↦
    (h ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩).map (⟨Subtype.val, fun hxy ↦ hxy⟩ :
      G.dualGraph.induce ((Finset.univ : Finset ι) : Set ι) →g G.dualGraph)⟩⟩

/-- **Principal restriction** `G.restrict B` of a resolution graph `G` to `B : Finset ι`. -/
def restrict (G : ResolutionGraph ι) (B : Finset ι) : ResolutionGraph ↥B where
  interMatrix := G.interMatrix.submatrix Subtype.val Subtype.val
  genus b := G.genus b.1
  interMatrix_isSymm := G.interMatrix_isSymm.submatrix Subtype.val
  interMatrix_diag_neg b := G.interMatrix_diag_neg b.1
  interMatrix_offDiag_nonneg b₁ b₂ hne :=
    G.interMatrix_offDiag_nonneg b₁.1 b₂.1 (Subtype.val_injective.ne hne)
  neg_interMatrix_posDef := by
    let f : ↥B → ι := Subtype.val
    have h : -(G.interMatrix.submatrix f f).map (Int.cast : ℤ → ℚ) =
        (-G.interMatrix.map (Int.cast : ℤ → ℚ)).submatrix f f := by ext; simp
    exact h ▸ (G.isStieltjes_neg_interMatrix.submatrix_of_injective Subtype.val_injective).posDef

@[simp] theorem restrict_interMatrix (G : ResolutionGraph ι) (B : Finset ι) (a b : ↥B) :
    (G.restrict B).interMatrix a b = G.interMatrix a.1 b.1 := rfl

@[simp] theorem restrict_genus (G : ResolutionGraph ι) (B : Finset ι) (a : ↥B) :
    (G.restrict B).genus a = G.genus a.1 := rfl

/-- A resolution graph `G` is **minimal** if it contains no `(-1)`-curves. -/
def IsMinimal (G : ResolutionGraph ι) : Prop := ∀ i : ι, G.genus i = 0 → G.interMatrix i i ≤ -2

@[simp, grind =] theorem isMinimal_iff (G : ResolutionGraph ι) :
    G.IsMinimal ↔ ∀ i : ι, G.genus i = 0 → G.interMatrix i i ≤ -2 := Iff.rfl
end StructureAndGraph

section IntersectionAndEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The integral **intersection pairing** `C · D = ∑ i, ∑ j, C i * G.interMatrix i j * D j`. -/
def inter (G : ResolutionGraph ι) (C D : ι → ℤ) : ℤ := ∑ i, ∑ j, C i * G.interMatrix i j * D j

theorem inter_def (G : ResolutionGraph ι) (C D : ι → ℤ) :
    G.inter C D = ∑ i, ∑ j, C i * G.interMatrix i j * D j := rfl

/-- Symmetry of the intersection pairing. -/
theorem inter_symm (G : ResolutionGraph ι) (C D : ι → ℤ) : G.inter C D = G.inter D C := by
  simp only [inter_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [G.interMatrix_isSymm.apply i j]; ring

@[simp] theorem inter_zero_left (G : ResolutionGraph ι) (D : ι → ℤ) : G.inter 0 D = 0 := by
  simp [inter_def]

@[simp] theorem inter_zero_right (G : ResolutionGraph ι) (C : ι → ℤ) : G.inter C 0 = 0 := by
  simp [inter_def]

theorem inter_add_left (G : ResolutionGraph ι) (A B C : ι → ℤ) :
    G.inter (A + B) C = G.inter A C + G.inter B C := by
  simp only [inter_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem inter_add_right (G : ResolutionGraph ι) (A B C : ι → ℤ) :
    G.inter A (B + C) = G.inter A B + G.inter A C := by
  rw [G.inter_symm, G.inter_add_left, G.inter_symm B A, G.inter_symm C A]

theorem inter_sub_left (G : ResolutionGraph ι) (A B C : ι → ℤ) :
    G.inter (A - B) C = G.inter A C - G.inter B C := by
  simp only [inter_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem inter_basisCycle_basisCycle (G : ResolutionGraph ι) (i j : ι) :
    G.inter (basisCycle i) (basisCycle j) = G.interMatrix i j := by simp [inter_def]

theorem inter_basisCycle_right (G : ResolutionGraph ι) (D : ι → ℤ) (j : ι) :
    G.inter D (basisCycle j) = ∑ i : ι, D i * G.interMatrix i j := by simp [inter_def]

theorem inter_eq_sum_inter_basisCycle (G : ResolutionGraph ι) (C D : ι → ℤ) :
    G.inter C D = ∑ j : ι, D j * G.inter C (basisCycle j) := by
  simp_rw [inter_basisCycle_right, Finset.mul_sum]; rw [inter_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every nonzero cycle `D ≠ 0` has strictly negative self-intersection `G.inter D D < 0`. -/
theorem inter_self_neg (G : ResolutionGraph ι) {D : ι → ℤ} (hD : D ≠ 0) : G.inter D D < 0 := by
  let x : ι → ℚ := fun i ↦ (D i : ℚ)
  have hx : x ≠ 0 := fun hx0 ↦ hD <| funext fun i ↦ Int.cast_eq_zero.mp (congrFun hx0 i)
  have hcast : ((G.inter D D : ℤ) : ℚ) = -(x ⬝ᵥ (-G.interMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x) := by
    simp only [inter_def, Int.cast_sum, Int.cast_mul, dotProduct, Matrix.mulVec, Matrix.neg_apply,
      Matrix.map_apply, x]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact Int.cast_lt_zero.mp (hcast ▸ neg_lt_zero.mpr
    (G.isStieltjes_neg_interMatrix.dotProduct_mulVec_pos hx))

theorem inter_self_nonpos (G : ResolutionGraph ι) (D : ι → ℤ) : G.inter D D ≤ 0 := by
  rcases eq_or_ne D 0 with rfl | hne; · simp
  · exact (G.inter_self_neg hne).le

theorem inter_self_eq_zero_iff (G : ResolutionGraph ι) (D : ι → ℤ) : G.inter D D = 0 ↔ D = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (G.inter_self_neg hne).ne h0, fun h0 ↦ by subst h0; simp⟩

/-- Two nonnegative cycles with disjoint supports have nonnegative intersection pairing. -/
theorem inter_nonneg_of_disjoint (G : ResolutionGraph ι) {U V : ι → ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hUV : ∀ i : ι, U i = 0 ∨ V i = 0) : 0 ≤ G.inter U V := by
  rw [inter_def]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j; · subst hij; rcases hUV i with h0 | h0 <;> simp [h0]
  · exact mul_nonneg (mul_nonneg (hU i) (G.interMatrix_offDiag_nonneg i j hij)) (hV j)

theorem inter_nonneg_of_nonneg_of_disjoint_support (G : ResolutionGraph ι) {U V : ι → ℤ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hdisj : Disjoint (supportCycle U) (supportCycle V)) :
    0 ≤ G.inter U V := by
  refine G.inter_nonneg_of_disjoint hU hV fun i ↦ ?_; by_contra hboth; push Not at hboth
  exact Finset.disjoint_left.mp hdisj
    (mem_supportCycle.mpr (lt_of_le_of_ne (hU i) (Ne.symm hboth.1)))
    (mem_supportCycle.mpr (lt_of_le_of_ne (hV i) (Ne.symm hboth.2)))

theorem inter_basisCycle_right_mono_of_eq (G : ResolutionGraph ι) {C D : ι → ℤ} {j : ι}
    (hCD : C ≤ D) (hj : C j = D j) : G.inter C (basisCycle j) ≤ G.inter D (basisCycle j) := by
  rw [G.inter_basisCycle_right, G.inter_basisCycle_right]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hij : i = j; · subst hij; rw [hj]
  · exact mul_le_mul_of_nonneg_right (hCD i) (G.interMatrix_offDiag_nonneg i j hij)

/-- Disjoint nonnegative cycles `U, V` joined by an edge `i ~ j` with `1 ≤ U i`, `1 ≤ V j`
satisfy `1 ≤ G.inter U V`. -/
theorem inter_pos_of_adj_of_disjoint (G : ResolutionGraph ι) {U V : ι → ℤ} (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hdisj : ∀ k : ι, U k = 0 ∨ V k = 0) {i j : ι} (hadj : G.dualGraph.Adj i j)
    (hi : 1 ≤ U i) (hj : 1 ≤ V j) : 1 ≤ G.inter U V := by
  rw [inter_def]
  have hnn : ∀ a b, 0 ≤ U a * G.interMatrix a b * V b := fun a b ↦ by
    by_cases hab : a = b; · subst hab; rcases hdisj a with h0 | h0 <;> simp [h0]
    · exact mul_nonneg (mul_nonneg (hU a) (G.interMatrix_offDiag_nonneg a b hab)) (hV b)
  have h1 : 1 ≤ U i * G.interMatrix i j := by have := hadj.2; nlinarith
  exact (by nlinarith : 1 ≤ U i * G.interMatrix i j * V j).trans
    ((Finset.single_le_sum (fun b _ ↦ hnn i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b) (Finset.mem_univ i)))

/-- The adjunction **canonical pairing** `K_X · D = ∑ i, D i * (-E_i^2 + 2 g(E_i) - 2)`. -/
def canonicalInter (G : ResolutionGraph ι) (D : ι → ℤ) : ℤ :=
  ∑ i : ι, D i * (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2)

theorem canonicalInter_def (G : ResolutionGraph ι) (D : ι → ℤ) :
    G.canonicalInter D = ∑ i : ι, D i * (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2) := rfl

@[simp] theorem canonicalInter_zero (G : ResolutionGraph ι) : G.canonicalInter 0 = 0 := by
  simp [canonicalInter_def]

theorem canonicalInter_add (G : ResolutionGraph ι) (C D : ι → ℤ) :
    G.canonicalInter (C + D) = G.canonicalInter C + G.canonicalInter D := by
  simp only [canonicalInter_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem canonicalInter_basisCycle (G : ResolutionGraph ι) (i : ι) :
    G.canonicalInter (basisCycle i) = -G.interMatrix i i + 2 * (G.genus i : ℤ) - 2 := by
  simp [canonicalInter_def]

private lemma two_dvd_sum_offDiag_symm {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hf : ∀ a b : Fin n, f a b = f b a) :
    2 ∣ ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then f a b else 0 := by
  have hsplit : (∑ a : Fin n, ∑ b : Fin n, if a ≠ b then f a b else 0) =
      (∑ a, ∑ b, if a < b then f a b else 0) + (∑ a, ∑ b, if b < a then f a b else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  have hswap : (∑ a : Fin n, ∑ b, if b < a then f a b else 0) =
      ∑ a, ∑ b, if a < b then f a b else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
      by rw [hf a b]
  rw [hsplit, hswap, ← two_mul]; exact dvd_mul_right 2 _

/-- **Adjunction parity**: `D^2 + K_X · D` is always even for every `D : ι → ℤ`. -/
theorem two_dvd_inter_add_canonicalInter (G : ResolutionGraph ι) (D : ι → ℤ) :
    2 ∣ G.inter D D + G.canonicalInter D := by
  have hdiag_split : G.inter D D = (∑ i : ι, D i * G.interMatrix i i * D i) +
      (∑ i : ι, ∑ j : ι, if i ≠ j then D i * G.interMatrix i j * D j else 0) := by
    rw [inter_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← show (∑ j : ι, if i = j then D i * G.interMatrix i j * D j else 0) =
        D i * G.interMatrix i i * D i by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]
  have hdiag_even : 2 ∣ (∑ i : ι, D i * G.interMatrix i i * D i) + G.canonicalInter D := by
    rw [canonicalInter_def, ← Finset.sum_add_distrib]; refine Finset.dvd_sum fun i _ ↦ ?_
    rw [show D i * G.interMatrix i i * D i +
        D i * (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2) =
        G.interMatrix i i * (D i * (D i - 1)) + 2 * (D i * ((G.genus i : ℤ) - 1)) by ring]
    have hmul : 2 ∣ D i * (D i - 1) := by
      rcases Int.emod_two_eq_zero_or_one (D i) with h0 | h1
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
    exact dvd_add (dvd_mul_of_dvd_right hmul _) (dvd_mul_right 2 _)
  have hoff_even : 2 ∣ ∑ i : ι, ∑ j : ι, if i ≠ j then D i * G.interMatrix i j * D j else 0 := by
    obtain ⟨e⟩ := Fintype.truncEquivFin ι
    let f : Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℤ := fun a b ↦
      D (e.symm a) * G.interMatrix (e.symm a) (e.symm b) * D (e.symm b)
    have heq : (∑ i : ι, ∑ j : ι, if i ≠ j then D i * G.interMatrix i j * D j else 0) =
        ∑ a, ∑ b, if a ≠ b then f a b else 0 :=
      Fintype.sum_equiv e _ (fun a ↦ ∑ b, if a ≠ b then f a b else 0) fun i ↦
        Fintype.sum_equiv e _ _ fun j ↦ by simp [f]
    rw [heq]; exact two_dvd_sum_offDiag_symm f fun a b ↦ by
      simp only [f, G.interMatrix_isSymm.apply (e.symm a) (e.symm b)]; ring
  rw [hdiag_split, add_assoc, add_comm (∑ i, ∑ j, _), ← add_assoc]
  exact dvd_add hdiag_even hoff_even

/-- The **Riemann–Roch cycle Euler characteristic** `χ(D) = -(D^2 + K_X · D) / 2`. -/
def cycleEuler (G : ResolutionGraph ι) (D : ι → ℤ) : ℤ := -(G.inter D D + G.canonicalInter D) / 2

theorem cycleEuler_def (G : ResolutionGraph ι) (D : ι → ℤ) :
    G.cycleEuler D = -(G.inter D D + G.canonicalInter D) / 2 := rfl

/-- Exact untotalized identity `2 * G.cycleEuler D = -(G.inter D D + G.canonicalInter D)`. -/
theorem two_mul_cycleEuler (G : ResolutionGraph ι) (D : ι → ℤ) :
    2 * G.cycleEuler D = -(G.inter D D + G.canonicalInter D) :=
  Int.mul_ediv_cancel' (dvd_neg.mpr (G.two_dvd_inter_add_canonicalInter D))

@[simp] theorem cycleEuler_zero (G : ResolutionGraph ι) : G.cycleEuler 0 = 0 := by
  have := G.two_mul_cycleEuler 0; simp at this; omega

@[simp] theorem cycleEuler_basisCycle (G : ResolutionGraph ι) (i : ι) :
    G.cycleEuler (basisCycle i) = 1 - (G.genus i : ℤ) := by
  have h := G.two_mul_cycleEuler (basisCycle i)
  simp only [inter_basisCycle_basisCycle, canonicalInter_basisCycle] at h; omega

/-- **Riemann–Roch additivity**: `χ(A + B) = χ(A) + χ(B) - A · B`. -/
theorem cycleEuler_add (G : ResolutionGraph ι) (A B : ι → ℤ) :
    G.cycleEuler (A + B) = G.cycleEuler A + G.cycleEuler B - G.inter A B := by
  have hAB := G.two_mul_cycleEuler (A + B)
  have hA := G.two_mul_cycleEuler A; have hB := G.two_mul_cycleEuler B
  rw [G.inter_add_left, G.inter_add_right, G.inter_add_right, G.inter_symm B A,
    G.canonicalInter_add] at hAB; omega

theorem cycleEuler_add_basisCycle (G : ResolutionGraph ι) (D : ι → ℤ) (i : ι) :
    G.cycleEuler (D + basisCycle i) =
      G.cycleEuler D + 1 - (G.genus i : ℤ) - G.inter D (basisCycle i) := by
  rw [G.cycleEuler_add, G.cycleEuler_basisCycle]; omega

/-- **Lattice submodularity identity** for `cycleEuler`. -/
theorem cycleEuler_inf_add_sup (G : ResolutionGraph ι) (A B : ι → ℤ) :
    G.cycleEuler (A ⊓ B) + G.cycleEuler (A ⊔ B) =
      G.cycleEuler A + G.cycleEuler B - G.inter (A - A ⊓ B) (B - A ⊓ B) := by
  set M := A ⊓ B; set U := A - M; set V := B - M
  have hA : A = M + U := (add_sub_cancel M A).symm; have hB : B = M + V := (add_sub_cancel M B).symm
  have hsup : A ⊔ B = M + U + V := funext fun i ↦ by
    simp only [M, U, V, Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.inf_apply]; omega
  have h1 : G.cycleEuler (A ⊔ B) = G.cycleEuler A + G.cycleEuler V - G.inter M V - G.inter U V := by
    rw [hsup, ← hA, G.cycleEuler_add]
    have : G.inter A V = G.inter M V + G.inter U V := by conv_lhs => rw [hA, G.inter_add_left]
    omega
  have h2 : G.cycleEuler B = G.cycleEuler M + G.cycleEuler V - G.inter M V := by
    conv_lhs => rw [hB]; exact G.cycleEuler_add M V
  omega

/-- **Lattice submodularity inequality**: `χ(A ⊓ B) + χ(A ⊔ B) ≤ χ(A) + χ(B)`. -/
theorem cycleEuler_inf_add_sup_le (G : ResolutionGraph ι) (A B : ι → ℤ) :
    G.cycleEuler (A ⊓ B) + G.cycleEuler (A ⊔ B) ≤ G.cycleEuler A + G.cycleEuler B := by
  have hU : 0 ≤ A - A ⊓ B := fun i ↦ sub_nonneg.mpr (inf_le_left (a := A) (b := B) i)
  have hV : 0 ≤ B - A ⊓ B := fun i ↦ sub_nonneg.mpr (inf_le_right (a := A) (b := B) i)
  have hdisj : ∀ i : ι, (A - A ⊓ B) i = 0 ∨ (B - A ⊓ B) i = 0 := fun i ↦ by
    simp only [Pi.sub_apply, Pi.inf_apply]; omega
  linarith [G.cycleEuler_inf_add_sup A B, G.inter_nonneg_of_disjoint hU hV hdisj]

private lemma exists_adj_across_of_walk {G : ResolutionGraph ι} {B S : Finset ι}
    {a b : ↥(B : Set ι)} (w : (G.dualGraph.induce (B : Set ι)).Walk a b)
    (ha : a.1 ∈ S) (hb : b.1 ∉ S) :
    ∃ s t : ↥(B : Set ι), s.1 ∈ S ∧ t.1 ∉ S ∧ G.dualGraph.Adj s.1 t.1 := by
  induction w with
  | nil => exact absurd ha hb
  | @cons a c _ hadj _ ih => by_cases hc : c.1 ∈ S <;> [exact ih hc hb; exact ⟨a, c, ha, hc, hadj⟩]

private lemma cycleEuler_reducedCycle_le_one_aux (G : ResolutionGraph ι) {B : Finset ι}
    (hconn : G.IsConnectedSubset B) :
    ∀ (k : ℕ) (S : Finset ι), S ⊆ B → S.Nonempty → (B \ S).card = k →
      G.cycleEuler (reducedCycle S) ≤ 1 → G.cycleEuler (reducedCycle B) ≤ 1
  | 0, S, hSB, _, hk, hle => by
    rwa [← Finset.Subset.antisymm hSB
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk))]
  | k + 1, S, hSB, ⟨u, huS⟩, hk, hle => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (B \ S).card)
    obtain ⟨w⟩ := hconn ⟨u, hSB huS⟩ ⟨v, (Finset.mem_sdiff.mp hv).1⟩
    obtain ⟨s, t, hsS, htS, hadj⟩ := exists_adj_across_of_walk w huS (Finset.mem_sdiff.mp hv).2
    have hk' : (B \ insert t.1 S).card = k := by
      have : B \ insert t.1 S = (B \ S).erase t.1 := by ext x; simp [and_left_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨t.2, htS⟩), hk]; omega
    have hpair : 1 ≤ G.inter (reducedCycle S) (basisCycle t.1) := by
      refine G.inter_pos_of_adj_of_disjoint (reducedCycle_nonneg S) (basisCycle_nonneg t.1)
        (fun x ↦ ?_) hadj (by simp [hsS]) (by simp)
      by_cases hx : x = t.1; · subst hx; exact Or.inl (by simp [htS])
      · exact Or.inr (by simp [hx])
    have hle' : G.cycleEuler (reducedCycle (insert t.1 S)) ≤ 1 := by
      rw [reducedCycle_insert htS, G.cycleEuler_add_basisCycle]
      have : (0 : ℤ) ≤ (G.genus t.1 : ℤ) := Int.natCast_nonneg _; omega
    exact G.cycleEuler_reducedCycle_le_one_aux hconn k (insert t.1 S)
      (Finset.insert_subset_iff.mpr ⟨t.2, hSB⟩) ⟨t.1, Finset.mem_insert_self t.1 S⟩ hk' hle'

/-- Every nonempty connected subset `B : Finset ι` has `G.cycleEuler (reducedCycle B) ≤ 1`. -/
theorem cycleEuler_reducedCycle_le_one (G : ResolutionGraph ι) {B : Finset ι} (hB : B.Nonempty)
    (hconn : G.IsConnectedSubset B) : G.cycleEuler (reducedCycle B) ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hB
  refine G.cycleEuler_reducedCycle_le_one_aux hconn (B \ {i₀}).card {i₀}
    (Finset.singleton_subset_iff.mpr hi₀) (Finset.singleton_nonempty i₀) rfl ?_
  rw [reducedCycle_singleton, G.cycleEuler_basisCycle]
  have : (0 : ℤ) ≤ (G.genus i₀ : ℤ) := Int.natCast_nonneg _; omega

/-- A resolution graph `G` has an **integral canonical cycle** if some `K : ι → ℤ` represents
`G.canonicalInter` against every basis cycle. -/
def HasIntegralCanonicalCycle (G : ResolutionGraph ι) : Prop :=
  ∃ K : ι → ℤ, ∀ i : ι, G.inter K (basisCycle i) = G.canonicalInter (basisCycle i)

@[simp, grind =] theorem hasIntegralCanonicalCycle_iff (G : ResolutionGraph ι) :
    G.HasIntegralCanonicalCycle ↔
      ∃ K : ι → ℤ, ∀ i : ι, G.inter K (basisCycle i) = G.canonicalInter (basisCycle i) := Iff.rfl

/-- An integral canonical cycle `K` represents `G.canonicalInter` on all cycles `D : ι → ℤ`. -/
theorem HasIntegralCanonicalCycle.inter_eq_canonicalInter {G : ResolutionGraph ι} {K : ι → ℤ}
    (hK : ∀ i : ι, G.inter K (basisCycle i) = G.canonicalInter (basisCycle i)) (D : ι → ℤ) :
    G.inter K D = G.canonicalInter D := by
  rw [G.inter_eq_sum_inter_basisCycle, canonicalInter_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hK i, canonicalInter_basisCycle]
end IntersectionAndEuler

section FundamentalCycle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A cycle `D : ι → ℤ` is **anti-nef on `B`** if `G.inter D (basisCycle i) ≤ 0` for `i ∈ B`. -/
def IsAntiNefOn (G : ResolutionGraph ι) (B : Finset ι) (D : ι → ℤ) : Prop :=
  ∀ i ∈ B, G.inter D (basisCycle i) ≤ 0

@[simp, grind =] theorem isAntiNefOn_iff (G : ResolutionGraph ι) (B : Finset ι) (D : ι → ℤ) :
    G.IsAntiNefOn B D ↔ ∀ i ∈ B, G.inter D (basisCycle i) ≤ 0 := Iff.rfl

theorem IsAntiNefOn.mono {G : ResolutionGraph ι} {B₁ B₂ : Finset ι} {D : ι → ℤ} (hB : B₁ ⊆ B₂)
    (hD : G.IsAntiNefOn B₂ D) : G.IsAntiNefOn B₁ D := fun i hi ↦ hD i (hB hi)

/-- **Infimum closure** of `IsAntiNefOn`. -/
theorem IsAntiNefOn.inf {G : ResolutionGraph ι} {B : Finset ι} {D₁ D₂ : ι → ℤ}
    (h₁ : G.IsAntiNefOn B D₁) (h₂ : G.IsAntiNefOn B D₂) : G.IsAntiNefOn B (D₁ ⊓ D₂) := fun i hi ↦ by
  rcases le_total (D₁ i) (D₂ i) with hle | hle
  · exact (G.inter_basisCycle_right_mono_of_eq inf_le_left (inf_of_le_left hle)).trans (h₁ i hi)
  · exact (G.inter_basisCycle_right_mono_of_eq inf_le_right (inf_of_le_right hle)).trans (h₂ i hi)

theorem IsAntiNefOn.inter_nonpos_of_support {G : ResolutionGraph ι} {B : Finset ι} {C D : ι → ℤ}
    (hD : G.IsAntiNefOn B D) (hC : 0 ≤ C) (hsupp : supportCycle C ⊆ B) : G.inter D C ≤ 0 := by
  rw [G.inter_eq_sum_inter_basisCycle]; refine Finset.sum_nonpos fun i _ ↦ ?_
  by_cases hi : i ∈ B; · exact mul_nonpos_of_nonneg_of_nonpos (hC i) (hD i hi)
  · have h0 : C i = 0 :=
      le_antisymm (not_lt.mp fun hp ↦ hi (hsupp (mem_supportCycle.mpr hp))) (hC i)
    simp [h0]

/-- A cycle `D : ι → ℤ` is **anti-nef** if `G.inter D (basisCycle i) ≤ 0` for all `i : ι`. -/
def IsAntiNef (G : ResolutionGraph ι) (D : ι → ℤ) : Prop := ∀ i : ι, G.inter D (basisCycle i) ≤ 0

@[simp, grind =] theorem isAntiNef_iff (G : ResolutionGraph ι) (D : ι → ℤ) :
    G.IsAntiNef D ↔ ∀ i : ι, G.inter D (basisCycle i) ≤ 0 := Iff.rfl

theorem isAntiNefOn_univ_iff (G : ResolutionGraph ι) (D : ι → ℤ) :
    G.IsAntiNefOn Finset.univ D ↔ G.IsAntiNef D := by simp

/-- **Infimum closure** of `IsAntiNef`. -/
theorem IsAntiNef.inf {G : ResolutionGraph ι} {D₁ D₂ : ι → ℤ} (h₁ : G.IsAntiNef D₁)
    (h₂ : G.IsAntiNef D₂) : G.IsAntiNef (D₁ ⊓ D₂) :=
  (isAntiNefOn_univ_iff G _).mp (((isAntiNefOn_univ_iff G D₁).mpr h₁).inf
    ((isAntiNefOn_univ_iff G D₂).mpr h₂))

/-- Every anti-nef cycle on a resolution graph is nonnegative (`0 ≤ D`). -/
theorem IsAntiNef.nonneg {G : ResolutionGraph ι} {D : ι → ℤ} (hD : G.IsAntiNef D) : 0 ≤ D := by
  set P : ι → ℤ := D ⊔ 0; set N : ι → ℤ := (-D) ⊔ 0
  have hdecomp : D = P - N := funext fun i ↦ by
    simp only [P, N, Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; omega
  have hdisj : ∀ i : ι, N i = 0 ∨ P i = 0 := fun i ↦ by
    simp only [P, N, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; omega
  have hcross := G.inter_nonneg_of_disjoint (le_sup_right : 0 ≤ N) le_sup_right hdisj
  have hpair := ((isAntiNefOn_univ_iff G D).mpr hD).inter_nonpos_of_support (C := N)
    le_sup_right (Finset.subset_univ _)
  have hexp : G.inter D N = G.inter P N - G.inter N N := by
    conv_lhs => rw [hdecomp]; exact G.inter_sub_left P N N
  have hN0 := (G.inter_self_eq_zero_iff N).mp
    (le_antisymm (G.inter_self_nonpos N) (by linarith [G.inter_symm P N]))
  intro i; have hi := congrFun hN0 i
  simp only [N, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega

theorem IsAntiNef.inter_nonpos_of_nonneg {G : ResolutionGraph ι} {D : ι → ℤ} (hD : G.IsAntiNef D)
    {C : ι → ℤ} (hC : 0 ≤ C) : G.inter D C ≤ 0 :=
  ((isAntiNefOn_univ_iff G D).mpr hD).inter_nonpos_of_support hC (Finset.subset_univ _)

/-- **Full-support propagation on connected subsets**: if `0 < D`, `supportCycle D ⊆ B`,
`G.IsConnectedSubset B`, and `G.IsAntiNefOn B D`, then `supportCycle D = B`. -/
theorem supportCycle_eq_of_isAntiNefOn_of_isConnectedSubset (G : ResolutionGraph ι)
    {B : Finset ι} {D : ι → ℤ} (hD : 0 < D) (hsupp : supportCycle D ⊆ B)
    (hconn : G.IsConnectedSubset B) (hant : G.IsAntiNefOn B D) : supportCycle D = B := by
  refine Finset.Subset.antisymm hsupp fun j hj ↦ ?_
  obtain ⟨i₀, hi₀⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp hD).2
  obtain ⟨w⟩ := hconn ⟨i₀, hsupp hi₀⟩ ⟨j, hj⟩
  have hprop : ∀ {a b : ↥(B : Set ι)},
      (G.dualGraph.induce (B : Set ι)).Walk a b → 0 < D a.1 → 0 < D b.1 := by
    intro a b walk ha; induction walk with
    | nil => exact ha
    | @cons a c _ hadj _ ih =>
      refine ih ?_; by_contra hc
      have hDc : D c.1 = 0 := le_antisymm (not_lt.mp hc) (hD.le c.1)
      have hge : D a.1 * G.interMatrix a.1 c.1 ≤ G.inter D (basisCycle c.1) := by
        rw [G.inter_basisCycle_right]
        refine Finset.single_le_sum (f := fun k ↦ D k * G.interMatrix k c.1) (fun k _ ↦ ?_)
          (Finset.mem_univ a.1)
        by_cases hkc : k = c.1; · subst hkc; simp [hDc]
        · exact mul_nonneg (hD.le k) (G.interMatrix_offDiag_nonneg k c.1 hkc)
      exact not_lt_of_ge (hant c.1 c.2) (lt_of_lt_of_le (mul_pos ha hadj.2) hge)
  exact mem_supportCycle.mpr (hprop w (mem_supportCycle.mp hi₀))

private lemma exists_antiNefOn_of_finset (G : ResolutionGraph ι) (B : Finset ι) :
    ∃ w : ι → ℤ, 0 ≤ w ∧ supportCycle w = B ∧ G.IsAntiNefOn B w := by
  let M : Matrix ↥B ↥B ℚ := -(G.restrict B).interMatrix.map (Int.cast : ℤ → ℚ)
  have hM : M.IsStieltjes := (G.restrict B).isStieltjes_neg_interMatrix
  let v : ↥B → ℚ := M⁻¹ *ᵥ fun _ ↦ (1 : ℚ)
  have hMv : M *ᵥ v = fun _ ↦ (1 : ℚ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M
      ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]
  have hv_pos : ∀ b : ↥B, 0 < v b := fun b ↦ by
    have hsum : v b = ∑ c : ↥B, M⁻¹ b c := by simp [v, Matrix.mulVec, dotProduct]
    exact hsum ▸ lt_of_lt_of_le (hM.inv_diag_pos b)
      (Finset.single_le_sum (fun c _ ↦ hM.inv_apply_nonneg b c) (Finset.mem_univ b))
  let N : ℕ := ∏ b : ↥B, (v b).den; have hN_pos : 0 < N := Finset.prod_pos fun b _ ↦ (v b).pos
  let u : ↥B → ℤ := fun b ↦ (v b).num * ↑(N / (v b).den)
  have hu_cast : ∀ b : ↥B, (u b : ℚ) = (N : ℚ) * v b := fun b ↦ by
    have hdvd := Finset.dvd_prod_of_mem (fun x : ↥B ↦ (v x).den) (Finset.mem_univ b)
    calc (u b : ℚ) = ((v b).num : ℚ) * ((N : ℚ) / ((v b).den : ℚ)) := by
          simp only [u, Int.cast_mul, Int.cast_natCast]
          rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (v b).den_nz)]
      _ = (N : ℚ) * (((v b).num : ℚ) / ((v b).den : ℚ)) := by ring
      _ = (N : ℚ) * v b := by rw [Rat.num_div_den]
  have hu_pos : ∀ b : ↥B, 0 < u b := fun b ↦
    Int.cast_pos.mp (by rw [hu_cast b]; exact mul_pos (Nat.cast_pos.mpr hN_pos) (hv_pos b))
  let w : ι → ℤ := fun i ↦ if h : i ∈ B then u ⟨i, h⟩ else 0
  refine ⟨w, fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · dsimp [w]; split_ifs with hi <;> [exact (hu_pos ⟨i, hi⟩).le; exact le_rfl]
  · ext i; dsimp [w]; by_cases hi : i ∈ B <;> simp [hi, hu_pos]
  · have hsum : G.inter w (basisCycle i) =
        ∑ b : ↥B, u b * (G.restrict B).interMatrix b ⟨i, hi⟩ := by
      rw [G.inter_basisCycle_right, ← (Finset.sum_subset (Finset.subset_univ B)
        fun j _ hj ↦ by simp [w, hj]), ← Finset.sum_coe_sort B (fun j ↦ w j * G.interMatrix j i)]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [w, b.2]
    have hq : ((G.inter w (basisCycle i) : ℤ) : ℚ) = -(N : ℚ) := by
      rw [hsum]; push_cast
      have hsym : (∑ b : ↥B, ((u b : ℤ) : ℚ) * ((G.restrict B).interMatrix b ⟨i, hi⟩ : ℚ)) =
          -(M *ᵥ (fun b ↦ (u b : ℚ))) ⟨i, hi⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.map_apply, M,
          (G.restrict B).interMatrix_isSymm.apply ⟨i, hi⟩]; simp [Finset.sum_neg_distrib, mul_comm]
      rw [hsym, show (fun b : ↥B ↦ (u b : ℚ)) = (N : ℚ) • v from funext hu_cast,
        Matrix.mulVec_smul, hMv, Pi.smul_apply, smul_eq_mul, mul_one]
    exact (Int.cast_lt_zero.mp (hq ▸ neg_lt_zero.mpr (Nat.cast_pos.mpr hN_pos))).le

/-- **Existence and uniqueness of Artin's fundamental cycle on `B`**. -/
theorem existsUnique_fundamentalCycleOn (G : ResolutionGraph ι) (B : Finset ι) :
    ∃! Z : ι → ℤ, (0 ≤ Z ∧ supportCycle Z = B ∧ G.IsAntiNefOn B Z) ∧
      ∀ D : ι → ℤ, 0 ≤ D → supportCycle D = B → G.IsAntiNefOn B D → Z ≤ D := by
  classical
  let S : Set (ι → ℤ) := {D | 0 ≤ D ∧ supportCycle D = B ∧ G.IsAntiNefOn B D}
  have hne : ((fun D : ι → ℤ ↦ ∑ i : ι, (D i).toNat) '' S).Nonempty := by
    obtain ⟨w, hw⟩ := G.exists_antiNefOn_of_finset B; exact ⟨_, ⟨w, hw, rfl⟩⟩
  obtain ⟨Z₀, hZ₀S, hdeg⟩ := Nat.find_spec hne; dsimp only at hdeg
  have hZ₀_le : ∀ D ∈ S, Z₀ ≤ D := fun D hD ↦ by
    have hinf_supp : supportCycle (Z₀ ⊓ D) = B := by
      ext i; simp only [mem_supportCycle, Pi.inf_apply, lt_inf_iff]
      rw [← mem_supportCycle, ← mem_supportCycle, hZ₀S.2.1, hD.2.1, and_self]
    have hinf : Z₀ ⊓ D ∈ S := ⟨fun i ↦ le_inf (hZ₀S.1 i) (hD.1 i), hinf_supp, hZ₀S.2.2.inf hD.2.2⟩
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), ((Z₀ ⊓ D) i).toNat ≤ (Z₀ i).toNat :=
      fun i _ ↦ Int.toNat_le_toNat (inf_le_left (a := Z₀) (b := D) i)
    have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp
      (le_antisymm (Finset.sum_le_sum hterm) (hdeg ▸ Nat.find_min' hne ⟨Z₀ ⊓ D, hinf, rfl⟩))
    intro i; have hi := congrArg (Nat.cast : ℕ → ℤ) (hall i (Finset.mem_univ i))
    rw [Int.toNat_of_nonneg (hinf.1 i), Int.toNat_of_nonneg (hZ₀S.1 i)] at hi
    exact hi ▸ inf_le_right (a := Z₀) (b := D) i
  refine ⟨Z₀, ⟨hZ₀S, fun D hnn hsupp hant ↦ hZ₀_le D ⟨hnn, hsupp, hant⟩⟩, fun Z₁ ⟨hZ₁S, hZ₁_le⟩ ↦
    le_antisymm (hZ₁_le Z₀ hZ₀S.1 hZ₀S.2.1 hZ₀S.2.2) (hZ₀_le Z₁ hZ₁S)⟩

/-- **Artin's fundamental cycle `Z_B`** on `B : Finset ι`. -/
noncomputable def fundamentalCycleOn (G : ResolutionGraph ι) (B : Finset ι) :
    ExceptionalCycle ι := (G.existsUnique_fundamentalCycleOn B).choose

theorem fundamentalCycleOn_def (G : ResolutionGraph ι) (B : Finset ι) :
    G.fundamentalCycleOn B = (G.existsUnique_fundamentalCycleOn B).choose := rfl

theorem fundamentalCycleOn_nonneg (G : ResolutionGraph ι) (B : Finset ι) :
    0 ≤ G.fundamentalCycleOn B := (G.existsUnique_fundamentalCycleOn B).choose_spec.1.1.1

@[simp] theorem supportCycle_fundamentalCycleOn (G : ResolutionGraph ι) (B : Finset ι) :
    supportCycle (G.fundamentalCycleOn B) = B :=
  (G.existsUnique_fundamentalCycleOn B).choose_spec.1.1.2.1

theorem fundamentalCycleOn_pos_iff (G : ResolutionGraph ι) (B : Finset ι) :
    0 < G.fundamentalCycleOn B ↔ B.Nonempty := by
  rw [pos_iff_nonneg_and_supportCycle_nonempty, supportCycle_fundamentalCycleOn]
  exact and_iff_right (G.fundamentalCycleOn_nonneg B)

theorem one_le_fundamentalCycleOn_of_mem (G : ResolutionGraph ι) {B : Finset ι} {i : ι}
    (hi : i ∈ B) : 1 ≤ G.fundamentalCycleOn B i :=
  Int.add_one_le_of_lt (mem_supportCycle.mp ((G.supportCycle_fundamentalCycleOn B).symm ▸ hi))

theorem fundamentalCycleOn_isAntiNefOn (G : ResolutionGraph ι) (B : Finset ι) :
    G.IsAntiNefOn B (G.fundamentalCycleOn B) :=
  (G.existsUnique_fundamentalCycleOn B).choose_spec.1.1.2.2

/-- **Minimality of `G.fundamentalCycleOn B`**: if `0 ≤ D`, `B ⊆ supportCycle D`, and
`G.IsAntiNefOn B D`, then `G.fundamentalCycleOn B ≤ D`. -/
theorem fundamentalCycleOn_le (G : ResolutionGraph ι) {B : Finset ι} {D : ι → ℤ} (hnn : 0 ≤ D)
    (hB : B ⊆ supportCycle D) (hant : G.IsAntiNefOn B D) : G.fundamentalCycleOn B ≤ D := by
  set M := D ⊓ G.fundamentalCycleOn B
  have hM_supp : supportCycle M = B := by
    ext i; simp only [M, mem_supportCycle, Pi.inf_apply, lt_inf_iff]
    rw [← mem_supportCycle, ← mem_supportCycle, G.supportCycle_fundamentalCycleOn B]
    exact ⟨fun ⟨_, hiB⟩ ↦ hiB, fun hiB ↦ ⟨hB hiB, hiB⟩⟩
  exact ((G.existsUnique_fundamentalCycleOn B).choose_spec.1.2 M
    (fun i ↦ le_inf (hnn i) (G.fundamentalCycleOn_nonneg B i)) hM_supp
    (hant.inf (G.fundamentalCycleOn_isAntiNefOn B))).trans inf_le_left

theorem fundamentalCycleOn_le_of_isConnectedSubset (G : ResolutionGraph ι) {B : Finset ι}
    (hconn : G.IsConnectedSubset B) {D : ι → ℤ} (hD : 0 < D) (hsupp : supportCycle D ⊆ B)
    (hant : G.IsAntiNefOn B D) : G.fundamentalCycleOn B ≤ D :=
  G.fundamentalCycleOn_le hD.le
    (by rw [G.supportCycle_eq_of_isAntiNefOn_of_isConnectedSubset hD hsupp hconn hant]) hant

/-- **Subset monotonicity of fundamental cycles**: `B₁ ⊆ B₂ → Z_{B₁} ≤ Z_{B₂}`. -/
theorem fundamentalCycleOn_mono (G : ResolutionGraph ι) {B₁ B₂ : Finset ι} (hB : B₁ ⊆ B₂) :
    G.fundamentalCycleOn B₁ ≤ G.fundamentalCycleOn B₂ :=
  G.fundamentalCycleOn_le (G.fundamentalCycleOn_nonneg B₂)
    (by rw [G.supportCycle_fundamentalCycleOn B₂]; exact hB)
    ((G.fundamentalCycleOn_isAntiNefOn B₂).mono hB)

@[simp] theorem fundamentalCycleOn_empty (G : ResolutionGraph ι) : G.fundamentalCycleOn ∅ = 0 :=
  le_antisymm (G.fundamentalCycleOn_le le_rfl (Finset.empty_subset _) (fun _ h ↦ by simp at h))
    (G.fundamentalCycleOn_nonneg ∅)

@[simp] theorem fundamentalCycleOn_singleton (G : ResolutionGraph ι) (i : ι) :
    G.fundamentalCycleOn {i} = basisCycle i := by
  refine le_antisymm ?_ fun j ↦ ?_
  · refine G.fundamentalCycleOn_le (basisCycle_nonneg i) (by simp) fun j hj ↦ ?_
    rw [Finset.mem_singleton.mp hj, inter_basisCycle_basisCycle]
    exact (G.interMatrix_diag_neg i).le
  · by_cases hji : j = i; · subst hji; simpa using G.one_le_fundamentalCycleOn_of_mem (by simp)
    · simp only [basisCycle_apply, hji, ↓reduceIte]; exact G.fundamentalCycleOn_nonneg {i} j

/-- **Artin's fundamental cycle `Z_E`** of the full resolution graph `G`. -/
noncomputable def fundamentalCycle (G : ResolutionGraph ι) : ExceptionalCycle ι :=
  G.fundamentalCycleOn Finset.univ

theorem fundamentalCycle_def (G : ResolutionGraph ι) :
    G.fundamentalCycle = G.fundamentalCycleOn Finset.univ := rfl

theorem fundamentalCycle_nonneg (G : ResolutionGraph ι) : 0 ≤ G.fundamentalCycle :=
  G.fundamentalCycleOn_nonneg Finset.univ

@[simp] theorem supportCycle_fundamentalCycle (G : ResolutionGraph ι) :
    supportCycle G.fundamentalCycle = Finset.univ := G.supportCycle_fundamentalCycleOn Finset.univ

theorem one_le_fundamentalCycle (G : ResolutionGraph ι) (i : ι) : 1 ≤ G.fundamentalCycle i :=
  G.one_le_fundamentalCycleOn_of_mem (Finset.mem_univ i)

theorem fundamentalCycle_pos [Nonempty ι] (G : ResolutionGraph ι) : 0 < G.fundamentalCycle :=
  (G.fundamentalCycleOn_pos_iff Finset.univ).mpr Finset.univ_nonempty

theorem fundamentalCycle_isAntiNef (G : ResolutionGraph ι) : G.IsAntiNef G.fundamentalCycle :=
  (G.isAntiNefOn_univ_iff _).mp (G.fundamentalCycleOn_isAntiNefOn Finset.univ)

theorem fundamentalCycle_le_of_isConnected (G : ResolutionGraph ι) (hconn : G.IsConnected)
    {D : ι → ℤ} (hD : 0 < D) (hant : G.IsAntiNef D) : G.fundamentalCycle ≤ D :=
  G.fundamentalCycleOn_le_of_isConnectedSubset hconn.isConnectedSubset_univ hD
    (Finset.subset_univ _) ((isAntiNefOn_univ_iff G D).mpr hant)

private lemma cycleEuler_fundamentalCycleOn_le_aux (G : ResolutionGraph ι) {B : Finset ι}
    (hconn : G.IsConnectedSubset B) :
    ∀ (n : ℕ) (D : ι → ℤ), 0 < D → D ≤ G.fundamentalCycleOn B →
      (∑ i : ι, (G.fundamentalCycleOn B i - D i).toNat) = n →
      G.cycleEuler (G.fundamentalCycleOn B) ≤ G.cycleEuler D := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hD hDB hn
    by_cases hant : G.IsAntiNefOn B D
    · have hsupp := (supportCycle_mono hDB).trans (G.supportCycle_fundamentalCycleOn B).subset
      rw [le_antisymm hDB (G.fundamentalCycleOn_le_of_isConnectedSubset hconn hD hsupp hant)]
    · rw [isAntiNefOn_iff] at hant; push Not at hant; obtain ⟨i, hiB, hipos⟩ := hant
      set D' := D + basisCycle i
      have hD'pos : 0 < D' := lt_of_lt_of_le hD (le_add_of_nonneg_right (basisCycle_nonneg i))
      have hD'le : D' ≤ G.fundamentalCycleOn B := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hne : D j ≠ G.fundamentalCycleOn B j := fun heq ↦
            not_le_of_gt hipos ((G.inter_basisCycle_right_mono_of_eq hDB heq).trans
              (G.fundamentalCycleOn_isAntiNefOn B j hiB))
          simpa [D'] using Int.add_one_le_of_lt (lt_of_le_of_ne (hDB j) hne)
        · simp [D', hji, hDB j]
      have hsum' : (∑ k : ι, (G.fundamentalCycleOn B k - D' k).toNat) < n := by
        have hnat : ∀ k : ι, (G.fundamentalCycleOn B k - D' k).toNat ≤
            (G.fundamentalCycleOn B k - D k).toNat := fun k ↦ Int.toNat_le_toNat
          (sub_le_sub_left (le_add_of_nonneg_right (basisCycle_nonneg i) k) _)
        have hlt_i : (G.fundamentalCycleOn B i - D' i).toNat <
            (G.fundamentalCycleOn B i - D i).toNat := by
          have h1 : 0 ≤ G.fundamentalCycleOn B i - D' i := sub_nonneg.mpr (hD'le i)
          have h2 : D' i = D i + 1 := by simp [D']
          rw [← Int.ofNat_lt, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (by omega)]; omega
        rw [← hn]; exact Finset.sum_lt_sum (fun k _ ↦ hnat k) ⟨i, Finset.mem_univ i, hlt_i⟩
      have hstep : G.cycleEuler D' ≤ G.cycleEuler D := by
        rw [G.cycleEuler_add_basisCycle]; have : (0 : ℤ) ≤ (G.genus i : ℤ) := Int.natCast_nonneg _
        omega
      exact (ih _ hsum' D' hD'pos hD'le rfl).trans hstep

/-- **Laufer's computation monotonicity**: if `B` is connected and `0 < D ≤ G.fundamentalCycleOn B`,
then `G.cycleEuler (G.fundamentalCycleOn B) ≤ G.cycleEuler D`. -/
theorem cycleEuler_fundamentalCycleOn_le (G : ResolutionGraph ι) {B : Finset ι}
    (hconn : G.IsConnectedSubset B) {D : ι → ℤ} (hD : 0 < D) (hDB : D ≤ G.fundamentalCycleOn B) :
    G.cycleEuler (G.fundamentalCycleOn B) ≤ G.cycleEuler D :=
  G.cycleEuler_fundamentalCycleOn_le_aux hconn _ D hD hDB rfl

theorem cycleEuler_fundamentalCycle_le (G : ResolutionGraph ι) (hconn : G.IsConnected) {D : ι → ℤ}
    (hD : 0 < D) (hDZ : D ≤ G.fundamentalCycle) :
    G.cycleEuler G.fundamentalCycle ≤ G.cycleEuler D :=
  G.cycleEuler_fundamentalCycleOn_le hconn.isConnectedSubset_univ hD hDZ

theorem cycleEuler_fundamentalCycleOn_le_one (G : ResolutionGraph ι) {B : Finset ι}
    (hB : B.Nonempty) (hconn : G.IsConnectedSubset B) :
    G.cycleEuler (G.fundamentalCycleOn B) ≤ 1 := by
  obtain ⟨i, hi⟩ := hB
  have hle : basisCycle i ≤ G.fundamentalCycleOn B := fun j ↦ by
    by_cases hji : j = i; · subst hji; simpa using G.one_le_fundamentalCycleOn_of_mem hi
    · simp only [basisCycle_apply, hji, ↓reduceIte]; exact G.fundamentalCycleOn_nonneg B j
  have hce := G.cycleEuler_fundamentalCycleOn_le hconn (basisCycle_pos i) hle
  rw [G.cycleEuler_basisCycle] at hce
  have : (0 : ℤ) ≤ (G.genus i : ℤ) := Int.natCast_nonneg _; omega
end FundamentalCycle

section WagreichAndLaufer
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A resolution graph `G` is **elliptic** if `G.cycleEuler G.fundamentalCycle = 0`. -/
def IsElliptic (G : ResolutionGraph ι) : Prop := G.cycleEuler G.fundamentalCycle = 0

@[simp, grind =] theorem isElliptic_iff (G : ResolutionGraph ι) :
    G.IsElliptic ↔ G.cycleEuler G.fundamentalCycle = 0 := Iff.rfl

/-- A resolution graph `G` is **rational** if `1 ≤ G.cycleEuler D` for every `0 < D`. -/
def IsRational (G : ResolutionGraph ι) : Prop := ∀ D : ι → ℤ, 0 < D → 1 ≤ G.cycleEuler D

@[simp, grind =] theorem isRational_iff (G : ResolutionGraph ι) :
    G.IsRational ↔ ∀ D : ι → ℤ, 0 < D → 1 ≤ G.cycleEuler D := Iff.rfl

private lemma cycleEuler_ge_of_not_le_fundamentalCycle (G : ResolutionGraph ι)
    {F : ι → ℤ} (hF : 0 < F) (hFZ : ¬ F ≤ G.fundamentalCycle) :
    ∃ i₀ : ι, 0 < F ⊓ G.fundamentalCycle ∧ 0 < F - F ⊓ G.fundamentalCycle ∧
      G.fundamentalCycle i₀ < F i₀ ∧
      G.cycleEuler (F ⊓ G.fundamentalCycle) + G.cycleEuler (F - F ⊓ G.fundamentalCycle) ≤
        G.cycleEuler F := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, G.fundamentalCycle i < F i := by
    by_contra hcon; push Not at hcon; exact hFZ hcon
  set Z := G.fundamentalCycle; set M := F ⊓ Z; set U := F - M; set V := Z - M
  have hZi₀ : 0 < Z i₀ := lt_of_lt_of_le zero_lt_one (G.one_le_fundamentalCycle i₀)
  have hM_pos : 0 < M := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨fun i ↦ le_inf (hF.le i) (G.fundamentalCycle_nonneg i),
      ⟨i₀, mem_supportCycle.mpr (lt_min (lt_trans hZi₀ hi₀) hZi₀)⟩⟩
  have hU_nn : 0 ≤ U := fun i ↦ sub_nonneg.mpr (inf_le_left (a := F) (b := Z) i)
  have hU_pos : 0 < U := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨hU_nn, ⟨i₀, mem_supportCycle.mpr (by
      have hMi : M i₀ = Z i₀ := min_eq_right hi₀.le; simp only [U, Pi.sub_apply]; omega)⟩⟩
  have hV_nn : 0 ≤ V := fun i ↦ sub_nonneg.mpr (inf_le_right (a := F) (b := Z) i)
  have hZU := G.fundamentalCycle_isAntiNef.inter_nonpos_of_nonneg hU_nn
  have hUV := G.inter_nonneg_of_disjoint hU_nn hV_nn fun i ↦ by
    simp only [U, V, M, Pi.sub_apply, Pi.inf_apply]; omega
  have hsup_eq : F ⊔ Z = Z + U := funext fun i ↦ by
    simp only [M, U, Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.inf_apply]; omega
  have hsub := G.cycleEuler_inf_add_sup F Z; rw [hsup_eq, G.cycleEuler_add Z U] at hsub
  change G.cycleEuler M + (G.cycleEuler Z + G.cycleEuler U - G.inter Z U) =
      G.cycleEuler F + G.cycleEuler Z - G.inter U V at hsub
  exact ⟨i₀, hM_pos, hU_pos, hi₀, by linarith⟩

private lemma le_cycleEuler_of_le_fundamentalCycle_aux (G : ResolutionGraph ι)
    (hconn : G.IsConnected) {k : ℤ} (hk0 : 0 ≤ k) (hkZ : k ≤ G.cycleEuler G.fundamentalCycle) :
    ∀ (n : ℕ) (D : ι → ℤ), 0 < D → (∑ i : ι, (D i).toNat) = n → k ≤ G.cycleEuler D := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hD hn
    by_cases hDZ : D ≤ G.fundamentalCycle
    · exact hkZ.trans (G.cycleEuler_fundamentalCycle_le hconn hD hDZ)
    · obtain ⟨i₀, hM_pos, hU_pos, hi₀, hsplit_le⟩ :=
        G.cycleEuler_ge_of_not_le_fundamentalCycle hD hDZ
      set M := D ⊓ G.fundamentalCycle; set U := D - M
      have hU_lt : (∑ i : ι, (U i).toNat) < n := by
        have hsplit : ∀ i : ι, (D i).toNat = (M i).toNat + (U i).toNat := fun i ↦ by
          have h1 := Int.toNat_of_nonneg (hM_pos.le i); have h2 := Int.toNat_of_nonneg (hU_pos.le i)
          have h3 := Int.toNat_of_nonneg (hD.le i)
          have heq : M i + U i = D i := congrFun (add_sub_cancel M D) i; omega
        have hMi₀ : 0 < (M i₀).toNat := by
          have := G.one_le_fundamentalCycle i₀
          have hle1 : 1 ≤ M i₀ := le_min (by change G.fundamentalCycle i₀ < D i₀ at hi₀; omega) this
          omega
        rw [← hn]; simp_rw [hsplit, Finset.sum_add_distrib]
        have hsum_pos := lt_of_lt_of_le hMi₀ (Finset.single_le_sum
          (f := fun j : ι ↦ (M j).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
        omega
      linarith [hkZ.trans (G.cycleEuler_fundamentalCycle_le hconn hM_pos inf_le_right),
        ih _ hU_lt U hU_pos rfl]

/-- **Wagreich's ellipticity equivalence**: on a connected resolution graph `G`, `G.IsElliptic`
holds iff `0 ≤ G.cycleEuler D` for all `0 < D` and there exists `0 < F` with `G.cycleEuler F = 0`.
-/
theorem isElliptic_iff_wagreich (G : ResolutionGraph ι) (hconn : G.IsConnected) :
    G.IsElliptic ↔
      (∀ D : ι → ℤ, 0 < D → 0 ≤ G.cycleEuler D) ∧ (∃ F : ι → ℤ, 0 < F ∧ G.cycleEuler F = 0) := by
  let _ : Nonempty ι := hconn.nonempty
  refine ⟨fun hell ↦ ⟨fun D hD ↦ ?_, ⟨G.fundamentalCycle, G.fundamentalCycle_pos, hell⟩⟩,
    fun ⟨hall, F, hF, hFeq⟩ ↦ ?_⟩
  · exact G.le_cycleEuler_of_le_fundamentalCycle_aux hconn le_rfl (by rw [hell]) _ D hD rfl
  · have hZ_nn := hall _ G.fundamentalCycle_pos
    have hZ_le : G.cycleEuler G.fundamentalCycle ≤ G.cycleEuler F := by
      by_cases hFZ : F ≤ G.fundamentalCycle; · exact G.cycleEuler_fundamentalCycle_le hconn hF hFZ
      · obtain ⟨_, hM_pos, hU_pos, _, hsplit_le⟩ :=
          G.cycleEuler_ge_of_not_le_fundamentalCycle hF hFZ
        linarith [G.cycleEuler_fundamentalCycle_le hconn hM_pos inf_le_right, hall _ hU_pos]
    rw [isElliptic_iff]; linarith

/-- **Artin–Laufer rationality criterion**: on a connected resolution graph `G`, `G.IsRational`
holds iff `G.cycleEuler G.fundamentalCycle = 1`. -/
theorem isRational_iff_cycleEuler_fundamentalCycle_eq_one (G : ResolutionGraph ι)
    (hconn : G.IsConnected) : G.IsRational ↔ G.cycleEuler G.fundamentalCycle = 1 := by
  let _ : Nonempty ι := hconn.nonempty
  refine ⟨fun hrat ↦ ?_, fun h1 D hD ↦ ?_⟩
  · have hge := hrat _ G.fundamentalCycle_pos
    have hle := G.cycleEuler_fundamentalCycleOn_le_one Finset.univ_nonempty
      hconn.isConnectedSubset_univ
    rw [← G.fundamentalCycle_def] at hle; omega
  · exact G.le_cycleEuler_of_le_fundamentalCycle_aux hconn zero_le_one (by rw [h1]) _ D hD rfl

theorem IsElliptic.cycleEuler_nonneg {G : ResolutionGraph ι} (hell : G.IsElliptic)
    (hconn : G.IsConnected) {D : ι → ℤ} (hD : 0 < D) : 0 ≤ G.cycleEuler D :=
  ((G.isElliptic_iff_wagreich hconn).mp hell).1 D hD

/-- Existence of a minimally elliptic cycle on any connected elliptic resolution graph. -/
theorem exists_minimallyEllipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    ∃ E₀ : ι → ℤ, (0 < E₀ ∧ G.cycleEuler E₀ = 0) ∧
      ∀ D : ι → ℤ, 0 < D → D < E₀ → 0 < G.cycleEuler D := by
  classical
  let _ : Nonempty ι := hconn.nonempty
  let S : Set (ι → ℤ) := {D | 0 < D ∧ G.cycleEuler D = 0}
  have hne : ((fun D : ι → ℤ ↦ ∑ i : ι, (D i).toNat) '' S).Nonempty :=
    ⟨_, ⟨G.fundamentalCycle, ⟨G.fundamentalCycle_pos, hell⟩, rfl⟩⟩
  obtain ⟨E₀, hE₀S, hmin⟩ := Nat.find_spec hne; dsimp only at hmin
  refine ⟨E₀, hE₀S, fun D hD hDE ↦ lt_of_le_of_ne (hell.cycleEuler_nonneg hconn hD) fun h0 ↦ ?_⟩
  have hle : (∑ i : ι, (E₀ i).toNat) ≤ ∑ i : ι, (D i).toNat :=
    hmin ▸ Nat.find_min' hne ⟨D, ⟨hD, h0.symm⟩, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, D i < E₀ i := by
    by_contra hall; push Not at hall; exact hDE.not_ge hall
  have hlt_i : (D i₀).toNat < (E₀ i₀).toNat := by
    have h1 := Int.toNat_of_nonneg (hD.le i₀); have h2 := Int.toNat_of_nonneg (hE₀S.1.le i₀); omega
  have hlt := Finset.sum_lt_sum (fun i _ ↦ Int.toNat_le_toNat (hDE.le i))
    ⟨i₀, Finset.mem_univ i₀, hlt_i⟩; omega

/-- **Laufer's minimally elliptic cycle** `E_min` for a connected elliptic resolution graph `G`. -/
noncomputable def minimallyEllipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : ExceptionalCycle ι :=
  (G.exists_minimallyEllipticCycle hconn hell).choose

theorem minimallyEllipticCycle_pos (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : 0 < G.minimallyEllipticCycle hconn hell :=
  (G.exists_minimallyEllipticCycle hconn hell).choose_spec.1.1

theorem cycleEuler_minimallyEllipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) : G.cycleEuler (G.minimallyEllipticCycle hconn hell) = 0 :=
  (G.exists_minimallyEllipticCycle hconn hell).choose_spec.1.2

theorem pos_cycleEuler_of_lt_minimallyEllipticCycle (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {D : ι → ℤ} (hD : 0 < D)
    (hDE : D < G.minimallyEllipticCycle hconn hell) : 0 < G.cycleEuler D :=
  (G.exists_minimallyEllipticCycle hconn hell).choose_spec.2 D hD hDE

private lemma isConnectedSubset_walk_support (G : ResolutionGraph ι) :
    ∀ {a b : ι} (q : G.dualGraph.Walk a b), G.IsConnectedSubset q.support.toFinset := by
  intro a b q ⟨u, hu⟩ ⟨v, hv⟩
  have hreach : ∀ {x y : ι} (r : G.dualGraph.Walk x y) (z : ι) (hz : z ∈ r.support.toFinset),
      (G.dualGraph.induce (r.support.toFinset : Set ι)).Reachable
        ⟨x, List.mem_toFinset.mpr r.start_mem_support⟩ ⟨z, hz⟩ := by
    intro x y r; induction r with
    | nil =>
      intro z hz; have hzx : z ∈ SimpleGraph.Walk.nil.support := List.mem_toFinset.mp hz
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hzx
      subst hzx; exact SimpleGraph.Reachable.refl _
    | @cons x c y hadj r' ih =>
      intro z hz
      have hsub : r'.support.toFinset ⊆ (SimpleGraph.Walk.cons hadj r').support.toFinset :=
        fun t ht ↦ List.mem_toFinset.mpr
          (by simp [SimpleGraph.Walk.support_cons, List.mem_toFinset.mp ht])
      by_cases hzx : z = x; · subst hzx; exact SimpleGraph.Reachable.refl _
      · have hzr' : z ∈ r'.support.toFinset := by
          rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          exact List.mem_toFinset.mpr (hz.resolve_left hzx)
        have hlift := (ih z hzr').map (⟨fun t ↦ ⟨t.1, hsub t.2⟩, fun h ↦ h⟩ :
          G.dualGraph.induce (r'.support.toFinset : Set ι) →g
            G.dualGraph.induce ((SimpleGraph.Walk.cons hadj r').support.toFinset : Set ι))
        have hstep : (G.dualGraph.induce
            ((SimpleGraph.Walk.cons hadj r').support.toFinset : Set ι)).Adj
            ⟨x, List.mem_toFinset.mpr (SimpleGraph.Walk.cons hadj r').start_mem_support⟩
            ⟨c, hsub (List.mem_toFinset.mpr r'.start_mem_support)⟩ := hadj
        exact hstep.reachable.trans hlift
  exact (hreach q u hu).symm.trans (hreach q v hv)

private lemma not_disjoint_supportCycle_of_cycleEuler_eq_zero (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {A B : ι → ℤ} (hA : 0 < A) (hB : 0 < B)
    (hAe : G.cycleEuler A = 0) (hBe : G.cycleEuler B = 0) :
    ¬ Disjoint (supportCycle A) (supportCycle B) := by
  intro hdisj; let S₁ := supportCycle A; let S₂ := supportCycle B
  let L : Set ℕ := {n | ∃ u ∈ S₁, ∃ v ∈ S₂, ∃ w : G.dualGraph.Walk u v, w.length = n}
  have hL : L.Nonempty := by
    obtain ⟨u, hu⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp hA).2
    obtain ⟨v, hv⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp hB).2
    obtain ⟨w⟩ := hconn.preconnected u v; exact ⟨w.length, u, hu, v, hv, w, rfl⟩
  classical
  let n := Nat.find hL; obtain ⟨u₀, hu₀, v₀, hv₀, w, hwn⟩ := Nat.find_spec hL
  have hmin : ∀ {u' v' : ι}, u' ∈ S₁ → v' ∈ S₂ → ∀ w' : G.dualGraph.Walk u' v', n ≤ w'.length :=
    fun {u' v'} hu' hv' w' ↦ Nat.find_min' hL ⟨u', hu', v', hv', w', rfl⟩
  cases w with
  | nil => exact Finset.disjoint_left.mp hdisj hu₀ hv₀
  | @cons _ x₁ _ hadj₁ w₁ =>
    have hlen_rev : w₁.reverse.length + 1 = n := by
      simp only [SimpleGraph.Walk.length_reverse]; simpa [SimpleGraph.Walk.length_cons] using hwn
    cases hrev : w₁.reverse with
    | nil =>
      have hAB_pos : 1 ≤ G.inter A B := by
        refine G.inter_pos_of_adj_of_disjoint hA.le hB.le (fun k ↦ ?_) hadj₁
          (mem_supportCycle.mp hu₀) (mem_supportCycle.mp hv₀)
        by_contra hboth; push Not at hboth
        exact Finset.disjoint_left.mp hdisj
          (mem_supportCycle.mpr (lt_of_le_of_ne (hA.le k) (Ne.symm hboth.1)))
          (mem_supportCycle.mpr (lt_of_le_of_ne (hB.le k) (Ne.symm hboth.2)))
      linarith [G.cycleEuler_add A B,
        hell.cycleEuler_nonneg hconn (lt_of_lt_of_le hA (le_add_of_nonneg_right hB.le))]
    | @cons _ x₂ _ hadj₂ w₂ =>
      set Bmid := w₂.support.toFinset; set P := reducedCycle Bmid
      have hP_le := G.cycleEuler_reducedCycle_le_one
        ⟨x₂, List.mem_toFinset.mpr w₂.start_mem_support⟩ (G.isConnectedSubset_walk_support w₂)
      have hlen_w₂ : w₂.length + 2 = n := by
        rw [hrev, SimpleGraph.Walk.length_cons] at hlen_rev; omega
      have hdisj₁ : Disjoint S₁ Bmid := Finset.disjoint_left.mpr fun y hyS₁ hyB ↦ by
        have hy_supp := List.mem_toFinset.mp hyB
        have := w₂.length_takeUntil_le_length hy_supp
        have hlt : (SimpleGraph.Walk.cons hadj₂ (w₂.takeUntil y hy_supp)).reverse.length < n := by
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]; omega
        exact not_lt_of_ge (hmin hyS₁ hv₀ _) hlt
      have hdisj₂ : Disjoint Bmid S₂ := Finset.disjoint_left.mpr fun y hyB hyS₂ ↦ by
        have hy_supp := List.mem_toFinset.mp hyB
        have := w₂.length_dropUntil_le_length hy_supp
        have hlt : (SimpleGraph.Walk.cons hadj₁ (w₂.dropUntil y hy_supp).reverse).length < n := by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]; omega
        exact not_lt_of_ge (hmin hu₀ hyS₂ _) hlt
      have hAP : 1 ≤ G.inter A P := by
        refine G.inter_pos_of_adj_of_disjoint hA.le (reducedCycle_nonneg Bmid) (fun k ↦ ?_)
          hadj₁ (mem_supportCycle.mp hu₀) (by simp [P, Bmid, w₂.end_mem_support])
        by_cases hk : k ∈ S₁; · right; simp [P, Finset.disjoint_left.mp hdisj₁ hk]
        · left; exact le_antisymm (not_lt.mp (by simpa [S₁] using hk)) (hA.le k)
      have hPB : 1 ≤ G.inter P B := by
        refine G.inter_pos_of_adj_of_disjoint (reducedCycle_nonneg Bmid) hB.le (fun k ↦ ?_)
          hadj₂.symm (by simp [P, Bmid, w₂.start_mem_support]) (mem_supportCycle.mp hv₀)
        by_cases hk : k ∈ S₂; · left; simp [P, Finset.disjoint_right.mp hdisj₂ hk]
        · right; exact le_antisymm (not_lt.mp (by simpa [S₂] using hk)) (hB.le k)
      have hAB := G.inter_nonneg_of_nonneg_of_disjoint_support hA.le hB.le hdisj
      have hnn := hell.cycleEuler_nonneg hconn (lt_of_lt_of_le
        (lt_of_lt_of_le hA (le_add_of_nonneg_right (reducedCycle_nonneg Bmid)))
        (le_add_of_nonneg_right hB.le))
      have hce1 := G.cycleEuler_add (A + P) B; rw [G.inter_add_left] at hce1
      linarith [G.cycleEuler_add A P]

/-- **Minimality of `E_min`**: on a connected elliptic resolution graph `G`, every cycle `D > 0`
with `G.cycleEuler D = 0` satisfies `G.minimallyEllipticCycle hconn hell ≤ D`. -/
theorem minimallyEllipticCycle_le_of_cycleEuler_eq_zero (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {D : ι → ℤ} (hD : 0 < D)
    (hDe : G.cycleEuler D = 0) : G.minimallyEllipticCycle hconn hell ≤ D := by
  set Emin := G.minimallyEllipticCycle hconn hell
  have hEmin_pos := G.minimallyEllipticCycle_pos hconn hell
  have hEmin_e := G.cycleEuler_minimallyEllipticCycle hconn hell
  obtain ⟨i₀, hiE, hiD⟩ := Finset.not_disjoint_iff.mp
    (G.not_disjoint_supportCycle_of_cycleEuler_eq_zero hconn hell hEmin_pos hD hEmin_e hDe)
  rw [mem_supportCycle] at hiE hiD; change 0 < Emin i₀ at hiE
  set M := Emin ⊓ D
  have hM_pos : 0 < M := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨fun i ↦ le_inf (hEmin_pos.le i) (hD.le i), ⟨i₀, mem_supportCycle.mpr (lt_min hiE hiD)⟩⟩
  have hM_ce_0 : G.cycleEuler M = 0 := by
    linarith [hell.cycleEuler_nonneg hconn hM_pos,
      hell.cycleEuler_nonneg hconn (lt_of_lt_of_le hEmin_pos (le_sup_left : Emin ≤ Emin ⊔ D)),
      G.cycleEuler_inf_add_sup_le Emin D]
  have hMeq : M = Emin := by
    by_contra hne; linarith [G.pos_cycleEuler_of_lt_minimallyEllipticCycle hconn hell hM_pos
      (lt_of_le_of_ne inf_le_left hne)]
  exact hMeq ▸ inf_le_right

/-- **Existence and uniqueness of Laufer's minimally elliptic cycle**. -/
theorem existsUnique_minimallyEllipticCycle (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) :
    ∃! E₀ : ι → ℤ, 0 < E₀ ∧ G.cycleEuler E₀ = 0 ∧
      ∀ D : ι → ℤ, 0 < D → D < E₀ → 0 < G.cycleEuler D := by
  refine ⟨G.minimallyEllipticCycle hconn hell,
    ⟨G.minimallyEllipticCycle_pos hconn hell, G.cycleEuler_minimallyEllipticCycle hconn hell,
      fun _ ↦ G.pos_cycleEuler_of_lt_minimallyEllipticCycle hconn hell⟩, ?_⟩
  rintro E' ⟨hE'_pos, hE'_e, hE'_min⟩
  have h1 := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hE'_pos hE'_e
  refine le_antisymm ?_ h1; by_contra hne
  have hpos := hE'_min _ (G.minimallyEllipticCycle_pos hconn hell)
    (lt_of_le_of_ne h1 fun heq ↦ hne (le_of_eq heq.symm))
  rw [G.cycleEuler_minimallyEllipticCycle hconn hell] at hpos; exact lt_irrefl 0 hpos

theorem minimallyEllipticCycle_eq_iff (G : ResolutionGraph ι) (hconn : G.IsConnected)
    (hell : G.IsElliptic) (E₀ : ι → ℤ) :
    G.minimallyEllipticCycle hconn hell = E₀ ↔
      0 < E₀ ∧ G.cycleEuler E₀ = 0 ∧ ∀ D : ι → ℤ, 0 < D → D < E₀ → 0 < G.cycleEuler D :=
  ⟨by rintro rfl; exact ⟨G.minimallyEllipticCycle_pos hconn hell,
      G.cycleEuler_minimallyEllipticCycle hconn hell,
      fun _ ↦ G.pos_cycleEuler_of_lt_minimallyEllipticCycle hconn hell⟩,
    fun h ↦ (G.existsUnique_minimallyEllipticCycle hconn hell).unique
      ⟨G.minimallyEllipticCycle_pos hconn hell, G.cycleEuler_minimallyEllipticCycle hconn hell,
        fun _ ↦ G.pos_cycleEuler_of_lt_minimallyEllipticCycle hconn hell⟩ h⟩

/-- **Connectedness of vanishing-Euler cycles**: on a connected elliptic resolution graph `G`,
every cycle `D > 0` with `G.cycleEuler D = 0` has connected support. -/
theorem isConnectedSubset_supportCycle_of_cycleEuler_eq_zero (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {D : ι → ℤ} (hD : 0 < D)
    (hDe : G.cycleEuler D = 0) : G.IsConnectedSubset (supportCycle D) := by
  classical
  by_contra hnot; let B := supportCycle D
  rw [isConnectedSubset_iff, SimpleGraph.Preconnected] at hnot; push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  let B₁ : Finset ι := B.filter (fun x ↦
    ∃ hx : x ∈ B, (G.dualGraph.induce (B : Set ι)).Reachable u ⟨x, hx⟩)
  let B₂ : Finset ι := B \ B₁
  have hB₁_ne : B₁.Nonempty := ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, SimpleGraph.Reachable.refl u⟩⟩
  have hB₂_ne : B₂.Nonempty := ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, fun hv₁ ↦ by
    obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hv₁; exact huv hreach⟩⟩
  have hdisjB : Disjoint B₁ B₂ := disjoint_sdiff_self_right
  have hunion : B₁ ∪ B₂ = B := Finset.union_sdiff_of_subset (Finset.filter_subset _ B)
  have hno_adj : ∀ x ∈ B₁, ∀ y ∈ B₂, G.interMatrix x y = 0 := fun x hx y hy ↦ by
    have hxB := (Finset.mem_filter.mp hx).1; have hyB := (Finset.mem_sdiff.mp hy).1
    have hxy : x ≠ y := fun heq ↦ (Finset.mem_sdiff.mp hy).2 (heq ▸ hx)
    have hnot_adj : ¬ G.dualGraph.Adj x y := fun hadj ↦ by
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hx
      have hstep : (G.dualGraph.induce (B : Set ι)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := hadj
      exact (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨hyB, hyB, hreach.trans hstep.reachable⟩)
    rw [dualGraph_adj] at hnot_adj; push Not at hnot_adj
    exact le_antisymm (hnot_adj hxy) (G.interMatrix_offDiag_nonneg x y hxy)
  let D₁ : ι → ℤ := fun i ↦ if i ∈ B₁ then D i else 0
  let D₂ : ι → ℤ := fun i ↦ if i ∈ B₂ then D i else 0
  have hD_split : D = D₁ + D₂ := funext fun i ↦ by
    dsimp [D₁, D₂]; by_cases hi₁ : i ∈ B₁; · simp [hi₁, Finset.disjoint_left.mp hdisjB hi₁]
    · by_cases hi₂ : i ∈ B₂; · simp [hi₁, hi₂]
      · have hiB : i ∉ B := by rw [← hunion, Finset.mem_union]; tauto
        simp [hi₁, hi₂, le_antisymm (not_lt.mp (by simpa [B] using hiB)) (hD.le i)]
  have hD₁_pos : 0 < D₁ := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨fun i ↦ by dsimp [D₁]; split_ifs <;> [exact hD.le i; exact le_rfl],
      ⟨hB₁_ne.choose, mem_supportCycle.mpr (by
        have hm := hB₁_ne.choose_spec; simpa [D₁, hm, B] using (Finset.mem_filter.mp hm).1)⟩⟩
  have hD₂_pos : 0 < D₂ := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨fun i ↦ by dsimp [D₂]; split_ifs <;> [exact hD.le i; exact le_rfl],
      ⟨hB₂_ne.choose, mem_supportCycle.mpr (by
        have hm := hB₂_ne.choose_spec; simpa [D₂, hm, B] using (Finset.mem_sdiff.mp hm).1)⟩⟩
  have hD₁D₂_inter : G.inter D₁ D₂ = 0 := by
    rw [inter_def]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp [D₁, D₂]; split_ifs with hi hj; · rw [hno_adj i hi j hj]; ring
    · ring
    · ring
    · ring
  have hce := G.cycleEuler_add D₁ D₂; rw [← hD_split, hDe, hD₁D₂_inter, sub_zero] at hce
  have hnn₁ := hell.cycleEuler_nonneg hconn hD₁_pos
  have hnn₂ := hell.cycleEuler_nonneg hconn hD₂_pos
  have hE₁ := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hD₁_pos (by linarith)
  have hE₂ := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hD₂_pos (by linarith)
  obtain ⟨i₀, hi₀⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp
    (G.minimallyEllipticCycle_pos hconn hell)).2
  rw [mem_supportCycle] at hi₀
  have hi₀₁ : i₀ ∈ B₁ := by
    have := lt_of_lt_of_le hi₀ (hE₁ i₀); by_contra hnot₁; simp [D₁, hnot₁] at this
  have hi₀₂ : i₀ ∈ B₂ := by
    have := lt_of_lt_of_le hi₀ (hE₂ i₀); by_contra hnot₂; simp [D₂, hnot₂] at this
  exact Finset.disjoint_left.mp hdisjB hi₀₁ hi₀₂

/-- **Rationality of disjoint connected subgraphs**: on a connected elliptic resolution graph `G`,
every nonempty connected `B` disjoint from `supp(E_min)` has `χ(Z_B) = 1`. -/
theorem cycleEuler_fundamentalCycleOn_eq_one_of_disjoint (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {B : Finset ι} (hB : B.Nonempty)
    (hBconn : G.IsConnectedSubset B)
    (hdisj : Disjoint B (supportCycle (G.minimallyEllipticCycle hconn hell))) :
    G.cycleEuler (G.fundamentalCycleOn B) = 1 := by
  have hZB_pos := (G.fundamentalCycleOn_pos_iff B).mpr hB
  have hnn := hell.cycleEuler_nonneg hconn hZB_pos
  have hle := G.cycleEuler_fundamentalCycleOn_le_one hB hBconn
  have hne0 : G.cycleEuler (G.fundamentalCycleOn B) ≠ 0 := fun h0 ↦ by
    have hEmin := G.minimallyEllipticCycle_le_of_cycleEuler_eq_zero hconn hell hZB_pos h0
    obtain ⟨i₀, hi₀⟩ := (pos_iff_nonneg_and_supportCycle_nonempty.mp
      (G.minimallyEllipticCycle_pos hconn hell)).2
    have hi₀B := (G.supportCycle_fundamentalCycleOn B) ▸ supportCycle_mono hEmin hi₀
    exact Finset.disjoint_left.mp hdisj hi₀B hi₀
  omega

/-- **Connected reduced-cycle intersection bound**: on a connected elliptic resolution graph `G`,
every nonempty connected `B` disjoint from `supp(E_min)` satisfies `E_min · R_B ≤ 1`. -/
theorem inter_minimallyEllipticCycle_reducedCycle_le_one (G : ResolutionGraph ι)
    (hconn : G.IsConnected) (hell : G.IsElliptic) {B : Finset ι} (hB : B.Nonempty)
    (hBconn : G.IsConnectedSubset B)
    (hdisj : Disjoint B (supportCycle (G.minimallyEllipticCycle hconn hell))) :
    G.inter (G.minimallyEllipticCycle hconn hell) (reducedCycle B) ≤ 1 := by
  set E := G.minimallyEllipticCycle hconn hell
  have hEpos := G.minimallyEllipticCycle_pos hconn hell
  have hRB_le_one := G.cycleEuler_reducedCycle_le_one hB hBconn
  obtain ⟨b, hb⟩ := hB
  have hbE : E b = 0 := le_antisymm (not_lt.mp fun hpos ↦
    Finset.disjoint_left.mp hdisj hb (mem_supportCycle.mpr hpos)) (hEpos.le b)
  have hsum_pos : 0 < E + reducedCycle B := pos_iff_nonneg_and_supportCycle_nonempty.mpr
    ⟨add_nonneg hEpos.le (reducedCycle_nonneg B), ⟨b, by simp [hbE, hb]⟩⟩
  have hnn := hell.cycleEuler_nonneg hconn hsum_pos
  have hadd := G.cycleEuler_add E (reducedCycle B)
  rw [G.cycleEuler_minimallyEllipticCycle hconn hell] at hadd; omega
end WagreichAndLaufer

section Witnesses
/-- The $A_2$ rational resolution graph on `Fin 2`. -/
def a2ResolutionGraph : ResolutionGraph (Fin 2) where
  interMatrix := Matrix.of fun i j ↦ if i = j then (-2 : ℤ) else 1
  genus _ := 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by simp [eq_comm]
  interMatrix_diag_neg _ := by simp
  interMatrix_offDiag_nonneg i j hij := by simp [hij]
  neg_interMatrix_posDef := by
    have hmat : -(Matrix.of (fun i j : Fin 2 ↦ if i = j then (-2 : ℤ) else 1)).map
        (Int.cast : ℤ → ℚ) = Matrix.cartanA2Rat := by ext i j; fin_cases i <;> fin_cases j <;> simp
    exact hmat ▸ Matrix.isStieltjes_cartanA2Rat.posDef

@[simp] theorem a2ResolutionGraph_interMatrix (i j : Fin 2) :
    a2ResolutionGraph.interMatrix i j = if i = j then -2 else 1 := rfl

@[simp] theorem a2ResolutionGraph_genus (i : Fin 2) : a2ResolutionGraph.genus i = 0 := rfl

theorem isConnected_a2ResolutionGraph : a2ResolutionGraph.IsConnected := ⟨fun u v ↦ by
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable ⟨by decide, by simp⟩
  · exact SimpleGraph.Adj.reachable ⟨by decide, by simp⟩
  · exact SimpleGraph.Reachable.refl 1⟩

theorem isMinimal_a2ResolutionGraph : a2ResolutionGraph.IsMinimal := fun _ _ ↦ by simp

theorem fundamentalCycle_a2ResolutionGraph : a2ResolutionGraph.fundamentalCycle = ![1, 1] := by
  refine le_antisymm ?_ fun i ↦ by
    fin_cases i <;> simpa using a2ResolutionGraph.one_le_fundamentalCycle _
  refine a2ResolutionGraph.fundamentalCycle_le_of_isConnected isConnected_a2ResolutionGraph
    (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> simp) (by decide)) fun i ↦ ?_
  fin_cases i <;> simp [ResolutionGraph.inter_basisCycle_right, Fin.sum_univ_two]

theorem isRational_a2ResolutionGraph : a2ResolutionGraph.IsRational := by
  rw [a2ResolutionGraph.isRational_iff_cycleEuler_fundamentalCycle_eq_one
    isConnected_a2ResolutionGraph, fundamentalCycle_a2ResolutionGraph]
  have h := a2ResolutionGraph.two_mul_cycleEuler ![1, 1]
  simp only [ResolutionGraph.inter_def, ResolutionGraph.canonicalInter_def, Fin.sum_univ_two,
    a2ResolutionGraph_interMatrix, a2ResolutionGraph_genus] at h; norm_num at h; omega

theorem not_isElliptic_a2ResolutionGraph : ¬ a2ResolutionGraph.IsElliptic := fun hell ↦ by
  have h1 := (a2ResolutionGraph.isRational_iff_cycleEuler_fundamentalCycle_eq_one
    isConnected_a2ResolutionGraph).mp isRational_a2ResolutionGraph
  rw [ResolutionGraph.isElliptic_iff] at hell; omega

theorem hasIntegralCanonicalCycle_a2ResolutionGraph :
    a2ResolutionGraph.HasIntegralCanonicalCycle := ⟨0, fun i ↦ by fin_cases i <;> simp⟩

/-- Minimal elliptic resolution graph on `Fin 3` (`E_0` of genus `1` with `E_0^2 = -3`,
`E_1, E_2` `(-2)`-curves of genus `0` attached to `E_0`). -/
def ellipticFin3ResolutionGraph : ResolutionGraph (Fin 3) where
  interMatrix := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2
  genus i := if i = 0 then 1 else 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  interMatrix_diag_neg i := by fin_cases i <;> decide
  interMatrix_offDiag_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => (-3 : ℤ) | 0, 1 => 1 | 0, 2 => 1
        | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
        | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2).map (Int.cast : ℤ → ℚ)) *ᵥ x =
        x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]; ring
    rw [hexp]; have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
        sq_nonneg (x 1), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1),
        sq_nonneg (x 0 - x 2), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 0 - x 1),
        sq_nonneg (x 0 - x 2), sq_nonneg (x 1)]

@[simp] theorem ellipticFin3ResolutionGraph_interMatrix (i j : Fin 3) :
    ellipticFin3ResolutionGraph.interMatrix i j = match i, j with
      | 0, 0 => -3 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -2 := rfl

@[simp] theorem ellipticFin3ResolutionGraph_genus (i : Fin 3) :
    ellipticFin3ResolutionGraph.genus i = if i = 0 then 1 else 0 := rfl

theorem isConnected_ellipticFin3ResolutionGraph : ellipticFin3ResolutionGraph.IsConnected := by
  have h0 : ∀ x : Fin 3, ellipticFin3ResolutionGraph.dualGraph.Reachable 0 x := fun x ↦ by
    fin_cases x; exacts [SimpleGraph.Reachable.refl 0,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩,
      SimpleGraph.Adj.reachable ⟨by decide, by decide⟩]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

theorem isMinimal_ellipticFin3ResolutionGraph : ellipticFin3ResolutionGraph.IsMinimal := by
  intro i hi; fin_cases i <;> simp_all

theorem fundamentalCycle_ellipticFin3ResolutionGraph :
    ellipticFin3ResolutionGraph.fundamentalCycle = ![1, 1, 1] := by
  refine le_antisymm ?_ fun i ↦ by
    fin_cases i <;> simpa using ellipticFin3ResolutionGraph.one_le_fundamentalCycle _
  refine ellipticFin3ResolutionGraph.fundamentalCycle_le_of_isConnected
    isConnected_ellipticFin3ResolutionGraph
    (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> simp) (by decide)) fun i ↦ ?_
  fin_cases i <;> simp [ResolutionGraph.inter_basisCycle_right, Fin.sum_univ_three]

theorem isElliptic_ellipticFin3ResolutionGraph : ellipticFin3ResolutionGraph.IsElliptic := by
  rw [ResolutionGraph.isElliptic_iff, fundamentalCycle_ellipticFin3ResolutionGraph]
  have h := ellipticFin3ResolutionGraph.two_mul_cycleEuler ![1, 1, 1]
  simp only [ResolutionGraph.inter_def, ResolutionGraph.canonicalInter_def, Fin.sum_univ_three,
    ellipticFin3ResolutionGraph_interMatrix, ellipticFin3ResolutionGraph_genus] at h
  norm_num at h; omega

theorem not_isRational_ellipticFin3ResolutionGraph : ¬ ellipticFin3ResolutionGraph.IsRational :=
  fun hrat ↦ by
    have h1 := (ellipticFin3ResolutionGraph.isRational_iff_cycleEuler_fundamentalCycle_eq_one
      isConnected_ellipticFin3ResolutionGraph).mp hrat
    have h0 := isElliptic_ellipticFin3ResolutionGraph; rw [ResolutionGraph.isElliptic_iff] at h0
    omega

theorem minimallyEllipticCycle_ellipticFin3ResolutionGraph :
    ellipticFin3ResolutionGraph.minimallyEllipticCycle
      isConnected_ellipticFin3ResolutionGraph isElliptic_ellipticFin3ResolutionGraph =
      ![1, 0, 0] := by
  set E := ellipticFin3ResolutionGraph.minimallyEllipticCycle
    isConnected_ellipticFin3ResolutionGraph isElliptic_ellipticFin3ResolutionGraph
  have heq : (![1, 0, 0] : Fin 3 → ℤ) = basisCycle 0 := by ext i; fin_cases i <;> simp
  have hle := ellipticFin3ResolutionGraph.minimallyEllipticCycle_le_of_cycleEuler_eq_zero
    isConnected_ellipticFin3ResolutionGraph isElliptic_ellipticFin3ResolutionGraph
    (heq ▸ basisCycle_pos (0 : Fin 3))
    (by rw [heq, ellipticFin3ResolutionGraph.cycleEuler_basisCycle]; simp)
  have hEpos := ellipticFin3ResolutionGraph.minimallyEllipticCycle_pos
    isConnected_ellipticFin3ResolutionGraph isElliptic_ellipticFin3ResolutionGraph
  have h01 : E 1 = 0 := le_antisymm (by simpa using hle 1) (hEpos.le 1)
  have h02 : E 2 = 0 := le_antisymm (by simpa using hle 2) (hEpos.le 2)
  have h00 : E 0 = 1 := by
    have ha : 0 ≤ E 0 := hEpos.le 0; have hb : E 0 ≤ 1 := by simpa using hle 0
    have hne0 : E 0 ≠ 0 := fun hz ↦ hEpos.ne' (funext fun j ↦ by
      fin_cases j <;> [exact hz; exact h01; exact h02])
    omega
  exact funext fun i ↦ by fin_cases i <;> [exact h00; exact h01; exact h02]

theorem minimallyEllipticCycle_lt_fundamentalCycle_ellipticFin3 :
    ellipticFin3ResolutionGraph.minimallyEllipticCycle
      isConnected_ellipticFin3ResolutionGraph isElliptic_ellipticFin3ResolutionGraph <
      ellipticFin3ResolutionGraph.fundamentalCycle := by
  rw [minimallyEllipticCycle_ellipticFin3ResolutionGraph,
    fundamentalCycle_ellipticFin3ResolutionGraph]
  exact lt_of_le_of_ne (fun i ↦ by fin_cases i <;> decide) (by decide)

theorem not_hasIntegralCanonicalCycle_ellipticFin3ResolutionGraph :
    ¬ ellipticFin3ResolutionGraph.HasIntegralCanonicalCycle := by
  rintro ⟨K, hK⟩; have h0 := hK 0; have h1 := hK 1; have h2 := hK 2
  simp only [ResolutionGraph.inter_basisCycle_right, ResolutionGraph.canonicalInter_basisCycle,
    Fin.sum_univ_three, Fin.isValue, ellipticFin3ResolutionGraph_interMatrix,
    ellipticFin3ResolutionGraph_genus] at h0 h1 h2; norm_num at h0 h1 h2; omega

/-- A disconnected, non-minimal resolution graph on `Fin 2`. -/
def disconnectedFin2ResolutionGraph : ResolutionGraph (Fin 2) where
  interMatrix := Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => -2 | _, _ => 0
  genus _ := 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  interMatrix_diag_neg i := by fin_cases i <;> decide
  interMatrix_offDiag_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (-1 : ℤ) | 1, 1 => -2 | _, _ => 0).map (Int.cast : ℤ → ℚ)) *ᵥ x =
        x 0 ^ 2 + 2 * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]; ring
    rw [hexp]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

theorem not_isConnected_and_not_isMinimal_disconnectedFin2ResolutionGraph :
    ¬ disconnectedFin2ResolutionGraph.IsConnected ∧
      ¬ disconnectedFin2ResolutionGraph.IsMinimal := by
  refine ⟨fun hconn ↦ ?_, fun hmin ↦ ?_⟩
  · obtain ⟨w⟩ := hconn.preconnected 0 1
    cases w with
    | @cons _ c _ hadj _ => fin_cases c <;> simp [disconnectedFin2ResolutionGraph] at hadj
  · have h := hmin 0 rfl; simp [disconnectedFin2ResolutionGraph] at h

/-- Non-vacuity and non-tautology `[Nontrivial]` witnesses for `IsConnected`, `IsMinimal`,
`IsRational`, `IsElliptic`, and `HasIntegralCanonicalCycle`. -/
theorem exists_resolutionGraph_nonvacuity_witnesses :
    (a2ResolutionGraph.IsConnected ∧ ¬ disconnectedFin2ResolutionGraph.IsConnected) ∧
      (a2ResolutionGraph.IsMinimal ∧ ¬ disconnectedFin2ResolutionGraph.IsMinimal) ∧
      (a2ResolutionGraph.IsRational ∧ ¬ ellipticFin3ResolutionGraph.IsRational) ∧
      (ellipticFin3ResolutionGraph.IsElliptic ∧ ¬ a2ResolutionGraph.IsElliptic) ∧
      (a2ResolutionGraph.HasIntegralCanonicalCycle ∧
        ¬ ellipticFin3ResolutionGraph.HasIntegralCanonicalCycle) :=
  ⟨⟨isConnected_a2ResolutionGraph,
      not_isConnected_and_not_isMinimal_disconnectedFin2ResolutionGraph.1⟩,
    ⟨isMinimal_a2ResolutionGraph,
      not_isConnected_and_not_isMinimal_disconnectedFin2ResolutionGraph.2⟩,
    ⟨isRational_a2ResolutionGraph, not_isRational_ellipticFin3ResolutionGraph⟩,
    ⟨isElliptic_ellipticFin3ResolutionGraph, not_isElliptic_a2ResolutionGraph⟩,
    ⟨hasIntegralCanonicalCycle_a2ResolutionGraph,
      not_hasIntegralCanonicalCycle_ellipticFin3ResolutionGraph⟩⟩
end Witnesses

end ResolutionGraph

end AlgebraicGeometry
