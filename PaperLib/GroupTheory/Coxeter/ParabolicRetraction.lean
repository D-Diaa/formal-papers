module

public import PaperLib.GroupTheory.TriangleGroup.Coxeter
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Even-Edge Parabolic Retractions and Degree-Twelve Triangle Quotients

This module develops two algebraic ingredients for constructing finite-index covers and symmetries
of Coxeter groups from standard parabolic subgroups:

1. **Even-edge parabolic retractions** (`CoxeterSystem`): for an arbitrary Coxeter system
   `cs : CoxeterSystem M W` on index type `B` and `J : Set B` such that `M i j` is even whenever
   `i ∈ J` and `j ∉ J` (including `M i j = 0`, representing `∞`, and `M i j = 2`, representing
   orthogonality), `cs.lift` gives a group retraction `cs.parabolicRetraction J hEven : W →*
   cs.parabolic J` fixing `cs.parabolic J` and killing `cs.parabolic Jᶜ`. Subgroup pullbacks
   preserve index and normality, induce `W ⧸ H.comap r ≃* cs.parabolic J ⧸ H`, and when `Jᶜ` is
   nonempty, `H.comap r ⊓ cs.evenLengthSubgroup` has index `2` in `H.comap r`, `2 * H.index` in
   `W`, and `H.index` in `cs.evenLengthSubgroup`.
2. **Degree-twelve dihedral quotients of `(2, 3, 6n)` triangle reflection groups**
   (`TauCeti.TriangleGroup`): for `n : ℕ` (`n ≥ 1` gives order `6n`), `W(2, 3, 6n)` surjects onto
   `W(2, 3, 6)` (`triangleModSixHom`) and onto `DihedralGroup 6` (`triangleToDihedralSix`). The
   kernel `triangleDegTwelveSubgroup n` is normal of index `12`, lies in `evenLengthSubgroup` with
   relative index `6` and quotient `Multiplicative (ZMod 6)`, and carries an order-`3` quotient
   symmetry `triangleDegTwelveOrderThreeSym n`. Pulling it back along an even-edge parabolic
   retraction with `Jᶜ` nonempty yields `Γ ◁ W` of index `12` whose orientation subgroup
   `Γ ⊓ cs.evenLengthSubgroup` has index `24` in `W` and `12` in `cs.evenLengthSubgroup`.

## Main declarations

* `CoxeterSystem.parabolicRetraction`, `CoxeterSystem.parabolicRetraction_simple_of_mem`,
  `CoxeterSystem.parabolicRetraction_simple_of_notMem`,
  `CoxeterSystem.parabolicRetraction_comp_subtype`, `CoxeterSystem.parabolicRetraction_surjective`,
  `CoxeterSystem.parabolicRetraction_apply_of_mem`,
  `CoxeterSystem.parabolic_compl_le_ker_parabolicRetraction`: even-edge parabolic retraction API.
* `CoxeterSystem.index_comap_parabolicRetraction`,
  `CoxeterSystem.quotientComapParabolicRetractionEquiv`,
  `CoxeterSystem.relIndex_evenLengthSubgroup_comap_parabolicRetraction`,
  `CoxeterSystem.index_comap_parabolicRetraction_inf_evenLengthSubgroup`,
  `CoxeterSystem.relIndex_comap_parabolicRetraction_evenLengthSubgroup`: pullback index, quotient,
  and orientation-subgroup index formulas.
* `TauCeti.TriangleGroup.triangleSixMulMatrix`, `TauCeti.TriangleGroup.triangleModSixHom`,
  `TauCeti.TriangleGroup.triangleModSixHom_surjective`,
  `TauCeti.TriangleGroup.triangleToDihedralSix`,
  `TauCeti.TriangleGroup.triangleToDihedralSix_surjective`,
  `TauCeti.TriangleGroup.triangleDegTwelveSubgroup`,
  `TauCeti.TriangleGroup.index_triangleDegTwelveSubgroup`,
  `TauCeti.TriangleGroup.triangleDegTwelveSubgroup_le_evenLengthSubgroup`,
  `TauCeti.TriangleGroup.relIndex_triangleDegTwelveSubgroup_evenLengthSubgroup`,
  `TauCeti.TriangleGroup.evenLengthQuotientTriangleDegTwelveEquiv`,
  `TauCeti.TriangleGroup.triangleDegTwelveOrderThreeSym`,
  `TauCeti.TriangleGroup.orderOf_triangleDegTwelveOrderThreeSym`: degree-`12` dihedral quotient of
  `W(2, 3, 6n)`, index-`6` rotation quotient `Multiplicative (ZMod 6)`, and order-`3` symmetry.
* `CoxeterSystem.index_comap_parabolicRetraction_triangleDegTwelve_inf_evenLengthSubgroup`,
  `CoxeterSystem.trianglePrismCoxeterMatrix`,
  `CoxeterSystem.exists_parabolicRetraction_and_obstruction_witness`: degree-`24` orientation
  cover pullback and positive/negative witnesses.
-/

public section

namespace CoxeterSystem

/-! ### Even-Edge Parabolic Retraction for Arbitrary Coxeter Systems -/

section ParabolicRetraction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def parabolicRetractionGen (J : Set B) (i : B) : cs.parabolic J := by
  classical
  exact if hi : i ∈ J then ⟨cs.simple i, cs.simple_mem_parabolic hi⟩ else 1

private theorem parabolicRetractionGen_of_mem {J : Set B} {i : B} (hi : i ∈ J) :
    cs.parabolicRetractionGen J i = ⟨cs.simple i, cs.simple_mem_parabolic hi⟩ := by
  classical
  simp [parabolicRetractionGen, hi]

private theorem parabolicRetractionGen_of_notMem {J : Set B} {i : B} (hi : i ∉ J) :
    cs.parabolicRetractionGen J i = 1 := by
  classical
  simp [parabolicRetractionGen, hi]

private theorem isLiftable_parabolicRetractionGen {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) :
    M.IsLiftable (cs.parabolicRetractionGen J) := by
  intro i j
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · rw [cs.parabolicRetractionGen_of_mem hi, cs.parabolicRetractionGen_of_mem hj]
      ext
      simp [cs.simple_mul_simple_pow]
    · rw [cs.parabolicRetractionGen_of_mem hi, cs.parabolicRetractionGen_of_notMem hj, mul_one]
      obtain ⟨k, hk⟩ := hEven i hi j hj
      ext
      rw [hk, ← two_mul, pow_mul]
      simp
  · by_cases hj : j ∈ J
    · rw [cs.parabolicRetractionGen_of_notMem hi, cs.parabolicRetractionGen_of_mem hj, one_mul]
      obtain ⟨k, hk⟩ := M.symmetric j i ▸ hEven j hj i hi
      ext
      rw [hk, ← two_mul, pow_mul]
      simp
    · rw [cs.parabolicRetractionGen_of_notMem hi, cs.parabolicRetractionGen_of_notMem hj,
        one_mul, one_pow]

/-- The canonical parabolic retraction homomorphism `W →* cs.parabolic J` associated to a subset
`J : Set B` whose crossing Coxeter-matrix entries `M i j` (`i ∈ J`, `j ∉ J`) are all even.
It fixes every simple reflection `cs.simple i` with `i ∈ J` and sends every `cs.simple j` with
`j ∉ J` to `1`. -/
noncomputable def parabolicRetraction (J : Set B)
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) : W →* cs.parabolic J :=
  cs.lift ⟨cs.parabolicRetractionGen J, cs.isLiftable_parabolicRetractionGen hEven⟩

/-- Defining formula for `cs.parabolicRetraction J hEven` via `cs.lift`. -/
theorem parabolicRetraction_def (J : Set B) (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) :
    ∀ i : B, cs.parabolicRetraction J hEven (cs.simple i) =
      let _ := Classical.propDecidable
      if hi : i ∈ J then ⟨cs.simple i, cs.simple_mem_parabolic hi⟩ else 1 := by
  intro i
  rw [parabolicRetraction, cs.lift_apply_simple]
  by_cases hi : i ∈ J
  · rw [cs.parabolicRetractionGen_of_mem hi, dite_eq_left hi]
  · rw [cs.parabolicRetractionGen_of_notMem hi, dite_eq_right hi]

/-- For `i ∈ J`, `cs.parabolicRetraction J hEven` fixes the simple reflection `cs.simple i`. -/
@[grind =]
theorem parabolicRetraction_simple_of_mem {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) {i : B} (hi : i ∈ J) :
    cs.parabolicRetraction J hEven (cs.simple i) = ⟨cs.simple i, cs.simple_mem_parabolic hi⟩ := by
  rw [cs.parabolicRetraction_def J hEven i, dite_eq_left hi]

/-- For `j ∉ J`, `cs.parabolicRetraction J hEven` sends `cs.simple j` to `1`. -/
@[simp, grind =]
theorem parabolicRetraction_simple_of_notMem {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) {j : B} (hj : j ∉ J) :
    cs.parabolicRetraction J hEven (cs.simple j) = 1 := by
  rw [cs.parabolicRetraction_def J hEven j, dite_eq_right hj]

/-- `cs.parabolicRetraction J hEven` fixes every element `w ∈ cs.parabolic J`. -/
@[simp, grind =]
theorem parabolicRetraction_apply_of_mem {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) {w : W} (hw : w ∈ cs.parabolic J) :
    cs.parabolicRetraction J hEven w = ⟨w, hw⟩ := by
  refine Subtype.ext ?_
  change (cs.parabolicRetraction J hEven w : W) = w
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  clear hw
  induction ω with
  | nil => simp
  | cons a ω ih =>
    have ha : a ∈ J := hω a List.mem_cons_self
    have hω' : ∀ i ∈ ω, i ∈ J := fun i hi ↦ hω i (List.mem_cons_of_mem a hi)
    rw [cs.wordProd_cons, map_mul, Subgroup.coe_mul,
      cs.parabolicRetraction_simple_of_mem hEven ha, ih hω']

/-- `cs.parabolicRetraction J hEven` is a group retraction onto `cs.parabolic J`: precomposing
with the subgroup inclusion `(cs.parabolic J).subtype` yields `MonoidHom.id (cs.parabolic J)`. -/
@[simp, grind =]
theorem parabolicRetraction_comp_subtype {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) :
    (cs.parabolicRetraction J hEven).comp (cs.parabolic J).subtype =
      MonoidHom.id (cs.parabolic J) := by
  ext ⟨w, hw⟩; simp [hw]

/-- `cs.parabolicRetraction J hEven` is surjective onto `cs.parabolic J`. -/
theorem parabolicRetraction_surjective {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) :
    Function.Surjective (cs.parabolicRetraction J hEven) :=
  fun x ↦ ⟨x.1, cs.parabolicRetraction_apply_of_mem hEven x.2⟩

/-- Uniqueness of `cs.parabolicRetraction J hEven`: any group homomorphism `W →* cs.parabolic J`
fixing `cs.simple i` for `i ∈ J` and killing `cs.simple j` for `j ∉ J` equals
`cs.parabolicRetraction J hEven`. -/
theorem parabolicRetraction_unique {J : Set B} (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j))
    (r : W →* cs.parabolic J)
    (hmem : ∀ i ∈ J, (r (cs.simple i) : W) = cs.simple i)
    (hnot : ∀ j ∉ J, r (cs.simple j) = 1) :
    r = cs.parabolicRetraction J hEven := by
  apply cs.ext_simple
  intro i
  by_cases hi : i ∈ J
  · rw [cs.parabolicRetraction_simple_of_mem hEven hi]
    exact Subtype.ext (hmem i hi)
  · rw [cs.parabolicRetraction_simple_of_notMem hEven hi, hnot i hi]

/-- The complementary standard parabolic subgroup `cs.parabolic Jᶜ` is contained in the kernel of
`cs.parabolicRetraction J hEven`. -/
theorem parabolic_compl_le_ker_parabolicRetraction {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) :
    cs.parabolic Jᶜ ≤ (cs.parabolicRetraction J hEven).ker :=
  cs.parabolic_le_iff.mpr fun _ hj ↦
    MonoidHom.mem_ker.mpr (cs.parabolicRetraction_simple_of_notMem hEven hj)

/-- Pulling back a subgroup `H : Subgroup (cs.parabolic J)` along `cs.parabolicRetraction J hEven`
preserves its index. -/
@[simp, grind =]
theorem index_comap_parabolicRetraction {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (H : Subgroup (cs.parabolic J)) :
    (H.comap (cs.parabolicRetraction J hEven)).index = H.index :=
  H.index_comap_of_surjective (cs.parabolicRetraction_surjective hEven)

/-- For any normal subgroup `H : Subgroup (cs.parabolic J)`, the parabolic retraction induces a
canonical group isomorphism `W ⧸ H.comap r ≃* cs.parabolic J ⧸ H`. -/
noncomputable def quotientComapParabolicRetractionEquiv {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (H : Subgroup (cs.parabolic J)) [H.Normal] :
    W ⧸ H.comap (cs.parabolicRetraction J hEven) ≃* cs.parabolic J ⧸ H :=
  (QuotientGroup.quotientMulEquivOfEq
      (show H.comap (cs.parabolicRetraction J hEven) =
          ((QuotientGroup.mk' H).comp (cs.parabolicRetraction J hEven)).ker by
        ext w; simp [QuotientGroup.eq_one_iff])).trans
    (QuotientGroup.quotientKerEquivOfRightInverse
      ((QuotientGroup.mk' H).comp (cs.parabolicRetraction J hEven))
      (fun q ↦ (Quotient.out q : cs.parabolic J).1)
      (fun q ↦ by simp [cs.parabolicRetraction_apply_of_mem hEven (Quotient.out q).2]))

/-- Defining formula for `cs.quotientComapParabolicRetractionEquiv hEven H` on quotient cosets. -/
theorem quotientComapParabolicRetractionEquiv_def {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (H : Subgroup (cs.parabolic J)) [H.Normal]
    (w : W) :
    cs.quotientComapParabolicRetractionEquiv hEven H (QuotientGroup.mk w) =
      QuotientGroup.mk (cs.parabolicRetraction J hEven w) := (rfl)

@[simp, grind =]
theorem quotientComapParabolicRetractionEquiv_mk {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (H : Subgroup (cs.parabolic J)) [H.Normal]
    (w : W) :
    cs.quotientComapParabolicRetractionEquiv hEven H (QuotientGroup.mk w) =
      QuotientGroup.mk (cs.parabolicRetraction J hEven w) := (rfl)

@[simp, grind =]
theorem quotientComapParabolicRetractionEquiv_symm_mk {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (H : Subgroup (cs.parabolic J)) [H.Normal]
    (x : cs.parabolic J) :
    (cs.quotientComapParabolicRetractionEquiv hEven H).symm (QuotientGroup.mk x) =
      QuotientGroup.mk (x : W) :=
  (cs.quotientComapParabolicRetractionEquiv hEven H).injective (by
    simp [cs.parabolicRetraction_apply_of_mem hEven x.2])

/-- If `Jᶜ` is nonempty, then every pullback `H.comap (cs.parabolicRetraction J hEven)` contains
an orientation-reversing simple reflection `cs.simple j` with `j ∉ J`, and is therefore not
contained in `cs.evenLengthSubgroup`. -/
theorem not_comap_parabolicRetraction_le_evenLengthSubgroup {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty)
    (H : Subgroup (cs.parabolic J)) :
    ¬ H.comap (cs.parabolicRetraction J hEven) ≤ cs.evenLengthSubgroup := by
  intro hle
  obtain ⟨j, hj⟩ := hcompl
  have hmem : cs.simple j ∈ H.comap (cs.parabolicRetraction J hEven) := by
    rw [Subgroup.mem_comap, cs.parabolicRetraction_simple_of_notMem hEven hj]
    exact one_mem H
  exact cs.simple_notMem_evenLengthSubgroup j (hle hmem)

/-- If `Jᶜ` is nonempty, then `cs.evenLengthSubgroup` has relative index `2` inside every pullback
`H.comap (cs.parabolicRetraction J hEven)`. -/
@[simp, grind =]
theorem relIndex_evenLengthSubgroup_comap_parabolicRetraction {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty)
    (H : Subgroup (cs.parabolic J)) :
    cs.evenLengthSubgroup.relIndex (H.comap (cs.parabolicRetraction J hEven)) = 2 := by
  obtain ⟨j, hj⟩ := hcompl
  have : Nonempty B := ⟨j⟩
  have hj_mem : cs.simple j ∈ H.comap (cs.parabolicRetraction J hEven) := by
    rw [Subgroup.mem_comap, cs.parabolicRetraction_simple_of_notMem hEven hj]
    exact one_mem H
  rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and]
  refine ⟨cs.simple j, hj_mem, cs.simple_notMem_evenLengthSubgroup j, fun b _ ↦ ?_⟩
  by_cases hb : b ∈ cs.evenLengthSubgroup
  · exact Or.inr hb
  · refine Or.inl ?_
    rw [Subgroup.mul_mem_iff_of_index_two cs.index_evenLengthSubgroup]
    exact iff_of_false hb (cs.simple_notMem_evenLengthSubgroup j)

/-- If `Jᶜ` is nonempty, then the orientation-preserving intersection
`H.comap (cs.parabolicRetraction J hEven) ⊓ cs.evenLengthSubgroup` has index `2 * H.index` in
`W`. -/
@[simp, grind =]
theorem index_comap_parabolicRetraction_inf_evenLengthSubgroup {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty)
    (H : Subgroup (cs.parabolic J)) :
    (H.comap (cs.parabolicRetraction J hEven) ⊓ cs.evenLengthSubgroup).index = 2 * H.index := by
  rw [inf_comm, Subgroup.index_inf,
    cs.relIndex_evenLengthSubgroup_comap_parabolicRetraction hEven hcompl H,
    cs.index_comap_parabolicRetraction hEven H]

/-- If `Jᶜ` is nonempty, then `H.comap (cs.parabolicRetraction J hEven)` has relative index
`H.index` inside `cs.evenLengthSubgroup` (so the orientation-preserving subgroup
`H.comap r ⊓ cs.evenLengthSubgroup` has index `H.index` in `cs.evenLengthSubgroup`). -/
@[simp, grind =]
theorem relIndex_comap_parabolicRetraction_evenLengthSubgroup {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty)
    (H : Subgroup (cs.parabolic J)) :
    (H.comap (cs.parabolicRetraction J hEven)).relIndex cs.evenLengthSubgroup = H.index := by
  have : Nonempty B := let ⟨j, _⟩ := hcompl; ⟨j⟩
  have hmul :
      (H.comap (cs.parabolicRetraction J hEven)).relIndex cs.evenLengthSubgroup * 2 =
        2 * H.index := by
    calc
      (H.comap (cs.parabolicRetraction J hEven)).relIndex cs.evenLengthSubgroup * 2
          = (H.comap (cs.parabolicRetraction J hEven)).relIndex cs.evenLengthSubgroup *
              cs.evenLengthSubgroup.index := by rw [cs.index_evenLengthSubgroup]
      _ = (H.comap (cs.parabolicRetraction J hEven) ⊓ cs.evenLengthSubgroup).index :=
          Subgroup.index_inf.symm
      _ = 2 * H.index :=
          cs.index_comap_parabolicRetraction_inf_evenLengthSubgroup hEven hcompl H
  omega

/-- If `Jᶜ` is nonempty, then the parabolic retraction restricts to a surjective homomorphism
`cs.evenLengthSubgroup →* cs.parabolic J`. -/
theorem parabolicRetraction_restrict_evenLengthSubgroup_surjective {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty) :
    Function.Surjective
      ((cs.parabolicRetraction J hEven).comp cs.evenLengthSubgroup.subtype) := by
  obtain ⟨j, hj⟩ := hcompl
  have : Nonempty B := ⟨j⟩
  intro x
  by_cases hx : (x : W) ∈ cs.evenLengthSubgroup
  · exact ⟨⟨x.1, hx⟩, cs.parabolicRetraction_apply_of_mem hEven x.2⟩
  · have hmem : (x : W) * cs.simple j ∈ cs.evenLengthSubgroup := by
      rw [Subgroup.mul_mem_iff_of_index_two cs.index_evenLengthSubgroup]
      exact iff_of_false hx (cs.simple_notMem_evenLengthSubgroup j)
    refine ⟨⟨(x : W) * cs.simple j, hmem⟩, ?_⟩
    change cs.parabolicRetraction J hEven ((x : W) * cs.simple j) = x
    rw [map_mul, cs.parabolicRetraction_apply_of_mem hEven x.2,
      cs.parabolicRetraction_simple_of_notMem hEven hj, mul_one]

/-- The image of `cs.evenLengthSubgroup` under `cs.parabolicRetraction J hEven` always contains
every element of `cs.parabolic J` that has even Coxeter length in `W`. -/
theorem mem_range_parabolicRetraction_evenLengthSubgroup_of_mem {J : Set B}
    (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) {x : cs.parabolic J}
    (hx : (x : W) ∈ cs.evenLengthSubgroup) :
    x ∈ ((cs.parabolicRetraction J hEven).comp cs.evenLengthSubgroup.subtype).range :=
  ⟨⟨x.1, hx⟩, cs.parabolicRetraction_apply_of_mem hEven x.2⟩

end ParabolicRetraction

end CoxeterSystem

/-! ### Triangle Reflection Group `(2, 3, 6n)` Degree-Twelve Quotient and Order-Three Symmetry -/

namespace TauCeti.TriangleGroup

section TriangleDihedralSix

/-- The rank-three Coxeter matrix of type `(2, 3, 6 * n)`. -/
def triangleSixMulMatrix (n : ℕ) : CoxeterMatrix (Fin 3) :=
  triangleCoxeterMatrix 2 3 (6 * n) (by decide) (by decide) (by omega)

/-- Defining formula for `triangleSixMulMatrix n`. -/
theorem triangleSixMulMatrix_def (n : ℕ) :
    triangleSixMulMatrix n =
      triangleCoxeterMatrix 2 3 (6 * n) (by decide) (by decide) (by omega) := (rfl)

/-- Helper generating family in `DihedralGroup 6` for `W(2, 3, 6n)`:
`0 ↦ sr 0`, `1 ↦ sr 1`, `2 ↦ sr 4`. -/
private def dihedralSixGen : Fin 3 → DihedralGroup 6
  | 0 => DihedralGroup.sr 0
  | 1 => DihedralGroup.sr 1
  | 2 => DihedralGroup.sr 4

private theorem isLiftable_dihedralSixGen (n : ℕ) :
    (triangleSixMulMatrix n).IsLiftable dihedralSixGen := by
  intro i j
  rw [triangleSixMulMatrix_def]
  change (dihedralSixGen i * dihedralSixGen j) ^
      triangleCoxeterMatrix 2 3 (6 * n) (by decide) (by decide) (by omega) i j = 1
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
    rw [(triangleCoxeterMatrix 2 3 (6 * n) (by decide) (by decide) (by omega)).diagonal, pow_one]
    simp [dihedralSixGen]
  | 0, 1 =>
    rw [triangleCoxeterMatrix_zero_one, pow_mul,
      (by decide : (dihedralSixGen 0 * dihedralSixGen 1) ^ 6 = 1), one_pow]
  | 1, 0 =>
    rw [triangleCoxeterMatrix_one_zero, pow_mul,
      (by decide : (dihedralSixGen 1 * dihedralSixGen 0) ^ 6 = 1), one_pow]
  | 0, 2 => rw [triangleCoxeterMatrix_zero_two]; decide
  | 2, 0 => rw [triangleCoxeterMatrix_two_zero]; decide
  | 1, 2 => rw [triangleCoxeterMatrix_one_two]; decide
  | 2, 1 => rw [triangleCoxeterMatrix_two_one]; decide

private theorem isLiftable_triangleModSix (n : ℕ) :
    (triangleSixMulMatrix n).IsLiftable (triangleSixMulMatrix 1).simple := by
  let cs6 := (triangleSixMulMatrix 1).toCoxeterSystem
  intro i j
  change (cs6.simple i * cs6.simple j) ^ (triangleSixMulMatrix n) i j = 1
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
    rw [(triangleSixMulMatrix n).diagonal, pow_one]; exact cs6.simple_mul_simple_self _
  | 0, 1 =>
    have h6 : (cs6.simple 0 * cs6.simple 1) ^ 6 = 1 :=
      (show (triangleSixMulMatrix 1) 0 1 = 6 by simp [triangleSixMulMatrix_def]) ▸
        cs6.simple_mul_simple_pow 0 1
    rw [show (triangleSixMulMatrix n) 0 1 = 6 * n by simp [triangleSixMulMatrix_def],
      pow_mul, h6, one_pow]
  | 1, 0 =>
    have h6 : (cs6.simple 1 * cs6.simple 0) ^ 6 = 1 :=
      (show (triangleSixMulMatrix 1) 1 0 = 6 by simp [triangleSixMulMatrix_def]) ▸
        cs6.simple_mul_simple_pow 1 0
    rw [show (triangleSixMulMatrix n) 1 0 = 6 * n by simp [triangleSixMulMatrix_def],
      pow_mul, h6, one_pow]
  | 0, 2 =>
    rw [show (triangleSixMulMatrix n) 0 2 = (triangleSixMulMatrix 1) 0 2 by
      simp [triangleSixMulMatrix_def]]; exact cs6.simple_mul_simple_pow 0 2
  | 2, 0 =>
    rw [show (triangleSixMulMatrix n) 2 0 = (triangleSixMulMatrix 1) 2 0 by
      simp [triangleSixMulMatrix_def]]; exact cs6.simple_mul_simple_pow 2 0
  | 1, 2 =>
    rw [show (triangleSixMulMatrix n) 1 2 = (triangleSixMulMatrix 1) 1 2 by
      simp [triangleSixMulMatrix_def]]; exact cs6.simple_mul_simple_pow 1 2
  | 2, 1 =>
    rw [show (triangleSixMulMatrix n) 2 1 = (triangleSixMulMatrix 1) 2 1 by
      simp [triangleSixMulMatrix_def]]; exact cs6.simple_mul_simple_pow 2 1

/-- The canonical quotient homomorphism `W(2, 3, 6n) →* W(2, 3, 6)` sending each simple reflection
`s_i` to the corresponding simple reflection of `W(2, 3, 6)`. -/
def triangleModSixHom (n : ℕ) :
    (triangleSixMulMatrix n).Group →* (triangleSixMulMatrix 1).Group :=
  (triangleSixMulMatrix n).toCoxeterSystem.lift
    ⟨(triangleSixMulMatrix 1).simple, isLiftable_triangleModSix n⟩

/-- Defining characterization of `triangleModSixHom n` on simple reflections. -/
theorem triangleModSixHom_def (n : ℕ) (i : Fin 3) :
    triangleModSixHom n ((triangleSixMulMatrix n).simple i) =
      (triangleSixMulMatrix 1).simple i :=
  (triangleSixMulMatrix n).toCoxeterSystem.lift_apply_simple (isLiftable_triangleModSix n) i

@[simp, grind =]
theorem triangleModSixHom_simple (n : ℕ) (i : Fin 3) :
    triangleModSixHom n ((triangleSixMulMatrix n).simple i) =
      (triangleSixMulMatrix 1).simple i :=
  triangleModSixHom_def n i

/-- The canonical homomorphism `triangleModSixHom n : W(2, 3, 6n) →* W(2, 3, 6)` is surjective. -/
theorem triangleModSixHom_surjective (n : ℕ) :
    Function.Surjective (triangleModSixHom n) := by
  rw [← MonoidHom.range_eq_top]
  refine top_le_iff.mp ?_
  rw [← (triangleSixMulMatrix 1).toCoxeterSystem.subgroupClosure_range_simple, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨(triangleSixMulMatrix n).simple i, triangleModSixHom_simple n i⟩

/-- The canonical surjective homomorphism `W(2, 3, 6n) →* DihedralGroup 6` of degree `12`, sending
`s₀ ↦ sr 0`, `s₁ ↦ sr 1`, and `s₂ ↦ sr 4`. -/
def triangleToDihedralSix (n : ℕ) :
    (triangleSixMulMatrix n).Group →* DihedralGroup 6 :=
  (triangleSixMulMatrix n).toCoxeterSystem.lift ⟨dihedralSixGen, isLiftable_dihedralSixGen n⟩

/-- Defining formula for `triangleToDihedralSix n` on simple reflections. -/
theorem triangleToDihedralSix_def (n : ℕ) (i : Fin 3) :
    triangleToDihedralSix n ((triangleSixMulMatrix n).simple i) =
      match i with
      | 0 => DihedralGroup.sr 0 | 1 => DihedralGroup.sr 1 | 2 => DihedralGroup.sr 4 := by
  have h := (triangleSixMulMatrix n).toCoxeterSystem.lift_apply_simple
    (isLiftable_dihedralSixGen n) i
  change triangleToDihedralSix n ((triangleSixMulMatrix n).simple i) = dihedralSixGen i at h
  rw [h]; fin_cases i <;> rfl

@[simp, grind =]
theorem triangleToDihedralSix_simple_zero (n : ℕ) :
    triangleToDihedralSix n ((triangleSixMulMatrix n).simple 0) = DihedralGroup.sr 0 :=
  triangleToDihedralSix_def n 0

@[simp, grind =]
theorem triangleToDihedralSix_simple_one (n : ℕ) :
    triangleToDihedralSix n ((triangleSixMulMatrix n).simple 1) = DihedralGroup.sr 1 :=
  triangleToDihedralSix_def n 1

@[simp, grind =]
theorem triangleToDihedralSix_simple_two (n : ℕ) :
    triangleToDihedralSix n ((triangleSixMulMatrix n).simple 2) = DihedralGroup.sr 4 :=
  triangleToDihedralSix_def n 2

/-- `triangleToDihedralSix n` factors through `triangleModSixHom n` and
`triangleToDihedralSix 1 : W(2, 3, 6) →* DihedralGroup 6`. -/
theorem triangleToDihedralSix_comp_modSix (n : ℕ) :
    (triangleToDihedralSix 1).comp (triangleModSixHom n) = triangleToDihedralSix n :=
  (triangleSixMulMatrix n).toCoxeterSystem.ext_simple fun i ↦ by
    change triangleToDihedralSix 1 (triangleModSixHom n ((triangleSixMulMatrix n).simple i)) =
      triangleToDihedralSix n ((triangleSixMulMatrix n).simple i)
    rw [triangleModSixHom_simple, triangleToDihedralSix_def, triangleToDihedralSix_def]

/-- `triangleToDihedralSix n : W(2, 3, 6n) →* DihedralGroup 6` is surjective. -/
theorem triangleToDihedralSix_surjective (n : ℕ) :
    Function.Surjective (triangleToDihedralSix n) := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  have hrot (k : ℕ) : triangleToDihedralSix n ((cs.simple 0 * cs.simple 1) ^ k) =
      DihedralGroup.r (k : ZMod 6) := by
    rw [map_pow, map_mul]
    change (triangleToDihedralSix n ((triangleSixMulMatrix n).simple 0) *
      triangleToDihedralSix n ((triangleSixMulMatrix n).simple 1)) ^ k = _
    rw [triangleToDihedralSix_simple_zero, triangleToDihedralSix_simple_one,
      DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_one_pow]
  rintro (k | k)
  · exact ⟨(cs.simple 0 * cs.simple 1) ^ k.val, (hrot k.val).trans (by simp)⟩
  · refine ⟨cs.simple 0 * (cs.simple 0 * cs.simple 1) ^ k.val, ?_⟩
    rw [map_mul, hrot, ZMod.natCast_zmod_val]
    change triangleToDihedralSix n ((triangleSixMulMatrix n).simple 0) * DihedralGroup.r k = _
    rw [triangleToDihedralSix_simple_zero, DihedralGroup.sr_mul_r, zero_add]

/-- The reflection-parity homomorphism `DihedralGroup 6 →* Multiplicative (ZMod 2)` sending
rotations `r i ↦ 1` and reflections `sr i ↦ Multiplicative.ofAdd 1`. -/
def dihedralSixParity : DihedralGroup 6 →* Multiplicative (ZMod 2) where
  toFun | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · exact (mul_one 1).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact (by decide : (1 : Multiplicative (ZMod 2)) =
        Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)

/-- Defining formula for `dihedralSixParity`. -/
theorem dihedralSixParity_def (d : DihedralGroup 6) :
    dihedralSixParity d =
      match d with
      | DihedralGroup.r _ => 1
      | DihedralGroup.sr _ => Multiplicative.ofAdd 1 := (rfl)

@[simp, grind =]
theorem dihedralSixParity_r (i : ZMod 6) : dihedralSixParity (DihedralGroup.r i) = 1 := (rfl)

@[simp, grind =]
theorem dihedralSixParity_sr (i : ZMod 6) :
    dihedralSixParity (DihedralGroup.sr i) = Multiplicative.ofAdd 1 := (rfl)

/-- The Coxeter length-parity homomorphism on `W(2, 3, 6n)` factors through
`triangleToDihedralSix n` via `dihedralSixParity`. -/
theorem dihedralSixParity_comp_triangleToDihedralSix (n : ℕ) :
    dihedralSixParity.comp (triangleToDihedralSix n) =
      (triangleSixMulMatrix n).toCoxeterSystem.lengthParity := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  refine cs.ext_simple fun i ↦ ?_
  rw [MonoidHom.comp_apply, cs.lengthParity_simple]
  change dihedralSixParity (triangleToDihedralSix n ((triangleSixMulMatrix n).simple i)) = _
  rw [triangleToDihedralSix_def]
  fin_cases i <;> rfl

/-- The degree-`12` normal subgroup `B_n := ker (triangleToDihedralSix n)` of `W(2, 3, 6n)`. -/
def triangleDegTwelveSubgroup (n : ℕ) : Subgroup (triangleSixMulMatrix n).Group :=
  (triangleToDihedralSix n).ker

/-- Defining formula for `triangleDegTwelveSubgroup n`. -/
theorem triangleDegTwelveSubgroup_def (n : ℕ) :
    triangleDegTwelveSubgroup n = (triangleToDihedralSix n).ker := (rfl)

/-- Membership in `triangleDegTwelveSubgroup n` is membership in `ker (triangleToDihedralSix n)`. -/
@[simp, grind =]
theorem mem_triangleDegTwelveSubgroup_iff (n : ℕ) (w : (triangleSixMulMatrix n).Group) :
    w ∈ triangleDegTwelveSubgroup n ↔ triangleToDihedralSix n w = 1 := Iff.rfl

/-- `triangleDegTwelveSubgroup n` is a normal subgroup of `W(2, 3, 6n)`. -/
instance instNormalTriangleDegTwelveSubgroup (n : ℕ) :
    (triangleDegTwelveSubgroup n).Normal :=
  (triangleToDihedralSix n).normal_ker

/-- The quotient of `W(2, 3, 6n)` by `triangleDegTwelveSubgroup n` is isomorphic to
`DihedralGroup 6`. -/
noncomputable def quotientTriangleDegTwelveEquiv (n : ℕ) :
    (triangleSixMulMatrix n).Group ⧸ triangleDegTwelveSubgroup n ≃* DihedralGroup 6 :=
  (QuotientGroup.quotientMulEquivOfEq (triangleDegTwelveSubgroup_def n)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (triangleToDihedralSix n)
      (triangleToDihedralSix_surjective n))

/-- Defining formula for `quotientTriangleDegTwelveEquiv n`. -/
theorem quotientTriangleDegTwelveEquiv_def (n : ℕ) :
    quotientTriangleDegTwelveEquiv n =
      (QuotientGroup.quotientMulEquivOfEq (triangleDegTwelveSubgroup_def n)).trans
        (QuotientGroup.quotientKerEquivOfSurjective (triangleToDihedralSix n)
          (triangleToDihedralSix_surjective n)) := (rfl)

@[simp, grind =]
theorem quotientTriangleDegTwelveEquiv_mk (n : ℕ) (w : (triangleSixMulMatrix n).Group) :
    quotientTriangleDegTwelveEquiv n (QuotientGroup.mk w) = triangleToDihedralSix n w := (rfl)

/-- `triangleDegTwelveSubgroup n` has exact index `12` in `W(2, 3, 6n)`. -/
@[simp, grind =]
theorem index_triangleDegTwelveSubgroup (n : ℕ) :
    (triangleDegTwelveSubgroup n).index = 12 := by
  rw [Subgroup.index, Nat.card_congr (quotientTriangleDegTwelveEquiv n).toEquiv,
    DihedralGroup.nat_card]

/-- `triangleDegTwelveSubgroup n` has finite index in `W(2, 3, 6n)`. -/
instance instFiniteIndexTriangleDegTwelveSubgroup (n : ℕ) :
    (triangleDegTwelveSubgroup n).FiniteIndex :=
  ⟨by rw [index_triangleDegTwelveSubgroup]; decide⟩

/-- Every element of `triangleDegTwelveSubgroup n` has even Coxeter length, i.e.,
`triangleDegTwelveSubgroup n ≤ evenLengthSubgroup`. -/
theorem triangleDegTwelveSubgroup_le_evenLengthSubgroup (n : ℕ) :
    triangleDegTwelveSubgroup n ≤
      (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup := by
  intro w hw
  rw [CoxeterSystem.evenLengthSubgroup_def, MonoidHom.mem_ker,
    ← dihedralSixParity_comp_triangleToDihedralSix n, MonoidHom.comp_apply,
    (mem_triangleDegTwelveSubgroup_iff n w).mp hw, map_one]

/-- `triangleDegTwelveSubgroup n` has relative index `6` in the even-length subgroup of
`W(2, 3, 6n)`. -/
@[simp, grind =]
theorem relIndex_triangleDegTwelveSubgroup_evenLengthSubgroup (n : ℕ) :
    (triangleDegTwelveSubgroup n).relIndex
        (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup = 6 := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  have hmul := Subgroup.relIndex_mul_index (triangleDegTwelveSubgroup_le_evenLengthSubgroup n)
  rw [index_triangleDegTwelveSubgroup n, cs.index_evenLengthSubgroup] at hmul
  omega

private theorem triangleToDihedralSix_exists_r_of_even (n : ℕ)
    (w : (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup) :
    ∃ k : ZMod 6, triangleToDihedralSix n w.1 = DihedralGroup.r k := by
  have hpar : dihedralSixParity (triangleToDihedralSix n w.1) = 1 := by
    rw [← MonoidHom.comp_apply, dihedralSixParity_comp_triangleToDihedralSix n]
    exact MonoidHom.mem_ker.mp
      ((triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup_def ▸ w.2)
  cases h : triangleToDihedralSix n w.1 with
  | r k => exact ⟨k, rfl⟩
  | sr k => rw [h, dihedralSixParity_sr] at hpar; exact absurd hpar (by decide)

/-- The rotation projection `W(2, 3, 6n)⁺ →* Multiplicative (ZMod 6)` obtained by restricting
`triangleToDihedralSix n` to the even-length subgroup of `W(2, 3, 6n)`. -/
def evenLengthToZModSix (n : ℕ) :
    (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup →*
      Multiplicative (ZMod 6) where
  toFun u :=
    match triangleToDihedralSix n u.1 with
    | DihedralGroup.r k => Multiplicative.ofAdd k
    | DihedralGroup.sr _ => 1
  map_one' := by
    change (match triangleToDihedralSix n 1 with
      | DihedralGroup.r k => Multiplicative.ofAdd k | DihedralGroup.sr _ => 1) = 1
    rw [map_one, DihedralGroup.one_def]; rfl
  map_mul' u v := by
    obtain ⟨ku, hku⟩ := triangleToDihedralSix_exists_r_of_even n u
    obtain ⟨kv, hkv⟩ := triangleToDihedralSix_exists_r_of_even n v
    change (match triangleToDihedralSix n (u.1 * v.1) with
      | DihedralGroup.r k => Multiplicative.ofAdd k | DihedralGroup.sr _ => 1) = _
    rw [map_mul, hku, hkv, DihedralGroup.r_mul_r]; rfl

/-- Defining formula for `evenLengthToZModSix n`. -/
theorem evenLengthToZModSix_def (n : ℕ)
    (u : (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup) :
    evenLengthToZModSix n u =
      match triangleToDihedralSix n u.1 with
      | DihedralGroup.r k => Multiplicative.ofAdd k | DihedralGroup.sr _ => 1 := (rfl)

/-- On an even-length element `u` whose dihedral image is `DihedralGroup.r k`,
`evenLengthToZModSix n u = Multiplicative.ofAdd k`. -/
theorem evenLengthToZModSix_eq_of_eq_r (n : ℕ)
    {u : (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup} {k : ZMod 6}
    (hk : triangleToDihedralSix n u.1 = DihedralGroup.r k) :
    evenLengthToZModSix n u = Multiplicative.ofAdd k := by
  rw [evenLengthToZModSix_def, hk]

@[simp]
theorem evenLengthToZModSix_simple_zero_mul_one (n : ℕ) :
    evenLengthToZModSix n
        ⟨(triangleSixMulMatrix n).simple 0 * (triangleSixMulMatrix n).simple 1,
          (triangleSixMulMatrix n).toCoxeterSystem.simple_mul_simple_mem_evenLengthSubgroup 0 1⟩ =
      Multiplicative.ofAdd 1 := by
  refine evenLengthToZModSix_eq_of_eq_r n ?_
  rw [map_mul, triangleToDihedralSix_simple_zero, triangleToDihedralSix_simple_one,
    DihedralGroup.sr_mul_sr, sub_zero]

/-- `evenLengthToZModSix n` is surjective onto `Multiplicative (ZMod 6)`. -/
theorem evenLengthToZModSix_surjective (n : ℕ) :
    Function.Surjective (evenLengthToZModSix n) := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  let g : cs.evenLengthSubgroup :=
    ⟨(triangleSixMulMatrix n).simple 0 * (triangleSixMulMatrix n).simple 1,
      cs.simple_mul_simple_mem_evenLengthSubgroup 0 1⟩
  intro k
  refine ⟨g ^ (Multiplicative.toAdd k).val, ?_⟩
  rw [map_pow, evenLengthToZModSix_simple_zero_mul_one n]
  exact Multiplicative.toAdd.injective (by simp)

/-- The kernel of `evenLengthToZModSix n` coincides with `triangleDegTwelveSubgroup n` viewed as a
subgroup of `evenLengthSubgroup`. -/
theorem ker_evenLengthToZModSix (n : ℕ) :
    (evenLengthToZModSix n).ker =
      (triangleDegTwelveSubgroup n).subgroupOf
        (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_triangleDegTwelveSubgroup_iff]
  obtain ⟨k, hk⟩ := triangleToDihedralSix_exists_r_of_even n u
  rw [evenLengthToZModSix_eq_of_eq_r n hk, hk, DihedralGroup.one_def, DihedralGroup.r.injEq,
    ofAdd_eq_one]

/-- The quotient of the even-length subgroup of `W(2, 3, 6n)` by `triangleDegTwelveSubgroup n` is
canonically isomorphic to `Multiplicative (ZMod 6)`. -/
noncomputable def evenLengthQuotientTriangleDegTwelveEquiv (n : ℕ) :
    let cs := (triangleSixMulMatrix n).toCoxeterSystem
    cs.evenLengthSubgroup ⧸ (triangleDegTwelveSubgroup n).subgroupOf cs.evenLengthSubgroup ≃*
      Multiplicative (ZMod 6) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_evenLengthToZModSix n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (evenLengthToZModSix n)
      (evenLengthToZModSix_surjective n))

/-- Defining formula for `evenLengthQuotientTriangleDegTwelveEquiv n`. -/
theorem evenLengthQuotientTriangleDegTwelveEquiv_def (n : ℕ) :
    evenLengthQuotientTriangleDegTwelveEquiv n =
      (QuotientGroup.quotientMulEquivOfEq (ker_evenLengthToZModSix n).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (evenLengthToZModSix n)
          (evenLengthToZModSix_surjective n)) := (rfl)

@[simp, grind =]
theorem evenLengthQuotientTriangleDegTwelveEquiv_mk (n : ℕ)
    (u : (triangleSixMulMatrix n).toCoxeterSystem.evenLengthSubgroup) :
    evenLengthQuotientTriangleDegTwelveEquiv n (QuotientGroup.mk u) =
      evenLengthToZModSix n u := (rfl)

/-- The canonical order-`3` orientation-preserving quotient symmetry in
`W(2, 3, 6n)⁺ ⧸ triangleDegTwelveSubgroup n`, represented by the class of `s₂ * s₀` (mapping to
`DihedralGroup.r 2` / `Multiplicative.ofAdd 2`, i.e., rotation by `2π / 3`). -/
def triangleDegTwelveOrderThreeSym (n : ℕ) :
    let cs := (triangleSixMulMatrix n).toCoxeterSystem
    cs.evenLengthSubgroup ⧸ (triangleDegTwelveSubgroup n).subgroupOf cs.evenLengthSubgroup :=
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  QuotientGroup.mk ⟨cs.simple 2 * cs.simple 0, cs.simple_mul_simple_mem_evenLengthSubgroup 2 0⟩

/-- Defining formula for `triangleDegTwelveOrderThreeSym n`. -/
theorem triangleDegTwelveOrderThreeSym_def (n : ℕ) :
    let cs := (triangleSixMulMatrix n).toCoxeterSystem
    triangleDegTwelveOrderThreeSym n =
      QuotientGroup.mk
        ⟨cs.simple 2 * cs.simple 0, cs.simple_mul_simple_mem_evenLengthSubgroup 2 0⟩ := (rfl)

@[simp, grind =]
theorem evenLengthQuotientTriangleDegTwelveEquiv_orderThreeSym (n : ℕ) :
    evenLengthQuotientTriangleDegTwelveEquiv n (triangleDegTwelveOrderThreeSym n) =
      Multiplicative.ofAdd (2 : ZMod 6) := by
  rw [triangleDegTwelveOrderThreeSym_def, evenLengthQuotientTriangleDegTwelveEquiv_mk]
  refine evenLengthToZModSix_eq_of_eq_r n ?_
  change triangleToDihedralSix n
      ((triangleSixMulMatrix n).simple 2 * (triangleSixMulMatrix n).simple 0) = _
  rw [map_mul, triangleToDihedralSix_simple_two, triangleToDihedralSix_simple_zero,
    DihedralGroup.sr_mul_sr]
  decide

/-- The quotient symmetry `triangleDegTwelveOrderThreeSym n` has exact order `3`. -/
@[simp, grind =]
theorem orderOf_triangleDegTwelveOrderThreeSym (n : ℕ) :
    orderOf (triangleDegTwelveOrderThreeSym n) = 3 := by
  rw [← MulEquiv.orderOf_eq (evenLengthQuotientTriangleDegTwelveEquiv n),
    evenLengthQuotientTriangleDegTwelveEquiv_orderThreeSym n]
  exact orderOf_eq_prime (by decide) (by decide)

/-- The element `s₂ * s₀` representing `triangleDegTwelveOrderThreeSym n` has exact order `3` in
`W(2, 3, 6n)`, and its image in `DihedralGroup 6` is `DihedralGroup.r 2` (also of order `3`). -/
theorem orderOf_simple_two_mul_simple_zero_triangle (n : ℕ) :
    let cs := (triangleSixMulMatrix n).toCoxeterSystem
    orderOf (cs.simple 2 * cs.simple 0) = 3 ∧
      triangleToDihedralSix n (cs.simple 2 * cs.simple 0) = DihedralGroup.r 2 ∧
      orderOf (DihedralGroup.r (2 : ZMod 6)) = 3 := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  refine ⟨?_, ?_, ?_⟩
  · rw [cs.orderOf_simple_mul_simple 2 0, triangleSixMulMatrix_def, triangleCoxeterMatrix_two_zero]
  · change triangleToDihedralSix n
        ((triangleSixMulMatrix n).simple 2 * (triangleSixMulMatrix n).simple 0) = _
    rw [map_mul, triangleToDihedralSix_simple_two, triangleToDihedralSix_simple_zero,
      DihedralGroup.sr_mul_sr]; decide
  · rw [DihedralGroup.orderOf_r]; decide

/-- Under `triangleToDihedralSix n`, the order-`6n` vertex rotation `s₁ * s₀` maps to
`DihedralGroup.r 5` of order `6`, so its `6`-th power `(s₁ * s₀) ^ 6` lies in
`triangleDegTwelveSubgroup n` and has order `n` (yielding the single cone point of order `n` on the
degree-`12` torus cover). -/
theorem pow_six_mem_triangleDegTwelveSubgroup_and_orderOf (n : ℕ) :
    let cs := (triangleSixMulMatrix n).toCoxeterSystem
    (cs.simple 1 * cs.simple 0) ^ 6 ∈ triangleDegTwelveSubgroup n ∧
      orderOf ((cs.simple 1 * cs.simple 0) ^ 6) = n := by
  let cs := (triangleSixMulMatrix n).toCoxeterSystem
  refine ⟨?_, ?_⟩
  · rw [mem_triangleDegTwelveSubgroup_iff, map_pow]
    change (triangleToDihedralSix n
        ((triangleSixMulMatrix n).simple 1 * (triangleSixMulMatrix n).simple 0)) ^ 6 = 1
    rw [map_mul, triangleToDihedralSix_simple_one, triangleToDihedralSix_simple_zero,
      DihedralGroup.sr_mul_sr]
    decide
  · rw [orderOf_pow' (cs.simple 1 * cs.simple 0) (by decide : (6 : ℕ) ≠ 0),
      cs.orderOf_simple_mul_simple 1 0, triangleSixMulMatrix_def, triangleCoxeterMatrix_one_zero,
      Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

end TriangleDihedralSix

end TauCeti.TriangleGroup

/-! ### Degree-24 Orientation Cover via Parabolic Retraction onto a `(2, 3, 6n)` Parabolic Face -/

namespace CoxeterSystem

section TriangleFacePullback

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Given an even-edge parabolic retraction onto a standard parabolic subgroup `cs.parabolic J`
isomorphic to `W(2, 3, 6n)` via `e`, pulling back `triangleDegTwelveSubgroup n` yields a normal
subgroup `Γ ◁ W` of index `12`, and when `Jᶜ` is nonempty its orientation-preserving intersection
`Γ ⊓ cs.evenLengthSubgroup` is normal of index `24` in `W`, index `12` in `cs.evenLengthSubgroup`,
and index `2` in `Γ`. -/
theorem index_comap_parabolicRetraction_triangleDegTwelve_inf_evenLengthSubgroup
    {J : Set B} (hEven : ∀ i ∈ J, ∀ j ∉ J, Even (M i j)) (hcompl : Jᶜ.Nonempty) (n : ℕ)
    (e : cs.parabolic J ≃* (TauCeti.TriangleGroup.triangleSixMulMatrix n).Group) :
    let Bsub : Subgroup (cs.parabolic J) :=
      (TauCeti.TriangleGroup.triangleDegTwelveSubgroup n).comap e.toMonoidHom
    let Γ : Subgroup W := Bsub.comap (cs.parabolicRetraction J hEven)
    Γ.Normal ∧ Γ.index = 12 ∧
      (Γ ⊓ cs.evenLengthSubgroup).Normal ∧
      cs.evenLengthSubgroup.relIndex Γ = 2 ∧
      (Γ ⊓ cs.evenLengthSubgroup).index = 24 ∧
      Γ.relIndex cs.evenLengthSubgroup = 12 := by
  intro Bsub Γ
  have : Bsub.Normal :=
    (TauCeti.TriangleGroup.instNormalTriangleDegTwelveSubgroup n).comap e.toMonoidHom
  have hBidx : Bsub.index = 12 := by
    rw [Subgroup.index_comap_of_surjective _ e.surjective,
      TauCeti.TriangleGroup.index_triangleDegTwelveSubgroup n]
  refine ⟨inferInstance, ?_, inferInstance, ?_, ?_, ?_⟩
  · rw [cs.index_comap_parabolicRetraction hEven Bsub, hBidx]
  · exact cs.relIndex_evenLengthSubgroup_comap_parabolicRetraction hEven hcompl Bsub
  · rw [cs.index_comap_parabolicRetraction_inf_evenLengthSubgroup hEven hcompl Bsub, hBidx]
  · rw [cs.relIndex_comap_parabolicRetraction_evenLengthSubgroup hEven hcompl Bsub, hBidx]

end TriangleFacePullback

/-! ### Non-Vacuity and Odd-Edge Obstruction Witnesses -/

section Witnesses

private def prismEntry (n : ℕ) : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 1 | 0, 1 => 6 * n | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 6 * n | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 1

/-- The rank-four right-angled prism Coxeter matrix over the `(2, 3, 6n)` triangle, with vertex `3`
orthogonal (`M i 3 = 2`) to the triangle vertices `{0, 1, 2}`. -/
def trianglePrismCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin 4) where
  M := Matrix.of (prismEntry n)
  isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all [prismEntry]

/-- Entrywise defining formula for `trianglePrismCoxeterMatrix n`. -/
theorem trianglePrismCoxeterMatrix_def (n : ℕ) (i j : Fin 4) :
    trianglePrismCoxeterMatrix n i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 6 * n | 0, 2 => 3 | 0, 3 => 2
      | 1, 0 => 6 * n | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2
      | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 2
      | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Positive and negative witnesses for even-edge parabolic retractions on nontrivial Coxeter
systems: on `Equiv.Perm (Fin 4)` (type `A₃`), the odd edge `M 0 1 = 3` blocks any retraction
fixing `cs.simple 0` and killing `cs.simple 1`; on the `(2, 3, 6n)` right-angled prism
`trianglePrismCoxeterMatrix n`, the even-edge condition holds on `J = {0, 1, 2}` with `3 ∈ Jᶜ`,
yielding a surjective retraction onto `W(2, 3, 6n)` and a degree-`24` orientation cover. -/
theorem exists_parabolicRetraction_and_obstruction_witness (n : ℕ) :
    let csA := TauCeti.permCoxeterSystem 4
    let csP := (trianglePrismCoxeterMatrix n).toCoxeterSystem
    let J : Set (Fin 4) := {i | i.val < 3}
    Nontrivial (Equiv.Perm (Fin 4)) ∧
    (¬ ∃ r : Equiv.Perm (Fin 4) →* csA.parabolic ({0} : Set (Fin 3)),
      r (csA.simple 0) = ⟨csA.simple 0, csA.simple_mem_parabolic (Set.mem_singleton 0)⟩ ∧
      r (csA.simple 1) = 1) ∧
    (∃ hEven : ∀ i ∈ J, ∀ j ∉ J, Even (trianglePrismCoxeterMatrix n i j),
      Function.Surjective (csP.parabolicRetraction J hEven) ∧
      csP.parabolicRetraction J hEven (csP.simple 3) = 1 ∧
      ∃ Γ : Subgroup (trianglePrismCoxeterMatrix n).Group,
        Γ.Normal ∧ Γ.index = 12 ∧
        (Γ ⊓ csP.evenLengthSubgroup).index = 24 ∧
        Γ.relIndex csP.evenLengthSubgroup = 12) := by
  let csA := TauCeti.permCoxeterSystem 4
  let csP := (trianglePrismCoxeterMatrix n).toCoxeterSystem
  let J : Set (Fin 4) := {i | i.val < 3}
  have hobs : ¬ ∃ r : Equiv.Perm (Fin 4) →* csA.parabolic ({0} : Set (Fin 3)),
      r (csA.simple 0) = ⟨csA.simple 0, csA.simple_mem_parabolic (Set.mem_singleton 0)⟩ ∧
      r (csA.simple 1) = 1 := by
    rintro ⟨r, hr0, hr1⟩
    have hpow : (csA.simple 0 * csA.simple 1) ^ 3 = 1 := by
      have h3 := csA.simple_mul_simple_pow (0 : Fin 3) (1 : Fin 3)
      rwa [TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))] at h3
    have hrpow := congrArg r hpow
    rw [map_pow, map_mul, hr0, hr1, mul_one, map_one] at hrpow
    have hval : csA.simple (0 : Fin 3) ^ 3 = 1 := congrArg Subtype.val hrpow
    rw [pow_succ, csA.simple_sq, one_mul] at hval
    have hlen := congrArg csA.length hval
    simp at hlen
  have hEven : ∀ i ∈ J, ∀ j ∉ J, Even (trianglePrismCoxeterMatrix n i j) := by
    intro i hi j hj; fin_cases i <;> fin_cases j <;> simp_all [J, trianglePrismCoxeterMatrix_def]
  have hcompl : Jᶜ.Nonempty := ⟨3, by simp [J]⟩
  let Mtri := TauCeti.TriangleGroup.triangleSixMulMatrix n
  let csTri := Mtri.toCoxeterSystem
  have hmatch : ∀ i j : Fin 3, Mtri i j = trianglePrismCoxeterMatrix n i.castSucc j.castSucc := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Mtri, TauCeti.TriangleGroup.triangleSixMulMatrix_def,
        TauCeti.TriangleGroup.triangleCoxeterMatrix_def, trianglePrismCoxeterMatrix_def]
  have hrange : (csTri.parabolicHom csP hmatch).range = csP.parabolic J := by
    rw [csTri.range_parabolicHom hmatch]
    congr 1; ext i; fin_cases i <;> simp [J]
  let e : csP.parabolic J ≃* Mtri.Group :=
    ((MonoidHom.ofInjective (csTri.parabolicHom_injective hmatch)).trans
      (MulEquiv.subgroupCongr hrange)).symm
  have hcov :=
    csP.index_comap_parabolicRetraction_triangleDegTwelve_inf_evenLengthSubgroup hEven hcompl n e
  refine ⟨inferInstance, hobs, hEven, csP.parabolicRetraction_surjective hEven,
    csP.parabolicRetraction_simple_of_notMem hEven (by simp [J]), _,
    hcov.1, hcov.2.1, hcov.2.2.2.2.1, hcov.2.2.2.2.2⟩

end Witnesses

end CoxeterSystem

end
