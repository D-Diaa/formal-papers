module

public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Grading

/-!
# Canonical `ℤ`-Gradings and Homogeneous Normal-Form Spanning on Leavitt Path Algebras

This module constructs the canonical `ℤ`-grading on the universal Leavitt path algebra
`Quiver.LeavittPathAlgebra k V` induced by the signed arrow weight on the doubled quiver
`Quiver.Symmetrify V`, establishes homogeneity of the Cuntz–Krieger relators and ideal, and proves
homogeneous normal-form spanning and involution degree reversal across all graded components:

1. **Signed arrow weight and homogeneity of Cuntz–Krieger relations (`namespace Quiver`)**:
   `Quiver.signedArrowWeight`, `Quiver.cuntzKriegerRelatorSet_subset_gradeBy_zero`, and
   `Quiver.isHomogeneous_cuntzKriegerIdeal`.
2. **Induced internal `ℤ`-grading and homogeneous normal-form spanning
   (`namespace Quiver.LeavittPathAlgebra`)**: `grade`, `grade_eq_map_mkAlgHom`, `mem_grade_iff`,
   `isInternal_grade`, `gradedAlgebra`, `one_mem_grade_zero`, `mul_mem_grade`,
   `vertex_mem_grade_zero`, `arrow_mem_grade_one`, `ghostArrow_mem_grade_neg_one`,
   `realPath_mem_grade`, `ghostPath_mem_grade`, `normalFormMonomial_mem_grade`,
   `grade_eq_span_normalForm`, `invol_mem_grade_iff`, and `map_invol_grade`.
3. **Concrete nontrivial grading witnesses on `Quiver.OrientedA2` over `ℤ`**:
   `arrow_orientedA2_mem_grade_one_int`, `arrow_orientedA2_notMem_grade_zero_int`, and
   `exists_mem_grade_one_and_notMem_grade_zero_int`.

## Main declarations

* `Quiver.signedArrowWeight`, `Quiver.cuntzKriegerRelatorSet_subset_gradeBy_zero`,
  `Quiver.isHomogeneous_cuntzKriegerIdeal`.
* `Quiver.LeavittPathAlgebra.grade`, `Quiver.LeavittPathAlgebra.grade_eq_map_mkAlgHom`,
  `Quiver.LeavittPathAlgebra.mem_grade_iff`, `Quiver.LeavittPathAlgebra.isInternal_grade`,
  `Quiver.LeavittPathAlgebra.gradedAlgebra`, `Quiver.LeavittPathAlgebra.one_mem_grade_zero`,
  `Quiver.LeavittPathAlgebra.mul_mem_grade`, `Quiver.LeavittPathAlgebra.vertex_mem_grade_zero`,
  `Quiver.LeavittPathAlgebra.arrow_mem_grade_one`,
  `Quiver.LeavittPathAlgebra.ghostArrow_mem_grade_neg_one`,
  `Quiver.LeavittPathAlgebra.realPath_mem_grade`,
  `Quiver.LeavittPathAlgebra.ghostPath_mem_grade`,
  `Quiver.LeavittPathAlgebra.normalFormMonomial_mem_grade`,
  `Quiver.LeavittPathAlgebra.grade_eq_span_normalForm`,
  `Quiver.LeavittPathAlgebra.invol_mem_grade_iff`,
  `Quiver.LeavittPathAlgebra.map_invol_grade`.
* `Quiver.LeavittPathAlgebra.arrow_orientedA2_mem_grade_one_int`,
  `Quiver.LeavittPathAlgebra.arrow_orientedA2_notMem_grade_zero_int`,
  `Quiver.LeavittPathAlgebra.exists_mem_grade_one_and_notMem_grade_zero_int`.
-/

public section

universe u v w

namespace Quiver

/-! ### 1. Signed arrow weight and homogeneity of the Cuntz–Krieger ideal -/

section SignedArrowWeight

variable {V : Type u} [Quiver.{v} V]

/-- The **signed arrow weight** on the doubled quiver `Quiver.Symmetrify V`, assigning `1 : ℤ` to
every real arrow `Sum.inl e` (`Symmetrify.of.map e`) and `-1 : ℤ` to every formal reverse arrow
`Sum.inr e` (`Quiver.reverse (Symmetrify.of.map e)`). -/
def signedArrowWeight {x y : Symmetrify V} (b : x ⟶ y) : ℤ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) b

/-- Definitional unfolding of `Quiver.signedArrowWeight`. -/
theorem signedArrowWeight_def {x y : Symmetrify V} (b : x ⟶ y) :
    signedArrowWeight b = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) b := by rfl

/-- Real arrows `Sum.inl e` have signed arrow weight `1`. -/
@[simp, grind =]
theorem signedArrowWeight_inl {u v : V} (e : u ⟶ v) :
    signedArrowWeight (Sum.inl e : Symmetrify.of.obj u ⟶ Symmetrify.of.obj v) = 1 := by rfl

/-- Formal reverse arrows `Sum.inr e` have signed arrow weight `-1`. -/
@[simp, grind =]
theorem signedArrowWeight_inr {u v : V} (e : v ⟶ u) :
    signedArrowWeight (Sum.inr e : Symmetrify.of.obj u ⟶ Symmetrify.of.obj v) = -1 := by rfl

/-- Swapping the direction of a doubled arrow negates its signed arrow weight. -/
@[simp, grind =]
theorem signedArrowWeight_swap {x y : Symmetrify V} (b : x ⟶ y) :
    signedArrowWeight (x := y) (y := x) (Sum.swap b) = -signedArrowWeight b := by
  rcases b with _ | _ <;> simp [signedArrowWeight]

/-- Real arrows `Symmetrify.of.map e` carry signed arrow weight `1`. Not tagged `@[simp]` because
`Quiver.Symmetrify.of_map` already rewrites `Symmetrify.of.map e` to `Sum.inl e`, which simplifies
via `signedArrowWeight_inl`. -/
@[grind =]
theorem signedArrowWeight_of_map {u v : V} (e : u ⟶ v) :
    signedArrowWeight (Symmetrify.of.map e) = 1 := by rfl

/-- Formal reverse arrows `Quiver.reverse (Symmetrify.of.map e)` carry signed arrow weight `-1`.
Not tagged `@[simp]` because `Quiver.symmetrify_reverse` already rewrites `Quiver.reverse` to
`Sum.swap`, which simplifies via `signedArrowWeight_swap`. -/
@[grind =]
theorem signedArrowWeight_reverse_of_map {u v : V} (e : u ⟶ v) :
    signedArrowWeight (Quiver.reverse (Symmetrify.of.map e)) = -1 := by rfl

/-- Reversing any doubled arrow negates its signed arrow weight. -/
@[grind =]
theorem signedArrowWeight_reverse {x y : Symmetrify V} (b : x ⟶ y) :
    signedArrowWeight (Quiver.reverse b) = -signedArrowWeight b :=
  signedArrowWeight_swap b

end SignedArrowWeight

section RelatorHomogeneity

variable (k : Type w) [Ring k] {V : Type u} [Quiver.{v} V]

/-- Every doubled vertex idempotent has signed arrow weight `0`. -/
theorem doubledVertexIdempotent_mem_gradeBy_signedArrowWeight_zero (u : V) :
    TauCeti.doubledVertexIdempotent k u ∈
      TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 := by
  rw [TauCeti.doubledVertexIdempotent_def]
  exact TauCeti.PathAlgebra.vertexIdempotent_mem_gradeBy_zero _ _

/-- Every head-backtrack element `e e*` has signed arrow weight `0`. -/
theorem headBacktrackElem_mem_gradeBy_signedArrowWeight_zero {u v : V} (e : u ⟶ v) :
    TauCeti.headBacktrackElem k e ∈
      TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 := by
  rw [TauCeti.headBacktrackElem_def]
  refine TauCeti.PathAlgebra.ofPath_mem_gradeBy_of_addWeight ?_
  simp only [Path.addWeight_comp, Hom.toPath, Path.addWeight_cons, Path.addWeight_nil, zero_add,
    signedArrowWeight_of_map, signedArrowWeight_reverse_of_map]
  omega

/-- Every tail-backtrack element `e* e` has signed arrow weight `0`. -/
theorem tailBacktrackElem_mem_gradeBy_signedArrowWeight_zero {u v : V} (e : u ⟶ v) :
    TauCeti.tailBacktrackElem k e ∈
      TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 := by
  rw [TauCeti.tailBacktrackElem_def]
  refine TauCeti.PathAlgebra.ofPath_mem_gradeBy_of_addWeight ?_
  simp only [Path.addWeight_comp, Hom.toPath, Path.addWeight_cons, Path.addWeight_nil, zero_add,
    signedArrowWeight_of_map, signedArrowWeight_reverse_of_map]
  omega

private theorem crossArrow_mem_gradeBy_signedArrowWeight_zero {u v₁ v₂ : V}
    (e : u ⟶ v₁) (f : u ⟶ v₂) :
    TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
      TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f)) ∈
      TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 := by
  rw [TauCeti.PathAlgebra.ofArrow_eq_ofPath, TauCeti.PathAlgebra.ofArrow_eq_ofPath]
  have h := TauCeti.PathAlgebra.ofPath_mul_ofPath_mem_gradeBy (k := k)
    (wt := signedArrowWeight (V := V))
    ⟨_, _, (Symmetrify.of.map e).toPath⟩
    ⟨_, _, (Quiver.reverse (Symmetrify.of.map f)).toPath⟩
  have hwt : ((Symmetrify.of.map e).toPath.addWeight (signedArrowWeight (V := V)) +
      (Quiver.reverse (Symmetrify.of.map f)).toPath.addWeight (signedArrowWeight (V := V))) =
      0 := by
    simp only [Hom.toPath, Path.addWeight_cons, Path.addWeight_nil, zero_add,
      signedArrowWeight_of_map, signedArrowWeight_reverse_of_map]
    omega
  exact hwt ▸ h

variable (V) in
/-- Every defining generator of `cuntzKriegerRelatorSet k V` lies in the degree-`0` piece
`TauCeti.PathAlgebra.gradeBy k signedArrowWeight 0` of the doubled path algebra. -/
theorem cuntzKriegerRelatorSet_subset_gradeBy_zero :
    cuntzKriegerRelatorSet k V ⊆
      (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 :
        Set (TauCeti.pathAlgebra k (Symmetrify V))) := by
  rw [cuntzKriegerRelatorSet_subset_iff]
  refine ⟨fun e ↦ Submodule.sub_mem _ (headBacktrackElem_mem_gradeBy_signedArrowWeight_zero k e)
    (doubledVertexIdempotent_mem_gradeBy_signedArrowWeight_zero k _),
    fun e f _ ↦ crossArrow_mem_gradeBy_signedArrowWeight_zero k e f,
    fun {u} hu ↦ ?_⟩
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  rw [finsum_eq_sum_of_fintype]
  exact Submodule.sub_mem _ (doubledVertexIdempotent_mem_gradeBy_signedArrowWeight_zero k u)
    (Submodule.sum_mem _ fun x _ ↦ tailBacktrackElem_mem_gradeBy_signedArrowWeight_zero k x.2)

/-- Any element of `cuntzKriegerRelatorSet k V` lies in the degree-`0` signed-weight piece of the
doubled path algebra. -/
theorem mem_gradeBy_zero_of_mem_cuntzKriegerRelatorSet {r : TauCeti.pathAlgebra k (Symmetrify V)}
    (hr : r ∈ cuntzKriegerRelatorSet k V) :
    r ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) 0 :=
  cuntzKriegerRelatorSet_subset_gradeBy_zero k V hr

end RelatorHomogeneity

section IdealHomogeneity

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] [Finite V]

/-- **Homogeneity of the Cuntz–Krieger ideal**: `(cuntzKriegerIdeal k V).asIdeal` is homogeneous
with respect to the signed-arrow-weight `ℤ`-grading on `TauCeti.pathAlgebra k (Symmetrify V)`. -/
theorem isHomogeneous_cuntzKriegerIdeal :
    (cuntzKriegerIdeal k V).asIdeal.IsHomogeneous
      (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V))) := by
  rw [cuntzKriegerIdeal_eq_span]
  exact TwoSidedIdeal.homogeneous_span _ fun r hr ↦
    ⟨0, cuntzKriegerRelatorSet_subset_gradeBy_zero k V hr⟩

end IdealHomogeneity

/-! ### 2. Induced internal `ℤ`-grading and homogeneous normal-form spanning -/

namespace LeavittPathAlgebra

section Grading

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] [Finite V]

/-- The **degree-`n` homogeneous component** `L_k(V)_n` of `LeavittPathAlgebra k V` (`n : ℤ`),
defined by descending `TauCeti.PathAlgebra.gradeBy k signedArrowWeight n` modulo
`(cuntzKriegerIdeal k V).asIdeal`. -/
noncomputable def grade (n : ℤ) : Submodule k (LeavittPathAlgebra k V) :=
  TauCeti.GradedAlgebra.quotientPiece
    (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)))
    (cuntzKriegerIdeal k V).asIdeal n

/-- Definitional unfolding of `LeavittPathAlgebra.grade`. -/
theorem grade_def (n : ℤ) :
    grade k V n = TauCeti.GradedAlgebra.quotientPiece
      (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)))
      (cuntzKriegerIdeal k V).asIdeal n := by rfl

/-- `grade k V n` is the `k`-submodule image of `gradeBy k signedArrowWeight n` under the canonical
quotient `k`-algebra homomorphism `mkAlgHom k V`. -/
theorem grade_eq_map_mkAlgHom (n : ℤ) :
    grade k V n =
      (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n).map
        (mkAlgHom k V).toLinearMap := by
  rw [grade_def, TauCeti.GradedAlgebra.quotientPiece_def, mkAlgHom_def]

/-- An element `x` lies in `grade k V n` if and only if it lifts to a degree-`n` homogeneous element
of the doubled path algebra. -/
@[simp, grind =]
theorem mem_grade_iff {n : ℤ} {x : LeavittPathAlgebra k V} :
    x ∈ grade k V n ↔
      ∃ y ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n,
        mkAlgHom k V y = x := by
  rw [grade_eq_map_mkAlgHom, Submodule.mem_map]
  rfl

/-- The quotient image `mkAlgHom k V y` of a degree-`n` element `y` lies in `grade k V n`. -/
theorem mkAlgHom_mem_grade {n : ℤ} {y : TauCeti.pathAlgebra k (Symmetrify V)}
    (hy : y ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n) :
    mkAlgHom k V y ∈ grade k V n :=
  (mem_grade_iff k V).mpr ⟨y, hy, rfl⟩

/-- **Internal `ℤ`-direct-sum decomposition**: `LeavittPathAlgebra k V` is the internal direct sum
of its homogeneous components `(grade k V n)_{n : ℤ}`. -/
theorem isInternal_grade : DirectSum.IsInternal (grade k V) :=
  TauCeti.GradedAlgebra.isInternal_quotientPiece
    (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)))
    (cuntzKriegerIdeal k V).asIdeal (isHomogeneous_cuntzKriegerIdeal k V)

/-- **Canonical `ℤ`-graded `k`-algebra structure** on `LeavittPathAlgebra k V` with degree-`n`
piece `grade k V n`. Exposed as an `@[instance_reducible]` definition following `TauCeti`
convention so callers can activate it locally via `let _`. -/
@[instance_reducible]
noncomputable def gradedAlgebra : GradedAlgebra (grade k V) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)))
    (cuntzKriegerIdeal k V).asIdeal (isHomogeneous_cuntzKriegerIdeal k V)

/-- The multiplicative identity `1` of `LeavittPathAlgebra k V` is homogeneous of degree `0`. -/
theorem one_mem_grade_zero : (1 : LeavittPathAlgebra k V) ∈ grade k V 0 := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  exact SetLike.GradedOne.one_mem (A := grade k V)

/-- Multiplication in `LeavittPathAlgebra k V` adds `ℤ`-degrees. -/
theorem mul_mem_grade {m n : ℤ} {x y : LeavittPathAlgebra k V}
    (hx : x ∈ grade k V m) (hy : y ∈ grade k V n) :
    x * y ∈ grade k V (m + n) :=
  TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ hx hy

variable {V}

/-- Every vertex idempotent `vertex k u` belongs to `grade k V 0`. -/
theorem vertex_mem_grade_zero (u : V) : vertex k u ∈ grade k V 0 := by
  rw [vertex_def]
  exact mkAlgHom_mem_grade k V (doubledVertexIdempotent_mem_gradeBy_signedArrowWeight_zero k u)

/-- Every real arrow generator `arrow k e` belongs to `grade k V 1`. -/
theorem arrow_mem_grade_one {u v : V} (e : u ⟶ v) : arrow k e ∈ grade k V 1 := by
  rw [arrow_def]
  exact mkAlgHom_mem_grade k V (by
    simpa only [signedArrowWeight_of_map] using
      TauCeti.PathAlgebra.ofArrow_mem_gradeBy (k := k) (signedArrowWeight (V := V))
        (Symmetrify.of.map e))

/-- Every ghost arrow generator `ghostArrow k e` belongs to `grade k V (-1)`. -/
theorem ghostArrow_mem_grade_neg_one {u v : V} (e : u ⟶ v) :
    ghostArrow k e ∈ grade k V (-1) := by
  rw [ghostArrow_def]
  exact mkAlgHom_mem_grade k V (by
    simpa only [signedArrowWeight_reverse_of_map] using
      TauCeti.PathAlgebra.ofArrow_mem_gradeBy (k := k) (signedArrowWeight (V := V))
        (Quiver.reverse (Symmetrify.of.map e)))

/-- Real path evaluation `realPath k α` is homogeneous of degree `(α.length : ℤ)`. -/
theorem realPath_mem_grade {u w : V} (α : Path u w) :
    realPath k α ∈ grade k V (α.length : ℤ) := by
  induction α with
  | nil =>
    rw [realPath_nil, Path.length_nil, Nat.cast_zero]
    exact vertex_mem_grade_zero k u
  | cons α' e ih =>
    rw [realPath_cons, Path.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact mul_mem_grade k V (arrow_mem_grade_one k e) ih

/-- Ghost path evaluation `ghostPath k α` is homogeneous of degree `-(α.length : ℤ)`. -/
theorem ghostPath_mem_grade {u w : V} (α : Path u w) :
    ghostPath k α ∈ grade k V (-(α.length : ℤ)) := by
  induction α with
  | nil =>
    rw [ghostPath_nil, Path.length_nil, Nat.cast_zero, neg_zero]
    exact vertex_mem_grade_zero k u
  | cons α' e ih =>
    rw [ghostPath_cons, Path.length_cons, Nat.cast_add, Nat.cast_one, neg_add]
    exact mul_mem_grade k V ih (ghostArrow_mem_grade_neg_one k e)

/-- For any common-head pair of paths `α : Path u w` and `β : Path v w`, the normal-form monomial
`normalFormMonomial k α β = τ(β) * σ(α)` is homogeneous of degree
`(α.length : ℤ) - (β.length : ℤ)`. -/
theorem normalFormMonomial_mem_grade {u v w : V} (α : Path u w) (β : Path v w) :
    normalFormMonomial k α β ∈ grade k V ((α.length : ℤ) - (β.length : ℤ)) := by
  rw [normalFormMonomial_def, sub_eq_neg_add]
  exact mul_mem_grade k V (ghostPath_mem_grade k β) (realPath_mem_grade k α)

variable (V)

/-- **Homogeneous normal-form spanning**: for every `n : ℤ`, `grade k V n` is spanned over `k` by
the common-head normal-form monomials `normalFormMonomial k α β` of degree
`(α.length : ℤ) - (β.length : ℤ) = n`. -/
theorem grade_eq_span_normalForm (n : ℤ) :
    grade k V n = Submodule.span k
      {x | ∃ (u v w : V) (α : Path u w) (β : Path v w),
        (α.length : ℤ) - (β.length : ℤ) = n ∧ x = normalFormMonomial k α β} := by
  let S (m : ℤ) : Set (LeavittPathAlgebra k V) :=
    {x | ∃ (u v w : V) (α : Path u w) (β : Path v w),
      (α.length : ℤ) - (β.length : ℤ) = m ∧ x = normalFormMonomial k α β}
  refine le_antisymm ?_ ?_
  · let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    have hmem_span : ∀ w : LeavittPathAlgebra k V,
        w ∈ Submodule.span k (normalFormSet k V) →
        (DirectSum.decompose (grade k V) w n : LeavittPathAlgebra k V) ∈
          Submodule.span k (S n) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, v, w₀, α, β, rfl⟩ := (mem_normalFormSet_iff k).mp hx
        by_cases hdeg : (α.length : ℤ) - (β.length : ℤ) = n
        · rw [DirectSum.decompose_of_mem_same (grade k V)
            (hdeg ▸ normalFormMonomial_mem_grade k α β)]
          exact Submodule.subset_span ⟨u, v, w₀, α, β, hdeg, rfl⟩
        · rw [DirectSum.decompose_of_mem_ne (grade k V)
            (normalFormMonomial_mem_grade k α β) hdeg]
          exact Submodule.zero_mem _
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact Submodule.add_mem _ ihx ihy
      | smul r x _ ihx =>
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
        exact Submodule.smul_mem _ r ihx
    intro z hz
    have htop : z ∈ Submodule.span k (normalFormSet k V) := by
      rw [span_normalFormSet_eq_top]
      trivial
    have hproj : (DirectSum.decompose (grade k V) z n : LeavittPathAlgebra k V) = z :=
      DirectSum.decompose_of_mem_same (grade k V) hz
    simpa [hproj] using hmem_span z htop
  · rw [Submodule.span_le]
    rintro _ ⟨u, v, w, α, β, rfl, rfl⟩
    exact normalFormMonomial_mem_grade k α β

/-- The canonical `k`-linear involution `invol k V` maps `grade k V n` into `grade k V (-n)`. -/
theorem invol_mem_grade {n : ℤ} {x : LeavittPathAlgebra k V} (hx : x ∈ grade k V n) :
    invol k V x ∈ grade k V (-n) := by
  rw [grade_eq_span_normalForm] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, v, w, α, β, hdeg, rfl⟩ := hy
    rw [invol_normalFormMonomial]
    have hdeg' : (β.length : ℤ) - (α.length : ℤ) = -n := by omega
    exact hdeg' ▸ normalFormMonomial_mem_grade k β α
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
  | smul r y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ r ihy

/-- **Involution degree reversal**: `invol k V x ∈ grade k V (-n)` iff `x ∈ grade k V n`. Not
tagged `@[simp]` because `mem_grade_iff` already normalizes membership in `grade k V`. -/
@[grind =]
theorem invol_mem_grade_iff {n : ℤ} {x : LeavittPathAlgebra k V} :
    invol k V x ∈ grade k V (-n) ↔ x ∈ grade k V n :=
  ⟨fun h ↦ by simpa only [neg_neg, invol_invol] using invol_mem_grade k V h,
   invol_mem_grade k V⟩

/-- Applying the canonical involution `invol k V` to the submodule `grade k V n` yields
`grade k V (-n)`. -/
@[simp, grind =]
theorem map_invol_grade (n : ℤ) :
    (grade k V n).map (invol k V).toLinearMap = grade k V (-n) := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact invol_mem_grade k V hx
  · intro hy
    refine ⟨invol k V y, ?_, invol_invol k y⟩
    simpa only [neg_neg] using invol_mem_grade k V hy

end Grading

/-! ### 3. Concrete nontrivial grading witnesses on `Quiver.OrientedA2` -/

section OrientedA2GradingWitnesses

/-- Positive `ℤ`-grading witness on `OrientedA2`: `arrow ℤ OrientedA2.edge` lies in degree `1`. -/
theorem arrow_orientedA2_mem_grade_one_int :
    arrow ℤ OrientedA2.edge ∈ grade ℤ OrientedA2 1 :=
  arrow_mem_grade_one ℤ OrientedA2.edge

/-- Separating `ℤ`-grading witness on `OrientedA2`: `arrow ℤ OrientedA2.edge` does not lie in
degree `0`. -/
theorem arrow_orientedA2_notMem_grade_zero_int :
    arrow ℤ OrientedA2.edge ∉ grade ℤ OrientedA2 0 := by
  intro hmem
  have hdiag : ∀ z ∈ grade ℤ OrientedA2 0, orientedA2AlgEquiv ℤ z 1 0 = 0 := by
    intro z hz
    rw [grade_eq_span_normalForm] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, w, α, β, hdeg, rfl⟩ := hx
      rw [normalFormMonomial_def, map_mul]
      cases α with
      | nil =>
        cases β with
        | nil =>
          rw [ghostPath_nil, realPath_nil, ← map_mul, vertex_mul_self]
          fin_cases u
          · change orientedA2AlgEquiv ℤ (vertex ℤ OrientedA2.v₀) 1 0 = 0
            rw [orientedA2AlgEquiv_vertex_v₀]; simp
          · change orientedA2AlgEquiv ℤ (vertex ℤ OrientedA2.v₁) 1 0 = 0
            rw [orientedA2AlgEquiv_vertex_v₁]; simp
        | cons β' f =>
          cases f
          cases β' with
          | nil => simp at hdeg
          | cons _ g => cases g
      | cons α' e =>
        cases e
        cases α' with
        | nil =>
          cases β with
          | nil => simp at hdeg
          | cons β' f =>
            cases f
            cases β' with
            | nil =>
              rw [ghostPath_cons, ghostPath_nil, realPath_cons, realPath_nil,
                vertex_mul_ghostArrow, arrow_mul_vertex]
              change (orientedA2AlgEquiv ℤ (ghostArrow ℤ OrientedA2.edge) *
                orientedA2AlgEquiv ℤ (arrow ℤ OrientedA2.edge)) 1 0 = 0
              rw [orientedA2AlgEquiv_ghostArrow_edge, orientedA2AlgEquiv_arrow_edge,
                Matrix.single_mul_single_same, mul_one]
              simp
            | cons _ g => cases g
        | cons _ g => cases g
    | zero => rw [map_zero]; rfl
    | add x y _ _ ihx ihy => rw [map_add, Matrix.add_apply, ihx, ihy, add_zero]
    | smul r x _ ihx => rw [map_smul, Matrix.smul_apply, ihx, smul_zero]
  have h0 := hdiag (arrow ℤ OrientedA2.edge) hmem
  rw [orientedA2AlgEquiv_arrow_edge] at h0
  simp at h0

/-- Nontrivial separating existential witness for `LeavittPathAlgebra.grade` over `ℤ`. -/
theorem exists_mem_grade_one_and_notMem_grade_zero_int :
    ∃ x : LeavittPathAlgebra ℤ OrientedA2,
      x ∈ grade ℤ OrientedA2 1 ∧ x ∉ grade ℤ OrientedA2 0 :=
  ⟨arrow ℤ OrientedA2.edge, arrow_orientedA2_mem_grade_one_int,
    arrow_orientedA2_notMem_grade_zero_int⟩

end OrientedA2GradingWitnesses

end LeavittPathAlgebra

end Quiver
