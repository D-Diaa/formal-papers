module

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The Linear Kneser Theorem for Field Extensions

This module develops the multiplicative stabilizer subfield of a subspace in an arbitrary field
extension and proves the linear analogue of Kneser's theorem due to Hou, Leung, and Xiang and to
Eliahou, Kervaire, and Lecouvey under standard Lean axioms.

Given a field extension `L / K` and a `K`-subspace `W : Submodule K L`, its multiplicative
stabilizer `W.mulStabilizerField : IntermediateField K L` (with transparent compatibility alias
`W.mulStabilizer`) consists of all `K`-algebraic elements `x : L` satisfying `∀ w ∈ W, x * w ∈ W`.
Including algebraicity over `K` ensures closure under multiplicative inverses unconditionally for
every `W : Submodule K L`; whenever `W` is nonzero and finite-dimensional over `K`, every element
stabilizing `W` is automatically algebraic over `K`, so
`x ∈ W.mulStabilizerField ↔ ∀ w ∈ W, x * w ∈ W`, `W.mulStabilizerField` is finite-dimensional over
`K`, and `Module.finrank K W.mulStabilizerField` divides `Module.finrank K W`.

This intermediate-field stabilizer is mathematically distinct from the group-theoretic finite-subset
stabilizer `Finset.mulStabilizer` in `PaperLib.Combinatorics.Additive.Kneser` (which acts on
finite subsets of a group and returns a `Finset`); for finite field extensions `L / K` and nonzero
subspaces `W`, `Submodule.mem_mulStabilizerField_iff_mem_finset_mulStabilizer` shows that the units
in `W.mulStabilizerField` coincide with `Finset.mulStabilizer` of the nonzero elements of `W`.

When every `K`-algebraic element of `L` is separable over `K` (in particular whenever
`Algebra.IsSeparable K L` holds or `K` has characteristic zero), any nonzero finite-dimensional
`K`-subspaces `A, B : Submodule K L` satisfy
`Module.finrank K A + Module.finrank K B ≤
  Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizerField`.

## Main declarations

- `Submodule.mulStabilizerField` (compat alias `Submodule.mulStabilizer`): the multiplicative
  stabilizer intermediate field of `W : Submodule K L`.
- `Submodule.mem_mulStabilizer_iff_isAlgebraic`, `Submodule.mem_mulStabilizer_iff`: membership
  characterizations of `W.mulStabilizerField` in general and for nonzero finite-dimensional
  subspaces.
- `Submodule.finiteDimensional_mulStabilizer`, `Submodule.finrank_mulStabilizer_le`,
  `Submodule.finrank_mulStabilizer_pos`, `Submodule.finrank_mulStabilizer_dvd`:
  finite-dimensionality and dimension bounds for `W.mulStabilizerField`.
- `Submodule.mulStabilizer_toSubmodule_mul`, `Submodule.mul_mulStabilizer_toSubmodule`,
  `Submodule.mulStabilizer_smul`: stabilization identities and nonzero scaling invariance.
- `Submodule.mem_mulStabilizerField_iff_mem_finset_mulStabilizer`,
  `Submodule.card_finset_mulStabilizer_units_add_one`: comparison with `Finset.mulStabilizer` on
  finite field extensions.
- `Submodule.finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer`,
  `Submodule.finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer_of_isSeparable`,
  `Submodule.linear_kneser`, `Submodule.linear_kneser_int`: the linear Kneser theorem.
- `Submodule.exists_linear_kneser_tight_nontrivial_mulStabilizer`: concrete tightness and
  non-vacuity witness in a degree-`4` extension of `ℚ` with nontrivial `2`-dimensional stabilizer.
-/

public section

open scoped Pointwise IntermediateField Polynomial nonZeroDivisors

universe u v

namespace Submodule

/-! ### Multiplicative stabilizer intermediate field -/

section MulStabilizer

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private def mulEndSubalgebra (W : Submodule K L) : Subalgebra K L where
  carrier := { x : L | ∀ w ∈ W, x * w ∈ W }
  mul_mem' hx hy w hw := mul_assoc _ _ w ▸ hx _ (hy w hw)
  one_mem' w hw := by simpa using hw
  add_mem' hx hy w hw := add_mul _ _ w ▸ W.add_mem (hx w hw) (hy w hw)
  zero_mem' _ _ := by simp
  algebraMap_mem' r w hw := Algebra.smul_def r w ▸ W.smul_mem r hw

/-- The multiplicative stabilizer intermediate field of a `K`-subspace `W : Submodule K L`,
consisting of all `K`-algebraic elements `x : L` satisfying `∀ w ∈ W, x * w ∈ W`. When `W` is
nonzero and finite-dimensional over `K`, algebraicity over `K` is automatic.

Distinct from `Finset.mulStabilizer` in `PaperLib.Combinatorics.Additive.Kneser`, which computes
the finite left-translation stabilizer of a finite subset of a group; see
`Submodule.mem_mulStabilizerField_iff_mem_finset_mulStabilizer` for their agreement on units in a
finite field extension. -/
noncomputable def mulStabilizerField (W : Submodule K L) : IntermediateField K L :=
  Subalgebra.toIntermediateField ((algebraicClosure K L).toSubalgebra ⊓ mulEndSubalgebra W)
    fun x hx ↦ ⟨(algebraicClosure K L).inv_mem hx.1, by
      by_cases hx0 : x = 0
      · subst hx0; intro _ _; simp
      · have hx_alg : IsAlgebraic K x := mem_algebraicClosure_iff.mp hx.1
        have hadj : Algebra.adjoin K ({x} : Set L) ≤ mulEndSubalgebra W :=
          Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx.2)
        have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx_alg
        exact hadj (hsub ▸ (K⟮x⟯).inv_mem (IntermediateField.mem_adjoin_simple_self K x))⟩

/-- Transparent compatibility alias for `Submodule.mulStabilizerField`. Distinct from
`Finset.mulStabilizer` on finite subsets of groups. -/
noncomputable abbrev mulStabilizer (W : Submodule K L) : IntermediateField K L :=
  W.mulStabilizerField

/-- Membership in `W.mulStabilizerField` holds iff an element is algebraic over `K` and
stabilizes `W` under left multiplication. -/
theorem mem_mulStabilizer_iff_isAlgebraic {W : Submodule K L} {x : L} :
    x ∈ W.mulStabilizerField ↔ IsAlgebraic K x ∧ ∀ w ∈ W, x * w ∈ W := by
  change x ∈ (algebraicClosure K L).toSubalgebra ∧ x ∈ mulEndSubalgebra W ↔ _
  rw [IntermediateField.mem_toSubalgebra, mem_algebraicClosure_iff]
  rfl

/-- Multiplication by any element of `W.mulStabilizerField` preserves `W`. -/
theorem mul_mem_of_mem_mulStabilizer {W : Submodule K L} {x w : L}
    (hx : x ∈ W.mulStabilizerField) (hw : w ∈ W) : x * w ∈ W :=
  (mem_mulStabilizer_iff_isAlgebraic.mp hx).2 w hw

/-- Every element of `W.mulStabilizerField` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_mulStabilizer {W : Submodule K L} {x : L}
    (hx : x ∈ W.mulStabilizerField) : IsAlgebraic K x :=
  (mem_mulStabilizer_iff_isAlgebraic.mp hx).1

@[simp]
theorem mulStabilizer_bot : (⊥ : Submodule K L).mulStabilizerField = algebraicClosure K L := by
  ext x; simp [mem_mulStabilizer_iff_isAlgebraic, mem_algebraicClosure_iff]

@[simp]
theorem mulStabilizer_top : (⊤ : Submodule K L).mulStabilizerField = algebraicClosure K L := by
  ext x; simp [mem_mulStabilizer_iff_isAlgebraic, mem_algebraicClosure_iff]

private lemma isAlgebraic_of_forall_mul_mem {W : Submodule K L} [FiniteDimensional K W]
    (hW : W ≠ ⊥) {x : L} (hx : ∀ w ∈ W, x * w ∈ W) : IsAlgebraic K x := by
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := W.ne_bot_iff.mp hW
  have hadj : Algebra.adjoin K ({x} : Set L) ≤ mulEndSubalgebra W :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  let f : Algebra.adjoin K ({x} : Set L) →ₗ[K] W :=
    ((LinearMap.mulRight K w₀).comp (Algebra.adjoin K ({x} : Set L)).val.toLinearMap).codRestrict
      W fun y ↦ hadj y.2 w₀ hw₀_mem
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (mul_right_cancel₀ hw₀_ne (Subtype.ext_iff.mp h))
  have _ : FiniteDimensional K (Algebra.adjoin K ({x} : Set L)) :=
    Module.Finite.of_injective f hf_inj
  have hx_sub : IsAlgebraic K (⟨x, Algebra.self_mem_adjoin_singleton K x⟩ :
      Algebra.adjoin K ({x} : Set L)) := Algebra.IsAlgebraic.isAlgebraic _
  exact isAlgebraic_iff_isIntegral.mpr
    (hx_sub.isIntegral.map (Algebra.adjoin K ({x} : Set L)).val)

/-- For a nonzero finite-dimensional `K`-subspace `W` of `L`, an element `x : L` belongs to
`W.mulStabilizerField` if and only if `∀ w ∈ W, x * w ∈ W`. -/
theorem mem_mulStabilizer_iff {W : Submodule K L} [FiniteDimensional K W] (hW : W ≠ ⊥) {x : L} :
    x ∈ W.mulStabilizerField ↔ ∀ w ∈ W, x * w ∈ W :=
  ⟨fun hx ↦ (mem_mulStabilizer_iff_isAlgebraic.mp hx).2,
    fun hx ↦ mem_mulStabilizer_iff_isAlgebraic.mpr ⟨isAlgebraic_of_forall_mul_mem hW hx, hx⟩⟩

private noncomputable def mulStabilizerToSubmoduleLinear (W : Submodule K L) {w₀ : L}
    (hw₀ : w₀ ∈ W) : W.mulStabilizerField →ₗ[K] W :=
  ((LinearMap.mulRight K w₀).comp W.mulStabilizerField.val.toLinearMap).codRestrict W fun x ↦
    mul_mem_of_mem_mulStabilizer x.2 hw₀

private lemma mulStabilizerToSubmoduleLinear_injective (W : Submodule K L) {w₀ : L}
    (hw₀ : w₀ ∈ W) (hw₀_ne : w₀ ≠ 0) :
    Function.Injective (mulStabilizerToSubmoduleLinear W hw₀) :=
  fun _ _ h ↦ Subtype.ext (mul_right_cancel₀ hw₀_ne (Subtype.ext_iff.mp h))

/-- For a nonzero finite-dimensional `K`-subspace `W` of `L`, `W.mulStabilizerField` is
finite-dimensional over `K`. -/
theorem finiteDimensional_mulStabilizer {W : Submodule K L} [FiniteDimensional K W]
    (hW : W ≠ ⊥) : FiniteDimensional K W.mulStabilizerField := by
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := W.ne_bot_iff.mp hW
  exact Module.Finite.of_injective (mulStabilizerToSubmoduleLinear W hw₀_mem)
    (mulStabilizerToSubmoduleLinear_injective W hw₀_mem hw₀_ne)

/-- The `K`-dimension of `W.mulStabilizerField` is at most `Module.finrank K W` for any nonzero
finite-dimensional `K`-subspace `W`. -/
theorem finrank_mulStabilizer_le {W : Submodule K L} [FiniteDimensional K W] (hW : W ≠ ⊥) :
    Module.finrank K W.mulStabilizerField ≤ Module.finrank K W := by
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := W.ne_bot_iff.mp hW
  exact LinearMap.finrank_le_finrank_of_injective
    (mulStabilizerToSubmoduleLinear_injective W hw₀_mem hw₀_ne)

/-- The `K`-dimension of `W.mulStabilizerField` is positive for any nonzero finite-dimensional
`K`-subspace `W`. -/
theorem finrank_mulStabilizer_pos {W : Submodule K L} [FiniteDimensional K W] (hW : W ≠ ⊥) :
    0 < Module.finrank K W.mulStabilizerField := by
  have _ : FiniteDimensional K W.mulStabilizerField := finiteDimensional_mulStabilizer hW
  exact Module.finrank_pos

@[simp]
theorem mulStabilizer_toSubmodule_mul (W : Submodule K L) :
    W.mulStabilizerField.toSubmodule * W = W := by
  refine le_antisymm (Submodule.mul_le.mpr fun _ hx _ hw ↦
    mul_mem_of_mem_mulStabilizer hx hw) fun w hw ↦ ?_
  rw [← one_mul w]
  exact Submodule.mul_mem_mul W.mulStabilizerField.one_mem hw

@[simp]
theorem mul_mulStabilizer_toSubmodule (W : Submodule K L) :
    W * W.mulStabilizerField.toSubmodule = W := by
  rw [mul_comm, mulStabilizer_toSubmodule_mul]

private def liftSubmodule {F : IntermediateField K L} (W : Submodule K L)
    (hW : ∀ f ∈ F, ∀ w ∈ W, f * w ∈ W) : Submodule F L where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' f _ hw := hW f.1 f.2 _ hw

private lemma liftSubmodule_ne_bot {F : IntermediateField K L} {W : Submodule K L}
    {hW : ∀ f ∈ F, ∀ w ∈ W, f * w ∈ W} (hne : W ≠ ⊥) : liftSubmodule W hW ≠ ⊥ := by
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hne
  exact (liftSubmodule W hW).ne_bot_iff.mpr ⟨w, hw, hw0⟩

private lemma finiteDimensional_liftSubmodule {F : IntermediateField K L} (W : Submodule K L)
    [FiniteDimensional K W] (hW : ∀ f ∈ F, ∀ w ∈ W, f * w ∈ W) :
    FiniteDimensional F (liftSubmodule W hW) := by
  let e : (liftSubmodule W hW).restrictScalars K ≃ₗ[K] W := LinearEquiv.refl K W
  have _ : FiniteDimensional K (liftSubmodule W hW) := Module.Finite.equiv e.symm
  exact Module.Finite.right K F (liftSubmodule W hW)

private lemma finrank_mul_finrank_liftSubmodule {F : IntermediateField K L}
    [FiniteDimensional K F] (W : Submodule K L) [FiniteDimensional K W]
    (hW : ∀ f ∈ F, ∀ w ∈ W, f * w ∈ W) :
    Module.finrank K F * Module.finrank F (liftSubmodule W hW) = Module.finrank K W := by
  have _ : FiniteDimensional F (liftSubmodule W hW) := finiteDimensional_liftSubmodule W hW
  exact Module.finrank_mul_finrank K F (liftSubmodule W hW)

/-- For any finite-dimensional `K`-subspace `W : Submodule K L`,
`Module.finrank K W.mulStabilizerField` divides `Module.finrank K W`. -/
theorem finrank_mulStabilizer_dvd (W : Submodule K L) [FiniteDimensional K W] :
    Module.finrank K W.mulStabilizerField ∣ Module.finrank K W := by
  by_cases hW : W = ⊥
  · subst hW; simp
  · have _ : FiniteDimensional K W.mulStabilizerField := finiteDimensional_mulStabilizer hW
    exact ⟨Module.finrank W.mulStabilizerField
      (liftSubmodule W fun _ hf _ hw ↦ mul_mem_of_mem_mulStabilizer hf hw),
      (finrank_mul_finrank_liftSubmodule W _).symm⟩

/-- Scaling a `K`-subspace `W` by a nonzero element `c : L` preserves `mulStabilizerField`. -/
theorem mulStabilizer_smul {W : Submodule K L} {c : L} (hc : c ≠ 0) :
    (c • W).mulStabilizerField = W.mulStabilizerField := by
  ext x
  simp only [mem_mulStabilizer_iff_isAlgebraic, and_congr_right_iff]
  intro _
  constructor
  · intro hx w hw
    rcases (Submodule.mem_smul_pointwise_iff_exists (x * (c * w)) c W).mp
      (hx _ (Submodule.smul_mem_pointwise_smul w c W hw)) with ⟨w', hw', hw'_eq⟩
    have heq : c * w' = c * (x * w) := by
      calc c * w' = c • w' := rfl
        _ = x * (c * w) := hw'_eq
        _ = c * (x * w) := by ring
    exact (mul_left_cancel₀ hc heq) ▸ hw'
  · intro hx z hz
    rcases (Submodule.mem_smul_pointwise_iff_exists z c W).mp hz with ⟨w, hw, rfl⟩
    have hxw := Submodule.smul_mem_pointwise_smul (x * w) c W (hx w hw)
    have heq : c • (x * w) = x * (c • w) := mul_left_comm c x w
    exact heq ▸ hxw

private lemma mul_ne_bot_of_ne_bot {A B : Submodule K L} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    A * B ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := A.ne_bot_iff.mp hA
  obtain ⟨b, hb, hb0⟩ := B.ne_bot_iff.mp hB
  exact (A * B).ne_bot_iff.mpr ⟨a * b, Submodule.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩

private lemma finiteDimensional_mul (A B : Submodule K L)
    [FiniteDimensional K A] [FiniteDimensional K B] : FiniteDimensional K ↥(A * B) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹_›).mul (Module.Finite.iff_fg.mp ‹_›))

private noncomputable def smulLinearEquiv (W : Submodule K L) {c : L} (hc : c ≠ 0) :
    W ≃ₗ[K] ↥(c • W) :=
  W.equivMapOfInjective (DistribSMul.toLinearMap K L c) fun _ _ h ↦ mul_left_cancel₀ hc h

private lemma finiteDimensional_pointwise_smul (W : Submodule K L) [FiniteDimensional K W]
    {c : L} (hc : c ≠ 0) : FiniteDimensional K ↥(c • W) :=
  Module.Finite.equiv (smulLinearEquiv W hc)

private lemma finrank_pointwise_smul (W : Submodule K L) {c : L} (hc : c ≠ 0) :
    Module.finrank K ↥(c • W) = Module.finrank K W :=
  (smulLinearEquiv W hc).symm.finrank_eq

private lemma mul_pointwise_smul (A B : Submodule K L) (c : L) : A * (c • B) = c • (A * B) := by
  refine le_antisymm (Submodule.mul_le.mpr fun a ha z hz ↦ ?_) fun z hz ↦ ?_
  · rcases (Submodule.mem_smul_pointwise_iff_exists z c B).mp hz with ⟨b, hb, rfl⟩
    have hab := Submodule.smul_mem_pointwise_smul (a * b) c (A * B) (Submodule.mul_mem_mul ha hb)
    have heq : c • (a * b) = a * (c • b) := mul_left_comm c a b
    exact heq ▸ hab
  · rcases (Submodule.mem_smul_pointwise_iff_exists z c (A * B)).mp hz with ⟨u, hu, rfl⟩
    refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_) fun x y hx hy ↦ ?_
    · have heq : a * (c • b) = c • (a * b) := (mul_left_comm c a b).symm
      exact heq ▸ Submodule.mul_mem_mul ha (Submodule.smul_mem_pointwise_smul b c B hb)
    · have heq : c • (x + y) = c • x + c • y := smul_add c x y
      exact heq ▸ (A * (c • B)).add_mem hx hy

private lemma finrank_le_finrank_mul_right {A B : Submodule K L} [FiniteDimensional K ↥(A * B)]
    (hB : B ≠ ⊥) : Module.finrank K A ≤ Module.finrank K ↥(A * B) := by
  obtain ⟨b₀, hb₀, hb₀_ne⟩ := B.ne_bot_iff.mp hB
  let f : A →ₗ[K] ↥(A * B) :=
    ((LinearMap.mulRight K b₀).comp A.subtype).codRestrict (A * B) fun a ↦
      Submodule.mul_mem_mul a.2 hb₀
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ h ↦
    Subtype.ext (mul_right_cancel₀ hb₀_ne (Subtype.ext_iff.mp h))

private lemma finrank_le_finrank_mul_left {A B : Submodule K L} [FiniteDimensional K ↥(A * B)]
    (hA : A ≠ ⊥) : Module.finrank K B ≤ Module.finrank K ↥(A * B) := by
  rw [mul_comm] at *; exact finrank_le_finrank_mul_right hA

end MulStabilizer

/-! ### Part 1: Infinite base fields -/

section InfiniteField

private lemma finite_subfields_le_submodule {K L : Type v} [Field K] [Field L] [Algebra K L]
    (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    (B : Submodule K L) [FiniteDimensional K B] :
    Finite { F : IntermediateField K L //
      ⊥ < F ∧ FiniteDimensional K F ∧ F.toSubmodule ≤ B } := by
  let E : IntermediateField K L := algebraicClosure K L
  let B_alg : Submodule K E := B.comap E.val.toLinearMap
  let f_alg : B_alg →ₗ[K] B := (E.val.toLinearMap.comp B_alg.subtype).codRestrict B fun x ↦ x.2
  have hf_inj : Function.Injective f_alg := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congr_arg (fun z : B ↦ (z : L)) h))
  have _ : FiniteDimensional K B_alg := Module.Finite.of_injective f_alg hf_inj
  let b_alg := Module.finBasis K B_alg
  let S : Set L := Set.range fun i ↦ ((b_alg i : B_alg) : E).1
  have _ : Finite S := Set.finite_range _
  have hS_int : ∀ z ∈ S, IsIntegral K z := by
    rintro _ ⟨i, rfl⟩; exact mem_algebraicClosure_iff'.mp ((b_alg i : B_alg) : E).2
  let M : IntermediateField K L := IntermediateField.adjoin K S
  have _ : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin hS_int
  have _ : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M
  have _ : Algebra.IsSeparable K M := ⟨fun x ↦ by
    have hx_alg : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
    have hxL : IsAlgebraic K x.1 := isAlgebraic_iff_isIntegral.mpr (hx_alg.isIntegral.map M.val)
    change (minpoly K x).Separable
    rw [← minpoly.algHom_eq M.val M.val.injective x]
    exact hsep x.1 hxL⟩
  have _ : Finite (IntermediateField K M) :=
    Field.finite_intermediateField_of_exists_primitive_element K M
      (Field.exists_primitive_element K M)
  have hle_M : ∀ (F : IntermediateField K L),
      FiniteDimensional K F → F.toSubmodule ≤ B → F ≤ M := by
    intro F _ hFB x hxF
    have hx_alg : IsAlgebraic K (⟨x, hxF⟩ : F) := Algebra.IsAlgebraic.isAlgebraic _
    let u : B_alg := ⟨⟨x, mem_algebraicClosure_iff'.mpr (hx_alg.isIntegral.map F.val)⟩, hFB hxF⟩
    have hrepr : ((∑ i, (b_alg.repr u i) • b_alg i : B_alg) : E).1 = x :=
      congr_arg (fun y : B_alg ↦ y.1.1) (b_alg.sum_repr u)
    have hsum : ((∑ i, (b_alg.repr u i) • b_alg i : B_alg) : E).1 =
        ∑ i, (b_alg.repr u i) • ((b_alg i : B_alg) : E).1 :=
      map_sum (E.val.toLinearMap.comp B_alg.subtype) _ _
    rw [← hrepr, hsum]
    exact M.toSubmodule.sum_mem fun i _ ↦
      M.toSubmodule.smul_mem _ (IntermediateField.subset_adjoin K S ⟨i, rfl⟩)
  refine Finite.of_injective (fun F ↦ F.1.comap M.val) fun F₁ F₂ h_eq ↦ ?_
  have h_eq' : F₁.1.comap M.val = F₂.1.comap M.val := h_eq
  ext x
  exact ⟨fun hx ↦ by
    have hmem : (⟨x, hle_M F₁.1 F₁.2.2.1 F₁.2.2.2 hx⟩ : M) ∈ F₁.1.comap M.val := hx
    rwa [h_eq'] at hmem, fun hx ↦ by
    have hmem : (⟨x, hle_M F₂.1 F₂.2.2.1 F₂.2.2.2 hx⟩ : M) ∈ F₂.1.comap M.val := hx
    rwa [← h_eq'] at hmem⟩

private lemma tower_step_of_gt_one {K L : Type v} [Field K] [Infinite K] [Field L] [Algebra K L]
    (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) {m₁ : ℕ} (hm₁ : Module.finrank K ↥(A * B) = m₁)
    (hH_gt : 1 < Module.finrank K (A * B).mulStabilizerField)
    (ih₁ : ∀ m₁' < m₁, ∀ {K' L' : Type v} [Field K'] [Infinite K'] [Field L'] [Algebra K' L'],
      (∀ x : L', IsAlgebraic K' x → IsSeparable K' x) →
      ∀ {A' B' : Submodule K' L'} [FiniteDimensional K' A'] [FiniteDimensional K' B'],
      A' ≠ ⊥ → B' ≠ ⊥ → Module.finrank K' ↥(A' * B') = m₁' →
      Module.finrank K' A' + Module.finrank K' B' ≤
        Module.finrank K' ↥(A' * B') + Module.finrank K' (A' * B').mulStabilizerField) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizerField := by
  have hAB : A * B ≠ ⊥ := mul_ne_bot_of_ne_bot hA hB
  have _ : Nontrivial ↥(A * B) := Submodule.nontrivial_iff_ne_bot.mpr hAB
  have _ : FiniteDimensional K ↥(A * B) := finiteDimensional_mul A B
  have hm₁_pos : 0 < m₁ := hm₁ ▸ Module.finrank_pos
  let H : IntermediateField K L := (A * B).mulStabilizerField
  have _ : FiniteDimensional K H := finiteDimensional_mulStabilizer hAB
  have _ : Infinite H := Infinite.of_injective _ (algebraMap K H).injective
  have _ : Algebra.IsIntegral K H := Algebra.IsIntegral.of_finite K H
  have hsep_H : ∀ x : L, IsAlgebraic H x → IsSeparable H x := fun x hx ↦
    IsSeparable.tower_top H (hsep x (isAlgebraic_iff_isIntegral.mpr
      (isIntegral_trans (R := K) (A := H) x (isAlgebraic_iff_isIntegral.mp hx))))
  have hHH_mul : H.toSubmodule * H.toSubmodule = H.toSubmodule := by
    refine le_antisymm (Submodule.mul_le.mpr fun _ hx _ hy ↦ H.mul_mem hx hy) fun x hx ↦ ?_
    rw [← one_mul x]
    exact Submodule.mul_mem_mul H.one_mem hx
  have h_closed : ∀ (W : Submodule K L), ∀ f ∈ H, ∀ w ∈ H.toSubmodule * W,
      f * w ∈ H.toSubmodule * W := fun W f hf _ hw ↦ by
    rw [← hHH_mul, mul_assoc]
    exact Submodule.mul_mem_mul hf hw
  have hAB_closed : ∀ f ∈ H, ∀ w ∈ A * B, f * w ∈ A * B :=
    fun _ hf _ hw ↦ mul_mem_of_mem_mulStabilizer hf hw
  have _ : FiniteDimensional K ↥(H.toSubmodule * A) := finiteDimensional_mul H.toSubmodule A
  have _ : FiniteDimensional K ↥(H.toSubmodule * B) := finiteDimensional_mul H.toSubmodule B
  let A_H : Submodule H L := liftSubmodule (H.toSubmodule * A) (h_closed A)
  let B_H : Submodule H L := liftSubmodule (H.toSubmodule * B) (h_closed B)
  let AB_H : Submodule H L := liftSubmodule (A * B) hAB_closed
  have _ : FiniteDimensional H A_H := finiteDimensional_liftSubmodule _ (h_closed A)
  have _ : FiniteDimensional H B_H := finiteDimensional_liftSubmodule _ (h_closed B)
  have h_le_H : ∀ W : Submodule K L, W ≤ H.toSubmodule * W := fun W w hw ↦
    one_mul w ▸ Submodule.mul_mem_mul H.one_mem hw
  have hAH_ne : A_H ≠ ⊥ := liftSubmodule_ne_bot (ne_bot_of_le_ne_bot hA (h_le_H A))
  have hBH_ne : B_H ≠ ⊥ := liftSubmodule_ne_bot (ne_bot_of_le_ne_bot hB (h_le_H B))
  have hprod_H : A_H * B_H = AB_H := by
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y hy ↦ ?_) fun z hz ↦
      Submodule.mul_induction_on hz
        (fun a ha b hb ↦ Submodule.mul_mem_mul (h_le_H A ha) (h_le_H B hb))
        (fun _ _ hx hy ↦ (A_H * B_H).add_mem hx hy)
    change x * y ∈ A * B
    have h_eq : (H.toSubmodule * A) * (H.toSubmodule * B) = A * B := by
      calc (H.toSubmodule * A) * (H.toSubmodule * B)
          = H.toSubmodule * (H.toSubmodule * (A * B)) := by
            rw [mul_assoc, ← mul_assoc A, mul_comm A, mul_assoc]
        _ = A * B := by rw [mulStabilizer_toSubmodule_mul, mulStabilizer_toSubmodule_mul]
    exact h_eq ▸ Submodule.mul_mem_mul hx hy
  have hdim_AB : Module.finrank K H * Module.finrank H AB_H = m₁ :=
    (finrank_mul_finrank_liftSubmodule (A * B) hAB_closed).trans hm₁
  have hm₁'_pos : 0 < Module.finrank H AB_H :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdim_AB; omega
  have hm₁'_lt : Module.finrank H ↥(A_H * B_H) < m₁ := by rw [hprod_H]; nlinarith
  have hstab_H : (A_H * B_H).mulStabilizerField = ⊥ := by
    rw [eq_bot_iff]
    refine fun x hx ↦ ⟨⟨x, (mem_mulStabilizer_iff hAB).mpr fun w hw ↦ ?_⟩, rfl⟩
    have hmem : x * w ∈ A_H * B_H := mul_mem_of_mem_mulStabilizer hx (hprod_H ▸ hw)
    rw [hprod_H] at hmem
    exact hmem
  have h_ind := ih₁ _ hm₁'_lt hsep_H hAH_ne hBH_ne rfl
  rw [hstab_H, hprod_H, IntermediateField.finrank_bot] at h_ind
  have hdim_A : Module.finrank K A ≤ Module.finrank K H * Module.finrank H A_H :=
    (Submodule.finrank_mono (h_le_H A)).trans_eq
      (finrank_mul_finrank_liftSubmodule _ (h_closed A)).symm
  have hdim_B : Module.finrank K B ≤ Module.finrank K H * Module.finrank H B_H :=
    (Submodule.finrank_mono (h_le_H B)).trans_eq
      (finrank_mul_finrank_liftSubmodule _ (h_closed B)).symm
  rw [hm₁]; nlinarith

private lemma mem_of_forall_mul_mem_of_ih₂ {K L : Type v} [Field K] [Field L] [Algebra K L]
    {U V : Submodule K L} [FiniteDimensional K U] [FiniteDimensional K V]
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) {m₁ m₂ : ℕ}
    (hUV_dim : Module.finrank K ↥(U * V) = m₁)
    (hUV_stab : (U * V).mulStabilizerField = ⊥)
    (hm₂ : 2 * m₁ - (Module.finrank K U + Module.finrank K V) = m₂)
    (h_contra : m₁ + 1 < Module.finrank K U + Module.finrank K V)
    (ih : ∀ {U' : Submodule K L} [FiniteDimensional K U'], U' ≠ ⊥ →
      U' * V = U * V → 2 * m₁ - (Module.finrank K U' + Module.finrank K V) < m₂ →
      Module.finrank K U' + Module.finrank K V ≤
        Module.finrank K ↥(U' * V) + Module.finrank K (U' * V).mulStabilizerField)
    {x : L} (hx : ∀ v ∈ V, x * v ∈ U * V) : x ∈ U := by
  by_contra hxU
  let U' : Submodule K L := U ⊔ Submodule.span K {x}
  have _ : FiniteDimensional K U' := inferInstance
  have _ : FiniteDimensional K ↥(U * V) := finiteDimensional_mul U V
  have hU'_gt : Module.finrank K U < Module.finrank K U' :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h_eq ↦
      hxU (h_eq ▸ mem_sup_right (Submodule.mem_span_singleton_self x)))
  have hU'V : U' * V = U * V := by
    refine le_antisymm ?_ (mul_le_mul_left le_sup_left V)
    rw [Submodule.sup_mul, sup_le_iff]
    refine ⟨le_rfl, Submodule.mul_le.mpr fun u hu v hv ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    exact smul_mul_assoc c x v ▸ (U * V).smul_mem c (hx v hv)
  have _ : FiniteDimensional K ↥(U' * V) := finiteDimensional_mul U' V
  have hU'_le : Module.finrank K U' ≤ m₁ :=
    hUV_dim ▸ hU'V ▸ finrank_le_finrank_mul_right hV
  have hV_le : Module.finrank K V ≤ m₁ := hUV_dim ▸ finrank_le_finrank_mul_left hU
  have hm₂'_lt : 2 * m₁ - (Module.finrank K U' + Module.finrank K V) < m₂ := by
    dsimp only [U'] at *; omega
  have h_step := ih (ne_bot_of_le_ne_bot hU le_sup_left) hU'V hm₂'_lt
  rw [hU'V, hUV_dim, hUV_stab, IntermediateField.finrank_bot] at h_step
  dsimp only [U'] at hU'_gt h_step
  linarith [hU'_gt, h_step, h_contra]

private theorem linear_kneser_of_infinite_same_univ :
    ∀ (m₁ : ℕ) {K L : Type v} [Field K] [Infinite K] [Field L] [Algebra K L],
      (∀ x : L, IsAlgebraic K x → IsSeparable K x) →
      ∀ {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B],
      A ≠ ⊥ → B ≠ ⊥ →
      Module.finrank K ↥(A * B) = m₁ →
      Module.finrank K A + Module.finrank K B ≤
        Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizer := by
  intro m₁
  induction m₁ using Nat.strong_induction_on with
  | ind m₁ ih₁ =>
    intro K L _ _ _ _ hsep A_in B_in _ _ hA_in hB_in hm₁_in
    have h_m₂ : ∀ (m₂ m₃ : ℕ) {A B : Submodule K L}
        [FiniteDimensional K A] [FiniteDimensional K B] (hA : A ≠ ⊥) (hB : B ≠ ⊥),
        Module.finrank K ↥(A * B) = m₁ →
        2 * m₁ - (Module.finrank K A + Module.finrank K B) = m₂ →
        Module.finrank K B = m₃ →
        Module.finrank K A + Module.finrank K B ≤
          Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizer := by
      intro m₂
      induction m₂ using Nat.strong_induction_on with
      | ind m₂ ih₂ =>
        intro m₃
        induction m₃ using Nat.strong_induction_on with
        | ind m₃ ih₃ =>
          intro A B _ _ hA hB hm₁ hm₂ hm₃
          have hAB : A * B ≠ ⊥ := mul_ne_bot_of_ne_bot hA hB
          have _ : FiniteDimensional K ↥(A * B) := finiteDimensional_mul A B
          let H : IntermediateField K L := (A * B).mulStabilizer
          have _ : FiniteDimensional K H := finiteDimensional_mulStabilizer hAB
          have hH_pos : 0 < Module.finrank K H := finrank_mulStabilizer_pos hAB
          by_cases hH_gt : 1 < Module.finrank K H
          · exact tower_step_of_gt_one hsep hA hB hm₁ hH_gt ih₁
          · have hH_dim : Module.finrank K H = 1 := by omega
            have hH_bot_sub : (⊥ : IntermediateField K L).toSubmodule = H.toSubmodule :=
              Submodule.eq_of_le_of_finrank_eq
                (fun _ hx ↦ by
                  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
                  exact H.algebraMap_mem c)
                (IntermediateField.finrank_bot.trans hH_dim.symm)
            have hH_bot : H = ⊥ := IntermediateField.ext fun x ↦
              (Submodule.ext_iff.mp hH_bot_sub x).symm
            obtain ⟨b₀, hb₀_mem, hb₀_ne⟩ := B.ne_bot_iff.mp hB
            have hb₀_inv : b₀⁻¹ ≠ 0 := inv_ne_zero hb₀_ne
            let B₁ : Submodule K L := b₀⁻¹ • B
            have _ : FiniteDimensional K B₁ := finiteDimensional_pointwise_smul B hb₀_inv
            have h1_B₁ : (1 : L) ∈ B₁ := by
              simpa [inv_mul_cancel₀ hb₀_ne] using
                Submodule.smul_mem_pointwise_smul b₀ b₀⁻¹ B hb₀_mem
            have hB₁_ne : B₁ ≠ ⊥ := B₁.ne_bot_iff.mpr ⟨1, h1_B₁, one_ne_zero⟩
            have hB₁_dim : Module.finrank K B₁ = m₃ :=
              (finrank_pointwise_smul B hb₀_inv).trans hm₃
            have hAB₁_eq : A * B₁ = b₀⁻¹ • (A * B) := mul_pointwise_smul A B b₀⁻¹
            have _ : FiniteDimensional K ↥(A * B₁) := finiteDimensional_mul A B₁
            have hAB₁_dim : Module.finrank K ↥(A * B₁) = m₁ := by
              rw [hAB₁_eq, finrank_pointwise_smul (A * B) hb₀_inv, hm₁]
            have hAB₁_stab : (A * B₁).mulStabilizer = ⊥ := by
              rw [hAB₁_eq]
              change (b₀⁻¹ • (A * B)).mulStabilizerField = ⊥
              rw [mulStabilizer_smul hb₀_inv]; exact hH_bot
            have hm₂_B₁ : 2 * m₁ - (Module.finrank K A + Module.finrank K B₁) = m₂ := by
              rwa [hB₁_dim, ← hm₃]
            rw [hm₁, hH_dim, hm₃, ← hB₁_dim]
            by_contra! h_contra
            have hA_le_AB₁ : A ≤ A * B₁ := fun a ha ↦
              mul_one a ▸ Submodule.mul_mem_mul ha h1_B₁
            have hA_le_m₁ : Module.finrank K A ≤ m₁ :=
              hAB₁_dim ▸ Submodule.finrank_mono hA_le_AB₁
            have hB₁_ge_two : 2 ≤ Module.finrank K B₁ := by omega
            have hA_max : ∀ x : L, (∀ b ∈ B₁, x * b ∈ A * B₁) → x ∈ A := fun x hx ↦
              mem_of_forall_mul_mem_of_ih₂ hA hB₁_ne hAB₁_dim hAB₁_stab hm₂_B₁ h_contra
                (fun hU' hU'V hlt ↦ ih₂ _ hlt _ hU' hB₁_ne (hU'V.symm ▸ hAB₁_dim) rfl rfl) hx
            have hB₁_max : ∀ y : L, (∀ a ∈ A, a * y ∈ A * B₁) → y ∈ B₁ := fun y hy ↦
              mem_of_forall_mul_mem_of_ih₂ hB₁_ne hA
                (mul_comm B₁ A ▸ hAB₁_dim) (mul_comm B₁ A ▸ hAB₁_stab)
                (add_comm (Module.finrank K B₁) _ ▸ hm₂_B₁)
                (add_comm (Module.finrank K A) _ ▸ h_contra)
                (fun {B'} _ hB' hB'A hlt ↦ by
                  have hAB' : A * B' = A * B₁ := mul_comm A B' ▸ mul_comm A B₁ ▸ hB'A
                  have hlt' : 2 * m₁ - (Module.finrank K A + Module.finrank K B') < m₂ := by
                    rwa [add_comm]
                  have h_s := ih₂ _ hlt' _ hA hB' (hAB'.symm ▸ hAB₁_dim) rfl rfl
                  rw [add_comm (Module.finrank K B'), mul_comm B' A]
                  exact h_s)
                fun a ha ↦ by rw [mul_comm B₁ A, mul_comm y a]; exact hy a ha
            let A₀ : Submodule K L :=
              { carrier := { x : L | x ∈ A ∧ ∀ b ∈ B₁, x * b ∈ A }
                add_mem' := fun hx hy ↦ ⟨A.add_mem hx.1 hy.1, fun b hb ↦
                  add_mul _ _ b ▸ A.add_mem (hx.2 b hb) (hy.2 b hb)⟩
                zero_mem' := ⟨A.zero_mem, fun _ _ ↦ by simp⟩
                smul_mem' := fun c x hx ↦ ⟨A.smul_mem c hx.1, fun b hb ↦
                  smul_mul_assoc c x b ▸ A.smul_mem c (hx.2 b hb)⟩ }
            have hA₀_lt : A₀ < A := by
              refine lt_of_le_of_ne (fun _ hx ↦ hx.1) fun h_eq ↦ ?_
              have hAB₁_A : A * B₁ = A := le_antisymm
                (Submodule.mul_le.mpr fun a ha b hb ↦ (h_eq ▸ ha : a ∈ A₀).2 b hb) hA_le_AB₁
              have hB₁_bot : ∀ b ∈ B₁, b ∈ (⊥ : IntermediateField K L) := by
                intro b hb
                rw [← hAB₁_stab, mem_mulStabilizer_iff (mul_ne_bot_of_ne_bot hA hB₁_ne)]
                intro z hz; rw [hAB₁_A] at hz ⊢; rw [mul_comm]
                exact (h_eq ▸ hz : z ∈ A₀).2 b hb
              let f_bot : B₁ →ₗ[K] (⊥ : IntermediateField K L) :=
                { toFun := fun b ↦ ⟨b.1, hB₁_bot b.1 b.2⟩
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl }
              have hf_inj : Function.Injective f_bot := fun _ _ h ↦
                Subtype.ext (congr_arg (fun z : (⊥ : IntermediateField K L) ↦ (z : L)) h)
              have := (LinearMap.finrank_le_finrank_of_injective hf_inj).trans_eq
                IntermediateField.finrank_bot
              omega
            have hex_F : ∀ a ∈ A, a ∉ A₀ → ∃ F : IntermediateField K L,
                ⊥ < F ∧ FiniteDimensional K F ∧ F.toSubmodule ≤ B₁ ∧ ∀ f ∈ F, a * f ∈ A := by
              intro a ha ha₀
              have ha_ne : a ≠ 0 := fun h0 ↦ ha₀ (h0 ▸ A₀.zero_mem)
              have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha_ne
              let A' : Submodule K L := A ⊔ (a • B₁)
              let B_a : Submodule K L := B₁ ⊓ (a⁻¹ • A)
              have _ : FiniteDimensional K ↥(a • B₁) := finiteDimensional_pointwise_smul B₁ ha_ne
              have _ : FiniteDimensional K ↥(a⁻¹ • A) := finiteDimensional_pointwise_smul A ha_inv
              have _ : FiniteDimensional K A' := inferInstance
              have _ : FiniteDimensional K B_a := inferInstance
              have haBa_eq : a • B_a = A ⊓ (a • B₁) := by
                ext z; constructor
                · intro hz
                  rcases (Submodule.mem_smul_pointwise_iff_exists z a B_a).mp hz with
                    ⟨y, ⟨hyB, hyA⟩, rfl⟩
                  rcases (Submodule.mem_smul_pointwise_iff_exists y a⁻¹ A).mp hyA with
                    ⟨x, hxA, rfl⟩
                  refine ⟨?_, Submodule.smul_mem_pointwise_smul _ a B₁ hyB⟩
                  simpa [smul_eq_mul, mul_inv_cancel_left₀ ha_ne] using hxA
                · rintro ⟨hzA, hzB⟩
                  rcases (Submodule.mem_smul_pointwise_iff_exists z a B₁).mp hzB with
                    ⟨y, hyB, rfl⟩
                  refine Submodule.smul_mem_pointwise_smul y a B_a ⟨hyB, ?_⟩
                  have hzA' := Submodule.smul_mem_pointwise_smul (a • y) a⁻¹ A hzA
                  rwa [smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ ha_ne] at hzA'
              have hdim_sum : Module.finrank K A' + Module.finrank K B_a =
                  Module.finrank K A + Module.finrank K B₁ := by
                have hs := Submodule.finrank_sup_add_finrank_inf_eq A (a • B₁)
                rwa [← haBa_eq, finrank_pointwise_smul B_a ha_ne,
                  finrank_pointwise_smul B₁ ha_ne] at hs
              have h1_Ba : (1 : L) ∈ B_a := ⟨h1_B₁, by
                have ha' := Submodule.smul_mem_pointwise_smul a a⁻¹ A ha
                rwa [smul_eq_mul, inv_mul_cancel₀ ha_ne] at ha'⟩
              have hA'_ne : A' ≠ ⊥ := ne_bot_of_le_ne_bot hA le_sup_left
              have hBa_ne : B_a ≠ ⊥ := B_a.ne_bot_iff.mpr ⟨1, h1_Ba, one_ne_zero⟩
              have hBa_lt : B_a < B₁ := lt_of_le_of_ne inf_le_left fun h_eq ↦
                ha₀ ⟨ha, fun b hb ↦ by
                  rcases (Submodule.mem_smul_pointwise_iff_exists b a⁻¹ A).mp
                    (h_eq ▸ hb : b ∈ B_a).2 with ⟨x, hxA, rfl⟩
                  simpa [smul_eq_mul, mul_inv_cancel_left₀ ha_ne] using hxA⟩
              let S_a : Submodule K L := A' * B_a
              have _ : FiniteDimensional K ↥S_a := finiteDimensional_mul A' B_a
              have hSa_ne : S_a ≠ ⊥ := mul_ne_bot_of_ne_bot hA'_ne hBa_ne
              have hSa_le : S_a ≤ A * B₁ := by
                change (A ⊔ a • B₁) * B_a ≤ A * B₁
                rw [Submodule.sup_mul, sup_le_iff]
                refine ⟨Submodule.mul_le.mpr fun x hx y hy ↦ Submodule.mul_mem_mul hx hy.1,
                  Submodule.mul_le.mpr fun u hu v hv ↦ ?_⟩
                rcases (Submodule.mem_smul_pointwise_iff_exists u a B₁).mp hu with ⟨b₁, hb₁, rfl⟩
                rcases (Submodule.mem_smul_pointwise_iff_exists v a⁻¹ A).mp hv.2 with
                  ⟨x, hxA, rfl⟩
                have huv : (a • b₁) * (a⁻¹ • x) = x * b₁ := by
                  change (a * b₁) * (a⁻¹ * x) = x * b₁
                  calc (a * b₁) * (a⁻¹ * x) = a * a⁻¹ * x * b₁ := by ring
                    _ = x * b₁ := by rw [mul_inv_cancel₀ ha_ne, one_mul]
                exact huv ▸ Submodule.mul_mem_mul hxA hb₁
              have hSa_lt : S_a < A * B₁ := lt_of_le_of_ne hSa_le fun h_eq ↦ by
                have hSa_dim : Module.finrank K ↥(A' * B_a) = m₁ := by
                  change Module.finrank K ↥S_a = m₁; rw [h_eq, hAB₁_dim]
                have h_step := ih₃ _ (hB₁_dim ▸ Submodule.finrank_lt_finrank_of_lt hBa_lt)
                  hA'_ne hBa_ne hSa_dim (by rwa [hdim_sum]) rfl
                change Module.finrank K A' + Module.finrank K B_a ≤
                  Module.finrank K ↥S_a + Module.finrank K S_a.mulStabilizer at h_step
                rw [h_eq, hAB₁_dim, hAB₁_stab, IntermediateField.finrank_bot, hdim_sum] at h_step
                omega
              let F : IntermediateField K L := S_a.mulStabilizer
              have _ : FiniteDimensional K F := finiteDimensional_mulStabilizer hSa_ne
              have hSa_dim_lt : Module.finrank K ↥(A' * B_a) < Module.finrank K ↥(A * B₁) :=
                Submodule.finrank_lt_finrank_of_lt hSa_lt
              have h_ind := ih₁ _ (hAB₁_dim ▸ hSa_dim_lt) hsep hA'_ne hBa_ne rfl
              change Module.finrank K A' + Module.finrank K B_a ≤
                Module.finrank K ↥(A' * B_a) + Module.finrank K F at h_ind
              rw [hdim_sum] at h_ind
              have hF_dim : 2 ≤ Module.finrank K F := by omega
              have hF_gt_bot : ⊥ < F := lt_of_le_of_ne bot_le fun h_bot ↦ by
                rw [← h_bot, IntermediateField.finrank_bot] at hF_dim; omega
              refine ⟨F, hF_gt_bot, ‹_›, fun f hf ↦ hB₁_max f fun x hxA ↦ hSa_le ?_,
                fun f hf ↦ hA_max (a * f) fun b hbB ↦ hSa_le ?_⟩
              · rw [mul_comm]
                exact mul_mem_of_mem_mulStabilizer hf
                  (mul_one x ▸ Submodule.mul_mem_mul (Submodule.mem_sup_left hxA) h1_Ba)
              · rw [show a * f * b = f * (a * b) by ring]
                exact mul_mem_of_mem_mulStabilizer hf (mul_one (a * b) ▸ Submodule.mul_mem_mul
                  (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul b a B₁ hbB)) h1_Ba)
            classical
            let ι := { F : IntermediateField K L //
              ⊥ < F ∧ FiniteDimensional K F ∧ F.toSubmodule ≤ B₁ }
            have _ : Finite ι := finite_subfields_le_submodule hsep B₁
            let P : Option ι → Submodule K A
              | none => A₀.comap A.subtype
              | some F =>
                { carrier := { x : A | ∀ f ∈ F.1, x.1 * f ∈ A }
                  add_mem' := fun hx hy f hf ↦ by
                    change ( _ + _ ) * f ∈ A; rw [add_mul]; exact A.add_mem (hx f hf) (hy f hf)
                  zero_mem' := fun _ _ ↦ by change (0 : L) * _ ∈ A; simp
                  smul_mem' := fun c x hx f hf ↦ by
                    change (c • x.1) * f ∈ A; rw [smul_mul_assoc]; exact A.smul_mem c (hx f hf) }
            have hP_ne_top : ∀ t : Option ι, P t ≠ ⊤ := by
              rintro (_ | ⟨F, hF_bot, _, _⟩) h_top
              · exact hA₀_lt.ne (le_antisymm (fun _ hx ↦ hx.1) fun a ha ↦
                  (h_top ▸ Submodule.mem_top : (⟨a, ha⟩ : A) ∈ P none))
              · have hFA : F.toSubmodule * A ≤ A := Submodule.mul_le.mpr fun f hf a ha ↦ by
                  rw [mul_comm]
                  exact (h_top ▸ Submodule.mem_top : (⟨a, ha⟩ : A) ∈ P (some ⟨F, _, _, _⟩)) f hf
                have hF_le : F ≤ (A * B₁).mulStabilizer := fun f hf ↦
                  (mem_mulStabilizer_iff (mul_ne_bot_of_ne_bot hA hB₁_ne)).mpr fun z hz ↦ by
                    have hmem : f * z ∈ F.toSubmodule * (A * B₁) := Submodule.mul_mem_mul hf hz
                    rw [← mul_assoc] at hmem
                    exact (Submodule.mul_le.mpr fun u hu b hb ↦
                      Submodule.mul_mem_mul (hFA hu) hb) hmem
                exact (not_le_of_gt hF_bot) (hAB₁_stab ▸ hF_le)
            obtain ⟨x_A, hx_not⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP_ne_top
            obtain ⟨F, hF_bot, hF_fd, hF_B₁, hF_mul⟩ := hex_F x_A.1 x_A.2 fun hx₀ ↦
              hx_not none hx₀
            exact hx_not (some ⟨F, hF_bot, hF_fd, hF_B₁⟩) hF_mul
    exact h_m₂ _ _ hA_in hB_in hm₁_in rfl rfl

end InfiniteField

/-! ### Part 2: Finite base fields via rational function fields -/

section RatFuncExtension

private noncomputable def ratFuncMap (K L : Type v) [Field K] [Field L] [Algebra K L] :
    RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap K L).injective))

private lemma ratFuncMap_algebraMap {K L : Type v} [Field K] [Field L] [Algebra K L] (p : K[X]) :
    ratFuncMap K L (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map (algebraMap K L)) := by
  have h1 : algebraMap K[X] (RatFunc K) p =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) 1 := by simp
  rw [h1, ratFuncMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]; simp

private lemma ratFuncMap_C {K L : Type v} [Field K] [Field L] [Algebra K L] (c : K) :
    ratFuncMap K L (RatFunc.C c) = RatFunc.C (algebraMap K L c) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

private lemma ratFuncMap_X {K L : Type v} [Field K] [Field L] [Algebra K L] :
    ratFuncMap K L RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

private lemma ratFunc_clear_denom {F : Type*} [Field F] {ι : Type*} [Finite ι]
    (r : ι → RatFunc F) :
    ∃ (D : F[X]), D ≠ 0 ∧ ∃ (P : ι → F[X]),
      ∀ i, algebraMap F[X] (RatFunc F) D * r i = algebraMap F[X] (RatFunc F) (P i) := by
  classical
  cases nonempty_fintype ι
  let D : F[X] := ∏ i : ι, (r i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (r i)
  refine ⟨D, hD, fun i ↦ (r i).num * (D / (r i).denom), fun i ↦ ?_⟩
  have hdvd : (r i).denom ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hmul : (r i).denom * (D / (r i).denom) = D :=
    EuclideanDomain.mul_div_cancel' (RatFunc.denom_ne_zero (r i)) hdvd
  have hden : algebraMap F[X] (RatFunc F) (r i).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (r i))
  calc algebraMap F[X] (RatFunc F) D * r i
      = algebraMap F[X] (RatFunc F) ((r i).denom * (D / (r i).denom)) *
          (algebraMap F[X] (RatFunc F) (r i).num / algebraMap F[X] (RatFunc F) (r i).denom) := by
        rw [hmul, RatFunc.num_div_denom]
    _ = algebraMap F[X] (RatFunc F) ((r i).num * (D / (r i).denom)) := by
        rw [map_mul, map_mul]; field_simp [hden]

private lemma poly_expand_sum_eq_zero {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (A : Fin p → L[X]) (h : ∑ r : Fin p, Polynomial.X ^ r.1 * (A r) ^ p = 0) :
    ∀ r, A r = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have _ : ExpChar L p := inferInstance
  intro r₀; ext k
  rw [Polynomial.coeff_zero]
  have hcoeff := congr_arg (fun q : L[X] ↦ q.coeff (p * k + r₀.1)) h
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single r₀] at hcoeff
  · rw [Polynomial.coeff_X_pow_mul, ← Polynomial.map_frobenius_expand p (A r₀),
      Polynomial.coeff_map, Polynomial.coeff_expand_mul' hp, frobenius_def] at hcoeff
    exact (pow_eq_zero_iff hp.ne').mp hcoeff
  · intro r _ hr_ne
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [← Polynomial.map_frobenius_expand p (A r), Polynomial.coeff_map,
        Polynomial.coeff_expand hp]
      split_ifs with hdvd
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hmod : (p * k + r₀.1) % p = (r.1 + p * q) % p := by
          have hsub' : p * k + r₀.1 = r.1 + p * q := by omega
          exact congr_arg (· % p) hsub'
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r₀.2, add_comm r.1, Nat.mul_add_mod,
          Nat.mod_eq_of_lt r.2] at hmod
        exact hr_ne (Fin.ext hmod.symm)
      · exact map_zero _
    · rfl
  · exact fun h_abs ↦ (h_abs (Finset.mem_univ r₀)).elim

private lemma poly_frobenius_decomp {K L : Type v} [Field K] [PerfectField K] [Field L]
    [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p] (P : K[X]) :
    ∃ Q : Fin p → K[X], (P = 0 ↔ ∀ r, Q r = 0) ∧
      P.map (algebraMap K L) =
        ∑ r : Fin p, Polynomial.X ^ r.1 * ((Q r).map (algebraMap K L)) ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have _ : ExpChar K p := inferInstance
  have _ : PerfectRing K p := PerfectField.toPerfectRing p
  have _ : CharP L p := charP_of_injective_algebraMap' K p
  have _ : ExpChar L p := inferInstance
  let Q : Fin p → K[X] := fun r ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial k ((frobeniusEquiv K p).symm (P.coeff (p * k + r.1)))
  have h_eq : P.map (algebraMap K L) =
      ∑ r : Fin p, Polynomial.X ^ r.1 * ((Q r).map (algebraMap K L)) ^ p := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    let r₀ : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    rw [Finset.sum_eq_single r₀]
    · have hn_le : r₀.1 ≤ n := Nat.mod_le n p
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hn_le h,
        ← Polynomial.map_frobenius_expand p ((Q r₀).map (algebraMap K L)),
        Polynomial.coeff_map, Polynomial.coeff_expand hp]
      have hsub : n - r₀.1 = p * (n / p) := by dsimp [r₀]; have := Nat.div_add_mod n p; omega
      have hdvd : p ∣ (n - r₀.1) := ⟨n / p, hsub⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hsub, Nat.mul_div_right _ hp,
        Polynomial.coeff_map]
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hlt
      · rw [frobenius_def, ← map_pow, ← frobeniusEquiv_def, RingEquiv.apply_symm_apply]
        have hdiv : p * (n / p) + r₀.1 = n := Nat.div_add_mod n p
        rw [hdiv]
      · have hdiv : p * (n / p) + r₀.1 = n := Nat.div_add_mod n p
        have hle_mul : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left (n / p) hp
        have hlt_n : P.natDegree < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_n]
        simp
    · intro r _ hr_ne
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · rw [← Polynomial.map_frobenius_expand p ((Q r).map (algebraMap K L)),
          Polynomial.coeff_map, Polynomial.coeff_expand hp]
        split_ifs with hdvd
        · exfalso
          rcases hdvd with ⟨q, hq⟩
          have hsub' : n = r.1 + p * q := by omega
          have hmod : n % p = (r.1 + p * q) % p := congr_arg (· % p) hsub'
          rw [add_comm r.1, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2] at hmod
          exact hr_ne (Fin.ext hmod.symm)
        · exact map_zero _
      · rfl
    · exact fun h_abs ↦ (h_abs (Finset.mem_univ r₀)).elim
  refine ⟨Q, ⟨fun hP0 r ↦ by subst hP0; simp [Q], fun hQ0 ↦ ?_⟩, h_eq⟩
  apply Polynomial.map_injective _ (algebraMap K L).injective
  rw [h_eq, Polynomial.map_zero]
  simp [hQ0, zero_pow hp.ne']

private theorem linear_kneser_of_finite_same_univ {K L : Type v} [Field K] [Finite K]
    [Field L] [Algebra K L] {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizer := by
  have _ : PerfectField K := PerfectField.ofFinite
  let φ : RatFunc K →+* RatFunc L := ratFuncMap K L
  let _ : Algebra (RatFunc K) (RatFunc L) := φ.toAlgebra
  have h_alg : algebraMap (RatFunc K) (RatFunc L) = φ := rfl
  have _ : Infinite (RatFunc K) := Infinite.of_injective _ (RatFunc.algebraMap_injective K)
  have hsep : ∀ x : RatFunc L, IsAlgebraic (RatFunc K) x → IsSeparable (RatFunc K) x := by
    obtain ⟨p, _⟩ := CharP.exists K
    rcases CharP.char_is_prime_or_zero K p with hp | rfl
    · have _ : Fact p.Prime := ⟨hp⟩
      have _ : CharP L p := charP_of_injective_algebraMap' K p
      have _ : ExpChar (RatFunc L) p := inferInstance
      have h_lin_pow : ∀ {m : ℕ} (v : Fin m → RatFunc L), LinearIndependent (RatFunc K) v →
          LinearIndependent (RatFunc K) (fun i ↦ (v i) ^ p) := by
        intro m v hv
        rw [Fintype.linearIndependent_iff] at hv ⊢
        intro c hc
        obtain ⟨DK, hDK, PK, hPK⟩ := ratFunc_clear_denom c
        have hsum₁ : ∑ i : Fin m,
            algebraMap L[X] (RatFunc L) ((PK i).map (algebraMap K L)) * (v i) ^ p = 0 := by
          have hmul := congr_arg (fun z ↦ φ (algebraMap K[X] (RatFunc K) DK) * z) hc
          rw [mul_zero, Finset.mul_sum] at hmul; rw [← hmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, h_alg, ← mul_assoc, ← map_mul, hPK i, ratFuncMap_algebraMap]
        choose Q hQ_zero hQ_eq using fun i ↦ poly_frobenius_decomp (L := L) (PK i)
        let u : Fin p → RatFunc L := fun r ↦
          ∑ i : Fin m, (algebraMap K[X] (RatFunc K) (Q i r)) • v i
        have hsum₂ : ∑ r : Fin p, (RatFunc.X : RatFunc L) ^ r.1 * (u r) ^ p = 0 := by
          calc ∑ r : Fin p, (RatFunc.X : RatFunc L) ^ r.1 * (u r) ^ p
              = ∑ r : Fin p, (RatFunc.X : RatFunc L) ^ r.1 * ∑ i : Fin m,
                  (algebraMap L[X] (RatFunc L) ((Q i r).map (algebraMap K L))) ^ p *
                    (v i) ^ p := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                congr 1; dsimp [u]
                rw [← frobenius_def (R := RatFunc L) p, map_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [frobenius_def, Algebra.smul_def, h_alg, ratFuncMap_algebraMap, mul_pow]
            _ = ∑ i : Fin m, (∑ r : Fin p, (RatFunc.X : RatFunc L) ^ r.1 *
                  (algebraMap L[X] (RatFunc L) ((Q i r).map (algebraMap K L))) ^ p) *
                  (v i) ^ p := by
                simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            _ = ∑ i : Fin m,
                  algebraMap L[X] (RatFunc L) ((PK i).map (algebraMap K L)) * (v i) ^ p := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                congr 1; rw [hQ_eq i, map_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
            _ = 0 := hsum₁
        obtain ⟨DL, hDL, R_poly, hRL⟩ := ratFunc_clear_denom u
        have hpoly_zero : ∑ r : Fin p, Polynomial.X ^ r.1 * (R_poly r) ^ p = 0 := by
          apply RatFunc.algebraMap_injective L
          rw [map_zero, map_sum]
          have hmul := congr_arg (fun z ↦ (algebraMap L[X] (RatFunc L) DL) ^ p * z) hsum₂
          rw [mul_zero, Finset.mul_sum] at hmul; rw [← hmul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, ← hRL r, mul_pow]; ring
        have hR0 := poly_expand_sum_eq_zero R_poly hpoly_zero
        have hu0 : ∀ r, u r = 0 := fun r ↦ by
          have hr := hRL r; rw [hR0 r, map_zero] at hr
          exact (mul_eq_zero.mp hr).resolve_left (RatFunc.algebraMap_ne_zero hDL)
        intro i
        have hQi : ∀ r, Q i r = 0 := fun r ↦
          RatFunc.algebraMap_injective K ((hv _ (hu0 r) i).trans (map_zero _).symm)
        have hci := hPK i; rw [(hQ_zero i).mpr hQi, map_zero] at hci
        exact (mul_eq_zero.mp hci).resolve_left (RatFunc.algebraMap_ne_zero hDK)
      intro x hx
      let f := minpoly (RatFunc K) x
      have hf_irr : Irreducible f := minpoly.irreducible hx.isIntegral
      rcases Polynomial.separable_or p hf_irr with h_sep | ⟨_, g, hg_irr, hgf⟩
      · exact h_sep
      · exfalso
        have hg_pos : 0 < g.natDegree :=
          Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg_irr)
        have hf_deg : f.natDegree = g.natDegree * p := by rw [← hgf, Polynomial.natDegree_expand]
        have hp_two : 2 ≤ p := hp.two_le
        let m := g.natDegree + 1
        have hm_le : m ≤ f.natDegree := by dsimp [m]; nlinarith
        have hv_ind : LinearIndependent (RatFunc K) (fun i : Fin m ↦ x ^ (i : ℕ)) := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          by_contra hc_ne; push Not at hc_ne; obtain ⟨i₀, hi₀⟩ := hc_ne
          let q : (RatFunc K)[X] := ∑ i : Fin m, Polynomial.monomial (i : ℕ) (c i)
          have hq_coeff : q.coeff i₀.1 = c i₀ := by
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
            · simp
            · intro j _ hj; rw [Polynomial.coeff_monomial_apply]; split_ifs with h
              · exact (hj (Fin.ext h)).elim
              · rfl
            · exact fun h_abs ↦ (h_abs (Finset.mem_univ i₀)).elim
          have hq_ne : q ≠ 0 := fun h0 ↦ hi₀ (by simpa [h0] using hq_coeff.symm)
          have hq_aeval : Polynomial.aeval x q = 0 := by
            simp only [q, map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def]; exact hc
          have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc K) x hq_aeval) hq_ne
          have hq_deg : q.natDegree ≤ g.natDegree := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
            rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [Polynomial.coeff_monomial_apply]
            split_ifs with h
            · have hiN : (i : ℕ) < g.natDegree + 1 := i.2
              omega
            · rfl
          dsimp only [m, f] at hm_le hf_deg
          omega
        have hv_pow := Fintype.linearIndependent_iff.mp (h_lin_pow _ hv_ind)
        have hg_aeval : ∑ i : Fin m, (g.coeff i.1) • ((x ^ (i : ℕ)) ^ p) = 0 := by
          have haev : Polynomial.aeval (x ^ p) g = 0 := by
            rw [← Polynomial.expand_aeval, hgf]; exact minpoly.aeval (RatFunc K) x
          rw [Polynomial.as_sum_range_C_mul_X_pow g, map_sum, ← Fin.sum_univ_eq_sum_range
            (fun k ↦ (Polynomial.aeval (x ^ p)) (Polynomial.C (g.coeff k) * Polynomial.X ^ k)) m]
            at haev
          rw [← haev]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
            ← pow_mul, mul_comm (i : ℕ) p, pow_mul]
        exact hg_irr.ne_zero (Polynomial.leadingCoeff_eq_zero.mp
          (hv_pow (fun i ↦ g.coeff i.1) hg_aeval ⟨g.natDegree, Nat.lt_succ_self _⟩))
    · have _ : CharZero K := CharP.charP_to_charZero K
      have _ : PerfectField (RatFunc K) := PerfectField.ofCharZero
      exact fun _ hx ↦ PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  let extSub : Submodule K L → Submodule (RatFunc K) (RatFunc L) :=
    fun W ↦ Submodule.span (RatFunc K) (RatFunc.C '' (W : Set L))
  have hC_smul : ∀ (c : K) (w : L),
      RatFunc.C (c • w) = (RatFunc.C c : RatFunc K) • RatFunc.C w := fun c w ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, h_alg, ratFuncMap_C]
  have hext_basis : ∀ (W : Submodule K L) [FiniteDimensional K W],
      LinearIndependent (RatFunc K)
        (fun i : Fin (Module.finrank K W) ↦ RatFunc.C ((Module.finBasis K W i : W) : L)) ∧
      Submodule.span (RatFunc K)
        (Set.range fun i : Fin (Module.finrank K W) ↦
          RatFunc.C ((Module.finBasis K W i : W) : L)) = extSub W := by
    intro W _
    let b := Module.finBasis K W
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro r hr
      obtain ⟨D, hD, P, hP⟩ := ratFunc_clear_denom r
      have hpoly_eq : ∑ i, (P i).map (algebraMap K L) * Polynomial.C (b i : L) = 0 := by
        apply RatFunc.algebraMap_injective L
        rw [map_zero, map_sum]
        have hmul := congr_arg (fun z ↦ φ (algebraMap K[X] (RatFunc K) D) * z) hr
        rw [mul_zero, Finset.mul_sum] at hmul; rw [← hmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, h_alg, ← mul_assoc, ← map_mul, hP i, ratFuncMap_algebraMap,
          map_mul, RatFunc.algebraMap_C]
      have hP0 : ∀ i, P i = 0 := fun i ↦ by
        ext d; rw [Polynomial.coeff_zero]
        have hd := congr_arg (fun q : L[X] ↦ q.coeff d) hpoly_eq
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hd
        have hd_W : ∑ j, ((P j).coeff d) • b j = 0 := Subtype.ext (by
          rw [Submodule.coe_sum, Submodule.coe_zero, ← hd]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Submodule.coe_smul, Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def])
        exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hd_W i
      intro i
      have hi := hP i; rw [hP0 i, map_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (RatFunc.algebraMap_ne_zero hD)
    · refine le_antisymm (Submodule.span_mono fun _ ⟨i, h⟩ ↦ h ▸ ⟨(b i : L), (b i).2, rfl⟩)
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨w, hw, rfl⟩
      have hrepr := congr_arg (fun u : W ↦ RatFunc.C u.1) (b.sum_repr ⟨w, hw⟩)
      dsimp at hrepr; rw [← hrepr, Submodule.coe_sum, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [Submodule.coe_smul, hC_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hext_fd : ∀ (W : Submodule K L) [FiniteDimensional K W],
      FiniteDimensional (RatFunc K) ↥(extSub W) ∧
        Module.finrank (RatFunc K) ↥(extSub W) = Module.finrank K W := fun W _ ↦ by
    obtain ⟨hind, hspan⟩ := hext_basis W
    let bas := (Module.Basis.span hind).map (LinearEquiv.ofEq _ _ hspan)
    exact ⟨Module.Finite.of_basis bas,
      (Module.finrank_eq_card_basis bas).trans (Fintype.card_fin _)⟩
  have hext_ne_bot : ∀ {W : Submodule K L}, W ≠ ⊥ → extSub W ≠ ⊥ := fun {W} hW ↦ by
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hW
    exact (extSub W).ne_bot_iff.mpr ⟨RatFunc.C w, Submodule.subset_span ⟨w, hw, rfl⟩,
      (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hw0⟩
  have hext_mul : extSub A * extSub B = extSub (A * B) := by
    dsimp [extSub]; rw [Submodule.span_mul_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      dsimp only
      rw [← map_mul]
      exact Submodule.subset_span ⟨a * b, Submodule.mul_mem_mul ha hb, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) fun x y hx hy ↦ ?_
      · rw [map_mul]
        exact Submodule.subset_span (Set.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
      · rw [map_add]
        exact Submodule.add_mem _ hx hy
  have hAB : A * B ≠ ⊥ := mul_ne_bot_of_ne_bot hA hB
  have _ : FiniteDimensional K ↥(A * B) := finiteDimensional_mul A B
  have _ : FiniteDimensional K (A * B).mulStabilizer := finiteDimensional_mulStabilizer hAB
  have hext_stab_le : ((extSub (A * B)).mulStabilizer).toSubmodule ≤
      extSub ((A * B).mulStabilizer.toSubmodule) := by
    let C := A * B
    have _ : Nontrivial C := C.nontrivial_iff_ne_bot.mpr hAB
    let m := Module.finrank K C
    have hm_pos : 0 < m := Module.finrank_pos
    let b := Module.finBasis K C
    obtain ⟨hb_ind, hb_span⟩ := hext_basis C
    let bas := (Module.Basis.span hb_ind).map (LinearEquiv.ofEq _ _ hb_span)
    have hbas_val : ∀ j : Fin m, (bas j : RatFunc L) = RatFunc.C (b j : L) := fun j ↦ by
      simp [bas, b, Module.Basis.span_apply]
    intro f hf
    let r : Fin m → Fin m → RatFunc K := fun j i ↦ bas.repr ⟨f * RatFunc.C (b j : L),
      mul_mem_of_mem_mulStabilizer hf (Submodule.subset_span ⟨(b j : L), (b j).2, rfl⟩)⟩ i
    have hr_eq : ∀ j : Fin m,
        f * RatFunc.C (b j : L) = ∑ i : Fin m, (r j i) • RatFunc.C (b i : L) := fun j ↦ by
      have hrepr := congr_arg Subtype.val (bas.sum_repr ⟨f * RatFunc.C (b j : L),
        mul_mem_of_mem_mulStabilizer hf (Submodule.subset_span ⟨(b j : L), (b j).2, rfl⟩)⟩)
      dsimp at hrepr; rw [← hrepr, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, hbas_val]
    obtain ⟨D, hD, P, hP⟩ := ratFunc_clear_denom (fun p : Fin m × Fin m ↦ r p.1 p.2)
    let j₀ : Fin m := ⟨0, hm_pos⟩
    have hbj₀_ne : (b j₀ : L) ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero j₀)
    let g : L[X] := ∑ i : Fin m,
      (P (j₀, i)).map (algebraMap K L) * Polynomial.C ((b i : L) * (b j₀ : L)⁻¹)
    have hDf_eq : φ (algebraMap K[X] (RatFunc K) D) * f = algebraMap L[X] (RatFunc L) g := by
      have hmul₀ := congr_arg (fun z ↦ φ (algebraMap K[X] (RatFunc K) D) * z) (hr_eq j₀)
      rw [← mul_assoc, Finset.mul_sum] at hmul₀
      apply mul_right_cancel₀ ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hbj₀_ne)
      rw [hmul₀, ← RatFunc.algebraMap_C, ← map_mul]
      simp only [g, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, h_alg, ← mul_assoc, ← map_mul, hP (j₀, i), ratFuncMap_algebraMap,
        mul_assoc (Polynomial.map _ _), ← Polynomial.C_mul, inv_mul_cancel_right₀ hbj₀_ne,
        map_mul, RatFunc.algebraMap_C]
    have hg_mul : ∀ j : Fin m, g * Polynomial.C (b j : L) =
        ∑ i : Fin m, (P (j, i)).map (algebraMap K L) * Polynomial.C (b i : L) := fun j ↦ by
      apply RatFunc.algebraMap_injective L
      rw [map_mul, RatFunc.algebraMap_C, ← hDf_eq, mul_assoc, hr_eq j, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, h_alg, ← mul_assoc, ← map_mul, hP (j, i), ratFuncMap_algebraMap,
        map_mul, RatFunc.algebraMap_C]
    have hg_stab : ∀ d : ℕ, g.coeff d ∈ C.mulStabilizer := fun d ↦ by
      rw [mem_mulStabilizer_iff hAB]
      have hbasis_mem : ∀ j : Fin m, g.coeff d * (b j : L) ∈ C := fun j ↦ by
        have hd := congr_arg (fun q : L[X] ↦ q.coeff d) (hg_mul j)
        rw [Polynomial.coeff_mul_C] at hd
        rw [hd, Polynomial.finsetSum_coeff]
        refine C.sum_mem fun i _ ↦ ?_
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, ← Algebra.smul_def]
        exact C.smul_mem _ (b i).2
      intro w hw
      have hrepr := congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩)
      dsimp at hrepr; rw [← hrepr, Submodule.coe_sum, Finset.mul_sum]
      exact C.sum_mem fun j _ ↦ by
        rw [Submodule.coe_smul, mul_smul_comm]; exact C.smul_mem _ (hbasis_mem j)
    have hDf_mem : φ (algebraMap K[X] (RatFunc K) D) * f ∈
        extSub (C.mulStabilizer.toSubmodule) := by
      rw [hDf_eq, Polynomial.as_sum_range_C_mul_X_pow g, map_sum]
      refine Submodule.sum_mem _ fun d _ ↦ ?_
      rw [map_mul, RatFunc.algebraMap_C, map_pow, RatFunc.algebraMap_X, mul_comm,
        ← ratFuncMap_X (K := K) (L := L), ← map_pow]
      change (algebraMap (RatFunc K) (RatFunc L) (RatFunc.X ^ d)) * RatFunc.C (g.coeff d) ∈ _
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.coeff d, hg_stab d, rfl⟩)
    have hf_eq : (algebraMap K[X] (RatFunc K) D)⁻¹ • (φ (algebraMap K[X] (RatFunc K) D) * f) =
        f := by
      rw [Algebra.smul_def, h_alg, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero hD), map_one, one_mul]
    exact hf_eq ▸ Submodule.smul_mem _ _ hDf_mem
  obtain ⟨_, hdim_A'⟩ := hext_fd A
  obtain ⟨_, hdim_B'⟩ := hext_fd B
  obtain ⟨_, hdim_AB'⟩ := hext_fd (A * B)
  obtain ⟨_, hdim_stab'⟩ := hext_fd ((A * B).mulStabilizer.toSubmodule)
  have h_inf := linear_kneser_of_infinite_same_univ _ hsep (hext_ne_bot hA) (hext_ne_bot hB) rfl
  rw [hdim_A', hdim_B', hext_mul, hdim_AB'] at h_inf
  have hstab_le : Module.finrank (RatFunc K) (extSub (A * B)).mulStabilizer ≤
      Module.finrank K (A * B).mulStabilizer :=
    (Submodule.finrank_mono hext_stab_le).trans_eq hdim_stab'
  exact h_inf.trans (Nat.add_le_add_left hstab_le _)

end RatFuncExtension

/-! ### Linear Kneser Theorem and concrete tightness witness -/

section MainTheorem

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private lemma linear_kneser_same_univ_aux {K₀ L' : Type v} [Field K₀] [Field L'] [Algebra K₀ L']
    (hsep₀ : ∀ x : L', IsAlgebraic K₀ x → IsSeparable K₀ x)
    {A₀ B₀ : Submodule K₀ L'} [FiniteDimensional K₀ A₀] [FiniteDimensional K₀ B₀]
    (hA₀ : A₀ ≠ ⊥) (hB₀ : B₀ ≠ ⊥) :
    Module.finrank K₀ A₀ + Module.finrank K₀ B₀ ≤
      Module.finrank K₀ ↥(A₀ * B₀) + Module.finrank K₀ (A₀ * B₀).mulStabilizer := by
  by_cases hinf : Infinite K₀
  · exact linear_kneser_of_infinite_same_univ (Module.finrank K₀ ↥(A₀ * B₀)) hsep₀ hA₀ hB₀ rfl
  · have _ : Finite K₀ := Finite.of_not_infinite hinf
    exact linear_kneser_of_finite_same_univ hA₀ hB₀

private lemma liftSubmodule_finrank_eq_of_eq_bot (K₀ : IntermediateField K L) (hK₀ : K₀ = ⊥)
    (W : Submodule K L) [FiniteDimensional K W]
    (hW : ∀ f ∈ K₀, ∀ w ∈ W, f * w ∈ W) :
    Module.finrank K₀ (liftSubmodule W hW) = Module.finrank K W := by
  have _ : FiniteDimensional K K₀ := by rw [hK₀]; exact inferInstance
  have hK₀_dim : Module.finrank K K₀ = 1 := by rw [hK₀, IntermediateField.finrank_bot]
  have h := finrank_mul_finrank_liftSubmodule W hW
  rwa [hK₀_dim, one_mul] at h

private lemma liftSubmodule_mulStabilizer_finrank_le (K₀ : IntermediateField K L) (hK₀ : K₀ = ⊥)
    (W : Submodule K L) [FiniteDimensional K W] (hW_ne : W ≠ ⊥)
    (hW : ∀ f ∈ K₀, ∀ w ∈ W, f * w ∈ W) :
    Module.finrank K₀ (liftSubmodule W hW).mulStabilizer ≤ Module.finrank K W.mulStabilizer := by
  have _ : FiniteDimensional K W.mulStabilizer := finiteDimensional_mulStabilizer hW_ne
  have _ : FiniteDimensional K₀ (liftSubmodule W hW) := finiteDimensional_liftSubmodule W hW
  have hT₀_closed : ∀ f ∈ K₀, ∀ w ∈ W.mulStabilizer.toSubmodule,
      f * w ∈ W.mulStabilizer.toSubmodule := fun f hf w hw ↦ by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp (hK₀ ▸ hf)
    exact Algebra.smul_def c w ▸ W.mulStabilizer.toSubmodule.smul_mem c hw
  let T₀ : Submodule K₀ L := liftSubmodule W.mulStabilizer.toSubmodule hT₀_closed
  let eT : W.mulStabilizer.toSubmodule ≃ₗ[K] W.mulStabilizer :=
    LinearEquiv.refl K W.mulStabilizer
  have hfin_stab : FiniteDimensional K ↥W.mulStabilizer.toSubmodule :=
    Module.Finite.equiv eT.symm
  have _ : FiniteDimensional K₀ T₀ := finiteDimensional_liftSubmodule _ _
  let j : (liftSubmodule W hW).mulStabilizer →ₗ[K₀] T₀ :=
    { toFun := fun x ↦ ⟨x.1, (mem_mulStabilizer_iff hW_ne).mpr fun w hw ↦
        mul_mem_of_mem_mulStabilizer (W := liftSubmodule W hW) x.2 hw⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hj_inj : Function.Injective j := fun _ _ h ↦
    Subtype.ext (congr_arg (fun z : T₀ ↦ (z : L)) h)
  have hdim_T₀ : Module.finrank K₀ T₀ = Module.finrank K W.mulStabilizer :=
    (@liftSubmodule_finrank_eq_of_eq_bot K L _ _ _ K₀ hK₀ _ hfin_stab _).trans eT.finrank_eq
  exact (LinearMap.finrank_le_finrank_of_injective hj_inj).trans_eq hdim_T₀

private lemma finrank_add_finrank_le_of_eq_bot
    (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) (K₀ : IntermediateField K L) (hK₀ : K₀ = ⊥) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizer := by
  have _ : FiniteDimensional K K₀ := by rw [hK₀]; exact inferInstance
  have hbot_closed : ∀ (W : Submodule K L), ∀ f ∈ K₀, ∀ w ∈ W, f * w ∈ W := by
    intro W f hf w hw
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp (hK₀ ▸ hf)
    exact Algebra.smul_def c w ▸ W.smul_mem c hw
  let A₀ : Submodule K₀ L := liftSubmodule A (hbot_closed A)
  let B₀ : Submodule K₀ L := liftSubmodule B (hbot_closed B)
  let AB₀ : Submodule K₀ L := liftSubmodule (A * B) (hbot_closed (A * B))
  have _ : FiniteDimensional K₀ A₀ := finiteDimensional_liftSubmodule A (hbot_closed A)
  have _ : FiniteDimensional K₀ B₀ := finiteDimensional_liftSubmodule B (hbot_closed B)
  have hA₀_ne : A₀ ≠ ⊥ := liftSubmodule_ne_bot hA
  have hB₀_ne : B₀ ≠ ⊥ := liftSubmodule_ne_bot hB
  have hAB : A * B ≠ ⊥ := mul_ne_bot_of_ne_bot hA hB
  have _ : FiniteDimensional K ↥(A * B) := finiteDimensional_mul A B
  have hprod₀ : A₀ * B₀ = AB₀ := le_antisymm
    (Submodule.mul_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul ha hb)
    fun _ hz ↦ Submodule.mul_induction_on hz (fun _ ha _ hb ↦ Submodule.mul_mem_mul ha hb)
      fun _ _ hx hy ↦ (A₀ * B₀).add_mem hx hy
  have hstab₀_le :
      Module.finrank K₀ (A₀ * B₀).mulStabilizer ≤ Module.finrank K (A * B).mulStabilizer := by
    rw [hprod₀]
    exact liftSubmodule_mulStabilizer_finrank_le K₀ hK₀ (A * B) hAB (hbot_closed (A * B))
  have _ : Algebra.IsIntegral K K₀ := Algebra.IsIntegral.of_finite K K₀
  have hsep₀ : ∀ x : L, IsAlgebraic K₀ x → IsSeparable K₀ x := fun x hx ↦
    IsSeparable.tower_top K₀ (hsep x (isAlgebraic_iff_isIntegral.mpr
      (isIntegral_trans (R := K) (A := K₀) x (isAlgebraic_iff_isIntegral.mp hx))))
  have h_main₀ := linear_kneser_same_univ_aux hsep₀ hA₀_ne hB₀_ne
  have hdA := liftSubmodule_finrank_eq_of_eq_bot K₀ hK₀ A (hbot_closed A)
  have hdB := liftSubmodule_finrank_eq_of_eq_bot K₀ hK₀ B (hbot_closed B)
  have hdAB : Module.finrank K₀ ↥(A₀ * B₀) = Module.finrank K ↥(A * B) := by
    rw [hprod₀]
    exact liftSubmodule_finrank_eq_of_eq_bot K₀ hK₀ (A * B) (hbot_closed (A * B))
  change Module.finrank K₀ A₀ + Module.finrank K₀ B₀ ≤
    Module.finrank K₀ ↥(A₀ * B₀) + Module.finrank K₀ (A₀ * B₀).mulStabilizer at h_main₀
  change Module.finrank K₀ A₀ = Module.finrank K A at hdA
  change Module.finrank K₀ B₀ = Module.finrank K B at hdB
  omega

/-- **Linear Kneser Theorem** (Hou, Leung, and Xiang; Eliahou, Kervaire, and Lecouvey):
in any field extension `L / K` whose `K`-algebraic elements are separable over `K`, every pair
of nonzero finite-dimensional `K`-subspaces `A, B : Submodule K L` satisfies
`Module.finrank K A + Module.finrank K B ≤
  Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizerField`. -/
theorem finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer
    (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizerField :=
  finrank_add_finrank_le_of_eq_bot hsep hA hB ⊥ rfl

/-- **Linear Kneser Theorem** for separable field extensions `[Algebra.IsSeparable K L]`. -/
theorem finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer_of_isSeparable
    [Algebra.IsSeparable K L] {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K ↥(A * B) + Module.finrank K (A * B).mulStabilizerField :=
  finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer
    (fun x _ ↦ Algebra.IsSeparable.isSeparable K x) hA hB

/-- Subtracted `ℕ`-dimension form of the linear Kneser theorem. -/
theorem linear_kneser (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    Module.finrank K A + Module.finrank K B - Module.finrank K (A * B).mulStabilizerField ≤
      Module.finrank K ↥(A * B) := by
  have h := finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer hsep hA hB
  omega

/-- Signed `ℤ`-dimension form of the linear Kneser theorem. -/
theorem linear_kneser_int (hsep : ∀ x : L, IsAlgebraic K x → IsSeparable K x)
    {A B : Submodule K L} [FiniteDimensional K A] [FiniteDimensional K B]
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    (Module.finrank K A : ℤ) + Module.finrank K B -
        Module.finrank K (A * B).mulStabilizerField ≤
      Module.finrank K ↥(A * B) := by
  have h := finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer hsep hA hB
  omega

end MainTheorem

/-! ### Concrete non-vacuity and tightness witness -/

section Witness

private lemma finrank_span_basis_finset {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {n : ℕ} (b : Module.Basis (Fin n) K L) (S : Finset (Fin n)) :
    FiniteDimensional K ↥(Submodule.span K (b '' (S : Set (Fin n)))) ∧
      Module.finrank K ↥(Submodule.span K (b '' (S : Set (Fin n)))) = S.card := by
  have hind : LinearIndependent K (fun i : S ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Submodule.span K (Set.range fun i : S ↦ b i.1) =
      Submodule.span K (b '' (S : Set (Fin n))) :=
    congrArg (Submodule.span K) (by ext; simp)
  let bas := (Module.Basis.span hind).map (LinearEquiv.ofEq _ _ hrange)
  exact ⟨Module.Finite.of_basis bas, (Module.finrank_eq_card_basis bas).trans (Fintype.card_coe S)⟩

/-- Concrete non-vacuity and sharpness witness for the linear Kneser theorem: inside the degree-`4`
cyclotomic field `L = ℚ[X] / (X^4 + 1)`, there exist distinct nonzero proper `2`-dimensional
`ℚ`-subspaces `A, B : Submodule ℚ L` whose product `A * B` is a proper `2`-dimensional `ℚ`-subspace
with `2`-dimensional multiplicative stabilizer subfield `ℚ(ζ^2)`, achieving exact equality
`2 + 2 = 2 + 2` in the linear Kneser bound while violating `2 + 2 - 1 ≤ 2`. -/
theorem exists_linear_kneser_tight_nontrivial_mulStabilizer :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (A B : Submodule ℚ L) (_ : FiniteDimensional ℚ A) (_ : FiniteDimensional ℚ B),
      A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ≠ B ∧ A * B ≠ ⊤ ∧
      Module.finrank ℚ L = 4 ∧
      Module.finrank ℚ A = 2 ∧
      Module.finrank ℚ B = 2 ∧
      Module.finrank ℚ ↥(A * B) = 2 ∧
      Module.finrank ℚ (A * B).mulStabilizerField = 2 := by
  let f : ℚ[X] := Polynomial.cyclotomic 8 ℚ
  have hf_irr : Irreducible f := Polynomial.cyclotomic.irreducible_rat (by omega)
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let L := AdjoinRoot f
  have hf_eq : f = 1 + Polynomial.X ^ 4 := by
    have h8 : (8 : ℕ) = 2 ^ (2 + 1) := by norm_num
    rw [show f = Polynomial.cyclotomic (2 ^ (2 + 1)) ℚ from
        congr_arg (Polynomial.cyclotomic · ℚ) h8,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hf_deg : f.natDegree = 4 := by rw [hf_eq, add_comm]; compute_degree!
  let pb := AdjoinRoot.powerBasis hf_irr.ne_zero
  have hpb_dim : pb.dim = 4 := by rw [AdjoinRoot.powerBasis_dim, hf_deg]
  let b : Module.Basis (Fin 4) ℚ L := pb.basis.reindex (finCongr hpb_dim)
  let ζ : L := AdjoinRoot.root f
  have hb_apply : ∀ i : Fin 4, b i = ζ ^ (i : ℕ) := fun i ↦ by
    dsimp [b, ζ]
    rw [Module.Basis.reindex_apply, finCongr_symm_apply, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    rfl
  have hζ4 : ζ ^ 4 = -1 := by
    have hroot : Polynomial.aeval ζ f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    have hroot' : Polynomial.aeval ζ (1 + Polynomial.X ^ 4 : ℚ[X]) = 0 := by
      simpa [← hf_eq] using hroot
    rw [map_add, map_one, map_pow, Polynomial.aeval_X] at hroot'
    linear_combination hroot'
  have _ : FiniteDimensional ℚ L := PowerBasis.finite pb
  have hL_dim : Module.finrank ℚ L = 4 := by rw [pb.finrank, hpb_dim]
  let SA : Finset (Fin 4) := {0, 2}
  let SB : Finset (Fin 4) := {1, 3}
  let A : Submodule ℚ L := Submodule.span ℚ (b '' (SA : Set (Fin 4)))
  let B : Submodule ℚ L := Submodule.span ℚ (b '' (SB : Set (Fin 4)))
  obtain ⟨hfd_A, hdim_A⟩ := finrank_span_basis_finset b SA
  obtain ⟨hfd_B, hdim_B⟩ := finrank_span_basis_finset b SB
  have hcard_A : SA.card = 2 := by decide
  have hcard_B : SB.card = 2 := by decide
  rw [hcard_A] at hdim_A
  rw [hcard_B] at hdim_B
  have hmem_B : ∀ i ∈ SB, ζ ^ (i : ℕ) ∈ B := fun i hi ↦
    hb_apply i ▸ Submodule.subset_span ⟨i, hi, rfl⟩
  have hAB_eq_B : A * B = B := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · dsimp [A, B]; rw [Submodule.span_mul_span]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      dsimp only; rw [hb_apply i, hb_apply j, ← pow_add]
      have hi' : i = 0 ∨ i = 2 := by simpa [SA] using hi
      have hj' : j = 1 ∨ j = 3 := by simpa [SB] using hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact hmem_B 1 (by decide)
      · exact hmem_B 3 (by decide)
      · exact hmem_B 3 (by decide)
      · have hpow : ζ ^ ((2 : Fin 4).1 + (3 : Fin 4).1) = -(ζ ^ (1 : Fin 4).1) := by
          change ζ ^ (2 + 3) = -(ζ ^ 1)
          calc ζ ^ (2 + 3) = ζ ^ 4 * ζ ^ 1 := by ring
            _ = -(ζ ^ 1) := by rw [hζ4]; ring
        rw [hpow]
        exact B.neg_mem (hmem_B 1 (by decide))
    · rw [← one_mul x]
      have h1_A : (1 : L) ∈ A := by
        have h0 : b 0 ∈ A := Submodule.subset_span ⟨0, by decide, rfl⟩
        rw [hb_apply 0, Fin.val_zero, pow_zero] at h0
        exact h0
      exact Submodule.mul_mem_mul h1_A hx
  have hA_ne_bot : A ≠ ⊥ := fun h ↦ by
    have h0 : Module.finrank ℚ ↥A = 2 := hdim_A
    rw [h, finrank_bot] at h0
    omega
  have hB_ne_bot : B ≠ ⊥ := fun h ↦ by
    have h0 : Module.finrank ℚ ↥B = 2 := hdim_B
    rw [h, finrank_bot] at h0
    omega
  have hA_ne_B : A ≠ B := fun h_eq ↦ by
    have hb0_B : b 0 ∈ B := h_eq ▸ Submodule.subset_span ⟨0, by decide, rfl⟩
    have hrepr0 : ∀ x ∈ B, b.repr x 0 = 0 := fun x hx ↦
      Submodule.span_induction (fun y hy ↦ by
        rcases hy with ⟨j, hj, rfl⟩
        rw [b.repr_self, Finsupp.single_eq_of_ne]
        rintro rfl; simp [SB] at hj) (by simp)
        (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) hx
    have h1 : b.repr (b 0) 0 = 1 := by simp
    linarith [hrepr0 (b 0) hb0_B]
  have hAB_dim : Module.finrank ℚ ↥(A * B) = 2 := by rw [hAB_eq_B]; exact hdim_B
  have hAB_ne_top : A * B ≠ ⊤ := fun h_top ↦ by rw [h_top, finrank_top, hL_dim] at hAB_dim; omega
  have _ : FiniteDimensional ℚ ↥(A * B) := finiteDimensional_mul A B
  have hstab_ge : 2 ≤ Module.finrank ℚ (A * B).mulStabilizerField := by
    have hk := finrank_add_finrank_le_finrank_mul_add_finrank_mulStabilizer_of_isSeparable
      hA_ne_bot hB_ne_bot
    rw [hdim_A, hdim_B, hAB_dim] at hk; omega
  have hstab_le : Module.finrank ℚ (A * B).mulStabilizerField ≤ 2 :=
    (finrank_mulStabilizer_le (mul_ne_bot_of_ne_bot hA_ne_bot hB_ne_bot)).trans_eq hAB_dim
  exact ⟨L, inferInstance, inferInstance, inferInstance, A, B, hfd_A, hfd_B,
    hA_ne_bot, hB_ne_bot, hA_ne_B, hAB_ne_top, hL_dim, hdim_A, hdim_B, hAB_dim, by omega⟩

end Witness

/-! ### Comparison with `Finset.mulStabilizer` on finite field extensions -/

section FinsetComparison

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- For a nonzero `K`-subspace `W` of a finite field extension `L / K`, a unit `u : Lˣ` belongs to
`W.mulStabilizerField` if and only if `u` belongs to the group-theoretic `Finset.mulStabilizer`
(from `PaperLib.Combinatorics.Additive.Kneser`) of the finite set of nonzero elements of `W`
in `Lˣ`. -/
theorem mem_mulStabilizerField_iff_mem_finset_mulStabilizer
    [Fintype L] [DecidableEq L] {W : Submodule K L} (hW : W ≠ ⊥) (u : Lˣ) :
    (u : L) ∈ W.mulStabilizerField ↔
      u ∈ (@Finset.filter Lˣ (fun v : Lˣ ↦ (v : L) ∈ W)
        (Classical.decPred _) Finset.univ).mulStabilizer := by
  classical
  set s : Finset Lˣ := Finset.univ.filter fun v : Lˣ ↦ (v : L) ∈ W
  have hs : s.Nonempty := by
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hW
    exact ⟨Units.mk0 w hw0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have _ : FiniteDimensional K W := Module.Finite.of_finite
  rw [Finset.mem_mulStabilizer_iff hs, mem_mulStabilizer_iff hW]
  constructor
  · intro hu
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [Finset.card_smul_finset])
    rcases Finset.mem_smul_finset.mp hx with ⟨v, hv, rfl⟩
    have hvW : (v : L) ∈ W := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu (v : L) hvW⟩
  · intro hu w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hv : Units.mk0 w hw0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      have huv : u • Units.mk0 w hw0 ∈ s := hu ▸ Finset.smul_mem_smul_finset hv
      simpa using (Finset.mem_filter.mp huv).2

/-- In a finite field extension `L / K`, the group-theoretic `Finset.mulStabilizer` of the nonzero
elements of a nonzero `K`-subspace `W` in `Lˣ` has cardinality one less than
`W.mulStabilizerField` (accounting for `0 ∈ W.mulStabilizerField`). -/
theorem card_finset_mulStabilizer_units_add_one
    [Fintype L] [DecidableEq L] {W : Submodule K L} (hW : W ≠ ⊥) :
    (@Finset.filter Lˣ (fun v : Lˣ ↦ (v : L) ∈ W)
        (Classical.decPred _) Finset.univ).mulStabilizer.card + 1 =
      Nat.card W.mulStabilizerField := by
  classical
  set s : Finset Lˣ := Finset.univ.filter fun v : Lˣ ↦ (v : L) ∈ W
  have _ : Fintype W.mulStabilizerField := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let e : Option s.mulStabilizer ≃ W.mulStabilizerField :=
    { toFun := fun
        | none => 0
        | some u =>
            ⟨(u.1 : L), (mem_mulStabilizerField_iff_mem_finset_mulStabilizer hW u.1).mpr u.2⟩
      invFun := fun x ↦
        if hx : (x : L) = 0 then none
        else some ⟨Units.mk0 (x : L) hx,
          (mem_mulStabilizerField_iff_mem_finset_mulStabilizer hW (Units.mk0 (x : L) hx)).mp
            (by simp)⟩
      left_inv := fun
        | none => by simp
        | some u => by
          have hu0 : (u.1 : L) ≠ 0 := u.1.ne_zero
          simp [hu0]
      right_inv := fun x ↦ by
        by_cases hx : (x : L) = 0
        · ext; simp [hx]
        · ext; simp [hx] }
  have hcard := Fintype.card_congr e
  simpa [Fintype.card_option, Fintype.card_coe] using hcard

end FinsetComparison

end Submodule
