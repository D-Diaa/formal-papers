/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Graded-Commutative Symmetric Algebra on One Degree-`d` Generator

For a commutative ring `k` and degree `d : ℕ`, this module formalizes (under standard Lean axioms)
the graded-commutative symmetric algebra on one generator of degree `d`, modeled uniformly across
all characteristics as the quotient `k[X] ⧸ gradedSymOneIdeal k d` (where the defining ideal is `⊥`
when `Even d` and `Ideal.span {Polynomial.X ^ 2}` when `Odd d`):

1. **Graded boundedness**: `PaperLib.LinearAlgebra.IsGradedBounded` characterizes `ℕ`-indexed
   families `M` that are eventually `Subsingleton`.
2. **Defining ideal, quotient algebra, and degree pieces**:
   `PaperLib.LinearAlgebra.gradedSymOneIdeal`, `PaperLib.LinearAlgebra.GradedSymOne`, and
   `PaperLib.LinearAlgebra.gradedSymOnePiece`, together with characteristic-free parity formulas
   `gradedSymOneIdeal_of_even` and `gradedSymOneIdeal_of_odd`.
3. **Algebra isomorphisms**: `PaperLib.LinearAlgebra.gradedSymOneEvenEquivPolynomial` for even
   `d` and `PaperLib.LinearAlgebra.gradedSymOneOddEquivExteriorAlgebra` for odd `d` over any
   commutative ring `k` (including characteristic `2`).
4. **Boundedness characterization and contrasts**: `subsingleton_gradedSymOnePiece_of_odd`,
   `not_subsingleton_gradedSymOnePiece_of_even`, `isGradedBounded_gradedSymOnePiece_iff`,
   `isGradedBounded_gradedSymOnePiece_one`, `not_isGradedBounded_gradedSymOnePiece_two`, and
   concrete witnesses over `ℚ` and `ZMod 2`.

## Main definitions

* `PaperLib.LinearAlgebra.IsGradedBounded`: predicate that an `ℕ`-indexed family of types is
  eventually subsingleton.
* `PaperLib.LinearAlgebra.gradedSymOneIdeal`: defining ideal of the one-generator
  graded-commutative symmetric algebra (`⊥` for even `d`, `Ideal.span {X ^ 2}` for odd `d`).
* `PaperLib.LinearAlgebra.GradedSymOne`: the quotient `k`-algebra `k[X] ⧸ gradedSymOneIdeal k d`.
* `PaperLib.LinearAlgebra.gradedSymOnePiece`: degree-`n` homogeneous `k`-submodule of
  `GradedSymOne k d` spanned by classes of `X ^ m` with `m * d = n`.
* `PaperLib.LinearAlgebra.gradedSymOneEvenEquivPolynomial`: `k`-algebra equivalence
  `GradedSymOne k d ≃ₐ[k] k[X]` for even `d`.
* `PaperLib.LinearAlgebra.gradedSymOneOddEquivExteriorAlgebra`: `k`-algebra equivalence
  `GradedSymOne k d ≃ₐ[k] ExteriorAlgebra k k` for odd `d` in all characteristics.

## Main results

* `PaperLib.LinearAlgebra.isGradedBounded_iff`
* `PaperLib.LinearAlgebra.gradedSymOneIdeal_of_even`,
  `PaperLib.LinearAlgebra.gradedSymOneIdeal_of_odd`
* `PaperLib.LinearAlgebra.gradedSymOneEvenEquivPolynomial_mk`,
  `PaperLib.LinearAlgebra.gradedSymOneEvenEquivPolynomial_symm_apply`,
  `PaperLib.LinearAlgebra.gradedSymOneOddEquivExteriorAlgebra_mk_X`,
  `PaperLib.LinearAlgebra.gradedSymOneOddEquivExteriorAlgebra_symm_ι`
* `PaperLib.LinearAlgebra.subsingleton_gradedSymOnePiece_of_odd`,
  `PaperLib.LinearAlgebra.not_subsingleton_gradedSymOnePiece_of_even`
* `PaperLib.LinearAlgebra.isGradedBounded_gradedSymOnePiece_iff`,
  `PaperLib.LinearAlgebra.isGradedBounded_gradedSymOnePiece_one`,
  `PaperLib.LinearAlgebra.not_isGradedBounded_gradedSymOnePiece_two`
* `PaperLib.LinearAlgebra.gradedSymOne_rat_bounded_contrast`,
  `PaperLib.LinearAlgebra.gradedSymOne_zmod2_bounded_contrast`

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, New York,
  doi:10.1007/978-1-4612-5350-1.

## Tags

graded symmetric algebra, graded commutativity, exterior algebra, polynomial quotient,
graded boundedness
-/

public section

namespace PaperLib.LinearAlgebra

universe u

section GradedBounded

/-- An `ℕ`-indexed family of types `M` is graded bounded if `M n` is a subsingleton for all
sufficiently large `n`. -/
def IsGradedBounded (M : ℕ → Type u) : Prop :=
  ∃ N, ∀ n, N ≤ n → Subsingleton (M n)

/-- Characterization of `PaperLib.LinearAlgebra.IsGradedBounded`. -/
@[grind =]
lemma isGradedBounded_iff (M : ℕ → Type u) :
    IsGradedBounded M ↔ ∃ N, ∀ n, N ≤ n → Subsingleton (M n) :=
  Iff.rfl

end GradedBounded

section GradedSymOneDefs

/-- Defining ideal of the graded-commutative symmetric algebra on one degree-`d` generator:
`⊥` when `Even d` and `Ideal.span {Polynomial.X ^ 2}` when `Odd d`. -/
noncomputable def gradedSymOneIdeal (k : Type u) [CommRing k] (d : ℕ) : Ideal (Polynomial k) := by
  classical
  exact if Even d then ⊥ else Ideal.span {Polynomial.X ^ 2}

/-- The graded-commutative symmetric algebra on one degree-`d` generator over `k`, defined as
`k[X] ⧸ gradedSymOneIdeal k d`. -/
abbrev GradedSymOne (k : Type u) [CommRing k] (d : ℕ) : Type u :=
  Polynomial k ⧸ gradedSymOneIdeal k d

/-- Degree-`n` homogeneous `k`-submodule of `GradedSymOne k d`, spanned by the quotient classes of
`X ^ m` for `m : ℕ` satisfying `m * d = n`. -/
noncomputable def gradedSymOnePiece (k : Type u) [CommRing k] (d n : ℕ) :
    Submodule k (GradedSymOne k d) :=
  Submodule.span k
    {y | ∃ m : ℕ, m * d = n ∧ y = Ideal.Quotient.mk (gradedSymOneIdeal k d) (Polynomial.X ^ m)}

/-- For even `d`, `gradedSymOneIdeal k d` is the zero ideal `⊥`. -/
lemma gradedSymOneIdeal_of_even (k : Type u) [CommRing k] {d : ℕ} (hd : Even d) :
    gradedSymOneIdeal k d = ⊥ := by
  classical
  simp [gradedSymOneIdeal, hd]

/-- For odd `d`, `gradedSymOneIdeal k d` is the principal ideal `Ideal.span {Polynomial.X ^ 2}`,
valid over every commutative ring `k` regardless of characteristic. -/
lemma gradedSymOneIdeal_of_odd (k : Type u) [CommRing k] {d : ℕ} (hd : Odd d) :
    gradedSymOneIdeal k d = Ideal.span {Polynomial.X ^ 2} := by
  classical
  simp [gradedSymOneIdeal, Nat.not_even_iff_odd.mpr hd]

end GradedSymOneDefs

section AlgebraEquivs

private noncomputable def gradedSymOneEvenToPoly (k : Type u) [CommRing k] {d : ℕ}
    (hd : Even d) : GradedSymOne k d →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ (gradedSymOneIdeal k d) (AlgHom.id k (Polynomial k)) fun f hf ↦ by
    rwa [gradedSymOneIdeal_of_even k hd, Submodule.mem_bot] at hf

private lemma gradedSymOneEvenToPoly_mk (k : Type u) [CommRing k] {d : ℕ} (hd : Even d)
    (f : Polynomial k) :
    gradedSymOneEvenToPoly k hd (Ideal.Quotient.mk (gradedSymOneIdeal k d) f) = f := by
  unfold gradedSymOneEvenToPoly
  rfl

/-- When `d` is even, `GradedSymOne k d` is canonically isomorphic as a `k`-algebra to
`Polynomial k`. -/
noncomputable def gradedSymOneEvenEquivPolynomial (k : Type u) [CommRing k] {d : ℕ}
    (hd : Even d) : GradedSymOne k d ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom (gradedSymOneEvenToPoly k hd)
    (Ideal.Quotient.mkₐ k (gradedSymOneIdeal k d))
    (Polynomial.algHom_ext <| gradedSymOneEvenToPoly_mk k hd Polynomial.X)
    (Ideal.Quotient.algHom_ext _ <| Polynomial.algHom_ext <| by
      change Ideal.Quotient.mk (gradedSymOneIdeal k d)
          (gradedSymOneEvenToPoly k hd
            (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X)) =
        Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X
      rw [gradedSymOneEvenToPoly_mk])

/-- On a quotient class, `gradedSymOneEvenEquivPolynomial k hd` returns the underlying
polynomial. -/
@[simp]
lemma gradedSymOneEvenEquivPolynomial_mk (k : Type u) [CommRing k] {d : ℕ} (hd : Even d)
    (f : Polynomial k) :
    gradedSymOneEvenEquivPolynomial k hd
      (Ideal.Quotient.mk (gradedSymOneIdeal k d) f) = f := by
  change gradedSymOneEvenToPoly k hd (Ideal.Quotient.mk (gradedSymOneIdeal k d) f) = f
  exact gradedSymOneEvenToPoly_mk k hd f

/-- The inverse of `gradedSymOneEvenEquivPolynomial k hd` sends a polynomial `f` to its quotient
class in `GradedSymOne k d`. -/
@[simp]
lemma gradedSymOneEvenEquivPolynomial_symm_apply (k : Type u) [CommRing k] {d : ℕ}
    (hd : Even d) (f : Polynomial k) :
    (gradedSymOneEvenEquivPolynomial k hd).symm f =
      Ideal.Quotient.mk (gradedSymOneIdeal k d) f := by
  change (Ideal.Quotient.mkₐ k (gradedSymOneIdeal k d)) f = _
  rfl

private noncomputable def gradedSymOneOddToExterior (k : Type u) [CommRing k] {d : ℕ}
    (hd : Odd d) : GradedSymOne k d →ₐ[k] ExteriorAlgebra k k :=
  Ideal.Quotient.liftₐ (gradedSymOneIdeal k d)
    (Polynomial.aeval (ExteriorAlgebra.ι k (1 : k))) fun f hf ↦ by
      rw [gradedSymOneIdeal_of_odd k hd, Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      rw [map_mul, map_pow, Polynomial.aeval_X, sq, ExteriorAlgebra.ι_sq_zero, zero_mul]

private lemma gradedSymOneOddToExterior_mk (k : Type u) [CommRing k] {d : ℕ} (hd : Odd d)
    (f : Polynomial k) :
    gradedSymOneOddToExterior k hd (Ideal.Quotient.mk (gradedSymOneIdeal k d) f) =
      Polynomial.aeval (ExteriorAlgebra.ι k (1 : k)) f := by
  unfold gradedSymOneOddToExterior
  rfl

private noncomputable def exteriorToGradedSymOneOdd (k : Type u) [CommRing k] {d : ℕ}
    (hd : Odd d) : ExteriorAlgebra k k →ₐ[k] GradedSymOne k d :=
  ExteriorAlgebra.lift k
    ⟨(LinearMap.id : k →ₗ[k] k).smulRight
      (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X), fun c ↦ by
      simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
      calc
        (c • Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X) *
            (c • Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X)
            = (c * c) • (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X *
                Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X) := by
              rw [smul_mul_smul_comm]
        _ = (c * c) • Ideal.Quotient.mk (gradedSymOneIdeal k d) (Polynomial.X ^ 2) := by
              rw [← map_mul, sq]
        _ = 0 := by
              have hX2 : Polynomial.X ^ 2 ∈ gradedSymOneIdeal k d := by
                rw [gradedSymOneIdeal_of_odd k hd]
                exact Ideal.subset_span rfl
              rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hX2, smul_zero]⟩

/-- When `d` is odd, `GradedSymOne k d` is canonically isomorphic as a `k`-algebra to
`ExteriorAlgebra k k` over any commutative ring `k` (including characteristic `2`). -/
noncomputable def gradedSymOneOddEquivExteriorAlgebra (k : Type u) [CommRing k] {d : ℕ}
    (hd : Odd d) : GradedSymOne k d ≃ₐ[k] ExteriorAlgebra k k :=
  AlgEquiv.ofAlgHom (gradedSymOneOddToExterior k hd) (exteriorToGradedSymOneOdd k hd)
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun c ↦ by
      change gradedSymOneOddToExterior k hd
          (exteriorToGradedSymOneOdd k hd (ExteriorAlgebra.ι k c)) =
        ExteriorAlgebra.ι k c
      simp only [exteriorToGradedSymOneOdd, ExteriorAlgebra.lift_ι_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply]
      rw [map_smul, gradedSymOneOddToExterior_mk, Polynomial.aeval_X, ← map_smul,
        smul_eq_mul, mul_one])
    (Ideal.Quotient.algHom_ext _ <| Polynomial.algHom_ext <| by
      change exteriorToGradedSymOneOdd k hd
          (gradedSymOneOddToExterior k hd
            (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X)) =
        Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X
      rw [gradedSymOneOddToExterior_mk, Polynomial.aeval_X, exteriorToGradedSymOneOdd,
        ExteriorAlgebra.lift_ι_apply]
      simp)

/-- `gradedSymOneOddEquivExteriorAlgebra k hd` maps the generator class `X` to
`ExteriorAlgebra.ι k 1`. -/
@[simp]
lemma gradedSymOneOddEquivExteriorAlgebra_mk_X (k : Type u) [CommRing k] {d : ℕ} (hd : Odd d) :
    gradedSymOneOddEquivExteriorAlgebra k hd
        (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X) =
      ExteriorAlgebra.ι k (1 : k) := by
  change gradedSymOneOddToExterior k hd
      (Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X) =
    ExteriorAlgebra.ι k (1 : k)
  rw [gradedSymOneOddToExterior_mk, Polynomial.aeval_X]

/-- `(gradedSymOneOddEquivExteriorAlgebra k hd).symm` maps `ExteriorAlgebra.ι k c` to
`c • Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X`. -/
@[simp]
lemma gradedSymOneOddEquivExteriorAlgebra_symm_ι (k : Type u) [CommRing k] {d : ℕ}
    (hd : Odd d) (c : k) :
    (gradedSymOneOddEquivExteriorAlgebra k hd).symm (ExteriorAlgebra.ι k c) =
      c • Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X := by
  change exteriorToGradedSymOneOdd k hd (ExteriorAlgebra.ι k c) =
    c • Ideal.Quotient.mk (gradedSymOneIdeal k d) Polynomial.X
  rw [exteriorToGradedSymOneOdd, ExteriorAlgebra.lift_ι_apply]
  rfl

end AlgebraEquivs

section Boundedness

/-- For odd `d`, every degree `n ∉ {0, d}` of `gradedSymOnePiece k d` is subsingleton because
`X ^ m = 0` in `GradedSymOne k d` for all `m ≥ 2`. -/
lemma subsingleton_gradedSymOnePiece_of_odd (k : Type u) [CommRing k] {d n : ℕ} (hd : Odd d)
    (h0 : n ≠ 0) (hdn : n ≠ d) :
    Subsingleton (gradedSymOnePiece k d n) := by
  have hbot : gradedSymOnePiece k d n = ⊥ := by
    rw [gradedSymOnePiece, Submodule.span_eq_bot]
    rintro y ⟨m, hmd, rfl⟩
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · exact False.elim (h0 (by simpa using hmd.symm))
      · exact False.elim (hdn (by simpa using hmd.symm))
      · omega
    have hmem : Polynomial.X ^ m ∈ gradedSymOneIdeal k d := by
      rw [gradedSymOneIdeal_of_odd k hd, Ideal.mem_span_singleton]
      exact pow_dvd_pow Polynomial.X hm2
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [hbot]
  infer_instance

/-- For nontrivial `k` and even `d`, every degree `m * d` of `gradedSymOnePiece k d` contains the
nonzero class of `X ^ m` and is therefore not subsingleton. -/
lemma not_subsingleton_gradedSymOnePiece_of_even (k : Type u) [CommRing k] [Nontrivial k]
    {d : ℕ} (hd : Even d) (m : ℕ) :
    ¬ Subsingleton (gradedSymOnePiece k d (m * d)) := by
  intro hsub
  let y : gradedSymOnePiece k d (m * d) :=
    ⟨Ideal.Quotient.mk (gradedSymOneIdeal k d) (Polynomial.X ^ m),
      Submodule.subset_span ⟨m, rfl, rfl⟩⟩
  have hy0 : y = 0 := Subsingleton.elim y 0
  have hmk0 : Ideal.Quotient.mk (gradedSymOneIdeal k d) (Polynomial.X ^ m) = 0 :=
    congrArg Subtype.val hy0
  have hmem : Polynomial.X ^ m ∈ gradedSymOneIdeal k d :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hmk0
  rw [gradedSymOneIdeal_of_even k hd, Submodule.mem_bot] at hmem
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff m) hmem
  simp at hcoeff

/-- For nontrivial `k` and `1 ≤ d`, the graded family `gradedSymOnePiece k d` is graded bounded
if and only if `d` is odd. -/
theorem isGradedBounded_gradedSymOnePiece_iff (k : Type u) [CommRing k] [Nontrivial k] {d : ℕ}
    (hd : 1 ≤ d) :
    IsGradedBounded (fun n ↦ gradedSymOnePiece k d n) ↔ Odd d := by
  constructor
  · rintro ⟨N, hN⟩
    by_contra hnot
    exact not_subsingleton_gradedSymOnePiece_of_even k (Nat.not_odd_iff_even.mp hnot) N
      (hN (N * d) (Nat.le_mul_of_pos_right N hd))
  · intro hodd
    exact ⟨d + 1, fun n hn ↦
      subsingleton_gradedSymOnePiece_of_odd k hodd (by omega) (by omega)⟩

/-- At `d = 1`, `gradedSymOnePiece k 1` is graded bounded over any commutative ring `k`. -/
theorem isGradedBounded_gradedSymOnePiece_one (k : Type u) [CommRing k] :
    IsGradedBounded (fun n ↦ gradedSymOnePiece k 1 n) :=
  ⟨2, fun _ hn ↦ subsingleton_gradedSymOnePiece_of_odd k odd_one (by omega) (by omega)⟩

/-- At `d = 2`, `gradedSymOnePiece k 2` is not graded bounded for any nontrivial commutative
ring `k`. -/
theorem not_isGradedBounded_gradedSymOnePiece_two (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ IsGradedBounded (fun n ↦ gradedSymOnePiece k 2 n) := by
  rw [isGradedBounded_gradedSymOnePiece_iff k (by omega)]
  decide

end Boundedness

section Contrasts

/-- Over `ℚ`, `gradedSymOnePiece ℚ 1` is graded bounded whereas `gradedSymOnePiece ℚ 2` is not
graded bounded. -/
theorem gradedSymOne_rat_bounded_contrast :
    IsGradedBounded (fun n ↦ gradedSymOnePiece ℚ 1 n) ∧
      ¬ IsGradedBounded (fun n ↦ gradedSymOnePiece ℚ 2 n) :=
  ⟨isGradedBounded_gradedSymOnePiece_one ℚ,
    not_isGradedBounded_gradedSymOnePiece_two ℚ⟩

/-- Over `ZMod 2` (characteristic `2`), `gradedSymOnePiece (ZMod 2) 1` is graded bounded whereas
`gradedSymOnePiece (ZMod 2) 2` is not graded bounded. -/
theorem gradedSymOne_zmod2_bounded_contrast :
    IsGradedBounded (fun n ↦ gradedSymOnePiece (ZMod 2) 1 n) ∧
      ¬ IsGradedBounded (fun n ↦ gradedSymOnePiece (ZMod 2) 2 n) :=
  ⟨isGradedBounded_gradedSymOnePiece_one (ZMod 2),
    not_isGradedBounded_gradedSymOnePiece_two (ZMod 2)⟩

end Contrasts

end PaperLib.LinearAlgebra
