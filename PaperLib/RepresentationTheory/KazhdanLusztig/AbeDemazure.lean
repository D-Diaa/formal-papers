module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.RingTheory.Localization.Basic
public import PaperLib.RepresentationTheory.KazhdanLusztig.AbeRealization
public import PaperLib.RepresentationTheory.KazhdanLusztig.NilHecke
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded Symmetric Algebra, Demazure Operators, and Root Localization

This module develops the equivariant graded polynomial ring `R = Sym_k(h*)` attached to a
`CoxeterPreRealization` over a commutative ring `k` (typically an integral domain), the induced
`W`-action by graded `k`-algebra automorphisms, invariant subalgebras `R^s`, simple Demazure
divided-difference operators `∂_s` via `NilHecke.DemazureOperator`, and the root-localized
`ℤ`-graded algebra `Q = R[α_r⁻¹]`.

All results are proved under standard Lean axioms.

## Main declarations

* `MonodromicSoergel.realizationDoubleHom`, `MonodromicSoergel.realizationRing`,
  `MonodromicSoergel.realizationGrading`: doubled-degree `ℤ`-graded symmetric algebra
  `R = Sym_k(h*)` with `h*` in degree `2`.
* `MonodromicSoergel.CoxeterPreRealization.weylAlgEquiv`,
  `MonodromicSoergel.CoxeterPreRealization.invariantsSubalgebra`,
  `MonodromicSoergel.CoxeterPreRealization.invariantsGrading`,
  `MonodromicSoergel.CoxeterPreRealization.demazureOp`: graded `W`-action on `R`, graded
  invariant subalgebras `R^s`, and degree-`-2` simple Demazure operators `∂_s`.
* `MonodromicSoergel.CoxeterPreRealization.posRootSet`,
  `MonodromicSoergel.CoxeterPreRealization.rootSubmonoid`,
  `MonodromicSoergel.CoxeterPreRealization.realizationFrac`,
  `MonodromicSoergel.CoxeterPreRealization.realizationToFrac`,
  `MonodromicSoergel.CoxeterPreRealization.fracWeylAlgEquiv`,
  `MonodromicSoergel.CoxeterPreRealization.fracGrading`: root-localized ring `Q`, injective
  graded map `R → Q`, induced graded `W`-action, and `ℤ`-graded algebra structure.
-/

public section

noncomputable section

namespace MonodromicSoergel

open CoxeterSystem TwoColorQuantum

/-! ### Graded symmetric algebra `R = Sym(h*)`, invariants, and Demazure operators -/

section GradedRingAndDemazure

section RingAndGrading

variable (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h]

/-- The additive doubling homomorphism `n ↦ 2 * (n : ℤ)` placing `h*` in degree `2`. -/
def realizationDoubleHom : ℕ →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.mulLeft 2)

theorem realizationDoubleHom_def :
    realizationDoubleHom = (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.mulLeft 2) := by
  rfl

@[simp]
theorem realizationDoubleHom_apply (n : ℕ) : realizationDoubleHom n = 2 * (n : ℤ) := by
  rw [realizationDoubleHom_def]
  simp

theorem realizationDoubleHom_injective : Function.Injective realizationDoubleHom := by
  intro a b ha
  simp only [realizationDoubleHom_apply] at ha
  omega

/-- The equivariant polynomial ring `R = Sym_k(h*)` attached to `(k, h)`. -/
abbrev realizationRing : Type _ := SymmetricAlgebra k (Module.Dual k h)

/-- The `ℤ`-grading on `realizationRing k h` placing `h*` in degree `2`:
`R^{2n} = Sym^n(h*)` and `R^d = 0` for `d < 0` or `d` odd. -/
abbrev realizationGrading : ℤ → Submodule k (realizationRing k h) :=
  TauCeti.coarsenGrading (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k h))
    realizationDoubleHom

/-- At an even nonnegative degree `2 * n`, `realizationGrading k h (2 * n)` is
`Sym^n(h*)`. -/
@[simp]
theorem realizationGrading_two_mul (n : ℕ) :
    realizationGrading k h (2 * (n : ℤ)) =
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k h) n := by
  apply le_antisymm
  · refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
    have hmn : m = n := realizationDoubleHom_injective (by simpa using hm)
    subst hmn
    exact le_rfl
  · exact TauCeti.le_coarsenGrading _ realizationDoubleHom n

/-- Negative degrees vanish in `realizationGrading k h`. -/
theorem realizationGrading_eq_bot_of_neg {d : ℤ} (hd : d < 0) :
    realizationGrading k h d = ⊥ := by
  rw [eq_bot_iff]
  refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
  simp only [realizationDoubleHom_apply] at hm
  omega

/-- Odd degrees vanish in `realizationGrading k h`. -/
theorem realizationGrading_eq_bot_of_not_even {d : ℤ} (hd : ¬ Even d) :
    realizationGrading k h d = ⊥ := by
  rw [eq_bot_iff]
  refine TauCeti.coarsenGrading_le_iff.mpr fun m hm ↦ ?_
  exfalso
  apply hd
  refine ⟨m, ?_⟩
  simp only [realizationDoubleHom_apply] at hm
  omega

/-- Every linear element `ι α` (`α ∈ h*`) is homogeneous of degree `2`. -/
theorem ι_mem_realizationGrading_two (α : Module.Dual k h) :
    SymmetricAlgebra.ι k (Module.Dual k h) α ∈ realizationGrading k h 2 := by
  have h2 : (2 : ℤ) = 2 * ((1 : ℕ) : ℤ) := rfl
  rw [h2, realizationGrading_two_mul]
  exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k h) α

/-- The degree-`0` piece is the range of `Algebra.linearMap k (realizationRing k h)`. -/
theorem realizationGrading_zero_eq_range :
    realizationGrading k h 0 = LinearMap.range (Algebra.linearMap k (realizationRing k h)) := by
  have h0 : (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) := rfl
  rw [h0, realizationGrading_two_mul, TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero]
  exact Submodule.one_eq_range

/-- Every scalar lies in degree `0` of `realizationGrading k h`. -/
theorem algebraMap_mem_realizationGrading_zero (c : k) :
    algebraMap k (realizationRing k h) c ∈ realizationGrading k h 0 := by
  rw [realizationGrading_zero_eq_range]
  exact ⟨c, rfl⟩

/-- When `k` is an integral domain and `h` is finite free over `k`, `realizationRing k h` is an
integral domain. -/
theorem isDomain_realizationRing [IsDomain k] [Module.Free k h] [Module.Finite k h] :
    IsDomain (realizationRing k h) :=
  (SymmetricAlgebra.equivMvPolynomial
    (Module.Free.chooseBasis k (Module.Dual k h))).toRingEquiv.isDomain

end RingAndGrading

namespace CoxeterPreRealization

section WeylActionAndDemazure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] (P : CoxeterPreRealization cs k h)

/-- The left `W`-action on `R = Sym_k(h*)` by graded `k`-algebra automorphisms induced by
`P.dualEquiv`. -/
def weylAlgEquiv (w : W) : realizationRing k h ≃ₐ[k] realizationRing k h :=
  SymmetricAlgebra.mapEquiv k (P.dualEquiv w)

theorem weylAlgEquiv_def (w : W) :
    P.weylAlgEquiv w = SymmetricAlgebra.mapEquiv k (P.dualEquiv w) := by
  rfl

theorem weylAlgEquiv_toAlgHom (w : W) :
    (P.weylAlgEquiv w).toAlgHom = SymmetricAlgebra.map k (P.dualEquiv w).toLinearMap := by
  rw [weylAlgEquiv_def, SymmetricAlgebra.mapEquiv_toAlgHom]

theorem weylAlgEquiv_apply (w : W) (f : realizationRing k h) :
    P.weylAlgEquiv w f = SymmetricAlgebra.map k (P.dualEquiv w).toLinearMap f := by
  rw [weylAlgEquiv_def, SymmetricAlgebra.mapEquiv_apply]

@[simp]
theorem weylAlgEquiv_ι (w : W) (α : Module.Dual k h) :
    P.weylAlgEquiv w (SymmetricAlgebra.ι k (Module.Dual k h) α) =
      SymmetricAlgebra.ι k (Module.Dual k h) (P.dualEquiv w α) := by
  rw [weylAlgEquiv_def, SymmetricAlgebra.mapEquiv_ι]

@[simp]
theorem weylAlgEquiv_one (f : realizationRing k h) : P.weylAlgEquiv 1 f = f := by
  have heq : (P.weylAlgEquiv 1).toAlgHom = AlgHom.id k (realizationRing k h) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun α ↦ by simp)
  exact AlgHom.congr_fun heq f

@[simp]
theorem weylAlgEquiv_mul (x y : W) (f : realizationRing k h) :
    P.weylAlgEquiv (x * y) f = P.weylAlgEquiv x (P.weylAlgEquiv y f) := by
  have heq : (P.weylAlgEquiv (x * y)).toAlgHom =
      (P.weylAlgEquiv x).toAlgHom.comp (P.weylAlgEquiv y).toAlgHom :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun α ↦ by simp)
  exact AlgHom.congr_fun heq f

@[simp]
theorem weylAlgEquiv_symm (w : W) : (P.weylAlgEquiv w).symm = P.weylAlgEquiv w⁻¹ := by
  rw [weylAlgEquiv_def, weylAlgEquiv_def, SymmetricAlgebra.mapEquiv_symm, P.dualEquiv_inv]

/-- Every `w : W` preserves every homogeneous piece of `realizationGrading k h`. -/
theorem weylAlgEquiv_mem_realizationGrading (w : W) {d : ℤ} {f : realizationRing k h}
    (hf : f ∈ realizationGrading k h d) :
    P.weylAlgEquiv w f ∈ realizationGrading k h d := by
  by_cases hneg : d < 0
  · rw [realizationGrading_eq_bot_of_neg k h hneg] at hf ⊢
    rw [Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact Submodule.zero_mem _
  · by_cases hev : Even d
    · obtain ⟨m, rfl⟩ := hev
      have heq : m + m = 2 * ((m.toNat : ℕ) : ℤ) := by omega
      rw [heq, realizationGrading_two_mul] at hf ⊢
      rw [weylAlgEquiv_apply]
      exact TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
        (P.dualEquiv w).toLinearMap hf
    · rw [realizationGrading_eq_bot_of_not_even k h hev] at hf ⊢
      rw [Submodule.mem_bot] at hf
      rw [hf, map_zero]
      exact Submodule.zero_mem _

theorem weylAlgEquiv_mem_realizationGrading_iff (w : W) {d : ℤ} {f : realizationRing k h} :
    P.weylAlgEquiv w f ∈ realizationGrading k h d ↔ f ∈ realizationGrading k h d :=
  ⟨fun hf ↦ by
    have hf' := P.weylAlgEquiv_mem_realizationGrading w⁻¹ hf
    rwa [← weylAlgEquiv_mul, inv_mul_cancel, weylAlgEquiv_one] at hf',
   P.weylAlgEquiv_mem_realizationGrading w⟩

/-- The `s`-invariant `k`-subalgebra `R^s ⊆ R` for a simple reflection `s : B`. -/
def invariantsSubalgebra (s : B) : Subalgebra k (realizationRing k h) where
  carrier := {f | P.weylAlgEquiv (cs.simple s) f = f}
  mul_mem' {a b} ha hb := by
    change P.weylAlgEquiv (cs.simple s) (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one _
  add_mem' {a b} ha hb := by
    change P.weylAlgEquiv (cs.simple s) (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero _
  algebraMap_mem' c := (P.weylAlgEquiv _).commutes c

@[simp, grind =]
theorem mem_invariantsSubalgebra (s : B) (f : realizationRing k h) :
    f ∈ P.invariantsSubalgebra s ↔ P.weylAlgEquiv (cs.simple s) f = f := by
  exact Iff.rfl

theorem coe_invariantsSubalgebra (s : B) :
    (P.invariantsSubalgebra s : Set (realizationRing k h)) =
      {f | P.weylAlgEquiv (cs.simple s) f = f} := by
  rfl

/-- The `ℤ`-grading on `P.invariantsSubalgebra s` induced from `realizationGrading k h`. -/
def invariantsGrading (s : B) (d : ℤ) : Submodule k (P.invariantsSubalgebra s) :=
  (realizationGrading k h d).comap (P.invariantsSubalgebra s).val.toLinearMap

theorem invariantsGrading_def (s : B) (d : ℤ) :
    P.invariantsGrading s d =
      (realizationGrading k h d).comap (P.invariantsSubalgebra s).val.toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_invariantsGrading_iff (s : B) (d : ℤ) (x : P.invariantsSubalgebra s) :
    x ∈ P.invariantsGrading s d ↔ (x : realizationRing k h) ∈ realizationGrading k h d := by
  exact Iff.rfl

/-- `P.invariantsGrading s` gives an internal direct-sum decomposition of `R^s`. -/
theorem isInternal_invariantsGrading (s : B) :
    DirectSum.IsInternal (P.invariantsGrading s) := by
  have hf : TauCeti.LinearMap.IsHomogeneous
      (P.weylAlgEquiv (cs.simple s)).toLinearMap
      (realizationGrading k h) (realizationGrading k h) 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro d x hx
    rw [add_zero]
    exact P.weylAlgEquiv_mem_realizationGrading (cs.simple s) hx
  have hhom : ∀ (d : ℤ) (x : realizationRing k h), x ∈ P.invariantsSubalgebra s →
      (DirectSum.decompose (realizationGrading k h) x d : realizationRing k h) ∈
        P.invariantsSubalgebra s := by
    intro d x hx
    rw [mem_invariantsSubalgebra] at hx ⊢
    change (P.weylAlgEquiv (cs.simple s)).toLinearMap
      (DirectSum.decompose (realizationGrading k h) x d : realizationRing k h) = _
    rw [hf.map_decompose, add_zero]
    change (DirectSum.decompose (realizationGrading k h)
      (P.weylAlgEquiv (cs.simple s) x) d : realizationRing k h) = _
    rw [hx]
  exact TauCeti.DirectSum.isInternal_comap (realizationGrading k h) (P.invariantsGrading s)
    (P.invariantsSubalgebra s).val.toLinearMap Subtype.val_injective (fun _ _ ↦ Iff.rfl)
    fun d x ↦ ⟨⟨_, hhom d x.1 x.2⟩, rfl⟩

noncomputable instance instGradedAlgebraInvariantsGrading (s : B) :
    GradedAlgebra (P.invariantsGrading s) where
  toDecomposition :=
    DirectSum.IsInternal.chooseDecomposition _ (P.isInternal_invariantsGrading s)
  one_mem := by
    rw [mem_invariantsGrading_iff]
    simpa using algebraMap_mem_realizationGrading_zero k h 1
  mul_mem {d₁ d₂} {a b} ha hb := by
    rw [mem_invariantsGrading_iff] at ha hb ⊢
    exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) ha hb

section Demazure

private lemma dualEquiv_simple_sub_mem (s : B) (α : Module.Dual k h) :
    α - (P.dualEquiv (cs.simple s)).toLinearMap α ∈ k ∙ P.root s := by
  rw [LinearEquiv.coe_coe, P.dualEquiv_simple, sub_sub_cancel]
  exact Submodule.mem_span_singleton.mpr ⟨α (P.coroot s), rfl⟩

private lemma dualEquiv_simple_invol (s : B) (α : Module.Dual k h) :
    (P.dualEquiv (cs.simple s)).toLinearMap
      ((P.dualEquiv (cs.simple s)).toLinearMap α) = α := by
  simp only [LinearEquiv.coe_coe, ← P.dualEquiv_mul, cs.simple_mul_simple_self, P.dualEquiv_one]

variable [IsDomain k]

/-- Over a domain, `SymmetricAlgebra.ι (P.root s)` is a left-regular element of `R`. -/
theorem isLeftRegular_ι_root (s : B) :
    IsLeftRegular (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)) := by
  have := P.free
  have := P.finite
  exact SymmetricAlgebra.isLeftRegular_ι (P.root_ne_zero s)

/-- The simple Demazure operator `∂_s : R → R` attached to `s : B`, defined via
`NilHecke.DemazureOperator.ofSymmetricAlgebra` on `R = Sym_k(h*)`. -/
def demazureOp (s : B) : NilHecke.DemazureOperator (realizationRing k h) :=
  NilHecke.DemazureOperator.ofSymmetricAlgebra
    (P.dualEquiv (cs.simple s)).toLinearMap
    (dualEquiv_simple_invol P s)
    (P.root s)
    (P.dualEquiv_simple_root s)
    (dualEquiv_simple_sub_mem P s)
    (P.isLeftRegular_ι_root s)

@[simp]
theorem demazureOp_s_eq (s : B) (f : realizationRing k h) :
    (P.demazureOp s).s f = P.weylAlgEquiv (cs.simple s) f := by
  rw [demazureOp, NilHecke.DemazureOperator.ofSymmetricAlgebra_s_apply, ← weylAlgEquiv_apply]

theorem demazureOp_s_def (s : B) :
    (P.demazureOp s).s = (P.weylAlgEquiv (cs.simple s)).toRingHom :=
  RingHom.ext fun f ↦ P.demazureOp_s_eq s f

theorem demazureOp_demazure_eq_dividedDifference (s : B)
    (hσ : ∀ α : Module.Dual k h,
      α - (P.dualEquiv (cs.simple s)).toLinearMap α ∈ k ∙ P.root s)
    (hℓ : IsLeftRegular (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)))
    (f : realizationRing k h) :
    (P.demazureOp s).demazure f =
      SymmetricAlgebra.dividedDifference (P.dualEquiv (cs.simple s)).toLinearMap
        (P.root s) hσ hℓ f := by
  rfl

@[simp]
theorem demazureOp_ι (s : B) (α : Module.Dual k h) :
    (P.demazureOp s).demazure (SymmetricAlgebra.ι k (Module.Dual k h) α) =
      algebraMap k (realizationRing k h) (α (P.coroot s)) := by
  have hc : α - (P.dualEquiv (cs.simple s)).toLinearMap α = α (P.coroot s) • P.root s := by
    rw [LinearEquiv.coe_coe, P.dualEquiv_simple, sub_sub_cancel]
  exact SymmetricAlgebra.dividedDifference_ι hc

theorem demazureOp_ι_root (s : B) :
    (P.demazureOp s).demazure (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)) = 2 := by
  rw [demazureOp_ι, P.pair_self s, map_ofNat]

/-- Fundamental divided-difference identity `α_s · ∂_s(f) = f - s(f)`. -/
theorem ι_root_mul_demazureOp (s : B) (f : realizationRing k h) :
    SymmetricAlgebra.ι k (Module.Dual k h) (P.root s) * (P.demazureOp s).demazure f =
      f - P.weylAlgEquiv (cs.simple s) f := by
  have hmul := SymmetricAlgebra.ι_mul_dividedDifference
    (σ := (P.dualEquiv (cs.simple s)).toLinearMap)
    (ℓ := P.root s) (hσ := dualEquiv_simple_sub_mem P s)
    (hℓ := P.isLeftRegular_ι_root s) f
  rw [← demazureOp_s_eq P s f]
  exact hmul

/-- Characterization of `(P.demazureOp s).demazure f` via the divided-difference equation. -/
theorem demazureOp_demazure_eq_iff (s : B) (f q : realizationRing k h) :
    (P.demazureOp s).demazure f = q ↔
      SymmetricAlgebra.ι k (Module.Dual k h) (P.root s) * q =
        f - P.weylAlgEquiv (cs.simple s) f := by
  rw [demazureOp_demazure_eq_dividedDifference P s (dualEquiv_simple_sub_mem P s)
    (P.isLeftRegular_ι_root s) f, SymmetricAlgebra.dividedDifference_eq_iff,
    weylAlgEquiv_apply]

/-- Twisted Leibniz rule for `∂_s`. -/
theorem demazureOp_mul (s : B) (f g : realizationRing k h) :
    (P.demazureOp s).demazure (f * g) =
      (P.demazureOp s).demazure f * g +
        P.weylAlgEquiv (cs.simple s) f * (P.demazureOp s).demazure g := by
  rw [(P.demazureOp s).demazure_mul, demazureOp_s_eq]

/-- `∂_s` vanishes on scalars. -/
@[simp]
theorem demazureOp_algebraMap (s : B) (c : k) :
    (P.demazureOp s).demazure (algebraMap k (realizationRing k h) c) = 0 :=
  SymmetricAlgebra.dividedDifference_algebraMap c

/-- Skew-symmetry `∂_s(s(f)) = -∂_s(f)`. -/
@[simp]
theorem demazureOp_s (s : B) (f : realizationRing k h) :
    (P.demazureOp s).demazure (P.weylAlgEquiv (cs.simple s) f) =
      -(P.demazureOp s).demazure f := by
  rw [← demazureOp_s_eq, (P.demazureOp s).demazure_s]

/-- `∂_s(f)` is always `s`-invariant. -/
theorem demazureOp_mem_invariants (s : B) (f : realizationRing k h) :
    (P.demazureOp s).demazure f ∈ P.invariantsSubalgebra s := by
  rw [mem_invariantsSubalgebra, ← demazureOp_s_eq]
  exact (P.demazureOp s).s_demazure f

/-- `∂_s` is `R^s`-linear. -/
theorem demazureOp_mul_of_mem_invariants (s : B) {a : realizationRing k h}
    (ha : a ∈ P.invariantsSubalgebra s) (f : realizationRing k h) :
    (P.demazureOp s).demazure (a * f) = a * (P.demazureOp s).demazure f := by
  have ha' : (P.demazureOp s).s a = a := by
    rw [demazureOp_s_eq]
    exact (P.mem_invariantsSubalgebra s a).mp ha
  exact (P.demazureOp s).demazure_mul_of_s_eq_left ha' f

/-- `∂_s` vanishes on `R^s`. -/
theorem demazureOp_eq_zero_of_mem_invariants (s : B) {a : realizationRing k h}
    (ha : a ∈ P.invariantsSubalgebra s) :
    (P.demazureOp s).demazure a = 0 := by
  have ha' : (P.demazureOp s).s a = a := by
    rw [demazureOp_s_eq]
    exact (P.mem_invariantsSubalgebra s a).mp ha
  exact (P.demazureOp s).demazure_of_s_eq ha'

/-- `∂_s ∘ ∂_s = 0`. -/
theorem demazureOp_comp_demazureOp (s : B) :
    (P.demazureOp s).demazure.comp (P.demazureOp s).demazure = 0 :=
  (P.demazureOp s).demazure_comp_demazure

/-- `∂_s` lowers homogeneous degree in `realizationGrading k h` by `2`. -/
theorem demazureOp_mem_realizationGrading (s : B) {d : ℤ} {f : realizationRing k h}
    (hf : f ∈ realizationGrading k h d) :
    (P.demazureOp s).demazure f ∈ realizationGrading k h (d - 2) := by
  by_cases hneg : d < 0
  · rw [realizationGrading_eq_bot_of_neg k h hneg] at hf
    rw [Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact Submodule.zero_mem _
  · by_cases hev : Even d
    · obtain ⟨m, rfl⟩ := hev
      have heq : m + m = 2 * ((m.toNat : ℕ) : ℤ) := by omega
      rw [heq, realizationGrading_two_mul] at hf
      cases hn : m.toNat with
      | zero =>
        have h0 : f ∈ LinearMap.range (Algebra.linearMap k (realizationRing k h)) := by
          rw [← realizationGrading_zero_eq_range,
            show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) from rfl, realizationGrading_two_mul]
          simpa [hn] using hf
        obtain ⟨c, rfl⟩ := h0
        have hinv : algebraMap k (realizationRing k h) c ∈ P.invariantsSubalgebra s :=
          (P.invariantsSubalgebra s).algebraMap_mem c
        rw [Algebra.linearMap_apply, demazureOp_eq_zero_of_mem_invariants P s hinv]
        exact Submodule.zero_mem _
      | succ r =>
        have hdeg : m + m - 2 = 2 * (r : ℤ) := by omega
        rw [hdeg, realizationGrading_two_mul]
        rw [hn] at hf
        exact SymmetricAlgebra.dividedDifference_mem_homogeneousSubmodule hf
    · rw [realizationGrading_eq_bot_of_not_even k h hev] at hf
      rw [Submodule.mem_bot] at hf
      rw [hf, map_zero]
      exact Submodule.zero_mem _

end Demazure

end WeylActionAndDemazure

/-! ### Localization along reflection roots `Q = R[α_r⁻¹]` -/

section RootLocalization

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] (P : CoxeterPreRealization cs k h)

/-- The set of `W`-translates of simple roots `{w(α_s) | w ∈ W, s ∈ B}` inside `R = Sym_k(h*)`.
-/
def posRootSet : Set (realizationRing k h) :=
  {f | ∃ (w : W) (s : B),
    f = P.weylAlgEquiv w (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s))}

theorem posRootSet_def :
    P.posRootSet =
      {f | ∃ (w : W) (s : B),
        f = P.weylAlgEquiv w (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s))} := by
  rfl

@[simp, grind =]
theorem mem_posRootSet_iff (f : realizationRing k h) :
    f ∈ P.posRootSet ↔
      ∃ (w : W) (s : B),
        f = P.weylAlgEquiv w (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)) := by
  exact Iff.rfl

/-- The multiplicative submonoid of `R` generated by all root elements `w(α_s)`. -/
def rootSubmonoid : Submonoid (realizationRing k h) :=
  Submonoid.closure P.posRootSet

theorem rootSubmonoid_def : P.rootSubmonoid = Submonoid.closure P.posRootSet := by
  rfl

theorem mem_rootSubmonoid_iff (f : realizationRing k h) :
    f ∈ P.rootSubmonoid ↔ f ∈ Submonoid.closure P.posRootSet := by
  rw [rootSubmonoid_def]

/-- Each `P.weylAlgEquiv w` maps `P.rootSubmonoid` onto itself. -/
theorem weylAlgEquiv_map_rootSubmonoid (w : W) :
    Submonoid.map (P.weylAlgEquiv w).toRingHom P.rootSubmonoid = P.rootSubmonoid := by
  rw [rootSubmonoid_def, MonoidHom.map_mclosure]
  congr 1
  ext f
  have hcoe : ∀ (u : W) (x : realizationRing k h),
      (P.weylAlgEquiv u).toRingHom x = P.weylAlgEquiv u x := fun _ _ ↦ rfl
  simp only [Set.mem_image, mem_posRootSet_iff, hcoe]
  constructor
  · rintro ⟨g, ⟨u, s, rfl⟩, rfl⟩
    exact ⟨w * u, s, by rw [← P.weylAlgEquiv_mul]⟩
  · rintro ⟨u, s, rfl⟩
    refine ⟨P.weylAlgEquiv (w⁻¹ * u) (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)),
      ⟨w⁻¹ * u, s, rfl⟩, ?_⟩
    rw [← P.weylAlgEquiv_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The root-localized ring `Q = R[α_r⁻¹ : r ∈ R(W)]`. -/
abbrev realizationFrac : Type _ := Localization P.rootSubmonoid

/-- The canonical `k`-algebra homomorphism `R →ₐ[k] Q`. -/
def realizationToFrac : realizationRing k h →ₐ[k] P.realizationFrac :=
  IsScalarTower.toAlgHom k (realizationRing k h) P.realizationFrac

theorem realizationToFrac_def :
    P.realizationToFrac = IsScalarTower.toAlgHom k (realizationRing k h) P.realizationFrac := by
  rfl

@[simp]
theorem realizationToFrac_apply (f : realizationRing k h) :
    P.realizationToFrac f = algebraMap (realizationRing k h) P.realizationFrac f := by
  rfl

/-- Every root element `w(α_s)` becomes a unit in `Q`. -/
theorem isUnit_realizationToFrac_posRoot (w : W) (s : B) :
    IsUnit (P.realizationToFrac
      (P.weylAlgEquiv w (SymmetricAlgebra.ι k (Module.Dual k h) (P.root s)))) := by
  rw [realizationToFrac_apply]
  exact IsLocalization.map_units P.realizationFrac
    (⟨_, (P.mem_rootSubmonoid_iff _).mpr (Submonoid.subset_closure ⟨w, s, rfl⟩)⟩ :
      P.rootSubmonoid)

/-- The induced left action of `W` on `Q` by `k`-algebra automorphisms. -/
def fracWeylAlgEquiv : W →* (P.realizationFrac ≃ₐ[k] P.realizationFrac) where
  toFun w := IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
    (P.weylAlgEquiv w) (weylAlgEquiv_map_rootSubmonoid P w)
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IsLocalization.algHom_ext P.rootSubmonoid
    apply AlgHom.ext
    intro r
    change (IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
        (P.weylAlgEquiv 1) (weylAlgEquiv_map_rootSubmonoid P 1))
        (algebraMap (realizationRing k h) P.realizationFrac r) =
      algebraMap (realizationRing k h) P.realizationFrac r
    rw [IsLocalization.algEquivOfAlgEquiv_eq (S := P.realizationFrac)
      (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P 1) r, P.weylAlgEquiv_one]
  map_mul' x y := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IsLocalization.algHom_ext P.rootSubmonoid
    apply AlgHom.ext
    intro r
    change (IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
        (P.weylAlgEquiv (x * y)) (weylAlgEquiv_map_rootSubmonoid P (x * y)))
        (algebraMap (realizationRing k h) P.realizationFrac r) =
      (IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
          (P.weylAlgEquiv x) (weylAlgEquiv_map_rootSubmonoid P x))
        ((IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
            (P.weylAlgEquiv y) (weylAlgEquiv_map_rootSubmonoid P y))
          (algebraMap (realizationRing k h) P.realizationFrac r))
    rw [IsLocalization.algEquivOfAlgEquiv_eq (S := P.realizationFrac)
        (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P (x * y)) r,
      IsLocalization.algEquivOfAlgEquiv_eq (S := P.realizationFrac)
        (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P y) r,
      IsLocalization.algEquivOfAlgEquiv_eq (S := P.realizationFrac)
        (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P x) _,
      P.weylAlgEquiv_mul]

theorem fracWeylAlgEquiv_apply_eq (w : W) :
    P.fracWeylAlgEquiv w = IsLocalization.algEquivOfAlgEquiv P.realizationFrac P.realizationFrac
      (P.weylAlgEquiv w) (weylAlgEquiv_map_rootSubmonoid P w) := by
  rfl

@[simp]
theorem fracWeylAlgEquiv_apply_algebraMap (w : W) (r : realizationRing k h) :
    P.fracWeylAlgEquiv w (algebraMap (realizationRing k h) P.realizationFrac r) =
      algebraMap (realizationRing k h) P.realizationFrac (P.weylAlgEquiv w r) := by
  rw [fracWeylAlgEquiv_apply_eq]
  exact IsLocalization.algEquivOfAlgEquiv_eq (S := P.realizationFrac)
    (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P w) r

theorem fracWeylAlgEquiv_realizationToFrac (w : W) (r : realizationRing k h) :
    P.fracWeylAlgEquiv w (P.realizationToFrac r) = P.realizationToFrac (P.weylAlgEquiv w r) := by
  rw [realizationToFrac_apply, realizationToFrac_apply, fracWeylAlgEquiv_apply_algebraMap]

@[simp]
theorem fracWeylAlgEquiv_apply_mk' (w : W) (a : realizationRing k h) (m : P.rootSubmonoid) :
    P.fracWeylAlgEquiv w (IsLocalization.mk' P.realizationFrac a m) =
      IsLocalization.mk' P.realizationFrac (P.weylAlgEquiv w a)
        (⟨P.weylAlgEquiv w m, by
          have h := Submonoid.mem_map_of_mem (P.weylAlgEquiv w).toRingHom m.2
          rwa [weylAlgEquiv_map_rootSubmonoid P w] at h⟩ : P.rootSubmonoid) := by
  rw [fracWeylAlgEquiv_apply_eq]
  exact IsLocalization.algEquivOfAlgEquiv_mk' (S := P.realizationFrac)
    (Q := P.realizationFrac) (weylAlgEquiv_map_rootSubmonoid P w) a m

@[simp]
theorem fracWeylAlgEquiv_symm (w : W) :
    (P.fracWeylAlgEquiv w).symm = P.fracWeylAlgEquiv w⁻¹ := by
  ext q
  apply (P.fracWeylAlgEquiv w).injective
  simp only [AlgEquiv.apply_symm_apply]
  symm
  change (P.fracWeylAlgEquiv w * P.fracWeylAlgEquiv w⁻¹) q = q
  rw [← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

/-- The natural `ℤ`-grading on `Q = R[α_r⁻¹]`: an element lies in degree `n` if it can be
written as `a / m` with `m ∈ P.rootSubmonoid` homogeneous of degree `d` and `a ∈ R^{n + d}`. -/
def fracGrading (n : ℤ) : Submodule k P.realizationFrac where
  carrier := {q | ∃ (d : ℤ) (a : realizationRing k h) (m : P.rootSubmonoid),
    (m : realizationRing k h) ∈ realizationGrading k h d ∧
    a ∈ realizationGrading k h (n + d) ∧
    q = IsLocalization.mk' P.realizationFrac a m}
  zero_mem' := ⟨0, 0, 1, by simpa using algebraMap_mem_realizationGrading_zero k h 1,
    Submodule.zero_mem _, by simp⟩
  add_mem' {q₁ q₂} h₁ h₂ := by
    obtain ⟨d₁, a₁, m₁, hm₁, ha₁, rfl⟩ := h₁
    obtain ⟨d₂, a₂, m₂, hm₂, ha₂, rfl⟩ := h₂
    refine ⟨d₁ + d₂, a₁ * m₂ + a₂ * m₁, m₁ * m₂, ?_, ?_, ?_⟩
    · exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) hm₁ hm₂
    · have h1 : a₁ * m₂ ∈ realizationGrading k h (n + (d₁ + d₂)) := by
        rw [show n + (d₁ + d₂) = (n + d₁) + d₂ by omega]
        exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) ha₁ hm₂
      have h2 : a₂ * m₁ ∈ realizationGrading k h (n + (d₁ + d₂)) := by
        rw [show n + (d₁ + d₂) = (n + d₂) + d₁ by omega]
        exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) ha₂ hm₁
      exact Submodule.add_mem _ h1 h2
    · exact (IsLocalization.mk'_add a₁ a₂ m₁ m₂).symm
  smul_mem' c q hq := by
    obtain ⟨d, a, m, hm, ha, rfl⟩ := hq
    refine ⟨d, c • a, m, hm, Submodule.smul_mem _ c ha, ?_⟩
    rw [Algebra.smul_def (R := k) (A := P.realizationFrac),
      IsScalarTower.algebraMap_apply k (realizationRing k h) P.realizationFrac,
      IsLocalization.mk'_eq_mul_mk'_one (M := P.rootSubmonoid) a m, ← mul_assoc, ← map_mul,
      ← Algebra.smul_def (R := k) (A := realizationRing k h),
      ← IsLocalization.mk'_eq_mul_mk'_one (M := P.rootSubmonoid) (c • a) m]

@[simp, grind =]
theorem mem_fracGrading_iff (n : ℤ) (q : P.realizationFrac) :
    q ∈ P.fracGrading n ↔
      ∃ (d : ℤ) (a : realizationRing k h) (m : P.rootSubmonoid),
        (m : realizationRing k h) ∈ realizationGrading k h d ∧
        a ∈ realizationGrading k h (n + d) ∧
        q = IsLocalization.mk' P.realizationFrac a m := by
  exact Iff.rfl

theorem coe_fracGrading (n : ℤ) :
    (P.fracGrading n : Set P.realizationFrac) =
      {q | ∃ (d : ℤ) (a : realizationRing k h) (m : P.rootSubmonoid),
        (m : realizationRing k h) ∈ realizationGrading k h d ∧
        a ∈ realizationGrading k h (n + d) ∧
        q = IsLocalization.mk' P.realizationFrac a m} := by
  rfl

/-- `R → Q` sends `realizationGrading k h n` into `P.fracGrading n`. -/
theorem realizationToFrac_mem_fracGrading {n : ℤ} {a : realizationRing k h}
    (ha : a ∈ realizationGrading k h n) :
    P.realizationToFrac a ∈ P.fracGrading n := by
  rw [mem_fracGrading_iff]
  exact ⟨0, a, 1, by simpa using algebraMap_mem_realizationGrading_zero k h 1,
    by simpa using ha, (IsLocalization.mk'_one P.realizationFrac a).symm⟩

/-- Every `w : W` preserves every homogeneous piece of `P.fracGrading`. -/
theorem fracWeylAlgEquiv_mem_fracGrading (w : W) {n : ℤ} {q : P.realizationFrac}
    (hq : q ∈ P.fracGrading n) : P.fracWeylAlgEquiv w q ∈ P.fracGrading n := by
  rw [mem_fracGrading_iff] at hq ⊢
  obtain ⟨d, a, m, hm, ha, rfl⟩ := hq
  rw [fracWeylAlgEquiv_apply_mk']
  refine ⟨d, P.weylAlgEquiv w a,
    ⟨P.weylAlgEquiv w m, by
      have h := Submonoid.mem_map_of_mem (P.weylAlgEquiv w).toRingHom m.2
      rwa [weylAlgEquiv_map_rootSubmonoid P w] at h⟩,
    P.weylAlgEquiv_mem_realizationGrading w hm,
    P.weylAlgEquiv_mem_realizationGrading w ha, rfl⟩

section LocalizationDomainAndGrading

variable [IsDomain k]

/-- Over a domain, every element of `P.rootSubmonoid` is a nonzerodivisor in `R`. -/
theorem rootSubmonoid_le_nonZeroDivisors :
    P.rootSubmonoid ≤ nonZeroDivisors (realizationRing k h) := by
  have := P.free
  have := P.finite
  have : IsDomain (realizationRing k h) := isDomain_realizationRing k h
  rw [rootSubmonoid_def, Submonoid.closure_le]
  rintro f ⟨w, s, rfl⟩
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  rw [map_eq_zero_iff _ (P.weylAlgEquiv w).injective] at h0
  have hroot0 : P.root s = 0 := SymmetricAlgebra.ι_injective k (Module.Dual k h)
    (h0.trans (map_zero _).symm)
  exact P.root_ne_zero s hroot0

/-- Over a domain, the localization map `R → Q` is injective. -/
theorem realizationToFrac_injective : Function.Injective P.realizationToFrac :=
  IsLocalization.injective P.realizationFrac (rootSubmonoid_le_nonZeroDivisors P)

omit [IsDomain k] in
private lemma mem_posRootSet_closure_homogeneous (x : realizationRing k h)
    (hx : x ∈ Submonoid.closure P.posRootSet) :
    ∃ d : ℤ, x ∈ realizationGrading k h d := by
  induction hx using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨w, s, rfl⟩ := hf
    exact ⟨2, P.weylAlgEquiv_mem_realizationGrading w (ι_mem_realizationGrading_two k h _)⟩
  | one =>
    exact ⟨0, by simpa using algebraMap_mem_realizationGrading_zero k h 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hx₁⟩ := hx
    obtain ⟨d₂, hy₂⟩ := hy
    exact ⟨d₁ + d₂, SetLike.GradedMul.mul_mem (A := realizationGrading k h) hx₁ hy₂⟩

omit [IsDomain k] in
private lemma rootSubmonoid_homogeneous (m : P.rootSubmonoid) :
    ∃ d : ℤ, (m : realizationRing k h) ∈ realizationGrading k h d := by
  have hm : (m : realizationRing k h) ∈ Submonoid.closure P.posRootSet := by
    rw [← rootSubmonoid_def]
    exact m.2
  exact mem_posRootSet_closure_homogeneous P (m : realizationRing k h) hm

omit [IsDomain k] in
private lemma prod_rootSubmonoid_mem_realizationGrading (t : Finset ℤ)
    (f : ℤ → P.rootSubmonoid) (g : ℤ → ℤ)
    (hf : ∀ i ∈ t, (f i : realizationRing k h) ∈ realizationGrading k h (g i)) :
    ((∏ i ∈ t, f i : P.rootSubmonoid) : realizationRing k h) ∈
      realizationGrading k h (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using algebraMap_mem_realizationGrading_zero k h 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Submonoid.coe_mul]
    exact SetLike.GradedMul.mul_mem (A := realizationGrading k h)
      (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over a domain, `P.fracGrading` gives an internal direct-sum decomposition of `Q`. -/
theorem isInternal_fracGrading : DirectSum.IsInternal (P.fracGrading) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    have hrep : ∀ i : ℤ, ∃ (d : ℤ) (a : realizationRing k h) (m : P.rootSubmonoid),
        i ∈ s →
          (m : realizationRing k h) ∈ realizationGrading k h d ∧
          a ∈ realizationGrading k h (i + d) ∧
          v i = IsLocalization.mk' P.realizationFrac a m := fun i ↦ by
      by_cases hi : i ∈ s
      · obtain ⟨d, a, m, hm, ha, hvi⟩ := (P.mem_fracGrading_iff i (v i)).mp (hv i hi)
        exact ⟨d, a, m, fun _ ↦ ⟨hm, ha, hvi⟩⟩
      · exact ⟨0, 0, 1, fun h ↦ absurd h hi⟩
    let d : ℤ → ℤ := fun i ↦ (hrep i).choose
    let a : ℤ → realizationRing k h := fun i ↦ (hrep i).choose_spec.choose
    let m : ℤ → P.rootSubmonoid := fun i ↦ (hrep i).choose_spec.choose_spec.choose
    have hspec : ∀ i ∈ s,
        (m i : realizationRing k h) ∈ realizationGrading k h (d i) ∧
        a i ∈ realizationGrading k h (i + d i) ∧
        v i = IsLocalization.mk' P.realizationFrac (a i) (m i) := fun i hi ↦
      (hrep i).choose_spec.choose_spec.choose_spec hi
    let M : P.rootSubmonoid := ∏ j ∈ s, m j
    let D : ℤ := ∑ j ∈ s, d j
    let Mi : ℤ → P.rootSubmonoid := fun i ↦ ∏ j ∈ s.erase i, m j
    let Di : ℤ → ℤ := fun i ↦ ∑ j ∈ s.erase i, d j
    have hterm : ∀ i ∈ s,
        algebraMap (realizationRing k h) P.realizationFrac M * v i =
          algebraMap (realizationRing k h) P.realizationFrac
            (a i * (Mi i : realizationRing k h)) := by
      intro i hi
      have hM_split : m i * Mi i = M := Finset.mul_prod_erase s m hi
      have hvi_eq : v i = IsLocalization.mk' P.realizationFrac (a i) (m i) := (hspec i hi).2.2
      calc
        algebraMap (realizationRing k h) P.realizationFrac M * v i
            = algebraMap (realizationRing k h) P.realizationFrac (Mi i : realizationRing k h) *
                (algebraMap (realizationRing k h) P.realizationFrac (m i : realizationRing k h) *
                  IsLocalization.mk' P.realizationFrac (a i) (m i)) := by
              rw [hvi_eq, ← hM_split, Submonoid.coe_mul, mul_comm (m i : realizationRing k h),
                map_mul, mul_assoc]
        _ = algebraMap (realizationRing k h) P.realizationFrac
              (a i * (Mi i : realizationRing k h)) := by
            rw [IsLocalization.mk'_spec', ← map_mul, mul_comm]
    have hsumR : ∑ i ∈ s, a i * (Mi i : realizationRing k h) = 0 := by
      apply P.realizationToFrac_injective
      simp only [realizationToFrac_apply, map_sum, map_zero]
      calc
        ∑ i ∈ s, algebraMap (realizationRing k h) P.realizationFrac
            (a i * (Mi i : realizationRing k h))
            = ∑ i ∈ s, algebraMap (realizationRing k h) P.realizationFrac M * v i :=
              Finset.sum_congr rfl fun i hi ↦ (hterm i hi).symm
        _ = algebraMap (realizationRing k h) P.realizationFrac M * ∑ i ∈ s, v i := by
            rw [Finset.mul_sum]
        _ = 0 := by rw [hsum, mul_zero]
    have hindR : iSupIndep (realizationGrading k h) :=
      (DirectSum.Decomposition.isInternal (realizationGrading k h)).submodule_iSupIndep
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hindR
    let w : ℤ → realizationRing k h := fun n ↦
      if n - D ∈ s then a (n - D) * (Mi (n - D) : realizationRing k h) else 0
    have hw_mem : ∀ n ∈ s.image (· + D), w n ∈ realizationGrading k h n := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have hsub : i + D - D = i := by ring
      simp only [w, hsub, hi, ↓reduceIte]
      have hMi : (Mi i : realizationRing k h) ∈ realizationGrading k h (Di i) :=
        prod_rootSubmonoid_mem_realizationGrading P (s.erase i) m d
          fun j hj ↦ (hspec j (Finset.mem_of_mem_erase hj)).1
      have hdeg : i + D = (i + d i) + Di i := by
        have hD : d i + Di i = D := Finset.add_sum_erase s d hi
        omega
      rw [hdeg]
      exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) (hspec i hi).2.1 hMi
    have hw_sum : ∑ n ∈ s.image (· + D), w n = 0 := by
      rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
      calc
        ∑ i ∈ s, w (i + D) = ∑ i ∈ s, a i * (Mi i : realizationRing k h) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [w, hi]
        _ = 0 := hsumR
    have hw_zero := hindR (s.image (· + D)) w hw_mem hw_sum
    intro i hi
    have hzero_i : a i * (Mi i : realizationRing k h) = 0 := by
      have h := hw_zero (i + D) (Finset.mem_image_of_mem _ hi)
      simpa [w, hi] using h
    have hunit : IsUnit (algebraMap (realizationRing k h) P.realizationFrac M) :=
      IsLocalization.map_units P.realizationFrac M
    have hprod_zero : algebraMap (realizationRing k h) P.realizationFrac M * v i = 0 := by
      rw [hterm i hi, hzero_i, map_zero]
    exact hunit.mul_right_eq_zero.mp hprod_zero
  · rw [eq_top_iff]
    intro q _
    obtain ⟨⟨a, m⟩, hq⟩ := IsLocalization.mk'_surjective P.rootSubmonoid q
    dsimp only at hq
    subst hq
    obtain ⟨d, hm⟩ := rootSubmonoid_homogeneous P m
    have ha_sum : ∑ i ∈ (DirectSum.decompose (realizationGrading k h) a).support,
        (DirectSum.decompose (realizationGrading k h) a i : realizationRing k h) = a :=
      DirectSum.sum_support_decompose (realizationGrading k h) a
    have hq_sum : IsLocalization.mk' P.realizationFrac a m =
        ∑ i ∈ (DirectSum.decompose (realizationGrading k h) a).support,
          IsLocalization.mk' P.realizationFrac
            (DirectSum.decompose (realizationGrading k h) a i : realizationRing k h) m := by
      conv_lhs => rw [← ha_sum]
      rw [IsLocalization.mk'_eq_mul_mk'_one, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (IsLocalization.mk'_eq_mul_mk'_one _ _).symm
    rw [hq_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine Submodule.mem_iSup_of_mem (i - d) ?_
    rw [mem_fracGrading_iff]
    refine ⟨d, (DirectSum.decompose (realizationGrading k h) a i : realizationRing k h), m,
      hm, ?_, rfl⟩
    rw [show (i - d) + d = i by omega]
    exact (DirectSum.decompose (realizationGrading k h) a i).2

noncomputable instance instGradedAlgebraFracGrading : GradedAlgebra P.fracGrading where
  one_mem := by
    rw [mem_fracGrading_iff]
    exact ⟨0, 1, 1, by simpa using algebraMap_mem_realizationGrading_zero k h 1,
      by simpa using algebraMap_mem_realizationGrading_zero k h 1,
      by rw [IsLocalization.mk'_one, map_one]⟩
  mul_mem {i j} {q₁ q₂} h₁ h₂ := by
    rw [mem_fracGrading_iff] at h₁ h₂ ⊢
    obtain ⟨d₁, a₁, m₁, hm₁, ha₁, rfl⟩ := h₁
    obtain ⟨d₂, a₂, m₂, hm₂, ha₂, rfl⟩ := h₂
    refine ⟨d₁ + d₂, a₁ * a₂, m₁ * m₂, ?_, ?_,
      (IsLocalization.mk'_mul P.realizationFrac a₁ a₂ m₁ m₂).symm⟩
    · exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) hm₁ hm₂
    · rw [show (i + j) + (d₁ + d₂) = (i + d₁) + (j + d₂) by omega]
      exact SetLike.GradedMul.mul_mem (A := realizationGrading k h) ha₁ ha₂
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ (isInternal_fracGrading P)

end LocalizationDomainAndGrading

end RootLocalization

end CoxeterPreRealization

end GradedRingAndDemazure

end MonodromicSoergel

end
