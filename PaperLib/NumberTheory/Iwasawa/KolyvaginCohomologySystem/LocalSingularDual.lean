module

public import PaperLib.NumberTheory.Selmer.Defs
public import PaperLib.NumberTheory.Selmer.Duality
public import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Local Finite/Singular Cohomology, Comparison Isomorphisms, and Global Reciprocity

Local cohomological finite/singular decompositions, finite-singular comparison isomorphisms,
local Tate / global Poitou–Tate reciprocity annihilation theorems, and DVR modulo-`ϖ^m`
orthogonal height bounds for Kolyvagin cohomology systems, proved under standard Lean axioms.

## Main declarations

* `PaperLib.KolyvaginCohomologySystem.localFiniteSubgroup`, `LocalSingularQuotient`,
  `singularProj`, `singularResEquivRange`: unramified subgroup `H¹_f` and singular quotient
  `H¹_s` in continuous cohomology `TauCeti.ContCohomology.H1`.
* `PaperLib.KolyvaginCohomologySystem.LocalFiniteSingularSplit`, `FiniteSingularComparison`,
  `cyclicProductLocalSplit`, `cyclicProductFiniteSingularComparison`: direct-sum splitting
  `H¹ = H¹_f ⊕ H¹_tr`, comparison isomorphism `H¹_f ≃ₗ[R] H¹_s`, and cyclic-product model.
* `PaperLib.KolyvaginCohomologySystem.localSingularFinitePairing`,
  `globalReciprocity_sum_singular_eq_zero`, `globalReciprocity_single_prime_annihilation`,
  `globalReciprocity_two_prime_annihilation`,
  `globalReciprocity_strictify_single_prime_annihilation`: local pairing and global
  reciprocity annihilation theorems.
* `PaperLib.KolyvaginCohomologySystem.length_quotient_span_pow_eq`,
  `submodule_eq_pow_smul_top_of_length`, `annihilator_perp_le_pow_smul_top`,
  `length_le_pHeight_of_orthogonal_equiv`, `length_le_pHeight_of_strictify_reciprocity`:
  DVR modulo-`ϖ^m` submodule classification and orthogonal height-drop bounds.
* `PaperLib.KolyvaginCohomologySystem.exists_nontrivial_cyclicProduct_finiteSingularComparison`,
  `exists_nontrivial_two_prime_reciprocity_and_height_bound`,
  `exists_failure_without_globalReciprocity`, `exists_failure_without_orthogonality`:
  non-vacuity and sharpness witnesses.
-/

public section

namespace PaperLib.KolyvaginCohomologySystem

open scoped Pointwise
open TauCeti.ContCohomology

/-! ### Section 1: Local finite subgroup and singular quotient in continuous cohomology -/

section ContinuousCohomologyLocal

variable (Gq : Type*) [Group Gq] [TopologicalSpace Gq]
  (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction Gq A] [ContinuousSMul Gq A]
  (Iq : Subgroup Gq) [Iq.Normal]
  [ContinuousSMul (Gq ⧸ Iq) (FixedPoints.addSubgroup Iq A)]

/-- The local unramified (finite) subgroup `H¹_f(G_q, A)` as the image of inflation. -/
noncomputable def localFiniteSubgroup : AddSubgroup (H1 Gq A) := (explicitInfl1 Gq A Iq).range

/-- Definitional equation for `localFiniteSubgroup`. -/
theorem localFiniteSubgroup_def :
    localFiniteSubgroup Gq A Iq = (explicitInfl1 Gq A Iq).range := by rw [localFiniteSubgroup]

/-- By inflation-restriction exactness, `localFiniteSubgroup` equals the kernel of restriction. -/
theorem localFiniteSubgroup_eq_ker_res :
    localFiniteSubgroup Gq A Iq = (explicitRes1 Gq A Iq).ker := by
  rw [localFiniteSubgroup_def]; exact explicitInfRes_exact Gq A Iq

/-- Membership in `localFiniteSubgroup` is vanishing of restriction to inertia. -/
@[simp] theorem mem_localFiniteSubgroup_iff {x : H1 Gq A} :
    x ∈ localFiniteSubgroup Gq A Iq ↔ explicitRes1 Gq A Iq x = 0 := by
  rw [localFiniteSubgroup_eq_ker_res, AddMonoidHom.mem_ker]

/-- The local singular quotient `H¹_s(G_q, A) = H¹(G_q, A) ⧸ H¹_f(G_q, A)`. -/
abbrev LocalSingularQuotient : Type _ := H1 Gq A ⧸ localFiniteSubgroup Gq A Iq

/-- The canonical projection `H¹(G_q, A) →+ H¹_s(G_q, A)`. -/
noncomputable def singularProj : H1 Gq A →+ LocalSingularQuotient Gq A Iq :=
  QuotientAddGroup.mk' (localFiniteSubgroup Gq A Iq)

/-- Definitional equation for `singularProj`. -/
theorem singularProj_def :
    singularProj Gq A Iq = QuotientAddGroup.mk' (localFiniteSubgroup Gq A Iq) := by
  rw [singularProj]

/-- Evaluation of `singularProj` on a cohomology class. -/
@[simp] theorem singularProj_apply (x : H1 Gq A) :
    singularProj Gq A Iq x = (x : LocalSingularQuotient Gq A Iq) := by rw [singularProj_def]; rfl

/-- The singular projection vanishes on `x` iff `x ∈ localFiniteSubgroup`. -/
theorem singularProj_eq_zero_iff {x : H1 Gq A} :
    singularProj Gq A Iq x = 0 ↔ x ∈ localFiniteSubgroup Gq A Iq := by
  rw [singularProj_def, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']

/-- Canonical additive isomorphism from `LocalSingularQuotient` onto `(explicitRes1).range`. -/
noncomputable def singularResEquivRange :
    LocalSingularQuotient Gq A Iq ≃+ (explicitRes1 Gq A Iq).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (localFiniteSubgroup_eq_ker_res Gq A Iq)).trans
    (QuotientAddGroup.quotientKerEquivRange (explicitRes1 Gq A Iq))

/-- Evaluation of `singularResEquivRange` on a singular class recovers restriction to inertia. -/
theorem coe_singularResEquivRange_apply_mk (x : H1 Gq A) :
    (singularResEquivRange Gq A Iq (singularProj Gq A Iq x) : H1 Iq A) =
      explicitRes1 Gq A Iq x := by
  simp [singularResEquivRange, singularProj]

end ContinuousCohomologyLocal

/-! ### Section 2: Direct-sum splitting `H¹ = H¹_f ⊕ H¹_tr` and finite-singular comparison -/

section DirectSumSplitting

variable (R : Type*) (H : Type*) [Ring R] [AddCommGroup H] [Module R H]

/-- A direct-sum splitting `H = H_f ⊕ H_tr` of a local cohomology `R`-module. -/
@[ext] structure LocalFiniteSingularSplit where
  /-- The finite (unramified) submodule `H_f`. -/
  finiteSub : Submodule R H
  /-- The transverse submodule `H_tr` complementary to `H_f`. -/
  transverseSub : Submodule R H
  /-- Direct-sum complementarity `H = H_f ⊕ H_tr`. -/
  isCompl : IsCompl finiteSub transverseSub

namespace LocalFiniteSingularSplit

variable {R H} (s : LocalFiniteSingularSplit R H)

/-- Canonical `R`-linear projection `H →ₗ[R] H_f` along `H_tr`. -/
noncomputable def projFinite : H →ₗ[R] s.finiteSub :=
  s.finiteSub.projectionOnto s.transverseSub s.isCompl

/-- Definitional equation for `projFinite`. -/
theorem projFinite_def : s.projFinite = s.finiteSub.projectionOnto s.transverseSub s.isCompl := by
  rw [projFinite]

/-- Canonical `R`-linear projection `H →ₗ[R] H_tr` along `H_f`. -/
noncomputable def projTransverse : H →ₗ[R] s.transverseSub :=
  s.transverseSub.projectionOnto s.finiteSub s.isCompl.symm

/-- Definitional equation for `projTransverse`. -/
theorem projTransverse_def :
    s.projTransverse = s.transverseSub.projectionOnto s.finiteSub s.isCompl.symm := by
  rw [projTransverse]

/-- Canonical `R`-linear projection `H →ₗ[R] H ⧸ H_f` onto the singular quotient. -/
def projSingular : H →ₗ[R] (H ⧸ s.finiteSub) := s.finiteSub.mkQ

/-- Definitional equation for `projSingular`. -/
theorem projSingular_def : s.projSingular = s.finiteSub.mkQ := by rw [projSingular]

/-- Canonical `R`-linear isomorphism `H_tr ≃ₗ[R] H ⧸ H_f`. -/
noncomputable def transverseEquivSingular : s.transverseSub ≃ₗ[R] (H ⧸ s.finiteSub) :=
  (s.finiteSub.quotientEquivOfIsCompl s.transverseSub s.isCompl).symm

/-- Definitional equation for `transverseEquivSingular`. -/
theorem transverseEquivSingular_def :
    s.transverseEquivSingular =
      (s.finiteSub.quotientEquivOfIsCompl s.transverseSub s.isCompl).symm := by
  rw [transverseEquivSingular]

/-- Canonical `R`-linear direct-sum isomorphism `H ≃ₗ[R] H_f × (H ⧸ H_f)`. -/
noncomputable def directSumEquiv : H ≃ₗ[R] s.finiteSub × (H ⧸ s.finiteSub) :=
  (s.finiteSub.prodEquivOfIsCompl s.transverseSub s.isCompl).symm.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R s.finiteSub) s.transverseEquivSingular)

/-- Projection onto `H_f` restricts to the identity on `H_f`. -/
@[simp] theorem projFinite_coe (x : s.finiteSub) : s.projFinite (x : H) = x := by
  rw [projFinite_def]; exact Submodule.projectionOnto_apply_left s.isCompl x

/-- Projection onto `H_tr` restricts to the identity on `H_tr`. -/
@[simp] theorem projTransverse_coe (y : s.transverseSub) : s.projTransverse (y : H) = y := by
  rw [projTransverse_def]; exact Submodule.projectionOnto_apply_left s.isCompl.symm y

/-- Every element of `H` is the sum of its finite and transverse projections. -/
@[simp] theorem projFinite_add_projTransverse (h : H) :
    (s.projFinite h : H) + (s.projTransverse h : H) = h := by
  have h1 := (s.finiteSub.prodEquivOfIsCompl s.transverseSub s.isCompl).apply_symm_apply h
  rw [Submodule.prodEquivOfIsCompl_symm_apply, Submodule.coe_prodEquivOfIsCompl'] at h1
  rw [projFinite_def, projTransverse_def]; exact h1

/-- The singular projection vanishes on `h` iff `h ∈ H_f`. -/
@[simp] theorem projSingular_eq_zero_iff_mem_finite (h : H) :
    s.projSingular h = 0 ↔ h ∈ s.finiteSub := by
  rw [projSingular_def]; exact Submodule.Quotient.mk_eq_zero s.finiteSub

/-- `transverseEquivSingular` sends `y ∈ H_tr` to its singular class `projSingular y`. -/
@[simp] theorem transverseEquivSingular_apply (y : s.transverseSub) :
    s.transverseEquivSingular y = s.projSingular (y : H) := by
  rw [transverseEquivSingular_def, projSingular_def]
  change (s.finiteSub.quotientEquivOfIsCompl s.transverseSub s.isCompl).symm y =
    Submodule.Quotient.mk (y : H)
  rw [LinearEquiv.symm_apply_eq]
  exact (Submodule.quotientEquivOfIsCompl_apply_mk_right s.isCompl y).symm

/-- Applying `projSingular` to the transverse lift of a singular class recovers that class. -/
@[simp] theorem projSingular_transverseEquivSingular_symm (z : H ⧸ s.finiteSub) :
    s.projSingular (s.transverseEquivSingular.symm z : H) = z := by
  rw [← s.transverseEquivSingular_apply, LinearEquiv.apply_symm_apply]

/-- The inverse of `transverseEquivSingular` on `projSingular h` is `projTransverse h`. -/
@[simp] theorem transverseEquivSingular_symm_projSingular (h : H) :
    s.transverseEquivSingular.symm (s.projSingular h) = s.projTransverse h := by
  rw [transverseEquivSingular_def, projSingular_def, projTransverse_def]
  exact Submodule.quotientEquivOfIsCompl_apply_mk s.isCompl h

/-- `directSumEquiv` sends `h` to `(projFinite h, projSingular h)`. -/
@[simp] theorem directSumEquiv_apply (h : H) :
    s.directSumEquiv h = (s.projFinite h, s.projSingular h) := by
  rw [directSumEquiv, LinearEquiv.trans_apply, Submodule.prodEquivOfIsCompl_symm_apply,
    LinearEquiv.prodCongr_apply]
  refine Prod.ext (by rw [projFinite_def]; rfl) ?_
  dsimp only
  rw [← projTransverse_def, ← s.transverseEquivSingular_symm_projSingular h,
    LinearEquiv.apply_symm_apply]

/-- The inverse of `directSumEquiv` reconstructs an element from its finite and singular parts. -/
@[simp] theorem directSumEquiv_symm_apply (p : s.finiteSub × (H ⧸ s.finiteSub)) :
    s.directSumEquiv.symm p = (p.1 : H) + (s.transverseEquivSingular.symm p.2 : H) := by
  simp [directSumEquiv]

end LocalFiniteSingularSplit

variable (A : Type*) [AddCommGroup A] [Module R A]

/-- A finite-singular comparison datum at a prime `q`: a direct-sum splitting `H = H_f ⊕ H_tr`
with `R`-linear Frobenius evaluation `H_f ≃ₗ[R] A` and tame-inertia evaluation `H_s ≃ₗ[R] A`. -/
structure FiniteSingularComparison where
  /-- The underlying direct-sum splitting `H = H_f ⊕ H_tr`. -/
  split : LocalFiniteSingularSplit R H
  /-- Evaluation of finite classes at Frobenius, `H_f ≃ₗ[R] A`. -/
  finiteEval : split.finiteSub ≃ₗ[R] A
  /-- Evaluation of singular classes at a tame-inertia generator, `H_s ≃ₗ[R] A`. -/
  singularEval : (H ⧸ split.finiteSub) ≃ₗ[R] A

namespace FiniteSingularComparison

variable {R H A} (c : FiniteSingularComparison R H A)

/-- The canonical finite-singular comparison isomorphism `φ_q^{fs} : H_f ≃ₗ[R] H_s`. -/
def finiteSingularEquiv : c.split.finiteSub ≃ₗ[R] (H ⧸ c.split.finiteSub) :=
  c.finiteEval.trans c.singularEval.symm

/-- Definitional equation for `finiteSingularEquiv`. -/
theorem finiteSingularEquiv_def :
    c.finiteSingularEquiv = c.finiteEval.trans c.singularEval.symm := by rw [finiteSingularEquiv]

/-- Application formula for `finiteSingularEquiv`. -/
@[simp] theorem finiteSingularEquiv_apply (x : c.split.finiteSub) :
    c.finiteSingularEquiv x = c.singularEval.symm (c.finiteEval x) := by
  rw [finiteSingularEquiv_def]; rfl

/-- Singular evaluation after `finiteSingularEquiv` agrees with Frobenius evaluation. -/
theorem singularEval_finiteSingularEquiv (x : c.split.finiteSub) :
    c.singularEval (c.finiteSingularEquiv x) = c.finiteEval x := by
  rw [finiteSingularEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Inverse application formula for `finiteSingularEquiv`. -/
@[simp] theorem finiteSingularEquiv_symm_apply (z : H ⧸ c.split.finiteSub) :
    c.finiteSingularEquiv.symm z = c.finiteEval.symm (c.singularEval z) := by
  rw [finiteSingularEquiv_def]; rfl

/-- The finite-singular comparison isomorphism preserves `Module.length`. -/
theorem length_finite_eq_length_singular :
    Module.length R c.split.finiteSub = Module.length R (H ⧸ c.split.finiteSub) :=
  c.finiteSingularEquiv.length_eq

end FiniteSingularComparison

end DirectSumSplitting

section CommRingComparison

variable {R H A : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup A] [Module R A]

/-- The finite-singular comparison isomorphism preserves `ϖ`-height (`Module.pHeight`). -/
theorem FiniteSingularComparison.pHeight_finiteSingularEquiv
    (c : FiniteSingularComparison R H A) (ϖ : R) (x : c.split.finiteSub) :
    Module.pHeight ϖ (c.finiteSingularEquiv x) = Module.pHeight ϖ x :=
  c.finiteSingularEquiv.pHeight_apply ϖ x

/-- The finite-singular comparison isomorphism preserves `ϖ`-exponent (`Module.pExponent`). -/
theorem FiniteSingularComparison.pExponent_finiteSingularEquiv
    (c : FiniteSingularComparison R H A) (ϖ : R) (x : c.split.finiteSub) :
    Module.pExponent ϖ (c.finiteSingularEquiv x) = Module.pExponent ϖ x :=
  c.finiteSingularEquiv.pExponent_apply ϖ x

end CommRingComparison

/-! ### Section 3: Concrete instantiation on `H¹(Multiplicative (ZMod d × ZMod d), A)` -/

section CyclicProductCohomology

/-- The Frobenius generator `(1, 0)` in `Multiplicative (ZMod d × ZMod d)`. -/
def cyclicProductFrobGen (d : ℕ) : Multiplicative (ZMod d × ZMod d) :=
  Multiplicative.ofAdd ((1 : ZMod d), (0 : ZMod d))

/-- Defining equation of `cyclicProductFrobGen`. -/
theorem cyclicProductFrobGen_def (d : ℕ) :
    cyclicProductFrobGen d = Multiplicative.ofAdd ((1 : ZMod d), (0 : ZMod d)) := by
  rw [cyclicProductFrobGen]

/-- The tame-inertia generator `(0, 1)` in `Multiplicative (ZMod d × ZMod d)`. -/
def cyclicProductInertiaGen (d : ℕ) : Multiplicative (ZMod d × ZMod d) :=
  Multiplicative.ofAdd ((0 : ZMod d), (1 : ZMod d))

/-- Defining equation of `cyclicProductInertiaGen`. -/
theorem cyclicProductInertiaGen_def (d : ℕ) :
    cyclicProductInertiaGen d = Multiplicative.ofAdd ((0 : ZMod d), (1 : ZMod d)) := by
  rw [cyclicProductInertiaGen]

/-- The tame-inertia subgroup `{0} × ZMod d` inside `Multiplicative (ZMod d × ZMod d)`. -/
def cyclicProductInertiaSubgroup (d : ℕ) : Subgroup (Multiplicative (ZMod d × ZMod d)) where
  carrier := {g | (Multiplicative.toAdd g).1 = 0}
  mul_mem' {a b} ha hb := by
    change (Multiplicative.toAdd (a * b)).1 = 0
    rw [toAdd_mul, Prod.fst_add, ha, hb, add_zero]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change (Multiplicative.toAdd a⁻¹).1 = 0; rw [toAdd_inv, Prod.fst_neg, ha, neg_zero]

/-- Membership in `cyclicProductInertiaSubgroup d` is vanishing of the first coordinate. -/
@[simp] theorem mem_cyclicProductInertiaSubgroup_iff {d : ℕ}
    {g : Multiplicative (ZMod d × ZMod d)} :
    g ∈ cyclicProductInertiaSubgroup d ↔ (Multiplicative.toAdd g).1 = 0 := by
  rw [cyclicProductInertiaSubgroup]; rfl

/-- The inertia generator lies in `cyclicProductInertiaSubgroup d`. -/
theorem cyclicProductInertiaGen_mem (d : ℕ) :
    cyclicProductInertiaGen d ∈ cyclicProductInertiaSubgroup d := by
  rw [mem_cyclicProductInertiaSubgroup_iff, cyclicProductInertiaGen, toAdd_ofAdd]

private lemma zmod_add_val_smul {d : ℕ} [NeZero d] {A : Type*} [AddCommGroup A]
    (hd : ∀ a : A, d • a = 0) (u v : ZMod d) (a : A) :
    (u + v).val • a = u.val • a + v.val • a := by
  have h0 : (d * ((u.val + v.val) / d)) • a = 0 := by rw [mul_comm, mul_nsmul, hd]
  rw [ZMod.val_add, ← zero_add (((u.val + v.val) % d) • a), ← h0, ← add_nsmul, Nat.div_add_mod,
    add_nsmul]

private lemma zmod_one_val_smul {d : ℕ} [NeZero d] {A : Type*} [AddCommGroup A]
    (hd : ∀ a : A, d • a = 0) (a : A) : (1 : ZMod d).val • a = a := by
  by_cases hd1 : d = 1
  · subst hd1; have ha0 : a = 0 := by simpa using hd a
    simp [ha0]
  · have : Fact (1 < d) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne d)) (Ne.symm hd1)⟩
    rw [ZMod.val_one d, one_nsmul]

private lemma cyclicProduct_monoidHom_eq {d : ℕ} [NeZero d]
    [TopologicalSpace (Multiplicative (ZMod d × ZMod d))]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (φ : ContinuousMonoidHom (Multiplicative (ZMod d × ZMod d)) (Multiplicative A))
    (g : Multiplicative (ZMod d × ZMod d)) :
    Multiplicative.toAdd (φ g) =
      (Multiplicative.toAdd g).1.val • Multiplicative.toAdd (φ (cyclicProductFrobGen d)) +
        (Multiplicative.toAdd g).2.val • Multiplicative.toAdd (φ (cyclicProductInertiaGen d)) := by
  set p := Multiplicative.toAdd g
  have hg : g = cyclicProductFrobGen d ^ p.1.val * cyclicProductInertiaGen d ^ p.2.val := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_pow, cyclicProductFrobGen, cyclicProductInertiaGen, toAdd_ofAdd,
      Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
      ZMod.natCast_zmod_val]; exact Prod.ext rfl rfl
  conv_lhs => rw [hg]
  rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]

section CyclicProductEval

variable {d : ℕ} [TopologicalSpace (Multiplicative (ZMod d × ZMod d))]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction (Multiplicative (ZMod d × ZMod d)) A]
  [ContinuousSMul (Multiplicative (ZMod d × ZMod d)) A]
  (htriv : ∀ (g : Multiplicative (ZMod d × ZMod d)) (a : A), g • a = a)

/-- Evaluation of a trivial-action class in `H¹(Multiplicative (ZMod d × ZMod d), A)` at
Frobenius `(1, 0)`. -/
noncomputable def cyclicProductFrobEval : H1 (Multiplicative (ZMod d × ZMod d)) A →ₗ[ℤ] A :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ Multiplicative.toAdd
        ((Additive.toMul (H1EquivOfSmulEqSelf htriv x)) (cyclicProductFrobGen d))
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }

/-- Evaluation of a trivial-action class in `H¹(Multiplicative (ZMod d × ZMod d), A)` at
tame inertia `(0, 1)`. -/
noncomputable def cyclicProductInertiaEval : H1 (Multiplicative (ZMod d × ZMod d)) A →ₗ[ℤ] A :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ Multiplicative.toAdd
        ((Additive.toMul (H1EquivOfSmulEqSelf htriv x)) (cyclicProductInertiaGen d))
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }

/-- On a `1`-cocycle, `cyclicProductFrobEval` evaluates at `cyclicProductFrobGen d`. -/
@[simp] theorem cyclicProductFrobEval_mk (c : Z1 (Multiplicative (ZMod d × ZMod d)) A) :
    cyclicProductFrobEval htriv (c : H1 (Multiplicative (ZMod d × ZMod d)) A) =
      (c : Multiplicative (ZMod d × ZMod d) → A) (cyclicProductFrobGen d) := by
  rw [cyclicProductFrobEval]
  change Multiplicative.toAdd
      ((Additive.toMul (H1EquivOfSmulEqSelf htriv (c : H1 _ A))) (cyclicProductFrobGen d)) = _
  rw [H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]

/-- On a `1`-cocycle, `cyclicProductInertiaEval` evaluates at `cyclicProductInertiaGen d`. -/
@[simp] theorem cyclicProductInertiaEval_mk (c : Z1 (Multiplicative (ZMod d × ZMod d)) A) :
    cyclicProductInertiaEval htriv (c : H1 (Multiplicative (ZMod d × ZMod d)) A) =
      (c : Multiplicative (ZMod d × ZMod d) → A) (cyclicProductInertiaGen d) := by
  rw [cyclicProductInertiaEval]
  change Multiplicative.toAdd ((Additive.toMul (H1EquivOfSmulEqSelf htriv (c : H1 _ A)))
    (cyclicProductInertiaGen d)) = _
  rw [H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]

/-- Under trivial action, `localFiniteSubgroup` equals `ker (cyclicProductInertiaEval)`. -/
theorem localFiniteSubgroup_cyclicProduct_eq_ker_inertiaEval [NeZero d]
    [ContinuousSMul
      (Multiplicative (ZMod d × ZMod d) ⧸ cyclicProductInertiaSubgroup d)
      (FixedPoints.addSubgroup (cyclicProductInertiaSubgroup d) A)] :
    (localFiniteSubgroup (Multiplicative (ZMod d × ZMod d)) A
      (cyclicProductInertiaSubgroup d)).toIntSubmodule =
      LinearMap.ker (cyclicProductInertiaEval htriv) := by
  ext x
  change x ∈ localFiniteSubgroup _ A (cyclicProductInertiaSubgroup d) ↔
    cyclicProductInertiaEval htriv x = 0
  rw [mem_localFiniteSubgroup_iff]
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff, cyclicProductInertiaEval_mk]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hc0 ↦ ⟨0, fun n ↦ ?_⟩⟩
    · have h := hm ⟨cyclicProductInertiaGen d, cyclicProductInertiaGen_mem d⟩
      rw [cocyclesMap1_apply, show (⟨cyclicProductInertiaGen d, cyclicProductInertiaGen_mem d⟩ :
          cyclicProductInertiaSubgroup d) • m = m from htriv _ m, sub_self] at h
      exact h.symm
    · rw [cocyclesMap1_apply, smul_zero, sub_self, AddMonoidHom.id_apply]
      have hn1 : (Multiplicative.toAdd (n : Multiplicative (ZMod d × ZMod d))).1 = 0 := n.2
      have hφ := cyclicProduct_monoidHom_eq
        (Additive.toMul (Z1EquivOfSmulEqSelf htriv c)) (n : Multiplicative (ZMod d × ZMod d))
      simp only [Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd] at hφ
      change (0 : A) = (c : Multiplicative (ZMod d × ZMod d) → A) (n : Multiplicative _)
      rw [hφ, hn1, ZMod.val_zero, zero_smul, zero_add, hc0, smul_zero]

end CyclicProductEval

section CyclicProductDiscrete

variable {d : ℕ} [NeZero d] [TopologicalSpace (Multiplicative (ZMod d × ZMod d))]
  [DiscreteTopology (Multiplicative (ZMod d × ZMod d))]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction (Multiplicative (ZMod d × ZMod d)) A]
  [ContinuousSMul (Multiplicative (ZMod d × ZMod d)) A]

private noncomputable def cyclicProductMkHom (hd : ∀ a : A, d • a = 0) (ab : A × A) :
    ContinuousMonoidHom (Multiplicative (ZMod d × ZMod d)) (Multiplicative A) where
  toMonoidHom := MonoidHom.mk'
    (fun g ↦ Multiplicative.ofAdd
      ((Multiplicative.toAdd g).1.val • ab.1 + (Multiplicative.toAdd g).2.val • ab.2))
    (fun x y ↦ by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zmod_add_val_smul hd, ← ofAdd_add]
      congr 1; abel)
  continuous_toFun := continuous_of_discreteTopology

variable (htriv : ∀ (g : Multiplicative (ZMod d × ZMod d)) (a : A), g • a = a)
  (hd : ∀ a : A, d • a = 0)

private noncomputable def cyclicProductProdToH1 :
    A × A →ₗ[ℤ] H1 (Multiplicative (ZMod d × ZMod d)) A :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun ab ↦ (H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul (cyclicProductMkHom hd ab))
      map_zero' := by
        rw [← map_zero (H1EquivOfSmulEqSelf htriv).symm]
        congr 1; apply Additive.toMul.injective; ext g; simp [cyclicProductMkHom]
      map_add' := fun ab₁ ab₂ ↦ by
        rw [← map_add (H1EquivOfSmulEqSelf htriv).symm]
        congr 1; apply Additive.toMul.injective; ext g
        change Multiplicative.ofAdd ((Multiplicative.toAdd g).1.val • (ab₁.1 + ab₂.1) +
            (Multiplicative.toAdd g).2.val • (ab₁.2 + ab₂.2)) =
          (Multiplicative.ofAdd ((Multiplicative.toAdd g).1.val • ab₁.1 +
            (Multiplicative.toAdd g).2.val • ab₁.2) : Multiplicative A) *
          Multiplicative.ofAdd ((Multiplicative.toAdd g).1.val • ab₂.1 +
            (Multiplicative.toAdd g).2.val • ab₂.2)
        rw [← ofAdd_add]; congr 1; simp only [smul_add]; abel }

/-- Explicit `ℤ`-linear isomorphism `H¹(Multiplicative (ZMod d × ZMod d), A) ≃ₗ[ℤ] A × A`
by evaluating trivial-action `1`-cocycles at the Frobenius and tame-inertia generators. -/
noncomputable def cyclicProductH1EquivProd :
    H1 (Multiplicative (ZMod d × ZMod d)) A ≃ₗ[ℤ] A × A :=
  LinearEquiv.ofLinearMap
    ((cyclicProductFrobEval htriv).prod (cyclicProductInertiaEval htriv))
    (cyclicProductProdToH1 htriv hd)
    (LinearMap.ext fun ab ↦ Prod.ext
      (by
        change Multiplicative.toAdd ((Additive.toMul ((H1EquivOfSmulEqSelf htriv)
          ((H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul (cyclicProductMkHom hd ab)))))
          (cyclicProductFrobGen d)) = ab.1
        rw [AddEquiv.apply_symm_apply]
        simp [cyclicProductMkHom, cyclicProductFrobGen, zmod_one_val_smul hd])
      (by
        change Multiplicative.toAdd ((Additive.toMul ((H1EquivOfSmulEqSelf htriv)
          ((H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul (cyclicProductMkHom hd ab)))))
          (cyclicProductInertiaGen d)) = ab.2
        rw [AddEquiv.apply_symm_apply]
        simp [cyclicProductMkHom, cyclicProductInertiaGen, zmod_one_val_smul hd]))
    (LinearMap.ext fun x ↦ by
      apply (H1EquivOfSmulEqSelf htriv).injective
      change (H1EquivOfSmulEqSelf htriv) ((H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul
          (cyclicProductMkHom hd (cyclicProductFrobEval htriv x,
            cyclicProductInertiaEval htriv x))))
        = _
      rw [AddEquiv.apply_symm_apply]
      apply Additive.toMul.injective; ext g
      change Multiplicative.ofAdd ((Multiplicative.toAdd g).1.val • Multiplicative.toAdd
            ((Additive.toMul (H1EquivOfSmulEqSelf htriv x)) (cyclicProductFrobGen d)) +
          (Multiplicative.toAdd g).2.val • Multiplicative.toAdd
            ((Additive.toMul (H1EquivOfSmulEqSelf htriv x)) (cyclicProductInertiaGen d))) =
        (Additive.toMul (H1EquivOfSmulEqSelf htriv x)) g
      rw [← cyclicProduct_monoidHom_eq (Additive.toMul (H1EquivOfSmulEqSelf htriv x)) g,
        ofAdd_toAdd])

/-- Evaluation formula for `cyclicProductH1EquivProd`. -/
@[simp]
theorem cyclicProductH1EquivProd_apply (x : H1 (Multiplicative (ZMod d × ZMod d)) A) :
    cyclicProductH1EquivProd htriv hd x =
      (cyclicProductFrobEval htriv x, cyclicProductInertiaEval htriv x) := by
  rw [cyclicProductH1EquivProd]; rfl

private lemma cyclicProduct_eval_symm (p : A × A) :
    cyclicProductFrobEval htriv ((cyclicProductH1EquivProd htriv hd).symm p) = p.1 ∧
      cyclicProductInertiaEval htriv ((cyclicProductH1EquivProd htriv hd).symm p) = p.2 := by
  have h := (cyclicProductH1EquivProd htriv hd).apply_symm_apply p
  rw [cyclicProductH1EquivProd_apply] at h; exact Prod.ext_iff.mp h

variable [ContinuousSMul
  (Multiplicative (ZMod d × ZMod d) ⧸ cyclicProductInertiaSubgroup d)
  (FixedPoints.addSubgroup (cyclicProductInertiaSubgroup d) A)]

omit [DiscreteTopology (Multiplicative (ZMod d × ZMod d))] in
private lemma mem_cyclicProduct_finiteSub_iff (x : H1 (Multiplicative (ZMod d × ZMod d)) A) :
    x ∈ (localFiniteSubgroup (Multiplicative (ZMod d × ZMod d)) A
      (cyclicProductInertiaSubgroup d)).toIntSubmodule ↔ cyclicProductInertiaEval htriv x = 0 := by
  rw [localFiniteSubgroup_cyclicProduct_eq_ker_inertiaEval htriv, LinearMap.mem_ker]

/-- Concrete instantiation of `LocalFiniteSingularSplit` on
`TauCeti.ContCohomology.H1 (Multiplicative (ZMod d × ZMod d)) A`. -/
noncomputable def cyclicProductLocalSplit :
    LocalFiniteSingularSplit ℤ (H1 (Multiplicative (ZMod d × ZMod d)) A) where
  finiteSub := (localFiniteSubgroup (Multiplicative (ZMod d × ZMod d)) A
      (cyclicProductInertiaSubgroup d)).toIntSubmodule
  transverseSub := LinearMap.ker (cyclicProductFrobEval htriv)
  isCompl := by
    rw [localFiniteSubgroup_cyclicProduct_eq_ker_inertiaEval htriv, isCompl_iff]
    refine ⟨disjoint_iff.mpr <| (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx2⟩ ↦
        (cyclicProductH1EquivProd htriv hd).injective <| by
          rw [map_zero, cyclicProductH1EquivProd_apply]
          exact Prod.ext (LinearMap.mem_ker.mp hx2) (LinearMap.mem_ker.mp hx1),
      codisjoint_iff.mpr <| Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    set x₁ := (cyclicProductH1EquivProd htriv hd).symm (cyclicProductFrobEval htriv x, 0)
    set x₂ := (cyclicProductH1EquivProd htriv hd).symm (0, cyclicProductInertiaEval htriv x)
    have hsum : x₁ + x₂ = x := (cyclicProductH1EquivProd htriv hd).injective <| by
      rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        cyclicProductH1EquivProd_apply]; simp
    rw [← hsum]
    exact Submodule.add_mem_sup
      (LinearMap.mem_ker.mpr (cyclicProduct_eval_symm htriv hd _).2)
      (LinearMap.mem_ker.mpr (cyclicProduct_eval_symm htriv hd _).1)

/-- The finite submodule of `cyclicProductLocalSplit` is `localFiniteSubgroup` at tame inertia. -/
@[simp] theorem cyclicProductLocalSplit_finiteSub :
    (cyclicProductLocalSplit htriv hd).finiteSub =
      (localFiniteSubgroup (Multiplicative (ZMod d × ZMod d)) A
        (cyclicProductInertiaSubgroup d)).toIntSubmodule := by
  rw [cyclicProductLocalSplit]

/-- The transverse submodule of `cyclicProductLocalSplit` is `ker (cyclicProductFrobEval)`. -/
@[simp] theorem cyclicProductLocalSplit_transverseSub :
    (cyclicProductLocalSplit htriv hd).transverseSub =
      LinearMap.ker (cyclicProductFrobEval htriv) := by
  rw [cyclicProductLocalSplit]

/-- Concrete instantiation of `FiniteSingularComparison` on
`TauCeti.ContCohomology.H1 (Multiplicative (ZMod d × ZMod d)) A`. -/
noncomputable def cyclicProductFiniteSingularComparison :
    FiniteSingularComparison ℤ (H1 (Multiplicative (ZMod d × ZMod d)) A) A where
  split := cyclicProductLocalSplit htriv hd
  finiteEval :=
    LinearEquiv.ofLinearMap
      ((cyclicProductFrobEval htriv).comp (cyclicProductLocalSplit htriv hd).finiteSub.subtype)
      (((cyclicProductH1EquivProd htriv hd).symm.toLinearMap.comp
          (LinearMap.inl ℤ A A)).codRestrict _ fun a ↦
        (mem_cyclicProduct_finiteSub_iff htriv _).mpr (cyclicProduct_eval_symm htriv hd (a, 0)).2)
      (LinearMap.ext fun a ↦ (cyclicProduct_eval_symm htriv hd (a, 0)).1)
      (LinearMap.ext fun x ↦ Subtype.ext <| (cyclicProductH1EquivProd htriv hd).injective <| by
        change cyclicProductH1EquivProd htriv hd
          ((cyclicProductH1EquivProd htriv hd).symm (cyclicProductFrobEval htriv x.1, 0)) = _
        rw [LinearEquiv.apply_symm_apply, cyclicProductH1EquivProd_apply]
        exact Prod.ext rfl ((mem_cyclicProduct_finiteSub_iff htriv x.1).mp x.2).symm)
  singularEval :=
    LinearEquiv.ofLinearMap
      ((cyclicProductLocalSplit htriv hd).finiteSub.liftQ (cyclicProductInertiaEval htriv)
        fun _ hx ↦ LinearMap.mem_ker.mpr ((mem_cyclicProduct_finiteSub_iff htriv _).mp hx))
      ((cyclicProductLocalSplit htriv hd).finiteSub.mkQ.comp
        ((cyclicProductH1EquivProd htriv hd).symm.toLinearMap.comp (LinearMap.inr ℤ A A)))
      (LinearMap.ext fun a ↦ (cyclicProduct_eval_symm htriv hd (0, a)).2)
      (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ (Submodule.Quotient.eq _).mpr <|
        (mem_cyclicProduct_finiteSub_iff htriv _).mpr <| by
          rw [map_sub]
          change cyclicProductInertiaEval htriv
            ((cyclicProductH1EquivProd htriv hd).symm (0, cyclicProductInertiaEval htriv x)) -
            cyclicProductInertiaEval htriv x = 0
          rw [(cyclicProduct_eval_symm htriv hd _).2, sub_self])

/-- The underlying splitting of `cyclicProductFiniteSingularComparison` is
`cyclicProductLocalSplit`. -/
@[simp]
theorem cyclicProductFiniteSingularComparison_split :
    (cyclicProductFiniteSingularComparison htriv hd).split =
      cyclicProductLocalSplit htriv hd := by
  rw [cyclicProductFiniteSingularComparison]

/-- `finiteEval` on the cyclic-product comparison evaluates a finite cocycle at Frobenius. -/
@[simp]
theorem cyclicProductFiniteSingularComparison_finiteEval_mk
    (c : Z1 (Multiplicative (ZMod d × ZMod d)) A)
    (hc : (c : H1 (Multiplicative (ZMod d × ZMod d)) A) ∈
      (cyclicProductFiniteSingularComparison htriv hd).split.finiteSub) :
    (cyclicProductFiniteSingularComparison htriv hd).finiteEval ⟨(c : H1 _ A), hc⟩ =
      (c : Multiplicative (ZMod d × ZMod d) → A) (cyclicProductFrobGen d) := by
  dsimp only [cyclicProductFiniteSingularComparison]; exact cyclicProductFrobEval_mk htriv c

/-- `singularEval` on the cyclic-product comparison evaluates a singular class at inertia. -/
@[simp]
theorem cyclicProductFiniteSingularComparison_singularEval_mk
    (c : Z1 (Multiplicative (ZMod d × ZMod d)) A) :
    (cyclicProductFiniteSingularComparison htriv hd).singularEval
        (Submodule.Quotient.mk (c : H1 _ A)) =
      (c : Multiplicative (ZMod d × ZMod d) → A) (cyclicProductInertiaGen d) := by
  dsimp only [cyclicProductFiniteSingularComparison]; exact cyclicProductInertiaEval_mk htriv c

end CyclicProductDiscrete

end CyclicProductCohomology

/-! ### Section 4: Local Tate duality and global Poitou–Tate reciprocity annihilation -/

section LocalTateAndReciprocity

open NumberTheory

variable {R V D : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

section LocalPairing

variable (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
  (F : LinearSelmerStructure R Hloc) (v : V)

/-- Induced local bilinear pairing `(Hloc v ⧸ F.localCond v) →ₗ[R] (dual F).localCond v →ₗ[R] D`. -/
def localSingularFinitePairing :
    (Hloc v ⧸ F.localCond v) →ₗ[R] ((dualSelmerStructure B F).localCond v) →ₗ[R] D :=
  (F.localCond v).liftQ ((B v).compl₂ ((dualSelmerStructure B F).localCond v).subtype)
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
      (mem_dualSelmerStructure_localCond_iff B F v).mp y.2 x hx

/-- Definitional equation for `localSingularFinitePairing`. -/
theorem localSingularFinitePairing_def :
    localSingularFinitePairing B F v =
      (F.localCond v).liftQ ((B v).compl₂ ((dualSelmerStructure B F).localCond v).subtype)
        fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
          (mem_dualSelmerStructure_localCond_iff B F v).mp y.2 x hx := by
  rw [localSingularFinitePairing]

/-- Evaluation of `localSingularFinitePairing` on `(mk x, y)` recovers `B v x y.1`. -/
@[simp] theorem localSingularFinitePairing_apply_mk (x : Hloc v)
    (y : (dualSelmerStructure B F).localCond v) :
    localSingularFinitePairing B F v (Submodule.Quotient.mk x) y = B v x y.1 := by
  rw [localSingularFinitePairing_def]; rfl

/-- `localSingularFinitePairing B F v` is left-separating iff `F.localCond v` equals the left
orthogonal complement of `(dualSelmerStructure B F).localCond v`. -/
theorem localSingularFinitePairing_separatingLeft_iff :
    (localSingularFinitePairing B F v).SeparatingLeft ↔
      F.localCond v = ((dualSelmerStructure B F).localCond v).orthogonalBilin (B v).flip := by
  refine ⟨fun hsep ↦ le_antisymm (le_dualSelmerStructure_flip_dualSelmerStructure B F v)
      fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp <| hsep (Submodule.Quotient.mk x) fun y ↦ by
        rw [localSingularFinitePairing_apply_mk]; exact hx y.1 y.2,
    fun heq z hz ↦ by
      induction z using Submodule.Quotient.induction_on with
      | H x => rw [Submodule.Quotient.mk_eq_zero, heq]; exact fun y hy ↦ hz ⟨y, hy⟩⟩

/-- If `F.localCond v` is the exact left orthogonal of `(dualSelmerStructure B F).localCond v`,
then `localSingularFinitePairing B F v` is left-separating. -/
theorem localSingularFinitePairing_separatingLeft
    (hleft : F.localCond v = ((dualSelmerStructure B F).localCond v).orthogonalBilin (B v).flip) :
    (localSingularFinitePairing B F v).SeparatingLeft :=
  (localSingularFinitePairing_separatingLeft_iff B F v).mpr hleft

/-- If `B v` is right-separating, then `localSingularFinitePairing B F v` is right-separating. -/
theorem localSingularFinitePairing_separatingRight (hsep : (B v).SeparatingRight) :
    (localSingularFinitePairing B F v).SeparatingRight := fun y hy ↦ Subtype.ext <|
  hsep y.1 fun x ↦ by simpa [localSingularFinitePairing_apply_mk] using hy (Submodule.Quotient.mk x)

end LocalPairing

section GlobalReciprocityAnnihilation

variable {Hglob HglobDual : Type*} [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
  {loc : ∀ v : V, Hglob →ₗ[R] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}

section Annihilation

variable {F : LinearSelmerStructure R Hloc}

/-- Global reciprocity sum over a finite set `S` expressed via `localSingularFinitePairing`. -/
theorem globalReciprocity_sum_singular_eq_zero (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (S : Finset V) {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (S : Set V)))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B F)) :
    ∑ q ∈ S, localSingularFinitePairing B F q
        (Submodule.Quotient.mk (loc q κ)) ⟨locDual q ψ, mem_selmerModule_iff.mp hψ q⟩ = 0 := by
  simpa only [localSingularFinitePairing_apply_mk] using
    finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec S hκ hψ

/-- Single-prime global reciprocity annihilation. -/
theorem globalReciprocity_single_prime_annihilation
    (hrec : SatisfiesGlobalReciprocity B loc locDual) (q : V)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax {q}))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B F)) :
    B q (loc q κ) (locDual q ψ) = 0 :=
  localPairing_eq_zero_of_mem_relax_singleton hrec q hκ hψ

/-- Two-prime global reciprocity: for distinct `q₁ ≠ q₂`, the pairing sum vanishes. -/
theorem globalReciprocity_two_prime_annihilation (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {q₁ q₂ : V} (hne : q₁ ≠ q₂) {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax ({q₁, q₂} : Set V)))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B F)) :
    B q₁ (loc q₁ κ) (locDual q₁ ψ) + B q₂ (loc q₂ κ) (locDual q₂ ψ) = 0 := by
  classical
  have hsum := finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec ({q₁, q₂} : Finset V)
    (by simpa using hκ) hψ
  rwa [Finset.sum_pair hne] at hsum

/-- Two-prime annihilation corollary: if `locDual q₁ ψ = 0`, `κ` and `ψ` pair trivially at `q₂`. -/
theorem globalReciprocity_two_prime_annihilation_of_locDual_eq_zero
    (hrec : SatisfiesGlobalReciprocity B loc locDual) {q₁ q₂ : V} (hne : q₁ ≠ q₂)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax ({q₁, q₂} : Set V)))
    {ψ : HglobDual} (hψ : ψ ∈ selmerModule locDual (dualSelmerStructure B F))
    (hψ₁ : locDual q₁ ψ = 0) : B q₂ (loc q₂ κ) (locDual q₂ ψ) = 0 := by
  have h := globalReciprocity_two_prime_annihilation hrec hne hκ hψ; simpa [hψ₁] using h

/-- Rubin inductive annihilation step: if `κ` is relaxed at `insert q S` and `ψ` lies in the
`S`-strictified dual Selmer group, then `κ` and `ψ` pair trivially at `q`. -/
theorem globalReciprocity_strictify_single_prime_annihilation
    (hrec : SatisfiesGlobalReciprocity B loc locDual) (S : Finset V) (q : V)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (insert q (S : Set V)))) {ψ : HglobDual}
    (hψ : ψ ∈ selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) :
    B q (loc q κ) (locDual q ψ) = 0 := by
  classical
  have ⟨hψdual, hψS⟩ := mem_selmerModule_strictify_iff.mp hψ
  by_cases hqS : q ∈ S
  · simp [hψS q hqS]
  · have hsum := finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec (insert q S)
      (by simpa [Finset.coe_insert] using hκ) hψdual
    rw [Finset.sum_insert hqS, Finset.sum_eq_zero fun v hv ↦ by simp [hψS v hv], add_zero] at hsum
    exact hsum

end Annihilation

/-- Local image at `q` of the `S`-strictified dual Selmer module inside `(dual F).localCond q`. -/
noncomputable def strictifyDualLocalImage
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V) :
    Submodule R ((dualSelmerStructure B F).localCond q) :=
  LinearMap.range (((locDual q).comp
      (selmerModule locDual ((dualSelmerStructure B F).strictify S)).subtype).codRestrict
    ((dualSelmerStructure B F).localCond q)
    fun ψ ↦ mem_selmerModule_iff.mp (mem_selmerModule_strictify_iff.mp ψ.2).1 q)

/-- Membership in `strictifyDualLocalImage`. -/
theorem mem_strictifyDualLocalImage_iff
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V)
    {y : (dualSelmerStructure B F).localCond q} :
    y ∈ strictifyDualLocalImage B locDual F S q ↔
      ∃ ψ ∈ selmerModule locDual ((dualSelmerStructure B F).strictify S), locDual q ψ = y.1 := by
  rw [strictifyDualLocalImage]
  exact ⟨fun ⟨⟨ψ, hψ⟩, hy⟩ ↦ ⟨ψ, hψ, congrArg Subtype.val hy⟩,
    fun ⟨ψ, hψ, hy⟩ ↦ ⟨⟨ψ, hψ⟩, Subtype.ext hy⟩⟩

end GlobalReciprocityAnnihilation

end LocalTateAndReciprocity

/-! ### Section 5: DVR modulo-`ϖ^m` orthogonal annihilator and height-drop lemma -/

section DVRModUniformizerPow

private lemma map_mkQ_span_pow_eq_pow_smul_top {O : Type*} [CommRing O] (ϖ : O) (k m : ℕ) :
    Submodule.map (Ideal.span ({ϖ ^ m} : Set O)).mkQ (Ideal.span ({ϖ ^ k} : Set O)) =
      (ϖ ^ k) • (⊤ : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) := by
  ext x; rw [Submodule.mem_map, Submodule.mem_pPow_smul_top_iff]
  refine ⟨fun ⟨a, ha, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
    exact ⟨(Ideal.span ({ϖ ^ m} : Set O)).mkQ b, by rw [← hx, ← map_smul, smul_eq_mul]⟩
  · induction y using Submodule.Quotient.induction_on with
    | H b =>
      refine ⟨ϖ ^ k * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, ?_⟩
      rw [← hy]; change (Ideal.span ({ϖ ^ m} : Set O)).mkQ (ϖ ^ k • b) = _; rw [map_smul]; rfl

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- The `O`-module length of `O ⧸ Ideal.span {ϖ ^ m}` equals `m` for any uniformizer `ϖ`. -/
theorem length_quotient_span_pow_eq {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ) :
    Module.length O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)) = (m : ℕ∞) := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O m

/-- Every `O`-submodule of `O ⧸ Ideal.span {ϖ ^ m}` has length at most `m`. -/
theorem length_submodule_le_of_quotient_span_pow {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
    (I : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) : Module.length O I ≤ (m : ℕ∞) :=
  (Module.length_le_of_injective I.subtype Subtype.val_injective).trans
    (length_quotient_span_pow_eq hϖ m).le

/-- For `k ≤ m`, the submodule `(ϖ ^ k) • ⊤` of `O ⧸ Ideal.span {ϖ ^ m}` has length `m - k`. -/
theorem length_pow_smul_top_quotient_span_pow {ϖ : O} (hϖ : Irreducible ϖ)
    {k m : ℕ} (hk : k ≤ m) :
    Module.length O ↥((ϖ ^ k) • (⊤ : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))) =
      ((m - k : ℕ) : ℕ∞) := by
  let I_m : Ideal O := Ideal.span ({ϖ ^ m} : Set O)
  let I_k : Ideal O := Ideal.span ({ϖ ^ k} : Set O)
  have hle : I_m ≤ I_k := Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ϖ hk)
  rw [← map_mkQ_span_pow_eq_pow_smul_top ϖ k m]
  have hadd := Module.length_eq_add_of_exact (Submodule.map I_m.mkQ I_k).subtype
    (Submodule.map I_m.mkQ I_k).mkQ Subtype.val_injective (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ (Submodule.map I_m.mkQ I_k))
  rw [length_quotient_span_pow_eq hϖ m,
    (Submodule.quotientQuotientEquivQuotient I_m I_k hle).length_eq,
    length_quotient_span_pow_eq hϖ k] at hadd
  have hfin : Module.length O ↥(Submodule.map I_m.mkQ I_k) ≠ ⊤ := ne_top_of_le_ne_top
    (ENat.natCast_ne_top m) (length_submodule_le_of_quotient_span_pow hϖ m _)
  lift Module.length O ↥(Submodule.map I_m.mkQ I_k) to ℕ using hfin with l hl
  have hnat : m = l + k := by exact_mod_cast hadd
  rw [← hl]; exact_mod_cast (show l = m - k by omega)

/-- Every `O`-submodule `I ≤ O ⧸ Ideal.span {ϖ ^ m}` of length `t ≤ m` equals
`(ϖ ^ (m - t)) • ⊤`. -/
theorem submodule_eq_pow_smul_top_of_length {ϖ : O} (hϖ : Irreducible ϖ)
    {m t : ℕ} (ht : t ≤ m) (I : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hI : Module.length O I = (t : ℕ∞)) :
    I = (ϖ ^ (m - t)) • (⊤ : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) := by
  let I_m : Ideal O := Ideal.span ({ϖ ^ m} : Set O)
  let J : Ideal O := Submodule.comap I_m.mkQ I
  have hle : I_m ≤ J := fun a ha ↦ by
    change I_m.mkQ a ∈ I; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I_m).mpr ha]
    exact I.zero_mem
  have hJne : J ≠ ⊥ := fun hJbot ↦ pow_ne_zero m hϖ.ne_zero (Ideal.mem_bot.mp
    ((le_bot_iff.mp (hJbot ▸ hle)) ▸ Ideal.mem_span_singleton_self (ϖ ^ m)))
  obtain ⟨k, hJk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJne hϖ
  have hIeq : I = (ϖ ^ k) • (⊤ : Submodule O (O ⧸ I_m)) := by
    have hmap : Submodule.map I_m.mkQ J = I :=
      Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
    rw [← hmap, hJk]; exact map_mkQ_span_pow_eq_pow_smul_top ϖ k m
  have hk_le : k ≤ m := by
    have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      (Ideal.mem_span_singleton.mp (hJk ▸ hle (Ideal.mem_span_singleton_self _)))
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ] at hval
    exact_mod_cast (show (k : ℕ∞) ≤ (m : ℕ∞) by simpa using hval)
  have hlen : ((m - k : ℕ) : ℕ∞) = (t : ℕ∞) := by
    rw [← length_pow_smul_top_quotient_span_pow hϖ hk_le]
    have hIeq' : I = (ϖ ^ k) • (⊤ : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) := hIeq
    rw [← hIeq', hI]
  have hk_eq : k = m - t := by
    have hnat : m - k = t := by exact_mod_cast hlen
    omega
  simpa [hk_eq] using hIeq

/-- Orthogonal-height lemma in `O ⧸ Ideal.span {ϖ ^ m}`: if `I` has length `t ≤ m` and `z`
annihilates `I` by multiplication, then `z ∈ (ϖ ^ t) • ⊤`. -/
theorem annihilator_perp_le_pow_smul_top {ϖ : O} (hϖ : Irreducible ϖ)
    {m t : ℕ} (ht : t ≤ m) (I : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hI : Module.length O I = (t : ℕ∞)) {z : O ⧸ Ideal.span ({ϖ ^ m} : Set O)}
    (horth : ∀ y ∈ I, z * y = 0) :
    z ∈ (ϖ ^ t) • (⊤ : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) := by
  have hzy : z * ((ϖ ^ (m - t)) • (1 : O ⧸ Ideal.span ({ϖ ^ m} : Set O))) = 0 := horth _ <| by
    rw [submodule_eq_pow_smul_top_of_length hϖ ht I hI]
    exact Submodule.mem_pPow_smul_top_iff.mpr ⟨1, rfl⟩
  induction z using Submodule.Quotient.induction_on with
  | H a =>
    let I_m : Ideal O := Ideal.span ({ϖ ^ m} : Set O)
    have hy0_eq : (ϖ ^ (m - t)) • (1 : O ⧸ I_m) = Ideal.Quotient.mk I_m (ϖ ^ (m - t)) := by
      change (ϖ ^ (m - t)) • I_m.mkQ (1 : O) = I_m.mkQ (ϖ ^ (m - t))
      rw [← map_smul, smul_eq_mul, mul_one]
    change Ideal.Quotient.mk I_m a * _ = 0 at hzy
    rw [hy0_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      show ϖ ^ m = ϖ ^ t * ϖ ^ (m - t) by rw [← pow_add, Nat.add_sub_of_le ht]] at hzy
    rcases hzy with ⟨c, hc⟩
    have ha_eq : a = ϖ ^ t * c := mul_right_cancel₀ (pow_ne_zero (m - t) hϖ.ne_zero) <| by
      calc a * ϖ ^ (m - t) = ϖ ^ t * ϖ ^ (m - t) * c := hc
        _ = (ϖ ^ t * c) * ϖ ^ (m - t) := by ring
    rw [Submodule.mem_pPow_smul_top_iff]
    refine ⟨I_m.mkQ c, ?_⟩
    change (ϖ ^ t) • I_m.mkQ c = I_m.mkQ a; rw [ha_eq, ← map_smul, smul_eq_mul]

/-- Equivalent `Module.pHeight` form of `annihilator_perp_le_pow_smul_top`. -/
theorem le_pHeight_of_annihilator_perp {ϖ : O} (hϖ : Irreducible ϖ)
    {m t : ℕ} (ht : t ≤ m) (I : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hI : Module.length O I = (t : ℕ∞)) {z : O ⧸ Ideal.span ({ϖ ^ m} : Set O)}
    (horth : ∀ y ∈ I, z * y = 0) : (t : ℕ∞) ≤ Module.pHeight ϖ z :=
  Module.le_pHeight_iff.mpr (annihilator_perp_le_pow_smul_top hϖ ht I hI horth)

/-- Generalized orthogonal height-drop bound for `Hs, HfDual ≃ₗ[O] O ⧸ Ideal.span {ϖ ^ m}`
and pairing `B` whose zero locus matches multiplication under `(e₁, e₂)`. -/
theorem length_le_pHeight_of_orthogonal_equiv
    {Hs HfDual D : Type*} [AddCommGroup Hs] [Module O Hs]
    [AddCommGroup HfDual] [Module O HfDual] [AddCommGroup D] [Module O D]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    (e₁ : Hs ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (e₂ : HfDual ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (B : Hs →ₗ[O] HfDual →ₗ[O] D) (hB : ∀ x y, B x y = 0 ↔ e₁ x * e₂ y = 0)
    (I : Submodule O HfDual) {z : Hs} (horth : ∀ y ∈ I, B z y = 0) :
    Module.length O I ≤ Module.pHeight ϖ z := by
  set I' : Submodule O (O ⧸ Ideal.span ({ϖ ^ m} : Set O)) := I.map e₂.toLinearMap
  have hlen_eq : Module.length O I' = Module.length O I := (e₂.submoduleMap I).symm.length_eq
  have hle_m := length_submodule_le_of_quotient_span_pow hϖ m I'
  lift Module.length O I' to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle_m with t ht_eq
  have hheight := le_pHeight_of_annihilator_perp hϖ (by exact_mod_cast hle_m) I' ht_eq.symm
    fun y' hy' ↦ by
      rcases Submodule.mem_map.mp hy' with ⟨y, hy, rfl⟩; exact (hB z y).mp (horth y hy)
  rw [e₁.pHeight_apply ϖ z] at hheight; rwa [← hlen_eq]

/-- Corollary for a unit-scaled multiplication pairing. -/
theorem length_le_pHeight_of_unit_scaled_pairing
    {Hs HfDual : Type*} [AddCommGroup Hs] [Module O Hs]
    [AddCommGroup HfDual] [Module O HfDual]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    (e₁ : Hs ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (e₂ : HfDual ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (B : Hs →ₗ[O] HfDual →ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (u : (O ⧸ Ideal.span ({ϖ ^ m} : Set O))ˣ)
    (hB : ∀ x y, B x y = (u : O ⧸ Ideal.span ({ϖ ^ m} : Set O)) * (e₁ x * e₂ y))
    (I : Submodule O HfDual) {z : Hs} (horth : ∀ y ∈ I, B z y = 0) :
    Module.length O I ≤ Module.pHeight ϖ z :=
  length_le_pHeight_of_orthogonal_equiv hϖ e₁ e₂ B
    (fun x y ↦ by rw [hB x y, Units.mul_right_eq_zero]) I horth

/-- Bridge theorem combining global Poitou–Tate reciprocity with the DVR orthogonal height-drop
lemma for a relaxed class `κ` at `insert q S`. -/
theorem length_le_pHeight_of_strictify_reciprocity
    {V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
    [AddCommGroup D] [Module O D] [AddCommGroup Hglob] [Module O Hglob]
    [AddCommGroup HglobDual] [Module O HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    (hrec : NumberTheory.SatisfiesGlobalReciprocity B loc locDual)
    {F : NumberTheory.LinearSelmerStructure O Hloc} (S : Finset V) (q : V)
    (e₁ : (Hloc q ⧸ F.localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (e₂ : ((NumberTheory.dualSelmerStructure B F).localCond q) ≃ₗ[O]
      (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hBq : ∀ x y, localSingularFinitePairing B F q x y = 0 ↔ e₁ x * e₂ y = 0)
    {κ : Hglob} (hκ : κ ∈ NumberTheory.selmerModule loc (F.relax (insert q (S : Set V)))) :
    Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) ≤
      Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ) : Hloc q ⧸ F.localCond q) := by
  refine length_le_pHeight_of_orthogonal_equiv hϖ e₁ e₂
    (localSingularFinitePairing B F q) hBq _ fun y hy ↦ ?_
  rcases (mem_strictifyDualLocalImage_iff B locDual F (S : Set V) q).mp hy with ⟨ψ, hψ, hyψ⟩
  rw [localSingularFinitePairing_apply_mk, ← hyψ]
  exact globalReciprocity_strictify_single_prime_annihilation hrec S q hκ hψ

end DVRModUniformizerPow

/-! ### Section 6: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `H¹(Multiplicative (ZMod 4 × ZMod 4), ZMod 4)`. -/
theorem exists_nontrivial_cyclicProduct_finiteSingularComparison :
    ∃ (tG : TopologicalSpace (Multiplicative (ZMod 4 × ZMod 4)))
      (_ : @DiscreteTopology (Multiplicative (ZMod 4 × ZMod 4)) tG)
      (tA : TopologicalSpace (ZMod 4)) (_ : @IsTopologicalAddGroup (ZMod 4) tA _)
      (act : DistribMulAction (Multiplicative (ZMod 4 × ZMod 4)) (ZMod 4))
      (hcont : @ContinuousSMul (Multiplicative (ZMod 4 × ZMod 4)) (ZMod 4) act.toSMul tG tA)
      (c : FiniteSingularComparison ℤ
        (@H1 (Multiplicative (ZMod 4 × ZMod 4)) _ tG (ZMod 4) _ tA _ act hcont) (ZMod 4)),
      c.split.finiteSub ≠ ⊥ ∧ c.split.transverseSub ≠ ⊥ ∧
        ∃ x : c.split.finiteSub, c.finiteSingularEquiv x ≠ 0 := by
  let tG : TopologicalSpace (Multiplicative (ZMod 4 × ZMod 4)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 4 × ZMod 4)) := ⟨rfl⟩
  let tA : TopologicalSpace (ZMod 4) := ⊥
  have : DiscreteTopology (ZMod 4) := ⟨rfl⟩; have : IsTopologicalAddGroup (ZMod 4) := {}
  let act : DistribMulAction (Multiplicative (ZMod 4 × ZMod 4)) (ZMod 4) :=
    { smul := fun _ a ↦ a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl,
      smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
  have hcont : ContinuousSMul (Multiplicative (ZMod 4 × ZMod 4)) (ZMod 4) :=
    ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul (Multiplicative (ZMod 4 × ZMod 4) ⧸ cyclicProductInertiaSubgroup 4)
      (FixedPoints.addSubgroup (cyclicProductInertiaSubgroup 4) (ZMod 4)) := ⟨by
    have : DiscreteTopology (Multiplicative (ZMod 4 × ZMod 4) ⧸ cyclicProductInertiaSubgroup 4) :=
      ⟨eq_bot_iff.mpr fun s _ ↦ isOpen_discrete _⟩
    exact continuous_of_discreteTopology⟩
  let c := cyclicProductFiniteSingularComparison (d := 4) (A := ZMod 4) (fun _ _ ↦ rfl)
    (fun a ↦ by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  refine ⟨tG, inferInstance, tA, inferInstance, act, hcont, c, fun hbot ↦ ?_, fun hbot ↦ ?_,
    ⟨c.finiteEval.symm 1, fun h0 ↦ h10 (by simpa using congrArg c.singularEval h0)⟩⟩
  · have h0 : c.finiteEval.symm (1 : ZMod 4) = 0 := Subtype.ext <|
      (Submodule.mem_bot ℤ).mp (hbot ▸ (c.finiteEval.symm (1 : ZMod 4)).2)
    exact h10 (by simpa using congrArg c.finiteEval h0)
  · have hx : c.split.transverseEquivSingular.symm (c.singularEval.symm (1 : ZMod 4)) = 0 :=
      Subtype.ext <| (Submodule.mem_bot ℤ).mp
        (hbot ▸ (c.split.transverseEquivSingular.symm (c.singularEval.symm (1 : ZMod 4))).2)
    exact h10 (by
      simpa using congrArg (fun y ↦ c.singularEval (c.split.transverseEquivSingular y)) hx)

private lemma padicInt_two_irreducible : Irreducible (2 : ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact PadicInt.irreducible_p

private noncomputable abbrev WitnessI4 : Ideal ℤ_[2] := Ideal.span ({(2 : ℤ_[2]) ^ 2} : Set ℤ_[2])

private abbrev WitnessR2 : Type := ℤ_[2] ⧸ WitnessI4

private abbrev WitnessP2 : Type := WitnessR2 × WitnessR2

private lemma padicInt_mod4_two_ne_zero : Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2]) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h0
  have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  rw [IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer padicInt_two_irreducible] at hval
  norm_num at hval

private lemma padicInt_mod4_four_eq_zero :
    Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2]) * Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2]) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]; exact Ideal.mem_span_singleton_self _

private lemma witnessR2_two_smul (x : WitnessR2) :
    (2 : ℤ_[2]) • x = Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2]) * x := by
  induction x using Submodule.Quotient.induction_on with
  | H a => exact (map_mul (Ideal.Quotient.mk WitnessI4) (2 : ℤ_[2]) a).symm

private noncomputable def witnessB0 : WitnessP2 →ₗ[ℤ_[2]] WitnessP2 →ₗ[ℤ_[2]] WitnessR2 :=
  LinearMap.mk₂ ℤ_[2] (fun x y ↦ x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; rw [smul_mul_assoc, smul_mul_assoc, ← smul_add])
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; rw [mul_smul_comm, mul_smul_comm, ← smul_add])

private noncomputable def witnessB : ∀ _ : Bool,
    WitnessP2 →ₗ[ℤ_[2]] WitnessP2 →ₗ[ℤ_[2]] WitnessR2 :=
  fun v ↦ if v then -witnessB0 else witnessB0

private noncomputable def witnessLoc : ∀ _ : Bool, WitnessP2 →ₗ[ℤ_[2]] WitnessP2 :=
  fun _ ↦ LinearMap.prodMap LinearMap.id ((2 : ℤ_[2]) • LinearMap.id)

private noncomputable def witnessLocDual : ∀ _ : Bool, WitnessP2 →ₗ[ℤ_[2]] WitnessP2 :=
  fun v ↦ (LinearMap.inl ℤ_[2] WitnessR2 WitnessR2).comp <|
    if v then LinearMap.fst ℤ_[2] WitnessR2 WitnessR2 +
        (2 : ℤ_[2]) • LinearMap.snd ℤ_[2] WitnessR2 WitnessR2
    else LinearMap.fst ℤ_[2] WitnessR2 WitnessR2

private noncomputable def witnessF :
    NumberTheory.LinearSelmerStructure ℤ_[2] (fun _ : Bool ↦ WitnessP2) :=
  ⟨fun _ ↦ LinearMap.ker (LinearMap.snd ℤ_[2] WitnessR2 WitnessR2)⟩

private lemma witness_reciprocity :
    NumberTheory.SatisfiesGlobalReciprocity witnessB witnessLoc witnessLocDual := by
  rw [NumberTheory.satisfiesGlobalReciprocity_iff]; intro x y; refine ⟨Set.toFinite _, ?_⟩
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  change -(x.1 * 0 + ((2 : ℤ_[2]) • x.2) * (y.1 + (2 : ℤ_[2]) • y.2)) +
    (x.1 * 0 + ((2 : ℤ_[2]) • x.2) * y.1) = 0
  set π : WitnessR2 := Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2])
  simp only [mul_zero, zero_add, witnessR2_two_smul]
  calc -(π * x.2 * (y.1 + π * y.2)) + π * x.2 * y.1 = -((π * π) * (x.2 * y.2)) := by ring
    _ = 0 := by rw [padicInt_mod4_four_eq_zero, zero_mul, neg_zero]

private lemma witness_dual_cond (v : Bool) (y : WitnessP2) :
    y ∈ (NumberTheory.dualSelmerStructure witnessB witnessF).localCond v ↔ y.2 = 0 := by
  rw [NumberTheory.mem_dualSelmerStructure_localCond_iff]
  refine ⟨fun h ↦ by have h1 := h (1, 0) rfl; cases v <;> simpa [witnessB, witnessB0] using h1,
    fun hy2 x hx ↦ by have hx2 : x.2 = 0 := hx; cases v <;> simp [witnessB, witnessB0, hx2, hy2]⟩

/-- Positive two-prime (`Bool`) modulo-`2^2` witness over `ℤ_[2]` verifying global reciprocity,
nonzero local pairing terms summing to zero, strictified annihilation, and the orthogonal
height bound `1 ≤ length ≤ pHeight`. -/
theorem exists_nontrivial_two_prime_reciprocity_and_height_bound :
    let R2 := ℤ_[2] ⧸ Ideal.span ({(2 : ℤ_[2]) ^ 2} : Set ℤ_[2])
    ∃ (B : ∀ _ : Bool, (R2 × R2) →ₗ[ℤ_[2]] (R2 × R2) →ₗ[ℤ_[2]] R2)
      (loc locDual : ∀ _ : Bool, (R2 × R2) →ₗ[ℤ_[2]] (R2 × R2))
      (F : NumberTheory.LinearSelmerStructure ℤ_[2] (fun _ : Bool ↦ R2 × R2))
      (κ ψ₁ ψ₂ : R2 × R2),
      NumberTheory.SatisfiesGlobalReciprocity B loc locDual ∧
      (∀ v, (B v).SeparatingLeft ∧ (B v).SeparatingRight) ∧
      κ ∈ NumberTheory.selmerModule loc (F.relax ({false, true} : Set Bool)) ∧
      ψ₁ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F) ∧
      B false (loc false κ) (locDual false ψ₁) ≠ 0 ∧
      B true (loc true κ) (locDual true ψ₁) ≠ 0 ∧
      B false (loc false κ) (locDual false ψ₁) + B true (loc true κ) (locDual true ψ₁) = 0 ∧
      ψ₂ ∈ NumberTheory.selmerModule locDual
        ((NumberTheory.dualSelmerStructure B F).strictify ({false} : Set Bool)) ∧
      locDual true ψ₂ ≠ 0 ∧ B true (loc true κ) (locDual true ψ₂) = 0 ∧
      (1 : ℕ∞) ≤ Module.length ℤ_[2]
        (strictifyDualLocalImage B locDual F ({false} : Set Bool) true) ∧
      Module.length ℤ_[2] (strictifyDualLocalImage B locDual F ({false} : Set Bool) true) ≤
        Module.pHeight (2 : ℤ_[2])
          (Submodule.Quotient.mk (loc true κ) : (R2 × R2) ⧸ F.localCond true) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsep : ∀ v, (witnessB v).SeparatingLeft ∧ (witnessB v).SeparatingRight := fun v ↦
    ⟨fun _ hx ↦ Prod.ext (by have h := hx (0, 1); cases v <;> simpa [witnessB, witnessB0] using h)
        (by have h := hx (1, 0); cases v <;> simpa [witnessB, witnessB0] using h),
     fun _ hy ↦ Prod.ext (by have h := hy (0, 1); cases v <;> simpa [witnessB, witnessB0] using h)
        (by have h := hy (1, 0); cases v <;> simpa [witnessB, witnessB0] using h)⟩
  let κ : WitnessP2 := (0, 1); let ψ₁ : WitnessP2 := (1, 0); let ψ₂ : WitnessP2 := (0, 1)
  have hκ : κ ∈ NumberTheory.selmerModule witnessLoc (witnessF.relax ({false, true} : Set Bool)) :=
    NumberTheory.mem_selmerModule_relax_iff.mpr fun v hv ↦ by cases v <;> simp at hv
  have hψ₁ : ψ₁ ∈ NumberTheory.selmerModule witnessLocDual
      (NumberTheory.dualSelmerStructure witnessB witnessF) :=
    NumberTheory.mem_selmerModule_iff.mpr fun v ↦ by rw [witness_dual_cond]; cases v <;> rfl
  have hψ₂ : ψ₂ ∈ NumberTheory.selmerModule witnessLocDual
      ((NumberTheory.dualSelmerStructure witnessB witnessF).strictify ({false} : Set Bool)) :=
    NumberTheory.mem_selmerModule_strictify_iff.mpr
      ⟨NumberTheory.mem_selmerModule_iff.mpr fun v ↦ by rw [witness_dual_cond]; cases v <;> rfl,
        fun v hv ↦ by cases Set.mem_singleton_iff.mp hv; rfl⟩
  have hψ₂_ne : witnessLocDual true ψ₂ ≠ 0 := fun h0 ↦ by
    have hfst : (0 : WitnessR2) + (2 : ℤ_[2]) • (1 : WitnessR2) = 0 := congrArg Prod.fst h0
    rw [zero_add, witnessR2_two_smul, mul_one] at hfst; exact padicInt_mod4_two_ne_zero hfst
  have hκ_ins : κ ∈ NumberTheory.selmerModule witnessLoc
      (witnessF.relax (insert true (({false} : Finset Bool) : Set Bool))) := by
    rw [Finset.coe_singleton, Set.pair_comm]; exact hκ
  let e₁ : (WitnessP2 ⧸ witnessF.localCond true) ≃ₗ[ℤ_[2]] WitnessR2 :=
    (Submodule.quotEquivOfEq (witnessF.localCond true) _ rfl).trans
      ((LinearMap.snd ℤ_[2] WitnessR2 WitnessR2).quotKerEquivOfSurjective Prod.snd_surjective)
  let e₂ : ((NumberTheory.dualSelmerStructure witnessB witnessF).localCond true) ≃ₗ[ℤ_[2]]
      WitnessR2 :=
    LinearEquiv.ofLinearMap ((LinearMap.fst ℤ_[2] WitnessR2 WitnessR2).comp
        ((NumberTheory.dualSelmerStructure witnessB witnessF).localCond true).subtype)
      ((LinearMap.inl ℤ_[2] WitnessR2 WitnessR2).codRestrict _
        fun a ↦ (witness_dual_cond true (a, 0)).mpr rfl) (LinearMap.ext fun _ ↦ rfl)
      (LinearMap.ext fun y ↦ Subtype.ext <| Prod.ext rfl ((witness_dual_cond true y.1).mp y.2).symm)
  have hbound := length_le_pHeight_of_strictify_reciprocity padicInt_two_irreducible
    witness_reciprocity ({false} : Finset Bool) true e₁ e₂ (fun x y ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H p =>
        rw [localSingularFinitePairing_apply_mk]
        have hy2 : y.1.2 = 0 := (witness_dual_cond true y.1).mp y.2
        change -(p.1 * y.1.2 + p.2 * y.1.1) = 0 ↔ p.2 * y.1.1 = 0
        rw [hy2, mul_zero, zero_add, neg_eq_zero]) hκ_ins
  rw [Finset.coe_singleton] at hbound
  refine ⟨witnessB, witnessLoc, witnessLocDual, witnessF, κ, ψ₁, ψ₂, witness_reciprocity, hsep,
    hκ, hψ₁, ?_, ?_,
    globalReciprocity_two_prime_annihilation witness_reciprocity Bool.false_ne_true hκ hψ₁,
    hψ₂, hψ₂_ne,
    globalReciprocity_strictify_single_prime_annihilation witness_reciprocity
      ({false} : Finset Bool) true hκ_ins (by rw [Finset.coe_singleton]; exact hψ₂), ?_, hbound⟩
  · change (0 : WitnessR2) * 0 + ((2 : ℤ_[2]) • (1 : WitnessR2)) * 1 ≠ 0
    simpa [witnessR2_two_smul] using padicInt_mod4_two_ne_zero
  · change -((0 : WitnessR2) * 0 + ((2 : ℤ_[2]) • (1 : WitnessR2)) * (1 + (2 : ℤ_[2]) • 0)) ≠ 0
    simpa [witnessR2_two_smul] using neg_ne_zero.mpr padicInt_mod4_two_ne_zero
  · have : Nontrivial (strictifyDualLocalImage witnessB witnessLocDual witnessF
        ({false} : Set Bool) true) :=
      ⟨⟨⟨witnessLocDual true ψ₂, (witness_dual_cond true _).mpr rfl⟩,
        (mem_strictifyDualLocalImage_iff witnessB witnessLocDual witnessF _ true).mpr
          ⟨ψ₂, hψ₂, rfl⟩⟩, 0, fun heq ↦ hψ₂_ne (congrArg (fun z ↦ z.1.1) heq)⟩
    exact Order.one_le_iff_pos.mpr Module.length_pos

/-- Negative sharpness witness: dropping `SatisfiesGlobalReciprocity` allows a nonzero
two-prime local pairing sum. -/
theorem exists_failure_without_globalReciprocity :
    let R2 := ℤ_[2] ⧸ Ideal.span ({(2 : ℤ_[2]) ^ 2} : Set ℤ_[2])
    ∃ (B : ∀ _ : Bool, R2 →ₗ[ℤ_[2]] R2 →ₗ[ℤ_[2]] R2)
      (loc locDual : ∀ _ : Bool, R2 →ₗ[ℤ_[2]] R2)
      (F : NumberTheory.LinearSelmerStructure ℤ_[2] (fun _ : Bool ↦ R2)) (κ ψ : R2),
      ¬ NumberTheory.SatisfiesGlobalReciprocity B loc locDual ∧
      κ ∈ NumberTheory.selmerModule loc (F.relax ({false, true} : Set Bool)) ∧
      ψ ∈ NumberTheory.selmerModule locDual (NumberTheory.dualSelmerStructure B F) ∧
      B false (loc false κ) (locDual false ψ) + B true (loc true κ) (locDual true ψ) ≠ 0 := by
  let B : ∀ _ : Bool, WitnessR2 →ₗ[ℤ_[2]] WitnessR2 →ₗ[ℤ_[2]] WitnessR2 :=
    fun _ ↦ (Algebra.lmul ℤ_[2] WitnessR2).toLinearMap
  have hsum_ne : B false (LinearMap.id (R := ℤ_[2]) (1 : WitnessR2)) (LinearMap.id (R := ℤ_[2]) 1) +
      B true (LinearMap.id (R := ℤ_[2]) 1) (LinearMap.id (R := ℤ_[2]) 1) ≠ 0 := by
    change (1 : WitnessR2) * 1 + 1 * 1 ≠ 0
    rw [show (1 : WitnessR2) * 1 + 1 * 1 = Ideal.Quotient.mk WitnessI4 (2 : ℤ_[2]) from
      calc (1 : WitnessR2) * 1 + 1 * 1 = Ideal.Quotient.mk WitnessI4 (1 + 1) := by
            rw [mul_one, map_add, map_one]
        _ = Ideal.Quotient.mk WitnessI4 2 := by norm_num]
    exact padicInt_mod4_two_ne_zero
  refine ⟨B, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id, NumberTheory.strictSelmerStructure, 1, 1,
    fun hrec ↦ ?_,
    NumberTheory.mem_selmerModule_relax_iff.mpr fun v hv ↦ by cases v <;> simp at hv,
    by rw [NumberTheory.dualSelmerStructure_strictSelmerStructure,
        NumberTheory.selmerModule_canonicalSelmerStructure]; trivial, hsum_ne⟩
  have h0 := hrec.finsum_eq_zero (1 : WitnessR2) (1 : WitnessR2)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm] at h0; exact hsum_ne h0

/-- Negative sharpness witness: dropping orthogonality in `O ⧸ Ideal.span {ϖ ^ m}` allows
`Module.pHeight ϖ z < Module.length O I`. -/
theorem exists_failure_without_orthogonality :
    let R2 := ℤ_[2] ⧸ Ideal.span ({(2 : ℤ_[2]) ^ 2} : Set ℤ_[2])
    ∃ (I : Submodule ℤ_[2] R2) (z : R2),
      (∃ y ∈ I, z * y ≠ 0) ∧ Module.pHeight (2 : ℤ_[2]) z < Module.length ℤ_[2] I := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I : Submodule ℤ_[2] WitnessR2 := (2 : ℤ_[2]) ^ 1 • (⊤ : Submodule ℤ_[2] WitnessR2)
  have hlen : Module.length ℤ_[2] I = 1 := by
    simpa [I] using length_pow_smul_top_quotient_span_pow padicInt_two_irreducible
      (k := 1) (m := 2) (by decide)
  have hnot_mem : (1 : WitnessR2) ∉ I := fun hmem ↦ by
    rcases Submodule.mem_pPow_smul_top_iff.mp hmem with ⟨w, hw⟩
    induction w using Submodule.Quotient.induction_on with
    | H a =>
      rw [pow_one, witnessR2_two_smul] at hw
      have heq : Ideal.Quotient.mk WitnessI4 (2 * a - 1) = 0 := by
        rw [map_sub, map_mul, map_one, sub_eq_zero]; exact hw
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp heq) with ⟨c, hc⟩
      exact padicInt_two_irreducible.not_isUnit (isUnit_of_dvd_one ⟨a - 2 * c, by
        linear_combination -hc⟩)
  have hpheight : Module.pHeight (2 : ℤ_[2]) (1 : WitnessR2) = 0 := by
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, Module.pHeight_eq_coe_iff]
    exact ⟨by rw [pow_zero, one_smul]; trivial, hnot_mem⟩
  refine ⟨I, 1, ⟨(2 : ℤ_[2]) ^ 1 • (1 : WitnessR2),
      Submodule.mem_pPow_smul_top_iff.mpr ⟨1, rfl⟩, ?_⟩, by rw [hpheight, hlen]; exact zero_lt_one⟩
  rw [one_mul, pow_one, witnessR2_two_smul, mul_one]; exact padicInt_mod4_two_ne_zero

end Witnesses

end PaperLib.KolyvaginCohomologySystem

end
