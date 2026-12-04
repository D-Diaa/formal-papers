/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.Dual.Opposite

import Mathlib.Data.Finsupp.Encodable

/-!
# Torsionless Modules, Stable Modules, Martsinkovsky's Theorem, and the Baer–Specker Theorem

This module develops torsionless modules, projective-free (stable) modules, Martsinkovsky's
dual-vanishing characterization over hereditary and semihereditary rings, and the Baer–Specker
theorem over `ℤ`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Torsionless modules (`Module.IsTorsionless`)**: a left `R`-module `M` is *torsionless* if
   every nonzero element `m : M` is separated from `0` by some functional `φ : Module.Dual R M`.
   We establish equivalence with injectivity of `TauCeti.opDualEval R M` and with embeddability
   into a direct product `ι → R`, closure under submodules, arbitrary products, binary products,
   `R` itself, and projective modules, as well as dual nontriviality for nontrivial torsionless
   modules.
2. **Projective-free / stable modules (`Module.IsStable`)**: a left `R`-module `M` is *stable*
   (projective-free) if every projective direct summand `P` of `M` is `⊥`. We establish product
   and retract characterizations across arbitrary universes, `LinearEquiv` invariance, closure
   under direct summands and arbitrary surjective quotients, and stability whenever
   `Module.Dual R M` is subsingleton.
3. **Martsinkovsky's dual-vanishing equivalence**: over a left hereditary ring `R`
   (`Ring.IsHereditary R`), or for a finitely generated module over a left semihereditary ring `R`
   (`Ring.IsSemihereditary R`), `Subsingleton (Module.Dual R M) ↔ Module.IsStable R M`.
   Consequently, no nontrivial torsionless module in these settings is stable.
4. **The Baer–Specker theorem and separation witnesses**: `ℕ → ℤ` is not projective (and hence not
   free) over `ℤ`, even though it is torsionless (and therefore not stable over the hereditary
   ring `ℤ`), whereas `ZMod 2` over `ℤ` is stable and not torsionless.

## Main definitions

* `Module.IsTorsionless`: a left `R`-module `M` in which every nonzero element is separated from `0`
  by some `R`-linear functional `φ : Module.Dual R M`.
* `Module.IsStable`: a left `R`-module `M` with no nonzero projective direct summand.

## Main results

* `Module.isTorsionless_iff_injective_opDualEval`, `Module.isTorsionless_iff_exists_injective_pi`,
  `Module.isTorsionless_tfae`: evaluation and product-embedding characterizations of torsionless
  modules.
* `Module.IsTorsionless.of_injective`, `LinearEquiv.isTorsionless_iff`, `Submodule.isTorsionless`,
  `Module.isTorsionless_pi_iff`, `Module.isTorsionless_prod_iff`, `Module.isTorsionless_self`,
  `Module.Projective.isTorsionless`, `Module.IsTorsionless.not_subsingleton_dual`: closure
  properties and dual nontriviality for torsionless modules.
* `Module.IsStable.subsingleton_of_retract`, `Module.IsStable.subsingleton_of_equiv_prod`,
  `Module.isStable_iff_forall_equiv_prod`, `Module.isStable_iff_forall_retract`,
  `LinearEquiv.isStable_iff`, `Module.IsStable.not_projective`, `Module.IsStable.of_surjective`,
  `Module.IsStable.of_isCompl`, `Module.IsStable.quotient`, `Module.IsStable.of_dual_subsingleton`:
  retract, equivalence, quotient, and dual-vanishing criteria for stability.
* `Ring.IsHereditary.dual_subsingleton_iff_isStable`,
  `Ring.IsSemihereditary.dual_subsingleton_iff_isStable_of_finite`,
  `Module.IsTorsionless.not_isStable_of_isHereditary`,
  `Module.IsTorsionless.not_isStable_of_isSemihereditary_of_finite`: Martsinkovsky's
  dual-vanishing theorem and separation between torsionless and stable modules.
* `Int.not_projective_nat_pi`, `Int.not_free_nat_pi`, `Int.isTorsionless_nat_pi`,
  `Int.not_isStable_nat_pi`, `Int.subsingleton_dual_zmod`, `Int.isStable_zmod_two`,
  `Int.not_isTorsionless_zmod_two`: the Baer–Specker theorem over `ℤ` and concrete separation
  witnesses.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  `doi:10.1007/978-1-4612-0525-8`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, `doi:10.1007/978-1-4612-4418-9`.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Transactions of the American Mathematical Society 95 (1960), 466–488,
  `doi:10.1090/s0002-9947-1960-0157984-8`.
* S. U. Chase, *Direct products of modules*, Transactions of the American Mathematical Society 97
  (1960), 457–473, `doi:10.1090/s0002-9947-1960-0120260-3`.
* G. S. Garfinkel, *Universally torsionless and trace modules*, Transactions of the American
  Mathematical Society 215 (1976), 119–144, `doi:10.1090/s0002-9947-1976-0404334-7`.
* A. Martsinkovsky, dual-vanishing characterization of projective-free modules over hereditary
  and semihereditary rings.
* R. Baer, *Abelian groups without elements of finite order*, Duke Mathematical Journal 3 (1937),
  68–122, and E. Specker, *Additive Gruppen von Folgen ganzer Zahlen*, Portugaliae Mathematica 9
  (1950), 131–140.

## Tags

torsionless module, stable module, projective-free module, Martsinkovsky theorem, hereditary ring,
semihereditary ring, Baer-Specker theorem
-/

public section

universe u v w w₁ w₂

/-! ### 1. Torsionless modules -/

namespace Module

section Torsionless

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A left `R`-module `M` is **torsionless** if for every nonzero element `m : M`, there exists an
`R`-linear functional `φ : Module.Dual R M` with `φ m ≠ 0`. -/
class IsTorsionless : Prop where
  /-- Every nonzero element is separated from zero by a linear functional to `R`. -/
  forall_ne_zero_exists_dual : ∀ m : M, m ≠ 0 → ∃ φ : Module.Dual R M, φ m ≠ 0

/-- Definitional expansion of `Module.IsTorsionless`. -/
theorem isTorsionless_def :
    IsTorsionless R M = (∀ m : M, m ≠ 0 → ∃ φ : Module.Dual R M, φ m ≠ 0) :=
  propext ⟨fun h ↦ h.forall_ne_zero_exists_dual, fun h ↦ ⟨h⟩⟩

variable {R M}

/-- Logical equivalence characterization of `Module.IsTorsionless`. -/
theorem isTorsionless_iff :
    IsTorsionless R M ↔ ∀ m : M, m ≠ 0 → ∃ φ : Module.Dual R M, φ m ≠ 0 :=
  ⟨fun h ↦ h.forall_ne_zero_exists_dual, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton module is torsionless. -/
instance (priority := 100) IsTorsionless.of_subsingleton [Subsingleton M] : IsTorsionless R M :=
  ⟨fun m hm ↦ absurd (Subsingleton.elim m 0) hm⟩

/-- A left `R`-module `M` is torsionless if and only if the evaluation map
`TauCeti.opDualEval R M` into its opposite double dual is injective. -/
theorem isTorsionless_iff_injective_opDualEval :
    IsTorsionless R M ↔ Function.Injective (TauCeti.opDualEval R M) := by
  rw [isTorsionless_iff]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hne
    obtain ⟨φ, hφ⟩ := h m hne
    exact hφ (by simpa [TauCeti.opDualEval_apply] using LinearMap.congr_fun hm φ)
  · intro hinj m hm
    by_contra! hall
    apply hm
    apply hinj
    ext φ
    simp only [TauCeti.opDualEval_apply, map_zero, LinearMap.zero_apply]
    exact hall φ

/-- Any module admitting an `R`-linear injection into a direct product `ι → R` (for `ι` in an
arbitrary universe) is torsionless. -/
theorem IsTorsionless.of_injective_pi {ι : Type w} (f : M →ₗ[R] (ι → R))
    (hf : Function.Injective f) : IsTorsionless R M :=
  ⟨fun m hm ↦ by
    have hfm : f m ≠ 0 := fun h ↦ hm (hf (h.trans (map_zero f).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hfm
    exact ⟨(LinearMap.proj i).comp f, hi⟩⟩

/-- A left `R`-module `M` is torsionless if and only if it embeds `R`-linearly into a direct
product `ι → R` of copies of the regular module `R`. -/
theorem isTorsionless_iff_exists_injective_pi :
    IsTorsionless R M ↔ ∃ (ι : Type max u v) (f : M →ₗ[R] (ι → R)), Function.Injective f := by
  constructor
  · intro h
    let evalPi : M →ₗ[R] (Module.Dual R M → R) :=
      { toFun := fun m φ ↦ φ m
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    refine ⟨Module.Dual R M, evalPi, (injective_iff_map_eq_zero evalPi).mpr fun m hm ↦ ?_⟩
    by_contra hne
    obtain ⟨φ, hφ⟩ := h.forall_ne_zero_exists_dual m hne
    exact hφ (congrFun hm φ)
  · rintro ⟨ι, f, hf⟩
    exact IsTorsionless.of_injective_pi f hf

/-- Four-way characterization of torsionless modules. -/
theorem isTorsionless_tfae :
    List.TFAE
      [IsTorsionless R M,
       ∀ m : M, m ≠ 0 → ∃ φ : Module.Dual R M, φ m ≠ 0,
       Function.Injective (TauCeti.opDualEval R M),
       ∃ (ι : Type max u v) (f : M →ₗ[R] (ι → R)), Function.Injective f] := by
  tfae_have 1 ↔ 2 := isTorsionless_iff
  tfae_have 1 ↔ 3 := isTorsionless_iff_injective_opDualEval
  tfae_have 1 ↔ 4 := isTorsionless_iff_exists_injective_pi
  tfae_finish

/-- Torsionlessness pulls back along any injective `R`-linear map (between arbitrary
universes). -/
theorem IsTorsionless.of_injective {N : Type w} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f) [hM : IsTorsionless R M] :
    IsTorsionless R N :=
  ⟨fun n hn ↦ by
    have hfn : f n ≠ 0 := fun h ↦ hn (hf (h.trans (map_zero f).symm))
    obtain ⟨φ, hφ⟩ := hM.forall_ne_zero_exists_dual (f n) hfn
    exact ⟨φ.comp f, hφ⟩⟩

end Torsionless

end Module

namespace LinearEquiv

/-- An `R`-linear equivalence between modules in arbitrary universes preserves and reflects
torsionlessness. -/
theorem isTorsionless_iff {R : Type u} {M : Type v} {N : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.IsTorsionless R M ↔ Module.IsTorsionless R N :=
  ⟨fun _ ↦ Module.IsTorsionless.of_injective e.symm.toLinearMap e.symm.injective,
   fun _ ↦ Module.IsTorsionless.of_injective e.toLinearMap e.injective⟩

end LinearEquiv

namespace Submodule

/-- Every submodule of a torsionless module is torsionless. -/
instance isTorsionless {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionless R M] (K : Submodule R M) : Module.IsTorsionless R K :=
  Module.IsTorsionless.of_injective K.subtype K.injective_subtype

end Submodule

namespace Pi

/-- An arbitrary direct product of torsionless left `R`-modules is torsionless. -/
instance isTorsionless {R : Type u} {ι : Type w} {A : ι → Type v}
    [Ring R] [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, Module.IsTorsionless R (A i)] :
    Module.IsTorsionless R (∀ i, A i) :=
  ⟨fun x hx ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    obtain ⟨φ, hφ⟩ := Module.IsTorsionless.forall_ne_zero_exists_dual (R := R) (x i) hi
    exact ⟨φ.comp (LinearMap.proj i), hφ⟩⟩

end Pi

namespace Prod

/-- A binary product of torsionless left `R`-modules is torsionless. -/
instance isTorsionless {R : Type u} {M : Type v} {N : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.IsTorsionless R M] [Module.IsTorsionless R N] :
    Module.IsTorsionless R (M × N) :=
  ⟨fun x hx ↦ by
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext h1 h2)
      obtain ⟨φ, hφ⟩ := Module.IsTorsionless.forall_ne_zero_exists_dual (R := R) x.2 h2
      exact ⟨φ.comp (LinearMap.snd R M N), hφ⟩
    · obtain ⟨φ, hφ⟩ := Module.IsTorsionless.forall_ne_zero_exists_dual (R := R) x.1 h1
      exact ⟨φ.comp (LinearMap.fst R M N), hφ⟩⟩

end Prod

namespace Module

section TorsionlessClosure

variable {R : Type u} {M : Type v} {N : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An indexed product `∀ i, A i` is torsionless if and only if each factor `A i` is
torsionless. -/
theorem isTorsionless_pi_iff {ι : Type w} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    IsTorsionless R (∀ i, A i) ↔ ∀ i, IsTorsionless R (A i) := by
  classical
  exact ⟨fun _ i ↦ IsTorsionless.of_injective (LinearMap.single R A i) (Pi.single_injective i),
    fun _ ↦ inferInstance⟩

/-- A binary product `M × N` is torsionless if and only if both `M` and `N` are torsionless. -/
theorem isTorsionless_prod_iff :
    IsTorsionless R (M × N) ↔ IsTorsionless R M ∧ IsTorsionless R N :=
  ⟨fun _ ↦ ⟨IsTorsionless.of_injective (LinearMap.inl R M N) LinearMap.inl_injective,
    IsTorsionless.of_injective (LinearMap.inr R M N) LinearMap.inr_injective⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Every ring `R` is torsionless as a left module over itself. -/
instance isTorsionless_self : IsTorsionless R R :=
  ⟨fun _ hr ↦ ⟨LinearMap.id, hr⟩⟩

/-- Every projective left `R`-module is torsionless. -/
instance (priority := 100) Projective.isTorsionless [h : Module.Projective R M] :
    IsTorsionless R M :=
  ⟨fun m hm ↦ by
    obtain ⟨s, hs⟩ := Module.projective_def.mp h
    have hsm : s m ≠ 0 := fun h0 ↦ hm (by simpa [h0] using (hs m).symm)
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hsm
    exact ⟨(Finsupp.lapply y).comp s, hy⟩⟩

/-- A torsionless module with subsingleton dual is subsingleton. -/
theorem IsTorsionless.subsingleton_of_dual_subsingleton
    [hM : IsTorsionless R M] [Subsingleton (Module.Dual R M)] : Subsingleton M :=
  ⟨fun x y ↦ by
    by_contra hne
    obtain ⟨φ, hφ⟩ := hM.forall_ne_zero_exists_dual (x - y) (sub_ne_zero.mpr hne)
    exact hφ (by rw [Subsingleton.elim φ 0, LinearMap.zero_apply])⟩

/-- Every nontrivial torsionless left `R`-module has a nontrivial dual `Module.Dual R M`. -/
theorem IsTorsionless.not_subsingleton_dual [IsTorsionless R M] [Nontrivial M] :
    ¬ Subsingleton (Module.Dual R M) := fun _ ↦
  @false_of_nontrivial_of_subsingleton M _
    (IsTorsionless.subsingleton_of_dual_subsingleton (R := R))

end TorsionlessClosure

/-! ### 2. Projective-free (stable) modules -/

section Stable

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A left `R`-module `M` is **stable** (projective-free) if it has no nonzero projective direct
summand: whenever `IsCompl P N` and `Module.Projective R P`, we have `P = ⊥`. -/
class IsStable : Prop where
  /-- Every projective direct summand of `M` is trivial. -/
  eq_bot_of_isCompl : ∀ P N : Submodule R M, IsCompl P N → Module.Projective R P → P = ⊥

/-- Definitional expansion of `Module.IsStable`. -/
theorem isStable_def :
    IsStable R M =
      (∀ P N : Submodule R M, IsCompl P N → Module.Projective R P → P = ⊥) :=
  propext ⟨fun h ↦ h.eq_bot_of_isCompl, fun h ↦ ⟨h⟩⟩

variable {R M}

/-- Logical equivalence characterization of `Module.IsStable`. -/
theorem isStable_iff :
    IsStable R M ↔ ∀ P N : Submodule R M, IsCompl P N → Module.Projective R P → P = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isCompl, fun h ↦ ⟨h⟩⟩

/-- Any projective retract `P` (in an arbitrary universe) of a stable module `M` is
subsingleton. -/
theorem IsStable.subsingleton_of_retract {P : Type w} [AddCommGroup P] [Module R P]
    [hM : IsStable R M] [Module.Projective R P]
    (i : P →ₗ[R] M) (p : M →ₗ[R] P) (hp : p.comp i = LinearMap.id) : Subsingleton P := by
  have hi_inj : Function.Injective i :=
    Function.LeftInverse.injective (LinearMap.congr_fun hp)
  have hcompl : IsCompl (LinearMap.range i) (LinearMap.ker p) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨(Submodule.eq_bot_iff _).mpr ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rintro x ⟨⟨y, rfl⟩, hxker⟩
      have hy : y = 0 := by
        have h1 : p (i y) = 0 := LinearMap.mem_ker.mp hxker
        rwa [← LinearMap.comp_apply, hp, LinearMap.id_apply] at h1
      rw [hy, map_zero]
    · rw [← sub_add_cancel x (i (p x)), add_comm]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self i (p x)) ?_
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply p i, hp,
        LinearMap.id_apply, sub_self]
  have hproj_range : Module.Projective R (LinearMap.range i) :=
    Module.Projective.of_equiv' (LinearEquiv.ofInjective i hi_inj)
  have hbot : LinearMap.range i = ⊥ := hM.eq_bot_of_isCompl _ _ hcompl hproj_range
  refine subsingleton_of_forall_eq (0 : P) fun y ↦ hi_inj ?_
  have hy : i y ∈ LinearMap.range i := LinearMap.mem_range_self i y
  rw [hbot, Submodule.mem_bot] at hy
  exact hy.trans (map_zero i).symm

/-- If `M ≃ₗ[R] P × N` for modules `P, N` in arbitrary universes with `M` stable and `P`
projective, then `P` is subsingleton. -/
theorem IsStable.subsingleton_of_equiv_prod {P : Type w₁} {N : Type w₂}
    [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    [IsStable R M] [Module.Projective R P] (e : M ≃ₗ[R] P × N) : Subsingleton P :=
  IsStable.subsingleton_of_retract
    (e.symm.toLinearMap ∘ₗ LinearMap.inl R P N)
    (LinearMap.fst R P N ∘ₗ e.toLinearMap)
    (by ext p; simp)

/-- A module `M` is stable if and only if every projective factor in a binary product
decomposition `M ≃ₗ[R] P × N` is subsingleton. -/
theorem isStable_iff_forall_equiv_prod :
    IsStable R M ↔
      ∀ (P N : Type v) [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N],
        Module.Projective R P → (M ≃ₗ[R] P × N) → Subsingleton P := by
  constructor
  · intro _ _ _ _ _ _ _ _ e
    exact IsStable.subsingleton_of_equiv_prod e
  · intro h
    refine ⟨fun P N hPN hP ↦ ?_⟩
    have hsub := h P N hP (Submodule.prodEquivOfIsCompl P N hPN).symm
    exact (Submodule.eq_bot_iff P).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 0)

/-- A module `M` is stable if and only if every projective retract of `M` is subsingleton. -/
theorem isStable_iff_forall_retract :
    IsStable R M ↔
      ∀ (P : Type v) [AddCommGroup P] [Module R P],
        Module.Projective R P → ∀ (i : P →ₗ[R] M) (p : M →ₗ[R] P),
          p.comp i = LinearMap.id → Subsingleton P := by
  constructor
  · intro _ _ _ _ _ i p hp
    exact IsStable.subsingleton_of_retract i p hp
  · intro h
    refine ⟨fun P N hPN hP ↦ ?_⟩
    have hsub := h P hP P.subtype (P.projectionOnto N hPN)
      (Submodule.projectionOnto_comp_subtype hPN)
    exact (Submodule.eq_bot_iff P).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 0)

/-- Stability is transported across `R`-linear equivalences between arbitrary universes. -/
theorem IsStable.of_linearEquiv {N : Type w} [AddCommGroup N] [Module R N]
    [IsStable R M] (e : M ≃ₗ[R] N) : IsStable R N :=
  isStable_iff_forall_retract.mpr fun _ _ _ _ i p hp ↦
    IsStable.subsingleton_of_retract
      (e.symm.toLinearMap ∘ₗ i) (p ∘ₗ e.toLinearMap)
      (by ext x; simpa using LinearMap.congr_fun hp x)

end Stable

end Module

namespace LinearEquiv

/-- An `R`-linear equivalence between arbitrary universes preserves and reflects stability. -/
theorem isStable_iff {R : Type u} {M : Type v} {N : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.IsStable R M ↔ Module.IsStable R N :=
  ⟨fun _ ↦ Module.IsStable.of_linearEquiv e, fun _ ↦ Module.IsStable.of_linearEquiv e.symm⟩

end LinearEquiv

namespace Module

section StableClosure

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Every subsingleton module is stable. -/
instance (priority := 100) IsStable.of_subsingleton [Subsingleton M] : IsStable R M :=
  ⟨fun P _ _ _ ↦ Subsingleton.elim P ⊥⟩

/-- A nontrivial stable module cannot be projective. -/
theorem IsStable.not_projective [hM : IsStable R M] [Nontrivial M] :
    ¬ Module.Projective R M := fun _ ↦ by
  have htop : (⊤ : Submodule R M) = ⊥ :=
    hM.eq_bot_of_isCompl ⊤ ⊥ isCompl_top_bot (Module.Projective.of_equiv' Submodule.topEquiv.symm)
  exact top_ne_bot htop

/-- Every surjective image of a stable module (into an arbitrary universe) is stable. -/
theorem IsStable.of_surjective {Q : Type w} [AddCommGroup Q] [Module R Q]
    (q : M →ₗ[R] Q) (hq : Function.Surjective q) [IsStable R M] : IsStable R Q :=
  isStable_iff_forall_retract.mpr fun _ _ _ _ i p hp ↦ by
    obtain ⟨j, hj⟩ := Module.projective_lifting_property q i hq
    exact IsStable.subsingleton_of_retract j (p.comp q)
      (by rw [LinearMap.comp_assoc, hj, hp])

/-- Every direct summand of a stable module is stable. -/
theorem IsStable.of_isCompl [IsStable R M] {P N : Submodule R M} (hPN : IsCompl P N) :
    IsStable R P :=
  IsStable.of_surjective (P.projectionOnto N hPN) (P.projectionOnto_surjective hPN)

/-- Every quotient of a stable module is stable. -/
theorem IsStable.quotient [IsStable R M] (K : Submodule R M) : IsStable R (M ⧸ K) :=
  IsStable.of_surjective K.mkQ K.mkQ_surjective

private theorem subsingleton_dual_of_forall_eq_zero {A : Type u} {N : Type w}
    [Semiring A] [AddCommMonoid N] [Module A N]
    (h : ∀ χ : Module.Dual A N, χ = 0) : Subsingleton (Module.Dual A N) :=
  subsingleton_of_forall_eq 0 h

/-- Any module with subsingleton dual `Module.Dual R M` is stable. -/
theorem IsStable.of_dual_subsingleton [Subsingleton (Module.Dual R M)] : IsStable R M :=
  isStable_iff_forall_retract.mpr fun P _ _ _ i p hp ↦ by
    have hdual : Subsingleton (Module.Dual R P) :=
      subsingleton_dual_of_forall_eq_zero fun χ ↦ by
        have hcomp : χ.comp p = 0 := Subsingleton.elim (χ.comp p) 0
        calc χ = χ.comp (p.comp i) := by rw [hp, LinearMap.comp_id]
          _ = (χ.comp p).comp i := rfl
          _ = 0 := by rw [hcomp, LinearMap.zero_comp]
    exact @IsTorsionless.subsingleton_of_dual_subsingleton R P _ _ _ _ hdual

end StableClosure

end Module

/-! ### 3. Martsinkovsky's dual-vanishing equivalence -/

section Martsinkovsky

private theorem dual_subsingleton_of_isStable_of_forall_projective_range
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsStable R M)
    (hproj : ∀ φ : Module.Dual R M, Module.Projective R (LinearMap.range φ)) :
    Subsingleton (Module.Dual R M) :=
  Module.subsingleton_dual_of_forall_eq_zero fun χ ↦ by
    have : Module.Projective R (LinearMap.range χ) := hproj χ
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      χ.rangeRestrict LinearMap.id (LinearMap.surjective_rangeRestrict χ)
    have hsub : Subsingleton (LinearMap.range χ) :=
      Module.IsStable.subsingleton_of_retract s χ.rangeRestrict hs
    ext m
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨χ m, LinearMap.mem_range_self χ m⟩ : LinearMap.range χ) 0)

/-- **Martsinkovsky's dual-vanishing theorem (hereditary case)**: over a left hereditary ring `R`,
a left `R`-module `M` has trivial dual if and only if `M` is stable (projective-free). -/
theorem Ring.IsHereditary.dual_subsingleton_iff_isStable
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [hR : Ring.IsHereditary R] :
    Subsingleton (Module.Dual R M) ↔ Module.IsStable R M :=
  ⟨fun _ ↦ Module.IsStable.of_dual_subsingleton, fun hM ↦
    dual_subsingleton_of_isStable_of_forall_projective_range hM fun φ ↦
      (Ring.isHereditary_iff_forall_ideal_projective.mp hR) (LinearMap.range φ)⟩

/-- **Martsinkovsky's dual-vanishing theorem (semihereditary finite case)**: over a left
semihereditary ring `R`, a finitely generated left `R`-module `M` has trivial dual if and only if
`M` is stable (projective-free). -/
theorem Ring.IsSemihereditary.dual_subsingleton_iff_isStable_of_finite
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [hR : Ring.IsSemihereditary R] [Module.Finite R M] :
    Subsingleton (Module.Dual R M) ↔ Module.IsStable R M :=
  ⟨fun _ ↦ Module.IsStable.of_dual_subsingleton, fun hM ↦
    dual_subsingleton_of_isStable_of_forall_projective_range hM fun φ ↦ by
      have hfin : Module.Finite R (LinearMap.range φ) :=
        Module.Finite.of_surjective φ.rangeRestrict (LinearMap.surjective_rangeRestrict φ)
      exact (Ring.isSemihereditary_iff_forall_fg_ideal_projective.mp hR)
        (Module.Finite.iff_fg.mp hfin)⟩

/-- Over a left hereditary ring, no nontrivial torsionless module is stable. -/
theorem Module.IsTorsionless.not_isStable_of_isHereditary
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Ring.IsHereditary R] [Module.IsTorsionless R M] [Nontrivial M] :
    ¬ Module.IsStable R M :=
  fun hM ↦ Module.IsTorsionless.not_subsingleton_dual
    ((Ring.IsHereditary.dual_subsingleton_iff_isStable (R := R) (M := M)).mpr hM)

/-- Over a left semihereditary ring, no nontrivial finitely generated torsionless module is
stable. -/
theorem Module.IsTorsionless.not_isStable_of_isSemihereditary_of_finite
    {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    [Ring.IsSemihereditary R] [Module.Finite R M] [Module.IsTorsionless R M] [Nontrivial M] :
    ¬ Module.IsStable R M :=
  fun hM ↦ Module.IsTorsionless.not_subsingleton_dual
    ((Ring.IsSemihereditary.dual_subsingleton_iff_isStable_of_finite (R := R) (M := M)).mpr hM)

end Martsinkovsky

/-! ### 4. The Baer–Specker theorem and separation witnesses -/

namespace Int

private def twoPowIndicator (b : ℕ → Bool) (n : ℕ) : ℤ :=
  if b n then (2 : ℤ) ^ n else 0

private lemma twoPowIndicator_injective : Function.Injective twoPowIndicator := by
  intro b₁ b₂ h
  ext n
  have hn : twoPowIndicator b₁ n = twoPowIndicator b₂ n := congrFun h n
  have hpow : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  cases hb₁ : b₁ n <;> cases hb₂ : b₂ n
  · rfl
  · simp only [twoPowIndicator, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hn
    exact absurd hn.symm hpow
  · simp only [twoPowIndicator, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hn
    exact absurd hn hpow
  · rfl

private lemma eq_sum_range_piSingle_of_vanish {z : ℕ → ℤ} {N : ℕ}
    (hN : ∀ n, N ≤ n → z n = 0) :
    z = ∑ n ∈ Finset.range N, z n • Pi.single n (1 : ℤ) := by
  ext m
  rw [Finset.sum_apply]
  simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_pi_single, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact hN m (not_lt.mp hm)

private lemma section_apply_eq_zero_of_eventually_zero
    (s : (ℕ → ℤ) →ₗ[ℤ] ((ℕ → ℤ) →₀ ℤ))
    {S₀ : Set (ℕ → ℤ)}
    (hS₀ : ∀ n : ℕ, ((s (Pi.single n 1)).support : Set (ℕ → ℤ)) ⊆ S₀)
    {z : ℕ → ℤ} {N : ℕ} (hN : ∀ n, N ≤ n → z n = 0)
    {y : ℕ → ℤ} (hyS₀ : y ∉ S₀) : s z y = 0 := by
  have hmap : s z = ∑ n ∈ Finset.range N, z n • s (Pi.single n 1) := by
    conv_lhs => rw [eq_sum_range_piSingle_of_vanish hN]
    simp only [map_sum, map_smul]
  rw [hmap, ← Finsupp.lapply_apply (R := ℤ) y, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul, Finsupp.lapply_apply]
  have hyn : y ∉ (s (Pi.single n 1)).support := fun hmem ↦ hyS₀ (hS₀ n hmem)
  rw [Finsupp.notMem_support_iff.mp hyn, mul_zero]

private lemma section_twoPowIndicator_eq_zero
    (s : (ℕ → ℤ) →ₗ[ℤ] ((ℕ → ℤ) →₀ ℤ))
    {S₀ : Set (ℕ → ℤ)}
    (hS₀ : ∀ n : ℕ, ((s (Pi.single n 1)).support : Set (ℕ → ℤ)) ⊆ S₀)
    (b : ℕ → Bool) {y : ℕ → ℤ} (hyS₀ : y ∉ S₀) :
    s (twoPowIndicator b) y = 0 := by
  have hdvd : ∀ k : ℕ, (2 : ℤ) ^ k ∣ s (twoPowIndicator b) y := by
    intro k
    let z : ℕ → ℤ := fun n ↦ if n < k then twoPowIndicator b n else 0
    let u : ℕ → ℤ := fun n ↦ if k ≤ n then (if b n then (2 : ℤ) ^ (n - k) else 0) else 0
    have hdecomp : twoPowIndicator b = z + (2 : ℤ) ^ k • u := by
      ext n
      dsimp only [twoPowIndicator, z, u]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k ≤ n
      · have hnk : ¬ n < k := not_lt.mpr hkn
        simp only [hnk, ↓reduceIte, hkn, zero_add]
        cases b n <;> simp [← pow_add, Nat.add_sub_cancel' hkn]
      · simp [lt_of_not_ge hkn, hkn]
    have hz0 : ∀ n, k ≤ n → z n = 0 := fun n hn ↦
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)
    refine ⟨s u y, ?_⟩
    rw [hdecomp, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul,
      section_apply_eq_zero_of_eventually_zero s hS₀ hz0 hyS₀, zero_add]
  by_contra hne
  let k : ℕ := (s (twoPowIndicator b) y).natAbs
  obtain ⟨c, hc⟩ := hdvd k
  have hnat : k = 2 ^ k * c.natAbs := by
    simpa [k, Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hc
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hne
  have hc_pos : 0 < c.natAbs := by
    rcases Nat.eq_zero_or_pos c.natAbs with hc0 | hc_pos
    · rw [hc0, mul_zero] at hnat
      omega
    · exact hc_pos
  have hle : 2 ^ k ≤ k := (Nat.le_mul_of_pos_right (2 ^ k) hc_pos).trans_eq hnat.symm
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- **The Baer–Specker theorem**: the countable direct product `ℕ → ℤ` is not a projective
`ℤ`-module. -/
theorem not_projective_nat_pi : ¬ Module.Projective ℤ (ℕ → ℤ) := by
  intro hproj
  -- Step 1: Extract a splitting `s` and collect its supports on unit basis vectors in `S₀`.
  obtain ⟨s, hs⟩ := Module.projective_def.mp hproj
  let S₀ : Set (ℕ → ℤ) := ⋃ n : ℕ, ((s (Pi.single n 1)).support : Set (ℕ → ℤ))
  have hS₀_sub : ∀ n : ℕ, ((s (Pi.single n 1)).support : Set (ℕ → ℤ)) ⊆ S₀ :=
    fun n ↦ Set.subset_iUnion (fun k ↦ ((s (Pi.single k 1)).support : Set (ℕ → ℤ))) n
  have hS₀_count : Countable S₀ :=
    Set.countable_iUnion (fun n ↦ Finset.countable_toSet _)
  -- Step 2: Using 2-adic splitting, every `s (twoPowIndicator b)` vanishes outside `S₀`.
  let g : (ℕ → Bool) → (S₀ →₀ ℤ) :=
    fun b ↦ Finsupp.subtypeDomain (· ∈ S₀) (s (twoPowIndicator b))
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ h
    apply twoPowIndicator_injective
    apply hs.injective
    ext y
    by_cases hy : y ∈ S₀
    · simpa [g] using DFunLike.congr_fun h ⟨y, hy⟩
    · rw [section_twoPowIndicator_eq_zero s hS₀_sub b₁ hy,
        section_twoPowIndicator_eq_zero s hS₀_sub b₂ hy]
  -- Step 3: Injectivity into the countable free module `S₀ →₀ ℤ` contradicts Cantor's theorem.
  have hbool_count : Countable (ℕ → Bool) := hg_inj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he fun n ↦ !(e n n)
  have hnn := congrFun hn n
  cases h : e n n <;> simp [h] at hnn

/-- The countable direct product `ℕ → ℤ` is not a free `ℤ`-module. -/
theorem not_free_nat_pi : ¬ Module.Free ℤ (ℕ → ℤ) := fun _ ↦
  not_projective_nat_pi inferInstance

/-- The countable direct product `ℕ → ℤ` is a torsionless `ℤ`-module. -/
theorem isTorsionless_nat_pi : Module.IsTorsionless ℤ (ℕ → ℤ) :=
  inferInstance

/-- The countable direct product `ℕ → ℤ` is not stable (projective-free) over `ℤ`. -/
theorem not_isStable_nat_pi : ¬ Module.IsStable ℤ (ℕ → ℤ) :=
  @Module.IsTorsionless.not_isStable_of_isHereditary ℤ (ℕ → ℤ) _ _ _ _
    isTorsionless_nat_pi inferInstance

/-- Every finite cyclic `ℤ`-module `ZMod n` (`n ≠ 0`) has subsingleton `ℤ`-linear dual. -/
theorem subsingleton_dual_zmod (n : ℕ) [NeZero n] : Subsingleton (Module.Dual ℤ (ZMod n)) :=
  Module.subsingleton_dual_of_forall_eq_zero fun χ ↦ by
    ext x
    have hx : (n : ℤ) • x = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hmul : (n : ℤ) * χ x = 0 := by
      calc (n : ℤ) * χ x = χ ((n : ℤ) • x) := by rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hx, map_zero]
    have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
    exact (mul_eq_zero.mp hmul).resolve_left hn

/-- `ZMod 2` is a stable (projective-free) `ℤ`-module. -/
theorem isStable_zmod_two : Module.IsStable ℤ (ZMod 2) :=
  @Module.IsStable.of_dual_subsingleton ℤ (ZMod 2) _ _ _ (subsingleton_dual_zmod 2)

/-- `ZMod 2` is not a torsionless `ℤ`-module. -/
theorem not_isTorsionless_zmod_two : ¬ Module.IsTorsionless ℤ (ZMod 2) := fun _ ↦
  @Module.IsTorsionless.not_subsingleton_dual ℤ (ZMod 2) _ _ _ _ inferInstance
    (subsingleton_dual_zmod 2)

end Int

end
