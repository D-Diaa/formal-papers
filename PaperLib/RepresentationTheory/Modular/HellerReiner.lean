/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Heller–Reiner Cyclic Building Blocks and Cocycle Elimination

Over integral or non-semisimple commutative rings $R$ ($\mathbb{Z}$, $\mathbb{Z}_p$,
$\mathbb{Z}/p^2\mathbb{Z}$), representations of $C_p = \mathbb{Z}/p\mathbb{Z}$ ($p \ge 1$) involve
extensions between $R$ and $V_3(p, R) = V_1(p, R)/\mathrm{im}(\iota_N)$ producing copies of
$V_1(p, R) = (\mathbb{Z}/p\mathbb{Z} \to R)$. Following Heller and Reiner (*Representations of
cyclic groups in rings of integers. I*, Annals of Mathematics 76(1), 1962, 73–92), this module
develops building-block $R[C_p]$-modules, exact sequences, cyclic operators, Heller–Reiner
decompositions, row reductions, normalized sections, Gaussian cocycle elimination, and
instantiations over fields and $\mathbb{Z}/4\mathbb{Z}$ at $p = 2$.

## Main definitions

- `PaperLib.RepresentationTheory.Modular.CyclicRegular`,
  `PaperLib.RepresentationTheory.Modular.cyclicShift`,
  `PaperLib.RepresentationTheory.Modular.cyclicNormInclusion`,
  `PaperLib.RepresentationTheory.Modular.cyclicAugmentation`,
  `PaperLib.RepresentationTheory.Modular.cyclicNormSubmodule`,
  `PaperLib.RepresentationTheory.Modular.cyclicAugmentationKer`,
  `PaperLib.RepresentationTheory.Modular.CyclicReduced`,
  `PaperLib.RepresentationTheory.Modular.cyclicReducedShift`,
  `PaperLib.RepresentationTheory.Modular.cyclicDiff`,
  `PaperLib.RepresentationTheory.Modular.cyclicNormOp`.
- `PaperLib.RepresentationTheory.Modular.hellerReinerShift`,
  `PaperLib.RepresentationTheory.Modular.HellerReinerEquiv`,
  `PaperLib.RepresentationTheory.Modular.hellerReinerRowEquiv`,
  `PaperLib.RepresentationTheory.Modular.cyclicReducedSection`,
  `PaperLib.RepresentationTheory.Modular.cyclicRegularEquivProd`,
  `PaperLib.RepresentationTheory.Modular.cyclicSectionFunctional`,
  `PaperLib.RepresentationTheory.Modular.cyclicCocycleEndo`,
  `PaperLib.RepresentationTheory.Modular.InHellerReinerClass`.

## Main results

- `PaperLib.RepresentationTheory.Modular.cyclicAugmentation_comp_cyclicNormInclusion`,
  `PaperLib.RepresentationTheory.Modular.ker_cyclicOneSubShift_eq_cyclicNormSubmodule`,
  `PaperLib.RepresentationTheory.Modular.cyclicReducedEquivAugmentationKer`,
  `PaperLib.RepresentationTheory.Modular.exact_cyclicReducedToAugmentationKer`,
  `PaperLib.RepresentationTheory.Modular.cyclicNormOp_cyclicShift_eq`,
  `PaperLib.RepresentationTheory.Modular.cyclicNormOp_cyclicReducedShift`.
- `PaperLib.RepresentationTheory.Modular.inHellerReinerClass_iff_exists_hellerReinerEquiv`,
  `PaperLib.RepresentationTheory.Modular.not_inHellerReinerClass_zero_map`,
  `PaperLib.RepresentationTheory.Modular.exists_hellerReinerEquiv_cyclicCocycleEndo`,
  `PaperLib.RepresentationTheory.Modular.exists_hellerReinerEquiv_cyclicCocycleEndo_of_field`,
  `PaperLib.RepresentationTheory.Modular.two_zmod_four_ne_zero`,
  `PaperLib.RepresentationTheory.Modular.not_isUnit_two_zmod_four`,
  `PaperLib.RepresentationTheory.Modular.dvd_two_or_isUnit_zmod_four`,
  `PaperLib.RepresentationTheory.Modular.zmodFourUnitCocycleRegularEquiv`,
  `PaperLib.RepresentationTheory.Modular.inHellerReinerClass_zmodFour_unitCocycle`.

## References

* C. W. Curtis and I. Reiner, *Methods of Representation Theory, With Applications to Finite Groups
  and Orders, Vol. I* (1981), John Wiley & Sons, New York, §34, ISBN 0-471-18994-4.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III and Ch. XVIII,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

modular representation theory, cyclic group, Heller-Reiner, cocycle elimination, integral lattice
-/

public section

namespace PaperLib.RepresentationTheory.Modular

section BuildingBlocks

variable (p : ℕ) (R : Type*)

/-- The regular building-block $R[\mathbb{Z}/p\mathbb{Z}]$-module $V_1(p, R)$. -/
abbrev CyclicRegular : Type _ := ZMod p → R

section Semiring

variable [Semiring R]

/-- The $R$-linear shift automorphism $f \mapsto (i \mapsto f(i - g))$ on $V_1(p, R)$. -/
def cyclicShift (g : ZMod p) : CyclicRegular p R ≃ₗ[R] CyclicRegular p R :=
  LinearEquiv.funCongrLeft R R (Equiv.subRight g)

/-- Unfolding formula for `cyclicShift`. -/
theorem cyclicShift_def (g : ZMod p) (f : CyclicRegular p R) :
    cyclicShift p R g f = fun i ↦ f (i - g) := (rfl)

/-- Evaluating `cyclicShift` at `i : ZMod p` shifts the index by `-g`. -/
@[simp, grind =]
theorem cyclicShift_apply (g i : ZMod p) (f : CyclicRegular p R) :
    cyclicShift p R g f i = f (i - g) := (rfl)

/-- Evaluating `(cyclicShift p R g).symm` at `i : ZMod p` shifts the index by `+g`. -/
@[simp, grind =]
theorem cyclicShift_symm_apply (g i : ZMod p) (f : CyclicRegular p R) :
    (cyclicShift p R g).symm f i = f (i + g) := (rfl)

/-- Shifting by `0 : ZMod p` is the identity linear equivalence. -/
@[simp]
theorem cyclicShift_zero :
    cyclicShift p R 0 = LinearEquiv.refl R (CyclicRegular p R) := by
  ext; simp

/-- Shifting by `g + h` composes the shifts by `h` and `g`. -/
@[simp]
theorem cyclicShift_add (g h : ZMod p) :
    cyclicShift p R (g + h) = (cyclicShift p R h).trans (cyclicShift p R g) := by
  ext; simp [sub_sub]

/-- The inverse of `cyclicShift p R g` is `cyclicShift p R (-g)`. -/
theorem cyclicShift_symm (g : ZMod p) :
    (cyclicShift p R g).symm = cyclicShift p R (-g) := by
  ext; simp

/-- The norm inclusion $\iota_N : R \to_R V_1(p, R)$ sending $r$ to the constant function $r$. -/
def cyclicNormInclusion : R →ₗ[R] CyclicRegular p R := LinearMap.pi fun _ ↦ LinearMap.id

/-- Unfolding formula for `cyclicNormInclusion`. -/
theorem cyclicNormInclusion_def (r : R) : cyclicNormInclusion p R r = fun _ ↦ r := (rfl)

/-- Evaluating `cyclicNormInclusion p R r` at any index yields `r`. -/
@[simp, grind =]
theorem cyclicNormInclusion_apply (r : R) (i : ZMod p) :
    cyclicNormInclusion p R r i = r := (rfl)

/-- The norm submodule $\mathrm{im}(\iota_N) \subseteq V_1(p, R)$ of constant functions. -/
def cyclicNormSubmodule : Submodule R (CyclicRegular p R) :=
  LinearMap.range (cyclicNormInclusion p R)

/-- Unfolding formula for `cyclicNormSubmodule`. -/
theorem cyclicNormSubmodule_def :
    cyclicNormSubmodule p R = LinearMap.range (cyclicNormInclusion p R) := (rfl)

/-- Every value of `cyclicNormInclusion` lies in `cyclicNormSubmodule`. -/
@[simp]
theorem cyclicNormInclusion_mem_cyclicNormSubmodule (r : R) :
    cyclicNormInclusion p R r ∈ cyclicNormSubmodule p R :=
  ⟨r, rfl⟩

/-- Membership in `cyclicNormSubmodule` characterizes constant functions in `CyclicRegular p R`. -/
theorem mem_cyclicNormSubmodule_iff (f : CyclicRegular p R) :
    f ∈ cyclicNormSubmodule p R ↔ ∃ r : R, cyclicNormInclusion p R r = f := (Iff.rfl)

/-- An element $f \in V_1(p, R)$ lies in `cyclicNormSubmodule` iff it is fixed by every shift. -/
theorem mem_cyclicNormSubmodule_iff_forall_cyclicShift_eq (f : CyclicRegular p R) :
    f ∈ cyclicNormSubmodule p R ↔ ∀ g : ZMod p, cyclicShift p R g f = f := by
  rw [mem_cyclicNormSubmodule_iff]
  refine ⟨fun ⟨r, hr⟩ g ↦ by subst hr; ext; simp, fun hf ↦ ?_⟩
  exact ⟨f 0, funext fun i ↦ by simpa using (congrFun (hf (-i)) 0).symm⟩

/-- The norm inclusion $\iota_N : R \to_R V_1(p, R)$ is $C_p$-equivariant. -/
theorem cyclicShift_comp_cyclicNormInclusion (g : ZMod p) :
    (cyclicShift p R g).toLinearMap.comp (cyclicNormInclusion p R) = cyclicNormInclusion p R := by
  ext; simp

/-- The norm inclusion $\iota_N : R \to_R V_1(p, R)$ is injective. -/
theorem cyclicNormInclusion_injective : Function.Injective (cyclicNormInclusion p R) :=
  fun _ _ hr ↦ by simpa using congrFun hr 0

/-- The augmentation map $\varepsilon : V_1(p, R) \to_R R$ sending $f \mapsto \sum_i f(i)$. -/
def cyclicAugmentation [NeZero p] : CyclicRegular p R →ₗ[R] R := ∑ i : ZMod p, LinearMap.proj i

/-- Unfolding formula for `cyclicAugmentation`. -/
theorem cyclicAugmentation_def [NeZero p] :
    cyclicAugmentation p R = ∑ i : ZMod p, LinearMap.proj i := (rfl)

/-- Evaluating `cyclicAugmentation` sums the coordinates over `ZMod p`. -/
@[simp, grind =]
theorem cyclicAugmentation_apply [NeZero p] (f : CyclicRegular p R) :
    cyclicAugmentation p R f = ∑ i : ZMod p, f i :=
  LinearMap.sum_apply Finset.univ (fun i : ZMod p ↦ LinearMap.proj i) f

/-- The augmentation kernel submodule $\ker(\varepsilon) \subseteq V_1(p, R)$. -/
def cyclicAugmentationKer [NeZero p] : Submodule R (CyclicRegular p R) :=
  LinearMap.ker (cyclicAugmentation p R)

/-- Unfolding formula for `cyclicAugmentationKer`. -/
theorem cyclicAugmentationKer_def [NeZero p] :
    cyclicAugmentationKer p R = LinearMap.ker (cyclicAugmentation p R) := (rfl)

/-- Membership in `cyclicAugmentationKer` holds iff the augmentation sum vanishes. -/
@[simp, grind =]
theorem mem_cyclicAugmentationKer_iff [NeZero p] (f : CyclicRegular p R) :
    f ∈ cyclicAugmentationKer p R ↔ cyclicAugmentation p R f = 0 := (Iff.rfl)

/-- The composite $\varepsilon \circ \iota_N : R \to_R R$ equals scalar multiplication by $p$. -/
theorem cyclicAugmentation_comp_cyclicNormInclusion [NeZero p] :
    (cyclicAugmentation p R).comp (cyclicNormInclusion p R) = p • LinearMap.id := by
  ext; simp [Finset.sum_const, Finset.card_univ, ZMod.card]

/-- When $p \ne 0$, the augmentation map $\varepsilon : V_1(p, R) \to_R R$ is surjective. -/
theorem cyclicAugmentation_surjective [NeZero p] :
    Function.Surjective (cyclicAugmentation p R) := by
  intro r; classical exact ⟨fun i ↦ if i = 0 then r else 0, by simp⟩

/-- The augmentation map $\varepsilon : V_1(p, R) \to_R R$ is invariant under all cyclic shifts. -/
theorem cyclicAugmentation_comp_cyclicShift [NeZero p] (g : ZMod p) :
    (cyclicAugmentation p R).comp (cyclicShift p R g).toLinearMap = cyclicAugmentation p R :=
  LinearMap.ext fun f ↦ by
    simpa [cyclicAugmentation_apply, cyclicShift_apply] using Equiv.sum_comp (Equiv.subRight g) f

end Semiring

section CommRing

variable [CommRing R]

/-- The reduced regular (cyclotomic) module $V_3(p, R) = V_1(p, R) / \mathrm{im}(\iota_N)$. -/
abbrev CyclicReduced : Type _ := CyclicRegular p R ⧸ cyclicNormSubmodule p R

/-- Exactness of $0 \to \ker(\varepsilon) \hookrightarrow V_1(p, R) \xrightarrow{\varepsilon} R$. -/
theorem exact_subtype_cyclicAugmentation [NeZero p] :
    Function.Exact (cyclicAugmentationKer p R).subtype (cyclicAugmentation p R) :=
  cyclicAugmentationKer_def p R ▸ LinearMap.exact_subtype_ker_map (cyclicAugmentation p R)

/-- Exactness of $0 \to R \xrightarrow{\iota_N} V_1(p, R) \xrightarrow{\mathrm{mkQ}} V_3(p, R)$. -/
theorem exact_cyclicNormInclusion_mkQ :
    Function.Exact (cyclicNormInclusion p R) (cyclicNormSubmodule p R).mkQ :=
  LinearMap.exact_iff.mpr ((Submodule.ker_mkQ _).trans (cyclicNormSubmodule_def p R))

/-- The induced quotient generator shift $\bar{\sigma} : V_3(p, R) \to_R V_3(p, R)$. -/
def cyclicReducedShift : CyclicReduced p R →ₗ[R] CyclicReduced p R :=
  Submodule.mapQ (cyclicNormSubmodule p R) (cyclicNormSubmodule p R)
    (cyclicShift p R 1).toLinearMap fun f hf ↦ by
      rcases (mem_cyclicNormSubmodule_iff p R f).mp hf with ⟨r, rfl⟩
      exact (mem_cyclicNormSubmodule_iff p R _).mpr
        ⟨r, LinearMap.congr_fun (cyclicShift_comp_cyclicNormInclusion p R 1) r⟩

/-- Evaluating `cyclicReducedShift` on a quotient class shifts a representative by `1`. -/
@[simp, grind =]
theorem cyclicReducedShift_mk (f : CyclicRegular p R) :
    cyclicReducedShift p R (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (cyclicShift p R 1 f) := (rfl)

/-- The quotient shift $\bar{\sigma}$ on $V_3(p, R)$ is injective. -/
theorem cyclicReducedShift_injective : Function.Injective (cyclicReducedShift p R) := by
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with | H f =>
  induction y using Submodule.Quotient.induction_on with | H g =>
  have hmem : cyclicShift p R 1 (f - g) ∈ cyclicNormSubmodule p R := by
    rw [map_sub, ← Submodule.Quotient.eq (cyclicNormSubmodule p R)]
    exact hxy
  rcases (mem_cyclicNormSubmodule_iff p R _).mp hmem with ⟨r, hr⟩
  have hsub : f - g = cyclicNormInclusion p R r := by
    apply (cyclicShift p R 1).injective
    rw [← hr]
    exact (LinearMap.congr_fun (cyclicShift_comp_cyclicNormInclusion p R 1) r).symm
  exact (Submodule.Quotient.eq (cyclicNormSubmodule p R)).mpr
    ((mem_cyclicNormSubmodule_iff p R _).mpr ⟨r, hsub.symm⟩)

/-- The quotient shift $\bar{\sigma}$ on $V_3(p, R)$ is surjective. -/
theorem cyclicReducedShift_surjective : Function.Surjective (cyclicReducedShift p R) := by
  intro x; induction x using Submodule.Quotient.induction_on with | H f =>
  exact ⟨Submodule.Quotient.mk ((cyclicShift p R 1).symm f),
    by rw [cyclicReducedShift_mk, LinearEquiv.apply_symm_apply]⟩

/-- The quotient shift $\bar{\sigma}$ on $V_3(p, R)$ is bijective. -/
theorem cyclicReducedShift_bijective : Function.Bijective (cyclicReducedShift p R) :=
  ⟨cyclicReducedShift_injective p R, cyclicReducedShift_surjective p R⟩

/-- The induced shift action of $g \in \mathbb{Z}/p\mathbb{Z}$ on $\ker(\varepsilon)$. -/
def cyclicAugmentationKerShift [NeZero p] (g : ZMod p) :
    cyclicAugmentationKer p R →ₗ[R] cyclicAugmentationKer p R :=
  LinearMap.restrict (cyclicShift p R g).toLinearMap fun f hf ↦
    (mem_cyclicAugmentationKer_iff p R _).mpr <|
      (LinearMap.congr_fun (cyclicAugmentation_comp_cyclicShift p R g) f).trans
        ((mem_cyclicAugmentationKer_iff p R f).mp hf)

/-- Coercion of `cyclicAugmentationKerShift p R g x` to `CyclicRegular p R`. -/
@[simp, grind =]
theorem coe_cyclicAugmentationKerShift_apply [NeZero p] (g : ZMod p)
    (x : cyclicAugmentationKer p R) :
    (cyclicAugmentationKerShift p R g x : CyclicRegular p R) = cyclicShift p R g x.1 := (rfl)

/-- Shifting by `0 : ZMod p` on `cyclicAugmentationKer` is the identity map. -/
@[simp]
theorem cyclicAugmentationKerShift_zero [NeZero p] :
    cyclicAugmentationKerShift p R 0 = LinearMap.id := by
  ext x i
  simp

/-- Shifting by `g + h` on `cyclicAugmentationKer` composes the shifts by `g` and `h`. -/
@[simp]
theorem cyclicAugmentationKerShift_add [NeZero p] (g h : ZMod p) :
    cyclicAugmentationKerShift p R (g + h) =
      (cyclicAugmentationKerShift p R g).comp (cyclicAugmentationKerShift p R h) := by
  ext x i
  simp [sub_sub]

end CommRing

end BuildingBlocks

section CyclicOperators

/-- The cyclic norm operator $\mathcal{N}_p(\sigma_M) = \sum_{k=0}^{p-1} \sigma_M^k : M \to_R M$. -/
def cyclicNormOp {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (p : ℕ) (sigmaM : M →ₗ[R] M) : M →ₗ[R] M := ∑ k ∈ Finset.range p, sigmaM ^ k

/-- Unfolding formula for `cyclicNormOp`. -/
theorem cyclicNormOp_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : ℕ)
    (sigmaM : M →ₗ[R] M) : cyclicNormOp p sigmaM = ∑ k ∈ Finset.range p, sigmaM ^ k := (rfl)

/-- Pointwise evaluation of `cyclicNormOp`. -/
@[simp, grind =]
theorem cyclicNormOp_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (p : ℕ) (sigmaM : M →ₗ[R] M) (m : M) :
    cyclicNormOp p sigmaM m = ∑ k ∈ Finset.range p, (sigmaM ^ k) m :=
  LinearMap.sum_apply (Finset.range p) (fun k ↦ sigmaM ^ k) m

/-- The cyclic difference operator $1 - \sigma_M : M \to_R M$ of $\sigma_M$. -/
def cyclicDiff {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (sigmaM : M →ₗ[R] M) : M →ₗ[R] M := LinearMap.id - sigmaM

/-- Unfolding formula for `cyclicDiff`. -/
theorem cyclicDiff_def {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (sigmaM : M →ₗ[R] M) : cyclicDiff sigmaM = LinearMap.id - sigmaM := (rfl)

/-- Pointwise evaluation of `cyclicDiff`. -/
@[simp, grind =]
theorem cyclicDiff_apply {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (sigmaM : M →ₗ[R] M) (m : M) : cyclicDiff sigmaM m = m - sigmaM m := (rfl)

/-- On $(M, \mathrm{id}_M)$, the cyclic difference operator vanishes. -/
@[simp]
theorem cyclicDiff_id (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] :
    cyclicDiff (LinearMap.id : M →ₗ[R] M) = 0 := by
  ext; simp

/-- On $(M, \mathrm{id}_M)$, the cyclic norm operator equals $p \cdot \mathrm{id}_M$. -/
@[simp]
theorem cyclicNormOp_id (p : ℕ) (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    cyclicNormOp p (LinearMap.id : M →ₗ[R] M) = p • LinearMap.id := by
  ext; simp

end CyclicOperators

section ExactSequences

variable (p : ℕ) (R : Type*) [CommRing R]

/-- The generator difference operator $1 - \sigma : V_1(p, R) \to_R V_1(p, R)$. -/
def cyclicOneSubShift : CyclicRegular p R →ₗ[R] CyclicRegular p R :=
  cyclicDiff (cyclicShift p R 1).toLinearMap

/-- Unfolding formula for `cyclicOneSubShift`. -/
theorem cyclicOneSubShift_def :
    cyclicOneSubShift p R = cyclicDiff (cyclicShift p R 1).toLinearMap := (rfl)

/-- Pointwise evaluation of `cyclicOneSubShift`. -/
@[simp, grind =]
theorem cyclicOneSubShift_apply (f : CyclicRegular p R) (i : ZMod p) :
    cyclicOneSubShift p R f i = f i - f (i - 1) := (rfl)

private lemma cyclicNormSubmodule_le_ker_cyclicOneSubShift :
    cyclicNormSubmodule p R ≤ LinearMap.ker (cyclicOneSubShift p R) := by
  intro f hf
  rcases (mem_cyclicNormSubmodule_iff p R f).mp hf with ⟨r, rfl⟩
  ext; simp

/-- For $p \ne 0$, $\ker(1 - \sigma) = \mathrm{im}(\iota_N)$ inside $V_1(p, R)$. -/
theorem ker_cyclicOneSubShift_eq_cyclicNormSubmodule [NeZero p] :
    LinearMap.ker (cyclicOneSubShift p R) = cyclicNormSubmodule p R := by
  refine le_antisymm (fun f hf ↦ ?_) (cyclicNormSubmodule_le_ker_cyclicOneSubShift p R)
  have hstep (i : ZMod p) : f i = f (i - 1) := sub_eq_zero.mp (congrFun hf i)
  have hnat (n : ℕ) : f (n : ZMod p) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, hstep ((n : ZMod p) + 1), add_sub_cancel_right, ih]
  exact (mem_cyclicNormSubmodule_iff p R f).mpr
    ⟨f 0, funext fun i ↦ by rw [cyclicNormInclusion_apply, ← ZMod.natCast_zmod_val i, hnat i.val]⟩

/-- Induced $C_p$-equivariant map $\overline{1 - \sigma} : V_3(p, R) \to_R \ker(\varepsilon)$. -/
def cyclicReducedToAugmentationKer [NeZero p] : CyclicReduced p R →ₗ[R] cyclicAugmentationKer p R :=
  Submodule.liftQ (cyclicNormSubmodule p R)
    (LinearMap.codRestrict (cyclicAugmentationKer p R) (cyclicOneSubShift p R) fun f ↦ by
      rw [mem_cyclicAugmentationKer_iff, cyclicAugmentation_apply]
      simp only [cyclicOneSubShift_apply, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) f).symm)
    fun _ hf ↦ Subtype.ext (cyclicNormSubmodule_le_ker_cyclicOneSubShift p R hf)

/-- Coercion of `cyclicReducedToAugmentationKer` applied to a quotient class. -/
@[simp, grind =]
theorem coe_cyclicReducedToAugmentationKer_mk [NeZero p] (f : CyclicRegular p R) :
    (cyclicReducedToAugmentationKer p R (Submodule.Quotient.mk f) : CyclicRegular p R) =
      cyclicOneSubShift p R f := (rfl)

/-- Partial-sum lift $\tilde{g}(i) = \sum_{k=0}^{i} g(k)$ ($0 \le i < p$) across $1 - \sigma$. -/
def cyclicAugmentationKerLift : CyclicRegular p R →ₗ[R] CyclicRegular p R where
  toFun g i := ∑ k ∈ Finset.range (i.val + 1), g (k : ZMod p)
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum]

/-- Pointwise evaluation of `cyclicAugmentationKerLift`. -/
@[simp, grind =]
theorem cyclicAugmentationKerLift_apply (g : CyclicRegular p R) (i : ZMod p) :
    cyclicAugmentationKerLift p R g i = ∑ k ∈ Finset.range (i.val + 1), g (k : ZMod p) := (rfl)

private lemma cyclicOneSubShift_cyclicAugmentationKerLift [NeZero p] {g : CyclicRegular p R}
    (hg : cyclicAugmentation p R g = 0) :
    cyclicOneSubShift p R (cyclicAugmentationKerLift p R g) = g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  ext i
  rw [cyclicOneSubShift_apply]
  rcases hp_val : i.val with _ | m
  · -- Step 1: At `i = 0`, `i - 1 = n`, so the partial sum at `i - 1` is the full augmentation sum.
    have hi : i = 0 := by rw [← ZMod.natCast_zmod_val i, hp_val, Nat.cast_zero]
    subst hi
    have hsum : ∑ k ∈ Finset.range (n + 1), g (k : ZMod (n + 1)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g (k : ZMod (n + 1))) (n + 1)]
      exact (Finset.sum_congr rfl fun x _ ↦ congrArg g (ZMod.natCast_zmod_val x)).trans
        ((cyclicAugmentation_apply (n + 1) R g).symm.trans hg)
    simp [ZMod.val_neg_one, hsum]
  · -- Step 2: For `1 ≤ i.val < n + 1`, adjacent partial sums telescope to `g i`.
    have hi_eq : ((m + 1 : ℕ) : ZMod (n + 1)) = i := by rw [← hp_val, ZMod.natCast_zmod_val]
    have hsub_val : (i - 1).val = m := by
      rw [show i - 1 = (m : ZMod (n + 1)) by
        rw [← hi_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        ZMod.val_natCast_of_lt (by have := ZMod.val_lt i; omega)]
    simp [hp_val, hsub_val, Finset.sum_range_succ,
      show ((m : ZMod (n + 1)) + 1) = i by simpa [Nat.cast_add, Nat.cast_one] using hi_eq]

/-- The $C_p$-equivariant $R$-linear isomorphism $\overline{1 - \sigma} : V_3(p, R) \simeq_R
\ker(\varepsilon)$ with inverse $g \mapsto [\tilde{g}]$. -/
def cyclicReducedEquivAugmentationKer [NeZero p] :
    CyclicReduced p R ≃ₗ[R] cyclicAugmentationKer p R :=
  LinearEquiv.ofLinearMap (cyclicReducedToAugmentationKer p R)
    (((cyclicNormSubmodule p R).mkQ.comp (cyclicAugmentationKerLift p R)).comp
      (cyclicAugmentationKer p R).subtype)
    (LinearMap.ext fun g ↦ Subtype.ext <| cyclicOneSubShift_cyclicAugmentationKerLift p R
      ((mem_cyclicAugmentationKer_iff p R _).mp g.2))
    (LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H f =>
      refine (Submodule.Quotient.eq (cyclicNormSubmodule p R)).mpr
        (SetLike.ext_iff.mp (ker_cyclicOneSubShift_eq_cyclicNormSubmodule p R) _ |>.mp ?_)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact cyclicOneSubShift_cyclicAugmentationKerLift p R <|
        (mem_cyclicAugmentationKer_iff p R _).mp
          (cyclicReducedToAugmentationKer p R (Submodule.Quotient.mk f)).2)

/-- Underlying linear map of `cyclicReducedEquivAugmentationKer`. -/
theorem cyclicReducedEquivAugmentationKer_def [NeZero p] :
    (cyclicReducedEquivAugmentationKer p R).toLinearMap =
      cyclicReducedToAugmentationKer p R := (rfl)

/-- Forward evaluation of `cyclicReducedEquivAugmentationKer`. -/
@[simp, grind =]
theorem cyclicReducedEquivAugmentationKer_apply [NeZero p]
    (x : CyclicReduced p R) :
    cyclicReducedEquivAugmentationKer p R x = cyclicReducedToAugmentationKer p R x := (rfl)

/-- Inverse of `cyclicReducedEquivAugmentationKer` via `cyclicAugmentationKerLift`. -/
@[simp, grind =]
theorem cyclicReducedEquivAugmentationKer_symm_apply [NeZero p]
    (g : cyclicAugmentationKer p R) : (cyclicReducedEquivAugmentationKer p R).symm g =
      (cyclicNormSubmodule p R).mkQ (cyclicAugmentationKerLift p R g.1) := (rfl)

/-- The map $\overline{1 - \sigma}$ intertwines $\bar{\sigma}$ with the generator shift on
$\ker(\varepsilon)$. -/
theorem cyclicReducedToAugmentationKer_comp_shift [NeZero p] :
    (cyclicReducedToAugmentationKer p R).comp (cyclicReducedShift p R) =
      (cyclicAugmentationKerShift p R 1).comp (cyclicReducedToAugmentationKer p R) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H f => ext i; simp

/-- Exactness of $0 \to V_3(p, R) \to V_1(p, R) \xrightarrow{\varepsilon} R \to 0$. -/
theorem exact_cyclicReducedToAugmentationKer [NeZero p] :
    Function.Exact ((cyclicAugmentationKer p R).subtype.comp (cyclicReducedToAugmentationKer p R))
      (cyclicAugmentation p R) := by
  intro f
  refine ⟨fun hf ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸
    (mem_cyclicAugmentationKer_iff p R _).mp (cyclicReducedToAugmentationKer p R x).2⟩
  obtain ⟨x, hx⟩ := (cyclicReducedEquivAugmentationKer p R).surjective
    ⟨f, (mem_cyclicAugmentationKer_iff p R f).mpr hf⟩
  exact ⟨x, congrArg Subtype.val hx⟩

private lemma cyclicShift_pow_apply (k : ℕ) (f : CyclicRegular p R) (i : ZMod p) :
    (((cyclicShift p R 1).toLinearMap ^ k) f) i = f (i - (k : ZMod p)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearEquiv.coe_coe, cyclicShift_apply, ih]
    congr 1; push_cast; ring

/-- On $V_1(p, R)$, $\mathcal{N}_p(\sigma) = \iota_N \circ \varepsilon$. -/
theorem cyclicNormOp_cyclicShift_eq [NeZero p] :
    cyclicNormOp p (cyclicShift p R 1).toLinearMap =
      (cyclicNormInclusion p R).comp (cyclicAugmentation p R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  refine LinearMap.ext fun f ↦ ?_; ext i
  rw [cyclicNormOp_def, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    cyclicNormInclusion_apply, cyclicAugmentation_apply]
  simp_rw [cyclicShift_pow_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (i - (k : ZMod (n + 1)))) (n + 1)]
  exact (Finset.sum_congr rfl fun x _ ↦ congrArg (f <| i - ·) (ZMod.natCast_zmod_val x)).trans
    (Equiv.sum_comp (Equiv.subLeft i) f)

private lemma cyclicReducedShift_pow_mk (k : ℕ) (f : CyclicRegular p R) :
    ((cyclicReducedShift p R ^ k) ((cyclicNormSubmodule p R).mkQ f)) =
      (cyclicNormSubmodule p R).mkQ (((cyclicShift p R 1).toLinearMap ^ k) f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]; simp

/-- On $V_3(p, R)$, the cyclic norm operator $\mathcal{N}_p(\bar{\sigma})$ vanishes identically. -/
@[simp]
theorem cyclicNormOp_cyclicReducedShift [NeZero p] :
    cyclicNormOp p (cyclicReducedShift p R) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H f =>
  rw [← Submodule.mkQ_apply, LinearMap.zero_apply, cyclicNormOp_def, LinearMap.sum_apply]
  simp_rw [cyclicReducedShift_pow_mk]
  rw [← map_sum (cyclicNormSubmodule p R).mkQ, ← LinearMap.sum_apply]
  have hnorm := LinearMap.congr_fun (cyclicNormOp_cyclicShift_eq p R) f
  rw [cyclicNormOp_def] at hnorm
  rw [hnorm, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact cyclicNormInclusion_mem_cyclicNormSubmodule p R _

private lemma eq_cyclicShift_iff_mkQ_eq (f f' : CyclicRegular p R) :
    f' = cyclicShift p R 1 f ↔
      (cyclicNormSubmodule p R).mkQ f' = cyclicReducedShift p R ((cyclicNormSubmodule p R).mkQ f) ∧
        f' 0 = f (-1) := by
  refine ⟨fun h ↦ by subst h; exact ⟨by simp, by simp⟩, fun ⟨hq, h0⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := (exact_cyclicNormInclusion_mkQ p R (f' - cyclicShift p R 1 f)).mp
    (by rw [map_sub, sub_eq_zero]; exact hq)
  have heval := congrFun hr 0
  simp only [cyclicNormInclusion_apply, Pi.sub_apply, cyclicShift_apply, zero_sub, h0,
    sub_self] at heval
  rw [heval, map_zero] at hr
  exact sub_eq_zero.mp hr.symm

end ExactSequences

section HellerReinerDecomp

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Diagonal shift $\sigma_{n_1, n_2, n_3}$ on $V_1^{\oplus n_1} \oplus R^{\oplus n_2} \oplus
V_3^{\oplus n_3}$. -/
def hellerReinerShift (n₁ n₂ n₃ : ℕ) :
    ((Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) →ₗ[R]
      ((Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :=
  ((cyclicShift p R 1).toLinearMap.compLeft (Fin n₁)).prodMap
    (((LinearMap.id : R →ₗ[R] R).compLeft (Fin n₂)).prodMap
      ((cyclicReducedShift p R).compLeft (Fin n₃)))

/-- Unfolding formula for `hellerReinerShift`. -/
theorem hellerReinerShift_def (n₁ n₂ n₃ : ℕ) : hellerReinerShift p R n₁ n₂ n₃ =
    ((cyclicShift p R 1).toLinearMap.compLeft (Fin n₁)).prodMap
      (((LinearMap.id : R →ₗ[R] R).compLeft (Fin n₂)).prodMap
        ((cyclicReducedShift p R).compLeft (Fin n₃))) := (rfl)

/-- Pointwise evaluation of `hellerReinerShift`. -/
@[simp, grind =]
theorem hellerReinerShift_apply (n₁ n₂ n₃ : ℕ)
    (x : (Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :
    hellerReinerShift p R n₁ n₂ n₃ x =
      (fun i ↦ cyclicShift p R 1 (x.1 i), x.2.1, fun k ↦ cyclicReducedShift p R (x.2.2 k)) := (rfl)

/-- The diagonal shift `hellerReinerShift` is surjective for every $(n_1, n_2, n_3)$. -/
theorem hellerReinerShift_surjective (n₁ n₂ n₃ : ℕ) :
    Function.Surjective (hellerReinerShift p R n₁ n₂ n₃) := by
  intro w
  choose f₃ hf₃ using fun k : Fin n₃ ↦ cyclicReducedShift_surjective p R (w.2.2 k)
  exact ⟨(fun i ↦ (cyclicShift p R 1).symm (w.1 i), w.2.1, f₃),
    Prod.ext (funext fun i ↦ (cyclicShift p R 1).apply_symm_apply (w.1 i))
      (Prod.ext rfl (funext fun k ↦ hf₃ k))⟩

/-- A Heller–Reiner decomposition of $(V, \sigma_V)$ of type $(n_1, n_2, n_3)$: an $R$-linear
isomorphism onto $H(n_1, n_2, n_3)$ intertwining $\sigma_V$ with `hellerReinerShift`. -/
@[ext]
structure HellerReinerEquiv {V : Type*} [AddCommGroup V] [Module R V]
    (sigmaV : V →ₗ[R] V) (n₁ n₂ n₃ : ℕ) where
  /-- The underlying $R$-linear isomorphism onto $H(n_1, n_2, n_3)$. -/
  equiv : V ≃ₗ[R] ((Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R))
  /-- Equivariance $\Phi \circ \sigma_V = \sigma_{n_1, n_2, n_3} \circ \Phi$. -/
  comm : equiv.toLinearMap.comp sigmaV = (hellerReinerShift p R n₁ n₂ n₃).comp equiv.toLinearMap

namespace HellerReinerEquiv

variable {p R}

/-- Pointwise intertwining $\Phi(\sigma_V v) = \sigma_{n_1, n_2, n_3}(\Phi v)$. -/
theorem equiv_sigmaV {V : Type*} [AddCommGroup V] [Module R V] {sigmaV : V →ₗ[R] V}
    {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃) (v : V) :
    D.equiv (sigmaV v) = hellerReinerShift p R n₁ n₂ n₃ (D.equiv v) := LinearMap.congr_fun D.comm v

/-- Every endomorphism $\sigma_V$ admitting a `HellerReinerEquiv` is surjective. -/
theorem surjective {V : Type*} [AddCommGroup V] [Module R V] {sigmaV : V →ₗ[R] V}
    {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃) : Function.Surjective sigmaV := by
  intro w
  obtain ⟨x, hx⟩ := hellerReinerShift_surjective p R n₁ n₂ n₃ (D.equiv w)
  refine ⟨D.equiv.symm x, D.equiv.injective ?_⟩
  rw [D.equiv_sigmaV, LinearEquiv.apply_symm_apply, hx]

/-- Transporting a `HellerReinerEquiv` along an equivariant linear equivalence $V \simeq_R W$. -/
def ofEquiv {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {n₁ n₂ n₃ : ℕ}
    (D : HellerReinerEquiv p R sigmaW n₁ n₂ n₃) (e : V ≃ₗ[R] W)
    (he : ∀ v : V, e (sigmaV v) = sigmaW (e v)) : HellerReinerEquiv p R sigmaV n₁ n₂ n₃ :=
  ⟨e.trans D.equiv, LinearMap.ext fun v ↦ (congrArg D.equiv (he v)).trans (D.equiv_sigmaV (e v))⟩

/-- Underlying equivalence of `HellerReinerEquiv.ofEquiv`. -/
@[simp, grind =]
theorem ofEquiv_equiv {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {n₁ n₂ n₃ : ℕ}
    (D : HellerReinerEquiv p R sigmaW n₁ n₂ n₃) (e : V ≃ₗ[R] W)
    (he : ∀ v : V, e (sigmaV v) = sigmaW (e v)) : (D.ofEquiv e he).equiv = e.trans D.equiv := (rfl)

/-- Forward evaluation of `(D.ofEquiv e he).equiv`. -/
theorem ofEquiv_apply {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {n₁ n₂ n₃ : ℕ}
    (D : HellerReinerEquiv p R sigmaW n₁ n₂ n₃) (e : V ≃ₗ[R] W)
    (he : ∀ v : V, e (sigmaV v) = sigmaW (e v)) (v : V) :
    (D.ofEquiv e he).equiv v = D.equiv (e v) := (rfl)

/-- Inverse evaluation of `(D.ofEquiv e he).equiv`. -/
theorem ofEquiv_symm_apply {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {n₁ n₂ n₃ : ℕ}
    (D : HellerReinerEquiv p R sigmaW n₁ n₂ n₃) (e : V ≃ₗ[R] W)
    (he : ∀ v : V, e (sigmaV v) = sigmaW (e v))
    (x : (Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :
    (D.ofEquiv e he).equiv.symm x = e.symm (D.equiv.symm x) := (rfl)

private lemma sum_elim_apply_eq {α β γ δ : Type*} (f₀ : α → γ) (g₀ : β → γ)
    (f₁ : α → δ) (g₁ : β → δ) (φ : γ → δ)
    (hf : ∀ i, f₁ i = φ (f₀ i)) (hg : ∀ j, g₁ j = φ (g₀ j)) (x : α ⊕ β) :
    Sum.elim f₁ g₁ x = φ (Sum.elim f₀ g₀ x) := by
  rcases x with i | j <;> simp [hf, hg]

/-- Direct-sum combination of `HellerReinerEquiv`s on $(V, \sigma_V)$ and $(W, \sigma_W)$. -/
def prod {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (DV : HellerReinerEquiv p R sigmaV a₁ a₂ a₃) (DW : HellerReinerEquiv p R sigmaW b₁ b₂ b₃) :
    HellerReinerEquiv p R (sigmaV.prodMap sigmaW) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) where
  equiv := ((DV.equiv.prodCongr DW.equiv).trans
      ((LinearEquiv.prodProdProdComm R _ _ _ _).trans
        ((LinearEquiv.refl R _).prodCongr (LinearEquiv.prodProdProdComm R _ _ _ _)))).trans
    (((LinearEquiv.sumArrowLequivProdArrow (Fin a₁) (Fin b₁) R (CyclicRegular p R)).symm.trans
      (LinearEquiv.funCongrLeft R (CyclicRegular p R) finSumFinEquiv.symm)).prodCongr
      (((LinearEquiv.sumArrowLequivProdArrow (Fin a₂) (Fin b₂) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)).prodCongr
        ((LinearEquiv.sumArrowLequivProdArrow (Fin a₃) (Fin b₃) R (CyclicReduced p R)).symm.trans
          (LinearEquiv.funCongrLeft R (CyclicReduced p R) finSumFinEquiv.symm))))
  comm := LinearMap.ext fun vw ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
    · refine sum_elim_apply_eq (DV.equiv vw.1).1 (DW.equiv vw.2).1
        (DV.equiv (sigmaV vw.1)).1 (DW.equiv (sigmaW vw.2)).1 (cyclicShift p R 1)
        (congrFun (congrArg Prod.fst (DV.equiv_sigmaV vw.1)))
        (congrFun (congrArg Prod.fst (DW.equiv_sigmaV vw.2))) (finSumFinEquiv.symm k)
    · refine sum_elim_apply_eq (DV.equiv vw.1).2.1 (DW.equiv vw.2).2.1
        (DV.equiv (sigmaV vw.1)).2.1 (DW.equiv (sigmaW vw.2)).2.1 id
        (fun i ↦ by simpa using congrFun (congrArg (Prod.fst ∘ Prod.snd) (DV.equiv_sigmaV vw.1)) i)
        (fun j ↦ by simpa using congrFun (congrArg (Prod.fst ∘ Prod.snd) (DW.equiv_sigmaV vw.2)) j)
        (finSumFinEquiv.symm k)
    · refine sum_elim_apply_eq (DV.equiv vw.1).2.2 (DW.equiv vw.2).2.2
        (DV.equiv (sigmaV vw.1)).2.2 (DW.equiv (sigmaW vw.2)).2.2 (cyclicReducedShift p R)
        (congrFun (congrArg (Prod.snd ∘ Prod.snd) (DV.equiv_sigmaV vw.1)))
        (congrFun (congrArg (Prod.snd ∘ Prod.snd) (DW.equiv_sigmaV vw.2))) (finSumFinEquiv.symm k)

/-- Componentwise evaluation of `(DV.prod DW).equiv` on `(v, w)`. -/
theorem prod_equiv_apply {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (DV : HellerReinerEquiv p R sigmaV a₁ a₂ a₃) (DW : HellerReinerEquiv p R sigmaW b₁ b₂ b₃)
    (vw : V × W) :
    (DV.prod DW).equiv vw =
      (fun k ↦ Sum.elim (DV.equiv vw.1).1 (DW.equiv vw.2).1 (finSumFinEquiv.symm k),
       fun k ↦ Sum.elim (DV.equiv vw.1).2.1 (DW.equiv vw.2).2.1 (finSumFinEquiv.symm k),
       fun k ↦ Sum.elim (DV.equiv vw.1).2.2 (DW.equiv vw.2).2.2 (finSumFinEquiv.symm k)) :=
  Prod.ext (funext fun _ ↦ rfl) (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))

variable (p R) in
/-- Canonical `HellerReinerEquiv` of type $(0, 0, 0)$ on `PUnit`. -/
def zero : HellerReinerEquiv p R (0 : PUnit →ₗ[R] PUnit) 0 0 0 :=
  ⟨LinearEquiv.ofSubsingleton PUnit _, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

variable (p R) in
/-- Forward evaluation of `(HellerReinerEquiv.zero p R).equiv`. -/
@[simp, grind =]
theorem zero_equiv_apply (u : PUnit) : (zero p R).equiv u = (0, 0, 0) :=
  Subsingleton.elim _ _

variable (p R) in
/-- Inverse evaluation of `(HellerReinerEquiv.zero p R).equiv`. -/
@[simp, grind =]
theorem zero_equiv_symm_apply
    (x : (Fin 0 → CyclicRegular p R) × (Fin 0 → R) × (Fin 0 → CyclicReduced p R)) :
    (zero p R).equiv.symm x = PUnit.unit := (rfl)

variable (p R) in
/-- Canonical `HellerReinerEquiv` of type $(1, 0, 0)$ on $(V_1(p, R), \sigma)$. -/
def v1 : HellerReinerEquiv p R (cyclicShift p R 1).toLinearMap 1 0 0 :=
  ⟨LinearEquiv.ofLinearMap (((LinearEquiv.funUnique (Fin 1) R _).symm.toLinearMap).prod 0)
    ((LinearMap.proj 0).comp (LinearMap.fst R _ _))
    (LinearMap.ext fun x ↦ Prod.ext (funext fun i ↦ congrArg x.1 (Fin.eq_zero i).symm)
      (Subsingleton.elim _ _)) (LinearMap.ext fun _ ↦ rfl),
   LinearMap.ext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩

variable (p R) in
/-- Forward evaluation of `(HellerReinerEquiv.v1 p R).equiv`. -/
@[simp, grind =]
theorem v1_equiv_apply (f : CyclicRegular p R) :
    (v1 p R).equiv f = (fun _ ↦ f, 0, 0) := (rfl)

variable (p R) in
/-- Inverse evaluation of `(HellerReinerEquiv.v1 p R).equiv`. -/
@[simp, grind =]
theorem v1_equiv_symm_apply
    (x : (Fin 1 → CyclicRegular p R) × (Fin 0 → R) × (Fin 0 → CyclicReduced p R)) :
    (v1 p R).equiv.symm x = x.1 0 := (rfl)

variable (p R) in
/-- Canonical `HellerReinerEquiv` of type $(0, 1, 0)$ on $(R, \mathrm{id}_R)$. -/
def v2 : HellerReinerEquiv p R (LinearMap.id : R →ₗ[R] R) 0 1 0 :=
  ⟨LinearEquiv.ofLinearMap ((0 : R →ₗ[R] Fin 0 → CyclicRegular p R).prod
      (((LinearEquiv.funUnique (Fin 1) R R).symm.toLinearMap).prod 0))
    ((LinearMap.proj 0).comp ((LinearMap.fst R _ _).comp (LinearMap.snd R _ _)))
    (LinearMap.ext fun x ↦ Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun i ↦ congrArg x.2.1 (Fin.eq_zero i).symm) (Subsingleton.elim _ _)))
    (LinearMap.ext fun _ ↦ rfl),
   LinearMap.ext fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))⟩

variable (p R) in
/-- Forward evaluation of `(HellerReinerEquiv.v2 p R).equiv`. -/
@[simp, grind =]
theorem v2_equiv_apply (r : R) :
    (v2 p R).equiv r = (0, fun _ ↦ r, 0) := (rfl)

variable (p R) in
/-- Inverse evaluation of `(HellerReinerEquiv.v2 p R).equiv`. -/
@[simp, grind =]
theorem v2_equiv_symm_apply
    (x : (Fin 0 → CyclicRegular p R) × (Fin 1 → R) × (Fin 0 → CyclicReduced p R)) :
    (v2 p R).equiv.symm x = x.2.1 0 := (rfl)

variable (p R) in
/-- Canonical `HellerReinerEquiv` of type $(0, 0, 1)$ on $(V_3(p, R), \bar{\sigma})$. -/
def v3 : HellerReinerEquiv p R (cyclicReducedShift p R) 0 0 1 :=
  ⟨LinearEquiv.ofLinearMap ((0 : CyclicReduced p R →ₗ[R] Fin 0 → CyclicRegular p R).prod
      ((0 : CyclicReduced p R →ₗ[R] Fin 0 → R).prod
        (LinearEquiv.funUnique (Fin 1) R (CyclicReduced p R)).symm.toLinearMap))
    ((LinearMap.proj 0).comp ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _)))
    (LinearMap.ext fun y ↦ Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ congrArg y.2.2 (Fin.eq_zero i).symm)))
    (LinearMap.ext fun _ ↦ rfl),
   LinearMap.ext fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)⟩

variable (p R) in
/-- Forward evaluation of `(HellerReinerEquiv.v3 p R).equiv`. -/
@[simp, grind =]
theorem v3_equiv_apply (x : CyclicReduced p R) :
    (v3 p R).equiv x = (0, 0, fun _ ↦ x) := (rfl)

variable (p R) in
/-- Inverse evaluation of `(HellerReinerEquiv.v3 p R).equiv`. -/
@[simp, grind =]
theorem v3_equiv_symm_apply
    (x : (Fin 0 → CyclicRegular p R) × (Fin 0 → R) × (Fin 1 → CyclicReduced p R)) :
    (v3 p R).equiv.symm x = x.2.2 0 := (rfl)

end HellerReinerEquiv

/-- Heller–Reiner row-reduction automorphism shearing $V_1$-summands by $\mathrm{im}(\iota_N)$. -/
def hellerReinerRowEquiv {n₁ n₂ n₃ : ℕ} (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R))
    (S : (Fin n₃ → CyclicReduced p R) →ₗ[R] (Fin n₁ → R)) :
    ((Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) ≃ₗ[R]
      ((Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :=
  (LinearEquiv.prodComm R _ _).trans <|
    ((LinearEquiv.refl R _).skewProd (LinearEquiv.refl R _)
      (((cyclicNormInclusion p R).compLeft (Fin n₁)).comp (L.coprod S))).trans
      (LinearEquiv.prodComm R _ _)

/-- Unfolding formula for `hellerReinerRowEquiv`. -/
theorem hellerReinerRowEquiv_def {n₁ n₂ n₃ : ℕ} (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R))
    (S : (Fin n₃ → CyclicReduced p R) →ₗ[R] (Fin n₁ → R))
    (x : (Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :
    hellerReinerRowEquiv p R L S x =
      (x.1 + (((cyclicNormInclusion p R).compLeft (Fin n₁)).comp (L.coprod S)) x.2, x.2) := (rfl)

/-- Forward evaluation of `hellerReinerRowEquiv`. -/
@[simp, grind =]
theorem hellerReinerRowEquiv_apply {n₁ n₂ n₃ : ℕ}
    (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (S : (Fin n₃ → CyclicReduced p R) →ₗ[R] (Fin n₁ → R))
    (x : (Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :
    hellerReinerRowEquiv p R L S x =
      (fun i ↦ x.1 i + cyclicNormInclusion p R (L x.2.1 i + S x.2.2 i), x.2.1, x.2.2) := (rfl)

/-- Inverse evaluation of `hellerReinerRowEquiv`. -/
@[simp, grind =]
theorem hellerReinerRowEquiv_symm_apply {n₁ n₂ n₃ : ℕ}
    (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (S : (Fin n₃ → CyclicReduced p R) →ₗ[R] (Fin n₁ → R))
    (x : (Fin n₁ → CyclicRegular p R) × (Fin n₂ → R) × (Fin n₃ → CyclicReduced p R)) :
    (hellerReinerRowEquiv p R L S).symm x =
      (fun i ↦ x.1 i - cyclicNormInclusion p R (L x.2.1 i + S x.2.2 i), x.2.1, x.2.2) := (rfl)

/-- Elementary row-reduction along $L : R^{\oplus n_2} \to_R R^{\oplus n_1}$ commutes with
`hellerReinerShift`. -/
theorem hellerReinerRowEquiv_comp_shift_zero {n₁ n₂ n₃ : ℕ} (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) :
    (hellerReinerRowEquiv p R L 0).toLinearMap.comp (hellerReinerShift p R n₁ n₂ n₃) =
      (hellerReinerShift p R n₁ n₂ n₃).comp (hellerReinerRowEquiv p R L 0).toLinearMap := by
  refine LinearMap.ext fun x ↦ Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl rfl)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hellerReinerRowEquiv_apply,
    hellerReinerShift_apply, LinearMap.zero_apply, Pi.zero_apply, add_zero, map_add]
  exact congrArg (cyclicShift p R 1 (x.1 i) + ·)
    (LinearMap.congr_fun (cyclicShift_comp_cyclicNormInclusion p R 1) (L x.2.1 i)).symm

/-- Composing a `HellerReinerEquiv` with elementary row-reduction along $L$ preserves type. -/
def HellerReinerEquiv.rowStep {V : Type*} [AddCommGroup V] [Module R V] {sigmaV : V →ₗ[R] V}
    {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃)
    (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) : HellerReinerEquiv p R sigmaV n₁ n₂ n₃ :=
  ⟨D.equiv.trans (hellerReinerRowEquiv p R L 0), by
    change ((hellerReinerRowEquiv p R L 0).toLinearMap.comp D.equiv.toLinearMap).comp sigmaV =
      (hellerReinerShift p R n₁ n₂ n₃).comp
        ((hellerReinerRowEquiv p R L 0).toLinearMap.comp D.equiv.toLinearMap)
    rw [LinearMap.comp_assoc, D.comm, ← LinearMap.comp_assoc,
      hellerReinerRowEquiv_comp_shift_zero, LinearMap.comp_assoc]⟩

/-- Underlying equivalence of `HellerReinerEquiv.rowStep`. -/
@[simp, grind =]
theorem HellerReinerEquiv.rowStep_equiv {V : Type*} [AddCommGroup V] [Module R V]
    {sigmaV : V →ₗ[R] V} {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃)
    (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) :
    (D.rowStep p R L).equiv = D.equiv.trans (hellerReinerRowEquiv p R L 0) := (rfl)

/-- Forward evaluation of `(D.rowStep p R L).equiv`. -/
theorem HellerReinerEquiv.rowStep_equiv_apply {V : Type*} [AddCommGroup V] [Module R V]
    {sigmaV : V →ₗ[R] V} {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃)
    (L : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (v : V) :
    (D.rowStep p R L).equiv v = hellerReinerRowEquiv p R L 0 (D.equiv v) := (rfl)

/-- Normalized $R$-linear section $s : V_3(p, R) \to_R V_1(p, R)$, $[f] \mapsto (i \mapsto f(i) -
f(0))$. -/
def cyclicReducedSection : CyclicReduced p R →ₗ[R] CyclicRegular p R :=
  Submodule.liftQ (cyclicNormSubmodule p R)
    (LinearMap.id - (cyclicNormInclusion p R).comp (LinearMap.proj (0 : ZMod p))) fun f hf ↦ by
      rcases (mem_cyclicNormSubmodule_iff p R f).mp hf with ⟨r, rfl⟩; ext; exact sub_self r

/-- Unfolding formula for `cyclicReducedSection` on a quotient class. -/
theorem cyclicReducedSection_def (f : CyclicRegular p R) :
    cyclicReducedSection p R (Submodule.Quotient.mk f) = fun i ↦ f i - f 0 := (rfl)

/-- Coordinatewise evaluation of `cyclicReducedSection` on a quotient class. -/
@[simp, grind =]
theorem cyclicReducedSection_mk (f : CyclicRegular p R) (i : ZMod p) :
    cyclicReducedSection p R (Submodule.Quotient.mk f) i = f i - f 0 := (rfl)

/-- The normalized section `cyclicReducedSection` vanishes at index `0 : ZMod p`. -/
@[simp, grind =]
theorem cyclicReducedSection_eval_zero (x : CyclicReduced p R) :
    cyclicReducedSection p R x 0 = 0 := by
  induction x using Submodule.Quotient.induction_on with | H f => exact sub_self (f 0)

/-- `cyclicReducedSection` is a right inverse to the quotient map onto `CyclicReduced p R`. -/
@[simp, grind =]
theorem quotient_mk_cyclicReducedSection (x : CyclicReduced p R) :
    (Submodule.Quotient.mk (cyclicReducedSection p R x) : CyclicReduced p R) = x := by
  induction x using Submodule.Quotient.induction_on with | H f =>
  exact (Submodule.Quotient.eq (cyclicNormSubmodule p R)).mpr
    ⟨-f 0, funext fun i ↦ by simp [sub_eq_add_neg, add_comm]⟩

/-- Canonical $R$-linear splitting $V_1(p, R) \simeq_R R \times V_3(p, R)$, $f \mapsto (f(0), [f])$,
with inverse $(r, x) \mapsto \iota_N(r) + s(x)$. -/
def cyclicRegularEquivProd : CyclicRegular p R ≃ₗ[R] (R × CyclicReduced p R) :=
  LinearEquiv.ofLinearMap ((LinearMap.proj (0 : ZMod p)).prod (cyclicNormSubmodule p R).mkQ)
    ((cyclicNormInclusion p R).coprod (cyclicReducedSection p R))
    (LinearMap.ext fun rx ↦ Prod.ext (by simp) (((cyclicNormSubmodule p R).mkQ.map_add _ _).trans <|
      (congrArg (· + _) ((exact_cyclicNormInclusion_mkQ p R _).mpr ⟨rx.1, rfl⟩)).trans <|
        (zero_add _).trans (quotient_mk_cyclicReducedSection p R rx.2)))
    (LinearMap.ext fun f ↦ funext fun i ↦ add_sub_cancel (f 0) (f i))

/-- Forward evaluation of `cyclicRegularEquivProd`. -/
@[simp, grind =]
theorem cyclicRegularEquivProd_apply (f : CyclicRegular p R) :
    cyclicRegularEquivProd p R f = (f 0, (cyclicNormSubmodule p R).mkQ f) := (rfl)

/-- Inverse evaluation of `cyclicRegularEquivProd`. -/
@[simp, grind =]
theorem cyclicRegularEquivProd_symm_apply (rx : R × CyclicReduced p R)
    (i : ZMod p) :
    (cyclicRegularEquivProd p R).symm rx i = rx.1 + cyclicReducedSection p R rx.2 i := (rfl)

/-- Section defect functional $\Sigma_s : V_3(p, R) \to_R R$ given by $\Sigma_s(x) = -s(x)(-1)$. -/
def cyclicSectionFunctional : CyclicReduced p R →ₗ[R] R :=
  -(LinearMap.proj (-1 : ZMod p)).comp (cyclicReducedSection p R)

/-- Unfolding formula for `cyclicSectionFunctional`. -/
theorem cyclicSectionFunctional_def : cyclicSectionFunctional p R =
    -(LinearMap.proj (-1 : ZMod p)).comp (cyclicReducedSection p R) := (rfl)

/-- Pointwise evaluation of `cyclicSectionFunctional`. -/
@[simp, grind =]
theorem cyclicSectionFunctional_apply (x : CyclicReduced p R) :
    cyclicSectionFunctional p R x = -cyclicReducedSection p R x (-1) := (rfl)

/-- Lifting $\bar{\sigma}(x)$ via $s$ satisfies $\sigma(s(x)) = s(\bar{\sigma} x) -
\iota_N(\Sigma_s(x))$. -/
theorem cyclicShift_cyclicReducedSection (x : CyclicReduced p R) :
    cyclicShift p R 1 (cyclicReducedSection p R x) =
      cyclicReducedSection p R (cyclicReducedShift p R x) -
        cyclicNormInclusion p R (cyclicSectionFunctional p R x) := by
  induction x using Submodule.Quotient.induction_on with | H f =>
  ext i
  simp only [cyclicReducedShift_mk, cyclicSectionFunctional_apply, Pi.sub_apply,
    cyclicShift_apply, cyclicReducedSection_mk, cyclicNormInclusion_apply, zero_sub]
  ring

/-- The $V_3$-by-$V_2$ cocycle extension endomorphism $\sigma_C$ on
$R^{\oplus a} \oplus V_3(p, R)^{\oplus b}$ determined by $C \in \mathrm{M}_{a \times b}(R)$. -/
def cyclicCocycleEndo {a b : ℕ} (C : Matrix (Fin a) (Fin b) R) :
    ((Fin a → R) × (Fin b → CyclicReduced p R)) →ₗ[R] ((Fin a → R) × (Fin b → CyclicReduced p R)) :=
  (LinearMap.fst R _ _ + (LinearMap.pi fun i ↦ ∑ j : Fin b,
      C i j • ((cyclicSectionFunctional p R).comp (LinearMap.proj j))).comp
    (LinearMap.snd R _ _)).prod (((cyclicReducedShift p R).compLeft (Fin b)).comp
      (LinearMap.snd R _ _))

/-- Unfolding formula for `cyclicCocycleEndo`. -/
theorem cyclicCocycleEndo_def {a b : ℕ} (C : Matrix (Fin a) (Fin b) R) : cyclicCocycleEndo p R C =
    (LinearMap.fst R _ _ + (LinearMap.pi fun i ↦ ∑ j : Fin b,
        C i j • ((cyclicSectionFunctional p R).comp (LinearMap.proj j))).comp
      (LinearMap.snd R _ _)).prod (((cyclicReducedShift p R).compLeft (Fin b)).comp
        (LinearMap.snd R _ _)) := (rfl)

/-- Pointwise evaluation of `cyclicCocycleEndo`. -/
@[simp, grind =]
theorem cyclicCocycleEndo_apply {a b : ℕ} (C : Matrix (Fin a) (Fin b) R)
    (uw : (Fin a → R) × (Fin b → CyclicReduced p R)) : cyclicCocycleEndo p R C uw =
      (fun i ↦ uw.1 i + ∑ j : Fin b, C i j * cyclicSectionFunctional p R (uw.2 j),
       fun j ↦ cyclicReducedShift p R (uw.2 j)) :=
  Prod.ext (funext fun _ ↦ by simp [cyclicCocycleEndo_def]) rfl

end HellerReinerDecomp

section LatticeClass

universe u

variable (p : ℕ) (R : Type u) [CommRing R]

/-- Inductive Heller–Reiner lattice class generated by $(0, 0)$, $(V_1, \sigma)$, $(R, 1)$, and
$(V_3, \bar{\sigma})$ under direct sums and equivariant linear equivalences. -/
inductive InHellerReinerClass : ∀ {V : Type u} [AddCommGroup V] [Module R V], (V →ₗ[R] V) → Prop
  /-- The zero module `PUnit` with zero endomorphism belongs to the class. -/
  | zero : InHellerReinerClass (0 : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1})
  /-- The regular module $(V_1(p, R), \sigma)$ belongs to the class. -/
  | v1 : InHellerReinerClass
      ((cyclicShift p R 1).toLinearMap : CyclicRegular p R →ₗ[R] CyclicRegular p R)
  /-- The trivial module $(R, \mathrm{id}_R)$ belongs to the class. -/
  | v2 : InHellerReinerClass (LinearMap.id : R →ₗ[R] R)
  /-- The reduced regular module $(V_3(p, R), \bar{\sigma})$ belongs to the class. -/
  | v3 : InHellerReinerClass (cyclicReducedShift p R)
  /-- Closure under binary direct sums $(V \times W, \sigma_V \oplus \sigma_W)$. -/
  | prod {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W}
      (hV : InHellerReinerClass sigmaV) (hW : InHellerReinerClass sigmaW) :
      InHellerReinerClass (sigmaV.prodMap sigmaW)
  /-- Closure under equivariant $R$-linear equivalences $e : V \simeq_R W$. -/
  | of_equiv {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      {sigmaV : V →ₗ[R] V} {sigmaW : W →ₗ[R] W} (e : V ≃ₗ[R] W)
      (he : e.toLinearMap.comp sigmaV = sigmaW.comp e.toLinearMap)
      (hW : InHellerReinerClass sigmaW) : InHellerReinerClass sigmaV

private lemma InHellerReinerClass.pi {A : Type u} [AddCommGroup A] [Module R A]
    {sigmaA : A →ₗ[R] A} (hA : InHellerReinerClass p R sigmaA) (n : ℕ) :
    InHellerReinerClass p R (sigmaA.compLeft (Fin n)) := by
  induction n with
  | zero =>
    exact InHellerReinerClass.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → A) PUnit.{u + 1})
      (LinearMap.ext fun _ ↦ rfl) .zero
  | succ n ih =>
    exact InHellerReinerClass.of_equiv (Fin.consLinearEquiv R (fun _ : Fin (n + 1) ↦ A)).symm
      (LinearMap.ext fun _ ↦ Prod.ext rfl rfl) (.prod hA ih)

/-- Every pair $(V, \sigma_V)$ admitting a `HellerReinerEquiv` belongs to `InHellerReinerClass`. -/
theorem inHellerReinerClass_of_hellerReinerEquiv {V : Type u} [AddCommGroup V] [Module R V]
    {sigmaV : V →ₗ[R] V} {n₁ n₂ n₃ : ℕ} (D : HellerReinerEquiv p R sigmaV n₁ n₂ n₃) :
    InHellerReinerClass p R sigmaV :=
  .of_equiv D.equiv D.comm (.prod (.pi p R .v1 n₁) (.prod (.pi p R .v2 n₂) (.pi p R .v3 n₃)))

/-- A pair $(V, \sigma_V)$ belongs to `InHellerReinerClass` iff it admits a `HellerReinerEquiv` of
some multiplicity triple $(n_1, n_2, n_3) \in \mathbb{N}^3$. -/
theorem inHellerReinerClass_iff_exists_hellerReinerEquiv {V : Type u} [AddCommGroup V]
    [Module R V] {sigmaV : V →ₗ[R] V} : InHellerReinerClass p R sigmaV ↔
      ∃ n₁ n₂ n₃ : ℕ, Nonempty (HellerReinerEquiv p R sigmaV n₁ n₂ n₃) := by
  refine ⟨fun hV ↦ ?_, fun ⟨_, _, _, ⟨D⟩⟩ ↦ inHellerReinerClass_of_hellerReinerEquiv p R D⟩
  induction hV with
  | zero => exact ⟨0, 0, 0, ⟨HellerReinerEquiv.zero p R⟩⟩
  | v1 => exact ⟨1, 0, 0, ⟨HellerReinerEquiv.v1 p R⟩⟩
  | v2 => exact ⟨0, 1, 0, ⟨HellerReinerEquiv.v2 p R⟩⟩
  | v3 => exact ⟨0, 0, 1, ⟨HellerReinerEquiv.v3 p R⟩⟩
  | prod _ _ ihV ihW =>
    obtain ⟨a₁, a₂, a₃, ⟨DV⟩⟩ := ihV
    obtain ⟨b₁, b₂, b₃, ⟨DW⟩⟩ := ihW
    exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, ⟨DV.prod DW⟩⟩
  | of_equiv e he _ ihW =>
    obtain ⟨n₁, n₂, n₃, ⟨DW⟩⟩ := ihW
    exact ⟨n₁, n₂, n₃, ⟨DW.ofEquiv e (LinearMap.congr_fun he)⟩⟩

/-- Every endomorphism $\sigma_V$ in `InHellerReinerClass` is surjective. -/
theorem surjective_of_inHellerReinerClass {V : Type u} [AddCommGroup V] [Module R V]
    {sigmaV : V →ₗ[R] V} (hV : InHellerReinerClass p R sigmaV) : Function.Surjective sigmaV := by
  obtain ⟨_, _, _, ⟨D⟩⟩ := (inHellerReinerClass_iff_exists_hellerReinerEquiv p R).mp hV
  exact D.surjective

/-- On a nontrivial module $M$, $(M, 0)$ does not belong to `InHellerReinerClass`. -/
theorem not_inHellerReinerClass_zero_map {M : Type u} [AddCommGroup M] [Module R M]
    [Nontrivial M] : ¬ InHellerReinerClass p R (0 : M →ₗ[R] M) := by
  intro hM
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨_, hw⟩ := surjective_of_inHellerReinerClass p R hM m
  exact hm hw.symm

end LatticeClass

section CocycleElimination

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Canonical `HellerReinerEquiv` of type $(0, a, b)$ for the zero cocycle $\sigma_0$. -/
def HellerReinerEquiv.cocycleZero (a b : ℕ) :
    HellerReinerEquiv p R (cyclicCocycleEndo p R (0 : Matrix (Fin a) (Fin b) R)) 0 a b :=
  ⟨LinearEquiv.ofLinearMap ((0 : _ →ₗ[R] Fin 0 → CyclicRegular p R).prod LinearMap.id)
    (LinearMap.snd R _ _) (LinearMap.ext fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl)
    (LinearMap.ext fun _ ↦ rfl),
   LinearMap.ext fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun _ ↦ by simp) rfl)⟩

/-- Forward evaluation of `(HellerReinerEquiv.cocycleZero p R a b).equiv`. -/
@[simp, grind =]
theorem HellerReinerEquiv.cocycleZero_equiv_apply (a b : ℕ)
    (uw : (Fin a → R) × (Fin b → CyclicReduced p R)) :
    (HellerReinerEquiv.cocycleZero p R a b).equiv uw = (0, uw.1, uw.2) := (rfl)

/-- Inverse evaluation of `(HellerReinerEquiv.cocycleZero p R a b).equiv`. -/
@[simp, grind =]
theorem HellerReinerEquiv.cocycleZero_equiv_symm_apply (a b : ℕ)
    (x : (Fin 0 → CyclicRegular p R) × (Fin a → R) × (Fin b → CyclicReduced p R)) :
    (HellerReinerEquiv.cocycleZero p R a b).equiv.symm x = (x.2.1, x.2.2) := (rfl)

private lemma cyclicSectionSum_shift_sub [NeZero p] (x : CyclicReduced p R) :
    cyclicAugmentation p R (cyclicReducedSection p R (cyclicReducedShift p R x)) -
      cyclicAugmentation p R (cyclicReducedSection p R x) =
      (p : R) * cyclicSectionFunctional p R x := by
  induction x using Submodule.Quotient.induction_on with | H f =>
  simp only [cyclicAugmentation_apply, cyclicReducedShift_mk, cyclicReducedSection_mk,
    cyclicShift_apply, cyclicSectionFunctional_apply, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [show (∑ y : ZMod p, f (y - 1)) = ∑ y : ZMod p, f y from
    Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) f]
  ring

/-- If every entry of $C$ is divisible by $p$, shearing by $\varepsilon \circ s$ yields a
`HellerReinerEquiv` of type $(0, a, b)$. -/
theorem nonempty_hellerReinerEquiv_cyclicCocycleEndo_of_dvd [NeZero p] {a b : ℕ}
    (C : Matrix (Fin a) (Fin b) R) (hdiv : ∀ (i : Fin a) (j : Fin b), (p : R) ∣ C i j) :
    Nonempty (HellerReinerEquiv p R (cyclicCocycleEndo p R C) 0 a b) := by
  -- Step 1: Factor each entry `C i j = p * D i j` and build the `ε ∘ s` shear map `SD`.
  choose D hD using hdiv
  let SD : (Fin b → CyclicReduced p R) →ₗ[R] (Fin a → R) := LinearMap.pi fun i ↦ ∑ j : Fin b,
    D i j • (((cyclicAugmentation p R).comp (cyclicReducedSection p R)).comp (LinearMap.proj j))
  refine ⟨(HellerReinerEquiv.cocycleZero p R a b).ofEquiv
    ((LinearEquiv.prodComm R _ _).trans
      (((LinearEquiv.refl R _).skewProd (LinearEquiv.refl R _) (-SD)).trans
        (LinearEquiv.prodComm R _ _))) fun uw ↦ Prod.ext (funext fun i ↦ ?_) rfl⟩
  -- Step 2: Check intertwining via the coboundary identity `cyclicSectionSum_shift_sub`.
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodComm_apply, LinearEquiv.skewProd_apply,
    LinearEquiv.refl_apply, Prod.fst_swap, Prod.snd_swap, LinearMap.neg_apply, Pi.add_apply,
    Pi.neg_apply, cyclicCocycleEndo_apply, SD, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [show (∑ j : Fin b, C i j * cyclicSectionFunctional p R (uw.2 j)) = ∑ j : Fin b, D i j *
      (cyclicAugmentation p R (cyclicReducedSection p R (cyclicReducedShift p R (uw.2 j))) -
        cyclicAugmentation p R (cyclicReducedSection p R (uw.2 j))) from
    Finset.sum_congr rfl fun j _ ↦ by rw [cyclicSectionSum_shift_sub, hD i j]; ring]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private def cocyclePivotElimEquiv {a' b' : ℕ} (C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R)
    (u : Rˣ) : ((Fin (a' + 1) → R) × (Fin (b' + 1) → CyclicReduced p R)) ≃ₗ[R]
      ((R × CyclicReduced p R) × ((Fin a' → R) × (Fin b' → CyclicReduced p R))) :=
  (((Fin.consLinearEquiv R (fun _ : Fin (a' + 1) ↦ R)).symm.trans <|
      ((LinearEquiv.smulOfUnit (-u⁻¹)).prodCongr (LinearEquiv.refl R (Fin a' → R))).trans <|
        (LinearEquiv.refl R R).skewProd (LinearEquiv.refl R (Fin a' → R))
          (LinearMap.pi fun i ↦ C' i.succ 0 • LinearMap.id)).prodCongr
    ((Fin.consLinearEquiv R (fun _ : Fin (b' + 1) ↦ CyclicReduced p R)).symm.trans <|
      (LinearEquiv.prodComm R _ _).trans <|
        ((LinearEquiv.refl R (Fin b' → CyclicReduced p R)).skewProd
          (LinearEquiv.refl R (CyclicReduced p R))
          (∑ j : Fin b', ((↑u⁻¹ : R) * C' 0 j.succ) • LinearMap.proj j)).trans
          (LinearEquiv.prodComm R _ _))).trans
    (LinearEquiv.prodProdProdComm R R (Fin a' → R) (CyclicReduced p R) (Fin b' → CyclicReduced p R))

private lemma cocyclePivotElimEquiv_apply {a' b' : ℕ}
    (C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R) (u : Rˣ)
    (uw : (Fin (a' + 1) → R) × (Fin (b' + 1) → CyclicReduced p R)) :
    cocyclePivotElimEquiv p R C' u uw =
      ((-(↑u⁻¹ : R) * uw.1 0, uw.2 0 + ∑ j : Fin b', ((↑u⁻¹ : R) * C' 0 j.succ) • uw.2 j.succ),
       (fun i ↦ uw.1 i.succ - C' i.succ 0 * ((↑u⁻¹ : R) * uw.1 0), fun j ↦ uw.2 j.succ)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
  · simp [cocyclePivotElimEquiv, LinearEquiv.smulOfUnit, Units.smul_def]
  · simp [cocyclePivotElimEquiv, Fin.tail_def]
  · simp only [cocyclePivotElimEquiv, LinearEquiv.trans_apply, LinearEquiv.prodProdProdComm_apply,
      LinearEquiv.prodCongr_apply, Fin.consLinearEquiv_symm_apply, LinearEquiv.refl_apply,
      LinearEquiv.skewProd_apply, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
      Units.smul_def, Units.val_neg, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.add_apply, smul_eq_mul]
    change uw.1 i.succ + C' i.succ 0 * (-(↑u⁻¹ : R) * uw.1 0) =
      uw.1 i.succ - C' i.succ 0 * ((↑u⁻¹ : R) * uw.1 0)
    ring

/-- Pivot-splitting $R$-linear equivalence reassembling the normalized $(0, 0)$ pivot coordinates
into $V_1(p, R)$ when $C'_{0, 0} = u \in R^\times$. -/
def cyclicCocyclePivotSplitEquiv {a' b' : ℕ} (C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R)
    (u : Rˣ) : ((Fin (a' + 1) → R) × (Fin (b' + 1) → CyclicReduced p R)) ≃ₗ[R]
      (CyclicRegular p R × ((Fin a' → R) × (Fin b' → CyclicReduced p R))) :=
  (cocyclePivotElimEquiv p R C' u).trans ((cyclicRegularEquivProd p R).symm.prodCongr (.refl R _))

/-- Pointwise evaluation of `cyclicCocyclePivotSplitEquiv`. -/
@[simp, grind =]
theorem cyclicCocyclePivotSplitEquiv_apply {a' b' : ℕ}
    (C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R) (u : Rˣ)
    (uw : (Fin (a' + 1) → R) × (Fin (b' + 1) → CyclicReduced p R)) :
    cyclicCocyclePivotSplitEquiv p R C' u uw =
      ((cyclicRegularEquivProd p R).symm
        (-(↑u⁻¹ : R) * uw.1 0, uw.2 0 + ∑ j : Fin b', ((↑u⁻¹ : R) * C' 0 j.succ) • uw.2 j.succ),
       (fun i ↦ uw.1 i.succ - C' i.succ 0 * ((↑u⁻¹ : R) * uw.1 0), fun j ↦ uw.2 j.succ)) := by
  simp [cyclicCocyclePivotSplitEquiv, cocyclePivotElimEquiv_apply]

/-- When $C'_{0, 0} = u \in R^\times$, `cyclicCocyclePivotSplitEquiv` intertwines $\sigma_{C'}$
with $\sigma$ on $V_1(p, R)$ and the Schur-complement cocycle matrix on the remaining summands. -/
theorem cyclicCocyclePivotSplitEquiv_intertwine {a' b' : ℕ}
    (C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R) (u : Rˣ) (hu : C' 0 0 = (u : R))
    (uw : (Fin (a' + 1) → R) × (Fin (b' + 1) → CyclicReduced p R)) :
    cyclicCocyclePivotSplitEquiv p R C' u (cyclicCocycleEndo p R C' uw) =
      (((cyclicShift p R 1).toLinearMap).prodMap
        (cyclicCocycleEndo p R
          (Matrix.of fun i j ↦ C' i.succ j.succ - C' i.succ 0 * (↑u⁻¹ : R) * C' 0 j.succ)))
        (cyclicCocyclePivotSplitEquiv p R C' u uw) := by
  -- Step 1: Compute the pivot section functional on the sheared column coordinate.
  have hsec_pivot :
      cyclicSectionFunctional p R
        (uw.2 0 + ∑ j : Fin b', ((↑u⁻¹ : R) * C' 0 j.succ) • uw.2 j.succ) =
      (↑u⁻¹ : R) * ∑ j : Fin (b' + 1), C' 0 j * cyclicSectionFunctional p R (uw.2 j) := by
    rw [map_add, map_sum, Fin.sum_univ_succ, mul_add, ← mul_assoc, hu, Units.inv_mul, one_mul,
      Finset.mul_sum]
    exact congrArg (cyclicSectionFunctional p R (uw.2 0) + ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc])
  dsimp only [cyclicCocyclePivotSplitEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearMap.prodMap_apply, LinearEquiv.coe_coe]
  refine Prod.ext ((eq_cyclicShift_iff_mkQ_eq p R _ _).mpr ⟨?_, ?_⟩)
    (Prod.ext (funext fun i ↦ ?_) rfl)
  · -- Step 2: Check quotient and index-`0` compatibility on the separated `V_1(p, R)` summand.
    have hmk_symm (rx : R × CyclicReduced p R) :
        (cyclicNormSubmodule p R).mkQ ((cyclicRegularEquivProd p R).symm rx) = rx.2 :=
      congrArg Prod.snd ((cyclicRegularEquivProd p R).apply_symm_apply rx)
    rw [hmk_symm, hmk_symm]
    simp only [cocyclePivotElimEquiv_apply, cyclicCocycleEndo_apply, map_add, map_sum, map_smul]
  · simp only [cyclicRegularEquivProd_symm_apply, cyclicReducedSection_eval_zero, add_zero,
      cocyclePivotElimEquiv_apply, cyclicCocycleEndo_apply]
    have hval := congrArg Neg.neg hsec_pivot
    rw [cyclicSectionFunctional_apply, neg_neg] at hval
    rw [hval, neg_mul]
    ring
  · -- Step 3: Verify the Schur-complement cocycle action on the remaining `(a', b')` block.
    simp only [cocyclePivotElimEquiv_apply, cyclicCocycleEndo_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hu]
    simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, sub_mul, Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring

private lemma cocyclePermEquiv_intertwine {a b : ℕ} (σ₁ : Fin a ≃ Fin a) (σ₂ : Fin b ≃ Fin b)
    (C : Matrix (Fin a) (Fin b) R) (uw : (Fin a → R) × (Fin b → CyclicReduced p R)) :
    ((LinearEquiv.funCongrLeft R R σ₁).prodCongr
      (LinearEquiv.funCongrLeft R (CyclicReduced p R) σ₂)) (cyclicCocycleEndo p R C uw) =
      cyclicCocycleEndo p R (Matrix.of fun i j ↦ C (σ₁ i) (σ₂ j))
        (((LinearEquiv.funCongrLeft R R σ₁).prodCongr
          (LinearEquiv.funCongrLeft R (CyclicReduced p R) σ₂)) uw) := by
  refine Prod.ext (funext fun i ↦ ?_) rfl
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    cyclicCocycleEndo_apply, Matrix.of_apply]
  exact congrArg (uw.1 (σ₁ i) + ·)
    (Equiv.sum_comp σ₂ fun j ↦ C (σ₁ i) j * cyclicSectionFunctional p R (uw.2 j)).symm

/-- **Gaussian Cocycle Elimination (Heller–Reiner)**: if every $c \in R$ satisfies $(p : R) \mid c$
or $c \in R^\times$, every $C \in \mathrm{M}_{a \times b}(R)$ admits a `HellerReinerEquiv` on
$(R^{\oplus a} \oplus V_3(p, R)^{\oplus b}, \sigma_C)$ of type $(r, a - r, b - r)$ with
$r \le \min(a, b)$. -/
theorem exists_hellerReinerEquiv_cyclicCocycleEndo [NeZero p]
    (hDVR : ∀ c : R, (p : R) ∣ c ∨ IsUnit c) {a b : ℕ} (C : Matrix (Fin a) (Fin b) R) :
    ∃ r ≤ min a b,
      Nonempty (HellerReinerEquiv p R (cyclicCocycleEndo p R C) r (a - r) (b - r)) := by
  induction b generalizing a with
  | zero =>
    exact ⟨0, Nat.zero_le _, nonempty_hellerReinerEquiv_cyclicCocycleEndo_of_dvd p R C
      fun _ j ↦ Fin.elim0 j⟩
  | succ b' ih =>
    by_cases hdiv : ∀ (i : Fin a) (j : Fin (b' + 1)), (p : R) ∣ C i j
    · -- Step 1: If all entries are divisible by `p`, eliminate the entire cocycle directly.
      exact ⟨0, Nat.zero_le _, nonempty_hellerReinerEquiv_cyclicCocycleEndo_of_dvd p R C hdiv⟩
    · -- Step 2: Otherwise swap a unit entry `(i₀, j₀)` to `(0, 0)` and apply Schur complement.
      push Not at hdiv
      obtain ⟨i₀, j₀, hnotdiv⟩ := hdiv
      rcases a with _ | a'; · exact Fin.elim0 i₀
      let u : Rˣ := ((hDVR (C i₀ j₀)).resolve_left hnotdiv).unit
      let σ₁ : Fin (a' + 1) ≃ Fin (a' + 1) := Equiv.swap 0 i₀
      let σ₂ : Fin (b' + 1) ≃ Fin (b' + 1) := Equiv.swap 0 j₀
      let C' : Matrix (Fin (a' + 1)) (Fin (b' + 1)) R := Matrix.of fun i j ↦ C (σ₁ i) (σ₂ j)
      have hu : C' 0 0 = (u : R) := by
        dsimp only [C', Matrix.of_apply, σ₁, σ₂]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        exact IsUnit.unit_spec ((hDVR (C i₀ j₀)).resolve_left hnotdiv) |>.symm
      obtain ⟨r, hr, ⟨DW⟩⟩ := ih (Matrix.of fun i j ↦
        C' i.succ j.succ - C' i.succ 0 * (↑u⁻¹ : R) * C' 0 j.succ)
      -- Step 3: Reassemble the `V_1(p, R)` pivot summand with the inductive decomposition `DW`.
      let DPerm := (((HellerReinerEquiv.v1 p R).prod DW).ofEquiv
        (cyclicCocyclePivotSplitEquiv p R C' u)
        (cyclicCocyclePivotSplitEquiv_intertwine p R C' u hu)).ofEquiv
        ((LinearEquiv.funCongrLeft R R σ₁).prodCongr
          (LinearEquiv.funCongrLeft R (CyclicReduced p R) σ₂))
        (cocyclePermEquiv_intertwine p R σ₁ σ₂ C)
      have h₁ : 1 + r = r + 1 := Nat.add_comm 1 r
      have h₂ : 0 + (a' - r) = a' + 1 - (r + 1) := by omega
      have h₃ : 0 + (b' - r) = b' + 1 - (r + 1) := by omega
      exact ⟨r + 1, by omega, ⟨h₃ ▸ h₂ ▸ h₁ ▸ DPerm⟩⟩

/-- Under `∀ c : R, (p : R) ∣ c ∨ IsUnit c`, every cocycle extension belongs to
`InHellerReinerClass`. -/
theorem inHellerReinerClass_cyclicCocycleEndo [NeZero p]
    (hDVR : ∀ c : R, (p : R) ∣ c ∨ IsUnit c) {a b : ℕ} (C : Matrix (Fin a) (Fin b) R) :
    InHellerReinerClass p R (cyclicCocycleEndo p R C) := by
  obtain ⟨r, _, ⟨D⟩⟩ := exists_hellerReinerEquiv_cyclicCocycleEndo p R hDVR C
  exact inHellerReinerClass_of_hellerReinerEquiv p R D

end CocycleElimination

section FieldAndLocalRingInstantiations

/-- Over any field $F$, every element $c \in F$ is divisible by $x \in F$ or a unit. -/
theorem dvd_or_isUnit_of_field {F : Type*} [Field F] (x c : F) : x ∣ c ∨ IsUnit c := by
  by_cases hc : c = 0; · exact Or.inl (hc ▸ dvd_zero _)
  exact Or.inr (IsUnit.mk0 c hc)

/-- Unconditional Heller–Reiner cocycle elimination over any field $F$ ($p \ne 0$). -/
theorem exists_hellerReinerEquiv_cyclicCocycleEndo_of_field (p : ℕ) [NeZero p]
    (F : Type*) [Field F] {a b : ℕ} (C : Matrix (Fin a) (Fin b) F) :
    ∃ r ≤ min a b,
      Nonempty (HellerReinerEquiv p F (cyclicCocycleEndo p F C) r (a - r) (b - r)) :=
  exists_hellerReinerEquiv_cyclicCocycleEndo p F (dvd_or_isUnit_of_field (p : F)) C

/-- Over any field $F$ and $p \ne 0$, every cocycle extension belongs to `InHellerReinerClass`. -/
theorem inHellerReinerClass_cyclicCocycleEndo_of_field (p : ℕ) [NeZero p]
    (F : Type*) [Field F] {a b : ℕ} (C : Matrix (Fin a) (Fin b) F) :
    InHellerReinerClass p F (cyclicCocycleEndo p F C) :=
  inHellerReinerClass_cyclicCocycleEndo p F (dvd_or_isUnit_of_field (p : F)) C

/-- In the finite local ring $\mathbb{Z}/4\mathbb{Z}$, the element $2$ is nonzero. -/
theorem two_zmod_four_ne_zero : (2 : ZMod 4) ≠ 0 := by decide

/-- In $\mathbb{Z}/4\mathbb{Z}$, $2$ is not a unit (so $\mathbb{Z}/4\mathbb{Z}$ is not a field). -/
theorem not_isUnit_two_zmod_four : ¬ IsUnit (2 : ZMod 4) := by
  rintro ⟨⟨u, v, huv, _⟩, rfl⟩; fin_cases v <;> exact absurd huv (by decide)

/-- Every element of $\mathbb{Z}/4\mathbb{Z}$ is divisible by $2$ or a unit. -/
theorem dvd_two_or_isUnit_zmod_four (c : ZMod 4) : (2 : ZMod 4) ∣ c ∨ IsUnit c := by
  fin_cases c
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr isUnit_one
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩

/-- Unconditional Heller–Reiner cocycle elimination over $\mathbb{Z}/4\mathbb{Z}$ at $p = 2$. -/
theorem exists_hellerReinerEquiv_cyclicCocycleEndo_zmod_four {a b : ℕ}
    (C : Matrix (Fin a) (Fin b) (ZMod 4)) : ∃ r ≤ min a b,
      Nonempty (HellerReinerEquiv 2 (ZMod 4) (cyclicCocycleEndo 2 (ZMod 4) C) r (a - r) (b - r)) :=
  exists_hellerReinerEquiv_cyclicCocycleEndo 2 (ZMod 4) dvd_two_or_isUnit_zmod_four C

/-- Explicit `HellerReinerEquiv` of type $(1, 0, 0)$ for $C = (1)$ over $\mathbb{Z}/4\mathbb{Z}$ at
$p = 2$. -/
def zmodFourUnitCocycleEquiv :
    HellerReinerEquiv 2 (ZMod 4)
      (cyclicCocycleEndo 2 (ZMod 4) (1 : Matrix (Fin 1) (Fin 1) (ZMod 4))) 1 0 0 :=
  ((HellerReinerEquiv.v1 2 (ZMod 4)).prod
    (HellerReinerEquiv.cocycleZero 2 (ZMod 4) 0 0)).ofEquiv
    (cyclicCocyclePivotSplitEquiv 2 (ZMod 4) (1 : Matrix (Fin 1) (Fin 1) (ZMod 4)) 1) fun uw ↦ by
      have h := cyclicCocyclePivotSplitEquiv_intertwine 2 (ZMod 4)
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 4)) 1 (Matrix.one_apply_eq 0) uw
      rwa [Subsingleton.elim (Matrix.of _ : Matrix (Fin 0) (Fin 0) (ZMod 4)) 0] at h

/-- Unfolding formula for `zmodFourUnitCocycleEquiv.equiv`. -/
theorem zmodFourUnitCocycleEquiv_def : zmodFourUnitCocycleEquiv.equiv =
    (cyclicCocyclePivotSplitEquiv 2 (ZMod 4) (1 : Matrix (Fin 1) (Fin 1) (ZMod 4)) 1).trans
      ((HellerReinerEquiv.v1 2 (ZMod 4)).prod
        (HellerReinerEquiv.cocycleZero 2 (ZMod 4) 0 0)).equiv := (rfl)

/-- Equivariant $\mathbb{Z}/4\mathbb{Z}$-linear isomorphism identifying
$(\mathbb{Z}/4\mathbb{Z} \times V_3(2, \mathbb{Z}/4\mathbb{Z}), \sigma_{(1)})$ with
$(V_1(2, \mathbb{Z}/4\mathbb{Z}), \sigma)$. -/
def zmodFourUnitCocycleRegularEquiv :
    (ZMod 4 × CyclicReduced 2 (ZMod 4)) ≃ₗ[ZMod 4] CyclicRegular 2 (ZMod 4) :=
  (((LinearEquiv.funUnique (Fin 1) (ZMod 4) (ZMod 4)).symm.prodCongr
    (LinearEquiv.funUnique (Fin 1) (ZMod 4) (CyclicReduced 2 (ZMod 4))).symm).trans
    zmodFourUnitCocycleEquiv.equiv).trans (HellerReinerEquiv.v1 2 (ZMod 4)).equiv.symm

/-- Pointwise evaluation of `zmodFourUnitCocycleRegularEquiv`. -/
@[simp, grind =]
theorem zmodFourUnitCocycleRegularEquiv_apply
    (uw : ZMod 4 × CyclicReduced 2 (ZMod 4)) : zmodFourUnitCocycleRegularEquiv uw =
      (zmodFourUnitCocycleEquiv.equiv (fun _ ↦ uw.1, fun _ ↦ uw.2)).1 0 := (rfl)

/-- `zmodFourUnitCocycleRegularEquiv` intertwines $(r, x) \mapsto (r + \Sigma_s(x), \bar{\sigma} x)$
with $\sigma$ on $V_1(2, \mathbb{Z}/4\mathbb{Z})$. -/
theorem zmodFourUnitCocycleRegularEquiv_intertwine (r : ZMod 4) (x : CyclicReduced 2 (ZMod 4)) :
    zmodFourUnitCocycleRegularEquiv
      (r + cyclicSectionFunctional 2 (ZMod 4) x, cyclicReducedShift 2 (ZMod 4) x) =
      cyclicShift 2 (ZMod 4) 1 (zmodFourUnitCocycleRegularEquiv (r, x)) := by
  rw [zmodFourUnitCocycleRegularEquiv_apply, zmodFourUnitCocycleRegularEquiv_apply]
  have h1 := congrFun (congrArg Prod.fst
    (zmodFourUnitCocycleEquiv.equiv_sigmaV (fun _ ↦ r, fun _ ↦ x))) 0
  have hact : cyclicCocycleEndo 2 (ZMod 4) (1 : Matrix (Fin 1) (Fin 1) (ZMod 4))
      (fun _ ↦ r, fun _ ↦ x) = (fun _ ↦ r + cyclicSectionFunctional 2 (ZMod 4) x,
       fun _ ↦ cyclicReducedShift 2 (ZMod 4) x) := by
    ext i <;> (rw [Fin.eq_zero i]; simp)
  rwa [hact, hellerReinerShift_apply] at h1

/-- The unit-cocycle extension over $\mathbb{Z}/4\mathbb{Z}$ at $p = 2$ belongs to
`InHellerReinerClass`. -/
theorem inHellerReinerClass_zmodFour_unitCocycle :
    InHellerReinerClass 2 (ZMod 4)
      (cyclicCocycleEndo 2 (ZMod 4) (1 : Matrix (Fin 1) (Fin 1) (ZMod 4))) :=
  inHellerReinerClass_of_hellerReinerEquiv 2 (ZMod 4) zmodFourUnitCocycleEquiv

end FieldAndLocalRingInstantiations

end PaperLib.RepresentationTheory.Modular
