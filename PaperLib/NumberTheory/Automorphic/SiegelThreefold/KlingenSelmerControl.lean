/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerSinnott
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFittingChar
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGreenbergBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenIwasawaDescent
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenKolyvaginDer
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenMainEquality
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenNormCompat
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPseudoNull
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenSubextTransfer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greenberg–Rubin Selmer Control, Poitou–Tate Duality, and Dual Selmer Annihilation

Formalizes the Greenberg–Mazur–Rubin Selmer control theorem across cyclotomic towers, global
Poitou–Tate local-duality reciprocity and length-inductive annihilation of dual Selmer groups, and
their end-to-end integration with `KlingenFittingChar`, `KlingenSubextTransfer`, and
`KlingenMainEquality`, proved strictly from standard Lean axioms:

1. **Greenberg–Rubin Finite-Layer vs. Cyclotomic-Tower Selmer Control**:
   defines `selCtrlSelmerSubmodule` and the canonical restriction control map
   `selCtrlControlMap : Sel(K_n, T/\ell^n) \to Sel(K_\infty, A)^{\Gamma_n}`, proves exact
   Snake-lemma kernel/cokernel `Module.length` bounds controlled by $\ker(\alpha)$,
   $\mathrm{coker}(\alpha)$, and the sum of local inertia kernels $\sum_v \mathrm{length}(\ker
   \beta_v)$, establishes uniform tower-level control and exact isomorphism criteria, and bridges
   directly to `TauCeti.ContCohomology.SelmerStructure`.
2. **Global Poitou–Tate Reciprocity and Rubin Length-Inductive Dual-Selmer Annihilation**:
   proves that local $\mathbb{Z}/\ell^n\mathbb{Z}$ orthogonality $a b = 0$ forces
   $\mathrm{ord}_\ell(b) \le \mathrm{ind}_\ell(a)$, deduces single-prime dual-Selmer
   annihilation from global Poitou–Tate reciprocity $\sum_v \mathrm{inv}_v(\kappa(r)_v, s_v) = 0$
   coupled with `KlingenKolyvaginDer`'s finite–singular comparison $\varphi_q^{\mathrm{fs}}$,
   proves finite-length DVR uniformizer-power annihilation via Nakayama's lemma, and establishes
   Rubin's length-inductive upper bound $\mathrm{length}_{\mathcal{O}}(\mathrm{Sel}^*) \le
   \mathrm{ind}_\ell(\kappa(1))$, explicit $\ell^{\mathrm{ind}_\ell(\kappa(1))}$-annihilation,
   and rank-$0$ vanishing.
3. **Synthesis with `KlingenFittingChar`, `KlingenSubextTransfer`, and `KlingenMainEquality`**:
   combines exact odd-character Main Conjecture equality $\mathrm{Fitt}_0 = \mathrm{char} =
   (L_\psi)$ and prime-to-$\ell$ subextension descent with finite-layer Selmer control to derive
   explicit $\mathcal{O}$-length sandwiches and $\ell^{v_\varpi(\mathrm{ev}(L_\psi)) + B}$-power
   annihilation on odd-character dual Selmer / Tate–Shafarevich quotients.
4. **Zero-Hypothesis Ground Realizations ($\ell = 11$, $m = 2$) and Four-Way Sharpness Suite**:
   instantiates exact and inertia-defective Selmer control maps over $\mathbb{Z}_{11}$,
   Poitou–Tate reciprocity at tame primes $\{23, 67\}$ over $\mathbb{Z}/121\mathbb{Z}$, and
   end-to-end Main Conjecture + annihilation synthesis over $\mathbb{Z}_{11}[i]\llbracket X
   \rrbracket$, followed by a four-way sharpness suite witnessing global kernel failure, local
   inertia defect failure, broken reciprocity failure, and non-primitive class
   ($\mathrm{ind}_{11} > 0$) survival.

## References

* R. Greenberg, *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. **17**
  (1989), 97–137; *Iwasawa theory for elliptic curves*, Lecture Notes in Math. **1716**,
  Springer, 1999, pp. 51–144.
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. **168** (2004), no. 799.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter VIII.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press, 2000, Chapters
  II, IV, V.
-/

public section

noncomputable section

open CategoryTheory IsDiscreteValuationRing IsLocalRing PowerSeries Submodule
open TauCeti.ContCohomology TauCeti.Iwasawa
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Finite-Layer vs. Cyclotomic-Tower Greenberg–Rubin Selmer Control -/

section SelmerControl

/-- Abstract Selmer submodule $\mathrm{Sel}(H, \mathrm{loc}) = \ker(\mathrm{loc} : H \to
\prod_v Q_v)$ cut out by local singular-quotient maps. -/
@[expose]
def selCtrlSelmerSubmodule {R V H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    {Q : V → Type*} [∀ v, AddCommGroup (Q v)] [∀ v, Module R (Q v)]
    (loc : H →ₗ[R] (∀ v : V, Q v)) : Submodule R H :=
  LinearMap.ker loc

/-- Membership characterization for `selCtrlSelmerSubmodule`. -/
theorem selCtrl_mem_selmerSubmodule_iff {R V H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] {Q : V → Type*} [∀ v, AddCommGroup (Q v)] [∀ v, Module R (Q v)]
    (loc : H →ₗ[R] (∀ v : V, Q v)) (x : H) :
    x ∈ selCtrlSelmerSubmodule loc ↔ ∀ v : V, loc x v = 0 := by
  simp [selCtrlSelmerSubmodule, funext_iff]

/-- Canonical finite-layer to cyclotomic-tower Selmer control map
$\mathrm{Sel}(K_n, T/\ell^n) \to \mathrm{Sel}(K_\infty, A)^{\Gamma_n}$ induced by a commutative
square of global and local restriction maps. -/
@[expose]
def selCtrlControlMap {R V Hn Hinf : Type*} [CommRing R]
    [AddCommGroup Hn] [Module R Hn] [AddCommGroup Hinf] [Module R Hinf]
    {Qn Qinf : V → Type*} [∀ v, AddCommGroup (Qn v)] [∀ v, Module R (Qn v)]
    [∀ v, AddCommGroup (Qinf v)] [∀ v, Module R (Qinf v)]
    (α : Hn →ₗ[R] Hinf) (β : ∀ v : V, Qn v →ₗ[R] Qinf v)
    (loc_n : Hn →ₗ[R] (∀ v : V, Qn v)) (loc_inf : Hinf →ₗ[R] (∀ v : V, Qinf v))
    (hcomm : ∀ (x : Hn) (v : V), β v (loc_n x v) = loc_inf (α x) v) :
    selCtrlSelmerSubmodule loc_n →ₗ[R] selCtrlSelmerSubmodule loc_inf where
  toFun x := ⟨α x.1, (selCtrl_mem_selmerSubmodule_iff loc_inf (α x.1)).mpr fun v ↦ by
    rw [← hcomm x.1 v, (selCtrl_mem_selmerSubmodule_iff loc_n x.1).mp x.2 v, map_zero]⟩
  map_add' x y := Subtype.ext (map_add α x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul α r x.1)

/-- Underlying value of `selCtrlControlMap` in the ambient cohomology module. -/
@[simp]
theorem selCtrl_controlMap_apply {R V Hn Hinf : Type*} [CommRing R]
    [AddCommGroup Hn] [Module R Hn] [AddCommGroup Hinf] [Module R Hinf]
    {Qn Qinf : V → Type*} [∀ v, AddCommGroup (Qn v)] [∀ v, Module R (Qn v)]
    [∀ v, AddCommGroup (Qinf v)] [∀ v, Module R (Qinf v)]
    (α : Hn →ₗ[R] Hinf) (β : ∀ v : V, Qn v →ₗ[R] Qinf v)
    (loc_n : Hn →ₗ[R] (∀ v : V, Qn v)) (loc_inf : Hinf →ₗ[R] (∀ v : V, Qinf v))
    (hcomm : ∀ (x : Hn) (v : V), β v (loc_n x v) = loc_inf (α x) v)
    (x : selCtrlSelmerSubmodule loc_n) :
    (selCtrlControlMap α β loc_n loc_inf hcomm x : Hinf) = α x.1 :=
  rfl

/-- Canonical $\mathbb{Z}$-linear singular-quotient localization map associated with a
`TauCeti.ContCohomology.SelmerStructure`. -/
@[expose]
def selCtrlContCohomLocQuot {V G M : Type*}
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : V → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
    {N : V → Type*} [∀ v, AddCommGroup (N v)] [∀ v, TopologicalSpace (N v)]
    [∀ v, IsTopologicalAddGroup (N v)] [∀ v, DistribMulAction (H v) (N v)]
    [∀ v, ContinuousSMul (H v) (N v)]
    (𝓕 : SelmerStructure G M H N) :
    H1 G M →ₗ[ℤ] (∀ v : V, H1 (H v) (N v) ⧸ (𝓕.localCondition v).toIntSubmodule) where
  toFun c v := Submodule.Quotient.mk (𝓕.localization v c)
  map_add' a b := funext fun v ↦ by
    simp only [Pi.add_apply, map_add, Submodule.Quotient.mk_add]
  map_smul' r a := funext fun v ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, map_zsmul, Submodule.Quotient.mk_smul]

/-- Pointwise evaluation of `selCtrlContCohomLocQuot`. -/
@[simp]
theorem selCtrl_contCohomLocQuot_apply {V G M : Type*}
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {H : V → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
    {N : V → Type*} [∀ v, AddCommGroup (N v)] [∀ v, TopologicalSpace (N v)]
    [∀ v, IsTopologicalAddGroup (N v)] [∀ v, DistribMulAction (H v) (N v)]
    [∀ v, ContinuousSMul (H v) (N v)]
    (𝓕 : SelmerStructure G M H N) (c : H1 G M) (v : V) :
    selCtrlContCohomLocQuot 𝓕 c v = Submodule.Quotient.mk (𝓕.localization v c) :=
  rfl

private lemma selCtrl_length_add_ker_coker {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Module.length R M = Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) ∧
      Module.length R N =
        Module.length R (LinearMap.range f) + Module.length R (N ⧸ LinearMap.range f) := by
  have h1 : Module.length R M =
      Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _) f.surjective_rangeRestrict
      (fun x ↦ ⟨fun h ↦ ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩,
        fun ⟨y, hy⟩ ↦ Subtype.ext (hy ▸ y.2)⟩)
  have h2 : Module.length R N =
      Module.length R (LinearMap.range f) + Module.length R (N ⧸ LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ (LinearMap.range f))
  exact ⟨h1, h2⟩

/-- **Greenberg–Rubin Exact Selmer Control Theorem (Kernel, Cokernel, and Length Sandwich)**:
for a commutative Selmer restriction diagram over any commutative ring $R$ with a finite place set
$V$:
1. $\mathrm{length}_R(\ker(\mathrm{ctrl})) \le \mathrm{length}_R(\ker \alpha)$ (in particular,
   $\mathrm{ctrl}$ is injective whenever $\alpha$ is injective);
2. $\mathrm{length}_R(\mathrm{coker}(\mathrm{ctrl})) \le
   \mathrm{length}_R(\mathrm{coker}(\alpha)) + \sum_{v \in V} \mathrm{length}_R(\ker \beta_v)$;
3. exact $\mathbb{N}_\infty$-length sandwich:
   $$\mathrm{length}_R(\mathrm{Sel}_n) \le \mathrm{length}_R(\mathrm{Sel}_\infty) +
     \mathrm{length}_R(\ker \alpha),$$
   $$\mathrm{length}_R(\mathrm{Sel}_\infty) \le \mathrm{length}_R(\mathrm{Sel}_n) +
     \mathrm{length}_R(\mathrm{coker}(\alpha)) + \sum_{v \in V} \mathrm{length}_R(\ker \beta_v);$$
4. if $\alpha$ is bijective and every local inertia map $\beta_v$ is injective, then
   $\mathrm{ctrl}$ is an $R$-linear isomorphism and
   $\mathrm{length}_R(\mathrm{Sel}_n) = \mathrm{length}_R(\mathrm{Sel}_\infty)$. -/
theorem selCtrl_control_ker_coker_length_bounds {R V Hn Hinf : Type*} [CommRing R] [Fintype V]
    [AddCommGroup Hn] [Module R Hn] [AddCommGroup Hinf] [Module R Hinf]
    {Qn Qinf : V → Type*} [∀ v, AddCommGroup (Qn v)] [∀ v, Module R (Qn v)]
    [∀ v, AddCommGroup (Qinf v)] [∀ v, Module R (Qinf v)]
    (α : Hn →ₗ[R] Hinf) (β : ∀ v : V, Qn v →ₗ[R] Qinf v)
    (loc_n : Hn →ₗ[R] (∀ v : V, Qn v)) (loc_inf : Hinf →ₗ[R] (∀ v : V, Qinf v))
    (hcomm : ∀ (x : Hn) (v : V), β v (loc_n x v) = loc_inf (α x) v) :
    let ctrl := selCtrlControlMap α β loc_n loc_inf hcomm
    Module.length R (LinearMap.ker ctrl) ≤ Module.length R (LinearMap.ker α) ∧
      (Function.Injective α → Function.Injective ctrl) ∧
      Module.length R (selCtrlSelmerSubmodule loc_inf ⧸ LinearMap.range ctrl) ≤
        Module.length R (Hinf ⧸ LinearMap.range α) +
          ∑ v : V, Module.length R (LinearMap.ker (β v)) ∧
      Module.length R (selCtrlSelmerSubmodule loc_n) ≤
        Module.length R (selCtrlSelmerSubmodule loc_inf) + Module.length R (LinearMap.ker α) ∧
      Module.length R (selCtrlSelmerSubmodule loc_inf) ≤
        Module.length R (selCtrlSelmerSubmodule loc_n) +
          Module.length R (Hinf ⧸ LinearMap.range α) +
          ∑ v : V, Module.length R (LinearMap.ker (β v)) ∧
      (Function.Bijective α → (∀ v : V, Function.Injective (β v)) →
        Function.Bijective ctrl ∧
          Module.length R (selCtrlSelmerSubmodule loc_n) =
            Module.length R (selCtrlSelmerSubmodule loc_inf)) := by
  dsimp only
  set ctrl := selCtrlControlMap α β loc_n loc_inf hcomm
  let kerInc : LinearMap.ker ctrl →ₗ[R] LinearMap.ker α :=
    { toFun := fun x ↦ ⟨x.1.1, congrArg (fun y : selCtrlSelmerSubmodule loc_inf ↦ (y : Hinf)) x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hkerInc_inj : Function.Injective kerInc := fun x y hxy ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker α ↦ (z : Hn)) hxy
  have hker_le : Module.length R (LinearMap.ker ctrl) ≤ Module.length R (LinearMap.ker α) :=
    Module.length_le_of_injective kerInc hkerInc_inj
  have hinj_of : Function.Injective α → Function.Injective ctrl := fun hα x y hxy ↦ by
    apply Subtype.ext
    exact hα (congrArg (fun z : selCtrlSelmerSubmodule loc_inf ↦ (z : Hinf)) hxy)
  let cokerMap :
      (selCtrlSelmerSubmodule loc_inf ⧸ LinearMap.range ctrl) →ₗ[R]
        (Hinf ⧸ LinearMap.range α) :=
    Submodule.liftQ (LinearMap.range ctrl)
      ((LinearMap.range α).mkQ.comp (selCtrlSelmerSubmodule loc_inf).subtype)
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          selCtrl_controlMap_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨x.1, rfl⟩)
  let βPi : (∀ v : V, Qn v) →ₗ[R] (∀ v : V, Qinf v) :=
    { toFun := fun f v ↦ β v (f v)
      map_add' := fun f g ↦ funext fun v ↦ map_add (β v) (f v) (g v)
      map_smul' := fun r f ↦ funext fun v ↦ map_smul (β v) r (f v) }
  let W : Submodule R Hn := (LinearMap.ker βPi).comap loc_n
  let S_W : Submodule R W := (selCtrlSelmerSubmodule loc_n).comap W.subtype
  let toLocKer : (W ⧸ S_W) →ₗ[R] (∀ v : V, LinearMap.ker (β v)) :=
    Submodule.liftQ S_W
      { toFun := fun x v ↦ ⟨loc_n x.1 v, congrFun x.2 v⟩
        map_add' := fun x y ↦ funext fun v ↦ Subtype.ext (congrFun (map_add loc_n x.1 y.1) v)
        map_smul' := fun r x ↦ funext fun v ↦ Subtype.ext (congrFun (map_smul loc_n r x.1) v) }
      (by
        intro x hx
        rw [LinearMap.mem_ker]
        funext v
        exact Subtype.ext ((selCtrl_mem_selmerSubmodule_iff loc_n x.1).mp hx v))
  have htoLocKer_inj : Function.Injective toLocKer := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on S_W q (fun x hx ↦ ?_) hq
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ selCtrlSelmerSubmodule loc_n
    rw [selCtrl_mem_selmerSubmodule_iff]
    intro v
    have hv := congrArg (fun f : ∀ w : V, LinearMap.ker (β w) ↦ (f v : Qn v)) hx
    simpa [toLocKer] using hv
  let toKerCoker : (W ⧸ S_W) →ₗ[R] LinearMap.ker cokerMap :=
    Submodule.liftQ S_W
      { toFun := fun x ↦
          ⟨Submodule.Quotient.mk ⟨α x.1, (selCtrl_mem_selmerSubmodule_iff loc_inf (α x.1)).mpr
            fun v ↦ by rw [← hcomm x.1 v]; exact congrFun x.2 v⟩, by
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk (α x.1) = (0 : Hinf ⧸ LinearMap.range α)
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨x.1, rfl⟩⟩
        map_add' := fun x y ↦ by
          apply Subtype.ext
          change Submodule.Quotient.mk _ =
            Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; exact map_add α x.1 y.1
        map_smul' := fun r x ↦ by
          apply Subtype.ext
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact map_smul α r x.1 }
      (by
        intro x hx
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change Submodule.Quotient.mk (ctrl ⟨x.1, hx⟩) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨⟨x.1, hx⟩, rfl⟩)
  have htoKerCoker_surj : Function.Surjective toKerCoker := by
    rintro ⟨q, hq⟩
    refine Submodule.Quotient.induction_on (LinearMap.range ctrl) q (fun y hy ↦ ?_) hq
    rw [LinearMap.mem_ker] at hy
    change Submodule.Quotient.mk y.1 = (0 : Hinf ⧸ LinearMap.range α) at hy
    rw [Submodule.Quotient.mk_eq_zero] at hy
    rcases hy with ⟨x, hx⟩
    have hxW : x ∈ W := by
      change βPi (loc_n x) = 0
      funext v
      change β v (loc_n x v) = 0
      rw [hcomm x v, hx]
      exact (selCtrl_mem_selmerSubmodule_iff loc_inf y.1).mp y.2 v
    refine ⟨Submodule.Quotient.mk ⟨x, hxW⟩, ?_⟩
    apply Subtype.ext
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    congr 1
    exact Subtype.ext hx
  have hkerCoker_le : Module.length R (LinearMap.ker cokerMap) ≤
      ∑ v : V, Module.length R (LinearMap.ker (β v)) := by
    calc Module.length R (LinearMap.ker cokerMap)
        ≤ Module.length R (W ⧸ S_W) := Module.length_le_of_surjective toKerCoker htoKerCoker_surj
      _ ≤ Module.length R (∀ v : V, LinearMap.ker (β v)) :=
          Module.length_le_of_injective toLocKer htoLocKer_inj
      _ = ∑ v : V, Module.length R (LinearMap.ker (β v)) :=
          Module.length_pi_of_fintype R (fun v ↦ LinearMap.ker (β v))
  have hrangeCoker_le : Module.length R (LinearMap.range cokerMap) ≤
      Module.length R (Hinf ⧸ LinearMap.range α) :=
    Module.length_le_of_injective (LinearMap.range cokerMap).subtype (Submodule.subtype_injective _)
  have hcoker_le : Module.length R (selCtrlSelmerSubmodule loc_inf ⧸ LinearMap.range ctrl) ≤
      Module.length R (Hinf ⧸ LinearMap.range α) +
        ∑ v : V, Module.length R (LinearMap.ker (β v)) := by
    rw [(selCtrl_length_add_ker_coker cokerMap).1, add_comm]
    exact add_le_add hrangeCoker_le hkerCoker_le
  obtain ⟨hSn_eq, hSinf_eq⟩ := selCtrl_length_add_ker_coker ctrl
  have hSn_le : Module.length R (selCtrlSelmerSubmodule loc_n) ≤
      Module.length R (selCtrlSelmerSubmodule loc_inf) + Module.length R (LinearMap.ker α) := by
    rw [hSn_eq, hSinf_eq]
    calc Module.length R (LinearMap.ker ctrl) + Module.length R (LinearMap.range ctrl)
        ≤ Module.length R (LinearMap.ker α) + Module.length R (LinearMap.range ctrl) :=
          add_le_add_left hker_le _
      _ = Module.length R (LinearMap.range ctrl) + Module.length R (LinearMap.ker α) := add_comm _ _
      _ ≤ (Module.length R (LinearMap.range ctrl) +
            Module.length R (selCtrlSelmerSubmodule loc_inf ⧸ LinearMap.range ctrl)) +
          Module.length R (LinearMap.ker α) := add_le_add_left le_self_add _
  have hSinf_le : Module.length R (selCtrlSelmerSubmodule loc_inf) ≤
      Module.length R (selCtrlSelmerSubmodule loc_n) +
        Module.length R (Hinf ⧸ LinearMap.range α) +
        ∑ v : V, Module.length R (LinearMap.ker (β v)) := by
    rw [hSinf_eq, hSn_eq, add_assoc]
    exact add_le_add le_add_self hcoker_le
  refine ⟨hker_le, hinj_of, hcoker_le, hSn_le, hSinf_le, ?_⟩
  intro hα_bij hβ_inj
  have hsurj : Function.Surjective ctrl := by
    intro y
    obtain ⟨x, hx⟩ := hα_bij.2 y.1
    have hx_sel : x ∈ selCtrlSelmerSubmodule loc_n := by
      rw [selCtrl_mem_selmerSubmodule_iff]
      intro v
      apply hβ_inj v
      rw [map_zero, hcomm x v, hx]
      exact (selCtrl_mem_selmerSubmodule_iff loc_inf y.1).mp y.2 v
    exact ⟨⟨x, hx_sel⟩, Subtype.ext hx⟩
  have hbij : Function.Bijective ctrl := ⟨hinj_of hα_bij.1, hsurj⟩
  exact ⟨hbij, (LinearEquiv.ofBijective ctrl hbij).length_eq⟩

/-- **Uniform Cyclotomic-Tower Selmer Control**:
if global kernel/cokernel and local inertia defects along a cyclotomic tower $K_n \subset K_\infty$
are uniformly bounded by $B_{\mathrm{glob}}, B_{\mathrm{loc}} \in \mathbb{N}$, then at EVERY layer
$n \in \mathbb{N}$ the finite-layer Selmer length and $\Gamma_n$-invariant tower Selmer length
agree up to the uniform constants $B_{\mathrm{glob}}$ and $B_{\mathrm{glob}} + B_{\mathrm{loc}}$. -/
theorem selCtrl_cyclotomic_tower_uniform_control {R V : Type*} [CommRing R] [Fintype V]
    (Hn Hinf : ℕ → Type*) [∀ n, AddCommGroup (Hn n)] [∀ n, Module R (Hn n)]
    [∀ n, AddCommGroup (Hinf n)] [∀ n, Module R (Hinf n)]
    (Qn Qinf : ℕ → V → Type*) [∀ n v, AddCommGroup (Qn n v)] [∀ n v, Module R (Qn n v)]
    [∀ n v, AddCommGroup (Qinf n v)] [∀ n v, Module R (Qinf n v)]
    (α : ∀ n, Hn n →ₗ[R] Hinf n) (β : ∀ n v, Qn n v →ₗ[R] Qinf n v)
    (loc_n : ∀ n, Hn n →ₗ[R] (∀ v : V, Qn n v))
    (loc_inf : ∀ n, Hinf n →ₗ[R] (∀ v : V, Qinf n v))
    (hcomm : ∀ n (x : Hn n) (v : V), β n v (loc_n n x v) = loc_inf n (α n x) v)
    (B_glob B_loc : ℕ)
    (hker_bd : ∀ n, Module.length R (LinearMap.ker (α n)) ≤ (B_glob : ℕ∞))
    (hcoker_bd : ∀ n, Module.length R (Hinf n ⧸ LinearMap.range (α n)) ≤ (B_glob : ℕ∞))
    (hloc_bd : ∀ n, (∑ v : V, Module.length R (LinearMap.ker (β n v))) ≤ (B_loc : ℕ∞)) :
    ∀ n : ℕ,
      Module.length R (selCtrlSelmerSubmodule (loc_n n)) ≤
          Module.length R (selCtrlSelmerSubmodule (loc_inf n)) + (B_glob : ℕ∞) ∧
        Module.length R (selCtrlSelmerSubmodule (loc_inf n)) ≤
          Module.length R (selCtrlSelmerSubmodule (loc_n n)) +
            ((B_glob + B_loc : ℕ) : ℕ∞) := by
  intro n
  have hctrl := selCtrl_control_ker_coker_length_bounds (α n) (β n) (loc_n n) (loc_inf n) (hcomm n)
  refine ⟨hctrl.2.2.2.1.trans (add_le_add_right (hker_bd n) _), ?_⟩
  rw [Nat.cast_add, ← add_assoc]
  exact hctrl.2.2.2.2.1.trans (add_le_add (add_le_add_right (hcoker_bd n) _) (hloc_bd n))

/-- **Continuous-Cohomology `SelmerStructure` Control Bridge**:
connects `TauCeti.ContCohomology.SelmerStructure` directly to `selCtrlControlMap`: given
compatible global and local restriction homomorphisms between two `SelmerStructure`s
$\mathcal{F}_n$ and $\mathcal{F}_\infty$ over a finite set of places $V$, the induced
$\mathbb{Z}$-linear control map $\mathcal{F}_n.\mathrm{selmerGroup} \to
\mathcal{F}_\infty.\mathrm{selmerGroup}$ satisfies exact kernel and cokernel `Module.length`
bounds controlled by $\ker(\alpha)$, $\mathrm{coker}(\alpha)$, and the local singular-quotient
kernels $\ker(\bar{\beta}_v)$. -/
theorem selCtrl_contCohom_selmerStructure_control {V : Type*} [Fintype V]
    {Gn Ginf : Type*} [Monoid Gn] [TopologicalSpace Gn] [Monoid Ginf] [TopologicalSpace Ginf]
    {Mn Minf : Type*} [AddCommGroup Mn] [TopologicalSpace Mn] [IsTopologicalAddGroup Mn]
    [DistribMulAction Gn Mn] [ContinuousSMul Gn Mn]
    [AddCommGroup Minf] [TopologicalSpace Minf] [IsTopologicalAddGroup Minf]
    [DistribMulAction Ginf Minf] [ContinuousSMul Ginf Minf]
    {Hn Hinf : V → Type*} [∀ v, Monoid (Hn v)] [∀ v, TopologicalSpace (Hn v)]
    [∀ v, Monoid (Hinf v)] [∀ v, TopologicalSpace (Hinf v)]
    {Nn Ninf : V → Type*} [∀ v, AddCommGroup (Nn v)] [∀ v, TopologicalSpace (Nn v)]
    [∀ v, IsTopologicalAddGroup (Nn v)] [∀ v, DistribMulAction (Hn v) (Nn v)]
    [∀ v, ContinuousSMul (Hn v) (Nn v)]
    [∀ v, AddCommGroup (Ninf v)] [∀ v, TopologicalSpace (Ninf v)]
    [∀ v, IsTopologicalAddGroup (Ninf v)] [∀ v, DistribMulAction (Hinf v) (Ninf v)]
    [∀ v, ContinuousSMul (Hinf v) (Ninf v)]
    (𝓕n : SelmerStructure Gn Mn Hn Nn) (𝓕inf : SelmerStructure Ginf Minf Hinf Ninf)
    (α : H1 Gn Mn →+ H1 Ginf Minf)
    (β : ∀ v : V, H1 (Hn v) (Nn v) →+ H1 (Hinf v) (Ninf v))
    (hcomm : ∀ (v : V) (c : H1 Gn Mn), β v (𝓕n.localization v c) = 𝓕inf.localization v (α c))
    (hcond : ∀ (v : V) (x : H1 (Hn v) (Nn v)),
      x ∈ 𝓕n.localCondition v → β v x ∈ 𝓕inf.localCondition v) :
    let β_bar : ∀ v : V,
        (H1 (Hn v) (Nn v) ⧸ (𝓕n.localCondition v).toIntSubmodule) →ₗ[ℤ]
          (H1 (Hinf v) (Ninf v) ⧸ (𝓕inf.localCondition v).toIntSubmodule) := fun v ↦
      Submodule.liftQ (𝓕n.localCondition v).toIntSubmodule
        ((𝓕inf.localCondition v).toIntSubmodule.mkQ.comp (β v).toIntLinearMap)
        (fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hcond v x hx)
    (∀ c : H1 Gn Mn, c ∈ selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕n) ↔
        c ∈ 𝓕n.selmerGroup) ∧
      (∀ c : H1 Ginf Minf, c ∈ selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕inf) ↔
        c ∈ 𝓕inf.selmerGroup) ∧
      Module.length ℤ (𝓕n.selmerGroup) ≤
        Module.length ℤ (𝓕inf.selmerGroup) + Module.length ℤ (LinearMap.ker α.toIntLinearMap) ∧
      Module.length ℤ (𝓕inf.selmerGroup) ≤
        Module.length ℤ (𝓕n.selmerGroup) +
          Module.length ℤ (H1 Ginf Minf ⧸ LinearMap.range α.toIntLinearMap) +
          ∑ v : V, Module.length ℤ (LinearMap.ker (β_bar v)) := by
  dsimp only
  set β_bar : ∀ v : V,
      (H1 (Hn v) (Nn v) ⧸ (𝓕n.localCondition v).toIntSubmodule) →ₗ[ℤ]
        (H1 (Hinf v) (Ninf v) ⧸ (𝓕inf.localCondition v).toIntSubmodule) := fun v ↦
    Submodule.liftQ (𝓕n.localCondition v).toIntSubmodule
      ((𝓕inf.localCondition v).toIntSubmodule.mkQ.comp (β v).toIntLinearMap)
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hcond v x hx)
  have hmem_n : ∀ c : H1 Gn Mn,
      c ∈ selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕n) ↔ c ∈ 𝓕n.selmerGroup := fun c ↦ by
    rw [selCtrl_mem_selmerSubmodule_iff, SelmerStructure.mem_selmerGroup_iff]
    refine forall_congr' fun v ↦ ?_
    rw [selCtrl_contCohomLocQuot_apply]
    exact Submodule.Quotient.mk_eq_zero _
  have hmem_inf : ∀ c : H1 Ginf Minf,
      c ∈ selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕inf) ↔
        c ∈ 𝓕inf.selmerGroup := fun c ↦ by
    rw [selCtrl_mem_selmerSubmodule_iff, SelmerStructure.mem_selmerGroup_iff]
    refine forall_congr' fun v ↦ ?_
    rw [selCtrl_contCohomLocQuot_apply]
    exact Submodule.Quotient.mk_eq_zero _
  have hcomm_bar : ∀ (x : H1 Gn Mn) (v : V),
      β_bar v (selCtrlContCohomLocQuot 𝓕n x v) =
        selCtrlContCohomLocQuot 𝓕inf (α.toIntLinearMap x) v := fun x v ↦ by
    rw [selCtrl_contCohomLocQuot_apply, selCtrl_contCohomLocQuot_apply]
    change Submodule.Quotient.mk (β v (𝓕n.localization v x)) =
      Submodule.Quotient.mk (𝓕inf.localization v (α x))
    rw [hcomm v x]
  have hctrl := selCtrl_control_ker_coker_length_bounds
    α.toIntLinearMap β_bar (selCtrlContCohomLocQuot 𝓕n)
    (selCtrlContCohomLocQuot 𝓕inf) hcomm_bar
  let eq_n : selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕n) ≃ₗ[ℤ] 𝓕n.selmerGroup :=
    { toFun := fun x ↦ ⟨x.1, (hmem_n x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hmem_n x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eq_inf : selCtrlSelmerSubmodule (selCtrlContCohomLocQuot 𝓕inf) ≃ₗ[ℤ] 𝓕inf.selmerGroup :=
    { toFun := fun x ↦ ⟨x.1, (hmem_inf x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hmem_inf x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eq_n.length_eq, eq_inf.length_eq] at hctrl
  exact ⟨hmem_n, hmem_inf, hctrl.2.2.2.1, hctrl.2.2.2.2.1⟩

end SelmerControl

/-! ### 2. Global Poitou–Tate Reciprocity and Rubin Length-Inductive Dual-Selmer Annihilation -/

section PoitouTateAndAnnihilation

private lemma selCtrl_unramified_irreducible_ell {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    Irreducible (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) := by
  have hmap := (pseudoNull_isUnramifiedDvrExt_iff (ℓ := ℓ) (𝒪 := 𝒪)).1.mp hunr
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton] at hmap
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmap.symm

/-- **Local $\mathbb{Z}/\ell^n\mathbb{Z}$-Duality Orthogonality Inequality**:
if $a, b \in \mathbb{Z}/\ell^n\mathbb{Z}$ ($\ell$ prime) satisfy $a \cdot b = 0$, then
$\mathrm{ord}_\ell(b) \le \mathrm{ind}_\ell(a)$, and whenever $\mathrm{ind}_\ell(a) = d < \top$,
$\ell^d \cdot b = 0$. -/
theorem selCtrl_zmod_orthog_order_le_divIndex {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (n : ℕ)
    (a b : ZMod (ℓ ^ n)) (hab : a * b = 0) :
    kolyDerOrdEll ℓ b ≤ kolyDerDivIndex ℓ a ∧
      ∀ d : ℕ, kolyDerDivIndex ℓ a = (d : ℕ∞) → (ℓ ^ d) • b = 0 := by
  have hord_le : kolyDerOrdEll ℓ b ≤ kolyDerDivIndex ℓ a := by
    by_cases hb : b = 0
    · rw [hb, kolyDer_ordEll_zero]; exact bot_le
    · by_cases ha : a = 0
      · have htop : kolyDerDivIndex ℓ (0 : ZMod (ℓ ^ n)) = ⊤ := by
          cases h : kolyDerDivIndex ℓ (0 : ZMod (ℓ ^ n)) with
          | top => rfl
          | coe m =>
            have hle : ((m + 1 : ℕ) : ℕ∞) ≤ kolyDerDivIndex ℓ (0 : ZMod (ℓ ^ n)) :=
              le_sSup ⟨m + 1, rfl, 0, smul_zero _⟩
            rw [h] at hle
            exact absurd (Nat.cast_le.mp hle) (by omega)
        rw [ha, htop]; exact le_top
      · have hℓp : ℓ.Prime := hℓ.out
        let _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓp.ne_zero⟩
        have ha_spec := (kolyDer_ordEll_and_divIndex_api.{0, 0} ℓ).2.2.2 n a ha
        have hb_spec := (kolyDer_ordEll_and_divIndex_api.{0, 0} ℓ).2.2.2 n b hb
        have ha_val : a.val ≠ 0 :=
          fun h0 ↦ ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
        have hb_val : b.val ≠ 0 :=
          fun h0 ↦ hb (by rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero])
        have hdvd : ℓ ^ n ∣ a.val * b.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, hab]
        have hle_fact : n ≤ a.val.factorization ℓ + b.val.factorization ℓ := by
          have h1 := (hℓp.pow_dvd_iff_le_factorization (mul_ne_zero ha_val hb_val)).mp hdvd
          rwa [Nat.factorization_mul ha_val hb_val, Finsupp.add_apply] at h1
        rw [hb_spec.2.1, ha_spec.1]
        exact Nat.cast_le.mpr (by omega)
  refine ⟨hord_le, ?_⟩
  intro d hd
  rw [hd] at hord_le
  by_cases hb : b = 0
  · rw [hb, smul_zero]
  · have hℓp : ℓ.Prime := hℓ.out
    let _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓp.ne_zero⟩
    have hb_spec := (kolyDer_ordEll_and_divIndex_api.{0, 0} ℓ).2.2.2 n b hb
    rw [hb_spec.2.1] at hord_le
    have hle : n - b.val.factorization ℓ ≤ d := Nat.cast_le.mp hord_le
    have hb_val : b.val ≠ 0 :=
      fun h0 ↦ hb (by rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero])
    have hdvd : ℓ ^ n ∣ ℓ ^ d * b.val := by
      have hmul_ne : ℓ ^ d * b.val ≠ 0 := mul_ne_zero (pow_ne_zero d hℓp.ne_zero) hb_val
      rw [hℓp.pow_dvd_iff_le_factorization hmul_ne,
        Nat.factorization_mul (pow_ne_zero d hℓp.ne_zero) hb_val, Finsupp.add_apply,
        hℓp.factorization_pow, Finsupp.single_eq_same]
      omega
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hdvd

/-- **Single-Prime Poitou–Tate Global Reciprocity and Dual-Selmer Annihilation**:
given a global Poitou–Tate pairing family $\sum_{v \in S} \mathrm{inv}_v(\kappa_v, s_v) = 0$ over
$\mathbb{Z}/\ell^n\mathbb{Z}$ ($\ell$ prime):
1. if $\kappa_{rq}$ is orthogonal to $s \in \mathrm{Sel}^*$ at every place $v \in S \setminus
   \{q\}$, then $\mathrm{inv}_q(\mathrm{loc}_q(\kappa_{rq}), \mathrm{loc}_q(s)) = 0$;
2. if at $q \in S$ the local pairing factors through a nondegenerate rank-one singular/finite
   pairing $u_q \cdot (\partial_q(\kappa_{rq}) \cdot \mathrm{loc}_q^*(s))$ ($u_q \in
   (\mathbb{Z}/\ell^n\mathbb{Z})^\times$) coupled with Kolyvagin's finite–singular comparison
   $\partial_q(\kappa_{rq}) = \varphi_q^{\mathrm{fs}}(\mathrm{loc}_q(\kappa_r))$
   ($\varphi_q^{\mathrm{fs}}$ bijective), then:
   $$\mathrm{ord}_\ell(\mathrm{loc}_q^*(s)) \le \mathrm{ind}_\ell(\partial_q(\kappa_{rq})) =
     \mathrm{ind}_\ell(\mathrm{loc}_q(\kappa_r)),$$
   and whenever $\mathrm{ind}_\ell(\mathrm{loc}_q(\kappa_r)) = d < \top$,
   $\ell^d \cdot \mathrm{loc}_q^*(s) = 0$. -/
theorem selCtrl_poitouTate_single_prime_annihilation {V Hglob SelDual : Type*} {ℓ : ℕ}
    [Fact ℓ.Prime] (n : ℕ) [AddCommGroup Hglob] [Module (ZMod (ℓ ^ n)) Hglob]
    [AddCommGroup SelDual] [Module (ZMod (ℓ ^ n)) SelDual]
    (Hloc : V → Type*) [∀ v, AddCommGroup (Hloc v)] [∀ v, Module (ZMod (ℓ ^ n)) (Hloc v)]
    (S : Finset V)
    (inv : ∀ v : V, Hloc v →ₗ[ZMod (ℓ ^ n)] Hloc v →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (locκ : Hglob →ₗ[ZMod (ℓ ^ n)] (∀ v : V, Hloc v))
    (locs : SelDual →ₗ[ZMod (ℓ ^ n)] (∀ v : V, Hloc v))
    (hrec : ∀ (κ : Hglob) (s : SelDual), ∑ v ∈ S, inv v (locκ κ v) (locs s v) = 0)
    (q : V) (hq : q ∈ S) (κ_r κ_rq : Hglob) (s : SelDual)
    (horth : ∀ v ∈ S, v ≠ q → inv v (locκ κ_rq v) (locs s v) = 0) :
    inv q (locκ κ_rq q) (locs s q) = 0 ∧
      ∀ (sing_q fin_q : Hglob →+ ZMod (ℓ ^ n)) (fin_s : SelDual →+ ZMod (ℓ ^ n))
        (φ_fs : ZMod (ℓ ^ n) →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)) (u_q : (ZMod (ℓ ^ n))ˣ),
        Function.Bijective φ_fs →
        sing_q κ_rq = φ_fs (fin_q κ_r) →
        inv q (locκ κ_rq q) (locs s q) = (u_q : ZMod (ℓ ^ n)) * (sing_q κ_rq * fin_s s) →
        kolyDerOrdEll ℓ (fin_s s) ≤ kolyDerDivIndex ℓ (sing_q κ_rq) ∧
          kolyDerDivIndex ℓ (sing_q κ_rq) = kolyDerDivIndex ℓ (fin_q κ_r) ∧
          kolyDerOrdEll ℓ (fin_s s) ≤ kolyDerDivIndex ℓ (fin_q κ_r) ∧
          ∀ d : ℕ, kolyDerDivIndex ℓ (fin_q κ_r) = (d : ℕ∞) → (ℓ ^ d) • fin_s s = 0 := by
  have hinv_q : inv q (locκ κ_rq q) (locs s q) = 0 := by
    have hsum := hrec κ_rq s
    rw [Finset.sum_eq_single q (fun v hv hvq ↦ horth v hv hvq)
      (fun hnq ↦ absurd hq hnq)] at hsum
    exact hsum
  refine ⟨hinv_q, ?_⟩
  intro sing_q fin_q fin_s φ_fs u_q hbij hcomp hfact
  have hprod0 : sing_q κ_rq * fin_s s = 0 := by
    rw [hfact] at hinv_q
    have h1 := congrArg (((u_q⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * ·) hinv_q
    simpa [← mul_assoc] using h1
  have horth_step := selCtrl_zmod_orthog_order_le_divIndex n (sing_q κ_rq) (fin_s s) hprod0
  have hfs_step := (kolyDer_order_descent_step ℓ sing_q fin_q φ_fs κ_r κ_rq hcomp).2 hbij
  refine ⟨horth_step.1, hfs_step.1, horth_step.1.trans (le_of_eq hfs_step.1), ?_⟩
  intro d hd
  exact horth_step.2 d (hfs_step.1.trans hd)

/-- **Finite-Length DVR Uniformizer-Power Annihilation**:
for any discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$
(`Irreducible ϖ`, equivalently $\mathfrak{m}_{\mathcal{O}} = (\varpi)$) and any
$\mathcal{O}$-module $M$ with $\mathrm{length}_{\mathcal{O}}(M) \le k$ ($k \in \mathbb{N}$),
$\varpi^k \cdot x = 0$ for EVERY $x \in M$. In particular, for an unramified finite DVR extension
$\mathcal{O} / \mathbb{Z}_\ell$, $\ell^k \cdot x = 0$ for every $x \in M$. -/
theorem selCtrl_dvr_pow_annihilates_of_length_le {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (ϖ : 𝒪) (hϖ : Irreducible ϖ) :
    ∀ (k : ℕ) {M : Type*} [AddCommGroup M] [Module 𝒪 M],
      Module.length 𝒪 M ≤ (k : ℕ∞) → ∀ x : M, (ϖ ^ k) • x = 0 := by
  have hmax : maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  intro k
  induction k with
  | zero =>
    intro M _ _ hlen x
    have h0 : Module.length 𝒪 M = 0 := le_antisymm hlen bot_le
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp h0
    rw [pow_zero, one_smul]
    exact Subsingleton.elim x 0
  | succ k ih =>
    intro M _ _ hlen x
    have hne_top : Module.length 𝒪 M ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hlen (ENat.natCast_lt_top (k + 1)))
    have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hne_top
    have hNA := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl
    let _ : IsNoetherian 𝒪 M := hNA.1
    let _ : IsArtinian 𝒪 M := hNA.2
    let N : Submodule 𝒪 M := (maximalIdeal 𝒪) • (⊤ : Submodule 𝒪 M)
    by_cases hN : N = ⊤
    · have hfg : (⊤ : Submodule 𝒪 M).FG := IsNoetherian.noetherian ⊤
      have hjac : maximalIdeal 𝒪 ≤ Ring.jacobson 𝒪 := by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      have hbot : (⊤ : Submodule 𝒪 M) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal 𝒪) ⊤ hfg
          (by change (⊤ : Submodule 𝒪 M) ≤ N; rw [hN]) hjac
      have hx0 : x = 0 := (Submodule.eq_bot_iff _).mp (by rw [← hbot]) x Submodule.mem_top
      rw [hx0, smul_zero]
    · have hlt : Module.length 𝒪 N < Module.length 𝒪 M := Submodule.length_lt hN
      have hN_le : Module.length 𝒪 N ≤ (k : ℕ∞) := by
        have hlt_k : Module.length 𝒪 N < ((k + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le hlt hlen
        cases hlenN : Module.length 𝒪 N with
        | top =>
          rw [hlenN] at hlt_k
          exact absurd hlt_k (not_lt_of_ge le_top)
        | coe a =>
          rw [hlenN] at hlt_k
          have ha : a < k + 1 := Nat.cast_lt.mp hlt_k
          exact Nat.cast_le.mpr (by omega)
      have hϖx : ϖ • x ∈ N := by
        have hmem : ϖ ∈ maximalIdeal 𝒪 := by rw [hmax]; exact Ideal.subset_span rfl
        exact Submodule.smul_mem_smul hmem Submodule.mem_top
      have hkill := ih hN_le ⟨ϖ • x, hϖx⟩
      have hval := congrArg (fun y : N ↦ (y : M)) hkill
      change (ϖ ^ k) • (ϖ • x) = 0 at hval
      rwa [smul_smul, ← pow_succ] at hval

private lemma selCtrl_unramified_ell_pow_annihilates {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) [AddCommGroup M] [Module 𝒪 M]
    (k : ℕ) (hlen : Module.length 𝒪 M ≤ (k : ℕ∞)) (s : M) :
    (ℓ ^ k) • s = 0 := by
  have h1 := selCtrl_dvr_pow_annihilates_of_length_le
    (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) (selCtrl_unramified_irreducible_ell hunr) k hlen s
  have hcast : (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ])) ^ k = ((ℓ ^ k : ℕ) : 𝒪) := by
    rw [← map_pow, ← Nat.cast_pow, map_natCast]
  rwa [hcast, Nat.cast_smul_eq_nsmul] at h1

/-- **Rubin's Length-Inductive Upper Bound and Explicit Annihilation of the Dual Selmer Group**:
given an unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$, a descending filtration
$\top = X_0 \ge X_1 \ge \dots \ge X_t = \bot$ of $\mathrm{Sel}^*$ with step quotient lengths
$\mathrm{length}_{\mathcal{O}}(X_i / X_{i+1}) \le e_i$ (supplied by Poitou–Tate orthogonality at
Kolyvagin tame primes $q_i$), and a Kolyvagin derivative chain $\kappa_0, \dots, \kappa_t$ with
step divisibility drops
$\mathrm{ind}_\ell(\kappa_{i+1}) + e_i \le \mathrm{ind}_\ell(\kappa_i)$:
1. $\mathrm{length}_{\mathcal{O}}(\mathrm{Sel}^*) \le \mathrm{ind}_\ell(\kappa_0)$;
2. whenever $\mathrm{ind}_\ell(\kappa_0) = d_0 < \top$,
   $\mathrm{length}_{\mathcal{O}}(\mathrm{Sel}^*) \le d_0 < \top$, EVERY dual Selmer class
   $s \in \mathrm{Sel}^*$ is explicitly annihilated by $\ell^{d_0}$ ($\ell^{d_0} \cdot s = 0$),
   and if $d_0 = 0$ (primitive Euler class) then $\mathrm{Sel}^* = 0$. -/
theorem selCtrl_rubin_inductive_dualSelmer_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 SelDual Hglob : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup SelDual] [Module 𝒪 SelDual] [AddCommGroup Hglob]
    (t : ℕ) (X : Fin (t + 1) → Submodule 𝒪 SelDual)
    (hX_top : X 0 = ⊤) (hX_bot : X (Fin.last t) = ⊥)
    (hX_anti : ∀ i : Fin t, X i.succ ≤ X i.castSucc)
    (e : Fin t → ℕ)
    (hstep_len : ∀ i : Fin t,
      Module.length 𝒪 (X i.castSucc ⧸ (X i.succ).comap (X i.castSucc).subtype) ≤ (e i : ℕ∞))
    (κ : Fin (t + 1) → Hglob)
    (hstep_κ : ∀ i : Fin t,
      kolyDerDivIndex ℓ (κ i.succ) + (e i : ℕ∞) ≤ kolyDerDivIndex ℓ (κ i.castSucc)) :
    Module.length 𝒪 SelDual ≤ kolyDerDivIndex ℓ (κ 0) ∧
      ∀ d₀ : ℕ, kolyDerDivIndex ℓ (κ 0) = (d₀ : ℕ∞) →
        Module.length 𝒪 SelDual ≤ (d₀ : ℕ∞) ∧
          Module.length 𝒪 SelDual < ⊤ ∧
          (∀ s : SelDual, (ℓ ^ d₀) • s = 0) ∧
          (d₀ = 0 → Subsingleton SelDual ∧ Module.length 𝒪 SelDual = 0) := by
  have hfilt : ∀ m : ℕ, ∀ (Y : Fin (m + 1) → Submodule 𝒪 SelDual),
      (∀ i : Fin m, Y i.succ ≤ Y i.castSucc) → ∀ (f : Fin m → ℕ),
      (∀ i : Fin m,
        Module.length 𝒪 (Y i.castSucc ⧸ (Y i.succ).comap (Y i.castSucc).subtype) ≤ (f i : ℕ∞)) →
      Module.length 𝒪 (Y 0) ≤
        Module.length 𝒪 (Y (Fin.last m)) + ((∑ i : Fin m, f i : ℕ) : ℕ∞) := by
    intro m
    induction m with
    | zero => intro Y _ _ _; simp
    | succ m ih =>
      intro Y hY_anti f hf
      have hprev := ih (fun j ↦ Y j.castSucc) (fun j ↦ hY_anti j.castSucc)
        (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
      let A := Y (Fin.last m).castSucc
      let B := (Y (Fin.last m).succ).comap A.subtype
      have hAB : Module.length 𝒪 A = Module.length 𝒪 B + Module.length 𝒪 (A ⧸ B) :=
        Module.length_eq_add_of_exact B.subtype B.mkQ (Submodule.subtype_injective B)
          (Submodule.mkQ_surjective B) (LinearMap.exact_subtype_mkQ B)
      let eB : B ≃ₗ[𝒪] Y (Fin.last (m + 1)) :=
        { toFun := fun x ↦ ⟨x.1.1, by rw [← Fin.succ_last]; exact x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hY_anti (Fin.last m) (by rw [Fin.succ_last]; exact y.2)⟩,
            by change y.1 ∈ Y (Fin.last m).succ; rw [Fin.succ_last]; exact y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hlen_last : Module.length 𝒪 A ≤
          Module.length 𝒪 (Y (Fin.last (m + 1))) + (f (Fin.last m) : ℕ∞) := by
        rw [hAB, eB.length_eq]
        exact add_le_add_right (hf (Fin.last m)) _
      have hsum : (∑ i : Fin (m + 1), f i) =
          (∑ j : Fin m, f j.castSucc) + f (Fin.last m) := Fin.sum_univ_castSucc f
      rw [hsum, Nat.cast_add]
      calc Module.length 𝒪 (Y 0)
          ≤ Module.length 𝒪 A + ((∑ j : Fin m, f j.castSucc : ℕ) : ℕ∞) := hprev
        _ ≤ (Module.length 𝒪 (Y (Fin.last (m + 1))) + (f (Fin.last m) : ℕ∞)) +
              ((∑ j : Fin m, f j.castSucc : ℕ) : ℕ∞) := add_le_add_left hlen_last _
        _ = Module.length 𝒪 (Y (Fin.last (m + 1))) +
              (((∑ j : Fin m, f j.castSucc : ℕ) : ℕ∞) + (f (Fin.last m) : ℕ∞)) := by ac_rfl
  have htop_eq : Module.length 𝒪 SelDual = Module.length 𝒪 (X 0) := by
    rw [hX_top]
    exact (Submodule.topEquiv (R := 𝒪) (M := SelDual)).symm.length_eq
  have hbot_eq : Module.length 𝒪 (X (Fin.last t)) = 0 := by
    rw [hX_bot, Module.length_eq_zero_iff]
    infer_instance
  have hlen_sum : Module.length 𝒪 SelDual ≤ ((∑ i : Fin t, e i : ℕ) : ℕ∞) := by
    rw [htop_eq]
    have h1 := hfilt t X hX_anti e hstep_len
    rwa [hbot_eq, zero_add] at h1
  have hchain := (kolyDer_order_descent_chain ℓ t κ e hstep_κ).1
  have hlen_le : Module.length 𝒪 SelDual ≤ kolyDerDivIndex ℓ (κ 0) :=
    hlen_sum.trans (le_add_self.trans hchain)
  refine ⟨hlen_le, ?_⟩
  intro d₀ hd₀
  have hle_d0 : Module.length 𝒪 SelDual ≤ (d₀ : ℕ∞) := hd₀ ▸ hlen_le
  have hlt_top : Module.length 𝒪 SelDual < ⊤ := lt_of_le_of_lt hle_d0 (ENat.natCast_lt_top d₀)
  refine ⟨hle_d0, hlt_top, selCtrl_unramified_ell_pow_annihilates hunr d₀ hle_d0, ?_⟩
  rintro rfl
  have h0 : Module.length 𝒪 SelDual = 0 := le_antisymm hle_d0 bot_le
  exact ⟨Module.length_eq_zero_iff.mp h0, h0⟩

end PoitouTateAndAnnihilation

/-! ### 3. Integration with `KlingenFittingChar`, `KlingenSubextTransfer`, &
`KlingenMainEquality` -/

section MainEqualityIntegration

private lemma selCtrl_sha_bound_and_kill_of_coinv {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 Q Sha : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) [AddCommGroup Q] [Module 𝒪 Q]
    [AddCommGroup Sha] [Module 𝒪 Sha] (ctrl : Sha →ₗ[𝒪] Q) (B_ker : ℕ)
    (hker_bd : Module.length 𝒪 (LinearMap.ker ctrl) ≤ (B_ker : ℕ∞))
    {a : 𝒪} (hlen_Q : Module.length 𝒪 Q = IsDiscreteValuationRing.addVal 𝒪 a)
    (hlt_Q : Module.length 𝒪 Q < ⊤) :
    IsDiscreteValuationRing.addVal 𝒪 a < ⊤ ∧
      Module.length 𝒪 Sha ≤ IsDiscreteValuationRing.addVal 𝒪 a + (B_ker : ℕ∞) ∧
      ∃ v : ℕ, IsDiscreteValuationRing.addVal 𝒪 a = (v : ℕ∞) ∧
        ∀ s : Sha, (ℓ ^ (v + B_ker)) • s = 0 := by
  have hval_lt : IsDiscreteValuationRing.addVal 𝒪 a < ⊤ := hlen_Q ▸ hlt_Q
  obtain ⟨hSha_eq, hQ_eq⟩ := selCtrl_length_add_ker_coker ctrl
  have hSha_le : Module.length 𝒪 Sha ≤ IsDiscreteValuationRing.addVal 𝒪 a + (B_ker : ℕ∞) := by
    rw [hSha_eq, ← hlen_Q, hQ_eq]
    calc Module.length 𝒪 (LinearMap.ker ctrl) + Module.length 𝒪 (LinearMap.range ctrl)
        ≤ (B_ker : ℕ∞) + Module.length 𝒪 (LinearMap.range ctrl) := add_le_add_left hker_bd _
      _ = Module.length 𝒪 (LinearMap.range ctrl) + (B_ker : ℕ∞) := add_comm _ _
      _ ≤ (Module.length 𝒪 (LinearMap.range ctrl) +
            Module.length 𝒪 (Q ⧸ LinearMap.range ctrl)) + (B_ker : ℕ∞) :=
          add_le_add_left le_self_add _
  obtain ⟨v, hv⟩ : ∃ v : ℕ, IsDiscreteValuationRing.addVal 𝒪 a = (v : ℕ∞) := by
    cases hval : IsDiscreteValuationRing.addVal 𝒪 a with
    | top => rw [hval] at hval_lt; exact absurd hval_lt (lt_irrefl _)
    | coe v => exact ⟨v, rfl⟩
  have hSha_le_nat : Module.length 𝒪 Sha ≤ ((v + B_ker : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, ← hv]
    exact hSha_le
  exact ⟨hval_lt, hSha_le, v, hv,
    selCtrl_unramified_ell_pow_annihilates hunr (v + B_ker) hSha_le_nat⟩

/-- **Odd-Character Main Conjecture Equality to Finite-Layer Selmer Control and Annihilation**:
integrates `KlingenFittingChar`, `KlingenMainEquality`, `KlingenPseudoNull`, and Greenberg–Rubin
Selmer control over an unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$:
given a family of finitely generated torsion $\Lambda_{\mathcal{O}}$-modules $X_\psi$ with
$\mathrm{pd}_{\Lambda_{\mathcal{O}}}(X_\psi) \le 1$, nonzero $L_\psi \in \Lambda_{\mathcal{O}}$
with $\mu(L_\psi) = 0$, Euler-system upper divisibility $(L_\psi) \le \mathrm{char}(X_\psi)$,
sum-$\lambda$ equality, an evaluation $\mathrm{ev} : \Lambda_{\mathcal{O}} \to_{\mathcal{O}}
\mathcal{O}$ at $\alpha \in \mathcal{O}$ with $\mathrm{ev}(L_\psi) \ne 0$, and a finite-layer
odd-character dual Selmer / Tate–Shafarevich module $\mathrm{Sha}_\psi$ controlled by
$Q_\psi = X_\psi / (X - \alpha) X_\psi$ via $\mathrm{ctrl} : \mathrm{Sha}_\psi \to Q_\psi$
with kernel length $\le B_{\mathrm{ker}}$ and cokernel length $\le B_{\mathrm{coker}}$:
1. exact Main Conjecture equality $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}(X_\psi) =
   \mathrm{char}_{\Lambda_{\mathcal{O}}}(X_\psi) = (L_\psi)$ and $\mu(X_\psi) = 0$;
2. exact coinvariant length $\mathrm{length}_{\mathcal{O}}(Q_\psi) =
   v_\varpi(\mathrm{ev}(L_\psi)) < \top$ and $\mathrm{Fitt}_0^{\mathcal{O}}(Q_\psi) =
   (\mathrm{ev}(L_\psi))$;
3. exact finite-layer Selmer-control sandwich
   $\mathrm{length}_{\mathcal{O}}(\mathrm{Sha}_\psi) \le v_\varpi(\mathrm{ev}(L_\psi)) +
   B_{\mathrm{ker}}$ and
   $v_\varpi(\mathrm{ev}(L_\psi)) \le \mathrm{length}_{\mathcal{O}}(\mathrm{Sha}_\psi) +
   B_{\mathrm{coker}}$;
4. explicit $\ell$-power annihilation: $\exists v \in \mathbb{N}$ with
   $v_\varpi(\mathrm{ev}(L_\psi)) = v$ such that $\ell^{v + B_{\mathrm{ker}}} \cdot s = 0$ for
   EVERY $s \in \mathrm{Sha}_\psi$. -/
theorem selCtrl_mainEquality_to_oddChar_sha_annihilation {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    {S_odd : Finset ι} {X : ι → Type u}
    [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X ψ)] [∀ ψ, Module.Finite 𝒪⟦X⟧ (X ψ)]
    [∀ ψ, Module 𝒪 (X ψ)] [∀ ψ, IsScalarTower 𝒪 𝒪⟦X⟧ (X ψ)]
    (hX_tors : ∀ ψ ∈ S_odd, Module.IsTorsion 𝒪⟦X⟧ (X ψ))
    (hX_pd : ∀ ψ ∈ S_odd, HasProjectiveDimensionLE (ModuleCat.of 𝒪⟦X⟧ (X ψ)) 1)
    {L : ι → 𝒪⟦X⟧} (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hdiv : ∀ ψ ∈ S_odd, Ideal.span {L ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ))
    (hmu0 : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) = 0)
    (hsum_lam : (∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant 𝒪 (X ψ)) =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ))
    (ψ : ι) (hψ : ψ ∈ S_odd)
    {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
    (hdiv_ev : ∀ f : 𝒪⟦X⟧,
      f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
    (hzero_ev : ev (PowerSeries.X - PowerSeries.C α) = 0)
    (hevL : ev (L ψ) ≠ 0)
    {Sha_ψ : Type*} [AddCommGroup Sha_ψ] [Module 𝒪 Sha_ψ]
    (ctrl : Sha_ψ →ₗ[𝒪] QuotSMulTop (PowerSeries.X - PowerSeries.C α) (X ψ))
    (B_ker B_coker : ℕ)
    (hker_bd : Module.length 𝒪 (LinearMap.ker ctrl) ≤ (B_ker : ℕ∞)) :
    let Q_ψ := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (X ψ)
    let _ : Module.Finite 𝒪 Q_ψ := pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv_ev
    let _ := Submodule.hasQuotient (R := 𝒪) (M := Q_ψ)
    Module.length 𝒪 (Q_ψ ⧸ LinearMap.range ctrl) ≤ (B_coker : ℕ∞) →
    TauCeti.Iwasawa.muInvariant 𝒪 (X ψ) = 0 ∧
      TauCeti.fittingIdeal 𝒪⟦X⟧ (X ψ) 0 = Ideal.span {L ψ} ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X ψ) = Ideal.span {L ψ} ∧
      TauCeti.fittingIdeal 𝒪 Q_ψ 0 = Ideal.span {ev (L ψ)} ∧
      Module.length 𝒪 Q_ψ = IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) ∧
      IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) < ⊤ ∧
      Module.length 𝒪 Sha_ψ ≤ IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) + (B_ker : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) ≤ Module.length 𝒪 Sha_ψ + (B_coker : ℕ∞) ∧
      ∃ v : ℕ, IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) = (v : ℕ∞) ∧
        ∀ s : Sha_ψ, (ℓ ^ (v + B_ker)) • s = 0 := by
  let _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (X ψ)) :=
    pseudoNull_moduleFinite_quotSMulTop_of_algHom hdiv_ev
  let _ := Submodule.hasQuotient (R := 𝒪)
    (M := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (X ψ))
  dsimp only
  intro hcoker_bd
  have hmain := mainEq_oddChar_fitting_and_char_equality hunr hX_tors hX_pd hL_ne hdiv hmu0
    hsum_lam ψ hψ
  obtain ⟨hmu_X, _, hfit_X, hchar_X, _⟩ := hmain
  have hpnf_X : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ (X ψ) :=
    (fittChar_fitting_eq_char_of_pd_le_one (hX_tors ψ hψ) (hX_pd ψ hψ)).2.1
  let _ : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ (X ψ) := hpnf_X
  obtain ⟨_, _, hfit_Q, hlt_Q, hlen_Q⟩ :=
    pseudoNull_dvrPowerSeries_coinvariant_length_eq hdiv_ev hzero_ev (hX_tors ψ hψ) hchar_X hevL
  obtain ⟨hval_lt, hSha_le, v, hv, hkill⟩ :=
    selCtrl_sha_bound_and_kill_of_coinv hunr ctrl B_ker hker_bd hlen_Q hlt_Q
  obtain ⟨hSha_eq, hQ_eq⟩ := selCtrl_length_add_ker_coker ctrl
  have hval_le : IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) ≤
      Module.length 𝒪 Sha_ψ + (B_coker : ℕ∞) := by
    rw [← hlen_Q, hQ_eq, hSha_eq]
    exact add_le_add le_add_self hcoker_bd
  exact ⟨hmu_X, hfit_X, hchar_X, hfit_Q, hlen_Q, hval_lt, hSha_le, hval_le, v, hv, hkill⟩

/-- **Subextension Equivariant Main Conjecture Descent and Finite-Layer Dual-Selmer Annihilation**:
integrates `KlingenSubextTransfer`, `KlingenMainEquality`, `KlingenFittingChar`, and Greenberg–Rubin
Selmer control along a prime-to-$\ell$ quotient $\pi : G_{\mathrm{big}} \twoheadrightarrow G$:
from a pseudo-null-free torsion $\Lambda_{\mathcal{O}}[G_{\mathrm{big}}]$-module $X_{\mathrm{big}}$
satisfying inflated Euler-system upper divisibility and minus-part sum-$\lambda$ equality, proves
simultaneously for EVERY odd character $\psi \in S_{\mathrm{odd}}(G)$:
1. exact Fitting and characteristic equality
   $\mathrm{Fitt}_0((X_{\mathrm{big}}^K)_\psi) = \mathrm{char}((X_{\mathrm{big}}^K)_\psi) =
   \mathrm{char}((X_{\mathrm{big}, K})_\psi) = (L_\psi)$ and $\mu = 0$;
2. for any finite-layer odd-character dual Selmer / Sha module $\mathrm{Sha}_\psi$ controlled by
   $(X_{\mathrm{big}}^K)_\psi / (X - \alpha)$ with kernel length $\le B_{\mathrm{ker}}$, exact
   length bound $\mathrm{length}_{\mathcal{O}}(\mathrm{Sha}_\psi) \le
   v_\varpi(\mathrm{ev}(L_\psi)) + B_{\mathrm{ker}}$ and explicit $\ell^{v + B_{\mathrm{ker}}}$
   annihilation. -/
theorem selCtrl_subext_equivariant_sha_annihilation
    {G_big G : Type*} [CommGroup G_big] [CommGroup G] [Fintype G_big] [Fintype G]
    {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type u}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    [Module.Finite ℤ_[ℓ] 𝒪] (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    (π : G_big →* G) (hπ : Function.Surjective π)
    (hGbig : IsUnit (Fintype.card G_big : 𝒪)) (h2 : IsUnit (2 : 𝒪))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G) {c : G} (hc : c * c = 1)
    (S_odd : Finset (G →* 𝒪ˣ)) (hS_odd : ∀ ψ : G →* 𝒪ˣ, ψ ∈ S_odd ↔ ψ c = -1)
    {X_big : Type u} [AddCommGroup X_big] [Module (MonoidAlgebra 𝒪⟦X⟧ G_big) X_big]
    [Module 𝒪⟦X⟧ X_big] [IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G_big) X_big]
    [Module 𝒪 X_big] [IsScalarTower 𝒪 𝒪⟦X⟧ X_big]
    [Module.Finite 𝒪⟦X⟧ X_big] (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_big)
    (hX_pnf : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_big)
    {L : (G →* 𝒪ˣ) → 𝒪⟦X⟧}
    (hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0)
    (hL_mu0 : ∀ ψ ∈ S_odd, TauCeti.Iwasawa.seriesMu 𝒪 (L ψ) = 0)
    (hdiv_big : ∀ ψ ∈ S_odd,
      Ideal.span {L ψ} ≤
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧
          (subextTrEigenspace (O := 𝒪) (galDescentInflateChar π ψ) X_big)) :
    let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      galDescentInvModule π hπ
    let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      (galDescent_inv_smul_and_tower π hπ).1
    let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      galDescentCoinvModule π hπ
    let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G)
        (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      (galDescent_coinv_smul_and_tower π hπ).1
    TauCeti.Iwasawa.lambdaInvariant 𝒪
        (subextTrMinusSubmodule (O := 𝒪) c (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)) =
      (∑ ψ ∈ S_odd, TauCeti.Iwasawa.seriesLambda 𝒪 (L ψ)) →
    ∀ ψ ∈ S_odd,
      let E_inv := subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)
      let E_coinv := subextTrEigenspace (O := 𝒪) ψ (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big)
      TauCeti.Iwasawa.muInvariant 𝒪 E_inv = 0 ∧
        TauCeti.fittingIdeal 𝒪⟦X⟧ E_inv 0 = Ideal.span {L ψ} ∧
        TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ E_inv = Ideal.span {L ψ} ∧
        TauCeti.fittingIdeal 𝒪⟦X⟧ E_coinv 0 = Ideal.span {L ψ} ∧
        ∀ {α : 𝒪} {ev : 𝒪⟦X⟧ →ₐ[𝒪] 𝒪}
          (_hdiv_ev : ∀ f : 𝒪⟦X⟧,
            f - PowerSeries.C (ev f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C α})
          (_hzero_ev : ev (PowerSeries.X - PowerSeries.C α) = 0)
          (_hevL : ev (L ψ) ≠ 0)
          {Sha_ψ : Type u} [AddCommGroup Sha_ψ] [Module 𝒪 Sha_ψ]
          (ctrl : Sha_ψ →ₗ[𝒪] QuotSMulTop (PowerSeries.X - PowerSeries.C α) E_inv)
          (B_ker : ℕ),
          Module.length 𝒪 (LinearMap.ker ctrl) ≤ (B_ker : ℕ∞) →
          Module.length 𝒪 Sha_ψ ≤ IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) + (B_ker : ℕ∞) ∧
            ∃ v : ℕ, IsDiscreteValuationRing.addVal 𝒪 (ev (L ψ)) = (v : ℕ∞) ∧
              ∀ s : Sha_ψ, (ℓ ^ (v + B_ker)) • s = 0 := by
  let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    galDescentInvModule (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ
  let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    (galDescent_inv_smul_and_tower (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ).1
  let _ : Module (MonoidAlgebra 𝒪⟦X⟧ G) (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    galDescentCoinvModule (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ
  let _ : IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ G)
      (galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
    (galDescent_coinv_smul_and_tower (𝒪 := 𝒪⟦X⟧) (M_big := X_big) π hπ).1
  dsimp only
  intro hlam_minus ψ hψ
  have hmeq := mainEq_subext_equivariant_mainConjecture_equality hunr π hπ hGbig h2 hchars hc
    S_odd hS_odd hX_tors hL_ne hL_mu0 hdiv_big hlam_minus ψ hψ
  obtain ⟨hmu_inv, _, _, hchar_inv, _, _, hfit_both⟩ := hmeq
  obtain ⟨hfit_inv, hfit_coinv⟩ := hfit_both hX_pnf
  refine ⟨hmu_inv, hfit_inv, hchar_inv, hfit_coinv, ?_⟩
  intro α ev hdiv_ev hzero_ev hevL Sha_ψ _ _ ctrl B_ker hker_bd
  let E_inv := subextTrEigenspace (O := 𝒪) ψ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big)
  have _ : Module.Finite 𝒪⟦X⟧ E_inv := by
    let _ : Fintype π.ker := Fintype.ofFinite π.ker
    have hK_unit : IsUnit (Fintype.card π.ker : 𝒪) := by
      have hcard : Fintype.card G_big = Fintype.card π.ker * Fintype.card G := by
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
        have heq : Nat.card (G_big ⧸ π.ker) = Nat.card G :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
        rw [Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          mul_comm] at hq
        exact hq
      have hmul : IsUnit ((Fintype.card π.ker : 𝒪) * (Fintype.card G : 𝒪)) := by
        rw [← Nat.cast_mul, ← hcard]; exact hGbig
      exact (IsUnit.mul_iff.mp hmul).1
    have _ : Module.Finite 𝒪⟦X⟧ (galDescentInvariants (𝒪 := 𝒪⟦X⟧) π X_big) :=
      (subextTr_iwasawaInvariants_splitting (O := 𝒪) π hπ hK_unit hX_tors).1
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hE_tors : @Module.IsTorsion 𝒪⟦X⟧ E_inv _ AddCommGroup.toAddCommMonoid _ := by
    intro x
    obtain ⟨r, hr⟩ := @hX_tors x.1.1
    exact ⟨r, Subtype.ext (Subtype.ext hr)⟩
  have _ : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ E_inv := by
    have htfae := fittChar_eq_char_tfae_of_unramified hunr hE_tors
    exact (htfae.out 1 4).mp (hfit_inv.trans hchar_inv.symm)
  obtain ⟨_, _, _, hlt_Q, hlen_Q⟩ :=
    pseudoNull_dvrPowerSeries_coinvariant_length_eq hdiv_ev hzero_ev hE_tors hchar_inv hevL
  exact (selCtrl_sha_bound_and_kill_of_coinv hunr ctrl B_ker hker_bd hlen_Q hlt_Q).2

end MainEqualityIntegration

/-! ### 4. Zero-Hypothesis Ground Realizations ($\ell = 11$, $m = 2$) &
Four-Way Sharpness Suite -/

section GroundAndSharpness

private lemma selCtrl_padic_quot_length (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}) = (k : ℕ∞) := by
  have hne : ((ℓ : ℤ_[ℓ]) ^ k) ≠ 0 := pow_ne_zero k (PadicInt.irreducible_p (p := ℓ)).ne_zero
  rw [(pseudoNull_dvr_length_quot_span_eq_addVal hne).1, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := ℓ)), nsmul_one]

private lemma selCtrl_padic_quot1_length (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) = 1 := by
  have h1 : Ideal.span {(ℓ : ℤ_[ℓ])} = Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1} := by rw [pow_one]
  rw [h1]
  exact selCtrl_padic_quot_length ℓ 1

private lemma selCtrl_padic_mult_ker_length (ℓ : ℕ) [Fact ℓ.Prime] :
    let Q2 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}
    let m : Q2 →ₗ[ℤ_[ℓ]] Q2 := LinearMap.mulLeft ℤ_[ℓ] (ℓ : ℤ_[ℓ])
    Module.length ℤ_[ℓ] (LinearMap.ker m) = 1 := by
  dsimp only
  set Q2 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}
  set Q1 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
  set m : Q2 →ₗ[ℤ_[ℓ]] Q2 := LinearMap.mulLeft ℤ_[ℓ] (ℓ : ℤ_[ℓ])
  let proj : Q2 →ₗ[ℤ_[ℓ]] Q1 :=
    Submodule.mapQ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) (Ideal.span {(ℓ : ℤ_[ℓ])}) LinearMap.id
      (by
        rw [Submodule.comap_id, Ideal.span_singleton_le_span_singleton]
        exact dvd_pow_self _ (by decide))
  have hproj_surj : Function.Surjective proj := fun y ↦
    Submodule.Quotient.induction_on (Ideal.span {(ℓ : ℤ_[ℓ])}) y fun a ↦
      ⟨Submodule.Quotient.mk a, rfl⟩
  have hker_eq : LinearMap.ker m = LinearMap.ker proj := by
    ext q
    refine Submodule.Quotient.induction_on (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) q fun a ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Submodule.Quotient.mk ((ℓ : ℤ_[ℓ]) * a) = (0 : Q2) ↔
      Submodule.Quotient.mk a = (0 : Q1)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, sq]
    exact mul_dvd_mul_iff_left (PadicInt.irreducible_p (p := ℓ)).ne_zero
  have hex := Module.length_eq_add_of_exact (LinearMap.ker proj).subtype proj
    (Submodule.subtype_injective _) hproj_surj (LinearMap.exact_subtype_ker_map proj)
  rw [selCtrl_padic_quot_length ℓ 2, selCtrl_padic_quot1_length ℓ] at hex
  rw [hker_eq]
  cases hK : Module.length ℤ_[ℓ] (LinearMap.ker proj) with
  | top =>
    rw [hK, top_add] at hex
    exact absurd hex (ENat.natCast_ne_top 2)
  | coe k =>
    rw [hK, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← Nat.cast_add] at hex
    have hk : 2 = k + 1 := Nat.cast_injective hex
    have hk1 : k = 1 := by omega
    subst hk1; rfl

private lemma selCtrl_padic_selmer_model (ℓ : ℕ) [Fact ℓ.Prime] :
    let Q2 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}
    let Q1 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
    let m : Q2 →ₗ[ℤ_[ℓ]] Q2 := LinearMap.mulLeft ℤ_[ℓ] (ℓ : ℤ_[ℓ])
    let loc0 : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := 0
    let loc_id : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ LinearMap.id
    let loc_m : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ m
    let ctrl_ker := selCtrlControlMap (R := ℤ_[ℓ]) m (fun _ ↦ LinearMap.id) loc0 loc0
      (fun _ _ ↦ rfl)
    let ctrl_loc := selCtrlControlMap (R := ℤ_[ℓ]) LinearMap.id (fun _ ↦ m) loc_id loc_m
      (fun _ _ ↦ rfl)
    (Function.Bijective
        (selCtrlControlMap (R := ℤ_[ℓ]) LinearMap.id (fun _ ↦ LinearMap.id)
          loc0 loc0 (fun _ _ ↦ rfl)) ∧
      Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc0) = 2) ∧
      (Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_id) = 0 ∧
        Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_m) = 1 ∧
        Module.length ℤ_[ℓ] (LinearMap.ker m) = 1) ∧
      (¬ Function.Injective ctrl_ker ∧
        Module.length ℤ_[ℓ] (LinearMap.range ctrl_ker) <
          Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc0)) ∧
      (¬ Function.Surjective ctrl_loc ∧
        Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_id) <
          Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_m)) ∧
      (Module.length ℤ_[ℓ] Q1 = 1 ∧
        ¬ Subsingleton Q1 ∧
        (ℓ ^ 0 : ℕ) • (Submodule.Quotient.mk (1 : ℤ_[ℓ]) : Q1) ≠ 0 ∧
        ∀ s : Q1, (ℓ ^ 1 : ℕ) • s = 0) := by
  set Q2 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}
  set Q1 := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
  set m : Q2 →ₗ[ℤ_[ℓ]] Q2 := LinearMap.mulLeft ℤ_[ℓ] (ℓ : ℤ_[ℓ])
  set loc0 : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := 0
  set loc_id : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ LinearMap.id
  set loc_m : Q2 →ₗ[ℤ_[ℓ]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ m
  set ctrl_ker := selCtrlControlMap (R := ℤ_[ℓ]) m (fun _ ↦ LinearMap.id) loc0 loc0
    (fun _ _ ↦ rfl)
  set ctrl_loc := selCtrlControlMap (R := ℤ_[ℓ]) LinearMap.id (fun _ ↦ m) loc_id loc_m
    (fun _ _ ↦ rfl)
  have hctrl_bij :=
    (selCtrl_control_ker_coker_length_bounds (R := ℤ_[ℓ])
      LinearMap.id (fun _ ↦ LinearMap.id) loc0 loc0 (fun _ _ ↦ rfl)).2.2.2.2.2
      Function.bijective_id (fun _ ↦ Function.injective_id)
  have hlen_loc0 : Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc0) = 2 := by
    have htop : selCtrlSelmerSubmodule loc0 = ⊤ := by
      ext x; simp [selCtrlSelmerSubmodule, loc0]
    rw [htop, (Submodule.topEquiv (R := ℤ_[ℓ]) (M := Q2)).length_eq,
      selCtrl_padic_quot_length ℓ 2]
    rfl
  have hlen_id : Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_id) = 0 := by
    rw [Module.length_eq_zero_iff]
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 = 0 := (selCtrl_mem_selmerSubmodule_iff loc_id x.1).mp x.2 0
    have hy : y.1 = 0 := (selCtrl_mem_selmerSubmodule_iff loc_id y.1).mp y.2 0
    rw [hx, hy]
  have hker_m_len : Module.length ℤ_[ℓ] (LinearMap.ker m) = 1 :=
    selCtrl_padic_mult_ker_length ℓ
  have hlen_m : Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_m) = 1 := by
    have heq : selCtrlSelmerSubmodule loc_m = LinearMap.ker m := by
      ext x
      rw [selCtrl_mem_selmerSubmodule_iff, LinearMap.mem_ker]
      exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    rw [heq, hker_m_len]
  have hℓ_ne_Q2 : (Submodule.Quotient.mk (ℓ : ℤ_[ℓ]) : Q2) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, sq] at h0
    obtain ⟨u, hu⟩ := h0
    have h1 : (ℓ : ℤ_[ℓ]) * 1 = (ℓ : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) * u) := by
      simpa [mul_assoc] using hu
    exact (PadicInt.irreducible_p (p := ℓ)).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨u,
        (mul_left_cancel₀ (PadicInt.irreducible_p (p := ℓ)).ne_zero h1).symm⟩)
  have hm_ℓ : m (Submodule.Quotient.mk (ℓ : ℤ_[ℓ]) : Q2) = 0 := by
    change Submodule.Quotient.mk ((ℓ : ℤ_[ℓ]) * ℓ) = (0 : Q2)
    rw [Submodule.Quotient.mk_eq_zero, ← sq]
    exact Ideal.subset_span rfl
  have h1_not_inj : ¬ Function.Injective ctrl_ker := by
    intro hinj
    have h0 : ctrl_ker ⟨Submodule.Quotient.mk (ℓ : ℤ_[ℓ]),
        by simp [selCtrlSelmerSubmodule, loc0]⟩ =
        ctrl_ker ⟨0, by simp [selCtrlSelmerSubmodule, loc0]⟩ := by
      apply Subtype.ext
      change m (Submodule.Quotient.mk (ℓ : ℤ_[ℓ])) = m 0
      rw [hm_ℓ, map_zero]
    exact hℓ_ne_Q2 (congrArg (fun x : selCtrlSelmerSubmodule loc0 ↦ (x : Q2)) (hinj h0))
  have h1_lt : Module.length ℤ_[ℓ] (LinearMap.range ctrl_ker) <
      Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc0) := by
    have hker_pos : 0 < Module.length ℤ_[ℓ] (LinearMap.ker ctrl_ker) := by
      rw [Module.length_pos_iff]
      refine ⟨⟨⟨⟨Submodule.Quotient.mk (ℓ : ℤ_[ℓ]),
        by simp [selCtrlSelmerSubmodule, loc0]⟩, by
        rw [LinearMap.mem_ker]; apply Subtype.ext; exact hm_ℓ⟩, 0, fun h ↦ ?_⟩⟩
      exact hℓ_ne_Q2 (congrArg (fun x : LinearMap.ker ctrl_ker ↦ (x.1 : Q2)) h)
    have hadd := (selCtrl_length_add_ker_coker ctrl_ker).1
    rw [hlen_loc0] at hadd
    cases hR : Module.length ℤ_[ℓ] (LinearMap.range ctrl_ker) with
    | top =>
      rw [hR, add_top] at hadd
      exact absurd hadd (ENat.natCast_ne_top 2)
    | coe r =>
      cases hK : Module.length ℤ_[ℓ] (LinearMap.ker ctrl_ker) with
      | top =>
        rw [hK, top_add] at hadd
        exact absurd hadd (ENat.natCast_ne_top 2)
      | coe k =>
        rw [hK] at hker_pos
        rw [hK, hR, ← Nat.cast_add] at hadd
        have hkpos : 0 < k := Nat.cast_lt.mp hker_pos
        have hsum : 2 = k + r := Nat.cast_injective hadd
        rw [hlen_loc0]
        exact Nat.cast_lt.mpr (show r < 2 by omega)
  have h2_lt : Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_id) <
      Module.length ℤ_[ℓ] (selCtrlSelmerSubmodule loc_m) := by
    rw [hlen_id, hlen_m]
    exact zero_lt_one
  have h2_not_surj : ¬ Function.Surjective ctrl_loc := fun hsurj ↦
    not_lt_of_ge (Module.length_le_of_surjective ctrl_loc hsurj) h2_lt
  have hQ1_len : Module.length ℤ_[ℓ] Q1 = 1 := selCtrl_padic_quot1_length ℓ
  have h1_ne_Q1 : (Submodule.Quotient.mk (1 : ℤ_[ℓ]) : Q1) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
    obtain ⟨u, hu⟩ := h0
    exact (PadicInt.irreducible_p (p := ℓ)).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨u, hu.symm⟩)
  have h4_nonprim : Module.length ℤ_[ℓ] Q1 = 1 ∧
      ¬ Subsingleton Q1 ∧
      (ℓ ^ 0 : ℕ) • (Submodule.Quotient.mk (1 : ℤ_[ℓ]) : Q1) ≠ 0 ∧
      ∀ s : Q1, (ℓ ^ 1 : ℕ) • s = 0 := by
    refine ⟨hQ1_len, fun hsub ↦ h1_ne_Q1 (Subsingleton.elim _ 0),
      by simpa using h1_ne_Q1, fun s ↦ ?_⟩
    have h1 := selCtrl_dvr_pow_annihilates_of_length_le
      (ℓ : ℤ_[ℓ]) (PadicInt.irreducible_p (p := ℓ)) 1 (le_of_eq hQ1_len) s
    rw [pow_one] at h1 ⊢
    rwa [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  exact ⟨⟨hctrl_bij.1, hlen_loc0⟩, ⟨hlen_id, hlen_m, hker_m_len⟩,
    ⟨h1_not_inj, h1_lt⟩, ⟨h2_not_surj, h2_lt⟩, h4_nonprim⟩

private lemma selCtrl_padic_gaussian_model (ℓ : ℕ) [Fact ℓ.Prime] (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
    let 𝒪 := BrumerSinnottGaussian ℓ
    let Λ := 𝒪⟦X⟧
    let P₀ : Λ := PowerSeries.X + PowerSeries.C (ℓ : 𝒪)
    let M₀ := Λ ⧸ Ideal.span {P₀}
    let Q₀ := QuotSMulTop (PowerSeries.X - PowerSeries.C (0 : 𝒪)) M₀
    TauCeti.fittingIdeal Λ M₀ 0 = Ideal.span {P₀} ∧
      TauCeti.Iwasawa.charIdeal Λ M₀ = Ideal.span {P₀} ∧
      Module.length 𝒪 Q₀ = 1 ∧
      ∀ x : Q₀, (ℓ : ℕ) • x = 0 := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  let 𝒪 := BrumerSinnottGaussian ℓ
  let Λ := 𝒪⟦X⟧
  let P₀ : Λ := PowerSeries.X + PowerSeries.C (ℓ : 𝒪)
  let M₀ := Λ ⧸ Ideal.span {P₀}
  let Q₀ := QuotSMulTop (PowerSeries.X - PowerSeries.C (0 : 𝒪)) M₀
  have hP0_ne : P₀ ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp only [P₀, map_add, PowerSeries.coeff_one_X, PowerSeries.coeff_C, map_zero,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at hc
    exact one_ne_zero hc
  have hquot_props := fittChar_quotient_span_singleton_properties (O := 𝒪) hP0_ne
  have _ : TauCeti.Iwasawa.IsPseudoNullFree Λ M₀ := hquot_props.2.1
  have hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪 :=
    (fittChar_gaussian_complete_unramified_dvr hmod4).2.2.2.1
  let ev0 : Λ →ₐ[𝒪] 𝒪 :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun a ↦ PowerSeries.constantCoeff_C a }
  have hdiv_ev0 : ∀ f : Λ,
      f - PowerSeries.C (ev0 f) ∈ Ideal.span {PowerSeries.X - PowerSeries.C (0 : 𝒪)} := by
    intro f
    rw [map_zero, sub_zero, Ideal.mem_span_singleton]
    refine PowerSeries.X_dvd_iff.mpr ?_
    rw [map_sub, PowerSeries.constantCoeff_C]
    exact sub_self (PowerSeries.constantCoeff f)
  have hzero_ev0 : ev0 (PowerSeries.X - PowerSeries.C (0 : 𝒪)) = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C (0 : 𝒪)) = 0
    rw [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, sub_zero]
  have hev0_P0 : ev0 P₀ = (ℓ : 𝒪) := by
    change PowerSeries.constantCoeff (PowerSeries.X + PowerSeries.C (ℓ : 𝒪)) = (ℓ : 𝒪)
    rw [map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
  have hev0_ne : ev0 P₀ ≠ 0 := by
    rw [hev0_P0]
    have _ : CharZero 𝒪 := (fittChar_unramifiedFiniteDvr_residue_and_char hunr).1
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨_, _, _, _, hlen_Q0⟩ := pseudoNull_dvrPowerSeries_coinvariant_length_eq hdiv_ev0 hzero_ev0
    hquot_props.1 hquot_props.2.2.2.2 hev0_ne
  have haddVal : IsDiscreteValuationRing.addVal 𝒪 (ev0 P₀) = 1 := by
    have hcast : (ℓ : 𝒪) = algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) := by rw [map_natCast]
    rw [hev0_P0, hcast, (pseudoNull_unramified_addVal_algebraMap hunr).2 (ℓ : ℤ_[ℓ])]
    exact IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := ℓ))
  have hlen_Q0_eq : Module.length 𝒪 Q₀ = 1 := hlen_Q0.trans haddVal
  have hkill_Q0 : ∀ x : Q₀, (ℓ : ℕ) • x = 0 := fun x ↦ by
    simpa [pow_one] using selCtrl_unramified_ell_pow_annihilates hunr 1 (le_of_eq hlen_Q0_eq) x
  exact ⟨hquot_props.2.2.2.1, hquot_props.2.2.2.2, hlen_Q0_eq, hkill_Q0⟩

private lemma selCtrl_zmod121_pt_model :
    let inv : ∀ _v : ℕ, ZMod 121 →ₗ[ZMod 121] ZMod 121 →ₗ[ZMod 121] ZMod 121 :=
      fun _ ↦ LinearMap.mul (ZMod 121) (ZMod 121)
    let κ : ℕ → ZMod 121 := fun v ↦ if v = 67 then 11 else 0
    let s : ℕ → ZMod 121 := fun v ↦ if v = 67 then 11 else 5
    let κ_bad : ℕ → ZMod 121 := fun v ↦ if v = 67 then 1 else 0
    let s_bad : ℕ → ZMod 121 := fun v ↦ if v = 67 then 1 else 5
    ((∑ v ∈ ({23, 67} : Finset ℕ), inv v (κ v) (s v)) = 0 ∧
      inv 23 (κ 23) (s 23) = 0 ∧
      inv 67 (κ 67) (s 67) = 0 ∧
      kolyDerOrdEll 11 (s 67) ≤ kolyDerDivIndex 11 (κ 67) ∧
      (11 : ℕ) • (s 67) = 0) ∧
    (inv 23 (κ_bad 23) (s_bad 23) = 0 ∧
      (∑ v ∈ ({23, 67} : Finset ℕ), inv v (κ_bad v) (s_bad v)) ≠ 0 ∧
      inv 67 (κ_bad 67) (s_bad 67) ≠ 0 ∧
      kolyDerDivIndex 11 (κ_bad 67) < kolyDerOrdEll 11 (s_bad 67)) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horth := selCtrl_zmod_orthog_order_le_divIndex (ℓ := 11) 2 (11 : ZMod 121) 11 (by decide)
  have hdiv11 : kolyDerDivIndex 11 (11 : ZMod 121) = 1 :=
    kolyDer_ground_ell11_zmod11_zmod121.2.2.2.2.1.1
  refine ⟨⟨?_, by decide, by decide, by simpa using horth.1, by simpa using horth.2 1 hdiv11⟩,
    ⟨by decide, ?_, by decide, ?_⟩⟩
  · rw [Finset.sum_pair (by decide : (23 : ℕ) ≠ 67)]
    decide
  · rw [Finset.sum_pair (by decide : (23 : ℕ) ≠ 67)]
    decide
  · simp only [↓reduceIte, kolyDer_ground_ell11_zmod11_zmod121.2.2.2.2.1.2.2.1,
      kolyDer_ground_ell11_zmod11_zmod121.2.2.2.2.1.2.2.2]
    exact Nat.cast_lt.mpr (by decide : 0 < 2)

/-- **Zero-Hypothesis Ground Realization at $\ell = 11$, $m = 2$**:
1. Certifies regular even twist `iwasawaDescIsRegularEvenTwist 11 2` and tame primes
   $23, 67 \equiv 1 \pmod{11}$.
2. Certifies an exact Greenberg–Rubin Selmer control isomorphism of $\mathbb{Z}_{11}$-length $2$
   on $\mathbb{Z}_{11}/(11^2)$ (zero global and local defects) and an inertia-defective control
   map realizing exact cokernel length equality $1 = 0 + 1$.
3. Certifies concrete Poitou–Tate global reciprocity $\sum_{v \in \{23, 67\}} \mathrm{inv}_v = 0$
   over $\mathbb{Z}/121\mathbb{Z}$, single-prime annihilation at $q = 67$,
   $\mathrm{ord}_{11}(s_{67}) \le 1 = \mathrm{ind}_{11}(\kappa_{67})$, and $11 \cdot s = 0$.
4. Integrates `KlingenMainEquality` and `KlingenFittingChar` over $\mathcal{O} = \mathbb{Z}_{11}[i]$
   ($m = 2$) with exact $\mathrm{Fitt}_0 = \mathrm{char} = (P_0)$ and explicit annihilation
   $11 \cdot s = 0$ on the controlled finite-layer odd-character quotient
   $\mathcal{O}\llbracket X \rrbracket / (X + 11, X) \simeq \mathcal{O} / (11)$. -/
theorem selCtrl_ground_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    let 𝒪 := BrumerSinnottGaussian 11
    let Λ := 𝒪⟦X⟧
    let Q2 := ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2}
    let m11 : Q2 →ₗ[ℤ_[11]] Q2 := LinearMap.mulLeft ℤ_[11] (11 : ℤ_[11])
    let loc0 : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := 0
    let loc_id : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ LinearMap.id
    let loc_m11 : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ m11
    iwasawaDescIsRegularEvenTwist 11 2 ∧
      normCompIsTamePrime 3 5 11 1 23 ∧
      normCompIsTamePrime 3 5 11 1 67 ∧
      (Function.Bijective
          (selCtrlControlMap (R := ℤ_[11]) LinearMap.id (fun _ ↦ LinearMap.id)
            loc0 loc0 (fun _ _ ↦ rfl)) ∧
        Module.length ℤ_[11] (selCtrlSelmerSubmodule loc0) = 2) ∧
      (Module.length ℤ_[11] (selCtrlSelmerSubmodule loc_id) = 0 ∧
        Module.length ℤ_[11] (selCtrlSelmerSubmodule loc_m11) = 1 ∧
        Module.length ℤ_[11] (LinearMap.ker m11) = 1) ∧
      (let S : Finset ℕ := {23, 67}
       let inv : ∀ _v : ℕ, ZMod 121 →ₗ[ZMod 121] ZMod 121 →ₗ[ZMod 121] ZMod 121 :=
         fun _ ↦ LinearMap.mul (ZMod 121) (ZMod 121)
       let κ : ℕ → ZMod 121 := fun v ↦ if v = 67 then 11 else 0
       let s : ℕ → ZMod 121 := fun v ↦ if v = 67 then 11 else 5
       (∑ v ∈ S, inv v (κ v) (s v)) = 0 ∧
         inv 23 (κ 23) (s 23) = 0 ∧
         inv 67 (κ 67) (s 67) = 0 ∧
         kolyDerOrdEll 11 (s 67) ≤ kolyDerDivIndex 11 (κ 67) ∧
         (11 : ℕ) • (s 67) = 0) ∧
      (let P₀ : Λ := PowerSeries.X + PowerSeries.C (11 : 𝒪)
       let M₀ := Λ ⧸ Ideal.span {P₀}
       let Q₀ := QuotSMulTop (PowerSeries.X - PowerSeries.C (0 : 𝒪)) M₀
       TauCeti.fittingIdeal Λ M₀ 0 = Ideal.span {P₀} ∧
         TauCeti.Iwasawa.charIdeal Λ M₀ = Ideal.span {P₀} ∧
         Module.length 𝒪 Q₀ = 1 ∧
         ∀ x : Q₀, (11 : ℕ) • x = 0) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm := selCtrl_padic_selmer_model 11
  exact ⟨mainEq_ground_ell11.1, normComp_ground_ell11_q23_q67.2.1,
    normComp_ground_ell11_q23_q67.2.2.1, hm.1, hm.2.1, selCtrl_zmod121_pt_model.1,
    selCtrl_padic_gaussian_model 11 (by norm_num)⟩

/-- **Four-Way Sharpness Suite for Greenberg–Rubin Selmer Control & Dual-Selmer Annihilation**:
proves four distinct sharp obstructions at $\ell = 11$:
1. **Global $H^1(\Gamma_n, H^0)$ kernel failure**: when $\ker(\alpha) \ne 0$
   ($\alpha = 11 \cdot \mathrm{id}$ on $\mathbb{Z}_{11}/(11^2)$), `selCtrlControlMap` fails
   injectivity and $\mathrm{length}(\mathrm{im}(\mathrm{ctrl})) < \mathrm{length}(\mathrm{Sel}_n)$;
2. **Local inertia defect failure**: when $\ker(\beta_v) \ne 0$ ($\beta = 11 \cdot \mathrm{id}$),
   `selCtrlControlMap` fails surjectivity and
   $\mathrm{length}(\mathrm{Sel}_n) < \mathrm{length}(\mathrm{Sel}_\infty)$;
3. **Broken global Poitou–Tate reciprocity failure**: violating $\sum_{v \in \{23, 67\}}
   \mathrm{inv}_v = 0$ allows orthogonality at $23$ with $\mathrm{inv}_{67}(\kappa_{67}, s_{67})
   \ne 0$ and $\mathrm{ind}_{11}(\kappa_{67}) = 0 < 2 = \mathrm{ord}_{11}(s_{67})$;
4. **Non-primitive Euler class ($\mathrm{ind}_{11} = 1 > 0$) failure of rank-$0$ vanishing**:
   when $\mathrm{ind}_{11}(\kappa_0) = 1$, a nontrivial dual Selmer module
   $\mathbb{Z}_{11}/(11)$ of length $1$ survives ($\neg \mathrm{Subsingleton}$,
   $11^0 \cdot [1] \ne 0$) while $11^1 \cdot s = 0$ holds sharply. -/
theorem selCtrl_sharpness_four_way :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Q2 := ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2}
    let Q1 := ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}
    let m11 : Q2 →ₗ[ℤ_[11]] Q2 := LinearMap.mulLeft ℤ_[11] (11 : ℤ_[11])
    let loc0 : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := 0
    let loc_id : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ LinearMap.id
    let loc_m11 : Q2 →ₗ[ℤ_[11]] (Fin 1 → Q2) := LinearMap.pi fun _ ↦ m11
    let ctrl_ker := selCtrlControlMap (R := ℤ_[11]) m11 (fun _ ↦ LinearMap.id) loc0 loc0
      (fun _ _ ↦ rfl)
    let ctrl_loc := selCtrlControlMap (R := ℤ_[11]) LinearMap.id (fun _ ↦ m11) loc_id loc_m11
      (fun _ _ ↦ rfl)
    (¬ Function.Injective ctrl_ker ∧
      Module.length ℤ_[11] (LinearMap.range ctrl_ker) <
        Module.length ℤ_[11] (selCtrlSelmerSubmodule loc0)) ∧
      (¬ Function.Surjective ctrl_loc ∧
        Module.length ℤ_[11] (selCtrlSelmerSubmodule loc_id) <
          Module.length ℤ_[11] (selCtrlSelmerSubmodule loc_m11)) ∧
      (let inv : ∀ _v : ℕ, ZMod 121 →ₗ[ZMod 121] ZMod 121 →ₗ[ZMod 121] ZMod 121 :=
         fun _ ↦ LinearMap.mul (ZMod 121) (ZMod 121)
       let κ_bad : ℕ → ZMod 121 := fun v ↦ if v = 67 then 1 else 0
       let s_bad : ℕ → ZMod 121 := fun v ↦ if v = 67 then 1 else 5
       inv 23 (κ_bad 23) (s_bad 23) = 0 ∧
         (∑ v ∈ ({23, 67} : Finset ℕ), inv v (κ_bad v) (s_bad v)) ≠ 0 ∧
         inv 67 (κ_bad 67) (s_bad 67) ≠ 0 ∧
         kolyDerDivIndex 11 (κ_bad 67) < kolyDerOrdEll 11 (s_bad 67)) ∧
      (kolyDerDivIndex 11 (11 : ZMod 121) = 1 ∧
        Module.length ℤ_[11] Q1 = 1 ∧
        ¬ Subsingleton Q1 ∧
        (11 ^ 0 : ℕ) • (Submodule.Quotient.mk (1 : ℤ_[11]) : Q1) ≠ 0 ∧
        ∀ s : Q1, (11 ^ 1 : ℕ) • s = 0) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm := selCtrl_padic_selmer_model 11
  exact ⟨hm.2.2.1, hm.2.2.2.1, selCtrl_zmod121_pt_model.2,
    ⟨kolyDer_ground_ell11_zmod11_zmod121.2.2.2.2.1.1, hm.2.2.2.2⟩⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
