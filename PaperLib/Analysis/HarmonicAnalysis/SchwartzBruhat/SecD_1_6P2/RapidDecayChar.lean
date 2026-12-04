/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.ElemSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PontryaginDuality
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.Separation.TypeTags

/-!
# Coordinate-Free Rapid-Decay Characterization of Elementary Schwartz–Bruhat Functions

This module establishes the coordinate-free characterization of Schwartz–Bruhat functions on
elementary abelian Lie groups in terms of translation-invariant differential operators `DiffAlg G`
and dual symbols `symbol D₂ ∘ bidualHom G` (under standard Lean axioms):

1. **Smoothness and one-parameter subgroups**: classifies continuous one-parameter subgroups of
   `Multiplicative (ElemAbelianModel m n r F)` via the `ℝ`-linear isomorphism
   `elemOneParamEquiv`, proves fiberwise `C^∞` functions are smooth along one-parameter subgroups,
   identifies directional derivatives with `fderiv` of fiber lifts, shows `DiffAlg` preserves both
   `IsSmoothElem` and `ElemAbelianSchwartz`, and realizes `iteratedFDeriv` via products of
   first-order generators (`iteratedElemDiffOp`).
2. **Real homomorphisms and dual symbols**: classifies continuous homomorphisms
   `Multiplicative (ElemAbelianModel m n r F) →ₜ* Multiplicative ℝ`, proves polynomial growth
   bounds for `symbol D₂ ∘ bidualHom`, and realizes Euclidean and lattice coordinate projections as
   dual symbols via `PontryaginDual.pontryaginDualityEquiv` and `PontryaginDual.sigmaLinearEquiv`.
3. **Coordinate-free characterization and decomposition independence**: proves that a smooth
   function lies in `ElemAbelianSchwartz` iff `g ↦ symbol D₂ (bidualHom G g) * (D₁ f) g` is
   continuous and bounded for all `(D₁, D₂) ∈ DiffAlg G × DiffAlg (PontryaginDual G)`, establishes
   functorial transport along arbitrary topological group isomorphisms `H₁ ≃ₜ* H₂`, transfers the
   characterization to any Hausdorff locally compact abelian group isomorphic to a model group, and
   deduces independence of the model decomposition.
4. **Concrete witnesses**: verifies the criterion on `gaussianWitness 0` for
   `ElemAbelianModel 1 1 1 (ZMod 2)` (nonzero at `0`) and refutes it for the constant function `1`
   on `ElemAbelianModel 1 0 0 PUnit`.

## Main declarations

* `ElemAbelianSchwartz.IsSmoothElem`, `ElemAbelianSchwartz.isSmoothElem_iff`,
  `ElemAbelianSchwartz.isSmoothElem`, `ElemAbelianSchwartz.IsSmoothElem.continuous`.
* `ElemAbelianSchwartz.elemOneParam`, `ElemAbelianSchwartz.existsUnique_elemOneParam`,
  `ElemAbelianSchwartz.elemOneParamEquiv`, `ElemAbelianSchwartz.IsSmoothElem.isOneParamSmooth`,
  `ElemAbelianSchwartz.IsSmoothElem.toSmoothFun`, `ElemAbelianSchwartz.toSmoothFun`,
  `ElemAbelianSchwartz.partialDeriv_elemOneParam`.
* `ElemAbelianSchwartz.IsSmoothElem.diffAlg`, `ElemAbelianSchwartz.diffAlgAct`,
  `ElemAbelianSchwartz.iteratedElemDiffOp`, `ElemAbelianSchwartz.iteratedElemDiffOp_apply`,
  `ElemAbelianSchwartz.elemStdBasis`,
  `ElemAbelianSchwartz.norm_iteratedFDeriv_le_sum_elemStdBasis`.
* `ElemAbelianSchwartz.exists_coeffs_hom_real`, `ElemAbelianSchwartz.exists_bound_symbol_bidualHom`,
  `ElemAbelianSchwartz.exists_dualDiffAlg_symbol_eq_of_realHom`,
  `ElemAbelianSchwartz.exists_dualDiffAlg_symbol_realCoord`,
  `ElemAbelianSchwartz.exists_dualDiffAlg_symbol_intCoord`,
  `ElemAbelianSchwartz.weight_pow_le_three_pow_mul`.
* `ElemAbelianSchwartz.exists_elemAbelianSchwartz_iff_bounded_symbol_mul_diff`,
  `ElemAbelianSchwartz.oneParamSubgroupCongr`, `ElemAbelianSchwartz.smoothFunCongr`,
  `ElemAbelianSchwartz.diffAlgCongr`, `ElemAbelianSchwartz.pontryaginDualCongr`,
  `ElemAbelianSchwartz.dualSymbol_bidualHom_congr`,
  `ElemAbelianSchwartz.isOneParamSmooth_of_isSmoothElem_comp`,
  `ElemAbelianSchwartz.isSmoothElem_of_isOneParamSmooth`,
  `ElemAbelianSchwartz.isOneParamSmooth_comp_iff_isSmoothElem`,
  `ElemAbelianSchwartz.exists_elemAbelianSchwartz_comp_iff_bounded_symbol_mul_diff`,
  `ElemAbelianSchwartz.elemAbelianSchwartz_independent_of_equiv`.
* `ElemAbelianSchwartz.gaussianWitness_rapidDecayChar`,
  `ElemAbelianSchwartz.isSmoothElem_const_one`,
  `ElemAbelianSchwartz.not_bounded_symbol_mul_diff_const_one`.

## Source correspondence

* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
* Self-contained coordinate-free rapid-decay characterization and decomposition independence for
  Schwartz–Bruhat functions on elementary abelian Lie groups.
-/

public section
noncomputable section

open Complex Filter Real Set Topology SchwartzBruhat PontryaginDual
open scoped BigOperators ContDiff PontryaginDual

namespace SchwartzBruhat.ElemAbelianSchwartz

/-! ### Section 1: Smoothness and One-Parameter Subgroups on `ElemAbelianModel` -/

section SmoothAndOneParam

/-- A function `f : ElemAbelianModel m n r F → ℂ` is smooth if its lift on every fiber `(ν, a)` to
`(Fin m → ℝ) × (Fin n → ℝ)` is `C^∞`. -/
@[expose] def IsSmoothElem {m n r : ℕ} {F : Type*} (f : ElemAbelianModel m n r F → ℂ) : Prop :=
  ∀ (ν : Fin r → ℤ) (a : F), ContDiff ℝ ∞ (liftFun f ν a)

/-- Characterization of `IsSmoothElem` in terms of `liftFun`. -/
@[simp]
theorem isSmoothElem_iff {m n r : ℕ} {F : Type*} {f : ElemAbelianModel m n r F → ℂ} :
    IsSmoothElem f ↔ ∀ (ν : Fin r → ℤ) (a : F), ContDiff ℝ ∞ (liftFun f ν a) :=
  Iff.rfl

/-- Every Schwartz–Bruhat function on `ElemAbelianModel m n r F` is fiberwise `C^∞`. -/
theorem isSmoothElem {m n r : ℕ} {F : Type*} [Fintype F] (f : ElemAbelianSchwartz m n r F) :
    IsSmoothElem (⇑f) :=
  f.smooth'

/-- Every fiberwise smooth function on `ElemAbelianModel m n r F` is continuous when `F` has the
discrete topology. -/
theorem IsSmoothElem.continuous {m n r : ℕ} {F : Type*} [TopologicalSpace F] [DiscreteTopology F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro ⟨x₀, θ₀, ν₀, a₀⟩
  have hfiber : Continuous fun q : (Fin m → ℝ) × UnitAddTorus (Fin n) ↦ f (q.1, q.2, ν₀, a₀) := by
    have hq : IsOpenQuotientMap (Prod.map (id : (Fin m → ℝ) → (Fin m → ℝ))
        (fun θ : Fin n → ℝ ↦ fun i ↦ (θ i : UnitAddCircle))) :=
      ⟨Function.Surjective.prodMap Function.surjective_id TauCeti.UnitAddTorus.surjective_coe,
        continuous_id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous,
        IsOpenMap.id.prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap⟩
    exact hq.isQuotientMap.continuous_iff.2 (hf ν₀ a₀).continuous
  let U : Set (ElemAbelianModel m n r F) := Set.univ ×ˢ (Set.univ ×ˢ ({ν₀} ×ˢ {a₀}))
  have hopen : IsOpen U :=
    isOpen_univ.prod (isOpen_univ.prod ((isOpen_discrete {ν₀}).prod (isOpen_discrete {a₀})))
  refine (hfiber.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds (by simp [U] : (x₀, θ₀, ν₀, a₀) ∈ U)] with ⟨x, θ, ν, a⟩ hp
  rcases hp with ⟨-, -, hν, ha⟩
  simp only [Set.mem_singleton_iff] at hν ha; subst hν; subst ha; rfl

/-- The canonical one-parameter subgroup of `Multiplicative (ElemAbelianModel m n r F)` with
velocity `(v, w)` along the Euclidean and toral factors. -/
def elemOneParam {m n r : ℕ} {F : Type*} [AddMonoid F] [TopologicalSpace F]
    (v : Fin m → ℝ) (w : Fin n → ℝ) :
    OneParamSubgroup (Multiplicative (ElemAbelianModel m n r F)) where
  toHom :=
    { toFun := fun t ↦ Multiplicative.ofAdd
        (Multiplicative.toAdd t • v,
          fun j ↦ ((Multiplicative.toAdd t * w j : ℝ) : UnitAddCircle), 0, 0)
      map_one' := by
        apply Multiplicative.toAdd.injective
        refine Prod.ext (by simp) (Prod.ext (funext fun _ ↦ by simp) (by simp))
      map_mul' := fun s t ↦ by
        apply Multiplicative.toAdd.injective
        refine Prod.ext (by simp [add_smul]) (Prod.ext (funext fun j ↦ ?_) (by simp))
        simp [add_mul, QuotientAddGroup.mk_add]
      continuous_toFun := continuous_ofAdd.comp <|
        (continuous_toAdd.smul continuous_const).prodMk <|
          (continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
            (continuous_toAdd.mul continuous_const)).prodMk
            (continuous_const.prodMk continuous_const) }

/-- Evaluation formula for `elemOneParam`. -/
@[simp, grind =]
theorem elemOneParam_apply {m n r : ℕ} {F : Type*} [AddMonoid F] [TopologicalSpace F]
    (v : Fin m → ℝ) (w : Fin n → ℝ) (t : ℝ) :
    elemOneParam (r := r) (F := F) v w t =
      Multiplicative.ofAdd (t • v, fun j ↦ ((t * w j : ℝ) : UnitAddCircle), 0, 0) := by
  rfl

private theorem eq_const_of_continuous_discrete {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {f : ℝ → α} (hf : Continuous f) {a : α} (h0 : f 0 = a) (t : ℝ) :
    f t = a := by
  have huniv : {s : ℝ | f s = a} = Set.univ :=
    ((isClopen_discrete ({a} : Set α)).preimage hf).eq_univ ⟨0, h0⟩
  exact (Set.ext_iff.1 huniv t).2 (Set.mem_univ t)

/-- Every continuous one-parameter subgroup of `Multiplicative (ElemAbelianModel m n r F)` is
uniquely of the form `elemOneParam v w`. -/
theorem existsUnique_elemOneParam {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] (a : OneParamSubgroup (Multiplicative (ElemAbelianModel m n r F))) :
    ∃! p : (Fin m → ℝ) × (Fin n → ℝ), elemOneParam (r := r) (F := F) p.1 p.2 = a := by
  let f : ℝ → ElemAbelianModel m n r F := fun t ↦ Multiplicative.toAdd (a t)
  have hf_cont : Continuous f := continuous_toAdd.comp (map_continuous a)
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_add : ∀ s t : ℝ, f (s + t) = f s + f t := fun s t ↦ by
    simp only [f, OneParamSubgroup.map_add, toAdd_mul]
  let v : Fin m → ℝ := fun i ↦ (f 1).1 i
  have hv : ∀ (t : ℝ) (i : Fin m), (f t).1 i = t * v i := fun t i ↦ by
    let φ : ℝ →+ ℝ :=
      AddMonoidHom.mk' (fun s ↦ (f s).1 i) fun s₁ s₂ ↦ congrFun (congrArg Prod.fst (hf_add s₁ s₂)) i
    have hφ_cont : Continuous φ := (continuous_apply i).comp (continuous_fst.comp hf_cont)
    simpa [φ, v, smul_eq_mul] using map_real_smul φ hφ_cont t (1 : ℝ)
  have hw_ex : ∀ j : Fin n, ∃ w : ℝ,
      ∀ t : ℝ, (f t).2.1 j = ((t * w : ℝ) : UnitAddCircle) := fun j ↦ by
    let χ : PontryaginDual (Multiplicative ℝ) :=
      { toFun := fun x ↦ AddCircle.toCircle ((f (Multiplicative.toAdd x)).2.1 j)
        map_one' := by
          have h0 : (f 0).2.1 j = 0 := congrFun (congrArg (fun q ↦ q.2.1) hf_zero) j
          simp [h0]
        map_mul' := fun x y ↦ by
          have ha' : (f (Multiplicative.toAdd x + Multiplicative.toAdd y)).2.1 j =
              (f (Multiplicative.toAdd x)).2.1 j + (f (Multiplicative.toAdd y)).2.1 j :=
            congrFun (congrArg (fun q ↦ q.2.1) (hf_add _ _)) j
          simpa [toAdd_mul, AddCircle.toCircle_add] using congrArg AddCircle.toCircle ha'
        continuous_toFun := AddCircle.continuous_toCircle.comp
          ((continuous_apply j).comp
            (continuous_fst.comp (continuous_snd.comp (hf_cont.comp continuous_toAdd)))) }
    obtain ⟨w, hw, _⟩ := existsUnique_realFourierChar_eq χ
    refine ⟨w, fun t ↦ AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) ?_⟩
    have h1 : Circle.exp (2 * π * w * t) = AddCircle.toCircle ((f t).2.1 j) := by
      have hw_t := DFunLike.congr_fun hw (Multiplicative.ofAdd t)
      have hL : realFourierChar w (Multiplicative.ofAdd t) = Circle.exp (2 * π * w * t) := by
        simp [realFourierChar_apply]
      have hR : χ (Multiplicative.ofAdd t) = AddCircle.toCircle ((f t).2.1 j) := rfl
      rw [← hL, ← hR]; exact hw_t
    rw [← h1, AddCircle.toCircle_apply_mk, div_one]
    exact congrArg Circle.exp (by ring)
  choose w hw using hw_ex
  have hν : ∀ t : ℝ, (f t).2.2.1 = 0 := eq_const_of_continuous_discrete
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hf_cont)))
    (congrArg (fun q : ElemAbelianModel m n r F ↦ q.2.2.1) hf_zero)
  have ha0 : ∀ t : ℝ, (f t).2.2.2 = 0 := eq_const_of_continuous_discrete
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hf_cont)))
    (congrArg (fun q : ElemAbelianModel m n r F ↦ q.2.2.2) hf_zero)
  have heq : elemOneParam (r := r) (F := F) v w = a := OneParamSubgroup.ext fun t ↦
    Multiplicative.toAdd.injective <|
      Prod.ext (funext fun i ↦ (hv t i).symm) <|
        Prod.ext (funext fun j ↦ (hw j t).symm) <|
          Prod.ext (hν t).symm (ha0 t).symm
  refine ⟨(v, w), heq, ?_⟩
  rintro ⟨v', w'⟩ hp
  have hv' : v' = v := by
    have h1 := congrArg (fun q ↦ (Multiplicative.toAdd q).1)
      (DFunLike.congr_fun (hp.trans heq.symm) 1)
    simpa [elemOneParam_apply] using h1
  have hw' : w' = w := funext fun j ↦ realFourierChar_injective <| PontryaginDual.ext fun x ↦ by
    set t : ℝ := Multiplicative.toAdd x
    have htor := congrFun (congrArg (fun q ↦ (Multiplicative.toAdd q).2.1)
      (DFunLike.congr_fun (hp.trans heq.symm) t)) j
    have hcirc := congrArg AddCircle.toCircle htor
    simp only [elemOneParam_apply, toAdd_ofAdd, AddCircle.toCircle_apply_mk, div_one] at hcirc
    rw [realFourierChar_apply, realFourierChar_apply]
    have hl : 2 * π * w' j * t = 2 * π * (t * w' j) := by ring
    have hr : 2 * π * w j * t = 2 * π * (t * w j) := by ring
    rw [hl, hr]; exact hcirc
  exact Prod.ext hv' hw'

/-- The canonical `ℝ`-linear isomorphism classifying one-parameter subgroups of
`Multiplicative (ElemAbelianModel m n r F)`. -/
def elemOneParamEquiv {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      OneParamSubgroup (Multiplicative (ElemAbelianModel m n r F)) :=
  LinearEquiv.ofBijective
    ({ toFun := fun p ↦ elemOneParam (r := r) (F := F) p.1 p.2
       map_add' := fun p q ↦ OneParamSubgroup.ext fun t ↦ Multiplicative.toAdd.injective <| by
         refine Prod.ext (by simp [smul_add]) (Prod.ext (funext fun j ↦ ?_) (by simp))
         change ((t * (p.2 j + q.2 j) : ℝ) : UnitAddCircle) =
           ((t * p.2 j : ℝ) : UnitAddCircle) + ((t * q.2 j : ℝ) : UnitAddCircle)
         rw [mul_add, QuotientAddGroup.mk_add]
       map_smul' := fun c p ↦ OneParamSubgroup.ext fun t ↦ Multiplicative.toAdd.injective <| by
         refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (by simp))
         · change t * (c * p.1 i) = (c * t) * p.1 i; ring
         · change ((t * (c * p.2 j) : ℝ) : UnitAddCircle) =
             (((c * t) * p.2 j : ℝ) : UnitAddCircle)
           congr 1; ring } :
      ((Fin m → ℝ) × (Fin n → ℝ)) →ₗ[ℝ]
        OneParamSubgroup (Multiplicative (ElemAbelianModel m n r F)))
    ⟨fun p q h ↦ by
      obtain ⟨_, _, huniq⟩ := existsUnique_elemOneParam (elemOneParam (r := r) (F := F) q.1 q.2)
      exact (huniq p h).trans (huniq q rfl).symm,
      fun a ↦ let ⟨p, hp, _⟩ := existsUnique_elemOneParam a; ⟨p, hp⟩⟩

/-- Evaluation formula for `elemOneParamEquiv`. -/
@[simp, grind =]
theorem elemOneParamEquiv_apply {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    elemOneParamEquiv (r := r) (F := F) p = elemOneParam p.1 p.2 := by
  rfl

private theorem toAdd_prod_elemOneParam {m n r k : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] (v : Fin k → Fin m → ℝ) (w : Fin k → Fin n → ℝ) (t : Fin k → ℝ) :
    Multiplicative.toAdd
        (∏ i : Fin k, elemOneParam (r := r) (F := F) (v i) (w i) (t i)) =
      (∑ i : Fin k, t i • v i,
        fun j ↦ ((∑ i : Fin k, t i * w i j : ℝ) : UnitAddCircle), 0, 0) := by
  rw [toAdd_prod]
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (funext fun j ↦ ?_) (by simp [Prod.snd_sum]))
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, elemOneParam_apply, toAdd_ofAdd]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun i : Fin k ↦ t i * w i j) Finset.univ).symm

/-- Every fiberwise `C^∞` function on `ElemAbelianModel m n r F` is smooth along all one-parameter
subgroups. -/
theorem IsSmoothElem.isOneParamSmooth {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) :
    IsOneParamSmooth (f ∘ Multiplicative.toAdd) := by
  intro k a g
  rcases hg_eq : Multiplicative.toAdd g with ⟨x₀, θ₀, ν₀, a₀⟩
  have hg : g = Multiplicative.ofAdd (x₀, θ₀, ν₀, a₀) := by rw [← hg_eq, ofAdd_toAdd]
  obtain ⟨y₀, hy₀⟩ := TauCeti.UnitAddTorus.surjective_coe θ₀
  choose p hp using fun i : Fin k ↦
    let ⟨p, hp, _⟩ := existsUnique_elemOneParam (a i)
    (⟨p, hp⟩ : ∃ p : (Fin m → ℝ) × (Fin n → ℝ), elemOneParam p.1 p.2 = a i)
  let Φ : (Fin k → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) :=
    fun t ↦ (x₀ + ∑ i : Fin k, t i • (p i).1, fun j ↦ y₀ j + ∑ i : Fin k, t i * (p i).2 j)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (contDiff_const.add (ContDiff.sum fun i _ ↦
      (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).smul contDiff_const)).prodMk <|
      contDiff_pi.mpr fun j ↦ contDiff_const.add (ContDiff.sum fun i _ ↦
        (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).mul contDiff_const)
  have hcomp : (fun t : Fin k → ℝ ↦
      (f ∘ Multiplicative.toAdd) (g * ∏ i : Fin k, a i (t i))) = (liftFun f ν₀ a₀) ∘ Φ := by
    funext t; simp only [Function.comp_apply, liftFun_apply, Φ]
    have hprod : ∏ i : Fin k, a i (t i) =
        ∏ i : Fin k, elemOneParam (r := r) (F := F) (p i).1 (p i).2 (t i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hp i]
    rw [hg, hprod, toAdd_mul, toAdd_ofAdd, toAdd_prod_elemOneParam, ← hy₀]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (add_zero ν₀) (add_zero a₀)))
    exact (AddCircle.coe_add (1 : ℝ) (y₀ j) (∑ i : Fin k, t i * (p i).2 j)).symm
  rw [hcomp]; exact (hf ν₀ a₀).comp hΦ

/-- View a fiberwise `C^∞` function on `ElemAbelianModel m n r F` as an element of `SmoothFun`. -/
def IsSmoothElem.toSmoothFun {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) :
    SmoothFun (Multiplicative (ElemAbelianModel m n r F)) :=
  ⟨f ∘ Multiplicative.toAdd, hf.isOneParamSmooth⟩

/-- Evaluation formula for `IsSmoothElem.toSmoothFun`. -/
@[simp, grind =]
theorem IsSmoothElem.toSmoothFun_apply {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f)
    (g : Multiplicative (ElemAbelianModel m n r F)) :
    hf.toSmoothFun.1 g = f (Multiplicative.toAdd g) := by
  rfl

/-- View an `ElemAbelianSchwartz` function as an element of `SmoothFun`. -/
def toSmoothFun {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] (f : ElemAbelianSchwartz m n r F) :
    SmoothFun (Multiplicative (ElemAbelianModel m n r F)) :=
  f.isSmoothElem.toSmoothFun

/-- Evaluation formula for `ElemAbelianSchwartz.toSmoothFun`. -/
@[simp, grind =]
theorem toSmoothFun_apply {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] (f : ElemAbelianSchwartz m n r F)
    (g : Multiplicative (ElemAbelianModel m n r F)) :
    f.toSmoothFun.1 g = f (Multiplicative.toAdd g) := by
  rfl

/-- Along `elemOneParam v w`, the one-parameter directional derivative `partialDeriv` equals the
Fréchet derivative `fderiv` of the fiber lift in direction `(v, w)`. -/
theorem partialDeriv_elemOneParam {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f)
    (v : Fin m → ℝ) (w : Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) (ν : Fin r → ℤ) (a : F) :
    partialDeriv (elemOneParam (r := r) (F := F) v w) (f ∘ Multiplicative.toAdd)
        (Multiplicative.ofAdd (x, fun j ↦ (y j : UnitAddCircle), ν, a)) =
      fderiv ℝ (liftFun f ν a) (x, y) (v, w) := by
  let γ : ℝ → (Fin m → ℝ) × (Fin n → ℝ) := fun t ↦ (x + t • v, y + t • w)
  have hfun : (fun t : ℝ ↦ (f ∘ Multiplicative.toAdd)
      (Multiplicative.ofAdd (x, fun j ↦ (y j : UnitAddCircle), ν, a) *
        elemOneParam (r := r) (F := F) v w t)) = fun t ↦ liftFun f ν a (γ t) := by
    funext t
    simp only [Function.comp_apply, elemOneParam_apply, toAdd_mul, toAdd_ofAdd, liftFun_apply, γ]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) (Prod.ext (add_zero ν) (add_zero a)))
    change (y j : UnitAddCircle) + ((t * w j : ℝ) : UnitAddCircle) =
      ((y j + (t • w) j : ℝ) : UnitAddCircle)
    rw [QuotientAddGroup.mk_add, Pi.smul_apply, smul_eq_mul]
  have hγ : HasDerivAt γ (v, w) 0 :=
    ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v : HasDerivAt (fun t : ℝ ↦ t • v) v 0)
      |>.const_add x).prodMk
      ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w : HasDerivAt (fun t : ℝ ↦ t • w) w 0)
        |>.const_add y)
  have hf_diff : HasFDerivAt (liftFun f ν a) (fderiv ℝ (liftFun f ν a) (x, y)) (γ 0) := by
    have hγ0 : γ 0 = (x, y) := by simp [γ]
    rw [hγ0]; exact ((hf ν a).differentiable (by simp) (x, y)).hasFDerivAt
  rw [partialDeriv_def, hfun]
  exact (hf_diff.comp_hasDerivAt (0 : ℝ) hγ).deriv

/-- Every invariant differential operator in `DiffAlg` preserves fiberwise smoothness
`IsSmoothElem`. -/
theorem IsSmoothElem.diffAlg {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] (D : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) :
    IsSmoothElem (fun p ↦ (D.1 hf.toSmoothFun).1 (Multiplicative.ofAdd p)) := by
  rcases D with ⟨T, hT⟩
  change IsSmoothElem (fun p ↦ (T hf.toSmoothFun).1 (Multiplicative.ofAdd p))
  have hmem : T ∈ Algebra.adjoin ℂ
      (Set.range (partialDerivOp (G := Multiplicative (ElemAbelianModel m n r F)))) := hT
  clear hT; revert f hf
  induction hmem using Algebra.adjoin_induction with
  | mem T hT =>
    rcases hT with ⟨a, rfl⟩
    intro f hf ν a₀
    obtain ⟨⟨v, w⟩, rfl, _⟩ := existsUnique_elemOneParam a
    have hlift : liftFun (fun p ↦ (partialDerivOp (elemOneParam (r := r) (F := F) v w)
        hf.toSmoothFun).1 (Multiplicative.ofAdd p)) ν a₀ =
        (ContinuousLinearMap.apply ℝ ℂ (v, w)) ∘ (fderiv ℝ (liftFun f ν a₀)) :=
      funext fun ⟨x, y⟩ ↦ partialDeriv_elemOneParam hf v w x y ν a₀
    rw [hlift]
    exact (ContinuousLinearMap.apply ℝ ℂ (v, w)).contDiff.comp
      ((hf ν a₀).fderiv_right (m := ∞) (mod_cast le_top))
  | algebraMap c =>
    intro f hf ν a₀
    have hlift : liftFun (fun p ↦ ((algebraMap ℂ (Module.End ℂ _) c) hf.toSmoothFun).1
        (Multiplicative.ofAdd p)) ν a₀ = c • liftFun f ν a₀ := funext fun ⟨_, _⟩ ↦ rfl
    rw [hlift]; exact (hf ν a₀).const_smul c
  | add T₁ T₂ _ _ ih₁ ih₂ =>
    intro f hf ν a₀
    exact (ih₁ hf ν a₀).add (ih₂ hf ν a₀)
  | mul T₁ T₂ _ _ ih₁ ih₂ =>
    intro f hf
    let g : ElemAbelianModel m n r F → ℂ :=
      fun p ↦ (T₂ hf.toSmoothFun).1 (Multiplicative.ofAdd p)
    have hg : IsSmoothElem g := ih₂ hf
    have hg_eq : hg.toSmoothFun = T₂ hf.toSmoothFun := Subtype.ext <| funext fun q ↦ by
      change (T₂ hf.toSmoothFun).1 (Multiplicative.ofAdd (Multiplicative.toAdd q)) = _
      rw [ofAdd_toAdd]
    simpa only [mul_apply_eq_comp, Function.comp_apply, ← hg_eq] using ih₁ hg

/-- Every invariant differential operator in `DiffAlg` maps `ElemAbelianSchwartz` into itself. -/
theorem exists_elemAbelianSchwartz_diffAlg {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F]
    (D : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
    (f : ElemAbelianSchwartz m n r F) :
    ∃ g : ElemAbelianSchwartz m n r F,
      ∀ p, g p = (D.1 f.toSmoothFun).1 (Multiplicative.ofAdd p) := by
  rcases D with ⟨T, hT⟩
  change ∃ g : ElemAbelianSchwartz m n r F, ∀ p, g p = (T f.toSmoothFun).1 (Multiplicative.ofAdd p)
  have hmem : T ∈ Algebra.adjoin ℂ
      (Set.range (partialDerivOp (G := Multiplicative (ElemAbelianModel m n r F)))) := hT
  clear hT; revert f
  induction hmem using Algebra.adjoin_induction with
  | mem T hT =>
    rcases hT with ⟨a, rfl⟩
    intro f
    obtain ⟨⟨v, w⟩, rfl, _⟩ := existsUnique_elemOneParam a
    let gfun : ElemAbelianModel m n r F → ℂ :=
      fun p ↦ (partialDerivOp (elemOneParam (r := r) (F := F) v w) f.toSmoothFun).1
        (Multiplicative.ofAdd p)
    have hlift : ∀ (ν : Fin r → ℤ) (a₀ : F), liftFun gfun ν a₀ =
        (ContinuousLinearMap.apply ℝ ℂ (v, w)) ∘ (fderiv ℝ (f.lift ν a₀)) := fun ν a₀ ↦
      funext fun ⟨x, y⟩ ↦ partialDeriv_elemOneParam f.isSmoothElem v w x y ν a₀
    have hsmooth : IsSmoothElem gfun := fun ν a₀ ↦ by
      rw [hlift ν a₀]
      exact (ContinuousLinearMap.apply ℝ ℂ (v, w)).contDiff.comp
        ((f.contDiff_lift ν a₀).fderiv_right (m := ∞) (mod_cast le_top))
    have hLnorm : ‖ContinuousLinearMap.apply ℝ ℂ (v, w)‖ ≤ ‖(v, w)‖ :=
      (ContinuousLinearMap.apply ℝ ℂ (v, w)).opNorm_le_bound (norm_nonneg _) fun L ↦ by
        rw [ContinuousLinearMap.apply_apply, mul_comm]; exact L.le_opNorm (v, w)
    refine ⟨⟨gfun, hsmooth, fun k N ↦
      ⟨‖(v, w)‖ * seminorm k (N + 1) f, fun x θ ν a₀ j hj ↦ ?_⟩⟩, fun _ ↦ rfl⟩
    rw [hlift ν a₀]
    have h1 := (ContinuousLinearMap.apply ℝ ℂ (v, w)).norm_iteratedFDeriv_comp_left
      (f := fderiv ℝ (f.lift ν a₀)) (x := (x, θ)) (N := ∞) (n := j)
      (((f.contDiff_lift ν a₀).fderiv_right (m := ∞) (mod_cast le_top)).contDiffAt)
      (mod_cast le_top)
    rw [norm_iteratedFDeriv_fderiv] at h1
    have hderiv_le : ‖iteratedFDeriv ℝ j ((ContinuousLinearMap.apply ℝ ℂ (v, w)) ∘
        (fderiv ℝ (f.lift ν a₀))) (x, θ)‖ ≤
        ‖(v, w)‖ * ‖iteratedFDeriv ℝ (j + 1) (f.lift ν a₀) (x, θ)‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _))
    calc (weight x ν) ^ k * ‖iteratedFDeriv ℝ j
            ((ContinuousLinearMap.apply ℝ ℂ (v, w)) ∘ (fderiv ℝ (f.lift ν a₀))) (x, θ)‖
        ≤ (weight x ν) ^ k * (‖(v, w)‖ * ‖iteratedFDeriv ℝ (j + 1) (f.lift ν a₀) (x, θ)‖) :=
          mul_le_mul_of_nonneg_left hderiv_le (pow_nonneg (weight_nonneg x ν) k)
      _ = ‖(v, w)‖ * ((weight x ν) ^ k * ‖iteratedFDeriv ℝ (j + 1) (f.lift ν a₀) (x, θ)‖) := by
          ring
      _ ≤ ‖(v, w)‖ * seminorm k (N + 1) f :=
          mul_le_mul_of_nonneg_left
            (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k (N + 1) (j + 1)
              (Nat.add_le_add_right hj 1) f x θ ν a₀) (norm_nonneg _)
  | algebraMap c =>
    intro f; exact ⟨c • f, fun _ ↦ rfl⟩
  | add T₁ T₂ _ _ ih₁ ih₂ =>
    intro f; obtain ⟨g₁, hg₁⟩ := ih₁ f; obtain ⟨g₂, hg₂⟩ := ih₂ f
    exact ⟨g₁ + g₂, fun p ↦ by simp [hg₁ p, hg₂ p]⟩
  | mul T₁ T₂ _ _ ih₁ ih₂ =>
    intro f; obtain ⟨g₂, hg₂⟩ := ih₂ f; obtain ⟨g₁, hg₁⟩ := ih₁ g₂
    have hg₂_sf : g₂.toSmoothFun = T₂ f.toSmoothFun := Subtype.ext <| funext fun q ↦ by
      rw [toSmoothFun_apply, hg₂, ofAdd_toAdd]
    exact ⟨g₁, fun p ↦ by rw [hg₁ p, hg₂_sf]; rfl⟩

/-- The action of `DiffAlg` on `ElemAbelianSchwartz m n r F`. -/
def diffAlgAct {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] (D : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
    (f : ElemAbelianSchwartz m n r F) : ElemAbelianSchwartz m n r F :=
  (exists_elemAbelianSchwartz_diffAlg D f).choose

/-- Evaluation formula for `diffAlgAct`. -/
@[simp, grind =]
theorem diffAlgAct_apply {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] (D : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
    (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F) :
    diffAlgAct D f p = (D.1 f.toSmoothFun).1 (Multiplicative.ofAdd p) :=
  (exists_elemAbelianSchwartz_diffAlg D f).choose_spec p

/-- Product of first-order directional derivative operators in `DiffAlg` along a `j`-tuple of
vectors in `(Fin m → ℝ) × (Fin n → ℝ)`. -/
def iteratedElemDiffOp {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    {j : ℕ} (u : Fin j → (Fin m → ℝ) × (Fin n → ℝ)) :
    DiffAlg (Multiplicative (ElemAbelianModel m n r F)) :=
  ∏ i : Fin j, partialDerivAlg (elemOneParam (r := r) (F := F) (u i).1 (u i).2)

/-- The operator `iteratedElemDiffOp u` evaluates the `j`-th Fréchet derivative `iteratedFDeriv` of
the fiber lift along the direction tuple `u`. -/
theorem iteratedElemDiffOp_apply {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f)
    {j : ℕ} (u : Fin j → (Fin m → ℝ) × (Fin n → ℝ))
    (x : Fin m → ℝ) (y : Fin n → ℝ) (ν : Fin r → ℤ) (a : F) :
    ((iteratedElemDiffOp (r := r) (F := F) u).1 hf.toSmoothFun).1
        (Multiplicative.ofAdd (x, fun l ↦ (y l : UnitAddCircle), ν, a)) =
      iteratedFDeriv ℝ j (liftFun f ν a) (x, y) u := by
  induction j generalizing x y with
  | zero => simp [iteratedElemDiffOp, iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hprod : iteratedElemDiffOp (r := r) (F := F) u =
        partialDerivAlg (elemOneParam (r := r) (F := F) (u 0).1 (u 0).2) *
          iteratedElemDiffOp (r := r) (F := F) (Fin.tail u) := by
      unfold iteratedElemDiffOp; rw [Fin.prod_univ_succ]; rfl
    let g : ElemAbelianModel m n r F → ℂ := fun p ↦
      ((iteratedElemDiffOp (r := r) (F := F) (Fin.tail u)).1 hf.toSmoothFun).1
        (Multiplicative.ofAdd p)
    have hg : IsSmoothElem g := hf.diffAlg (iteratedElemDiffOp (r := r) (F := F) (Fin.tail u))
    have hg_eq : ((iteratedElemDiffOp (r := r) (F := F) (Fin.tail u)).1 hf.toSmoothFun).1 =
        g ∘ Multiplicative.toAdd := funext fun q ↦ by simp [g]
    have hlift_g : liftFun g ν a = fun p ↦ iteratedFDeriv ℝ j (liftFun f ν a) p (Fin.tail u) :=
      funext fun ⟨x', y'⟩ ↦ ih (Fin.tail u) x' y'
    rw [hprod]
    change partialDeriv (elemOneParam (r := r) (F := F) (u 0).1 (u 0).2)
        ((iteratedElemDiffOp (r := r) (F := F) (Fin.tail u)).1 hf.toSmoothFun).1
        (Multiplicative.ofAdd (x, fun l ↦ (y l : UnitAddCircle), ν, a)) = _
    rw [hg_eq, partialDeriv_elemOneParam hg (u 0).1 (u 0).2 x y ν a, hlift_g]
    have hdiff := (hf ν a).differentiable_iteratedFDeriv (m := j)
      (by exact_mod_cast WithTop.coe_lt_top j) (x, y)
    exact (hdiff.iteratedFDeriv_succ_apply_left' (m := u)).symm

/-- Standard basis vectors of `(Fin m → ℝ) × (Fin n → ℝ)` indexed by `Fin m ⊕ Fin n`. -/
@[expose] def elemStdBasis {m n : ℕ} : Fin m ⊕ Fin n → (Fin m → ℝ) × (Fin n → ℝ)
  | Sum.inl i => (Pi.single i (1 : ℝ), 0)
  | Sum.inr j => (0, Pi.single j (1 : ℝ))

private def elemCoord {m n : ℕ} (e : Fin m ⊕ Fin n) (p : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  match e with
  | Sum.inl i => p.1 i
  | Sum.inr j => p.2 j

private theorem eq_sum_elemCoord_smul_elemStdBasis {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p = ∑ e : Fin m ⊕ Fin n, elemCoord e p • elemStdBasis e := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp [Fintype.sum_sum_type, elemCoord, elemStdBasis, Prod.fst_sum, Finset.sum_apply,
      Pi.single_apply]
  · simp [Fintype.sum_sum_type, elemCoord, elemStdBasis, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply]

private theorem abs_elemCoord_le_norm {m n : ℕ} (e : Fin m ⊕ Fin n)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) : |elemCoord e p| ≤ ‖p‖ := by
  cases e with
  | inl i => exact (norm_le_pi_norm p.1 i).trans (norm_fst_le p)
  | inr j => exact (norm_le_pi_norm p.2 j).trans (norm_snd_le p)

/-- Operator norm bound for `iteratedFDeriv` on `(Fin m → ℝ) × (Fin n → ℝ)` in terms of evaluations
on tuples of standard basis vectors `elemStdBasis`. -/
theorem norm_iteratedFDeriv_le_sum_elemStdBasis {m n r : ℕ} {F : Type*}
    (f : ElemAbelianModel m n r F → ℂ) (ν : Fin r → ℤ) (a : F)
    (j : ℕ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, y)‖ ≤
      ∑ u : Fin j → Fin m ⊕ Fin n,
        ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, y) (elemStdBasis ∘ u)‖ := by
  set M := iteratedFDeriv ℝ j (liftFun f ν a) (x, y)
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = fun k ↦ ∑ e ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)),
      elemCoord e (v k) • elemStdBasis e :=
    funext fun k ↦ eq_sum_elemCoord_smul_elemStdBasis (v k)
  conv_lhs => rw [hv]
  rw [M.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin j ↦ (Finset.univ : Finset (Fin m ⊕ Fin n))) =
      Finset.univ := by ext u; simp
  rw [hpi]
  calc ‖∑ u : Fin j → Fin m ⊕ Fin n, M (fun k ↦ elemCoord (u k) (v k) • elemStdBasis (u k))‖
      ≤ ∑ u : Fin j → Fin m ⊕ Fin n, ‖M (fun k ↦ elemCoord (u k) (v k) • elemStdBasis (u k))‖ :=
        norm_sum_le _ _
    _ = ∑ u : Fin j → Fin m ⊕ Fin n,
          (∏ k : Fin j, |elemCoord (u k) (v k)|) * ‖M (elemStdBasis ∘ u)‖ :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]; rfl
    _ ≤ ∑ u : Fin j → Fin m ⊕ Fin n, (∏ k : Fin j, ‖v k‖) * ‖M (elemStdBasis ∘ u)‖ :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀
            (f := fun k : Fin j ↦ |elemCoord (u k) (v k)|)
            (g := fun k : Fin j ↦ ‖v k‖)
            (fun k _ ↦ abs_nonneg (elemCoord (u k) (v k)))
            fun k _ ↦ abs_elemCoord_le_norm (u k) (v k)) (norm_nonneg _)
    _ = (∑ u : Fin j → Fin m ⊕ Fin n, ‖M (elemStdBasis ∘ u)‖) * ∏ k : Fin j, ‖v k‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

end SmoothAndOneParam

/-! ### Section 2: Continuous Real Homomorphisms and Dual Symbols -/

section RealHomsAndDualSymbols

private theorem abs_sum_mul_le {d : ℕ} (c x : Fin d → ℝ) :
    |∑ i : Fin d, c i * x i| ≤ (∑ i : Fin d, |c i|) * ‖x‖ :=
  calc |∑ i : Fin d, c i * x i|
      ≤ ∑ i : Fin d, |c i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |c i| * |x i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |c i| * ‖x‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    _ = (∑ i : Fin d, |c i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Classification of continuous real homomorphisms on `Multiplicative (ElemAbelianModel m n r F)`:
every such homomorphism vanishes on the compact factors `UnitAddTorus (Fin n)` and `F`, and is
linear in the Euclidean and discrete lattice coordinates. -/
theorem exists_coeffs_hom_real {m n r : ℕ} {F : Type*} [AddCommGroup F] [Finite F]
    [TopologicalSpace F]
    (φ : Multiplicative (ElemAbelianModel m n r F) →ₜ* Multiplicative ℝ) :
    ∃ (c : Fin m → ℝ) (d : Fin r → ℝ), ∀ p : ElemAbelianModel m n r F,
      Multiplicative.toAdd (φ (Multiplicative.ofAdd p)) =
        (∑ i : Fin m, c i * p.1 i) + (∑ l : Fin r, d l * (p.2.2.1 l : ℝ)) := by
  let g : ElemAbelianModel m n r F → ℝ := fun p ↦ Multiplicative.toAdd (φ (Multiplicative.ofAdd p))
  have hg_cont : Continuous g := continuous_toAdd.comp ((map_continuous φ).comp continuous_ofAdd)
  have hg_add : ∀ p q : ElemAbelianModel m n r F, g (p + q) = g p + g q := fun p q ↦ by
    simp only [g, ofAdd_add, _root_.map_mul, toAdd_mul]
  let gHom : ElemAbelianModel m n r F →+ ℝ := AddMonoidHom.mk' g hg_add
  have htor : ∀ θ : UnitAddTorus (Fin n), g (0, θ, 0, 0) = 0 := fun θ ↦ by
    have _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let ψ : Multiplicative (UnitAddTorus (Fin n)) →ₜ* Multiplicative ℝ :=
      { toFun := fun z ↦ φ (Multiplicative.ofAdd (0, Multiplicative.toAdd z, 0, 0))
        map_one' := _root_.map_one φ
        map_mul' := fun z₁ z₂ ↦ by
          have hadd : ((0 : Fin m → ℝ), Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂,
              (0 : Fin r → ℤ), (0 : F)) =
              (0, Multiplicative.toAdd z₁, 0, 0) + (0, Multiplicative.toAdd z₂, 0, 0) := by simp
          simp only [toAdd_mul, hadd, ofAdd_add, _root_.map_mul]
        continuous_toFun := (map_continuous φ).comp <| continuous_ofAdd.comp <|
          continuous_const.prodMk <| continuous_toAdd.prodMk <|
            continuous_const.prodMk continuous_const }
    have h1 : ψ (Multiplicative.ofAdd θ) = 1 :=
      DFunLike.congr_fun (hom_real_eq_one_of_compact ψ) (Multiplicative.ofAdd θ)
    exact (congrArg Multiplicative.toAdd h1).trans toAdd_one
  have hfin : ∀ a : F, g (0, 0, 0, a) = 0 := fun a ↦ by
    let ψ : Multiplicative F →ₜ* Multiplicative ℝ :=
      { toFun := fun z ↦ φ (Multiplicative.ofAdd (0, 0, 0, Multiplicative.toAdd z))
        map_one' := _root_.map_one φ
        map_mul' := fun z₁ z₂ ↦ by
          have hadd : ((0 : Fin m → ℝ), (0 : UnitAddTorus (Fin n)), (0 : Fin r → ℤ),
              Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) =
              (0, 0, 0, Multiplicative.toAdd z₁) + (0, 0, 0, Multiplicative.toAdd z₂) := by simp
          simp only [toAdd_mul, hadd, ofAdd_add, _root_.map_mul]
        continuous_toFun := (map_continuous φ).comp <| continuous_ofAdd.comp <|
          continuous_const.prodMk <| continuous_const.prodMk <|
            continuous_const.prodMk continuous_toAdd }
    have h1 : ψ (Multiplicative.ofAdd a) = 1 :=
      DFunLike.congr_fun (hom_real_eq_one_of_compact ψ) (Multiplicative.ofAdd a)
    exact (congrArg Multiplicative.toAdd h1).trans toAdd_one
  let c : Fin m → ℝ := fun i ↦ g (Pi.single i (1 : ℝ), 0, 0, 0)
  let d : Fin r → ℝ := fun l ↦ g (0, 0, Pi.single l (1 : ℤ), 0)
  have hx_part : ∀ x : Fin m → ℝ, g (x, 0, 0, 0) = ∑ i : Fin m, c i * x i := fun x ↦ by
    have hdec : (x, (0 : UnitAddTorus (Fin n)), (0 : Fin r → ℤ), (0 : F)) =
        ∑ i : Fin m, ((Pi.single i (x i) : Fin m → ℝ),
          (0 : UnitAddTorus (Fin n)), (0 : Fin r → ℤ), (0 : F)) := by
      refine Prod.ext (funext fun j ↦ by
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]) (by simp [Prod.snd_sum])
    have hsum : g (x, 0, 0, 0) = ∑ i : Fin m, g (Pi.single i (x i), 0, 0, 0) := by
      calc g (x, 0, 0, 0) = gHom (∑ i : Fin m, (Pi.single i (x i), 0, 0, 0)) := by rw [← hdec]; rfl
        _ = ∑ i : Fin m, g (Pi.single i (x i), 0, 0, 0) := map_sum gHom _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ψ : ℝ →+ ℝ := AddMonoidHom.mk' (fun t ↦ g ((Pi.single i t : Fin m → ℝ), 0, 0, 0))
      fun s t ↦ by
        have hadd : ((Pi.single i (s + t) : Fin m → ℝ),
            (0 : UnitAddTorus (Fin n)), (0 : Fin r → ℤ), (0 : F)) =
            ((Pi.single i s : Fin m → ℝ), 0, 0, 0) + ((Pi.single i t : Fin m → ℝ), 0, 0, 0) := by
          simp [Pi.single_add]
        rw [hadd, hg_add]
    have hψ_cont : Continuous ψ := hg_cont.comp <| (continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have heq : (fun t : ℝ ↦ (Pi.single j t : Fin m → ℝ) j) = id := funext fun _ ↦ by simp
        rw [heq]; exact continuous_id
      · have heq : (fun t : ℝ ↦ (Pi.single i t : Fin m → ℝ) j) = fun _ ↦ 0 :=
          funext fun _ ↦ Pi.single_eq_of_ne hj _
        rw [heq]; exact continuous_const).prodMk continuous_const
    simpa [ψ, c, smul_eq_mul, mul_comm] using map_real_smul ψ hψ_cont (x i) (1 : ℝ)
  have hν_part : ∀ ν : Fin r → ℤ, g (0, 0, ν, 0) = ∑ l : Fin r, d l * (ν l : ℝ) := fun ν ↦ by
    have hdec : ((0 : Fin m → ℝ), (0 : UnitAddTorus (Fin n)), ν, (0 : F)) =
        ∑ l : Fin r, ((0 : Fin m → ℝ), (0 : UnitAddTorus (Fin n)),
          (Pi.single l (ν l) : Fin r → ℤ), (0 : F)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.snd_sum, Prod.fst_sum]) ?_)
      exact Prod.ext (funext fun j ↦ by
        simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
        (by simp [Prod.snd_sum])
    have hsum : g (0, 0, ν, 0) = ∑ l : Fin r, g (0, 0, Pi.single l (ν l), 0) := by
      calc g (0, 0, ν, 0) = gHom (∑ l : Fin r, (0, 0, Pi.single l (ν l), 0)) := by rw [← hdec]; rfl
        _ = ∑ l : Fin r, g (0, 0, Pi.single l (ν l), 0) := map_sum gHom _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let ψ : ℤ →+ ℝ := AddMonoidHom.mk' (fun k ↦ g (0, 0, (Pi.single l k : Fin r → ℤ), 0))
      fun k₁ k₂ ↦ by
        have hadd : ((0 : Fin m → ℝ), (0 : UnitAddTorus (Fin n)),
            (Pi.single l (k₁ + k₂) : Fin r → ℤ), (0 : F)) =
            (0, 0, (Pi.single l k₁ : Fin r → ℤ), 0) + (0, 0, (Pi.single l k₂ : Fin r → ℤ), 0) := by
          simp [Pi.single_add]
        rw [hadd, hg_add]
    have hz : ψ (ν l) = (ν l) • ψ 1 := by simpa using map_zsmul ψ (ν l) (1 : ℤ)
    simpa [ψ, d, zsmul_eq_mul, mul_comm] using hz
  refine ⟨c, d, fun ⟨x, θ, ν, a⟩ ↦ ?_⟩
  change g (x, θ, ν, a) = (∑ i : Fin m, c i * x i) + (∑ l : Fin r, d l * (ν l : ℝ))
  have hsplit : (x, θ, ν, a) =
      (x, 0, 0, 0) + ((0, θ, 0, 0) + ((0, 0, ν, 0) + (0, 0, 0, a))) := by simp
  conv_lhs => rw [hsplit]
  rw [hg_add, hg_add, hg_add, hx_part x, htor θ, hν_part ν, hfin a, zero_add, add_zero]

private lemma exists_bound_symbol_bidualHom_of_gen
    {H : Type*} [CommGroup H] [TopologicalSpace H] [WeaklyLocallyCompactSpace H]
    (w : H → ℝ) (hw : ∀ x, 1 ≤ w x)
    (hgen : ∀ a : OneParamSubgroup (PontryaginDual H),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H, ‖symbol (partialDerivAlg a) (bidualHom H x)‖ ≤ C * w x)
    (D₂ : DiffAlg (PontryaginDual H)) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H, ‖symbol D₂ (bidualHom H x)‖ ≤ C * (w x) ^ k := by
  rcases D₂ with ⟨T, hT⟩
  change ∃ k C, 0 ≤ C ∧ ∀ x : H, ‖(T (charSmoothFun (bidualHom H x))).1 1‖ ≤ C * (w x) ^ k
  induction hT using Algebra.adjoin_induction with
  | mem T hT =>
    rcases hT with ⟨a, rfl⟩
    obtain ⟨C, hC, hb⟩ := hgen a
    refine ⟨1, C, hC, fun x ↦ ?_⟩
    have hx := hb x
    rw [symbol_apply, coe_partialDerivAlg] at hx
    simpa only [pow_one] using hx
  | algebraMap z =>
    refine ⟨0, ‖z‖, norm_nonneg z, fun x ↦ ?_⟩
    have hz : ((algebraMap ℂ (Module.End ℂ (SmoothFun (PontryaginDual H))) z)
        (charSmoothFun (bidualHom H x))).1 1 = z := by
      change (z • charSmoothFun (bidualHom H x)).1 1 = z; simp
    rw [hz, pow_zero, mul_one]
  | add T₁ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, C₁, hC₁, hb₁⟩ := ih₁; obtain ⟨k₂, C₂, hC₂, hb₂⟩ := ih₂
    refine ⟨max k₁ k₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    have hp1 : (w x) ^ k₁ ≤ (w x) ^ max k₁ k₂ := pow_le_pow_right₀ (hw x) (le_max_left k₁ k₂)
    have hp2 : (w x) ^ k₂ ≤ (w x) ^ max k₁ k₂ := pow_le_pow_right₀ (hw x) (le_max_right k₁ k₂)
    calc ‖(T₁ (charSmoothFun (bidualHom H x))).1 1 + (T₂ (charSmoothFun (bidualHom H x))).1 1‖
        ≤ ‖(T₁ (charSmoothFun (bidualHom H x))).1 1‖ +
            ‖(T₂ (charSmoothFun (bidualHom H x))).1 1‖ := norm_add_le _ _
      _ ≤ C₁ * (w x) ^ k₁ + C₂ * (w x) ^ k₂ := add_le_add (hb₁ x) (hb₂ x)
      _ ≤ C₁ * (w x) ^ max k₁ k₂ + C₂ * (w x) ^ max k₁ k₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hC₁) (mul_le_mul_of_nonneg_left hp2 hC₂)
      _ = (C₁ + C₂) * (w x) ^ max k₁ k₂ := (add_mul _ _ _).symm
  | mul T₁ T₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨k₁, C₁, hC₁, hb₁⟩ := ih₁; obtain ⟨k₂, C₂, hC₂, hb₂⟩ := ih₂
    refine ⟨k₁ + k₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    have hmul : ((T₁ * T₂) (charSmoothFun (bidualHom H x))).1 1 =
        (T₁ (charSmoothFun (bidualHom H x))).1 1 * (T₂ (charSmoothFun (bidualHom H x))).1 1 :=
      congrFun (symbol.map_mul ⟨T₁, h₁⟩ ⟨T₂, h₂⟩) (bidualHom H x)
    rw [hmul, norm_mul]
    calc ‖(T₁ (charSmoothFun (bidualHom H x))).1 1‖ * ‖(T₂ (charSmoothFun (bidualHom H x))).1 1‖
        ≤ (C₁ * (w x) ^ k₁) * (C₂ * (w x) ^ k₂) :=
          mul_le_mul (hb₁ x) (hb₂ x) (norm_nonneg _)
            (mul_nonneg hC₁ (pow_nonneg (zero_le_one.trans (hw x)) _))
      _ = (C₁ * C₂) * (w x) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Polynomial upper bound for dual symbols `symbol D₂ ∘ bidualHom` in terms of `weight`. -/
theorem exists_bound_symbol_bidualHom {m n r : ℕ} {F : Type*} [AddCommGroup F] [Finite F]
    [TopologicalSpace F]
    (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F)))) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ElemAbelianModel m n r F,
      ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) (Multiplicative.ofAdd p))‖ ≤
        C * (weight p.1 p.2.2.1) ^ k := by
  let G := Multiplicative (ElemAbelianModel m n r F)
  let w : G → ℝ := fun g ↦ weight (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2.2.1
  have hw : ∀ g : G, 1 ≤ w g := fun g ↦ one_le_weight _ _
  have hgen : ∀ a : OneParamSubgroup (PontryaginDual G),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖symbol (partialDerivAlg a) (bidualHom G g)‖ ≤ C * w g := by
    intro a
    let φ : G →ₜ* Multiplicative ℝ := (toRealHom a).comp (bidualHom G)
    obtain ⟨c, d, hcd⟩ := exists_coeffs_hom_real φ
    refine ⟨2 * π * ((∑ i : Fin m, |c i|) + (∑ l : Fin r, |d l|)), by positivity, fun g ↦ ?_⟩
    set p : ElemAbelianModel m n r F := Multiplicative.toAdd g
    set s : ℝ := (∑ i : Fin m, c i * p.1 i) + (∑ l : Fin r, d l * (p.2.2.1 l : ℝ))
    have hsym : symbol (partialDerivAlg a) (bidualHom G g) = 2 * π * I * (s : ℂ) := by
      rw [symbol_partialDerivAlg]; congr 2
      have hcd' : Multiplicative.toAdd (toRealHom a (bidualHom G (Multiplicative.ofAdd p))) = s :=
        hcd p
      simpa [p, ofAdd_toAdd] using hcd'
    rw [hsym, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hw1 : ‖p.1‖ ≤ w g := by
      change ‖p.1‖ ≤ weight p.1 p.2.2.1
      rw [weight_def]; linarith [norm_nonneg (fun l : Fin r ↦ (p.2.2.1 l : ℝ))]
    have hw2 : ‖fun l : Fin r ↦ (p.2.2.1 l : ℝ)‖ ≤ w g := by
      change ‖fun l : Fin r ↦ (p.2.2.1 l : ℝ)‖ ≤ weight p.1 p.2.2.1
      rw [weight_def]; linarith [norm_nonneg p.1]
    have hsc : 0 ≤ ∑ i : Fin m, |c i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsd : 0 ≤ ∑ l : Fin r, |d l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have habs : |s| ≤ ((∑ i : Fin m, |c i|) + (∑ l : Fin r, |d l|)) * w g := by
      calc |s|
          ≤ |∑ i : Fin m, c i * p.1 i| + |∑ l : Fin r, d l * (p.2.2.1 l : ℝ)| := abs_add_le _ _
        _ ≤ (∑ i : Fin m, |c i|) * ‖p.1‖ +
            (∑ l : Fin r, |d l|) * ‖fun l : Fin r ↦ (p.2.2.1 l : ℝ)‖ :=
            add_le_add (abs_sum_mul_le c p.1) (abs_sum_mul_le d fun l ↦ (p.2.2.1 l : ℝ))
        _ ≤ (∑ i : Fin m, |c i|) * w g + (∑ l : Fin r, |d l|) * w g :=
            add_le_add (mul_le_mul_of_nonneg_left hw1 hsc) (mul_le_mul_of_nonneg_left hw2 hsd)
        _ = ((∑ i : Fin m, |c i|) + (∑ l : Fin r, |d l|)) * w g := (add_mul _ _ _).symm
    calc 2 * π * |s|
        ≤ 2 * π * (((∑ i : Fin m, |c i|) + (∑ l : Fin r, |d l|)) * w g) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 2 * π * ((∑ i : Fin m, |c i|) + (∑ l : Fin r, |d l|)) * w g := by ring
  obtain ⟨k, C, hC, hb⟩ := exists_bound_symbol_bidualHom_of_gen w hw hgen D₂
  exact ⟨k, C, hC, fun p ↦ hb (Multiplicative.ofAdd p)⟩

/-- On any Hausdorff locally compact abelian group `H`, every continuous real homomorphism
`φ : H →ₜ* Multiplicative ℝ` is realized as the dual symbol `symbol D ∘ bidualHom H` of some
`D : DiffAlg (PontryaginDual H)`. -/
theorem exists_dualDiffAlg_symbol_eq_of_realHom {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (φ : H →ₜ* Multiplicative ℝ) :
    ∃ D : DiffAlg (PontryaginDual H), ∀ h : H,
      symbol D (bidualHom H h) = ((Multiplicative.toAdd (φ h) : ℝ) : ℂ) := by
  let e : H ≃ₜ* PontryaginDual (PontryaginDual H) := pontryaginDualityEquiv H
  let ψ : PontryaginDual (PontryaginDual H) →ₜ* Multiplicative ℝ :=
    φ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  let D₀ : DiffOp1 (PontryaginDual H) :=
    (sigmaLinearEquiv (PontryaginDual H)).symm (Additive.ofMul ψ)
  have hσ : sigmaMap D₀ = ψ := Additive.ofMul.injective <| by
    have happ := (sigmaLinearEquiv (PontryaginDual H)).apply_symm_apply (Additive.ofMul ψ)
    change sigmaLinearEquiv (PontryaginDual H) D₀ = Additive.ofMul ψ at happ
    rw [sigmaLinearEquiv_apply] at happ
    exact happ
  refine ⟨((2 * (π : ℂ) * I)⁻¹) • diffOp1ToAlg D₀, fun h ↦ ?_⟩
  have hne : (2 * (π : ℂ) * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  change (2 * (π : ℂ) * I)⁻¹ * symbol (diffOp1ToAlg D₀) (bidualHom H h) = _
  rw [symbol_diffOp1ToAlg_eq_two_pi_I_mul_sigmaMap, hσ]
  have hψ : ψ (bidualHom H h) = φ h := by
    change φ (e.symm (bidualHom H h)) = φ h; rw [pontryaginDualityEquiv_symm_apply_bidualHom]
  rw [hψ, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Each Euclidean coordinate projection `p ↦ (p.1 i : ℂ)` is realized as a dual symbol
`symbol D ∘ bidualHom`. -/
theorem exists_dualDiffAlg_symbol_realCoord {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] (i : Fin m) :
    ∃ D : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F))),
      ∀ p : ElemAbelianModel m n r F,
        symbol D (bidualHom (Multiplicative (ElemAbelianModel m n r F)) (Multiplicative.ofAdd p)) =
          (p.1 i : ℂ) := by
  let φ : Multiplicative (ElemAbelianModel m n r F) →ₜ* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((Multiplicative.toAdd g).1 i)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_toAdd)) }
  obtain ⟨D, hD⟩ := exists_dualDiffAlg_symbol_eq_of_realHom φ
  refine ⟨D, fun p ↦ ?_⟩
  have hp := hD (Multiplicative.ofAdd p)
  change symbol D (bidualHom (Multiplicative (ElemAbelianModel m n r F)) (Multiplicative.ofAdd p)) =
    ((p.1 i : ℝ) : ℂ) at hp
  exact hp

/-- Each discrete lattice coordinate projection `p ↦ (p.2.2.1 l : ℂ)` is realized as a dual symbol
`symbol D ∘ bidualHom`. -/
theorem exists_dualDiffAlg_symbol_intCoord {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] (l : Fin r) :
    ∃ D : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F))),
      ∀ p : ElemAbelianModel m n r F,
        symbol D (bidualHom (Multiplicative (ElemAbelianModel m n r F)) (Multiplicative.ofAdd p)) =
          (p.2.2.1 l : ℂ) := by
  let φ : Multiplicative (ElemAbelianModel m n r F) →ₜ* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((Multiplicative.toAdd g).2.2.1 l : ℝ)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp
        (continuous_of_discreteTopology.comp
          ((continuous_apply l).comp
            (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_toAdd))))) }
  obtain ⟨D, hD⟩ := exists_dualDiffAlg_symbol_eq_of_realHom φ
  refine ⟨D, fun p ↦ ?_⟩
  have hp := hD (Multiplicative.ofAdd p)
  change symbol D (bidualHom (Multiplicative (ElemAbelianModel m n r F)) (Multiplicative.ofAdd p)) =
    ((p.2.2.1 l : ℝ) : ℂ) at hp
  exact hp

private theorem pi_norm_pow_le_sum_abs_pow {d : ℕ} (x : Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ‖x‖ ^ k ≤ ∑ i : Fin d, |x i| ^ k := by
  by_cases hd : d = 0
  · subst hd
    rw [Subsingleton.elim x 0, norm_zero, zero_pow (Nat.ne_of_gt hk)]; simp
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d)) hne
      (fun i ↦ ‖x i‖₊)
    have hnx : ‖x‖ = |x i₀| := by
      rw [Pi.norm_def, hi₀, coe_nnNorm, Real.norm_eq_abs]
    rw [hnx]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (x i)) k) (Finset.mem_univ i₀)

/-- Polynomial domination of `(weight x ν) ^ k` by coordinate powers `1 + ∑ |x_i|^k + ∑ |ν_l|^k`. -/
theorem weight_pow_le_three_pow_mul {m r : ℕ} (x : Fin m → ℝ) (ν : Fin r → ℤ) (k : ℕ) :
    (weight x ν) ^ k ≤
      (3 : ℝ) ^ k * (1 + (∑ i : Fin m, |x i| ^ k) + (∑ l : Fin r, |(ν l : ℝ)| ^ k)) := by
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]
  | succ k =>
    set a : ℝ := ‖x‖; set b : ℝ := ‖fun l : Fin r ↦ (ν l : ℝ)‖; set M : ℝ := max 1 (max a b)
    have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := norm_nonneg _
    have hw_le : weight x ν ≤ 3 * M := by
      have h1 : (1 : ℝ) ≤ M := le_max_left 1 _
      have h2 : a ≤ M := (le_max_left a b).trans (le_max_right 1 _)
      have h3 : b ≤ M := (le_max_right a b).trans (le_max_right 1 _)
      rw [weight_def]; linarith
    have hM_pow : M ^ (k + 1) ≤ 1 + a ^ (k + 1) + b ^ (k + 1) := by
      rcases le_total 1 (max a b) with h1 | h1
      · rw [show M = max a b from max_eq_right h1]
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; linarith [pow_nonneg ha (k + 1)]
        · rw [max_eq_left hab]; linarith [pow_nonneg hb (k + 1)]
      · rw [show M = 1 from max_eq_left h1, one_pow]
        linarith [pow_nonneg ha (k + 1), pow_nonneg hb (k + 1)]
    have ha_sum := pi_norm_pow_le_sum_abs_pow x (Nat.succ_pos k)
    have hb_sum := pi_norm_pow_le_sum_abs_pow (fun l : Fin r ↦ (ν l : ℝ)) (Nat.succ_pos k)
    rw [Nat.succ_eq_add_one] at ha_sum hb_sum
    calc (weight x ν) ^ (k + 1)
        ≤ (3 * M) ^ (k + 1) := pow_le_pow_left₀ (weight_nonneg x ν) hw_le (k + 1)
      _ = (3 : ℝ) ^ (k + 1) * M ^ (k + 1) := mul_pow 3 M (k + 1)
      _ ≤ (3 : ℝ) ^ (k + 1) * (1 + a ^ (k + 1) + b ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hM_pow (by positivity)
      _ ≤ (3 : ℝ) ^ (k + 1) *
            (1 + (∑ i : Fin m, |x i| ^ (k + 1)) + (∑ l : Fin r, |(ν l : ℝ)| ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RealHomsAndDualSymbols

/-! ### Section 3: Coordinate-Free Characterization and Functorial Transport -/

section CoordinateFreeCharacterization

private theorem bounded_symbol_mul_diff_of_schwartz {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f)
    (φ : ElemAbelianSchwartz m n r F) (hφ : ∀ p, φ p = f p)
    (D₁ : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
    (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F)))) :
    Continuous
        (fun g : Multiplicative (ElemAbelianModel m n r F) ↦
          symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
            (D₁.1 hf.toSmoothFun).1 g) ∧
      ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel m n r F),
        ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
          (D₁.1 hf.toSmoothFun).1 g‖ ≤ C := by
  let G := Multiplicative (ElemAbelianModel m n r F)
  have hsf : hf.toSmoothFun = φ.toSmoothFun := Subtype.ext <| funext fun g ↦
    (hφ (Multiplicative.toAdd g)).symm
  let ψ : ElemAbelianSchwartz m n r F := diffAlgAct D₁ φ
  have hψ_eq : ∀ g : G, (D₁.1 hf.toSmoothFun).1 g = ψ (Multiplicative.toAdd g) := fun g ↦ by
    rw [hsf]; simp [ψ, diffAlgAct_apply]
  refine ⟨?_, ?_⟩
  · have hfun : (fun g : G ↦ symbol D₂ (bidualHom G g) * (D₁.1 hf.toSmoothFun).1 g) =
        fun g : G ↦ symbol D₂ (bidualHom G g) * ψ (Multiplicative.toAdd g) :=
      funext fun g ↦ by rw [hψ_eq g]
    rw [hfun]
    exact ((continuous_symbol D₂).comp (map_continuous (bidualHom G))).mul
      (ψ.continuous.comp continuous_toAdd)
  · obtain ⟨k, C, hC, hsym⟩ := exists_bound_symbol_bidualHom D₂
    refine ⟨C * seminorm k 0 ψ, fun g ↦ ?_⟩
    set p : ElemAbelianModel m n r F := Multiplicative.toAdd g
    have hg : g = Multiplicative.ofAdd p := (ofAdd_toAdd g).symm
    rw [hψ_eq g, hg, norm_mul]
    calc ‖symbol D₂ (bidualHom G (Multiplicative.ofAdd p))‖ * ‖ψ p‖
        ≤ (C * (weight p.1 p.2.2.1) ^ k) * ‖ψ p‖ :=
          mul_le_mul_of_nonneg_right (hsym p) (norm_nonneg _)
      _ = C * ((weight p.1 p.2.2.1) ^ k * ‖ψ p‖) := by ring
      _ ≤ C * seminorm k 0 ψ :=
          mul_le_mul_of_nonneg_left
            (weight_pow_mul_norm_apply_le_seminorm k 0 ψ p.1 p.2.1 p.2.2.1 p.2.2.2) hC

private theorem schwartz_of_bounded_symbol_mul_diff_dir {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f)
    (Dx : Fin m → DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F))))
    (hDx : ∀ (i : Fin m) (p : ElemAbelianModel m n r F),
      symbol (Dx i) (bidualHom (Multiplicative (ElemAbelianModel m n r F))
        (Multiplicative.ofAdd p)) = (p.1 i : ℂ))
    (Dν : Fin r → DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F))))
    (hDν : ∀ (l : Fin r) (p : ElemAbelianModel m n r F),
      symbol (Dν l) (bidualHom (Multiplicative (ElemAbelianModel m n r F))
        (Multiplicative.ofAdd p)) = (p.2.2.1 l : ℂ))
    (hbd : ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
      (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F)))),
      ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel m n r F),
        ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
          (D₁.1 hf.toSmoothFun).1 g‖ ≤ C)
    (k j : ℕ) (u : Fin j → Fin m ⊕ Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Fin m → ℝ) (θ : Fin n → ℝ) (ν : Fin r → ℤ) (a : F),
      (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ) (elemStdBasis ∘ u)‖ ≤ B := by
  let G := Multiplicative (ElemAbelianModel m n r F)
  let D₁ : DiffAlg G := iteratedElemDiffOp (r := r) (F := F) (elemStdBasis ∘ u)
  obtain ⟨C₀, hC₀⟩ := hbd D₁ 1
  choose Cx hCx using fun i : Fin m ↦ hbd D₁ (Dx i ^ k)
  choose Cν hCν using fun l : Fin r ↦ hbd D₁ (Dν l ^ k)
  let B₀ : ℝ := max C₀ 0
  let Bx : ℝ := ∑ i : Fin m, max (Cx i) 0
  let Bν : ℝ := ∑ l : Fin r, max (Cν l) 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hBx : 0 ≤ Bx := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hBν : 0 ≤ Bν := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨(3 : ℝ) ^ k * (B₀ + Bx + Bν), mul_nonneg (by positivity) (by linarith),
    fun x θ ν a ↦ ?_⟩
  let p : ElemAbelianModel m n r F := (x, fun l ↦ (θ l : UnitAddCircle), ν, a)
  let g : G := Multiplicative.ofAdd p
  have heval : (D₁.1 hf.toSmoothFun).1 g =
      iteratedFDeriv ℝ j (liftFun f ν a) (x, θ) (elemStdBasis ∘ u) :=
    iteratedElemDiffOp_apply hf (elemStdBasis ∘ u) x θ ν a
  have h0_le : ‖(D₁.1 hf.toSmoothFun).1 g‖ ≤ B₀ := by
    have h1 := hC₀ g
    rw [_root_.map_one] at h1
    change ‖(1 : ℂ) * (D₁.1 hf.toSmoothFun).1 g‖ ≤ C₀ at h1
    rw [one_mul] at h1
    exact h1.trans (le_max_left _ _)
  have hx_le : ∀ i : Fin m, |x i| ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖ ≤ max (Cx i) 0 := fun i ↦ by
    have h1 := hCx i g
    rw [map_pow] at h1
    change ‖(symbol (Dx i) (bidualHom G g)) ^ k * (D₁.1 hf.toSmoothFun).1 g‖ ≤ Cx i at h1
    rw [hDx i p, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hν_le : ∀ l : Fin r,
      |(ν l : ℝ)| ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖ ≤ max (Cν l) 0 := fun l ↦ by
    have h1 := hCν l g
    rw [map_pow] at h1
    change ‖(symbol (Dν l) (bidualHom G g)) ^ k * (D₁.1 hf.toSmoothFun).1 g‖ ≤ Cν l at h1
    rw [hDν l p, norm_mul, norm_pow, Complex.norm_intCast] at h1
    change |(ν l : ℝ)| ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖ ≤ Cν l at h1
    exact h1.trans (le_max_left _ _)
  rw [← heval]
  calc (weight x ν) ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖
      ≤ ((3 : ℝ) ^ k * (1 + (∑ i : Fin m, |x i| ^ k) + (∑ l : Fin r, |(ν l : ℝ)| ^ k))) *
          ‖(D₁.1 hf.toSmoothFun).1 g‖ :=
        mul_le_mul_of_nonneg_right (weight_pow_le_three_pow_mul x ν k) (norm_nonneg _)
    _ = (3 : ℝ) ^ k *
          (‖(D₁.1 hf.toSmoothFun).1 g‖ +
            (∑ i : Fin m, |x i| ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖) +
            (∑ l : Fin r, |(ν l : ℝ)| ^ k * ‖(D₁.1 hf.toSmoothFun).1 g‖)) := by
        rw [mul_assoc, add_mul, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (3 : ℝ) ^ k * (B₀ + Bx + Bν) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h0_le (Finset.sum_le_sum fun i _ ↦ hx_le i))
          (Finset.sum_le_sum fun l _ ↦ hν_le l)) (by positivity)

/-- **Coordinate-Free Characterization on `ElemAbelianModel`**: a fiberwise `C^∞` function `f`
belongs to `ElemAbelianSchwartz m n r F` if and only if for every
`(D₁, D₂) ∈ DiffAlg G × DiffAlg (PontryaginDual G)`, the product
`g ↦ symbol D₂ (bidualHom G g) * (D₁ f) g` is continuous and globally bounded. -/
theorem exists_elemAbelianSchwartz_iff_bounded_symbol_mul_diff {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) :
    (∃ φ : ElemAbelianSchwartz m n r F, ∀ p, φ p = f p) ↔
      ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
        (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F)))),
        Continuous
            (fun g : Multiplicative (ElemAbelianModel m n r F) ↦
              symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
                (D₁.1 hf.toSmoothFun).1 g) ∧
          ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel m n r F),
            ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
              (D₁.1 hf.toSmoothFun).1 g‖ ≤ C := by
  constructor
  · rintro ⟨φ, hφ⟩ D₁ D₂
    exact bounded_symbol_mul_diff_of_schwartz hf φ hφ D₁ D₂
  · intro hbd
    choose Dx hDx using exists_dualDiffAlg_symbol_realCoord (m := m) (n := n) (r := r) (F := F)
    choose Dν hDν using exists_dualDiffAlg_symbol_intCoord (m := m) (n := n) (r := r) (F := F)
    refine ⟨⟨f, hf, fun k N ↦ ?_⟩, fun _ ↦ rfl⟩
    choose B hB_nonneg hB_le using
      fun j u ↦ schwartz_of_bounded_symbol_mul_diff_dir hf Dx hDx Dν hDν
        (fun D₁ D₂ ↦ (hbd D₁ D₂).2) k j u
    refine ⟨∑ j ∈ Finset.range (N + 1), ∑ u : Fin j → Fin m ⊕ Fin n, B j u,
      fun x θ ν a j hj ↦ ?_⟩
    calc (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ)‖
        ≤ (weight x ν) ^ k * ∑ u : Fin j → Fin m ⊕ Fin n,
            ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ) (elemStdBasis ∘ u)‖ :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_elemStdBasis f ν a j x θ)
            (pow_nonneg (weight_nonneg x ν) k)
      _ = ∑ u : Fin j → Fin m ⊕ Fin n,
            (weight x ν) ^ k * ‖iteratedFDeriv ℝ j (liftFun f ν a) (x, θ) (elemStdBasis ∘ u)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ u : Fin j → Fin m ⊕ Fin n, B j u := Finset.sum_le_sum fun u _ ↦ hB_le j u x θ ν a
      _ ≤ ∑ j' ∈ Finset.range (N + 1), ∑ u : Fin j' → Fin m ⊕ Fin n, B j' u :=
          Finset.single_le_sum (f := fun j' ↦ ∑ u : Fin j' → Fin m ⊕ Fin n, B j' u)
            (fun j' _ ↦ Finset.sum_nonneg fun u _ ↦ hB_nonneg j' u)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

section FunctorialTransport

variable {H₁ H₂ : Type*} [CommGroup H₁] [TopologicalSpace H₁] [CommGroup H₂] [TopologicalSpace H₂]

/-- Functorial transport of one-parameter subgroups along a topological group isomorphism
`e : H₁ ≃ₜ* H₂`. -/
def oneParamSubgroupCongr (e : H₁ ≃ₜ* H₂) : OneParamSubgroup H₁ ≃ OneParamSubgroup H₂ where
  toFun a := ⟨(ContinuousMonoidHom.toContinuousMonoidHom e).comp a.toHom⟩
  invFun b := ⟨(ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp b.toHom⟩
  left_inv a := OneParamSubgroup.ext fun t ↦ e.symm_apply_apply (a t)
  right_inv b := OneParamSubgroup.ext fun t ↦ e.apply_symm_apply (b t)

/-- Evaluation formula for `oneParamSubgroupCongr`. -/
@[simp, grind =]
theorem oneParamSubgroupCongr_apply (e : H₁ ≃ₜ* H₂) (a : OneParamSubgroup H₁) (t : ℝ) :
    oneParamSubgroupCongr e a t = e (a t) := by
  rfl

/-- Evaluation formula for `(oneParamSubgroupCongr e).symm`. -/
@[simp, grind =]
theorem oneParamSubgroupCongr_symm_apply (e : H₁ ≃ₜ* H₂) (b : OneParamSubgroup H₂) (t : ℝ) :
    (oneParamSubgroupCongr e).symm b t = e.symm (b t) := by
  rfl

/-- Smoothness along one-parameter subgroups is invariant under precomposition with a topological
group isomorphism. -/
theorem isOneParamSmooth_comp_congr (e : H₁ ≃ₜ* H₂) {f : H₂ → ℂ} :
    IsOneParamSmooth (f ∘ e) ↔ IsOneParamSmooth f := by
  constructor
  · intro hf k b h₂
    have heq : (fun t : Fin k → ℝ ↦ f (h₂ * ∏ i : Fin k, b i (t i))) =
        fun t : Fin k → ℝ ↦
          (f ∘ e) (e.symm h₂ * ∏ i : Fin k, (oneParamSubgroupCongr e).symm (b i) (t i)) := by
      funext t
      simp only [Function.comp_apply, _root_.map_mul, map_prod, oneParamSubgroupCongr_symm_apply,
        e.apply_symm_apply]
    rw [heq]; exact hf k (fun i ↦ (oneParamSubgroupCongr e).symm (b i)) (e.symm h₂)
  · intro hf k a h₁
    have heq : (fun t : Fin k → ℝ ↦ (f ∘ e) (h₁ * ∏ i : Fin k, a i (t i))) =
        fun t : Fin k → ℝ ↦ f (e h₁ * ∏ i : Fin k, oneParamSubgroupCongr e (a i) (t i)) := by
      funext t
      simp only [Function.comp_apply, _root_.map_mul, map_prod, oneParamSubgroupCongr_apply]
    rw [heq]; exact hf k (fun i ↦ oneParamSubgroupCongr e (a i)) (e h₁)

/-- `ℂ`-linear isomorphism `SmoothFun H₁ ≃ₗ[ℂ] SmoothFun H₂` induced by a topological group
isomorphism `e : H₁ ≃ₜ* H₂`. -/
def smoothFunCongr (e : H₁ ≃ₜ* H₂) : SmoothFun H₁ ≃ₗ[ℂ] SmoothFun H₂ where
  toFun f := ⟨f.1 ∘ e.symm, (isOneParamSmooth_comp_congr e.symm).2 f.2⟩
  invFun g := ⟨g.1 ∘ e, (isOneParamSmooth_comp_congr e).2 g.2⟩
  left_inv f := Subtype.ext <| funext fun h₁ ↦ by simp
  right_inv g := Subtype.ext <| funext fun h₂ ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `smoothFunCongr`. -/
@[simp, grind =]
theorem smoothFunCongr_apply (e : H₁ ≃ₜ* H₂) (f : SmoothFun H₁) (h₂ : H₂) :
    (smoothFunCongr e f).1 h₂ = f.1 (e.symm h₂) := by
  rfl

/-- Evaluation formula for `(smoothFunCongr e).symm`. -/
@[simp, grind =]
theorem smoothFunCongr_symm_apply (e : H₁ ≃ₜ* H₂) (g : SmoothFun H₂) (h₁ : H₁) :
    ((smoothFunCongr e).symm g).1 h₁ = g.1 (e h₁) := by
  rfl

private def endSmoothFunCongr (e : H₁ ≃ₜ* H₂) :
    Module.End ℂ (SmoothFun H₁) ≃ₐ[ℂ] Module.End ℂ (SmoothFun H₂) where
  toFun T := (smoothFunCongr e).toLinearMap.comp (T.comp (smoothFunCongr e).symm.toLinearMap)
  invFun S := (smoothFunCongr e).symm.toLinearMap.comp (S.comp (smoothFunCongr e).toLinearMap)
  left_inv T := LinearMap.ext fun f ↦ by simp
  right_inv S := LinearMap.ext fun g ↦ by simp
  map_mul' T₁ T₂ := LinearMap.ext fun g ↦ by simp
  map_add' T₁ T₂ := LinearMap.ext fun g ↦ by simp
  commutes' c := LinearMap.ext fun g ↦ by simp [Algebra.algebraMap_eq_smul_one]

private theorem endSmoothFunCongr_partialDerivOp (e : H₁ ≃ₜ* H₂) (a : OneParamSubgroup H₁) :
    endSmoothFunCongr e (partialDerivOp a) = partialDerivOp (oneParamSubgroupCongr e a) := by
  refine LinearMap.ext fun g ↦ Subtype.ext <| funext fun h₂ ↦ ?_
  change partialDeriv a (g.1 ∘ e) (e.symm h₂) = partialDeriv (oneParamSubgroupCongr e a) g.1 h₂
  rw [partialDeriv_def, partialDeriv_def]
  congr 1; funext t
  simp only [Function.comp_apply, _root_.map_mul, e.apply_symm_apply, oneParamSubgroupCongr_apply]

private theorem endSmoothFunCongr_mem_diffAlg (e : H₁ ≃ₜ* H₂) {T : Module.End ℂ (SmoothFun H₁)}
    (hT : T ∈ DiffAlg H₁) : endSmoothFunCongr e T ∈ DiffAlg H₂ := by
  have hmem : T ∈ Algebra.adjoin ℂ (Set.range (partialDerivOp (G := H₁))) := hT
  clear hT
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    rw [endSmoothFunCongr_partialDerivOp]
    exact Algebra.subset_adjoin ⟨oneParamSubgroupCongr e a, rfl⟩
  | algebraMap c => rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ ihx ihy => rw [map_add]; exact Subalgebra.add_mem _ ihx ihy
  | mul x y _ _ ihx ihy => rw [_root_.map_mul]; exact Subalgebra.mul_mem _ ihx ihy

/-- Functorial `ℂ`-algebra isomorphism `DiffAlg H₁ ≃ₐ[ℂ] DiffAlg H₂` induced by a topological
group isomorphism `e : H₁ ≃ₜ* H₂`. -/
def diffAlgCongr (e : H₁ ≃ₜ* H₂) : DiffAlg H₁ ≃ₐ[ℂ] DiffAlg H₂ where
  toFun D := ⟨endSmoothFunCongr e D.1, endSmoothFunCongr_mem_diffAlg e D.2⟩
  invFun D := ⟨endSmoothFunCongr e.symm D.1, endSmoothFunCongr_mem_diffAlg e.symm D.2⟩
  left_inv D := Subtype.ext <| LinearMap.ext fun f ↦ Subtype.ext <| funext fun h₁ ↦ by
    change (D.1 ((smoothFunCongr e).symm (smoothFunCongr e f))).1 (e.symm (e h₁)) = (D.1 f).1 h₁
    simp
  right_inv D := Subtype.ext <| LinearMap.ext fun g ↦ Subtype.ext <| funext fun h₂ ↦ by
    change (D.1 (smoothFunCongr e ((smoothFunCongr e).symm g))).1 (e (e.symm h₂)) = (D.1 g).1 h₂
    simp
  map_mul' _ _ := Subtype.ext (_root_.map_mul (endSmoothFunCongr e) _ _)
  map_add' _ _ := Subtype.ext (map_add (endSmoothFunCongr e) _ _)
  commutes' c := Subtype.ext (AlgEquiv.commutes (endSmoothFunCongr e) c)

/-- Intertwining formula for `diffAlgCongr` acting on `smoothFunCongr`. -/
@[simp]
theorem diffAlgCongr_apply_smoothFunCongr (e : H₁ ≃ₜ* H₂) (D : DiffAlg H₁) (f : SmoothFun H₁)
    (h₁ : H₁) : ((diffAlgCongr e D).1 (smoothFunCongr e f)).1 (e h₁) = (D.1 f).1 h₁ := by
  change (D.1 ((smoothFunCongr e).symm (smoothFunCongr e f))).1 (e.symm (e h₁)) = (D.1 f).1 h₁
  simp

/-- Intertwining formula for `diffAlgCongr` on an arbitrary `SmoothFun H₂`. -/
theorem diffAlgCongr_apply_apply (e : H₁ ≃ₜ* H₂) (D : DiffAlg H₁) (g : SmoothFun H₂) (h₁ : H₁) :
    ((diffAlgCongr e D).1 g).1 (e h₁) = (D.1 ((smoothFunCongr e).symm g)).1 h₁ := by
  change (D.1 ((smoothFunCongr e).symm g)).1 (e.symm (e h₁)) = _
  simp

/-- Functorial topological group isomorphism `PontryaginDual H₁ ≃ₜ* PontryaginDual H₂` induced by
`e : H₁ ≃ₜ* H₂`. -/
def pontryaginDualCongr (e : H₁ ≃ₜ* H₂) : PontryaginDual H₁ ≃ₜ* PontryaginDual H₂ where
  toFun := PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  invFun := PontryaginDual.map (ContinuousMonoidHom.toContinuousMonoidHom e)
  left_inv χ := PontryaginDual.ext fun h₁ ↦ congrArg χ (e.symm_apply_apply h₁)
  right_inv η := PontryaginDual.ext fun h₂ ↦ congrArg η (e.apply_symm_apply h₂)
  map_mul' := _root_.map_mul _
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

/-- Evaluation formula for `pontryaginDualCongr`. -/
@[simp, grind =]
theorem pontryaginDualCongr_apply (e : H₁ ≃ₜ* H₂) (χ : PontryaginDual H₁) (h₂ : H₂) :
    pontryaginDualCongr e χ h₂ = χ (e.symm h₂) := by
  rfl

/-- Evaluation formula for `(pontryaginDualCongr e).symm`. -/
@[simp, grind =]
theorem pontryaginDualCongr_symm_apply (e : H₁ ≃ₜ* H₂) (η : PontryaginDual H₂) (h₁ : H₁) :
    (pontryaginDualCongr e).symm η h₁ = η (e h₁) := by
  rfl

/-- Compatibility of `symbol` with `diffAlgCongr` and `pontryaginDualCongr`. -/
theorem symbol_diffAlgCongr (e : H₁ ≃ₜ* H₂) (D : DiffAlg H₁) (χ : PontryaginDual H₂) :
    symbol (diffAlgCongr e D) χ = symbol D ((pontryaginDualCongr e).symm χ) := by
  rw [symbol_apply, symbol_apply]
  have hchar : (smoothFunCongr e).symm (charSmoothFun χ) =
      charSmoothFun ((pontryaginDualCongr e).symm χ) := Subtype.ext <| funext fun _ ↦ rfl
  have h1 := diffAlgCongr_apply_apply e D (charSmoothFun χ) 1
  rw [_root_.map_one, hchar] at h1
  exact h1

/-- Functoriality of dual symbols `symbol D₂ ∘ bidualHom` under any topological group isomorphism
`e : H₁ ≃ₜ* H₂` between weakly locally compact commutative topological groups. -/
theorem dualSymbol_bidualHom_congr [WeaklyLocallyCompactSpace H₁] [WeaklyLocallyCompactSpace H₂]
    (e : H₁ ≃ₜ* H₂) (D₂ : DiffAlg (PontryaginDual H₁)) (h₁ : H₁) :
    symbol (diffAlgCongr (pontryaginDualCongr e) D₂) (bidualHom H₂ (e h₁)) =
      symbol D₂ (bidualHom H₁ h₁) := by
  rw [symbol_diffAlgCongr]
  refine congrArg (symbol D₂) (PontryaginDual.ext fun χ ↦ ?_)
  change χ (e.symm (e h₁)) = χ h₁
  rw [e.symm_apply_apply]

end FunctorialTransport

/-- Pullback of fiberwise smoothness along `e : H ≃ₜ* Multiplicative (ElemAbelianModel m n r F)`
implies smoothness along all one-parameter subgroups of `H`. -/
theorem isOneParamSmooth_of_isSmoothElem_comp {H : Type*} [CommGroup H] [TopologicalSpace H]
    {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (e : H ≃ₜ* Multiplicative (ElemAbelianModel m n r F))
    {f : H → ℂ} (hf : IsSmoothElem (fun p ↦ f (e.symm (Multiplicative.ofAdd p)))) :
    IsOneParamSmooth f := by
  have h1 : IsOneParamSmooth (f ∘ e.symm) := by
    have heq : f ∘ e.symm = (fun p ↦ f (e.symm (Multiplicative.ofAdd p))) ∘ Multiplicative.toAdd :=
      funext fun g ↦ by simp
    rw [heq]; exact hf.isOneParamSmooth
  exact (isOneParamSmooth_comp_congr e.symm).1 h1

/-- Smoothness along all one-parameter subgroups of `Multiplicative (ElemAbelianModel m n r F)`
implies fiberwise smoothness `IsSmoothElem`. -/
theorem isSmoothElem_of_isOneParamSmooth {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F]
    {g : ElemAbelianModel m n r F → ℂ} (hg : IsOneParamSmooth (g ∘ Multiplicative.toAdd)) :
    IsSmoothElem g := by
  intro ν a
  let base : Multiplicative (ElemAbelianModel m n r F) := Multiplicative.ofAdd (0, 0, ν, a)
  let subs : Fin (m + n) → OneParamSubgroup (Multiplicative (ElemAbelianModel m n r F)) :=
    fun k ↦ Fin.addCases (fun i ↦ elemOneParam (Pi.single i 1) 0)
      (fun j ↦ elemOneParam 0 (Pi.single j 1)) k
  let Ψ : ((Fin m → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun p ↦ Fin.addCases p.1 p.2
      map_add' := fun p q ↦ funext fun k ↦ by cases k using Fin.addCases <;> simp
      map_smul' := fun c p ↦ funext fun k ↦ by cases k using Fin.addCases <;> simp
      cont := continuous_pi fun k ↦ by
        cases k using Fin.addCases with
        | left i =>
          have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
              Fin.addCases p.1 p.2 (Fin.castAdd n i)) = fun p ↦ p.1 i :=
            funext fun _ ↦ Fin.addCases_left _
          exact h ▸ (continuous_apply i).comp continuous_fst
        | right j =>
          have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
              Fin.addCases p.1 p.2 (Fin.natAdd m j)) = fun p ↦ p.2 j :=
            funext fun _ ↦ Fin.addCases_right _
          exact h ▸ (continuous_apply j).comp continuous_snd }
  have hcomp : liftFun g ν a =
      (fun t : Fin (m + n) → ℝ ↦
        (g ∘ Multiplicative.toAdd) (base * ∏ k : Fin (m + n), subs k (t k))) ∘ Ψ := by
    funext ⟨x, θ⟩; simp only [Function.comp_apply, liftFun_apply]; congr 1
    change Multiplicative.ofAdd (x, fun i ↦ (θ i : UnitAddCircle), ν, a) =
      base * ∏ k : Fin (m + n), subs k (Ψ (x, θ) k)
    apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_prod]
    have h1 : (∑ k : Fin (m + n), (Multiplicative.toAdd (subs k (Ψ (x, θ) k))).1) = x := by
      rw [Fin.sum_univ_add]; ext i; simp [Finset.sum_apply, subs, Ψ, smul_eq_mul, Pi.single_apply]
    have h2 : (∑ k : Fin (m + n), (Multiplicative.toAdd (subs k (Ψ (x, θ) k))).2.1) =
        fun j ↦ (θ j : UnitAddCircle) := by
      rw [Fin.sum_univ_add]; ext j
      have hL : (∑ c : Fin m, (Multiplicative.toAdd
          (subs (Fin.castAdd n c) (Ψ (x, θ) (Fin.castAdd n c)))).2.1 j) = 0 := by simp [subs]
      have hR : (∑ c : Fin n, (Multiplicative.toAdd
          (subs (Fin.natAdd m c) (Ψ (x, θ) (Fin.natAdd m c)))).2.1 j) = (θ j : UnitAddCircle) := by
        rw [Finset.sum_eq_single j]
        · simp [subs, Ψ]
        · intro c _ hcj; simp [subs, Pi.single_eq_of_ne hcj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp [hL, hR]
    have h3 : (∑ k : Fin (m + n), (Multiplicative.toAdd (subs k (Ψ (x, θ) k))).2.2.1) = 0 := by
      rw [Fin.sum_univ_add]; simp [subs]
    have h4 : (∑ k : Fin (m + n), (Multiplicative.toAdd (subs k (Ψ (x, θ) k))).2.2.2) = 0 := by
      rw [Fin.sum_univ_add]; simp [subs]
    refine Prod.ext (by rw [Prod.fst_add, Prod.fst_sum, h1, zero_add])
      (Prod.ext (by rw [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, h2]; simp)
        (Prod.ext (by rw [Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.snd_sum,
            Prod.fst_sum, h3]; simp)
          (by rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_sum, Prod.snd_sum,
            Prod.snd_sum, h4]; simp)))
  exact hcomp ▸ (hg (m + n) subs base).comp Ψ.contDiff

/-- Along any topological group isomorphism `e : H ≃ₜ* Multiplicative (ElemAbelianModel m n r F)`,
one-parameter smoothness `IsOneParamSmooth f` is equivalent to fiberwise smoothness `IsSmoothElem`
of the model pullback. -/
theorem isOneParamSmooth_comp_iff_isSmoothElem {H : Type*} [CommGroup H] [TopologicalSpace H]
    {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (e : H ≃ₜ* Multiplicative (ElemAbelianModel m n r F))
    {f : H → ℂ} :
    IsOneParamSmooth f ↔ IsSmoothElem (fun p ↦ f (e.symm (Multiplicative.ofAdd p))) := by
  refine ⟨fun hf ↦ isSmoothElem_of_isOneParamSmooth ?_, isOneParamSmooth_of_isSmoothElem_comp e⟩
  have heq : (fun p ↦ f (e.symm (Multiplicative.ofAdd p))) ∘ Multiplicative.toAdd = f ∘ e.symm :=
    funext fun g ↦ by simp
  exact heq ▸ (isOneParamSmooth_comp_congr e.symm).2 hf

private theorem transport_bounded_symbol_mul_diff {H₁ H₂ : Type*}
    [CommGroup H₁] [TopologicalSpace H₁] [WeaklyLocallyCompactSpace H₁]
    [CommGroup H₂] [TopologicalSpace H₂] [WeaklyLocallyCompactSpace H₂]
    (e : H₁ ≃ₜ* H₂) (f₁ : SmoothFun H₁) (f₂ : SmoothFun H₂)
    (hf : smoothFunCongr e f₁ = f₂) (D₁ : DiffAlg H₁) (D₂ : DiffAlg (PontryaginDual H₁)) :
    (∀ h₁ : H₁,
      symbol (diffAlgCongr (pontryaginDualCongr e) D₂) (bidualHom H₂ (e h₁)) *
          ((diffAlgCongr e D₁).1 f₂).1 (e h₁) =
        symbol D₂ (bidualHom H₁ h₁) * (D₁.1 f₁).1 h₁) := fun h₁ ↦ by
  rw [← hf, diffAlgCongr_apply_smoothFunCongr e D₁ f₁ h₁, dualSymbol_bidualHom_congr e D₂ h₁]

/-- **Coordinate-Free Characterization on Arbitrary Elementary Abelian Lie Groups**: for any
locally compact commutative group `H` isomorphic to `Multiplicative (ElemAbelianModel m n r F)` via
`e`, a smooth function `f : H → ℂ` pulls back to `ElemAbelianSchwartz m n r F` if and only if
`h ↦ symbol D₂ (bidualHom H h) * (D₁ f) h` is continuous and globally bounded for all
`(D₁, D₂) ∈ DiffAlg H × DiffAlg (PontryaginDual H)`. -/
theorem exists_elemAbelianSchwartz_comp_iff_bounded_symbol_mul_diff
    {H : Type*} [CommGroup H] [TopologicalSpace H] [LocallyCompactSpace H]
    {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    (e : H ≃ₜ* Multiplicative (ElemAbelianModel m n r F))
    {f : H → ℂ} (hf : IsOneParamSmooth f) :
    (∃ φ : ElemAbelianSchwartz m n r F, ∀ p, φ p = f (e.symm (Multiplicative.ofAdd p))) ↔
      ∀ (D₁ : DiffAlg H) (D₂ : DiffAlg (PontryaginDual H)),
        Continuous
            (fun h : H ↦ symbol D₂ (bidualHom H h) * (D₁.1 ⟨f, hf⟩).1 h) ∧
          ∃ C : ℝ, ∀ h : H,
            ‖symbol D₂ (bidualHom H h) * (D₁.1 ⟨f, hf⟩).1 h‖ ≤ C := by
  let G := Multiplicative (ElemAbelianModel m n r F)
  let fH : SmoothFun H := ⟨f, hf⟩
  have hf_elem : IsSmoothElem (fun p ↦ f (e.symm (Multiplicative.ofAdd p))) :=
    (isOneParamSmooth_comp_iff_isSmoothElem e).1 hf
  have hsf : smoothFunCongr e fH = hf_elem.toSmoothFun := Subtype.ext <| funext fun g ↦ by
    change f (e.symm g) = f (e.symm (Multiplicative.ofAdd (Multiplicative.toAdd g)))
    rw [ofAdd_toAdd]
  rw [exists_elemAbelianSchwartz_iff_bounded_symbol_mul_diff hf_elem]
  constructor
  · intro hG D₁ D₂
    obtain ⟨hcont, C, hC⟩ := hG (diffAlgCongr e D₁) (diffAlgCongr (pontryaginDualCongr e) D₂)
    have hpt : ∀ h : H, symbol D₂ (bidualHom H h) * (D₁.1 fH).1 h =
        symbol (diffAlgCongr (pontryaginDualCongr e) D₂) (bidualHom G (e h)) *
          ((diffAlgCongr e D₁).1 hf_elem.toSmoothFun).1 (e h) := fun h ↦
      (transport_bounded_symbol_mul_diff e fH hf_elem.toSmoothFun hsf D₁ D₂ h).symm
    refine ⟨?_, C, fun h ↦ ?_⟩
    · have hfn : (fun h : H ↦ symbol D₂ (bidualHom H h) * (D₁.1 fH).1 h) =
          (fun g : G ↦ symbol (diffAlgCongr (pontryaginDualCongr e) D₂) (bidualHom G g) *
            ((diffAlgCongr e D₁).1 hf_elem.toSmoothFun).1 g) ∘ e := funext hpt
      rw [hfn]; exact hcont.comp e.continuous
    · rw [hpt h]; exact hC (e h)
  · intro hH D₁' D₂'
    let D₁ : DiffAlg H := (diffAlgCongr e).symm D₁'
    let D₂ : DiffAlg (PontryaginDual H) := (diffAlgCongr (pontryaginDualCongr e)).symm D₂'
    obtain ⟨hcont, C, hC⟩ := hH D₁ D₂
    have hD₁ : diffAlgCongr e D₁ = D₁' := (diffAlgCongr e).apply_symm_apply D₁'
    have hD₂ : diffAlgCongr (pontryaginDualCongr e) D₂ = D₂' :=
      (diffAlgCongr (pontryaginDualCongr e)).apply_symm_apply D₂'
    have hpt : ∀ g : G, symbol D₂' (bidualHom G g) * (D₁'.1 hf_elem.toSmoothFun).1 g =
        symbol D₂ (bidualHom H (e.symm g)) * (D₁.1 fH).1 (e.symm g) := fun g ↦ by
      have hg : e (e.symm g) = g := e.apply_symm_apply g
      have htr := transport_bounded_symbol_mul_diff e fH hf_elem.toSmoothFun hsf D₁ D₂ (e.symm g)
      rw [hD₁, hD₂, hg] at htr; exact htr
    refine ⟨?_, C, fun g ↦ ?_⟩
    · have hfn : (fun g : G ↦ symbol D₂' (bidualHom G g) * (D₁'.1 hf_elem.toSmoothFun).1 g) =
          (fun h : H ↦ symbol D₂ (bidualHom H h) * (D₁.1 fH).1 h) ∘ e.symm := funext hpt
      rw [hfn]; exact hcont.comp e.symm.continuous
    · rw [hpt g]; exact hC (e.symm g)

/-- **Decomposition Independence**: whether a smooth function on a locally compact commutative
group `H` belongs to the Schwartz–Bruhat space does not depend on the choice of elementary abelian
model decomposition `e₁` or `e₂`. -/
theorem elemAbelianSchwartz_independent_of_equiv
    {H : Type*} [CommGroup H] [TopologicalSpace H] [LocallyCompactSpace H]
    {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    {F₁ : Type*} [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    {F₂ : Type*} [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e₁ : H ≃ₜ* Multiplicative (ElemAbelianModel m₁ n₁ r₁ F₁))
    (e₂ : H ≃ₜ* Multiplicative (ElemAbelianModel m₂ n₂ r₂ F₂))
    {f : H → ℂ} (hf : IsOneParamSmooth f) :
    (∃ φ₁ : ElemAbelianSchwartz m₁ n₁ r₁ F₁, ∀ p, φ₁ p = f (e₁.symm (Multiplicative.ofAdd p))) ↔
      (∃ φ₂ : ElemAbelianSchwartz m₂ n₂ r₂ F₂,
        ∀ p, φ₂ p = f (e₂.symm (Multiplicative.ofAdd p))) :=
  (exists_elemAbelianSchwartz_comp_iff_bounded_symbol_mul_diff e₁ hf).trans
    (exists_elemAbelianSchwartz_comp_iff_bounded_symbol_mul_diff e₂ hf).symm

end CoordinateFreeCharacterization

/-! ### Section 4: Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `gaussianWitness 0` on `ElemAbelianModel 1 1 1 (ZMod 2)` is nonzero at `0`
and satisfies the coordinate-free `(D₁, D₂)` rapid-decay boundedness criterion. -/
theorem gaussianWitness_rapidDecayChar :
    (gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2) (0 : ZMod 2) (0, 0, 0, 0) ≠ 0) ∧
      ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))))
        (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))))),
        Continuous
            (fun g : Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2)) ↦
              symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))) g) *
                (D₁.1 (gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2)
                  (0 : ZMod 2)).toSmoothFun).1 g) ∧
          ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2)),
            ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))) g) *
              (D₁.1 (gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2)
                (0 : ZMod 2)).toSmoothFun).1 g‖ ≤ C := by
  let φ := gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2) (0 : ZMod 2)
  refine ⟨by rw [show φ (0, 0, 0, 0) = 1 from gaussianWitness_apply_zero 0]; exact one_ne_zero, ?_⟩
  exact (exists_elemAbelianSchwartz_iff_bounded_symbol_mul_diff φ.isSmoothElem).1 ⟨φ, fun _ ↦ rfl⟩

/-- The constant function `1` on `ElemAbelianModel 1 0 0 PUnit` (i.e., `ℝ`) is fiberwise `C^∞`. -/
theorem isSmoothElem_const_one :
    IsSmoothElem (fun _ : ElemAbelianModel 1 0 0 PUnit ↦ (1 : ℂ)) :=
  fun _ _ ↦ contDiff_const

/-- Negative witness: the constant function `1` on `ElemAbelianModel 1 0 0 PUnit` is fiberwise
`C^∞` yet fails the coordinate-free `(D₁, D₂)` rapid-decay boundedness criterion. -/
theorem not_bounded_symbol_mul_diff_const_one :
    ¬ ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel 1 0 0 PUnit)))
        (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel 1 0 0 PUnit)))),
        Continuous
            (fun g : Multiplicative (ElemAbelianModel 1 0 0 PUnit) ↦
              symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 0 0 PUnit)) g) *
                (D₁.1 isSmoothElem_const_one.toSmoothFun).1 g) ∧
          ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel 1 0 0 PUnit),
            ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 0 0 PUnit)) g) *
              (D₁.1 isSmoothElem_const_one.toSmoothFun).1 g‖ ≤ C := by
  intro h
  obtain ⟨D₂, hD₂⟩ := exists_dualDiffAlg_symbol_realCoord (m := 1) (n := 0) (r := 0) (F := PUnit) 0
  obtain ⟨-, C, hC⟩ := h 1 D₂
  let p : ElemAbelianModel 1 0 0 PUnit := (fun _ ↦ max C 0 + 1, 0, 0, PUnit.unit)
  have hp := hC (Multiplicative.ofAdd p)
  have h1 : ((1 : DiffAlg (Multiplicative (ElemAbelianModel 1 0 0 PUnit))).1
      isSmoothElem_const_one.toSmoothFun).1 (Multiplicative.ofAdd p) = 1 := rfl
  rw [hD₂ p, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg
    (by linarith [le_max_right C 0])] at hp
  linarith [le_max_left C 0]

end Witnesses

end SchwartzBruhat.ElemAbelianSchwartz
