/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
public import PaperLib.AlgebraicGeometry.EtaleCohomology.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.GoreskyProof
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.HypersurfaceLefschetz
public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.PicardLefschetz
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.SymplecticTransvection
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeylSemisimple

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Symplectic.Killing
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Lefschetz Pencils, Symplectic Picard–Lefschetz Monodromy, and Deligne Weight Induction

Formalization of Deligne (*Weil I*, §§4–5, 7) and Deligne–Katz (SGA 7 II, Exposés XV, XVII–XVIII)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): (1) Hard Lefschetz $L^r$,
primitive decomposition, and non-middle purity reduction; (2) odd-fiber symplectic Picard–Lefschetz
monodromy, $\mathrm{Sp}(E_{\mathrm{red}})$ generation, and Weyl semisimplicity of
$E_{\mathrm{red}}^{\otimes 2(k+1)}$; (3) Künneth self-power descent, $m$-fold amplification,
$q^d$-similitude duality, 3-step Leray purity, and strong induction across all $d \in \mathbb{N}$;
(4) scheme-level `CurvePencil` and `HypersurfaceLefschetz`/`GoreskyProof` anchors, closed ground
realizations, and drop-one sharpness counterexamples.
References: Deligne (1974, MR0340258, Zbl 0287.14001); Deligne–Katz (SGA 7 II, LNM 340, 1973,
MR0354657, Zbl 0258.00005 / 0284.14006 / 0284.14007); Kazhdan–Margulis (1968, MR0223487,
Zbl 0241.22024); Lefschetz (1924/1950, MR0033557, Zbl 0035.10202); Goresky–MacPherson (1988,
MR0932724, Zbl 0649.57019).
-/
public section
open AlgebraicGeometry.EtaleCohomology NumberTheory.GaloisRepresentations.PicardLefschetz
  NumberTheory.GaloisRepresentations.SymplecticTransvection
open LinearMap (BilinForm)
open scoped TensorProduct BigOperators DirectSum
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
/-! ### 1. Hard Lefschetz Operator, Primitive Decomposition, and Non-Middle Purity -/
section HardLefschetz
variable {K : Type*} [Field K] {H : ℕ → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
/-- Complex-root weight-`w` purity of `P ∈ ℂ[X]` at base `q`. -/
@[expose] def IsComplexRootWeightPure (q : ℕ) (w : ℤ) (P : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, P.IsRoot z → ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- For `w : ℕ`, `‖z‖ = q ^ (w / 2)` is equivalent to `‖z‖ ^ 2 = q ^ w`. -/
theorem norm_eq_rpow_half_iff_sq_eq_pow {q w : ℕ} (z : ℂ) :
    ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2) ↔ ‖z‖ ^ 2 = (q : ℝ) ^ w := by
  rw [← sq_eq_sq₀ (norm_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg q) _),
    ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg q),
    show ((w : ℝ) / 2) * (2 : ℕ) = (w : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Complex-root weight purity for a natural weight `w : ℕ` phrased via `‖z‖ ^ 2 = q ^ w`. -/
theorem isComplexRootWeightPure_nat_iff {q w : ℕ} {P : Polynomial ℂ} :
    IsComplexRootWeightPure q (w : ℤ) P ↔ ∀ z : ℂ, P.IsRoot z → ‖z‖ ^ 2 = (q : ℝ) ^ w :=
  forall_congr' fun z ↦ imp_congr_right fun _ ↦ by simpa using norm_eq_rpow_half_iff_sq_eq_pow z

/-- Over finite-dimensional `V` with `[IsAlgClosed K]`, `IsIotaPunctuallyPure` at `(q, 1)` matches
`IsComplexRootWeightPure` of the mapped characteristic polynomial. -/
theorem isIotaPunctuallyPure_iff_charpoly_complexRootPure [IsAlgClosed K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ι : K →+* ℂ) (q : ℕ) (w : ℤ)
    (F : V →ₗ[K] V) : Module.End.IsIotaPunctuallyPure ι q 1 w F ↔
      IsComplexRootWeightPure q w (F.charpoly.map ι) := by
  rw [Module.End.isIotaPunctuallyPure_iff,
    show (q : ℝ) ^ (((1 : ℕ) : ℝ) * w / 2) = (q : ℝ) ^ ((w : ℝ) / 2) by simp]
  have hmon := LinearMap.charpoly_monic F
  refine ⟨fun hpure z hz ↦ ?_, fun hroot α hα ↦ hroot (ι α) <| by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      (Module.End.hasEigenvalue_iff_isRoot_charpoly F α).mp hα, map_zero]⟩
  rw [Polynomial.IsRoot.def, (IsAlgClosed.splits F.charpoly).eq_prod_roots_of_monic hmon,
    Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
  rcases Multiset.mem_map.mp hz with ⟨_, hp, hzp⟩
  rcases Multiset.mem_map.mp hp with ⟨_, hp', rfl⟩; rcases Multiset.mem_map.mp hp' with ⟨a, ha, rfl⟩
  exact (by simpa [sub_eq_zero] using hzp : z = ι a) ▸ hpure a
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly F a).mpr
      ((Polynomial.mem_roots hmon.ne_zero).mp ha))
section IntertwineInj
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  {F₁ : V₁ →ₗ[K] V₁} {F₂ : V₂ →ₗ[K] V₂} (j : V₁ →ₗ[K] V₂) (hj : Function.Injective j)
  (hcomm : ∀ x, F₂ (j x) = j (F₁ x))
include hj hcomm
/-- Injective intertwining pulls back eigenvalues. -/
theorem hasEigenvalue_of_injective_intertwine {α : K} (hα : Module.End.HasEigenvalue F₁ α) :
    Module.End.HasEigenvalue F₂ α :=
  let ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr ⟨j v,
    Module.End.mem_eigenspace_iff.mpr <| by
      rw [hcomm, Module.End.mem_eigenspace_iff.mp hv, map_smul],
    fun h ↦ hv0 (hj (h.trans (map_zero j).symm))⟩

/-- Injective intertwining transfers $\iota$-punctual purity of weight `w`. -/
theorem isIotaPunctuallyPure_of_injective_intertwine {ι : K →+* ℂ} {q d : ℕ} {w : ℤ}
    (hpure : Module.End.IsIotaPunctuallyPure ι q d w F₂) :
    Module.End.IsIotaPunctuallyPure ι q d w F₁ :=
  fun _ hα ↦ hpure _ (hasEigenvalue_of_injective_intertwine j hj hcomm hα)

/-- Injective intertwining transfers the upper weight bound `HasIotaWeightsLE`. -/
theorem hasIotaWeightsLE_of_injective_intertwine {ι : K →+* ℂ} {q d : ℕ} {w : ℤ}
    (hle : Module.End.HasIotaWeightsLE ι q d w F₂) : Module.End.HasIotaWeightsLE ι q d w F₁ :=
  fun _ hα ↦ hle _ (hasEigenvalue_of_injective_intertwine j hj hcomm hα)
end IntertwineInj
section Op
variable (A : GradedCupAlgebra K H) (η : H 2)
/-- Hard Lefschetz operator `L i : H i →ₗ[K] H (i + 2)` given by left cup product `x ↦ η ⌣ x`. -/
@[expose] def lefschetzOp (i : ℕ) : H i →ₗ[K] H (i + 2) := A.cup 2 i (i + 2) (add_comm 2 i) η

/-- Cast-free `r`-fold Lefschetz operator `L^r : H i →ₗ[K] H j` for any `h : i + 2 * r = j`. -/
@[expose] def lefschetzOpPowTo {i j : ℕ} (r : ℕ) (h : i + 2 * r = j) : H i →ₗ[K] H j :=
  (A.cup i (2 * r) j h).flip (A.cupPow η r)

/-- Because `η ∈ H 2` has even degree, `L^1 = lefschetzOp A η i`. -/
@[scoped simp] theorem lefschetzOpPowTo_one (i : ℕ) :
    lefschetzOpPowTo A η 1 rfl = lefschetzOp A η i := LinearMap.ext fun x ↦ by
  simpa [lefschetzOpPowTo, lefschetzOp, GradedCupAlgebra.cupPow_one, koszulSign_even_right i 1]
    using A.cup_comm rfl (add_comm 2 i) x η

/-- `L^0 = id` on `H i`. -/
@[scoped simp] theorem lefschetzOpPowTo_zero (i : ℕ) :
    lefschetzOpPowTo A η 0 (add_zero i) = LinearMap.id := LinearMap.ext fun x ↦ A.cup_one i x

/-- Exact composition law `L^s ∘ L^r = L^(r + s)`. -/
theorem lefschetzOpPowTo_comp {i j k : ℕ} (r s : ℕ) (hr : i + 2 * r = j) (hs : j + 2 * s = k) :
    (lefschetzOpPowTo A η s hs).comp (lefschetzOpPowTo A η r hr) =
      lefschetzOpPowTo A η (r + s) (by omega) := by
  ext x; change A.cup j (2 * s) k hs (A.cup i (2 * r) j hr x (A.cupPow η r)) (A.cupPow η s) =
    A.cup i (2 * (r + s)) k (by omega) x (A.cupPow η (r + s))
  rw [A.cup_assoc hr hs (by omega : 2 * r + 2 * s = 2 * (r + s))
    (by omega : i + 2 * (r + s) = k) x (A.cupPow η r) (A.cupPow η s), A.cup_cupPow]

private lemma lpow_congr {i j r₁ r₂} (hr : r₁ = r₂) (h₁ : i + 2 * r₁ = j) (h₂ : i + 2 * r₂ = j) :
    lefschetzOpPowTo A η r₁ h₁ = lefschetzOpPowTo A η r₂ h₂ := by subst hr; rfl

private lemma bij_lpow_congr {i j₁ j₂ r} (hj : j₁ = j₂) (h₁ : i + 2 * r = j₁) (h₂ : i + 2 * r = j₂)
    (hb : Function.Bijective (lefschetzOpPowTo A η r h₁)) :
    Function.Bijective (lefschetzOpPowTo A η r h₂) := by subst hj; exact hb

/-- Primitive cohomology subspace `Prim i := ker (L^{d - i + 1}) ≤ H i` for `i ≤ d`. -/
@[expose] def primitiveSubmodule (d i : ℕ) : Submodule K (H i) :=
  LinearMap.ker (lefschetzOpPowTo A η (d - i + 1) rfl)

/-- The `r`-th primitive layer `L^r(Prim (i - 2 * r)) ≤ H i` (for `2 * r ≤ i`). -/
@[expose] def primitiveLayer (d i r : ℕ) (hr : 2 * r ≤ i) : Submodule K (H i) :=
  (primitiveSubmodule A η d (i - 2 * r)).map (lefschetzOpPowTo A η r (Nat.sub_add_cancel hr))

private abbrev PrimIdx (d i : ℕ) := ↥(Finset.Icc (i - d) (i / 2))

private def primLayer (d i : ℕ) (r : PrimIdx d i) : Submodule K (H i) :=
  primitiveLayer A η d i r.1 (by have := (Finset.mem_Icc.mp r.2).2; omega)

private lemma primitiveLayer_eq_of_eq (d i r j : ℕ) (hr : 2 * r ≤ i) (heq : j = i - 2 * r)
    (hj : j + 2 * r = i) : (primitiveSubmodule A η d j).map (lefschetzOpPowTo A η r hj) =
      primitiveLayer A η d i r hr := by subst heq; rfl

private lemma primitiveLayer_zero (d i : ℕ) :
    primitiveLayer A η d i 0 (Nat.zero_le i) = primitiveSubmodule A η d i := by
  rw [← primitiveLayer_eq_of_eq A η d i 0 i (Nat.zero_le i) (by omega) (add_zero i),
    lefschetzOpPowTo_zero, Submodule.map_id]

private lemma primitiveLayer_map_pow (d j i s r : ℕ) (hji : j + 2 * s = i) (hr : 2 * r ≤ j) :
    (primitiveLayer A η d j r hr).map (lefschetzOpPowTo A η s hji) =
      primitiveLayer A η d i (r + s) (by omega) := by
  rw [primitiveLayer, ← Submodule.map_comp, lefschetzOpPowTo_comp]
  exact primitiveLayer_eq_of_eq A η d i (r + s) (j - 2 * r) (by omega) (by omega) (by omega)

/-- Canonical primitive decomposition linear map
`⨁_{r = max(i - d, 0)}^{⌊i / 2⌋} Prim (i - 2 * r) →ₗ[K] H i`. -/
@[expose] noncomputable def primitiveDecompMap (d i : ℕ) :
    (⨁ r : ↥(Finset.Icc (i - d) (i / 2)), ↥(primitiveSubmodule A η d (i - 2 * r.1))) →ₗ[K] H i :=
  DirectSum.toModule K _ (H i) fun r ↦ (lefschetzOpPowTo A η r.1
    (by have := (Finset.mem_Icc.mp r.2).2; omega)).comp
    (primitiveSubmodule A η d (i - 2 * r.1)).subtype

private lemma iSupIndep_map_of_injective {V₁ V₂ ι : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (f : V₁ →ₗ[K] V₂) (hf : Function.Injective f)
    {p : ι → Submodule K V₁} (hp : iSupIndep p) : iSupIndep (fun i ↦ (p i).map f) :=
  iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun y ⟨x, hx, hx'⟩ hy ↦ by
    obtain ⟨z, hz, hzx⟩ := (by simpa only [Submodule.map_iSup] using hy :
      y ∈ (⨆ j, ⨆ (_ : j ≠ i), p j).map f)
    rw [← hx', Submodule.disjoint_def.mp (iSupIndep_def.mp hp i) x hx
      (hf (hzx.trans hx'.symm) ▸ hz), map_zero]
section HL
variable (d : ℕ) (hHL : ∀ (j : ℕ) (hj : j ≤ d), Function.Bijective (lefschetzOpPowTo A η (d - j)
  (by omega : j + 2 * (d - j) = 2 * d - j)))
include hHL
/-- **One-step Hard Lefschetz splitting**: for `2 ≤ i ≤ d`, `H i = Prim i ⊕ L(H (i - 2))`. -/
theorem isCompl_primitiveSubmodule_range_lefschetzOp {i : ℕ} (hi2 : 2 ≤ i) (hid : i ≤ d) :
    IsCompl (primitiveSubmodule A η d i)
      (LinearMap.range (lefschetzOpPowTo A η 1 (by omega : i - 2 + 2 * 1 = i))) := by
  have hcomp : (lefschetzOpPowTo A η (d - i + 1) rfl).comp (lefschetzOpPowTo A η 1
      (by omega : i - 2 + 2 * 1 = i)) = lefschetzOpPowTo A η (d - (i - 2)) (by omega) :=
    (lefschetzOpPowTo_comp A η 1 (d - i + 1) _ rfl).trans (lpow_congr A η (by omega) _ _)
  have hbij := bij_lpow_congr A η (j₂ := i + 2 * (d - i + 1)) (by omega) _ (by omega)
    (hHL (i - 2) (by omega))
  rw [← hcomp] at hbij
  refine ⟨Submodule.disjoint_def.mpr fun _ hx ⟨y, hy⟩ ↦ by
      have hy0 : y = 0 := hbij.1 (by simpa [primitiveSubmodule, LinearMap.mem_ker, hy] using hx)
      rw [← hy, hy0, map_zero],
    codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨y, hy⟩ := hbij.2 (lefschetzOpPowTo A η (d - i + 1) rfl x)
  simpa [sub_add_cancel] using Submodule.add_mem_sup (show x - lefschetzOpPowTo A η 1 (by omega) y ∈
      primitiveSubmodule A η d i by
    rw [primitiveSubmodule, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hy, sub_self])
    (LinearMap.mem_range_self (lefschetzOpPowTo A η 1 (by omega : i - 2 + 2 * 1 = i)) y)

private lemma injective_lefschetzOpPowTo_of_le {i j r : ℕ} (hi : i ≤ d) (hr : r ≤ d - i)
    (h : i + 2 * r = j) : Function.Injective (lefschetzOpPowTo A η r h) :=
  Function.Injective.of_comp
    (f := lefschetzOpPowTo A η (d - i - r) (by omega : j + 2 * (d - i - r) = 2 * d - i)) <| by
      have hcomp := (lefschetzOpPowTo_comp A η r (d - i - r) h
        (by omega : j + 2 * (d - i - r) = 2 * d - i)).trans
        (lpow_congr A η (r₂ := d - i) (by omega) _ (by omega))
      rw [← LinearMap.coe_comp, hcomp]; exact (hHL i hi).1
section Van
variable (hvan : ∀ k : ℕ, 2 * d < k → Subsingleton (H k))
include hvan
private lemma isInternal_primLayer_le :
    ∀ i : ℕ, i ≤ d → DirectSum.IsInternal (primLayer A η d i) := fun i ↦ by
  induction i using Nat.strong_induction_on with | ind i ih =>
    intro hi; rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    by_cases hi2 : i < 2
    · have hsub := hvan _ (by omega : 2 * d < i + 2 * (d - i + 1))
      refine ⟨iSupIndep_def.mpr fun r ↦ ?_, eq_top_iff.mpr <|
        (eq_top_iff.mpr fun _ _ ↦ @Subsingleton.elim _ hsub _ 0 :
          primitiveSubmodule A η d i = ⊤) ▸ primitiveLayer_zero A η d i ▸
          le_iSup (primLayer A η d i) ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      rw [iSup_eq_bot.mpr fun s ↦ iSup_eq_bot.mpr fun hsr ↦ (hsr <| Subtype.ext <| by
        have := Finset.mem_Icc.mp r.2; have := Finset.mem_Icc.mp s.2; omega).elim]
      exact disjoint_bot_right
    · push Not at hi2
      have hcompl := isCompl_primitiveSubmodule_range_lefschetzOp A η d hHL hi2 hi
      let L1 := lefschetzOpPowTo A η 1 (by omega : i - 2 + 2 * 1 = i)
      have ⟨hind_prev, htop_prev⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
        _).mp (ih (i - 2) (by omega) (by omega))
      have hind_map := iSupIndep_map_of_injective L1 (injective_lefschetzOpPowTo_of_le A η d hHL
        (by omega) (by omega) (by omega : i - 2 + 2 * 1 = i)) hind_prev
      let sh (t : PrimIdx d (i - 2)) : PrimIdx d i :=
        ⟨t.1 + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp t.2; omega)⟩
      let un (s : PrimIdx d i) (_ : s.1 ≠ 0) : PrimIdx d (i - 2) :=
        ⟨s.1 - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp s.2; omega)⟩
      have hsh (t) : (primLayer A η d (i - 2) t).map L1 = primLayer A η d i (sh t) :=
        primitiveLayer_map_pow A η d (i - 2) i 1 t.1 _ _
      have hun (s : PrimIdx d i) (hs0 : s.1 ≠ 0) : sh (un s hs0) = s :=
        Subtype.ext (by dsimp [sh, un]; omega)
      refine ⟨iSupIndep_def.mpr fun r ↦ ?_, eq_top_iff.mpr <| hcompl.codisjoint.eq_top ▸
        sup_le ((primitiveLayer_zero A η d i).symm ▸ le_iSup (primLayer A η d i)
          ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) (by
          rw [← Submodule.map_top L1, ← htop_prev, Submodule.map_iSup]
          exact iSup_le fun t ↦ (hsh t).le.trans (le_iSup (primLayer A η d i) (sh t)))⟩
      by_cases hr0 : r.1 = 0
      · refine hcompl.disjoint.mono ?_ (iSup_le fun s ↦ iSup_le fun hsr ↦ ?_)
        · rcases r with ⟨r, _⟩; dsimp at hr0; subst hr0; exact (primitiveLayer_zero A η d i).le
        · have hs0 : s.1 ≠ 0 := fun h ↦ hsr (Subtype.ext (h.trans hr0.symm))
          rw [← hun s hs0, ← hsh]; rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      · let t := un r hr0; have hrt : sh t = r := hun r hr0
        refine Submodule.disjoint_def.mpr fun x hxr hxsup ↦ ?_
        have hx_in : x ∈ (primLayer A η d (i - 2) t).map L1 := by rwa [hsh t, hrt]
        obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp <| (iSup_le fun s ↦ iSup_le fun hsr ↦
          if hs0 : s.1 = 0 then by rcases s with ⟨s, _⟩; dsimp at hs0; subst hs0
                                   exact (primitiveLayer_zero A η d i).le.trans le_sup_left
          else by
            rw [← hun s hs0, ← hsh]
            exact (le_iSup₂ (f := fun v (_ : v ≠ t) ↦ (primLayer A η d (i - 2) v).map L1)
              (un s hs0) (fun h ↦ hsr (by rw [← hun s hs0, ← hrt, h]))).trans le_sup_right :
          (⨆ s, ⨆ (_ : s ≠ r), primLayer A η d i s) ≤ primitiveSubmodule A η d i ⊔
            (⨆ u, ⨆ (_ : u ≠ t), (primLayer A η d (i - 2) u).map L1)) hxsup
        obtain ⟨y, hy, rfl⟩ := hx_in
        have hp_rng : p ∈ LinearMap.range L1 := by
          simpa [← hpq] using (LinearMap.range L1).sub_mem ⟨y, rfl⟩
            ((iSup_le fun _ ↦ iSup_le fun _ _ ⟨z, _, hz⟩ ↦ ⟨z, hz⟩ :
              (⨆ u, ⨆ (_ : u ≠ t), (primLayer A η d (i - 2) u).map L1) ≤ LinearMap.range L1) hq)
        have hp0 : p = 0 := (Submodule.mem_bot K).mp
          (hcompl.disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hp, hp_rng⟩)
        exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind_map t) _ ⟨y, hy, rfl⟩
          ((by simpa [hp0] using hpq : q = L1 y) ▸ hq)

/-- **Internal Primitive Decomposition**: under Hard Lefschetz, `H i` is the internal direct sum
`⨁_{r = max(i - d, 0)}^{⌊i / 2⌋} L^r(Prim (i - 2 * r))` for every `0 ≤ i ≤ 2 * d`. -/
theorem isInternal_primitiveLayer {i : ℕ} (hi : i ≤ 2 * d) :
    DirectSum.IsInternal (fun r : ↥(Finset.Icc (i - d) (i / 2)) ↦
      primitiveLayer A η d i r.1 (by have := (Finset.mem_Icc.mp r.2).2; omega)) := by
  change DirectSum.IsInternal (primLayer A η d i); by_cases hid : i ≤ d
  · exact isInternal_primLayer_le A η d hHL hvan i hid
  · push Not at hid; let j := 2 * d - i
    have ⟨hind_j, htop_j⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_primLayer_le A η d hHL hvan j (by omega))
    let L := lefschetzOpPowTo A η (d - j) (by omega : j + 2 * (d - j) = i)
    have hL_bij := bij_lpow_congr A η (j₂ := i) (by omega) _ (by omega) (hHL j (by omega))
    let e : PrimIdx d j ≃ PrimIdx d i :=
      ⟨fun t ↦ ⟨t.1 + (d - j), Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp t.2; omega)⟩,
       fun r ↦ ⟨r.1 - (d - j), Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp r.2; omega)⟩,
       fun _ ↦ Subtype.ext (by dsimp; omega),
       fun r ↦ Subtype.ext (by dsimp; have := Finset.mem_Icc.mp r.2; omega)⟩
    have hcomp_eq : primLayer A η d i = (fun t ↦ (primLayer A η d j t).map L) ∘ e.symm :=
      funext fun r ↦ (congrArg (primLayer A η d i) (e.apply_symm_apply r).symm).trans
        (primitiveLayer_map_pow A η d j i (d - j) (e.symm r).1 (by omega) _).symm
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, hcomp_eq]
    exact ⟨(iSupIndep_map_of_injective L hL_bij.1 hind_j).comp e.symm.injective, by
      dsimp only [Function.comp_def]
      rw [e.symm.surjective.iSup_comp (fun t ↦ (primLayer A η d j t).map L),
        ← Submodule.map_iSup, htop_j, Submodule.map_top, LinearMap.range_eq_top.mpr hL_bij.2]⟩

/-- **Canonical Hard Lefschetz Primitive Decomposition Equivalence**:
`⨁_{r = max(i - d, 0)}^{⌊i / 2⌋} Prim (i - 2 * r) ≃ₗ[K] H i` for every `0 ≤ i ≤ 2 * d`. -/
noncomputable def primitiveDecompEquiv {i : ℕ} (hi : i ≤ 2 * d) :
    (⨁ r : ↥(Finset.Icc (i - d) (i / 2)), ↥(primitiveSubmodule A η d (i - 2 * r.1))) ≃ₗ[K] H i :=
  let eSum := (DFinsupp.mapRange.linearEquiv fun r : PrimIdx d i ↦ LinearEquiv.ofBijective
    ((lefschetzOpPowTo A η r.1 (by have := (Finset.mem_Icc.mp r.2).2; omega)).submoduleMap
      (primitiveSubmodule A η d (i - 2 * r.1)))
    ⟨fun _ _ hxy ↦ Subtype.ext <| injective_lefschetzOpPowTo_of_le A η d hHL
      (by have := Finset.mem_Icc.mp r.2; omega) (by have := Finset.mem_Icc.mp r.2; omega) _
      (congrArg Subtype.val hxy), fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (primLayer A η d i))
      (isInternal_primitiveLayer A η d hHL hvan hi))
  LinearEquiv.ofBijective (primitiveDecompMap A η d i)
    ((congrArg DFunLike.coe <| DirectSum.linearMap_ext _ fun r ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eSum, primitiveDecompMap,
        DirectSum.lof_eq_of]; rfl : (primitiveDecompMap A η d i : _ → H i) = eSum) ▸ eSum.bijective)
end Van
end HL
section GradedEndo
variable (F : ∀ i, H i →ₗ[K] H i) (hF_one : F 0 A.one = A.one)
  (hF_cup : ∀ {i j k : ℕ} (h : i + j = k) (x : H i) (y : H j),
    F k (A.cup i j k h x y) = A.cup i j k h (F i x) (F j y))
include hF_one hF_cup
/-- **Exact `+2r` Frobenius weight shift under `L^r`**: `F j (L^r x) = q^r • L^r (F i x)`. -/
theorem gradedCupEndo_lefschetzOpPowTo {q : K} (hFη : F 2 η = q • η) {i j : ℕ} (r : ℕ)
    (h : i + 2 * r = j) (x : H i) :
    F j (lefschetzOpPowTo A η r h x) = q ^ r • lefschetzOpPowTo A η r h (F i x) := by
  have hpow : ∀ n : ℕ, F (2 * n) (A.cupPow η n) = q ^ n • A.cupPow η n := fun n ↦ by
    induction n with
    | zero => simp [GradedCupAlgebra.cupPow_zero, hF_one]
    | succ n ih =>
      change F _ (A.cup (2 * n) 2 (2 * (n + 1)) (by omega) (A.cupPow η n) η) = _
      rw [hF_cup _ (A.cupPow η n) η, ih, hFη, map_smul, LinearMap.map_smul, LinearMap.smul_apply,
        smul_smul, ← pow_succ']; rfl
  change F j (A.cup i (2 * r) j h x (A.cupPow η r)) = _
  rw [hF_cup h x (A.cupPow η r), hpow r, map_smul]; rfl

/-- **Frobenius shift for `L = L^1`**: `F (i + 2) (L i x) = q • L i (F i x)`. -/
theorem gradedCupEndo_lefschetzOp {q : K} (hFη : F 2 η = q • η) (i : ℕ) (x : H i) :
    F (i + 2) (lefschetzOp A η i x) = q • lefschetzOp A η i (F i x) := by
  simpa [lefschetzOpPowTo_one, pow_one] using
    gradedCupEndo_lefschetzOpPowTo A η F hF_one hF_cup hFη 1 rfl x

/-- Every graded cup endomorphism `F` scaling `η` by a unit `q : Kˣ` stabilizes `Prim i`. -/
theorem mapsTo_primitiveSubmodule_of_gradedCupEndo (d : ℕ) {q : Kˣ} (hFη : F 2 η = (q : K) • η)
    {i : ℕ} {x : H i} (hx : x ∈ primitiveSubmodule A η d i) :
    F i x ∈ primitiveSubmodule A η d i :=
  LinearMap.mem_ker.mpr <| (smul_eq_zero.mp <| by
    have hshift := gradedCupEndo_lefschetzOpPowTo A η F hF_one hF_cup hFη (d - i + 1) rfl x
    rw [LinearMap.mem_ker.mp hx, map_zero] at hshift; exact hshift.symm).resolve_left
    (pow_ne_zero _ q.ne_zero)

/-- **`F`-Equivariance of the Primitive Decomposition**: on summand `r`, `F i` acts as
`q^r • L^r ∘ F (i - 2 * r)` on `Prim (i - 2 * r)`. -/
theorem primitiveDecompEquiv_intertwine (d : ℕ)
    (hHL : ∀ (j : ℕ) (hj : j ≤ d), Function.Bijective (lefschetzOpPowTo A η (d - j)
      (by omega : j + 2 * (d - j) = 2 * d - j))) (hvan : ∀ k : ℕ, 2 * d < k → Subsingleton (H k))
    {q : Kˣ} (hFη : F 2 η = (q : K) • η) {i : ℕ} (hi : i ≤ 2 * d)
    (r : ↥(Finset.Icc (i - d) (i / 2))) (x : primitiveSubmodule A η d (i - 2 * r.1)) :
    F i (primitiveDecompEquiv A η d hHL hvan hi (DirectSum.of _ r x)) = (q : K) ^ r.1 •
      primitiveDecompEquiv A η d hHL hvan hi (DirectSum.of _ r ⟨F (i - 2 * r.1) x.1,
        mapsTo_primitiveSubmodule_of_gradedCupEndo A η F hF_one hF_cup d hFη x.2⟩) := by
  change F i (primitiveDecompMap A η d i (DirectSum.lof K _ _ r x)) = (q : K) ^ r.1 •
    primitiveDecompMap A η d i (DirectSum.lof K _ _ r ⟨F (i - 2 * r.1) x.1, _⟩)
  simpa [primitiveDecompMap] using
    gradedCupEndo_lefschetzOpPowTo A η F hF_one hF_cup hFη r.1 _ x.1

/-- **Hard Lefschetz Weight Equivalence**: under `L^{d - i} : H i ≃ H (2 * d - i)` with
`F 2 η = q • η`, `H (2 * d - i)` is pure of weight `2 * d - i` iff `H i` is pure of weight `i`. -/
theorem isIotaPunctuallyPure_hardLefschetz_iff (d : ℕ) (ι : K →+* ℂ) {q : ℕ} (hq : 1 ≤ q)
    {qK : K} (hqK : ι qK = (q : ℂ)) (hFη : F 2 η = qK • η) {i : ℕ} (hi : i ≤ d)
    (hbij : Function.Bijective (lefschetzOpPowTo A η (d - i)
      (by omega : i + 2 * (d - i) = 2 * d - i))) :
    Module.End.IsIotaPunctuallyPure ι q 1 ((2 * d - i : ℕ) : ℤ) (F (2 * d - i)) ↔
      Module.End.IsIotaPunctuallyPure ι q 1 (i : ℤ) (F i) := by
  let e := LinearEquiv.ofBijective (lefschetzOpPowTo A η (d - i) (by omega)) hbij
  have he : e.toLinearMap.comp ((qK ^ (d - i)) • F i) = (F (2 * d - i)).comp e.toLinearMap :=
    LinearMap.ext fun x ↦ by
      change lefschetzOpPowTo A η (d - i) _ ((qK ^ (d - i)) • F i x) =
        F (2 * d - i) (lefschetzOpPowTo A η (d - i) _ x)
      rw [map_smul, gradedCupEndo_lefschetzOpPowTo A η F hF_one hF_cup hFη (d - i) _ x]
  rw [← Module.End.isIotaPunctuallyPure_iff_of_linearEquiv e ι q 1 ((2 * d - i : ℕ) : ℤ) he]
  have htw := Module.End.isIotaPunctuallyPure_zpow_smul_iff
    (ι := ι) (q := q) (d := 1) hq hqK (i : ℤ) (-((d - i : ℕ) : ℤ)) (F i)
  rwa [show -(-((d - i : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) = ((d - i : ℕ) : ℤ) by ring, zpow_natCast,
    show (i : ℤ) - 2 * -((d - i : ℕ) : ℤ) = ((2 * d - i : ℕ) : ℤ) by omega] at htw

/-- **Weak + Hard Lefschetz Non-Middle-Degree Purity Reduction** (Deligne *Weil I*, §7):
if `j^* : H i(Y) →ₗ[K] H i(Y_t)` is `F`-equivariant injective and `H i(Y_t)` is pure of weight `i`
for all `i < d`, and `H(Y)` satisfies Hard Lefschetz, then `H i(Y)` is pure of weight `i` for all
non-middle `i ≠ d` (`0 ≤ i ≤ 2 * d`). -/
theorem weak_hard_lefschetz_nonMiddle_purity (d : ℕ) (ι : K →+* ℂ) {q : ℕ} (hq : 1 ≤ q)
    {qK : K} (hqK : ι qK = (q : ℂ)) (hFη : F 2 η = qK • η)
    (hHL : ∀ (j : ℕ) (hj : j ≤ d), Function.Bijective (lefschetzOpPowTo A η (d - j)
      (by omega : j + 2 * (d - j) = 2 * d - j)))
    {Ht : ℕ → Type*} [∀ i, AddCommGroup (Ht i)] [∀ i, Module K (Ht i)]
    (Ft : ∀ i, Ht i →ₗ[K] Ht i) (jstar : ∀ i, i < d → H i →ₗ[K] Ht i)
    (hj_inj : ∀ i (hi : i < d), Function.Injective (jstar i hi))
    (hj_comm : ∀ i (hi : i < d) (x : H i), Ft i (jstar i hi x) = jstar i hi (F i x))
    (hHt_pure : ∀ i, i < d → Module.End.IsIotaPunctuallyPure ι q 1 (i : ℤ) (Ft i))
    {i : ℕ} (_ : i ≤ 2 * d) (hi_ne : i ≠ d) :
    Module.End.IsIotaPunctuallyPure ι q 1 (i : ℤ) (F i) :=
  if hlt : i < d then isIotaPunctuallyPure_of_injective_intertwine (jstar i hlt) (hj_inj i hlt)
      (hj_comm i hlt) (hHt_pure i hlt)
  else by
    have hj : 2 * d - i < d := by omega
    have heq := (isIotaPunctuallyPure_hardLefschetz_iff A η F hF_one hF_cup d ι hq hqK hFη hj.le
      (hHL _ hj.le)).mpr (isIotaPunctuallyPure_of_injective_intertwine (jstar _ hj) (hj_inj _ hj)
        (hj_comm _ hj) (hHt_pure _ hj))
    rwa [show 2 * d - (2 * d - i) = i by omega] at heq
end GradedEndo
end Op
end HardLefschetz
/-! ### 2. Odd-Fiber Symplectic Picard–Lefschetz Monodromy and Full `Sp(E_red)` Generation -/
section SymplecticMonodromyFixed
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma alt_skew {ω : BilinForm K V} (hAlt : ω.IsAlt) (x y : V) : ω x y = -ω y x :=
  eq_neg_of_add_eq_zero_left <| by simpa [hAlt.self_eq_zero] using hAlt (x + y)

private lemma spTransvection_inv {ω : BilinForm K V} (hAlt : ω.IsAlt) (δ : V) (c : K) :
    (spTransvection ω hAlt δ c)⁻¹ = spTransvection ω hAlt δ (-c) :=
  inv_eq_of_mul_eq_one_right <| by simp [← spTransvection_add, spTransvection_zero_right]

private lemma spTransvection_smul_eq {ω : BilinForm K V} (hAlt : ω.IsAlt) (v : V) (c t : K) :
    spTransvection ω hAlt (c • v) t = spTransvection ω hAlt v (t * c ^ 2) :=
  Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp only [spTransvection_apply, ω.smul_right]; module

private lemma spTransvection_conj_mem {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {H : Subgroup (SymplecticAut ω)} {v : V} {g : SymplecticAut ω} (hg : g ∈ H)
    (hv : ∀ t : K, spTransvection ω hAlt v t ∈ H) (t : K) :
    spTransvection ω hAlt ((g : V ≃ₗ[K] V) v) t ∈ H := by
  rw [← conj_spTransvection ω hAlt]; exact H.mul_mem (H.mul_mem hg (hv t)) (H.inv_mem hg)

/-- Picard–Lefschetz monodromy subgroup `G₀ ≤ SymplecticAut ω` generated by
`spTransvection ω hAlt δ (±1)` for `δ ∈ Δ`. -/
@[expose] def picardLefschetzSubgroup (ω : BilinForm K V) (hAlt : ω.IsAlt) (Δ : Set V) :
    Subgroup (SymplecticAut ω) := Subgroup.closure
  {t | ∃ δ ∈ Δ, t = spTransvection ω hAlt δ 1 ∨ t = spTransvection ω hAlt δ (-1)}

/-- Submodule of vectors fixed pointwise by `G ≤ SymplecticAut ω`. -/
@[expose] def symplecticFixedSubmodule {ω : BilinForm K V} (G : Subgroup (SymplecticAut ω)) :
    Submodule K V where
  carrier := {v : V | ∀ g ∈ G, ((g : SymplecticAut ω) : V ≃ₗ[K] V) v = v}
  zero_mem' _ _ := map_zero _
  add_mem' hu hw g hg := by rw [map_add, hu g hg, hw g hg]
  smul_mem' _ _ hv g hg := by rw [map_smul, hv g hg]

/-- **Exact Picard–Lefschetz Invariant Subspace (`V^{G₀} = E^⊥`)**. -/
theorem symplecticFixedSubmodule_picardLefschetz_eq_orthogonal (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (Δ : Set V) : symplecticFixedSubmodule (picardLefschetzSubgroup ω hAlt Δ) =
      ω.orthogonal (Submodule.span K Δ) := by
  ext v; change (∀ g ∈ picardLefschetzSubgroup ω hAlt Δ, (g : V ≃ₗ[K] V) v = v) ↔ _
  rw [BilinForm.mem_orthogonal_iff]; refine ⟨fun hv w hw ↦ ?_, fun hv g hg ↦ ?_⟩
  · exact (Submodule.span_le.mpr (fun δ hδ ↦ LinearMap.mem_ker.mpr <| by
      have hfix := hv _ (Subgroup.subset_closure ⟨δ, hδ, Or.inl rfl⟩)
      rw [spTransvection_apply, one_smul, add_eq_left, smul_eq_zero] at hfix
      rcases hfix with hvδ | rfl <;> [exact hAlt.isRefl v δ hvδ; exact ω.zero_left v]) :
      Submodule.span K Δ ≤ LinearMap.ker (ω.flip v)) hw
  · refine Subgroup.closure_induction (fun t ht ↦ ?_) rfl (fun a b _ _ ha hb ↦ by
      change (a : V ≃ₗ[K] V) ((b : V ≃ₗ[K] V) v) = v; rw [hb, ha]) (fun a _ ha ↦
      (a : V ≃ₗ[K] V).injective <| (congrArg (fun x : SymplecticAut ω ↦ (x : V ≃ₗ[K] V) v)
        (mul_inv_cancel a)).trans ha.symm) hg
    rcases ht with ⟨δ, hδ, rfl | rfl⟩ <;>
      have hvδ : ω v δ = 0 := hAlt.isRefl δ v (hv δ (Submodule.subset_span hδ)) <;>
      rw [spTransvection_apply, hvδ, zero_smul, smul_zero, add_zero]
end SymplecticMonodromyFixed
/-- Vanishing-cycle span `E = Submodule.span K Δ`. -/
@[expose] def vanishingSubmodule (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (Δ : Set V) : Submodule K V := Submodule.span K Δ
section SymplecticMonodromy
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Vanishing radical `E_rad := E ⊓ E^⊥` inside `V`. -/
@[expose] def vanishingRadical (ω : BilinForm K V) (Δ : Set V) : Submodule K V :=
  vanishingSubmodule K Δ ⊓ ω.orthogonal (vanishingSubmodule K Δ)

/-- Exact identification `E_rad = E ⊓ V^{G₀}`. -/
theorem vanishingRadical_eq_inf_fixedSubmodule (ω : BilinForm K V) (hAlt : ω.IsAlt) (Δ : Set V) :
    vanishingRadical ω Δ = vanishingSubmodule K Δ ⊓
      symplecticFixedSubmodule (picardLefschetzSubgroup ω hAlt Δ) := by
  rw [vanishingRadical, vanishingSubmodule, symplecticFixedSubmodule_picardLefschetz_eq_orthogonal]

/-- Vanishing radical viewed inside `E = vanishingSubmodule K Δ`. -/
@[expose] def vanishingRadicalInSpan (ω : BilinForm K V) (Δ : Set V) :
    Submodule K (vanishingSubmodule K Δ) :=
  (vanishingRadical ω Δ).comap (vanishingSubmodule K Δ).subtype

/-- `vanishingRadicalInSpan ω Δ` is the exact radical `(ω|_E)^⊥` of `ω|_E`. -/
theorem vanishingRadicalInSpan_eq_radical_restrict (ω : BilinForm K V) (Δ : Set V) :
    vanishingRadicalInSpan ω Δ = (ω.restrict (vanishingSubmodule K Δ)).orthogonal ⊤ := by
  ext ⟨u, hu⟩; simp [vanishingRadicalInSpan, vanishingRadical, BilinForm.mem_orthogonal_iff]

/-- Reduced vanishing-cycle space `E_red := E ⧸ E_rad`. -/
abbrev reducedVanishingSpace (ω : BilinForm K V) (Δ : Set V) : Type _ :=
  (vanishingSubmodule K Δ) ⧸ (vanishingRadicalInSpan ω Δ)

/-- Canonical quotient projection `E →ₗ[K] E_red`. -/
@[expose] def reducedVanishingMk (ω : BilinForm K V) (Δ : Set V) :
    vanishingSubmodule K Δ →ₗ[K] reducedVanishingSpace ω Δ := (vanishingRadicalInSpan ω Δ).mkQ
section ReducedQuotient
variable (ω : BilinForm K V) (hAlt : ω.IsAlt) (Δ : Set V)
/-- Induced alternating bilinear form `ω_red` on `E_red = E ⧸ E_rad`. -/
@[expose] noncomputable def reducedSymplecticForm : BilinForm K (reducedVanishingSpace ω Δ) :=
  let liftR : vanishingSubmodule K Δ →ₗ[K] (reducedVanishingSpace ω Δ →ₗ[K] K) :=
    ⟨⟨fun u ↦ (vanishingRadicalInSpan ω Δ).liftQ (ω.restrict (vanishingSubmodule K Δ) u)
        fun _ hw ↦ LinearMap.mem_ker.mpr ((BilinForm.mem_orthogonal_iff.mp hw.2) u.1 u.2),
      fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by simp⟩,
      fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by simp⟩
  (vanishingRadicalInSpan ω Δ).liftQ liftR fun u hu ↦ LinearMap.mem_ker.mpr <| LinearMap.ext
    fun q ↦ Submodule.Quotient.induction_on _ q fun w ↦
      hAlt.isRefl w.1 u.1 ((BilinForm.mem_orthogonal_iff.mp hu.2) w.1 w.2)

/-- Evaluation of `reducedSymplecticForm` on quotient classes. -/
@[scoped simp] theorem reducedSymplecticForm_mk (u w : vanishingSubmodule K Δ) :
    reducedSymplecticForm ω hAlt Δ (reducedVanishingMk ω Δ u) (reducedVanishingMk ω Δ w) =
      ω u.1 w.1 := by simp [reducedSymplecticForm, reducedVanishingMk]

/-- `reducedSymplecticForm` is alternating. -/
theorem reducedSymplecticForm_isAlt : (reducedSymplecticForm ω hAlt Δ).IsAlt :=
  fun q ↦ Quotient.inductionOn q fun u ↦ (reducedSymplecticForm_mk ω hAlt Δ u u).trans (hAlt u.1)

/-- `reducedSymplecticForm` is nondegenerate on `E_red = E ⧸ E_rad`. -/
theorem reducedSymplecticForm_nondegenerate : (reducedSymplecticForm ω hAlt Δ).Nondegenerate :=
  ((reducedSymplecticForm_isAlt ω hAlt Δ).isRefl).nondegenerate_iff_separatingLeft.mpr fun q ↦
    Submodule.Quotient.induction_on _ q fun u hq ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨u.2, BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        hAlt.isRefl u.1 w ((reducedSymplecticForm_mk ω hAlt Δ u ⟨w, hw⟩).symm.trans (hq _))⟩

/-- Every transvection `spTransvection ω hAlt δ c` (`δ ∈ Δ`) stabilizes `E = span K Δ`. -/
theorem spTransvection_mem_vanishingSubmodule {δ : V} (hδ : δ ∈ Δ) (c : K) {v : V}
    (hv : v ∈ vanishingSubmodule K Δ) :
    (spTransvection ω hAlt δ c : V ≃ₗ[K] V) v ∈ vanishingSubmodule K Δ := by
  rw [spTransvection_apply]; exact Submodule.add_mem _ hv
    (Submodule.smul_mem _ c (Submodule.smul_mem _ (ω v δ) (Submodule.subset_span hδ)))

/-- Every element of `picardLefschetzSubgroup ω hAlt Δ` stabilizes `E` and fixes `E_rad`. -/
theorem picardLefschetzSubgroup_stabilizes_vanishing {g : SymplecticAut ω}
    (hg : g ∈ picardLefschetzSubgroup ω hAlt Δ) :
    (∀ v ∈ vanishingSubmodule K Δ, (g : V ≃ₗ[K] V) v ∈ vanishingSubmodule K Δ) ∧
      (∀ v ∈ vanishingRadical ω Δ, (g : V ≃ₗ[K] V) v = v) := by
  have hstab : (∀ v ∈ vanishingSubmodule K Δ, (g : V ≃ₗ[K] V) v ∈ vanishingSubmodule K Δ) ∧
      (∀ v ∈ vanishingSubmodule K Δ,
        ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) v ∈ vanishingSubmodule K Δ) :=
    Subgroup.closure_induction (fun _ ⟨δ, hδ, ht⟩ ↦ by rcases ht with rfl | rfl <;>
        exact ⟨fun _ ↦ spTransvection_mem_vanishingSubmodule ω hAlt Δ hδ _, fun _ hv ↦ by
          rw [spTransvection_inv]; exact spTransvection_mem_vanishingSubmodule ω hAlt Δ hδ _ hv⟩)
      ⟨fun _ h ↦ h, fun _ h ↦ h⟩ (fun _ _ _ _ ha hb ↦ ⟨fun _ h ↦ ha.1 _ (hb.1 _ h), fun _ h ↦ by
        rw [mul_inv_rev]; exact hb.2 _ (ha.2 _ h)⟩) (fun _ _ ha ↦ ⟨ha.2, fun _ h ↦ by
        rw [inv_inv]; exact ha.1 _ h⟩) hg
  exact ⟨hstab.1, fun _ hv ↦ ((vanishingRadical_eq_inf_fixedSubmodule ω hAlt Δ ▸ hv).2) g hg⟩

/-- Any `g ∈ SymplecticAut ω` stabilizing `E` together with `g⁻¹` descends to
`SymplecticAut (reducedSymplecticForm ω hAlt Δ)`. -/
@[expose] noncomputable def descendSymplecticAut (g : SymplecticAut ω)
    (hgE : ∀ x ∈ vanishingSubmodule K Δ, (g : V ≃ₗ[K] V) x ∈ vanishingSubmodule K Δ)
    (hginvE : ∀ x ∈ vanishingSubmodule K Δ, ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) x ∈
      vanishingSubmodule K Δ) : SymplecticAut (reducedSymplecticForm ω hAlt Δ) := by
  let restr (h : SymplecticAut ω) (hh : ∀ x ∈ vanishingSubmodule K Δ,
      (h : V ≃ₗ[K] V) x ∈ vanishingSubmodule K Δ) : vanishingSubmodule K Δ →ₗ[K] _ :=
    ⟨⟨fun u ↦ ⟨(h : V ≃ₗ[K] V) u.1, hh u.1 u.2⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
      fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩
  let R := vanishingRadicalInSpan ω Δ
  have hrad (h : SymplecticAut ω) hh (hhinv : ∀ x ∈ vanishingSubmodule K Δ,
      ((h⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) x ∈ vanishingSubmodule K Δ) :
      R ≤ R.comap (restr h hh) := fun u hu ↦ ⟨(restr h hh u).2,
    BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      have hc : (h : V ≃ₗ[K] V) (((h⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) w) = w := by simp
      change ω w ((h : V ≃ₗ[K] V) u.1) = 0; rw [← hc, symplecticAut_preserve h]
      exact (BilinForm.mem_orthogonal_iff.mp hu.2) _ (hhinv w hw)⟩
  have hqinv (a b : SymplecticAut ω) ha hb hra hrb (hab : a * b = 1) :
      (Submodule.mapQ R R (restr a ha) hra).comp (Submodule.mapQ R R (restr b hb) hrb) = .id :=
    LinearMap.ext fun q ↦ Quotient.inductionOn q fun u ↦
      congrArg (reducedVanishingMk ω Δ) <| Subtype.ext <| by
        simpa [restr] using congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) u.1) hab
  exact ⟨LinearEquiv.ofLinearMap (Submodule.mapQ R R (restr g hgE) (hrad g hgE hginvE))
    (Submodule.mapQ R R (restr g⁻¹ hginvE) (hrad g⁻¹ hginvE (by simpa using hgE)))
    (hqinv g g⁻¹ _ _ _ _ (mul_inv_cancel g)) (hqinv g⁻¹ g _ _ _ _ (inv_mul_cancel g)),
    fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u₁ u₂ ↦
      (reducedSymplecticForm_mk ω hAlt Δ (restr g hgE u₁) (restr g hgE u₂)).trans <|
        (symplecticAut_preserve g u₁.1 u₂.1).trans (reducedSymplecticForm_mk ω hAlt Δ u₁ u₂).symm⟩

/-- Action of `descendSymplecticAut` on quotient classes. -/
@[scoped simp] theorem descendSymplecticAut_mk (g : SymplecticAut ω)
    (hgE : ∀ x ∈ vanishingSubmodule K Δ, (g : V ≃ₗ[K] V) x ∈ vanishingSubmodule K Δ)
    (hginvE : ∀ x ∈ vanishingSubmodule K Δ, ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) x ∈
      vanishingSubmodule K Δ) (u : vanishingSubmodule K Δ) :
    ((descendSymplecticAut ω hAlt Δ g hgE hginvE : SymplecticAut (reducedSymplecticForm ω hAlt Δ)) :
      reducedVanishingSpace ω Δ ≃ₗ[K] reducedVanishingSpace ω Δ) (reducedVanishingMk ω Δ u) =
    reducedVanishingMk ω Δ ⟨(g : V ≃ₗ[K] V) u.1, hgE u.1 u.2⟩ := rfl

/-- Every symplectic transvection `spTransvection ω hAlt δ c` (`δ ∈ Δ`) descends to
`spTransvection ω_red hAlt_red δ̄ c` on `E_red`. -/
theorem descendSymplecticAut_spTransvection {δ : V} (hδ : δ ∈ Δ) (c : K) :
    descendSymplecticAut ω hAlt Δ (spTransvection ω hAlt δ c)
      (fun _ hv ↦ spTransvection_mem_vanishingSubmodule ω hAlt Δ hδ c hv)
      (fun _ hv ↦ by
        rw [spTransvection_inv]; exact spTransvection_mem_vanishingSubmodule ω hAlt Δ hδ (-c) hv) =
      spTransvection (reducedSymplecticForm ω hAlt Δ) (reducedSymplecticForm_isAlt ω hAlt Δ)
        (reducedVanishingMk ω Δ ⟨δ, Submodule.subset_span hδ⟩) c :=
  Subtype.ext <| LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun u ↦ by
    let E := reducedVanishingSpace ω Δ
    change ((descendSymplecticAut ω hAlt Δ _ _ _ : SymplecticAut (reducedSymplecticForm ω hAlt Δ)) :
        E ≃ₗ[K] E) (reducedVanishingMk ω Δ u) =
      ((spTransvection (reducedSymplecticForm ω hAlt Δ) (reducedSymplecticForm_isAlt ω hAlt Δ) _ c :
        SymplecticAut (reducedSymplecticForm ω hAlt Δ)) : E ≃ₗ[K] E) (reducedVanishingMk ω Δ u)
    rw [descendSymplecticAut_mk, show (⟨(spTransvection ω hAlt δ c : V ≃ₗ[K] V) u.1,
        spTransvection_mem_vanishingSubmodule ω hAlt Δ hδ c u.2⟩ : vanishingSubmodule K Δ) =
        u + c • (ω u.1 δ • ⟨δ, Submodule.subset_span hδ⟩) from
        Subtype.ext (spTransvection_apply _ _ _ _ _),
      map_add, map_smul, map_smul, spTransvection_apply, reducedSymplecticForm_mk]

/-- Canonical descent homomorphism `G₀ →* SymplecticAut ω_red`. -/
@[expose] noncomputable def picardLefschetzDescentHom :
    picardLefschetzSubgroup ω hAlt Δ →* SymplecticAut (reducedSymplecticForm ω hAlt Δ) where
  toFun g := descendSymplecticAut ω hAlt Δ g.1
    (picardLefschetzSubgroup_stabilizes_vanishing ω hAlt Δ g.2).1
    (picardLefschetzSubgroup_stabilizes_vanishing ω hAlt Δ (Subgroup.inv_mem _ g.2)).1
  map_one' := Subtype.ext <| LinearEquiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| LinearEquiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Reduced Picard–Lefschetz monodromy subgroup `G₀_red ≤ SymplecticAut ω_red`. -/
@[expose] noncomputable def reducedPicardLefschetzSubgroup :
    Subgroup (SymplecticAut (reducedSymplecticForm ω hAlt Δ)) :=
  (picardLefschetzDescentHom ω hAlt Δ).range

/-- For every `δ ∈ Δ`, `spTransvection ω_red hAlt_red δ̄ 1 ∈ reducedPicardLefschetzSubgroup`. -/
theorem spTransvection_mem_reducedPicardLefschetzSubgroup {δ : V} (hδ : δ ∈ Δ) :
    spTransvection (reducedSymplecticForm ω hAlt Δ) (reducedSymplecticForm_isAlt ω hAlt Δ)
      (reducedVanishingMk ω Δ ⟨δ, Submodule.subset_span hδ⟩) 1 ∈
    reducedPicardLefschetzSubgroup ω hAlt Δ :=
  ⟨⟨spTransvection ω hAlt δ 1, Subgroup.subset_closure ⟨δ, hδ, Or.inl rfl⟩⟩,
    descendSymplecticAut_spTransvection ω hAlt Δ hδ 1⟩
end ReducedQuotient
/-- **Single-Orbit-Up-To-Sign Connectedness of `nonOrthoGraph`** (Deligne *Weil I*, §5.4). -/
theorem connected_nonOrthoGraph_of_single_orbit_up_to_sign {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) (S : Finset V) [Nontrivial V]
    (hSpan : Submodule.span K (S : Set V) = ⊤)
    (hOrbit : ∀ v ∈ S, ∀ w ∈ S, ∃ g ∈ spTransvectionSubgroupOn ω hAlt (S : Set V),
      (g : V ≃ₗ[K] V) v = w ∨ (g : V ≃ₗ[K] V) v = -w) : (nonOrthoGraph ω hAlt S).Connected := by
  have hS_nz : ∀ v ∈ S, v ≠ 0 := fun v hv hv0 ↦ by
    obtain ⟨_, hx0⟩ := exists_ne (0 : V)
    have hbot : Submodule.span K (S : Set V) = ⊥ := Submodule.span_eq_bot.mpr fun w hw ↦ by
      rcases hOrbit v hv w hw with ⟨_, _, hgw | hgw⟩
      · rw [← hgw, hv0, map_zero]
      · rw [hv0, map_zero] at hgw; exact neg_eq_zero.mp hgw.symm
    exact hx0 ((Submodule.mem_bot K).mp (hbot ▸ hSpan ▸ Submodule.mem_top))
  obtain ⟨v₀, hv₀⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    obtain ⟨_, hx⟩ := exists_ne (0 : V); rw [hemp, Finset.coe_empty, Submodule.span_empty] at hSpan
    exact hx ((Submodule.mem_bot K).mp (hSpan ▸ Submodule.mem_top))
  have : Nonempty {v // v ∈ S} := ⟨⟨v₀, hv₀⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_; by_contra hnot
  let G := nonOrthoGraph ω hAlt S
  let V₁ := Submodule.span K {u | ∃ c : {v // v ∈ S}, G.Reachable a c ∧ u = c.1}
  let V₂ := Submodule.span K {u | ∃ c : {v // v ∈ S}, ¬G.Reachable a c ∧ u = c.1}
  have hOrtho : ∀ u ∈ V₁, ∀ w ∈ V₂, ω u w = 0 := fun u hu w hw ↦
    (Submodule.span_le.mpr (fun _ ⟨c₁, hc₁, h₁⟩ ↦ by
      subst h₁; exact LinearMap.mem_ker.mpr <| (Submodule.span_le.mpr (fun _ ⟨c₂, hc₂, h₂⟩ ↦ by
        subst h₂; exact LinearMap.mem_ker.mpr
          (not_not.mp fun hne ↦ hc₂ (hc₁.trans (SimpleGraph.Adj.reachable hne)))) :
        V₂ ≤ LinearMap.ker (ω c₁.1)) hw) : V₁ ≤ LinearMap.ker (ω.flip w)) hu
  have hSsub : (S : Set V) ⊆ (V₁ : Set V) ∪ (V₂ : Set V) := fun s hs ↦
    (em (G.Reachable a ⟨s, hs⟩)).imp (fun h ↦ Submodule.subset_span ⟨⟨s, hs⟩, h, rfl⟩)
      (fun h ↦ Submodule.subset_span ⟨⟨s, hs⟩, h, rfl⟩)
  obtain ⟨g, hg, hgab⟩ := hOrbit a.1 a.2 b.1 b.2
  have hbV₁ : b.1 ∈ V₁ :=
    have ha := (mem_submodules_of_mem_spTransvectionSubgroupOn hAlt hOrtho hSsub hg).1 a.1
      (Submodule.subset_span ⟨a, SimpleGraph.Reachable.refl a, rfl⟩)
    hgab.elim (· ▸ ha) fun hn ↦ by simpa [hn] using V₁.neg_mem ha
  refine hS_nz b.1 b.2 ((hAlt.isRefl.nondegenerate_iff_separatingLeft.mp hNondeg) b.1 fun y ↦
    (Submodule.span_le.mpr (fun s hs ↦ LinearMap.mem_ker.mpr <| (hSsub hs).elim
      (fun hs₁ ↦ hAlt.isRefl s b.1 (hOrtho s hs₁ b.1 (Submodule.subset_span ⟨b, hnot, rfl⟩)))
      (hOrtho b.1 hbV₁ s)) : Submodule.span K (S : Set V) ≤ LinearMap.ker (ω b.1))
      (hSpan ▸ Submodule.mem_top))

private lemma spTransvection_polarization {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {u v : V} (huv : ω u v = 0) (s : K) : spTransvection ω hAlt u (-(2 * s)) *
      (spTransvection ω hAlt (u + v) s * spTransvection ω hAlt (u - v) s) =
      spTransvection ω hAlt v (2 * s) :=
  Subtype.ext <| LinearEquiv.ext fun _ ↦ by
    have hvu := hAlt.isRefl u v huv
    have ha : ω (u - v) (u + v) = 0 := by simp [ω.add_right, hAlt.self_eq_zero, huv, hvu]
    have hu : ω (u - v) u = 0 := by simp [hAlt.self_eq_zero, hvu]
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, spTransvection_apply, ω.add_left, ω.smul_left,
      ha, hu, hAlt.self_eq_zero, hvu, mul_zero, add_zero, ω.add_right, ω.sub_right]; module

private lemma spTransvection_subspace_step {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (h2 : (2 : K) ≠ 0) {H : Subgroup (SymplecticAut ω)} {W : Submodule K V}
    (hW : ∀ w ∈ W, ∀ t : K, spTransvection ω hAlt w t ∈ H)
    {z : V} (hz : ∀ t : K, spTransvection ω hAlt z t ∈ H) {w₀ : V} (hw₀W : w₀ ∈ W)
    (hw₀z : ω w₀ z ≠ 0) :
    ∀ v ∈ W ⊔ Submodule.span K {z}, ∀ t : K, spTransvection ω hAlt v t ∈ H := by
  have hscale {v : V} (c : K) (hv : ∀ t, spTransvection ω hAlt v t ∈ H) (t) :
      spTransvection ω hAlt (c • v) t ∈ H := (spTransvection_smul_eq hAlt ..) ▸ hv _
  have hconj {a b : V} (hab : ω a b ≠ 0) (ha : ∀ t, spTransvection ω hAlt a t ∈ H)
      (hb : ∀ t, spTransvection ω hAlt b t ∈ H) (t) : spTransvection ω hAlt (a + b) t ∈ H :=
    (show (spTransvection ω hAlt a (-(ω a b)⁻¹) : V ≃ₗ[K] V) b = a + b by
      rw [spTransvection_apply, alt_skew hAlt b a, smul_smul, neg_mul, mul_neg, neg_neg,
        inv_mul_cancel₀ hab, one_smul, add_comm]) ▸ spTransvection_conj_mem hAlt (ha _) hb t
  have hsum : ∀ u ∈ W, ∀ t, spTransvection ω hAlt (u + z) t ∈ H := fun u huW ↦ by
    by_cases huz : ω u z = 0
    · by_cases hw₀u : ω w₀ u = 0
      · exact (show (spTransvection ω hAlt w₀ ((ω w₀ z)⁻¹) : V ≃ₗ[K] V) ((w₀ + u) + z) = u + z by
          rw [spTransvection_apply, ω.add_left, ω.add_left, hAlt.self_eq_zero,
            hAlt.isRefl w₀ u hw₀u, alt_skew hAlt z w₀, zero_add, zero_add, smul_smul, mul_neg,
            inv_mul_cancel₀ hw₀z]; module) ▸ spTransvection_conj_mem hAlt (hW w₀ hw₀W _)
          (hconj (by simpa [ω.add_left, huz] using hw₀z) (hW _ (W.add_mem hw₀W huW)) hz)
      · have huw₀ : ω u w₀ ≠ 0 := fun h ↦ hw₀u (hAlt.isRefl u w₀ h)
        let f := (ω u w₀)⁻¹ • w₀; let α := ω z f; let z₀ := z - α • u
        have hef : ω u f = 1 := by simp [f, ω.smul_right, inv_mul_cancel₀ huw₀]
        have hfe : ω f u = -1 := by rw [alt_skew hAlt, hef]
        have hα : α ≠ 0 := by
          simp only [α, f, ω.smul_right]
          exact mul_ne_zero (inv_ne_zero huw₀) fun h ↦ hw₀z (hAlt.isRefl z w₀ h)
        have hz₀e : ω z₀ u = 0 := by simp [z₀, hAlt.isRefl u z huz, hAlt.self_eq_zero]
        have hz₀f : ω z₀ f = 0 := by simp [z₀, α, hef]
        let S : K → SymplecticAut ω := fun l ↦
          spTransvection ω hAlt u l⁻¹ * spTransvection ω hAlt f l * spTransvection ω hAlt u l⁻¹
        have hSH (l) : S l ∈ H :=
          H.mul_mem (H.mul_mem (hW u huW _) (hW f (W.smul_mem _ hw₀W) _)) (hW u huW _)
        have hS_z₀ (l) : (S l : V ≃ₗ[K] V) z₀ = z₀ := by
          simp [S, Subgroup.coe_mul, spTransvection_apply, hz₀e, hz₀f]
        have hS_e {l : K} (hl : l ≠ 0) : (S l : V ≃ₗ[K] V) u = l • f := by
          simp [S, Subgroup.coe_mul, spTransvection_apply, hAlt.self_eq_zero, hef, hfe, hl]
        have hS_f {l : K} (hl : l ≠ 0) : (S l : V ≃ₗ[K] V) f = -l⁻¹ • u := by
          simp only [S, Subgroup.coe_mul, mul_apply_eq_comp, spTransvection_apply, hfe,
            ω.add_left, ω.smul_left, hAlt.self_eq_zero, hef, smul_smul, mul_neg, mul_one, zero_add,
            mul_inv_cancel₀ hl, neg_one_smul, add_neg_cancel_comm, ω.neg_left, neg_zero]; module
        have hz_eq : z = α • u + z₀ := by simp [z₀]
        by_cases hγ : α + 1 = 0
        · have hα1 : α = -1 := eq_neg_of_add_eq_zero_left hγ
          have hD : ((S 1 * S 1 : SymplecticAut ω) : V ≃ₗ[K] V) z = u + z₀ := by
            simp only [Subgroup.coe_mul, mul_apply_eq_comp]; rw [hz_eq, map_add, map_smul, map_add,
              map_smul, hS_e one_ne_zero, one_smul, hS_f one_ne_zero, hS_z₀, hS_z₀, hα1]
            simp only [inv_one, neg_one_smul, neg_neg]
          intro t; have hpol := spTransvection_polarization hAlt (hAlt.isRefl z₀ u hz₀e) (t * 2⁻¹)
          rw [show 2 * (t * 2⁻¹) = t by field_simp] at hpol
          rw [show u + z = z₀ by rw [hz_eq, hα1]; module, ← hpol]
          exact H.mul_mem (hW u huW _) (H.mul_mem
            ((hD ▸ spTransvection_conj_mem hAlt (H.mul_mem (hSH 1) (hSH 1)) hz) _)
            ((show u - z₀ = (-1 : K) • z by rw [hz_eq, hα1]; module) ▸ hscale (-1) hz _))
        · let l : K := α / (α + 1)
          exact (show ((S l * S (-1) : SymplecticAut ω) : V ≃ₗ[K] V) z = u + z by
            simp only [Subgroup.coe_mul, mul_apply_eq_comp]; rw [hz_eq, map_add, map_smul, map_add,
              map_smul, hS_e (neg_ne_zero.mpr one_ne_zero), neg_one_smul, map_neg,
              hS_f (div_ne_zero hα hγ), hS_z₀, hS_z₀, neg_smul, neg_neg, smul_smul,
              show α * l⁻¹ = α + 1 by simp only [l]; field_simp]; module) ▸
            spTransvection_conj_mem hAlt (H.mul_mem (hSH l) (hSH (-1))) hz
    · exact hconj huz (hW u huW) hz
  intro v hv t; obtain ⟨u, huW, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; by_cases hc : c = 0
  · subst hc; simpa using hW u huW t
  · rw [show u + c • z = c • (c⁻¹ • u + z) by simp [smul_add, hc]]
    exact hscale c (hsum (c⁻¹ • u) (W.smul_mem c⁻¹ huW)) t

/-- **Full `Sp(V, ω)` Transvection Generation from Connected Non-Orthogonality Graph**
(Deligne *Weil I*, §5.4 / Kazhdan–Margulis). -/
theorem spTransvectionSubgroupOn_eq_top_of_connected_nonOrthoGraph [FiniteDimensional K V]
    {ω : BilinForm K V} (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) (h2 : (2 : K) ≠ 0)
    (S : Finset V) (hSpan : Submodule.span K (S : Set V) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) :
    spTransvectionSubgroupOn ω hAlt (S : Set V) = ⊤ := by
  classical
  let H := spTransvectionSubgroupOn ω hAlt (S : Set V)
  have hS_in_H : ∀ s ∈ S, ∀ t : K, spTransvection ω hAlt s t ∈ H :=
    fun s hs t ↦ Subgroup.subset_closure ⟨s, hs, t, rfl⟩
  suffices hall : ∀ v : V, ∀ t : K, spTransvection ω hAlt v t ∈ H from
    eq_top_iff.mpr <| (spTransvectionSubgroup_eq_top hAlt hNondeg).symm ▸
      (Subgroup.closure_le _).mpr fun _ ⟨_, _, h⟩ ↦ h ▸ hall _ _
  have hgrow : ∀ A : Finset V, A ⊆ S → A.Nonempty →
      (∀ w ∈ Submodule.span K (A : Set V), ∀ t : K, spTransvection ω hAlt w t ∈ H) →
      ∀ v : V, ∀ t : K, spTransvection ω hAlt v t ∈ H := fun A ↦ by
    induction hcard : S.card - A.card generalizing A with
    | zero => intro hAS _ hA v t; rw [Finset.eq_of_subset_of_card_le hAS (by omega), hSpan] at hA
              exact hA v Submodule.mem_top t
    | succ k ih =>
      intro hAS ⟨a, haA⟩ hA
      obtain ⟨b, hbSA⟩ : (S \ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨p⟩ := hConn ⟨a, hAS haA⟩ ⟨b, (Finset.mem_sdiff.mp hbSA).1⟩
      have hexit : ∀ {v₀ v₁ : {v // v ∈ S}}, (nonOrthoGraph ω hAlt S).Walk v₀ v₁ → v₀.1 ∈ A →
          v₁.1 ∉ A → ∃ u ∈ A, ∃ z ∈ S, z ∉ A ∧ ω u z ≠ 0 := fun p ↦ by
        induction p with
        | nil => exact fun h0 h1 ↦ absurd h0 h1
        | @cons x y _ hadj _ ihp => exact fun h0 h1 ↦
            if hyA : y.1 ∈ A then ihp hyA h1 else ⟨x.1, h0, y.1, y.2, hyA, hadj⟩
      obtain ⟨u, huA, z, hzS, hzA, huz⟩ := hexit p haA (Finset.mem_sdiff.mp hbSA).2
      refine ih (insert z A) (by rw [Finset.card_insert_of_notMem hzA]; omega)
        (Finset.insert_subset hzS hAS) (Finset.insert_nonempty z A) fun w hw t ↦
          spTransvection_subspace_step hAlt h2 hA (hS_in_H z hzS) (Submodule.subset_span huA)
            huz w (by rwa [Finset.coe_insert, Submodule.span_insert, sup_comm] at hw) t
  obtain ⟨v₀⟩ := hConn.nonempty
  refine hgrow {v₀.1} (Finset.singleton_subset_iff.mpr v₀.2) (Finset.singleton_nonempty v₀.1)
    fun w hw t ↦ by obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa using hw)
                    rw [spTransvection_smul_eq hAlt]; exact hS_in_H v₀.1 v₀.2 _

/-- **Odd-Fiber Big Monodromy Theorem** (Deligne *Weil I*, §5.4 / Kazhdan–Margulis):
on `(E_red, ω_red)` over a field with `2 ≠ 0`, connected `nonOrthoGraph ω_red Δbar` with
`span Δbar = ⊤` yields irreducibility of `G₀_red` and full `Sp(E_red)` transvection generation. -/
theorem reducedPicardLefschetz_bigMonodromy [FiniteDimensional K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (h2 : (2 : K) ≠ 0) (Δ : Set V)
    [Nontrivial (reducedVanishingSpace ω Δ)] (Δbar : Finset (reducedVanishingSpace ω Δ))
    (hΔbar_mem : ∀ q ∈ Δbar, ∃ δ, ∃ (hδ : δ ∈ Δ),
      q = reducedVanishingMk ω Δ ⟨δ, Submodule.subset_span hδ⟩)
    (hSpan : Submodule.span K (Δbar : Set (reducedVanishingSpace ω Δ)) = ⊤)
    (hConn : (nonOrthoGraph (reducedSymplecticForm ω hAlt Δ)
      (reducedSymplecticForm_isAlt ω hAlt Δ) Δbar).Connected) :
    ActsIrreducibly (reducedPicardLefschetzSubgroup ω hAlt Δ) ∧
      spTransvectionSubgroupOn (reducedSymplecticForm ω hAlt Δ)
        (reducedSymplecticForm_isAlt ω hAlt Δ)
        {w : reducedVanishingSpace ω Δ | ∃ g ∈ reducedPicardLefschetzSubgroup ω hAlt Δ, ∃ q ∈ Δbar,
          w = (g : reducedVanishingSpace ω Δ ≃ₗ[K] reducedVanishingSpace ω Δ) q} = ⊤ :=
  have hAlt_r := reducedSymplecticForm_isAlt ω hAlt Δ
  have hNondeg_r := reducedSymplecticForm_nondegenerate ω hAlt Δ
  ⟨actsIrreducibly_of_connected_nonOrthoGraph hAlt_r hNondeg_r hSpan hConn fun q hq ↦ by
      obtain ⟨δ, hδ, rfl⟩ := hΔbar_mem q hq
      exact spTransvection_mem_reducedPicardLefschetzSubgroup ω hAlt Δ hδ,
   eq_top_iff.mpr <| (spTransvectionSubgroupOn_eq_top_of_connected_nonOrthoGraph hAlt_r hNondeg_r h2
      Δbar hSpan hConn).symm ▸ (Subgroup.closure_le _).mpr fun _ ⟨q, hq, t, hg⟩ ↦
      hg ▸ Subgroup.subset_closure ⟨q, ⟨1, Subgroup.one_mem _, q, hq, rfl⟩, t, rfl⟩⟩
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Symplectic Lie algebra `sp(V, ω)` of `ω`-skew-adjoint endomorphisms of `V`. -/
abbrev spLieSubalgebra (ω : BilinForm K V) : LieSubalgebra K (Module.End K V) :=
  skewAdjointLieSubalgebra ω

/-- Every Picard–Lefschetz variation `symplecticPLVariation ω δ c` lies in `spLieSubalgebra ω`. -/
theorem symplecticPLVariation_mem_spLieSubalgebra (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : V) (c : K) : symplecticPLVariation ω δ c ∈ spLieSubalgebra ω := fun x y ↦ by
  change ω (symplecticPLVariation ω δ c x) y = -(ω x (symplecticPLVariation ω δ c y))
  simp only [symplecticPLVariation_apply, ω.smul_left, ω.smul_right]
  rw [alt_skew hAlt δ y, alt_skew hAlt x δ]; ring
end SymplecticMonodromy
universe uK uL uV
section LieTensorSemisimple
/-- Bundled finite-dimensional `L`-Lie module over `K` for universe-clean tensor powers. -/
structure FinLieMod (K : Type uK) (L : Type uL) [Field K] [LieRing L] [LieAlgebra K L] where
  /-- Underlying carrier type. -/ carrier : Type uV
  /-- Additive group structure. -/ addCommGroup : AddCommGroup carrier
  /-- `K`-vector-space structure. -/ module : Module K carrier
  /-- Finite dimensionality over `K`. -/ finite : Module.Finite K carrier
  /-- Lie ring module structure. -/ lieRingModule : LieRingModule L carrier
  /-- `K`-Lie module structure. -/ lieModule : LieModule K L carrier

/-- Bundled `(n + 1)`-fold tensor power of a finite-dimensional `L`-Lie module `V`. -/
@[expose] noncomputable def lieTensorMod (K : Type uK) (L : Type uL) (V : Type uV) [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [LieRingModule L V] [LieModule K L V] : ℕ → FinLieMod.{uK, uL, uV} K L
  | 0 => ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  | n + 1 => let p := lieTensorMod K L V n; let _ := p.addCommGroup; let _ := p.module
    let _ := p.finite; let _ := p.lieRingModule; let _ := p.lieModule
    ⟨V ⊗[K] p.carrier, inferInstance, inferInstance, Module.Finite.tensorProduct K V p.carrier,
      inferInstance, inferInstance⟩
section LieTensorPow
variable (K : Type uK) (L : Type uL) (V : Type uV) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
/-- `(n + 1)`-fold tensor power `V^{⊗ (n + 1)}` of a finite-dimensional `L`-Lie module `V`. -/
@[expose] noncomputable def lieTensorPow (n : ℕ) : Type uV := (lieTensorMod K L V n).carrier

/-- Canonical `AddCommGroup` instance on `lieTensorPow K L V n`. -/
noncomputable scoped instance instAddCommGroupLieTensorPow (n : ℕ) :
    AddCommGroup (lieTensorPow K L V n) := (lieTensorMod K L V n).addCommGroup

/-- Canonical `Module K` instance on `lieTensorPow K L V n`. -/
noncomputable scoped instance instModuleLieTensorPow (n : ℕ) :
    Module K (lieTensorPow K L V n) := (lieTensorMod K L V n).module

/-- Canonical `Module.Finite K` instance on `lieTensorPow K L V n`. -/
scoped instance instFiniteLieTensorPow (n : ℕ) :
    Module.Finite K (lieTensorPow K L V n) := (lieTensorMod K L V n).finite

/-- Canonical `LieRingModule L` instance on `lieTensorPow K L V n`. -/
noncomputable scoped instance instLieRingModuleLieTensorPow (n : ℕ) :
    LieRingModule L (lieTensorPow K L V n) := (lieTensorMod K L V n).lieRingModule

/-- Canonical `LieModule K L` instance on `lieTensorPow K L V n`. -/
scoped instance instLieModuleLieTensorPow (n : ℕ) :
    LieModule K L (lieTensorPow K L V n) := (lieTensorMod K L V n).lieModule
end LieTensorPow
section LieTensorWeyl
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- **Weyl Complete Reducibility of Even Tensor Powers `V^{⊗ 2(k + 1)}` under `sp(V, ω)`**:
over any `CharZero` field `K`, every even tensor power of a finite-dimensional nondegenerate
alternating space `(V, ω)` is completely reducible as a `spLieSubalgebra ω`-module. -/
theorem isLieSemisimple_evenTensorPow_spLieSubalgebra [CharZero K] [FiniteDimensional K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) (k : ℕ) :
    Dwork.IsLieSemisimple K (spLieSubalgebra ω)
      (lieTensorPow K (spLieSubalgebra ω) V (2 * k + 1)) :=
  let _ : LieAlgebra.HasTrivialRadical K (spLieSubalgebra ω) :=
    hAlt.hasTrivialRadical_skewAdjointLieSubalgebra hNondeg
  Dwork.weyl_complete_reducibility

/-- **Weyl Complete Reducibility on `E_red^{⊗ 2(k + 1)}`** for the reduced vanishing space
`(E_red, ω_red)` of an odd-fiber Lefschetz pencil over any `CharZero` field `K`. -/
theorem isLieSemisimple_evenTensorPow_reducedVanishing [CharZero K] [FiniteDimensional K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (Δ : Set V) (k : ℕ) :
    Dwork.IsLieSemisimple K (spLieSubalgebra (reducedSymplecticForm ω hAlt Δ))
      (lieTensorPow K (spLieSubalgebra (reducedSymplecticForm ω hAlt Δ))
        (reducedVanishingSpace ω Δ) (2 * k + 1)) :=
  isLieSemisimple_evenTensorPow_spLieSubalgebra (reducedSymplecticForm ω hAlt Δ)
    (reducedSymplecticForm_isAlt ω hAlt Δ) (reducedSymplecticForm_nondegenerate ω hAlt Δ) k
end LieTensorWeyl
end LieTensorSemisimple
/-! ### 3. Deligne *Weil I* §7 Odd-to-Even Reduction, Blow-Up/3-Step-Leray Purity, & Induction -/
section WeilIStrongInduction
section KunnethAndTensor
variable {K : Type uK} {V : Type uV} {W V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup V₂] [Module K V₂]
private lemma ker_span_bot {U : Type*} [AddCommGroup U] [Module K U] {u : U} (hu : u ≠ 0) :
    (LinearMap.toSpanSingleton K U u).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr fun _ _ hab ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp (by simpa [sub_smul] using sub_eq_zero.mpr hab)).resolve_right hu)

/-- Over a field `K`, the pure tensor `v ⊗ₜ[K] w` of nonzero vectors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[K] w ≠ 0 := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _ (ker_span_bot (K := K) hv)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (ker_span_bot (K := K) hw)
  intro h0; have hev := congrArg ((LinearMap.mul' K K).comp (TensorProduct.map f g)) h0
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    show f v = 1 by simpa using LinearMap.congr_fun hf 1,
    show g w = 1 by simpa using LinearMap.congr_fun hg 1, mul_one, map_zero] at hev
  exact one_ne_zero hev

/-- Eigenvalues multiply under tensor product of endomorphisms over a field `K`. -/
theorem hasEigenvalue_tensorProduct_map {F : V →ₗ[K] V} {G : W →ₗ[K] W} {α β : K}
    (hα : Module.End.HasEigenvalue F α) (hβ : Module.End.HasEigenvalue G β) :
    Module.End.HasEigenvalue (TensorProduct.map F G) (α * β) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hβ)
  refine Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
    ⟨v ⊗ₜ[K] w, Module.End.mem_eigenspace_iff.mpr ?_, tmul_ne_zero_of_ne_zero hv0 hw0⟩
  simp only [TensorProduct.map_tmul, Module.End.mem_eigenspace_iff.mp hv,
    Module.End.mem_eigenspace_iff.mp hw, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_smul, mul_comm]
section KunnethSelf
variable {F : V →ₗ[K] V} {F₂ : V₂ →ₗ[K] V₂} (j : (V ⊗[K] V) →ₗ[K] V₂) (hj : Function.Injective j)
  (hcomm : ∀ x, F₂ (j x) = j (TensorProduct.map F F x)) {ι : K →+* ℂ} {q d : ℕ} {w : ℤ}
include hj hcomm
private lemma kunneth_sq_norm_eq {α : K} (hα : Module.End.HasEigenvalue F α) :
    Module.End.HasEigenvalue F₂ (α * α) ∧ ‖ι (α * α)‖ = ‖ι α‖ ^ (2 : ℕ) ∧
      (q : ℝ) ^ ((d : ℝ) * ((2 * w : ℤ) : ℝ) / 2) = ((q : ℝ) ^ ((d : ℝ) * w / 2)) ^ (2 : ℕ) :=
  ⟨hasEigenvalue_of_injective_intertwine j hj hcomm (hasEigenvalue_tensorProduct_map hα hα),
   by rw [map_mul, norm_mul, sq], by
     rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg q)]
     congr 1; push_cast; ring⟩

/-- **Odd-to-Even Künneth Upper Bound (`H^i(Y) ⊗ H^i(Y) ↪ H^{2i}(Y × Y)`)**. -/
theorem hasIotaWeightsLE_of_kunnethSelf_embedding
    (hle2 : Module.End.HasIotaWeightsLE ι q d (2 * w) F₂) :
    Module.End.HasIotaWeightsLE ι q d w F := fun α hα ↦ by
  obtain ⟨heig, hn, hrp⟩ := kunneth_sq_norm_eq j hj hcomm (ι := ι) (q := q) (d := d) (w := w) hα
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (hn ▸ hrp ▸ hle2 (α * α) heig)

/-- **Odd-to-Even Künneth Lower Bound**. -/
theorem hasIotaWeightsGE_of_kunnethSelf_embedding
    (hge2 : Module.End.HasIotaWeightsGE ι q d (2 * w) F₂) :
    Module.End.HasIotaWeightsGE ι q d w F := fun α hα ↦ by
  obtain ⟨heig, hn, hrp⟩ := kunneth_sq_norm_eq j hj hcomm (ι := ι) (q := q) (d := d) (w := w) hα
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) (hn ▸ hrp ▸ hge2 (α * α) heig)

/-- **Odd-to-Even Künneth Descent (`Y → Y × Y`)**. -/
theorem isIotaPunctuallyPure_of_kunnethSelf_embedding
    (hpure : Module.End.IsIotaPunctuallyPure ι q d (2 * w) F₂) :
    Module.End.IsIotaPunctuallyPure ι q d w F :=
  (Module.End.isIotaPunctuallyPure_iff_le_and_ge ι q d w F).mpr
    ⟨hasIotaWeightsLE_of_kunnethSelf_embedding j hj hcomm hpure.hasIotaWeightsLE,
     hasIotaWeightsGE_of_kunnethSelf_embedding j hj hcomm hpure.hasIotaWeightsGE⟩
end KunnethSelf
end KunnethAndTensor
/-- Bundled `K`-vector space for universe-clean iterated tensor powers. -/
structure TensorVec (K : Type uK) [Field K] where
  /-- Underlying vector-space carrier. -/ carrier : Type uV
  /-- Additive group structure. -/ addCommGroup : AddCommGroup carrier
  /-- `K`-module structure. -/ module : Module K carrier

/-- Bundled `(m + 1)`-fold tensor power of a `K`-vector space `V`. -/
@[expose] noncomputable def tensorPowVec (K : Type uK) (V : Type uV) [Field K] [AddCommGroup V]
    [Module K V] : ℕ → TensorVec.{uK, uV} K
  | 0 => ⟨V, inferInstance, inferInstance⟩
  | m + 1 => let p := tensorPowVec K V m; let _ := p.addCommGroup; let _ := p.module
    ⟨V ⊗[K] p.carrier, inferInstance, inferInstance⟩
section TensorPowDefs
variable (K : Type uK) (V : Type uV) [Field K] [AddCommGroup V] [Module K V]
/-- `(m + 1)`-fold tensor power `V^{⊗ (m + 1)}` of a `K`-vector space `V`. -/
abbrev tensorPowSpace (m : ℕ) : Type uV := (tensorPowVec K V m).carrier

/-- Canonical `AddCommGroup` instance on `tensorPowSpace K V m`. -/
noncomputable scoped instance instAddCommGroupTensorPowSpace (m : ℕ) :
    AddCommGroup (tensorPowSpace K V m) := (tensorPowVec K V m).addCommGroup

/-- Canonical `Module K` instance on `tensorPowSpace K V m`. -/
noncomputable scoped instance instModuleTensorPowSpace (m : ℕ) :
    Module K (tensorPowSpace K V m) := (tensorPowVec K V m).module
end TensorPowDefs
section TensorPowEndo
variable {K : Type uK} {V : Type uV} [Field K] [AddCommGroup V] [Module K V]
/-- Induced `(m + 1)`-fold tensor-power endomorphism `F^{⊗ (m + 1)}` on `tensorPowSpace K V m`. -/
@[expose] noncomputable def tensorPowEndo (F : V →ₗ[K] V) :
    ∀ m : ℕ, tensorPowSpace K V m →ₗ[K] tensorPowSpace K V m
  | 0 => F
  | m + 1 => TensorProduct.map F (tensorPowEndo F m)

/-- Base tensor power `F^{⊗ 1} = F`. -/
@[scoped simp] theorem tensorPowEndo_zero (F : V →ₗ[K] V) : tensorPowEndo F 0 = F := rfl

/-- Successor unfolding of `tensorPowEndo F (m + 1)` as `F ⊗ F^{⊗ m}`. -/
theorem tensorPowEndo_succ (F : V →ₗ[K] V) (m : ℕ) :
    tensorPowEndo F (m + 1) = TensorProduct.map F (tensorPowEndo F m) := rfl

/-- If `α` is an eigenvalue of `F`, then `α ^ (m + 1)` is an eigenvalue of `F^{⊗ (m + 1)}`. -/
theorem hasEigenvalue_pow_tensorPowEndo {F : V →ₗ[K] V} {α : K}
    (hα : Module.End.HasEigenvalue F α) (m : ℕ) :
    Module.End.HasEigenvalue (tensorPowEndo F m) (α ^ (m + 1)) := by
  induction m with
  | zero => rw [zero_add, pow_one]; exact hα
  | succ m ih => rw [pow_succ', tensorPowEndo_succ]
                 let _ := (tensorPowVec K V m).addCommGroup; let _ := (tensorPowVec K V m).module
                 exact hasEigenvalue_tensorProduct_map hα ih
end TensorPowEndo
/-- **Bernoulli Amplification**: if `x ^ m ≤ q ^ ((m * d + 1) / 2)` for all `m ≥ 1` (`1 ≤ q`),
then `x ≤ q ^ (d / 2)`. -/
theorem norm_le_rpow_half_of_pow_le_succ {x q : ℝ} {d : ℕ} (hq : 1 ≤ q)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ q ^ (((m * d + 1 : ℕ) : ℝ) / 2)) : x ≤ q ^ ((d : ℝ) / 2) := by
  by_contra hlt; push Not at hlt
  have hpos_q : 0 < q := by linarith
  have hr_pos : 0 < q ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpos_q _
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (q ^ ((1 : ℝ) / 2)) ((one_lt_div hr_pos).mpr hlt)
  rcases m with _ | m
  · have := Real.one_le_rpow hq (by norm_num : (0 : ℝ) ≤ 1 / 2); simp at hm; linarith
  · refine hm.not_ge ?_
    rw [div_pow, div_le_iff₀ (pow_pos hr_pos _), show q ^ ((1 : ℝ) / 2) *
        (q ^ ((d : ℝ) / 2)) ^ (m + 1) = q ^ ((((m + 1) * d + 1 : ℕ) : ℝ) / 2) by
      rw [← Real.rpow_natCast (q ^ ((d : ℝ) / 2)), ← Real.rpow_mul hpos_q.le,
        ← Real.rpow_add hpos_q]; congr 1; push_cast; ring]
    exact h (m + 1) (Nat.succ_pos m)

/-- **`m`-Fold Self-Power Amplification (`≤ md + 1 ⟹ ≤ d`)** (Deligne *Weil I*, §7). -/
theorem hasIotaWeightsLE_of_tensorPow_succ {K : Type uK} {V : Type uV} [Field K] [AddCommGroup V]
    [Module K V] {F : V →ₗ[K] V} {ι : K →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    (hamp : ∀ m : ℕ, 1 ≤ m → ∃ (W : Type uV) (_ : AddCommGroup W) (_ : Module K W)
      (G : W →ₗ[K] W) (j : tensorPowSpace K V (m - 1) →ₗ[K] W), Function.Injective j ∧
      (∀ x, G (j x) = j (tensorPowEndo F (m - 1) x)) ∧
      Module.End.HasIotaWeightsLE ι q 1 ((m * d + 1 : ℕ) : ℤ) G) :
    Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F := fun α hα ↦ by
  simpa using norm_le_rpow_half_of_pow_le_succ (x := ‖ι α‖) (d := d) (by exact_mod_cast hq)
    fun m hm ↦ by
      obtain ⟨_, _, _, _, j, hj, hcomm, hG⟩ := hamp m hm
      have heig := hasEigenvalue_of_injective_intertwine j hj hcomm
        (hasEigenvalue_pow_tensorPowEndo hα (m - 1))
      rw [Nat.sub_add_cancel hm] at heig; simpa [map_pow, norm_pow] using hG (α ^ m) heig
section SurjAndSimilitude
variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
/-- Surjective intertwining between finite-dimensional spaces pulls back eigenvalues upward. -/
theorem hasEigenvalue_of_surjective_intertwine {F₁ : V₁ →ₗ[K] V₁} {F₂ : V₂ →ₗ[K] V₂}
    (p : V₁ →ₗ[K] V₂) (hp : Function.Surjective p) (hcomm : ∀ x, F₂ (p x) = p (F₁ x)) {α : K}
    (hα : Module.End.HasEigenvalue F₂ α) : Module.End.HasEigenvalue F₁ α := by
  by_contra hnot
  have hinj1 : Function.Injective (F₁ - α • (LinearMap.id : V₁ →ₗ[K] V₁)) := by
    rwa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, ne_eq, LinearMap.ker_eq_bot,
      not_not] at hnot
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, ne_eq, LinearMap.ker_eq_bot] at hα
  exact hα <| LinearMap.injective_iff_surjective.mpr fun y ↦ by
    obtain ⟨x₁, rfl⟩ := hp y; obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj1) x₁
    exact ⟨p x, by simpa [hcomm x, map_sub, map_smul] using congrArg p hx⟩

/-- Surjective intertwining transfers `HasIotaWeightsLE` to finite-dimensional quotients. -/
theorem hasIotaWeightsLE_of_surjective_intertwine {F₁ : V₁ →ₗ[K] V₁} {F₂ : V₂ →ₗ[K] V₂}
    (p : V₁ →ₗ[K] V₂) (hp : Function.Surjective p) (hcomm : ∀ x, F₂ (p x) = p (F₁ x))
    {ι : K →+* ℂ} {q d : ℕ} {w : ℤ} (hle : Module.End.HasIotaWeightsLE ι q d w F₁) :
    Module.End.HasIotaWeightsLE ι q d w F₂ :=
  fun _ hα ↦ hle _ (hasEigenvalue_of_surjective_intertwine p hp hcomm hα)

/-- **Tate-Twisted Quotient Upper Bound (`H^{d-2}(Y_t)(-1) ↠ gr^2`)**. -/
theorem hasIotaWeightsLE_of_quotient_tateShift {F_prev : V₁ →ₗ[K] V₁} {F_Gr2 : V₂ →ₗ[K] V₂}
    (p₂ : V₁ →ₗ[K] V₂) (hp₂ : Function.Surjective p₂) {ι : K →+* ℂ} {q d : ℕ} (hq : 1 ≤ q)
    (_ : 2 ≤ d) {qK : K} (hqK : ι qK = (q : ℂ)) (hcomm : ∀ x, F_Gr2 (p₂ x) = p₂ (qK • F_prev x))
    (hprev : Module.End.HasIotaWeightsLE ι q 1 ((d - 2 : ℕ) : ℤ) F_prev) :
    Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F_Gr2 :=
  hasIotaWeightsLE_of_surjective_intertwine p₂ hp₂ hcomm <| by
    have hshift := (Module.End.hasIotaWeightsLE_zpow_smul_iff (ι := ι) (q := q) (d := 1)
      hq hqK ((d - 2 : ℕ) : ℤ) (-1) F_prev).mpr hprev
    rwa [show (-((-1 : ℤ) * ((1 : ℕ) : ℤ))) = (1 : ℤ) by ring, zpow_one,
      show ((d - 2 : ℕ) : ℤ) - 2 * (-1 : ℤ) = (d : ℤ) by omega] at hshift
end SurjAndSimilitude
/-- Any endomorphism of a `Subsingleton` space vacuously satisfies `HasIotaWeightsLE`. -/
theorem hasIotaWeightsLE_of_subsingleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Subsingleton V] (ι : K →+* ℂ) (q d : ℕ) (w : ℤ) (F : V →ₗ[K] V) :
    Module.End.HasIotaWeightsLE ι q d w F := fun _ hα ↦
  let ⟨v, _, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
  (hv0 (Subsingleton.elim v 0)).elim

/-- **`q^d`-Similitude Poincaré Duality Upgrade (`≤ d ⟹ = d`)**: on a finite-dimensional space
with nondegenerate bilinear pairing `B` with `B(F x, F y) = qK^d * B(x, y)`,
`HasIotaWeightsLE` at weight `d` upgrades to full `IsIotaPunctuallyPure` of weight `d`. -/
theorem isIotaPunctuallyPure_of_weightsLE_of_similitude {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ι : K →+* ℂ} {q d : ℕ} (hq : 1 ≤ q) {qK : K}
    (hqK : ι qK = (q : ℂ)) (B : BilinForm K V) (hB : B.Nondegenerate) (F : V →ₗ[K] V)
    (hsim : ∀ x y, B (F x) (F y) = qK ^ d * B x y)
    (hle : Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F) :
    Module.End.IsIotaPunctuallyPure ι q 1 (d : ℤ) F := by
  have hqK_ne : qK ≠ 0 := fun h0 ↦ (by omega : q ≠ 0)
    (by exact_mod_cast (by rw [← hqK, h0, map_zero] : (q : ℂ) = 0))
  have hB_inj : Function.Injective (B : V →ₗ[K] Module.Dual K V) :=
    LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hB)
  have hFinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun x hx ↦
    hB_inj <| LinearMap.ext fun y ↦ by simpa using (mul_eq_zero.mp (by
      rw [← hsim x y, hx, B.zero_left] : qK ^ d * B x y = 0)).resolve_left (pow_ne_zero d hqK_ne)
  let Fe := LinearEquiv.ofBijective F ⟨hFinj, LinearMap.injective_iff_surjective.mp hFinj⟩
  let eB : V ≃ₗ[K] Module.Dual K V := LinearEquiv.ofBijective B ⟨hB_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      hB_inj⟩
  have hinter : eB.toLinearMap.comp ((qK ^ (-(d : ℤ))) • F) =
      Fe.symm.toLinearMap.dualMap.comp eB.toLinearMap := LinearMap.ext fun v ↦ LinearMap.ext fun u ↦
    by
      have hs : B (F v) u = qK ^ d * B v (Fe.symm u) := by
        simpa [show F (Fe.symm u) = u from Fe.apply_symm_apply u] using hsim v (Fe.symm u)
      change B ((qK ^ (-(d : ℤ))) • F v) u = B v (Fe.symm u)
      rw [B.smul_left, hs, ← mul_assoc,
        show qK ^ (-(d : ℤ)) * qK ^ d = 1 by rw [← zpow_natCast, ← zpow_add₀ hqK_ne]; simp, one_mul]
  have htw := Module.End.hasIotaWeightsGE_zpow_smul_iff (ι := ι) (q := q) (d := 1) hq hqK d d F
  rw [show (-((d : ℤ) * ((1 : ℕ) : ℤ))) = -(d : ℤ) by ring,
    show (d : ℤ) - 2 * (d : ℤ) = -(d : ℤ) by ring] at htw
  exact (Module.End.isIotaPunctuallyPure_iff_le_and_ge ι q 1 (d : ℤ) F).mpr ⟨hle, htw.mp <|
    (Module.End.hasIotaWeightsGE_iff_of_linearEquiv eB ι q 1 (-(d : ℤ)) hinter).mpr
      ((Module.End.hasIotaWeightsGE_dualMap_symm_iff hq (d : ℤ) Fe).mpr hle)⟩

/-- Blow-up embedding `H_Y ↪ H_Ytild` admitting a 3-step `F`-equivariant Leray filtration
`0 → Gr2 → Fil1 → Gr1 → 0` and `0 → Fil1 → H_Ytild → Gr0 → 0`. -/
@[expose] def IsBlowupThreeStepLeray {K : Type uK} [Field K] {H_Y Gr0 Gr1 Gr2 : Type uV}
    [AddCommGroup H_Y] [Module K H_Y] [AddCommGroup Gr0] [Module K Gr0]
    [AddCommGroup Gr1] [Module K Gr1] [AddCommGroup Gr2] [Module K Gr2]
    (F_Y : H_Y →ₗ[K] H_Y) (F_Gr0 : Gr0 →ₗ[K] Gr0) (F_Gr1 : Gr1 →ₗ[K] Gr1)
    (F_Gr2 : Gr2 →ₗ[K] Gr2) : Prop :=
  ∃ (H_Ytild Fil1 : Type uV) (_ : AddCommGroup H_Ytild) (_ : Module K H_Ytild)
    (_ : FiniteDimensional K H_Ytild) (_ : AddCommGroup Fil1) (_ : Module K Fil1)
    (_ : FiniteDimensional K Fil1) (F_Ytild : H_Ytild →ₗ[K] H_Ytild) (F_Fil1 : Fil1 →ₗ[K] Fil1)
    (inj_Y : H_Y →ₗ[K] H_Ytild) (i1 : Fil1 →ₗ[K] H_Ytild) (p0 : H_Ytild →ₗ[K] Gr0)
    (i2 : Gr2 →ₗ[K] Fil1) (p1 : Fil1 →ₗ[K] Gr1), Function.Injective inj_Y ∧
    (∀ x, F_Ytild (inj_Y x) = inj_Y (F_Y x)) ∧ Function.Injective i1 ∧ Function.Surjective p0 ∧
    LinearMap.range i1 = LinearMap.ker p0 ∧ i1.comp F_Fil1 = F_Ytild.comp i1 ∧
    p0.comp F_Ytild = F_Gr0.comp p0 ∧ Function.Injective i2 ∧ Function.Surjective p1 ∧
    LinearMap.range i2 = LinearMap.ker p1 ∧ i2.comp F_Gr2 = F_Fil1.comp i2 ∧
    p1.comp F_Fil1 = F_Gr1.comp p1

/-- **Blow-Up & 3-Step `F`-Equivariant Leray Filtration Purity** (Deligne *Weil I*, §7):
if `H^d(Y) ↪ H^d(Ỹ)` has a 3-step `F`-equivariant filtration with graded pieces `gr^0, gr^1, gr^2`
of weights `≤ d` and a nondegenerate `q^d`-similitude pairing, `H^d(Y)` is pure of weight `d`. -/
theorem middle_purity_of_blowup_threeStep_leray {K : Type uK} [Field K] {H_Y Gr0 Gr1 Gr2 : Type uV}
    [AddCommGroup H_Y] [Module K H_Y] [FiniteDimensional K H_Y]
    [AddCommGroup Gr0] [Module K Gr0] [FiniteDimensional K Gr0]
    [AddCommGroup Gr1] [Module K Gr1] [FiniteDimensional K Gr1] [AddCommGroup Gr2] [Module K Gr2]
    {F_Y : H_Y →ₗ[K] H_Y} {F_Gr0 : Gr0 →ₗ[K] Gr0} {F_Gr1 : Gr1 →ₗ[K] Gr1}
    {F_Gr2 : Gr2 →ₗ[K] Gr2} (hleray : IsBlowupThreeStepLeray F_Y F_Gr0 F_Gr1 F_Gr2)
    {ι : K →+* ℂ} {q d : ℕ} (hq : 1 ≤ q) {qK : K} (hqK : ι qK = (q : ℂ))
    (hGr0 : Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F_Gr0)
    (hGr1 : Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F_Gr1)
    (hGr2 : Module.End.HasIotaWeightsLE ι q 1 (d : ℤ) F_Gr2) (B : BilinForm K H_Y)
    (hB : B.Nondegenerate) (hsim : ∀ x y, B (F_Y x) (F_Y y) = qK ^ d * B x y) :
    Module.End.IsIotaPunctuallyPure ι q 1 (d : ℤ) F_Y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, inj_Y, _, _, _, _, hinj_Y, hinj_comm, hi1, hp0, hex0,
    hi1_c, hp0_c, hi2, hp1, hex1, hi2_c, hp1_c⟩ := hleray
  exact isIotaPunctuallyPure_of_weightsLE_of_similitude hq hqK B hB F_Y hsim <|
    hasIotaWeightsLE_of_injective_intertwine inj_Y hinj_Y hinj_comm <|
      (Module.End.hasIotaWeightsLE_shortExact_iff hi1 hp0 hex0 hi1_c hp0_c ι q 1 (d : ℤ)).mpr
        ⟨(Module.End.hasIotaWeightsLE_shortExact_iff hi2 hp1 hex1 hi2_c hp1_c ι q 1
          (d : ℤ)).mpr ⟨hGr2, hGr1⟩, hGr0⟩

/-- **Complete Deligne *Weil I* Strong-Induction Purity Engine** across all dimensions `d : ℕ`
and all cohomological degrees `0 ≤ i ≤ 2 * d`. -/
theorem deligne_weilI_strong_induction_purity {K : Type uK} [Field K] (Obj : ℕ → Type*)
    (H : ∀ {d}, Obj d → ℕ → Type uV) [∀ {d} (X : Obj d) i, AddCommGroup (H X i)]
    [∀ {d} (X : Obj d) i, Module K (H X i)] [∀ {d} (X : Obj d) i, FiniteDimensional K (H X i)]
    (A : ∀ {d} (X : Obj d), GradedCupAlgebra K (H X)) (η : ∀ {d} (X : Obj d), H X 2)
    (F : ∀ {d} (X : Obj d) (i : ℕ), H X i →ₗ[K] H X i)
    (hF_one : ∀ {d} (X : Obj d), F X 0 (A X).one = (A X).one)
    (hF_cup : ∀ {d} (X : Obj d) {i j k : ℕ} (h : i + j = k) (x : H X i) (y : H X j),
      F X k ((A X).cup i j k h x y) = (A X).cup i j k h (F X i x) (F X j y))
    (ι : K →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {qK : K} (hqK : ι qK = (q : ℂ))
    (hFη : ∀ {d} (X : Obj d), F X 2 (η X) = qK • η X)
    (hvan : ∀ {d} (X : Obj d) (k : ℕ), 2 * d < k → Subsingleton (H X k))
    (hHL : ∀ {d} (X : Obj d) (j : ℕ) (hj : j ≤ d), Function.Bijective
      (lefschetzOpPowTo (A X) (η X) (d - j) (by omega : j + 2 * (d - j) = 2 * d - j)))
    (hbase : ∀ (X : Obj 0), Module.End.IsIotaPunctuallyPure ι q 1 0 (F X 0))
    (hstep : ∀ (d : ℕ), 1 ≤ d → ∀ (X : Obj d),
      ∃ (Yt : Obj (d - 1)) (jstar : ∀ i, i < d → H X i →ₗ[K] H Yt i),
        (∀ i (hi : i < d), Function.Injective (jstar i hi)) ∧
        (∀ i (hi : i < d) (x : H X i), F Yt i (jstar i hi x) = jstar i hi (F X i x)) ∧
        ∃ (B : BilinForm K (H X d)), B.Nondegenerate ∧
          (∀ x y, B (F X d x) (F X d y) = qK ^ d * B x y) ∧
        ∃ (Gr0 Gr1 Gr2 : Type uV) (_ : AddCommGroup Gr0) (_ : Module K Gr0)
          (_ : FiniteDimensional K Gr0) (_ : AddCommGroup Gr1) (_ : Module K Gr1)
          (_ : FiniteDimensional K Gr1) (_ : AddCommGroup Gr2) (_ : Module K Gr2)
          (_ : FiniteDimensional K Gr2) (F_Gr0 : Gr0 →ₗ[K] Gr0) (F_Gr1 : Gr1 →ₗ[K] Gr1)
          (F_Gr2 : Gr2 →ₗ[K] Gr2) (j0 : Gr0 →ₗ[K] H Yt d),
          IsBlowupThreeStepLeray (F X d) F_Gr0 F_Gr1 F_Gr2 ∧
          Function.Injective j0 ∧ (∀ x, F Yt d (j0 x) = j0 (F_Gr0 x)) ∧
          (d = 1 → Subsingleton Gr2) ∧ (2 ≤ d → ∃ p2 : H Yt (d - 2) →ₗ[K] Gr2,
            Function.Surjective p2 ∧ ∀ x, F_Gr2 (p2 x) = p2 (qK • F Yt (d - 2) x)) ∧
          (∀ m : ℕ, 1 ≤ m → ∃ (Wm : Type uV) (_ : AddCommGroup Wm) (_ : Module K Wm)
            (Gm : Wm →ₗ[K] Wm) (jm : tensorPowSpace K Gr1 (m - 1) →ₗ[K] Wm),
            Function.Injective jm ∧ (∀ x, Gm (jm x) = jm (tensorPowEndo F_Gr1 (m - 1) x)) ∧
            Module.End.HasIotaWeightsLE ι q 1 ((m * d + 1 : ℕ) : ℤ) Gm)) :
    ∀ (d : ℕ) (X : Obj d) (i : ℕ), i ≤ 2 * d →
      Module.End.IsIotaPunctuallyPure ι q 1 (i : ℤ) (F X i) := fun d ↦ by
  induction d using Nat.strong_induction_on with | ind d ih =>
    intro X i hi; rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain rfl : i = 0 := by omega
      simpa using hbase X
    · obtain ⟨Yt, jstar, hj_inj, hj_comm, B, hB, hsim, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, F_Gr2, j0, hleray, hj0_inj, hj0_comm, hGr2_1, hGr2_2, hamp⟩ := hstep d hd X
      by_cases hi_eq : i = d
      · rw [hi_eq]; refine middle_purity_of_blowup_threeStep_leray hleray hq hqK
          (hasIotaWeightsLE_of_injective_intertwine j0 hj0_inj hj0_comm <| if hd2 : d < 2 then
            let _ := hvan Yt d (by omega); hasIotaWeightsLE_of_subsingleton ι q 1 d _
            else (ih (d - 1) (by omega) Yt d (by omega)).hasIotaWeightsLE)
          (hasIotaWeightsLE_of_tensorPow_succ hq hamp) (if hd2 : d < 2 then
            let _ := hGr2_1 (by omega); hasIotaWeightsLE_of_subsingleton ι q 1 d F_Gr2
            else let ⟨p2, hp2, hp2_c⟩ := hGr2_2 (by omega)
              hasIotaWeightsLE_of_quotient_tateShift p2 hp2 hq (by omega) hqK hp2_c
                (ih (d - 1) (by omega) Yt (d - 2) (by omega)).hasIotaWeightsLE) B hB hsim
      · exact weak_hard_lefschetz_nonMiddle_purity (A X) (η X) (F X) (hF_one X) (hF_cup X) d
          ι hq hqK (hFη X) (hHL X) (F Yt) jstar hj_inj hj_comm
          (fun k hk ↦ ih (d - 1) (by omega) Yt k (by omega)) hi hi_eq
end WeilIStrongInduction
/-! ### 4. Scheme-Level Anchors, Ground Realizations, and Two-Way Sharpness -/
section SchemeAnchorsAndGroundWitnesses
open CategoryTheory Limits _root_.AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped LinearAlgebra.Projectivization _root_.AlgebraicGeometry.EtaleCohomology.ProjCohomMod
attribute [local instance] MvPolynomial.gradedAlgebra
/-- **Scheme-Level Smooth Curve-Pencil & Rational-Fiber Anchor** (`CurvePencil`): a normal
integral projective variety `X ↪ ℙᴺ` (`dim X = g ≥ 2`) over `IsAlgClosed K` with smooth `x₀`
admits a smooth proper geometrically integral curve pencil `p : 𝒞 ⟶ B` with open section `s_X`
and an explicit `K`-rational fibre curve `C ⟶ X` passing through `x₀`. -/
theorem smooth_curve_pencil_rational_fiber_anchor {K : Type uV} [Field K] [IsAlgClosed K]
    {N g : ℕ} (hg : 2 ≤ g) {X : Scheme.{uV}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [_root_.AlgebraicGeometry.IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ TauCeti.AlgebraicGeometry.AbelianVariety.projSpace K N)
    [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))] (x₀ : Spec (.of K) ⟶ X)
    (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = TauCeti.AlgebraicGeometry.AbelianVariety.coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : topologicalKrullDim X = g) :
    ∃ (B 𝒞 C : Scheme.{uV}) (_ : B.Over (Spec (.of K))) (_ : 𝒞.Over (Spec (.of K)))
      (_ : C.Over (Spec (.of K))) (p : 𝒞 ⟶ B) (_ : IsProper p) (_ : Smooth p)
      (_ : GeometricallyIntegral p) (f : 𝒞 ⟶ X) (U_X : X.Opens) (_ : Nonempty U_X)
      (s_X : (U_X : Scheme.{uV}) ⟶ 𝒞) (b : Spec (.of K) ⟶ B) (ι_b : C ⟶ 𝒞)
      (c₀ : Spec (.of K) ⟶ C), s_X ≫ f = U_X.ι ∧ b ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
      IsPullback ι_b (C ↘ Spec (.of K)) p b ∧ c₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
      c₀ ≫ (ι_b ≫ f) = x₀ ∧ C.IsCurveOver K ∧ (∀ z : C, IsRegularLocalRing (C.presheaf.stalk z)) ∧
      GeometricallyIntegral (C ↘ Spec (.of K)) := by
  obtain ⟨B, _, _, _, _, _, 𝒞, _, _, _, p, _, _, _, _, σ, f, _, _, _, U_X, _, s_X,
    _, hσ_f, _, hs_X, hfib⟩ := TauCeti.AlgebraicGeometry.AbelianVariety.exists_smooth_curve_pencil
      hg i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim
  obtain ⟨b, hb, -⟩ := IsLocallyClosed.exists_rationalPoint_mem
    isOpen_univ.isLocallyClosed (B ↘ Spec (.of K)) Set.univ_nonempty
  obtain ⟨C, _, ι_b, c₀, hpb, hc₀, hc₀_ι, hC_cur, hC_reg, hC_gi⟩ := hfib b hb
  exact ⟨B, 𝒞, C, inferInstance, inferInstance, inferInstance, p, inferInstance, inferInstance,
    inferInstance, f, U_X, inferInstance, s_X, b, ι_b, c₀, hs_X, hb, hpb, hc₀, by
      rw [← Category.assoc, hc₀_ι, Category.assoc, hσ_f, ← Category.assoc, hb, Category.id_comp],
    hC_cur, hC_reg, hC_gi⟩

/-- **Scheme-Level Hypersurface Weak Lefschetz & Dual-Cohomology Injection Anchor**
(`HypersurfaceLefschetz` + `GoreskyProof`): for `Y = Proj (ℂ[Z₀, …, Z_N] ⧸ (F)) ↪ ℙ^N_ℂ`
(`deg F ≥ 1`), `H_k(ℙ^N, V(F); R) = 0` (`k < N`), `j_*` is bijective (`k + 1 < N`) and surjective
(`k + 1 = N`), and dual pullback on `Hom_ℤ(-, A)` is injective (`k < N`) / bijective (`k+1 < N`). -/
theorem hypersurface_weak_lefschetz_homology_and_dual_cohomology_anchor {N d : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) ℂ} (hF : F.IsHomogeneous d) (hFne : F ≠ 0)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (hI : I.toIdeal = Ideal.span {F}) {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
    (R : C) {A : Type*} [AddCommGroup A] (k : ℕ) :
    let jMap := ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨(projQuotientGradingι I).analytificationMap,
        (isClosedEmbedding_analytificationMap_projQuotientGradingι I).continuous⟩)
    (k < N → IsZero ((TopPair.ofSubset (X := TopCat.of (ℙ ℂ (Fin (N + 1) → ℂ)))
        (TauCeti.complexProjectiveZeroLocus ![F])).singularHomology R k)) ∧
      (k + 1 < N → Function.Bijective jMap) ∧ (k + 1 = N → Function.Surjective jMap) ∧
      (k < N → Function.Injective fun φ : _ →+ A ↦ φ.comp jMap.hom.toAddMonoidHom) ∧
      (k + 1 < N → Function.Bijective fun φ : _ →+ A ↦ φ.comp jMap.hom.toAddMonoidHom) := by
  intro jMap
  have hG := projQuotientGrading_completeIntersection_lefschetz (c := 1) (F := ![F]) (deg := ![d])
    (fun i ↦ by fin_cases i; exact hd) (fun i ↦ by fin_cases i; exact hF)
    (fun i ↦ by fin_cases i; exact hFne) I (by rw [hI]; congr 1; ext; simp) k
  have hinj (hk : k < N) : Function.Injective fun φ : _ →+ A ↦ φ.comp jMap.hom.toAddMonoidHom :=
    fun _ _ hφ ↦ AddMonoidHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := (if h : k + 1 < N then (hG.1 h).2 else hG.2 (by omega)) y
      exact DFunLike.congr_fun hφ x
  exact ⟨fun hk ↦ isZero_singularHomology_complexProjectiveZeroLocus_hypersurface hd hF hFne R hk,
    hG.1, hG.2, hinj, fun hk ↦ ⟨hinj (by omega), fun ψ ↦
      let e : _ ≃+ _ := AddEquiv.ofBijective _ (hG.1 hk)
      ⟨ψ.comp e.symm.toAddMonoidHom, AddMonoidHom.ext fun x ↦ congrArg ψ (e.symm_apply_apply x)⟩⟩⟩

/-- **Closed `0`-Binder Ground Realization 1 (`ℙ^2 / ℚ` at `q = 5`)**: Hard Lefschetz
bijectivity, internal primitive decomposition, and full weight purity on
`projectiveCupAlgebra ℚ 2` with `F_i = 5^{i/2} • id`. -/
theorem ground_projective_plane_hardLefschetz_purity :
    let A := projectiveCupAlgebra ℚ 2; let η := projectiveHyperplaneClass ℚ (by norm_num : 1 ≤ 2)
    let F : ∀ i, ProjCohomMod ℚ 2 i →ₗ[ℚ] ProjCohomMod ℚ 2 i :=
      fun i ↦ ((5 : ℚ) ^ (i / 2)) • LinearMap.id
    (∀ j (hj : j ≤ 2), Function.Bijective
        (lefschetzOpPowTo A η (2 - j) (by omega : j + 2 * (2 - j) = 2 * 2 - j))) ∧
      (∀ (i : ℕ), i ≤ 4 → DirectSum.IsInternal (fun r : ↥(Finset.Icc (i - 2) (i / 2)) ↦
        primitiveLayer A η 2 i r.1 (by have := (Finset.mem_Icc.mp r.2).2; omega))) ∧
      (∀ (i : ℕ), i ≤ 4 → Module.End.IsIotaPunctuallyPure (algebraMap ℚ ℂ) 5 1 (i : ℤ) (F i)) := by
  intro A η _
  let F (d i : ℕ) : ProjCohomMod ℚ d i →ₗ[ℚ] ProjCohomMod ℚ d i := ((5 : ℚ) ^ (i / 2)) • .id
  have hHL : ∀ j (hj : j ≤ 2), Function.Bijective
      (lefschetzOpPowTo A η (2 - j) (by omega : j + 2 * (2 - j) = 2 * 2 - j)) := fun j hj ↦ by
    have hc : (A.cupPow η (2 - j)).coeff = 1 :=
      coeff_cupPow_projectiveHyperplaneClass ℚ (by norm_num : 1 ≤ 2) (by omega)
    refine ⟨fun x y hxy ↦ ProjCohomMod.ext ?_, fun y ↦ ⟨⟨y.coeff, fun h ↦ y.vanish (by omega)⟩,
      ProjCohomMod.ext <| by
        change (if (4 - j) % 2 = 0 ∧ 4 - j ≤ 4 then y.coeff * _ else 0) = y.coeff
        by_cases hc4 : (4 - j) % 2 = 0 ∧ 4 - j ≤ 4 <;> [simp [hc4, hc]; simp [y.vanish hc4]]⟩⟩
    by_cases hje : j % 2 = 0
    · have hv := congrArg ProjCohomMod.coeff hxy
      change (if (4 - j) % 2 = 0 ∧ 4 - j ≤ 4 then x.coeff * (A.cupPow η (2 - j)).coeff else 0) =
        (if (4 - j) % 2 = 0 ∧ 4 - j ≤ 4 then y.coeff * (A.cupPow η (2 - j)).coeff else 0) at hv
      simpa [show (4 - j) % 2 = 0 ∧ 4 - j ≤ 4 by omega, hc] using hv
    · rw [x.vanish (fun h ↦ hje h.1), y.vanish (fun h ↦ hje h.1)]
  have hpure {d i : ℕ} (hie : i % 2 = 0) :
      Module.End.IsIotaPunctuallyPure (algebraMap ℚ ℂ) 5 1 (i : ℤ) (F d i) := fun α hα ↦ by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
    obtain rfl : α = (5 : ℚ) ^ (i / 2) := (sub_eq_zero.mp ((smul_eq_zero.mp <| by
      simpa [F, sub_smul] using sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv)
      ).resolve_right hv0)).symm
    rw [map_pow, map_ofNat, norm_pow, Complex.norm_ofNat, ← Real.rpow_natCast (5 : ℝ) (i / 2)]
    congr 1; have : (2 : ℝ) * (i / 2 : ℕ) = i := by exact_mod_cast (by omega : 2 * (i / 2) = i)
    push_cast; linarith
  refine ⟨hHL, fun i hi ↦ isInternal_primitiveLayer A η 2 hHL (fun k hk ↦ ⟨fun x y ↦
    ProjCohomMod.ext (by rw [x.vanish (by omega), y.vanish (by omega)])⟩) hi, fun i hi ↦
    if hi2 : i = 2 then hi2 ▸ hpure (by omega) else
    weak_hard_lefschetz_nonMiddle_purity A η (F 2) (by simp [F]) (fun {i j k} h x y ↦
      ProjCohomMod.ext <| by
        change (5 : ℚ) ^ (k / 2) * (if k % 2 = 0 ∧ k ≤ 4 then x.coeff * y.coeff else 0) =
          if k % 2 = 0 ∧ k ≤ 4 then ((5 : ℚ) ^ (i / 2) * x.coeff) * ((5 : ℚ) ^ (j / 2) * y.coeff)
          else 0
        by_cases hi' : i % 2 = 0 ∧ i ≤ 4
        · by_cases hj' : j % 2 = 0 ∧ j ≤ 4
          · split_ifs; · rw [show k / 2 = i / 2 + j / 2 by omega, pow_add]; ring
            · ring
          · rw [y.vanish hj']; split_ifs <;> ring
        · rw [x.vanish hi']; split_ifs <;> ring)
      2 (algebraMap ℚ ℂ) (by norm_num) (qK := (5 : ℚ)) (by simp) (by simp [F]) hHL (F 1)
      (fun _ hi ↦ ⟨⟨fun x ↦ ⟨x.coeff, fun h ↦ x.vanish (by omega)⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
      (fun _ _ _ _ h ↦ ProjCohomMod.ext (congrArg (ProjCohomMod.coeff (R := ℚ) (d := 1)) h))
      (fun _ _ _ ↦ ProjCohomMod.ext rfl) (fun k hk ↦ match k with
        | 0 => hpure (by omega)
        | _ + 1 => fun _ hα ↦ by
          obtain ⟨v, _, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
          exact (hv0 (ProjCohomMod.ext (v.vanish (by omega)))).elim) hi hi2⟩

/-- **Closed `0`-Binder Ground Realization 2 (`ℚ^2` Symplectic Monodromy & Weyl Semisimplicity)**:
on `(ℚ^2, ω_std)` with `Δ = {e₀, f₀}`, `V^{G₀} = ⊥`, `G₀_red` acts irreducibly,
`N_{e₀,1} ∈ sp(ℚ^2, ω)`, and every even tensor power `E_red^{⊗ 2(k+1)}` is Weyl semisimple. -/
theorem ground_symplectic_plane_bigMonodromy_and_weyl :
    let ω := stdSymplecticForm 1 ℚ; let hAlt := stdSymplecticForm_isAlt 1 ℚ
    let e₀ : (Fin 1 ⊕ Fin 1) → ℚ := Pi.single (Sum.inl 0) 1
    let f₀ : (Fin 1 ⊕ Fin 1) → ℚ := Pi.single (Sum.inr 0) 1
    let Δ : Set ((Fin 1 ⊕ Fin 1) → ℚ) := {e₀, f₀}
    symplecticFixedSubmodule (picardLefschetzSubgroup ω hAlt Δ) = ⊥ ∧
      ActsIrreducibly (reducedPicardLefschetzSubgroup ω hAlt Δ) ∧
      symplecticPLVariation ω e₀ 1 ∈ spLieSubalgebra ω ∧
      ∀ k : ℕ, Dwork.IsLieSemisimple ℚ (spLieSubalgebra (reducedSymplecticForm ω hAlt Δ))
        (lieTensorPow ℚ (spLieSubalgebra (reducedSymplecticForm ω hAlt Δ))
          (reducedVanishingSpace ω Δ) (2 * k + 1)) := by
  classical
  intro ω hAlt e₀ f₀ Δ
  have hdec : ∀ v : (Fin 1 ⊕ Fin 1) → ℚ, v = v (Sum.inl 0) • e₀ + v (Sum.inr 0) • f₀ := fun v ↦
    funext fun idx ↦ by rcases idx with i | i <;> rw [Fin.eq_zero i] <;> simp [e₀, f₀]
  have hspan : Submodule.span ℚ Δ = ⊤ := eq_top_iff.mpr fun v _ ↦ hdec v ▸ Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  let qe := reducedVanishingMk ω Δ ⟨e₀, Submodule.subset_span (Or.inl rfl)⟩
  let qf := reducedVanishingMk ω Δ ⟨f₀, Submodule.subset_span (Or.inr rfl)⟩
  have hqef : reducedSymplecticForm ω hAlt Δ qe qf = -1 := (reducedSymplecticForm_mk ω hAlt Δ _ _
    ).trans (by simp [ω, e₀, f₀, stdSymplecticForm_apply, Matrix.J, dotProduct])
  have : Nontrivial (reducedVanishingSpace ω Δ) := ⟨⟨qe, 0, fun h0 ↦ by
    have h1 := hqef; rw [h0, (reducedSymplecticForm ω hAlt Δ).zero_left] at h1; norm_num at h1⟩⟩
  let Δbar : Finset (reducedVanishingSpace ω Δ) := {qe, qf}
  refine ⟨by rw [symplecticFixedSubmodule_picardLefschetz_eq_orthogonal, hspan, eq_bot_iff]
             exact fun v hv ↦ (hAlt.isRefl.nondegenerate_iff_separatingLeft.mp
               (stdSymplecticForm_nondegenerate 1 ℚ)) v fun w ↦
               hAlt.isRefl w v ((BilinForm.mem_orthogonal_iff.mp hv) w Submodule.mem_top),
    (reducedPicardLefschetz_bigMonodromy ω hAlt (by norm_num : (2 : ℚ) ≠ 0) Δ Δbar
      (fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ ⟨e₀, Or.inl rfl, h⟩)
        (fun h ↦ ⟨f₀, Or.inr rfl, Finset.mem_singleton.mp h⟩))
      (eq_top_iff.mpr fun q _ ↦ Quotient.inductionOn q fun u ↦ by
        change reducedVanishingMk ω Δ u ∈ _
        rw [show u = u.1 (Sum.inl 0) • ⟨e₀, Submodule.subset_span (Or.inl rfl)⟩ +
          u.1 (Sum.inr 0) • ⟨f₀, Submodule.subset_span (Or.inr rfl)⟩ from Subtype.ext (hdec u.1),
          map_add, map_smul, map_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span <|
          Finset.mem_insert_self qe _)) (Submodule.smul_mem _ _ (Submodule.subset_span <|
          Finset.mem_insert_of_mem (Finset.mem_singleton_self qf))))
      (by
        have : Nonempty {v // v ∈ Δbar} := ⟨⟨qe, by simp [Δbar]⟩⟩
        have hadj : (nonOrthoGraph _ (reducedSymplecticForm_isAlt ω hAlt Δ) Δbar).Adj
            ⟨qe, by simp [Δbar]⟩ ⟨qf, by simp [Δbar]⟩ := by
          change reducedSymplecticForm ω hAlt Δ qe qf ≠ 0; rw [hqef]; norm_num
        have hq (x : {v // v ∈ Δbar}) : x = ⟨qe, by simp [Δbar]⟩ ∨ x = ⟨qf, by simp [Δbar]⟩ :=
          (Finset.mem_insert.mp x.2).imp Subtype.ext fun h ↦ Subtype.ext (Finset.mem_singleton.mp h)
        exact SimpleGraph.Connected.mk fun a b ↦ by
          rcases hq a with rfl | rfl <;> rcases hq b with rfl | rfl <;>
            first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable)).1,
    symplecticPLVariation_mem_spLieSubalgebra ω hAlt e₀ 1,
    isLieSemisimple_evenTensorPow_reducedVanishing ω hAlt Δ⟩

/-- **Drop-One Sharpness 1 (Dropping Non-Orthogonality Connectedness on `ℚ^4`)**:
`disconnectedBasisFinset ℚ` spans `ℚ^4` with zero radical `E_rad = ⊥`, yet has disconnected
non-orthogonality graph, proper transvection subgroup in `Sp_4(ℚ)`, and reducible action. -/
theorem sharpness_drop_connectedness_symplectic_q4 :
    let ω := stdSymplecticForm 2 ℚ; let hAlt := stdSymplecticForm_isAlt 2 ℚ
    let Δ := disconnectedBasisFinset ℚ
    Submodule.span ℚ (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ)) = ⊤ ∧
      vanishingRadical ω (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ)) = ⊥ ∧
      ¬ (nonOrthoGraph ω hAlt Δ).Connected ∧
      spTransvectionSubgroupOn ω hAlt (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ)) ≠ ⊤ ∧
      ¬ ActsIrreducibly (spTransvectionSubgroupOn ω hAlt (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ))) ∧
      ¬ ActsIrreducibly (picardLefschetzSubgroup ω hAlt (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ))) := by
  intro ω hAlt Δ
  obtain ⟨hspan, -, hnot_conn, hne_top, hnot_irr⟩ :=
    disconnectedBasisFinset_strict_subgroup_and_reducible ℚ
  have hsub : picardLefschetzSubgroup ω hAlt (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ)) ≤
      spTransvectionSubgroupOn ω hAlt (Δ : Set ((Fin 2 ⊕ Fin 2) → ℚ)) :=
    (Subgroup.closure_le _).mpr fun _ ⟨δ, hδ, ht⟩ ↦ by
      rcases ht with rfl | rfl <;> exact Subgroup.subset_closure ⟨δ, hδ, _, rfl⟩
  exact ⟨hspan, by
      rw [vanishingRadical, vanishingSubmodule, hspan, top_inf_eq, eq_bot_iff]
      exact fun v hv ↦ (hAlt.isRefl.nondegenerate_iff_separatingLeft.mp
        (stdSymplecticForm_nondegenerate 2 ℚ)) v fun w ↦
        hAlt.isRefl w v ((BilinForm.mem_orthogonal_iff.mp hv) w Submodule.mem_top),
    hnot_conn, hne_top, hnot_irr, fun hirr ↦ hnot_irr ⟨hirr.1, fun W hW ↦ hirr.2 W fun g hg ↦
      hW g (hsub hg)⟩⟩

/-- **Drop-One Sharpness 2 (Dropping `q^d`-Similitude Pairing in Weight-`≤ d` → Purity)**:
on `ℚ` at `q = 5, d = 2`, `F = id` satisfies `HasIotaWeightsLE` at weight `2` and admits a
3-step Leray filtration, yet fails weight-`2` purity and admits no `5^2`-similitude pairing. -/
theorem sharpness_drop_similitude_pairing_purity :
    let F : ℚ →ₗ[ℚ] ℚ := LinearMap.id; let Z : (Fin 0 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ) := 0
    Module.End.HasIotaWeightsLE (algebraMap ℚ ℂ) 5 1 2 F ∧
      IsBlowupThreeStepLeray F F Z Z ∧
      ¬ Module.End.IsIotaPunctuallyPure (algebraMap ℚ ℂ) 5 1 2 F ∧
      ¬ ∃ B : BilinForm ℚ ℚ, B.Nondegenerate ∧ ∀ x y, B (F x) (F y) = (5 : ℚ) ^ 2 * B x y := by
  intro F Z
  exact ⟨fun α hα ↦ by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hα)
      obtain rfl : α = 1 := mul_right_cancel₀ hv0 (by simpa [F] using
        (Module.End.mem_eigenspace_iff.mp hv).symm); norm_num,
    ⟨ℚ, Fin 0 → ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, F, Z, LinearMap.id, 0, LinearMap.id, LinearMap.id,
      LinearMap.id, Function.injective_id, fun _ ↦ rfl, fun _ _ _ ↦ Subsingleton.elim _ _,
      Function.surjective_id, by simp, rfl, rfl, Function.injective_id, Function.surjective_id,
      by ext x; exact (Subsingleton.elim x 0).symm ▸ by simp, rfl, rfl⟩,
    fun hpure ↦ by
      have h := hpure 1 (Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
        ⟨1, Module.End.mem_eigenspace_iff.mpr (by simp [F]), one_ne_zero⟩); norm_num at h,
    fun ⟨B, hB, hsim⟩ ↦ one_ne_zero ((LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp hB ▸
      LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ by
        have hB11 : B 1 1 = 0 := by
          have := hsim 1 1; simp only [F, LinearMap.id_apply] at this; linarith
        simpa [hB11] using B.smul_right y 1 1) : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ)))⟩
end SchemeAnchorsAndGroundWitnesses
end PaperLib.AlgebraicGeometry.Cohomology.Etale
