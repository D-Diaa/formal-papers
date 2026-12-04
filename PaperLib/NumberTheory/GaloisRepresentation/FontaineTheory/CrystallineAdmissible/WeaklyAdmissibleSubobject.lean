/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.AdmissiblePolygonRule
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiExterior
public import PaperLib.NumberTheory.PadicHodge.AcyclicPhiModule
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Weakly Admissible Filtered $\varphi$-Modules, Strictness, Subobject Lattices, and Hodge Weights

Abelian, lattice-theoretic, and polygon structure of weakly admissible filtered
$(\varphi, N)$-modules (Fontaine 1994, §4.4; Colmez–Fontaine 2000, Prop. 1.3;
Fontaine–Laffaille 1982, §3) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): subobject/quotient/strict-SES characterizations, Fontaine's automatic strictness,
direct sums, rank-$1$ tensor twists, exact `hodgeWeights` multisets, `WeaklyAdmissibleSub` lattice
and duality `OrderIso`, bridges to `AdmissiblePolygonRule` and `FontaineLaffaille`, Laffaille's
weak admissibility theorem for `StronglyDivisibleLattice`, and rank-$1$/rank-$2$ classification.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct
namespace PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
/-! ### 1. Filtration Equality, Strict Morphisms, and Subobject/Quotient Weak Admissibility -/
section FiltrationAndStability
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D D₁ D₂ : Type*} [AddCommGroup D] [Module K₀ D]
  [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
private lemma injective_baseChange {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂]
    {f : E₁ →ₗ[K₀] E₂} (hf : Function.Injective f) : Function.Injective (f.baseChange K) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hc : (r.baseChange K).comp (f.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hc z
private lemma range_baseChange_eq_top {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂]
    {f : E₁ →ₗ[K₀] E₂} (hf : Function.Surjective f) : LinearMap.range (f.baseChange K) = ⊤ :=
  LinearMap.range_eq_top.mpr (LinearMap.lTensor_surjective K hf)
/-- Two exhaustive separated decreasing filtrations on a finite-dimensional space with pointwise
inclusion $F_1(i) \le F_2(i)$ and equal Hodge endpoints coincide identically. -/
theorem eq_of_le_of_hodgeEndpoint_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {F₁ F₂ : ℤ → Submodule K V}
    (hF₁ : Submodule.IsExhaustiveSeparatedDecreasing F₁)
    (hF₂ : Submodule.IsExhaustiveSeparatedDecreasing F₂)
    (hle : ∀ i : ℤ, F₁ i ≤ F₂ i)
    (heq : Submodule.hodgeEndpoint F₁ = Submodule.hodgeEndpoint F₂) : F₁ = F₂ := by
  obtain ⟨N₁, _, htop₁, hbot₁⟩ := hF₁.exists_stabilization
  obtain ⟨N₂, _, htop₂, hbot₂⟩ := hF₂.exists_stabilization
  let N : ℕ := (max N₁ N₂).toNat
  have hN : (N : ℤ) = max N₁ N₂ := Int.toNat_of_nonneg (by omega)
  have ht1 : ∀ i ≤ -(N : ℤ), F₁ i = ⊤ := fun i _ ↦ htop₁ i (by omega)
  have hb1 : ∀ i ≥ (N : ℤ) + 1, F₁ i = ⊥ := fun i _ ↦ hbot₁ i (by omega)
  have ht2 : ∀ i ≤ -(N : ℤ), F₂ i = ⊤ := fun i _ ↦ htop₂ i (by omega)
  have hb2 : ∀ i ≥ (N : ℤ) + 1, F₂ i = ⊥ := fun i _ ↦ hbot₂ i (by omega)
  have hs1 := Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₁.antitone N ht1 hb1
  have hs2 := Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₂.antitone N ht2 hb2
  have hterm := (Finset.sum_eq_sum_iff_of_le fun m (_ : m ∈ Finset.range (2 * N)) ↦
    Int.ofNat_le.mpr (Submodule.finrank_mono (hle _))).mp (by rw [hs1, hs2] at heq; linarith)
  funext i; by_cases hi1 : i ≤ -(N : ℤ)
  · rw [ht1 i hi1, ht2 i hi1]
  · by_cases hi2 : (N : ℤ) + 1 ≤ i
    · rw [hb1 i hi2, hb2 i hi2]
    · have hfr := hterm (i + (N : ℤ) - 1).toNat (Finset.mem_range.mpr (by omega))
      rw [show -(N : ℤ) + ((i + (N : ℤ) - 1).toNat : ℤ) + 1 = i by omega] at hfr
      exact Submodule.eq_of_le_of_finrank_eq (hle i) (Int.ofNat.inj hfr)
/-- Strictness of a filtered $(\varphi, N)$-morphism $f : M_1 \to M_2$ on Hodge filtrations. -/
@[expose] def IsStrictMorphism (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (f : D₁ →ₗ[K₀] D₂) : Prop :=
  M₁.IsMorphism M₂ f ∧
    ∀ i : ℤ, (M₁.filtration i).map (f.baseChange K) =
      M₂.filtration i ⊓ LinearMap.range (f.baseChange K)
/-- Unfolded characterization of `IsStrictMorphism`. -/
theorem isStrictMorphism_def (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (f : D₁ →ₗ[K₀] D₂) :
    IsStrictMorphism M₁ M₂ f = (M₁.IsMorphism M₂ f ∧
      ∀ i : ℤ, (M₁.filtration i).map (f.baseChange K) =
        M₂.filtration i ⊓ LinearMap.range (f.baseChange K)) := rfl
/-- The kernel of any filtered $(\varphi, N)$-morphism is $(\varphi, N)$-stable. -/
theorem isPhiNStable_ker {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {f : D₁ →ₗ[K₀] D₂} (hf : M₁.IsMorphism M₂ f) :
    M₁.IsPhiNStable (LinearMap.ker f) :=
  ⟨fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [hf.1 x, hx, map_zero],
   fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [hf.2.1 x, hx, map_zero]⟩
/-- The image of any filtered $(\varphi, N)$-morphism is $(\varphi, N)$-stable. -/
theorem isPhiNStable_range {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {f : D₁ →ₗ[K₀] D₂} (hf : M₁.IsMorphism M₂ f) :
    M₂.IsPhiNStable (LinearMap.range f) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact ⟨M₁.frobenius x, hf.1 x⟩,
   by rintro _ ⟨x, rfl⟩; exact ⟨M₁.monodromy x, hf.2.1 x⟩⟩
/-- Intersection of two $(\varphi, N)$-stable subspaces is $(\varphi, N)$-stable. -/
theorem isPhiNStable_inf {M : FilteredPhiNModule p K₀ σ K D} {D₁ D₂ : Submodule K₀ D}
    (hD₁ : M.IsPhiNStable D₁) (hD₂ : M.IsPhiNStable D₂) : M.IsPhiNStable (D₁ ⊓ D₂) :=
  ⟨fun x hx ↦ ⟨hD₁.1 x hx.1, hD₂.1 x hx.2⟩, fun x hx ↦ ⟨hD₁.2 x hx.1, hD₂.2 x hx.2⟩⟩
/-- Sum of two $(\varphi, N)$-stable subspaces is $(\varphi, N)$-stable. -/
theorem isPhiNStable_sup {M : FilteredPhiNModule p K₀ σ K D} {D₁ D₂ : Submodule K₀ D}
    (hD₁ : M.IsPhiNStable D₁) (hD₂ : M.IsPhiNStable D₂) : M.IsPhiNStable (D₁ ⊔ D₂) :=
  ⟨fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hD₁.1 a ha))
      (Submodule.mem_sup_right (hD₂.1 b hb)),
   fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hD₁.2 a ha))
      (Submodule.mem_sup_right (hD₂.2 b hb))⟩
/-- Inclusion of a $(\varphi, N)$-stable subobject is a strict morphism. -/
theorem isStrictMorphism_subtype [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    IsStrictMorphism (M.subobject D' hD') M D'.subtype := by
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.map_comap_eq, inf_comm]; exact inf_le_left
  · rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.map_comap_eq, inf_comm]
/-- Canonical quotient map onto `M.quotient D' hD'` is a strict morphism. -/
theorem isStrictMorphism_mkQ [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    IsStrictMorphism M (M.quotient D' hD') D'.mkQ := by
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl⟩, fun i ↦ ?_⟩
  rw [range_baseChange_eq_top D'.mkQ_surjective, inf_top_eq,
    FilteredPhiNModule.quotient_filtration, Submodule.pushforwardZFiltration_apply]
end FiltrationAndStability
section SubobjectQuotientStrictness
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D D₁ D₂ : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
  [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
  [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
private lemma subobject_isWeaklyAdmissible_congr {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} {A B : Submodule K₀ D} (hAB : A = B)
    (hA : M.IsPhiNStable A) (hB : M.IsPhiNStable B) :
    (M.subobject A hA).IsWeaklyAdmissible v ↔ (M.subobject B hB).IsWeaklyAdmissible v := by
  subst hAB; rfl
private lemma isIso_subobject_of_injective {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M : FilteredPhiNModule p K₀ σ K D} {ι : D₁ →ₗ[K₀] D}
    (hι : Function.Injective ι) (hιm : M₁.IsMorphism M ι)
    (hfil : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i) :
    M₁.IsIso (M.subobject (LinearMap.range ι) (isPhiNStable_range hιm))
      (LinearEquiv.ofInjective ι hι) := by
  have _ : FiniteDimensional K₀ D₁ := inferInstance
  let R := LinearMap.range ι; let e := LinearEquiv.ofInjective ι hι
  refine ⟨fun x ↦ Subtype.ext (hιm.1 x), fun x ↦ Subtype.ext (hιm.2.1 x), fun i ↦ ?_⟩
  have hc : R.subtype.baseChange K ∘ₗ e.toLinearMap.baseChange K = ι.baseChange K := by
    rw [← LinearMap.baseChange_comp]; rfl
  have hp : ((M.subobject R (isPhiNStable_range hιm)).filtration i).comap
      (e.toLinearMap.baseChange K) = M₁.filtration i := by
    ext z; have hz := LinearMap.congr_fun hc z; simp only [LinearMap.comp_apply] at hz
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap, ← hfil i, hz]
  rw [← hp, Submodule.map_comap_eq, range_baseChange_eq_top e.surjective, top_inf_eq]
private lemma subobject_map_subtype_isIso (M : FilteredPhiNModule p K₀ σ K D)
    {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D')
    (E : Submodule K₀ D') (hE : (M.subobject D' hD').IsPhiNStable E) :
    let E' : Submodule K₀ D := E.map D'.subtype
    have hE' : M.IsPhiNStable E' :=
      ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨(M.subobject D' hD').frobenius x, hE.1 x hx, rfl⟩,
       by rintro _ ⟨x, hx, rfl⟩; exact ⟨(M.subobject D' hD').monodromy x, hE.2 x hx, rfl⟩⟩
    ((M.subobject D' hD').subobject E hE).IsIso (M.subobject E' hE')
      (E.equivMapOfInjective D'.subtype D'.injective_subtype) := by
  intro E' hE'; let e := E.equivMapOfInjective D'.subtype D'.injective_subtype
  have hc : E'.subtype.baseChange K ∘ₗ e.toLinearMap.baseChange K =
      D'.subtype.baseChange K ∘ₗ E.subtype.baseChange K := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
  have hp : ((M.subobject E' hE').filtration i).comap (e.toLinearMap.baseChange K) =
      ((M.subobject D' hD').subobject E hE).filtration i := by
    ext z; have hz := LinearMap.congr_fun hc z; simp only [LinearMap.comp_apply] at hz
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap, ← LinearMap.comp_apply, hz]
  rw [← hp, Submodule.map_comap_eq, range_baseChange_eq_top e.surjective, top_inf_eq]
/-- **Subobject Weak Admissibility Criterion**: inside weakly admissible $M$, a stable subobject
$D' \le D$ is weakly admissible iff $\deg_{\mathrm{FF}}(D') = 0$. -/
theorem isWeaklyAdmissible_subobject_iff_ffDeg_eq_zero {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D') :
    (M.subobject D' hD').IsWeaklyAdmissible v ↔ (M.subobject D' hD').ffDeg v = 0 := by
  refine ⟨fun h ↦ by rw [FilteredPhiNModule.ffDeg_def, h.1, sub_self], fun hdeg ↦ ?_⟩
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  refine ⟨by rw [FilteredPhiNModule.ffDeg_def] at hdeg; omega, fun E hE ↦ ?_⟩
  have hiso := subobject_map_subtype_isIso M hD' E hE
  rw [hiso.hodgeEndpoint_eq, hiso.newtonEndpoint_eq hv]; exact hWA.2 _ _
/-- **Subobject Endpoint Equality Criterion**: inside weakly admissible $M$, a stable subobject
$D'$ is weakly admissible iff $t_H(D') = t_N(D')$. -/
theorem isWeaklyAdmissible_subobject_iff_hodge_eq_newton {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D') :
    (M.subobject D' hD').IsWeaklyAdmissible v ↔
      (M.subobject D' hD').hodgeEndpoint = (M.subobject D' hD').newtonEndpoint v := by
  rw [isWeaklyAdmissible_subobject_iff_ffDeg_eq_zero hv hWA hD', FilteredPhiNModule.ffDeg_def,
    sub_eq_zero]
/-- **Quotient Weak Admissibility Equivalence**: for weakly admissible $M$ and stable $D' \le D$,
the quotient $M / D'$ is weakly admissible iff $D'$ is weakly admissible. -/
theorem isWeaklyAdmissible_quotient_iff_subobject {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D') :
    (M.quotient D' hD').IsWeaklyAdmissible v ↔ (M.subobject D' hD').IsWeaklyAdmissible v := by
  have hsum := M.ffDeg_subobject_add_quotient hv D' hD'
  have hM0 : M.ffDeg v = 0 := by rw [FilteredPhiNModule.ffDeg_def, hWA.1, sub_self]
  rw [isWeaklyAdmissible_subobject_iff_ffDeg_eq_zero hv hWA hD',
    FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero]
  refine ⟨fun ⟨_, hq0⟩ ↦ by linarith [hsum, hM0, hq0], fun hs0 ↦ ⟨?_, by linarith [hsum, hM0, hs0]⟩⟩
  exact hWA.isAcyclic.of_strict_surjective hv D'.mkQ_surjective (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl)
/-- If $M$ is weakly admissible and stable $D' \le D$ has $t_H(D') = t_N(D')$, then both $D'$ and
$M / D'$ are weakly admissible. -/
theorem isWeaklyAdmissible_subobject_and_quotient {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D')
    (heq : (M.subobject D' hD').hodgeEndpoint = (M.subobject D' hD').newtonEndpoint v) :
    (M.subobject D' hD').IsWeaklyAdmissible v ∧ (M.quotient D' hD').IsWeaklyAdmissible v :=
  have hsub := (isWeaklyAdmissible_subobject_iff_hodge_eq_newton hv hWA hD').mpr heq
  ⟨hsub, (isWeaklyAdmissible_quotient_iff_subobject hv hWA hD').mpr hsub⟩
/-- **Extension Closure of Weak Admissibility** (Fontaine 1994, Prop. 4.4.4): on a strict short
exact sequence $0 \to M_1 \xrightarrow{\iota} M \xrightarrow{\pi} M_2 \to 0$, if $M_1, M_2$ are
weakly admissible then $M$ is weakly admissible. -/
theorem isWeaklyAdmissible_of_strict_exact {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M : FilteredPhiNModule p K₀ σ K D}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hιφ : ∀ x, M.frobenius (ι x) = ι (M₁.frobenius x))
    (hπφ : ∀ x, π (M.frobenius x) = M₂.frobenius (π x))
    (hιN : ∀ x, M.monodromy (ι x) = ι (M₁.monodromy x))
    (hπN : ∀ x, π (M.monodromy x) = M₂.monodromy (π x))
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i)
    (h₁ : M₁.IsWeaklyAdmissible v) (h₂ : M₂.IsWeaklyAdmissible v) : M.IsWeaklyAdmissible v := by
  have hff_M : M.ffDeg v = 0 := by
    rw [FilteredPhiNModule.ffDeg_eq_add_of_strict_exact hv hι hπ hex hιφ hπφ hfil_comap hfil_map,
      FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def, h₁.1, h₂.1]; ring
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  refine ⟨by rw [FilteredPhiNModule.ffDeg_def] at hff_M; omega, fun U hU ↦ ?_⟩
  let U₁ := U.comap ι; let U₂ := U.map π
  have hU₁ : M₁.IsPhiNStable U₁ :=
    ⟨fun x hx ↦ by rw [Submodule.mem_comap, ← hιφ x]; exact hU.1 (ι x) hx,
     fun x hx ↦ by rw [Submodule.mem_comap, ← hιN x]; exact hU.2 (ι x) hx⟩
  have hU₂ : M₂.IsPhiNStable U₂ :=
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨M.frobenius x, hU.1 x hx, hπφ x⟩,
     by rintro _ ⟨x, hx, rfl⟩; exact ⟨M.monodromy x, hU.2 x hx, hπN x⟩⟩
  let ιU : U₁ →ₗ[K₀] U := (ι.comp U₁.subtype).codRestrict U fun x ↦ x.2
  let πU : U →ₗ[K₀] U₂ := (π.comp U.subtype).codRestrict U₂ fun x ↦ ⟨x.1, x.2, rfl⟩
  have hιU : Function.Injective ιU := fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
  have hπU : Function.Surjective πU := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  have hexU : Function.Exact ιU πU := fun ⟨x, hx⟩ ↦ by
    simp only [πU, ιU, Subtype.ext_iff, ZeroMemClass.coe_zero, Set.mem_range]
    exact ⟨fun h0 ↦ let ⟨y, hy⟩ := (hex x).mp h0; ⟨⟨y, by rw [Submodule.mem_comap, hy]; exact hx⟩,
      hy⟩, fun ⟨⟨y, _⟩, hy⟩ ↦ (hex x).mpr ⟨y, hy⟩⟩
  have hN := LinearEquiv.newtonEndpoint_eq_add_of_exact (φ₁ := (M₁.subobject U₁ hU₁).frobenius)
    (φ := (M.subobject U hU).frobenius) (φ₂ := (M₂.subobject U₂ hU₂).frobenius) hv hιU hπU hexU
    (fun x ↦ Subtype.ext (hιφ x.1)) (fun x ↦ Subtype.ext (hπφ x.1))
  have hι_c : U.subtype.baseChange K ∘ₗ ιU.baseChange K = ι.baseChange K ∘ₗ U₁.subtype.baseChange K
      := by rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  have hπ_c : U₂.subtype.baseChange K ∘ₗ πU.baseChange K = π.baseChange K ∘ₗ U.subtype.baseChange K
      := by rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  have hcom : ∀ i, ((M.subobject U hU).filtration i).comap (ιU.baseChange K) =
      (M₁.subobject U₁ hU₁).filtration i := fun i ↦ by
    ext z; have hz := LinearMap.congr_fun hι_c z; simp only [LinearMap.comp_apply] at hz
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap, ← hfil_comap i, hz]
  have hmap : ∀ i, ((M.subobject U hU).filtration i).map (πU.baseChange K) ≤
      (M₂.subobject U₂ hU₂).filtration i := fun i ↦ by
    rw [Submodule.map_le_iff_le_comap]; intro z hz; have hz' := LinearMap.congr_fun hπ_c z
    simp only [LinearMap.comp_apply] at hz'
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap] at hz ⊢
    rw [hz', ← hfil_map i]; exact Submodule.mem_map_of_mem hz
  have hH := Submodule.hodgeEndpoint_le_add_of_exact (K := K) (injective_baseChange hιU)
    (LinearMap.lTensor_surjective K hπU) (fun z ↦ lTensor_exact K hexU hπU z)
    (M₁.subobject U₁ hU₁).filtration_exhaustiveSeparatedDecreasing
    (M.subobject U hU).filtration_exhaustiveSeparatedDecreasing
    (M₂.subobject U₂ hU₂).filtration_exhaustiveSeparatedDecreasing hcom hmap
  have h1 := h₁.2 U₁ hU₁; have h2 := h₂.2 U₂ hU₂
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.newtonEndpoint_def, hN]
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.newtonEndpoint_def] at h1 h2; omega
/-- **Strict Short Exact Two-of-Three**: on a strict short exact sequence with $M$ weakly
admissible, $M_1$ is weakly admissible iff $t_H(M_1) = t_N(M_1)$ iff $M_2$ is weakly admissible. -/
theorem isWeaklyAdmissible_of_strict_exact_middle {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M : FilteredPhiNModule p K₀ σ K D}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hιm : M₁.IsMorphism M ι) (hπm : M.IsMorphism M₂ π)
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i)
    (hM : M.IsWeaklyAdmissible v) :
    (M₁.IsWeaklyAdmissible v ↔ M₁.hodgeEndpoint = M₁.newtonEndpoint v) ∧
      (M₁.IsWeaklyAdmissible v ↔ M₂.IsWeaklyAdmissible v) := by
  let R := LinearMap.range ι; have hR : M.IsPhiNStable R := isPhiNStable_range hιm
  have he₁ := isIso_subobject_of_injective hι hιm hfil_comap
  let e₂ : (D ⧸ R) ≃ₗ[K₀] D₂ := (Submodule.quotEquivOfEq R (LinearMap.ker π)
    hex.linearMap_ker_eq.symm).trans (π.quotKerEquivOfSurjective hπ)
  have he₂ : (M.quotient R hR).IsIso M₂ e₂ :=
    ⟨fun q ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R q; exact hπm.1 x,
     fun q ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R q; exact hπm.2.1 x,
     fun i ↦ by
      have hc : e₂.toLinearMap.baseChange K ∘ₗ R.mkQ.baseChange K = π.baseChange K := by
        rw [← LinearMap.baseChange_comp]; rfl
      rw [FilteredPhiNModule.quotient_filtration, Submodule.pushforwardZFiltration_apply,
        ← Submodule.map_comp, hc, hfil_map i]⟩
  rw [he₁.isWeaklyAdmissible_iff hv, he₁.hodgeEndpoint_eq, he₁.newtonEndpoint_eq hv,
    ← he₂.isWeaklyAdmissible_iff hv]
  exact ⟨isWeaklyAdmissible_subobject_iff_hodge_eq_newton hv hM hR,
    (isWeaklyAdmissible_quotient_iff_subobject hv hM hR).symm⟩
/-- **Fontaine's Automatic Strictness & Abelian Closure Theorem** (Fontaine 1994, Prop. 4.4.4;
Colmez–Fontaine 2000, Prop. 1.3): every morphism between weakly admissible modules is strict on
Hodge filtrations, with weakly admissible kernel, image, and cokernel. -/
theorem isStrictMorphism_of_isWeaklyAdmissible {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {f : D₁ →ₗ[K₀] D₂} (hf : M₁.IsMorphism M₂ f)
    (h₁ : M₁.IsWeaklyAdmissible v) (h₂ : M₂.IsWeaklyAdmissible v) :
    IsStrictMorphism M₁ M₂ f ∧
      (M₁.subobject (LinearMap.ker f) (isPhiNStable_ker hf)).IsWeaklyAdmissible v ∧
      (M₂.subobject (LinearMap.range f) (isPhiNStable_range hf)).IsWeaklyAdmissible v ∧
      (M₂.quotient (LinearMap.range f) (isPhiNStable_range hf)).IsWeaklyAdmissible v := by
  let K' := LinearMap.ker f; let I' := LinearMap.range f
  have hK' := isPhiNStable_ker hf; have hI' := isPhiNStable_range hf
  let Q := M₁.quotient K' hK'; let S := M₂.subobject I' hI'; let e := f.quotKerEquivRange
  have he_comp : I'.subtype.baseChange K ∘ₗ (e.baseChange K₀ K (D₁ ⧸ K') I').toLinearMap ∘ₗ
      K'.mkQ.baseChange K = f.baseChange K := by
    rw [show (e.baseChange K₀ K (D₁ ⧸ K') I').toLinearMap = e.toLinearMap.baseChange K from rfl,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  have he_φ : ∀ q, S.frobenius (e q) = e (Q.frobenius q) := fun q ↦
    let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective K' q; hx ▸ Subtype.ext (hf.1 x).symm
  have hfil_le : ∀ i, Submodule.pushforwardZFiltration
      (e.baseChange K₀ K (D₁ ⧸ K') I').toLinearMap Q.filtration i ≤ S.filtration i := fun i ↦ by
    rw [Submodule.pushforwardZFiltration_apply, FilteredPhiNModule.quotient_filtration,
      Submodule.pushforwardZFiltration_apply, FilteredPhiNModule.subobject_filtration,
      Submodule.pullbackZFiltration_apply, ← Submodule.map_comp, Submodule.map_le_iff_le_comap,
      ← Submodule.comap_comp, he_comp, ← Submodule.map_le_iff_le_comap]; exact hf.2.2 i
  have hN_eq : S.newtonEndpoint v = Q.newtonEndpoint v := by
    let b := Module.finBasis K₀ (D₁ ⧸ K')
    rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
      Q.frobenius.newtonEndpoint_eq_basis hv b, S.frobenius.newtonEndpoint_eq_basis hv (b.map e),
      Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
    congr 2; ext i j
    simp only [Module.Basis.semilinearToMatrix_apply, Module.Basis.map_apply, LinearEquiv.coe_coe,
      he_φ, Module.Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]
  have hH_le : Q.hodgeEndpoint ≤ S.hodgeEndpoint := by
    rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def,
      ← Submodule.hodgeEndpoint_pushforward_linearEquiv (e.baseChange K₀ K (D₁ ⧸ K') I')
        Q.filtration]
    exact Submodule.hodgeEndpoint_mono_of_le
      (Q.filtration_exhaustiveSeparatedDecreasing.pushforward_linearEquiv _)
      S.filtration_exhaustiveSeparatedDecreasing hfil_le
  have hQ_ge : 0 ≤ Q.ffDeg v :=
    (FilteredPhiNModule.isAcyclic_iff_forall_quotient_ffDeg_nonneg M₁ hv).mp h₁.isAcyclic K' hK'
  have hS_le : S.ffDeg v ≤ 0 := by
    rw [FilteredPhiNModule.ffDeg_def]; have : S.hodgeEndpoint ≤ S.newtonEndpoint v := h₂.2 I' hI'
    omega
  have hH_eq : Q.hodgeEndpoint = S.hodgeEndpoint := by
    rw [FilteredPhiNModule.ffDeg_def] at hQ_ge hS_le; omega
  have hfil_eq := eq_of_le_of_hodgeEndpoint_eq
    (Q.filtration_exhaustiveSeparatedDecreasing.pushforward_linearEquiv _)
    S.filtration_exhaustiveSeparatedDecreasing hfil_le
    (by rw [Submodule.hodgeEndpoint_pushforward_linearEquiv]; exact hH_eq)
  have hstrict : IsStrictMorphism M₁ M₂ f := ⟨hf, fun i ↦ by
    have hstep := congrFun hfil_eq i
    rw [Submodule.pushforwardZFiltration_apply, FilteredPhiNModule.quotient_filtration,
      Submodule.pushforwardZFiltration_apply, ← Submodule.map_comp] at hstep
    have hmap := congrArg (Submodule.map (I'.subtype.baseChange K)) hstep
    rw [← Submodule.map_comp, he_comp, FilteredPhiNModule.subobject_filtration,
      Submodule.pullbackZFiltration_apply, Submodule.map_comap_eq, inf_comm] at hmap
    rwa [show LinearMap.range (I'.subtype.baseChange K) = LinearMap.range (f.baseChange K) from by
      rw [← he_comp, LinearMap.range_comp, LinearMap.range_comp,
        range_baseChange_eq_top K'.mkQ_surjective, Submodule.map_top,
        LinearMap.range_eq_top.mpr (e.baseChange K₀ K _ _).surjective, Submodule.map_top]] at hmap⟩
  have hQ_wa : Q.IsWeaklyAdmissible v :=
    (FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero Q v).mpr
      ⟨h₁.isAcyclic.of_strict_surjective hv K'.mkQ_surjective (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl), by rw [FilteredPhiNModule.ffDeg_def] at hQ_ge hS_le ⊢; omega⟩
  have hI_wa := (isWeaklyAdmissible_subobject_iff_ffDeg_eq_zero hv h₂ hI').mpr
    (show S.ffDeg v = 0 by rw [FilteredPhiNModule.ffDeg_def] at hQ_ge hS_le ⊢; omega)
  exact ⟨hstrict, (isWeaklyAdmissible_quotient_iff_subobject hv h₁ hK').mp hQ_wa, hI_wa,
    (isWeaklyAdmissible_quotient_iff_subobject hv h₂ hI').mpr hI_wa⟩
/-- Every bijective morphism between weakly admissible modules is an isomorphism. -/
theorem isIso_of_bijective_isMorphism_of_isWeaklyAdmissible {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {e : D₁ ≃ₗ[K₀] D₂} (hf : M₁.IsMorphism M₂ e.toLinearMap)
    (h₁ : M₁.IsWeaklyAdmissible v) (h₂ : M₂.IsWeaklyAdmissible v) : M₁.IsIso M₂ e := by
  have hst := (isStrictMorphism_of_isWeaklyAdmissible hv hf h₁ h₂).1
  refine ⟨hf.1, hf.2.1, fun i ↦ ?_⟩
  rw [hst.2 i, range_baseChange_eq_top e.surjective, inf_top_eq]
end SubobjectQuotientStrictness
/-! ### 2. Direct Sums, Tensor Products, and Exact Hodge–Tate Weight Multisets -/
/-- Distributivity isomorphism $K \otimes_{K_0} (D_1 \times D_2) \simeq_K (K \otimes D_1) \times
(K \otimes D_2)$. -/
@[expose] def tensorProdEquiv (K₀ K D₁ D₂ : Type*) [CommRing K₀] [CommRing K] [Algebra K₀ K]
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂] :
    (K ⊗[K₀] (D₁ × D₂)) ≃ₗ[K] (K ⊗[K₀] D₁) × (K ⊗[K₀] D₂) :=
  LinearEquiv.ofLinearMap
    (((LinearMap.fst K₀ D₁ D₂).baseChange K).prod ((LinearMap.snd K₀ D₁ D₂).baseChange K))
    (((LinearMap.inl K₀ D₁ D₂).baseChange K).coprod ((LinearMap.inr K₀ D₁ D₂).baseChange K))
    (LinearMap.ext fun ⟨z₁, z₂⟩ ↦ by
      change (((LinearMap.fst K₀ D₁ D₂).baseChange K) ((LinearMap.inl K₀ D₁ D₂).baseChange K z₁ +
        (LinearMap.inr K₀ D₁ D₂).baseChange K z₂),
        ((LinearMap.snd K₀ D₁ D₂).baseChange K) ((LinearMap.inl K₀ D₁ D₂).baseChange K z₁ +
        (LinearMap.inr K₀ D₁ D₂).baseChange K z₂)) = (z₁, z₂)
      simp only [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, LinearMap.snd_comp_inl,
        LinearMap.snd_comp_inr, LinearMap.baseChange_id, LinearMap.baseChange_zero]; simp)
    (TensorProduct.AlgebraTensorModule.ext fun c ⟨x, y⟩ ↦ by
      change c ⊗ₜ[K₀] (x, (0 : D₂)) + c ⊗ₜ[K₀] ((0 : D₁), y) = c ⊗ₜ[K₀] (x, y)
      rw [← TensorProduct.tmul_add]; simp)

section DirectSumTensorAndHodgeWeights
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D D₁ D₂ : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
  [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
  [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
/-- Direct sum $M_1 \oplus M_2$ of two filtered $(\varphi, N)$-modules on $D_1 \times D_2$. -/
@[expose] def prodModule (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) : FilteredPhiNModule p K₀ σ K (D₁ × D₂) where
  frobenius :=
    { toFun x := (M₁.frobenius x.1, M₂.frobenius x.2)
      invFun x := (M₁.frobenius.symm x.1, M₂.frobenius.symm x.2)
      left_inv x := Prod.ext (M₁.frobenius.symm_apply_apply x.1) (M₂.frobenius.symm_apply_apply x.2)
      right_inv x := Prod.ext (M₁.frobenius.apply_symm_apply x.1)
        (M₂.frobenius.apply_symm_apply x.2)
      map_add' x y := Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
      map_smul' c x := Prod.ext (M₁.frobenius.map_smulₛₗ c x.1) (M₂.frobenius.map_smulₛₗ c x.2) }
  monodromy := M₁.monodromy.prodMap M₂.monodromy
  filtration := Submodule.pullbackZFiltration (tensorProdEquiv K₀ K D₁ D₂).toLinearMap
    (fun i ↦ (M₁.filtration i).prod (M₂.filtration i))
  monodromy_nilpotent := by
    obtain ⟨m₁, hm₁⟩ := M₁.monodromy_nilpotent; obtain ⟨m₂, hm₂⟩ := M₂.monodromy_nilpotent
    refine ⟨max m₁ m₂, LinearMap.ext fun x ↦ ?_⟩
    have hpow : ∀ (n : ℕ) (y : D₁ × D₂), ((M₁.monodromy.prodMap M₂.monodromy) ^ n) y =
        ((M₁.monodromy ^ n) y.1, (M₂.monodromy ^ n) y.2) := fun n ↦ by
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro y; rw [pow_succ', pow_succ', pow_succ']
        change (M₁.monodromy.prodMap M₂.monodromy) (((M₁.monodromy.prodMap M₂.monodromy) ^ n) y) = _
        rw [ih y]; rfl
    rw [hpow, LinearMap.zero_apply,
      show M₁.monodromy ^ max m₁ m₂ = 0 from by
        rw [show max m₁ m₂ = (max m₁ m₂ - m₁) + m₁ by omega, pow_add, hm₁, mul_zero],
      show M₂.monodromy ^ max m₁ m₂ = 0 from by
        rw [show max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ by omega, pow_add, hm₂, mul_zero]]; simp
  monodromy_frobenius x := Prod.ext (M₁.monodromy_frobenius x.1) (M₂.monodromy_frobenius x.2)
  filtration_exhaustiveSeparatedDecreasing := by
    obtain ⟨N₁, _, ht₁, hb₁⟩ := M₁.filtration_exhaustiveSeparatedDecreasing.exists_stabilization
    obtain ⟨N₂, _, ht₂, hb₂⟩ := M₂.filtration_exhaustiveSeparatedDecreasing.exists_stabilization
    refine Submodule.IsExhaustiveSeparatedDecreasing.pullback_linearEquiv
      (tensorProdEquiv K₀ K D₁ D₂)
      ⟨fun _ _ h ↦ Submodule.prod_mono (M₁.filtration_exhaustiveSeparatedDecreasing.antitone h)
        (M₂.filtration_exhaustiveSeparatedDecreasing.antitone h),
       eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem (-(max N₁ N₂))
        (by rw [ht₁ _ (by omega), ht₂ _ (by omega)]; exact ⟨trivial, trivial⟩),
       eq_bot_iff.mpr fun _ hx ↦ by
        have h := (Submodule.mem_iInf _).mp hx (max N₁ N₂ + 1)
        rw [hb₁ _ (by omega), hb₂ _ (by omega)] at h; exact Prod.ext h.1 h.2⟩
/-- **Direct-Sum Closure and Reflection of Weak Admissibility**: $M_1 \oplus M_2$ is weakly
admissible iff both $M_1$ and $M_2$ are weakly admissible. -/
theorem isWeaklyAdmissible_prodModule_iff {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom)
    (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (prodModule M₁ M₂).IsWeaklyAdmissible v ↔
      M₁.IsWeaklyAdmissible v ∧ M₂.IsWeaklyAdmissible v := by
  let ι₁ := LinearMap.inl K₀ D₁ D₂; let ι₂ := LinearMap.inr K₀ D₁ D₂
  let π₂ := LinearMap.snd K₀ D₁ D₂
  have hι₁ : ∀ z, tensorProdEquiv K₀ K D₁ D₂ (ι₁.baseChange K z) = (z, 0) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c d =>
      change ((LinearMap.fst K₀ D₁ D₂).baseChange K (c ⊗ₜ[K₀] (d, (0 : D₂))),
        (LinearMap.snd K₀ D₁ D₂).baseChange K (c ⊗ₜ[K₀] (d, (0 : D₂)))) = (c ⊗ₜ[K₀] d, 0); simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]; simp
  have hι₂ : ∀ z, tensorProdEquiv K₀ K D₁ D₂ (ι₂.baseChange K z) = (0, z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c d =>
      change ((LinearMap.fst K₀ D₁ D₂).baseChange K (c ⊗ₜ[K₀] ((0 : D₁), d)),
        (LinearMap.snd K₀ D₁ D₂).baseChange K (c ⊗ₜ[K₀] ((0 : D₁), d))) = (0, c ⊗ₜ[K₀] d); simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]; simp
  have hcom₁ : ∀ i, ((prodModule M₁ M₂).filtration i).comap (ι₁.baseChange K) = M₁.filtration i :=
    fun i ↦ by
      ext z; change (tensorProdEquiv K₀ K D₁ D₂ (ι₁.baseChange K z)).1 ∈ M₁.filtration i ∧
        (tensorProdEquiv K₀ K D₁ D₂ (ι₁.baseChange K z)).2 ∈ M₂.filtration i ↔ _
      rw [hι₁ z]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Submodule.zero_mem _⟩⟩
  have hcom₂ : ∀ i, ((prodModule M₁ M₂).filtration i).comap (ι₂.baseChange K) = M₂.filtration i :=
    fun i ↦ by
      ext z; change (tensorProdEquiv K₀ K D₁ D₂ (ι₂.baseChange K z)).1 ∈ M₁.filtration i ∧
        (tensorProdEquiv K₀ K D₁ D₂ (ι₂.baseChange K z)).2 ∈ M₂.filtration i ↔ _
      rw [hι₂ z]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Submodule.zero_mem _, h⟩⟩
  have hmap₂ : ∀ i, ((prodModule M₁ M₂).filtration i).map (π₂.baseChange K) = M₂.filtration i :=
    fun i ↦ by
      ext w; refine ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hz.2, fun hw ↦
        ⟨(tensorProdEquiv K₀ K D₁ D₂).symm (0, w), ?_, ?_⟩⟩
      · change (tensorProdEquiv K₀ K D₁ D₂ _).1 ∈ _ ∧ (tensorProdEquiv K₀ K D₁ D₂ _).2 ∈ _
        rw [(tensorProdEquiv K₀ K D₁ D₂).apply_symm_apply]; exact ⟨Submodule.zero_mem _, hw⟩
      · change (tensorProdEquiv K₀ K D₁ D₂ ((tensorProdEquiv K₀ K D₁ D₂).symm (0, w))).2 = w
        rw [(tensorProdEquiv K₀ K D₁ D₂).apply_symm_apply]
  have hex : Function.Exact ι₁ π₂ := fun ⟨a, b⟩ ↦ by
    simp only [ι₁, π₂, LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
    exact ⟨fun h ↦ ⟨a, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
  have h1φ : ∀ x, (prodModule M₁ M₂).frobenius (ι₁ x) = ι₁ (M₁.frobenius x) :=
    fun _ ↦ Prod.ext rfl (map_zero M₂.frobenius)
  have h1N : ∀ x, (prodModule M₁ M₂).monodromy (ι₁ x) = ι₁ (M₁.monodromy x) :=
    fun _ ↦ Prod.ext rfl (map_zero M₂.monodromy)
  refine ⟨fun hP ↦ ?_, fun ⟨h₁, h₂⟩ ↦ isWeaklyAdmissible_of_strict_exact hv LinearMap.inl_injective
    Prod.snd_surjective hex h1φ (fun _ ↦ rfl) h1N (fun _ ↦ rfl) hcom₁ hmap₂ h₁ h₂⟩
  have h1m : M₁.IsMorphism (prodModule M₁ M₂) ι₁ :=
    ⟨fun x ↦ (h1φ x).symm, fun x ↦ (h1N x).symm,
     fun i ↦ Submodule.map_le_iff_le_comap.mpr (hcom₁ i).ge⟩
  have h2m : M₂.IsMorphism (prodModule M₁ M₂) ι₂ :=
    ⟨fun _ ↦ Prod.ext (map_zero M₁.frobenius).symm rfl,
     fun _ ↦ Prod.ext (map_zero M₁.monodromy).symm rfl,
     fun i ↦ Submodule.map_le_iff_le_comap.mpr (hcom₂ i).ge⟩
  have he₁ := isIso_subobject_of_injective LinearMap.inl_injective h1m hcom₁
  have he₂ := isIso_subobject_of_injective LinearMap.inr_injective h2m hcom₂
  have h1le : M₁.hodgeEndpoint ≤ M₁.newtonEndpoint v := by
    rw [he₁.hodgeEndpoint_eq, he₁.newtonEndpoint_eq hv]; exact hP.2 _ (isPhiNStable_range h1m)
  have h2le : M₂.hodgeEndpoint ≤ M₂.newtonEndpoint v := by
    rw [he₂.hodgeEndpoint_eq, he₂.newtonEndpoint_eq hv]; exact hP.2 _ (isPhiNStable_range h2m)
  have hff := FilteredPhiNModule.ffDeg_eq_add_of_strict_exact (M := prodModule M₁ M₂) hv
    LinearMap.inl_injective Prod.snd_surjective hex h1φ (fun _ ↦ rfl) hcom₁ hmap₂
  rw [show (prodModule M₁ M₂).ffDeg v = 0 from by rw [FilteredPhiNModule.ffDeg_def, hP.1, sub_self],
    FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def] at hff
  have ⟨hiff1, hiff2⟩ := isWeaklyAdmissible_of_strict_exact_middle hv LinearMap.inl_injective
    Prod.snd_surjective hex h1m ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ (hmap₂ i).le⟩ hcom₁ hmap₂ hP
  have hM1 := hiff1.mpr (by omega); exact ⟨hM1, hiff2.mp hM1⟩
/-- Leibniz degree formula for tensor products. -/
theorem ffDeg_tensorProduct {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (M₁.tensorProduct M₂).ffDeg v =
      (Module.finrank K₀ D₂ : ℤ) * M₁.ffDeg v + (Module.finrank K₀ D₁ : ℤ) * M₂.ffDeg v := by
  rw [FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def,
    M₁.hodgeEndpoint_tensorProduct M₂, M₁.newtonEndpoint_tensorProduct M₂ hv]; ring
/-- Tensoring a filtered $(\varphi, N)$-module by a weakly admissible rank-$1$ module preserves and
reflects weak admissibility. -/
theorem isWeaklyAdmissible_tensorProduct_rankOne_iff {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (M : FilteredPhiNModule p K₀ σ K D) (c : K₀ˣ) (r : ℤ)
    (hcr : v.intVal (c : K₀) = r) :
    (M.tensorProduct (FilteredPhiNModule.rankOne p K₀ σ K c r)).IsWeaklyAdmissible v ↔
      M.IsWeaklyAdmissible v := by
  let R := FilteredPhiNModule.rankOne p K₀ σ K c r; let e := TensorProduct.rid K₀ D
  have heφ : ∀ z, e ((M.tensorProduct R).frobenius z) = (c : K₀) • M.frobenius (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      rw [FilteredPhiNModule.tensorProduct_frobenius, LinearEquiv.semilinearTensorCongr_tmul]
      change e (M.frobenius x ⊗ₜ[K₀] FilteredPhiNModule.rankOneFrobenius σ c a) = _
      rw [FilteredPhiNModule.rankOneFrobenius_apply]
      simp only [e, TensorProduct.rid_tmul, M.frobenius.map_smulₛₗ, smul_smul]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  have heN : ∀ z, e ((M.tensorProduct R).monodromy z) = M.monodromy (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      change e ((M.monodromy x) ⊗ₜ[K₀] a + x ⊗ₜ[K₀] (0 : K₀)) = M.monodromy (e (x ⊗ₜ[K₀] a))
      simp [e, TensorProduct.tmul_zero, map_smul]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have h_ff_sub : ∀ (U : Submodule K₀ (D ⊗[K₀] K₀)),
      ((M.tensorProduct R).IsPhiNStable U ↔ M.IsPhiNStable (U.map e.toLinearMap)) ∧
      ∀ (hU : (M.tensorProduct R).IsPhiNStable U) (hU' : M.IsPhiNStable (U.map e.toLinearMap)),
        ((M.tensorProduct R).subobject U hU).ffDeg v =
          (M.subobject (U.map e.toLinearMap) hU').ffDeg v := by
    intro U
    have hstab : (M.tensorProduct R).IsPhiNStable U ↔ M.IsPhiNStable (U.map e.toLinearMap) :=
      ⟨fun hU ↦ ⟨by
          rintro _ ⟨z, hz, rfl⟩
          have hm : (c : K₀) • M.frobenius (e z) ∈ U.map e.toLinearMap :=
            heφ z ▸ ⟨_, hU.1 z hz, rfl⟩
          simpa [smul_smul] using (U.map e.toLinearMap).smul_mem ((c⁻¹ : K₀ˣ) : K₀) hm,
        by rintro _ ⟨z, hz, rfl⟩; exact ⟨(M.tensorProduct R).monodromy z, hU.2 z hz, heN z⟩⟩,
       fun hU' ↦ ⟨fun z hz ↦ by
          have hm := (U.map e.toLinearMap).smul_mem (c : K₀) (hU'.1 (e z) ⟨z, hz, rfl⟩)
          rw [← heφ z] at hm; obtain ⟨w, hw, hwe⟩ := hm; exact e.injective hwe ▸ hw,
        fun z hz ↦ by
          have hm := hU'.2 (e z) ⟨z, hz, rfl⟩
          rw [← heN z] at hm; obtain ⟨w, hw, hwe⟩ := hm; exact e.injective hwe ▸ hw⟩⟩
    refine ⟨hstab, fun hU hU' ↦ ?_⟩
    let U' := U.map e.toLinearMap; let eU := e.submoduleMap U; let bU := Module.finBasis K₀ U
    have hN : ((M.tensorProduct R).subobject U hU).newtonEndpoint v =
        (M.subobject U' hU').newtonEndpoint v + (Module.finrank K₀ U : ℤ) * r := by
      rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
        ((M.tensorProduct R).subobject U hU).frobenius.newtonEndpoint_eq_basis hv bU,
        (M.subobject U' hU').frobenius.newtonEndpoint_eq_basis hv (bU.map eU),
        Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
        show bU.semilinearToMatrix ((M.tensorProduct R).subobject U hU).frobenius.toLinearMap =
            (c : K₀) • (bU.map eU).semilinearToMatrix (M.subobject U' hU').frobenius.toLinearMap
          from by
            ext i j; simp only [Module.Basis.semilinearToMatrix_apply, Matrix.smul_apply,
              smul_eq_mul, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
              LinearEquiv.coe_coe]
            rw [← eU.symm_apply_apply (((M.tensorProduct R).subobject U hU).frobenius (bU j)),
              show eU (((M.tensorProduct R).subobject U hU).frobenius (bU j)) =
                (c : K₀) • (M.subobject U' hU').frobenius (eU (bU j)) from Subtype.ext (heφ _),
              map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul],
        Matrix.det_smul, Fintype.card_fin, v.intVal_mul_of_ne_zero (pow_ne_zero _ c.ne_zero)
          ((bU.map eU).det_semilinearToMatrix_ne_zero (M.subobject U' hU').frobenius),
        v.intVal_pow_of_ne_zero c.ne_zero, hcr]; ring
    have hH : ((M.tensorProduct R).subobject U hU).hodgeEndpoint =
        (M.subobject U' hU').hodgeEndpoint + (Module.finrank K₀ U : ℤ) * r := by
      let eK : ((K ⊗[K₀] D) ⊗[K] (K ⊗[K₀] K₀)) ≃ₗ[K] (K ⊗[K₀] D) :=
        (LinearEquiv.lTensor (K ⊗[K₀] D)
          (TensorProduct.AlgebraTensorModule.rid K₀ K K)).trans (TensorProduct.rid K _)
      have hcauchy : ∀ i : ℤ, Submodule.cauchyTensorZFiltration M.filtration R.filtration i =
          (M.filtration (i - r)).comap eK.toLinearMap := fun i ↦ by
        refine le_antisymm (Submodule.cauchyTensorZFiltration_le_iff.mpr fun a x hx y hy ↦ ?_)
          fun u hu ↦ ?_
        · change y ∈ Submodule.stepZFiltration K (K ⊗[K₀] K₀) r (i - a) at hy
          rw [Submodule.stepZFiltration_apply] at hy; split_ifs at hy with hbr
          · have hle :=
              M.filtration_exhaustiveSeparatedDecreasing.antitone (show i - r ≤ a by omega)
            exact (M.filtration (i - r)).smul_mem _ (hle hx)
          · rw [Submodule.mem_bot] at hy; subst hy; simp
        · rw [show u = (eK u) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] (1 : K₀)) from eK.injective (by simp [eK])]
          exact Submodule.tmul_mem_cauchyTensorZFiltration (i := i - r) hu (by
            change _ ∈ Submodule.stepZFiltration K (K ⊗[K₀] K₀) r (i - (i - r))
            rw [sub_sub_cancel, Submodule.stepZFiltration_apply]; simp)
      have hfil_shift : ((M.tensorProduct R).subobject U hU).filtration =
          Submodule.pullbackZFiltration (eU.baseChange K₀ K U U').toLinearMap
            (fun i ↦ (M.subobject U' hU').filtration (i - r)) := funext fun i ↦ by
        ext z; simp only [FilteredPhiNModule.subobject_filtration,
          Submodule.pullbackZFiltration_apply, Submodule.mem_comap,
          FilteredPhiNModule.tensorProduct_filtration, LinearEquiv.coe_toLinearMap, hcauchy i]
        have heq : eK (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D K₀
            (U.subtype.baseChange K z)) =
            U'.subtype.baseChange K (eU.toLinearMap.baseChange K z) := by
          induction z using TensorProduct.inductionOn with
          | tmul k u =>
            rcases u with ⟨u, hu⟩
            change eK (TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D K₀
              (k ⊗ₜ[K₀] u)) = k ⊗ₜ[K₀] e u
            clear hu
            induction u using TensorProduct.inductionOn with
            | tmul d a =>
              simp only [eK, e, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
                TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
                TensorProduct.AlgebraTensorModule.rid_tmul, TensorProduct.rid_tmul]
              rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
                Algebra.smul_def, mul_one, algebraMap_smul]
            | add x y hx hy =>
              rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add e,
                TensorProduct.tmul_add]
          | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
        change eK _ ∈ M.filtration (i - r) ↔ _; rw [heq]; rfl
      rw [FilteredPhiNModule.hodgeEndpoint_def, hfil_shift,
        Submodule.hodgeEndpoint_pullback_linearEquiv]
      obtain ⟨b, w, hb⟩ :=
        (M.subobject U' hU').filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
      have hb_sh : Submodule.IsAdaptedZBasis
          (fun i ↦ (M.subobject U' hU').filtration (i - r)) b (fun k ↦ w k + r) := fun i ↦ by
        dsimp only; rw [hb (i - r)]; congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨j, hj, rfl⟩ <;> exact ⟨j, by omega, rfl⟩
      rw [hb_sh.hodgeEndpoint_eq_sum, FilteredPhiNModule.hodgeEndpoint_def,
        hb.hodgeEndpoint_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1; rw [Module.finrank_baseChange, eU.finrank_eq]
    rw [FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def, hH, hN]; ring
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero,
    FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero,
    FilteredPhiNModule.isAcyclic_iff, FilteredPhiNModule.isAcyclic_iff,
    show (M.tensorProduct R).ffDeg v = M.ffDeg v from by
      rw [ffDeg_tensorProduct hv M R, Module.finrank_self, Nat.cast_one, one_mul]
      dsimp only [R]
      rw [FilteredPhiNModule.ffDeg_def (FilteredPhiNModule.rankOne p K₀ σ K c r),
        FilteredPhiNModule.hodgeEndpoint_rankOne p σ K c r,
        FilteredPhiNModule.newtonEndpoint_rankOne p σ K c r hv, hcr, sub_self, mul_zero, add_zero]]
  refine ⟨fun ⟨hA, h0⟩ ↦ ⟨fun U' hU' ↦ ?_, h0⟩, fun ⟨hA, h0⟩ ↦ ⟨fun U hU ↦ ?_, h0⟩⟩
  · let U := U'.comap e.toLinearMap
    have hmapU : U.map e.toLinearMap = U' :=
      Submodule.map_comap_eq_self (LinearMap.range_eq_top.mpr e.surjective ▸ le_top)
    have hU : (M.tensorProduct R).IsPhiNStable U := (h_ff_sub U).1.mpr (hmapU.symm ▸ hU')
    have h1 := hA U hU; rw [(h_ff_sub U).2 hU (hmapU.symm ▸ hU')] at h1
    have hcongr : ∀ {A B : Submodule K₀ D}, A = B → ∀ (hA : M.IsPhiNStable A)
        (hB : M.IsPhiNStable B), (M.subobject A hA).ffDeg v = (M.subobject B hB).ffDeg v := by
      rintro _ _ rfl _ _; rfl
    rwa [hcongr hmapU _ hU'] at h1
  · have hU' := (h_ff_sub U).1.mp hU; rw [(h_ff_sub U).2 hU hU']; exact hA _ hU'
/-- The **Hodge–Tate weight multiset** $\mathrm{HT}(M) \in \mathrm{Multiset}\,\mathbb{Z}$. -/
@[expose] def hodgeWeights (M : FilteredPhiNModule p K₀ σ K D) : Multiset ℤ :=
  let N := M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization.choose
  (Finset.Icc (-N) N).val.bind fun i ↦
    Multiset.replicate (Submodule.zGradedDim M.filtration i) i
/-- Exact multiplicity formula: `(hodgeWeights M).count i = Submodule.zGradedDim M.filtration i`. -/
theorem count_hodgeWeights (M : FilteredPhiNModule p K₀ σ K D) (i : ℤ) :
    (hodgeWeights M).count i = Submodule.zGradedDim M.filtration i := by
  classical
  set N := M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization.choose
  obtain ⟨_, htop, hbot⟩ :=
    M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization.choose_spec
  change ((Finset.Icc (-N) N).val.bind fun j ↦
    Multiset.replicate (Submodule.zGradedDim M.filtration j) j).count i = _
  rw [Multiset.count_bind]
  change ∑ j ∈ Finset.Icc (-N) N,
      (Multiset.replicate (Submodule.zGradedDim M.filtration j) j).count i = _
  have hterm : ∀ j : ℤ,
      (Multiset.replicate (Submodule.zGradedDim M.filtration j) j).count i =
        if j = i then Submodule.zGradedDim M.filtration j else 0 := fun j ↦ by
    simp [Multiset.count_replicate, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.Icc (-N) N) i]; by_cases hi : i ∈ Finset.Icc (-N) N
  · simp [hi]
  · simp only [hi, ↓reduceIte]; rw [Finset.mem_Icc] at hi
    rw [Submodule.zGradedDim_eq_sub
      (M.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))]
    rcases not_and_or.mp hi with h1 | h2 <;> push Not at *
    · rw [htop i (by omega), htop (i + 1) (by omega), tsub_self]
    · rw [hbot i (by omega), hbot (i + 1) (by omega), tsub_self]
private lemma hodgeWeights_eq_map_of_isAdaptedZBasis {I : Type*} [Fintype I]
    {M : FilteredPhiNModule p K₀ σ K D} {b : Module.Basis I K (K ⊗[K₀] D)} {w : I → ℤ}
    (hb : Submodule.IsAdaptedZBasis M.filtration b w) :
    hodgeWeights M = Finset.univ.val.map w := by
  classical
  rw [Multiset.ext]; intro i
  rw [count_hodgeWeights M i, ← hb.card_filter_eq_zGradedDim i, Multiset.count_map]
  change (Finset.univ.filter fun j ↦ w j = i).card = (Finset.univ.filter fun j ↦ i = w j).card
  congr 1; ext j; simp [eq_comm]
/-- Cardinality of `hodgeWeights M` equals $\dim_{K_0} D$. -/
theorem card_hodgeWeights (M : FilteredPhiNModule p K₀ σ K D) :
    (hodgeWeights M).card = Module.finrank K₀ D := by
  obtain ⟨b, w, hb⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  rw [hodgeWeights_eq_map_of_isAdaptedZBasis hb, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin, Module.finrank_baseChange]
/-- Sum of the Hodge–Tate weights equals the Hodge endpoint $t_H(M)$. -/
theorem sum_hodgeWeights (M : FilteredPhiNModule p K₀ σ K D) :
    (hodgeWeights M).sum = M.hodgeEndpoint := by
  obtain ⟨b, w, hb⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  rw [hodgeWeights_eq_map_of_isAdaptedZBasis hb, FilteredPhiNModule.hodgeEndpoint_def,
    hb.hodgeEndpoint_eq_sum]; rfl
/-- **Exact Hodge–Tate Weight Additivity on Strict Short Exact Sequences**:
$\mathrm{HT}(M) = \mathrm{HT}(M_1) + \mathrm{HT}(M_2)$. -/
theorem hodgeWeights_eq_add_of_strict_exact {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M : FilteredPhiNModule p K₀ σ K D} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i) :
    hodgeWeights M = hodgeWeights M₁ + hodgeWeights M₂ := by
  rw [Multiset.ext]; intro i
  rw [Multiset.count_add, count_hodgeWeights, count_hodgeWeights, count_hodgeWeights]
  have hfin : ∀ j : ℤ, Module.finrank K (M.filtration j) =
      Module.finrank K (M₁.filtration j) + Module.finrank K (M₂.filtration j) := fun j ↦ by
    let _ : AddCommGroup (K ⊗[K₀] D) := TensorProduct.addCommGroup
    let _ : AddCommGroup (K ⊗[K₀] D₂) := TensorProduct.addCommGroup
    let _ : AddCommGroup (M.filtration j) := Submodule.addCommGroup (M.filtration j)
    let f : M.filtration j →ₗ[K] K ⊗[K₀] D₂ := (π.baseChange K).comp (M.filtration j).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    let g : M₁.filtration j →ₗ[K] M.filtration j :=
      ((ι.baseChange K).comp (M₁.filtration j).subtype).codRestrict (M.filtration j)
        fun ⟨_, hx⟩ ↦ by rw [← hfil_comap j] at hx; exact hx
    have hgr : LinearMap.range g = LinearMap.ker f := by
      ext ⟨w, hw⟩; simp only [LinearMap.mem_range, LinearMap.mem_ker, f, LinearMap.comp_apply,
        Submodule.coe_subtype]
      have hkw : π.baseChange K w = 0 ↔ w ∈ Set.range (ι.baseChange K) := lTensor_exact K hex hπ w
      rw [hkw, Set.mem_range]
      exact ⟨fun ⟨⟨x, _⟩, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩,
        fun ⟨x, h⟩ ↦ ⟨⟨x, by rw [← hfil_comap j, Submodule.mem_comap, h]; exact hw⟩, Subtype.ext h⟩⟩
    rw [show LinearMap.range f = M₂.filtration j from by rw [← hfil_map j]; ext; simp [f],
      ← hgr, LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext
        (injective_baseChange hι (congrArg Subtype.val h))), add_comm] at hrn
    exact hrn.symm
  have h0 := Submodule.finrank_succ_add_zGradedDim
    (M.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))
  have h1 := Submodule.finrank_succ_add_zGradedDim
    (M₁.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))
  have h2 := Submodule.finrank_succ_add_zGradedDim
    (M₂.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))
  have hi0 := hfin i; have hi1 := hfin (i + 1); omega
/-- Additivity of `hodgeWeights` across a $(\varphi, N)$-stable subobject and its quotient. -/
theorem hodgeWeights_subobject_add_quotient (M : FilteredPhiNModule p K₀ σ K D)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    hodgeWeights (M.subobject D' hD') + hodgeWeights (M.quotient D' hD') = hodgeWeights M :=
  (hodgeWeights_eq_add_of_strict_exact D'.injective_subtype D'.mkQ_surjective
    (fun x ↦ by simp [Submodule.Quotient.mk_eq_zero]) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
/-- Isomorphic filtered $(\varphi, N)$-modules have identical Hodge–Tate weight multisets. -/
theorem hodgeWeights_eq_of_isIso {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    hodgeWeights M₁ = hodgeWeights M₂ := by
  rw [Multiset.ext]; intro i; rw [count_hodgeWeights, count_hodgeWeights]
  have hfr : ∀ j : ℤ, Module.finrank K (M₁.filtration j) = Module.finrank K (M₂.filtration j) :=
    fun j ↦ he.2.2 j ▸ ((M₁.filtration j).equivMapOfInjective (e.toLinearMap.baseChange K)
      (injective_baseChange e.injective)).finrank_eq
  rw [Submodule.zGradedDim_eq_sub (M₁.filtration_exhaustiveSeparatedDecreasing.antitone
        (show i ≤ i + 1 by omega)),
      Submodule.zGradedDim_eq_sub (M₂.filtration_exhaustiveSeparatedDecreasing.antitone
        (show i ≤ i + 1 by omega)), hfr i, hfr (i + 1)]
/-- Duality reflection of Hodge–Tate weights: $\mathrm{HT}(M^*) = -\mathrm{HT}(M)$. -/
theorem hodgeWeights_dual (M : FilteredPhiNModule p K₀ σ K D) :
    hodgeWeights M.dual = (hodgeWeights M).map Neg.neg := by
  rw [Multiset.ext]; intro i; rw [count_hodgeWeights, Multiset.count_map]
  rw [show (Multiset.filter (fun x : ℤ ↦ i = -x) (hodgeWeights M)).card =
      (hodgeWeights M).count (-i) from by
    rw [Multiset.count_eq_card_filter_eq]; congr 1; apply Multiset.filter_congr; intro x _; omega,
    count_hodgeWeights]
  have hfr : ∀ j : ℤ, Module.finrank K (M.dual.filtration j) +
      Module.finrank K (M.filtration (1 - j)) = Module.finrank K (K ⊗[K₀] D) := fun j ↦ by
    let eD := (TensorProduct.isBaseChange K₀ D K).toDualBaseChange
    have hmap : (M.dual.filtration j).map eD.toLinearMap =
        (M.filtration (1 - j)).dualAnnihilator := by
      rw [FilteredPhiNModule.dual_filtration, Submodule.pullbackZFiltration_apply,
        Submodule.map_comap_eq, LinearMap.range_eq_top.mpr eD.surjective, top_inf_eq,
        Submodule.orthZFiltration_apply]
    have h1 := ((M.dual.filtration j).equivMapOfInjective eD.toLinearMap eD.injective).finrank_eq
    rw [hmap] at h1
    rw [h1, add_comm]; exact Subspace.finrank_add_finrank_dualAnnihilator_eq (M.filtration (1 - j))
  have h1 := Submodule.finrank_succ_add_zGradedDim
    (M.dual.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))
  have h2 := Submodule.finrank_succ_add_zGradedDim
    (M.filtration_exhaustiveSeparatedDecreasing.antitone (show -i ≤ -i + 1 by omega))
  have ha := hfr i; have hb := hfr (i + 1)
  rw [show 1 - i = -i + 1 by omega] at ha; rw [show 1 - (i + 1) = -i by omega] at hb; omega
/-- Tensor-product Minkowski sum of Hodge–Tate weights. -/
theorem hodgeWeights_tensorProduct (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    hodgeWeights (M₁.tensorProduct M₂) =
      (hodgeWeights M₁).bind fun a ↦ (hodgeWeights M₂).map fun b ↦ a + b := by
  classical
  obtain ⟨b₁, w₁, hb₁⟩ := M₁.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  obtain ⟨b₂, w₂, hb₂⟩ := M₂.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  let dBC := TensorProduct.AlgebraTensorModule.distribBaseChange K₀ K D₁ D₂
  have hb₁₂ : Submodule.IsAdaptedZBasis (M₁.tensorProduct M₂).filtration
      ((b₁.tensorProduct b₂).map dBC.symm) (fun x ↦ w₁ x.1 + w₂ x.2) := fun i ↦ by
    rw [FilteredPhiNModule.tensorProduct_filtration, Submodule.pullbackZFiltration_apply,
      (hb₁.cauchyTensor hb₂) i, show Submodule.comap dBC.toLinearMap (Submodule.span K
        ((b₁.tensorProduct b₂) '' {s | i ≤ w₁ s.1 + w₂ s.2})) = Submodule.map dBC.symm.toLinearMap
        (Submodule.span K ((b₁.tensorProduct b₂) '' {s | i ≤ w₁ s.1 + w₂ s.2})) from by
          ext z; simp [Submodule.mem_map_equiv], Submodule.map_span, ← Set.image_comp]; rfl
  rw [hodgeWeights_eq_map_of_isAdaptedZBasis hb₁₂, hodgeWeights_eq_map_of_isAdaptedZBasis hb₁,
    hodgeWeights_eq_map_of_isAdaptedZBasis hb₂, Multiset.ext]
  intro m; rw [Multiset.count_map, Multiset.count_bind]
  simp only [Multiset.map_map, Function.comp_def, Multiset.count_map]
  let n₁ := Module.finrank K (K ⊗[K₀] D₁); let n₂ := Module.finrank K (K ⊗[K₀] D₂)
  change (Finset.univ.filter fun x : Fin n₁ × Fin n₂ ↦ m = w₁ x.1 + w₂ x.2).card =
    ∑ i ∈ Finset.univ, (Finset.univ.filter fun j : Fin n₂ ↦ m = w₁ i + w₂ j).card
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) (fun ⟨i, j⟩ h ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (Finset.mem_filter.mp h).2⟩⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    (fun ⟨i, j⟩ h ↦ ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩)
/-- Hodge–Tate weight multiset of `FilteredPhiNModule.rankOne p K₀ σ K c r` is `{r}`. -/
theorem hodgeWeights_rankOne (c : K₀ˣ) (r : ℤ) :
    hodgeWeights (FilteredPhiNModule.rankOne p K₀ σ K c r) = {r} := by
  let b : Module.Basis Unit K (K ⊗[K₀] K₀) := (Module.Basis.singleton Unit K₀).baseChange K
  have hb : Submodule.IsAdaptedZBasis (FilteredPhiNModule.rankOne p K₀ σ K c r).filtration
      b (fun _ ↦ r) := fun i ↦ by
    change Submodule.stepZFiltration K (K ⊗[K₀] K₀) r i = _
    rw [Submodule.stepZFiltration_apply]; split_ifs with h
    · rw [← b.span_eq]; congr 1; ext x; simp [h]
    · simp [h]
  rw [hodgeWeights_eq_map_of_isAdaptedZBasis hb]; rfl
end DirectSumTensorAndHodgeWeights
/-! ### 3. The Lattice of Weakly Admissible Subobjects and Duality -/
section SubobjectLattice
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
/-- A **weakly admissible subobject** of a filtered $(\varphi, N)$-module $M$ relative to $v$. -/
@[ext]
structure WeaklyAdmissibleSub (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) where
  /-- Underlying $K_0$-subspace $D' \le D$. -/
  toSubmodule : Submodule K₀ D
  /-- $(\varphi, N)$-stability of $D'$. -/
  isPhiNStable : M.IsPhiNStable toSubmodule
  /-- Weak admissibility of the induced subobject `M.subobject toSubmodule isPhiNStable`. -/
  isWeaklyAdmissible : (M.subobject toSubmodule isPhiNStable).IsWeaklyAdmissible v
instance instSetLikeWeaklyAdmissibleSub (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) : SetLike (WeaklyAdmissibleSub M v) D where
  coe S := S.toSubmodule
  coe_injective _ _ h := WeaklyAdmissibleSub.ext (SetLike.coe_injective h)
instance instPartialOrderWeaklyAdmissibleSub (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) : PartialOrder (WeaklyAdmissibleSub M v) :=
  PartialOrder.ofSetLike (WeaklyAdmissibleSub M v)
/-- The zero weakly admissible subobject $\bot \le D$. -/
@[expose] def WeaklyAdmissibleSub.bot (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) : WeaklyAdmissibleSub M v where
  toSubmodule := ⊥
  isPhiNStable := M.isPhiNStable_bot
  isWeaklyAdmissible := by
    rw [FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero]
    refine ⟨fun E hE ↦ ?_, M.ffDeg_subobject_bot v⟩
    rw [((M.subobject ⊥ M.isPhiNStable_bot).subobject E hE).ffDeg_of_finrank_eq_zero v
      Module.finrank_zero_of_subsingleton, M.ffDeg_subobject_bot v]
/-- The full weakly admissible subobject $\top \le D$ of a weakly admissible module $M$. -/
@[expose] def WeaklyAdmissibleSub.top {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) : WeaklyAdmissibleSub M v where
  toSubmodule := ⊤
  isPhiNStable := M.isPhiNStable_top
  isWeaklyAdmissible := (isWeaklyAdmissible_subobject_iff_ffDeg_eq_zero hv hWA
    M.isPhiNStable_top).mpr (by
      rw [M.ffDeg_subobject_top hv, FilteredPhiNModule.ffDeg_def, hWA.1, sub_self])
/-- **Intersection and Sum Closure**: inside a weakly admissible module $M$, both $D_1 \cap D_2$
and $D_1 + D_2$ of two weakly admissible subobjects are weakly admissible. -/
theorem inf_and_sup_isWeaklyAdmissible {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) (S₁ S₂ : WeaklyAdmissibleSub M v) :
    (M.subobject (S₁.toSubmodule ⊓ S₂.toSubmodule)
        (isPhiNStable_inf S₁.isPhiNStable S₂.isPhiNStable)).IsWeaklyAdmissible v ∧
      (M.subobject (S₁.toSubmodule ⊔ S₂.toSubmodule)
        (isPhiNStable_sup S₁.isPhiNStable S₂.isPhiNStable)).IsWeaklyAdmissible v := by
  let Q₂ := M.quotient S₂.toSubmodule S₂.isPhiNStable
  have hQ₂ := (isWeaklyAdmissible_quotient_iff_subobject hv hWA S₂.isPhiNStable).mpr
    S₂.isWeaklyAdmissible
  let f : S₁.toSubmodule →ₗ[K₀] (D ⧸ S₂.toSubmodule) :=
    S₂.toSubmodule.mkQ.comp S₁.toSubmodule.subtype
  have hf : (M.subobject S₁.toSubmodule S₁.isPhiNStable).IsMorphism Q₂ f :=
    (isStrictMorphism_mkQ M S₂.toSubmodule S₂.isPhiNStable).1.comp
      (isStrictMorphism_subtype M S₁.toSubmodule S₁.isPhiNStable).1
  obtain ⟨_, hker_wa, _, _⟩ :=
    isStrictMorphism_of_isWeaklyAdmissible hv hf S₁.isWeaklyAdmissible hQ₂
  have hker_eq : (LinearMap.ker f).map S₁.toSubmodule.subtype =
      S₁.toSubmodule ⊓ S₂.toSubmodule := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf]
    exact ⟨fun ⟨⟨_, hy₁⟩, hy₂, hxy⟩ ↦ hxy ▸ ⟨hy₁, hy₂⟩,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨⟨x, hx₁⟩, hx₂, rfl⟩⟩
  have hinf_wa : (M.subobject (S₁.toSubmodule ⊓ S₂.toSubmodule)
      (isPhiNStable_inf S₁.isPhiNStable S₂.isPhiNStable)).IsWeaklyAdmissible v :=
    (subobject_isWeaklyAdmissible_congr hker_eq _
      (isPhiNStable_inf S₁.isPhiNStable S₂.isPhiNStable)).mp
      (((subobject_map_subtype_isIso M S₁.isPhiNStable (LinearMap.ker f)
        (isPhiNStable_ker hf)).isWeaklyAdmissible_iff hv).mp hker_wa)
  let P := prodModule (M.subobject S₁.toSubmodule S₁.isPhiNStable)
    (M.subobject S₂.toSubmodule S₂.isPhiNStable)
  have hP_wa : P.IsWeaklyAdmissible v := (isWeaklyAdmissible_prodModule_iff hv _ _).mpr
    ⟨S₁.isWeaklyAdmissible, S₂.isWeaklyAdmissible⟩
  let α : (S₁.toSubmodule × S₂.toSubmodule) →ₗ[K₀] D :=
    S₁.toSubmodule.subtype.coprod S₂.toSubmodule.subtype
  have hα : P.IsMorphism M α := by
    refine ⟨fun x ↦ (map_add M.frobenius x.1.1 x.2.1).symm,
      fun x ↦ (map_add M.monodromy x.1.1 x.2.1).symm, fun i ↦ ?_⟩
    rw [Submodule.map_le_iff_le_comap]; intro z hz
    have hsplit : ∀ w : K ⊗[K₀] (S₁.toSubmodule × S₂.toSubmodule),
        α.baseChange K w =
          S₁.toSubmodule.subtype.baseChange K (tensorProdEquiv K₀ K _ _ w).1 +
          S₂.toSubmodule.subtype.baseChange K (tensorProdEquiv K₀ K _ _ w).2 := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c x => exact TensorProduct.tmul_add c x.1.1 x.2.1
      | add _ _ hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]; abel
    rw [Submodule.mem_comap, hsplit z]; exact (M.filtration i).add_mem hz.1 hz.2
  have hα_rng : LinearMap.range α = S₁.toSubmodule ⊔ S₂.toSubmodule := by
    ext x; simp only [LinearMap.mem_range, α, LinearMap.coprod_apply, Submodule.coe_subtype,
      Submodule.mem_sup]
    exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a.1, a.2, b.1, b.2, h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩⟩
  have hsup_wa : (M.subobject (S₁.toSubmodule ⊔ S₂.toSubmodule)
      (isPhiNStable_sup S₁.isPhiNStable S₂.isPhiNStable)).IsWeaklyAdmissible v :=
    (subobject_isWeaklyAdmissible_congr hα_rng _
      (isPhiNStable_sup S₁.isPhiNStable S₂.isPhiNStable)).mp
      (isStrictMorphism_of_isWeaklyAdmissible hv hα hP_wa hWA).2.2.1
  exact ⟨hinf_wa, hsup_wa⟩
/-- Intersection of two weakly admissible subobjects inside a weakly admissible module $M$. -/
@[expose] def WeaklyAdmissibleSub.inf {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) (S₁ S₂ : WeaklyAdmissibleSub M v) : WeaklyAdmissibleSub M v :=
  ⟨S₁.toSubmodule ⊓ S₂.toSubmodule, isPhiNStable_inf S₁.isPhiNStable S₂.isPhiNStable,
    (inf_and_sup_isWeaklyAdmissible hv hWA S₁ S₂).1⟩
/-- Sum of two weakly admissible subobjects inside a weakly admissible module $M$. -/
@[expose] def WeaklyAdmissibleSub.sup {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) (S₁ S₂ : WeaklyAdmissibleSub M v) : WeaklyAdmissibleSub M v :=
  ⟨S₁.toSubmodule ⊔ S₂.toSubmodule, isPhiNStable_sup S₁.isPhiNStable S₂.isPhiNStable,
    (inf_and_sup_isWeaklyAdmissible hv hWA S₁ S₂).2⟩
/-- `WeaklyAdmissibleSub.inf` is the greatest lower bound in `WeaklyAdmissibleSub M v`. -/
theorem WeaklyAdmissibleSub.isGLB_inf {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) (S₁ S₂ : WeaklyAdmissibleSub M v) :
    IsGLB {S₁, S₂} (WeaklyAdmissibleSub.inf hv hWA S₁ S₂) :=
  ⟨fun _ h ↦ by
    rcases h with h | h
    · rw [h]; exact inf_le_left (a := S₁.toSubmodule) (b := S₂.toSubmodule)
    · rw [h]; exact inf_le_right (a := S₁.toSubmodule) (b := S₂.toSubmodule),
   fun _ hT ↦ le_inf (α := Submodule K₀ D) (hT (Set.mem_insert S₁ {S₂}))
     (hT (Set.mem_insert_of_mem S₁ rfl))⟩
/-- `WeaklyAdmissibleSub.sup` is the least upper bound in `WeaklyAdmissibleSub M v`. -/
theorem WeaklyAdmissibleSub.isLUB_sup {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) (S₁ S₂ : WeaklyAdmissibleSub M v) :
    IsLUB {S₁, S₂} (WeaklyAdmissibleSub.sup hv hWA S₁ S₂) :=
  ⟨fun _ h ↦ by
    rcases h with h | h
    · rw [h]; exact le_sup_left (a := S₁.toSubmodule) (b := S₂.toSubmodule)
    · rw [h]; exact le_sup_right (a := S₁.toSubmodule) (b := S₂.toSubmodule),
   fun _ hT ↦ sup_le (α := Submodule K₀ D) (hT (Set.mem_insert S₁ {S₂}))
     (hT (Set.mem_insert_of_mem S₁ rfl))⟩
private lemma dual_quotient_isIso_subobject_annihilator (M : FilteredPhiNModule p K₀ σ K D)
    (U : Submodule K₀ D) (hU : M.IsPhiNStable U) :
    (M.quotient U hU).dual.IsIso (M.dual.subobject U.dualAnnihilator hU.dualAnnihilator)
      (Submodule.dualQuotEquivDualAnnihilator U) := by
  let Q := M.quotient U hU; let qD := Submodule.dualQuotEquivDualAnnihilator U
  have hcomm : (TensorProduct.isBaseChange K₀ D K).toDualBaseChange.toLinearMap ∘ₗ
      U.dualAnnihilator.subtype.baseChange K ∘ₗ
      (qD.baseChange K₀ K (Module.Dual K₀ (D ⧸ U)) U.dualAnnihilator).toLinearMap =
      (U.mkQ.baseChange K).dualMap ∘ₗ
        (TensorProduct.isBaseChange K₀ (D ⧸ U) K).toDualBaseChange.toLinearMap := by
    apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
    | tmul c f =>
      apply LinearMap.ext; intro w; induction w using TensorProduct.inductionOn with
      | tmul a d =>
        rw [show a ⊗ₜ[K₀] d = a • ((1 : K) ⊗ₜ[K₀] d) from by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]; congr 1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
          Submodule.coe_subtype, LinearMap.dualMap_apply, LinearMap.baseChange_tmul]
        rw [show (1 : K) ⊗ₜ[K₀] d = TensorProduct.mk K₀ K D 1 d from rfl,
          show (1 : K) ⊗ₜ[K₀] U.mkQ d = TensorProduct.mk K₀ K (D ⧸ U) 1 (U.mkQ d) from rfl,
          IsBaseChange.toDualBaseChange_tmul, IsBaseChange.toDualBaseChange_tmul]; rfl
      | add _ _ hu hv => simp only [map_add, hu, hv]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  refine ⟨fun f ↦ Subtype.ext (LinearMap.ext fun u ↦ ?_),
    fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl), fun i ↦ ?_⟩
  · have hsymm : Q.frobenius.symm (U.mkQ u) = U.mkQ (M.frobenius.symm u) :=
      Q.frobenius.symm_apply_eq.mpr (by
        dsimp only [Q]; rw [U.mkQ_apply, U.mkQ_apply, FilteredPhiNModule.quotient_frobenius_mk,
          M.frobenius.apply_symm_apply])
    change (Q.dual.frobenius f) (U.mkQ u) = σ (f (U.mkQ (M.frobenius.symm u)))
    rw [FilteredPhiNModule.dual_frobenius, FilteredPhiNModule.dualFrobenius_apply, hsymm]
  · have hpull : ((M.dual.subobject U.dualAnnihilator hU.dualAnnihilator).filtration i).comap
        (qD.toLinearMap.baseChange K) = Q.dual.filtration i := by
      ext z; have hz := LinearMap.congr_fun hcomm z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
      simp only [Submodule.mem_comap, FilteredPhiNModule.subobject_filtration,
        FilteredPhiNModule.dual_filtration, Submodule.pullbackZFiltration_apply,
        LinearEquiv.coe_toLinearMap, Submodule.orthZFiltration_apply, Submodule.mem_dualAnnihilator]
      rw [show qD.toLinearMap.baseChange K z = (qD.baseChange K₀ K _ _) z from rfl, hz]
      dsimp only [Q]
      rw [FilteredPhiNModule.quotient_filtration, Submodule.pushforwardZFiltration_apply]
      exact ⟨fun h _ ⟨w, hw, heq⟩ ↦ heq ▸ by simpa [LinearMap.dualMap_apply] using h w hw,
        fun h w hw ↦ by simpa [LinearMap.dualMap_apply] using h _ ⟨w, hw, rfl⟩⟩
    have hrg : LinearMap.range (qD.toLinearMap.baseChange K) = ⊤ :=
      LinearMap.range_eq_top.mpr fun y ↦
        ⟨(qD.baseChange K₀ K _ _).symm y, (qD.baseChange K₀ K _ _).apply_symm_apply y⟩
    rw [← hpull, Submodule.map_comap_eq, hrg, top_inf_eq]
/-- **Order-Reversing Duality Bijection**: $D' \mapsto (D')^\perp$ yields an order isomorphism
between weakly admissible subobjects of $M$ and the order dual of those of $M^*$. -/
@[expose] def dualAnnihilatorOrderIso {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v) :
    WeaklyAdmissibleSub M v ≃o (WeaklyAdmissibleSub M.dual v)ᵒᵈ where
  toFun S := OrderDual.toDual
    ⟨S.toSubmodule.dualAnnihilator, S.isPhiNStable.dualAnnihilator, by
      have hiso := dual_quotient_isIso_subobject_annihilator M S.toSubmodule S.isPhiNStable
      rw [← hiso.isWeaklyAdmissible_iff hv, FilteredPhiNModule.isWeaklyAdmissible_dual_iff _ hv]
      exact (isWeaklyAdmissible_quotient_iff_subobject hv hWA S.isPhiNStable).mpr
        S.isWeaklyAdmissible⟩
  invFun T :=
    let W := OrderDual.ofDual T
    ⟨W.toSubmodule.dualCoannihilator, W.isPhiNStable.dualCoannihilator, by
      have hiso := dual_quotient_isIso_subobject_annihilator M W.toSubmodule.dualCoannihilator
        W.isPhiNStable.dualCoannihilator
      have hWwa : (M.dual.subobject W.toSubmodule.dualCoannihilator.dualAnnihilator
          W.isPhiNStable.dualCoannihilator.dualAnnihilator).IsWeaklyAdmissible v :=
        (subobject_isWeaklyAdmissible_congr
          (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.toSubmodule)).symm
          W.isPhiNStable W.isPhiNStable.dualCoannihilator.dualAnnihilator).mp W.isWeaklyAdmissible
      have hQwa := ((M.quotient _ _).isWeaklyAdmissible_dual_iff hv).mp
        ((hiso.isWeaklyAdmissible_iff hv).mpr hWwa)
      exact (isWeaklyAdmissible_quotient_iff_subobject hv hWA _).mp hQwa⟩
  left_inv _ := WeaklyAdmissibleSub.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv _ := OrderDual.toDual.injective
    (WeaklyAdmissibleSub.ext Subspace.dualCoannihilator_dualAnnihilator_eq)
  map_rel_iff' {S₁ S₂} := by
    change S₂.toSubmodule.dualAnnihilator ≤ S₁.toSubmodule.dualAnnihilator ↔
      S₁.toSubmodule ≤ S₂.toSubmodule
    exact ⟨fun h ↦ by
      have h2 := Submodule.dualCoannihilator_anti h
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq,
        Subspace.dualAnnihilator_dualCoannihilator_eq] at h2,
      fun h ↦ Submodule.dualAnnihilator_anti h⟩
end SubobjectLattice
/-! ### 4. Bridges to `AdmissiblePolygonRule`, Weight Bounds, and Strongly Divisible Lattices -/
section WeightBounds
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]
  {D : Type*} [AddCommGroup D] [Module K₀ D]
/-- Weight bounds $[a, b]$ on a filtered $(\varphi, N)$-module. -/
@[expose] def InWeightRange (M : FilteredPhiNModule p K₀ σ K D) (a b : ℤ) : Prop :=
  a ≤ b ∧ M.filtration a = ⊤ ∧ M.filtration (b + 1) = ⊥
/-- Fontaine–Laffaille weight range $[0, p - 2]$ on a filtered $(\varphi, N)$-module. -/
@[expose] def InFontaineLaffailleRange (M : FilteredPhiNModule p K₀ σ K D) : Prop :=
  2 ≤ p ∧ InWeightRange M 0 ((p : ℤ) - 2)
variable [FiniteDimensional K₀ D]
/-- Conversion of the Hodge filtration of `M` into a `FontaineLaffaille.DecreasingFiltration`. -/
@[expose] def toFLDecreasingFiltration (M : FilteredPhiNModule p K₀ σ K D) :
    GaloisDeformation.FontaineLaffaille.DecreasingFiltration K (K ⊗[K₀] D) where
  fil := M.filtration
  antitone := M.filtration_exhaustiveSeparatedDecreasing.antitone
  exhaustive := let ⟨N, _, htop, _⟩ :=
    M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization; ⟨-N, htop (-N) le_rfl⟩
  separated := let ⟨N, _, _, hbot⟩ :=
    M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization; ⟨N + 1, hbot (N + 1) le_rfl⟩
/-- Exact agreement of weight bounds with `DecreasingFiltration.HasWeightBounds`. -/
theorem inWeightRange_iff_fl_hasWeightBounds (M : FilteredPhiNModule p K₀ σ K D) (a b : ℤ) :
    InWeightRange M a b ↔ (toFLDecreasingFiltration M).HasWeightBounds a b := Iff.rfl
/-- Exact agreement of Fontaine–Laffaille range $[0, p - 2]$ with `DecreasingFiltration`. -/
theorem inFontaineLaffailleRange_iff_fl (M : FilteredPhiNModule p K₀ σ K D) :
    InFontaineLaffailleRange M ↔ (toFLDecreasingFiltration M).InFontaineLaffailleRange p := by
  have hsub : ((p : ℤ) - 2) + 1 = (p : ℤ) - 1 := by omega
  exact ⟨fun ⟨hp, _, h0, h1⟩ ↦ ⟨hp, h0, by simpa [toFLDecreasingFiltration, hsub] using h1⟩,
    fun ⟨hp, h0, h1⟩ ↦ ⟨hp, by omega, h0, by simpa [toFLDecreasingFiltration, hsub] using h1⟩⟩
/-- Exact agreement of Hodge multiplicities with `DecreasingFiltration.hodgeMult`. -/
theorem count_hodgeWeights_eq_fl_hodgeMult (M : FilteredPhiNModule p K₀ σ K D) (i : ℤ) :
    (hodgeWeights M).count i = (toFLDecreasingFiltration M).hodgeMult i := count_hodgeWeights M i
/-- Every weight in `hodgeWeights M` lies in `[a, b]` when `InWeightRange M a b` holds. -/
theorem mem_hodgeWeights_bounds {M : FilteredPhiNModule p K₀ σ K D} {a b : ℤ}
    (hb : InWeightRange M a b) {i : ℤ} (hi : i ∈ hodgeWeights M) : a ≤ i ∧ i ≤ b := by
  have hpos := Multiset.count_pos.mpr hi
  rw [count_hodgeWeights, Submodule.zGradedDim_eq_sub
    (M.filtration_exhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))] at hpos
  have hanti := M.filtration_exhaustiveSeparatedDecreasing.antitone
  refine ⟨by
    by_contra hlt
    have h1 : M.filtration i = ⊤ := top_unique (hb.2.1 ▸ hanti (show i ≤ a by omega))
    have h2 : M.filtration (i + 1) = ⊤ := top_unique (hb.2.1 ▸ hanti (show i + 1 ≤ a by omega))
    rw [h1, h2, tsub_self] at hpos; omega, by
    by_contra hgt
    have h1 : M.filtration i = ⊥ := bot_unique (hb.2.2 ▸ hanti (show b + 1 ≤ i by omega))
    have h2 : M.filtration (i + 1) = ⊥ := bot_unique (hb.2.2 ▸ hanti (show b + 1 ≤ i + 1 by omega))
    rw [h1, h2, tsub_self] at hpos; omega⟩
/-- Weight range $[a, b]$ passes to every $(\varphi, N)$-stable subobject and quotient. -/
theorem inWeightRange_subobject_and_quotient {M : FilteredPhiNModule p K₀ σ K D} {a b : ℤ}
    (hb : InWeightRange M a b) (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    InWeightRange (M.subobject D' hD') a b ∧ InWeightRange (M.quotient D' hD') a b :=
  ⟨⟨hb.1, by rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      hb.2.1, Submodule.comap_top],
    by rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply, hb.2.2,
      Submodule.comap_bot, LinearMap.ker_eq_bot]; exact injective_baseChange D'.injective_subtype⟩,
   ⟨hb.1, by rw [FilteredPhiNModule.quotient_filtration, Submodule.pushforwardZFiltration_apply,
      hb.2.1, Submodule.map_top, range_baseChange_eq_top D'.mkQ_surjective],
    by rw [FilteredPhiNModule.quotient_filtration, Submodule.pushforwardZFiltration_apply, hb.2.2,
      Submodule.map_bot]⟩⟩
end WeightBounds
section BridgesAndLaffaille
/-- Canonical crystalline `FilteredPhiNModule` from `AdmissiblePolygonRule.FilteredPhiModule`. -/
@[expose] def ofPolygonRule (p : ℕ) {K : Type*} [Field K] {d : ℕ}
    (M : _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.FilteredPhiModule K d)
    (hwf : _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.IsWellFormedFilteredPhi M) :
    FilteredPhiNModule p K (RingEquiv.refl K) K (Fin d → K) where
  frobenius :=
    { toFun := Matrix.toLin' M.frobMat, invFun := Matrix.toLin' M.frobMat⁻¹
      map_add' := (Matrix.toLin' M.frobMat).map_add
      map_smul' := (Matrix.toLin' M.frobMat).map_smul
      left_inv _ := by simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hwf.2), Matrix.one_mulVec]
      right_inv _ := by simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hwf.2), Matrix.one_mulVec] }
  monodromy := 0
  filtration := Submodule.pullbackZFiltration (TensorProduct.lid K (Fin d → K)).toLinearMap M.fil
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by change (0 : Fin d → K) = (p : K) • (Matrix.toLin' M.frobMat 0); simp
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.IsExhaustiveSeparatedDecreasing.pullback_linearEquiv (TensorProduct.lid K (Fin d → K))
      ⟨fun _ _ hij ↦ hwf.1.1 hij,
       eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem M.lowWt (by rw [hwf.1.2.2.1]; trivial),
       eq_bot_iff.mpr fun _ hx ↦ hwf.1.2.2.2 ▸ (Submodule.mem_iInf _).mp hx M.highWt⟩
/-- Exact Hodge-endpoint agreement between `ofPolygonRule` and
`AdmissiblePolygonRule.modHodgeEndpoint`. -/
theorem hodgeEndpoint_ofPolygonRule (p : ℕ) {K : Type*} [Field K] {d : ℕ}
    (M : _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.FilteredPhiModule K d)
    (hwf : _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.IsWellFormedFilteredPhi M) :
    (ofPolygonRule p M hwf).hodgeEndpoint =
      _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.modHodgeEndpoint M := by
  rw [FilteredPhiNModule.hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (Submodule.pullbackZFiltration
    (TensorProduct.lid K (Fin d → K)).toLinearMap M.fil) = _
  rw [Submodule.hodgeEndpoint_pullback_linearEquiv, Submodule.hodgeEndpoint_def,
    _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.modHodgeEndpoint,
    _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.hodgeEndpoint]
  have hsupp : Function.support (fun i : ℤ ↦ i * (Submodule.zGradedDim M.fil i : ℤ)) ⊆
      (Finset.Ico M.lowWt M.highWt : Set ℤ) := by
    intro i hi; simp only [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_Ico]; by_contra hnot
    rw [Submodule.zGradedDim_eq_sub (hwf.1.1 (show i ≤ i + 1 by omega))] at hi
    rcases not_and_or.mp hnot with h1 | h2 <;> push Not at *
    · have ha : M.fil i = ⊤ := top_unique (hwf.1.2.2.1 ▸ hwf.1.1 (by omega))
      have hb : M.fil (i + 1) = ⊤ := top_unique (hwf.1.2.2.1 ▸ hwf.1.1 (by omega))
      rw [ha, hb, tsub_self] at hi; simp at hi
    · have ha : M.fil i = ⊥ := bot_unique (hwf.1.2.2.2 ▸ hwf.1.1 (by omega))
      have hb : M.fil (i + 1) = ⊥ := bot_unique (hwf.1.2.2.2 ▸ hwf.1.1 (by omega))
      rw [ha, hb, tsub_self] at hi; simp at hi
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Submodule.zGradedDim_eq_sub (hwf.1.1 (show i ≤ i + 1 by omega)),
      _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.gradedStepDim_of_isDec hwf.1.1 i,
      _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.aprSubGuard_eq]
/-- Well-formedness of the rational filtered $\varphi$-module attached to a
`StronglyDivisibleLattice`. -/
theorem stronglyDivisible_wf {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (L : GaloisDeformation.FontaineLaffaille.StronglyDivisibleLattice p d) :
    _root_.NumberTheory.EulerSystems.AdmissiblePolygonRule.IsWellFormedFilteredPhi
      ⟨L.frobMatrix.map (algebraMap ℤ_[p] ℚ_[p]),
        (GaloisDeformation.FontaineLaffaille.coordWeightFiltration ℚ_[p]
          (fun j ↦ (L.weights j : ℤ))).fil,
        0, ((Finset.univ.image L.weights).max.getD 0 : ℤ) + 1⟩ := by
  have hle_max : ∀ j : Fin d, (L.weights j : ℤ) ≤
      ((Finset.univ.image L.weights).max.getD 0 : ℤ) := fun j ↦ by
    obtain ⟨m, hm⟩ := Finset.max_of_mem (Finset.mem_image_of_mem L.weights (Finset.mem_univ j))
    rw [hm]; exact Int.ofNat_le.mpr
      (Finset.le_max_of_eq (Finset.mem_image_of_mem L.weights (Finset.mem_univ j)) hm)
  have hdet : (L.frobMatrix.map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0 := by
    rw [show (L.frobMatrix.map (algebraMap ℤ_[p] ℚ_[p])).det =
      algebraMap ℤ_[p] ℚ_[p] L.frobMatrix.det from
        (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) L.frobMatrix).symm]
    change algebraMap ℤ_[p] ℚ_[p]
      (GaloisDeformation.FontaineLaffaille.frobMatrixOf p L.weights L.unitMatrix).det ≠ 0
    rw [GaloisDeformation.FontaineLaffaille.det_frobMatrixOf, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (fun h0 ↦ L.isUnit_det.ne_zero (Subtype.ext h0))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  refine ⟨⟨fun _ _ hij ↦ (GaloisDeformation.FontaineLaffaille.coordWeightFiltration ℚ_[p]
      (fun j ↦ (L.weights j : ℤ))).antitone hij, by positivity,
    eq_top_iff.mpr fun _ _ j hj ↦ absurd hj (not_lt.mpr (Nat.cast_nonneg _)),
    eq_bot_iff.mpr fun _ hv ↦ funext fun j ↦ hv j (Int.lt_add_one_iff.mpr (hle_max j))⟩, hdet⟩
/-- Rational crystalline filtered $\varphi$-module $L \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$
attached to a `FontaineLaffaille.StronglyDivisibleLattice p d`. -/
@[expose] def ofStronglyDivisibleLattice {p : ℕ} [Fact p.Prime] {d : ℕ}
    (L : GaloisDeformation.FontaineLaffaille.StronglyDivisibleLattice p d) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin d → ℚ_[p]) :=
  ofPolygonRule p _ (stronglyDivisible_wf L)
private lemma intVal_padic_coe {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    (Padic.addValuation (p := p)).intVal (a : ℚ_[p]) = (a.valuation : ℤ) := by
  have haq : (a : ℚ_[p]) ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
  have hnorm : (p : ℝ) ^ (-(a : ℚ_[p]).valuation) = (p : ℝ) ^ (-(a.valuation : ℤ)) := by
    rw [← Padic.norm_eq_zpow_neg_valuation haq, ← PadicInt.norm_eq_zpow_neg_valuation ha]; rfl
  have hval := neg_injective ((zpow_right_strictMono₀ (show (1 : ℝ) < p from by
    exact_mod_cast hp.out.one_lt)).injective hnorm)
  change ((Padic.addValuation (a : ℚ_[p])).untopD 0) = _
  rw [Padic.addValuation.apply haq, hval]; rfl
private lemma det_mul_eq_sum_submatrix {k d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin k) (Fin d) R) (Y : Matrix (Fin d) (Fin k) R) :
    (X * Y).det = ∑ J : Fin k → Fin d, (∏ a : Fin k, X a (J a)) * (Y.submatrix J id).det := by
  have hrow : ∀ M : Matrix (Fin k) (Fin k) R,
      M.det = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) * ∏ a : Fin k, M a (σ a) :=
    fun M ↦ by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Matrix.transpose_apply]
  rw [hrow]; simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hrow, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq]; rw [mul_left_comm]
  exact congrArg _ (Finset.prod_mul_distrib (f := fun a ↦ X a (J a)) (g := fun a ↦ Y (J a) (σ a)))
private lemma padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private lemma prod_norm_le_one {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (u : ι → ℤ_[p]) : (∏ a ∈ s, ‖(u a : ℚ_[p])‖) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (PadicInt.norm_le_one (u a)) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      zero_le_one).trans (by rw [one_mul])
/-- **Laffaille's Weak Admissibility Theorem** (Fontaine–Laffaille 1982, §3): every strongly
divisible $\mathbb{Z}_p$-lattice `L : StronglyDivisibleLattice p d` induces a **weakly admissible**
crystalline filtered $\varphi$-module over $\mathbb{Q}_p$. -/
theorem isWeaklyAdmissible_ofStronglyDivisibleLattice {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (L : GaloisDeformation.FontaineLaffaille.StronglyDivisibleLattice p d) :
    (ofStronglyDivisibleLattice L).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  classical
  let M := ofStronglyDivisibleLattice L
  have hv : (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
    fun _ ↦ rfl
  let Fq : Matrix (Fin d) (Fin d) ℚ_[p] := L.frobMatrix.map (algebraMap ℤ_[p] ℚ_[p])
  have hM_H : M.hodgeEndpoint = ∑ j : Fin d, (L.weights j : ℤ) := by
    let bstd : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin d → ℚ_[p])) :=
      (Pi.basisFun ℚ_[p] (Fin d)).map (TensorProduct.lid ℚ_[p] (Fin d → ℚ_[p])).symm
    have hbad : Submodule.IsAdaptedZBasis M.filtration bstd (fun j ↦ (L.weights j : ℤ)) := by
      rw [Submodule.isAdaptedZBasis_iff_repr]; intro i z
      exact ⟨fun h s hs ↦ by simpa [bstd] using h s hs, fun h s hs ↦ by simpa [bstd] using h s hs⟩
    rw [FilteredPhiNModule.hodgeEndpoint_def, hbad.hodgeEndpoint_eq_sum]
  have hM_N : M.newtonEndpoint (Padic.addValuation (p := p)) = ∑ j : Fin d, (L.weights j : ℤ) := by
    let b := Pi.basisFun ℚ_[p] (Fin d)
    rw [FilteredPhiNModule.newtonEndpoint_def, M.frobenius.newtonEndpoint_eq_basis hv b,
      Module.Basis.newtonEndpoint_def,
      show b.semilinearToMatrix M.frobenius.toLinearMap = Fq from by
        ext i j; rw [Module.Basis.semilinearToMatrix_apply]
        simp only [b, M, Fq, ofStronglyDivisibleLattice, ofPolygonRule, Pi.basisFun_apply,
          Pi.basisFun_repr]
        change (Matrix.toLin' (L.frobMatrix.map (algebraMap ℤ_[p] ℚ_[p])) (Pi.single j 1)) i = _
        rw [Matrix.toLin'_apply, Matrix.mulVec_single]; simp,
      show Fq.det = ((L.frobMatrix.det : ℤ_[p]) : ℚ_[p]) from
        (RingHom.map_det (algebraMap ℤ_[p] ℚ_[p]) L.frobMatrix).symm,
      intVal_padic_coe (by
        change (GaloisDeformation.FontaineLaffaille.frobMatrixOf p L.weights L.unitMatrix).det ≠ 0
        rw [GaloisDeformation.FontaineLaffaille.det_frobMatrixOf]
        exact mul_ne_zero L.isUnit_det.ne_zero
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))),
      L.valuation_det_eq_hodgeNumber,
      GaloisDeformation.FontaineLaffaille.hodgePolygon_self, Nat.cast_sum]
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  refine ⟨by rw [hM_N, hM_H], fun D' hD' ↦ ?_⟩
  obtain ⟨bK, r, hbK⟩ :=
    (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  let k := Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] D')
  let b : Module.Basis (Fin k) ℚ_[p] D' := bK.map (TensorProduct.lid ℚ_[p] D')
  have hH_sub : (M.subobject D' hD').hodgeEndpoint = ∑ s : Fin k, r s := by
    rw [FilteredPhiNModule.hodgeEndpoint_def, hbK.hodgeEndpoint_eq_sum]
  have hfilt : ∀ (s : Fin k) (j : Fin d), (b s).1 j ≠ 0 → r s ≤ (L.weights j : ℤ) :=
    fun s j hne ↦ by
      by_contra hlt; push Not at hlt
      have hmem : bK s ∈ (M.subobject D' hD').filtration (r s) :=
        hbK (r s) ▸ Submodule.subset_span ⟨s, show r s ≤ r s from le_rfl, rfl⟩
      have hlin : ∀ z : ℚ_[p] ⊗[ℚ_[p]] D', TensorProduct.lid ℚ_[p] (Fin d → ℚ_[p])
          (D'.subtype.baseChange ℚ_[p] z) = (TensorProduct.lid ℚ_[p] D' z).1 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ => rfl
        | add _ _ hx hy => rw [map_add, map_add, map_add, Submodule.coe_add, hx, hy]
      have h0 : (TensorProduct.lid ℚ_[p] (Fin d → ℚ_[p])
          (D'.subtype.baseChange ℚ_[p] (bK s))) j = 0 := hmem j hlt
      exact hne ((hlin (bK s)) ▸ h0)
  let B : Matrix (Fin d) (Fin k) ℚ_[p] := fun j s ↦ (b s).1 j
  let C : Matrix (Fin k) (Fin k) ℚ_[p] :=
    b.semilinearToMatrix (M.subobject D' hD').frobenius.toLinearMap
  have hFB : Fq * B = B * C := by
    ext j s; change ((M.subobject D' hD').frobenius (b s)).1 j = _
    rw [show (M.subobject D' hD').frobenius (b s) = ∑ t : Fin k, C t s • b t from by
      rw [← b.sum_repr ((M.subobject D' hD').frobenius (b s))]; exact Finset.sum_congr rfl
        fun _ _ ↦ rfl, Matrix.mul_apply]; simp [B, mul_comm]
  let m : (Fin k → Fin d) → ℚ_[p] := fun J ↦ (B.submatrix J id).det
  have hex_nz : ∃ J : Fin k → Fin d, m J ≠ 0 := by
    let fB := D'.subtype.comp b.equivFun.symm.toLinearMap
    obtain ⟨gB, hgB⟩ := fB.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (D'.injective_subtype.comp b.equivFun.symm.injective))
    let LB : Matrix (Fin k) (Fin d) ℚ_[p] := LinearMap.toMatrix' gB
    have hLB : LB * B = 1 := by
      ext t s
      have hcol : ∀ x : Fin k → ℚ_[p], (LB * B).mulVec x = x := fun x ↦ by
        rw [← Matrix.mulVec_mulVec, show B.mulVec x = fB x from by
          funext j; simp only [Matrix.mulVec, dotProduct, B, fB, LinearMap.comp_apply,
            Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_symm_apply,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, mul_comm], show LB.mulVec (fB x) = gB (fB x) from by simp [LB]]
        exact LinearMap.congr_fun hgB x
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun (hcol (Pi.single s 1)) t
    by_contra hall; push Not at hall
    exact one_ne_zero (calc (1 : ℚ_[p]) = (LB * B).det := by rw [hLB, Matrix.det_one]
      _ = ∑ J : Fin k → Fin d, (∏ a : Fin k, LB a (J a)) * m J := det_mul_eq_sum_submatrix LB B
      _ = 0 := Finset.sum_eq_zero fun J _ ↦ by rw [hall J, mul_zero])
  obtain ⟨I₀, _, hI₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k → Fin d))
    (fun J ↦ ‖m J‖) (let ⟨J, _⟩ := hex_nz; ⟨J, Finset.mem_univ J⟩)
  have hmI₀_ne : m I₀ ≠ 0 := by
    obtain ⟨J, hJ⟩ := hex_nz; intro h0
    have := hI₀_max J (Finset.mem_univ J); rw [h0, norm_zero] at this
    exact (norm_pos_iff.mpr hJ).not_ge this
  have hwt_le : ∀ J : Fin k → Fin d, m J ≠ 0 →
      ∑ s : Fin k, r s ≤ ∑ a : Fin k, (L.weights (J a) : ℤ) := fun J hJ ↦ by
    have ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∏ s : Fin k, B (J (σ s)) s ≠ 0 := by
      by_contra hall; push Not at hall; refine hJ ?_; dsimp only [m]; rw [Matrix.det_apply]
      exact Finset.sum_eq_zero fun σ _ ↦ by simp [hall σ]
    rw [← Equiv.sum_comp σ (fun a ↦ (L.weights (J a) : ℤ))]
    exact Finset.sum_le_sum fun s _ ↦ hfilt s (J (σ s))
      (fun h0 ↦ hσ (Finset.prod_eq_zero (Finset.mem_univ s) h0))
  let Uq : Matrix (Fin d) (Fin d) ℚ_[p] := L.unitMatrix.map (algebraMap ℤ_[p] ℚ_[p])
  let Dp : Matrix (Fin d) (Fin d) ℚ_[p] := Matrix.diagonal fun j ↦ (p : ℚ_[p]) ^ L.weights j
  have hFq_fac : Fq = Uq * Dp := by
    ext i j; simp only [Fq, Uq, Dp, Matrix.map_apply, Matrix.mul_diagonal]
    change ((L.unitMatrix * Matrix.diagonal (fun j ↦ (p : ℤ_[p]) ^ L.weights j)) i j : ℚ_[p]) = _
    simp [Matrix.mul_diagonal]
  have hprod_eq : m I₀ * C.det = ∑ J : Fin k → Fin d, (∏ a : Fin k, Uq (I₀ a) (J a)) *
      ((p : ℚ_[p]) ^ (∑ a : Fin k, L.weights (J a)) * m J) := by
    have hdet := congrArg Matrix.det (show (B.submatrix I₀ id) * C = (Uq.submatrix I₀ id) *
        (Dp * B) from by
      rw [show (B.submatrix I₀ id) * C = (B * C).submatrix I₀ id from by
            ext; simp [Matrix.mul_apply],
        ← hFB, hFq_fac, Matrix.mul_assoc]; ext; simp [Matrix.mul_apply])
    rw [Matrix.det_mul, det_mul_eq_sum_submatrix] at hdet
    rw [hdet]; refine Finset.sum_congr rfl fun J _ ↦ congrArg _ ?_
    rw [show (Dp * B).submatrix J id =
        Matrix.diagonal (fun a ↦ (p : ℚ_[p]) ^ L.weights (J a)) * (B.submatrix J id) from by
      ext; simp [Dp, Matrix.diagonal_mul], Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hbound : ‖m I₀ * C.det‖ ≤ (p : ℝ) ^ (-(∑ s : Fin k, r s)) * ‖m I₀‖ := by
    rw [hprod_eq]; refine padic_norm_sum_le Finset.univ _ (by positivity) fun J _ ↦ ?_
    by_cases hJ : m J = 0
    · simp only [hJ, mul_zero, norm_zero]; positivity
    · rw [norm_mul, norm_mul, norm_prod]
      have hp_norm : ‖(p : ℚ_[p]) ^ (∑ a : Fin k, L.weights (J a))‖ ≤
          (p : ℝ) ^ (-(∑ s : Fin k, r s)) := by
        rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sum]
        exact zpow_le_zpow_right₀ hp1.le (neg_le_neg (hwt_le J hJ))
      exact (mul_le_mul (prod_norm_le_one Finset.univ fun a ↦ L.unitMatrix (I₀ a) (J a))
        (mul_le_mul hp_norm (hI₀_max J (Finset.mem_univ J)) (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans (by rw [one_mul])
  rw [norm_mul, mul_comm ‖m I₀‖] at hbound
  have hC_ne : C.det ≠ 0 := b.det_semilinearToMatrix_ne_zero (M.subobject D' hD').frobenius
  have hC_norm := le_of_mul_le_mul_right hbound (norm_pos_iff.mpr hmI₀_ne)
  rw [Padic.norm_eq_zpow_neg_valuation hC_ne] at hC_norm
  rw [hH_sub, FilteredPhiNModule.newtonEndpoint_def,
    (M.subobject D' hD').frobenius.newtonEndpoint_eq_basis hv b, Module.Basis.newtonEndpoint_def]
  change _ ≤ ((Padic.addValuation C.det).untopD 0); rw [Padic.addValuation.apply hC_ne]
  exact neg_le_neg_iff.mp ((zpow_le_zpow_iff_right₀ hp1).mp hC_norm)
end BridgesAndLaffaille
/-! ### 5. Complete Classification of Rank-One and Rank-Two Weakly Admissible Modules -/
section RankOneAndTwoClassification
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K]
  {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
/-- **Rank-Two Weak Admissibility Criterion**: a $2$-dimensional filtered $(\varphi, N)$-module $M$
is weakly admissible iff $t_N(M) = t_H(M)$ and every $1$-dimensional stable line $L \le D$
satisfies $t_H(L) \le t_N(L)$. -/
theorem isWeaklyAdmissible_iff_of_finrank_eq_two (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hdim : Module.finrank K₀ D = 2) :
    M.IsWeaklyAdmissible v ↔ M.newtonEndpoint v = M.hodgeEndpoint ∧
      ∀ (L : Submodule K₀ D) (hL : M.IsPhiNStable L), Module.finrank K₀ L = 1 →
        (M.subobject L hL).hodgeEndpoint ≤ (M.subobject L hL).newtonEndpoint v := by
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  refine ⟨fun ⟨heq, hsub⟩ ↦ ⟨heq, fun L hL _ ↦ hsub L hL⟩, fun ⟨heq, hline⟩ ↦ ⟨heq, fun U hU ↦ ?_⟩⟩
  have hle : Module.finrank K₀ U ≤ 2 := hdim ▸ Submodule.finrank_le U
  interval_cases hr : Module.finrank K₀ U
  · have hbot := Submodule.finrank_eq_zero.mp hr; subst hbot; have h0 := M.ffDeg_subobject_bot v
    rw [FilteredPhiNModule.ffDeg_def] at h0; omega
  · exact hline U hU hr
  · have htop := Submodule.eq_top_of_finrank_eq (hr.trans hdim.symm); subst htop
    have h0 := M.ffDeg_subobject_top hv
    rw [FilteredPhiNModule.ffDeg_def, FilteredPhiNModule.ffDeg_def] at h0; omega
/-- **Irreducible Rank-Two Criterion**: if a $2$-dimensional module $M$ has no $1$-dimensional
$(\varphi, N)$-stable line, then $M$ is weakly admissible iff $t_N(M) = t_H(M)$, and its only
weakly admissible subobjects are $\bot$ and $\top$. -/
theorem isWeaklyAdmissible_of_no_stable_line (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hdim : Module.finrank K₀ D = 2)
    (hirr : ∀ (L : Submodule K₀ D), M.IsPhiNStable L → Module.finrank K₀ L ≠ 1) :
    (M.IsWeaklyAdmissible v ↔ M.newtonEndpoint v = M.hodgeEndpoint) ∧
      (∀ S : WeaklyAdmissibleSub M v, S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤) := by
  refine ⟨by rw [isWeaklyAdmissible_iff_of_finrank_eq_two M hv hdim]; exact ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, fun L hL h1 ↦ absurd h1 (hirr L hL)⟩⟩, fun S ↦ ?_⟩
  have hle : Module.finrank K₀ S.toSubmodule ≤ 2 := hdim ▸ Submodule.finrank_le S.toSubmodule
  interval_cases hr : Module.finrank K₀ S.toSubmodule
  · exact Or.inl (Submodule.finrank_eq_zero.mp hr)
  · exact absurd hr (hirr S.toSubmodule S.isPhiNStable)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (hr.trans hdim.symm))
/-- **Ordinary Rank-Two Unique Line Theorem**: if a $2$-dimensional weakly admissible module $M$
has a stable line $L$ with $t_H(L) = t_N(L)$ and every other stable line $L' \ne L$ satisfies
$t_H(L') < t_N(L')$, then $L$ is the unique $1$-dimensional weakly admissible subobject of $M$,
both $L$ and $M / L$ are weakly admissible, and $\mathrm{HT}(M) = \mathrm{HT}(L) +
\mathrm{HT}(M / L)$. -/
theorem existsUnique_rankOne_weaklyAdmissibleSub {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hWA : M.IsWeaklyAdmissible v)
    (L : Submodule K₀ D) (hL : M.IsPhiNStable L) (hL1 : Module.finrank K₀ L = 1)
    (hLeq : (M.subobject L hL).hodgeEndpoint = (M.subobject L hL).newtonEndpoint v)
    (huniq : ∀ (L' : Submodule K₀ D) (hL' : M.IsPhiNStable L'),
      Module.finrank K₀ L' = 1 → L' ≠ L →
      (M.subobject L' hL').hodgeEndpoint < (M.subobject L' hL').newtonEndpoint v) :
    (∃! S : WeaklyAdmissibleSub M v, Module.finrank K₀ S.toSubmodule = 1) ∧
      (M.quotient L hL).IsWeaklyAdmissible v ∧
      hodgeWeights (M.subobject L hL) + hodgeWeights (M.quotient L hL) = hodgeWeights M := by
  have ⟨hL_wa, hQ_wa⟩ := isWeaklyAdmissible_subobject_and_quotient hv hWA hL hLeq
  refine ⟨⟨⟨L, hL, hL_wa⟩, hL1, fun S hS1 ↦ ?_⟩, hQ_wa,
    hodgeWeights_subobject_add_quotient M L hL⟩
  by_contra hne
  have hlt := huniq S.toSubmodule S.isPhiNStable hS1 fun h ↦ hne (WeaklyAdmissibleSub.ext h)
  have heq := S.isWeaklyAdmissible.1; omega
end RankOneAndTwoClassification
end PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
