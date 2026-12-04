/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.PeriodAlgebra
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ArchimedeanWeightIntertwiner
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ArthurEndoscopicTransfer
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PeriodLifts
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.RankOneAdmissibility
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.RepresentationTheory.Subrepresentation

import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tannakian Closure of $B$-Admissible Representations and Graded Hodge--Tate Weight Functoriality

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
Fontaine's Tannakian closure of $B$-admissible representations (`PadicHodge.IsPeriodAdmissible`),
the graded $B_{\mathrm{HT}}$ period algebra, labeled Hodge--Tate weight multiset functoriality,
Tate--Sen weight uniqueness, DVR-to-Hodge--Tate specialization ($B_{\mathrm{cris}} \hookrightarrow
B_{\mathrm{st}} \hookrightarrow B_{\mathrm{dR}} \Rightarrow B_{\mathrm{HT}}$), and
conjugate-self-dual weight pairing closure (Tate 1967; Sen 1980; Fontaine 1982, 1994).

## Source correspondence (`CrystallinePeriodClosure.tex`, `\label{sec:pra-cpc-overview}`)
- `\label{def:pra-cpc-tannakian-functors}`: `fontaineDieudonneMap`,
  `fontaineDieudonneEquivOfRepEquiv`, `fontaineDieudonneProdEquiv`,
  `glToRepresentationDirectSumEquiv`, `fontaineDieudonneTprodMap`, `fontaineDieudonneTprodEquiv`,
  `HasPeriodMatrix`, `periodEvalPairing`, `periodEvalPairing_tmul`, `fontaineDieudonneDualMap`,
  `fontaineDieudonneDualEquiv`, `fontaineDieudonneCharTwistEquiv`.
- `\label{thm:pra-cpc-tannakian-closure}`: `isPeriodAdmissible_iff_of_equiv`,
  `fontaineDieudonneMap_injective`, `fontaineDieudonneMap_exact`,
  `exact_fontaineDieudonne_shortExact`, `isPeriodAdmissible_subrepresentation`,
  `isPeriodAdmissible_quotient`, `finrank_fontaineDieudonne_prod`, `isPeriodAdmissible_prod_iff`,
  `injective_fontaineDieudonneTprodMap`, `isPeriodAdmissible_tprod`,
  `isPeriodAdmissible_iff_hasPeriodMatrix`, `periodEvalPairing_periodDiagLin`,
  `isPeriodAdmissible_dual`, `isPeriodAdmissible_ofLinearCharacter_iff_exists_periodUnit`,
  `isPeriodAdmissible_charTwist_iff`, `isPeriodAdmissible_endoscopicGaloisRep`,
  `isPeriodAdmissible_bDeRham_tateTwist_iff`, `isPeriodAdmissible_of_periodTower_two`,
  `isPeriodAdmissible_restrict_subgroup`.
- `\label{def:pra-cpc-bht-weights}`: `charToPeriodUnits`, `coe_charToPeriodUnits`,
  `hodgeTateWeightSpace`, `mem_hodgeTateWeightSpace_iff`, `bhtDiagLin`, `bhtDiagLin_tmul`,
  `bhtDieudonne`, `mem_bhtDieudonne_iff`, `bhtCoeffTensor`, `bhtMulTTensor`, `IsTateVanishing`,
  `HasHodgeTateWeights`, `weightMinkowskiSum`, `card_weightMinkowskiSum`.
- `\label{thm:pra-cpc-hodge-tate-closure}`: `bhtCoeffTensor_mem_hodgeTateWeightSpace`,
  `bhtMulTTensor_mem_bhtDieudonne_iff`, `count_eq_finrank_hodgeTateWeightSpace`,
  `unique_hodgeTateWeights`, `hasHodgeTateWeights_iff_of_equiv`, `hasHodgeTateWeights_trivial`,
  `hasHodgeTateWeights_charTwist_of_unit`, `hasHodgeTateWeights_cyclotomicTwist`,
  `hasHodgeTateWeights_cyclotomicPow`, `hasHodgeTateWeights_prod`, `hasHodgeTateWeights_dual`,
  `hasHodgeTateWeights_tprod`, `hasHodgeTateWeights_of_dvr_adapted_period`.
- `\label{def:pra-cpc-matrix-csd}`: `HasMatrixHodgeTateBasis`, `IsConjSelfDualWeightFamily`.
- `\label{thm:pra-cpc-matrix-csd}`: `hasHodgeTateWeights_glToRepresentation_iff_exists_matrixBasis`,
  `hasHodgeTateWeights_endoscopicGaloisRep`, `isConjSelfDualWeightFamily_add`,
  `isConjSelfDualWeightFamily_endoscopic`, `isConjSelfDualWeightFamily_of_conjSelfDualWeight`,
  `isConjSelfDualWeightFamily_of_equiv_dual_twist`.
- `\label{thm:pra-cpc-witnesses-sharpness}`: `trivialGalAction`, `powTwoChar`, `coe_powTwoChar`,
  `isTateVanishing_powTwoChar`, `rankOne_cyclotomic_bht_realization`,
  `rankTwo_diag_crystalline_hodgeTate_realization`, `rankFour_polarized_hodgeTate_realization`,
  `unipotent_logCocycle_not_hodgeTate`, `nonvanishing_twist_breaks_hodgeTate_uniqueness`. -/

public noncomputable section

open PadicHodge
open PaperLib.GaloisRepresentation (glToRepresentation glToRepresentation_apply)
open PaperLib.HenselianPeriodUnits (IsCanonicalBDeRhamAction)
open scoped BigOperators MatrixGroups TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Tannakian Closure of $B$-Admissible Representations -/

section SubmoduleHelpers
variable {F B : Type*} [Field F] [Field B] [Algebra F B] {E : IntermediateField F B}
variable {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module B N₁]
  [AddCommGroup N₂] [Module B N₂] [AddCommGroup N₃] [Module B N₃]

private def diagGL {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) : GL (Fin n) R :=
  ⟨Matrix.diagonal fun i ↦ (d i : R), Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R),
   by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply],
   by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]⟩
private lemma exact_shortExact_dim {M₁ : Submodule E N₁} {M₂ : Submodule E N₂}
    {M₃ : Submodule E N₃} [FiniteDimensional E M₂] [FiniteDimensional E M₃]
    (f : M₁ →ₗ[E] M₂) (g : M₂ →ₗ[E] M₃) (hf : Function.Injective f)
    (hex : Function.Exact f g) {n₁ n₃ : ℕ} (h1 : Module.finrank E M₁ ≤ n₁)
    (h3 : Module.finrank E M₃ ≤ n₃) (h2 : Module.finrank E M₂ = n₁ + n₃) :
    Module.finrank E M₁ = n₁ ∧ Module.finrank E M₃ = n₃ ∧ Function.Surjective g := by
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.exact_iff.mp hex, LinearMap.finrank_range_of_inj hf] at hrn
  have hle := Submodule.finrank_le (LinearMap.range g)
  exact ⟨by omega, by omega, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))⟩
private lemma linearIndependent_iff_submodule {ι : Type*} [Fintype ι] (M₁ : Submodule E N₁)
    (v : ι → M₁) : LinearIndependent E v ↔ ∀ c : ι → E, ∑ i, c i • v i = 0 → ∀ i, c i = 0 :=
  Fintype.linearIndependent_iff
private def finBasisSubmodule (E : IntermediateField F B) (M₁ : Submodule E N₁)
    [FiniteDimensional E M₁] : Module.Basis (Fin (Module.finrank E M₁)) E M₁ :=
  have _ := Module.Free.of_divisionRing E M₁; Module.finBasis E M₁
private lemma finrank_prod_submodule (M₁ : Submodule E N₁) (M₂ : Submodule E N₂)
    [FiniteDimensional E M₁] [FiniteDimensional E M₂] :
    Module.finrank E (M₁ × M₂) = Module.finrank E M₁ + Module.finrank E M₂ := by
  have _ := Module.Free.of_divisionRing E M₁; have _ := Module.Free.of_divisionRing E M₂
  exact Module.finrank_prod
private lemma finrank_dual_submodule (M₁ : Submodule E N₁) [FiniteDimensional E M₁] :
    Module.finrank E (Module.Dual E M₁) = Module.finrank E M₁ := by
  rw [Module.finrank_eq_card_basis (finBasisSubmodule E M₁).dualBasis, Fintype.card_fin]
private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s
private lemma sum_subtype_eq_filter {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    ∑ a : {x : α // p x}, f a.1 = ∑ x ∈ Finset.univ.filter p, f x :=
  Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private lemma linearIndependent_baseChange_comp_inj (M : Submodule E N₁) [FiniteDimensional E M]
    (c : (B ⊗[E] M) →ₗ[B] N₁) (hc : Function.Injective c) :
    LinearIndependent B (fun i ↦ c ((1 : B) ⊗ₜ[E] finBasisSubmodule E M i)) :=
  Fintype.linearIndependent_iff.mpr fun a ha i ↦
    Fintype.linearIndependent_iff.mp ((finBasisSubmodule E M).baseChange B).linearIndependent
      a (hc <| by rw [map_zero, map_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ha
                  rw [map_smul, Module.Basis.baseChange_apply]) i
private lemma linearIndependent_tmul_field {K X₁ X₂ : Type*} [Field K] [AddCommGroup X₁]
    [Module K X₁] [AddCommGroup X₂] [Module K X₂] {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {v₁ : ι₁ → X₁} {v₂ : ι₂ → X₂} (h₁ : LinearIndependent K v₁) (h₂ : LinearIndependent K v₂) :
    LinearIndependent K (fun p : ι₁ × ι₂ ↦ v₁ p.1 ⊗ₜ[K] v₂ p.2) := by
  classical
  have _ := Fintype.ofFinite ι₁
  have _ := Fintype.ofFinite ι₂
  obtain ⟨r₁, hr₁⟩ := (Finsupp.linearCombination K v₁).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₁)
  obtain ⟨r₂, hr₂⟩ := (Finsupp.linearCombination K v₂).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₂)
  rw [Fintype.linearIndependent_iff]; intro a ha p
  let φ := (TensorProduct.rid K K).toLinearMap.comp
    (TensorProduct.map ((Finsupp.lapply p.1).comp r₁) ((Finsupp.lapply p.2).comp r₂))
  have hφ : ∀ q : ι₁ × ι₂, φ (v₁ q.1 ⊗ₜ[K] v₂ q.2) = if q = p then 1 else 0 := fun q ↦ by
    have hq₁ : r₁ (v₁ q.1) = Finsupp.single q.1 1 := by
      simpa using LinearMap.congr_fun hr₁ (Finsupp.single q.1 1)
    have hq₂ : r₂ (v₂ q.2) = Finsupp.single q.2 1 := by
      simpa using LinearMap.congr_fun hr₂ (Finsupp.single q.2 1)
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Finsupp.lapply_apply, hq₁, hq₂, Finsupp.single_apply, smul_eq_mul]
    by_cases hqp : q = p; · subst hqp; simp
    · by_cases h1 : q.1 = p.1
      · simp [show q.2 ≠ p.2 from fun h2 ↦ hqp (Prod.ext h1 h2), hqp]
      · simp [h1, hqp]
  have h0 := congrArg φ ha; rw [map_zero, map_sum] at h0
  simpa only [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h0
private lemma injective_of_baseChange_tprod (M₁ : Submodule E N₁) (M₂ : Submodule E N₂)
    [FiniteDimensional E M₁] [FiniteDimensional E M₂] (c₁ : (B ⊗[E] M₁) →ₗ[B] N₁)
    (c₂ : (B ⊗[E] M₂) →ₗ[B] N₂) (e : (N₁ ⊗[B] N₂) ≃ₗ[B] N₃) (hc₁ : Function.Injective c₁)
    (hc₂ : Function.Injective c₂) (f : (M₁ ⊗[E] M₂) →ₗ[E] N₃)
    (hf : ∀ m₁ m₂, f (m₁ ⊗ₜ[E] m₂) = e (c₁ ((1 : B) ⊗ₜ[E] m₁) ⊗ₜ[B] c₂ ((1 : B) ⊗ₜ[E] m₂))) :
    Function.Injective f := by
  let b := (finBasisSubmodule E M₁).tensorProduct (finBasisSubmodule E M₂)
  have hliT := (linearIndependent_tmul_field (linearIndependent_baseChange_comp_inj M₁ c₁ hc₁)
    (linearIndependent_baseChange_comp_inj M₂ c₂ hc₂)).map' e.toLinearMap e.ker
  intro t₁ t₂ hEq; apply sub_eq_zero.mp; rw [← b.sum_repr (t₁ - t₂)]
  have h0 : f (t₁ - t₂) = 0 := by rw [map_sub, hEq, sub_self]
  rw [← b.sum_repr (t₁ - t₂), map_sum] at h0
  have h0' := (Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, Module.Basis.tensorProduct_apply', hf]).trans h0
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [show b.repr (t₁ - t₂) p = 0 from
      Subtype.ext (Fintype.linearIndependent_iff.mp hliT _ h0' p), zero_smul]
private lemma tprod_finrank_and_bijective (M₁ : Submodule E N₁) (M₂ : Submodule E N₂)
    (M₃ : Submodule E N₃) [FiniteDimensional E M₁] [FiniteDimensional E M₂]
    [FiniteDimensional E M₃] (f : (M₁ ⊗[E] M₂) →ₗ[E] M₃) (hf : Function.Injective f)
    (hle : Module.finrank E M₃ ≤ Module.finrank E M₁ * Module.finrank E M₂) :
    Module.finrank E M₃ = Module.finrank E M₁ * Module.finrank E M₂ ∧ Function.Bijective f := by
  let d₁ := Module.finrank E M₁; let d₂ := Module.finrank E M₂
  let b := (finBasisSubmodule E M₁).tensorProduct (finBasisSubmodule E M₂)
  have hli : LinearIndependent E (fun p ↦ f (b p)) :=
    (linearIndependent_iff_submodule M₃ _).mpr fun c hc p ↦ by
      have h0 : ∑ q, c q • b q = 0 := hf <| by
        rw [map_zero, map_sum]; exact (Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _).trans hc
      have h1 := congrArg (fun x ↦ b.repr x p) h0
      rw [map_zero, map_sum, finsupp_sum_apply] at h1
      simpa [map_smul, Finsupp.single_apply] using h1
  have hcard : Fintype.card (Fin d₁ × Fin d₂) = d₁ * d₂ := by simp
  have hdim : Module.finrank E M₃ = d₁ * d₂ := le_antisymm hle (hcard ▸ hli.fintype_card_le_finrank)
  refine ⟨hdim, hf, LinearMap.range_eq_top.mp <| top_unique ?_⟩
  by_cases h0 : Module.finrank E M₃ = 0
  · have _ := Module.finrank_zero_iff.mp h0; intro _ _; exact ⟨0, Subsingleton.elim _ _⟩
  · have _ : Nonempty (Fin d₁ × Fin d₂) :=
      ⟨(⟨0, Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hdim; omega⟩,
        ⟨0, Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hdim; omega⟩)⟩
    rw [← hli.span_eq_top_of_card_eq_finrank (hcard.trans hdim.symm), Submodule.span_le]
    rintro _ ⟨p, rfl⟩; exact ⟨b p, rfl⟩
end SubmoduleHelpers

section TannakianHelpers
variable {G F B : Type*} [Group G] [Field F] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module F V]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

private lemma smul_algebraMap_period (g : G) (a : F) : g • algebraMap F B a = algebraMap F B a := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
omit [SMulCommClass G F B] in
private lemma smul_unit_zpow (χ : G →* Fˣ) (u : Bˣ)
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g : F) * (u : B)) (g : G) (m : ℤ) :
    g • ((u ^ m : Bˣ) : B) = algebraMap F B ((χ g ^ m : Fˣ) : F) * ((u ^ m : Bˣ) : B) := by
  have h1 : Units.map (MulSemiringAction.toRingHom G B g).toMonoidHom u =
      Units.map (algebraMap F B).toMonoidHom (χ g) * u := Units.ext (hu g)
  simpa [MulSemiringAction.toRingHom_apply, ← map_zpow] using congrArg Units.val
    (by rw [map_zpow, h1, mul_zpow] :
      Units.map (MulSemiringAction.toRingHom G B g).toMonoidHom (u ^ m) =
        Units.map (algebraMap F B).toMonoidHom (χ g) ^ m * u ^ m)
private lemma ofLinearCharacter_eq_charTwist_one (χ : G →* Fˣ) :
    Representation.ofLinearCharacter χ = Representation.charTwist χ (1 : Representation F G F) :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_eq_mul]
private lemma baseChange_left_inv (u : V₁ →ₗ[F] V₂) (v : V₂ →ₗ[F] V₁) (h : ∀ x, v (u x) = x)
    (z : B ⊗[F] V₁) : LinearMap.baseChange B v (LinearMap.baseChange B u z) = z := by
  change (LinearMap.baseChange B v ∘ₗ LinearMap.baseChange B u) z = z
  rw [← LinearMap.baseChange_comp, show v ∘ₗ u = LinearMap.id from LinearMap.ext h,
    LinearMap.baseChange_id]; rfl
private lemma periodDiagLin_baseChange {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (f : ρ₁.IntertwiningMap ρ₂) (g : G) (z : B ⊗[F] V₁) :
    periodDiagLin B ρ₂ g (LinearMap.baseChange B f.toLinearMap z) =
      LinearMap.baseChange B f.toLinearMap (periodDiagLin B ρ₁ g z) :=
  TensorProduct.inductionOn z
    (fun b v ↦ by
      rw [LinearMap.baseChange_tmul, periodDiagLin_tmul, periodDiagLin_tmul,
        LinearMap.baseChange_tmul]
      exact congrArg ((g • b) ⊗ₜ[F] ·) (LinearMap.congr_fun (f.isIntertwining' g) v).symm)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy])
private lemma periodDiagLin_prodRight (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂)
    (g : G) (z : B ⊗[F] (V₁ × V₂)) :
    TensorProduct.prodRight F B B V₁ V₂ (periodDiagLin B (ρ₁.prod ρ₂) g z) =
      (periodDiagLin B ρ₁ g (TensorProduct.prodRight F B B V₁ V₂ z).1,
        periodDiagLin B ρ₂ g (TensorProduct.prodRight F B B V₁ V₂ z).2) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [periodDiagLin_tmul])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add,
      map_add, map_add]; rfl)
private lemma periodDiagLin_charTwist (χ : G →* Fˣ) (ρ : Representation F G V) (g : G)
    (z : B ⊗[F] V) :
    periodDiagLin B (Representation.charTwist χ ρ) g z =
      algebraMap F B (χ g : F) • periodDiagLin B ρ g z :=
  TensorProduct.inductionOn z
    (fun _ _ ↦ by rw [periodDiagLin_tmul, periodDiagLin_tmul, Representation.charTwist_apply_apply,
      TensorProduct.tmul_smul, ← algebraMap_smul B])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, smul_add, hx, hy])
private lemma gl_baseChange_repr_periodDiagLin {n : ℕ} (ρ : G →* GL (Fin n) F) (g : G)
    (z : B ⊗[F] (Fin n → F)) (i : Fin n) :
    ((Pi.basisFun F (Fin n)).baseChange B).repr (periodDiagLin B (glToRepresentation ρ) g z) i =
      ∑ j : Fin n, algebraMap F B ((ρ g : Matrix (Fin n) (Fin n) F) i j) *
        (g • ((Pi.basisFun F (Fin n)).baseChange B).repr z j) :=
  TensorProduct.inductionOn z
    (fun _ _ ↦ by
      rw [periodDiagLin_tmul, Module.Basis.baseChange_repr_tmul, Pi.basisFun_repr, Algebra.smul_def,
        glToRepresentation_apply, Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Module.Basis.baseChange_repr_tmul, Pi.basisFun_repr, Algebra.smul_def, smul_mul',
          smul_algebraMap_period, map_mul]; ring)
    (fun _ _ hx hy ↦ by
      simp only [map_add, Finsupp.add_apply, smul_add, mul_add, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy])
private lemma basis_of_gl_matrix {n : ℕ} {M : Type*} [AddCommGroup M] [Module B M]
    (eB : Module.Basis (Fin n) B M) (P : GL (Fin n) B) :
    ∃ b : Module.Basis (Fin n) B M, ∀ k i, eB.repr (b k) i = P.val i k :=
  ⟨eB.map (LinearEquiv.ofLinearMap (Matrix.toLin eB eB P.val)
    (Matrix.toLin eB eB (P⁻¹ : GL (Fin n) B).val)
    (by rw [← Matrix.toLin_mul eB eB eB, Units.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul eB eB eB, Units.inv_mul, Matrix.toLin_one])), fun k i ↦ by
      rw [Module.Basis.map_apply]; change eB.repr (Matrix.toLin eB eB P.val (eB k)) i = P.val i k
      rw [Matrix.toLin_self, map_sum, finsupp_sum_apply]; simp [Finsupp.single_apply]⟩
end TannakianHelpers

section TannakianClosure
variable {G F B : Type*} [Group G] [Field F] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]
variable {V V₁ V₂ V₃ : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V₁] [Module F V₁]
  [AddCommGroup V₂] [Module F V₂] [AddCommGroup V₃] [Module F V₃]

variable (B) in
/-- Functorial $B^G$-linear map $D_B(f) : D_B(\rho_1) \to D_B(\rho_2)$. -/
def fontaineDieudonneMap {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (f : ρ₁.IntertwiningMap ρ₂) :
    fontaineDieudonne B ρ₁ →ₗ[periodFixedField G F B] fontaineDieudonne B ρ₂ where
  toFun d := ⟨LinearMap.baseChange B f.toLinearMap d.1, (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
    rw [periodDiagLin_baseChange f g d.1, (mem_fontaineDieudonne_iff B).mp d.2 g]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c d := Subtype.ext ((LinearMap.baseChange B f.toLinearMap).map_smul (c : B) d.1)
variable (B) in
/-- Representation equivalences induce $B^G$-linear isomorphisms on Fontaine Dieudonné modules. -/
def fontaineDieudonneEquivOfRepEquiv {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : ρ₁.Equiv ρ₂) :
    fontaineDieudonne B ρ₁ ≃ₗ[periodFixedField G F B] fontaineDieudonne B ρ₂ :=
  LinearEquiv.ofLinearMap (fontaineDieudonneMap B e.toIntertwiningMap)
    (fontaineDieudonneMap B e.symm.toIntertwiningMap)
    (LinearMap.ext fun d ↦ Subtype.ext (baseChange_left_inv _ _ e.apply_symm_apply d.1))
    (LinearMap.ext fun d ↦ Subtype.ext (baseChange_left_inv _ _ e.symm_apply_apply d.1))
/-- $B$-admissibility is invariant under representation equivalence. -/
theorem isPeriodAdmissible_iff_of_equiv {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (e : ρ₁.Equiv ρ₂) : IsPeriodAdmissible B ρ₁ ↔ IsPeriodAdmissible B ρ₂ := by
  rw [isPeriodAdmissible_iff, isPeriodAdmissible_iff]
  have hD := (fontaineDieudonneEquivOfRepEquiv B e).finrank_eq
  have hV := e.toLinearEquiv.finrank_eq
  exact ⟨fun ⟨_, h⟩ ↦ ⟨Module.Finite.equiv e.toLinearEquiv, by rw [← hD, ← hV, h]⟩,
    fun ⟨_, h⟩ ↦ ⟨Module.Finite.equiv e.toLinearEquiv.symm, by rw [hD, hV, h]⟩⟩
/-- Left-exactness of $D_B$: injective intertwining maps induce injective maps on $D_B$. -/
theorem fontaineDieudonneMap_injective {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    {f : ρ₁.IntertwiningMap ρ₂} (hf : Function.Injective f) :
    Function.Injective (fontaineDieudonneMap B f) := fun _ _ h ↦
  Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap (M := B) f.toLinearMap hf
    (congrArg Subtype.val h))
/-- Left-exactness of $D_B$ on exact sequences. -/
theorem fontaineDieudonneMap_exact {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    {ρ₃ : Representation F G V₃} {f : ρ₁.IntertwiningMap ρ₂} {g : ρ₂.IntertwiningMap ρ₃}
    (hf : Function.Injective f) (hex : Function.Exact f g) :
    Function.Exact (fontaineDieudonneMap B f) (fontaineDieudonneMap B g) := by
  have hexB := Module.Flat.lTensor_exact B hex
  intro d₂; refine ⟨fun hd₂ ↦ ?_, fun ⟨d₁, h⟩ ↦ h ▸ Subtype.ext ((hexB _).mpr ⟨d₁.1, rfl⟩)⟩
  obtain ⟨z₁, hz₁⟩ := (hexB d₂.1).mp (congrArg Subtype.val hd₂)
  refine ⟨⟨z₁, (mem_fontaineDieudonne_iff B).mpr fun γ ↦
    Module.Flat.lTensor_preserves_injective_linearMap (M := B) f.toLinearMap hf <| by
      change LinearMap.baseChange B f.toLinearMap (periodDiagLin B ρ₁ γ z₁) =
        LinearMap.baseChange B f.toLinearMap z₁
      rw [← periodDiagLin_baseChange f γ z₁, show LinearMap.baseChange B f.toLinearMap z₁ =
        d₂.1 from hz₁, (mem_fontaineDieudonne_iff B).mp d₂.2 γ]⟩, Subtype.ext hz₁⟩
/-- **Fontaine Exactness and Subobject/Quotient Closure on Short Exact Sequences**. -/
theorem exact_fontaineDieudonne_shortExact {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} {f : ρ₁.IntertwiningMap ρ₂}
    {g : ρ₂.IntertwiningMap ρ₃} (hf : Function.Injective f) (hex : Function.Exact f g)
    (hg : Function.Surjective g) (hρ₂ : IsPeriodAdmissible B ρ₂) :
    IsPeriodAdmissible B ρ₁ ∧ IsPeriodAdmissible B ρ₃ ∧
      Function.Injective (fontaineDieudonneMap B f) ∧
      Function.Exact (fontaineDieudonneMap B f) (fontaineDieudonneMap B g) ∧
      Function.Surjective (fontaineDieudonneMap B g) := by
  have _ : FiniteDimensional F V₂ := hρ₂.1; have _ := Module.Finite.of_injective f.toLinearMap hf
  have _ := Module.Finite.of_surjective g.toLinearMap hg
  have _ := finiteDimensional_fontaineDieudonne B ρ₂
  have _ := finiteDimensional_fontaineDieudonne B ρ₃
  have hDf := fontaineDieudonneMap_injective (B := B) hf
  have hDex := fontaineDieudonneMap_exact (B := B) hf hex
  have hdimV : Module.finrank F V₂ = Module.finrank F V₁ + Module.finrank F V₃ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g.toLinearMap
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, LinearMap.exact_iff.mp hex,
      LinearMap.finrank_range_of_inj hf, add_comm] at hrn; exact hrn.symm
  obtain ⟨hd1, hd3, hsurj⟩ := exact_shortExact_dim (fontaineDieudonneMap B f)
    (fontaineDieudonneMap B g) hDf hDex (finrank_fontaineDieudonne_le B ρ₁)
    (finrank_fontaineDieudonne_le B ρ₃) (hρ₂.2.trans hdimV)
  exact ⟨⟨inferInstance, hd1⟩, ⟨inferInstance, hd3⟩, hDf, hDex, hsurj⟩
private lemma exact_subrep_quotient {ρ : Representation F G V} (hρ : IsPeriodAdmissible B ρ)
    (W : Subrepresentation ρ) :
    IsPeriodAdmissible B W.toRepresentation ∧ IsPeriodAdmissible B W.quotient :=
  have h := exact_fontaineDieudonne_shortExact Subtype.val_injective
    (f := (⟨W.toSubmodule.subtype, fun _ ↦ rfl⟩ : W.toRepresentation.IntertwiningMap ρ))
    (g := (⟨W.toSubmodule.mkQ, fun _ ↦ rfl⟩ : ρ.IntertwiningMap W.quotient))
    (fun v ↦ by
      rw [show (⟨W.toSubmodule.mkQ, fun _ ↦ rfl⟩ : ρ.IntertwiningMap W.quotient) v =
        Submodule.Quotient.mk v from rfl, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩) (Submodule.mkQ_surjective _) hρ
  ⟨h.1, h.2.1⟩
/-- Every subrepresentation of a $B$-admissible representation is $B$-admissible. -/
theorem isPeriodAdmissible_subrepresentation {ρ : Representation F G V}
    (hρ : IsPeriodAdmissible B ρ) (W : Subrepresentation ρ) :
    IsPeriodAdmissible B W.toRepresentation := (exact_subrep_quotient hρ W).1
/-- Every quotient of a $B$-admissible representation is $B$-admissible. -/
theorem isPeriodAdmissible_quotient {ρ : Representation F G V} (hρ : IsPeriodAdmissible B ρ)
    (W : Subrepresentation ρ) : IsPeriodAdmissible B W.quotient := (exact_subrep_quotient hρ W).2
variable (B) in
/-- $B^G$-linear isomorphism $D_B(V_1 \oplus V_2) \simeq_{B^G} D_B(V_1) \times D_B(V_2)$. -/
def fontaineDieudonneProdEquiv (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) :
    fontaineDieudonne B (ρ₁.prod ρ₂) ≃ₗ[periodFixedField G F B]
      fontaineDieudonne B ρ₁ × fontaineDieudonne B ρ₂ :=
  let eP := TensorProduct.prodRight F B B V₁ V₂
  { toFun d :=
      (⟨(eP d.1).1, (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
          simpa [(mem_fontaineDieudonne_iff B).mp d.2 g] using
            (congrArg Prod.fst (periodDiagLin_prodRight ρ₁ ρ₂ g d.1)).symm⟩,
       ⟨(eP d.1).2, (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
          simpa [(mem_fontaineDieudonne_iff B).mp d.2 g] using
            (congrArg Prod.snd (periodDiagLin_prodRight ρ₁ ρ₂ g d.1)).symm⟩)
    invFun p := ⟨eP.symm (p.1.1, p.2.1), (mem_fontaineDieudonne_iff B).mpr fun g ↦
      eP.injective (by rw [periodDiagLin_prodRight, eP.apply_symm_apply]
                       exact Prod.ext ((mem_fontaineDieudonne_iff B).mp p.1.2 g)
                         ((mem_fontaineDieudonne_iff B).mp p.2.2 g))⟩
    left_inv d := Subtype.ext (eP.symm_apply_apply d.1)
    right_inv _ := Prod.ext (Subtype.ext (congrArg Prod.fst (eP.apply_symm_apply _)))
      (Subtype.ext (congrArg Prod.snd (eP.apply_symm_apply _)))
    map_add' _ _ := Prod.ext (Subtype.ext (congrArg Prod.fst (map_add eP _ _)))
      (Subtype.ext (congrArg Prod.snd (map_add eP _ _)))
    map_smul' c d := Prod.ext (Subtype.ext (congrArg Prod.fst (eP.map_smul (c : B) d.1)))
      (Subtype.ext (congrArg Prod.snd (eP.map_smul (c : B) d.1))) }
/-- Exact dimension additivity for direct sums on $D_B$. -/
theorem finrank_fontaineDieudonne_prod [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) :
    Module.finrank (periodFixedField G F B) (fontaineDieudonne B (ρ₁.prod ρ₂)) =
      Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ₁) +
        Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ₂) := by
  have _ := finiteDimensional_fontaineDieudonne B ρ₁
  have _ := finiteDimensional_fontaineDieudonne B ρ₂
  rw [(fontaineDieudonneProdEquiv B ρ₁ ρ₂).finrank_eq, finrank_prod_submodule]
/-- Direct sum closure and reflection for $B$-admissibility. -/
theorem isPeriodAdmissible_prod_iff (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) :
    IsPeriodAdmissible B (ρ₁.prod ρ₂) ↔ IsPeriodAdmissible B ρ₁ ∧ IsPeriodAdmissible B ρ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have _ : FiniteDimensional F (V₁ × V₂) := h.1
    have _ := Module.Finite.of_surjective (LinearMap.fst F V₁ V₂) Prod.fst_surjective
    have _ := Module.Finite.of_surjective (LinearMap.snd F V₁ V₂) Prod.snd_surjective
    have hle₁ := finrank_fontaineDieudonne_le B ρ₁; have hle₂ := finrank_fontaineDieudonne_le B ρ₂
    have hdim := h.2; rw [finrank_fontaineDieudonne_prod, Module.finrank_prod] at hdim
    exact ⟨⟨inferInstance, by omega⟩, ⟨inferInstance, by omega⟩⟩
  · have _ : FiniteDimensional F V₁ := h₁.1; have _ : FiniteDimensional F V₂ := h₂.1
    exact ⟨inferInstance, by rw [finrank_fontaineDieudonne_prod, Module.finrank_prod, h₁.2, h₂.2]⟩
/-- Representation equivalence `glToRepresentation (directSumGLRep ρ₁ ρ₂) ≃ ρ₁ ⊕ ρ₂`. -/
def glToRepresentationDirectSumEquiv {n₁ n₂ : ℕ}
    (ρ₁ : G →* GL (Fin n₁) F) (ρ₂ : G →* GL (Fin n₂) F) :
    (glToRepresentation (directSumGLRep ρ₁ ρ₂)).Equiv
      ((glToRepresentation ρ₁).prod (glToRepresentation ρ₂)) := by
  let eLin : (Fin (n₁ + n₂) → F) ≃ₗ[F] (Fin n₁ → F) × (Fin n₂ → F) :=
    { toFun v := (fun i ↦ v (finSumFinEquiv (Sum.inl i)), fun j ↦ v (finSumFinEquiv (Sum.inr j)))
      invFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
      left_inv v := funext fun i ↦ by
        rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩; cases s <;> simp
      right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun v ↦ Prod.ext (funext fun i ↦ ?_)
    (funext fun j ↦ ?_) <;>
    (change ∑ k, (directSumGLRep ρ₁ ρ₂ g).val _ k * v k = _
     rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
     simp [directSumGLRep_apply, coe_directSumGL, Matrix.reindex_apply, Matrix.submatrix_apply]
     rfl)

private def periodTensorBaseEquiv (M₁ M₂ : Type*) [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] :
    ((B ⊗[F] M₁) ⊗[B] (B ⊗[F] M₂)) ≃ₗ[B] (B ⊗[F] (M₁ ⊗[F] M₂)) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange F B B (B ⊗[F] M₁) M₂).trans
    (TensorProduct.AlgebraTensorModule.assoc F F B B M₁ M₂)
private lemma periodDiagLin_periodTensorBaseEquiv (ρ₁ : Representation F G V₁)
    (ρ₂ : Representation F G V₂) (g : G) (z₁ : B ⊗[F] V₁) (z₂ : B ⊗[F] V₂) :
    periodDiagLin B (ρ₁.tprod ρ₂) g (periodTensorBaseEquiv (B := B) V₁ V₂ (z₁ ⊗ₜ[B] z₂)) =
      periodTensorBaseEquiv (B := B) V₁ V₂
        (periodDiagLin B ρ₁ g z₁ ⊗ₜ[B] periodDiagLin B ρ₂ g z₂) :=
  TensorProduct.inductionOn z₁
    (fun b₁ v₁ ↦ TensorProduct.inductionOn z₂
      (fun b₂ v₂ ↦ by
        change periodDiagLin B (ρ₁.tprod ρ₂) g ((b₂ * b₁) ⊗ₜ[F] (v₁ ⊗ₜ[F] v₂)) =
          ((g • b₂) * (g • b₁)) ⊗ₜ[F] (ρ₁ g v₁ ⊗ₜ[F] ρ₂ g v₂)
        rw [periodDiagLin_tmul, Representation.tprod_apply, TensorProduct.map_tmul, smul_mul'])
      (fun _ _ hx hy ↦ by rw [TensorProduct.tmul_add, map_add, map_add, map_add,
        TensorProduct.tmul_add, map_add, hx, hy]))
    (fun _ _ hx hy ↦ by rw [TensorProduct.add_tmul, map_add, map_add, map_add,
      TensorProduct.add_tmul, map_add, hx, hy])

variable (B) in
/-- Canonical $B^G$-linear map $D_B(\rho_1) \otimes D_B(\rho_2) \to D_B(\rho_1 \otimes \rho_2)$. -/
def fontaineDieudonneTprodMap (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) :
    (fontaineDieudonne B ρ₁ ⊗[periodFixedField G F B] fontaineDieudonne B ρ₂)
      →ₗ[periodFixedField G F B] fontaineDieudonne B (ρ₁.tprod ρ₂) :=
  let e := periodTensorBaseEquiv (B := B) V₁ V₂
  TensorProduct.lift
    { toFun d₁ :=
        { toFun d₂ := ⟨e (d₁.1 ⊗ₜ[B] d₂.1), (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
            rw [periodDiagLin_periodTensorBaseEquiv ρ₁ ρ₂ g d₁.1 d₂.1,
              (mem_fontaineDieudonne_iff B).mp d₁.2 g, (mem_fontaineDieudonne_iff B).mp d₂.2 g]⟩
          map_add' x y := Subtype.ext (by
            change e (d₁.1 ⊗ₜ[B] (x.1 + y.1)) = e (d₁.1 ⊗ₜ[B] x.1) + e (d₁.1 ⊗ₜ[B] y.1)
            rw [TensorProduct.tmul_add, map_add])
          map_smul' c d₂ := Subtype.ext (by
            change e (d₁.1 ⊗ₜ[B] ((c : B) • d₂.1)) = (c : B) • e (d₁.1 ⊗ₜ[B] d₂.1)
            rw [TensorProduct.tmul_smul, map_smul]) }
      map_add' x y := LinearMap.ext fun d₂ ↦ Subtype.ext (by
        change e ((x.1 + y.1) ⊗ₜ[B] d₂.1) = e (x.1 ⊗ₜ[B] d₂.1) + e (y.1 ⊗ₜ[B] d₂.1)
        rw [TensorProduct.add_tmul, map_add])
      map_smul' c d₁ := LinearMap.ext fun d₂ ↦ Subtype.ext (by
        change e (((c : B) • d₁.1) ⊗ₜ[B] d₂.1) = (c : B) • e (d₁.1 ⊗ₜ[B] d₂.1)
        rw [← TensorProduct.smul_tmul', map_smul]) }
/-- Injectivity of $D_B(\rho_1) \otimes_{B^G} D_B(\rho_2) \to D_B(\rho_1 \otimes \rho_2)$. -/
theorem injective_fontaineDieudonneTprodMap [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    (ρ₁ : Representation F G V₁) (ρ₂ : Representation F G V₂) :
    Function.Injective (fontaineDieudonneTprodMap B ρ₁ ρ₂) := by
  have _ := finiteDimensional_fontaineDieudonne B ρ₁
  have _ := finiteDimensional_fontaineDieudonne B ρ₂
  have hcomp := injective_of_baseChange_tprod (fontaineDieudonne B ρ₁) (fontaineDieudonne B ρ₂)
    (fontaineComparisonMap B ρ₁) (fontaineComparisonMap B ρ₂) (periodTensorBaseEquiv (B := B) V₁ V₂)
    (injective_fontaineComparisonMap B ρ₁) (injective_fontaineComparisonMap B ρ₂)
    ((fontaineDieudonne B (ρ₁.tprod ρ₂)).subtype.comp (fontaineDieudonneTprodMap B ρ₁ ρ₂))
    fun d₁ d₂ ↦ by
      change periodTensorBaseEquiv (B := B) V₁ V₂ (d₁.1 ⊗ₜ[B] d₂.1) = _
      rw [fontaineComparisonMap_tmul, fontaineComparisonMap_tmul, one_smul, one_smul]
  exact fun _ _ h ↦ hcomp (congrArg Subtype.val h)
private lemma tprod_admissible_and_bijective {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (h₁ : IsPeriodAdmissible B ρ₁) (h₂ : IsPeriodAdmissible B ρ₂) :
    IsPeriodAdmissible B (ρ₁.tprod ρ₂) ∧
      Function.Bijective (fontaineDieudonneTprodMap B ρ₁ ρ₂) := by
  have _ : FiniteDimensional F V₁ := h₁.1; have _ : FiniteDimensional F V₂ := h₂.1
  have _ := finiteDimensional_fontaineDieudonne B ρ₁
  have _ := finiteDimensional_fontaineDieudonne B ρ₂
  have _ := finiteDimensional_fontaineDieudonne B (ρ₁.tprod ρ₂)
  obtain ⟨hdim, hbij⟩ := tprod_finrank_and_bijective (fontaineDieudonne B ρ₁)
    (fontaineDieudonne B ρ₂) (fontaineDieudonne B (ρ₁.tprod ρ₂)) (fontaineDieudonneTprodMap B ρ₁ ρ₂)
    (injective_fontaineDieudonneTprodMap (B := B) ρ₁ ρ₂)
    ((finrank_fontaineDieudonne_le B (ρ₁.tprod ρ₂)).trans_eq
      (by rw [Module.finrank_tensorProduct, h₁.2, h₂.2]))
  exact ⟨⟨inferInstance, hdim.trans (by rw [h₁.2, h₂.2, Module.finrank_tensorProduct])⟩, hbij⟩
/-- **Tensor Product Closure of $B$-Admissibility**. -/
theorem isPeriodAdmissible_tprod {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (h₁ : IsPeriodAdmissible B ρ₁) (h₂ : IsPeriodAdmissible B ρ₂) :
    IsPeriodAdmissible B (ρ₁.tprod ρ₂) := (tprod_admissible_and_bijective h₁ h₂).1
variable (B) in
/-- **Tannakian Monoidal Isomorphism**:
$D_B(\rho_1) \otimes_{B^G} D_B(\rho_2) \simeq_{B^G} D_B(\rho_1 \otimes \rho_2)$. -/
def fontaineDieudonneTprodEquiv {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (h₁ : IsPeriodAdmissible B ρ₁) (h₂ : IsPeriodAdmissible B ρ₂) :
    (fontaineDieudonne B ρ₁ ⊗[periodFixedField G F B] fontaineDieudonne B ρ₂)
      ≃ₗ[periodFixedField G F B] fontaineDieudonne B (ρ₁.tprod ρ₂) :=
  LinearEquiv.ofBijective (fontaineDieudonneTprodMap B ρ₁ ρ₂)
    (tprod_admissible_and_bijective h₁ h₂).2
variable (B) in
/-- Invertible period matrix $P \in \mathrm{GL}_n(B)$ with $\iota_B(\rho(g)) \cdot g(P) = P$. -/
@[expose] def HasPeriodMatrix {n : ℕ} (ρ : G →* GL (Fin n) F) : Prop :=
  ∃ P : GL (Fin n) B, ∀ g : G,
    Matrix.GeneralLinearGroup.map (algebraMap F B) (ρ g) *
      Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G B g) P = P
variable (B V) in
/-- Canonical $B$-bilinear evaluation pairing between $B \otimes_F V^*$ and $B \otimes_F V$. -/
def periodEvalPairing : (B ⊗[F] Module.Dual F V) →ₗ[B] Module.Dual B (B ⊗[F] V) :=
  TensorProduct.curry <|
    ((TensorProduct.AlgebraTensorModule.rid F B B).toLinearMap.comp
      (LinearMap.baseChange B
        (TensorProduct.lift (LinearMap.id : Module.Dual F V →ₗ[F] V →ₗ[F] F)))).comp
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange F B B (B ⊗[F] Module.Dual F V) V).trans
        (TensorProduct.AlgebraTensorModule.assoc F F B B (Module.Dual F V) V)).toLinearMap

/-- **Period Matrix Criterion for $B$-Admissibility**. -/
theorem isPeriodAdmissible_iff_hasPeriodMatrix {n : ℕ} (ρ : G →* GL (Fin n) F) :
    IsPeriodAdmissible B (glToRepresentation ρ) ↔ HasPeriodMatrix B ρ := by
  let eB := (Pi.basisFun F (Fin n)).baseChange B
  refine ⟨fun hadm ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
  · have hbij := (isPeriodAdmissible_iff_bijective_comparisonMap B _).mp hadm
    have _ := finiteDimensional_fontaineDieudonne B (glToRepresentation ρ)
    let bD := (finBasisSubmodule (periodFixedField G F B)
      (fontaineDieudonne B (glToRepresentation ρ))).reindex
      (finCongr (hadm.2.trans (Module.finrank_fin_fun F)))
    let bDB := (bD.baseChange B).map (LinearEquiv.ofBijective (fontaineComparisonMap B _) hbij)
    let P : GL (Fin n) B := ⟨eB.toMatrix bDB, bDB.toMatrix eB,
      eB.toMatrix_mul_toMatrix_flip bDB, bDB.toMatrix_mul_toMatrix_flip eB⟩
    refine ⟨P, fun g ↦ Units.ext <| Matrix.ext fun i k ↦ ?_⟩
    have hPk : ∀ r, P.val r k = eB.repr (bD k).1 r := fun r ↦ by
      rw [show P.val r k = eB.repr (bDB k) r from rfl, Module.Basis.map_apply,
        LinearEquiv.ofBijective_apply, Module.Basis.baseChange_apply, fontaineComparisonMap_tmul,
        one_smul]
    have hinv := congrArg (fun z ↦ eB.repr z i) ((mem_fontaineDieudonne_iff B).mp (bD k).2 g)
    rw [gl_baseChange_repr_periodDiagLin ρ g (bD k).1 i] at hinv
    simpa only [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.val_map_apply,
      Matrix.map_apply, MulSemiringAction.toRingHom_apply, hPk] using hinv
  · rw [isPeriodAdmissible_iff_bijective_comparisonMap]
    refine ⟨injective_fontaineComparisonMap B (glToRepresentation ρ), ?_⟩
    obtain ⟨b, hb⟩ := basis_of_gl_matrix eB P
    have hb_inv : ∀ k, b k ∈ fontaineDieudonne B (glToRepresentation ρ) := fun k ↦
      (mem_fontaineDieudonne_iff B).mpr fun g ↦ eB.repr.injective <| Finsupp.ext fun i ↦ by
        rw [gl_baseChange_repr_periodDiagLin ρ g (b k) i, hb k i]
        have hE := congrArg (fun M : GL (Fin n) B ↦ M.val i k) (hP g)
        simp only [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.val_map_apply,
          Matrix.map_apply, MulSemiringAction.toRingHom_apply] at hE
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [hb k j]).trans hE
    intro z; rw [← LinearMap.mem_range, ← b.sum_repr z]
    exact Submodule.sum_mem _ fun k _ ↦ ⟨b.repr z k ⊗ₜ[periodFixedField G F B] ⟨b k, hb_inv k⟩, rfl⟩
/-- Evaluation of `periodEvalPairing` on pure tensors. -/
@[simp, grind =]
theorem periodEvalPairing_tmul (b₁ b₂ : B) (φ : Module.Dual F V) (v : V) :
    periodEvalPairing (F := F) B V (b₁ ⊗ₜ[F] φ) (b₂ ⊗ₜ[F] v) = b₁ * b₂ * algebraMap F B (φ v) := by
  simp only [periodEvalPairing, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.assoc_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    LinearMap.baseChange_tmul, TensorProduct.lift.tmul, LinearMap.id_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]; ring
/-- Galois equivariance of `periodEvalPairing`. -/
theorem periodEvalPairing_periodDiagLin (ρ : Representation F G V) (g : G)
    (w : B ⊗[F] Module.Dual F V) (z : B ⊗[F] V) :
    periodEvalPairing (F := F) B V (periodDiagLin B ρ.dual g w) (periodDiagLin B ρ g z) =
      g • periodEvalPairing (F := F) B V w z :=
  TensorProduct.inductionOn w
    (fun _ _ ↦ TensorProduct.inductionOn z
      (fun _ _ ↦ by
        rw [periodDiagLin_tmul, periodDiagLin_tmul, periodEvalPairing_tmul, periodEvalPairing_tmul,
          Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          Representation.inv_self_apply, smul_mul', smul_mul', smul_algebraMap_period])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, smul_add, hx, hy]))
    (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, smul_add] at hx hy ⊢; rw [hx, hy])
private lemma periodEvalPairing_bijective [FiniteDimensional F V] :
    Function.Bijective (periodEvalPairing (F := F) B V) := by
  let bV := Module.finBasis F V; let bVB := bV.baseChange B; let bDB := bV.dualBasis.baseChange B
  have heq : periodEvalPairing (F := F) B V =
      (bDB.equiv bVB.dualBasis (Equiv.refl _)).toLinearMap :=
    bDB.ext fun j ↦ bVB.ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply]
      conv_lhs => rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
        periodEvalPairing_tmul, one_mul, one_mul]
      by_cases hji : j = i <;> simp [hji]
  rw [heq]; exact (bDB.equiv bVB.dualBasis (Equiv.refl _)).bijective
variable (B) in
/-- Canonical $B^G$-linear duality morphism $D_B(V^*) \to D_B(V)^*$. -/
def fontaineDieudonneDualMap (ρ : Representation F G V) :
    fontaineDieudonne B ρ.dual →ₗ[periodFixedField G F B]
      Module.Dual (periodFixedField G F B) (fontaineDieudonne B ρ) where
  toFun w :=
    { toFun d := ⟨periodEvalPairing (F := F) B V w.1 d.1, (mem_periodFixedField_iff G F B).mpr
        fun g ↦ by rw [← periodEvalPairing_periodDiagLin ρ g w.1 d.1,
          (mem_fontaineDieudonne_iff B).mp w.2 g, (mem_fontaineDieudonne_iff B).mp d.2 g]⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' c d := Subtype.ext (map_smul _ (c : B) d.1) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by
    change periodEvalPairing (F := F) B V (_ + _) _ = _; rw [map_add, LinearMap.add_apply]; rfl)
  map_smul' c _ := LinearMap.ext fun _ ↦ Subtype.ext (by
    change periodEvalPairing (F := F) B V ((c : B) • _) _ = (c : B) * _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl)
private lemma fontaineDieudonneDualMap_bijective {ρ : Representation F G V}
    (hρ : IsPeriodAdmissible B ρ) : Function.Bijective (fontaineDieudonneDualMap B ρ) := by
  have _ : FiniteDimensional F V := hρ.1; have _ := finiteDimensional_fontaineDieudonne B ρ
  have hbij := (isPeriodAdmissible_iff_bijective_comparisonMap B ρ).mp hρ
  let bD := (finBasisSubmodule (periodFixedField G F B) (fontaineDieudonne B ρ)).reindex
    (finCongr hρ.2)
  let bDB := (bD.baseChange B).map (LinearEquiv.ofBijective (fontaineComparisonMap B ρ) hbij)
  let eEval := LinearEquiv.ofBijective (periodEvalPairing (F := F) B V)
    (periodEvalPairing_bijective (F := F) (B := B))
  have hbj : ∀ j, bDB j = (bD j).1 := fun j ↦ by
    rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, Module.Basis.baseChange_apply,
      fontaineComparisonMap_tmul, one_smul]
  refine ⟨fun w₁ w₂ hEq ↦ Subtype.ext <| eEval.injective <| LinearMap.ext fun z ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hbij.2 z
    refine TensorProduct.inductionOn t (fun b d ↦ ?_) (fun _ _ hx hy ↦ by
      rw [map_add, map_add, map_add, hx, hy])
    rw [fontaineComparisonMap_tmul, map_smul, map_smul]
    exact congrArg (b • ·) (congrArg (fun f ↦ (f d : B)) hEq)
  · let dualVec := fun k ↦ eEval.symm (bDB.dualBasis k)
    have hpair : ∀ k j, periodEvalPairing (F := F) B V (dualVec k) (bD j).1 =
        if k = j then 1 else 0 := fun k j ↦ by
      rw [← hbj j]; change eEval (eEval.symm (bDB.dualBasis k)) (bDB j) = _
      rw [eEval.apply_symm_apply]; by_cases hkj : k = j <;> simp [hkj]
    have hdual_inv : ∀ k, dualVec k ∈ fontaineDieudonne B ρ.dual := fun k ↦
      (mem_fontaineDieudonne_iff B).mpr fun g ↦ eEval.injective <| bDB.ext fun j ↦ by
        change periodEvalPairing (F := F) B V (periodDiagLin B ρ.dual g (dualVec k)) (bDB j) =
          periodEvalPairing (F := F) B V (dualVec k) (bDB j)
        conv_lhs => rw [hbj j, ← (mem_fontaineDieudonne_iff B).mp (bD j).2 g,
          periodEvalPairing_periodDiagLin, hpair k j]
        rw [hbj j, hpair k j]; by_cases hkj : k = j <;> simp [hkj]
    refine ⟨∑ k, φ (bD k) • ⟨dualVec k, hdual_inv k⟩, bD.ext fun j ↦ ?_⟩
    have hev : ∀ k, fontaineDieudonneDualMap B ρ ⟨dualVec k, hdual_inv k⟩ (bD j) =
        if k = j then 1 else 0 := fun k ↦ Subtype.ext (by
      change periodEvalPairing (F := F) B V (dualVec k) (bD j).1 = _
      rw [hpair k j]; split_ifs <;> rfl)
    rw [map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, hev]; simp
variable (B) in
/-- **Tannakian Duality Isomorphism**: $D_B(V^*) \simeq_{B^G} D_B(V)^*$. -/
def fontaineDieudonneDualEquiv {ρ : Representation F G V} (hρ : IsPeriodAdmissible B ρ) :
    fontaineDieudonne B ρ.dual ≃ₗ[periodFixedField G F B]
      Module.Dual (periodFixedField G F B) (fontaineDieudonne B ρ) :=
  LinearEquiv.ofBijective (fontaineDieudonneDualMap B ρ) (fontaineDieudonneDualMap_bijective hρ)
/-- **Dual Closure of $B$-Admissibility**. -/
theorem isPeriodAdmissible_dual {ρ : Representation F G V} (hρ : IsPeriodAdmissible B ρ) :
    IsPeriodAdmissible B ρ.dual := by
  have _ : FiniteDimensional F V := hρ.1; have _ := finiteDimensional_fontaineDieudonne B ρ
  exact ⟨inferInstance, by rw [(fontaineDieudonneDualEquiv B hρ).finrank_eq,
    finrank_dual_submodule, Subspace.dual_finrank_eq, hρ.2]⟩
variable (B) in
/-- Explicit $B^G$-linear isomorphism $D_B(\rho) \simeq_{B^G} D_B(\chi \otimes \rho)$. -/
def fontaineDieudonneCharTwistEquiv (χ : G →* Fˣ) (ρ : Representation F G V) (u : Bˣ)
    (hu : ∀ g : G, g • (u : B) = algebraMap F B ((χ g)⁻¹ : F) * (u : B)) :
    fontaineDieudonne B ρ ≃ₗ[periodFixedField G F B]
      fontaineDieudonne B (Representation.charTwist χ ρ) := by
  have hu_inv : ∀ g : G, g • ((u⁻¹ : Bˣ) : B) = algebraMap F B (χ g : F) * ((u⁻¹ : Bˣ) : B) :=
    fun g ↦ by
      have h := smul_unit_zpow χ⁻¹ u (fun γ ↦ by simpa [Units.val_inv_eq_inv_val] using hu γ) g (-1)
      simpa [Units.val_inv_eq_inv_val] using h
  refine
    { toFun d := ⟨(u : B) • d.1, (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
        rw [periodDiagLin_charTwist, periodDiagLin_smul, hu g, (mem_fontaineDieudonne_iff B).mp
          d.2 g, smul_smul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (χ g).ne_zero, map_one,
          one_mul]⟩
      invFun d := ⟨((u⁻¹ : Bˣ) : B) • d.1, (mem_fontaineDieudonne_iff B).mpr fun g ↦ by
        have hd := congrArg (algebraMap F B ((χ g)⁻¹ : F) • ·)
          ((mem_fontaineDieudonne_iff B).mp d.2 g)
        rw [periodDiagLin_charTwist, smul_smul, ← map_mul, inv_mul_cancel₀ (χ g).ne_zero, map_one,
          one_smul] at hd
        rw [periodDiagLin_smul, hu_inv g, hd, smul_smul, mul_right_comm, ← map_mul,
          mul_inv_cancel₀ (χ g).ne_zero, map_one, one_mul]⟩
      left_inv d := Subtype.ext (by simp [smul_smul])
      right_inv d := Subtype.ext (by simp [smul_smul])
      map_add' _ _ := Subtype.ext (smul_add _ _ _)
      map_smul' c d := Subtype.ext (by
        change (u : B) • ((c : B) • d.1) = (c : B) • ((u : B) • d.1); rw [smul_comm]) }
/-- **Rank-One $B$-Admissibility Criterion**. -/
theorem isPeriodAdmissible_ofLinearCharacter_iff_exists_periodUnit (χ : G →* Fˣ) :
    IsPeriodAdmissible B (Representation.ofLinearCharacter χ) ↔
      ∃ u : Bˣ, ∀ g : G, g • (u : B) = algebraMap F B ((χ g)⁻¹ : F) * (u : B) := by
  refine ⟨fun hadm ↦ ?_, fun ⟨u, hu⟩ ↦ by
    rw [ofLinearCharacter_eq_charTwist_one, isPeriodAdmissible_iff,
      ← (fontaineDieudonneCharTwistEquiv B χ (1 : Representation F G F) u hu).finrank_eq]
    exact ⟨inferInstance, (isPeriodAdmissible_trivial B (V := F)).2⟩⟩
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofLinearCharacter χ)
  have _ := Module.nontrivial_of_finrank_pos (by rw [hadm.2, Module.finrank_self]; omega)
  obtain ⟨d, hd_ne⟩ := exists_ne (0 : fontaineDieudonne B (Representation.ofLinearCharacter χ))
  let eR := TensorProduct.AlgebraTensorModule.rid F B B
  have hd_eq : d.1 = eR d.1 ⊗ₜ[F] (1 : F) :=
    (eR.symm_apply_apply d.1).symm.trans (eR.injective (by rw [eR.apply_symm_apply]; simp [eR]))
  refine ⟨Units.mk0 (eR d.1) fun h0 ↦ hd_ne (Subtype.ext (eR.injective (by simpa using h0))),
    fun g ↦ ?_⟩
  have hinv := congrArg eR ((mem_fontaineDieudonne_iff B).mp d.2 g)
  rw [hd_eq, periodDiagLin_tmul, Representation.ofLinearCharacter_apply, mul_one] at hinv
  simp only [eR, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, map_one, one_mul]
    at hinv
  have h2 := congrArg (algebraMap F B ((χ g)⁻¹ : F) * ·) hinv
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (χ g).ne_zero, map_one, one_mul] at h2

/-- Character twist closure and reflection for any $B$-admissible $1$-dimensional character. -/
theorem isPeriodAdmissible_charTwist_iff {χ : G →* Fˣ}
    (hχ : IsPeriodAdmissible B (Representation.ofLinearCharacter χ)) (ρ : Representation F G V) :
    IsPeriodAdmissible B (Representation.charTwist χ ρ) ↔ IsPeriodAdmissible B ρ := by
  obtain ⟨u, hu⟩ := (isPeriodAdmissible_ofLinearCharacter_iff_exists_periodUnit (B := B) χ).mp hχ
  rw [isPeriodAdmissible_iff, isPeriodAdmissible_iff,
    (fontaineDieudonneCharTwistEquiv B χ ρ u hu).finrank_eq]
private lemma glToRepresentation_twistGLRep {m : ℕ} (ψ : G →* Fˣ) (ρ : G →* GL (Fin m) F) :
    glToRepresentation (twistGLRep ψ ρ) = Representation.charTwist ψ (glToRepresentation ρ) :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [glToRepresentation_apply, twistGLRep_apply, Representation.charTwist_apply_apply,
      Pi.smul_apply, smul_eq_mul, Units.val_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.scalar_apply, Matrix.diagonal_mul, mul_assoc]
private lemma endoscopicGaloisRep_eq_directSum {n₁ n₂ : ℕ} (ψ₁ ψ₂ : G →* Fˣ)
    (ρ₁ : G →* GL (Fin n₁) F) (ρ₂ : G →* GL (Fin n₂) F) :
    endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂ = directSumGLRep (twistGLRep ψ₁ ρ₁) (twistGLRep ψ₂ ρ₂) :=
  MonoidHom.ext fun g ↦ by rw [endoscopicGaloisRep_apply, directSumGLRep_apply]
/-- Endoscopic matrix representation closure for $B$-admissibility. -/
theorem isPeriodAdmissible_endoscopicGaloisRep {n₁ n₂ : ℕ}
    {ψ₁ ψ₂ : G →* Fˣ} {ρ₁ : G →* GL (Fin n₁) F} {ρ₂ : G →* GL (Fin n₂) F}
    (hψ₁ : IsPeriodAdmissible B (Representation.ofLinearCharacter ψ₁))
    (hψ₂ : IsPeriodAdmissible B (Representation.ofLinearCharacter ψ₂))
    (hρ₁ : IsPeriodAdmissible B (glToRepresentation ρ₁))
    (hρ₂ : IsPeriodAdmissible B (glToRepresentation ρ₂)) :
    IsPeriodAdmissible B (glToRepresentation (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂)) := by
  rw [endoscopicGaloisRep_eq_directSum,
    isPeriodAdmissible_iff_of_equiv (glToRepresentationDirectSumEquiv _ _),
    isPeriodAdmissible_prod_iff, glToRepresentation_twistGLRep, glToRepresentation_twistGLRep,
    isPeriodAdmissible_charTwist_iff hψ₁, isPeriodAdmissible_charTwist_iff hψ₂]
  exact ⟨hρ₁, hρ₂⟩
/-- **Tate-Twist Closure for Fontaine's $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$**. -/
theorem isPeriodAdmissible_bDeRham_tateTwist_iff (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ) (H : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]))
    {W : Type*} [AddCommGroup W] [Module ℚ_[ℓ] W] (ρ : Representation ℚ_[ℓ] H W) (m : ℤ) :
    let _ : Field (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      IsFractionRing.toField (BDeRhamPlus (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ)
    IsPeriodAdmissible (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ)
        (Representation.charTwist
          ((TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m).comp H.subtype) ρ) ↔
      IsPeriodAdmissible (BDeRham (TauCeti.Huber.powerBoundedSubring ℂ_[ℓ]) ℓ) ρ := by
  intro _
  obtain ⟨_, u_t, _, _, _, hut⟩ :=
    PaperLib.HenselianPeriodUnits.exists_bDeRham_cyclotomic_period_unit ℓ hcan
  let χm := (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m).comp H.subtype
  rw [isPeriodAdmissible_iff, isPeriodAdmissible_iff,
    (fontaineDieudonneCharTwistEquiv _ χm ρ (u_t ^ (-m)) fun g ↦ by
      rw [← Units.val_inv_eq_inv_val,
        show (χm g)⁻¹ = TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (-m) g.1 from by
          rw [show χm g = TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g.1 from rfl,
            TauCeti.cyclotomicCharacterPow_neg]; rfl]
      exact hut g.1 (-m)).finrank_eq]
/-- **Two-Step Period Tower Functoriality** ($B_1 \hookrightarrow B_2 \hookrightarrow B_3$). -/
theorem isPeriodAdmissible_of_periodTower_two
    {B₁ B₂ B₃ : Type*} [Field B₁] [Algebra F B₁] [MulSemiringAction G B₁] [SMulCommClass G F B₁]
    [Field B₂] [Algebra F B₂] [MulSemiringAction G B₂] [SMulCommClass G F B₂]
    [Field B₃] [Algebra F B₃] [MulSemiringAction G B₃] [SMulCommClass G F B₃]
    (ι₁₂ : B₁ →ₐ[F] B₂) (hι₁₂ : ∀ (g : G) (b : B₁), ι₁₂ (g • b) = g • ι₁₂ b)
    (ι₂₃ : B₂ →ₐ[F] B₃) (hι₂₃ : ∀ (g : G) (b : B₂), ι₂₃ (g • b) = g • ι₂₃ b)
    {ρ : Representation F G V} (h₁ : IsPeriodAdmissible B₁ ρ) :
    IsPeriodAdmissible B₂ ρ ∧ IsPeriodAdmissible B₃ ρ :=
  ⟨h₁.of_tower ι₁₂ hι₁₂, (h₁.of_tower ι₁₂ hι₁₂).of_tower ι₂₃ hι₂₃⟩
/-- **Restriction to Subgroups**: $B$-admissibility persists on every subgroup $H \le G$. -/
theorem isPeriodAdmissible_restrict_subgroup {ρ : Representation F G V} (H : Subgroup G)
    (hρ : IsPeriodAdmissible B ρ) : IsPeriodAdmissible B (ρ.comp H.subtype) := by
  have _ : FiniteDimensional F V := hρ.1; rw [isPeriodAdmissible_iff_bijective_comparisonMap]
  refine ⟨injective_fontaineComparisonMap B (ρ.comp H.subtype), fun z ↦ ?_⟩
  obtain ⟨t, rfl⟩ := ((isPeriodAdmissible_iff_bijective_comparisonMap B ρ).mp hρ).2 z
  rw [← LinearMap.mem_range]
  refine TensorProduct.inductionOn t
    (fun b d ↦ ⟨b ⊗ₜ[periodFixedField H F B] ⟨d.1, (mem_fontaineDieudonne_iff B).mpr fun h ↦
      (mem_fontaineDieudonne_iff B).mp d.2 h.1⟩, rfl⟩)
    (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
end TannakianClosure

/-! ### 2. Graded $B_{\mathrm{HT}}$ Period Algebra, Hodge--Tate Weights, and DVR Specialization -/

section HodgeTateDefs
variable {G F C V : Type*} [Group G] [Field F] [Field C] [Algebra F C]
  [AddCommGroup V] [Module F V]
/-- Embedding of an $F^\times$-valued character $\chi$ into $C^\times$. -/
def charToPeriodUnits (χ : G →* Fˣ) : G →* Cˣ := (Units.map (algebraMap F C).toMonoidHom).comp χ
/-- Coercion of `charToPeriodUnits` to the period field. -/
@[simp, grind =]
theorem coe_charToPeriodUnits (χ : G →* Fˣ) (g : G) :
    ((charToPeriodUnits (C := C) χ g : Cˣ) : C) = algebraMap F C (χ g : F) := by rfl
private lemma coe_charToPeriodUnits_zpow (χ : G →* Fˣ) (g : G) (n : ℤ) :
    ((charToPeriodUnits (C := C) χ g ^ n : Cˣ) : C) = algebraMap F C ((χ g ^ n : Fˣ) : F) := by
  rw [Units.val_zpow_eq_zpow_val, coe_charToPeriodUnits, ← map_zpow₀, Units.val_zpow_eq_zpow_val]
variable (C V) in
/-- Degree-$n$ Laurent projection $(B_{\mathrm{HT}}(C) \otimes_F V) \to_F (C \otimes_F V)$. -/
def bhtCoeffTensor (n : ℤ) : (BHT C ⊗[F] V) →ₗ[F] (C ⊗[F] V) :=
  TensorProduct.map ((bhtCoeffProj C n).restrictScalars F) LinearMap.id
variable (C V) in
/-- Degree-$n$ monomial inclusion $c \otimes v \mapsto (c t^n) \otimes v$. -/
def bhtMulTTensor (n : ℤ) : (C ⊗[F] V) →ₗ[F] (BHT C ⊗[F] V) :=
  TensorProduct.map
    { toFun c := LaurentPolynomial.C c * LaurentPolynomial.T n
      map_add' _ _ := by rw [map_add, add_mul]
      map_smul' _ _ := by
        simp only [RingHom.id_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply F C (BHT C),
          ← LaurentPolynomial.C_eq_algebraMap, map_mul, mul_assoc] } LinearMap.id
/-- Minkowski sum of integer weight multisets: $\{i + j \mid i \in W_1,\, j \in W_2\}$. -/
@[expose] def weightMinkowskiSum (W₁ W₂ : Multiset ℤ) : Multiset ℤ :=
  W₁.bind fun i ↦ W₂.map (i + ·)
/-- Cardinality of the Minkowski sum of two weight multisets. -/
theorem card_weightMinkowskiSum (W₁ W₂ : Multiset ℤ) :
    (weightMinkowskiSum W₁ W₂).card = W₁.card * W₂.card := by
  simp [weightMinkowskiSum, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
/-- Conjugate-self-dual weight pairing $H(\bar{\tau}) = w - H(\tau)$ across embeddings. -/
@[expose] def IsConjSelfDualWeightFamily {ι : Type*} (conj : ι → ι) (w : ℤ)
    (H : ι → Multiset ℤ) : Prop := ∀ τ : ι, H (conj τ) = (H τ).map (fun i ↦ w - i)
variable [MulSemiringAction G C]
variable (G F C) in
/-- **Tate--Sen Vanishing Hypothesis**: $C(\chi^i)^G = 0$ for every nonzero integer $i \neq 0$. -/
@[expose] def IsTateVanishing (χ : G →* Fˣ) : Prop :=
  ∀ i : ℤ, i ≠ 0 → ∀ c : C, (∀ g : G, g • c = algebraMap F C ((χ g ^ i : Fˣ) : F) * c) → c = 0
variable (C) in
/-- Matrix formulation of a $C$-Hodge--Tate basis. -/
@[expose] def HasMatrixHodgeTateBasis {n : ℕ} (χ : G →* Fˣ) (ρ : G →* GL (Fin n) F)
    (w : Fin n → ℤ) : Prop :=
  ∃ P : GL (Fin n) C, ∀ (g : G) (i k : Fin n),
    ∑ j : Fin n, algebraMap F C ((ρ g : Matrix (Fin n) (Fin n) F) i j) * (g • P.val j k) =
      P.val i k * algebraMap F C ((χ g ^ w k : Fˣ) : F)
variable [SMulCommClass G F C]
variable (C) in
/-- Weight-$i$ Hodge--Tate eigenspace $\{z \in C \otimes_F V \mid g \cdot z = \chi(g)^i z\}$. -/
def hodgeTateWeightSpace (χ : G →* Fˣ) (ρ : Representation F G V) (i : ℤ) :
    Submodule (periodFixedField G F C) (C ⊗[F] V) where
  carrier := {z | ∀ g : G, periodDiagLin C ρ g z = algebraMap F C ((χ g ^ i : Fˣ) : F) • z}
  zero_mem' _ := by rw [map_zero, smul_zero]
  add_mem' hx hy g := by rw [map_add, hx g, hy g, smul_add]
  smul_mem' c {z} hz g := by
    change periodDiagLin C ρ g ((c : C) • z) = algebraMap F C ((χ g ^ i : Fˣ) : F) • ((c : C) • z)
    rw [periodDiagLin_smul, (mem_periodFixedField_iff G F C).mp c.2 g, hz g, smul_smul, mul_comm,
      ← smul_smul]
variable (C) in
private def bhtTwistLin (χ : G →* Fˣ) (g : G) : BHT C →ₗ[F] BHT C where
  toFun := bhtTwistHom (charToPeriodUnits (C := C) χ) g
  map_add' := map_add _
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply F C (BHT C),
      ← LaurentPolynomial.C_eq_algebraMap, map_mul, bhtTwistHom_C, smul_algebraMap_period]
variable (C) in
/-- Diagonal $G$-action on $B_{\mathrm{HT}}(C) \otimes_F V$ twisted by $\chi$. -/
def bhtDiagLin (χ : G →* Fˣ) (ρ : Representation F G V) (g : G) :
    (BHT C ⊗[F] V) →ₗ[F] (BHT C ⊗[F] V) := TensorProduct.map (bhtTwistLin C χ g) (ρ g)
variable (C) in
/-- Action of `bhtDiagLin` on a pure tensor. -/
@[simp, grind =]
theorem bhtDiagLin_tmul (χ : G →* Fˣ) (ρ : Representation F G V) (g : G) (f : BHT C) (v : V) :
    bhtDiagLin C χ ρ g (f ⊗ₜ[F] v) =
      bhtTwistHom (charToPeriodUnits (C := C) χ) g f ⊗ₜ[F] ρ g v := by rfl
variable (C) in
/-- The $B_{\mathrm{HT}}$-Dieudonné invariant module $(B_{\mathrm{HT}}(C) \otimes_F V)^G$. -/
def bhtDieudonne (χ : G →* Fˣ) (ρ : Representation F G V) : Submodule F (BHT C ⊗[F] V) where
  carrier := {z | ∀ g : G, bhtDiagLin C χ ρ g z = z}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' _ _ hz g := by rw [map_smul, hz g]
variable (C) in
/-- $C$-Hodge--Tate decomposition of $\rho$ with labeled Hodge--Tate weight multiset $W$. -/
@[expose] def HasHodgeTateWeights (χ : G →* Fˣ) (ρ : Representation F G V) (W : Multiset ℤ) :
    Prop :=
  FiniteDimensional F V ∧
    ∃ (w : Fin W.card → ℤ) (b : Module.Basis (Fin W.card) C (C ⊗[F] V)),
      (List.ofFn w : Multiset ℤ) = W ∧ ∀ k, b k ∈ hodgeTateWeightSpace C χ ρ (w k)
end HodgeTateDefs

section HodgeTateTheory
variable {G F C : Type*} [Group G] [Field F] [Field C] [Algebra F C]
  [MulSemiringAction G C] [SMulCommClass G F C]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module F V]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- Membership characterization for `hodgeTateWeightSpace`. -/
theorem mem_hodgeTateWeightSpace_iff (χ : G →* Fˣ) (ρ : Representation F G V) (i : ℤ)
    (z : C ⊗[F] V) : z ∈ hodgeTateWeightSpace C χ ρ i ↔
      ∀ g : G, periodDiagLin C ρ g z = algebraMap F C ((χ g ^ i : Fˣ) : F) • z := by rfl
/-- Membership characterization for `bhtDieudonne`. -/
theorem mem_bhtDieudonne_iff (χ : G →* Fˣ) (ρ : Representation F G V) (z : BHT C ⊗[F] V) :
    z ∈ bhtDieudonne C χ ρ ↔ ∀ g : G, bhtDiagLin C χ ρ g z = z := by rfl
private lemma bhtCoeffTensor_bhtDiagLin (χ : G →* Fˣ) (ρ : Representation F G V) (n : ℤ) (g : G)
    (z : BHT C ⊗[F] V) :
    bhtCoeffTensor C V n (bhtDiagLin C χ ρ g z) =
      algebraMap F C ((χ g ^ n : Fˣ) : F) • periodDiagLin C ρ g (bhtCoeffTensor C V n z) :=
  TensorProduct.inductionOn z
    (fun f v ↦ by
      change (bhtTwistHom (charToPeriodUnits (C := C) χ) g f).coeff n ⊗ₜ[F] ρ g v =
        algebraMap F C ((χ g ^ n : Fˣ) : F) • ((g • f.coeff n) ⊗ₜ[F] ρ g v)
      rw [coeff_bhtTwistHom, coe_charToPeriodUnits_zpow, TensorProduct.smul_tmul', smul_eq_mul,
        mul_comm])
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, smul_add, hx, hy])

/-- Degree-$(-i)$ Laurent projection sends $D_{B_{\mathrm{HT}}}(\rho)$ into weight $i$. -/
theorem bhtCoeffTensor_mem_hodgeTateWeightSpace {χ : G →* Fˣ} {ρ : Representation F G V}
    {z : BHT C ⊗[F] V} (hz : z ∈ bhtDieudonne C χ ρ) (i : ℤ) :
    bhtCoeffTensor C V (-i) z ∈ hodgeTateWeightSpace C χ ρ i := by
  rw [mem_hodgeTateWeightSpace_iff]; intro g
  have h1 := congrArg (bhtCoeffTensor C V (-i)) ((mem_bhtDieudonne_iff χ ρ z).mp hz g)
  rw [bhtCoeffTensor_bhtDiagLin] at h1
  have h2 := congrArg (algebraMap F C ((χ g ^ i : Fˣ) : F) • ·) h1
  rwa [smul_smul, ← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, map_one, one_smul] at h2
/-- Weight-$i$ eigenspace elements embed into $D_{B_{\mathrm{HT}}}(\rho)$ via $t^{-i}$. -/
theorem bhtMulTTensor_mem_bhtDieudonne_iff (χ : G →* Fˣ) (ρ : Representation F G V) (i : ℤ)
    (z : C ⊗[F] V) :
    bhtMulTTensor C V (-i) z ∈ bhtDieudonne C χ ρ ↔ z ∈ hodgeTateWeightSpace C χ ρ i := by
  have hret : ∀ w, bhtCoeffTensor C V (-i) (bhtMulTTensor C V (-i) w) = w := fun w ↦
    TensorProduct.inductionOn w (fun c v ↦ by
      change (LaurentPolynomial.C c * LaurentPolynomial.T (-i)).coeff (-i) ⊗ₜ[F] v = c ⊗ₜ[F] v
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact congrArg (· ⊗ₜ[F] v) (Finsupp.single_eq_same))
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
  refine ⟨fun h ↦ hret z ▸ bhtCoeffTensor_mem_hodgeTateWeightSpace h i, fun hz ↦ ?_⟩
  rw [mem_bhtDieudonne_iff]; intro g
  have hcomm : ∀ w, bhtDiagLin C χ ρ g (bhtMulTTensor C V (-i) w) =
      bhtMulTTensor C V (-i) (algebraMap F C ((χ g ^ (-i) : Fˣ) : F) • periodDiagLin C ρ g w) :=
    fun w ↦ TensorProduct.inductionOn w (fun c v ↦ by
      change bhtTwistHom (charToPeriodUnits (C := C) χ) g
          (LaurentPolynomial.C c * LaurentPolynomial.T (-i)) ⊗ₜ[F] ρ g v =
        (LaurentPolynomial.C (algebraMap F C ((χ g ^ (-i) : Fˣ) : F) * (g • c)) *
          LaurentPolynomial.T (-i)) ⊗ₜ[F] ρ g v
      rw [map_mul, bhtTwistHom_C, bhtTwistHom_T, coe_charToPeriodUnits_zpow, ← mul_assoc,
        ← map_mul, mul_comm (g • c)])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, smul_add, map_add, hx, hy])
  rw [hcomm z, (mem_hodgeTateWeightSpace_iff χ ρ i z).mp hz g, smul_smul, ← map_mul,
    ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one, one_smul]
/-- **Multiplicity-Dimension Identity**: $W.\mathrm{count}(i) = \dim_{C^G} D_{\mathrm{HT}}^i$. -/
theorem count_eq_finrank_hodgeTateWeightSpace {χ : G →* Fˣ} (hTate : IsTateVanishing G F C χ)
    {ρ : Representation F G V} {W : Multiset ℤ} (hHT : HasHodgeTateWeights C χ ρ W) (i : ℤ) :
    W.count i = Module.finrank (periodFixedField G F C) (hodgeTateWeightSpace C χ ρ i) := by
  classical
  let E := periodFixedField G F C; have _ : FiniteDimensional F V := hHT.1
  obtain ⟨w, b, hwW, hmem⟩ := hHT.2; let S := {k : Fin W.card // w k = i}
  let vS : S → hodgeTateWeightSpace C χ ρ i :=
    fun k ↦ ⟨b k.1, by rcases k with ⟨k, rfl⟩; exact hmem k⟩
  have hli : LinearIndependent E vS := (linearIndependent_iff_submodule _ _).mpr fun c hc k ↦ by
    have h1 := congrArg Subtype.val hc; rw [ZeroMemClass.coe_zero, Submodule.coe_sum] at h1
    exact Subtype.ext (Fintype.linearIndependent_iff.mp
      (b.linearIndependent.comp Subtype.val Subtype.val_injective) (fun a ↦ (c a : C)) h1 k)
  have hspan : Submodule.span E (Set.range vS) = ⊤ := top_unique fun x _ ↦ by
    have hcoeff : ∀ k g, g • b.repr x.1 k =
        algebraMap F C ((χ g ^ (i - w k) : Fˣ) : F) * b.repr x.1 k := fun k g ↦ by
      have hact := congrArg (fun z ↦ b.repr z k) ((mem_hodgeTateWeightSpace_iff χ ρ i x.1).mp x.2 g)
      conv_lhs at hact => rw [← b.sum_repr x.1, map_sum]
      rw [map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, finsupp_sum_apply] at hact
      have hterm : ∀ j, b.repr (periodDiagLin C ρ g (b.repr x.1 j • b j)) k =
          if j = k then (g • b.repr x.1 j) * algebraMap F C ((χ g ^ (w j) : Fˣ) : F) else 0 :=
        fun j ↦ by
          rw [periodDiagLin_smul, (mem_hodgeTateWeightSpace_iff χ ρ (w j) (b j)).mp (hmem j) g,
            smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_apply]; by_cases hjk : j = k <;> simp [hjk, mul_comm]
      simp_rw [hterm] at hact; rw [Finset.sum_ite_eq'] at hact
      simp only [Finset.mem_univ, ↓reduceIte] at hact
      have h2 := congrArg (· * algebraMap F C ((χ g ^ (-w k) : Fˣ) : F)) hact
      rwa [mul_assoc, ← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, map_one, mul_one, mul_right_comm, ← map_mul, ← Units.val_mul,
        ← _root_.zpow_add, ← sub_eq_add_neg] at h2
    have hsum : x = ∑ k : S, (⟨b.repr x.1 k.1, (mem_periodFixedField_iff G F C).mpr fun g ↦ by
        rw [hcoeff k.1 g, k.2, sub_self, zpow_zero, Units.val_one, map_one, one_mul]⟩ : E) •
        vS k := by
      apply Subtype.ext; rw [Submodule.coe_sum]; conv_lhs => rw [← b.sum_repr x.1]
      exact ((Finset.sum_subset (Finset.filter_subset (fun k ↦ w k = i) Finset.univ) fun k _ hk ↦ by
        rw [hTate (i - w k) (sub_ne_zero.mpr fun h ↦ hk (Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, h.symm⟩)) (b.repr x.1 k) (hcoeff k), zero_smul]).symm).trans
        (sum_subtype_eq_filter (fun k ↦ w k = i) (fun k ↦ b.repr x.1 k • b k)).symm
    rw [hsum]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)]; conv_lhs => rw [← hwW]
  rw [Multiset.coe_count, List.count_eq_countP, List.countP_ofFn, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun _ ↦ by simp [beq_iff_eq])
/-- **Uniqueness of Labeled Hodge--Tate Weights** under Tate--Sen vanishing. -/
theorem unique_hodgeTateWeights {χ : G →* Fˣ} (hTate : IsTateVanishing G F C χ)
    {ρ : Representation F G V} {W₁ W₂ : Multiset ℤ}
    (h₁ : HasHodgeTateWeights C χ ρ W₁) (h₂ : HasHodgeTateWeights C χ ρ W₂) : W₁ = W₂ :=
  Multiset.ext.mpr fun i ↦ (count_eq_finrank_hodgeTateWeightSpace hTate h₁ i).trans
    (count_eq_finrank_hodgeTateWeightSpace hTate h₂ i).symm

private lemma ofFn_eq_univ_map {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f : Multiset α) = Finset.univ.val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
private lemma univ_map_equiv {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  rw [← Multiset.map_map, show Finset.univ.val.map e = (Finset.univ : Finset β).val from
    congrArg Finset.val (Finset.map_univ_equiv e)]
private lemma univ_map_sum {α β γ : Type*} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) :
    Finset.univ.val.map (Sum.elim f g) = Finset.univ.val.map f + Finset.univ.val.map g := by
  rw [show (Finset.univ : Finset (α ⊕ β)).val =
    Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr from rfl,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl
private lemma univ_map_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    Finset.univ.val.map (fun p : α × β ↦ f p.1 + g p.2) =
      weightMinkowskiSum (Finset.univ.val.map f) (Finset.univ.val.map g) := by
  change ((Finset.univ : Finset α).val.bind fun a ↦
    (Finset.univ : Finset β).val.map (Prod.mk a)).map (fun p ↦ f p.1 + g p.2) = _
  rw [Multiset.map_bind, weightMinkowskiSum, Multiset.bind_map]
  congr 1; ext a; rw [Multiset.map_map, Multiset.map_map]; rfl
private lemma hasHodgeTateWeights_of_basis [FiniteDimensional F V] {χ : G →* Fˣ}
    {ρ : Representation F G V} {ι : Type*} [Fintype ι] (w : ι → ℤ)
    (b : Module.Basis ι C (C ⊗[F] V)) (hmem : ∀ k, b k ∈ hodgeTateWeightSpace C χ ρ (w k)) :
    HasHodgeTateWeights C χ ρ (Finset.univ.val.map w) := by
  have hcard : (Finset.univ.val.map w).card = Fintype.card ι := by simp [Finset.card_univ]
  let e : Fin (Finset.univ.val.map w).card ≃ ι := (finCongr hcard).trans (Fintype.equivFin ι).symm
  refine ⟨inferInstance, w ∘ e, b.reindex e.symm, ?_, fun k ↦ by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]; exact hmem (e k)⟩
  rw [ofFn_eq_univ_map, univ_map_equiv]
private lemma hasHodgeTateWeights_of_equiv {χ : G →* Fˣ} {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (e : ρ₁.Equiv ρ₂) {W : Multiset ℤ}
    (h₁ : HasHodgeTateWeights C χ ρ₁ W) : HasHodgeTateWeights C χ ρ₂ W := by
  have _ : FiniteDimensional F V₁ := h₁.1; obtain ⟨w, b, hwW, hmem⟩ := h₁.2
  refine ⟨Module.Finite.equiv e.toLinearEquiv, w,
    b.map (LinearEquiv.baseChange F C V₁ V₂ e.toLinearEquiv), hwW, fun k ↦
      (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦ ?_⟩
  rw [Module.Basis.map_apply]
  change periodDiagLin C ρ₂ g (LinearMap.baseChange C e.toIntertwiningMap.toLinearMap (b k)) =
    algebraMap F C ((χ g ^ w k : Fˣ) : F) •
      LinearMap.baseChange C e.toIntertwiningMap.toLinearMap (b k)
  rw [periodDiagLin_baseChange e.toIntertwiningMap g (b k),
    (mem_hodgeTateWeightSpace_iff χ ρ₁ (w k) (b k)).mp (hmem k) g, map_smul]
/-- Hodge--Tate weights are invariant under representation equivalence. -/
theorem hasHodgeTateWeights_iff_of_equiv {χ : G →* Fˣ} {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (e : ρ₁.Equiv ρ₂) (W : Multiset ℤ) :
    HasHodgeTateWeights C χ ρ₁ W ↔ HasHodgeTateWeights C χ ρ₂ W :=
  ⟨hasHodgeTateWeights_of_equiv e, hasHodgeTateWeights_of_equiv e.symm⟩
/-- Trivial representations have all Hodge--Tate weights equal to $0$. -/
theorem hasHodgeTateWeights_trivial [FiniteDimensional F V] (χ : G →* Fˣ) :
    HasHodgeTateWeights C χ (1 : Representation F G V)
      (Multiset.replicate (Module.finrank F V) 0) := by
  simpa [Finset.card_univ] using hasHodgeTateWeights_of_basis (C := C) (χ := χ)
    (ρ := (1 : Representation F G V)) (fun _ ↦ 0) ((Module.finBasis F V).baseChange C) fun k ↦
      (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦ by
        rw [Module.Basis.baseChange_apply, periodDiagLin_tmul]; simp
private lemma hasHodgeTateWeights_charTwist_shift {χ ψ : G →* Fˣ} {ρ : Representation F G V}
    {W : Multiset ℤ} (hHT : HasHodgeTateWeights C χ ρ W) (u : Cˣ) (m : ℤ)
    (hu : ∀ g : G, g • (u : C) =
      algebraMap F C ((ψ g)⁻¹ : F) * algebraMap F C ((χ g ^ m : Fˣ) : F) * (u : C)) :
    HasHodgeTateWeights C χ (Representation.charTwist ψ ρ) (W.map (· + m)) := by
  have _ : FiniteDimensional F V := hHT.1; obtain ⟨w, b, hwW, hmem⟩ := hHT.2
  let eU : (C ⊗[F] V) ≃ₗ[C] (C ⊗[F] V) :=
    LinearEquiv.ofLinearMap ((u : C) • LinearMap.id) (((u⁻¹ : Cˣ) : C) • LinearMap.id)
      (LinearMap.ext fun _ ↦ by simp [smul_smul]) (LinearMap.ext fun _ ↦ by simp [smul_smul])
  have h := hasHodgeTateWeights_of_basis (C := C) (χ := χ) (ρ := Representation.charTwist ψ ρ)
    (fun k ↦ w k + m) (b.map eU) fun k ↦ (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦ by
      rw [Module.Basis.map_apply]
      change periodDiagLin C (Representation.charTwist ψ ρ) g ((u : C) • b k) =
        algebraMap F C ((χ g ^ (w k + m) : Fˣ) : F) • ((u : C) • b k)
      rw [periodDiagLin_charTwist, periodDiagLin_smul, hu g,
        (mem_hodgeTateWeightSpace_iff χ ρ _ _).mp (hmem k) g, smul_smul, smul_smul, smul_smul]
      congr 1; rw [← mul_assoc (algebraMap F C (ψ g : F)), ← mul_assoc (algebraMap F C (ψ g : F)),
        ← map_mul, mul_inv_cancel₀ (ψ g).ne_zero, map_one, one_mul, mul_right_comm, ← map_mul,
        ← Units.val_mul, ← _root_.zpow_add, add_comm m]
  rwa [← hwW, ofFn_eq_univ_map, Multiset.map_map]
/-- Twisting by a character with a $C^\times$-period unit preserves Hodge--Tate weights. -/
theorem hasHodgeTateWeights_charTwist_of_unit {χ ψ : G →* Fˣ} {ρ : Representation F G V}
    {W : Multiset ℤ} (hHT : HasHodgeTateWeights C χ ρ W) (u : Cˣ)
    (hu : ∀ g : G, g • (u : C) = algebraMap F C ((ψ g)⁻¹ : F) * (u : C)) :
    HasHodgeTateWeights C χ (Representation.charTwist ψ ρ) W := by
  simpa using hasHodgeTateWeights_charTwist_shift hHT u 0 fun g ↦ by simpa using hu g
/-- **Cyclotomic Twist Shift Law**: $W(\rho \otimes \chi^m) = W(\rho) + m$. -/
theorem hasHodgeTateWeights_cyclotomicTwist {χ : G →* Fˣ} {ρ : Representation F G V}
    {W : Multiset ℤ} (hHT : HasHodgeTateWeights C χ ρ W) (m : ℤ) :
    HasHodgeTateWeights C χ (Representation.charTwist (χ ^ m) ρ) (W.map (· + m)) :=
  hasHodgeTateWeights_charTwist_shift hHT 1 m fun g ↦ by
    have h1 : (((χ ^ m) g : Fˣ) : F)⁻¹ * ((χ g ^ m : Fˣ) : F) = 1 := by
      rw [show ((χ ^ m) g : Fˣ) = χ g ^ m by simp, inv_mul_cancel₀ (χ g ^ m).ne_zero]
    simp only [Units.val_one, smul_one, mul_one, ← map_mul, h1, map_one]
/-- Rank-$1$ cyclotomic power $\chi^k$ has Hodge--Tate weight multiset $\{k\}$. -/
theorem hasHodgeTateWeights_cyclotomicPow (χ : G →* Fˣ) (k : ℤ) :
    HasHodgeTateWeights C χ (Representation.ofLinearCharacter (χ ^ k)) {k} := by
  rw [ofLinearCharacter_eq_charTwist_one]; simpa [Module.finrank_self] using
    hasHodgeTateWeights_cyclotomicTwist (hasHodgeTateWeights_trivial (C := C) (V := F) χ) k
/-- **Direct Sum Weight Additivity**: $W(\rho_1 \oplus \rho_2) = W(\rho_1) + W(\rho_2)$. -/
theorem hasHodgeTateWeights_prod {χ : G →* Fˣ} {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {W₁ W₂ : Multiset ℤ}
    (h₁ : HasHodgeTateWeights C χ ρ₁ W₁) (h₂ : HasHodgeTateWeights C χ ρ₂ W₂) :
    HasHodgeTateWeights C χ (ρ₁.prod ρ₂) (W₁ + W₂) := by
  have _ : FiniteDimensional F V₁ := h₁.1; have _ : FiniteDimensional F V₂ := h₂.1
  obtain ⟨w₁, b₁, hw₁, hm₁⟩ := h₁.2; obtain ⟨w₂, b₂, hw₂, hm₂⟩ := h₂.2
  let eP := TensorProduct.prodRight F C C V₁ V₂
  have h := hasHodgeTateWeights_of_basis (C := C) (χ := χ) (ρ := ρ₁.prod ρ₂) (Sum.elim w₁ w₂)
    ((b₁.prod b₂).map eP.symm) fun k ↦ (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦
      eP.injective <| by
        rw [periodDiagLin_prodRight, map_smul, Module.Basis.map_apply, eP.apply_symm_apply]
        rcases k with i | j
        · simp only [Sum.elim_inl, Module.Basis.prod_apply]
          exact Prod.ext ((mem_hodgeTateWeightSpace_iff χ ρ₁ _ _).mp (hm₁ i) g) (by simp)
        · simp only [Sum.elim_inr, Module.Basis.prod_apply]
          exact Prod.ext (by simp) ((mem_hodgeTateWeightSpace_iff χ ρ₂ _ _).mp (hm₂ j) g)
  rwa [univ_map_sum, ← ofFn_eq_univ_map, ← ofFn_eq_univ_map, hw₁, hw₂] at h
/-- **Dual Weight Negation Law**: $W(\rho^*) = -W(\rho)$. -/
theorem hasHodgeTateWeights_dual {χ : G →* Fˣ} {ρ : Representation F G V} {W : Multiset ℤ}
    (hHT : HasHodgeTateWeights C χ ρ W) :
    HasHodgeTateWeights C χ ρ.dual (W.map Neg.neg) := by
  have _ : FiniteDimensional F V := hHT.1; obtain ⟨w, b, hwW, hmem⟩ := hHT.2
  let eEval := LinearEquiv.ofBijective (periodEvalPairing (F := F) C V)
    (periodEvalPairing_bijective (F := F) (B := C))
  have h := hasHodgeTateWeights_of_basis (C := C) (χ := χ) (ρ := ρ.dual) (fun k ↦ -w k)
    (b.dualBasis.map eEval.symm) fun k ↦ (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦
      eEval.injective <| b.ext fun j ↦ by
        rw [Module.Basis.map_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          eEval.apply_symm_apply]
        have hinv : b j = algebraMap F C ((χ g ^ (-w j) : Fˣ) : F) • periodDiagLin C ρ g (b j) := by
          rw [(mem_hodgeTateWeightSpace_iff χ ρ (w j) (b j)).mp (hmem j) g, smul_smul, ← map_mul,
            ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one,
            one_smul]
        change periodEvalPairing (F := F) C V
            (periodDiagLin C ρ.dual g (eEval.symm (b.dualBasis k))) (b j) = _
        conv_lhs => rw [hinv, map_smul, smul_eq_mul, periodEvalPairing_periodDiagLin]
        change algebraMap F C ((χ g ^ (-w j) : Fˣ) : F) *
            (g • eEval (eEval.symm (b.dualBasis k)) (b j)) = _
        rw [eEval.apply_symm_apply]; by_cases hkj : k = j <;> simp [hkj]
  rwa [← hwW, ofFn_eq_univ_map, Multiset.map_map]
/-- **Tensor Product Weight Minkowski Sum Law**. -/
theorem hasHodgeTateWeights_tprod {χ : G →* Fˣ} {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {W₁ W₂ : Multiset ℤ}
    (h₁ : HasHodgeTateWeights C χ ρ₁ W₁) (h₂ : HasHodgeTateWeights C χ ρ₂ W₂) :
    HasHodgeTateWeights C χ (ρ₁.tprod ρ₂) (weightMinkowskiSum W₁ W₂) := by
  have _ : FiniteDimensional F V₁ := h₁.1; have _ : FiniteDimensional F V₂ := h₂.1
  obtain ⟨w₁, b₁, hw₁, hm₁⟩ := h₁.2; obtain ⟨w₂, b₂, hw₂, hm₂⟩ := h₂.2
  have h := hasHodgeTateWeights_of_basis (C := C) (χ := χ) (ρ := ρ₁.tprod ρ₂)
    (fun p ↦ w₁ p.1 + w₂ p.2)
    ((b₁.tensorProduct b₂).map (periodTensorBaseEquiv (F := F) (B := C) V₁ V₂)) fun p ↦
      (mem_hodgeTateWeightSpace_iff _ _ _ _).mpr fun g ↦ by
        rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply',
          periodDiagLin_periodTensorBaseEquiv,
          (mem_hodgeTateWeightSpace_iff χ ρ₁ _ _).mp (hm₁ p.1) g,
          (mem_hodgeTateWeightSpace_iff χ ρ₂ _ _).mp (hm₂ p.2) g, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, map_smul, map_smul, smul_smul, ← map_mul, ← Units.val_mul,
          ← _root_.zpow_add]
  rwa [univ_map_prod, ← ofFn_eq_univ_map, ← ofFn_eq_univ_map, hw₁, hw₂] at h
/-- Matrix characterization of `HasHodgeTateWeights` via `HasMatrixHodgeTateBasis`. -/
theorem hasHodgeTateWeights_glToRepresentation_iff_exists_matrixBasis {n : ℕ} (χ : G →* Fˣ)
    (ρ : G →* GL (Fin n) F) (W : Multiset ℤ) :
    HasHodgeTateWeights C χ (glToRepresentation ρ) W ↔
      ∃ w : Fin n → ℤ, (List.ofFn w : Multiset ℤ) = W ∧ HasMatrixHodgeTateBasis C χ ρ w := by
  let eC := (Pi.basisFun F (Fin n)).baseChange C
  refine ⟨fun hHT ↦ ?_, fun ⟨w, hwW, P, hP⟩ ↦ ?_⟩
  · obtain ⟨w, b, hwW, hmem⟩ := hHT.2
    have hcard : W.card = n := by
      have h1 := Module.finrank_eq_card_basis b; have h2 := Module.finrank_eq_card_basis eC
      rw [Fintype.card_fin] at h1 h2; omega
    let b' := b.reindex (finCongr hcard)
    let P : GL (Fin n) C := ⟨eC.toMatrix b', b'.toMatrix eC,
      eC.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip eC⟩
    refine ⟨w ∘ finCongr hcard.symm, by
      rw [ofFn_eq_univ_map, univ_map_equiv, ← ofFn_eq_univ_map, hwW], P, fun g i k ↦ ?_⟩
    have hact := congrArg (fun z ↦ eC.repr z i)
      ((mem_hodgeTateWeightSpace_iff χ _ _ _).mp (hmem (finCongr hcard.symm k)) g)
    rw [gl_baseChange_repr_periodDiagLin, map_smul, Finsupp.smul_apply, smul_eq_mul] at hact
    simpa only [P, Module.Basis.toMatrix_apply, b', Module.Basis.reindex_apply, finCongr_symm,
      Function.comp_apply, mul_comm (algebraMap F C _)] using hact
  · obtain ⟨b, hb⟩ := basis_of_gl_matrix eC P
    have hb' : ∀ k i, ((Pi.basisFun F (Fin n)).baseChange C).repr (b k) i = P.val i k := hb
    have h := hasHodgeTateWeights_of_basis (C := C) (χ := χ) (ρ := glToRepresentation ρ) w b
      fun k ↦ by
        rw [mem_hodgeTateWeightSpace_iff]; intro g; apply eC.repr.injective; apply Finsupp.ext
        intro i; rw [gl_baseChange_repr_periodDiagLin, map_smul, Finsupp.smul_apply, smul_eq_mul,
          hb']
        simpa only [hb', mul_comm (P.val _ _)] using hP g i k
    rwa [← ofFn_eq_univ_map, hwW] at h

/-- **DVR-to-Hodge--Tate Specialization** ($B_{\mathrm{dR}} \Rightarrow B_{\mathrm{HT}}$). -/
theorem hasHodgeTateWeights_of_dvr_adapted_period {D L : Type*} [CommRing D] [Algebra F D]
    [MulSemiringAction G D] [Field L] [Algebra F L] [Algebra D L] [IsFractionRing D L]
    [IsScalarTower F D L] [MulSemiringAction G L] [SMulCommClass G F L]
    {n : ℕ} {χ : G →* Fˣ} (hcompat : ∀ (g : G) (x : D),
      g • algebraMap D L x = algebraMap D L (g • x))
    (t : D) (ht : t ≠ 0) (hgt : ∀ g : G, g • t = algebraMap F D (χ g : F) * t)
    (φ : D →ₐ[F] C) (hφ_eq : ∀ (g : G) (x : D), φ (g • x) = g • φ x)
    (ρ : G →* GL (Fin n) F) (Q : GL (Fin n) D) (w : Fin n → ℤ)
    (hQ : ∀ (g : G) (i k : Fin n),
      ∑ j : Fin n, algebraMap F D ((ρ g : Matrix (Fin n) (Fin n) F) i j) * (g • Q.val j k) =
        Q.val i k * algebraMap F D ((χ g ^ w k : Fˣ) : F)) :
    IsPeriodAdmissible L (glToRepresentation ρ) ∧
      HasHodgeTateWeights C χ (glToRepresentation ρ) (List.ofFn w : Multiset ℤ) := by
  let tU : Lˣ := Units.mk0 (algebraMap D L t)
    (((IsFractionRing.injective D L).ne_iff' (map_zero _)).mpr ht)
  let diagT : GL (Fin n) L := diagGL fun k ↦ tU ^ (-w k)
  have hgtU := smul_unit_zpow χ tU fun g ↦ by
    change g • algebraMap D L t = algebraMap F L (χ g : F) * algebraMap D L t
    rw [hcompat, hgt, map_mul, IsScalarTower.algebraMap_apply F D L]
  refine ⟨(isPeriodAdmissible_iff_hasPeriodMatrix (B := L) ρ).mpr
    ⟨Matrix.GeneralLinearGroup.map (algebraMap D L) Q * diagT, fun g ↦ Units.ext <|
      Matrix.ext fun i k ↦ ?_⟩,
    (hasHodgeTateWeights_glToRepresentation_iff_exists_matrixBasis χ ρ _).mpr
      ⟨w, rfl, Matrix.GeneralLinearGroup.map φ.toRingHom Q, fun g i k ↦ by
        have hφQ := congrArg φ (hQ g i k)
        simp only [map_sum, map_mul, hφ_eq, AlgHom.commutes] at hφQ; exact hφQ⟩⟩
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.val_map_apply,
    Matrix.map_apply, MulSemiringAction.toRingHom_apply, diagT, diagGL, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_mul', hgtU, hcompat]
  have hQk := congrArg (algebraMap D L) (hQ g i k)
  simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply F D L] at hQk
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul, hQk,
    mul_assoc (algebraMap D L _), ← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, map_one, mul_one]

/-! ### 3. Endoscopic Hodge--Tate Closure and Conjugate-Self-Dual Weight Pairing -/

/-- **Endoscopic Hodge--Tate Weight Closure**: `endoscopicGaloisRep` adds shifted weights. -/
theorem hasHodgeTateWeights_endoscopicGaloisRep {n₁ n₂ : ℕ} {χ ψ₁ ψ₂ : G →* Fˣ}
    {ρ₁ : G →* GL (Fin n₁) F} {ρ₂ : G →* GL (Fin n₂) F} {W₁ W₂ : Multiset ℤ}
    (h₁ : HasHodgeTateWeights C χ (glToRepresentation ρ₁) W₁)
    (h₂ : HasHodgeTateWeights C χ (glToRepresentation ρ₂) W₂) (u₁ u₂ : Cˣ) (m₁ m₂ : ℤ)
    (hu₁ : ∀ g, g • (u₁ : C) =
      algebraMap F C ((ψ₁ g)⁻¹ : F) * algebraMap F C ((χ g ^ m₁ : Fˣ) : F) * (u₁ : C))
    (hu₂ : ∀ g, g • (u₂ : C) =
      algebraMap F C ((ψ₂ g)⁻¹ : F) * algebraMap F C ((χ g ^ m₂ : Fˣ) : F) * (u₂ : C)) :
    HasHodgeTateWeights C χ (glToRepresentation (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂))
      (W₁.map (· + m₁) + W₂.map (· + m₂)) := by
  rw [endoscopicGaloisRep_eq_directSum,
    hasHodgeTateWeights_iff_of_equiv (glToRepresentationDirectSumEquiv _ _),
    glToRepresentation_twistGLRep, glToRepresentation_twistGLRep]
  exact hasHodgeTateWeights_prod (hasHodgeTateWeights_charTwist_shift h₁ u₁ m₁ hu₁)
    (hasHodgeTateWeights_charTwist_shift h₂ u₂ m₂ hu₂)
/-- Direct sum preservation of conjugate-self-dual weight symmetry with matched center $w$. -/
theorem isConjSelfDualWeightFamily_add {ι : Type*} {conj : ι → ι} {w : ℤ}
    {H₁ H₂ : ι → Multiset ℤ} (h₁ : IsConjSelfDualWeightFamily conj w H₁)
    (h₂ : IsConjSelfDualWeightFamily conj w H₂) :
    IsConjSelfDualWeightFamily conj w (fun τ ↦ H₁ τ + H₂ τ) := fun τ ↦ by
  dsimp only; rw [h₁ τ, h₂ τ, Multiset.map_add]
/-- Endoscopic shift-and-sum preservation of conjugate-self-dual weight symmetry. -/
theorem isConjSelfDualWeightFamily_endoscopic {ι : Type*} {conj : ι → ι} {w w₁ w₂ m₁ m₂ : ℤ}
    {H₁ H₂ : ι → Multiset ℤ} (h₁ : IsConjSelfDualWeightFamily conj w₁ H₁)
    (h₂ : IsConjSelfDualWeightFamily conj w₂ H₂) (hw₁ : w₁ + 2 * m₁ = w) (hw₂ : w₂ + 2 * m₂ = w) :
    IsConjSelfDualWeightFamily conj w (fun τ ↦ (H₁ τ).map (· + m₁) + (H₂ τ).map (· + m₂)) :=
  fun τ ↦ by
    dsimp only; rw [h₁ τ, h₂ τ, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Multiset.map_map, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun i _ ↦ by dsimp; omega
/-- Bridge from `ConjSelfDualWeight` to `IsConjSelfDualWeightFamily`. -/
theorem isConjSelfDualWeightFamily_of_conjSelfDualWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ}
    (hcsd : PaperLib.ArchimedeanWeightIntertwiner.ConjSelfDualWeight a) :
    IsConjSelfDualWeightFamily (fun τ : E →+* ℂ ↦ (starRingEnd ℂ).comp τ) ((n : ℤ) - 1)
      (fun τ ↦ (List.ofFn (PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight a τ) :
        Multiset ℤ)) := fun τ ↦ by
  dsimp only; rw [ofFn_eq_univ_map, ofFn_eq_univ_map, Multiset.map_map,
    ← univ_map_equiv Fin.revPerm]
  congr 1; funext k
  have h :=
    PaperLib.ArchimedeanWeightIntertwiner.shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight
      hcsd τ k
  simp only [Function.comp_apply, Fin.revPerm_apply]; omega
/-- $\rho^c \simeq \rho^* \otimes \chi^w$ implies conjugate-self-dual weight pairing. -/
theorem isConjSelfDualWeightFamily_of_equiv_dual_twist {χ : G →* Fˣ}
    (hTate : IsTateVanishing G F C χ) {Vc : Type*} [AddCommGroup Vc] [Module F Vc]
    {ρ : Representation F G V} {ρc : Representation F G Vc} (w : ℤ)
    (e : ρc.Equiv (Representation.charTwist (χ ^ w) ρ.dual)) {W Wc : Multiset ℤ}
    (hW : HasHodgeTateWeights C χ ρ W) (hWc : HasHodgeTateWeights C χ ρc Wc) :
    Wc = W.map (fun i ↦ w - i) := by
  have h1 := (hasHodgeTateWeights_iff_of_equiv e _).mpr
    (hasHodgeTateWeights_cyclotomicTwist (hasHodgeTateWeights_dual hW) w)
  rw [unique_hodgeTateWeights hTate hWc h1, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by dsimp; omega
end HodgeTateTheory

/-! ### 4. Concrete Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness
/-- Trivial Galois semiring action on a ring $R$. -/
@[expose, instance_reducible] def trivialGalAction (G R : Type*) [Group G] [Semiring R] :
    MulSemiringAction G R where
  smul _ r := r; one_smul _ := rfl; mul_smul _ _ _ := rfl
  smul_zero _ := rfl; smul_add _ _ _ := rfl; smul_one _ := rfl; smul_mul _ _ _ := rfl
/-- Cyclotomic-type character $\chi_2 : \mathrm{Multiplicative}\,\mathbb{Z} \to \mathbb{Q}^\times$
sending $n$ to $2^n$. -/
def powTwoChar : Multiplicative ℤ →* ℚˣ where
  toFun n := Units.mk0 (2 : ℚ) (by norm_num) ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' _ _ := by simp [_root_.zpow_add]
/-- Explicit rational value of `powTwoChar`. -/
@[simp, grind =]
theorem coe_powTwoChar (n : Multiplicative ℤ) :
    (powTwoChar n : ℚ) = (2 : ℚ) ^ Multiplicative.toAdd n := by
  change ((Units.mk0 (2 : ℚ) (by norm_num) ^ Multiplicative.toAdd n : ℚˣ) : ℚ) = _
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
private lemma two_zpow_ne_one {i : ℤ} (hi : i ≠ 0) : (2 : ℚ) ^ i ≠ 1 :=
  mt (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp hi
/-- Tate--Sen vanishing holds for `powTwoChar` on $\mathbb{Q}$ with the trivial action. -/
theorem isTateVanishing_powTwoChar :
    let _ := trivialGalAction (Multiplicative ℤ) ℚ
    IsTateVanishing (Multiplicative ℤ) ℚ ℚ powTwoChar := by
  intro _ i hi c hc; have h1 := hc (Multiplicative.ofAdd 1)
  change c = ((powTwoChar (Multiplicative.ofAdd 1) ^ i : ℚˣ) : ℚ) * c at h1
  rw [Units.val_zpow_eq_zpow_val, coe_powTwoChar, toAdd_ofAdd, zpow_one] at h1
  exact (mul_eq_zero.mp (by linarith : ((2 : ℚ) ^ i - 1) * c = 0)).resolve_left
    (sub_ne_zero.mpr (two_zpow_ne_one hi))
/-- **Rank-$1$ Cyclotomic $B_{\mathrm{HT}}$ Realization** ($\chi_2^k$ has weight $\{k\}$). -/
theorem rankOne_cyclotomic_bht_realization (k : ℤ) :
    let _ := trivialGalAction (Multiplicative ℤ) ℚ
    have _ : SMulCommClass (Multiplicative ℤ) ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
    HasHodgeTateWeights ℚ powTwoChar (Representation.ofLinearCharacter (powTwoChar ^ k)) {k} ∧
      LaurentPolynomial.T (-k) ⊗ₜ[ℚ] (1 : ℚ) ∈
        bhtDieudonne ℚ powTwoChar (Representation.ofLinearCharacter (powTwoChar ^ k)) := by
  intro _ _; refine ⟨hasHodgeTateWeights_cyclotomicPow (C := ℚ) powTwoChar k, ?_⟩
  have h1 : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∈
      hodgeTateWeightSpace ℚ powTwoChar (Representation.ofLinearCharacter (powTwoChar ^ k)) k := by
    rw [mem_hodgeTateWeightSpace_iff]; intro g
    rw [periodDiagLin_tmul, Representation.ofLinearCharacter_apply, mul_one]
    change (1 : ℚ) ⊗ₜ[ℚ] (((powTwoChar ^ k) g : ℚˣ) : ℚ) =
      ((powTwoChar g ^ k : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]; simp
  simpa [bhtMulTTensor] using
    (bhtMulTTensor_mem_bhtDieudonne_iff (C := ℚ) powTwoChar _ k ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))).mpr h1
/-- **Rank-$2$ Diagonal Hodge--Tate Realization** with distinct weights $\{a, b\}$. -/
theorem rankTwo_diag_crystalline_hodgeTate_realization (a b m : ℤ) (hab : a ≠ b) :
    let _ := trivialGalAction (Multiplicative ℤ) ℚ
    have _ : SMulCommClass (Multiplicative ℤ) ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) ℚ,
      HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ) {a, b} ∧
      HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ).dual {-a, -b} ∧
      HasHodgeTateWeights ℚ powTwoChar
        (Representation.charTwist (powTwoChar ^ m) (glToRepresentation ρ)) {a + m, b + m} ∧
      a ≠ b := by
  intro _ _; let w : Fin 2 → ℤ := ![a, b]
  let ρ : Multiplicative ℤ →* GL (Fin 2) ℚ :=
    { toFun g := diagGL fun i ↦ powTwoChar g ^ w i
      map_one' := Units.ext <| by ext i j; by_cases h : i = j <;> simp [diagGL, h]
      map_mul' _ _ := Units.ext <| by
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; simp [mul_zpow] }
  have hHT : HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ) {a, b} :=
    (hasHodgeTateWeights_glToRepresentation_iff_exists_matrixBasis powTwoChar ρ {a, b}).mpr
      ⟨w, rfl, 1, fun _ i k ↦ by
        fin_cases i <;> fin_cases k <;> simp [ρ, diagGL, Matrix.one_apply]⟩
  exact ⟨ρ, hHT, by simpa using hasHodgeTateWeights_dual hHT,
    by simpa using hasHodgeTateWeights_cyclotomicTwist hHT m, hab⟩
/-- **Rank-$4$ Polarized Conjugate-Self-Dual Endoscopic Realization** ($\{-3, -1, 1, 3\}$). -/
theorem rankFour_polarized_hodgeTate_realization :
    let _ := trivialGalAction (Multiplicative ℤ) ℚ
    have _ : SMulCommClass (Multiplicative ℤ) ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
    ∃ ρ : Multiplicative ℤ →* GL (Fin 4) ℚ,
      HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ) {-3, -1, 1, 3} ∧
      HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ).dual {-3, -1, 1, 3} ∧
      HasHodgeTateWeights ℚ powTwoChar
        (Representation.charTwist (powTwoChar ^ (1 : ℤ)) (glToRepresentation ρ)) {-2, 0, 2, 4} ∧
      IsConjSelfDualWeightFamily (id : Unit → Unit) 0 (fun _ ↦ {-3, -1, 1, 3}) := by
  intro _ _
  obtain ⟨ρ₁, h₁, _, _, _⟩ := rankTwo_diag_crystalline_hodgeTate_realization (-3) 3 0 (by omega)
  obtain ⟨ρ₂, h₂, _, _, _⟩ := rankTwo_diag_crystalline_hodgeTate_realization (-1) 1 0 (by omega)
  have htriv : ∀ g : Multiplicative ℤ, g • (1 : ℚ) = 1 := fun _ ↦ rfl
  have hsum : HasHodgeTateWeights ℚ powTwoChar
      (glToRepresentation (endoscopicGaloisRep 1 1 ρ₁ ρ₂)) {-3, -1, 1, 3} := by
    have h := hasHodgeTateWeights_endoscopicGaloisRep (ψ₁ := 1) (ψ₂ := 1) h₁ h₂ 1 1 0 0
      (fun g ↦ by simp [htriv g]) (fun g ↦ by simp [htriv g])
    rwa [show (({-3, 3} : Multiset ℤ).map (· + 0) + ({-1, 1} : Multiset ℤ).map (· + 0)) =
      {-3, -1, 1, 3} by decide] at h
  refine ⟨endoscopicGaloisRep 1 1 ρ₁ ρ₂, hsum, ?_, ?_, fun _ ↦ by dsimp only; decide⟩
  · simpa only [show ({-3, -1, 1, 3} : Multiset ℤ).map Neg.neg = {-3, -1, 1, 3} by decide] using
      hasHodgeTateWeights_dual hsum
  · simpa only [show ({-3, -1, 1, 3} : Multiset ℤ).map (· + 1) = {-2, 0, 2, 4} by decide] using
      hasHodgeTateWeights_cyclotomicTwist hsum 1
/-- **Sharpness Counterexample 1**: unipotent rank-$2$ $\log$-cocycle fails Hodge--Tate. -/
theorem unipotent_logCocycle_not_hodgeTate :
    let _ := trivialGalAction (Multiplicative ℤ) ℚ
    have _ : SMulCommClass (Multiplicative ℤ) ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) ℚ,
      ¬ ∃ W : Multiset ℤ, HasHodgeTateWeights ℚ powTwoChar (glToRepresentation ρ) W := by
  intro _ _
  let ρ : Multiplicative ℤ →* GL (Fin 2) ℚ :=
    { toFun g := ⟨!![1, ((Multiplicative.toAdd g : ℤ) : ℚ); 0, 1],
        !![1, -((Multiplicative.toAdd g : ℤ) : ℚ); 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      map_one' := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' _ _ := Units.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring }
  refine ⟨ρ, fun ⟨W, hHT⟩ ↦ ?_⟩
  obtain ⟨w, _, P, hP⟩ :=
    (hasHodgeTateWeights_glToRepresentation_iff_exists_matrixBasis powTwoChar ρ W).mp hHT
  have hcol : ∀ k : Fin 2, P.val 1 k = 0 := fun k ↦ by
    have h0 := hP (Multiplicative.ofAdd 1) 0 k; have h1 := hP (Multiplicative.ofAdd 1) 1 k
    simp only [Fin.sum_univ_two, Algebra.algebraMap_self, RingHom.id_apply,
      Units.val_zpow_eq_zpow_val, coe_powTwoChar, toAdd_ofAdd, zpow_one, ρ] at h0 h1
    change 1 * P.val 0 k + 1 * P.val 1 k = P.val 0 k * (2 : ℚ) ^ w k at h0
    change 0 * P.val 0 k + 1 * P.val 1 k = P.val 1 k * (2 : ℚ) ^ w k at h1
    by_cases hwk : w k = 0
    · rw [hwk, zpow_zero, mul_one] at h0; linarith
    · exact (mul_eq_zero.mp (by linarith : ((2 : ℚ) ^ w k - 1) * P.val 1 k = 0)).resolve_left
        (sub_ne_zero.mpr (two_zpow_ne_one hwk))
  exact (Matrix.isUnit_iff_isUnit_det P.val |>.mp P.isUnit).ne_zero
    (by rw [Matrix.det_fin_two, hcol 0, hcol 1]; ring)
/-- **Sharpness Counterexample 2**: $C(1)^G \neq 0$ breaks Hodge--Tate weight uniqueness. -/
theorem nonvanishing_twist_breaks_hodgeTate_uniqueness :
    ∃ (G : Type) (_ : Group G) (_ : MulSemiringAction G ℂ) (_ : SMulCommClass G ℚ ℂ)
      (χ : G →* ℚˣ),
      (∃ c : ℂ, c ≠ 0 ∧ ∀ g : G, g • c = algebraMap ℚ ℂ ((χ g ^ (1 : ℤ) : ℚˣ) : ℚ) * c) ∧
      ¬ IsTateVanishing G ℚ ℂ χ ∧
      HasHodgeTateWeights ℂ χ (1 : Representation ℚ G ℚ) {0} ∧
      HasHodgeTateWeights ℂ χ (1 : Representation ℚ G ℚ) {1} ∧ ({0} : Multiset ℤ) ≠ {1} := by
  let σ : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (starRingEnd ℂ)
    (starRingEnd ℂ) (RingHom.ext Complex.conj_conj) (RingHom.ext Complex.conj_conj)) fun _ ↦ by simp
  let φ : Multiplicative ℤ →* (ℂ ≃ₐ[ℚ] ℂ) :=
    ⟨⟨fun g ↦ σ ^ Multiplicative.toAdd g, zpow_zero _⟩, fun _ _ ↦ zpow_add _ _ _⟩
  let act := MulSemiringAction.compHom ℂ
    ⟨⟨fun g : Multiplicative ℤ ↦ (φ g).toRingEquiv, rfl⟩, fun a b ↦
      RingEquiv.ext fun _ ↦ congrArg (fun f : ℂ ≃ₐ[ℚ] ℂ ↦ f _) (map_mul φ a b)⟩
  let _ := act
  let comm : SMulCommClass (Multiplicative ℤ) ℚ ℂ := ⟨fun g q z ↦ by
    change φ g (q • z) = q • φ g z; rw [Algebra.smul_def, Algebra.smul_def, map_mul,
      AlgEquiv.commutes]⟩
  let _ := comm
  let χ : Multiplicative ℤ →* ℚˣ :=
    ⟨⟨fun g ↦ (-1 : ℚˣ) ^ Multiplicative.toAdd g, by simp⟩, fun _ _ ↦ by simp [_root_.zpow_add]⟩
  have hI : ∀ g : Multiplicative ℤ, g • Complex.I =
      algebraMap ℚ ℂ ((χ g ^ (1 : ℤ) : ℚˣ) : ℚ) * Complex.I := fun g ↦ by
    change (σ ^ Multiplicative.toAdd g) Complex.I = _
    have hpow : ∀ n : ℤ, (σ ^ n) Complex.I = (-1 : ℂ) ^ n * Complex.I := fun n ↦
      Int.induction_on n (by simp)
        (fun k hk ↦ by rw [zpow_add_one, AlgEquiv.mul_apply,
          show σ Complex.I = -Complex.I from Complex.conj_I, map_neg, hk,
          zpow_add_one₀ (by norm_num)]; ring)
        (fun k hk ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply,
          show σ⁻¹ = σ from inv_eq_of_mul_eq_one_right (AlgEquiv.ext Complex.conj_conj),
          show σ Complex.I = -Complex.I from Complex.conj_I, map_neg, hk,
          zpow_add₀ (by norm_num), zpow_neg_one]; ring)
    rw [hpow]; simp [χ, Units.val_zpow_eq_zpow_val]
  have h0 : HasHodgeTateWeights ℂ χ (1 : Representation ℚ (Multiplicative ℤ) ℚ) {0} := by
    simpa [Module.finrank_self] using hasHodgeTateWeights_trivial (C := ℂ) (V := ℚ) χ
  have h1 : HasHodgeTateWeights ℂ χ (1 : Representation ℚ (Multiplicative ℤ) ℚ) {1} := by
    simpa [show Representation.charTwist (1 : Multiplicative ℤ →* ℚˣ)
        (1 : Representation ℚ (Multiplicative ℤ) ℚ) = 1 from
      MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp] using
      hasHodgeTateWeights_charTwist_shift (C := ℂ) (ψ := 1) h0
        (Units.mk0 Complex.I Complex.I_ne_zero) 1 fun g ↦ by simpa using hI g
  exact ⟨Multiplicative ℤ, inferInstance, act, comm, χ, ⟨Complex.I, Complex.I_ne_zero, hI⟩,
    fun hT ↦ Complex.I_ne_zero (hT 1 one_ne_zero Complex.I hI), h0, h1, by decide⟩
end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
