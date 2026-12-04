/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.LowRankAdmissibility
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.CrystallineTensorDual
public import PaperLib.NumberTheory.FontaineTheory.IntegralCrystallineEquivalence
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.SupersingularAdmissibility

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Rank and Complete-Flag Admissibility, Lattice Bridges, and Sharpness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module synthesizes
Fontaine's equivalence $D_{\mathrm{cris}} \dashv V_{\mathrm{cris}}$ on admissible modules and
`admissible → weakly admissible` in arbitrary finite rank (from companion modules) together with
unconditional `weakly admissible → admissible` theorems over $\mathbb{Q}_p$ ($N = 0$) in the
following proved classes:

1. **Fontaine–Laffaille range, integral lattices, complete flags, and low-rank cases**:
   `inWeightRange_iff_of_isIso`, `inFontaineLaffailleRange_dCris_vCris_iff`,
   `latticeRationalRep`, `galoisStableLattice_dCris_iso`,
   `isWeaklyAdmissible_stronglyDivisible_fl`, `isAdmissibleModule_of_weaklyAdmissible_flag`
   (arbitrary-rank modules admitting a complete $\varphi$-stable weakly admissible flag), and
   `isAdmissibleModule_lowRank_cases` ($\dim \le 1$, rank-2 reducible modules with a 1-dimensional
   weakly admissible subobject, rank-2 equal-weight modules, and the canonical trace-zero
   consecutive-weight rank-2 supersingular family $M_{p,u,r}$). General irreducible rank-2 weakly
   admissible modules with non-consecutive Hodge–Tate weights or nonzero trace (such as irreducible
   modules with weights $\{0, 2\}$) and general higher-rank irreducible modules are not established
   here.
2. **General-$p$ and closed `0`-binder concrete realizations & drop-one-hypothesis sharpness**:
   `rankOne_crystalline_realization`, `ordinaryRankTwoModule`,
   `rankTwo_ordinary_realization_of_prime`, `rankTwo_ordinary_realization`,
   `rankTwo_supersingular_realization_of_prime`, `rankTwo_supersingular_realization`,
   `sharpness_drop_endpoint_equality`, `sharpness_drop_subobject_inequality`,
   `sharpness_drop_subobject_equality`, and `sharpness_drop_fontaineLaffaille_bound`.

The order-preserving subobject bijections (`CrystallineSubrep`, `AdmissibleSub`,
`subrepOrderIsoAdmissibleSub`, `hodgeWeights_subrep_and_quotient`, `ordinaryLineEquivSubrep`,
`subrepOrderIsoWeaklyAdmissibleSubOfFinrankLeTwo`) are re-exported via `public import` from the
companion module `CrystallineSubrepBijection`.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors
open PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
open PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor
open PaperLib.NumberTheory.FontaineTheory.CrystallineTensorDual
open PaperLib.NumberTheory.FontaineTheory.LowRankAdmissibility
open PaperLib.NumberTheory.FontaineTheory.SupersingularAdmissibility
open FontaineTheory.IntegralCrystallineEquivalence

namespace PaperLib.NumberTheory.FontaineTheory.ColmezFontaineAdmissible

private lemma padic_addValuation_isSigmaInvariant {p : ℕ} [Fact p.Prime] :
    (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
  fun _ ↦ rfl

private lemma intVal_padic_eq {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    (Padic.addValuation (p := p)).intVal x = x.valuation := by
  change (Padic.addValuation x).untopD 0 = x.valuation
  rw [Padic.addValuation.apply hx]; rfl

private lemma padic_p_zpow_valuation {p : ℕ} [hp : Fact p.Prime] (n : ℤ) :
    ((p : ℚ_[p]) ^ n).valuation = n := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn := Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero n hp_ne)
  rw [norm_zpow, Padic.norm_p, inv_zpow'] at hn
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have heq := zpow_right_injective₀ (by positivity) hp1.ne' hn
  omega

/-! ### 1. Fontaine–Laffaille Range, Integral Lattices, Complete Flags, and Dimension $\le 2$ -/

/-- Weight range $[a, b]$ is preserved under isomorphism of filtered $(\varphi, N)$-modules. -/
theorem inWeightRange_iff_of_isIso {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {K : Type*} [Field K] [Algebra K₀ K]
    {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) (a b : ℤ) :
    InWeightRange M₁ a b ↔ InWeightRange M₂ a b := by
  let eK : (K ⊗[K₀] D₁) ≃ₗ[K] (K ⊗[K₀] D₂) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e
  have heK : eK.toLinearMap = e.toLinearMap.baseChange K :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  have htop : ∀ i, M₁.filtration i = ⊤ ↔ M₂.filtration i = ⊤ := fun i ↦ by
    rw [← he.2.2 i, ← heK]; constructor
    · intro h; rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr eK.surjective]
    · intro h; rw [eq_top_iff]; intro z _
      rcases (h.symm ▸ trivial : eK z ∈ (M₁.filtration i).map eK.toLinearMap) with ⟨w, hw, hwe⟩
      rwa [← eK.injective hwe]
  have hbot : ∀ i, M₁.filtration i = ⊥ ↔ M₂.filtration i = ⊥ := fun i ↦ by
    rw [← he.2.2 i, ← heK]; constructor
    · intro h; rw [h, Submodule.map_bot]
    · intro h; rw [eq_bot_iff]; intro z hz
      exact eK.injective ((Submodule.mem_bot K).mp (h ▸ ⟨z, hz, rfl⟩) |>.trans (map_zero eK).symm)
  exact ⟨fun ⟨hab, h1, h2⟩ ↦ ⟨hab, (htop a).mp h1, (hbot (b + 1)).mp h2⟩,
    fun ⟨hab, h1, h2⟩ ↦ ⟨hab, (htop a).mpr h1, (hbot (b + 1)).mpr h2⟩⟩


section PadicUnconditionalAdmissibility

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every strongly divisible lattice `L : StronglyDivisibleLattice p d` whose weights lie in
$[0, p - 2]$ yields a weakly admissible crystalline filtered $\varphi$-module in
`InFontaineLaffailleRange`. -/
theorem isWeaklyAdmissible_stronglyDivisible_fl {d : ℕ}
    (L : GaloisDeformation.FontaineLaffaille.StronglyDivisibleLattice p d)
    (hp2 : 2 ≤ p) (hwt : ∀ j : Fin d, L.weights j ≤ p - 2) :
    (ofStronglyDivisibleLattice L).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      InFontaineLaffailleRange (ofStronglyDivisibleLattice L) := by
  refine ⟨isWeaklyAdmissible_ofStronglyDivisibleLattice L, hp2, by omega, ?_, ?_⟩
  · rw [eq_top_iff]; intro z _
    change (TensorProduct.lid ℚ_[p] (Fin d → ℚ_[p]) z) ∈
      (GaloisDeformation.FontaineLaffaille.coordWeightFiltration ℚ_[p]
        (fun j ↦ (L.weights j : ℤ))).fil 0
    intro j hj; dsimp only at hj; omega
  · rw [eq_bot_iff]; intro z hz
    apply (TensorProduct.lid ℚ_[p] (Fin d → ℚ_[p])).injective
    rw [map_zero]; funext j
    exact hz j (by dsimp only; have := hwt j; omega)


end PadicUnconditionalAdmissibility

/-! ### 2. Concrete Realizations & Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness


private lemma baseChange_injective {p : ℕ} [Fact p.Prime] {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℚ_[p] E₁] [AddCommGroup E₂] [Module ℚ_[p] E₂]
    {f : E₁ →ₗ[ℚ_[p]] E₂} (hf : Function.Injective f) :
    Function.Injective (f.baseChange ℚ_[p]) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma twoStepFiltration_esd {p : ℕ} [Fact p.Prime] (w : Fin 2 → ℚ_[p]) :
    Submodule.IsExhaustiveSeparatedDecreasing (K := ℚ_[p])
      (fun i : ℤ ↦ if i ≤ 0 then (⊤ : Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])))
        else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] w} else ⊥) := by
  refine ⟨fun i j hij ↦ ?_, eq_top_iff.mpr (le_iSup_of_le 0 (by simp)),
    eq_bot_iff.mpr (iInf_le_of_le 2 (by simp))⟩
  by_cases hj : j ≤ 0
  · simp only [hj, hij.trans hj, ↓reduceIte]; exact le_rfl
  · by_cases hi : i ≤ 0
    · simp only [hi, ↓reduceIte]; exact le_top
    · simp only [hi, hj, ↓reduceIte]
      by_cases hj1 : j = 1
      · simp only [hj1, show i = 1 by omega, ↓reduceIte]; exact le_rfl
      · simp only [hj1, ↓reduceIte]; exact bot_le

private lemma hodgeEndpoint_oneDim_step {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h1 : Module.finrank ℚ_[p] D = 1) (c : ℤ)
    (hfil : ∀ i : ℤ, M.filtration i = if i ≤ c then ⊤ else ⊥) :
    M.hodgeEndpoint = c ∧ hodgeWeights M = {c} := by
  let b := ((Module.finBasis ℚ_[p] D).reindex (finCongr h1)).baseChange ℚ_[p]
  have hbad : Submodule.IsAdaptedZBasis M.filtration b (fun _ ↦ c) := fun i ↦ by
    rw [hfil i]; by_cases hi : i ≤ c
    · simp only [hi, ↓reduceIte]
      have : b '' { _s : Fin 1 | True } = Set.range b := by ext x; simp
      rw [this, b.span_eq]
    · simp only [hi, ↓reduceIte]
      have : b '' { _s : Fin 1 | False } = ∅ := by ext x; simp
      rw [this, Submodule.span_empty]
  refine ⟨by rw [FilteredPhiNModule.hodgeEndpoint_def, hbad.hodgeEndpoint_eq_sum]; simp, ?_⟩
  rw [Multiset.ext]; intro i
  rw [count_hodgeWeights, ← hbad.card_filter_eq_zGradedDim i, Multiset.count_singleton]
  by_cases hi : i = c
  · subst hi; simp
  · simp [hi, Ne.symm hi]

/-- Canonical non-split ordinary rank-2 filtered $\varphi$-module over $\mathbb{Q}_p$ with
$\varphi = \mathrm{diag}(1, p)$ and $\mathrm{Fil}^1 = \mathbb{Q}_p \cdot (1 \otimes (e_0 + e_1))$
(weights $\{0, 1\}$, unique weakly admissible line $\mathbb{Q}_p e_0$). -/
@[expose] def ordinaryRankTwoModule (p : ℕ) [hp : Fact p.Prime] :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    let hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    { toFun := fun v ↦ ![v 0, (p : ℚ_[p]) * v 1]
      invFun := fun v ↦ ![v 0, (p : ℚ_[p])⁻¹ * v 1]
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · rfl
        · change (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * v 1) = v 1
          rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · rfl
        · change (p : ℚ_[p]) * ((p : ℚ_[p])⁻¹ * v 1) = v 1
          rw [← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · rfl
        · change (p : ℚ_[p]) * (x 1 + y 1) = (p : ℚ_[p]) * x 1 + (p : ℚ_[p]) * y 1; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · rfl
        · change (p : ℚ_[p]) * (c * x 1) = c * ((p : ℚ_[p]) * x 1); ring }
  monodromy := 0
  filtration i :=
    if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, 1] : Fin 2 → ℚ_[p])}
    else ⊥
  monodromy_nilpotent := IsNilpotent.zero
  monodromy_frobenius _ := by simp only [LinearMap.zero_apply, map_zero, smul_zero]
  filtration_exhaustiveSeparatedDecreasing := by
    refine ⟨fun i j hij ↦ ?_, eq_top_iff.mpr (le_iSup_of_le 0 (by simp)),
      eq_bot_iff.mpr (iInf_le_of_le 2 (by simp))⟩
    by_cases hj : j ≤ 0
    · simp only [hj, hij.trans hj, ↓reduceIte]; exact le_rfl
    · by_cases hi : i ≤ 0
      · simp only [hi, ↓reduceIte]; exact le_top
      · simp only [hi, hj, ↓reduceIte]
        by_cases hj1 : j = 1
        · simp only [hj1, show i = 1 by omega, ↓reduceIte]; exact le_rfl
        · simp only [hj1, ↓reduceIte]; exact bot_le

/-- Frobenius evaluation formula for `ordinaryRankTwoModule`. -/
@[simp]
lemma ordinaryRankTwoModule_frobenius_apply (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℚ_[p]) :
    (ordinaryRankTwoModule p).frobenius v = ![v 0, (p : ℚ_[p]) * v 1] := rfl

/-- Filtration formula for `ordinaryRankTwoModule`. -/
@[simp]
lemma ordinaryRankTwoModule_filtration (p : ℕ) [Fact p.Prime] (i : ℤ) :
    (ordinaryRankTwoModule p).filtration i =
      if i ≤ 0 then ⊤
      else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, 1] : Fin 2 → ℚ_[p])}
      else ⊥ := rfl

private lemma subobject_isIso_of_eq {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {U V : Submodule ℚ_[p] D} (hUV : U = V)
    (hU : M.IsPhiNStable U) (hV : M.IsPhiNStable V) :
    (M.subobject U hU).IsIso (M.subobject V hV) (LinearEquiv.ofEq U V hUV) := by
  subst hUV
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ by
    rw [LinearEquiv.ofEq_rfl, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
      Submodule.map_id]⟩

private lemma subobject_isIso_of_isIso {p : ℕ} [Fact p.Prime] {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module ℚ_[p] D₁] [FiniteDimensional ℚ_[p] D₁]
    [AddCommGroup D₂] [Module ℚ_[p] D₂] [FiniteDimensional ℚ_[p] D₂]
    {M₁ : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D₁}
    {M₂ : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D₂}
    {ψ : D₁ ≃ₗ[ℚ_[p]] D₂} (hiso : M₁.IsIso M₂ ψ)
    {U : Submodule ℚ_[p] D₁} {V : Submodule ℚ_[p] D₂}
    (hmap : U.map ψ.toLinearMap = V) (hU : M₁.IsPhiNStable U) (hV : M₂.IsPhiNStable V) :
    (M₁.subobject U hU).IsIso (M₂.subobject V hV)
      ((U.equivMapOfInjective ψ.toLinearMap ψ.injective).trans (LinearEquiv.ofEq _ _ hmap)) := by
  let eU : U ≃ₗ[ℚ_[p]] V :=
    (U.equivMapOfInjective ψ.toLinearMap ψ.injective).trans (LinearEquiv.ofEq _ _ hmap)
  refine ⟨fun x ↦ Subtype.ext (hiso.1 x.1), fun x ↦ Subtype.ext (hiso.2.1 x.1), fun i ↦ ?_⟩
  rw [FilteredPhiNModule.subobject_filtration, FilteredPhiNModule.subobject_filtration,
    Submodule.pullbackZFiltration_apply, Submodule.pullbackZFiltration_apply]
  have hcomp : (V.subtype.baseChange ℚ_[p]).comp (eU.toLinearMap.baseChange ℚ_[p]) =
      (ψ.toLinearMap.baseChange ℚ_[p]).comp (U.subtype.baseChange ℚ_[p]) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, ← hiso.2.2 i]
    exact ⟨_, hw, rfl⟩
  · intro hz
    rcases ((hiso.2.2 i).symm ▸ hz : (V.subtype.baseChange ℚ_[p]) z ∈
        (M₁.filtration i).map (ψ.toLinearMap.baseChange ℚ_[p])) with ⟨y, hy, hyz⟩
    have hz_eq : z = (eU.toLinearMap.baseChange ℚ_[p])
        ((eU.symm.toLinearMap.baseChange ℚ_[p]) z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id,
        LinearMap.id_apply]
    refine ⟨(eU.symm.toLinearMap.baseChange ℚ_[p]) z, ?_, hz_eq.symm⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h1 : (ψ.toLinearMap.baseChange ℚ_[p])
        ((U.subtype.baseChange ℚ_[p]) ((eU.symm.toLinearMap.baseChange ℚ_[p]) z)) =
        (ψ.toLinearMap.baseChange ℚ_[p]) y := by
      rw [← LinearMap.comp_apply, ← hcomp, LinearMap.comp_apply, ← hz_eq, hyz]
    rwa [baseChange_injective ψ.injective h1]

private lemma newtonEndpoint_span_eigenvector {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {v : D} (hv : v ≠ 0) {lam : ℚ_[p]} (hlam : lam ≠ 0) (hfv : M.frobenius v = lam • v)
    (hL : M.IsPhiNStable (Submodule.span ℚ_[p] {v})) :
    (M.subobject (Submodule.span ℚ_[p] {v}) hL).newtonEndpoint (Padic.addValuation (p := p)) =
      lam.valuation := by
  let L := Submodule.span ℚ_[p] {v}
  let u : L := ⟨v, Submodule.subset_span rfl⟩
  have hu_li : LinearIndependent ℚ_[p] (fun _ : Fin 1 ↦ u) :=
    Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
      fin_cases i; simp only [Fin.sum_univ_one] at hf
      exact (smul_eq_zero.mp hf).resolve_right (fun h ↦ hv (congrArg Subtype.val h))
  let b : Module.Basis (Fin 1) ℚ_[p] L := Module.Basis.mk hu_li
    (le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hu_li, Fintype.card_fin, finrank_span_singleton hv])).symm)
  rw [FilteredPhiNModule.newtonEndpoint_def,
    (M.subobject L hL).frobenius.newtonEndpoint_eq_basis padic_addValuation_isSigmaInvariant b,
    Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (M.subobject L hL).frobenius.toLinearMap =
      Matrix.of (fun _ _ ↦ lam) := by
    ext i j; fin_cases i; fin_cases j; rw [Module.Basis.semilinearToMatrix_apply]
    have hf : (M.subobject L hL).frobenius (b 0) = lam • b 0 := Subtype.ext (by
      have hb0 : (b 0).1 = v := by dsimp only [b]; rw [Module.Basis.coe_mk]
      change M.frobenius (b 0).1 = lam • (b 0).1; rw [hb0, hfv])
    change b.repr ((M.subobject L hL).frobenius (b 0)) 0 = lam
    rw [hf, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [hmat, Matrix.det_fin_one, Matrix.of_apply, intVal_padic_eq hlam]

private lemma isAdaptedZBasis_twoStep01 {p : ℕ} [Fact p.Prime] {D : Type*} [AddCommGroup D]
    [Module ℚ_[p] D] (b : Module.Basis (Fin 2) ℚ_[p] D) :
    Submodule.IsAdaptedZBasis
      (fun i : ℤ ↦ if i ≤ 0 then (⊤ : Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] D))
        else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] b 1} else ⊥)
      (b.baseChange ℚ_[p]) (![0, 1] : Fin 2 → ℤ) := fun i ↦ by
  let bK := b.baseChange ℚ_[p]; let rwts : Fin 2 → ℤ := ![0, 1]
  by_cases hi : i ≤ 0
  · simp only [hi, ↓reduceIte]
    rw [show bK '' { s : Fin 2 | i ≤ rwts s } = Set.range bK from by
      ext y; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_range]
      exact ⟨fun ⟨s, _, h⟩ ↦ ⟨s, h⟩,
        fun ⟨s, h⟩ ↦ ⟨s, by fin_cases s <;> dsimp [rwts] <;> omega, h⟩⟩, bK.span_eq]
  · simp only [hi, ↓reduceIte]; by_cases hi1 : i = 1
    · subst hi1; simp only [↓reduceIte]
      rw [show bK '' { s : Fin 2 | 1 ≤ rwts s } = {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] b 1} from by
        ext y; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_singleton_iff]
        constructor
        · rintro ⟨s, hs, rfl⟩; fin_cases s
          · dsimp [rwts] at hs; omega
          · dsimp only [bK]; rw [Module.Basis.baseChange_apply]; rfl
        · rintro rfl; exact ⟨1, by dsimp [rwts]; omega, by
            dsimp only [bK]; rw [Module.Basis.baseChange_apply]⟩]
    · simp only [hi1, ↓reduceIte]
      rw [show bK '' { s : Fin 2 | i ≤ rwts s } = ∅ from by
        ext y; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        intro s hs; fin_cases s <;> dsimp [rwts] at hs <;> omega, Submodule.span_empty]

private lemma ordinaryRankTwoModule_stable_lines (p : ℕ) [hp : Fact p.Prime] :
    let L₀ : Submodule ℚ_[p] (Fin 2 → ℚ_[p]) := Submodule.span ℚ_[p] {![1, 0]}
    let L₁ : Submodule ℚ_[p] (Fin 2 → ℚ_[p]) := Submodule.span ℚ_[p] {![0, 1]}
    ∃ (hL₀ : (ordinaryRankTwoModule p).IsPhiNStable L₀)
      (hL₁ : (ordinaryRankTwoModule p).IsPhiNStable L₁),
      Module.finrank ℚ_[p] L₀ = 1 ∧
      (∀ L : Submodule ℚ_[p] (Fin 2 → ℚ_[p]), (ordinaryRankTwoModule p).IsPhiNStable L →
        Module.finrank ℚ_[p] L = 1 → L = L₀ ∨ L = L₁) ∧
      ((ordinaryRankTwoModule p).subobject L₀ hL₀).hodgeEndpoint = 0 ∧
      ((ordinaryRankTwoModule p).subobject L₀ hL₀).newtonEndpoint
        (Padic.addValuation (p := p)) = 0 ∧
      hodgeWeights ((ordinaryRankTwoModule p).subobject L₀ hL₀) = {0} ∧
      ((ordinaryRankTwoModule p).subobject L₁ hL₁).hodgeEndpoint = 0 ∧
      ((ordinaryRankTwoModule p).subobject L₁ hL₁).newtonEndpoint
        (Padic.addValuation (p := p)) = 1 ∧
      (ordinaryRankTwoModule p).hodgeEndpoint = 1 ∧
      (ordinaryRankTwoModule p).newtonEndpoint (Padic.addValuation (p := p)) = 1 ∧
      hodgeWeights (ordinaryRankTwoModule p) = {0, 1} := by
  let L₀ : Submodule ℚ_[p] (Fin 2 → ℚ_[p]) := Submodule.span ℚ_[p] {![1, 0]}
  let L₁ : Submodule ℚ_[p] (Fin 2 → ℚ_[p]) := Submodule.span ℚ_[p] {![0, 1]}
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_sub1_ne : (p : ℚ_[p]) - 1 ≠ 0 := fun h ↦ by
    have h1 : (p : ℚ_[p]) = ((1 : ℕ) : ℚ_[p]) := by simpa using sub_eq_zero.mp h
    exact hp.out.ne_one (Nat.cast_injective (R := ℚ_[p]) h1)
  have hv0_ne : (![(1 : ℚ_[p]), 0] : Fin 2 → ℚ_[p]) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv1_ne : (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p]) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hL₀_dim : Module.finrank ℚ_[p] L₀ = 1 := finrank_span_singleton hv0_ne
  have hL₁_dim : Module.finrank ℚ_[p] L₁ = 1 := finrank_span_singleton hv1_ne
  have hL₀ : (ordinaryRankTwoModule p).IsPhiNStable L₀ :=
    ⟨fun _ hx ↦ let ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx; ha ▸
      Submodule.mem_span_singleton.mpr ⟨a, by
        rw [ordinaryRankTwoModule_frobenius_apply]; ext i; fin_cases i <;> simp⟩,
     fun _ _ ↦ Submodule.zero_mem L₀⟩
  have hL₁ : (ordinaryRankTwoModule p).IsPhiNStable L₁ :=
    ⟨fun _ hx ↦ let ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx; ha ▸
      Submodule.mem_span_singleton.mpr ⟨(p : ℚ_[p]) * a, by
        rw [ordinaryRankTwoModule_frobenius_apply]; ext i; fin_cases i <;> simp⟩,
     fun _ _ ↦ Submodule.zero_mem L₁⟩
  have hlines : ∀ L : Submodule ℚ_[p] (Fin 2 → ℚ_[p]), (ordinaryRankTwoModule p).IsPhiNStable L →
      Module.finrank ℚ_[p] L = 1 → L = L₀ ∨ L = L₁ := fun L hL hL1 ↦ by
    let bL := (Module.finBasis ℚ_[p] L).reindex (finCongr hL1)
    let v : Fin 2 → ℚ_[p] := (bL 0).1
    have hv_ne : v ≠ 0 := fun h0 ↦ bL.ne_zero 0 (Subtype.ext h0)
    let lam : ℚ_[p] := bL.repr ⟨_, hL.1 v (bL 0).2⟩ 0
    have hfv : (ordinaryRankTwoModule p).frobenius v = lam • v := by
      simpa [lam, v] using congrArg Subtype.val (bL.sum_repr ⟨_, hL.1 v (bL 0).2⟩).symm
    have h0 := congrFun hfv 0; have h1 := congrFun hfv 1
    simp only [ordinaryRankTwoModule_frobenius_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    by_cases hv0 : v 0 = 0
    · right
      have hv1 : v 1 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
        (by rw [hL₁_dim, hL1])).symm
      rintro _ rfl
      rw [show (![(0 : ℚ_[p]), 1]) = (v 1)⁻¹ • v from
        funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]]
      exact L.smul_mem _ (bL 0).2
    · left
      have hlam1 : lam = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination -h0 : (lam - 1) * v 0 = 0)).resolve_right hv0)
      have hv1 : v 1 = 0 := by
        rw [hlam1, one_mul] at h1
        exact (mul_eq_zero.mp (by linear_combination h1 : ((p : ℚ_[p]) - 1) * v 1 = 0)).resolve_left
          hp_sub1_ne
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
        (by rw [hL₀_dim, hL1])).symm
      rintro _ rfl
      rw [show (![(1 : ℚ_[p]), 0]) = (v 0)⁻¹ • v from
        funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]]
      exact L.smul_mem _ (bL 0).2
  have hsub_fil : ∀ (w : Fin 2 → ℚ_[p]), (∀ c : ℚ_[p], c • ![1, 1] ≠ w) →
      ∀ (hS : (ordinaryRankTwoModule p).IsPhiNStable (Submodule.span ℚ_[p] {w})),
      ∀ i : ℤ, ((ordinaryRankTwoModule p).subobject (Submodule.span ℚ_[p] {w}) hS).filtration i =
        if i ≤ 0 then ⊤ else ⊥ := fun w hne11 hS i ↦ by
    rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      ordinaryRankTwoModule_filtration]
    by_cases hi : i ≤ 0
    · simp only [hi, ↓reduceIte, Submodule.comap_top]
    · simp only [hi, ↓reduceIte]; by_cases hi1 : i = 1
      · subst hi1; simp only [↓reduceIte, eq_bot_iff]; intro z hz
        let u := TensorProduct.lid ℚ_[p] _ z
        have hz' : z = (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] u :=
          ((TensorProduct.lid ℚ_[p] _).symm_apply_apply z).symm
        rcases Submodule.mem_span_singleton.mp u.2 with ⟨a, ha⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, hc⟩
        have heq := congrArg (TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p])) hc
        simp only [hz', LinearMap.baseChange_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul,
          one_smul, LinearEquiv.map_smul] at heq
        by_cases ha0 : a = 0
        · rw [ha0, zero_smul] at ha
          rw [hz', show u = 0 from Subtype.ext ha.symm, TensorProduct.tmul_zero]; rfl
        · exfalso; apply hne11 (a⁻¹ * c)
          rw [mul_smul, heq, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      · simp only [hi1, ↓reduceIte, Submodule.comap_bot, LinearMap.ker_eq_bot]
        exact baseChange_injective (Submodule.span ℚ_[p] {w}).injective_subtype
  have hL₀_h := hodgeEndpoint_oneDim_step _ hL₀_dim 0 (hsub_fil ![1, 0] (fun c hc ↦ by
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    rw [h1] at h0; exact zero_ne_one h0) hL₀)
  have hL₁_h := hodgeEndpoint_oneDim_step _ hL₁_dim 0 (hsub_fil ![0, 1] (fun c hc ↦ by
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    rw [h0] at h1; exact zero_ne_one h1) hL₁)
  have hL₀_n : ((ordinaryRankTwoModule p).subobject L₀ hL₀).newtonEndpoint
      (Padic.addValuation (p := p)) = 0 := by
    rw [newtonEndpoint_span_eigenvector (ordinaryRankTwoModule p) hv0_ne one_ne_zero
      (by rw [ordinaryRankTwoModule_frobenius_apply]; ext k; fin_cases k <;> simp) hL₀,
      Padic.valuation_one]
  have hL₁_n : ((ordinaryRankTwoModule p).subobject L₁ hL₁).newtonEndpoint
      (Padic.addValuation (p := p)) = 1 := by
    rw [newtonEndpoint_span_eigenvector (ordinaryRankTwoModule p) hv1_ne hp_ne
      (by rw [ordinaryRankTwoModule_frobenius_apply]; ext k; fin_cases k <;> simp) hL₁,
      ← zpow_one (p : ℚ_[p]), padic_p_zpow_valuation (p := p) 1]
  have hM_h : (ordinaryRankTwoModule p).hodgeEndpoint = 1 ∧
      hodgeWeights (ordinaryRankTwoModule p) = {0, 1} := by
    have hli : LinearIndependent ℚ_[p] (![(![(1 : ℚ_[p]), 0] : Fin 2 → ℚ_[p]), ![1, 1]]) := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, zero_add,
        Pi.zero_apply] at h0 h1
      fin_cases i
      · change c 0 = 0; linear_combination h0 - h1
      · exact h1
    let bD : Module.Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p]) := Module.Basis.mk hli
      (le_of_eq (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).symm)
    have hbad : Submodule.IsAdaptedZBasis (ordinaryRankTwoModule p).filtration
        (bD.baseChange ℚ_[p]) (![0, 1] : Fin 2 → ℤ) := by
      have h := isAdaptedZBasis_twoStep01 bD
      rwa [show bD 1 = ![1, 1] from by dsimp only [bD]; rw [Module.Basis.coe_mk]; rfl] at h
    refine ⟨by rw [FilteredPhiNModule.hodgeEndpoint_def, hbad.hodgeEndpoint_eq_sum]
               simp [Fin.sum_univ_two], ?_⟩
    rw [Multiset.ext]; intro i
    rw [count_hodgeWeights, ← hbad.card_filter_eq_zGradedDim i,
      show ({0, 1} : Multiset ℤ) = {0} + {1} from rfl, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_singleton, Finset.card_filter, Fin.sum_univ_two]
    simp [eq_comm]
  have hM_n : (ordinaryRankTwoModule p).newtonEndpoint (Padic.addValuation (p := p)) = 1 := by
    let e := Pi.basisFun ℚ_[p] (Fin 2)
    rw [FilteredPhiNModule.newtonEndpoint_def,
      (ordinaryRankTwoModule p).frobenius.newtonEndpoint_eq_basis
        padic_addValuation_isSigmaInvariant e, Module.Basis.newtonEndpoint_def,
      show e.semilinearToMatrix (ordinaryRankTwoModule p).frobenius.toLinearMap =
          !![(1 : ℚ_[p]), 0; 0, (p : ℚ_[p])] from by
        ext i j; rw [Module.Basis.semilinearToMatrix_apply]
        change (ordinaryRankTwoModule p).frobenius (e j) i = _
        rw [ordinaryRankTwoModule_frobenius_apply]
        fin_cases j <;> fin_cases i <;> simp [e],
      Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_zero, sub_zero]
    rw [intVal_padic_eq hp_ne, ← zpow_one (p : ℚ_[p]), padic_p_zpow_valuation (p := p) 1]
  exact ⟨hL₀, hL₁, hL₀_dim, hlines, hL₀_h.1, hL₀_n, hL₀_h.2, hL₁_h.1, hL₁_n,
    hM_h.1, hM_n, hM_h.2⟩


end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.FontaineTheory.ColmezFontaineAdmissible
