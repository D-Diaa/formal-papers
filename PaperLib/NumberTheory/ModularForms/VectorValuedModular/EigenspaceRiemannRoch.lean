/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CanonicalDivisorForm
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.GaloisAction
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.ModularFormDivisor

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Hilbert 90 Descent and Riemann–Roch Identification for Character Eigenspaces

For finite-index subgroups `Γ ≤ H ≤ SL(2, ℤ)` with `Γ.Normal` and `Γ ≤ Γ(3)`, a weight `k ≥ 0`,
a nonzero reference form `e ∈ M_k(Γ)`, and a character `χ : H →* ℂˣ` trivial on `Γ` and satisfying
`χ(-1) = (-1)^k` whenever `-1 ∈ H`, this module:

1. Constructs the left 1-cocycle `characterCocycle h := (χ h : ℂ) • (e ∣[k] h⁻¹) / e` on
   `H / (Γ.withCenter ∩ H)` and trivializes it via Dedekind's linear independence of characters
   (`exists_cocycle_trivializer`), yielding `u ∈ M(X(Γ))ˣ` with `galoisAut Γ h u = b(h) * u`.
2. Forms the `H`-invariant twisted divisor `D_u := D_e - div(u)` on `X(Γ)` and descends it to the
   floor divisors `floorDivisor` (`⌊D_u / e_P⌋`) and `floorCuspDivisor` (`⌊(D_u - C_Γ) / e_P⌋`) on
   `X(H)`.
3. Proves `ℂ`-linear equivalences
   `L(floorDivisor) ≃ₗ[ℂ] modularFormEigenspace Γ H χ k` and
   `L(floorCuspDivisor) ≃ₗ[ℂ] cuspFormEigenspace Γ H χ k`.

## References

- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §3.5 and §7.5.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.6.
- E. Freitag, *Complex Analysis 2*, Springer, 2011.
-/

public noncomputable section

open ModularForm

namespace PaperLib.VectorValuedModular

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian AlgebraicGeometry
open Filter Topology Complex
open scoped MatrixGroups ModularForm Manifold Pointwise

/-! ### 1. Constant Cusp Width for Normal Subgroups -/

theorem jMapToSphere_galoisConj (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    jMapToSphere Γ (galoisConj Γ g x) = jMapToSphere Γ x := by
  have hcont1 : Continuous (jMapToSphere Γ ∘ galoisConj Γ g) :=
    (jMapToSphere Γ).holomorphic.continuous.comp (mdifferentiable_galoisConj Γ g).continuous
  have hcont2 : Continuous (jMapToSphere Γ) := (jMapToSphere Γ).holomorphic.continuous
  have hdense : Dense (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) :=
    dense_range_ofQuotient (Γ := Γ.map sl2zToPSL2R)
  have hEq : Set.EqOn (jMapToSphere Γ ∘ galoisConj Γ g) (jMapToSphere Γ)
      (Set.range (ofQuotient (Γ := Γ.map sl2zToPSL2R))) := by
    rintro _ ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h z =>
      simp only [Function.comp_apply, galoisConj_ofQuotient, jMapToSphere_apply]
      congr 1
      rw [compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofQuotient]
      congr 1
      apply Quotient.sound
      change MulAction.orbitRel (psl2zToPSL2R.range : Subgroup PSL(2, ℝ)) ℍ (g⁻¹ • z) z
      rw [MulAction.orbitRel_apply]
      refine ⟨⟨sl2zToPSL2R g⁻¹, TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨g⁻¹, rfl⟩⟩, ?_⟩
      exact UpperHalfPlane.sl2zToPSL2R_smul g⁻¹ z
  exact congrFun (Continuous.ext_on hdense hcont1 hcont2 hEq) x

theorem cuspWidth_mul_of_normal (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    (g γ : SL(2, ℤ)) :
    cuspWidth Γ (Γ.cuspOrbitOfSL2Z (g * γ)) = cuspWidth Γ (Γ.cuspOrbitOfSL2Z γ) := by
  have hcomp : (jMapToSphere Γ : (Γ.map sl2zToPSL2R).CompactifiedQuotient → _) ∘
      galoisConj Γ g⁻¹ = jMapToSphere Γ :=
    funext fun y ↦ jMapToSphere_galoisConj Γ g⁻¹ y
  have hmul := RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt
    (f := galoisConj Γ g⁻¹) (g := jMapToSphere Γ) (x := ofCusp (Γ.cuspOrbitOfSL2Z γ))
    (Filter.Eventually.of_forall fun y ↦ (jMapToSphere Γ).holomorphic y)
    (Filter.Eventually.of_forall fun y ↦ mdifferentiable_galoisConj Γ g⁻¹ y)
  rw [hcomp, galoisConj_ofCusp, inv_inv, localMultiplicity_galoisConj, mul_one] at hmul
  rw [cuspWidth_eq_localMultiplicity, cuspWidth_eq_localMultiplicity]
  exact hmul.symm

/-! ### 2. The Left 1-Cocycle and Hilbert 90 Trivialization -/

/-- Left 1-cocycle `b(h) = χ(h) · (e ∣[k] h⁻¹) / e` in `M(X(Γ))` for `h ∈ H`. -/
def characterCocycle {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (h : H) :
    MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  (χ h : ℂ) • quotMeromorphic hΓ (modularFormSlash h.1⁻¹ e) e

theorem characterCocycle_def {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (h : H) :
    characterCocycle hΓ χ e h = (χ h : ℂ) • quotMeromorphic hΓ (modularFormSlash h.1⁻¹ e) e := by
  rfl

theorem characterCocycle_ne_zero {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) (h : H) :
    characterCocycle hΓ χ e h ≠ 0 := by
  rw [characterCocycle]
  exact smul_ne_zero (Units.ne_zero (χ h))
    ((quotMeromorphic_eq_zero_iff hΓ he).not.mpr (modularFormSlash_ne_zero h.1⁻¹ he))

theorem characterCocycle_mul {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) (h₁ h₂ : H) :
    characterCocycle hΓ χ e (h₁ * h₂) =
      galoisAut Γ h₁.1 (characterCocycle hΓ χ e h₂) * characterCocycle hΓ χ e h₁ := by
  rw [characterCocycle, characterCocycle, characterCocycle, map_smul,
    galoisAut_quotMeromorphic hΓ h₁.1 _ he, smul_mul_smul_comm,
    ← modularFormSlash_mul, quotMeromorphic_mul_cancel hΓ _ _ _
      (modularFormSlash_ne_zero h₁.1⁻¹ he) he]
  have hinv : (h₁ * h₂).1⁻¹ = h₂.1⁻¹ * h₁.1⁻¹ := by simp [_root_.mul_inv_rev]
  have hχ : (χ (h₁ * h₂) : ℂ) = (χ h₂ : ℂ) * (χ h₁ : ℂ) := by
    rw [map_mul, Units.val_mul, mul_comm]
  rw [hinv, hχ]

theorem quotMeromorphic_self {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    quotMeromorphic hΓ e e = 1 := by
  have hmul := quotMeromorphic_mul_cancel hΓ e e e he he
  have hne : quotMeromorphic hΓ e e ≠ 0 := (quotMeromorphic_eq_zero_iff hΓ he).not.mpr he
  exact mul_right_cancel₀ hne (by simpa using hmul)

theorem characterCocycle_of_mem_withCenter {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal] (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H)
    {k : ℤ} (χ : H →* ℂˣ) (hχΓ : ∀ γ : H, γ.1 ∈ Γ → χ γ = 1)
    (hχneg : ∀ h : H, h.1 = (-1 : SL(2, ℤ)) → (χ h : ℂ) = (-1 : ℂ) ^ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {h : H} (hh : h.1 ∈ Γ.withCenter) :
    characterCocycle hΓ χ e h = 1 := by
  rw [characterCocycle]
  obtain ⟨γ, hγ, hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hh
  rcases hcase with hEq | hNeg
  · have hχ1 : χ h = 1 := hχΓ h (hEq ▸ hγ)
    have hslash : modularFormSlash h.1⁻¹ e = e :=
      modularFormSlash_of_mem (Γ.inv_mem (hEq ▸ hγ)) e
    rw [hχ1, Units.val_one, one_smul, hslash, quotMeromorphic_self hΓ he]
  · have hneg1_mem : (-1 : SL(2, ℤ)) ∈ H := by
      have hmul : h.1 * γ⁻¹ = (-1 : SL(2, ℤ)) := by rw [hNeg]; simp
      rw [← hmul]
      exact H.mul_mem h.2 (H.inv_mem (hle hγ))
    let neg1H : H := ⟨-1, hneg1_mem⟩
    let γH : H := ⟨γ, hle hγ⟩
    have hh_eq : h = neg1H * γH := Subtype.ext (by simp [neg1H, γH, hNeg])
    have hχh : (χ h : ℂ) = (-1 : ℂ) ^ k := by
      rw [hh_eq, map_mul, hχΓ γH hγ, mul_one]
      exact hχneg neg1H rfl
    have hinv_eq : h.1⁻¹ = γ⁻¹ * (-1 : SL(2, ℤ)) := by rw [hNeg]; simp
    have hslash : modularFormSlash h.1⁻¹ e = ((-1 : ℂ) ^ k) • e := by
      rw [hinv_eq, modularFormSlash_mul, modularFormSlash_of_mem (Γ.inv_mem hγ) e,
        modularFormSlash_neg_one]
    rw [hχh, hslash, quotMeromorphic_smul hΓ _ _ he, quotMeromorphic_self hΓ he, smul_smul]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, _root_.zpow_mul]
      norm_num
    rw [hsq, one_smul]

/-- **Hilbert 90 Cocycle Trivializer**: there exists a nonzero `u ∈ M(X(Γ))` satisfying
`galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u` for all `h : H`. -/
theorem exists_cocycle_trivializer {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ}
    (χ : H →* ℂˣ) (hχΓ : ∀ γ : H, γ.1 ∈ Γ → χ γ = 1)
    (hχneg : ∀ h : H, h.1 = (-1 : SL(2, ℤ)) → (χ h : ℂ) = (-1 : ℂ) ^ k)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0) :
    ∃ u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient,
      u ≠ 0 ∧ ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u := by
  let L := MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient
  let N : Subgroup H := Γ.withCenter.subgroupOf H
  have hwc_norm : Γ.withCenter.Normal := by
    constructor
    intro n hn g
    obtain ⟨γ, hγ, h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hn
    rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
    refine ⟨g * γ * g⁻¹, (inferInstance : Γ.Normal).conj_mem γ hγ g, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  have : N.Normal := inferInstance
  let Q := H ⧸ N
  have : N.FiniteIndex := inferInstance
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let φH : H →* (L ≃ₐ[ℂ] L) := (galoisAut Γ).comp H.subtype
  let σQ : Q →* (L ≃ₐ[ℂ] L) :=
    QuotientGroup.lift N φH (fun h hh ↦ galoisAut_eq_one_of_mem_withCenter hh)
  have hσQ_inj : Function.Injective σQ := by
    intro q₁ q₂ hq
    rw [← mul_inv_eq_one]
    have hq1 : σQ (q₁ * q₂⁻¹) = 1 := by rw [map_mul, map_inv, hq, mul_inv_cancel]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (q₁ * q₂⁻¹)
    rw [← hh] at hq1 ⊢
    rw [QuotientGroup.eq_one_iff]
    exact mem_withCenter_of_galoisAut_eq_one hq1
  let b : H → L := characterCocycle hΓ χ e
  have hb_wd : ∀ h₁ h₂ : H, h₁⁻¹ * h₂ ∈ N → b h₁ = b h₂ := by
    intro h₁ h₂ hrel
    have hrel' : (h₁⁻¹ * h₂ : H).1 ∈ Γ.withCenter := hrel
    have heq : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
    rw [heq]
    have hmul := characterCocycle_mul hΓ χ he h₁ (h₁⁻¹ * h₂)
    have h1 := characterCocycle_of_mem_withCenter hΓ hle χ hχΓ hχneg he hrel'
    rw [h1, map_one, one_mul] at hmul
    exact hmul.symm
  let bQ : Q → L := Quotient.lift b (fun h₁ h₂ hrel ↦
    hb_wd h₁ h₂ ((QuotientGroup.leftRel_apply).mp hrel))
  have hbQ_ne : ∀ q : Q, bQ q ≠ 0 := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact characterCocycle_ne_zero hΓ χ he h
  have hbQ_mul : ∀ q₁ q₂ : Q, bQ (q₁ * q₂) = σQ q₁ (bQ q₂) * bQ q₁ := by
    intro q₁ q₂
    obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact characterCocycle_mul hΓ χ he h₁ h₂
  -- Apply Dedekind's linear independence of monoid homomorphisms `σQ q : L →* L`.
  let emb : Q → (L →* L) := fun q ↦ (σQ q).toRingEquiv.toMonoidHom
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    apply hσQ_inj
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun m : L →* L ↦ m x) h
  have hli : LinearIndependent L (fun q : Q ↦ (emb q : L → L)) :=
    (linearIndependent_monoidHom L L).comp emb hemb_inj
  have hne_fn : (∑ q : Q, (bQ q)⁻¹ • (emb q : L → L)) ≠ 0 := by
    intro hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun q ↦ (bQ q)⁻¹) hzero 1
    exact inv_ne_zero (hbQ_ne 1) hcoeff
  have hex : ∃ x : L, (∑ q : Q, (bQ q)⁻¹ * σQ q x) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_fn
    funext x
    change (∑ q : Q, ((bQ q)⁻¹ • (emb q : L → L))) x = 0
    rw [Finset.sum_apply]
    simpa [Pi.smul_apply, smul_eq_mul, emb] using hall x
  obtain ⟨x, hx⟩ := hex
  refine ⟨∑ q : Q, (bQ q)⁻¹ * σQ q x, hx, ?_⟩
  intro h
  set q₀ : Q := QuotientGroup.mk h
  change σQ q₀ (∑ q : Q, (bQ q)⁻¹ * σQ q x) = bQ q₀ * ∑ q : Q, (bQ q)⁻¹ * σQ q x
  rw [map_sum, Finset.mul_sum]
  have hterm : ∀ q : Q, σQ q₀ ((bQ q)⁻¹ * σQ q x) =
      bQ q₀ * ((bQ (q₀ * q))⁻¹ * σQ (q₀ * q) x) := by
    intro q
    rw [map_mul, map_inv₀]
    have hcoc : bQ (q₀ * q) = σQ q₀ (bQ q) * bQ q₀ := hbQ_mul q₀ q
    have hinv_eq : (σQ q₀ (bQ q))⁻¹ = bQ q₀ * (bQ (q₀ * q))⁻¹ := by
      have hne2 : bQ (q₀ * q) ≠ 0 := hbQ_ne (q₀ * q)
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_assoc, mul_comm (σQ q₀ (bQ q)) (bQ q₀), mul_comm (bQ q₀) (σQ q₀ (bQ q)),
        ← hcoc, mul_inv_cancel₀ hne2]
    have hmul_act : σQ q₀ (σQ q x) = σQ (q₀ * q) x := by rw [map_mul]; rfl
    rw [hinv_eq, hmul_act, mul_assoc]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft q₀) _ _ (fun _ ↦ rfl)

/-! ### 3. Twisted Divisor `D_u` and Its `H`-Invariance -/

/-- The `H`-invariant twisted divisor `D_u = D_e - div(u)` on `X(Γ)`. -/
def twistedDivisor {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0) :
    Divisor ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
  divisorOfModularForm hΓ hk e he -
    Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 u hu)

theorem twistedDivisor_def {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0) :
    twistedDivisor hΓ hk e he u hu =
      divisorOfModularForm hΓ hk e he -
        Divisor.principal (isFunctionField_meromorphicFunction Γ) (Units.mk0 u hu) := by
  rfl

theorem ord_quotMeromorphic_slash_eq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (g : SL(2, ℤ)) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (pointPlaceEquiv Γ x).ord (quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e) =
      (divisorOfModularForm hΓ hk e he).coeff (pointPlaceEquiv Γ (galoisConj Γ g x)) -
        (divisorOfModularForm hΓ hk e he).coeff (pointPlaceEquiv Γ x) := by
  have hge : modularFormSlash g⁻¹ e ≠ 0 := modularFormSlash_ne_zero g⁻¹ he
  have hqne : quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e ≠ 0 :=
    (quotMeromorphic_eq_zero_iff hΓ he).not.mpr hge
  have hord := pointPlaceEquiv_ord Γ x hqne
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z =>
      rw [order_quotMeromorphic_ofQuotient hΓ hge he z] at hord
      have hord_int : (pointPlaceEquiv Γ (ofQuotient (Quotient.mk _ z))).ord
          (quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e) =
          TauCeti.orderOfVanishingAt (modularFormSlash g⁻¹ e : ℍ → ℂ) z -
            TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z := WithTop.coe_injective hord
      rw [hord_int, galoisConj_ofQuotient, coeff_divisorOfModularForm_ofQuotient,
        coeff_divisorOfModularForm_ofQuotient]
      have hdet : 0 < ((mapGL ℝ g⁻¹ : GL (Fin 2) ℝ).val).det := by
        have h1 : ((mapGL ℝ g⁻¹ : GL (Fin 2) ℝ).val).det = 1 := by
          rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
          exact ((SpecialLinearGroup.map (algebraMap ℤ ℝ)) g⁻¹).prop
        linarith
      have hslash := TauCeti.orderOfVanishingAt_slash (k := k) (e : ℍ → ℂ) hdet z
      have hsmul : (mapGL ℝ g⁻¹ : GL (Fin 2) ℝ) • z = g⁻¹ • z := rfl
      rw [hsmul] at hslash
      rw [modularFormSlash_coe]
      exact congrArg (· - TauCeti.orderOfVanishingAt (e : ℍ → ℂ) z) hslash
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C
    rw [order_quotMeromorphic_ofCusp hΓ hge he γ] at hord
    have hord_int : (pointPlaceEquiv Γ (ofCusp (Γ.cuspOrbitOfSL2Z γ))).ord
        (quotMeromorphic hΓ (modularFormSlash g⁻¹ e) e) =
        (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z γ) : ℝ)
            ((modularFormSlash g⁻¹ e : ℍ → ℂ) ∣[k] γ) : ℤ) -
          (TauCeti.qExpansionOrderAtCusp (cuspWidth Γ (Γ.cuspOrbitOfSL2Z γ) : ℝ)
            ((e : ℍ → ℂ) ∣[k] γ) : ℤ) := WithTop.coe_injective hord
    rw [hord_int, galoisConj_ofCusp, coeff_divisorOfModularForm_ofCusp,
      coeff_divisorOfModularForm_ofCusp, cuspWidth_mul_of_normal Γ g⁻¹ γ]
    have hslash : ((modularFormSlash g⁻¹ e : ℍ → ℂ) ∣[k] γ) = (e : ℍ → ℂ) ∣[k] (g⁻¹ * γ) := by
      rw [modularFormSlash_coe, ← SlashAction.slash_mul]
    rw [hslash]

theorem coeff_twistedDivisor_galoisConj {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal] (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (h : H) (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ (galoisConj Γ h.1 x)) =
      (twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x) := by
  simp only [twistedDivisor, WeilDivisor.coeff_sub, Divisor.coeff_principal, Units.val_mk0]
  have hord_u : (pointPlaceEquiv Γ (galoisConj Γ h.1 x)).ord u =
      (pointPlaceEquiv Γ x).ord (characterCocycle hΓ χ e h) + (pointPlaceEquiv Γ x).ord u := by
    rw [← place_ord_galoisAut h.1 x hu, hu_coc h,
      Place.ord_mul _ (characterCocycle_ne_zero hΓ χ he h) hu]
  have hord_b : (pointPlaceEquiv Γ x).ord (characterCocycle hΓ χ e h) =
      (pointPlaceEquiv Γ x).ord (quotMeromorphic hΓ (modularFormSlash h.1⁻¹ e) e) := by
    have hqne : quotMeromorphic hΓ (modularFormSlash h.1⁻¹ e) e ≠ 0 :=
      (quotMeromorphic_eq_zero_iff hΓ he).not.mpr (modularFormSlash_ne_zero h.1⁻¹ he)
    have hcalg : algebraMap ℂ (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)
        (χ h : ℂ) ≠ 0 := map_ne_zero_iff _ (algebraMap ℂ _).injective |>.mpr (Units.ne_zero (χ h))
    rw [characterCocycle, Algebra.smul_def, Place.ord_mul _ hcalg hqne,
      Place.ord_algebraMap, zero_add]
  rw [hord_u, hord_b, ord_quotMeromorphic_slash_eq hΓ hk e he h.1 x]
  ring

/-! ### 4. Fibers of `X(Γ) → X(H)` and Floor Divisors `floorDivisor`, `floorCuspDivisor` -/

theorem compactifiedQuotientMap_surjective {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H) :
    Function.Surjective (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) := by
  intro y
  cases y with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z => exact ⟨ofQuotient (Quotient.mk _ z), by simp [compactifiedQuotientMap_ofQuotient]⟩
  | ofCusp C =>
    obtain ⟨g, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    refine ⟨ofCusp (Γ.cuspOrbitOfSL2Z g), ?_⟩
    rw [compactifiedQuotientMap_ofCusp]
    congr 1
    exact Subtype.ext (by simp [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val])

theorem exists_galoisConj_eq_of_map_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal] (hle : Γ ≤ H)
    {x₁ x₂ : (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₁ =
      compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₂) :
    ∃ h ∈ H, galoisConj Γ h x₁ = x₂ := by
  cases x₁ with
  | ofQuotient p₁ =>
    cases x₂ with
    | ofCusp C₂ =>
      simp [compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofCusp] at hmap
    | ofQuotient p₂ =>
      induction p₁ using Quotient.inductionOn with
      | h z₁ =>
        induction p₂ using Quotient.inductionOn with
        | h z₂ =>
          simp only [compactifiedQuotientMap_ofQuotient] at hmap
          have hq : MulAction.orbitRel (H.map sl2zToPSL2R) ℍ z₁ z₂ :=
            Quotient.exact (CompactifiedQuotient.ofQuotient_injective hmap)
          rw [MulAction.orbitRel_apply] at hq
          obtain ⟨⟨_, ⟨h, hh, rfl⟩⟩, hz⟩ := hq
          refine ⟨h, hh, ?_⟩
          rw [galoisConj_ofQuotient]
          congr 1
          have hz' : h • z₂ = z₁ := by
            rw [← UpperHalfPlane.sl2zToPSL2R_smul]; exact hz
          rw [← hz', inv_smul_smul]
  | ofCusp C₁ =>
    cases x₂ with
    | ofQuotient p₂ =>
      simp [compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofCusp] at hmap
    | ofCusp C₂ =>
      obtain ⟨g₁, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C₁
      obtain ⟨g₂, rfl⟩ := Γ.cuspOrbitOfSL2Z_surjective C₂
      simp only [compactifiedQuotientMap_ofCusp] at hmap
      have hC : Subgroup.cuspOrbitMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
          (Γ.cuspOrbitOfSL2Z g₁) =
          Subgroup.cuspOrbitMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
            (Γ.cuspOrbitOfSL2Z g₂) := by
        injection hmap
      have hval := congrArg Subtype.val hC
      simp only [Subgroup.cuspOrbitMap_val, Subgroup.cuspOrbitOfSL2Z_val] at hval
      have hq : MulAction.orbitRel (H.map sl2zToPSL2R) (OnePoint ℝ)
          (sl2zToPSL2R g₁ • OnePoint.infty) (sl2zToPSL2R g₂ • OnePoint.infty) :=
        Quotient.exact hval
      rw [MulAction.orbitRel_apply] at hq
      obtain ⟨⟨_, ⟨h, hh, rfl⟩⟩, hinf⟩ := hq
      refine ⟨h, hh, ?_⟩
      rw [galoisConj_ofCusp]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.cuspOrbitOfSL2Z_val]
      congr 1
      change sl2zToPSL2R h • (sl2zToPSL2R g₂ • (OnePoint.infty : OnePoint ℝ)) =
        sl2zToPSL2R g₁ • OnePoint.infty at hinf
      rw [map_mul, mul_smul, ← hinf, map_inv, inv_smul_smul]

theorem coeff_twistedDivisor_eq_of_map_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal] (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3)
    (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k) (χ : H →* ℂˣ)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    {x₁ x₂ : (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₁ =
      compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₂) :
    (twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x₁) =
      (twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x₂) := by
  obtain ⟨h, hh, rfl⟩ := exists_galoisConj_eq_of_map_eq hle hmap
  exact (coeff_twistedDivisor_galoisConj hΓ hk χ he hu hu_coc ⟨h, hh⟩ x₁).symm

theorem localMultiplicity_compactifiedQuotientMap_eq_of_map_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal] (hle : Γ ≤ H)
    {x₁ x₂ : (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₁ =
      compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₂) :
    localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x₁ =
      localMultiplicity
        (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x₂ := by
  obtain ⟨h, hh, rfl⟩ := exists_galoisConj_eq_of_map_eq hle hmap
  have hcomp : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ∘
      galoisConj Γ h = compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) :=
    funext fun y ↦ galoisConj_map hle hh y
  have hmul := RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt
    (f := galoisConj Γ h)
    (g := compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) (x := x₁)
    (Filter.Eventually.of_forall fun y ↦ mdifferentiable_compactifiedQuotientMap _ y)
    (Filter.Eventually.of_forall fun y ↦ mdifferentiable_galoisConj Γ h y)
  rw [hcomp, localMultiplicity_galoisConj, mul_one] at hmul
  exact hmul

theorem localMultiplicity_compactifiedQuotientMap_pos {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    0 < localMultiplicity
      (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x := by
  have hpos := RiemannSurface.localMultiplicity_pos (jMapToSphere Γ) x
  rw [localMultiplicity_jMapToSphere_eq_mul_compactifiedQuotientMap hle x] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-- Arbitrary chosen lift of `y ∈ X(H)` to `X(Γ)` along `compactifiedQuotientMap`. -/
def liftPoint {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (y : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  Classical.choose (compactifiedQuotientMap_surjective hle y)

@[simp]
theorem compactifiedQuotientMap_liftPoint {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (y : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) (liftPoint hle y) = y :=
  Classical.choose_spec (compactifiedQuotientMap_surjective hle y)

/-- Common ramification index of `X(Γ) → X(H)` at any point over `y ∈ X(H)`. -/
def ramIdx {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (y : (H.map sl2zToPSL2R).CompactifiedQuotient) : ℕ :=
  localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
    (liftPoint hle y)

theorem ramIdx_pos {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] (hle : Γ ≤ H)
    (y : (H.map sl2zToPSL2R).CompactifiedQuotient) : 0 < ramIdx hle y :=
  localMultiplicity_compactifiedQuotientMap_pos hle (liftPoint hle y)

theorem ramIdx_eq_localMultiplicity {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] (hle : Γ ≤ H)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    ramIdx hle (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x) =
      localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x :=
  localMultiplicity_compactifiedQuotientMap_eq_of_map_eq hle
    (compactifiedQuotientMap_liftPoint hle _)

/-- The floor divisor `⌊D_u / e_P⌋` on `X(H)` controlling `modularFormEigenspace Γ H χ k`. -/
def floorDivisor {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (_hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Divisor ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  classical
  let D := twistedDivisor hΓ hk e he u hu
  let S : Finset (Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)) :=
    D.support.image (fun Q ↦ pointPlaceEquiv H
      (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        ((pointPlaceEquiv Γ).symm Q)))
  exact Finsupp.onFinset S (fun P ↦
    let y := (pointPlaceEquiv H).symm P
    Int.ediv (D.coeff (pointPlaceEquiv Γ (liftPoint hle y))) (ramIdx hle y : ℤ)) (by
    intro P hP
    dsimp only [S]
    rw [Finset.mem_image]
    let y := (pointPlaceEquiv H).symm P
    refine ⟨pointPlaceEquiv Γ (liftPoint hle y), ?_, ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro h0
      apply hP
      change Int.ediv (D.coeff (pointPlaceEquiv Γ (liftPoint hle y))) (ramIdx hle y : ℤ) = 0
      have h0' : D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) = 0 := h0
      rw [h0']; exact Int.zero_ediv _
    · simp only [Equiv.symm_apply_apply, compactifiedQuotientMap_liftPoint,
        Equiv.apply_symm_apply, y])

theorem coeff_floorDivisor {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (floorDivisor hΓ hle hk χ e he u hu hu_coc).coeff
        (pointPlaceEquiv H (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)) =
      Int.ediv ((twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x))
        (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          x : ℤ) := by
  change Int.ediv _ _ = _
  simp only [Equiv.symm_apply_apply]
  rw [coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
      (compactifiedQuotientMap_liftPoint hle _),
    ramIdx_eq_localMultiplicity hle x]

/-- The cusp floor divisor `⌊(D_u - C_Γ) / e_P⌋` on `X(H)` controlling `cuspFormEigenspace`. -/
def floorCuspDivisor {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (_hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Divisor ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  classical
  let D := twistedDivisor hΓ hk e he u hu - cuspDivisor Γ
  let S : Finset (Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)) :=
    D.support.image (fun Q ↦ pointPlaceEquiv H
      (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)
        ((pointPlaceEquiv Γ).symm Q)))
  exact Finsupp.onFinset S (fun P ↦
    let y := (pointPlaceEquiv H).symm P
    Int.ediv (D.coeff (pointPlaceEquiv Γ (liftPoint hle y))) (ramIdx hle y : ℤ)) (by
    intro P hP
    dsimp only [S]
    rw [Finset.mem_image]
    let y := (pointPlaceEquiv H).symm P
    refine ⟨pointPlaceEquiv Γ (liftPoint hle y), ?_, ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro h0
      apply hP
      change Int.ediv (D.coeff (pointPlaceEquiv Γ (liftPoint hle y))) (ramIdx hle y : ℤ) = 0
      have h0' : D.coeff (pointPlaceEquiv Γ (liftPoint hle y)) = 0 := h0
      rw [h0']; exact Int.zero_ediv _
    · simp only [Equiv.symm_apply_apply, compactifiedQuotientMap_liftPoint,
        Equiv.apply_symm_apply, y])

theorem coeff_cuspDivisor_eq_of_map_eq {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (hle : Γ ≤ H)
    {x₁ x₂ : (Γ.map sl2zToPSL2R).CompactifiedQuotient}
    (hmap : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₁ =
      compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x₂) :
    (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x₁) =
      (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x₂) := by
  cases x₁ with
  | ofQuotient p₁ =>
    cases x₂ with
    | ofQuotient p₂ =>
      induction p₁ using Quotient.inductionOn with
      | h z₁ =>
        induction p₂ using Quotient.inductionOn with
        | h z₂ =>
          rw [coeff_cuspDivisor_ofQuotient, coeff_cuspDivisor_ofQuotient]
    | ofCusp C₂ =>
      simp [compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofCusp] at hmap
  | ofCusp C₁ =>
    cases x₂ with
    | ofQuotient p₂ =>
      simp [compactifiedQuotientMap_ofQuotient, compactifiedQuotientMap_ofCusp] at hmap
    | ofCusp C₂ =>
      rw [coeff_cuspDivisor_ofCusp, coeff_cuspDivisor_ofCusp]

theorem coeff_floorCuspDivisor {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc).coeff
        (pointPlaceEquiv H (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)) =
      Int.ediv (((twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x)) -
          (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x))
        (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
          x : ℤ) := by
  change Int.ediv ((twistedDivisor hΓ hk e he u hu - cuspDivisor Γ).coeff _) _ = _
  simp only [Equiv.symm_apply_apply, WeilDivisor.coeff_sub]
  rw [coeff_twistedDivisor_eq_of_map_eq hΓ hle hk χ he hu hu_coc
      (compactifiedQuotientMap_liftPoint hle _),
    coeff_cuspDivisor_eq_of_map_eq hle (compactifiedQuotientMap_liftPoint hle _),
    ramIdx_eq_localMultiplicity hle x]

/-! ### 5. Riemann–Roch Linear Equivalences for `modularFormEigenspace` and `cuspFormEigenspace` -/

private lemma int_add_ediv_nonneg_iff {a b : ℤ} {e : ℕ} (he : 0 < e) :
    0 ≤ a + Int.ediv b (e : ℤ) ↔ 0 ≤ (e : ℤ) * a + b := by
  have heZ : (0 : ℤ) < (e : ℤ) := Int.natCast_pos.mpr he
  constructor
  · intro h
    have h1 : -a ≤ Int.ediv b (e : ℤ) := by linarith
    have h2 : (-a) * (e : ℤ) ≤ b := (Int.le_ediv_iff_mul_le heZ).mp h1
    linarith
  · intro h
    have h1 : (-a) * (e : ℤ) ≤ b := by linarith
    have h2 : -a ≤ Int.ediv b (e : ℤ) := (Int.le_ediv_iff_mul_le heZ).mpr h1
    linarith

private lemma comap_mul_inv_mem_rr_iff {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :
    ψ ∈ riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc) ↔
      compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ * u⁻¹ ∈
        riemannRochSpace (divisorOfModularForm hΓ hk e he) := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · have hcomap_ne : compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ ≠ 0 :=
      fun h0 ↦ hψ (compactifiedQuotientComap_injective _ (h0.trans (map_zero _).symm))
    have hprod_ne : compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ *
        u⁻¹ ≠ 0 := mul_ne_zero hcomap_ne (inv_ne_zero hu)
    rw [mem_riemannRochSpace_iff_neg_le_ord hψ, mem_riemannRochSpace_iff_neg_le_ord hprod_ne]
    constructor
    · intro hH Q
      obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective Q
      have hx := hH (pointPlaceEquiv H
        (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x))
      rw [coeff_floorDivisor hΓ hle hk χ e he u hu hu_coc x] at hx
      have hpos := localMultiplicity_compactifiedQuotientMap_pos hle x
      have hx' : 0 ≤ (pointPlaceEquiv H
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)).ord ψ +
          Int.ediv ((twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x))
            (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
              x : ℤ) := by linarith
      have hx'' := (int_add_ediv_nonneg_iff hpos).mp hx'
      rw [Place.ord_mul _ hcomap_ne (inv_ne_zero hu), Place.ord_inv _ u,
        place_ord_compactifiedQuotientComap hle x hψ]
      simp only [twistedDivisor, WeilDivisor.coeff_sub, Divisor.coeff_principal,
        Units.val_mk0] at hx''
      linarith
    · intro hΓ' P
      obtain ⟨y, rfl⟩ := (pointPlaceEquiv H).surjective P
      set x := liftPoint hle y
      have hxy : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x = y :=
        compactifiedQuotientMap_liftPoint hle y
      have hx := hΓ' (pointPlaceEquiv Γ x)
      rw [Place.ord_mul _ hcomap_ne (inv_ne_zero hu), Place.ord_inv _ u,
        place_ord_compactifiedQuotientComap hle x hψ, hxy] at hx
      rw [← hxy, coeff_floorDivisor hΓ hle hk χ e he u hu hu_coc x, hxy]
      have hpos := localMultiplicity_compactifiedQuotientMap_pos hle x
      have hx' : 0 ≤ (localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x : ℤ) *
            (pointPlaceEquiv H y).ord ψ +
          (twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x) := by
        simp only [twistedDivisor, WeilDivisor.coeff_sub, Divisor.coeff_principal, Units.val_mk0]
        linarith
      have hx'' := (int_add_ediv_nonneg_iff hpos).mpr hx'
      linarith

private lemma comap_mul_inv_mem_rr_cusp_iff {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :
    ψ ∈ riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc) ↔
      compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ * u⁻¹ ∈
        riemannRochSpace (divisorOfModularForm hΓ hk e he - cuspDivisor Γ) := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · have hcomap_ne : compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ ≠ 0 :=
      fun h0 ↦ hψ (compactifiedQuotientComap_injective _ (h0.trans (map_zero _).symm))
    have hprod_ne : compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ *
        u⁻¹ ≠ 0 := mul_ne_zero hcomap_ne (inv_ne_zero hu)
    rw [mem_riemannRochSpace_iff_neg_le_ord hψ, mem_riemannRochSpace_iff_neg_le_ord hprod_ne]
    constructor
    · intro hH Q
      obtain ⟨x, rfl⟩ := (pointPlaceEquiv Γ).surjective Q
      have hx := hH (pointPlaceEquiv H
        (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x))
      rw [coeff_floorCuspDivisor hΓ hle hk χ e he u hu hu_coc x] at hx
      have hpos := localMultiplicity_compactifiedQuotientMap_pos hle x
      have hx' : 0 ≤ (pointPlaceEquiv H
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x)).ord ψ +
          Int.ediv ((twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x) -
              (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x))
            (localMultiplicity (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle))
              x : ℤ) := by linarith
      have hx'' := (int_add_ediv_nonneg_iff hpos).mp hx'
      rw [Place.ord_mul _ hcomap_ne (inv_ne_zero hu), Place.ord_inv _ u,
        place_ord_compactifiedQuotientComap hle x hψ, WeilDivisor.coeff_sub]
      simp only [twistedDivisor, WeilDivisor.coeff_sub, Divisor.coeff_principal,
        Units.val_mk0] at hx''
      linarith
    · intro hΓ' P
      obtain ⟨y, rfl⟩ := (pointPlaceEquiv H).surjective P
      set x := liftPoint hle y
      have hxy : compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle) x = y :=
        compactifiedQuotientMap_liftPoint hle y
      have hx := hΓ' (pointPlaceEquiv Γ x)
      rw [Place.ord_mul _ hcomap_ne (inv_ne_zero hu), Place.ord_inv _ u,
        place_ord_compactifiedQuotientComap hle x hψ, hxy, WeilDivisor.coeff_sub] at hx
      rw [← hxy, coeff_floorCuspDivisor hΓ hle hk χ e he u hu hu_coc x, hxy]
      have hpos := localMultiplicity_compactifiedQuotientMap_pos hle x
      have hx' : 0 ≤ (localMultiplicity
          (compactifiedQuotientMap (Subgroup.map_mono (f := sl2zToPSL2R) hle)) x : ℤ) *
            (pointPlaceEquiv H y).ord ψ +
          ((twistedDivisor hΓ hk e he u hu).coeff (pointPlaceEquiv Γ x) -
            (cuspDivisor Γ).coeff (pointPlaceEquiv Γ x)) := by
        simp only [twistedDivisor, WeilDivisor.coeff_sub, Divisor.coeff_principal, Units.val_mk0]
        linarith
      have hx'' := (int_add_ediv_nonneg_iff hpos).mpr hx'
      linarith

private lemma mem_modularFormEigenspace_iff_galois_invariant {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (χ : H →* ℂˣ)
    {e : ModularForm (Γ.map (mapGL ℝ)) k} (he : e ≠ 0)
    {u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient} (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    f ∈ modularFormEigenspace Γ H χ k ↔
      ∀ h ∈ H, galoisAut Γ h (quotMeromorphic hΓ f e * u) = quotMeromorphic hΓ f e * u := by
  rw [mem_modularFormEigenspace_iff]
  constructor
  · intro hf h hh
    let hH : H := ⟨h, hh⟩
    have hfinv : modularFormSlash h⁻¹ f = ((χ hH)⁻¹ : ℂ) • f := by
      have := hf hH⁻¹
      simpa [map_inv] using this
    rw [map_mul, galoisAut_quotMeromorphic hΓ h f he, hu_coc hH, characterCocycle,
      hfinv, quotMeromorphic_smul hΓ _ _ (modularFormSlash_ne_zero h⁻¹ he),
      ← mul_assoc, smul_mul_smul_comm, quotMeromorphic_mul_cancel hΓ _ _ _
        (modularFormSlash_ne_zero h⁻¹ he) he]
    have hcancel : (χ hH : ℂ)⁻¹ * (χ hH : ℂ) = 1 :=
      inv_mul_cancel₀ (Units.ne_zero (χ hH))
    rw [hcancel, one_smul]
  · intro hinv h
    have hact := hinv h.1⁻¹ (H.inv_mem h.2)
    have hinv_coe : (h⁻¹ : H).1 = h.1⁻¹ := rfl
    rw [map_mul, galoisAut_quotMeromorphic hΓ h.1⁻¹ f he, inv_inv, ← hinv_coe, hu_coc h⁻¹,
      characterCocycle, hinv_coe, inv_inv, ← mul_assoc] at hact
    have hact' : quotMeromorphic hΓ (modularFormSlash h.1 f) (modularFormSlash h.1 e) *
        ((χ h⁻¹ : ℂ) • quotMeromorphic hΓ (modularFormSlash h.1 e) e) =
        quotMeromorphic hΓ f e :=
      mul_right_cancel₀ hu hact
    rw [mul_smul_comm, quotMeromorphic_mul_cancel hΓ _ _ _
      (modularFormSlash_ne_zero h.1 he) he] at hact'
    have hsmul : quotMeromorphic hΓ (modularFormSlash h.1 f) e =
        quotMeromorphic hΓ ((χ h : ℂ) • f) e := by
      rw [quotMeromorphic_smul hΓ _ _ he, ← hact', smul_smul, map_inv, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ (Units.ne_zero (χ h)), one_smul]
    have h0 : quotMeromorphic hΓ (modularFormSlash h.1 f - (χ h : ℂ) • f) e = 0 := by
      have hsub : modularFormSlash h.1 f - (χ h : ℂ) • f =
          modularFormSlash h.1 f + (-1 : ℂ) • ((χ h : ℂ) • f) := by
        ext z; simp [sub_eq_add_neg]
      rw [hsub, quotMeromorphic_add hΓ _ _ he, quotMeromorphic_smul hΓ _ _ he, hsmul]
      simp
    exact sub_eq_zero.mp ((quotMeromorphic_eq_zero_iff hΓ he).mp h0)

private def rrToModularFormEigenspaceFun {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc)) :
    modularFormEigenspace Γ H χ k :=
  let eqΓ := modularFormEquivRiemannRochSpace hΓ hk e he
  let f := eqΓ.symm ⟨compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 *
    u⁻¹, (comap_mul_inv_mem_rr_iff hΓ hle hk χ he hu hu_coc ψ.1).mp ψ.2⟩
  ⟨f, (mem_modularFormEigenspace_iff_galois_invariant hΓ χ he hu hu_coc f).mpr fun h hh ↦ by
    have hf_quot : quotMeromorphic hΓ f e =
        compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 * u⁻¹ := by
      rw [← modularFormEquivRiemannRochSpace_apply hΓ hk e he f]
      exact congrArg Subtype.val (eqΓ.apply_symm_apply _)
    rw [hf_quot, mul_assoc, inv_mul_cancel₀ hu, mul_one]
    exact galoisAut_compactifiedQuotientComap hle hh ψ.1⟩

private lemma quotMeromorphic_rrToModularFormEigenspaceFun {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc)) :
    quotMeromorphic hΓ (rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ).1 e =
      compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 * u⁻¹ := by
  rw [← modularFormEquivRiemannRochSpace_apply hΓ hk e he]
  exact congrArg Subtype.val
    ((modularFormEquivRiemannRochSpace hΓ hk e he).apply_symm_apply _)

private theorem rrToModularFormEigenspaceFun_add {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ₁ ψ₂ : riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc)) :
    rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc (ψ₁ + ψ₂) =
      rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₁ +
        rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₂ := by
  apply Subtype.ext
  apply (modularFormEquivRiemannRochSpace hΓ hk e he).injective
  apply Subtype.ext
  rw [Submodule.coe_add, map_add, Submodule.coe_add,
    modularFormEquivRiemannRochSpace_apply, modularFormEquivRiemannRochSpace_apply,
    modularFormEquivRiemannRochSpace_apply,
    quotMeromorphic_rrToModularFormEigenspaceFun, quotMeromorphic_rrToModularFormEigenspaceFun,
    quotMeromorphic_rrToModularFormEigenspaceFun, Submodule.coe_add, map_add, add_mul]

private theorem rrToModularFormEigenspaceFun_smul {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (c : ℂ) (ψ : riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc)) :
    rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc (c • ψ) =
      c • rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ := by
  apply Subtype.ext
  apply (modularFormEquivRiemannRochSpace hΓ hk e he).injective
  apply Subtype.ext
  rw [Submodule.coe_smul, _root_.map_smul, Submodule.coe_smul,
    modularFormEquivRiemannRochSpace_apply, modularFormEquivRiemannRochSpace_apply,
    quotMeromorphic_rrToModularFormEigenspaceFun, quotMeromorphic_rrToModularFormEigenspaceFun,
    Submodule.coe_smul, _root_.map_smul, smul_mul_assoc]

private theorem rrToModularFormEigenspaceFun_bijective {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Function.Bijective (rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc) := by
  refine ⟨fun ψ₁ ψ₂ hEq ↦ Subtype.ext ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hq : quotMeromorphic hΓ
        (rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₁).1 e =
        quotMeromorphic hΓ
          (rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₂).1 e :=
      congrArg (fun x : modularFormEigenspace Γ H χ k ↦ quotMeromorphic hΓ x.1 e) hEq
    rw [quotMeromorphic_rrToModularFormEigenspaceFun,
      quotMeromorphic_rrToModularFormEigenspaceFun] at hq
    exact compactifiedQuotientComap_injective _ (mul_right_cancel₀ (inv_ne_zero hu) hq)
  · have hinv := (mem_modularFormEigenspace_iff_galois_invariant hΓ χ he hu hu_coc f).mp hf
    obtain ⟨ψ, hψeq⟩ := (mem_range_compactifiedQuotientComap_iff hle
      (quotMeromorphic hΓ f e * u)).mp hinv
    have hψmem : ψ ∈ riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc) := by
      rw [comap_mul_inv_mem_rr_iff hΓ hle hk χ he hu hu_coc, hψeq, mul_assoc,
        mul_inv_cancel₀ hu, mul_one, ← modularFormEquivRiemannRochSpace_apply hΓ hk e he f]
      exact (modularFormEquivRiemannRochSpace hΓ hk e he f).2
    refine ⟨⟨ψ, hψmem⟩, Subtype.ext <|
      (modularFormEquivRiemannRochSpace hΓ hk e he).injective <| Subtype.ext ?_⟩
    rw [modularFormEquivRiemannRochSpace_apply, modularFormEquivRiemannRochSpace_apply,
      quotMeromorphic_rrToModularFormEigenspaceFun, hψeq, mul_assoc, mul_inv_cancel₀ hu, mul_one]

/-- **Riemann–Roch Identification for `modularFormEigenspace`**:
`L(floorDivisor) ≃ₗ[ℂ] modularFormEigenspace Γ H χ k`. -/
def riemannRochEquivModularFormEigenspace {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    riemannRochSpace (floorDivisor hΓ hle hk χ e he u hu hu_coc) ≃ₗ[ℂ]
      modularFormEigenspace Γ H χ k :=
  LinearEquiv.ofBijective
    { toFun := rrToModularFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc
      map_add' := rrToModularFormEigenspaceFun_add hΓ hle hk χ e he u hu hu_coc
      map_smul' := rrToModularFormEigenspaceFun_smul hΓ hle hk χ e he u hu hu_coc }
    (rrToModularFormEigenspaceFun_bijective hΓ hle hk χ e he u hu hu_coc)

private def rrToCuspFormEigenspaceFun {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc)) :
    cuspFormEigenspace Γ H χ k :=
  let eqΓ := cuspFormEquivRiemannRochSpace hΓ hk e he
  let f := eqΓ.symm ⟨compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 *
    u⁻¹, (comap_mul_inv_mem_rr_cusp_iff hΓ hle hk χ he hu hu_coc ψ.1).mp ψ.2⟩
  have hf_eig : CuspForm.toModularFormₗ f ∈ modularFormEigenspace Γ H χ k :=
    (mem_modularFormEigenspace_iff_galois_invariant hΓ χ he hu hu_coc _).mpr fun h hh ↦ by
      have hf_quot : quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e =
          compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 * u⁻¹ := by
        rw [← cuspFormEquivRiemannRochSpace_apply hΓ hk e he f]
        exact congrArg Subtype.val (eqΓ.apply_symm_apply _)
      rw [hf_quot, mul_assoc, inv_mul_cancel₀ hu, mul_one]
      exact galoisAut_compactifiedQuotientComap hle hh ψ.1
  ⟨f, (mem_cuspFormEigenspace_iff χ k f).mpr fun h ↦ CuspForm.toModularFormₗ_injective (by
    rw [toModularForm_cuspFormSlash, _root_.map_smul]
    exact (mem_modularFormEigenspace_iff χ k _).mp hf_eig h)⟩

private lemma quotMeromorphic_rrToCuspFormEigenspaceFun {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ : riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc)) :
    quotMeromorphic hΓ
        (CuspForm.toModularFormₗ
          (rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ).1) e =
      compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hle) ψ.1 * u⁻¹ := by
  rw [← cuspFormEquivRiemannRochSpace_apply hΓ hk e he]
  exact congrArg Subtype.val
    ((cuspFormEquivRiemannRochSpace hΓ hk e he).apply_symm_apply _)

private theorem rrToCuspFormEigenspaceFun_add {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (ψ₁ ψ₂ : riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc)) :
    rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc (ψ₁ + ψ₂) =
      rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₁ +
        rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₂ := by
  apply Subtype.ext
  apply (cuspFormEquivRiemannRochSpace hΓ hk e he).injective
  apply Subtype.ext
  rw [Submodule.coe_add, map_add, Submodule.coe_add,
    cuspFormEquivRiemannRochSpace_apply, cuspFormEquivRiemannRochSpace_apply,
    cuspFormEquivRiemannRochSpace_apply,
    quotMeromorphic_rrToCuspFormEigenspaceFun, quotMeromorphic_rrToCuspFormEigenspaceFun,
    quotMeromorphic_rrToCuspFormEigenspaceFun, Submodule.coe_add, map_add, add_mul]

private theorem rrToCuspFormEigenspaceFun_smul {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u)
    (c : ℂ) (ψ : riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc)) :
    rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc (c • ψ) =
      c • rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ := by
  apply Subtype.ext
  apply (cuspFormEquivRiemannRochSpace hΓ hk e he).injective
  apply Subtype.ext
  rw [Submodule.coe_smul, _root_.map_smul, Submodule.coe_smul,
    cuspFormEquivRiemannRochSpace_apply, cuspFormEquivRiemannRochSpace_apply,
    quotMeromorphic_rrToCuspFormEigenspaceFun, quotMeromorphic_rrToCuspFormEigenspaceFun,
    Submodule.coe_smul, _root_.map_smul, smul_mul_assoc]

private theorem rrToCuspFormEigenspaceFun_bijective {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    Function.Bijective (rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc) := by
  refine ⟨fun ψ₁ ψ₂ hEq ↦ Subtype.ext ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have hq : quotMeromorphic hΓ
        (CuspForm.toModularFormₗ
          (rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₁).1) e =
        quotMeromorphic hΓ
          (CuspForm.toModularFormₗ
            (rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc ψ₂).1) e :=
      congrArg
        (fun x : cuspFormEigenspace Γ H χ k ↦ quotMeromorphic hΓ (CuspForm.toModularFormₗ x.1) e)
        hEq
    rw [quotMeromorphic_rrToCuspFormEigenspaceFun,
      quotMeromorphic_rrToCuspFormEigenspaceFun] at hq
    exact compactifiedQuotientComap_injective _ (mul_right_cancel₀ (inv_ne_zero hu) hq)
  · have hfM : CuspForm.toModularFormₗ f ∈ modularFormEigenspace Γ H χ k :=
      (mem_modularFormEigenspace_iff χ k _).mpr fun h ↦ by
        rw [← toModularForm_cuspFormSlash, (mem_cuspFormEigenspace_iff χ k f).mp hf h,
          _root_.map_smul]
    have hinv := (mem_modularFormEigenspace_iff_galois_invariant hΓ χ he hu hu_coc _).mp hfM
    obtain ⟨ψ, hψeq⟩ := (mem_range_compactifiedQuotientComap_iff hle
      (quotMeromorphic hΓ (CuspForm.toModularFormₗ f) e * u)).mp hinv
    have hψmem : ψ ∈ riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc) := by
      rw [comap_mul_inv_mem_rr_cusp_iff hΓ hle hk χ he hu hu_coc, hψeq, mul_assoc,
        mul_inv_cancel₀ hu, mul_one, ← cuspFormEquivRiemannRochSpace_apply hΓ hk e he f]
      exact (cuspFormEquivRiemannRochSpace hΓ hk e he f).2
    refine ⟨⟨ψ, hψmem⟩, Subtype.ext <|
      (cuspFormEquivRiemannRochSpace hΓ hk e he).injective <| Subtype.ext ?_⟩
    rw [cuspFormEquivRiemannRochSpace_apply, cuspFormEquivRiemannRochSpace_apply,
      quotMeromorphic_rrToCuspFormEigenspaceFun, hψeq, mul_assoc, mul_inv_cancel₀ hu, mul_one]

/-- **Riemann–Roch Identification for `cuspFormEigenspace`**:
`L(floorCuspDivisor) ≃ₗ[ℂ] cuspFormEigenspace Γ H χ k`. -/
def riemannRochEquivCuspFormEigenspace {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hle : Γ ≤ H) {k : ℤ} (hk : 0 ≤ k)
    (χ : H →* ℂˣ) (e : ModularForm (Γ.map (mapGL ℝ)) k) (he : e ≠ 0)
    (u : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (hu : u ≠ 0)
    (hu_coc : ∀ h : H, galoisAut Γ h.1 u = characterCocycle hΓ χ e h * u) :
    riemannRochSpace (floorCuspDivisor hΓ hle hk χ e he u hu hu_coc) ≃ₗ[ℂ]
      cuspFormEigenspace Γ H χ k :=
  LinearEquiv.ofBijective
    { toFun := rrToCuspFormEigenspaceFun hΓ hle hk χ e he u hu hu_coc
      map_add' := rrToCuspFormEigenspaceFun_add hΓ hle hk χ e he u hu hu_coc
      map_smul' := rrToCuspFormEigenspaceFun_smul hΓ hle hk χ e he u hu hu_coc }
    (rrToCuspFormEigenspaceFun_bijective hΓ hle hk χ e he u hu hu_coc)

end PaperLib.VectorValuedModular
