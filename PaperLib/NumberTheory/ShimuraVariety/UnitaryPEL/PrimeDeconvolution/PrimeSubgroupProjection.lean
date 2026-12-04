/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DeconvolvedHeightBound
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ArtinReciprocityDecomp
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius

/-!
# CM-Reflex Galois Subgroup Character Orthogonality and Prime-Power Hecke Layer-Cake Deconvolution

Establishes finite-abelian Galois subgroup character orthogonality on `Gal(E / ℚ)` relative to any
subgroup `H_sub ≤ cmInflatedSubgroup ιK` (including proper subgroups), Artin reciprocity pullback
to classical complex Dirichlet characters modulo `cond`, exact prime-power and prime-plus-tail
deconvolution of `coprimeSubgroupJetDiff`, `krChebyshevDiff`, `krLayerCakeSum - normRepCycleSum`,
and `jetAvg - normRepCycleSum`, and closed index-`2` subfield witnesses on `ℚ(√(-3)) ↪ ℚ(ζ₁₂)`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* E. Artin, *Beweis des allgemeinen Reziprozitätsgesetzes*, Abh. Math. Sem. Univ. Hamburg **5**
  (1927), 353–363.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties II: Global theory*,
  J. Reine Angew. Math. **697** (2014), 91–157.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public section

open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
  CmReflexSubgroup ImaginaryCmDescent QuadraticPrimeSplit CauchyDerivativeBound
  CmReflexEquivar ArtinCosetSum RamanujanTailBound
open scoped BigOperators IsMulCommutative NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.PrimeDeconvolution.PrimeSubgroupProjection

/-! ### 1. Finite-Abelian Subgroup Dual and Exact CM-Reflex Character Projection -/

section SubgroupCharacterProjection

/-- Finite set of all complex linear characters `χ : G →* ℂˣ` trivial on `H ≤ G`. -/
@[expose] noncomputable def subgroupCharFinset (G : Type*) [Group G] [Finite G]
    [IsMulCommutative G] (H : Subgroup G) : Finset (G →* ℂˣ) :=
  let _ : CommGroup G := { mul_comm := mul_comm' }
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent G),
      Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite⟩, rootsOfUnity.isCyclic ℂ _⟩
  let instF : Finite (G →* ℂˣ) :=
    Finite.of_equiv G (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm
  @Finset.filter (G →* ℂˣ) (fun χ ↦ H ≤ χ.ker) (Classical.decPred _)
    (@Finset.univ _ (@Fintype.ofFinite (G →* ℂˣ) instF))

/-- Membership characterization for `subgroupCharFinset G H`. -/
theorem mem_subgroupCharFinset {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    (H : Subgroup G) (χ : G →* ℂˣ) : χ ∈ subgroupCharFinset G H ↔ H ≤ χ.ker := by
  unfold subgroupCharFinset; dsimp only
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp only [Finset.mem_univ, true_and]

private theorem hasEnoughRoots_exponent (G : Type*) [Group G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent G),
    Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite⟩, rootsOfUnity.isCyclic ℂ _⟩

/-- Cardinality identity `|(subgroupCharFinset G H)| = |G ⧸ H|`. -/
theorem card_subgroupCharFinset (G : Type*) [Group G] [Finite G] [IsMulCommutative G]
    (H : Subgroup G) : (subgroupCharFinset G H).card = Nat.card (G ⧸ H) := by
  let _ : CommGroup G := { mul_comm := mul_comm' }
  have _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ := hasEnoughRoots_exponent G
  let e : {χ // χ ∈ subgroupCharFinset G H} ≃ (MonoidHom.domRestrictHom H ℂˣ).ker :=
    { toFun := fun x ↦ ⟨x.1, MonoidHom.mem_ker.mpr <| MonoidHom.ext fun u ↦
        ((mem_subgroupCharFinset H x.1).mp x.2) u.2⟩
      invFun := fun y ↦ ⟨y.1, (mem_subgroupCharFinset H y.1).mpr fun u hu ↦
        MonoidHom.mem_ker.mpr (DFunLike.congr_fun (MonoidHom.mem_ker.mp y.2) ⟨u, hu⟩)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← CommGroup.card_domRestrictHom_ker ℂ H, ← Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem norm_unit_char_apply {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖((χ g : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨k, hk0, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0.ne').mp <| by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hgk, map_one, Units.val_one, norm_one]

private theorem star_unit_char_apply {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    star ((χ g : ℂˣ) : ℂ) = ((χ g⁻¹ : ℂˣ) : ℂ) :=
  mul_left_cancel₀ (χ g).ne_zero <| by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unit_char_apply χ g,
      one_pow, Complex.ofReal_one, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one]

/-- **First Subgroup Character Orthogonality**: summing `(χ g : ℂ)` over characters trivial on `H`
yields `|G ⧸ H|` when `g ∈ H` and `0` when `g ∉ H`. -/
theorem sum_subgroupCharFinset_eq {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    (H : Subgroup G) (g : G) :
    (g ∈ H → ∑ χ ∈ subgroupCharFinset G H, ((χ g : ℂˣ) : ℂ) = (Nat.card (G ⧸ H) : ℂ)) ∧
    (g ∉ H → ∑ χ ∈ subgroupCharFinset G H, ((χ g : ℂˣ) : ℂ) = 0) := by
  let _ : CommGroup G := { mul_comm := mul_comm' }
  have _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ := hasEnoughRoots_exponent G
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hc : ∀ χ ∈ subgroupCharFinset G H, ((χ g : ℂˣ) : ℂ) = 1 := fun χ hχ ↦ by
      rw [((mem_subgroupCharFinset H χ).mp hχ) hg, Units.val_one]
    rw [← card_subgroupCharFinset G H, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  · obtain ⟨χ₀, hχ₀H, hχ₀g⟩ : ∃ χ₀ : G →* ℂˣ, (∀ y ∈ H, χ₀ y = 1) ∧ χ₀ g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hg ((CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) H g).mp hall)
    have hshift : ((χ₀ g : ℂˣ) : ℂ) * ∑ χ ∈ subgroupCharFinset G H, ((χ g : ℂˣ) : ℂ) =
        ∑ χ ∈ subgroupCharFinset G H, ((χ g : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun χ _ ↦ χ₀ * χ)
        (fun χ hχ ↦ (mem_subgroupCharFinset H _).mpr fun y hy ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.mul_apply, hχ₀H y hy,
            ((mem_subgroupCharFinset H χ).mp hχ) hy, one_mul])
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun ψ hψ ↦ ⟨χ₀⁻¹ * ψ, (mem_subgroupCharFinset H _).mpr fun y hy ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ₀H y hy, inv_one,
            ((mem_subgroupCharFinset H ψ).mp hψ) hy, one_mul],
          MonoidHom.ext fun y ↦ by simp⟩)
        fun _ _ ↦ by rw [MonoidHom.mul_apply, Units.val_mul]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self] :
      (((χ₀ g : ℂˣ) : ℂ) - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr fun h ↦ hχ₀g (Units.ext h))

/-- **Second Subgroup Character Orthogonality**: summing `(χ g : ℂ)` over `g ∈ subSet Φ` yields
`|Φ|` when `Φ ≤ χ.ker` and `0` otherwise. -/
theorem sum_subSet_char_eq {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    (Φ : Subgroup G) (χ : G →* ℂˣ) :
    (Φ ≤ χ.ker → ∑ g ∈ subSet Φ, ((χ g : ℂˣ) : ℂ) = ((subSet Φ).card : ℂ)) ∧
    (¬ Φ ≤ χ.ker → ∑ g ∈ subSet Φ, ((χ g : ℂˣ) : ℂ) = 0) := by
  refine ⟨fun hker ↦ ?_, fun hker ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun g hg ↦ by rw [hker ((mem_subSet Φ g).mp hg), Units.val_one],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  · obtain ⟨g₀, hg₀Φ, hg₀ne⟩ : ∃ g₀ ∈ Φ, χ g₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hker fun y hy ↦ hall y hy
    have hshift : ((χ g₀ : ℂˣ) : ℂ) * ∑ g ∈ subSet Φ, ((χ g : ℂˣ) : ℂ) =
        ∑ g ∈ subSet Φ, ((χ g : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun g _ ↦ g₀ * g)
        (fun g hg ↦ (mem_subSet Φ _).mpr (Φ.mul_mem hg₀Φ ((mem_subSet Φ g).mp hg)))
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun h hh ↦ ⟨g₀⁻¹ * h, (mem_subSet Φ _).mpr
          (Φ.mul_mem (Φ.inv_mem hg₀Φ) ((mem_subSet Φ h).mp hh)), mul_inv_cancel_left g₀ h⟩)
        fun _ _ ↦ by rw [map_mul, Units.val_mul]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self] :
      (((χ g₀ : ℂˣ) : ℂ) - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ne (Units.ext h))

/-- Non-trivial CM-reflex character dual: characters trivial on `H_sub` but not on `Φ_K`. -/
@[expose] noncomputable def nonTrivialCmDual {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) : Finset ((E ≃ₐ[ℚ] E) →* ℂˣ) :=
  @Finset.filter ((E ≃ₐ[ℚ] E) →* ℂˣ) (fun χ ↦ ¬ cmInflatedSubgroup ιK ≤ χ.ker)
    (Classical.decPred _) (subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub)

/-- Membership characterization for `nonTrivialCmDual ιK H_sub`. -/
theorem mem_nonTrivialCmDual {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) :
    χ ∈ nonTrivialCmDual ιK H_sub ↔ H_sub ≤ χ.ker ∧ ¬ cmInflatedSubgroup ιK ≤ χ.ker := by
  change χ ∈ @Finset.filter _ (fun ψ ↦ ¬ cmInflatedSubgroup ιK ≤ ψ.ker)
    (Classical.decPred _) (subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub) ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_subgroupCharFinset]

/-- Every character in `nonTrivialCmDual ιK H_sub` is non-trivial (`χ ≠ 1`). -/
theorem ne_one_of_mem_nonTrivialCmDual {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] {ιK : K →ₐ[ℚ] E}
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} {χ : (E ≃ₐ[ℚ] E) →* ℂˣ}
    (hχ : χ ∈ nonTrivialCmDual ιK H_sub) : χ ≠ 1 := by
  rintro rfl; exact ((mem_nonTrivialCmDual ιK H_sub 1).mp hχ).2 fun _ _ ↦ rfl

private theorem nonTrivialCmDual_eq_sdiff {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    [DecidableEq ((E ≃ₐ[ℚ] E) →* ℂˣ)] : nonTrivialCmDual ιK H_sub =
      subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub \
        subgroupCharFinset (E ≃ₐ[ℚ] E) (cmInflatedSubgroup ιK) := by
  ext χ; rw [mem_nonTrivialCmDual, Finset.mem_sdiff, mem_subgroupCharFinset, mem_subgroupCharFinset]

private theorem subgroupCharFinset_cm_subset {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] {ιK : K →ₐ[ℚ] E} {H_sub : Subgroup (E ≃ₐ[ℚ] E)}
    (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) :
    subgroupCharFinset (E ≃ₐ[ℚ] E) (cmInflatedSubgroup ιK) ⊆
      subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub := fun χ hχ ↦
  (mem_subgroupCharFinset H_sub χ).mpr (hH_sub.trans ((mem_subgroupCharFinset _ χ).mp hχ))

/-- Exact cardinality `|(nonTrivialCmDual ιK H_sub)| = 2 * (descendedCmDegree ιK H_sub - 1)`. -/
theorem card_nonTrivialCmDual.{u} {K E : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E] [IsCMField E]
    [IsAbelianGalois ℚ E] (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) :
    (nonTrivialCmDual ιK H_sub).card = 2 * (descendedCmDegree ιK H_sub - 1) := by
  classical
  have hdegH : 2 * descendedCmDegree ιK H_sub = Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) := by
    simpa [descendedCmDegree_def] using
      two_mul_cmSubgroupQuotientDegree_eq_card_quotient hdiscr ιK H_sub hH_sub
  have hdegΦ : 2 = Nat.card ((E ≃ₐ[ℚ] E) ⧸ cmInflatedSubgroup ιK) := by
    have h1 := descendedCmDegree_self ιK; rw [descendedCmDegree_def] at h1
    simpa [h1] using two_mul_cmSubgroupQuotientDegree_eq_card_quotient hdiscr ιK _ le_rfl
  rw [nonTrivialCmDual_eq_sdiff, Finset.card_sdiff_of_subset (subgroupCharFinset_cm_subset hH_sub),
    card_subgroupCharFinset, card_subgroupCharFinset, ← hdegH, ← hdegΦ]
  have h1 := one_le_descendedCmDegree ιK hH_sub; omega

/-- Conjugate CM-reflex Fourier coefficient `∑_{g ∈ Φ_K} f(g) * star (χ g)`. -/
@[expose] noncomputable def cmFourierCoeff {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (f : (E ≃ₐ[ℚ] E) → ℂ) (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) : ℂ :=
  ∑ g ∈ cmSet ιK, f g * star ((χ g : ℂˣ) : ℂ)

/-- Layer-`k` CM-reflex Fourier coefficient for the threshold profile `1_{ν(g) + 1 ≤ k}`. -/
@[expose] noncomputable def cmLayerFourierCoeff {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (ν : (E ≃ₐ[ℚ] E) → ℕ) (k : ℕ)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) : ℂ :=
  cmFourierCoeff ιK (fun g ↦ if ν g + 1 ≤ k then 1 else 0) χ

/-- Universal norm bound `‖cmLayerFourierCoeff ιK ν k χ‖ ≤ |(cmSet ιK)|`. -/
theorem norm_cmLayerFourierCoeff_le_card {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (ν : (E ≃ₐ[ℚ] E) → ℕ) (k : ℕ)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) : ‖cmLayerFourierCoeff ιK ν k χ‖ ≤ ((cmSet ιK).card : ℝ) := by
  unfold cmLayerFourierCoeff cmFourierCoeff
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  rw [norm_mul, star_unit_char_apply, norm_unit_char_apply, mul_one]
  by_cases hk : ν g + 1 ≤ k <;> simp [hk]

private theorem cmConjAut_sq_one (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    cmConjAut E * cmConjAut E = 1 :=
  let φ : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
  AlgEquiv.ext fun x ↦ φ.injective <| by
    change φ (cmConjAut E (cmConjAut E x)) = φ x
    simp only [cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj,
      RingHomCompTriple.comp_apply]

/-- **Exact Off-CM `H_sub`-Average Spectral Formula**: for `H_sub ≤ cmInflatedSubgroup ιK`, the
character sum over `subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub` automatically vanishes on `σ ∈ Φ_K` and
equals the `H_sub`-average along `cmReflexPartner ιK 1 σ` on `σ ∉ Φ_K`. -/
theorem cm_off_subgroupAvg_eq_char_sum.{u} {K E : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E] [IsCMField E]
    [IsAbelianGalois ℚ E] (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (f : (E ≃ₐ[ℚ] E) → ℂ) (σ : E ≃ₐ[ℚ] E) :
    let charSum : ℂ := (2 * ((cmSet ιK).card : ℂ))⁻¹ *
      ∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
        cmFourierCoeff ιK f χ * ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ σ : ℂˣ) : ℂ)
    (σ ∈ cmInflatedSubgroup ιK → charSum = 0) ∧
    (σ ∉ cmInflatedSubgroup ιK →
      ((subSet H_sub).card : ℂ)⁻¹ * ∑ u ∈ subSet H_sub, f (u⁻¹ * cmReflexPartner ιK 1 σ) =
        charSum) := by
  intro charSum
  have hswap : ∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
        cmFourierCoeff ιK f χ * ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ σ : ℂˣ) : ℂ) =
      ∑ g ∈ cmSet ιK, f g * ∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
          ((χ (σ⁻¹ * cmConjAut E * g⁻¹) : ℂˣ) : ℂ) := by
    unfold cmFourierCoeff
    have hpush : ∀ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
        (∑ g ∈ cmSet ιK, f g * star ((χ g : ℂˣ) : ℂ)) * ((χ (cmConjAut E) : ℂˣ) : ℂ) *
            star ((χ σ : ℂˣ) : ℂ) =
          ∑ g ∈ cmSet ιK, f g * ((χ (σ⁻¹ * cmConjAut E * g⁻¹) : ℂˣ) : ℂ) := fun χ _ ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [star_unit_char_apply, star_unit_char_apply, map_mul, map_mul, Units.val_mul,
          Units.val_mul]; ring
    rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have h2cm : (Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) : ℂ) * ((subSet H_sub).card : ℂ) =
      2 * ((cmSet ιK).card : ℂ) := by
    have hdeg : 2 * descendedCmDegree ιK H_sub = Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) := by
      simpa [descendedCmDegree_def] using
        two_mul_cmSubgroupQuotientDegree_eq_card_quotient hdiscr ιK H_sub hH_sub
    exact_mod_cast (by rw [← hdeg, mul_assoc, (card_cm_mul ιK hH_sub).2] :
      Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) * (subSet H_sub).card = 2 * (cmSet ιK).card)
  have hH_ne : ((subSet H_sub).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (subSet_pos H_sub).ne'
  have hquot_div : (2 * ((cmSet ιK).card : ℂ))⁻¹ * (Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) : ℂ) =
      ((subSet H_sub).card : ℂ)⁻¹ := mul_right_cancel₀ hH_ne <| by
    rw [inv_mul_cancel₀ hH_ne, mul_assoc, h2cm, inv_mul_cancel₀ (mul_ne_zero two_ne_zero
      (Nat.cast_ne_zero.mpr (cmSet_pos ιK).ne'))]
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · dsimp only [charSum]; rw [hswap]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g hg ↦ ?_)
    rw [(sum_subgroupCharFinset_eq H_sub _).2 fun hmem ↦ by
      have h1 := (cmInflatedSubgroup ιK).mul_mem hσ
        ((cmInflatedSubgroup ιK).mul_mem (hH_sub hmem) ((mem_cmSet ιK g).mp hg))
      simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left] at h1
      exact cmConjAut_notMem_cmInflatedSubgroup hdiscr ιK h1, mul_zero]
  · classical
    dsimp only [charSum]; rw [hswap]
    have hτΦ := (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr ιK
      (cmInflatedSubgroup ιK).one_mem σ).mpr hσ
    have hsum_eq : ∑ g ∈ cmSet ιK, f g * ∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
            ((χ (σ⁻¹ * cmConjAut E * g⁻¹) : ℂˣ) : ℂ) =
          (Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) : ℂ) *
            ∑ u ∈ subSet H_sub, f (u⁻¹ * cmReflexPartner ιK 1 σ) := by
      rw [Finset.mul_sum]
      trans ∑ g ∈ (cmSet ιK).filter (fun g ↦ σ⁻¹ * cmConjAut E * g⁻¹ ∈ H_sub),
          (Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) : ℂ) * f g
      · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun g _ ↦ by
          by_cases hmem : σ⁻¹ * cmConjAut E * g⁻¹ ∈ H_sub
          · rw [ite_eq_left hmem, (sum_subgroupCharFinset_eq H_sub _).1 hmem, mul_comm]
          · rw [ite_eq_right hmem, (sum_subgroupCharFinset_eq H_sub _).2 hmem, mul_zero]
      · symm; refine Finset.sum_bij (fun u _ ↦ u⁻¹ * cmReflexPartner ιK 1 σ)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨(mem_cmSet ιK _).mpr ((cmInflatedSubgroup ιK).mul_mem
            ((cmInflatedSubgroup ιK).inv_mem (hH_sub ((mem_subSet H_sub u).mp hu))) hτΦ), by
            rw [cmReflexPartner_apply, one_mul, mul_inv_rev, inv_inv, ← mul_assoc,
              mul_inv_cancel, one_mul]; exact (mem_subSet H_sub u).mp hu⟩)
          (fun _ _ _ _ h ↦ inv_injective (mul_right_cancel h))
          (fun g hg ↦ ⟨σ⁻¹ * cmConjAut E * g⁻¹, (mem_subSet H_sub _).mpr
            (Finset.mem_filter.mp hg).2, by
            rw [cmReflexPartner_apply, one_mul, mul_inv_rev, inv_inv, mul_assoc,
              inv_mul_cancel, mul_one]⟩) fun _ _ ↦ rfl
    rw [hsum_eq, ← mul_assoc, hquot_div]

/-- **CM-Reflex Subgroup-to-CM Spectral Projection**: subtracting the full-CM average from the
`H_sub`-average projects identically onto `nonTrivialCmDual ιK H_sub`. -/
theorem cm_off_subgroupAvg_sub_cmAvg_eq_nonTrivial_sum.{u} {K E : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E] [IsCMField E]
    [IsAbelianGalois ℚ E] (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (f : (E ≃ₐ[ℚ] E) → ℂ) (σ : E ≃ₐ[ℚ] E) :
    let diffSum : ℂ := (2 * ((cmSet ιK).card : ℂ))⁻¹ *
      ∑ χ ∈ nonTrivialCmDual ιK H_sub,
        cmFourierCoeff ιK f χ * ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ σ : ℂˣ) : ℂ)
    (σ ∈ cmInflatedSubgroup ιK → diffSum = 0) ∧
    (σ ∉ cmInflatedSubgroup ιK →
      (((subSet H_sub).card : ℂ)⁻¹ * ∑ u ∈ subSet H_sub, f (u⁻¹ * cmReflexPartner ιK 1 σ) -
        ((cmSet ιK).card : ℂ)⁻¹ * ∑ w ∈ cmSet ιK, f (w⁻¹ * cmReflexPartner ιK 1 σ)) =
        diffSum) := by
  classical
  intro diffSum
  have hH := cm_off_subgroupAvg_eq_char_sum hdiscr ιK hH_sub f σ
  have hΦ := cm_off_subgroupAvg_eq_char_sum hdiscr ιK (le_refl (cmInflatedSubgroup ιK)) f σ
  rw [show subSet (cmInflatedSubgroup ιK) = cmSet ιK from
    Finset.ext fun g ↦ (mem_subSet _ g).trans (mem_cmSet ιK g).symm] at hΦ
  have hdiff_eq : diffSum =
      (2 * ((cmSet ιK).card : ℂ))⁻¹ * (∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E) H_sub,
        cmFourierCoeff ιK f χ * ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ σ : ℂˣ) : ℂ)) -
      (2 * ((cmSet ιK).card : ℂ))⁻¹ * (∑ χ ∈ subgroupCharFinset (E ≃ₐ[ℚ] E)
        (cmInflatedSubgroup ιK), cmFourierCoeff ιK f χ * ((χ (cmConjAut E) : ℂˣ) : ℂ) *
          star ((χ σ : ℂˣ) : ℂ)) := by
    dsimp only [diffSum]; rw [nonTrivialCmDual_eq_sdiff,
      Finset.sum_sdiff_eq_sub (subgroupCharFinset_cm_subset hH_sub), mul_sub]
  exact ⟨fun hσ ↦ by rw [hdiff_eq, hH.1 hσ, hΦ.1 hσ, sub_self],
    fun hσ ↦ by rw [hdiff_eq, ← hH.2 hσ, ← hΦ.2 hσ]⟩

end SubgroupCharacterProjection

/-! ### 2. Artin Pullback to Classical Dirichlet Characters and Ramanujan Prime-Power Tails -/

section ArtinDirichletPullback

/-- Genuine Mathlib `DirichletCharacter ℂ cond` obtained by pulling back a Galois character
`χ : Gal(E / ℚ) →* ℂˣ` trivial on `H_sub` along an Artin Frobenius lift `artinRep`. -/
@[expose] noncomputable def artinDirichletChar {E : Type*} [Field E] [NumberField E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) (hχ : H_sub ≤ χ.ker) : DirichletCharacter ℂ cond :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ χ (artinRep u)
      map_one' := by
        have hker : χ (artinRep 1 * (artinRep 1 * artinRep 1)⁻¹) = 1 := by simpa using hχ (hmul 1 1)
        rw [map_mul, map_inv, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at hker
        exact inv_eq_one.mp hker
      map_mul' := fun u v ↦ by
        have hker : χ (artinRep (u * v) * (artinRep u * artinRep v)⁻¹) = 1 := hχ (hmul u v)
        rw [map_mul, map_inv, map_mul] at hker; exact mul_inv_eq_one.mp hker }

/-- Evaluation of `artinDirichletChar` on a unit `u : (ZMod cond)ˣ`. -/
@[simp]
theorem artinDirichletChar_apply_unit {E : Type*} [Field E] [NumberField E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) (hχ : H_sub ≤ χ.ker) (u : (ZMod cond)ˣ) :
    artinDirichletChar H_sub cond artinRep hmul χ hχ (u : ZMod cond) =
      ((χ (artinRep u) : ℂˣ) : ℂ) :=
  MulChar.ofUnitHom_coe _ u

/-- Under surjectivity of `artinRep` mod `H_sub`, every `χ ≠ 1` gives a non-principal character. -/
theorem artinDirichletChar_ne_one_of_ne_one {E : Type*} [Field E] [NumberField E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hsurj : ∀ σ : E ≃ₐ[ℚ] E, ∃ u : (ZMod cond)ˣ, artinRep u * σ⁻¹ ∈ H_sub)
    {χ : (E ≃ₐ[ℚ] E) →* ℂˣ} (hχ : H_sub ≤ χ.ker) (hne : χ ≠ 1) :
    artinDirichletChar H_sub cond artinRep hmul χ hχ ≠ 1 := by
  intro h1; apply hne; ext σ; obtain ⟨u, hu⟩ := hsurj σ
  have hker : χ (artinRep u * σ⁻¹) = 1 := hχ hu
  rw [map_mul, map_inv, mul_inv_eq_one] at hker
  rw [← hker, ← artinDirichletChar_apply_unit H_sub cond artinRep hmul χ hχ u, h1,
    MulChar.one_apply_coe]; rfl

/-- Conjugate evaluation of `artinDirichletChar` on a prime power `p ^ i` (`p.Coprime cond`). -/
theorem artinDirichletChar_inv_apply_prime_pow {E : Type*} [Field E] [NumberField E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (χ : (E ≃ₐ[ℚ] E) →* ℂˣ) (hχ : H_sub ≤ χ.ker)
    {p : ℕ} (hcop : Nat.Coprime p cond) (i : ℕ) :
    (artinDirichletChar H_sub cond artinRep hmul χ hχ)⁻¹ ((p ^ i : ℕ) : ZMod cond) =
      star ((χ (artinRep ((ZMod.unitOfCoprime p hcop) ^ i)) : ℂˣ) : ℂ) := by
  rw [show ((p ^ i : ℕ) : ZMod cond) = (((ZMod.unitOfCoprime p hcop) ^ i : (ZMod cond)ˣ) :
      ZMod cond) by rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime],
    ← MulChar.star_apply', artinDirichletChar_apply_unit]

/-- Character-twisted Chebyshev prime-power sum `ψ(M, ψ) = ∑_{n=1}^M ψ(n) Λ(n)`. -/
@[expose] noncomputable def dirichletPrimePowSum {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (M : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, ψ (n : ZMod cond) * (ArithmeticFunction.vonMangoldt n : ℂ)

/-- Character-twisted prime sum `θ(M, ψ) = ∑_{p ≤ M} ψ(p) log p`. -/
@[expose] noncomputable def dirichletPrimeSum {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (M : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ψ (p : ZMod cond) * (Real.log (p : ℝ) : ℂ)

/-- Character-twisted `i ≥ 2` Ramanujan prime-power tail. -/
@[expose] noncomputable def dirichletPrimePowTail {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (M : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 2 M,
    if p ^ i ≤ M then ψ ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0

/-- Exact re-indexing of `dirichletPrimePowSum ψ M` as a double prime-power sum. -/
theorem dirichletPrimePowSum_eq_double_sum {cond : ℕ} (ψ : DirichletCharacter ℂ cond) (M : ℕ) :
    dirichletPrimePowSum ψ M = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
      ∑ i ∈ Finset.Icc 1 M,
        if p ^ i ≤ M then ψ ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0 := by
  classical
  unfold dirichletPrimePowSum
  let P := (Finset.range (M + 1)).filter Nat.Prime
  let S : Finset (ℕ × ℕ) := (P ×ˢ Finset.Icc 1 M).filter (fun x ↦ x.1 ^ x.2 ≤ M)
  rw [← Finset.sum_product', show (∑ x ∈ P ×ˢ Finset.Icc 1 M, if x.1 ^ x.2 ≤ M then
        ψ ((x.1 ^ x.2 : ℕ) : ZMod cond) * (Real.log (x.1 : ℝ) : ℂ) else 0) =
      ∑ x ∈ S, ψ ((x.1 ^ x.2 : ℕ) : ZMod cond) * (Real.log (x.1 : ℝ) : ℂ) by
        simp only [S, Finset.sum_filter],
    show ∑ n ∈ Finset.Icc 1 M, ψ (n : ZMod cond) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ n ∈ (Finset.Icc 1 M).filter IsPrimePow,
        ψ (n : ZMod cond) * (ArithmeticFunction.vonMangoldt n : ℂ) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ ↦ by
        by_cases hn : IsPrimePow n
        · rw [ite_eq_left hn]
        · rw [ite_eq_right hn, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,
            Complex.ofReal_zero, mul_zero]]
  symm; refine Finset.sum_bij (fun x _ ↦ x.1 ^ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, i⟩ hx; obtain ⟨hpi, hle⟩ := Finset.mem_filter.mp hx
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hpi).1).2
    have hi1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpi).2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow i p hp.pos, hle⟩,
      hp.isPrimePow.pow (by omega)⟩
  · rintro ⟨p₁, i₁⟩ h₁ ⟨p₂, i₂⟩ h₂ heq
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1).2
    have hi₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).1
    have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp
      (hp₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega : i₁ ≠ 0)))
    subst hp_eq; exact Prod.ext rfl (Nat.pow_right_injective hp₁.two_le heq)
  · intro n hn; obtain ⟨hnI, hpp⟩ := Finset.mem_filter.mp hn; have hnM := (Finset.mem_Icc.mp hnI).2
    obtain ⟨p, i, hp, hi_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpM : p ≤ M := (Nat.le_self_pow hi_pos.ne' p).trans hnM
    have hiM : i ≤ M := (le_of_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hp.two_le i))).trans hnM
    exact ⟨(p, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp⟩, Finset.mem_Icc.mpr ⟨hi_pos, hiM⟩⟩, hnM⟩, rfl⟩
  · rintro ⟨p, i⟩ hx; have hpi := (Finset.mem_filter.mp hx).1
    have hi1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpi).2).1
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hpi).1).2
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- Exact prime plus `i ≥ 2` prime-power tail decomposition of `dirichletPrimePowSum`. -/
theorem dirichletPrimePowSum_eq_prime_add_tail {cond : ℕ} (ψ : DirichletCharacter ℂ cond) (M : ℕ) :
    dirichletPrimePowSum ψ M = dirichletPrimeSum ψ M + dirichletPrimePowTail ψ M := by
  rw [dirichletPrimePowSum_eq_double_sum, dirichletPrimeSum, dirichletPrimePowTail,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hM1 : 1 ≤ M := le_trans (Finset.mem_filter.mp hp).2.one_lt.le hp_le
  rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), pow_one, ite_eq_left hp_le]

private theorem prime_pow_gt_of_exp_gt {p i M : ℕ} (hp : p.Prime) (hMi : M < i) : ¬ p ^ i ≤ M :=
  not_le.mpr (hMi.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le i)))

/-- Ambient-box coprime prime-power representation of `dirichletPrimePowSum ψ M` for `M ≤ N`. -/
theorem dirichletPrimePowSum_eq_ambient {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) {M N : ℕ} (hMN : M ≤ N) :
    dirichletPrimePowSum ψ M =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
        ∑ i ∈ Finset.Icc 1 N,
          if p ^ i ≤ M then ψ ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0 := by
  rw [dirichletPrimePowSum_eq_double_sum, show (∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 M,
          if p ^ i ≤ M then ψ ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0) =
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond),
        ∑ i ∈ Finset.Icc 1 M,
          if p ^ i ≤ M then ψ ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0 by
    symm; refine Finset.sum_subset (fun p hp ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
      fun p hp hnot ↦ Finset.sum_eq_zero fun i hi ↦ by
        split_ifs
        · have hncop : ¬ Nat.Coprime p cond := fun hc ↦ hnot (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hc⟩)
          have hncp : ¬ Nat.Coprime (p ^ i) cond := fun hc ↦ hncop
            ((Nat.coprime_pow_left_iff (by have := (Finset.mem_Icc.mp hi).1; omega) p cond).mp hc)
          rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
        · rfl,
    Finset.sum_congr rfl fun p hp ↦ Finset.sum_subset (Finset.Icc_subset_Icc_right hMN)
      fun i hiN hiM ↦ by
        simp only [Finset.mem_Icc] at hiN hiM
        exact ite_eq_right (prime_pow_gt_of_exp_gt (Finset.mem_filter.mp hp).2.1 (by omega))]
  refine Finset.sum_subset (fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩)
    fun p hpN hpM ↦ Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hpN hpM
      have hMp : M < p := by by_contra hle; exact hpM ⟨by omega, hpN.2⟩
      exact ite_eq_right (not_le.mpr (hMp.trans_le
        (Nat.le_self_pow (by have := (Finset.mem_Icc.mp hi).1; omega) p)))

/-- Elementary nonnegative `i ≥ 2` prime-power mass `∑_{p^i ≤ M, i ≥ 2} log p`. -/
@[expose] noncomputable def primePowTailMass (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 2 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0

/-- **Single-Cutoff Ramanujan Prime-Power Tail Bound**: `primePowTailMass M ≤ √M * log M`. -/
theorem primePowTailMass_le_sqrt_mul_log (M : ℕ) :
    primePowTailMass M ≤ Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
  unfold primePowTailMass
  rcases lt_or_ge M 2 with hM2 | hM2
  · rw [show (Finset.range (M + 1)).filter Nat.Prime = ∅ by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hp⟩; have := hp.two_le; omega, Finset.sum_empty]
    exact mul_nonneg (Real.sqrt_nonneg _) (log_nat_nonneg M)
  · have hM_pos : 0 < M := Nat.lt_of_lt_of_le (by norm_num) hM2
    have hlogM_nn := log_nat_nonneg M
    let Ps := ((Finset.range (M + 1)).filter Nat.Prime).filter (fun p ↦ p ^ 2 ≤ M)
    rw [show (∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
          ∑ i ∈ Finset.Icc 2 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0) =
        ∑ p ∈ Ps, ∑ i ∈ Finset.Icc 2 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0 by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦
        Finset.sum_eq_zero fun i hi ↦ ?_
      have hgt : M < p ^ 2 := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.le_of_not_lt hle⟩)
      have hpow := Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos (Finset.mem_Icc.mp hi).1
      exact ite_eq_right (by omega)]
    have hpt : ∀ p ∈ Ps, (∑ i ∈ Finset.Icc 2 M, if p ^ i ≤ M then Real.log (p : ℝ) else 0) ≤
        Real.log (M : ℝ) := fun p hp ↦ by
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 2 M).filter (fun i ↦ p ^ i ≤ M)).card ≤ Nat.log p M :=
        (Finset.card_le_card (t := Finset.Icc 1 (Nat.log p M)) fun i hi ↦ by
          obtain ⟨hiI, hle⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hiI).1; omega,
            Nat.le_log_of_pow_le hp_pr.one_lt hle⟩).trans (by simp)
      exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (log_nat_nonneg p)).trans_eq
        (Real.log_pow (p : ℝ) (Nat.log p M)).symm).trans (Real.log_le_log
          (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.pow_log_le_self p hM_pos.ne'))
    have hcard_p : Ps.card ≤ Nat.sqrt M :=
      (Finset.card_le_card (t := Finset.Icc 1 (Nat.sqrt M)) fun p hp ↦ by
        obtain ⟨hp1, hsq⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp1).2.pos,
          Nat.le_sqrt.mpr (by simpa [sq] using hsq)⟩).trans (by simp)
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_p) hlogM_nn).trans
        (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le
          (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le M : (Nat.sqrt M) ^ 2 ≤ M)))
          hlogM_nn))

private theorem norm_dirichletPrimePowTail_le_mass {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (M : ℕ) : ‖dirichletPrimePowTail ψ M‖ ≤ primePowTailMass M := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_))
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_nat_nonneg p)]
    exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (log_nat_nonneg p)).trans_eq (one_mul _)
  · rw [norm_zero]

/-- **Dirichlet Character Ramanujan Prime-Power Tail Bound** at a single cutoff `M`. -/
theorem norm_dirichletPrimePowTail_le_sqrt_mul_log {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (M : ℕ) :
    ‖dirichletPrimePowTail ψ M‖ ≤ Real.sqrt (M : ℝ) * Real.log (M : ℝ) :=
  (norm_dirichletPrimePowTail_le_mass ψ M).trans (primePowTailMass_le_sqrt_mul_log M)

/-- **Layer-Summed Ramanujan Prime-Power Tail Bound**: `∑_{k=1}^{K_ord} tail(K/k) ≤ 4 K_ord`. -/
theorem sum_primePowTailMass_layers_le (K_ord : ℕ) :
    ∑ k ∈ Finset.Icc 1 K_ord, primePowTailMass (K_ord / k) ≤ 4 * (K_ord : ℝ) := by
  have hbox : ∀ k ∈ Finset.Icc 1 K_ord, primePowTailMass (K_ord / k) =
      ∑ p ∈ K_ord.primesLE, ∑ i ∈ Finset.Icc 2 K_ord,
        if p ^ i ≤ K_ord / k then Real.log (p : ℝ) else 0 := fun k _ ↦ by
    unfold primePowTailMass; set M := K_ord / k; rw [Nat.primesLE_eq_filter_range K_ord,
      Finset.sum_congr rfl fun p hp ↦ Finset.sum_subset (Finset.Icc_subset_Icc_right
        (Nat.div_le_self K_ord k)) fun i hiK hiM ↦ by
          simp only [Finset.mem_Icc] at hiK hiM
          exact ite_eq_right (prime_pow_gt_of_exp_gt (Finset.mem_filter.mp hp).2 (by omega))]
    refine Finset.sum_subset (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨Nat.lt_of_lt_of_le hp.1 (Nat.add_le_add_right (Nat.div_le_self K_ord k) 1), hp.2⟩)
      fun p hpK hpM ↦ Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hpK hpM
        have hMp : M < p := by by_contra hle; exact hpM ⟨by omega, hpK.2⟩
        exact ite_eq_right (not_le.mpr (hMp.trans_le
          (Nat.le_self_pow (by have := (Finset.mem_Icc.mp hi).1; omega) p)))
  rw [Finset.sum_congr rfl hbox, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  refine (Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i _ ↦
    (sum_Icc_ite_div_le (M := K_ord) (pow_pos (Nat.prime_of_mem_primesLE hp).pos i)
      (log_nat_nonneg p)).trans_eq (by push_cast; ring :
        (K_ord : ℝ) * (Real.log (p : ℝ) / ((p ^ i : ℕ) : ℝ)) =
          (K_ord : ℝ) * ((1 / (p : ℝ)) ^ i * Real.log (p : ℝ)))).trans ?_
  rw [show (∑ p ∈ K_ord.primesLE, ∑ i ∈ Finset.Icc 2 K_ord,
        (K_ord : ℝ) * ((1 / (p : ℝ)) ^ i * Real.log (p : ℝ))) =
      (K_ord : ℝ) * ∑ p ∈ K_ord.primesLE, ∑ i ∈ Finset.Icc 2 K_ord,
        (1 / (p : ℝ)) ^ i * Real.log (p : ℝ) by simp_rw [Finset.mul_sum]]
  exact (mul_le_mul_of_nonneg_left (sum_log_div_prime_pow_ge_two_le K_ord)
    (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

/-- **Layer-Summed Character Tail Bound**: `∑_{k=1}^{K_ord} ‖tail(ψ, K/k)‖ ≤ 4 K_ord`. -/
theorem sum_norm_dirichletPrimePowTail_layers_le {cond : ℕ}
    (ψ : DirichletCharacter ℂ cond) (K_ord : ℕ) :
    ∑ k ∈ Finset.Icc 1 K_ord, ‖dirichletPrimePowTail ψ (K_ord / k)‖ ≤ 4 * (K_ord : ℝ) :=
  (Finset.sum_le_sum fun k _ ↦ norm_dirichletPrimePowTail_le_mass ψ (K_ord / k)).trans
    (sum_primePowTailMass_layers_le K_ord)

end ArtinDirichletPullback

/-! ### 3. Exact Hecke-Character Deconvolution of `coprimeSubgroupJetDiff` -/

section CoprimeJetProjection

/-- Classical Hecke-character prime-sum main term of `coprimeSubgroupJetDiff`. -/
@[expose] noncomputable def coprimeSubgroupPrimeSum {K E : Type*} [Field K] [Field E]
    [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ)
    (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℂ :=
  ((cmSet ιK).card : ℂ)⁻¹ * ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach,
    ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
      dirichletPrimeSum (artinDirichletChar H_sub cond artinRep hmul χ.1
        ((mem_nonTrivialCmDual ιK H_sub χ.1).mp χ.2).1)⁻¹ (K_ord / k)

/-- Prime-power (`i ≥ 2`) Ramanujan tail term of `coprimeSubgroupJetDiff`. -/
@[expose] noncomputable def coprimeSubgroupPrimePowTail {K E : Type*} [Field K] [Field E]
    [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ)
    (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℂ :=
  ((cmSet ιK).card : ℂ)⁻¹ * ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach,
    ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
      dirichletPrimePowTail (artinDirichletChar H_sub cond artinRep hmul χ.1
        ((mem_nonTrivialCmDual ιK H_sub χ.1).mp χ.2).1)⁻¹ (K_ord / k)

private theorem nat_sub_eq_sum_layer_complex {K_ord q v : ℕ} (hq : 0 < q) :
    (((K_ord / q - v : ℕ)) : ℂ) = ∑ k ∈ Finset.Icc 1 K_ord,
      if q ≤ K_ord / k then (if v + 1 ≤ k then (1 : ℂ) else 0) else 0 := by
  have hfilt : (Finset.Icc 1 K_ord).filter (fun k ↦ q ≤ K_ord / k ∧ v + 1 ≤ k) =
      Finset.Icc (v + 1) (K_ord / q) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hdiv, hvk⟩ ↦ ⟨hvk, (Nat.le_div_iff_mul_le hq).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp hdiv)⟩, fun ⟨hvk, hkq⟩ ↦ ?_⟩
    have hk1 : 1 ≤ k := le_trans (Nat.succ_le_succ (Nat.zero_le v)) hvk
    exact ⟨⟨hk1, hkq.trans (Nat.div_le_self K_ord q)⟩,
      (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hkq),
      hvk⟩
  have hsum : (∑ k ∈ Finset.Icc 1 K_ord,
        if q ≤ K_ord / k then (if v + 1 ≤ k then (1 : ℂ) else 0) else 0) =
      ∑ _k ∈ (Finset.Icc 1 K_ord).filter (fun k ↦ q ≤ K_ord / k ∧ v + 1 ≤ k), (1 : ℂ) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases h1 : q ≤ K_ord / k <;> by_cases h2 : v + 1 ≤ k <;> simp [h1, h2]
  rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.succ_sub_succ_eq_sub]

/-- **Exact Character-Projected Deconvolution of `coprimeSubgroupJetDiff`**: decomposes
`(coprimeSubgroupJetDiff ιK H_sub cond K_ord ν : ℂ)` with zero error into classical
`DirichletCharacter ℂ cond` von Mangoldt sums weighted by `cmLayerFourierCoeff`. -/
theorem coprimeSubgroupJetDiff_eq_dirichlet_char_sum.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob : ∀ {q : ℕ}, q.Prime → ∀ (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    (coprimeSubgroupJetDiff ιK H_sub cond K_ord ν : ℂ) =
      ((cmSet ιK).card : ℂ)⁻¹ * ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach,
        ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
          dirichletPrimePowSum (artinDirichletChar H_sub cond artinRep hmul χ.1
            ((mem_nonTrivialCmDual ιK H_sub χ.1).mp χ.2).1)⁻¹ (K_ord / k) := by
  let P_cop := (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ Nat.Coprime p cond)
  let ψ_of : ∀ χ ∈ nonTrivialCmDual ιK H_sub, DirichletCharacter ℂ cond := fun χ hχ ↦
    (artinDirichletChar H_sub cond artinRep hmul χ ((mem_nonTrivialCmDual ιK H_sub χ).mp hχ).1)⁻¹
  let avgDiff (p i : ℕ) (σ : E ≃ₐ[ℚ] E) : ℂ :=
    ((subSet H_sub).card : ℂ)⁻¹ * ∑ u ∈ subSet H_sub,
        (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℂ) -
      ((cmSet ιK).card : ℂ)⁻¹ * ∑ w ∈ cmSet ιK,
        (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℂ)
  have hfilt_eq : (Finset.range (K_ord + 1)).filter
      (fun p ↦ p.Prime ∧ (Nat.gcd p cond == 1) = true) = P_cop := by
    ext p; simp only [P_cop, Finset.mem_filter, beq_iff_eq, Nat.coprime_iff_gcd_eq_one]
  have hsub_eq : subSet (cmInflatedSubgroup ιK) = cmSet ιK :=
    Finset.ext fun g ↦ (mem_subSet _ g).trans (mem_cmSet ιK g).symm
  have hpull : ∀ (S : Subgroup (E ≃ₐ[ℚ] E)),
      (primeFilteredJetAvg ιK S (fun p ↦ Nat.gcd p cond == 1) K_ord ν : ℂ) =
        ∑ p ∈ P_cop, (2 / (primeInertiaOrder E p : ℂ)) * (Real.log (p : ℝ) : ℂ) *
          ∑ i ∈ Finset.Icc 1 K_ord, ∑ σ ∈ CmReflexEquivar.frobOffCmSet ιK p i,
            (((subSet S).card : ℂ)⁻¹ *
              ∑ u ∈ subSet S, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℂ)) :=
    fun S ↦ by
      rw [primeFilteredJetAvg_def, hfilt_eq]; push_cast
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
      refine congrArg _ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
  have hlhs_p : (coprimeSubgroupJetDiff ιK H_sub cond K_ord ν : ℂ) =
      ∑ p ∈ P_cop, ∑ i ∈ Finset.Icc 1 K_ord,
        (2 / (primeInertiaOrder E p : ℂ)) * (Real.log (p : ℝ) : ℂ) *
          ∑ σ ∈ CmReflexEquivar.frobOffCmSet ιK p i, avgDiff p i σ := by
    rw [coprimeSubgroupJetDiff_def, Complex.ofReal_sub, hpull H_sub, hpull (cmInflatedSubgroup ιK),
      hsub_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_sub_distrib _ _).symm
  have hterm_pi : ∀ p ∈ P_cop, ∀ i ∈ Finset.Icc 1 K_ord,
      (2 / (primeInertiaOrder E p : ℂ)) * (Real.log (p : ℝ) : ℂ) *
        ∑ σ ∈ CmReflexEquivar.frobOffCmSet ιK p i, avgDiff p i σ =
      ((cmSet ιK).card : ℂ)⁻¹ *
        ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach, ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
            (if p ^ i ≤ K_ord / k then
              ψ_of χ.1 χ.2 ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0) :=
    fun p hp i hi ↦ by
      obtain ⟨hp_pr, hcop⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hall, hcard0, hcard_eq⟩ :=
        artinPullback_frob_pow_mem_sub ιK hH_sub hmul hfrob hp_pr hcop (Finset.mem_Icc.mp hi).1
      set g_pi : E ≃ₐ[ℚ] E := artinRep ((ZMod.unitOfCoprime p hcop) ^ i)
      let f_pi : (E ≃ₐ[ℚ] E) → ℂ := fun g ↦ (((K_ord / p ^ i - ν g : ℕ)) : ℂ)
      have hcoeff_pi : ∀ χ ∈ nonTrivialCmDual ιK H_sub, cmFourierCoeff ιK f_pi χ =
          ∑ k ∈ Finset.Icc 1 K_ord,
            if p ^ i ≤ K_ord / k then cmLayerFourierCoeff ιK ν k χ else 0 := fun χ _ ↦ by
        unfold cmFourierCoeff cmLayerFourierCoeff
        trans ∑ g ∈ cmSet ιK, ∑ k ∈ Finset.Icc 1 K_ord,
            (if p ^ i ≤ K_ord / k then
              (if ν g + 1 ≤ k then (1 : ℂ) else 0) * star ((χ g : ℂˣ) : ℂ) else 0)
        · exact Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [f_pi]; rw [nat_sub_eq_sum_layer_complex (pow_pos hp_pr.pos i),
              Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [rfl; exact Finset.sum_const_zero]
      have hspec := cm_off_subgroupAvg_sub_cmAvg_eq_nonTrivial_sum hdiscr ιK hH_sub f_pi g_pi
      have hrew : ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach, ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
              (if p ^ i ≤ K_ord / k then
                ψ_of χ.1 χ.2 ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0) =
          (Real.log (p : ℝ) : ℂ) * ∑ χ ∈ nonTrivialCmDual ιK H_sub, cmFourierCoeff ιK f_pi χ *
            ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ g_pi : ℂˣ) : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_attach (nonTrivialCmDual ιK H_sub)]
        refine Finset.sum_congr rfl fun χ _ ↦ by
          rw [hcoeff_pi χ.1 χ.2, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [ψ_of]
            rw [artinDirichletChar_inv_apply_prime_pow H_sub cond artinRep hmul χ.1
              ((mem_nonTrivialCmDual ιK H_sub χ.1).mp χ.2).1 hcop i]; split_ifs <;> ring
      set S_chi := ∑ χ ∈ nonTrivialCmDual ιK H_sub, cmFourierCoeff ιK f_pi χ *
        ((χ (cmConjAut E) : ℂˣ) : ℂ) * star ((χ g_pi : ℂˣ) : ℂ)
      rw [hrew, show ((cmSet ιK).card : ℂ)⁻¹ * ((Real.log (p : ℝ) : ℂ) * S_chi) =
          2 * (Real.log (p : ℝ) : ℂ) * ((2 * ((cmSet ιK).card : ℂ))⁻¹ * S_chi) by
        field_simp [Nat.cast_ne_zero.mpr (cmSet_pos ιK).ne']]
      by_cases hg_mem : g_pi ∈ cmInflatedSubgroup ιK
      · have hcard0' : (CmReflexEquivar.frobOffCmSet ιK p i).card = 0 := hcard0 hg_mem
        rw [Finset.card_eq_zero.mp hcard0', Finset.sum_empty, mul_zero, hspec.1 hg_mem, mul_zero]
      · rw [← hspec.2 hg_mem]
        have hσ_const : ∀ σ ∈ CmReflexEquivar.frobOffCmSet ιK p i,
            avgDiff p i σ = avgDiff p i g_pi := fun σ hσ ↦ by
          set w_σ := g_pi * σ⁻¹
          have hwH : w_σ ∈ H_sub := hall σ ((CmReflexEquivar.mem_frobOffCmSet ιK p i σ).mp hσ).1
          have hpart : cmReflexPartner ιK 1 σ = w_σ * cmReflexPartner ιK 1 g_pi := by
            dsimp only [w_σ]
            rw [cmReflexPartner_apply, cmReflexPartner_apply, one_mul, one_mul,
              mul_comm' g_pi σ⁻¹, mul_assoc, ← mul_assoc g_pi, mul_inv_cancel, one_mul]
          have hshift_S : ∀ S : Subgroup (E ≃ₐ[ℚ] E), H_sub ≤ S →
              ∑ u ∈ subSet S, f_pi (u⁻¹ * cmReflexPartner ιK 1 σ) =
                ∑ v ∈ subSet S, f_pi (v⁻¹ * cmReflexPartner ιK 1 g_pi) := fun S hHS ↦
            Finset.sum_bij (fun u _ ↦ w_σ⁻¹ * u)
              (fun u hu ↦ (mem_subSet S _).mpr
                (S.mul_mem (S.inv_mem (hHS hwH)) ((mem_subSet S u).mp hu)))
              (fun _ _ _ _ h ↦ mul_left_cancel h)
              (fun v hv ↦ ⟨w_σ * v, (mem_subSet S _).mpr
                (S.mul_mem (hHS hwH) ((mem_subSet S v).mp hv)), inv_mul_cancel_left w_σ v⟩)
              fun _ _ ↦ by congr 1; rw [hpart, mul_inv_rev, inv_inv, ← mul_assoc]
          dsimp only [avgDiff]
          rw [hshift_S H_sub le_rfl, ← hsub_eq, hshift_S (cmInflatedSubgroup ιK) hH_sub, hsub_eq]
        have hcard_eq' : (CmReflexEquivar.frobOffCmSet ιK p i).card = primeInertiaOrder E p :=
          hcard_eq hg_mem
        have hpi_ne : (primeInertiaOrder E p : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_primeInertiaOrder E hp_pr))
        rw [Finset.sum_congr rfl hσ_const, Finset.sum_const, nsmul_eq_mul, hcard_eq']
        dsimp only [avgDiff, f_pi]; field_simp [hpi_ne]
  rw [hlhs_p, Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun i hi ↦ hterm_pi p hp i hi]
  simp_rw [← Finset.mul_sum]; refine congrArg (((cmSet ιK).card : ℂ)⁻¹ * ·) ?_
  trans ∑ p ∈ P_cop, ∑ χ ∈ (nonTrivialCmDual ιK H_sub).attach, ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) *
      ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
        ∑ i ∈ Finset.Icc 1 K_ord, if p ^ i ≤ K_ord / k then
          ψ_of χ.1 χ.2 ((p ^ i : ℕ) : ZMod cond) * (Real.log (p : ℝ) : ℂ) else 0
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum]
      exact congrArg _ (dirichletPrimePowSum_eq_ambient _ (Nat.div_le_self K_ord k)).symm)

/-- **Prime-Sum Plus Explicit Ramanujan Prime-Power Tail Decomposition of
`coprimeSubgroupJetDiff`**: separates `coprimeSubgroupJetDiff` into `coprimeSubgroupPrimeSum` and
`coprimeSubgroupPrimePowTail`, bounded by `8 * (descendedCmDegree ιK H_sub - 1) * K_ord`. -/
theorem coprimeSubgroupJetDiff_eq_prime_sum_add_tail.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob : ∀ {q : ℕ}, q.Prime → ∀ (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    (coprimeSubgroupJetDiff ιK H_sub cond K_ord ν : ℂ) =
      coprimeSubgroupPrimeSum ιK H_sub cond artinRep hmul K_ord ν +
        coprimeSubgroupPrimePowTail ιK H_sub cond artinRep hmul K_ord ν ∧
    ‖coprimeSubgroupPrimePowTail ιK H_sub cond artinRep hmul K_ord ν‖ ≤
      8 * ((descendedCmDegree ιK H_sub - 1 : ℕ) : ℝ) * (K_ord : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [coprimeSubgroupJetDiff_eq_dirichlet_char_sum hdiscr ιK hH_sub artinRep hmul hfrob]
    unfold coprimeSubgroupPrimeSum coprimeSubgroupPrimePowTail
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
        rw [← mul_add, dirichletPrimePowSum_eq_prime_add_tail]))
  · unfold coprimeSubgroupPrimePowTail
    have hΦ_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hinner : ∀ χ ∈ (nonTrivialCmDual ιK H_sub).attach,
        ‖((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ∑ k ∈ Finset.Icc 1 K_ord, cmLayerFourierCoeff ιK ν k χ.1 *
          dirichletPrimePowTail (artinDirichletChar H_sub cond artinRep hmul χ.1
            ((mem_nonTrivialCmDual ιK H_sub χ.1).mp χ.2).1)⁻¹ (K_ord / k)‖ ≤
          ((cmSet ιK).card : ℝ) * (4 * (K_ord : ℝ)) := fun χ _ ↦ by
      rw [norm_mul, norm_unit_char_apply, one_mul]
      exact (((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          (norm_cmLayerFourierCoeff_le_card ιK ν k χ.1) (norm_nonneg _))).trans_eq
            (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left (sum_norm_dirichletPrimePowTail_layers_le _ K_ord) hΦ_pos.le)
    refine (mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans (Finset.sum_le_sum hinner)).trans_eq
      (by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]))
      (inv_pos.mpr hΦ_pos).le).trans_eq ?_
    rw [card_nonTrivialCmDual hdiscr ιK hH_sub, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hΦ_pos.ne']; ring

end CoprimeJetProjection

/-! ### 4. Hecke/Möbius Deconvolution of `krLayerCakeSum - normRepCycleSum` and Full `jetAvg` -/

section HeckeLayerCakeDeconvolution

/-- Completely multiplicative real monoid homomorphism `n ↦ Re(χ_{-D}(n))` attached to `-D < 0`. -/
@[expose] noncomputable def quadCharRealHom (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ℕ →* ℝ where
  toFun n :=
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD (n : ZMod D)).re
  map_one' := by let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD; simp
  map_mul' m n := by
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    simp only [Nat.cast_mul, map_mul, Complex.mul_re, quadChar_im_eq_zero hD, mul_zero, sub_zero]

/-- Twisted Möbius deconvolution of `normRepCount D hD` recovers `1` on all `n ≥ 1`. -/
theorem mobiusCycleDeconv_normRepCount_eq_one (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {n : ℕ} (hn : 0 < n) :
    mobiusCycleDeconv (quadCharRealHom D hD) (normRepCount D hD) n = 1 := by
  have heq : normRepCount D hD = divisorCycleConv (quadCharRealHom D hD) (fun _ ↦ (1 : ℝ)) := by
    ext m; change (∑ d ∈ m.divisors, _) = ∑ d ∈ m.divisors, quadCharRealHom D hD d • (1 : ℝ)
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [quadCharRealHom]
  rw [heq, mobiusCycleDeconv_divisorCycleConv (quadCharRealHom D hD) (fun _ ↦ (1 : ℝ)) hn]

private theorem krQuadDensity_eq_one_sub_re (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p i : ℕ} (hi : 1 ≤ i) :
    CmReflexEquivar.krQuadDensity D hD p i = (1 - quadCharRealHom D hD (p ^ i)) * Real.log p := by
  let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [map_pow, CmReflexEquivar.krQuadDensity_def]
  change (if p ∣ D then Real.log (p : ℝ) else
      (1 - (_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re ^ i) * Real.log (p : ℝ)) = _
  split_ifs with hdvd
  · rcases eq_or_ne p 1 with rfl | hp1
    · simp
    · have hncop : ¬ Nat.Coprime p D := fun hc ↦ hp1 (Nat.dvd_one.mp (by
        have := Nat.dvd_gcd (dvd_refl p) hdvd; rwa [hc.gcd_eq_one] at this))
      change Real.log (p : ℝ) =
        (1 - (_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re ^ i) * Real.log (p : ℝ)
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), Complex.zero_re,
        zero_pow (by omega : i ≠ 0), sub_zero, one_mul]
  · rfl

/-- Exact Möbius double-deconvolution and Chebyshev-Dirichlet identity for `krChebyshevDiff`. -/
theorem krChebyshevDiff_eq_psi_sub_dirichlet (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    CmReflexEquivar.krChebyshevDiff D hD M =
      ∑ m ∈ Finset.Icc 1 M, (1 - quadCharRealHom D hD m) *
        mobiusCycleDeconv (1 : ℕ →* ℝ)
          (mobiusCycleDeconv (quadCharRealHom D hD)
            (globalLogCycleHeight (quadCharRealHom D hD))) m ∧
    CmReflexEquivar.krChebyshevDiff D hD M =
      Chebyshev.psi (M : ℝ) -
        (dirichletPrimePowSum (_root_.UnitaryShimura.quadChar D hD) M).re := by
  intro _
  have hre_char : ∀ {c : ℕ} (ψ : DirichletCharacter ℂ c), (dirichletPrimePowSum ψ M).re =
      ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 M,
        if p ^ i ≤ M then (ψ ((p ^ i : ℕ) : ZMod c)).re * Real.log (p : ℝ) else 0 := fun ψ ↦ by
    rw [dirichletPrimePowSum_eq_double_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        · exact Complex.zero_re
  have h1_re : ∀ n : ℕ, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1)).re = 1 := fun n ↦ by
    rw [MulChar.one_apply (by rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one),
      Complex.one_re]
  have h1 : CmReflexEquivar.krChebyshevDiff D hD M =
      ∑ m ∈ Finset.Icc 1 M, (1 - quadCharRealHom D hD m) * ArithmeticFunction.vonMangoldt m := by
    rw [show CmReflexEquivar.krChebyshevDiff D hD M =
        (dirichletPrimePowSum (1 : DirichletCharacter ℂ 1) M).re -
          (dirichletPrimePowSum (_root_.UnitaryShimura.quadChar D hD) M).re by
      rw [CmReflexEquivar.krChebyshevDiff_def, hre_char, hre_char, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [krQuadDensity_eq_one_sub_re D hD (Finset.mem_Icc.mp hi).1, h1_re]; split_ifs
          · change (1 - (_root_.UnitaryShimura.quadChar D hD ((p ^ i : ℕ) : ZMod D)).re) * _ = _
            ring
          · ring]
    unfold dirichletPrimePowSum; rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      change _ = (1 - (_root_.UnitaryShimura.quadChar D hD (m : ZMod D)).re) * _
      rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1_re]; ring
  constructor
  · rw [h1]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [double_mobiusCycleDeconv_globalLogCycleHeight (quadCharRealHom D hD)
        (Finset.mem_Icc.mp hm).1]
  · rw [h1, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
      show Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    unfold dirichletPrimePowSum; rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      change (1 - (_root_.UnitaryShimura.quadChar D hD (m : ZMod D)).re) * _ = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring

/-- **BHKRY Non-Holomorphic Modular Cycle Bridge**: expresses `krChebyshevDiff D hD M` directly
from any non-holomorphic BHKRY cycle realization `(Φ_ℓ, E_ℓ)` via twisted Möbius deconvolution. -/
theorem krChebyshevDiff_eq_bhkry_modular_deconv
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hE : ∀ n ≥ 1,
      let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff
          (dirichletCharMonoidHom (_root_.UnitaryShimura.quadChar D hD)) 0 1 0 n)
    (M : ℕ) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let χC : ℕ →* ℂ := dirichletCharMonoidHom (_root_.UnitaryShimura.quadChar D hD)
    CmReflexEquivar.krChebyshevDiff D hD M =
      ∑ m ∈ Finset.Icc 1 M, (1 - quadCharRealHom D hD m) *
        (mobiusCycleDeconv χC (fun n ↦ ℓ (Z n)) m -
          mobiusCycleDeconv χC (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m).re := by
  let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  let χC : ℕ →* ℂ := dirichletCharMonoidHom (_root_.UnitaryShimura.quadChar D hD)
  rw [(krChebyshevDiff_eq_psi_sub_dirichlet D hD M).1]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  rw [double_mobiusCycleDeconv_globalLogCycleHeight (quadCharRealHom D hD) hm1]
  have hmod := mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ Φ_ℓ E_ℓ hΦ χC 0 1 0
    (fun n hn ↦ hE n hn) hm1
  rw [show mobiusCycleDeconv χC (fun n ↦ ℓ (Z n)) m -
      mobiusCycleDeconv χC (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m =
      (ArithmeticFunction.vonMangoldt m : ℂ) by rw [hmod]; simp, Complex.ofReal_re]

/-- Prime-only Kudla–Rapoport Chebyshev difference `∑_{p ≤ M} (1 - χ_{-D}(p)) log p`. -/
@[expose] noncomputable def krChebyshevPrimeSum (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - quadCharRealHom D hD p) * Real.log (p : ℝ)

/-- Prime-power (`i ≥ 2`) Ramanujan tail of `krChebyshevDiff D hD M`. -/
@[expose] noncomputable def krChebyshevPrimePowTail (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 2 M,
    if p ^ i ≤ M then CmReflexEquivar.krQuadDensity D hD p i else 0

private theorem krChebyshevPrimePowTail_le_two_mass (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    krChebyshevPrimePowTail D hD M ≤ 2 * primePowTailMass M := by
  unfold krChebyshevPrimePowTail primePowTailMass; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact LayerCakeSum.krQuadDensity_le_two_mul_log D hD (Finset.mem_filter.mp hp).2.pos i
      · rw [mul_zero]

/-- Exact prime-plus-tail decomposition and Ramanujan tail bound for `krChebyshevDiff`. -/
theorem krChebyshevDiff_eq_prime_add_tail (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    CmReflexEquivar.krChebyshevDiff D hD M =
      krChebyshevPrimeSum D hD M + krChebyshevPrimePowTail D hD M ∧
    0 ≤ krChebyshevPrimePowTail D hD M ∧
    krChebyshevPrimePowTail D hD M ≤ 2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by
  refine ⟨?_, Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact LayerCakeSum.krQuadDensity_nonneg D hD (Finset.mem_filter.mp hp).2.pos i
      · exact le_rfl,
    ((krChebyshevPrimePowTail_le_two_mass D hD M).trans
      (mul_le_mul_of_nonneg_left (primePowTailMass_le_sqrt_mul_log M) zero_le_two)).trans_eq
        (by ring)⟩
  rw [CmReflexEquivar.krChebyshevDiff_def, krChebyshevPrimeSum, krChebyshevPrimePowTail,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hM1 : 1 ≤ M := le_trans (Finset.mem_filter.mp hp).2.one_lt.le hp_le
  rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), pow_one, ite_eq_left hp_le,
    krQuadDensity_eq_one_sub_re D hD le_rfl, pow_one]

/-- Prime-only Kudla–Rapoport layer-cake sum. -/
@[expose] noncomputable def krLayerCakePrimeSum.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((cmSet ιK).card : ℝ)⁻¹ *
    ∑ τ ∈ cmSet ιK, ∑ k ∈ Finset.Icc (ν τ + 1) K_ord, krChebyshevPrimeSum D hD (K_ord / k)

/-- Prime-power (`i ≥ 2`) Ramanujan tail of `krLayerCakeSum D hD ιK K_ord ν`. -/
@[expose] noncomputable def krLayerCakePrimePowTail.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((cmSet ιK).card : ℝ)⁻¹ *
    ∑ τ ∈ cmSet ιK, ∑ k ∈ Finset.Icc (ν τ + 1) K_ord, krChebyshevPrimePowTail D hD (K_ord / k)

/-- **Prime-Plus-Tail Decomposition of `krLayerCakeSum`** with tail bound `≤ 8 * K_ord`. -/
theorem krLayerCakeSum_eq_prime_add_tail.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    CmReflexEquivar.krLayerCakeSum D hD ιK K_ord ν =
      krLayerCakePrimeSum D hD ιK K_ord ν + krLayerCakePrimePowTail D hD ιK K_ord ν ∧
    0 ≤ krLayerCakePrimePowTail D hD ιK K_ord ν ∧
    krLayerCakePrimePowTail D hD ιK K_ord ν ≤ 8 * (K_ord : ℝ) := by
  have hΦ_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  refine ⟨?_, mul_nonneg (inv_pos.mpr hΦ_pos).le (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun k _ ↦ (krChebyshevDiff_eq_prime_add_tail D hD (K_ord / k)).2.1), ?_⟩
  · rw [CmReflexEquivar.krLayerCakeSum_def, krLayerCakePrimeSum, krLayerCakePrimePowTail,
      ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (krChebyshevDiff_eq_prime_add_tail D hD (K_ord / k)).1)
  · have hτ_le : ∀ τ ∈ cmSet ιK, ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
        krChebyshevPrimePowTail D hD (K_ord / k) ≤ 8 * (K_ord : ℝ) := fun τ _ ↦
      (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (b := K_ord)
          (Nat.succ_le_succ (Nat.zero_le (ν τ)))) fun k _ _ ↦
            (krChebyshevDiff_eq_prime_add_tail D hD (K_ord / k)).2.1).trans
        (Finset.sum_le_sum fun k _ ↦ krChebyshevPrimePowTail_le_two_mass D hD (K_ord / k))).trans_eq
          (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_primePowTailMass_layers_le K_ord) zero_le_two).trans_eq
          (by ring))
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hτ_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])) (inv_pos.mpr hΦ_pos).le).trans_eq
        (by field_simp [hΦ_pos.ne'])

/-- **Complete Unconditional Prime-Subgroup Deconvolution of `krLayerCakeSum - normRepCycleSum`
and `jetAvg - normRepCycleSum`** (`0` raw seam binders, arbitrary `H_sub ≤ cmInflatedSubgroup ιK`
including proper subgroups). -/
theorem jetAvg_sub_normRepCycleSum_prime_deconvolution.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E))
    (hmul : ∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub)
    (hfrob : ∀ {q : ℕ}, q.Prime → ∀ (hc : Nat.Coprime q cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E q 1 σ → artinRep (ZMod.unitOfCoprime q hc) * σ⁻¹ ∈ H_sub)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    (CmReflexEquivar.krLayerCakeSum D hD ιK K_ord ν - normRepCycleSum D hD ιK K_ord K_ord ν =
      (krLayerCakePrimeSum D hD ιK K_ord ν - normRepCycleSum D hD ιK K_ord K_ord ν) +
        krLayerCakePrimePowTail D hD ιK K_ord ν) ∧
    (LocalSplitWhittaker.jetAvg ιK H_sub K_ord K_ord ν - normRepCycleSum D hD ιK K_ord K_ord ν =
      (krLayerCakePrimeSum D hD ιK K_ord ν - normRepCycleSum D hD ιK K_ord K_ord ν) +
        krLayerCakePrimePowTail D hD ιK K_ord ν +
        ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν +
        (coprimeSubgroupPrimeSum ιK H_sub cond artinRep hmul K_ord ν).re +
        (coprimeSubgroupPrimePowTail ιK H_sub cond artinRep hmul K_ord ν).re) ∧
    |krLayerCakePrimePowTail D hD ιK K_ord ν +
      (coprimeSubgroupPrimePowTail ιK H_sub cond artinRep hmul K_ord ν).re| ≤
      8 * (descendedCmDegree ιK H_sub : ℝ) * (K_ord : ℝ) := by
  have hD3 := (three_le_of_isFundamentalDiscr_neg_odd hD hodd).1
  have hdiscr_neg : NumberField.discr K < 0 := by rw [hdiscr]; omega
  obtain ⟨hkr_eq, hkr_nn, hkr_le⟩ := krLayerCakeSum_eq_prime_add_tail D hD ιK K_ord ν
  obtain ⟨hcop_eq, hcop_le⟩ := coprimeSubgroupJetDiff_eq_prime_sum_add_tail hdiscr_neg ιK hH_sub
    artinRep hmul hfrob K_ord ν
  have hsplit := (jetAvg_sub_krLayerCakeSum_eq_ramified_add_coprime hD hodd hdiscr ιK hunram
    hH_sub cond K_ord hν_pos).2.2.2
  have hcop_re : coprimeSubgroupJetDiff ιK H_sub cond K_ord ν =
      (coprimeSubgroupPrimeSum ιK H_sub cond artinRep hmul K_ord ν).re +
        (coprimeSubgroupPrimePowTail ιK H_sub cond artinRep hmul K_ord ν).re := by
    simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re hcop_eq
  refine ⟨by linarith [hkr_eq], by linarith [hkr_eq, hsplit, hcop_re], ?_⟩
  have hkr_abs : |krLayerCakePrimePowTail D hD ιK K_ord ν| ≤ 8 * (K_ord : ℝ) := by
    rw [abs_of_nonneg hkr_nn]; exact hkr_le
  refine ((abs_add_le _ _).trans (add_le_add hkr_abs
    ((Complex.abs_re_le_norm _).trans hcop_le))).trans_eq ?_
  rw [Nat.cast_sub (one_le_descendedCmDegree ιK hH_sub), Nat.cast_one]; ring

end HeckeLayerCakeDeconvolution

/-! ### 5. Index-`2` Cyclotomic Witness `ℚ(√(-3)) ↪ ℚ(ζ₁₂)` and Drop-One Sharpness -/

section CyclotomicTwelveWitness

/-- Canonical Artin reciprocity isomorphism `(ZMod 12)ˣ ≃* Gal(ℚ(ζ₁₂) / ℚ)`. -/
@[expose] noncomputable def cyc12ArtinEquiv :
    (ZMod 12)ˣ ≃* (CyclotomicField 12 ℚ ≃ₐ[ℚ] CyclotomicField 12 ℚ) :=
  let _ : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
    CyclotomicField.isCyclotomicExtension 12 ℚ
  (IsCyclotomicExtension.Rat.galEquivZMod 12 (CyclotomicField 12 ℚ)).symm

private theorem cyc12ArtinEquiv_apply_zeta (t : (ZMod 12)ˣ) :
    let E := CyclotomicField 12 ℚ
    let _ : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    cyc12ArtinEquiv t (IsCyclotomicExtension.zeta 12 ℚ E) =
      (IsCyclotomicExtension.zeta 12 ℚ E) ^ (t : ZMod 12).val := by
  intro E _
  have hζ := IsCyclotomicExtension.zeta_spec 12 ℚ E
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 12 E (cyc12ArtinEquiv t)
    hζ.pow_eq_one
  rwa [show IsCyclotomicExtension.Rat.galEquivZMod 12 E (cyc12ArtinEquiv t) = t from
    MulEquiv.apply_symm_apply _ t] at h

private theorem cyc12ArtinEquiv_neg_one_eq_cmConjAut :
    let E := CyclotomicField 12 ℚ
    let _ : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    cyc12ArtinEquiv (-1) = cmConjAut E := by
  intro E _
  let _ : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let ζ : E := IsCyclotomicExtension.zeta 12 ℚ E
  have hζ := IsCyclotomicExtension.zeta_spec 12 ℚ E
  apply AlgEquiv.coe_toAlgHom_injective; apply (hζ.powerBasis ℚ).algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, IsPrimitiveRoot.powerBasis_gen]
  rw [cyc12ArtinEquiv_apply_zeta (-1), show ((-1 : (ZMod 12)ˣ) : ZMod 12).val = 11 by rfl]
  let φ : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
  have hnorm : ‖φ ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (12 : ℕ) ≠ 0)).mp <| by
      rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
  have hcm_mul : cmConjAut E ζ * ζ = 1 := φ.injective <| by
    rw [map_mul, map_one, cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj,
      mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  exact mul_right_cancel₀ (hζ.ne_zero (by norm_num))
    ((by rw [← pow_succ, hζ.pow_eq_one] : ζ ^ 11 * ζ = 1).trans hcm_mul.symm)

/-- **Proper-Subgroup Artin Frobenius Lift on `ℚ(ζ₁₂)` (`H_sub = ⊥`, `cond = 12`)**:
proves `IsArtinFrobeniusLift ⊥ 12` via `cyc12ArtinEquiv`, `descendedCmDegree = 2`, and
`|(nonTrivialCmDual ιK ⊥)| = 2`. -/
theorem cyclotomicTwelve_proper_subgroup_artinLift :
    let E := CyclotomicField 12 ℚ
    let _ : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _ : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    let ιK := quadNeg3ToCyclotomicTwelve
    let artinRep : (ZMod 12)ˣ → (E ≃ₐ[ℚ] E) := cyc12ArtinEquiv
    (∀ u v : (ZMod 12)ˣ,
      artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ (⊥ : Subgroup (E ≃ₐ[ℚ] E))) ∧
    (∀ {p : ℕ}, p.Prime → ∀ (hcop : Nat.Coprime p 12) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E p 1 σ →
      artinRep (ZMod.unitOfCoprime p hcop) * σ⁻¹ ∈ (⊥ : Subgroup (E ≃ₐ[ℚ] E))) ∧
    IsArtinFrobeniusLift (⊥ : Subgroup (E ≃ₐ[ℚ] E)) 12 ∧
    descendedCmDegree ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = 2 ∧
    (nonTrivialCmDual ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E))).card = 2 := by
  intro E _ _ _ ιK artinRep
  have hmul : ∀ u v : (ZMod 12)ˣ,
      artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ (⊥ : Subgroup (E ≃ₐ[ℚ] E)) := fun u v ↦ by
    rw [Subgroup.mem_bot, mul_inv_eq_one]; exact map_mul cyc12ArtinEquiv u v
  have hfrob : ∀ {p : ℕ}, p.Prime → ∀ (hcop : Nat.Coprime p 12) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E p 1 σ →
      artinRep (ZMod.unitOfCoprime p hcop) * σ⁻¹ ∈ (⊥ : Subgroup (E ≃ₐ[ℚ] E)) :=
    fun {p} hp hcop σ hcos ↦ by
      rw [Subgroup.mem_bot, mul_inv_eq_one]
      obtain ⟨P, frob, u, hpP, hfrobP, huP, hσ_eq⟩ := (isPrimePowFrobeniusCoset_def E p 1 σ).mp hcos
      have _ : Fact p.Prime := ⟨hp⟩
      have _ : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_int_of_prime_mem hp P hpP
      have hσ_frob : IsArithFrobAt ℤ σ P.asIdeal := fun x ↦ by
        have h1 : (MulSemiringAction.toAlgHom ℤ (𝓞 E) σ) x = u • (frob • x) := by
          change RingOfIntegers.mapAlgEquiv σ x = u (RingOfIntegers.mapAlgEquiv frob x)
          rw [hσ_eq, pow_one]; rfl
        have h2 := P.asIdeal.add_mem (Ideal.mem_inertia.mp huP (frob • x)) (hfrobP x)
        have h3 : (MulSemiringAction.toAlgHom ℤ (𝓞 E) frob) x = frob • x := rfl
        rwa [h3, sub_add_sub_cancel, ← h1] at h2
      have hgal := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hcop
        P.asIdeal σ).mp hσ_frob
      rw [← hgal]; exact MulEquiv.symm_apply_apply _ σ
  have hartin : IsArtinFrobeniusLift (⊥ : Subgroup (E ≃ₐ[ℚ] E)) 12 :=
    ⟨artinRep, by rw [Subgroup.mem_bot, mul_inv_eq_one]; exact cyc12ArtinEquiv_neg_one_eq_cmConjAut,
      hmul, fun σ ↦ ⟨cyc12ArtinEquiv.symm σ, by
        rw [Subgroup.mem_bot, mul_inv_eq_one]; exact cyc12ArtinEquiv.apply_symm_apply σ⟩, hfrob⟩
  have hdiscr3 : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [quadNeg3_discr_props.2.2.2.2]; norm_num
  have hcard_gal : Nat.card (E ≃ₐ[ℚ] E) = 4 := by
    rw [Nat.card_congr cyc12ArtinEquiv.symm.toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime Nat.prime_three]; norm_num
  have h2deg : 2 * descendedCmDegree ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = 4 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup (E ≃ₐ[ℚ] E))
    rw [hcard_gal, Subgroup.card_bot, mul_one] at hlag
    rw [hlag]; simpa [descendedCmDegree_def] using
      two_mul_cmSubgroupQuotientDegree_eq_card_quotient hdiscr3 ιK ⊥ bot_le
  have hdeg2 : descendedCmDegree ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = 2 := by omega
  exact ⟨hmul, hfrob, hartin, hdeg2, by rw [card_nonTrivialCmDual hdiscr3 ιK bot_le, hdeg2]⟩

/-- Closed `0`-binder proper-subgroup witness on `ℚ(√(-3)) ↪ ℚ(ζ₁₂)` (`H_sub = ⊥ < Φ_K`, index `2`)
plus drop-one sharpness probes for omitting `ψ ≠ 1`, `H_sub ≤ Φ_K`, and `i ≥ 2` Ramanujan tails. -/
private example :
    let E := CyclotomicField 12 ℚ
    let _ : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _ : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    let _ := Classical.decEq (E ≃ₐ[ℚ] E); let ιK := quadNeg3ToCyclotomicTwelve
    let g7 : E ≃ₐ[ℚ] E := cyc12ArtinEquiv (ZMod.unitOfCoprime 7 (by norm_num))
    let ν : (E ≃ₐ[ℚ] E) → ℕ := fun σ ↦ if σ = g7 then 1 else 0
    descendedCmDegree ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = 2 ∧
    coprimeSubgroupJetDiff ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) 12 5 ν = -Real.log 5 ∧
    coprimeSubgroupJetDiff ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) 12 5 ν ≠ 0 ∧
    coprimeSubgroupJetDiff ιK (cmInflatedSubgroup ιK) 12 5 ν = 0 ∧
    (subgroupCharFinset (E ≃ₐ[ℚ] E) ⊤).card = 1 ∧
    (let hD4 : Int.IsFundamentalDiscr (-(4 : ℤ)) := Int.isFundamentalDiscr_iff_squarefree.mpr
        (.inr ⟨by norm_num, squarefree_one.neg, .inr (by norm_num)⟩);
      CmReflexEquivar.krChebyshevDiff 4 hD4 4 - krChebyshevPrimeSum 4 hD4 4 = Real.log 2 ∧
      0 < Real.log 2) := by
  intro E _ _ _ _ ιK g7 ν
  let u7 : (ZMod 12)ˣ := ZMod.unitOfCoprime 7 (by norm_num)
  let u5 : (ZMod 12)ˣ := ZMod.unitOfCoprime 5 (by norm_num)
  let g5 : E ≃ₐ[ℚ] E := cyc12ArtinEquiv u5
  obtain ⟨hmul, hfrob, _, hdeg2, hdual2⟩ := cyclotomicTwelve_proper_subgroup_artinLift
  have hdiscr3 : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [quadNeg3_discr_props.2.2.2.2]; norm_num
  have hζ := IsCyclotomicExtension.zeta_spec 12 ℚ E
  have hu7_val : (u7 : ZMod 12).val = 7 := by rw [ZMod.coe_unitOfCoprime]; rfl
  have hg7_ne1 : g7 ≠ 1 := fun h ↦ by
    have hv : (u7 : ZMod 12).val = ((1 : (ZMod 12)ˣ) : ZMod 12).val :=
      congrArg (fun x : (ZMod 12)ˣ ↦ (x : ZMod 12).val)
        (cyc12ArtinEquiv.injective (by simpa [g7, u7] using h))
    have h1 : ((1 : (ZMod 12)ˣ) : ZMod 12).val = 1 := rfl; omega
  have hg7_cm : g7 ∈ cmInflatedSubgroup ιK := by
    let ζ : E := IsCyclotomicExtension.zeta 12 ℚ E; let w : E := 2 * ζ ^ 4 + 1
    have hw_sq : w ^ 2 = -3 := by
      have hg := (hζ.pow (by norm_num) (by norm_num : 12 = 3 * 4) :
        IsPrimitiveRoot (ζ ^ 4) 3).geom_sum_eq_zero (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        at hg
      dsimp only [w]; linear_combination 4 * hg
    have hs_sq : (ιK ⟨0, 1⟩) ^ 2 = -3 := by
      rw [← map_pow, show (⟨0, 1⟩ : _root_.UnitaryShimura.QuadNeg3) ^ 2 = -3 by
        rw [sq]; ext <;> norm_num, map_neg, map_ofNat]
    have hg7_w : g7 w = w := by
      dsimp only [w]; rw [map_add, map_mul, map_pow, map_one, map_ofNat,
        cyc12ArtinEquiv_apply_zeta u7, hu7_val, ← pow_mul, show 7 * 4 = 12 * 2 + 4 by norm_num,
        pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hg7_s : g7 (ιK ⟨0, 1⟩) = ιK ⟨0, 1⟩ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs_sq.trans hw_sq.symm) with hsw | hsw
      · rw [hsw, hg7_w]
      · rw [hsw, map_neg, hg7_w]
    exact DFunLike.congr_fun
      (QuadraticAlgebra.algHom_ext (f := g7.toAlgHom.comp ιK) (g := ιK) hg7_s)
  have hcm_eq : cmSet ιK = {1, g7} := (Finset.eq_of_subset_of_card_le
    (fun σ hσ ↦ (Finset.mem_insert.mp hσ).elim (fun h ↦ h ▸ one_mem_cm ιK)
      fun h ↦ Finset.mem_singleton.mp h ▸ (mem_cmSet ιK g7).mpr hg7_cm)
    (by
      have hm := (card_cm_mul ιK (bot_le : (⊥ : Subgroup (E ≃ₐ[ℚ] E)) ≤ _)).2
      rw [hdeg2, show subSet (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = {1} by ext σ; simp [mem_subSet],
        Finset.card_singleton, mul_one] at hm
      rw [Finset.card_pair hg7_ne1.symm, ← hm])).symm
  have hcop_val : coprimeSubgroupJetDiff ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E)) 12 5 ν = -Real.log 5 := by
    have hchar := coprimeSubgroupJetDiff_eq_dirichlet_char_sum hdiscr3 ιK bot_le
      (cond := 12) cyc12ArtinEquiv hmul hfrob 5 ν
    have h5_eq : g5 = g7 * cmConjAut E := by
      rw [← cyc12ArtinEquiv_neg_one_eq_cmConjAut, ← map_mul]; congr 1
    have h5pr : Nat.Prime 5 :=
      Nat.prime_def_lt.mpr ⟨by norm_num, fun m hm hdvd ↦ by interval_cases m <;> omega⟩
    have hterm_chi : ∀ χ ∈ (nonTrivialCmDual ιK (⊥ : Subgroup (E ≃ₐ[ℚ] E))).attach,
        ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ∑ k ∈ Finset.Icc 1 5, cmLayerFourierCoeff ιK ν k χ.1 *
          dirichletPrimePowSum (artinDirichletChar ⊥ 12 cyc12ArtinEquiv hmul χ.1
            ((mem_nonTrivialCmDual ιK ⊥ χ.1).mp χ.2).1)⁻¹ (5 / k) = -(Real.log 5 : ℂ) :=
      fun χ _ ↦ by
        let ψχ := (artinDirichletChar ⊥ 12 cyc12ArtinEquiv hmul χ.1
          ((mem_nonTrivialCmDual ιK ⊥ χ.1).mp χ.2).1)⁻¹
        have hχ_g7 : ((χ.1 g7 : ℂˣ) : ℂ) = -1 := by
          have hg7_ne : χ.1 g7 ≠ 1 := fun h1 ↦ ((mem_nonTrivialCmDual ιK ⊥ χ.1).mp χ.2).2
            fun σ hσ ↦ MonoidHom.mem_ker.mpr ((Finset.mem_insert.mp
              (hcm_eq ▸ (mem_cmSet ιK σ).mpr hσ)).elim
                (fun h ↦ by rw [h, map_one]) fun h ↦ by rw [Finset.mem_singleton.mp h, h1])
          have hg7_sq : g7 * g7 = 1 := by
            rw [← map_mul]; convert map_one cyc12ArtinEquiv
            apply Units.ext; rw [Units.val_mul, ZMod.coe_unitOfCoprime]; rfl
          exact (sq_eq_one_iff.mp (by rw [sq, ← Units.val_mul, ← map_mul, hg7_sq, map_one,
            Units.val_one] : ((χ.1 g7 : ℂˣ) : ℂ) ^ 2 = 1)).resolve_left fun hp ↦
              hg7_ne (Units.ext hp)
        have hsum_k : ∑ k ∈ Finset.Icc 1 5, cmLayerFourierCoeff ιK ν k χ.1 *
            dirichletPrimePowSum ψχ (5 / k) =
            cmLayerFourierCoeff ιK ν 1 χ.1 * dirichletPrimePowSum ψχ 5 := by
          refine Finset.sum_eq_single 1 (fun k hk hk1 ↦ ?_) (fun h1 ↦ absurd (by norm_num) h1)
          have hdiv2 : 5 / k ≤ 2 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul
            (by have := (Finset.mem_Icc.mp hk).1; omega : 5 < k * 3))
          rw [show dirichletPrimePowSum ψχ (5 / k) = 0 from Finset.sum_eq_zero fun n hn ↦ by
            have hn1 := (Finset.mem_Icc.mp hn).1
            have hn2 : n ≤ 2 := (Finset.mem_Icc.mp hn).2.trans hdiv2
            interval_cases n <;> first | (simp; done) |
              rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; norm_num), zero_mul],
            mul_zero]
        have hpsi5 : dirichletPrimePowSum ψχ 5 = star ((χ.1 g5 : ℂˣ) : ℂ) * (Real.log 5 : ℂ) := by
          unfold dirichletPrimePowSum; rw [Finset.sum_eq_single 5]
          · rw [show ArithmeticFunction.vonMangoldt 5 = Real.log 5 by
                simpa using ArithmeticFunction.vonMangoldt_apply_prime h5pr,
              show ((5 : ℕ) : ZMod 12) = (u5 : ZMod 12) by rw [ZMod.coe_unitOfCoprime],
              ← MulChar.star_apply', artinDirichletChar_apply_unit]
          · intro n hn hn5; obtain ⟨hn1, hn5le⟩ := Finset.mem_Icc.mp hn
            interval_cases n <;> first | exact absurd rfl hn5 | (simp; done) |
              rw [MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; norm_num), zero_mul]
          · intro h5; exact absurd (by norm_num) h5
        change ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 5, cmLayerFourierCoeff ιK ν k χ.1 *
            dirichletPrimePowSum ψχ (5 / k) = _
        rw [hsum_k, show cmLayerFourierCoeff ιK ν 1 χ.1 = 1 by
            unfold cmLayerFourierCoeff cmFourierCoeff
            rw [hcm_eq, Finset.sum_pair hg7_ne1.symm]; simp [ν, hg7_ne1.symm],
          one_mul, hpsi5, h5_eq, map_mul, Units.val_mul, star_mul', hχ_g7, star_neg, star_one,
          star_unit_char_apply, inv_eq_of_mul_eq_one_right (cmConjAut_sq_one E)]
        linear_combination -(Real.log 5 : ℂ) *
          (by rw [← Units.val_mul, ← map_mul, cmConjAut_sq_one E, map_one, Units.val_one] :
            ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) * ((χ.1 (cmConjAut E) : ℂˣ) : ℂ) = 1)
    rw [Finset.sum_congr rfl hterm_chi, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      show ((cmSet ιK).card : ℂ) = 2 by rw [hcm_eq, Finset.card_pair hg7_ne1.symm]; norm_num,
      hdual2] at hchar
    exact Complex.ofReal_injective (by
      simpa [show (2 : ℂ)⁻¹ * (2 * -(Real.log 5 : ℂ)) = -(Real.log 5 : ℂ) by ring] using hchar)
  have htop1 : (subgroupCharFinset (E ≃ₐ[ℚ] E) ⊤).card = 1 :=
    (card_subgroupCharFinset _ _).trans
      (Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩)
  have htail4 :
      let hD4 : Int.IsFundamentalDiscr (-(4 : ℤ)) := Int.isFundamentalDiscr_iff_squarefree.mpr
        (.inr ⟨by norm_num, squarefree_one.neg, .inr (by norm_num)⟩);
      CmReflexEquivar.krChebyshevDiff 4 hD4 4 - krChebyshevPrimeSum 4 hD4 4 = Real.log 2 := by
    intro hD4
    rw [show CmReflexEquivar.krChebyshevDiff 4 hD4 4 - krChebyshevPrimeSum 4 hD4 4 =
        krChebyshevPrimePowTail 4 hD4 4 by linarith [(krChebyshevDiff_eq_prime_add_tail 4 hD4 4).1]]
    unfold krChebyshevPrimePowTail
    rw [Finset.sum_eq_single 2 (fun p hp hp2 ↦ Finset.sum_eq_zero fun i hi ↦ ite_eq_right
          (not_le.mpr (lt_of_lt_of_le (by norm_num : 4 < 3 ^ 2) ((Nat.pow_le_pow_left
            (by have := (Finset.mem_filter.mp hp).2.two_le; omega) 2).trans
            (Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos (Finset.mem_Icc.mp hi).1)))))
        (fun h2 ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num),
          Nat.prime_two⟩) h2),
      Finset.sum_eq_single 2 (fun i hi hi2 ↦ ite_eq_right (not_le.mpr (lt_of_lt_of_le
          (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num)
            (by have := (Finset.mem_Icc.mp hi).1; omega))))) (fun h2 ↦ absurd (by norm_num) h2),
      ite_eq_left (by norm_num : 2 ^ 2 ≤ 4), CmReflexEquivar.krQuadDensity_def,
      ite_eq_left (by norm_num : 2 ∣ 4)]; norm_num
  exact ⟨hdeg2, hcop_val, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)],
    coprimeSubgroupJetDiff_self ιK 12 5 ν, htop1, htail4,
    Real.log_pos (by norm_num : (1 : ℝ) < 2)⟩

end CyclotomicTwelveWitness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.PrimeDeconvolution.PrimeSubgroupProjection
