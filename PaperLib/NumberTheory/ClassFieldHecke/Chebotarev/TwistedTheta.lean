/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.RayClassGauss

/-!
# Root numbers and twisted theta series of primitive ray class characters

For a primitive ray class character `ψ : PrimitiveRayClassCharacter K`, this file constructs:

1. **The canonical root number** (`rootNumber ψ`): independent of the choice of complementary
   triple `(𝔟, 𝔠, δ)` (`primitiveGaussSum_div_character_eq`), with `‖rootNumber ψ‖ = 1`,
   `rootNumber 1 = 1`, and `rootNumber ψ * rootNumber ψ⁻¹ = 1`.
2. **The twisted theta series** (`twistedTheta ψ 𝔟 y`): unit-invariant, continuous on positive
   parameters, dominated by `latticeTheta` at `(1/2 : ℝ) • y`, and satisfying the Poisson
   transformation formula `twistedTheta_inv`.
-/

public section

noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 3. The canonical root number `rootNumber ψ` -/

/-- For two complementary triples `(𝔟₁, 𝔠₁, δ₁)` and `(𝔟₂, 𝔠₂, δ₂)`, the ratio
`primitiveGaussSum ψ hT / (ψ(𝔟) * ψ(𝔠))` is invariant. -/
theorem primitiveGaussSum_div_character_eq (ψ : PrimitiveRayClassCharacter K)
    {𝔟₁ 𝔠₁ 𝔟₂ 𝔠₂ : integralIdealsPrimeTo ψ.conductor} {δ₁ δ₂ : 𝓞 K}
    (hT₁ : IsComplementaryTriple ψ.conductor 𝔟₁ 𝔠₁ δ₁)
    (hT₂ : IsComplementaryTriple ψ.conductor 𝔟₂ 𝔠₂ δ₂) :
    primitiveGaussSum ψ hT₁ /
        ((ψ.character.onIdeals 𝔟₁ : ℂ) * (ψ.character.onIdeals 𝔠₁ : ℂ)) =
      primitiveGaussSum ψ hT₂ /
        ((ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔠₂ : ℂ)) := by
  classical
  let 𝔪 := ψ.conductor
  set 𝔣₀ := 𝔪.finitePart
  have hδ₁K : (δ₁ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hT₁.1
  have hδ₂K : (δ₂ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hT₂.1
  let γ : Kˣ := Units.mk0 ((δ₂ : K) / (δ₁ : K)) (div_ne_zero hδ₂K hδ₁K)
  -- Show `(γ) = (𝔟₂ * 𝔠₂) * (𝔟₁ * 𝔠₁)⁻¹` as fractional ideals.
  have hspan_eq (𝔟 𝔠 : integralIdealsPrimeTo 𝔪) (δ : 𝓞 K)
      (hT : IsComplementaryTriple 𝔪 𝔟 𝔠 δ) :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) =
        (((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, hT.2.2]
    simp only [FractionalIdeal.coeIdeal_mul]
    ring
  have hfd_ne : ((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mul_ne_zero 𝔪.finitePart_ne_bot differentIdeal_ne_bot
  have hbc₁_ne : (((𝔟₁ : Ideal (𝓞 K)) * (𝔠₁ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mul_ne_zero
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₁.2)).1
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠₁.2)).1
  have hγ_ideal : (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) =
      ((NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔟₂ * 𝔠₂) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
        ((NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔟₁ * 𝔠₁) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [coe_toPrincipalIdeal, Units.val_mk0, div_eq_mul_inv,
      map_mul, ← FractionalIdeal.spanSingleton_inv,
      hspan_eq 𝔟₂ 𝔠₂ δ₂ hT₂, hspan_eq 𝔟₁ 𝔠₁ δ₁ hT₁, mul_inv]
    simp only [NumberFieldArithmetic.coe_integralIdealsAwayHom, Submonoid.coe_mul]
    calc (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((((𝔟₁ : Ideal (𝓞 K)) * (𝔠₁ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
              FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
            ((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
        = (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            ((𝔣₀ * differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
            (((𝔟₁ : Ideal (𝓞 K)) * (𝔠₁ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
              FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hfd_ne, one_mul]
  have hγ_mem : γ ∈ primeToSubgroup 𝔪 := by
    rw [← NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff]
    have hprod : toPrincipalIdeal (𝓞 K) K γ =
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔟₂ * 𝔠₂) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
          (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔟₁ * 𝔠₁) :
            (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹ :=
      Units.ext (by rw [Units.val_mul, Units.val_inv_eq_inv_val]; exact hγ_ideal)
    rw [hprod]
    exact Subgroup.mul_mem _ (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support _).2
      (Subgroup.inv_mem _ (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support _).2)
  let γ' : primeToSubgroup 𝔪 := ⟨γ, hγ_mem⟩
  have hγ_pos : IsTotallyPositive ((γ' : Kˣ) : K) := by
    rw [isTotallyPositive_iff]
    intro w hw
    change 0 < embedding_of_isReal hw ((δ₂ : K) / (δ₁ : K))
    rw [map_div₀]
    exact div_pos (isTotallyPositive_iff.mp hT₂.2.1 w hw) (isTotallyPositive_iff.mp hT₁.2.1 w hw)
  have hγ_class : principalRayClass 𝔪 γ' =
      idealClass 𝔪 (𝔟₂ * 𝔠₂) * (idealClass 𝔪 (𝔟₁ * 𝔠₁))⁻¹ := by
    rw [principalRayClass_apply, idealClass_apply, idealClass_apply, ← map_inv, ← map_mul]
    congr 1
    apply Subtype.ext
    apply Units.ext
    rw [NumberFieldArithmetic.coe_principalIdealAway, Subgroup.coe_mul, Subgroup.coe_inv,
      Units.val_mul, Units.val_inv_eq_inv_val]
    exact hγ_ideal
  let v : (𝓞 K ⧸ 𝔣₀)ˣ := residueHom 𝔪 γ'
  have hχv : (finiteChar ψ v : ℂ) =
      ((ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔠₂ : ℂ)) /
        ((ψ.character.onIdeals 𝔟₁ : ℂ) * (ψ.character.onIdeals 𝔠₁ : ℂ)) := by
    have h1 := character_principalRayClass ψ γ'
    rw [archSign_of_isTotallyPositive _ hγ_pos, Complex.ofReal_one, mul_one, hγ_class] at h1
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at h1
    rw [← h1, div_eq_mul_inv, mul_inv]
    simp only [RayClassCharacter.onIdeals_apply]
    ring
  -- Now prove `primitiveGaussSum ψ hT₂ = finiteChar ψ v * primitiveGaussSum ψ hT₁`!
  have hτ_eq : primitiveGaussSum ψ hT₂ = (finiteChar ψ v : ℂ) * primitiveGaussSum ψ hT₁ := by
    obtain ⟨a, b, hb_sub, hab⟩ :=
      𝔣₀.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
        (fun w hw ↦ (mem_primeToSubgroup.mp hγ_mem w (by simpa using hw)).le)
    have hb_mk : Ideal.Quotient.mk 𝔣₀ b = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔣₀), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb_sub
    have ha_mk : Ideal.Quotient.mk 𝔣₀ a = (v : 𝓞 K ⧸ 𝔣₀) := by
      have hres := residue_eq γ' hb_sub hab
      rw [← hres, coe_residueHom]
    have hb_cop : Ideal.span {b} ⊔ 𝔣₀ = ⊤ :=
      (isUnit_quotientMk_iff_sup_eq_top 𝔣₀ b).mp (hb_mk ▸ isUnit_one)
    by_cases htop : 𝔣₀ = ⊤
    · have : Subsingleton (𝓞 K ⧸ 𝔣₀) := Ideal.Quotient.subsingleton_iff.mpr htop
      have hτ_one : ∀ (𝔟 𝔠 : integralIdealsPrimeTo 𝔪) (δ : 𝓞 K)
          (hT : IsComplementaryTriple 𝔪 𝔟 𝔠 δ), primitiveGaussSum ψ hT = 1 := by
        intro 𝔟 𝔠 δ hT
        rw [primitiveGaussSum_def, rayClassGaussSum_def,
          tsum_eq_single (1 : (𝓞 K ⧸ 𝔣₀)ˣ) (fun x hx ↦ absurd (Subsingleton.elim x 1) hx)]
        rw [map_one, Units.val_one, one_mul]
        have hspan' : Ideal.span {δ} =
            ((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) * differentIdeal ℤ (𝓞 K) := by
          rw [hT.2.2, show 𝔪.finitePart = 𝔣₀ from rfl, htop, Ideal.mul_top]
          ring
        have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
        have h𝔠cop : (𝔠 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
        have hmem : (coprimeLift h𝔟cop (1 : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) *
            (coprimeLift h𝔠cop (1 : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) ∈
            (𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) :=
          Ideal.mul_mem_mul (coprimeLift h𝔟cop _).2 (coprimeLift h𝔠cop _).2
        obtain ⟨n, hn⟩ := exists_int_eq_trace_div_of_span_eq hT.1 hspan' hmem
        have hq : Algebra.trace ℚ K
            (((coprimeLift h𝔟cop (1 : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
              ((coprimeLift h𝔠cop (1 : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) / (δ : K)) = (n : ℚ) := by
          simpa [map_mul] using hn.symm
        rw [Units.val_one, hq]
        push_cast
        have heq : (2 : ℂ) * Real.pi * I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * I) := by ring
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      have hv1 : v = 1 := Subsingleton.elim _ _
      rw [hτ_one 𝔟₂ 𝔠₂ δ₂ hT₂, hτ_one 𝔟₁ 𝔠₁ δ₁ hT₁, hv1, map_one, Units.val_one, mul_one]
    · have hb_ne' : b ≠ 0 := by
        intro h0
        rw [h0, zero_sub, neg_mem_iff] at hb_sub
        exact htop ((Ideal.eq_top_iff_one 𝔣₀).mpr hb_sub)
      have h𝔟₁cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
        (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₁.2)).2
      have h𝔠₁cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
        (Modulus.mem_integralIdealsPrimeTo.mp 𝔠₁.2)).2
      have h𝔟₂cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
        (Modulus.mem_integralIdealsPrimeTo.mp 𝔟₂.2)).2
      have h𝔠₂cop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
        (Modulus.mem_integralIdealsPrimeTo.mp 𝔠₂.2)).2
      rw [primitiveGaussSum_def, primitiveGaussSum_def, rayClassGaussSum_def,
        rayClassGaussSum_def, ← tsum_mul_left]
      have hshift := (Equiv.mulRight v).tsum_eq fun w : (𝓞 K ⧸ 𝔣₀)ˣ ↦
        (finiteChar ψ w : ℂ) *
          cexp (2 * Real.pi * I *
            (Algebra.trace ℚ K
              (((coprimeLift h𝔟₂cop (w : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
                ((coprimeLift h𝔠₂cop 1 : 𝓞 K) : K) / (δ₂ : K)) : ℝ))
      rw [← hshift]
      refine tsum_congr fun u ↦ ?_
      simp only [Equiv.coe_mulRight, map_mul, Units.val_mul]
      rw [mul_assoc, mul_left_comm (finiteChar ψ u : ℂ) (finiteChar ψ v : ℂ)]
      congr 2
      -- Prove `r₂(u * v) * c₂ / δ₂ - r₁(u) * c₁ / δ₁ ∈ (𝔇_K)⁻¹`.
      set x₂ : 𝓞 K := (coprimeLift h𝔟₂cop ((u * v : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) *
        (coprimeLift h𝔠₂cop 1 : 𝓞 K)
      set x₁ : 𝓞 K := (coprimeLift h𝔟₁cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) *
        (coprimeLift h𝔠₁cop 1 : 𝓞 K)
      have hx₂_mem : x₂ ∈ (𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) :=
        Ideal.mul_mem_mul (coprimeLift h𝔟₂cop _).2 (coprimeLift h𝔠₂cop _).2
      have hx₁_mem : x₁ ∈ (𝔟₁ : Ideal (𝓞 K)) * (𝔠₁ : Ideal (𝓞 K)) :=
        Ideal.mul_mem_mul (coprimeLift h𝔟₁cop _).2 (coprimeLift h𝔠₁cop _).2
      have hdiff_dual : ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        -- Combine coprime ideals `(b)` and `𝔣₀` via `1 = s * b + t` (`t ∈ 𝔣₀`).
        obtain ⟨sb, hsb, t, ht, hsbt⟩ :=
          Submodule.mem_sup.mp (hb_cop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ Ideal.span {b} ⊔ 𝔣₀)
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hsb
        have h1 : ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) =
            (s : K) * ((b : K) * ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K))) +
              (t : K) * ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) := by
          have hsbtK : (b : K) * (s : K) + (t : K) = 1 := by exact_mod_cast hsbt
          linear_combination -(((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) * hsbtK)
        rw [h1]
        have hdual_inv : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
            ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
          rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
        have hdiff0 : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
          rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
          exact differentIdeal_ne_bot
        -- Part 1: `t * (x₂/δ₂ - x₁/δ₁) ∈ 𝔇_K⁻¹` since `t ∈ 𝔣₀` and `x_i ∈ 𝔟_i * 𝔠_i`.
        have hpart2_aux : ∀ (𝔟 𝔠 : integralIdealsPrimeTo 𝔪) (δ : 𝓞 K)
            (hT : IsComplementaryTriple 𝔪 𝔟 𝔠 δ) (x : 𝓞 K),
            x ∈ (𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) →
            (t : K) * ((x : K) / (δ : K)) ∈
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
          intro 𝔟 𝔠 δ hT x hx
          have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hT.1
          have htx : t * x ∈ (𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
            rw [mul_comm t x]
            exact Ideal.mul_mem_mul hx ht
          have hspan' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) =
              (((𝔟 : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀ : Ideal (𝓞 K)) :
                FractionalIdeal (𝓞 K)⁰ K) *
                (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
            rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), ← FractionalIdeal.coeIdeal_mul,
              ← FractionalIdeal.coeIdeal_span_singleton, hT.2.2]
            congr 1
            ring
          have hdual_ne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
            FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
          have hmem_sp : ((t * x : 𝓞 K) : K) ∈
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) *
                FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [hspan', mul_assoc, inv_mul_cancel₀ hdual_ne, mul_one]
            exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ htx
          have hmul := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((δ : K)⁻¹)) hmem_sp
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδK, map_one, one_mul] at hmul
          convert hmul using 1
          push_cast
          ring
        have hpart2 : (t : K) * ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [mul_sub]
          exact Submodule.sub_mem _ (hpart2_aux 𝔟₂ 𝔠₂ δ₂ hT₂ x₂ hx₂_mem)
            (hpart2_aux 𝔟₁ 𝔠₁ δ₁ hT₁ x₁ hx₁_mem)
        -- Part 2: `b * (x₂/δ₂ - x₁/δ₁) = (b * x₂ - a * x₁) / δ₂ ∈ 𝔇_K⁻¹`!
        have hpart1 : (b : K) * ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
          have hab' : (a : K) = (b : K) * ((δ₂ : K) / (δ₁ : K)) := by
            simpa [γ', γ] using hab
          have hrewrite : (b : K) * ((x₂ : K) / (δ₂ : K) - (x₁ : K) / (δ₁ : K)) =
              (((b * x₂ - a * x₁ : 𝓞 K) : K)) / (δ₂ : K) := by
            change _ = ((b : K) * (x₂ : K) - (a : K) * (x₁ : K)) / (δ₂ : K)
            rw [hab']
            field_simp [hδ₁K, hδ₂K]
          rw [hrewrite]
          -- Show `b * x₂ - a * x₁ ∈ 𝔟₂ * 𝔠₂ * 𝔣₀`!
          have hmem_𝔣₀ : b * x₂ - a * x₁ ∈ 𝔣₀ := by
            rw [← Ideal.Quotient.eq]
            simp only [x₂, x₁, map_mul, hb_mk, ha_mk, quotientMk_coprimeLift, one_mul, mul_one,
              Units.val_mul, mul_comm]
          have hmem_bc₂ : b * x₂ - a * x₁ ∈ (𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) := by
            refine ((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K))).sub_mem
              (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K))).mul_mem_left b hx₂_mem) ?_
            -- Show `a * x₁ ∈ 𝔟₂ * 𝔠₂` via fractional ideals.
            have hax₁_frac : ((a * x₁ : 𝓞 K) : K) ∈
                (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
                  FractionalIdeal (𝓞 K)⁰ K) := by
              have hax₁ : ((a * x₁ : 𝓞 K) : K) = (b : K) * (((γ : Kˣ) : K) * (x₁ : K)) := by
                change (a : K) * (x₁ : K) = (b : K) * ((δ₂ : K) / (δ₁ : K) * (x₁ : K))
                rw [hab']
                ring
              rw [hax₁]
              have hγx₁ : ((γ : Kˣ) : K) * (x₁ : K) ∈
                  (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
                    FractionalIdeal (𝓞 K)⁰ K) := by
                have h1 := FractionalIdeal.mul_mem_mul
                  (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((γ : Kˣ) : K))
                  (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hx₁_mem)
                have hγ_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((γ : Kˣ) : K) =
                    (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
                      FractionalIdeal (𝓞 K)⁰ K) *
                      (((𝔟₁ : Ideal (𝓞 K)) * (𝔠₁ : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
                        FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
                  simpa [coe_toPrincipalIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom,
                    Submonoid.coe_mul, Units.val_inv_eq_inv_val] using hγ_ideal
                rwa [hγ_sp, mul_assoc, inv_mul_cancel₀ hbc₁_ne, mul_one] at h1
              exact Submodule.smul_mem _ b hγx₁
            obtain ⟨y, hy, hy_eq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hax₁_frac
            exact (Subtype.ext hy_eq : y = a * x₁) ▸ hy
          have h𝔟₂𝔠₂cop : ((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K))) ⊔ 𝔣₀ = ⊤ :=
            (IsCoprime.mul_left (Ideal.isCoprime_iff_sup_eq.mpr h𝔟₂cop)
              (Ideal.isCoprime_iff_sup_eq.mpr h𝔠₂cop)).sup_eq
          have hmem_prod : b * x₂ - a * x₁ ∈
              (𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) * 𝔣₀ := by
            rw [← ideal_inf_eq_mul_of_sup_eq_top h𝔟₂𝔠₂cop]
            exact ⟨hmem_bc₂, hmem_𝔣₀⟩
          have hspan' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ₂ : K) =
              (((𝔟₂ : Ideal (𝓞 K)) * (𝔠₂ : Ideal (𝓞 K)) * 𝔣₀ : Ideal (𝓞 K)) :
                FractionalIdeal (𝓞 K)⁰ K) *
                (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
            rw [← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), ← FractionalIdeal.coeIdeal_mul,
              ← FractionalIdeal.coeIdeal_span_singleton, hT₂.2.2]
            congr 1
            ring
          have hdual_ne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
            FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
          have hmem_sp : ((b * x₂ - a * x₁ : 𝓞 K) : K) ∈
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ₂ : K) *
                FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [hspan', mul_assoc, inv_mul_cancel₀ hdual_ne, mul_one]
            exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hmem_prod
          have hmul := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((δ₂ : K)⁻¹)) hmem_sp
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ₂K, map_one, one_mul] at hmul
          simpa [div_eq_inv_mul] using hmul
        exact Submodule.add_mem _ (Submodule.smul_mem _ s hpart1) hpart2
      obtain ⟨n, hn⟩ := exists_int_eq_trace_of_mem_inv_different hdiff_dual
      have htr : (Algebra.trace ℚ K ((x₂ : K) / (δ₂ : K)) : ℝ) =
          (Algebra.trace ℚ K ((x₁ : K) / (δ₁ : K)) : ℝ) + (n : ℝ) := by
        have hq : Algebra.trace ℚ K ((x₂ : K) / (δ₂ : K)) =
            Algebra.trace ℚ K ((x₁ : K) / (δ₁ : K)) + (n : ℚ) := by
          rw [hn, ← map_add, add_sub_cancel]
        exact_mod_cast hq
      have htr' : (Algebra.trace ℚ K
          (((coprimeLift h𝔟₂cop ((u : 𝓞 K ⧸ 𝔣₀) * (v : 𝓞 K ⧸ 𝔣₀)) : 𝓞 K) : K) *
            ((coprimeLift h𝔠₂cop 1 : 𝓞 K) : K) / (δ₂ : K)) : ℝ) =
          (Algebra.trace ℚ K
          (((coprimeLift h𝔟₁cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((coprimeLift h𝔠₁cop 1 : 𝓞 K) : K) / (δ₁ : K)) : ℝ) + (n : ℝ) := by
        simpa [x₂, x₁, map_mul, Units.val_mul] using htr
      rw [htr']
      push_cast
      rw [mul_add, Complex.exp_add]
      have h1 : cexp (2 * Real.pi * I * (n : ℂ)) = 1 := by
        have heq : (2 : ℂ) * Real.pi * I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * I) := by ring
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, mul_one]
  -- Combine `hτ_eq` and `hχv`.
  have h10 : (ψ.character.onIdeals 𝔟₁ : ℂ) * (ψ.character.onIdeals 𝔠₁ : ℂ) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have h20 : (ψ.character.onIdeals 𝔟₂ : ℂ) * (ψ.character.onIdeals 𝔠₂ : ℂ) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  rw [hτ_eq, hχv]
  field_simp [h10, h20]

/-- The **root number** `W(ψ)` of a primitive ray class character `ψ`, defined via any
complementary triple `(1, 𝔠, δ)` for `ψ.conductor`. -/
def rootNumber (ψ : PrimitiveRayClassCharacter K) : ℂ :=
  let h := exists_isComplementaryTriple ψ.conductor (1 : integralIdealsPrimeTo ψ.conductor)
  (-I) ^ ψ.conductor.infinitePart.card *
    primitiveGaussSum ψ h.choose_spec.choose_spec /
    ((√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ) *
      ((ψ.character.onIdeals (1 : integralIdealsPrimeTo ψ.conductor) : ℂ) *
        (ψ.character.onIdeals h.choose : ℂ)))

/-- `rootNumber ψ` is computed by ANY complementary triple `(𝔟, 𝔠, δ)`. -/
theorem rootNumber_eq_of_isComplementaryTriple (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) :
    rootNumber ψ =
      (-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ hT /
        ((√(Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℂ) *
          ((ψ.character.onIdeals 𝔟 : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ))) := by
  have heq := primitiveGaussSum_div_character_eq ψ
    (exists_isComplementaryTriple ψ.conductor
      (1 : integralIdealsPrimeTo ψ.conductor)).choose_spec.choose_spec
    hT
  have hdiv : ∀ a b c d : ℂ, a * b / (c * d) = (a / c) * (b / d) := fun a b c d ↦ by ring
  rw [rootNumber, hdiv, hdiv, heq]

/-- Every primitive ray class character has root number of unit modulus: `‖rootNumber ψ‖ = 1`. -/
theorem norm_rootNumber (ψ : PrimitiveRayClassCharacter K) : ‖rootNumber ψ‖ = 1 := by
  obtain ⟨𝔠, δ, hT⟩ := exists_isComplementaryTriple ψ.conductor 1
  rw [rootNumber_eq_of_isComplementaryTriple ψ hT, norm_div, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, norm_primitiveGaussSum ψ hT,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    RayClassCharacter.onIdeals_apply, RayClassCharacter.onIdeals_apply,
    norm_rayClassCharacter_eq_one, norm_rayClassCharacter_eq_one, mul_one, mul_one]
  have hpos : (0 : ℝ) < Ideal.absNorm ψ.conductor.finitePart := by
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
  exact div_self (Real.sqrt_pos.mpr hpos).ne'

/-- The root number of the trivial primitive character is `1`. -/
@[simp]
theorem rootNumber_one : rootNumber (1 : PrimitiveRayClassCharacter K) = 1 := by
  obtain ⟨𝔠, δ, hT⟩ := exists_isComplementaryTriple (1 : PrimitiveRayClassCharacter K).conductor 1
  rw [rootNumber_eq_of_isComplementaryTriple 1 hT]
  have htop : (1 : PrimitiveRayClassCharacter K).conductor.finitePart = ⊤ := by
    rw [PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart]
  have : Subsingleton (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  have hτ : primitiveGaussSum (1 : PrimitiveRayClassCharacter K) hT = 1 := by
    rw [primitiveGaussSum_def, rayClassGaussSum_def,
      tsum_eq_single (1 : (𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart)ˣ)
        (fun x hx ↦ absurd (Subsingleton.elim x 1) hx)]
    rw [map_one, Units.val_one, one_mul]
    have hspan' : Ideal.span {δ} =
        (((1 : integralIdealsPrimeTo (1 : PrimitiveRayClassCharacter K).conductor) :
            Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K))) *
          differentIdeal ℤ (𝓞 K) := by
      rw [hT.2.2, htop, Ideal.mul_top]
      ring
    have h1cop : ((1 : integralIdealsPrimeTo (1 : PrimitiveRayClassCharacter K).conductor) :
        Ideal (𝓞 K)) ⊔ (1 : PrimitiveRayClassCharacter K).conductor.finitePart = ⊤ :=
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp
        (1 : integralIdealsPrimeTo (1 : PrimitiveRayClassCharacter K).conductor).2)).2
    have h𝔠cop : (𝔠 : Ideal (𝓞 K)) ⊔ (1 : PrimitiveRayClassCharacter K).conductor.finitePart = ⊤ :=
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
    have hmem : (coprimeLift h1cop
          (1 : 𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) : 𝓞 K) *
        (coprimeLift h𝔠cop
          (1 : 𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) : 𝓞 K) ∈
        ((1 : integralIdealsPrimeTo (1 : PrimitiveRayClassCharacter K).conductor) :
          Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) :=
      Ideal.mul_mem_mul (coprimeLift h1cop _).2 (coprimeLift h𝔠cop _).2
    obtain ⟨n, hn⟩ := exists_int_eq_trace_div_of_span_eq hT.1 hspan' hmem
    have hq : Algebra.trace ℚ K
        (((coprimeLift h1cop
            (1 : 𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) : 𝓞 K) : K) *
          ((coprimeLift h𝔠cop
            (1 : 𝓞 K ⧸ (1 : PrimitiveRayClassCharacter K).conductor.finitePart) : 𝓞 K) : K) /
          (δ : K)) =
        (n : ℚ) := by
      simpa [map_mul] using hn.symm
    rw [Units.val_one, hq]
    push_cast
    have heq : (2 : ℂ) * Real.pi * I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * I) := by ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hinf : (1 : PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by
    rw [PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart]
  rw [hτ, hinf, htop]
  simp [Ideal.absNorm_top]

/-- The root numbers of `ψ` and `ψ⁻¹` are mutual inverses: `W(ψ) * W(ψ⁻¹) = 1`. -/
theorem rootNumber_mul_inv (ψ : PrimitiveRayClassCharacter K) :
    rootNumber ψ * rootNumber ψ⁻¹ = 1 := by
  classical
  obtain ⟨𝔠, δ, hT⟩ := exists_isComplementaryTriple ψ.conductor 1
  have hT_inv : IsComplementaryTriple ψ⁻¹.conductor 𝔠 1 δ := by
    refine ⟨hT.1, hT.2.1, ?_⟩
    change Ideal.span {δ} = (𝔠 : Ideal (𝓞 K)) * ψ.conductor.finitePart *
      differentIdeal ℤ (𝓞 K) * ((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K))
    rw [hT.2.2]
    ring
  set 𝔣₀ := ψ.conductor.finitePart
  have h1cop : ((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp
      (1 : integralIdealsPrimeTo ψ.conductor).2)).2
  have h𝔠cop : (𝔠 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2
  have hspan' : Ideal.span {δ} =
      (((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀) *
        differentIdeal ℤ (𝓞 K) := by
    rw [hT.2.2]
    ring
  have hconj_τ : conj (primitiveGaussSum ψ hT) =
      ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) * primitiveGaussSum ψ⁻¹ hT_inv := by
    have : Finite (𝓞 K ⧸ 𝔣₀) := Ideal.finiteQuotientOfFreeOfNeBot 𝔣₀ ψ.conductor.finitePart_ne_bot
    cases nonempty_fintype (𝓞 K ⧸ 𝔣₀)ˣ
    have hneg1 : (finiteChar ψ (-1 : (𝓞 K ⧸ 𝔣₀)ˣ) : ℂ) =
        (-1 : ℂ) ^ ψ.conductor.infinitePart.card := by
      have hu := finiteCharExt_mul_archSign_unit ψ (-1 : (𝓞 K)ˣ)
      have hmk : Ideal.Quotient.mk 𝔣₀ ((-1 : (𝓞 K)ˣ) : 𝓞 K) = (-1 : (𝓞 K ⧸ 𝔣₀)ˣ) := by simp
      rw [finiteCharExt_of_isUnit ψ hmk] at hu
      have harch : (archSign ψ.conductor.infinitePart ((-1 : (𝓞 K)ˣ) : K) : ℂ) =
          (-1 : ℂ) ^ ψ.conductor.infinitePart.card := by
        simpa using congrArg ((↑) : ℝ → ℂ) (archSign_neg_one ψ.conductor.infinitePart)
      rw [harch] at hu
      have hsq : ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) *
          ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) = 1 := by
        rw [← mul_pow]
        norm_num
      exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (hu.trans hsq.symm)
    rw [primitiveGaussSum_def, primitiveGaussSum_def, rayClassGaussSum_def, rayClassGaussSum_def,
      tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum]
    have hshift := Equiv.sum_comp (Equiv.mulLeft (-1 : (𝓞 K ⧸ 𝔣₀)ˣ)) fun u : (𝓞 K ⧸ 𝔣₀)ˣ ↦
      conj ((finiteChar ψ u : ℂ) *
        cexp (2 * Real.pi * I *
          (Algebra.trace ℚ K
            (((coprimeLift h1cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
              ((coprimeLift h𝔠cop 1 : 𝓞 K) : K) / (δ : K)) : ℝ)))
    rw [← hshift]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, Units.val_mul, map_mul,
      conj_finiteChar_eq_inv, conj_finiteChar_eq_inv, ← Complex.exp_conj]
    have hconj_neg : (finiteChar ψ⁻¹ (-1 : (𝓞 K ⧸ 𝔣₀)ˣ) : ℂ) =
        (-1 : ℂ) ^ ψ.conductor.infinitePart.card := by
      rw [← conj_finiteChar_eq_inv, hneg1, map_pow, map_neg, map_one]
    rw [hconj_neg, mul_assoc]
    congr 2
    -- Compare `exp (-2πi Tr(r₁(-u) c₁ / δ))` with `exp (2πi Tr(r_𝔠(u) b₁ / δ))`.
    have hsub : -(coprimeLift h1cop ((-1 * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) *
        (coprimeLift h𝔠cop 1 : 𝓞 K) -
        (coprimeLift h𝔠cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) * (coprimeLift h1cop 1 : 𝓞 K) ∈
        ((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)) * (𝔠 : Ideal (𝓞 K)) * 𝔣₀ := by
      have h1𝔠cop : (((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)) *
          (𝔠 : Ideal (𝓞 K))) ⊔ 𝔣₀ = ⊤ :=
        (IsCoprime.mul_left (Ideal.isCoprime_iff_sup_eq.mpr h1cop)
          (Ideal.isCoprime_iff_sup_eq.mpr h𝔠cop)).sup_eq
      rw [← ideal_inf_eq_mul_of_sup_eq_top h1𝔠cop]
      refine ⟨(((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)) *
          (𝔠 : Ideal (𝓞 K))).sub_mem
        (Ideal.mul_mem_mul
          (((1 : integralIdealsPrimeTo ψ.conductor) : Ideal (𝓞 K)).neg_mem
            (coprimeLift h1cop _).2)
          (coprimeLift h𝔠cop _).2)
        (by
          rw [mul_comm (coprimeLift h𝔠cop _ : 𝓞 K)]
          exact Ideal.mul_mem_mul (coprimeLift h1cop _).2 (coprimeLift h𝔠cop _).2),
        ?_⟩
      exact Ideal.Quotient.eq.mp (by
        rw [map_mul, map_neg, map_mul, quotientMk_coprimeLift, quotientMk_coprimeLift,
          quotientMk_coprimeLift, quotientMk_coprimeLift]
        simp)
    have hcexp := cexp_two_pi_I_trace_eq_of_sub_mem hT.1 hspan' hsub
    have hL : cexp (conj (2 * Real.pi * I *
        (Algebra.trace ℚ K
          (((coprimeLift h1cop ((-1 * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((coprimeLift h𝔠cop 1 : 𝓞 K) : K) / (δ : K)) : ℝ))) =
        cexp (2 * Real.pi * I *
          (Algebra.trace ℚ K
            (((-(coprimeLift h1cop ((-1 * u : _ˣ) : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) *
              (coprimeLift h𝔠cop 1 : 𝓞 K) : 𝓞 K) : K) / (δ : K)) : ℝ)) := by
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_mul, map_neg,
        neg_div, Rat.cast_neg, Complex.ofReal_neg]
      ring
    rw [hL, hcexp]
    congr 2
  rw [rootNumber_eq_of_isComplementaryTriple ψ hT,
    rootNumber_eq_of_isComplementaryTriple ψ⁻¹ hT_inv]
  have hτ_prod : primitiveGaussSum ψ hT * primitiveGaussSum ψ⁻¹ hT_inv =
      ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) * (Ideal.absNorm 𝔣₀ : ℂ) := by
    have hnsq : primitiveGaussSum ψ hT * conj (primitiveGaussSum ψ hT) =
        (Ideal.absNorm 𝔣₀ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_primitiveGaussSum ψ hT,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_cast
    rw [hconj_τ] at hnsq
    have hsq : ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) *
        ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) = 1 := by
      rw [← mul_pow]; norm_num
    have hstep : ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) *
        (primitiveGaussSum ψ hT *
          (((-1 : ℂ) ^ ψ.conductor.infinitePart.card) * primitiveGaussSum ψ⁻¹ hT_inv)) =
        primitiveGaussSum ψ hT * primitiveGaussSum ψ⁻¹ hT_inv := by
      calc ((-1 : ℂ) ^ ψ.conductor.infinitePart.card) *
            (primitiveGaussSum ψ hT *
              (((-1 : ℂ) ^ ψ.conductor.infinitePart.card) * primitiveGaussSum ψ⁻¹ hT_inv))
          = (((-1 : ℂ) ^ ψ.conductor.infinitePart.card) *
              ((-1 : ℂ) ^ ψ.conductor.infinitePart.card)) *
            (primitiveGaussSum ψ hT * primitiveGaussSum ψ⁻¹ hT_inv) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [← hstep, hnsq]
  have hI_sq : (-I : ℂ) ^ ψ.conductor.infinitePart.card * (-I : ℂ) ^ ψ.conductor.infinitePart.card =
      (-1 : ℂ) ^ ψ.conductor.infinitePart.card := by
    rw [← mul_pow]
    congr 1
    simp
  have hsqrt_sq : ((√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) * (√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ)) =
      (Ideal.absNorm 𝔣₀ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hpos : (Ideal.absNorm 𝔣₀ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
  have hχc0 : (ψ.character.onIdeals 𝔠 : ℂ) ≠ 0 := Units.ne_zero _
  have hχc_inv : (ψ⁻¹.character.onIdeals 𝔠 : ℂ) = (ψ.character.onIdeals 𝔠 : ℂ)⁻¹ := by
    rw [RayClassCharacter.onIdeals_apply, RayClassCharacter.onIdeals_apply,
      PrimitiveRayClassCharacter.character_inv]
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rfl
  have h1_val : (ψ.character.onIdeals (1 : integralIdealsPrimeTo ψ.conductor) : ℂ) = 1 := by
    rw [map_one, Units.val_one]
  have h1_val' : (ψ⁻¹.character.onIdeals (1 : integralIdealsPrimeTo ψ⁻¹.conductor) : ℂ) = 1 := by
    rw [map_one, Units.val_one]
  change ((-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ hT /
      ((√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) *
        ((ψ.character.onIdeals 1 : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ)))) *
    ((-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ⁻¹ hT_inv /
      ((√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) *
        ((ψ⁻¹.character.onIdeals 𝔠 : ℂ) * (ψ⁻¹.character.onIdeals 1 : ℂ)))) = 1
  rw [h1_val, h1_val', hχc_inv, one_mul, mul_one, div_mul_div_comm]
  have hnum : (-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ hT *
      ((-I) ^ ψ.conductor.infinitePart.card * primitiveGaussSum ψ⁻¹ hT_inv) =
      (Ideal.absNorm 𝔣₀ : ℂ) := by
    calc _ = ((-I) ^ ψ.conductor.infinitePart.card * (-I) ^ ψ.conductor.infinitePart.card) *
          (primitiveGaussSum ψ hT * primitiveGaussSum ψ⁻¹ hT_inv) := by ring
      _ = (-1 : ℂ) ^ ψ.conductor.infinitePart.card *
          ((-1 : ℂ) ^ ψ.conductor.infinitePart.card * (Ideal.absNorm 𝔣₀ : ℂ)) := by
          rw [hI_sq, hτ_prod]
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ ψ.conductor.infinitePart.card * (Ideal.absNorm 𝔣₀ : ℂ) := by
          rw [← mul_assoc, ← mul_pow]
      _ = (Ideal.absNorm 𝔣₀ : ℂ) := by norm_num
  have hden : (√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ) *
      ((√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ)⁻¹) =
      (Ideal.absNorm 𝔣₀ : ℂ) := by
    calc _ = ((√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ) * (√(Ideal.absNorm 𝔣₀ : ℝ) : ℂ)) *
          ((ψ.character.onIdeals 𝔠 : ℂ) * (ψ.character.onIdeals 𝔠 : ℂ)⁻¹) := by ring
      _ = (Ideal.absNorm 𝔣₀ : ℂ) := by rw [hsqrt_sq, mul_inv_cancel₀ hχc0, mul_one]
  rw [hnum, hden, div_self hpos]

/-! ### 4. The twisted theta series and its Poisson transformation -/

/-- Squared absolute values `(w a ^ 2)_w` of `a : K` as an archimedean parameter. -/
def placeSq (a : K) : realSpace K :=
  fun w ↦ w a ^ 2

omit [NumberField K] in
@[simp]
theorem placeSq_apply (a : K) (w : InfinitePlace K) : placeSq a w = w a ^ 2 := by rfl

omit [NumberField K] in
theorem placeSq_pos {a : K} (ha : a ≠ 0) (w : InfinitePlace K) : 0 < placeSq a w :=
  pow_pos (pos_iff.mpr ha) 2

theorem archNorm_placeSq (a : K) : archNorm (placeSq a) = |Algebra.norm ℚ a| ^ 2 := by
  rw [archNorm_apply]
  simp_rw [placeSq_apply, ← pow_mul, mul_comm 2, pow_mul, Finset.prod_pow, prod_eq_abs_norm]

/-- Scaling `twistedArchGaussian` by an arbitrary `a : K` in the lattice argument extracts
`archSign S a` and multiplies `y` by `placeSq a`. -/
theorem twistedArchGaussian_mul_mixedEmbedding
    (S : Finset {w : InfinitePlace K // w.IsReal}) (a : K) (y : realSpace K) (x : mixedSpace K) :
    twistedArchGaussian S y (mixedEmbedding K a * x) =
      (archSign S a : ℂ) * twistedArchGaussian S (placeSq a * y) x := by
  rw [twistedArchGaussian_def, twistedArchGaussian_def, archSign_def, ← mul_assoc,
    ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  have hexp : archGaussian y (mixedEmbedding K a * x) = archGaussian (placeSq a * y) x := by
    simp only [archGaussian_apply]
    congr 3
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hnorm : normAtPlace w (mixedEmbedding K a * x) = w a * normAtPlace w x := by
      rcases isReal_or_isComplex w with hw | hw
      · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw, Prod.fst_mul,
          Pi.mul_apply, norm_mul, mixedEmbedding_apply_isReal]
        congr 1
        rw [← Complex.norm_real, embedding_of_isReal_apply hw, InfinitePlace.norm_embedding_eq]
      · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw, Prod.snd_mul,
          Pi.mul_apply, norm_mul, mixedEmbedding_apply_isComplex, InfinitePlace.norm_embedding_eq]
    rw [hnorm, Pi.mul_apply, placeSq_apply]
    ring
  rw [hexp]
  congr 2
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hreal : (mixedEmbedding K a * x).1 w = embedding_of_isReal w.2 a * x.1 w := by
    rw [Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal]
  have habs : |embedding_of_isReal w.2 a| = w.1 a := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, embedding_of_isReal_apply w.2,
      InfinitePlace.norm_embedding_eq]
  have hsign : Real.sign (embedding_of_isReal w.2 a) * w.1 a = embedding_of_isReal w.2 a := by
    rw [← habs]
    rcases lt_trichotomy (embedding_of_isReal w.2 a) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  have hsqrt : √((placeSq a * y) w.1) = w.1 a * √(y w.1) := by
    rw [Pi.mul_apply, placeSq_apply, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by rw [← habs]; exact abs_nonneg _)]
  rw [hreal, hsqrt]
  calc √(y w.1) * (embedding_of_isReal w.2 a * x.1 w)
      = √(y w.1) * ((Real.sign (embedding_of_isReal w.2 a) * w.1 a) * x.1 w) := by rw [hsign]
    _ = Real.sign (embedding_of_isReal w.2 a) * (w.1 a * √(y w.1) * x.1 w) := by ring

/-- `twistedArchGaussian` under `traceToEuclidean K` multiplies the parameter by
`(mult w ^ 2)_w`. -/
theorem twistedArchGaussian_traceToEuclidean
    (S : Finset {w : InfinitePlace K // w.IsReal}) (y : realSpace K) (x : mixedSpace K) :
    twistedArchGaussian S y (traceToEuclidean K x) =
      twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * y) x := by
  rw [twistedArchGaussian_def, twistedArchGaussian_def]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isReal, Pi.mul_apply, mult_isReal w]
    simp
  · simp only [archGaussian_apply]
    congr 3
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_traceToEuclidean, Pi.mul_apply]
    ring

/-- The **twisted theta series** of a primitive ray class character `ψ` and an integral ideal
`𝔟` prime to `ψ.conductor`. -/
def twistedTheta (ψ : PrimitiveRayClassCharacter K) (𝔟 : integralIdealsPrimeTo ψ.conductor)
    (y : realSpace K) : ℂ :=
  ∑' a : (𝔟 : Ideal (𝓞 K)),
    finiteCharExt ψ (a : 𝓞 K) *
      twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K))

theorem twistedTheta_def (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (y : realSpace K) :
    twistedTheta ψ 𝔟 y =
      ∑' a : (𝔟 : Ideal (𝓞 K)),
        finiteCharExt ψ (a : 𝓞 K) *
          twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K)) := by
  rfl

/-- Constant term (`a = 0`) of `twistedTheta ψ 𝔟 y`: equals `1` if `ψ.conductor = 1`, else `0`. -/
def twistedThetaConst (ψ : PrimitiveRayClassCharacter K) : ℂ :=
  finiteCharExt ψ 0 *
    twistedArchGaussian ψ.conductor.infinitePart (fun _ ↦ 1) 0

theorem twistedThetaConst_eq_ite (ψ : PrimitiveRayClassCharacter K) :
    twistedThetaConst ψ =
      @ite ℂ (ψ.conductor = Modulus.one K) (Classical.propDecidable _) 1 0 := by
  by_cases h1 : ψ.conductor = Modulus.one K
  · simp only [twistedThetaConst, h1, ↓reduceIte]
    have hfin : (Modulus.one K).finitePart = ⊤ := Modulus.one_finitePart
    have hinf : (Modulus.one K).infinitePart = ∅ := Modulus.one_infinitePart
    have hfin' : ψ.conductor.finitePart = ⊤ := by rw [h1, hfin]
    rw [finiteCharExt_zero_of_eq_top ψ hfin', twistedArchGaussian_def, hinf]
    simp [archGaussian_apply]
  · simp only [twistedThetaConst, h1, ↓reduceIte]
    by_cases hfin : ψ.conductor.finitePart = ⊤
    · have hinf : ψ.conductor.infinitePart.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact h1 (Modulus.ext (hfin.trans Modulus.one_finitePart.symm)
          (hemp.trans Modulus.one_infinitePart.symm))
      rw [twistedArchGaussian_zero_of_nonempty hinf, mul_zero]
    · rw [finiteCharExt_zero_of_ne_top ψ hfin, zero_mul]

/-- The constant term of `twistedTheta` for the trivial character is `1`. -/
@[simp]
theorem twistedThetaConst_one :
    twistedThetaConst (1 : PrimitiveRayClassCharacter K) = 1 := by
  rw [twistedThetaConst_eq_ite]
  simp [PrimitiveRayClassCharacter.conductor_one]

/-- The ideal `𝔟` as a unit fractional ideal `(FractionalIdeal (𝓞 K)⁰ K)ˣ`. -/
def fractionalIdealOfPrimeTo {𝔪 : Modulus K} (𝔟 : integralIdealsPrimeTo 𝔪) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) <| by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1

@[simp]
theorem coe_fractionalIdealOfPrimeTo {𝔪 : Modulus K} (𝔟 : integralIdealsPrimeTo 𝔪) :
    (fractionalIdealOfPrimeTo 𝔟 : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : Ideal (𝓞 K)) := (rfl)

/-- Bijection between `a : (𝔟 : Ideal (𝓞 K))` and `idealLattice K (fractionalIdealOfPrimeTo 𝔟)`. -/
private def idealEquivIdealLattice {𝔪 : Modulus K} (𝔟 : integralIdealsPrimeTo 𝔪) :
    ↥(𝔟 : Ideal (𝓞 K)) ≃ idealLattice K (fractionalIdealOfPrimeTo 𝔟) where
  toFun a := ⟨mixedEmbedding K ((a : 𝓞 K) : K),
    (mem_idealLattice K (I := fractionalIdealOfPrimeTo 𝔟)).mpr ⟨((a : 𝓞 K) : K),
      FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ a.2, rfl⟩⟩
  invFun ℓ :=
    let h := (mem_idealLattice K (I := fractionalIdealOfPrimeTo 𝔟)).mp ℓ.2
    let h' := (FractionalIdeal.mem_coeIdeal _).mp h.choose_spec.1
    ⟨h'.choose, h'.choose_spec.1⟩
  left_inv a := by
    ext
    have h := ((mem_idealLattice K (I := fractionalIdealOfPrimeTo 𝔟)).mp
      ((mem_idealLattice K (I := fractionalIdealOfPrimeTo 𝔟)).mpr ⟨((a : 𝓞 K) : K),
        FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ a.2, rfl⟩)).choose_spec
    have h' := ((FractionalIdeal.mem_coeIdeal _).mp h.1).choose_spec
    have hK : ((((FractionalIdeal.mem_coeIdeal _).mp h.1).choose : 𝓞 K) : K) =
        ((a : 𝓞 K) : K) :=
      h'.2.trans ((mixedEmbedding K).injective h.2)
    exact hK
  right_inv ℓ := by
    ext : 1
    have h := ((mem_idealLattice K (I := fractionalIdealOfPrimeTo 𝔟)).mp ℓ.2).choose_spec
    have h' := ((FractionalIdeal.mem_coeIdeal _).mp h.1).choose_spec
    exact congrArg (mixedEmbedding K) h'.2 |>.trans h.2

/-- Summability of the terms in `twistedTheta ψ 𝔟 y` for positive `y`. -/
theorem summable_twistedTheta (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    Summable fun a : (𝔟 : Ideal (𝓞 K)) ↦
      finiteCharExt ψ (a : 𝓞 K) *
        twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K)) := by
  classical
  have hhalf : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num) (hy w)
  have hs : Summable fun ℓ : idealLattice K (fractionalIdealOfPrimeTo 𝔟) ↦
      ‖archGaussian ((1 / 2 : ℝ) • y) (ℓ : mixedSpace K)‖ :=
    (summable_archGaussian (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) _ hhalf).norm
  refine Summable.of_norm_bounded (hs.comp_injective (idealEquivIdealLattice 𝔟).injective) ?_
  intro a
  rw [Function.comp_apply, norm_mul]
  calc ‖finiteCharExt ψ (a : 𝓞 K)‖ *
        ‖twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K))‖
      ≤ 1 * ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K ((a : 𝓞 K) : K))‖ :=
        mul_le_mul (norm_finiteCharExt_le_one ψ a)
          (norm_twistedArchGaussian_le_archGaussian_half _ hy _)
          (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul]; rfl

/-- Unit invariance of `twistedTheta ψ 𝔟`:
`twistedTheta ψ 𝔟 (unitScale u y) = twistedTheta ψ 𝔟 y`. -/
theorem twistedTheta_unitScale (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (u : (𝓞 K)ˣ) (y : realSpace K) :
    twistedTheta ψ 𝔟 (unitScale u y) = twistedTheta ψ 𝔟 y := by
  let e : ↥(𝔟 : Ideal (𝓞 K)) ≃ ↥(𝔟 : Ideal (𝓞 K)) :=
    { toFun := fun a ↦ ⟨(u : 𝓞 K) * (a : 𝓞 K), (𝔟 : Ideal (𝓞 K)).mul_mem_left _ a.2⟩
      invFun := fun a ↦ ⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (a : 𝓞 K),
        (𝔟 : Ideal (𝓞 K)).mul_mem_left _ a.2⟩
      left_inv := fun a ↦ by ext; simp [← mul_assoc]
      right_inv := fun a ↦ by ext; simp [← mul_assoc] }
  rw [twistedTheta_def, twistedTheta_def]
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hsmul : mixedEmbedding K (((e a : 𝓞 K) : K)) =
      u • mixedEmbedding K ((a : 𝓞 K) : K) := by
    change mixedEmbedding K (((u : 𝓞 K) : K) * ((a : 𝓞 K) : K)) = _
    rw [map_mul, unitSMul_smul]
  rw [hsmul, twistedArchGaussian_unit_smul, show (e a : 𝓞 K) = (u : 𝓞 K) * (a : 𝓞 K) from rfl,
    finiteCharExt_mul]
  have hcompat := finiteCharExt_mul_archSign_unit ψ u
  rw [archSign_def] at hcompat
  calc finiteCharExt ψ (u : 𝓞 K) * finiteCharExt ψ (a : 𝓞 K) *
        (((∏ w ∈ ψ.conductor.infinitePart,
            Real.sign (embedding_of_isReal w.2 (u : K)) : ℝ) : ℂ) *
          twistedArchGaussian ψ.conductor.infinitePart (unitScale u y)
            (mixedEmbedding K ((a : 𝓞 K) : K)))
      = (finiteCharExt ψ (u : 𝓞 K) *
          ((∏ w ∈ ψ.conductor.infinitePart,
            Real.sign (embedding_of_isReal w.2 (u : K)) : ℝ) : ℂ)) *
        (finiteCharExt ψ (a : 𝓞 K) *
          twistedArchGaussian ψ.conductor.infinitePart (unitScale u y)
            (mixedEmbedding K ((a : 𝓞 K) : K))) := by ring
    _ = _ := by rw [hcompat, one_mul]

/-- Domination of `twistedTheta ψ 𝔟 y - twistedThetaConst ψ` by the untwisted theta series
at `(1/2 : ℝ) • y`. -/
theorem norm_twistedTheta_sub_const_le (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ‖twistedTheta ψ 𝔟 y - twistedThetaConst ψ‖ ≤
      ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) ((1 / 2 : ℝ) • y) - 1‖ := by
  classical
  have hhalf : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num) (hy w)
  have hterm0 : finiteCharExt ψ 0 *
      twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((0 : 𝓞 K) : K)) =
      twistedThetaConst ψ := by
    rw [twistedThetaConst]
    simp only [map_zero]
    by_cases hS : ψ.conductor.infinitePart.Nonempty
    · rw [twistedArchGaussian_zero_of_nonempty hS, twistedArchGaussian_zero_of_nonempty hS]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp [twistedArchGaussian_empty, archGaussian_apply]
  have hsplit : twistedTheta ψ 𝔟 y - twistedThetaConst ψ =
      ∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0},
        finiteCharExt ψ ((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) *
          twistedArchGaussian ψ.conductor.infinitePart y
            (mixedEmbedding K (((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) : K)) := by
    rw [twistedTheta_def,
      (summable_twistedTheta ψ 𝔟 hy).tsum_eq_add_tsum_ite (0 : (𝔟 : Ideal (𝓞 K)))]
    rw [show (0 : (𝔟 : Ideal (𝓞 K))).1 = 0 from rfl, hterm0, add_sub_cancel_left]
    symm
    change (∑' a : ↥({a : (𝔟 : Ideal (𝓞 K)) | a ≠ 0} : Set _),
        finiteCharExt ψ ((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) *
          twistedArchGaussian ψ.conductor.infinitePart y
            (mixedEmbedding K (((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) : K))) = _
    rw [tsum_subtype {a : (𝔟 : Ideal (𝓞 K)) | a ≠ 0}
      (fun a : (𝔟 : Ideal (𝓞 K)) ↦ finiteCharExt ψ (a : 𝓞 K) *
        twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K)))]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a = 0 <;> simp [Set.indicator, ha]
  rw [hsplit, latticeTheta_eq_one_add _ _ hhalf, add_sub_cancel_left]
  -- Every summand of `latticeTheta - 1` is positive real!
  have hpos_sum : ‖∑' x : {x : idealLattice K (fractionalIdealOfPrimeTo 𝔟) // x ≠ 0},
      archGaussian ((1 / 2 : ℝ) • y) (x : mixedSpace K)‖ =
      ∑' x : {x : idealLattice K (fractionalIdealOfPrimeTo 𝔟) // x ≠ 0},
        ‖archGaussian ((1 / 2 : ℝ) • y) (x : mixedSpace K)‖ := by
    have hreal (x : {x : idealLattice K (fractionalIdealOfPrimeTo 𝔟) // x ≠ 0}) :
        archGaussian ((1 / 2 : ℝ) • y) (x : mixedSpace K) =
          (‖archGaussian ((1 / 2 : ℝ) • y) (x : mixedSpace K)‖ : ℂ) := by
      rw [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    conv_lhs =>
      arg 1
      rw [tsum_congr hreal, ← Complex.ofReal_tsum]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  rw [hpos_sum]
  let e : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} ≃
      {x : idealLattice K (fractionalIdealOfPrimeTo 𝔟) // x ≠ 0} :=
    (idealEquivIdealLattice 𝔟).subtypeEquiv fun a ↦ by
      constructor <;> intro h h0 <;> apply h
      · exact (idealEquivIdealLattice 𝔟).injective (h0.trans (by
          ext : 1; simp [idealEquivIdealLattice]))
      · subst h0; ext : 1; simp [idealEquivIdealLattice]
  rw [← e.tsum_eq]
  have hdom : Summable fun a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} ↦
      ‖archGaussian ((1 / 2 : ℝ) • y) ((e a : idealLattice K (fractionalIdealOfPrimeTo 𝔟)) :
        mixedSpace K)‖ :=
    ((summable_archGaussian _ _ hhalf).norm.subtype _).comp_injective e.injective
  refine norm_tsum_le_tsum_norm (summable_twistedTheta ψ 𝔟 hy |>.subtype _ |>.norm) |>.trans ?_
  refine Summable.tsum_le_tsum (fun a ↦ ?_)
    ((summable_twistedTheta ψ 𝔟 hy).subtype _).norm hdom
  dsimp only [Function.comp_apply]
  rw [norm_mul]
  calc ‖finiteCharExt ψ ((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K)‖ *
        ‖twistedArchGaussian ψ.conductor.infinitePart y
          (mixedEmbedding K (((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) : K))‖
      ≤ 1 * ‖archGaussian ((1 / 2 : ℝ) • y)
          (mixedEmbedding K (((a : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) : K))‖ :=
        mul_le_mul (norm_finiteCharExt_le_one ψ _)
          (norm_twistedArchGaussian_le_archGaussian_half _ hy _) (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul]; rfl

/-- Pointwise bound on `twistedTheta ψ 𝔟 y` when every coordinate `y w ≥ t > 0`. -/
theorem norm_twistedTheta_le_latticeTheta (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {y z : realSpace K}
    (hz : ∀ w, 0 < z w) (hzy : ∀ w, z w ≤ y w) :
    ‖twistedTheta ψ 𝔟 y‖ ≤
      ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) ((1 / 2 : ℝ) • z)‖ := by
  classical
  have hy : ∀ w, 0 < y w := fun w ↦ lt_of_lt_of_le (hz w) (hzy w)
  have hhalf_z : ∀ w, 0 < ((1 / 2 : ℝ) • z) w := fun w ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (hz w)
  have hhalf_y : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (hy w)
  have hle_y : ‖twistedTheta ψ 𝔟 y‖ ≤
      ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) ((1 / 2 : ℝ) • y)‖ := by
    have hpos_sum : ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) ((1 / 2 : ℝ) • y)‖ =
        ∑' ℓ : idealLattice K (fractionalIdealOfPrimeTo 𝔟),
          ‖archGaussian ((1 / 2 : ℝ) • y) (ℓ : mixedSpace K)‖ := by
      have hreal (ℓ : idealLattice K (fractionalIdealOfPrimeTo 𝔟)) :
          archGaussian ((1 / 2 : ℝ) • y) (ℓ : mixedSpace K) =
            (‖archGaussian ((1 / 2 : ℝ) • y) (ℓ : mixedSpace K)‖ : ℂ) := by
        rw [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [latticeTheta_def]
      conv_lhs =>
        arg 1
        rw [tsum_congr hreal, ← Complex.ofReal_tsum]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    rw [hpos_sum, ← (idealEquivIdealLattice 𝔟).tsum_eq, twistedTheta_def]
    refine (norm_tsum_le_tsum_norm (summable_twistedTheta ψ 𝔟 hy).norm).trans ?_
    refine Summable.tsum_le_tsum (fun a ↦ ?_) (summable_twistedTheta ψ 𝔟 hy).norm
      ((summable_archGaussian _ _ hhalf_y).norm.comp_injective (idealEquivIdealLattice 𝔟).injective)
    rw [norm_mul]
    calc ‖finiteCharExt ψ (a : 𝓞 K)‖ *
          ‖twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K))‖
        ≤ 1 * ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K ((a : 𝓞 K) : K))‖ :=
          mul_le_mul (norm_finiteCharExt_le_one ψ _)
            (norm_twistedArchGaussian_le_archGaussian_half _ hy _) (norm_nonneg _) zero_le_one
      _ = _ := by rw [one_mul]; rfl
  exact hle_y.trans (norm_latticeTheta_le _ hhalf_z fun w ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hzy w])

/-- Continuity of `twistedTheta ψ 𝔟` at every positive parameter `y`. -/
theorem continuousAt_twistedTheta (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) :
    ContinuousAt (twistedTheta ψ 𝔟) y₀ := by
  classical
  let z : realSpace K := (1 / 2 : ℝ) • y₀
  have hz : ∀ w, 0 < z w := fun w ↦ by
    simp only [z, Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (hy₀ w)
  let U : Set (realSpace K) := Set.univ.pi fun w ↦ Set.Ioi (z w)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun w _ ↦ isOpen_Ioi
  have hy₀U : y₀ ∈ U := fun w _ ↦ by
    simp only [z, Pi.smul_apply, smul_eq_mul, Set.mem_Ioi]
    linarith [hy₀ w]
  let bound : ↥(𝔟 : Ideal (𝓞 K)) → ℝ := fun a ↦
    ‖archGaussian ((1 / 2 : ℝ) • z) (mixedEmbedding K ((a : 𝓞 K) : K))‖
  have hbound_sum : Summable bound := by
    have hq : ∀ w, 0 < ((1 / 2 : ℝ) • z) w := fun w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by norm_num) (hz w)
    exact ((summable_archGaussian (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) _ hq).norm)
      |>.comp_injective (idealEquivIdealLattice 𝔟).injective
  have hcont_on : ContinuousOn (twistedTheta ψ 𝔟) U := by
    refine continuousOn_tsum (fun a ↦ ?_) hbound_sum (fun a y hy ↦ ?_)
    · exact continuousOn_const.mul ((continuous_twistedArchGaussian_left
        ψ.conductor.infinitePart (mixedEmbedding K ((a : 𝓞 K) : K))).continuousOn)
    · have hy_pos : ∀ w, 0 < y w := fun w ↦ lt_trans (hz w) (hy w trivial)
      rw [norm_mul]
      calc ‖finiteCharExt ψ (a : 𝓞 K)‖ *
            ‖twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K ((a : 𝓞 K) : K))‖
          ≤ 1 * ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K ((a : 𝓞 K) : K))‖ :=
            mul_le_mul (norm_finiteCharExt_le_one ψ _)
              (norm_twistedArchGaussian_le_archGaussian_half _ hy_pos _) (norm_nonneg _) zero_le_one
        _ = ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K ((a : 𝓞 K) : K))‖ := one_mul _
        _ ≤ bound a := by
            dsimp only [bound]
            simp only [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.mpr
            have hsum : ∑ w, ((1 / 2 : ℝ) • z) w *
                  normAtPlace w (mixedEmbedding K ((a : 𝓞 K) : K)) ^ 2 ≤
                ∑ w, ((1 / 2 : ℝ) • y) w *
                  normAtPlace w (mixedEmbedding K ((a : 𝓞 K) : K)) ^ 2 := by
              refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              simp only [Pi.smul_apply, smul_eq_mul]
              linarith [show z w < y w from hy w trivial]
            nlinarith [Real.pi_pos]
  exact hcont_on.continuousAt (hU_open.mem_nhds hy₀U)

/-- **Poisson transformation of `twistedTheta`**: for any complementary triple `(𝔟, 𝔠, δ)` and
positive parameter `y`,
`twistedTheta ψ 𝔟 y = idealLatticeCovolume (𝔟 * 𝔣₀)⁻¹ * (-I)^|S| * (√(archNorm y))⁻¹ *
  primitiveGaussSum ψ hT * twistedTheta ψ⁻¹ 𝔠 ((mult ^ 2) * (placeSq δ)⁻¹ * y⁻¹)`. -/
theorem twistedTheta_inv (ψ : PrimitiveRayClassCharacter K)
    {𝔟 𝔠 : integralIdealsPrimeTo ψ.conductor} {δ : 𝓞 K}
    (hT : IsComplementaryTriple ψ.conductor 𝔟 𝔠 δ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    twistedTheta ψ 𝔟 y =
      ((Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * ψ.conductor.finitePart) : ℝ) *
          (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| : ℂ)⁻¹ *
        (-I) ^ ψ.conductor.infinitePart.card *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        primitiveGaussSum ψ hT *
        twistedTheta ψ⁻¹ 𝔠
          ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹) := by
  classical
  set 𝔣₀ := ψ.conductor.finitePart
  set S := ψ.conductor.infinitePart
  have h𝔟cop : (𝔟 : Ideal (𝓞 K)) ⊔ 𝔣₀ = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).2
  have : Finite (𝓞 K ⧸ 𝔣₀) := Ideal.finiteQuotientOfFreeOfNeBot 𝔣₀ ψ.conductor.finitePart_ne_bot
  cases nonempty_fintype (𝓞 K ⧸ 𝔣₀)
  cases nonempty_fintype (𝓞 K ⧸ 𝔣₀)ˣ
  -- Step 1: Split `twistedTheta ψ 𝔟 y` over cosets `q : 𝓞 K ⧸ 𝔣₀` of `𝔟 * 𝔣₀`.
  have h𝔟𝔣₀_ne : (((𝔟 : Ideal (𝓞 K)) * 𝔣₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact mul_ne_zero
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1
      ψ.conductor.finitePart_ne_bot
  let 𝔍 : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ h𝔟𝔣₀_ne
  let e𝔍 : ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀) ≃ idealLattice K 𝔍 :=
    { toFun := fun ℓ ↦ ⟨mixedEmbedding K ((ℓ : 𝓞 K) : K),
        (mem_idealLattice K (I := 𝔍)).mpr ⟨((ℓ : 𝓞 K) : K),
          FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ℓ.2, rfl⟩⟩
      invFun := fun ℓ ↦
        let h := (mem_idealLattice K (I := 𝔍)).mp ℓ.2
        let h' := (FractionalIdeal.mem_coeIdeal _).mp h.choose_spec.1
        ⟨h'.choose, h'.choose_spec.1⟩
      left_inv := fun ℓ ↦ by
        ext
        have h := ((mem_idealLattice K (I := 𝔍)).mp
          ((mem_idealLattice K (I := 𝔍)).mpr ⟨((ℓ : 𝓞 K) : K),
            FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ ℓ.2, rfl⟩)).choose_spec
        have h' := ((FractionalIdeal.mem_coeIdeal _).mp h.1).choose_spec
        exact h'.2.trans ((mixedEmbedding K).injective h.2)
      right_inv := fun ℓ ↦ by
        ext : 1
        have h := ((mem_idealLattice K (I := 𝔍)).mp ℓ.2).choose_spec
        have h' := ((FractionalIdeal.mem_coeIdeal _).mp h.1).choose_spec
        exact congrArg (mixedEmbedding K) h'.2 |>.trans h.2 }
  have hsplit : twistedTheta ψ 𝔟 y =
      ∑ u : (𝓞 K ⧸ 𝔣₀)ˣ, (finiteChar ψ u : ℂ) *
        ∑' ℓ : idealLattice K 𝔍,
          twistedArchGaussian S y
            (mixedEmbedding K ((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) +
              (ℓ : mixedSpace K)) := by
    rw [twistedTheta_def, ← (coprimeCosetEquiv h𝔟cop).tsum_eq]
    have hprod_sum : Summable fun p : (𝓞 K ⧸ 𝔣₀) × ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀) ↦
        finiteCharExt ψ ((coprimeCosetEquiv h𝔟cop p : 𝓞 K)) *
          twistedArchGaussian S y (mixedEmbedding K ((coprimeCosetEquiv h𝔟cop p : 𝓞 K) : K)) :=
      (summable_twistedTheta ψ 𝔟 hy).comp_injective (coprimeCosetEquiv h𝔟cop).injective
    rw [hprod_sum.tsum_prod' (fun b ↦ hprod_sum.comp_injective (Prod.mk_right_injective b)),
      tsum_fintype]
    have hq_term (q : 𝓞 K ⧸ 𝔣₀) :
        (∑' ℓ : ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀),
          finiteCharExt ψ ((coprimeLift h𝔟cop q : 𝓞 K) + (ℓ : 𝓞 K)) *
            twistedArchGaussian S y
              (mixedEmbedding K (((coprimeLift h𝔟cop q : 𝓞 K) + (ℓ : 𝓞 K) : 𝓞 K) : K))) =
        if hq : IsUnit q then
          (finiteChar ψ hq.unit : ℂ) *
            ∑' ℓ : idealLattice K 𝔍,
              twistedArchGaussian S y
                (mixedEmbedding K ((coprimeLift h𝔟cop q : 𝓞 K) : K) + (ℓ : mixedSpace K))
        else 0 := by
      have hmk (ℓ : ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀)) :
          Ideal.Quotient.mk 𝔣₀ ((coprimeLift h𝔟cop q : 𝓞 K) + (ℓ : 𝓞 K)) = q := by
        rw [map_add, quotientMk_coprimeLift,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right ℓ.2), add_zero]
      split_ifs with hq
      · have h1 (ℓ : ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀)) :
            finiteCharExt ψ ((coprimeLift h𝔟cop q : 𝓞 K) + (ℓ : 𝓞 K)) =
              (finiteChar ψ hq.unit : ℂ) :=
          finiteCharExt_of_isUnit ψ ((hmk ℓ).trans hq.unit_spec.symm)
        simp_rw [h1, tsum_mul_left]
        congr 1
        rw [← e𝔍.tsum_eq]
        refine tsum_congr fun ℓ ↦ ?_
        simp [e𝔍, map_add]
      · have h0 (ℓ : ↥((𝔟 : Ideal (𝓞 K)) * 𝔣₀)) :
            finiteCharExt ψ ((coprimeLift h𝔟cop q : 𝓞 K) + (ℓ : 𝓞 K)) = 0 :=
          finiteCharExt_of_not_isUnit ψ (by rwa [hmk ℓ])
        simp [h0]
    simp_rw [coprimeCosetEquiv_apply, hq_term]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : 𝓞 K ⧸ 𝔣₀ ↦ IsUnit q)]
    have hnot : (∑ q ∈ Finset.univ.filter (fun q : 𝓞 K ⧸ 𝔣₀ ↦ ¬IsUnit q),
        if hq : IsUnit q then
          (finiteChar ψ hq.unit : ℂ) *
            ∑' ℓ : idealLattice K 𝔍,
              twistedArchGaussian S y
                (mixedEmbedding K ((coprimeLift h𝔟cop q : 𝓞 K) : K) + (ℓ : mixedSpace K))
        else 0) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ dite_eq_right (Finset.mem_filter.mp hq).2
    rw [hnot, add_zero]
    refine Finset.sum_bij (fun q hq ↦ (Finset.mem_filter.mp hq).2.unit)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      have h := congrArg Units.val heq
      simpa [IsUnit.unit_spec] using h
    · intro u _
      exact ⟨(u : 𝓞 K ⧸ 𝔣₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
        Units.ext (IsUnit.unit_spec u.isUnit)⟩
    · intro q hq
      have hqu : IsUnit q := (Finset.mem_filter.mp hq).2
      rw [dite_eq_left hqu]
      simp only [IsUnit.unit_spec]
  -- Step 2: Apply `tsum_twistedArchGaussian_idealLattice_add` to each inner `tsum` and swap sums!
  rw [hsplit]
  have hpoisson (u : (𝓞 K ⧸ 𝔣₀)ˣ) :=
    tsum_twistedArchGaussian_idealLattice_add S 𝔍 y hy
      (mixedEmbedding K ((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K))
  simp_rw [hpoisson]
  -- Identify `idealLatticeCovolume 𝔍`.
  have hcov : idealLatticeCovolume 𝔍 =
      (Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * 𝔣₀) : ℝ) *
        (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| := by
    rw [idealLatticeCovolume_def]
    congr 2
    change (FractionalIdeal.absNorm (((𝔟 : Ideal (𝓞 K)) * 𝔣₀ : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm]
    norm_cast
  -- Step 3: Biject `mixedDual K (idealLattice K 𝔍)` with `c : ↥(𝔠 : Ideal (𝓞 K))` via
  -- `c ↦ traceToEuclidean K (mixedEmbedding K (c / δ))`.
  have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hT.1
  have hdual_eq : FractionalIdeal.dual ℤ ℚ (𝔍 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((δ : K)⁻¹) *
        ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.dual_eq_mul_inv]
    have hdiff := coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
    have hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
        ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [hdiff, inv_inv]
    have hspanF : FractionalIdeal.spanSingleton (𝓞 K)⁰ (δ : K) =
        (𝔍 : FractionalIdeal (𝓞 K)⁰ K) *
          ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, hT.2.2]
      simp only [𝔍, Units.val_mk0, FractionalIdeal.coeIdeal_mul]
      rfl
    have hJD0 : (𝔍 : FractionalIdeal (𝓞 K)⁰ K) *
        ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      mul_ne_zero 𝔍.ne_zero (by
        rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact differentIdeal_ne_bot)
    rw [hdual1, ← FractionalIdeal.spanSingleton_inv, hspanF, mul_inv, mul_inv, mul_assoc]
    calc _ = ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
          (𝔍 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * 1 := (mul_one _).symm
      _ = _ := by
        rw [← mul_inv_cancel₀ (show ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 by
          rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
          exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp
            (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).1)]
        ring
  let 𝔍_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (𝔍 : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ 𝔍.ne_zero)
  have hmixed_dual : mixedDual K (idealLattice K 𝔍) =
      (idealLattice K 𝔍_dual).map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) :=
    mixedDual_idealLattice rfl
  let e_dual : ↥(𝔠 : Ideal (𝓞 K)) ≃ mixedDual K (idealLattice K 𝔍) :=
    { toFun := fun c ↦
        ⟨traceToEuclidean K (mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K))), by
          rw [hmixed_dual]
          refine Submodule.mem_map.mpr ⟨mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K)), ?_, rfl⟩
          rw [mem_idealLattice]
          refine ⟨((c : 𝓞 K) : K) / (δ : K), ?_, rfl⟩
          change _ ∈ FractionalIdeal.dual ℤ ℚ (𝔍 : FractionalIdeal (𝓞 K)⁰ K)
          rw [hdual_eq, div_eq_inv_mul]
          exact FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((δ : K)⁻¹))
            (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ c.2)⟩
      invFun := fun m ↦
        let h1 : ∃ x ∈ idealLattice K 𝔍_dual, traceToEuclidean K x = (m : mixedSpace K) := by
          let v : mixedSpace K := m.1
          have hm : v ∈ mixedDual K (idealLattice K 𝔍) := m.2
          rw [hmixed_dual] at hm
          exact Submodule.mem_map.mp hm
        let h2 : ∃ z ∈ (𝔍_dual : Set K), mixedEmbedding K z = h1.choose :=
          (mem_idealLattice K (I := 𝔍_dual)).mp h1.choose_spec.1
        have hδz : (δ : K) * h2.choose ∈
            ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          have hz : h2.choose ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ ((δ : K)⁻¹) *
              ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← hdual_eq]
            exact h2.choose_spec.1
          have hmul := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (δ : K)) hz
          rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hδK, map_one, one_mul] at hmul
        let h3 := (FractionalIdeal.mem_coeIdeal _).mp hδz
        ⟨h3.choose, h3.choose_spec.1⟩
      left_inv := fun c ↦ by
        ext
        have h1_ex : ∃ x ∈ idealLattice K 𝔍_dual,
            traceToEuclidean K x =
              traceToEuclidean K (mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K))) :=
          ⟨mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K)),
            (mem_idealLattice K (I := 𝔍_dual)).mpr ⟨_, by
              change _ ∈ FractionalIdeal.dual ℤ ℚ (𝔍 : FractionalIdeal (𝓞 K)⁰ K)
              rw [hdual_eq, div_eq_inv_mul]
              exact FractionalIdeal.mul_mem_mul
                (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((δ : K)⁻¹))
                (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ c.2), rfl⟩, rfl⟩
        have hx := (traceToEuclidean K).injective h1_ex.choose_spec.2
        have h2_spec := ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose_spec
        have hz : ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose =
            ((c : 𝓞 K) : K) / (δ : K) :=
          (mixedEmbedding K).injective (h2_spec.2.trans hx)
        have h3_spec := ((FractionalIdeal.mem_coeIdeal _).mp (show (δ : K) *
            ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose ∈
            ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) by
              rw [hz, mul_div_cancel₀ _ hδK]
              exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ c.2)).choose_spec
        have hK : ((((FractionalIdeal.mem_coeIdeal _).mp (show (δ : K) *
            ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose ∈
            ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) by
              rw [hz, mul_div_cancel₀ _ hδK]
              exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ c.2)).choose : 𝓞 K) : K) =
            ((c : 𝓞 K) : K) := h3_spec.2.trans (by rw [hz, mul_div_cancel₀ _ hδK])
        exact hK
      right_inv := fun m ↦ by
        ext : 1
        have h1_ex : ∃ x ∈ idealLattice K 𝔍_dual, traceToEuclidean K x = (m : mixedSpace K) := by
          let v : mixedSpace K := m.1
          have hm : v ∈ mixedDual K (idealLattice K 𝔍) := m.2
          rw [hmixed_dual] at hm
          exact Submodule.mem_map.mp hm
        have h2_spec := ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose_spec
        have hδz : (δ : K) * ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose ∈
            ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          have hz : ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose ∈
              FractionalIdeal.spanSingleton (𝓞 K)⁰ ((δ : K)⁻¹) *
                ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← hdual_eq]
            exact h2_spec.1
          have hmul := FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (δ : K)) hz
          rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hδK, map_one, one_mul] at hmul
        have h3_spec := ((FractionalIdeal.mem_coeIdeal _).mp hδz).choose_spec
        have hdiv : ((((FractionalIdeal.mem_coeIdeal _).mp hδz).choose : 𝓞 K) : K) / (δ : K) =
            ((mem_idealLattice K (I := 𝔍_dual)).mp h1_ex.choose_spec.1).choose := by
          change (algebraMap (𝓞 K) K ((FractionalIdeal.mem_coeIdeal _).mp hδz).choose) / (δ : K) = _
          rw [h3_spec.2, mul_div_cancel_left₀ _ hδK]
        change traceToEuclidean K (mixedEmbedding K _) = (m : mixedSpace K)
        rw [hdiv, h2_spec.2, h1_ex.choose_spec.2] }
  -- Step 4: Pull out common factor, reindex by `e_dual`, swap finite sum with `tsum`, and simplify!
  set C₀ : ℂ := (idealLatticeCovolume 𝔍 : ℂ)⁻¹ * (-I) ^ S.card * (((√(archNorm y))⁻¹ : ℝ) : ℂ)
  have hpull : (∑ u : (𝓞 K ⧸ 𝔣₀)ˣ,
        (finiteChar ψ u : ℂ) *
          (C₀ * ∑' m : mixedDual K (idealLattice K 𝔍),
            twistedArchGaussian S y⁻¹ (m : mixedSpace K) *
              cexp (2 * Real.pi * I *
                mixedInner K (mixedEmbedding K ((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K))
                  (m : mixedSpace K)))) =
      C₀ * ∑ u : (𝓞 K ⧸ 𝔣₀)ˣ,
        ∑' c : (𝔠 : Ideal (𝓞 K)),
          twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹)
              (mixedEmbedding K ((c : 𝓞 K) : K)) *
            ((finiteChar ψ u : ℂ) *
              cexp (2 * Real.pi * I *
                (Algebra.trace ℚ K
                  (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
                    ((c : 𝓞 K) : K) / (δ : K)) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_left_comm (finiteChar ψ u : ℂ) C₀]
    congr 1
    rw [← e_dual.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun c ↦ ?_
    have hinner : mixedInner K (mixedEmbedding K ((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K))
        ((e_dual c : mixedSpace K)) =
        (Algebra.trace ℚ K
          (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
            ((c : 𝓞 K) : K) / (δ : K)) : ℝ) := by
      change mixedInner K _ (traceToEuclidean K (mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K)))) = _
      rw [mixedInner_mixedEmbedding_traceToEuclidean, mul_div_assoc]
    have hgauss : twistedArchGaussian S y⁻¹ (e_dual c : mixedSpace K) =
        twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹)
          (mixedEmbedding K ((c : 𝓞 K) : K)) := by
      change twistedArchGaussian S y⁻¹
          (traceToEuclidean K (mixedEmbedding K (((c : 𝓞 K) : K) / (δ : K)))) = _
      rw [twistedArchGaussian_traceToEuclidean, div_eq_inv_mul, map_mul,
        twistedArchGaussian_mul_mixedEmbedding]
      have hsign : archSign S ((δ : K)⁻¹) = 1 := by
        rw [archSign_inv S hδK, archSign_of_isTotallyPositive S hT.2.1]
      rw [hsign, Complex.ofReal_one, one_mul]
      congr 1
      ext w
      simp only [Pi.mul_apply, Pi.inv_apply, placeSq_apply, map_inv₀, inv_pow]
      ring
    rw [hinner, hgauss]
    ring
  rw [hpull]
  -- Swap the finite sum over `u` with `tsum` over `c : 𝔠`.
  have hy' : ∀ w : InfinitePlace K,
      0 < ((fun v : InfinitePlace K ↦ (mult v : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹) w :=
    fun w ↦ by
      simp only [Pi.mul_apply, Pi.inv_apply]
      have hm : (0 : ℝ) < (mult w : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by
        rcases isReal_or_isComplex w with hw | hw
        · simp [mult_isReal ⟨w, hw⟩]
        · simp [mult_isComplex ⟨w, hw⟩])) 2
      exact mul_pos (mul_pos hm (inv_pos.mpr (placeSq_pos hδK w))) (inv_pos.mpr (hy w))
  have hsum_u (u : (𝓞 K ⧸ 𝔣₀)ˣ) : Summable fun c : (𝔠 : Ideal (𝓞 K)) ↦
      twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹)
          (mixedEmbedding K ((c : 𝓞 K) : K)) *
        ((finiteChar ψ u : ℂ) *
          cexp (2 * Real.pi * I *
            (Algebra.trace ℚ K
              (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
                ((c : 𝓞 K) : K) / (δ : K)) : ℝ))) := by
    have hhalf : ∀ w,
        0 < ((1 / 2 : ℝ) • ((fun v : InfinitePlace K ↦ (mult v : ℝ) ^ 2) *
          (placeSq (δ : K))⁻¹ * y⁻¹)) w :=
      fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linarith [hy' w]
    have hdom := ((summable_archGaussian (idealLattice K (fractionalIdealOfPrimeTo 𝔠)) _
      hhalf).norm).comp_injective (idealEquivIdealLattice 𝔠).injective
    refine Summable.of_norm_bounded hdom fun c ↦ ?_
    rw [norm_mul, norm_mul, norm_finiteChar_eq_one, one_mul,
      show 2 * Real.pi * I * _ =
        ((2 * Real.pi * (Algebra.trace ℚ K _ : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_twistedArchGaussian_le_archGaussian_half S hy' _
  rw [← Summable.tsum_finsetSum (fun u _ ↦ hsum_u u)]
  have hinner_eq (c : (𝔠 : Ideal (𝓞 K))) :
      (∑ u : (𝓞 K ⧸ 𝔣₀)ˣ,
        twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹)
            (mixedEmbedding K ((c : 𝓞 K) : K)) *
          ((finiteChar ψ u : ℂ) *
            cexp (2 * Real.pi * I *
              (Algebra.trace ℚ K
                (((coprimeLift h𝔟cop (u : 𝓞 K ⧸ 𝔣₀) : 𝓞 K) : K) *
                  ((c : 𝓞 K) : K) / (δ : K)) : ℝ)))) =
      primitiveGaussSum ψ hT *
        (finiteCharExt ψ⁻¹ (c : 𝓞 K) *
          twistedArchGaussian S ((fun w ↦ (mult w : ℝ) ^ 2) * (placeSq (δ : K))⁻¹ * y⁻¹)
            (mixedEmbedding K ((c : 𝓞 K) : K))) := by
    have hgs := rayClassGaussSum_eq_mul_primitiveGaussSum ψ hT c.2
    rw [rayClassGaussSum_def, tsum_fintype] at hgs
    rw [← Finset.mul_sum, hgs]
    ring
  simp_rw [hinner_eq]
  rw [tsum_mul_left, twistedTheta_def]
  have hS : S = ψ⁻¹.conductor.infinitePart := rfl
  simp only [C₀, hcov]
  rw [hS]
  push_cast
  ring

end TauCeti.LFunctions
