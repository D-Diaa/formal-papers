module

public import PaperLib.NumberTheory.Iwasawa.InverseLimitChern.TameFrobeniusWeight
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Unconditional $\ell$-Adic Inflation Injectivity and $S$-Unit Kummer Cup Products

Following J. Tate (*Invent. Math.* **36** (1976), 257–274, Theorem 3.1) and C. Soulé
(*Invent. Math.* **55** (1979), 251–295, §III.1), this module combines continuous $2$-cocycle
transgression along topological group quotients with `TameFrobeniusWeight` to prove unconditional
$\ell$-adic inflation injectivity on degree-two continuous Tate-twist Galois cohomology:

1. **Topological quotient transgression**: for any topological group quotient $\pi : G \to Q$
   compatible with $\chi_G = \chi_Q \circ \pi$, triviality of continuous $G$-equivariant
   homomorphisms $\ker(\pi) \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ of weight $i$ implies
   injectivity of inflation $H^2(Q, \mathbb{Z}_\ell(i)) \to H^2(G, \mathbb{Z}_\ell(i))$.
2. **Global profinite kernel vanishing**: for every prime $\ell$, number field $F$, place set
   $S \supseteq S_\ell$, maximal $S$-ramified extension $M / F$, and weight $i \neq 1$, every
   continuous $G_F$-equivariant homomorphism $\mathrm{Gal}(\overline{F}/M) \to
   \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ vanishes by open-normal Krull separation.
3. **Unconditional $\ell$-adic inflation and place-enlargement injectivity**: proves injectivity of
   $H^2(G_{F, S}, \mathbb{Z}_\ell(i)) \hookrightarrow H^2(G_F, \mathbb{Z}_\ell(i))$ and
   $H^2(G_{F, S_1}, \mathbb{Z}_\ell(i)) \hookrightarrow H^2(G_{F, S_2}, \mathbb{Z}_\ell(i))$ for
   all $S_\ell \subseteq S_1 \subseteq S_2$ and $i \neq 1$, together with $S$-unit $\ell$-adic
   Kummer cup products into $H^2(G_{F, S}, \mathbb{Z}_\ell(2))$ and rational specializations at
   $\ell = 3, 5$.

## Main declarations

* `Iwasawa.InverseLimitChern.padicTateTwistQuotientInflation`,
  `Iwasawa.InverseLimitChern.injective_padicTateTwistQuotientInflation`,
  `Iwasawa.InverseLimitChern.isQuotientMap_restrictNormalHom`,
  `Iwasawa.InverseLimitChern.isQuotientMap_unramifiedOutsideMk`.
* `Iwasawa.InverseLimitChern.fixingSubgroup_twistedHom_eq_one_of_ne_one`,
  `Iwasawa.InverseLimitChern.fixingSubgroup_twistedHom_eq_one_two`.
* `Iwasawa.InverseLimitChern.padicTateTwistInflationOfEqSSup`,
  `Iwasawa.InverseLimitChern.injective_padicTateTwistInflation_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.injective_padicTateTwistInflation_two_of_eq_sSup`,
  `Iwasawa.InverseLimitChern.sRamifiedPadicInflation`,
  `Iwasawa.InverseLimitChern.injective_sRamifiedPadicInflation_of_ne_one`,
  `Iwasawa.InverseLimitChern.injective_sRamifiedPadicInflation_two`,
  `Iwasawa.InverseLimitChern.sRamifiedMaximalField_mono`,
  `Iwasawa.InverseLimitChern.sRamifiedPlaceSubfield`,
  `Iwasawa.InverseLimitChern.sRamifiedPlaceRestriction`,
  `Iwasawa.InverseLimitChern.sRamifiedPlaceRestriction_mk`,
  `Iwasawa.InverseLimitChern.sRamifiedPlaceInflation`,
  `Iwasawa.InverseLimitChern.sRamifiedPadicInflation_comp_placeInflation`,
  `Iwasawa.InverseLimitChern.injective_sRamifiedPlaceInflation_of_ne_one`,
  `Iwasawa.InverseLimitChern.injective_sRamifiedPlaceInflation_two`.
* `Iwasawa.InverseLimitChern.sUnitCoherentPrimRoot`,
  `Iwasawa.InverseLimitChern.sUnitCoherentRoot`,
  `Iwasawa.InverseLimitChern.fieldKummerModLevel`,
  `Iwasawa.InverseLimitChern.fieldKummerPadicVal`,
  `Iwasawa.InverseLimitChern.sUnitKummerDescendFn`,
  `Iwasawa.InverseLimitChern.fieldPadicKummerCocycle`,
  `Iwasawa.InverseLimitChern.fieldPadicKummerClass`,
  `Iwasawa.InverseLimitChern.sUnitPadicKummerCocycle`,
  `Iwasawa.InverseLimitChern.sUnitPadicKummerClass`,
  `Iwasawa.InverseLimitChern.padicTateTwistMulPairing`,
  `Iwasawa.InverseLimitChern.fieldPadicKummerCup`,
  `Iwasawa.InverseLimitChern.sUnitPadicKummerCup`,
  `Iwasawa.InverseLimitChern.sRamifiedPadicInflation_sUnitPadicKummerCup`,
  `Iwasawa.InverseLimitChern.rat_three_padicInflation_kummerCup`,
  `Iwasawa.InverseLimitChern.rat_five_placeInflation_nonresonance`.
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField TauCeti TauCeti.ContCohomology ValuativeRel
open scoped NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.InverseLimitChern

/-! ### 1. Degree-Two Transgression Along Topological Group Quotients -/

section QuotientTransgression

private def padicTwistCoeffPullback {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] {Q : Type*} [Group Q] [TopologicalSpace Q]
    (χ_G : G →ₜ* ℤ_[ℓ]ˣ) (χ_Q : Q →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    Iwasawa.PadicTateTwist χ_Q i →+ Iwasawa.PadicTateTwist χ_G i where
  toFun x := ⟨x.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem continuous_padicTwistCoeffPullback {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] {Q : Type*} [Group Q] [TopologicalSpace Q]
    (χ_G : G →ₜ* ℤ_[ℓ]ˣ) (χ_Q : Q →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    Continuous (padicTwistCoeffPullback χ_G χ_Q i) :=
  (Iwasawa.PadicTateTwist.isInducing_val χ_G i).continuous_iff.mpr
    (Iwasawa.PadicTateTwist.isInducing_val χ_Q i).continuous

private theorem padicTwistCoeffPullback_smul {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] {Q : Type*} [Group Q] [TopologicalSpace Q]
    (π : G →ₜ* Q) (χ_G : G →ₜ* ℤ_[ℓ]ˣ) (χ_Q : Q →ₜ* ℤ_[ℓ]ˣ)
    (hχ : ∀ g : G, χ_G g = χ_Q (π g)) (i : ℤ) (g : G) (x : Iwasawa.PadicTateTwist χ_Q i) :
    padicTwistCoeffPullback χ_G χ_Q i (π g • x) = g • padicTwistCoeffPullback χ_G χ_Q i x := by
  apply Iwasawa.PadicTateTwist.ext
  change ((χ_Q (π g) ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val = ((χ_G g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val
  rw [hχ g]

/-- Degree-two continuous Galois cohomology inflation homomorphism
$H^2(Q, \mathbb{Z}_\ell(i)) \to_+ H^2(G, \mathbb{Z}_\ell(i))$ along a continuous homomorphism
$\pi : G \toₜ* Q$ intertwining $\chi_G$ and $\chi_Q$
(`\label{thm:ilc-pii-quotient-inflation}`). -/
def padicTateTwistQuotientInflation {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {Q : Type*} [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
    (π : G →ₜ* Q) (χ_G : G →ₜ* ℤ_[ℓ]ˣ) (χ_Q : Q →ₜ* ℤ_[ℓ]ˣ)
    (hχ : ∀ g : G, χ_G g = χ_Q (π g)) (i : ℤ) :
    H2 Q (Iwasawa.PadicTateTwist χ_Q i) →+ H2 G (Iwasawa.PadicTateTwist χ_G i) :=
  explicitMap2 Q (Iwasawa.PadicTateTwist χ_Q i) G (Iwasawa.PadicTateTwist χ_G i) π
    (padicTwistCoeffPullback χ_G χ_Q i)
    (by exact continuous_padicTwistCoeffPullback χ_G χ_Q i)
    (by exact padicTwistCoeffPullback_smul π χ_G χ_Q hχ i)

/-- **Topological $2$-Cocycle Transgression Injectivity Theorem**: if $\pi : G \toₜ* Q$ is a
topological quotient map intertwining $\chi_G = \chi_Q \circ \pi$ and every continuous
$G$-equivariant homomorphism $\ker(\pi) \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ of weight $i$
is trivial, then `padicTateTwistQuotientInflation π χ_G χ_Q hχ i` is injective
(`\label{thm:ilc-pii-quotient-inflation}`). -/
theorem injective_padicTateTwistQuotientInflation {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (π : G →ₜ* Q) (hquot : Topology.IsQuotientMap π)
    (χ_G : G →ₜ* ℤ_[ℓ]ˣ) (χ_Q : Q →ₜ* ℤ_[ℓ]ˣ) (hχ : ∀ g : G, χ_G g = χ_Q (π g)) (i : ℤ)
    (hker : ∀ (c : π.toMonoidHom.ker →* Multiplicative ℤ_[ℓ]), Continuous c →
      (∀ (g : G) (k : π.toMonoidHom.ker),
        Multiplicative.toAdd
            (c ⟨g * k.1 * g⁻¹, (π.toMonoidHom.normal_ker).conj_mem k.1 k.2 g⟩) =
          ((χ_G g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * Multiplicative.toAdd (c k)) →
      ∀ k : π.toMonoidHom.ker, c k = 1) :
    Function.Injective (padicTateTwistQuotientInflation π χ_G χ_Q hχ i) := by
  let M_Q := Iwasawa.PadicTateTwist χ_Q i
  let M_G := Iwasawa.PadicTateTwist χ_G i
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    let kConst : Q → M_Q := fun _ ↦ z.1 (1, 1)
    have hd1_mem : d1 Q M_Q kConst ∈ B2 Q M_Q :=
      mem_B2_iff.mpr ⟨kConst, continuous_const, rfl⟩
    let d1Coc : Z2 Q M_Q := ⟨d1 Q M_Q kConst, B2_le_Z2 Q M_Q hd1_mem⟩
    let z₀ : Z2 Q M_Q := z - d1Coc
    have hd1_cls_zero : (d1Coc : H2 Q M_Q) = 0 := H2pi_eq_zero_iff.mpr hd1_mem
    have hz₀_cls : (z₀ : H2 Q M_Q) = (z : H2 Q M_Q) := by
      rw [QuotientAddGroup.mk_sub, hd1_cls_zero, sub_zero]
    have hz₀_fst : ∀ q : Q, z₀.1 (1, q) = 0 := fun q ↦ by
      change z.1 (1, q) - d1 Q M_Q kConst (1, q) = 0
      rw [map_one_fst_of_mem_Z2 z.2 q, d1_apply]
      dsimp only [kConst]
      rw [one_smul, sub_add_cancel, sub_self]
    have hz₀_snd : ∀ q : Q, z₀.1 (q, 1) = 0 := fun q ↦ by
      change z.1 (q, 1) - d1 Q M_Q kConst (q, 1) = 0
      rw [map_one_snd_of_mem_Z2 z.2 q, d1_apply]
      dsimp only [kConst]
      rw [sub_add_cancel, sub_self]
    have hz₀_inf : padicTateTwistQuotientInflation π χ_G χ_Q hχ i (z₀ : H2 Q M_Q) = 0 := by
      rw [hz₀_cls]
      exact hx
    unfold padicTateTwistQuotientInflation at hz₀_inf
    rw [explicitMap2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hz₀_inf
    obtain ⟨b, hb_cont, hb_eq⟩ := hz₀_inf
    have hb_cochain : ∀ g h : G, (g • b h - b (g * h) + b g).val = (z₀.1 (π g, π h)).val := by
      intro g h
      have hgh := hb_eq g h
      rw [cocyclesMap2_apply] at hgh
      exact congrArg Iwasawa.PadicTateTwist.val hgh
    have hker_smul : ∀ (k : π.toMonoidHom.ker) (m : M_G), k.1 • m = m := fun k m ↦ by
      apply Iwasawa.PadicTateTwist.ext
      have hk_pi : π k.1 = 1 := k.2
      rw [Iwasawa.PadicTateTwist.val_smul, hχ k.1, hk_pi, map_one, one_zpow, Units.val_one, one_mul]
    have hb_one : b 1 = 0 := by
      have h11 := hb_cochain 1 1
      rw [one_smul, mul_one, sub_self, zero_add, map_one, hz₀_fst 1] at h11
      exact Iwasawa.PadicTateTwist.ext h11
    have hb_right_ker : ∀ (g : G) (k : π.toMonoidHom.ker),
        b (g * k.1) = g • b k.1 + b g := fun g k ↦ by
      have hgk := hb_cochain g k.1
      have hk_pi : π k.1 = 1 := k.2
      rw [hk_pi, hz₀_snd (π g)] at hgk
      have hgk_ext : g • b k.1 - b (g * k.1) + b g = 0 := Iwasawa.PadicTateTwist.ext hgk
      calc b (g * k.1)
          = b (g * k.1) + (g • b k.1 - b (g * k.1) + b g) := by rw [hgk_ext, add_zero]
        _ = g • b k.1 + b g := by abel
    have hb_left_ker : ∀ (k : π.toMonoidHom.ker) (g : G),
        b (k.1 * g) = b g + b k.1 := fun k g ↦ by
      have hkg := hb_cochain k.1 g
      have hk_pi : π k.1 = 1 := k.2
      rw [hker_smul k (b g), hk_pi, hz₀_fst (π g)] at hkg
      have hkg_ext : b g - b (k.1 * g) + b k.1 = 0 := Iwasawa.PadicTateTwist.ext hkg
      calc b (k.1 * g)
          = b (k.1 * g) + (b g - b (k.1 * g) + b k.1) := by rw [hkg_ext, add_zero]
        _ = b g + b k.1 := by abel
    let cHom : π.toMonoidHom.ker →* Multiplicative ℤ_[ℓ] :=
      { toFun := fun k ↦ Multiplicative.ofAdd (b k.1).val
        map_one' := by
          change Multiplicative.ofAdd (b 1).val = 1
          rw [hb_one, Iwasawa.PadicTateTwist.val_zero, ofAdd_zero]
        map_mul' := fun k₁ k₂ ↦ by
          change Multiplicative.ofAdd (b (k₁.1 * k₂.1)).val = _
          rw [hb_left_ker k₁ k₂.1, Iwasawa.PadicTateTwist.val_add, add_comm, ofAdd_add] }
    have hcHom_cont : Continuous cHom :=
      continuous_ofAdd.comp
        (((Iwasawa.PadicTateTwist.isInducing_val χ_G i).continuous_iff.mp hb_cont).comp
          continuous_subtype_val)
    have hcHom_equiv : ∀ (g : G) (k : π.toMonoidHom.ker),
        Multiplicative.toAdd
            (cHom ⟨g * k.1 * g⁻¹, (π.toMonoidHom.normal_ker).conj_mem k.1 k.2 g⟩) =
          ((χ_G g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * Multiplicative.toAdd (cHom k) := by
      intro g k
      let k' : π.toMonoidHom.ker :=
        ⟨g * k.1 * g⁻¹, (π.toMonoidHom.normal_ker).conj_mem k.1 k.2 g⟩
      have hmul_eq : k'.1 * g = g * k.1 := by
        change g * k.1 * g⁻¹ * g = g * k.1
        rw [inv_mul_cancel_right]
      have h1 := hb_left_ker k' g
      rw [hmul_eq, hb_right_ker g k] at h1
      have hbk : b k'.1 = g • b k.1 := by
        apply add_left_cancel (a := b g)
        rw [← h1, add_comm]
      exact congrArg Iwasawa.PadicTateTwist.val hbk
    have hc_triv : ∀ k : π.toMonoidHom.ker, b k.1 = 0 := fun k ↦ by
      have hk1 := hker cHom hcHom_cont hcHom_equiv k
      have hval0 : (b k.1).val = 0 := Multiplicative.ofAdd.injective hk1
      exact Iwasawa.PadicTateTwist.ext hval0
    have hb_coset : ∀ (g : G) (k : π.toMonoidHom.ker), b (g * k.1) = b g := fun g k ↦ by
      rw [hb_right_ker g k, hc_triv k, smul_zero, zero_add]
    have hsurj : Function.Surjective π := hquot.surjective
    let bQ : Q → M_Q := fun q ↦ ⟨(b (Classical.choose (hsurj q))).val⟩
    have hbQ_pi : ∀ g : G, (bQ (π g)).val = (b g).val := fun g ↦ by
      let g₀ := Classical.choose (hsurj (π g))
      have hg₀ : π g₀ = π g := Classical.choose_spec (hsurj (π g))
      have hmem : g₀⁻¹ * g ∈ π.toMonoidHom.ker := by
        change π (g₀⁻¹ * g) = 1
        rw [map_mul, map_inv, hg₀, inv_mul_cancel]
      have hbg := hb_coset g₀ ⟨g₀⁻¹ * g, hmem⟩
      rw [mul_inv_cancel_left] at hbg
      exact congrArg Iwasawa.PadicTateTwist.val hbg.symm
    have hbQ_cont : Continuous bQ := by
      rw [hquot.continuous_iff]
      have hcomp_val : (fun g : G ↦ (bQ (π g)).val) = fun g : G ↦ (b g).val := funext hbQ_pi
      refine (Iwasawa.PadicTateTwist.isInducing_val χ_Q i).continuous_iff.mpr ?_
      change Continuous (fun g : G ↦ (bQ (π g)).val)
      rw [hcomp_val]
      exact (Iwasawa.PadicTateTwist.isInducing_val χ_G i).continuous_iff.mp hb_cont
    have hz₀_B2 : (z₀ : Q × Q → M_Q) ∈ B2 Q M_Q := by
      rw [mem_B2_iff']
      refine ⟨bQ, hbQ_cont, fun q₁ q₂ ↦ ?_⟩
      obtain ⟨g₁, rfl⟩ := hsurj q₁
      obtain ⟨g₂, rfl⟩ := hsurj q₂
      apply Iwasawa.PadicTateTwist.ext
      change ((χ_Q (π g₁) ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (bQ (π g₂)).val -
          (bQ (π g₁ * π g₂)).val + (bQ (π g₁)).val = (z₀.1 (π g₁, π g₂)).val
      rw [← map_mul π g₁ g₂, hbQ_pi, hbQ_pi, hbQ_pi, ← hχ g₁]
      exact hb_cochain g₁ g₂
    rw [← hz₀_cls]
    exact H2pi_eq_zero_iff.mpr hz₀_B2

/-- For any normal extension $E / F$ and any $F$-normal intermediate field $M \subseteq E$,
`AlgEquiv.restrictNormalHom M : Gal(E/F) → Gal(↥M/F)` is a topological quotient map
(`\label{thm:ilc-pii-quotient-inflation}`). -/
theorem isQuotientMap_restrictNormalHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Normal F E] (M : IntermediateField F E) [Normal F M] :
    Topology.IsQuotientMap (AlgEquiv.restrictNormalHom M : Gal(E/F) → Gal(↥M/F)) := by
  have hfun : (AlgEquiv.restrictNormalHom M : Gal(E/F) → Gal(↥M/F)) =
      (quotientFixingSubgroupEquiv F E M) ∘ QuotientGroup.mk :=
    funext fun σ ↦ (quotientFixingSubgroupEquiv_mk σ).symm
  rw [hfun]
  exact (quotientFixingSubgroupEquiv F E M).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk M.fixingSubgroup)

/-- `Iwasawa.unramifiedOutsideMk F S` is a topological quotient map
(`\label{thm:ilc-pii-quotient-inflation}`). -/
theorem isQuotientMap_unramifiedOutsideMk (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Topology.IsQuotientMap (Iwasawa.unramifiedOutsideMk F S) := by
  have hfun : (Iwasawa.unramifiedOutsideMk F S :
      Field.absoluteGaloisGroup F → Iwasawa.unramifiedOutsideGaloisGroup F S) =
      AlgEquiv.restrictNormalHom (Iwasawa.unramifiedOutsideMaximalField F S) :=
    funext fun σ ↦ Iwasawa.unramifiedOutsideMk_apply F S σ
  rw [hfun]
  exact isQuotientMap_restrictNormalHom (Iwasawa.unramifiedOutsideMaximalField F S)

end QuotientTransgression

/-! ### 2. Global Profinite Kernel Vanishing Outside $S$ -/

section GlobalKernelVanishing

universe u

private theorem mem_sup_normal_left {G : Type*} [Group G] (V N : Subgroup G) [hV : V.Normal]
    {g : G} (hg : g ∈ V ⊔ N) :
    ∃ v ∈ V, ∃ e ∈ N, v * e = g := by
  let P : Subgroup G :=
    ⟨⟨⟨{x : G | ∃ v ∈ V, ∃ e ∈ N, v * e = x}, by
        rintro _ _ ⟨v₁, hv₁, e₁, he₁, rfl⟩ ⟨v₂, hv₂, e₂, he₂, rfl⟩
        refine ⟨v₁ * (e₁ * v₂ * e₁⁻¹), V.mul_mem hv₁ (hV.conj_mem v₂ hv₂ e₁),
          e₁ * e₂, N.mul_mem he₁ he₂, ?_⟩
        group⟩,
      ⟨1, V.one_mem, 1, N.one_mem, one_mul 1⟩⟩, by
      rintro _ ⟨v, hv, e, he, rfl⟩
      refine ⟨e⁻¹ * v⁻¹ * e, hV.conj_mem' v⁻¹ (V.inv_mem hv) e, e⁻¹, N.inv_mem he, ?_⟩
      group⟩
  have hle : V ⊔ N ≤ P := sup_le
    (fun v hv ↦ ⟨v, hv, 1, N.one_mem, mul_one v⟩)
    (fun e he ↦ ⟨1, V.one_mem, e, he, one_mul e⟩)
  exact hle hg

/-- **Global Profinite Kernel Vanishing Theorem**: for every prime $\ell$, number field $F$, set of
places $S \supseteq S_\ell$, intermediate field $M = \sup (\mathrm{sRamifiedFieldSet}\ F\ S)$,
and weight $i \neq 1$, every continuous homomorphism
$c : M.\mathrm{fixingSubgroup} \to \mathrm{Multiplicative}\,\mathbb{Z}_\ell$ satisfying
$c(g \tau g^{-1}) = \chi_{\mathrm{cyc}, \ell}(g)^i \cdot c(\tau)$ additively is trivial
(`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem fixingSubgroup_twistedHom_eq_one_of_ne_one {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    {i : ℤ} (hi : i ≠ 1)
    (c : M.fixingSubgroup →* Multiplicative ℤ_[ℓ]) (hc : Continuous c)
    (hequiv : ∀ (g : Gal(AlgebraicClosure F/F)) (τ : M.fixingSubgroup),
      Multiplicative.toAdd
          (c ⟨g * τ.1 * g⁻¹,
            (by
              have instNormM : Normal F M := hM ▸ instNormalSSupSRamifiedFieldSet F S
              exact (inferInstance : M.fixingSubgroup.Normal).conj_mem τ.1 τ.2 g)⟩) =
        ((localCyclotomicCharacter ℓ F g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * Multiplicative.toAdd (c τ))
    (τ₀ : M.fixingSubgroup) :
    c τ₀ = 1 := by
  have instNormM : Normal F M := hM ▸ instNormalSSupSRamifiedFieldSet F S
  have hH_norm : M.fixingSubgroup.Normal := inferInstance
  have hinert_triv : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
      (τ : inertiaSubgroup (v.adicCompletion F)),
      c ⟨Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ.1,
        map_inertia_mem_fixingSubgroup_of_eq_sSup hM hv τ.2⟩ = 1 := by
    intro v hv τ
    let Kv := v.adicCompletion F
    let emb := Field.absoluteGaloisGroup.map (algebraMap F Kv)
    let embI : inertiaSubgroup Kv →* M.fixingSubgroup :=
      { toFun := fun σ ↦ ⟨emb σ.1, map_inertia_mem_fixingSubgroup_of_eq_sSup hM hv σ.2⟩
        map_one' := Subtype.ext emb.map_one
        map_mul' := fun σ₁ σ₂ ↦ Subtype.ext (emb.map_mul σ₁.1 σ₂.1) }
    have hembI_cont : Continuous embI :=
      Continuous.subtype_mk (emb.continuous.comp continuous_subtype_val) _
    let cv : inertiaSubgroup Kv →* Multiplicative ℤ_[ℓ] := c.comp embI
    have hcv_cont : Continuous cv := hc.comp hembI_cont
    have hcop : ℓ.Coprime (ringChar 𝓀[Kv]) := coprime_ringChar_adicCompletion_of_notMem hSℓ hv
    have hcv_equiv : ∀ (g : Field.absoluteGaloisGroup Kv) (σ : inertiaSubgroup Kv),
        Multiplicative.toAdd
            (cv ⟨g * σ.1 * g⁻¹, (inertiaSubgroup_normal Kv).conj_mem σ.1 σ.2 g⟩) =
          ((localCyclotomicCharacter ℓ Kv g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
            Multiplicative.toAdd (cv σ) := by
      intro g σ
      let eg : Gal(AlgebraicClosure F/F) := emb g
      have hsub : embI ⟨g * σ.1 * g⁻¹, (inertiaSubgroup_normal Kv).conj_mem σ.1 σ.2 g⟩ =
          ⟨eg * (embI σ).1 * eg⁻¹, hH_norm.conj_mem (embI σ).1 (embI σ).2 eg⟩ := by
        apply Subtype.ext
        change (emb (g * σ.1 * g⁻¹) : Gal(AlgebraicClosure F/F)) = eg * (embI σ).1 * eg⁻¹
        rw [map_mul, map_mul, map_inv]
        rfl
      change Multiplicative.toAdd
          (c (embI ⟨g * σ.1 * g⁻¹, (inertiaSubgroup_normal Kv).conj_mem σ.1 σ.2 g⟩)) = _
      rw [hsub, hequiv eg (embI σ)]
      have hchar : localCyclotomicCharacter ℓ F (emb g) = localCyclotomicCharacter ℓ Kv g :=
        localCyclotomicCharacter_map ℓ (algebraMap F Kv) g
      change ((localCyclotomicCharacter ℓ F (emb g) ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
          Multiplicative.toAdd (cv σ) = _
      rw [hchar]
    exact inertia_twistedHom_eq_one_of_ne_one hcop hi cv hcv_cont hcv_equiv τ
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_)
  let toMod : Multiplicative ℤ_[ℓ] →* Multiplicative (ZMod (ℓ ^ n)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).toZModPow n)
      map_one' := by
        change Multiplicative.ofAdd ((0 : ℤ_[ℓ]).toZModPow n) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd ((Multiplicative.toAdd x + Multiplicative.toAdd y).toZModPow n)
          = _
        rw [map_add, ofAdd_add] }
  have htoMod_cont : Continuous toMod :=
    continuous_ofAdd.comp ((PadicInt.continuous_toZModPow n).comp continuous_toAdd)
  let cn : M.fixingSubgroup →* Multiplicative (ZMod (ℓ ^ n)) := toMod.comp c
  have hcn_cont : Continuous cn := htoMod_cont.comp hc
  let VH : Subgroup M.fixingSubgroup := cn.ker
  have hVH_open : IsOpen (VH : Set M.fixingSubgroup) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod (ℓ ^ n))))).preimage hcn_cont
  obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := isOpen_induced_iff.mp hVH_open
  have h1_U₀ : (1 : Gal(AlgebraicClosure F/F)) ∈ U₀ := by
    have h1_VH : (1 : M.fixingSubgroup) ∈ (VH : Set M.fixingSubgroup) := VH.one_mem
    rw [← hU₀_pre] at h1_VH
    exact h1_VH
  obtain ⟨E₀, hE₀_sub⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois (k := F) (K := AlgebraicClosure F)
      U₀).mp (hU₀_open.mem_nhds h1_U₀)
  let V : Subgroup Gal(AlgebraicClosure F/F) := VH.map M.fixingSubgroup.subtype
  have hV_le_H : V ≤ M.fixingSubgroup := Subgroup.map_subtype_le VH
  have hmem_V_iff : ∀ h : M.fixingSubgroup, (h : Gal(AlgebraicClosure F/F)) ∈ V ↔ h ∈ VH := by
    intro h
    constructor
    · rintro ⟨h', hh', heq⟩
      exact (Subtype.ext heq : h' = h) ▸ hh'
    · intro hh
      exact ⟨h, hh, rfl⟩
  have hV_norm : V.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    rcases hx with ⟨τ, hτ_VH, rfl⟩
    let τ' : M.fixingSubgroup := ⟨g * τ.1 * g⁻¹, hH_norm.conj_mem τ.1 τ.2 g⟩
    have hτ_mod : (Multiplicative.toAdd (c τ)).toZModPow n = 0 :=
      Multiplicative.ofAdd.injective (show cn τ = 1 from hτ_VH)
    have hτ'_VH : τ' ∈ VH := by
      change Multiplicative.ofAdd ((Multiplicative.toAdd (c τ')).toZModPow n) = 1
      rw [hequiv g τ, map_mul, hτ_mod, mul_zero, ofAdd_zero]
    exact ⟨τ', hτ'_VH, rfl⟩
  let W₀ : Subgroup Gal(AlgebraicClosure F/F) := V ⊔ E₀.1.fixingSubgroup
  have instFinE₀ : FiniteDimensional F E₀.1 := inferInstance
  have instGalE₀ : IsGalois F E₀.1 := E₀.isGalois
  have hW₀_open : IsOpen (W₀ : Set Gal(AlgebraicClosure F/F)) :=
    Subgroup.isOpen_mono (le_sup_right : E₀.1.fixingSubgroup ≤ W₀) E₀.1.fixingSubgroup_isOpen
  have hW₀_closed : IsClosed (W₀ : Set Gal(AlgebraicClosure F/F)) :=
    W₀.isClosed_of_isOpen hW₀_open
  have hW₀_norm : W₀.Normal := Subgroup.sup_normal V E₀.1.fixingSubgroup
  let K₀ : IntermediateField F (AlgebraicClosure F) := IntermediateField.fixedField W₀
  have hK₀_fix : K₀.fixingSubgroup = W₀ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨W₀, hW₀_closed⟩
  have hK₀_fg : FiniteDimensional F K₀ ∧ IsGalois F K₀ :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois K₀).mp
      ⟨hK₀_fix ▸ hW₀_open, hK₀_fix ▸ hW₀_norm⟩
  have instFinK₀ : FiniteDimensional F K₀ := hK₀_fg.1
  have instGalK₀ : IsGalois F K₀ := hK₀_fg.2
  have hK₀_le_M : K₀ ≤ M := by
    refine le_of_forall_inertia_le_of_eq_sSup hM K₀ fun v hv τ hτ ↦ ?_
    rw [hK₀_fix]
    let σH : M.fixingSubgroup :=
      ⟨Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) τ,
        map_inertia_mem_fixingSubgroup_of_eq_sSup hM hv hτ⟩
    have hc_one : c σH = 1 := hinert_triv v hv ⟨τ, hτ⟩
    have hσ_VH : σH ∈ VH := by
      change toMod (c σH) = 1
      rw [hc_one, map_one]
    exact (le_sup_left : V ≤ W₀) ⟨σH, hσ_VH, rfl⟩
  have hH_le_W₀ : M.fixingSubgroup ≤ W₀ := by
    rw [← hK₀_fix]
    exact IntermediateField.fixingSubgroup_antitone hK₀_le_M
  obtain ⟨vElem, hvElem, eElem, heElem, hprod_eq⟩ :=
    mem_sup_normal_left V E₀.1.fixingSubgroup (hH_le_W₀ τ₀.2)
  have he_mem_H : eElem ∈ M.fixingSubgroup := by
    have he_eq : eElem = vElem⁻¹ * τ₀.1 := by
      rw [← hprod_eq, inv_mul_cancel_left]
    rw [he_eq]
    exact M.fixingSubgroup.mul_mem (M.fixingSubgroup.inv_mem (hV_le_H hvElem)) τ₀.2
  have he_VH : (⟨eElem, he_mem_H⟩ : M.fixingSubgroup) ∈ VH := by
    change (⟨eElem, he_mem_H⟩ : M.fixingSubgroup) ∈ (VH : Set M.fixingSubgroup)
    rw [← hU₀_pre]
    exact hE₀_sub heElem
  have hτ₀_V : τ₀.1 ∈ V := hprod_eq ▸ V.mul_mem hvElem ⟨⟨eElem, he_mem_H⟩, he_VH, rfl⟩
  have hτ₀_VH : τ₀ ∈ VH := (hmem_V_iff τ₀).mp hτ₀_V
  have hmod_zero : (Multiplicative.toAdd (c τ₀)).toZModPow n = 0 :=
    Multiplicative.ofAdd.injective (show cn τ₀ = 1 from hτ₀_VH)
  simpa only [toAdd_one, map_zero] using hmod_zero

/-- Weight-$2$ specialization of `fixingSubgroup_twistedHom_eq_one_of_ne_one`
(`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem fixingSubgroup_twistedHom_eq_one_two {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M = sSup (sRamifiedFieldSet F S))
    (c : M.fixingSubgroup →* Multiplicative ℤ_[ℓ]) (hc : Continuous c)
    (hequiv : ∀ (g : Gal(AlgebraicClosure F/F)) (τ : M.fixingSubgroup),
      Multiplicative.toAdd
          (c ⟨g * τ.1 * g⁻¹,
            (by
              have instNormM : Normal F M := hM ▸ instNormalSSupSRamifiedFieldSet F S
              exact (inferInstance : M.fixingSubgroup.Normal).conj_mem τ.1 τ.2 g)⟩) =
        ((localCyclotomicCharacter ℓ F g ^ (2 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
          Multiplicative.toAdd (c τ))
    (τ₀ : M.fixingSubgroup) :
    c τ₀ = 1 :=
  fixingSubgroup_twistedHom_eq_one_of_ne_one hSℓ hM (by omega) c hc hequiv τ₀

end GlobalKernelVanishing

/-! ### 3. Unconditional $\ell$-Adic Inflation & Place-Enlargement Injectivity -/

section GlobalPadicInflation

universe u

private theorem injective_restrictNormal_padicInflation_of_eq_sSup {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (M : IntermediateField F (AlgebraicClosure F)) [Normal F M]
    (hM : M = sSup (sRamifiedFieldSet F S))
    (π : Field.absoluteGaloisGroup F →ₜ* Gal(↥M/F))
    (hπ : ∀ σ : Field.absoluteGaloisGroup F,
      π σ = AlgEquiv.restrictNormalHom M (σ : Gal(AlgebraicClosure F/F)))
    (χ_Q : Gal(↥M/F) →ₜ* ℤ_[ℓ]ˣ)
    (hχ : ∀ σ : Field.absoluteGaloisGroup F,
      continuousLocalCyclotomicCharacter ℓ F σ = χ_Q (π σ))
    {i : ℤ} (hi : i ≠ 1) :
    Function.Injective
      (padicTateTwistQuotientInflation π (continuousLocalCyclotomicCharacter ℓ F) χ_Q hχ i) := by
  have hquot : Topology.IsQuotientMap π := by
    have hfun : (π : Field.absoluteGaloisGroup F → Gal(↥M/F)) = AlgEquiv.restrictNormalHom M :=
      funext hπ
    rw [hfun]
    exact isQuotientMap_restrictNormalHom M
  refine injective_padicTateTwistQuotientInflation π hquot
    (continuousLocalCyclotomicCharacter ℓ F) χ_Q hχ i fun c hc hequiv k ↦ ?_
  have hker_iff : ∀ σ : Field.absoluteGaloisGroup F,
      σ ∈ π.toMonoidHom.ker ↔ (σ : Gal(AlgebraicClosure F/F)) ∈ M.fixingSubgroup := by
    intro σ
    let σG : Gal(AlgebraicClosure F/F) := σ
    have h1 : π σ = AlgEquiv.restrictNormalHom M σG := hπ σ
    change π σ = 1 ↔ σG ∈ M.fixingSubgroup
    rw [h1, ← MonoidHom.mem_ker, M.restrictNormalHom_ker]
  let inc : M.fixingSubgroup →* π.toMonoidHom.ker :=
    { toFun := fun τ ↦ ⟨τ.1, (hker_iff τ.1).mpr τ.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hinc_cont : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  let cFix : M.fixingSubgroup →* Multiplicative ℤ_[ℓ] := c.comp inc
  have hcFix_cont : Continuous cFix := hc.comp hinc_cont
  have hcFix_equiv : ∀ (g : Gal(AlgebraicClosure F/F)) (τ : M.fixingSubgroup),
      Multiplicative.toAdd
          (cFix ⟨g * τ.1 * g⁻¹, (inferInstance : M.fixingSubgroup.Normal).conj_mem τ.1 τ.2 g⟩) =
        ((localCyclotomicCharacter ℓ F g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
          Multiplicative.toAdd (cFix τ) := by
    intro g τ
    let gF : Field.absoluteGaloisGroup F := g
    have hconj := hequiv gF (inc τ)
    rw [continuousLocalCyclotomicCharacter_apply] at hconj
    exact hconj
  exact fixingSubgroup_twistedHom_eq_one_of_ne_one hSℓ hM hi cFix hcFix_cont hcFix_equiv
    ⟨k.1, (hker_iff k.1).mp k.2⟩

/-- Inflation homomorphism `H^2(G_{F, S}, ℤ_ℓ(i)) →+ H^2(G_F, ℤ_ℓ(i))` on `SouleEtaleChern`'s
`unramifiedOutsideGaloisGroup F S` quotient (`\label{thm:ilc-pii-padic-inflation-injective}`). -/
@[expose]
def padicTateTwistInflationOfEqSSup (ℓ : ℕ) [Fact ℓ.Prime] (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) (i : ℤ) :
    H2 (Iwasawa.unramifiedOutsideGaloisGroup F S)
        (Iwasawa.PadicTateTwist (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i) →+
      H2 (Field.absoluteGaloisGroup F)
        (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) i) :=
  padicTateTwistQuotientInflation (Iwasawa.unramifiedOutsideMk F S)
    (continuousLocalCyclotomicCharacter ℓ F)
    (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
    (fun σ ↦ (continuousLocalCyclotomicCharacter_apply ℓ F σ).trans
      (Iwasawa.unramifiedOutsideCyclotomicChar_mk ℓ F S hSℓ σ).symm)
    i

/-- **Tate–Soulé $\ell$-Adic Inflation Injectivity on `unramifiedOutsideGaloisGroup`**: whenever
`unramifiedOutsideMaximalField F S = sSup (sRamifiedFieldSet F S)` (definitionally `rfl` inside
`SouleEtaleChern`) and $i \neq 1$, `padicTateTwistInflationOfEqSSup ℓ F S hSℓ i` is injective
(`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem injective_padicTateTwistInflation_of_eq_sSup (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (hM : Iwasawa.unramifiedOutsideMaximalField F S = sSup (sRamifiedFieldSet F S))
    {i : ℤ} (hi : i ≠ 1) :
    Function.Injective (padicTateTwistInflationOfEqSSup ℓ F S hSℓ i) :=
  injective_restrictNormal_padicInflation_of_eq_sSup hSℓ (Iwasawa.unramifiedOutsideMaximalField F S)
    hM (Iwasawa.unramifiedOutsideMk F S) (Iwasawa.unramifiedOutsideMk_apply F S)
    (Iwasawa.unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
    (fun σ ↦ (continuousLocalCyclotomicCharacter_apply ℓ F σ).trans
      (Iwasawa.unramifiedOutsideCyclotomicChar_mk ℓ F S hSℓ σ).symm) hi

/-- Weight-$2$ specialization of `injective_padicTateTwistInflation_of_eq_sSup`
(`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem injective_padicTateTwistInflation_two_of_eq_sSup (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (hM : Iwasawa.unramifiedOutsideMaximalField F S = sSup (sRamifiedFieldSet F S)) :
    Function.Injective (padicTateTwistInflationOfEqSSup ℓ F S hSℓ 2) :=
  injective_padicTateTwistInflation_of_eq_sSup ℓ F S hSℓ hM (by omega)

/-- Unconditional $\ell$-adic inflation homomorphism on the exposed `sRamifiedGaloisGroup F S`
quotient (`\label{thm:ilc-pii-padic-inflation-injective}`). -/
@[expose]
def sRamifiedPadicInflation (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) (i : ℤ) :
    H2 (sRamifiedGaloisGroup F S)
        (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) i) →+
      H2 (Field.absoluteGaloisGroup F)
        (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) i) :=
  padicTateTwistQuotientInflation (sRamifiedMk F S)
    (continuousLocalCyclotomicCharacter ℓ F)
    (sRamifiedCyclotomicChar ℓ F S hSℓ)
    (fun σ ↦ (continuousLocalCyclotomicCharacter_apply ℓ F σ).trans
      (sRamifiedCyclotomicChar_mk ℓ F S hSℓ σ).symm)
    i

/-- **Unconditional $\ell$-Adic Inflation Injectivity Theorem**
(Tate 1976, Theorem 3.1, and Soulé 1979, §III.1): for every prime $\ell$, every number field $F$,
every set of finite places $S \supseteq S_\ell$, and every weight $i \neq 1$, the continuous
inflation homomorphism $H^2(G_{F, S}, \mathbb{Z}_\ell(i)) \to H^2(G_F, \mathbb{Z}_\ell(i))$ is
injective (`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem injective_sRamifiedPadicInflation_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) {i : ℤ} (hi : i ≠ 1) :
    Function.Injective (sRamifiedPadicInflation ℓ F S hSℓ i) :=
  injective_restrictNormal_padicInflation_of_eq_sSup hSℓ (sRamifiedMaximalField F S) rfl
    (sRamifiedMk F S) (sRamifiedMk_apply F S) (sRamifiedCyclotomicChar ℓ F S hSℓ)
    (fun σ ↦ (continuousLocalCyclotomicCharacter_apply ℓ F σ).trans
      (sRamifiedCyclotomicChar_mk ℓ F S hSℓ σ).symm) hi

/-- Unconditional weight-$2$ $\ell$-adic inflation injectivity
$H^2(G_{F, S}, \mathbb{Z}_\ell(2)) \hookrightarrow H^2(G_F, \mathbb{Z}_\ell(2))$
(`\label{thm:ilc-pii-padic-inflation-injective}`). -/
theorem injective_sRamifiedPadicInflation_two (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) :
    Function.Injective (sRamifiedPadicInflation ℓ F S hSℓ 2) :=
  injective_sRamifiedPadicInflation_of_ne_one ℓ F S hSℓ (by omega)

/-- Monotonicity `sRamifiedMaximalField F S₁ ≤ sRamifiedMaximalField F S₂` for $S_1 \subseteq S_2$
(`\label{cor:ilc-pii-place-enlargement}`). -/
theorem sRamifiedMaximalField_mono {F : Type u} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    sRamifiedMaximalField F S₁ ≤ sRamifiedMaximalField F S₂ :=
  sSup_le_sSup fun _ hE ↦ ⟨hE.1, hE.2.1, fun v hv ↦ hE.2.2 v (fun hv₁ ↦ hv (hS hv₁))⟩

/-- `sRamifiedMaximalField F S₁` viewed as a normal intermediate field inside
`sRamifiedMaximalField F S₂` when $S_1 \subseteq S_2$
(`\label{cor:ilc-pii-place-enlargement}`). -/
abbrev sRamifiedPlaceSubfield (F : Type u) [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    IntermediateField F (sRamifiedMaximalField F S₂) :=
  (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).fieldRange

private def sRamifiedPlaceResMonoidHom (F : Type u) [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    sRamifiedGaloisGroup F S₂ →* sRamifiedGaloisGroup F S₁ :=
  have instNormSub : Normal F (sRamifiedPlaceSubfield F hS) :=
    Normal.of_algEquiv (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).equivFieldRange
  let eInc := (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).equivFieldRange
  let conjEquiv : Gal(↥(sRamifiedPlaceSubfield F hS)/F) ≃* sRamifiedGaloisGroup F S₁ :=
    { toFun := fun g ↦ eInc.trans (g.trans eInc.symm)
      invFun := fun h ↦ eInc.symm.trans (h.trans eInc)
      left_inv := fun g ↦ AlgEquiv.ext fun x ↦ by
        change eInc (eInc.symm (g (eInc (eInc.symm x)))) = g x
        rw [eInc.apply_symm_apply, eInc.apply_symm_apply]
      right_inv := fun h ↦ AlgEquiv.ext fun x ↦ by
        change eInc.symm (eInc (h (eInc.symm (eInc x)))) = h x
        rw [eInc.symm_apply_apply, eInc.symm_apply_apply]
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ by
        change eInc.symm ((g₁ * g₂) (eInc x)) =
          eInc.symm (g₁ (eInc (eInc.symm (g₂ (eInc x)))))
        rw [eInc.apply_symm_apply, AlgEquiv.mul_apply] }
  conjEquiv.toMonoidHom.comp (AlgEquiv.restrictNormalHom (sRamifiedPlaceSubfield F hS))

private theorem sRamifiedPlaceResMonoidHom_mk (F : Type u) [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (σ : Field.absoluteGaloisGroup F) :
    sRamifiedPlaceResMonoidHom F hS (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ := by
  have instNormSub : Normal F (sRamifiedPlaceSubfield F hS) :=
    Normal.of_algEquiv (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).equivFieldRange
  let eInc := (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).equivFieldRange
  let σG : Gal(AlgebraicClosure F/F) := σ
  refine AlgEquiv.ext fun x ↦ (sRamifiedMaximalField F S₁).val.injective ?_
  have h1 : ((sRamifiedPlaceResMonoidHom F hS (sRamifiedMk F S₂ σ) x :
      sRamifiedMaximalField F S₁) : AlgebraicClosure F) = σG x.1 := by
    let y : sRamifiedPlaceSubfield F hS :=
      (AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S₂) σG).restrictNormal
        (sRamifiedPlaceSubfield F hS) (eInc x)
    have hy_coe : ((eInc.symm y : sRamifiedMaximalField F S₁) : AlgebraicClosure F) =
        ((y : sRamifiedMaximalField F S₂) : AlgebraicClosure F) := by
      change ((eInc (eInc.symm y) : sRamifiedMaximalField F S₂) : AlgebraicClosure F) =
        ((y : sRamifiedMaximalField F S₂) : AlgebraicClosure F)
      rw [eInc.apply_symm_apply]
    have ha := (AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S₂) σG).restrictNormal_commutes
      (sRamifiedPlaceSubfield F hS) (eInc x)
    have hb : (((AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S₂) σG) (eInc x).1 :
        sRamifiedMaximalField F S₂) : AlgebraicClosure F) = σG x.1 :=
      σG.restrictNormal_commutes (sRamifiedMaximalField F S₂) (eInc x).1
    rw [sRamifiedMk_apply]
    exact hy_coe.trans ((congrArg Subtype.val ha).trans hb)
  have h2 : ((sRamifiedMk F S₁ σ x : sRamifiedMaximalField F S₁) : AlgebraicClosure F) =
      σG x.1 := by
    rw [sRamifiedMk_apply]
    exact σG.restrictNormal_commutes (sRamifiedMaximalField F S₁) x
  exact h1.trans h2.symm

/-- Continuous Galois restriction `sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁` for
$S_1 \subseteq S_2$ (`\label{cor:ilc-pii-place-enlargement}`). -/
@[expose]
def sRamifiedPlaceRestriction (F : Type u) [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁ :=
  let eInc := (IntermediateField.inclusion (sRamifiedMaximalField_mono hS)).equivFieldRange
  have instNormSub : Normal F (sRamifiedPlaceSubfield F hS) := Normal.of_algEquiv eInc
  let conjEquiv : Gal(↥(sRamifiedPlaceSubfield F hS)/F) ≃* sRamifiedGaloisGroup F S₁ :=
    { toFun := fun g ↦ eInc.trans (g.trans eInc.symm)
      invFun := fun h ↦ eInc.symm.trans (h.trans eInc)
      left_inv := fun g ↦ by
        refine AlgEquiv.ext fun x ↦ ?_
        change eInc (eInc.symm (g (eInc (eInc.symm x)))) = g x
        rw [eInc.apply_symm_apply, eInc.apply_symm_apply]
      right_inv := fun h ↦ by
        refine AlgEquiv.ext fun x ↦ ?_
        change eInc.symm (eInc (h (eInc.symm (eInc x)))) = h x
        rw [eInc.symm_apply_apply, eInc.symm_apply_apply]
      map_mul' := fun g₁ g₂ ↦ by
        refine AlgEquiv.ext fun x ↦ ?_
        change eInc.symm ((g₁ * g₂) (eInc x)) =
          eInc.symm (g₁ (eInc (eInc.symm (g₂ (eInc x)))))
        rw [eInc.apply_symm_apply, AlgEquiv.mul_apply] }
  let resHom : sRamifiedGaloisGroup F S₂ →* sRamifiedGaloisGroup F S₁ :=
    conjEquiv.toMonoidHom.comp (AlgEquiv.restrictNormalHom (sRamifiedPlaceSubfield F hS))
  ⟨resHom, by
    have hquot₂ : Topology.IsQuotientMap (sRamifiedMk F S₂) := by
      have hfun : (sRamifiedMk F S₂ : Field.absoluteGaloisGroup F → sRamifiedGaloisGroup F S₂) =
          AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S₂) :=
        funext fun σ ↦ sRamifiedMk_apply F S₂ σ
      rw [hfun]
      exact isQuotientMap_restrictNormalHom (sRamifiedMaximalField F S₂)
    change Continuous resHom
    rw [hquot₂.continuous_iff]
    have hcomp : resHom ∘ sRamifiedMk F S₂ = sRamifiedMk F S₁ :=
      funext (sRamifiedPlaceResMonoidHom_mk F hS)
    rw [hcomp]
    exact (sRamifiedMk F S₁).continuous⟩

/-- Compatibility `sRamifiedPlaceRestriction F hS (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ`
(`\label{cor:ilc-pii-place-enlargement}`). -/
theorem sRamifiedPlaceRestriction_mk (F : Type u) [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (σ : Field.absoluteGaloisGroup F) :
    sRamifiedPlaceRestriction F hS (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ :=
  sRamifiedPlaceResMonoidHom_mk F hS σ

/-- Place-enlargement inflation homomorphism
$H^2(G_{F, S_1}, \mathbb{Z}_\ell(i)) \to_+ H^2(G_{F, S_2}, \mathbb{Z}_\ell(i))$ for
$S_\ell \subseteq S_1 \subseteq S_2$ (`\label{cor:ilc-pii-place-enlargement}`). -/
@[expose]
def sRamifiedPlaceInflation (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hSℓ₁ : Iwasawa.primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (i : ℤ) :
    H2 (sRamifiedGaloisGroup F S₁)
        (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁) i) →+
      H2 (sRamifiedGaloisGroup F S₂)
        (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S₂ (hSℓ₁.trans hS)) i) :=
  padicTateTwistQuotientInflation (sRamifiedPlaceRestriction F hS)
    (sRamifiedCyclotomicChar ℓ F S₂ (hSℓ₁.trans hS))
    (sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁)
    (fun g₂ ↦ by
      obtain ⟨σ, rfl⟩ :=
        (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) :
          Function.Surjective (sRamifiedMk F S₂)) g₂
      let σF : Field.absoluteGaloisGroup F := σ
      change sRamifiedCyclotomicChar ℓ F S₂ (hSℓ₁.trans hS) (sRamifiedMk F S₂ σF) =
        sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁
          (sRamifiedPlaceRestriction F hS (sRamifiedMk F S₂ σF))
      rw [sRamifiedPlaceRestriction_mk, sRamifiedCyclotomicChar_mk, sRamifiedCyclotomicChar_mk])
    i

/-- Functorial factorization `sRamifiedPadicInflation S₂ ∘ sRamifiedPlaceInflation =
sRamifiedPadicInflation S₁` (`\label{cor:ilc-pii-place-enlargement}`). -/
theorem sRamifiedPadicInflation_comp_placeInflation (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hSℓ₁ : Iwasawa.primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (i : ℤ) :
    (sRamifiedPadicInflation ℓ F S₂ (hSℓ₁.trans hS) i).comp
        (sRamifiedPlaceInflation ℓ F hSℓ₁ hS i) =
      sRamifiedPadicInflation ℓ F S₁ hSℓ₁ i :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by
    unfold sRamifiedPadicInflation sRamifiedPlaceInflation padicTateTwistQuotientInflation
    rw [AddMonoidHom.comp_apply, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
    rw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply,
      sRamifiedPlaceRestriction_mk, sRamifiedPlaceRestriction_mk]
    rfl

/-- **Place-Enlargement $\ell$-Adic Inflation Injectivity**: for
$S_\ell \subseteq S_1 \subseteq S_2$ and $i \neq 1$, `sRamifiedPlaceInflation ℓ F hSℓ₁ hS i` is
injective (`\label{cor:ilc-pii-place-enlargement}`). -/
theorem injective_sRamifiedPlaceInflation_of_ne_one (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hSℓ₁ : Iwasawa.primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {i : ℤ} (hi : i ≠ 1) :
    Function.Injective (sRamifiedPlaceInflation ℓ F hSℓ₁ hS i) := by
  refine Function.Injective.of_comp (f := sRamifiedPadicInflation ℓ F S₂ (hSℓ₁.trans hS) i) ?_
  change Function.Injective
    ((sRamifiedPadicInflation ℓ F S₂ (hSℓ₁.trans hS) i).comp
      (sRamifiedPlaceInflation ℓ F hSℓ₁ hS i))
  rw [sRamifiedPadicInflation_comp_placeInflation]
  exact injective_sRamifiedPadicInflation_of_ne_one ℓ F S₁ hSℓ₁ hi

/-- Weight-$2$ specialization of `injective_sRamifiedPlaceInflation_of_ne_one`
(`\label{cor:ilc-pii-place-enlargement}`). -/
theorem injective_sRamifiedPlaceInflation_two (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hSℓ₁ : Iwasawa.primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) :
    Function.Injective (sRamifiedPlaceInflation ℓ F hSℓ₁ hS 2) :=
  injective_sRamifiedPlaceInflation_of_ne_one ℓ F hSℓ₁ hS (by omega)

end GlobalPadicInflation

/-! ### 4. $S$-Unit $\ell$-Adic Kummer Cup Products and Concrete Rational Producers -/

section SUnitKummerCupAndExamples

universe u

section SUnitTower

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Coherent tower of primitive $\ell^n$-th roots of unity in $\overline{F}$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitCoherentPrimRoot (F : Type u) [Field F] [NumberField F] :
    (n : ℕ) → {ζ : AlgebraicClosure F // IsPrimitiveRoot ζ (ℓ ^ n)}
  | 0 => ⟨1, IsPrimitiveRoot.one⟩
  | 1 =>
    have instNeZero1 : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    ⟨Classical.choose (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ 1)),
      Classical.choose_spec
        (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ 1))⟩
  | n + 2 =>
    let prev := sUnitCoherentPrimRoot F (n + 1)
    let ξ := Classical.choose (IsAlgClosed.exists_pow_nat_eq prev.1 hℓ.out.pos)
    have hξ_pow : ξ ^ ℓ = prev.1 :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq prev.1 hℓ.out.pos)
    ⟨ξ, by
      have hpow_one : ξ ^ ℓ ^ (n + 2) = 1 := by
        rw [pow_succ' ℓ (n + 1), pow_mul, hξ_pow, prev.2.pow_eq_one]
      obtain ⟨k, _, hord⟩ := (Nat.dvd_prime_pow hℓ.out).mp (orderOf_dvd_of_pow_eq_one hpow_one)
      have hk_eq : k = n + 2 := by
        by_contra hk_ne
        have h1 : ξ ^ ℓ ^ (n + 1) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow ℓ (by omega : k ≤ n + 1))
        have h2 : prev.1 ^ ℓ ^ n = 1 := by
          rw [← hξ_pow, ← pow_mul, ← pow_succ' ℓ n]
          exact h1
        exact absurd (Nat.le_of_dvd (pow_pos hℓ.out.pos n) (prev.2.dvd_of_pow_eq_one (ℓ ^ n) h2))
          (not_le_of_gt (pow_lt_pow_right₀ hℓ.out.one_lt (Nat.lt_succ_self n)))
      rw [hk_eq] at hord
      exact (IsPrimitiveRoot.iff_def ξ (ℓ ^ (n + 2))).mpr
        ⟨hpow_one, fun d hd ↦ hord ▸ orderOf_dvd_of_pow_eq_one hd⟩⟩

private lemma sUnitCoherentPrimRoot_pow_ell (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    (sUnitCoherentPrimRoot ℓ F (n + 1)).1 ^ ℓ = (sUnitCoherentPrimRoot ℓ F n).1 := by
  cases n with
  | zero => simpa [sUnitCoherentPrimRoot] using (sUnitCoherentPrimRoot ℓ F 1).2.pow_eq_one
  | succ m =>
    rw [sUnitCoherentPrimRoot]
    exact Classical.choose_spec
      (IsAlgClosed.exists_pow_nat_eq (sUnitCoherentPrimRoot ℓ F (m + 1)).1 hℓ.out.pos)

/-- Coherent tower of $\ell^n$-th roots of $a \in F^\times$ inside $\overline{F}$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitCoherentRoot (F : Type u) [Field F] (a : Fˣ) : ℕ → AlgebraicClosure F
  | 0 => algebraMap F (AlgebraicClosure F) (a : F)
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (sUnitCoherentRoot F a n) hℓ.out.pos)

private lemma sUnitCoherentRoot_succ_pow (F : Type u) [Field F] (a : Fˣ) (n : ℕ) :
    (sUnitCoherentRoot ℓ F a (n + 1)) ^ ℓ = sUnitCoherentRoot ℓ F a n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (sUnitCoherentRoot ℓ F a n) hℓ.out.pos)

private lemma sUnitCoherentRoot_pow (F : Type u) [Field F] (a : Fˣ) :
    ∀ n : ℕ, (sUnitCoherentRoot ℓ F a n) ^ ℓ ^ n = algebraMap F (AlgebraicClosure F) (a : F)
  | 0 => by simp [sUnitCoherentRoot]
  | n + 1 => by
    rw [pow_succ' ℓ n, pow_mul, sUnitCoherentRoot_succ_pow, sUnitCoherentRoot_pow F a n]

private lemma sUnitCoherentRoot_ne_zero (F : Type u) [Field F] (a : Fˣ) (n : ℕ) :
    sUnitCoherentRoot ℓ F a n ≠ 0 := fun h0 ↦ by
  have hpow := sUnitCoherentRoot_pow ℓ F a n
  rw [h0, zero_pow (pow_ne_zero n hℓ.out.ne_zero)] at hpow
  exact a.ne_zero ((algebraMap F (AlgebraicClosure F)).injective (by simpa using hpow.symm))

private lemma existsUnique_fieldKummerMod {F : Type u} [Field F] [NumberField F]
    (a : Fˣ) (n : ℕ) (σ : Field.absoluteGaloisGroup F) :
    ∃! z : ZMod (ℓ ^ n),
      DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (sUnitCoherentRoot ℓ F a n) =
        (sUnitCoherentPrimRoot ℓ F n).1 ^ z.val * sUnitCoherentRoot ℓ F a n := by
  let α := sUnitCoherentRoot ℓ F a n
  have hα_ne : α ≠ 0 := sUnitCoherentRoot_ne_zero ℓ F a n
  let ζ := (sUnitCoherentPrimRoot ℓ F n).1
  have hζ : IsPrimitiveRoot ζ (ℓ ^ n) := (sUnitCoherentPrimRoot ℓ F n).2
  have hln_ne : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  have instNeZeroLn : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  let σG : Gal(AlgebraicClosure F/F) := σ
  have hpow_σ : (σG α) ^ ℓ ^ n = α ^ ℓ ^ n := by
    rw [← map_pow, sUnitCoherentRoot_pow, AlgEquiv.commutes]
  have hratio : (σG α / α) ^ ℓ ^ n = 1 := by
    rw [div_pow, hpow_σ, div_self (pow_ne_zero _ hα_ne)]
  obtain ⟨k, hk_lt, hk⟩ := (hζ.isUnit_unit hln_ne).eq_pow_of_mem_rootsOfUnity
    (rootsOfUnity.mkOfPowEq _ hratio).2
  have hmul : σG α = ζ ^ k * α :=
    (div_eq_iff hα_ne).mp (by simpa [ζ] using congrArg Units.val hk.symm)
  refine ⟨(k : ZMod (ℓ ^ n)), ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  · have heq_pow : ζ ^ z.val = ζ ^ ((k : ZMod (ℓ ^ n)).val) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
      exact mul_right_cancel₀ hα_ne (hz.symm.trans hmul)
    exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt z) (ZMod.val_lt _) heq_pow)

/-- Finite-level mod-$\ell^n$ Kummer cocycle coordinate attached to $a \in F^\times$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def fieldKummerModLevel {F : Type u} [Field F] [NumberField F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) : ZMod (ℓ ^ n) :=
  Classical.choose (show ∃ z : ZMod (ℓ ^ n),
      DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (sUnitCoherentRoot ℓ F a n) =
        (sUnitCoherentPrimRoot ℓ F n).1 ^ z.val * sUnitCoherentRoot ℓ F a n by
    exact (existsUnique_fieldKummerMod ℓ a n σ).exists)

private lemma fieldKummerModLevel_spec {F : Type u} [Field F] [NumberField F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) :
    DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (sUnitCoherentRoot ℓ F a n) =
      (sUnitCoherentPrimRoot ℓ F n).1 ^ (fieldKummerModLevel ℓ a n σ).val *
        sUnitCoherentRoot ℓ F a n :=
  Classical.choose_spec (existsUnique_fieldKummerMod ℓ a n σ).exists

private lemma fieldKummerModLevel_unique {F : Type u} [Field F] [NumberField F] (a : Fˣ) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) (z : ZMod (ℓ ^ n))
    (hz : DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (sUnitCoherentRoot ℓ F a n) =
      (sUnitCoherentPrimRoot ℓ F n).1 ^ z.val * sUnitCoherentRoot ℓ F a n) :
    fieldKummerModLevel ℓ a n σ = z :=
  (existsUnique_fieldKummerMod ℓ a n σ).unique (fieldKummerModLevel_spec ℓ a n σ) hz

private lemma castHom_fieldKummerModLevel_succ {F : Type u} [Field F] [NumberField F]
    (a : Fˣ) (n : ℕ) (σ : Field.absoluteGaloisGroup F) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
        (fieldKummerModLevel ℓ a (n + 1) σ) =
      fieldKummerModLevel ℓ a n σ := by
  symm
  apply fieldKummerModLevel_unique
  have hspec := congrArg (· ^ ℓ) (fieldKummerModLevel_spec ℓ a (n + 1) σ)
  let σG : Gal(AlgebraicClosure F/F) := σ
  have hlhs : (σG (sUnitCoherentRoot ℓ F a (n + 1))) ^ ℓ = σG (sUnitCoherentRoot ℓ F a n) := by
    rw [← map_pow, sUnitCoherentRoot_succ_pow]
  change σG (sUnitCoherentRoot ℓ F a n) = _
  rw [← hlhs]
  change (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ
      (sUnitCoherentRoot ℓ F a (n + 1))) ^ ℓ = _
  rw [hspec, mul_pow, ← pow_mul, mul_comm _ ℓ, pow_mul, sUnitCoherentPrimRoot_pow_ell,
    sUnitCoherentRoot_succ_pow]
  have instNeZeroLn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let z0 : ZMod (ℓ ^ n) := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
    (fieldKummerModLevel ℓ a (n + 1) σ)
  have hmod : (fieldKummerModLevel ℓ a (n + 1) σ).val % ℓ ^ n = z0.val := by
    have hcast : ((fieldKummerModLevel ℓ a (n + 1) σ).val : ZMod (ℓ ^ n)) = z0 := by simp [z0]
    rw [← hcast, ZMod.val_natCast]
  rw [pow_eq_pow_mod _ (sUnitCoherentPrimRoot ℓ F n).2.pow_eq_one, hmod]

private lemma dvd_sub_fieldKummerModLevel {F : Type u} [Field F] [NumberField F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) (k : ℕ) :
    (ℓ : ℤ) ^ k ∣
      ((fieldKummerModLevel ℓ a (k + 1) σ).val : ℤ) -
        ((fieldKummerModLevel ℓ a k σ).val : ℤ) := by
  have instNeZeroLk : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.out.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [ZMod.natCast_zmod_val, ← castHom_fieldKummerModLevel_succ ℓ a k σ]
  simp

/-- $\ell$-Adic Kummer $1$-cocycle value in $\mathbb{Z}_\ell$ attached to $a \in F^\times$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def fieldKummerPadicVal {F : Type u} [Field F] [NumberField F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun k ↦ ((fieldKummerModLevel ℓ a k σ).val : ℤ))
    (by exact PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (dvd_sub_fieldKummerModLevel ℓ a σ))

private lemma toZModPow_fieldKummerPadicVal {F : Type u} [Field F] [NumberField F] (a : Fˣ)
    (σ : Field.absoluteGaloisGroup F) (n : ℕ) :
    (fieldKummerPadicVal ℓ a σ).toZModPow n = fieldKummerModLevel ℓ a n σ := by
  have instNeZeroLn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  rw [fieldKummerPadicVal,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ (dvd_sub_fieldKummerModLevel ℓ a σ)]
  simp

private lemma fieldKummerModLevel_mul {F : Type u} [Field F] [NumberField F] (a : Fˣ) (n : ℕ)
    (σ τ : Field.absoluteGaloisGroup F) :
    fieldKummerModLevel ℓ a n (σ * τ) =
      fieldKummerModLevel ℓ a n σ +
        (((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
          fieldKummerModLevel ℓ a n τ := by
  have instNeZeroLn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  apply fieldKummerModLevel_unique
  let σG : Gal(AlgebraicClosure F/F) := σ
  let τG : Gal(AlgebraicClosure F/F) := τ
  have hcyc : σG (sUnitCoherentPrimRoot ℓ F n).1 =
      (sUnitCoherentPrimRoot ℓ F n).1 ^
        (((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val := by
    rw [localCyclotomicCharacter_apply]
    exact cyclotomicCharacter.spec ℓ σ.toRingEquiv (sUnitCoherentPrimRoot ℓ F n).1
      (sUnitCoherentPrimRoot ℓ F n).2.pow_eq_one
  change σG (τG (sUnitCoherentRoot ℓ F a n)) = _
  rw [fieldKummerModLevel_spec ℓ a n τ, map_mul, map_pow, hcyc,
    fieldKummerModLevel_spec ℓ a n σ, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 1
  let c_σ := ((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
  let k_σ := fieldKummerModLevel ℓ a n σ
  let k_τ := fieldKummerModLevel ℓ a n τ
  rw [pow_eq_pow_mod (c_σ.val * k_τ.val + k_σ.val) (sUnitCoherentPrimRoot ℓ F n).2.pow_eq_one,
    pow_eq_pow_mod (k_σ + c_σ * k_τ).val (sUnitCoherentPrimRoot ℓ F n).2.pow_eq_one]
  have hmod : (c_σ.val * k_τ.val + k_σ.val) % ℓ ^ n = (k_σ + c_σ * k_τ).val % ℓ ^ n := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_natCast]
    congr 1
    push_cast
    simp [add_comm]
  rw [hmod]

private lemma continuous_fieldKummerPadicVal {F : Type u} [Field F] [NumberField F] (a : Fˣ) :
    Continuous (fieldKummerPadicVal ℓ a) := by
  change Continuous (fun σ : Gal(AlgebraicClosure F/F) ↦ fieldKummerPadicVal ℓ a σ)
  rw [continuous_iff_continuousAt]
  intro σ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  let α := sUnitCoherentRoot ℓ F a n
  let En : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {α}
  have hα_int : IsIntegral F α :=
    (IsIntegral.pow_iff (pow_pos hℓ.out.pos n)).mp
      ((sUnitCoherentRoot_pow ℓ F a n) ▸ isIntegral_algebraMap)
  have instFinEn : FiniteDimensional F En := IntermediateField.adjoin.finiteDimensional hα_int
  have hopen : IsOpen (En.fixingSubgroup : Set Gal(AlgebraicClosure F/F)) :=
    IntermediateField.fixingSubgroup_isOpen En
  have hcoset_open : IsOpen ((fun σ : Gal(AlgebraicClosure F/F) ↦ σ₀⁻¹ * σ) ⁻¹'
      (En.fixingSubgroup : Set Gal(AlgebraicClosure F/F))) :=
    hopen.preimage (continuous_const.mul continuous_id)
  have hσ₀_mem : σ₀ ∈ (fun σ : Gal(AlgebraicClosure F/F) ↦ σ₀⁻¹ * σ) ⁻¹'
      (En.fixingSubgroup : Set Gal(AlgebraicClosure F/F)) := by
    simp [En.fixingSubgroup.one_mem]
  filter_upwards [hcoset_open.mem_nhds hσ₀_mem] with σ hσ
  have hσ_α : σ α = σ₀ α := by
    have hfix : (σ₀⁻¹ * σ) α = α := hσ ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
    calc σ α = (σ₀ * (σ₀⁻¹ * σ)) α := by simp
      _ = σ₀ ((σ₀⁻¹ * σ) α) := rfl
      _ = σ₀ α := by rw [hfix]
  let σF : Field.absoluteGaloisGroup F := σ
  let σ₀F : Field.absoluteGaloisGroup F := σ₀
  have hmod_eq : fieldKummerModLevel ℓ a n σF = fieldKummerModLevel ℓ a n σ₀F := by
    apply fieldKummerModLevel_unique
    change σ α = _
    rw [hσ_α]
    exact fieldKummerModLevel_spec ℓ a n σ₀F
  have hspan : fieldKummerPadicVal ℓ a σF - fieldKummerPadicVal ℓ a σ₀F ∈
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, toZModPow_fieldKummerPadicVal,
      toZModPow_fieldKummerPadicVal, hmod_eq, sub_self]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hspan).trans_lt hn

private lemma fieldKummerPadicVal_mul {F : Type u} [Field F] [NumberField F] (a : Fˣ)
    (σ τ : Field.absoluteGaloisGroup F) :
    fieldKummerPadicVal ℓ a (σ * τ) =
      fieldKummerPadicVal ℓ a σ +
        ((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * fieldKummerPadicVal ℓ a τ := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [toZModPow_fieldKummerPadicVal, map_add, map_mul, toZModPow_fieldKummerPadicVal,
    toZModPow_fieldKummerPadicVal, fieldKummerModLevel_mul]

/-- Global $\ell$-adic Kummer $1$-cocycle in $Z^1(G_F, \mathbb{Z}_\ell(1))$ attached to
$a \in F^\times$ (`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def fieldPadicKummerCocycle {F : Type u} [Field F] [NumberField F] (a : Fˣ) :
    Z1 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1) :=
  ⟨fun σ ↦ ⟨fieldKummerPadicVal ℓ a σ⟩, by
    exact mem_Z1_iff.mpr
      ⟨(Iwasawa.PadicTateTwist.isInducing_val _ 1).continuous_iff.mpr
          (continuous_fieldKummerPadicVal ℓ a),
        fun σ τ ↦ Iwasawa.PadicTateTwist.ext (by
          simp [fieldKummerPadicVal_mul ℓ a σ τ, continuousLocalCyclotomicCharacter_apply,
            add_comm])⟩⟩

/-- Global $\ell$-adic Kummer class $\widehat{\kappa}_F(a) \in H^1(G_F, \mathbb{Z}_\ell(1))$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def fieldPadicKummerClass {F : Type u} [Field F] [NumberField F] (a : Fˣ) :
    H1 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1) :=
  H1pi _ _ (fieldPadicKummerCocycle ℓ a)

private lemma fieldKummerPadicVal_eq_zero_of_fixing {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (u : S.unit F) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Gal(AlgebraicClosure F/F)) ∈ (sRamifiedMaximalField F S).fixingSubgroup) :
    fieldKummerPadicVal ℓ (u : Fˣ) σ = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [toZModPow_fieldKummerPadicVal, map_zero]
  apply fieldKummerModLevel_unique
  have hmem : sUnitCoherentRoot ℓ F (u : Fˣ) n ∈ sRamifiedMaximalField F S :=
    sUnitKummer_mem_of_eq_sSup hSℓ rfl n u (sUnitCoherentRoot_pow ℓ F (u : Fˣ) n)
  have hfix : DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ
      (sUnitCoherentRoot ℓ F (u : Fˣ) n) = sUnitCoherentRoot ℓ F (u : Fˣ) n :=
    hσ ⟨_, hmem⟩
  rw [hfix, ZMod.val_zero, pow_zero, one_mul]

/-- Descended $\mathbb{Z}_\ell$-valued Kummer map on `sRamifiedGaloisGroup F S` for an $S$-unit $u$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitKummerDescendFn {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : S.unit F)
    (g : sRamifiedGaloisGroup F S) : ℤ_[ℓ] :=
  let hsurj : Function.Surjective (sRamifiedMk F S) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  fieldKummerPadicVal ℓ (u : Fˣ) (Classical.choose (hsurj g))

private lemma sUnitKummerDescendFn_mk {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (u : S.unit F) (σ : Field.absoluteGaloisGroup F) :
    sUnitKummerDescendFn ℓ S u (sRamifiedMk F S σ) = fieldKummerPadicVal ℓ (u : Fˣ) σ := by
  let hsurj : Function.Surjective (sRamifiedMk F S) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  let σ₀ := Classical.choose (hsurj (sRamifiedMk F S σ))
  have hσ₀ : sRamifiedMk F S σ₀ = sRamifiedMk F S σ :=
    Classical.choose_spec (hsurj (sRamifiedMk F S σ))
  let diffG : Gal(AlgebraicClosure F/F) := σ₀⁻¹ * σ
  have hker : diffG ∈ (sRamifiedMaximalField F S).fixingSubgroup := by
    rw [← (sRamifiedMaximalField F S).restrictNormalHom_ker, MonoidHom.mem_ker]
    change sRamifiedMk F S (σ₀⁻¹ * σ) = 1
    rw [map_mul, map_inv, hσ₀, inv_mul_cancel]
  have hmul := fieldKummerPadicVal_mul ℓ (u : Fˣ) σ₀ (σ₀⁻¹ * σ)
  rw [mul_inv_cancel_left, fieldKummerPadicVal_eq_zero_of_fixing ℓ hSℓ u hker, mul_zero,
    add_zero] at hmul
  exact hmul.symm

/-- Restricted $S$-unit $\ell$-adic Kummer $1$-cocycle in $Z^1(G_{F, S}, \mathbb{Z}_\ell(1))$ for
$u \in S.\mathrm{unit}\ F$ when $S_\ell \subseteq S$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitPadicKummerCocycle {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) (u : S.unit F) :
    Z1 (sRamifiedGaloisGroup F S)
      (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1) :=
  ⟨fun g ↦ ⟨sUnitKummerDescendFn ℓ S u g⟩, by
    have hquot : Topology.IsQuotientMap (sRamifiedMk F S) := by
      have hfun : (sRamifiedMk F S : Field.absoluteGaloisGroup F → sRamifiedGaloisGroup F S) =
          AlgEquiv.restrictNormalHom (sRamifiedMaximalField F S) :=
        funext fun σ ↦ sRamifiedMk_apply F S σ
      rw [hfun]
      exact isQuotientMap_restrictNormalHom (sRamifiedMaximalField F S)
    have hfn_cont : Continuous (sUnitKummerDescendFn ℓ S u) := by
      rw [hquot.continuous_iff]
      have heq : sUnitKummerDescendFn ℓ S u ∘ sRamifiedMk F S = fieldKummerPadicVal ℓ (u : Fˣ) :=
        funext (sUnitKummerDescendFn_mk ℓ hSℓ u)
      rw [heq]
      exact continuous_fieldKummerPadicVal ℓ (u : Fˣ)
    have hval_cont : Continuous (fun g : sRamifiedGaloisGroup F S ↦
        (⟨sUnitKummerDescendFn ℓ S u g⟩ :
          Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)) :=
      (Iwasawa.PadicTateTwist.isInducing_val _ 1).continuous_iff.mpr hfn_cont
    refine mem_Z1_iff.mpr ⟨hval_cont, fun g₁ g₂ ↦ ?_⟩
    let hsurj : Function.Surjective (sRamifiedMk F S) :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
    obtain ⟨σ₁, rfl⟩ := hsurj g₁
    obtain ⟨σ₂, rfl⟩ := hsurj g₂
    let σ₁F : Field.absoluteGaloisGroup F := σ₁
    let σ₂F : Field.absoluteGaloisGroup F := σ₂
    apply Iwasawa.PadicTateTwist.ext
    change sUnitKummerDescendFn ℓ S u (sRamifiedMk F S σ₁F * sRamifiedMk F S σ₂F) =
      ((sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ₁F) ^ (1 : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
        sUnitKummerDescendFn ℓ S u (sRamifiedMk F S σ₂F) +
        sUnitKummerDescendFn ℓ S u (sRamifiedMk F S σ₁F)
    rw [← map_mul (sRamifiedMk F S) σ₁F σ₂F, sUnitKummerDescendFn_mk ℓ hSℓ u,
      sUnitKummerDescendFn_mk ℓ hSℓ u, sUnitKummerDescendFn_mk ℓ hSℓ u,
      sRamifiedCyclotomicChar_mk, zpow_one, fieldKummerPadicVal_mul, add_comm]⟩

/-- Cohomology class $\widehat{\kappa}_{F, S}(u) \in H^1(G_{F, S}, \mathbb{Z}_\ell(1))$ of an
$S$-unit $u \in S.\mathrm{unit}\ F$ (`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitPadicKummerClass {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) (u : S.unit F) :
    H1 (sRamifiedGaloisGroup F S)
      (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1) :=
  H1pi _ _ (sUnitPadicKummerCocycle ℓ hSℓ u)

end SUnitTower

/-- Continuous $G$-equivariant multiplication pairing
$\mathbb{Z}_\ell(i) \times \mathbb{Z}_\ell(j) \to \mathbb{Z}_\ell(i + j)$ on `PadicTateTwist`
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def padicTateTwistMulPairing {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) :
    Iwasawa.PadicTateTwist χ i →+ Iwasawa.PadicTateTwist χ j →+
      Iwasawa.PadicTateTwist χ (i + j) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.val * y.val⟩
      map_zero' := Iwasawa.PadicTateTwist.ext (mul_zero x.val)
      map_add' := fun y₁ y₂ ↦ Iwasawa.PadicTateTwist.ext (mul_add x.val y₁.val y₂.val) }
  map_zero' := AddMonoidHom.ext fun y ↦ Iwasawa.PadicTateTwist.ext (zero_mul y.val)
  map_add' x₁ x₂ :=
    AddMonoidHom.ext fun y ↦ Iwasawa.PadicTateTwist.ext (add_mul x₁.val x₂.val y.val)

private theorem continuous_padicTateTwistMulPairing {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ) :
    Continuous (fun p : Iwasawa.PadicTateTwist χ i × Iwasawa.PadicTateTwist χ j ↦
      padicTateTwistMulPairing χ i j p.1 p.2) :=
  (Iwasawa.PadicTateTwist.isInducing_val χ (i + j)).continuous_iff.mpr <|
    ((Iwasawa.PadicTateTwist.isInducing_val χ i).continuous.comp continuous_fst).mul
      ((Iwasawa.PadicTateTwist.isInducing_val χ j).continuous.comp continuous_snd)

private theorem padicTateTwistMulPairing_smul {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i j : ℤ)
    (g : G) (x : Iwasawa.PadicTateTwist χ i) (y : Iwasawa.PadicTateTwist χ j) :
    padicTateTwistMulPairing χ i j (g • x) (g • y) = g • padicTateTwistMulPairing χ i j x y := by
  apply Iwasawa.PadicTateTwist.ext
  change (((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val) * (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * y.val) =
    ((χ g ^ (i + j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (x.val * y.val)
  rw [zpow_add, Units.val_mul]
  ring

/-- Global $(1, 1)$ $\ell$-adic Kummer cup-product pairing
$F^\times \times F^\times \to H^2(G_F, \mathbb{Z}_\ell(2))$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def fieldPadicKummerCup (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    (a b : Fˣ) :
    H2 (Field.absoluteGaloisGroup F)
      (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2) :=
  explicitCup11 (Field.absoluteGaloisGroup F)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) (1 + 1))
    (padicTateTwistMulPairing (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (by exact continuous_padicTateTwistMulPairing (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (by exact padicTateTwistMulPairing_smul (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (fieldPadicKummerClass ℓ a) (fieldPadicKummerClass ℓ b)

/-- Restricted $S$-unit $(1, 1)$ $\ell$-adic Kummer cup-product symbol
$\widehat{\kappa}_{F, S}(u) \smile \widehat{\kappa}_{F, S}(w) \in H^2(G_{F, S}, \mathbb{Z}_\ell(2))$
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[expose]
def sUnitPadicKummerCup (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S)
    (u w : S.unit F) :
    H2 (sRamifiedGaloisGroup F S)
      (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 2) :=
  explicitCup11 (sRamifiedGaloisGroup F S)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) (1 + 1))
    (padicTateTwistMulPairing (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (by exact continuous_padicTateTwistMulPairing (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (by exact padicTateTwistMulPairing_smul (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (sUnitPadicKummerClass ℓ hSℓ u) (sUnitPadicKummerClass ℓ hSℓ w)

/-- **Inflation naturality of `sUnitPadicKummerCup`**: inflating
`sUnitPadicKummerCup ℓ hSℓ u w` along `sRamifiedPadicInflation ℓ F S hSℓ 2` recovers the global
$\ell$-adic Kummer cup product `fieldPadicKummerCup ℓ (u : Fˣ) (w : Fˣ)`
(`\label{thm:ilc-pii-sunit-kummer-cup}`). -/
@[scoped simp]
theorem sRamifiedPadicInflation_sUnitPadicKummerCup (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : Iwasawa.primesAboveSet F ℓ ⊆ S) (u w : S.unit F) :
    sRamifiedPadicInflation ℓ F S hSℓ 2 (sUnitPadicKummerCup ℓ hSℓ u w) =
      fieldPadicKummerCup ℓ (u : Fˣ) (w : Fˣ) := by
  have hχ : ∀ σ : Field.absoluteGaloisGroup F,
      continuousLocalCyclotomicCharacter ℓ F σ =
        sRamifiedCyclotomicChar ℓ F S hSℓ (sRamifiedMk F S σ) := fun σ ↦
    (continuousLocalCyclotomicCharacter_apply ℓ F σ).trans
      (sRamifiedCyclotomicChar_mk ℓ F S hSℓ σ).symm
  have h1_pull : ∀ v : S.unit F,
      explicitMap1 (sRamifiedGaloisGroup F S)
        (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
        (Field.absoluteGaloisGroup F)
        (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)
        (sRamifiedMk F S)
        (padicTwistCoeffPullback (continuousLocalCyclotomicCharacter ℓ F)
          (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
        (continuous_padicTwistCoeffPullback (continuousLocalCyclotomicCharacter ℓ F)
          (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
        (padicTwistCoeffPullback_smul (sRamifiedMk F S)
          (continuousLocalCyclotomicCharacter ℓ F) (sRamifiedCyclotomicChar ℓ F S hSℓ) hχ 1)
        (sUnitPadicKummerClass ℓ hSℓ v) =
      fieldPadicKummerClass ℓ (v : Fˣ) := by
    intro v
    unfold sUnitPadicKummerClass fieldPadicKummerClass
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, explicitMap1_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun σ ↦ ?_))
    rw [coe_cocyclesMap1, cochainsMap1_apply]
    apply Iwasawa.PadicTateTwist.ext
    exact sUnitKummerDescendFn_mk ℓ hSℓ v σ
  unfold sRamifiedPadicInflation padicTateTwistQuotientInflation sUnitPadicKummerCup
    fieldPadicKummerCup
  refine (explicitMap2_explicitCup11 (sRamifiedGaloisGroup F S)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (Iwasawa.PadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) (1 + 1))
    (padicTateTwistMulPairing (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (continuous_padicTateTwistMulPairing (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (padicTateTwistMulPairing_smul (sRamifiedCyclotomicChar ℓ F S hSℓ) 1 1)
    (Field.absoluteGaloisGroup F)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 1)
    (Iwasawa.PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) (1 + 1))
    (padicTateTwistMulPairing (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (continuous_padicTateTwistMulPairing (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (padicTateTwistMulPairing_smul (continuousLocalCyclotomicCharacter ℓ F) 1 1)
    (sRamifiedMk F S)
    (padicTwistCoeffPullback (continuousLocalCyclotomicCharacter ℓ F)
      (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (padicTwistCoeffPullback (continuousLocalCyclotomicCharacter ℓ F)
      (sRamifiedCyclotomicChar ℓ F S hSℓ) 1)
    (padicTwistCoeffPullback (continuousLocalCyclotomicCharacter ℓ F)
      (sRamifiedCyclotomicChar ℓ F S hSℓ) (1 + 1))
    (continuous_padicTwistCoeffPullback _ _ 1)
    (continuous_padicTwistCoeffPullback _ _ 1)
    (continuous_padicTwistCoeffPullback _ _ (1 + 1))
    (padicTwistCoeffPullback_smul (sRamifiedMk F S) _ _ hχ 1)
    (padicTwistCoeffPullback_smul (sRamifiedMk F S) _ _ hχ 1)
    (padicTwistCoeffPullback_smul (sRamifiedMk F S) _ _ hχ (1 + 1))
    (fun _ _ ↦ rfl)
    (sUnitPadicKummerClass ℓ hSℓ u) (sUnitPadicKummerClass ℓ hSℓ w)).trans ?_
  rw [h1_pull u, h1_pull w]

/-- **Concrete Producer 1 ($\mathbb{Q}$ at $\ell = 3$, minimal ramification $S_3$)**:
unconditional injectivity of $H^2(G_{\mathbb{Q}, S_3}, \mathbb{Z}_3(2)) \to
H^2(G_{\mathbb{Q}}, \mathbb{Z}_3(2))$ together with inflation compatibility on $-1 \in
S_3.\mathrm{unit}\ \mathbb{Q}$ (`\label{thm:ilc-pii-rational-examples}`). -/
theorem rat_three_padicInflation_kummerCup :
    let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let S₃ := Iwasawa.primesAboveSet ℚ 3
    let uNeg : S₃.unit ℚ := ⟨(-1 : ℚˣ), fun v _ ↦ by simp⟩
    Function.Injective (sRamifiedPadicInflation 3 ℚ S₃ Set.Subset.rfl 2) ∧
      sRamifiedPadicInflation 3 ℚ S₃ Set.Subset.rfl 2
        (sUnitPadicKummerCup 3 Set.Subset.rfl uNeg uNeg) =
        fieldPadicKummerCup 3 (-1 : ℚˣ) (-1 : ℚˣ) := by
  let hPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let uNeg : (Iwasawa.primesAboveSet ℚ 3).unit ℚ := ⟨(-1 : ℚˣ), fun v _ ↦ by simp⟩
  exact ⟨injective_sRamifiedPadicInflation_two 3 ℚ (Iwasawa.primesAboveSet ℚ 3) Set.Subset.rfl,
    sRamifiedPadicInflation_sUnitPadicKummerCup 3 Set.Subset.rfl uNeg uNeg⟩

/-- **Concrete Producer 2 ($\mathbb{Q}$ at $\ell = 5$, place enlargement $S_5 \subseteq
S_5 \cup S_{11}$)**: at the split prime $11 \equiv 1 \pmod 5$, mod-$5$ finite-level inflation fails
to be injective on local inertia since $11^2 - 11 = 110 \equiv 0 \pmod 5$, yet place-enlargement
$\mathbb{Z}_5(2)$ inflation $H^2(G_{\mathbb{Q}, S_5}, \mathbb{Z}_5(2)) \hookrightarrow
H^2(G_{\mathbb{Q}, S_5 \cup S_{11}}, \mathbb{Z}_5(2))$ is unconditionally injective
(`\label{thm:ilc-pii-rational-examples}`). -/
theorem rat_five_placeInflation_nonresonance :
    let hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S₅ := Iwasawa.primesAboveSet ℚ 5
    let S₁₁ := Iwasawa.primesAboveSet ℚ 11
    (((11 : ℕ) : ZMod 5) ^ 2 - ((11 : ℕ) : ZMod 5) = 0) ∧
      (((11 : ℕ) : ℤ_[5]) ^ 2 - ((11 : ℕ) : ℤ_[5]) ≠ 0) ∧
      Function.Injective
        (sRamifiedPlaceInflation 5 ℚ (S₁ := S₅) (S₂ := S₅ ∪ S₁₁)
          Set.Subset.rfl Set.subset_union_left 2) ∧
      Function.Injective
        (sRamifiedPadicInflation 5 ℚ (S₅ ∪ S₁₁) Set.subset_union_left 2) := by
  let hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by decide, (padicInt_natCast_ne_sq_of_gt_one 5 (q := 11) (by decide)).2,
    injective_sRamifiedPlaceInflation_two 5 ℚ Set.Subset.rfl Set.subset_union_left,
    injective_sRamifiedPadicInflation_two 5 ℚ _ Set.subset_union_left⟩

end SUnitKummerCupAndExamples

end PaperLib.NumberTheory.Iwasawa.InverseLimitChern
