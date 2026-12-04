module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup

import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Cohomology

/-!
# Global Central `C₂` Embedding Theorem over `ℚ`

This module establishes the global central `C₂` embedding theorem over `ℚ` with
one-auxiliary-place reciprocity and Frattini surjectivity:

1. **Order-2 kernel dictionary and Frattini nongeneration**
   (`exists_unique_ne_one_of_card_eq_two`, `subgroup_eq_top_of_ker_le_frattini`):
   explicit identification of cardinality-`2` groups, triviality of their multiplicative
   actions, and Frattini surjectivity for finite group extensions.
2. **Global central `C₂` embedding problem via `Br₂(ℚ)` and the Brauer sum formula**
   (`exists_central_two_solution_of_forall_ne_one_place`,
   `exists_isGalois_extension_of_surjective_solution`,
   `exists_isGalois_central_two_extension_of_forall_ne_one_place`):
   for a surjective homomorphism `α : E →* Q` of finite groups whose kernel has cardinality `2`
   and is central in `E`, a continuous surjection `π : AbsoluteGaloisGroup ℚ →* Q` has a global
   continuous lift `β : AbsoluteGaloisGroup ℚ →* E` as soon as it admits local lifts at the
   archimedean place and at all finite places except at most one auxiliary finite place `v_aux`.
   When `∀ H : Subgroup E, H.map α = ⊤ → H = ⊤` (for example when `α.ker ≤ frattini E`),
   every global lift is automatically surjective and cuts out a finite Galois extension `L / ℚ`
   realizing `E`.

## Main declarations

- `Algebra.SchacherSonnProof.exists_unique_ne_one_of_card_eq_two`
- `Algebra.SchacherSonnProof.subgroup_eq_top_of_ker_le_frattini`
- `Algebra.SchacherSonnProof.exists_central_two_solution_of_forall_ne_one_place`
- `Algebra.SchacherSonnProof.exists_isGalois_extension_of_surjective_solution`
- `Algebra.SchacherSonnProof.exists_isGalois_central_two_extension_of_forall_ne_one_place`
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField IsMulCommutative

namespace Algebra.SchacherSonnProof

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

/-! ### Section 1: Order-2 central kernel dictionary and Frattini surjectivity -/

/-- In a group `M` of cardinality `2`, there is a unique non-identity element `z₀`, and every
element of `M` is either `1` or `z₀` with `z₀ * z₀ = 1`. -/
theorem exists_unique_ne_one_of_card_eq_two {M : Type*} [Group M]
    (hcard : Nat.card M = 2) :
    ∃ z₀ : M, z₀ ≠ 1 ∧ z₀ * z₀ = 1 ∧ ∀ x : M, x = 1 ∨ x = z₀ := by
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, b, hab, hpair⟩ := Nat.card_eq_two_iff.mp hcard
  have hex : ∃ z₀ : M, z₀ ≠ 1 := by
    by_cases ha : a = 1
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨z₀, hz₀⟩ := hex
  have mem_ab : ∀ x : M, x = a ∨ x = b := by
    intro x
    have hx : x ∈ ({a, b} : Set M) := by rw [hpair]; trivial
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  have hall : ∀ x : M, x = 1 ∨ x = z₀ := by
    intro x
    rcases mem_ab x with rfl | rfl <;>
      rcases mem_ab 1 with h1 | h1 <;>
      rcases mem_ab z₀ with hz | hz
    · exact Or.inl h1.symm
    · exact Or.inl h1.symm
    · exact Or.inr hz.symm
    · exact absurd (h1.trans hz.symm) hz₀.symm
    · exact absurd (h1.trans hz.symm) hz₀.symm
    · exact Or.inr hz.symm
    · exact Or.inl h1.symm
    · exact Or.inl h1.symm
  have hsq : z₀ * z₀ = 1 := by
    rcases hall (z₀ * z₀) with h | h
    · exact h
    · exact absurd ((mul_eq_right.mp h)) hz₀
  exact ⟨z₀, hz₀, hsq, hall⟩

/-- Every multiplicative automorphism of a group of cardinality `2` is the identity. -/
private theorem mulDistribMulAction_smul_eq_self_of_card_eq_two
    {G M : Type*} [Group G] [Group M] [MulDistribMulAction G M]
    (hcard : Nat.card M = 2) (g : G) (m : M) : g • m = m := by
  have hM := exists_unique_ne_one_of_card_eq_two hcard
  let z₀ : M := hM.choose
  have hz₀ : z₀ ≠ 1 := hM.choose_spec.1
  have hall : ∀ x : M, x = 1 ∨ x = z₀ := hM.choose_spec.2.2
  rcases hall m with rfl | rfl
  · exact smul_one g
  · rcases hall (g • z₀) with h | h
    · exfalso
      have h1 : g⁻¹ • (g • z₀) = g⁻¹ • (1 : M) := congrArg (g⁻¹ • ·) h
      rw [inv_smul_smul, smul_one] at h1
      exact hz₀ h1
    · exact h

/-- An additive equivalence between `Additive M` (for a commutative group `M` of cardinality `2`)
and `KummerCoeff ℚ 2`. -/
private def additiveEquivKummerCoeffTwo {M : Type*} [CommGroup M]
    (hcard : Nat.card M = 2) : Additive M ≃+ KummerCoeff ℚ 2 := by
  classical
  have hM := exists_unique_ne_one_of_card_eq_two hcard
  let z : M := hM.choose
  have hz : z ≠ 1 := hM.choose_spec.1
  have hsq : z * z = 1 := hM.choose_spec.2.1
  have hall : ∀ x : M, x = 1 ∨ x = z := hM.choose_spec.2.2
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hmu_ne : (mu2NegOne : KummerCoeff ℚ 2) ≠ 0 := mu2NegOne_ne_zero
  have hmu_add : (mu2NegOne : KummerCoeff ℚ 2) + mu2NegOne = 0 := by
    apply (mu2EquivZMod2 ℚ).injective
    rw [map_add, map_zero, mu2EquivZMod2_apply_mu2NegOne]
    decide
  exact
    { toFun := fun x ↦ if x.toMul = 1 then 0 else mu2NegOne
      invFun := fun y ↦ if y = 0 then 0 else Additive.ofMul z
      left_inv := fun x ↦ by
        rcases hall x.toMul with hx | hx
        · simp only [hx, ↓reduceIte]
          exact Additive.toMul.injective hx.symm
        · simp only [hx, hz, hmu_ne, ↓reduceIte]
          exact Additive.toMul.injective hx.symm
      right_inv := fun y ↦ by
        rcases eq_zero_or_eq_mu2NegOne y with rfl | rfl
        · simp only [↓reduceIte, toMul_zero]
        · simp only [hmu_ne, ↓reduceIte, toMul_ofMul, hz]
      map_add' := fun x y ↦ by
        rcases hall x.toMul with hx | hx <;> rcases hall y.toMul with hy | hy
        · simp only [toMul_add, hx, hy, one_mul, ↓reduceIte, add_zero]
        · simp only [toMul_add, hx, hy, one_mul, hz, ↓reduceIte, zero_add]
        · simp only [toMul_add, hx, hy, mul_one, hz, ↓reduceIte, add_zero]
        · simp only [toMul_add, hx, hy, hsq, hz, ↓reduceIte, hmu_add] }

/-- **Frattini nongeneration for finite group surjections**: if `α : E →* Q` has `α.ker` contained
in `frattini E`, then any subgroup `H ≤ E` mapping onto `⊤` equals `⊤`. -/
theorem subgroup_eq_top_of_ker_le_frattini {E Q : Type*} [Group E] [Finite E] [Group Q]
    (α : E →* Q) (hfrat : α.ker ≤ frattini E)
    (H : Subgroup E) (hH : H.map α = ⊤) : H = ⊤ := by
  have hsup : H ⊔ α.ker = ⊤ := by
    rw [_root_.eq_top_iff]
    intro x _
    have hx : α x ∈ H.map α := by rw [hH]; trivial
    obtain ⟨h, hh, hhx⟩ := Subgroup.mem_map.mp hx
    have hker : x * h⁻¹ ∈ α.ker := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, hhx, mul_inv_cancel]
    have hmem : (x * h⁻¹) * h ∈ H ⊔ α.ker :=
      mul_mem (Subgroup.mem_sup_right hker) (Subgroup.mem_sup_left hh)
    simpa only [inv_mul_cancel_right] using hmem
  have htop : H ⊔ frattini E = ⊤ :=
    top_unique (hsup ▸ sup_le_sup_left hfrat H)
  exact frattini_nongenerating htop

/-- Helper algebraic identity for evaluating an additive homomorphism out of `Additive M` on a
`2`-coboundary word `a * b * d⁻¹`. -/
private theorem addMonoidHom_ofMul_mul_mul_inv {M A : Type*} [Group M] [AddCommGroup A]
    (f : Additive M →+ A) (a b d : M) :
    f (Additive.ofMul d) - f (Additive.ofMul b) + f (Additive.ofMul a) =
      f (Additive.ofMul (a * d * b⁻¹)) := by
  have h1 : f (Additive.ofMul (a * d * b⁻¹)) =
      f (Additive.ofMul a) + f (Additive.ofMul d) + f (Additive.ofMul b⁻¹) := by
    rw [ofMul_mul, f.map_add, ofMul_mul, f.map_add]
  have h2 : f (Additive.ofMul b⁻¹) = -f (Additive.ofMul b) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← f.map_add, ← ofMul_mul, inv_mul_cancel, ofMul_one, f.map_zero]
  rw [h1, h2]
  abel

/-! ### Section 2: Global central `C₂` embedding theorem via `Br₂(ℚ)` + sum formula -/

/-- **Brauer reciprocity at all-but-one finite place over `ℚ`**: if a global Brauer class `b : Br ℚ`
vanishes at every infinite place and at every finite place `v ≠ v_aux`, then `b = 0`. -/
private theorem brauer_eq_zero_of_forall_ne_one_place
    (b : Br ℚ) (v_aux : HeightOneSpectrum (𝓞 ℚ))
    (h_inf : ∀ w : InfinitePlace ℚ, brBaseChange ℚ (InfinitePlace.Completion w) b = 0)
    (h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      @brBaseChange ℚ _ (v.adicCompletion ℚ) _ DivisionRing.toRatAlgebra b = 0) :
    b = 0 := by
  have halg_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v = DivisionRing.toRatAlgebra :=
    fun _ ↦ Subsingleton.elim _ _
  have hinf_zero : ∀ w : InfinitePlace ℚ, infiniteInvAt ℚ w b = 0 :=
    fun w ↦ (infiniteInvAt_eq_zero_iff ℚ w b).mpr (h_inf w)
  have hfin_ne_zero : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux → finiteInvAt ℚ v b = 0 := by
    intro v hv
    rw [finiteInvAt_eq_zero_iff, halg_eq v]
    exact h_fin v hv
  have hv_aux_zero : finiteInvAt ℚ v_aux b = 0 := by
    classical
    let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := brauerSupport ℚ b ∪ {v_aux}
    have hsum := sumLocalInv_brLocalization ℚ b (S := S) Finset.subset_union_left
    rw [sumLocalInv_brLocalization_eq_zero] at hsum
    have hsum_inf : (∑ w : InfinitePlace ℚ, infiniteInvAt ℚ w b) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ hinf_zero w
    have hsum_fin : (∑ v ∈ S, finiteInvAt ℚ v b) = finiteInvAt ℚ v_aux b :=
      Finset.sum_eq_single v_aux (fun v _ hv ↦ hfin_ne_zero v hv)
        (fun hnotmem ↦ absurd (Finset.mem_union_right _ (Finset.mem_singleton_self v_aux)) hnotmem)
    rw [hsum_fin, hsum_inf, add_zero] at hsum
    exact hsum.symm
  have hall_fin_br : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      @brBaseChange ℚ _ (v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) b = 0 := by
    intro v
    by_cases hv : v = v_aux
    · subst hv
      exact (finiteInvAt_eq_zero_iff ℚ v b).mp hv_aux_zero
    · exact (finiteInvAt_eq_zero_iff ℚ v b).mp (hfin_ne_zero v hv)
  have hloc_fst : (brLocalization ℚ b).1 = 0 := by
    ext v
    rw [brLocalization_fst_apply, hall_fin_br v, DFinsupp.zero_apply]
  have hloc_snd : (brLocalization ℚ b).2 = 0 := by
    funext w
    rw [brLocalization_snd_apply, h_inf w, Pi.zero_apply]
  have hloc_eq_zero : brLocalization ℚ b = 0 :=
    Prod.ext (hloc_fst.trans Prod.fst_zero.symm) (hloc_snd.trans Prod.snd_zero.symm)
  exact brLocalization_injective ℚ (hloc_eq_zero.trans (map_zero _).symm)

/-- **Global central `C₂` embedding theorem over `ℚ` with one auxiliary finite place.**
Let `1 → Z → E → Q → 1` be a central extension of finite groups with `|Z| = 2`, and let
`π : AbsoluteGaloisGroup ℚ →* Q` be a continuous surjection. Suppose there exists a finite place
`v_aux` of `ℚ` such that `π` lifts locally to a continuous homomorphism into `E` at the
archimedean place and at every finite place `v ≠ v_aux`. Then `π` lifts globally to a continuous
homomorphism `β : AbsoluteGaloisGroup ℚ →* E` (`α ∘ β = π`, `IsOpen β.ker`). -/
theorem exists_central_two_solution_of_forall_ne_one_place
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (hcent : ∀ z ∈ α.ker, ∀ e : E, z * e = e * z)
    (hcard : Nat.card α.ker = 2)
    (π : AbsoluteGaloisGroup ℚ →* Q)
    (hπ_open : IsOpen (π.ker : Set (AbsoluteGaloisGroup ℚ)))
    (hπ_surj : Function.Surjective π)
    (v_aux : HeightOneSpectrum (𝓞 ℚ))
    (h_inf : ∀ w : InfinitePlace ℚ,
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w))
        (β_w : AbsoluteGaloisGroup (InfinitePlace.Completion w) →* E),
        IsOpen (β_w.ker : Set (AbsoluteGaloisGroup (InfinitePlace.Completion w))) ∧
        ∀ g, α (β_w g) = π (absoluteGaloisGroupMap τ g))
    (h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
        (β_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* E),
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
        ∀ g, α (β_v g) = π (absoluteGaloisGroupMap τ g)) :
    ∃ β : AbsoluteGaloisGroup ℚ →* E,
      IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)) ∧ α.comp β = π := by
  let _ : TopologicalSpace E := ⊥
  have _ : DiscreteTopology E := ⟨rfl⟩
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  let P : FiniteEmbeddingProblem.{0, 0, 0} (AbsoluteGaloisGroup ℚ) :=
    { Q := Q
      E := E
      π := π
      isOpen_ker_π := hπ_open
      π_surjective := hπ_surj
      α := α
      α_surjective := hα }
  have hcomm : ∀ x ∈ α.ker, ∀ y ∈ α.ker, x * y = y * x := fun x hx y _ ↦ hcent x hx y
  have : IsMulCommutative α.ker := P.isMulCommutative_ker hcomm
  let : MulDistribMulAction (AbsoluteGaloisGroup ℚ) α.ker := P.kernelAction hcomm
  let : ContinuousSMul (AbsoluteGaloisGroup ℚ) α.ker := P.continuousSMul_kernelAction hcomm
  let := P.compactSpace_pullback
  let X := P.pullbackExtension hcomm
  let σ : X.toGroupExtension.Section := X.continuousSection
  have hσc : Continuous ⇑σ := X.continuous_continuousSection
  have hσ1 : σ 1 = 1 := X.continuousSection_one
  have hinl : Topology.IsEmbedding ⇑X.toGroupExtension.inl :=
    (X.continuous_inl.isClosedEmbedding X.toGroupExtension.inl_injective).isEmbedding
  have hclass : X.contCohomologyClass =
      (GroupExtension.factorSet σ hσ1 X.inducesAction).contCohomologyClass
        (GroupExtension.continuous_factorSet hinl hσc hσ1 X.inducesAction) := by
    rw [ProfiniteGroupExtension.contCohomologyClass_def]
    exact X.toGroupExtension.contCohomologyClass_eq X.continuous_inl X.continuous_rightHom
      X.inducesAction hσc hσ1
  let eSec : AbsoluteGaloisGroup ℚ → E := fun g ↦ P.pullbackSnd (σ g)
  have heSec_cont : Continuous eSec := P.continuous_pullbackSnd.comp hσc
  have heSec_α : ∀ g : AbsoluteGaloisGroup ℚ, α (eSec g) = π g := by
    intro g
    have hmem := (P.mem_pullback (σ g).1).mp (σ g).2
    have hfst : (σ g).1.1 = g := by
      have hs := σ.rightHom_section g
      change P.pullbackGroupExtension.rightHom (σ g) = g at hs
      simpa only [FiniteEmbeddingProblem.pullbackGroupExtension_rightHom,
        FiniteEmbeddingProblem.pullbackFst_apply] using hs
    rw [hfst] at hmem
    dsimp only [eSec]
    rw [FiniteEmbeddingProblem.pullbackSnd_apply]
    exact hmem.symm
  have hfac_val : ∀ g h : AbsoluteGaloisGroup ℚ,
      ((GroupExtension.factorSet σ hσ1 X.inducesAction (g, h) : α.ker) : E) =
        eSec g * eSec h * (eSec (g * h))⁻¹ := by
    intro g h
    have hinl_eq := congrArg P.pullbackSnd
      (GroupExtension.inl_factorSet σ hσ1 X.inducesAction g h)
    have hinl_coe : ∀ n : α.ker,
        P.pullbackSnd (X.toGroupExtension.inl n) = (n : E) := fun n ↦ by
      change P.pullbackSnd (P.pullbackGroupExtension.inl n) = (n : E)
      rw [FiniteEmbeddingProblem.pullbackSnd_apply,
        FiniteEmbeddingProblem.pullbackGroupExtension_inl]
    simpa only [eSec, map_mul, map_inv, hinl_coe] using hinl_eq
  let eZ : Additive α.ker ≃+ KummerCoeff ℚ 2 := additiveEquivKummerCoeffTwo hcard
  have heZ : ∀ (g : AbsoluteGaloisGroup ℚ) (m : Additive α.ker), eZ (g • m) = g • eZ m := by
    intro g m
    have hsmul : g • m = m := by
      apply Additive.toMul.injective
      exact mulDistribMulAction_smul_eq_self_of_card_eq_two hcard g m.toMul
    rw [hsmul, mu2_smul_eq_self]
  let eZHom : Additive α.ker →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2 :=
    { toAddMonoidHom := eZ.toAddMonoidHom, map_smul' := heZ }
  let obs0 : H2 (AbsoluteGaloisGroup ℚ) (Additive α.ker) := X.contCohomologyClass
  let z0 := (GroupExtension.factorSet σ hσ1 X.inducesAction).toZ2
    (GroupExtension.continuous_factorSet hinl hσc hσ1 X.inducesAction)
  have hz0 : obs0 = H2pi (AbsoluteGaloisGroup ℚ) (Additive α.ker) z0 :=
    hclass.trans (FactorSet.contCohomologyClass_def _ _)
  let obsMu : H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) :=
    explicitCoeff2 (AbsoluteGaloisGroup ℚ) (Additive α.ker)
      eZHom continuous_of_discreteTopology obs0
  let zMu := cocyclesMap2 (AbsoluteGaloisGroup ℚ) (Additive α.ker)
    (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (ContinuousMonoidHom.id _)
    (↑eZHom : Additive α.ker →+ KummerCoeff ℚ 2) continuous_of_discreteTopology
    (fun g m ↦ eZHom.map_smul g m) z0
  have hzMu_apply : ∀ g h : AbsoluteGaloisGroup ℚ,
      (zMu : AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → KummerCoeff ℚ 2) (g, h) =
        eZ (Additive.ofMul (GroupExtension.factorSet σ hσ1 X.inducesAction (g, h))) := by
    intro g h
    have hc := cocyclesMap2_apply (AbsoluteGaloisGroup ℚ) (Additive α.ker)
      (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) (ContinuousMonoidHom.id _)
      (↑eZHom : Additive α.ker →+ KummerCoeff ℚ 2) continuous_of_discreteTopology
      (fun g m ↦ eZHom.map_smul g m) z0 g h
    have hidg : ContinuousMonoidHom.id (AbsoluteGaloisGroup ℚ) g = g := rfl
    have hidh : ContinuousMonoidHom.id (AbsoluteGaloisGroup ℚ) h = h := rfl
    rw [hidg, hidh] at hc
    have hz0_val : (z0 : AbsoluteGaloisGroup ℚ × AbsoluteGaloisGroup ℚ → Additive α.ker) (g, h) =
        Additive.ofMul (GroupExtension.factorSet σ hσ1 X.inducesAction (g, h)) :=
      congrFun (FactorSet.coe_toZ2 (GroupExtension.factorSet σ hσ1 X.inducesAction) _) (g, h)
    exact hc.trans (congrArg eZ hz0_val)
  have hstep1 : obsMu = H2pi (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2) zMu :=
    (congrArg (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (Additive α.ker)
      eZHom continuous_of_discreteTopology) hz0).trans
      (explicitCoeff2_mk (AbsoluteGaloisGroup ℚ) (Additive α.ker)
        eZHom continuous_of_discreteTopology z0)
  let b : Br ℚ := h2MuToBr 2 ℚ (muNRepH2Equiv 2 ℚ obsMu)
  have hlocal_zero : ∀ (F : Type) [Field F] [_root_.Algebra ℚ F],
      (∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
        (β_F : AbsoluteGaloisGroup F →* E),
        IsOpen (β_F.ker : Set (AbsoluteGaloisGroup F)) ∧
        ∀ g, α (β_F g) = π (absoluteGaloisGroupMap τ g)) →
      brBaseChange ℚ F b = 0 := by
    intro F _ _ ⟨τ, β_F, hβ_open, hβ_comp⟩
    have hbc := brBaseChange_h2MuToBr_muNRepH2Equiv 2 τ obsMu
    have h0 : explicitMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (AbsoluteGaloisGroup F) (KummerCoeff F 2)
        (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange 2 τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ) obsMu = 0 := by
      let φ : AbsoluteGaloisGroup F →ₜ* AbsoluteGaloisGroup ℚ := absoluteGaloisGroupMap τ
      have hβ_cont : Continuous β_F := β_F.continuous_of_isOpen_ker hβ_open
      let c : AbsoluteGaloisGroup F → α.ker := fun x ↦
        ⟨(β_F x)⁻¹ * eSec (φ x), by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hβ_comp x, heSec_α (φ x), inv_mul_cancel]⟩
      have hc_cont : Continuous c :=
        ((hβ_cont.inv).mul (heSec_cont.comp φ.continuous)).subtype_mk _
      let f : Additive α.ker →+ KummerCoeff F 2 :=
        (kummerCoeffBaseChange 2 τ).comp eZ.toAddMonoidHom
      let cb : AbsoluteGaloisGroup F → KummerCoeff F 2 := fun x ↦ f (Additive.ofMul (c x))
      have hcb_cont : Continuous cb :=
        (continuous_of_discreteTopology : Continuous f).comp (continuous_ofMul.comp hc_cont)
      refine (congrArg (explicitMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (AbsoluteGaloisGroup F) (KummerCoeff F 2) φ (kummerCoeffBaseChange 2 τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ)) hstep1).trans ?_
      refine (explicitMap2_mk (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
        (AbsoluteGaloisGroup F) (KummerCoeff F 2) φ (kummerCoeffBaseChange 2 τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ) zMu).trans ?_
      rw [H2pi_eq_zero_iff, mem_B2_iff']
      refine ⟨cb, hcb_cont, fun x y ↦ ?_⟩
      rw [mu2_smul_eq_self]
      have hker_eq : GroupExtension.factorSet σ hσ1 X.inducesAction (φ x, φ y) =
          c x * c y * (c (x * y))⁻¹ := by
        apply Subtype.ext
        rw [hfac_val (φ x) (φ y), Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        have hex : eSec (φ x) = β_F x * (c x : E) := by simp only [c, mul_inv_cancel_left]
        have hey : eSec (φ y) = β_F y * (c y : E) := by simp only [c, mul_inv_cancel_left]
        have hexy : eSec (φ x * φ y) = β_F x * β_F y * (c (x * y) : E) := by
          have h1 : eSec (φ (x * y)) = β_F (x * y) * (c (x * y) : E) := by
            simp only [c, mul_inv_cancel_left]
          rwa [map_mul φ, map_mul β_F] at h1
        rw [hex, hey, hexy]
        have hcx_cent : (c x : E) * β_F y = β_F y * (c x : E) := hcent _ (c x).2 _
        have hprod_mem : (c x * c y * (c (x * y))⁻¹ : α.ker).1 ∈ α.ker :=
          (c x * c y * (c (x * y))⁻¹).2
        have hprod_cent : ((c x : E) * c y * (c (x * y) : E)⁻¹) * (β_F x * β_F y)⁻¹ =
            (β_F x * β_F y)⁻¹ * ((c x : E) * c y * (c (x * y) : E)⁻¹) :=
          hcent _ hprod_mem _
        calc
          (β_F x * (c x : E)) * (β_F y * (c y : E)) *
              (β_F x * β_F y * (c (x * y) : E))⁻¹
            = (β_F x * ((c x : E) * β_F y) * (c y : E)) *
                ((c (x * y) : E)⁻¹ * (β_F x * β_F y)⁻¹) := by group
          _ = (β_F x * β_F y) * (((c x : E) * c y * (c (x * y) : E)⁻¹) *
                (β_F x * β_F y)⁻¹) := by rw [hcx_cent]; group
          _ = (β_F x * β_F y) * ((β_F x * β_F y)⁻¹ *
                ((c x : E) * c y * (c (x * y) : E)⁻¹)) := by rw [hprod_cent]
          _ = (c x : E) * c y * (c (x * y) : E)⁻¹ := by group
      have hrhs : ((cocyclesMap2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
            (AbsoluteGaloisGroup F) (KummerCoeff F 2) φ (kummerCoeffBaseChange 2 τ)
            continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ) zMu) :
            AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → KummerCoeff F 2) (x, y) =
          f (Additive.ofMul (GroupExtension.factorSet σ hσ1 X.inducesAction (φ x, φ y))) := by
        rw [cocyclesMap2_apply, hzMu_apply]
        rfl
      rw [hrhs, hker_eq]
      exact addMonoidHom_ofMul_mul_mul_inv f (c x) (c (x * y)) (c y)
    have h0' : h2MuToBr 2 F (muNRepH2Equiv 2 F 0) = 0 := by
      have hm0 : (muNRepH2Equiv 2 F).toAddMonoidHom 0 = 0 := map_zero _
      exact (congrArg (h2MuToBr 2 F) hm0).trans (map_zero (h2MuToBr 2 F))
    exact hbc.trans ((congrArg (fun t ↦ h2MuToBr 2 F (muNRepH2Equiv 2 F t)) h0).trans h0')
  have hb_zero : b = 0 := brauer_eq_zero_of_forall_ne_one_place b v_aux
    (fun w ↦ hlocal_zero (InfinitePlace.Completion w) (h_inf w))
    (fun v hv ↦ hlocal_zero (v.adicCompletion ℚ) (h_fin v hv))
  have h0Q : h2MuToBr 2 ℚ (muNRepH2Equiv 2 ℚ 0) = 0 := by
    have hm0 : (muNRepH2Equiv 2 ℚ).toAddMonoidHom 0 = 0 := map_zero _
    exact (congrArg (h2MuToBr 2 ℚ) hm0).trans (map_zero (h2MuToBr 2 ℚ))
  have hobsMu_zero : obsMu = 0 :=
    (muNRepH2Equiv 2 ℚ).injective <|
      h2MuToBr_injective 2 ℚ (by norm_num : IsUnit (2 : ℚ)) <|
        hb_zero.trans h0Q.symm
  have hobs0_zero : X.contCohomologyClass = 0 := by
    let coeffEqv := explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (Additive α.ker)
      eZ continuous_of_discreteTopology continuous_of_discreteTopology heZ
    apply coeffEqv.injective
    have happ := explicitCoeff2Equiv_apply (AbsoluteGaloisGroup ℚ) (Additive α.ker)
      eZ continuous_of_discreteTopology continuous_of_discreteTopology heZ obs0
    have hzero_eqv : coeffEqv.toAddMonoidHom 0 = 0 := map_zero _
    exact (happ.trans hobsMu_zero).trans hzero_eqv.symm
  have hsplit : ∃ s : X.toGroupExtension.Splitting, Continuous ⇑s :=
    (X.toGroupExtension.exists_splitting_continuous_iff_contCohomologyClass_eq_zero
      X.continuous_inl X.continuous_rightHom X.inducesAction).mpr
      ((ProfiniteGroupExtension.contCohomologyClass_def X).symm.trans hobs0_zero)
  obtain ⟨β, hβ⟩ := P.exists_splitting_iff_hasSolution.mp hsplit
  exact ⟨β, hβ.isOpen_ker, hβ.comp_eq⟩

/-- Cutting out the Galois extension `L / ℚ` inside `SeparableClosure ℚ` from a surjective global
lift `β : AbsoluteGaloisGroup ℚ →* E` over `K / ℚ`. -/
theorem exists_isGalois_extension_of_surjective_solution
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (β : AbsoluteGaloisGroup ℚ →* E)
    (hβ_open : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)))
    (hβ_surj : Function.Surjective β)
    (hβ_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β g) = eQ (g.restrictNormal K)) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (eE : (L ≃ₐ[ℚ] L) ≃* E),
      K ≤ L ∧
      (∀ g : AbsoluteGaloisGroup ℚ, eE (g.restrictNormal L) = β g) ∧
      (∀ σ : L ≃ₐ[ℚ] L, ∀ x : K,
        ∃ hx : (x : SeparableClosure ℚ) ∈ L,
          ((eQ.symm (α (eE σ)) x : K) : SeparableClosure ℚ) =
            (σ ⟨(x : SeparableClosure ℚ), hx⟩ : SeparableClosure ℚ)) := by
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) := ⟨⟨β.ker, hβ_open⟩, MonoidHom.normal_ker β⟩
  let L : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ V
  have : FiniteDimensional ℚ L := finiteDimensional_classField V
  have : IsGalois ℚ L := isGalois_classField V
  have hle_fix : V.toSubgroup ≤ K.fixingSubgroup := by
    intro g hg
    have hβg : β g = 1 := hg
    have heQ : eQ (g.restrictNormal K) = 1 := by
      rw [← hβ_comp g, hβg, map_one]
    have hres : g.restrictNormal K = 1 := eQ.injective (heQ.trans (map_one eQ).symm)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hcomm := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
    rw [hres, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  have hKL : K ≤ L := by
    have hfixL : L.fixingSubgroup = V.toSubgroup := fixingSubgroup_classField V
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,
      ← InfiniteGalois.fixedField_fixingSubgroup L, hfixL]
    exact fun x hx ⟨g, hg⟩ ↦ hx ⟨g, hle_fix hg⟩
  have hfix : L.fixingSubgroup = β.ker := fixingSubgroup_classField V
  let e1 : (L ≃ₐ[ℚ] L) ≃* AbsoluteGaloisGroup ℚ ⧸ L.fixingSubgroup :=
    (quotientFixingSubgroupEquiv ℚ (SeparableClosure ℚ) L).toMulEquiv.symm
  let e2 : AbsoluteGaloisGroup ℚ ⧸ L.fixingSubgroup ≃* AbsoluteGaloisGroup ℚ ⧸ β.ker :=
    QuotientGroup.quotientMulEquivOfEq hfix
  let e3 : AbsoluteGaloisGroup ℚ ⧸ β.ker ≃* E :=
    QuotientGroup.quotientKerEquivOfSurjective β hβ_surj
  let eE : (L ≃ₐ[ℚ] L) ≃* E := (e1.trans e2).trans e3
  have heE_apply : ∀ g : AbsoluteGaloisGroup ℚ, eE (g.restrictNormal L) = β g := by
    intro g
    have h1 : e1 (g.restrictNormal L) = QuotientGroup.mk g := by
      apply (quotientFixingSubgroupEquiv ℚ (SeparableClosure ℚ) L).toMulEquiv.injective
      rw [MulEquiv.apply_symm_apply]
      exact (quotientFixingSubgroupEquiv_mk g).symm
    dsimp only [eE, MulEquiv.trans_apply]
    rw [h1]
    rfl
  refine ⟨L, inferInstance, inferInstance, eE, hKL, heE_apply, ?_⟩
  intro σ x
  refine ⟨hKL x.2, ?_⟩
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ)
    (E := SeparableClosure ℚ) (K₁ := L) σ
  change ((eQ.symm (α (eE (g.restrictNormal L))) x : K) : SeparableClosure ℚ) =
    (g.restrictNormal L ⟨(x : SeparableClosure ℚ), hKL x.2⟩ : SeparableClosure ℚ)
  rw [heE_apply, hβ_comp, MulEquiv.symm_apply_apply]
  have hcomm1 := AlgEquiv.restrictNormal_commutes g K x
  have hcomm2 := AlgEquiv.restrictNormal_commutes g L ⟨(x : SeparableClosure ℚ), hKL x.2⟩
  exact hcomm1.trans hcomm2.symm

/-- **Global Frattini central `C₂` Galois realization theorem over `ℚ` (with 1 auxiliary place).**
Combining `exists_central_two_solution_of_forall_ne_one_place` with Frattini nongeneration
(`∀ H : Subgroup E, H.map α = ⊤ → H = ⊤`, e.g. `α.ker ≤ frattini E`) produces a
surjective global lift `β : AbsoluteGaloisGroup ℚ →* E` and a finite Galois extension `L / ℚ`
with `K ≤ L` and `(L ≃ₐ[ℚ] L) ≃* E` compatible with `α` and `eQ`. -/
theorem exists_isGalois_central_two_extension_of_forall_ne_one_place
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (hcent : ∀ z ∈ α.ker, ∀ e : E, z * e = e * z)
    (hcard : Nat.card α.ker = 2)
    (hfrat : ∀ H : Subgroup E, H.map α = ⊤ → H = ⊤)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (v_aux : HeightOneSpectrum (𝓞 ℚ))
    (h_inf : ∀ w : InfinitePlace ℚ,
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w))
        (β_w : AbsoluteGaloisGroup (InfinitePlace.Completion w) →* E),
        IsOpen (β_w.ker : Set (AbsoluteGaloisGroup (InfinitePlace.Completion w))) ∧
        ∀ g, α (β_w g) = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K))
    (h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
        (β_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* E),
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
        ∀ g, α (β_v g) = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K)) :
    ∃ (β : AbsoluteGaloisGroup ℚ →* E) (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (eE : (L ≃ₐ[ℚ] L) ≃* E),
      IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)) ∧
      Function.Surjective β ∧
      K ≤ L ∧
      (∀ g : AbsoluteGaloisGroup ℚ, eE (g.restrictNormal L) = β g) ∧
      (∀ σ : L ≃ₐ[ℚ] L, ∀ x : K,
        ∃ hx : (x : SeparableClosure ℚ) ∈ L,
          ((eQ.symm (α (eE σ)) x : K) : SeparableClosure ℚ) =
            (σ ⟨(x : SeparableClosure ℚ), hx⟩ : SeparableClosure ℚ)) := by
  let resK : AbsoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  let π : AbsoluteGaloisGroup ℚ →* Q := eQ.toMonoidHom.comp resK
  have hresK_surj : Function.Surjective resK :=
    AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ)
  have hπ_surj : Function.Surjective π := eQ.surjective.comp hresK_surj
  have hπ_ker : π.ker = K.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    change eQ (g.restrictNormal K) = 1 ↔ ∀ x ∈ K, g x = x
    rw [map_eq_one_iff _ eQ.injective]
    refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
    · have hcomm := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
      rw [h, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    · apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g K x).trans (h x.1 x.2)
  have hπ_open : IsOpen (π.ker : Set (AbsoluteGaloisGroup ℚ)) := by
    rw [hπ_ker]
    exact K.fixingSubgroup_isOpen
  obtain ⟨β, hβ_open, hβ_comp⟩ := exists_central_two_solution_of_forall_ne_one_place
    α hα hcent hcard π hπ_open hπ_surj v_aux h_inf h_fin
  have hmap_top : β.range.map α = ⊤ := by
    rw [← MonoidHom.range_comp, hβ_comp, MonoidHom.range_eq_top]
    exact hπ_surj
  have hβ_surj : Function.Surjective β := MonoidHom.range_eq_top.mp (hfrat β.range hmap_top)
  obtain ⟨L, hL_fin, hL_gal, eE, hKL, heE_β, heE_comp⟩ :=
    exists_isGalois_extension_of_surjective_solution α K eQ β hβ_open hβ_surj
      (fun g ↦ DFunLike.congr_fun hβ_comp g)
  exact ⟨β, L, hL_fin, hL_gal, eE, hβ_open, hβ_surj, hKL, heE_β, heE_comp⟩

end Algebra.SchacherSonnProof

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.Algebra.SchacherSonnProof

export _root_.Algebra.SchacherSonnProof
  (exists_unique_ne_one_of_card_eq_two
   subgroup_eq_top_of_ker_le_frattini
   exists_central_two_solution_of_forall_ne_one_place
   exists_isGalois_extension_of_surjective_solution
   exists_isGalois_central_two_extension_of_forall_ne_one_place)

end TauCeti.Algebra.SchacherSonnProof
