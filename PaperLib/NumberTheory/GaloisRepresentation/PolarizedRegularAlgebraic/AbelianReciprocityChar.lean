/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AbelianAvatar
public import PaperLib.NumberTheory.Chebotarev.Representation
public import TauCeti.NumberTheory.NumberField.Frobenius

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal

/-!
# Profinite Ray-Class Reciprocity Character and CM Polarization

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`AbelianAvatar`, `Chebotarev.Representation`, and `TauCeti`'s ray-class field theory, this module
constructs the continuous $\mathcal{O}_L^\times$-valued Galois reciprocity character
$\chi_L : G_E \to L^\times$ across the inverse limit of ray class fields modulo
$\mathfrak{f}(\omega) \cdot (\ell)^{k_m}$, proves CM conjugate-self-duality via Chebotarev
density, unramified Frobenius matching away from $S \cup \{v \mid \ell\}$, finite-image
factorization when $a = 0$, and level-$m$ ray-class Artin reciprocity congruence against the
idelic avatar $\psi_\ell$ (following J.-P. Serre (1968), Ch. II).

## Source correspondence (`AbelianReciprocityChar.tex`, `\label{sec:pra-arc-overview}`)

- `\label{def:pra-arc-power-modulus}`: `powerModulus`, `dvd_powerModulus`, `powerModulus_mono`,
  `le_exponent_powerModulus`, `notMem_support_powerModulus`.
- `\label{thm:pra-arc-tower-character}`: `exists_rayClass_tower_reciprocity_character`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators ComplexOrder MatrixGroups NumberField nonZeroDivisors
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

section RayClassTowerCharacter

private def ringOfIntegersMapAlgHom {E K₁ K₂ : Type*} [Field E] [Field K₁] [Field K₂]
    [Algebra E K₁] [Algebra E K₂] (f : K₁ →ₐ[E] K₂) : 𝓞 K₁ →ₐ[𝓞 E] 𝓞 K₂ where
  toFun x := ⟨f x.1, x.2.map f⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  commutes' r := Subtype.ext (f.commutes (r : E))

private lemma under_comap_ringOfIntegers {E K₁ K₂ : Type*} [Field E] [Field K₁] [Field K₂]
    [Algebra E K₁] [Algebra E K₂] (f : K₁ →ₐ[E] K₂) (Q : Ideal (𝓞 K₂)) (p : Ideal (𝓞 E))
    [Q.LiesOver p] : (Q.comap (ringOfIntegersMapAlgHom f).toRingHom).under (𝓞 E) = p := by
  ext r
  change r ∈ Q.comap ((ringOfIntegersMapAlgHom f).toRingHom.comp (algebraMap (𝓞 E) _)) ↔ r ∈ p
  have hc : (ringOfIntegersMapAlgHom f).toRingHom.comp (algebraMap (𝓞 E) (𝓞 K₁)) =
      algebraMap (𝓞 E) (𝓞 K₂) := RingHom.ext fun _ ↦ Subtype.ext (f.commutes _)
  rw [hc]
  exact Ideal.mem_comap.trans
    (Iff.of_eq (congrArg (r ∈ ·) (Ideal.LiesOver.over (P := Q) (p := p)).symm))


/-- Prime-power thickened modulus $\mathfrak{f} \cdot (\ell)^k$ for ray-class towers. -/
@[expose]
def powerModulus {E : Type*} [Field E] [NumberField E] (𝔣 : Modulus E)
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) : Modulus E where
  finitePart := 𝔣.finitePart * (Ideal.span {(ℓ : 𝓞 E)}) ^ k
  finitePart_ne_bot := mul_ne_zero 𝔣.finitePart_ne_bot
    (pow_ne_zero k (by
      rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
  infinitePart := 𝔣.infinitePart

/-- Thickening by $\ell^0$ leaves a modulus unchanged. -/
@[simp]
theorem powerModulus_zero {E : Type*} [Field E] [NumberField E] (𝔣 : Modulus E)
    (ℓ : ℕ) [Fact ℓ.Prime] : powerModulus 𝔣 ℓ 0 = 𝔣 := by
  cases 𝔣
  simp [powerModulus]

/-- Base modulus divides `powerModulus 𝔣 ℓ k`. -/
theorem dvd_powerModulus {E : Type*} [Field E] [NumberField E] (𝔣 : Modulus E)
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) : 𝔣 ∣ powerModulus 𝔣 ℓ k :=
  Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.rfl⟩

/-- Monotonicity of `powerModulus 𝔣 ℓ k` in the exponent $k$. -/
theorem powerModulus_mono {E : Type*} [Field E] [NumberField E] (𝔣 : Modulus E)
    (ℓ : ℕ) [Fact ℓ.Prime] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    powerModulus 𝔣 ℓ k₁ ∣ powerModulus 𝔣 ℓ k₂ :=
  Modulus.dvd_iff.mpr ⟨mul_dvd_mul_left _ (pow_dvd_pow _ hk), Finset.Subset.rfl⟩

/-- Exponent bound $k \le v_\iota(\mathfrak{f} \cdot (\ell)^k)$ at primes above $\ell$. -/
theorem le_exponent_powerModulus {E : Type*} [Field E] [NumberField E] (𝔣 : Modulus E)
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* PadicAlgCl ℓ) (k : ℕ) :
    k ≤ (powerModulus 𝔣 ℓ k).exponent (placeAboveOfEmbedding ℓ ι) := by
  rw [← (powerModulus 𝔣 ℓ k).pow_dvd_finitePart_iff_le_exponent]
  have hdvd1 : (placeAboveOfEmbedding ℓ ι).asIdeal ∣ Ideal.span {(ℓ : 𝓞 E)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (prime_mem_placeAboveOfEmbedding ℓ ι)))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd1 k) _

/-- Primes outside $\mathrm{supp}(\mathfrak{f})$ and prime to $\ell$ stay outside
$\mathrm{supp}(\mathfrak{f}\cdot(\ell)^k)$. -/
theorem notMem_support_powerModulus {E : Type*} [Field E] [NumberField E] {𝔣 : Modulus E}
    (ℓ : ℕ) [Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 E)} (hw𝔣 : w ∉ 𝔣.support)
    (hwℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (k : ℕ) : w ∉ (powerModulus 𝔣 ℓ k).support := by
  rw [Modulus.mem_support_iff] at hw𝔣 ⊢
  intro hdvd
  rcases w.isPrime.mul_le.mp (Ideal.le_of_dvd hdvd) with h1 | h2
  · exact hw𝔣 (Ideal.dvd_iff_le.mpr h1)
  · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff] at h2
    exact hwℓ (w.isPrime.mem_of_pow_mem k h2)

private lemma satake_conjSelfDual_fin_one {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ}
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    {w : HeightOneSpectrum (𝓞 E)} (hwS : w ∉ S) (hwcS : AutomorphicForm.conjPrime E w ∉ S) :
    α (AutomorphicForm.conjPrime E w) 0 = (α w 0)⁻¹ := by
  have hpoly := congrArg (fun p : ℂ[X] ↦ p.coeff 1) (hcsd w hwS hwcS)
  simp only [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one, sub_eq_add_neg,
    coeff_add, coeff_one, one_ne_zero, ↓reduceIte, zero_add, coeff_neg, coeff_C_mul, coeff_X_one,
    mul_one, neg_inj] at hpoly
  exact Units.ext hpoly



/-- Canonical $E$-algebra embedding of the ray class field $E_{\mathfrak{m}}$
into $\overline{E}$. -/
@[expose]
def rayClassEmbedding {E : Type} [Field E] [NumberField E] (𝔪 : Modulus E) :
    rayClassField 𝔪 →ₐ[E] AlgebraicClosure E :=
  (IsScalarTower.toAlgHom E (SeparableClosure E) (AlgebraicClosure E)).comp (rayClassField 𝔪).val

/-- Ray-class Artin reciprocity compatibility at $\mathfrak{m}$: restriction of $\sigma \in G_E$
to $E_{\mathfrak{m}}$ equals the idele-class Artin symbol $\mathrm{Art}_{E_{\mathfrak{m}}/E}(c)$. -/
@[expose]
def IsRayClassArtinCompat {E : Type} [Field E] [NumberField E] (𝔪 : Modulus E)
    (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E) : Prop :=
  (rayClassEmbedding 𝔪).restrictNormalHom σ = ideleClassArtinMap E (rayClassField 𝔪) c

/-- **Profinite Ray-Class Tower Reciprocity Character**: constructs the continuous
$\mathcal{O}_L^\times$-valued Galois character $\chi_L : G_E \to L^\times$ with CM polarization,
finite-image factorization for $a = 0$, unramified Frobenius eigenvalues matching $\alpha$, and
level-$m$ Artin reciprocity congruence against the idelic avatar $\psi_\ell$. -/
@[instance_reducible]
private def commGroup_rayClassField_gal {E : Type} [Field E] [NumberField E] (𝔪 : Modulus E) :
    CommGroup Gal(rayClassField 𝔪 / E) :=
  { (inferInstance : Group Gal(rayClassField 𝔪 / E)) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective a
      obtain ⟨y, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective b
      rw [← map_mul, mul_comm, map_mul] }

private lemma rayClass_artin_restrict_compat {E : Type} [Field E] [NumberField E]
    {𝔪₁ 𝔪₂ : Modulus E} (hdvd : 𝔪₁ ∣ 𝔪₂) (c : IdeleClassGroup (𝓞 E) E)
    (σ : Field.absoluteGaloisGroup E)
    (hc : (rayClassEmbedding 𝔪₂).restrictNormalHom σ = ideleClassArtinMap E (rayClassField 𝔪₂) c) :
    (rayClassEmbedding 𝔪₁).restrictNormalHom σ = ideleClassArtinMap E (rayClassField 𝔪₁) c := by
  let fInc : rayClassField 𝔪₁ →ₐ[E] rayClassField 𝔪₂ :=
    IntermediateField.inclusion (rayClassField_mono hdvd)
  have hres_eq : (rayClassEmbedding 𝔪₁).restrictNormalHom σ =
      fInc.restrictNormalHom ((rayClassEmbedding 𝔪₂).restrictNormalHom σ) := AlgEquiv.ext fun y ↦
    (rayClassEmbedding 𝔪₁).injective <| by
      let σ' : Gal(AlgebraicClosure E / E) := σ
      have h1 := (rayClassEmbedding 𝔪₁).restrictNormalHom_commutes σ' y
      have h2 := fInc.restrictNormalHom_commutes ((rayClassEmbedding 𝔪₂).restrictNormalHom σ') y
      have h3 := (rayClassEmbedding 𝔪₂).restrictNormalHom_commutes σ' (fInc y)
      exact h1.trans (h3.symm.trans (congrArg (rayClassEmbedding 𝔪₂) h2.symm))
  rw [hres_eq, hc]
  let _ : CommGroup Gal(rayClassField 𝔪₁ / E) := commGroup_rayClassField_gal 𝔪₁
  apply (Group.Abelianization.equivOfComm (H := Gal(rayClassField 𝔪₁ / E))).injective
  change Group.Abelianization.of _ = Group.Abelianization.of _
  have hmap := Group.Abelianization.map_of fInc.restrictNormalHom
    (ideleClassArtinMap E (rayClassField 𝔪₂) c)
  rw [← hmap, of_ideleClassArtinMap E _ (rayClassField 𝔪₂).val,
    of_ideleClassArtinMap E _ ((rayClassField 𝔪₂).val.comp fInc)]
  have hcomp := DFunLike.congr_fun
    (globalArtinMap_comp E (rayClassField 𝔪₂) fInc (rayClassField 𝔪₂).val) (Additive.ofMul c)
  simpa only [AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, Function.comp_apply,
    toMul_ofMul] using congrArg Additive.toMul hcomp

private lemma exists_profinite_unitFiltration_char
    {E : Type} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (𝔪 : ℕ → Modulus E)
    (χ_m : ∀ m : ℕ, Field.absoluteGaloisGroup E →*
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      (unitFiltration L 0) ⧸ (unitFiltration L m).subgroupOf (unitFiltration L 0))
    (hχ_compat : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : Field.absoluteGaloisGroup E),
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      QuotientGroup.map ((unitFiltration L m₂).subgroupOf (unitFiltration L 0))
        ((unitFiltration L m₁).subgroupOf (unitFiltration L 0)) (MonoidHom.id _)
        (fun _ hx ↦ Subgroup.mem_comap.mpr (unitFiltration_antitone hm hx)) (χ_m m₂ σ) =
        χ_m m₁ σ)
    (hχ_triv : ∀ (m : ℕ) (σ : Field.absoluteGaloisGroup E),
      (rayClassEmbedding (𝔪 m)).restrictNormalHom σ = 1 → χ_m m σ = 1) :
    ∃ χ_L : Field.absoluteGaloisGroup E →* Lˣ,
      Continuous χ_L ∧
      (∀ σ : Field.absoluteGaloisGroup E, ‖((χ_L σ : L) : PadicAlgCl ℓ)‖ = 1) ∧
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      (∀ (m : ℕ) (σ : Field.absoluteGaloisGroup E),
        ∃ h0 : χ_L σ ∈ unitFiltration L 0,
          QuotientGroup.mk' ((unitFiltration L m).subgroupOf (unitFiltration L 0))
            ⟨χ_L σ, h0⟩ = χ_m m σ) := by
  classical
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let U0 := unitFiltration L 0
  let N : ℕ → Subgroup U0 := fun m ↦ (unitFiltration L m).subgroupOf U0
  let π_q : ∀ m : ℕ, U0 →* (U0 ⧸ N m) := fun m ↦ QuotientGroup.mk' (N m)
  let proj : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (U0 ⧸ N m₂) →* (U0 ⧸ N m₁) := fun {m₁ m₂} hm ↦
    QuotientGroup.map (N m₂) (N m₁) (MonoidHom.id U0) fun x hx ↦
      Subgroup.mem_comap.mpr (unitFiltration_antitone hm hx)
  have _ : CompactSpace U0 := isCompact_iff_compactSpace.mp (isCompact_unitFiltration 0)
  have hex_lim : ∀ σ : Field.absoluteGaloisGroup E,
      ∃! u : U0, ∀ m : ℕ, π_q m u = χ_m m σ := fun σ ↦ by
    let C : ℕ → Set U0 := fun m ↦ (π_q m) ⁻¹' {χ_m m σ}
    have hC_anti : ∀ m : ℕ, C (m + 1) ⊆ C m := fun m u hu ↦ by
      change π_q m u = χ_m m σ
      have h1 : proj (Nat.le_succ m) (π_q (m + 1) u) = π_q m u := rfl
      rw [← h1, show π_q (m + 1) u = χ_m (m + 1) σ from hu, hχ_compat (Nat.le_succ m) σ]
    have hC_ne : ∀ m : ℕ, (C m).Nonempty := fun m ↦ by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (χ_m m σ)
      exact ⟨u, hu⟩
    have hC_closed : ∀ m : ℕ, IsClosed (C m) := fun m ↦ by
      obtain ⟨u₀, hu₀⟩ := hC_ne m
      have heq : C m = ((u₀ * ·) '' (N m : Set U0)) := by
        ext u; constructor
        · intro hu
          have hmem : u₀⁻¹ * u ∈ N m := QuotientGroup.eq.mp (hu₀.trans hu.symm)
          exact ⟨u₀⁻¹ * u, hmem, mul_inv_cancel_left u₀ u⟩
        · rintro ⟨n, hn, rfl⟩
          change π_q m (u₀ * n) = χ_m m σ
          rw [map_mul, show π_q m n = 1 from (QuotientGroup.eq_one_iff n).mpr hn]
          exact (mul_one (π_q m u₀)).trans hu₀
      have hNm_closed : IsClosed (N m : Set U0) :=
        ((unitFiltration L m).isClosed_of_isOpen (isOpen_unitFiltration m)).preimage
          continuous_subtype_val
      rw [heq]
      exact (Homeomorph.mulLeft u₀).isClosedMap _ hNm_closed
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      hC_anti hC_ne (IsCompact.of_isClosed_subset isCompact_univ (hC_closed 0) (Set.subset_univ _))
      hC_closed
    refine ⟨u, fun m ↦ Set.mem_iInter.mp hu m, fun u' hu' ↦ ?_⟩
    have hdiff : u⁻¹ * u' ∈ ⨅ m : ℕ, N m := Subgroup.mem_iInf.mpr fun m ↦
      (QuotientGroup.eq_one_iff _).mp (by
        change π_q m (u⁻¹ * u') = 1
        rw [map_mul, map_inv, Set.mem_iInter.mp hu m, hu' m, inv_mul_cancel])
    have h1 : ((u⁻¹ * u' : U0) : Lˣ) ∈ ⨅ m : ℕ, unitFiltration L m :=
      Subgroup.mem_iInf.mpr fun m ↦ Subgroup.mem_iInf.mp hdiff m
    rw [iInf_unitFiltration, Subgroup.mem_bot] at h1
    exact (inv_mul_eq_one.mp (Subtype.ext h1)).symm
  let χ₀_fun : Field.absoluteGaloisGroup E → U0 := fun σ ↦ (hex_lim σ).choose
  have hχ₀_proj : ∀ (σ : Field.absoluteGaloisGroup E) (m : ℕ), π_q m (χ₀_fun σ) = χ_m m σ :=
    fun σ m ↦ (hex_lim σ).choose_spec.1 m
  let χ₀ : Field.absoluteGaloisGroup E →* U0 :=
    { toFun := χ₀_fun
      map_one' := ((hex_lim 1).choose_spec.2 1 fun m ↦ by rw [map_one, map_one]).symm
      map_mul' := fun σ₁ σ₂ ↦ ((hex_lim (σ₁ * σ₂)).choose_spec.2 (χ₀_fun σ₁ * χ₀_fun σ₂) fun m ↦ by
        rw [map_mul, hχ₀_proj, hχ₀_proj, map_mul]).symm }
  let χ_L : Field.absoluteGaloisGroup E →* Lˣ := U0.subtype.comp χ₀
  have hχ_cont : @Continuous _ Lˣ _
      (@Units.instTopologicalSpaceUnits L instTopologicalSpaceSubtype _) χ_L := by
    have hcont_alg : @Continuous _ Lˣ _
        (@Units.instTopologicalSpaceUnits L (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L) _)
        χ_L := by
      refine continuous_of_continuousAt_one χ_L fun V hV ↦ ?_
      rw [map_one] at hV
      obtain ⟨m, -, hmV⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hV
      let ι_m := rayClassEmbedding (𝔪 m)
      let F_m := ι_m.fieldRange
      let f_lin : rayClassField (𝔪 m) →ₗ[E] F_m :=
        { toFun := fun x ↦ ⟨ι_m x, ⟨x, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c x ↦ Subtype.ext (by
            change ι_m (c • x) = c • ι_m x
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]) }
      have _ : FiniteDimensional E F_m :=
        Module.Finite.of_surjective f_lin fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
      have hopen_fix : IsOpen (F_m.fixingSubgroup : Set Gal(AlgebraicClosure E / E)) :=
        F_m.fixingSubgroup_isOpen
      refine Filter.mem_map.mpr (Filter.mem_of_superset (hopen_fix.mem_nhds (one_mem _))
        fun σ hσ ↦ hmV ?_)
      have hres1 : ι_m.restrictNormalHom σ = 1 := AlgEquiv.ext fun y ↦ ι_m.injective <|
        (ι_m.restrictNormalHom_commutes σ y).trans
          ((IntermediateField.mem_fixingSubgroup_iff F_m σ).mp hσ (ι_m y) ⟨y, rfl⟩)
      have hπ1 : π_q m (χ₀ σ) = 1 := (hχ₀_proj σ m).trans (hχ_triv m σ hres1)
      exact (QuotientGroup.eq_one_iff (χ₀ σ)).mp hπ1
    rw [algebraicExtensionTopology_eq_subtype ℓ L] at hcont_alg
    exact hcont_alg
  exact ⟨χ_L, hχ_cont, fun σ ↦ (norm_eq_one_iff_mem_unitFiltration_zero ℓ L (χ_L σ)).mp (χ₀ σ).2,
    fun m σ ↦ ⟨(χ₀ σ).2, hχ₀_proj σ m⟩⟩

private lemma exists_profinite_rayClass_char
    {E : Type} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (𝔣 : Modulus E)
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo 𝔣 →* Mˣ)
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_int :
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      ∀ c : IdeleClassGroup (𝓞 E) E, ψ_ℓ c ∈ unitFiltration L 0)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E) (hz : z ∈ ideleCongrOneSubgroup 𝔣),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0)) :
    let L := avatarCoeffField ℓ M i_ℓ
    ∃ (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* Lˣ),
      Continuous χ_L ∧
      (∀ σ : Field.absoluteGaloisGroup E, ‖((χ_L σ : L) : PadicAlgCl ℓ)‖ = 1) ∧
      (∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
        IsRayClassArtinCompat (powerModulus 𝔣 ℓ (kSeq m)) c σ →
        let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
        let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
        let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
        χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m) := by
  classical
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let wOf : (E →+* AlgebraicClosure ℚ) → HeightOneSpectrum (𝓞 E) :=
    fun σ₀ ↦ placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)
  let κOf : ∀ σ₀ : E →+* AlgebraicClosure ℚ, (wOf σ₀).adicCompletion E →+* L :=
    fun σ₀ ↦ completionHomToCoeffField ℓ L (i_ℓ.comp σ₀)
      (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)
  let U0 := unitFiltration L 0
  let ψ₀ : IdeleClassGroup (𝓞 E) E →* U0 := ψ_ℓ.codRestrict U0 hψ_int
  let N : ℕ → Subgroup U0 := fun m ↦ (unitFiltration L m).subgroupOf U0
  let π_q : ∀ m : ℕ, U0 →* (U0 ⧸ N m) := fun m ↦ QuotientGroup.mk' (N m)
  have hex_k : ∀ m : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      raySubgroup (powerModulus 𝔣 ℓ k) ≤ ((π_q m).comp ψ₀).ker := fun m ↦ by
    have hopen_Um : IsOpen (unitFiltration L m : Set Lˣ) := isOpen_unitFiltration m
    have hbasis : ∀ σ₀ : E →+* AlgebraicClosure ℚ,
        ∃ k : ℕ, ∀ u ∈ unitFiltration ((wOf σ₀).adicCompletion E) k,
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0) ∈ unitFiltration L m := by
      intro σ₀
      have _ : Finite (𝓞 E ⧸ (wOf σ₀).asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient (wOf σ₀).ne_bot
      have hcont_κ : @Continuous _ L _ (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
          (κOf σ₀) := by
        rw [algebraicExtensionTopology_eq_subtype ℓ L]
        exact continuous_completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) _
      have hcont_term : Continuous (fun u : ((wOf σ₀).adicCompletion E)ˣ ↦
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0)) :=
        (continuous_zpow _).comp (Continuous.units_map _ hcont_κ)
      have hnhds : (fun u : ((wOf σ₀).adicCompletion E)ˣ ↦
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0)) ⁻¹'
            (unitFiltration L m : Set Lˣ) ∈ 𝓝 1 :=
        hcont_term.continuousAt (by simpa using hopen_Um.mem_nhds (one_mem _))
      obtain ⟨k, -, hk⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hnhds
      exact ⟨k, fun u hu ↦ hk hu⟩
    choose kOf hkOf using hbasis
    let k := max 1 (Finset.univ.sup kOf)
    refine ⟨k, le_max_left _ _, ?_⟩
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_raySubgroup_iff.mp hc
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    change ψ_ℓ z ∈ unitFiltration L m
    have hz𝔣 : z ∈ ideleCongruenceSubgroup 𝔣 :=
      ideleCongruenceSubgroup_antitone (dvd_powerModulus 𝔣 ℓ k) hz
    have hz1 : z ∈ ideleCongrOneSubgroup 𝔣 :=
      ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔣 hz𝔣
    rw [hψ_congr z hz1]
    have hI1 : (⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz1⟩ : idealsPrimeTo 𝔣) = 1 := by
      apply Subtype.ext; dsimp only [OneMemClass.coe_one]
      rw [toFractionalIdeal_toFiniteIdele_eq_one_iff]
      exact fun v ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz𝔣 v
    rw [hI1, map_one, map_one, one_mul]
    refine Subgroup.prod_mem _ fun σ₀ _ ↦ hkOf σ₀ _ ?_
    have hk_le : kOf σ₀ ≤ (powerModulus 𝔣 ℓ k).exponent (wOf σ₀) :=
      (Finset.le_sup (Finset.mem_univ σ₀)).trans
        ((le_max_right 1 _).trans (le_exponent_powerModulus 𝔣 ℓ (i_ℓ.comp σ₀) k))
    exact unitFiltration_antitone hk_le
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hz (wOf σ₀))
  choose kRaw _ hkRaw_ker using hex_k
  let kSeq : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup kRaw
  have hkSeq_ge : ∀ m : ℕ, kRaw m ≤ kSeq m := fun m ↦
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hkSeq_mono : Monotone kSeq := fun m₁ m₂ hm ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hm 1))
  let 𝔪 : ℕ → Modulus E := fun m ↦ powerModulus 𝔣 ℓ (kSeq m)
  have h𝔪_ker : ∀ m : ℕ, raySubgroup (𝔪 m) ≤ ((π_q m).comp ψ₀).ker := fun m ↦
    (raySubgroup_antitone (powerModulus_mono 𝔣 ℓ (hkSeq_ge m))).trans (hkRaw_ker m)
  let ψbar : ∀ m : ℕ, RayClassGroup (𝔪 m) →* (U0 ⧸ N m) := fun m ↦
    (rayClassQuotient (𝔪 m)).liftOfSurjective (rayClassQuotient_surjective (𝔪 m))
      ⟨(π_q m).comp ψ₀, by rw [TauCeti.GlobalNumberFields.ker_rayClassQuotient]; exact h𝔪_ker m⟩
  have hψbar_quot : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E),
      ψbar m (rayClassQuotient (𝔪 m) c) = π_q m (ψ₀ c) := fun m c ↦
    MonoidHom.liftOfRightInverse_comp_apply (rayClassQuotient (𝔪 m)) _
      (Function.rightInverse_surjInv (rayClassQuotient_surjective (𝔪 m))) _ c
  let ιAlg : ∀ m : ℕ, rayClassField (𝔪 m) →ₐ[E] AlgebraicClosure E := fun m ↦
    (IsScalarTower.toAlgHom E (SeparableClosure E) (AlgebraicClosure E)).comp
      (rayClassField (𝔪 m)).val
  let χ_m : ∀ m : ℕ, Field.absoluteGaloisGroup E →* (U0 ⧸ N m) := fun m ↦
    ((ψbar m).comp (rayClassArtinEquiv (𝔪 m)).symm.toMonoidHom).comp (ιAlg m).restrictNormalHom
  have hχ_artin : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      (ιAlg m).restrictNormalHom σ = ideleClassArtinMap E (rayClassField (𝔪 m)) c →
      χ_m m σ = π_q m (ψ₀ c) := fun m c σ hσ ↦ by
    change ψbar m ((rayClassArtinEquiv (𝔪 m)).symm ((ιAlg m).restrictNormalHom σ)) = _
    rw [hσ, ← rayClassArtinMap_rayClassQuotient (isAdmissibleModulus_rayClassField (𝔪 m)) c,
      ← rayClassArtinEquiv_apply, MulEquiv.symm_apply_apply, hψbar_quot]
  let proj : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (U0 ⧸ N m₂) →* (U0 ⧸ N m₁) := fun {m₁ m₂} hm ↦
    QuotientGroup.map (N m₂) (N m₁) (MonoidHom.id U0) fun x hx ↦
      Subgroup.mem_comap.mpr (unitFiltration_antitone hm hx)
  have hχ_compat : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (σ : Field.absoluteGaloisGroup E),
      proj hm (χ_m m₂ σ) = χ_m m₁ σ := fun {m₁ m₂} hm σ ↦ by
    have hdvd : 𝔪 m₁ ∣ 𝔪 m₂ := powerModulus_mono 𝔣 ℓ (hkSeq_mono hm)
    obtain ⟨c, hc⟩ := ideleClassArtinMap_surjective E (rayClassField (𝔪 m₂))
      ((ιAlg m₂).restrictNormalHom σ)
    have hc₁ : (ιAlg m₁).restrictNormalHom σ = ideleClassArtinMap E (rayClassField (𝔪 m₁)) c :=
      rayClass_artin_restrict_compat hdvd c σ hc.symm
    rw [hχ_artin m₂ c σ hc.symm, hχ_artin m₁ c σ hc₁]
    rfl
  obtain ⟨χ_L, hχ_cont, hχ_norm, hχ_proj⟩ :=
    exists_profinite_unitFiltration_char ℓ L 𝔪 χ_m hχ_compat fun m σ hres1 ↦ by
      change ψbar m
        ((rayClassArtinEquiv (𝔪 m)).symm ((rayClassEmbedding (𝔪 m)).restrictNormalHom σ)) = 1
      rw [hres1, map_one, map_one]
  refine ⟨kSeq, χ_L, hχ_cont, hχ_norm, fun m c σ hσ ↦ ?_⟩
  obtain ⟨h0, hq0⟩ := hχ_proj m σ
  have hq : π_q m ⟨χ_L σ, h0⟩ = π_q m (ψ₀ c) := hq0.trans (hχ_artin m c σ hσ)
  have hmem : (ψ₀ c)⁻¹ * ⟨χ_L σ, h0⟩ ∈ N m := QuotientGroup.eq.mp hq.symm
  have hmul : ((⟨χ_L σ, h0⟩ : U0) * (ψ₀ c)⁻¹ : U0) = (ψ₀ c)⁻¹ * ⟨χ_L σ, h0⟩ := mul_comm _ _
  rw [← hmul] at hmem
  exact hmem


private lemma rayClass_char_parallelZero_finite
    {E : Type} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m) (ha0 : a = 0) :
    ∃ (K_fin : IntermediateField E (AlgebraicClosure E)) (_ : FiniteDimensional E K_fin),
      ∀ σ ∈ K_fin.fixingSubgroup, χ_L σ = 1 := by
  let L := avatarCoeffField ℓ M i_ℓ
  let 𝔣 := finiteConductorModulus ω
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let ι𝔣 := rayClassEmbedding 𝔣
  let K_fin := ι𝔣.fieldRange
  let f_lin : rayClassField 𝔣 →ₗ[E] K_fin :=
    { toFun := fun x ↦ ⟨ι𝔣 x, ⟨x, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change ι𝔣 (c • x) = c • ι𝔣 x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]) }
  have _ : FiniteDimensional E K_fin :=
    Module.Finite.of_surjective f_lin fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  refine ⟨K_fin, inferInstance, fun σ hσ ↦ ?_⟩
  have hψ_ray1 : ∀ c ∈ raySubgroup 𝔣, ψ_ℓ c = 1 := fun c hc ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_raySubgroup_iff.mp hc
    have hz1 := ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔣 hz
    change ψ_ℓ (z : IdeleClassGroup (𝓞 E) E) = 1
    rw [hψ_congr z hz1]
    have hI1 : (⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz1⟩ : idealsPrimeTo 𝔣) = 1 := by
      apply Subtype.ext; dsimp only [OneMemClass.coe_one]
      rw [toFractionalIdeal_toFiniteIdele_eq_one_iff]
      exact fun v ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz v
    rw [hI1, map_one, map_one, one_mul]
    exact Finset.prod_eq_one fun σ₀ _ ↦ by rw [ha0]; simp
  have hres_𝔣 : ι𝔣.restrictNormalHom σ = 1 := AlgEquiv.ext fun y ↦ ι𝔣.injective <| by
    change ι𝔣 ((ι𝔣.restrictNormalHom σ) y) = ι𝔣 y
    rw [ι𝔣.restrictNormalHom_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff K_fin σ).mp hσ (ι𝔣 y) ⟨y, rfl⟩
  have hmem : χ_L σ ∈ ⨅ m : ℕ, unitFiltration L m := Subgroup.mem_iInf.mpr fun m ↦ by
    let 𝔪_m := powerModulus 𝔣 ℓ (kSeq m)
    obtain ⟨c, hc⟩ := ideleClassArtinMap_surjective E (rayClassField 𝔪_m)
      ((rayClassEmbedding 𝔪_m).restrictNormalHom σ)
    have hres_c : ideleClassArtinMap E (rayClassField 𝔣) c = 1 :=
      (rayClass_artin_restrict_compat (dvd_powerModulus 𝔣 ℓ (kSeq m)) c σ hc.symm).symm.trans hres_𝔣
    have hc_ray : c ∈ raySubgroup 𝔣 := by
      rw [← TauCeti.GlobalNumberFields.ker_rayClassQuotient, MonoidHom.mem_ker]
      apply (rayClassArtinEquiv 𝔣).injective
      rw [map_one, rayClassArtinEquiv_apply,
        rayClassArtinMap_rayClassQuotient (isAdmissibleModulus_rayClassField 𝔣) c, hres_c]
    simpa only [hψ_ray1 c hc_ray, inv_one, mul_one] using hχ_mod m c σ hc.symm
  rw [iInf_unitFiltration, Subgroup.mem_bot] at hmem
  exact hmem

private lemma psi_primeIdeleClass_eq
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (w : HeightOneSpectrum (𝓞 E)) (hw𝔣 : w ∉ (finiteConductorModulus ω).support)
    (hwℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) :
    ψ_ℓ (primeIdeleClass E w) =
      Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
        (ω_alg (primeIdealPrimeTo hw𝔣)) := by
  let 𝔣 := finiteConductorModulus ω
  obtain ⟨ϖ, hϖ, hpc⟩ := exists_isUniformizer_primeIdeleClass_eq E w
  have hmem_congr : IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ ∈ ideleCongrOneSubgroup 𝔣 := by
    refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun ⟨w', hw'⟩ _ ↦
      False.elim (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w') hw')⟩
    have hvw : v ≠ w := fun h ↦ hw𝔣 (h ▸ (Modulus.mem_support_iff 𝔣 v).mpr hv)
    simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v hvw]
  rw [hpc, IdeleClassGroup.ofAdicCompletion_apply, hψ_congr _ hmem_congr]
  have hprod1 : (∏ σ₀ : E →+* AlgebraicClosure ℚ,
      Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
        (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
        ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord
          (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ)) ^ (-a (i_inf.comp σ₀) 0)) = 1 := by
    refine Finset.prod_eq_one fun σ₀ _ ↦ ?_
    have hne : placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀) ≠ w :=
      fun h ↦ hwℓ (h ▸ prime_mem_placeAboveOfEmbedding ℓ _)
    simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne]
  rw [hprod1, mul_one]
  congr 2; apply Subtype.ext
  exact (w.toFractionalIdeal_toFiniteIdele_ofAdicCompletion_of_eq_exp_neg_one
    (w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ)).trans
    (Units.ext ((HeightOneSpectrum.coe_unitOfPrime w E).trans (coe_primeIdealPrimeTo hw𝔣).symm))

private lemma rayClass_artin_frob_compat
    {E : Type} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {𝔣 : Modulus E} {w : HeightOneSpectrum (𝓞 E)}
    (hw𝔣 : w ∉ 𝔣.support) (hwℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (k : ℕ)
    (P_m : Ideal (𝓞 (rayClassField (powerModulus 𝔣 ℓ k)))) [P_m.IsPrime] [P_m.LiesOver w.asIdeal]
    (τ : Field.absoluteGaloisGroup E)
    (hτ : IsArithFrobAt (𝓞 E) ((rayClassEmbedding (powerModulus 𝔣 ℓ k)).restrictNormalHom τ) P_m) :
    IsRayClassArtinCompat (powerModulus 𝔣 ℓ k) (primeIdeleClass E w) τ := by
  let 𝔪_k := powerModulus 𝔣 ℓ k
  have hw_ns : w ∉ 𝔪_k.support := notMem_support_powerModulus ℓ hw𝔣 hwℓ k
  have _ : Algebra.IsUnramifiedAt (𝓞 E) P_m :=
    (isAdmissibleModulus_rayClassField 𝔪_k).isUnramifiedAway w hw_ns P_m
  let I_m : integralIdealsPrimeTo 𝔪_k :=
    ⟨w.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
      ⟨w.ne_bot, fun v hv hdvd ↦ hw_ns
        (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top
          (Ideal.le_of_dvd hdvd)) ▸ hv)⟩)⟩
  have _ : P_m.LiesOver (I_m : Ideal (𝓞 E)) := ‹P_m.LiesOver w.asIdeal›
  have hτ_eq : (rayClassEmbedding 𝔪_k).restrictNormalHom τ =
      rayClassArtinMap 𝔪_k (isAdmissibleModulus_rayClassField 𝔪_k) (idealClass 𝔪_k I_m) :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hτ
      (isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪_k) I_m P_m)
  have hquot_pc : rayClassQuotient 𝔪_k (primeIdeleClass E w) = idealClass 𝔪_k I_m := by
    have h1 := rayClassQuotient_primeIdeleClass (𝔪 := 𝔪_k)
      (NumberFieldArithmetic.integralIdealsAwayHom E 𝔪_k.support I_m)
      (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪_k.support I_m)
    rw [idealClass_apply]
    exact h1
  change (rayClassEmbedding 𝔪_k).restrictNormalHom τ = ideleClassArtinMap E (rayClassField 𝔪_k) _
  rw [hτ_eq, ← hquot_pc,
    rayClassArtinMap_rayClassQuotient (isAdmissibleModulus_rayClassField 𝔪_k)]

private lemma rayClass_char_unramified_frob
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (hω_sat : ∀ w ∉ S, ∃ hw : w ∉ (finiteConductorModulus ω).support,
      (α w 0 : ℂ) = i_inf ((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ))
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m) :
    ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ β_w : AlgebraicClosure ℚ, i_inf β_w = (α w 0 : ℂ) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          (∀ σ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E), χ_L σ = 1) ∧
          ∀ σ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
            ((χ_L σ : avatarCoeffField ℓ M i_ℓ) : PadicAlgCl ℓ) = i_ℓ β_w := by
  let 𝔣 := finiteConductorModulus ω
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  intro w hwS hwℓ
  obtain ⟨hw𝔣, hsat_eq⟩ := hω_sat w hwS
  refine ⟨((ω_alg (primeIdealPrimeTo hw𝔣) : M) : AlgebraicClosure ℚ), hsat_eq.symm,
    fun Q _ _ ↦ ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · have hmem : χ_L σ ∈ ⨅ m : ℕ, unitFiltration L m := Subgroup.mem_iInf.mpr fun m ↦ by
      let 𝔪_m := powerModulus 𝔣 ℓ (kSeq m)
      have hw_ns : w ∉ 𝔪_m.support := notMem_support_powerModulus ℓ hw𝔣 hwℓ (kSeq m)
      let f_𝓞 := ringOfIntegersMapAlgHom (rayClassEmbedding 𝔪_m)
      let Q_m : Ideal (𝓞 (rayClassField 𝔪_m)) := Q.comap f_𝓞.toRingHom
      have _ : Q_m.IsPrime := Q.comap_isPrime f_𝓞.toRingHom
      have _ : Q_m.LiesOver w.asIdeal := ⟨(under_comap_ringOfIntegers _ Q w.asIdeal).symm⟩
      have _ : Algebra.IsUnramifiedAt (𝓞 E) Q_m :=
        (isAdmissibleModulus_rayClassField 𝔪_m).isUnramifiedAway w hw_ns Q_m
      have hσ_in : (rayClassEmbedding 𝔪_m).restrictNormalHom σ ∈
          Q_m.inertia Gal(rayClassField 𝔪_m / E) := by
        rw [Ideal.mem_inertia]; intro x
        rw [Ideal.mem_comap, map_sub]
        have hsm : f_𝓞 (((rayClassEmbedding 𝔪_m).restrictNormalHom σ) • x) = σ • f_𝓞 x :=
          Subtype.ext ((rayClassEmbedding 𝔪_m).restrictNormalHom_commutes σ x.1)
        change f_𝓞 (((rayClassEmbedding 𝔪_m).restrictNormalHom σ) • x) - f_𝓞 x ∈ Q
        rw [hsm]; exact Ideal.mem_inertia.mp hσ (f_𝓞 x)
      obtain ⟨τ_m, hτ_m⟩ := NumberField.exists_isArithFrobAt E Q_m
        (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q_m)
      have heq_frob : τ_m * (rayClassEmbedding 𝔪_m).restrictNormalHom σ = τ_m :=
        NumberField.isArithFrobAt_eq_of_isUnramifiedAt (hτ_m.mul_of_mem_inertia hσ_in) hτ_m
      have hσ1 : (rayClassEmbedding 𝔪_m).restrictNormalHom σ = 1 :=
        mul_left_cancel (by simpa only [mul_one] using heq_frob)
      have hcompat : IsRayClassArtinCompat 𝔪_m 1 σ := by
        change (rayClassEmbedding 𝔪_m).restrictNormalHom σ = ideleClassArtinMap E _ 1
        rw [hσ1, map_one]
      simpa only [map_one, inv_one, mul_one] using hχ_mod m 1 σ hcompat
    rw [iInf_unitFiltration, Subgroup.mem_bot] at hmem
    exact hmem
  · have hmem : χ_L σ * (ψ_ℓ (primeIdeleClass E w))⁻¹ ∈ ⨅ m : ℕ, unitFiltration L m :=
      Subgroup.mem_iInf.mpr fun m ↦ by
        let 𝔪_m := powerModulus 𝔣 ℓ (kSeq m)
        let f_𝓞 := ringOfIntegersMapAlgHom (rayClassEmbedding 𝔪_m)
        let Q_m : Ideal (𝓞 (rayClassField 𝔪_m)) := Q.comap f_𝓞.toRingHom
        have _ : Q_m.IsPrime := Q.comap_isPrime f_𝓞.toRingHom
        have hunder : Q_m.under (𝓞 E) = w.asIdeal := under_comap_ringOfIntegers _ Q w.asIdeal
        have _ : Q_m.LiesOver w.asIdeal := ⟨hunder.symm⟩
        have hσ_frob : IsArithFrobAt (𝓞 E) ((rayClassEmbedding 𝔪_m).restrictNormalHom σ) Q_m := by
          intro x
          let σ' : Gal(AlgebraicClosure E / E) := σ
          have hsm : f_𝓞 (((rayClassEmbedding 𝔪_m).restrictNormalHom σ') • x) = σ' • f_𝓞 x :=
            Subtype.ext ((rayClassEmbedding 𝔪_m).restrictNormalHom_commutes σ' x.1)
          rw [Ideal.mem_comap, map_sub, map_pow, MulSemiringAction.toAlgHom_apply]
          change f_𝓞 (((rayClassEmbedding 𝔪_m).restrictNormalHom σ') • x) -
            f_𝓞 x ^ Nat.card (𝓞 E ⧸ Q_m.under (𝓞 E)) ∈ Q
          rw [hsm, hunder, Ideal.LiesOver.over (P := Q) (p := w.asIdeal)]
          exact hσ (f_𝓞 x)
        exact hχ_mod m (primeIdeleClass E w) σ
          (rayClass_artin_frob_compat ℓ hw𝔣 hwℓ (kSeq m) Q_m σ hσ_frob)
    rw [iInf_unitFiltration, Subgroup.mem_bot] at hmem
    rw [mul_inv_eq_one.mp hmem, psi_primeIdeleClass_eq ℓ i_inf i_ℓ a ω M hemb_M ω_alg ψ_ℓ hψ_congr
      w hw𝔣 hwℓ]
    exact coe_coeffFieldFromNumberField ℓ M i_ℓ (ω_alg (primeIdealPrimeTo hw𝔣))

private lemma exists_algClosure_equiv_intertwining {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    (e : E₁ ≃+* E₂) :
    ∃ Φ : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂,
      (∀ x : E₁, Φ (algebraMap E₁ (AlgebraicClosure E₁) x) =
        algebraMap E₂ (AlgebraicClosure E₂) (e x)) ∧
      (∀ (σ : Field.absoluteGaloisGroup E₂) (y : AlgebraicClosure E₁),
        Φ (DFunLike.coe (F := Gal(AlgebraicClosure E₁ / E₁))
            (TauCeti.absoluteGaloisGroupMapEquiv e σ) y) =
          DFunLike.coe (F := Gal(AlgebraicClosure E₂ / E₂)) σ (Φ y)) := by
  let _ : Algebra E₁ E₂ := e.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral E₁ E₂ := Algebra.isIntegral_of_surjective e.surjective
  have _ : Algebra.IsIntegral E₁ (AlgebraicClosure E₂) := Algebra.IsIntegral.trans E₂
  let _ : Algebra (AlgebraicClosure E₁) (AlgebraicClosure E₂) :=
    (IsAlgClosed.lift : AlgebraicClosure E₁ →ₐ[E₁] AlgebraicClosure E₂).toAlgebra
  have _ : Algebra.IsIntegral (AlgebraicClosure E₁) (AlgebraicClosure E₂) :=
    Algebra.IsIntegral.tower_top E₁
  have hbij : Function.Bijective (algebraMap (AlgebraicClosure E₁) (AlgebraicClosure E₂)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨RingEquiv.ofBijective (algebraMap (AlgebraicClosure E₁) (AlgebraicClosure E₂)) hbij,
    fun x ↦ ?_, fun σ y ↦ ?_⟩
  · exact (IsScalarTower.algebraMap_apply E₁ (AlgebraicClosure E₁)
      (AlgebraicClosure E₂) x).symm.trans
      (IsScalarTower.algebraMap_apply E₁ E₂ (AlgebraicClosure E₂) x)
  · rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
    exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes E₁ E₂ σ y

private lemma rayClass_char_cm_conj_frob_eval
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (hω_sat : ∀ w ∉ S, ∃ hw : w ∉ (finiteConductorModulus ω).support,
      (α w 0 : ℂ) = i_inf ((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ))
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m)
    (Φ_eq : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hΦ_comm : ∀ (σ : Field.absoluteGaloisGroup E) (y : AlgebraicClosure E),
      Φ_eq (DFunLike.coe (F := Gal(AlgebraicClosure E/E))
          (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) y) =
        DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ (Φ_eq y))
    (m : ℕ) (K_m : IntermediateField E (AlgebraicClosure E)) [IsGalois E K_m]
    (hFm_le : (rayClassEmbedding (powerModulus (finiteConductorModulus ω) ℓ (kSeq m))).fieldRange ≤
      K_m)
    (φ_K : K_m ≃+* K_m)
    (hφ_coe : ∀ y : K_m, (φ_K y : AlgebraicClosure E) = Φ_eq (y : AlgebraicClosure E))
    (hφ_E : ∀ x : E, φ_K (algebraMap E K_m x) =
      algebraMap E K_m ((IsCMField.complexConj E).toRingEquiv x))
    (w : HeightOneSpectrum (𝓞 E)) (hwS : w ∉ S) (hwcS : AutomorphicForm.conjPrime E w ∉ S)
    (hwℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hwcℓ : (ℓ : 𝓞 E) ∉ (AutomorphicForm.conjPrime E w).asIdeal)
    (Q_K : Ideal (𝓞 K_m)) [Q_K.IsPrime] [Q_K.LiesOver w.asIdeal]
    (g : Gal(AlgebraicClosure E / E))
    (hσ_K : IsArithFrobAt (𝓞 E) (K_m.val.restrictNormalHom g) Q_K) :
    let L := avatarCoeffField ℓ M i_ℓ
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv g) * χ_L g ∈
      unitFiltration L m := by
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let 𝔣 := finiteConductorModulus ω
  let cmAut := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
  let 𝔪_m := powerModulus 𝔣 ℓ (kSeq m)
  let ι_m := rayClassEmbedding 𝔪_m
  let j_F : rayClassField 𝔪_m →ₐ[E] K_m :=
    { toFun := fun x ↦ ⟨ι_m x, hFm_le ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext (ι_m.commutes r) }
  let f_FK := ringOfIntegersMapAlgHom j_F
  have heval_at : ∀ (w' : HeightOneSpectrum (𝓞 E)) (hw'𝔣 : w' ∉ 𝔣.support),
      (ℓ : 𝓞 E) ∉ w'.asIdeal →
      ∀ (P_K : Ideal (𝓞 K_m)) [P_K.IsPrime]
      [P_K.LiesOver w'.asIdeal] (τ : Gal(AlgebraicClosure E / E)),
      IsArithFrobAt (𝓞 E) (K_m.val.restrictNormalHom τ) P_K →
      χ_L τ * (Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
        (ω_alg (primeIdealPrimeTo hw'𝔣)))⁻¹ ∈ unitFiltration L m := by
    intro w' hw'𝔣 hw'ℓ P_K _ _ τ hτ_frob
    let P_m := P_K.comap f_FK.toRingHom
    have _ : P_m.IsPrime := P_K.comap_isPrime f_FK.toRingHom
    have hunder_Pm : P_m.under (𝓞 E) = w'.asIdeal :=
      under_comap_ringOfIntegers j_F P_K w'.asIdeal
    have _ : P_m.LiesOver w'.asIdeal := ⟨hunder_Pm.symm⟩
    have hres_FK : ι_m.restrictNormalHom τ =
        j_F.restrictNormalHom (K_m.val.restrictNormalHom τ) :=
      AlgEquiv.ext fun y ↦ ι_m.injective <| by
        have h1 := ι_m.restrictNormalHom_commutes τ y
        have h2 := j_F.restrictNormalHom_commutes (K_m.val.restrictNormalHom τ) y
        have h3 := K_m.val.restrictNormalHom_commutes τ (j_F y)
        exact h1.trans (h3.symm.trans (congrArg K_m.val h2.symm))
    have hτ_Pm : IsArithFrobAt (𝓞 E) (ι_m.restrictNormalHom τ) P_m := by
      rw [hres_FK]; intro x
      have hsmul : f_FK ((j_F.restrictNormalHom (K_m.val.restrictNormalHom τ)) • x) =
          (K_m.val.restrictNormalHom τ) • f_FK x :=
        Subtype.ext (j_F.restrictNormalHom_commutes _ x.1)
      rw [Ideal.mem_comap, map_sub, map_pow, MulSemiringAction.toAlgHom_apply]
      change f_FK ((j_F.restrictNormalHom (K_m.val.restrictNormalHom τ)) • x) -
        f_FK x ^ Nat.card (𝓞 E ⧸ P_m.under (𝓞 E)) ∈ P_K
      rw [hsmul, hunder_Pm, Ideal.LiesOver.over (P := P_K) (p := w'.asIdeal)]
      exact hτ_frob (f_FK x)
    have hmem := hχ_mod m (primeIdeleClass E w') τ
      (rayClass_artin_frob_compat ℓ hw'𝔣 hw'ℓ (kSeq m) P_m τ hτ_Pm)
    rwa [psi_primeIdeleClass_eq ℓ i_inf i_ℓ a ω M hemb_M ω_alg ψ_ℓ
      hψ_congr w' hw'𝔣 hw'ℓ] at hmem
  let φ_𝓞 : 𝓞 K_m ≃+* 𝓞 K_m :=
    { toFun := fun x ↦ ⟨φ_K x.1, x.2.map φ_K.toRingHom.toIntAlgHom⟩
      invFun := fun x ↦ ⟨φ_K.symm x.1, x.2.map φ_K.symm.toRingHom.toIntAlgHom⟩
      left_inv := fun x ↦ Subtype.ext (φ_K.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ_K.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ_K x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ_K x.1 y.1) }
  let Q'_K : Ideal (𝓞 K_m) := Q_K.comap φ_𝓞.toRingHom
  have _ : Q'_K.IsPrime := Q_K.comap_isPrime φ_𝓞.toRingHom
  have hunder_Q'K : Q'_K.under (𝓞 E) = (AutomorphicForm.conjPrime E w).asIdeal := by
    ext r
    rw [Ideal.mem_comap, Ideal.mem_comap, AutomorphicForm.mem_asIdeal_conjPrime_iff]
    have hr : φ_𝓞 (algebraMap (𝓞 E) (𝓞 K_m) r) =
        algebraMap (𝓞 E) (𝓞 K_m) (IsCMField.ringOfIntegersComplexConj E r) :=
      Subtype.ext (hφ_E (r : E))
    change φ_𝓞 (algebraMap (𝓞 E) (𝓞 K_m) r) ∈ Q_K ↔ _
    rw [hr]
    exact Iff.of_eq (congrArg (IsCMField.ringOfIntegersComplexConj E r ∈ ·)
      (Ideal.LiesOver.over (P := Q_K) (p := w.asIdeal)).symm)
  have _ : Q'_K.LiesOver (AutomorphicForm.conjPrime E w).asIdeal := ⟨hunder_Q'K.symm⟩
  have hcard_conj : Nat.card (𝓞 E ⧸ (AutomorphicForm.conjPrime E w).asIdeal) =
      Nat.card (𝓞 E ⧸ w.asIdeal) := by
    refine Nat.card_congr (Ideal.quotientEquiv _ w.asIdeal
      (IsCMField.ringOfIntegersComplexConj E) ?_).toEquiv
    ext x
    change x ∈ w.asIdeal ↔ x ∈ Ideal.map
      (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
      (AutomorphicForm.conjPrime E w).asIdeal
    rw [Ideal.mem_map_iff_of_surjective
      (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
      (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.surjective]
    refine ⟨fun hx ↦ ⟨(IsCMField.ringOfIntegersComplexConj E).symm x,
      (AutomorphicForm.mem_asIdeal_conjPrime_iff E w _).mpr (by simpa using hx), by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (AutomorphicForm.mem_asIdeal_conjPrime_iff E w y).mp hy
  have hcm_frob : IsArithFrobAt (𝓞 E) (K_m.val.restrictNormalHom (cmAut g)) Q'_K := by
    intro x
    have hinter : φ_𝓞 ((K_m.val.restrictNormalHom (cmAut g)) • x) =
        (K_m.val.restrictNormalHom g) • φ_𝓞 x := by
      apply Subtype.ext; apply Subtype.ext
      change (φ_K ((K_m.val.restrictNormalHom (cmAut g)) x.1) : AlgebraicClosure E) =
        ((K_m.val.restrictNormalHom g) (φ_K x.1) : AlgebraicClosure E)
      have h1 := hφ_coe ((K_m.val.restrictNormalHom (cmAut g)) x.1)
      have h2 := K_m.val.restrictNormalHom_commutes (cmAut g) x.1
      have h3 := hΦ_comm g x.1.1
      have h4 := K_m.val.restrictNormalHom_commutes g (φ_K x.1)
      have h5 := hφ_coe x.1
      exact h1.trans ((congrArg Φ_eq h2).trans (h3.trans ((congrArg
        (DFunLike.coe (F := Gal(AlgebraicClosure E / E)) g) h5.symm).trans h4.symm)))
    rw [Ideal.mem_comap, map_sub, map_pow, MulSemiringAction.toAlgHom_apply]
    change φ_𝓞 ((K_m.val.restrictNormalHom (cmAut g)) • x) -
      φ_𝓞 x ^ Nat.card (𝓞 E ⧸ Q'_K.under (𝓞 E)) ∈ Q_K
    rw [hinter, hunder_Q'K, hcard_conj, Ideal.LiesOver.over (P := Q_K) (p := w.asIdeal)]
    exact hσ_K (φ_𝓞 x)
  obtain ⟨hw𝔣, hsat_w⟩ := hω_sat w hwS
  obtain ⟨hwc𝔣, hsat_wc⟩ := hω_sat (AutomorphicForm.conjPrime E w) hwcS
  have hval_w := heval_at w hw𝔣 hwℓ Q_K g hσ_K
  have hval_wc := heval_at (AutomorphicForm.conjPrime E w) hwc𝔣 hwcℓ Q'_K (cmAut g) hcm_frob
  have h_ω_inv : ω_alg (primeIdealPrimeTo hwc𝔣) * ω_alg (primeIdealPrimeTo hw𝔣) = 1 := by
    apply Units.ext; apply Subtype.ext; apply i_inf.injective
    change i_inf (((ω_alg _ * ω_alg _ : Mˣ) : M) : AlgebraicClosure ℚ) = i_inf 1
    rw [Units.val_mul, Submonoid.coe_mul, map_mul, map_one, ← hsat_wc, ← hsat_w,
      satake_conjSelfDual_fin_one hcsd hwS hwcS, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero _)]
  have hprod_mem := (unitFiltration L m).mul_mem hval_wc hval_w
  have hunit : Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
      (ω_alg (primeIdealPrimeTo hwc𝔣)) *
      Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
        (ω_alg (primeIdealPrimeTo hw𝔣)) = 1 := by rw [← map_mul, h_ω_inv, map_one]
  have hsimp : χ_L (cmAut g) * (Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
        (ω_alg (primeIdealPrimeTo hwc𝔣)))⁻¹ *
      (χ_L g * (Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
        (ω_alg (primeIdealPrimeTo hw𝔣)))⁻¹) = χ_L (cmAut g) * χ_L g := by
    rw [mul_mul_mul_comm, ← mul_inv, hunit, inv_one, mul_one]
  rwa [hsimp] at hprod_mem

private lemma rayClass_char_cm_conj_level
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (hω_sat : ∀ w ∉ S, ∃ hw : w ∉ (finiteConductorModulus ω).support,
      (α w 0 : ℂ) = i_inf ((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ))
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m)
    (Φ_eq : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hΦ_E : ∀ x : E, Φ_eq (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) ((IsCMField.complexConj E).toRingEquiv x))
    (hΦ_comm : ∀ (σ : Field.absoluteGaloisGroup E) (y : AlgebraicClosure E),
      Φ_eq (DFunLike.coe (F := Gal(AlgebraicClosure E/E))
          (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) y) =
        DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ (Φ_eq y))
    (m : ℕ) (σ : Field.absoluteGaloisGroup E) :
    let L := avatarCoeffField ℓ M i_ℓ
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) * χ_L σ ∈
      unitFiltration L m := by
  classical
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let cE : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
  let cmAut := TauCeti.absoluteGaloisGroupMapEquiv cE
  let 𝔪_m := powerModulus (finiteConductorModulus ω) ℓ (kSeq m)
  let ι_m := rayClassEmbedding 𝔪_m
  let F_m := ι_m.fieldRange
  let f_lin : rayClassField 𝔪_m →ₗ[E] F_m :=
    { toFun := fun x ↦ ⟨ι_m x, ⟨x, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change ι_m (c • x) = c • ι_m x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]) }
  have _ : FiniteDimensional E F_m :=
    Module.Finite.of_surjective f_lin fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let _ : IsScalarTower ℚ E F_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hFD_Fm_rat : FiniteDimensional ℚ F_m := Module.Finite.trans E F_m
  let F_rat : IntermediateField ℚ (AlgebraicClosure E) := F_m.restrictScalars ℚ
  have _ : FiniteDimensional ℚ F_rat := hFD_Fm_rat
  have _ : Algebra.IsIntegral ℚ (AlgebraicClosure E) := Algebra.IsIntegral.trans E
  have _ : Normal ℚ (AlgebraicClosure E) := { splits' := fun _ ↦ IsAlgClosed.splits _ }
  let L_rat : IntermediateField ℚ (AlgebraicClosure E) :=
    IntermediateField.normalClosure ℚ F_rat (AlgebraicClosure E)
  have _ : FiniteDimensional ℚ L_rat :=
    normalClosure.is_finiteDimensional ℚ F_rat (AlgebraicClosure E)
  have hN_Lrat : Normal ℚ L_rat := normalClosure.normal ℚ F_rat (AlgebraicClosure E)
  let K_m : IntermediateField E (AlgebraicClosure E) :=
    { L_rat.toSubfield with
      algebraMap_mem' := fun x ↦
        IntermediateField.le_normalClosure F_rat (F_m.algebraMap_mem x) }
  have _ : FiniteDimensional ℚ K_m := ‹FiniteDimensional ℚ L_rat›
  have _ : NumberField K_m := ⟨⟩
  let _ : IsScalarTower ℚ E K_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional E K_m := FiniteDimensional.right ℚ E K_m
  have _ : Algebra.IsIntegral E K_m := Algebra.IsIntegral.of_finite E K_m
  have _ : Normal E K_m :=
    { splits' := fun y ↦ by
        have hsp : ((minpoly ℚ (y : L_rat)).map (algebraMap ℚ K_m)).Splits := hN_Lrat.splits y
        exact Splits.of_dvd hsp (map_monic_ne_zero (minpoly.monic
          (Algebra.IsIntegral.isIntegral (R := ℚ) (y : L_rat)))) (by
            rw [IsScalarTower.algebraMap_eq ℚ E K_m, ← Polynomial.map_map]
            exact Polynomial.map_dvd (algebraMap E K_m) (minpoly.dvd E y (by
              rw [aeval_map_algebraMap, minpoly.aeval]))) }
  have _ : IsGalois E K_m := IsGalois.mk
  let φ_K : K_m ≃+* K_m := (Φ_eq.toRatAlgEquiv.restrictNormal L_rat).toRingEquiv
  have hφ_coe : ∀ y : K_m, (φ_K y : AlgebraicClosure E) = Φ_eq (y : AlgebraicClosure E) :=
    fun y ↦ Φ_eq.toRatAlgEquiv.restrictNormal_commutes L_rat y
  have hφ_E : ∀ x : E, φ_K (algebraMap E K_m x) = algebraMap E K_m (cE x) := fun x ↦
    Subtype.ext ((hφ_coe _).trans (hΦ_E x))
  have hFm_le : F_m ≤ K_m := IntermediateField.le_normalClosure F_rat
  let q_m := QuotientGroup.mk' (unitFiltration L m)
  let δ : Gal(AlgebraicClosure E / E) →* (Lˣ ⧸ unitFiltration L m) :=
    { toFun := fun g ↦ q_m (χ_L (cmAut g) * χ_L g)
      map_one' := by
        change q_m (χ_L (cmAut 1) * χ_L 1) = 1
        rw [map_one, map_one, mul_one, map_one]
      map_mul' := fun σ₁ σ₂ ↦ by
        change q_m (χ_L (cmAut (σ₁ * σ₂)) * χ_L (σ₁ * σ₂)) =
          q_m (χ_L (cmAut σ₁) * χ_L σ₁) * q_m (χ_L (cmAut σ₂) * χ_L σ₂)
        have hcm_mul : cmAut (σ₁ * σ₂) = cmAut σ₁ * cmAut σ₂ := map_mul cmAut σ₁ σ₂
        have hχ_mul : χ_L (σ₁ * σ₂) = χ_L σ₁ * χ_L σ₂ := map_mul χ_L σ₁ σ₂
        rw [hcm_mul, map_mul χ_L, hχ_mul, ← map_mul q_m]
        exact congrArg q_m (mul_mul_mul_comm _ _ _ _) }
  have hδ_ker : K_m.fixingSubgroup ≤ δ.ker := by
    intro g hg
    have hfix_F : ∀ z : F_m, g (z : AlgebraicClosure E) = z := fun z ↦
      (IntermediateField.mem_fixingSubgroup_iff K_m g).mp hg z.1 (hFm_le z.2)
    have hfix_cmF : ∀ z : F_m,
        DFunLike.coe (F := Gal(AlgebraicClosure E / E)) (cmAut g) (z : AlgebraicClosure E) = z :=
      fun z ↦ Φ_eq.injective <|
        (hΦ_comm g z.1).trans
          ((IntermediateField.mem_fixingSubgroup_iff K_m g).mp hg (Φ_eq z.1)
            ((hφ_coe ⟨z.1, hFm_le z.2⟩).symm ▸ (φ_K ⟨z.1, hFm_le z.2⟩).2))
    have h1 : ι_m.restrictNormalHom g = 1 := AlgEquiv.ext fun y ↦
      ι_m.injective ((ι_m.restrictNormalHom_commutes g y).trans (hfix_F ⟨ι_m y, y, rfl⟩))
    have h2 : ι_m.restrictNormalHom (cmAut g) = 1 := AlgEquiv.ext fun y ↦
      ι_m.injective ((ι_m.restrictNormalHom_commutes (cmAut g) y).trans
        (hfix_cmF ⟨ι_m y, y, rfl⟩))
    have hm1 : χ_L g ∈ unitFiltration L m := by
      have hc : IsRayClassArtinCompat 𝔪_m 1 g := by
        change ι_m.restrictNormalHom g = ideleClassArtinMap E _ 1; rw [h1, map_one]
      simpa only [map_one, inv_one, mul_one] using hχ_mod m 1 g hc
    have hm2 : χ_L (cmAut g) ∈ unitFiltration L m := by
      have hc : IsRayClassArtinCompat 𝔪_m 1 (cmAut g) := by
        change ι_m.restrictNormalHom (cmAut g) = ideleClassArtinMap E _ 1; rw [h2, map_one]
      simpa only [map_one, inv_one, mul_one] using hχ_mod m 1 (cmAut g) hc
    rw [MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff _).mpr ((unitFiltration L m).mul_mem hm2 hm1)
  have hres_surj : Function.Surjective K_m.val.restrictNormalHom := fun g ↦ by
    obtain ⟨g_ext, hg_ext⟩ := MulAction.exists_smul_eq
      (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) K_m.val (K_m.val.comp g.toAlgHom)
    exact ⟨g_ext, AlgEquiv.ext fun y ↦ K_m.val.injective
      ((K_m.val.restrictNormalHom_commutes g_ext y).trans (DFunLike.congr_fun hg_ext y))⟩
  let δ_bar : Gal(K_m / E) →* (Lˣ ⧸ unitFiltration L m) :=
    K_m.val.restrictNormalHom.liftOfSurjective hres_surj
      ⟨δ, fun g hg ↦ hδ_ker ((IntermediateField.mem_fixingSubgroup_iff K_m g).mpr fun y hy ↦ by
        have hc := K_m.val.restrictNormalHom_commutes g ⟨y, hy⟩
        rw [MonoidHom.mem_ker.mp hg, AlgEquiv.one_apply] at hc
        exact hc.symm)⟩
  have hδ_comp : ∀ g : Gal(AlgebraicClosure E / E), δ_bar (K_m.val.restrictNormalHom g) = δ g :=
    fun g ↦ MonoidHom.liftOfRightInverse_comp_apply K_m.val.restrictNormalHom _
      (Function.rightInverse_surjInv hres_surj) _ g
  let 𝔪_ℓ : Modulus E := powerModulus (Modulus.one E) ℓ 1
  let S_bad : Finset (HeightOneSpectrum (𝓞 E)) :=
    S ∪ S.image (AutomorphicForm.conjPrime E) ∪ 𝔪_ℓ.support
  have hclos : Subgroup.closure (δ_bar.ker : Set Gal(K_m / E)) = ⊤ := by
    refine NumberField.Chebotarev.closure_frobenius_eq_top_of_finite
      (Finset.finite_toSet S_bad) fun w _ hw_bad ↦ ?_
    have hwS : w ∉ S := fun h ↦ hw_bad (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hwcS : AutomorphicForm.conjPrime E w ∉ S := fun h ↦ hw_bad (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, h, AutomorphicForm.conjPrime_conjPrime E w⟩))))
    have hwℓ : (ℓ : 𝓞 E) ∉ w.asIdeal := fun h ↦ hw_bad (Finset.mem_coe.mpr
      (Finset.mem_union_right _ ((Modulus.mem_support_iff 𝔪_ℓ w).mpr (by
        change w.asIdeal ∣ (Modulus.one E).finitePart * (Ideal.span {(ℓ : 𝓞 E)}) ^ 1
        rw [pow_one]
        exact dvd_mul_of_dvd_right
          (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))) _))))
    have hwcℓ : (ℓ : 𝓞 E) ∉ (AutomorphicForm.conjPrime E w).asIdeal := fun h ↦ hwℓ (by
      rw [AutomorphicForm.mem_asIdeal_conjPrime_iff] at h; simpa using h)
    obtain ⟨Q_K, hQK_prime, hQK_over⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K_m)))
    have _ : Q_K.IsPrime := hQK_prime
    have _ : Q_K.LiesOver w.asIdeal := hQK_over
    obtain ⟨σ_K, hσ_K⟩ := NumberField.exists_isArithFrobAt E Q_K
      (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q_K)
    refine ⟨⟨Q_K, hQK_prime, hQK_over⟩, σ_K, ?_, hσ_K⟩
    obtain ⟨g, rfl⟩ := hres_surj σ_K
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hδ_comp]
    exact (QuotientGroup.eq_one_iff _).mpr (rayClass_char_cm_conj_frob_eval ℓ i_inf i_ℓ a ω S α hcsd
      M hemb_M ω_alg hω_sat ψ_ℓ hψ_congr kSeq χ_L hχ_mod Φ_eq hΦ_comm m K_m hFm_le φ_K hφ_coe hφ_E
      w hwS hwcS hwℓ hwcℓ Q_K g hσ_K)
  have hker_top : δ_bar.ker = ⊤ := by rwa [Subgroup.closure_eq] at hclos
  have h1 : δ σ = 1 := by rw [← hδ_comp σ, ← MonoidHom.mem_ker, hker_top]; trivial
  exact (QuotientGroup.eq_one_iff _).mp h1

private lemma rayClass_char_cm_conj
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ω : HeckeCharacter E)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
    (hω_sat : ∀ w ∉ S, ∃ hw : w ∉ (finiteConductorModulus ω).support,
      (α w 0 : ℂ) = i_inf ((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ))
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E)
      (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0))
    (kSeq : ℕ → ℕ) (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
      let L := avatarCoeffField ℓ M i_ℓ
      let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
      let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
      let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
      χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m) :
    ∀ σ : Field.absoluteGaloisGroup E,
      χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
        (χ_L σ)⁻¹ := by
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  obtain ⟨Φ_eq, hΦ_E, hΦ_comm⟩ :=
    exists_algClosure_equiv_intertwining (IsCMField.complexConj E).toRingEquiv
  intro σ
  have hmem : χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) *
      χ_L σ ∈ ⨅ m : ℕ, unitFiltration L m :=
    Subgroup.mem_iInf.mpr fun m ↦
      rayClass_char_cm_conj_level ℓ i_inf i_ℓ a ω S α hcsd M hemb_M ω_alg hω_sat ψ_ℓ hψ_congr
        kSeq χ_L hχ_mod Φ_eq hΦ_E hΦ_comm m σ
  rw [iInf_unitFiltration, Subgroup.mem_bot] at hmem
  exact eq_inv_of_mul_eq_one_left hmem

theorem exists_rayClass_tower_reciprocity_character
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : AutomorphicForm.IsRegularAlgebraicArchimedeanOfWeight a π)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, AutomorphicForm.HasUnramifiedSatakeParameter π w (α w))
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    ∃ (M : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ M)
      (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M),
      let L := avatarCoeffField ℓ M i_ℓ
      ∃ (ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ)
        (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* Lˣ)
        (kSeq : ℕ → ℕ)
        (χ_L : Field.absoluteGaloisGroup E →* Lˣ),
        (∀ (z : IdeleGroup (𝓞 E) E) (hz : z ∈ ideleCongrOneSubgroup (finiteConductorModulus ω)),
          ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
              (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
                toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
            ∏ σ₀ : E →+* AlgebraicClosure ℚ,
              Units.map (completionHomToCoeffField ℓ L (i_ℓ.comp σ₀)
                (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
                ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
                  (-a (i_inf.comp σ₀) 0)) ∧
        Continuous χ_L ∧
        (∀ σ : Field.absoluteGaloisGroup E, ‖((χ_L σ : L) : PadicAlgCl ℓ)‖ = 1) ∧
        (∀ σ : Field.absoluteGaloisGroup E,
          χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
            (χ_L σ)⁻¹) ∧
        (a = 0 → ∃ (K_fin : IntermediateField E (AlgebraicClosure E))
            (_ : FiniteDimensional E K_fin),
            ∀ σ ∈ K_fin.fixingSubgroup, χ_L σ = 1) ∧
        (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
          ∃ β_w : AlgebraicClosure ℚ, i_inf β_w = (α w 0 : ℂ) ∧
            ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
              (∀ σ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E), χ_L σ = 1) ∧
              ∀ σ : Field.absoluteGaloisGroup E,
                IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
                ((χ_L σ : L) : PadicAlgCl ℓ) = i_ℓ β_w) ∧
        (∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
          IsRayClassArtinCompat (powerModulus (finiteConductorModulus ω) ℓ (kSeq m)) c σ →
          let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
          let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
          let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
          χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration L m) := by
  obtain ⟨M, hFD_M, hemb_M, ω_alg, _, hω_sat, hω_princ⟩ :=
    exists_algebraic_idealAvatar hπ hreg S α hα i_inf
  obtain ⟨ψ_ℓ, _, hψ_int, hψ_congr, _⟩ :=
    exists_ideleClass_padicAvatar ℓ i_inf i_ℓ a M hemb_M ω_alg hω_princ
  obtain ⟨kSeq, χ_L, hχ_cont, hχ_norm, hχ_mod⟩ :=
    exists_profinite_rayClass_char ℓ i_inf i_ℓ a (finiteConductorModulus ω) M hemb_M ω_alg ψ_ℓ
      hψ_int hψ_congr
  have hfin_zero := rayClass_char_parallelZero_finite ℓ i_inf i_ℓ a ω M hemb_M ω_alg ψ_ℓ
    hψ_congr kSeq χ_L hχ_mod
  have hfrob := rayClass_char_unramified_frob ℓ i_inf i_ℓ a ω S α M
    hemb_M ω_alg hω_sat ψ_ℓ hψ_congr kSeq χ_L hχ_mod
  have hcm := rayClass_char_cm_conj ℓ i_inf i_ℓ a ω S α hcsd M
    hemb_M ω_alg hω_sat ψ_ℓ hψ_congr kSeq χ_L hχ_mod
  exact ⟨M, hFD_M, hemb_M, ω_alg, ψ_ℓ, kSeq, χ_L, hψ_congr, hχ_cont, hχ_norm, hcm, hfin_zero,
    hfrob, hχ_mod⟩

end RayClassTowerCharacter

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
