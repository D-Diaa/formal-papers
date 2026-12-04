module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Commutative-Algebra Slicing and Stalk-Wise Unramifiedness Descent

This module provides the commutative-algebra core for Artin's Deligne–Mumford characterization
theorem (`artin_deligneMumford_of_hasUnramifiedDiagonal`):

1. **Finite residue fields of finite-type `ℤ`-algebras**: `ℤ` is a Jacobson ring
   (`isJacobsonRing_int`), every field of finite type over `ℤ` is finite
   (`finite_of_finiteType_int_field`), and every `ℤ`-derivation out of a finite field vanishes
   (`derivation_int_eq_zero_of_finite_field`).
2. **Transverse slicing for unramified diagonal**: given two ring maps `σ, τ : A →+* B`, a maximal
   ideal `𝔪` of `A` with finite residue field, a prime `𝔮` of `B` lying over `𝔪` along `σ`, étale
   coordinates `MvPolynomial (Fin n) A →+* B` over `τ`, and vanishing of `ℤ`-derivations killing
   both `σ(A)` and `τ(A)` (supplied by formal unramifiedness of `A ⊗[R₀] A →+* B`), there exist
   `g : Fin n → A` in `𝔪` and `h ∉ 𝔮` such that `A →+* Localization.Away h ⧸ (σ(g))` is étale
   (`exists_slice_etale_of_etale_mvPolynomial`).
3. **Stalk-wise unramifiedness descent along flat base change**: for a Cartesian square of schemes
   `IsPullback fst snd f g` with `Flat g`, formal unramifiedness of `snd.stalkMap z` descends to
   `f.stalkMap (fst z)` (`formallyUnramified_stalkMap_of_isPullback_flat`).

## Main declarations

- `TauCeti.AlgebraicGeometry.isJacobsonRing_int`: `ℤ` is a Jacobson ring.
- `TauCeti.AlgebraicGeometry.finite_of_finiteType_int_field`: every field of finite type over `ℤ`
  is finite.
- `TauCeti.AlgebraicGeometry.derivation_int_eq_zero_of_finite_field`: every `ℤ`-derivation out of
  a finite field vanishes.
- `TauCeti.AlgebraicGeometry.derivation_eq_zero_of_formallyUnramified_tensor`: vanishing of
  `ℤ`-derivations killing both factors of a formally unramified map `A ⊗[R₀] A →+* B`.
- `TauCeti.AlgebraicGeometry.exists_slice_etale_of_etale_mvPolynomial`: pure-algebra transverse
  slicing lemma producing an étale quotient of a localization away from `h ∉ 𝔮`.
- `TauCeti.AlgebraicGeometry.formallyUnramified_localization_of_tensor_flat`: pure-algebra descent
  of formal unramifiedness at localizations along flat base change.
- `TauCeti.AlgebraicGeometry.formallyUnramified_stalkMap_of_isPullback_flat`: scheme-theoretic
  stalk-wise descent of formal unramifiedness along flat base change.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct KaehlerDifferential

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-! ### 1. Finite Residue Fields of Finite-Type `ℤ`-Algebras -/

/-- The ring of integers `ℤ` is a Jacobson ring. -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    apply le_antisymm _ bot_le
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hx_mem : x ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_sInf.mp hx) ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hx_mem
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hx_mem
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
    omega
  · exact le_antisymm (sInf_le ⟨le_rfl, hP.isMaximal hbot⟩) Ideal.le_jacobson

/-- Every field of finite type over `ℤ` is finite. -/
theorem finite_of_finiteType_int_field (κ : Type*) [Field κ] [Algebra.FiniteType ℤ κ] :
    Finite κ := by
  have _ : IsJacobsonRing ℤ := isJacobsonRing_int
  have _ : Module.Finite ℤ κ := finite_of_finite_type_of_isJacobsonRing ℤ κ
  have _ : Algebra.IsIntegral ℤ κ := Algebra.IsIntegral.of_finite ℤ κ
  have hnot_char0 : ¬ CharZero κ := by
    intro h0
    have h2 : (2 : κ) ≠ 0 := by exact_mod_cast (by decide : (2 : ℤ) ≠ 0)
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) ((2 : κ)⁻¹)
    set n := p.natDegree
    have hmul : (2 : κ) ^ n * Polynomial.eval₂ (algebraMap ℤ κ) ((2 : κ)⁻¹) p = 0 := by
      rw [hp_eval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ] at hmul
    have hlead : (2 : κ) ^ n * ((algebraMap ℤ κ) (p.coeff n) * ((2 : κ)⁻¹) ^ n) = 1 := by
      rw [hp_monic.coeff_natDegree, map_one, one_mul, ← mul_pow, mul_inv_cancel₀ h2, one_pow]
    rw [hlead] at hmul
    have htail : ∑ i ∈ Finset.range n,
        (2 : κ) ^ n * ((algebraMap ℤ κ) (p.coeff i) * ((2 : κ)⁻¹) ^ i) =
        ((2 * ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - 1 - i) : ℤ) : κ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hexp : n = 1 + (n - 1 - i) + i := by omega
      have hpow : (2 : κ) ^ n * ((2 : κ)⁻¹) ^ i = 2 * (2 : κ) ^ (n - 1 - i) := by
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ h2, one_pow, mul_one]
      calc (2 : κ) ^ n * ((p.coeff i : κ) * ((2 : κ)⁻¹) ^ i)
          = (p.coeff i : κ) * ((2 : κ) ^ n * ((2 : κ)⁻¹) ^ i) := by ring
        _ = (p.coeff i : κ) * (2 * (2 : κ) ^ (n - 1 - i)) := by rw [hpow]
        _ = 2 * ((p.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by ring
    rw [htail] at hmul
    have hint : ((2 * ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - 1 - i) + 1 : ℤ) : κ) =
        ((0 : ℤ) : κ) := by
      rw [Int.cast_add, Int.cast_one, Int.cast_zero]
      exact hmul
    have heq : 2 * ∑ i ∈ Finset.range n, p.coeff i * (2 : ℤ) ^ (n - 1 - i) + 1 = 0 :=
      Int.cast_injective hint
    omega
  have hp_ne : ringChar κ ≠ 0 := by
    intro h0
    have _ : CharP κ 0 := h0 ▸ ringChar.charP κ
    exact hnot_char0 (CharP.charP_to_charZero κ)
  have hp_pos : 0 < ringChar κ := Nat.pos_of_ne_zero hp_ne
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := κ)
  let f : (s → Fin (ringChar κ)) → κ := fun c ↦ ∑ x ∈ s.attach, (c x : ℕ) • (x : κ)
  refine Finite.of_surjective f fun y ↦ ?_
  have hy : y ∈ Submodule.span ℤ (s : Set κ) := by rw [hs]; trivial
  rw [Submodule.mem_span_finset] at hy
  obtain ⟨g, -, hg⟩ := hy
  refine ⟨fun x ↦ ⟨(g x.1 % (ringChar κ : ℤ)).toNat, ?_⟩, ?_⟩
  · have hpos : (0 : ℤ) < (ringChar κ : ℤ) := Int.natCast_pos.mpr hp_pos
    have hnonneg : 0 ≤ g x.1 % (ringChar κ : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
    have hlt : g x.1 % (ringChar κ : ℤ) < (ringChar κ : ℤ) := Int.emod_lt_of_pos _ hpos
    omega
  · simp only [f, ← hg]
    rw [← Finset.sum_attach s (fun a ↦ g a • a)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpos : (0 : ℤ) < (ringChar κ : ℤ) := Int.natCast_pos.mpr hp_pos
    have hnonneg : 0 ≤ g x.1 % (ringChar κ : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
    have hcast : (((g x.1 % (ringChar κ : ℤ)).toNat : ℕ) : ℤ) = g x.1 % (ringChar κ : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hdiv : g x.1 = (ringChar κ : ℤ) * (g x.1 / (ringChar κ : ℤ)) +
        g x.1 % (ringChar κ : ℤ) := (Int.mul_ediv_add_emod _ _).symm
    have hchar : ((ringChar κ : ℕ) : κ) = 0 := ringChar.Nat.cast_ringChar
    rw [← natCast_zsmul, hcast, zsmul_eq_mul, zsmul_eq_mul]
    conv_rhs => rw [hdiv]
    push_cast
    rw [hchar, zero_mul, zero_add]

/-- Every `ℤ`-derivation out of a finite field vanishes identically. -/
theorem derivation_int_eq_zero_of_finite_field {κ L : Type*} [Field κ] [Finite κ]
    [CommRing L] [Algebra κ L] (D : Derivation ℤ κ L) : D = 0 := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  ext a
  have hpow : a ^ Fintype.card κ = a := FiniteField.pow_card a
  have hcard : (Fintype.card κ : κ) = 0 := by
    have h := addOrderOf_dvd_card (x := (1 : κ))
    obtain ⟨m, hm⟩ := h
    rw [← nsmul_one, hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hder : D a = Fintype.card κ • (a ^ (Fintype.card κ - 1) • D a) := by
    conv_lhs => rw [← hpow]
    exact D.leibniz_pow a (Fintype.card κ)
  rw [hder, ← Nat.cast_smul_eq_nsmul κ, hcard, zero_smul, zero_apply]

/-! ### 2. Pure-Algebra Transverse Slicing Lemma -/

/-- If `μ : A ⊗[R₀] A →+* B` is formally unramified and restricts to `σ` and `τ` on the two
factors, then any `ℤ`-derivation `D : Derivation ℤ B L` vanishing on `σ(A)` and `τ(A)` is zero. -/
theorem derivation_eq_zero_of_formallyUnramified_tensor {R₀ A B L : Type u}
    [CommRing R₀] [CommRing A] [CommRing B] [CommRing L]
    [Algebra R₀ A] [Algebra B L]
    (σ τ : A →+* B) (μ : A ⊗[R₀] A →+* B) (hμ : μ.FormallyUnramified)
    (hμL : ∀ a : A, μ (a ⊗ₜ[R₀] 1) = σ a) (hμR : ∀ a : A, μ (1 ⊗ₜ[R₀] a) = τ a)
    (D : Derivation ℤ B L) (hσ : ∀ a, D (σ a) = 0) (hτ : ∀ a, D (τ a) = 0) :
    D = 0 := by
  let _ : Algebra (A ⊗[R₀] A) B := μ.toAlgebra
  have _ : Algebra.FormallyUnramified (A ⊗[R₀] A) B := hμ
  let _ : Algebra (A ⊗[R₀] A) L := ((algebraMap B L).comp μ).toAlgebra
  have _ : IsScalarTower (A ⊗[R₀] A) B L := IsScalarTower.of_algebraMap_eq' rfl
  let D' : Derivation (A ⊗[R₀] A) B L :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun r b ↦ by
        change D (μ r * b) = algebraMap B L (μ r) * D b
        rw [D.leibniz, Algebra.smul_def, Algebra.smul_def]
        have hμr : D (μ r) = 0 := by
          refine TensorProduct.inductionOn r ?_ ?_
          · intro a₁ a₂
            have htmul : a₁ ⊗ₜ[R₀] a₂ = (a₁ ⊗ₜ[R₀] (1 : A)) * ((1 : A) ⊗ₜ[R₀] a₂) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            rw [htmul, map_mul, hμL, hμR, D.leibniz, hσ, hτ, smul_zero, smul_zero, add_zero]
          · intro x y hx hy
            rw [map_add, map_add, hx, hy, add_zero]
        rw [hμr, mul_zero, add_zero]
      leibniz' := D.leibniz
      map_one_eq_zero' := D.map_one_eq_zero }
  have hsub : Subsingleton (Derivation (A ⊗[R₀] A) B L) :=
    (KaehlerDifferential.linearMapEquivDerivation
      (R := A ⊗[R₀] A) (S := B) (M := L)).symm.subsingleton
  have h0 : D' = 0 := Subsingleton.elim D' 0
  ext b
  exact congrArg (fun (f : Derivation (A ⊗[R₀] A) B L) ↦ f b) h0

/-- **Pure-algebra transverse slicing lemma**: given `σ, τ : A →+* B`, a maximal ideal `𝔪 ⊆ A`
with finite residue field `A ⧸ 𝔪`, a prime `𝔮 ⊆ B` with `𝔮.comap σ = 𝔪`, étale coordinates
`ψ : MvPolynomial (Fin n) A →+* B` over `τ`, and vanishing of `ℤ`-derivations killing both
`σ(A)` and `τ(A)`, there exist `g : Fin n → A` in `𝔪` and `h ∉ 𝔮` such that the induced map
`A →+* Localization.Away h ⧸ (algebraMap B _ (σ (g i)))` along `τ` is étale. -/
theorem exists_slice_etale_of_etale_mvPolynomial {A B : Type u} [CommRing A] [CommRing B]
    (σ τ : A →+* B) (𝔪 : Ideal A) [𝔪.IsMaximal] [Finite (A ⧸ 𝔪)]
    (𝔮 : Ideal B) [𝔮.IsPrime] (hσ : 𝔮.comap σ = 𝔪)
    {n : ℕ} (ψ : MvPolynomial (Fin n) A →+* B)
    (hψC : ψ.comp MvPolynomial.C = τ) (hψ_et : ψ.Etale)
    (hder : ∀ (L : Type u) [Field L] [Algebra B L] (D : Derivation ℤ B L),
      (∀ a, D (σ a) = 0) → (∀ a, D (τ a) = 0) → D = 0) :
    ∃ (g : Fin n → A) (h : B), (∀ i, g i ∈ 𝔪) ∧ h ∉ 𝔮 ∧
      ((Ideal.Quotient.mk (Ideal.span (Set.range
        (fun i ↦ algebraMap B (Localization.Away h) (σ (g i)))))).comp
        ((algebraMap B (Localization.Away h)).comp τ)).Etale := by
  classical
  let _ : Algebra A B := τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) A) B := ψ.toAlgebra
  have _ : IsScalarTower A (MvPolynomial (Fin n) A) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (RingHom.congr_fun hψC a).symm
  have _ : Algebra.Etale (MvPolynomial (Fin n) A) B := hψ_et
  have _ : Algebra.Smooth (MvPolynomial (Fin n) A) B := inferInstance
  have _ : Algebra.Smooth A (MvPolynomial (Fin n) A) := inferInstance
  have _ : Algebra.Smooth A B := Algebra.Smooth.comp A (MvPolynomial (Fin n) A) B
  let b₀ : Module.Basis (Fin n) B Ω[B⁄A] :=
    TauCeti.kaehlerBasisOfFormallyEtale A (MvPolynomial (Fin n) A) B
      (KaehlerDifferential.mvPolynomialBasis A (Fin n))
  let L : Type u := 𝔮.ResidueField
  let coordL : Ω[B⁄A] →ₗ[B] (Fin n → L) :=
    LinearMap.pi fun i ↦
      (Algebra.linearMap B L).comp ((Finsupp.lapply i).comp b₀.repr.toLinearMap)
  let dMap : B → (Fin n → L) := fun b ↦ coordL (KaehlerDifferential.D A B b)
  have hspan : Submodule.span L (Set.range (fun a : 𝔪 ↦ dMap (σ a.1))) = ⊤ := by
    by_contra hne
    set M := Submodule.span L (Set.range (fun a : 𝔪 ↦ dMap (σ a.1)))
    obtain ⟨N, hMN⟩ := Submodule.exists_isCompl M
    have hNne : N ≠ ⊥ := by
      intro hbot
      rw [hbot] at hMN
      exact hne (by simpa using hMN.sup_eq_top)
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNne
    obtain ⟨N', hN'⟩ := Submodule.exists_isCompl (Submodule.span L {v})
    let φ₁ : (Fin n → L) →ₗ[L] (Submodule.span L {v}) := Submodule.projectionOnto _ _ hN'
    let e_v : L ≃ₗ[L] Submodule.span L {v} :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton L _ ⟨v, Submodule.subset_span rfl⟩)
        ⟨fun x y hxy ↦ by
          have hsub : (x - y) • v = 0 := by
            have := congrArg Subtype.val hxy
            simpa [sub_smul, sub_eq_zero] using this
          rcases smul_eq_zero.mp hsub with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hv0,
         fun ⟨w, hw⟩ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          exact ⟨c, rfl⟩⟩
    let φ : (Fin n → L) →ₗ[L] L :=
      e_v.symm.toLinearMap.comp (φ₁.comp (N.subtype.comp (Submodule.projectionOnto N M hMN.symm)))
    have hφ_M : ∀ x ∈ M, φ x = 0 := by
      intro x hx
      have h0 : Submodule.projectionOnto N M hMN.symm x = 0 :=
        Submodule.projectionOnto_apply_right hMN.symm ⟨x, hx⟩
      simp [φ, h0]
    have hφ_v : φ v = 1 := by
      have hv1 : Submodule.projectionOnto N M hMN.symm v = ⟨v, hvN⟩ :=
        Submodule.projectionOnto_apply_left hMN.symm ⟨v, hvN⟩
      have hv2 : φ₁ v = ⟨v, Submodule.subset_span rfl⟩ :=
        Submodule.projectionOnto_apply_left hN' ⟨v, Submodule.subset_span rfl⟩
      have h1 : e_v 1 = ⟨v, Submodule.subset_span rfl⟩ := Subtype.ext (one_smul L v)
      change e_v.symm (φ₁ ((Submodule.projectionOnto N M hMN.symm v : N) : Fin n → L)) = 1
      rw [hv1, hv2, ← h1, LinearEquiv.symm_apply_apply]
    let D_A : Derivation A B L :=
      (φ.restrictScalars B ∘ₗ coordL).compDer (KaehlerDifferential.D A B)
    let D_Z : Derivation ℤ B L := D_A.restrictScalars ℤ
    have hD_τ : ∀ a : A, D_Z (τ a) = 0 := fun a ↦ by
      change D_A (algebraMap A B a) = 0
      exact D_A.map_algebraMap a
    have hD_𝔪 : ∀ a ∈ 𝔪, D_Z (σ a) = 0 := fun a ha ↦ by
      change φ (dMap (σ a)) = 0
      exact hφ_M _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    let κ : Type u := A ⧸ 𝔪
    let _ : Field κ := Ideal.Quotient.field 𝔪
    let ι_κ : κ →+* L := Ideal.Quotient.lift 𝔪 ((algebraMap B L).comp σ) fun a ha ↦ by
      change algebraMap B 𝔮.ResidueField (σ a) = 0
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
      rw [← hσ] at ha
      exact ha
    let _ : Algebra κ L := ι_κ.toAlgebra
    let f_add : A →+ L := D_Z.toAddMonoidHom.comp σ.toAddMonoidHom
    have hf_add : ∀ a ∈ 𝔪, f_add a = 0 := hD_𝔪
    let D_κ_fun : κ →+ L := QuotientAddGroup.lift 𝔪.toAddSubgroup f_add hf_add
    let D_κ : Derivation ℤ κ L :=
      { toFun := D_κ_fun
        map_add' := D_κ_fun.map_add
        map_smul' := fun z x ↦ by
          change D_κ_fun (z • x) = z • D_κ_fun x
          exact map_zsmul D_κ_fun z x
        leibniz' := fun x y ↦ by
          refine Quotient.inductionOn₂' x y fun a b ↦ ?_
          change D_Z (σ (a * b)) =
            ι_κ (Ideal.Quotient.mk 𝔪 a) * D_Z (σ b) + ι_κ (Ideal.Quotient.mk 𝔪 b) * D_Z (σ a)
          rw [map_mul, D_Z.leibniz]
          simp only [Algebra.smul_def]
          rfl
        map_one_eq_zero' := by
          change D_Z (σ 1) = 0
          rw [map_one, D_Z.map_one_eq_zero] }
    have hD_κ0 : D_κ = 0 := derivation_int_eq_zero_of_finite_field D_κ
    have hD_σ : ∀ a : A, D_Z (σ a) = 0 := fun a ↦ by
      have := congrArg (fun (d : Derivation ℤ κ L) ↦ d (Ideal.Quotient.mk 𝔪 a)) hD_κ0
      exact this
    have hD_Z0 : D_Z = 0 := hder L D_Z hD_σ hD_τ
    have hφ_zero : φ = 0 := by
      apply (Pi.basisFun L (Fin n)).ext
      intro i
      have hi : dMap (ψ (MvPolynomial.X i)) = Pi.basisFun L (Fin n) i := by
        ext j
        have hb0 : b₀ i = KaehlerDifferential.D A B (ψ (MvPolynomial.X i)) := by
          simp [b₀, TauCeti.kaehlerBasisOfFormallyEtale_apply,
            KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
            RingHom.algebraMap_toAlgebra]
        change algebraMap B L (b₀.repr (KaehlerDifferential.D A B (ψ (MvPolynomial.X i))) j) =
          Pi.basisFun L (Fin n) i j
        rw [← hb0, b₀.repr_self, Pi.basisFun_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [Finsupp.single_eq_of_ne hij, Pi.single_eq_of_ne hij]
      have h0 := congrArg (fun (d : Derivation ℤ B L) ↦ d (ψ (MvPolynomial.X i))) hD_Z0
      change φ (dMap (ψ (MvPolynomial.X i))) = 0 at h0
      rw [hi] at h0
      simpa using h0
    have h0 : (1 : L) = 0 := by rw [← hφ_v, hφ_zero, LinearMap.zero_apply]
    exact one_ne_zero h0
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
    exists_linearIndependent L (Set.range (fun a : 𝔪 ↦ dMap (σ a.1)))
  rw [hspan] at hs_span
  let bL : Module.Basis s L (Fin n → L) :=
    Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_span.symm)
  have _ : Finite s := Module.Finite.finite_basis bL
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis bL
    have h2 : Module.finrank L (Fin n → L) = n := by simp
    omega
  let e : Fin n ≃ s := (Fintype.equivOfCardEq (by simp [hcard])).symm
  have hmem : ∀ i : Fin n, ∃ a : A, a ∈ 𝔪 ∧ dMap (σ a) = (e i).1 := fun i ↦ by
    obtain ⟨⟨a, ha⟩, heq⟩ := hs_sub (e i).2
    exact ⟨a, ha, heq⟩
  choose g hg_mem hg_eq using hmem
  let bL' : Module.Basis (Fin n) L (Fin n → L) := bL.reindex e.symm
  have hbL'_apply : ∀ i : Fin n, bL' i = dMap (σ (g i)) := fun i ↦ by
    simp [bL', bL, hg_eq i]
  let h : B := b₀.det (fun i ↦ KaehlerDifferential.D A B (σ (g i)))
  have hh_map : algebraMap B L h = (Pi.basisFun L (Fin n)).det bL' := by
    simp only [h, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext j i
    simp [Module.Basis.toMatrix_apply, hbL'_apply, dMap, coordL]
  have hh_not_mem : h ∉ 𝔮 := by
    intro hh_mem
    have h0 : algebraMap B L h = 0 := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
      exact hh_mem
    rw [hh_map] at h0
    exact ((Pi.basisFun L (Fin n)).isUnit_det bL').ne_zero h0
  refine ⟨g, h, hg_mem, hh_not_mem, ?_⟩
  let B_h := Localization.Away h
  have _ : Algebra.Etale B B_h := Algebra.Etale.of_isLocalizationAway h
  have _ : Algebra.Smooth B B_h := inferInstance
  have _ : Algebra.Smooth A B_h := Algebra.Smooth.comp A B B_h
  let b₁ : Module.Basis (Fin n) B_h Ω[B_h⁄A] :=
    TauCeti.kaehlerBasisOfFormallyEtale A B B_h b₀
  let v : Fin n → Ω[B_h⁄A] :=
    fun i ↦ KaehlerDifferential.D A B_h (algebraMap B B_h (σ (g i)))
  have hv_map : ∀ i,
      v i = KaehlerDifferential.map A A B B_h (KaehlerDifferential.D A B (σ (g i))) :=
    fun i ↦ (KaehlerDifferential.map_D A A B B_h (σ (g i))).symm
  have hdet_unit : IsUnit (b₁.det v) := by
    have hdet : b₁.det v = algebraMap B B_h h := by
      have : v = fun i ↦
          KaehlerDifferential.map A A B B_h (KaehlerDifferential.D A B (σ (g i))) :=
        funext hv_map
      rw [this, TauCeti.kaehlerBasisOfFormallyEtale_det_map]
    rw [hdet]
    exact IsLocalization.Away.algebraMap_isUnit h
  let M : Matrix (Fin n) (Fin n) B_h := b₁.toMatrix v
  have hM_det : IsUnit M.det := by
    rwa [← Module.Basis.det_apply]
  let f_lin : Ω[B_h⁄A] ≃ₗ[B_h] Ω[B_h⁄A] :=
    LinearEquiv.ofLinearMap (Matrix.toLin b₁ b₁ M) (Matrix.toLin b₁ b₁ M⁻¹)
      (by
        rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv M hM_det, Matrix.toLin_one])
      (by
        rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul M hM_det, Matrix.toLin_one])
  let b_v : Module.Basis (Fin n) B_h Ω[B_h⁄A] := b₁.map f_lin
  have hb_v : ∀ i, b_v i = KaehlerDifferential.D A B_h (algebraMap B B_h (σ (g i))) := fun i ↦ by
    change Matrix.toLin b₁ b₁ (b₁.toMatrix v) (b₁ i) = v i
    rw [Matrix.toLin_self]
    exact (b₁.sum_repr (v i))
  have het_alg : Algebra.Etale A
      (B_h ⧸ Ideal.span (Set.range (fun i ↦ algebraMap B B_h (σ (g i))))) :=
    b_v.etale_quotient_span_range hb_v
  exact RingHom.etale_algebraMap.mpr het_alg

/-! ### 3. Stalk-Wise Unramifiedness Descent Along Flat Base Change -/

/-- Pure-algebra stalk unramifiedness descent: if `R → R'` is flat, `T = S ⊗[R] R'`, `𝔭` is a
prime of `T` lying over `𝔮 = 𝔭.comap inl` of `S`, and `R' → T_𝔭` is formally unramified,
then `R → S_𝔮` is formally unramified. -/
theorem formallyUnramified_localization_of_tensor_flat {R S R' : Type u}
    [CommRing R] [CommRing S] [CommRing R'] [Algebra R S] [Algebra R R']
    [Module.Flat R R'] (𝔭 : Ideal (S ⊗[R] R')) [𝔭.IsPrime]
    (h : ((algebraMap (S ⊗[R] R') (Localization.AtPrime 𝔭)).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (B := R')).toRingHom).FormallyUnramified) :
    let 𝔮 : Ideal S :=
      𝔭.comap (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := R')).toRingHom
    have _ : 𝔮.IsPrime := Ideal.IsPrime.comap _
    Algebra.FormallyUnramified R (Localization.AtPrime 𝔮) := by
  intro 𝔮 h𝔮
  let inl : S →+* S ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := R')).toRingHom
  let inr : R' →+* S ⊗[R] R' :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R')).toRingHom
  let S_q := Localization.AtPrime 𝔮
  let T_p := Localization.AtPrime 𝔭
  let _ : Algebra R' (S ⊗[R] R') := inr.toAlgebra
  have _ : Algebra.FormallyUnramified R' T_p := by
    rw [← RingHom.formallyUnramified_algebraMap]
    exact h
  let α : S_q →+* T_p := Localization.localRingHom 𝔮 𝔭 inl rfl
  let _ : Algebra S_q T_p := α.toAlgebra
  have _ : IsScalarTower S S_q T_p := IsScalarTower.of_algebraMap_eq fun s ↦ by
    change algebraMap (S ⊗[R] R') T_p (s ⊗ₜ[R] 1) = α (algebraMap S S_q s)
    exact (Localization.localRingHom_to_map 𝔮 𝔭 inl rfl s).symm
  have _ : IsScalarTower R S S_q := inferInstance
  have _ : IsScalarTower R S_q T_p := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap (S ⊗[R] R') T_p (algebraMap R (S ⊗[R] R') r) =
      α (algebraMap S S_q (algebraMap R S r))
    rw [Localization.localRingHom_to_map 𝔮 𝔭 inl rfl (algebraMap R S r)]
    rfl
  have _ : IsLocalHom (algebraMap S_q T_p) := Localization.isLocalHom_localRingHom 𝔮 𝔭 inl rfl
  have _ : Module.Flat S (S ⊗[R] R') := inferInstance
  have _ : Module.Flat (S ⊗[R] R') T_p := IsLocalization.flat T_p 𝔭.primeCompl
  have _ : Module.Flat S T_p := Module.Flat.trans S (S ⊗[R] R') T_p
  have _ : Module.Flat S_q T_p :=
    (Module.flat_iff_of_isLocalization (R := S) (S := S_q) (p := 𝔮.primeCompl) (M := T_p)).mpr
      inferInstance
  have _ : Module.FaithfullyFlat S_q T_p := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let N := T_p ⊗[S_q] Ω[S_q⁄R]
  let iN : Ω[S_q⁄R] →ₗ[S_q] N :=
    { toFun := fun ω ↦ (1 : T_p) ⊗ₜ[S_q] ω
      map_add' := fun x y ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun r x ↦ by
        change (1 : T_p) ⊗ₜ[S_q] (r • x) = r • ((1 : T_p) ⊗ₜ[S_q] x)
        rw [TensorProduct.tmul_smul] }
  let D_Sq : Derivation R S_q N := iN.compDer (KaehlerDifferential.D R S_q)
  let inlTp : T_p →+* TrivSqZeroExt T_p N := TrivSqZeroExt.inlHom T_p N
  let inlAlgR : T_p →ₐ[R] TrivSqZeroExt T_p N :=
    { toRingHom := inlTp
      commutes' := fun _ ↦ rfl }
  let inlAlgR' : T_p →ₐ[R'] TrivSqZeroExt T_p N :=
    { toRingHom := inlTp
      commutes' := fun _ ↦ rfl }
  let g₁ : S_q →ₐ[R] TrivSqZeroExt T_p N :=
    { toFun := fun x ↦ TrivSqZeroExt.inl (α x) + TrivSqZeroExt.inr (D_Sq x)
      map_one' := by
        simp only [map_one, D_Sq.map_one_eq_zero, TrivSqZeroExt.inr_zero, add_zero,
          TrivSqZeroExt.inl_one]
      map_mul' := fun x y ↦ by
        ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, map_mul]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, add_zero, zero_add, op_smul_eq_smul, D_Sq.leibniz]
          congr 1
      map_zero' := by
        simp only [map_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
      map_add' := fun x y ↦ by
        ext <;> simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, add_zero, zero_add]
      commutes' := fun r ↦ by
        ext
        · change (TrivSqZeroExt.inl (α (algebraMap R S_q r)) +
              TrivSqZeroExt.inr (D_Sq (algebraMap R S_q r))).fst =
            (TrivSqZeroExt.inl (algebraMap R T_p r)).fst
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          exact (IsScalarTower.algebraMap_apply R S_q T_p r).symm
        · change (TrivSqZeroExt.inl (α (algebraMap R S_q r)) +
              TrivSqZeroExt.inr (D_Sq (algebraMap R S_q r))).snd =
            (TrivSqZeroExt.inl (algebraMap R T_p r)).snd
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, D_Sq.map_algebraMap] }
  let g_S : S →ₐ[R] TrivSqZeroExt T_p N := g₁.comp (IsScalarTower.toAlgHom R S S_q)
  let g_R' : R' →ₐ[R] TrivSqZeroExt T_p N :=
    inlAlgR.comp (IsScalarTower.toAlgHom R R' T_p)
  let g_T : S ⊗[R] R' →ₐ[R'] TrivSqZeroExt T_p N :=
    { toRingHom := (Algebra.TensorProduct.lift g_S g_R' fun _ _ ↦ Commute.all _ _).toRingHom
      commutes' := fun r' ↦ by
        change (Algebra.TensorProduct.lift g_S g_R' _) (1 ⊗ₜ[R] r') =
          TrivSqZeroExt.inl (algebraMap R' T_p r')
        simp [g_R', inlAlgR, inlTp] }
  have hfst_gT : ∀ t : S ⊗[R] R', (g_T t).fst = algebraMap (S ⊗[R] R') T_p t := by
    intro t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro s r'
      change (g_S s * g_R' r').fst = algebraMap (S ⊗[R] R') T_p (s ⊗ₜ[R] r')
      rw [TrivSqZeroExt.fst_mul]
      have hgS_fst : (g_S s).fst = α (algebraMap S S_q s) := by
        change (TrivSqZeroExt.inl (α (algebraMap S S_q s)) +
          TrivSqZeroExt.inr (D_Sq (algebraMap S S_q s))).fst = _
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      have hgR'_fst : (g_R' r').fst = algebraMap R' T_p r' := by
        change (TrivSqZeroExt.inl (algebraMap R' T_p r')).fst = _
        simp only [TrivSqZeroExt.fst_inl]
      rw [hgS_fst, hgR'_fst, Localization.localRingHom_to_map 𝔮 𝔭 inl rfl s]
      have hsr : s ⊗ₜ[R] r' = (s ⊗ₜ[R] (1 : R')) * ((1 : S) ⊗ₜ[R] r') := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsr, map_mul]
      rfl
    · intro x y hx hy
      rw [map_add, TrivSqZeroExt.fst_add, map_add, hx, hy]
  have hunit : ∀ y : 𝔭.primeCompl, IsUnit (g_T y.1) := fun y ↦ by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst_gT]
    exact IsLocalization.map_units T_p y
  let g_Tp : T_p →ₐ[R'] TrivSqZeroExt T_p N :=
    IsLocalization.liftAlgHom (M := 𝔭.primeCompl) (S := T_p) (f := g_T) hunit
  have hfst_gTp : (TrivSqZeroExt.fstHom R' T_p N).comp g_Tp = AlgHom.id R' T_p := by
    apply IsLocalization.algHom_ext 𝔭.primeCompl
    refine AlgHom.ext fun t ↦ ?_
    change (g_Tp (algebraMap (S ⊗[R] R') T_p t)).fst = algebraMap (S ⊗[R] R') T_p t
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact hfst_gT t
  have hfst_inl : (TrivSqZeroExt.fstHom R' T_p N).comp inlAlgR' = AlgHom.id R' T_p :=
    AlgHom.ext fun x ↦ by simp [inlAlgR', inlTp]
  have hker2 : (RingHom.ker (TrivSqZeroExt.fstHom R' T_p N).toRingHom) ^ 2 = ⊥ := by
    have heq : RingHom.ker (TrivSqZeroExt.fstHom R' T_p N).toRingHom =
        TrivSqZeroExt.kerIdeal T_p N := rfl
    rw [heq, TrivSqZeroExt.kerIdeal_sq]
  have hgTp_eq : g_Tp = inlAlgR' :=
    Algebra.FormallyUnramified.lift_unique_of_ringHom
      (TrivSqZeroExt.fstHom R' T_p N).toRingHom ⟨2, hker2⟩ g_Tp inlAlgR'
      (congrArg AlgHom.toRingHom (hfst_gTp.trans hfst_inl.symm))
  have hg1_eq : g₁ = inlAlgR.comp (IsScalarTower.toAlgHom R S_q T_p) := by
    apply IsLocalization.algHom_ext 𝔮.primeCompl
    refine AlgHom.ext fun s ↦ ?_
    change g₁ (algebraMap S S_q s) = inlAlgR (α (algebraMap S S_q s))
    have h1 : g₁ (algebraMap S S_q s) = g_T (s ⊗ₜ[R] 1) := by
      change g_S s = g_S s * g_R' 1
      rw [map_one, mul_one]
    have h2 : g_T (s ⊗ₜ[R] 1) = g_Tp (algebraMap (S ⊗[R] R') T_p (s ⊗ₜ[R] 1)) := by
      rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      rfl
    rw [h1, h2, hgTp_eq]
    change TrivSqZeroExt.inl (algebraMap (S ⊗[R] R') T_p (s ⊗ₜ[R] 1)) =
      TrivSqZeroExt.inl (α (algebraMap S S_q s))
    rw [Localization.localRingHom_to_map 𝔮 𝔭 inl rfl s]
    rfl
  have hD_zero : ∀ x : S_q, (1 : T_p) ⊗ₜ[S_q] KaehlerDifferential.D R S_q x = 0 := fun x ↦ by
    have hx := congrArg (fun (f : S_q →ₐ[R] TrivSqZeroExt T_p N) ↦ (f x).snd) hg1_eq
    change (TrivSqZeroExt.inl (α x) + TrivSqZeroExt.inr (D_Sq x)).snd =
      (TrivSqZeroExt.inl (α x)).snd at hx
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hx
    exact hx
  have hN_sub : Subsingleton N := by
    refine subsingleton_of_forall_eq 0 fun n ↦ ?_
    refine TensorProduct.inductionOn n ?_ ?_
    · intro t ω
      have hω : (1 : T_p) ⊗ₜ[S_q] ω = 0 := by
        have hmem : ω ∈ LinearMap.ker iN := by
          have htop : LinearMap.ker iN = ⊤ := by
            rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
            rintro _ ⟨x, rfl⟩
            exact hD_zero x
          rw [htop]
          trivial
        exact hmem
      calc t ⊗ₜ[S_q] ω = t • ((1 : T_p) ⊗ₜ[S_q] ω) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = 0 := by rw [hω, smul_zero]
    · intro x y hx hy
      rw [hx, hy, add_zero]
  have hΩ_sub : Subsingleton Ω[S_q⁄R] :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right S_q T_p (N := Ω[S_q⁄R])).mp hN_sub
  exact ⟨hΩ_sub⟩

/-- **Stalk-wise unramifiedness descent along flat base change**: for a Cartesian square of schemes
`IsPullback fst snd f g` with `Flat g`, if `snd.stalkMap z` is formally unramified, then
`f.stalkMap (fst z)` is formally unramified. -/
theorem formallyUnramified_stalkMap_of_isPullback_flat {P X Y' Y : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hpb : IsPullback fst snd f g) [Flat g] (z : P)
    (hz : (snd.stalkMap z).hom.FormallyUnramified) :
    (f.stalkMap (fst z)).hom.FormallyUnramified := by
  have hw : fst ≫ f = snd ≫ g := hpb.w
  have hfy : f (fst z) = g (snd z) := by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun k : P ⟶ Y ↦ k z) hw
  obtain ⟨_, ⟨(U_Y : Y.Opens), hU_Y, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (fst z))) isOpen_univ
  have hU_Y : IsAffineOpen U_Y := hU_Y
  obtain ⟨_, ⟨(U_X : X.Opens), hU_X, rfl⟩, hxz, hUX_le⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hy (U_Y.2.preimage f.continuous)
  have hU_X : IsAffineOpen U_X := hU_X
  obtain ⟨_, ⟨(U_Y' : Y'.Opens), hU_Y', rfl⟩, hyz, hUY'_le⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (hfy ▸ hy) (U_Y.2.preimage g.continuous)
  have hU_Y' : IsAffineOpen U_Y' := hU_Y'
  let R := Γ(Y, U_Y)
  let S := Γ(X, U_X)
  let R' := Γ(Y', U_Y')
  let φ : R ⟶ S := f.appLE U_Y U_X hUX_le
  let ψ : R ⟶ R' := g.appLE U_Y U_Y' hUY'_le
  let _ : Algebra R S := φ.hom.toAlgebra
  let _ : Algebra R R' := ψ.hom.toAlgebra
  have _ : Module.Flat R R' :=
    HasRingHomProperty.appLE @Flat (f := g) ‹_› ⟨U_Y, hU_Y⟩ ⟨U_Y', hU_Y'⟩ hUY'_le
  let f₀ : Spec S ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g₀ : Spec R' ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let e_pb : pullback f₀ g₀ ≅ Spec (CommRingCat.of (S ⊗[R] R')) :=
    pullbackSpecIso R S R'
  have hf₀ : hU_X.fromSpec ≫ f = f₀ ≫ hU_Y.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU_Y hU_X hUX_le).symm
  have hg₀ : hU_Y'.fromSpec ≫ g = g₀ ≫ hU_Y.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec g hU_Y hU_Y' hUY'_le).symm
  have hj_comm : pullback.fst f₀ g₀ ≫ hU_X.fromSpec ≫ f =
      pullback.snd f₀ g₀ ≫ hU_Y'.fromSpec ≫ g := by
    rw [hf₀, hg₀, pullback.condition_assoc]
  let U_P : P.Opens := fst ⁻¹ᵁ U_X ⊓ snd ⁻¹ᵁ U_Y'
  have hz_UP : z ∈ U_P := ⟨hxz, hyz⟩
  let p₁ : U_P.toScheme ⟶ U_X.toScheme :=
    IsOpenImmersion.lift U_X.ι (U_P.ι ≫ fst) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact x.2.1)
  let p₂ : U_P.toScheme ⟶ U_Y'.toScheme :=
    IsOpenImmersion.lift U_Y'.ι (U_P.ι ≫ snd) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact x.2.2)
  have hp₁ : p₁ ≫ U_X.ι = U_P.ι ≫ fst := IsOpenImmersion.lift_fac _ _ _
  have hp₂ : p₂ ≫ U_Y'.ι = U_P.ι ≫ snd := IsOpenImmersion.lift_fac _ _ _
  have hfwd_comm : (p₁ ≫ hU_X.isoSpec.hom) ≫ f₀ = (p₂ ≫ hU_Y'.isoSpec.hom) ≫ g₀ := by
    rw [← cancel_mono hU_Y.fromSpec, Category.assoc, Category.assoc, ← hf₀,
      Category.assoc, Category.assoc, ← hg₀,
      IsAffineOpen.isoSpec_hom_fromSpec_assoc, IsAffineOpen.isoSpec_hom_fromSpec_assoc,
      ← Category.assoc, hp₁, ← Category.assoc, hp₂, Category.assoc, Category.assoc, hw]
  let fwd : U_P.toScheme ⟶ pullback f₀ g₀ :=
    pullback.lift (p₁ ≫ hU_X.isoSpec.hom) (p₂ ≫ hU_Y'.isoSpec.hom) hfwd_comm
  let ι_P : pullback f₀ g₀ ⟶ P :=
    hpb.lift (pullback.fst f₀ g₀ ≫ hU_X.fromSpec) (pullback.snd f₀ g₀ ≫ hU_Y'.fromSpec)
      (by simpa only [Category.assoc] using hj_comm)
  have hι_fst : ι_P ≫ fst = pullback.fst f₀ g₀ ≫ hU_X.fromSpec := hpb.lift_fst _ _ _
  have hι_snd : ι_P ≫ snd = pullback.snd f₀ g₀ ≫ hU_Y'.fromSpec := hpb.lift_snd _ _ _
  let bwd : pullback f₀ g₀ ⟶ U_P.toScheme :=
    IsOpenImmersion.lift U_P.ι ι_P (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨?_, ?_⟩
      · change fst (ι_P x) ∈ (U_X : Set X)
        have h1 : fst (ι_P x) = hU_X.fromSpec (pullback.fst f₀ g₀ x) := by
          simpa [Scheme.Hom.comp_apply] using congrArg (fun k : pullback f₀ g₀ ⟶ X ↦ k x) hι_fst
        rw [h1, ← IsAffineOpen.range_fromSpec hU_X]
        exact Set.mem_range_self _
      · change snd (ι_P x) ∈ (U_Y' : Set Y')
        have h2 : snd (ι_P x) = hU_Y'.fromSpec (pullback.snd f₀ g₀ x) := by
          simpa [Scheme.Hom.comp_apply] using congrArg (fun k : pullback f₀ g₀ ⟶ Y' ↦ k x) hι_snd
        rw [h2, ← IsAffineOpen.range_fromSpec hU_Y']
        exact Set.mem_range_self _)
  have hbwd_fac : bwd ≫ U_P.ι = ι_P := IsOpenImmersion.lift_fac _ _ _
  let e_fb : U_P.toScheme ≅ pullback f₀ g₀ :=
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        rw [← cancel_mono U_P.ι, Category.assoc, hbwd_fac, Category.id_comp]
        refine hpb.hom_ext ?_ ?_
        · rw [Category.assoc, hι_fst, pullback.lift_fst_assoc, Category.assoc,
            IsAffineOpen.isoSpec_hom_fromSpec, hp₁]
        · rw [Category.assoc, hι_snd, pullback.lift_snd_assoc, Category.assoc,
            IsAffineOpen.isoSpec_hom_fromSpec, hp₂]
      inv_hom_id := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono hU_X.fromSpec,
            Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hp₁,
            ← Category.assoc, hbwd_fac, hι_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono hU_Y'.fromSpec,
            Category.assoc, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hp₂,
            ← Category.assoc, hbwd_fac, hι_snd] }
  let e_UP : U_P.toScheme ≅ Spec (CommRingCat.of (S ⊗[R] R')) := e_fb ≪≫ e_pb
  let inl : S →+* S ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := R')).toRingHom
  let inr : R' →+* S ⊗[R] R' :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R')).toRingHom
  have he_fst : e_UP.inv ≫ U_P.ι ≫ fst = Spec.map (CommRingCat.ofHom inl) ≫ hU_X.fromSpec := by
    change ((pullbackSpecIso R S R').inv ≫ bwd) ≫ U_P.ι ≫ fst = _
    rw [Category.assoc, ← Category.assoc bwd U_P.ι fst, hbwd_fac, hι_fst,
      pullbackSpecIso_inv_fst_assoc]
    rfl
  have he_snd : e_UP.inv ≫ U_P.ι ≫ snd = Spec.map (CommRingCat.ofHom inr) ≫ hU_Y'.fromSpec := by
    change ((pullbackSpecIso R S R').inv ≫ bwd) ≫ U_P.ι ≫ snd = _
    rw [Category.assoc, ← Category.assoc bwd U_P.ι snd, hbwd_fac, hι_snd,
      pullbackSpecIso_inv_snd_assoc]
    rfl
  let 𝔭 : Spec (CommRingCat.of (S ⊗[R] R')) := e_UP.hom ⟨z, hz_UP⟩
  have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  have h𝔭_inv : (e_UP.inv ≫ U_P.ι) 𝔭 = z := by
    have h1 : e_UP.inv 𝔭 = ⟨z, hz_UP⟩ := by
      have h0 := congrArg (fun k : U_P.toScheme ⟶ U_P.toScheme ↦ k ⟨z, hz_UP⟩) e_UP.hom_inv_id
      change e_UP.inv (e_UP.hom ⟨z, hz_UP⟩) = ⟨z, hz_UP⟩ at h0
      exact h0
    rw [Scheme.Hom.comp_apply, h1]
    rfl
  have hst_snd : ((e_UP.inv ≫ U_P.ι ≫ snd).stalkMap 𝔭).hom.FormallyUnramified := by
    rw [← Category.assoc]
    exact (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff
      (e_UP.inv ≫ U_P.ι) snd 𝔭).mpr (h𝔭_inv.symm ▸ hz)
  have hst_inr : ((Spec.map (CommRingCat.ofHom inr)).stalkMap 𝔭).hom.FormallyUnramified := by
    rw [he_snd, Scheme.Hom.stalkMap_comp] at hst_snd
    exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso
      (hU_Y'.fromSpec.stalkMap (Spec.map (CommRingCat.ofHom inr) 𝔭))
      ((Spec.map (CommRingCat.ofHom inr)).stalkMap 𝔭)).mp hst_snd
  have hunram_p :
      ((algebraMap (S ⊗[R] R') (Localization.AtPrime 𝔭.asIdeal)).comp inr).FormallyUnramified := by
    let _ : Algebra R' (S ⊗[R] R') := inr.toAlgebra
    have h1 := (formallyUnramified_stalkMap_specMap_iff (R := R') (S := S ⊗[R] R') 𝔭).mp hst_inr
    exact RingHom.formallyUnramified_algebraMap.mpr h1
  have hunram_q := formallyUnramified_localization_of_tensor_flat (R := R) (S := S) (R' := R')
    𝔭.asIdeal hunram_p
  let 𝔮 : Spec S := Spec.map (CommRingCat.ofHom inl) 𝔭
  have hst_f0 : (f₀.stalkMap 𝔮).hom.FormallyUnramified :=
    (formallyUnramified_stalkMap_specMap_iff (R := R) (S := S) 𝔮).mpr hunram_q
  have hjX_q : hU_X.fromSpec 𝔮 = fst z := by
    have h1 := congrArg (fun k : Spec (CommRingCat.of (S ⊗[R] R')) ⟶ X ↦ k 𝔭) he_fst
    have h2 : (e_UP.inv ≫ U_P.ι ≫ fst) 𝔭 = fst z := by
      rw [← Category.assoc, Scheme.Hom.comp_apply, h𝔭_inv]
    rw [h2] at h1
    rw [Scheme.Hom.comp_apply] at h1
    exact h1.symm
  have hst_comp : ((hU_X.fromSpec ≫ f).stalkMap 𝔮).hom.FormallyUnramified := by
    rw [hf₀, Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso
      (hU_Y.fromSpec.stalkMap (f₀ 𝔮)) (f₀.stalkMap 𝔮)).mpr hst_f0
  have hres := (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff
    hU_X.fromSpec f 𝔮).mp hst_comp
  rwa [hjX_q] at hres

end TauCeti.AlgebraicGeometry
