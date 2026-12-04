module

public import PaperLib.NumberTheory.ModularityLifting.EulerValuations

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Kolyvagin Derivatives and Hilbert 90 Descent

This module constructs the Kolyvagin derivative operators `D_S` and the descended classes
`κ(S) ∈ (realCyclotomicField p)ˣ` from the cyclotomic Euler system `eulerAlphaUnit`:

* `kolyWeight` and `kolyDeriv`: the order-independent Kolyvagin derivative operator `D_S` on
  `(eulerRealField p S)ˣ`, together with the telescoping identity
  `(σ_g • D_q(z)) * N_q(z) = z ^ (q - 1) * D_q(z)`.
* `kolyKappa` and `kolyBeta`: Hilbert 90 descent of `D_S(α_S)` to `κ(S) ∈ (realCyclotomicField p)ˣ`
  with `D_S(α_S) = ι(κ(S)) * β(S) ^ (p ^ m)`.
* `kolyKappa_empty_mod_pow` and `kolyBeta_gal_insert`: base case congruence and the Galois
  action identity on `β(insert q S)` needed for the ramified valuation law.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

public section

namespace Iwasawa

/-! ### 1. Embeddings, Galois Factorization, and the Kolyvagin Derivative Operator -/

/-- Canonical `ℚ`-algebra embedding `realCyclotomicField p →ₐ[ℚ] eulerRealField p S`. -/
noncomputable def eulerBaseEmbed (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : Finset ℕ) :
    realCyclotomicField p →ₐ[ℚ] eulerRealField p S :=
  (IntermediateField.inclusion (eulerRealField_mono p (Finset.empty_subset S))).comp
    (eulerRealEquivEmpty p hp3).toAlgHom

/-- Canonical `ℚ`-algebra inclusion `eulerRealField p S →ₐ[ℚ] eulerRealField p T` for `S ⊆ T`. -/
noncomputable def eulerSubEmbed (p : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    eulerRealField p S →ₐ[ℚ] eulerRealField p T :=
  IntermediateField.inclusion (eulerRealField_mono p hST)

@[simp]
lemma eulerBaseEmbed_coe {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (S : Finset ℕ)
    (x : realCyclotomicField p) :
    ((eulerBaseEmbed p hp3 S x : eulerRealField p S) : ℂ) =
      (eulerRealEquivEmpty p hp3 x : ℂ) := by
  rfl

@[simp]
lemma eulerSubEmbed_coe {p : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) (x : eulerRealField p S) :
    ((eulerSubEmbed p hST x : eulerRealField p T) : ℂ) = (x : ℂ) := by
  rfl

lemma eulerSubEmbed_comp_baseEmbed {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S T : Finset ℕ}
    (hST : S ⊆ T) (x : realCyclotomicField p) :
    eulerSubEmbed p hST (eulerBaseEmbed p hp3 S x) = eulerBaseEmbed p hp3 T x :=
  Subtype.ext rfl

/-- Canonical `ℚ`-algebra equivalence `realCyclotomicField p ≃ₐ[ℚ] eulerRealSub p ∅`. -/
noncomputable def eulerBaseSubEquiv (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : Finset ℕ) :
    realCyclotomicField p ≃ₐ[ℚ] eulerRealSub p (Finset.empty_subset S) :=
  (eulerRealEquivEmpty p hp3).trans (eulerRealSubEquiv p (Finset.empty_subset S))

lemma eulerBaseEmbed_eq_algebraMap_subEquiv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (S : Finset ℕ)
    (x : realCyclotomicField p) :
    eulerBaseEmbed p hp3 S x =
      algebraMap (eulerRealSub p (Finset.empty_subset S)) (eulerRealField p S)
        (eulerBaseSubEquiv p hp3 S x) :=
  Subtype.ext (eulerRealSubEquiv_coe p (Finset.empty_subset S) (eulerRealEquivEmpty p hp3 x)).symm

lemma eulerSubEmbed_eq_algebraMap_subEquiv {p : ℕ} {S T : Finset ℕ} (hST : S ⊆ T)
    (x : eulerRealField p S) :
    eulerSubEmbed p hST x =
      algebraMap (eulerRealSub p hST) (eulerRealField p T) (eulerRealSubEquiv p hST x) :=
  Subtype.ext (eulerRealSubEquiv_coe p hST x).symm

/-- Product decomposition `(ZMod q)ˣ × (ZMod (eulerCond S))ˣ ≃* (ZMod (eulerCond (insert q S)))ˣ`
for a prime `q ∉ S`. -/
noncomputable def eulerCondInsertEquiv {p q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) :
    (ZMod q)ˣ × (ZMod (eulerCond S))ˣ ≃* (ZMod (eulerCond (insert q S)))ˣ :=
  (zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm.trans
    (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm

lemma zmod_unitsMap_eulerCondInsertEquiv_q {p q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (c : (ZMod q)ˣ) (b : (ZMod (eulerCond S))ˣ) :
    ZMod.unitsMap (dvd_eulerCond_of_mem (Finset.mem_insert_self q S))
      (eulerCondInsertEquiv hq hqS hS (c, b)) = c := by
  apply Units.ext
  have hneT : NeZero (eulerCond (insert q S)) :=
    ⟨by rw [eulerCond_insert hqS]; exact mul_ne_zero hq.ne_zero (eulerCond_ne_zero hS)⟩
  have hneQ : NeZero q := ⟨hq.ne_zero⟩
  have hneP : NeZero (q * eulerCond S) := ⟨mul_ne_zero hq.ne_zero (eulerCond_ne_zero hS)⟩
  let u := (zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm (c, b)
  have hu1 : ZMod.unitsMap (dvd_mul_right q (eulerCond S)) u = c := by
    rw [← zmodUnitsProdEquiv_fst (coprime_of_prime_not_mem_eulerCond hq hS hqS)]
    simp [u]
  have hcomp :
      (ZMod.castHom (dvd_eulerCond_of_mem (Finset.mem_insert_self q S)) (ZMod q)).comp
        (ZMod.ringEquivCongr (eulerCond_insert hqS)).symm.toRingHom =
      ZMod.castHom (dvd_mul_right q (eulerCond S)) (ZMod q) :=
    Subsingleton.elim _ _
  have hval := RingHom.congr_fun hcomp (u : ZMod (q * eulerCond S))
  change (ZMod.castHom (dvd_eulerCond_of_mem (Finset.mem_insert_self q S)) (ZMod q))
    ((ZMod.ringEquivCongr (eulerCond_insert hqS)).symm.toRingHom (u : ZMod (q * eulerCond S))) =
    (c : ZMod q)
  rw [RingHom.comp_apply] at hval
  exact hval.trans (congrArg Units.val hu1)

lemma zmod_unitsMap_eulerCondInsertEquiv_mem {p q ℓ : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) (hℓ : ℓ ∈ S)
    (c : (ZMod q)ˣ) (b : (ZMod (eulerCond S))ˣ) :
    ZMod.unitsMap (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓ))
      (eulerCondInsertEquiv hq hqS hS (c, b)) =
      ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b := by
  apply Units.ext
  have hneT : NeZero (eulerCond (insert q S)) :=
    ⟨by rw [eulerCond_insert hqS]; exact mul_ne_zero hq.ne_zero (eulerCond_ne_zero hS)⟩
  have hneℓ : NeZero ℓ := ⟨(hS.prime_of_mem hℓ).ne_zero⟩
  have hneS : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  have hneP : NeZero (q * eulerCond S) := ⟨mul_ne_zero hq.ne_zero (eulerCond_ne_zero hS)⟩
  let u := (zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm (c, b)
  have hu2 : ZMod.unitsMap (dvd_mul_left (eulerCond S) q) u = b := by
    rw [← zmodUnitsProdEquiv_snd (coprime_of_prime_not_mem_eulerCond hq hS hqS)]
    simp [u]
  have hcomp :
      (ZMod.castHom (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓ)) (ZMod ℓ)).comp
        (ZMod.ringEquivCongr (eulerCond_insert hqS)).symm.toRingHom =
      (ZMod.castHom (dvd_eulerCond_of_mem hℓ) (ZMod ℓ)).comp
        (ZMod.castHom (dvd_mul_left (eulerCond S) q) (ZMod (eulerCond S))) :=
    Subsingleton.elim _ _
  have hval := RingHom.congr_fun hcomp (u : ZMod (q * eulerCond S))
  change (ZMod.castHom (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓ)) (ZMod ℓ))
    ((ZMod.ringEquivCongr (eulerCond_insert hqS)).symm.toRingHom (u : ZMod (q * eulerCond S))) =
    (ZMod.castHom (dvd_eulerCond_of_mem hℓ) (ZMod ℓ)) (b : ZMod (eulerCond S))
  rw [RingHom.comp_apply, RingHom.comp_apply] at hval
  exact hval.trans (congrArg (ZMod.castHom (dvd_eulerCond_of_mem hℓ) (ZMod ℓ))
    (congrArg Units.val hu2))

lemma zmod_eulerCond_ext {p : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    {b₁ b₂ : (ZMod (eulerCond S))ˣ}
    (h : ∀ ℓ (hℓ : ℓ ∈ S),
      ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b₁ = ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b₂) :
    b₁ = b₂ := by
  classical
  induction S using Finset.induction with
  | empty =>
    have : eulerCond ∅ = 1 := eulerCond_empty
    apply Units.ext
    have hsub : Subsingleton (ZMod (eulerCond ∅)) := by rw [this]; infer_instance
    exact Subsingleton.elim _ _
  | insert q S hqS ih =>
    have hq : q.Prime := hS.prime_of_mem (Finset.mem_insert_self q S)
    have hS' : IsDistinctPrimeSet p S := hS.subset (Finset.subset_insert q S)
    let eT := eulerCondInsertEquiv hq hqS hS'
    obtain ⟨⟨c₁, d₁⟩, rfl⟩ := eT.surjective b₁
    obtain ⟨⟨c₂, d₂⟩, rfl⟩ := eT.surjective b₂
    have hc : c₁ = c₂ := by
      have hq' := h q (Finset.mem_insert_self q S)
      rwa [zmod_unitsMap_eulerCondInsertEquiv_q, zmod_unitsMap_eulerCondInsertEquiv_q] at hq'
    have hd : d₁ = d₂ := ih hS' fun ℓ hℓ ↦ by
      have hℓ' := h ℓ (Finset.mem_insert_of_mem hℓ)
      rwa [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS' hℓ,
        zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS' hℓ] at hℓ'
    rw [hc, hd]

lemma eulerGalRel_insert_inl {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) (c : (ZMod q)ˣ) :
    eulerGalRel (hS.insert hq hqp) (eulerCondInsertEquiv hq hqS hS (c, 1)) =
      eulerGalInsert hq hqp hqS hS c := by
  let T := insert q S
  have hT := hS.insert hq hqp
  let K0 := eulerRealSub p (Finset.empty_subset T)
  let σ : Gal(eulerRealField p T/ℚ) := eulerGalInsert hq hqp hqS hS c
  let σRel : Gal(eulerRealField p T/K0) :=
    { toRingEquiv := σ.toRingEquiv
      commutes' := fun y ↦ by
        let y0 : eulerRealField p ∅ := (eulerRealSubEquiv p (Finset.empty_subset T)).symm y
        let yS : eulerRealField p S := eulerSubEmbed p (Finset.empty_subset S) y0
        have hy_eq : (y : eulerRealField p T) = ⟨yS.1, eulerRealField_mono p
            (Finset.subset_insert q S) yS.2⟩ := by
          apply Subtype.ext
          change ((y : eulerRealField p T) : ℂ) = (y0 : ℂ)
          rw [← eulerRealSubEquiv_coe p (Finset.empty_subset T) y0,
            AlgEquiv.apply_symm_apply]
        apply Subtype.ext
        change ((σ (y : eulerRealField p T) : eulerRealField p T) : ℂ) =
          ((y : eulerRealField p T) : ℂ)
        rw [hy_eq]
        exact eulerGalInsert_fixes_sub hq hqp hqS hS c yS }
  obtain ⟨b, hb⟩ := (eulerGalRelEquiv hp3 hT).surjective σRel
  have hb_eq : b = eulerCondInsertEquiv hq hqS hS (c, 1) := by
    apply zmod_eulerCond_ext hT
    intro ℓ hℓ
    have hℓ_prime : ℓ.Prime := hT.prime_of_mem hℓ
    have hζ : (zetaComplex ℓ) ^ (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b : ZMod ℓ).val =
        (zetaComplex ℓ) ^ (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ)
          (eulerCondInsertEquiv hq hqS hS (c, 1)) : ZMod ℓ).val := by
      let zℓ : eulerRealField p T := ⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p hℓ⟩
      have h1 : (eulerGalRel hT b zℓ : ℂ) = (σ zℓ : ℂ) := by
        rw [← eulerGalRelEquiv_apply hp3 hT b zℓ, hb]; rfl
      rw [← eulerGalRel_apply_zeta hT b hℓ, h1]
      by_cases hℓq : ℓ = q
      · subst hℓq
        rw [zmod_unitsMap_eulerCondInsertEquiv_q]
        exact eulerGalInsert_apply_zeta_q hq hqp hqS hS c
      · have hℓS : ℓ ∈ S := (Finset.mem_insert.mp hℓ).resolve_left hℓq
        rw [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS hℓS, map_one]
        have hfix := eulerGalInsert_fixes_sub hq hqp hqS hS c
          ⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p hℓS⟩
        have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
        have hval1 : ((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val = 1 := by
          have : Fact ℓ.Prime := ⟨hℓ_prime⟩
          exact ZMod.val_one ℓ
        rw [hval1, pow_one]
        exact hfix
    have hprim := isPrimitiveRoot_zetaComplex hℓ_prime.ne_zero
    have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
    have hmod := hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hζ
    apply Units.ext
    exact ZMod.val_injective ℓ hmod
  ext x
  rw [← hb_eq, ← eulerGalRelEquiv_apply hp3 hT b x, hb]
  rfl

lemma eulerGalRel_insert_inr_coe {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (b : (ZMod (eulerCond S))ˣ) (x : eulerRealField p S) :
    eulerGalRel (hS.insert hq hqp) (eulerCondInsertEquiv hq hqS hS (1, b))
      (eulerSubEmbed p (Finset.subset_insert q S) x) =
      eulerSubEmbed p (Finset.subset_insert q S) (eulerGalRel hS b x) := by
  let T := insert q S
  have hT := hS.insert hq hqp
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerRealField p T) := isAbelianGalois_eulerRealField hT
  let KS := eulerRealSub p (Finset.subset_insert q S)
  let eKS := eulerRealSubEquiv p (Finset.subset_insert q S)
  have : IsGalois ℚ KS := IsGalois.of_algEquiv eKS
  let σT : Gal(eulerRealField p T/ℚ) := eulerGalRel hT (eulerCondInsertEquiv hq hqS hS (1, b))
  let τS : Gal(eulerRealField p S/ℚ) := (AlgEquiv.autCongr eKS.symm) (σT.restrictNormal KS)
  have hτS_coe : ∀ y : eulerRealField p S,
      (τS y : ℂ) = ((σT (eulerSubEmbed p (Finset.subset_insert q S) y) :
        eulerRealField p T) : ℂ) := by
    intro y
    have hcomm := AlgEquiv.restrictNormal_commutes σT KS (eKS y)
    have hval : (τS y : ℂ) =
        (((σT.restrictNormal KS (eKS y) : KS) : eulerRealField p T) : ℂ) := by
      change (eKS.symm (σT.restrictNormal KS (eKS.symm.symm y)) : ℂ) = _
      have hsymm : eKS.symm.symm y = eKS y :=
        eKS.symm.injective (by rw [eKS.symm.apply_symm_apply, eKS.symm_apply_apply])
      rw [hsymm, ← eulerRealSubEquiv_coe p (Finset.subset_insert q S), eKS.apply_symm_apply]
    rw [hval, eulerSubEmbed_eq_algebraMap_subEquiv]
    exact congrArg (fun z : eulerRealField p T ↦ (z : ℂ)) hcomm
  let K0 := eulerRealSub p (Finset.empty_subset S)
  let τRel : Gal(eulerRealField p S/K0) :=
    { toRingEquiv := τS.toRingEquiv
      commutes' := fun y ↦ by
        apply Subtype.ext
        change (τS (y : eulerRealField p S) : ℂ) = ((y : eulerRealField p S) : ℂ)
        rw [hτS_coe]
        let y0 : eulerRealField p ∅ := (eulerRealSubEquiv p (Finset.empty_subset S)).symm y
        have hy_eq : eulerSubEmbed p (Finset.subset_insert q S) (y : eulerRealField p S) =
            ⟨y0.1, eulerRealField_mono p (Finset.empty_subset T) y0.2⟩ := by
          apply Subtype.ext
          change ((y : eulerRealField p S) : ℂ) = (y0 : ℂ)
          rw [← eulerRealSubEquiv_coe p (Finset.empty_subset S) y0, AlgEquiv.apply_symm_apply]
        have hy_val : ((y : eulerRealField p S) : ℂ) = (y0 : ℂ) := by
          rw [← eulerRealSubEquiv_coe p (Finset.empty_subset S) y0, AlgEquiv.apply_symm_apply]
        rw [hy_eq, hy_val]
        exact eulerGalRel_fixes_empty hT _ y0 }
  obtain ⟨b', hb'⟩ := (eulerGalRelEquiv hp3 hS).surjective τRel
  have hb'_eq : b' = b := by
    apply zmod_eulerCond_ext hS
    intro ℓ hℓ
    have hℓ_prime : ℓ.Prime := hS.prime_of_mem hℓ
    have hζ : (zetaComplex ℓ) ^ (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b' : ZMod ℓ).val =
        (zetaComplex ℓ) ^ (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b : ZMod ℓ).val := by
      let zℓ : eulerRealField p S := ⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p hℓ⟩
      have h1 : (eulerGalRel hS b' zℓ : ℂ) = (τS zℓ : ℂ) := by
        rw [← eulerGalRelEquiv_apply hp3 hS b' zℓ, hb']; rfl
      rw [← eulerGalRel_apply_zeta hS b' hℓ, h1, hτS_coe]
      change ((σT ⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p
        (Finset.mem_insert_of_mem hℓ)⟩ : eulerRealField p T) : ℂ) = _
      rw [eulerGalRel_apply_zeta hT _ (Finset.mem_insert_of_mem hℓ),
        zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS hℓ]
    have hprim := isPrimitiveRoot_zetaComplex hℓ_prime.ne_zero
    have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
    have hmod := hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hζ
    apply Units.ext
    exact ZMod.val_injective ℓ hmod
  apply Subtype.ext
  have h1 : (eulerGalRel hS b x : ℂ) = (τS x : ℂ) := by
    rw [← hb'_eq, ← eulerGalRelEquiv_apply hp3 hS b' x, hb']; rfl
  exact (h1.trans (hτS_coe x)).symm

/-- Product of discrete logarithms `∏ ℓ ∈ S, dlog_ℓ(b mod ℓ)` defining the weight of `b` in the
canonical order-independent Kolyvagin derivative operator `D_S`. -/
noncomputable def kolyWeight {p : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (b : (ZMod (eulerCond S))ˣ) : ℕ :=
  ∏ ℓ : S, (kolyDlog ℓ.1 (hS.prime_of_mem ℓ.2)
    (ZMod.unitsMap (dvd_eulerCond_of_mem ℓ.2) b)).val

@[simp]
lemma kolyWeight_empty (p : ℕ) (b : (ZMod (eulerCond ∅))ˣ) :
    kolyWeight (IsDistinctPrimeSet.empty p) b = 1 := by
  simp [kolyWeight]

lemma kolyWeight_insert {p q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (c : (ZMod q)ˣ) (b : (ZMod (eulerCond S))ˣ) :
    kolyWeight (hS.insert hq hqp) (eulerCondInsertEquiv hq hqS hS (c, b)) =
      (kolyDlog q hq c).val * kolyWeight hS b := by
  classical
  let T := insert q S
  have hT := hS.insert hq hqp
  let eFin : Option S ≃ T :=
    { toFun := fun o ↦ match o with
        | none => ⟨q, Finset.mem_insert_self q S⟩
        | some ⟨ℓ, hℓ⟩ => ⟨ℓ, Finset.mem_insert_of_mem hℓ⟩
      invFun := fun ⟨ℓ, hℓ⟩ ↦ if h : ℓ = q then none
        else some ⟨ℓ, (Finset.mem_insert.mp hℓ).resolve_left h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x =>
          have hne : x.1 ≠ q := fun h ↦ hqS (h ▸ x.2)
          simp [hne]
      right_inv := fun ⟨ℓ, hℓ⟩ ↦ by
        by_cases h : ℓ = q
        · subst h; simp
        · simp [h] }
  dsimp only [kolyWeight]
  rw [← Equiv.prod_comp eFin, Fintype.prod_option]
  congr 1
  · change (kolyDlog q hq (ZMod.unitsMap (dvd_eulerCond_of_mem (Finset.mem_insert_self q S))
      (eulerCondInsertEquiv hq hqS hS (c, b)))).val = _
    rw [zmod_unitsMap_eulerCondInsertEquiv_q hq hqS hS c b]
  · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    change (kolyDlog ℓ.1 (hS.prime_of_mem ℓ.2)
      (ZMod.unitsMap (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem ℓ.2))
        (eulerCondInsertEquiv hq hqS hS (c, b)))).val = _
    rw [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS ℓ.2 c b]

/-- The single-prime Kolyvagin derivative operator `D_q(x) = ∏ c : (ZMod q)ˣ, (act c x)^{dlog c}`
for an action `act : (ZMod q)ˣ →* MulAut G` on a commutative group `G`. -/
noncomputable def kolyDerivStep (q : ℕ) (hq : q.Prime) {G : Type*} [CommGroup G]
    (act : (ZMod q)ˣ →* MulAut G) (x : G) : G :=
  let : NeZero q := ⟨hq.ne_zero⟩
  ∏ c : (ZMod q)ˣ, (act c x) ^ (kolyDlog q hq c).val

/-- Telescoping identity `(act g (D_q x)) * N_q(x) = x ^ (q - 1) * D_q(x)` where
`g = kolyPrimRoot q hq` and `N_q(x) = ∏ c, act c x`. -/
lemma kolyDerivStep_telescope (q : ℕ) (hq : q.Prime) {G : Type*} [CommGroup G]
    (act : (ZMod q)ˣ →* MulAut G) (x : G) :
    let : NeZero q := ⟨hq.ne_zero⟩
    act (kolyPrimRoot q hq) (kolyDerivStep q hq act x) * (∏ c : (ZMod q)ˣ, act c x) =
      x ^ (q - 1) * kolyDerivStep q hq act x := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  let g := kolyPrimRoot q hq
  let f : ℕ → G := fun i ↦ act (g ^ i) x
  have hf_per : f (q - 1) = x := by
    dsimp only [f]
    rw [← orderOf_kolyPrimRoot q hq, pow_orderOf_eq_one, map_one, MulAut.one_apply]
  have hf_zero : f 0 = x := by simp [f]
  have hD_eq : kolyDerivStep q hq act x = ∏ i ∈ Finset.range (q - 1), (f i) ^ i := by
    dsimp only [kolyDerivStep]
    rw [← Equiv.prod_comp (kolyDlog q hq).symm, ← Fin.prod_univ_eq_prod_range (fun i ↦ (f i) ^ i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow : (kolyDlog q hq).symm i = g ^ i.val := by
      have h1 := kolyPrimRoot_pow_dlog q hq ((kolyDlog q hq).symm i)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [Equiv.apply_symm_apply, hpow]
  have hN_eq : ∏ c : (ZMod q)ˣ, act c x = ∏ i ∈ Finset.range (q - 1), f i := by
    rw [← Equiv.prod_comp (kolyDlog q hq).symm, ← Fin.prod_univ_eq_prod_range f]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpow : (kolyDlog q hq).symm i = g ^ i.val := by
      have h1 := kolyPrimRoot_pow_dlog q hq ((kolyDlog q hq).symm i)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hpow]
  have hgD : act g (kolyDerivStep q hq act x) = ∏ i ∈ Finset.range (q - 1), (f (i + 1)) ^ i := by
    rw [hD_eq, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow]
    congr 1
    dsimp only [f]
    rw [← MulAut.mul_apply, ← map_mul, ← pow_succ']
  dsimp only
  rw [hgD, hN_eq, hD_eq]
  have hprod_shift : ∀ n : ℕ,
      (∏ i ∈ Finset.range (n + 1), (f (i + 1)) ^ i) * (∏ i ∈ Finset.range (n + 1), f i) =
        f 0 * (f (n + 1)) ^ n * (∏ i ∈ Finset.range (n + 1), (f i) ^ i) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ (fun i ↦ f (i + 1) ^ i) (m + 1),
        Finset.prod_range_succ f (m + 1),
        Finset.prod_range_succ (fun i ↦ f i ^ i) (m + 1)]
      calc ((∏ i ∈ Finset.range (m + 1), f (i + 1) ^ i) * f (m + 2) ^ (m + 1)) *
            ((∏ i ∈ Finset.range (m + 1), f i) * f (m + 1))
          = ((∏ i ∈ Finset.range (m + 1), f (i + 1) ^ i) *
              (∏ i ∈ Finset.range (m + 1), f i)) * f (m + 2) ^ (m + 1) * f (m + 1) := by
              ac_rfl
        _ = (f 0 * f (m + 1) ^ m * ∏ i ∈ Finset.range (m + 1), f i ^ i) *
              f (m + 2) ^ (m + 1) * f (m + 1) := by rw [ih]
        _ = f 0 * f (m + 2) ^ (m + 1) *
              ((∏ i ∈ Finset.range (m + 1), f i ^ i) * (f (m + 1) ^ m * f (m + 1))) := by
              ac_rfl
        _ = f 0 * f (m + 2) ^ (m + 1) *
              ((∏ i ∈ Finset.range (m + 1), f i ^ i) * f (m + 1) ^ (m + 1)) := by
              rw [← pow_succ (f (m + 1)) m]
  have hq2 : q - 2 + 1 = q - 1 := by have := hq.two_le; omega
  have hshift := hprod_shift (q - 2)
  rw [hq2] at hshift
  rw [hshift, hf_zero, hf_per, ← pow_succ', hq2]

/-- The canonical Kolyvagin derivative operator `D_S` on `(eulerRealField p S)ˣ`, defined as
`D_S(x) = ∏ b : (ZMod (eulerCond S))ˣ, (eulerGalRel hS b • x) ^ kolyWeight hS b`. -/
noncomputable def kolyDeriv {p : ℕ} [Fact p.Prime] {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (x : (eulerRealField p S)ˣ) : (eulerRealField p S)ˣ :=
  let : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  ∏ b : (ZMod (eulerCond S))ˣ, (eulerGalRel hS b • x) ^ kolyWeight hS b

@[simp]
lemma kolyDeriv_empty {p : ℕ} [Fact p.Prime] (x : (eulerRealField p ∅)ˣ) :
    kolyDeriv (IsDistinctPrimeSet.empty p) x = x := by
  dsimp only [kolyDeriv]
  have : NeZero (eulerCond ∅) := ⟨eulerCond_ne_zero (IsDistinctPrimeSet.empty p)⟩
  have h1 : eulerCond ∅ = 1 := eulerCond_empty
  have : Subsingleton (ZMod (eulerCond ∅)) := by rw [h1]; infer_instance
  rw [Finset.prod_eq_single (1 : (ZMod (eulerCond ∅))ˣ)
    (fun b _ hb ↦ (hb (Units.ext (Subsingleton.elim _ _))).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

lemma kolyDeriv_mul {p : ℕ} [Fact p.Prime] {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (x y : (eulerRealField p S)ˣ) :
    kolyDeriv hS (x * y) = kolyDeriv hS x * kolyDeriv hS y := by
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  simp only [kolyDeriv, smul_mul', mul_pow, Finset.prod_mul_distrib]

lemma kolyDeriv_inv {p : ℕ} [Fact p.Prime] {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (x : (eulerRealField p S)ˣ) :
    kolyDeriv hS x⁻¹ = (kolyDeriv hS x)⁻¹ := by
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  simp only [kolyDeriv, smul_inv', inv_pow, Finset.prod_inv_distrib]

lemma kolyDeriv_gal_comm {p : ℕ} [Fact p.Prime] {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (σ : Gal(eulerRealField p S/ℚ)) (x : (eulerRealField p S)ˣ) :
    σ • kolyDeriv hS x = kolyDeriv hS (σ • x) := by
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  dsimp only [kolyDeriv]
  rw [show σ • _ = (MulDistribMulAction.toMulAut _ _ σ) _ from rfl, map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  change σ • (eulerGalRel hS b • x) ^ kolyWeight hS b = _
  rw [smul_pow', ← mul_smul, ← mul_smul, IsMulCommutative.is_comm.comm σ]

/-- The partial Kolyvagin derivative `D_S` lifted to `(eulerRealField p (insert q S))ˣ`. -/
noncomputable def kolyDerivSub {p q : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (x : (eulerRealField p (insert q S))ˣ) : (eulerRealField p (insert q S))ˣ :=
  let : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  ∏ b : (ZMod (eulerCond S))ˣ,
    (eulerGalRel (hS.insert hq hqp) (eulerCondInsertEquiv hq hqS hS (1, b)) • x) ^ kolyWeight hS b

lemma kolyDerivSub_mul {p q : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (x y : (eulerRealField p (insert q S))ˣ) :
    kolyDerivSub hq hqp hqS hS (x * y) =
      kolyDerivSub hq hqp hqS hS x * kolyDerivSub hq hqp hqS hS y := by
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  simp only [kolyDerivSub, smul_mul', mul_pow, Finset.prod_mul_distrib]

lemma kolyDerivSub_gal_comm {p q : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (σ : Gal(eulerRealField p (insert q S)/ℚ)) (x : (eulerRealField p (insert q S))ˣ) :
    σ • kolyDerivSub hq hqp hqS hS x = kolyDerivSub hq hqp hqS hS (σ • x) := by
  have : IsAbelianGalois ℚ (eulerRealField p (insert q S)) :=
    isAbelianGalois_eulerRealField (hS.insert hq hqp)
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  dsimp only [kolyDerivSub]
  rw [show σ • _ = (MulDistribMulAction.toMulAut _ _ σ) _ from rfl, map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  change σ • (eulerGalRel (hS.insert hq hqp)
    (eulerCondInsertEquiv hq hqS hS (1, b)) • x) ^ kolyWeight hS b = _
  rw [smul_pow', ← mul_smul, ← mul_smul, IsMulCommutative.is_comm.comm σ]

lemma kolyDerivSub_embed {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (x : (eulerRealField p S)ˣ) :
    kolyDerivSub hq hqp hqS hS
      (Units.map (eulerSubEmbed p (Finset.subset_insert q S)).toMonoidHom x) =
      Units.map (eulerSubEmbed p (Finset.subset_insert q S)).toMonoidHom (kolyDeriv hS x) := by
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  dsimp only [kolyDerivSub, kolyDeriv]
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [map_pow]
  congr 1
  apply Units.ext
  exact eulerGalRel_insert_inr_coe hp3 hq hqp hqS hS b (x : eulerRealField p S)

lemma kolyDeriv_insert {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (x : (eulerRealField p (insert q S))ˣ) :
    kolyDeriv (hS.insert hq hqp) x =
      kolyDerivStep q hq
        ((MulDistribMulAction.toMulAut _ _).comp (eulerGalInsert hq hqp hqS hS))
        (kolyDerivSub hq hqp hqS hS x) := by
  let hT := hS.insert hq hqp
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  have : NeZero (eulerCond (insert q S)) := ⟨eulerCond_ne_zero hT⟩
  let eT := eulerCondInsertEquiv hq hqS hS
  dsimp only [kolyDeriv, kolyDerivStep, kolyDerivSub]
  rw [← Equiv.prod_comp eT.toEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  change _ = ((MulDistribMulAction.toMulAut _ _ (eulerGalInsert hq hqp hqS hS c))
    (∏ b : (ZMod (eulerCond S))ˣ,
      (eulerGalRel hT (eT (1, b)) • x) ^ kolyWeight hS b)) ^ (kolyDlog q hq c).val
  rw [map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  change _ = (eulerGalInsert hq hqp hqS hS c •
    (eulerGalRel hT (eT (1, b)) • x) ^ kolyWeight hS b) ^ (kolyDlog q hq c).val
  rw [smul_pow', ← pow_mul, mul_comm (kolyWeight hS b), ← kolyWeight_insert hq hqp hqS hS c b,
    ← mul_smul, ← eulerGalRel_insert_inl hp3 hq hqp hqS hS c, ← map_mul, ← map_mul,
    Prod.mk_mul_mk, mul_one, one_mul]
  rfl

/-- The Euler system unit `eulerAlphaUnit` viewed in `(eulerRealField p S)ˣ`. -/
noncomputable def eulerAlphaFieldUnit {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) : (eulerRealField p S)ˣ :=
  let : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  Units.map (algebraMap (𝓞 (eulerRealField p S)) (eulerRealField p S)).toMonoidHom
    (eulerAlphaUnit hp3 a hS)

lemma kolyDeriv_eulerAlphaFieldUnit_eq_map {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    let : NumberField (eulerRealField p S) := numberField_eulerRealField hS
    let : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
    kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
      Units.map (algebraMap (𝓞 (eulerRealField p S)) (eulerRealField p S)).toMonoidHom
        (∏ b : (ZMod (eulerCond S))ˣ,
          (eulerGalRel hS b • eulerAlphaUnit hp3 a hS) ^ kolyWeight hS b) := by
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  dsimp only [kolyDeriv, eulerAlphaFieldUnit]
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [map_pow]
  congr 1

lemma kolyDerivSub_eulerAlphaFieldUnit_eq_map {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) :
    let hT := hS.insert hq hqp
    let : NumberField (eulerRealField p (insert q S)) := numberField_eulerRealField hT
    let : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
    kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a hT) =
      Units.map (algebraMap (𝓞 (eulerRealField p (insert q S)))
          (eulerRealField p (insert q S))).toMonoidHom
        (∏ b : (ZMod (eulerCond S))ˣ,
          (eulerGalRel hT (eulerCondInsertEquiv hq hqS hS (1, b)) •
            eulerAlphaUnit hp3 a hT) ^ kolyWeight hS b) := by
  intro hT
  have : NumberField (eulerRealField p (insert q S)) := numberField_eulerRealField hT
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  dsimp only [kolyDerivSub, eulerAlphaFieldUnit]
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [map_pow]
  congr 1

lemma addVal_kolyDeriv_eulerAlphaFieldUnit {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (v : let : NumberField (eulerRealField p S) := numberField_eulerRealField hS
         HeightOneSpectrum (𝓞 (eulerRealField p S))) :
    let : NumberField (eulerRealField p S) := numberField_eulerRealField hS
    addVal v ((kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) : (eulerRealField p S)ˣ) :
      eulerRealField p S) = 0 := by
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  rw [kolyDeriv_eulerAlphaFieldUnit_eq_map hp3 a hS]
  exact addVal_eq_zero_of_isUnit v _

/-! ### 2. Hilbert 90 Descent to `realCyclotomicField p` -/

private lemma zmod_unitsMap_congr {m₁ m₂ n : ℕ} (h : m₁ = m₂) (hm₁ : n ∣ m₁) (hm₂ : n ∣ m₂)
    (x : (ZMod m₁)ˣ) :
    ZMod.unitsMap hm₂ (Units.mapEquiv (ZMod.ringEquivCongr h).toMulEquiv x) =
      ZMod.unitsMap hm₁ x := by
  subst h
  apply Units.ext
  exact RingHom.congr_fun
    (Subsingleton.elim
      ((ZMod.castHom hm₂ (ZMod n)).comp (ZMod.ringEquivCongr rfl).toRingHom)
      (ZMod.castHom hm₁ (ZMod n)))
    (x : ZMod m₁)

private lemma subgroup_eq_top_of_mem_primRoot {p : ℕ} {T : Finset ℕ} (hT : IsDistinctPrimeSet p T)
    (H : Subgroup (ZMod (eulerCond T))ˣ)
    (hgen : ∀ q (hq : q ∈ T),
      let S := T.erase q
      let hqS : q ∉ S := Finset.notMem_erase q T
      let hS := hT.subset (Finset.erase_subset q T)
      let eT : (ZMod q)ˣ × (ZMod (eulerCond S))ˣ ≃* (ZMod (eulerCond T))ˣ :=
        (eulerCondInsertEquiv (hT.prime_of_mem hq) hqS hS).trans
          (Units.mapEquiv (ZMod.ringEquivCongr
            (by rw [Finset.insert_erase hq])).toMulEquiv)
      eT (kolyPrimRoot q (hT.prime_of_mem hq), 1) ∈ H) :
    H = ⊤ := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [Subgroup.eq_top_iff']
    intro b
    have h1 : eulerCond ∅ = 1 := eulerCond_empty
    have hsub : Subsingleton (ZMod (eulerCond ∅)) := by rw [h1]; infer_instance
    have hb1 : b = 1 := Units.ext (Subsingleton.elim _ _)
    rw [hb1]; exact H.one_mem
  | insert q S hqS ih =>
    have hq : q.Prime := hT.prime_of_mem (Finset.mem_insert_self q S)
    have hS : IsDistinctPrimeSet p S := hT.subset (Finset.subset_insert q S)
    let eT := eulerCondInsertEquiv hq hqS hS
    -- First show `eT (c, 1) ∈ H` for all `c : (ZMod q)ˣ`.
    have hinl_g : eT (kolyPrimRoot q hq, 1) ∈ H := by
      have hg := hgen q (Finset.mem_insert_self q S)
      have heq : Units.mapEquiv (ZMod.ringEquivCongr
            (by rw [Finset.insert_erase (Finset.mem_insert_self q S)])).toMulEquiv
            (eulerCondInsertEquiv hq (Finset.notMem_erase q (insert q S))
              (hT.subset (Finset.erase_subset q (insert q S))) (kolyPrimRoot q hq, 1)) =
          eT (kolyPrimRoot q hq, 1) := by
        apply zmod_eulerCond_ext hT
        intro ℓ hℓ
        by_cases hℓq : ℓ = q
        · subst hℓq
          rw [zmod_unitsMap_eulerCondInsertEquiv_q,
            zmod_unitsMap_congr _ (dvd_eulerCond_of_mem
              (Finset.mem_insert_self ℓ ((insert ℓ S).erase ℓ))),
            zmod_unitsMap_eulerCondInsertEquiv_q]
        · have hℓS : ℓ ∈ S := (Finset.mem_insert.mp hℓ).resolve_left hℓq
          have hℓE : ℓ ∈ (insert q S).erase q := Finset.mem_erase.mpr ⟨hℓq, hℓ⟩
          rw [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS hℓS, map_one,
            zmod_unitsMap_congr _ (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓE)),
            zmod_unitsMap_eulerCondInsertEquiv_mem hq (Finset.notMem_erase q (insert q S))
              (hT.subset (Finset.erase_subset q (insert q S))) hℓE, map_one]
      exact heq ▸ hg
    have hinl : ∀ c : (ZMod q)ˣ, eT (c, 1) ∈ H := by
      intro c
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (kolyPrimRoot_mem_zpowers q hq c)
      have hpow : eT (kolyPrimRoot q hq ^ k, 1) = eT (kolyPrimRoot q hq, 1) ^ k := by
        change eT (MonoidHom.inl (ZMod q)ˣ (ZMod (eulerCond S))ˣ (kolyPrimRoot q hq ^ k)) = _
        rw [map_zpow, map_zpow]
        rfl
      rw [hpow]
      exact H.zpow_mem hinl_g k
    -- Next apply IH to the pullback of `H` along `b ↦ eT (1, b)`.
    let fInr : (ZMod (eulerCond S))ˣ →* (ZMod (eulerCond (insert q S)))ˣ :=
      eT.toMonoidHom.comp (MonoidHom.inr (ZMod q)ˣ (ZMod (eulerCond S))ˣ)
    have hH' : H.comap fInr = ⊤ := by
      apply ih hS
      intro r hr
      have hrT : r ∈ insert q S := Finset.mem_insert_of_mem hr
      have hg := hgen r hrT
      change eT (1, _) ∈ H
      have heq :
          Units.mapEquiv (ZMod.ringEquivCongr (by rw [Finset.insert_erase hrT])).toMulEquiv
            (eulerCondInsertEquiv (hT.prime_of_mem hrT) (Finset.notMem_erase r (insert q S))
              (hT.subset (Finset.erase_subset r (insert q S)))
              (kolyPrimRoot r (hT.prime_of_mem hrT), 1)) =
          eT (1, Units.mapEquiv (ZMod.ringEquivCongr (by rw [Finset.insert_erase hr])).toMulEquiv
            (eulerCondInsertEquiv (hS.prime_of_mem hr) (Finset.notMem_erase r S)
              (hS.subset (Finset.erase_subset r S)) (kolyPrimRoot r (hS.prime_of_mem hr), 1))) := by
        apply zmod_eulerCond_ext hT
        intro ℓ hℓ
        by_cases hℓr : ℓ = r
        · subst hℓr
          rw [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS hr,
            zmod_unitsMap_congr _ (dvd_eulerCond_of_mem
              (Finset.mem_insert_self ℓ ((insert q S).erase ℓ))),
            zmod_unitsMap_congr _ (dvd_eulerCond_of_mem
              (Finset.mem_insert_self ℓ (S.erase ℓ))),
            zmod_unitsMap_eulerCondInsertEquiv_q, zmod_unitsMap_eulerCondInsertEquiv_q]
        · have hℓET : ℓ ∈ (insert q S).erase r := Finset.mem_erase.mpr ⟨hℓr, hℓ⟩
          rw [zmod_unitsMap_congr _ (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓET)),
            zmod_unitsMap_eulerCondInsertEquiv_mem (hT.prime_of_mem hrT)
              (Finset.notMem_erase r (insert q S))
              (hT.subset (Finset.erase_subset r (insert q S))) hℓET, map_one]
          by_cases hℓq : ℓ = q
          · subst hℓq
            rw [zmod_unitsMap_eulerCondInsertEquiv_q]
          · have hℓS : ℓ ∈ S := (Finset.mem_insert.mp hℓ).resolve_left hℓq
            have hℓES : ℓ ∈ S.erase r := Finset.mem_erase.mpr ⟨hℓr, hℓS⟩
            rw [zmod_unitsMap_eulerCondInsertEquiv_mem hq hqS hS hℓS,
              zmod_unitsMap_congr _ (dvd_eulerCond_of_mem (Finset.mem_insert_of_mem hℓES)),
              zmod_unitsMap_eulerCondInsertEquiv_mem (hS.prime_of_mem hr)
                (Finset.notMem_erase r S) (hS.subset (Finset.erase_subset r S)) hℓES, map_one]
      exact heq ▸ hg
    rw [Subgroup.eq_top_iff']
    intro b
    obtain ⟨⟨c, d⟩, rfl⟩ := eT.surjective b
    have hsplit : eT (c, d) = eT (c, 1) * eT (1, d) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hsplit]
    exact H.mul_mem (hinl c) (by
      have hd : d ∈ H.comap fInr := hH'.symm ▸ Subgroup.mem_top d
      exact hd)

private lemma kolyDeriv_gal_div_eq_pow_insert {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) {m : ℕ} (hm : 1 ≤ m) {S' : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hqS' : q ∉ S') (hS' : IsDistinctPrimeSet p S') (hqM : p ^ m ∣ q - 1)
    (κ' : (realCyclotomicField p)ˣ) (β' : (eulerRealField p S')ˣ)
    (hIH : kolyDeriv hS' (eulerAlphaFieldUnit hp3 a hS') =
      Units.map (eulerBaseEmbed p hp3 S').toMonoidHom κ' * β' ^ (p ^ m)) :
    let hT := hS'.insert hq hqp
    let ι := eulerSubEmbed p (Finset.subset_insert q S')
    let z := kolyDerivSub hq hqp hqS' hS' (eulerAlphaFieldUnit hp3 a hT)
    eulerGalInsert hq hqp hqS' hS' (kolyPrimRoot q hq) •
        kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) /
        kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) =
      (z ^ ((q - 1) / p ^ m) /
        Units.map ι.toMonoidHom (eulerFrob hS' hq hqp hqS' • β' / β')) ^ (p ^ m) := by
  intro hT ι z
  have : NumberField (eulerRealField p S') := numberField_eulerRealField hS'
  have : NumberField (eulerRealField p (insert q S')) := numberField_eulerRealField hT
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (eulerCond S') := ⟨eulerCond_ne_zero hS'⟩
  have hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
  let act : (ZMod q)ˣ →* MulAut (eulerRealField p (insert q S'))ˣ :=
    (MulDistribMulAction.toMulAut _ _).comp (eulerGalInsert hq hqp hqS' hS')
  have htel := kolyDerivStep_telescope q hq act z
  have hnorm_α :
      ∏ c : (ZMod q)ˣ, (eulerGalInsert hq hqp hqS' hS' c • eulerAlphaFieldUnit hp3 a hT) =
      Units.map ι.toMonoidHom
        ((eulerFrob hS' hq hqp hqS' • eulerAlphaFieldUnit hp3 a hS') *
          (eulerAlphaFieldUnit hp3 a hS')⁻¹) := by
    have h1 := eulerAlphaUnit_norm_insert hp3 a hq hqp hqS' hS'
    have h2 := congrArg (Units.map
      (algebraMap (𝓞 (eulerRealField p (insert q S')))
        (eulerRealField p (insert q S'))).toMonoidHom) h1
    rw [map_prod] at h2
    refine (Finset.prod_congr rfl fun c _ ↦ Units.ext rfl).trans (h2.trans (Units.ext rfl))
  have hnorm_z :
      ∏ c : (ZMod q)ˣ, act c z =
        Units.map ι.toMonoidHom ((eulerFrob hS' hq hqp hqS' • β' / β') ^ (p ^ m)) := by
    have hstep1 : ∏ c : (ZMod q)ˣ, act c z =
        kolyDerivSub hq hqp hqS' hS'
          (∏ c : (ZMod q)ˣ, eulerGalInsert hq hqp hqS' hS' c • eulerAlphaFieldUnit hp3 a hT) := by
      have hcomm : ∀ c : (ZMod q)ˣ,
          act c z = kolyDerivSub hq hqp hqS' hS'
            (eulerGalInsert hq hqp hqS' hS' c • eulerAlphaFieldUnit hp3 a hT) :=
        fun c ↦ kolyDerivSub_gal_comm hq hqp hqS' hS' _ _
      simp_rw [hcomm]
      clear hcomm
      induction (Finset.univ : Finset (ZMod q)ˣ) using Finset.induction with
      | empty => simp [kolyDerivSub]
      | insert c s hc ihs =>
        rw [Finset.prod_insert hc, Finset.prod_insert hc, kolyDerivSub_mul, ihs]
    rw [hstep1, hnorm_α, kolyDerivSub_embed hp3, kolyDeriv_mul, kolyDeriv_inv,
      ← kolyDeriv_gal_comm, hIH, smul_mul', smul_pow']
    have hfrob_fix : eulerFrob hS' hq hqp hqS' •
        Units.map (eulerBaseEmbed p hp3 S').toMonoidHom κ' =
        Units.map (eulerBaseEmbed p hp3 S').toMonoidHom κ' := by
      apply Units.ext
      rw [eulerFrob_eq_eulerGalRel_of_dvd hS' hq hqp hqS' hpq]
      apply Subtype.ext
      exact eulerGalRel_fixes_empty hS' _ (eulerRealEquivEmpty p hp3 (κ' : _))
    rw [hfrob_fix, mul_inv, mul_assoc, ← mul_assoc _ (Units.map _ κ')⁻¹,
      mul_comm ((eulerFrob hS' hq hqp hqS' • β') ^ p ^ m), ← mul_assoc,
      mul_inv_cancel_left, ← div_eq_mul_inv, ← div_pow]
  rw [div_pow, ← pow_mul, Nat.div_mul_cancel hqM, ← map_pow, ← hnorm_z,
    kolyDeriv_insert hp3 hq hqp hqS' hS', div_eq_iff_eq_mul, div_mul_eq_mul_div,
    eq_div_iff_mul_eq']
  exact htel

private lemma exists_kolyKappa_of_forall_gal_div_eq_pow {p m : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) (x : (eulerRealField p S)ˣ)
    (hex : ∀ g : Gal(eulerRealField p S/eulerRealSub p (Finset.empty_subset S)),
      ∃ w : (eulerRealField p S)ˣ, g • x / x = w ^ (p ^ m)) :
    ∃ (κ : (realCyclotomicField p)ˣ) (β : (eulerRealField p S)ˣ),
      x = Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κ * β ^ (p ^ m) := by
  classical
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  let K0 := eulerRealSub p (Finset.empty_subset S)
  have : IsGalois K0 (eulerRealField p S) := IsGalois.tower_top_of_isGalois ℚ K0 _
  have : FiniteDimensional K0 (eulerRealField p S) := FiniteDimensional.right ℚ K0 _
  have huniq : ∀ u v : (eulerRealField p S)ˣ, u ^ (p ^ m) = v ^ (p ^ m) → u = v := by
    intro u v huv
    have hdiv : ((u / v : (eulerRealField p S)ˣ) : eulerRealField p S) ^ (p ^ m) = 1 := by
      rw [← Units.val_pow_eq_pow_val, div_pow, huv, div_self', Units.val_one]
    have h1 := rootsOfUnity_eulerRealField_trivial hp3 hS hdiv
    exact eq_of_div_eq_one (Units.ext h1)
  let f : Gal(eulerRealField p S/K0) → (eulerRealField p S)ˣ := fun g ↦ (hex g).choose
  have hf_spec : ∀ g, f g ^ (p ^ m) = g • x / x := fun g ↦ (hex g).choose_spec.symm
  have hcocycle : groupCohomology.IsMulCocycle₁ f := by
    intro g h
    apply huniq
    rw [hf_spec (g * h), mul_pow, ← smul_pow', hf_spec h, hf_spec g, mul_smul, smul_div',
      div_mul_div_cancel]
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcocycle
  let y : (eulerRealField p S)ˣ := x / β ^ (p ^ m)
  have hy_fix : ∀ g : Gal(eulerRealField p S/K0), g (y : eulerRealField p S) = (y : _) := by
    intro g
    have hgu : g • y = y := by
      dsimp only [y]
      rw [smul_div', smul_pow']
      have hgx : g • x = x * f g ^ (p ^ m) := by rw [hf_spec g, mul_comm, div_mul_cancel]
      have hgβ : g • β = β * f g := by rw [← hβ g, mul_comm, div_mul_cancel]
      rw [hgx, hgβ, mul_pow, mul_div_mul_right_eq_div]
    exact congrArg Units.val hgu
  have hy_mem : (y : eulerRealField p S) ∈ (⊥ : IntermediateField K0 (eulerRealField p S)) := by
    rw [← IsGalois.fixedField_top (F := K0) (E := eulerRealField p S),
      IntermediateField.mem_fixedField_iff]
    intro g _
    exact hy_fix g
  obtain ⟨κ0, hκ0⟩ := IntermediateField.mem_bot.mp hy_mem
  let e0 := eulerBaseSubEquiv p hp3 S
  have hκ0_ne : e0.symm κ0 ≠ 0 := by
    intro h0
    have h1 : κ0 = 0 := by rw [← e0.apply_symm_apply κ0, h0, map_zero]
    rw [h1, map_zero] at hκ0
    exact y.ne_zero hκ0.symm
  let κ : (realCyclotomicField p)ˣ := Units.mk0 (e0.symm κ0) hκ0_ne
  refine ⟨κ, β, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  have hκ_coe : ((Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κ : (eulerRealField p S)ˣ) :
      eulerRealField p S) = (y : eulerRealField p S) := by
    change eulerBaseEmbed p hp3 S (e0.symm κ0) = (y : eulerRealField p S)
    rw [eulerBaseEmbed_eq_algebraMap_subEquiv, e0.apply_symm_apply]
    exact hκ0
  rw [hκ_coe]
  dsimp only [y]
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    div_mul_cancel₀ _ (pow_ne_zero _ β.ne_zero)]

/-- **Hilbert 90 descent for Kolyvagin derivatives**: if `p ^ m ∣ ℓ - 1` for every `ℓ ∈ S`, then
`D_S(α_S)` equals `ι(κ) * β ^ (p ^ m)` for some `κ ∈ (realCyclotomicField p)ˣ` and
`β ∈ (eulerRealField p S)ˣ`. -/
theorem exists_kolyKappa_beta {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) :
    ∃ (κ : (realCyclotomicField p)ˣ) (β : (eulerRealField p S)ˣ),
      kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
        Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κ * β ^ (p ^ m) := by
  classical
  suffices ∀ n (S : Finset ℕ), S.card = n → (hS : IsDistinctPrimeSet p S) →
      (∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) →
      ∃ (κ : (realCyclotomicField p)ˣ) (β : (eulerRealField p S)ˣ),
        kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
          Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κ * β ^ (p ^ m) by
    exact this S.card S rfl hS hSM
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS hSM
    let K0 := eulerRealSub p (Finset.empty_subset S)
    let x : (eulerRealField p S)ˣ := kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS)
    let Hgal : Subgroup Gal(eulerRealField p S/K0) :=
      { carrier := { g | ∃ w : (eulerRealField p S)ˣ, g • x / x = w ^ (p ^ m) }
        one_mem' := ⟨1, by simp⟩
        mul_mem' := fun {g h} ⟨wg, hwg⟩ ⟨wh, hwh⟩ ↦ ⟨g • wh * wg, by
          rw [mul_pow, ← smul_pow', ← hwh, ← hwg, mul_smul, smul_div', div_mul_div_cancel]⟩
        inv_mem' := fun {g} ⟨wg, hwg⟩ ↦ ⟨(g⁻¹ • wg)⁻¹, by
          rw [inv_pow, ← smul_pow', ← hwg, smul_div', inv_smul_smul, inv_div]⟩ }
    have hHgal_top : Hgal = ⊤ := by
      let eGal := eulerGalRelEquiv hp3 hS
      have hH_top : Hgal.comap eGal.toMonoidHom = ⊤ := by
        apply subgroup_eq_top_of_mem_primRoot hS
        intro q hqS
        let S' := S.erase q
        have hqS' : q ∉ S' := Finset.notMem_erase q S
        have hS' : IsDistinctPrimeSet p S' := hS.subset (Finset.erase_subset q S)
        have hS'M : ∀ ℓ ∈ S', p ^ m ∣ ℓ - 1 :=
          fun ℓ hℓ ↦ hSM ℓ (Finset.erase_subset q S hℓ)
        have hq_prime : q.Prime := hS.prime_of_mem hqS
        have hqp : q ≠ p := hS.ne_p_of_mem hqS
        have hqM : p ^ m ∣ q - 1 := hSM q hqS
        have hcard' : S'.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hqS
        obtain ⟨κ', β', hIH⟩ := ih S'.card hcard' S' rfl hS' hS'M
        have hT_eq : insert q S' = S := Finset.insert_erase hqS
        have hcast : ∀ (T : Finset ℕ) (hT : IsDistinctPrimeSet p T) (heq : insert q S' = T),
            ∃ w : (eulerRealField p T)ˣ,
              eulerGalRelEquiv hp3 hT
                (Units.mapEquiv (ZMod.ringEquivCongr (congrArg eulerCond heq)).toMulEquiv
                  (eulerCondInsertEquiv hq_prime hqS' hS' (kolyPrimRoot q hq_prime, 1))) •
                kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) /
                kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) = w ^ (p ^ m) := by
          rintro T hT rfl
          have hact_eq :
              eulerGalRelEquiv hp3 hT
                (Units.mapEquiv (ZMod.ringEquivCongr rfl).toMulEquiv
                  (eulerCondInsertEquiv hq_prime hqS' hS' (kolyPrimRoot q hq_prime, 1))) •
                kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) =
              eulerGalInsert hq_prime hqp hqS' hS' (kolyPrimRoot q hq_prime) •
                kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) := by
            apply Units.ext
            change eulerGalRelEquiv hp3 hT ((Units.mapEquiv (ZMod.ringEquivCongr rfl).toMulEquiv)
              (eulerCondInsertEquiv hq_prime hqS' hS' (kolyPrimRoot q hq_prime, 1)))
              (kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) : eulerRealField p _) =
              eulerGalInsert hq_prime hqp hqS' hS' (kolyPrimRoot q hq_prime)
                (kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) : eulerRealField p _)
            have hunit : (Units.mapEquiv (ZMod.ringEquivCongr (rfl : eulerCond (insert q S') =
                eulerCond (insert q S'))).toMulEquiv)
                (eulerCondInsertEquiv hq_prime hqS' hS' (kolyPrimRoot q hq_prime, 1)) =
                eulerCondInsertEquiv hq_prime hqS' hS' (kolyPrimRoot q hq_prime, 1) := by
              have hrc : ∀ (k : ℕ) (y : ZMod k), ZMod.ringEquivCongr rfl y = y := fun k y ↦ by
                cases k <;> rfl
              exact Units.ext (hrc _ _)
            rw [eulerGalRelEquiv_apply, hunit,
              eulerGalRel_insert_inl hp3 hq_prime hqp hqS' hS' (kolyPrimRoot q hq_prime)]
          have hw := kolyDeriv_gal_div_eq_pow_insert hp3 a hm hq_prime hqp hqS' hS' hqM κ' β' hIH
          exact ⟨_, by rw [hact_eq]; exact hw⟩
        exact hcast S hS hT_eq
      rw [Subgroup.eq_top_iff']
      intro g
      have hmem : eGal.symm g ∈ Hgal.comap eGal.toMonoidHom :=
        hH_top.symm ▸ Subgroup.mem_top _
      simpa using hmem
    exact exists_kolyKappa_of_forall_gal_div_eq_pow hp3 hS x fun g ↦ by
      have hg : g ∈ Hgal := by rw [hHgal_top]; trivial
      exact hg

/-- The descended Kolyvagin derivative class `κ(S) ∈ (realCyclotomicField p)ˣ`. -/
noncomputable def kolyKappa {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) : (realCyclotomicField p)ˣ :=
  (exists_kolyKappa_beta hp3 a hm hS hSM).choose

/-- The auxiliary `(p ^ m)`-th root witness `β(S) ∈ (eulerRealField p S)ˣ` such that
`D_S(α_S) = ι(κ(S)) * β(S) ^ (p ^ m)`. -/
noncomputable def kolyBeta {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) : (eulerRealField p S)ˣ :=
  (exists_kolyKappa_beta hp3 a hm hS hSM).choose_spec.choose

lemma kolyKappa_spec {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) :
    kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
      Units.map (eulerBaseEmbed p hp3 S).toMonoidHom (kolyKappa hp3 a hm hS hSM) *
        (kolyBeta hp3 a hm hS hSM) ^ (p ^ m) :=
  (exists_kolyKappa_beta hp3 a hm hS hSM).choose_spec.choose_spec

lemma kolyKappa_empty_mod_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ β : (realCyclotomicField p)ˣ,
      kolyKappa hp3 a hm (IsDistinctPrimeSet.empty p) (by simp) * β ^ (p ^ m) =
        Units.map (algebraMap (𝓞 (realCyclotomicField p)) (realCyclotomicField p)).toMonoidHom
          ((cyclotomicUnit p hp3 a) ^ 2) := by
  have hspec := kolyKappa_spec hp3 a hm (IsDistinctPrimeSet.empty p) (by simp)
  rw [kolyDeriv_empty] at hspec
  let e := eulerRealEquivEmpty p hp3
  refine ⟨Units.map e.symm.toMonoidHom (kolyBeta hp3 a hm (IsDistinctPrimeSet.empty p) (by simp)),
    ?_⟩
  apply Units.ext
  apply e.injective
  have hL : e ((kolyKappa hp3 a hm (IsDistinctPrimeSet.empty p) (by simp) *
      (Units.map e.symm.toMonoidHom
        (kolyBeta hp3 a hm (IsDistinctPrimeSet.empty p) (by simp))) ^ (p ^ m) :
          (realCyclotomicField p)ˣ) : realCyclotomicField p) =
      (eulerAlphaFieldUnit hp3 a (IsDistinctPrimeSet.empty p) : eulerRealField p ∅) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    change e (kolyKappa hp3 a hm (IsDistinctPrimeSet.empty p) (by simp) : realCyclotomicField p) *
      (e (e.symm (kolyBeta hp3 a hm (IsDistinctPrimeSet.empty p) (by simp) :
        eulerRealField p ∅))) ^ (p ^ m) = _
    rw [e.apply_symm_apply]
    exact (congrArg Units.val hspec).symm
  rw [hL]
  have hα := eulerAlphaUnit_empty_eq_cyclotomicUnit_sq hp3 a
  have hα' := congrArg (fun u : (𝓞 (eulerRealField p ∅))ˣ ↦ ((u : 𝓞 (eulerRealField p ∅)) :
    eulerRealField p ∅)) hα
  refine hα'.trans ?_
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, map_pow, e]
  rfl

lemma kolyBeta_gal_insert {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) (hqM : p ^ m ∣ q - 1) :
    let hT := hS.insert hq hqp
    let hTM : ∀ ℓ ∈ insert q S, p ^ m ∣ ℓ - 1 := fun ℓ hℓ ↦
      (Finset.mem_insert.mp hℓ).elim (fun h ↦ h ▸ hqM) (hSM ℓ)
    let ι := eulerSubEmbed p (Finset.subset_insert q S)
    let βS := kolyBeta hp3 a hm hS hSM
    let βT := kolyBeta hp3 a hm hT hTM
    let z := kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a hT)
    eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT =
      z ^ ((q - 1) / p ^ m) /
        Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS / βS) := by
  intro hT hTM ι βS βT z
  have hpow_eq :
      (eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT) ^ (p ^ m) =
      (z ^ ((q - 1) / p ^ m) /
        Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS / βS)) ^ (p ^ m) := by
    let σg := eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq)
    have hσ_fix : σg • Units.map (eulerBaseEmbed p hp3 (insert q S)).toMonoidHom
        (kolyKappa hp3 a hm hT hTM) =
        Units.map (eulerBaseEmbed p hp3 (insert q S)).toMonoidHom (kolyKappa hp3 a hm hT hTM) := by
      apply Units.ext; apply Subtype.ext
      exact eulerGalInsert_fixes_sub hq hqp hqS hS (kolyPrimRoot q hq)
        (eulerBaseEmbed p hp3 S (kolyKappa hp3 a hm hT hTM))
    have hL : (σg • βT / βT) ^ (p ^ m) =
        σg • kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) /
          kolyDeriv hT (eulerAlphaFieldUnit hp3 a hT) := by
      rw [kolyKappa_spec hp3 a hm hT hTM, smul_mul', hσ_fix, mul_div_mul_left_eq_div, div_pow,
        smul_pow']
    rw [hL]
    exact kolyDeriv_gal_div_eq_pow_insert hp3 a hm hq hqp hqS hS hqM
      (kolyKappa hp3 a hm hS hSM) βS (kolyKappa_spec hp3 a hm hS hSM)
  have hdiv1 : (((eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT) /
      (z ^ ((q - 1) / p ^ m) /
        Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS / βS)) :
          (eulerRealField p (insert q S))ˣ) : eulerRealField p (insert q S)) ^ (p ^ m) = 1 := by
    rw [← Units.val_pow_eq_pow_val, div_pow, hpow_eq, div_self', Units.val_one]
  exact eq_of_div_eq_one (Units.ext (rootsOfUnity_eulerRealField_trivial hp3 hT hdiv1))


end Iwasawa
