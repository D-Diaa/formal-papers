/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Field
public import TauCeti.RingTheory.Derivation.FormallyEtale
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.OfQuotient

/-!
# Affine Characteristic-Zero Bertini Smoothness via Étale Derivations

This file establishes the algebraic heart of characteristic-zero Bertini smoothness:

1. `exists_derivation_of_transcendental`: if `t₀ ∈ L` is transcendental over a char-`0` field `K'`,
   there exists a `K'`-derivation `δ : Derivation K' L L` with `δ t₀ = 1`.
2. `exists_etale_pderiv`: along an étale map `φ : MvPolynomial (Fin n) k →+* A`, the partial
   derivatives `∂/∂X_j` extend uniquely to `k`-derivations `D_j : Derivation k A A` spanning
   `Der_k(A, N)` for every `A`-module `N`.
3. `exists_poly_bertini_smooth_affine`: given an étale map `φ : k[X_1, …, X_n] →+* A` over a
   char-`0` field `k` and unit-ideal generators `f : Fin m → A`, there exists a nonzero polynomial
   `H : MvPolynomial (Fin m) k` such that for every `c : Fin m → k` with `eval c H ≠ 0`, the linear
   combination `g_c = ∑ c_i f_i` avoids `𝔪_Q²` at every prime `Q ∋ g_c`.
4. `isRegularRing_quotient_of_notMem_maximalIdeal_sq`: if `A` is a regular ring and `g ∈ A` avoids
   `𝔪_Q²` at every prime `Q ∋ g`, then `A ⧸ Ideal.span {g}` is regular.
-/

public section

open scoped IntermediateField.algebraAdjoinAdjoin Polynomial

namespace AlgebraicGeometry.K3Projective

noncomputable section

/-! ### 1. Extending a Derivation from a Transcendental Element -/

section DerivationExtension

/-- If `K' → L` is an extension of fields with `CharZero K'` and `t₀ ∈ L` is transcendental over
`K'`, then there exists a `K'`-derivation `δ : Derivation K' L L` with `δ t₀ = 1`. -/
theorem exists_derivation_of_transcendental {K' L : Type*} [Field K'] [Field L] [Algebra K' L]
    [CharZero K'] {t₀ : L} (ht₀ : Transcendental K' t₀) :
    ∃ δ : Derivation K' L L, δ t₀ = 1 := by
  have hsing : AlgebraicIndepOn K' id ({t₀} : Set L) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    let _ : Unique ({t₀} : Set L) :=
      { default := ⟨t₀, Set.mem_singleton t₀⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx) }
    let toPoly : MvPolynomial ({t₀} : Set L) K' ≃ₐ[K'] Polynomial K' :=
      MvPolynomial.uniqueAlgEquiv K' ({t₀} : Set L)
    have haeval : ∀ r : MvPolynomial ({t₀} : Set L) K',
        Polynomial.aeval t₀ (toPoly r) =
          MvPolynomial.aeval (fun i : ({t₀} : Set L) ↦ id (i : L)) r := fun r ↦ by
      rw [Polynomial.aeval_def, MvPolynomial.aeval_def]
      exact MvPolynomial.eval₂_uniqueAlgEquiv (σ := ({t₀} : Set L)) (R := K') (S := L)
        (φ := algebraMap K' L) (a := fun i : ({t₀} : Set L) ↦ id (i : L)) (f := r)
    have hdiff : Polynomial.aeval t₀ (toPoly (p - q)) = 0 := by
      rw [haeval, map_sub, hpq, sub_self]
    have h0 : toPoly (p - q) = 0 := by
      by_contra hne
      exact ht₀ ⟨toPoly (p - q), hne, hdiff⟩
    exact sub_eq_zero.mp (toPoly.injective (h0.trans (map_zero toPoly).symm))
  obtain ⟨s, hs_sub, hs_tb⟩ := exists_isTranscendenceBasis_superset hsing
  have ht₀_mem : t₀ ∈ s := hs_sub (Set.mem_singleton t₀)
  let A_s : Subalgebra K' L := Algebra.adjoin K' (Set.range ((↑) : s → L))
  let F_s : IntermediateField K' L := IntermediateField.adjoin K' (Set.range ((↑) : s → L))
  let ePoly : MvPolynomial s K' ≃ₐ[K'] A_s := hs_tb.1.aevalEquiv
  let dAs : Derivation K' A_s L :=
    { toFun := fun a ↦ (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s) (ePoly.symm a)) : L)
      map_add' := fun a b ↦ by simp only [map_add, Subalgebra.coe_add]
      map_smul' := fun c a ↦ by
        rw [map_smul, (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s)).map_smul, map_smul,
          RingHom.id_apply]
        rfl
      map_one_eq_zero' := by
        change (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s) (ePoly.symm 1)) : L) = 0
        rw [map_one, Derivation.map_one_eq_zero, map_zero, ZeroMemClass.coe_zero]
      leibniz' := fun a b ↦ by
        change (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s) (ePoly.symm (a * b))) : L) =
          (a : L) * (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s) (ePoly.symm b)) : L) +
          (b : L) * (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s) (ePoly.symm a)) : L)
        rw [map_mul, (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s)).leibniz, map_add, smul_eq_mul,
          smul_eq_mul, map_mul, map_mul, ePoly.apply_symm_apply, ePoly.apply_symm_apply,
          Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul] }
  have hdAs_t₀ : dAs ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ = 1 := by
    have hX : ePoly (MvPolynomial.X ⟨t₀, ht₀_mem⟩) =
        ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ := by
      apply Subtype.ext
      change MvPolynomial.aeval ((↑) : s → L) (MvPolynomial.X ⟨t₀, ht₀_mem⟩) = t₀
      exact MvPolynomial.aeval_X _ _
    change (ePoly (MvPolynomial.pderiv (⟨t₀, ht₀_mem⟩ : s)
      (ePoly.symm ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩)) : L) = 1
    rw [← hX, ePoly.symm_apply_apply, MvPolynomial.pderiv_X_self, map_one, OneMemClass.coe_one]
  let dFs : Derivation K' F_s L :=
    dAs.extendOfIsLocalization (nonZeroDivisors A_s)
  have hdFs_t₀ : dFs ⟨t₀, IntermediateField.subset_adjoin K' _ ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ = 1 := by
    have heq : (⟨t₀, IntermediateField.subset_adjoin K' _ ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ : F_s) =
        algebraMap A_s F_s ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ := rfl
    rw [heq, Derivation.extendOfIsLocalization_algebraMap, hdAs_t₀]
  have _ : Algebra.IsAlgebraic A_s L := hs_tb.isAlgebraic
  have _ : Algebra.IsAlgebraic F_s L := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A_s) x
    have hinj : Function.Injective (algebraMap A_s F_s) :=
      fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : F_s → L) hab)
    refine ⟨p.map (algebraMap A_s F_s), fun h0 ↦
      hp0 (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm)), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpx
  have _ : CharZero F_s := charZero_of_injective_algebraMap (algebraMap K' F_s).injective
  have _ : Algebra.IsSeparable F_s L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Algebra.FormallyEtale F_s L := Algebra.FormallyEtale.of_isSeparable F_s L
  let δ : Derivation K' L L := dFs.extendOfFormallyEtale L
  refine ⟨δ, ?_⟩
  have heq : t₀ = algebraMap F_s L
      ⟨t₀, IntermediateField.subset_adjoin K' _ ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ := rfl
  rw [heq, Derivation.extendOfFormallyEtale_algebraMap, hdFs_t₀]

end DerivationExtension

/-! ### 2. Affine Bertini Smoothness via Étale Derivations -/

section AffineBertini

/-- Along an étale ring homomorphism `φ : MvPolynomial (Fin n) k →+* A` over a field `k`, the
partial derivatives `∂/∂X_j` extend uniquely to `k`-derivations `D_j : Derivation k A A`, and every
`k`-derivation `δ : Derivation k A N` decomposes as `δ a = ∑ j, D_j a • δ (φ (X j))`. -/
theorem exists_etale_pderiv {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (φ : MvPolynomial (Fin n) k →+* A) (hφC : φ.comp MvPolynomial.C = algebraMap k A)
    (hφ : φ.Etale) :
    ∃ D : Fin n → Derivation k A A,
      (∀ j r, D j (φ (MvPolynomial.X r)) = if r = j then 1 else 0) ∧
      (∀ {N : Type*} [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
        (δ : Derivation k A N) (a : A),
        δ a = ∑ j : Fin n, D j a • δ (φ (MvPolynomial.X j))) := by
  let _ : Algebra (MvPolynomial (Fin n) k) A := φ.toAlgebra
  have _ : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap k A c = φ (MvPolynomial.C c)
      exact (RingHom.congr_fun hφC c).symm
  have _ : Algebra.Etale (MvPolynomial (Fin n) k) A := RingHom.etale_algebraMap.mp hφ
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) k) A := inferInstance
  let D : Fin n → Derivation k A A := fun j ↦
    ((Algebra.linearMap (MvPolynomial (Fin n) k) A).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale A
  refine ⟨D, fun j r ↦ ?_, fun {N} _ _ _ _ δ a ↦ ?_⟩
  · change D j (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X r)) = _
    rw [Derivation.extendOfFormallyEtale_algebraMap]
    change φ (MvPolynomial.pderiv j (MvPolynomial.X r)) = _
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj, MvPolynomial.pderiv_X_of_ne hrj]
  · let δ' : Derivation k A N :=
      { toFun := fun b ↦ ∑ j : Fin n, D j b • δ (φ (MvPolynomial.X j))
        map_add' := fun b₁ b₂ ↦ by
          simp only [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c b ↦ by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(D j).map_smul, smul_assoc]
        map_one_eq_zero' := by simp
        leibniz' := fun b₁ b₂ ↦ by
          change ∑ j : Fin n, D j (b₁ * b₂) • δ (φ (MvPolynomial.X j)) =
            b₁ • ∑ j : Fin n, D j b₂ • δ (φ (MvPolynomial.X j)) +
            b₂ • ∑ j : Fin n, D j b₁ • δ (φ (MvPolynomial.X j))
          simp only [Derivation.leibniz, add_smul, Finset.sum_add_distrib, smul_assoc,
            Finset.smul_sum] }
    have heq : δ = δ' := by
      apply Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin n) k)
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.C c) = algebraMap k A c := by
          change φ (MvPolynomial.C c) = algebraMap k A c
          exact RingHom.congr_fun hφC c
        rw [hc, δ.map_algebraMap, δ'.map_algebraMap]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | mul_X p r hp =>
        rw [map_mul, δ.leibniz, δ'.leibniz, hp]
        congr 1
        congr 1
        change δ (φ (MvPolynomial.X r)) =
          ∑ j : Fin n, D j (φ (MvPolynomial.X r)) • δ (φ (MvPolynomial.X j))
        have hXr : ∀ j : Fin n, D j (φ (MvPolynomial.X r)) = if r = j then 1 else 0 := fun j ↦ by
          change D j (algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X r)) = _
          rw [Derivation.extendOfFormallyEtale_algebraMap]
          change φ (MvPolynomial.pderiv j (MvPolynomial.X r)) = _
          by_cases hrj : r = j
          · subst hrj; simp
          · simp [hrj, MvPolynomial.pderiv_X_of_ne hrj]
        simp [hXr]
    exact congrArg (fun d : Derivation k A N ↦ d a) heq

/-- **Affine Bertini smoothness**: given an étale map `φ : MvPolynomial (Fin n) k →+* A` over a
characteristic-zero field `k` and elements `f : Fin m → A` generating the unit ideal of `A`, there
exists a nonzero polynomial `H : MvPolynomial (Fin m) k` such that for every `c : Fin m → k` with
`MvPolynomial.eval c H ≠ 0` and every prime `Q` of `A` containing
`g_c = ∑ i, algebraMap k A (c i) * f i`, the image of `g_c` in `Localization.AtPrime Q` does not
lie in `maximalIdeal ^ 2`. -/
theorem exists_poly_bertini_smooth_affine {k A : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] {n m : ℕ} (φ : MvPolynomial (Fin n) k →+* A)
    (hφC : φ.comp MvPolynomial.C = algebraMap k A) (hφ : φ.Etale)
    (f : Fin m → A) (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ H : MvPolynomial (Fin m) k, H ≠ 0 ∧
      ∀ c : Fin m → k, MvPolynomial.eval c H ≠ 0 →
        ∀ (Q : Ideal A) [Q.IsPrime],
          (∑ i : Fin m, algebraMap k A (c i) * f i) ∈ Q →
          algebraMap A (Localization.AtPrime Q) (∑ i : Fin m, algebraMap k A (c i) * f i) ∉
            IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  obtain ⟨D, hDX, hDdecomp⟩ := exists_etale_pderiv φ hφC hφ
  let R_T := MvPolynomial (Fin m) k
  let B := MvPolynomial (Fin m) A
  let ι_T : R_T →+* B := MvPolynomial.map (algebraMap k A)
  let F : B := ∑ i : Fin m, MvPolynomial.C (f i) * MvPolynomial.X i
  let Fj : Fin n → B := fun j ↦ ∑ i : Fin m, MvPolynomial.C (D j (f i)) * MvPolynomial.X i
  let I_sing : Ideal B := Ideal.span (insert F (Set.range Fj))
  have hcomap_ne : I_sing.comap ι_T ≠ ⊥ := by
    intro hbot
    let S_T : Submonoid B := (nonZeroDivisors R_T).map ι_T.toMonoidHom
    have hdisj : Disjoint (I_sing : Set B) (S_T : Set B) := by
      rw [Set.disjoint_left]
      rintro x hxI ⟨p, hp0, rfl⟩
      have hp_mem : p ∈ I_sing.comap ι_T := hxI
      rw [hbot, Ideal.mem_bot] at hp_mem
      exact nonZeroDivisors.ne_zero hp0 hp_mem
    obtain ⟨P, hP_prime, hP_le, hP_disj⟩ := Ideal.exists_le_prime_disjoint I_sing S_T hdisj
    have _ : P.IsPrime := hP_prime
    have hP_comap : P.comap ι_T = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      by_contra hp0
      exact Set.disjoint_left.mp hP_disj hp ⟨p, mem_nonZeroDivisors_of_ne_zero hp0, rfl⟩
    have hi₀ : ∃ i₀ : Fin m, MvPolynomial.C (f i₀) ∉ P := by
      by_contra hall
      push Not at hall
      have hle : Ideal.span (Set.range f) ≤ P.comap MvPolynomial.C := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hall i
      rw [hf, top_le_iff] at hle
      have h1 : (1 : B) ∈ P := by
        have := (Ideal.eq_top_iff_one _).mp hle
        simpa using this
      exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    obtain ⟨i₀, hi₀_notMem⟩ := hi₀
    let L := FractionRing (B ⧸ P)
    let π : B →+* L := (algebraMap (B ⧸ P) L).comp (Ideal.Quotient.mk P)
    let π_A : A →+* L := π.comp MvPolynomial.C
    let π_T : R_T →+* L := π.comp ι_T
    have hπ_ker : ∀ b : B, π b = 0 ↔ b ∈ P := fun b ↦ by
      change algebraMap (B ⧸ P) L (Ideal.Quotient.mk P b) = 0 ↔ b ∈ P
      rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ P) L), Ideal.Quotient.eq_zero_iff_mem]
    have hπ_T_inj : Function.Injective π_T := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      have : ι_T p ∈ P := (hπ_ker (ι_T p)).mp hp
      have : p ∈ P.comap ι_T := this
      rwa [hP_comap, Ideal.mem_bot] at this
    have hπ_fi₀ : π_A (f i₀) ≠ 0 := fun h ↦ hi₀_notMem ((hπ_ker _).mp h)
    let K' : IntermediateField k L :=
      IntermediateField.adjoin k
        (Set.range fun j : {i : Fin m // i ≠ i₀} ↦ π_T (MvPolynomial.X j.1))
    let t₀ : L := π_T (MvPolynomial.X i₀)
    have ht₀_trans : Transcendental K' t₀ := by
      intro halg
      obtain ⟨p, hp0, hp_eval⟩ := halg
      let R' := MvPolynomial {i : Fin m // i ≠ i₀} k
      let embR' : R' →+* R_T := (MvPolynomial.rename Subtype.val).toRingHom
      let π' : R' →+* L := π_T.comp embR'
      have hπ'_inj : Function.Injective π' :=
        hπ_T_inj.comp (MvPolynomial.rename_injective Subtype.val Subtype.val_injective)
      have hK'_eq : ∀ c : K', ∃ a b : R', b ≠ 0 ∧ π' b * (c : L) = π' a := by
        let Ssub : IntermediateField k L :=
          { carrier := {x : L | ∃ a b : R', b ≠ 0 ∧ π' b * x = π' a}
            mul_mem' := by
              rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
              refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
              rw [map_mul, map_mul]
              calc π' b₁ * π' b₂ * (x * y) = (π' b₁ * x) * (π' b₂ * y) := by ring
                _ = π' a₁ * π' a₂ := by rw [h₁, h₂]
            add_mem' := by
              rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
              refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
              rw [map_mul, map_add, map_mul, map_mul]
              calc π' b₁ * π' b₂ * (x + y) = (π' b₁ * x) * π' b₂ + (π' b₂ * y) * π' b₁ := by ring
                _ = π' a₁ * π' b₂ + π' a₂ * π' b₁ := by rw [h₁, h₂]
            inv_mem' := by
              rintro x ⟨a, b, hb, h⟩
              by_cases hx : x = 0
              · rw [hx, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
              · have ha : a ≠ 0 := by
                  intro ha0; rw [ha0, map_zero] at h
                  have hb' : π' b ≠ 0 := fun h0 ↦ hb (hπ'_inj (h0.trans (map_zero _).symm))
                  exact (mul_ne_zero hb' hx) h
                refine ⟨b, a, ha, ?_⟩
                rw [← h, mul_assoc, mul_inv_cancel₀ hx, mul_one]
            algebraMap_mem' := fun r ↦ ⟨MvPolynomial.C r, 1, one_ne_zero, by
              rw [map_one, one_mul]
              change π (MvPolynomial.C (algebraMap k A r)) =
                π (ι_T (MvPolynomial.rename Subtype.val (MvPolynomial.C r)))
              rw [MvPolynomial.rename_C, MvPolynomial.map_C]⟩ }
        have hle : K' ≤ Ssub := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨j, rfl⟩
          exact ⟨MvPolynomial.X j, 1, one_ne_zero, by
            rw [map_one, one_mul]
            change π_T (MvPolynomial.X j.1) =
              π_T (MvPolynomial.rename Subtype.val (MvPolynomial.X j))
            rw [MvPolynomial.rename_X]⟩)
        intro c
        exact hle c.2
      have hclear : ∀ n : ℕ, ∃ a b : R', b ≠ 0 ∧ π' b * (p.coeff n : L) = π' a := fun n ↦
        hK'_eq (p.coeff n)
      let aFun : ℕ → R' := fun n ↦ Classical.choose (hclear n)
      let bFun : ℕ → R' := fun n ↦ Classical.choose (Classical.choose_spec (hclear n))
      have hb0 : ∀ n, bFun n ≠ 0 :=
        fun n ↦ (Classical.choose_spec (Classical.choose_spec (hclear n))).1
      have hab : ∀ n, π' (bFun n) * (p.coeff n : L) = π' (aFun n) :=
        fun n ↦ (Classical.choose_spec (Classical.choose_spec (hclear n))).2
      let Dprod : R' := ∏ n ∈ p.support, bFun n
      let Q : R_T := ∑ n ∈ p.support,
        embR' (aFun n * ∏ j ∈ p.support.erase n, bFun j) * MvPolynomial.X i₀ ^ n
      have hQ_eval : π_T Q = 0 := by
        dsimp only [Q]
        rw [map_sum]
        have hsum_eq : ∑ n ∈ p.support,
            π_T (embR' (aFun n * ∏ j ∈ p.support.erase n, bFun j) * MvPolynomial.X i₀ ^ n) =
            π' Dprod * Polynomial.aeval t₀ p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [map_mul, map_pow]
          change π' (aFun n * ∏ j ∈ p.support.erase n, bFun j) * t₀ ^ n =
            π' Dprod * ((p.coeff n : L) * t₀ ^ n)
          have hDsplit : Dprod = bFun n * ∏ j ∈ p.support.erase n, bFun j :=
            (Finset.mul_prod_erase p.support bFun hn).symm
          rw [hDsplit, map_mul, map_mul]
          calc π' (aFun n) * π' (∏ j ∈ p.support.erase n, bFun j) * t₀ ^ n
              = (π' (bFun n) * (p.coeff n : L)) *
                  π' (∏ j ∈ p.support.erase n, bFun j) * t₀ ^ n := by
                rw [hab n]
            _ = π' (bFun n) * π' (∏ j ∈ p.support.erase n, bFun j) *
                  ((p.coeff n : L) * t₀ ^ n) := by
                ring
        rw [hsum_eq, hp_eval, mul_zero]
      have hQ0 : Q = 0 := hπ_T_inj (hQ_eval.trans (map_zero _).symm)
      let toPoly : R_T →+* R'[X] :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i : Fin m ↦
          if h : i = i₀ then Polynomial.X else Polynomial.C (MvPolynomial.X ⟨i, h⟩)
      have htoPoly_emb : ∀ r : R', toPoly (embR' r) = Polynomial.C r := fun r ↦ by
        induction r using MvPolynomial.induction_on with
        | C c =>
          change toPoly (MvPolynomial.rename Subtype.val (MvPolynomial.C c)) = _
          rw [MvPolynomial.rename_C]
          exact MvPolynomial.eval₂Hom_C _ _ c
        | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X r j hr =>
          rw [map_mul, map_mul, hr, Polynomial.C_mul]
          congr 1
          change toPoly (MvPolynomial.rename Subtype.val (MvPolynomial.X j)) = _
          rw [MvPolynomial.rename_X]
          dsimp only [toPoly]
          rw [MvPolynomial.eval₂Hom_X']
          simp [j.2]
      have htoPoly_X₀ : toPoly (MvPolynomial.X i₀) = Polynomial.X := by
        dsimp only [toPoly]
        rw [MvPolynomial.eval₂Hom_X']
        simp
      have htoPoly_Q : toPoly Q = 0 := by rw [hQ0, map_zero]
      obtain ⟨n₀, hn₀⟩ : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
      have hcoeff0 : (toPoly Q).coeff n₀ = 0 := by rw [htoPoly_Q, Polynomial.coeff_zero]
      have hcoeff_eq : (toPoly Q).coeff n₀ = aFun n₀ * ∏ j ∈ p.support.erase n₀, bFun j := by
        dsimp only [Q]
        rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single n₀]
        · rw [map_mul, map_pow, htoPoly_emb, htoPoly_X₀, Polynomial.coeff_C_mul_X_pow]
          simp
        · intro n _ hne
          rw [map_mul, map_pow, htoPoly_emb, htoPoly_X₀, Polynomial.coeff_C_mul_X_pow]
          simp [hne.symm]
        · intro hnot; exact absurd hn₀ hnot
      rw [hcoeff_eq] at hcoeff0
      have hprod_ne : (∏ j ∈ p.support.erase n₀, bFun j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hb0 j)
      have ha0 : aFun n₀ = 0 := (mul_eq_zero.mp hcoeff0).resolve_right hprod_ne
      have hp_n₀ : (p.coeff n₀ : L) = 0 := by
        have h := hab n₀
        rw [ha0, map_zero] at h
        have hb' : π' (bFun n₀) ≠ 0 := fun h0 ↦ hb0 n₀ (hπ'_inj (h0.trans (map_zero _).symm))
        exact (mul_eq_zero.mp h).resolve_left hb'
      exact (Polynomial.mem_support_iff.mp hn₀) (Subtype.ext hp_n₀)
    have _ : CharZero K' := charZero_of_injective_algebraMap (algebraMap k K').injective
    obtain ⟨δ, hδ_t₀⟩ := exists_derivation_of_transcendental (K' := K') (L := L) ht₀_trans
    have hδ_Xi : ∀ i : Fin m, δ (π_T (MvPolynomial.X i)) = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [t₀, hδ_t₀]
      · simp only [hi, ↓reduceIte]
        have hmem : π_T (MvPolynomial.X i) ∈ K' :=
          IntermediateField.subset_adjoin k _ ⟨⟨i, hi⟩, rfl⟩
        exact δ.map_algebraMap ⟨π_T (MvPolynomial.X i), hmem⟩
    let δ_A : Derivation k A L :=
      { toFun := fun a ↦ δ (π_A a)
        map_add' := fun a₁ a₂ ↦ by rw [π_A.map_add, δ.map_add]
        map_smul' := fun c a ↦ by
          rw [RingHom.id_apply, Algebra.smul_def, π_A.map_mul]
          have hc : π_A (algebraMap k A c) = algebraMap K' L (algebraMap k K' c) := by
            rw [← IsScalarTower.algebraMap_apply k K' L, IsScalarTower.algebraMap_apply k A L]
            rfl
          rw [hc, ← Algebra.smul_def, δ.map_smul, Algebra.smul_def, Algebra.smul_def]
          rfl
        map_one_eq_zero' := by
          change δ (π_A 1) = 0
          rw [π_A.map_one, δ.map_one_eq_zero]
        leibniz' := fun a₁ a₂ ↦ by
          change δ (π_A (a₁ * a₂)) = a₁ • δ (π_A a₂) + a₂ • δ (π_A a₁)
          rw [π_A.map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
          rfl }
    have hπF : π F = 0 := (hπ_ker F).mpr (hP_le (Ideal.subset_span (Set.mem_insert F _)))
    have hπFj : ∀ j : Fin n, π (Fj j) = 0 := fun j ↦
      (hπ_ker (Fj j)).mpr (hP_le (Ideal.subset_span (Set.mem_insert_of_mem F ⟨j, rfl⟩)))
    have hkill : δ (π F) = π_A (f i₀) := by
      have hF_eval : π F = ∑ i : Fin m, π_A (f i) * π_T (MvPolynomial.X i) := by
        dsimp only [F]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]
        congr 1
        change π (MvPolynomial.X i) = π (MvPolynomial.map (algebraMap k A) (MvPolynomial.X i))
        rw [MvPolynomial.map_X]
      rw [hF_eval, map_sum]
      have hstep : ∀ i : Fin m,
          δ (π_A (f i) * π_T (MvPolynomial.X i)) =
            π_A (f i) * (if i = i₀ then 1 else 0) +
              π_T (MvPolynomial.X i) *
                ∑ j : Fin n, π_A (D j (f i)) * δ (π_A (φ (MvPolynomial.X j))) := by
        intro i
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hδ_Xi i]
        congr 1
        have hdec := hDdecomp δ_A (f i)
        change π_T (MvPolynomial.X i) * δ_A (f i) = _
        rw [hdec]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
        rfl
      simp_rw [hstep, Finset.sum_add_distrib]
      have hfirst : (∑ i : Fin m, π_A (f i) * if i = i₀ then (1 : L) else 0) = π_A (f i₀) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hsecond : (∑ i : Fin m, π_T (MvPolynomial.X i) *
          ∑ j : Fin n, π_A (D j (f i)) * δ (π_A (φ (MvPolynomial.X j)))) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hFj_eq : (∑ i : Fin m, π_T (MvPolynomial.X i) *
            (π_A (D j (f i)) * δ (π_A (φ (MvPolynomial.X j))))) =
            π (Fj j) * δ (π_A (φ (MvPolynomial.X j))) := by
          dsimp only [Fj]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul]
          have hX : π (MvPolynomial.X i) = π_T (MvPolynomial.X i) := by
            change π (MvPolynomial.X i) = π (MvPolynomial.map (algebraMap k A) (MvPolynomial.X i))
            rw [MvPolynomial.map_X]
          rw [hX]
          change π_T (MvPolynomial.X i) * (π_A (D j (f i)) * δ (π_A (φ (MvPolynomial.X j)))) =
            π_A (D j (f i)) * π_T (MvPolynomial.X i) * δ (π_A (φ (MvPolynomial.X j)))
          ring
        rw [hFj_eq, hπFj j, zero_mul]
      rw [hfirst, hsecond, add_zero]
    rw [hπF, map_zero] at hkill
    exact hπ_fi₀ hkill.symm
  obtain ⟨H, hH_mem, hH0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap_ne
  refine ⟨H, hH0, fun c hc Q hQ hgc_mem ↦ ?_⟩
  let g_c : A := ∑ i : Fin m, algebraMap k A (c i) * f i
  let ev_c : B →+* A := MvPolynomial.eval₂Hom (RingHom.id A) (fun i ↦ algebraMap k A (c i))
  have hev_ι_hom : ev_c.comp ι_T = (algebraMap k A).comp (MvPolynomial.eval c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ev_c (MvPolynomial.map (algebraMap k A) (MvPolynomial.C r)) =
        algebraMap k A (MvPolynomial.eval c (MvPolynomial.C r))
      rw [MvPolynomial.map_C, MvPolynomial.eval_C]
      exact MvPolynomial.eval₂Hom_C (RingHom.id A) _ _
    · intro i
      change ev_c (MvPolynomial.map (algebraMap k A) (MvPolynomial.X i)) =
        algebraMap k A (MvPolynomial.eval c (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.eval_X]
      exact MvPolynomial.eval₂Hom_X' (RingHom.id A) _ _
  have hev_ι : ev_c (ι_T H) = algebraMap k A (MvPolynomial.eval c H) :=
    RingHom.congr_fun hev_ι_hom H
  have hev_F : ev_c F = g_c := by
    dsimp only [F, g_c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    have hC : ev_c (MvPolynomial.C (f i)) = f i := MvPolynomial.eval₂Hom_C (RingHom.id A) _ _
    have hX : ev_c (MvPolynomial.X i) = algebraMap k A (c i) :=
      MvPolynomial.eval₂Hom_X' (RingHom.id A) _ _
    rw [hC, hX, mul_comm]
  have hev_Fj : ∀ j : Fin n, ev_c (Fj j) = D j g_c := fun j ↦ by
    dsimp only [Fj, g_c]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    have hC : ev_c (MvPolynomial.C (D j (f i))) = D j (f i) :=
      MvPolynomial.eval₂Hom_C (RingHom.id A) _ _
    have hX : ev_c (MvPolynomial.X i) = algebraMap k A (c i) :=
      MvPolynomial.eval₂Hom_X' (RingHom.id A) _ _
    rw [hC, hX, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
      mul_comm]
  have hunit_mem : algebraMap k A (MvPolynomial.eval c H) ∈
      Ideal.span (insert g_c (Set.range fun j : Fin n ↦ D j g_c)) := by
    rw [← hev_ι]
    have hmem : ι_T H ∈ I_sing := hH_mem
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) hmem
    rintro b (rfl | ⟨j, rfl⟩)
    · rw [hev_F]; exact Ideal.subset_span (Set.mem_insert g_c _)
    · rw [hev_Fj j]; exact Ideal.subset_span (Set.mem_insert_of_mem g_c ⟨j, rfl⟩)
  have hspan_top : Ideal.span (insert g_c (Set.range fun j : Fin n ↦ D j g_c)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hunit_mem ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k A))
  have hj : ∃ j : Fin n, D j g_c ∉ Q := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (insert g_c (Set.range fun j : Fin n ↦ D j g_c)) ≤ Q := by
      rw [Ideal.span_le]
      rintro x (rfl | ⟨j, rfl⟩)
      · exact hgc_mem
      · exact hall j
    rw [hspan_top, top_le_iff] at hle
    exact hQ.ne_top hle
  obtain ⟨j, hj_notMem⟩ := hj
  exact (D j).algebraMap_notMem_maximalIdeal_sq hj_notMem

/-- If `A` is a regular ring and `g ∈ A` avoids `𝔪_Q²` in `Localization.AtPrime Q` for every prime
`Q ∋ g`, then `A ⧸ Ideal.span {g}` is a regular ring. -/
theorem isRegularRing_quotient_of_notMem_maximalIdeal_sq {A : Type*} [CommRing A]
    [IsRegularRing A] {g : A}
    (hg : ∀ (Q : Ideal A) [Q.IsPrime], g ∈ Q →
      algebraMap A (Localization.AtPrime Q) g ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2) :
    IsRegularRing (A ⧸ Ideal.span {g}) := by
  have _ : IsNoetherianRing (A ⧸ Ideal.span {g}) := inferInstance
  refine ⟨fun P hP ↦ ?_⟩
  let _ : P.IsPrime := hP
  let Q : Ideal A := P.comap (Ideal.Quotient.mk (Ideal.span {g}))
  have _ : Q.IsPrime := Ideal.IsPrime.comap _
  let B := Localization.AtPrime Q
  have _ : IsRegularLocalRing B := IsRegularRing.isRegularLocalRing_localization Q
  have hgQ : g ∈ Q := by
    change Ideal.Quotient.mk (Ideal.span {g}) g ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g)]
    exact P.zero_mem
  have hgm : algebraMap A B g ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q g).mpr hgQ
  have hg2 : algebraMap A B g ∉ IsLocalRing.maximalIdeal B ^ 2 := hg Q hgQ
  have _ : IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A B g}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hgm hg2
  have hspan : (Ideal.span {g}).map (algebraMap A B) = Ideal.span {algebraMap A B g} := by
    rw [Ideal.map_span, Set.image_singleton]
  have _ : IsLocalization P.primeCompl (B ⧸ (Ideal.span {g}).map (algebraMap A B)) := by
    rw [← P.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization
      (Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {g}) Q.primeCompl)
      (B ⧸ (Ideal.span {g}).map (algebraMap A B)))
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotientEquivAlgOfEq A hspan).symm.toRingEquiv.trans
      (IsLocalization.algEquiv P.primeCompl (B ⧸ (Ideal.span {g}).map (algebraMap A B))
        (Localization.AtPrime P)).toRingEquiv)

end AffineBertini

end
end AlgebraicGeometry.K3Projective
