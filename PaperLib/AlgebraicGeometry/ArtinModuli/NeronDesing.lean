module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HenselPolyRing
public import PaperLib.AlgebraicGeometry.ArtinModuli.SeparatingTranscendence
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.AlgebraicGeometry.ArtinModuli.GradedLeadingForm
import PaperLib.AlgebraicGeometry.ArtinModuli.JacobianLocalization
import PaperLib.AlgebraicGeometry.ArtinModuli.LocalEtaleDomain
import PaperLib.AlgebraicGeometry.ArtinModuli.NeronMatrix
import PaperLib.AlgebraicGeometry.ArtinModuli.NeronStep
import PaperLib.AlgebraicGeometry.ArtinModuli.PowerSeriesSep
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Néron `p`-Desingularization (General, DVR, and Polynomial-Power-Series Forms)

Proves Néron `p`-desingularization for an injective homomorphism `φ : R →+* S` from a
characteristic-`0` Noetherian integral domain `R` to an integral domain `S` with respect to a
nonzero element `ϖ : R` generating prime ideals in both `R` and `S`, assuming `(φ ϖ)`-adic
separatedness of `S`, residue-ring injectivity, and `HasSeparableMinimalRelations` for the
induced extension of fraction fields of residue domains, together with the DVR and
polynomial-to-power-series specializations.

## Main declarations

* `TauCeti.AlgebraicGeometry.neron_p_desingularization_general`: general Néron
  `p`-desingularization over a characteristic-`0` Noetherian domain `R`.
* `TauCeti.AlgebraicGeometry.neron_p_desingularization_dvr`: specialization to an unramified
  homomorphism `φ : V →+* Λ` from a characteristic-`0` DVR `V` to a DVR `Λ` with surjective
  residue map, producing a unit Jacobian minor and unit localizer `t`.
* `TauCeti.AlgebraicGeometry.neron_p_desingularization_polySeries`: specialization to
  `polyToSeries V Λ n : V[T₁,…,Tₙ] →+* Λ[[T₁,…,Tₙ]]` for an unramified extension of DVRs with
  `CharZero V`, finite residue field `V / (ϖ)`, and surjective residue map.
-/

universe u

namespace TauCeti.AlgebraicGeometry

open MvPolynomial

section GeneralDesingularization

/-- Base-case completion of Néron `p`-desingularization: once the Jacobian minor on `σ` is not
divisible by `φ ϖ`, `algebraicIndependent_and_separable_of_jacobian_det_ne_zero` and
`jacobian_localization_domain` produce the nonzero localizer `s₀`. -/
private lemma neron_finish_of_not_dvd
    {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) (ϖ : R)
    {N h : ℕ} (y : Fin N → S) (f : Fin h → MvPolynomial (Fin N) R)
    (hf : ∀ i : Fin h, eval₂Hom φ y (f i) = 0)
    (σ : Fin h ↪ Fin N)
    (hndvd : ¬ (φ ϖ ∣ eval₂Hom φ y
      (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)))))
    (B₀ : Finset (Fin N)) (hB₀_card : B₀.card + h = N)
    (hB₀_alg : let _ : Algebra (FractionRing R) (FractionRing S) :=
        RingHom.toAlgebra (IsFractionRing.map hφ)
      let yΩ : Fin N → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y j)
      AlgebraicIndependent (FractionRing R) (fun ν : B₀ ↦ yΩ ν.1) ∧
      ∀ j : Fin N, IsAlgebraic
        (IntermediateField.adjoin (FractionRing R) (Set.range (fun ν : B₀ ↦ yΩ ν.1))) (yΩ j)) :
    ∃ (M h' : ℕ) (hNM : N ≤ M) (z : Fin M → S) (σ' : Fin h' ↪ Fin M)
      (g : Fin h' → MvPolynomial (Fin M) R) (s₀ : MvPolynomial (Fin M) R),
      (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
      (∀ i : Fin h', eval₂Hom φ z (g i) = 0) ∧
      ¬ (φ ϖ ∣ eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h' ↦ pderiv (σ' j) (g i)))) ∧
      eval₂Hom φ z s₀ ≠ 0 ∧
      ∀ q : MvPolynomial (Fin M) R, eval₂Hom φ z q = 0 → s₀ * q ∈ Ideal.span (Set.range g) := by
  let K := FractionRing R
  let Ω := FractionRing S
  let _ : Algebra K Ω := RingHom.toAlgebra (IsFractionRing.map hφ)
  have _ : CharZero K := ⟨fun a b hab ↦
    Nat.cast_injective (IsFractionRing.injective R K (by simpa using hab))⟩
  let yΩ : Fin N → Ω := fun j ↦ algebraMap S Ω (y j)
  have hcomm_K : ∀ p : MvPolynomial (Fin N) R,
      aeval yΩ (MvPolynomial.map (algebraMap R K) p) = algebraMap S Ω (eval₂Hom φ y p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [map_C, aeval_C, eval₂Hom_C]
      exact IsLocalization.map_eq
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) r
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p j hp => simp [map_mul, hp, yΩ]
  have hdet_ne : eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i))) ≠ 0 :=
    fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  let fK : Fin h → MvPolynomial (Fin N) K := fun i ↦ MvPolynomial.map (algebraMap R K) (f i)
  have hfK : ∀ i : Fin h, aeval yΩ (fK i) = 0 := fun i ↦ by
    rw [hcomm_K, hf i, map_zero]
  have hdetK : aeval yΩ (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (fK i))) ≠ 0 := by
    have hmat : Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (fK i)) =
        MvPolynomial.map (algebraMap R K)
          (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i))) := by
      rw [RingHom.map_det (MvPolynomial.map (algebraMap R K))]
      congr 1; ext i j
      simp [fK, pderiv_map]
    rw [hmat, hcomm_K]
    exact fun h0 ↦ hdet_ne (IsFractionRing.injective S Ω (by simpa using h0))
  have halg := algebraicIndependent_and_separable_of_jacobian_det_ne_zero yΩ σ fK hfK hdetK
    B₀ hB₀_card hB₀_alg.1 hB₀_alg.2
  obtain ⟨s₀, hs₀_ne, hs₀_loc⟩ := jacobian_localization_domain φ hφ y σ f hf hdet_ne halg
  exact ⟨N, h, le_rfl, y, σ, f, s₀, fun _ ↦ rfl, hf, hndvd, hs₀_ne, hs₀_loc⟩

/-- Induction on the `(φ ϖ)`-divisibility bound `e` parameterized by a concrete residue domain
model `qR : R →+* Rbar`, `qS : S →+* Sbar`, `φbar : Rbar →+* Sbar`. -/
private lemma neron_p_desingularization_ind_of_res
    {R S Rbar Sbar : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [CommRing S] [IsDomain S]
    [CommRing Rbar] [IsDomain Rbar] [CommRing Sbar] [IsDomain Sbar]
    (φ : R →+* S) (hφ : Function.Injective φ)
    (ϖ : R) (hϖ_ne : ϖ ≠ 0)
    (hϖ_prime_R : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (hϖ_prime_S : (Ideal.span ({φ ϖ} : Set S)).IsPrime)
    (qR : R →+* Rbar) (hqR_surj : Function.Surjective qR)
    (hqR_ker : ∀ r : R, qR r = 0 ↔ ϖ ∣ r)
    (qS : S →+* Sbar) (hqS_ker : ∀ x : S, qS x = 0 ↔ φ ϖ ∣ x)
    (φbar : Rbar →+* Sbar) (hφbar_inj : Function.Injective φbar)
    (hcomm_res : ∀ r : R, qS (φ r) = φbar (qR r))
    (hres_sep :
      let _ : Algebra (FractionRing Rbar) (FractionRing Sbar) :=
        RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
      HasSeparableMinimalRelations (FractionRing Rbar) (FractionRing Sbar)) :
    ∀ (e : ℕ) {N h : ℕ} (y : Fin N → S) (f : Fin h → MvPolynomial (Fin N) R)
      (_hf : ∀ i : Fin h, eval₂Hom φ y (f i) = 0)
      (σ : Fin h ↪ Fin N)
      (_hdet : ¬ ((φ ϖ) ^ (e + 1) ∣
        eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)))))
      (B₀ : Finset (Fin N)) (_hB₀_card : B₀.card + h = N)
      (_hB₀_alg : let _ : Algebra (FractionRing R) (FractionRing S) :=
          RingHom.toAlgebra (IsFractionRing.map hφ)
        let yΩ : Fin N → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y j)
        AlgebraicIndependent (FractionRing R) (fun ν : B₀ ↦ yΩ ν.1) ∧
        ∀ j : Fin N, IsAlgebraic
          (IntermediateField.adjoin (FractionRing R) (Set.range (fun ν : B₀ ↦ yΩ ν.1))) (yΩ j)),
      ∃ (M h' : ℕ) (hNM : N ≤ M) (z : Fin M → S) (σ' : Fin h' ↪ Fin M)
        (g : Fin h' → MvPolynomial (Fin M) R) (s₀ : MvPolynomial (Fin M) R),
        (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
        (∀ i : Fin h', eval₂Hom φ z (g i) = 0) ∧
        ¬ (φ ϖ ∣ eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h' ↦ pderiv (σ' j) (g i)))) ∧
        eval₂Hom φ z s₀ ≠ 0 ∧
        ∀ q : MvPolynomial (Fin M) R, eval₂Hom φ z q = 0 → s₀ * q ∈ Ideal.span (Set.range g)
  | 0, _, _, y, f, hf, σ, hdet, B₀, hB₀_card, hB₀_alg => by
    rw [pow_one] at hdet
    exact neron_finish_of_not_dvd φ hφ ϖ y f hf σ hdet B₀ hB₀_card hB₀_alg
  | e + 1, N, h, y, f, hf, σ, hdet, B₀, hB₀_card, hB₀_alg => by
    classical
    by_cases hex : ∃ σ' : Fin h ↪ Fin N,
        ¬ (φ ϖ ∣ eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ' j) (f i))))
    · obtain ⟨σ', hσ'⟩ := hex
      exact neron_finish_of_not_dvd φ hφ ϖ y f hf σ' hσ' B₀ hB₀_card hB₀_alg
    · push Not at hex
      obtain ⟨r, y', F_new, σ_new, B₀', hy'_cast, hF_new_ev, hdet_new, hB₀'_card, hB₀'_alg⟩ :=
        neron_p_desingularization_step_of_res φ hφ ϖ hϖ_ne hϖ_prime_R hϖ_prime_S
          qR hqR_surj hqR_ker qS hqS_ker φbar hφbar_inj hcomm_res hres_sep
          y f hf σ hdet hex B₀ hB₀_card hB₀_alg
      obtain ⟨M, h', hNrM, z, σ_fin, g, s₀, hz_cast, hg_ev, hdet_fin, hs₀_ne, hs₀_loc⟩ :=
        neron_p_desingularization_ind_of_res φ hφ ϖ hϖ_ne hϖ_prime_R hϖ_prime_S
          qR hqR_surj hqR_ker qS hqS_ker φbar hφbar_inj hcomm_res hres_sep
          e y' F_new hF_new_ev σ_new hdet_new B₀' hB₀'_card hB₀'_alg
      refine ⟨M, h', (Nat.le_add_right N r).trans hNrM, z, σ_fin, g, s₀, ?_, hg_ev,
        hdet_fin, hs₀_ne, hs₀_loc⟩
      intro j
      have hidx : Fin.castLE ((Nat.le_add_right N r).trans hNrM) j =
          Fin.castLE hNrM (Fin.castAdd r j) := by
        ext; simp
      rw [hidx, hz_cast (Fin.castAdd r j), hy'_cast j]

/-- Néron `p`-desingularization parameterized by any concrete residue domain model
`qR : R →+* Rbar`, `qS : S →+* Sbar`, `φbar : Rbar →+* Sbar`. -/
private lemma neron_p_desingularization_of_res
    {R S Rbar Sbar : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [CommRing S] [IsDomain S]
    [CommRing Rbar] [IsDomain Rbar] [CommRing Sbar] [IsDomain Sbar]
    (φ : R →+* S) (hφ : Function.Injective φ)
    (ϖ : R) (hϖ_ne : ϖ ≠ 0)
    (hϖ_prime_R : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (hϖ_prime_S : (Ideal.span ({φ ϖ} : Set S)).IsPrime)
    (hsep : ∀ x : S, x ≠ 0 → ∃ k : ℕ, ¬ (φ ϖ) ^ (k + 1) ∣ x)
    (qR : R →+* Rbar) (hqR_surj : Function.Surjective qR)
    (hqR_ker : ∀ r : R, qR r = 0 ↔ ϖ ∣ r)
    (qS : S →+* Sbar) (hqS_ker : ∀ x : S, qS x = 0 ↔ φ ϖ ∣ x)
    (φbar : Rbar →+* Sbar) (hφbar_inj : Function.Injective φbar)
    (hcomm_res : ∀ r : R, qS (φ r) = φbar (qR r))
    (hres_sep :
      let _ : Algebra (FractionRing Rbar) (FractionRing Sbar) :=
        RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
      HasSeparableMinimalRelations (FractionRing Rbar) (FractionRing Sbar))
    {N : ℕ} (y : Fin N → S) :
    ∃ (M h : ℕ) (hNM : N ≤ M) (z : Fin M → S) (σ : Fin h ↪ Fin M)
      (g : Fin h → MvPolynomial (Fin M) R) (s₀ : MvPolynomial (Fin M) R),
      (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
      (∀ i : Fin h, eval₂Hom φ z (g i) = 0) ∧
      ¬ (φ ϖ ∣ eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) ∧
      eval₂Hom φ z s₀ ≠ 0 ∧
      ∀ q : MvPolynomial (Fin M) R, eval₂Hom φ z q = 0 → s₀ * q ∈ Ideal.span (Set.range g) := by
  classical
  let K := FractionRing R
  let Ω := FractionRing S
  let _ : Algebra K Ω := RingHom.toAlgebra (IsFractionRing.map hφ)
  have _ : CharZero K := ⟨fun a b hab ↦
    Nat.cast_injective (IsFractionRing.injective R K (by simpa using hab))⟩
  let yΩ : Fin N → Ω := fun j ↦ algebraMap S Ω (y j)
  have hcomm_K : ∀ p : MvPolynomial (Fin N) R,
      aeval yΩ (MvPolynomial.map (algebraMap R K) p) = algebraMap S Ω (eval₂Hom φ y p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [map_C, aeval_C, eval₂Hom_C]
      exact IsLocalization.map_eq
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) r
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p j hp => simp [map_mul, hp, yΩ]
  obtain ⟨h, σ, fK, _, _, hfK_ev, hfK_det, hind_u, hsep_u⟩ :=
    exists_separating_jacobian_system (hasSeparableMinimalRelations_of_charZero K Ω) yΩ Finset.univ
  obtain ⟨d, f, hd_ne, hf_eq⟩ := clear_denominators_mvPoly_fin fK
  have hf_ev : ∀ i : Fin h, eval₂Hom φ y (f i) = 0 := fun i ↦ by
    apply IsFractionRing.injective S Ω
    rw [map_zero, ← hcomm_K, hf_eq i, map_mul, hfK_ev i, mul_zero]
  have hf_det_ne :
      eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i))) ≠ 0 := by
    intro h0
    have hΩ0 : aeval yΩ (MvPolynomial.map (algebraMap R K)
        (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)))) = 0 := by
      rw [hcomm_K, h0, map_zero]
    have hmat : MvPolynomial.map (algebraMap R K)
        (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i))) =
        (C (algebraMap R K d)) ^ h *
          Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (fK i)) := by
      rw [RingHom.map_det (MvPolynomial.map (algebraMap R K))]
      have hm : (MvPolynomial.map (algebraMap R K)).mapMatrix
            (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)) =
          (C (algebraMap R K d) : MvPolynomial (Fin N) K) •
            (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (fK i)) := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, ← pderiv_map]
        have hfi : MvPolynomial.map (algebraMap R K) (f i) = C (algebraMap R K d) * fK i := hf_eq i
        rw [hfi, pderiv_mul, pderiv_C, zero_mul, zero_add]
      rw [hm, Matrix.det_smul, Fintype.card_fin]
    rw [hmat, map_mul, map_pow, aeval_C] at hΩ0
    have hdK : algebraMap K Ω (algebraMap R K d) ≠ 0 := fun h' ↦
      hd_ne (IsFractionRing.injective R K ((algebraMap K Ω).injective (by simpa using h')))
    exact mul_ne_zero (pow_ne_zero h hdK) hfK_det hΩ0
  let B₀ : Finset (Fin N) := Finset.univ.filter fun ν ↦ ν ∉ Set.range σ
  have hB₀_card : B₀.card + h = N := by
    have hin : (Finset.univ.filter fun ν : Fin N ↦ ν ∈ Set.range σ) = Finset.univ.image σ := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, Finset.mem_image]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun ν ↦ ν ∈ Set.range σ)
    simp only [hin, Finset.card_image_of_injective _ σ.injective, Finset.card_univ,
      Fintype.card_fin] at hsum
    change h + B₀.card = N at hsum
    omega
  let eB : B₀ ≃ {ν : Fin N // ν ∈ (Finset.univ : Finset (Fin N)) ∧ ν ∉ Set.range σ} :=
    { toFun := fun ν ↦ ⟨ν.1, Finset.mem_univ _, (Finset.mem_filter.mp ν.2).2⟩
      invFun := fun ν ↦ ⟨ν.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrange_B : Set.range (fun ν : B₀ ↦ yΩ ν.1) =
      Set.range (fun ν : {ν : Fin N // ν ∈ (Finset.univ : Finset (Fin N)) ∧ ν ∉ Set.range σ} ↦
        yΩ ν.1) := by
    ext x; constructor
    · rintro ⟨ν, rfl⟩; exact ⟨eB ν, rfl⟩
    · rintro ⟨ν, rfl⟩; exact ⟨eB.symm ν, rfl⟩
  have hB₀_alg :
      AlgebraicIndependent K (fun ν : B₀ ↦ yΩ ν.1) ∧
      ∀ j : Fin N, IsAlgebraic
        (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ yΩ ν.1))) (yΩ j) :=
    ⟨hind_u.comp eB eB.injective, fun j ↦ by
      rw [hrange_B]
      exact (hsep_u j (Finset.mem_univ j)).isIntegral.isAlgebraic⟩
  obtain ⟨e, he⟩ := hsep _ hf_det_ne
  exact neron_p_desingularization_ind_of_res φ hφ ϖ hϖ_ne hϖ_prime_R hϖ_prime_S
    qR hqR_surj hqR_ker qS hqS_ker φbar hφbar_inj hcomm_res hres_sep
    e y f hf_ev σ he B₀ hB₀_card hB₀_alg

public section

/-- General Néron `p`-desingularization: given an injective homomorphism `φ : R →+* S` from a
characteristic-`0` Noetherian domain `R` to a domain `S`, a nonzero `ϖ : R` generating prime
ideals in `R` and `S` with `(φ ϖ)`-adic separatedness of `S`, residue injectivity, and
`HasSeparableMinimalRelations` for the induced residue fraction-field extension, any tuple
`y : Fin N → S` extends to `z : Fin M → S` (`N ≤ M`) defined by `h` polynomials `g` over `R`
whose Jacobian minor on `σ : Fin h ↪ Fin M` is not divisible by `φ ϖ` and with a nonzero
localizer `s₀` satisfying `s₀ * q ∈ Ideal.span (Set.range g)` for every `q` vanishing at `z`. -/
theorem neron_p_desingularization_general
    {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ)
    (ϖ : R) (hϖ_ne : ϖ ≠ 0)
    (hϖ_prime_R : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (hϖ_prime_S : (Ideal.span ({φ ϖ} : Set S)).IsPrime)
    (hsep : ∀ x : S, x ≠ 0 → ∃ k : ℕ, ¬ (φ ϖ) ^ (k + 1) ∣ x)
    (hres_inj : ∀ r : R, φ ϖ ∣ φ r → ϖ ∣ r)
    (hres_sep :
      have _ : (Ideal.span ({ϖ} : Set R)).IsPrime := hϖ_prime_R
      have _ : (Ideal.span ({φ ϖ} : Set S)).IsPrime := hϖ_prime_S
      have hle : Ideal.span ({ϖ} : Set R) ≤ (Ideal.span ({φ ϖ} : Set S)).comap φ := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
      let φbar : R ⧸ Ideal.span ({ϖ} : Set R) →+* S ⧸ Ideal.span ({φ ϖ} : Set S) :=
        Ideal.quotientMap (Ideal.span ({φ ϖ} : Set S)) φ hle
      have hφbar_inj : Function.Injective φbar := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hres_inj r hx))
      let _ : Algebra (FractionRing (R ⧸ Ideal.span ({ϖ} : Set R)))
          (FractionRing (S ⧸ Ideal.span ({φ ϖ} : Set S))) :=
        RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
      HasSeparableMinimalRelations (FractionRing (R ⧸ Ideal.span ({ϖ} : Set R)))
        (FractionRing (S ⧸ Ideal.span ({φ ϖ} : Set S))))
    {N : ℕ} (y : Fin N → S) :
    ∃ (M h : ℕ) (hNM : N ≤ M) (z : Fin M → S) (σ : Fin h ↪ Fin M)
      (g : Fin h → MvPolynomial (Fin M) R) (s₀ : MvPolynomial (Fin M) R),
      (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
      (∀ i : Fin h, eval₂Hom φ z (g i) = 0) ∧
      ¬ (φ ϖ ∣ eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) ∧
      eval₂Hom φ z s₀ ≠ 0 ∧
      ∀ q : MvPolynomial (Fin M) R, eval₂Hom φ z q = 0 → s₀ * q ∈ Ideal.span (Set.range g) := by
  have _ : (Ideal.span ({ϖ} : Set R)).IsPrime := hϖ_prime_R
  have _ : (Ideal.span ({φ ϖ} : Set S)).IsPrime := hϖ_prime_S
  have hle : Ideal.span ({ϖ} : Set R) ≤ (Ideal.span ({φ ϖ} : Set S)).comap φ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
  let φbar : R ⧸ Ideal.span ({ϖ} : Set R) →+* S ⧸ Ideal.span ({φ ϖ} : Set S) :=
    Ideal.quotientMap (Ideal.span ({φ ϖ} : Set S)) φ hle
  have hφbar_inj : Function.Injective φbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hres_inj r hx))
  exact neron_p_desingularization_of_res φ hφ ϖ hϖ_ne hϖ_prime_R hϖ_prime_S hsep
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    (fun r ↦ by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
    (Ideal.Quotient.mk _)
    (fun x ↦ by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
    φbar hφbar_inj (fun r ↦ (Ideal.quotientMap_mk (H := hle)).symm) hres_sep y

end

end GeneralDesingularization

section Applications

/-- A homomorphism between DVRs mapping a uniformizer to an irreducible element is injective. -/
private lemma injective_of_irreducible_dvr
    {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    (φ : V →+* Λ) {ϖ : V} (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (φ ϖ)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  rw [map_mul, map_pow] at ha
  have hu : φ u ≠ 0 := (u.isUnit.map φ).ne_zero
  exact mul_ne_zero hu (pow_ne_zero k hϖΛ.ne_zero) ha

/-- Every nonzero element of a DVR is not divisible by some sufficiently high power of a
uniformizer. -/
private lemma exists_not_pow_dvd_dvr
    {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {π : Λ} (hπ : Irreducible π) (x : Λ) (hx : x ≠ 0) :
    ∃ k : ℕ, ¬ π ^ (k + 1) ∣ x := by
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  refine ⟨k, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [pow_succ] at hq
  have hEq : π ^ k * (u : Λ) = π ^ k * (π * q) := by linear_combination hq
  have hu : (u : Λ) = π * q := mul_left_cancel₀ (pow_ne_zero k hπ.ne_zero) hEq
  exact hπ.not_isUnit (isUnit_of_mul_isUnit_left (hu ▸ u.isUnit))

/-- Any surjective field homomorphism `K → Ω` has separable minimal relations. -/
private lemma hasSeparableMinimalRelations_of_surjective
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (hsurj : Function.Surjective (algebraMap K Ω)) :
    HasSeparableMinimalRelations K Ω := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  by_cases hp0 : p = 0
  · subst hp0
    have _ : CharZero K := CharP.charP_to_charZero K
    exact hasSeparableMinimalRelations_of_charZero K Ω
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
    apply hasSeparableMinimalRelations_of_linearIndepOn_pow K Ω p hp_prime
    intro s hs
    rw [linearIndepOn_iff] at hs ⊢
    intro l hl hsum
    ext x
    by_contra hx0
    have hx_mem : x ∈ (s : Set Ω) := hl (Finsupp.mem_support_iff.mpr hx0)
    have hx_ne0 : x ≠ 0 := by
      intro hx_eq0
      have h10 : Finsupp.single x (1 : K) = 0 := hs (Finsupp.single x 1)
        (by
          rw [Finsupp.mem_supported]
          intro z hz
          rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hz) with rfl
          exact hx_mem)
        (by simp [hx_eq0])
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg (fun f : Ω →₀ K ↦ f x) h10)
    have huniq : ∀ y ∈ (s : Set Ω), y = x := by
      intro y hy
      by_contra hyx
      obtain ⟨a, ha⟩ := hsurj x
      obtain ⟨b, hb⟩ := hsurj y
      let l' : Ω →₀ K := Finsupp.single x b - Finsupp.single y a
      have hl'_supp : l' ∈ Finsupp.supported K K (s : Set Ω) := by
        rw [Finsupp.mem_supported]
        intro z hz
        have hmem : z = x ∨ z = y := by
          by_contra hnot
          push Not at hnot
          have h0 : l' z = 0 := by
            simp [l', Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2]
          exact Finsupp.mem_support_iff.mp hz h0
        rcases hmem with rfl | rfl
        · exact hx_mem
        · exact hy
      have hl'_sum : Finsupp.linearCombination K _root_.id l' = 0 := by
        simp only [l', map_sub, Finsupp.linearCombination_single, id_eq, Algebra.smul_def, ha, hb]
        ring
      have hl'0 : l' = 0 := hs l' hl'_supp hl'_sum
      have ha0 : a = 0 := by
        have h1 := congrArg (fun f : Ω →₀ K ↦ f y) hl'0
        simpa [l', Finsupp.single_eq_of_ne hyx] using h1
      exact hx_ne0 (by rw [← ha, ha0, map_zero])
    have hl_eq : l = Finsupp.single x (l x) := by
      ext y
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Finsupp.single_eq_of_ne hyx]
        by_contra hly
        exact hyx (huniq y (hl (Finsupp.mem_support_iff.mpr hly)))
    rw [hl_eq, Finsupp.linearCombination_single, Algebra.smul_def] at hsum
    have hcoeff0 : algebraMap K Ω (l x) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero p hx_ne0)
    exact hx0 ((algebraMap K Ω).injective (by simpa using hcoeff0))

public section

/-- Néron `p`-desingularization for an unramified homomorphism `φ : V →+* Λ` from a
characteristic-`0` DVR `V` to a DVR `Λ` (mapping a uniformizer `ϖ` to an irreducible element
`φ ϖ`) with surjective residue map: extends any `y : Fin N → Λ` to `z : Fin M → Λ` (`N ≤ M`)
defined by `h` polynomials `g` over `V` whose Jacobian minor on `σ` is a unit in `Λ`, together
with a unit localizer `t` satisfying `t * q ∈ Ideal.span (Set.range g)` for all `q` vanishing
at `z`. -/
theorem neron_p_desingularization_dvr
    {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    (φ : V →+* Λ) (ϖ : V) (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (φ ϖ))
    (hres : ∀ b : Λ, ∃ a : V, φ ϖ ∣ b - φ a)
    {N : ℕ} (y : Fin N → Λ) :
    ∃ (M h : ℕ) (hNM : N ≤ M) (z : Fin M → Λ) (σ : Fin h ↪ Fin M)
      (g : Fin h → MvPolynomial (Fin M) V) (t : MvPolynomial (Fin M) V),
      (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
      (∀ i : Fin h, eval₂Hom φ z (g i) = 0) ∧
      IsUnit (eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) ∧
      IsUnit (eval₂Hom φ z t) ∧
      ∀ q : MvPolynomial (Fin M) V, eval₂Hom φ z q = 0 → t * q ∈ Ideal.span (Set.range g) := by
  have hφ : Function.Injective φ := injective_of_irreducible_dvr φ hϖ hϖΛ
  have hϖ_prime_V : (Ideal.span ({ϖ} : Set V)).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible hϖ).isPrime
  have hϖ_prime_Λ : (Ideal.span ({φ ϖ} : Set Λ)).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible hϖΛ).isPrime
  have hres_inj : ∀ r : V, φ ϖ ∣ φ r → ϖ ∣ r := fun r hr ↦
    (dvd_iff_map_dvd_of_irreducible φ hϖ hϖΛ r).mp hr
  have hres_sep :
      have _ : (Ideal.span ({ϖ} : Set V)).IsPrime := hϖ_prime_V
      have _ : (Ideal.span ({φ ϖ} : Set Λ)).IsPrime := hϖ_prime_Λ
      have hle : Ideal.span ({ϖ} : Set V) ≤ (Ideal.span ({φ ϖ} : Set Λ)).comap φ := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
      let φbar : V ⧸ Ideal.span ({ϖ} : Set V) →+* Λ ⧸ Ideal.span ({φ ϖ} : Set Λ) :=
        Ideal.quotientMap (Ideal.span ({φ ϖ} : Set Λ)) φ hle
      have hφbar_inj : Function.Injective φbar := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hres_inj r hx))
      let _ : Algebra (FractionRing (V ⧸ Ideal.span ({ϖ} : Set V)))
          (FractionRing (Λ ⧸ Ideal.span ({φ ϖ} : Set Λ))) :=
        RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
      HasSeparableMinimalRelations (FractionRing (V ⧸ Ideal.span ({ϖ} : Set V)))
        (FractionRing (Λ ⧸ Ideal.span ({φ ϖ} : Set Λ))) := by
    have _ : (Ideal.span ({ϖ} : Set V)).IsPrime := hϖ_prime_V
    have _ : (Ideal.span ({φ ϖ} : Set Λ)).IsPrime := hϖ_prime_Λ
    have hle : Ideal.span ({ϖ} : Set V) ≤ (Ideal.span ({φ ϖ} : Set Λ)).comap φ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
    let φbar : V ⧸ Ideal.span ({ϖ} : Set V) →+* Λ ⧸ Ideal.span ({φ ϖ} : Set Λ) :=
      Ideal.quotientMap (Ideal.span ({φ ϖ} : Set Λ)) φ hle
    have hφbar_inj : Function.Injective φbar := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hres_inj r hx))
    have hφbar_surj : Function.Surjective φbar := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := hres b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk]
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm
    let _ : Algebra (FractionRing (V ⧸ Ideal.span ({ϖ} : Set V)))
        (FractionRing (Λ ⧸ Ideal.span ({φ ϖ} : Set Λ))) :=
      RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
    apply hasSeparableMinimalRelations_of_surjective
    intro z
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hz⟩ :=
      IsLocalization.surj (nonZeroDivisors (Λ ⧸ Ideal.span ({φ ϖ} : Set Λ))) z
    obtain ⟨num', rfl⟩ := hφbar_surj num
    obtain ⟨den', rfl⟩ := hφbar_surj den
    let K := FractionRing (V ⧸ Ideal.span ({ϖ} : Set V))
    let Ω := FractionRing (Λ ⧸ Ideal.span ({φ ϖ} : Set Λ))
    refine ⟨algebraMap _ K num' * (algebraMap _ K den')⁻¹, ?_⟩
    have hmap : ∀ x : V ⧸ Ideal.span ({ϖ} : Set V),
        algebraMap K Ω (algebraMap _ K x) = algebraMap _ Ω (φbar x) := fun x ↦
      IsLocalization.map_eq
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φbar hφbar_inj) x
    have hdenΩ : algebraMap _ Ω (φbar den') ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hden (IsFractionRing.injective _ Ω (by simpa using h0))
    rw [map_mul, map_inv₀, hmap, hmap]
    apply mul_right_cancel₀ hdenΩ
    rw [mul_assoc, inv_mul_cancel₀ hdenΩ, mul_one]
    exact hz.symm
  obtain ⟨M, h, hNM, z, σ, g, s₀, hz_cast, hg_ev, hdet_ndvd, hs₀_ne, hs₀_loc⟩ :=
    neron_p_desingularization_general φ hφ ϖ hϖ.ne_zero hϖ_prime_V hϖ_prime_Λ
      (exists_not_pow_dvd_dvr hϖΛ) hres_inj hres_sep y
  have hdet_unit :
      IsUnit (eval₂Hom φ z (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) :=
    (isUnit_iff_not_dvd_of_irreducible_dvr hϖΛ _).mpr hdet_ndvd
  obtain ⟨t, ht_unit, ht_loc⟩ :=
    exists_unit_mul_mem_span_of_jacobian_unit φ hϖ hϖΛ hres z σ g hg_ev hdet_unit s₀ hs₀_ne hs₀_loc
  exact ⟨M, h, hNM, z, σ, g, t, hz_cast, hg_ev, hdet_unit, ht_unit, ht_loc⟩

/-- Néron `p`-desingularization for the polynomial-to-power-series homomorphism
`polyToSeries V Λ n : MvPolynomial (Fin n) V →+* MvPowerSeries (Fin n) Λ` associated to an
unramified algebra `V → Λ` from a characteristic-`0` DVR `V` with finite residue field
`V ⧸ (ϖ)` to a DVR `Λ` (mapping `ϖ` to an irreducible element `algebraMap V Λ ϖ`) with surjective
residue map: extends any `y : Fin N → MvPowerSeries (Fin n) Λ` to
`z : Fin M → MvPowerSeries (Fin n) Λ` (`N ≤ M`) defined by `h` polynomials `g` over
`MvPolynomial (Fin n) V` whose Jacobian minor on `σ` is not divisible by
`MvPowerSeries.C (algebraMap V Λ ϖ)`, together with a nonzero localizer `s₀`. -/
theorem neron_p_desingularization_polySeries
    {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra V Λ]
    (ϖ : V) (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    [Finite (V ⧸ Ideal.span ({ϖ} : Set V))]
    (hres : ∀ b : Λ, ∃ a : V, algebraMap V Λ ϖ ∣ b - algebraMap V Λ a)
    (n : ℕ) {N : ℕ} (y : Fin N → MvPowerSeries (Fin n) Λ) :
    ∃ (M h : ℕ) (hNM : N ≤ M) (z : Fin M → MvPowerSeries (Fin n) Λ) (σ : Fin h ↪ Fin M)
      (g : Fin h → MvPolynomial (Fin M) (MvPolynomial (Fin n) V))
      (s₀ : MvPolynomial (Fin M) (MvPolynomial (Fin n) V)),
      (∀ j : Fin N, z (Fin.castLE hNM j) = y j) ∧
      (∀ i : Fin h, eval₂Hom (polyToSeries V Λ n) z (g i) = 0) ∧
      ¬ (MvPowerSeries.C (algebraMap V Λ ϖ) ∣
        eval₂Hom (polyToSeries V Λ n) z
          (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i)))) ∧
      eval₂Hom (polyToSeries V Λ n) z s₀ ≠ 0 ∧
      ∀ q : MvPolynomial (Fin M) (MvPolynomial (Fin n) V),
        eval₂Hom (polyToSeries V Λ n) z q = 0 → s₀ * q ∈ Ideal.span (Set.range g) := by
  classical
  let R := MvPolynomial (Fin n) V
  let S := MvPowerSeries (Fin n) Λ
  have _ : Nontrivial S := Function.Injective.nontrivial MvPowerSeries.C_injective
  have _ : IsDomain S := NoZeroDivisors.to_isDomain S
  have _ : CharZero R := ⟨fun a b hab ↦
    Nat.cast_injective (MvPolynomial.C_injective (Fin n) V (by simpa using hab))⟩
  let φ : R →+* S := polyToSeries V Λ n
  have hVΛ_inj : Function.Injective (algebraMap V Λ) :=
    injective_of_irreducible_dvr (algebraMap V Λ) hϖ hϖΛ
  have hφ : Function.Injective φ := by
    intro p q hpq
    ext α
    have hα := congrArg (MvPowerSeries.coeff α) hpq
    rw [coeff_polyToSeries V Λ, coeff_polyToSeries V Λ] at hα
    exact hVΛ_inj hα
  let ϖR : R := C ϖ
  have hφϖ : φ ϖR = MvPowerSeries.C (algebraMap V Λ ϖ) := polyToSeries_C V Λ ϖ
  have hϖR_ne : ϖR ≠ 0 := fun h0 ↦ hϖ.ne_zero (C_eq_zero.mp h0)
  have hϖ_prime_R : (Ideal.span ({ϖR} : Set R)).IsPrime := isPrime_span_C_mvPolynomial hϖ (Fin n)
  have hϖ_prime_S : (Ideal.span ({φ ϖR} : Set S)).IsPrime := by
    rw [hφϖ]; exact isPrime_span_C_mvPowerSeries hϖΛ n
  have hsep : ∀ f : S, f ≠ 0 → ∃ k : ℕ, ¬ (φ ϖR) ^ (k + 1) ∣ f := by
    intro f hf
    rw [hφϖ]
    obtain ⟨α, hα⟩ : ∃ α : Fin n →₀ ℕ, MvPowerSeries.coeff α f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf (MvPowerSeries.ext fun α ↦ by rw [hall α, map_zero])
    obtain ⟨k, hk⟩ := exists_not_pow_dvd_dvr hϖΛ (MvPowerSeries.coeff α f) hα
    refine ⟨k, fun ⟨g, hg⟩ ↦ hk ?_⟩
    have hcoeff := congrArg (MvPowerSeries.coeff α) hg
    rw [← map_pow, MvPowerSeries.coeff_C_mul] at hcoeff
    exact ⟨MvPowerSeries.coeff α g, hcoeff⟩
  -- Residue model `MvPolynomial (Fin n) k →+* MvPowerSeries (Fin n) k`.
  have _ : (Ideal.span ({ϖ} : Set V)).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have _ : (Ideal.span ({algebraMap V Λ ϖ} : Set Λ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hϖΛ
  let k := V ⧸ Ideal.span ({ϖ} : Set V)
  let k' := Λ ⧸ Ideal.span ({algebraMap V Λ ϖ} : Set Λ)
  let _ : Field k := Ideal.Quotient.field _
  let _ : Field k' := Ideal.Quotient.field _
  have hle_k : Ideal.span ({ϖ} : Set V) ≤
      (Ideal.span ({algebraMap V Λ ϖ} : Set Λ)).comap (algebraMap V Λ) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
  let resMap : k →+* k' := Ideal.quotientMap (Ideal.span ({algebraMap V Λ ϖ} : Set Λ))
    (algebraMap V Λ) hle_k
  have hres_bij : Function.Bijective resMap := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ((dvd_iff_map_dvd_of_irreducible (algebraMap V Λ) hϖ hϖΛ a).mp hx))
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := hres b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk]
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm
  let e_res : k ≃+* k' := RingEquiv.ofBijective resMap hres_bij
  let qV : V →+* k := Ideal.Quotient.mk _
  let qΛ : Λ →+* k := e_res.symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hqΛ_alg : ∀ a : V, qΛ (algebraMap V Λ a) = qV a := fun a ↦ by
    change e_res.symm (Ideal.Quotient.mk _ (algebraMap V Λ a)) = Ideal.Quotient.mk _ a
    apply e_res.injective
    rw [e_res.apply_symm_apply]
    change Ideal.Quotient.mk _ (algebraMap V Λ a) = resMap (Ideal.Quotient.mk _ a)
    exact (Ideal.quotientMap_mk (H := hle_k)).symm
  let qR : R →+* MvPolynomial (Fin n) k := MvPolynomial.map qV
  have hqR_surj : Function.Surjective qR :=
    MvPolynomial.map_surjective qV Ideal.Quotient.mk_surjective
  have hqR_ker : ∀ p : R, qR p = 0 ↔ ϖR ∣ p := fun p ↦ by
    constructor
    · exact exists_C_mul_of_map_quotient_eq_zero ϖ p
    · rintro ⟨q, rfl⟩
      rw [map_mul]
      change MvPolynomial.map qV (C ϖ) * _ = 0
      rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, zero_mul]
  let qS : S →+* MvPowerSeries (Fin n) k := MvPowerSeries.map qΛ
  have hqS_ker : ∀ f : S, qS f = 0 ↔ φ ϖR ∣ f := fun f ↦ by
    rw [hφϖ]
    constructor
    · intro hf
      have hcoeff : ∀ α : Fin n →₀ ℕ, algebraMap V Λ ϖ ∣ MvPowerSeries.coeff α f := fun α ↦ by
        have hα := congrArg (MvPowerSeries.coeff α) hf
        rw [MvPowerSeries.coeff_map, map_zero] at hα
        have h0 : Ideal.Quotient.mk (Ideal.span ({algebraMap V Λ ϖ} : Set Λ))
            (MvPowerSeries.coeff α f) = 0 :=
          e_res.symm.injective (by simpa [qΛ] using hα)
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      choose c hc using hcoeff
      let g : S := c
      refine ⟨g, ?_⟩
      ext α
      change MvPowerSeries.coeff α f =
        MvPowerSeries.coeff α (MvPowerSeries.C (algebraMap V Λ ϖ) * g)
      rw [MvPowerSeries.coeff_C_mul]
      exact hc α
    · rintro ⟨g, rfl⟩
      rw [map_mul, MvPowerSeries.map_C]
      have h0 : qΛ (algebraMap V Λ ϖ) = 0 := by
        rw [hqΛ_alg]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, map_zero, zero_mul]
  have _ : Nontrivial (MvPowerSeries (Fin n) k) :=
    Function.Injective.nontrivial MvPowerSeries.C_injective
  have _ : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  let ψk : MvPolynomial (Fin n) k →+* MvPowerSeries (Fin n) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hψk_inj : Function.Injective ψk := fun p q h ↦
    MvPolynomial.ext p q fun α ↦ by
      have h1 : MvPowerSeries.coeff α (p : MvPowerSeries (Fin n) k) =
          MvPowerSeries.coeff α (q : MvPowerSeries (Fin n) k) :=
        congrArg (MvPowerSeries.coeff α) h
      simpa [MvPolynomial.coeff_coe] using h1
  have hcomm_res : ∀ p : R, qS (φ p) = ψk (qR p) := fun p ↦ by
    ext α
    change qΛ (MvPowerSeries.coeff α (polyToSeries V Λ n p)) =
      MvPowerSeries.coeff α (MvPolynomial.map qV p : MvPowerSeries (Fin n) k)
    rw [coeff_polyToSeries V Λ, hqΛ_alg, MvPolynomial.coeff_coe, coeff_map]
  obtain ⟨M, h, hNM, z, σ, g, s₀, hz_cast, hg_ev, hdet_ndvd, hs₀_ne, hs₀_loc⟩ :=
    neron_p_desingularization_of_res φ hφ ϖR hϖR_ne hϖ_prime_R hϖ_prime_S hsep
      qR hqR_surj hqR_ker qS hqS_ker ψk hψk_inj hcomm_res
      (hasSeparableMinimalRelations_mvPowerSeries (k := k) n) y
  rw [hφϖ] at hdet_ndvd
  exact ⟨M, h, hNM, z, σ, g, s₀, hz_cast, hg_ev, hdet_ndvd, hs₀_ne, hs₀_loc⟩

end

end Applications

end TauCeti.AlgebraicGeometry
