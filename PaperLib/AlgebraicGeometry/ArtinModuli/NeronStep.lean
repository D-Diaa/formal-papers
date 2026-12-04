module

public import PaperLib.AlgebraicGeometry.ArtinModuli.SeparatingTranscendence
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.AlgebraicGeometry.ArtinModuli.JacobianLocalization
import PaperLib.AlgebraicGeometry.ArtinModuli.NeronMatrix
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Single Desingularization Step for Néron `p`-Desingularization

Provides the single inductive step of Néron `p`-desingularization: when every `h × h` Jacobian
minor of `f` at `y` is divisible by `φ ϖ` while the `σ`-minor is not divisible by
`(φ ϖ) ^ (e + 2)`, adjoins `r` new coordinates `Z` via a lifted residue-level separating system
`(G, s)` and produces a system `F_new` of `r + h` polynomials in `N + r` variables whose
`σ_new`-Jacobian minor is not divisible by `(φ ϖ) ^ (e + 1)`, while preserving the transcendence
basis invariant over `FractionRing R`.

## Main declarations

* `TauCeti.AlgebraicGeometry.neron_p_desingularization_step_of_res`: single desingularization
  step parameterized by an explicit residue domain model `qR : R →+* Rbar`, `qS : S →+* Sbar`,
  `φbar : Rbar →+* Sbar`.
* `TauCeti.AlgebraicGeometry.neron_p_desingularization_step`: single desingularization step for
  the canonical quotient residue model `R ⧸ (ϖ) →+* S ⧸ (φ ϖ)`.
-/

universe u

namespace TauCeti.AlgebraicGeometry

open MvPolynomial

section DesingularizationStep

/-- Extracts an `R[Y]`-valued row relation of the Jacobian matrix of `f` at `y` modulo `φ ϖ` when
every `h × h` minor is divisible by `φ ϖ`. -/
private lemma exists_jacobian_row_relation_mod_prime
    {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (ϖ : R)
    (hϖ_prime_R : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (hϖ_prime_S : (Ideal.span ({φ ϖ} : Set S)).IsPrime)
    (hres_inj : ∀ r : R, φ ϖ ∣ φ r → ϖ ∣ r)
    {N h : ℕ} (y : Fin N → S) (f : Fin h → MvPolynomial (Fin N) R)
    (hminors : ∀ σ' : Fin h ↪ Fin N,
      φ ϖ ∣ eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ' j) (f i)))) :
    ∃ (μ : Fin h → MvPolynomial (Fin N) R) (i₀ : Fin h),
      ¬ (φ ϖ ∣ eval₂Hom φ y (μ i₀)) ∧
      ∀ j : Fin N, φ ϖ ∣ eval₂Hom φ y (∑ i : Fin h, μ i * pderiv j (f i)) := by
  classical
  have _ : (Ideal.span ({ϖ} : Set R)).IsPrime := hϖ_prime_R
  have _ : (Ideal.span ({φ ϖ} : Set S)).IsPrime := hϖ_prime_S
  let Rbar := R ⧸ Ideal.span ({ϖ} : Set R)
  let Sbar := S ⧸ Ideal.span ({φ ϖ} : Set S)
  let qR : R →+* Rbar := Ideal.Quotient.mk _
  let qS : S →+* Sbar := Ideal.Quotient.mk _
  have hle : Ideal.span ({ϖ} : Set R) ≤ (Ideal.span ({φ ϖ} : Set S)).comap φ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
  let φbar : Rbar →+* Sbar := Ideal.quotientMap (Ideal.span ({φ ϖ} : Set S)) φ hle
  have hφbar_inj : Function.Injective φbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hres_inj r hx))
  let Kbar := FractionRing Rbar
  let Ωbar := FractionRing Sbar
  let _ : Algebra Kbar Ωbar := RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
  let ybar : Fin N → Sbar := fun j ↦ qS (y j)
  let yΩ : Fin N → Ωbar := fun j ↦ algebraMap Sbar Ωbar (ybar j)
  have hcomm_q : ∀ p : MvPolynomial (Fin N) R,
      qS (eval₂Hom φ y p) = eval₂Hom φbar ybar (MvPolynomial.map qR p) := by
    intro p
    have h : qS.comp (eval₂Hom φ y) = (eval₂Hom φbar ybar).comp (MvPolynomial.map qR) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, eval₂Hom_C, map_C, qR, qS, φbar]
        exact (Ideal.quotientMap_mk (H := hle)).symm
      · intro j; simp [ybar]
    exact congrArg (fun g : MvPolynomial (Fin N) R →+* Sbar ↦ g p) h
  have hcomm_K : ∀ p : MvPolynomial (Fin N) Rbar,
      aeval yΩ (MvPolynomial.map (algebraMap Rbar Kbar) p) =
        algebraMap Sbar Ωbar (eval₂Hom φbar ybar p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [map_C, aeval_C, eval₂Hom_C]
      exact IsLocalization.map_eq
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φbar hφbar_inj) r
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p j hp => simp [map_mul, hp, yΩ]
  let A_bar : Subalgebra Kbar Ωbar := Algebra.adjoin Kbar (Set.range yΩ)
  let L_bar : IntermediateField Kbar Ωbar := IntermediateField.adjoin Kbar (Set.range yΩ)
  let fbar : Fin h → MvPolynomial (Fin N) Rbar := fun i ↦ MvPolynomial.map qR (f i)
  let fK : Fin h → MvPolynomial (Fin N) Kbar :=
    fun i ↦ MvPolynomial.map (algebraMap Rbar Kbar) (fbar i)
  let J_L : Matrix (Fin h) (Fin N) L_bar :=
    Matrix.of fun i j ↦
      ⟨aeval yΩ (pderiv j (fK i)),
        IntermediateField.algebra_adjoin_le_adjoin Kbar _
          (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨pderiv j (fK i), rfl⟩)⟩
  have hJ_minors : ∀ σ' : Fin h ↪ Fin N, (J_L.submatrix id σ').det = 0 := by
    intro σ'
    apply L_bar.val.injective
    rw [map_zero, RingHom.map_det L_bar.val.toRingHom]
    have hmat : L_bar.val.toRingHom.mapMatrix (J_L.submatrix id σ') =
        ((algebraMap Sbar Ωbar).comp qS).mapMatrix
          (Matrix.of fun i j : Fin h ↦ eval₂Hom φ y (pderiv (σ' j) (f i))) := by
      ext i j
      change aeval yΩ (pderiv (σ' j) (fK i)) =
        algebraMap Sbar Ωbar (qS (eval₂Hom φ y (pderiv (σ' j) (f i))))
      dsimp [fK, fbar]
      rw [pderiv_map, hcomm_K, pderiv_map, ← hcomm_q]
      rfl
    rw [hmat, ← RingHom.map_det ((algebraMap Sbar Ωbar).comp qS), RingHom.comp_apply]
    have hdet_eq : (Matrix.of fun i j : Fin h ↦ eval₂Hom φ y (pderiv (σ' j) (f i))).det =
        eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ' j) (f i))) := by
      rw [RingHom.map_det (eval₂Hom φ y)]; rfl
    rw [hdet_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hminors σ')),
      map_zero]
  obtain ⟨μ_L, ⟨i₀, hi₀⟩, hμ_L⟩ := exists_row_relation_of_forall_minor_eq_zero J_L hJ_minors
  let S_μ : Finset L_bar := Finset.univ.image μ_L
  have hd_A : ∃ dA : A_bar,
      (dA : Ωbar) ≠ 0 ∧ ∀ i : Fin h, (dA : Ωbar) * (μ_L i : Ωbar) ∈ A_bar := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    obtain ⟨⟨dA, hdA⟩, hmult⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A_bar) S_μ
    refine ⟨dA, fun h0 ↦ ?_, fun i ↦ ?_⟩
    · have hdA0 : dA = 0 := Subtype.ext h0
      exact zero_notMem_nonZeroDivisors (hdA0 ▸ hdA)
    · obtain ⟨b, hb⟩ := hmult (μ_L i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hval : (b : Ωbar) = (dA : Ωbar) * (μ_L i : Ωbar) := by
        have h1 := congrArg L_bar.val hb
        rw [Algebra.smul_def, map_mul] at h1
        exact h1
      exact hval ▸ b.2
  obtain ⟨dA, hdA0, hdA_mem⟩ := hd_A
  have hlift_K : ∀ i : Fin h, ∃ p : MvPolynomial (Fin N) Kbar,
      aeval yΩ p = (dA : Ωbar) * (μ_L i : Ωbar) := fun i ↦ by
    have hmem : (dA : Ωbar) * (μ_L i : Ωbar) ∈ Algebra.adjoin Kbar (Set.range yΩ) := hdA_mem i
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    exact hmem
  choose μK hμK using hlift_K
  obtain ⟨dR, μbar, hdR0, hμbar⟩ := clear_denominators_mvPoly_fin μK
  have hlift_R : ∀ i : Fin h, ∃ p : MvPolynomial (Fin N) R, MvPolynomial.map qR p = μbar i :=
    fun i ↦ MvPolynomial.map_surjective qR Ideal.Quotient.mk_surjective (μbar i)
  choose μ hμ using hlift_R
  refine ⟨μ, i₀, ?_, ?_⟩
  · intro hdvd
    have h0 : algebraMap Sbar Ωbar (eval₂Hom φbar ybar (μbar i₀)) = 0 := by
      rw [← hμ i₀, ← hcomm_q,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd), map_zero]
    rw [← hcomm_K, hμbar i₀, map_mul, aeval_C, hμK i₀] at h0
    have hdR_ne : algebraMap Rbar Kbar dR ≠ 0 := fun h ↦
      hdR0 (IsFractionRing.injective Rbar Kbar (by simpa using h))
    have hdRK_ne : algebraMap Kbar Ωbar (algebraMap Rbar Kbar dR) ≠ 0 := fun h ↦
      hdR_ne ((algebraMap Kbar Ωbar).injective (by simpa using h))
    have hμ_ne : (μ_L i₀ : Ωbar) ≠ 0 := fun h ↦ hi₀ (Subtype.ext h)
    exact mul_ne_zero hdRK_ne (mul_ne_zero hdA0 hμ_ne) h0
  · intro j
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective Sbar Ωbar
    rw [map_zero, hcomm_q, ← hcomm_K]
    have hsum_K : MvPolynomial.map (algebraMap Rbar Kbar)
        (MvPolynomial.map qR (∑ i : Fin h, μ i * pderiv j (f i))) =
        C (algebraMap Rbar Kbar dR) * ∑ i : Fin h, μK i * pderiv j (fK i) := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [fK, fbar]
      rw [map_mul, map_mul, hμ i, pderiv_map, pderiv_map]
      have hμi : MvPolynomial.map (algebraMap Rbar Kbar) (μbar i) =
          C (algebraMap Rbar Kbar dR) * μK i := hμbar i
      rw [hμi, mul_assoc]
    rw [hsum_K, map_mul, map_sum]
    have hrel0 : ∑ i : Fin h, aeval yΩ (μK i * pderiv j (fK i)) = 0 := by
      have hterm : ∀ i : Fin h, aeval yΩ (μK i * pderiv j (fK i)) =
          (dA : Ωbar) * ((μ_L i : Ωbar) * aeval yΩ (pderiv j (fK i))) := fun i ↦ by
        rw [map_mul, hμK i, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      change (dA : Ωbar) * ∑ i : Fin h, L_bar.val (μ_L i * J_L i j) = 0
      rw [← map_sum, hμ_L j, map_zero, mul_zero]
    rw [hrel0, mul_zero]

/-- Constructs the residue-level separating system `(r, τ, G, s)` lifted to `R[Y]` with `s`-ideal
membership for polynomials vanishing at `y` modulo `φ ϖ`, given any concrete residue domain
model `Rbar →+* Sbar`. -/
private lemma exists_residue_lifted_system
    {R S Rbar Sbar : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing S]
    [CommRing Rbar] [IsDomain Rbar] [CommRing Sbar] [IsDomain Sbar]
    (φ : R →+* S) (ϖ : R)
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
    ∃ (r : ℕ) (τ : Fin r ↪ Fin N) (G : Fin r → MvPolynomial (Fin N) R)
      (s : MvPolynomial (Fin N) R),
      (∀ a : Fin r, φ ϖ ∣ eval₂Hom φ y (G a)) ∧
      ¬ (φ ϖ ∣ eval₂Hom φ y (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a)))) ∧
      ¬ (φ ϖ ∣ eval₂Hom φ y s) ∧
      ∀ q : MvPolynomial (Fin N) R, φ ϖ ∣ eval₂Hom φ y q →
        ∃ (c : Fin r → MvPolynomial (Fin N) R) (hq : MvPolynomial (Fin N) R),
          s * q = (∑ a : Fin r, c a * G a) + C ϖ * hq := by
  classical
  have _ : IsNoetherianRing Rbar := isNoetherianRing_of_surjective R Rbar qR hqR_surj
  let Kbar := FractionRing Rbar
  let Ωbar := FractionRing Sbar
  let _ : Algebra Kbar Ωbar := RingHom.toAlgebra (IsFractionRing.map hφbar_inj)
  let ybar : Fin N → Sbar := fun j ↦ qS (y j)
  let yΩ : Fin N → Ωbar := fun j ↦ algebraMap Sbar Ωbar (ybar j)
  have hcomm_q : ∀ p : MvPolynomial (Fin N) R,
      qS (eval₂Hom φ y p) = eval₂Hom φbar ybar (MvPolynomial.map qR p) := by
    intro p
    have h : qS.comp (eval₂Hom φ y) = (eval₂Hom φbar ybar).comp (MvPolynomial.map qR) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, eval₂Hom_C, map_C]
        exact hcomm_res r
      · intro j; simp [ybar]
    exact congrArg (fun g : MvPolynomial (Fin N) R →+* Sbar ↦ g p) h
  have hcomm_K : ∀ p : MvPolynomial (Fin N) Rbar,
      aeval yΩ (MvPolynomial.map (algebraMap Rbar Kbar) p) =
        algebraMap Sbar Ωbar (eval₂Hom φbar ybar p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [map_C, aeval_C, eval₂Hom_C]
      exact IsLocalization.map_eq
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φbar hφbar_inj) r
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p j hp => simp [map_mul, hp, yΩ]
  obtain ⟨r, τ, G_K, _, _, hGK_ev, hGK_det, hind_u, hsep_u⟩ :=
    exists_separating_jacobian_system hres_sep yΩ Finset.univ
  obtain ⟨d, G_bar, hd_ne, hG_bar_eq⟩ := clear_denominators_mvPoly_fin G_K
  have hG_bar_ev : ∀ a : Fin r, eval₂Hom φbar ybar (G_bar a) = 0 := fun a ↦ by
    apply IsFractionRing.injective Sbar Ωbar
    rw [map_zero, ← hcomm_K, hG_bar_eq a, map_mul, hGK_ev a, mul_zero]
  have hG_bar_det :
      eval₂Hom φbar ybar (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_bar a))) ≠ 0 := by
    intro h0
    have hΩ0 : aeval yΩ (MvPolynomial.map (algebraMap Rbar Kbar)
        (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_bar a)))) = 0 := by
      rw [hcomm_K, h0, map_zero]
    have hmat : MvPolynomial.map (algebraMap Rbar Kbar)
        (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_bar a))) =
        (C (algebraMap Rbar Kbar d)) ^ r *
          Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_K a)) := by
      rw [RingHom.map_det (MvPolynomial.map (algebraMap Rbar Kbar))]
      have hm : (MvPolynomial.map (algebraMap Rbar Kbar)).mapMatrix
            (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_bar a)) =
          (C (algebraMap Rbar Kbar d) : MvPolynomial (Fin N) Kbar) •
            (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_K a)) := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, ← pderiv_map]
        have hGa : MvPolynomial.map (algebraMap Rbar Kbar) (G_bar a) =
            C (algebraMap Rbar Kbar d) * G_K a := hG_bar_eq a
        rw [hGa, pderiv_mul, pderiv_C, zero_mul, zero_add]
      rw [hm, Matrix.det_smul, Fintype.card_fin]
    rw [hmat, map_mul, map_pow, aeval_C] at hΩ0
    have hdK : algebraMap Kbar Ωbar (algebraMap Rbar Kbar d) ≠ 0 := fun h ↦
      hd_ne (IsFractionRing.injective Rbar Kbar
        ((algebraMap Kbar Ωbar).injective (by simpa using h)))
    exact mul_ne_zero (pow_ne_zero r hdK) hGK_det hΩ0
  let eOther : {ν : Fin N // ν ∉ Set.range τ} ≃
      {ν : Fin N // ν ∈ (Finset.univ : Finset (Fin N)) ∧ ν ∉ Set.range τ} :=
    { toFun := fun ν ↦ ⟨ν.1, Finset.mem_univ _, ν.2⟩
      invFun := fun ν ↦ ⟨ν.1, ν.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrange_o : Set.range (fun ν : {ν : Fin N // ν ∉ Set.range τ} ↦ yΩ ν.1) =
      Set.range (fun ν : {ν : Fin N // ν ∈ (Finset.univ : Finset (Fin N)) ∧ ν ∉ Set.range τ} ↦
        yΩ ν.1) := by
    ext x; constructor
    · rintro ⟨ν, rfl⟩; exact ⟨eOther ν, rfl⟩
    · rintro ⟨ν, rfl⟩; exact ⟨eOther.symm ν, rfl⟩
  have halg_bar :
      AlgebraicIndependent Kbar (fun ν : {ν : Fin N // ν ∉ Set.range τ} ↦ yΩ ν.1) ∧
      ∀ j : Fin N, IsSeparable (IntermediateField.adjoin Kbar
        (Set.range (fun ν : {ν : Fin N // ν ∉ Set.range τ} ↦ yΩ ν.1))) (yΩ j) :=
    ⟨hind_u.comp eOther eOther.injective, fun j ↦ by
      rw [hrange_o]; exact hsep_u j (Finset.mem_univ j)⟩
  obtain ⟨s_bar, hs_bar_ne, hs_bar_loc⟩ :=
    jacobian_localization_domain φbar hφbar_inj ybar τ G_bar hG_bar_ev hG_bar_det halg_bar
  choose G hG using fun a : Fin r ↦ MvPolynomial.map_surjective qR hqR_surj (G_bar a)
  obtain ⟨s, hs⟩ := MvPolynomial.map_surjective qR hqR_surj s_bar
  refine ⟨r, τ, G, s, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [← hqS_ker, hcomm_q, hG a, hG_bar_ev a]
  · intro hdvd
    apply hG_bar_det
    have hq0 : qS (eval₂Hom φ y
        (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a)))) = 0 :=
      (hqS_ker _).mpr hdvd
    rw [hcomm_q, RingHom.map_det (MvPolynomial.map qR)] at hq0
    have hm : (MvPolynomial.map qR).mapMatrix (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a)) =
        Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G_bar a) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← pderiv_map, hG a]
    rwa [hm] at hq0
  · intro hdvd
    apply hs_bar_ne
    have hq0 : qS (eval₂Hom φ y s) = 0 := (hqS_ker _).mpr hdvd
    rwa [hcomm_q, hs] at hq0
  · intro q hq
    have hqbar : eval₂Hom φbar ybar (MvPolynomial.map qR q) = 0 := by
      rw [← hcomm_q]
      exact (hqS_ker _).mpr hq
    have hmem := hs_bar_loc (MvPolynomial.map qR q) hqbar
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c_bar, hc_bar⟩ := hmem
    choose c hc using fun a : Fin r ↦ MvPolynomial.map_surjective qR hqR_surj (c_bar a)
    let diff : MvPolynomial (Fin N) R := s * q - ∑ a : Fin r, c a * G a
    have hdiff0 : MvPolynomial.map qR diff = 0 := by
      dsimp [diff]
      rw [map_sub, map_mul, map_sum, hs]
      simp_rw [map_mul, hc, hG]
      rw [hc_bar, sub_self]
    have hcoeff : ∀ m : Fin N →₀ ℕ, ϖ ∣ diff.coeff m := fun m ↦ by
      have hm := congrArg (fun p : MvPolynomial (Fin N) Rbar ↦ p.coeff m) hdiff0
      rw [coeff_map] at hm
      exact (hqR_ker _).mp (by simpa using hm)
    choose d_cf hd_cf using hcoeff
    let hq_poly : MvPolynomial (Fin N) R := ∑ m ∈ diff.support, monomial m (d_cf m)
    have hq_eq : diff = C ϖ * hq_poly := by
      conv_lhs => rw [diff.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [C_mul_monomial, hd_cf m]
    exact ⟨c, hq_poly, eq_add_of_sub_eq' hq_eq⟩

public section

/-- Single Néron `p`-desingularization step parameterized by a concrete residue domain model
`qR : R →+* Rbar`, `qS : S →+* Sbar`, `φbar : Rbar →+* Sbar`: for an injective homomorphism
`φ : R →+* S` from a Noetherian domain `R` to a domain `S`, a nonzero `ϖ : R` generating prime
ideals in `R` and `S` whose residue fraction-field extension has separable minimal relations, and
a vanishing system `f` whose `h × h` Jacobian minors are all divisible by `φ ϖ` while the
`σ`-minor is not divisible by `(φ ϖ) ^ (e + 2)`, adjoins `r` coordinates to obtain a system
`F_new` of `r + h` polynomials in `N + r` variables whose `σ_new`-minor is not divisible by
`(φ ϖ) ^ (e + 1)`, while preserving the transcendence basis invariant over `FractionRing R`. -/
theorem neron_p_desingularization_step_of_res
    {R S Rbar Sbar : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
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
      HasSeparableMinimalRelations (FractionRing Rbar) (FractionRing Sbar))
    {N h e : ℕ} (y : Fin N → S) (f : Fin h → MvPolynomial (Fin N) R)
    (hf : ∀ i : Fin h, eval₂Hom φ y (f i) = 0)
    (σ : Fin h ↪ Fin N)
    (hdet : ¬ ((φ ϖ) ^ (e + 2) ∣
      eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)))))
    (hminors : ∀ σ' : Fin h ↪ Fin N,
      φ ϖ ∣ eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ' j) (f i))))
    (B₀ : Finset (Fin N)) (hB₀_card : B₀.card + h = N)
    (hB₀_alg : let _ : Algebra (FractionRing R) (FractionRing S) :=
        RingHom.toAlgebra (IsFractionRing.map hφ)
      let yΩ : Fin N → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y j)
      AlgebraicIndependent (FractionRing R) (fun ν : B₀ ↦ yΩ ν.1) ∧
      ∀ j : Fin N, IsAlgebraic
        (IntermediateField.adjoin (FractionRing R) (Set.range (fun ν : B₀ ↦ yΩ ν.1))) (yΩ j)) :
    ∃ (r : ℕ) (y' : Fin (N + r) → S)
      (F_new : Fin (r + h) → MvPolynomial (Fin (N + r)) R)
      (σ_new : Fin (r + h) ↪ Fin (N + r)) (B₀' : Finset (Fin (N + r))),
      (∀ j : Fin N, y' (Fin.castAdd r j) = y j) ∧
      (∀ i : Fin (r + h), eval₂Hom φ y' (F_new i) = 0) ∧
      ¬ ((φ ϖ) ^ (e + 1) ∣
        eval₂Hom φ y'
          (Matrix.det (Matrix.of fun i j : Fin (r + h) ↦ pderiv (σ_new j) (F_new i)))) ∧
      B₀'.card + (r + h) = N + r ∧
      (let _ : Algebra (FractionRing R) (FractionRing S) :=
          RingHom.toAlgebra (IsFractionRing.map hφ)
        let y'Ω : Fin (N + r) → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y' j)
        AlgebraicIndependent (FractionRing R) (fun ν : B₀' ↦ y'Ω ν.1) ∧
        ∀ j : Fin (N + r), IsAlgebraic
          (IntermediateField.adjoin (FractionRing R)
            (Set.range (fun ν : B₀' ↦ y'Ω ν.1))) (y'Ω j)) := by
  classical
  let π : S := φ ϖ
  have hπ_ne : π ≠ 0 := fun h0 ↦ hϖ_ne (hφ (by simpa [π] using h0))
  have hres_inj : ∀ r : R, φ ϖ ∣ φ r → ϖ ∣ r := fun r hr ↦ by
    have h0 : φbar (qR r) = 0 := by rw [← hcomm_res, (hqS_ker _).mpr hr]
    exact (hqR_ker r).mp (hφbar_inj (by simpa using h0))
  obtain ⟨μ, i₀, hμ_ndvd, hμ_rel⟩ :=
    exists_jacobian_row_relation_mod_prime φ ϖ hϖ_prime_R hϖ_prime_S hres_inj y f hminors
  let f_til : MvPolynomial (Fin N) R := ∑ i : Fin h, μ i * f i
  have hf_til_ev : eval₂Hom φ y f_til = 0 := by
    simp [f_til, map_sum, map_mul, hf]
  have hf_til_pderiv : ∀ j : Fin N,
      eval₂Hom φ y (pderiv j f_til) = eval₂Hom φ y (∑ i : Fin h, μ i * pderiv j (f i)) := by
    intro j
    simp only [f_til, map_sum, pderiv_mul, map_add, map_mul, hf, mul_zero, zero_add]
  have hf_til_pd_dvd : ∀ j : Fin N, π ∣ eval₂Hom φ y (pderiv j f_til) := fun j ↦ by
    rw [hf_til_pderiv j]; exact hμ_rel j
  obtain ⟨r, τ, G, s, hG_dvd, hG_det_ndvd, hs_ndvd, hs_mem⟩ :=
    exists_residue_lifted_system φ ϖ qR hqR_surj hqR_ker qS hqS_ker φbar hφbar_inj
      hcomm_res hres_sep y
  choose Z hZ using hG_dvd
  -- Decompose `s * f i` for every `i : Fin h`.
  have hf_div : ∀ i : Fin h, ∃ (c : Fin r → MvPolynomial (Fin N) R)
      (hp : MvPolynomial (Fin N) R), s * f i = (∑ a : Fin r, c a * G a) + C ϖ * hp :=
    fun i ↦ hs_mem (f i) (by rw [hf i]; exact dvd_zero _)
  choose c_f h_f hsf_eq using hf_div
  -- Decompose `s * f_til` and show `π ∣ c₀ a (y)` for all `a : Fin r`.
  obtain ⟨c₀, h_til, hsf_til⟩ := hs_mem f_til (by rw [hf_til_ev]; exact dvd_zero _)
  have hc₀_dvd : ∀ a : Fin r, π ∣ eval₂Hom φ y (c₀ a) := by
    have h_row0 : ∀ b : Fin r,
        π ∣ ∑ a : Fin r, eval₂Hom φ y (c₀ a) * eval₂Hom φ y (pderiv (τ b) (G a)) := by
      intro b
      have hd := congrArg (fun p ↦ eval₂Hom φ y (pderiv (τ b) p)) hsf_til
      simp only [pderiv_mul, map_add, map_mul, map_sum, pderiv_C, zero_mul, zero_add,
        eval₂Hom_C, hf_til_ev, mul_zero, Finset.sum_add_distrib] at hd
      have hterm1 : π ∣ ∑ a : Fin r, eval₂Hom φ y (pderiv (τ b) (c₀ a)) * eval₂Hom φ y (G a) :=
        Finset.dvd_sum fun a _ ↦ dvd_mul_of_dvd_right ⟨Z a, hZ a⟩ _
      have hEq : ∑ a : Fin r, eval₂Hom φ y (c₀ a) * eval₂Hom φ y (pderiv (τ b) (G a)) =
          eval₂Hom φ y s * eval₂Hom φ y (pderiv (τ b) f_til) -
            (∑ a : Fin r, eval₂Hom φ y (pderiv (τ b) (c₀ a)) * eval₂Hom φ y (G a)) -
            π * eval₂Hom φ y (pderiv (τ b) h_til) := by
        linear_combination -hd
      rw [hEq]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (hf_til_pd_dvd (τ b)) _) hterm1)
        (dvd_mul_right π _)
    have _ : (Ideal.span ({π} : Set S)).IsPrime := hϖ_prime_S
    let Sbar := S ⧸ Ideal.span ({π} : Set S)
    let Ωbar := FractionRing Sbar
    let toΩ : S →+* Ωbar := (algebraMap Sbar Ωbar).comp (Ideal.Quotient.mk _)
    let M_Ω : Matrix (Fin r) (Fin r) Ωbar :=
      Matrix.of fun a b ↦ toΩ (eval₂Hom φ y (pderiv (τ b) (G a)))
    have hM_det : M_Ω.det ≠ 0 := by
      intro h0
      apply hG_det_ndvd
      have h1 : toΩ (eval₂Hom φ y
          (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a)))) = 0 := by
        rw [RingHom.map_det (eval₂Hom φ y), RingHom.map_det toΩ]
        exact h0
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective Sbar Ωbar (by simpa [toΩ] using h1)))
    have hMT_inv : M_Ω.transpose⁻¹ * M_Ω.transpose = 1 :=
      Matrix.nonsing_inv_mul M_Ω.transpose (IsUnit.mk0 _ (by rwa [Matrix.det_transpose]))
    let v : Fin r → Ωbar := fun a ↦ toΩ (eval₂Hom φ y (c₀ a))
    have hMv0 : M_Ω.transpose.mulVec v = 0 := by
      ext b
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_Ω, Matrix.of_apply,
        Pi.zero_apply, v]
      have hsum : ∑ a : Fin r, toΩ (eval₂Hom φ y (pderiv (τ b) (G a))) *
          toΩ (eval₂Hom φ y (c₀ a)) =
          toΩ (∑ a : Fin r, eval₂Hom φ y (c₀ a) * eval₂Hom φ y (pderiv (τ b) (G a))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, mul_comm]
      rw [hsum]
      change algebraMap Sbar Ωbar (Ideal.Quotient.mk _ _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h_row0 b)), map_zero]
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin r) (Fin r) Ωbar).mulVec v := (Matrix.one_mulVec v).symm
        _ = (M_Ω.transpose⁻¹ * M_Ω.transpose).mulVec v := by rw [hMT_inv]
        _ = M_Ω.transpose⁻¹.mulVec (M_Ω.transpose.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMv0, Matrix.mulVec_zero]
    intro a
    have ha0 : toΩ (eval₂Hom φ y (c₀ a)) = 0 := congr_fun hv0 a
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective Sbar Ωbar (by simpa [toΩ] using ha0)))
  -- Decompose each `s * c₀ a` and then `s * h₀`.
  choose d_c e'_c hsc₀_eq using fun a : Fin r ↦ hs_mem (c₀ a) (hc₀_dvd a)
  let h₀ : MvPolynomial (Fin N) R := s * h_til + ∑ a : Fin r, e'_c a * G a
  have hs2_ftil : s ^ 2 * f_til =
      (∑ a : Fin r, ∑ b : Fin r, d_c a b * G b * G a) + C ϖ * h₀ := by
    have h1 : s ^ 2 * f_til = s * (s * f_til) := by ring
    rw [h1, hsf_til, mul_add, Finset.mul_sum]
    have h2 : ∑ a : Fin r, s * (c₀ a * G a) =
        (∑ a : Fin r, ∑ b : Fin r, d_c a b * G b * G a) +
          C ϖ * ∑ a : Fin r, e'_c a * G a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmul : s * (c₀ a * G a) = (s * c₀ a) * G a := by ring
      rw [hmul, hsc₀_eq a, add_mul, Finset.sum_mul]
      ring
    rw [h2]
    dsimp [h₀]
    ring
  have hh₀_dvd : π ∣ eval₂Hom φ y h₀ := by
    have hev := congrArg (eval₂Hom φ y) hs2_ftil
    rw [map_mul, hf_til_ev, mul_zero, map_add, map_mul, eval₂Hom_C] at hev
    have hsum_eq : eval₂Hom φ y (∑ a : Fin r, ∑ b : Fin r, d_c a b * G b * G a) =
        π * (π * ∑ a : Fin r, ∑ b : Fin r, eval₂Hom φ y (d_c a b) * Z b * Z a) := by
      simp only [map_sum, map_mul, hZ]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum_eq] at hev
    have hmul0 : π * (π * (∑ a : Fin r, ∑ b : Fin r, eval₂Hom φ y (d_c a b) * Z b * Z a) +
        eval₂Hom φ y h₀) = 0 := by linear_combination -hev
    have hsum0 := (mul_eq_zero.mp hmul0).resolve_left hπ_ne
    exact ⟨-(∑ a : Fin r, ∑ b : Fin r, eval₂Hom φ y (d_c a b) * Z b * Z a), by
      linear_combination hsum0⟩
  obtain ⟨e_h, h₁, hsh₀_eq⟩ := hs_mem h₀ hh₀_dvd
  have hs3_ftil : s ^ 3 * f_til =
      (∑ a : Fin r, ∑ b : Fin r, s * d_c a b * G b * G a) +
      C ϖ * (∑ a : Fin r, e_h a * G a) + C ϖ ^ 2 * h₁ := by
    have h1 : s ^ 3 * f_til = s * (s ^ 2 * f_til) := by ring
    rw [h1, hs2_ftil, mul_add]
    have h2 : s * (C ϖ * h₀) = C ϖ * (s * h₀) := by ring
    rw [h2, hsh₀_eq, Finset.mul_sum]
    have h3 : ∑ a : Fin r, s * ∑ b : Fin r, d_c a b * G b * G a =
        ∑ a : Fin r, ∑ b : Fin r, s * d_c a b * G b * G a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h3]
    ring
  -- Build the augmented variables and polynomials in `R[Y, Z]`.
  let ιY : MvPolynomial (Fin N) R →+* MvPolynomial (Fin (N + r)) R :=
    (rename (Fin.castAdd r)).toRingHom
  let Zv : Fin r → MvPolynomial (Fin (N + r)) R := fun a ↦ X (Fin.natAdd N a)
  let y' : Fin (N + r) → S := Sum.elim y Z ∘ finSumFinEquiv.symm
  have hy'_cast : ∀ j : Fin N, y' (Fin.castAdd r j) = y j := fun j ↦ by
    dsimp [y']
    have h : finSumFinEquiv.symm (Fin.castAdd r j) = Sum.inl j := by
      apply finSumFinEquiv.injective; simp
    rw [h]; rfl
  have hy'_nat : ∀ a : Fin r, y' (Fin.natAdd N a) = Z a := fun a ↦ by
    dsimp [y']
    have h : finSumFinEquiv.symm (Fin.natAdd N a) = Sum.inr a := by
      apply finSumFinEquiv.injective; simp
    rw [h]; rfl
  have hev_ιY : ∀ p : MvPolynomial (Fin N) R, eval₂Hom φ y' (ιY p) = eval₂Hom φ y p :=
    eval₂Hom_append_rename_castAdd φ y Z
  have hpderiv_ιY_cast : ∀ (j : Fin N) (p : MvPolynomial (Fin N) R),
      pderiv (Fin.castAdd r j) (ιY p) = ιY (pderiv j p) := fun j p ↦
    pderiv_rename (Fin.castAdd_injective N r) j p
  have hpderiv_ιY_nat : ∀ (b : Fin r) (p : MvPolynomial (Fin N) R),
      pderiv (Fin.natAdd N b) (ιY p) = 0 := pderiv_natAdd_rename_castAdd
  let H_top : Fin r → MvPolynomial (Fin (N + r)) R := fun a ↦ ιY (G a) - C ϖ * Zv a
  have hH_top_ev : ∀ a : Fin r, eval₂Hom φ y' (H_top a) = 0 := fun a ↦ by
    simp only [H_top, map_sub, map_mul, hev_ιY, eval₂Hom_C, Zv, eval₂Hom_X', hy'_nat, hZ a]
    exact sub_self _
  let F_reg : Fin h → MvPolynomial (Fin (N + r)) R :=
    fun i ↦ ιY (h_f i) + ∑ a : Fin r, ιY (c_f i a) * Zv a
  have hF_reg_id : ∀ i : Fin h,
      C ϖ * F_reg i + ∑ a : Fin r, ιY (c_f i a) * H_top a = ιY s * ιY (f i) := fun i ↦ by
    have h1 : C ϖ * F_reg i + ∑ a : Fin r, ιY (c_f i a) * H_top a =
        ιY (C ϖ * h_f i + ∑ a : Fin r, c_f i a * G a) := by
      dsimp [F_reg, H_top]
      rw [mul_add, Finset.mul_sum, map_add, map_mul, map_sum]
      have hC : ιY (C ϖ) = C ϖ := rename_C _ _
      rw [hC, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul]; ring
    rw [h1, add_comm (C ϖ * h_f i), ← hsf_eq i, map_mul]
  have hF_reg_ev : ∀ i : Fin h, eval₂Hom φ y' (F_reg i) = 0 := fun i ↦ by
    have h1 := congrArg (eval₂Hom φ y') (hF_reg_id i)
    simp only [map_add, map_mul, map_sum, eval₂Hom_C, hH_top_ev, mul_zero, Finset.sum_const_zero,
      add_zero, hev_ιY, hf i] at h1
    exact (mul_eq_zero.mp h1).resolve_left hπ_ne
  let F_til : MvPolynomial (Fin (N + r)) R :=
    (∑ a : Fin r, ∑ b : Fin r, ιY (s * d_c a b) * Zv b * Zv a) +
      (∑ a : Fin r, ιY (e_h a) * Zv a) + ιY h₁
  let P_til : Fin r → MvPolynomial (Fin (N + r)) R := fun a ↦
    C ϖ * ιY (e_h a) + (∑ b : Fin r, ιY (s * d_c a b) * ιY (G b)) +
      (∑ b : Fin r, ιY (s * d_c b a) * (C ϖ * Zv b))
  have hF_til_id :
      C ϖ ^ 2 * F_til + ∑ a : Fin r, P_til a * H_top a = ιY (s ^ 3) * ιY f_til := by
    have hquad : ∀ a b : Fin r,
        C ϖ ^ 2 * (ιY (s * d_c a b) * Zv b * Zv a) +
          ιY (s * d_c a b) * ιY (G b) * H_top a +
          ιY (s * d_c a b) * (C ϖ * Zv a) * H_top b =
        ιY (s * d_c a b * G b * G a) := fun a b ↦ by
      simp only [H_top, map_mul]
      ring
    have hsum_quad :
        C ϖ ^ 2 * (∑ a : Fin r, ∑ b : Fin r, ιY (s * d_c a b) * Zv b * Zv a) +
        (∑ a : Fin r, (∑ b : Fin r, ιY (s * d_c a b) * ιY (G b)) * H_top a) +
        (∑ a : Fin r, (∑ b : Fin r, ιY (s * d_c b a) * (C ϖ * Zv b)) * H_top a) =
        ιY (∑ a : Fin r, ∑ b : Fin r, s * d_c a b * G b * G a) := by
      have hswap :
          ∑ a : Fin r, (∑ b : Fin r, ιY (s * d_c b a) * (C ϖ * Zv b)) * H_top a =
          ∑ a : Fin r, ∑ b : Fin r, ιY (s * d_c a b) * (C ϖ * Zv a) * H_top b := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum, map_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hquad a b
    have hlin :
        C ϖ ^ 2 * (∑ a : Fin r, ιY (e_h a) * Zv a) +
          ∑ a : Fin r, C ϖ * ιY (e_h a) * H_top a =
        ιY (C ϖ * ∑ a : Fin r, e_h a * G a) := by
      have hC : ιY (C ϖ) = C ϖ := rename_C _ _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, hC, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [H_top]
      rw [map_mul]; ring
    have hP_split : ∑ a : Fin r, P_til a * H_top a =
        (∑ a : Fin r, C ϖ * ιY (e_h a) * H_top a) +
        (∑ a : Fin r, (∑ b : Fin r, ιY (s * d_c a b) * ιY (G b)) * H_top a) +
        (∑ a : Fin r, (∑ b : Fin r, ιY (s * d_c b a) * (C ϖ * Zv b)) * H_top a) := by
      dsimp [P_til]
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hC2 : ιY (C ϖ ^ 2 * h₁) = C ϖ ^ 2 * ιY h₁ := by
      rw [map_mul, map_pow, show ιY (C ϖ) = C ϖ from rename_C _ _]
    have htot := congrArg ιY hs3_ftil
    rw [map_mul, map_add, map_add, hC2] at htot
    rw [htot, ← hsum_quad, ← hlin, hP_split]
    dsimp [F_til]
    ring
  have hF_til_ev : eval₂Hom φ y' F_til = 0 := by
    have h1 := congrArg (eval₂Hom φ y') hF_til_id
    simp only [map_add, map_mul, map_pow, map_sum, eval₂Hom_C, hH_top_ev, mul_zero,
      Finset.sum_const_zero, add_zero, hev_ιY, hf_til_ev] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hπ_ne)
  -- Assemble the `(r + h)` system `F_new`.
  let F_sum : Fin r ⊕ Fin h → MvPolynomial (Fin (N + r)) R :=
    Sum.elim H_top (fun i ↦ if i = i₀ then F_til else F_reg i)
  let F_new : Fin (r + h) → MvPolynomial (Fin (N + r)) R := F_sum ∘ finSumFinEquiv.symm
  have hF_new_ev : ∀ i : Fin (r + h), eval₂Hom φ y' (F_new i) = 0 := fun i ↦ by
    dsimp [F_new, F_sum]
    cases finSumFinEquiv.symm i with
    | inl a => exact hH_top_ev a
    | inr k =>
      simp only [Sum.elim_inr]
      split_ifs
      · exact hF_til_ev
      · exact hF_reg_ev k
  -- Set up the Jacobian relation `M_row * J_new = W` over `S`, then localize at `P_S = (π)`.
  let J_f : Matrix (Fin h) (Fin N) S := Matrix.of fun i j ↦ eval₂Hom φ y (pderiv j (f i))
  let G_mat : Matrix (Fin r) (Fin N) S := Matrix.of fun a j ↦ eval₂Hom φ y (pderiv j (G a))
  let L_mat : Matrix (Fin h) (Fin h) S :=
    Matrix.of fun i k ↦
      if i = i₀ then eval₂Hom φ y (s ^ 3) * eval₂Hom φ y (μ k)
      else if i = k then eval₂Hom φ y s else 0
  let A_mat : Matrix (Fin h) (Fin N) S := L_mat * J_f
  let J_sum : Matrix (Fin r ⊕ Fin h) (Fin N ⊕ Fin r) S :=
    Matrix.of fun row col ↦ eval₂Hom φ y' (pderiv (finSumFinEquiv col) (F_sum row))
  let C_bl : Matrix (Fin h) (Fin r) S :=
    Matrix.of fun i a ↦ if i = i₀ then eval₂Hom φ y' (P_til a) else eval₂Hom φ y (c_f i a)
  let D_br : Matrix (Fin h) (Fin h) S :=
    Matrix.diagonal fun i ↦ if i = i₀ then π ^ 2 else π
  let M_row : Matrix (Fin r ⊕ Fin h) (Fin r ⊕ Fin h) S := Matrix.fromBlocks 1 0 C_bl D_br
  let W_S : Matrix (Fin r ⊕ Fin h) (Fin N ⊕ Fin r) S :=
    Matrix.fromBlocks G_mat ((-π) • (1 : Matrix (Fin r) (Fin r) S)) A_mat 0
  have hMJ_eq : M_row * J_sum = W_S := by
    ext row col
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases row with
    | inl a =>
      have h2 : ∑ i : Fin h, M_row (Sum.inl a) (Sum.inr i) * J_sum (Sum.inr i) col = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [M_row]
      rw [h2, add_zero]
      have h1 : ∑ b : Fin r, M_row (Sum.inl a) (Sum.inl b) * J_sum (Sum.inl b) col =
          J_sum (Sum.inl a) col := by
        have hterm : ∀ b : Fin r, M_row (Sum.inl a) (Sum.inl b) * J_sum (Sum.inl b) col =
            if a = b then J_sum (Sum.inl a) col else 0 := fun b ↦ by
          simp only [M_row, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
          split_ifs with h
          · subst h; simp
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h1]
      cases col with
      | inl j =>
        change eval₂Hom φ y' (pderiv (Fin.castAdd r j) (ιY (G a) - C ϖ * Zv a)) = G_mat a j
        have hne : Fin.natAdd N a ≠ Fin.castAdd r j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [map_sub, pderiv_mul, pderiv_C, zero_mul, add_zero, Zv, pderiv_X_of_ne hne,
          mul_zero, sub_zero, hpderiv_ιY_cast, hev_ιY, G_mat, Matrix.of_apply]
      | inr b =>
        change eval₂Hom φ y' (pderiv (Fin.natAdd N b) (ιY (G a) - C ϖ * Zv a)) =
          ((-π) • (1 : Matrix (Fin r) (Fin r) S)) a b
        simp only [map_sub, hpderiv_ιY_nat, zero_sub, pderiv_mul, pderiv_C, zero_mul,
          Zv, pderiv_X, map_neg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp [π]
        · have hne : Fin.natAdd N a ≠ Fin.natAdd N b := fun h ↦ hab (Fin.natAdd_injective _ _ h)
          simp [hab, hne]
    | inr i =>
      have h2 : ∑ k : Fin h, M_row (Sum.inr i) (Sum.inr k) * J_sum (Sum.inr k) col =
          (if i = i₀ then π ^ 2 else π) * J_sum (Sum.inr i) col := by
        have hterm : ∀ k : Fin h, M_row (Sum.inr i) (Sum.inr k) * J_sum (Sum.inr k) col =
            if i = k then (if i = i₀ then π ^ 2 else π) * J_sum (Sum.inr i) col else 0 :=
          fun k ↦ by
            by_cases hik : i = k
            · subst hik; simp [M_row, D_br]
            · simp [M_row, D_br, hik]
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h2]
      by_cases hi : i = i₀
      · rcases hi with rfl
        have hd := congrArg (fun p ↦ eval₂Hom φ y' (pderiv (finSumFinEquiv col) p)) hF_til_id
        simp only [map_add, map_sum, pderiv_mul, pderiv_C, pderiv_pow, zero_mul, mul_zero,
          zero_add, map_mul, map_pow, eval₂Hom_C, hH_top_ev, hev_ιY, hf_til_ev] at hd
        have hlhs : (∑ a : Fin r, M_row (Sum.inr i) (Sum.inl a) * J_sum (Sum.inl a) col) +
            π ^ 2 * J_sum (Sum.inr i) col =
            eval₂Hom φ y (s ^ 3) * eval₂Hom φ y' (pderiv (finSumFinEquiv col) (ιY f_til)) := by
          rw [map_pow, ← hd, add_comm]
          congr 1
          · simp [J_sum, F_sum, π]
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [M_row, C_bl, J_sum, F_sum]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlhs]
        cases col with
        | inl j =>
          change eval₂Hom φ y (s ^ 3) * eval₂Hom φ y' (pderiv (Fin.castAdd r j) (ιY f_til)) =
            (L_mat * J_f) i j
          rw [hpderiv_ιY_cast, hev_ιY, hf_til_pderiv j, map_sum, Finset.mul_sum, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [L_mat, J_f, map_mul, mul_assoc]
        | inr b =>
          change eval₂Hom φ y (s ^ 3) * eval₂Hom φ y' (pderiv (Fin.natAdd N b) (ιY f_til)) = 0
          rw [hpderiv_ιY_nat, map_zero, mul_zero]
      · have hd := congrArg (fun p ↦ eval₂Hom φ y' (pderiv (finSumFinEquiv col) p)) (hF_reg_id i)
        simp only [map_add, map_sum, pderiv_mul, pderiv_C, zero_mul, mul_zero, zero_add,
          map_mul, eval₂Hom_C, hH_top_ev, hev_ιY, hf i] at hd
        have hlhs : (∑ a : Fin r, M_row (Sum.inr i) (Sum.inl a) * J_sum (Sum.inl a) col) +
            π * J_sum (Sum.inr i) col =
            eval₂Hom φ y s * eval₂Hom φ y' (pderiv (finSumFinEquiv col) (ιY (f i))) := by
          rw [← hd, add_comm]
          congr 1
          · simp [J_sum, F_sum, hi, π]
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [M_row, C_bl, hi, J_sum, F_sum]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hlhs]
        cases col with
        | inl j =>
          change eval₂Hom φ y s * eval₂Hom φ y' (pderiv (Fin.castAdd r j) (ιY (f i))) =
            (L_mat * J_f) i j
          rw [hpderiv_ιY_cast, hev_ιY, Matrix.mul_apply]
          have hterm : ∀ k : Fin h, L_mat i k * J_f k j =
              if i = k then eval₂Hom φ y s * eval₂Hom φ y (pderiv j (f i)) else 0 := fun k ↦ by
            simp only [L_mat, J_f, Matrix.of_apply, hi, ↓reduceIte]
            split_ifs with hk
            · subst hk; rfl
            · simp
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        | inr b =>
          change eval₂Hom φ y s * eval₂Hom φ y' (pderiv (Fin.natAdd N b) (ιY (f i))) = 0
          rw [hpderiv_ιY_nat, map_zero, mul_zero]
  -- Compute `det M_row = π ^ (h + 1)` and `¬ (π ∣ det L_mat)`.
  have hM_row_det : M_row.det = π ^ (h + 1) := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then π ^ 2 else π) = π ^ (h - 1) := by
      calc ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then π ^ 2 else π)
          = ∏ _i ∈ Finset.univ.erase i₀, π :=
            Finset.prod_congr rfl fun i hi ↦ by
              simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
        _ = π ^ (Finset.univ.erase i₀).card := Finset.prod_const π
        _ = π ^ (h - 1) := by simp
    rw [hrest, ← pow_add]
    have hh_pos : 1 ≤ h := Fin.pos i₀
    congr 1; omega
  have hL_det_ndvd : ¬ (π ∣ L_mat.det) := by
    have hL_det : L_mat.det =
        (eval₂Hom φ y (s ^ 3) * eval₂Hom φ y (μ i₀)) * eval₂Hom φ y s ^ (h - 1) :=
      det_updateRow_diagonal i₀ (eval₂Hom φ y s) (fun k ↦ eval₂Hom φ y (s ^ 3) * eval₂Hom φ y (μ k))
    rw [hL_det, map_pow]
    intro hdvd
    have h1 : eval₂Hom φ y s ^ 3 * eval₂Hom φ y (μ i₀) * eval₂Hom φ y s ^ (h - 1) ∈
        Ideal.span ({π} : Set S) := Ideal.mem_span_singleton.mpr hdvd
    rcases hϖ_prime_S.mem_or_mem h1 with h2 | h3
    · rcases hϖ_prime_S.mem_or_mem h2 with h4 | h5
      · exact hs_ndvd (Ideal.mem_span_singleton.mp (hϖ_prime_S.mem_of_pow_mem 3 h4))
      · exact hμ_ndvd (Ideal.mem_span_singleton.mp h5)
    · exact hs_ndvd (Ideal.mem_span_singleton.mp (hϖ_prime_S.mem_of_pow_mem (h - 1) h3))
  -- Apply the matrix valuation lemma over `B_loc := Localization.AtPrime (Ideal.span {π})`.
  have _ : (Ideal.span ({π} : Set S)).IsPrime := hϖ_prime_S
  let P_S : Ideal S := Ideal.span {π}
  let B_loc := Localization.AtPrime P_S
  have _ : IsDomain B_loc :=
    IsLocalization.isDomain_localization P_S.primeCompl_le_nonZeroDivisors
  let ιB : S →+* B_loc := algebraMap S B_loc
  have hιB_inj : Function.Injective ιB :=
    IsLocalization.injective B_loc P_S.primeCompl_le_nonZeroDivisors
  let πB : B_loc := ιB π
  have hπB_ne : πB ≠ 0 := fun h0 ↦ hπ_ne (hιB_inj (by simpa [πB] using h0))
  have hnot_dvd_loc : ∀ (x : S) (k : ℕ), ¬ (π ^ k ∣ x) → ¬ (πB ^ k ∣ ιB x) := by
    intro x k hnd ⟨q, hq⟩
    obtain ⟨⟨b, ⟨t, ht⟩⟩, hqt⟩ := IsLocalization.surj P_S.primeCompl q
    have ht_ndvd : ¬ (π ∣ t) := fun h ↦ ht (Ideal.mem_span_singleton.mpr h)
    have hmul : ιB (t * x) = ιB (π ^ k * b) := by
      rw [map_mul, map_mul, map_pow, hq]
      change ιB t * (πB ^ k * q) = πB ^ k * ιB b
      have hqt' : q * ιB t = ιB b := hqt
      linear_combination πB ^ k * hqt'
    have hsx : π ^ k ∣ t * x := ⟨b, hιB_inj hmul⟩
    exact hnd (pow_dvd_of_dvd_mul_left_prime hπ_ne hϖ_prime_S ht_ndvd k hsx)
  let G_B : Matrix (Fin r) (Fin N) B_loc := G_mat.map ιB
  let A_B : Matrix (Fin h) (Fin N) B_loc := A_mat.map ιB
  have hG_B_unit : IsUnit (G_B.submatrix id τ).det := by
    have hdet_eq : (G_B.submatrix id τ).det =
        ιB (eval₂Hom φ y (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a)))) := by
      rw [RingHom.map_det (eval₂Hom φ y), RingHom.map_det ιB]
      rfl
    rw [hdet_eq]
    have hnotP : eval₂Hom φ y (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (G a))) ∉ P_S :=
      fun hm ↦ hG_det_ndvd (Ideal.mem_span_singleton.mp hm)
    exact IsLocalization.map_units B_loc (⟨_, hnotP⟩ : P_S.primeCompl)
  have hA_B_ndvd : ¬ (πB ^ (e + 2) ∣ (A_B.submatrix id σ).det) := by
    have hdet_A : (A_mat.submatrix id σ).det =
        L_mat.det * eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i))) := by
      have hsub : A_mat.submatrix id σ = L_mat * (J_f.submatrix id σ) := by
        ext i j; simp [A_mat, Matrix.mul_apply]
      rw [hsub, Matrix.det_mul, RingHom.map_det (eval₂Hom φ y)]
      rfl
    have hA_S_ndvd : ¬ (π ^ (e + 2) ∣ (A_mat.submatrix id σ).det) := by
      rw [hdet_A]
      intro hdvd
      exact hdet (pow_dvd_of_dvd_mul_left_prime hπ_ne hϖ_prime_S hL_det_ndvd (e + 2) hdvd)
    have hdet_B : (A_B.submatrix id σ).det = ιB (A_mat.submatrix id σ).det := by
      rw [RingHom.map_det ιB]; rfl
    rw [hdet_B]
    exact hnot_dvd_loc _ (e + 2) hA_S_ndvd
  obtain ⟨u, σ_new, D, hu_le, hD_ndvd, hW_det⟩ :=
    exists_augmented_minor_not_dvd_of_unit_minor πB G_B τ hG_B_unit A_B σ hA_B_ndvd
  -- Compare with `M_row * J_new = W_S` to get `¬ (π ^ (e + 1) ∣ det J_new|_{σ_new})`.
  have hdet_new_ndvd : ¬ (π ^ (e + 1) ∣
      eval₂Hom φ y'
        (Matrix.det (Matrix.of fun i j : Fin (r + h) ↦ pderiv (σ_new j) (F_new i)))) := by
    intro hdvd
    let J_fin : Matrix (Fin (r + h)) (Fin (N + r)) S :=
      J_sum.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let M_fin : Matrix (Fin (r + h)) (Fin (r + h)) S :=
      M_row.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let W_fin_S : Matrix (Fin (r + h)) (Fin (N + r)) S :=
      W_S.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hMJ_fin : M_fin * J_fin = W_fin_S := by
      ext i j
      rw [Matrix.mul_apply]
      change ∑ k : Fin (r + h),
        M_row (finSumFinEquiv.symm i) (finSumFinEquiv.symm k) *
        J_sum (finSumFinEquiv.symm k) (finSumFinEquiv.symm j) =
        W_S (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      rw [Equiv.sum_comp finSumFinEquiv.symm (fun x ↦
        M_row (finSumFinEquiv.symm i) x * J_sum x (finSumFinEquiv.symm j)),
        ← Matrix.mul_apply, hMJ_eq]
    have hW_map : W_fin_S.map ιB =
        (Matrix.fromBlocks G_B ((-πB) • (1 : Matrix (Fin r) (Fin r) B_loc)) A_B 0).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      simp only [W_fin_S, W_S, Matrix.map_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
      · rfl
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [πB]
      · rfl
      · simp
    let d_new : S :=
      eval₂Hom φ y' (Matrix.det (Matrix.of fun i j : Fin (r + h) ↦ pderiv (σ_new j) (F_new i)))
    have hJ_det : (J_fin.submatrix id σ_new).det = d_new := by
      change (J_fin.submatrix id σ_new).det =
        eval₂Hom φ y' (Matrix.det (Matrix.of fun i j : Fin (r + h) ↦ pderiv (σ_new j) (F_new i)))
      rw [RingHom.map_det (eval₂Hom φ y')]
      congr 1; ext i j
      simp [J_fin, J_sum, F_new]
    have hM_fin_det : M_fin.det = π ^ (h + 1) := by
      have hre : M_fin = Matrix.reindex finSumFinEquiv finSumFinEquiv M_row := by
        ext i j; rfl
      rw [hre, Matrix.det_reindex_self, hM_row_det]
    have hdet_rel : πB ^ (h + 1) * ιB d_new = (-πB) ^ u * D := by
      rw [← hW_det, ← hW_map]
      have h1 : ((W_fin_S.map ιB).submatrix id σ_new).det = ιB ((W_fin_S.submatrix id σ_new).det) :=
        by rw [RingHom.map_det ιB]; rfl
      rw [h1, ← hMJ_fin]
      have hsub : (M_fin * J_fin).submatrix id σ_new = M_fin * (J_fin.submatrix id σ_new) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hsub, Matrix.det_mul, hM_fin_det, hJ_det, map_mul, map_pow]
    obtain ⟨w, hw⟩ := hdvd
    have hw' : d_new = π ^ (e + 1) * w := hw
    have hpow_eq : πB ^ u * ((-1 : B_loc) ^ u * D) =
        πB ^ u * (πB ^ (e + 2) * (πB ^ (h - u) * ιB w)) := by
      have hneg : (-πB) ^ u = (-1 : B_loc) ^ u * πB ^ u := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hexp : u + (e + 2) + (h - u) = (h + 1) + (e + 1) := by omega
      calc πB ^ u * ((-1 : B_loc) ^ u * D)
          = (-πB) ^ u * D := by rw [hneg]; ring
        _ = πB ^ (h + 1) * ιB d_new := hdet_rel.symm
        _ = πB ^ (h + 1) * (πB ^ (e + 1) * ιB w) := by
            rw [hw', map_mul, map_pow]
        _ = πB ^ ((h + 1) + (e + 1)) * ιB w := by rw [← mul_assoc, ← pow_add]
        _ = πB ^ (u + (e + 2) + (h - u)) * ιB w := by rw [hexp]
        _ = πB ^ u * (πB ^ (e + 2) * (πB ^ (h - u) * ιB w)) := by
            rw [pow_add, pow_add]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero u hπB_ne) hpow_eq
    apply hD_ndvd
    refine ⟨(-1 : B_loc) ^ u * (πB ^ (h - u) * ιB w), ?_⟩
    have hsq : (-1 : B_loc) ^ u * (-1 : B_loc) ^ u = 1 := by
      rw [← mul_pow]; norm_num
    calc D = ((-1 : B_loc) ^ u * (-1 : B_loc) ^ u) * D := by rw [hsq, one_mul]
      _ = (-1 : B_loc) ^ u * ((-1 : B_loc) ^ u * D) := by ring
      _ = (-1 : B_loc) ^ u * (πB ^ (e + 2) * (πB ^ (h - u) * ιB w)) := by rw [hcancel]
      _ = πB ^ (e + 2) * ((-1 : B_loc) ^ u * (πB ^ (h - u) * ιB w)) := by ring
  -- Verify the transcendence basis invariant for `B₀' := B₀.image (Fin.castAdd r)`.
  let B₀' : Finset (Fin (N + r)) := B₀.image (Fin.castAdd r)
  have hB₀'_card : B₀'.card + (r + h) = N + r := by
    rw [Finset.card_image_of_injective B₀ (Fin.castAdd_injective N r)]
    omega
  refine ⟨r, y', F_new, σ_new, B₀', hy'_cast, hF_new_ev, hdet_new_ndvd, hB₀'_card, ?_⟩
  let K := FractionRing R
  let Ω := FractionRing S
  let _ : Algebra K Ω := RingHom.toAlgebra (IsFractionRing.map hφ)
  let yΩ : Fin N → Ω := fun j ↦ algebraMap S Ω (y j)
  let y'Ω : Fin (N + r) → Ω := fun j ↦ algebraMap S Ω (y' j)
  obtain ⟨hB₀_ind, hB₀_isAlg⟩ := hB₀_alg
  let eB : B₀ ≃ B₀' :=
    Equiv.ofBijective (fun ν ↦ ⟨Fin.castAdd r ν.1, Finset.mem_image_of_mem _ ν.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (Fin.castAdd_injective N r (congrArg Subtype.val hab)),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨⟨j, hj⟩, rfl⟩⟩
  have heB_val : ∀ ν : B₀, y'Ω (eB ν).1 = yΩ ν.1 := fun ν ↦ by
    dsimp [y'Ω, yΩ]
    congr 1
    change y' (Fin.castAdd r ν.1) = y ν.1
    exact hy'_cast ν.1
  have hB₀'_ind : AlgebraicIndependent K (fun ν : B₀' ↦ y'Ω ν.1) := by
    have hcomp : (fun ν : B₀' ↦ y'Ω ν.1) = (fun ν : B₀ ↦ yΩ ν.1) ∘ eB.symm := by
      ext ν
      simp only [Function.comp_apply, ← heB_val (eB.symm ν), Equiv.apply_symm_apply]
    rw [hcomp]
    exact hB₀_ind.comp eB.symm eB.symm.injective
  have hrange_B : Set.range (fun ν : B₀' ↦ y'Ω ν.1) = Set.range (fun ν : B₀ ↦ yΩ ν.1) := by
    ext x; constructor
    · rintro ⟨ν, rfl⟩
      refine ⟨eB.symm ν, ?_⟩
      change yΩ (eB.symm ν).1 = y'Ω ν.1
      rw [← heB_val (eB.symm ν), Equiv.apply_symm_apply]
    · rintro ⟨ν, rfl⟩; exact ⟨eB ν, heB_val ν⟩
  refine ⟨hB₀'_ind, fun k ↦ ?_⟩
  rw [hrange_B]
  let K₀ : IntermediateField K Ω := IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ yΩ ν.1))
  cases hk : finSumFinEquiv.symm k with
  | inl j =>
    have hk_eq : k = Fin.castAdd r j := by
      have := congrArg finSumFinEquiv hk
      simpa using this
    subst hk_eq
    change IsAlgebraic K₀ (algebraMap S Ω (y' (Fin.castAdd r j)))
    rw [hy'_cast]
    exact hB₀_isAlg j
  | inr a =>
    have hk_eq : k = Fin.natAdd N a := by
      have := congrArg finSumFinEquiv hk
      simpa using this
    subst hk_eq
    change IsAlgebraic K₀ (algebraMap S Ω (y' (Fin.natAdd N a)))
    rw [hy'_nat]
    let L : IntermediateField K₀ Ω := IntermediateField.adjoin K₀ (Set.range yΩ)
    have hL_alg : Algebra.IsAlgebraic K₀ L :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨j, rfl⟩; exact (hB₀_isAlg j).isIntegral)
    have hcomm_Ω : ∀ p : MvPolynomial (Fin N) R,
        algebraMap S Ω (eval₂Hom φ y p) ∈ L := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [eval₂Hom_C]
        have hEq : algebraMap S Ω (φ c) = algebraMap K Ω (algebraMap R K c) :=
          (IsLocalization.map_eq
            (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) c).symm
        rw [hEq]
        exact IntermediateField.algebraMap_mem L (algebraMap K K₀ (algebraMap R K c))
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact L.add_mem hp₁ hp₂
      | mul_X p j hp =>
        rw [map_mul, eval₂Hom_X', map_mul]
        exact L.mul_mem hp (IntermediateField.subset_adjoin K₀ _ ⟨j, rfl⟩)
    have hπ_mem : algebraMap S Ω π ∈ L := by
      have hEq : algebraMap S Ω π = algebraMap K Ω (algebraMap R K ϖ) :=
        (IsLocalization.map_eq
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) ϖ).symm
      rw [hEq]
      exact IntermediateField.algebraMap_mem L (algebraMap K K₀ (algebraMap R K ϖ))
    have hπΩ_ne : algebraMap S Ω π ≠ 0 := fun h0 ↦
      hπ_ne (IsFractionRing.injective S Ω (by simpa using h0))
    have hZa_mem : algebraMap S Ω (Z a) ∈ L := by
      have h1 : algebraMap S Ω (Z a) =
          (algebraMap S Ω π)⁻¹ * algebraMap S Ω (eval₂Hom φ y (G a)) := by
        rw [hZ a, map_mul, inv_mul_cancel_left₀ hπΩ_ne]
      rw [h1]
      exact L.mul_mem (L.inv_mem hπ_mem) (hcomm_Ω (G a))
    exact (isAlgebraic_algebraMap_iff (algebraMap L Ω).injective).mpr
      (hL_alg.isAlgebraic ⟨algebraMap S Ω (Z a), hZa_mem⟩)

/-- Single Néron `p`-desingularization step for the canonical quotient residue model: given an
injective homomorphism `φ : R →+* S` from a Noetherian domain `R` to a domain `S`, a nonzero
`ϖ : R` generating prime ideals in `R` and `S` with residue injectivity and separable minimal
relations on residue fraction fields, if every `h × h` Jacobian minor of a vanishing system `f`
at `y` is divisible by `φ ϖ` while the `σ`-minor is not divisible by `(φ ϖ) ^ (e + 2)`, adjoins
`r` new coordinates and produces a system `F_new` of `r + h` polynomials in `N + r` variables
whose `σ_new`-Jacobian minor is not divisible by `(φ ϖ) ^ (e + 1)`, preserving the transcendence
basis invariant over `FractionRing R`. -/
theorem neron_p_desingularization_step
    {R S : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ)
    (ϖ : R) (hϖ_ne : ϖ ≠ 0)
    (hϖ_prime_R : (Ideal.span ({ϖ} : Set R)).IsPrime)
    (hϖ_prime_S : (Ideal.span ({φ ϖ} : Set S)).IsPrime)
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
    {N h e : ℕ} (y : Fin N → S) (f : Fin h → MvPolynomial (Fin N) R)
    (hf : ∀ i : Fin h, eval₂Hom φ y (f i) = 0)
    (σ : Fin h ↪ Fin N)
    (hdet : ¬ ((φ ϖ) ^ (e + 2) ∣
      eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (f i)))))
    (hminors : ∀ σ' : Fin h ↪ Fin N,
      φ ϖ ∣ eval₂Hom φ y (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ' j) (f i))))
    (B₀ : Finset (Fin N)) (hB₀_card : B₀.card + h = N)
    (hB₀_alg : let _ : Algebra (FractionRing R) (FractionRing S) :=
        RingHom.toAlgebra (IsFractionRing.map hφ)
      let yΩ : Fin N → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y j)
      AlgebraicIndependent (FractionRing R) (fun ν : B₀ ↦ yΩ ν.1) ∧
      ∀ j : Fin N, IsAlgebraic
        (IntermediateField.adjoin (FractionRing R) (Set.range (fun ν : B₀ ↦ yΩ ν.1))) (yΩ j)) :
    ∃ (r : ℕ) (y' : Fin (N + r) → S)
      (F_new : Fin (r + h) → MvPolynomial (Fin (N + r)) R)
      (σ_new : Fin (r + h) ↪ Fin (N + r)) (B₀' : Finset (Fin (N + r))),
      (∀ j : Fin N, y' (Fin.castAdd r j) = y j) ∧
      (∀ i : Fin (r + h), eval₂Hom φ y' (F_new i) = 0) ∧
      ¬ ((φ ϖ) ^ (e + 1) ∣
        eval₂Hom φ y'
          (Matrix.det (Matrix.of fun i j : Fin (r + h) ↦ pderiv (σ_new j) (F_new i)))) ∧
      B₀'.card + (r + h) = N + r ∧
      (let _ : Algebra (FractionRing R) (FractionRing S) :=
          RingHom.toAlgebra (IsFractionRing.map hφ)
        let y'Ω : Fin (N + r) → FractionRing S := fun j ↦ algebraMap S (FractionRing S) (y' j)
        AlgebraicIndependent (FractionRing R) (fun ν : B₀' ↦ y'Ω ν.1) ∧
        ∀ j : Fin (N + r), IsAlgebraic
          (IntermediateField.adjoin (FractionRing R)
            (Set.range (fun ν : B₀' ↦ y'Ω ν.1))) (y'Ω j)) := by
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
  exact neron_p_desingularization_step_of_res φ hφ ϖ hϖ_ne hϖ_prime_R hϖ_prime_S
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    (fun r ↦ by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
    (Ideal.Quotient.mk _)
    (fun x ↦ by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
    φbar hφbar_inj (fun r ↦ (Ideal.quotientMap_mk (H := hle)).symm) hres_sep
    y f hf σ hdet hminors B₀ hB₀_card hB₀_alg

end

end DesingularizationStep

end TauCeti.AlgebraicGeometry
