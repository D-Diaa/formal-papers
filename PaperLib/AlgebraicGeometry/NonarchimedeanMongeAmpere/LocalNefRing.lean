module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Valuation.Integral

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Commutative Algebra Helpers for Inductive Dimension Reduction

Proves polynomial Gauss-lemma content factorization over valuation subrings, transcendence-degree
drop at nonzero primes, and Going-Down/Zariski-localization prime lifting lemmas used in
`LocalNefSlice`.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry

section CommAlgSlice

instance mvPolynomial_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => by
    let e : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    exact IsIntegrallyClosed.of_equiv e.symm
  | n + 1 => by
    have _ : IsIntegrallyClosed (MvPolynomial (Fin n) R) := mvPolynomial_isIntegrallyClosed n
    let e : MvPolynomial (Fin (n + 1)) R ≃+* Polynomial (MvPolynomial (Fin n) R) :=
      (MvPolynomial.finSuccEquiv R n).toRingEquiv
    exact IsIntegrallyClosed.of_equiv e.symm

/-- For a nonzero prime `Q` in a finite-transcendence-degree `K`-domain `A`, the residue field
`κ(Q)` has strictly smaller transcendence degree over `K` than `Frac(A)`. -/
theorem trdeg_residueField_lt_of_ne_bot {K A : Type u} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (hfin : Algebra.trdeg K (FractionRing A) < ℵ₀)
    {Q : Ideal A} [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg K Q.ResidueField < Algebra.trdeg K (FractionRing A) := by
  classical
  let L := FractionRing A
  let AQ := Localization.AtPrime Q
  let κQ := Q.ResidueField
  let toL : AQ →+* L := IsLocalization.lift (M := Q.primeCompl) (g := algebraMap A L)
    (fun s ↦ isUnit_iff_ne_zero.mpr (by
      intro h0
      exact s.2 (by
        rw [IsFractionRing.injective A L (h0.trans (map_zero _).symm)]
        exact Q.zero_mem)))
  have htoL_app : ∀ a : A, toL (algebraMap A AQ a) = algebraMap A L a :=
    fun a ↦ IsLocalization.lift_eq _ a
  have htoL_K : ∀ c : K, toL (algebraMap K AQ c) = algebraMap K L c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K A AQ, htoL_app, ← IsScalarTower.algebraMap_apply K A L]
  let toLAlg : AQ →ₐ[K] L := { toL with commutes' := htoL_K }
  have htoL_inj : Function.Injective toL := by
    intro u v huv
    obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl u
    obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl v
    have hmul := congrArg (· * (algebraMap A L s₁.1 * algebraMap A L s₂.1)) huv
    have hm1 : toL (IsLocalization.mk' AQ a₁ s₁) * algebraMap A L s₁.1 =
        algebraMap A L a₁ := by
      rw [← htoL_app, ← map_mul, mul_comm, IsLocalization.mk'_spec' AQ a₁ s₁, htoL_app]
    have hm2 : toL (IsLocalization.mk' AQ a₂ s₂) * algebraMap A L s₂.1 =
        algebraMap A L a₂ := by
      rw [← htoL_app, ← map_mul, mul_comm, IsLocalization.mk'_spec' AQ a₂ s₂, htoL_app]
    have hEq : algebraMap A L (a₁ * s₂.1) = algebraMap A L (a₂ * s₁.1) := by
      rw [map_mul, map_mul, ← hm1, ← hm2]
      calc toL (IsLocalization.mk' AQ a₁ s₁) * algebraMap A L s₁.1 * algebraMap A L s₂.1
          = toL (IsLocalization.mk' AQ a₁ s₁) *
              (algebraMap A L s₁.1 * algebraMap A L s₂.1) := by ring
        _ = toL (IsLocalization.mk' AQ a₂ s₂) *
              (algebraMap A L s₁.1 * algebraMap A L s₂.1) := hmul
        _ = toL (IsLocalization.mk' AQ a₂ s₂) * algebraMap A L s₂.1 *
              algebraMap A L s₁.1 := by ring
    have ha_eq : a₁ * s₂.1 = a₂ * s₁.1 := IsFractionRing.injective A L hEq
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm s₂.1 a₁, ha_eq, mul_comm a₂ s₁.1])
  obtain ⟨s, hs_ind⟩ := exists_isTranscendenceBasis K κQ
  let ι := s
  let x : ι → κQ := Subtype.val
  have hx_ind : AlgebraicIndependent K x := hs_ind.1
  have hx_card : #ι = Algebra.trdeg K κQ := hs_ind.cardinalMk_eq_trdeg
  suffices hlt : #ι < Algebra.trdeg K L by simpa [hx_card] using hlt
  choose y hy using fun i : ι ↦ IsLocalRing.residue_surjective (x i)
  have hy_ind : AlgebraicIndependent K (fun i ↦ toL (y i)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply hx_ind
    rw [map_zero]
    have hAQ0 : MvPolynomial.aeval y P = 0 := by
      apply htoL_inj
      rw [map_zero]
      have hcomm : toL.comp (MvPolynomial.aeval (R := K) y).toRingHom =
          (MvPolynomial.aeval (R := K) (fun i ↦ toL (y i))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simpa using htoL_K c
        · intro i
          simp
      change toL ((MvPolynomial.aeval (R := K) y).toRingHom P) = 0
      rw [← RingHom.comp_apply, hcomm]
      exact hP
    have hres := congrArg (IsLocalRing.residue AQ) hAQ0
    rw [map_zero] at hres
    have hres_K : ∀ c : K, IsLocalRing.residue AQ (algebraMap K AQ c) = algebraMap K κQ c := by
      intro c
      rw [IsScalarTower.algebraMap_apply K A AQ, IsScalarTower.algebraMap_apply K A κQ]
      rfl
    have hres_comm : (IsLocalRing.residue AQ).comp (MvPolynomial.aeval (R := K) y).toRingHom =
        (MvPolynomial.aeval (R := K) x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa using hres_K c
      · intro i
        simpa using hy i
    have hres' : MvPolynomial.aeval (R := K) x P = 0 := by
      change (MvPolynomial.aeval (R := K) x).toRingHom P = 0
      rw [← hres_comm, RingHom.comp_apply]
      exact hres
    exact hres'
  have hle : #ι ≤ Algebra.trdeg K L := hy_ind.cardinalMk_le_trdeg
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hQne : ∃ q ∈ Q, q ≠ 0 := by
    by_contra! h
    apply hQ
    ext q
    simp only [Ideal.mem_bot]
    exact ⟨fun hq ↦ h q hq, fun hq ↦ hq ▸ Q.zero_mem⟩
  obtain ⟨q, hqQ, hq0⟩ := hQne
  let qAQ : AQ := algebraMap A AQ q
  let z : Option ι → L := fun o ↦ Option.elim o (toL qAQ) (fun i ↦ toL (y i))
  have hnot_ind : ¬ AlgebraicIndependent K z := by
    intro hz
    have hcard_le : #(Option ι) ≤ Algebra.trdeg K L := hz.cardinalMk_le_trdeg
    have hcard_opt : #(Option ι) = #ι + 1 := by simp [Cardinal.mk_option]
    rw [hcard_opt, heq] at hcard_le
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hn] at hcard_le
    norm_cast at hcard_le
    omega
  rw [algebraicIndependent_iff] at hnot_ind
  push Not at hnot_ind
  obtain ⟨P, hP0, hPne⟩ := hnot_ind
  let F : Polynomial (MvPolynomial ι K) := MvPolynomial.optionEquivLeft K ι P
  have hFne : F ≠ 0 := fun h ↦
    hPne ((MvPolynomial.optionEquivLeft K ι).injective (by simpa [F] using h))
  let k : ℕ := F.natTrailingDegree
  let G : Polynomial (MvPolynomial ι K) :=
    ∑ i ∈ F.support, Polynomial.monomial (i - k) (F.coeff i)
  have hk_le : ∀ i ∈ F.support, k ≤ i := fun i hi ↦ by
    by_contra! hlt
    exact (Polynomial.mem_support_iff.mp hi)
      (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt)
  have hFG : F = Polynomial.X ^ k * G := by
    dsimp [G]
    rw [Finset.mul_sum]
    calc F = ∑ i ∈ F.support, Polynomial.monomial i (F.coeff i) := F.as_sum_support
      _ = ∑ i ∈ F.support, Polynomial.X ^ k * Polynomial.monomial (i - k) (F.coeff i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Polynomial.X_pow_mul_monomial, Nat.sub_add_cancel (hk_le i hi)]
  have hG_coeff0 : G.coeff 0 ≠ 0 := by
    have hcoeff_eq : G.coeff 0 = F.coeff k := by
      let l0 : Polynomial (MvPolynomial ι K) →+ MvPolynomial ι K :=
        (Polynomial.lcoeff (MvPolynomial ι K) 0).toAddMonoidHom
      change l0 G = F.coeff k
      dsimp [G]
      rw [map_sum l0 (fun i ↦ Polynomial.monomial (i - k) (F.coeff i)) F.support]
      have hk_mem : k ∈ F.support := Polynomial.natTrailingDegree_mem_support_of_ne_zero hFne
      rw [Finset.sum_eq_single k (fun i hi hik ↦ ?_) (fun hk_not ↦ absurd hk_mem hk_not)]
      · change (Polynomial.monomial (k - k) (F.coeff k)).coeff 0 = F.coeff k
        simp
      · change (Polynomial.monomial (i - k) (F.coeff i)).coeff 0 = 0
        rw [Polynomial.coeff_monomial]
        have hki : k ≤ i := hk_le i hi
        have hsub : i - k ≠ 0 := by omega
        simp [hsub]
    rw [hcoeff_eq]
    exact Polynomial.trailingCoeff_ne_zero.mpr hFne
  let F_AQ : Polynomial AQ := F.map (MvPolynomial.aeval (R := K) y).toRingHom
  let G_AQ : Polynomial AQ := G.map (MvPolynomial.aeval (R := K) y).toRingHom
  have hqAQ_root : F_AQ.eval qAQ = 0 := by
    apply htoL_inj
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcompat : toL.comp (MvPolynomial.aeval (R := K) y).toRingHom =
        (MvPolynomial.aeval (R := K) (fun i ↦ toL (y i))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa using htoL_K c
      · intro i
        simp
    rw [hcompat]
    have hmap : ∀ R : MvPolynomial (Option ι) K,
        (MvPolynomial.optionEquivLeft K ι R).eval₂
            (MvPolynomial.aeval (R := K) (fun i ↦ toL (y i))).toRingHom (toL qAQ) =
          MvPolynomial.aeval z R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp [MvPolynomial.optionEquivLeft_C]
      | add p q hp hq =>
        simp only [map_add, Polynomial.eval₂_add, AlgHom.toRingHom_eq_coe] at hp hq ⊢
        rw [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, Polynomial.eval₂_mul, AlgHom.toRingHom_eq_coe] at ih ⊢
        cases i with
        | none =>
          simp only [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X,
            MvPolynomial.aeval_X]
          rw [ih]
          rfl
        | some i =>
          simp only [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C,
            AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
          rw [ih]
          rfl
    rw [show F = MvPolynomial.optionEquivLeft K ι P from rfl, hmap P, hP0]
  have hfac_AQ : F_AQ = Polynomial.X ^ k * G_AQ := by
    dsimp [F_AQ, G_AQ]
    rw [hFG, Polynomial.map_mul, Polynomial.map_pow]
    simp
  have hqAQ_ne0 : qAQ ≠ 0 := fun h0 ↦ by
    dsimp only [qAQ] at h0
    exact hq0 (IsFractionRing.injective A L (by rw [← htoL_app q, h0, map_zero, map_zero]))
  have hG_root : G_AQ.eval qAQ = 0 := by
    rw [hfac_AQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hqAQ_root
    exact (mul_eq_zero.mp hqAQ_root).resolve_left (pow_ne_zero k hqAQ_ne0)
  have hqAQ_mem : qAQ ∈ IsLocalRing.maximalIdeal AQ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff AQ Q q).mpr hqQ
  have hres_q : IsLocalRing.residue AQ qAQ = 0 :=
    (IsLocalRing.residue_eq_zero_iff qAQ).mpr hqAQ_mem
  have hres_G := congrArg (IsLocalRing.residue AQ) hG_root
  rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at hres_G
  have hcoeff0 : MvPolynomial.aeval x (G.coeff 0) = 0 := by
    have hcoeff_sum :
        (∑ i ∈ Finset.range (G_AQ.natDegree + 1),
          IsLocalRing.residue AQ (G_AQ.coeff i * qAQ ^ i)) =
          IsLocalRing.residue AQ (G_AQ.coeff 0 * qAQ ^ 0) := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro i hi hi0
        rw [map_mul, map_pow, hres_q, zero_pow hi0, mul_zero]
      · intro h0
        simp at h0
    rw [hcoeff_sum, pow_zero, mul_one] at hres_G
    have hcoeff0_AQ : G_AQ.coeff 0 = MvPolynomial.aeval y (G.coeff 0) := by
      simp [G_AQ]
    rw [hcoeff0_AQ] at hres_G
    have hres_K : ∀ c : K, IsLocalRing.residue AQ (algebraMap K AQ c) = algebraMap K κQ c := by
      intro c
      rw [IsScalarTower.algebraMap_apply K A AQ, IsScalarTower.algebraMap_apply K A κQ]
      rfl
    have hres_comm : (IsLocalRing.residue AQ).comp (MvPolynomial.aeval (R := K) y).toRingHom =
        (MvPolynomial.aeval (R := K) x).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa using hres_K c
      · intro i
        simpa using hy i
    change (MvPolynomial.aeval (R := K) x).toRingHom (G.coeff 0) = 0
    rw [← hres_comm, RingHom.comp_apply]
    exact hres_G
  exact hG_coeff0 (hx_ind (hcoeff0.trans (map_zero _).symm))

private theorem valuationRing_exists_dvd_min {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] {s : Finset R} (hs : s.Nonempty) :
    ∃ c ∈ s, ∀ a ∈ s, c ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x t hxt ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨c, hc_mem, hc_dvd⟩ := ih ht
      obtain ⟨d, hd | hd⟩ := ValuationRing.cond x c
      · refine ⟨x, Finset.mem_insert_self x t, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact dvd_rfl
        · exact dvd_trans ⟨d, hd.symm⟩ (hc_dvd a hat)
      · refine ⟨c, Finset.mem_insert_of_mem hc_mem, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact ⟨d, hd.symm⟩
        · exact hc_dvd a hat
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨x, Finset.mem_insert_self x ∅, fun a ha ↦ ?_⟩
      rcases Finset.mem_singleton.mp ha with rfl
      exact dvd_rfl

private theorem mvPolynomial_factor_content_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] {m : ℕ} {f : MvPolynomial (Fin m) R} (hf : f ≠ 0) :
    ∃ (c : R) (g : MvPolynomial (Fin m) R),
      c ≠ 0 ∧ f = MvPolynomial.C c * g ∧ ∃ α, g.coeff α = 1 := by
  classical
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have himg : (f.support.image f.coeff).Nonempty := hsupp.image f.coeff
  obtain ⟨c, hc_mem, hc_dvd⟩ := valuationRing_exists_dvd_min himg
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := Finset.mem_image.mp hc_mem
  have hc0 : c ≠ 0 := by
    rw [← hα₀_eq]
    exact MvPolynomial.mem_support_iff.mp hα₀_mem
  choose q hq using fun α ↦ by
    by_cases hα : α ∈ f.support
    · exact hc_dvd (f.coeff α) (Finset.mem_image_of_mem f.coeff hα)
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      exact MvPolynomial.notMem_support_iff.mp hα
  let g : MvPolynomial (Fin m) R := ∑ α ∈ f.support, MvPolynomial.monomial α (q α)
  have hfg : f = MvPolynomial.C c * g := by
    apply MvPolynomial.ext
    intro α
    rw [MvPolynomial.coeff_C_mul]
    by_cases hα : α ∈ f.support
    · have hcoeff : g.coeff α = q α := by
        dsimp [g]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          simp [hβα]
        · intro h
          exact absurd hα h
      rw [hcoeff, (hq α).symm]
    · have hcoeff : g.coeff α = 0 := by
        dsimp [g]
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero]
        intro β hβ
        have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
        simp [hβα]
      rw [hcoeff, mul_zero]
      exact MvPolynomial.notMem_support_iff.mp hα
  have hgα₀ : g.coeff α₀ = 1 := by
    have hmul : c * g.coeff α₀ = c * 1 := by
      rw [mul_one, ← MvPolynomial.coeff_C_mul, ← hfg, hα₀_eq]
    exact mul_left_cancel₀ hc0 hmul
  exact ⟨c, g, hc0, hfg, α₀, hgα₀⟩

theorem mvPolynomial_primitive_of_ne_zero_over_field (K : Type u)
    [NormedField K] [IsUltrametricDist K]
    {m : ℕ} {F : MvPolynomial (Fin m) K} (hF : F ≠ 0) :
    ∃ (c : K) (g : MvPolynomial (Fin m) (NormedField.valuationSubring K)),
      c ≠ 0 ∧ F = MvPolynomial.C c *
        MvPolynomial.map (NormedField.valuationSubring K).subtype g ∧
      ∃ α, g.coeff α = 1 := by
  classical
  let R := NormedField.valuationSubring K
  have hsupp : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  have hd_clear : ∃ d : R, d ≠ 0 ∧ ∀ α ∈ F.support, (d : K) * F.coeff α ∈ R := by
    have : ∀ s : Finset (Fin m →₀ ℕ),
        ∃ d : R, d ≠ 0 ∧ ∀ α ∈ s, (d : K) * F.coeff α ∈ R := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert α s _ ih =>
        obtain ⟨d₁, hd₁0, hd₁⟩ := ih
        obtain ⟨d₂, hd₂0, hd₂⟩ :
            ∃ d₂ : R, d₂ ≠ 0 ∧ (d₂ : K) * F.coeff α ∈ R := by
          by_cases hmem : F.coeff α ∈ R
          · exact ⟨1, one_ne_zero, by simpa using hmem⟩
          · have hne0 : F.coeff α ≠ 0 := fun h0 ↦ hmem (h0 ▸ R.zero_mem)
            have hinv : (F.coeff α)⁻¹ ∈ R :=
              (ValuationSubring.mem_or_inv_mem R (F.coeff α)).resolve_left hmem
            refine ⟨⟨(F.coeff α)⁻¹, hinv⟩, ?_, ?_⟩
            · exact Subtype.coe_ne_coe.mp (inv_ne_zero hne0)
            · change (F.coeff α)⁻¹ * F.coeff α ∈ R
              rw [inv_mul_cancel₀ hne0]
              exact R.one_mem
        refine ⟨d₁ * d₂, mul_ne_zero hd₁0 hd₂0, fun β hβ ↦ ?_⟩
        rcases Finset.mem_insert.mp hβ with rfl | hβs
        · rw [Subring.coe_mul, mul_assoc]
          exact R.toSubring.mul_mem d₁.2 hd₂
        · rw [Subring.coe_mul, mul_assoc, mul_comm (d₂ : K), ← mul_assoc]
          exact R.toSubring.mul_mem (hd₁ β hβs) d₂.2
    exact this F.support
  obtain ⟨d, hd0, hd_mem⟩ := hd_clear
  let coeffR : (Fin m →₀ ℕ) → R := fun α ↦
    if hα : α ∈ F.support then ⟨(d : K) * F.coeff α, hd_mem α hα⟩ else 0
  let F₁ : MvPolynomial (Fin m) R :=
    ∑ α ∈ F.support, MvPolynomial.monomial α (coeffR α)
  have hF₁_map : MvPolynomial.map R.subtype F₁ = MvPolynomial.C (d : K) * F := by
    apply MvPolynomial.ext
    intro α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hα : α ∈ F.support
    · dsimp [F₁]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
      · simp [coeffR, MvPolynomial.mem_support_iff.mp hα]
      · intro β _ hβα
        simp [hβα]
      · intro h
        exact absurd hα h
    · dsimp [F₁]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hα]
      · intro β hβ
        have hβα : β ≠ α := fun h ↦ hα (h ▸ hβ)
        simp [hβα]
  have hF₁_ne0 : F₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hF₁_map
    have hdc : MvPolynomial.C (σ := Fin m) (d : K) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (Subtype.coe_ne_coe.mpr hd0)
    exact hF ((mul_eq_zero.mp hF₁_map.symm).resolve_left hdc)
  obtain ⟨c, g, hc0, hF₁_eq, α₀, hgα₀⟩ :=
    mvPolynomial_factor_content_of_ne_zero hF₁_ne0
  have hd_coe : (d : K) ≠ 0 := Subtype.coe_ne_coe.mpr hd0
  have hc_coe : (c : K) ≠ 0 := Subtype.coe_ne_coe.mpr hc0
  refine ⟨(d : K)⁻¹ * (c : K), g,
    mul_ne_zero (inv_ne_zero hd_coe) hc_coe, ?_, α₀, hgα₀⟩
  have hmap := congrArg (MvPolynomial.map R.subtype) hF₁_eq
  rw [hF₁_map, map_mul, MvPolynomial.map_C] at hmap
  calc F = MvPolynomial.C (d : K)⁻¹ * (MvPolynomial.C (d : K) * F) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_coe, map_one, one_mul]
    _ = MvPolynomial.C (d : K)⁻¹ * (MvPolynomial.C (c : K) * MvPolynomial.map R.subtype g) := by
        rw [hmap]
        rfl
    _ = MvPolynomial.C ((d : K)⁻¹ * (c : K)) * MvPolynomial.map R.subtype g := by
        rw [← mul_assoc, ← map_mul]

theorem mvPolynomial_lift_injective_of_residue_injective {R A : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (hRA_inj : Function.Injective (algebraMap R A)) {m : ℕ}
    [Algebra (IsLocalRing.ResidueField R)
      (A ⧸ Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R))]
    [IsScalarTower R (IsLocalRing.ResidueField R)
      (A ⧸ Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R))]
    {g : MvPolynomial (Fin m) (IsLocalRing.ResidueField R) →ₐ[IsLocalRing.ResidueField R]
      A ⧸ Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)}
    (hg_inj : Function.Injective g)
    (x : Fin m → A)
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)) (x i) =
      g (MvPolynomial.X i)) :
    Function.Injective (MvPolynomial.aeval (R := R) x) := by
  let κ := IsLocalRing.ResidueField R
  let I : Ideal A := Ideal.map (algebraMap R A) (IsLocalRing.maximalIdeal R)
  have hcomm :
      (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := R) x).toRingHom =
        g.toRingHom.comp (MvPolynomial.map (IsLocalRing.residue R)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change Ideal.Quotient.mkₐ R I (algebraMap R A r) =
        algebraMap κ (A ⧸ I) (algebraMap R κ r)
      rw [← IsScalarTower.algebraMap_apply R κ (A ⧸ I)]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact hx i
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  obtain ⟨c, q, hc0, hp_eq, α₀, hqα₀⟩ := mvPolynomial_factor_content_of_ne_zero hp0
  have hmul0 : algebraMap R A c * MvPolynomial.aeval (R := R) x q = 0 := by
    calc algebraMap R A c * MvPolynomial.aeval (R := R) x q
        = MvPolynomial.aeval (R := R) x (MvPolynomial.C c * q) := by
            rw [map_mul, MvPolynomial.aeval_C]
      _ = MvPolynomial.aeval (R := R) x p := by rw [← hp_eq]
      _ = 0 := hp
  have hcA0 : algebraMap R A c ≠ 0 := fun h ↦
    hc0 (hRA_inj (h.trans (map_zero (algebraMap R A)).symm))
  have hq0 : MvPolynomial.aeval (R := R) x q = 0 := (mul_eq_zero.mp hmul0).resolve_left hcA0
  have hres0 := congrArg (Ideal.Quotient.mk I) hq0
  rw [map_zero] at hres0
  have hgres : g (MvPolynomial.map (IsLocalRing.residue R) q) = 0 := by
    have h1 := RingHom.congr_fun hcomm q
    change Ideal.Quotient.mk I (MvPolynomial.aeval (R := R) x q) =
      g (MvPolynomial.map (IsLocalRing.residue R) q) at h1
    rw [hq0, map_zero] at h1
    exact h1.symm
  have hqbar0 : MvPolynomial.map (IsLocalRing.residue R) q = 0 :=
    hg_inj (hgres.trans (map_zero g).symm)
  have hcoeff := congrArg (fun f : MvPolynomial (Fin m) κ ↦ f.coeff α₀) hqbar0
  change IsLocalRing.residue R (q.coeff α₀) = 0 at hcoeff
  rw [hqα₀, map_one] at hcoeff
  exact one_ne_zero hcoeff

theorem mvPolynomial_primitive_gauss_factor (K : Type u)
    [NormedField K] [IsUltrametricDist K] {m : ℕ}
    {QS : Ideal (MvPolynomial (Fin m) (NormedField.valuationSubring K))} [QS.IsPrime]
    (hQS_R : QS.comap (algebraMap (NormedField.valuationSubring K)
      (MvPolynomial (Fin m) (NormedField.valuationSubring K))) =
      IsLocalRing.maximalIdeal (NormedField.valuationSubring K))
    {f₀ : MvPolynomial (Fin m) (NormedField.valuationSubring K)}
    (hfQ : f₀ ∈ QS)
    (hf_nmem : f₀ ∉ Ideal.map (algebraMap (NormedField.valuationSubring K)
      (MvPolynomial (Fin m) (NormedField.valuationSubring K)))
      (IsLocalRing.maximalIdeal (NormedField.valuationSubring K))) :
    ∃ g : MvPolynomial (Fin m) (NormedField.valuationSubring K),
      g ∈ QS ∧ Irreducible (MvPolynomial.map (NormedField.valuationSubring K).subtype g) ∧
      ∃ α, g.coeff α = 1 := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let S := MvPolynomial (Fin m) R
  let mS : Ideal S := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)
  have hf0_ne0 : f₀ ≠ 0 := fun h ↦ hf_nmem (h ▸ mS.zero_mem)
  let F₀ : MvPolynomial (Fin m) K := MvPolynomial.map R.subtype f₀
  have hmap_inj : Function.Injective (MvPolynomial.map R.subtype (σ := Fin m)) :=
    MvPolynomial.map_injective R.subtype Subtype.coe_injective
  have hF₀_ne0 : F₀ ≠ 0 := fun h ↦ hf0_ne0 (hmap_inj (h.trans (map_zero _).symm))
  have hF₀_nunit : ¬ IsUnit F₀ := by
    intro hunit
    obtain ⟨u, _, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
    let r0 : R := f₀.coeff 0
    have hcoeff : F₀.coeff 0 = (r0 : K) := by
      dsimp [F₀, r0]
      rw [MvPolynomial.coeff_map]
      rfl
    have hf₀_eq : f₀ = MvPolynomial.C r0 := by
      apply hmap_inj
      rw [MvPolynomial.map_C]
      change F₀ = MvPolynomial.C (r0 : K)
      rw [← hcoeff, hu, MvPolynomial.coeff_C]; simp
    have hr0_mem : r0 ∈ IsLocalRing.maximalIdeal R := by
      rw [← hQS_R, Ideal.mem_comap]
      change MvPolynomial.C r0 ∈ QS
      rwa [← hf₀_eq]
    exact hf_nmem (by
      rw [hf₀_eq]
      exact Ideal.mem_map_of_mem (algebraMap R S) hr0_mem)
  let facs := (UniqueFactorizationMonoid.factors F₀).toList
  have hfacs_ne : facs ≠ [] := by
    intro h
    dsimp only [facs] at h
    have h0 : UniqueFactorizationMonoid.factors F₀ = 0 := by
      rw [← Multiset.coe_toList (UniqueFactorizationMonoid.factors F₀), h]
      rfl
    have hassoc : Associated (1 : MvPolynomial (Fin m) K) F₀ := by
      have h1 := UniqueFactorizationMonoid.factors_prod hF₀_ne0
      rwa [h0, Multiset.prod_zero] at h1
    exact hF₀_nunit (hassoc.isUnit_iff.mp isUnit_one)
  have hfacs_irr : ∀ q ∈ facs, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toList.mp hq)
  have hfacs_prod : Associated facs.prod F₀ := by
    have h1 := UniqueFactorizationMonoid.factors_prod hF₀_ne0
    dsimp only [facs]
    rwa [← Multiset.prod_coe, Multiset.coe_toList]
  obtain ⟨u₀, hu₀⟩ := hfacs_prod
  have hdecomp : ∀ (L : List (MvPolynomial (Fin m) K)),
      (∀ q ∈ L, Irreducible q) →
      ∃ (c : K) (G : List S), c ≠ 0 ∧ L.prod = MvPolynomial.C c *
        MvPolynomial.map R.subtype G.prod ∧
        (∀ g ∈ G, Irreducible (MvPolynomial.map R.subtype g) ∧ ∃ α, g.coeff α = 1) := by
    intro L hL
    induction L with
    | nil => exact ⟨1, [], one_ne_zero, by simp, fun _ h ↦ by simp at h⟩
    | cons q L ih =>
      have hq_irr : Irreducible q := hL q (List.mem_cons_self)
      obtain ⟨cq, gq, hcq0, hq_eq, αq, hgq⟩ :=
        mvPolynomial_primitive_of_ne_zero_over_field K hq_irr.ne_zero
      obtain ⟨cL, G_L, hcL0, hL_eq, hGL⟩ := ih (fun r hr ↦ hL r (List.mem_cons_of_mem q hr))
      refine ⟨cq * cL, gq :: G_L, mul_ne_zero hcq0 hcL0, ?_, fun g hg ↦ ?_⟩
      · rw [List.prod_cons, hq_eq, hL_eq, List.prod_cons, map_mul, map_mul]
        ring
      · rcases List.mem_cons.mp hg with heq | hgL
        · rw [heq]
          refine ⟨?_, αq, hgq⟩
          let uq : (MvPolynomial (Fin m) K)ˣ :=
            { val := MvPolynomial.C cq⁻¹
              inv := MvPolynomial.C cq
              val_inv := by rw [← map_mul, inv_mul_cancel₀ hcq0, map_one]
              inv_val := by rw [← map_mul, mul_inv_cancel₀ hcq0, map_one] }
          have hass : Associated q (MvPolynomial.map R.subtype gq) := by
            refine ⟨uq, ?_⟩
            rw [hq_eq, mul_comm, ← mul_assoc]
            change (MvPolynomial.C cq⁻¹ * MvPolynomial.C cq) * MvPolynomial.map R.subtype gq = _
            rw [← map_mul, inv_mul_cancel₀ hcq0, map_one, one_mul]
          exact hass.irreducible hq_irr
        · exact hGL g hgL
  obtain ⟨c₁, G, hc₁0, hfac_eq, hG⟩ := hdecomp facs hfacs_irr
  obtain ⟨uK, _, huK⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u₀.isUnit
  have huK_ne0 : uK ≠ 0 := by
    intro h0
    have h0' : (u₀ : MvPolynomial (Fin m) K) = 0 := by rw [huK, h0, map_zero]
    exact u₀.ne_zero h0'
  let c₀ : K := c₁ * uK
  have hc₀_ne0 : c₀ ≠ 0 := mul_ne_zero hc₁0 huK_ne0
  have hF₀_eq : F₀ = MvPolynomial.C c₀ * MvPolynomial.map R.subtype G.prod := by
    calc F₀ = facs.prod * (u₀ : MvPolynomial (Fin m) K) := hu₀.symm
      _ = (MvPolynomial.C c₁ * MvPolynomial.map R.subtype G.prod) * MvPolynomial.C uK := by
          rw [hfac_eq, huK]
      _ = MvPolynomial.C c₀ * MvPolynomial.map R.subtype G.prod := by
          dsimp [c₀]; rw [map_mul]; ring
  have hGprod_nmem : G.prod ∉ mS := by
    have hmem_iff : ∀ p : S, p ∈ mS ↔ MvPolynomial.map (IsLocalRing.residue R) p = 0 := by
      intro p
      constructor
      · intro hp
        have hle : mS ≤ RingHom.ker (MvPolynomial.map (IsLocalRing.residue R)) := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr
          change MvPolynomial.map (IsLocalRing.residue R) (MvPolynomial.C r) = 0
          rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff r).mpr hr, map_zero]
        exact hle hp
      · intro hp
        have hsum :
            p = ∑ α ∈ p.support, MvPolynomial.C (p.coeff α) * MvPolynomial.monomial α 1 := by
          conv_lhs => rw [p.as_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hsum]
        refine mS.sum_mem fun α _ ↦ mS.mul_mem_right _ (Ideal.mem_map_of_mem _ ?_)
        have h1 := congrArg (fun f : MvPolynomial (Fin m) κ ↦ f.coeff α) hp
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h1
        exact (IsLocalRing.residue_eq_zero_iff (p.coeff α)).mp h1
    have hnot_zero : ∀ L : List S,
        (∀ g ∈ L, ∃ α, g.coeff α = 1) →
        MvPolynomial.map (IsLocalRing.residue R) L.prod ≠ 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons g L ih =>
        rw [List.prod_cons, map_mul]
        refine mul_ne_zero ?_ (ih fun r hr ↦ hL r (List.mem_cons_of_mem g hr))
        obtain ⟨α, hα⟩ := hL g List.mem_cons_self
        intro h0
        have h1 := congrArg (fun f : MvPolynomial (Fin m) κ ↦ f.coeff α) h0
        change IsLocalRing.residue R (g.coeff α) = 0 at h1
        rw [hα, map_one] at h1
        exact one_ne_zero h1
    rw [hmem_iff]
    exact hnot_zero G fun g hg ↦ (hG g hg).2
  have hc₀_memR : c₀ ∈ R := by
    by_contra hc₀_nmem
    have hinvR : c₀⁻¹ ∈ R := (ValuationSubring.mem_or_inv_mem R c₀).resolve_left hc₀_nmem
    let invR : R := ⟨c₀⁻¹, hinvR⟩
    have hinv_mem : invR ∈ IsLocalRing.maximalIdeal R := by
      refine (IsLocalRing.mem_maximalIdeal invR).mpr fun hunit ↦ ?_
      obtain ⟨v, hv⟩ := hunit
      have hmul1 : (v : R) * (v⁻¹ : Rˣ) = 1 := Units.mul_inv v
      have hmulK : ((v : R) : K) * (((v⁻¹ : Rˣ) : R) : K) = 1 :=
        congrArg (fun x : R ↦ (x : K)) hmul1
      have h1 : ((v : R) : K) = c₀⁻¹ := congrArg Subtype.val hv
      rw [h1] at hmulK
      have hc₀_eq : c₀ = (((v⁻¹ : Rˣ) : R) : K) := by
        calc c₀ = c₀ * (c₀⁻¹ * (((v⁻¹ : Rˣ) : R) : K)) := by rw [hmulK, mul_one]
          _ = (c₀ * c₀⁻¹) * (((v⁻¹ : Rˣ) : R) : K) := by ring
          _ = (((v⁻¹ : Rˣ) : R) : K) := by rw [mul_inv_cancel₀ hc₀_ne0, one_mul]
      exact hc₀_nmem (hc₀_eq ▸ ((v⁻¹ : Rˣ) : R).2)
    have hG_eq : G.prod = MvPolynomial.C invR * f₀ := by
      apply hmap_inj
      rw [map_mul, MvPolynomial.map_C]
      change MvPolynomial.map R.subtype G.prod = MvPolynomial.C c₀⁻¹ * F₀
      rw [hF₀_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀_ne0, map_one, one_mul]
    have hG_in : G.prod ∈ mS := by
      rw [hG_eq]
      exact mS.mul_mem_right _ (Ideal.mem_map_of_mem (algebraMap R S) hinv_mem)
    exact hGprod_nmem hG_in
  let r₀ : R := ⟨c₀, hc₀_memR⟩
  have hf₀_S : f₀ = MvPolynomial.C r₀ * G.prod := by
    apply hmap_inj
    rw [map_mul, MvPolynomial.map_C]
    exact hF₀_eq
  have hr₀_nmem : r₀ ∉ IsLocalRing.maximalIdeal R := by
    intro hr₀
    exact hf_nmem (by rw [hf₀_S]; exact mS.mul_mem_right _ (Ideal.mem_map_of_mem _ hr₀))
  have hGprod_Q : G.prod ∈ QS := by
    have hmulQ : MvPolynomial.C r₀ * G.prod ∈ QS := by rwa [← hf₀_S]
    refine (inferInstance : QS.IsPrime).mem_or_mem hmulQ |>.resolve_left ?_
    intro hCr₀
    exact hr₀_nmem (hQS_R ▸ (Ideal.mem_comap.mpr hCr₀))
  have hex_g : ∃ g ∈ G, g ∈ QS := by
    clear hfac_eq hF₀_eq hGprod_nmem hf₀_S hr₀_nmem hu₀
    induction G with
    | nil =>
      rw [List.prod_nil] at hGprod_Q
      exact absurd (Ideal.eq_top_of_isUnit_mem QS hGprod_Q isUnit_one)
        (inferInstance : QS.IsPrime).ne_top
    | cons g L ih =>
      rw [List.prod_cons] at hGprod_Q
      rcases (inferInstance : QS.IsPrime).mem_or_mem hGprod_Q with hgQ | hLQ
      · exact ⟨g, List.mem_cons_self, hgQ⟩
      · obtain ⟨g', hg'L, hg'Q⟩ := ih (fun a ha ↦ hG a (List.mem_cons_of_mem g ha)) hLQ
        exact ⟨g', List.mem_cons_of_mem g hg'L, hg'Q⟩
  obtain ⟨g, hgG, hgQ⟩ := hex_g
  exact ⟨g, hgQ, (hG g hgG).1, (hG g hgG).2⟩

lemma exists_prime_comap_eq_of_localizationAway_bijective
    {S' A : Type*} [CommRing S'] [CommRing A] (ι : S' →+* A)
    (r : S') (Q : Ideal A) [Q.IsPrime] (hrQ : ι r ∉ Q)
    (hbij : Function.Bijective (Localization.awayMap ι r))
    (P' : Ideal S') (hP'_prime : P'.IsPrime) (hP'Q' : P' ≤ Q.comap ι) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ Q ∧ P.comap ι = P' := by
  let _ : P'.IsPrime := hP'_prime
  let e : Localization.Away r ≃+* Localization.Away (ι r) :=
    RingEquiv.ofBijective (Localization.awayMap ι r) hbij
  have hr_nmem_P' : r ∉ P' := fun hrP ↦ hrQ (hP'Q' hrP)
  have hdisj : Disjoint (Submonoid.powers r : Set S') P' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hr_nmem_P' (hP'_prime.mem_of_pow_mem n hn)
  let P_loc : Ideal (Localization.Away r) := P'.map (algebraMap S' (Localization.Away r))
  have _ : P_loc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers r) _ P' hP'_prime hdisj
  let P_away : Ideal (Localization.Away (ι r)) := P_loc.map e.toRingHom
  have _ : P_away.IsPrime := Ideal.map_isPrime_of_equiv e
  let P : Ideal A := P_away.comap (algebraMap A (Localization.Away (ι r)))
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap (algebraMap A (Localization.Away (ι r)))
  have he_surj : Function.Surjective e.toRingHom := hbij.2
  have he_inj : Function.Injective e := hbij.1
  have he_app : ∀ s' : S', e (algebraMap S' (Localization.Away r) s') =
      algebraMap A (Localization.Away (ι r)) (ι s') := fun s' ↦ by
    change Localization.awayMap ι r (algebraMap S' _ s') = _
    exact IsLocalization.map_eq (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp⟩) s'
  refine ⟨P, hP_prime, fun a ha ↦ ?_, le_antisymm (fun s' hs' ↦ ?_) (fun p' hp' ↦ ?_)⟩
  · rw [Ideal.mem_comap] at ha
    obtain ⟨z, hz, hze⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom he_surj).mp ha
    obtain ⟨x, hzp'⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) (Localization.Away r)).mp hz
    let p' : S' := x.1.1
    have hp' : p' ∈ P' := x.1.2
    let q : Submonoid.powers r := x.2
    obtain ⟨n, hqn⟩ := q.2
    have hmul_z : z * algebraMap S' (Localization.Away r) (r ^ n) =
        algebraMap S' (Localization.Away r) p' := by
      simpa [p', q, hqn] using hzp'
    have hmul_e : algebraMap A (Localization.Away (ι r)) a *
        algebraMap A (Localization.Away (ι r)) (ι (r ^ n)) =
        algebraMap A (Localization.Away (ι r)) (ι p') := by
      have h1 := congrArg e hmul_z
      rw [map_mul] at h1
      change e.toRingHom z * e ((algebraMap S' (Localization.Away r)) (r ^ n)) =
          e ((algebraMap S' (Localization.Away r)) p') at h1
      rw [hze, he_app (r ^ n), he_app p'] at h1
      exact h1
    rw [← map_mul] at hmul_e
    obtain ⟨w, hk⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (ι r)) (Localization.Away (ι r))).mp hmul_e
    obtain ⟨k, hk_eq⟩ := w.2
    have hmemQ : ι r ^ k * (a * ι (r ^ n)) ∈ Q := by
      have hk' : ι r ^ k * (a * ι (r ^ n)) = ι r ^ k * ι p' := by
        simpa [hk_eq] using hk
      rw [hk']
      exact Q.mul_mem_left _ (hP'Q' hp')
    rcases (inferInstance : Q.IsPrime).mem_or_mem hmemQ with hrk | harn
    · exact absurd ((inferInstance : Q.IsPrime).mem_of_pow_mem k hrk) hrQ
    · rcases (inferInstance : Q.IsPrime).mem_or_mem harn with haQ | hrn
      · exact haQ
      · rw [map_pow] at hrn
        exact absurd ((inferInstance : Q.IsPrime).mem_of_pow_mem n hrn) hrQ
  · rw [Ideal.mem_comap] at hs'
    change algebraMap A (Localization.Away (ι r)) (ι s') ∈ Ideal.map e.toRingHom P_loc at hs'
    obtain ⟨z, hz, hze⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom he_surj).mp hs'
    have hz_eq : z = algebraMap S' (Localization.Away r) s' :=
      he_inj (hze.trans (he_app s').symm)
    rw [hz_eq] at hz
    have hs'_under : s' ∈ P_loc.under S' := Ideal.mem_comap.mpr hz
    exact (IsLocalization.under_map_of_isPrime_disjoint (.powers r) (Localization.Away r)
      hP'_prime hdisj).le hs'_under
  · rw [Ideal.mem_comap]
    change algebraMap A (Localization.Away (ι r)) (ι p') ∈ Ideal.map e.toRingHom P_loc
    exact (Ideal.mem_map_iff_of_surjective e.toRingHom he_surj).mpr
      ⟨algebraMap S' (Localization.Away r) p', Ideal.mem_map_of_mem _ hp', he_app p'⟩

lemma comap_eq_bot_of_liesOver {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (S' : Subalgebra S A) (P : Ideal A) (P_S : Ideal S) (P' : Ideal S')
    (h_over : P'.LiesOver P_S) (hP_S' : P.comap S'.val.toRingHom = P')
    (hPS_R : P_S.comap (algebraMap R S) = ⊥) :
    P.comap (algebraMap R A) = ⊥ := by
  rw [eq_bot_iff]
  intro r₀ hr₀
  rw [Ideal.mem_comap] at hr₀
  have h1 : algebraMap R A r₀ = algebraMap S A (algebraMap R S r₀) :=
    IsScalarTower.algebraMap_apply R S A r₀
  rw [h1] at hr₀
  have hmemS' : algebraMap S S' (algebraMap R S r₀) ∈ P' := by
    rw [← hP_S', Ideal.mem_comap]
    exact hr₀
  have hmemPS : algebraMap R S r₀ ∈ P_S := by
    rw [h_over.over]
    exact hmemS'
  exact hPS_R.le (Ideal.mem_comap.mpr hmemPS)

end CommAlgSlice

end AlgebraicGeometry
