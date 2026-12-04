/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteDimTwo
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Complete-Ring `dim Dir = 1` Blowup Charts

This module lifts equimultiple 3D curve and point blowups `φ : A →+* A'` to exact
characteristic-polyhedron steps on arbitrary regular parameter systems `(u, v, z)` of
`AdicCompletion (maximalIdeal A) A` satisfying `initialForm F = C c * X 2 ^ m` (`c ≠ 0`):

1. `complete_curveBlowup_chart_dim1`: lifts a regular curve blowup along `p` (`p·Â = ⟨u, z⟩`)
   to an exact `curveU` step (`φHat u = u'`, `φHat v = v'`, `φHat z = u' * z'`).
2. `complete_pointBlowup_chart_dim1`: lifts a point blowup to either a `u`-chart step
   (`pointU` when `w' ∈ 𝔪'`, `pointUTranslate` otherwise) or an untranslated `v`-chart step
   (`pointV`).
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial TauCeti.Localization

namespace AlgebraicGeometry

section CompleteDimOneCharts

variable {A A' : Type u} [CommRing A] [CommRing A']

private lemma lift_monic_poly {S : Type u} [CommRing S] [IsLocalRing S]
    {q : Polynomial (ResidueField S)} (hq : q.Monic) :
    ∃ Q : Polynomial S, Q.Monic ∧ Q.map (residue S) = q := by
  classical
  let d := q.natDegree
  let Q : Polynomial S := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.monomial i (residueSection S (q.coeff i))
  have hQ_map : Q.map (residue S) = q := by
    dsimp only [Q]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum :
        (∑ i ∈ Finset.range d,
          Polynomial.map (residue S) (Polynomial.monomial i (residueSection S (q.coeff i)))).coeff
            n =
        ∑ i ∈ Finset.range d,
          (Polynomial.map (residue S)
            (Polynomial.monomial i (residueSection S (q.coeff i)))).coeff n :=
      map_sum (Polynomial.lcoeff (ResidueField S) n) _ _
    rw [hsum]
    simp_rw [Polynomial.map_monomial, Polynomial.coeff_monomial, residue_residueSection]
    by_cases hn : n < d
    · simp only [ne_of_lt hn, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · push Not at hn
      rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hn)]), add_zero]
      by_cases hnd : n = d
      · subst hnd; simpa [d] using hq.coeff_natDegree.symm
      · simp only [hnd, ↓reduceIte]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hQ_monic : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d,
        Polynomial.monomial i (residueSection S (q.coeff i))).degree <
        (Polynomial.X ^ d : Polynomial S).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr WithBot.coe_ne_bot)]
      intro i hi
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le i (residueSection S (q.coeff i)))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  exact ⟨Q, hQ_monic, hQ_map⟩

private lemma poly_div_mod_maxIdeal {S : Type u} [CommRing S] [IsLocalRing S]
    {Q H : Polynomial S}
    (hdvd : Q.map (residue S) ∣ H.map (residue S)) :
    ∃ G R : Polynomial S, H = Q * G + R ∧ ∀ n, R.coeff n ∈ maximalIdeal S := by
  classical
  obtain ⟨g, hg⟩ := hdvd
  let G : Polynomial S :=
    ∑ i ∈ Finset.range (g.natDegree + 1), Polynomial.monomial i (residueSection S (g.coeff i))
  have hG_map : G.map (residue S) = g := by
    dsimp only [G]; rw [Polynomial.map_sum]; ext n
    have hsum :
        (∑ i ∈ Finset.range (g.natDegree + 1),
          Polynomial.map (residue S) (Polynomial.monomial i (residueSection S (g.coeff i)))).coeff
            n =
        ∑ i ∈ Finset.range (g.natDegree + 1),
          (Polynomial.map (residue S)
            (Polynomial.monomial i (residueSection S (g.coeff i)))).coeff n :=
      map_sum (Polynomial.lcoeff (ResidueField S) n) _ _
    rw [hsum]
    simp_rw [Polynomial.map_monomial, Polynomial.coeff_monomial, residue_residueSection]
    by_cases hn : n < g.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn]
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · push Not at hn
      rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hn)])]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨G, H - Q * G, by ring, fun n ↦ ?_⟩
  rw [← residue_eq_zero_iff]
  have hmap : (H - Q * G).map (residue S) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hG_map, hg, sub_self]
  have hcn := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff n) hmap
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcn
  exact hcn

private lemma eval_poly_mem_ideal_of_coeffs_mem {S S' : Type u} [CommRing S] [CommRing S']
    (φ : S →+* S') {I : Ideal S'} {R : Polynomial S} {w : S'}
    (hcoeff : ∀ n, φ (R.coeff n) ∈ I) :
    (R.map φ).eval w ∈ I := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Ideal.sum_mem _ fun n _ ↦ Ideal.mul_mem_right _ _ (hcoeff n)

private lemma residueField_completeChainAdicMap_surj_of_surj
    [IsLocalRing A] [IsLocalRing A'] [IsNoetherianRing A] [IsNoetherianRing A']
    (φ : A →+* A') [IsLocalHom φ]
    (hsurj : Function.Surjective (ResidueField.map φ)) :
    Function.Surjective
      (@ResidueField.map _ _ _ _ _ _ (completeChainAdicMap φ)
        (completeChainAdicMap_isLocalHom φ)) := by
  have _ : IsLocalHom (completeChainAdicMap φ) := completeChainAdicMap_isLocalHom φ
  intro y
  obtain ⟨y0, rfl⟩ := (AdicCompletion.residueField_map_bijective A').2 y
  obtain ⟨x0, rfl⟩ := hsurj y0
  refine ⟨ResidueField.map (algebraMap A (AdicCompletion (maximalIdeal A) A)) x0, ?_⟩
  obtain ⟨a, rfl⟩ := residue_surjective x0
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
    ResidueField.map_residue, completeChainAdicMap_of]

/-- Helper for `complete_curveBlowup_chart_dim1`: given a rational fiber point `c_0 ∈ A` for
the curve blowup along `Ideal.span {a, z₀}`, extracts surjectivity of `ResidueField.map φ` and
the 3 generators of `maximalIdeal A'`. -/
private lemma curveBlowup_fiber_surj_and_maxIdeal
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {a v₀ z₀ : A} (hspan_a : Ideal.span ({a, v₀, z₀} : Set A) = maximalIdeal A)
    {P : Ideal ((Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a))}
    [P.IsMaximal]
    (hP_over : P.comap (algebraMap A
      ((Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)))))
    (c_0 : A)
    (hφ_c0_res :
      let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
      let x_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup (Ideal.subset_span (by simp))⟩
      residue A' (e (algebraMap B (Localization.AtPrime P) x_B)) =
        ResidueField.map φ (residue A c_0)) :
    let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
    let x_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup (Ideal.subset_span (by simp))⟩
    Function.Surjective (ResidueField.map φ) ∧
    maximalIdeal A' =
      Ideal.span ({φ a, φ v₀, e (algebraMap B (Localization.AtPrime P) x_B) - φ c_0} : Set A') := by
  classical
  let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
  let x_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup (Ideal.subset_span (by simp))⟩
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  have hφ_comp_B : ∀ r : A, φ r = φB (algebraMap A B r) := fun r ↦ by rw [hφ_eq]; rfl
  let ψ := curveBlowupFiberHom hdim hspan_a
  have hψ_surj := curveBlowupFiberHom_surjective hdim hspan_a
  have hψ_ker := curveBlowupFiberHom_ker_le hdim hspan_a P hP_over
  have hP_lin : x_B - algebraMap A B c_0 ∈ P := by
    have hloc_m : φB (x_B - algebraMap A B c_0) ∈ maximalIdeal A' := by
      rw [← residue_eq_zero_iff, φB.map_sub, ← hφ_comp_B c_0, map_sub,
        ← ResidueField.map_residue φ c_0, ← hφ_c0_res]
      exact sub_self _
    by_contra hnot
    exact (mem_maximalIdeal _).mp hloc_m
      ((IsLocalization.map_units (Localization.AtPrime P) (⟨_, hnot⟩ : P.primeCompl)).map
        e.toRingHom)
  have hP_map_eq : P.map ψ = Ideal.span {Polynomial.X - Polynomial.C (residue A c_0)} := by
    have hmax_lin : (Ideal.span {Polynomial.X - Polynomial.C (residue A c_0)} :
        Ideal (Polynomial (ResidueField A))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C (residue A c_0))
    have hle : Ideal.span {Polynomial.X - Polynomial.C (residue A c_0)} ≤ P.map ψ := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hψ_sub : ψ (x_B - algebraMap A B c_0) = Polynomial.X - Polynomial.C (residue A c_0) := by
        rw [ψ.map_sub, curveBlowupFiberHom_divBy_z hdim hspan_a,
          curveBlowupFiberHom_algebraMap hdim hspan_a]
      rw [← hψ_sub]; exact Ideal.mem_map_of_mem ψ hP_lin
    have hP_max : (P.map ψ).IsMaximal := isMaximal_map_of_surjective_ker_le hψ_surj hψ_ker
    exact (hmax_lin.eq_of_le hP_max.ne_top hle).symm
  have hsurj_φ : Function.Surjective (ResidueField.map φ) := by
    intro y
    obtain ⟨y', rfl⟩ := residue_surjective y
    obtain ⟨z_loc, rfl⟩ := e.surjective y'
    obtain ⟨⟨x, s⟩, hloc⟩ := IsLocalization.surj P.primeCompl z_loc
    have hmod : ∀ t : B, ∃ r : A, t - algebraMap A B r ∈ P := fun t ↦ by
      let val := (ψ t).eval (residue A c_0)
      refine ⟨residueSection A val, ?_⟩
      rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker, Ideal.mem_comap, hP_map_eq,
        ψ.map_sub, curveBlowupFiberHom_algebraMap hdim hspan_a, residue_residueSection,
        Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_C, sub_self]
    obtain ⟨rx, hrx⟩ := hmod x
    obtain ⟨rs, hrs⟩ := hmod s.1
    have hrs_ne : residue A rs ≠ 0 := fun h0 ↦ s.2 (by
      have h1 : algebraMap A B rs ∈ P := by
        rw [← Ideal.mem_comap, hP_over]; exact (residue_eq_zero_iff _).mp h0
      have : s.1 = (s.1 - algebraMap A B rs) + algebraMap A B rs := by ring
      rw [this]; exact add_mem hrs h1)
    refine ⟨residue A rx * (residue A rs)⁻¹, ?_⟩
    have hmodP : ∀ (t : B) (r : A), t - algebraMap A B r ∈ P →
        residue A' (φB t) = ResidueField.map φ (residue A r) := fun t r htr ↦ by
      rw [ResidueField.map_residue, hφ_comp_B r, ← sub_eq_zero, ← map_sub, ← φB.map_sub,
        residue_eq_zero_iff, ← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
      exact Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem _ htr)
    have hmul_eq : residue A' (e z_loc) * ResidueField.map φ (residue A rs) =
        ResidueField.map φ (residue A rx) := by
      have hloc_e : e z_loc * φB s.1 = φB x := by
        change e z_loc * e (algebraMap B (Localization.AtPrime P) s.1) =
          e (algebraMap B (Localization.AtPrime P) x)
        rw [← e.map_mul, hloc]
      have := congrArg (residue A') hloc_e
      rw [map_mul, hmodP s.1 rs hrs, hmodP x rx hrx] at this; exact this
    have hne' : ResidueField.map φ (residue A rs) ≠ 0 := by rw [map_ne_zero]; exact hrs_ne
    rw [map_mul, map_inv₀, ← hmul_eq, mul_inv_cancel_right₀ hne']
  have hmax_A' : maximalIdeal A' =
      Ideal.span ({φ a, φ v₀, φB x_B - φ c_0} : Set A') := by
    have hP_gen : P = Ideal.span ({algebraMap A B a, algebraMap A B v₀,
        x_B - algebraMap A B c_0} : Set B) := by
      apply le_antisymm
      · intro x hx
        have hψx : ψ x ∈ Ideal.span {Polynomial.X - Polynomial.C (residue A c_0)} :=
          hP_map_eq ▸ Ideal.mem_map_of_mem ψ hx
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hψx
        obtain ⟨b, hb⟩ := hψ_surj r
        have hker : x - b * (x_B - algebraMap A B c_0) ∈ RingHom.ker ψ := by
          rw [RingHom.mem_ker, ψ.map_sub, ψ.map_mul, hb, ψ.map_sub,
            curveBlowupFiberHom_divBy_z hdim hspan_a,
            curveBlowupFiberHom_algebraMap hdim hspan_a, hr, mul_comm, sub_self]
        have hker_mem := curveBlowupFiberHom_ker_le_span hdim hspan_a hker
        have hxe : x = (x - b * (x_B - algebraMap A B c_0)) +
            b * (x_B - algebraMap A B c_0) := by ring
        rw [hxe]
        exact add_mem
          (Ideal.span_mono (by
            intro t ht; rcases ht with rfl | rfl
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hker_mem)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
        · exact Ideal.mem_comap.mp (hP_over.symm ▸ hspan_a ▸ Ideal.subset_span (by simp))
        · exact Ideal.mem_comap.mp (hP_over.symm ▸ hspan_a ▸ Ideal.subset_span (by simp))
        · exact hP_lin
    rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
      Ideal.map_map, congrArg (Ideal.map φB) hP_gen, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton, φB.map_sub]
    rw [← hφ_comp_B a, ← hφ_comp_B v₀, ← hφ_comp_B c_0]
  exact ⟨hsurj_φ, hmax_A'⟩

/-- **Complete-ring curve blowup chart (`dim Dir = 1`)**:
lifts a regular curve blowup `φ : A →+* A'` along `p` to an exact `curveU` step on any regular
system `(u, v, z)` of `Â` with `p·Â = ⟨u, z⟩` and `initialForm F = C c * X 2 ^ m` (`c ≠ 0`). -/
theorem complete_curveBlowup_chart_dim1
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {p : Ideal A} [p.IsPrime] [IsRegularLocalRing (A ⧸ p)]
    (hdim_p : ringKrullDim (A ⧸ p) = 1)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hf_p : f ∈ p ^ m)
    (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_p : a ∈ p) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal (p.affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      (p.affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap (p.affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A (p.affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    {eF : AdicCompletion (maximalIdeal A) A} {eF' : AdicCompletion (maximalIdeal A') A'}
    (heF : IsUnit eF) (heF' : IsUnit eF')
    {u v z : AdicCompletion (maximalIdeal A) A}
    (hspan : Ideal.span ({u, v, z} : Set _) = maximalIdeal (AdicCompletion (maximalIdeal A) A))
    (hp_hat : p.map (algebraMap A (AdicCompletion (maximalIdeal A) A)) = Ideal.span {u, z})
    {c : ResidueField (AdicCompletion (maximalIdeal A) A)} (hc0 : c ≠ 0)
    (hinit :
      have hF_m : eF * algebraMap A (AdicCompletion (maximalIdeal A) A) f ∈
          maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ m := by
        refine Ideal.mul_mem_left _ _ ?_
        rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ (hord ▸ mem_maximalIdeal_pow_ordMax hf0)
      initialForm (by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim]) hspan m hF_m =
        C c * X 2 ^ m) :
    let Â := AdicCompletion (maximalIdeal A) A
    let Â' := AdicCompletion (maximalIdeal A') A'
    let φHat : Â →+* Â' := completeChainAdicMap φ
    let F : Â := eF * algebraMap A Â f
    let F' : Â' := eF' * algebraMap A' Â' f'
    have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
    ∃ (u' v' z' : Â') (_ : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â')
      (U : Â'), IsUnit U ∧
      φHat u = u' ∧ φHat v = v' ∧ φHat z = u' * z' ∧
      φHat F = U * u' ^ m * F' ∧
      Ideal.span ({φHat (algebraMap A Â a)} : Set Â') = Ideal.span {u'} ∧
      Function.Surjective (ResidueField.map φHat) := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  let Â' := AdicCompletion (maximalIdeal A') A'
  let ι : A →+* Â := algebraMap A Â
  let ι' : A' →+* Â' := algebraMap A' Â'
  let φHat : Â →+* Â' := completeChainAdicMap φ
  have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
  have hdim_hat : ringKrullDim Â = 3 := by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim]
  let F : Â := eF * ι f
  let F' : Â' := eF' * ι' f'
  have hF_m : F ∈ maximalIdeal Â ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hord ▸ mem_maximalIdeal_pow_ordMax hf0)
  have hF'_m : F' ∈ maximalIdeal Â' ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0)
  obtain ⟨v₀, z₀, hp_eq, hspan_a⟩ := extend_regParam_curve_dim_three hdim hdim_p ha_p ha_2
  subst hp_eq
  let B := (Ideal.span ({a, z₀} : Set A)).affineBlowup a (Localization.Away a)
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  have hφ_comp_B : ∀ r : A, φ r = φB (algebraMap A B r) := fun r ↦ by rw [hφ_eq]; rfl
  have hz₀_mem : z₀ ∈ Ideal.span ({a, z₀} : Set A) := Ideal.subset_span (by simp)
  let x_B : B := ⟨divBy z₀ a, Ideal.divBy_mem_affineBlowup hz₀_mem⟩
  let x' : Â' := ι' (φB x_B)
  let e' : Â' := φHat (ι a)
  have he'_eq : e' = ι' (φ a) := completeChainAdicMap_of φ a
  have hφz₀ : φ z₀ = φ a * φB x_B := by
    rw [hφ_comp_B z₀, hφ_comp_B a, ← φB.map_mul]
    congr 1; exact Subtype.ext (algebraMap_mul_divBy z₀ a).symm
  have hφHatz₀ : φHat (ι z₀) = e' * x' := by
    rw [completeChainAdicMap_of, hφz₀, map_mul, he'_eq]
  have he'0 : e' ≠ 0 := by
    intro h0
    have hφa0 : φ a = 0 :=
      AdicCompletion.of_injective (maximalIdeal A') A' (by rw [map_zero]; exact he'_eq ▸ h0)
    rw [hφa0, zero_pow (by omega), mul_zero, zero_mul] at hf_eq
    have ha0 : a ≠ 0 := fun h ↦ ha_2 (h ▸ Ideal.zero_mem _)
    have _ : IsDomain (Localization.Away a) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
    have _ : IsDomain B := inferInstance
    have hφ_inj : Function.Injective φ := by
      rw [hφ_eq]
      exact e.injective.comp ((IsLocalization.injective (Localization.AtPrime P)
        P.primeCompl_le_nonZeroDivisors).comp fun x y hxy ↦
        IsLocalization.injective (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
          (congrArg Subtype.val hxy))
    exact hf0 (hφ_inj (by rw [hf_eq, map_zero]))
  -- Express `u, z` in terms of `ι a, ι z₀` and vice versa!
  have hp_hat' : Ideal.span ({ι a, ι z₀} : Set Â) = Ideal.span ({u, z} : Set Â) := by
    rw [← hp_hat, Ideal.map_span]; simp [ι]; rfl
  have hu_mem : u ∈ Ideal.span ({ι a, ι z₀} : Set Â) := hp_hat'.symm ▸ Ideal.subset_span (by simp)
  have hz_mem : z ∈ Ideal.span ({ι a, ι z₀} : Set Â) := hp_hat'.symm ▸ Ideal.subset_span (by simp)
  have ha_mem : ι a ∈ Ideal.span ({u, z} : Set Â) := hp_hat' ▸ Ideal.subset_span (by simp)
  obtain ⟨α_u, γ_u, hu_eq⟩ := Ideal.mem_span_pair.mp hu_mem
  obtain ⟨α_z, γ_z, hz_eq⟩ := Ideal.mem_span_pair.mp hz_mem
  obtain ⟨α_a, γ_a, ha_eq⟩ := Ideal.mem_span_pair.mp ha_mem
  let u₁ : Â' := φHat α_u + φHat γ_u * x'
  let z₁ : Â' := φHat α_z + φHat γ_z * x'
  have hφHatu : φHat u = e' * u₁ := by
    rw [← hu_eq, map_add, map_mul, map_mul, hφHatz₀]; dsimp only [e', u₁]; ring
  have hφHatz : φHat z = e' * z₁ := by
    rw [← hz_eq, map_add, map_mul, map_mul, hφHatz₀]; dsimp only [e', z₁]; ring
  -- Expand `F ∈ Ideal.span {u, z} ^ m` and compare with `initialForm F` to get `z₁ ∈ 𝔪'`.
  have hF_uz : F ∈ Ideal.span ({u, z} : Set Â) ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [← hp_hat, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ι hf_p
  obtain ⟨coeffs, hcoeffs⟩ := exists_homog_expansion_pair m hF_uz
  have hinit_coeffs : ∀ k : Fin (m + 1),
      residue Â (coeffs k) = if k.1 = m then c else 0 := by
    let P_S : MvPolynomial (Fin 3) Â :=
      ∑ k : Fin (m + 1), C (coeffs k) * X (0 : Fin 3) ^ (m - k.1) * X (2 : Fin 3) ^ k.1
    have hPS_hom : P_S.IsHomogeneous m := IsHomogeneous.sum _ _ _ fun k _ ↦ by
      have hk : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
      have h1 := (isHomogeneous_C (Fin 3) (coeffs k)).mul
        ((isHomogeneous_X Â (0 : Fin 3)).pow (m - k.1))
      have h2 := h1.mul ((isHomogeneous_X Â (2 : Fin 3)).pow k.1)
      simpa [Nat.sub_add_cancel hk] using h2
    have hPS_ev : eval (paramTuple u v z) P_S = F := by
      rw [hcoeffs]; dsimp only [P_S]; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [paramTuple_zero, paramTuple_two]
    have heq := (initialForm_eq_of_sub_eval_mem hdim_hat hspan hF_m hPS_hom
      (by rw [hPS_ev, sub_self]; exact Ideal.zero_mem _)).symm.trans hinit
    intro k
    let s : Fin 3 →₀ ℕ := Finsupp.single 0 (m - k.1) + Finsupp.single 2 k.1
    have hcs := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField Â) ↦ p.coeff s) heq
    dsimp only [P_S] at hcs
    rw [map_sum, coeff_sum] at hcs
    have hterm : ∀ j : Fin (m + 1),
        (MvPolynomial.map (residue Â) (C (coeffs j) * X (0 : Fin 3) ^ (m - j.1) *
          X (2 : Fin 3) ^ j.1)).coeff s = if j = k then residue Â (coeffs j) else 0 := fun j ↦ by
      rw [map_mul, map_mul, map_C, map_pow, map_pow, map_X, map_X, mul_assoc, coeff_C_mul]
      have hprod : (X (0 : Fin 3) : MvPolynomial (Fin 3) (ResidueField Â)) ^ (m - j.1) *
          X (2 : Fin 3) ^ j.1 = monomial (Finsupp.single 0 (m - j.1) + Finsupp.single 2 j.1) 1 := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hprod, coeff_monomial]
      by_cases hjk : j = k
      · subst hjk; simp [s]
      · have hne : Finsupp.single (0 : Fin 3) (m - j.1) + Finsupp.single 2 j.1 ≠ s := fun h ↦
          hjk (Fin.ext (by have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h; simpa [s] using this))
        simp only [hjk, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm] at hcs
    rw [Finset.sum_ite_eq' Finset.univ k] at hcs
    simp only [Finset.mem_univ, ↓reduceIte, coeff_C_mul, X_pow_eq_monomial, coeff_monomial] at hcs
    by_cases hkm : k.1 = m
    · have hs_eq : Finsupp.single (2 : Fin 3) m = s := by
        ext i; fin_cases i <;> simp [s, hkm]
      simpa [hkm, hs_eq] using hcs
    · have hs_ne : Finsupp.single (2 : Fin 3) m ≠ s := fun h ↦ hkm (by
        have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h; simpa [s] using this.symm)
      simpa [hkm, hs_ne] using hcs
  have hF_rel : φHat F = (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * e' ^ m * F' := by
    dsimp only [F, F']
    rw [map_mul, completeChainAdicMap_of, hf_eq, map_mul, map_mul, map_pow, he'_eq]
    calc φHat eF * (ι' u_f * ι' (φ a) ^ m * ι' f')
        = φHat eF * ι' u_f * (↑heF'.unit⁻¹ * eF') * ι' (φ a) ^ m * ι' f' := by
          rw [Units.inv_mul_of_eq heF'.unit_spec, mul_one]; ring
      _ = φHat eF * ι' u_f * ↑heF'.unit⁻¹ * ι' (φ a) ^ m * (eF' * ι' f') := by ring
  have hU0_unit : IsUnit (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) :=
    ((heF.map φHat).mul (hu_f.map ι')).mul heF'.unit⁻¹.isUnit
  have hz₁_mem : z₁ ∈ maximalIdeal Â' := by
    have hpow : e' ^ m * ((φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F') =
        e' ^ m * ∑ k : Fin (m + 1), φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 := by
      have h1 : φHat F =
          e' ^ m * ∑ k : Fin (m + 1), φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 := by
        rw [hcoeffs, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
        rw [map_mul, map_mul, map_pow, map_pow, hφHatu, hφHatz, mul_pow, mul_pow]
        calc φHat (coeffs k) * (e' ^ (m - k.1) * u₁ ^ (m - k.1)) * (e' ^ k.1 * z₁ ^ k.1)
            = e' ^ (m - k.1 + k.1) * (φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1) := by
              rw [pow_add]; ring
          _ = e' ^ m * (φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1) := by
              rw [Nat.sub_add_cancel hk]
      rw [← h1, hF_rel]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero m he'0) hpow
    have hlast : φHat (coeffs ⟨m, Nat.lt_succ_self m⟩) * z₁ ^ m ∈ maximalIdeal Â' := by
      have hsplit : ∑ k : Fin (m + 1), φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 =
          φHat (coeffs ⟨m, Nat.lt_succ_self m⟩) * z₁ ^ m +
            ∑ k ∈ Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩,
              φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩)]
        simp
      have hrest : ∑ k ∈ Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩,
          φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 ∈ maximalIdeal Â' := by
        refine Ideal.sum_mem _ fun k hk ↦ ?_
        have hne : k.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hcm : coeffs k ∈ maximalIdeal Â := by
          rw [← residue_eq_zero_iff, hinit_coeffs k]; simp [hne]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
          (completeChain_localHom_le_comap φHat hcm))
      have hF'1 : (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' ∈ maximalIdeal Â' :=
        Ideal.mul_mem_left _ _ (Ideal.pow_le_self (by omega) hF'_m)
      have heq : φHat (coeffs ⟨m, Nat.lt_succ_self m⟩) * z₁ ^ m =
          (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' -
            ∑ k ∈ Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩,
              φHat (coeffs k) * u₁ ^ (m - k.1) * z₁ ^ k.1 := by
        linear_combination -hcancel - hsplit
      rw [heq]; exact sub_mem hF'1 hrest
    have hcm_unit : IsUnit (φHat (coeffs ⟨m, Nat.lt_succ_self m⟩)) := by
      refine IsUnit.map φHat ?_
      by_contra hnu
      have h0 := (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu)
      rw [hinit_coeffs ⟨m, Nat.lt_succ_self m⟩] at h0; simp [hc0] at h0
    have hzm : z₁ ^ m ∈ maximalIdeal Â' := by
      have h1 := Ideal.mul_mem_left _ (↑hcm_unit.unit⁻¹ : Â') hlast
      rwa [← mul_assoc, Units.inv_mul_of_eq hcm_unit.unit_spec, one_mul] at h1
    exact (Ideal.IsPrime.mem_of_pow_mem (Ideal.IsMaximal.isPrime inferInstance) m hzm)
  -- `u₁` is a unit from `ι a = α_a * u + γ_a * z`, and `γ_z` is a unit since `z ∉ 𝔪²`!
  have hu₁_unit : IsUnit u₁ := by
    have h1 : 1 = φHat α_a * u₁ + φHat γ_a * z₁ := by
      apply mul_left_cancel₀ he'0
      have := congrArg φHat ha_eq
      rw [map_add, map_mul, map_mul, hφHatu, hφHatz] at this
      change e' * 1 = e' * (φHat α_a * u₁ + φHat γ_a * z₁)
      linear_combination -this
    by_contra hnu
    have h1m : (1 : Â') ∈ maximalIdeal Â' := by
      rw [h1]
      exact add_mem (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).mpr hnu))
        (Ideal.mul_mem_left _ _ hz₁_mem)
    exact (mem_maximalIdeal _).mp h1m isUnit_one
  have hγz_unit : IsUnit γ_z := by
    by_contra hnu
    have hγz_m : γ_z ∈ maximalIdeal Â := (mem_maximalIdeal _).mpr hnu
    have hαz_m : α_z ∈ maximalIdeal Â := by
      have hφ_αz : φHat α_z ∈ maximalIdeal Â' := by
        have : φHat α_z = z₁ - φHat γ_z * x' := by dsimp only [z₁]; ring
        rw [this]
        exact sub_mem hz₁_mem (Ideal.mul_mem_right _ _ (completeChain_localHom_le_comap φHat hγz_m))
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hφ_αz (hu.map φHat)
    have hz_m2 : z ∈ maximalIdeal Â ^ 2 := by
      rw [← hz_eq, pow_two]
      have ha_m_hat : ι a ∈ maximalIdeal Â := by
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem ι (hspan_a ▸ Ideal.subset_span (by simp))
      have hz0_m_hat : ι z₀ ∈ maximalIdeal Â := by
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem ι (hspan_a ▸ Ideal.subset_span (by simp))
      exact add_mem (Ideal.mul_mem_mul hαz_m ha_m_hat) (Ideal.mul_mem_mul hγz_m hz0_m_hat)
    have hz_m1 : z ∈ maximalIdeal Â ^ 1 := by
      rw [pow_one, ← hspan]; exact Ideal.subset_span (by simp)
    have h0 := (initialForm_eq_zero_iff hdim_hat hspan 1 hz_m1).mpr hz_m2
    have hX := initialForm_eq_of_sub_eval_mem hdim_hat hspan hz_m1
      (isHomogeneous_X Â (2 : Fin 3)) (by simp)
    have hX0 : (X (2 : Fin 3) : MvPolynomial (Fin 3) (ResidueField Â)) = 0 := by
      simpa using hX.symm.trans h0
    have := congrArg (fun p : MvPolynomial (Fin 3) (ResidueField Â) ↦
      p.coeff (Finsupp.single 2 1)) hX0
    simp [MvPolynomial.coeff_X] at this
  -- Use `z₁ = φHat α_z + φHat γ_z * x'` (`IsUnit γ_z`) to show `ResidueField.map φ` is surjective
  -- AND `Ideal.span {u', v', z'} = maximalIdeal Â'`!
  let u' : Â' := φHat u
  let v' : Â' := φHat v
  let z' : Â' := ↑hu₁_unit.unit⁻¹ * z₁
  let U : Â' := (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * (↑hu₁_unit.unit⁻¹ : Â') ^ m
  have hU_unit : IsUnit U := hU0_unit.mul (hu₁_unit.unit⁻¹.isUnit.pow m)
  have hu'_eq : u' = e' * u₁ := hφHatu
  have hφHatz' : φHat z = u' * z' := by
    rw [hφHatz, hu'_eq]; dsimp only [z']
    calc e' * z₁ = e' * (u₁ * (↑hu₁_unit.unit⁻¹ * z₁)) := by
          congr 1; rw [← mul_assoc, Units.mul_inv_of_eq hu₁_unit.unit_spec, one_mul]
      _ = e' * u₁ * (↑hu₁_unit.unit⁻¹ * z₁) := by ring
  have hφHatF' : φHat F = U * u' ^ m * F' := by
    rw [hF_rel, hu'_eq, mul_pow]; dsimp only [U]
    calc (φHat eF * ι' u_f * ↑heF'.unit⁻¹) * e' ^ m * F'
        = (φHat eF * ι' u_f * ↑heF'.unit⁻¹) * e' ^ m * (↑hu₁_unit.unit⁻¹ * u₁) ^ m * F' := by
          rw [Units.inv_mul_of_eq hu₁_unit.unit_spec, one_pow, mul_one]
      _ = (φHat eF * ι' u_f * ↑heF'.unit⁻¹) * (↑hu₁_unit.unit⁻¹) ^ m * (e' ^ m * u₁ ^ m) * F' := by
          rw [mul_pow]; ring
  have hspan_e'_u' : Ideal.span ({e'} : Set Â') = Ideal.span ({u'} : Set Â') := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · refine ⟨↑hu₁_unit.unit⁻¹, ?_⟩
      rw [hu'_eq, mul_assoc, Units.mul_inv_of_eq hu₁_unit.unit_spec, mul_one]
    · exact ⟨u₁, hu'_eq⟩
  -- Residue of `x'` lies in the image of `ResidueField.map φHat`, so `ResidueField.map φ` surjects.
  let c_hat : Â := -(↑hγz_unit.unit⁻¹ * α_z)
  have hx'_sub : x' - φHat c_hat = φHat (↑hγz_unit.unit⁻¹) * z₁ := by
    dsimp only [c_hat, z₁]; rw [map_neg, map_mul]
    have hmul : φHat (↑hγz_unit.unit⁻¹) * φHat γ_z = 1 := by
      rw [← map_mul, Units.inv_mul_of_eq hγz_unit.unit_spec, map_one]
    linear_combination -x' * hmul
  have hx'_res : residue Â' x' = ResidueField.map φHat (residue Â c_hat) := by
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hx'_sub]
    exact Ideal.mul_mem_left _ _ hz₁_mem
  obtain ⟨c_A, hc_A⟩ := (AdicCompletion.residueField_map_bijective A).2 (residue Â c_hat)
  obtain ⟨c_0, rfl⟩ := residue_surjective c_A
  have hφ_c0_res : residue A' (e (algebraMap B (Localization.AtPrime P) x_B)) =
      ResidueField.map φ (residue A c_0) := by
    apply (AdicCompletion.residueField_map_bijective A').1
    change ResidueField.map ι' (residue A' (φB x_B)) =
      ResidueField.map ι' (ResidueField.map φ (residue A c_0))
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
      ← completeChainAdicMap_of φ c_0, ← ResidueField.map_residue φHat]
    change residue Â' x' = ResidueField.map φHat (ResidueField.map ι (residue A c_0))
    rw [hx'_res, hc_A]
  obtain ⟨hsurj_φ, hmax_A'⟩ :=
    curveBlowup_fiber_surj_and_maxIdeal hdim hspan_a hP_over e φ hφ_eq c_0 hφ_c0_res
  have hsurj_φHat : Function.Surjective (ResidueField.map φHat) :=
    residueField_completeChainAdicMap_surj_of_surj φ hsurj_φ
  -- Show `Ideal.span {u', v', z'} = maximalIdeal Â'`!
  have hspan' : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â' := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
      · exact completeChain_localHom_le_comap φHat (hspan ▸ Ideal.subset_span (by simp))
      · exact completeChain_localHom_le_comap φHat (hspan ▸ Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ hz₁_mem
    · have hmap_max : (maximalIdeal A').map ι' =
          (Ideal.span ({φ a, φ v₀, φB x_B - φ c_0} : Set A')).map ι' :=
        congrArg (Ideal.map ι') hmax_A'
      rw [AdicCompletion.maximalIdeal_eq_map, hmap_max, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
      · rw [← he'_eq]
        exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
          (hspan_e'_u' ▸ Ideal.subset_span rfl)
      · -- `ι' (φ v₀) = φHat (ι v₀) ∈ Ideal.span {u', v', z'}` since `ι v₀ ∈ Ideal.span {u, v, z}`!
        have hv0_m : ι v₀ ∈ Ideal.span ({u, v, z} : Set Â) := by
          rw [hspan, AdicCompletion.maximalIdeal_eq_map]
          exact Ideal.mem_map_of_mem ι (hspan_a ▸ Ideal.subset_span (by simp))
        rw [← completeChainAdicMap_of φ v₀]
        have hmap_le : (Ideal.span ({u, v, z} : Set Â)).map φHat ≤
            Ideal.span ({u', v', z'} : Set Â') := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨s, (rfl | rfl | rfl), rfl⟩
          · exact Ideal.subset_span (Or.inl rfl)
          · exact Ideal.subset_span (Or.inr (Or.inl rfl))
          · rw [hφHatz']; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        exact hmap_le (Ideal.mem_map_of_mem φHat hv0_m)
      · -- `ι' (e (loc x_B) - φ c_0) = (x' - φHat c_hat) + φHat (c_hat - ι c_0)`!
        rw [map_sub, ← completeChainAdicMap_of φ c_0]
        change x' - φHat (ι c_0) ∈ Ideal.span ({u', v', z'} : Set Â')
        have hc_diff_m : c_hat - ι c_0 ∈ maximalIdeal Â := by
          rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
          exact hc_A.symm
        have hmap_m_le : (maximalIdeal Â).map φHat ≤ Ideal.span ({u', v', z'} : Set Â') := by
          rw [← hspan, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨s, (rfl | rfl | rfl), rfl⟩
          · exact Ideal.subset_span (Or.inl rfl)
          · exact Ideal.subset_span (Or.inr (Or.inl rfl))
          · rw [hφHatz']; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have hsplit : x' - φHat (ι c_0) = (x' - φHat c_hat) + φHat (c_hat - ι c_0) := by
          rw [map_sub]; ring
        rw [hsplit]
        refine add_mem ?_ (hmap_m_le (Ideal.mem_map_of_mem φHat hc_diff_m))
        rw [hx'_sub, show z₁ = u₁ * z' by
          dsimp only [z']; rw [← mul_assoc, Units.mul_inv_of_eq hu₁_unit.unit_spec, one_mul]]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  exact ⟨u', v', z', hspan', U, hU_unit, rfl, rfl, hφHatz', hφHatF', hspan_e'_u', hsurj_φHat⟩

/-- Helper 1 for `complete_pointBlowup_chart_dim1`: lifting elements of the blowup chart `B` to
bivariate polynomials over `Â` modulo `e'`, and lifting residue classes to polynomials in a single
generator `t'`. -/
private lemma pointBlowup_dim1_residue_lift
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {a b c_p : A} (hspan_a : Ideal.span ({a, b, c_p} : Set A) = maximalIdeal A)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal]
    (e : Localization.AtPrime P ≃+* A') (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a))))) :
    let Â := AdicCompletion (maximalIdeal A) A
    let Â' := AdicCompletion (maximalIdeal A') A'
    let φHat : Â →+* Â' := completeChainAdicMap φ
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    let φB_hat : B →+* Â' :=
      (algebraMap A' Â').comp (e.toRingHom.comp (algebraMap B (Localization.AtPrime P)))
    let x₀' : Â' := φB_hat ⟨divBy c_p a,
      Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
    let x₁' : Â' := φB_hat ⟨divBy b a,
      Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
    let e' : Â' := φHat (algebraMap A Â a)
    (maximalIdeal Â' = P.map φB_hat) ∧
    (∀ b_B : B, ∃ P₂ : MvPolynomial (Fin 2) Â,
      φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ Ideal.span ({e'} : Set Â')) ∧
    (∀ (t' : ResidueField Â') (p₀ p₁ : Polynomial (ResidueField Â)),
      residue Â' x₀' = (p₀.map (@ResidueField.map _ _ _ _ _ _ φHat
        (completeChainAdicMap_isLocalHom φ))).eval t' →
      residue Â' x₁' = (p₁.map (@ResidueField.map _ _ _ _ _ _ φHat
        (completeChainAdicMap_isLocalHom φ))).eval t' →
      ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (@ResidueField.map _ _ _ _ _ _ φHat
          (completeChainAdicMap_isLocalHom φ))).eval t') := by
  classical
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  let Â := AdicCompletion (maximalIdeal A) A
  let Â' := AdicCompletion (maximalIdeal A') A'
  let φHat : Â →+* Â' := completeChainAdicMap φ
  have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
  let ι : A →+* Â := algebraMap A Â
  let ι' : A' →+* Â' := algebraMap A' Â'
  let φB_hat : B →+* Â' := ι'.comp φB
  let x₀_B : B := ⟨divBy c_p a,
    Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
  let x₁_B : B := ⟨divBy b a,
    Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
  let x₀' : Â' := φB_hat x₀_B
  let x₁' : Â' := φB_hat x₁_B
  let e' : Â' := φHat (ι a)
  have hmax_eq : maximalIdeal Â' = P.map φB_hat := by
    have h1 : maximalIdeal A' = P.map φB := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), Ideal.map_map]
    rw [AdicCompletion.maximalIdeal_eq_map, congrArg (Ideal.map ι') h1, Ideal.map_map]
  let ψ : B →+* MvPolynomial (Fin 2) (ResidueField A) :=
    (pointBlowupQuotEquiv hdim hspan_a 0).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
  have hψ_x0 : ψ x₀_B = X 0 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 0
  have hψ_x1 : ψ x₁_B = X 1 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 1
  have hψ_alg : ∀ r : A, ψ (algebraMap A B r) = C (residue A r) := fun r ↦
    pointBlowupQuotEquiv_algebraMap hdim hspan_a 0 r
  have hb_lift : ∀ b_B : B, ∃ P₂ : MvPolynomial (Fin 2) Â,
      φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ Ideal.span ({e'} : Set Â') := by
    intro b_B
    let p₂ := ψ b_B
    let P_A : MvPolynomial (Fin 2) A :=
      ∑ s ∈ p₂.support, monomial s (residueSection A (p₂.coeff s))
    let b_lift : B := eval ![x₀_B, x₁_B] (MvPolynomial.map (algebraMap A B) P_A)
    have hψ_diff : ψ (b_B - b_lift) = 0 := by
      rw [ψ.map_sub, sub_eq_zero]
      dsimp only [b_lift, P_A]
      rw [map_sum, map_sum, map_sum]
      conv_lhs => change p₂; rw [p₂.as_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ψ.map_mul, ψ.map_mul,
        map_pow, map_pow, hψ_alg, hψ_x0, hψ_x1, residue_residueSection, monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have hdiff_a : b_B - b_lift ∈ Ideal.span {algebraMap A B a} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (pointBlowupQuotEquiv hdim hspan_a 0).injective (hψ_diff.trans (map_zero _).symm)
    obtain ⟨q_B, hq_B⟩ := Ideal.mem_span_singleton.mp hdiff_a
    refine ⟨MvPolynomial.map ι P_A, ?_⟩
    have heval_eq : φB_hat b_lift =
        eval ![x₀', x₁'] (MvPolynomial.map φHat (MvPolynomial.map ι P_A)) := by
      dsimp only [b_lift]
      rw [MvPolynomial.map_map, MvPolynomial.eval_map, MvPolynomial.eval_map,
        MvPolynomial.hom_eval₂]
      congr 1
      · apply RingHom.ext; intro r
        change ι' (φB (algebraMap A B r)) = φHat (ι r)
        rw [completeChainAdicMap_of, hφ_eq]; rfl
      · ext i; fin_cases i <;> rfl
    rw [← heval_eq, ← φB_hat.map_sub, hq_B, φB_hat.map_mul]
    have ha_eq : φB_hat (algebraMap A B a) = e' := by
      change ι' (φB (algebraMap A B a)) = φHat (ι a)
      rw [completeChainAdicMap_of, hφ_eq]; rfl
    rw [ha_eq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hB_surj_res : ∀ y : ResidueField Â', ∃ b_B : B, residue Â' (φB_hat b_B) = y := by
    intro y
    obtain ⟨yA', rfl⟩ := (AdicCompletion.residueField_map_bijective A').2 y
    obtain ⟨r', rfl⟩ := residue_surjective yA'
    obtain ⟨z_loc, rfl⟩ := e.surjective r'
    obtain ⟨⟨x, s⟩, hloc⟩ := IsLocalization.surj P.primeCompl z_loc
    obtain ⟨t_B, ht_B⟩ : ∃ t_B : B, s.1 * t_B - 1 ∈ P := by
      obtain ⟨t_B, p_s, hp_s, hsum⟩ := Ideal.IsMaximal.exists_inv inferInstance s.2
      exact ⟨t_B, by rw [show s.1 * t_B - 1 = -p_s by linear_combination hsum]; exact neg_mem hp_s⟩
    refine ⟨x * t_B, ?_⟩
    change residue Â' (ι' (φB (x * t_B))) = ResidueField.map ι' (residue A' (e z_loc))
    rw [ResidueField.map_residue]
    have hdiff_m : φB (x * t_B) - e z_loc ∈ maximalIdeal A' := by
      have hloc_e : e z_loc * φB s.1 = φB x := by
        change e z_loc * e (algebraMap B (Localization.AtPrime P) s.1) =
          e (algebraMap B (Localization.AtPrime P) x)
        rw [← e.map_mul, hloc]
      have hmul_eq : φB s.1 * (φB (x * t_B) - e z_loc) = φB x * φB (s.1 * t_B - 1) := by
        rw [φB.map_mul, φB.map_sub, φB.map_mul, φB.map_one]
        linear_combination -hloc_e
      have hs_unit : IsUnit (φB s.1) :=
        (IsLocalization.map_units (Localization.AtPrime P) s).map e.toRingHom
      have hP_m : φB (s.1 * t_B - 1) ∈ maximalIdeal A' := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
        exact Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem _ ht_B)
      have h1 := Ideal.mul_mem_left _ (↑hs_unit.unit⁻¹ : A')
        (hmul_eq.symm ▸ Ideal.mul_mem_left _ _ hP_m)
      rwa [← mul_assoc, Units.inv_mul_of_eq hs_unit.unit_spec, one_mul] at h1
    rw [← sub_eq_zero, ← map_sub, ← ι'.map_sub, residue_eq_zero_iff,
      AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem ι' hdiff_m
  have hpoly_of_pair : ∀ (t' : ResidueField Â') (p₀ p₁ : Polynomial (ResidueField Â)),
      residue Â' x₀' = (p₀.map (ResidueField.map φHat)).eval t' →
      residue Â' x₁' = (p₁.map (ResidueField.map φHat)).eval t' →
      ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (ResidueField.map φHat)).eval t' := by
    intro t' p₀ p₁ hp₀ hp₁ y
    obtain ⟨b_B, rfl⟩ := hB_surj_res y
    obtain ⟨P₂, hP₂⟩ := hb_lift b_B
    have he'_m : e' ∈ maximalIdeal Â' :=
      completeChain_localHom_le_comap φHat (by
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem ι (hspan_a ▸ Ideal.subset_span (by simp)))
    have hres_eq : residue Â' (φB_hat b_B) =
        residue Â' (eval ![x₀', x₁'] (MvPolynomial.map φHat P₂)) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact (Ideal.span_singleton_le_iff_mem _).mpr he'_m hP₂
    rw [hres_eq]
    let h_poly : Polynomial (ResidueField Â) :=
      MvPolynomial.eval₂Hom Polynomial.C ![p₀, p₁] (MvPolynomial.map (residue Â) P₂)
    refine ⟨h_poly, ?_⟩
    dsimp only [h_poly]
    have hcomp_l : (residue Â').comp ((eval ![x₀', x₁']).comp (MvPolynomial.map φHat)) =
        (Polynomial.evalRingHom t').comp ((Polynomial.mapRingHom (ResidueField.map φHat)).comp
          ((MvPolynomial.eval₂Hom Polynomial.C ![p₀, p₁]).comp
            (MvPolynomial.map (residue Â)))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ResidueField.map_residue]
      · intro i; fin_cases i
        · simp [hp₀]
        · simp [hp₁]
    exact RingHom.congr_fun hcomp_l P₂
  exact ⟨hmax_eq, hb_lift, hpoly_of_pair⟩

/-- Helper 2 for `complete_pointBlowup_chart_dim1`: unified chart-builder given `idx₀ ≠ idx₁` in
`{0, 1}` with `IsUnit (w' idx₀)`. -/
private lemma pointBlowup_dim1_chart_builder
    {Â Â' B : Type u} [CommRing Â] [CommRing Â'] [CommRing B]
    [IsLocalRing Â] [IsLocalRing Â']
    (φHat : Â →+* Â') [IsLocalHom φHat]
    {P : Ideal B} (φB_hat : B →+* Â') (hmax_eq : maximalIdeal Â' = P.map φB_hat)
    {u v z F : Â} (hspan : Ideal.span ({u, v, z} : Set Â) = maximalIdeal Â)
    {m : ℕ} {e' x₀' x₁' F' U0 : Â'} (hU0_unit : IsUnit U0)
    (he'_m : e' ∈ maximalIdeal Â')
    (hF_rel : φHat F = U0 * e' ^ m * F')
    (hφHat_m_le : (maximalIdeal Â).map φHat ≤ Ideal.span ({e'} : Set Â'))
    {N : Matrix (Fin 3) (Fin 3) Â} {w' : Fin 3 → Â'}
    (hφHat_param : ∀ i : Fin 3, φHat (paramTuple u v z i) = e' * w' i)
    (hw2_mem : w' 2 ∈ maximalIdeal Â')
    (hx_rel : ∀ idx : Fin 3,
      (if idx = 0 then (1 : Â') else if idx = 1 then x₁' else x₀') =
        ∑ i : Fin 3, φHat (N idx i) * w' i)
    (hb_lift : ∀ b_B : B, ∃ P₂ : MvPolynomial (Fin 2) Â,
      φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ Ideal.span ({e'} : Set Â'))
    (hpoly_of_pair : ∀ (t' : ResidueField Â') (p₀ p₁ : Polynomial (ResidueField Â)),
      residue Â' x₀' = (p₀.map (ResidueField.map φHat)).eval t' →
      residue Â' x₁' = (p₁.map (ResidueField.map φHat)).eval t' →
      ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (ResidueField.map φHat)).eval t')
    (hres_integral : ∀ y : ResidueField Â',
      ∃ q : Polynomial (ResidueField Â), q.Monic ∧ Irreducible q ∧
        (q.map (ResidueField.map φHat)).eval y = 0 ∧
        ∀ h : Polynomial (ResidueField Â), (h.map (ResidueField.map φHat)).eval y = 0 → q ∣ h)
    (idx₀ idx₁ : Fin 3) (hidx : (idx₀ = 0 ∧ idx₁ = 1) ∨ (idx₀ = 1 ∧ idx₁ = 0))
    (hw₀_unit : IsUnit (w' idx₀)) :
    ∃ (u' v' w_v z' : Â') (_ : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â')
      (U : Â') (Q : Polynomial Â),
      IsUnit U ∧ Q.Monic ∧ Irreducible (Q.map (residue Â)) ∧
      φHat (paramTuple u v z idx₀) = u' ∧
      φHat (paramTuple u v z idx₁) = u' * w_v ∧
      φHat z = u' * z' ∧ v' = (Q.map φHat).eval w_v ∧
      φHat F = U * u' ^ m * F' ∧
      Ideal.span ({e'} : Set Â') = Ideal.span {u'} ∧
      (∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (ResidueField.map φHat)).eval (residue Â' w_v)) ∧
      (w_v ∈ maximalIdeal Â' →
        Q = Polynomial.X ∧ v' = w_v ∧ Function.Surjective (ResidueField.map φHat)) := by
  classical
  let u' : Â' := φHat (paramTuple u v z idx₀)
  let w_v : Â' := ↑hw₀_unit.unit⁻¹ * w' idx₁
  let z' : Â' := ↑hw₀_unit.unit⁻¹ * w' 2
  have hu'_eq : u' = e' * w' idx₀ := hφHat_param idx₀
  have hφHat_1 : φHat (paramTuple u v z idx₁) = u' * w_v := by
    rw [hφHat_param idx₁, hu'_eq]; dsimp only [w_v]
    calc e' * w' idx₁ = e' * (w' idx₀ * (↑hw₀_unit.unit⁻¹ * w' idx₁)) := by
          congr 1; rw [← mul_assoc, Units.mul_inv_of_eq hw₀_unit.unit_spec, one_mul]
      _ = e' * w' idx₀ * (↑hw₀_unit.unit⁻¹ * w' idx₁) := by ring
  have hφHat_z : φHat z = u' * z' := by
    rw [show φHat z = e' * w' 2 from hφHat_param 2, hu'_eq]; dsimp only [z']
    calc e' * w' 2 = e' * (w' idx₀ * (↑hw₀_unit.unit⁻¹ * w' 2)) := by
          congr 1; rw [← mul_assoc, Units.mul_inv_of_eq hw₀_unit.unit_spec, one_mul]
      _ = e' * w' idx₀ * (↑hw₀_unit.unit⁻¹ * w' 2) := by ring
  let U : Â' := U0 * (↑hw₀_unit.unit⁻¹ : Â') ^ m
  have hU_unit : IsUnit U := hU0_unit.mul (hw₀_unit.unit⁻¹.isUnit.pow m)
  have hφHatF' : φHat F = U * u' ^ m * F' := by
    rw [hF_rel, hu'_eq, mul_pow]; dsimp only [U]
    calc U0 * e' ^ m * F'
        = U0 * e' ^ m * (↑hw₀_unit.unit⁻¹ * w' idx₀) ^ m * F' := by
          rw [Units.inv_mul_of_eq hw₀_unit.unit_spec, one_pow, mul_one]
      _ = U0 * (↑hw₀_unit.unit⁻¹) ^ m * (e' ^ m * w' idx₀ ^ m) * F' := by rw [mul_pow]; ring
  have hspan_e'_u' : Ideal.span ({e'} : Set Â') = Ideal.span ({u'} : Set Â') := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · refine ⟨↑hw₀_unit.unit⁻¹, ?_⟩
      rw [hu'_eq, mul_assoc, Units.mul_inv_of_eq hw₀_unit.unit_spec, mul_one]
    · exact ⟨w' idx₀, hu'_eq⟩
  obtain ⟨q, hq_monic, hq_irr, hq_eval0, hq_dvd⟩ := hres_integral (residue Â' w_v)
  obtain ⟨Q₀, hQ₀_monic, hQ₀_map⟩ := lift_monic_poly hq_monic
  let Q : Polynomial Â := if w_v ∈ maximalIdeal Â' then Polynomial.X else Q₀
  have hQ_monic : Q.Monic := by
    dsimp only [Q]; split_ifs
    · exact Polynomial.monic_X
    · exact hQ₀_monic
  have hQ_map : Q.map (residue Â) = q := by
    dsimp only [Q]; split_ifs with hw_m
    · have hr0 : residue Â' w_v = 0 := (residue_eq_zero_iff _).mpr hw_m
      have hX0 : (Polynomial.X.map (ResidueField.map φHat)).eval (residue Â' w_v) = 0 := by
        simp [hr0]
      have hdvdX : q ∣ Polynomial.X := hq_dvd Polynomial.X hX0
      have hX_irr : Irreducible (Polynomial.X : Polynomial (ResidueField Â)) :=
        Polynomial.irreducible_X
      obtain ⟨u_q, hu_q⟩ := hdvdX
      rcases hX_irr.isUnit_or_isUnit hu_q with hq_u | hu_u
      · exact absurd hq_u hq_irr.not_isUnit
      · have hdeg : q.natDegree = 1 := by
          have h1 := congrArg Polynomial.natDegree hu_q
          rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hq_monic.ne_zero
            hu_u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit hu_u, add_zero] at h1
          exact h1.symm
        have h0c : q.coeff 0 = 0 := by
          have := hq_eval0; rw [hr0, Polynomial.eval_map, Polynomial.eval₂_at_zero] at this
          exact (ResidueField.map φHat).injective (by simpa using this)
        rw [Polynomial.map_X]
        ext n; rcases n with _ | _ | n
        · simp [h0c]
        · simpa [hdeg] using hq_monic.coeff_natDegree.symm
        · rw [Polynomial.coeff_X]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
    · exact hQ₀_map
  let v' : Â' := (Q.map φHat).eval w_v
  have hres_v' : residue Â' v' = 0 := by
    dsimp only [v']
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : (residue Â').comp φHat = (ResidueField.map φHat).comp (residue Â) := by
      ext r; exact (ResidueField.map_residue φHat r).symm
    rw [hcomp, ← Polynomial.eval₂_map, hQ_map, ← Polynomial.eval_map, hq_eval0]
  have hsum_idx : ∀ (g : Fin 3 → Â'), ∑ i : Fin 3, g i = g idx₀ + g idx₁ + g 2 := fun g ↦ by
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]; ring
  have hrel_scaled : ∀ row : Fin 3,
      (if row = 0 then (1 : Â') else if row = 1 then x₁' else x₀') =
        w' idx₀ * (φHat (N row idx₀) + φHat (N row idx₁) * w_v + φHat (N row 2) * z') := by
    intro row
    rw [hx_rel row, hsum_idx]
    have hw1 : w' idx₁ = w' idx₀ * w_v := by
      dsimp only [w_v]; rw [← mul_assoc, Units.mul_inv_of_eq hw₀_unit.unit_spec, one_mul]
    have hw2 : w' 2 = w' idx₀ * z' := by
      dsimp only [z']; rw [← mul_assoc, Units.mul_inv_of_eq hw₀_unit.unit_spec, one_mul]
    rw [hw1, hw2]; ring
  let Δ : Â' := φHat (N 0 idx₀) + φHat (N 0 idx₁) * w_v + φHat (N 0 2) * z'
  have hΔ_inv : w' idx₀ * Δ = 1 := (hrel_scaled 0).symm
  have hΔ_unit : IsUnit Δ := isUnit_iff_exists_inv.mpr ⟨w' idx₀, mul_comm Δ _ ▸ hΔ_inv⟩
  have hΔ_x1 : Δ * x₁' = φHat (N 1 idx₀) + φHat (N 1 idx₁) * w_v + φHat (N 1 2) * z' := by
    have h1 := hrel_scaled 1; simp only [Fin.reduceEq, ↓reduceIte] at h1
    rw [h1, ← mul_assoc, mul_comm Δ, hΔ_inv, one_mul]
  have hΔ_x0 : Δ * x₀' = φHat (N 2 idx₀) + φHat (N 2 idx₁) * w_v + φHat (N 2 2) * z' := by
    have h2 := hrel_scaled 2; simp only [Fin.reduceEq, ↓reduceIte] at h2
    rw [h2, ← mul_assoc, mul_comm Δ, hΔ_inv, one_mul]
  have hres_gen : ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
      y = (h.map (ResidueField.map φHat)).eval (residue Â' w_v) := by
    let pΔ : Polynomial (ResidueField Â) :=
      Polynomial.C (residue Â (N 0 idx₀)) + Polynomial.C (residue Â (N 0 idx₁)) * Polynomial.X
    have hpΔ_val : (pΔ.map (ResidueField.map φHat)).eval (residue Â' w_v) = residue Â' Δ := by
      dsimp only [pΔ, Δ]
      have hz'0 : residue Â' z' = 0 :=
        (residue_eq_zero_iff _).mpr (Ideal.mul_mem_left _ _ hw2_mem)
      simp [ResidueField.map_residue, hz'0]
    have hΔ_res_ne : residue Â' Δ ≠ 0 := fun h0 ↦
      (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0) hΔ_unit
    have hnot_dvd : ¬ q ∣ pΔ := fun hd ↦ hΔ_res_ne (by
      obtain ⟨g, hg⟩ := hd
      rw [← hpΔ_val, hg, Polynomial.map_mul, Polynomial.eval_mul, hq_eval0, zero_mul])
    have hcop : IsCoprime q pΔ := hq_irr.coprime_iff_not_dvd.mpr hnot_dvd
    obtain ⟨_, b_c, hbez⟩ := hcop
    have hinv_val :
        (b_c.map (ResidueField.map φHat)).eval (residue Â' w_v) * residue Â' Δ = 1 := by
      have h1 := congrArg (fun p : Polynomial (ResidueField Â) ↦
        (p.map (ResidueField.map φHat)).eval (residue Â' w_v)) hbez
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hq_eval0, mul_zero, zero_add, hpΔ_val] at h1
      exact h1
    let px0 : Polynomial (ResidueField Â) :=
      b_c * (Polynomial.C (residue Â (N 2 idx₀)) +
        Polynomial.C (residue Â (N 2 idx₁)) * Polynomial.X)
    let px1 : Polynomial (ResidueField Â) :=
      b_c * (Polynomial.C (residue Â (N 1 idx₀)) +
        Polynomial.C (residue Â (N 1 idx₁)) * Polynomial.X)
    have hpx0 : residue Â' x₀' = (px0.map (ResidueField.map φHat)).eval (residue Â' w_v) := by
      apply mul_left_cancel₀ hΔ_res_ne
      have hz'0 : residue Â' z' = 0 :=
        (residue_eq_zero_iff _).mpr (Ideal.mul_mem_left _ _ hw2_mem)
      have hres0 : residue Â' Δ * residue Â' x₀' =
          residue Â' (φHat (N 2 idx₀)) + residue Â' (φHat (N 2 idx₁)) * residue Â' w_v := by
        rw [← (residue Â').map_mul, hΔ_x0, (residue Â').map_add, (residue Â').map_add,
          (residue Â').map_mul (φHat (N 2 idx₁)), (residue Â').map_mul (φHat (N 2 2)),
          hz'0, mul_zero, add_zero]
      rw [hres0]; dsimp only [px0]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        ResidueField.map_residue]
      rw [← mul_assoc, mul_comm (residue Â' Δ), hinv_val, one_mul]
    have hpx1 : residue Â' x₁' = (px1.map (ResidueField.map φHat)).eval (residue Â' w_v) := by
      apply mul_left_cancel₀ hΔ_res_ne
      have hz'0 : residue Â' z' = 0 :=
        (residue_eq_zero_iff _).mpr (Ideal.mul_mem_left _ _ hw2_mem)
      have hres1 : residue Â' Δ * residue Â' x₁' =
          residue Â' (φHat (N 1 idx₀)) + residue Â' (φHat (N 1 idx₁)) * residue Â' w_v := by
        rw [← (residue Â').map_mul, hΔ_x1, (residue Â').map_add, (residue Â').map_add,
          (residue Â').map_mul (φHat (N 1 idx₁)), (residue Â').map_mul (φHat (N 1 2)),
          hz'0, mul_zero, add_zero]
      rw [hres1]; dsimp only [px1]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        ResidueField.map_residue]
      rw [← mul_assoc, mul_comm (residue Â' Δ), hinv_val, one_mul]
    exact hpoly_of_pair (residue Â' w_v) px0 px1 hpx0 hpx1
  have hspan' : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â' := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
      · exact completeChain_localHom_le_comap φHat (hspan ▸ Ideal.subset_span (by
          rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))
      · exact (residue_eq_zero_iff _).mp hres_v'
      · exact Ideal.mul_mem_left _ _ hw2_mem
    · rw [hmax_eq, Ideal.map_le_iff_le_comap]
      intro b_B hb_P
      rw [Ideal.mem_comap]
      obtain ⟨P₂, hP₂⟩ := hb_lift b_B
      have he'_in : e' ∈ Ideal.span ({u', v', z'} : Set Â') :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
          (hspan_e'_u' ▸ Ideal.subset_span rfl)
      have hdiff_in : φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈
          Ideal.span ({u', v', z'} : Set Â') :=
        (Ideal.span_singleton_le_iff_mem _).mpr he'_in hP₂
      suffices hev_in :
          eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ Ideal.span ({u', v', z'} : Set Â') by
        have : φB_hat b_B = (φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂)) +
            eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) := by ring
        rw [this]; exact add_mem hdiff_in hev_in
      let D : ℕ := P₂.totalDegree
      let LΔ : Polynomial Â := Polynomial.C (N 0 idx₀) + Polynomial.C (N 0 idx₁) * Polynomial.X
      let Lx0 : Polynomial Â := Polynomial.C (N 2 idx₀) + Polynomial.C (N 2 idx₁) * Polynomial.X
      let Lx1 : Polynomial Â := Polynomial.C (N 1 idx₀) + Polynomial.C (N 1 idx₁) * Polynomial.X
      let H : Polynomial Â := ∑ s ∈ P₂.support,
        Polynomial.C (P₂.coeff s) * Lx0 ^ s 0 * Lx1 ^ s 1 * LΔ ^ (D - (s 0 + s 1))
      have hmod_z' : ∀ {a₁ a₂ b₁ b₂ : Â'}, a₁ - a₂ ∈ Ideal.span ({z'} : Set Â') →
          b₁ - b₂ ∈ Ideal.span ({z'} : Set Â') →
          a₁ * b₁ - a₂ * b₂ ∈ Ideal.span ({z'} : Set Â') := fun {a₁ a₂ b₁ b₂} ha hb ↦ by
        rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
        exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
      have hpow_z' : ∀ {a₁ a₂ : Â'} (k : ℕ), a₁ - a₂ ∈ Ideal.span ({z'} : Set Â') →
          a₁ ^ k - a₂ ^ k ∈ Ideal.span ({z'} : Set Â') := fun {a₁ a₂} k ha ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ]; exact hmod_z' ih ha
      have hΔ_mod : Δ - (LΔ.map φHat).eval w_v ∈ Ideal.span ({z'} : Set Â') := by
        dsimp only [Δ, LΔ]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, add_sub_cancel_left]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hx0_mod : Δ * x₀' - (Lx0.map φHat).eval w_v ∈ Ideal.span ({z'} : Set Â') := by
        rw [hΔ_x0]; dsimp only [Lx0]; simp only [Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hx1_mod : Δ * x₁' - (Lx1.map φHat).eval w_v ∈ Ideal.span ({z'} : Set Â') := by
        rw [hΔ_x1]; dsimp only [Lx1]; simp only [Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      have hclear_z' : Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) -
          (H.map φHat).eval w_v ∈ Ideal.span ({z'} : Set Â') := by
        have hP₂_ev : Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) =
            ∑ s ∈ P₂.support,
              Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat (monomial s (P₂.coeff s))) := by
          conv_lhs => rw [P₂.as_sum, map_sum, map_sum, Finset.mul_sum]
        rw [hP₂_ev]
        dsimp only [H]
        rw [Polynomial.map_sum, show Polynomial.eval w_v (∑ s ∈ P₂.support,
            Polynomial.map φHat (Polynomial.C (P₂.coeff s) * Lx0 ^ s 0 * Lx1 ^ s 1 *
              LΔ ^ (D - (s 0 + s 1)))) =
            ∑ s ∈ P₂.support, Polynomial.eval w_v (Polynomial.map φHat
              (Polynomial.C (P₂.coeff s) * Lx0 ^ s 0 * Lx1 ^ s 1 * LΔ ^ (D - (s 0 + s 1)))) from
          map_sum (Polynomial.evalRingHom w_v) _ _, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun s hs ↦ ?_
        have hs_le : s 0 + s 1 ≤ D := by
          have h1 := MvPolynomial.le_totalDegree hs
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
          exact h1
        rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C]
        have hlhs : Δ ^ D * (φHat (P₂.coeff s) * (x₀' ^ s 0 * x₁' ^ s 1)) =
            φHat (P₂.coeff s) * ((Δ * x₀') ^ s 0 * (Δ * x₁') ^ s 1 * Δ ^ (D - (s 0 + s 1))) := by
          rw [mul_pow, mul_pow]
          have hpow : Δ ^ s 0 * Δ ^ s 1 * Δ ^ (D - (s 0 + s 1)) = Δ ^ D := by
            rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hs_le]
          linear_combination φHat (P₂.coeff s) * x₀' ^ s 0 * x₁' ^ s 1 * hpow.symm
        rw [hlhs, mul_assoc (φHat (P₂.coeff s)), mul_assoc (φHat (P₂.coeff s)), ← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        rw [mul_assoc, mul_assoc]
        exact hmod_z' (hpow_z' (s 0) hx0_mod)
          (hmod_z' (hpow_z' (s 1) hx1_mod) (hpow_z' (D - (s 0 + s 1)) hΔ_mod))
      have hH_eval0 :
          ((H.map (residue Â)).map (ResidueField.map φHat)).eval (residue Â' w_v) = 0 := by
        have h1 : residue Â' ((H.map φHat).eval w_v) =
            ((H.map (residue Â)).map (ResidueField.map φHat)).eval (residue Â' w_v) := by
          rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂,
            Polynomial.eval₂_map]
          exact congrArg (fun f ↦ Polynomial.eval₂ f (residue Â' w_v) H)
            (RingHom.ext fun r ↦ (ResidueField.map_residue φHat r).symm)
        rw [← h1, residue_eq_zero_iff]
        have hb_m : φB_hat b_B ∈ maximalIdeal Â' := hmax_eq ▸ Ideal.mem_map_of_mem φB_hat hb_P
        have hz'_m : z' ∈ maximalIdeal Â' := Ideal.mul_mem_left _ _ hw2_mem
        have hev_m : eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ maximalIdeal Â' := by
          have := sub_mem hb_m ((Ideal.span_singleton_le_iff_mem _).mpr he'_m hP₂)
          rwa [sub_sub_cancel] at this
        have := sub_mem (Ideal.mul_mem_left _ (Δ ^ D) hev_m)
          ((Ideal.span_singleton_le_iff_mem _).mpr hz'_m hclear_z')
        rwa [sub_sub_cancel] at this
      have hdvd : Q.map (residue Â) ∣ H.map (residue Â) := hQ_map.symm ▸ hq_dvd _ hH_eval0
      obtain ⟨G, R, hH_eq, hR_m⟩ := poly_div_mod_maxIdeal hdvd
      have hH_in : (H.map φHat).eval w_v ∈ Ideal.span ({u', v', z'} : Set Â') := by
        rw [hH_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul]
        refine add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [v']))) ?_
        exact eval_poly_mem_ideal_of_coeffs_mem φHat fun n ↦
          (Ideal.span_singleton_le_iff_mem _).mpr he'_in
            (hφHat_m_le (Ideal.mem_map_of_mem φHat (hR_m n)))
      have hΔD_in : Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈
          Ideal.span ({u', v', z'} : Set Â') := by
        have : Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) =
            (Δ ^ D * eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) - (H.map φHat).eval w_v) +
            (H.map φHat).eval w_v := by ring
        rw [this]
        exact add_mem
          (Ideal.span_mono (by intro t ht; simp_all) hclear_z') hH_in
      have hΔD_u : IsUnit (Δ ^ D) := hΔ_unit.pow D
      have hfin := Ideal.mul_mem_left _ (↑hΔD_u.unit⁻¹ : Â') hΔD_in
      rwa [← mul_assoc, Units.inv_mul_of_eq hΔD_u.unit_spec, one_mul] at hfin
  refine ⟨u', v', w_v, z', hspan', U, Q, hU_unit, hQ_monic, hQ_map ▸ hq_irr,
    rfl, hφHat_1, hφHat_z, rfl, hφHatF', hspan_e'_u', hres_gen, fun hw_m ↦ ?_⟩
  have hQX : Q = Polynomial.X := by dsimp only [Q]; simp [hw_m]
  refine ⟨hQX, by simp [v', hQX], fun y ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hres_gen y
  have hr0 : residue Â' w_v = 0 := (residue_eq_zero_iff _).mpr hw_m
  refine ⟨h.coeff 0, ?_⟩
  rw [hr0, Polynomial.eval_map, Polynomial.eval₂_at_zero]

/-- Helper 3 for `complete_pointBlowup_chart_dim1`: if a field extension `f : k →+* k'` is
generated as a `k`-algebra by a single element `t'`, then every element `y : k'` has a monic
irreducible minimal polynomial over `k`. -/
private lemma exists_minpoly_of_single_gen {k k' : Type u} [Field k] [Field k']
    (f : k →+* k') (hgen : ∃ t' : k', ∀ y : k', ∃ h : Polynomial k, y = (h.map f).eval t') :
    ∀ y : k', ∃ q : Polynomial k, q.Monic ∧ Irreducible q ∧
      (q.map f).eval y = 0 ∧ ∀ h : Polynomial k, (h.map f).eval y = 0 → q ∣ h := by
  classical
  let _ : Algebra k k' := f.toAlgebra
  have haeval_eq : ∀ (x : k') (h : Polynomial k), Polynomial.aeval x h = (h.map f).eval x :=
    fun x h ↦ by rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  obtain ⟨t', ht'_gen⟩ := hgen
  have ht'_int : _root_.IsIntegral k t' := by
    let ev_t : Polynomial k →+* k' := (Polynomial.evalRingHom t').comp (Polynomial.mapRingHom f)
    have hev_surj : Function.Surjective ev_t := fun y ↦ by
      obtain ⟨h, hh⟩ := ht'_gen y; exact ⟨h, hh.symm⟩
    have hker_ne : RingHom.ker ev_t ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective ev_t := (RingHom.injective_iff_ker_eq_bot _).mpr hbot
      have hX0 : ev_t Polynomial.X ≠ 0 := fun h0 ↦
        Polynomial.X_ne_zero (hinj (by rw [h0, map_zero]))
      obtain ⟨g, hg⟩ := hev_surj (ev_t Polynomial.X)⁻¹
      have hmul : Polynomial.X * g = 1 := hinj (by
        rw [map_mul, hg, mul_inv_cancel₀ hX0, map_one])
      have hdeg := congrArg Polynomial.natDegree hmul
      have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hmul
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg0, Polynomial.natDegree_X,
        Polynomial.natDegree_one] at hdeg
      omega
    obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨Polynomial.C p₀.leadingCoeff⁻¹ * p₀, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne)
    · have h0 : ev_t p₀ = 0 := hp₀_mem
      rw [← Polynomial.aeval_def, map_mul, haeval_eq t' p₀,
        show (p₀.map f).eval t' = ev_t p₀ from rfl, h0, mul_zero]
  have hfin : Module.Finite k k' := by
    have htop : Algebra.adjoin k ({t'} : Set k') = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨h, rfl⟩ := ht'_gen y
      rw [← haeval_eq]; exact Polynomial.aeval_mem_adjoin_singleton _ _
    have hfin_adj : Module.Finite k (Algebra.adjoin k ({t'} : Set k')) :=
      Algebra.finite_adjoin_simple_of_isIntegral ht'_int
    exact Module.Finite.of_surjective (Subalgebra.val _).toLinearMap
      (fun y ↦ ⟨(⟨y, by rw [htop]; trivial⟩ : Algebra.adjoin k ({t'} : Set k')), rfl⟩)
  intro y
  have hy_int : _root_.IsIntegral k y := Algebra.IsIntegral.isIntegral y
  refine ⟨minpoly k y, minpoly.monic hy_int, minpoly.irreducible hy_int, ?_, ?_⟩
  · rw [← haeval_eq]; exact minpoly.aeval k y
  · intro h hh; exact minpoly.dvd k y ((haeval_eq y h).trans hh)

/-- **Complete-ring point blowup chart (`dim Dir = 1`)**:
lifts a 3D point blowup `φ : A →+* A'` to either a `u`-chart step (Row 3 when `w' ∈ 𝔪'`,
Row 5 otherwise) or an untranslated `v`-chart step (Row 4) on any regular parameter system
`(u, v, z)` of `Â` with `initialForm F = C c * X 2 ^ m` (`c ≠ 0`). -/
theorem complete_pointBlowup_chart_dim1
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (_ : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    {eF : AdicCompletion (maximalIdeal A) A} {eF' : AdicCompletion (maximalIdeal A') A'}
    (heF : IsUnit eF) (heF' : IsUnit eF')
    {u v z : AdicCompletion (maximalIdeal A) A}
    (hspan : Ideal.span ({u, v, z} : Set _) = maximalIdeal (AdicCompletion (maximalIdeal A) A))
    {c : ResidueField (AdicCompletion (maximalIdeal A) A)} (hc0 : c ≠ 0)
    (hinit :
      have hF_m : eF * algebraMap A (AdicCompletion (maximalIdeal A) A) f ∈
          maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ m := by
        refine Ideal.mul_mem_left _ _ ?_
        rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ (hord ▸ mem_maximalIdeal_pow_ordMax hf0)
      initialForm (by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim]) hspan m hF_m =
        C c * X 2 ^ m) :
    let Â := AdicCompletion (maximalIdeal A) A
    let Â' := AdicCompletion (maximalIdeal A') A'
    let φHat : Â →+* Â' := completeChainAdicMap φ
    let F : Â := eF * algebraMap A Â f
    let F' : Â' := eF' * algebraMap A' Â' f'
    have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
    (∃ (u' v' w' z' : Â') (_ : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â')
      (U : Â') (Q : Polynomial Â),
      IsUnit U ∧ Q.Monic ∧ Irreducible (Q.map (residue Â)) ∧
      φHat u = u' ∧ φHat v = u' * w' ∧ φHat z = u' * z' ∧ v' = (Q.map φHat).eval w' ∧
      φHat F = U * u' ^ m * F' ∧
      Ideal.span ({φHat (algebraMap A Â a)} : Set Â') = Ideal.span {u'} ∧
      (∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (ResidueField.map φHat)).eval (residue Â' w')) ∧
      (w' ∈ maximalIdeal Â' →
        Q = Polynomial.X ∧ v' = w' ∧ Function.Surjective (ResidueField.map φHat))) ∨
    (∃ (u' v' z' : Â') (_ : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â')
      (U : Â'),
      IsUnit U ∧
      φHat u = v' * u' ∧ φHat v = v' ∧ φHat z = v' * z' ∧
      φHat F = U * v' ^ m * F' ∧
      Ideal.span ({φHat (algebraMap A Â a)} : Set Â') = Ideal.span {v'} ∧
      Function.Surjective (ResidueField.map φHat)) := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  let Â' := AdicCompletion (maximalIdeal A') A'
  let ι : A →+* Â := algebraMap A Â
  let ι' : A' →+* Â' := algebraMap A' Â'
  let φHat : Â →+* Â' := completeChainAdicMap φ
  have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
  have hdim_hat : ringKrullDim Â = 3 := by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim]
  let F : Â := eF * ι f
  let F' : Â' := eF' * ι' f'
  have hF_m : F ∈ maximalIdeal Â ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hord ▸ mem_maximalIdeal_pow_ordMax hf0)
  have hF'_m : F' ∈ maximalIdeal Â' ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0)
  obtain ⟨b, c_p, hspan_a⟩ := extend_regParam_dim_three hdim ha_m ha_2
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  let φB_hat : B →+* Â' := ι'.comp φB
  have hφ_comp_B : ∀ r : A, φ r = φB (algebraMap A B r) := fun r ↦ by rw [hφ_eq]; rfl
  have hb_m : b ∈ maximalIdeal A := hspan_a ▸ Ideal.subset_span (by simp)
  have hc_m : c_p ∈ maximalIdeal A := hspan_a ▸ Ideal.subset_span (by simp)
  let x₀_B : B := ⟨divBy c_p a, Ideal.divBy_mem_affineBlowup hc_m⟩
  let x₁_B : B := ⟨divBy b a, Ideal.divBy_mem_affineBlowup hb_m⟩
  let x₀' : Â' := φB_hat x₀_B
  let x₁' : Â' := φB_hat x₁_B
  let e' : Â' := φHat (ι a)
  have he'_eq : e' = ι' (φ a) := completeChainAdicMap_of φ a
  have hφc_x0 : φ c_p = φ a * φB x₀_B := by
    rw [hφ_comp_B c_p, hφ_comp_B a, ← φB.map_mul]
    congr 1; exact Subtype.ext (algebraMap_mul_divBy c_p a).symm
  have hφb_x1 : φ b = φ a * φB x₁_B := by
    rw [hφ_comp_B b, hφ_comp_B a, ← φB.map_mul]
    congr 1; exact Subtype.ext (algebraMap_mul_divBy b a).symm
  have hφHatc : φHat (ι c_p) = e' * x₀' := by
    rw [completeChainAdicMap_of, hφc_x0, map_mul, he'_eq]; rfl
  have hφHatb : φHat (ι b) = e' * x₁' := by
    rw [completeChainAdicMap_of, hφb_x1, map_mul, he'_eq]; rfl
  have he'0 : e' ≠ 0 := by
    intro h0
    have hφa0 : φ a = 0 :=
      AdicCompletion.of_injective (maximalIdeal A') A' (by rw [map_zero]; exact he'_eq ▸ h0)
    rw [hφa0, zero_pow (by omega), mul_zero, zero_mul] at hf_eq
    have ha0 : a ≠ 0 := fun h ↦ ha_2 (h ▸ Ideal.zero_mem _)
    have _ : IsDomain (Localization.Away a) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
    have _ : IsDomain B := inferInstance
    have hφ_inj : Function.Injective φ := by
      rw [hφ_eq]
      exact e.injective.comp ((IsLocalization.injective (Localization.AtPrime P)
        P.primeCompl_le_nonZeroDivisors).comp fun x y hxy ↦
        IsLocalization.injective (Localization.Away a)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
          (congrArg Subtype.val hxy))
    exact hf0 (hφ_inj (by rw [hf_eq, map_zero]))
  have hspan_a_hat : Ideal.span ({ι a, ι b, ι c_p} : Set Â) = maximalIdeal Â := by
    have hmap : (maximalIdeal A).map ι = (Ideal.span ({a, b, c_p} : Set A)).map ι :=
      congrArg (Ideal.map ι) hspan_a.symm
    rw [AdicCompletion.maximalIdeal_eq_map, hmap, Ideal.map_span]; simp [ι]
  obtain ⟨M, N, hM, hN, hMN, _⟩ :=
    exists_param_transition_matrices hdim_hat hspan_a_hat hspan
  let w' : Fin 3 → Â' := fun i ↦
    φHat (M i 0) + φHat (M i 1) * x₁' + φHat (M i 2) * x₀'
  have hφHat_param : ∀ i : Fin 3, φHat (paramTuple u v z i) = e' * w' i := fun i ↦ by
    rw [hM i, Fin.sum_univ_three, map_add, map_add, map_mul, map_mul, map_mul]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two, hφHatb, hφHatc]
    dsimp only [e', w']; ring
  have hF_rel : φHat F = (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * e' ^ m * F' := by
    dsimp only [F, F']
    rw [map_mul, completeChainAdicMap_of, hf_eq, map_mul, map_mul, map_pow, he'_eq]
    calc φHat eF * (ι' u_f * ι' (φ a) ^ m * ι' f')
        = φHat eF * ι' u_f * (↑heF'.unit⁻¹ * eF') * ι' (φ a) ^ m * ι' f' := by
          rw [Units.inv_mul_of_eq heF'.unit_spec, mul_one]; ring
      _ = φHat eF * ι' u_f * ↑heF'.unit⁻¹ * ι' (φ a) ^ m * (eF' * ι' f') := by ring
  have hU0_unit : IsUnit (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) :=
    ((heF.map φHat).mul (hu_f.map ι')).mul heF'.unit⁻¹.isUnit
  have hφHat_m_le : (maximalIdeal Â).map φHat ≤ Ideal.span ({e'} : Set Â') := by
    rw [← hspan_a_hat, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
    · exact Ideal.subset_span rfl
    · rw [hφHatb]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [hφHatc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  -- Step 1: `w' 2 ∈ maximalIdeal Â'` from `initialForm F = C c * X 2 ^ m`!
  have hw2_mem : w' 2 ∈ maximalIdeal Â' := by
    let c_lift : Â := residueSection Â c
    have hc_lift_unit : IsUnit c_lift := by
      by_contra hnu
      have h0 := (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu)
      rw [residue_residueSection] at h0; exact hc0 h0
    let P_S : MvPolynomial (Fin 3) Â := C c_lift * X 2 ^ m
    have hPS_hom : P_S.IsHomogeneous m := by
      simpa using (isHomogeneous_C (Fin 3) c_lift).mul ((isHomogeneous_X Â (2 : Fin 3)).pow m)
    have hPS_map : MvPolynomial.map (residue Â) P_S = initialForm hdim_hat hspan m hF_m := by
      rw [hinit]; simp [P_S, c_lift, residue_residueSection]
    have hsub := sub_eval_lift_mem_pow_succ hdim_hat hspan hF_m hPS_hom hPS_map
    have hφ_sub : φHat (F - c_lift * z ^ m) ∈ Ideal.span ({e'} : Set Â') ^ (m + 1) := by
      have hev : eval (paramTuple u v z) P_S = c_lift * z ^ m := by simp [P_S]
      rw [← hev]
      exact pow_le_pow_left' hφHat_m_le (m + 1)
        (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φHat hsub)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hφ_sub
    obtain ⟨r_e, hr_e⟩ := hφ_sub
    have hcancel :
        (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' - φHat c_lift * w' 2 ^ m = e' * r_e := by
      apply mul_left_cancel₀ (pow_ne_zero m he'0)
      have h1 : e' ^ m * ((φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' - φHat c_lift * w' 2 ^ m) =
          φHat (F - c_lift * z ^ m) := by
        rw [map_sub, hF_rel, map_mul, map_pow, show φHat z = e' * w' 2 from hφHat_param 2, mul_pow]
        ring
      rw [h1, hr_e, pow_succ]; ring
    have he'_m : e' ∈ maximalIdeal Â' :=
      completeChain_localHom_le_comap φHat (hspan_a_hat ▸ Ideal.subset_span (by simp))
    have hF'1 : (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' ∈ maximalIdeal Â' :=
      Ideal.mul_mem_left _ _ (Ideal.pow_le_self (by omega) hF'_m)
    have hprod_m : φHat c_lift * w' 2 ^ m ∈ maximalIdeal Â' := by
      have : φHat c_lift * w' 2 ^ m =
          (φHat eF * ι' u_f * (↑heF'.unit⁻¹ : Â')) * F' - e' * r_e := by linear_combination -hcancel
      rw [this]; exact sub_mem hF'1 (Ideal.mul_mem_right _ _ he'_m)
    have hpow_m : w' 2 ^ m ∈ maximalIdeal Â' := by
      have hcu : IsUnit (φHat c_lift) := hc_lift_unit.map φHat
      have h1 := Ideal.mul_mem_left _ (↑hcu.unit⁻¹ : Â') hprod_m
      rwa [← mul_assoc, Units.inv_mul_of_eq hcu.unit_spec, one_mul] at h1
    exact (Ideal.IsPrime.mem_of_pow_mem (Ideal.IsMaximal.isPrime inferInstance) m hpow_m)
  -- Step 2: Express `1, x₁', x₀'` via `N` and `w'`, and prove `ResidueField Â'` is generated by
  -- `{res x₀', res x₁'}` and finite-dimensional over `ResidueField Â`.
  have hx_rel : ∀ idx : Fin 3,
      (if idx = 0 then (1 : Â') else if idx = 1 then x₁' else x₀') =
        ∑ i : Fin 3, φHat (N idx i) * w' i := fun idx ↦ by
    apply mul_left_cancel₀ he'0
    have hmul : e' * (if idx = 0 then (1 : Â') else if idx = 1 then x₁' else x₀') =
        φHat (paramTuple (ι a) (ι b) (ι c_p) idx) := by
      fin_cases idx
      · simp [e']
      · simp [hφHatb]
      · simp [hφHatc]
    rw [hmul, hN idx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hφHat_param i]; ring
  obtain ⟨hmax_eq, hb_lift, hpoly_of_pair⟩ :
      (maximalIdeal Â' = P.map φB_hat) ∧
      (∀ b_B : B, ∃ P₂ : MvPolynomial (Fin 2) Â,
        φB_hat b_B - eval ![x₀', x₁'] (MvPolynomial.map φHat P₂) ∈ Ideal.span ({e'} : Set Â')) ∧
      (∀ (t' : ResidueField Â') (p₀ p₁ : Polynomial (ResidueField Â)),
        residue Â' x₀' = (p₀.map (ResidueField.map φHat)).eval t' →
        residue Â' x₁' = (p₁.map (ResidueField.map φHat)).eval t' →
        ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
          y = (h.map (ResidueField.map φHat)).eval t') :=
    pointBlowup_dim1_residue_lift hdim hspan_a e φ hφ_eq
  have hres_single_gen : ∃ t' : ResidueField Â',
      ∀ y : ResidueField Â', ∃ h : Polynomial (ResidueField Â),
        y = (h.map (ResidueField.map φHat)).eval t' := by
    have hlin_rel : ResidueField.map φHat (residue Â (M 2 0)) +
        ResidueField.map φHat (residue Â (M 2 1)) * residue Â' x₁' +
        ResidueField.map φHat (residue Â (M 2 2)) * residue Â' x₀' = 0 := by
      have h0 : residue Â' (w' 2) = 0 := (residue_eq_zero_iff _).mpr hw2_mem
      dsimp only [w'] at h0
      rw [map_add, map_add, map_mul, map_mul, ← ResidueField.map_residue φHat,
        ← ResidueField.map_residue φHat, ← ResidueField.map_residue φHat] at h0
      exact h0
    have hrow2_nz : residue Â (M 2 1) ≠ 0 ∨ residue Â (M 2 2) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have h00 : ResidueField.map φHat (residue Â (M 2 0)) = 0 := by
        rw [hboth.1, hboth.2, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hlin_rel
        exact hlin_rel
      have hm20 : residue Â (M 2 0) = 0 := (ResidueField.map φHat).injective (by simpa using h00)
      have h1 := congrArg (fun T : Matrix (Fin 3) (Fin 3) (ResidueField Â) ↦ T 2 2) hMN
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h1
      simp only [Matrix.map_apply, hm20, hboth.1, hboth.2, zero_mul, add_zero] at h1
      exact zero_ne_one h1
    rcases hrow2_nz with h21 | h22
    · refine ⟨residue Â' x₀', hpoly_of_pair (residue Â' x₀') Polynomial.X
        (Polynomial.C (-(residue Â (M 2 1))⁻¹ * residue Â (M 2 0)) +
          Polynomial.C (-(residue Â (M 2 1))⁻¹ * residue Â (M 2 2)) * Polynomial.X)
        (by simp) ?_⟩
      have h21' : ResidueField.map φHat (residue Â (M 2 1)) ≠ 0 := by rw [map_ne_zero]; exact h21
      have hinv : ResidueField.map φHat (residue Â (M 2 1))⁻¹ =
          (ResidueField.map φHat (residue Â (M 2 1)))⁻¹ := map_inv₀ _ _
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, map_mul, map_neg, hinv]
      apply mul_left_cancel₀ h21'
      linear_combination hlin_rel + (ResidueField.map φHat (residue Â (M 2 0)) +
        ResidueField.map φHat (residue Â (M 2 2)) * residue Â' x₀') * mul_inv_cancel₀ h21'
    · refine ⟨residue Â' x₁', hpoly_of_pair (residue Â' x₁')
        (Polynomial.C (-(residue Â (M 2 2))⁻¹ * residue Â (M 2 0)) +
          Polynomial.C (-(residue Â (M 2 2))⁻¹ * residue Â (M 2 1)) * Polynomial.X)
        Polynomial.X ?_ (by simp)⟩
      have h22' : ResidueField.map φHat (residue Â (M 2 2)) ≠ 0 := by rw [map_ne_zero]; exact h22
      have hinv : ResidueField.map φHat (residue Â (M 2 2))⁻¹ =
          (ResidueField.map φHat (residue Â (M 2 2)))⁻¹ := map_inv₀ _ _
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, map_mul, map_neg, hinv]
      apply mul_left_cancel₀ h22'
      linear_combination hlin_rel + (ResidueField.map φHat (residue Â (M 2 0)) +
        ResidueField.map φHat (residue Â (M 2 1)) * residue Â' x₁') * mul_inv_cancel₀ h22'
  -- Step 3: Every `y : ResidueField Â'` is integral over `ResidueField Â`!
  have hres_integral := exists_minpoly_of_single_gen (ResidueField.map φHat) hres_single_gen
  have he'_m : e' ∈ maximalIdeal Â' :=
    completeChain_localHom_le_comap φHat (hspan_a_hat ▸ Ideal.subset_span (by simp))
  -- Step 4 & 5: `w' 0` or `w' 1` is a unit; dispatch to `pointBlowup_dim1_chart_builder`!
  have hchart_builder := pointBlowup_dim1_chart_builder φHat φB_hat hmax_eq hspan hU0_unit he'_m
    hF_rel hφHat_m_le hφHat_param hw2_mem hx_rel hb_lift hpoly_of_pair hres_integral
  by_cases hw0 : IsUnit (w' 0)
  · left
    exact hchart_builder 0 1 (Or.inl ⟨rfl, rfl⟩) hw0
  · right
    have hw0_m : w' 0 ∈ maximalIdeal Â' := (mem_maximalIdeal _).mpr hw0
    have hw1 : IsUnit (w' 1) := by
      by_contra hnu
      have hw1_m : w' 1 ∈ maximalIdeal Â' := (mem_maximalIdeal _).mpr hnu
      have hrel0 := hx_rel 0; simp only [↓reduceIte, Fin.sum_univ_three] at hrel0
      have h1m : (1 : Â') ∈ maximalIdeal Â' := by
        rw [hrel0]
        exact add_mem (add_mem (Ideal.mul_mem_left _ _ hw0_m) (Ideal.mul_mem_left _ _ hw1_m))
          (Ideal.mul_mem_left _ _ hw2_mem)
      exact (mem_maximalIdeal _).mp h1m isUnit_one
    obtain ⟨v', u'₁, w_u, z', hspan₁', U, Q, hU, _, _, hφv, hφu, hφz, _, hφF, he_v, _, hw_case⟩ :=
      hchart_builder 1 0 (Or.inr ⟨rfl, rfl⟩) hw1
    have hwu_eq : w' 1 * w_u = w' 0 := mul_left_cancel₀ he'0 (by
      have h1 : φHat u = v' * w_u := hφu
      have h2 : φHat u = e' * w' 0 := hφHat_param 0
      have h3 : v' = e' * w' 1 := hφv.symm.trans (hφHat_param 1)
      rw [h3, mul_assoc] at h1
      exact h1.symm.trans h2)
    have hwu_m : w_u ∈ maximalIdeal Â' := by
      have h1 := Ideal.mul_mem_left _ (↑hw1.unit⁻¹ : Â') (hwu_eq.symm ▸ hw0_m)
      rwa [← mul_assoc, Units.inv_mul_of_eq hw1.unit_spec, one_mul] at h1
    obtain ⟨_, hu'_eq, hsurj⟩ := hw_case hwu_m
    have hspan_rot : Ideal.span ({w_u, v', z'} : Set Â') = maximalIdeal Â' := by
      rw [← hu'_eq, Set.insert_comm]; exact hspan₁'
    exact ⟨w_u, v', z', hspan_rot, U, hU, hφu, hφv, hφz, hφF, he_v, hsurj⟩

end CompleteDimOneCharts

end AlgebraicGeometry
