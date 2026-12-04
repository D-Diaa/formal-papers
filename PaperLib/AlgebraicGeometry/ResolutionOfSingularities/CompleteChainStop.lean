/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteDimTwo
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteChainTail

/-!
# Termination of Infinite 3D Equimultiple Blowup Chains

This module combines the `dim Dir = 3` exclusions (`CompleteChainChart`), the `dim Dir = 2`
point-blowup chain termination (`CompleteDimTwo`), the `dim Dir = 1` complete chart
classifiers (`CompleteDimOne`), and the stalling degree-1 tail eliminator
(`CompleteChainTail`) to prove:

- `no_infinite_dim3_equimultiple_chain`: there is no infinite 3D active equimultiple blowup
  chain of constant multiplicity `m ≥ 2` with infinitely many point blowups, no formal
  equimultiple curves at point blowups, and exceptional containment at curve blowups.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

section DimThreeTermination

/-- Helper: `1 ≤ dim Dir(in_m(f)) ≤ 3` whenever `f ∈ 𝔪^m \ 𝔪^{m+1}` and `m ≥ 1`. -/
private lemma finrank_directrix_initialForm_bounds {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) {f : S} (hf : f ∈ maximalIdeal S ^ m)
    (hf_not : f ∉ maximalIdeal S ^ (m + 1)) :
    1 ≤ Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) ∧
    Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) ≤ 3 := by
  have hle3 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) ≤ 3 := by
    have h1 := Submodule.finrank_le (directrix (initialForm hdim hspan m hf))
    simpa [Module.finrank_fin_fun] using h1
  have hne0 : Module.finrank (ResidueField S) (directrix (initialForm hdim hspan m hf)) ≠ 0 := by
    intro h0
    have hbot : directrix (initialForm hdim hspan m hf) = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem := (mem_adjoin_linForm_iff (initialForm hdim hspan m hf)
      (⊥ : Submodule (ResidueField S) (Fin 3 → ResidueField S))).mpr (hbot ▸ le_rfl)
    have hle_bot : Algebra.adjoin (ResidueField S)
        (lipLinF '' ((⊥ : Submodule (ResidueField S) (Fin 3 → ResidueField S)) : Set _)) ≤
        (⊥ : Subalgebra (ResidueField S) (MvPolynomial (Fin 3) (ResidueField S))) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨L, hL, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hL
      have hL0 : lipLinF L = 0 := by
        change ∑ i : Fin 3, C (L i) * X i = 0; simp [hL]
      rw [hL0]; exact Subalgebra.zero_mem _
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hle_bot hmem)
    have hhom := initialForm_isHomogeneous hdim hspan m hf
    have ha0 : a = 0 := by
      by_contra ha_ne
      have hnz : (initialForm hdim hspan m hf).coeff 0 ≠ 0 := by
        rw [← ha, algebraMap_eq, coeff_C]; simpa using ha_ne
      have h0eq : (0 : Fin 3 →₀ ℕ).degree = m := hhom hnz
      simp at h0eq; omega
    have hinit0 : initialForm hdim hspan m hf = 0 := by rw [← ha, ha0, map_zero]
    exact hf_not ((initialForm_eq_zero_iff hdim hspan m hf).mp hinit0)
  exact ⟨by omega, hle3⟩

/-- Helper: every 3D regular local ring has a 3-element regular system of parameters. -/
private lemma exists_regParam_three {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) :
    ∃ u v z : S, Ideal.span ({u, v, z} : Set S) = maximalIdeal S := by
  classical
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal S).fg_of_isNoetherianRing
  obtain ⟨u, v, z, _, _, _, rfl⟩ :=
    Finset.card_eq_three.mp (hcard.trans (spanFinrank_maximalIdeal_eq_three hdim))
  exact ⟨u, v, z, by simpa using hspan⟩

/-- Step 1–2 of `no_infinite_dim3_equimultiple_chain`: every ring in the chain has `τ = 1`. -/
private lemma tau_eq_one_of_dim3_chain {m : ℕ} (hm : 2 ≤ m)
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (hdim : ∀ n, ringKrullDim (A n) = 3)
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (f : ∀ n, A n)
    (hf : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
    (hprime : ∀ n, Prime (f n))
    (hE : ∀ n, ∃ E : Derivation ℤ (A n) (A n), E (f n) ∉ Ideal.span {f n})
    (hN1 : ∀ n (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
      TauCeti.Ring.IsN1 (A n ⧸ p))
    (isPt : ℕ → Prop)
    (hnoAlgCurve : ∀ n, isPt n → ∀ (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
      algebraMap (A n) (Localization.AtPrime p) (f n) ∉
        (p.map (algebraMap (A n) (Localization.AtPrime p))) ^ m)
    (excNext : ∀ n, A (n + 1))
    (hpt_step : ∀ n, isPt n →
      ∃ (a : A n), a ∈ maximalIdeal (A n) ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
        let B := (maximalIdeal (A n)).affineBlowup a (Localization.Away a)
        ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
          P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
          algebraMap (A n) B a ∈ P ∧
          ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
            IsUnit u ∧
            φ n = e.toRingHom.comp
              ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
            φ n (f n) = u * φ n a ^ m * f (n + 1) ∧
            excNext n = φ n a)
    (hcurve_step : ∀ n, ¬ isPt n →
      ∃ (p : Ideal (A n)) (_ : p.IsPrime),
        ringKrullDim (A n ⧸ p) = 1 ∧
        (∃ u v z : A n, Ideal.span ({u, v, z} : Set (A n)) = maximalIdeal (A n) ∧
          p = Ideal.span ({u, z} : Set (A n))) ∧
        f n ∈ p ^ m ∧
        (∀ exc₀ : A n, (match n with | 0 => none | k + 1 => some (excNext k)) = some exc₀ →
          exc₀ ∈ p) ∧
        ∃ (a : A n), a ∈ p ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
          let B := p.affineBlowup a (Localization.Away a)
          ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
            P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
            algebraMap (A n) B a ∈ P ∧
            ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
              IsUnit u ∧
              φ n = e.toRingHom.comp
                ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
              φ n (f n) = u * φ n a ^ m * f (n + 1) ∧
              excNext n = φ n a)
    (u₀ v₀ z₀ : ∀ n, A n)
    (hsp₀ : ∀ n, Ideal.span ({u₀ n, v₀ n, z₀ n} : Set (A n)) = maximalIdeal (A n))
    (hfm : ∀ n, f n ∈ maximalIdeal (A n) ^ m) :
    ∀ n, Module.finrank (ResidueField (A n))
      (directrix (initialForm (hdim n) (hsp₀ n) m (hfm n))) = 1 := by
  classical
  have hm1 : 1 ≤ m := by omega
  let tau : ℕ → ℕ := fun n ↦
    Module.finrank (ResidueField (A n)) (directrix (initialForm (hdim n) (hsp₀ n) m (hfm n)))
  have htau_12 : ∀ n, tau n = 1 ∨ tau n = 2 := fun n ↦ by
    have hbd := finrank_directrix_initialForm_bounds (hdim n) (hsp₀ n) hm1 (hfm n)
      ((ordMax_eq_iff (hf n).1 m).mp (hf n).2).2
    have hne3 : tau n ≠ 3 := by
      intro h3
      by_cases hpt : isPt n
      · obtain ⟨a, ha_m, ha_2, P, _, hPmax, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq, _⟩ :=
          hpt_step n hpt
        have _ : P.IsMaximal := hPmax
        exact pointBlowup_not_finrank_directrix_eq_three (hdim n) (hsp₀ n) hm1
          (hf n).1 (hf (n + 1)).1 (hf n).2 (hf (n + 1)).2 ha_m ha_2 hP_over e hu_f (φ n) hφ_eq
          hf_eq h3
      · obtain ⟨p, _, hdim_p, ⟨up, vp, zp, hsp_p, rfl⟩, hf_p, _, a, ha_p, ha_2, _, _, _, _, _,
          _, _, _, _, _, _⟩ := hcurve_step n hpt
        have hsp_rot : Ideal.span ({up, zp, vp} : Set (A n)) = maximalIdeal (A n) := by
          rw [← hsp_p]; congr 1; ext t; simp; tauto
        obtain ⟨hreg_q, _, _⟩ := quotient_pair_regular_dvr (hdim n) hsp_rot
        exact curveBlowup_not_finrank_directrix_eq_three (hdim n) (hsp₀ n) hdim_p ha_p ha_2
          (hfm n) hf_p h3
    change 1 ≤ tau n ∧ tau n ≤ 3 at hbd
    omega
  have htau_2_step : ∀ n, tau n = 2 → isPt n ∧ tau (n + 1) = 2 := by
    intro n h2
    have hpt : isPt n := by
      by_contra hnot
      obtain ⟨p, _, hdim_p, ⟨up, vp, zp, hsp_p, rfl⟩, hf_p, _, a, ha_p, ha_2, P, _, hPmax,
        hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq, _⟩ := hcurve_step n hnot
      have hsp_rot : Ideal.span ({up, zp, vp} : Set (A n)) = maximalIdeal (A n) := by
        rw [← hsp_p]; congr 1; ext t; simp; tauto
      obtain ⟨hreg_q, _, _⟩ := quotient_pair_regular_dvr (hdim n) hsp_rot
      have _ : P.IsMaximal := hPmax
      exact curveBlowup_not_finrank_directrix_eq_two (hdim n) (hdim (n + 1)) (hsp₀ n) hdim_p hm1
        (hf n).1 hf_p (hf n).2 (hf (n + 1)).2 ha_p ha_2 hP_over e hu_f (φ n) hφ_eq hf_eq h2
    refine ⟨hpt, ?_⟩
    obtain ⟨a, ha_m, ha_2, P, _, hPmax, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq, _⟩ :=
      hpt_step n hpt
    have _ : P.IsMaximal := hPmax
    obtain ⟨u, v, z, hsp, hdir_sp⟩ := exists_aligned_params_of_finrank_eq_two (hdim n) (hsp₀ n)
      (hfm n) h2
    have hp1 : Pi.single (1 : Fin 3) (1 : ResidueField (A n)) = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    have hp2 : Pi.single (2 : Fin 3) (1 : ResidueField (A n)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hp1, hp2] at hdir_sp
    have hnot3' : ∀ {x' y' w' : A (n + 1)}
        (hsp' : Ideal.span {x', y', w'} = maximalIdeal (A (n + 1))),
        Module.finrank (ResidueField (A (n + 1)))
          (directrix (initialForm (hdim (n + 1)) hsp' m (hfm (n + 1)))) ≠ 3 := fun hsp' h3 ↦ by
      rw [finrank_directrix_initialForm_eq_of_span_eq (hdim (n + 1)) hsp' (hsp₀ (n + 1))
        (hfm (n + 1))] at h3
      change tau (n + 1) = 3 at h3
      rcases htau_12 (n + 1) with h1 | h2' <;> omega
    obtain ⟨_, u', v', z', hsp', _, _, _, _, _, _, _, _, hdir_sp'⟩ :=
      pointBlowup_dim2_aligned_step (hdim n) (hdim (n + 1)) hsp hm1 (hf n).1 (hf (n + 1)).1
        (hf n).2 (hf (n + 1)).2 ha_m ha_2 hP_over e hu_f (φ n) hφ_eq hf_eq hdir_sp
        (fun hsp' ↦ hnot3' hsp')
    dsimp only [tau]
    rw [finrank_directrix_initialForm_eq_of_span_eq (hdim (n + 1)) (hsp₀ (n + 1)) hsp'
      (hfm (n + 1)), hdir_sp']
    let e₁ : Fin 3 → ResidueField (A (n + 1)) := ![0, 1, 0]
    let e₂ : Fin 3 → ResidueField (A (n + 1)) := ![0, 0, 1]
    have hli : LinearIndependent (ResidueField (A (n + 1))) ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h1 : g 0 * 1 + g 1 * 0 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 1
      have h2' : g 0 * 0 + g 1 * 1 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 2
      fin_cases i
      · simpa using h1
      · simpa using h2'
    have hsp_eq : Submodule.span (ResidueField (A (n + 1))) ({e₁, e₂} : Set _) =
        Submodule.span (ResidueField (A (n + 1))) (Set.range ![e₁, e₂]) := by
      congr 1; ext t; simp; tauto
    rw [hsp_eq, finrank_span_eq_card hli]; simp
  intro n
  rcases htau_12 n with h1 | h2
  · exact h1
  · exfalso
    have hall2 : ∀ k, isPt (n + k) ∧ tau (n + k) = 2 := fun k ↦ by
      induction k with
      | zero => exact ⟨(htau_2_step n h2).1, h2⟩
      | succ k ih =>
        have hst := htau_2_step (n + k) ih.2
        exact ⟨(htau_2_step (n + (k + 1)) (by simpa [Nat.add_assoc] using hst.2)).1,
          by simpa [Nat.add_assoc] using hst.2⟩
    exact no_infinite_dim2_point_chain (fun k ↦ A (n + k)) (fun k ↦ hdim (n + k))
      (fun k ↦ φ (n + k)) (fun k ↦ f (n + k)) hm (fun k ↦ hf (n + k)) (hprime n) (hE n) (hN1 n)
      (hnoAlgCurve n (hall2 0).1)
      (fun hsp ↦ by
        rw [finrank_directrix_initialForm_eq_of_span_eq (hdim (n + 0)) hsp (hsp₀ (n + 0))
          (hfm (n + 0))]
        exact h2)
      fun k ↦ by
        obtain ⟨a, ha_m, ha_2, P, hPp, hPmax, hP_over, haP, e, u_f, hu_f, hφ_eq, hf_eq, _⟩ :=
          hpt_step (n + k) (hall2 k).1
        exact ⟨a, ha_m, ha_2, P, hPp, hPmax, hP_over, haP, e, u_f, hu_f, hφ_eq, hf_eq⟩

/-- Identification of an equimultiple curve containing a regular coordinate `x₀`:
for `F ∈ 𝔪^m` Hironaka-prepared in `(x₀, y₀, z)` with `in_m(F) = c · X₂^m` (`c ≠ 0`, `m ≥ 2`),
any regular curve ideal `q = ⟨up, zp⟩ · Â` containing `x₀` with `F ∈ q^m` equals `⟨x₀, z⟩`. -/
private lemma curve_ideal_eq_span_exc_z {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {m : ℕ} (hm : 2 ≤ m)
    {up vp zp : A} (hsp_p : Ideal.span ({up, vp, zp} : Set A) = maximalIdeal A)
    {x₀ y₀ z F : AdicCompletion (maximalIdeal A) A}
    (hdim_hat : ringKrullDim (AdicCompletion (maximalIdeal A) A) = 3)
    (hsp_xy : Ideal.span ({x₀, y₀, z} : Set (AdicCompletion (maximalIdeal A) A)) =
      maximalIdeal (AdicCompletion (maximalIdeal A) A))
    (hFm : F ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ m)
    {c_coeff : ResidueField (AdicCompletion (maximalIdeal A) A)} (hc_ne : c_coeff ≠ 0)
    (hinit_xy : initialForm hdim_hat hsp_xy m hFm = C c_coeff * X 2 ^ m)
    (hprep_xy : IsHironakaPrepared hdim_hat hsp_xy F m)
    (hx₀_in : x₀ ∈ (Ideal.span ({up, zp} : Set A)).map (algebraMap A _))
    (hF_in_p : F ∈ ((Ideal.span ({up, zp} : Set A)).map (algebraMap A _)) ^ m) :
    (Ideal.span ({up, zp} : Set A)).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
      Ideal.span ({x₀, z} : Set (AdicCompletion (maximalIdeal A) A)) := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  let ι : A →+* Â := algebraMap A Â
  have hm1 : 1 ≤ m := by omega
  have hsp_rot : Ideal.span ({up, zp, vp} : Set A) = maximalIdeal A := by
    rw [← hsp_p]; congr 1; ext t; simp; tauto
  have hspan_p_hat : Ideal.span ({ι up, ι zp} : Set Â) = (Ideal.span ({up, zp} : Set A)).map ι := by
    rw [Ideal.map_span]; simp [ι]
  have hsp_hat_p : Ideal.span ({ι up, ι zp, ι vp} : Set Â) = maximalIdeal Â := by
    have hmap : (maximalIdeal A).map ι = (Ideal.span ({up, zp, vp} : Set A)).map ι :=
      congrArg (Ideal.map ι) hsp_rot.symm
    rw [AdicCompletion.maximalIdeal_eq_map, hmap, Ideal.map_span]; simp [ι]
  obtain ⟨hreg_hat, hv_bar_ne, hgen_hat⟩ := quotient_pair_regular_dvr hdim_hat hsp_hat_p
  have hpr_hat : (Ideal.span ({ι up, ι zp} : Set Â)).IsPrime := by
    have _ : IsRegularLocalRing (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â)) := hreg_hat
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hdim_q_hat : ringKrullDim (Â ⧸ (Ideal.span ({up, zp} : Set A)).map ι) = 1 := by
    rw [← hspan_p_hat]
    have _ : IsRegularLocalRing (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â)) := hreg_hat
    have hle1 : (maximalIdeal (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â))).spanFinrank ≤ 1 := by
      rw [← hgen_hat]
      simpa using Submodule.spanFinrank_span_le_ncard_of_finite
        (R := Â ⧸ Ideal.span ({ι up, ι zp} : Set Â)) (Set.finite_singleton _)
    have hne0 : (maximalIdeal (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â))).spanFinrank ≠ 0 := by
      intro h0
      obtain ⟨s, hcard, hsp_s⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
        (maximalIdeal (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â))).fg_of_isNoetherianRing
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
      have hbot : maximalIdeal (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â)) = ⊥ := by
        simpa [hs0] using hsp_s.symm
      exact hv_bar_ne (Ideal.mem_bot.mp (hbot ▸ hgen_hat ▸ Ideal.subset_span rfl))
    have heq1 : (maximalIdeal (Â ⧸ Ideal.span ({ι up, ι zp} : Set Â))).spanFinrank = 1 := by omega
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, heq1]; rfl
  have _ : ((Ideal.span ({up, zp} : Set A)).map ι).IsPrime := hspan_p_hat ▸ hpr_hat
  have _ : IsRegularLocalRing (Â ⧸ (Ideal.span ({up, zp} : Set A)).map ι) := hspan_p_hat ▸ hreg_hat
  obtain ⟨z₁, hp₁, hsp_z1⟩ := exists_param_pair_of_regular_curve hdim_hat hsp_xy hdim_q_hat
    hx₀_in hm1 hFm hc_ne hinit_xy hF_in_p
  rw [hp₁]
  exact span_uz_eq_of_isHironakaPrepared_mem_pow hdim_hat hsp_xy hsp_z1 hm1
    hFm hc_ne hinit_xy hprep_xy (hp₁ ▸ hF_in_p)

/-- Helper: swap `u` and `v` in `initialForm (u, v, z) F = C c * X 2 ^ m`. -/
private lemma initialForm_X2_swap_uv {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} {F : S} (hFm : F ∈ maximalIdeal S ^ m)
    {c : ResidueField S} (hinit : initialForm hdim hspan m hFm = C c * X 2 ^ m) :
    initialForm hdim (span_swap_uv hspan) m hFm = C c * X 2 ^ m := by
  let c_lift : S := residueSection S c
  let P_s : MvPolynomial (Fin 3) S := C c_lift * X 2 ^ m
  have hP_hom : P_s.IsHomogeneous m := by
    simpa using MvPolynomial.IsHomogeneous.mul (isHomogeneous_C (Fin 3) c_lift)
      ((isHomogeneous_X S (2 : Fin 3)).pow m)
  have hP_map : MvPolynomial.map (residue S) P_s = C c * X 2 ^ m := by
    simp [P_s, c_lift, residue_residueSection]
  have hsub := sub_eval_lift_mem_pow_succ hdim hspan hFm hP_hom (hP_map.trans hinit.symm)
  rw [← hP_map]
  exact initialForm_eq_of_sub_eval_mem hdim (span_swap_uv hspan) hFm hP_hom
    (by simpa [P_s] using hsub)

/-- Step 3a: one `τ = 1` point blowup transition on complete Hironaka-prepared states. -/
private lemma dim1_point_transition {m : ℕ} (hm : 2 ≤ m)
    {A A' : Type u} [CommRing A] [CommRing A'] [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3) (hdim' : ringKrullDim A' = 3)
    (φ : A →+* A') [IsLocalHom φ] {f : A} {f' : A'}
    (hf : f ≠ 0 ∧ ordMax f = m) (hf' : f' ≠ 0 ∧ ordMax f' = m)
    (hpow' : ∀ w : AdicCompletion (maximalIdeal A') A',
      Prime w → ¬ w ^ m ∣ AdicCompletion.of (maximalIdeal A') A' f')
    (hnoFormalCurve : ∀ (q : Ideal (AdicCompletion (maximalIdeal A) A)) [q.IsPrime], q.height = 2 →
      AdicCompletion.of (maximalIdeal A) A f ∉ q ^ m)
    (htau_hat' : ∀ {u' v' z' eF' : AdicCompletion (maximalIdeal A') A'}
      (hsp' : Ideal.span ({u', v', z'} : Set _) = maximalIdeal _)
      (_ : IsUnit eF')
      (hFm' : eF' * algebraMap A' (AdicCompletion (maximalIdeal A') A') f' ∈ maximalIdeal _ ^ m),
      Module.finrank (ResidueField (AdicCompletion (maximalIdeal A') A'))
        (directrix (initialForm (by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim']) hsp' m
          hFm')) = 1)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))} [P.IsPrime] [P.IsMaximal]
    (hP_over : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    {u v z eF : AdicCompletion (maximalIdeal A) A}
    (hdim_hat : ringKrullDim (AdicCompletion (maximalIdeal A) A) = 3)
    (hdim_hat' : ringKrullDim (AdicCompletion (maximalIdeal A') A') = 3)
    (hsp : Ideal.span ({u, v, z} : Set _) = maximalIdeal _)
    (hFm : eF * algebraMap A _ f ∈ maximalIdeal _ ^ m) (heF : IsUnit eF)
    {c_coeff : ResidueField (AdicCompletion (maximalIdeal A) A)} (hc_ne : c_coeff ≠ 0)
    (hinit : initialForm hdim_hat hsp m hFm = C c_coeff * X 2 ^ m)
    (hprep : IsHironakaPrepared hdim_hat hsp (eF * algebraMap A _ f) m)
    (hne : (polyhedronPoints hdim_hat hsp (eF * algebraMap A _ f) m).Nonempty) :
    ∃ (u' v' z'' U : AdicCompletion (maximalIdeal A') A')
      (c' : ResidueField (AdicCompletion (maximalIdeal A') A')) (excU : Bool)
      (hsp'' : Ideal.span ({u', v', z''} : Set _) = maximalIdeal _)
      (hFm' : U * algebraMap A' _ f' ∈ maximalIdeal _ ^ m)
      (_ : IsUnit U) (hc' : c' ≠ 0)
      (hinit'' : initialForm hdim_hat' hsp'' m hFm' = C c' * X 2 ^ m)
      (hprep'' : IsHironakaPrepared hdim_hat' hsp'' (U * algebraMap A' _ f') m)
      (hne'' : (polyhedronPoints hdim_hat' hsp'' (U * algebraMap A' _ f') m).Nonempty),
      Ideal.span ({algebraMap A' (AdicCompletion (maximalIdeal A') A') (φ a)} : Set _) =
        Ideal.span ({if excU then u' else v'} : Set _) ∧
      ∃ hst : FullPolyhedronStep (by omega : 1 ≤ m)
        { ring := AdicCompletion (maximalIdeal A) A, hdim := hdim_hat,
          u := u, v := v, z := z, hspan := hsp, f := eF * algebraMap A _ f, hf_m := hFm,
          hreg := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat hsp hFm hc_ne hinit,
          hprep := hprep, hne := hne, initCoeff := c_coeff, hinit := hinit }
        { ring := AdicCompletion (maximalIdeal A') A', hdim := hdim_hat',
          u := u', v := v', z := z'', hspan := hsp'', f := U * algebraMap A' _ f', hf_m := hFm',
          hreg := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat' hsp'' hFm' hc' hinit'',
          hprep := hprep'', hne := hne'', initCoeff := c', hinit := hinit'' },
        hst.isPoint := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  let Â' := AdicCompletion (maximalIdeal A') A'
  let ι : A →+* Â := algebraMap A Â
  let ι' : A' →+* Â' := algebraMap A' Â'
  let φHat : Â →+* Â' := completeChainAdicMap φ
  have hm1 : 1 ≤ m := by omega
  have hfm' : f' ∈ maximalIdeal A' ^ m := hf'.2 ▸ mem_maximalIdeal_pow_ordMax hf'.1
  have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
  have hleft_lt1 : leftmostA hdim_hat hsp (eF * ι f) m < 1 := by
    obtain ⟨hpr, hht⟩ := isPrime_and_height_span_pair hdim_hat (span_swap_uv hsp)
    have _ : (Ideal.span ({u, z} : Set Â)).IsPrime := hpr
    refine leftmostA_lt_one_of_notMem_span_pow hdim_hat hsp fun hmem ↦
      hnoFormalCurve (Ideal.span ({u, z} : Set Â)) hht ?_
    have h1 := Ideal.mul_mem_left _ (↑heF.unit⁻¹ : Â) hmem
    rwa [← mul_assoc, Units.inv_mul_of_eq heF.unit_spec, one_mul] at h1
  have hbot_lt1 : bottomB hdim_hat hsp (eF * ι f) m < 1 := by
    obtain ⟨hpr, hht⟩ := isPrime_and_height_span_pair hdim_hat hsp
    have _ : (Ideal.span ({v, z} : Set Â)).IsPrime := hpr
    refine bottomB_lt_one_of_notMem_span_pow hdim_hat hsp fun hmem ↦
      hnoFormalCurve (Ideal.span ({v, z} : Set Â)) hht ?_
    have h1 := Ideal.mul_mem_left _ (↑heF.unit⁻¹ : Â) hmem
    rwa [← mul_assoc, Units.inv_mul_of_eq heF.unit_spec, one_mul] at h1
  have hchart := complete_pointBlowup_chart_dim1 hdim hm1 hf.1 hf'.1 hf.2 hf'.2 ha_m ha_2
    hP_over e hu_f φ hφ_eq hf_eq heF isUnit_one hsp hc_ne hinit
  rcases hchart with
    ⟨u', v', w', z', hsp', U, Q, hU, hQ_monic, hq_irr, hφu, hφv, hφz, hv'_eq, hφF,
      hspan_exc, hres_gen, hw_case⟩ |
    ⟨u', v', z', hsp', U, hU, hφu, hφv, hφz, hφF, hspan_exc, hsurj⟩
  · have hFm' : U * ι' f' ∈ maximalIdeal Â' ^ m := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hfm'
    have hφF' : φHat (eF * ι f) = u' ^ m * (U * ι' f') := by rw [hφF]; ring
    have hreg' : taylorCoeff hdim_hat' hsp' (U * ι' f') (Finsupp.single 2 m) ≠ 0 :=
      translate_taylorCoeff_zpow_ne_zero hdim_hat hdim_hat' hsp hsp' φHat
        hφu hφv hφz hFm hFm' hφF' hc_ne hinit
    obtain ⟨z'', hsp'', _, _, hsub_Δ, _, hδ_ne, hprep'', _⟩ :=
      exists_hironakaPrepared hdim_hat' hsp' hm hFm'
        (not_prime_pow_dvd_unit_mul hU hpow') (N₀ := 0) (fun _ _ ↦ Nat.zero_le _)
    have hreg'' : taylorCoeff hdim_hat' hsp'' (U * ι' f') (Finsupp.single 2 m) ≠ 0 :=
      taylorCoeff_zpow_ne_zero_of_param_change hdim_hat' hsp' hsp'' hFm' hreg'
    have hdir1' := htau_hat' hsp'' hU hFm'
    obtain ⟨c', hc', hinit''⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
      hdim_hat' hsp'' hm1 hFm' hreg'' hdir1' hprep''.1
    have hne'' := nonempty_polyhedronPoints_of_deltaInv_ne_top hdim_hat' hsp'' hδ_ne
    have hexc' : Ideal.span ({ι' (φ a)} : Set Â') = Ideal.span ({u'} : Set Â') := by
      rw [← completeChainAdicMap_of φ a]; exact hspan_exc
    refine ⟨u', v', z'', U, c', true, hsp'', hFm', hU, hc', hinit'', hprep'', hne'', hexc', ?_⟩
    by_cases hwm : w' ∈ maximalIdeal Â'
    · obtain ⟨_, hv'w, hsurj⟩ := hw_case hwm
      have hφv' : φHat v = u' * v' := by rw [hφv, hv'w]
      exact ⟨FullPolyhedronStep.pointU _ _ φHat inferInstance hsurj z' hsp'
        hφu hφv' hφz hφF' hbot_lt1 hsub_Δ, trivial⟩
    · exact ⟨FullPolyhedronStep.pointUTranslate _ _ φHat inferInstance z' w' hsp' (fun y ↦ by
        obtain ⟨h, hy⟩ := hres_gen y; exact ⟨h, hy.symm⟩) Q hQ_monic hq_irr
        hφu hφv hφz hv'_eq hφF' hleft_lt1 hsub_Δ, trivial⟩
  · have hFm' : U * ι' f' ∈ maximalIdeal Â' ^ m := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hfm'
    have hφF' : φHat (eF * ι f) = v' ^ m * (U * ι' f') := by rw [hφF]; ring
    have hreg' : taylorCoeff hdim_hat' hsp' (U * ι' f') (Finsupp.single 2 m) ≠ 0 := by
      have hinit_sw := initialForm_X2_swap_uv hdim_hat hsp hFm hinit
      have h2 := translate_taylorCoeff_zpow_ne_zero hdim_hat hdim_hat'
        (span_swap_uv hsp) (span_swap_uv hsp') φHat hφv hφu hφz hFm hFm' hφF' hc_ne hinit_sw
      exact taylorCoeff_zpow_ne_zero_swap_uv hdim_hat' hsp' hFm' h2
    obtain ⟨z'', hsp'', _, _, hsub_Δ, _, hδ_ne, hprep'', _⟩ :=
      exists_hironakaPrepared hdim_hat' hsp' hm hFm'
        (not_prime_pow_dvd_unit_mul hU hpow') (N₀ := 0) (fun _ _ ↦ Nat.zero_le _)
    have hreg'' : taylorCoeff hdim_hat' hsp'' (U * ι' f') (Finsupp.single 2 m) ≠ 0 :=
      taylorCoeff_zpow_ne_zero_of_param_change hdim_hat' hsp' hsp'' hFm' hreg'
    have hdir1' := htau_hat' hsp'' hU hFm'
    obtain ⟨c', hc', hinit''⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
      hdim_hat' hsp'' hm1 hFm' hreg'' hdir1' hprep''.1
    have hne'' := nonempty_polyhedronPoints_of_deltaInv_ne_top hdim_hat' hsp'' hδ_ne
    have hexc' : Ideal.span ({ι' (φ a)} : Set Â') = Ideal.span ({v'} : Set Â') := by
      rw [← completeChainAdicMap_of φ a]; exact hspan_exc
    exact ⟨u', v', z'', U, c', false, hsp'', hFm', hU, hc', hinit'', hprep'', hne'', hexc',
      FullPolyhedronStep.pointV _ _ φHat inferInstance hsurj z' hsp'
        hφu hφv hφz hφF' hleft_lt1 hsub_Δ, trivial⟩

/-- Step 3b: one `τ = 1` curve blowup transition on complete Hironaka-prepared states. -/
private lemma dim1_curve_transition {m : ℕ} (hm : 2 ≤ m)
    {A A' : Type u} [CommRing A] [CommRing A'] [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3) (hdim' : ringKrullDim A' = 3)
    (φ : A →+* A') [IsLocalHom φ] {f : A} {f' : A'}
    (hf : f ≠ 0 ∧ ordMax f = m) (hf' : f' ≠ 0 ∧ ordMax f' = m)
    (htau_hat' : ∀ {u' v' z' eF' : AdicCompletion (maximalIdeal A') A'}
      (hsp' : Ideal.span ({u', v', z'} : Set _) = maximalIdeal _)
      (_ : IsUnit eF')
      (hFm' : eF' * algebraMap A' (AdicCompletion (maximalIdeal A') A') f' ∈ maximalIdeal _ ^ m),
      Module.finrank (ResidueField (AdicCompletion (maximalIdeal A') A'))
        (directrix (initialForm (by rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim']) hsp' m
          hFm')) = 1)
    {up vp zp : A} (hsp_p : Ideal.span ({up, vp, zp} : Set A) = maximalIdeal A)
    [(Ideal.span ({up, zp} : Set A)).IsPrime]
    (hdim_p : ringKrullDim (A ⧸ Ideal.span ({up, zp} : Set A)) = 1)
    (hf_p : f ∈ Ideal.span ({up, zp} : Set A) ^ m)
    {exc₀ : A} (hexc_p : exc₀ ∈ Ideal.span ({up, zp} : Set A))
    {a : A} (ha_p : a ∈ Ideal.span ({up, zp} : Set A)) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((Ideal.span ({up, zp} : Set A)).affineBlowup a (Localization.Away a))}
    [P.IsPrime] [P.IsMaximal]
    (hP_over : P.comap (algebraMap A
      ((Ideal.span ({up, zp} : Set A)).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((Ideal.span ({up, zp} : Set A)).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((Ideal.span ({up, zp} : Set A)).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    {u v z eF : AdicCompletion (maximalIdeal A) A}
    (hdim_hat : ringKrullDim (AdicCompletion (maximalIdeal A) A) = 3)
    (hdim_hat' : ringKrullDim (AdicCompletion (maximalIdeal A') A') = 3)
    (hsp : Ideal.span ({u, v, z} : Set _) = maximalIdeal _)
    (hFm : eF * algebraMap A _ f ∈ maximalIdeal _ ^ m) (heF : IsUnit eF)
    {c_coeff : ResidueField (AdicCompletion (maximalIdeal A) A)} (hc_ne : c_coeff ≠ 0)
    (hinit : initialForm hdim_hat hsp m hFm = C c_coeff * X 2 ^ m)
    (hprep : IsHironakaPrepared hdim_hat hsp (eF * algebraMap A _ f) m)
    (hne : (polyhedronPoints hdim_hat hsp (eF * algebraMap A _ f) m).Nonempty)
    {excOnU : Bool}
    (hexc : Ideal.span ({algebraMap A (AdicCompletion (maximalIdeal A) A) exc₀} : Set _) =
      Ideal.span ({if excOnU then u else v} : Set _)) :
    ∃ (u' v' z' U : AdicCompletion (maximalIdeal A') A')
      (c' : ResidueField (AdicCompletion (maximalIdeal A') A')) (excU' : Bool)
      (hsp' : Ideal.span ({u', v', z'} : Set _) = maximalIdeal _)
      (hFm' : U * algebraMap A' _ f' ∈ maximalIdeal _ ^ m)
      (_ : IsUnit U) (hc' : c' ≠ 0)
      (hinit' : initialForm hdim_hat' hsp' m hFm' = C c' * X 2 ^ m)
      (hprep' : IsHironakaPrepared hdim_hat' hsp' (U * algebraMap A' _ f') m)
      (hne' : (polyhedronPoints hdim_hat' hsp' (U * algebraMap A' _ f') m).Nonempty),
      Ideal.span ({algebraMap A' (AdicCompletion (maximalIdeal A') A') (φ a)} : Set _) =
        Ideal.span ({if excU' then u' else v'} : Set _) ∧
      ∃ hst : FullPolyhedronStep (by omega : 1 ≤ m)
        { ring := AdicCompletion (maximalIdeal A) A, hdim := hdim_hat,
          u := u, v := v, z := z, hspan := hsp, f := eF * algebraMap A _ f, hf_m := hFm,
          hreg := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat hsp hFm hc_ne hinit,
          hprep := hprep, hne := hne, initCoeff := c_coeff, hinit := hinit }
        { ring := AdicCompletion (maximalIdeal A') A', hdim := hdim_hat',
          u := u', v := v', z := z', hspan := hsp', f := U * algebraMap A' _ f', hf_m := hFm',
          hreg := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat' hsp' hFm' hc' hinit',
          hprep := hprep', hne := hne', initCoeff := c', hinit := hinit' },
        ¬ hst.isPoint := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  let Â' := AdicCompletion (maximalIdeal A') A'
  let ι : A →+* Â := algebraMap A Â
  let ι' : A' →+* Â' := algebraMap A' Â'
  let φHat : Â →+* Â' := completeChainAdicMap φ
  have hm1 : 1 ≤ m := by omega
  have hfm' : f' ∈ maximalIdeal A' ^ m := hf'.2 ▸ mem_maximalIdeal_pow_ordMax hf'.1
  have _ : IsLocalHom φHat := completeChainAdicMap_isLocalHom φ
  have hsp_rot : Ideal.span ({up, zp, vp} : Set A) = maximalIdeal A := by
    rw [← hsp_p]; congr 1; ext t; simp; tauto
  obtain ⟨hreg_q, _, _⟩ := quotient_pair_regular_dvr hdim hsp_rot
  have hexc_hat_in : ι exc₀ ∈ (Ideal.span ({up, zp} : Set A)).map ι :=
    Ideal.mem_map_of_mem _ hexc_p
  have hF_in_p : eF * ι f ∈ ((Ideal.span ({up, zp} : Set A)).map ι) ^ m := by
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hf_p
  cases excOnU
  · have hv_in : v ∈ (Ideal.span ({up, zp} : Set A)).map ι :=
      (Ideal.span_singleton_le_iff_mem _).mpr hexc_hat_in
        (by simpa using hexc ▸ Ideal.subset_span rfl)
    have hinit_sw := initialForm_X2_swap_uv hdim_hat hsp hFm hinit
    have hprep_sw : IsHironakaPrepared hdim_hat (span_swap_uv hsp) (eF * ι f) m :=
      (isHironakaPrepared_swap_uv hdim_hat hsp (eF * ι f) m).mpr hprep
    have hp_eq := curve_ideal_eq_span_exc_z hm hsp_p hdim_hat (span_swap_uv hsp) hFm hc_ne
      hinit_sw hprep_sw hv_in hF_in_p
    obtain ⟨v', u', z', hsp_sw', U, hU, hφv, hφu, hφz, hφF, hspan_exc, hsurj⟩ :=
      complete_curveBlowup_chart_dim1 hdim hdim_p hm1 hf.1 hf'.1 hf_p hf.2 hf'.2 ha_p ha_2
        hP_over e hu_f φ hφ_eq hf_eq heF isUnit_one (span_swap_uv hsp) hp_eq hc_ne hinit_sw
    have hsp' : Ideal.span ({u', v', z'} : Set Â') = maximalIdeal Â' := span_swap_uv hsp_sw'
    have hFm' : U * ι' f' ∈ maximalIdeal Â' ^ m := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hfm'
    have hφF' : φHat (eF * ι f) = v' ^ m * (U * ι' f') := by rw [hφF]; ring
    have hperm_vz : eF * ι f ∈ Ideal.span ({v, z} : Set Â) ^ m := hp_eq ▸ hF_in_p
    have hprep' := curveBlowup_v_isHironakaPrepared hdim_hat hdim_hat' hsp hsp' φHat hsurj
      hφu hφv hφz hperm_vz hφF' hprep
    have hne_sw := (nonempty_polyhedronPoints_swap_uv hdim_hat hsp (eF * ι f) m).mpr hne
    have hne_sw' := curveBlowup_u_nonempty_polyhedronPoints hdim_hat hdim_hat'
      (span_swap_uv hsp) hsp_sw' φHat hφv hφu hφz hperm_vz hφF' hne_sw
    have hne' := (nonempty_polyhedronPoints_swap_uv hdim_hat' hsp' (U * ι' f') m).mp hne_sw'
    have hreg_sw := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat (span_swap_uv hsp) hFm
      hc_ne hinit_sw
    have hreg_sw' := curveBlowup_u_taylorCoeff_zpow_ne_zero hdim_hat hdim_hat'
      (span_swap_uv hsp) hsp_sw' φHat hφv hφu hφz hperm_vz hFm' hφF' hreg_sw
    have hreg' := taylorCoeff_zpow_ne_zero_swap_uv hdim_hat' hsp' hFm' hreg_sw'
    have hdir1' := htau_hat' hsp' hU hFm'
    obtain ⟨c', hc', hinit'⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
      hdim_hat' hsp' hm1 hFm' hreg' hdir1' hprep'.1
    have hexc' : Ideal.span ({ι' (φ a)} : Set Â') = Ideal.span ({v'} : Set Â') := by
      rw [← completeChainAdicMap_of φ a]; exact hspan_exc
    exact ⟨u', v', z', U, c', false, hsp', hFm', hU, hc', hinit', hprep', hne', hexc',
      FullPolyhedronStep.curveV _ _ φHat inferInstance hsurj hφu hφv hφz hperm_vz hφF',
      fun h ↦ h⟩
  · have hu_in : u ∈ (Ideal.span ({up, zp} : Set A)).map ι :=
      (Ideal.span_singleton_le_iff_mem _).mpr hexc_hat_in
        (by simpa using hexc ▸ Ideal.subset_span rfl)
    have hp_eq := curve_ideal_eq_span_exc_z hm hsp_p hdim_hat hsp hFm hc_ne
      hinit hprep hu_in hF_in_p
    obtain ⟨u', v', z', hsp', U, hU, hφu, hφv, hφz, hφF, hspan_exc, hsurj⟩ :=
      complete_curveBlowup_chart_dim1 hdim hdim_p hm1 hf.1 hf'.1 hf_p hf.2 hf'.2 ha_p ha_2
        hP_over e hu_f φ hφ_eq hf_eq heF isUnit_one hsp hp_eq hc_ne hinit
    have hFm' : U * ι' f' ∈ maximalIdeal Â' ^ m := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hfm'
    have hφF' : φHat (eF * ι f) = u' ^ m * (U * ι' f') := by rw [hφF]; ring
    have hperm_uz : eF * ι f ∈ Ideal.span ({u, z} : Set Â) ^ m := hp_eq ▸ hF_in_p
    have hprep' := curveBlowup_u_isHironakaPrepared hdim_hat hdim_hat' hsp hsp' φHat hsurj
      hφu hφv hφz hperm_uz hφF' hprep
    have hne' := curveBlowup_u_nonempty_polyhedronPoints hdim_hat hdim_hat'
      hsp hsp' φHat hφu hφv hφz hperm_uz hφF' hne
    have hreg := taylorCoeff_zpow_ne_zero_of_initialForm hdim_hat hsp hFm hc_ne hinit
    have hreg' := curveBlowup_u_taylorCoeff_zpow_ne_zero hdim_hat hdim_hat'
      hsp hsp' φHat hφu hφv hφz hperm_uz hFm' hφF' hreg
    have hdir1' := htau_hat' hsp' hU hFm'
    obtain ⟨c', hc', hinit'⟩ := initialForm_eq_X2_of_finrank_one_of_not_diagSolv
      hdim_hat' hsp' hm1 hFm' hreg' hdir1' hprep'.1
    have hexc' : Ideal.span ({ι' (φ a)} : Set Â') = Ideal.span ({u'} : Set Â') := by
      rw [← completeChainAdicMap_of φ a]; exact hspan_exc
    exact ⟨u', v', z', U, c', true, hsp', hFm', hU, hc', hinit', hprep', hne', hexc',
      FullPolyhedronStep.curveU _ _ φHat inferInstance hsurj hφu hφv hφz hperm_uz hφF',
      fun h ↦ h⟩

/-- **No Infinite 3D Equimultiple Blowup Chain (`m ≥ 2`)**:
there is no infinite sequence of 3D regular local rings `(A n, f n)` connected by active point
and regular-curve equimultiple blowups of constant multiplicity `m ≥ 2`, with infinitely many
point blowups, no prime `m`-th power dividing `ι(f n)` in `Â n`, no height-2 equimultiple
curve (algebraic or formal) at point blowups, and exceptional containment at curve blowups. -/
theorem no_infinite_dim3_equimultiple_chain {m : ℕ} (hm : 2 ≤ m)
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (hdim : ∀ n, ringKrullDim (A n) = 3)
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (f : ∀ n, A n)
    (hf : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
    (hprime : ∀ n, Prime (f n))
    (hE : ∀ n, ∃ E : Derivation ℤ (A n) (A n), E (f n) ∉ Ideal.span {f n})
    (hN1 : ∀ n (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
      TauCeti.Ring.IsN1 (A n ⧸ p))
    (hpow : ∀ n (w : AdicCompletion (maximalIdeal (A n)) (A n)),
      Prime w → ¬ w ^ m ∣ AdicCompletion.of (maximalIdeal (A n)) (A n) (f n))
    (isPt : ℕ → Prop)
    (hpt0 : isPt 0)
    (hinf_pt : ∀ N : ℕ, ∃ n ≥ N, isPt n)
    (hnoAlgCurve : ∀ n, isPt n → ∀ (p : Ideal (A n)) [p.IsPrime], ringKrullDim (A n ⧸ p) = 1 →
      algebraMap (A n) (Localization.AtPrime p) (f n) ∉
        (p.map (algebraMap (A n) (Localization.AtPrime p))) ^ m)
    (hnoFormalCurve : ∀ n, isPt n →
      ∀ (q : Ideal (AdicCompletion (maximalIdeal (A n)) (A n))) [q.IsPrime], q.height = 2 →
      AdicCompletion.of (maximalIdeal (A n)) (A n) (f n) ∉ q ^ m)
    (excNext : ∀ n, A (n + 1))
    (hpt_step : ∀ n, isPt n →
      ∃ (a : A n), a ∈ maximalIdeal (A n) ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
        let B := (maximalIdeal (A n)).affineBlowup a (Localization.Away a)
        ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
          P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
          algebraMap (A n) B a ∈ P ∧
          ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
            IsUnit u ∧
            φ n = e.toRingHom.comp
              ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
            φ n (f n) = u * φ n a ^ m * f (n + 1) ∧
            excNext n = φ n a)
    (hcurve_step : ∀ n, ¬ isPt n →
      ∃ (p : Ideal (A n)) (_ : p.IsPrime),
        ringKrullDim (A n ⧸ p) = 1 ∧
        (∃ u v z : A n, Ideal.span ({u, v, z} : Set (A n)) = maximalIdeal (A n) ∧
          p = Ideal.span ({u, z} : Set (A n))) ∧
        f n ∈ p ^ m ∧
        (∀ exc₀ : A n, (match n with | 0 => none | k + 1 => some (excNext k)) = some exc₀ →
          exc₀ ∈ p) ∧
        ∃ (a : A n), a ∈ p ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
          let B := p.affineBlowup a (Localization.Away a)
          ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
            P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
            algebraMap (A n) B a ∈ P ∧
            ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
              IsUnit u ∧
              φ n = e.toRingHom.comp
                ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
              φ n (f n) = u * φ n a ^ m * f (n + 1) ∧
              excNext n = φ n a) :
    False := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hfm : ∀ n, f n ∈ maximalIdeal (A n) ^ m := fun n ↦
    (hf n).2 ▸ mem_maximalIdeal_pow_ordMax (hf n).1
  have hparams : ∀ n, ∃ u v z : A n, Ideal.span ({u, v, z} : Set (A n)) = maximalIdeal (A n) :=
    fun n ↦ exists_regParam_three (hdim n)
  let u₀ : ∀ n, A n := fun n ↦ (hparams n).choose
  let v₀ : ∀ n, A n := fun n ↦ (hparams n).choose_spec.choose
  let z₀ : ∀ n, A n := fun n ↦ (hparams n).choose_spec.choose_spec.choose
  have hsp₀ : ∀ n, Ideal.span ({u₀ n, v₀ n, z₀ n} : Set (A n)) = maximalIdeal (A n) :=
    fun n ↦ (hparams n).choose_spec.choose_spec.choose_spec
  have htau_1 := tau_eq_one_of_dim3_chain hm A hdim φ f hf hprime hE hN1 isPt hnoAlgCurve
    excNext hpt_step hcurve_step u₀ v₀ z₀ hsp₀ hfm
  let Â : ℕ → Type u := fun n ↦ AdicCompletion (maximalIdeal (A n)) (A n)
  let ι : ∀ n, A n →+* Â n := fun n ↦ algebraMap (A n) (Â n)
  have hdim_hat : ∀ n, ringKrullDim (Â n) = 3 := fun n ↦ by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim n]
  have htau_hat : ∀ (n : ℕ) {u v z eF : Â n}
      (hsp : Ideal.span ({u, v, z} : Set (Â n)) = maximalIdeal (Â n))
      (heF : IsUnit eF)
      (hFm : eF * ι n (f n) ∈ maximalIdeal (Â n) ^ m),
      Module.finrank (ResidueField (Â n))
        (directrix (initialForm (hdim_hat n) hsp m hFm)) = 1 := by
    intro n u v z eF hsp heF hFm
    have hιm : ι n (f n) ∈ maximalIdeal (Â n) ^ m := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hfm n)
    have hsp_hat : Ideal.span ({ι n (u₀ n), ι n (v₀ n), ι n (z₀ n)} : Set (Â n)) =
        maximalIdeal (Â n) := by
      have hmap : (maximalIdeal (A n)).map (ι n) =
          (Ideal.span ({u₀ n, v₀ n, z₀ n} : Set (A n))).map (ι n) :=
        congrArg (Ideal.map (ι n)) (hsp₀ n).symm
      rw [AdicCompletion.maximalIdeal_eq_map, hmap, Ideal.map_span]; simp [ι]
    have hun := finrank_directrix_initialForm_unit_mul (hdim_hat n) hsp_hat hιm heF.unit
    simp only [IsUnit.unit_spec] at hun
    exact (finrank_directrix_initialForm_eq_of_span_eq (hdim_hat n) hsp hsp_hat hFm).trans
      (hun.trans ((finrank_directrix_initialForm_adicCompletion (hdim n) (hsp₀ n) (hfm n)).trans
        (htau_1 n)))
  let CState (n : ℕ) :=
    { d : (Â n × Â n × Â n) × (Â n × ResidueField (Â n) × Bool) //
      ∃ (hsp : Ideal.span ({d.1.1, d.1.2.1, d.1.2.2} : Set (Â n)) = maximalIdeal (Â n))
        (hFm : d.2.1 * ι n (f n) ∈ maximalIdeal (Â n) ^ m),
        IsUnit d.2.1 ∧ d.2.2.1 ≠ 0 ∧
        initialForm (hdim_hat n) hsp m hFm = C d.2.2.1 * X 2 ^ m ∧
        IsHironakaPrepared (hdim_hat n) hsp (d.2.1 * ι n (f n)) m ∧
        (polyhedronPoints (hdim_hat n) hsp (d.2.1 * ι n (f n)) m).Nonempty ∧
        (match n with
        | 0 => True
        | k + 1 =>
          Ideal.span ({ι (k + 1) (excNext k)} : Set (Â (k + 1))) =
            Ideal.span ({if d.2.2.2 then d.1.1 else d.1.2.1} : Set (Â (k + 1)))) }
  let toPPS : ∀ n, CState n → PreparedPolyhedronState.{u} m := fun n c ↦
    { ring := Â n, hdim := hdim_hat n,
      u := c.1.1.1, v := c.1.1.2.1, z := c.1.1.2.2,
      hspan := c.2.choose, f := c.1.2.1 * ι n (f n), hf_m := c.2.choose_spec.choose,
      hreg := taylorCoeff_zpow_ne_zero_of_initialForm (hdim_hat n) c.2.choose
        c.2.choose_spec.choose c.2.choose_spec.choose_spec.2.1 c.2.choose_spec.choose_spec.2.2.1,
      hprep := c.2.choose_spec.choose_spec.2.2.2.1,
      hne := c.2.choose_spec.choose_spec.2.2.2.2.1,
      initCoeff := c.1.2.2.1, hinit := c.2.choose_spec.choose_spec.2.2.1 }
  have hbaseC_ex : Nonempty (CState 0) := by
    have hsp_hat0 : Ideal.span ({ι 0 (u₀ 0), ι 0 (v₀ 0), ι 0 (z₀ 0)} : Set (Â 0)) =
        maximalIdeal (Â 0) := by
      have hmap : (maximalIdeal (A 0)).map (ι 0) =
          (Ideal.span ({u₀ 0, v₀ 0, z₀ 0} : Set (A 0))).map (ι 0) :=
        congrArg (Ideal.map (ι 0)) (hsp₀ 0).symm
      rw [AdicCompletion.maximalIdeal_eq_map, hmap, Ideal.map_span]; simp [ι]
    have hF0m : (1 : Â 0) * ι 0 (f 0) ∈ maximalIdeal (Â 0) ^ m := by
      rw [one_mul, AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (hfm 0)
    have hdir1 := htau_hat 0 hsp_hat0 isUnit_one hF0m
    have hinit_ne : initialForm (hdim_hat 0) hsp_hat0 m hF0m ≠ 0 := by
      intro h0
      have hsucc := (initialForm_eq_zero_iff (hdim_hat 0) hsp_hat0 m hF0m).mp h0
      rw [one_mul] at hsucc
      have hmemA : f 0 ∈ maximalIdeal (A 0) ^ (m + 1) := by
        have h1 : Ideal.comap (ι 0) (maximalIdeal (Â 0) ^ (m + 1)) =
            maximalIdeal (A 0) ^ (m + 1) := by
          rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
          exact Ideal.comap_map_eq_self_of_faithfullyFlat (A := A 0) (B := Â 0)
            (maximalIdeal (A 0) ^ (m + 1))
        rw [← h1]; exact hsucc
      exact ((ordMax_eq_iff (hf 0).1 m).mp (hf 0).2).2 hmemA
    obtain ⟨u, v, z, hsp, c, hc, hinit⟩ :=
      exists_aligned_params_of_finrank_eq_one (hdim_hat 0) hsp_hat0 hF0m hinit_ne hdir1
    have h1lt := one_lt_deltaInv_of_initialForm_X2 (hdim_hat 0) hsp hF0m hinit
    obtain ⟨z', hsp', _, _, _, _, hδ_ne, hprep, hsq⟩ :=
      exists_hironakaPrepared (hdim_hat 0) hsp hm hF0m
        (not_prime_pow_dvd_unit_mul isUnit_one (hpow 0)) (N₀ := 0) (fun _ _ ↦ Nat.zero_le _)
    have hinit' := initialForm_eq_of_z_sub_mem_sq (hdim_hat 0) hsp hsp' hF0m hinit (hsq h1lt)
    exact ⟨⟨((u, v, z'), (1, c, true)), hsp', hF0m, isUnit_one, hc, hinit', hprep,
      nonempty_polyhedronPoints_of_deltaInv_ne_top (hdim_hat 0) hsp' hδ_ne, trivial⟩⟩
  let hbaseC : CState 0 := Classical.choice hbaseC_ex
  have hstepC : ∀ (n : ℕ) (c : CState n),
      ∃ c' : CState (n + 1),
        ∃ hst : FullPolyhedronStep hm1 (toPPS n c) (toPPS (n + 1) c'), (isPt n ↔ hst.isPoint) := by
    intro n c
    rcases c with ⟨⟨⟨u, v, z⟩, ⟨eF, c_coeff, excOnU⟩⟩,
      hsp, hFm, heF, hc_ne, hinit, hprep, hne, hexc⟩
    let c₀ : CState n := ⟨((u, v, z), (eF, c_coeff, excOnU)),
      hsp, hFm, heF, hc_ne, hinit, hprep, hne, hexc⟩
    by_cases hpt : isPt n
    · obtain ⟨a, ha_m, ha_2, P, _, hPmax, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq, hexc_eq⟩ :=
        hpt_step n hpt
      have _ : P.IsMaximal := hPmax
      obtain ⟨u', v', z'', U, c', excU, hsp'', hFm', hU, hc', hinit'', hprep'', hne'',
        hexc_a, hst, hst_pt⟩ :=
        dim1_point_transition hm (hdim n) (hdim (n + 1)) (φ n) (hf n) (hf (n + 1)) (hpow (n + 1))
          (hnoFormalCurve n hpt) (htau_hat (n + 1)) ha_m ha_2 hP_over e hu_f hφ_eq hf_eq
          (hdim_hat n) (hdim_hat (n + 1)) hsp hFm heF hc_ne hinit hprep hne
      let c'st : CState (n + 1) := ⟨((u', v', z''), (U, c', excU)),
        hsp'', hFm', hU, hc', hinit'', hprep'', hne'',
        by
          change Ideal.span ({ι (n + 1) (excNext n)} : Set (Â (n + 1))) = _
          rw [hexc_eq]; exact hexc_a⟩
      exact ⟨c'st, hst, ⟨fun _ ↦ hst_pt, fun _ ↦ hpt⟩⟩
    · rcases n with _ | k
      · exact absurd hpt0 hpt
      · obtain ⟨p, _, hdim_p, ⟨up, vp, zp, hsp_p, rfl⟩, hf_p, hexc_in, a, ha_p, ha_2, P, _,
          hPmax, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq, hexc_eq⟩ := hcurve_step (k + 1) hpt
        have _ : P.IsMaximal := hPmax
        obtain ⟨u', v', z', U, c', excU', hsp', hFm', hU, hc', hinit', hprep', hne',
          hexc_a, hst, hst_not_pt⟩ :=
          dim1_curve_transition hm (hdim (k + 1)) (hdim (k + 2)) (φ (k + 1)) (hf (k + 1))
            (hf (k + 2)) (htau_hat (k + 2)) hsp_p hdim_p hf_p (hexc_in _ rfl) ha_p ha_2
            hP_over e hu_f hφ_eq hf_eq (hdim_hat (k + 1)) (hdim_hat (k + 2))
            hsp hFm heF hc_ne hinit hprep hne hexc
        let c'st : CState (k + 2) := ⟨((u', v', z'), (U, c', excU')),
          hsp', hFm', hU, hc', hinit', hprep', hne',
          by
            change Ideal.span ({ι (k + 2) (excNext (k + 1))} : Set (Â (k + 2))) = _
            rw [hexc_eq]; exact hexc_a⟩
        exact ⟨c'st, hst, ⟨fun h ↦ absurd h hpt, fun h ↦ absurd h hst_not_pt⟩⟩
  let chainC : ∀ n, CState n := Nat.rec hbaseC fun n prev ↦ (hstepC n prev).choose
  let seq : ℕ → PreparedPolyhedronState.{u} m := fun n ↦ toPPS n (chainC n)
  let steps : ∀ n, FullPolyhedronStep hm1 (seq n) (seq (n + 1)) := fun n ↦
    (hstepC n (chainC n)).choose_spec.choose
  have hstep_pt_iff : ∀ n, isPt n ↔ (steps n).isPoint := fun n ↦
    (hstepC n (chainC n)).choose_spec.choose_spec
  let _ : ∀ n, IsAdicComplete (maximalIdeal (seq n).ring) (seq n).ring := fun n ↦
    show IsAdicComplete (maximalIdeal (Â n)) (Â n) from inferInstance
  exact no_infinite_fullPolyhedron_chain hm seq
    (fun n ↦ (chainC n).2.choose_spec.choose_spec.2.1)
    (fun n ↦ not_prime_pow_dvd_unit_mul (chainC n).2.choose_spec.choose_spec.1 (hpow n))
    steps
    (fun N ↦ by obtain ⟨n, hn, hpt⟩ := hinf_pt N; exact ⟨n, hn, (hstep_pt_iff n).mp hpt⟩)
    (fun n hpt q hqp hqh hmem ↦ by
      have hU := (chainC n).2.choose_spec.choose_spec.1
      refine hnoFormalCurve n ((hstep_pt_iff n).mpr hpt) q hqh ?_
      have h1 := Ideal.mul_mem_left _ (↑hU.unit⁻¹ : Â n) hmem
      rwa [← mul_assoc, Units.inv_mul_of_eq hU.unit_spec, one_mul] at h1)

end DimThreeTermination

end AlgebraicGeometry
