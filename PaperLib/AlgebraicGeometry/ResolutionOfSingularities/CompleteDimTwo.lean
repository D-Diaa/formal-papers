/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompleteChainChart

/-!
# Termination of Infinite `dim Dir = 2` Point-Blowup Chains

This module proves that no infinite equimultiple 3D point-blowup chain can stay in `dim Dir = 2`
when the initial point has no height-2 equimultiple curve (`hno_curve`):
1. `pointBlowup_dim2_aligned_step`: aligns parameters `(u, v, z)` at every step so
   `φ u = u'`, `φ v = u' * (v' + φ a₁ * u')`, `φ z = u' * (z' + φ a₂ * u')`.
2. `no_infinite_dim2_point_chain`: constructs formal limits `(V_∞, Z_∞)` in `AdicCompletion 𝔪 A₀`,
   applies `mem_pow_span_pair_of_monomial_pullback`, and descends via
   `exists_heightTwo_equimultiple_of_formal_mem_pow` to contradict `hno_curve`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial TauCeti.Localization

namespace AlgebraicGeometry

section PointDimTwoStep

variable {A A' : Type u} [CommRing A] [CommRing A']

/-- Helper extracting the rational point `(α, β)` and maximal ideal generators for a `dim Dir = 2`
point blowup (Steps 1–3). -/
private lemma pointBlowup_dim2_rational_point
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    (hdir_span : directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0)) =
      Submodule.span (ResidueField A)
        ({![(0 : ResidueField A), 1, 0], ![(0 : ResidueField A), 0, 1]} : Set _)) :
    Function.Surjective (ResidueField.map φ) ∧
    φ a ≠ 0 ∧
    Module.finrank (ResidueField A)
      (directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0))) = 2 ∧
    ∃ (b c : A) (hspan_a : Ideal.span {a, b, c} = maximalIdeal A) (b₀ c₀ : A),
      let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
      let x₀_B : B := ⟨divBy c a,
        Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
      let x₁_B : B := ⟨divBy b a,
        Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
      let ψ : B →+* MvPolynomial (Fin 2) (ResidueField A) :=
        (pointBlowupQuotEquiv hdim hspan_a 0).toRingHom.comp
          (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
      P = Ideal.span ({algebraMap A B a, x₀_B - algebraMap A B c₀,
        x₁_B - algebraMap A B b₀} : Set B) ∧
      (∀ t : B, ψ t ∈ P.map ψ → t ∈ P) ∧
      (∀ w : Fin 3 → ResidueField A,
        w ∈ directrix (initialForm hdim hspan_a m (hord ▸ mem_maximalIdeal_pow_ordMax hf0)) →
        dehomogChart (ResidueField A) 0 (lipLinF w) ∈ P.map ψ) := by
  classical
  have hf_m : f ∈ maximalIdeal A ^ m := hord ▸ mem_maximalIdeal_pow_ordMax hf0
  let k := ResidueField A
  -- Step 1: Compute `finrank directrix = 2` from `hdir_span`.
  have hdir2 : Module.finrank k (directrix (initialForm hdim hspan m hf_m)) = 2 := by
    rw [hdir_span]
    let e₁ : Fin 3 → k := ![0, 1, 0]
    let e₂ : Fin 3 → k := ![0, 0, 1]
    have hli : LinearIndependent k ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h1 : g 0 * 1 + g 1 * 0 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 1
      have h2 : g 0 * 0 + g 1 * 1 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 2
      fin_cases i
      · simpa using h1
      · simpa using h2
    have hspan_eq : Submodule.span k ({e₁, e₂} : Set (Fin 3 → k)) =
        Submodule.span k (Set.range ![e₁, e₂]) := by
      congr 1; ext t; simp; tauto
    rw [hspan_eq, finrank_span_eq_card hli]; simp
  -- Step 2: Extend `a` to `(a, b, c)` and extract the unique rational point `(α, β)` on `B / (a)`.
  obtain ⟨b, c, hspan_a⟩ := extend_regParam_dim_three hdim ha_m ha_2
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  have hRegB : IsRegularRing B := isRegularRing_pointBlowup hdim hspan_a 0
  have _ : IsRegularLocalRing (Localization.AtPrime P) :=
    hRegB.isRegularLocalRing_localization P
  have hdir2_a : Module.finrank k (directrix (initialForm hdim hspan_a (ordMax f)
      (mem_maximalIdeal_pow_ordMax hf0))) = 2 := by
    have heq := finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_a hf_m
    subst hord; rw [← heq]; exact hdir2
  obtain ⟨f_B, ⟨hf_B_eq, -⟩, -⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan_a 0 (mem_maximalIdeal_pow_ordMax hf0)
  have hφa0 : φ a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega), mul_zero, zero_mul] at hf_eq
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
  let f_B' : B := f_B
  have hefB_eq : e (algebraMap B (Localization.AtPrime P) f_B') = u_f * f' := by
    apply mul_left_cancel₀ (pow_ne_zero m hφa0)
    have h1 : φ a ^ m * e (algebraMap B (Localization.AtPrime P) f_B') = φ f := by
      rw [hφ_eq]; simp only [RingHom.comp_apply]
      change e (algebraMap B (Localization.AtPrime P) (algebraMap A B a)) ^ m *
        e (algebraMap B (Localization.AtPrime P) f_B') =
        e (algebraMap B (Localization.AtPrime P) (algebraMap A B f))
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hord]
      congr 2; exact hf_B_eq.symm
    rw [h1, hf_eq]; ring
  have hfB_loc0 : algebraMap B (Localization.AtPrime P) f_B' ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hefB_eq; exact hf'0 (hu_f.mul_right_eq_zero.mp hefB_eq.symm)
  have hord_fB : ordMax (algebraMap B (Localization.AtPrime P) f_B') = ordMax f := by
    rw [← ordMax_eq_of_ringEquiv e hfB_loc0, hefB_eq, ordMax_mul_unit hu_f hf'0, hord', hord]
  let eQ : (B ⧸ Ideal.span {algebraMap A B a}) ≃+* MvPolynomial (Fin 2) k :=
    pointBlowupQuotEquiv hdim hspan_a 0
  let mkQ : B →+* (B ⧸ Ideal.span {algebraMap A B a}) :=
    Ideal.Quotient.mk (Ideal.span {algebraMap A B a})
  let ψ : B →+* MvPolynomial (Fin 2) k := eQ.toRingHom.comp mkQ
  have hψ_surj : Function.Surjective ψ := eQ.surjective.comp Ideal.Quotient.mk_surjective
  have hψ_ker : RingHom.ker ψ ≤ P := by
    intro x hx
    have hmk : mkQ x = 0 := eQ.injective (by rw [eQ.map_zero]; exact hx)
    have hx_a : x ∈ Ideal.span {algebraMap A B a} := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have haP : algebraMap A B a ∈ P := by rw [← Ideal.mem_comap, hP_over]; exact ha_m
    exact (Ideal.span_singleton_le_iff_mem P).mpr haP hx_a
  let P' : Ideal ((maximalIdeal A).affineBlowup (paramTuple a b c 0)
      (Localization.Away (paramTuple a b c 0))) := P
  have _ : P'.IsMaximal := ‹P.IsMaximal›
  obtain ⟨⟨α, β⟩, hP_map_raw, -⟩ :=
    pointBlowup_eq_span_rational_of_finrank_directrix_eq_two hdim hspan_a 0 hf0
      (hord ▸ hm) hdir2_a hf_B_eq P' hP_over hord_fB
  have hP_map : P.map ψ = Ideal.span ({X 0 - C α, X 1 - C β} : Set (MvPolynomial (Fin 2) k)) :=
    hP_map_raw
  -- Note: for `j = 0`, `Equiv.swap 0 2 0 = 2` (c) and `Equiv.swap 0 2 1 = 1` (b)!
  have hb_m : b ∈ maximalIdeal A := hspan_a ▸ Ideal.subset_span (by simp)
  have hc_m : c ∈ maximalIdeal A := hspan_a ▸ Ideal.subset_span (by simp)
  let x₀_B : B := ⟨divBy c a, Ideal.divBy_mem_affineBlowup hc_m⟩
  let x₁_B : B := ⟨divBy b a, Ideal.divBy_mem_affineBlowup hb_m⟩
  have hψ_x0 : ψ x₀_B = X 0 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 0
  have hψ_x1 : ψ x₁_B = X 1 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 1
  have hψ_alg : ∀ r : A, ψ (algebraMap A B r) = C (residue A r) := fun r ↦
    pointBlowupQuotEquiv_algebraMap hdim hspan_a 0 r
  -- Step 3: `ResidueField.map φ` is surjective and `Ideal.span {φ a, c', b'} = maximalIdeal A'`.
  let c₀ : A := residueSection A α
  let b₀ : A := residueSection A β
  have hc₀_res : residue A c₀ = α := residue_residueSection α
  have hb₀_res : residue A b₀ = β := residue_residueSection β
  have hP_gen : P = Ideal.span ({algebraMap A B a, x₀_B - algebraMap A B c₀,
      x₁_B - algebraMap A B b₀} : Set B) := by
    apply le_antisymm
    · intro x hx
      have hψx : ψ x ∈ Ideal.span ({X 0 - C α, X 1 - C β} : Set (MvPolynomial (Fin 2) k)) :=
        hP_map ▸ Ideal.mem_map_of_mem ψ hx
      rw [Ideal.mem_span_pair] at hψx
      obtain ⟨p₀, p₁, hp_eq⟩ := hψx
      obtain ⟨r₀, hr₀⟩ := hψ_surj p₀
      obtain ⟨r₁, hr₁⟩ := hψ_surj p₁
      have hdiff_ker : x - (r₀ * (x₀_B - algebraMap A B c₀) + r₁ * (x₁_B - algebraMap A B b₀)) ∈
          RingHom.ker ψ := by
        rw [RingHom.mem_ker, ψ.map_sub, ψ.map_add, ψ.map_mul, ψ.map_mul, ψ.map_sub, ψ.map_sub,
          hr₀, hr₁, hψ_x0, hψ_x1, hψ_alg, hψ_alg, hc₀_res, hb₀_res, hp_eq, sub_self]
      have hdiff_a : x - (r₀ * (x₀_B - algebraMap A B c₀) + r₁ * (x₁_B - algebraMap A B b₀)) ∈
          Ideal.span {algebraMap A B a} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact eQ.injective (by rw [eQ.map_zero]; exact hdiff_ker)
      obtain ⟨q_a, hq_a⟩ := Ideal.mem_span_singleton.mp hdiff_a
      have hxe : x = algebraMap A B a * q_a +
          r₀ * (x₀_B - algebraMap A B c₀) + r₁ * (x₁_B - algebraMap A B b₀) := by
        linear_combination hq_a
      rw [hxe]
      have h1 : algebraMap A B a ∈ Ideal.span ({algebraMap A B a,
          x₀_B - algebraMap A B c₀, x₁_B - algebraMap A B b₀} : Set B) :=
        Ideal.subset_span (Or.inl rfl)
      have h2 : x₀_B - algebraMap A B c₀ ∈ Ideal.span ({algebraMap A B a,
          x₀_B - algebraMap A B c₀, x₁_B - algebraMap A B b₀} : Set B) :=
        Ideal.subset_span (Or.inr (Or.inl rfl))
      have h3 : x₁_B - algebraMap A B b₀ ∈ Ideal.span ({algebraMap A B a,
          x₀_B - algebraMap A B c₀, x₁_B - algebraMap A B b₀} : Set B) :=
        Ideal.subset_span (Or.inr (Or.inr rfl))
      exact add_mem (add_mem (Ideal.mul_mem_right q_a _ h1) (Ideal.mul_mem_left _ r₀ h2))
        (Ideal.mul_mem_left _ r₁ h3)
    · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
      · change algebraMap A B a ∈ P; rw [← Ideal.mem_comap, hP_over]; exact ha_m
      · change x₀_B - algebraMap A B c₀ ∈ P
        rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker, Ideal.mem_comap, hP_map,
          ψ.map_sub, hψ_x0, hψ_alg, hc₀_res]; exact Ideal.subset_span (Or.inl rfl)
      · change x₁_B - algebraMap A B b₀ ∈ P
        rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker, Ideal.mem_comap, hP_map,
          ψ.map_sub, hψ_x1, hψ_alg, hb₀_res]; exact Ideal.subset_span (Or.inr rfl)
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  have hsurj : Function.Surjective (ResidueField.map φ) := by
    intro y
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z_loc, rfl⟩ := e.surjective y'
    obtain ⟨⟨x, s⟩, hloc⟩ := IsLocalization.surj P.primeCompl z_loc
    have hψ_mod : ∀ t : B, ∃ r : A, t - algebraMap A B r ∈ P := fun t ↦ by
      let val : k := MvPolynomial.eval ![α, β] (ψ t)
      refine ⟨residueSection A val, ?_⟩
      rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker, Ideal.mem_comap, hP_map,
        ψ.map_sub, hψ_alg, residue_residueSection]
      have hvan : ∀ p : MvPolynomial (Fin 2) k,
          p - C (MvPolynomial.eval ![α, β] p) ∈
            Ideal.span ({X 0 - C α, X 1 - C β} : Set (MvPolynomial (Fin 2) k)) := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq =>
          rw [map_add, map_add, show p + q - (C (eval ![α, β] p) + C (eval ![α, β] q)) =
            (p - C (eval ![α, β] p)) + (q - C (eval ![α, β] q)) by ring]
          exact add_mem hp hq
        | mul_X p i hp =>
          rw [map_mul, eval_X, map_mul, show p * X i - C (eval ![α, β] p) * C (![α, β] i) =
            (p - C (eval ![α, β] p)) * X i + C (eval ![α, β] p) * (X i - C (![α, β] i)) by ring]
          refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
          fin_cases i
          · exact Ideal.subset_span (Or.inl rfl)
          · exact Ideal.subset_span (Or.inr rfl)
      exact hvan (ψ t)
    obtain ⟨rx, hrx⟩ := hψ_mod x
    obtain ⟨rs, hrs⟩ := hψ_mod s.1
    have hrs_ne : residue A rs ≠ 0 := fun h0 ↦ s.2 (by
      have h1 : algebraMap A B rs ∈ P := by
        rw [← Ideal.mem_comap, hP_over]; exact (residue_eq_zero_iff _).mp h0
      have : s.1 = (s.1 - algebraMap A B rs) + algebraMap A B rs := by ring
      rw [this]; exact add_mem hrs h1)
    refine ⟨residue A rx * (residue A rs)⁻¹, ?_⟩
    have hmul_eq : residue A' (e z_loc) * ResidueField.map φ (residue A rs) =
        ResidueField.map φ (residue A rx) := by
      have hloc_e : e z_loc * φB s.1 = φB x := by
        change e z_loc * e (algebraMap B (Localization.AtPrime P) s.1) =
          e (algebraMap B (Localization.AtPrime P) x)
        rw [← e.map_mul, hloc]
      have hmodP : ∀ (t : B) (r : A), t - algebraMap A B r ∈ P →
          residue A' (φB t) = ResidueField.map φ (residue A r) := fun t r htr ↦ by
        rw [ResidueField.map_residue, hφ_eq]
        change residue A' (φB t) = residue A' (φB (algebraMap A B r))
        rw [← sub_eq_zero, ← map_sub, ← φB.map_sub, residue_eq_zero_iff]
        rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
        exact Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem _ htr)
      have := congrArg (residue A') hloc_e
      rw [map_mul, hmodP s.1 rs hrs, hmodP x rx hrx] at this
      exact this
    have hne' : ResidueField.map φ (residue A rs) ≠ 0 := by
      rw [map_ne_zero]; exact hrs_ne
    rw [map_mul, map_inv₀, ← hmul_eq, mul_inv_cancel_right₀ hne']; rfl
  obtain ⟨_, hdehom_mem⟩ :=
    dehomogChart_mem_pow_of_ordMax_eq hdim hspan_a 0 hf0 hf_B_eq P' hP_over hord_fB
  have hFa_ne0 : initialForm hdim hspan_a (ordMax f) (mem_maximalIdeal_pow_ordMax hf0) ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hPmap_max : (P.map ψ).IsMaximal :=
    isMaximal_map_of_surjective_ker_le hψ_surj hψ_ker
  have _ : (P.map ψ).IsPrime := hPmap_max.isPrime
  have hridge : ∀ w : Fin 3 → k,
      w ∈ directrix (initialForm hdim hspan_a m hf_m) →
      dehomogChart k 0 (lipLinF w) ∈ P.map ψ := by
    have hr := ridge_theorem_proj2
      (initialForm_isHomogeneous hdim hspan_a (ordMax f) (mem_maximalIdeal_pow_ordMax hf0))
      hFa_ne0 (hord ▸ hm) 0 (P.map ψ) hdehom_mem
    subst hord; exact hr
  have hψ_reflect : ∀ t : B, ψ t ∈ P.map ψ → t ∈ P := fun t ht ↦ by
    rw [← comap_map_of_surjective_ker_le hψ_surj hψ_ker]; exact ht
  exact ⟨hsurj, hφa0, hdir2, b, c, hspan_a, b₀, c₀, hP_gen, hψ_reflect, hridge⟩

/-- Helper extracting the unshifted aligned chart `(φ u, v₁', z₁')` for a `dim Dir = 2` point
blowup (Steps 4–5). -/
private lemma pointBlowup_dim2_unshifted_chart
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3)
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    (hdir_span : directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0)) =
      Submodule.span (ResidueField A)
        ({![(0 : ResidueField A), 1, 0], ![(0 : ResidueField A), 0, 1]} : Set _)) :
    Function.Surjective (ResidueField.map φ) ∧
    ∃ (v₁' z₁' u_f' : A'),
      φ u ≠ 0 ∧
      Ideal.span ({φ u, v₁', z₁'} : Set A') = maximalIdeal A' ∧
      IsUnit u_f' ∧
      φ v = φ u * v₁' ∧ φ z = φ u * z₁' ∧ φ f = u_f' * φ u ^ m * f' := by
  classical
  have hf_m : f ∈ maximalIdeal A ^ m := hord ▸ mem_maximalIdeal_pow_ordMax hf0
  let k := ResidueField A
  obtain ⟨hsurj, hφa0, hdir2, b, c, hspan_a, b₀, c₀, hP_gen, hψ_reflect, hridge⟩ :=
    pointBlowup_dim2_rational_point hdim hspan hm hf0 hf'0 hord hord' ha_m ha_2 hP_over e hu_f φ
      hφ_eq hf_eq hdir_span
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  let x₀_B : B := ⟨divBy c a,
    Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
  let x₁_B : B := ⟨divBy b a,
    Ideal.divBy_mem_affineBlowup (hspan_a ▸ Ideal.subset_span (by simp))⟩
  let ψ : B →+* MvPolynomial (Fin 2) k :=
    (pointBlowupQuotEquiv hdim hspan_a 0).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
  have hψ_x0 : ψ x₀_B = X 0 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 0
  have hψ_x1 : ψ x₁_B = X 1 := pointBlowupQuotEquiv_divBy hdim hspan_a 0 1
  have hψ_alg : ∀ r : A, ψ (algebraMap A B r) = C (residue A r) := fun r ↦
    pointBlowupQuotEquiv_algebraMap hdim hspan_a 0 r
  let φB : B →+* A' := e.toRingHom.comp (algebraMap B (Localization.AtPrime P))
  -- Step 4: Transition matrix `M, N` between `(a, b, c)` and `(u, v, z)`.
  obtain ⟨M, N, hM, hN, hMN, hNM⟩ := exists_param_transition_matrices hdim hspan_a hspan
  let e' : A' := φ a
  let x₀' : A' := φB x₀_B
  let x₁' : A' := φB x₁_B
  have hφ_comp_B : ∀ r : A, φ r = φB (algebraMap A B r) := fun r ↦ by
    rw [hφ_eq]; rfl
  have hφc_x0 : φ c = e' * x₀' := by
    change φ c = φ a * φB x₀_B
    rw [hφ_comp_B c, hφ_comp_B a, ← φB.map_mul]
    congr 1; exact Subtype.ext (algebraMap_mul_divBy c a).symm
  have hφb_x1 : φ b = e' * x₁' := by
    change φ b = φ a * φB x₁_B
    rw [hφ_comp_B b, hφ_comp_B a, ← φB.map_mul]
    congr 1; exact Subtype.ext (algebraMap_mul_divBy b a).symm
  let w_B : Fin 3 → B := fun i ↦
    algebraMap A B (M i 0) + algebraMap A B (M i 1) * x₁_B + algebraMap A B (M i 2) * x₀_B
  let w' : Fin 3 → A' := fun i ↦ φB (w_B i)
  have hφ_param : ∀ i : Fin 3, φ (paramTuple u v z i) = e' * w' i := fun i ↦ by
    rw [hM i, Fin.sum_univ_three, map_add, map_add, map_mul, map_mul, map_mul]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two, hφb_x1, hφc_x0]
    have hw_eq : w' i = φ (M i 0) + φ (M i 1) * x₁' + φ (M i 2) * x₀' := by
      dsimp only [w', w_B, x₀', x₁']
      rw [φB.map_add, φB.map_add, φB.map_mul, φB.map_mul, ← hφ_comp_B, ← hφ_comp_B, ← hφ_comp_B]
    rw [hw_eq]; dsimp only [e']; ring
  -- Compute `ψ (w_B i)` and show `w_B 1, w_B 2 ∈ P` using `ridge_theorem_proj2`!
  have hψ_wB : ∀ i : Fin 3,
      ψ (w_B i) = dehomogChart k 0 (lipLinF (fun j ↦ residue A (M i j))) := fun i ↦ by
    dsimp only [w_B]
    rw [ψ.map_add, ψ.map_add, ψ.map_mul, ψ.map_mul, hψ_alg, hψ_alg, hψ_alg, hψ_x0, hψ_x1]
    change C (residue A (M i 0)) + C (residue A (M i 1)) * X 1 + C (residue A (M i 2)) * X 0 =
      aeval ![X 0, X 1, (1 : MvPolynomial (Fin 2) k)]
        (rename (Equiv.swap 0 2) (∑ j : Fin 3, C (residue A (M i j)) * X j))
    have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rw [Fin.sum_univ_three]
    simp [hs0, hs1, hs2, algebraMap_eq]
  have hrow_in_dir : ∀ i : Fin 3, i ≠ 0 →
      (fun j ↦ residue A (M i j)) ∈ directrix (initialForm hdim hspan_a m hf_m) := by
    intro i hi
    let F_u := initialForm hdim hspan m hf_m
    let F_a := initialForm hdim hspan_a m hf_m
    have hFa_eq : F_a = aeval (fun r : Fin 3 ↦ ∑ j : Fin 3, C (residue A (M r j)) * X j) F_u :=
      initialForm_change_of_vars hdim hspan_a hspan M hM hf_m
    have hFu_mem : F_u ∈ Algebra.adjoin k (lipLinF '' (directrix F_u : Set (Fin 3 → k))) :=
      (mem_adjoin_linForm_iff F_u (directrix F_u)).mpr (le_refl _)
    let A_mat : Matrix (Fin 3) (Fin 3) k := M.map (residue A)
    let W_a : Submodule k (Fin 3 → k) :=
      Submodule.span k ({fun j ↦ A_mat 1 j, fun j ↦ A_mat 2 j} : Set (Fin 3 → k))
    have hFa_in_Wa : F_a ∈ Algebra.adjoin k (lipLinF '' (W_a : Set (Fin 3 → k))) := by
      rw [hFa_eq]
      have hFu_in : F_u ∈ Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} :
          Set (MvPolynomial (Fin 3) k)) := by
        rw [hdir_span] at hFu_mem
        refine Algebra.adjoin_le ?_ hFu_mem
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp hv
        have hlin : lipLinF (r₁ • ![(0 : k), 1, 0] + r₂ • ![(0 : k), 0, 1]) =
            C r₁ * X 1 + C r₂ * X 2 := by
          change ∑ j : Fin 3, C _ * X j = _; simp [Fin.sum_univ_three]
        rw [hlin]
        change (C r₁ : MvPolynomial (Fin 3) k) * X 1 + C r₂ * X 2 ∈
          Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) k))
        rw [← algebraMap_eq]
        exact Subalgebra.add_mem _
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₁)
            (Algebra.subset_adjoin (Or.inl rfl)))
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₂)
            (Algebra.subset_adjoin (Or.inr rfl)))
      have hmap_le : (Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} :
          Set (MvPolynomial (Fin 3) k))).map
            (aeval (fun r : Fin 3 ↦ ∑ j : Fin 3, C (residue A (M r j)) * X j)) ≤
          Algebra.adjoin k (lipLinF '' (W_a : Set (Fin 3 → k))) := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨q, (rfl | rfl), rfl⟩
        · simp only [aeval_X]
          exact Algebra.subset_adjoin ⟨fun j ↦ A_mat 1 j, Submodule.subset_span (Or.inl rfl), rfl⟩
        · simp only [aeval_X]
          exact Algebra.subset_adjoin ⟨fun j ↦ A_mat 2 j, Submodule.subset_span (Or.inr rfl), rfl⟩
      exact hmap_le ⟨F_u, hFu_in, rfl⟩
    have hdir_le : directrix F_a ≤ W_a := (mem_adjoin_linForm_iff F_a W_a).mp hFa_in_Wa
    have hdir_eq : directrix F_a = W_a := by
      apply Submodule.eq_of_le_of_finrank_eq hdir_le
      have hfin_Fa : Module.finrank k (directrix F_a) = 2 := by
        have := finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_a hf_m
        rw [← this]; exact hdir2
      have hfin_Wa : Module.finrank k W_a ≤ 2 := by
        calc Module.finrank k W_a
            ≤ ({fun j ↦ A_mat 1 j, fun j ↦ A_mat 2 j} : Set (Fin 3 → k)).toFinset.card :=
              finrank_span_le_card _
          _ ≤ 2 := by simpa using Finset.card_le_two
      exact le_antisymm (Submodule.finrank_mono hdir_le) (hfin_Fa ▸ hfin_Wa)
    rw [hdir_eq]
    fin_cases i
    · exact absurd rfl hi
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  have hwB_mem_P : ∀ i : Fin 3, i ≠ 0 → w_B i ∈ P := fun i hi ↦
    hψ_reflect (w_B i) (hψ_wB i ▸ hridge _ (hrow_in_dir i hi))
  -- Step 5: `w' 0` is a unit, `w' 1, w' 2 ∈ 𝔪'`, and `Ideal.span {φ u, w' 1, w' 2} = 𝔪'`.
  have hw'_mem_max : ∀ i : Fin 3, i ≠ 0 → w' i ∈ maximalIdeal A' := fun i hi ↦ by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem _ (hwB_mem_P i hi))
  have hw0_unit : IsUnit (w' 0) := by
    have ha_sum : e' = ∑ i : Fin 3, φ (N 0 i) * (e' * w' i) := by
      calc φ a = φ (∑ i : Fin 3, N 0 i * paramTuple u v z i) := congrArg φ (hN 0)
        _ = ∑ i : Fin 3, φ (N 0 i * paramTuple u v z i) := map_sum φ _ _
        _ = ∑ i : Fin 3, φ (N 0 i) * (e' * w' i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [φ.map_mul, hφ_param i]
    have h1 : 1 = ∑ i : Fin 3, φ (N 0 i) * w' i := by
      apply mul_left_cancel₀ hφa0
      rw [mul_one, Finset.mul_sum]
      calc φ a = ∑ i : Fin 3, φ (N 0 i) * (e' * w' i) := ha_sum
        _ = ∑ i : Fin 3, φ a * (φ (N 0 i) * w' i) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [e']; ring
    by_contra hnu
    have h0m : w' 0 ∈ maximalIdeal A' := (mem_maximalIdeal _).mpr hnu
    have h1m : (1 : A') ∈ maximalIdeal A' := by
      rw [h1, Fin.sum_univ_three]
      exact add_mem (add_mem (Ideal.mul_mem_left _ _ h0m)
        (Ideal.mul_mem_left _ _ (hw'_mem_max 1 (by decide))))
        (Ideal.mul_mem_left _ _ (hw'_mem_max 2 (by decide)))
    exact (mem_maximalIdeal _).mp h1m isUnit_one
  let u' : A' := φ u
  let v₁' : A' := ↑hw0_unit.unit⁻¹ * w' 1
  let z₁' : A' := ↑hw0_unit.unit⁻¹ * w' 2
  have hu'_eq : u' = e' * w' 0 := hφ_param 0
  have hφv₁ : φ v = u' * v₁' := by
    rw [hu'_eq]; dsimp only [v₁']
    calc φ v = e' * w' 1 := hφ_param 1
      _ = e' * (w' 0 * (↑hw0_unit.unit⁻¹ * w' 1)) := by
          congr 1; rw [← mul_assoc, Units.mul_inv_of_eq hw0_unit.unit_spec, one_mul]
      _ = e' * w' 0 * (↑hw0_unit.unit⁻¹ * w' 1) := by ring
  have hφz₁ : φ z = u' * z₁' := by
    rw [hu'_eq]; dsimp only [z₁']
    calc φ z = e' * w' 2 := hφ_param 2
      _ = e' * (w' 0 * (↑hw0_unit.unit⁻¹ * w' 2)) := by
          congr 1; rw [← mul_assoc, Units.mul_inv_of_eq hw0_unit.unit_spec, one_mul]
      _ = e' * w' 0 * (↑hw0_unit.unit⁻¹ * w' 2) := by ring
  have hspan₁' : Ideal.span ({u', v₁', z₁'} : Set A') = maximalIdeal A' := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro t (rfl | rfl | rfl)
      · exact (mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp (hspan ▸ Ideal.subset_span (by simp)) (isUnit_of_map_unit φ u hu)
      · exact Ideal.mul_mem_left _ _ (hw'_mem_max 1 (by decide))
      · exact Ideal.mul_mem_left _ _ (hw'_mem_max 2 (by decide))
    · -- Show `Ideal.span {φ a, e(x₀_B - c₀), e(x₁_B - b₀)} ≤ Ideal.span {u', v₁', z₁'}`.
      have hmax_eq : maximalIdeal A' = Ideal.span ({e', x₀' - φ c₀, x₁' - φ b₀} : Set A') := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
          Ideal.map_map, congrArg (Ideal.map φB) hP_gen, Ideal.map_span]
        simp only [Set.image_insert_eq, Set.image_singleton, φB.map_sub]
        rw [← hφ_comp_B a, ← hφ_comp_B c₀, ← hφ_comp_B b₀]
      rw [hmax_eq, Ideal.span_le]
      have he'_in : e' ∈ Ideal.span ({u', v₁', z₁'} : Set A') := by
        have : e' = ↑hw0_unit.unit⁻¹ * u' := by
          rw [hu'_eq, mul_comm e', ← mul_assoc, Units.inv_mul_of_eq hw0_unit.unit_spec, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hw1_in : w' 1 ∈ Ideal.span ({u', v₁', z₁'} : Set A') := by
        have : w' 1 = w' 0 * v₁' := by
          dsimp only [v₁']; rw [← mul_assoc, Units.mul_inv_of_eq hw0_unit.unit_spec, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hw2_in : w' 2 ∈ Ideal.span ({u', v₁', z₁'} : Set A') := by
        have : w' 2 = w' 0 * z₁' := by
          dsimp only [z₁']; rw [← mul_assoc, Units.mul_inv_of_eq hw0_unit.unit_spec, one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      -- Use `N * M = 1 mod 𝔪` to express `x₀' - φ c₀` and `x₁' - φ b₀` via `w' 1, w' 2, e'`!
      have hdiff_mem : ∀ r : A, r ∈ maximalIdeal A →
          φ r ∈ Ideal.span ({u', v₁', z₁'} : Set A') := by
        intro r hr
        rw [← hspan_a] at hr
        have hmem := Ideal.mem_map_of_mem φ hr
        have hle : (Ideal.span ({a, b, c} : Set A)).map φ ≤ Ideal.span ({e'} : Set A') := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
          · exact Ideal.subset_span rfl
          · rw [hφb_x1]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          · rw [hφc_x0]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        exact (Ideal.span_singleton_le_iff_mem _).mpr he'_in (hle hmem)
      -- From `e' * (x₁' - φ b₀)` and `e' * (x₀' - φ c₀)` via `hN 1`, `hN 2`, cancel `e'`:
      have hx_rel : ∀ (idx : Fin 3),
          (if idx = 0 then (1 : A') else if idx = 1 then x₁' else x₀') =
            ∑ i : Fin 3, φ (N idx i) * w' i := fun idx ↦ by
        apply mul_left_cancel₀ hφa0
        have hmul : e' * (if idx = 0 then (1 : A') else if idx = 1 then x₁' else x₀') =
            φ (paramTuple a b c idx) := by
          fin_cases idx
          · simp [e']
          · simp [hφb_x1]
          · simp [hφc_x0]
        rw [hmul, hN idx, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hφ_param i]; ring
      have hrel0 := hx_rel 0; simp only [↓reduceIte] at hrel0
      have hrel1 := hx_rel 1; simp only [Fin.reduceEq, ↓reduceIte] at hrel1
      have hrel2 := hx_rel 2; simp only [Fin.reduceEq, ↓reduceIte] at hrel2
      have hquot_res : ∀ (x_t : A') (t₀ : A) (idx : Fin 3),
          x_t - φ t₀ ∈ maximalIdeal A' →
          x_t = ∑ i : Fin 3, φ (N idx i) * w' i →
          x_t - φ t₀ ∈ Ideal.span ({u', v₁', z₁'} : Set A') := fun x_t t₀ idx hxt_m hxt_eq ↦ by
        have hd_m : N idx 0 - N 0 0 * t₀ ∈ maximalIdeal A := by
          rw [← residue_eq_zero_iff]
          apply (ResidueField.map φ).injective
          rw [map_zero, ResidueField.map_residue, map_sub, map_mul, residue_eq_zero_iff]
          have hcalc : (φ (N idx 0) - φ (N 0 0) * φ t₀) * w' 0 =
              (x_t - φ t₀) +
                (φ t₀ * (φ (N 0 1) * w' 1 + φ (N 0 2) * w' 2) -
                  (φ (N idx 1) * w' 1 + φ (N idx 2) * w' 2)) := by
            rw [Fin.sum_univ_three] at hrel0 hxt_eq
            linear_combination -hxt_eq + φ t₀ * hrel0
          have hprod_m : (φ (N idx 0) - φ (N 0 0) * φ t₀) * w' 0 ∈ maximalIdeal A' := by
            rw [hcalc]
            exact add_mem hxt_m (sub_mem (Ideal.mul_mem_left _ _ (add_mem
                (Ideal.mul_mem_left _ _ (hw'_mem_max 1 (by decide)))
                (Ideal.mul_mem_left _ _ (hw'_mem_max 2 (by decide)))))
              (add_mem (Ideal.mul_mem_left _ _ (hw'_mem_max 1 (by decide)))
                (Ideal.mul_mem_left _ _ (hw'_mem_max 2 (by decide)))))
          have h1 := Ideal.mul_mem_right (↑hw0_unit.unit⁻¹ : A') _ hprod_m
          rwa [mul_assoc, Units.mul_inv_of_eq hw0_unit.unit_spec, mul_one] at h1
        have hcalc2 : x_t - φ t₀ =
            φ (N idx 0 - N 0 0 * t₀) * w' 0 +
              ((φ (N idx 1) * w' 1 + φ (N idx 2) * w' 2) -
                φ t₀ * (φ (N 0 1) * w' 1 + φ (N 0 2) * w' 2)) := by
          rw [Fin.sum_univ_three] at hrel0 hxt_eq
          rw [map_sub, map_mul]
          linear_combination hxt_eq - φ t₀ * hrel0
        rw [hcalc2]
        exact add_mem (Ideal.mul_mem_right _ _ (hdiff_mem _ hd_m))
          (sub_mem (add_mem (Ideal.mul_mem_left _ _ hw1_in) (Ideal.mul_mem_left _ _ hw2_in))
            (Ideal.mul_mem_left _ _ (add_mem
              (Ideal.mul_mem_left _ _ hw1_in) (Ideal.mul_mem_left _ _ hw2_in))))
      rintro t (rfl | rfl | rfl)
      · exact he'_in
      · exact hquot_res x₀' c₀ 2 (hmax_eq ▸ Ideal.subset_span (by simp)) hrel2
      · exact hquot_res x₁' b₀ 1 (hmax_eq ▸ Ideal.subset_span (by simp)) hrel1
  let u_f' : A' := u_f * (↑hw0_unit.unit⁻¹ : A') ^ m
  have hu_f' : IsUnit u_f' := hu_f.mul (hw0_unit.unit⁻¹.isUnit.pow m)
  have hf_eq' : φ f = u_f' * u' ^ m * f' := by
    rw [hf_eq, hu'_eq, mul_pow]; dsimp only [u_f']
    calc u_f * e' ^ m * f' = u_f * e' ^ m * (↑hw0_unit.unit⁻¹ * w' 0) ^ m * f' := by
          rw [Units.inv_mul_of_eq hw0_unit.unit_spec, one_pow, mul_one]
      _ = u_f * (↑hw0_unit.unit⁻¹) ^ m * (e' ^ m * w' 0 ^ m) * f' := by rw [mul_pow]; ring
  exact ⟨hsurj, v₁', z₁', u_f', show u' ≠ 0 from hu'_eq ▸ mul_ne_zero hφa0 hw0_unit.ne_zero,
    hspan₁', hu_f', hφv₁, hφz₁, hf_eq'⟩

/-- **Step-by-step `dim Dir = 2` aligned point-blowup preservation**:
given a 3D point blowup `φ : A →+* A'` preserving multiplicity `m ≥ 1` (`f ≠ 0`, `ordMax f = m`,
`ordMax f' = m`) at an aligned `dim Dir = 2` regular system `(u, v, z)` (`directrix (in_m f) =
span {e₁, e₂}`), the residue-field map `ResidueField.map φ` is surjective, `dim Dir(in_m f') = 2`
(provided `dim Dir(in_m f') ≠ 3`), and there exist `a₁, a₂ ∈ A` and a regular system `(u', v', z')`
of `A'` with:
1. `φ u = u'`, `φ v = u' * (v' + φ a₁ * u')`, `φ z = u' * (z' + φ a₂ * u')`,
2. `φ f = u_f' * u' ^ m * f'` for a unit `u_f'`,
3. `directrix (initialForm f') = span {e₁, e₂}` in `(u', v', z')`. -/
theorem pointBlowup_dim2_aligned_step
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    (hdim : ringKrullDim A = 3) (hdim' : ringKrullDim A' = 3)
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    {m : ℕ} (hm : 1 ≤ m) {f : A} {f' : A'}
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m) (hord' : ordMax f' = m)
    {a : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    {P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))}
    [P.IsMaximal] (hP_over : P.comap (algebraMap A
      ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (e : Localization.AtPrime P ≃+* A') {u_f : A'} (hu_f : IsUnit u_f)
    (φ : A →+* A') [IsLocalHom φ]
    (hφ_eq : φ = e.toRingHom.comp
      ((algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a)))))
    (hf_eq : φ f = u_f * φ a ^ m * f')
    (hdir_span : directrix (initialForm hdim hspan m (hord ▸ mem_maximalIdeal_pow_ordMax hf0)) =
      Submodule.span (ResidueField A)
        ({![(0 : ResidueField A), 1, 0], ![(0 : ResidueField A), 0, 1]} : Set _))
    (hnot3' : ∀ {x' y' w' : A'} (hsp' : Ideal.span {x', y', w'} = maximalIdeal A'),
      Module.finrank (ResidueField A')
        (directrix (initialForm hdim' hsp' m (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0))) ≠ 3) :
    Function.Surjective (ResidueField.map φ) ∧
    ∃ (u' v' z' : A') (hspan' : Ideal.span {u', v', z'} = maximalIdeal A')
      (a₁ a₂ : A) (u_f' : A'),
      IsUnit u_f' ∧
      φ u = u' ∧ φ v = u' * (v' + φ a₁ * u') ∧ φ z = u' * (z' + φ a₂ * u') ∧
      φ f = u_f' * u' ^ m * f' ∧
      directrix (initialForm hdim' hspan' m (hord' ▸ mem_maximalIdeal_pow_ordMax hf'0)) =
        Submodule.span (ResidueField A')
          ({![(0 : ResidueField A'), 1, 0], ![(0 : ResidueField A'), 0, 1]} : Set _) := by
  classical
  have hf_m : f ∈ maximalIdeal A ^ m := hord ▸ mem_maximalIdeal_pow_ordMax hf0
  have hf'_m : f' ∈ maximalIdeal A' ^ m := hord' ▸ mem_maximalIdeal_pow_ordMax hf'0
  let k := ResidueField A
  let k' := ResidueField A'
  have hdir2 : Module.finrank k (directrix (initialForm hdim hspan m hf_m)) = 2 := by
    rw [hdir_span]
    let e₁ : Fin 3 → k := ![0, 1, 0]
    let e₂ : Fin 3 → k := ![0, 0, 1]
    have hli : LinearIndependent k ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h1 : g 0 * 1 + g 1 * 0 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 1
      have h2 : g 0 * 0 + g 1 * 1 = 0 := by simpa [Fin.sum_univ_two, e₁, e₂] using congrFun hg 2
      fin_cases i
      · simpa using h1
      · simpa using h2
    have hspan_eq : Submodule.span k ({e₁, e₂} : Set (Fin 3 → k)) =
        Submodule.span k (Set.range ![e₁, e₂]) := by
      congr 1; ext t; simp; tauto
    rw [hspan_eq, finrank_span_eq_card hli]; simp
  obtain ⟨hsurj, v₁', z₁', u_f', hu'0, hspan₁', hu_f', hφv₁, hφz₁, hf_eq'⟩ :=
    pointBlowup_dim2_unshifted_chart hdim hspan hm hf0 hf'0 hord hord' ha_m ha_2 hP_over e hu_f
      φ hφ_eq hf_eq hdir_span
  let u' : A' := φ u
  have hspan_rot : Ideal.span ({v, z, u} : Set A) = maximalIdeal A := by
    rw [show ({v, z, u} : Set A) = {u, v, z} by ext t; simp; tauto, hspan]
  have hspan₁'_rot : Ideal.span ({v₁', z₁', u'} : Set A') = maximalIdeal A' := by
    rw [show ({v₁', z₁', u'} : Set A') = {u', v₁', z₁'} by ext t; simp; tauto, hspan₁']
  have hdir2_rot : Module.finrank k (directrix (initialForm hdim hspan_rot m hf_m)) = 2 := by
    rw [← finrank_directrix_initialForm_eq_of_span_eq hdim hspan hspan_rot hf_m]; exact hdir2
  have hge2' : 2 ≤ Module.finrank k' (directrix (initialForm hdim' hspan₁'_rot m hf'_m)) :=
    (finrank_directrix_pointBlowup_ge_two_of_eq_two hdim hdim' hspan_rot hspan₁'_rot φ hsurj
      (c₁ := 0) (c₂ := 0) (by simpa using hφv₁) (by simpa using hφz₁) rfl
      (u_f := hu_f'.unit) hf_m hf'_m (by simpa using hf_eq') hdir2_rot).1
  have hdir2' : Module.finrank k' (directrix (initialForm hdim' hspan₁' m hf'_m)) = 2 := by
    have hle3 : Module.finrank k' (directrix (initialForm hdim' hspan₁' m hf'_m)) ≤ 3 := by
      have h := Submodule.finrank_le (directrix (initialForm hdim' hspan₁' m hf'_m))
      rwa [Module.finrank_fin_fun] at h
    have hge2 : 2 ≤ Module.finrank k' (directrix (initialForm hdim' hspan₁' m hf'_m)) := by
      rw [← finrank_directrix_initialForm_eq_of_span_eq hdim' hspan₁'_rot hspan₁' hf'_m]
      exact hge2'
    have hne3 : Module.finrank k' (directrix (initialForm hdim' hspan₁' m hf'_m)) ≠ 3 :=
      hnot3' hspan₁'
    omega
  -- Show `in_m(u_f' * f')|_{X 0 = 0} = in_m(f).map (ResidueField.map φ)` (with `X 0 ↦ 0`),
  -- hence `directrix (in_m f')` projects isomorphically onto `Fin 2 → k'`!
  let F := initialForm hdim hspan m hf_m
  let F' := initialForm hdim' hspan₁' m hf'_m
  let F'_uf := initialForm hdim' hspan₁' m (Ideal.mul_mem_left _ u_f' hf'_m)
  have hF_in_12 : F ∈ Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} :
      Set (MvPolynomial (Fin 3) k)) := by
    have hmem := (mem_adjoin_linForm_iff F (directrix F)).mpr (le_refl _)
    rw [hdir_span] at hmem
    refine Algebra.adjoin_le ?_ hmem
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hlin : lipLinF (r₁ • ![(0 : k), 1, 0] + r₂ • ![(0 : k), 0, 1]) =
        C r₁ * X 1 + C r₂ * X 2 := by
      change ∑ j : Fin 3, C _ * X j = _; simp [Fin.sum_univ_three]
    rw [hlin]
    change (C r₁ : MvPolynomial (Fin 3) k) * X 1 + C r₂ * X 2 ∈
      Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} : Set (MvPolynomial (Fin 3) k))
    rw [← algebraMap_eq]
    exact Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₁) (Algebra.subset_adjoin (Or.inl rfl)))
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₂) (Algebra.subset_adjoin (Or.inr rfl)))
  -- Lift `F` to a homogeneous `P_S` depending ONLY on `X 1, X 2`:
  have hF_s0 : ∀ s ∈ F.support, s 0 = 0 := by
    intro s hs
    have hzero : ∀ p ∈ Algebra.adjoin k ({X (1 : Fin 3), X (2 : Fin 3)} :
        Set (MvPolynomial (Fin 3) k)), ∀ t ∈ p.support, t 0 = 0 := by
      intro p hp
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
      · rintro _ (rfl | rfl) t ht
        · have : t = Finsupp.single 1 1 := by
            by_contra h; exact mem_support_iff.mp ht (by simp [MvPolynomial.coeff_X, Ne.symm h])
          simp [this]
        · have : t = Finsupp.single 2 1 := by
            by_contra h; exact mem_support_iff.mp ht (by simp [MvPolynomial.coeff_X, Ne.symm h])
          simp [this]
      · intro r t ht
        have : t = 0 := by
          by_contra h; exact mem_support_iff.mp ht (by simp [coeff_C, Ne.symm h])
        simp [this]
      · intro p₁ p₂ _ _ ih₁ ih₂ t ht
        rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h1 | h2
        · exact ih₁ t h1
        · exact ih₂ t h2
      · intro p₁ p₂ _ _ ih₁ ih₂ t ht
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ht)
        simp [ih₁ t₁ ht₁, ih₂ t₂ ht₂]
    exact hzero F hF_in_12 s hs
  let P_S : MvPolynomial (Fin 3) A := ∑ s ∈ F.support, monomial s (residueSection A (F.coeff s))
  have hPS_hom : P_S.IsHomogeneous m := IsHomogeneous.sum _ _ _ fun s hs ↦
    isHomogeneous_monomial (R := A) _ (by
      rw [Finsupp.degree_eq_weight_one]
      exact initialForm_isHomogeneous hdim hspan m hf_m (mem_support_iff.mp hs))
  have hPS_map : MvPolynomial.map (residue A) P_S = F := by
    dsimp only [P_S]; rw [map_sum]; conv_rhs => rw [F.as_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_monomial, residue_residueSection]
  have hsub_P := sub_eval_lift_mem_pow_succ hdim hspan hf_m hPS_hom hPS_map
  -- Push `f - eval P_S ∈ 𝔪^{m+1}` through `φ` and cancel `u'^m`!
  have hφm_le : (maximalIdeal A).map φ ≤ Ideal.span ({u'} : Set A') := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨t, (rfl | rfl | rfl), rfl⟩
    · exact Ideal.subset_span rfl
    · rw [hφv₁]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [hφz₁]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hφ_sub : φ (f - eval (paramTuple u v z) P_S) ∈ Ideal.span ({u'} : Set A') ^ (m + 1) :=
    pow_le_pow_left' hφm_le (m + 1) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hsub_P)
  have hφ_eval : φ (eval (paramTuple u v z) P_S) =
      u' ^ m * eval (paramTuple u' v₁' z₁') (MvPolynomial.map φ P_S) := by
    dsimp only [P_S]
    rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 := hF_s0 s hs
    have hs_deg : s 1 + s 2 = m := by
      have h1 := initialForm_isHomogeneous hdim hspan m hf_m (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
      simpa [hs0] using h1
    rw [map_monomial, eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two, hs0, pow_zero, one_mul,
      map_mul, map_pow, hφv₁, hφz₁, mul_pow]
    calc φ (residueSection A (F.coeff s)) * ((u' ^ s 1 * v₁' ^ s 1) * (u' ^ s 2 * z₁' ^ s 2))
        = u' ^ (s 1 + s 2) * (φ (residueSection A (F.coeff s)) * (v₁' ^ s 1 * z₁' ^ s 2)) := by
          rw [pow_add]; ring
      _ = u' ^ m * (φ (residueSection A (F.coeff s)) * (v₁' ^ s 1 * z₁' ^ s 2)) := by rw [hs_deg]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hφ_sub
  obtain ⟨r_u, hr_u⟩ := hφ_sub
  have huf'_diff :
      u_f' * f' - eval (paramTuple u' v₁' z₁') (MvPolynomial.map φ P_S) = u' * r_u := by
    apply mul_left_cancel₀ (pow_ne_zero m hu'0)
    have h1 : u' ^ m * (u_f' * f' - eval (paramTuple u' v₁' z₁') (MvPolynomial.map φ P_S)) =
        φ (f - eval (paramTuple u v z) P_S) := by
      rw [map_sub, hf_eq', hφ_eval]; ring
    rw [h1, hr_u, pow_succ]; ring
  -- Look at `aeval ![0, X 1, X 2] F'_uf`: it equals `MvPolynomial.map (ResidueField.map φ) F`!
  have hF'_uf_mod : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) k') F'_uf =
      MvPolynomial.map (ResidueField.map φ) F := by
    have hru_mem : u' * r_u ∈ maximalIdeal A' ^ m := by
      rw [← huf'_diff]
      refine sub_mem (Ideal.mul_mem_left _ _ hf'_m) ?_
      rw [(MvPolynomial.map φ P_S).as_sum, map_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hsP : s ∈ P_S.support := MvPolynomial.support_map_subset φ P_S hs
      have hdeg : s 0 + s 1 + s 2 = m := by
        have h1 := hPS_hom (mem_support_iff.mp hsP)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
        simpa using h1
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      refine Ideal.mul_mem_left _ _ ?_
      have h0m : u' ∈ maximalIdeal A' := hspan₁' ▸ Ideal.subset_span (Or.inl rfl)
      have h1m : v₁' ∈ maximalIdeal A' := hspan₁' ▸ Ideal.subset_span (Or.inr (Or.inl rfl))
      have h2m : z₁' ∈ maximalIdeal A' := hspan₁' ▸ Ideal.subset_span (Or.inr (Or.inr rfl))
      rw [← hdeg, pow_add, pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow h0m _)
        (Ideal.pow_mem_pow h1m _)) (Ideal.pow_mem_pow h2m _)
    have hr_u_m1 : r_u ∈ maximalIdeal A' ^ (m - 1) := by
      by_contra hnot
      have hru0 : r_u ≠ 0 := fun h0 ↦ hnot (h0 ▸ Ideal.zero_mem _)
      have hlt : ordMax r_u < m - 1 := by
        by_contra hge; push Not at hge
        exact hnot (Ideal.pow_le_pow_right hge (mem_maximalIdeal_pow_ordMax hru0))
      have hord_u : ordMax u' = 1 := by
        have hu_m : u' ∈ maximalIdeal A' := hspan₁' ▸ Ideal.subset_span (Or.inl rfl)
        have hu_2 : u' ∉ maximalIdeal A' ^ 2 := fun h2 ↦ by
          have h0 := (initialForm_eq_zero_iff hdim' hspan₁' 1 (by rwa [pow_one])).mpr h2
          have hX := initialForm_eq_of_sub_eval_mem hdim' hspan₁' (by rwa [pow_one])
            (isHomogeneous_X A' (0 : Fin 3)) (by simp [u'])
          have hX0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) k') = 0 := by
            simpa using hX.symm.trans h0
          have hc := congrArg (fun p : MvPolynomial (Fin 3) k' ↦ p.coeff (Finsupp.single 0 1)) hX0
          simp [coeff_X] at hc
        exact le_antisymm
          (Nat.le_of_lt_succ (lt_of_not_ge fun hge ↦ hu_2 (Ideal.pow_le_pow_right hge
            (mem_maximalIdeal_pow_ordMax hu'0))))
          (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
            have := notMem_maximalIdeal_pow_ordMax_succ hu'0
            rw [h0, zero_add, pow_one] at this; exact this hu_m)
      have hord_mul : ordMax (u' * r_u) = 1 + ordMax r_u := by
        rw [← hord_u]; exact ordMax_mul hu'0 hru0
      have hge_m : m ≤ ordMax (u' * r_u) := by
        by_contra hlt2; push Not at hlt2
        exact notMem_maximalIdeal_pow_ordMax_succ (mul_ne_zero hu'0 hru0)
          (Ideal.pow_le_pow_right hlt2 hru_mem)
      omega
    -- Lift `in_{m-1}(r_u)` to homogeneous `R_S` so `u' * r_u - eval (X 0 * R_S) ∈ 𝔪'^{m+1}`.
    let G_r := initialForm hdim' hspan₁' (m - 1) hr_u_m1
    let R_S : MvPolynomial (Fin 3) A' :=
      ∑ s ∈ G_r.support, monomial s (residueSection A' (G_r.coeff s))
    have hRS_hom : R_S.IsHomogeneous (m - 1) := IsHomogeneous.sum _ _ _ fun s hs ↦
      isHomogeneous_monomial (R := A') _ (by
        rw [Finsupp.degree_eq_weight_one]
        exact initialForm_isHomogeneous hdim' hspan₁' (m - 1) hr_u_m1 (mem_support_iff.mp hs))
    have hRS_map : MvPolynomial.map (residue A') R_S = G_r := by
      dsimp only [R_S]; rw [map_sum]; conv_rhs => rw [G_r.as_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_monomial, residue_residueSection]
    have hsub_R := sub_eval_lift_mem_pow_succ hdim' hspan₁' hr_u_m1 hRS_hom hRS_map
    have hcomb_hom : (MvPolynomial.map φ P_S + X 0 * R_S).IsHomogeneous m := by
      refine IsHomogeneous.add ?_ ?_
      · exact hPS_hom.map φ
      · have h1 := (isHomogeneous_X A' (0 : Fin 3)).mul hRS_hom
        rwa [Nat.add_sub_cancel' hm] at h1
    have hcomb_sub : u_f' * f' - eval (paramTuple u' v₁' z₁') (MvPolynomial.map φ P_S + X 0 * R_S) ∈
        maximalIdeal A' ^ (m + 1) := by
      rw [map_add, map_mul, eval_X, paramTuple_zero,
        show u_f' * f' - (eval (paramTuple u' v₁' z₁') (MvPolynomial.map φ P_S) +
          u' * eval (paramTuple u' v₁' z₁') R_S) =
          u' * (r_u - eval (paramTuple u' v₁' z₁') R_S) by linear_combination huf'_diff]
      have hpow : maximalIdeal A' ^ (m + 1) = maximalIdeal A' * maximalIdeal A' ^ (m - 1 + 1) := by
        rw [Nat.sub_add_cancel hm, pow_succ']
      rw [hpow]
      exact Ideal.mul_mem_mul (hspan₁' ▸ Ideal.subset_span (Or.inl rfl)) hsub_R
    have hF'_uf_eq := initialForm_eq_of_sub_eval_mem hdim' hspan₁' (Ideal.mul_mem_left _ u_f' hf'_m)
      hcomb_hom hcomb_sub
    dsimp only [F'_uf]
    rw [hF'_uf_eq, map_add, map_mul, map_X, map_add, map_mul, aeval_X]
    simp only [Matrix.cons_val_zero, zero_mul, add_zero]
    have hmap_comp : MvPolynomial.map (residue A') (MvPolynomial.map φ P_S) =
        MvPolynomial.map (ResidueField.map φ) F := by
      rw [← hPS_map, MvPolynomial.map_map, MvPolynomial.map_map]
      congr 1
    rw [hmap_comp]
    -- Since `s 0 = 0` on `F.support`, `aeval ![0, X 1, X 2]` fixes `map (ResidueField.map φ) F`.
    conv_rhs => rw [(MvPolynomial.map (ResidueField.map φ) F).as_sum]
    conv_lhs => rw [(MvPolynomial.map (ResidueField.map φ) F).as_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : s 0 = 0 := hF_s0 s (MvPolynomial.support_map_subset (ResidueField.map φ) F hs)
    rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, Fin.prod_univ_three]
    simp [hs0]; rfl
  -- Now project `directrix F'` via `π (x₀, x₁, x₂) = (x₁, x₂)` onto `Fin 2 → k'`!
  let π : (Fin 3 → k') →ₗ[k'] (Fin 2 → k') :=
    { toFun := fun v i ↦ v (Fin.succ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hF'_uf_eq_mul : F'_uf = C (residue A' u_f') * F' :=
    initialForm_unit_mul hdim' hspan₁' hf'_m hu_f'.unit
  have hdir_uf : directrix F'_uf = directrix F' := by
    rw [hF'_uf_eq_mul]
    have hne : residue A' u_f' ≠ 0 := fun h0 ↦
      (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0) hu_f'
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← mem_adjoin_linForm_iff]
      have h1 := (mem_adjoin_linForm_iff F' (directrix F')).mpr (le_refl _)
      rw [← algebraMap_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h1
    · exact finrank_directrix_C_mul hne F'
  have hπ_surj : Submodule.map π (directrix F') = ⊤ := by
    let W0 : Submodule k' (Fin 3 → k') :=
      (Submodule.map π (directrix F')).comap π ⊓
        LinearMap.ker (LinearMap.proj (0 : Fin 3) : (Fin 3 → k') →ₗ[k'] k')
    have hF_map_in : MvPolynomial.map (ResidueField.map φ) F ∈
        Algebra.adjoin k' (lipLinF '' (W0 : Set (Fin 3 → k'))) := by
      rw [← hF'_uf_mod]
      have hmem := (mem_adjoin_linForm_iff F'_uf (directrix F'_uf)).mpr (le_refl _)
      rw [hdir_uf] at hmem
      have hle : (Algebra.adjoin k' (lipLinF '' (directrix F' : Set (Fin 3 → k')))).map
          (aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) k')) ≤
          Algebra.adjoin k' (lipLinF '' (W0 : Set (Fin 3 → k'))) := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hlv : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) k') (lipLinF v) =
            lipLinF ![0, v 1, v 2] := by
          change aeval _ (∑ i : Fin 3, C (v i) * X i) = ∑ i : Fin 3, C _ * X i
          simp [Fin.sum_univ_three]
        rw [hlv]
        refine Algebra.subset_adjoin ⟨![0, v 1, v 2], ⟨⟨v, hv, ?_⟩, ?_⟩, rfl⟩
        · ext i; fin_cases i <;> rfl
        · rfl
      exact hle ⟨F'_uf, hmem, rfl⟩
    have hfin_map :
        Module.finrank k' (directrix (MvPolynomial.map (ResidueField.map φ) F)) = 2 := by
      let e_res : k ≃+* k' :=
        RingEquiv.ofBijective (ResidueField.map φ) ⟨(ResidueField.map φ).injective, hsurj⟩
      have heq : MvPolynomial.map (ResidueField.map φ) F = MvPolynomial.map e_res.toRingHom F := rfl
      rw [heq, finrank_directrix_map_ringEquiv e_res F]; exact hdir2
    have hle_W0 : directrix (MvPolynomial.map (ResidueField.map φ) F) ≤ W0 :=
      (mem_adjoin_linForm_iff _ W0).mp hF_map_in
    have hfin_W0_le :
        Module.finrank k' W0 ≤ Module.finrank k' (Submodule.map π (directrix F')) := by
      let resπ : W0 →ₗ[k'] Submodule.map π (directrix F') :=
        { toFun := fun w ↦ ⟨π w.1, w.2.1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective resπ := by
        rw [injective_iff_map_eq_zero]; intro ⟨w, hw1, hw0⟩ h0
        apply Subtype.ext; ext i; fin_cases i
        · exact hw0
        · exact congrFun (congrArg Subtype.val h0) 0
        · exact congrFun (congrArg Subtype.val h0) 1
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hge2_map : 2 ≤ Module.finrank k' (Submodule.map π (directrix F')) :=
      (hfin_map ▸ Submodule.finrank_mono hle_W0).trans hfin_W0_le
    have hle2_map : Module.finrank k' (Submodule.map π (directrix F')) ≤ 2 := by
      have := Submodule.finrank_le (Submodule.map π (directrix F'))
      simpa [Module.finrank_fin_fun] using this
    exact Submodule.eq_top_of_finrank_eq (by
      simpa [Module.finrank_fin_fun] using le_antisymm hle2_map hge2_map)
  -- Extract `(-c₁, 1, 0), (-c₂, 0, 1) ∈ directrix F'` from surjectivity of `π` on `directrix F'`!
  obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ :=
    Submodule.mem_map.mp (hπ_surj.symm ▸ Submodule.mem_top : ![(1 : k'), 0] ∈ _)
  obtain ⟨w₂, hw₂_mem, hw₂_eq⟩ :=
    Submodule.mem_map.mp (hπ_surj.symm ▸ Submodule.mem_top : ![(0 : k'), 1] ∈ _)
  have hw₁_1 : w₁ 1 = 1 := congrFun hw₁_eq 0
  have hw₁_2 : w₁ 2 = 0 := congrFun hw₁_eq 1
  have hw₂_1 : w₂ 1 = 0 := congrFun hw₂_eq 0
  have hw₂_2 : w₂ 2 = 1 := congrFun hw₂_eq 1
  obtain ⟨α₁, hα₁⟩ := hsurj (-w₁ 0)
  obtain ⟨α₂, hα₂⟩ := hsurj (-w₂ 0)
  let a₁ : A := residueSection A α₁
  let a₂ : A := residueSection A α₂
  have ha₁_res : residue A' (φ a₁) = -w₁ 0 := by
    rw [← ResidueField.map_residue, residue_residueSection, hα₁]
  have ha₂_res : residue A' (φ a₂) = -w₂ 0 := by
    rw [← ResidueField.map_residue, residue_residueSection, hα₂]
  let v' : A' := v₁' - φ a₁ * u'
  let z' : A' := z₁' - φ a₂ * u'
  have hφv' : φ v = u' * (v' + φ a₁ * u') := by rw [hφv₁]; dsimp only [v']; ring
  have hφz' : φ z = u' * (z' + φ a₂ * u') := by rw [hφz₁]; dsimp only [z']; ring
  have hspan' : Ideal.span ({u', v', z'} : Set A') = maximalIdeal A' := by
    rw [← hspan₁']; apply le_antisymm <;> rw [Ideal.span_le]
    · rintro t (ht | ht | ht)
      · rw [ht]; exact Ideal.subset_span (Or.inl rfl)
      · rw [ht]; exact sub_mem (Ideal.subset_span (Or.inr (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      · rw [ht]; exact sub_mem (Ideal.subset_span (Or.inr (Or.inr rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    · rintro t (ht | ht | ht)
      · rw [ht]; exact Ideal.subset_span (Or.inl rfl)
      · rw [ht, show v₁' = v' + φ a₁ * u' by dsimp only [v']; ring]
        exact add_mem (Ideal.subset_span (Or.inr (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      · rw [ht, show z₁' = z' + φ a₂ * u' by dsimp only [z']; ring]
        exact add_mem (Ideal.subset_span (Or.inr (Or.inr rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
  -- Compute `directrix (initialForm hdim' hspan' m hf'_m) = span {e₁, e₂}`!
  have hdir_span' : directrix (initialForm hdim' hspan' m hf'_m) =
      Submodule.span k' ({![(0 : k'), 1, 0], ![(0 : k'), 0, 1]} : Set _) := by
    let T_mat : Matrix (Fin 3) (Fin 3) A' :=
      ![![1, 0, 0], ![φ a₁, 1, 0], ![φ a₂, 0, 1]]
    have hT : ∀ i, paramTuple u' v₁' z₁' i = ∑ j, T_mat i j * paramTuple u' v' z' j := fun i ↦ by
      fin_cases i
      · simp [T_mat, Fin.sum_univ_three]
      · simp [T_mat, Fin.sum_univ_three, v']
      · simp [T_mat, Fin.sum_univ_three, z']
    have hinit_T : initialForm hdim' hspan' m hf'_m =
        aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue A' (T_mat i j)) * X j) F' :=
      initialForm_change_of_vars hdim' hspan' hspan₁' T_mat hT hf'_m
    have hdir_w12 : directrix F' = Submodule.span k' ({w₁, w₂} : Set (Fin 3 → k')) := by
      apply (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact hw₁_mem
        · exact hw₂_mem
      · have hli : LinearIndependent k' ![w₁, w₂] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i
          have h1 := congrFun hg 1; have h2 := congrFun hg 2
          simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, hw₁_1, hw₁_2, hw₂_1, hw₂_2, mul_one,
            mul_zero, add_zero, zero_add] at h1 h2
          fin_cases i
          · exact h1
          · exact h2
        have hsp : Submodule.span k' ({w₁, w₂} : Set (Fin 3 → k')) =
            Submodule.span k' (Set.range ![w₁, w₂]) := by
          congr 1; ext t; simp; tauto
        rw [hsp, finrank_span_eq_card hli, hdir2']; simp
    let W_new : Submodule k' (Fin 3 → k') :=
      Submodule.span k' ({![(0 : k'), 1, 0], ![(0 : k'), 0, 1]} : Set _)
    have hmem_new : initialForm hdim' hspan' m hf'_m ∈
        Algebra.adjoin k' (lipLinF '' (W_new : Set (Fin 3 → k'))) := by
      rw [hinit_T]
      have hF'_mem := (mem_adjoin_linForm_iff F' (directrix F')).mpr (le_refl _)
      rw [hdir_w12] at hF'_mem
      have hle : (Algebra.adjoin k' (lipLinF '' (Submodule.span k' ({w₁, w₂} : Set _) : Set _))).map
          (aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue A' (T_mat i j)) * X j)) ≤
          Algebra.adjoin k' (lipLinF '' (W_new : Set (Fin 3 → k'))) := by
        rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp hw
        have hlin_w1 : aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue A' (T_mat i j)) * X j)
            (lipLinF w₁) = X 1 := by
          change aeval _ (∑ i : Fin 3, C (w₁ i) * X i) = X 1
          simp only [Fin.sum_univ_three, map_add, map_mul, aeval_C, aeval_X, T_mat,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_one, map_zero, ha₁_res, ha₂_res, hw₁_1, hw₁_2]
          rw [MvPolynomial.algebraMap_eq, map_neg (f := C)]; ring
        have hlin_w2 : aeval (fun i : Fin 3 ↦ ∑ j : Fin 3, C (residue A' (T_mat i j)) * X j)
            (lipLinF w₂) = X 2 := by
          change aeval _ (∑ i : Fin 3, C (w₂ i) * X i) = X 2
          simp only [Fin.sum_univ_three, map_add, map_mul, aeval_C, aeval_X, T_mat,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_one, map_zero, ha₁_res, ha₂_res, hw₂_1, hw₂_2]
          rw [MvPolynomial.algebraMap_eq,
            show (C (-w₂ 0) : MvPolynomial (Fin 3) k') = -C (w₂ 0) from map_neg _ _]; ring
        have hlin_comb : lipLinF (r₁ • w₁ + r₂ • w₂) = C r₁ * lipLinF w₁ + C r₂ * lipLinF w₂ := by
          change ∑ i : Fin 3, C _ * X i = C r₁ * (∑ i : Fin 3, C _ * X i) +
            C r₂ * (∑ i : Fin 3, C _ * X i)
          simp [Fin.sum_univ_three]; ring
        rw [hlin_comb, map_add, map_mul, map_mul, aeval_C, aeval_C, hlin_w1, hlin_w2]
        have hX1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) k') ∈
            Algebra.adjoin k' (lipLinF '' (W_new : Set _)) := by
          have : lipLinF ![(0 : k'), 1, 0] = X 1 := by
            change ∑ i : Fin 3, C _ * X i = X 1; simp [Fin.sum_univ_three]
          rw [← this]
          exact Algebra.subset_adjoin ⟨![0, 1, 0], Submodule.subset_span (Or.inl rfl), rfl⟩
        have hX2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) k') ∈
            Algebra.adjoin k' (lipLinF '' (W_new : Set _)) := by
          have : lipLinF ![(0 : k'), 0, 1] = X 2 := by
            change ∑ i : Fin 3, C _ * X i = X 2; simp [Fin.sum_univ_three]
          rw [← this]
          exact Algebra.subset_adjoin ⟨![0, 0, 1], Submodule.subset_span (Or.inr rfl), rfl⟩
        exact Subalgebra.add_mem _
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₁) hX1)
          (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r₂) hX2)
      exact hle ⟨F', hF'_mem, rfl⟩
    have hle_new : directrix (initialForm hdim' hspan' m hf'_m) ≤ W_new :=
      (mem_adjoin_linForm_iff _ W_new).mp hmem_new
    apply Submodule.eq_of_le_of_finrank_eq hle_new
    have hfin_lhs : Module.finrank k' (directrix (initialForm hdim' hspan' m hf'_m)) = 2 := by
      rw [← finrank_directrix_initialForm_eq_of_span_eq hdim' hspan₁' hspan' hf'_m]; exact hdir2'
    have hfin_rhs : Module.finrank k' W_new ≤ 2 := by
      calc Module.finrank k' W_new
          ≤ ({![(0 : k'), 1, 0], ![(0 : k'), 0, 1]} : Set (Fin 3 → k')).toFinset.card :=
            finrank_span_le_card _
        _ ≤ 2 := by simp
    exact le_antisymm (Submodule.finrank_mono hle_new) (hfin_lhs ▸ hfin_rhs)
  exact ⟨hsurj, u', v', z', hspan', a₁, a₂, u_f', hu_f', rfl, hφv', hφz', hf_eq', hdir_span'⟩

end PointDimTwoStep

section NoInfiniteDimTwoChain

private lemma map_maximalIdeal_adicCompletion_le_span_u {A A' : Type u} [CommRing A] [CommRing A']
    [IsRegularLocalRing A] [IsRegularLocalRing A']
    {u v z : A} (hspan : Ideal.span {u, v, z} = maximalIdeal A)
    (φ : A →+* A') [IsLocalHom φ] {u' : A'}
    (hφu : φ u = u') (hφv : ∃ w, φ v = u' * w) (hφz : ∃ w, φ z = u' * w) :
    (maximalIdeal (AdicCompletion (maximalIdeal A) A)).map (completeChainAdicMap φ) ≤
      Ideal.span ({algebraMap A' (AdicCompletion (maximalIdeal A') A') u'} : Set _) := by
  have hmap : (maximalIdeal A).map
      ((completeChainAdicMap φ).comp (algebraMap A (AdicCompletion (maximalIdeal A) A))) =
      (Ideal.span ({u, v, z} : Set A)).map
        ((completeChainAdicMap φ).comp (algebraMap A (AdicCompletion (maximalIdeal A) A))) :=
    congrArg (Ideal.map _) hspan.symm
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hmap, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, (rfl | rfl | rfl), rfl⟩
  · simp only [RingHom.comp_apply, completeChainAdicMap_of, hφu]
    exact Ideal.subset_span rfl
  · obtain ⟨w, hw⟩ := hφv
    simp only [RingHom.comp_apply, completeChainAdicMap_of, hw, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · obtain ⟨w, hw⟩ := hφz
    simp only [RingHom.comp_apply, completeChainAdicMap_of, hw, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private lemma residueField_completeChainAdicMap_surjective
    {A A' : Type u} [CommRing A] [CommRing A']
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
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x0
  change ResidueField.map (completeChainAdicMap φ)
      (ResidueField.map (algebraMap A _) (residue A a)) =
    ResidueField.map (algebraMap A' _) (ResidueField.map φ (residue A a))
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
    ResidueField.map_residue, completeChainAdicMap_of]

private lemma span_shift_eq_maximalIdeal {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {u v z dv dz : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    Ideal.span ({u, v + u * dv, z + u * dz} : Set S) = maximalIdeal S := by
  rw [← hspan]; apply le_antisymm <;> rw [Ideal.span_le]
  · rintro t (rfl | rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact add_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · exact add_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rintro t (ht | ht | ht)
    · rw [ht]; exact Ideal.subset_span (by simp)
    · rw [ht, show v = (v + u * dv) - u * dv by ring]
      exact sub_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [ht, show z = (z + u * dz) - u * dz by ring]
      exact sub_mem (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

private lemma formal_coord_straighten
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (u : ∀ n, A n) (hφu : ∀ n, φ n (u n) = u (n + 1))
    (huh_m : ∀ n, algebraMap (A n) (AdicCompletion (maximalIdeal (A n)) (A n)) (u n) ∈
      maximalIdeal (AdicCompletion (maximalIdeal (A n)) (A n)))
    (ΦHat : ∀ n, AdicCompletion (maximalIdeal (A 0)) (A 0) →+*
      AdicCompletion (maximalIdeal (A n)) (A n))
    (hΦHat_loc : ∀ n, IsLocalHom (ΦHat n))
    (hΦHat_succ : ∀ n x, ΦHat (n + 1) x = completeChainAdicMap (φ n) (ΦHat n x))
    (hΦHat_surj : ∀ n,
      Function.Surjective (@ResidueField.map _ _ _ _ _ _ (ΦHat n) (hΦHat_loc n)))
    (hφHat_m_le : ∀ n,
      (maximalIdeal (AdicCompletion (maximalIdeal (A n)) (A n))).map
        (completeChainAdicMap (φ n)) ≤
        Ideal.span ({(algebraMap (A (n + 1))
          (AdicCompletion (maximalIdeal (A (n + 1))) (A (n + 1))) (u (n + 1)))} : Set _))
    (w c : ∀ n, A n)
    (hφw : ∀ n, φ n (w n) = u (n + 1) * (w (n + 1) + φ n (c n) * u (n + 1))) :
    ∃ (W : ∀ n, AdicCompletion (maximalIdeal (A n)) (A n)),
      (∀ n, ∃ t : AdicCompletion (maximalIdeal (A n)) (A n),
        W n = algebraMap (A n) (AdicCompletion (maximalIdeal (A n)) (A n)) (w n) +
          algebraMap (A n) (AdicCompletion (maximalIdeal (A n)) (A n)) (u n) * t) ∧
      (∀ n, completeChainAdicMap (φ n) (W n) =
        algebraMap (A (n + 1)) (AdicCompletion (maximalIdeal (A (n + 1))) (A (n + 1))) (u (n + 1)) *
          W (n + 1)) := by
  classical
  let Â : ℕ → Type u := fun n ↦ AdicCompletion (maximalIdeal (A n)) (A n)
  let ι : ∀ n, A n →+* Â n := fun n ↦ algebraMap (A n) (Â n)
  let φHat : ∀ n, Â n →+* Â (n + 1) := fun n ↦ completeChainAdicMap (φ n)
  let uh : ∀ n, Â n := fun n ↦ ι n (u n)
  let stepPair : ∀ n (δ : Â n),
      { p : Â 0 × Â (n + 1) // φHat n (ι n (c n) + δ - ΦHat n p.1) = uh (n + 1) * p.2 } :=
    fun n δ ↦
      have _ : IsLocalHom (ΦHat n) := hΦHat_loc n
      let d_ex := hΦHat_surj n (residue (Â n) (ι n (c n) + δ))
      let d_0 : Â 0 := residueSection (Â 0) d_ex.choose
      have hd_m : ι n (c n) + δ - ΦHat n d_0 ∈ maximalIdeal (Â n) := by
        rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
        rw [(ResidueField.map_residue (ΦHat n) d_0).symm, residue_residueSection, d_ex.choose_spec]
      have hdiv : φHat n (ι n (c n) + δ - ΦHat n d_0) ∈
          Ideal.span ({uh (n + 1)} : Set (Â (n + 1))) :=
        hφHat_m_le n (Ideal.mem_map_of_mem _ hd_m)
      ⟨(d_0, (Ideal.mem_span_singleton.mp hdiv).choose),
        (Ideal.mem_span_singleton.mp hdiv).choose_spec⟩
  let δ : ∀ n, Â n := Nat.rec (0 : Â 0) fun n cur ↦ (stepPair n cur).1.2
  let d : ℕ → Â 0 := fun n ↦ (stepPair n (δ n)).1.1
  have hδ_spec : ∀ n,
      φHat n (ι n (c n) + δ n - ΦHat n (d n)) = uh (n + 1) * δ (n + 1) := fun n ↦
    (stepPair n (δ n)).2
  let wtilde : ∀ n, Â n := fun n ↦ ι n (w n) + uh n ^ 2 * δ n
  have hφ_wtilde : ∀ n,
      φHat n (wtilde n) =
        uh (n + 1) * (wtilde (n + 1) + ΦHat (n + 1) (d n) * uh (n + 1)) := fun n ↦ by
    dsimp only [wtilde]
    rw [map_add, map_mul, map_pow, completeChainAdicMap_of, completeChainAdicMap_of, hφu n,
      hφw n, map_mul, map_add, map_mul, ← completeChainAdicMap_of (φ n) (c n)]
    have hsub := hδ_spec n
    rw [map_sub, map_add, ← hΦHat_succ n (d n)] at hsub
    change uh (n + 1) * (ι (n + 1) (w (n + 1)) + φHat n (ι n (c n)) * uh (n + 1)) +
        uh (n + 1) ^ 2 * φHat n (δ n) =
      uh (n + 1) * (ι (n + 1) (w (n + 1)) + uh (n + 1) ^ 2 * δ (n + 1) +
        ΦHat (n + 1) (d n) * uh (n + 1))
    linear_combination uh (n + 1) ^ 2 * hsub
  have hseries : ∀ n, ∃ L : Â n, ∀ N : ℕ, ∃ t : Â n,
      L = (∑ i ∈ Finset.range N, ΦHat n (d (n + i)) * uh n ^ (i + 1)) + uh n ^ (N + 1) * t :=
    fun n ↦ exists_cauchy_power_series (S := Â n) (huh_m n) (fun i ↦ ΦHat n (d (n + i)))
  let L_ser : ∀ n, Â n := fun n ↦ (hseries n).choose
  let S_ser : ∀ n, Â n := fun n ↦ uh n * L_ser n
  have hS_approx : ∀ n N, S_ser n - ∑ i ∈ Finset.range N, ΦHat n (d (n + i)) * uh n ^ (i + 2) ∈
      maximalIdeal (Â n) ^ (N + 2) := fun n N ↦ by
    obtain ⟨t, ht⟩ := (hseries n).choose_spec N
    have hdiff : S_ser n - ∑ i ∈ Finset.range N, ΦHat n (d (n + i)) * uh n ^ (i + 2) =
        uh n ^ (N + 2) * t := by
      dsimp only [S_ser, L_ser]; rw [ht, mul_add, Finset.mul_sum]
      have hsum : ∑ i ∈ Finset.range N, uh n * (ΦHat n (d (n + i)) * uh n ^ (i + 1)) =
          ∑ i ∈ Finset.range N, ΦHat n (d (n + i)) * uh n ^ (i + 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      rw [hsum, pow_succ]; ring
    rw [hdiff]
    exact Ideal.mul_mem_right t _ (Ideal.pow_mem_pow (huh_m n) (N + 2))
  let W : ∀ n, Â n := fun n ↦ wtilde n - S_ser n
  refine ⟨W, fun n ↦ ⟨uh n * δ n - L_ser n, by dsimp only [W, wtilde, S_ser]; ring⟩, fun n ↦ ?_⟩
  apply eq_of_sub_mem_maximalIdeal_pow_all (S := Â (n + 1))
  intro k
  have _ : IsLocalHom (φHat n) := completeChainAdicMap_isLocalHom (φ n)
  have hφ_pow : ∀ j (x : Â n), x ∈ maximalIdeal (Â n) ^ j →
      φHat n x ∈ maximalIdeal (Â (n + 1)) ^ j := fun j x hx ↦
    pow_le_pow_left'
      (Ideal.map_le_iff_le_comap.mpr (completeChain_localHom_le_comap (φHat n))) j
      (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem (φHat n) hx)
  have h1 := hφ_pow (k + 3) _ (hS_approx n (k + 1))
  have h2 : uh (n + 1) * (S_ser (n + 1) -
      ∑ i ∈ Finset.range k, ΦHat (n + 1) (d (n + 1 + i)) * uh (n + 1) ^ (i + 2)) ∈
      maximalIdeal (Â (n + 1)) ^ (k + 3) := by
    rw [show k + 3 = 1 + (k + 2) by omega, pow_add, pow_one]
    exact Ideal.mul_mem_mul (huh_m (n + 1)) (hS_approx (n + 1) k)
  have hsum_shift : φHat n (∑ i ∈ Finset.range (k + 1), ΦHat n (d (n + i)) * uh n ^ (i + 2)) =
      ΦHat (n + 1) (d n) * uh (n + 1) ^ 2 +
        uh (n + 1) * ∑ i ∈ Finset.range k,
          ΦHat (n + 1) (d (n + 1 + i)) * uh (n + 1) ^ (i + 2) := by
    rw [Finset.sum_range_succ', map_add, map_sum, Finset.mul_sum]
    conv_lhs => rw [add_comm]
    congr 1
    · rw [add_zero, map_mul, map_pow, ← hΦHat_succ, completeChainAdicMap_of, hφu n]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_eq : d (n + (i + 1)) = d (n + 1 + i) := congrArg d (by omega)
      rw [hi_eq, map_mul, map_pow, ← hΦHat_succ, completeChainAdicMap_of, hφu n, pow_succ']
      ring
  have hdiff : φHat n (W n) - uh (n + 1) * W (n + 1) =
      -(φHat n (S_ser n - ∑ i ∈ Finset.range (k + 1), ΦHat n (d (n + i)) * uh n ^ (i + 2))) +
        uh (n + 1) * (S_ser (n + 1) -
          ∑ i ∈ Finset.range k, ΦHat (n + 1) (d (n + 1 + i)) * uh (n + 1) ^ (i + 2)) := by
    dsimp only [W]
    rw [map_sub, hφ_wtilde n, map_sub, hsum_shift]
    ring
  rw [hdiff]
  exact Ideal.pow_le_pow_right (by omega) (add_mem (neg_mem h1) h2)

/-- Helper building an aligned `dim Dir = 2` parameter sequence along an infinite point-blowup
chain. -/
private lemma exists_aligned_dim2_chain
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (hdim : ∀ n, ringKrullDim (A n) = 3)
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (f : ∀ n, A n) {m : ℕ} (hm1 : 1 ≤ m)
    (hord : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
    (hdir2_0 : ∀ {u v z : A 0} (hspan : Ideal.span {u, v, z} = maximalIdeal (A 0)),
      Module.finrank (ResidueField (A 0))
        (directrix (initialForm (hdim 0) hspan m
          ((hord 0).2 ▸ mem_maximalIdeal_pow_ordMax (hord 0).1))) = 2)
    (hstep : ∀ n,
      ∃ (a : A n), a ∈ maximalIdeal (A n) ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
        let B := (maximalIdeal (A n)).affineBlowup a (Localization.Away a)
        ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
          P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
          algebraMap (A n) B a ∈ P ∧
          ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
            IsUnit u ∧
            φ n = e.toRingHom.comp
              ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
            φ n (f n) = u * φ n a ^ m * f (n + 1)) :
    ∃ (u v z a₁ a₂ : ∀ n, A n),
      (∀ n, Ideal.span ({u n, v n, z n} : Set (A n)) = maximalIdeal (A n)) ∧
      (∀ n, Function.Surjective (ResidueField.map (φ n))) ∧
      (∀ n, φ n (u n) = u (n + 1)) ∧
      (∀ n, φ n (v n) = u (n + 1) * (v (n + 1) + φ n (a₁ n) * u (n + 1))) ∧
      (∀ n, φ n (z n) = u (n + 1) * (z (n + 1) + φ n (a₂ n) * u (n + 1))) ∧
      (∀ n, ∃ u_f' : A (n + 1), IsUnit u_f' ∧
        φ n (f n) = u_f' * u (n + 1) ^ m * f (n + 1)) := by
  classical
  have hnot3 : ∀ n {x y w : A n} (hsp : Ideal.span {x, y, w} = maximalIdeal (A n)),
      Module.finrank (ResidueField (A n))
        (directrix (initialForm (hdim n) hsp m
          ((hord n).2 ▸ mem_maximalIdeal_pow_ordMax (hord n).1))) ≠ 3 := by
    intro n x y w hsp hdir3
    obtain ⟨a, ha_m, ha_2, P, _, hP_max, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq⟩ := hstep n
    have _ : P.IsMaximal := hP_max
    exact pointBlowup_not_finrank_directrix_eq_three (hdim n) hsp hm1
      (hord n).1 (hord (n + 1)).1 (hord n).2 (hord (n + 1)).2 ha_m ha_2 hP_over e hu_f (φ n)
      hφ_eq hf_eq hdir3
  let Aligned (n : ℕ) :=
    { t : A n × A n × A n //
      ∃ hsp : Ideal.span ({t.1, t.2.1, t.2.2} : Set (A n)) = maximalIdeal (A n),
        directrix (initialForm (hdim n) hsp m
          ((hord n).2 ▸ mem_maximalIdeal_pow_ordMax (hord n).1)) =
          Submodule.span (ResidueField (A n))
            ({![(0 : ResidueField (A n)), 1, 0], ![(0 : ResidueField (A n)), 0, 1]} : Set _) }
  have hst0_ex : Nonempty (Aligned 0) := by
    obtain ⟨a0, ha0_m, ha0_2, -⟩ := hstep 0
    obtain ⟨b0, c0, hsp0⟩ := extend_regParam_dim_three (hdim 0) ha0_m ha0_2
    obtain ⟨u0, v0, z0, hsp0', hdir0'⟩ := exists_aligned_params_of_finrank_eq_two (hdim 0) hsp0
      ((hord 0).2 ▸ mem_maximalIdeal_pow_ordMax (hord 0).1) (hdir2_0 hsp0)
    have hp1 : Pi.single (1 : Fin 3) (1 : ResidueField (A 0)) = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp
    have hp2 : Pi.single (2 : Fin 3) (1 : ResidueField (A 0)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hp1, hp2] at hdir0'
    exact ⟨⟨(u0, v0, z0), hsp0', hdir0'⟩⟩
  let nextData (n : ℕ) (st : Aligned n) :=
    let ⟨a, ha_m, ha_2, P, _, hP_max, hP_over, _, e, u_f, hu_f, hφ_eq, hf_eq⟩ :=
      Classical.indefiniteDescription _ (hstep n)
    have _ : P.IsMaximal := hP_max
    pointBlowup_dim2_aligned_step (hdim n) (hdim (n + 1)) st.2.choose hm1
      (hord n).1 (hord (n + 1)).1 (hord n).2 (hord (n + 1)).2
      ha_m ha_2 hP_over e hu_f (φ n) hφ_eq hf_eq st.2.choose_spec
      (fun hsp' ↦ hnot3 (n + 1) hsp')
  let st : ∀ n, Aligned n := Nat.rec hst0_ex.some fun n cur ↦
    let h := (nextData n cur).2
    let hsp := h.choose_spec.choose_spec.choose_spec
    let hrest := hsp.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose),
      hsp.choose, hrest.2.2.2.2.2⟩
  let u : ∀ n, A n := fun n ↦ (st n).1.1
  let v : ∀ n, A n := fun n ↦ (st n).1.2.1
  let z : ∀ n, A n := fun n ↦ (st n).1.2.2
  have hstep_rel : ∀ n, ∃ (a₁ a₂ : A n) (u_f' : A (n + 1)), IsUnit u_f' ∧
      φ n (u n) = u (n + 1) ∧
      φ n (v n) = u (n + 1) * (v (n + 1) + φ n a₁ * u (n + 1)) ∧
      φ n (z n) = u (n + 1) * (z (n + 1) + φ n a₂ * u (n + 1)) ∧
      φ n (f n) = u_f' * u (n + 1) ^ m * f (n + 1) := fun n ↦ by
    have h := (nextData n (st n)).2
    have hsp := h.choose_spec.choose_spec.choose_spec
    have hrest := hsp.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨hsp.choose_spec.choose, hsp.choose_spec.choose_spec.choose,
      hsp.choose_spec.choose_spec.choose_spec.choose,
      hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1⟩
  exact ⟨u, v, z, fun n ↦ (hstep_rel n).choose, fun n ↦ (hstep_rel n).choose_spec.choose,
    fun n ↦ (st n).2.choose, fun n ↦ (nextData n (st n)).1,
    fun n ↦ (hstep_rel n).choose_spec.choose_spec.choose_spec.2.1,
    fun n ↦ (hstep_rel n).choose_spec.choose_spec.choose_spec.2.2.1,
    fun n ↦ (hstep_rel n).choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun n ↦ ⟨(hstep_rel n).choose_spec.choose_spec.choose,
      (hstep_rel n).choose_spec.choose_spec.choose_spec.1,
      (hstep_rel n).choose_spec.choose_spec.choose_spec.2.2.2.2⟩⟩

/-- **No Infinite `dim Dir = 2` Equimultiple Point-Blowup Chain**:
an infinite sequence of equimultiple 3D point blowups starting at a point `(A 0, f 0)` with
`ordMax (f 0) = m ≥ 2`, `dim Dir(in_m (f 0)) = 2`, `Prime (f 0)`, a non-vanishing derivation `E`,
all 1D quotients of `A 0` N-1, and no height-2 equimultiple curve at `A 0`, is impossible. -/
theorem no_infinite_dim2_point_chain
    (A : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, IsRegularLocalRing (A n)]
    (hdim : ∀ n, ringKrullDim (A n) = 3)
    (φ : ∀ n, A n →+* A (n + 1)) [∀ n, IsLocalHom (φ n)]
    (f : ∀ n, A n) {m : ℕ} (hm : 2 ≤ m)
    (hord : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m)
    (hf0_prime : Prime (f 0))
    (hE0 : ∃ E : Derivation ℤ (A 0) (A 0), E (f 0) ∉ Ideal.span {f 0})
    (hN1_0 : ∀ (p : Ideal (A 0)) [p.IsPrime], ringKrullDim (A 0 ⧸ p) = 1 →
      TauCeti.Ring.IsN1 (A 0 ⧸ p))
    (hno_curve0 : ∀ (p : Ideal (A 0)) [p.IsPrime], ringKrullDim (A 0 ⧸ p) = 1 →
      algebraMap (A 0) (Localization.AtPrime p) (f 0) ∉
        (p.map (algebraMap (A 0) (Localization.AtPrime p))) ^ m)
    (hdir2_0 : ∀ {u v z : A 0} (hspan : Ideal.span {u, v, z} = maximalIdeal (A 0)),
      Module.finrank (ResidueField (A 0))
        (directrix (initialForm (hdim 0) hspan m
          ((hord 0).2 ▸ mem_maximalIdeal_pow_ordMax (hord 0).1))) = 2)
    (hstep : ∀ n,
      ∃ (a : A n), a ∈ maximalIdeal (A n) ∧ a ∉ maximalIdeal (A n) ^ 2 ∧
        let B := (maximalIdeal (A n)).affineBlowup a (Localization.Away a)
        ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
          P.comap (algebraMap (A n) B) = maximalIdeal (A n) ∧
          algebraMap (A n) B a ∈ P ∧
          ∃ (e : Localization.AtPrime P ≃+* A (n + 1)) (u : A (n + 1)),
            IsUnit u ∧
            φ n = e.toRingHom.comp
              ((algebraMap B (Localization.AtPrime P)).comp (algebraMap (A n) B)) ∧
            φ n (f n) = u * φ n a ^ m * f (n + 1)) :
    False := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨u, v, z, a₁, a₂, hspan, hsurj, hφu, hφv, hφz, hφf⟩ :=
    exists_aligned_dim2_chain A hdim φ f hm1 hord hdir2_0 hstep
  -- Step 2: Build completion maps `φHat n, ΦHat n`.
  let Â : ℕ → Type u := fun n ↦ AdicCompletion (maximalIdeal (A n)) (A n)
  let ι : ∀ n, A n →+* Â n := fun n ↦ algebraMap (A n) (Â n)
  let φHat : ∀ n, Â n →+* Â (n + 1) := fun n ↦ completeChainAdicMap (φ n)
  have hφHat_loc : ∀ n, IsLocalHom (φHat n) := fun n ↦ completeChainAdicMap_isLocalHom (φ n)
  have hφHat_surj : ∀ n, Function.Surjective (@ResidueField.map _ _ _ _ _ _ (φHat n)
      (hφHat_loc n)) := fun n ↦ residueField_completeChainAdicMap_surjective (φ n) (hsurj n)
  let ΦHat : ∀ n, Â 0 →+* Â n := Nat.rec (RingHom.id (Â 0)) fun n prev ↦ (φHat n).comp prev
  have hΦHat_loc : ∀ n, IsLocalHom (ΦHat n) := Nat.rec inferInstance fun n ih ↦ by
    have _ : IsLocalHom (ΦHat n) := ih
    have _ : IsLocalHom (φHat n) := hφHat_loc n
    exact inferInstance
  have hΦHat_succ : ∀ n x, ΦHat (n + 1) x = φHat n (ΦHat n x) := fun _ _ ↦ rfl
  have hΦHat_zero : ∀ x, ΦHat 0 x = x := fun _ ↦ rfl
  have hΦHat_surj : ∀ n,
      Function.Surjective (@ResidueField.map _ _ _ _ _ _ (ΦHat n) (hΦHat_loc n)) := by
    intro n; induction n with
    | zero =>
      intro y
      refine ⟨y, ?_⟩
      obtain ⟨r, rfl⟩ := residue_surjective y
      rw [ResidueField.map_residue]; rfl
    | succ n ih =>
      intro y
      have _ : IsLocalHom (ΦHat n) := hΦHat_loc n
      have _ : IsLocalHom (φHat n) := hφHat_loc n
      obtain ⟨y₁, rfl⟩ := hφHat_surj n y
      obtain ⟨y₀, rfl⟩ := ih y₁
      refine ⟨y₀, ?_⟩
      obtain ⟨r, rfl⟩ := residue_surjective y₀
      rw [@ResidueField.map_residue _ _ _ _ _ _ (ΦHat (n + 1)) (hΦHat_loc (n + 1)),
        @ResidueField.map_residue _ _ _ _ _ _ (ΦHat n) (hΦHat_loc n),
        @ResidueField.map_residue _ _ _ _ _ _ (φHat n) (hφHat_loc n)]
      rfl
  let uh : ∀ n, Â n := fun n ↦ ι n (u n)
  let vh : ∀ n, Â n := fun n ↦ ι n (v n)
  let zh : ∀ n, Â n := fun n ↦ ι n (z n)
  have hspan_hat : ∀ n,
      Ideal.span ({uh n, vh n, zh n} : Set (Â n)) = maximalIdeal (Â n) := fun n ↦ by
    have hmap : (maximalIdeal (A n)).map (ι n) =
        (Ideal.span ({u n, v n, z n} : Set (A n))).map (ι n) :=
      congrArg (Ideal.map (ι n)) (hspan n).symm
    rw [AdicCompletion.maximalIdeal_eq_map, hmap, Ideal.map_span]
    simp [uh, vh, zh, ι]
  have hdim_hat : ∀ n, ringKrullDim (Â n) = 3 := fun n ↦ by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim n]
  have hφHat_m_le : ∀ n,
      (maximalIdeal (Â n)).map (φHat n) ≤ Ideal.span ({uh (n + 1)} : Set (Â (n + 1))) :=
    fun n ↦ map_maximalIdeal_adicCompletion_le_span_u (hspan n) (φ n) (hφu n)
      ⟨v (n + 1) + φ n (a₁ n) * u (n + 1), hφv n⟩ ⟨z (n + 1) + φ n (a₂ n) * u (n + 1), hφz n⟩
  have huh_m : ∀ n, uh n ∈ maximalIdeal (Â n) := fun n ↦
    hspan_hat n ▸ Ideal.subset_span (by simp)
  -- Step 4: Apply `formal_coord_straighten` to `(v, a₁)` and `(z, a₂)`!
  obtain ⟨V, hV_shift, hV_step⟩ := formal_coord_straighten A φ u hφu huh_m ΦHat hΦHat_loc
    hΦHat_succ hΦHat_surj hφHat_m_le v a₁ hφv
  obtain ⟨Z, hZ_shift, hZ_step⟩ := formal_coord_straighten A φ u hφu huh_m ΦHat hΦHat_loc
    hΦHat_succ hΦHat_surj hφHat_m_le z a₂ hφz
  have hspan_VZ : ∀ n, Ideal.span ({uh n, V n, Z n} : Set (Â n)) = maximalIdeal (Â n) := fun n ↦ by
    obtain ⟨tv, htv⟩ := hV_shift n
    obtain ⟨tz, htz⟩ := hZ_shift n
    rw [htv, htz]
    exact span_shift_eq_maximalIdeal (hspan_hat n)
  have hpull_u : ∀ r, ΦHat r (uh 0) = uh r := Nat.rec (hΦHat_zero (uh 0)) fun r ih ↦ by
    rw [hΦHat_succ, ih, completeChainAdicMap_of, hφu r]
  have hpull_V : ∀ r, ΦHat r (V 0) = uh r ^ r * V r := Nat.rec
    (by simp [hΦHat_zero]) fun r ih ↦ by
    rw [hΦHat_succ, ih, map_mul, map_pow, completeChainAdicMap_of, hφu r, hV_step r, pow_succ]
    ring
  have hpull_Z : ∀ r, ΦHat r (Z 0) = uh r ^ r * Z r := Nat.rec
    (by simp [hΦHat_zero]) fun r ih ↦ by
    rw [hΦHat_succ, ih, map_mul, map_pow, completeChainAdicMap_of, hφu r, hZ_step r, pow_succ]
    ring
  have hpull_f_eq : ∀ r, ∃ c : Â r, ΦHat r (ι 0 (f 0)) = uh r ^ (r * m) * ι r (f r) * c := by
    intro r; induction r with
    | zero => exact ⟨1, by simp [hΦHat_zero]⟩
    | succ k ihk =>
      obtain ⟨ck, hck⟩ := ihk
      obtain ⟨u_k, -, hf_k⟩ := hφf k
      refine ⟨φHat k ck * ι (k + 1) u_k, ?_⟩
      rw [hΦHat_succ, hck, map_mul, map_mul, map_pow, completeChainAdicMap_of,
        completeChainAdicMap_of, hφu k, hf_k, map_mul, map_mul, map_pow, Nat.succ_mul, pow_add]
      ring
  have hpull_f : ∀ r, ΦHat r (ι 0 (f 0)) ∈ Ideal.span ({uh r} : Set (Â r)) ^ (r * m) := fun r ↦ by
    obtain ⟨c, hc⟩ := hpull_f_eq r
    rw [hc, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨ι r (f r) * c, by ring⟩
  -- Step 5: Monomial pullback gives `ι 0 (f 0) ∈ Ideal.span {V 0, Z 0} ^ m`!
  have hf_in_q : ι 0 (f 0) ∈ Ideal.span ({V 0, Z 0} : Set (Â 0)) ^ m :=
    mem_pow_span_pair_of_monomial_pullback (hdim_hat 0) (hspan_VZ 0) hm1 fun r _ ↦
      ⟨Â r, inferInstance, inferInstance, hdim_hat r, uh r, V r, Z r, hspan_VZ r, ΦHat r,
        hΦHat_loc r, hpull_u r, hpull_V r, hpull_Z r, hpull_f r⟩
  -- Step 6: `q := Ideal.span {V 0, Z 0}` is a height-2 prime of `Â 0`; descend to `A 0`!
  obtain ⟨hq_prime, hq_ht⟩ := isPrime_and_height_span_pair (hdim_hat 0) (hspan_VZ 0)
  have _ : (Ideal.span ({V 0, Z 0} : Set (Â 0))).IsPrime := hq_prime
  obtain ⟨E, hEf⟩ := hE0
  obtain ⟨p, hp_prime, hdim_p, hfp⟩ := exists_heightTwo_equimultiple_of_formal_mem_pow (hdim 0)
    hf0_prime hEf hm hN1_0 hq_ht hf_in_q
  have _ : p.IsPrime := hp_prime
  exact hno_curve0 p hdim_p hfp

end NoInfiniteDimTwoChain

end AlgebraicGeometry
