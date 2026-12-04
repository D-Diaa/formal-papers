module

public import PaperLib.RingTheory.MvPolynomial.MatroidalProductStability

/-!
# Karimi–Mafi Low-Degree Stability Theorems and `Fin 3` Witness

Over a field `k` and finite variable set `V`, this module proves `assStabilityIndex = 1` and
`depthStabilityIndex = 1` for ideals generated in degree `1`, the Karimi–Mafi equality
`assStabilityIndex I = depthStabilityIndex I` for polymatroidal ideals generated in degree `d ≤ 2`
(`[KM 2.12]`), the degree-`2` matroidal stability dichotomy `{1, 2}` governed by membership of the
maximal ideal in `stableAssociatedPrimes I` (`[KM 2.13]`, with full-supported and general-support
versions), and a concrete `Fin 3` witness over `ℚ`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MvPolynomial.IsGeneratedInSingleDegree.assStabilityIndex_eq_one`
* `MvPolynomial.IsGeneratedInSingleDegree.depthStabilityIndex_eq_one`
* `MvPolynomial.IsPolymatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_not_squarefree`
* `MvPolynomial.IsPolymatroidalIdeal.assStabilityIndex_eq_depthStabilityIndex_of_deg_le_two`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_notMem`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_two_of_deg_two_of_mem`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_notMem_support`
* `MvPolynomial.IsMatroidalIdeal.assStabilityIndex_eq_two_of_deg_two_of_mem_support`
* `MvPolynomial.polymatroidStability_witness_finThree_rat`
-/

public section

universe v u

namespace MvPolynomial

private lemma notMem_associatedPrimes_top {A : Type*} [CommRing A] (P : Ideal A) :
    P ∉ (⊤ : Ideal A).associatedPrimes := by
  intro hP
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def] at hP
  obtain ⟨hprime, x, hx⟩ := hP
  exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem P
    (hx ▸ Ideal.le_radical (Submodule.mem_colon_singleton.mpr Submodule.mem_top)) isUnit_one)

private lemma minimalMonomialExponents_top' {V R : Type*} [CommSemiring R] :
    minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R)) = {0} := by
  ext α
  have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  exact ⟨fun h ↦ (h.eq_of_le h0 bot_le).symm, fun h ↦ h ▸ ⟨h0, fun _ _ _ ↦ bot_le⟩⟩

private lemma ne_top_of_exists_minExp_ne_zero {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I)
    (hα0 : α ≠ 0) : I ≠ ⊤ := by
  intro htop
  rw [htop, minimalMonomialExponents_top'] at hα
  exact hα0 hα

private lemma degree_subtypeDomain_eq_of_support_subset {V : Type*} (S : Set V)
    {α : V →₀ ℕ} (hsub : (α.support : Set V) ⊆ S) :
    (α.subtypeDomain (· ∈ S)).degree = α.degree := by
  classical
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  exact Finset.sum_nbij (fun x : ↥S ↦ x.1)
    (fun u hu ↦ Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hsub hv⟩,
      Finsupp.mem_support_iff.mpr (by simpa using Finsupp.mem_support_iff.mp hv), rfl⟩)
    (fun _ _ ↦ rfl)
/-! ### 4. Karimi–Mafi Degree `≤ 2` Stabilization (`[KM 2.12, 2.13]`) -/

section KarimiMafi

private lemma eq_coordVarIdeal_idealVarSupport_of_deg_one {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hd : IsGeneratedInSingleDegree I 1) :
    I = coordVarIdeal R (idealVarSupport I) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hd.1.eq_span_minimalMonomialExponents]
    rw [Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hα_deg := hd.2 α hα
    have hne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hα_deg; omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
    exact (mem_coordVarIdeal_monomial_one_iff _ _).mpr
      ⟨v, mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩,
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)⟩
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨α, hα, hvα⟩ := mem_idealVarSupport_iff.mp hv
    have hdeg1 := hd.2 α hα
    have hv1 : α v = 1 := by
      have hpos : 1 ≤ α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvα)
      have hle : α v ≤ α.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hvα
      omega
    have hα_eq : α = Finsupp.single v 1 := by
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [hv1]
      · by_contra hw0
        rw [Finsupp.single_eq_of_ne hwv] at hw0
        have hpos : 1 ≤ α w := Nat.pos_of_ne_zero hw0
        have hsum : α v + α w ≤ α.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hvα
            (Finsupp.mem_support_iff.mpr hw0) (Ne.symm hwv)
        omega
    rw [X, ← hα_eq]; exact hα.prop

/-- Any ideal generated in single degree `1` over `[Field k] [Finite V]` has
`assStabilityIndex = 1`. -/
theorem IsGeneratedInSingleDegree.assStabilityIndex_eq_one {V : Type v} {k : Type u}
    [Field k] [Finite V] {I : Ideal (MvPolynomial V k)} (hd : IsGeneratedInSingleDegree I 1) :
    assStabilityIndex I = 1 := by
  by_cases hbot : I = ⊥
  · subst hbot; exact assStabilityIndex_bot
  · rw [eq_coordVarIdeal_idealVarSupport_of_deg_one hd]
    let S : Fin 1 → Set V := fun _ ↦ idealVarSupport I
    have hdisj : Pairwise fun a b : Fin 1 ↦ Disjoint (S a) (S b) := fun a b hne ↦
      False.elim (hne (Fin.eq_zero a |>.trans (Fin.eq_zero b).symm))
    have hne : ∀ a : Fin 1, (S a).Nonempty := fun _ ↦ by
      obtain ⟨α, hα⟩ := hd.1.minimalMonomialExponents_nonempty hbot
      have hdeg := hd.2 α hα
      have hne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
      exact ⟨v, mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩⟩
    simpa [S] using assStabilityIndex_prod_coordVarIdeal_eq_one S hdisj hne

/-- Any ideal generated in single degree `1` over `[Field k] [Finite V]` has
`depthStabilityIndex = 1`. -/
theorem IsGeneratedInSingleDegree.depthStabilityIndex_eq_one {V : Type v} {k : Type u}
    [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hd : IsGeneratedInSingleDegree I 1) :
    depthStabilityIndex I = 1 := by
  by_cases hbot : I = ⊥
  · subst hbot; exact depthStabilityIndex_bot
  · rw [eq_coordVarIdeal_idealVarSupport_of_deg_one hd]
    let S : Fin 1 → Set V := fun _ ↦ idealVarSupport I
    have hdisj : Pairwise fun a b : Fin 1 ↦ Disjoint (S a) (S b) := fun a b hne ↦
      False.elim (hne (Fin.eq_zero a |>.trans (Fin.eq_zero b).symm))
    have hne : ∀ a : Fin 1, (S a).Nonempty := fun _ ↦ by
      obtain ⟨α, hα⟩ := hd.1.minimalMonomialExponents_nonempty hbot
      have hdeg := hd.2 α hα
      have hne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
      exact ⟨v, mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩⟩
    simpa [S] using depthStabilityIndex_prod_coordVarIdeal_eq_one S hdisj hne

private lemma isSquarefreeMonomialIdeal_of_forall_min_le_one {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I)
    (hle : ∀ α ∈ minimalMonomialExponents I, ∀ v : V, α v ≤ 1) :
    IsSquarefreeMonomialIdeal I := by
  classical
  have himg : squarefreeMonomial (R := R) '' (Finsupp.support '' minimalMonomialExponents I) =
      (fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' minimalMonomialExponents I := by
    ext p
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
    rw [squarefreeMonomial_eq_monomial]
    have hα_eq : ∑ i ∈ α.support, Finsupp.single i (1 : ℕ) = α := by
      ext v
      have h : (∑ i ∈ α.support, Finsupp.single i (1 : ℕ)) v =
          if v ∈ α.support then 1 else 0 := by
        simp [Finset.sum_apply', Finsupp.single_apply]
      rw [h]
      split_ifs with hv
      · have := hle α hα v; have := Finsupp.mem_support_iff.mp hv; omega
      · exact (Finsupp.notMem_support_iff.mp hv).symm
    rw [hα_eq]
  rw [hI.eq_span_minimalMonomialExponents, ← himg]
  exact isSquarefreeMonomialIdeal_span_image _

/-- Any fully supported nonzero non-squarefree polymatroidal ideal of degree `2` has
`assStabilityIndex = 1 ∧ depthStabilityIndex = 1`. -/
theorem IsPolymatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_not_squarefree
    {W : Type v} {k : Type u} [Field k]
    [Finite W] {J : Ideal (MvPolynomial W k)} (hJ : IsPolymatroidalIdeal J)
    (hfull : IsFullSupported J) (hJ_ne_bot : J ≠ ⊥)
    (hd : IsGeneratedInSingleDegree J 2) (hnsq : ¬ IsSquarefreeMonomialIdeal J) :
    assStabilityIndex J = 1 ∧ depthStabilityIndex J = 1 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hex_sq : ∃ i : W, Finsupp.single i 2 ∈ minimalMonomialExponents J := by
    by_contra! hall
    apply hnsq
    refine isSquarefreeMonomialIdeal_of_forall_min_le_one hJ.isMonomialIdeal fun α hα v ↦ ?_
    by_contra! hgt
    have hα_deg := hd.2 α hα
    have hv_le : α v ≤ α.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by omega))
    have hv2 : α v = 2 := by omega
    have hα_eq : α = Finsupp.single v 2 := by
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [hv2]
      · by_contra hw0
        rw [Finsupp.single_eq_of_ne hwv] at hw0
        have : α v + α w ≤ α.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
            (Finsupp.mem_support_iff.mpr hw0) (Ne.symm hwv)
        omega
    exact hall v (hα_eq ▸ hα)
  obtain ⟨i, hi⟩ := hex_sq
  have hall_i : ∀ r : W, Finsupp.single i 1 + Finsupp.single r 1 ∈ minimalMonomialExponents J := by
    intro r
    rcases eq_or_ne r i with rfl | hri
    · have heq : Finsupp.single r (2 : ℕ) = Finsupp.single r 1 + Finsupp.single r 1 := by
        rw [← Finsupp.single_add]
      exact heq ▸ hi
    · obtain ⟨β, hβ, hrβ⟩ := mem_idealVarSupport_iff.mp ((isFullSupported_iff J).mp hfull r)
      have hβr : 1 ≤ β r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrβ)
      have hβ_deg := hd.2 β hβ
      by_cases hβi : 1 ≤ β i
      · have hβ_eq : β = Finsupp.single i 1 + Finsupp.single r 1 := by
          ext v
          by_cases hvi : v = i
          · rw [hvi, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hri.symm]
            have : β i + β r ≤ β.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr (by omega)) hrβ hri.symm
            omega
          · by_cases hvr : v = r
            · rw [hvr, Finsupp.add_apply, Finsupp.single_eq_of_ne hri, Finsupp.single_eq_same]
              have : β i + β r ≤ β.degree := by
                rw [Finsupp.degree_apply]
                exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr (by omega)) hrβ hri.symm
              omega
            · by_contra hv0
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvi, Finsupp.single_eq_of_ne hvr,
                add_zero] at hv0
              have hpos : 1 ≤ β v := Nat.pos_of_ne_zero hv0
              have : β i + β r + β v ≤ β.degree := by
                rw [Finsupp.degree_eq_sum]
                have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
                have h2 := Finset.add_sum_erase (Finset.univ.erase i) β
                  (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
                have h3 := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hvr, Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩⟩)
                omega
              omega
        exact hβ_eq ▸ hβ
      · have hβi0 : β i = 0 := by omega
        have hex_s : ∃ s : W, s ≠ i ∧ β = Finsupp.single r 1 + Finsupp.single s 1 := by
          have hsub : 1 ≤ (β - Finsupp.single r 1).degree := by
            have := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβr))
            rw [map_add, Finsupp.degree_single, hβ_deg] at this; omega
          have hsub_ne0 : (β - Finsupp.single r 1 : W →₀ ℕ) ≠ 0 := fun h0 ↦ by
            rw [h0, map_zero] at hsub; omega
          obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hsub_ne0
          have hs_pos : 1 ≤ (β - Finsupp.single r 1 : W →₀ ℕ) s :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
          rw [Finsupp.tsub_apply] at hs_pos
          have hsi : s ≠ i := fun h ↦ by
            rw [h, hβi0, Nat.zero_sub] at hs_pos; omega
          refine ⟨s, hsi, ?_⟩
          have hle : Finsupp.single r 1 + Finsupp.single s 1 ≤ β := by
            intro v
            rw [Finsupp.add_apply]
            rcases eq_or_ne r s with rfl | hrs
            · rw [Finsupp.single_eq_same] at hs_pos
              by_cases hvr : v = r
              · subst hvr; rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne hvr, add_zero]; exact Nat.zero_le _
            · by_cases hvr : v = r
              · subst hvr
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hrs, add_zero]
                exact hβr
              · by_cases hvs : v = s
                · subst hvs
                  rw [Finsupp.single_eq_of_ne (Ne.symm hrs), Finsupp.single_eq_same, zero_add]
                  omega
                · rw [Finsupp.single_eq_of_ne hvr, Finsupp.single_eq_of_ne hvs, add_zero]
                  exact Nat.zero_le _
          obtain ⟨η, hη⟩ := exists_add_of_le hle
          have hη0 : η = 0 := (Finsupp.degree_eq_zero_iff η).mp (by
            have := congrArg Finsupp.degree hη
            rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hβ_deg] at this
            omega)
          rw [hη, hη0, add_zero]
        obtain ⟨s, hsi, rfl⟩ := hex_s
        have hlt_s : (Finsupp.single i 2 : W →₀ ℕ) s <
            (Finsupp.single r 1 + Finsupp.single s 1 : W →₀ ℕ) s := by
          simp [hsi, Finsupp.single_apply]
        obtain ⟨j, hj, hstep, _⟩ := hJ.symmetric_exchange hβ hi hlt_s
        have hji : j = i := by_contra fun h ↦ by
          rw [Finsupp.single_eq_of_ne h] at hj; omega
        rw [hji, add_tsub_cancel_right, add_comm] at hstep
        exact hstep
  have hcol_max : J.colon ({X (R := k) i} : Set (MvPolynomial W k)) = idealOfVars W k := by
    refine le_antisymm ?_ ?_
    · have hcol_mon :
          IsMonomialIdeal (J.colon ({X (R := k) i} : Set (MvPolynomial W k))) := by
        simpa [X] using hJ.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial
          (Finsupp.single i 1)
      intro f hf
      rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
      intro α hα
      have hα_mem : monomial α (1 : k) ∈ J.colon ({X (R := k) i} : Set (MvPolynomial W k)) :=
        hcol_mon.mem_iff.mp hf α hα
      rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, mul_one] at hα_mem
      obtain ⟨β, hβ, hβα⟩ :=
        exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hα_mem)
      have hne0 : α ≠ 0 := fun h0 ↦ by
        have hsum_le : β.degree ≤ (α + Finsupp.single i 1).degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun v _ ↦ hβα v
        rw [h0, zero_add, Finsupp.degree_single, hd.2 β hβ] at hsum_le; omega
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
      exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩
    · rw [idealOfVars, Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, X,
        monomial_mul_monomial, mul_one, add_comm]
      exact (hall_i r).prop
  have hmax_mem : idealOfVars W k ∈ J.associatedPrimes := by
    rw [← coordVarIdeal_univ]
    exact (hJ.isMonomialIdeal.mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr
      ⟨Finsupp.single i 1, by simpa [X, coordVarIdeal_univ] using hcol_max⟩
  have hdst1 : depthStabilityIndex J = 1 := by
    refine (depthStabilityIndex_eq_one_iff hJ.exists_depthStability).mpr fun t ht ↦ ?_
    have h0 (m : ℕ) (hm : 1 ≤ m) :
        (idealOfVars W k).depth (ModuleCat.of (MvPolynomial W k) (MvPolynomial W k ⧸ J ^ m)) = 0 :=
      (hJ.pow m).isMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mp
        (hJ.associatedPrimes_pow_mono hm (by simpa using hmax_mem))
    have h01 := h0 1 le_rfl
    rw [pow_one] at h01
    rw [h0 t ht, h01]
  have hass1 : assStabilityIndex J = 1 := by
    refine (MvPolynomial.assStabilityIndex_eq_one_iff hJ.exists_assStability).mpr fun t ht ↦ ?_
    ext P
    by_cases hPmax : P = idealOfVars W k
    · subst hPmax
      exact iff_of_true (hJ.associatedPrimes_pow_mono ht (by simpa using hmax_mem))
        (by simpa using hmax_mem)
    · have hloc_stab (u : W) :
          assStabilityIndex (MvPolynomial.monomialLocalization J {v | v ≠ u}) = 1 := by
        let Ju := MvPolynomial.monomialLocalization J {v | v ≠ u}
        by_cases hu2 : Finsupp.single u 2 ∈ minimalMonomialExponents J
        · have hJu_top : Ju = ⊤ := by
            rw [Ideal.eq_top_iff_one, one_def]
            have h0 : (Finsupp.single u 2).subtypeDomain (· ∈ ({v : W | v ≠ u} : Set W)) = 0 := by
              ext x; rw [Finsupp.subtypeDomain_apply, Finsupp.single_eq_of_ne x.2]; rfl
            have hmem : monomial (0 : ↥({v : W | v ≠ u} : Set W) →₀ ℕ) (1 : k) ∈
                MvPolynomial.monomialLocalization J {v | v ≠ u} := by
              rw [monomialLocalization_def, ← h0, ← monomialLocMap_monomial (Finsupp.single u 2) 1]
              exact Ideal.mem_map_of_mem _ hu2.prop
            exact hmem
          rw [show MvPolynomial.monomialLocalization J {v | v ≠ u} = Ju from rfl, hJu_top]
          exact assStabilityIndex_top
        · have hJu_deg1 : IsGeneratedInSingleDegree Ju 1 := by
            have hJu_ne_top : Ju ≠ ⊤ := fun htop ↦ by
              rw [Ideal.eq_top_iff_one] at htop
              have h1_mon : monomial (0 : ↥({v : W | v ≠ u} : Set W) →₀ ℕ) (1 : k) ∈ Ju :=
                one_def (σ := _) (R := k) ▸ htop
              obtain ⟨α, hα, hα_le⟩ :=
                (monomial_mem_monomialLocalization_iff hJ.isMonomialIdeal _ _).mp h1_mon
              have hsub0 : α.subtypeDomain (· ∈ ({v : W | v ≠ u} : Set W)) = 0 :=
                le_antisymm hα_le bot_le
              have hαu : α = Finsupp.single u 2 := by
                have hdeg := hd.2 α hα
                have hα_eq : α = Finsupp.single u (α u) := by
                  ext v
                  by_cases hvu : v = u
                  · subst hvu; simp
                  · rw [Finsupp.single_eq_of_ne hvu]
                    have := congrFun (congrArg DFunLike.coe hsub0) ⟨v, hvu⟩
                    rwa [Finsupp.subtypeDomain_apply, Finsupp.zero_apply] at this
                have hdu : α u = 2 := by rw [hα_eq, Finsupp.degree_single] at hdeg; exact hdeg
                rw [hα_eq, hdu]
              exact hu2 (hαu ▸ hα)
            have hJu_min := hJ.minimalMonomialExponents_monomialLocalization hJ_ne_bot {v | v ≠ u}
            have hm₀ : sInf {m : ℕ | ∃ α ∈ minimalMonomialExponents J,
                (α.subtypeDomain (· ∈ ({v : W | v ≠ u} : Set W))).degree = m} = 1 := by
              have hex1 : ∃ α ∈ minimalMonomialExponents J,
                  (α.subtypeDomain (· ∈ ({v : W | v ≠ u} : Set W))).degree = 1 := by
                by_cases hui : u = i
                · subst hui; exact False.elim (hu2 hi)
                · refine ⟨Finsupp.single i 1 + Finsupp.single u 1, hall_i u, ?_⟩
                  rw [Finsupp.degree_eq_sum]
                  have heq : (Finsupp.single i 1 + Finsupp.single u 1).subtypeDomain
                      (· ∈ ({v : W | v ≠ u} : Set W)) = Finsupp.single ⟨i, Ne.symm hui⟩ 1 := by
                    ext x
                    rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply,
                      Finsupp.single_eq_of_ne x.2, add_zero]
                    by_cases hxi : x.1 = i
                    · have hsub : x = ⟨i, Ne.symm hui⟩ := Subtype.ext hxi
                      subst hsub; simp
                    · have hsub : x ≠ ⟨i, Ne.symm hui⟩ := fun h ↦ hxi (congrArg Subtype.val h)
                      rw [Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hsub]
                  rw [heq, ← Finsupp.degree_eq_sum, Finsupp.degree_single]
              refine le_antisymm (Nat.sInf_le hex1) (le_csInf ⟨1, hex1⟩ ?_)
              rintro m ⟨α, hα, rfl⟩
              by_contra! hm0
              have hsub0 : α.subtypeDomain (· ∈ ({v : W | v ≠ u} : Set W)) = 0 :=
                (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero (by omega))
              have hαu : α = Finsupp.single u 2 := by
                have hdeg := hd.2 α hα
                have hα_eq : α = Finsupp.single u (α u) := by
                  ext v
                  by_cases hvu : v = u
                  · subst hvu; simp
                  · rw [Finsupp.single_eq_of_ne hvu]
                    have := congrFun (congrArg DFunLike.coe hsub0) ⟨v, hvu⟩
                    rwa [Finsupp.subtypeDomain_apply, Finsupp.zero_apply] at this
                have hdu : α u = 2 := by rw [hα_eq, Finsupp.degree_single] at hdeg; exact hdeg
                rw [hα_eq, hdu]
              exact hu2 (hαu ▸ hα)
            refine ⟨isMonomialIdeal_monomialLocalization hJ.isMonomialIdeal _, fun β hβ ↦ ?_⟩
            rw [hJu_min] at hβ
            obtain ⟨_, _, _, hdeg⟩ := hβ
            rw [hdeg, hm₀]
          exact hJu_deg1.assStabilityIndex_eq_one
      have hP_iff (m : ℕ) (hm : 1 ≤ m) :
          P ∈ (J ^ m).associatedPrimes ↔
            ∃ u : W, ∃ Q ∈ ((MvPolynomial.monomialLocalization J {v | v ≠ u}) ^ m).associatedPrimes,
              P = Q.map (MvPolynomial.rename
                (Subtype.val : ↥({v : W | v ≠ u} : Set W) → W)).toRingHom := by
        have h1 : P ∈ (J ^ m).associatedPrimes ↔
            P ∈ (J ^ m).associatedPrimes ∧ P ≠ idealOfVars W k :=
          ⟨fun h ↦ ⟨h, hPmax⟩, fun h ↦ h.1⟩
        rw [h1, (hJ.isMonomialIdeal.pow m).mem_associatedPrimes_ne_idealOfVars_iff]
        simp only [monomialLocalization_pow]
      have hP1 := hP_iff 1 le_rfl
      rw [pow_one] at hP1
      rw [hP_iff t ht, hP1]
      refine exists_congr fun u ↦ ?_
      have hstab_u := (hJ.monomialLocalization {v | v ≠ u}).exists_assStability
      have heq_u := associatedPrimes_pow_eq_of_assStabilityIndex_le hstab_u
        (le_trans (le_of_eq (hloc_stab u)) ht)
      have heq_1 := associatedPrimes_pow_eq_of_assStabilityIndex_le hstab_u
        (le_of_eq (hloc_stab u))
      rw [heq_u, ← heq_1]
  exact ⟨hass1, hdst1⟩

private lemma full_deg_two_eq_one_of_not_gcdFree {W : Type v} {k : Type u} [Field k] [Finite W]
    {J : Ideal (MvPolynomial W k)} (hJ : IsMatroidalIdeal J) (hfull : IsFullSupported J)
    (hJ_ne_bot : J ≠ ⊥) (hd : IsGeneratedInSingleDegree J 2) (hngcd : ¬ IsGcdFree J) :
    assStabilityIndex J = 1 ∧ depthStabilityIndex J = 1 := by
  classical
  have hex_i : ∃ i : W, ∀ α ∈ minimalMonomialExponents J, α i = 1 := by
    by_contra! hall
    apply hngcd
    refine (isGcdFree_iff J).mpr ⟨hJ_ne_bot, fun v ↦ ?_⟩
    obtain ⟨α, hα, _⟩ := hall v
    exact ⟨α, hα, by have := hJ.le_one_of_mem_minimalMonomialExponents hα v; omega⟩
  obtain ⟨i, hi⟩ := hex_i
  let S : Fin 2 → Set W := ![{i}, {r : W | r ≠ i}]
  have hdisj : Pairwise fun a b : Fin 2 ↦ Disjoint (S a) (S b) := fun a b hne ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [S]
  have hne : ∀ a : Fin 2, (S a).Nonempty := fun a ↦ by
    fin_cases a
    · exact ⟨i, rfl⟩
    · obtain ⟨α, hα⟩ := hJ.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hJ_ne_bot
      have hdeg := hd.2 α hα
      have hsub_ne : (α.support.erase i).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : α.support ⊆ {i} := fun v hv ↦ by
          by_contra hvi
          rw [Finset.mem_singleton] at hvi
          exact Finset.notMem_empty v (hemp ▸ Finset.mem_erase.mpr ⟨hvi, hv⟩)
        have hle : α.degree ≤ 1 := by
          rw [Finsupp.degree_apply]
          exact (Finset.sum_le_sum_of_subset hsub).trans (by simp [hi α hα])
        omega
      obtain ⟨r, hr⟩ := hsub_ne
      exact ⟨r, (Finset.mem_erase.mp hr).1⟩
  have hJ_eq : J = ∏ a : Fin 2, coordVarIdeal k (S a) := by
    have hmon : IsMonomialIdeal (∏ a : Fin 2, coordVarIdeal k (S a)) :=
      (isPolymatroidalIdeal_finset_prod_coordVarIdeal S Finset.univ).isMonomialIdeal
    refine Ideal.ext fun f ↦ ?_
    have hmem (γ : W →₀ ℕ) :
        monomial γ (1 : k) ∈ J ↔ monomial γ (1 : k) ∈ ∏ a : Fin 2, coordVarIdeal k (S a) := by
      have hpow : (∏ a : Fin 2, coordVarIdeal k (S a)) =
          ∏ a : Fin 2, (coordVarIdeal k (S a)) ^ 1 :=
        Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm
      rw [hpow, prod_coordVarIdeal_pow_eq_iInf S hdisj Finset.univ 1]
      simp only [Finset.mem_univ, iInf_pos, pow_one, Ideal.mem_iInf, Fin.forall_fin_two,
        mem_coordVarIdeal_monomial_one_iff]
      constructor
      · intro hγ
        obtain ⟨α, hα, hαγ⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hγ)
        have hdeg := hd.2 α hα
        have h1 : 1 ≤ γ i := by have := hαγ i; rw [hi α hα] at this; exact this
        have hsub_ne : (α.support.erase i).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : α.support ⊆ {i} := fun v hv ↦ by
            by_contra hvi
            rw [Finset.mem_singleton] at hvi
            exact Finset.notMem_empty v (hemp ▸ Finset.mem_erase.mpr ⟨hvi, hv⟩)
          have hle : α.degree ≤ 1 := by
            rw [Finsupp.degree_apply]
            exact (Finset.sum_le_sum_of_subset hsub).trans (by simp [hi α hα])
          omega
        obtain ⟨r, hr⟩ := hsub_ne
        have hr_pos : 1 ≤ α r :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hr).2)
        exact ⟨⟨i, rfl, h1⟩, ⟨r, (Finset.mem_erase.mp hr).1, (hr_pos.trans (hαγ r))⟩⟩
      · rintro ⟨⟨w, hwi, hi1⟩, ⟨r, hri, hr1⟩⟩
        change w ∈ ({i} : Set W) at hwi
        rw [Set.mem_singleton_iff] at hwi
        rw [hwi] at hi1
        obtain ⟨α, hα, hrα⟩ := mem_idealVarSupport_iff.mp ((isFullSupported_iff J).mp hfull r)
        have hle : α ≤ γ := fun v ↦ by
          have hdeg := hd.2 α hα
          have hαr : α r = 1 := le_antisymm (hJ.le_one_of_mem_minimalMonomialExponents hα r)
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrα))
          rcases eq_or_ne v i with rfl | hvi
          · rw [hi α hα]; exact hi1
          · rcases eq_or_ne v r with rfl | hvr
            · rw [hαr]; exact hr1
            · by_contra! hpos
              have hi_supp : i ∈ α.support :=
                Finsupp.mem_support_iff.mpr (by rw [hi α hα]; exact one_ne_zero)
              have hv_supp : v ∈ α.support :=
                Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hpos))
              have hsub : {i, r, v} ⊆ α.support := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hi_supp
                · rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact hrα
                  · rw [Finset.mem_singleton] at hx; exact hx ▸ hv_supp
              have hsum_sub : ∑ x ∈ ({i, r, v} : Finset W), α x ≤ α.degree := by
                rw [Finsupp.degree_apply]
                exact Finset.sum_le_sum_of_subset hsub
              have hir : i ∉ ({r, v} : Finset W) := by
                simp [hri.symm, hvi.symm]
              have hrv : r ∉ ({v} : Finset W) := by simp [hvr.symm]
              rw [Finset.sum_insert hir, Finset.sum_insert hrv, Finset.sum_singleton] at hsum_sub
              have hαi : α i = 1 := hi α hα
              omega
        exact monomial_one_mem_of_le hle hα.prop
    rw [hJ.isPolymatroidalIdeal.isMonomialIdeal.mem_iff, hmon.mem_iff]
    exact ⟨fun h γ hγ ↦ (hmem γ).mp (h γ hγ), fun h γ hγ ↦ (hmem γ).mpr (h γ hγ)⟩
  rw [hJ_eq]
  exact ⟨assStabilityIndex_prod_coordVarIdeal_eq_one S hdisj hne,
    depthStabilityIndex_prod_coordVarIdeal_eq_one S hdisj hne⟩

private lemma full_deg_two_gcdFree_of_component_eq_one {W : Type v} {k : Type u} [Field k]
    [Finite W] [Nonempty W] {J : Ideal (MvPolynomial W k)} (hJ : IsMatroidalIdeal J)
    (hfull : IsFullSupported J) (hgcd : IsGcdFree J) (hJ_ne_top : J ≠ ⊤)
    (hd : IsGeneratedInSingleDegree J 2) (hs1 : linearRelationComponentCount J = 1) :
    assStabilityIndex J = 2 ∧ depthStabilityIndex J = 2 := by
  let _ : Fintype W := Fintype.ofFinite W
  have hmem : idealOfVars W k ∈ stableAssociatedPrimes J :=
    (hJ.isPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
      hfull hgcd hJ_ne_top).mpr hs1
  have hdrop := hJ.depth_sq_lt_depth_of_linearRelationComponentCount_lt hfull hgcd hJ_ne_top hd
    (by omega)
  rw [hJ.depth_idealOfVars_quotient_eq_sub_one hfull hJ_ne_top hd] at hdrop
  have hd2_eq0 :
      (idealOfVars W k).depth (ModuleCat.of (MvPolynomial W k) (MvPolynomial W k ⧸ J ^ 2)) = 0 := by
    cases h : (idealOfVars W k).depth
        (ModuleCat.of (MvPolynomial W k) (MvPolynomial W k ⧸ J ^ 2)) with
    | top => rw [h] at hdrop; exact False.elim (not_lt_of_gt (ENat.natCast_lt_top 1) hdrop)
    | coe m =>
      rw [h] at hdrop
      have hm : m < 1 := Nat.cast_lt.mp hdrop
      rw [show m = 0 by omega]; rfl
  have hdst2 : depthStabilityIndex J = 2 := by
    refine le_antisymm (depthStabilityIndex_le_of_forall (by omega) fun t ht ↦ ?_) ?_
    · have ht0 : (idealOfVars W k).depth
          (ModuleCat.of (MvPolynomial W k) (MvPolynomial W k ⧸ J ^ t)) = 0 :=
        le_antisymm (hd2_eq0 ▸ hJ.isPolymatroidalIdeal.depth_idealOfVars_quotient_pow_antitone ht)
          bot_le
      rw [ht0, hd2_eq0]
    · by_contra! hlt
      have hdst1 : depthStabilityIndex J = 1 := by
        have := one_le_depthStabilityIndex_of_exists hJ.isPolymatroidalIdeal.exists_depthStability
        omega
      have hs2 := (hJ.depthStabilityIndex_eq_one_iff hfull hgcd hJ_ne_top hd).mp hdst1
      omega
  have h2_le_ass : 2 ≤ assStabilityIndex J :=
    hdst2 ▸ hJ.isPolymatroidalIdeal.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem hmem
  have hJ2m := (hJ.isPolymatroidalIdeal.pow 2).isMonomialIdeal
  have hmax_mem2 : idealOfVars W k ∈ (J ^ 2).associatedPrimes :=
    hJ2m.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mpr hd2_eq0
  have hass_le2 : assStabilityIndex J ≤ 2 := by
    refine assStabilityIndex_le_of_forall (by omega) fun t ht ↦ ?_
    refine Set.Subset.antisymm (fun P hPt ↦ ?_)
      (hJ.isPolymatroidalIdeal.associatedPrimes_pow_mono ht)
    by_cases hPmax : P = idealOfVars W k
    · exact hPmax ▸ hmax_mem2
    · have h1 : P ∈ (J ^ t).associatedPrimes ∧ P ≠ idealOfVars W k := ⟨hPt, hPmax⟩
      have hJtm := (hJ.isPolymatroidalIdeal.pow t).isMonomialIdeal
      obtain ⟨u, Q, hQ, rfl⟩ :=
        hJtm.mem_associatedPrimes_ne_idealOfVars_iff.mp h1
      rw [monomialLocalization_pow] at hQ
      have hJu_deg1 : IsGeneratedInSingleDegree
          (MvPolynomial.monomialLocalization J {v | v ≠ u}) 1 := by
        simpa using hJ.isGeneratedInSingleDegree_monomialLocalization_ne hd
          ((isFullSupported_iff J).mp hfull u)
      have hJu_stab :=
        (hJ.isPolymatroidalIdeal.monomialLocalization {v | v ≠ u}).exists_assStability
      have hJu_eq : ((MvPolynomial.monomialLocalization J {v | v ≠ u}) ^ t).associatedPrimes =
          ((MvPolynomial.monomialLocalization J {v | v ≠ u}) ^ 2).associatedPrimes := by
        rw [associatedPrimes_pow_eq_of_assStabilityIndex_le hJu_stab
            (le_trans (le_of_eq (hJu_deg1.assStabilityIndex_eq_one)) (by omega : 1 ≤ t)),
          associatedPrimes_pow_eq_of_assStabilityIndex_le hJu_stab
            (le_trans (le_of_eq (hJu_deg1.assStabilityIndex_eq_one)) (by omega : 1 ≤ 2))]
      rw [hJu_eq, ← monomialLocalization_pow] at hQ
      exact (hJ2m.mem_associatedPrimes_ne_idealOfVars_iff.mpr ⟨u, Q, hQ, rfl⟩).1
  exact ⟨le_antisymm hass_le2 h2_le_ass, hdst2⟩

/-- **Karimi–Mafi Degree `≤ 2` Equality (`[KM 2.12]`)**: for any polymatroidal ideal `I`
generated in degree `d ≤ 2` over a field `k` and finite variable set `V`,
`assStabilityIndex I = depthStabilityIndex I`. -/
theorem IsPolymatroidalIdeal.assStabilityIndex_eq_depthStabilityIndex_of_deg_le_two
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) {d : ℕ} (hd : IsGeneratedInSingleDegree I d) (hd2 : d ≤ 2) :
    assStabilityIndex I = depthStabilityIndex I := by
  by_cases hbot : I = ⊥
  · subst hbot; rw [assStabilityIndex_bot, depthStabilityIndex_bot]
  · by_cases htop : I = ⊤
    · subst htop; rw [assStabilityIndex_top, depthStabilityIndex_top]
    · have hd1 : 1 ≤ d := hI.one_le_degree_of_ne_bot_ne_top hbot htop hd
      rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · rw [hd.assStabilityIndex_eq_one, hd.depthStabilityIndex_eq_one]
      · rw [← hI.assStabilityIndex_monomialLocalization_idealVarSupport,
          ← hI.depthStabilityIndex_monomialLocalization_idealVarSupport]
        let S := idealVarSupport I
        let J := MvPolynomial.monomialLocalization I S
        have hJ : IsPolymatroidalIdeal J := hI.monomialLocalization S
        have hJ_full : IsFullSupported J := hI.isFullSupported_monomialLocalization_idealVarSupport
        have hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S, α v = 0 := fun α hα v hv ↦
          Finsupp.notMem_support_iff.mp fun h ↦ hv (mem_idealVarSupport_iff.mpr ⟨α, hα, h⟩)
        have hminJ := hI.minimalMonomialExponents_monomialLocalization_of_const_compl hbot S hc
        have hJ_deg : IsGeneratedInSingleDegree J 2 := by
          refine ⟨hJ.isMonomialIdeal, fun β hβ ↦ ?_⟩
          rw [hminJ] at hβ; obtain ⟨α, hα, rfl⟩ := hβ
          rw [degree_subtypeDomain_eq_of_support_subset _ fun v hv ↦
            mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩, hd.2 α hα]
        have hJ_ne_bot : J ≠ ⊥ := by
          obtain ⟨α₀, hα₀⟩ := hI.minimalMonomialExponents_nonempty hbot
          intro hJb
          have hmem : monomial (α₀.subtypeDomain (· ∈ S)) (1 : k) ∈
              MvPolynomial.monomialLocalization I S := by
            rw [monomialLocalization_def, ← monomialLocMap_monomial α₀ (1 : k)]
            exact Ideal.mem_map_of_mem _ hα₀.prop
          change _ ∈ J at hmem
          rw [hJb, Ideal.mem_bot, monomial_eq_zero] at hmem; exact one_ne_zero hmem
        have hJ_ne_top : J ≠ ⊤ := by
          obtain ⟨β, hβ⟩ := hJ.minimalMonomialExponents_nonempty hJ_ne_bot
          exact ne_top_of_exists_minExp_ne_zero hβ fun h0 ↦ by
            have := hJ_deg.2 β hβ; rw [h0, map_zero] at this; omega
        by_cases hsq : IsSquarefreeMonomialIdeal J
        · let hJ_mat : IsMatroidalIdeal J := (isMatroidalIdeal_iff J).mpr ⟨hJ, hsq⟩
          by_cases hgcd : IsGcdFree J
          · have hnt : Nontrivial ↥S := hgcd.nontrivial_of_ne_top hJ.isMonomialIdeal hJ_ne_top
            obtain ⟨x₀, _, _⟩ := hnt
            let _ : Nonempty ↥S := ⟨x₀⟩
            have hle2 := hJ.linearRelationComponentCount_le hJ_full hJ_deg
            have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal hJ hJ_full hgcd
            have hpos : 1 ≤ linearRelationComponentCount J := by
              rw [linearRelationComponentCount_eq_card_connectedComponent huniv]
              exact Nat.card_pos_iff.mpr
                ⟨⟨(linearRelationGraph J).connectedComponentMk x₀⟩, inferInstance⟩
            rcases (by omega : linearRelationComponentCount J = 1 ∨
                linearRelationComponentCount J = 2) with hs1 | hs2
            · have h2 := full_deg_two_gcdFree_of_component_eq_one hJ_mat hJ_full hgcd hJ_ne_top
                hJ_deg hs1
              rw [h2.1, h2.2]
            · rw [(hJ_mat.assStabilityIndex_eq_one_iff hJ_full hgcd hJ_ne_top hJ_deg).mpr hs2,
                (hJ_mat.depthStabilityIndex_eq_one_iff hJ_full hgcd hJ_ne_top hJ_deg).mpr hs2]
          · have h1 := full_deg_two_eq_one_of_not_gcdFree hJ_mat hJ_full hJ_ne_bot hJ_deg hgcd
            rw [h1.1, h1.2]
        · have h1 := hJ.assStabilityIndex_eq_one_of_deg_two_of_not_squarefree
            hJ_full hJ_ne_bot hJ_deg hsq
          rw [h1.1, h1.2]

/-- **Karimi–Mafi Degree-`2` Dichotomy (Case `= 1`, `[KM 2.13]`)**: a fully supported matroidal
ideal of degree `2` with `idealOfVars V k ∉ stableAssociatedPrimes I` has `assStabilityIndex I = 1`.
-/
theorem IsMatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_notMem
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hd : IsGeneratedInSingleDegree I 2)
    (hnot : idealOfVars V k ∉ stableAssociatedPrimes I) :
    assStabilityIndex I = 1 := by
  classical
  by_cases htop : I = ⊤
  · subst htop; exact assStabilityIndex_top
  · by_cases hbot : I = ⊥
    · subst hbot; exact assStabilityIndex_bot
    · by_cases hgcd : IsGcdFree I
      · have hnt : Nontrivial V :=
          hgcd.nontrivial_of_ne_top hI.isPolymatroidalIdeal.isMonomialIdeal htop
        obtain ⟨x₀, _, _⟩ := hnt
        let _ : Nonempty V := ⟨x₀⟩
        have hne1 : linearRelationComponentCount I ≠ 1 := fun h1 ↦ hnot
          ((hI.isPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
            hfull hgcd htop).mpr h1)
        have hle2 := hI.isPolymatroidalIdeal.linearRelationComponentCount_le hfull hd
        have huniv := linearRelationVertices_eq_univ_of_isPolymatroidalIdeal
          hI.isPolymatroidalIdeal hfull hgcd
        have hpos : 1 ≤ linearRelationComponentCount I := by
          rw [linearRelationComponentCount_eq_card_connectedComponent huniv]
          exact Nat.card_pos_iff.mpr
            ⟨⟨(linearRelationGraph I).connectedComponentMk x₀⟩, inferInstance⟩
        exact (hI.assStabilityIndex_eq_one_iff hfull hgcd htop hd).mpr (by omega)
      · exact (full_deg_two_eq_one_of_not_gcdFree hI hfull hbot hd hgcd).1

/-- **Karimi–Mafi Degree-`2` Dichotomy (Case `= 2`, `[KM 2.13]`)**: a nonzero fully supported
matroidal ideal of degree `2` with `idealOfVars V k ∈ stableAssociatedPrimes I` has
`assStabilityIndex I = 2`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_two_of_deg_two_of_mem
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥)
    (hd : IsGeneratedInSingleDegree I 2) (hmem : idealOfVars V k ∈ stableAssociatedPrimes I) :
    assStabilityIndex I = 2 := by
  classical
  have htop : I ≠ ⊤ := fun ht ↦ by
    obtain ⟨t, _, hm⟩ := mem_stableAssociatedPrimes_iff.mp hmem
    exact notMem_associatedPrimes_top _ (by simpa [ht, Ideal.top_pow] using hm t le_rfl)
  have hgcd : IsGcdFree I := by
    by_contra hngcd
    have h1 := (full_deg_two_eq_one_of_not_gcdFree hI hfull hne_bot hd hngcd).2
    have hmem1 : idealOfVars V k ∈ (I ^ 1).associatedPrimes := by
      obtain ⟨t, ht, hm⟩ := mem_stableAssociatedPrimes_iff.mp hmem
      have hJtm := (hI.isPolymatroidalIdeal.pow t).isMonomialIdeal
      have h0t := hJtm.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mp (hm t le_rfl)
      have heq1 := (MvPolynomial.depthStabilityIndex_eq_one_iff
        hI.isPolymatroidalIdeal.exists_depthStability).mp h1 t ht
      rw [h0t] at heq1
      have hJ1m := (hI.isPolymatroidalIdeal.pow 1).isMonomialIdeal
      exact hJ1m.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mpr
        (by rw [pow_one]; exact heq1.symm)
    have hnt : Nonempty V := by
      obtain ⟨α, hα⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
      have hdeg := hd.2 α hα
      have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      obtain ⟨v, _⟩ := Finsupp.support_nonempty_iff.mpr hα0
      exact ⟨v⟩
    have hdep1 := hI.depth_idealOfVars_quotient_eq_sub_one hfull htop hd
    have hJ1m := (hI.isPolymatroidalIdeal.pow 1).isMonomialIdeal
    have hdep0 := hJ1m.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mp hmem1
    rw [pow_one, hdep1] at hdep0
    have : (1 : ℕ∞) = 0 := hdep0
    exact one_ne_zero this
  have hnt : Nontrivial V := hgcd.nontrivial_of_ne_top hI.isPolymatroidalIdeal.isMonomialIdeal htop
  obtain ⟨x₀, _, _⟩ := hnt
  let _ : Nonempty V := ⟨x₀⟩
  have hs1 :=
    (hI.isPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
      hfull hgcd htop).mp hmem
  exact (full_deg_two_gcdFree_of_component_eq_one hI hfull hgcd htop hd hs1).1

/-- General support version of `assStabilityIndex_eq_one_of_deg_two_of_notMem`: if `I ≠ ⊥` is
matroidal of degree `2` and `coordVarIdeal k (idealVarSupport I) ∉ stableAssociatedPrimes I`,
then `assStabilityIndex I = 1`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_one_of_deg_two_of_notMem_support
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) (hne_bot : I ≠ ⊥) (hd : IsGeneratedInSingleDegree I 2)
    (hnot : coordVarIdeal k (idealVarSupport I) ∉ stableAssociatedPrimes I) :
    assStabilityIndex I = 1 := by
  let S := idealVarSupport I
  let J := MvPolynomial.monomialLocalization I S
  rw [← hI.isPolymatroidalIdeal.assStabilityIndex_monomialLocalization_idealVarSupport]
  have hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S, α v = 0 := fun α hα v hv ↦
    Finsupp.notMem_support_iff.mp fun h ↦ hv (mem_idealVarSupport_iff.mpr ⟨α, hα, h⟩)
  have hIp := hI.isPolymatroidalIdeal
  have hminJ :=
    hIp.minimalMonomialExponents_monomialLocalization_of_const_compl hne_bot S hc
  have hJ_deg : IsGeneratedInSingleDegree J 2 := by
    refine ⟨(hI.monomialLocalization S).isPolymatroidalIdeal.isMonomialIdeal, fun β hβ ↦ ?_⟩
    rw [hminJ] at hβ; obtain ⟨α, hα, rfl⟩ := hβ
    rw [degree_subtypeDomain_eq_of_support_subset _ fun v hv ↦
      mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩, hd.2 α hα]
  have hJ_not : idealOfVars (↥S) k ∉ stableAssociatedPrimes J := fun hmem ↦ hnot <| by
    obtain ⟨t₀, ht₀, hm⟩ := mem_stableAssociatedPrimes_iff.mp hmem
    refine mem_stableAssociatedPrimes_iff.mpr ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    refine (hIp.coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport
      t S).mpr ⟨le_rfl, ?_⟩
    have hunivS : (Subtype.val ⁻¹' S : Set ↥S) = Set.univ := by
      ext x; exact iff_true_intro x.2
    rw [hunivS, coordVarIdeal_univ]
    exact hm t ht
  exact (hI.monomialLocalization S).assStabilityIndex_eq_one_of_deg_two_of_notMem
    hIp.isFullSupported_monomialLocalization_idealVarSupport hJ_deg hJ_not

/-- General support version of `assStabilityIndex_eq_two_of_deg_two_of_mem`: if `I ≠ ⊥` is
matroidal of degree `2` and `coordVarIdeal k (idealVarSupport I) ∈ stableAssociatedPrimes I`,
then `assStabilityIndex I = 2`. -/
theorem IsMatroidalIdeal.assStabilityIndex_eq_two_of_deg_two_of_mem_support
    {V : Type v} {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMatroidalIdeal I) (hne_bot : I ≠ ⊥) (hd : IsGeneratedInSingleDegree I 2)
    (hmem : coordVarIdeal k (idealVarSupport I) ∈ stableAssociatedPrimes I) :
    assStabilityIndex I = 2 := by
  let S := idealVarSupport I
  let J := MvPolynomial.monomialLocalization I S
  rw [← hI.isPolymatroidalIdeal.assStabilityIndex_monomialLocalization_idealVarSupport]
  have hc : ∀ α ∈ minimalMonomialExponents I, ∀ v ∉ S, α v = 0 := fun α hα v hv ↦
    Finsupp.notMem_support_iff.mp fun h ↦ hv (mem_idealVarSupport_iff.mpr ⟨α, hα, h⟩)
  have hIp := hI.isPolymatroidalIdeal
  have hminJ :=
    hIp.minimalMonomialExponents_monomialLocalization_of_const_compl hne_bot S hc
  have hJ_deg : IsGeneratedInSingleDegree J 2 := by
    refine ⟨(hI.monomialLocalization S).isPolymatroidalIdeal.isMonomialIdeal, fun β hβ ↦ ?_⟩
    rw [hminJ] at hβ; obtain ⟨α, hα, rfl⟩ := hβ
    rw [degree_subtypeDomain_eq_of_support_subset _ fun v hv ↦
      mem_idealVarSupport_iff.mpr ⟨α, hα, hv⟩, hd.2 α hα]
  have hJ_ne_bot : J ≠ ⊥ := by
    obtain ⟨α₀, hα₀⟩ := hIp.minimalMonomialExponents_nonempty hne_bot
    intro hJb
    have hmem0 : monomial (α₀.subtypeDomain (· ∈ S)) (1 : k) ∈
        MvPolynomial.monomialLocalization I S := by
      rw [monomialLocalization_def, ← monomialLocMap_monomial α₀ (1 : k)]
      exact Ideal.mem_map_of_mem _ hα₀.prop
    change _ ∈ J at hmem0
    rw [hJb, Ideal.mem_bot, monomial_eq_zero] at hmem0; exact one_ne_zero hmem0
  have hJ_mem : idealOfVars (↥S) k ∈ stableAssociatedPrimes J := by
    obtain ⟨t₀, ht₀, hm⟩ := mem_stableAssociatedPrimes_iff.mp hmem
    refine mem_stableAssociatedPrimes_iff.mpr ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    have hloc := (hIp.coordVarIdeal_mem_associatedPrimes_iff_of_subset_idealVarSupport
      t S).mp (hm t ht)
    have hunivS : (Subtype.val ⁻¹' S : Set ↥S) = Set.univ := by
      ext x; exact iff_true_intro x.2
    rw [hunivS, coordVarIdeal_univ] at hloc
    exact hloc.2
  exact (hI.monomialLocalization S).assStabilityIndex_eq_two_of_deg_two_of_mem
    hIp.isFullSupported_monomialLocalization_idealVarSupport hJ_ne_bot hJ_deg hJ_mem

end KarimiMafi

/-! ### 5. Concrete Witness in `MvPolynomial (Fin 3) ℚ` -/

section Witness

/-- Concrete stability witness on `matroidalWitnessIdeal = (X₀ X₁, X₁ X₂, X₀ X₂)` in
`ℚ[X₀, X₁, X₂]`: `idealOfVars (Fin 3) ℚ ∈ stableAssociatedPrimes`,
`assStabilityIndex = 2`, `depthStabilityIndex = 2`, and `stableDepth = 0`. -/
theorem polymatroidStability_witness_finThree_rat :
    IsMatroidalIdeal matroidalWitnessIdeal ∧
      IsFullSupported matroidalWitnessIdeal ∧
      IsGcdFree matroidalWitnessIdeal ∧
      idealOfVars (Fin 3) ℚ ∈ stableAssociatedPrimes matroidalWitnessIdeal ∧
      assStabilityIndex matroidalWitnessIdeal = 2 ∧
      depthStabilityIndex matroidalWitnessIdeal = 2 ∧
      stableDepth matroidalWitnessIdeal = 0 := by
  have hI := isMatroidalIdeal_matroidalWitnessIdeal
  have hfull := isFullSupported_matroidalWitnessIdeal
  have hgcd := isGcdFree_matroidalWitnessIdeal
  have hd : IsGeneratedInSingleDegree matroidalWitnessIdeal 2 := by
    refine ⟨hI.isPolymatroidalIdeal.isMonomialIdeal, fun α hα ↦ ?_⟩
    have hspan : matroidalWitnessIdeal = Ideal.span ((fun β : Fin 3 →₀ ℕ ↦ monomial β (1 : ℚ)) ''
        {Finsupp.single 0 1 + Finsupp.single 1 1,
          Finsupp.single 1 1 + Finsupp.single 2 1,
          Finsupp.single 0 1 + Finsupp.single 2 1}) := by
      rw [matroidalWitnessIdeal_def]
      congr 1; ext p
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, X,
        monomial_mul_monomial, mul_one]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> simp
    have hsub := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hα
    rcases hsub with rfl | rfl | rfl <;> simp [Finsupp.degree_single]
  have hne_top : matroidalWitnessIdeal ≠ ⊤ := by
    obtain ⟨α, hα⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hgcd.ne_bot
    exact ne_top_of_exists_minExp_ne_zero hα fun h0 ↦ by
      have := hd.2 α hα; rw [h0, map_zero] at this; omega
  have hmem : idealOfVars (Fin 3) ℚ ∈ stableAssociatedPrimes matroidalWitnessIdeal :=
    (hI.isPolymatroidalIdeal.idealOfVars_mem_stableAssociatedPrimes_iff_componentCount_eq_one
      hfull hgcd hne_top).mpr linearRelationComponentCount_matroidalWitnessIdeal
  have hass2 : assStabilityIndex matroidalWitnessIdeal = 2 :=
    hI.assStabilityIndex_eq_two_of_deg_two_of_mem hfull hgcd.ne_bot hd hmem
  have hdst2 : depthStabilityIndex matroidalWitnessIdeal = 2 :=
    (hI.isPolymatroidalIdeal.assStabilityIndex_eq_depthStabilityIndex_of_deg_le_two hd
      (by omega)).symm.trans hass2
  have hsdep0 : stableDepth matroidalWitnessIdeal = 0 := by
    rw [stableDepth_def, hdst2]
    have hm2 : idealOfVars (Fin 3) ℚ ∈ (matroidalWitnessIdeal ^ 2).associatedPrimes := by
      rw [← hass2, ← stableAssociatedPrimes_eq_associatedPrimes_pow
        hI.isPolymatroidalIdeal.exists_assStability]
      exact hmem
    have hJ2m := (hI.isPolymatroidalIdeal.pow 2).isMonomialIdeal
    exact hJ2m.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero.mp hm2
  exact ⟨hI, hfull, hgcd, hmem, hass2, hdst2, hsdep0⟩

end Witness

end MvPolynomial
