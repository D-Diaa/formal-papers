module

public import PaperLib.AlgebraicTopology.Cohomology.RelativeCellVanishing

/-!
# Simplicial Cell-Attachment and Skeleton Vanishing in Relative Alexander–Spanier Cohomology

This module builds on `PaperLib.AlgebraicTopology.Cohomology.RelativeCellVanishing` to establish:

1. **Compact-support relative homotopy invariance** (without ambient compactness or metrizability):
   `AlgebraicTopology.subsingleton_relASCohomology_of_compact_support_sdr`.
2. **Simplicial single-cell attachment vanishing** (arbitrary finite or infinite complexes):
   `AlgebraicTopology.subsingleton_relASCohomology_adjoin_simplex`.

## Main declarations

- `AlgebraicTopology.subsingleton_relASCohomology_of_compact_support_sdr`
- `AlgebraicTopology.subsingleton_relASCohomology_adjoin_simplex`
-/

@[expose] public section

open Filter Set Topology Metric TauCeti TauCeti.SetLike

namespace AlgebraicTopology

universe u v

/-! ### 1. Compact-Support Relative Homotopy Invariance -/

section CompactSupportSDR

private def relPrismTuple' {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (p : Fin (k + 1)) (x : Fin (k + 1) → W) : Fin (k + 2) → Z :=
  fun j ↦ if h : (j : ℕ) ≤ (p : ℕ) then f (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
    else g (x ⟨(j : ℕ) - 1, by omega⟩)

/-- **Compact-support relative homotopy invariance for Alexander–Spanier cohomology** (without any
compactness or metrizability assumption on `Z`): if `A ⊆ Z` is closed, `K ⊆ Z` is compact with
`Z \ K ⊆ A`, `r : C(Z, A)`, and `H : ContinuousMap.Homotopy (ContinuousMap.id Z) (ι.comp r)`
fixes `A` pointwise (`∀ t, ∀ a : A, H (t, a.1) = a.1`), then `RelASCohomology Z A k` is a
subsingleton in every degree `k : ℕ`. -/
theorem subsingleton_relASCohomology_of_compact_support_sdr {Z : Type u}
    [TopologicalSpace Z] {A K : Set Z} (hK : IsCompact K)
    (hAK : (univ : Set Z) \ K ⊆ A) (r : C(Z, A))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Z)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)).comp r))
    (hH_fix : ∀ (t : unitInterval) (a : A), H (t, a.1) = a.1) (k : ℕ) :
    Subsingleton (RelASCohomology Z A k) := by
  classical
  let ι : C(A, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hidA : ContinuousMap.id Z '' A ⊆ A := by rintro _ ⟨a, ha, rfl⟩; exact ha
  have hcompA : (ι.comp r) '' A ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact (r a).2
  have h1 : ∀ x, relASCohomologyMap (ContinuousMap.id Z) hidA k x = x := fun x ↦ by
    rw [relASCohomologyMap_id]; rfl
  have h0 : ∀ x, relASCohomologyMap (ι.comp r) hcompA k x = 0 := fun x ↦ by
    have hι : ι '' (univ : Set A) ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hr' : r '' A ⊆ (univ : Set A) := subset_univ _
    rw [relASCohomologyMap_comp r ι hr' hι k, AddMonoidHom.comp_apply]
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
    have hu_zero : relASCohomologyMap ι hι k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) = 0 := by
      rw [relASCohomologyMap_mk]
      have hmem_u : (⟨asCochainMap ι k u.1.1,
          asCochainMap_mem_relASCochainSubgroup ι hι k u.1.2⟩ : RelASCochain A univ k) = 0 := by
        apply Subtype.ext
        obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup A k)
          (asCochainMap ι k u.1.1)
        have hloc : IsLocallyZeroASCochain k
            (fun y : Fin (k + 1) → (univ : Set A) ↦ ψ (Subtype.val ∘ y)) :=
          mem_relASCochainSubgroup_iff.mp
            (hψ ▸ asCochainMap_mem_relASCochainSubgroup ι hι k u.1.2)
        change asCochainMap ι k u.1.1 = 0
        rw [← hψ]
        change asCochainMk ψ = 0
        rw [asCochainMk_eq_zero_iff]
        exact hloc.comp (f := ⟨fun a : A ↦ ⟨a, trivial⟩, Continuous.subtype_mk continuous_id _⟩)
      exact (QuotientAddGroup.eq_zero_iff _).mpr <| by
        cases k with
        | zero => exact Subtype.ext hmem_u
        | succ k =>
          refine (mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨0, ?_⟩
          rw [map_zero]; exact hmem_u.symm
    rw [hu_zero, map_zero]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) u.1.1
  change asCochainMk φ = u.1.1 at hcφ
  have hcocyc : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    have hu2 : asCoboundary Z k u.1.1 = 0 := congrArg Subtype.val u.2
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hu2]
  have hlocA : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → A ↦ φ (Subtype.val ∘ y)) :=
    mem_relASCochainSubgroup_iff.mp (hcφ ▸ u.1.2)
  rw [isLocallyZeroASCochain_iff_forall] at hcocyc hlocA
  choose G hGo hzG hGdφ using hcocyc
  have ha_nbhd : ∀ a : A, ∃ (Ua : Set Z) (Va : Set A), IsOpen Ua ∧ IsOpen Va ∧
      a.1 ∈ Ua ∧ a ∈ Va ∧
      (∀ t : unitInterval, ∀ z ∈ Ua, H (t, z) ∈ G a.1) ∧
      (∀ y : Fin (k + 1) → A, range y ⊆ Va → φ (Subtype.val ∘ y) = 0) := fun a ↦ by
    obtain ⟨Va, hVao, haVa, hVaz⟩ := hlocA a
    have hsub : (univ : Set unitInterval) ×ˢ ({a.1} : Set Z) ⊆ H ⁻¹' G a.1 := by
      rintro ⟨t, z⟩ ⟨_, hz⟩
      change z = a.1 at hz
      rw [mem_preimage, hz, hH_fix t a]
      exact hzG a.1
    obtain ⟨U1, Ua, hU1o, hUao, hU1sub, haUa, hprod⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton
        ((hGo a.1).preimage H.continuous) hsub
    refine ⟨Ua, Va, hUao, hVao, haUa (mem_singleton _), haVa,
      fun t z hz ↦ hprod ⟨hU1sub (mem_univ t), hz⟩, hVaz⟩
  choose Ua Va hUao hVao haUa haVa hHUa hVaφ using ha_nbhd
  let Uopen : Set Z := ⋃ a : A, Ua a
  have hUopen : IsOpen Uopen := isOpen_iUnion hUao
  have hAUopen : A ⊆ Uopen := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, haUa ⟨z, hz⟩⟩
  let Krem : Set Z := K \ Uopen
  have hKrem : IsCompact Krem := hK.diff hUopen
  have hpt : ∀ (t₀ : unitInterval) (z₀ : Z), ∃ (rI : ℝ) (V : Set Z) (g₀ : Z),
      0 < rI ∧ IsOpen V ∧ z₀ ∈ V ∧
      ∀ s ∈ Metric.ball t₀ rI, ∀ z ∈ V, H (s, z) ∈ G g₀ := fun t₀ z₀ ↦ by
    obtain ⟨U₀, V₀, hU₀, hV₀, htU, hzV, hsub⟩ := isOpen_prod_iff.mp
      ((hGo (H (t₀, z₀))).preimage H.continuous) t₀ z₀ (hzG (H (t₀, z₀)))
    obtain ⟨rI, hrI, hrball⟩ := Metric.isOpen_iff.mp hU₀ t₀ htU
    exact ⟨rI, V₀, H (t₀, z₀), hrI, hV₀, hzV, fun s hs z hz ↦ hsub ⟨hrball hs, hz⟩⟩
  have hslice : ∀ t₀ : unitInterval, ∃ rI : ℝ, 0 < rI ∧ ∀ z₀ ∈ Krem,
      ∃ (V : Set Z) (g₀ : Z), IsOpen V ∧ z₀ ∈ V ∧
        ∀ s ∈ Metric.ball t₀ rI, ∀ z ∈ V, H (s, z) ∈ G g₀ := fun t₀ ↦ by
    choose rI V g₀ hrI hVo hzV hsub using hpt t₀
    obtain ⟨T, hTcov⟩ := hKrem.elim_finite_subcover (fun z₀ ↦ V z₀) hVo
      fun z₀ _ ↦ mem_iUnion.mpr ⟨z₀, hzV z₀⟩
    by_cases hTne : T.Nonempty
    · refine ⟨T.inf' hTne rI, (Finset.lt_inf'_iff hTne).mpr fun z _ ↦ hrI z, fun z₀ hz₀ ↦ ?_⟩
      obtain ⟨z₁, hz₁T, hz₀V⟩ := mem_iUnion₂.mp (hTcov hz₀)
      exact ⟨V z₁, g₀ z₁, hVo z₁, hz₀V, fun s hs z hz ↦
        hsub z₁ s (lt_of_lt_of_le hs (Finset.inf'_le rI hz₁T)) z hz⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      refine ⟨1, one_pos, fun z₀ hz₀ ↦ ?_⟩
      exfalso; have := hTcov hz₀; simp [hTne] at this
  choose rt hrt hKrem_slice using hslice
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t ↦ Metric.isOpen_ball (x := t) (ε := rt t))
    (eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrt t)⟩).symm.le
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ
  let N1 := N + 1
  have hN1_pos : 0 < N1 := Nat.succ_pos N
  have hN1_lt : 1 / (N1 : ℝ) < δ := by
    have h1 : 1 / ((N : ℝ) + 1) < δ := hN_lt
    simpa [N1] using h1
  let slice : unitInterval → C(Z, Z) := fun t ↦ H.toContinuousMap.curry t
  have hslice_mem : ∀ t : unitInterval, slice t '' A ⊆ A := by
    rintro t _ ⟨a, ha, rfl⟩
    change H (t, a) ∈ A
    rw [hH_fix t ⟨a, ha⟩]; exact ha
  let pts : ℕ → unitInterval := fun m ↦ ⟨min (max ((m : ℝ) / (N1 : ℝ)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have hpts_val : ∀ m ≤ N1, (pts m : ℝ) = (m : ℝ) / (N1 : ℝ) := fun m hm ↦ by
    have h0 : 0 ≤ (m : ℝ) / (N1 : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N1)
    have h1 : (m : ℝ) / (N1 : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN1_pos)).mpr
      (Nat.cast_le.mpr hm)
    simp [pts, max_eq_left h0, min_eq_left h1]
  have hstep : ∀ m < N1,
      relASCohomologyMap (slice (pts m)) (hslice_mem (pts m)) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) =
      relASCohomologyMap (slice (pts (m + 1))) (hslice_mem (pts (m + 1))) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
    intro m hm
    let s := pts m
    let t := pts (m + 1)
    let f : C(Z, Z) := slice s
    let g : C(Z, Z) := slice t
    have hdist_st : dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, hpts_val m hm.le, hpts_val (m + 1) hm]
      have hNpos : (0 : ℝ) < N1 := Nat.cast_pos.mpr hN1_pos
      rw [show ((m : ℝ) / (N1 : ℝ)) - (((m + 1 : ℕ) : ℝ) / (N1 : ℝ)) = -(1 / (N1 : ℝ)) by
        push_cast; ring, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hNpos.le)]
      exact hN1_lt
    obtain ⟨t₀, ht₀⟩ := hleb s (mem_univ _)
    have hs_ball : s ∈ Metric.ball t₀ (rt t₀) := ht₀ (Metric.mem_ball_self hδ)
    have ht_ball : t ∈ Metric.ball t₀ (rt t₀) := ht₀ (by
      rw [Metric.mem_ball, dist_comm]; exact hdist_st)
    have hP_loc : IsLocallyZeroASCochain k (rawASPrism k f g (rawASCoboundary k φ)) := by
      rw [isLocallyZeroASCochain_iff_forall]
      intro z₀
      by_cases hz₀U : z₀ ∈ Uopen
      · obtain ⟨a, ha⟩ := mem_iUnion.mp hz₀U
        refine ⟨Ua a, hUao a, ha, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
        have h0 : rawASCoboundary k φ (relPrismTuple' (⇑f) (⇑g) p x) = 0 := by
          refine hGdφ a.1 _ ?_
          rintro _ ⟨r, rfl⟩
          dsimp only [relPrismTuple']
          split_ifs with hr
          · exact hHUa a s _ (hx ⟨⟨r, lt_of_le_of_lt hr p.isLt⟩, rfl⟩)
          · exact hHUa a t _ (hx ⟨⟨(r : ℕ) - 1, by omega⟩, rfl⟩)
        change (-1 : ℤ) ^ (p : ℕ) * rawASCoboundary k φ (relPrismTuple' (⇑f) (⇑g) p x) = 0
        rw [h0, mul_zero]
      · have hz₀K : z₀ ∈ K := by
          by_contra hnotK
          exact hz₀U (hAUopen (hAK ⟨mem_univ z₀, hnotK⟩))
        obtain ⟨V, g₀, hVo, hz₀V, hsub⟩ := hKrem_slice t₀ z₀ ⟨hz₀K, hz₀U⟩
        refine ⟨V, hVo, hz₀V, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
        have h0 : rawASCoboundary k φ (relPrismTuple' (⇑f) (⇑g) p x) = 0 := by
          refine hGdφ g₀ _ ?_
          rintro _ ⟨r, rfl⟩
          dsimp only [relPrismTuple']
          split_ifs with hr
          · exact hsub s hs_ball _ (hx ⟨⟨r, lt_of_le_of_lt hr p.isLt⟩, rfl⟩)
          · exact hsub t ht_ball _ (hx ⟨⟨(r : ℕ) - 1, by omega⟩, rfl⟩)
        change (-1 : ℤ) ^ (p : ℕ) * rawASCoboundary k φ (relPrismTuple' (⇑f) (⇑g) p x) = 0
        rw [h0, mul_zero]
    cases k with
    | zero =>
      simp only [relASCohomologyMap_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change asCochainMap f 0 u.1.1 = asCochainMap g 0 u.1.1
      rw [← hcφ, asCochainMap_asCochainMk, asCochainMap_asCochainMk]
      symm; rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc using 1
      ext z; exact (rawASPrism_zero_rawASCoboundary f g φ z).symm
    | succ k =>
      simp only [relASCohomologyMap_mk]
      symm; rw [← sub_eq_zero, ← map_sub]
      refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relASCoboundarySubgroup_succ_iff k).mpr ?_)
      have hP_rel : asCochainMk (rawASPrism k f g φ) ∈ relASCochainSubgroup Z A k := by
        rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]
        intro a₀
        refine ⟨Va a₀, hVao a₀, haVa a₀, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
        let xA : Fin (k + 2) → A := fun r ↦
          if hr : (r : ℕ) ≤ (p : ℕ) then x ⟨r, lt_of_le_of_lt hr p.isLt⟩
          else x ⟨(r : ℕ) - 1, by omega⟩
        have htuple : relPrismTuple' (⇑f) (⇑g) p (Subtype.val ∘ x) = Subtype.val ∘ xA := by
          ext r
          simp only [relPrismTuple', Function.comp_apply, xA]
          split_ifs with hr
          · exact hH_fix s (x ⟨r, lt_of_le_of_lt hr p.isLt⟩)
          · exact hH_fix t (x ⟨(r : ℕ) - 1, by omega⟩)
        change (-1 : ℤ) ^ (p : ℕ) * φ (relPrismTuple' (⇑f) (⇑g) p (Subtype.val ∘ x)) = 0
        rw [htuple, hVaφ a₀ xA, mul_zero]
        rintro _ ⟨r, rfl⟩
        dsimp only [xA]
        split_ifs <;> exact hx ⟨_, rfl⟩
      refine ⟨⟨asCochainMk (rawASPrism k f g φ), hP_rel⟩, Subtype.ext ?_⟩
      change asCoboundary Z k (asCochainMk (rawASPrism k f g φ)) =
        asCochainMap g (k + 1) u.1.1 - asCochainMap f (k + 1) u.1.1
      rw [← hcφ, asCoboundary_asCochainMk, asCochainMap_asCochainMk, asCochainMap_asCochainMk,
        ← map_sub, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc.neg using 1
      ext z
      have hid := rawASCoboundary_rawASPrism_add k (⇑f) (⇑g) φ z
      simp only [Pi.sub_apply, Pi.neg_apply]; linarith
  have hind : ∀ m ≤ N1,
      relASCohomologyMap (slice (pts 0)) (hslice_mem (pts 0)) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) =
      relASCohomologyMap (slice (pts m)) (hslice_mem (pts m)) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  have h0_eq : slice (pts 0) = ContinuousMap.id Z := by
    ext z; change H (pts 0, z) = z
    rw [show pts 0 = 0 from Subtype.ext (by simp [pts]), H.apply_zero]; rfl
  have hN1_eq : slice (pts N1) = (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)).comp r := by
    ext z; change H (pts N1, z) = (r z).1
    rw [show pts N1 = 1 from Subtype.ext (by
      have hv := hpts_val N1 le_rfl
      rwa [div_self (Nat.cast_ne_zero.mpr hN1_pos.ne')] at hv), H.apply_one]; rfl
  have hcongr : ∀ {f₁ f₂ : C(Z, Z)} (heq : f₁ = f₂) (hf₁ : f₁ '' A ⊆ A) (hf₂ : f₂ '' A ⊆ A),
      relASCohomologyMap f₁ hf₁ k = relASCohomologyMap f₂ hf₂ k := by
    rintro f₁ _ rfl _ _; rfl
  have heq : relASCohomologyMap (ContinuousMap.id Z) hidA k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) =
      relASCohomologyMap (ι.comp r) hcompA k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
    calc relASCohomologyMap (ContinuousMap.id Z) hidA k
            (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u)
        = relASCohomologyMap (slice (pts 0)) (hslice_mem (pts 0)) k
            (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
          rw [hcongr h0_eq.symm hidA (hslice_mem (pts 0))]
      _ = relASCohomologyMap (slice (pts N1)) (hslice_mem (pts N1)) k
            (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := hind N1 le_rfl
      _ = relASCohomologyMap (ι.comp r) hcompA k
            (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
          rw [hcongr hN1_eq (hslice_mem (pts N1)) hcompA]
  rw [← h1 (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u), heq,
    h0 (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u)]

end CompactSupportSDR

/-! ### 2. Simplicial Cell-Attachment Vanishing -/

section SimplicialCellAttachment

/-- Collar deformation retraction data on `StandardSimplex σ` (`mΔ x ≤ 1 / (2 * σ.card)`). -/
private structure StandardSimplexCollarData {ι : Type u} (σ : Finset ι) (hne : σ.Nonempty) where
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  mΔ : AbstractSimplicialComplex.StandardSimplex σ → ℝ
  hmΔ_cont : Continuous mΔ
  hmΔ_nonneg : ∀ x, 0 ≤ mΔ x
  hmΔ_le : ∀ x (w : ι), w ∈ σ → mΔ x ≤ x.1 w
  hmΔ_exists : ∀ x, ∃ w ∈ σ, x.1 w = mΔ x
  hmΔ_eq : ∀ x, mΔ x = σ.inf' hne (fun w ↦ x.1 w)
  defΔ : unitInterval × {x : AbstractSimplicialComplex.StandardSimplex σ | mΔ x ≤ c₀} →
    AbstractSimplicialComplex.StandardSimplex σ
  hdef_cont : Continuous defΔ
  hdef_mem : ∀ z, mΔ (defΔ z) ≤ c₀
  hdef_zero : ∀ x, defΔ (0, x) = x.1
  hdef_one : ∀ x, mΔ (defΔ (1, x)) = 0
  hdef_fix : ∀ t x, mΔ x.1 = 0 → defΔ (t, x) = x.1

private noncomputable def mkStandardSimplexCollarData {ι : Type u}
    (σ : Finset ι) (hne : σ.Nonempty) : StandardSimplexCollarData σ hne := by
  classical
  let Δ := AbstractSimplicialComplex.StandardSimplex σ
  let c₀ : ℝ := 1 / (2 * (σ.card : ℝ))
  have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hc₀_pos : 0 < c₀ := by positivity
  let mΔ : Δ → ℝ := fun x ↦ σ.inf' hne (fun w ↦ x.1 w)
  have hmΔ_nonneg : ∀ x : Δ, 0 ≤ mΔ x := fun x ↦
    Finset.le_inf' hne _ fun w _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg x w
  have hmΔ_le : ∀ (x : Δ) (w : ι), w ∈ σ → mΔ x ≤ x.1 w := fun x w hw ↦
    Finset.inf'_le (fun w ↦ x.1 w) hw
  have hmΔ_exists : ∀ x : Δ, ∃ w ∈ σ, x.1 w = mΔ x := fun x ↦ by
    obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ x.1 w)
    exact ⟨w, hw, heq.symm⟩
  have hsum_σ : ∀ x : Δ, ∑ w ∈ σ, x.1 w = 1 := fun x ↦ by
    have hs := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
    rwa [Finsupp.sum_of_support_subset _
      (AbstractSimplicialComplex.StandardSimplex.support_subset x) _ (fun _ _ ↦ rfl)] at hs
  have hcoordΔ : ∀ w : ι, Continuous (fun x : Δ ↦ x.1 w) := fun w ↦
    (continuous_apply w).comp continuous_induced_dom
  have hmΔ_cont : Continuous mΔ := by
    suffices h : ∀ (s : Finset ι) (hs : s.Nonempty),
        Continuous (fun x : Δ ↦ s.inf' hs (fun w ↦ x.1 w)) from h σ hne
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s _ ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne_s
      · simpa using hcoordΔ a
      · have heq : (fun x : Δ ↦ (insert a s).inf' hs (fun w ↦ x.1 w)) =
            fun x ↦ min (x.1 a) (s.inf' hne_s (fun w ↦ x.1 w)) :=
          funext fun x ↦ Finset.inf'_insert hne_s _
        rw [heq]; exact (hcoordΔ a).min (ih hne_s)
  let ColΔ : Set Δ := {x : Δ | mΔ x ≤ c₀}
  let defRaw : unitInterval × ColΔ → (ι →₀ ℝ) := fun z ↦
    let s := (z.1 : ℝ) * mΔ z.2.1
    Finsupp.onFinset σ
      (fun w ↦ if w ∈ σ then (z.2.1.1 w - s) / (1 - (σ.card : ℝ) * s) else 0)
      (fun w hw ↦ by by_contra h; simp [h] at hw)
  have hden_ge : ∀ z : unitInterval × ColΔ,
      1 / 2 ≤ 1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1) := fun z ↦ by
    have hs_le : (z.1 : ℝ) * mΔ z.2.1 ≤ c₀ :=
      (mul_le_mul z.1.2.2 z.2.2 (hmΔ_nonneg z.2.1) zero_le_one).trans_eq (one_mul c₀)
    have hc0_eq : (σ.card : ℝ) * c₀ = 1 / 2 := by
      dsimp only [c₀]; field_simp [hcard_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hs_le hcard_pos.le]
  have hdef_mem_Δ : ∀ z : unitInterval × ColΔ,
      defRaw z ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
    fun z ↦ by
      have hden_pos : 0 < 1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1) :=
        lt_of_lt_of_le (by norm_num) (hden_ge z)
      have hsupp : (defRaw z).support ⊆ σ := fun w hw ↦ by
        by_contra h; simp [defRaw, h] at hw
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun w ↦ ?_, ?_, hsupp⟩
      · simp only [defRaw, Finsupp.onFinset_apply]
        split_ifs with hw
        · have hs_le_m : (z.1 : ℝ) * mΔ z.2.1 ≤ mΔ z.2.1 :=
            mul_le_of_le_one_left (hmΔ_nonneg z.2.1) z.1.2.2
          exact div_nonneg (sub_nonneg.mpr (hs_le_m.trans (hmΔ_le z.2.1 w hw))) hden_pos.le
        · exact le_rfl
      · rw [Finsupp.sum_of_support_subset (defRaw z) hsupp _ (fun _ _ ↦ rfl)]
        have hcalc : ∑ w ∈ σ, defRaw z w =
            (∑ w ∈ σ, (z.2.1.1 w - (z.1 : ℝ) * mΔ z.2.1)) /
              (1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w hw ↦ by simp [defRaw, hw]
        rw [hcalc, Finset.sum_sub_distrib, hsum_σ z.2.1, Finset.sum_const, nsmul_eq_mul]
        exact div_self hden_pos.ne'
  let defΔ : unitInterval × ColΔ → Δ := fun z ↦ ⟨defRaw z, hdef_mem_Δ z⟩
  have hdef_cont : Continuous defΔ := by
    refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
    change Continuous (fun z : unitInterval × ColΔ ↦ defRaw z w)
    by_cases hw : w ∈ σ
    · have ht : Continuous (fun z : unitInterval × ColΔ ↦ (z.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hm_z : Continuous (fun z : unitInterval × ColΔ ↦ mΔ z.2.1) :=
        hmΔ_cont.comp (continuous_subtype_val.comp continuous_snd)
      have hs : Continuous (fun z : unitInterval × ColΔ ↦ (z.1 : ℝ) * mΔ z.2.1) := ht.mul hm_z
      have hnum : Continuous (fun z : unitInterval × ColΔ ↦
          z.2.1.1 w - (z.1 : ℝ) * mΔ z.2.1) :=
        ((hcoordΔ w).comp (continuous_subtype_val.comp continuous_snd)).sub hs
      have hden : Continuous (fun z : unitInterval × ColΔ ↦
          1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1)) :=
        continuous_const.sub (continuous_const.mul hs)
      exact (hnum.div hden fun z ↦ (lt_of_lt_of_le (by norm_num) (hden_ge z)).ne').congr
        fun z ↦ by simp [defRaw, hw]
    · exact (continuous_const : Continuous fun _ : unitInterval × ColΔ ↦ (0 : ℝ)).congr
        fun z ↦ by simp [defRaw, hw]
  have hdef_mΔ : ∀ z : unitInterval × ColΔ,
      mΔ (defΔ z) =
        ((1 - (z.1 : ℝ)) * mΔ z.2.1) / (1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1)) :=
    fun z ↦ by
      have hden_pos : 0 < 1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1) :=
        lt_of_lt_of_le (by norm_num) (hden_ge z)
      apply le_antisymm
      · obtain ⟨w₀, hw₀, hxw₀⟩ := hmΔ_exists z.2.1
        calc mΔ (defΔ z) ≤ (defΔ z).1 w₀ := hmΔ_le (defΔ z) w₀ hw₀
          _ = ((1 - (z.1 : ℝ)) * mΔ z.2.1) /
                (1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1)) := by
              change defRaw z w₀ = _
              simp only [defRaw, Finsupp.onFinset_apply, hw₀, ↓reduceIte, hxw₀]
              congr 1; ring
      · refine Finset.le_inf' hne _ fun w hw ↦ ?_
        change _ ≤ defRaw z w
        simp only [defRaw, Finsupp.onFinset_apply, hw, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        linarith [hmΔ_le z.2.1 w hw]
  have hdef_mem : ∀ z : unitInterval × ColΔ, mΔ (defΔ z) ≤ c₀ := fun z ↦ by
    rw [hdef_mΔ z]
    have hden_pos : 0 < 1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1) :=
      lt_of_lt_of_le (by norm_num) (hden_ge z)
    rw [div_le_iff₀ hden_pos]
    have hc0_eq : (σ.card : ℝ) * c₀ = 1 / 2 := by
      dsimp only [c₀]; field_simp [hcard_pos.ne']
    have hcalc : c₀ * (1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1)) =
        c₀ - (1 / 2) * ((z.1 : ℝ) * mΔ z.2.1) := by
      calc c₀ * (1 - (σ.card : ℝ) * ((z.1 : ℝ) * mΔ z.2.1))
          = c₀ - ((σ.card : ℝ) * c₀) * ((z.1 : ℝ) * mΔ z.2.1) := by ring
        _ = c₀ - (1 / 2) * ((z.1 : ℝ) * mΔ z.2.1) := by rw [hc0_eq]
    rw [hcalc]
    have hm_c0 : mΔ z.2.1 ≤ c₀ := z.2.2
    nlinarith [z.1.2.1, hmΔ_nonneg z.2.1]
  have hdef_zero : ∀ x : ColΔ, defΔ (0, x) = x.1 := fun x ↦ by
    apply Subtype.ext; apply Finsupp.ext; intro w
    change defRaw (0, x) w = x.1.1 w
    simp only [defRaw, Finsupp.onFinset_apply]
    split_ifs with hw
    · simp
    · exact (Finsupp.notMem_support_iff.mp fun h ↦
        hw (AbstractSimplicialComplex.StandardSimplex.support_subset _ h)).symm
  have hdef_one : ∀ x : ColΔ, mΔ (defΔ (1, x)) = 0 := fun x ↦ by
    have hm1 := hdef_mΔ (1, x)
    simpa using hm1
  have hdef_fix : ∀ (t : unitInterval) (x : ColΔ), mΔ x.1 = 0 → defΔ (t, x) = x.1 :=
    fun t x hx0 ↦ by
    apply Subtype.ext; apply Finsupp.ext; intro w
    change defRaw (t, x) w = x.1.1 w
    simp only [defRaw, Finsupp.onFinset_apply, hx0, mul_zero, sub_zero, div_one]
    split_ifs with hw
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦
        hw (AbstractSimplicialComplex.StandardSimplex.support_subset _ h)).symm
  exact
    { c₀ := c₀
      hc₀_pos := hc₀_pos
      mΔ := mΔ
      hmΔ_cont := hmΔ_cont
      hmΔ_nonneg := hmΔ_nonneg
      hmΔ_le := hmΔ_le
      hmΔ_exists := hmΔ_exists
      hmΔ_eq := fun _ ↦ rfl
      defΔ := defΔ
      hdef_cont := hdef_cont
      hdef_mem := hdef_mem
      hdef_zero := hdef_zero
      hdef_one := hdef_one
      hdef_fix := hdef_fix }

private lemma subsingleton_standardSimplex_rel_collar {ι : Type u}
    {σ : Finset ι} {j : ℕ} (hcard : σ.card = j + 2) (hne : σ.Nonempty)
    (D : StandardSimplexCollarData σ hne) {k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    let Δ := AbstractSimplicialComplex.StandardSimplex σ
    let ColΔ : Set Δ := {x : Δ | D.mΔ x ≤ D.c₀}
    Subsingleton (RelASCohomology Δ ColΔ k) := by
  classical
  intro Δ ColΔ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let bdΔ : Set Δ := {x : Δ | x.1.support ≠ σ}
  have hmΔ_eq_zero_iff : ∀ x : Δ, D.mΔ x = 0 ↔ x ∈ bdΔ := fun x ↦ by
    refine ⟨fun h0 hsupp ↦ ?_, fun hne_s ↦ ?_⟩
    · obtain ⟨w, hw, hxw⟩ := D.hmΔ_exists x
      exact (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hw)) (hxw.trans h0)
    · obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne_s⟩)
      exact le_antisymm ((D.hmΔ_le x w hwσ).trans (Finsupp.notMem_support_iff.mp hwn).le)
        (D.hmΔ_nonneg x)
  let bdColΔ : Set ColΔ := {x : ColΔ | x.1 ∈ bdΔ}
  have hColΔ_closed : IsClosed ColΔ := isClosed_le D.hmΔ_cont continuous_const
  have hColΔ_compact : IsCompact (univ : Set ColΔ) := by
    have : CompactSpace ColΔ := isCompact_iff_compactSpace.mp hColΔ_closed.isCompact
    exact isCompact_univ
  let rColΔ : C(ColΔ, bdColΔ) :=
    ⟨fun x ↦ ⟨⟨D.defΔ (1, x), D.hdef_mem (1, x)⟩, (hmΔ_eq_zero_iff _).mp (D.hdef_one x)⟩,
      ((D.hdef_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _).subtype_mk _⟩
  let ιbdColΔ : C(bdColΔ, ColΔ) := ⟨Subtype.val, continuous_subtype_val⟩
  let HColΔ : ContinuousMap.Homotopy (ContinuousMap.id ColΔ) (ιbdColΔ.comp rColΔ) :=
    { toFun := fun z ↦ ⟨D.defΔ z, D.hdef_mem z⟩
      continuous_toFun := D.hdef_cont.subtype_mk D.hdef_mem
      map_zero_left := fun x ↦ Subtype.ext (D.hdef_zero x)
      map_one_left := fun _ ↦ rfl }
  have hColΔ_vanish : ∀ r : ℕ, Subsingleton (RelASCohomology ColΔ bdColΔ r) := fun r ↦
    subsingleton_relASCohomology_of_compact_support_sdr hColΔ_compact
      (fun x hx ↦ absurd (mem_univ x) hx.2) rColΔ HColΔ
      (fun t a ↦ Subtype.ext (D.hdef_fix t a.1 ((hmΔ_eq_zero_iff a.1.1).mpr a.2))) r
  have hΔbd : Subsingleton (RelASCohomology Δ bdΔ (m + 1)) :=
    subsingleton_relASCohomology_standardSimplex_boundary_of_lt hcard hk1 hkj
  have hbdsubCol : bdΔ ⊆ ColΔ := fun x hx ↦ by
    change D.mΔ x ≤ D.c₀
    rw [(hmΔ_eq_zero_iff x).mpr hx]; exact D.hc₀_pos.le
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Δ ColΔ (m + 1)) x
  have hu_bd : u.1.1 ∈ relASCochainSubgroup Δ bdΔ (m + 1) := by
    rw [← asRestrict_eq_zero_iff_mem]
    have hfac : (⟨Subtype.val, continuous_subtype_val⟩ : C(bdΔ, Δ)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(ColΔ, Δ)).comp
          ⟨fun a : bdΔ ↦ ⟨a.1, hbdsubCol a.2⟩, continuous_subtype_val.subtype_mk _⟩ := rfl
    change asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (m + 1) u.1.1 = 0
    rw [hfac, asCochainMap_comp, AddMonoidHom.comp_apply]
    change asCochainMap _ (m + 1) (asRestrict Δ ColΔ (m + 1) u.1.1) = 0
    rw [(asRestrict_eq_zero_iff_mem ColΔ (m + 1) u.1.1).mpr u.1.2, map_zero]
  have hu_cocyc_bd : (⟨u.1.1, hu_bd⟩ : RelASCochain Δ bdΔ (m + 1)) ∈
      relASCocycleSubgroup Δ bdΔ (m + 1) :=
    mem_relASCocycleSubgroup_iff.mpr <| by
      apply Subtype.ext
      change asCoboundary Δ (m + 1) u.1.1 = 0
      exact congrArg Subtype.val u.2
  let ubd : relASCocycleSubgroup Δ bdΔ (m + 1) := ⟨⟨u.1.1, hu_bd⟩, hu_cocyc_bd⟩
  have hubd0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Δ bdΔ (m + 1)) ubd = 0 :=
    hΔbd.elim _ 0
  obtain ⟨w, hw⟩ := (mem_relASCoboundarySubgroup_succ_iff m).mp
    ((QuotientAddGroup.eq_zero_iff ubd).mp hubd0)
  have hw_eq : asCoboundary Δ m w.1 = u.1.1 := congrArg Subtype.val hw
  let ιColΔ : C(ColΔ, Δ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hwCol_rel : asRestrict Δ ColΔ m w.1 ∈ relASCochainSubgroup ColΔ bdColΔ m := by
    rw [← asRestrict_eq_zero_iff_mem]
    let ιbd_in_Col : C(bdColΔ, ColΔ) := ⟨Subtype.val, continuous_subtype_val⟩
    let ιbd_in_Δ : C(bdΔ, Δ) := ⟨Subtype.val, continuous_subtype_val⟩
    let ebdSymm : C(bdColΔ, bdΔ) :=
      ⟨fun a ↦ ⟨a.1.1, a.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hfac2 : ιbd_in_Δ.comp ebdSymm = ιColΔ.comp ιbd_in_Col := by ext1 a; rfl
    have h1 : asCochainMap ιbd_in_Δ m w.1 = 0 :=
      (asRestrict_eq_zero_iff_mem bdΔ m w.1).mpr w.2
    change asCochainMap ιbd_in_Col m (asCochainMap ιColΔ m w.1) = 0
    rw [← AddMonoidHom.comp_apply, ← asCochainMap_comp, ← hfac2, asCochainMap_comp,
      AddMonoidHom.comp_apply, h1, map_zero]
  have hwCol_cocyc : asCoboundary ColΔ m (asRestrict Δ ColΔ m w.1) = 0 := by
    change asCoboundary ColΔ m (asCochainMap ιColΔ m w.1) = 0
    rw [asCoboundary_asCochainMap, hw_eq]
    exact (asRestrict_eq_zero_iff_mem ColΔ (m + 1) u.1.1).mpr u.1.2
  let wCol : relASCocycleSubgroup ColΔ bdColΔ m :=
    ⟨⟨asRestrict Δ ColΔ m w.1, hwCol_rel⟩, Subtype.ext hwCol_cocyc⟩
  have hwCol0 : QuotientAddGroup.mk' (relASCoboundarySubgroup ColΔ bdColΔ m) wCol = 0 :=
    (hColΔ_vanish m).elim _ 0
  refine (QuotientAddGroup.eq_zero_iff u).mpr ((mem_relASCoboundarySubgroup_succ_iff m).mpr ?_)
  cases m with
  | zero =>
    have hw0 : wCol.1 = 0 := by
      have := (QuotientAddGroup.eq_zero_iff wCol).mp hwCol0
      exact congrArg Subtype.val this
    have hw_Col : w.1 ∈ relASCochainSubgroup Δ ColΔ 0 :=
      (asRestrict_eq_zero_iff_mem ColΔ 0 w.1).mp (congrArg Subtype.val hw0)
    exact ⟨⟨w.1, hw_Col⟩, Subtype.ext hw_eq⟩
  | succ p =>
    obtain ⟨vCol, hvCol⟩ := (mem_relASCoboundarySubgroup_succ_iff p).mp
      ((QuotientAddGroup.eq_zero_iff wCol).mp hwCol0)
    have hvCol_eq : asCoboundary ColΔ p vCol.1 = asRestrict Δ ColΔ (p + 1) w.1 :=
      congrArg Subtype.val hvCol
    obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup ColΔ p) vCol.1
    let zeroExt : (Fin (p + 1) → Δ) → ℤ := fun y ↦
      if hy : ∀ i, y i ∈ ColΔ then ψ (fun i ↦ ⟨y i, hy i⟩) else 0
    let vΔ : ASCochain Δ p := asCochainMk zeroExt
    have hvΔ_res : asRestrict Δ ColΔ p vΔ = vCol.1 := by
      change asRestrict Δ ColΔ p (asCochainMk zeroExt) = vCol.1
      rw [asRestrict_asCochainMk, ← hψ]
      refine congrArg asCochainMk (funext fun y ↦ ?_)
      change zeroExt (Subtype.val ∘ y) = ψ y
      dsimp only [zeroExt]
      split_ifs with h
      · exact congrArg ψ (funext fun i ↦ Subtype.ext rfl)
      · exact absurd (fun i ↦ (y i).2) h
    let w' : ASCochain Δ (p + 1) := w.1 - asCoboundary Δ p vΔ
    have hw'_Col : w' ∈ relASCochainSubgroup Δ ColΔ (p + 1) := by
      rw [← asRestrict_eq_zero_iff_mem]
      change asCochainMap ιColΔ (p + 1) (w.1 - asCoboundary Δ p vΔ) = 0
      rw [map_sub, ← asCoboundary_asCochainMap]
      change asRestrict Δ ColΔ (p + 1) w.1 - asCoboundary ColΔ p (asRestrict Δ ColΔ p vΔ) = 0
      rw [hvΔ_res, hvCol_eq, sub_self]
    refine ⟨⟨w', hw'_Col⟩, Subtype.ext ?_⟩
    change asCoboundary Δ (p + 1) (w.1 - asCoboundary Δ p vΔ) = u.1.1
    rw [map_sub, asCoboundary_asCoboundary, sub_zero]
    exact hw_eq

/-- **Simplicial cell-attachment vanishing for relative Alexander–Spanier cohomology**:
for any ambient simplicial complex `L : AbstractSimplicialComplex ι` (finite or infinite), any
sub-precomplex `P ≤ L.toPreAbstractSimplicialComplex`, and any simplex `σ ∈ L` of cardinality
`j + 2` (`dim σ = j + 1`) whose boundary `simplexBoundary σ` already lies in `P`, adjoining `σ`
to `P` (`Q = P ⊔ simplex σ`) yields trivial relative Alexander–Spanier cohomology in degrees
`1 ≤ k ≤ j`. -/
theorem subsingleton_relASCohomology_adjoin_simplex {ι : Type u}
    {L : AbstractSimplicialComplex ι} {P : PreAbstractSimplicialComplex ι}
    (hPL : P ≤ L.toPreAbstractSimplicialComplex)
    {σ : Finset ι} {j : ℕ} (hσL : σ ∈ L) (hcard : σ.card = j + 2)
    (hbdP : PreAbstractSimplicialComplex.simplexBoundary σ ≤ P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    let Q : PreAbstractSimplicialComplex ι := P ⊔ PreAbstractSimplicialComplex.simplex σ
    Subsingleton (RelASCohomology {x : L.Realization // x.1.support ∈ Q}
      {y : {x : L.Realization // x.1.support ∈ Q} | y.1.1.support ∈ P} k) := by
  classical
  intro Q
  let ZQ : Type u := {x : L.Realization // x.1.support ∈ Q}
  let AP : Set ZQ := {y : ZQ | y.1.1.support ∈ P}
  by_cases hσP : σ ∈ P
  · have hQP : Q = P := sup_eq_left.mpr fun τ hτ ↦
      P.isRelLowerSet_faces.mem_of_le hσP (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2
        (PreAbstractSimplicialComplex.mem_simplex.mp hτ).1
    have hAP_univ : {y : ZQ | y.1.1.support ∈ P} = univ :=
      eq_univ_of_forall fun y ↦ by rw [← hQP]; exact y.2
    rw [hAP_univ]
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup ZQ univ k) x
    have hu0 : u.1 = 0 := by
      apply Subtype.ext
      obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup ZQ k) u.1.1
      have hloc : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → (univ : Set ZQ) ↦
          ψ (Subtype.val ∘ y)) := mem_relASCochainSubgroup_iff.mp (hψ ▸ u.1.2)
      change u.1.1 = 0
      rw [← hψ]
      change asCochainMk ψ = 0
      rw [asCochainMk_eq_zero_iff]
      exact hloc.comp (f := ⟨fun z : ZQ ↦ ⟨z, trivial⟩, Continuous.subtype_mk continuous_id _⟩)
    exact (QuotientAddGroup.eq_zero_iff u).mpr <| by
      cases k with
      | zero => exact Subtype.ext hu0
      | succ m =>
        refine (mem_relASCoboundarySubgroup_succ_iff m).mpr ⟨0, ?_⟩
        rw [map_zero]; exact hu0.symm
  · have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
    let D := mkStandardSimplexCollarData σ hne
    have hsupp_dichotomy : ∀ y : ZQ, y.1.1.support ∈ P ∨ y.1.1.support = σ := fun y ↦ by
      rcases y.2 with hyP | hyσ
      · exact Or.inl hyP
      · obtain ⟨hne_y, hsub_y⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hyσ
        rcases eq_or_ne y.1.1.support σ with heq_s | hne_s
        · exact Or.inr heq_s
        · exact Or.inl (hbdP (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
            ⟨hne_y, Finset.ssubset_iff_subset_ne.mpr ⟨hsub_y, hne_s⟩⟩))
    have hAP_closed : IsClosed AP :=
      (AbstractSimplicialComplex.isClosed_setOf_support_mem hPL).preimage continuous_subtype_val
    let mQ : ZQ → ℝ := fun y ↦ σ.inf' hne (fun w ↦ y.1.1 w)
    have hcoordQ : ∀ w : ι, Continuous (fun y : ZQ ↦ y.1.1 w) := fun w ↦
      ((continuous_apply w).comp (AbstractSimplicialComplex.continuous_realization_coe L)).comp
        continuous_subtype_val
    have hmQ_cont : Continuous mQ := by
      suffices h : ∀ (s : Finset ι) (hs : s.Nonempty),
          Continuous (fun y : ZQ ↦ s.inf' hs (fun w ↦ y.1.1 w)) from h σ hne
      intro s; induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s _ ih =>
        intro hs
        rcases s.eq_empty_or_nonempty with rfl | hne_s
        · simpa using hcoordQ a
        · have heq : (fun y : ZQ ↦ (insert a s).inf' hs (fun w ↦ y.1.1 w)) =
              fun y ↦ min (y.1.1 a) (s.inf' hne_s (fun w ↦ y.1.1 w)) :=
            funext fun y ↦ Finset.inf'_insert hne_s _
          rw [heq]; exact (hcoordQ a).min (ih hne_s)
    have hmQ_nonneg : ∀ y : ZQ, 0 ≤ mQ y := fun y ↦
      Finset.le_inf' hne _ fun w _ ↦ AbstractSimplicialComplex.Realization.nonneg L y.1 w
    have hmQ_eq_zero_iff : ∀ y : ZQ, mQ y = 0 ↔ y ∈ AP := fun y ↦ by
      refine ⟨fun h0 ↦ ?_, fun hyP ↦ ?_⟩
      · obtain ⟨w, hwσ, heq⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ y.1.1 w)
        have hyw0 : y.1.1 w = 0 := heq.symm.trans h0
        rcases hsupp_dichotomy y with hyP | hsupp_eq
        · exact hyP
        · exfalso
          exact (Finsupp.mem_support_iff.mp (hsupp_eq.symm ▸ hwσ)) hyw0
      · by_contra hne0
        have hpos : 0 < mQ y := lt_of_le_of_ne (hmQ_nonneg y) (Ne.symm hne0)
        have hsub : σ ⊆ y.1.1.support := fun w hwσ ↦
          Finsupp.mem_support_iff.mpr (lt_of_lt_of_le hpos (Finset.inf'_le _ hwσ)).ne'
        exact hσP (P.isRelLowerSet_faces.mem_of_le hyP hsub hne)
    let B : Set ZQ := {y : ZQ | mQ y ≤ D.c₀}
    let AB : Set B := {y : B | y.1 ∈ AP}
    have hAB_sub : AP ⊆ B := fun y hy ↦ by
      change mQ y ≤ D.c₀
      rw [(hmQ_eq_zero_iff y).mpr hy]
      exact D.hc₀_pos.le
    have hAB_closed : IsClosed AB := hAP_closed.preimage continuous_subtype_val
    let Δ := AbstractSimplicialComplex.StandardSimplex σ
    let eΔ : Δ ≃ₜ {x : L.Realization // x.1.support ∈ PreAbstractSimplicialComplex.simplex σ} :=
      AbstractSimplicialComplex.simplexRealizationHomeomorph L σ hσL
    have hσL_pre : PreAbstractSimplicialComplex.simplex σ ≤ L.toPreAbstractSimplicialComplex :=
      fun τ hτ ↦ L.isRelLowerSet_faces.mem_of_le hσL
        (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2
        (PreAbstractSimplicialComplex.mem_simplex.mp hτ).1
    have hσQ : PreAbstractSimplicialComplex.simplex σ ≤ Q := le_sup_right
    let simpZQ : Set ZQ := {y : ZQ | y.1.1.support ∈ PreAbstractSimplicialComplex.simplex σ}
    have hsimpZQ_closed : IsClosed simpZQ :=
      (AbstractSimplicialComplex.isClosed_setOf_support_mem hσL_pre).preimage
        continuous_subtype_val
    let eΔZQ : Δ ≃ₜ simpZQ :=
      { toFun := fun x ↦ ⟨⟨(eΔ x).1, hσQ (eΔ x).2⟩, (eΔ x).2⟩
        invFun := fun y ↦ eΔ.symm ⟨y.1.1, y.2⟩
        left_inv := fun x ↦ eΔ.symm_apply_apply x
        right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          dsimp only
          exact congrArg Subtype.val (eΔ.apply_symm_apply ⟨y.1.1, y.2⟩)
        continuous_toFun := ((continuous_subtype_val.comp eΔ.continuous).subtype_mk _).subtype_mk _
        continuous_invFun := eΔ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
    have heΔZQ_val : ∀ x : Δ, (eΔZQ x).1.1.1 = x.1 := fun x ↦
      AbstractSimplicialComplex.simplexRealizationHomeomorph_val L σ hσL x
    have hm_rel : ∀ x : Δ, mQ (eΔZQ x).1 = D.mΔ x := fun x ↦ by
      rw [D.hmΔ_eq x]
      simp only [mQ, heΔZQ_val]
    let ColΔ : Set Δ := {x : Δ | D.mΔ x ≤ D.c₀}
    have hColΔ_closed : IsClosed ColΔ := isClosed_le D.hmΔ_cont continuous_const
    have hColΔ_compact : IsCompact ColΔ := hColΔ_closed.isCompact
    let K_B : Set B := {y : B | y.1 ∈ simpZQ}
    have hK_B_closed : IsClosed K_B := hsimpZQ_closed.preimage continuous_subtype_val
    have heΔ_mem_B : ∀ x : ColΔ, (eΔZQ x.1).1 ∈ B := fun x ↦ by
      have hx : D.mΔ x.1 ≤ D.c₀ := x.2
      change mQ (eΔZQ x.1).1 ≤ D.c₀
      rwa [hm_rel x.1]
    have heΔ_inv_Col : ∀ y : K_B, eΔZQ.symm ⟨y.1.1, y.2⟩ ∈ ColΔ := fun y ↦ by
      change D.mΔ (eΔZQ.symm ⟨y.1.1, y.2⟩) ≤ D.c₀
      rw [← hm_rel]
      have heq := congrArg (fun z : ZQ ↦ mQ z)
        (congrArg Subtype.val (eΔZQ.apply_symm_apply ⟨y.1.1, y.2⟩))
      change mQ (eΔZQ (eΔZQ.symm ⟨y.1.1, y.2⟩)).1 = mQ y.1.1 at heq
      rw [heq]
      exact y.1.2
    let eColB : ColΔ ≃ₜ K_B :=
      { toFun := fun x ↦ ⟨⟨(eΔZQ x.1).1, heΔ_mem_B x⟩, (eΔZQ x.1).2⟩
        invFun := fun y ↦ ⟨eΔZQ.symm ⟨y.1.1, y.2⟩, heΔ_inv_Col y⟩
        left_inv := fun x ↦ Subtype.ext (eΔZQ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          dsimp only
          exact congrArg Subtype.val (eΔZQ.apply_symm_apply ⟨y.1.1, y.2⟩)
        continuous_toFun :=
          (((continuous_subtype_val.comp eΔZQ.continuous).comp continuous_subtype_val).subtype_mk
            heΔ_mem_B).subtype_mk (fun x ↦ (eΔZQ x.1).2)
        continuous_invFun := (eΔZQ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y ↦ y.2)).subtype_mk
            heΔ_inv_Col }
    have hK_B_compact : IsCompact K_B := by
      have : CompactSpace ColΔ := isCompact_iff_compactSpace.mp hColΔ_compact
      have himg : (Subtype.val ∘ eColB) '' (univ : Set ColΔ) = K_B := by
        ext y; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eColB x).2,
          fun hy ↦ ⟨eColB.symm ⟨y, hy⟩, congrArg Subtype.val (eColB.apply_symm_apply ⟨y, hy⟩)⟩⟩
      rw [← himg]
      exact isCompact_univ.image (continuous_subtype_val.comp eColB.continuous)
    have hAB_K_cov : (univ : Set unitInterval) ×ˢ (AB ∪ K_B) = univ := by
      ext ⟨t, y⟩; simp only [mem_prod, mem_univ, mem_union, true_and, iff_true]
      by_cases hy : y.1 ∈ AP
      · exact Or.inl hy
      · right
        change y.1.1.1.support ∈ PreAbstractSimplicialComplex.simplex σ
        rw [(hsupp_dichotomy y.1).resolve_left hy]
        exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, Finset.Subset.rfl⟩
    let mapCol : unitInterval × K_B → unitInterval × ColΔ :=
      fun z ↦ (z.1, eColB.symm z.2)
    have hmapCol_cont : Continuous mapCol :=
      continuous_fst.prodMk (eColB.symm.continuous.comp continuous_snd)
    let HColB : C(unitInterval × K_B, B) :=
      { toFun := fun z ↦ (eColB ⟨D.defΔ (mapCol z), D.hdef_mem (mapCol z)⟩).1
        continuous_toFun := continuous_subtype_val.comp
          (eColB.continuous.comp ((D.hdef_cont.comp hmapCol_cont).subtype_mk _)) }
    have hHColB_zero : ∀ y : K_B, HColB (0, y) = y.1 := fun y ↦ by
      have hsub : (⟨D.defΔ (mapCol (0, y)), D.hdef_mem (mapCol (0, y))⟩ : ColΔ) =
          eColB.symm y := Subtype.ext (D.hdef_zero (eColB.symm y))
      change (eColB ⟨D.defΔ (mapCol (0, y)), D.hdef_mem (mapCol (0, y))⟩).1 = y.1
      rw [hsub, eColB.apply_symm_apply]
    have hHColB_fix : ∀ (t : unitInterval) (y : K_B), y.1 ∈ AB → HColB (t, y) = y.1 :=
      fun t y hyAB ↦ by
        have hm0_Q : mQ y.1.1 = 0 := (hmQ_eq_zero_iff y.1.1).mpr hyAB
        have hm0_Δ : D.mΔ (eColB.symm y).1 = 0 := by
          rw [← hm_rel]
          have heq := congrArg (fun z : ZQ ↦ mQ z)
            (congrArg Subtype.val (eΔZQ.apply_symm_apply ⟨y.1.1, y.2⟩))
          change mQ (eΔZQ (eΔZQ.symm ⟨y.1.1, y.2⟩)).1 = mQ y.1.1 at heq
          exact heq.trans hm0_Q
        have hsub : (⟨D.defΔ (mapCol (t, y)), D.hdef_mem (mapCol (t, y))⟩ : ColΔ) =
            eColB.symm y := Subtype.ext (D.hdef_fix t (eColB.symm y) hm0_Δ)
        change (eColB ⟨D.defΔ (mapCol (t, y)), D.hdef_mem (mapCol (t, y))⟩).1 = y.1
        rw [hsub, eColB.apply_symm_apply]
    have hHColB_one : ∀ y : K_B, HColB (1, y) ∈ AB := fun y ↦ by
      change (HColB (1, y)).1 ∈ AP
      rw [← hmQ_eq_zero_iff]
      change mQ (eΔZQ (D.defΔ (1, eColB.symm y))).1 = 0
      rw [hm_rel]
      exact D.hdef_one (eColB.symm y)
    let HBfun : unitInterval × B → B := fun z ↦
      if hz : z.2 ∈ K_B then HColB (z.1, ⟨z.2, hz⟩) else z.2
    have hHB_eq_K : ∀ (t : unitInterval) (y : B) (hy : y ∈ K_B),
        HBfun (t, y) = HColB (t, ⟨y, hy⟩) := fun t y hy ↦ by
      dsimp only [HBfun]
      split_ifs; rfl
    have hHB_eq_AB : ∀ (t : unitInterval) (y : B), y ∈ AB → HBfun (t, y) = y := fun t y hy ↦ by
      dsimp only [HBfun]
      split_ifs with hyK
      · exact hHColB_fix t ⟨y, hyK⟩ hy
      · rfl
    have hHB_cont : Continuous HBfun := by
      have hU1 : IsClosed (univ ×ˢ AB : Set (unitInterval × B)) := isClosed_univ.prod hAB_closed
      have hU2 : IsClosed (univ ×ˢ K_B : Set (unitInterval × B)) := isClosed_univ.prod hK_B_closed
      have hcont1 : ContinuousOn HBfun (univ ×ˢ AB) :=
        continuous_snd.continuousOn.congr fun z hz ↦ hHB_eq_AB z.1 z.2 hz.2
      have hcont2 : ContinuousOn HBfun (univ ×ˢ K_B) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let mapK : (univ ×ˢ K_B : Set (unitInterval × B)) → unitInterval × K_B :=
          fun z ↦ (z.1.1, ⟨z.1.2, z.2.2⟩)
        have hmapK_cont : Continuous mapK :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        exact (HColB.continuous.comp hmapK_cont).congr fun z ↦
          (hHB_eq_K z.1.1 z.1.2 z.2.2).symm
      rw [← continuousOn_univ, ← show (univ ×ˢ AB) ∪ (univ ×ˢ K_B) =
        (univ : Set (unitInterval × B)) by rw [← Set.prod_union]; exact hAB_K_cov]
      exact hcont1.union_of_isClosed hcont2 hU1 hU2
    have hHB_one : ∀ y : B, HBfun (1, y) ∈ AB := fun y ↦ by
      dsimp only [HBfun]
      split_ifs with hyK
      · exact hHColB_one ⟨y, hyK⟩
      · by_contra hyAB
        apply hyK
        change y.1.1.1.support ∈ PreAbstractSimplicialComplex.simplex σ
        rw [(hsupp_dichotomy y.1).resolve_left hyAB]
        exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, Finset.Subset.rfl⟩
    let rB : C(B, AB) :=
      ⟨fun y ↦ ⟨HBfun (1, y), hHB_one y⟩,
        (hHB_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk hHB_one⟩
    let ιAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
    let HB : ContinuousMap.Homotopy (ContinuousMap.id B) (ιAB.comp rB) :=
      { toFun := HBfun
        continuous_toFun := hHB_cont
        map_zero_left := fun y ↦ by
          dsimp only [HBfun, ContinuousMap.id_apply]
          split_ifs with hyK
          · exact hHColB_zero ⟨y, hyK⟩
          · rfl
        map_one_left := fun _ ↦ rfl }
    have hB_vanish : Subsingleton (RelASCohomology B AB k) :=
      subsingleton_relASCohomology_of_compact_support_sdr hK_B_compact
        (fun y hy ↦ by
          by_contra hyAB
          apply hy.2
          change y.1.1.1.support ∈ PreAbstractSimplicialComplex.simplex σ
          rw [(hsupp_dichotomy y.1).resolve_left hyAB]
          exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, Finset.Subset.rfl⟩)
        rB HB (fun t a ↦ by
          change (HBfun (t, a.1) : B) = a.1
          exact hHB_eq_AB t a.1 a.2) k
    have hB_closed : IsClosed B := isClosed_le hmQ_cont continuous_const
    have hAP_in_intB : closure AP ⊆ interior B := by
      rw [hAP_closed.closure_eq]
      let UopenB : Set ZQ := {y : ZQ | mQ y < D.c₀}
      have hUopenB_sub : UopenB ⊆ B := fun y (hy : mQ y < D.c₀) ↦ le_of_lt hy
      refine subset_trans (fun y hy ↦ ?_)
        (interior_maximal hUopenB_sub (isOpen_lt hmQ_cont continuous_const))
      change mQ y < D.c₀
      rw [(hmQ_eq_zero_iff y).mpr hy]
      exact D.hc₀_pos
    have hExc1 := relASCohomology_excision_bijective hB_closed hAP_in_intB k
    let bdΔ : Set Δ := {x : Δ | x.1.support ≠ σ}
    have hbdΔ_closed : IsClosed bdΔ := by
      have heq : bdΔ = D.mΔ ⁻¹' {0} := by
        ext x
        simp only [bdΔ, Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        refine ⟨fun hne_s ↦ ?_, fun h0 hsupp ↦ ?_⟩
        · obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
            ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne_s⟩)
          exact le_antisymm ((D.hmΔ_le x w hwσ).trans (Finsupp.notMem_support_iff.mp hwn).le)
            (D.hmΔ_nonneg x)
        · obtain ⟨w, hw, hxw⟩ := D.hmΔ_exists x
          exact (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hw)) (hxw.trans h0)
      rw [heq]; exact isClosed_singleton.preimage D.hmΔ_cont
    have hbdΔ_in_intCol : closure bdΔ ⊆ interior ColΔ := by
      rw [hbdΔ_closed.closure_eq]
      let UopenCol : Set Δ := {x : Δ | D.mΔ x < D.c₀}
      have hUopenCol_sub : UopenCol ⊆ ColΔ := fun x (hx : D.mΔ x < D.c₀) ↦ le_of_lt hx
      refine subset_trans (fun x hx ↦ ?_)
        (interior_maximal hUopenCol_sub (isOpen_lt D.hmΔ_cont continuous_const))
      change D.mΔ x < D.c₀
      obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hx⟩)
      have hm0 : D.mΔ x = 0 := le_antisymm
        ((D.hmΔ_le x w hwσ).trans (Finsupp.notMem_support_iff.mp hwn).le) (D.hmΔ_nonneg x)
      rw [hm0]; exact D.hc₀_pos
    have hExc2 := relASCohomology_excision_bijective hColΔ_closed hbdΔ_in_intCol k
    have heΔ_open_mem : ∀ x : (bdΔᶜ : Set Δ), (eΔZQ x.1).1 ∈ (APᶜ : Set ZQ) := fun x hAP ↦ by
      have h0 : mQ (eΔZQ x.1).1 = 0 := (hmQ_eq_zero_iff _).mpr hAP
      have h0' : D.mΔ x.1 = 0 := (hm_rel x.1).symm.trans h0
      obtain ⟨w, hw, hxw⟩ := D.hmΔ_exists x.1
      have hw_supp : w ∈ x.1.1.support := by
        have hnot : ¬ x.1.1.support ≠ σ := x.2
        rw [not_not.mp hnot]
        exact hw
      exact (Finsupp.mem_support_iff.mp hw_supp) (hxw.trans h0')
    have hsupp_of_notAP : ∀ y : (APᶜ : Set ZQ), y.1 ∈ simpZQ := fun y ↦ by
      change y.1.1.1.support ∈ PreAbstractSimplicialComplex.simplex σ
      rw [(hsupp_dichotomy y.1).resolve_left y.2]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, Finset.Subset.rfl⟩
    have heΔ_inv_open : ∀ y : (APᶜ : Set ZQ), eΔZQ.symm ⟨y.1, hsupp_of_notAP y⟩ ∈ (bdΔᶜ : Set Δ) :=
      fun y hbd ↦ by
        have heq_supp : (eΔZQ.symm ⟨y.1, hsupp_of_notAP y⟩).1.support = y.1.1.1.support := by
          have := congrArg (fun z : ZQ ↦ z.1.1.support)
            (congrArg Subtype.val (eΔZQ.apply_symm_apply ⟨y.1, hsupp_of_notAP y⟩))
          simpa only [heΔZQ_val] using this
        have hyσ : y.1.1.1.support = σ := (hsupp_dichotomy y.1).resolve_left y.2
        have hbd' : (eΔZQ.symm ⟨y.1, hsupp_of_notAP y⟩).1.support ≠ σ := hbd
        exact hbd' (heq_supp.trans hyσ)
    let eOpen : (bdΔᶜ : Set Δ) ≃ₜ (APᶜ : Set ZQ) :=
      { toFun := fun x ↦ ⟨(eΔZQ x.1).1, heΔ_open_mem x⟩
        invFun := fun y ↦ ⟨eΔZQ.symm ⟨y.1, hsupp_of_notAP y⟩, heΔ_inv_open y⟩
        left_inv := fun x ↦ Subtype.ext (eΔZQ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext <| by
          dsimp only
          exact congrArg Subtype.val (eΔZQ.apply_symm_apply ⟨y.1, hsupp_of_notAP y⟩)
        continuous_toFun :=
          ((continuous_subtype_val.comp eΔZQ.continuous).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (eΔZQ.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
    have heOpen_img : eOpen '' {x : (bdΔᶜ : Set Δ) | x.1 ∈ ColΔ} =
        {y : (APᶜ : Set ZQ) | y.1 ∈ B} := by
      ext y
      simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨x, hxbd, hxCol, rfl⟩
        change mQ (eΔZQ x).1 ≤ D.c₀
        rwa [hm_rel x]
      · intro hyB
        obtain ⟨x, rfl⟩ := eOpen.surjective y
        refine ⟨x.1, x.2, ?_, rfl⟩
        change D.mΔ x.1 ≤ D.c₀
        rw [← hm_rel x.1]
        exact hyB
    have hPairOpen := relASCohomology_bijective_of_homeomorph eOpen heOpen_img k
    have hΔCol_sub : Subsingleton (RelASCohomology Δ ColΔ k) :=
      subsingleton_standardSimplex_rel_collar hcard hne D hk1 hkj
    have hOpenΔ_sub :
        Subsingleton (RelASCohomology (bdΔᶜ : Set Δ) {x : (bdΔᶜ : Set Δ) | x.1 ∈ ColΔ} k) :=
      ⟨fun a b ↦ by
        obtain ⟨a', rfl⟩ := hExc2.2 a
        obtain ⟨b', rfl⟩ := hExc2.2 b
        rw [hΔCol_sub.elim a' b']⟩
    have hOpenZQ_sub :
        Subsingleton (RelASCohomology (APᶜ : Set ZQ) {y : (APᶜ : Set ZQ) | y.1 ∈ B} k) :=
      ⟨fun a b ↦ hPairOpen.1 (hOpenΔ_sub.elim _ _)⟩
    have hZQB_sub : Subsingleton (RelASCohomology ZQ B k) :=
      ⟨fun a b ↦ hExc1.1 (hOpenZQ_sub.elim _ _)⟩
    exact subsingleton_relASCohomology_of_triple hAB_sub k hZQB_sub hB_vanish

end SimplicialCellAttachment

end AlgebraicTopology

