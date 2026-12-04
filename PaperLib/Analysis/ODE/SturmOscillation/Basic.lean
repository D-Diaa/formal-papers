module

public import PaperLib.Analysis.ODE.Sturm

/-!
# Oscillatory Sturm–Liouville Solutions and Ascending Zero Enumeration

Foundational definitions and discreteness/enumeration theory for oscillatory functions and
second-order Sturm–Liouville equations `u' = u₁`, `u₁' = -q * u` (`p ≡ 1`) on
`PaperLib.Analysis.ODE.Sturm`:

1. **Oscillatory functions**: `ODE.IsOscillatoryOn`, unfolding lemmas, domain monotonicity,
   negation and scalar invariance, `ODE.IsOscillatoryOn.infinite_zeros`, and
   `ODE.not_isOscillatoryOn_of_finite_zeros`.
2. **Discreteness and sign-change equivalence**: `ODE.eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin`,
   `ODE.finite_zeros_on_Icc_of_isSturmLiouvilleSolOn`, `ODE.exists_ne_zero_on_Icc_of_Ioc`,
   `ODE.finite_zeros_on_Ioc_of_pair_contr`, `ODE.exists_ne_zero_on_Ioc_of_Ioi`, and
   `ODE.isOscillatoryOn_iff_forall_exists_zero`.
3. **Ascending zero enumerations**: `ODE.existsUnique_strictMono_enumeration`,
   `ODE.exists_strictMono_zeros_of_isOscillatoryOn`,
   `ODE.exists_strictMono_zeros_gt_of_isOscillatoryOn`, and
   `ODE.existsUnique_zero_seq_of_isOscillatoryOn`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace ODE

/-! ### Oscillatory Functions and Zero Sets -/

section OscillatoryDefs

/-- A function `u : ℝ → ℝ` is **oscillatory** on `S : Set ℝ` if for every `n : ℕ` there exists a
strictly increasing chain `t₀ < t₁ < ... < tₙ` in `S` along which `u` alternates sign strictly. -/
def IsOscillatoryOn (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ n : ℕ, ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ i, t i ∈ S) ∧
    ∀ i : Fin n, u (t i.castSucc) * u (t i.succ) < 0

/-- Definitional unfolding of `ODE.IsOscillatoryOn`. -/
theorem isOscillatoryOn_def (u : ℝ → ℝ) (S : Set ℝ) :
    IsOscillatoryOn u S =
      (∀ n : ℕ, ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ i, t i ∈ S) ∧
        ∀ i : Fin n, u (t i.castSucc) * u (t i.succ) < 0) := by rfl

/-- Characterization of `ODE.IsOscillatoryOn` via strictly increasing sign-alternating chains. -/
@[grind =]
theorem isOscillatoryOn_iff {u : ℝ → ℝ} {S : Set ℝ} :
    IsOscillatoryOn u S ↔
      ∀ n : ℕ, ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ (∀ i, t i ∈ S) ∧
        ∀ i : Fin n, u (t i.castSucc) * u (t i.succ) < 0 := by rfl

/-- Monotonicity of `ODE.IsOscillatoryOn` under domain inclusion `S ⊆ T`. -/
theorem IsOscillatoryOn.mono {u : ℝ → ℝ} {S T : Set ℝ} (h : IsOscillatoryOn u S)
    (hST : S ⊆ T) : IsOscillatoryOn u T := fun n ↦
  let ⟨t, ht, hmem, hsign⟩ := h n; ⟨t, ht, fun i ↦ hST (hmem i), hsign⟩

/-- Negation invariance of `ODE.IsOscillatoryOn`. -/
theorem IsOscillatoryOn.neg {u : ℝ → ℝ} {S : Set ℝ} (h : IsOscillatoryOn u S) :
    IsOscillatoryOn (-u) S := fun n ↦ by
  obtain ⟨t, ht, hmem, hsign⟩ := h n
  exact ⟨t, ht, hmem, fun i ↦ by simpa only [Pi.neg_apply, neg_mul_neg] using hsign i⟩

/-- Nonzero scalar multiplication invariance of `ODE.IsOscillatoryOn`. -/
theorem IsOscillatoryOn.const_mul {u : ℝ → ℝ} {S : Set ℝ} (h : IsOscillatoryOn u S)
    {c : ℝ} (hc : c ≠ 0) : IsOscillatoryOn (fun t ↦ c * u t) S := fun n ↦ by
  obtain ⟨t, ht, hmem, hsign⟩ := h n
  exact ⟨t, ht, hmem, fun i ↦ by nlinarith [sq_pos_of_ne_zero hc, hsign i]⟩

private theorem exists_mem_Ioo_eq_zero_of_mul_neg {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn u (Icc a b)) (hneg : u a * u b < 0) :
    ∃ z ∈ Ioo a b, u z = 0 := by
  have h0 : (0 : ℝ) ∈ u '' Icc a b := by
    rcases lt_trichotomy (u a) 0 with h1 | h1 | h1
    · exact intermediate_value_Icc hab.le hcont ⟨h1.le, (pos_of_mul_neg_right hneg h1.le).le⟩
    · simp [h1] at hneg
    · exact intermediate_value_Icc' hab.le hcont ⟨(neg_of_mul_neg_right hneg h1.le).le, h1.le⟩
  obtain ⟨z, hz_icc, hzu⟩ := h0
  refine ⟨z, ⟨lt_of_le_of_ne hz_icc.1 ?_, lt_of_le_of_ne hz_icc.2 ?_⟩, hzu⟩
  · rintro rfl; rw [hzu, zero_mul] at hneg; exact lt_irrefl 0 hneg
  · rintro rfl; rw [hzu, mul_zero] at hneg; exact lt_irrefl 0 hneg

/-- Every continuous function oscillatory on an order-connected set `S` has infinitely many zeros
in `S`. -/
theorem IsOscillatoryOn.infinite_zeros {u : ℝ → ℝ} {S : Set ℝ}
    (h : IsOscillatoryOn u S) (hcont : ContinuousOn u S) (hS : S.OrdConnected) :
    {t ∈ S | u t = 0}.Infinite := by
  intro hfin
  obtain ⟨t, ht_mono, ht_mem, ht_sign⟩ := h (hfin.toFinset.card + 1)
  have hz : ∀ i : Fin (hfin.toFinset.card + 1),
      ∃ z ∈ Ioo (t i.castSucc) (t i.succ), u z = 0 := fun i ↦
    exists_mem_Ioo_eq_zero_of_mul_neg (ht_mono (Fin.castSucc_lt_succ (i := i)))
      (hcont.mono (hS.out (ht_mem _) (ht_mem _))) (ht_sign i)
  choose z hz_ioo hz_zero using hz
  have hz_mono : StrictMono z := fun i j hij ↦
    (hz_ioo i).2.trans_le ((ht_mono.monotone (Nat.succ_le_of_lt hij)).trans_lt (hz_ioo j).1).le
  let f : Fin (hfin.toFinset.card + 1) → hfin.toFinset := fun i ↦
    ⟨z i, hfin.mem_toFinset.2 ⟨hS.out (ht_mem _) (ht_mem _) (Ioo_subset_Icc_self (hz_ioo i)),
      hz_zero i⟩⟩
  have hcard := Fintype.card_le_of_injective f fun _ _ hEq ↦
    hz_mono.injective (congrArg Subtype.val hEq)
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

/-- A continuous function with finitely many zeros on an order-connected set is not oscillatory. -/
theorem not_isOscillatoryOn_of_finite_zeros {u : ℝ → ℝ} {S : Set ℝ}
    (hcont : ContinuousOn u S) (hS : S.OrdConnected) (hfin : {t ∈ S | u t = 0}.Finite) :
    ¬ IsOscillatoryOn u S := fun hosc ↦ (hosc.infinite_zeros hcont hS) hfin

end OscillatoryDefs

/-! ### Discreteness, Cauchy Non-Accumulation, and Sign-Change Equivalence -/

section Discreteness

/-- If a Sturm–Liouville solution `(u, u₁)` for `p ≡ 1` vanishes on a set `T ⊆ S` accumulating
at `t₀ ∈ S`, then both `u t₀ = 0` and `u₁ t₀ = 0`. -/
theorem eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin {q u u₁ : ℝ → ℝ} {S T : Set ℝ} {t₀ : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ S) (ht₀ : t₀ ∈ S)
    (hTS : T ⊆ S) (hneBot : (𝓝[T \ {t₀}] t₀).NeBot)
    (hzero : ∀ t ∈ T, u t = 0) :
    u t₀ = 0 ∧ u₁ t₀ = 0 := by
  have hut₀ : u t₀ = 0 := tendsto_nhds_unique
    ((hu.continuousOn_left t₀ ht₀).mono_left (nhdsWithin_mono t₀ (sdiff_subset.trans hTS)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hs : _ ∈ T \ {t₀}) ↦
      (hzero _ hs.1).symm))
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hu.hasDerivWithinAt_left ht₀)
  rw [div_one] at hslope
  refine ⟨hut₀, tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono t₀ (sdiff_subset_sdiff_left hTS)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hs : _ ∈ T \ {t₀}) ↦ by
      simp [slope_def_field, hut₀, hzero _ hs.1]))⟩

/-- **Finiteness of zeros on compact intervals.** Any nontrivial Sturm–Liouville solution `(u, u₁)`
for `p ≡ 1` and continuous `q` on `Icc a b` has only finitely many zeros in `Icc a b`. -/
theorem finite_zeros_on_Icc_of_isSturmLiouvilleSolOn {q u u₁ : ℝ → ℝ} {a b : ℝ}
    (hq : ContinuousOn q (Icc a b))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc a b))
    (hne : ∃ t ∈ Icc a b, u t ≠ 0) :
    {t ∈ Icc a b | u t = 0}.Finite := by
  by_contra hinf
  obtain ⟨t₀, ht₀_icc, ht₀_acc⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    isCompact_Icc (sep_subset _ _)
  have ⟨hut₀, hu₁t₀⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin hu ht₀_icc (sep_subset _ _)
    (accPt_principal_iff_nhdsWithin.1 ht₀_acc) fun _ hs ↦ hs.2
  obtain ⟨t, ht, hut⟩ := hne
  exact hut (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hq hu ht₀_icc hut₀ hu₁t₀
    t ht).1

/-- A nontrivial Sturm–Liouville solution on `(0, b]` cannot vanish identically on `[z₁, z₂]`
for `0 < z₁ < z₂ ≤ b`. -/
theorem exists_ne_zero_on_Icc_of_Ioc {q u u₁ : ℝ → ℝ} {b z₁ z₂ : ℝ}
    (hq_cont : ContinuousOn q (Ioc 0 b))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0) (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) (hz₂ : z₂ ≤ b) :
    ∃ t ∈ Icc z₁ z₂, u t ≠ 0 := by
  by_contra hzero_all; push Not at hzero_all
  have hsub_icc : Icc z₁ z₂ ⊆ Ioc 0 b := fun _ hs ↦ ⟨hz₁.trans_le hs.1, hs.2.trans hz₂⟩
  have ⟨huz₁, hu₁z₁⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hu.mono hsub_icc)
    (left_mem_Icc.2 hz₁₂.le) Subset.rfl ((mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hz₁₂.ne]; exact left_mem_Icc.2 hz₁₂.le)).mono
        (nhdsWithin_mono z₁ fun _ ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)) hzero_all
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  have hsub2 : Icc (min z₁ t₀) (max z₂ t₀) ⊆ Ioc 0 b := fun _ hs ↦
    ⟨(lt_min hz₁ ht₀.1).trans_le hs.1, hs.2.trans (max_le hz₂ ht₀.2)⟩
  exact hut₀ (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq_cont.mono hsub2)
    (hu.mono hsub2) ⟨min_le_left _ _, hz₁₂.le.trans (le_max_left _ _)⟩ huz₁ hu₁z₁ t₀
    ⟨min_le_right _ _, le_max_right _ _⟩).1

/-- A nontrivial Sturm–Liouville solution on `(0, ∞)` cannot vanish identically on `(0, b]`. -/
theorem exists_ne_zero_on_Ioc_of_Ioi {q u u₁ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : ContinuousOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) :
    ∃ t ∈ Ioc 0 b, u t ≠ 0 := by
  by_contra hzero_b; push Not at hzero_b
  have hneBot : (𝓝[Ioo 0 b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo hb.ne]; exact right_mem_Icc.2 hb.le)
  have ⟨hu_b, hu₁_b⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hu.mono Ioc_subset_Ioi_self)
    ⟨hb, le_rfl⟩ Subset.rfl
    (hneBot.mono (nhdsWithin_mono b fun _ ht ↦ ⟨Ioo_subset_Ioc_self ht, ht.2.ne⟩)) hzero_b
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  have hsub : Icc (min b t₀) (max b t₀) ⊆ Ioi 0 := fun _ hs ↦
    (lt_min hb (ha.trans_le ht₀)).trans_le hs.1
  exact hut₀ (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq.mono hsub)
    (hu.mono hsub) ⟨min_le_left _ _, le_max_left _ _⟩ hu_b hu₁_b t₀
    ⟨min_le_right _ _, le_max_right _ _⟩).1

/-- If a nontrivial Sturm–Liouville solution on `(0, b]` has at most one zero in `(0, δ]` for some
`0 < δ ≤ b`, then it has only finitely many zeros in `(0, b]`. -/
theorem finite_zeros_on_Ioc_of_pair_contr {q u u₁ : ℝ → ℝ} {b δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0)
    (h_no_pair : ∀ z₁ ∈ Ioc 0 δ, ∀ z₂ ∈ Ioc 0 δ, z₁ < z₂ → u z₁ = 0 → u z₂ = 0 → False) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  have hfin_left : {t ∈ Ioc 0 δ | u t = 0}.Finite :=
    Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ by
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · exact (h_no_pair z₁ hz₁.1 z₂ hz₂.1 hlt hz₁.2 hz₂.2).elim
      · rfl
      · exact (h_no_pair z₂ hz₂.1 z₁ hz₁.1 hgt hz₂.2 hz₁.2).elim
  have hfin_right : {t ∈ Icc δ b | u t = 0}.Finite := by
    rcases eq_or_lt_of_le hδ_le with rfl | hlt
    · exact (Set.finite_singleton δ).subset fun t ht ↦ by
        simp only [mem_ofPred_eq, mem_Icc] at ht; exact le_antisymm ht.1.2 ht.1.1
    · have hsub : Icc δ b ⊆ Ioc 0 b := fun _ hs ↦ ⟨hδ_pos.trans_le hs.1, hs.2⟩
      exact finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (hq_cont.mono hsub) (hu.mono hsub)
        (exists_ne_zero_on_Icc_of_Ioc hq_cont hu hne hδ_pos hlt le_rfl)
  exact (hfin_left.union hfin_right).subset fun t ht ↦
    (le_or_gt t δ).imp (fun hle ↦ ⟨⟨ht.1.1, hle⟩, ht.2⟩) (fun hgt ↦ ⟨⟨hgt.le, ht.1.2⟩, ht.2⟩)

private theorem exists_sign_change_of_forall_exists_zero {q u u₁ : ℝ → ℝ} {a t₀ : ℝ}
    (hq : ContinuousOn q (Ici a)) (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hzeros : ∀ M : ℝ, ∃ t ∈ Ici a, M < t ∧ u t = 0)
    (ht₀ : t₀ ∈ Ici a) (hut₀ : u t₀ ≠ 0) :
    ∃ t₁ ∈ Ici a, t₀ < t₁ ∧ u t₀ * u t₁ < 0 := by
  obtain ⟨z, _, htz, huz⟩ := hzeros t₀
  set K : Set ℝ := {s ∈ Icc t₀ z | u s = 0}
  set zstar : ℝ := sInf K
  have hzstar_K : zstar ∈ K := ((hu.continuousOn_left.mono fun _ (hs : _ ∈ Icc t₀ z) ↦
    ht₀.trans hs.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      ⟨z, right_mem_Icc.2 htz.le, huz⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
  have htzstar : t₀ < zstar := lt_of_le_of_ne hzstar_K.1.1 fun hEq ↦ hut₀ (hEq ▸ hzstar_K.2)
  have hsame_sign : ∀ s ∈ Ico t₀ zstar, 0 < u t₀ * u s := fun s hs ↦ by
    have hus : u s ≠ 0 := fun h0 ↦ (notMem_of_lt_csInf hs.2 ⟨t₀, fun _ h ↦ h.1.1⟩)
      ⟨⟨hs.1, hs.2.le.trans hzstar_K.1.2⟩, h0⟩
    by_contra hle; push Not at hle
    have hneg : u t₀ * u s < 0 := lt_of_le_of_ne hle (mul_ne_zero hut₀ hus)
    have hlt_s : t₀ < s := lt_of_le_of_ne hs.1 fun hEq ↦ by
      rw [← hEq] at hneg; exact lt_irrefl 0 ((mul_self_nonneg _).trans_lt hneg)
    obtain ⟨r, hr_ioo, hur⟩ := exists_mem_Ioo_eq_zero_of_mul_neg hlt_s
      (hu.continuousOn_left.mono fun r (hr : r ∈ Icc t₀ s) ↦ ht₀.trans hr.1) hneg
    exact (notMem_of_lt_csInf (hr_ioo.2.trans hs.2) ⟨t₀, fun _ h ↦ h.1.1⟩)
      ⟨⟨hr_ioo.1.le, hr_ioo.2.le.trans (hs.2.le.trans hzstar_K.1.2)⟩, hur⟩
  have hzstar_ioi : zstar ∈ Ioi a := ht₀.trans_lt htzstar
  have hderiv : HasDerivAt u (u₁ zstar) zstar := by
    simpa only [div_one] using (hu.hasDerivWithinAt_left hzstar_ioi.le).hasDerivAt
      (Ici_mem_nhds hzstar_ioi)
  have hu₁_ne : u₁ zstar ≠ 0 := quasiDeriv_ne_zero_of_eq_zero continuousOn_const
    (hq.mono Icc_subset_Ici_self) (hu.mono Icc_subset_Ici_self)
    ⟨t₀, ⟨ht₀, htzstar.le⟩, hut₀⟩ (right_mem_Icc.2 hzstar_ioi.le) hzstar_K.2
  have hsl : ∀ (c : ℝ), c ≠ 0 →
      Tendsto (fun h : ℝ ↦ u (zstar + c * h) / (c * h)) (𝓝[>] 0) (𝓝 (u₁ zstar)) := fun c hc ↦
    ((hasDerivAt_iff_tendsto_slope.1 hderiv).comp (tendsto_nhdsWithin_iff.2
      ⟨((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp [zstar]),
        eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦
          show zstar + c * h ≠ zstar by simp [hc, hh.ne']⟩)).congr'
      (eventually_nhdsWithin_of_forall fun h _ ↦ by
        change slope u zstar (zstar + c * h) = u (zstar + c * h) / (c * h)
        rw [slope_def_field, hzstar_K.2, sub_zero, add_sub_cancel_left])
  have hlim_pos : Tendsto (fun h ↦ (u (zstar - h) / (-h)) * (u (zstar + h) / h))
      (𝓝[>] 0) (𝓝 (u₁ zstar * u₁ zstar)) :=
    ((hsl (-1) (by norm_num)).congr fun h ↦ by
      rw [show zstar + -1 * h = zstar - h by ring, show (-1 : ℝ) * h = -h by ring]).mul
      ((hsl 1 one_ne_zero).congr fun h ↦ by
        rw [show zstar + 1 * h = zstar + h by ring, show (1 : ℝ) * h = h by ring])
  obtain ⟨h, hprod_pos, hh_ioc⟩ := ((hlim_pos.eventually (Ioi_mem_nhds
    (mul_self_pos.2 hu₁_ne))).and (Ioc_mem_nhdsGT (sub_pos.2 htzstar))).exists
  refine ⟨zstar + h, ht₀.trans (by linarith [hh_ioc.1]), by linarith [hh_ioc.1], ?_⟩
  have h1 : 0 < u t₀ * u (zstar - h) :=
    hsame_sign (zstar - h) ⟨by linarith [hh_ioc.2], by linarith [hh_ioc.1]⟩
  have h2 : u (zstar - h) * u (zstar + h) < 0 := by
    have heq : (u (zstar - h) / (-h)) * (u (zstar + h) / h) * h ^ 2 =
        -(u (zstar - h) * u (zstar + h)) := by field_simp [hh_ioc.1.ne']
    nlinarith [mul_pos hprod_pos (sq_pos_of_pos hh_ioc.1)]
  have hbsq : 0 < u (zstar - h) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
  exact neg_of_mul_neg_right (show u (zstar - h) ^ 2 * (u t₀ * u (zstar + h)) < 0 by
    nlinarith [mul_neg_of_pos_of_neg h1 h2]) hbsq.le

/-- **Oscillation equivalence on `[a, ∞)`.** A nontrivial Sturm–Liouville solution `(u, u₁)` for
`p ≡ 1` and continuous `q` on `Ici a` is oscillatory on `Ici a` if and only if `u` has zeros
exceeding every real threshold `M`. -/
theorem isOscillatoryOn_iff_forall_exists_zero {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hq : ContinuousOn q (Ici a)) (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) :
    IsOscillatoryOn u (Ici a) ↔ ∀ M : ℝ, ∃ t ∈ Ici a, M < t ∧ u t = 0 := by
  constructor
  · intro hosc M; by_contra hno; push Not at hno
    obtain ⟨t₀, ht₀, hut₀⟩ := hne
    have hfin := finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (b := max (max a M) t₀)
      (hq.mono Icc_subset_Ici_self) (hu.mono Icc_subset_Ici_self)
      ⟨t₀, ⟨ht₀, le_max_right _ _⟩, hut₀⟩
    exact (hosc.infinite_zeros hu.continuousOn_left ordConnected_Ici) <| hfin.subset fun t ht ↦
      ⟨⟨ht.1, by by_contra hgt; push Not at hgt
                 exact hno t ht.1 (((le_max_right a M).trans (le_max_left _ _)).trans_lt hgt) ht.2⟩,
        ht.2⟩
  · intro hzeros n
    obtain ⟨t₀, ht₀, hut₀⟩ := hne
    have hstep : ∀ x : {t : ℝ // t ∈ Ici a ∧ u t ≠ 0},
        ∃ y : {t : ℝ // t ∈ Ici a ∧ u t ≠ 0}, x.1 < y.1 ∧ u x.1 * u y.1 < 0 := fun x ↦ by
      obtain ⟨y, hy_mem, hxy, hprod⟩ :=
        exists_sign_change_of_forall_exists_zero hq hu hzeros x.2.1 x.2.2
      exact ⟨⟨y, hy_mem, fun hy0 ↦ by rw [hy0, mul_zero] at hprod; exact lt_irrefl 0 hprod⟩,
        hxy, hprod⟩
    choose next hnext using hstep
    let seq : ℕ → {t : ℝ // t ∈ Ici a ∧ u t ≠ 0} := Nat.rec ⟨t₀, ht₀, hut₀⟩ fun _ x ↦ next x
    refine ⟨fun i ↦ (seq i).1, (strictMono_nat_of_lt_succ fun k ↦ (hnext (seq k)).1).comp
      (fun _ _ h ↦ h), fun i ↦ (seq i).2.1, fun i ↦ ?_⟩
    simpa [seq, Fin.val_castSucc, Fin.val_succ] using (hnext (seq i)).2

end Discreteness

/-! ### Ascending Zero Enumerations -/

section Enumeration

private noncomputable def nextElemIn {Z : Set ℝ} (hZ_unbdd : ∀ M : ℝ, ∃ z ∈ Z, M < z)
    (hZ_fin : ∀ b : ℝ, (Z ∩ Iic b).Finite) (x : ℝ) : ℝ :=
  ((hZ_fin (hZ_unbdd x).choose).inter_of_left (Ioi x)).toFinset.min'
    ⟨(hZ_unbdd x).choose, ((hZ_fin _).inter_of_left _).mem_toFinset.2
      ⟨⟨(hZ_unbdd x).choose_spec.1, le_rfl⟩, (hZ_unbdd x).choose_spec.2⟩⟩

private theorem nextElemIn_spec {Z : Set ℝ} (hZ_unbdd : ∀ M : ℝ, ∃ z ∈ Z, M < z)
    (hZ_fin : ∀ b : ℝ, (Z ∩ Iic b).Finite) (x : ℝ) :
    nextElemIn hZ_unbdd hZ_fin x ∈ Z ∧ x < nextElemIn hZ_unbdd hZ_fin x ∧
      ∀ z ∈ Z, x < z → nextElemIn hZ_unbdd hZ_fin x ≤ z := by
  classical
  let b := (hZ_unbdd x).choose; let F := ((hZ_fin b).inter_of_left (Ioi x)).toFinset
  have hFne : F.Nonempty := ⟨b, ((hZ_fin b).inter_of_left _).mem_toFinset.2
    ⟨⟨(hZ_unbdd x).choose_spec.1, le_rfl⟩, (hZ_unbdd x).choose_spec.2⟩⟩
  have hm := Finset.min'_mem F hFne; rw [Finite.mem_toFinset] at hm
  refine ⟨hm.1.1, hm.2, fun z hz hxz ↦ ?_⟩
  rcases le_or_gt z b with hzb | hbz
  · exact Finset.min'_le F z (((hZ_fin b).inter_of_left _).mem_toFinset.2 ⟨⟨hz, hzb⟩, hxz⟩)
  · exact (Finset.min'_le F b (((hZ_fin b).inter_of_left _).mem_toFinset.2
      ⟨⟨(hZ_unbdd x).choose_spec.1, le_rfl⟩, (hZ_unbdd x).choose_spec.2⟩)).trans hbz.le

/-- Any nonempty unbounded set `Z ⊆ ℝ` with finite initial intersections `Z ∩ Iic b` is uniquely
enumerated by a strictly increasing divergent sequence `ζ : ℕ → ℝ`. -/
theorem existsUnique_strictMono_enumeration {Z : Set ℝ} (hZ_ne : Z.Nonempty)
    (hZ_unbdd : ∀ M : ℝ, ∃ z ∈ Z, M < z) (hZ_fin : ∀ b : ℝ, (Z ∩ Iic b).Finite) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ ∀ t : ℝ, t ∈ Z ↔ ∃ k : ℕ, ζ k = t := by
  classical
  let b₀ := hZ_ne.some; let F₀ := (hZ_fin b₀).toFinset
  let z₀ : ℝ := F₀.min' ⟨b₀, (hZ_fin b₀).mem_toFinset.2 ⟨hZ_ne.some_mem, le_rfl⟩⟩
  have hz₀_mem : z₀ ∈ Z := ((Finite.mem_toFinset _).1
    (Finset.min'_mem F₀ ⟨b₀, (hZ_fin b₀).mem_toFinset.2 ⟨hZ_ne.some_mem, le_rfl⟩⟩)).1
  have hz₀_min : ∀ z ∈ Z, z₀ ≤ z := fun z hz ↦ by
    rcases le_or_gt z b₀ with hzb | hbz
    · exact Finset.min'_le F₀ z ((Finite.mem_toFinset _).2 ⟨hz, hzb⟩)
    · exact (Finset.min'_le F₀ b₀ ((Finite.mem_toFinset _).2 ⟨hZ_ne.some_mem, le_rfl⟩)).trans hbz.le
  let ζ : ℕ → ℝ := Nat.rec z₀ fun _ x ↦ nextElemIn hZ_unbdd hZ_fin x
  have hζ_mem : ∀ k, ζ k ∈ Z := fun k ↦ by
    induction k with
    | zero => exact hz₀_mem
    | succ k _ => exact (nextElemIn_spec hZ_unbdd hZ_fin _).1
  have hζ_mono : StrictMono ζ := strictMono_nat_of_lt_succ fun k ↦
    (nextElemIn_spec hZ_unbdd hZ_fin (ζ k)).2.1
  have hζ_iff : ∀ t : ℝ, t ∈ Z ↔ ∃ k : ℕ, ζ k = t := fun t ↦ by
    refine ⟨fun htZ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hζ_mem k⟩
    have hex_ge : ∃ k : ℕ, t ≤ ζ k := by
      by_contra hno; push Not at hno
      let F := (hZ_fin t).toFinset
      let g : Fin (F.card + 1) → F := fun i ↦
        ⟨ζ i, (Finite.mem_toFinset _).2 ⟨hζ_mem i, (hno i).le⟩⟩
      have hcard := Fintype.card_le_of_injective g fun i j hEq ↦ Fin.ext <| by
        simpa using hζ_mono.injective (congrArg Subtype.val hEq)
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
    let k := @Nat.find (fun n ↦ t ≤ ζ n) (Classical.decPred _) hex_ge
    refine ⟨k, le_antisymm ?_ (@Nat.find_spec (fun n ↦ t ≤ ζ n) (Classical.decPred _) hex_ge)⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0]; exact hz₀_min t htZ
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hlt : ζ j < t := lt_of_not_ge (@Nat.find_min (fun n ↦ t ≤ ζ n) (Classical.decPred _)
        hex_ge j (show j < k by rw [hj]; exact Nat.lt_succ_self j))
      rw [hj]; exact (nextElemIn_spec hZ_unbdd hZ_fin (ζ j)).2.2 t htZ hlt
  refine ⟨ζ, ⟨hζ_mono, tendsto_atTop_atTop.2 fun M ↦
    let ⟨z, hzZ, hMz⟩ := hZ_unbdd M; let ⟨k, hk⟩ := (hζ_iff z).1 hzZ
    ⟨k, fun _ hn ↦ hMz.le.trans (hk ▸ hζ_mono.monotone hn)⟩, hζ_iff⟩,
    fun ζ' ⟨hζ'_mono, _, hζ'_iff⟩ ↦ funext fun k ↦ ?_⟩
  induction k with
  | zero =>
    obtain ⟨m₁, hm₁⟩ := (hζ'_iff (ζ 0)).1 (hζ_mem 0)
    obtain ⟨m₂, hm₂⟩ := (hζ_iff (ζ' 0)).1 ((hζ'_iff (ζ' 0)).2 ⟨0, rfl⟩)
    exact le_antisymm (hm₁ ▸ hζ'_mono.monotone (Nat.zero_le m₁))
      (hm₂ ▸ hζ_mono.monotone (Nat.zero_le m₂))
  | succ k ih =>
    obtain ⟨m₁, hm₁⟩ := (hζ'_iff (ζ (k + 1))).1 (hζ_mem (k + 1))
    obtain ⟨m₂, hm₂⟩ := (hζ_iff (ζ' (k + 1))).1 ((hζ'_iff (ζ' (k + 1))).2 ⟨k + 1, rfl⟩)
    exact le_antisymm
      (hm₁ ▸ hζ'_mono.monotone (Nat.succ_le_of_lt (hζ'_mono.lt_iff_lt.1
        (hm₁.symm ▸ ih.symm ▸ hζ_mono (Nat.lt_succ_self k)))))
      (hm₂ ▸ hζ_mono.monotone (Nat.succ_le_of_lt (hζ_mono.lt_iff_lt.1
        (hm₂.symm ▸ ih ▸ hζ'_mono (Nat.lt_succ_self k)))))

/-- **Ascending zero sequence on `[a, ∞)`.** Every oscillatory nontrivial Sturm–Liouville
solution `(u, u₁)` for `p ≡ 1` and continuous `q` on `Ici a` has a unique strictly increasing
divergent sequence `ζ : ℕ → ℝ` enumerating all zeros of `u` in `Ici a`. -/
theorem exists_strictMono_zeros_of_isOscillatoryOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hq : ContinuousOn q (Ici a)) (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hosc : IsOscillatoryOn u (Ici a)) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, a ≤ ζ k) ∧
      ∀ t ∈ Ici a, u t = 0 ↔ ∃ k : ℕ, ζ k = t := by
  set Z : Set ℝ := {t ∈ Ici a | u t = 0}
  have hzeros : ∀ M : ℝ, ∃ t ∈ Z, M < t := fun M ↦
    let ⟨t, ht, hMt, hut⟩ := (isOscillatoryOn_iff_forall_exists_zero hq hu hne).1 hosc M
    ⟨t, ⟨ht, hut⟩, hMt⟩
  have hZ_fin : ∀ b : ℝ, (Z ∩ Iic b).Finite := fun b ↦ by
    obtain ⟨t₀, ht₀, hut₀⟩ := hne
    have hfin := finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (b := max (max a b) t₀)
      (hq.mono Icc_subset_Ici_self) (hu.mono Icc_subset_Ici_self)
      ⟨t₀, ⟨ht₀, le_max_right _ _⟩, hut₀⟩
    exact hfin.subset fun t ⟨⟨ht1, ht2⟩, htb⟩ ↦
      ⟨⟨ht1, htb.trans ((le_max_right a b).trans (le_max_left _ _))⟩, ht2⟩
  obtain ⟨ζ, ⟨hmono, hlim, hiff⟩, huniq⟩ :=
    existsUnique_strictMono_enumeration (let ⟨t, ht, _⟩ := hzeros a; ⟨t, ht⟩) hzeros hZ_fin
  refine ⟨ζ, ⟨hmono, hlim, fun k ↦ ((hiff (ζ k)).2 ⟨k, rfl⟩).1, fun t ht ↦ ?_⟩, ?_⟩
  · simpa only [Z, mem_ofPred_eq, ht, true_and] using hiff t
  · rintro ζ' ⟨hmono', hlim', hge', hiff'⟩
    refine huniq ζ' ⟨hmono', hlim', fun t ↦ ⟨fun ⟨ht, hut⟩ ↦ (hiff' t ht).1 hut,
      fun ⟨k, hk⟩ ↦ ⟨hk ▸ hge' k, ((hiff' (ζ' k) (hge' k)).2 ⟨k, rfl⟩).symm ▸ hk ▸ rfl⟩⟩⟩

/-- **Strict lower bound `a < ζ 0` when `u a ≠ 0`.** -/
theorem exists_strictMono_zeros_gt_of_isOscillatoryOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hq : ContinuousOn q (Ici a)) (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hosc : IsOscillatoryOn u (Ici a)) (hua : u a ≠ 0) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, a < ζ k) ∧
      ∀ t ∈ Ici a, u t = 0 ↔ ∃ k : ℕ, ζ k = t := by
  obtain ⟨ζ, ⟨hmono, hlim, hge, hiff⟩, huniq⟩ :=
    exists_strictMono_zeros_of_isOscillatoryOn hq hu hne hosc
  have hgt0 : a < ζ 0 := lt_of_le_of_ne (hge 0) fun hEq ↦
    hua (hEq.symm ▸ ((hiff (ζ 0) (hge 0)).2 ⟨0, rfl⟩))
  exact ⟨ζ, ⟨hmono, hlim, fun k ↦ hgt0.trans_le (hmono.monotone (Nat.zero_le k)), hiff⟩,
    fun ζ' ⟨h1, h2, h3, h4⟩ ↦ huniq ζ' ⟨h1, h2, fun k ↦ (h3 k).le, h4⟩⟩

/-- **Unique global ascending zero sequence on `(0, ∞)`.** Given oscillation on `[a, ∞)` (`a > 0`)
and finite zeros on every initial interval `(0, b]`, the positive zeros of `u` form a unique
strictly increasing divergent sequence `ζ : ℕ → ℝ`. -/
theorem existsUnique_zero_seq_of_isOscillatoryOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hosc : IsOscillatoryOn u (Ici a))
    (hfin : ∀ b > 0, {t ∈ Ioc 0 b | u t = 0}.Finite) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, 0 < ζ k) ∧
      ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, ζ k = t := by
  set Z : Set ℝ := {t ∈ Ioi 0 | u t = 0}
  have hzeros : ∀ M : ℝ, ∃ t ∈ Z, M < t := fun M ↦ by
    obtain ⟨t, ht, hMt, hut⟩ := (isOscillatoryOn_iff_forall_exists_zero
      (hq.mono (Ici_subset_Ioi.2 ha)) (hu.mono (Ici_subset_Ioi.2 ha)) hne).1 hosc M
    exact ⟨t, ⟨ha.trans_le ht, hut⟩, hMt⟩
  have hZ_fin : ∀ b : ℝ, (Z ∩ Iic b).Finite := fun b ↦ by
    rcases le_or_gt b 0 with hb0 | hb_pos
    · exact Set.finite_empty.subset fun t ⟨ht1, htb⟩ ↦ absurd (ht1.1.trans_le (htb.trans hb0))
        (lt_irrefl 0)
    · exact (hfin b hb_pos).subset fun t ⟨⟨ht1, ht2⟩, htb⟩ ↦ ⟨⟨ht1, htb⟩, ht2⟩
  obtain ⟨ζ, ⟨hmono, hlim, hiff⟩, huniq⟩ :=
    existsUnique_strictMono_enumeration (let ⟨t, ht, _⟩ := hzeros 0; ⟨t, ht⟩) hzeros hZ_fin
  refine ⟨ζ, ⟨hmono, hlim, fun k ↦ ((hiff (ζ k)).2 ⟨k, rfl⟩).1, fun t ht ↦ ?_⟩, ?_⟩
  · simpa only [Z, mem_ofPred_eq, ht, true_and] using hiff t
  · rintro ζ' ⟨hmono', hlim', hpos', hiff'⟩
    refine huniq ζ' ⟨hmono', hlim', fun t ↦ ⟨fun ⟨ht, hut⟩ ↦ (hiff' t ht).1 hut,
      fun ⟨k, hk⟩ ↦ ⟨hk ▸ hpos' k, ((hiff' (ζ' k) (hpos' k)).2 ⟨k, rfl⟩).symm ▸ hk ▸ rfl⟩⟩⟩

end Enumeration

end ODE

end
