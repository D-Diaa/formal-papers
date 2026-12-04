module

public import PaperLib.NumericalAnalysis.Quadrature.Chebyshev.Defs

/-!
# Chebyshev Index Theorems and Moment Cone Interiority

Chebyshev index upper bound and converse construction of nonnegative vanishing linear
combinations, together with the moment curve, integral moment vector, convex moment cone, and
characterization of interior points of the moment cone for even-dimensional Chebyshev systems.

## Main declarations

* `Quadrature.nodeIndex_le_two_mul_sub_one_of_mem_endpoint`: upper bound
  `nodeIndex a b T ≤ 2 * n - 1` when `T.card ≤ n` and `T` meets `{a, b}`.
* `Quadrature.IsChebyshevSystemOn.nodeIndex_le_of_nonneg`,
  `Quadrature.IsChebyshevSystemOn.exists_nonneg_vanishing_of_nodeIndex_le`: Chebyshev index upper
  bound `nodeIndex a b Z ≤ 2 * n - 1` for nonzero nonnegative combinations and converse construction
  of a nonzero nonnegative combination vanishing on any node set of index `≤ 2 * n - 1`.
* `Quadrature.momentCurve`, `Quadrature.weightedMomentVec`, `Quadrature.momentCone`,
  `Quadrature.convex_momentCone`, `Quadrature.momentCurve_mem_momentCone`,
  `Quadrature.sum_smul_momentCurve_mem_momentCone`, `Quadrature.interior_momentCone_nonempty`,
  `Quadrature.notMem_interior_momentCone_of_nodeIndex_le`,
  `Quadrature.integral_mul_pos_of_continuousOn_nonneg`,
  `Quadrature.weightedMomentVec_mem_interior_momentCone`: moment curve, weighted integral moment
  vector, convex moment cone, nonemptiness and exclusion of low-index boundary combinations from
  its interior, and interiority of moments for a.e. positive weights.
-/

@[expose] public section

namespace Quadrature

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Helper Lemmas and Chebyshev Index Theorems -/

section IndexTheorems

private lemma exists_strictMono_Ioo {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ ∀ i, x i ∈ Set.Ioo a b := by
  let x : Fin m → ℝ := fun i ↦ a + (((i : ℝ) + 1) / ((m : ℝ) + 1)) * (b - a)
  refine ⟨x, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : ((i : ℝ) + 1) / ((m : ℝ) + 1) < ((j : ℝ) + 1) / ((m : ℝ) + 1) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hm
    linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos : 0 < ((i : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
    have hlt1 : ((i : ℝ) + 1) / ((m : ℝ) + 1) < 1 :=
      (div_lt_one hm).mpr (by exact_mod_cast Nat.add_lt_add_right i.isLt 1)
    have hba : 0 < b - a := sub_pos.mpr hab
    exact ⟨by nlinarith, by nlinarith⟩

/-- Upper bound `nodeIndex a b T ≤ 2 * n - 1` when `a < b`, `T.card ≤ n`, and `T` contains
at least one endpoint `a` or `b`. -/
theorem nodeIndex_le_two_mul_sub_one_of_mem_endpoint {a b : ℝ} {n : ℕ} (hab : a < b)
    {T : Finset ℝ} (hcard : T.card ≤ n) (hend : a ∈ T ∨ b ∈ T) :
    nodeIndex a b T ≤ 2 * n - 1 := by
  rcases hend with ha | hb
  · have hn_pos : 1 ≤ n := Nat.le_trans (Finset.card_pos.mpr ⟨a, ha⟩) hcard
    have h1 := @nodeIndex_insert_notMem a b a (T.erase a) (Finset.notMem_erase a T)
    rw [Finset.insert_erase ha] at h1
    have h2 := nodeIndex_le_two_mul_card a b (T.erase a)
    have h3 : (T.erase a).card ≤ n - 1 := by rw [Finset.card_erase_of_mem ha]; omega
    simp [hab.ne] at h1; omega
  · have hn_pos : 1 ≤ n := Nat.le_trans (Finset.card_pos.mpr ⟨b, hb⟩) hcard
    have h1 := @nodeIndex_insert_notMem a b b (T.erase b) (Finset.notMem_erase b T)
    rw [Finset.insert_erase hb] at h1
    have h2 := nodeIndex_le_two_mul_card a b (T.erase b)
    have h3 : (T.erase b).card ≤ n - 1 := by rw [Finset.card_erase_of_mem hb]; omega
    simp [hab.ne'] at h1; omega

private lemma exists_pos_in_Ioo {a b p q : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : IsChebyshevSystemOn a b g) {c : Fin m → ℝ} (hc : c ≠ 0)
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ ∑ j, c j * g j t)
    (hpq_sub : Set.Icc p q ⊆ Set.Icc a b) (hpq : p < q) :
    ∃ y ∈ Set.Ioo p q, 0 < ∑ j, c j * g j y := by
  by_contra h; push Not at h
  have hzero : ∀ y ∈ Set.Ioo p q, ∑ j, c j * g j y = 0 := fun y hy ↦
    le_antisymm (h y hy) (hnonneg y (hpq_sub (Ioo_subset_Icc_self hy)))
  obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.Ioo_infinite hpq).exists_subset_card_eq m
  have hZ_Icc : (Z : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ hpq_sub (Ioo_subset_Icc_self (hZ_sub hz))
  have hlt := hg.card_zeros_lt hc hZ_Icc fun z hz ↦ hzero z (hZ_sub hz)
  omega

/-- **Chebyshev index upper bound**: a nonzero nonnegative linear combination
`∑ j, c j * g j t ≥ 0` on `[a, b]` (`a < b`) of an even-dimensional Chebyshev system has total
weighted zero index `nodeIndex a b Z ≤ 2 * n - 1`. -/
theorem IsChebyshevSystemOn.nodeIndex_le_of_nonneg {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {c : Fin (2 * n) → ℝ} (hc : c ≠ 0)
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ ∑ j, c j * g j t)
    {Z : Finset ℝ} (hZ : (Z : Set ℝ) ⊆ Set.Icc a b)
    (hzero : ∀ z ∈ Z, (∑ j, c j * g j z) = 0) :
    nodeIndex a b Z ≤ 2 * n - 1 := by
  classical
  obtain ⟨d, hd⟩ := hg.exists_pos_linearComb_even hn hab
  let f : ℝ → ℝ := fun t ↦ ∑ j, c j * g j t
  let u : ℝ → ℝ := fun t ↦ ∑ j, d j * g j t
  let S_end : Finset ℝ := insert a (insert b Z)
  have hS_Icc : (S_end : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦ by
    simp only [S_end, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | rfl | hxZ <;> [exact ⟨le_rfl, hab.le⟩; exact ⟨hab.le, le_rfl⟩;
      exact hZ hxZ]
  have haS : a ∈ S_end := Finset.mem_insert_self a _
  have hbS : b ∈ S_end := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have h2le : 2 ≤ S_end.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S_end := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ h ▸ haS) (fun h ↦ h ▸ hbS)
    linarith [Finset.card_le_card hsub, Finset.card_pair hab.ne]
  let m := S_end.card
  let s : Fin m ↪o ℝ := S_end.orderEmbOfFin rfl
  have hs_Icc : ∀ k, s k ∈ Set.Icc a b := fun k ↦ hS_Icc (Finset.orderEmbOfFin_mem S_end rfl k)
  let sL (i : Fin (m - 1)) : ℝ := s ⟨i.1, by omega⟩
  let sR (i : Fin (m - 1)) : ℝ := s ⟨i.1 + 1, by omega⟩
  have hgap : ∀ i : Fin (m - 1), ∃ y ∈ Set.Ioo (sL i) (sR i), 0 < f y := fun i ↦
    exists_pos_in_Ioo hg hc hnonneg (Icc_subset_Icc (hs_Icc _).1 (hs_Icc _).2)
      (s.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  let y : Fin (m - 1) → ℝ := fun i ↦ Classical.choose (hgap i)
  have hy_Ioo : ∀ i, y i ∈ Set.Ioo (sL i) (sR i) := fun i ↦ (Classical.choose_spec (hgap i)).1
  have hy_pos : ∀ i, 0 < f (y i) := fun i ↦ (Classical.choose_spec (hgap i)).2
  have hy_Icc : ∀ i, y i ∈ Set.Icc a b := fun i ↦
    ⟨(hs_Icc _).1.trans (hy_Ioo i).1.le, (hy_Ioo i).2.le.trans (hs_Icc _).2⟩
  have hm1 : 0 < m - 1 := by omega
  let ratios : Finset ℝ := Finset.univ.image fun i : Fin (m - 1) ↦ f (y i) / (2 * u (y i))
  have hrat_ne : ratios.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hm1⟩)⟩
  let ε : ℝ := ratios.min' hrat_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro _ hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact div_pos (hy_pos i) (mul_pos two_pos (hd (y i) (hy_Icc i)))
  have hε_le : ∀ i : Fin (m - 1), ε ≤ f (y i) / (2 * u (y i)) :=
    fun i ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let h : ℝ → ℝ := fun t ↦ f t - ε * u t
  have hh_eq : ∀ t, h t = ∑ j, (c j - ε * d j) * g j t := fun t ↦ by
    simp only [h, f, u, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hg.continuousOn j)).sub
      (continuousOn_const.mul
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hg.continuousOn j)))
  have hh_y_pos : ∀ i : Fin (m - 1), 0 < h (y i) := fun i ↦ by
    have hu_pos : 0 < u (y i) := hd (y i) (hy_Icc i)
    have hmul : ε * u (y i) ≤ f (y i) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (hε_le i) hu_pos.le
      have hu0 : u (y i) ≠ 0 := hu_pos.ne'
      calc ε * u (y i) ≤ f (y i) / (2 * u (y i)) * u (y i) := h1
        _ = f (y i) / 2 := by field_simp
    linarith [hy_pos i]
  have hh_z_neg : ∀ z ∈ Z, h z < 0 := fun z hz ↦ by
    have hfz : f z = 0 := hzero z hz
    have huz : 0 < u z := hd z (hZ hz)
    have hmul : 0 < ε * u z := mul_pos hε_pos huz
    dsimp [h]; linarith
  have hc_ne : (fun j ↦ c j - ε * d j) ≠ 0 := fun h0 ↦ by
    have hy0 := hh_y_pos ⟨0, hm1⟩
    rw [hh_eq] at hy0
    simp [funext_iff.mp h0] at hy0
  let slots : Finset (Fin (m - 1) × Bool) :=
    Finset.univ.filter fun p ↦ if p.2 then sR p.1 ∈ Z else sL p.1 ∈ Z
  have hslot_zero : ∀ p ∈ slots, ∃ r : ℝ, h r = 0 ∧
      (if p.2 then r ∈ Set.Ioo (y p.1) (sR p.1) else r ∈ Set.Ioo (sL p.1) (y p.1)) := by
    intro ⟨i, b⟩ hp
    simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (hy_Ioo i).1.le
        (hh_cont.mono (Icc_subset_Icc (hs_Icc _).1 (hy_Icc i).2))
        ⟨(hh_z_neg _ hp).le, (hh_y_pos i).le⟩
      exact ⟨r, hr0, lt_of_le_of_ne hrIcc.1 (fun heq ↦ by linarith [heq ▸ hr0, hh_z_neg _ hp]),
        lt_of_le_of_ne hrIcc.2 (fun heq ↦ by linarith [heq ▸ hr0, hh_y_pos i])⟩
    · simp only [↓reduceIte] at hp ⊢
      obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' (hy_Ioo i).2.le
        (hh_cont.mono (Icc_subset_Icc (hy_Icc i).1 (hs_Icc _).2))
        ⟨(hh_z_neg _ hp).le, (hh_y_pos i).le⟩
      exact ⟨r, hr0, lt_of_le_of_ne hrIcc.1 (fun heq ↦ by linarith [heq ▸ hr0, hh_y_pos i]),
        lt_of_le_of_ne hrIcc.2 (fun heq ↦ by linarith [heq ▸ hr0, hh_z_neg _ hp])⟩
  let r_map : Fin (m - 1) × Bool → ℝ := fun p ↦
    if hp : p ∈ slots then Classical.choose (hslot_zero p hp) else a
  have hr_Ioo : ∀ p (hp : p ∈ slots),
      (if p.2 then r_map p ∈ Set.Ioo (y p.1) (sR p.1)
       else r_map p ∈ Set.Ioo (sL p.1) (y p.1)) := fun p hp ↦ by
    simpa [r_map, hp] using (Classical.choose_spec (hslot_zero p hp)).2
  have hr_inj : Set.InjOn r_map slots := by
    rintro ⟨i₁, b₁⟩ h1 ⟨i₂, b₂⟩ h2 heq
    have hIoo : ∀ (i : Fin (m - 1)) (b : Bool) (hb : (i, b) ∈ slots),
        r_map (i, b) ∈ Set.Ioo (sL i) (sR i) := fun i b hb ↦ by
      have hm := hr_Ioo (i, b) hb
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
      · exact ⟨hm.1, hm.2.trans (hy_Ioo i).2⟩
      · exact ⟨(hy_Ioo i).1.trans hm.1, hm.2⟩
    have hIoo1 := hIoo i₁ b₁ h1; have hIoo2 := hIoo i₂ b₂ h2
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hs_le : sR i₁ ≤ sL i₂ := s.monotone (Fin.le_def.mpr (by dsimp; omega))
        linarith [hIoo1.2, hIoo2.1]
      · have hs_le : sR i₂ ≤ sL i₁ := s.monotone (Fin.le_def.mpr (by dsimp; omega))
        linarith [hIoo2.2, hIoo1.1]
    subst hi_eq
    cases b₁ <;> cases b₂ <;> try rfl
    · have m1 := hr_Ioo (i₁, false) h1; have m2 := hr_Ioo (i₁, true) h2
      simp only [Bool.false_eq_true, ↓reduceIte] at m1 m2; linarith [m1.2, m2.1]
    · have m1 := hr_Ioo (i₁, true) h1; have m2 := hr_Ioo (i₁, false) h2
      simp only [Bool.false_eq_true, ↓reduceIte] at m1 m2; linarith [m1.1, m2.2]
  let Z_h : Finset ℝ := slots.image r_map
  have hZh_card : Z_h.card = slots.card := Finset.card_image_of_injOn hr_inj
  have hZh_Icc : (Z_h : Set ℝ) ⊆ Set.Icc a b := fun r hr ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    have hm := hr_Ioo p hp
    cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hm
    · exact ⟨(hs_Icc _).1.trans hm.1.le, hm.2.le.trans (hy_Icc _).2⟩
    · exact ⟨(hy_Icc _).1.trans hm.1.le, hm.2.le.trans (hs_Icc _).2⟩
  have hZh_zero : ∀ r ∈ Z_h, ∑ j, (c j - ε * d j) * g j r = 0 := fun r hr ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    rw [← hh_eq]; simpa [r_map, hp] using (Classical.choose_spec (hslot_zero p hp)).1
  have hcard_lt : Z_h.card < 2 * n := hg.card_zeros_lt hc_ne hZh_Icc hZh_zero
  have hs0 : s ⟨0, by omega⟩ = a := by
    have ha_mem : a ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact haS
    obtain ⟨k, hk⟩ := ha_mem
    have hs_le : s ⟨0, by omega⟩ ≤ a :=
      (s.monotone (Fin.le_def.mpr (Nat.zero_le k.1))).trans_eq hk
    exact le_antisymm hs_le (hs_Icc _).1
  have hsm : s ⟨m - 1, by omega⟩ = b := by
    have hb_mem : b ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact hbS
    obtain ⟨k, hk⟩ := hb_mem
    have hle : k ≤ ⟨m - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    exact le_antisymm (hs_Icc _).2 (hk.symm.trans_le (s.monotone hle))
  have hslots_card : nodeIndex a b Z ≤ slots.card := by
    let slotsF := Finset.univ.filter fun i : Fin (m - 1) ↦ sL i ∈ Z
    let slotsT := Finset.univ.filter fun i : Fin (m - 1) ↦ sR i ∈ Z
    have hsplit : slots.card = slotsF.card + slotsT.card := by
      let e_sum : Fin (m - 1) ⊕ Fin (m - 1) ≃ Fin (m - 1) × Bool :=
        { toFun := Sum.elim (fun i ↦ (i, false)) (fun i ↦ (i, true))
          invFun := fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
          left_inv := fun s ↦ by cases s <;> rfl
          right_inv := fun ⟨i, b⟩ ↦ by cases b <;> rfl }
      have himg : slots = (slotsF.disjSum slotsT).map e_sum.toEmbedding := by
        ext ⟨i, b⟩; cases b <;> simp [slots, slotsF, slotsT, e_sum]
      rw [himg, Finset.card_map, Finset.card_disjSum]
    have hZ_F : Z.erase b ⊆ slotsF.image sL := fun z hz ↦ by
      obtain ⟨hz_ne, hzZ⟩ := Finset.mem_erase.mp hz
      have hzS : z ∈ Set.range s := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzZ)
      obtain ⟨k, rfl⟩ := hzS
      have hk_lt : k.1 < m - 1 := by
        by_contra hk_ge; exact hz_ne ((Fin.ext (by dsimp; omega) : k = ⟨m - 1, by omega⟩) ▸ hsm)
      exact Finset.mem_image.mpr
        ⟨⟨k.1, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sL] using hzZ⟩, rfl⟩
    have hZ_T : Z.erase a ⊆ slotsT.image sR := fun z hz ↦ by
      obtain ⟨hz_ne, hzZ⟩ := Finset.mem_erase.mp hz
      have hzS : z ∈ Set.range s := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzZ)
      obtain ⟨k, rfl⟩ := hzS
      have hk_pos : 0 < k.1 := by
        by_contra hk0; exact hz_ne ((Fin.ext (by dsimp; omega) : k = ⟨0, by omega⟩) ▸ hs0)
      refine Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [sR, show k.1 - 1 + 1 = k.1 by omega, hzZ]⟩
      · simp [sR, show k.1 - 1 + 1 = k.1 by omega]
    have hleF : (Z.erase b).card ≤ slotsF.card :=
      (Finset.card_le_card hZ_F).trans Finset.card_image_le
    have hleT : (Z.erase a).card ≤ slotsT.card :=
      (Finset.card_le_card hZ_T).trans Finset.card_image_le
    have hnode_le : nodeIndex a b Z ≤ (Z.erase b).card + (Z.erase a).card := by
      rw [nodeIndex_def]
      have h1 : ∀ z ∈ Z, (if z ∈ Set.Ioo a b then 2 else if z = a ∨ z = b then 1 else 0) =
          (if z ∈ Z.erase b then 1 else 0) + (if z ∈ Z.erase a then 1 else 0) := fun z hz ↦ by
        have hzIcc := hZ hz
        by_cases hzIoo : z ∈ Set.Ioo a b
        · simp [hzIoo, Finset.mem_erase, hz, hzIoo.1.ne', hzIoo.2.ne]
        · rcases eq_or_lt_of_le hzIcc.1 with rfl | haz
          · simp [hzIoo, Finset.mem_erase, hz, hab.ne]
          · rcases eq_or_lt_of_le hzIcc.2 with rfl | hzb
            · simp [hzIoo, Finset.mem_erase, hz, hab.ne']
            · exact (hzIoo ⟨haz, hzb⟩).elim
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.sum_ite_mem]
      have hs1 : ∀ (T : Finset ℝ), ∑ _x ∈ Z ∩ T, 1 = (Z ∩ T).card := fun T ↦ by simp
      rw [hs1, hs1]
      exact add_le_add (Finset.card_le_card Finset.inter_subset_right)
        (Finset.card_le_card Finset.inter_subset_right)
    omega
  omega

private def shiftSwap {m : ℕ} : ∀ (k d : ℕ), k + d < m → Equiv.Perm (Fin m)
  | _, 0, _ => 1
  | k, d + 1, hkd =>
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * shiftSwap (k + 1) d (by omega)

private lemma shiftSwap_sign {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m), Equiv.Perm.sign (shiftSwap k d hkd) = (-1 : ℤˣ) ^ d
  | _, 0, _ => by simp [shiftSwap]
  | k, d + 1, hkd => by
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have hne : (⟨k, hk0⟩ : Fin m) ≠ ⟨k + 1, hk1⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [shiftSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne,
      shiftSwap_sign (k + 1) d (by omega), pow_succ, mul_comm]

private lemma shiftSwap_apply_lt {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m) (i : Fin m), i.1 < k → shiftSwap k d hkd i = i
  | _, 0, _, i, _ => rfl
  | k, d + 1, hkd, i, hi => by
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have h1 := shiftSwap_apply_lt (k + 1) d (by omega) i (by omega)
    have hne0 : i ≠ ⟨k, hk0⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    have hne1 : i ≠ ⟨k + 1, hk1⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [shiftSwap, Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hne0 hne1

private lemma shiftSwap_apply_last {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m), shiftSwap k d hkd ⟨k + d, hkd⟩ = ⟨k, by omega⟩
  | k, 0, hkd => by simp [shiftSwap]
  | k, d + 1, hkd => by
    have hkd1 : (k + 1) + d < m := by omega
    have hidx : (⟨k + (d + 1), hkd⟩ : Fin m) = ⟨(k + 1) + d, hkd1⟩ := by ext; dsimp; omega
    rw [shiftSwap, Equiv.Perm.mul_apply, hidx, shiftSwap_apply_last (k + 1) d hkd1,
      Equiv.swap_apply_right]

private lemma shiftSwap_apply_mem {m : ℕ} :
    ∀ (k d : ℕ) (hkd : k + d < m) (i : Fin m), k ≤ i.1 → ∀ (_h2 : i.1 < k + d),
      shiftSwap k d hkd i = ⟨i.1 + 1, by omega⟩
  | _, 0, _, i, _, h2 => by omega
  | k, d + 1, hkd, i, h1, h2 => by
    have hk0 : k < m := by omega
    have hk1 : k + 1 < m := by omega
    rw [shiftSwap, Equiv.Perm.mul_apply]
    rcases eq_or_lt_of_le h1 with hik | hik
    · have hi : i = ⟨k, hk0⟩ := Fin.ext hik.symm
      rw [shiftSwap_apply_lt (k + 1) d (by omega) i (by omega)]
      have hsw : Equiv.swap (⟨k, hk0⟩ : Fin m) ⟨k + 1, hk1⟩ i = ⟨k + 1, hk1⟩ := by
        rw [hi, Equiv.swap_apply_left]
      rw [hsw]; ext; dsimp; omega
    · rw [shiftSwap_apply_mem (k + 1) d (by omega) i hik (by omega)]
      have hne0 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨k, hk0⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne1 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨k + 1, hk1⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      exact Equiv.swap_apply_of_ne_of_ne hne0 hne1

private lemma exists_superset_card_eq_of_subset_Ioo {a b : ℝ} (m : ℕ) (hab : a < b)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Set.Ioo a b) (hle : S.card ≤ m) :
    ∃ T : Finset ℝ, S ⊆ T ∧ (T : Set ℝ) ⊆ Set.Ioo a b ∧ T.card = m := by
  classical
  have hinf : (Set.Ioo a b \ (S : Set ℝ)).Infinite := (Set.Ioo_infinite hab).sdiff S.finite_toSet
  obtain ⟨U, hU_sub, hU_card⟩ := hinf.exists_subset_card_eq (m - S.card)
  have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦ (hU_sub hxU).2 hxS
  refine ⟨S ∪ U, Finset.subset_union_left, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.coe_union, Set.mem_union] at hx
    exact hx.elim (fun h ↦ hS h) (fun h ↦ (hU_sub h).1)
  · rw [Finset.card_union_of_disjoint hdisj, hU_card]; omega

private lemma exists_signed_cofactor_of_strictMono {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {y : Fin (2 * n - 1) → ℝ} (hy : StrictMono y) (hyIcc : ∀ i, y i ∈ Set.Icc a b)
    (wantOdd : Bool) :
    ∃ c : Fin (2 * n) → ℝ, c ≠ 0 ∧ (∀ i, ∑ j, c j * g j (y i) = 0) ∧
      (∀ t ∈ Set.Icc a b, t ∉ Set.range y →
        ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦ y i < t).card % 2 = 1 ↔ wantOdd) →
        0 < ∑ j, c j * g j t) := by
  classical
  let m := 2 * n
  have hm_pos : 0 < m := by omega
  let A₀ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if h : i.1 < m - 1 then g j (y ⟨i.1, h⟩) else 0
  let i_last : Fin m := ⟨m - 1, by omega⟩
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (A₀.updateRow i_last v).det
      map_add' := fun u v ↦ Matrix.det_updateRow_add A₀ i_last u v
      map_smul' := fun r v ↦ by simpa [smul_eq_mul] using Matrix.det_updateRow_smul A₀ i_last r v }
  let c₀ : Fin m → ℝ := fun j ↦ L (Pi.single j 1)
  have hf_det : ∀ t : ℝ, ∑ j, c₀ j * g j t = (A₀.updateRow i_last (fun j ↦ g j t)).det :=
    fun t ↦ by
      have hv : (fun j ↦ g j t) = ∑ j : Fin m, g j t • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      change _ = L (fun j ↦ g j t)
      conv_rhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hc0_ne : c₀ ≠ 0 := by
    obtain ⟨t₀, ht₀Icc, ht₀_not⟩ :=
      (Set.Icc_infinite hab).exists_notMem_finset (Finset.univ.image y)
    have ht₀_range : t₀ ∉ Set.range y := fun ⟨i, hi⟩ ↦
      ht₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    let y_full : Fin m → ℝ := fun i ↦ if h : i.1 < m - 1 then y ⟨i.1, h⟩ else t₀
    have hy_full_inj : Function.Injective y_full := fun i₁ i₂ heq ↦ by
      by_cases h1 : i₁.1 < m - 1 <;> by_cases h2 : i₂.1 < m - 1
      · simp only [y_full, h1, h2, ↓reduceDIte] at heq
        have hv : (⟨i₁.1, h1⟩ : Fin (m - 1)) = ⟨i₂.1, h2⟩ := hy.injective heq
        exact Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) hv)
      · simp only [y_full, h1, h2, ↓reduceDIte] at heq; exact (ht₀_range ⟨_, heq⟩).elim
      · simp only [y_full, h1, h2, ↓reduceDIte] at heq; exact (ht₀_range ⟨_, heq.symm⟩).elim
      · exact Fin.ext (by omega)
    have hy_full_Icc : ∀ i, y_full i ∈ Set.Icc a b := fun i ↦ by
      by_cases h : i.1 < m - 1 <;> simp [y_full, h, hyIcc, ht₀Icc]
    have hmat : A₀.updateRow i_last (fun j ↦ g j t₀) = collocationMatrix g y_full := by
      ext i j; by_cases h : i.1 < m - 1
      · have hne : i ≠ i_last := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [i_last] at hv; omega
        simp [Matrix.updateRow_ne hne, A₀, y_full, h]
      · simp [show i = i_last from Fin.ext (by dsimp [i_last]; omega),
          Matrix.updateRow_self, y_full, show ¬ (i_last.1 < m - 1) by dsimp [i_last]; omega]
    have hne : ∑ j, c₀ j * g j t₀ ≠ 0 := by
      rw [hf_det, hmat]; exact hg.det_ne_zero_of_injective hy_full_inj hy_full_Icc
    intro hc0; rw [hc0] at hne; simp at hne
  have hdet_sign := hg.det_pos_or_neg (m := m) hab.le
  let σ : ℝ := if ∃ x : Fin m → ℝ, StrictMono x ∧ (∀ i, x i ∈ Set.Icc a b) ∧
      0 < (collocationMatrix g x).det then 1 else -1
  have hσ_pos : ∀ x : Fin m → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
      0 < σ * (collocationMatrix g x).det := fun x hx hxIcc ↦ by
    rcases hdet_sign with hpos | hneg
    · have hex : ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, z i ∈ Set.Icc a b) ∧
          0 < (collocationMatrix g z).det := ⟨x, hx, hxIcc, hpos x hx hxIcc⟩
      simp only [σ, hex, ↓reduceIte, one_mul]; exact hpos x hx hxIcc
    · have hnot : ¬ ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, z i ∈ Set.Icc a b) ∧
          0 < (collocationMatrix g z).det := fun ⟨z, hz, hzIcc, hp⟩ ↦ (hneg z hz hzIcc).not_gt hp
      simp only [σ, hnot, ↓reduceIte, neg_mul, one_mul, neg_pos]; exact hneg x hx hxIcc
  let sgn_target : ℝ := σ * (if wantOdd then (-1 : ℝ) ^ (m - 2) else (-1 : ℝ) ^ (m - 1))
  refine ⟨fun j ↦ sgn_target * c₀ j, fun h0 ↦ hc0_ne (funext fun j ↦ ?_), fun i ↦ ?_, ?_⟩
  · have hsgn_ne : sgn_target ≠ 0 := by
      dsimp [sgn_target]; split_ifs <;>
        exact mul_ne_zero (by dsimp [σ]; split_ifs <;> norm_num) (pow_ne_zero _ (by norm_num))
    exact (mul_eq_zero.mp (congrFun h0 j)).resolve_left hsgn_ne
  · have hsum_zero : ∑ j, c₀ j * g j (y i) = 0 := by
      rw [hf_det]
      have hne : (⟨i.1, by omega⟩ : Fin m) ≠ i_last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [i_last] at hv; omega
      have hrow : (A₀.updateRow i_last (fun j ↦ g j (y i))) ⟨i.1, by omega⟩ =
          (A₀.updateRow i_last (fun j ↦ g j (y i))) i_last := by
        rw [Matrix.updateRow_ne hne, Matrix.updateRow_self]; ext j
        simp [A₀, show i.1 < m - 1 from i.isLt]
      exact Matrix.det_zero_of_row_eq hne hrow
    calc ∑ j, (sgn_target * c₀ j) * g j (y i)
        = sgn_target * ∑ j, c₀ j * g j (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hsum_zero, mul_zero]
  · intro t htIcc ht_not hpar
    let S_lt : Finset (Fin (m - 1)) := Finset.univ.filter fun i ↦ y i < t
    let p := S_lt.card
    have hp_le : p ≤ m - 1 := (Finset.card_filter_le _ _).trans (by simp)
    have hlt_lt : ∀ i : Fin (m - 1), i.1 < p ↔ y i < t := fun i ↦ by
      constructor
      · intro hi_lt; by_contra hnot
        have hsub : S_lt ⊆ Finset.Iio i := fun j hj ↦ by
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Iio.mpr (hy.lt_iff_lt.mp (lt_of_lt_of_le hj (not_lt.mp hnot)))
        have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
      · intro hy_lt
        have hsub : insert i (Finset.Iio i) ⊆ S_lt := fun j hj ↦ by
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.mp hj with rfl | hjlt
          · exact hy_lt
          · exact (hy (Finset.mem_Iio.mp hjlt)).trans hy_lt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp), Fin.card_Iio] at hcard; exact hcard
    have hgt_ge : ∀ i : Fin (m - 1), p ≤ i.1 → t < y i := fun i hi ↦
      lt_of_le_of_ne (not_lt.mp ((hlt_lt i).not.mp (by omega))) fun heq ↦ ht_not ⟨i, heq.symm⟩
    let z : Fin m → ℝ := fun i ↦
      if h1 : i.1 < p then y ⟨i.1, by omega⟩ else if h2 : i.1 = p then t else y ⟨i.1 - 1, by omega⟩
    have hz_mono : StrictMono z := fun i₁ i₂ hij ↦ by
      change i₁.1 < i₂.1 at hij
      by_cases h1 : i₁.1 < p <;> by_cases h2 : i₂.1 < p
      · simp only [z, h1, h2, ↓reduceDIte]; exact hy (Fin.lt_def.mpr hij)
      · by_cases h2eq : i₂.1 = p
        · have h2p : ¬ p < p := lt_irrefl p
          simp only [z, h1, h2eq, h2p, ↓reduceDIte]; exact (hlt_lt ⟨i₁.1, by omega⟩).mp h1
        · simp only [z, h1, h2, h2eq, ↓reduceDIte]
          exact hy (Fin.lt_def.mpr (by dsimp; omega))
      · omega
      · by_cases h1eq : i₁.1 = p <;> have h2ne : i₂.1 ≠ p := by omega
        · have h1p : ¬ p < p := lt_irrefl p
          simp only [z, h1eq, h1p, h2, h2ne, ↓reduceDIte]
          exact hgt_ge ⟨i₂.1 - 1, by omega⟩ (by dsimp; omega)
        · simp only [z, h1, h1eq, h2, h2ne, ↓reduceDIte]
          exact hy (Fin.lt_def.mpr (by dsimp; omega))
    have hz_Icc : ∀ i, z i ∈ Set.Icc a b := fun i ↦ by
      by_cases h1 : i.1 < p
      · simp [z, h1, hyIcc]
      · by_cases h2 : i.1 = p <;> simp [z, h1, h2, htIcc, hyIcc]
    let d := m - 1 - p
    let τ : Equiv.Perm (Fin m) := shiftSwap p d (by omega)
    have hmat_perm :
        A₀.updateRow i_last (fun j ↦ g j t) = (collocationMatrix g z).submatrix τ id := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq, collocationMatrix_apply]
      by_cases hi_last : i.1 = m - 1
      · have hp_lt : p < m := by omega
        have hi_eq : i_last = ⟨p + d, by omega⟩ := Fin.ext (by dsimp [i_last]; omega)
        have hτ : τ i_last = ⟨p, hp_lt⟩ := by
          rw [hi_eq]; exact shiftSwap_apply_last p d (by omega)
        rw [show i = i_last from Fin.ext (by dsimp [i_last]; exact hi_last),
          Matrix.updateRow_self]
        have hp1 : ¬ p < p := lt_irrefl p
        simp only [z, hτ, hp1, ↓reduceDIte]
      · have hi_ne : i ≠ i_last := fun h ↦ hi_last (congrArg Fin.val h)
        rw [Matrix.updateRow_ne hi_ne]
        simp only [A₀, Matrix.of_apply, show i.1 < m - 1 by omega, ↓reduceDIte]
        by_cases hip : i.1 < p
        · have hτ : τ i = i := shiftSwap_apply_lt p d (by omega) i hip
          simp [z, hτ, hip]
        · have hτ : τ i = ⟨i.1 + 1, by omega⟩ :=
            shiftSwap_apply_mem p d (by omega) i (by omega) (by omega)
          have h1 : ¬ (i.1 + 1) < p := by omega
          have h2 : i.1 + 1 ≠ p := by omega
          simp only [z, hτ, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    have hdet_rel : ∑ j, c₀ j * g j t = (-1 : ℝ) ^ d * (collocationMatrix g z).det := by
      rw [hf_det, hmat_perm, Matrix.det_permute, shiftSwap_sign]; simp
    have hd_par : (if wantOdd then (-1 : ℝ) ^ (m - 2) else (-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ d := by
      have hp_mod : p % 2 = 1 ↔ wantOdd := hpar
      cases wantOdd
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, Nat.mod_two_ne_one] at hp_mod ⊢
        rcases Nat.even_iff.mpr hp_mod with ⟨k, hk⟩
        rw [neg_one_pow_eq_pow_mod_two (m - 1), neg_one_pow_eq_pow_mod_two d]
        congr 1; omega
      · simp only [↓reduceIte, iff_true] at hp_mod ⊢
        rcases Nat.odd_iff.mpr hp_mod with ⟨k, hk⟩
        rw [neg_one_pow_eq_pow_mod_two (m - 2), neg_one_pow_eq_pow_mod_two d]
        congr 1; omega
    calc ∑ j, (sgn_target * c₀ j) * g j t
        = sgn_target * ∑ j, c₀ j * g j t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = σ * (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * (collocationMatrix g z).det) := by
          rw [hdet_rel]; dsimp [sgn_target]; rw [hd_par]
      _ = ((-1 : ℝ) ^ d) ^ 2 * (σ * (collocationMatrix g z).det) := by ring
      _ = σ * (collocationMatrix g z).det := by
          rw [← pow_mul, mul_comm d 2, pow_mul, neg_one_sq, one_pow, one_mul]
      _ > 0 := hσ_pos z hz_mono hz_Icc

private lemma exists_pad_card_eq_of_nodeIndex_le {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hab : a < b)
    {T : Finset ℝ} (hT : (T : Set ℝ) ⊆ Set.Icc a b) (hidx : nodeIndex a b T ≤ 2 * n - 1) :
    ∃ T' : Finset ℝ, T ⊆ T' ∧ (T' : Set ℝ) ⊆ Set.Icc a b ∧ T'.card = n ∧ (a ∈ T' ∨ b ∈ T') := by
  classical
  by_cases hboth : a ∈ T ∧ b ∈ T
  · have hclosed := nodeIndex_closed_eq hab hT hboth.1 hboth.2
    have h2 : 2 ≤ T.card := by
      have := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hboth.1, Finset.singleton_subset_iff.mpr hboth.2⟩)
      rwa [Finset.card_pair hab.ne] at this
    let I₀ : Finset ℝ := (T.erase a).erase b
    have hI₀_Ioo : (I₀ : Set ℝ) ⊆ Set.Ioo a b := fun x hx ↦ by
      simp only [I₀, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hx
      exact ⟨lt_of_le_of_ne (hT hx.1.1).1 (Ne.symm hx.1.2), lt_of_le_of_ne (hT hx.1.1).2 hx.2⟩
    have hI₀_card : I₀.card = T.card - 2 := by
      have hb_er : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.ne', hboth.2⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem hboth.1]
      omega
    obtain ⟨I', hI₀I', hI'_Ioo, hI'_card⟩ :=
      exists_superset_card_eq_of_subset_Ioo (n - 2) hab hI₀_Ioo (by omega)
    refine ⟨insert a (insert b I'), fun x hx ↦ ?_, fun x hx ↦ ?_, ?_,
      Or.inl (Finset.mem_insert_self _ _)⟩
    · by_cases hxb : x = b
      · exact hxb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · by_cases hxa : x = a
        · exact hxa ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hI₀I' (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩)))
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | rfl | hxI'
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · exact Ioo_subset_Icc_self (hI'_Ioo hxI')
    · have ha_not : a ∉ insert b I' := fun h ↦ by
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact hab.ne heq
        · exact (hI'_Ioo hmem).1.ne' rfl
      have hb_not : b ∉ I' := fun h ↦ (hI'_Ioo h).2.ne rfl
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not, hI'_card]; omega
  · let T₁ : Finset ℝ := if a ∉ T ∧ b ∉ T then insert a T else T
    have hTT₁ : T ⊆ T₁ := by dsimp [T₁]; split_ifs <;> [exact Finset.subset_insert _ _; rfl]
    have hT₁_Icc : (T₁ : Set ℝ) ⊆ Set.Icc a b := by
      dsimp [T₁]; split_ifs
      · intro x hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxT
        · exact ⟨le_rfl, hab.le⟩
        · exact hT hxT
      · exact hT
    have hT₁_end : (a ∈ T₁ ∧ b ∉ T₁) ∨ (b ∈ T₁ ∧ a ∉ T₁) := by
      dsimp [T₁]; split_ifs with h
      · exact Or.inl ⟨Finset.mem_insert_self _ _,
          fun hb ↦ h.2 ((Finset.mem_insert.mp hb).resolve_left hab.ne')⟩
      · push Not at h
        by_cases ha : a ∈ T
        · exact Or.inl ⟨ha, fun hb ↦ hboth ⟨ha, hb⟩⟩
        · exact Or.inr ⟨h ha, ha⟩
    have hidx₁ : nodeIndex a b T₁ ≤ 2 * n - 1 := by
      dsimp [T₁]; split_ifs with h
      · have heven : ¬ Odd (nodeIndex a b T) := by
          rw [nodeIndex_odd_iff hab hT]; simp [h.1, h.2]
        have hle2 : nodeIndex a b T ≤ 2 * n - 2 := by
          by_contra hgt
          have heq : nodeIndex a b T = 2 * n - 1 := by omega
          exact heven (heq ▸ ⟨n - 1, by omega⟩)
        rw [nodeIndex_insert_notMem h.1]; simp [hab.ne]; omega
      · exact hidx
    let e₀ := if a ∈ T₁ then a else b
    have he₀_mem : e₀ ∈ T₁ := by
      dsimp [e₀]
      rcases hT₁_end with ⟨ha, _⟩ | ⟨hb, ha⟩
      · simp [ha]
      · simp [ha, hb]
    let I₀ : Finset ℝ := T₁.erase e₀
    have hI₀_Ioo : (I₀ : Set ℝ) ⊆ Set.Ioo a b := fun x hx ↦ by
      obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
      have hxIcc := hT₁_Icc hxT
      rcases hT₁_end with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hxa : x ≠ a := by simpa [e₀, ha] using hne
        exact ⟨lt_of_le_of_ne hxIcc.1 hxa.symm, lt_of_le_of_ne hxIcc.2 (fun h ↦ hb (h ▸ hxT))⟩
      · have hxb : x ≠ b := by simpa [e₀, ha] using hne
        exact ⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ ha (h.symm ▸ hxT)), lt_of_le_of_ne hxIcc.2 hxb⟩
    have hnode_eq : nodeIndex a b T₁ = 2 * I₀.card + 1 := by
      have hT₁_eq : T₁ = insert e₀ I₀ := (Finset.insert_erase he₀_mem).symm
      rw [hT₁_eq, nodeIndex_insert_notMem (Finset.notMem_erase e₀ T₁)]
      have he₀_w : (if e₀ ∈ Set.Ioo a b then 2 else if e₀ = a ∨ e₀ = b then 1 else 0) = 1 := by
        rcases hT₁_end with ⟨ha, _⟩ | ⟨hb, ha⟩ <;> simp [e₀, ha]
      have hI₀_w : nodeIndex a b I₀ = 2 * I₀.card := by
        rw [nodeIndex_def]
        have h2 : ∀ z ∈ I₀, (if z ∈ Set.Ioo a b then 2 else if z = a ∨ z = b then 1 else 0) = 2 :=
          fun z hz ↦ by simp [hI₀_Ioo hz]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [he₀_w, hI₀_w]; omega
    obtain ⟨I', hI₀I', hI'_Ioo, hI'_card⟩ :=
      exists_superset_card_eq_of_subset_Ioo (n - 1) hab hI₀_Ioo (by omega)
    refine ⟨insert e₀ I', hTT₁.trans fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
    · by_cases hxe : x = e₀
      · exact hxe ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hI₀I' (Finset.mem_erase.mpr ⟨hxe, hx⟩))
    · rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxI'
      · exact hT₁_Icc he₀_mem
      · exact Ioo_subset_Icc_self (hI'_Ioo hxI')
    · have he₀_not : e₀ ∉ I' := fun h ↦ by
        have := hI'_Ioo h
        rcases hT₁_end with ⟨ha, _⟩ | ⟨hb, ha⟩ <;> simp [e₀, ha] at this
      rw [Finset.card_insert_of_notMem he₀_not, hI'_card]; omega
    · rcases hT₁_end with ⟨ha, _⟩ | ⟨hb, ha⟩ <;> [exact Or.inl (by simp [e₀, ha]);
        exact Or.inr (by simp [e₀, ha])]

private lemma perturbed_unit_vanishing_seq {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {T' : Finset ℝ} (hT'_Icc : (T' : Set ℝ) ⊆ Set.Icc a b)
    (hT'_card : T'.card = n) (hT'_end : a ∈ T' ∨ b ∈ T') :
    ∃ (δ₀ : ℝ), 0 < δ₀ ∧ ∃ cseq : ℕ → EuclideanSpace ℝ (Fin (2 * n)),
      (∀ k : ℕ, cseq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) ∧
      (∀ k : ℕ, ∀ z ∈ T', ∑ j, cseq k j * g j z = 0) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc a b, (∀ z ∈ T', δ₀ / ((k : ℝ) + 1) < |t - z|) →
        0 < ∑ j, cseq k j * g j t) := by
  classical
  let P : Finset ℝ := if b ∈ T' then T'.erase b else T'.erase a
  have hP_sub : P ⊆ T' := by dsimp [P]; split_ifs <;> exact Finset.erase_subset _ _
  have hP_card : P.card = n - 1 := by
    dsimp [P]; split_ifs with hb
    · rw [Finset.card_erase_of_mem hb, hT'_card]
    · rw [Finset.card_erase_of_mem (hT'_end.resolve_right hb), hT'_card]
  have hP_lt_b : ∀ z ∈ P, z < b := fun z hz ↦ by
    have hzb : z ≠ b := by
      dsimp [P] at hz; split_ifs at hz with hb
      · exact (Finset.mem_erase.mp hz).1
      · exact fun h ↦ hb (h ▸ (Finset.erase_subset _ _ hz))
    exact lt_of_le_of_ne (hT'_Icc (hP_sub hz)).2 hzb
  let B_pts : Finset ℝ := insert b T'
  let gaps : Finset ℝ := ((B_pts ×ˢ B_pts).filter fun p ↦ p.1 < p.2).image fun p ↦ p.2 - p.1
  let δ₀ : ℝ := if hg_ne : gaps.Nonempty then gaps.min' hg_ne / 2 else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]; split_ifs with hg_ne
    · rw [div_pos_iff_of_pos_right two_pos, Finset.lt_min'_iff]
      intro _ hx; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr (Finset.mem_filter.mp huv).2
    · exact one_pos
  have hδ₀_gap : ∀ u ∈ B_pts, ∀ v ∈ B_pts, u < v → 2 * δ₀ ≤ v - u := fun u hu v hv huv ↦ by
    have hmem : v - u ∈ gaps := Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩
    have hne : gaps.Nonempty := ⟨v - u, hmem⟩
    have hmin := Finset.min'_le gaps _ hmem
    dsimp [δ₀]; simp only [hne, ↓reduceDIte]; linarith
  let ε : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos hδ₀_pos (by positivity)
  have hε_le : ∀ k, ε k ≤ δ₀ := fun k ↦ div_le_self hδ₀_pos.le (by exact_mod_cast Nat.succ_pos k)
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  have hseq_exists : ∀ k : ℕ, ∃ c : EuclideanSpace ℝ (Fin (2 * n)),
      c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 ∧
      (∀ z ∈ T', ∑ j, c j * g j z = 0) ∧
      (∀ t ∈ Set.Icc a b, (∀ z ∈ T', ε k < |t - z|) → 0 < ∑ j, c j * g j t) := by
    intro k
    let Y : Finset ℝ := T' ∪ P.image (· + ε k)
    have hP_disj : Disjoint T' (P.image (· + ε k)) := Finset.disjoint_left.mpr fun z hzT' hzim ↦ by
      obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hzim
      have h2 := hδ₀_gap w (Finset.mem_insert_of_mem (hP_sub hwP)) (w + ε k)
        (Finset.mem_insert_of_mem hzT') (lt_add_of_pos_right w (hε_pos k))
      linarith [hε_le k]
    have hY_card : Y.card = 2 * n - 1 := by
      rw [Finset.card_union_of_disjoint hP_disj,
        Finset.card_image_of_injOn (fun _ _ _ _ h ↦ add_right_cancel h), hT'_card, hP_card]; omega
    have hY_Icc : (Y : Set ℝ) ⊆ Set.Icc a b := fun z hz ↦ by
      simp only [Y, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe] at hz
      rcases hz with hzT' | ⟨w, hwP, rfl⟩
      · exact hT'_Icc hzT'
      · have hwb := hδ₀_gap w (Finset.mem_insert_of_mem (hP_sub hwP)) b
          (Finset.mem_insert_self b T') (hP_lt_b w hwP)
        exact ⟨(hT'_Icc (hP_sub hwP)).1.trans (by linarith [hε_pos k]), by linarith [hε_le k]⟩
    let y : Fin (2 * n - 1) ↪o ℝ := Y.orderEmbOfFin hY_card
    have hyIcc : ∀ i, y i ∈ Set.Icc a b := fun i ↦ hY_Icc (Finset.orderEmbOfFin_mem Y hY_card i)
    let wantOdd : Bool := !(decide (b ∈ T'))
    obtain ⟨c₀, hc₀_ne, hc₀_zero, hc₀_pos⟩ :=
      exists_signed_cofactor_of_strictMono hn hab hg y.strictMono hyIcc wantOdd
    let v₀ : EuclideanSpace ℝ (Fin (2 * n)) := WithLp.toLp 2 c₀
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ hc₀_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
    have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    refine ⟨‖v₀‖⁻¹ • v₀, ?_, fun z hzT' ↦ ?_, fun t htIcc ht_far ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    · have hzY : z ∈ Set.range y := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ hzT'
      obtain ⟨i, rfl⟩ := hzY
      have h0 := hc₀_zero i
      calc ∑ j, (‖v₀‖⁻¹ • v₀) j * g j (y i)
          = ‖v₀‖⁻¹ * ∑ j, c₀ j * g j (y i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, v₀]; ring
        _ = 0 := by rw [h0, mul_zero]
    · have ht_not_T' : t ∉ T' := fun h ↦ by
        have hfar := ht_far t h; simp at hfar; linarith [hε_pos k]
      have ht_not_Y : t ∉ Set.range y := by
        rw [Finset.range_orderEmbOfFin]
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact ht_not_T' h1
        · obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp h2
          have hfar := ht_far w (hP_sub hwP)
          rw [add_sub_cancel_left, abs_of_pos (hε_pos k)] at hfar; exact lt_irrefl _ hfar
      have hpar :
          (Finset.univ.filter fun i : Fin (2 * n - 1) ↦ y i < t).card % 2 = 1 ↔ wantOdd := by
        let S_lt := Y.filter (· < t)
        have hcard_eq :
            (Finset.univ.filter fun i : Fin (2 * n - 1) ↦ y i < t).card = S_lt.card := by
          have himg : S_lt = (Finset.univ.filter fun i : Fin (2 * n - 1) ↦ y i < t).image y := by
            ext u; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨huY, hut⟩
              have hur : u ∈ Set.range y := by rw [Finset.range_orderEmbOfFin]; exact huY
              obtain ⟨i, rfl⟩ := hur; exact ⟨i, hut, rfl⟩
            · rintro ⟨i, hit, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem Y hY_card i, hit⟩
          rw [himg, Finset.card_image_of_injective _ y.injective]
        rw [hcard_eq]
        have hS_split : S_lt = (T'.filter (· < t)) ∪ ((P.image (· + ε k)).filter (· < t)) := by
          ext u; simp only [S_lt, Y, Finset.mem_filter, Finset.mem_union]; tauto
        have hdisj_lt : Disjoint (T'.filter (· < t)) ((P.image (· + ε k)).filter (· < t)) :=
          Finset.disjoint_left.mpr fun u h1 h2 ↦ Finset.disjoint_left.mp hP_disj
            (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        rw [hS_split, Finset.card_union_of_disjoint hdisj_lt]
        have hP_lt_eq : ((P.image (· + ε k)).filter (· < t)).card = (P.filter (· < t)).card := by
          have himg : (P.image (· + ε k)).filter (· < t) = (P.filter (· < t)).image (· + ε k) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨w, hwP, rfl⟩, hwt⟩
              refine ⟨w, ⟨hwP, ?_⟩, rfl⟩
              have hfar := ht_far w (hP_sub hwP)
              rcases lt_or_gt_of_ne (show w ≠ t from fun heq ↦ ht_not_T' (heq ▸ hP_sub hwP)) with
                hwt' | htw
              · exact hwt'
              · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr htw)] at hfar; linarith [hε_pos k]
            · rintro ⟨w, ⟨hwP, hwt⟩, rfl⟩
              have hfar := ht_far w (hP_sub hwP)
              rw [abs_sub_comm, abs_of_neg (sub_neg.mpr hwt), neg_sub] at hfar
              exact ⟨⟨w, hwP, rfl⟩, by linarith⟩
          rw [himg, Finset.card_image_of_injOn fun w₁ _ w₂ _ h ↦ add_right_cancel h]
        rw [hP_lt_eq]
        by_cases hb : b ∈ T'
        · have hTP : T' = insert b (T'.erase b) := (Finset.insert_erase hb).symm
          have hP_eq : P = T'.erase b := by simp [P, hb]
          rw [← hP_eq] at hTP
          have hT'_lt : T'.filter (· < t) = P.filter (· < t) := by
            conv_lhs => rw [hTP]
            rw [Finset.filter_insert, ite_eq_right_iff]
            intro hbt; exfalso; linarith [htIcc.2]
          rw [hT'_lt]; simp [wantOdd, hb]; omega
        · have ha : a ∈ T' := hT'_end.resolve_right hb
          have hTP : T' = insert a (T'.erase a) := (Finset.insert_erase ha).symm
          have hP_eq : P = T'.erase a := by simp [P, hb]
          rw [← hP_eq] at hTP
          have hP_not_a : a ∉ P := by dsimp [P]; simp [hb]
          have hat : a < t := lt_of_le_of_ne htIcc.1 (fun h ↦ ht_not_T' (h.symm ▸ ha))
          have hT'_lt : T'.filter (· < t) = insert a (P.filter (· < t)) := by
            conv_lhs => rw [hTP]
            rw [Finset.filter_insert, ite_eq_left_iff]
            intro hnot; exact (hnot hat).elim
          rw [hT'_lt, Finset.card_insert_of_notMem (fun h ↦ hP_not_a (Finset.mem_filter.mp h).1)]
          simp only [wantOdd, hb, decide_false, Bool.not_false, iff_true]; omega
      have hpos := hc₀_pos t htIcc ht_not_Y hpar
      have hsum_eq : ∑ j, (‖v₀‖⁻¹ • v₀) j * g j t = ‖v₀‖⁻¹ * ∑ j, c₀ j * g j t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, v₀]; ring
      rw [hsum_eq]; exact mul_pos (inv_pos.mpr hnorm_pos) hpos
  exact ⟨fun k ↦ Classical.choose (hseq_exists k),
    fun k ↦ (Classical.choose_spec (hseq_exists k)).1,
    fun k ↦ (Classical.choose_spec (hseq_exists k)).2.1,
    fun k ↦ (Classical.choose_spec (hseq_exists k)).2.2⟩

/-- **Chebyshev index converse**: given any finite set `T ⊆ [a, b]` with weighted node index
`nodeIndex a b T ≤ 2 * n - 1`, there exists a nonzero linear combination `∑ j, c j * g j` that
is nonnegative on `Set.Icc a b` and vanishes on `T`. -/
theorem IsChebyshevSystemOn.exists_nonneg_vanishing_of_nodeIndex_le {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {T : Finset ℝ} (hT : (T : Set ℝ) ⊆ Set.Icc a b) (hidx : nodeIndex a b T ≤ 2 * n - 1) :
    ∃ c : Fin (2 * n) → ℝ, c ≠ 0 ∧
      (∀ t ∈ Set.Icc a b, 0 ≤ ∑ j, c j * g j t) ∧
      (∀ z ∈ T, (∑ j, c j * g j z) = 0) := by
  classical
  obtain ⟨T', hTT', hT'_Icc, hT'_card, hT'_end⟩ :=
    exists_pad_card_eq_of_nodeIndex_le hn hab hT hidx
  obtain ⟨δ₀, hδ₀_pos, cseq, hcseq_mem, hcseq_zero, hcseq_pos⟩ :=
    perturbed_unit_vanishing_seq hn hab hg hT'_Icc hT'_card hT'_end
  obtain ⟨c, hc_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).isSeqCompact hcseq_mem
  refine ⟨c, ?_, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · intro hc0
    have hc_norm : ‖c‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc_mem
    have hc_zero : c = 0 := by ext j; exact congrFun hc0 j
    rw [hc_zero, norm_zero] at hc_norm; linarith
  · by_cases htT' : t ∈ T'
    · have hlim : Tendsto (fun k ↦ ∑ j, cseq (φ k) j * g j t) atTop (𝓝 (∑ j, c j * g j t)) :=
        tendsto_finsetSum _ fun j _ ↦
          ((PiLp.continuous_apply 2 _ j).tendsto c |>.comp hφ_lim).mul_const _
      exact le_of_eq (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun k ↦ (hcseq_zero (φ k) t htT').symm)).symm
    · have hT'_ne : T'.Nonempty := by rcases hT'_end with ha | hb <;> [exact ⟨a, ha⟩; exact ⟨b, hb⟩]
      let dists := T'.image fun z ↦ |t - z|
      let δ_t := dists.min' (hT'_ne.image _)
      have hδ_pos : 0 < δ_t := by
        rw [Finset.lt_min'_iff]
        intro _ hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ htT' (h ▸ hz))
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hδ_pos hδ₀_pos)
      have hev : ∀ k ≥ K, 0 < ∑ j, cseq (φ k) j * g j t := fun k hk ↦ by
        refine hcseq_pos (φ k) t ht fun z hz ↦ ?_
        have hle : δ₀ / ((φ k : ℝ) + 1) ≤ δ₀ / ((k : ℝ) + 1) := div_le_div_of_nonneg_left
          hδ₀_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1)
        have hlt1 : δ₀ / ((k : ℝ) + 1) < δ_t := by
          have h1 : (1 : ℝ) / ((k : ℝ) + 1) < δ_t / δ₀ :=
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK
          calc δ₀ / ((k : ℝ) + 1) = δ₀ * (1 / ((k : ℝ) + 1)) := by ring
            _ < δ₀ * (δ_t / δ₀) := mul_lt_mul_of_pos_left h1 hδ₀_pos
            _ = δ_t := mul_div_cancel₀ _ hδ₀_pos.ne'
        have hle_min : δ_t ≤ |t - z| := Finset.min'_le dists _ (Finset.mem_image_of_mem _ hz)
        exact lt_of_le_of_lt hle (hlt1.trans_le hle_min)
      have hlim : Tendsto (fun k ↦ ∑ j, cseq (φ k) j * g j t) atTop (𝓝 (∑ j, c j * g j t)) :=
        tendsto_finsetSum _ fun j _ ↦
          ((PiLp.continuous_apply 2 _ j).tendsto c |>.comp hφ_lim).mul_const _
      exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨K, fun k hk ↦ (hev k hk).le⟩)
  · have hlim : Tendsto (fun k ↦ ∑ j, cseq (φ k) j * g j z) atTop (𝓝 (∑ j, c j * g j z)) :=
      tendsto_finsetSum _ fun j _ ↦
        ((PiLp.continuous_apply 2 _ j).tendsto c |>.comp hφ_lim).mul_const _
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun k ↦ (hcseq_zero (φ k) z (hTT' hz)).symm)

end IndexTheorems

/-! ### Moment Curve, Moment Vector, and Moment Cone Interiority -/

section MomentCone

/-- The moment curve `t ↦ (g 0 t, ..., g (m - 1) t)` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def momentCurve {m : ℕ} (g : Fin m → ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ g j t

/-- Definitional equality unfolding `momentCurve`. -/
theorem momentCurve_def {m : ℕ} (g : Fin m → ℝ → ℝ) (t : ℝ) :
    momentCurve g t = WithLp.toLp 2 fun j ↦ g j t := rfl

/-- Coordinate evaluation of `momentCurve`. -/
@[simp, grind =]
theorem momentCurve_apply {m : ℕ} (g : Fin m → ℝ → ℝ) (t : ℝ) (j : Fin m) :
    momentCurve g t j = g j t := rfl

/-- The weighted integral moment vector `j ↦ ∫ t in a..b, g j t * ω t` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def weightedMomentVec {m : ℕ} (g : Fin m → ℝ → ℝ) (ω : ℝ → ℝ) (a b : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ ∫ t in a..b, g j t * ω t

/-- Definitional equality unfolding `weightedMomentVec`. -/
theorem weightedMomentVec_def {m : ℕ} (g : Fin m → ℝ → ℝ) (ω : ℝ → ℝ) (a b : ℝ) :
    weightedMomentVec g ω a b = WithLp.toLp 2 fun j ↦ ∫ t in a..b, g j t * ω t := rfl

/-- Coordinate evaluation of `weightedMomentVec`. -/
@[simp, grind =]
theorem weightedMomentVec_apply {m : ℕ} (g : Fin m → ℝ → ℝ) (ω : ℝ → ℝ) (a b : ℝ) (j : Fin m) :
    weightedMomentVec g ω a b j = ∫ t in a..b, g j t * ω t := rfl

/-- The convex moment cone generated by `momentCurve g '' Set.Icc a b` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def momentCone (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b)

/-- Definitional equality unfolding `momentCone`. -/
theorem momentCone_def (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) :
    momentCone a b g = (ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b) :
      Set (EuclideanSpace ℝ (Fin m))) := rfl

/-- `momentCone a b g` is convex over `ℝ`. -/
theorem convex_momentCone (a b : ℝ) {m : ℕ} (g : Fin m → ℝ → ℝ) :
    Convex ℝ (momentCone a b g) :=
  (ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b)).convex

/-- Every point on the moment curve over `Set.Icc a b` belongs to `momentCone a b g`. -/
theorem momentCurve_mem_momentCone {a b : ℝ} {m : ℕ} (g : Fin m → ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : momentCurve g t ∈ momentCone a b g :=
  ConvexCone.subset_hull ⟨t, ht, rfl⟩

/-- Positive conical combinations of moment curve points on `[a, b]` belong to `momentCone`. -/
theorem sum_smul_momentCurve_mem_momentCone {a b : ℝ} {m k : ℕ} (hk : 1 ≤ k)
    (g : Fin m → ℝ → ℝ) {x w : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    (hw : ∀ i, 0 < w i) : (∑ i : Fin k, w i • momentCurve g (x i)) ∈ momentCone a b g := by
  let C := ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b)
  have hmem : ∀ i : Fin k, w i • momentCurve g (x i) ∈ C :=
    fun i ↦ C.smul_mem (hw i) (ConvexCone.subset_hull ⟨x i, hx i, rfl⟩)
  have hsum : ∀ (s : Finset (Fin k)), s.Nonempty → (∑ i ∈ s, w i • momentCurve g (x i)) ∈ C := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert i s hi ih =>
      by_cases hse : s.Nonempty
      · rw [Finset.sum_insert hi]; exact C.add_mem (hmem i) (ih hse)
      · have hse' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
        rw [hse']; simp [hmem i]
  exact hsum Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- For a Chebyshev system on a nondegenerate interval `[a, b]` (`a < b`), the interior of the
moment cone `momentCone a b g` is nonempty. -/
theorem interior_momentCone_nonempty {a b : ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hab : a < b) (hg : IsChebyshevSystemOn a b g) : (interior (momentCone a b g)).Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, ?_⟩
    have huniv : momentCone a b g = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      have hy0 : y = momentCurve g a := Subsingleton.elim _ _
      rw [hy0]
      exact momentCurve_mem_momentCone g ⟨le_rfl, hab.le⟩
    simp [huniv]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨x, hx, hxIoo⟩ := exists_strictMono_Ioo hab m
    have hxIcc : ∀ i, x i ∈ Set.Icc a b := fun i ↦ Ioo_subset_Icc_self (hxIoo i)
    let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ momentCurve g (x i)
    have hv_lin : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : ((collocationMatrix g x)ᵀ).mulVec c = 0 := by
        ext j
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, collocationMatrix_apply,
          v, momentCurve_apply, mul_comm] using congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u j) hc
      have hdet : ((collocationMatrix g x)ᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose]; exact hg.det_ne_zero hx hxIcc
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
    let b_v := Module.Basis.mk hv_lin (by
      have hcard : Fintype.card (Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by simp
      exact (hv_lin.span_eq_top_of_card_eq_finrank hcard).ge)
    let e := b_v.equivFun.toContinuousLinearEquiv
    let box : Set (EuclideanSpace ℝ (Fin m)) :=
      e ⁻¹' (Set.univ.pi fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1)
    have hbox_open : IsOpen box :=
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous
    have hbox_ne : box.Nonempty := ⟨e.symm (fun _ ↦ 1 / 2), by simp [box, Set.mem_pi]; norm_num⟩
    have hbox_sub : box ⊆ momentCone a b g := fun y hy ↦ by
      have hbv : ∀ i, b_v i = v i := fun i ↦ congrFun (Module.Basis.coe_mk hv_lin _) i
      have hy_eq : y = ∑ i : Fin m, (e y i) • v i := by
        have hsum := (b_v.sum_repr y).symm
        simp_rw [hbv] at hsum
        exact hsum
      rw [hy_eq]
      exact sum_smul_momentCurve_mem_momentCone hm g hxIcc fun i ↦ (hy i (Set.mem_univ i)).1
    obtain ⟨y₀, hy₀⟩ := hbox_ne
    exact ⟨y₀, interior_maximal hbox_sub hbox_open hy₀⟩

/-- Any linear combination of moment curve points supported on a finset `T ⊆ [a, b]` with
`nodeIndex a b T ≤ 2 * n - 1` lies outside `interior (momentCone a b g)`. -/
theorem notMem_interior_momentCone_of_nodeIndex_le {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {T : Finset ℝ} (hT : (T : Set ℝ) ⊆ Set.Icc a b) (hidx : nodeIndex a b T ≤ 2 * n - 1)
    {r : ℕ} {x w : Fin r → ℝ} (hx : ∀ k, w k ≠ 0 → x k ∈ T) :
    (∑ k : Fin r, w k • momentCurve g (x k)) ∉ interior (momentCone a b g) := by
  intro hy_int
  obtain ⟨c, hc_ne, hc_nonneg, hc_zero⟩ := hg.exists_nonneg_vanishing_of_nodeIndex_le hn hab hT hidx
  let L : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j, c j * v j
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hL_cone : ∀ v ∈ momentCone a b g, 0 ≤ L v := by
    let C : ConvexCone ℝ (EuclideanSpace ℝ (Fin (2 * n))) :=
      { carrier := {v | 0 ≤ L v}
        smul_mem' := fun r hr v hv ↦ by
          simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul]; exact mul_nonneg hr.le hv
        add_mem' := fun u hu v hv ↦ by
          simp only [Set.mem_ofPred_eq, map_add]; exact add_nonneg hu hv }
    exact fun v hv ↦
      ConvexCone.hull_min (C := C) (by rintro _ ⟨t, ht, rfl⟩; exact hc_nonneg t ht) hv
  have hLy : L (∑ k : Fin r, w k • momentCurve g (x k)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hwk : w k = 0
    · simp [hwk]
    · simp [map_smul, L, momentCurve_apply, hc_zero (x k) (hx k hwk)]
  obtain ⟨t₀, _, ht₀_pos⟩ := exists_pos_in_Ioo hg hc_ne hc_nonneg Subset.rfl hab
  have hmem_nhds : (∑ k : Fin r, w k • momentCurve g (x k)) ∈ interior (momentCone a b g) := hy_int
  rw [mem_interior_iff_mem_nhds] at hmem_nhds
  have htend : Tendsto (fun ε : ℝ ↦ (∑ k : Fin r, w k • momentCurve g (x k)) - ε • momentCurve g t₀)
      (𝓝[>] 0) (𝓝 (∑ k : Fin r, w k • momentCurve g (x k))) := by
    have h0 : (∑ k : Fin r, w k • momentCurve g (x k)) - (0 : ℝ) • momentCurve g t₀ =
        ∑ k : Fin r, w k • momentCurve g (x k) := by simp
    conv_rhs => rw [← h0]
    exact (tendsto_const_nhds.sub
      ((continuous_id.smul continuous_const).tendsto 0)).mono_left nhdsWithin_le_nhds
  have hmem_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑ k : Fin r, w k • momentCurve g (x k)) - ε • momentCurve g t₀ ∈ momentCone a b g :=
    htend hmem_nhds
  obtain ⟨ε, hε_mem, hε_pos⟩ := (hmem_ev.and self_mem_nhdsWithin).exists
  have h0le := hL_cone _ hε_mem
  have hLt₀ : L (momentCurve g t₀) = ∑ j, c j * g j t₀ := by simp [L, momentCurve_apply]
  rw [map_sub, map_smul, smul_eq_mul, hLy, zero_sub, hLt₀] at h0le
  linarith [mul_pos hε_pos ht₀_pos]

/-- Positivity of the weighted integral `∫ t in a..b, f t * ω t` for a continuous nonnegative
function `f` positive at some point of `[a, b]` and an a.e. positive weight `ω` on `(a, b]`. -/
theorem integral_mul_pos_of_continuousOn_nonneg {a b : ℝ} (hab : a < b) {f ω : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hf_pos : ∃ t₀ ∈ Set.Icc a b, f t₀ ≠ 0)
    (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : IntervalIntegrable (fun t ↦ f t * ω t) volume a b) :
    0 < ∫ t in a..b, f t * ω t := by
  rw [intervalIntegral.integral_of_le hab.le]
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t ↦ f t * ω t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω] with t ht hωt
    exact mul_nonneg (hf_nonneg t (Ioc_subset_Icc_self ht)) hωt.le
  rw [integral_pos_iff_support_of_nonneg_ae hae_nonneg hint.1]
  obtain ⟨t₀, ht₀Icc, ht₀_ne⟩ := hf_pos
  have ht₀_pos : 0 < f t₀ := lt_of_le_of_ne (hf_nonneg t₀ ht₀Icc) ht₀_ne.symm
  have hnhds := (hf_cont t₀ ht₀Icc).eventually (Ioi_mem_nhds (half_lt_self ht₀_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let c := max a (t₀ - δ / 2); let d := min b (t₀ + δ / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀Icc.2, hδ_pos]⟩,
      ⟨by linarith [ht₀Icc.1, hδ_pos], by linarith [hδ_pos]⟩⟩
  have hsub_Ioc : Set.Ioo c d ⊆ Set.Ioc a b := fun t ht ↦
    ⟨(le_max_left a _).trans_lt ht.1, ht.2.le.trans (min_le_left b _)⟩
  have hsub_supp :
      ∀ᵐ t ∂volume.restrict (Set.Ioo c d), t ∈ Function.support (fun t ↦ f t * ω t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioc hω] with t ht hωt
    have ht_ball : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right a _).trans_lt ht.1, ht.2.trans_le (min_le_right b _)]
    have hft : f t₀ / 2 < f t := hδ ⟨ht_ball, Ioc_subset_Icc_self (hsub_Ioc ht)⟩
    exact mul_ne_zero (by linarith) hωt.ne'
  have hvol_pos : 0 < (volume.restrict (Set.Ioo c d)) Set.univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  by_contra h0
  have hmeas_cd : (volume.restrict (Set.Ioo c d)) (Function.support fun t ↦ f t * ω t) = 0 := by
    have hle0 : (volume.restrict (Set.Ioo c d)) (Function.support fun t ↦ f t * ω t) ≤ 0 :=
      (Measure.restrict_mono hsub_Ioc le_rfl _).trans_eq (le_antisymm (not_lt.mp h0) bot_le)
    exact le_antisymm hle0 bot_le
  exact hvol_pos.ne' (measure_mono_null (Set.union_compl_self _).superset
    (measure_union_null hmeas_cd (ae_iff.mp hsub_supp)))

/-- For an even-dimensional Chebyshev system on `[a, b]` (`a < b`) and an a.e. positive
integrable weight `ω` on `(a, b]`, the weighted integral moment vector `weightedMomentVec g ω a b`
lies in `interior (momentCone a b g)`. -/
theorem weightedMomentVec_mem_interior_momentCone {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hab : a < b) (hg : IsChebyshevSystemOn a b g)
    {ω : ℝ → ℝ} (hω : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 < ω t)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) volume a b) :
    weightedMomentVec g ω a b ∈ interior (momentCone a b g) := by
  by_contra hnot
  obtain ⟨f, u, hf_ne, hf_cone, hf_pt⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_momentCone a b g) (convex_singleton _) (disjoint_singleton_right.mpr hnot)
    (interior_momentCone_nonempty hab hg) (singleton_nonempty _)
  let L := -f
  have hL_ne : L ≠ 0 := by simpa [L] using hf_ne
  have hL_cone_u : ∀ v ∈ momentCone a b g, -u ≤ L v := fun v hv ↦ by
    simpa [L] using neg_le_neg (hf_cone v hv)
  have hL_pt : L (weightedMomentVec g ω a b) ≤ -u := by simpa [L] using neg_le_neg (hf_pt _ rfl)
  have hL_nonneg : ∀ v ∈ momentCone a b g, 0 ≤ L v := fun v hv ↦ by
    by_contra hneg; push Not at hneg
    let r : ℝ := (|u| + 1) / (-L v)
    have hmem : r • v ∈ momentCone a b g :=
      (ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b)).smul_mem
        (div_pos (by positivity) (neg_pos.mpr hneg)) hv
    have hle := hL_cone_u (r • v) hmem
    rw [map_smul, smul_eq_mul] at hle
    have hprod : r * L v = -(|u| + 1) := by dsimp [r]; have h0 : L v ≠ 0 := hneg.ne; field_simp
    linarith [le_abs_self u]
  have hu_nonpos : -u ≤ 0 := by
    by_contra hpos; push Not at hpos
    let v₀ := momentCurve g a
    have hv₀ : v₀ ∈ momentCone a b g := momentCurve_mem_momentCone g ⟨le_rfl, hab.le⟩
    have hv₀_nn : 0 ≤ L v₀ := hL_nonneg v₀ hv₀
    let r : ℝ := (-u) / (2 * (L v₀ + 1))
    have hr_pos : 0 < r := div_pos hpos (by positivity)
    have hle := hL_cone_u (r • v₀)
      ((ConvexCone.hull ℝ (momentCurve g '' Set.Icc a b)).smul_mem hr_pos hv₀)
    rw [map_smul, smul_eq_mul] at hle
    have hpos1 : L v₀ + 1 ≠ 0 := by positivity
    have hlt : r * L v₀ < -u := calc
      r * L v₀ < r * (L v₀ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hr_pos
      _ = (-u) / 2 := by dsimp [r]; field_simp
      _ < -u := half_lt_self hpos
    linarith
  let c : Fin (2 * n) → ℝ := fun j ↦ L (EuclideanSpace.single j 1)
  have hL_eq : ∀ v : EuclideanSpace ℝ (Fin (2 * n)), L v = ∑ j, c j * v j := fun v ↦ by
    have hv : v = ∑ j : Fin (2 * n), v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hL_ne <| by ext v; rw [hL_eq v, hc0]; simp
  have hf_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ ∑ j, c j * g j t := fun t ht ↦ by
    have h := hL_nonneg (momentCurve g t) (momentCurve_mem_momentCone g ht)
    rwa [hL_eq] at h
  have hf_cont : ContinuousOn (fun t ↦ ∑ j, c j * g j t) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hg.continuousOn j)
  have hf_pos : ∃ t₀ ∈ Set.Icc a b, (∑ j, c j * g j t₀) ≠ 0 := by
    by_contra h0; push Not at h0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp (hg.linearIndependentOn hab) c
      (by ext t; simpa [Finset.sum_apply, smul_eq_mul] using h0 t.1 t.2)))
  have heq : (fun t ↦ (∑ j, c j * g j t) * ω t) = ∑ j, c j • fun t ↦ g j t * ω t := by
    ext t; simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have heq2 : (fun t ↦ (∑ j, c j * g j t) * ω t) = fun t ↦ ∑ j, c j • (g j t * ω t) := by
    ext t; simp only [Finset.sum_mul, smul_eq_mul, mul_assoc]
  have hint_pos := integral_mul_pos_of_continuousOn_nonneg hab hf_cont hf_nonneg hf_pos hω
    (by rw [heq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint j).smul (c j))
  have hint_eq : ∫ t in a..b, (∑ j, c j * g j t) * ω t = L (weightedMomentVec g ω a b) := by
    rw [heq2, intervalIntegral.integral_finsetSum (f := fun j t ↦ c j • (g j t * ω t))
      fun j _ ↦ (hint j).smul (c j), hL_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_smul, smul_eq_mul, weightedMomentVec_apply]
  linarith

end MomentCone

end Quadrature
