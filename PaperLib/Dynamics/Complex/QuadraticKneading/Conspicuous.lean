module

public import PaperLib.Dynamics.Complex.QuadraticKneading.Lavaurs

/-!
# Conspicuousness Order, Width Bounds, Lavaurs' Lemma, and Kneading Overlap

Parts (4)-(6) of the Lavaurs structure theorem (width bound $b - a \le 1 / 3$, wake containment
$\Pi_1(a, b) \subseteq \overline{\mathbb{T}_B}$, major leaf endpoints, and Lavaurs' Lemma), the
finite set `conspicuousFinset`, order-theoretic properties of `IsConspicuous`, the kneading-overlap
lemma (prefix agreement and final-letter flip), and concrete non-vacuity witnesses (Basilica,
Rabbit, Airplane, and period-4 Airplane).

## Main declarations
- Structure theorem (parts (4)-(6)): `PaperLib.Dynamics.lavaursPairingAt_two_eq`,
  `PaperLib.Dynamics.right_le_two_mul_left_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.right_le_left_add_one_div_two_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.sub_lt_one_third_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.sub_le_one_third_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.piOne_subset_closure_wakePieceB_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.majorLeaf_endpoints_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.majorLeaf_pair_of_mem_lavaursPairingAt`,
  `PaperLib.Dynamics.exists_mem_combinatorialArc_period_lt`,
  `PaperLib.Dynamics.conspicuousFinset`, `PaperLib.Dynamics.mem_conspicuousFinset_iff`.
- Conspicuousness order & overlap: `PaperLib.Dynamics.combinatorialArc_total`,
  `PaperLib.Dynamics.IsConspicuous.refl`, `PaperLib.Dynamics.IsConspicuous.trans`,
  `PaperLib.Dynamics.IsConspicuous.antisymm`,
  `PaperLib.Dynamics.lavaursPeriod_lt_of_isConspicuous_of_ne`,
  `PaperLib.Dynamics.angleCodingPlus_eq_of_isConspicuous`,
  `PaperLib.Dynamics.kneadingWord_getElem?_eq_of_isConspicuous`,
  `PaperLib.Dynamics.discardedKneadingWord_isPrefix_of_isConspicuous`,
  `PaperLib.Dynamics.angleCodingPlus_flip_of_isConspicuous`,
  `PaperLib.Dynamics.kneadingWord_flip_of_isConspicuous`.
- Concrete examples: `PaperLib.Dynamics.basilica_mem_lavaursPairingAt_two`,
  `PaperLib.Dynamics.kneadingWord_basilica`, `PaperLib.Dynamics.minPeriodAngles_three`,
  `PaperLib.Dynamics.rabbit_mem_lavaursPairingAt_three`,
  `PaperLib.Dynamics.airplane_mem_lavaursPairingAt_three`,
  `PaperLib.Dynamics.not_isConspicuous_rabbit_basilica`,
  `PaperLib.Dynamics.isConspicuous_airplane_four`.

## References
- P. Lavaurs, *Systèmes dynamiques holomorphes : explosion de points périodiques paraboliques*,
  Thèse, Université Paris-Sud, 1989.
- W. Thurston, *On the Geometry and Dynamics of Iterated Rational Maps*, in *Complex Dynamics*,
  A K Peters/CRC Press, 2009, pp. 3–130 (DOI: 10.1201/b10617-3).
- D. Schleicher, *Internal Addresses of the Mandelbrot Set and Galois Groups of Polynomials*,
  Arnold Math. J. 3 (2016), no. 1, 1–35 (DOI: 10.1007/s40598-016-0042-x).
- J. Milnor and W. P. Thurston, *On iterated maps of the interval*, in *Dynamical Systems
  (College Park, MD, 1986–87)*, Lecture Notes in Math. 1342, Springer, 1988
  (DOI: 10.1007/bfb0082847).
-/

public section

namespace PaperLib.Dynamics
open _root_.Dynamics Function Set

/-! ### Width bounds, major leaf endpoints, and Lavaurs' Lemma -/

section WidthMajorLeafAndLavaursLemma
private lemma even_tail_list {α : Type*} {x y : α} {t : List α} (h : Even (x :: y :: t).length) :
    Even t.length := by simpa [Nat.even_add] using h

private lemma not_between_of_even_filter_lt :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → Even l.length → ∀ {t : ℝ},
      Even (l.filter (· < t)).length → ∀ {ab : ℝ × ℝ},
      ab ∈ consecutivePairs l → ¬ (ab.1 < t ∧ t < ab.2)
  | [_], _, hev, _, _, _, _ => by simp at hev
  | a :: b :: rest, hl, hev, t, hflt, ab, hab => by
    simp only [List.pairwise_cons] at hl; have hab_lt := hl.1 b (by simp)
    rcases Finset.mem_insert.mp hab with rfl | hrest
    · rintro ⟨h1, h2⟩
      have hnil : rest.filter (· < t) = [] := List.filter_eq_nil_iff.mpr fun z hz ↦ by
        simp [not_lt.mpr (h2.le.trans (hl.2.1 z hz).le)]
      have hflt' : (a :: b :: rest).filter (· < t) = [a] := by
        simp [decide_eq_true h1, decide_eq_false (not_lt.mpr h2.le), hnil]
      rw [hflt'] at hflt; simp at hflt
    · by_cases hbt : b < t
      · have hflt' : (a :: b :: rest).filter (· < t) = a :: b :: rest.filter (· < t) := by
          simp [decide_eq_true (hab_lt.trans hbt), decide_eq_true hbt]
        exact not_between_of_even_filter_lt hl.2.2 (even_tail_list hev)
          (even_tail_list (hflt' ▸ hflt)) hrest
      · exact fun ⟨h', _⟩ ↦ ((not_lt.mp hbt).trans_lt
          (hl.2.1 ab.1 (mem_consecutivePairs_mem_endpoints hrest).1)).not_gt h'

/-- At period `2`, the Lavaurs pairing consists solely of the Basilica leaf `(1 / 3, 2 / 3)`. -/
theorem lavaursPairingAt_two_eq : lavaursPairingAt 2 = {((1 / 3 : ℝ), (2 / 3 : ℝ))} := by
  have h13 : ((1 / 3 : ℝ), (2 / 3 : ℝ)) ∈ lavaursPairingAt 2 := by
    simpa [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
      smallest_pair_mem_lavaursPairingAt (q := 2) le_rfl
  ext ab; refine ⟨fun hab ↦ ?_, fun hab ↦ (Finset.mem_singleton.mp hab).symm ▸ h13⟩
  have h1 := mem_lavaursPairingAt_left_mem hab; have hlt := mem_lavaursPairingAt_lt hab
  rw [minPeriodAngles_eq_of_two_le le_rfl, Finset.mem_image] at h1; obtain ⟨j, hj, hj_eq⟩ := h1
  have hj_m := Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1
  obtain ⟨_, _, hu⟩ := existsUnique_mem_lavaursPairingAt (mem_lavaursPairingAt_left_mem h13)
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> norm_num at hj_eq
  · rw [Finset.mem_singleton]; exact (hu ab ⟨hab, Or.inl hj_eq⟩).trans (hu _ ⟨h13, Or.inl rfl⟩).symm
  · have h2 := mem_lavaursPairingAt_right_mem hab
    rw [minPeriodAngles_eq_of_two_le le_rfl, Finset.mem_image] at h2; obtain ⟨k, hk, hk_eq⟩ := h2
    have hk_m := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num at hk_eq <;> linarith

private lemma two_pow_sub_one_dvd_mul {r k : ℕ} : (2 ^ r - 1) ∣ (2 ^ (k * r) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, pow_add]
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow; have h1kr : 1 ≤ 2 ^ (k * r) := Nat.one_le_two_pow
    rw [show 2 ^ (k * r) * 2 ^ r - 1 = (2 ^ (k * r) - 1) * 2 ^ r + (2 ^ r - 1) by
      zify [h1kr, h1r, Nat.mul_pos h1kr h1r]; ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))

private lemma two_pow_sub_one_nat_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 ^ m - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

private lemma even_card_Ioo_zero_inv_two_pow_sub_one {p r : ℕ} (hr : 2 ≤ r) (hrp : r ≤ p) :
    Even (Finset.Ioo ⌊((2 : ℝ) ^ p - 1) * 0⌋
      ⌈((2 : ℝ) ^ p - 1) * ((1 : ℝ) / ((2 : ℝ) ^ r - 1))⌉).card := by
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow; have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hpow_r := two_pow_sub_one_pos (by omega : 1 ≤ r)
  have hceil : ∃ m : ℕ, ⌈((2 : ℝ) ^ p - 1) * ((1 : ℝ) / ((2 : ℝ) ^ r - 1))⌉ = 2 * m + 1 := by
    rw [mul_one_div]; obtain ⟨m, hm⟩ := two_pow_sub_one_dvd_mul (r := r) (k := p / r)
    let k := p / r; let s := p % r
    have hps : k * r + s = p := by rw [mul_comm]; exact Nat.div_add_mod p r
    by_cases hs : s = 0
    · have hdiv : 2 ^ p - 1 = m * (2 ^ r - 1) := by rw [← hps, hs, add_zero, hm, mul_comm]
      have hodd_m : Odd m := by
        have hodd_p := Nat.Even.sub_odd h1p (even_two.pow_of_ne_zero (by omega)) odd_one
        rw [hdiv] at hodd_p; exact (Nat.odd_mul.mp hodd_p).1
      obtain ⟨j, rfl⟩ := hodd_m
      have hcast : ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ r - 1) = (((2 * j + 1 : ℕ) : ℤ) : ℝ) := by
        have hc : ((2 ^ p - 1 : ℕ) : ℝ) = (((2 * j + 1) * (2 ^ r - 1) : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        rw [Nat.cast_sub h1p, Nat.cast_mul, Nat.cast_sub h1r] at hc
        push_cast at hc ⊢; rw [div_eq_iff hpow_r.ne']; linarith
      exact ⟨j, by rw [hcast, Int.ceil_intCast]; push_cast; ring⟩
    · have h1s : 1 ≤ 2 ^ s := Nat.one_le_two_pow; have h1kr : 1 ≤ 2 ^ (k * r) := Nat.one_le_two_pow
      have hdecomp : 2 ^ p - 1 = (2 ^ s * m) * (2 ^ r - 1) + (2 ^ s - 1) := by
        rw [← hps, pow_add, ← Nat.sub_add_cancel h1kr, Nat.add_mul, Nat.one_mul,
          Nat.add_sub_assoc h1s, hm]; ring
      obtain ⟨t, ht⟩ := dvd_pow_self 2 hs
      have hde2 : 2 ^ p - 1 = 2 * (t * m) * (2 ^ r - 1) + (2 ^ s - 1) := by
        rw [hdecomp, show 2 ^ s * m = 2 * (t * m) by rw [ht]; ring]
      have hsr : 2 ^ s - 1 < 2 ^ r - 1 :=
        Nat.sub_lt_sub_right h1s (Nat.pow_lt_pow_right (by omega) (Nat.mod_lt p (by omega)))
      have hlo : ((2 * (t * m) : ℕ) : ℝ) < ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ r - 1) := by
        rw [lt_div_iff₀ hpow_r]
        have hc : ((2 * (t * m) * (2 ^ r - 1) : ℕ) : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by rw [hde2]; nlinarith [two_pow_sub_one_nat_pos (by omega : 1 ≤ s)] :
            2 * (t * m) * (2 ^ r - 1) < 2 ^ p - 1)
        rw [Nat.cast_mul, Nat.cast_sub h1r, Nat.cast_sub h1p] at hc; push_cast at hc ⊢; linarith
      have hhi : ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ r - 1) ≤ ((2 * (t * m) + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hpow_r]
        have hc : ((2 ^ p - 1 : ℕ) : ℝ) ≤ (((2 * (t * m) + 1) * (2 ^ r - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by rw [hde2]; nlinarith : 2 ^ p - 1 ≤ (2 * (t * m) + 1) * (2 ^ r - 1))
        rw [Nat.cast_mul, Nat.cast_sub h1r, Nat.cast_sub h1p] at hc; push_cast at hc ⊢; linarith
      refine ⟨t * m, ?_⟩; rw [Int.ceil_eq_iff]; push_cast at hlo hhi ⊢; constructor <;> linarith
  obtain ⟨m, hm⟩ := hceil; rw [mul_zero, Int.floor_zero, hm, Int.card_Ioo]; exact ⟨m, by omega⟩

private lemma even_card_lavaursGap_filter_Ioo_zero {p : ℕ} (hp : 2 ≤ p) (x : ℝ) {xr : ℝ}
    (hlt_sep : ∀ cd ∈ lavaursPairingLt p, cd.2 < xr ∨ xr ≤ cd.1)
    (heven_p : Even ((minPeriodAngles p).filter (· ∈ Ioo 0 xr)).card) :
    Even ((lavaursGap p x).filter (· ∈ Ioo 0 xr)).card := by
  classical
  by_cases henc : ∃ uv ∈ lavaursPairingLt p, uv.1 < x ∧ x < uv.2
  · obtain ⟨uv, huv_lt, hx1, hx2⟩ := henc
    rcases hlt_sep uv huv_lt with hlt_xr | hle_xr
    · have hsub : (lavaursGap p x).filter (· ∈ Ioo 0 xr) = lavaursGap p x := by
        refine Finset.filter_true_of_mem fun y hy ↦ ?_
        have hy_m := (mem_lavaursGap_iff p x y).mp hy
        exact ⟨(mem_minPeriodAngles_iff.mp hy_m.1).2.1.1,
          ((hy_m.2 uv huv_lt).mp ⟨hx1, hx2⟩).2.trans hlt_xr⟩
      rw [hsub]; exact even_card_gap_minPeriodAngles hp x
    · have hemp : (lavaursGap p x).filter (· ∈ Ioo 0 xr) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun y hy hmem ↦ ?_
        have hy_uv := (((mem_lavaursGap_iff p x y).mp hy).2 uv huv_lt).mp ⟨hx1, hx2⟩
        linarith [(mem_Ioo.mp hmem).2, hy_uv.1]
      rw [hemp, Finset.card_empty]; exact Even.zero
  · have hlam : IsLaminar (lavaursPairingLt p : Set (ℝ × ℝ)) := by
      rw [lavaursPairingLt_eq_le_sub_one]; exact isLaminar_lavaursPairingLe (p - 1)
    have hlt_lt : ∀ cd ∈ lavaursPairingLt p, cd.1 < cd.2 := fun cd hcd ↦ by
      obtain ⟨r, _, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd
      exact mem_lavaursPairingAt_lt hcdr
    let inside := (lavaursPairingLt p).filter fun cd ↦ 0 < cd.1 ∧ cd.2 < 1
    let maxInside :=
      inside.filter fun cd ↦ ∀ xy ∈ inside, xy ≠ cd → ¬ (xy.1 < cd.1 ∧ cd.2 < xy.2)
    obtain ⟨hmax_ex, hmax_disj⟩ := maxInside_exists_and_disjoint hlam hlt_lt (u₀ := 0) (v₀ := 1)
    let maxInside_lt := maxInside.filter fun cd ↦ cd.2 < xr
    have hsplit : (minPeriodAngles p).filter (· ∈ Ioo 0 xr) =
        (lavaursGap p x).filter (· ∈ Ioo 0 xr) ∪
          maxInside_lt.biUnion fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        mem_lavaursGap_iff]
      constructor
      · rintro ⟨hyp, hy0⟩
        by_cases hygap : ∀ cd ∈ lavaursPairingLt p,
            (cd.1 < x ∧ x < cd.2) ↔ (cd.1 < y ∧ y < cd.2)
        · exact Or.inl ⟨⟨hyp, hygap⟩, hy0⟩
        · obtain ⟨cd, hcd_lt, hdiff⟩ := exists_sep_of_not_mem_lavaursGap hyp fun h ↦
            hygap ((mem_lavaursGap_iff p x y).mp h).2
          have hycd : cd.1 < y ∧ y < cd.2 :=
            by_contra fun hn ↦ hdiff ⟨fun hx ↦ absurd ⟨cd, hcd_lt, hx⟩ henc,
              fun hy ↦ absurd hy hn⟩
          have hcd_in : cd ∈ inside := by
            obtain ⟨r, _, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd_lt
            have hbd := mem_lavaursPairingAt_bounds hcdr
            exact Finset.mem_filter.mpr ⟨hcd_lt, hbd.1, hbd.2.2⟩
          obtain ⟨uv, huv_max, huv1, huv2⟩ := hmax_ex cd hcd_in
          have huv_lt : uv ∈ lavaursPairingLt p :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp huv_max).1).1
          have huv2_xr : uv.2 < xr := (hlt_sep uv huv_lt).resolve_right fun hxr ↦
            by linarith [hy0.2, huv1.trans_lt hycd.1]
          exact Or.inr ⟨uv, Finset.mem_filter.mpr ⟨huv_max, huv2_xr⟩,
            hyp, huv1.trans_lt hycd.1, hycd.2.trans_le huv2⟩
      · rintro (⟨⟨hyp, _⟩, hy0⟩ | ⟨cd, hcd_m, hyp, hycd⟩)
        · exact ⟨hyp, hy0⟩
        · have hcd_lt : cd ∈ lavaursPairingLt p :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hcd_m).1).1).1
          obtain ⟨r, _, hcdr⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd_lt
          exact ⟨hyp, (mem_lavaursPairingAt_bounds hcdr).1.trans hycd.1,
            hycd.2.trans (Finset.mem_filter.mp hcd_m).2⟩
    have hdisj_union : Disjoint ((lavaursGap p x).filter (· ∈ Ioo 0 xr))
        (maxInside_lt.biUnion fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2)) := by
      rw [Finset.disjoint_left]; intro y hy_gap hy_bi
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_lavaursGap_iff] at hy_gap hy_bi
      obtain ⟨cd, hcd_m, _, hycd⟩ := hy_bi
      have hcd_lt : cd ∈ lavaursPairingLt p :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hcd_m).1).1).1
      have hxcd := (hy_gap.1.2 cd hcd_lt).mpr hycd
      exact absurd ⟨cd, hcd_lt, hxcd⟩ henc
    have hdisj_bi : (maxInside_lt : Set (ℝ × ℝ)).PairwiseDisjoint
        (fun cd ↦ (minPeriodAngles p).filter (· ∈ Ioo cd.1 cd.2)) := by
      intro cd₁ h₁ cd₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂
      exact disjoint_left.mp
        (hmax_disj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
        (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
    rw [hsplit, Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hdisj_bi] at heven_p
    refine (Nat.even_add.mp heven_p).mpr (Finset.even_sum _ fun cd hcd ↦
      even_card_minPeriodAngles_inter_Ioo_of_lt hp (Or.inr ?_))
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1).1).1

private lemma not_between_inv_two_pow_sub_one : ∀ p r, 2 ≤ r → r < p → ∀ ab ∈ lavaursPairingAt p,
    ¬ (ab.1 < (1 : ℝ) / ((2 : ℝ) ^ r - 1) ∧ (1 : ℝ) / ((2 : ℝ) ^ r - 1) < ab.2) := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    classical
    intro r hr hrp ab hab; have hp : 2 ≤ p := by omega
    let xr : ℝ := (1 : ℝ) / ((2 : ℝ) ^ r - 1)
    have hxr_lt1 : xr < 1 := by
      rw [div_lt_one (two_pow_sub_one_pos (by omega))]
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.pow_le_pow_right (by omega) hr
      linarith
    have hlt_sep : ∀ cd ∈ lavaursPairingLt p, cd.2 < xr ∨ xr ≤ cd.1 := fun cd hcd ↦ by
      obtain ⟨q, hq, hcdq⟩ := (mem_lavaursPairingLt_iff p cd).mp hcd; rw [Finset.mem_Ico] at hq
      rcases lt_trichotomy q r with hqr | rfl | hrq
      · refine Or.inr (le_trans ?_ (inv_two_pow_sub_one_le_of_mem_minPeriodAngles hq.1
          (mem_lavaursPairingAt_left_mem hcdq)))
        exact div_le_div_of_nonneg_left zero_le_one (two_pow_sub_one_pos (by omega))
          (sub_le_sub_right (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hqr.le) 1)
      · by_cases heq : cd = (xr, 2 * xr); · subst heq; exact Or.inr le_rfl
        have hpair : (xr, 2 * xr) ∈ lavaursPairingAt q := by
          dsimp only [xr]; rw [mul_one_div]; exact smallest_pair_mem_lavaursPairingAt hr
        have hne_end := (isUnlinkedPair_iff_lt (mem_lavaursPairingAt_lt hcdq).le
          (mem_lavaursPairingAt_lt hpair).le).mp (isLaminar_lavaursPairingLe q
            cd ((mem_lavaursPairingLe_iff q cd).mpr ⟨q, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, hcdq⟩)
            (xr, 2 * xr) ((mem_lavaursPairingLe_iff q _).mpr
              ⟨q, Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, hpair⟩) heq)
        rcases hne_end with (h | h) | h | h
        · exact Or.inl h
        · exact Or.inr (by linarith [mem_lavaursPairingAt_lt hpair])
        · exact Or.inr h.1.le
        · exfalso; linarith [inv_two_pow_sub_one_le_of_mem_minPeriodAngles hr
            (mem_lavaursPairingAt_left_mem hcdq)]
      · have hnot := ih q hq.2 r hr hrq cd hcdq
        have hne2 : cd.2 ≠ xr := fun h ↦
          Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : q ≠ r))
            (mem_lavaursPairingAt_right_mem hcdq) (h ▸ inv_two_pow_sub_one_mem_minPeriodAngles hr)
        rcases lt_or_ge cd.2 xr with h2 | h2; · exact Or.inl h2
        rcases lt_or_ge cd.1 xr with h1 | h1
        exacts [absurd ⟨h1, lt_of_le_of_ne h2 hne2.symm⟩ hnot, Or.inr h1]
    have heven_p : Even ((minPeriodAngles p).filter (· ∈ Ioo 0 xr)).card := by
      have htot := even_card_Ioo_zero_inv_two_pow_sub_one hr hrp.le
      rw [card_Ioo_floor_ceil_eq_sum_minPeriodAngles (by omega) le_rfl hxr_lt1.le] at htot
      refine even_sum_sub_self hp _ htot fun q _ hqp ↦ ?_
      by_cases hq2 : q < 2; · simp [minPeriodAngles_lt_two_empty hq2]
      refine even_card_filter_of_partition
        (fun _ hx ↦ existsUnique_mem_lavaursPairingAt hx)
        (fun _ huv ↦ mem_lavaursPairingAt_lt huv)
        (fun _ huv ↦ ⟨mem_lavaursPairingAt_left_mem huv, mem_lavaursPairingAt_right_mem huv⟩)
        fun uv huv ↦ ?_
      have hsep := hlt_sep uv ((mem_lavaursPairingLt_iff p uv).mpr
        ⟨q, Finset.mem_Ico.mpr ⟨not_lt.mp hq2, hqp⟩, huv⟩)
      have h0u := (mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem huv)).2.1.1
      have huv_lt := mem_lavaursPairingAt_lt huv
      rcases hsep with h | h
      · exact ⟨fun _ ↦ ⟨h0u.trans huv_lt, h⟩, fun _ ↦ ⟨h0u, huv_lt.trans h⟩⟩
      · exact ⟨fun hm ↦ by linarith [hm.2], fun hm ↦ by linarith [hm.2]⟩
    rw [lavaursPairingAt_eq_of_two_le hp, Finset.mem_biUnion] at hab; obtain ⟨x, _, habx⟩ := hab
    have hgap_even := even_card_lavaursGap_filter_Ioo_zero hp x hlt_sep heven_p
    have hflt_len : (((lavaursGap p x).sort (· ≤ ·)).filter (· < xr)).length =
        ((lavaursGap p x).filter (· ∈ Ioo 0 xr)).card := by
      conv_rhs => rw [← Finset.length_sort (· ≤ ·)]
      refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup
        ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr fun z ↦ ?_)
      simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, Finset.mem_filter, mem_Ioo]
      exact ⟨fun ⟨hz, hzx⟩ ↦
          ⟨hz, (mem_minPeriodAngles_iff.mp ((mem_lavaursGap_iff p x z).mp hz).1).2.1.1, hzx⟩,
        fun ⟨hz, _, hzx⟩ ↦ ⟨hz, hzx⟩⟩
    exact not_between_of_even_filter_lt (pairwise_lt_sort _)
      (by rw [Finset.length_sort]; exact even_card_gap_minPeriodAngles hp x)
      (by rw [hflt_len]; exact hgap_even) habx

/-- Every $(a, b) \in L_p$ satisfies $b \le 2 a$. -/
theorem right_le_two_mul_left_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) : b ≤ 2 * a := by
  have hbd := mem_lavaursPairingAt_bounds hab
  have hp : 2 ≤ p := by by_contra hlt; simp [lavaursPairingAt_lt_two_empty (not_le.mp hlt)] at hab
  by_cases hp3 : p = 2
  · subst hp3; rw [lavaursPairingAt_two_eq, Finset.mem_singleton] at hab
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; norm_num
  have hp3' : 3 ≤ p := by omega
  by_cases hb13 : 1 / 3 ≤ b
  · have hnot13 := not_between_inv_two_pow_sub_one p 2 le_rfl hp3' (a, b) hab
    have hd2 := Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : p ≠ 2))
    have hne13 : a ≠ 1 / 3 := fun h ↦ hd2 (mem_lavaursPairingAt_left_mem hab)
      (by simpa [h, show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
        inv_two_pow_sub_one_mem_minPeriodAngles (p := 2) le_rfl)
    have hne13' : b ≠ 1 / 3 := fun h ↦ hd2 (mem_lavaursPairingAt_right_mem hab)
      (by simpa [h, show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
        inv_two_pow_sub_one_mem_minPeriodAngles (p := 2) le_rfl)
    have h13a : 1 / 3 < a := lt_of_le_of_ne (not_lt.mp fun h ↦ hnot13
      ⟨by simpa [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using h,
        by simpa [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
          lt_of_le_of_ne hb13 hne13'.symm⟩) hne13.symm
    have hnot23 := not_between_inv_two_pow_sub_one p 2 le_rfl hp3' (1 - b, 1 - a)
      ((reflect_mem_lavaursPairingAt_iff p a b).mp hab)
    have hne23' : b ≠ 2 / 3 := fun h ↦ hd2 (mem_lavaursPairingAt_right_mem hab)
      (by simpa [h, show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
        two_div_two_pow_sub_one_mem_minPeriodAngles (p := 2) le_rfl)
    rcases lt_or_ge b (2 / 3) with hb23 | hb23; · linarith
    rcases lt_or_ge a (2 / 3) with ha23 | ha23
    · exfalso; apply hnot23; rw [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num]
      exact ⟨by linarith [lt_of_le_of_ne hb23 hne23'.symm], by linarith⟩
    · linarith
  have hb : b < 1 / 3 := not_le.mp hb13
  let x : ℕ → ℝ := fun q ↦ (1 : ℝ) / ((2 : ℝ) ^ q - 1)
  by_cases hbp : b < x (p - 1)
  · have honly : ∀ θ ∈ minPeriodAngles p, θ < x (p - 1) → θ = x p ∨ θ = 2 * x p := fun θ hθ hlt ↦ by
      rw [minPeriodAngles_eq_of_two_le hp, Finset.mem_image] at hθ; obtain ⟨j, hj, rfl⟩ := hθ
      have hj0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj).1).1
      have hj3 : j < 3 := by
        by_contra hj3'; have h3j : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
        have hpowp := two_pow_sub_one_pos (by omega : 1 ≤ p)
        have hpowq := two_pow_sub_one_pos (by omega : 1 ≤ p - 1)
        dsimp only [x] at hlt; rw [div_lt_div_iff₀ hpowp hpowq, one_mul] at hlt
        have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ p - 1)
        nlinarith
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> [left; right] <;>
        dsimp only [x] <;> ring
    rcases honly a (mem_lavaursPairingAt_left_mem hab) (hbd.2.1.trans hbp) with rfl | rfl <;>
      rcases honly b (mem_lavaursPairingAt_right_mem hab) hbp with rfl | rfl <;>
      linarith [div_pos one_pos (two_pow_sub_one_pos (by omega : 1 ≤ p))]
  · have hxbp : x (p - 1) < b := lt_of_le_of_ne (not_lt.mp hbp) fun heq ↦
      Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : p ≠ p - 1))
        (mem_lavaursPairingAt_right_mem hab)
        (heq ▸ inv_two_pow_sub_one_mem_minPeriodAngles (by omega))
    have hp4 : 4 ≤ p := by
      by_contra hlt; have hp3'' : p = 3 := by omega
      rw [hp3''] at hxbp; dsimp only [x] at hxbp; norm_num at hxbp; linarith
    let S := (Finset.Ico 2 (p - 1)).filter fun q ↦ x (q + 1) < b
    have hSne : S.Nonempty := ⟨p - 2, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [show p - 2 + 1 = p - 1 by omega]⟩⟩
    let q := S.min' hSne; have hq_mem := Finset.min'_mem S hSne
    have hq_ico := (Finset.mem_filter.mp hq_mem).1; rw [Finset.mem_Ico] at hq_ico
    have hq_lo : x (q + 1) < b := (Finset.mem_filter.mp hq_mem).2
    have hq_hi : b < x q := by
      by_cases hq2 : q = 2
      · rw [hq2]; simpa [x, show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using hb
      · have hnot : q - 1 ∉ S := fun hm ↦ Nat.not_lt_of_ge (Finset.min'_le S (q - 1) hm) (by omega)
        rw [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
        have hle := not_lt.mp (hnot ⟨by omega, by omega⟩); rw [show q - 1 + 1 = q by omega] at hle
        exact lt_of_le_of_ne hle fun heq ↦
          Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : p ≠ q))
            (mem_lavaursPairingAt_right_mem hab)
            (heq ▸ inv_two_pow_sub_one_mem_minPeriodAngles hq_ico.1)
    have hnot_bet := not_between_inv_two_pow_sub_one p (q + 1) (by omega) (by omega) (a, b) hab
    have hne_xq1 : a ≠ x (q + 1) := fun h ↦
      Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : p ≠ q + 1))
        (mem_lavaursPairingAt_left_mem hab) (h ▸ inv_two_pow_sub_one_mem_minPeriodAngles (by omega))
    have hxa : x (q + 1) < a := lt_of_le_of_ne (not_lt.mp fun h ↦ hnot_bet ⟨h, hq_lo⟩) hne_xq1.symm
    have hpair : (x (q + 1), 2 * x (q + 1)) ∈ lavaursPairingAt (q + 1) := by
      dsimp only [x]; rw [mul_one_div]
      exact smallest_pair_mem_lavaursPairingAt (q := q + 1) (by omega)
    have hun := (isUnlinkedPair_iff_lt hbd.2.1.le (mem_lavaursPairingAt_lt hpair).le).mp
      (isLaminar_lavaursPairingLe p (a, b)
        ((mem_lavaursPairingLe_iff p _).mpr ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩, hab⟩)
        (x (q + 1), 2 * x (q + 1)) ((mem_lavaursPairingLe_iff p _).mpr
          ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpair⟩)
        fun heq ↦ hne_xq1 (congr_arg Prod.fst heq))
    rcases hun with (h | h) | h | h
    · linarith
    · have hlt_4 : x q < 4 * x (q + 1) := by
        dsimp only [x]; rw [mul_one_div, div_lt_div_iff₀ (two_pow_sub_one_pos (by omega))
          (two_pow_sub_one_pos (by omega)), one_mul]
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ q + 1)
        rw [pow_succ'] at *; linarith
      linarith
    · linarith
    · linarith

/-- Every $(a, b) \in L_p$ satisfies $b \le (a + 1) / 2$. -/
theorem right_le_left_add_one_div_two_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) : b ≤ (a + 1) / 2 := by
  linarith [right_le_two_mul_left_of_mem_lavaursPairingAt
    ((reflect_mem_lavaursPairingAt_iff p a b).mp hab)]

/-- For $p \ge 3$, every $(a, b) \in L_p$ has width strictly less than $1 / 3$. -/
theorem sub_lt_one_third_of_mem_lavaursPairingAt {p : ℕ} (hp : 3 ≤ p) {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) : b - a < 1 / 3 := by
  have h13 : ((1 / 3 : ℝ), (2 / 3 : ℝ)) ∈ lavaursPairingAt 2 := by
    rw [lavaursPairingAt_two_eq, Finset.mem_singleton]
  have hbd := mem_lavaursPairingAt_bounds hab
  have hne : ((1 / 3 : ℝ), (2 / 3 : ℝ)) ≠ (a, b) := fun heq ↦
    Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : 2 ≠ p))
      (mem_lavaursPairingAt_left_mem h13)
      ((congr_arg Prod.fst heq) ▸ mem_lavaursPairingAt_left_mem hab)
  have hun := (isUnlinkedPair_iff_lt (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) hbd.2.1.le).mp
    (isLaminar_lavaursPairingLe p _
      ((mem_lavaursPairingLe_iff p _).mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h13⟩)
      _ ((mem_lavaursPairingLe_iff p _).mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hab⟩) hne)
  rcases hun with (h | h) | h | h
  · linarith [hbd.2.2]
  · linarith [hbd.1]
  · exact absurd ⟨by simpa [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using h.1,
        by simpa [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num] using
          (show (1 / 3 : ℝ) < 2 / 3 by norm_num).trans h.2⟩
      (not_between_inv_two_pow_sub_one p 2 le_rfl hp (a, b) hab)
  · linarith

/-- Width bound: every $(a, b) \in L_p$ satisfies $b - a \le 1 / 3$. -/
theorem sub_le_one_third_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) : b - a ≤ 1 / 3 := by
  by_cases hp3 : 3 ≤ p
  · exact (sub_lt_one_third_of_mem_lavaursPairingAt hp3 hab).le
  · have hp : 2 ≤ p := by by_contra hlt; simp [lavaursPairingAt_lt_two_empty (not_le.mp hlt)] at hab
    have hp2 : p = 2 := by omega
    subst hp2; rw [lavaursPairingAt_two_eq, Finset.mem_singleton] at hab
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; norm_num

/-- Wake containment: every $(a, b) \in L_p$ satisfies $\Pi_1(a, b) \subseteq
\overline{\mathbb{T}_B}$. -/
theorem piOne_subset_closure_wakePieceB_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) : piOne a b ⊆ closure (wakePieceB a b) := by
  have hba : b - a < 1 :=
    lt_of_le_of_lt (sub_le_one_third_of_mem_lavaursPairingAt hab) (by norm_num)
  rw [piOne_def, closure_wakePieceB hba]
  exact circleIcc_mono (by linarith [right_le_two_mul_left_of_mem_lavaursPairingAt hab])
    (right_le_left_add_one_div_two_of_mem_lavaursPairingAt hab)

/-- Major leaf endpoint dichotomy: for $(a, b) \in L_p$, $\sigma^{p-1}$ sends $(a, b)$ either to
$(a / 2, (b + 1) / 2)$ or to $((a + 1) / 2, b / 2)$. -/
theorem majorLeaf_endpoints_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) :
    ((circleMulMap 2)^[p - 1] (a : UnitAddCircle) = ((a / 2 : ℝ) : UnitAddCircle) ∧
      (circleMulMap 2)^[p - 1] (b : UnitAddCircle) = (((b + 1) / 2 : ℝ) : UnitAddCircle)) ∨
    ((circleMulMap 2)^[p - 1] (a : UnitAddCircle) = (((a + 1) / 2 : ℝ) : UnitAddCircle) ∧
      (circleMulMap 2)^[p - 1] (b : UnitAddCircle) = ((b / 2 : ℝ) : UnitAddCircle)) := by
  have haS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_left_mem hab)
  have hbS := mem_minPeriodAngles_iff.mp (mem_lavaursPairingAt_right_mem hab)
  have hp : 1 ≤ p := by omega
  have hpre : ∀ θ : ℝ, (circleMulMap 2)^[p] (θ : UnitAddCircle) = (θ : UnitAddCircle) →
      (circleMulMap 2)^[p - 1] (θ : UnitAddCircle) = ((θ / 2 : ℝ) : UnitAddCircle) ∨
        (circleMulMap 2)^[p - 1] (θ : UnitAddCircle) = (((θ + 1) / 2 : ℝ) : UnitAddCircle) :=
    fun θ hθ ↦ by
      rwa [← openStep_eq_circ_iff, openStep_eq_circ_iff_circleMulMap,
        ← Function.iterate_succ_apply' (circleMulMap 2), Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hkeq := congr_fun (angleCodingPlus_eq_angleCodingMinus_of_mem_lavaursPairingAt hab) (p - 1)
  simp only [angleCodingPlus_apply, angleCodingMinus_apply] at hkeq
  rcases hpre a haS.2.2.1 with ha | ha <;> rcases hpre b hbS.2.2.1 with hb | hb
  · exfalso; rw [ha, hb, plusStep_half, minusStep_half] at hkeq; exact absurd hkeq (by decide)
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exfalso; rw [ha, hb, plusStep_half_add_one, minusStep_half_add_one] at hkeq
    exact absurd hkeq (by decide)

/-- Major leaf pair identity: $\sigma^{p-1}(\{a, b\})$ equals either $\{a/2, (b+1)/2\}$ or
$\{(a+1)/2, b/2\}$. -/
theorem majorLeaf_pair_of_mem_lavaursPairingAt {p : ℕ} {a b : ℝ}
    (hab : (a, b) ∈ lavaursPairingAt p) :
    ({(circleMulMap 2)^[p - 1] (a : UnitAddCircle),
        (circleMulMap 2)^[p - 1] (b : UnitAddCircle)} : Set UnitAddCircle) =
      {((a / 2 : ℝ) : UnitAddCircle), (((b + 1) / 2 : ℝ) : UnitAddCircle)} ∨
    ({(circleMulMap 2)^[p - 1] (a : UnitAddCircle),
        (circleMulMap 2)^[p - 1] (b : UnitAddCircle)} : Set UnitAddCircle) =
      {(((a + 1) / 2 : ℝ) : UnitAddCircle), ((b / 2 : ℝ) : UnitAddCircle)} := by
  rcases majorLeaf_endpoints_of_mem_lavaursPairingAt hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [left; right] <;> rw [h1, h2]

/-- Lavaurs' Lemma: distinct leaves of equal period with $H' \succ H$ are separated by a leaf
$H'' \in [H, H']$ of strictly smaller period. -/
theorem exists_mem_combinatorialArc_period_lt {H H' : ℝ × ℝ}
    (hH : H ∈ lavaursPairing) (hH' : H' ∈ lavaursPairing) (hne : H ≠ H')
    (hle : WakeLe H H') (hper : lavaursPeriod H = lavaursPeriod H') :
    ∃ H'' ∈ combinatorialArc H H', lavaursPeriod H'' < lavaursPeriod H := by
  set q := lavaursPeriod H
  have hHq : H ∈ lavaursPairingAt q := mem_lavaursPairingAt_lavaursPeriod hH
  have hH'q : H' ∈ lavaursPairingAt q := hper ▸ mem_lavaursPairingAt_lavaursPeriod hH'
  have hq2 : 2 ≤ q := two_le_lavaursPeriod hH
  have hH_lt := mem_lavaursPairingAt_lt hHq; have hH'_lt := mem_lavaursPairingAt_lt hH'q
  have hdisj_end := disj_endpoints_of_mem_lavaursPairingAt hHq hH'q (fun _ ↦ hne)
  have hstrict : H.1 < H'.1 ∧ H'.1 < H'.2 ∧ H'.2 < H.2 := by
    have he := (wakeLe_iff_endpoints hH'_lt.le).mp hle
    exact ⟨lt_of_le_of_ne he.1 hdisj_end.1, hH'_lt, lt_of_le_of_ne he.2 hdisj_end.2.2.2.symm⟩
  have hHq_bi : H ∈ (minPeriodAngles q).biUnion
      fun x ↦ consecutivePairs ((lavaursGap q x).sort (· ≤ ·)) := by
    rwa [← lavaursPairingAt_eq_of_two_le hq2]
  obtain ⟨x, _, hHx⟩ := Finset.mem_biUnion.mp hHq_bi
  have hH1_mem := (Finset.mem_sort (r := (· ≤ ·))).mp (mem_consecutivePairs_mem_endpoints hHx).1
  have hH'1_not : H'.1 ∉ lavaursGap q H.1 := fun hm ↦ by
    rw [← lavaursGap_eq_iff_mem hH1_mem] at hHx
    exact no_between_of_mem_consecutivePairs (pairwise_lt_sort _) hHx H'.1
      ((Finset.mem_sort (r := (· ≤ ·))).mpr hm) ⟨hstrict.1, hstrict.2.1.trans hstrict.2.2⟩
  obtain ⟨cd, hcd_lt, hdiff⟩ :=
    exists_sep_of_not_mem_lavaursGap (mem_lavaursPairingAt_left_mem hH'q) hH'1_not
  obtain ⟨r, hr, hcdr⟩ := (mem_lavaursPairingLt_iff q cd).mp hcd_lt; rw [Finset.mem_Ico] at hr
  have hcd_mem : cd ∈ lavaursPairing := (mem_lavaursPairing_iff cd).mpr ⟨r, hr.1, hcdr⟩
  have hcd_lt' := mem_lavaursPairingAt_lt hcdr
  have hne_cd_H : cd ≠ H := by
    rintro rfl; exact Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : q ≠ r))
      (mem_lavaursPairingAt_left_mem hHq) (mem_lavaursPairingAt_left_mem hcdr)
  have hne_cd_H' : cd ≠ H' := by
    rintro rfl; exact Finset.disjoint_left.mp (pairwiseDisjoint_minPeriodAngles (by omega : q ≠ r))
      (mem_lavaursPairingAt_left_mem hH'q) (mem_lavaursPairingAt_left_mem hcdr)
  have hun_H := (isUnlinkedPair_iff_lt hcd_lt'.le hH_lt.le).mp
    (isLaminar_lavaursPairing cd hcd_mem H hH hne_cd_H)
  have hun_H' := (isUnlinkedPair_iff_lt hcd_lt'.le hH'_lt.le).mp
    (isLaminar_lavaursPairing cd hcd_mem H' hH' hne_cd_H')
  have hcd_H : WakeLe H cd := (wakeLe_iff_endpoints hcd_lt'.le).mpr <| by
    rcases hun_H with (h | h) | h | h
    · exfalso; apply hdiff; constructor <;> intro hm <;>
        linarith [hm.1, hm.2, hstrict.1, hstrict.2.1, hstrict.2.2]
    · exfalso; apply hdiff; constructor <;> intro hm <;>
        linarith [hm.1, hm.2, hstrict.1, hstrict.2.1, hstrict.2.2]
    · exact ⟨h.1.le, h.2.le⟩
    · exfalso; apply hdiff; constructor <;> intro _
      · exact ⟨h.1.trans hstrict.1, (hstrict.2.1.trans hstrict.2.2).trans h.2⟩
      · exact ⟨h.1, hH_lt.trans h.2⟩
  have hH'1_in : cd.1 < H'.1 ∧ H'.1 < cd.2 := by
    by_contra hn; apply hdiff; constructor <;> intro hm
    · exact absurd hm.1 (not_lt.mpr ((wakeLe_iff_endpoints hcd_lt'.le).mp hcd_H).1)
    · exact absurd hm hn
  have hcd_H' : WakeLe cd H' := (wakeLe_iff_endpoints hH'_lt.le).mpr <| by
    rcases hun_H' with (h | h) | h | h
    · exfalso; linarith [hH'1_in.1, hH'1_in.2]
    · exfalso; linarith [hH'1_in.1, hH'1_in.2]
    · exfalso; linarith [hH'1_in.1, hH'1_in.2, ((wakeLe_iff_endpoints hcd_lt'.le).mp hcd_H).1,
        hstrict.1]
    · exact ⟨h.1.le, h.2.le⟩
  refine ⟨cd, ⟨hcd_mem, hcd_H, hcd_H'⟩, ?_⟩
  rw [lavaursPeriod_eq_of_mem_lavaursPairingAt hcdr]; exact hr.2

/-- Finite set of leaves conspicuous to $H$. -/
noncomputable def conspicuousFinset (H : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  @Finset.filter _ (fun H' ↦ IsConspicuous H' H)
    (fun H' ↦ Classical.propDecidable (IsConspicuous H' H)) (lavaursPairingLe (lavaursPeriod H))

lemma conspicuousFinset_def (H : ℝ × ℝ) : conspicuousFinset H =
    @Finset.filter _ (fun H' ↦ IsConspicuous H' H)
      (fun H' ↦ Classical.propDecidable (IsConspicuous H' H))
      (lavaursPairingLe (lavaursPeriod H)) := by rfl

@[simp, grind =] theorem mem_conspicuousFinset_iff {H H' : ℝ × ℝ} :
    H' ∈ conspicuousFinset H ↔ IsConspicuous H' H := by
  simp only [conspicuousFinset_def, Finset.mem_filter, mem_lavaursPairingLe_iff, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hcon ↦ ⟨?_, hcon⟩⟩
  refine ⟨lavaursPeriod H', ⟨two_le_lavaursPeriod hcon.1, ?_⟩,
    mem_lavaursPairingAt_lavaursPeriod hcon.1⟩
  by_cases heq : H' = H; · subst heq; exact le_rfl
  · exact (hcon.2.2.2.1 heq).le
end WidthMajorLeafAndLavaursLemma

/-! ### Conspicuousness order properties and kneading-overlap lemma -/

section ConspicuousnessAndOverlap
/-- Any two leaves on a combinatorial arc `[H, H']` are comparable under `WakeLe`. -/
theorem combinatorialArc_total {H H' H₁ H₂ : ℝ × ℝ} (hH' : H' ∈ lavaursPairing)
    (h₁ : H₁ ∈ combinatorialArc H H') (h₂ : H₂ ∈ combinatorialArc H H') :
    WakeLe H₁ H₂ ∨ WakeLe H₂ H₁ := by
  by_cases heq : H₁ = H₂; · subst heq; exact Or.inl (WakeLe.refl _)
  have h1 := (mem_lavaursPairing_bounds h₁.1).2.1; have h2 := (mem_lavaursPairing_bounds h₂.1).2.1
  have h' := (mem_lavaursPairing_bounds hH').2.1
  rcases (isUnlinkedPair_iff_lt h1.le h2.le).mp
      (isLaminar_lavaursPairing H₁ h₁.1 H₂ h₂.1 heq) with (h | h) | h | h
  · exfalso; have := (wakeLe_iff_endpoints h'.le).mp h₁.2.2
    have := (wakeLe_iff_endpoints h'.le).mp h₂.2.2; linarith
  · exfalso; have := (wakeLe_iff_endpoints h'.le).mp h₁.2.2
    have := (wakeLe_iff_endpoints h'.le).mp h₂.2.2; linarith
  · exact Or.inr ((wakeLe_iff_endpoints h1.le).mpr ⟨h.1.le, h.2.le⟩)
  · exact Or.inl ((wakeLe_iff_endpoints h2.le).mpr ⟨h.1.le, h.2.le⟩)

/-- Reflexivity of `IsConspicuous` on `lavaursPairing`. -/
theorem IsConspicuous.refl {H : ℝ × ℝ} (hH : H ∈ lavaursPairing) : IsConspicuous H H :=
  ⟨hH, hH, WakeLe.refl H, fun h ↦ absurd rfl h, fun H'' hH'' ↦ by
    have hlt := (mem_lavaursPairing_bounds hH).2.1
    have hlt'' := (mem_lavaursPairing_bounds hH''.1).2.1
    rw [WakeLe.antisymm hlt.le hlt''.le hH''.2.1 hH''.2.2]; exact lt_irrefl _⟩

/-- Transitivity of `IsConspicuous`. -/
theorem IsConspicuous.trans {H'' H' H : ℝ × ℝ} (h₁ : IsConspicuous H'' H')
    (h₂ : IsConspicuous H' H) : IsConspicuous H'' H := by
  by_cases heq₁ : H'' = H'; · rwa [heq₁]
  by_cases heq₂ : H' = H; · rwa [← heq₂]
  have hp1 := h₁.2.2.2.1 heq₁; have hp2 := h₂.2.2.2.1 heq₂
  refine ⟨h₁.1, h₂.2.1, h₂.2.2.1.trans h₁.2.2.1, fun _ ↦ hp1.trans hp2, fun H''' hH''' hper ↦ ?_⟩
  rcases combinatorialArc_total h₁.1 hH''' ⟨h₂.1, h₂.2.2.1, h₁.2.2.1⟩ with h | h
  · exact h₂.2.2.2.2 H''' ⟨hH'''.1, hH'''.2.1, h⟩ (hper.trans hp1)
  · exact h₁.2.2.2.2 H''' ⟨hH'''.1, h, hH'''.2.2⟩ hper

/-- Antisymmetry of `IsConspicuous`. -/
theorem IsConspicuous.antisymm {H' H : ℝ × ℝ} (h₁ : IsConspicuous H' H)
    (h₂ : IsConspicuous H H') : H' = H := by
  by_contra hne; exact (h₁.2.2.2.1 hne).asymm (h₂.2.2.2.1 (Ne.symm hne))

/-- Strict period drop along non-equal conspicuous pairs. -/
theorem lavaursPeriod_lt_of_isConspicuous_of_ne {H' H : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) : lavaursPeriod H' < lavaursPeriod H :=
  hcon.2.2.2.1 hne

private lemma overlap_endpoints_and_Ioc_iff {H H' : ℝ × ℝ} (hcon : IsConspicuous H' H)
    (hne : H' ≠ H) : 0 < H.1 ∧ H.1 < H'.1 ∧ H'.1 < H'.2 ∧ H'.2 < H.2 ∧ H.2 < 1 ∧
    ∀ {q : ℕ} {uv : ℝ × ℝ}, 2 ≤ q → q ≤ lavaursPeriod H' → uv ∈ lavaursPairingAt q → uv ≠ H' →
      (uv.1 ∈ Ioc H.1 H'.1 ↔ uv.2 ∈ Ioc H.1 H'.1) := by
  have hp' := hcon.2.2.2.1 hne; have hH_bd := mem_lavaursPairing_bounds hcon.2.1
  have hH'_bd := mem_lavaursPairing_bounds hcon.1
  have hH_at := mem_lavaursPairingAt_lavaursPeriod hcon.2.1
  have hH'_at := mem_lavaursPairingAt_lavaursPeriod hcon.1
  have hdisj := disj_endpoints_of_mem_lavaursPairingAt hH_at hH'_at fun h ↦ absurd h hp'.ne.symm
  have he := (wakeLe_iff_endpoints hH'_bd.2.1.le).mp hcon.2.2.1
  refine ⟨hH_bd.1, lt_of_le_of_ne he.1 hdisj.1, hH'_bd.2.1, lt_of_le_of_ne he.2 hdisj.2.2.2.symm,
    hH_bd.2.2, fun {q} {uv} hq hqp' huv hne_uH' ↦ ?_⟩
  have huv_mem : uv ∈ lavaursPairing := (mem_lavaursPairing_iff uv).mpr ⟨q, hq, huv⟩
  have huv_lt := mem_lavaursPairingAt_lt huv
  have hne_uH : uv ≠ H := fun h ↦ Finset.disjoint_left.mp
    (pairwiseDisjoint_minPeriodAngles (by omega : q ≠ lavaursPeriod H))
    (mem_lavaursPairingAt_left_mem huv) (congrArg Prod.fst h ▸ mem_lavaursPairingAt_left_mem hH_at)
  have hdisj_uH' := disj_endpoints_of_mem_lavaursPairingAt huv hH'_at fun _ ↦ hne_uH'
  have hun_H := (isUnlinkedPair_iff_lt huv_lt.le hH_bd.2.1.le).mp
    (isLaminar_lavaursPairing uv huv_mem H hcon.2.1 hne_uH)
  have hun_H' := (isUnlinkedPair_iff_lt huv_lt.le hH'_bd.2.1.le).mp
    (isLaminar_lavaursPairing uv huv_mem H' hcon.1 hne_uH')
  simp only [mem_Ioc]; constructor <;> intro hm
  · have h1 : uv.1 < H'.1 := lt_of_le_of_ne hm.2 hdisj_uH'.1
    rcases hun_H' with (h2 | h2) | h2 | h2
    · exact ⟨hm.1.trans huv_lt, h2.le⟩
    · exfalso; linarith [h1, hH'_bd.2.1]
    · exfalso; linarith [h1]
    · have hH_sub : WakeLe H uv := (wakeLe_iff_endpoints huv_lt.le).mpr <| by
        rcases hun_H with (h | h) | h | h <;>
          first | exact ⟨h.1.le, h.2.le⟩ | (exfalso; linarith [hm.1, hH'_bd.2.1])
      have hH'_sub : WakeLe uv H' := (wakeLe_iff_endpoints hH'_bd.2.1.le).mpr ⟨h2.1.le, h2.2.le⟩
      exfalso; rcases lt_or_eq_of_le hqp' with hlt | rfl
      · exact hcon.2.2.2.2 uv ⟨huv_mem, hH_sub, hH'_sub⟩
          (lavaursPeriod_eq_of_mem_lavaursPairingAt huv ▸ hlt)
      · obtain ⟨H'', hH''_arc, hH''_per⟩ := exists_mem_combinatorialArc_period_lt huv_mem hcon.1
          hne_uH' hH'_sub (lavaursPeriod_eq_of_mem_lavaursPairingAt huv)
        exact hcon.2.2.2.2 H'' ⟨hH''_arc.1, hH_sub.trans hH''_arc.2.1, hH''_arc.2.2⟩
          (by simpa [lavaursPeriod_eq_of_mem_lavaursPairingAt huv] using hH''_per)
  · have h2 : uv.2 < H'.1 := lt_of_le_of_ne hm.2 hdisj_uH'.2.2.1
    rcases hun_H with (h1 | h1) | h1 | h1
    · exfalso; linarith [hm.1]
    · exfalso; linarith [h2, hH'_bd.2.1]
    · exact ⟨h1.1, (huv_lt.trans_le hm.2).le⟩
    · exfalso; linarith [h2, hH'_bd.2.1]

private lemma even_card_Ioc_filter_minPeriodAngles {H H' : ℝ × ℝ} (hcon : IsConspicuous H' H)
    (hne : H' ≠ H) {q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q < lavaursPeriod H') :
    Even ((minPeriodAngles q).filter (· ∈ Ioc H.1 H'.1)).card := by
  refine even_card_filter_of_partition (fun _ hx ↦ existsUnique_mem_lavaursPairingAt hx)
    (fun _ huv ↦ mem_lavaursPairingAt_lt huv)
    (fun _ huv ↦ ⟨mem_lavaursPairingAt_left_mem huv, mem_lavaursPairingAt_right_mem huv⟩)
    fun uv huv ↦
    (overlap_endpoints_and_Ioc_iff hcon hne).2.2.2.2.2 hq2 hq_lt.le huv fun heq' ↦ ?_
  have hper := congrArg lavaursPeriod heq'
  rw [lavaursPeriod_eq_of_mem_lavaursPairingAt huv,
    lavaursPeriod_eq_of_mem_lavaursPairingAt (mem_lavaursPairingAt_lavaursPeriod hcon.1)] at hper
  omega

/-- Kneading-overlap prefix agreement (elementwise): for $H' \triangleright H$ with $H' \ne H$,
the first `lavaursPeriod H' - 1` entries of $I^+_{H'^-}(H'^-)$ and $I^+_{H^-}(H^-)$ agree. -/
theorem angleCodingPlus_eq_of_isConspicuous {H H' : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) {k : ℕ} (hk : k < lavaursPeriod H' - 1) :
    angleCodingPlus H'.1 (H'.1 : UnitAddCircle) k =
      angleCodingPlus H.1 (H.1 : UnitAddCircle) k := by
  obtain ⟨h0, h1, _, _, h2, _⟩ := overlap_endpoints_and_Ioc_iff hcon hne
  have hm1 : 1 ≤ k + 1 := by omega
  have heq := (angleCodingPlus_eq_angleCodingPlus_iff_even_card_Ioc h1.le hm1).mpr ?_
  · simpa using heq.symm
  · rw [card_Ioc_floor_floor_eq_sum_minPeriodAngles hm1 h0.le (by linarith)]
    refine Finset.even_sum _ fun q hq ↦ even_card_Ioc_filter_minPeriodAngles hcon hne
      (Finset.mem_filter.mp hq).2 (lt_of_le_of_lt
        (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1) (by omega))

/-- Option-indexed agreement of kneading words along `IsConspicuous` up to
`lavaursPeriod H' - 1`. -/
theorem kneadingWord_getElem?_eq_of_isConspicuous {H H' : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) {m : ℕ} (hm : m < lavaursPeriod H' - 1) :
    (kneadingWord H')[m]? = (kneadingWord H)[m]? := by
  have hp' := hcon.2.2.2.1 hne; rw [getElem?_kneadingWord, getElem?_kneadingWord]
  split_ifs <;> [exact congrArg some (angleCodingPlus_eq_of_isConspicuous hcon hne hm);
    omega; omega; rfl]

/-- Prefix relation on discarded kneading words: for $H' \triangleright H$ with $H' \ne H$,
$\widehat{K}(H')$ is a prefix of $\widehat{K}(H)$. -/
theorem discardedKneadingWord_isPrefix_of_isConspicuous {H H' : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) :
    discardedKneadingWord H' <+: discardedKneadingWord H := by
  have hp' := hcon.2.2.2.1 hne; refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
  rw [length_discardedKneadingWord] at hi
  rw [getElem?_discardedKneadingWord, getElem_discardedKneadingWord]
  split_ifs
  · exact congrArg some (angleCodingPlus_eq_of_isConspicuous hcon hne hi).symm
  · omega

/-- Kneading-overlap flip at index `lavaursPeriod H' - 1`: the last letter of $K(H')$ is opposite
to the corresponding letter of $K(H)$. -/
theorem angleCodingPlus_flip_of_isConspicuous {H H' : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) :
    angleCodingPlus H'.1 (H'.1 : UnitAddCircle) (lavaursPeriod H' - 1) =
      (angleCodingPlus H.1 (H.1 : UnitAddCircle) (lavaursPeriod H' - 1)).opp := by
  classical
  obtain ⟨h0, h1, h2, _, h4, hIoc⟩ := overlap_endpoints_and_Ioc_iff hcon hne
  set p' := lavaursPeriod H'; have hp'2 : 2 ≤ p' := two_le_lavaursPeriod hcon.1
  have hne_sym : angleCodingPlus H.1 (H.1 : UnitAddCircle) (p' - 1) ≠
      angleCodingPlus H'.1 (H'.1 : UnitAddCircle) (p' - 1) := by
    intro heq_p
    have htot := (angleCodingPlus_eq_angleCodingPlus_iff_even_card_Ioc h1.le (by omega)).mp heq_p
    rw [card_Ioc_floor_floor_eq_sum_minPeriodAngles (by omega : 1 ≤ p') h0.le (by linarith)] at htot
    have hp'_mem : p' ∈ (Nat.divisors p').filter (2 ≤ ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hp'2⟩
    rw [← Finset.add_sum_erase _ _ hp'_mem] at htot
    have hrest : Even (∑ q ∈ ((Nat.divisors p').filter (2 ≤ ·)).erase p',
        ((minPeriodAngles q).filter (· ∈ Ioc H.1 H'.1)).card) :=
      Finset.even_sum _ fun q hq ↦ by
        rw [Finset.mem_erase] at hq
        exact even_card_Ioc_filter_minPeriodAngles hcon hne (Finset.mem_filter.mp hq.2).2
          (lt_of_le_of_ne (Nat.le_of_dvd (by omega)
            (Nat.mem_divisors.mp (Finset.mem_filter.mp hq.2).1).1) hq.1)
    have hself_even : Even ((minPeriodAngles p').filter (· ∈ Ioc H.1 H'.1)).card :=
      (Nat.even_add.mp htot).mpr hrest
    have hH'_at := mem_lavaursPairingAt_lavaursPeriod hcon.1
    have herase : (minPeriodAngles p').filter (· ∈ Ioc H.1 H'.1) = insert H'.1
        (((minPeriodAngles p').erase H'.1 |>.erase H'.2).filter (· ∈ Ioc H.1 H'.1)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, mem_Ioc]
      refine ⟨fun ⟨hzp, hz1, hz2⟩ ↦ ?_, ?_⟩
      · by_cases hzH' : z = H'.1; exacts [Or.inl hzH', Or.inr ⟨⟨by linarith, hzH', hzp⟩, hz1, hz2⟩]
      · rintro (rfl | ⟨⟨_, _, hzp⟩, hz1, hz2⟩)
        exacts [⟨mem_lavaursPairingAt_left_mem hH'_at, h1, le_rfl⟩, ⟨hzp, hz1, hz2⟩]
    have hrest_even :
        Even (((minPeriodAngles p').erase H'.1 |>.erase H'.2).filter (· ∈ Ioc H.1 H'.1)).card := by
      refine even_card_filter_of_partition (P := (lavaursPairingAt p').erase H') ?_
        (fun uv huv ↦ mem_lavaursPairingAt_lt (Finset.mem_erase.mp huv).2) ?_ ?_
      · intro z hz; simp only [Finset.mem_erase] at hz
        obtain ⟨ab, ⟨hab, heqz⟩, huniq⟩ := existsUnique_mem_lavaursPairingAt hz.2.2
        have hne_ab : ab ≠ H' := by rintro rfl; rcases heqz with rfl | rfl <;> simp_all
        exact ⟨ab, ⟨Finset.mem_erase.mpr ⟨hne_ab, hab⟩, heqz⟩,
          fun cd ⟨hcd, heqcd⟩ ↦ huniq cd ⟨(Finset.mem_erase.mp hcd).2, heqcd⟩⟩
      · intro uv huv; obtain ⟨huv_ne, huv_at⟩ := Finset.mem_erase.mp huv
        have hd := disj_endpoints_of_mem_lavaursPairingAt huv_at hH'_at fun _ ↦ huv_ne
        exact ⟨Finset.mem_erase.mpr
            ⟨hd.2.1, Finset.mem_erase.mpr ⟨hd.1, mem_lavaursPairingAt_left_mem huv_at⟩⟩,
          Finset.mem_erase.mpr
            ⟨hd.2.2.2, Finset.mem_erase.mpr ⟨hd.2.2.1, mem_lavaursPairingAt_right_mem huv_at⟩⟩⟩
      · intro uv huv; obtain ⟨huv_ne, huv_at⟩ := Finset.mem_erase.mp huv
        exact hIoc hp'2 le_rfl huv_at huv_ne
    rw [herase, Finset.card_insert_of_notMem (by simp)] at hself_even
    exact absurd hself_even (Nat.not_even_iff_odd.mpr hrest_even.add_one)
  exact BinarySymbol.ne_iff_eq_opp.mp hne_sym.symm

/-- Word-level flip at index `lavaursPeriod H' - 1` for conspicuous leaves $H' \triangleright H$
with $H' \ne H$. -/
theorem kneadingWord_flip_of_isConspicuous {H H' : ℝ × ℝ}
    (hcon : IsConspicuous H' H) (hne : H' ≠ H) :
    (kneadingWord H')[lavaursPeriod H' - 1]? =
      (kneadingWord H)[lavaursPeriod H' - 1]?.map BinarySymbol.opp := by
  have hp'2 : 2 ≤ lavaursPeriod H' := two_le_lavaursPeriod hcon.1; have hp' := hcon.2.2.2.1 hne
  rw [getElem?_kneadingWord, getElem?_kneadingWord]
  split_ifs <;>
    [rw [Option.map_some, angleCodingPlus_flip_of_isConspicuous hcon hne]; omega; omega; omega]
end ConspicuousnessAndOverlap

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses
/-- Basilica leaf $(1 / 3, 2 / 3) \in L_2$. -/
theorem basilica_mem_lavaursPairingAt_two : ((1 / 3 : ℝ), (2 / 3 : ℝ)) ∈ lavaursPairingAt 2 := by
  rw [lavaursPairingAt_two_eq, Finset.mem_singleton]

/-- Basilica kneading word $K(1/3, 2/3) = BA$. -/
theorem kneadingWord_basilica : kneadingWord ((1 / 3 : ℝ), (2 / 3 : ℝ)) = [.B, .A] := by
  have hper : lavaursPeriod ((1 / 3 : ℝ), (2 / 3 : ℝ)) = 2 :=
    lavaursPeriod_eq_of_mem_lavaursPairingAt basilica_mem_lavaursPairingAt_two
  refine List.ext_getElem (by rw [length_kneadingWord, hper]; rfl) fun i hi1 _ ↦ ?_
  rw [length_kneadingWord, hper] at hi1; interval_cases i
  exacts [getElem_kneadingWord _ ▸ angleCodingPlus_basilica_zero,
    getElem_kneadingWord _ ▸ angleCodingPlus_basilica_one]

/-- Exact enumeration of $S_3 = \{1/7, 2/7, 3/7, 4/7, 5/7, 6/7\}$. -/
theorem minPeriodAngles_three : minPeriodAngles 3 = {1 / 7, 2 / 7, 3 / 7, 4 / 7, 5 / 7, 6 / 7} := by
  rw [minPeriodAngles_eq_of_two_le (by omega : 2 ≤ 3)]
  ext θ; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico,
    Finset.mem_insert, Finset.mem_singleton]; norm_num; constructor
  · rintro ⟨j, ⟨⟨hj1, hj2⟩, _⟩, rfl⟩; interval_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      [refine ⟨1, ?_, by norm_num⟩; refine ⟨2, ?_, by norm_num⟩; refine ⟨3, ?_, by norm_num⟩;
       refine ⟨4, ?_, by norm_num⟩; refine ⟨5, ?_, by norm_num⟩; refine ⟨6, ?_, by norm_num⟩] <;>
      exact ⟨⟨by omega, by omega⟩, by decide⟩

private lemma lavaursPairingLt_three_eq : lavaursPairingLt 3 = {((1 / 3 : ℝ), (2 / 3 : ℝ))} := by
  rw [lavaursPairingLt_def, show Finset.Ico 2 3 = {2} by decide, Finset.singleton_biUnion,
    lavaursPairingAt_two_eq]

/-- Rabbit leaf $(1 / 7, 2 / 7) \in L_3$. -/
theorem rabbit_mem_lavaursPairingAt_three : ((1 / 7 : ℝ), (2 / 7 : ℝ)) ∈ lavaursPairingAt 3 := by
  simpa [show ((2 : ℝ) ^ 3 - 1) = 7 by norm_num] using
    smallest_pair_mem_lavaursPairingAt (q := 3) (by omega)

/-- Airplane leaf $(3 / 7, 4 / 7) \in L_3$. -/
theorem airplane_mem_lavaursPairingAt_three : ((3 / 7 : ℝ), (4 / 7 : ℝ)) ∈ lavaursPairingAt 3 := by
  have hgap : lavaursGap 3 (3 / 7) = {3 / 7, 4 / 7} := by
    ext y; simp only [mem_lavaursGap_iff, lavaursPairingLt_three_eq, Finset.mem_singleton,
      forall_eq, minPeriodAngles_three, Finset.mem_insert]; constructor
    · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl), h⟩ <;> try (norm_num at h; done)
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl) <;> refine ⟨by simp, by norm_num⟩
  have hsort : (lavaursGap 3 (3 / 7)).sort (· ≤ ·) = [3 / 7, 4 / 7] :=
    (Finset.sortedLT_sort _).eq_of_mem_iff (by simp [List.sortedLT_iff_pairwise]; norm_num)
      fun z ↦ by simp [hgap]
  rw [lavaursPairingAt_eq_of_two_le (by omega), Finset.mem_biUnion]
  refine ⟨3 / 7, by simp [minPeriodAngles_three], ?_⟩
  rw [hsort, consecutivePairs_cons_cons, Finset.mem_insert]; exact Or.inl rfl

/-- Negative non-vacuity witness for `IsUnlinkedPair`. -/
private theorem not_isUnlinkedPair_witness : ¬ IsUnlinkedPair (1 / 7, 3 / 7) (2 / 7, 4 / 7) := by
  rw [isUnlinkedPair_iff_lt (by norm_num) (by norm_num)]; norm_num

/-- Negative non-vacuity witness for `IsLaminar`. -/
private theorem not_isLaminar_witness : ¬ IsLaminar {(1 / 7, 3 / 7), (2 / 7, 4 / 7)} := fun h ↦
  not_isUnlinkedPair_witness (h _ (by simp) _ (by simp) (by norm_num))

/-- Negative non-vacuity witness for `IsConspicuous`: rabbit $(1/7, 2/7)$ is not conspicuous
to Basilica $(1/3, 2/3)$. -/
theorem not_isConspicuous_rabbit_basilica :
    ¬ IsConspicuous ((1 / 7 : ℝ), (2 / 7 : ℝ)) ((1 / 3 : ℝ), (2 / 3 : ℝ)) := fun hcon ↦ by
  have := (wakeLe_iff_endpoints (by norm_num : (1 / 7 : ℝ) ≤ 2 / 7)).mp hcon.2.2.1; norm_num at this

private lemma airplane_four_mem_lavaursPairingAt_four :
    ((2 / 5 : ℝ), (3 / 5 : ℝ)) ∈ lavaursPairingAt 4 := by
  have h56 : ((5 / 7 : ℝ), (6 / 7 : ℝ)) ∈ lavaursPairingAt 3 := by
    rw [reflect_mem_lavaursPairingAt_iff]; norm_num; exact rabbit_mem_lavaursPairingAt_three
  have hL3 : lavaursPairingAt 3 = {(1 / 7, 2 / 7), (3 / 7, 4 / 7), (5 / 7, 6 / 7)} := by
    ext ab; simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
    · have h1 := mem_lavaursPairingAt_left_mem hab; have hlt := mem_lavaursPairingAt_lt hab
      have hu : ∀ {z cd}, z ∈ minPeriodAngles 3 → cd ∈ lavaursPairingAt 3 →
          z = cd.1 ∨ z = cd.2 → ab.1 = z → ab = cd := fun {z cd} hzS hcd hzc heqz ↦ by
        obtain ⟨_, _, hu⟩ := existsUnique_mem_lavaursPairingAt hzS
        exact (hu ab ⟨hab, Or.inl heqz.symm⟩).trans (hu cd ⟨hcd, hzc⟩).symm
      rw [minPeriodAngles_three] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h | h | h | h
      · exact Or.inl (hu (by simp [minPeriodAngles_three]) rabbit_mem_lavaursPairingAt_three
          (Or.inl rfl) h)
      · have heq := hu (by simp [minPeriodAngles_three]) rabbit_mem_lavaursPairingAt_three
          (Or.inr rfl) h
        rw [heq] at h; norm_num at h
      · exact Or.inr (Or.inl (hu (by simp [minPeriodAngles_three])
          airplane_mem_lavaursPairingAt_three (Or.inl rfl) h))
      · have heq := hu (by simp [minPeriodAngles_three]) airplane_mem_lavaursPairingAt_three
          (Or.inr rfl) h
        rw [heq] at h; norm_num at h
      · exact Or.inr (Or.inr (hu (by simp [minPeriodAngles_three]) h56 (Or.inl rfl) h))
      · have heq := hu (by simp [minPeriodAngles_three]) h56 (Or.inr rfl) h
        rw [heq] at h; norm_num at h
    · rcases h with rfl | rfl | rfl
      exacts [rabbit_mem_lavaursPairingAt_three, airplane_mem_lavaursPairingAt_three, h56]
  have hlt4 :
      lavaursPairingLt 4 = {(1 / 3, 2 / 3), (1 / 7, 2 / 7), (3 / 7, 4 / 7), (5 / 7, 6 / 7)} := by
    rw [lavaursPairingLt_def, show Finset.Ico 2 4 = {2, 3} by decide, Finset.biUnion_insert,
      Finset.singleton_biUnion, lavaursPairingAt_two_eq, hL3]
    ext; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h25 : (2 / 5 : ℝ) ∈ minPeriodAngles 4 := by
    rw [minPeriodAngles_eq_of_two_le (by omega : 2 ≤ 4), Finset.mem_image]
    exact ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by decide⟩,
      by norm_num⟩
  have h35 : (3 / 5 : ℝ) ∈ minPeriodAngles 4 := by
    rw [minPeriodAngles_eq_of_two_le (by omega : 2 ≤ 4), Finset.mem_image]
    exact ⟨9, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by decide⟩,
      by norm_num⟩
  have hgap : lavaursGap 4 (2 / 5) = {2 / 5, 3 / 5} := by
    ext y; simp only [mem_lavaursGap_iff, hlt4, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]; constructor
    · rintro ⟨hy, h13, _, h37, _⟩
      rw [minPeriodAngles_eq_of_two_le (by omega : 2 ≤ 4), Finset.mem_image] at hy
      obtain ⟨j, _, rfl⟩ := hy
      have h13' : (1 / 3 : ℝ) < (j : ℝ) / 15 ∧ (j : ℝ) / 15 < 2 / 3 := by
        simpa [show ((2 : ℝ) ^ 4 - 1) = 15 by norm_num] using h13.mp (by norm_num)
      have h37' : ¬ ((3 / 7 : ℝ) < (j : ℝ) / 15 ∧ (j : ℝ) / 15 < 4 / 7) := fun hc ↦
        absurd (h37.mpr (by simpa [show ((2 : ℝ) ^ 4 - 1) = 15 by norm_num] using hc))
          (by norm_num)
      have h5 : 5 < j := by exact_mod_cast (by linarith [h13'.1] : (5 : ℝ) < j)
      have h10 : j < 10 := by exact_mod_cast (by linarith [h13'.2] : (j : ℝ) < 10)
      interval_cases j <;>
        first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; apply h37'; norm_num)
    · rintro (rfl | rfl) <;> first
        | exact ⟨h25, by norm_num, by norm_num, by norm_num, by norm_num⟩
        | exact ⟨h35, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hsort : (lavaursGap 4 (2 / 5)).sort (· ≤ ·) = [2 / 5, 3 / 5] :=
    (Finset.sortedLT_sort _).eq_of_mem_iff (by simp [List.sortedLT_iff_pairwise]; norm_num)
      fun z ↦ by simp [hgap]
  rw [lavaursPairingAt_eq_of_two_le (by omega), Finset.mem_biUnion]; refine ⟨2 / 5, h25, ?_⟩
  rw [hsort, consecutivePairs_cons_cons, Finset.mem_insert]; exact Or.inl rfl

/-- Active strict witness for `IsConspicuous`: $(3 / 7, 4 / 7) \triangleright (2 / 5, 3 / 5)$. -/
theorem isConspicuous_airplane_four :
    IsConspicuous ((3 / 7 : ℝ), (4 / 7 : ℝ)) ((2 / 5 : ℝ), (3 / 5 : ℝ)) := by
  have h37 : ((3 / 7 : ℝ), (4 / 7 : ℝ)) ∈ lavaursPairing :=
    (mem_lavaursPairing_iff _).mpr ⟨3, by omega, airplane_mem_lavaursPairingAt_three⟩
  have h25 : ((2 / 5 : ℝ), (3 / 5 : ℝ)) ∈ lavaursPairing :=
    (mem_lavaursPairing_iff _).mpr ⟨4, by omega, airplane_four_mem_lavaursPairingAt_four⟩
  have hp3 : lavaursPeriod ((3 / 7 : ℝ), (4 / 7 : ℝ)) = 3 :=
    lavaursPeriod_eq_of_mem_lavaursPairingAt airplane_mem_lavaursPairingAt_three
  have hp4 : lavaursPeriod ((2 / 5 : ℝ), (3 / 5 : ℝ)) = 4 :=
    lavaursPeriod_eq_of_mem_lavaursPairingAt airplane_four_mem_lavaursPairingAt_four
  refine ⟨h37, h25, (wakeLe_iff_endpoints (by norm_num)).mpr (by norm_num),
    fun _ ↦ by omega, fun H'' hH'' hper ↦ ?_⟩
  have h2 := two_le_lavaursPeriod hH''.1; have hq : lavaursPeriod H'' = 2 := by omega
  have hH''2 : H'' ∈ lavaursPairingAt 2 := hq ▸ mem_lavaursPairingAt_lavaursPeriod hH''.1
  rw [lavaursPairingAt_two_eq, Finset.mem_singleton] at hH''2; subst hH''2
  have := (wakeLe_iff_endpoints (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)).mp hH''.2.1; norm_num at this
end NonVacuityWitnesses

end PaperLib.Dynamics
