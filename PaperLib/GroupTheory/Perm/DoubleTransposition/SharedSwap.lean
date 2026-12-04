module

public import PaperLib.GroupTheory.Perm.DoubleTransposition.Basic

/-!
# Shared-Transposition Exclusion for Primitive Groups of Degree ≥ 9

This module proves shared-transposition exclusion for double transpositions: a finite
primitive permutation group of degree at least $9$ containing no $3$-cycles and no $5$-cycles
cannot contain two distinct double transpositions sharing a transposition.

## Main declarations

- `Equiv.Perm.card_inter_eq_zero_or_two_or_four`: even-overlap restriction for double
  transpositions in a group without $3$-cycles or $5$-cycles.
- `Equiv.Perm.exists_conj_straddle_of_isPreprimitive`: existence of a double transposition in
  a primitive group whose support straddles any subset `U` with `1 < U.card < Fintype.card α`.
- `Equiv.Perm.not_exists_shared_swap_of_isPreprimitive`: exclusion of two distinct double
  transpositions sharing a transposition in a primitive group of degree $\ge 9$ with no $3$-cycles
  or $5$-cycles.
-/

public section

open Finset MulAction Subgroup

namespace Equiv.Perm

section SharedSwap

variable {α : Type*} [DecidableEq α]

/-- The transposition swapping the two elements of a $2$-element `Finset α` (and `1` otherwise). -/
private noncomputable def swapPair (P : Finset α) : Perm α :=
  if h : P.card = 2 then
    Equiv.swap (card_eq_two.mp h).choose (card_eq_two.mp h).choose_spec.choose
  else 1

private lemma swapPair_eq {P : Finset α} {a b : α} (hab : a ≠ b) (hP : P = {a, b}) :
    swapPair P = Equiv.swap a b := by
  have hcard : P.card = 2 := by rw [hP, card_pair hab]
  rw [swapPair, dite_eq_left_of_eq_true (eq_true hcard)]
  generalize_proofs h1 h2
  have hspec := h2.choose_spec
  have heq : ({a, b} : Finset α) = {h1.choose, h2.choose} := hP.symm.trans hspec.2
  have ha_mem : a ∈ ({h1.choose, h2.choose} : Finset α) := heq ▸ by simp
  have hb_mem : b ∈ ({h1.choose, h2.choose} : Finset α) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at ha_mem hb_mem
  rcases ha_mem with h_a1 | h_a2 <;> rcases hb_mem with h_b1 | h_b2
  · exact False.elim (hab (h_a1.trans h_b1.symm))
  · rw [h_a1, h_b2]
  · rw [h_a2, h_b1, Equiv.swap_comm]
  · exact False.elim (hab (h_a2.trans h_b2.symm))

private lemma commute_swapPair_of_disjoint {P Q : Finset α} (hP : P.card = 2) (hQ : Q.card = 2)
    (hdisj : _root_.Disjoint P Q) : swapPair P * swapPair Q = swapPair Q * swapPair P := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP
  obtain ⟨r, s, hrs, rfl⟩ := card_eq_two.mp hQ
  rw [swapPair_eq huv rfl, swapPair_eq hrs rfl]
  have hne : ∀ x ∈ ({u, v} : Finset α), ∀ y ∈ ({r, s} : Finset α), x ≠ y := fun x hx y hy hxy ↦
    Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
  exact (disjoint_swap_of_ne (hne u (by simp) r (by simp)) (hne u (by simp) s (by simp))
    (hne v (by simp) r (by simp)) (hne v (by simp) s (by simp))).commute.eq

variable [Fintype α]

private lemma support_swapPair_mul_swapPair {P Q : Finset α} (hP : P.card = 2) (hQ : Q.card = 2)
    (hdisj : _root_.Disjoint P Q) :
    (swapPair P * swapPair Q).support = P ∪ Q ∧
      (swapPair P * swapPair Q).IsDoubleTransposition := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp hQ
  rw [swapPair_eq hab rfl, swapPair_eq hcd rfl]
  have hne : ∀ x ∈ ({a, b} : Finset α), ∀ y ∈ ({c, d} : Finset α), x ≠ y := fun x hx y hy hxy ↦
    Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
  have hac := hne a (by simp) c (by simp)
  have had := hne a (by simp) d (by simp)
  have hbc := hne b (by simp) c (by simp)
  have hbd := hne b (by simp) d (by simp)
  refine ⟨?_, ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩⟩
  rw [IsDoubleTransposition.support_eq hab hac had hbc hbd hcd rfl]
  ext x; simp only [mem_insert, mem_singleton, mem_union]; tauto

/-- If `G` contains no $3$-cycles and no $5$-cycles, any two double transpositions in `G` have
supports intersecting in $0$, $2$, or $4$ points. -/
theorem card_inter_eq_zero_or_two_or_four
    {G : Subgroup (Perm α)} (hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle)
    (hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5))
    {x y : Perm α} (hxG : x ∈ G) (hyG : y ∈ G)
    (hx : x.IsDoubleTransposition) (hy : y.IsDoubleTransposition) :
    (x.support ∩ y.support).card = 0 ∨
    (x.support ∩ y.support).card = 2 ∨
    (x.support ∩ y.support).card = 4 := by
  have hle : (x.support ∩ y.support).card ≤ 4 :=
    (card_le_card inter_subset_left).trans_eq hx.card_support_eq_four
  have h1 : (x.support ∩ y.support).card ≠ 1 := fun h ↦
    hno3 ((x * y) ^ 2) (pow_mem (mul_mem hxG hyG) 2)
      (hx.isThreeCycle_mul_sq_of_card_inter_eq_one hy h)
  have h3 : (x.support ∩ y.support).card ≠ 3 := fun h ↦ by
    rcases hx.isThreeCycle_or_fiveCycle_mul_of_card_inter_eq_three hy h with h3c | h5c
    · exact hno3 (x * y) (mul_mem hxG hyG) h3c
    · exact hno5 (x * y) (mul_mem hxG hyG) h5c
  omega

/-- In a finite primitive permutation group `G` containing a double transposition `w`, for any
subset `U` with `1 < U.card < Fintype.card α`, there exists a double transposition `z ∈ G`
whose support meets both `U` and `Uᶜ`. -/
theorem exists_conj_straddle_of_isPreprimitive {G : Subgroup (Perm α)} (hG : IsPreprimitive G α)
    {w : Perm α} (hwG : w ∈ G) (hw : w.IsDoubleTransposition)
    {U : Finset α} (hU_pos : 1 < U.card) (hU_lt : U.card < Fintype.card α) :
    ∃ z ∈ G, z.IsDoubleTransposition ∧
      (z.support ∩ U).Nonempty ∧ (z.support \ U).Nonempty := by
  by_contra hno
  push Not at hno
  have hstab_conj : ∀ h : G, ((h : Perm α) * w * (h : Perm α)⁻¹).support ⊆ U ∨
      _root_.Disjoint ((h : Perm α) * w * (h : Perm α)⁻¹).support U := by
    intro h
    set z := (h : Perm α) * w * (h : Perm α)⁻¹
    have hzG : z ∈ G := mul_mem (mul_mem h.2 hwG) (inv_mem h.2)
    have hzdt : z.IsDoubleTransposition := hw.conj (h : Perm α)
    by_cases hinter : (z.support ∩ U).Nonempty
    · left
      intro x hx
      by_contra hxU
      exact notMem_empty x ((hno z hzG hzdt hinter) ▸ mem_sdiff.mpr ⟨hx, hxU⟩)
    · right
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hinter
  have hpres_conj : ∀ h : G, ∀ x ∈ U, ((h : Perm α) * w * (h : Perm α)⁻¹) x ∈ U := by
    intro h x hxU
    rcases hstab_conj h with hsub | hdisj
    · by_contra hzx
      set z := (h : Perm α) * w * (h : Perm α)⁻¹
      have hz_ne : z x ≠ x := fun heq ↦ hzx (by rwa [heq])
      have hz_supp : z x ∈ z.support := by
        rw [mem_support]; intro h1; exact hz_ne (z.injective h1)
      exact hzx (hsub hz_supp)
    · rw [notMem_support.mp (Finset.disjoint_right.mp hdisj hxU)]; exact hxU
  let wG : G := ⟨w, hwG⟩
  let M : Subgroup G := Subgroup.closure {y : G | ∃ g : G, y = g * wG * g⁻¹}
  have hM_norm : M.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem x hx => rcases hx with ⟨h, rfl⟩; refine Subgroup.subset_closure ⟨g * h, ?_⟩; group
    | one => simp
    | mul a b _ _ iha ihb =>
      rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
      exact M.mul_mem iha ihb
    | inv a _ iha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
      exact M.inv_mem iha
  have hwM : wG ∈ M := Subgroup.subset_closure ⟨1, by group⟩
  have hM_trans : IsPretransitive M α := by
    have hblock : ∀ a : α, IsBlock G (orbit M a) := IsBlock.orbit_of_normal
    obtain ⟨a₀, ha₀⟩ := card_pos.mp (by rw [hw.card_support_eq_four]; decide : 0 < w.support.card)
    have ha₀_nsub : ¬ (orbit M a₀).Subsingleton := fun hsub ↦
      (mem_support.mp ha₀) (hsub ⟨⟨wG, hwM⟩, rfl⟩ (mem_orbit_self a₀))
    have huniv : orbit M a₀ = _root_.Set.univ :=
      (hblock a₀).subsingleton_or_eq_univ.resolve_left ha₀_nsub
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨g, rfl⟩ := huniv ▸ _root_.Set.mem_univ x
    obtain ⟨h, rfl⟩ := huniv ▸ _root_.Set.mem_univ y
    exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  let K : Subgroup G :=
    { carrier := {g : G | ∀ x, (g : Perm α) x ∈ U ↔ x ∈ U}
      mul_mem' := fun {a b} ha hb x ↦ by
        simp only [Subgroup.coe_mul, Perm.mul_apply]; exact (ha _).trans (hb x)
      one_mem' := fun x ↦ Iff.rfl
      inv_mem' := fun {a} ha x ↦ by
        have h1 := ha (((a⁻¹ : G) : Perm α) x); simpa [Subgroup.coe_inv] using h1.symm }
  have hMK : M ≤ K := by
    rw [Subgroup.closure_le]
    rintro y ⟨g, rfl⟩ x
    change ((g : Perm α) * w * (g : Perm α)⁻¹) x ∈ U ↔ x ∈ U
    constructor
    · intro hgx
      have h1 := hpres_conj g _ hgx
      rwa [(hw.conj (g : Perm α)).apply_apply x] at h1
    · exact hpres_conj g x
  obtain ⟨a₀, ha₀U⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨b₀, hb₀U⟩ := card_pos.mp (by rw [card_compl]; omega : 0 < (Uᶜ : Finset α).card)
  rw [mem_compl] at hb₀U
  obtain ⟨⟨n, hn⟩, hnb⟩ := exists_smul_eq M a₀ b₀
  exact hb₀U (hnb ▸ (hMK hn a₀).mpr ha₀U)

/-- Finite Fano-plane combinatorics on `Fin 7`: any subset of cardinality `≤ 3` having even
intersection with all $7$ affine-plane complements `fanoPlaneCompl i` is either empty or one of
the $7$ Fano lines `fanoLine i`. -/
private def fanoPlaneCompl (i : Fin 7) : Finset (Fin 7) :=
  match i.1 with
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 1, 4, 5}
  | 2 => {2, 3, 4, 5}
  | 3 => {0, 2, 4, 6}
  | 4 => {1, 3, 4, 6}
  | 5 => {1, 2, 5, 6}
  | _ => {0, 3, 5, 6}

private def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  match i.1 with
  | 0 => {4, 5, 6}
  | 1 => {2, 3, 6}
  | 2 => {0, 1, 6}
  | 3 => {1, 3, 5}
  | 4 => {0, 2, 5}
  | 5 => {0, 3, 4}
  | _ => {1, 2, 4}

private lemma fano_even_one :
    ∀ x : Fin 7, ¬ ∀ i : Fin 7, (({x} : Finset (Fin 7)) ∩ fanoPlaneCompl i).card % 2 = 0 := by
  decide

private lemma fano_even_two :
    ∀ x y : Fin 7, x ≠ y →
      ¬ ∀ i : Fin 7, (({x, y} : Finset (Fin 7)) ∩ fanoPlaneCompl i).card % 2 = 0 := by
  decide

private lemma fano_even_three :
    ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      (∀ i : Fin 7, (({x, y, z} : Finset (Fin 7)) ∩ fanoPlaneCompl i).card % 2 = 0) →
      ∃ i : Fin 7, ({x, y, z} : Finset (Fin 7)) = fanoLine i := by
  decide

private lemma fano_even_classification (B : Finset (Fin 7)) (hcard : B.card ≤ 3)
    (heven : ∀ i : Fin 7, (B ∩ fanoPlaneCompl i).card % 2 = 0) :
    B = ∅ ∨ ∃ i : Fin 7, B = fanoLine i := by
  have hc : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · exact Or.inl (card_eq_zero.mp h0)
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    exact False.elim (fano_even_one x heven)
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h2
    exact False.elim (fano_even_two x y hxy heven)
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
    exact Or.inr (fano_even_three x y z hxy hxz hyz heven)

private lemma fanoLine_inter_card :
    ∀ i j : Fin 7, i ≠ j → (fanoLine i ∩ fanoLine j).card = 1 := by
  decide

private lemma fanoLine_card : ∀ i : Fin 7, (fanoLine i).card = 3 := by
  decide

/-- Fano-plane contradiction on seven points: if a $7$-element image `pts '' univ` supports the
$7$ affine-plane complements as double-transposition supports in `G` with `9 ≤ Fintype.card α`,
then `G` cannot be primitive without $3$-cycles or $5$-cycles. -/
private lemma fano_seven_contradiction {G : Subgroup (Perm α)} (hG : IsPreprimitive G α)
    (hcard : 9 ≤ Fintype.card α) (hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle)
    (hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5))
    {pts : Fin 7 → α} (hpts_inj : Function.Injective pts)
    (hS7_elem : ∀ i : Fin 7, ∃ s ∈ G, s.IsDoubleTransposition ∧
      s.support = (fanoPlaneCompl i).image pts) : False := by
  set U₇ : Finset α := Finset.univ.image pts
  have hU₇_card : U₇.card = 7 := by
    rw [card_image_of_injective _ hpts_inj, card_univ, Fintype.card_fin]
  obtain ⟨s₀, hs₀G, hs₀dt, _⟩ := hS7_elem 0
  have hFano_class : ∀ w' ∈ G, w'.IsDoubleTransposition → (w'.support ∩ U₇).card ≤ 3 →
      w'.support ∩ U₇ = ∅ ∨ ∃ i : Fin 7, w'.support ∩ U₇ = (fanoLine i).image pts := by
    intro w' hw'G hw'dt hle3
    let Bf : Finset (Fin 7) := Finset.univ.filter (fun k ↦ pts k ∈ w'.support)
    have hBf_img : Bf.image pts = w'.support ∩ U₇ := by
      ext u
      simp only [Bf, U₇, mem_image, mem_filter, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨h ▸ hk, k, h⟩, fun ⟨huw, k, h⟩ ↦ ⟨k, h ▸ huw, h⟩⟩
    have hBf_le3 : Bf.card ≤ 3 := by rwa [← card_image_of_injective Bf hpts_inj, hBf_img]
    have hBf_even : ∀ i : Fin 7, (Bf ∩ fanoPlaneCompl i).card % 2 = 0 := by
      intro i
      obtain ⟨s, hsG, hsdt, hs_supp⟩ := hS7_elem i
      have hov := card_inter_eq_zero_or_two_or_four hno3 hno5 hw'G hsG hw'dt hsdt
      have himg : (Bf ∩ fanoPlaneCompl i).image pts = w'.support ∩ s.support := by
        rw [hs_supp]
        ext u
        simp only [Bf, mem_image, mem_inter, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨k, ⟨h1, h2⟩, h⟩ ↦ ⟨h ▸ h1, k, h2, h⟩,
               fun ⟨h1, k, h2, h⟩ ↦ ⟨k, ⟨h ▸ h1, h2⟩, h⟩⟩
      rw [← card_image_of_injective _ hpts_inj, himg]
      rcases hov with h0 | h2 | h4 <;> omega
    rcases fano_even_classification Bf hBf_le3 hBf_even with h0 | ⟨i, hi⟩
    · left; rw [← hBf_img, h0, image_empty]
    · right; exact ⟨i, by rw [← hBf_img, hi]⟩
  obtain ⟨w₀, hw₀G, hw₀dt, hw₀in, hw₀out⟩ := exists_conj_straddle_of_isPreprimitive hG hs₀G hs₀dt
    (by omega : 1 < U₇.card) (by omega : U₇.card < Fintype.card α)
  have hw₀_le3 : (w₀.support ∩ U₇).card ≤ 3 := by
    have htot := card_sdiff_add_card_inter w₀.support U₇
    have hpos := card_pos.mpr hw₀out
    rw [hw₀dt.card_support_eq_four] at htot; omega
  rcases hFano_class w₀ hw₀G hw₀dt hw₀_le3 with hempty | ⟨i₀, hi₀⟩
  · exact Finset.not_nonempty_empty (hempty ▸ hw₀in)
  · have hL_card : ((fanoLine i₀).image pts).card = 3 := by
      rw [card_image_of_injective _ hpts_inj, fanoLine_card]
    have hw₀_sd1 : (w₀.support \ U₇).card = 1 := by
      have htot := card_sdiff_add_card_inter w₀.support U₇
      rw [hw₀dt.card_support_eq_four, hi₀, hL_card] at htot; omega
    obtain ⟨y₀, hy₀_eq⟩ := card_eq_one.mp hw₀_sd1
    rcases mem_sdiff.mp (hy₀_eq ▸ mem_singleton_self y₀) with ⟨hy₀w₀, hy₀_not⟩
    have hw₀_supp : w₀.support = insert y₀ ((fanoLine i₀).image pts) := by
      ext u; rw [mem_insert]
      by_cases hu : u ∈ U₇
      · have h1 : u ∈ w₀.support ↔ u ∈ w₀.support ∩ U₇ := by simp [hu]
        rw [h1, hi₀]; simp [show u ≠ y₀ from fun h ↦ hy₀_not (h ▸ hu)]
      · have h1 : u ∈ w₀.support ↔ u ∈ w₀.support \ U₇ := by simp [hu]
        rw [h1, hy₀_eq, mem_singleton]
        have hnotL : u ∉ (fanoLine i₀).image pts := fun hL ↦
          hu (mem_inter.mp (hi₀.symm ▸ hL)).2
        simp [hnotL]
    set U₈ := insert y₀ U₇
    have hU₈_card : U₈.card = 8 := by rw [card_insert_of_notMem hy₀_not, hU₇_card]
    obtain ⟨w₁, hw₁G, hw₁dt, hw₁in, hw₁out⟩ := exists_conj_straddle_of_isPreprimitive hG hs₀G hs₀dt
      (by omega : 1 < U₈.card) (by omega : U₈.card < Fintype.card α)
    have hw₁_le3 : (w₁.support ∩ U₈).card ≤ 3 := by
      have htot := card_sdiff_add_card_inter w₁.support U₈
      have hpos := card_pos.mpr hw₁out
      rw [hw₁dt.card_support_eq_four] at htot; omega
    have hw₁_U7_le3 : (w₁.support ∩ U₇).card ≤ 3 :=
      (card_le_card (inter_subset_inter_left (subset_insert y₀ U₇))).trans hw₁_le3
    have hov01 := card_inter_eq_zero_or_two_or_four hno3 hno5 hw₁G hw₀G hw₁dt hw₀dt
    rcases hFano_class w₁ hw₁G hw₁dt hw₁_U7_le3 with hw₁_empty | ⟨i₁, hi₁⟩
    · have hy₀_in_w₁ : y₀ ∈ w₁.support := by
        obtain ⟨u, hu⟩ := hw₁in
        rw [mem_inter, mem_insert] at hu
        rcases hu with ⟨huw₁, rfl | huU₇⟩
        · exact huw₁
        · exact False.elim (notMem_empty u (hw₁_empty ▸ mem_inter.mpr ⟨huw₁, huU₇⟩))
      have hinter_eq : w₁.support ∩ w₀.support = {y₀} := by
        ext u; simp only [mem_inter, hw₀_supp, mem_insert, mem_singleton]
        constructor
        · rintro ⟨huw₁, rfl | huL⟩
          · rfl
          · exact False.elim (notMem_empty u
              (hw₁_empty ▸ mem_inter.mpr ⟨huw₁, (mem_inter.mp (hi₀.symm ▸ huL)).2⟩))
        · rintro rfl; exact ⟨hy₀_in_w₁, Or.inl rfl⟩
      rw [hinter_eq, card_singleton] at hov01; omega
    · have hL1_card : ((fanoLine i₁).image pts).card = 3 := by
        rw [card_image_of_injective _ hpts_inj, fanoLine_card]
      have hy₀_not_w₁ : y₀ ∉ w₁.support := fun hyw₁ ↦ by
        have hsub : insert y₀ ((fanoLine i₁).image pts) ⊆ w₁.support ∩ U₈ := by
          intro u hu; rw [mem_insert] at hu
          rcases hu with rfl | huL
          · exact mem_inter.mpr ⟨hyw₁, mem_insert_self _ _⟩
          · have hu' := mem_inter.mp (hi₁.symm ▸ huL)
            exact mem_inter.mpr ⟨hu'.1, mem_insert_of_mem hu'.2⟩
        have hy_notL1 : y₀ ∉ (fanoLine i₁).image pts := fun hL ↦
          hy₀_not (mem_inter.mp (hi₁.symm ▸ hL)).2
        have h4 : (insert y₀ ((fanoLine i₁).image pts)).card = 4 := by
          rw [card_insert_of_notMem hy_notL1, hL1_card]
        have hle := card_le_card hsub; omega
      have hinter_eq : w₁.support ∩ w₀.support =
          (fanoLine i₁).image pts ∩ (fanoLine i₀).image pts := by
        ext u; simp only [mem_inter, hw₀_supp, mem_insert]
        constructor
        · rintro ⟨huw₁, rfl | huL0⟩
          · exact False.elim (hy₀_not_w₁ huw₁)
          · exact ⟨hi₁ ▸ mem_inter.mpr ⟨huw₁, (mem_inter.mp (hi₀.symm ▸ huL0)).2⟩, huL0⟩
        · rintro ⟨huL1, huL0⟩
          exact ⟨(mem_inter.mp (hi₁.symm ▸ huL1)).1, Or.inr huL0⟩
      rw [hinter_eq] at hov01
      by_cases heq_i : i₁ = i₀
      · subst heq_i; rw [inter_self, hL1_card] at hov01; omega
      · rw [← image_inter _ _ hpts_inj, card_image_of_injective _ hpts_inj,
          fanoLine_inter_card i₁ i₀ heq_i] at hov01
        omega

/-- Fano-plane contradiction when a double transposition `w ∈ G` meets every pair in a disjoint
family `ℱ` of at least $3$ pairs in a single point and moves a point outside `ℱ.biUnion id`. -/
private lemma fano_hit_one_contradiction {G : Subgroup (Perm α)} (hG : IsPreprimitive G α)
    (hcard : 9 ≤ Fintype.card α) (hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle)
    (hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5))
    {ℱ : Finset (Finset α)} (hP2 : ∀ P ∈ ℱ, P.card = 2)
    (hdisj : (ℱ : _root_.Set (Finset α)).PairwiseDisjoint id)
    (hpairG : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → swapPair P * swapPair Q ∈ G)
    (hpair_dt : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q →
      (swapPair P * swapPair Q).support = P ∪ Q ∧
        (swapPair P * swapPair Q).IsDoubleTransposition)
    {w : Perm α} (hwG : w ∈ G) (hwdt : w.IsDoubleTransposition)
    (hwout : (w.support \ ℱ.biUnion id).Nonempty)
    (hall : ∀ Q ∈ ℱ, (w.support ∩ Q).card = 1) (hk3 : 3 ≤ ℱ.card) : False := by
  set U := ℱ.biUnion id
  have hsum_in : (w.support ∩ U).card = ℱ.card := by
    have heq : w.support ∩ U = ℱ.biUnion (fun Q ↦ w.support ∩ Q) := by
      ext z; simp only [mem_inter, U, mem_biUnion, id_eq]; tauto
    have hd_sub : (ℱ : _root_.Set (Finset α)).PairwiseDisjoint (fun Q ↦ w.support ∩ Q) :=
      fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ (hdisj hQ₁ hQ₂ hne).mono inter_subset_right inter_subset_right
    rw [heq, card_biUnion hd_sub]
    rw [sum_congr rfl (fun Q hQ ↦ hall Q hQ), sum_const, smul_eq_mul, mul_one]
  have htot := card_sdiff_add_card_inter w.support U
  have hpos := card_pos.mpr hwout
  rw [hwdt.card_support_eq_four, hsum_in] at htot
  have hk_eq3 : ℱ.card = 3 := by omega
  have hout1 : (w.support \ U).card = 1 := by omega
  obtain ⟨P₁, P₂, P₃, h12, h13, h23, hℱ_eq⟩ := card_eq_three.mp hk_eq3
  have hP₁' : P₁ ∈ ℱ := by rw [hℱ_eq]; simp
  have hP₂' : P₂ ∈ ℱ := by rw [hℱ_eq]; simp
  have hP₃' : P₃ ∈ ℱ := by rw [hℱ_eq]; simp
  obtain ⟨x₁, hx₁_eq⟩ := card_eq_one.mp (hall P₁ hP₁')
  obtain ⟨x₂, hx₂_eq⟩ := card_eq_one.mp (hall P₂ hP₂')
  obtain ⟨x₃, hx₃_eq⟩ := card_eq_one.mp (hall P₃ hP₃')
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hout1
  rcases mem_inter.mp (hx₁_eq ▸ mem_singleton_self x₁) with ⟨hx₁w, hx₁P₁⟩
  rcases mem_inter.mp (hx₂_eq ▸ mem_singleton_self x₂) with ⟨hx₂w, hx₂P₂⟩
  rcases mem_inter.mp (hx₃_eq ▸ mem_singleton_self x₃) with ⟨hx₃w, hx₃P₃⟩
  rcases mem_sdiff.mp (hz_eq ▸ mem_singleton_self z) with ⟨hzw, hzU⟩
  have hpair_other : ∀ {P : Finset α} {x : α}, P.card = 2 → x ∈ P →
      ∃ y : α, x ≠ y ∧ P = {x, y} := fun {P} {x} hP hxP ↦ by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP
    simp only [mem_insert, mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact ⟨v, huv, rfl⟩
    · exact ⟨u, huv.symm, Finset.pair_comm u x⟩
  obtain ⟨y₁, hxy₁, hP₁_eq⟩ := hpair_other (hP2 P₁ hP₁') hx₁P₁
  obtain ⟨y₂, hxy₂, hP₂_eq⟩ := hpair_other (hP2 P₂ hP₂') hx₂P₂
  obtain ⟨y₃, hxy₃, hP₃_eq⟩ := hpair_other (hP2 P₃ hP₃') hx₃P₃
  have hU_eq : U = {x₁, y₁, x₂, y₂, x₃, y₃} := by
    ext u; simp only [U, hℱ_eq, mem_biUnion, mem_insert, mem_singleton, id_eq]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, huQ⟩
      · rw [hP₁_eq] at huQ; simp only [mem_insert, mem_singleton] at huQ; tauto
      · rw [hP₂_eq] at huQ; simp only [mem_insert, mem_singleton] at huQ; tauto
      · rw [hP₃_eq] at huQ; simp only [mem_insert, mem_singleton] at huQ; tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨P₁, Or.inl rfl, by rw [hP₁_eq]; simp⟩
      · exact ⟨P₁, Or.inl rfl, by rw [hP₁_eq]; simp⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hP₂_eq]; simp⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [hP₂_eq]; simp⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hP₃_eq]; simp⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hP₃_eq]; simp⟩
  have hne_pair : ∀ {p q r s : α}, _root_.Disjoint ({p, q} : Finset α) {r, s} →
      p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := fun {p q r s} hd ↦
    ⟨fun h ↦ (Finset.disjoint_left.mp hd) (by simp : p ∈ ({p, q} : Finset α)) (by simp [h]),
     fun h ↦ (Finset.disjoint_left.mp hd) (by simp : p ∈ ({p, q} : Finset α)) (by simp [h]),
     fun h ↦ (Finset.disjoint_left.mp hd) (by simp : q ∈ ({p, q} : Finset α)) (by simp [h]),
     fun h ↦ (Finset.disjoint_left.mp hd) (by simp : q ∈ ({p, q} : Finset α)) (by simp [h])⟩
  rcases hne_pair (hP₁_eq ▸ hP₂_eq ▸ hdisj hP₁' hP₂' h12) with ⟨hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂⟩
  rcases hne_pair (hP₁_eq ▸ hP₃_eq ▸ hdisj hP₁' hP₃' h13) with ⟨hx₁x₃, hx₁y₃, hy₁x₃, hy₁y₃⟩
  rcases hne_pair (hP₂_eq ▸ hP₃_eq ▸ hdisj hP₂' hP₃' h23) with ⟨hx₂x₃, hx₂y₃, hy₂x₃, hy₂y₃⟩
  have hnz : ∀ u ∈ ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset α), u ≠ z := fun u hu heq ↦
    hzU (hU_eq ▸ heq ▸ hu)
  have hx₁z := hnz x₁ (by simp); have hy₁z := hnz y₁ (by simp)
  have hx₂z := hnz x₂ (by simp); have hy₂z := hnz y₂ (by simp)
  have hx₃z := hnz x₃ (by simp); have hy₃z := hnz y₃ (by simp)
  let pts : Fin 7 → α := fun i ↦ match i.1 with
    | 0 => x₁ | 1 => y₁ | 2 => x₂ | 3 => y₂ | 4 => x₃ | 5 => y₃ | _ => z
  have hpts_inj : Function.Injective pts := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval : i = j := by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
      | 0, 1 => exact False.elim (hxy₁ hij)
      | 1, 0 => exact False.elim (hxy₁ hij.symm)
      | 0, 2 => exact False.elim (hx₁x₂ hij)
      | 2, 0 => exact False.elim (hx₁x₂ hij.symm)
      | 0, 3 => exact False.elim (hx₁y₂ hij)
      | 3, 0 => exact False.elim (hx₁y₂ hij.symm)
      | 0, 4 => exact False.elim (hx₁x₃ hij)
      | 4, 0 => exact False.elim (hx₁x₃ hij.symm)
      | 0, 5 => exact False.elim (hx₁y₃ hij)
      | 5, 0 => exact False.elim (hx₁y₃ hij.symm)
      | 0, 6 => exact False.elim (hx₁z hij)
      | 6, 0 => exact False.elim (hx₁z hij.symm)
      | 1, 2 => exact False.elim (hy₁x₂ hij)
      | 2, 1 => exact False.elim (hy₁x₂ hij.symm)
      | 1, 3 => exact False.elim (hy₁y₂ hij)
      | 3, 1 => exact False.elim (hy₁y₂ hij.symm)
      | 1, 4 => exact False.elim (hy₁x₃ hij)
      | 4, 1 => exact False.elim (hy₁x₃ hij.symm)
      | 1, 5 => exact False.elim (hy₁y₃ hij)
      | 5, 1 => exact False.elim (hy₁y₃ hij.symm)
      | 1, 6 => exact False.elim (hy₁z hij)
      | 6, 1 => exact False.elim (hy₁z hij.symm)
      | 2, 3 => exact False.elim (hxy₂ hij)
      | 3, 2 => exact False.elim (hxy₂ hij.symm)
      | 2, 4 => exact False.elim (hx₂x₃ hij)
      | 4, 2 => exact False.elim (hx₂x₃ hij.symm)
      | 2, 5 => exact False.elim (hx₂y₃ hij)
      | 5, 2 => exact False.elim (hx₂y₃ hij.symm)
      | 2, 6 => exact False.elim (hx₂z hij)
      | 6, 2 => exact False.elim (hx₂z hij.symm)
      | 3, 4 => exact False.elim (hy₂x₃ hij)
      | 4, 3 => exact False.elim (hy₂x₃ hij.symm)
      | 3, 5 => exact False.elim (hy₂y₃ hij)
      | 5, 3 => exact False.elim (hy₂y₃ hij.symm)
      | 3, 6 => exact False.elim (hy₂z hij)
      | 6, 3 => exact False.elim (hy₂z hij.symm)
      | 4, 5 => exact False.elim (hxy₃ hij)
      | 5, 4 => exact False.elim (hxy₃ hij.symm)
      | 4, 6 => exact False.elim (hx₃z hij)
      | 6, 4 => exact False.elim (hx₃z hij.symm)
      | 5, 6 => exact False.elim (hy₃z hij)
      | 6, 5 => exact False.elim (hy₃z hij.symm)
      | _ + 7, _ => omega
      | _, _ + 7 => omega
    exact Fin.ext hval
  set t₁₂ := swapPair P₁ * swapPair P₂
  set t₁₃ := swapPair P₁ * swapPair P₃
  set t₂₃ := swapPair P₂ * swapPair P₃
  have hw_supp : w.support = {x₁, x₂, x₃, z} := by
    symm; refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · rw [hwdt.card_support_eq_four]
      have hc : ({x₁, x₂, x₃, z} : Finset α).card = 4 := by
        simp [hx₁x₂, hx₁x₃, hx₁z, hx₂x₃, hx₂z, hx₃z]
      omega
  have hconj_supp : ∀ g : Perm α, (g * w * g⁻¹).support = w.support.image g := fun g ↦ by
    ext u; simp only [mem_support, Perm.mul_apply, mem_image]
    exact ⟨fun h ↦ ⟨g⁻¹ u, fun h1 ↦ h (by rw [h1]; exact Equiv.apply_symm_apply g u),
        Equiv.apply_symm_apply g u⟩,
      fun ⟨v, hv, heq⟩ h ↦ hv (by subst heq; simpa using g.injective h)⟩
  have ht₁₂_ev : t₁₂ x₁ = y₁ ∧ t₁₂ x₂ = y₂ ∧ t₁₂ x₃ = x₃ ∧ t₁₂ z = z := by
    have heq : t₁₂ = Equiv.swap x₁ y₁ * Equiv.swap x₂ y₂ := by
      simp only [t₁₂, swapPair_eq hxy₁ hP₁_eq, swapPair_eq hxy₂ hP₂_eq]
    have hd := doubleSwap_apply_eq hxy₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hxy₂
    rw [heq]
    exact ⟨hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2 _ hx₁x₃.symm hy₁x₃.symm hx₂x₃.symm hy₂x₃.symm,
      hd.2.2.2.2.2 _ hx₁z.symm hy₁z.symm hx₂z.symm hy₂z.symm⟩
  have ht₁₃_ev : t₁₃ x₁ = y₁ ∧ t₁₃ x₂ = x₂ ∧ t₁₃ x₃ = y₃ ∧ t₁₃ z = z := by
    have heq : t₁₃ = Equiv.swap x₁ y₁ * Equiv.swap x₃ y₃ := by
      simp only [t₁₃, swapPair_eq hxy₁ hP₁_eq, swapPair_eq hxy₃ hP₃_eq]
    have hd := doubleSwap_apply_eq hxy₁ hx₁x₃ hx₁y₃ hy₁x₃ hy₁y₃ hxy₃
    rw [heq]
    exact ⟨hd.2.1, hd.2.2.2.2.2 _ hx₁x₂.symm hy₁x₂.symm hx₂x₃ hx₂y₃, hd.2.2.2.1,
      hd.2.2.2.2.2 _ hx₁z.symm hy₁z.symm hx₃z.symm hy₃z.symm⟩
  have ht₂₃_ev : t₂₃ x₁ = x₁ ∧ t₂₃ x₂ = y₂ ∧ t₂₃ x₃ = y₃ ∧ t₂₃ z = z := by
    have heq : t₂₃ = Equiv.swap x₂ y₂ * Equiv.swap x₃ y₃ := by
      simp only [t₂₃, swapPair_eq hxy₂ hP₂_eq, swapPair_eq hxy₃ hP₃_eq]
    have hd := doubleSwap_apply_eq hxy₂ hx₂x₃ hx₂y₃ hy₂x₃ hy₂y₃ hxy₃
    rw [heq]
    exact ⟨hd.2.2.2.2.2 _ hx₁x₂ hx₁y₂ hx₁x₃ hx₁y₃, hd.2.1, hd.2.2.2.1,
      hd.2.2.2.2.2 _ hx₂z.symm hy₂z.symm hx₃z.symm hy₃z.symm⟩
  have himg4 : ∀ a₁ a₂ a₃ a₄ : Fin 7,
      ({a₁, a₂, a₃, a₄} : Finset (Fin 7)).image pts = {pts a₁, pts a₂, pts a₃, pts a₄} := by
    intro a₁ a₂ a₃ a₄; simp only [image_insert, image_singleton]
  have hunion_pair : ∀ a₁ a₂ b₁ b₂ : α,
      ({a₁, a₂} : Finset α) ∪ {b₁, b₂} = {a₁, a₂, b₁, b₂} := fun _ _ _ _ ↦ by
    ext u; simp only [mem_union, mem_insert, mem_singleton]; tauto
  refine fano_seven_contradiction hG hcard hno3 hno5 hpts_inj (fun i ↦ ?_)
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    refine ⟨t₁₂, hpairG P₁ hP₁' P₂ hP₂' h12, (hpair_dt P₁ hP₁' P₂ hP₂' h12).2, ?_⟩
    rw [(hpair_dt P₁ hP₁' P₂ hP₂' h12).1, hP₁_eq, hP₂_eq, hunion_pair]
    change _ = Finset.image pts {0, 1, 2, 3}; rw [himg4]; rfl
  | 1, _ =>
    refine ⟨t₁₃, hpairG P₁ hP₁' P₃ hP₃' h13, (hpair_dt P₁ hP₁' P₃ hP₃' h13).2, ?_⟩
    rw [(hpair_dt P₁ hP₁' P₃ hP₃' h13).1, hP₁_eq, hP₃_eq, hunion_pair]
    change _ = Finset.image pts {0, 1, 4, 5}; rw [himg4]; rfl
  | 2, _ =>
    refine ⟨t₂₃, hpairG P₂ hP₂' P₃ hP₃' h23, (hpair_dt P₂ hP₂' P₃ hP₃' h23).2, ?_⟩
    rw [(hpair_dt P₂ hP₂' P₃ hP₃' h23).1, hP₂_eq, hP₃_eq, hunion_pair]
    change _ = Finset.image pts {2, 3, 4, 5}; rw [himg4]; rfl
  | 3, _ =>
    refine ⟨w, hwG, hwdt, ?_⟩
    rw [hw_supp]; change _ = Finset.image pts {0, 2, 4, 6}; rw [himg4]; rfl
  | 4, _ =>
    refine ⟨t₁₂ * w * t₁₂⁻¹,
      mul_mem (mul_mem (hpairG P₁ hP₁' P₂ hP₂' h12) hwG) (inv_mem (hpairG P₁ hP₁' P₂ hP₂' h12)),
      hwdt.conj t₁₂, ?_⟩
    rw [hconj_supp, hw_supp, image_insert, image_insert, image_insert, image_singleton,
      ht₁₂_ev.1, ht₁₂_ev.2.1, ht₁₂_ev.2.2.1, ht₁₂_ev.2.2.2]
    change _ = Finset.image pts {1, 3, 4, 6}; rw [himg4]; rfl
  | 5, _ =>
    refine ⟨t₁₃ * w * t₁₃⁻¹,
      mul_mem (mul_mem (hpairG P₁ hP₁' P₃ hP₃' h13) hwG) (inv_mem (hpairG P₁ hP₁' P₃ hP₃' h13)),
      hwdt.conj t₁₃, ?_⟩
    rw [hconj_supp, hw_supp, image_insert, image_insert, image_insert, image_singleton,
      ht₁₃_ev.1, ht₁₃_ev.2.1, ht₁₃_ev.2.2.1, ht₁₃_ev.2.2.2]
    change _ = Finset.image pts {1, 2, 5, 6}; rw [himg4]; rfl
  | 6, _ =>
    refine ⟨t₂₃ * w * t₂₃⁻¹,
      mul_mem (mul_mem (hpairG P₂ hP₂' P₃ hP₃' h23) hwG) (inv_mem (hpairG P₂ hP₂' P₃ hP₃' h23)),
      hwdt.conj t₂₃, ?_⟩
    rw [hconj_supp, hw_supp, image_insert, image_insert, image_insert, image_singleton,
      ht₂₃_ev.1, ht₂₃_ev.2.1, ht₂₃_ev.2.2.1, ht₂₃_ev.2.2.2]
    change _ = Finset.image pts {0, 3, 5, 6}; rw [himg4]; rfl
  | _ + 7, hn => omega

/-- **Shared-transposition exclusion**: a finite primitive permutation group of degree
at least $9$ containing no $3$-cycles and no $5$-cycles cannot contain two distinct double
transpositions sharing a transposition. -/
theorem not_exists_shared_swap_of_isPreprimitive {G : Subgroup (Perm α)} (hG : IsPreprimitive G α)
    (hcard : 9 ≤ Fintype.card α) (hno3 : ∀ σ ∈ G, ¬ σ.IsThreeCycle)
    (hno5 : ∀ σ ∈ G, ¬ (σ.IsCycle ∧ σ.support.card = 5)) :
    ¬ ∃ a b c d e f : α, a ≠ b ∧ c ≠ d ∧ e ≠ f ∧
      Equiv.swap a b * Equiv.swap c d ∈ G ∧
      Equiv.swap a b * Equiv.swap e f ∈ G ∧
      (Equiv.swap a b * Equiv.swap c d).IsDoubleTransposition ∧
      (Equiv.swap a b * Equiv.swap e f).IsDoubleTransposition ∧
      Equiv.swap a b * Equiv.swap c d ≠ Equiv.swap a b * Equiv.swap e f := by
  rintro ⟨a, b, c, d, e, f, hab, hcd, hef, hyG, hzG, hydt, hzdt, hyz_ne⟩
  have hdisj_of_dt : ∀ {p q r s : α}, p ≠ q → r ≠ s →
      (Equiv.swap p q * Equiv.swap r s).IsDoubleTransposition →
      _root_.Disjoint ({p, q} : Finset α) {r, s} := fun {p q r s} hpq hrs hdt ↦ by
    have hsub : (Equiv.swap p q * Equiv.swap r s).support ⊆ ({p, q} ∪ {r, s} : Finset α) := by
      intro x hx; rw [mem_support, Perm.mul_apply] at hx
      by_contra hnot
      simp only [mem_union, mem_insert, mem_singleton, not_or] at hnot
      rw [Equiv.swap_apply_of_ne_of_ne hnot.2.1 hnot.2.2,
        Equiv.swap_apply_of_ne_of_ne hnot.1.1 hnot.1.2] at hx
      exact hx rfl
    have h4 := hdt.card_support_eq_four
    have hle := (card_union_le ({p, q} : Finset α) {r, s}).trans
      (by rw [card_pair hpq, card_pair hrs])
    have hge := h4 ▸ card_le_card hsub
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have := card_union_add_card_inter ({p, q} : Finset α) {r, s}
    rw [card_pair hpq, card_pair hrs] at this; omega
  have hy_disj := hdisj_of_dt hab hcd hydt
  have hz_disj := hdisj_of_dt hab hef hzdt
  have hy_supp : (Equiv.swap a b * Equiv.swap c d).support = {a, b} ∪ {c, d} := by
    have h := (support_swapPair_mul_swapPair (card_pair hab) (card_pair hcd) hy_disj).1
    rwa [swapPair_eq hab rfl, swapPair_eq hcd rfl] at h
  have hz_supp : (Equiv.swap a b * Equiv.swap e f).support = {a, b} ∪ {e, f} := by
    have h := (support_swapPair_mul_swapPair (card_pair hab) (card_pair hef) hz_disj).1
    rwa [swapPair_eq hab rfl, swapPair_eq hef rfl] at h
  have hcd_ef_disj : _root_.Disjoint ({c, d} : Finset α) {e, f} := by
    have hov := card_inter_eq_zero_or_two_or_four hno3 hno5 hyG hzG hydt hzdt
    have hab_sub : ({a, b} : Finset α) ⊆
        (Equiv.swap a b * Equiv.swap c d).support ∩ (Equiv.swap a b * Equiv.swap e f).support := by
      rw [hy_supp, hz_supp]; exact subset_inter subset_union_left subset_union_left
    have hge2 : 2 ≤ ((Equiv.swap a b * Equiv.swap c d).support ∩
        (Equiv.swap a b * Equiv.swap e f).support).card := by
      rw [← card_pair hab]; exact card_le_card hab_sub
    rcases hov with h0 | h2 | h4
    · omega
    · rw [Finset.disjoint_iff_inter_eq_empty]
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxc hxe
      have heq : (Equiv.swap a b * Equiv.swap c d).support ∩
          (Equiv.swap a b * Equiv.swap e f).support = {a, b} :=
        (eq_of_subset_of_card_le hab_sub (by rw [card_pair hab, h2])).symm
      have hx_in : x ∈ ({a, b} : Finset α) := by
        rw [← heq, hy_supp, hz_supp]
        exact mem_inter.mpr ⟨mem_union_right _ hxc, mem_union_right _ hxe⟩
      exact Finset.disjoint_left.mp hy_disj hx_in hxc
    · have hsupp_eq : (Equiv.swap a b * Equiv.swap c d).support =
          (Equiv.swap a b * Equiv.swap e f).support :=
        (eq_of_subset_of_card_le inter_subset_left
          (by rw [h4, hydt.card_support_eq_four])).symm.trans
          (eq_of_subset_of_card_le inter_subset_right
            (by rw [h4, hzdt.card_support_eq_four]))
      rw [hy_supp, hz_supp] at hsupp_eq
      have hcd_eq : ({c, d} : Finset α) = {e, f} := by
        ext x
        have hx1 : x ∈ ({a, b} ∪ {c, d} : Finset α) ↔ x ∈ ({a, b} ∪ {e, f} : Finset α) := by
          rw [hsupp_eq]
        exact ⟨fun hxc ↦ (mem_union.mp (hx1.mp (mem_union_right _ hxc))).resolve_left
            (Finset.disjoint_right.mp hy_disj hxc),
          fun hxe ↦ (mem_union.mp (hx1.mpr (mem_union_right _ hxe))).resolve_left
            (Finset.disjoint_right.mp hz_disj hxe)⟩
      have hsw : Equiv.swap c d = Equiv.swap e f := by
        rw [← swapPair_eq hcd rfl, ← swapPair_eq hef rfl, hcd_eq]
      exact False.elim (hyz_ne (by rw [hsw]))
  let Valid (ℱ : Finset (Finset α)) : Prop :=
    3 ≤ ℱ.card ∧ (∀ P ∈ ℱ, P.card = 2) ∧
    (ℱ : _root_.Set (Finset α)).PairwiseDisjoint id ∧
    (∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → swapPair P * swapPair Q ∈ G)
  have hex_valid : ∃ ℱ : Finset (Finset α), Valid ℱ := by
    have hne_of_disj : ∀ {P Q : Finset α}, P.card = 2 → _root_.Disjoint P Q → P ≠ Q :=
      fun {P _} hP hd heq ↦ by
        subst heq
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < P.card)
        exact Finset.disjoint_left.mp hd hu hu
    refine ⟨{{a, b}, {c, d}, {e, f}}, ?_, ?_, ?_, ?_⟩
    · simp [hne_of_disj (card_pair hab) hy_disj, hne_of_disj (card_pair hab) hz_disj,
        hne_of_disj (card_pair hcd) hcd_ef_disj]
    · intro P hP; simp only [mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact card_pair hab
      · exact card_pair hcd
      · exact card_pair hef
    · intro P hP Q hQ hPQ; simp only [mem_coe, mem_insert, mem_singleton] at hP hQ
      rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
      · exact False.elim (hPQ rfl)
      · exact hy_disj
      · exact hz_disj
      · exact hy_disj.symm
      · exact False.elim (hPQ rfl)
      · exact hcd_ef_disj
      · exact hz_disj.symm
      · exact hcd_ef_disj.symm
      · exact False.elim (hPQ rfl)
    · intro P hP Q hQ hPQ; simp only [mem_insert, mem_singleton] at hP hQ
      have hyz_mul : Equiv.swap c d * Equiv.swap e f ∈ G := by
        have hcomm := commute_swapPair_of_disjoint (card_pair hab) (card_pair hcd) hy_disj
        rw [swapPair_eq hab rfl, swapPair_eq hcd rfl] at hcomm
        have heq : Equiv.swap c d * Equiv.swap e f =
            (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap e f) := by
          rw [mul_assoc, ← mul_assoc (Equiv.swap c d), hcomm.symm, ← mul_assoc,
            ← mul_assoc (Equiv.swap a b), Equiv.swap_mul_self, one_mul]
        rw [heq]; exact mul_mem hyG hzG
      rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
      · exact False.elim (hPQ rfl)
      · rwa [swapPair_eq hab rfl, swapPair_eq hcd rfl]
      · rwa [swapPair_eq hab rfl, swapPair_eq hef rfl]
      · rw [commute_swapPair_of_disjoint (card_pair hcd) (card_pair hab) hy_disj.symm,
          swapPair_eq hab rfl, swapPair_eq hcd rfl]; exact hyG
      · exact False.elim (hPQ rfl)
      · rwa [swapPair_eq hcd rfl, swapPair_eq hef rfl]
      · rw [commute_swapPair_of_disjoint (card_pair hef) (card_pair hab) hz_disj.symm,
          swapPair_eq hab rfl, swapPair_eq hef rfl]; exact hzG
      · rw [commute_swapPair_of_disjoint (card_pair hef) (card_pair hcd) hcd_ef_disj.symm,
          swapPair_eq hcd rfl, swapPair_eq hef rfl]; exact hyz_mul
      · exact False.elim (hPQ rfl)
  classical
  let validFinset : Finset (Finset (Finset α)) := Finset.univ.filter Valid
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image validFinset Finset.card
    (let ⟨ℱ₀, hℱ₀⟩ := hex_valid; ⟨ℱ₀, mem_filter.mpr ⟨mem_univ _, hℱ₀⟩⟩)
  rcases (mem_filter.mp hℱ_mem).2 with ⟨hk3, hP2, hdisj, hpairG⟩
  set U := ℱ.biUnion id
  have hU_card : U.card = 2 * ℱ.card := by
    rw [card_biUnion (fun P hP Q hQ hne ↦ hdisj hP hQ hne)]
    calc ∑ P ∈ ℱ, (id P).card = ∑ _P ∈ ℱ, 2 := sum_congr rfl (fun P hP ↦ hP2 P hP)
      _ = 2 * ℱ.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hpair_dt : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q →
      (swapPair P * swapPair Q).support = P ∪ Q ∧
        (swapPair P * swapPair Q).IsDoubleTransposition := fun P hP Q hQ hPQ ↦
    support_swapPair_mul_swapPair (hP2 P hP) (hP2 Q hQ) (hdisj hP hQ hPQ)
  have hhit_one_all : ∀ w ∈ G, w.IsDoubleTransposition → ∀ P ∈ ℱ, (w.support ∩ P).card = 1 →
      ∀ Q ∈ ℱ, (w.support ∩ Q).card = 1 := by
    intro w hwG hwdt P hP h1 Q hQ
    by_cases hPQ : P = Q
    · rwa [← hPQ]
    · have hov := card_inter_eq_zero_or_two_or_four hno3 hno5 hwG (hpairG P hP Q hQ hPQ)
        hwdt (hpair_dt P hP Q hQ hPQ).2
      have hsplit : (w.support ∩ (swapPair P * swapPair Q).support).card =
          (w.support ∩ P).card + (w.support ∩ Q).card := by
        rw [(hpair_dt P hP Q hQ hPQ).1, inter_union_distrib_left, card_union_of_disjoint]
        exact (hdisj hP hQ hPQ).mono inter_subset_right inter_subset_right
      have hQ_le : (w.support ∩ Q).card ≤ 2 :=
        (card_le_card inter_subset_right).trans_eq (hP2 Q hQ)
      omega
  by_cases hU_full : U.card = Fintype.card α
  · -- Full-cover case: `U = univ`, so `ℱ.card ≥ 5`.
    have hk5 : 5 ≤ ℱ.card := by omega
    obtain ⟨P₀, hP₀⟩ := card_pos.mp (by omega : 0 < ℱ.card)
    have hnot_block : ¬ IsBlock G (P₀ : _root_.Set α) := fun hB ↦ by
      rcases hB.subsingleton_or_eq_univ with hsub | huniv
      · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hP2 P₀ hP₀)
        exact huv (hsub (by simp) (by simp))
      · have : P₀ = Finset.univ := Finset.coe_injective (by simpa using huniv)
        have h2 := hP2 P₀ hP₀; rw [this, card_univ] at h2; omega
    rw [isBlock_iff_smul_eq_of_mem] at hnot_block
    push Not at hnot_block
    obtain ⟨g, x₀, hx₀P₀, hgx₀P₀, hneq⟩ := hnot_block
    set gP₀ : Finset α := P₀.image (g : Perm α)
    have hgP₀_card : gP₀.card = 2 := by
      rw [card_image_of_injective _ (g : Perm α).injective, hP2 P₀ hP₀]
    have hgP₀_inter : (gP₀ ∩ P₀).card = 1 := by
      have hge1 : 1 ≤ (gP₀ ∩ P₀).card := card_pos.mpr
        ⟨(g : Perm α) x₀, mem_inter.mpr ⟨mem_image_of_mem _ hx₀P₀, hgx₀P₀⟩⟩
      have hle2 : (gP₀ ∩ P₀).card ≤ 2 := (card_le_card inter_subset_right).trans_eq (hP2 P₀ hP₀)
      have hne2 : (gP₀ ∩ P₀).card ≠ 2 := fun h2 ↦ by
        have hsub : P₀ ⊆ gP₀ := by
          have hEq : gP₀ ∩ P₀ = P₀ :=
            eq_of_subset_of_card_le inter_subset_right (by rw [h2, hP2 P₀ hP₀])
          rw [← hEq]; exact inter_subset_left
        have heq : gP₀ = P₀ := (eq_of_subset_of_card_le hsub (by rw [hgP₀_card, hP2 P₀ hP₀])).symm
        apply hneq; ext z
        simpa [gP₀, _root_.Set.mem_smul_set, Subgroup.smul_def, Perm.smul_def] using
          congrArg (fun S : Finset α ↦ z ∈ S) heq
      omega
    obtain ⟨P₁, hP₁e, P₂, hP₂e, hP₁P₂⟩ := one_lt_card.mp
      (by rw [card_erase_of_mem hP₀]; omega : 1 < (ℱ.erase P₀).card)
    have hP₁ : P₁ ∈ ℱ := mem_of_mem_erase hP₁e
    have hP₂ : P₂ ∈ ℱ := mem_of_mem_erase hP₂e
    obtain ⟨y₀, hy₀⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter P₀ gP₀
      rw [inter_comm, hgP₀_inter, hP2 P₀ hP₀] at this; omega : 0 < (P₀ \ gP₀).card)
    have hmust : ∀ P ∈ ℱ, P₀ ≠ P → y₀ ∈ P.image (g : Perm α) := by
      intro P hP hP₀P
      set gP : Perm α := g.1
      set w := gP * (swapPair P₀ * swapPair P) * gP⁻¹
      have hwG : w ∈ G := mul_mem (mul_mem g.2 (hpairG P₀ hP₀ P hP hP₀P)) (inv_mem g.2)
      have hwdt : w.IsDoubleTransposition := (hpair_dt P₀ hP₀ P hP hP₀P).2.conj gP
      have hw_supp : w.support = gP₀ ∪ P.image gP := by
        ext z
        have h1 : z ∈ w.support ↔ gP⁻¹ z ∈ (swapPair P₀ * swapPair P).support := by
          simp only [w, mem_support, Perm.mul_apply]
          exact ⟨fun h heq ↦ h (by rw [heq]; exact Equiv.apply_symm_apply gP z),
            fun h heq ↦ h (by
              simpa using gP.injective (heq.trans (Equiv.apply_symm_apply gP z).symm))⟩
        rw [h1, (hpair_dt P₀ hP₀ P hP hP₀P).1, mem_union, mem_union, mem_image, mem_image]
        exact ⟨fun h ↦ h.imp (fun hu ↦ ⟨_, hu, Equiv.apply_symm_apply gP z⟩)
            (fun hu ↦ ⟨_, hu, Equiv.apply_symm_apply gP z⟩),
          fun h ↦ h.imp (fun ⟨u, hu, heq⟩ ↦ by subst heq; simpa [gP] using hu)
            (fun ⟨u, hu, heq⟩ ↦ by subst heq; simpa [gP] using hu)⟩
      by_contra hy₀_notP
      have hcard1 : (w.support ∩ P₀).card = 1 := by
        have heq : w.support ∩ P₀ = gP₀ ∩ P₀ := by
          ext z; simp only [hw_supp, mem_inter, mem_union]
          constructor
          · rintro ⟨hz | hz, hzP₀⟩
            · exact ⟨hz, hzP₀⟩
            · by_cases hzg : z ∈ gP₀
              · exact ⟨hzg, hzP₀⟩
              · have hsd : (P₀ \ gP₀).card = 1 := by
                  have := card_sdiff_add_card_inter P₀ gP₀
                  rw [inter_comm, hgP₀_inter, hP2 P₀ hP₀] at this; omega
                obtain ⟨u, hu⟩ := card_eq_one.mp hsd
                have hzy : z = y₀ := (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨hzP₀, hzg⟩)).trans
                  (mem_singleton.mp (hu ▸ hy₀)).symm
                exact False.elim (hy₀_notP (hzy ▸ hz))
          · rintro ⟨hzg, hzP₀⟩; exact ⟨Or.inl hzg, hzP₀⟩
        rw [heq, hgP₀_inter]
      have hall := hhit_one_all w hwG hwdt P₀ hP₀ hcard1
      have hsum : (ℱ.biUnion (fun Q ↦ w.support ∩ Q)).card = ℱ.card := by
        have hd_sub : (ℱ : _root_.Set (Finset α)).PairwiseDisjoint (fun Q ↦ w.support ∩ Q) :=
          fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ (hdisj hQ₁ hQ₂ hne).mono inter_subset_right inter_subset_right
        rw [card_biUnion hd_sub, sum_congr rfl (fun Q hQ ↦ hall Q hQ),
          sum_const, smul_eq_mul, mul_one]
      have hsub : ℱ.biUnion (fun Q ↦ w.support ∩ Q) ⊆ w.support := by
        intro z hz; rw [mem_biUnion] at hz; rcases hz with ⟨Q, _, hQ⟩; exact (mem_inter.mp hQ).1
      have hle4 := (card_le_card hsub).trans_eq hwdt.card_support_eq_four
      omega
    obtain ⟨u₁, hu₁, heq₁⟩ := mem_image.mp (hmust P₁ hP₁ (ne_of_mem_erase hP₁e).symm)
    obtain ⟨u₂, hu₂, heq₂⟩ := mem_image.mp (hmust P₂ hP₂ (ne_of_mem_erase hP₂e).symm)
    exact Finset.disjoint_left.mp (hdisj hP₁ hP₂ hP₁P₂) hu₁
      (((g : Perm α).injective (heq₁.trans heq₂.symm)) ▸ hu₂)
  · -- Proper-subset case: `U.card < Fintype.card α`.
    have hU_lt : U.card < Fintype.card α := Nat.lt_of_le_of_ne (card_le_univ U) hU_full
    obtain ⟨w, hwG, hwdt, hwin, hwout⟩ := exists_conj_straddle_of_isPreprimitive hG hyG hydt
      (by omega : 1 < U.card) hU_lt
    by_cases hhit1 : ∃ P ∈ ℱ, (w.support ∩ P).card = 1
    · rcases hhit1 with ⟨P₁, hP₁, hP₁_1⟩
      exact fano_hit_one_contradiction hG hcard hno3 hno5 hP2 hdisj hpairG hpair_dt
        hwG hwdt hwout (hhit_one_all w hwG hwdt P₁ hP₁ hP₁_1) hk3
    · -- Every `P ∈ ℱ` meets `w.support` in `0` or `2` points: extend `ℱ` by `w.support \ U`.
      push Not at hhit1
      have h02 : ∀ P ∈ ℱ, (w.support ∩ P).card = 0 ∨ (w.support ∩ P).card = 2 := by
        intro P hP
        have hle : (w.support ∩ P).card ≤ 2 := (card_le_card inter_subset_right).trans_eq (hP2 P hP)
        have := hhit1 P hP; omega
      obtain ⟨u₀, hu₀⟩ := hwin
      rw [mem_inter] at hu₀
      obtain ⟨P₁, hP₁, hu₀P₁⟩ := mem_biUnion.mp hu₀.2
      have hP₁_card2 : (w.support ∩ P₁).card = 2 := by
        rcases h02 P₁ hP₁ with h0 | h2
        · exact False.elim (notMem_empty u₀ ((card_eq_zero.mp h0) ▸ mem_inter.mpr ⟨hu₀.1, hu₀P₁⟩))
        · exact h2
      have hP₁_sub : P₁ ⊆ w.support := by
        have hEq : w.support ∩ P₁ = P₁ :=
          eq_of_subset_of_card_le inter_subset_right (by rw [hP₁_card2, hP2 P₁ hP₁])
        rw [← hEq]; exact inter_subset_left
      have hP₁_only : ∀ P ∈ ℱ, P ≠ P₁ → _root_.Disjoint w.support P := by
        intro P hP hne
        rcases h02 P hP with h0 | h2
        · rwa [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        · have hsub : P ⊆ w.support := by
            have hEq : w.support ∩ P = P :=
              eq_of_subset_of_card_le inter_subset_right (by rw [h2, hP2 P hP])
            rw [← hEq]; exact inter_subset_left
          have h4 : (P₁ ∪ P).card = 4 := by
            have hd : _root_.Disjoint P₁ P := hdisj hP₁ hP hne.symm
            rw [card_union_of_disjoint hd, hP2 P₁ hP₁, hP2 P hP]
          have hsubU : P₁ ∪ P ⊆ w.support ∩ U := by
            intro x hx; rw [mem_union] at hx
            rcases hx with hx | hx
            · exact mem_inter.mpr ⟨hP₁_sub hx, mem_biUnion.mpr ⟨P₁, hP₁, hx⟩⟩
            · exact mem_inter.mpr ⟨hsub hx, mem_biUnion.mpr ⟨P, hP, hx⟩⟩
          have htot := card_sdiff_add_card_inter w.support U
          have hpos := card_pos.mpr hwout
          have h4le := h4 ▸ card_le_card hsubU
          rw [hwdt.card_support_eq_four] at htot; omega
      have hwin_eq : w.support ∩ U = P₁ := by
        ext x; simp only [mem_inter, U, mem_biUnion, id_eq]
        constructor
        · rintro ⟨hxw, P, hP, hxP⟩
          by_cases hPP₁ : P = P₁
          · rwa [← hPP₁]
          · exact False.elim (Finset.disjoint_left.mp (hP₁_only P hP hPP₁) hxw hxP)
        · intro hxP₁; exact ⟨hP₁_sub hxP₁, P₁, hP₁, hxP₁⟩
      set Q_new := w.support \ U
      have hQ_card : Q_new.card = 2 := by
        have htot := card_sdiff_add_card_inter w.support U
        change Q_new.card + (w.support ∩ U).card = w.support.card at htot
        rw [hwin_eq, hP2 P₁ hP₁, hwdt.card_support_eq_four] at htot; omega
      have hQ_disj : ∀ P ∈ ℱ, _root_.Disjoint Q_new P := fun P hP ↦
        Finset.disjoint_left.mpr fun x hxQ hxP ↦ (mem_sdiff.mp hxQ).2 (mem_biUnion.mpr ⟨P, hP, hxP⟩)
      have hQ_not_in : Q_new ∉ ℱ := fun hQ ↦ by
        obtain ⟨x, hx⟩ := hwout
        exact Finset.disjoint_left.mp (hQ_disj Q_new hQ) hx hx
      obtain ⟨p₁, p₂, hp12, hP₁_eq⟩ := card_eq_two.mp (hP2 P₁ hP₁)
      obtain ⟨q₁, q₂, hq12, hQ_eq⟩ := card_eq_two.mp hQ_card
      have hp1w : p₁ ∈ w.support := hP₁_sub (by rw [hP₁_eq]; simp)
      have hp2w : p₂ ∈ w.support := hP₁_sub (by rw [hP₁_eq]; simp)
      have hq1w : q₁ ∈ w.support :=
        (mem_sdiff.mp (show q₁ ∈ Q_new by rw [hQ_eq]; simp)).1
      have hq2w : q₂ ∈ w.support :=
        (mem_sdiff.mp (show q₂ ∈ Q_new by rw [hQ_eq]; simp)).1
      have hw_supp_eq : w.support = {p₁, p₂, q₁, q₂} := by
        have : w.support = P₁ ∪ Q_new := by
          ext x; by_cases hx : x ∈ U
          · simp [Q_new, ← hwin_eq]
          · simp [Q_new, hx, show x ∉ P₁ from fun h ↦ hx (mem_biUnion.mpr ⟨P₁, hP₁, h⟩)]
        rw [this, hP₁_eq, hQ_eq]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
      have hdisj_pq := (hQ_disj P₁ hP₁).symm
      have hne_pq : ∀ x ∈ ({p₁, p₂} : Finset α), ∀ y ∈ ({q₁, q₂} : Finset α), x ≠ y :=
        fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj_pq (hP₁_eq ▸ hx) (hQ_eq ▸ hxy ▸ hy)
      have hp1q1 := hne_pq p₁ (by simp) q₁ (by simp)
      have hp1q2 := hne_pq p₁ (by simp) q₂ (by simp)
      have hp2q1 := hne_pq p₂ (by simp) q₁ (by simp)
      have hp2q2 := hne_pq p₂ (by simp) q₂ (by simp)
      obtain ⟨P₂, hP₂e⟩ := card_pos.mp
        (by rw [card_erase_of_mem hP₁]; omega : 0 < (ℱ.erase P₁).card)
      have hP₂ : P₂ ∈ ℱ := mem_of_mem_erase hP₂e
      have hP₂P₁ : P₂ ≠ P₁ := ne_of_mem_erase hP₂e
      have hex_one : ∃ P ∈ ℱ, swapPair P * swapPair Q_new ∈ G := by
        by_cases hwp : w p₁ = p₂
        · refine ⟨P₁, hP₁, ?_⟩
          rw [swapPair_eq hp12 hP₁_eq, swapPair_eq hq12 hQ_eq]
          have hinv_w := hwdt.apply_apply
          have hwp2 : w p₂ = p₁ := by rw [← hwp, hinv_w]
          have hwq1 : w q₁ = q₂ := by
            have hmem : w q₁ ∈ w.support := by
              rw [mem_support, hinv_w q₁]; exact (mem_support.mp hq1w).symm
            rw [hw_supp_eq] at hmem; simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact False.elim (hp2q1 (show p₂ = q₁ by rw [← hwp, ← h, hinv_w]))
            · exact False.elim (hp1q1 (show p₁ = q₁ by rw [← hwp2, ← h, hinv_w]))
            · exact False.elim ((mem_support.mp hq1w) h)
            · exact h
          have hwq2 : w q₂ = q₁ := by rw [← hwq1, hinv_w]
          have heq_w : w = Equiv.swap p₁ p₂ * Equiv.swap q₁ q₂ := by
            have hd := doubleSwap_apply_eq hp12 hp1q1 hp1q2 hp2q1 hp2q2 hq12
            ext x
            by_cases h1 : x = p₁
            · subst h1; rw [hwp, hd.2.1]
            · by_cases h2 : x = p₂
              · subst h2; rw [hwp2, hd.2.2.1]
              · by_cases h3 : x = q₁
                · subst h3; rw [hwq1, hd.2.2.2.1]
                · by_cases h4 : x = q₂
                  · subst h4; rw [hwq2, hd.2.2.2.2.1]
                  · rw [notMem_support.mp (by rw [hw_supp_eq]; simp [h1, h2, h3, h4]),
                      hd.2.2.2.2.2 x h1 h2 h3 h4]
          exact heq_w ▸ hwG
        · refine ⟨P₂, hP₂, ?_⟩
          have hinv_w := hwdt.apply_apply
          have hwp1_mem : w p₁ ∈ ({q₁, q₂} : Finset α) := by
            have hmem : w p₁ ∈ w.support := by
              rw [mem_support, hinv_w p₁]; exact (mem_support.mp hp1w).symm
            rw [hw_supp_eq] at hmem; simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact False.elim ((mem_support.mp hp1w) h)
            · exact False.elim (hwp h)
            · simp [h]
            · simp [h]
          have hwp2_mem : w p₂ ∈ ({q₁, q₂} : Finset α) := by
            have hmem : w p₂ ∈ w.support := by
              rw [mem_support, hinv_w p₂]; exact (mem_support.mp hp2w).symm
            rw [hw_supp_eq] at hmem; simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact False.elim (hwp (by rw [← h, hinv_w]))
            · exact False.elim ((mem_support.mp hp2w) h)
            · simp [h]
            · simp [h]
          have hwp_eq_Q : ({w p₁, w p₂} : Finset α) = Q_new := by
            rw [hQ_eq]
            refine eq_of_subset_of_card_le ?_
              (by rw [card_pair (w.injective.ne hp12), card_pair hq12])
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hconj_mem : w * (swapPair P₁ * swapPair P₂) * w⁻¹ ∈ G :=
            mul_mem (mul_mem hwG (hpairG P₁ hP₁ P₂ hP₂ hP₂P₁.symm)) (inv_mem hwG)
          obtain ⟨r₁, r₂, hr12, hP₂_eq⟩ := card_eq_two.mp (hP2 P₂ hP₂)
          have hr1_fix : w r₁ = r₁ := notMem_support.mp
            (Finset.disjoint_right.mp (hP₁_only P₂ hP₂ hP₂P₁) (by rw [hP₂_eq]; simp))
          have hr2_fix : w r₂ = r₂ := notMem_support.mp
            (Finset.disjoint_right.mp (hP₁_only P₂ hP₂ hP₂P₁) (by rw [hP₂_eq]; simp))
          have hconj_eq : w * (swapPair P₁ * swapPair P₂) * w⁻¹ = swapPair P₂ * swapPair Q_new := by
            rw [swapPair_eq hp12 hP₁_eq, swapPair_eq hr12 hP₂_eq]
            have h1 : w * (Equiv.swap p₁ p₂ * Equiv.swap r₁ r₂) * w⁻¹ =
                (w * Equiv.swap p₁ p₂ * w⁻¹) * (w * Equiv.swap r₁ r₂ * w⁻¹) := by group
            rw [h1, conj_swap_eq, conj_swap_eq, hr1_fix, hr2_fix,
              ← swapPair_eq (w.injective.ne hp12) hwp_eq_Q.symm, ← swapPair_eq hr12 hP₂_eq]
            exact commute_swapPair_of_disjoint hQ_card (hP2 P₂ hP₂) (hQ_disj P₂ hP₂)
          exact hconj_eq ▸ hconj_mem
      rcases hex_one with ⟨P₀, hP₀, hP₀Q⟩
      have hall_Q : ∀ P ∈ ℱ, swapPair P * swapPair Q_new ∈ G := by
        intro P hP
        by_cases hPP₀ : P = P₀
        · rwa [hPP₀]
        · have hmul := mul_mem (hpairG P hP P₀ hP₀ hPP₀) hP₀Q
          have hsq : swapPair P₀ * swapPair P₀ = 1 := by
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hP2 P₀ hP₀)
            rw [swapPair_eq huv rfl, Equiv.swap_mul_self]
          rwa [mul_assoc, ← mul_assoc (swapPair P₀), hsq, one_mul] at hmul
      have hnew_valid : Valid (insert Q_new ℱ) := by
        refine ⟨by rw [card_insert_of_notMem hQ_not_in]; omega, ?_, ?_, ?_⟩
        · intro P hP; rw [mem_insert] at hP
          rcases hP with rfl | hP
          · exact hQ_card
          · exact hP2 P hP
        · intro P hP Q hQ hPQ; simp only [mem_coe, mem_insert] at hP hQ
          rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
          · exact False.elim (hPQ rfl)
          · exact hQ_disj Q hQ
          · exact (hQ_disj P hP).symm
          · exact hdisj hP hQ hPQ
        · intro P hP Q hQ hPQ; rw [mem_insert] at hP hQ
          rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
          · exact False.elim (hPQ rfl)
          · rw [commute_swapPair_of_disjoint hQ_card (hP2 Q hQ) (hQ_disj Q hQ)]
            exact hall_Q Q hQ
          · exact hall_Q P hP
          · exact hpairG P hP Q hQ hPQ
      have hle_max := hℱ_max (insert Q_new ℱ) (mem_filter.mpr ⟨mem_univ _, hnew_valid⟩)
      rw [card_insert_of_notMem hQ_not_in] at hle_max; omega

end SharedSwap

end Equiv.Perm
