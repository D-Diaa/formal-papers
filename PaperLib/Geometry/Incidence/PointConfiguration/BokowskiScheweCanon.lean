module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweSearch

/-!
# Base-3 Family Canonicalization and Six-Point Partition Elimination

This module proves depth-indexed base-`3` canonicalization (`canonicalizeAtDepth`) around a
distinguished line `L_0` and contrapositive elimination of the `6`-point partition enumerator
`check6Sym`, verified under standard Lean axioms.

## Main definitions

* `tripleIdx`: triple index (`0`, `1`, or `2`) of a point within a family.
* `DepthEquiv`: depth-preserving equivalence of `Decomp M E` decompositions.
* `check6Sym`: `10`-branch enumerator partitioning `6` points into two triples `(t1, t2)`.

## Main results

* `tripleIdx_le_two`, `tripleIdx_eq_zero_iff`, `tripleIdx_eq_one_iff`,
  `tripleIdx_eq_two_of_mem`: range bound and triple-membership characterizations of `tripleIdx`.
* `canonicalizeAtDepth`: existence of a depth-equivalent decomposition minimizing the base-`3`
  family score at `depth`.
* `eq_tripleMask`, `check6Sym_eq_none`: `3`-bit mask reconstruction and contrapositive
  elimination of `check6Sym`.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

public section

namespace PaperLib.PointConfiguration

section Canon

/-! ### 1. Base-3 Canonicalization at Depth `depth` -/

/-- Triple index `∈ {0, 1, 2}` of point `q` in family `F` (`2` if in triple `2` or missing). -/
@[expose] def tripleIdx {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) : ℕ :=
  if (d.triples F 0).testBit q.1 then 0
  else if (d.triples F 1).testBit q.1 then 1
  else 2

/-- Public defining equation for `tripleIdx`. -/
theorem tripleIdx_def {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) :
    tripleIdx d F q =
      (if (d.triples F 0).testBit q.1 then 0
       else if (d.triples F 1).testBit q.1 then 1
       else 2) := rfl

theorem tripleIdx_le_two {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) :
    tripleIdx d F q ≤ 2 := by
  unfold tripleIdx; split_ifs <;> omega

@[simp] theorem tripleIdx_eq_zero_iff {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) :
    tripleIdx d F q = 0 ↔ (d.triples F 0).testBit q.1 = true := by
  unfold tripleIdx
  cases h0 : (d.triples F 0).testBit q.1
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    split_ifs <;> decide
  · simp

theorem tripleIdx_eq_one_iff {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) :
    tripleIdx d F q = 1 ↔ (d.triples F 1).testBit q.1 = true := by
  unfold tripleIdx
  cases h0 : (d.triples F 0).testBit q.1
  · cases h1 : (d.triples F 1).testBit q.1 <;> simp
  · simp only [↓reduceIte, zero_ne_one, false_iff]
    intro h1; exact d.triples_disj F 0 1 (by decide) q ⟨h0, h1⟩

theorem tripleIdx_eq_two_of_mem {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M)
    (hcov : (d.pm q).testBit F.1 = false) :
    tripleIdx d F q = 2 ↔ (d.triples F 2).testBit q.1 = true := by
  have ⟨k, hk⟩ := (d.triples_cover F q).mp hcov
  have hdisj := d.triples_disj F
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · change (d.triples F 0).testBit q.1 = true at hk
    have h2 : (d.triples F 2).testBit q.1 = false := by
      cases hc : (d.triples F 2).testBit q.1
      · rfl
      · exact absurd ⟨hk, hc⟩ (hdisj 0 2 (by decide) q)
    simp [tripleIdx, hk, h2]
  · change (d.triples F 1).testBit q.1 = true at hk
    have h0 : (d.triples F 0).testBit q.1 = false := by
      cases hc : (d.triples F 0).testBit q.1
      · rfl
      · exact absurd ⟨hc, hk⟩ (hdisj 0 1 (by decide) q)
    have h2 : (d.triples F 2).testBit q.1 = false := by
      cases hc : (d.triples F 2).testBit q.1
      · rfl
      · exact absurd ⟨hk, hc⟩ (hdisj 1 2 (by decide) q)
    simp [tripleIdx, h0, hk, h2]
  · change (d.triples F 2).testBit q.1 = true at hk
    have h0 : (d.triples F 0).testBit q.1 = false := by
      cases hc : (d.triples F 0).testBit q.1
      · rfl
      · exact absurd ⟨hc, hk⟩ (hdisj 0 2 (by decide) q)
    have h1 : (d.triples F 1).testBit q.1 = false := by
      cases hc : (d.triples F 1).testBit q.1
      · rfl
      · exact absurd ⟨hc, hk⟩ (hdisj 1 2 (by decide) q)
    simp [tripleIdx, h0, h1, hk]

/-- Base-3 positional score of family `F`'s triple assignment on points with `pm[q].bit F = 0`. -/
private def famScore {M E : ℕ} (d : Decomp M E) (F : Fin 4) : ℕ :=
  ∑ q : Fin M, if (d.pm q).testBit F.1 = false then tripleIdx d F q * 3 ^ (M - 1 - q.1) else 0

private lemma sum_two_mul_three_pow_lt (L : ℕ) :
    ∑ i ∈ Finset.range L, 2 * 3 ^ i < 3 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma permBits_one {N : ℕ} {x : ℕ} (hx : x < 2 ^ N) :
    permBits N (1 : Equiv.Perm (Fin N)) x = x := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < N
  · exact testBit_permBits N (1 : Equiv.Perm (Fin N)) x ⟨i, hi⟩
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (permBits_lt N 1 x)
      (Nat.pow_le_pow_right (by omega) (show N ≤ i by omega)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (show N ≤ i by omega)))
    rw [h1, h2]

/-- Valid depth-`depth` symmetry transformations fixing `em`, `pm`, and all triples at depths
`< depth`. -/
@[expose] def DepthEquiv {M E : ℕ} {hME : M = 9 + E} (d : Decomp M E)
    (ord : Fin 4 → Fin 4) (depth : ℕ) (d' : Decomp M E) : Prop :=
  DecompGood hME d' ∧
  d'.em = d.em ∧
  d'.pm = d.pm ∧
  ∀ j : Fin 4, j.1 < depth → ∀ k : Fin 3, d'.triples (ord j) k = d.triples (ord j) k

private lemma perm_one_symm {α : Type*} : (1 : Equiv.Perm α).symm = 1 := rfl

private lemma depthEquiv_swap_pts {M E : ℕ} {hME : M = 9 + E} {d d' : Decomp M E}
    {ord : Fin 4 → Fin 4} {depth pcol : ℕ} (hE : E ≤ 4)
    (hcol : ColSpec d ord depth pcol) (heq : DepthEquiv (hME := hME) d ord depth d')
    {x y : Fin M} (hcol_eq : colAt pcol y.1 = colAt pcol x.1) :
    let d'' := d'.relabel (Equiv.swap y x) 1 1 (fun _ ↦ 1)
    DepthEquiv (hME := hME) d ord depth d'' ∧
    ∀ F k (q : Fin M),
      (d''.triples F k).testBit q.1 = (d'.triples F k).testBit (Equiv.swap y x q).1 := by
  rcases colSpec_eq_imp hE hcol hcol_eq with ⟨hem_xy, hpm_xy, htr_xy⟩
  rcases heq with ⟨hg', hem', hpm', htr'⟩
  have hswap_symm : (Equiv.swap y x).symm = Equiv.swap y x := Equiv.symm_swap y x
  refine ⟨⟨hg'.relabel _ _ _ _, ?_, ?_, ?_⟩, fun F k q ↦ ?_⟩
  · funext q
    simp only [Decomp.relabel_em, Equiv.symm_swap, hem', permBits_one (d.em_lt _)]
    by_cases hqy : q = y
    · subst hqy; simp [hem_xy]
    · by_cases hqx : q = x
      · subst hqx; simp [hem_xy]
      · simp [Equiv.swap_apply_of_ne_of_ne hqy hqx]
  · funext q
    simp only [Decomp.relabel_pm, Equiv.symm_swap, hpm', permBits_one (d.pm_lt _)]
    by_cases hqy : q = y
    · subst hqy; simp [hpm_xy]
    · by_cases hqx : q = x
      · subst hqx; simp [hpm_xy]
      · simp [Equiv.swap_apply_of_ne_of_ne hqy hqx]
  · intro j hj k
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < M
    · simp only [Decomp.relabel_triples, perm_one_symm, Equiv.Perm.coe_one, id_eq]
      rw [testBit_permBits M (Equiv.swap y x) _ ⟨b, hb⟩, hswap_symm, htr' j hj k]
      set q : Fin M := ⟨b, hb⟩
      change (d.triples (ord j) k).testBit ((Equiv.swap y x) q).1 =
        (d.triples (ord j) k).testBit q.1
      by_cases hqy : q = y
      · subst hqy; simp [htr_xy j hj k]
      · by_cases hqx : q = x
        · subst hqx; simp [htr_xy j hj k]
        · simp [Equiv.swap_apply_of_ne_of_ne hqy hqx]
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le
        ((d'.relabel (Equiv.swap y x) 1 1 (fun _ ↦ 1)).triples_lt (ord j) k)
        (Nat.pow_le_pow_right (by omega) (show M ≤ b by omega)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.triples_lt (ord j) k)
        (Nat.pow_le_pow_right (by omega) (show M ≤ b by omega)))
      rw [h1, h2]
  · simp only [Decomp.relabel_triples, perm_one_symm, Equiv.Perm.coe_one, id_eq]
    rw [testBit_permBits M (Equiv.swap y x) _ q, hswap_symm]

private lemma depthEquiv_swap_triples {M E : ℕ} {hME : M = 9 + E} {d d' : Decomp M E}
    {ord : Fin 4 → Fin 4} (hord : Function.Injective ord) {depth : ℕ} (hd : depth < 4)
    (heq : DepthEquiv (hME := hME) d ord depth d') (k₁ k₂ : Fin 3) :
    let F := ord ⟨depth, hd⟩
    let τ : Fin 4 → Equiv.Perm (Fin 3) := fun G ↦ if G = F then Equiv.swap k₁ k₂ else 1
    let d'' := d'.relabel 1 1 1 τ
    DepthEquiv (hME := hME) d ord depth d'' ∧
    ∀ k, d''.triples F k = d'.triples F (Equiv.swap k₁ k₂ k) := by
  rcases heq with ⟨hg', hem', hpm', htr'⟩
  set F := ord ⟨depth, hd⟩
  set τ : Fin 4 → Equiv.Perm (Fin 3) := fun G ↦ if G = F then Equiv.swap k₁ k₂ else 1
  refine ⟨⟨hg'.relabel _ _ _ _, ?_, ?_, ?_⟩, fun k ↦ ?_⟩
  · funext q
    simp only [Decomp.relabel_em, perm_one_symm, Equiv.Perm.coe_one, id_eq, hem',
      permBits_one (d.em_lt _)]
  · funext q
    simp only [Decomp.relabel_pm, perm_one_symm, Equiv.Perm.coe_one, id_eq, hpm',
      permBits_one (d.pm_lt _)]
  · intro j hj k
    have hne : ord j ≠ F := fun h ↦ by
      have := congrArg Fin.val (hord h); dsimp only at this; omega
    simp only [Decomp.relabel_triples, perm_one_symm, Equiv.Perm.coe_one, id_eq, hne, ↓reduceIte,
      htr' j hj k, permBits_one (d.triples_lt _ _)]
  · simp only [Decomp.relabel_triples, perm_one_symm, Equiv.Perm.coe_one, id_eq, ↓reduceIte,
      Equiv.symm_swap, permBits_one (d'.triples_lt _ _)]

/-- Canonicalize `d` at search depth `depth` by minimizing its base-3 family score over all
depth-preserving symmetries. -/
theorem canonicalizeAtDepth {M E : ℕ} {hME : M = 9 + E} (hE : E ≤ 4)
    {d : Decomp M E} (hg : DecompGood hME d)
    {ord : Fin 4 → Fin 4} (hord : Function.Injective ord)
    {depth pcol : ℕ} (hd : depth < 4) (hcol : ColSpec d ord depth pcol) :
    let F := ord ⟨depth, hd⟩
    ∃ d' : Decomp M E,
      DepthEquiv (hME := hME) d ord depth d' ∧
      (∀ q₀ : Fin M, (d'.pm q₀).testBit F.1 = false →
        (∀ q : Fin M, (d'.pm q).testBit F.1 = false → q₀.1 ≤ q.1) →
        (d'.triples F 0).testBit q₀.1 = true) ∧
      (∀ u₀ : Fin M, (d'.pm u₀).testBit F.1 = false →
        (d'.triples F 0).testBit u₀.1 = false →
        (∀ q : Fin M, (d'.pm q).testBit F.1 = false → (d'.triples F 0).testBit q.1 = false →
          u₀.1 ≤ q.1) →
        (d'.triples F 1).testBit u₀.1 = true) ∧
      (∀ y x : Fin M, (d'.pm y).testBit F.1 = false → (d'.pm x).testBit F.1 = false →
        y.1 < x.1 → colAt pcol y.1 = colAt pcol x.1 →
        tripleIdx d' F y ≤ tripleIdx d' F x) := by
  classical
  set F := ord ⟨depth, hd⟩
  have hex : ∃ s : ℕ, ∃ d' : Decomp M E,
      DepthEquiv (hME := hME) d ord depth d' ∧ famScore d' F = s :=
    ⟨famScore d F, d, ⟨hg, rfl, rfl, fun _ _ _ ↦ rfl⟩, rfl⟩
  let sMin := Nat.find hex
  rcases Nat.find_spec hex with ⟨d', hd'_eq, hscore⟩
  have hmin : ∀ d'' : Decomp M E, DepthEquiv (hME := hME) d ord depth d'' →
      famScore d' F ≤ famScore d'' F := by
    intro d'' hd''
    rw [hscore]
    exact Nat.find_min' hex ⟨d'', hd'', rfl⟩
  refine ⟨d', hd'_eq, ?_, ?_, ?_⟩
  · -- Property 1: minimum point q₀ lies in triple 0
    intro q₀ hq₀_mem hq₀_min
    by_contra hnot0
    have hnot0' : (d'.triples F 0).testBit q₀.1 = false := Bool.eq_false_iff.mpr hnot0
    have ⟨k, hk⟩ := (d'.triples_cover F q₀).mp hq₀_mem
    have hk_ne0 : k ≠ 0 := fun h ↦ by subst h; rw [hk] at hnot0'; cases hnot0'
    rcases depthEquiv_swap_triples hord hd hd'_eq 0 k with ⟨hd''_eq, hd''_tr⟩
    set d'' := d'.relabel 1 1 1 (fun G ↦ if G = F then Equiv.swap 0 k else 1)
    have hle := hmin d'' hd''_eq
    have hpm_eq : d''.pm = d'.pm := hd''_eq.2.2.1.trans hd'_eq.2.2.1.symm
    have hidx0 : tripleIdx d'' F q₀ = 0 := by
      rw [tripleIdx_eq_zero_iff, hd''_tr 0, Equiv.swap_apply_left]; exact hk
    have hidx0_pos : 1 ≤ tripleIdx d' F q₀ := by
      have : tripleIdx d' F q₀ ≠ 0 := fun h ↦ hnot0 ((tripleIdx_eq_zero_iff d' F q₀).mp h)
      omega
    have hlt_score : famScore d'' F < famScore d' F := by
      let f' : Fin M → ℕ := fun q ↦
        if (d'.pm q).testBit F.1 = false then tripleIdx d' F q * 3 ^ (M - 1 - q.1) else 0
      let f'' : Fin M → ℕ := fun q ↦
        if (d'.pm q).testBit F.1 = false then tripleIdx d'' F q * 3 ^ (M - 1 - q.1) else 0
      have hs' : famScore d' F = ∑ q : Fin M, f' q := rfl
      have hs'' : famScore d'' F = ∑ q : Fin M, f'' q := by
        simp only [famScore, hpm_eq, f'']
      rw [hs', hs'']
      have hsplit' := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ q₀)
      have hsplit'' := Finset.add_sum_erase Finset.univ f'' (Finset.mem_univ q₀)
      have hq₀' : 3 ^ (M - 1 - q₀.1) ≤ f' q₀ := by
        simp only [f', hq₀_mem, ↓reduceIte]
        exact Nat.le_mul_of_pos_left _ hidx0_pos
      have hq₀'' : f'' q₀ = 0 := by simp [f'', hq₀_mem, hidx0]
      have htail : ∑ q ∈ Finset.univ.erase q₀, f'' q < 3 ^ (M - 1 - q₀.1) := by
        let S1 := Finset.univ.filter fun q : Fin M ↦ (d'.pm q).testBit F.1 = false ∧ q₀.1 < q.1
        let S2 := Finset.univ.filter fun q : Fin M ↦ ¬((d'.pm q).testBit F.1 = false)
        have hdisjS : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1
        have hle_sum : ∑ q ∈ Finset.univ.erase q₀, f'' q ≤
            ∑ i ∈ Finset.range (M - 1 - q₀.1), 2 * 3 ^ i := by
          have hsub : Finset.univ.erase q₀ ⊆ S1 ∪ S2 := by
            intro q hq
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
            simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hm : (d'.pm q).testBit F.1 = false
            · left; refine ⟨hm, ?_⟩
              have hle_q := hq₀_min q hm
              have hne_q : q.1 ≠ q₀.1 := fun h ↦ hq (Fin.ext h)
              omega
            · right; exact hm
          have h1 : ∑ q ∈ Finset.univ.erase q₀, f'' q ≤
              ∑ q ∈ S1, 2 * 3 ^ (M - 1 - q.1) := by
            calc ∑ q ∈ Finset.univ.erase q₀, f'' q
                ≤ ∑ q ∈ S1 ∪ S2, f'' q := Finset.sum_le_sum_of_subset hsub
              _ = ∑ q ∈ S1, f'' q + ∑ q ∈ S2, f'' q := Finset.sum_union hdisjS
              _ = ∑ q ∈ S1, f'' q := by
                  have hz : ∑ q ∈ S2, f'' q = 0 :=
                    Finset.sum_eq_zero fun q hq ↦ by
                      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                      simp [f'', hq]
                  omega
              _ ≤ _ := Finset.sum_le_sum fun q _ ↦ by
                  dsimp only [f'']; split_ifs
                  · exact Nat.mul_le_mul_right _ (tripleIdx_le_two d'' F q)
                  · exact Nat.zero_le _
          refine le_trans h1 ?_
          have hinj : ∀ a ∈ S1, ∀ b ∈ S1, M - 1 - a.1 = M - 1 - b.1 → a = b := by
            intro a _ b _ he; apply Fin.ext; omega
          have himg : S1.image (fun q : Fin M ↦ M - 1 - q.1) ⊆
              Finset.range (M - 1 - q₀.1) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_range.mpr (by omega)
          calc ∑ q ∈ S1, 2 * 3 ^ (M - 1 - q.1)
              = ∑ i ∈ S1.image (fun q : Fin M ↦ M - 1 - q.1), 2 * 3 ^ i :=
                (Finset.sum_image (f := fun i ↦ 2 * 3 ^ i) hinj).symm
            _ ≤ ∑ i ∈ Finset.range (M - 1 - q₀.1), 2 * 3 ^ i :=
                Finset.sum_le_sum_of_subset himg
        exact lt_of_le_of_lt hle_sum (sum_two_mul_three_pow_lt _)
      omega
    omega
  · -- Property 2: minimum point u₀ outside triple 0 lies in triple 1
    intro u₀ hu₀_mem hu₀_not0 hu₀_min
    by_contra hnot1
    have hnot1' : (d'.triples F 1).testBit u₀.1 = false := Bool.eq_false_iff.mpr hnot1
    have ⟨k, hk⟩ := (d'.triples_cover F u₀).mp hu₀_mem
    have hk2 : k = 2 := by
      rcases k with ⟨kv, hkv⟩
      interval_cases kv
      · change (d'.triples F 0).testBit u₀.1 = true at hk
        rw [hk] at hu₀_not0; cases hu₀_not0
      · change (d'.triples F 1).testBit u₀.1 = true at hk
        rw [hk] at hnot1'; cases hnot1'
      · rfl
    subst hk2
    rcases depthEquiv_swap_triples hord hd hd'_eq 1 2 with ⟨hd''_eq, hd''_tr⟩
    set d'' := d'.relabel 1 1 1 (fun G ↦ if G = F then Equiv.swap 1 2 else 1)
    have hle := hmin d'' hd''_eq
    have hpm_eq : d''.pm = d'.pm := hd''_eq.2.2.1.trans hd'_eq.2.2.1.symm
    have hlt_score : famScore d'' F < famScore d' F := by
      let f' : Fin M → ℕ := fun q ↦
        if (d'.pm q).testBit F.1 = false then tripleIdx d' F q * 3 ^ (M - 1 - q.1) else 0
      let f'' : Fin M → ℕ := fun q ↦
        if (d'.pm q).testBit F.1 = false then tripleIdx d'' F q * 3 ^ (M - 1 - q.1) else 0
      have hs' : famScore d' F = ∑ q : Fin M, f' q := rfl
      have hs'' : famScore d'' F = ∑ q : Fin M, f'' q := by simp only [famScore, hpm_eq, f'']
      rw [hs', hs'']
      have hlt_eq : ∀ q : Fin M, q.1 < u₀.1 → f'' q = 0 ∧ f' q = 0 := by
        intro q hq
        by_cases hm : (d'.pm q).testBit F.1 = false
        · have h0 : (d'.triples F 0).testBit q.1 = true := by
            cases hc : (d'.triples F 0).testBit q.1
            · exfalso; have := hu₀_min q hm hc; omega
            · rfl
          have h0'' : (d''.triples F 0).testBit q.1 = true := by
            rw [hd''_tr 0, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h0
          simp [f', f'', hm, (tripleIdx_eq_zero_iff d' F q).mpr h0,
            (tripleIdx_eq_zero_iff d'' F q).mpr h0'']
        · simp [f', f'', hm]
      have hu₀' : f' u₀ = 2 * 3 ^ (M - 1 - u₀.1) := by
        simp [f', hu₀_mem, (tripleIdx_eq_two_of_mem d' F u₀ hu₀_mem).mpr hk]
      have hu₀'' : f'' u₀ = 1 * 3 ^ (M - 1 - u₀.1) := by
        have h1'' : (d''.triples F 1).testBit u₀.1 = true := by
          rw [hd''_tr 1, Equiv.swap_apply_left]; exact hk
        simp [f'', hu₀_mem, (tripleIdx_eq_one_iff d'' F u₀).mpr h1'']
      have hsplit' := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ u₀)
      have hsplit'' := Finset.add_sum_erase Finset.univ f'' (Finset.mem_univ u₀)
      have htail : ∑ q ∈ Finset.univ.erase u₀, f'' q < 3 ^ (M - 1 - u₀.1) := by
        let T1 := Finset.univ.filter fun q : Fin M ↦ u₀.1 < q.1
        let T2 := Finset.univ.filter fun q : Fin M ↦ q.1 < u₀.1
        have hdisjT : Disjoint T1 T2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hsub : Finset.univ.erase u₀ ⊆ T1 ∪ T2 := by
          intro q hq
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
          have hne : q.1 ≠ u₀.1 := fun h ↦ hq (Fin.ext h)
          simp only [T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hle1 : ∑ q ∈ Finset.univ.erase u₀, f'' q ≤
            ∑ q ∈ T1, 2 * 3 ^ (M - 1 - q.1) := by
          calc ∑ q ∈ Finset.univ.erase u₀, f'' q
              ≤ ∑ q ∈ T1 ∪ T2, f'' q := Finset.sum_le_sum_of_subset hsub
            _ = ∑ q ∈ T1, f'' q + ∑ q ∈ T2, f'' q := Finset.sum_union hdisjT
            _ = ∑ q ∈ T1, f'' q := by
                have hz : ∑ q ∈ T2, f'' q = 0 :=
                  Finset.sum_eq_zero fun q hq ↦ (hlt_eq q (Finset.mem_filter.mp hq).2).1
                omega
            _ ≤ _ := Finset.sum_le_sum fun q _ ↦ by
                dsimp only [f'']; split_ifs
                · exact Nat.mul_le_mul_right _ (tripleIdx_le_two d'' F q)
                · exact Nat.zero_le _
        have hinj : ∀ a ∈ T1, ∀ b ∈ T1, M - 1 - a.1 = M - 1 - b.1 → a = b := by
          intro a _ b _ he; apply Fin.ext; omega
        have himg : T1.image (fun q : Fin M ↦ M - 1 - q.1) ⊆
            Finset.range (M - 1 - u₀.1) := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
          exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
        calc ∑ q ∈ Finset.univ.erase u₀, f'' q
            ≤ ∑ i ∈ T1.image (fun q : Fin M ↦ M - 1 - q.1), 2 * 3 ^ i := by
              rw [Finset.sum_image hinj]; exact hle1
          _ ≤ ∑ i ∈ Finset.range (M - 1 - u₀.1), 2 * 3 ^ i :=
              Finset.sum_le_sum_of_subset himg
          _ < 3 ^ (M - 1 - u₀.1) := sum_two_mul_three_pow_lt _
      omega
    omega
  · -- Property 3: color monotonicity
    intro y x hy hx hlt hcol_eq
    by_contra hgt
    push Not at hgt
    rcases depthEquiv_swap_pts hE hcol hd'_eq hcol_eq with ⟨hd''_eq, hd''_tr⟩
    set d'' := d'.relabel (Equiv.swap y x) 1 1 (fun _ ↦ 1)
    have hle := hmin d'' hd''_eq
    have hpm_eq : d''.pm = d'.pm := hd''_eq.2.2.1.trans hd'_eq.2.2.1.symm
    have hidx_swap : ∀ q : Fin M, tripleIdx d'' F q = tripleIdx d' F (Equiv.swap y x q) := by
      intro q; simp only [tripleIdx, hd''_tr]
    have hne : y ≠ x := fun h ↦ by subst h; omega
    let f' : Fin M → ℕ := fun q ↦
      if (d'.pm q).testBit F.1 = false then tripleIdx d' F q * 3 ^ (M - 1 - q.1) else 0
    let f'' : Fin M → ℕ := fun q ↦
      if (d'.pm q).testBit F.1 = false then tripleIdx d'' F q * 3 ^ (M - 1 - q.1) else 0
    have hother : ∀ q ∈ (Finset.univ.erase y).erase x, f'' q = f' q := by
      intro q hq
      simp only [Finset.mem_erase] at hq
      simp only [f', f'', hidx_swap, Equiv.swap_apply_of_ne_of_ne hq.2.1 hq.1]
    have hs' : famScore d' F = f' y + f' x + ∑ q ∈ (Finset.univ.erase y).erase x, f' q := by
      change ∑ q : Fin M, f' q = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)]
      omega
    have hs'' : famScore d'' F =
        f'' y + f'' x + ∑ q ∈ (Finset.univ.erase y).erase x, f'' q := by
      have : famScore d'' F = ∑ q : Fin M, f'' q := by simp only [famScore, hpm_eq, f'']
      rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)]
      omega
    have hsum_eq : ∑ q ∈ (Finset.univ.erase y).erase x, f'' q =
        ∑ q ∈ (Finset.univ.erase y).erase x, f' q := Finset.sum_congr rfl hother
    have hpow_lt : 3 ^ (M - 1 - x.1) < 3 ^ (M - 1 - y.1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hfy'' : f'' y = tripleIdx d' F x * 3 ^ (M - 1 - y.1) := by
      simp [f'', hy, hidx_swap]
    have hfx'' : f'' x = tripleIdx d' F y * 3 ^ (M - 1 - x.1) := by
      simp [f'', hx, hidx_swap]
    have hfy' : f' y = tripleIdx d' F y * 3 ^ (M - 1 - y.1) := by simp [f', hy]
    have hfx' : f' x = tripleIdx d' F x * 3 ^ (M - 1 - x.1) := by simp [f', hx]
    have hlt_pair : f'' y + f'' x < f' y + f' x := by
      rw [hfy'', hfx'', hfy', hfx']
      nlinarith
    omega

/-! ### 2. Bitwise Triple Masks and Contrapositive Elimination of `check6Sym` -/

theorem nat_land_bit_eq_zero {f q : ℕ} (h : f.testBit q = false) :
    Nat.beq (Nat.land f (Nat.shiftLeft 1 q)) 0 = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (f &&& (1 <<< q)).testBit i = (0 : ℕ).testBit i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hi : i = q
  · subst hi; simp [h]
  · by_cases hle : q ≤ i
    · have hne : i - q ≠ 0 := by omega
      have htb : (1 : ℕ).testBit (i - q) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      simp [hle, htb]
    · simp [hle]

theorem nat_land_bit_ne_zero {f q : ℕ} (h : f.testBit q = true) :
    Nat.beq (Nat.land f (Nat.shiftLeft 1 q)) 0 = false := by
  by_contra hc
  have h0 : (f &&& (1 <<< q)) = 0 := Nat.beq_eq.mp (Bool.eq_true_of_not_eq_false hc)
  have hb := congrArg (fun n ↦ n.testBit q) h0
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at hb
  simp [h] at hb

theorem nat_land_or_bit_eq_zero {f a b : ℕ}
    (ha : f.testBit a = false) (hb : f.testBit b = false) :
    Nat.beq (Nat.land f (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))) 0 = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  change (f &&& ((1 <<< a) ||| (1 <<< b))).testBit i = (0 : ℕ).testBit i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.zero_testBit]
  by_cases hia : i = a
  · subst hia; simp [ha]
  · by_cases hib : i = b
    · subst hib; simp [hb]
    · have h1 : (decide (a ≤ i) && (1 : ℕ).testBit (i - a)) = false := by
        by_cases h : a ≤ i
        · have hne : i - a ≠ 0 := by omega
          have htb : (1 : ℕ).testBit (i - a) = false :=
            Bool.eq_false_iff.mpr fun hc ↦ hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hc)
          simp [h, htb]
        · simp [h]
      have h2 : (decide (b ≤ i) && (1 : ℕ).testBit (i - b)) = false := by
        by_cases h : b ≤ i
        · have hne : i - b ≠ 0 := by omega
          have htb : (1 : ℕ).testBit (i - b) = false :=
            Bool.eq_false_iff.mpr fun hc ↦ hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hc)
          simp [h, htb]
        · simp [h]
      simp [h1, h2]

theorem testBit_tripleMask {a b c : ℕ} (q : ℕ) :
    (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))).testBit q =
      decide (q = a ∨ q = b ∨ q = c) := by
  change ((1 <<< a) ||| ((1 <<< b) ||| (1 <<< c))).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : ∀ p, (decide (p ≤ q) && (1 : ℕ).testBit (q - p)) = decide (q = p) := by
    intro p
    by_cases h : q = p
    · subst h; simp
    · by_cases hle : p ≤ q
      · have hne : q - p ≠ 0 := by omega
        have htb : (1 : ℕ).testBit (q - p) = false :=
          Bool.eq_false_iff.mpr fun hc ↦ hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hc)
        simp [h, hle, htb]
      · simp [h, hle]
  rw [h1 a, h1 b, h1 c]
  by_cases ha : q = a <;> by_cases hb : q = b <;> by_cases hc : q = c <;> simp [ha, hb, hc]

theorem eq_tripleMask {M : ℕ} {t a b c : ℕ} (ht : t < 2 ^ M)
    (ha : a < M) (hb : b < M) (hc : c < M)
    (hiff : ∀ q : Fin M, t.testBit q.1 = decide (q.1 = a ∨ q.1 = b ∨ q.1 = c)) :
    t = Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c)) := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [testBit_tripleMask]
  by_cases hq : q < M
  · exact hiff ⟨q, hq⟩
  · have h1 : t.testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht
      (Nat.pow_le_pow_right (by omega) (show M ≤ q by omega)))
    have h2 : ¬(q = a ∨ q = b ∨ q = c) := by omega
    simp [h1, h2]

/-- Enumerate all `10` partitions of `6` sorted points `u0 < u1 < u2 < u3 < u4 < u5` into two
triples `(t1, t2)` with `u0 ∈ t1`, avoiding forbidden pairs and filtering by `validSym`. -/
@[expose] def check6Sym
    (u0 b0 u1 b1 u2 b2 u3 b3 u4 b4 u5 b5 : ℕ)
    (f0 f1 f2 f3 f4 : ℕ)
    (validSym : ℕ → ℕ → Bool)
    (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ))
    (st : List ℕ) : Option (List ℕ) :=
  let chk (qa bqa fa qb bqb sa bsa fsa sb bsb fsb sc bsc : ℕ)
      (st : List ℕ) : Option (List ℕ) :=
    if Nat.beq (Nat.land fa bqb) 0 then
      if Nat.beq (Nat.land fsa (Nat.lor bsb bsc)) 0 then
        if Nat.beq (Nat.land fsb bsc) 0 then
          let t1 := Nat.lor b0 (Nat.lor bqa bqb)
          let t2 := Nat.lor bsa (Nat.lor bsb bsc)
          if validSym t1 t2 then cont u0 qa qb t1 sa sb sc t2 st else some st
        else some st
      else some st
    else some st
  let g1 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b1) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b2) 0 then
        chk u1 b1 f1 u2 b2 u3 b3 f3 u4 b4 f4 u5 b5 st else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b3) 0 then
        chk u1 b1 f1 u3 b3 u2 b2 f2 u4 b4 f4 u5 b5 st else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        chk u1 b1 f1 u4 b4 u2 b2 f2 u3 b3 f3 u5 b5 st else some st) fun st ↦
      if Nat.beq (Nat.land f0 b5) 0 then
        chk u1 b1 f1 u5 b5 u2 b2 f2 u3 b3 f3 u4 b4 st else some st
    else some st
  let g2 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b2) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b3) 0 then
        chk u2 b2 f2 u3 b3 u1 b1 f1 u4 b4 f4 u5 b5 st else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        chk u2 b2 f2 u4 b4 u1 b1 f1 u3 b3 f3 u5 b5 st else some st) fun st ↦
      if Nat.beq (Nat.land f0 b5) 0 then
        chk u2 b2 f2 u5 b5 u1 b1 f1 u3 b3 f3 u4 b4 st else some st
    else some st
  let g3 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b3) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        chk u3 b3 f3 u4 b4 u1 b1 f1 u2 b2 f2 u5 b5 st else some st) fun st ↦
      if Nat.beq (Nat.land f0 b5) 0 then
        chk u3 b3 f3 u5 b5 u1 b1 f1 u2 b2 f2 u4 b4 st else some st
    else some st
  let g4 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b4) 0 then
      if Nat.beq (Nat.land f0 b5) 0 then
        chk u4 b4 f4 u5 b5 u1 b1 f1 u2 b2 f2 u3 b3 st else some st
    else some st
  Option.bind (g1 st) fun st ↦ Option.bind (g2 st) fun st ↦ Option.bind (g3 st) g4

theorem check6Sym_eq_none
    {u0 u1 u2 u3 u4 u5 f0 f1 f2 f3 f4 t1 t2 : ℕ}
    {validSym : ℕ → ℕ → Bool}
    {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hu : [u0, u1, u2, u3, u4, u5].Pairwise (· < ·))
    (hpair : ∀ x y, x ∈ [u0, u1, u2, u3, u4, u5] →
      y ∈ [u0, u1, u2, u3, u4, u5] → x < y →
      ((t1.testBit x = true ∧ t1.testBit y = true) ∨
       (t2.testBit x = true ∧ t2.testBit y = true)) →
      (if x = u0 then f0 else if x = u1 then f1 else if x = u2 then f2
       else if x = u3 then f3 else f4).testBit y = false)
    (h10 : t1.testBit u0 = true)
    (hcard1 : ([u0, u1, u2, u3, u4, u5].filter fun x ↦ t1.testBit x).length = 3)
    (hdisj : ∀ x ∈ [u0, u1, u2, u3, u4, u5], t2.testBit x = !t1.testBit x)
    (ht1_eq : ∀ q1 q2, t1.testBit q1 = true → t1.testBit q2 = true →
      q1 ∈ [u1, u2, u3, u4, u5] → q2 ∈ [u1, u2, u3, u4, u5] → q1 < q2 →
      t1 = Nat.lor (Nat.shiftLeft 1 u0) (Nat.lor (Nat.shiftLeft 1 q1) (Nat.shiftLeft 1 q2)))
    (ht2_eq : ∀ s0 s1 s2,
      t2.testBit s0 = true → t2.testBit s1 = true → t2.testBit s2 = true →
      s0 ∈ [u1, u2, u3, u4, u5] → s1 ∈ [u1, u2, u3, u4, u5] →
      s2 ∈ [u1, u2, u3, u4, u5] → s0 < s1 → s1 < s2 →
      t2 = Nat.lor (Nat.shiftLeft 1 s0) (Nat.lor (Nat.shiftLeft 1 s1) (Nat.shiftLeft 1 s2)))
    (hvsym : validSym t1 t2 = true)
    (hcont : ∀ qa qb sa sb sc st,
      t1 = Nat.lor (Nat.shiftLeft 1 u0) (Nat.lor (Nat.shiftLeft 1 qa) (Nat.shiftLeft 1 qb)) →
      t2 = Nat.lor (Nat.shiftLeft 1 sa) (Nat.lor (Nat.shiftLeft 1 sb) (Nat.shiftLeft 1 sc)) →
      cont u0 qa qb t1 sa sb sc t2 st = none)
    (st : List ℕ) :
    check6Sym u0 (Nat.shiftLeft 1 u0) u1 (Nat.shiftLeft 1 u1) u2 (Nat.shiftLeft 1 u2)
      u3 (Nat.shiftLeft 1 u3) u4 (Nat.shiftLeft 1 u4) u5 (Nat.shiftLeft 1 u5)
      f0 f1 f2 f3 f4 validSym cont st = none := by
  have hbindL : ∀ {o : Option (List ℕ)} {k : List ℕ → Option (List ℕ)},
      o = none → Option.bind o k = none := fun h ↦ by rw [h, Option.bind_none]
  have hbindR : ∀ {o : Option (List ℕ)} {k : List ℕ → Option (List ℕ)},
      (∀ st, k st = none) → Option.bind o k = none :=
    fun h ↦ Option.bind_eq_none_iff.mpr fun st _ ↦ h st
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hu
  rcases hu with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, ⟨h45, _⟩⟩
  have hf0 : ∀ y, y ∈ [u1, u2, u3, u4, u5] → u0 < y →
      ((t1.testBit u0 = true ∧ t1.testBit y = true) ∨
       (t2.testBit u0 = true ∧ t2.testBit y = true)) → f0.testBit y = false :=
    fun y hy hlt h ↦ by simpa using hpair u0 y (by simp) (by simp [hy]) hlt h
  have hf1 : ∀ y, y ∈ [u2, u3, u4, u5] → u1 < y →
      ((t1.testBit u1 = true ∧ t1.testBit y = true) ∨
       (t2.testBit u1 = true ∧ t2.testBit y = true)) → f1.testBit y = false :=
    fun y hy hlt h ↦ by
      simpa [show u1 ≠ u0 by omega] using hpair u1 y (by simp) (by simp [hy]) hlt h
  have hf2 : ∀ y, y ∈ [u3, u4, u5] → u2 < y →
      ((t1.testBit u2 = true ∧ t1.testBit y = true) ∨
       (t2.testBit u2 = true ∧ t2.testBit y = true)) → f2.testBit y = false :=
    fun y hy hlt h ↦ by
      simpa [show u2 ≠ u0 by omega, show u2 ≠ u1 by omega] using
        hpair u2 y (by simp) (by simp [hy]) hlt h
  have hf3 : ∀ y, y ∈ [u4, u5] → u3 < y →
      ((t1.testBit u3 = true ∧ t1.testBit y = true) ∨
       (t2.testBit u3 = true ∧ t2.testBit y = true)) → f3.testBit y = false :=
    fun y hy hlt h ↦ by
      simpa [show u3 ≠ u0 by omega, show u3 ≠ u1 by omega, show u3 ≠ u2 by omega] using
        hpair u3 y (by simp) (by simp [hy]) hlt h
  have hf4 : ((t1.testBit u4 = true ∧ t1.testBit u5 = true) ∨
       (t2.testBit u4 = true ∧ t2.testBit u5 = true)) → f4.testBit u5 = false :=
    fun h ↦ by
      simpa [show u4 ≠ u0 by omega, show u4 ≠ u1 by omega, show u4 ≠ u2 by omega,
        show u4 ≠ u3 by omega] using hpair u4 u5 (by simp) (by simp) h45 h
  have hd1 := hdisj u1 (by simp)
  have hd2 := hdisj u2 (by simp)
  have hd3 := hdisj u3 (by simp)
  have hd4 := hdisj u4 (by simp)
  have hd5 := hdisj u5 (by simp)
  cases hb1 : t1.testBit u1 <;> cases hb2 : t1.testBit u2 <;>
    cases hb3 : t1.testBit u3 <;> cases hb4 : t1.testBit u4 <;>
    cases hb5 : t1.testBit u5
  all_goals
    simp only [List.filter_cons, List.filter_nil, h10, hb1, hb2, hb3, hb4, hb5,
      ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] at hcard1
    try omega
  all_goals
    rw [hb1] at hd1; rw [hb2] at hd2; rw [hb3] at hd3; rw [hb4] at hd4; rw [hb5] at hd5
    simp only [Bool.not_true, Bool.not_false] at hd1 hd2 hd3 hd4 hd5
    unfold check6Sym
    try (apply hbindL;
         have he0 := nat_land_bit_eq_zero (hf0 u1 (by simp) h01 (Or.inl ⟨h10, hb1⟩))
         simp only [he0, ↓reduceIte])
    try (apply hbindR; intro st1; apply hbindL;
         have he0 := nat_land_bit_eq_zero (hf0 u2 (by simp) h02 (Or.inl ⟨h10, hb2⟩))
         simp only [he0, ↓reduceIte])
    try (apply hbindR; intro st1; apply hbindR; intro st2;
         apply hbindL;
         have he0 := nat_land_bit_eq_zero (hf0 u3 (by simp) h03 (Or.inl ⟨h10, hb3⟩))
         simp only [he0, ↓reduceIte])
    try (apply hbindR; intro st1; apply hbindR; intro st2;
         apply hbindR; intro st3;
         have he0 := nat_land_bit_eq_zero (hf0 u4 (by simp) h04 (Or.inl ⟨h10, hb4⟩))
         simp only [he0, ↓reduceIte])
  · -- (u4, u5) in t1; (u1, u2, u3) in t2
    have h1 := nat_land_bit_eq_zero (hf0 u5 (by simp) h05 (Or.inl ⟨h10, hb5⟩))
    have h2 := nat_land_bit_eq_zero (hf4 (Or.inl ⟨hb4, hb5⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u2 (by simp) h12 (Or.inr ⟨hd1, hd2⟩)) (hf1 u3 (by simp) h13 (Or.inr ⟨hd1, hd3⟩))
    have h4 := nat_land_bit_eq_zero (hf2 u3 (by simp) h23 (Or.inr ⟨hd2, hd3⟩))
    have e1 := ht1_eq u4 u5 hb4 hb5 (by simp) (by simp) h45
    have e2 := ht2_eq u1 u2 u3 hd1 hd2 hd3 (by simp) (by simp) (by simp) h12 h23
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u4 u5 u1 u2 u3 _ e1 e2
  · -- (u3, u5) in t1; (u1, u2, u4) in t2
    apply hbindR; intro st4
    have h1 := nat_land_bit_eq_zero (hf0 u5 (by simp) h05 (Or.inl ⟨h10, hb5⟩))
    have h2 := nat_land_bit_eq_zero (hf3 u5 (by simp) h35 (Or.inl ⟨hb3, hb5⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u2 (by simp) h12 (Or.inr ⟨hd1, hd2⟩)) (hf1 u4 (by simp) h14 (Or.inr ⟨hd1, hd4⟩))
    have h4 := nat_land_bit_eq_zero (hf2 u4 (by simp) h24 (Or.inr ⟨hd2, hd4⟩))
    have e1 := ht1_eq u3 u5 hb3 hb5 (by simp) (by simp) h35
    have e2 := ht2_eq u1 u2 u4 hd1 hd2 hd4 (by simp) (by simp) (by simp) h12 h24
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u3 u5 u1 u2 u4 _ e1 e2
  · -- (u3, u4) in t1; (u1, u2, u5) in t2
    apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u4 (by simp) h04 (Or.inl ⟨h10, hb4⟩))
    have h2 := nat_land_bit_eq_zero (hf3 u4 (by simp) h34 (Or.inl ⟨hb3, hb4⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u2 (by simp) h12 (Or.inr ⟨hd1, hd2⟩)) (hf1 u5 (by simp) h15 (Or.inr ⟨hd1, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf2 u5 (by simp) h25 (Or.inr ⟨hd2, hd5⟩))
    have e1 := ht1_eq u3 u4 hb3 hb4 (by simp) (by simp) h34
    have e2 := ht2_eq u1 u2 u5 hd1 hd2 hd5 (by simp) (by simp) (by simp) h12 h25
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u3 u4 u1 u2 u5 _ e1 e2
  · -- (u2, u5) in t1; (u1, u3, u4) in t2
    apply hbindR; intro st4; apply hbindR; intro st5
    have h1 := nat_land_bit_eq_zero (hf0 u5 (by simp) h05 (Or.inl ⟨h10, hb5⟩))
    have h2 := nat_land_bit_eq_zero (hf2 u5 (by simp) h25 (Or.inl ⟨hb2, hb5⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u3 (by simp) h13 (Or.inr ⟨hd1, hd3⟩)) (hf1 u4 (by simp) h14 (Or.inr ⟨hd1, hd4⟩))
    have h4 := nat_land_bit_eq_zero (hf3 u4 (by simp) h34 (Or.inr ⟨hd3, hd4⟩))
    have e1 := ht1_eq u2 u5 hb2 hb5 (by simp) (by simp) h25
    have e2 := ht2_eq u1 u3 u4 hd1 hd3 hd4 (by simp) (by simp) (by simp) h13 h34
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u2 u5 u1 u3 u4 _ e1 e2
  · -- (u2, u4) in t1; (u1, u3, u5) in t2
    apply hbindR; intro st4; apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u4 (by simp) h04 (Or.inl ⟨h10, hb4⟩))
    have h2 := nat_land_bit_eq_zero (hf2 u4 (by simp) h24 (Or.inl ⟨hb2, hb4⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u3 (by simp) h13 (Or.inr ⟨hd1, hd3⟩)) (hf1 u5 (by simp) h15 (Or.inr ⟨hd1, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf3 u5 (by simp) h35 (Or.inr ⟨hd3, hd5⟩))
    have e1 := ht1_eq u2 u4 hb2 hb4 (by simp) (by simp) h24
    have e2 := ht2_eq u1 u3 u5 hd1 hd3 hd5 (by simp) (by simp) (by simp) h13 h35
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u2 u4 u1 u3 u5 _ e1 e2
  · -- (u2, u3) in t1; (u1, u4, u5) in t2
    apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u3 (by simp) h03 (Or.inl ⟨h10, hb3⟩))
    have h2 := nat_land_bit_eq_zero (hf2 u3 (by simp) h23 (Or.inl ⟨hb2, hb3⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf1 u4 (by simp) h14 (Or.inr ⟨hd1, hd4⟩)) (hf1 u5 (by simp) h15 (Or.inr ⟨hd1, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf4 (Or.inr ⟨hd4, hd5⟩))
    have e1 := ht1_eq u2 u3 hb2 hb3 (by simp) (by simp) h23
    have e2 := ht2_eq u1 u4 u5 hd1 hd4 hd5 (by simp) (by simp) (by simp) h14 h45
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u2 u3 u1 u4 u5 _ e1 e2
  · -- (u1, u5) in t1; (u2, u3, u4) in t2
    apply hbindR; intro st4; apply hbindR; intro st5
    apply hbindR; intro st6
    have h1 := nat_land_bit_eq_zero (hf0 u5 (by simp) h05 (Or.inl ⟨h10, hb5⟩))
    have h2 := nat_land_bit_eq_zero (hf1 u5 (by simp) h15 (Or.inl ⟨hb1, hb5⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf2 u3 (by simp) h23 (Or.inr ⟨hd2, hd3⟩)) (hf2 u4 (by simp) h24 (Or.inr ⟨hd2, hd4⟩))
    have h4 := nat_land_bit_eq_zero (hf3 u4 (by simp) h34 (Or.inr ⟨hd3, hd4⟩))
    have e1 := ht1_eq u1 u5 hb1 hb5 (by simp) (by simp) h15
    have e2 := ht2_eq u2 u3 u4 hd2 hd3 hd4 (by simp) (by simp) (by simp) h23 h34
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u1 u5 u2 u3 u4 _ e1 e2
  · -- (u1, u4) in t1; (u2, u3, u5) in t2
    apply hbindR; intro st4; apply hbindR; intro st5
    apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u4 (by simp) h04 (Or.inl ⟨h10, hb4⟩))
    have h2 := nat_land_bit_eq_zero (hf1 u4 (by simp) h14 (Or.inl ⟨hb1, hb4⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf2 u3 (by simp) h23 (Or.inr ⟨hd2, hd3⟩)) (hf2 u5 (by simp) h25 (Or.inr ⟨hd2, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf3 u5 (by simp) h35 (Or.inr ⟨hd3, hd5⟩))
    have e1 := ht1_eq u1 u4 hb1 hb4 (by simp) (by simp) h14
    have e2 := ht2_eq u2 u3 u5 hd2 hd3 hd5 (by simp) (by simp) (by simp) h23 h35
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u1 u4 u2 u3 u5 _ e1 e2
  · -- (u1, u3) in t1; (u2, u4, u5) in t2
    apply hbindR; intro st4; apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u3 (by simp) h03 (Or.inl ⟨h10, hb3⟩))
    have h2 := nat_land_bit_eq_zero (hf1 u3 (by simp) h13 (Or.inl ⟨hb1, hb3⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf2 u4 (by simp) h24 (Or.inr ⟨hd2, hd4⟩)) (hf2 u5 (by simp) h25 (Or.inr ⟨hd2, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf4 (Or.inr ⟨hd4, hd5⟩))
    have e1 := ht1_eq u1 u3 hb1 hb3 (by simp) (by simp) h13
    have e2 := ht2_eq u2 u4 u5 hd2 hd4 hd5 (by simp) (by simp) (by simp) h24 h45
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u1 u3 u2 u4 u5 _ e1 e2
  · -- (u1, u2) in t1; (u3, u4, u5) in t2
    apply hbindL
    have h1 := nat_land_bit_eq_zero (hf0 u2 (by simp) h02 (Or.inl ⟨h10, hb2⟩))
    have h2 := nat_land_bit_eq_zero (hf1 u2 (by simp) h12 (Or.inl ⟨hb1, hb2⟩))
    have h3 := nat_land_or_bit_eq_zero
      (hf3 u4 (by simp) h34 (Or.inr ⟨hd3, hd4⟩)) (hf3 u5 (by simp) h35 (Or.inr ⟨hd3, hd5⟩))
    have h4 := nat_land_bit_eq_zero (hf4 (Or.inr ⟨hd4, hd5⟩))
    have e1 := ht1_eq u1 u2 hb1 hb2 (by simp) (by simp) h12
    have e2 := ht2_eq u3 u4 u5 hd3 hd4 hd5 (by simp) (by simp) (by simp) h34 h45
    simp only [h1, h2, h3, h4, ← e1, ← e2, hvsym, ↓reduceIte]
    exact hcont u1 u2 u3 u4 u5 _ e1 e2

end Canon

end PaperLib.PointConfiguration
