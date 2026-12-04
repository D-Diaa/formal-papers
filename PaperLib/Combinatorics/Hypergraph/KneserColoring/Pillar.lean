module

public import PaperLib.Combinatorics.Hypergraph.KneserColoring.Basic
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.Combinatorics.Hypergraph.KneserColoring.ZpTucker
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Ring

/-!
# Alon–Frankl–Lovász Theorem: Odd-Prime Pillar and General Consequences

This module proves the canonical odd-prime uniform Alon–Frankl–Lovász (1986) theorem
(`Finset.alonFranklLovasz_oddPrime`) unconditionally under standard Lean axioms via the
combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker lemma (`ZpTucker.zp_tucker`), and derives the full
uniform theorem (`Finset.alonFranklLovasz_uniform`), general nonuniform theorem
(`Finset.alonFranklLovasz`), maximizer-indexed form (`Finset.alonFranklLovasz_of_max`), and sorted
antitone specialization (`Finset.alonFranklLovasz_antitone`) using the reductions from
`PaperLib.Combinatorics.Hypergraph.KneserColoring.Basic`.

## Main declarations

- `Finset.alonFranklLovasz_oddPrime`: odd-prime uniform theorem (`p ≥ 3` prime, `r ≥ 2`, `t ≥ 2`).
- `Finset.alonFranklLovasz_uniform`: uniform theorem for all `m ≥ 2`, `r ≥ 1`, `t ≥ 1`.
- `Finset.alonFranklLovasz`: full nonuniform theorem via
  `Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V`.
- `Finset.alonFranklLovasz_of_max`: nonuniform theorem indexed by a maximizer `i₀ : Fin t`.
- `Finset.alonFranklLovasz_antitone`: sorted `Antitone k` formulation on `Fin n`.

## Source correspondence

- Alon, Frankl, and Lovász (1986), *The chromatic number of Kneser hypergraphs*,
  Trans. Amer. Math. Soc. **298**(1), 359–370.
-/

@[expose] public section

namespace Finset

/-! ### 1. Odd-Prime Uniform Alon–Frankl–Lovász Theorem -/

/-- **Alon–Frankl–Lovász Theorem (odd-prime uniform case)**: for any odd prime `p ≥ 3`,
`r ≥ 2`, `t ≥ 2`, finite type `V` with `p * r + (t - 1) * (p - 1) ≤ Fintype.card V`, and any
`t`-coloring of `{s : Finset V // s.card = r}`, there exist a color `i : Fin t` and a
monochromatic `p`-clique in `SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz_oddPrime
    {V : Type*} [Fintype V] {p r t : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hn : p * r + (t - 1) * (p - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique p ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  refine exists_isNClique_kneserGraph_of_card_le hn (fun c' ↦ ?_) c
  classical
  let n := p * r + (t - 1) * (p - 1)
  let m₁ := p * (r - 1)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hdim : m₁ + t * (p - 1) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    dsimp only [m₁, n]
    obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le' hp3
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' ht
    have heq : (p' + 3) * (r' + 2 - 1) + (t' + 2) * (p' + 3 - 1) + 1 =
        (p' + 3) * (r' + 2) + (t' + 2 - 1) * (p' + 3 - 1) := by
      have h1 : r' + 2 - 1 = r' + 1 := by omega
      have h2 : p' + 3 - 1 = p' + 2 := by omega
      have h3 : t' + 2 - 1 = t' + 1 := by omega
      rw [h1, h2, h3]; ring
    rw [hp', hr', ht']
    omega
  let RSet := { s : Finset (Fin n) // s.card = r }
  let enumR : RSet ≃ Fin (Fintype.card RSet) := Fintype.equivFin RSet
  let cand (x : ZpTucker.NonzeroZpVec (Fin n) p) : Finset RSet :=
    Finset.univ.filter fun s ↦ ∃ g : ZMod p, s.1 ⊆ ZpTucker.vecFiber x.1 g
  have hcand_shift (g : ZMod p) (x : ZpTucker.NonzeroZpVec (Fin n) p) :
      cand (ZpTucker.shiftNonzeroVec g x) = cand x := by
    ext s
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, ZpTucker.shiftNonzeroVec_coe]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨-g + b, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨g + a, ?_⟩⟩
    · rwa [← ZpTucker.vecFiber_shiftVec g (-g + b) x.1, add_neg_cancel_left]
    · rwa [ZpTucker.vecFiber_shiftVec g a x.1]
  have hcand_ne (x : ZpTucker.NonzeroZpVec (Fin n) p)
      (hgt : ¬ (ZpTucker.vecSupport x.1).card ≤ m₁) : (cand x).Nonempty := by
    have hex_fib : ∃ g : ZMod p, r ≤ (ZpTucker.vecFiber x.1 g).card := by
      by_contra! hlt
      have hle_sum : ∑ g : ZMod p, (ZpTucker.vecFiber x.1 g).card ≤
          ∑ _ : ZMod p, (r - 1) :=
        Finset.sum_le_sum fun g _ ↦ Nat.le_sub_one_of_lt (hlt g)
      rw [← ZpTucker.card_vecSupport_eq_sum_card_vecFiber, Finset.sum_const, Finset.card_univ,
        ZMod.card, smul_eq_mul] at hle_sum
      exact hgt hle_sum
    obtain ⟨g₀, hg₀⟩ := hex_fib
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hg₀
    exact ⟨⟨A, hAcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g₀, hAsub⟩⟩⟩
  let sChoice (x : ZpTucker.NonzeroZpVec (Fin n) p)
      (hgt : ¬ (ZpTucker.vecSupport x.1).card ≤ m₁) : RSet :=
    enumR.symm (((cand x).image enumR).min' ((hcand_ne x hgt).image _))
  have hsChoice_mem (x : ZpTucker.NonzeroZpVec (Fin n) p)
      (hgt : ¬ (ZpTucker.vecSupport x.1).card ≤ m₁) : sChoice x hgt ∈ cand x := by
    have hm := Finset.min'_mem ((cand x).image enumR) ((hcand_ne x hgt).image _)
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hm
    dsimp only [sChoice]
    rw [← heq, Equiv.symm_apply_apply]
    exact hs
  have hsChoice_shift (g : ZMod p) (x : ZpTucker.NonzeroZpVec (Fin n) p)
      (hgt : ¬ (ZpTucker.vecSupport x.1).card ≤ m₁)
      (hgt' : ¬ (ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1).card ≤ m₁) :
      sChoice (ZpTucker.shiftNonzeroVec g x) hgt' = sChoice x hgt := by
    dsimp only [sChoice]
    simp_rw [hcand_shift]
  let vPivot (x : ZpTucker.NonzeroZpVec (Fin n) p) : Fin n :=
    if hle : (ZpTucker.vecSupport x.1).card ≤ m₁ then
      (ZpTucker.vecSupport x.1).min' (ZpTucker.vecSupport_nonempty x)
    else
      let s₀ := sChoice x hle
      s₀.1.min' (Finset.card_pos.mp (by rw [s₀.2]; omega))
  have hvPivot_ne (x : ZpTucker.NonzeroZpVec (Fin n) p) : x.1 (vPivot x) ≠ none := by
    dsimp only [vPivot]
    by_cases hle : (ZpTucker.vecSupport x.1).card ≤ m₁
    · rw [dite_eq_left hle]
      exact ZpTucker.mem_vecSupport.mp
        (Finset.min'_mem (ZpTucker.vecSupport x.1) (ZpTucker.vecSupport_nonempty x))
    · rw [dite_eq_right hle]
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp (hsChoice_mem x hle)).2
      let s₀ := sChoice x hle
      have hmem := hg (Finset.min'_mem s₀.1 (Finset.card_pos.mp (by rw [s₀.2]; omega)))
      rw [ZpTucker.mem_vecFiber.mp hmem]
      exact Option.some_ne_none g
  let α (x : ZpTucker.NonzeroZpVec (Fin n) p) : ZMod p :=
    (Option.ne_none_iff_exists'.mp (hvPivot_ne x)).choose
  have hα_spec (x : ZpTucker.NonzeroZpVec (Fin n) p) : x.1 (vPivot x) = some (α x) :=
    (Option.ne_none_iff_exists'.mp (hvPivot_ne x)).choose_spec
  let β (x : ZpTucker.NonzeroZpVec (Fin n) p) : Fin m₁ ⊕ Fin t :=
    if hle : (ZpTucker.vecSupport x.1).card ≤ m₁ then
      have hpos : 1 ≤ (ZpTucker.vecSupport x.1).card :=
        Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty x)
      Sum.inl ⟨(ZpTucker.vecSupport x.1).card - 1, by omega⟩
    else
      Sum.inr (c' (sChoice x hle))
  have hvPivot_shift (g : ZMod p) (x : ZpTucker.NonzeroZpVec (Fin n) p) :
      vPivot (ZpTucker.shiftNonzeroVec g x) = vPivot x := by
    have hsupp : ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1 =
        ZpTucker.vecSupport x.1 := ZpTucker.vecSupport_shiftVec g x.1
    dsimp only [vPivot]
    by_cases hle : (ZpTucker.vecSupport x.1).card ≤ m₁
    · have hle' : (ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1).card ≤ m₁ := hsupp ▸ hle
      rw [dite_eq_left hle', dite_eq_left hle]
      simp_rw [hsupp]
    · have hle' : ¬ (ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1).card ≤ m₁ := hsupp ▸ hle
      rw [dite_eq_right hle', dite_eq_right hle]
      simp_rw [hsChoice_shift g x hle hle']
  have hα_equiv (g : ZMod p) (x : ZpTucker.NonzeroZpVec (Fin n) p) :
      α (ZpTucker.shiftNonzeroVec g x) = g + α x := by
    have h1 := hα_spec (ZpTucker.shiftNonzeroVec g x)
    rw [hvPivot_shift, ZpTucker.shiftNonzeroVec_coe, ZpTucker.shiftVec_apply, hα_spec x] at h1
    exact (Option.some.inj h1).symm
  have hβ_equiv (g : ZMod p) (x : ZpTucker.NonzeroZpVec (Fin n) p) :
      β (ZpTucker.shiftNonzeroVec g x) = β x := by
    have hsupp : ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1 =
        ZpTucker.vecSupport x.1 := ZpTucker.vecSupport_shiftVec g x.1
    dsimp only [β]
    by_cases hle : (ZpTucker.vecSupport x.1).card ≤ m₁
    · have hle' : (ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1).card ≤ m₁ := hsupp ▸ hle
      rw [dite_eq_left hle', dite_eq_left hle]
      simp_rw [hsupp]
    · have hle' : ¬ (ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec g x).1).card ≤ m₁ := hsupp ▸ hle
      rw [dite_eq_right hle', dite_eq_right hle, hsChoice_shift g x hle hle']
  rcases ZpTucker.zp_tucker hp hdim α β hα_equiv hβ_equiv with
    ⟨x, y, j, hxy, hβx, hβy, hne⟩ | ⟨chain, i, hmono, hβc, hinj⟩
  · have hle_x : (ZpTucker.vecSupport x.1).card ≤ m₁ := by
      by_contra hgt; rw [show β x = _ from dite_eq_right hgt] at hβx; exact nomatch hβx
    have hle_y : (ZpTucker.vecSupport y.1).card ≤ m₁ := by
      by_contra hgt; rw [show β y = _ from dite_eq_right hgt] at hβy; exact nomatch hβy
    dsimp only [β] at hβx hβy
    rw [dite_eq_left hle_x] at hβx
    rw [dite_eq_left hle_y] at hβy
    have hpx : 1 ≤ (ZpTucker.vecSupport x.1).card :=
      Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty x)
    have hpy : 1 ≤ (ZpTucker.vecSupport y.1).card :=
      Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty y)
    have hjx : (ZpTucker.vecSupport x.1).card - 1 = j.1 := Fin.mk.inj (Sum.inl.inj hβx)
    have hjy : (ZpTucker.vecSupport y.1).card - 1 = j.1 := Fin.mk.inj (Sum.inl.inj hβy)
    have hcard_eq : (ZpTucker.vecSupport x.1).card = (ZpTucker.vecSupport y.1).card := by omega
    have hxy_eq : x = y := Subtype.ext (ZpTucker.eq_of_faceLE_of_card_vecSupport_eq hxy hcard_eq)
    exact absurd (congrArg α hxy_eq) hne
  · have hgt_c (a : Fin p) : ¬ (ZpTucker.vecSupport (chain a).1).card ≤ m₁ := by
      intro hle
      have hb := hβc a
      dsimp only [β] at hb
      rw [dite_eq_left hle] at hb
      exact nomatch hb
    let sOf (a : Fin p) : RSet := sChoice (chain a) (hgt_c a)
    have hsOf_col (a : Fin p) : c' (sOf a) = i := by
      have hb := hβc a
      dsimp only [β] at hb
      rw [dite_eq_right (hgt_c a)] at hb
      exact Sum.inr.inj hb
    have hsOf_sub (a : Fin p) : (sOf a).1 ⊆ ZpTucker.vecFiber (chain a).1 (α (chain a)) := by
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp (hsChoice_mem (chain a) (hgt_c a))).2
      have hv_eq : vPivot (chain a) =
          (sOf a).1.min' (Finset.card_pos.mp (by rw [(sOf a).2]; omega)) :=
        dite_eq_right (hgt_c a)
      have hv_mem : vPivot (chain a) ∈ (sOf a).1 := by rw [hv_eq]; exact Finset.min'_mem _ _
      have hg_eq : (chain a).1 (vPivot (chain a)) = some g :=
        ZpTucker.mem_vecFiber.mp (hg hv_mem)
      have hgα : g = α (chain a) := Option.some.inj (hg_eq.symm.trans (hα_spec (chain a)))
      exact hgα ▸ hg
    have hsOf_disj : ∀ a b : Fin p, a ≠ b → Disjoint (sOf a).1 (sOf b).1 := by
      have hlt_disj : ∀ a b : Fin p, a ≤ b → a ≠ b → Disjoint (sOf a).1 (sOf b).1 := by
        intro a b hab hne
        have hsub_a : (sOf a).1 ⊆ ZpTucker.vecFiber (chain b).1 (α (chain a)) :=
          (hsOf_sub a).trans (ZpTucker.vecFiber_subset_of_faceLE (hmono a b hab) (α (chain a)))
        have hdisj_fib := ZpTucker.disjoint_vecFiber (chain b).1
          (fun hαeq ↦ hne (hinj hαeq))
        exact hdisj_fib.mono hsub_a (hsOf_sub b)
      intro a b hne
      rcases le_total a b with hab | hba
      · exact hlt_disj a b hab hne
      · exact (hlt_disj b a hba hne.symm).symm
    have hinj_sOf : Function.Injective sOf := by
      intro a b heq
      by_contra hne
      have hd := hsOf_disj a b hne
      rw [heq, disjoint_self, Finset.bot_eq_empty] at hd
      have hcard := (sOf b).2
      rw [hd, Finset.card_empty] at hcard
      omega
    let embS : Fin p ↪ RSet := ⟨sOf, hinj_sOf⟩
    refine ⟨i, Finset.univ.map embS, ⟨fun x hx y hy hxy ↦ ?_, by simp⟩, fun x hx ↦ ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun h ↦ hxy (congrArg embS h)
      exact (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega : 1 ≤ r) (sOf a) (sOf b)).mpr
        (hsOf_disj a b hab)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact hsOf_col a

/-! ### 2. General Uniform and Nonuniform Consequences -/

/-- **Alon–Frankl–Lovász Theorem (uniform case)**: for all `m ≥ 2`, `r ≥ 1`, `t ≥ 1`, finite type
`V` with `m * r + (t - 1) * (m - 1) ≤ Fintype.card V`, and any `t`-coloring of
`{s : Finset V // s.card = r}`, there exist a color `i : Fin t` and a monochromatic `m`-clique in
`SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz_uniform {V : Type*} [Fintype V] {m r t : ℕ}
    (hm : 2 ≤ m) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hn : m * r + (t - 1) * (m - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique m ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  have hfin : ∀ (m : ℕ), 2 ≤ m → ∀ {n r : ℕ}, 1 ≤ r →
      m * r + (t - 1) * (m - 1) ≤ n →
      ∀ c' : {s : Finset (Fin n) // s.card = r} → Fin t,
        ∃ (i : Fin t) (ℱ : Finset {s : Finset (Fin n) // s.card = r}),
          (SimpleGraph.kneserGraph (Fin n) r).IsNClique m ℱ ∧ ∀ s ∈ ℱ, c' s = i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm n r hr hn' c'
      set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : 2 ≤ p := hp.two_le
      set b := m / p
      have hmb : p * b = m := Nat.mul_div_cancel' hpdvd
      by_cases hb1 : b = 1
      · have hmp : m = p := by rw [← hmb, hb1, mul_one]
        by_cases hp2' : p = 2
        · have hm2 : m = 2 := hmp.trans hp2'
          rw [hm2] at hn' ⊢
          exact alonFranklLovasz_two hr ht (by simpa using hn') c'
        · have hp3 : 3 ≤ p := by omega
          rw [hmp] at hn' ⊢
          by_cases hr1 : r = 1
          · subst hr1
            refine alonFranklLovasz_of_r_eq_one ht (fun _ ↦ p) (fun _ ↦ by omega) ?_ c'
            have hteq : 1 + t * (p - 1) = p + (t - 1) * (p - 1) := by
              obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' ht
              obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p)
              rw [ht', hp']
              simp only [Nat.add_sub_cancel]
              ring
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [hteq]
            rwa [mul_one] at hn'
          · have hr2 : 2 ≤ r := by omega
            by_cases ht1 : t = 1
            · subst ht1
              rw [Nat.sub_self, zero_mul, add_zero] at hn'
              exact alonFranklLovasz_of_t_eq_one hr (by simpa using hn') c'
            · have ht2 : 2 ≤ t := by omega
              exact alonFranklLovasz_oddPrime hp hp3 hr2 ht2 (by simpa using hn') c'
      · have hb_pos : 1 ≤ b := Nat.div_pos (Nat.minFac_le (by omega)) (by omega)
        have hb2 : 2 ≤ b := by omega
        have hp_lt : p < m := by
          rw [← hmb]
          exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left p hb2)
        have hb_lt : b < m := Nat.div_lt_self (by omega) hp2
        rw [← hmb] at hn' ⊢
        refine alonFranklLovasz_uniform_mul hr ?_ ?_ c'
        · intro c''
          refine ih p hp_lt hp2 (Nat.le_trans (Nat.mul_pos hb_pos hr) (Nat.le_add_right _ _))
            ?_ c''
          obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p)
          obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hb_pos
          have hthr : p * (b * r + (t - 1) * (b - 1)) + (t - 1) * (p - 1) =
              p * b * r + (t - 1) * (p * b - 1) := by
            rw [hp', hb']
            have hpb : (p' + 1) * (b' + 1) - 1 = p' * b' + p' + b' := by
              have h1 : (p' + 1) * (b' + 1) = (p' * b' + p' + b') + 1 := by ring
              omega
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hpb]
            ring
          rw [hthr]
          exact hn'
        · intro cS
          exact ih b hb_lt hb2 hr le_rfl cS
  exact exists_isNClique_kneserGraph_of_card_le hn (hfin m hm hr le_rfl) c

/-- **Alon–Frankl–Lovász Theorem (general nonuniform case)**: for `1 ≤ r`, `1 ≤ t`,
`k : Fin t → ℕ` with `∀ i, 1 ≤ k i`, and finite type `V` satisfying
`Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V`, every `t`-coloring
of `{s : Finset V // s.card = r}` admits some color `i : Fin t` with a monochromatic
`(k i)`-clique in `SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz {V : Type*} [Fintype V] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (k : Fin t → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hn : Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i :=
  alonFranklLovasz_of_uniform hr ht k hk hn
    (fun hm2 c' ↦ alonFranklLovasz_uniform hm2 hr ht (by simp) c') c

/-- **Alon–Frankl–Lovász Theorem (maximizer-indexed form)**: given `1 ≤ r`, `k : Fin t → ℕ` with
`∀ i, 2 ≤ k i`, a maximizer `i₀ : Fin t` (`∀ i, k i ≤ k i₀`), and
`k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1) ≤ Fintype.card V`, every `t`-coloring of
`{s : Finset V // s.card = r}` admits some color `i : Fin t` with a monochromatic `(k i)`-clique
in `SimpleGraph.kneserGraph V r`. -/
theorem alonFranklLovasz_of_max {V : Type*} [Fintype V] {r t : ℕ}
    (hr : 1 ≤ r) (k : Fin t → ℕ) (hk : ∀ i, 2 ≤ k i)
    (i₀ : Fin t) (hmax : ∀ i, k i ≤ k i₀)
    (hn : k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1) ≤ Fintype.card V)
    (c : {s : Finset V // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset V // s.card = r}),
      (SimpleGraph.kneserGraph V r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i := by
  have ht : 1 ≤ t := by
    have hi₀ : i₀.1 < t := i₀.isLt
    omega
  have hk1 : ∀ i, 1 ≤ k i := fun i ↦ by have := hk i; omega
  have hsup : Finset.univ.sup k = k i₀ :=
    le_antisymm (Finset.sup_le fun i _ ↦ hmax i) (Finset.le_sup (Finset.mem_univ i₀))
  have hsum : ∑ i : Fin t, (k i - 1) =
      (k i₀ - 1) + ∑ i ∈ Finset.univ.erase i₀, (k i - 1) :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ k i - 1) (Finset.mem_univ i₀)).symm
  have hn' : Finset.univ.sup k * (r - 1) + 1 + ∑ i : Fin t, (k i - 1) ≤ Fintype.card V := by
    rw [hsup, hsum]
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (hk1 i₀)
    have heq : k i₀ * (r - 1) + 1 + ((k i₀ - 1) + ∑ i ∈ Finset.univ.erase i₀, (k i - 1)) =
        k i₀ * r + ∑ i ∈ Finset.univ.erase i₀, (k i - 1) := by
      rw [hr', hm']
      simp only [Nat.add_sub_cancel]
      ring
    exact (le_of_eq heq).trans hn
  exact alonFranklLovasz hr ht k hk1 hn' c

/-- **Alon–Frankl–Lovász Theorem (sorted `Antitone` form on `Fin n`)**: for `1 ≤ r`, `1 ≤ t`,
a nonincreasing sequence `k : Fin t → ℕ` (`Antitone k`) with `∀ i, 2 ≤ k i`, and
`k ⟨0, ht⟩ * r + ∑ i ∈ Finset.univ.erase ⟨0, ht⟩, (k i - 1) ≤ n`, every `t`-coloring of
`{s : Finset (Fin n) // s.card = r}` admits some color `i : Fin t` with a monochromatic
`(k i)`-clique in `SimpleGraph.kneserGraph (Fin n) r`. -/
theorem alonFranklLovasz_antitone {n r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (k : Fin t → ℕ)
    (hanti : Antitone k) (hk : ∀ i, 2 ≤ k i)
    (hn : k ⟨0, ht⟩ * r + ∑ i ∈ Finset.univ.erase ⟨0, ht⟩, (k i - 1) ≤ n)
    (c : {s : Finset (Fin n) // s.card = r} → Fin t) :
    ∃ (i : Fin t) (ℱ : Finset {s : Finset (Fin n) // s.card = r}),
      (SimpleGraph.kneserGraph (Fin n) r).IsNClique (k i) ℱ ∧ ∀ s ∈ ℱ, c s = i :=
  alonFranklLovasz_of_max hr k hk ⟨0, ht⟩ (fun i ↦ hanti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    (by simpa using hn) c

end Finset
