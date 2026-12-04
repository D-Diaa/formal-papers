module

public import PaperLib.Combinatorics.Words.ToeplitzHoleDecay
public import PaperLib.Combinatorics.Words.ToeplitzSynchronization

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subword Complexity Lower Bound and Tight Order for Regular Toeplitz Words

Establishes the Cassaigne–Karhumäki (1997) polynomial lower bound and matching two-sided
asymptotic order on the one-sided subword complexity `InfiniteWord.oneSidedComplexity` of
non-periodic regular `(p, q)`-Toeplitz words `toeplitzWord w hw` (`0 < q < p`,
`d = gcd(p, q)`), building on `ToeplitzHoleDecay` and `ToeplitzSynchronization`:

- `le_oneSidedComplexity_toeplitzWord`: for any non-periodic `(p, q)`-Toeplitz word with
  `0 < q < p`, `C₁ * n^r ≤ oneSidedComplexity (toeplitzWord w hw) n` for all `n ≥ 1` with sharp
  exponent `r = log(p / d) / log(p / q)`.
- `oneSidedComplexity_toeplitzWord_bounds`: combined two-sided bounds
  `C₁ * n^r ≤ oneSidedComplexity (toeplitzWord w hw) n ≤ C₂ * n^r` for all `n ≥ 1`.
-/

@[expose] public section

universe u

namespace InfiniteWord

section ComplexityLowerBound

variable {α : Type u}

private lemma exists_mod_eq_of_coprime {P q : ℕ} (hP : 0 < P) (hc : Nat.Coprime P q)
    (B lb target : ℕ) :
    ∃ k : ℕ, lb ≤ k ∧ k < lb + P ∧ (B + k * q) % P = target % P := by
  let f : Fin P → Fin P := fun k ↦ ⟨(B + (lb + k.1) * q) % P, Nat.mod_lt _ hP⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hmod : (B + (lb + k₁.1) * q) % P = (B + (lb + k₂.1) * q) % P := congrArg Fin.val heq
    have hdvd_diff : ∀ a b : ℕ, a < P → b < P → a ≤ b →
        (B + (lb + a) * q) % P = (B + (lb + b) * q) % P → a = b := by
      intro a b ha_lt hb_lt hab hm
      have h1 : B + (lb + b) * q = B + (lb + a) * q + (b - a) * q := by
        calc B + (lb + b) * q
            = B + (lb + (a + (b - a))) * q := by rw [Nat.add_sub_cancel' hab]
          _ = B + (lb + a) * q + (b - a) * q := by ring
      have hsub_mod : ((b - a) * q) % P = 0 := by
        have hX : (B + (lb + a) * q) % P < P := Nat.mod_lt _ hP
        have hY : ((b - a) * q) % P < P := Nat.mod_lt _ hP
        have hZ : (B + (lb + a) * q) % P =
            ((B + (lb + a) * q) % P + ((b - a) * q) % P) % P := by
          rw [← Nat.add_mod, ← h1, hm]
        by_cases hsum : (B + (lb + a) * q) % P + ((b - a) * q) % P < P
        · conv_rhs at hZ => rw [Nat.mod_eq_of_lt hsum]
          omega
        · conv_rhs at hZ => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have hdvd' : P ∣ b - a := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hsub_mod)
      obtain ⟨t, ht⟩ := hdvd'
      rcases eq_zero_or_pos t with rfl | ht_pos
      · omega
      · have hlt : b - a < P := by omega
        nlinarith
    rcases le_total k₁.1 k₂.1 with hle | hle
    · exact Fin.ext (hdvd_diff k₁.1 k₂.1 k₁.isLt k₂.isLt hle hmod)
    · exact Fin.ext (hdvd_diff k₂.1 k₁.1 k₂.isLt k₁.isLt hle hmod.symm).symm
  have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨k, hk⟩ := hsurj ⟨target % P, Nat.mod_lt target hP⟩
  refine ⟨lb + k.1, by omega, by omega, congrArg Fin.val hk⟩

private def langMod (d : ℕ) (x : ℕ → α) (c : Fin d) (n : ℕ) : Set (List α) :=
  {u | ∃ i : ℕ, i % d = c.1 ∧ infSlice x i n = u}

private noncomputable def compMod (d : ℕ) (x : ℕ → α) (c : Fin d) (n : ℕ) : ℕ :=
  (langMod d x c n).ncard

private noncomputable def minCompMod (d : ℕ) [NeZero d] (x : ℕ → α) (n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c : Fin d ↦ compMod d x c n)

private lemma langMod_finite [Finite α] (d : ℕ) (x : ℕ → α) (c : Fin d) (n : ℕ) :
    (langMod d x c n).Finite :=
  (oneSidedLanguageOfLength_finite x n).subset fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩

private lemma one_le_minCompMod [Finite α] (d : ℕ) [NeZero d] (x : ℕ → α) (n : ℕ) :
    1 ≤ minCompMod d x n := by
  classical
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun c : Fin d ↦ compMod d x c n)
  rw [minCompMod, hc, compMod]
  have hne : (langMod d x c n).Nonempty := ⟨infSlice x c.1 n, c.1, Nat.mod_eq_of_lt c.isLt, rfl⟩
  exact (Set.ncard_pos (langMod_finite d x c n)).mpr hne

private lemma minCompMod_le_oneSidedComplexity [Finite α] (d : ℕ) [NeZero d] (x : ℕ → α) (n : ℕ) :
    minCompMod d x n ≤ oneSidedComplexity x n := by
  let c₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hle : minCompMod d x n ≤ compMod d x c₀ n := Finset.inf'_le _ (Finset.mem_univ c₀)
  refine hle.trans ?_
  exact Set.ncard_le_ncard (fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) (oneSidedLanguageOfLength_finite x n)

private lemma minCompMod_mono [Finite α] (d : ℕ) [NeZero d] (x : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    minCompMod d x m ≤ minCompMod d x n := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun c _ ↦ ?_
  have hle_c : compMod d x c m ≤ compMod d x c n := by
    have himg : (List.take m) '' (langMod d x c n) = langMod d x c m := by
      ext v
      simp only [Set.mem_image, langMod, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, him, rfl⟩, rfl⟩
        exact ⟨i, him, by rw [infSlice_take, Nat.min_eq_left hmn]⟩
      · rintro ⟨i, him, rfl⟩
        exact ⟨infSlice x i n, ⟨i, him, rfl⟩, by rw [infSlice_take, Nat.min_eq_left hmn]⟩
    rw [compMod, compMod, ← himg]
    exact Set.ncard_image_le (langMod_finite d x c n)
  exact (Finset.inf'_le _ (Finset.mem_univ c)).trans hle_c

private lemma mul_minCompMod_le_minCompMod_mul [Finite α] {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w)
    {L₀ : ℕ} (hsync : ∀ i j : ℕ,
      infSlice (toeplitzWord w hw) i L₀ = infSlice (toeplitzWord w hw) j L₀ →
      i % w.length.gcd (toeplitzHoleCount w) = j % w.length.gcd (toeplitzHoleCount w) →
      i % w.length = j % w.length)
    {a : ℕ} (ha : L₀ ≤ a * w.length) :
    let d := w.length.gcd (toeplitzHoleCount w)
    have : NeZero d := ⟨(Nat.gcd_pos_of_pos_left _ (length_pos_of_hasToeplitzHead hw)).ne'⟩
    (w.length / d) * minCompMod d (toeplitzWord w hw) (a * toeplitzHoleCount w) ≤
      minCompMod d (toeplitzWord w hw) (a * w.length) := by
  classical
  let x := toeplitzWord w hw
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let p' := p / d
  let q' := q / d
  have hp : 0 < p := length_pos_of_hasToeplitzHead hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hp_eq : p = d * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hp'_pos : 0 < p' := Nat.div_pos (Nat.gcd_le_left q hp) hd_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.gcd_le_right p hq) hd_pos
  have hc_qp : Nat.Coprime q' p' := (Nat.coprime_div_gcd_div_gcd hd_pos).symm
  have hc_qP : ∀ k₀ : ℕ, Nat.Coprime q' (p' ^ k₀) := fun k₀ ↦ hc_qp.pow_right k₀
  refine Finset.le_inf' Finset.univ_nonempty _ fun c' _ ↦ ?_
  let R_c : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 % d = c'.1)
  have hRc_card : R_c.card = p' := by
    have hbij : R_c.card = (Finset.univ : Finset (Fin p')).card := by
      refine Finset.card_bij (fun r _ ↦ ⟨r.1 / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (by
          rw [mul_comm, ← hp_eq]; exact r.isLt)⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [R_c, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        have hd1 : r₁.1 / d = r₂.1 / d := congrArg Fin.val heq
        have hd2 : r₁.1 % d = r₂.1 % d := hr₁.trans hr₂.symm
        exact Fin.ext ((Nat.div_add_mod r₁.1 d).symm.trans (by rw [hd1, hd2, Nat.div_add_mod]))
      · intro k _
        have hlt : k.1 * d + c'.1 < p := by
          have h1 : k.1 * d + d ≤ p' * d := by
            rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d k.isLt
          have h2 : p' * d = p := by rw [mul_comm]; exact hp_eq.symm
          have h3 := c'.isLt
          linarith
        refine ⟨⟨k.1 * d + c'.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c'.isLt]
        · exact Fin.ext (by
            dsimp only
            rw [add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt c'.isLt, Nat.zero_add])
    simpa using hbij
  let cOf (r : Fin p) : Fin d :=
    ⟨toeplitzHoleRank (toeplitzPatternRepeat w) r.1 % d, Nat.mod_lt _ hd_pos⟩
  let choosePos (r : Fin p) (u : List α) : ℕ :=
    if h : u ∈ langMod d x (cOf r) (a * q) then
      let j := Classical.choose h
      let k₀ := j + a * q
      let P := toeplitzPeriod w k₀
      let s := toeplitzHoleRank (toeplitzPatternRepeat w) r.1
      let m₀ := Classical.choose
        (exists_mod_eq_of_coprime hq'_pos (hc_qP k₀) (j / d) (s / d) (s / d))
      let m := m₀ + s * q'
      let b := (j + m * P - s) / q
      b * p + r.1
    else 0
  have hchoosePos_spec : ∀ r (u : List α) (hu : u ∈ langMod d x (cOf r) (a * q)),
      let j := Classical.choose hu
      let k₀ := j + a * q
      let P := toeplitzPeriod w k₀
      let s := toeplitzHoleRank (toeplitzPatternRepeat w) r.1
      let m₀ := Classical.choose
        (exists_mod_eq_of_coprime hq'_pos (hc_qP k₀) (j / d) (s / d) (s / d))
      let m := m₀ + s * q'
      let b := (j + m * P - s) / q
      choosePos r u = b * p + r.1 ∧
        b * q + s = j + m * P ∧
        (∀ (ℓ : ℕ) (hℓ : ℓ < a * q), x ((j + m * P) + ℓ) = u[ℓ]'(by
          have hmem : u ∈ oneSidedLanguageOfLength x (a * q) := by
            obtain ⟨i, _, hi⟩ := hu; exact ⟨i, hi⟩
          rw [length_eq_of_mem_oneSidedLanguageOfLength hmem]; exact hℓ)) := by
    intro r u hu
    let j := Classical.choose hu
    have hj_spec := Classical.choose_spec hu
    have hj_mod : j % d = (cOf r).1 := hj_spec.1
    let k₀ := j + a * q
    let P := toeplitzPeriod w k₀
    let s := toeplitzHoleRank (toeplitzPatternRepeat w) r.1
    have hm₀_spec := Classical.choose_spec
      (exists_mod_eq_of_coprime hq'_pos (hc_qP k₀) (j / d) (s / d) (s / d))
    let m₀ := Classical.choose
      (exists_mod_eq_of_coprime hq'_pos (hc_qP k₀) (j / d) (s / d) (s / d))
    let m := m₀ + s * q'
    let b := (j + m * P - s) / q
    have hP_eq : P = d * p' ^ k₀ := toeplitzPeriod_def w k₀
    have hp'k_pos : 0 < p' ^ k₀ := pow_pos hp'_pos k₀
    have hm_ge : s ≤ m := by
      have : s ≤ s * q' := Nat.le_mul_of_pos_right s hq'_pos
      omega
    have hm_le_P : s ≤ m * p' ^ k₀ := hm_ge.trans (Nat.le_mul_of_pos_right m hp'k_pos)
    have hP_pos : 0 < P := toeplitzPeriod_pos hwne k₀
    have hs_le_mP : s ≤ m * P := hm_ge.trans (Nat.le_mul_of_pos_right m hP_pos)
    have hm_mod : (j / d + m * p' ^ k₀) % q' = (s / d) % q' := by
      have hadd : j / d + m * p' ^ k₀ = (j / d + m₀ * p' ^ k₀) + (s * p' ^ k₀) * q' := by
        dsimp only [m]; ring
      rw [hadd, Nat.add_mul_mod_self_right, hm₀_spec.2.2]
    have hdiv_sub : q' ∣ (j / d + m * p' ^ k₀ - s / d) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : j / d + m * p' ^ k₀ = (j / d + m * p' ^ k₀ - s / d) + s / d := by
        have : s / d ≤ s := Nat.div_le_self s d
        exact (Nat.sub_add_cancel (this.trans (hm_le_P.trans (Nat.le_add_left _ _)))).symm
      have hmod_sum : (j / d + m * p' ^ k₀) % q' =
          ((j / d + m * p' ^ k₀ - s / d) % q' + (s / d) % q') % q' := by
        conv_lhs => rw [h1, Nat.add_mod]
      rw [hm_mod] at hmod_sum
      have hlt1 : (j / d + m * p' ^ k₀ - s / d) % q' < q' := Nat.mod_lt _ hq'_pos
      have hlt2 : (s / d) % q' < q' := Nat.mod_lt _ hq'_pos
      by_cases hsum : (j / d + m * p' ^ k₀ - s / d) % q' + (s / d) % q' < q'
      · conv_rhs at hmod_sum => rw [Nat.mod_eq_of_lt hsum]
        omega
      · conv_rhs at hmod_sum => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hfac_sub : j + m * P - s = d * (j / d + m * p' ^ k₀ - s / d) := by
      have hj_div := Nat.div_add_mod j d
      have hs_div := Nat.div_add_mod s d
      have hsd_le : s / d ≤ j / d + m * p' ^ k₀ :=
        (Nat.div_le_self s d).trans (hm_le_P.trans (Nat.le_add_left _ _))
      rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← mul_assoc, mul_comm d m, mul_assoc m d _,
        ← hP_eq]
      have hjm : d * (j / d) + s % d = j := by
        have : s % d = (cOf r).1 := rfl
        rw [← hj_mod] at this
        linarith
      omega
    have hq_dvd : q ∣ (j + m * P - s) := by
      rw [hfac_sub, hq_eq]
      exact mul_dvd_mul_left d hdiv_sub
    have hbq_eq : b * q + s = j + m * P := by
      have hdm := Nat.div_mul_cancel hq_dvd
      dsimp only [b]
      rw [hdm]
      omega
    refine ⟨by dsimp only [choosePos]; split_ifs; rfl, hbq_eq, fun ℓ hℓ ↦ ?_⟩
    have hℓ_lt : j + ℓ < k₀ := by omega
    have hper := toeplitzWord_add_mul_period_of_lt hw hℓ_lt m
    change x (j + ℓ + m * P) = x (j + ℓ) at hper
    have hu_eq : x (j + ℓ) = u[ℓ]'(by
        have hmem : u ∈ oneSidedLanguageOfLength x (a * q) := by
          obtain ⟨i, _, hi⟩ := hu; exact ⟨i, hi⟩
        exact (length_eq_of_mem_oneSidedLanguageOfLength hmem) ▸ hℓ) := by
      have h0 := congrArg (·[ℓ]?) hj_spec.2
      have hmem : u ∈ oneSidedLanguageOfLength x (a * q) := by
        obtain ⟨i, _, hi⟩ := hu; exact ⟨i, hi⟩
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hℓ),
        List.getElem?_eq_getElem ((length_eq_of_mem_oneSidedLanguageOfLength hmem) ▸ hℓ),
        getElem_infSlice, Option.some.injEq] at h0
      exact h0
    rw [show j + m * P + ℓ = (j + ℓ) + m * P by ring, hper, hu_eq]
  let dom : Set ((r : Fin p) × List α) := {z | z.1 ∈ R_c ∧ z.2 ∈ langMod d x (cOf z.1) (a * q)}
  let f : ((r : Fin p) × List α) → List α := fun z ↦ infSlice x (choosePos z.1 z.2) (a * p)
  have hmaps : Set.MapsTo f dom (langMod d x c' (a * p)) := by
    rintro ⟨r, u⟩ ⟨hr, hu⟩
    have hsp := hchoosePos_spec r u hu
    refine ⟨choosePos r u, ?_, rfl⟩
    have hmod_p : choosePos r u % p = r.1 := by
      rw [hsp.1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hmod_r : r.1 % d = c'.1 := (Finset.mem_filter.mp hr).2
    rw [← Nat.mod_mod_of_dvd (choosePos r u) (Nat.gcd_dvd_left p q), hmod_p, hmod_r]
  have hinj : dom.InjOn f := by
    rintro ⟨r₁, u₁⟩ ⟨hr₁, hu₁⟩ ⟨r₂, u₂⟩ ⟨hr₂, hu₂⟩ heq
    have hsp₁ := hchoosePos_spec r₁ u₁ hu₁
    have hsp₂ := hchoosePos_spec r₂ u₂ hu₂
    have hm₁ : choosePos r₁ u₁ % p = r₁.1 := by
      rw [hsp₁.1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt]
    have hm₂ : choosePos r₂ u₂ % p = r₂.1 := by
      rw [hsp₂.1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.isLt]
    have hmod_d : choosePos r₁ u₁ % d = choosePos r₂ u₂ % d := by
      have hd₁ : choosePos r₁ u₁ % d = c'.1 := by
        rw [← Nat.mod_mod_of_dvd (choosePos r₁ u₁) (Nat.gcd_dvd_left p q), hm₁]
        exact (Finset.mem_filter.mp hr₁).2
      have hd₂ : choosePos r₂ u₂ % d = c'.1 := by
        rw [← Nat.mod_mod_of_dvd (choosePos r₂ u₂) (Nat.gcd_dvd_left p q), hm₂]
        exact (Finset.mem_filter.mp hr₂).2
      exact hd₁.trans hd₂.symm
    have hsync_slice : infSlice x (choosePos r₁ u₁) L₀ = infSlice x (choosePos r₂ u₂) L₀ := by
      have h1 := congrArg (List.take L₀) heq
      dsimp only [f] at h1
      rwa [infSlice_take, infSlice_take, Nat.min_eq_left ha] at h1
    have hmod_eq : choosePos r₁ u₁ % p = choosePos r₂ u₂ % p := hsync _ _ hsync_slice hmod_d
    have hr_eq : r₁ = r₂ := Fin.ext (hm₁.symm.trans (hmod_eq.trans hm₂))
    subst hr_eq
    have hmem₁ : u₁ ∈ oneSidedLanguageOfLength x (a * q) := by
      obtain ⟨i, _, hi⟩ := hu₁; exact ⟨i, hi⟩
    have hmem₂ : u₂ ∈ oneSidedLanguageOfLength x (a * q) := by
      obtain ⟨i, _, hi⟩ := hu₂; exact ⟨i, hi⟩
    have hu_len₁ : u₁.length = a * q := length_eq_of_mem_oneSidedLanguageOfLength hmem₁
    have hu_len₂ : u₂.length = a * q := length_eq_of_mem_oneSidedLanguageOfLength hmem₂
    have hu_eq : u₁ = u₂ := by
      refine List.ext_getElem (hu_len₁.trans hu_len₂.symm) fun ℓ hℓ₁ hℓ₂ ↦ ?_
      have hℓ : ℓ < a * q := hu_len₁ ▸ hℓ₁
      let s := toeplitzHoleRank (toeplitzPatternRepeat w) r₁.1
      have hrank_add : toeplitzHoleRank (toeplitzPatternRepeat w) (r₁.1 + a * p) = s + a * q :=
        toeplitzHoleRank_patternRepeat_add_mul_length hwne a r₁.1
      have hbij := bijOn_toeplitzHoleRank_filter_range (toeplitzPatternRepeat w) (r₁.1 + a * p)
      have hsl_lt : s + ℓ < toeplitzHoleRank (toeplitzPatternRepeat w) (r₁.1 + a * p) := by omega
      obtain ⟨pos, hpos_mem, hpos_rank⟩ :=
        hbij.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hsl_lt))
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hpos_mem
      have hpos_ge : r₁.1 ≤ pos := by
        by_contra hlt
        have hsucc : toeplitzHoleRank (toeplitzPatternRepeat w) (pos + 1) =
            toeplitzHoleRank (toeplitzPatternRepeat w) pos + 1 := by
          simp [toeplitzHoleRank_succ, hpos_mem.2]
        have hm := toeplitzHoleRank_mono (toeplitzPatternRepeat w) (show pos + 1 ≤ r₁.1 by omega)
        dsimp only [s] at hpos_rank
        omega
      let t := pos - r₁.1
      have ht_lt : t < a * p := by omega
      have hread : ∀ {u} (hu : u ∈ langMod d x (cOf r₁) (a * q)),
          (infSlice x (choosePos r₁ u) (a * p))[t]'(by simp [ht_lt]) =
            u[ℓ]'(by
              have hmem : u ∈ oneSidedLanguageOfLength x (a * q) := by
                obtain ⟨i, _, hi⟩ := hu; exact ⟨i, hi⟩
              rw [length_eq_of_mem_oneSidedLanguageOfLength hmem]; exact hℓ) := by
        intro u hu
        have hsp := hchoosePos_spec r₁ u hu
        rw [getElem_infSlice, hsp.1]
        let j := Classical.choose hu
        let k₀ := j + a * q
        let P := toeplitzPeriod w k₀
        let m₀ := Classical.choose
          (exists_mod_eq_of_coprime hq'_pos (hc_qP k₀) (j / d) (s / d) (s / d))
        let m := m₀ + s * q'
        let b := (j + m * P - s) / q
        have hpat_none : toeplitzPatternRepeat w (b * p + r₁.1 + t) = none := by
          rw [show b * p + r₁.1 + t = pos + b * p by omega, toeplitzPatternRepeat_add_mul_length]
          exact hpos_mem.2
        have hrank_val : toeplitzHoleRank (toeplitzPatternRepeat w) (b * p + r₁.1 + t) =
            j + m * P + ℓ := by
          rw [show b * p + r₁.1 + t = pos + b * p by omega,
            toeplitzHoleRank_patternRepeat_add_mul_length hwne, hpos_rank]
          have hbq := hsp.2.1
          dsimp only [q, s, j, k₀, P, m₀, m, b] at hbq ⊢
          omega
        have hx_step : x (b * p + r₁.1 + t) = x (j + m * P + ℓ) := by
          rw [show x (b * p + r₁.1 + t) = toeplitzWord w hw (b * p + r₁.1 + t) from rfl,
            toeplitzWord_step hw, hpat_none, hrank_val]
        exact hx_step.trans (hsp.2.2 ℓ hℓ)
      have hget_eq := congrArg (·[t]?) heq
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact ht_lt),
        List.getElem?_eq_getElem (by rw [length_infSlice]; exact ht_lt),
        Option.some.injEq] at hget_eq
      exact (hread hu₁).symm.trans (hget_eq.trans (hread hu₂))
    subst hu_eq
    rfl
  have hncard := Set.ncard_le_ncard_of_injOn f hmaps hinj (langMod_finite d x c' (a * p))
  have hdom_fin : dom = ↑(R_c.sigma fun r ↦ (langMod_finite d x (cOf r) (a * q)).toFinset) := by
    ext ⟨r, u⟩
    simp [dom]
  have hdom_card : dom.ncard = ∑ r ∈ R_c, compMod d x (cOf r) (a * q) := by
    rw [hdom_fin, Set.ncard_coe_finset, Finset.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [compMod, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum_le : p' * minCompMod d x (a * q) ≤ ∑ r ∈ R_c, compMod d x (cOf r) (a * q) := by
    calc p' * minCompMod d x (a * q)
        = ∑ _r ∈ R_c, minCompMod d x (a * q) := by rw [Finset.sum_const, hRc_card, smul_eq_mul]
      _ ≤ ∑ r ∈ R_c, compMod d x (cOf r) (a * q) :=
          Finset.sum_le_sum fun r _ ↦ Finset.inf'_le _ (Finset.mem_univ _)
  exact hsum_le.trans (hdom_card ▸ hncard)

/-- **Lower subword complexity bound for non-periodic Toeplitz words**: if `HasToeplitzHead w`,
`0 < q`, and `¬ IsPeriodicOneSided (toeplitzWord w hw)`, then there exists `C₁ > 0` such that
`C₁ * n ^ (log (p / gcd p q) / log (p / q)) ≤ oneSidedComplexity (toeplitzWord w hw) n` for all
`n ≥ 1`. -/
theorem le_oneSidedComplexity_toeplitzWord [Finite α] {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w)
    (hnp : ¬ IsPeriodicOneSided (toeplitzWord w hw)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (Real.log ((w.length / w.length.gcd (toeplitzHoleCount w) : ℕ) : ℝ) /
        Real.log ((w.length : ℝ) / (toeplitzHoleCount w : ℝ))) ≤
        (oneSidedComplexity (toeplitzWord w hw) n : ℝ) := by
  let x := toeplitzWord w hw
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let p' := p / d
  let q' := q / d
  have hp : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.gcd_le_right p hq) hd_pos
  have hqp' : q' < p' := by
    by_contra hle
    have : d * p' ≤ d * q' := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
    rw [hp_eq, hq_eq] at this
    omega
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hp'_real : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (by omega : 0 < p')
  have hratio_eq : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have h1 : (p : ℝ) = (d : ℝ) * (p' : ℝ) := by exact_mod_cast hp_eq.symm
    have h2 : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq.symm
    rw [h1, h2]
    field_simp [hd_real.ne']
  by_cases hq'1 : q' = 1
  · have hr1 : Real.log (p' : ℝ) / Real.log ((p : ℝ) / (q : ℝ)) = 1 := by
      have hp'_gt1 : (1 : ℝ) < (p' : ℝ) := by exact_mod_cast (by omega : 1 < p')
      have hlog_ne : Real.log (p' : ℝ) ≠ 0 := (Real.log_pos hp'_gt1).ne'
      rw [hratio_eq, hq'1, Nat.cast_one, div_one, div_self hlog_ne]
    refine ⟨1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [hr1, one_mul, Real.rpow_one]
    have hrec := (isUniformlyRecurrentOneSided_toeplitzWord hw).isRecurrentOneSided
    have hmh : n + 1 ≤ oneSidedComplexity x n := by
      by_contra! hle
      exact hnp
        (@isPeriodicOneSided_of_isRecurrentOneSided_of_complexity_le _ _ x hrec n (by omega))
    have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    exact this.trans (by exact_mod_cast hmh)
  · obtain ⟨L₀, hL₀_ge1, hsync⟩ := exists_sync_length_mod_gcd_toeplitzWord hw hq hnp
    let L : ℕ → ℕ := Nat.rec L₀ (fun _ prev ↦ (prev / q + 1) * p)
    have hL_zero : L 0 = L₀ := rfl
    have hL_succ : ∀ k : ℕ, L (k + 1) = (L k / q + 1) * p := fun _ ↦ rfl
    have hL_mono : ∀ k : ℕ, L k < L (k + 1) := fun k ↦ by
      rw [hL_succ]
      have h1 : L k < (L k / q + 1) * q := by
        have hdm := Nat.div_add_mod (L k) q
        rw [mul_comm] at hdm
        have hmod := Nat.mod_lt (L k) hq
        rw [Nat.add_one_mul]
        dsimp only [q] at hdm hmod ⊢
        omega
      have h2 : (L k / q + 1) * q < (L k / q + 1) * p :=
        Nat.mul_lt_mul_of_pos_left hqp (Nat.succ_pos _)
      exact h1.trans h2
    have hL_ge : ∀ k : ℕ, L₀ ≤ L k := fun k ↦ by
      induction k with
      | zero => rw [hL_zero]
      | succ k ih => exact ih.trans (hL_mono k).le
    have hL_ge_add : ∀ k : ℕ, L 0 + k ≤ L k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have := hL_mono k
        omega
    have hcomp_pow : ∀ k : ℕ, p' ^ k ≤ minCompMod d x (L k) := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero]
        exact one_le_minCompMod d x (L 0)
      | succ k ih =>
        let a := L k / q + 1
        have haq : L k ≤ a * q := by
          have hdm := Nat.div_add_mod (L k) q
          rw [mul_comm] at hdm
          have hmod := Nat.mod_lt (L k) hq
          dsimp only [a, q] at hdm hmod ⊢
          rw [Nat.add_one_mul]
          omega
        have hap : L₀ ≤ a * w.length := by
          simpa [a, p, hL_succ] using hL_ge (k + 1)
        have h1 : p' * minCompMod d x (L k) ≤ p' * minCompMod d x (a * q) :=
          Nat.mul_le_mul_left p' (minCompMod_mono d x haq)
        have h2 : p' * minCompMod d x (a * q) ≤ minCompMod d x (L (k + 1)) := by
          simpa [p, q, d, p', a, x, hL_succ] using mul_minCompMod_le_minCompMod_mul hw hq hsync hap
        calc p' ^ (k + 1)
            = p' * p' ^ k := by rw [pow_succ']
          _ ≤ p' * minCompMod d x (L k) := Nat.mul_le_mul_left p' ih
          _ ≤ p' * minCompMod d x (a * q) := h1
          _ ≤ minCompMod d x (L (k + 1)) := h2
    let α_r : ℝ := (p : ℝ) / (q : ℝ)
    have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hα_gt1 : 1 < α_r := (one_lt_div hq_real).mpr (by exact_mod_cast hqp)
    let M : ℝ := (p : ℝ) / (α_r - 1)
    have hM_pos : 0 < M := div_pos hp_real (sub_pos.mpr hα_gt1)
    have hpM_eq : (p : ℝ) + M = α_r * M := by
      dsimp only [M]
      field_simp [(sub_pos.mpr hα_gt1).ne']
      ring
    let C_L : ℝ := (Nat.cast (L 0) : ℝ) + M
    have hC_L_pos : 0 < C_L := by positivity
    have hL_real_ub : ∀ k : ℕ, (Nat.cast (L k) : ℝ) ≤ C_L * α_r ^ k := fun k ↦ by
      have hfull : (Nat.cast (L k) : ℝ) + M ≤ C_L * α_r ^ k := by
        induction k with
        | zero => simp [C_L]
        | succ k ih =>
          have hdiv_real : ((L k / q : ℕ) : ℝ) ≤ (L k : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq_real]; exact_mod_cast Nat.div_mul_le_self (L k) q
          have hstep1 : (L (k + 1) : ℝ) ≤ α_r * (L k : ℝ) + (p : ℝ) := by
            have hcast : (L (k + 1) : ℝ) = (((L k / q : ℕ) : ℝ) + 1) * (p : ℝ) := by
              rw [hL_succ]; push_cast; rfl
            rw [hcast]
            exact (mul_le_mul_of_nonneg_right (add_le_add hdiv_real le_rfl)
              hp_real.le).trans_eq (by dsimp only [α_r]; ring)
          calc (L (k + 1) : ℝ) + M
              ≤ α_r * (L k : ℝ) + ((p : ℝ) + M) := by linarith
            _ = α_r * ((L k : ℝ) + M) := by rw [hpM_eq]; ring
            _ ≤ α_r * (C_L * α_r ^ k) := mul_le_mul_of_nonneg_left ih (by linarith)
            _ = C_L * α_r ^ (k + 1) := by rw [pow_succ']; ring
      linarith [hM_pos]
    let r : ℝ := Real.log (p' : ℝ) / Real.log α_r
    have hlog_α : 0 < Real.log α_r := Real.log_pos hα_gt1
    have hr_pos : 0 < r :=
      div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p'))) hlog_α
    have hα_rpow : α_r ^ r = (p' : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlog_α.ne',
        Real.exp_log hp'_real]
    let C₁ : ℝ := min ((L₀ : ℝ) ^ (-r)) ((C_L * α_r) ^ (-r))
    have hC₁_pos : 0 < C₁ := lt_min (Real.rpow_pos_of_pos (by exact_mod_cast hL₀_ge1) _)
      (Real.rpow_pos_of_pos (mul_pos hC_L_pos (by linarith)) _)
    refine ⟨C₁, hC₁_pos, fun n _ ↦ ?_⟩
    by_cases hn_lt : n < L₀
    · have h1 : (n : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hn_lt.le
      have h2 : (n : ℝ) ^ r ≤ (L₀ : ℝ) ^ r :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) h1 hr_pos.le
      have h3 : (L₀ : ℝ) ^ (-r) * (n : ℝ) ^ r ≤ 1 := by
        calc (L₀ : ℝ) ^ (-r) * (n : ℝ) ^ r
            ≤ (L₀ : ℝ) ^ (-r) * (L₀ : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)
          _ = 1 := by
              rw [← Real.rpow_add (by exact_mod_cast hL₀_ge1), neg_add_cancel, Real.rpow_zero]
      have hC₁_le : C₁ * (n : ℝ) ^ r ≤ 1 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h3
      have hpos_x : (1 : ℝ) ≤ (oneSidedComplexity x n : ℝ) := by
        exact_mod_cast oneSidedComplexity_pos x n
      exact hC₁_le.trans hpos_x
    · have hn_ge : L₀ ≤ n := Nat.le_of_not_lt hn_lt
      have hex : ∃ k : ℕ, n < L (k + 1) :=
        ⟨n, by have := hL_ge_add (n + 1); rw [hL_zero] at this; omega⟩
      let k := Nat.find hex
      have hk_lt : n < L (k + 1) := Nat.find_spec hex
      have hk_le : L k ≤ n := by
        rcases eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, hL_zero]; exact hn_ge
        · have hk_min := Nat.find_min hex (show k - 1 < k by omega)
          rw [show k - 1 + 1 = k by omega] at hk_min
          exact Nat.le_of_not_lt hk_min
      have hn_ub : (n : ℝ) ≤ (C_L * α_r) * α_r ^ k := by
        have h1 : (n : ℝ) ≤ (L (k + 1) : ℝ) := by exact_mod_cast hk_lt.le
        have h2 := hL_real_ub (k + 1)
        rw [pow_succ'] at h2
        linarith
      have hn_rpow : (n : ℝ) ^ r ≤ (C_L * α_r) ^ r * (p' : ℝ) ^ k := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_ub hr_pos.le
        have hbase_eq : ((C_L * α_r) * α_r ^ k) ^ r = (C_L * α_r) ^ r * (p' : ℝ) ^ k := by
          rw [Real.mul_rpow (mul_pos hC_L_pos (by linarith)).le (by positivity)]
          congr 1
          rw [← Real.rpow_natCast α_r k, ← Real.rpow_mul (by linarith), mul_comm (k : ℝ) r,
            Real.rpow_mul (by linarith), hα_rpow, Real.rpow_natCast]
        exact h1.trans_eq hbase_eq
      have hpk_lb : (C_L * α_r) ^ (-r) * (n : ℝ) ^ r ≤ (p' : ℝ) ^ k := by
        have hca_pos : 0 < C_L * α_r := mul_pos hC_L_pos (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hn_rpow (Real.rpow_nonneg hca_pos.le (-r))
        have h2 : (C_L * α_r) ^ (-r) * ((C_L * α_r) ^ r * (p' : ℝ) ^ k) = (p' : ℝ) ^ k := by
          rw [← mul_assoc, ← Real.rpow_add hca_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        exact h1.trans_eq h2
      have hcomp_lb : (p' : ℝ) ^ k ≤ (oneSidedComplexity x n : ℝ) := by
        have h1 : p' ^ k ≤ minCompMod d x (L k) := hcomp_pow k
        have h2 : minCompMod d x (L k) ≤ oneSidedComplexity x (L k) :=
          minCompMod_le_oneSidedComplexity d x (L k)
        have h3 : oneSidedComplexity x (L k) ≤ oneSidedComplexity x n :=
          oneSidedComplexity_mono x hk_le
        exact_mod_cast h1.trans (h2.trans h3)
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hpk_lb).trans
        hcomp_lb

/-- **Two-sided asymptotic subword complexity bounds for non-periodic `(p, q)`-Toeplitz words**
(`thm: factor complexities of Toeplitz words`, Cassaigne–Karhumäki 1997): for any pattern `w`
satisfying `HasToeplitzHead w`, `0 < q < p`, and non-periodic `toeplitzWord w hw`, there exist
`0 < C₁, C₂` such that for all `n ≥ 1`, `C₁ * n ^ r ≤ oneSidedComplexity (toeplitzWord w hw) n ≤
C₂ * n ^ r` where `r = log (p / gcd p q) / log (p / q)`. -/
theorem oneSidedComplexity_toeplitzWord_bounds [Finite α] {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w)
    (hnp : ¬ IsPeriodicOneSided (toeplitzWord w hw)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (Real.log ((w.length / w.length.gcd (toeplitzHoleCount w) : ℕ) : ℝ) /
        Real.log ((w.length : ℝ) / (toeplitzHoleCount w : ℝ))) ≤
          (oneSidedComplexity (toeplitzWord w hw) n : ℝ) ∧
        (oneSidedComplexity (toeplitzWord w hw) n : ℝ) ≤
          C₂ * (n : ℝ) ^ (Real.log ((w.length / w.length.gcd (toeplitzHoleCount w) : ℕ) : ℝ) /
            Real.log ((w.length : ℝ) / (toeplitzHoleCount w : ℝ))) := by
  let inst : Fintype α := Fintype.ofFinite α
  obtain ⟨C₁, hC₁, hlow⟩ := le_oneSidedComplexity_toeplitzWord hw hq hnp
  let C₂ : ℝ := (w.length.gcd (toeplitzHoleCount w) : ℝ) *
    (@Fintype.card α inst : ℝ) ^ (w.length / toeplitzHoleCount w + toeplitzHoleCount w)
  have hd_pos : 0 < w.length.gcd (toeplitzHoleCount w) :=
    Nat.gcd_pos_of_pos_left _ (length_pos_of_hasToeplitzHead hw)
  have hcard_pos : 0 < @Fintype.card α inst :=
    (@Fintype.card_pos_iff α inst).mpr ⟨toeplitzWord w hw 0⟩
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁, C₂, hC₁, hC₂_pos, fun n hn ↦ ⟨hlow n hn, ?_⟩⟩
  exact @oneSidedComplexity_toeplitzWord_le α inst w hw hq n hn

end ComplexityLowerBound

end InfiniteWord
