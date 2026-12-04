module

public import PaperLib.Combinatorics.Words.Toeplitz

import Mathlib.Tactic.Ring

/-!
# Synchronization and Non-Periodicity for Regular `(p, q)`-Toeplitz Words

Establishes non-periodicity and factor synchronization for regular `(p, q)`-Toeplitz words
`toeplitzWord w hw` (`HasToeplitzHead w`, `0 < q = toeplitzHoleCount w < p = w.length`,
`d = gcd(p, q)`), following Cassaigne–Karhumäki (1997):

- `forall_exists_ne_toeplitzWord_of_ne`: patterns containing two distinct letters generate
  non-constant Toeplitz words.
- `not_isPeriodicOneSided_toeplitzWord_of_coprime`: when `Nat.Coprime p q`, every non-constant
  Toeplitz word is non-periodic.
- `exists_sync_length_mod_gcd_toeplitzWord`: for any non-periodic `(p, q)`-Toeplitz word with
  `0 < q < p`, there exists `L₀ ≥ 1` forcing `i % d = j % d → i % p = j % p` whenever
  `infSlice (toeplitzWord w hw) i L₀ = infSlice (toeplitzWord w hw) j L₀`.
- `exists_sync_length_toeplitzWord`: mod-`p` synchronization corollary when `Nat.Coprime p q`.
-/

@[expose] public section

universe u

namespace InfiniteWord

section Synchronization

variable {α : Type u}

private lemma add_mul_period_of_period {β : Type*} {f : ℕ → β} {p : ℕ}
    (hf : ∀ n, f (n + p) = f n) (m n : ℕ) : f (n + m * p) = f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_one_mul, ← Nat.add_assoc, hf, ih]

private lemma period_gcd_of_periods {β : Type*} {f : ℕ → β} {A B : ℕ}
    (hA : ∀ n, f (n + A) = f n) (hB : ∀ n, f (n + B) = f n) :
    ∀ n : ℕ, f (n + A.gcd B) = f n := by
  induction A, B using Nat.gcd.induction with
  | H0 b => simpa using hB
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    refine ih (fun n ↦ ?_) hA
    have hdiv := Nat.div_add_mod b a
    rw [mul_comm] at hdiv
    have hmod_step : f (n + b % a) = f ((n + b % a) + (b / a) * a) :=
      (add_mul_period_of_period hA (b / a) (n + b % a)).symm
    rw [hmod_step, show n + b % a + b / a * a = n + b by omega, hB]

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

private lemma mul_add_mod_mul_of_lt {d X Y r : ℕ} (hY : 0 < Y) (hr : r < d) :
    (d * X + r) % (d * Y) = d * (X % Y) + r := by
  have hdiv := Nat.div_add_mod X Y
  have h1 : d * X + r = (X / Y) * (d * Y) + (d * (X % Y) + r) := by
    calc d * X + r = d * (Y * (X / Y) + X % Y) + r := by rw [hdiv]
      _ = (X / Y) * (d * Y) + (d * (X % Y) + r) := by ring
  have hlt : d * (X % Y) + r < d * Y := by
    have hm : X % Y + 1 ≤ Y := Nat.mod_lt X hY
    have hmul : d * (X % Y + 1) ≤ d * Y := Nat.mul_le_mul_left d hm
    rw [Nat.mul_add, mul_one] at hmul
    omega
  rw [h1, Nat.mul_add_mod_of_lt hlt]

private def toeplitzReplaceGen (u v : ℕ → Option α) (n : ℕ) : Option α :=
  match u n with
  | some a => some a
  | none => v (toeplitzHoleRank u n)

private lemma toeplitzHoleRank_replaceGen (u v : ℕ → Option α) (n : ℕ) :
    toeplitzHoleRank (toeplitzReplaceGen u v) n = toeplitzHoleRank v (toeplitzHoleRank u n) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [toeplitzHoleRank_succ, ih, toeplitzHoleRank_succ u n, toeplitzReplaceGen]
    cases u n with
    | some _ => simp
    | none => simp [toeplitzHoleRank_succ]

private lemma toeplitzStep_toeplitzReplaceGen (w : List (Option α)) (u v : ℕ → Option α) :
    toeplitzStep w (toeplitzReplaceGen u v) = toeplitzReplaceGen u (toeplitzStep w v) := by
  funext n
  rw [toeplitzStep_def, toeplitzReplaceGen, toeplitzReplaceGen]
  cases u n with
  | some _ => simp
  | none => simp [toeplitzStep_def, toeplitzHoleRank_replaceGen]

private lemma toeplitzIter_add_eq_replaceGen (w : List (Option α)) (K m : ℕ) :
    toeplitzIter w (K + m) = toeplitzReplaceGen (toeplitzIter w K) (toeplitzIter w m) := by
  induction m with
  | zero =>
    funext n
    rw [Nat.add_zero, toeplitzReplaceGen, toeplitzIter_zero]
    cases toeplitzIter w K n <;> rfl
  | succ m ih =>
    funext n
    rw [← Nat.add_assoc, toeplitzIter_succ, ih, toeplitzStep_toeplitzReplaceGen]
    rfl

private lemma toeplitzWord_eq_holeRank_of_toeplitzIter_eq_none {w : List (Option α)}
    (hw : HasToeplitzHead w) {K n : ℕ} (hn : toeplitzIter w K n = none) :
    toeplitzWord w hw n = toeplitzWord w hw (toeplitzHoleRank (toeplitzIter w K) n) := by
  let r := toeplitzHoleRank (toeplitzIter w K) n
  let m := max (n + 1) (r + 1)
  have h1 : some (toeplitzWord w hw n) = toeplitzIter w (K + m) n :=
    some_toeplitzWord_eq_toeplitzIter hw (by omega : n < K + m)
  have h2 : toeplitzIter w (K + m) n = toeplitzIter w m r := by
    rw [toeplitzIter_add_eq_replaceGen, toeplitzReplaceGen, hn]
  have h3 : some (toeplitzWord w hw r) = toeplitzIter w m r :=
    some_toeplitzWord_eq_toeplitzIter hw (by omega : r < m)
  exact Option.some.inj (h1.trans (h2.trans h3.symm))

private lemma mem_of_toeplitzWord {w : List (Option α)} (hw : HasToeplitzHead w) (n : ℕ) :
    some (toeplitzWord w hw n) ∈ w := by
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hp : 0 < w.length := length_pos_of_hasToeplitzHead hw
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [toeplitzWord_step hw n]
    cases h : toeplitzPatternRepeat w n with
    | some a =>
      simp only [toeplitzPatternRepeat_def, hwne, ↓reduceDIte] at h
      exact h ▸ List.getElem_mem (Nat.mod_lt n hp)
    | none =>
      exact ih _ (toeplitzHoleRank_lt_of_eq_none hw h)

private lemma false_of_some_none_sync_iter {w : List (Option α)} (hw : HasToeplitzHead w)
    (hq : 0 < toeplitzHoleCount w) {K M₀ P₀ L₀ i₁ j₁ t₀ : ℕ} {c : α}
    (hm₀ : P₀ = toeplitzPeriod w (M₀ + 1))
    (hL₀ : L₀ = toeplitzPeriod w K + (M₀ + P₀) * toeplitzPeriod w K)
    (hij : infSlice (toeplitzWord w hw) i₁ L₀ = infSlice (toeplitzWord w hw) j₁ L₀)
    (ht₀ : t₀ < toeplitzPeriod w K)
    (hconst_i : ∀ m : ℕ, toeplitzWord w hw ((i₁ + t₀) + m * toeplitzPeriod w K) = c)
    (hiter_j : toeplitzIter w K (j₁ + t₀) = none)
    (hu₀ : ∃ u₀ ≤ M₀,
      u₀ % w.length.gcd (toeplitzHoleCount w) =
        toeplitzHoleRank (toeplitzIter w K) (j₁ + t₀) % w.length.gcd (toeplitzHoleCount w) ∧
      toeplitzWord w hw u₀ ≠ c) : False := by
  let x := toeplitzWord w hw
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let p' := p / d
  let q' := q / d
  let P_K := toeplitzPeriod w K
  let H_K := toeplitzHolesPerPeriod w K
  have hp : 0 < p := length_pos_of_hasToeplitzHead hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hp'_pos : 0 < p' := Nat.div_pos (Nat.gcd_le_left q hp) hd_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.gcd_le_right p hq) hd_pos
  have hc_pq : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  let P'₀ := p' ^ (M₀ + 1)
  let Q_K := q' ^ K
  have hP'₀ : 0 < P'₀ := pow_pos hp'_pos _
  have hc_PQ : Nat.Coprime P'₀ Q_K := hc_pq.pow (M₀ + 1) K
  have hP₀_eq : P₀ = d * P'₀ := by rw [hm₀, toeplitzPeriod_def]
  have hHK_eq : H_K = d * Q_K := toeplitzHolesPerPeriod_def w K
  have hHK_pos : 0 < H_K := by rw [hHK_eq]; exact Nat.mul_pos hd_pos (pow_pos hq'_pos K)
  obtain ⟨u₀, hu₀_le, hu₀_mod, hu₀_ne⟩ := hu₀
  let B := toeplitzHoleRank (toeplitzIter w K) (j₁ + t₀)
  obtain ⟨k, hk_ge, hk_lt, hmod_eq⟩ := exists_mod_eq_of_coprime hP'₀ hc_PQ (B / d) u₀ (u₀ / d)
  have hP'₀_le_P₀ : P'₀ ≤ P₀ := by
    rw [hP₀_eq]; exact Nat.le_mul_of_pos_left P'₀ hd_pos
  have hk_bound : k < M₀ + P₀ := by omega
  have ht_lt : t₀ + k * P_K < L₀ := by
    have : k * P_K + P_K ≤ (M₀ + P₀) * P_K := by
      rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right P_K hk_bound
    dsimp only [P_K] at *
    omega
  have hxi : x (i₁ + (t₀ + k * P_K)) = c := by
    rw [show i₁ + (t₀ + k * P_K) = (i₁ + t₀) + k * P_K by ring]
    exact hconst_i k
  have hiter_jk : toeplitzIter w K (j₁ + (t₀ + k * P_K)) = none := by
    rw [show j₁ + (t₀ + k * P_K) = (j₁ + t₀) + k * P_K by ring,
      toeplitzIter_add_mul_period hwne]
    exact hiter_j
  have hrank_jk : toeplitzHoleRank (toeplitzIter w K) (j₁ + (t₀ + k * P_K)) = B + k * H_K := by
    rw [show j₁ + (t₀ + k * P_K) = (j₁ + t₀) + k * P_K by ring]
    exact toeplitzHoleRank_toeplitzIter_add_mul_period hwne K k (j₁ + t₀)
  have hxj : x (j₁ + (t₀ + k * P_K)) = x (B + k * H_K) := by
    rw [← hrank_jk]
    exact toeplitzWord_eq_holeRank_of_toeplitzIter_eq_none hw hiter_jk
  have hslice_eq := congrArg (·[t₀ + k * P_K]?) hij
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact ht_lt),
    List.getElem?_eq_getElem (by rw [length_infSlice]; exact ht_lt),
    getElem_infSlice, getElem_infSlice, Option.some.injEq] at hslice_eq
  have hBk_mod : (B + k * H_K) % P₀ = u₀ % P₀ := by
    have hB_div := Nat.div_add_mod B d
    have hu_div := Nat.div_add_mod u₀ d
    have hmod_lt : B % d < d := Nat.mod_lt B hd_pos
    have h1 : B + k * H_K = d * (B / d + k * Q_K) + B % d := by
      calc B + k * H_K = (d * (B / d) + B % d) + k * (d * Q_K) := by rw [hB_div, hHK_eq]
        _ = d * (B / d + k * Q_K) + B % d := by ring
    have h2 : u₀ = d * (u₀ / d) + B % d := by
      calc u₀ = d * (u₀ / d) + u₀ % d := hu_div.symm
        _ = d * (u₀ / d) + B % d := by rw [hu₀_mod]
    rw [h1, hP₀_eq, mul_add_mod_mul_of_lt hP'₀ hmod_lt, hmod_eq]
    conv_rhs => rw [h2, mul_add_mod_mul_of_lt hP'₀ hmod_lt]
  have hP₀_pos : 0 < P₀ := by rw [hm₀]; exact toeplitzPeriod_pos hwne _
  have hBk_ge : u₀ ≤ B + k * H_K := by
    have : k ≤ k * H_K := Nat.le_mul_of_pos_right k hHK_pos
    omega
  have hmult : ∃ t : ℕ, B + k * H_K = u₀ + t * P₀ := by
    have hdiv1 : ((B + k * H_K) / P₀) * P₀ + (B + k * H_K) % P₀ = B + k * H_K := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have hdiv2 : (u₀ / P₀) * P₀ + u₀ % P₀ = u₀ := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have hle_div : u₀ / P₀ ≤ (B + k * H_K) / P₀ := by
      by_contra hlt_div
      have h1 : (B + k * H_K) / P₀ + 1 ≤ u₀ / P₀ := by omega
      have h2 := Nat.mul_le_mul_right P₀ h1
      rw [Nat.add_one_mul] at h2
      omega
    have hle_mul : (u₀ / P₀) * P₀ ≤ ((B + k * H_K) / P₀) * P₀ := Nat.mul_le_mul_right P₀ hle_div
    refine ⟨(B + k * H_K) / P₀ - u₀ / P₀, ?_⟩
    rw [Nat.sub_mul]
    omega
  obtain ⟨t, ht⟩ := hmult
  have hper_x : x (B + k * H_K) = x u₀ := by
    rw [ht, hm₀]
    exact toeplitzWord_add_mul_period_of_lt hw (by omega : u₀ < M₀ + 1) t
  exact hu₀_ne (hper_x.symm.trans (hxj.symm.trans (hslice_eq.symm.trans hxi)))

private lemma exists_sync_length_of_nonconstant_mod_gcd {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w)
    (hnc : ∃ b : Fin (w.length.gcd (toeplitzHoleCount w)),
      ∀ c : α, ∃ u : ℕ, u % w.length.gcd (toeplitzHoleCount w) = b.1 ∧
        toeplitzWord w hw u ≠ c) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ i j : ℕ, infSlice (toeplitzWord w hw) i L₀ = infSlice (toeplitzWord w hw) j L₀ →
        i % w.length.gcd (toeplitzHoleCount w) = j % w.length.gcd (toeplitzHoleCount w) →
        i % w.length = j % w.length := by
  classical
  let x := toeplitzWord w hw
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let p' := p / d
  let q' := q / d
  have hp : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hp'_pos : 0 < p' := Nat.div_pos (Nat.gcd_le_left q hp) hd_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.gcd_le_right p hq) hd_pos
  have hc_pq : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hd_pos
  let Sconst : Set (Fin d) := {b | ∃ c : α, ∀ u : ℕ, u % d = b.1 → x u = c}
  have hSconst_ne : Sconst ≠ Set.univ := by
    intro huniv
    obtain ⟨b₀, hb₀⟩ := hnc
    have hmem : b₀ ∈ Sconst := by rw [huniv]; exact Set.mem_univ _
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨u, hu_mod, hu_ne⟩ := hb₀ c
    exact hu_ne (hc u hu_mod)
  let K := d + 1
  let P_K := toeplitzPeriod w K
  let H_K := toeplitzHolesPerPeriod w K
  have hP_K_pos : 0 < P_K := toeplitzPeriod_pos hwne K
  have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
  have hp_dvd_PK : p ∣ P_K := by
    have hp_eq : p = d * p' := (Nat.mul_div_cancel' hd_dvd_p).symm
    have hPK_eq : P_K = d * p' ^ (d + 1) := toeplitzPeriod_def w K
    rw [hPK_eq, pow_succ', ← mul_assoc, ← hp_eq]
    exact dvd_mul_right p _
  have hd_dvd_PK : d ∣ P_K := hd_dvd_p.trans hp_dvd_PK
  have hd_dvd_HK : d ∣ H_K := by
    rw [show H_K = toeplitzHolesPerPeriod w K from rfl, toeplitzHolesPerPeriod_def]
    exact dvd_mul_right d _
  let witness (b : Fin d) (o : Option α) : ℕ :=
    match o with
    | none => 0
    | some c => if h : ∃ u : ℕ, u % d = b.1 ∧ x u ≠ c then Classical.choose h else 0
  let M₀ : ℕ := ((List.finRange d).flatMap fun b ↦ w.map (witness b)).foldr max 0
  have hwitness_le : ∀ (b : Fin d), b ∉ Sconst → ∀ {c : α}, some c ∈ w →
      ∃ u ≤ M₀, u % d = b.1 ∧ x u ≠ c := by
    intro b hb_nc c hmem
    have hex : ∃ u : ℕ, u % d = b.1 ∧ x u ≠ c := by
      by_contra! hall
      exact hb_nc ⟨c, hall⟩
    let u := witness b (some c)
    have hu_spec : u % d = b.1 ∧ x u ≠ c := by
      dsimp only [u, witness]
      split_ifs
      exact Classical.choose_spec hex
    have hu_mem : u ∈ (List.finRange d).flatMap fun b ↦ w.map (witness b) :=
      List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨some c, hmem, rfl⟩⟩
    have hu_le : u ≤ M₀ := by
      have aux : ∀ l : List ℕ, u ∈ l → u ≤ l.foldr max 0 := fun l hl ↦ by
        induction l with
        | nil => simp at hl
        | cons y ys ih =>
          rcases List.mem_cons.mp hl with rfl | hys
          · exact le_max_left _ _
          · exact (ih hys).trans (le_max_right _ _)
      exact aux _ hu_mem
    exact ⟨u, hu_le, hu_spec⟩
  let m₀ := M₀ + 1
  let P₀ := toeplitzPeriod w m₀
  let L₀ := P_K + (M₀ + P₀) * P_K
  have hL₀_ge : 1 ≤ L₀ := by omega
  refine ⟨L₀, hL₀_ge, fun i j hij hmod_d ↦ ?_⟩
  by_contra hne_mod_p
  let isConstK (a : ℕ) : Option α :=
    match toeplitzIter w K a with
    | some c => some c
    | none =>
      let b : Fin d := ⟨toeplitzHoleRank (toeplitzIter w K) a % d, Nat.mod_lt _ hd_pos⟩
      if h : b ∈ Sconst then some (Classical.choose h) else none
  have hisConstK_per : ∀ a : ℕ, isConstK (a + P_K) = isConstK a := by
    intro a
    dsimp only [isConstK]
    rw [toeplitzIter_add_period hwne K a]
    cases toeplitzIter w K a with
    | some _ => rfl
    | none =>
      have hrank : toeplitzHoleRank (toeplitzIter w K) (a + P_K) % d =
          toeplitzHoleRank (toeplitzIter w K) a % d := by
        rw [toeplitzHoleRank_toeplitzIter_add_period hwne K a]
        obtain ⟨t, ht⟩ := hd_dvd_HK
        have hHK_td : toeplitzHolesPerPeriod w K = t * d := by
          change H_K = t * d; rw [ht, mul_comm]
        rw [hHK_td, Nat.add_mul_mod_self_right]
      simp [hrank]
  have hisConstK_some_spec : ∀ a c, isConstK a = some c →
      some c ∈ w ∧ ∀ m : ℕ, x (a + m * P_K) = c := by
    intro a c hca
    dsimp only [isConstK] at hca
    cases hiter : toeplitzIter w K a with
    | some c' =>
      rw [hiter] at hca
      have heq : c' = c := Option.some.inj hca
      subst heq
      have hx_all : ∀ m : ℕ, x (a + m * P_K) = c' := fun m ↦ by
        have hper : toeplitzIter w K (a + m * P_K) = some c' := by
          rw [toeplitzIter_add_mul_period hwne, hiter]
        exact toeplitzIter_eq_some_toeplitzWord hw c' hper
      have hxa : toeplitzWord w hw a = c' := by simpa using hx_all 0
      exact ⟨hxa ▸ mem_of_toeplitzWord hw a, hx_all⟩
    | none =>
      rw [hiter] at hca
      dsimp only at hca
      split_ifs at hca with hb
      have heq : Classical.choose hb = c := Option.some.inj hca
      have hspec := Classical.choose_spec hb
      rw [heq] at hspec
      have hx_all : ∀ m : ℕ, x (a + m * P_K) = c := fun m ↦ by
        have hiter_m : toeplitzIter w K (a + m * P_K) = none := by
          rw [toeplitzIter_add_mul_period hwne, hiter]
        change toeplitzWord w hw (a + m * P_K) = c
        rw [toeplitzWord_eq_holeRank_of_toeplitzIter_eq_none hw hiter_m,
          toeplitzHoleRank_toeplitzIter_add_mul_period hwne]
        apply hspec
        obtain ⟨t, ht⟩ := hd_dvd_HK
        have hHK_dt : toeplitzHolesPerPeriod w K = d * t := ht
        rw [hHK_dt, show m * (d * t) = (m * t) * d by ring, Nat.add_mul_mod_self_right]
      have hxa : toeplitzWord w hw a = c := by simpa using hx_all 0
      exact ⟨hxa ▸ mem_of_toeplitzWord hw a, hx_all⟩
  have hisConstK_none_spec : ∀ a, isConstK a = none →
      toeplitzIter w K a = none ∧
        (⟨toeplitzHoleRank (toeplitzIter w K) a % d, Nat.mod_lt _ hd_pos⟩ : Fin d) ∉ Sconst := by
    intro a ha
    dsimp only [isConstK] at ha
    cases hiter : toeplitzIter w K a with
    | some _ => simp [hiter] at ha
    | none =>
      rw [hiter] at ha
      dsimp only at ha
      split_ifs at ha with hb
      exact ⟨rfl, hb⟩
  let R₁ := i % P_K
  let R₂ := j % P_K
  let S_K := (R₂ + P_K - R₁) % P_K
  have hR₁_lt : R₁ < P_K := Nat.mod_lt i hP_K_pos
  have hR₂_lt : R₂ < P_K := Nat.mod_lt j hP_K_pos
  have hS_K_pos : 0 < S_K := by
    by_contra h0
    have hSK0 : S_K = 0 := Nat.eq_zero_of_not_pos h0
    have hdvd : P_K ∣ (R₂ + P_K - R₁) := Nat.dvd_of_mod_eq_zero hSK0
    have hR_eq : R₁ = R₂ := by
      obtain ⟨t, ht⟩ := hdvd
      rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
      · omega
      · omega
      · have : 2 * P_K ≤ t * P_K := Nat.mul_le_mul_right P_K ht2
        rw [mul_comm P_K t] at ht; omega
    have h1 : i % p = R₁ % p := (Nat.mod_mod_of_dvd i hp_dvd_PK).symm
    have h2 : j % p = R₂ % p := (Nat.mod_mod_of_dvd j hp_dvd_PK).symm
    exact hne_mod_p (h1.trans ((congrArg (· % p) hR_eq).trans h2.symm))
  have hj_mod : j % P_K = (i + S_K) % P_K := by
    calc j % P_K = (R₂ + P_K) % P_K := by rw [Nat.add_mod_right, Nat.mod_mod]
      _ = (R₁ + (R₂ + P_K - R₁)) % P_K := by congr 1; omega
      _ = (R₁ + S_K) % P_K := by simp [S_K, Nat.add_mod_mod]
      _ = (i + S_K) % P_K := Nat.mod_add_mod i P_K S_K
  have hisConstK_per_S : ∀ a : ℕ, isConstK (a + S_K) = isConstK a := by
    have hmod_isConst : ∀ n, isConstK n = isConstK (n % P_K) := fun n ↦ by
      have hdiv := Nat.div_add_mod n P_K
      have hmul := add_mul_period_of_period hisConstK_per
      conv_lhs => rw [← hdiv, add_comm, mul_comm, hmul]
    intro a
    rw [hmod_isConst a, hmod_isConst (a + S_K)]
    let a₀ := a % P_K
    have ha₀_lt : a₀ < P_K := Nat.mod_lt a hP_K_pos
    let t₀ := (a₀ + P_K - R₁) % P_K
    have ht₀_lt : t₀ < P_K := Nat.mod_lt _ hP_K_pos
    have hit₀ : (i + t₀) % P_K = a₀ := by
      calc (i + t₀) % P_K = (R₁ + t₀) % P_K := (Nat.mod_add_mod i P_K t₀).symm
        _ = (R₁ + (a₀ + P_K - R₁)) % P_K := by simp [t₀, Nat.add_mod_mod]
        _ = (a₀ + P_K) % P_K := by congr 1; omega
        _ = a₀ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha₀_lt]
    have hjt₀ : (j + t₀) % P_K = (a + S_K) % P_K := by
      calc (j + t₀) % P_K = (R₂ + t₀) % P_K := (Nat.mod_add_mod j P_K t₀).symm
        _ = ((i + S_K) % P_K + t₀) % P_K := by dsimp only [R₂]; rw [hj_mod]
        _ = (i + S_K + t₀) % P_K := Nat.mod_add_mod (i + S_K) P_K t₀
        _ = (i + t₀ + S_K) % P_K := by congr 1; ring
        _ = ((i + t₀) % P_K + S_K) % P_K := (Nat.mod_add_mod (i + t₀) P_K S_K).symm
        _ = (a % P_K + S_K) % P_K := by rw [hit₀]
        _ = (a + S_K) % P_K := Nat.mod_add_mod a P_K S_K
    have hi_const : isConstK (i + t₀) = isConstK a₀ := by rw [hmod_isConst (i + t₀), hit₀]
    have hj_const : isConstK (j + t₀) = isConstK ((a + S_K) % P_K) := by
      rw [hmod_isConst (j + t₀), hjt₀]
    rw [← hi_const, ← hj_const]
    symm
    cases hi_c : isConstK (i + t₀) with
    | some c₁ =>
      cases hj_c : isConstK (j + t₀) with
      | some c₂ =>
        obtain ⟨_, hi_all⟩ := hisConstK_some_spec (i + t₀) c₁ hi_c
        obtain ⟨_, hj_all⟩ := hisConstK_some_spec (j + t₀) c₂ hj_c
        have hslice_eq := congrArg (·[t₀]?) hij
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
          List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
          getElem_infSlice, getElem_infSlice, Option.some.injEq] at hslice_eq
        change x (i + t₀) = x (j + t₀) at hslice_eq
        have h1 : x (i + t₀) = c₁ := by simpa using hi_all 0
        have h2 : x (j + t₀) = c₂ := by simpa using hj_all 0
        rw [h1, h2] at hslice_eq
        rw [hslice_eq]
      | none =>
        obtain ⟨hc₁_mem, hi_all⟩ := hisConstK_some_spec (i + t₀) c₁ hi_c
        obtain ⟨hiter, hb⟩ := hisConstK_none_spec (j + t₀) hj_c
        exact absurd (false_of_some_none_sync_iter hw hq rfl rfl hij ht₀_lt
          hi_all hiter (hwitness_le _ hb hc₁_mem)) False.elim
    | none =>
      cases hj_c : isConstK (j + t₀) with
      | none => rfl
      | some c₂ =>
        obtain ⟨hc₂_mem, hj_all⟩ := hisConstK_some_spec (j + t₀) c₂ hj_c
        obtain ⟨hiter, hb⟩ := hisConstK_none_spec (i + t₀) hi_c
        exact absurd (false_of_some_none_sync_iter hw hq rfl rfl hij.symm ht₀_lt
          hj_all hiter (hwitness_le _ hb hc₂_mem)) False.elim
  let g_K := S_K.gcd P_K
  have hisConstK_per_g : ∀ a : ℕ, isConstK (a + g_K) = isConstK a :=
    period_gcd_of_periods hisConstK_per_S hisConstK_per
  let c₀ := ((Finset.range g_K).filter (fun a ↦ isConstK a = none)).card
  have hblock : ∀ m : ℕ,
      ((Finset.Ico (m * g_K) ((m + 1) * g_K)).filter (fun a ↦ isConstK a = none)).card = c₀ := by
    intro m
    refine Finset.card_bij (fun a _ ↦ a - m * g_K) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha ⊢
      refine ⟨by rw [Nat.add_one_mul] at ha; omega, ?_⟩
      have heq : (a - m * g_K) + m * g_K = a := by rw [Nat.add_one_mul] at ha; omega
      rw [← ha.2]
      conv_rhs => rw [← heq]
      exact (add_mul_period_of_period hisConstK_per_g m (a - m * g_K)).symm
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨m * g_K + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
        by rw [Nat.add_one_mul]; omega⟩, ?_⟩, by omega⟩
      rw [Nat.add_comm (m * g_K) r, add_mul_period_of_period hisConstK_per_g]
      exact hr.2
  have hmul_c₀ : ∀ j : ℕ,
      ((Finset.range (j * g_K)).filter (fun a ↦ isConstK a = none)).card = j * c₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpart : Finset.range ((j + 1) * g_K) =
          Finset.range (j * g_K) ∪ Finset.Ico (j * g_K) ((j + 1) * g_K) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Nat.add_one_mul]
        omega
      have hdisj : Disjoint (Finset.range (j * g_K)) (Finset.Ico (j * g_K) ((j + 1) * g_K)) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Ico]; omega
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock,
        Nat.add_one_mul]
  let m_K := P_K / g_K
  have hm_K_eq : m_K * g_K = P_K := Nat.div_mul_cancel (Nat.gcd_dvd_right S_K P_K)
  let Snonconst : Finset (Fin d) := Finset.univ.filter (fun b ↦ b ∉ Sconst)
  have hSnc_pos : 0 < Snonconst.card := by
    rw [Finset.card_pos]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hSconst_ne
    ext b
    simp only [Set.mem_univ, iff_true]
    by_contra hb_not
    have hmem : b ∈ Snonconst := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_not⟩
    rw [hempty] at hmem
    simp at hmem
  have hSnc_le : Snonconst.card ≤ d := by
    simpa [Snonconst] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) _
  have hcount_PK :
      ((Finset.range P_K).filter (fun a ↦ isConstK a = none)).card =
        q' ^ K * Snonconst.card := by
    have hrank_PK : toeplitzHoleRank (toeplitzIter w K) P_K = H_K := by
      have h := toeplitzHoleRank_toeplitzIter_add_period hwne K 0
      simpa [P_K, H_K] using h
    have hbij := bijOn_toeplitzHoleRank_filter_range (toeplitzIter w K) P_K
    rw [hrank_PK] at hbij
    have hcard1 :
        ((Finset.range P_K).filter (fun a ↦ isConstK a = none)).card =
          ((Finset.range H_K).filter
            (fun r ↦ (⟨r % d, Nat.mod_lt _ hd_pos⟩ : Fin d) ∈ Snonconst)).card := by
      refine Finset.card_bij (fun a _ ↦ toeplitzHoleRank (toeplitzIter w K) a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        obtain ⟨hiter, hb⟩ := hisConstK_none_spec a ha.2
        have hlt : toeplitzHoleRank (toeplitzIter w K) a ∈ Finset.range H_K := by
          rw [← Finset.mem_coe]
          exact hbij.mapsTo (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.1,
            hiter⟩))
        exact ⟨Finset.mem_range.mp hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have h1 := (hisConstK_none_spec a₁ ha₁.2).1
        have h2 := (hisConstK_none_spec a₂ ha₂.2).1
        exact hbij.injOn
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₁.1, h1⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₂.1, h2⟩)) heq
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨a, ha_mem, ha_rank⟩ :=
          hbij.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hr.1))
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha_mem
        have hb_mem : (⟨toeplitzHoleRank (toeplitzIter w K) a % d, Nat.mod_lt _ hd_pos⟩ : Fin d) ∉
            Sconst := by
          rw [ha_rank]; exact (Finset.mem_filter.mp hr.2).2
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_mem.1, ?_⟩, ha_rank⟩
        dsimp only [isConstK]
        rw [ha_mem.2]
        simp [hb_mem]
    have hcard2 :
        ((Finset.range H_K).filter
          (fun r ↦ (⟨r % d, Nat.mod_lt _ hd_pos⟩ : Fin d) ∈ Snonconst)).card =
          ((Finset.range (q' ^ K)) ×ˢ Snonconst).card := by
      refine Finset.card_bij (fun r _ ↦ (r / d, ⟨r % d, Nat.mod_lt _ hd_pos⟩)) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
        have hr_lt : r < (q' ^ K) * d := by
          rw [show (q' ^ K) * d = H_K by rw [mul_comm]; exact (toeplitzHolesPerPeriod_def w K).symm]
          exact hr.1
        exact ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr hr_lt, hr.2⟩
      · intro r₁ _ r₂ _ heq
        have h1 : r₁ / d = r₂ / d := congrArg Prod.fst heq
        have h2 : r₁ % d = r₂ % d := congrArg (fun z ↦ z.2.1) heq
        exact (Nat.div_add_mod r₁ d).symm.trans (by rw [h1, h2, Nat.div_add_mod])
      · intro z hz
        simp only [Finset.mem_product, Finset.mem_range] at hz
        refine ⟨z.1 * d + z.2.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have h1 : z.1 * d + d ≤ (q' ^ K) * d := by
            rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right d hz.1
          have h2 : H_K = (q' ^ K) * d := by rw [mul_comm]; exact toeplitzHolesPerPeriod_def w K
          have h3 := z.2.isLt
          omega
        · have hmod_z : (z.1 * d + z.2.1) % d = z.2.1 := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2.isLt]
          have hfin_z : (⟨(z.1 * d + z.2.1) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = z.2 :=
            Fin.ext hmod_z
          exact hfin_z.symm ▸ hz.2
        · have hdiv_z : (z.1 * d + z.2.1) / d = z.1 := by
            rw [add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt z.2.isLt, Nat.zero_add]
          have hmod_z : (z.1 * d + z.2.1) % d = z.2.1 := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2.isLt]
          exact Prod.ext hdiv_z (Fin.ext hmod_z)
    rw [hcard1, hcard2, Finset.card_product, Finset.card_range]
  have hm_K_dvd : m_K ∣ q' ^ K * Snonconst.card := by
    refine ⟨c₀, ?_⟩
    rw [← hcount_PK, ← hm_K_eq, hmul_c₀ m_K]
  let g₀ := S_K.gcd p
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right S_K hp
  have hg₀_lt : g₀ < p := by
    have hs_pos : 0 < S_K % p := Nat.pos_of_ne_zero fun h0 ↦ by
      have hdiv : p ∣ S_K := Nat.dvd_of_mod_eq_zero h0
      have hS1 : (R₁ + S_K) % p = R₂ % p := by
        have hP1 : (R₁ + S_K) % P_K = R₂ := by
          dsimp only [R₁, R₂]
          exact (Nat.mod_add_mod i P_K S_K).trans hj_mod.symm
        have hP2 := congrArg (· % p) hP1
        simpa [Nat.mod_mod_of_dvd _ hp_dvd_PK] using hP2
      have hadd : (R₁ + S_K) % p = R₁ % p := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod]
      have h1 : R₁ % p = R₂ % p := hadd.symm.trans hS1
      rw [← Nat.mod_mod_of_dvd i hp_dvd_PK, ← Nat.mod_mod_of_dvd j hp_dvd_PK] at hne_mod_p
      exact hne_mod_p h1
    have hlt_s : S_K % p < p := Nat.mod_lt S_K hp
    have hle_s : (S_K % p).gcd p ≤ S_K % p := Nat.gcd_le_left p hs_pos
    have hgcd_eq : g₀ = (S_K % p).gcd p := by
      dsimp only [g₀]
      rw [Nat.gcd_comm, Nat.gcd_rec p S_K, Nat.gcd_comm]
    omega
  let u := S_K / g₀
  let m := p / g₀
  have hg₀_dvd_S : g₀ ∣ S_K := Nat.gcd_dvd_left S_K p
  have hg₀_dvd_p : g₀ ∣ p := Nat.gcd_dvd_right S_K p
  have hcop_um : Nat.Coprime u m := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hm_ge2 : 2 ≤ m := by
    have : g₀ * m = p := Nat.mul_div_cancel' hg₀_dvd_p
    by_contra hlt
    have hle1 : m ≤ 1 := by omega
    have : g₀ * m ≤ g₀ * 1 := Nat.mul_le_mul_left g₀ hle1
    omega
  have hd_dvd_S : d ∣ S_K := by
    have hd_mod_eq : R₁ % d = R₂ % d := by
      rw [← Nat.mod_mod_of_dvd i hd_dvd_PK, ← Nat.mod_mod_of_dvd j hd_dvd_PK] at hmod_d
      exact hmod_d
    have hd_div1 : d * (R₁ / d) + R₁ % d = R₁ := Nat.div_add_mod R₁ d
    have hd_div2 : d * (R₂ / d) + R₂ % d = R₂ := Nat.div_add_mod R₂ d
    have hdvd_sub : d ∣ R₂ + P_K - R₁ := by
      obtain ⟨t, ht⟩ := hd_dvd_PK
      have h1 : d * (R₁ / d) ≤ d * (R₂ / d + t) := by rw [Nat.mul_add, ← ht]; omega
      have hle1 : R₁ / d ≤ R₂ / d + t := (Nat.mul_le_mul_left_iff hd_pos).mp h1
      refine ⟨R₂ / d + t - R₁ / d, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← ht]
      omega
    have hmod_SK : (R₂ + P_K - R₁) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd_sub
    have hSK_mod : S_K % d = 0 := by
      dsimp only [S_K]
      rw [Nat.mod_mod_of_dvd _ hd_dvd_PK, hmod_SK]
    exact Nat.dvd_of_mod_eq_zero hSK_mod
  have hd_dvd_g₀ : d ∣ g₀ := Nat.dvd_gcd hd_dvd_S hd_dvd_p
  have hm_dvd_p' : m ∣ p' := by
    obtain ⟨g₁, hg₁⟩ := hd_dvd_g₀
    refine ⟨g₁, ?_⟩
    have h1 : d * p' = d * (m * g₁) := by
      calc d * p' = p := Nat.mul_div_cancel' hd_dvd_p
        _ = g₀ * m := (Nat.mul_div_cancel' hg₀_dvd_p).symm
        _ = d * (m * g₁) := by rw [hg₁]; ring
    exact mul_left_cancel₀ hd_pos.ne' h1
  let ℓ := m.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd_m : ℓ ∣ m := Nat.minFac_dvd m
  have hℓ_dvd_p' : ℓ ∣ p' := hℓ_dvd_m.trans hm_dvd_p'
  have hℓ_ndvd_q' : ¬ ℓ ∣ q' := fun hdvd ↦
    hℓ_prime.not_dvd_one (hc_pq ▸ Nat.dvd_gcd hℓ_dvd_p' hdvd)
  have hℓ_ndvd_u : ¬ ℓ ∣ u := fun hdvd ↦
    hℓ_prime.not_dvd_one (hcop_um ▸ Nat.dvd_gcd hdvd hℓ_dvd_m)
  have hPK_fac : P_K = g₀ * (m * p' ^ d) := by
    have hp_eq : p = g₀ * m := (Nat.mul_div_cancel' hg₀_dvd_p).symm
    calc P_K = d * p' ^ (d + 1) := toeplitzPeriod_def w K
      _ = (d * p') * p' ^ d := by rw [pow_succ]; ring
      _ = p * p' ^ d := by rw [Nat.mul_div_cancel' hd_dvd_p]
      _ = g₀ * (m * p' ^ d) := by rw [hp_eq, mul_assoc]
  have hSK_fac : S_K = g₀ * u := (Nat.mul_div_cancel' hg₀_dvd_S).symm
  let h := u.gcd (m * p' ^ d)
  have hgK_fac : g_K = g₀ * h := by
    dsimp only [g_K, h]
    rw [hSK_fac, hPK_fac, Nat.gcd_mul_left]
  have hmK_mul_h : m_K * h = m * p' ^ d := by
    have hdvd_h : h ∣ m * p' ^ d := Nat.gcd_dvd_right _ _
    have hmK_eq2 : m_K = (m * p' ^ d) / h := by
      dsimp only [m_K]
      rw [hPK_fac, hgK_fac, Nat.mul_div_mul_left _ _ hg₀_pos]
    rw [hmK_eq2]
    exact Nat.div_mul_cancel hdvd_h
  have hℓ_pow_dvd : ℓ ^ K ∣ m * p' ^ d := by
    have h1 : ℓ ^ 1 ∣ m := by simpa using hℓ_dvd_m
    have h2 : ℓ ^ d ∣ p' ^ d := pow_dvd_pow_of_dvd hℓ_dvd_p' d
    have hmul := mul_dvd_mul h1 h2
    rw [← pow_add, add_comm 1 d] at hmul
    exact hmul
  have hcop_ℓh : Nat.Coprime (ℓ ^ K) h :=
    (hℓ_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hℓ_ndvd_u (hdvd.trans (Nat.gcd_dvd_left _ _))).pow_left K
  have hℓK_dvd_mK : ℓ ^ K ∣ m_K :=
    hcop_ℓh.dvd_of_dvd_mul_right (hmK_mul_h.symm ▸ hℓ_pow_dvd)
  have hcop_ℓq : Nat.Coprime (ℓ ^ K) (q' ^ K) :=
    (hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_q').pow K K
  have hℓK_dvd_Snc : ℓ ^ K ∣ Snonconst.card :=
    hcop_ℓq.dvd_of_dvd_mul_left (hℓK_dvd_mK.trans hm_K_dvd)
  have hℓK_le_Snc : ℓ ^ K ≤ Snonconst.card := Nat.le_of_dvd hSnc_pos hℓK_dvd_Snc
  have h2K_le_ℓK : 2 ^ K ≤ ℓ ^ K := Nat.pow_le_pow_left hℓ_prime.two_le K
  have hd_lt_2K : d < 2 ^ K := Nat.lt_trans (Nat.lt_succ_self d) (Nat.lt_two_pow_self)
  omega

/-- If two distinct letters appear in `w`, then `toeplitzWord w hw` is non-constant (`∀ c, ∃ u,
toeplitzWord w hw u ≠ c`). -/
theorem forall_exists_ne_toeplitzWord_of_ne {w : List (Option α)} (hw : HasToeplitzHead w)
    {a b : α} (ha : some a ∈ w) (hb : some b ∈ w) (hab : a ≠ b) (c : α) :
    ∃ u : ℕ, toeplitzWord w hw u ≠ c := by
  have hval : ∀ {d : α}, some d ∈ w → ∃ u : ℕ, toeplitzWord w hw u = d := by
    intro d hd
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hd
    refine ⟨i, ?_⟩
    have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
    have hpat : toeplitzPatternRepeat w i = some d := by
      simp [toeplitzPatternRepeat_def, hwne, Nat.mod_eq_of_lt hi_lt, hi_eq]
    rw [toeplitzWord_step hw i, hpat]
  obtain ⟨ia, hia⟩ := hval ha
  obtain ⟨ib, hib⟩ := hval hb
  by_cases hca : a = c
  · exact ⟨ib, by rw [hib, ← hca]; exact hab.symm⟩
  · exact ⟨ia, by rw [hia]; exact hca⟩

/-- **Non-periodicity of coprime non-constant Toeplitz words**: if `HasToeplitzHead w`, `0 < q`,
`Nat.Coprime p q`, and `toeplitzWord w hw` is non-constant, then `toeplitzWord w hw` is not
strictly periodic. -/
theorem not_isPeriodicOneSided_toeplitzWord_of_coprime {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w)
    (hc : Nat.Coprime w.length (toeplitzHoleCount w))
    (hnc : ∃ a b : ℕ, toeplitzWord w hw a ≠ toeplitzWord w hw b) :
    ¬ IsPeriodicOneSided (toeplitzWord w hw) := by
  classical
  rintro ⟨T₀, hT₀_pos, hT₀_per⟩
  let x := toeplitzWord w hw
  have hg1 : w.length.gcd (toeplitzHoleCount w) = 1 := hc
  have hnc_mod : ∃ b : Fin (w.length.gcd (toeplitzHoleCount w)),
      ∀ c : α, ∃ u : ℕ, u % w.length.gcd (toeplitzHoleCount w) = b.1 ∧ x u ≠ c := by
    refine ⟨⟨0, by rw [hg1]; exact Nat.zero_lt_one⟩, fun c ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := hnc
    by_cases hca : x a = c
    · exact ⟨b, by simp only [hg1, Nat.mod_one], by rw [← hca]; exact hab.symm⟩
    · exact ⟨a, by simp only [hg1, Nat.mod_one], hca⟩
  obtain ⟨L₀, _, hsync⟩ := exists_sync_length_of_nonconstant_mod_gcd hw hq hnc_mod
  let hex : ∃ T : ℕ, 0 < T ∧ ∀ n : ℕ, x (n + T) = x n := ⟨T₀, hT₀_pos, hT₀_per⟩
  let T := Nat.find hex
  have hT_spec := Nat.find_spec hex
  have hT_pos : 0 < T := hT_spec.1
  have hT_per : ∀ n : ℕ, x (n + T) = x n := hT_spec.2
  have hp : 0 < w.length := length_pos_of_hasToeplitzHead hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hp
  have hqp : toeplitzHoleCount w < w.length := toeplitzHoleCount_lt_length hw
  have hp_ge : 2 ≤ w.length := by omega
  have hslice_eq : infSlice x 0 L₀ = infSlice x T L₀ := by
    refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
    rw [length_infSlice] at ht₁
    rw [getElem_infSlice, getElem_infSlice, Nat.zero_add, Nat.add_comm T t]
    exact (hT_per t).symm
  have hmod_d : 0 % w.length.gcd (toeplitzHoleCount w) =
      T % w.length.gcd (toeplitzHoleCount w) := by
    rw [hg1]; simp only [Nat.mod_one]
  have hmod_T : 0 % w.length = T % w.length := hsync 0 T hslice_eq hmod_d
  have hdvd_T : w.length ∣ T := Nat.dvd_of_mod_eq_zero (by simpa using hmod_T.symm)
  obtain ⟨T₁, hT₁⟩ := hdvd_T
  have hT₁_pos : 0 < T₁ := by
    by_contra h0
    have : T₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hT₁
    omega
  have hT₁_lt : T₁ < T := by
    have : 2 * T₁ ≤ w.length * T₁ := Nat.mul_le_mul_right T₁ hp_ge
    omega
  have hq_per : ∀ n : ℕ, x (n + toeplitzHoleCount w * T₁) = x n := by
    intro n
    have hj_none : ∃ j₀ < w.length, toeplitzPatternRepeat w j₀ = none := by
      have hpos : 0 < w.countP Option.isNone := by
        rw [← toeplitzHoleCount_def]; exact hq
      obtain ⟨y, hy_mem, hy_none⟩ := List.countP_pos_iff.mp hpos
      obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.mem_iff_getElem.mp hy_mem
      have hy_eq : y = none := Option.isNone_iff_eq_none.mp hy_none
      refine ⟨j₀, hj₀_lt, ?_⟩
      simp [toeplitzPatternRepeat_def, hwne, Nat.mod_eq_of_lt hj₀_lt, hj₀_eq, hy_eq]
    obtain ⟨j₀, hj₀_lt, hj₀_none⟩ := hj_none
    let M := j₀ + (n + 1) * w.length + 1
    have hrank_M : n < toeplitzHoleRank (toeplitzPatternRepeat w) M := by
      have hr := toeplitzHoleRank_patternRepeat_add_mul_length hwne (n + 1) j₀
      have hr_succ : toeplitzHoleRank (toeplitzPatternRepeat w) (j₀ + (n + 1) * w.length + 1) =
          toeplitzHoleRank (toeplitzPatternRepeat w) (j₀ + (n + 1) * w.length) + 1 := by
        have hpat_none : toeplitzPatternRepeat w (j₀ + (n + 1) * w.length) = none := by
          rw [toeplitzPatternRepeat_add_mul_length]; exact hj₀_none
        simp [toeplitzHoleRank_succ, hpat_none]
      have h1 : n + 1 ≤ (n + 1) * toeplitzHoleCount w := Nat.le_mul_of_pos_right _ hq
      dsimp only [M]
      omega
    have hbij := bijOn_toeplitzHoleRank_filter_range (toeplitzPatternRepeat w) M
    obtain ⟨m, hm_mem, hm_rank⟩ :=
      hbij.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hrank_M))
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm_mem
    have hm_pat : toeplitzPatternRepeat w m = none := hm_mem.2
    have hmT_pat : toeplitzPatternRepeat w (m + T) = none := by
      rw [hT₁, mul_comm w.length T₁, toeplitzPatternRepeat_add_mul_length, hm_pat]
    have hmT_rank : toeplitzHoleRank (toeplitzPatternRepeat w) (m + T) =
        n + toeplitzHoleCount w * T₁ := by
      rw [hT₁, mul_comm w.length T₁, toeplitzHoleRank_patternRepeat_add_mul_length hwne, hm_rank,
        mul_comm T₁ (toeplitzHoleCount w)]
    have hxm : x m = x n := by
      rw [show x m = toeplitzWord w hw m from rfl, toeplitzWord_step hw m, hm_pat, hm_rank]
    have hxmT : x (m + T) = x (n + toeplitzHoleCount w * T₁) := by
      rw [show x (m + T) = toeplitzWord w hw (m + T) from rfl, toeplitzWord_step hw (m + T),
        hmT_pat, hmT_rank]
    rw [← hxmT, ← hxm, hT_per m]
  have hgcd_per : ∀ n : ℕ, x (n + T.gcd (toeplitzHoleCount w * T₁)) = x n :=
    period_gcd_of_periods hT_per hq_per
  have hgcd_eq : T.gcd (toeplitzHoleCount w * T₁) = T₁ := by
    rw [hT₁, mul_comm w.length T₁, mul_comm (toeplitzHoleCount w) T₁, Nat.gcd_mul_left, hc,
      mul_one]
  rw [hgcd_eq] at hgcd_per
  exact Nat.find_min hex hT₁_lt ⟨hT₁_pos, hgcd_per⟩

/-- **Mod-`gcd(p, q)` synchronization lemma**: for any non-periodic `(p, q)`-Toeplitz word with
`0 < q < p`, there exists a length `L₀ ≥ 1` such that matching length-`L₀` factors occurring at
positions congruent modulo `gcd(p, q)` occur at positions congruent modulo `p`. -/
theorem exists_sync_length_mod_gcd_toeplitzWord {w : List (Option α)} (hw : HasToeplitzHead w)
    (hq : 0 < toeplitzHoleCount w) (hnp : ¬ IsPeriodicOneSided (toeplitzWord w hw)) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ i j : ℕ, infSlice (toeplitzWord w hw) i L₀ = infSlice (toeplitzWord w hw) j L₀ →
        i % w.length.gcd (toeplitzHoleCount w) = j % w.length.gcd (toeplitzHoleCount w) →
        i % w.length = j % w.length := by
  refine exists_sync_length_of_nonconstant_mod_gcd hw hq ?_
  by_contra! hall
  apply hnp
  let d := w.length.gcd (toeplitzHoleCount w)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (length_pos_of_hasToeplitzHead hw)
  choose f hf using hall
  refine ⟨d, hd_pos, fun n ↦ ?_⟩
  let b : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
  have h1 : toeplitzWord w hw (n + d) = f b := hf b (n + d) (Nat.add_mod_right n d)
  have h2 : toeplitzWord w hw n = f b := hf b n rfl
  exact h1.trans h2.symm

/-- **Mod-`p` synchronization lemma**: for any non-periodic `(p, q)`-Toeplitz word with
`0 < q < p` and `Nat.Coprime p q`, there exists a length `L₀ ≥ 1` such that matching
length-`L₀` factors occur only at congruent positions modulo `p`. -/
theorem exists_sync_length_toeplitzWord {w : List (Option α)} (hw : HasToeplitzHead w)
    (hq : 0 < toeplitzHoleCount w) (hc : Nat.Coprime w.length (toeplitzHoleCount w))
    (hnp : ¬ IsPeriodicOneSided (toeplitzWord w hw)) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ i j : ℕ, infSlice (toeplitzWord w hw) i L₀ = infSlice (toeplitzWord w hw) j L₀ →
        i % w.length = j % w.length := by
  obtain ⟨L₀, hL₀, hsync⟩ := exists_sync_length_mod_gcd_toeplitzWord hw hq hnp
  refine ⟨L₀, hL₀, fun i j hij ↦ hsync i j hij ?_⟩
  rw [show w.length.gcd (toeplitzHoleCount w) = 1 from hc]; simp only [Nat.mod_one]

end Synchronization

end InfiniteWord
